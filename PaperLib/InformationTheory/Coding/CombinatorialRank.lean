module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.Data.Sym.Sym2
import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Combinatorial Rank of Subsets, Coordinate Faces, and Metric Density in Hamming Spaces

This module develops the combinatorial rank of subsets of finite Hamming spaces `ι → α`,
coordinate faces and their exact enumeration, upper and lower bounds on combinatorial rank in
terms of the pairwise Hamming distance sum, and metric density:

1. **Coordinate faces**: `TauCeti.CoordinateFace ι α` models a $k$-dimensional face of `ι → α`
   determined by a `k`-element subset `freeCoords : Finset ι` of unconstrained coordinates and
   fixed values on the complement `(freeCoords : Set ι)ᶜ`. The exact count of $k$-dimensional faces
   is `(Fintype.card ι).choose k * Fintype.card α ^ (Fintype.card ι - k)`
   (`TauCeti.CoordinateFace.card_coordinateFace_dim`), and the carrier map is injective whenever
   `2 ≤ Fintype.card α` (`TauCeti.CoordinateFace.carrier_injective`).
2. **Combinatorial rank**: `TauCeti.combinatorialRank A` is the number of non-constant columns of
   `A : Finset (ι → α)`. Whenever `α` is nonempty, `TauCeti.combinatorialRank A` equals the
   minimum dimension of a coordinate face containing `A`
   (`TauCeti.combinatorialRank_eq_sInf_faceDim`) as well as the number of non-constant columns of
   any row matrix representing `A` (`TauCeti.combinatorialRank_eq_card_nonConstantCols_rowMatrix`).
   For a linear code `L : LinearCode F ι` over a finite field `F`,
   `Module.finrank F L ≤ combinatorialRank L` and containment in a coordinate hyperplane implies
   `combinatorialRank L ≤ Fintype.card ι - 1`.
3. **Pairwise Hamming distance sum and rank bounds**: `TauCeti.pairwiseHammingDistSum A` is the sum
   of `hammingDist x y` over all unordered pairs `{x, y} ⊆ A`, decomposing across non-constant
   columns (`TauCeti.two_mul_pairwiseHammingDistSum_eq_sum_nonConstantCols`). For `2 ≤ A.card`:
   - `TauCeti.combinatorialRank_mul_sub_one_le_pairwiseHammingDistSum` gives
     `R(A) * (m - 1) ≤ D_A`;
   - `TauCeti.two_mul_card_mul_pairwiseHammingDistSum_le` gives
     `2 * q * D_A ≤ R(A) * (q - 1) * m^2`;
   - when `A.card < Fintype.card α` and `2 < Fintype.card α`,
     `TauCeti.two_mul_sub_two_mul_pairwiseHammingDistSum_le` gives
     `2 * (q - 2) * D_A ≤ R(A) * ((m^2 - 2) * (q - 2) - (m - 2)^2)`.
4. **Hamming isometry, uniform column distribution, and metric density**:
   `TauCeti.IsHammingIsometric`, `TauCeti.IsMetricallyDense`, and `TauCeti.HasUniformColDist`
   formalize isometric subsets, minimal-rank embeddings, and uniform symbol multiplicities across
   non-constant columns. `TauCeti.isMetricallyDense_of_hasUniformColDist` proves that uniform column
   distribution (with `Fintype.card α ∣ A.card`) implies metric density, and
   `TauCeti.LinearCode.isMetricallyDense_of_one_lt_card` proves that every nontrivial linear
   subspace over a finite field (and hence over any prime-power alphabet) is metrically dense.

## Main declarations

* `TauCeti.CoordinateFace`, `TauCeti.CoordinateFace.dim`,
  `TauCeti.CoordinateFace.mem_coordinateFace`,
  `TauCeti.CoordinateFace.card_coordinateFace_dim`,
  `TauCeti.CoordinateFace.carrier_injective`:
  coordinate faces of finite word spaces, membership API, injectivity, and face counting.
* `TauCeti.NonConstantCol`, `TauCeti.nonConstantCols`, `TauCeti.combinatorialRank`,
  `TauCeti.exists_coordinateFace_superset_and_dim_eq`, `TauCeti.combinatorialRank_eq_sInf_faceDim`,
  `TauCeti.rowMatrix`, `TauCeti.combinatorialRank_eq_card_nonConstantCols_rowMatrix`:
  combinatorial rank of subsets and its equivalence with smallest face dimension and row-matrix
  non-constant column count.
* `TauCeti.pairwiseHammingDistSum`, `TauCeti.two_mul_pairwiseHammingDistSum`,
  `TauCeti.combinatorialRank_mul_sub_one_le_pairwiseHammingDistSum`,
  `TauCeti.two_mul_card_mul_pairwiseHammingDistSum_le`,
  `TauCeti.two_mul_sub_two_mul_pairwiseHammingDistSum_le`,
  `TauCeti.combinatorialRank_le_div_real`, `TauCeti.div_le_combinatorialRank_ge_real`,
  `TauCeti.div_le_combinatorialRank_lt_real`:
  unordered pairwise Hamming distance sum and tight upper/lower bounds on combinatorial rank.
* `TauCeti.IsHammingIsometric`, `TauCeti.IsMetricallyDense`, `TauCeti.HasUniformColDist`,
  `TauCeti.isMetricallyDense_of_hasUniformColDist`,
  `TauCeti.LinearCode.hasUniformColDist_of_one_lt_card`,
  `TauCeti.LinearCode.isMetricallyDense_of_one_lt_card`,
  `TauCeti.exists_field_card_eq_of_isPrimePow`:
  metric density, uniform column distribution, and metric density of nontrivial linear subspaces.

## References

* Jamolidin K. Abdurakhmanov, *The Combinatorial Rank of Subsets: Metric Density in Finite
  Hamming Spaces*, arXiv:2506.13081 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace TauCeti

/-! ### 1. Coordinate faces of finite Hamming spaces -/

section CoordinateFaces

variable {ι α : Type*}

/-- A coordinate face (subcube) of `ι → α`, specified by a finite set `freeCoords : Finset ι` of
unconstrained coordinates together with fixed values `fixedVal` on all remaining coordinates. -/
structure CoordinateFace (ι α : Type*) where
  /-- The subset of coordinates that vary freely in the face. -/
  freeCoords : Finset ι
  /-- The fixed symbol assigned to each coordinate outside `freeCoords`. -/
  fixedVal : ∀ i : ι, i ∉ freeCoords → α

/-- Extensionality for `CoordinateFace`: two faces coincide iff their free coordinate sets and
fixed coordinate values agree. -/
@[ext]
theorem CoordinateFace.ext {F G : CoordinateFace ι α} (hfree : F.freeCoords = G.freeCoords)
    (hval : ∀ i (hiF : i ∉ F.freeCoords) (hiG : i ∉ G.freeCoords),
      F.fixedVal i hiF = G.fixedVal i hiG) : F = G := by
  cases F
  cases G
  simp only at hfree
  subst hfree
  congr
  funext i hi
  exact hval i hi hi

namespace CoordinateFace

/-- The dimension of a coordinate face is the number of free coordinates. -/
def dim (F : CoordinateFace ι α) : ℕ :=
  F.freeCoords.card

/-- `F.dim` is `F.freeCoords.card`. -/
theorem dim_def (F : CoordinateFace ι α) : F.dim = F.freeCoords.card := (rfl)

/-- The dimension of a coordinate face is at most `Fintype.card ι`. -/
theorem dim_le_card_fintype [Fintype ι] (F : CoordinateFace ι α) : F.dim ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- The underlying subset of `ι → α` cut out by a coordinate face `F`. -/
def carrier (F : CoordinateFace ι α) : Set (ι → α) :=
  {x | ∀ i (hi : i ∉ F.freeCoords), x i = F.fixedVal i hi}

instance : Membership (ι → α) (CoordinateFace ι α) :=
  ⟨fun F x ↦ ∀ i (hi : i ∉ F.freeCoords), x i = F.fixedVal i hi⟩

instance : Coe (CoordinateFace ι α) (Set (ι → α)) :=
  ⟨carrier⟩

/-- Membership criterion for a coordinate face `F`. -/
@[simp, grind =]
theorem mem_coordinateFace (F : CoordinateFace ι α) (x : ι → α) :
    x ∈ F ↔ ∀ i (hi : i ∉ F.freeCoords), x i = F.fixedVal i hi := Iff.rfl

/-- Coercion of a coordinate face to `Set (ι → α)` preserves membership. -/
@[simp, grind =]
theorem mem_coe (F : CoordinateFace ι α) (x : ι → α) :
    x ∈ (F : Set (ι → α)) ↔ x ∈ F := Iff.rfl

/-- When `α` has at least two elements, distinct coordinate faces have distinct carriers. -/
theorem carrier_injective [Nontrivial α] :
    Function.Injective (fun F : CoordinateFace ι α ↦ (F : Set (ι → α))) := by
  classical
  have hsub : ∀ F G : CoordinateFace ι α,
      (∀ x : ι → α, x ∈ F ↔ x ∈ G) → F.freeCoords ⊆ G.freeCoords := by
    intro F G hmem i hiF
    by_contra hiG
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    let x₀ : ι → α := fun j ↦ if hj : j ∈ F.freeCoords then a else F.fixedVal j hj
    have hx₀F : x₀ ∈ F := fun j hj ↦ by simp [x₀, hj]
    have hx₀G : x₀ ∈ G := (hmem x₀).mp hx₀F
    let x₁ : ι → α := Function.update x₀ i b
    have hx₁F : x₁ ∈ F := fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hj (h ▸ hiF)
      simpa [x₁, hji] using hx₀F j hj
    have hx₁G : x₁ ∈ G := (hmem x₁).mp hx₁F
    have h0 : x₀ i = G.fixedVal i hiG := hx₀G i hiG
    have h1 : x₁ i = G.fixedVal i hiG := hx₁G i hiG
    simp [x₀, x₁, hiF] at h0 h1
    exact hab (h0.trans h1.symm)
  intro F G hFG
  have hmem : ∀ x : ι → α, x ∈ F ↔ x ∈ G := fun x ↦ Set.ext_iff.mp hFG x
  have hfree : F.freeCoords = G.freeCoords :=
    Finset.Subset.antisymm (hsub F G hmem) (hsub G F fun x ↦ (hmem x).symm)
  refine CoordinateFace.ext hfree fun i hiF hiG ↦ ?_
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let x₀ : ι → α := fun j ↦ if hj : j ∈ F.freeCoords then a else F.fixedVal j hj
  have hx₀F : x₀ ∈ F := fun j hj ↦ by simp [x₀, hj]
  have hx₀G : x₀ ∈ G := (hmem x₀).mp hx₀F
  exact (hx₀F i hiF).symm.trans (hx₀G i hiG)

/-- Explicit equivalence between `k`-dimensional faces of `ι → α` and pairs consisting of a
`k`-element subset `S ⊆ Finset.univ` and an assignment on `{i : ι // i ∉ S}`. -/
def dimEquiv (ι α : Type*) (k : ℕ) :
    {F : CoordinateFace ι α // F.dim = k} ≃
      Σ S : {S : Finset ι // S.card = k}, ({i : ι // i ∉ S.val} → α) where
  toFun F := ⟨⟨F.val.freeCoords, F.property⟩, fun i ↦ F.val.fixedVal i.val i.property⟩
  invFun p := ⟨⟨p.1.val, fun i hi ↦ p.2 ⟨i, hi⟩⟩, p.1.property⟩
  left_inv F := by
    rcases F with ⟨⟨S, f⟩, hS⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, f⟩
    rfl

instance instFintypeDim [Fintype ι] [DecidableEq ι] [Fintype α] (k : ℕ) :
    Fintype {F : CoordinateFace ι α // F.dim = k} :=
  Fintype.ofEquiv _ (dimEquiv ι α k).symm

/-- The number of `k`-dimensional coordinate faces of `ι → α` is
`(Fintype.card ι).choose k * Fintype.card α ^ (Fintype.card ι - k)`. -/
theorem card_coordinateFace_dim [Fintype ι] [DecidableEq ι] [Fintype α] (k : ℕ) :
    Fintype.card {F : CoordinateFace ι α // F.dim = k} =
      (Fintype.card ι).choose k * Fintype.card α ^ (Fintype.card ι - k) := by
  rw [Fintype.card_congr (dimEquiv ι α k), Fintype.card_sigma]
  have hterm : ∀ S : {S : Finset ι // S.card = k},
      Fintype.card ({i : ι // i ∉ S.val} → α) = Fintype.card α ^ (Fintype.card ι - k) := by
    intro S
    rw [Fintype.card_fun]
    have hcard : Fintype.card {i : ι // i ∉ S.val} = Fintype.card ι - k := by
      have hsub : Fintype.card {i : ι // i ∉ S.val} = Fintype.card ↥(S.val : Set ι)ᶜ := rfl
      rw [hsub, Fintype.card_compl_set]
      simp [S.property]
    rw [hcard]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have heq : Fintype.card {S : Finset ι // S.card = k} =
      Fintype.card (Finset.univ.powersetCard k : Finset (Finset ι)) :=
    Fintype.card_congr
      { toFun := fun S ↦ ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
        invFun := fun S ↦ ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

end CoordinateFace

/-- Predicate asserting that `S : Set (ι → α)` is the underlying set of a `k`-dimensional
coordinate face of `ι → α`. -/
def IsCoordinateFaceOfDim {ι α : Type*} (k : ℕ) (S : Set (ι → α)) : Prop :=
  ∃ F : CoordinateFace ι α, F.dim = k ∧ S = (F : Set (ι → α))

/-- Definitional expansion of `TauCeti.IsCoordinateFaceOfDim`. -/
theorem isCoordinateFaceOfDim_def {ι α : Type*} (k : ℕ) (S : Set (ι → α)) :
    IsCoordinateFaceOfDim k S = ∃ F : CoordinateFace ι α, F.dim = k ∧ S = (F : Set (ι → α)) :=
  (rfl)

/-- When `2 ≤ Fintype.card α`, the family of `k`-dimensional coordinate face subsets of `ι → α`
has cardinality `(Fintype.card ι).choose k * Fintype.card α ^ (Fintype.card ι - k)`. -/
theorem ncard_setOf_isCoordinateFaceOfDim {ι α : Type*} [Fintype ι] [Fintype α]
    (hq : 2 ≤ Fintype.card α) (k : ℕ) :
    {S : Set (ι → α) | IsCoordinateFaceOfDim k S}.ncard =
      (Fintype.card ι).choose k * Fintype.card α ^ (Fintype.card ι - k) := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let φ : {F : CoordinateFace ι α // F.dim = k} → Set (ι → α) := fun F ↦ (F.val : Set (ι → α))
  have hinj : Function.Injective φ := fun F G hFG ↦
    Subtype.ext (CoordinateFace.carrier_injective hFG)
  have hrange : Set.range φ = {S : Set (ι → α) | IsCoordinateFaceOfDim k S} := by
    ext S
    simp only [Set.mem_range, Subtype.exists, Set.mem_ofPred_eq, isCoordinateFaceOfDim_def, φ]
    aesop
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    CoordinateFace.card_coordinateFace_dim]

end CoordinateFaces

/-! ### 2. Combinatorial rank of subsets -/

section CombinatorialRank

variable {ι α : Type*}

/-- Coordinate `i : ι` is non-constant on `A : Finset (ι → α)` if `A` contains two words that
differ at `i`. -/
def NonConstantCol (A : Finset (ι → α)) (i : ι) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i

/-- Definitional expansion of `TauCeti.NonConstantCol`. -/
theorem nonConstantCol_def (A : Finset (ι → α)) (i : ι) :
    NonConstantCol A i = (∃ x ∈ A, ∃ y ∈ A, x i ≠ y i) := (rfl)

/-- Characterization of `TauCeti.NonConstantCol`. -/
@[simp, grind =]
theorem nonConstantCol_iff (A : Finset (ι → α)) (i : ι) :
    NonConstantCol A i ↔ ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i := Iff.rfl

/-- No column is non-constant on the empty set. -/
theorem not_nonConstantCol_empty (i : ι) : ¬ NonConstantCol (∅ : Finset (ι → α)) i := by
  simp

/-- No column is non-constant on a singleton set. -/
theorem not_nonConstantCol_singleton (x : ι → α) (i : ι) :
    ¬ NonConstantCol ({x} : Finset (ι → α)) i := by
  simp

/-- If `i` is not non-constant on `A`, then all words in `A` agree at coordinate `i`. -/
theorem eq_of_not_nonConstantCol {A : Finset (ι → α)} {i : ι} (hi : ¬ NonConstantCol A i)
    {x y : ι → α} (hx : x ∈ A) (hy : y ∈ A) : x i = y i := by
  by_contra hne
  exact hi ⟨x, hx, y, hy, hne⟩

/-- The finset of non-constant columns of `A : Finset (ι → α)`. -/
def nonConstantCols [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) : Finset ι :=
  Finset.univ.filter fun i ↦ ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i

/-- Definitional expansion of `TauCeti.nonConstantCols`. -/
theorem nonConstantCols_def [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) :
    nonConstantCols A = Finset.univ.filter fun i ↦ ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i := (rfl)

/-- Membership in `TauCeti.nonConstantCols A` is equivalent to `TauCeti.NonConstantCol A i`. -/
@[simp, grind =]
theorem mem_nonConstantCols [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) (i : ι) :
    i ∈ nonConstantCols A ↔ NonConstantCol A i := by
  simp [nonConstantCols_def]

/-- The empty subset has no non-constant columns. -/
@[simp, grind =]
theorem nonConstantCols_empty [Fintype ι] [DecidableEq α] :
    nonConstantCols (∅ : Finset (ι → α)) = ∅ := by
  ext i
  simp

/-- A singleton subset has no non-constant columns. -/
@[simp, grind =]
theorem nonConstantCols_singleton [Fintype ι] [DecidableEq α] (x : ι → α) :
    nonConstantCols ({x} : Finset (ι → α)) = ∅ := by
  ext i
  simp

/-- Inclusion of subsets induces inclusion of non-constant column sets. -/
theorem nonConstantCols_subset_of_subset [Fintype ι] [DecidableEq α] {A B : Finset (ι → α)}
    (hAB : A ⊆ B) : nonConstantCols A ⊆ nonConstantCols B := by
  intro i hi
  rw [mem_nonConstantCols] at hi ⊢
  obtain ⟨x, hx, y, hy, hxy⟩ := hi
  exact ⟨x, hAB hx, y, hAB hy, hxy⟩

/-- The combinatorial rank `R(A)` of a finite subset `A : Finset (ι → α)`, defined as the
number of non-constant columns of `A`. -/
def combinatorialRank [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) : ℕ :=
  (nonConstantCols A).card

/-- Definitional expansion of `TauCeti.combinatorialRank`. -/
theorem combinatorialRank_def [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) :
    combinatorialRank A = (nonConstantCols A).card := (rfl)

/-- Kernel-reducible characterization of `TauCeti.combinatorialRank`. -/
theorem combinatorialRank_eq_card_filter [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) :
    combinatorialRank A =
      (Finset.univ.filter fun i : ι ↦ ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i).card := by
  rw [combinatorialRank_def, nonConstantCols_def]

/-- The combinatorial rank of the empty set is `0`. -/
@[simp, grind =]
theorem combinatorialRank_empty [Fintype ι] [DecidableEq α] :
    combinatorialRank (∅ : Finset (ι → α)) = 0 := by
  simp [combinatorialRank_def]

/-- The combinatorial rank of a singleton set is `0`. -/
@[simp, grind =]
theorem combinatorialRank_singleton [Fintype ι] [DecidableEq α] (x : ι → α) :
    combinatorialRank ({x} : Finset (ι → α)) = 0 := by
  simp [combinatorialRank_def]

/-- The combinatorial rank of `A : Finset (ι → α)` is at most `Fintype.card ι`. -/
theorem combinatorialRank_le_card_fintype [Fintype ι] [DecidableEq α] (A : Finset (ι → α)) :
    combinatorialRank A ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- Combinatorial rank is monotone under subset inclusion. -/
theorem combinatorialRank_mono [Fintype ι] [DecidableEq α] {A B : Finset (ι → α)}
    (hAB : A ⊆ B) : combinatorialRank A ≤ combinatorialRank B :=
  Finset.card_le_card (nonConstantCols_subset_of_subset hAB)

/-- Any subset with at least two elements has positive combinatorial rank. -/
theorem pos_combinatorialRank_of_one_lt_card [Fintype ι] [DecidableEq α] {A : Finset (ι → α)}
    (hA : 1 < A.card) : 0 < combinatorialRank A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hA
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  exact Finset.card_pos.mpr ⟨i, (mem_nonConstantCols A i).mpr ⟨x, hx, y, hy, hi⟩⟩

/-- When `α` is nonempty, every subset `A : Finset (ι → α)` is contained in a coordinate face
whose dimension equals `combinatorialRank A`. -/
theorem exists_coordinateFace_superset_and_dim_eq [Fintype ι] [DecidableEq α] [Nonempty α]
    (A : Finset (ι → α)) :
    ∃ F : CoordinateFace ι α, (A : Set (ι → α)) ⊆ F ∧ F.dim = combinatorialRank A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨⟨∅, fun _ _ ↦ a⟩, by simp, ?_⟩
    simp [CoordinateFace.dim_def]
  · refine ⟨⟨nonConstantCols A, fun i _ ↦ x₀ i⟩, ?_, rfl⟩
    intro x hx i hi
    rw [Finset.mem_coe] at hx
    rw [mem_nonConstantCols] at hi
    exact eq_of_not_nonConstantCol hi hx hx₀

/-- Any coordinate face containing `A : Finset (ι → α)` has dimension at least
`combinatorialRank A`. -/
theorem combinatorialRank_le_dim_of_subset [Fintype ι] [DecidableEq α] {A : Finset (ι → α)}
    {F : CoordinateFace ι α} (hAF : (A : Set (ι → α)) ⊆ F) :
    combinatorialRank A ≤ F.dim := by
  rw [combinatorialRank_def, CoordinateFace.dim_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [mem_nonConstantCols] at hi
  obtain ⟨x, hx, y, hy, hxy⟩ := hi
  by_contra hiF
  have hxF : x i = F.fixedVal i hiF := hAF hx i hiF
  have hyF : y i = F.fixedVal i hiF := hAF hy i hiF
  exact hxy (hxF.trans hyF.symm)

/-- When `α` is nonempty, `combinatorialRank A` equals the dimension of the smallest coordinate
face containing `A`. -/
theorem combinatorialRank_eq_sInf_faceDim [Fintype ι] [DecidableEq α] [Nonempty α]
    (A : Finset (ι → α)) :
    combinatorialRank A =
      sInf {k | ∃ F : CoordinateFace ι α, F.dim = k ∧ (A : Set (ι → α)) ⊆ F} := by
  obtain ⟨F₀, hAF₀, hdim₀⟩ := exists_coordinateFace_superset_and_dim_eq A
  apply le_antisymm
  · refine le_csInf ⟨F₀.dim, F₀, rfl, hAF₀⟩ ?_
    rintro k ⟨F, rfl, hAF⟩
    exact combinatorialRank_le_dim_of_subset hAF
  · exact Nat.sInf_le ⟨F₀, hdim₀, hAF₀⟩

/-- The row matrix `M_A` of `A : Finset (ι → α)` associated to an enumeration
`e : Fin A.card ≃ A`. -/
def rowMatrix (A : Finset (ι → α)) (e : Fin A.card ≃ A) : Matrix (Fin A.card) ι α :=
  Matrix.of fun r i ↦ (e r).val i

/-- Entrywise evaluation of `TauCeti.rowMatrix`. -/
@[simp, grind =]
theorem rowMatrix_apply (A : Finset (ι → α)) (e : Fin A.card ≃ A) (r : Fin A.card) (i : ι) :
    rowMatrix A e r i = (e r).val i := by
  rw [rowMatrix, Matrix.of_apply]

/-- `combinatorialRank A` equals the number of non-constant columns in the row matrix
`rowMatrix A e` for any row enumeration `e : Fin A.card ≃ A`. -/
theorem combinatorialRank_eq_card_nonConstantCols_rowMatrix [Fintype ι] [DecidableEq α]
    (A : Finset (ι → α)) (e : Fin A.card ≃ A) :
    combinatorialRank A =
      (Finset.univ.filter fun i : ι ↦
        ∃ r₁ r₂ : Fin A.card, rowMatrix A e r₁ i ≠ rowMatrix A e r₂ i).card := by
  rw [combinatorialRank_def, nonConstantCols_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowMatrix_apply]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩, by simpa using hxy⟩
  · rintro ⟨r₁, r₂, hr⟩
    exact ⟨(e r₁).val, (e r₁).property, (e r₂).val, (e r₂).property, hr⟩

section LinearSubspaceRank

variable {F : Type*} [Field F] [Finite F]

/-- On a linear code `L : LinearCode F ι` over a finite field `F`, column `i` is non-constant if
and only if some codeword in `L` has a nonzero `i`-th coordinate. -/
theorem LinearCode.nonConstantCol_iff_exists_ne_zero [Finite ι] (L : LinearCode F ι) (i : ι) :
    NonConstantCol (L : Set (ι → F)).toFinite.toFinset i ↔ ∃ x ∈ L, x i ≠ 0 := by
  classical
  simp only [nonConstantCol_iff, Set.Finite.mem_toFinset, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x - y, L.sub_mem hx hy, ?_⟩
    simp [sub_ne_zero.mpr hxy]
  · rintro ⟨x, hx, hxi⟩
    exact ⟨x, hx, 0, L.zero_mem, by simpa using hxi⟩

/-- The combinatorial rank of a linear code `L : LinearCode F ι` over a finite field `F` is at
least its vector-space dimension `Module.finrank F L`. -/
theorem LinearCode.finrank_le_combinatorialRank [Fintype ι] [DecidableEq F] (L : LinearCode F ι) :
    Module.finrank F L ≤ combinatorialRank (L : Set (ι → F)).toFinite.toFinset := by
  let S := nonConstantCols (L : Set (ι → F)).toFinite.toFinset
  let φ : L →ₗ[F] (S → F) :=
    { toFun := fun x i ↦ x.val i.val
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    by_cases hi : i ∈ S
    · exact congrFun hx ⟨i, hi⟩
    · rw [mem_nonConstantCols, LinearCode.nonConstantCol_iff_exists_ne_zero] at hi
      push Not at hi
      exact hi x.val x.property
  have hle : Module.finrank F L ≤ Module.finrank F (S → F) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simpa [S, combinatorialRank_def] using hle

/-- If a linear code `L : LinearCode F ι` is contained in a coordinate hyperplane
`{x | x i = 0}`, then its combinatorial rank is at most `Fintype.card ι - 1`. -/
theorem LinearCode.combinatorialRank_le_sub_one_of_coord_eq_zero [Fintype ι] [DecidableEq F]
    (L : LinearCode F ι) {i : ι} (hi : ∀ x ∈ L, x i = 0) :
    combinatorialRank (L : Set (ι → F)).toFinite.toFinset ≤ Fintype.card ι - 1 := by
  classical
  have hi_not : i ∉ nonConstantCols (L : Set (ι → F)).toFinite.toFinset := by
    rw [mem_nonConstantCols, LinearCode.nonConstantCol_iff_exists_ne_zero]
    push Not
    exact hi
  have hsub : nonConstantCols (L : Set (ι → F)).toFinite.toFinset ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun hji ↦ hi_not (by simpa [hji] using hj), Finset.mem_univ _⟩
  calc
    combinatorialRank (L : Set (ι → F)).toFinite.toFinset
      ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    _ = Fintype.card ι - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)

end LinearSubspaceRank

end CombinatorialRank

/-! ### 3. Pairwise Hamming distance sum and tight bounds on combinatorial rank -/

section DistanceSumAndBounds

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The ordered pairwise Hamming distance sum `∑ x ∈ A, ∑ y ∈ A, hammingDist x y`. -/
def orderedHammingDistSum (A : Finset (ι → α)) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, hammingDist x y

/-- Definitional expansion of `TauCeti.orderedHammingDistSum`. -/
theorem orderedHammingDistSum_def (A : Finset (ι → α)) :
    orderedHammingDistSum A = ∑ x ∈ A, ∑ y ∈ A, hammingDist x y := (rfl)

/-- The unordered pairwise Hamming distance sum `D_A = ∑ {x, y} ⊆ A, hammingDist x y`, summed
over unordered pairs in `A.sym2` (diagonal terms vanish since `hammingDist x x = 0`). -/
def pairwiseHammingDistSum (A : Finset (ι → α)) : ℕ :=
  ∑ z ∈ A.sym2, Sym2.lift ⟨hammingDist, hammingDist_comm⟩ z

/-- Definitional expansion of `TauCeti.pairwiseHammingDistSum`. -/
theorem pairwiseHammingDistSum_def (A : Finset (ι → α)) :
    pairwiseHammingDistSum A = ∑ z ∈ A.sym2, Sym2.lift ⟨hammingDist, hammingDist_comm⟩ z := (rfl)

/-- The empty subset has pairwise Hamming distance sum `0`. -/
@[simp, grind =]
theorem pairwiseHammingDistSum_empty :
    pairwiseHammingDistSum (∅ : Finset (ι → α)) = 0 := by
  simp [pairwiseHammingDistSum_def]

/-- Twice the unordered pairwise Hamming distance sum equals the ordered pairwise sum
`∑ x ∈ A, ∑ y ∈ A, hammingDist x y`. -/
theorem two_mul_pairwiseHammingDistSum (A : Finset (ι → α)) :
    2 * pairwiseHammingDistSum A = ∑ x ∈ A, ∑ y ∈ A, hammingDist x y := by
  classical
  let f : (ι → α) → (ι → α) → ℕ := hammingDist
  let g : Sym2 (ι → α) → ℕ := Sym2.lift ⟨f, hammingDist_comm⟩
  have hsum_sym2 :
      ∑ z ∈ A.sym2, g z = ∑ z ∈ A.offDiag.image Sym2.mk.uncurry, g z := by
    have hsub : A.offDiag.image Sym2.mk.uncurry ⊆ A.sym2 := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hz
      rw [Finset.mem_offDiag] at hab
      refine Finset.mem_sym2_iff.mpr fun w hw ↦ ?_
      change w ∈ s(a, b) at hw
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> [exact hab.1; exact hab.2.1]
    rw [← Finset.sum_subset hsub]
    intro z hz hnot
    induction z using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sym2_iff] at hz
      by_cases hab : a = b
      · subst hab
        simp [g, f]
      · exfalso
        apply hnot
        exact Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_offDiag.mpr ⟨hz a (by simp), hz b (by simp), hab⟩, rfl⟩
  have hfiber :
      ∑ p ∈ A.offDiag, f p.1 p.2 =
        ∑ z ∈ A.offDiag.image Sym2.mk.uncurry, 2 * g z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := A.offDiag)
      (t := A.offDiag.image Sym2.mk.uncurry) (g := Sym2.mk.uncurry)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    induction z using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_image] at hz
      obtain ⟨⟨a', b'⟩, ha'b', heq⟩ := hz
      rw [Finset.mem_offDiag] at ha'b'
      have ha' : a' ∈ s(a, b) := by
        rw [← heq]
        change a' ∈ s(a', b')
        simp
      have hb' : b' ∈ s(a, b) := by
        rw [← heq]
        change b' ∈ s(a', b')
        simp
      simp only [Sym2.mem_iff] at ha' hb'
      have ha : a ∈ A := by
        rcases ha' with rfl | rfl
        · exact ha'b'.1
        · rcases hb' with rfl | rfl
          · exact ha'b'.2.1
          · exact absurd rfl ha'b'.2.2
      have hb : b ∈ A := by
        rcases hb' with rfl | rfl
        · rcases ha' with rfl | rfl
          · exact absurd rfl ha'b'.2.2
          · exact ha'b'.1
        · exact ha'b'.2.1
      have hab : a ≠ b := by
        rintro rfl
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> exact ha'b'.2.2 rfl
      have hset :
          {p ∈ A.offDiag | Sym2.mk.uncurry p = s(a, b)} =
            Finset.cons (a, b) {(b, a)} (by simp [hab]) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_cons,
          Finset.mem_singleton, Prod.mk.injEq]
        change (u ∈ A ∧ v ∈ A ∧ u ≠ v) ∧ s(u, v) = s(a, b) ↔
          (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        rw [Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_cons, Finset.sum_singleton]
      have hsym : f b a = f a b := hammingDist_comm b a
      change f a b + f b a = 2 * f a b
      omega
  have hoff : ∑ p ∈ A.offDiag, f p.1 p.2 = ∑ x ∈ A, ∑ y ∈ A, f x y := by
    rw [← Finset.sum_product']
    have hsub : A.offDiag ⊆ A ×ˢ A := fun p hp ↦ by
      rw [Finset.mem_offDiag] at hp
      exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
    refine Finset.sum_subset hsub fun ⟨x, y⟩ hmem hnot ↦ ?_
    rw [Finset.mem_product] at hmem
    rw [Finset.mem_offDiag] at hnot
    have hxy : x = y := by tauto
    subst hxy
    simp [f]
  rw [pairwiseHammingDistSum_def, hsum_sym2, Finset.mul_sum, ← hfiber, hoff]

/-- A singleton subset has pairwise Hamming distance sum `0`. -/
@[simp, grind =]
theorem pairwiseHammingDistSum_singleton (x : ι → α) :
    pairwiseHammingDistSum ({x} : Finset (ι → α)) = 0 := by
  have h2 := two_mul_pairwiseHammingDistSum ({x} : Finset (ι → α))
  simp only [Finset.sum_singleton, hammingDist_self] at h2
  omega

/-- `pairwiseHammingDistSum A` equals `(∑ x ∈ A, ∑ y ∈ A, hammingDist x y) / 2`. -/
theorem pairwiseHammingDistSum_eq_div_two (A : Finset (ι → α)) :
    pairwiseHammingDistSum A = (∑ x ∈ A, ∑ y ∈ A, hammingDist x y) / 2 := by
  rw [← two_mul_pairwiseHammingDistSum A]
  omega

/-- For any two distinct elements `x ≠ y`, `pairwiseHammingDistSum {x, y} = hammingDist x y`. -/
theorem pairwiseHammingDistSum_pair {x y : ι → α} (hxy : x ≠ y) :
    pairwiseHammingDistSum ({x, y} : Finset (ι → α)) = hammingDist x y := by
  have h2 := two_mul_pairwiseHammingDistSum ({x, y} : Finset (ι → α))
  rw [Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy, hammingDist_self,
    hammingDist_self, zero_add, add_zero, hammingDist_comm y x] at h2
  omega

/-- For a constant column `i ∉ nonConstantCols A`, the sum of squared symbol multiplicities equals
`A.card ^ 2`. -/
private lemma sum_coordSymbolCount_sq_of_not_nonConstantCol [Fintype α]
    (A : Finset (ι → α)) {i : ι} (hi : i ∉ nonConstantCols A) :
    ∑ a : α, coordSymbolCount A i a ^ 2 = A.card ^ 2 := by
  rw [mem_nonConstantCols] at hi
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hcount : ∀ a : α, coordSymbolCount A i a = if a = x₀ i then A.card else 0 := by
      intro a
      rw [coordSymbolCount_def]
      by_cases ha : a = x₀ i
      · subst ha
        simp only [↓reduceIte, Finset.card_filter_eq_iff]
        intro y hy
        exact eq_of_not_nonConstantCol hi hy hx₀
      · simp only [ha, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy
        have hy0 := eq_of_not_nonConstantCol hi hy hx₀
        exact fun hya ↦ ha (hya.symm.trans hy0)
    simp_rw [hcount]
    simp

/-- Column-decomposition identity: `2 * D_A` equals the sum over non-constant columns `i` of
`A.card ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2`. -/
theorem two_mul_pairwiseHammingDistSum_eq_sum_nonConstantCols [Fintype α]
    (A : Finset (ι → α)) :
    2 * pairwiseHammingDistSum A =
      ∑ i ∈ nonConstantCols A, (A.card ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2) := by
  rw [two_mul_pairwiseHammingDistSum, sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  rw [sum_coordSymbolCount_sq_of_not_nonConstantCol A hi, Nat.sub_self]

/-- Per-column lower bound: on any non-constant column `i` of `A` (with `2 ≤ A.card`),
`2 * (A.card - 1) ≤ A.card ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2`. -/
private lemma two_mul_card_sub_one_le_col_contrib [Fintype α] (A : Finset (ι → α))
    {i : ι} (hi : i ∈ nonConstantCols A) :
    2 * (A.card - 1) ≤ A.card ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2 := by
  rw [mem_nonConstantCols] at hi
  obtain ⟨x, hx, y, hy, hxy⟩ := hi
  set a₀ := x i
  set a₁ := y i
  have ha01 : a₀ ≠ a₁ := hxy
  have hc0 : 1 ≤ coordSymbolCount A i a₀ := by
    rw [coordSymbolCount_def]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hc1 : 1 ≤ coordSymbolCount A i a₁ := by
    rw [coordSymbolCount_def]
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hm2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, fun h ↦ hxy (congrFun h i)⟩
  let z : α → ℕ := fun a ↦
    if a = a₀ then coordSymbolCount A i a₀ - 1
    else if a = a₁ then coordSymbolCount A i a₁ - 1
    else coordSymbolCount A i a
  have hz_sum : ∑ a : α, z a = A.card - 2 := by
    have hsplit : ∀ a : α, z a + (if a = a₀ then 1 else 0) + (if a = a₁ then 1 else 0) =
        coordSymbolCount A i a := by
      intro a
      by_cases h0 : a = a₀
      · subst h0
        simp [z, ha01]
        omega
      · by_cases h1 : a = a₁
        · subst h1
          simp [z, h0]
          omega
        · simp [z, h0, h1]
    have htot := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ hsplit a
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sum_coordSymbolCount] at htot
    omega
  have hz_sq_le : ∑ a : α, z a ^ 2 ≤ (A.card - 2) ^ 2 := by
    rw [← hz_sum, sq]
    calc
      ∑ a : α, z a ^ 2
        = ∑ a : α, z a * z a := Finset.sum_congr rfl fun a _ ↦ sq (z a)
      _ ≤ ∑ a : α, z a * ∑ b : α, z b :=
          Finset.sum_le_sum fun a ha ↦
            Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)
      _ = (∑ a : α, z a) * ∑ b : α, z b := (Finset.sum_mul _ _ _).symm
  have hsq_expand :
      ∑ a : α, coordSymbolCount A i a ^ 2 =
        (∑ a : α, z a ^ 2) + 2 * (z a₀ + z a₁) + 2 := by
    have hterm : ∀ a : α,
        coordSymbolCount A i a ^ 2 =
          z a ^ 2 + (if a = a₀ then 2 * z a₀ + 1 else 0) +
            (if a = a₁ then 2 * z a₁ + 1 else 0) := by
      intro a
      by_cases h0 : a = a₀
      · subst h0
        simp only [z, ↓reduceIte, ha01]
        have hsub : coordSymbolCount A i a₀ = (coordSymbolCount A i a₀ - 1) + 1 :=
          (Nat.sub_add_cancel hc0).symm
        conv_lhs => rw [hsub]
        ring
      · by_cases h1 : a = a₁
        · subst h1
          simp only [z, h0, ↓reduceIte]
          have hsub : coordSymbolCount A i a₁ = (coordSymbolCount A i a₁ - 1) + 1 :=
            (Nat.sub_add_cancel hc1).symm
          conv_lhs => rw [hsub]
          ring
        · simp [z, h0, h1]
    have htot :
        ∑ a : α, coordSymbolCount A i a ^ 2 =
          ∑ a : α, (z a ^ 2 + (if a = a₀ then 2 * z a₀ + 1 else 0) +
            (if a = a₁ then 2 * z a₁ + 1 else 0)) :=
      Finset.sum_congr rfl fun a _ ↦ hterm a
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot
    omega
  have hz01_le : z a₀ + z a₁ ≤ A.card - 2 := by
    rw [← hz_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have ha1_mem : a₁ ∈ (Finset.univ : Finset α).erase a₀ :=
      Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ ha1_mem]
    omega
  have hsq_bound : ∑ a : α, coordSymbolCount A i a ^ 2 ≤ A.card ^ 2 - 2 * (A.card - 1) := by
    have hZ : (∑ a : α, coordSymbolCount A i a ^ 2 : ℤ) ≤
        (A.card : ℤ) ^ 2 - 2 * ((A.card : ℤ) - 1) := by
      have h1 : (∑ a : α, z a ^ 2 : ℤ) ≤ ((A.card : ℤ) - 2) ^ 2 := by exact_mod_cast hz_sq_le
      have h2 : (z a₀ : ℤ) + (z a₁ : ℤ) ≤ (A.card : ℤ) - 2 := by exact_mod_cast hz01_le
      have h3 : (∑ a : α, coordSymbolCount A i a ^ 2 : ℤ) =
          (∑ a : α, z a ^ 2 : ℤ) + 2 * ((z a₀ : ℤ) + (z a₁ : ℤ)) + 2 := by
        exact_mod_cast hsq_expand
      linarith
    have hZ' : ((∑ a : α, coordSymbolCount A i a ^ 2 + 2 * (A.card - 1) : ℕ) : ℤ) ≤
        ((A.card ^ 2 : ℕ) : ℤ) := by
      have hsub1 : ((A.card - 1 : ℕ) : ℤ) = (A.card : ℤ) - 1 := by omega
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hsub1]
      linarith
    have hnat : ∑ a : α, coordSymbolCount A i a ^ 2 + 2 * (A.card - 1) ≤ A.card ^ 2 :=
      Int.ofNat_le.mp hZ'
    omega
  have hle_sq : ∑ a : α, coordSymbolCount A i a ^ 2 ≤ A.card ^ 2 :=
    sum_coordSymbolCount_sq_le_sq_card A i
  omega

/-- Division-free upper bound on combinatorial rank: for any subset `A : Finset (ι → α)`,
`combinatorialRank A * (A.card - 1) ≤ pairwiseHammingDistSum A`. -/
theorem combinatorialRank_mul_sub_one_le_pairwiseHammingDistSum [Finite α]
    (A : Finset (ι → α)) :
    combinatorialRank A * (A.card - 1) ≤ pairwiseHammingDistSum A := by
  have : Fintype α := Fintype.ofFinite α
  have h2 : 2 * (combinatorialRank A * (A.card - 1)) ≤ 2 * pairwiseHammingDistSum A := by
    rw [two_mul_pairwiseHammingDistSum_eq_sum_nonConstantCols, combinatorialRank_def]
    calc
      2 * ((nonConstantCols A).card * (A.card - 1))
        = ∑ _i ∈ nonConstantCols A, 2 * (A.card - 1) := by
          simp [mul_left_comm]
      _ ≤ ∑ i ∈ nonConstantCols A, (A.card ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2) :=
          Finset.sum_le_sum fun i hi ↦ two_mul_card_sub_one_le_col_contrib A hi
  omega

/-- Division-free general lower bound on combinatorial rank: for any subset `A : Finset (ι → α)`,
`2 * Fintype.card α * pairwiseHammingDistSum A ≤
  combinatorialRank A * ((Fintype.card α - 1) * A.card ^ 2)`. -/
theorem two_mul_card_mul_pairwiseHammingDistSum_le [Fintype α] (A : Finset (ι → α)) :
    2 * Fintype.card α * pairwiseHammingDistSum A ≤
      combinatorialRank A * ((Fintype.card α - 1) * A.card ^ 2) := by
  have h2 : 2 * Fintype.card α * pairwiseHammingDistSum A =
      Fintype.card α * (2 * pairwiseHammingDistSum A) := by ring
  rw [h2, two_mul_pairwiseHammingDistSum_eq_sum_nonConstantCols, Finset.mul_sum,
    combinatorialRank_def]
  calc
    ∑ i ∈ nonConstantCols A,
        Fintype.card α * (A.card ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2)
      ≤ ∑ _i ∈ nonConstantCols A, (Fintype.card α - 1) * A.card ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Nat.mul_sub, Nat.sub_one_mul]
        exact Nat.sub_le_sub_left (sq_card_le_card_mul_sum_coordSymbolCount_sq A i) _
    _ = (nonConstantCols A).card * ((Fintype.card α - 1) * A.card ^ 2) := by
        simp only [Finset.sum_const, smul_eq_mul]

/-- For every column `i`, `A.card ≤ ∑ a : α, coordSymbolCount A i a ^ 2` since each integer
multiplicity satisfies `c ≤ c ^ 2`. -/
private lemma card_le_sum_coordSymbolCount_sq {κ β : Type*} [Fintype β] [DecidableEq β]
    (A : Finset (κ → β)) (i : κ) :
    A.card ≤ ∑ a : β, coordSymbolCount A i a ^ 2 := by
  rw [← sum_coordSymbolCount A i]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [sq]
  exact Nat.le_mul_self _

/-- Division-free small-subset lower bound on combinatorial rank: whenever `2 ≤ A.card`,
`A.card < Fintype.card α`, and `2 < Fintype.card α`,
`2 * (Fintype.card α - 2) * pairwiseHammingDistSum A ≤
  combinatorialRank A * ((A.card ^ 2 - 2) * (Fintype.card α - 2) - (A.card - 2) ^ 2)`. -/
theorem two_mul_sub_two_mul_pairwiseHammingDistSum_le [Fintype α] (A : Finset (ι → α))
    (hm : 2 ≤ A.card) (hmq : A.card < Fintype.card α) (hq : 2 < Fintype.card α) :
    2 * (Fintype.card α - 2) * pairwiseHammingDistSum A ≤
      combinatorialRank A *
        ((A.card ^ 2 - 2) * (Fintype.card α - 2) - (A.card - 2) ^ 2) := by
  set m := A.card
  set q := Fintype.card α
  have hcol : ∀ i : ι,
      (q - 2) * (m ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2) ≤
        (m ^ 2 - 2) * (q - 2) - (m - 2) ^ 2 := by
    intro i
    have hcsq : m ≤ ∑ a : α, coordSymbolCount A i a ^ 2 := card_le_sum_coordSymbolCount_sq A i
    have h1 : m ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2 ≤ m ^ 2 - m :=
      Nat.sub_le_sub_left hcsq (m ^ 2)
    have h2 : (q - 2) * (m ^ 2 - m) ≤ (m ^ 2 - 2) * (q - 2) - (m - 2) ^ 2 := by
      have hZ : ((q : ℤ) - 2) * ((m : ℤ) ^ 2 - (m : ℤ)) ≤
          ((m : ℤ) ^ 2 - 2) * ((q : ℤ) - 2) - ((m : ℤ) - 2) ^ 2 := by
        have hid : ((m : ℤ) ^ 2 - 2) * ((q : ℤ) - 2) - ((m : ℤ) - 2) ^ 2 -
            ((q : ℤ) - 2) * ((m : ℤ) ^ 2 - (m : ℤ)) = ((m : ℤ) - 2) * ((q : ℤ) - (m : ℤ)) := by
          ring
        have hnonneg : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((q : ℤ) - (m : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        linarith
      have hm2_le : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
      have h2_le_m2 : 2 ≤ m ^ 2 := by nlinarith
      have hm2_sub_le : (m - 2) ^ 2 ≤ (m ^ 2 - 2) * (q - 2) := by
        have hq1 : 1 ≤ q - 2 := by omega
        have hlt : (m - 2) ^ 2 ≤ m ^ 2 - 2 := by
          have hZ2 : (((m - 2) ^ 2 : ℕ) : ℤ) ≤ ((m ^ 2 - 2 : ℕ) : ℤ) := by
            simp only [Nat.cast_pow, Nat.cast_sub hm, Nat.cast_sub h2_le_m2, Nat.cast_ofNat]
            nlinarith
          exact Int.ofNat_le.mp hZ2
        calc
          (m - 2) ^ 2 ≤ m ^ 2 - 2 := hlt
          _ = (m ^ 2 - 2) * 1 := (mul_one _).symm
          _ ≤ (m ^ 2 - 2) * (q - 2) := Nat.mul_le_mul_left _ hq1
      have hcast :
          (((q - 2) * (m ^ 2 - m) : ℕ) : ℤ) ≤
            (((m ^ 2 - 2) * (q - 2) - (m - 2) ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_sub hm2_sub_le, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q),
          Nat.cast_sub hm2_le, Nat.cast_sub h2_le_m2, Nat.cast_pow, Nat.cast_sub hm,
          Nat.cast_ofNat]
        exact hZ
      exact Int.ofNat_le.mp hcast
    exact (Nat.mul_le_mul_left (q - 2) h1).trans h2
  have h2 : 2 * (q - 2) * pairwiseHammingDistSum A =
      (q - 2) * (2 * pairwiseHammingDistSum A) := by ring
  rw [h2, two_mul_pairwiseHammingDistSum_eq_sum_nonConstantCols, Finset.mul_sum,
    combinatorialRank_def]
  calc
    ∑ i ∈ nonConstantCols A,
        (q - 2) * (m ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2)
      ≤ ∑ _i ∈ nonConstantCols A, ((m ^ 2 - 2) * (q - 2) - (m - 2) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcol i
    _ = (nonConstantCols A).card * ((m ^ 2 - 2) * (q - 2) - (m - 2) ^ 2) := by
        simp [mul_comm]

/-- Real-valued upper bound on combinatorial rank: when `2 ≤ A.card`,
`(combinatorialRank A : ℝ) ≤ (pairwiseHammingDistSum A : ℝ) / ((A.card : ℝ) - 1)`. -/
theorem combinatorialRank_le_div_real [Finite α] (A : Finset (ι → α)) (hm : 2 ≤ A.card) :
    (combinatorialRank A : ℝ) ≤ (pairwiseHammingDistSum A : ℝ) / ((A.card : ℝ) - 1) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hm
    linarith
  rw [le_div_iff₀ hpos]
  have hnat := combinatorialRank_mul_sub_one_le_pairwiseHammingDistSum A
  have hcast :
      ((combinatorialRank A * (A.card - 1) : ℕ) : ℝ) ≤
        ((pairwiseHammingDistSum A : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast

/-- Real-valued lower bound on combinatorial rank when `2 ≤ Fintype.card α` and `1 ≤ A.card`:
`(2 * (Fintype.card α : ℝ) * (pairwiseHammingDistSum A : ℝ)) /
    (((Fintype.card α : ℝ) - 1) * (A.card : ℝ) ^ 2) ≤ (combinatorialRank A : ℝ)`. -/
theorem div_le_combinatorialRank_ge_real [Fintype α] (A : Finset (ι → α))
    (hm : 1 ≤ A.card) (hq : 2 ≤ Fintype.card α) :
    (2 * (Fintype.card α : ℝ) * (pairwiseHammingDistSum A : ℝ)) /
        (((Fintype.card α : ℝ) - 1) * (A.card : ℝ) ^ 2) ≤
      (combinatorialRank A : ℝ) := by
  have hq_real : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hq
  have hm_real : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hm
  have hq1 : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hpos : (0 : ℝ) < ((Fintype.card α : ℝ) - 1) * (A.card : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hnat := two_mul_card_mul_pairwiseHammingDistSum_le A
  have hcast :
      ((2 * Fintype.card α * pairwiseHammingDistSum A : ℕ) : ℝ) ≤
        ((combinatorialRank A * ((Fintype.card α - 1) * A.card ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast

/-- Real-valued lower bound on combinatorial rank when `2 ≤ A.card`, `A.card < Fintype.card α`,
and `2 < Fintype.card α`:
`(2 * ((Fintype.card α : ℝ) - 2) * (pairwiseHammingDistSum A : ℝ)) /
    (((A.card : ℝ) ^ 2 - 2) * ((Fintype.card α : ℝ) - 2) - ((A.card : ℝ) - 2) ^ 2) ≤
  (combinatorialRank A : ℝ)`. -/
theorem div_le_combinatorialRank_lt_real [Fintype α] (A : Finset (ι → α))
    (hm : 2 ≤ A.card) (hmq : A.card < Fintype.card α) (hq : 2 < Fintype.card α) :
    (2 * ((Fintype.card α : ℝ) - 2) * (pairwiseHammingDistSum A : ℝ)) /
        (((A.card : ℝ) ^ 2 - 2) * ((Fintype.card α : ℝ) - 2) - ((A.card : ℝ) - 2) ^ 2) ≤
      (combinatorialRank A : ℝ) := by
  set m := A.card
  set q := Fintype.card α
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hq_real : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpos : (0 : ℝ) < ((m : ℝ) ^ 2 - 2) * ((q : ℝ) - 2) - ((m : ℝ) - 2) ^ 2 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hm2_ge : (2 : ℝ) ≤ (m : ℝ) ^ 2 - 2 := by nlinarith
    have hmul : (m : ℝ) ^ 2 - 2 ≤ ((m : ℝ) ^ 2 - 2) * ((q : ℝ) - 2) :=
      le_mul_of_one_le_right (by linarith) hq1
    nlinarith
  rw [div_le_iff₀ hpos]
  have hnat := two_mul_sub_two_mul_pairwiseHammingDistSum_le A hm hmq hq
  have hm2_le : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
  have h2_le_m2 : 2 ≤ m ^ 2 := by nlinarith
  have hm2_sub_le : (m - 2) ^ 2 ≤ (m ^ 2 - 2) * (q - 2) := by
    have hq1 : 1 ≤ q - 2 := by omega
    have hlt : (m - 2) ^ 2 ≤ m ^ 2 - 2 := by
      have hZ2 : (((m - 2) ^ 2 : ℕ) : ℤ) ≤ ((m ^ 2 - 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_pow, Nat.cast_sub hm, Nat.cast_sub h2_le_m2, Nat.cast_ofNat]
        nlinarith
      exact Int.ofNat_le.mp hZ2
    calc
      (m - 2) ^ 2 ≤ m ^ 2 - 2 := hlt
      _ = (m ^ 2 - 2) * 1 := (mul_one _).symm
      _ ≤ (m ^ 2 - 2) * (q - 2) := Nat.mul_le_mul_left _ hq1
  have hcast :
      ((2 * (q - 2) * pairwiseHammingDistSum A : ℕ) : ℝ) ≤
        ((combinatorialRank A * ((m ^ 2 - 2) * (q - 2) - (m - 2) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub hm2_sub_le,
    Nat.cast_sub h2_le_m2, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_ofNat] at hcast
  exact hcast

end DistanceSumAndBounds

/-! ### 4. Hamming isometry, uniform column distribution, and metric density -/

section MetricDensity

variable {ι α : Type*} [DecidableEq α]

/-- A subset `A : Finset (ι → α)` has uniform column distribution if `Fintype.card α` divides
`A.card` and, for every non-constant column `i` of `A`, every symbol `b : α` occurs
`A.card / Fintype.card α` times in column `i`. -/
def HasUniformColDist [Fintype α] (A : Finset (ι → α)) : Prop :=
  (Fintype.card α ∣ A.card) ∧
    ∀ i : ι, NonConstantCol A i → ∀ b : α, coordSymbolCount A i b = A.card / Fintype.card α

/-- Definitional expansion of `TauCeti.HasUniformColDist`. -/
theorem hasUniformColDist_def [Fintype α] (A : Finset (ι → α)) :
    HasUniformColDist A =
      ((Fintype.card α ∣ A.card) ∧
        ∀ i : ι, NonConstantCol A i → ∀ b : α, coordSymbolCount A i b = A.card / Fintype.card α) :=
  (rfl)

/-- Characterization of `TauCeti.HasUniformColDist`. -/
@[simp, grind =]
theorem hasUniformColDist_iff [Fintype α] (A : Finset (ι → α)) :
    HasUniformColDist A ↔
      (Fintype.card α ∣ A.card) ∧
        ∀ i : ι, NonConstantCol A i → ∀ b : α, coordSymbolCount A i b = A.card / Fintype.card α :=
  Iff.rfl

/-- Kernel-reducible characterization of `TauCeti.HasUniformColDist`. -/
theorem hasUniformColDist_iff_filter_card [Fintype α] (A : Finset (ι → α)) :
    HasUniformColDist A ↔
      (Fintype.card α ∣ A.card) ∧
        ∀ i : ι, (∃ x ∈ A, ∃ y ∈ A, x i ≠ y i) →
          ∀ b : α, (A.filter fun x ↦ x i = b).card = A.card / Fintype.card α := by
  simp only [hasUniformColDist_iff, nonConstantCol_iff, coordSymbolCount_def]

/-- Multiplicative characterization of `TauCeti.HasUniformColDist` when `α` is nonempty. -/
theorem hasUniformColDist_iff_mul [Fintype α] [Nonempty α] (A : Finset (ι → α)) :
    HasUniformColDist A ↔
      (Fintype.card α ∣ A.card) ∧
        ∀ i : ι, NonConstantCol A i → ∀ b : α,
          Fintype.card α * coordSymbolCount A i b = A.card := by
  have hq : 0 < Fintype.card α := Fintype.card_pos
  rw [hasUniformColDist_iff]
  refine and_congr_right fun hdvd ↦ ?_
  refine forall₂_congr fun i _ ↦ forall_congr' fun b ↦ ?_
  constructor
  · intro h
    rw [h, Nat.mul_div_cancel' hdvd]
  · intro h
    exact (Nat.div_eq_of_eq_mul_right hq h.symm).symm

variable [Fintype ι]

/-- Two subsets `A, B : Finset (ι → α)` are Hamming-isometric if there exists a bijection
`φ : A ≃ B` preserving Hamming distance. -/
def IsHammingIsometric (A B : Finset (ι → α)) : Prop :=
  ∃ φ : A ≃ B, ∀ x y : A, hammingDist (φ x : ι → α) (φ y : ι → α) = hammingDist (x : ι → α) y

/-- Definitional expansion of `TauCeti.IsHammingIsometric`. -/
theorem isHammingIsometric_def (A B : Finset (ι → α)) :
    IsHammingIsometric A B =
      (∃ φ : A ≃ B, ∀ x y : A,
        hammingDist (φ x : ι → α) (φ y : ι → α) = hammingDist (x : ι → α) y) := (rfl)

/-- Characterization of `TauCeti.IsHammingIsometric`. -/
@[simp, grind =]
theorem isHammingIsometric_iff (A B : Finset (ι → α)) :
    IsHammingIsometric A B ↔
      ∃ φ : A ≃ B, ∀ x y : A,
        hammingDist (φ x : ι → α) (φ y : ι → α) = hammingDist (x : ι → α) y := Iff.rfl

/-- `TauCeti.IsHammingIsometric` is reflexive. -/
theorem isHammingIsometric_refl (A : Finset (ι → α)) : IsHammingIsometric A A :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

/-- `TauCeti.IsHammingIsometric` is symmetric. -/
theorem isHammingIsometric_symm {A B : Finset (ι → α)} (h : IsHammingIsometric A B) :
    IsHammingIsometric B A := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x y ↦ ?_⟩
  have hxy := hφ (φ.symm x) (φ.symm y)
  simpa using hxy.symm

/-- `TauCeti.IsHammingIsometric` is transitive. -/
theorem isHammingIsometric_trans {A B C : Finset (ι → α)}
    (hAB : IsHammingIsometric A B) (hBC : IsHammingIsometric B C) :
    IsHammingIsometric A C := by
  obtain ⟨φ, hφ⟩ := hAB
  obtain ⟨ψ, hψ⟩ := hBC
  refine ⟨φ.trans ψ, fun x y ↦ ?_⟩
  exact (hψ (φ x) (φ y)).trans (hφ x y)

/-- `IsHammingIsometric A B` holds if and only if the images of `A` and `B` in `Hamming` are
isometric as metric subspaces (`Nonempty (↥A ≃ᵢ ↥B)`). -/
theorem isHammingIsometric_iff_nonempty_isometryEquiv (A B : Finset (ι → α)) :
    IsHammingIsometric A B ↔
      Nonempty
        (↥(Hamming.toHamming '' (A : Set (ι → α))) ≃ᵢ
          ↥(Hamming.toHamming '' (B : Set (ι → α)))) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨{ toEquiv := ?_, isometry_toFun := Isometry.of_dist_eq fun x y ↦ ?_ }⟩
    · refine
        { toFun := fun x ↦
            ⟨Hamming.toHamming (φ ⟨Hamming.ofHamming x.val, by simpa using x.property⟩).val,
              Set.mem_image_of_mem _
                  (φ ⟨Hamming.ofHamming x.val, by simpa using x.property⟩).property⟩
          invFun := fun y ↦
            ⟨Hamming.toHamming (φ.symm ⟨Hamming.ofHamming y.val, by simpa using y.property⟩).val,
              Set.mem_image_of_mem _
                  (φ.symm ⟨Hamming.ofHamming y.val, by simpa using y.property⟩).property⟩
          left_inv := fun x ↦ Subtype.ext (Hamming.ofHamming.injective (funext fun _ ↦ by simp))
          right_inv := fun y ↦ Subtype.ext (Hamming.ofHamming.injective (funext fun _ ↦ by simp)) }
    · simp only [Subtype.dist_eq, Hamming.dist_eq_hammingDist, Nat.cast_inj]
      exact hφ ⟨Hamming.ofHamming x.val, by simpa using x.property⟩
        ⟨Hamming.ofHamming y.val, by simpa using y.property⟩
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · refine
        { toFun := fun x ↦
            ⟨Hamming.ofHamming (e ⟨Hamming.toHamming x.val, Set.mem_image_of_mem _
                x.property⟩).val, by
              have hy := (e ⟨Hamming.toHamming x.val, Set.mem_image_of_mem _ x.property⟩).property
              simpa using hy⟩
          invFun := fun y ↦
            ⟨Hamming.ofHamming (e.symm ⟨Hamming.toHamming y.val, Set.mem_image_of_mem _
                y.property⟩).val, by
              have hx := (e.symm ⟨Hamming.toHamming y.val, Set.mem_image_of_mem _
                  y.property⟩).property
              simpa using hx⟩
          left_inv := fun x ↦ Subtype.ext (funext fun _ ↦ by simp)
          right_inv := fun y ↦ Subtype.ext (funext fun _ ↦ by simp) }
    · intro x y
      have hdist := e.isometry.dist_eq
        ⟨Hamming.toHamming x.val, Set.mem_image_of_mem _ x.property⟩
        ⟨Hamming.toHamming y.val, Set.mem_image_of_mem _ y.property⟩
      simpa [Subtype.dist_eq, Hamming.dist_eq_hammingDist, Nat.cast_inj] using hdist

/-- Hamming-isometric subsets have equal cardinalities. -/
theorem IsHammingIsometric.card_eq {A B : Finset (ι → α)} (h : IsHammingIsometric A B) :
    A.card = B.card := by
  obtain ⟨φ, _⟩ := h
  simpa using Fintype.card_congr φ

/-- Hamming-isometric subsets have equal pairwise Hamming distance sums. -/
theorem IsHammingIsometric.pairwiseHammingDistSum_eq {A B : Finset (ι → α)}
    (h : IsHammingIsometric A B) :
    pairwiseHammingDistSum A = pairwiseHammingDistSum B := by
  obtain ⟨φ, hφ⟩ := h
  have hord : (∑ x ∈ A, ∑ y ∈ A, hammingDist x y) = ∑ x ∈ B, ∑ y ∈ B, hammingDist x y := by
    rw [← Finset.sum_attach A, ← Finset.sum_attach B]
    refine Finset.sum_equiv φ (by simp) fun x _ ↦ ?_
    rw [← Finset.sum_attach A, ← Finset.sum_attach B]
    refine Finset.sum_equiv φ (by simp) fun y _ ↦ ?_
    exact (hφ x y).symm
  have h2A := two_mul_pairwiseHammingDistSum A
  have h2B := two_mul_pairwiseHammingDistSum B
  omega

/-- A subset `A : Finset (ι → α)` is metrically dense if `combinatorialRank A ≤ combinatorialRank B`
for every subset `B : Finset (ι → α)` Hamming-isometric to `A`. -/
def IsMetricallyDense (A : Finset (ι → α)) : Prop :=
  ∀ B : Finset (ι → α), IsHammingIsometric A B → combinatorialRank A ≤ combinatorialRank B

/-- Definitional expansion of `TauCeti.IsMetricallyDense`. -/
theorem isMetricallyDense_def (A : Finset (ι → α)) :
    IsMetricallyDense A =
      (∀ B : Finset (ι → α), IsHammingIsometric A B → combinatorialRank A ≤ combinatorialRank B) :=
  (rfl)

/-- Characterization of `TauCeti.IsMetricallyDense`. -/
@[simp, grind =]
theorem isMetricallyDense_iff (A : Finset (ι → α)) :
    IsMetricallyDense A ↔
      ∀ B : Finset (ι → α), IsHammingIsometric A B → combinatorialRank A ≤ combinatorialRank B :=
  Iff.rfl

/-- Any subset of combinatorial rank `0` (in particular, empty or singleton) is metrically dense. -/
theorem isMetricallyDense_of_combinatorialRank_eq_zero {A : Finset (ι → α)}
    (h : combinatorialRank A = 0) : IsMetricallyDense A := by
  intro B _
  omega

/-- Exact pairwise distance identity for subsets with uniform column distribution:
`2 * Fintype.card α * pairwiseHammingDistSum A =
  combinatorialRank A * ((Fintype.card α - 1) * A.card ^ 2)`. -/
theorem two_mul_card_mul_pairwiseHammingDistSum_eq_of_hasUniformColDist [Fintype α]
    {A : Finset (ι → α)} (huni : HasUniformColDist A) :
    2 * Fintype.card α * pairwiseHammingDistSum A =
      combinatorialRank A * ((Fintype.card α - 1) * A.card ^ 2) := by
  obtain ⟨hdvd, hunif⟩ := huni
  set m := A.card
  set q := Fintype.card α
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · have hm0 : m = 0 := by simpa [hq0] using hdvd
    have hA0 : A = ∅ := Finset.card_eq_zero.mp hm0
    subst hA0
    simp [hq0]
  · have h2 : 2 * q * pairwiseHammingDistSum A = q * (2 * pairwiseHammingDistSum A) := by ring
    rw [h2, two_mul_pairwiseHammingDistSum_eq_sum_nonConstantCols, Finset.mul_sum,
      combinatorialRank_def]
    have hcol : ∀ i ∈ nonConstantCols A,
        q * (m ^ 2 - ∑ a : α, coordSymbolCount A i a ^ 2) = (q - 1) * m ^ 2 := by
      intro i hi
      rw [mem_nonConstantCols] at hi
      have hsum_sq : q * ∑ a : α, coordSymbolCount A i a ^ 2 = m ^ 2 := by
        have hterm : ∀ a : α, coordSymbolCount A i a ^ 2 = (m / q) ^ 2 := fun a ↦ by
          rw [hunif i hi a]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hmq : q * (m / q) = m := Nat.mul_div_cancel' hdvd
        calc
          q * (q * (m / q) ^ 2) = (q * (m / q)) * (q * (m / q)) := by ring
          _ = m * m := by rw [hmq]
          _ = m ^ 2 := (sq m).symm
      have hle : ∑ a : α, coordSymbolCount A i a ^ 2 ≤ m ^ 2 := by
        have h1 : 1 ≤ q := hq_pos
        nlinarith
      rw [Nat.mul_sub, hsum_sq, Nat.sub_one_mul]
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, smul_eq_mul]

/-- Any subset `A : Finset (ι → α)` with uniform column distribution (and
`Fintype.card α ∣ A.card`) is metrically dense. -/
theorem isMetricallyDense_of_hasUniformColDist [Fintype α] {A : Finset (ι → α)}
    (huni : HasUniformColDist A) : IsMetricallyDense A := by
  intro B hAB
  rcases Nat.eq_zero_or_pos (combinatorialRank A) with hr0 | hr_pos
  · exact hr0 ▸ Nat.zero_le _
  · have hA_pos : 0 < A.card := by
      by_contra h0
      have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hAe
      simp at hr_pos
    have hq2 : 2 ≤ Fintype.card α := by
      by_contra hlt
      have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hr_pos
      rw [mem_nonConstantCols] at hi
      obtain ⟨x, _, y, _, hxy⟩ := hi
      exact hxy (Subsingleton.elim _ _)
    have heq : 2 * Fintype.card α * pairwiseHammingDistSum A =
        combinatorialRank A * ((Fintype.card α - 1) * A.card ^ 2) :=
      two_mul_card_mul_pairwiseHammingDistSum_eq_of_hasUniformColDist huni
    have hbound : 2 * Fintype.card α * pairwiseHammingDistSum B ≤
        combinatorialRank B * ((Fintype.card α - 1) * B.card ^ 2) :=
      two_mul_card_mul_pairwiseHammingDistSum_le B
    rw [← hAB.pairwiseHammingDistSum_eq, ← hAB.card_eq, heq] at hbound
    have hpos_factor : 0 < (Fintype.card α - 1) * A.card ^ 2 := by
      have h1 : 0 < Fintype.card α - 1 := by omega
      have h2 : 0 < A.card ^ 2 := Nat.pow_pos hA_pos
      exact Nat.mul_pos h1 h2
    exact Nat.le_of_mul_le_mul_right hbound hpos_factor

private noncomputable def finsetMapEquiv {γ δ : Type*} (S : Finset γ) (f : γ ↪ δ) :
    S ≃ S.map f where
  toFun x := ⟨f x.val, Finset.mem_map_of_mem f x.property⟩
  invFun y := ⟨Classical.choose (Finset.mem_map.mp y.property),
    (Classical.choose_spec (Finset.mem_map.mp y.property)).1⟩
  left_inv x := Subtype.ext (f.injective
    (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem f x.property))).2)
  right_inv y := Subtype.ext (Classical.choose_spec (Finset.mem_map.mp y.property)).2

/-- Coordinate and alphabet equivalences preserve combinatorial rank, uniform column distribution,
and metric density. -/
theorem isMetricallyDense_map_equiv {κ β : Type*} [Fintype κ] [DecidableEq β]
    (eι : ι ≃ κ) (eα : α ≃ β) (A : Finset (ι → α)) :
    IsMetricallyDense (A.map
      ⟨fun x k ↦ eα (x (eι.symm k)), fun x y h ↦ by
        ext i
        have hi := congrFun h (eι i)
        simpa using eα.injective hi⟩) ↔ IsMetricallyDense A := by
  let emb : (ι → α) ↪ (κ → β) :=
    ⟨fun x k ↦ eα (x (eι.symm k)), fun x y h ↦ by
      ext i
      have hi := congrFun h (eι i)
      simpa using eα.injective hi⟩
  let embInv : (κ → β) ↪ (ι → α) :=
    ⟨fun y i ↦ eα.symm (y (eι i)), fun x y h ↦ by
      ext k
      have hk := congrFun h (eι.symm k)
      simpa using eα.symm.injective hk⟩
  have hdist_emb : ∀ x y : ι → α, hammingDist (emb x) (emb y) = hammingDist x y := by
    intro x y
    simp only [hammingDist]
    refine Finset.card_equiv eι.symm fun k ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eα.injective.ne_iff
  have hdist_inv : ∀ x y : κ → β, hammingDist (embInv x) (embInv y) = hammingDist x y := by
    intro x y
    simp only [hammingDist]
    refine Finset.card_equiv eι fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eα.symm.injective.ne_iff
  have hrank_emb : ∀ S : Finset (ι → α), combinatorialRank (S.map emb) = combinatorialRank S := by
    intro S
    simp only [combinatorialRank_def, nonConstantCols_def]
    refine Finset.card_equiv eι.symm fun k ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_map, true_and, emb]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
      exact ⟨x, hx, y, hy, fun h ↦ hxy (congrArg eα h)⟩
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact ⟨emb x, ⟨x, hx, rfl⟩, emb y, ⟨y, hy, rfl⟩, fun h ↦ hxy (eα.injective h)⟩
  have hrank_inv :
      ∀ T : Finset (κ → β), combinatorialRank (T.map embInv) = combinatorialRank T := by
    intro T
    simp only [combinatorialRank_def, nonConstantCols_def]
    refine Finset.card_equiv eι fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_map, true_and, embInv]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
      exact ⟨x, hx, y, hy, fun h ↦ hxy (congrArg eα.symm h)⟩
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact ⟨embInv x, ⟨x, hx, rfl⟩, embInv y, ⟨y, hy, rfl⟩, fun h ↦ hxy (eα.symm.injective h)⟩
  change IsMetricallyDense (A.map emb) ↔ IsMetricallyDense A
  rw [isMetricallyDense_iff, isMetricallyDense_iff]
  constructor
  · intro h B ⟨φ, hφ⟩
    have hiso' : IsHammingIsometric (A.map emb) (B.map emb) := by
      refine ⟨(finsetMapEquiv A emb).symm.trans (φ.trans (finsetMapEquiv B emb)), fun x y ↦ ?_⟩
      have hx : emb ((finsetMapEquiv A emb).symm x).val = x.val :=
        (Classical.choose_spec (Finset.mem_map.mp x.property)).2
      have hy : emb ((finsetMapEquiv A emb).symm y).val = y.val :=
        (Classical.choose_spec (Finset.mem_map.mp y.property)).2
      change hammingDist (emb (φ ((finsetMapEquiv A emb).symm x)).val)
          (emb (φ ((finsetMapEquiv A emb).symm y)).val) = hammingDist x.val y.val
      rw [hdist_emb, hφ, ← hdist_emb, hx, hy]
    have hr := h (B.map emb) hiso'
    rwa [hrank_emb A, hrank_emb B] at hr
  · intro h B' ⟨φ', hφ'⟩
    have hiso' : IsHammingIsometric A (B'.map embInv) := by
      refine ⟨(finsetMapEquiv A emb).trans (φ'.trans (finsetMapEquiv B' embInv)), fun x y ↦ ?_⟩
      change hammingDist (embInv (φ' (finsetMapEquiv A emb x)).val)
          (embInv (φ' (finsetMapEquiv A emb y)).val) = hammingDist x.val y.val
      rw [hdist_inv, hφ']
      exact hdist_emb x.val y.val
    have hr := h (B'.map embInv) hiso'
    rwa [hrank_inv B', ← hrank_emb A] at hr

end MetricDensity

section LinearSubspaces

variable {ι F : Type*} [Field F] [DecidableEq F]

/-- In any linear code `L : LinearCode F ι` over a finite field `F`, every non-constant column
has equal symbol counts across all `b : F`. -/
theorem LinearCode.coordSymbolCount_eq_zero_of_nonConstantCol [Finite ι] [Finite F]
    (L : LinearCode F ι) {j : ι}
    (hj : NonConstantCol (L : Set (ι → F)).toFinite.toFinset j) (b : F) :
    coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j b =
      coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j 0 := by
  rw [LinearCode.nonConstantCol_iff_exists_ne_zero] at hj
  obtain ⟨z, hzL, hzj⟩ := hj
  simp only [coordSymbolCount_def]
  refine Finset.card_bij (fun y _ ↦ y - (b / z j) • z) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hy ⊢
    refine ⟨L.sub_mem hy.1 (L.smul_mem _ hzL), ?_⟩
    simp [hy.2, div_mul_cancel₀ b hzj]
  · intro y₁ _ y₂ _ h
    exact sub_left_inj.mp h
  · intro w hw
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hw
    refine ⟨w + (b / z j) • z, Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr (L.add_mem hw.1 (L.smul_mem _ hzL)), ?_⟩, ?_⟩
    · simp [hw.2, div_mul_cancel₀ b hzj]
    · simp

/-- Any linear code `L : LinearCode F ι` over a finite field `F` with more than one codeword has
uniform column distribution. -/
theorem LinearCode.hasUniformColDist_of_one_lt_card [Finite ι] [Fintype F] (L : LinearCode F ι)
    (hL : 1 < (L : Set (ι → F)).toFinite.toFinset.card) :
    HasUniformColDist (L : Set (ι → F)).toFinite.toFinset := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (pos_combinatorialRank_of_one_lt_card hL)
  rw [mem_nonConstantCols] at hj₀
  have hsum0 : (L : Set (ι → F)).toFinite.toFinset.card =
      Fintype.card F * coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j₀ 0 := by
    have hsum := sum_coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j₀
    have hconst : ∀ b : F, coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j₀ b =
        coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j₀ 0 :=
      fun b ↦ LinearCode.coordSymbolCount_eq_zero_of_nonConstantCol L hj₀ b
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum.symm
  have hdvd : Fintype.card F ∣ (L : Set (ι → F)).toFinite.toFinset.card := ⟨_, hsum0⟩
  refine ⟨hdvd, fun j hj b ↦ ?_⟩
  have hsumj := sum_coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j
  have hconstj : ∀ c : F, coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j c =
      coordSymbolCount (L : Set (ι → F)).toFinite.toFinset j 0 :=
    fun c ↦ LinearCode.coordSymbolCount_eq_zero_of_nonConstantCol L hj c
  simp_rw [hconstj, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsumj
  rw [LinearCode.coordSymbolCount_eq_zero_of_nonConstantCol L hj b]
  exact (Nat.div_eq_of_eq_mul_right Fintype.card_pos hsumj.symm).symm

/-- Every nontrivial linear subspace `L : LinearCode F ι` over a finite field `F` is metrically
dense. -/
theorem LinearCode.isMetricallyDense_of_one_lt_card [Fintype ι] [Finite F] (L : LinearCode F ι)
    (hL : 1 < (L : Set (ι → F)).toFinite.toFinset.card) :
    IsMetricallyDense (L : Set (ι → F)).toFinite.toFinset := by
  have : Fintype F := Fintype.ofFinite F
  exact isMetricallyDense_of_hasUniformColDist (LinearCode.hasUniformColDist_of_one_lt_card L hL)

/-- Every linear subspace `L : LinearCode F ι` over a finite field `F` is metrically dense
(including the zero subspace `⊥`, which has combinatorial rank `0`). -/
theorem LinearCode.isMetricallyDense [Fintype ι] [Finite F] (L : LinearCode F ι) :
    IsMetricallyDense (L : Set (ι → F)).toFinite.toFinset := by
  rcases Nat.lt_trichotomy 1 (L : Set (ι → F)).toFinite.toFinset.card with hgt | heq | hlt
  · exact LinearCode.isMetricallyDense_of_one_lt_card L hgt
  · apply isMetricallyDense_of_combinatorialRank_eq_zero
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp heq.symm
    rw [hx, combinatorialRank_singleton]
  · exfalso
    have hmem : (0 : ι → F) ∈ (L : Set (ι → F)).toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr L.zero_mem
    have hpos : 0 < (L : Set (ι → F)).toFinite.toFinset.card := Finset.card_pos.mpr ⟨0, hmem⟩
    omega

end LinearSubspaces

/-- For every prime power `q`, there exists a finite field `F` of cardinality `q`. -/
theorem exists_field_card_eq_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  rw [isPrimePow_def] at hq
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p k
  let instF : Fintype F := Fintype.ofFinite F
  refine ⟨F, inferInstance, instF, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p k hk.ne'

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

/-- Witness subset `A = {(0,0,0,0), (0,0,1,1), (0,1,0,1), (0,1,1,0)} ⊆ Fin 4 → Fin 2` of
combinatorial rank `3`. -/
def exampleIsoSubsetA : Finset (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]}

/-- Witness subset `B = {(0,0,0,0), (0,0,1,1), (0,1,0,1), (1,0,0,1)} ⊆ Fin 4 → Fin 2` of
combinatorial rank `4`. -/
def exampleIsoSubsetB : Finset (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 0, 1]}

/-- Concrete witness certifying that `exampleIsoSubsetA` and `exampleIsoSubsetB` are isometric
yet have unequal combinatorial ranks (`3` vs `4`), and that `exampleIsoSubsetA` is metrically
dense whereas `exampleIsoSubsetB` is not. -/
theorem exampleIsoSubsetA_and_B_witness :
    IsHammingIsometric exampleIsoSubsetA exampleIsoSubsetB ∧
      combinatorialRank exampleIsoSubsetA = 3 ∧
      combinatorialRank exampleIsoSubsetB = 4 ∧
      IsMetricallyDense exampleIsoSubsetA ∧
      ¬ IsMetricallyDense exampleIsoSubsetB := by
  have hrA : combinatorialRank exampleIsoSubsetA = 3 := by decide
  have hrB : combinatorialRank exampleIsoSubsetB = 4 := by decide
  have huniA : HasUniformColDist exampleIsoSubsetA := by
    rw [hasUniformColDist_iff_filter_card]
    decide
  have hdA : IsMetricallyDense exampleIsoSubsetA := isMetricallyDense_of_hasUniformColDist huniA
  have hiso : IsHammingIsometric exampleIsoSubsetA exampleIsoSubsetB := by
    let vA : Fin 4 → (Fin 4 → Fin 2) :=
      ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]
    let vB : Fin 4 → (Fin 4 → Fin 2) :=
      ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 0, 1]]
    have hvA_mem : ∀ k : Fin 4, vA k ∈ exampleIsoSubsetA := by decide
    have hvB_mem : ∀ k : Fin 4, vB k ∈ exampleIsoSubsetB := by decide
    have hvA_inj : Function.Injective vA := by decide
    have hvB_inj : Function.Injective vB := by decide
    have hvA_surj : ∀ x ∈ exampleIsoSubsetA, ∃ k : Fin 4, vA k = x := by decide
    have hvB_surj : ∀ y ∈ exampleIsoSubsetB, ∃ k : Fin 4, vB k = y := by decide
    have hdist : ∀ j k : Fin 4, hammingDist (vB j) (vB k) = hammingDist (vA j) (vA k) := by decide
    let eA : Fin 4 ≃ exampleIsoSubsetA :=
      { toFun := fun k ↦ ⟨vA k, hvA_mem k⟩
        invFun := fun x ↦ Classical.choose (hvA_surj x.val x.property)
        left_inv := fun k ↦ hvA_inj (Classical.choose_spec (hvA_surj (vA k) (hvA_mem k)))
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hvA_surj x.val x.property)) }
    let eB : Fin 4 ≃ exampleIsoSubsetB :=
      { toFun := fun k ↦ ⟨vB k, hvB_mem k⟩
        invFun := fun y ↦ Classical.choose (hvB_surj y.val y.property)
        left_inv := fun k ↦ hvB_inj (Classical.choose_spec (hvB_surj (vB k) (hvB_mem k)))
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hvB_surj y.val y.property)) }
    refine ⟨eA.symm.trans eB, fun x y ↦ ?_⟩
    have hx : vA (eA.symm x) = x.val := Classical.choose_spec (hvA_surj x.val x.property)
    have hy : vA (eA.symm y) = y.val := Classical.choose_spec (hvA_surj y.val y.property)
    change hammingDist (vB (eA.symm x)) (vB (eA.symm y)) = hammingDist x.val y.val
    rw [hdist (eA.symm x) (eA.symm y), hx, hy]
  have hnotB : ¬ IsMetricallyDense exampleIsoSubsetB := by
    intro hB
    have hle := hB exampleIsoSubsetA (isHammingIsometric_symm hiso)
    omega
  exact ⟨hiso, hrA, hrB, hdA, hnotB⟩

end TauCeti
