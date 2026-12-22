module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Affine Segre Cones, Tensor Rank, Coordinate Identifiability, and Algebraic Terracini Space

This module develops the multilinear and coordinate algebra of pure-tensor cones, canonical
polyadic (CP) tensor rank, rank-one factor identifiability, axial multi-indices, secant dimension
counts, and Terracini's first-order algebraic tangent subspace for indexed tensor products
`⨂[R] i, M i`:

1. Nonzero factor tuples, Segre scaling equivalence, affine/punctured Segre cones, secant loci,
   and CP tensor rank (`PiTensorProduct.SegreScaleEquiv`, `PiTensorProduct.tensorRank`).
2. Coordinate Segre arrays, Euclidean identification, rank-one identifiability up to Segre scaling,
   and axial reconstruction over fields (`PiTensorProduct.coordSegreMap_eq_iff_segreScaleEquiv`).
3. Segre and rank-two secant dimensions, axial multi-indices, and standard rank-two tensors.
4. First-order Segre differential, Terracini's algebraic tangent subspace, kernel and dimension
   formulas over fields, and nontrivial positive and negative witnesses on `Fin 2` factor spaces.

## Main declarations

* `PiTensorProduct.NonzeroFactors`, `PiTensorProduct.SegreScaleEquiv`,
  `PiTensorProduct.segreScaleSetoid`, `PiTensorProduct.segreCone`,
  `PiTensorProduct.puncturedSegreCone`, `PiTensorProduct.HasTensorRankAtMost`,
  `PiTensorProduct.sigmaLocus`, `PiTensorProduct.tensorRank`.
* `PiTensorProduct.coordSegreMap`, `PiTensorProduct.coordSegreMap_zero`,
  `PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap`,
  `PiTensorProduct.piFunEquiv_symm_coordSegreMap`, `PiTensorProduct.coordSegreCone`,
  `PiTensorProduct.zero_mem_coordSegreCone`, `PiTensorProduct.coordPuncturedSegre`,
  `PiTensorProduct.coordSigmaLocus`, `PiTensorProduct.euclideanCoordEquiv`,
  `PiTensorProduct.tprod_eq_tprod_iff_segreScaleEquiv`,
  `PiTensorProduct.coordSegreMap_eq_iff_segreScaleEquiv`,
  `PiTensorProduct.coordSegreMap_eq_mul_prod_div`.
* `PiTensorProduct.segreDim`, `PiTensorProduct.IsAxialIndex`,
  `PiTensorProduct.card_axialIndex_eq_segreDim`, `PiTensorProduct.rankTwoDim`,
  `PiTensorProduct.rankTwoDim_le_prod_card`, `PiTensorProduct.stdRankTwo`.
* `PiTensorProduct.segreSlotLinear`, `PiTensorProduct.segreDifferential`,
  `PiTensorProduct.segreTangentSubspace`, `PiTensorProduct.mem_ker_segreDifferential_iff`,
  `PiTensorProduct.finrank_segreTangentSubspace`, `PiTensorProduct.coordSegreDifferential`.
* `PiTensorProduct.exists_nontrivial_nonzeroFactors`,
  `PiTensorProduct.exists_nontrivial_not_nonzeroFactors`,
  `PiTensorProduct.exists_nontrivial_segreScaleEquiv`,
  `PiTensorProduct.exists_nontrivial_not_segreScaleEquiv`,
  `PiTensorProduct.exists_nontrivial_hasTensorRankAtMost_one`,
  `PiTensorProduct.exists_nontrivial_not_hasTensorRankAtMost_one`,
  `PiTensorProduct.exists_nontrivial_isAxialIndex`,
  `PiTensorProduct.exists_nontrivial_not_isAxialIndex`.
-/

@[expose] public section

open Set
open scoped TensorProduct

namespace PiTensorProduct

/-! ### Nonzero factors, Segre scaling equivalence, Segre cones, and CP tensor rank -/

section SegreScaleAndRank

variable {R : Type*} [CommSemiring R] {ι : Type*}

/-- The locus $\mathcal{H}_* = \{h \in \prod_{i \in \iota} M_i \mid \forall i,\; h_i \neq 0\}$ of
factor tuples with all slot entries nonzero. -/
def NonzeroFactors (M : ι → Type*) [∀ i, Zero (M i)] : Set (∀ i, M i) := {h | ∀ i, h i ≠ 0}

/-- Membership characterization of `PiTensorProduct.NonzeroFactors`. -/
@[simp, grind =]
theorem mem_nonzeroFactors_iff {M : ι → Type*} [∀ i, Zero (M i)] {h : ∀ i, M i} :
    h ∈ NonzeroFactors M ↔ ∀ i, h i ≠ 0 := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.NonzeroFactors`. -/
theorem nonzeroFactors_def (M : ι → Type*) [∀ i, Zero (M i)] :
    NonzeroFactors M = {h | ∀ i, h i ≠ 0} := rfl

variable (R) in
/-- Segre scaling equivalence on factor tuples: `h` and `g` are equivalent over `R` if there exist
scalars `μ : ι → R` with `∏ i, μ i = 1` and `h i = μ i • g i` for every `i : ι`. -/
def SegreScaleEquiv [Fintype ι] {M : ι → Type*} [∀ i, SMul R (M i)] (h g : ∀ i, M i) : Prop :=
  ∃ μ : ι → R, (∏ i, μ i = 1) ∧ ∀ i, h i = μ i • g i

/-- Logical characterization of `PiTensorProduct.SegreScaleEquiv`. -/
@[grind =]
theorem segreScaleEquiv_iff [Fintype ι] {M : ι → Type*} [∀ i, SMul R (M i)] {h g : ∀ i, M i} :
    SegreScaleEquiv R h g ↔ ∃ μ : ι → R, (∏ i, μ i = 1) ∧ ∀ i, h i = μ i • g i := Iff.rfl

/-- Reflexivity of `PiTensorProduct.SegreScaleEquiv`. -/
theorem SegreScaleEquiv.refl [Fintype ι] {M : ι → Type*} [∀ i, MulAction R (M i)]
    (h : ∀ i, M i) : SegreScaleEquiv R h h :=
  ⟨fun _ ↦ 1, by simp, fun i ↦ (one_smul R (h i)).symm⟩

/-- Symmetry of `PiTensorProduct.SegreScaleEquiv` over any commutative semiring `R`, proved
without division via complementary products `ν i = ∏ j ∈ Finset.univ.erase i, μ j`. -/
theorem SegreScaleEquiv.symm [Fintype ι] {M : ι → Type*} [∀ i, MulAction R (M i)]
    {h g : ∀ i, M i} (H : SegreScaleEquiv R h g) : SegreScaleEquiv R g h := by
  classical
  rcases H with ⟨μ, hprod, hμ⟩
  let ν : ι → R := fun i ↦ ∏ j ∈ Finset.univ.erase i, μ j
  have hνμ : ∀ i, ν i * μ i = 1 := fun i ↦
    (mul_comm _ _).trans ((Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i)).trans hprod)
  refine ⟨ν, ?_, fun i ↦ by rw [hμ i, smul_smul, hνμ i, one_smul]⟩
  calc ∏ i, ν i = (∏ i, ν i) * ∏ i, μ i := by rw [hprod, mul_one]
    _ = ∏ i, (ν i * μ i) := Finset.prod_mul_distrib.symm
    _ = 1 := by simp [hνμ]

/-- Transitivity of `PiTensorProduct.SegreScaleEquiv`. -/
theorem SegreScaleEquiv.trans [Fintype ι] {M : ι → Type*} [∀ i, MulAction R (M i)]
    {f g h : ∀ i, M i} (H₁ : SegreScaleEquiv R f g) (H₂ : SegreScaleEquiv R g h) :
    SegreScaleEquiv R f h := by
  rcases H₁ with ⟨μ, hμ_prod, hμ⟩
  rcases H₂ with ⟨ν, hν_prod, hν⟩
  exact ⟨fun i ↦ μ i * ν i, by rw [Finset.prod_mul_distrib, hμ_prod, hν_prod, mul_one],
    fun i ↦ by rw [hμ i, hν i, mul_smul]⟩

variable (R) in
/-- Bundled `Setoid` structure for `PiTensorProduct.SegreScaleEquiv`. -/
def segreScaleSetoid [Fintype ι] (M : ι → Type*) [∀ i, MulAction R (M i)] : Setoid (∀ i, M i) where
  r := SegreScaleEquiv R
  iseqv := ⟨SegreScaleEquiv.refl, SegreScaleEquiv.symm, SegreScaleEquiv.trans⟩

/-- Equivalence-relation characterization for `PiTensorProduct.segreScaleSetoid`. -/
@[simp]
theorem segreScaleSetoid_rel_iff [Fintype ι] {M : ι → Type*} [∀ i, MulAction R (M i)]
    {h g : ∀ i, M i} :
    (segreScaleSetoid R M).r h g ↔ SegreScaleEquiv R h g := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.segreScaleSetoid`. -/
theorem segreScaleSetoid_def [Fintype ι] (M : ι → Type*) [∀ i, MulAction R (M i)] :
    (segreScaleSetoid R M).r = SegreScaleEquiv R := rfl

/-- Segre scaling equivalent factor tuples have equal pure tensor products. -/
theorem SegreScaleEquiv.tprod_eq [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {h g : ∀ i, M i}
    (H : SegreScaleEquiv R h g) : (⨂ₜ[R] i, h i) = ⨂ₜ[R] i, g i := by
  rcases H with ⟨μ, hprod, hμ⟩
  rw [funext hμ, (tprod R).map_smul_univ μ g]
  simp only [RingHom.id_apply, hprod, one_smul]

variable (R) in
/-- The affine Segre cone $\Sigma_1(R, M) = \mathrm{range}(\mathrm{tprod}\ R)$ of pure tensors. -/
def segreCone (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    Set (⨂[R] i, M i) := Set.range (tprod R)

/-- Membership characterization of `PiTensorProduct.segreCone`. -/
@[simp, grind =]
theorem mem_segreCone_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {T : ⨂[R] i, M i} :
    T ∈ segreCone R M ↔ ∃ h : ∀ i, M i, (⨂ₜ[R] i, h i) = T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.segreCone`. -/
theorem segreCone_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    segreCone R M = Set.range (tprod R) := rfl

variable (R) in
/-- The punctured affine Segre cone $\Sigma_{1,*}(R, M) = \mathrm{tprod}(R)(\mathcal{H}_*)$. -/
def puncturedSegreCone (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    Set (⨂[R] i, M i) := tprod R '' NonzeroFactors M

/-- Membership characterization of `PiTensorProduct.puncturedSegreCone`. -/
@[simp, grind =]
theorem mem_puncturedSegreCone_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {T : ⨂[R] i, M i} :
    T ∈ puncturedSegreCone R M ↔ ∃ h ∈ NonzeroFactors M, (⨂ₜ[R] i, h i) = T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.puncturedSegreCone`. -/
theorem puncturedSegreCone_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] : puncturedSegreCone R M = tprod R '' NonzeroFactors M := rfl

variable (R) in
/-- Predicate asserting that `T : ⨂[R] i, M i` is a sum of `r` pure tensors. -/
def HasTensorRankAtMost (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (r : ℕ) (T : ⨂[R] i, M i) : Prop := ∃ f : Fin r → ∀ i, M i, ∑ a : Fin r, (⨂ₜ[R] i, f a i) = T

/-- Logical characterization of `PiTensorProduct.HasTensorRankAtMost`. -/
@[grind =]
theorem hasTensorRankAtMost_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {r : ℕ} {T : ⨂[R] i, M i} :
    HasTensorRankAtMost R M r T ↔
      ∃ f : Fin r → ∀ i, M i, ∑ a : Fin r, (⨂ₜ[R] i, f a i) = T := Iff.rfl

variable (R) in
/-- The secant locus $\Sigma_r(R, M)$ of tensors of rank at most `r`. -/
def sigmaLocus (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (r : ℕ) :
    Set (⨂[R] i, M i) := {T | HasTensorRankAtMost R M r T}

/-- Membership characterization of `PiTensorProduct.sigmaLocus`. -/
@[simp, grind =]
theorem mem_sigmaLocus_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {r : ℕ} {T : ⨂[R] i, M i} : T ∈ sigmaLocus R M r ↔ HasTensorRankAtMost R M r T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.sigmaLocus`. -/
theorem sigmaLocus_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (r : ℕ) : sigmaLocus R M r = {T | HasTensorRankAtMost R M r T} := rfl

variable (R) in
/-- The canonical polyadic (CP) tensor rank $\mathrm{rk}(T)$ of `T : ⨂[R] i, M i`. -/
noncomputable def tensorRank (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (T : ⨂[R] i, M i) : ℕ := sInf {r : ℕ | HasTensorRankAtMost R M r T}

/-- Unfolding definition of `PiTensorProduct.tensorRank`. -/
theorem tensorRank_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (T : ⨂[R] i, M i) : tensorRank R M T = sInf {r : ℕ | HasTensorRankAtMost R M r T} := rfl

/-- A tensor has rank at most `0` if and only if it equals `0`. -/
@[simp high]
theorem hasTensorRankAtMost_zero_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {T : ⨂[R] i, M i} : HasTensorRankAtMost R M 0 T ↔ T = 0 :=
  ⟨fun ⟨_, hf⟩ ↦ by simpa using hf.symm, fun h ↦ h ▸ ⟨Fin.elim0, by simp⟩⟩

/-- The first secant locus `sigmaLocus R M 1` coincides with `PiTensorProduct.segreCone`. -/
@[simp]
theorem sigmaLocus_one_eq_segreCone (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] : sigmaLocus R M 1 = segreCone R M := by
  ext T
  simp only [mem_sigmaLocus_iff, hasTensorRankAtMost_iff, Fin.sum_univ_one, segreCone,
    Set.mem_range]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, hf⟩, fun ⟨m, hm⟩ ↦ ⟨fun _ ↦ m, hm⟩⟩

/-- Over a nonempty index type, every tensor admits a finite pure-tensor decomposition. -/
theorem exists_hasTensorRankAtMost [Nonempty ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (T : ⨂[R] i, M i) : ∃ r : ℕ, HasTensorRankAtMost R M r T := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine PiTensorProduct.induction_on' T (fun c m ↦ ?_) (fun _ _ ⟨rx, fx, hfx⟩ ⟨ry, fy, hfy⟩ ↦ ?_)
  · exact ⟨1, fun _ ↦ Function.update m i₀ (c • m i₀), by simp [MultilinearMap.map_update_smul]⟩
  · exact ⟨rx + ry, Fin.addCases fx fy, by rw [Fin.sum_univ_add, ← hfx, ← hfy]; simp⟩

/-- Monotonicity of `PiTensorProduct.HasTensorRankAtMost` in `r` over a nonempty index type. -/
theorem HasTensorRankAtMost.mono [Nonempty ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : ⨂[R] i, M i}
    (hT : HasTensorRankAtMost R M r₁ T) : HasTensorRankAtMost R M r₂ T := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases hT with ⟨f, rfl⟩
  refine ⟨fun b ↦ if h : b.val < r₁ then f ⟨b.val, h⟩ else 0, ?_⟩
  have hzero : (⨂ₜ[R] i, (0 : M i)) = 0 := by
    have h0 : (0 : ∀ i, M i) = Function.update (0 : ∀ i, M i) i₀ 0 := by simp
    exact (congrArg (tprod R) h0).trans ((tprod R).map_update_zero 0 i₀)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_univ_add]
  have h1 : (∑ a : Fin r₁, ⨂ₜ[R] i,
      (if h : (Fin.castAdd k a).val < r₁ then f ⟨(Fin.castAdd k a).val, h⟩ else 0) i) =
      ∑ a : Fin r₁, ⨂ₜ[R] i, f a i := Finset.sum_congr rfl fun a _ ↦ by simp [a.isLt]
  have h2 : (∑ b : Fin k, ⨂ₜ[R] i,
      (if h : (Fin.natAdd r₁ b).val < r₁ then f ⟨(Fin.natAdd r₁ b).val, h⟩ else 0) i) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [hzero]
  rw [h1, h2, add_zero]

/-- Over a nonempty index type, `tensorRank R M T ≤ r` holds iff `HasTensorRankAtMost R M r T`. -/
theorem tensorRank_le_iff [Nonempty ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {T : ⨂[R] i, M i} {r : ℕ} :
    tensorRank R M T ≤ r ↔ HasTensorRankAtMost R M r T :=
  ⟨fun h ↦ HasTensorRankAtMost.mono h
    (Nat.sInf_mem (s := {k : ℕ | HasTensorRankAtMost R M k T}) (exists_hasTensorRankAtMost T)),
    fun h ↦ Nat.sInf_le h⟩

/-- Over a nonempty index type, `T ∈ sigmaLocus R M r` holds iff `tensorRank R M T ≤ r`. -/
theorem mem_sigmaLocus_iff_tensorRank_le [Nonempty ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {r : ℕ} {T : ⨂[R] i, M i} :
    T ∈ sigmaLocus R M r ↔ tensorRank R M T ≤ r := tensorRank_le_iff.symm

/-- Over a nonempty index type, `0` is the unique tensor of rank `0`. -/
@[simp]
theorem tensorRank_eq_zero_iff [Nonempty ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {T : ⨂[R] i, M i} : tensorRank R M T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tensorRank_le_iff, hasTensorRankAtMost_zero_iff]

end SegreScaleAndRank

/-! ### Coordinate Segre map, Euclidean identification, and rank-one identifiability -/

section CoordSegreAndIdentifiability

variable {R : Type*} [CommSemiring R] {ι : Type*}

variable (R) in
/-- The coordinate Segre map `P(h)_p = ∏ i, h i (p i)`. -/
def coordSegreMap [Fintype ι] (κ : ι → Type*) (h : ∀ i, κ i → R) (p : ∀ i, κ i) : R :=
  ∏ i, h i (p i)

/-- Application formula for `PiTensorProduct.coordSegreMap`. -/
@[simp, grind =]
theorem coordSegreMap_apply [Fintype ι] {κ : ι → Type*} (h : ∀ i, κ i → R) (p : ∀ i, κ i) :
    coordSegreMap R κ h p = ∏ i, h i (p i) := rfl

/-- Unfolding definition of `PiTensorProduct.coordSegreMap`. -/
theorem coordSegreMap_def [Fintype ι] (κ : ι → Type*) (h : ∀ i, κ i → R) :
    coordSegreMap R κ h = fun p ↦ ∏ i, h i (p i) := rfl

/-- Over a nonempty index type, `coordSegreMap` maps the zero factor tuple `0` to `0`. -/
@[simp, grind =]
theorem coordSegreMap_zero [Fintype ι] [Nonempty ι] {κ : ι → Type*} :
    coordSegreMap R κ (0 : ∀ i, κ i → R) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact funext fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ i₀) rfl

/-- `PiTensorProduct.piFunEquiv` sends the pure tensor `⨂ₜ[R] i, h i` to `coordSegreMap R κ h`. -/
@[simp]
theorem piFunEquiv_tprod_eq_coordSegreMap [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    (h : ∀ i, κ i → R) :
    piFunEquiv (R := R) κ (⨂ₜ[R] i, h i) = coordSegreMap R κ h :=
  funext (piFunEquiv_tprod_apply κ h)

/-- `(PiTensorProduct.piFunEquiv κ).symm` sends `coordSegreMap R κ h` back to `⨂ₜ[R] i, h i`. -/
@[simp]
theorem piFunEquiv_symm_coordSegreMap [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    (h : ∀ i, κ i → R) :
    (piFunEquiv (R := R) κ).symm (coordSegreMap R κ h) = ⨂ₜ[R] i, h i :=
  (piFunEquiv (R := R) κ).symm_apply_eq.mpr (piFunEquiv_tprod_eq_coordSegreMap h).symm

variable (R) in
/-- The coordinate Segre cone $\Sigma_1(\kappa) \subseteq (\prod_{i \in \iota} \kappa_i) \to R$. -/
def coordSegreCone [Fintype ι] (κ : ι → Type*) : Set ((∀ i, κ i) → R) :=
  Set.range (coordSegreMap R κ)

/-- Membership characterization of `PiTensorProduct.coordSegreCone`. -/
@[simp, grind =]
theorem mem_coordSegreCone_iff [Fintype ι] {κ : ι → Type*} {T : (∀ i, κ i) → R} :
    T ∈ coordSegreCone R κ ↔ ∃ h : ∀ i, κ i → R, coordSegreMap R κ h = T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.coordSegreCone`. -/
theorem coordSegreCone_def [Fintype ι] (κ : ι → Type*) :
    coordSegreCone R κ = Set.range (coordSegreMap R κ) := rfl

/-- Over a nonempty index type, `0` belongs to `PiTensorProduct.coordSegreCone`. -/
theorem zero_mem_coordSegreCone [Fintype ι] [Nonempty ι] {κ : ι → Type*} :
    (0 : (∀ i, κ i) → R) ∈ coordSegreCone R κ :=
  ⟨0, coordSegreMap_zero⟩

variable (R) in
/-- The punctured coordinate Segre cone $\Sigma_{1,*}(\kappa) = P(\mathcal{H}_*)$. -/
def coordPuncturedSegre [Fintype ι] (κ : ι → Type*) : Set ((∀ i, κ i) → R) :=
  coordSegreMap R κ '' NonzeroFactors (fun i ↦ κ i → R)

/-- Membership characterization of `PiTensorProduct.coordPuncturedSegre`. -/
@[simp, grind =]
theorem mem_coordPuncturedSegre_iff [Fintype ι] {κ : ι → Type*} {T : (∀ i, κ i) → R} :
    T ∈ coordPuncturedSegre R κ ↔
      ∃ h ∈ NonzeroFactors (fun i ↦ κ i → R), coordSegreMap R κ h = T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.coordPuncturedSegre`. -/
theorem coordPuncturedSegre_def [Fintype ι] (κ : ι → Type*) :
    coordPuncturedSegre R κ = coordSegreMap R κ '' NonzeroFactors (fun i ↦ κ i → R) := rfl

variable (R) in
/-- The coordinate secant locus $\Sigma_r(\kappa)$ of sums of `r` pure coordinate tensors. -/
def coordSigmaLocus [Fintype ι] (κ : ι → Type*) (r : ℕ) : Set ((∀ i, κ i) → R) :=
  {T | ∃ f : Fin r → ∀ i, κ i → R, ∑ a : Fin r, coordSegreMap R κ (f a) = T}

/-- Membership characterization of `PiTensorProduct.coordSigmaLocus`. -/
@[simp, grind =]
theorem mem_coordSigmaLocus_iff [Fintype ι] {κ : ι → Type*} {r : ℕ} {T : (∀ i, κ i) → R} :
    T ∈ coordSigmaLocus R κ r ↔
      ∃ f : Fin r → ∀ i, κ i → R, ∑ a : Fin r, coordSegreMap R κ (f a) = T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.coordSigmaLocus`. -/
theorem coordSigmaLocus_def [Fintype ι] (κ : ι → Type*) (r : ℕ) :
    coordSigmaLocus R κ r =
      {T | ∃ f : Fin r → ∀ i, κ i → R, ∑ a : Fin r, coordSegreMap R κ (f a) = T} := rfl

/-- Characterization of `coordSigmaLocus R κ 2` as binary sums `P(x) + P(y)`. -/
theorem mem_coordSigmaLocus_two_iff [Fintype ι] {κ : ι → Type*} {T : (∀ i, κ i) → R} :
    T ∈ coordSigmaLocus R κ 2 ↔
      ∃ x y : ∀ i, κ i → R, coordSegreMap R κ x + coordSegreMap R κ y = T := by
  simp only [coordSigmaLocus, mem_ofPred_eq, Fin.sum_univ_two]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, f 1, hf⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨fun a ↦ if a = 0 then x else y, by simpa using hxy⟩⟩

/-- Inclusion of `coordSegreCone R κ` into `coordSigmaLocus R κ 2` over a nonempty index type. -/
theorem coordSegreCone_subset_coordSigmaLocus_two [Fintype ι] [Nonempty ι] {κ : ι → Type*} :
    coordSegreCone R κ ⊆ coordSigmaLocus R κ 2 := by
  rintro _ ⟨h, rfl⟩
  rw [mem_coordSigmaLocus_two_iff]
  exact ⟨h, 0, by rw [coordSegreMap_zero, add_zero]⟩

/-- Image of `PiTensorProduct.segreCone` under `PiTensorProduct.piFunEquiv`. -/
@[simp]
theorem image_piFunEquiv_segreCone [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)] :
    piFunEquiv (R := R) κ '' segreCone R (fun i ↦ κ i → R) = coordSegreCone R κ := by
  ext T
  simp only [segreCone, coordSegreCone, mem_image, Set.mem_range, exists_exists_eq_and]
  congr! with h; exact piFunEquiv_tprod_eq_coordSegreMap h

/-- Image of `PiTensorProduct.puncturedSegreCone` under `PiTensorProduct.piFunEquiv`. -/
@[simp]
theorem image_piFunEquiv_puncturedSegreCone [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)] :
    piFunEquiv (R := R) κ '' puncturedSegreCone R (fun i ↦ κ i → R) = coordPuncturedSegre R κ := by
  ext T
  simp only [puncturedSegreCone, coordPuncturedSegre, mem_image, exists_exists_and_eq_and]
  congr! with h; exact piFunEquiv_tprod_eq_coordSegreMap h

/-- Image of `PiTensorProduct.sigmaLocus` under `PiTensorProduct.piFunEquiv`. -/
@[simp]
theorem image_piFunEquiv_sigmaLocus [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)] (r : ℕ) :
    piFunEquiv (R := R) κ '' sigmaLocus R (fun i ↦ κ i → R) r = coordSigmaLocus R κ r := by
  ext T; constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, by simp [map_sum]⟩
  · rintro ⟨f, rfl⟩; exact ⟨∑ a, ⨂ₜ[R] i, f a i, ⟨f, rfl⟩, by simp [map_sum]⟩

/-- The `R`-linear span of `PiTensorProduct.segreCone` is the entire indexed tensor product. -/
@[simp]
theorem span_segreCone_eq_top (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    Submodule.span R (segreCone R M) = ⊤ := span_tprod_eq_top

/-- The `R`-linear span of `PiTensorProduct.coordSegreCone` is the entire coordinate array space. -/
@[simp]
theorem span_coordSegreCone_eq_top [Fintype ι] (κ : ι → Type*) [∀ i, Finite (κ i)] :
    Submodule.span R (coordSegreCone R κ) = ⊤ := by
  rw [← image_piFunEquiv_segreCone, ← LinearEquiv.coe_toLinearMap, ← LinearMap.map_span,
    span_segreCone_eq_top, Submodule.map_top, LinearEquiv.range]

end CoordSegreAndIdentifiability

section SegreFieldIdentifiability

variable {K : Type*} [Field K] {ι : Type*}

/-- Identifiability of nonzero pure tensor factors up to Segre scaling over a field `K`: for
`h ∈ NonzeroFactors V`, `(⨂ₜ[K] i, h i) = (⨂ₜ[K] i, g i)` holds iff `SegreScaleEquiv K h g`. -/
theorem tprod_eq_tprod_iff_segreScaleEquiv [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {h g : ∀ i, V i}
    (hh : h ∈ NonzeroFactors V) :
    (⨂ₜ[K] i, h i) = (⨂ₜ[K] i, g i) ↔ SegreScaleEquiv K h g := by
  refine ⟨fun heq ↦ ?_, SegreScaleEquiv.tprod_eq⟩
  classical
  choose α hα using fun i ↦ Module.Projective.exists_dual_eq_one K (hh i)
  have hprod_g : ∏ i, α i (g i) = 1 := by
    simpa [PiTensorProduct.dualDistrib_apply, hα] using
      (congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] i, α i)) heq).symm
  have hαg_ne : ∀ i, α i (g i) ≠ 0 := fun i hi ↦
    one_ne_zero (hprod_g.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  refine ⟨fun i ↦ (α i (g i))⁻¹, by rw [Finset.prod_inv_distrib, hprod_g, inv_one], fun j ↦ ?_⟩
  by_contra hne
  obtain ⟨β, hβ⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hne)
  let ψ : Module.Dual K (V j) := α j (g j) • β - β (g j) • α j
  have heval := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] i, Function.update α j ψ i)) heq
  simp only [PiTensorProduct.dualDistrib_apply] at heval
  have hrhs : (∏ i, Function.update α j ψ i (g i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ψ, mul_comm])
  have hlhs : (∏ i, Function.update α j ψ i (h i)) = ψ (h j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have herase : ∏ i ∈ Finset.univ.erase j, Function.update α j ψ i (h i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), hα i]
    rw [herase, mul_one]
  rw [hlhs, hrhs] at heval
  have hψ_h : α j (g j) * β (h j) - β (g j) = 0 := by simpa [ψ, hα j] using heval
  have hβ_sub : β (h j - (α j (g j))⁻¹ • g j) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul]
    have hmul : α j (g j) * (β (h j) - (α j (g j))⁻¹ * β (g j)) = 0 := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (hαg_ne j), one_mul, hψ_h]
    exact (mul_eq_zero.mp hmul).resolve_left (hαg_ne j)
  exact one_ne_zero (hβ.symm.trans hβ_sub)

/-- Coordinate version of rank-one factor identifiability up to `SegreScaleEquiv` over a field. -/
theorem coordSegreMap_eq_iff_segreScaleEquiv [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    {h g : ∀ i, κ i → K} (hh : h ∈ NonzeroFactors (fun i ↦ κ i → K)) :
    coordSegreMap K κ h = coordSegreMap K κ g ↔ SegreScaleEquiv K h g := by
  rw [← piFunEquiv_tprod_eq_coordSegreMap, ← piFunEquiv_tprod_eq_coordSegreMap,
    (piFunEquiv (R := K) κ).injective.eq_iff, tprod_eq_tprod_iff_segreScaleEquiv hh]

/-- Axial reconstruction formula for a pure coordinate tensor `P(g)` over a field `K` at any anchor
`p₀` with `P(g) p₀ ≠ 0`. -/
theorem coordSegreMap_eq_mul_prod_div [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    {g : ∀ i, κ i → K} {p₀ : ∀ i, κ i} (hne : coordSegreMap K κ g p₀ ≠ 0) (p : ∀ i, κ i) :
    coordSegreMap K κ g p = coordSegreMap K κ g p₀ *
      ∏ i : ι, (coordSegreMap K κ g (Function.update p₀ i (p i)) / coordSegreMap K κ g p₀) := by
  have hgj_ne : ∀ i, g i (p₀ i) ≠ 0 := fun i hi ↦
    hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hterm : ∀ i : ι,
      coordSegreMap K κ g (Function.update p₀ i (p i)) / coordSegreMap K κ g p₀ =
        g i (p i) / g i (p₀ i) := fun i ↦ by
    simp only [coordSegreMap_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have herase : (∏ j ∈ Finset.univ.erase i, g j (Function.update p₀ i (p i) j)) =
        ∏ j ∈ Finset.univ.erase i, g j (p₀ j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (p₀ j)) (Finset.mem_univ i)]
    exact mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hgj_ne j)
  simp_rw [hterm, Finset.prod_div_distrib]
  exact (mul_div_cancel₀ _ hne).symm

/-- Over a field `K` and a finite index type `ι`, `puncturedSegreCone K V = segreCone K V \ {0}`. -/
theorem puncturedSegreCone_eq_diff_zero [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] :
    puncturedSegreCone K V = segreCone K V \ {0} := by
  classical
  cases nonempty_fintype ι
  ext T
  simp only [puncturedSegreCone, segreCone, mem_image, mem_nonzeroFactors_iff, mem_sdiff,
    Set.mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, rfl⟩, tprod_ne_zero_pi_tensor_product hh⟩
  · rintro ⟨⟨h, rfl⟩, hne⟩
    refine ⟨h, fun i hi ↦ hne ?_, rfl⟩
    have hupd : h = Function.update h i 0 := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simp [hj]
    exact hupd ▸ (tprod K).map_update_zero h i

/-- Over a field `K`, `coordPuncturedSegre K κ = coordSegreCone K κ \ {0}`. -/
theorem coordPuncturedSegre_eq_diff_zero [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)] :
    coordPuncturedSegre K κ = coordSegreCone K κ \ {0} := by
  rw [← image_piFunEquiv_puncturedSegreCone, puncturedSegreCone_eq_diff_zero,
    image_sdiff (piFunEquiv (R := K) κ).injective, image_piFunEquiv_segreCone]
  simp

/-- Nonemptiness of `coordPuncturedSegre K κ` when every factor index type `κ i` is nonempty. -/
theorem nonempty_coordPuncturedSegre [Fintype ι] (κ : ι → Type*) [∀ i, Nonempty (κ i)] :
    (coordPuncturedSegre K κ).Nonempty :=
  ⟨coordSegreMap K κ (fun _ _ ↦ 1), fun _ _ ↦ 1,
    fun i hi ↦ one_ne_zero (congrFun hi (Classical.arbitrary (κ i))), rfl⟩

/-- Over a field `K` and a nonempty finite index type `ι`, `tensorRank K V T = 1` iff
`T ∈ puncturedSegreCone K V`. -/
theorem tensorRank_eq_one_iff [Finite ι] [Nonempty ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {T : ⨂[K] i, V i} :
    tensorRank K V T = 1 ↔ T ∈ puncturedSegreCone K V := by
  rw [puncturedSegreCone_eq_diff_zero, mem_sdiff, mem_singleton_iff, ← sigmaLocus_one_eq_segreCone,
    mem_sigmaLocus_iff_tensorRank_le, ← tensorRank_eq_zero_iff]
  omega

/-- Continuous `ℝ`-linear equivalence between `(∀ i, κ i) → ℝ` and `EuclideanSpace ℝ (∀ i, κ i)`. -/
noncomputable def euclideanCoordEquiv (κ : ι → Type*) :
    ((∀ i, κ i) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (∀ i, κ i) := (EuclideanSpace.equiv (∀ i, κ i) ℝ).symm

/-- Forward evaluation of `PiTensorProduct.euclideanCoordEquiv`. -/
@[simp, grind =]
theorem euclideanCoordEquiv_apply {κ : ι → Type*} (T : (∀ i, κ i) → ℝ) (p : ∀ i, κ i) :
    euclideanCoordEquiv κ T p = T p := rfl

/-- Inverse evaluation of `PiTensorProduct.euclideanCoordEquiv`. -/
@[simp, grind =]
theorem euclideanCoordEquiv_symm_apply {κ : ι → Type*} (T : EuclideanSpace ℝ (∀ i, κ i))
    (p : ∀ i, κ i) : (euclideanCoordEquiv κ).symm T p = T p := rfl

/-- Unfolding definition of `PiTensorProduct.euclideanCoordEquiv`. -/
theorem euclideanCoordEquiv_def (κ : ι → Type*) :
    euclideanCoordEquiv κ = (EuclideanSpace.equiv (∀ i, κ i) ℝ).symm := rfl

/-- Over a field `K`, the `K`-linear span of `coordPuncturedSegre K κ` equals the entire coordinate
array space. -/
@[simp]
theorem span_coordPuncturedSegre_eq_top [Fintype ι] (κ : ι → Type*) [∀ i, Finite (κ i)] :
    Submodule.span K (coordPuncturedSegre K κ) = ⊤ := by
  rw [eq_top_iff, ← span_coordSegreCone_eq_top (R := K) κ, Submodule.span_le]
  rintro T ⟨h, rfl⟩
  by_cases h0 : coordSegreMap K κ h = 0
  · rw [h0]; exact Submodule.zero_mem _
  · refine Submodule.subset_span ⟨h, fun i hi ↦ h0 ?_, rfl⟩
    ext p; exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi (p i))

end SegreFieldIdentifiability

/-! ### Segre dimension, axial multi-indices, rank-two secant dimension, and standard witness -/

section SegreAndRankTwoDimensions

/-- Dimension $1 + \sum_{i \in \iota} (|\kappa_i| - 1)$ of the punctured Segre cone. -/
def segreDim {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] : ℕ :=
  1 + ∑ i : ι, (Fintype.card (κ i) - 1)

/-- Unfolding definition of `PiTensorProduct.segreDim`. -/
theorem segreDim_def {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    segreDim κ = 1 + ∑ i : ι, (Fintype.card (κ i) - 1) := rfl

/-- For `K` factors of uniform size `S`, `segreDim` equals `K * (S - 1) + 1`. -/
@[simp]
theorem segreDim_const (K S : ℕ) : segreDim (fun _ : Fin K ↦ Fin S) = K * (S - 1) + 1 := by
  simp [segreDim, Nat.add_comm]

/-- A multi-index `p` is axial relative to `p₀` if `p` differs from `p₀` in at most one slot. -/
def IsAxialIndex {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    (p₀ p : ∀ i, κ i) : Prop := (Finset.univ.filter fun i ↦ p i ≠ p₀ i).card ≤ 1

/-- Membership characterization of `PiTensorProduct.IsAxialIndex`. -/
@[simp, grind =]
theorem isAxialIndex_iff {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    {p₀ p : ∀ i, κ i} :
    IsAxialIndex p₀ p ↔ (Finset.univ.filter fun i ↦ p i ≠ p₀ i).card ≤ 1 := Iff.rfl

/-- Decidability instance for `PiTensorProduct.IsAxialIndex`. -/
instance instDecidablePredIsAxialIndex {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] (p₀ : ∀ i, κ i) : DecidablePred (IsAxialIndex p₀) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ≤ 1))

/-- Every anchor multi-index `p₀` is axial relative to itself. -/
theorem isAxialIndex_self {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    (p₀ : ∀ i, κ i) : IsAxialIndex p₀ p₀ := by simp [IsAxialIndex]

/-- Updating `p₀` in a single slot `i` yields an axial multi-index. -/
theorem isAxialIndex_update {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] (p₀ : ∀ i, κ i) (i : ι) (c : κ i) :
    IsAxialIndex p₀ (Function.update p₀ i c) := by
  rw [IsAxialIndex]
  refine (Finset.card_le_card (s := _) (t := {i}) fun j hj ↦ ?_).trans (by simp)
  rw [Finset.mem_filter] at hj
  rw [Finset.mem_singleton]
  by_contra hne
  exact hj.2 (Function.update_of_ne hne c p₀)

/-- Every axial multi-index either equals `p₀` or updates `p₀` at a single slot. -/
theorem eq_or_exists_update_of_isAxialIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, DecidableEq (κ i)] {p₀ p : ∀ i, κ i} (hp : IsAxialIndex p₀ p) :
    p = p₀ ∨ ∃ i : ι, p i ≠ p₀ i ∧ p = Function.update p₀ i (p i) := by
  by_cases heq : p = p₀
  · exact Or.inl heq
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    refine ⟨i, hi, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]
      by_contra hj
      exact absurd hp (not_le.mpr
        (Finset.one_lt_card.mpr ⟨i, by simp [hi], j, by simp [hj], Ne.symm hji⟩))

/-- The cardinality of the subtype of axial multi-indices around `p₀` equals `segreDim κ`. -/
theorem card_axialIndex_eq_segreDim {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (p₀ : ∀ i, κ i) :
    Fintype.card {p : ∀ i, κ i // IsAxialIndex p₀ p} = segreDim κ := by
  let S : Finset (∀ i, κ i) := Finset.univ.filter (IsAxialIndex p₀)
  have hcard : Fintype.card {p : ∀ i, κ i // IsAxialIndex p₀ p} = S.card :=
    Fintype.card_ofFinset (p := {p : ∀ i, κ i | IsAxialIndex p₀ p}) S
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  rw [hcard]
  let B : ι → Finset (∀ i, κ i) := fun i ↦
    (Finset.univ.erase (p₀ i)).map ⟨Function.update p₀ i, Function.update_injective p₀ i⟩
  have hS : S = insert p₀ (Finset.univ.biUnion B) := by
    ext p
    simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk, and_true]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · rcases eq_or_exists_update_of_isAxialIndex hp with h_eq | ⟨i, hi, hupd⟩
      · exact Or.inl h_eq
      · exact Or.inr ⟨i, p i, hi, hupd.symm⟩
    · rintro (h_eq | ⟨i, c, _, h_eq⟩)
      · rw [h_eq]; exact isAxialIndex_self p₀
      · rw [← h_eq]; exact isAxialIndex_update p₀ i c
  have hp₀_notMem : p₀ ∉ Finset.univ.biUnion B := by
    intro hmem
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase,
      Function.Embedding.coeFn_mk] at hmem
    rcases hmem with ⟨i, c, ⟨hc, _⟩, h_eq⟩
    exact hc (by simpa using congrFun h_eq i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    simp only [B, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
    rintro _ ⟨ci, ⟨hci, _⟩, rfl⟩ ⟨cj, _, h_eq⟩
    have := congrFun h_eq i
    rw [Function.update_self, Function.update_of_ne hij] at this
    exact hci this.symm
  rw [hS, Finset.card_insert_of_notMem hp₀_notMem, Finset.card_biUnion hdisj]
  simp [B, segreDim, Nat.add_comm]

/-- Ambient bound `segreDim κ ≤ ∏ i, Fintype.card (κ i)` when every factor index set is nonempty. -/
theorem segreDim_le_prod_card {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    segreDim κ ≤ ∏ i, Fintype.card (κ i) := by
  classical
  let p₀ : ∀ i, κ i := fun i ↦ Classical.arbitrary (κ i)
  rw [← card_axialIndex_eq_segreDim p₀, ← Fintype.card_pi]
  exact Fintype.card_subtype_le _

/-- Expected smooth dimension of the rank-at-most-two secant locus $\Sigma_2(\kappa)$:
`∑ i, 2 * (Fintype.card (κ i) - 1)` when `Fintype.card ι = 2`, and `2 * segreDim κ` otherwise. -/
def rankTwoDim {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] : ℕ :=
  if Fintype.card ι = 2 then ∑ i : ι, 2 * (Fintype.card (κ i) - 1) else 2 * segreDim κ

/-- Unfolding definition of `PiTensorProduct.rankTwoDim`. -/
theorem rankTwoDim_def {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    rankTwoDim κ =
      if Fintype.card ι = 2 then ∑ i : ι, 2 * (Fintype.card (κ i) - 1) else 2 * segreDim κ := rfl

/-- Formula for `PiTensorProduct.rankTwoDim` when `Fintype.card ι = 2`. -/
theorem rankTwoDim_of_card_eq_two {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) : rankTwoDim κ = ∑ i : ι, 2 * (Fintype.card (κ i) - 1) := by
  simp [rankTwoDim, hι]

/-- Formula for `PiTensorProduct.rankTwoDim` when `Fintype.card ι ≠ 2`. -/
theorem rankTwoDim_of_card_ne_two {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι ≠ 2) : rankTwoDim κ = 2 * segreDim κ := by simp [rankTwoDim, hι]

/-- For `2` factors of uniform size `S`, `rankTwoDim` equals `4 * (S - 1)`. -/
@[simp]
theorem rankTwoDim_const_two (S : ℕ) : rankTwoDim (fun _ : Fin 2 ↦ Fin S) = 4 * (S - 1) := by
  simp [rankTwoDim]; omega

/-- For `K ≠ 2` factors of uniform size `S`, `rankTwoDim` equals `2 * K * (S - 1) + 2`. -/
theorem rankTwoDim_const_of_ne_two {K : ℕ} (hK : K ≠ 2) (S : ℕ) :
    rankTwoDim (fun _ : Fin K ↦ Fin S) = 2 * K * (S - 1) + 2 := by
  rw [rankTwoDim_of_card_ne_two (by simpa using hK), segreDim_const]; ring

/-- Ambient dimension bound `rankTwoDim κ ≤ ∏ i, Fintype.card (κ i)` when `2 ≤ Fintype.card ι` and
`2 ≤ Fintype.card (κ i)` for all `i : ι`. -/
theorem rankTwoDim_le_prod_card {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    rankTwoDim κ ≤ ∏ i, Fintype.card (κ i) := by
  classical
  by_cases h2 : Fintype.card ι = 2
  · simp only [rankTwoDim, h2, ↓reduceIte]
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq h2).symm
    rw [← e.sum_comp (fun i ↦ 2 * (Fintype.card (κ i) - 1)),
      ← e.prod_comp (fun i ↦ Fintype.card (κ i)), Fin.sum_univ_two, Fin.prod_univ_two]
    have ha : 1 ≤ Fintype.card (κ (e 0)) := by have := hκ (e 0); omega
    have hb : 1 ≤ Fintype.card (κ (e 1)) := by have := hκ (e 1); omega
    have ha2 := hκ (e 0); have hb2 := hκ (e 1)
    zify [ha, hb] at ha2 hb2 ⊢; nlinarith
  · rw [rankTwoDim_of_card_ne_two h2, segreDim_def]
    have h3 : 3 ≤ Fintype.card ι := by omega
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let i₀ := e.symm ⟨0, by omega⟩; let i₁ := e.symm ⟨1, by omega⟩; let i₂ := e.symm ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg (Fin.val ∘ e) h; simp [i₀, i₁] at this
    have h02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg (Fin.val ∘ e) h; simp [i₀, i₂] at this
    have h12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg (Fin.val ∘ e) h; simp [i₁, i₂] at this
    let T₃ : Finset ι := {i₀, i₁, i₂}
    have hbase :
        2 * (1 + ∑ i ∈ T₃, (Fintype.card (κ i) - 1)) ≤ ∏ i ∈ T₃, Fintype.card (κ i) := by
      have hi₀_not : i₀ ∉ ({i₁, i₂} : Finset ι) := by simp [h01, h02]
      have hi₁_not : i₁ ∉ ({i₂} : Finset ι) := by simp [h12]
      simp only [T₃, Finset.sum_insert hi₀_not, Finset.sum_insert hi₁_not, Finset.sum_singleton,
        Finset.prod_insert hi₀_not, Finset.prod_insert hi₁_not, Finset.prod_singleton]
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (hκ i₀)
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (hκ i₁)
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (hκ i₂)
      have ha' : Fintype.card (κ i₀) - 1 = 1 + a := by omega
      have hb' : Fintype.card (κ i₁) - 1 = 1 + b := by omega
      have hc' : Fintype.card (κ i₂) - 1 = 1 + c := by omega
      rw [ha', hb', hc', ha, hb, hc]
      have hcalc : (2 + a) * ((2 + b) * (2 + c)) =
          8 + 4 * (a + b + c) + 2 * (a * b + b * c + a * c) + a * b * c := by ring
      rw [hcalc]; omega
    have hind : ∀ R : Finset ι, Disjoint T₃ R →
        2 * (1 + ∑ i ∈ T₃ ∪ R, (Fintype.card (κ i) - 1)) ≤
          ∏ i ∈ T₃ ∪ R, Fintype.card (κ i) := by
      intro R; induction R using Finset.induction_on with
      | empty => simpa using hbase
      | insert r s hrs ih =>
        intro hdisj
        have hr_not : r ∉ T₃ ∪ s := by
          rw [Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_right.mp hdisj (Finset.mem_insert_self r s), hrs⟩
        have ih_s := ih (hdisj.mono_right (Finset.subset_insert r s))
        rw [Finset.union_insert, Finset.sum_insert hr_not, Finset.prod_insert hr_not]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hκ r)
        have hpos : 4 ≤ ∏ i ∈ T₃ ∪ s, Fintype.card (κ i) := by
          have hp1 : 1 ≤ ∑ i ∈ T₃, (Fintype.card (κ i) - 1) := by
            have hi₀_mem : i₀ ∈ T₃ := by simp [T₃]
            have h0_pos : 1 ≤ Fintype.card (κ i₀) - 1 := by have := hκ i₀; omega
            exact h0_pos.trans (Finset.single_le_sum
              (f := fun i ↦ Fintype.card (κ i) - 1) (fun _ _ ↦ Nat.zero_le _) hi₀_mem)
          have hp4 : 4 ≤ ∏ i ∈ T₃, Fintype.card (κ i) := by omega
          exact hp4.trans (Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
            fun j _ _ ↦ by have := hκ j; omega)
        have hkr : Fintype.card (κ r) - 1 = 1 + k := by omega
        rw [hkr, hk]; nlinarith
    have hfull := hind (Finset.univ \ T₃) disjoint_sdiff_self_right
    rwa [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at hfull

/-- Standard rank-two coordinate tensor $P(e_a) + P(e_b)$ associated to multi-indices
`a b : ∀ i, κ i`. -/
def stdRankTwo (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, DecidableEq (κ i)] (a b : ∀ i, κ i) : (∀ i, κ i) → R :=
  coordSegreMap R κ (fun i ↦ Pi.single (a i) 1) + coordSegreMap R κ (fun i ↦ Pi.single (b i) 1)

/-- Coordinate evaluation formula for `PiTensorProduct.stdRankTwo`. -/
@[simp, grind =]
theorem stdRankTwo_apply {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] (a b p : ∀ i, κ i) :
    stdRankTwo R κ a b p =
      (∏ i, Pi.single (M := fun _ ↦ R) (a i) 1 (p i)) +
        ∏ i, Pi.single (M := fun _ ↦ R) (b i) 1 (p i) := rfl

/-- Unfolding definition of `PiTensorProduct.stdRankTwo`. -/
theorem stdRankTwo_def (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, DecidableEq (κ i)] (a b : ∀ i, κ i) :
    stdRankTwo R κ a b =
      coordSegreMap R κ (fun i ↦ Pi.single (a i) 1) +
        coordSegreMap R κ (fun i ↦ Pi.single (b i) 1) := rfl

end SegreAndRankTwoDimensions

/-! ### Algebraic first-order Segre differential and Terracini tangent subspace -/

section SegreDifferentialAndTerracini

variable {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]

variable (R) in
/-- Single-slot `R`-linear insertion `v ↦ ⨂ₜ[R] j, Function.update h i v j` along `h : ∀ i, M i`. -/
def segreSlotLinear (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, M i) (i : ι) : M i →ₗ[R] ⨂[R] j, M j := (tprod R).toLinearMap h i

/-- Evaluation formula for `PiTensorProduct.segreSlotLinear`. -/
@[simp, grind =]
theorem segreSlotLinear_apply {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, M i) (i : ι) (v : M i) :
    segreSlotLinear R M h i v = ⨂ₜ[R] j, Function.update h i v j := rfl

/-- Unfolding definition of `PiTensorProduct.segreSlotLinear`. -/
theorem segreSlotLinear_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, M i) (i : ι) : segreSlotLinear R M h i = (tprod R).toLinearMap h i := rfl

variable [Fintype ι]

variable (R) in
/-- First-order Segre differential `dP_h(w) = ∑ i : ι, ⨂ₜ[R] j, Function.update h i (w i) j`. -/
def segreDifferential (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, M i) : (∀ i, M i) →ₗ[R] ⨂[R] j, M j :=
  ∑ i : ι, (segreSlotLinear R M h i).comp (LinearMap.proj i)

/-- Evaluation formula for `PiTensorProduct.segreDifferential`. -/
@[simp, grind =]
theorem segreDifferential_apply {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h w : ∀ i, M i) :
    segreDifferential R M h w = ∑ i : ι, ⨂ₜ[R] j, Function.update h i (w i) j := by
  simp [segreDifferential]

/-- Unfolding definition of `PiTensorProduct.segreDifferential`. -/
theorem segreDifferential_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, M i) :
    segreDifferential R M h = ∑ i : ι, (segreSlotLinear R M h i).comp (LinearMap.proj i) := rfl

variable (R) in
/-- Terracini's algebraic tangent subspace $\widehat{T}_{P(h)} \Sigma_{1,*} = \mathrm{range}(dP_h)$
inside `⨂[R] j, M j`. -/
def segreTangentSubspace (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, M i) : Submodule R (⨂[R] j, M j) := LinearMap.range (segreDifferential R M h)

/-- Membership characterization of `PiTensorProduct.segreTangentSubspace`. -/
@[simp, grind =]
theorem mem_segreTangentSubspace_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {h : ∀ i, M i} {T : ⨂[R] j, M j} :
    T ∈ segreTangentSubspace R M h ↔ ∃ w : ∀ i, M i, segreDifferential R M h w = T := Iff.rfl

/-- Unfolding definition of `PiTensorProduct.segreTangentSubspace`. -/
theorem segreTangentSubspace_def (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (h : ∀ i, M i) :
    segreTangentSubspace R M h = LinearMap.range (segreDifferential R M h) := rfl

/-- Kernel of `PiTensorProduct.segreDifferential` at `h ∈ NonzeroFactors V` over a field `K`:
`dP_h(w) = 0` iff `w i = μ i • h i` for scalars `μ : ι → K` summing to `0`. -/
theorem mem_ker_segreDifferential_iff {K : Type*} [Field K] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {h : ∀ i, V i}
    (hh : h ∈ NonzeroFactors V) (w : ∀ i, V i) :
    w ∈ LinearMap.ker (segreDifferential K V h) ↔
      ∃ μ : ι → K, (∑ i, μ i = 0) ∧ ∀ i, w i = μ i • h i := by
  constructor
  · intro hw
    rw [LinearMap.mem_ker, segreDifferential_apply] at hw
    choose α hα using fun i ↦ Module.Projective.exists_dual_eq_one K (hh i)
    have hsum : ∑ i, α i (w i) = 0 := by
      have h1 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] j, α j)) hw
      simp only [map_sum, map_zero, PiTensorProduct.dualDistrib_apply] at h1
      have hterm : ∀ i : ι, (∏ j, α j (Function.update h i (w i) j)) = α i (w i) := fun i ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        have herase : ∏ j ∈ Finset.univ.erase i, α j (Function.update h i (w i) j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hα j]
        rw [herase, mul_one]
      simpa [hterm] using h1
    refine ⟨fun i ↦ α i (w i), hsum, fun i ↦ ?_⟩
    by_contra hne
    obtain ⟨β, hβ⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hne)
    let ψ : Module.Dual K (V i) := β - β (h i) • α i
    have h2 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[K] j, Function.update α i ψ j)) hw
    simp only [map_sum, map_zero, PiTensorProduct.dualDistrib_apply] at h2
    rw [Finset.sum_eq_single i] at h2
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self, Function.update_self] at h2
      have herase : ∏ j ∈ Finset.univ.erase i,
          Function.update α i ψ j (Function.update h i (w i) j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hji := Finset.ne_of_mem_erase hj
          rw [Function.update_of_ne hji, Function.update_of_ne hji, hα j]
      rw [herase, mul_one] at h2
      have hβ_sub : β (w i - α i (w i) • h i) = 0 := by simpa [ψ, sub_eq_zero, mul_comm] using h2
      exact one_ne_zero (hβ.symm.trans hβ_sub)
    · intro k _ hki
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Function.update_self, Function.update_of_ne hki.symm]; simp [ψ, hα i])
    · simp
  · rintro ⟨μ, hsum, hμ⟩
    rw [LinearMap.mem_ker, segreDifferential_apply]
    have hterm : ∀ i : ι, (⨂ₜ[K] j, Function.update h i (w i) j) = μ i • (⨂ₜ[K] j, h j) :=
      fun i ↦ by
        rw [hμ i, (tprod K).map_update_smul h i (μ i) (h i), RingHom.id_apply,
          Function.update_eq_self]
    simp_rw [hterm, ← Finset.sum_smul, hsum, zero_smul]

/-- Algebraic Terracini dimension formula over a field `K` and a nonempty finite index type `ι`:
for `h ∈ NonzeroFactors V`, `Module.finrank K (segreTangentSubspace K V h) =
1 + ∑ i : ι, (Module.finrank K (V i) - 1)`. -/
theorem finrank_segreTangentSubspace {K : Type*} [Field K] [Nonempty ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    {h : ∀ i, V i} (hh : h ∈ NonzeroFactors V) :
    Module.finrank K (segreTangentSubspace K V h) =
      1 + ∑ i : ι, (Module.finrank K (V i) - 1) := by
  let sumMap : (ι → K) →ₗ[K] K :=
    { toFun := fun μ ↦ ∑ i, μ i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let emb : (ι → K) →ₗ[K] ∀ i, V i :=
    { toFun := fun μ i ↦ μ i • h i
      map_add' := fun _ _ ↦ by ext i; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_smul] }
  have hemb_inj : Function.Injective emb := fun μ ν hμν ↦
    funext fun i ↦ smul_left_injective K (hh i) (congrFun hμν i)
  have hker_eq : LinearMap.ker (segreDifferential K V h) = (LinearMap.ker sumMap).map emb := by
    ext w; rw [mem_ker_segreDifferential_iff hh]
    simp only [Submodule.mem_map, LinearMap.mem_ker, sumMap, emb, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨μ, h1, h2⟩ ↦ ⟨μ, h1, (funext h2).symm⟩,
      fun ⟨μ, h1, h2⟩ ↦ ⟨μ, h1, fun i ↦ (congrFun h2 i).symm⟩⟩
  have hsum_surj : Function.Surjective sumMap := fun c ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨Function.update (0 : ι → K) i₀ c, ?_⟩
    change ∑ i, Function.update (0 : ι → K) i₀ c i = c
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; exact Function.update_of_ne hj c (0 : ι → K)
    · simp
  have hdim_ker : Module.finrank K (LinearMap.ker (segreDifferential K V h)) + 1 =
      Fintype.card ι := by
    rw [hker_eq, ← (Submodule.equivMapOfInjective emb hemb_inj _).finrank_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [LinearMap.range_eq_top.mpr hsum_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi] at hrn
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker (segreDifferential K V h)
  change Module.finrank K (segreTangentSubspace K V h) + _ = _ at hrn
  rw [Module.finrank_pi_fintype] at hrn
  have hpos : ∀ i : ι, 1 ≤ Module.finrank K (V i) := fun i ↦
    have : Nontrivial (V i) := ⟨⟨h i, 0, hh i⟩⟩
    Module.finrank_pos
  have hadd : (∑ i : ι, (Module.finrank K (V i) - 1)) + Fintype.card ι =
      ∑ i : ι, Module.finrank K (V i) := by
    have hc : (Fintype.card ι : ℕ) = ∑ _ : ι, 1 := by simp
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  omega

variable (R) in
/-- Coordinate first-order Segre differential
`coordSegreDifferential R κ h w p = ∑ i : ι, coordSegreMap R κ (Function.update h i (w i)) p`. -/
noncomputable def coordSegreDifferential (κ : ι → Type*) [∀ i, Finite (κ i)]
    (h : ∀ i, κ i → R) : (∀ i, κ i → R) →ₗ[R] ((∀ i, κ i) → R) :=
  (piFunEquiv (R := R) κ).toLinearMap.comp (segreDifferential R (fun i ↦ κ i → R) h)

/-- Evaluation formula for `PiTensorProduct.coordSegreDifferential`. -/
@[simp, grind =]
theorem coordSegreDifferential_apply {κ : ι → Type*} [∀ i, Finite (κ i)]
    (h w : ∀ i, κ i → R) (p : ∀ i, κ i) :
    coordSegreDifferential R κ h w p =
      ∑ i : ι, coordSegreMap R κ (Function.update h i (w i)) p := by
  simp [coordSegreDifferential, map_sum]

/-- Unfolding definition of `PiTensorProduct.coordSegreDifferential`. -/
theorem coordSegreDifferential_def (κ : ι → Type*) [∀ i, Finite (κ i)] (h : ∀ i, κ i → R) :
    coordSegreDifferential R κ h =
      (piFunEquiv (R := R) κ).toLinearMap.comp (segreDifferential R (fun i ↦ κ i → R) h) := rfl

end SegreDifferentialAndTerracini

/-! ### Nontrivial positive and negative witnesses -/

section NonVacuityWitnesses

/-- Positive non-vacuity witness on `Fin 2 → Fin 2 → ℝ` for `PiTensorProduct.NonzeroFactors`. -/
theorem exists_nontrivial_nonzeroFactors :
    ∃ h : Fin 2 → Fin 2 → ℝ,
      Nontrivial (Fin 2 → Fin 2 → ℝ) ∧ h ∈ NonzeroFactors (fun _ : Fin 2 ↦ Fin 2 → ℝ) :=
  ⟨fun _ _ ↦ 1, inferInstance, fun _ h0 ↦ one_ne_zero (congrFun h0 0)⟩

/-- Negative non-tautology witness on `Fin 2 → Fin 2 → ℝ` for `PiTensorProduct.NonzeroFactors`. -/
theorem exists_nontrivial_not_nonzeroFactors :
    ∃ h : Fin 2 → Fin 2 → ℝ,
      Nontrivial (Fin 2 → Fin 2 → ℝ) ∧ h ∉ NonzeroFactors (fun _ : Fin 2 ↦ Fin 2 → ℝ) :=
  ⟨0, inferInstance, fun h0 ↦ h0 0 rfl⟩

/-- Positive non-vacuity witness on `Fin 2 → ℝ` for `PiTensorProduct.SegreScaleEquiv` with distinct
reciprocal-scaled tuples `(2, 1/2)` and `(1, 1)`. -/
theorem exists_nontrivial_segreScaleEquiv :
    ∃ h g : Fin 2 → ℝ,
      Nontrivial (Fin 2 → ℝ) ∧ h ≠ g ∧ SegreScaleEquiv ℝ h g := by
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 2⁻¹
  let g : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨h, g, inferInstance, ?_, ⟨h, ?_, fun i ↦ by simp [h, g]⟩⟩
  · intro heq
    have h0 := congrFun heq 0
    simp [h, g] at h0
  · simp [Fin.prod_univ_two, h]

/-- Negative non-tautology witness on `Fin 2 → ℝ` for `PiTensorProduct.SegreScaleEquiv`. -/
theorem exists_nontrivial_not_segreScaleEquiv :
    ∃ h g : Fin 2 → ℝ,
      Nontrivial (Fin 2 → ℝ) ∧ ¬ SegreScaleEquiv ℝ h g := by
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let g : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨h, g, inferInstance, ?_⟩
  rintro ⟨μ, hprod, hμ⟩
  have h0 : (2 : ℝ) = μ 0 := by simpa [h, g] using hμ 0
  have h1 : (1 : ℝ) = μ 1 := by simpa [h, g] using hμ 1
  rw [Fin.prod_univ_two, ← h0, ← h1] at hprod
  norm_num at hprod

/-- Positive non-vacuity witness on `⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ)` for
`PiTensorProduct.HasTensorRankAtMost` at rank `1`. -/
theorem exists_nontrivial_hasTensorRankAtMost_one :
    ∃ T : ⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ),
      Nontrivial (⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ)) ∧ T ≠ 0 ∧
        HasTensorRankAtMost ℝ (fun _ : Fin 2 ↦ Fin 2 → ℝ) 1 T := by
  let T : ⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ) := ⨂ₜ[ℝ] _ : Fin 2, fun _ : Fin 2 ↦ (1 : ℝ)
  have hT_ne : T ≠ 0 := tprod_ne_zero_pi_tensor_product fun _ h0 ↦ one_ne_zero (congrFun h0 0)
  exact ⟨T, ⟨⟨T, 0, hT_ne⟩⟩, hT_ne, ⟨fun _ _ _ ↦ 1, by simp [T]⟩⟩

/-- Negative non-tautology witness for `PiTensorProduct.HasTensorRankAtMost` at rank `1`: the
`2 × 2` identity tensor `e₀ ⊗ e₀ + e₁ ⊗ e₁` does not have tensor rank at most `1`. -/
theorem exists_nontrivial_not_hasTensorRankAtMost_one :
    ∃ T : ⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ),
      Nontrivial (⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ)) ∧
        ¬ HasTensorRankAtMost ℝ (fun _ : Fin 2 ↦ Fin 2 → ℝ) 1 T := by
  let e0 : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let e1 : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  let T : ⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ) := (⨂ₜ[ℝ] _ : Fin 2, e0) + (⨂ₜ[ℝ] _ : Fin 2, e1)
  have hne : (⨂ₜ[ℝ] _ : Fin 2, e0) ≠ 0 :=
    tprod_ne_zero_pi_tensor_product fun _ h0 ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e0] using congrFun h0 0)
  refine ⟨T, ⟨⟨_, 0, hne⟩⟩, fun h1 ↦ ?_⟩
  have hmem : piFunEquiv (R := ℝ) (fun _ : Fin 2 ↦ Fin 2) T ∈
      coordSegreCone ℝ (fun _ : Fin 2 ↦ Fin 2) := by
    rw [← image_piFunEquiv_segreCone, ← sigmaLocus_one_eq_segreCone]
    exact mem_image_of_mem _ h1
  rcases hmem with ⟨g, hg⟩
  have h00 := congrFun hg (fun _ : Fin 2 ↦ (0 : Fin 2))
  have h11 := congrFun hg (fun _ : Fin 2 ↦ (1 : Fin 2))
  have h01 := congrFun hg (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 2) else (1 : Fin 2))
  simp only [T, map_add, piFunEquiv_tprod_eq_coordSegreMap, Pi.add_apply, coordSegreMap_apply,
    Fin.prod_univ_two] at h00 h11 h01
  have s01 : e0 (1 : Fin 2) = 0 := by simp [e0]
  have s10 : e1 (0 : Fin 2) = 0 := by simp [e1]
  have s00 : e0 (0 : Fin 2) = 1 := by simp [e0]
  have s11 : e1 (1 : Fin 2) = 1 := by simp [e1]
  have h10_ne : ((1 : Fin 2) = (0 : Fin 2)) = False := by decide
  simp only [↓reduceIte, h10_ne, s00, s11, s01, s10] at h00 h11 h01
  rcases mul_eq_zero.mp (by linarith : g 0 0 * g 1 1 = 0) with h | h
  · linarith [show g 0 0 * g 1 0 = 0 by rw [h, zero_mul]]
  · linarith [show g 0 1 * g 1 1 = 0 by rw [h, mul_zero]]

/-- Positive non-vacuity witness on `Fin 2 → Fin 2` for `PiTensorProduct.IsAxialIndex` with distinct
multi-indices `(0, 0)` and `(1, 0)`. -/
theorem exists_nontrivial_isAxialIndex :
    ∃ p₀ p : Fin 2 → Fin 2,
      Nontrivial (Fin 2 → Fin 2) ∧ p ≠ p₀ ∧ IsAxialIndex p₀ p := by
  let p₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let p : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  refine ⟨p₀, p, inferInstance, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp [p, p₀] at h0
  · rw [isAxialIndex_iff]
    decide

/-- Negative non-tautology witness on `Fin 2 → Fin 2` for `PiTensorProduct.IsAxialIndex` with
`(0, 0)` and `(1, 1)`. -/
theorem exists_nontrivial_not_isAxialIndex :
    ∃ p₀ p : Fin 2 → Fin 2,
      Nontrivial (Fin 2 → Fin 2) ∧ ¬ IsAxialIndex p₀ p := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, inferInstance, ?_⟩
  rw [isAxialIndex_iff]
  decide

end NonVacuityWitnesses

end PiTensorProduct
