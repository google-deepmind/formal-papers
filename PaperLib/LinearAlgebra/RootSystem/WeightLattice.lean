module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

import TauCeti.LinearAlgebra.RootSystem.DominantCone
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Weight Lattices, Fundamental Weights, the Connection Index, and Minuscule Weights

Dualizing the coweight lattice `RootPairing.coweightLattice` along `RootPairing.flip` equips the
weight space `M` of any root pairing `P` over a commutative ring `R` with its integral weight
lattice `P.weightLattice`, the fundamental-weight `R`-basis `b.fundamentalWeightBasis` and
`ℤ`-basis `b.weightLatticeBasis` of a root system, the connection-index determinant formula
`[Λ_W(P) : Λ_R(P)] = |det C(b)|`, and the order-free arithmetic theory of minuscule weights
`P.IsMinusculeWeight` and dominant integral weights `b.IsDominantIntegral`.

## Main declarations

* `RootPairing.weightLattice`, `RootPairing.weightLattice_def`, `RootPairing.mem_weightLattice`,
  `RootPairing.coweightLattice_flip`, `RootPairing.weightLattice_flip`: the weight lattice
  `Λ_W(P) ⊆ M` as a `ℤ`-submodule (`P.flip.coweightLattice`), with membership and flip dualities.
* `RootPairing.root_mem_weightLattice`, `RootPairing.rootSpan_le_weightLattice`,
  `RootPairing.weylGroup_smul_mem_weightLattice`, `RootPairing.weylGroup_smul_sub_mem_rootSpan`:
  crystallographic containment `Λ_R(P) ≤ Λ_W(P)`, Weyl-group stability, and displacement modulo
  `Λ_R(P)`.
* `RootPairing.Base.mem_weightLattice_iff`, `RootPairing.Base.fundamentalWeightBasis`,
  `RootPairing.Base.fundamentalWeightBasis_def`, `RootPairing.Base.fundamentalWeightBasis_repr`,
  `RootPairing.Base.toLinearMap_fundamentalWeightBasis_coroot`,
  `RootPairing.Base.fundamentalWeightBasis_mem_weightLattice`,
  `RootPairing.Base.reflection_fundamentalWeightBasis`,
  `RootPairing.Base.weylVector_eq_sum_fundamentalWeightBasis`: simple-coroot integrality, the
  fundamental-weight `R`-basis `(ϖᵢ)_{i ∈ b.support}`, Kronecker delta pairings, simple reflections
  `sⱼ(ϖᵢ) = ϖᵢ - δ_{i, j} αⱼ`, and `ρ_b = ∑ i, ϖᵢ`.
* `RootPairing.Base.weightLatticeBasis`, `RootPairing.Base.coe_weightLatticeBasis`,
  `RootPairing.Base.weightLatticeBasis_repr`,
  `RootPairing.Base.root_eq_sum_cartanMatrix_smul_fundamentalWeightBasis`,
  `RootPairing.Base.relIndex_rootSpan_weightLattice`: `ℤ`-basis of `P.weightLattice` in
  characteristic zero, Cartan-matrix expansion of simple roots, and `[Λ_W(P) : Λ_R(P)] = |det C|`.
* `RootPairing.IsMinusculeWeight`, `RootPairing.isMinusculeWeight_def`,
  `RootPairing.isMinusculeWeight_iff`, `RootPairing.isMinusculeWeight_iff_mem_pairings`,
  `RootPairing.isMinusculeWeight_zero`, `RootPairing.IsMinusculeWeight.mem_weightLattice`,
  `RootPairing.IsMinusculeWeight.neg`, `RootPairing.isMinusculeWeight_neg_iff`,
  `RootPairing.IsMinusculeWeight.reflection`, `RootPairing.IsMinusculeWeight.weylGroup_smul`,
  `RootPairing.isMinusculeWeight_weylGroup_smul_iff`,
  `RootPairing.eq_zero_of_mem_rootSpan_of_isMinusculeWeight`: minuscule weights, symmetry
  permanence, and order-free triviality on `P.rootSpan ℤ`.
* `RootPairing.Base.IsDominantIntegral`, `RootPairing.Base.isDominantIntegral_def`,
  `RootPairing.Base.isDominantIntegral_iff`, `RootPairing.Base.isDominantIntegral_zero`,
  `RootPairing.Base.IsDominantIntegral.mem_weightLattice`,
  `RootPairing.Base.isDominantIntegral_fundamentalWeightBasis`,
  `RootPairing.Base.eq_of_isDominantIntegral_of_isMinusculeWeight_of_sub_mem_rootSpan`,
  `RootPairing.Base.exists_weylGroup_smul_isDominantIntegral`,
  `RootPairing.Base.isMinusculeWeight_iff_forall_eq_of_isDominantIntegral`,
  `RootPairing.Base.isMinusculeWeight_iff_eq_zero_or_coroot'_highestRoot_flip_eq_one`: order-free
  dominant integral weights, coset uniqueness, Weyl orbit dominance, Stembridge's minimality
  characterization, and the highest-coroot criterion.
* `TauCeti.DynkinType.fundamentalWeightBasis_rationalBase_A_two`,
  `TauCeti.DynkinType.isMinusculeWeight_fundamentalWeight_A_two`,
  `TauCeti.DynkinType.not_isDominantIntegral_neg_fundamentalWeight_A_two`,
  `TauCeti.DynkinType.not_isMinusculeWeight_highestRoot_A_two`,
  `TauCeti.DynkinType.not_isMinusculeWeight_two_smul_fundamentalWeight_A_two`,
  `TauCeti.DynkinType.relIndex_rootSpan_weightLattice_A_two`: `A₂` witnesses on `Fin 2 → ℚ`.

## References

* Chuanzhong Li, Zhisheng Liu, Bao Shou, *Inner Product in Highest-Weight Representation*,
  arXiv:1803.02679 (2018) (source licensed under CC0 1.0).
-/

public section

open Module Submodule

namespace RootPairing

/-! ### Weight Lattice and Weyl Group Action -/

section WeightLattice

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The **weight lattice** `Λ_W(P)` of a root pairing `P` inside its weight space `M`: the
`ℤ`-submodule of weights `x ∈ M` whose pairing with every coroot is an integer cast in `R`,
defined as the coweight lattice of the dual pairing `P.flip`. -/
def weightLattice : Submodule ℤ M := P.flip.coweightLattice

/-- Definitional identity identifying `P.weightLattice` with `P.flip.coweightLattice`. -/
lemma weightLattice_def : P.weightLattice = P.flip.coweightLattice := (rfl)

/-- A weight `x ∈ M` belongs to `P.weightLattice` if and only if every coroot functional takes an
integer value at `x`. -/
@[simp, grind =]
theorem mem_weightLattice {x : M} :
    x ∈ P.weightLattice ↔ ∀ i, ∃ z : ℤ, P.coroot' i x = z :=
  P.flip.mem_coweightLattice

/-- The coweight lattice of the flipped pairing `P.flip` is the weight lattice of `P`. -/
@[simp]
theorem coweightLattice_flip : P.flip.coweightLattice = P.weightLattice := (rfl)

/-- The weight lattice of the flipped pairing `P.flip` is the coweight lattice of `P`. -/
@[simp]
theorem weightLattice_flip : P.flip.weightLattice = P.coweightLattice := (rfl)

/-- Every root of a crystallographic root pairing lies in the weight lattice. -/
theorem root_mem_weightLattice [P.IsCrystallographic] (i : ι) :
    P.root i ∈ P.weightLattice :=
  P.flip.coroot_mem_coweightLattice i

/-- For a crystallographic root pairing, the root lattice `P.rootSpan ℤ` is a sublattice of the
weight lattice `P.weightLattice`. -/
theorem rootSpan_le_weightLattice [P.IsCrystallographic] :
    P.rootSpan ℤ ≤ P.weightLattice :=
  P.flip.corootSpan_le_coweightLattice

private lemma weightEquiv_mem_closure_range_flip_coreflection (w : P.weylGroup) :
    (w : P.Aut).weightEquiv ∈ Subgroup.closure (Set.range P.flip.coreflection) := by
  have hrange : Subgroup.closure (Set.range P.flip.coreflection) =
      Subgroup.closure (Set.range P.reflection) := rfl
  rw [hrange, ← P.range_weylGroup_weightHom]
  exact ⟨w, rfl⟩

/-- The Weyl group `P.weylGroup` preserves the weight lattice `P.weightLattice`. -/
theorem weylGroup_smul_mem_weightLattice (w : P.weylGroup) {x : M} (hx : x ∈ P.weightLattice) :
    w • x ∈ P.weightLattice :=
  P.flip.mem_coweightLattice_of_mem_closure_range_coreflection
    (P.weightEquiv_mem_closure_range_flip_coreflection w) hx

/-- Every Weyl group element `w ∈ P.weylGroup` displaces any weight `x ∈ P.weightLattice` by an
element `w • x - x` of the root lattice `P.rootSpan ℤ`. -/
theorem weylGroup_smul_sub_mem_rootSpan (w : P.weylGroup) {x : M} (hx : x ∈ P.weightLattice) :
    w • x - x ∈ P.rootSpan ℤ :=
  P.flip.sub_mem_corootSpan_of_mem_closure_range_coreflection
    (P.weightEquiv_mem_closure_range_flip_coreflection w) hx

end WeightLattice

/-! ### Fundamental Weights and the Connection Index -/

namespace Base

section PairingBase

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Relative to any base `b` of `P`, a weight `x ∈ M` lies in `P.weightLattice` if and only if
every simple coroot `αᵢ^∨` (`i ∈ b.support`) takes an integer value at `x`. -/
theorem mem_weightLattice_iff {x : M} :
    x ∈ P.weightLattice ↔ ∀ i : b.support, ∃ z : ℤ, P.coroot' i x = z :=
  b.flip.mem_coweightLattice_iff

end PairingBase

section FundamentalWeights

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base)

/-- The **fundamental weights** `(ϖᵢ)_{i ∈ b.support}` of a base `b` of a root system `P`: the
`R`-basis of the weight space `M` dual to the simple coroots, defined as the fundamental coweights
of the dual base `b.flip`. -/
noncomputable def fundamentalWeightBasis : Basis b.support R M :=
  b.flip.fundamentalCoweightBasis

/-- Definitional identity identifying `b.fundamentalWeightBasis` with
`b.flip.fundamentalCoweightBasis`. -/
lemma fundamentalWeightBasis_def :
    b.fundamentalWeightBasis = b.flip.fundamentalCoweightBasis := (rfl)

/-- The `i`-th coordinate of a weight `x ∈ M` in the fundamental-weight basis is its pairing
`P.coroot' i x` with the `i`-th simple coroot. -/
@[simp]
theorem fundamentalWeightBasis_repr (x : M) (i : b.support) :
    b.fundamentalWeightBasis.repr x i = P.coroot' i x :=
  b.flip.fundamentalCoweightBasis_repr x i

/-- Fundamental weights pair with simple coroots by the Kronecker delta,
`⟨ϖᵢ, αⱼ^∨⟩ = δ_{i, j}`. -/
@[simp, grind =]
theorem toLinearMap_fundamentalWeightBasis_coroot [DecidableEq ι] (i j : b.support) :
    P.toLinearMap (b.fundamentalWeightBasis i) (P.coroot j) = if i = j then 1 else 0 :=
  (b.flip.root'_fundamentalCoweightBasis j i).trans (if_congr (P := j = i) eq_comm rfl rfl)

/-- Every fundamental weight belongs to the weight lattice `P.weightLattice`. -/
theorem fundamentalWeightBasis_mem_weightLattice (i : b.support) :
    b.fundamentalWeightBasis i ∈ P.weightLattice :=
  b.flip.fundamentalCoweightBasis_mem_coweightLattice i

/-- A simple reflection `P.reflection j` fixes `b.fundamentalWeightBasis i` for `i ≠ j` and
subtracts the simple root `P.root j` when `i = j`. -/
theorem reflection_fundamentalWeightBasis [DecidableEq ι] (i j : b.support) :
    P.reflection j (b.fundamentalWeightBasis i) =
      b.fundamentalWeightBasis i - if i = j then P.root j else 0 := by
  rw [P.reflection_apply, LinearMap.flip_apply, toLinearMap_fundamentalWeightBasis_coroot]
  split_ifs <;> simp

/-- For a finite reduced crystallographic root system over a characteristic-zero integral domain
with `2` invertible, the Weyl vector `ρ_b` equals the sum of the fundamental weights. -/
theorem weylVector_eq_sum_fundamentalWeightBasis [Finite ι] [CharZero R] [IsDomain R]
    [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced] :
    TauCeti.weylVector P b = ∑ i : b.support, b.fundamentalWeightBasis i := by
  refine b.fundamentalWeightBasis.ext_elem fun j ↦ ?_
  classical
  rw [fundamentalWeightBasis_repr, TauCeti.coroot'_weylVector P b j.property, map_sum]
  simp [Finsupp.single_apply]

/-- Every simple root `αᵢ` (`i ∈ b.support`) of a crystallographic root system expands in the
fundamental weights with coefficients given by the `i`-th row of the Cartan matrix `C(b)`. -/
theorem root_eq_sum_cartanMatrix_smul_fundamentalWeightBasis [P.IsCrystallographic]
    (i : b.support) :
    P.root i = ∑ j : b.support, b.cartanMatrix i j • b.fundamentalWeightBasis j := by
  refine b.fundamentalWeightBasis.ext_elem fun j ↦ ?_
  classical
  simp [Finsupp.single_apply, cartanMatrix, cartanMatrixIn_def, ← P.algebraMap_pairingIn ℤ]

end FundamentalWeights

section WeightLatticeBasis

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base)

/-- Over a ring `R` of characteristic zero, the fundamental weights of `b` form a `ℤ`-basis of the
weight lattice `P.weightLattice`. -/
noncomputable def weightLatticeBasis : Basis b.support ℤ P.weightLattice :=
  b.flip.coweightLatticeBasis

/-- Coercing the `i`-th basis vector of `b.weightLatticeBasis` to `M` recovers the `i`-th
fundamental weight `b.fundamentalWeightBasis i`. -/
@[simp]
theorem coe_weightLatticeBasis (i : b.support) :
    (b.weightLatticeBasis i : M) = b.fundamentalWeightBasis i :=
  b.flip.coe_coweightLatticeBasis i

/-- Casting the `i`-th `ℤ`-coordinate of `x ∈ P.weightLattice` in `b.weightLatticeBasis` to `R`
gives its simple-coroot pairing `P.coroot' i x`. -/
@[simp]
theorem weightLatticeBasis_repr (x : P.weightLattice) (i : b.support) :
    (b.weightLatticeBasis.repr x i : R) = P.coroot' i x :=
  b.flip.coweightLatticeBasis_repr x i

/-- **The connection index theorem**: for a crystallographic root system `P` over a ring of
characteristic zero, the index `[Λ_W(P) : Λ_R(P)]` of the root lattice in the weight lattice
equals `|det C(b)|`, the absolute value of the determinant of the Cartan matrix of `b`. -/
theorem relIndex_rootSpan_weightLattice [DecidableEq ι] [P.IsCrystallographic] :
    (P.rootSpan ℤ).toAddSubgroup.relIndex P.weightLattice.toAddSubgroup =
      b.cartanMatrix.det.natAbs := by
  have h := b.flip.relIndex_corootSpan_coweightLattice
  rw [coweightLattice_flip] at h
  change (P.rootSpan ℤ).toAddSubgroup.relIndex P.weightLattice.toAddSubgroup =
    b.flip.cartanMatrix.det.natAbs at h
  rw [h]
  congr 1
  have hflip : b.flip.cartanMatrix =
      b.cartanMatrix.transpose.submatrix b.flipSupportEquiv b.flipSupportEquiv := by
    ext i j
    exact b.cartanMatrix_flip i j
  rw [hflip, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

end WeightLatticeBasis

end Base

/-! ### Minuscule Weights and Root-Lattice Triviality -/

section MinusculeBasic

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- A weight `x ∈ M` is a **minuscule weight** of `P` if for every root index `i : ι` there exists
an integer `z` with `|z| ≤ 1` (equivalently `z ∈ {-1, 0, 1}`) such that `P.coroot' i x = z`. -/
def IsMinusculeWeight (x : M) : Prop :=
  ∀ i : ι, ∃ z : ℤ, |z| ≤ 1 ∧ P.coroot' i x = z

/-- Definitional unfolding of `RootPairing.IsMinusculeWeight`. -/
lemma isMinusculeWeight_def (x : M) :
    P.IsMinusculeWeight x = ∀ i : ι, ∃ z : ℤ, |z| ≤ 1 ∧ P.coroot' i x = z := (rfl)

/-- Characterization of `P.IsMinusculeWeight x` by bounded integer coroot pairings. -/
@[simp, grind =]
theorem isMinusculeWeight_iff {x : M} :
    P.IsMinusculeWeight x ↔ ∀ i : ι, ∃ z : ℤ, |z| ≤ 1 ∧ P.coroot' i x = z := Iff.rfl

/-- Equivalent formulation of `P.IsMinusculeWeight x` asserting that every coroot pairing is cast
from `{-1, 0, 1} ⊆ ℤ`. -/
theorem isMinusculeWeight_iff_mem_pairings {x : M} :
    P.IsMinusculeWeight x ↔ ∀ i : ι, ∃ z ∈ ({-1, 0, 1} : Set ℤ), P.coroot' i x = z := by
  refine forall_congr' fun i ↦ exists_congr fun z ↦ and_congr_left' ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, abs_le]
  omega

/-- The zero weight is minuscule for every root pairing. -/
@[grind .]
theorem isMinusculeWeight_zero : P.IsMinusculeWeight 0 := fun _ ↦ ⟨0, by norm_num, by simp⟩

variable {P}

/-- Every minuscule weight belongs to the weight lattice `P.weightLattice`. -/
theorem IsMinusculeWeight.mem_weightLattice {x : M} (hx : P.IsMinusculeWeight x) :
    x ∈ P.weightLattice :=
  P.mem_weightLattice.2 fun i ↦
    let ⟨z, _, hz⟩ := hx i
    ⟨z, hz⟩

/-- Minuscule weights are preserved under negation. -/
theorem IsMinusculeWeight.neg {x : M} (hx : P.IsMinusculeWeight x) :
    P.IsMinusculeWeight (-x) := fun i ↦ by
  obtain ⟨z, hz1, hz⟩ := hx i
  exact ⟨-z, by simpa using hz1, by rw [map_neg, hz, Int.cast_neg]⟩

/-- Negating a weight preserves and reflects minusculeness. -/
theorem isMinusculeWeight_neg_iff {x : M} :
    P.IsMinusculeWeight (-x) ↔ P.IsMinusculeWeight x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, IsMinusculeWeight.neg⟩

/-- Minuscule weights are preserved by every root reflection `P.reflection j`. -/
theorem IsMinusculeWeight.reflection {x : M} (hx : P.IsMinusculeWeight x) (j : ι) :
    P.IsMinusculeWeight (P.reflection j x) := fun i ↦ by
  rw [P.coroot'_reflection]
  exact hx (P.reflectionPerm j i)

/-- Minuscule weights are preserved by the action of the Weyl group `P.weylGroup`. -/
theorem IsMinusculeWeight.weylGroup_smul {x : M} (hx : P.IsMinusculeWeight x) (w : P.weylGroup) :
    P.IsMinusculeWeight (w • x) := fun i ↦ by
  have h := P.coroot'_weylGroupToPerm_smul w ((P.weylGroupToPerm w).symm i) x
  rw [_root_.Equiv.apply_symm_apply] at h
  rw [h]
  exact hx _

/-- Acting by `w : P.weylGroup` preserves and reflects minusculeness. -/
theorem isMinusculeWeight_weylGroup_smul_iff (w : P.weylGroup) {x : M} :
    P.IsMinusculeWeight (w • x) ↔ P.IsMinusculeWeight x :=
  ⟨fun h ↦ inv_smul_smul w x ▸ h.weylGroup_smul w⁻¹, fun h ↦ h.weylGroup_smul w⟩

end MinusculeBasic

section MinusculeRootSpan

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsCrystallographic]

private lemma two_mul_posRootForm_posForm_rootSpanMem_apply [Fintype ι] (j : ι)
    (x₀ : P.rootSpan ℤ) :
    2 * (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ j) x₀ =
      (P.posRootForm ℤ).rootLength j * P.coroot'In ℤ j x₀ := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  have h1 := P.flip.two_mul_corootForm_coroot_apply j (x₀ : M)
  change 2 * P.RootForm (P.root j) x₀ = P.RootForm (P.root j) (P.root j) * P.coroot' j x₀ at h1
  simp only [map_mul, map_ofNat, RootPositiveForm.algebraMap_posForm,
    RootPositiveForm.algebraMap_rootLength, algebraMap_coroot'In_apply]
  exact h1

private lemma sum_zsmul_root_eq_zero_of_forall_mul_coroot'In_nonpos [IsDomain R] [Fintype ι]
    (c : ι → ℤ)
    (h : ∀ j, c j * P.coroot'In ℤ j (∑ k, c k • P.rootSpanMem ℤ k) ≤ 0) :
    ∑ k, c k • P.root k = 0 := by
  set x₀ : P.rootSpan ℤ := ∑ k, c k • P.rootSpanMem ℤ k with hx₀
  have hx₀_le : 2 * (P.posRootForm ℤ).posForm x₀ x₀ ≤ 0 := by
    conv_lhs => enter [2, 1]; rw [hx₀]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, Int.zsmul_eq_mul,
      Finset.mul_sum, mul_left_comm (2 : ℤ), two_mul_posRootForm_posForm_rootSpanMem_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hlen : 0 ≤ (P.posRootForm ℤ).rootLength j := ((P.posRootForm ℤ).rootLength_pos j).le
    have hmul : (P.posRootForm ℤ).rootLength j * (c j * P.coroot'In ℤ j x₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlen (h j)
    linarith
  have hx₀_eq : x₀ = 0 := by
    by_contra hne
    have hpos := P.posRootForm_posForm_pos_of_ne_zero ℤ hne
    omega
  simpa [hx₀] using congrArg Subtype.val hx₀_eq

private lemma sum_zsmul_root_eq_zero_of_isMinusculeWeight [IsDomain R] [Fintype ι] (n : ℕ)
    (c : ι → ℤ) (hn : ∑ j, (c j).natAbs = n)
    (h : P.IsMinusculeWeight (∑ k, c k • P.root k)) :
    ∑ k, c k • P.root k = 0 := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  classical
  set x := ∑ k, c k • P.root k with hx
  have hmin : P.IsMinusculeWeight x := h
  choose z hz1 hz using h
  by_cases hpos : ∃ j, 0 < c j * z j
  · obtain ⟨j, hj⟩ := hpos
    set c' := c - Pi.single j (z j)
    have hc' : ∑ k, (c' k).natAbs < n := by
      rw [← hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have herase : ∑ k ∈ Finset.univ.erase j, (c' k).natAbs =
          ∑ k ∈ Finset.univ.erase j, (c k).natAbs :=
        Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.ne_of_mem_erase hk]
      rw [herase, add_lt_add_iff_right]
      simp only [c', Pi.sub_apply, Pi.single_eq_same]
      have hz0 : z j ≠ 0 := by rintro h0; simp [h0] at hj
      have hzb := abs_le.mp (hz1 j)
      rcases (by omega : z j = 1 ∨ z j = -1) with h1 | h1 <;> rw [h1] at hj ⊢ <;> omega
    have hu : ∑ k, c' k • P.root k = P.reflection j x := by
      simp [c', sub_smul, Finset.sum_sub_distrib, reflection_apply, ← hx, hz j,
        Int.cast_smul_eq_zsmul, Pi.single_apply, ite_smul]
    have h0 := ih _ hc' c' rfl (hu.symm ▸ hmin.reflection j)
    rw [hu, map_eq_zero_iff _ (P.reflection j).injective] at h0
    have hzj := hz j
    rw [h0, map_zero, eq_comm, Int.cast_eq_zero] at hzj
    simp [hzj] at hj
  · simp only [not_exists, not_lt] at hpos
    refine P.sum_zsmul_root_eq_zero_of_forall_mul_coroot'In_nonpos c fun j ↦ ?_
    have hzj : P.coroot'In ℤ j (∑ k, c k • P.rootSpanMem ℤ k) = z j := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      rw [P.algebraMap_coroot'In_apply]
      simpa [← hx] using hz j
    rw [hzj]
    exact hpos j

/-- **Zero is the unique minuscule weight in the root lattice**: for a finite crystallographic
root pairing `P` over an integral domain `R` of characteristic zero (with no order assumption on
`R`), any minuscule weight `x ∈ P.rootSpan ℤ` equals `0`. -/
theorem eq_zero_of_mem_rootSpan_of_isMinusculeWeight [IsDomain R] [Finite ι] {x : M}
    (hx : x ∈ P.rootSpan ℤ) (hmin : P.IsMinusculeWeight x) : x = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
  exact P.sum_zsmul_root_eq_zero_of_isMinusculeWeight _ c rfl hmin

end MinusculeRootSpan

/-! ### Dominant Integral Weights and Stembridge's Characterizations -/

namespace Base

section DominantIntegralBasic

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- A weight `x ∈ M` is **dominant integral** relative to a base `b` if every simple coroot
`αᵢ^∨` (`i ∈ b.support`) pairs with `x` to a natural-number cast in `R`. -/
def IsDominantIntegral (x : M) : Prop :=
  ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R)

/-- Definitional unfolding of `RootPairing.Base.IsDominantIntegral`. -/
lemma isDominantIntegral_def (x : M) :
    b.IsDominantIntegral x = ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) := (rfl)

/-- Characterization of `b.IsDominantIntegral x` by natural-number values on simple coroots. -/
@[simp, grind =]
theorem isDominantIntegral_iff {x : M} :
    b.IsDominantIntegral x ↔ ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) := Iff.rfl

/-- The zero weight is dominant integral relative to every base. -/
@[grind .]
theorem isDominantIntegral_zero : b.IsDominantIntegral 0 := fun _ _ ↦ ⟨0, by simp⟩

variable {b} in
/-- Every dominant integral weight belongs to `P.weightLattice`. -/
theorem IsDominantIntegral.mem_weightLattice {x : M} (hx : b.IsDominantIntegral x) :
    x ∈ P.weightLattice :=
  b.mem_weightLattice_iff.2 fun i ↦
    let ⟨n, hn⟩ := hx i i.property
    ⟨n, by simpa using hn⟩

/-- Every fundamental weight `b.fundamentalWeightBasis i` of a root system is dominant integral. -/
theorem isDominantIntegral_fundamentalWeightBasis [P.IsRootSystem] (i : b.support) :
    b.IsDominantIntegral (b.fundamentalWeightBasis i) := by
  classical
  intro j hj
  refine ⟨if i = ⟨j, hj⟩ then 1 else 0, ?_⟩
  change P.toLinearMap (b.fundamentalWeightBasis i) (P.coroot (⟨j, hj⟩ : b.support)) = _
  rw [b.toLinearMap_fundamentalWeightBasis_coroot]
  split_ifs <;> simp

private lemma exists_natCast_toLinearMap_of_mem_closure {x : M} (hx : b.IsDominantIntegral x)
    {c : N} (hc : c ∈ AddSubmonoid.closure (P.coroot '' b.support)) :
    ∃ n : ℕ, P.toLinearMap x c = (n : R) := by
  induction hc using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact hx i hi
  | zero => exact ⟨0, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨n₁, hn₁⟩ := h₁
    obtain ⟨n₂, hn₂⟩ := h₂
    exact ⟨n₁ + n₂, by rw [map_add, hn₁, hn₂, Nat.cast_add]⟩

private lemma exists_nat_le_one_coroot'_of_coroot_mem_closure [CharZero R] {x : M}
    (hx : b.IsDominantIntegral x) (hmin : P.IsMinusculeWeight x) {k : ι}
    (hk : P.coroot k ∈ AddSubmonoid.closure (P.coroot '' b.support)) :
    ∃ n : ℕ, n ≤ 1 ∧ P.coroot' k x = (n : R) := by
  obtain ⟨n, hn⟩ := b.exists_natCast_toLinearMap_of_mem_closure hx hk
  obtain ⟨z, hz1, hz⟩ := hmin k
  have hzn : z = (n : ℤ) := Int.cast_injective (α := R) (hz.symm.trans (by simpa using hn))
  have hzb := abs_le.mp hz1
  exact ⟨n, by omega, hn⟩

/-- **Coset uniqueness of dominant integral minuscule weights**: over an integral domain of
characteristic zero, each coset of `P.rootSpan ℤ` in `M` contains at most one dominant integral
minuscule weight. -/
theorem eq_of_isDominantIntegral_of_isMinusculeWeight_of_sub_mem_rootSpan
    [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic] {lam mu : M}
    (hlam : b.IsDominantIntegral lam) (hlam_min : P.IsMinusculeWeight lam)
    (hmu : b.IsDominantIntegral mu) (hmu_min : P.IsMinusculeWeight mu)
    (hsub : lam - mu ∈ P.rootSpan ℤ) : lam = mu := by
  have hdiff_min : P.IsMinusculeWeight (lam - mu) := fun k ↦ by
    rcases b.coroot_mem_or_neg_mem k with hk | hk
    · obtain ⟨n₁, hn₁_le, hn₁⟩ :=
        b.exists_nat_le_one_coroot'_of_coroot_mem_closure hlam hlam_min hk
      obtain ⟨n₂, hn₂_le, hn₂⟩ :=
        b.exists_nat_le_one_coroot'_of_coroot_mem_closure hmu hmu_min hk
      exact ⟨(n₁ : ℤ) - (n₂ : ℤ), by rw [abs_le]; omega, by rw [map_sub, hn₁, hn₂]; push_cast; rfl⟩
    · have hk' : P.coroot (P.reflectionPerm k k) ∈ AddSubmonoid.closure (P.coroot '' b.support) :=
        by simpa using hk
      obtain ⟨n₁, hn₁_le, hn₁⟩ :=
        b.exists_nat_le_one_coroot'_of_coroot_mem_closure hlam hlam_min hk'
      obtain ⟨n₂, hn₂_le, hn₂⟩ :=
        b.exists_nat_le_one_coroot'_of_coroot_mem_closure hmu hmu_min hk'
      rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply] at hn₁ hn₂
      refine ⟨(n₂ : ℤ) - (n₁ : ℤ), by rw [abs_le]; omega, ?_⟩
      rw [map_sub, neg_eq_iff_eq_neg.mp hn₁, neg_eq_iff_eq_neg.mp hn₂]
      push_cast
      ring
  exact sub_eq_zero.mp (P.eq_zero_of_mem_rootSpan_of_isMinusculeWeight hsub hdiff_min)

private lemma mem_closure_of_mem_posRootCone_flip {c : N}
    (hc : c ∈ TauCeti.posRootCone P.flip b.flip) :
    c ∈ AddSubmonoid.closure (P.coroot '' b.support) := by
  obtain ⟨f, rfl⟩ := (TauCeti.mem_posRootCone P.flip b.flip).mp hc
  exact AddSubmonoid.sum_mem _ fun j hj ↦
    (AddSubmonoid.closure (P.coroot '' b.support)).nsmul_mem
      (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩) _

end DominantIntegralBasic

section Stembridge

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

private lemma exists_natCast_coroot'_of_mem_posRoots {x : M} (hx : b.IsDominantIntegral x)
    {k : ι} (hk : k ∈ TauCeti.posRoots P b) : ∃ n : ℕ, P.coroot' k x = (n : R) := by
  have := P.flip_isReduced
  have hk_flip : k ∈ TauCeti.posRoots P.flip b.flip := by rwa [TauCeti.posRoots_flip]
  exact b.exists_natCast_toLinearMap_of_mem_closure hx <| b.mem_closure_of_mem_posRootCone_flip
    (TauCeti.root_mem_posRootCone_of_mem_posRoots P.flip b.flip hk_flip)

variable [P.IsRootSystem]

/-- **Order-free Weyl orbit dominance**: for a finite reduced crystallographic root system over an
integral domain of characteristic zero, every weight `η ∈ P.weightLattice` admits a Weyl-group
element `w : P.weylGroup` such that `w • η` is dominant integral relative to `b`. -/
theorem exists_weylGroup_smul_isDominantIntegral {η : M} (hη : η ∈ P.weightLattice) :
    ∃ w : P.weylGroup, b.IsDominantIntegral (w • η) := by
  classical
  have : Finite P.weylGroup := P.finite_weylGroup
  have : Nonempty P.weylGroup := inferInstance
  choose z hz using fun (x : P.weightLattice) (k : ι) ↦ P.mem_weightLattice.1 x.property k
  have hz_eq : ∀ (x : P.weightLattice) (k : ι) (m : ℤ),
      P.coroot' k (x : M) = (m : R) → z x k = m := fun x k m hm ↦
    Int.cast_injective (α := R) ((hz x k).symm.trans hm)
  let H : P.weightLattice → ℤ := fun x ↦ ∑ k ∈ TauCeti.posRootsFinset P b, z x k
  obtain ⟨w, hw_max⟩ := Finite.exists_max fun v : P.weylGroup ↦
    H ⟨v • η, P.weylGroup_smul_mem_weightLattice v hη⟩
  refine ⟨w, fun i hi ↦ ?_⟩
  let x : P.weightLattice := ⟨w • η, P.weylGroup_smul_mem_weightLattice w hη⟩
  let x' : P.weightLattice :=
    ⟨(weylGroup.ofIdx P i * w) • η, P.weylGroup_smul_mem_weightLattice _ hη⟩
  have hx' : (x' : M) = P.reflection i (x : M) := by simp [x', x, mul_smul]
  have hz_refl_self : z x' i = -z x i := by
    apply hz_eq
    rw [hx', P.coroot'_reflection_self, hz x i, Int.cast_neg]
  have hz_refl_other : ∀ k : ι, z x' k = z x (P.reflectionPerm i k) := fun k ↦ by
    apply hz_eq
    rw [hx', P.coroot'_reflection, hz x (P.reflectionPerm i k)]
  have hi_pos : i ∈ TauCeti.posRootsFinset P b :=
    (TauCeti.mem_posRootsFinset P b i).mpr (TauCeti.support_subset_posRoots P b hi)
  have hsum : H x' = H x - 2 * z x i := by
    dsimp only [H]
    rw [← Finset.add_sum_erase _ _ hi_pos, ← Finset.add_sum_erase _ (z x) hi_pos]
    have herase : ∑ k ∈ (TauCeti.posRootsFinset P b).erase i, z x' k =
        ∑ k ∈ (TauCeti.posRootsFinset P b).erase i, z x k := by
      calc ∑ k ∈ (TauCeti.posRootsFinset P b).erase i, z x' k
          = ∑ k ∈ (TauCeti.posRootsFinset P b).erase i, z x (P.reflectionPerm i k) :=
            Finset.sum_congr rfl fun k _ ↦ hz_refl_other k
        _ = ∑ k ∈ (TauCeti.posRootsFinset P b).erase i, z x k :=
            TauCeti.sum_posRootsFinset_erase_comp_reflectionPerm P b hi (z x)
    rw [herase, hz_refl_self]
    ring
  have hle : H x' ≤ H x := hw_max (weylGroup.ofIdx P i * w)
  have hnonneg : 0 ≤ z x i := by omega
  refine ⟨(z x i).toNat, ?_⟩
  rw [← Int.cast_natCast (R := R), Int.toNat_of_nonneg hnonneg]
  exact hz x i

private lemma isMinusculeWeight_of_forall_eq_of_isDominantIntegral {lam : M}
    (hlam : b.IsDominantIntegral lam)
    (hmin_dom :
      ∀ mu : M, b.IsDominantIntegral mu → lam - mu ∈ TauCeti.posRootCone P b → mu = lam) :
    P.IsMinusculeWeight lam := by
  by_contra hnot
  have hex : ∃ β ∈ TauCeti.posRoots P b, ∃ n : ℕ, 2 ≤ n ∧ P.coroot' β lam = (n : R) := by
    by_contra hle1
    push Not at hle1
    refine hnot fun k ↦ ?_
    rcases TauCeti.mem_posRoots_or_mem_negRoots P b k with hk | hk
    · obtain ⟨n, hn⟩ := b.exists_natCast_coroot'_of_mem_posRoots hlam hk
      have hn2 : n < 2 := by by_contra hn2; push Not at hn2; exact hle1 k hk n hn2 hn
      exact ⟨n, by rw [abs_le]; omega, by simpa using hn⟩
    · have hk' : P.reflectionPerm k k ∈ TauCeti.posRoots P b :=
        (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b k).mpr hk
      obtain ⟨n, hn⟩ := b.exists_natCast_coroot'_of_mem_posRoots hlam hk'
      have hn2 : n < 2 := by by_contra hn2; push Not at hn2; exact hle1 _ hk' n hn2 hn
      rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply] at hn
      exact ⟨-(n : ℤ), by rw [abs_le]; omega, by rw [neg_eq_iff_eq_neg.mp hn]; push_cast; rfl⟩
  obtain ⟨β, _, n, hn2, hβ_val⟩ := hex
  have hmem_lat : lam - P.root β ∈ P.weightLattice :=
    Submodule.sub_mem _ hlam.mem_weightLattice (P.root_mem_weightLattice β)
  obtain ⟨w, hmu_dom⟩ := b.exists_weylGroup_smul_isDominantIntegral hmem_lat
  set mu := w • (lam - P.root β) with hmu_def
  have hmu_eq : mu = w • lam - P.root (P.weylGroupToPerm w β) := by
    rw [hmu_def, smul_sub, P.weylGroup_apply_root]
  have hcontra : ∀ (δ : ι) (u : P.weylGroup), δ ∈ TauCeti.posRoots P b →
      lam - mu = P.root δ + (lam - u • lam) → False := fun δ u hδ hsplit ↦ by
    have hu := TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hlam u
    have hcone : lam - mu ∈ TauCeti.posRootCone P b :=
      hsplit ▸ AddSubmonoid.add_mem _ (TauCeti.root_mem_posRootCone_of_mem_posRoots P b hδ) hu
    exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P b hδ hu
      (hsplit.symm.trans (sub_eq_zero.mpr (hmin_dom mu hmu_dom hcone).symm))
  rcases TauCeti.mem_posRoots_or_mem_negRoots P b (P.weylGroupToPerm w β) with hwpos | hwneg
  · exact hcontra _ w hwpos (by rw [hmu_eq]; abel)
  · set γ := P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β) with hγ_def
    have hγ_pos : γ ∈ TauCeti.posRoots P b :=
      (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b _).mpr hwneg
    have hroot_γ : P.root γ = -P.root (P.weylGroupToPerm w β) := by
      rw [hγ_def, P.root_reflectionPerm, P.reflection_apply_self]
    have hmu_γ : mu = w • lam + P.root γ := by
      rw [hmu_eq, hroot_γ]; abel
    obtain ⟨m, hm⟩ := b.exists_natCast_coroot'_of_mem_posRoots hmu_dom hγ_pos
    have hw_coroot : P.coroot' γ (w • lam) = -(n : R) := by
      rw [hγ_def, P.coroot'_reflectionPerm_self, LinearMap.neg_apply,
        P.coroot'_weylGroupToPerm_smul, hβ_val]
    have hm_eq : (m : R) = -(n : R) + 2 := by
      have h1 : P.coroot' γ mu = (m : R) := hm
      rw [hmu_γ, map_add, hw_coroot, P.root_coroot'_eq_pairing, P.pairing_same] at h1
      exact h1.symm
    have hm_int : (m : ℤ) = -(n : ℤ) + 2 :=
      Int.cast_injective (α := R) (by push_cast; exact hm_eq)
    have hn_two : n = 2 := by omega
    set v : P.weylGroup := weylGroup.ofIdx P γ * w
    have hv_lam : v • lam = mu + P.root γ := by
      have hv1 : v • lam = P.reflection γ (w • lam) := by simp [v, mul_smul]
      have hw_coroot2 : P.coroot' γ (w • lam) = -(2 : R) := by simpa [hn_two] using hw_coroot
      rw [hv1, P.reflection_apply, hw_coroot2, hmu_γ, neg_smul, sub_neg_eq_add, two_smul,
        add_assoc]
    exact hcontra γ v hγ_pos (by rw [hv_lam]; abel)

/-- **Stembridge's dominance-minimality characterization of minuscule weights**: for a finite
reduced crystallographic root system over an integral domain of characteristic zero, a dominant
integral weight `lam ∈ M` is minuscule if and only if no other dominant integral weight `mu` lies
below `lam` in the dominance order (`lam - mu ∈ Q⁺(b)` implies `mu = lam`). -/
theorem isMinusculeWeight_iff_forall_eq_of_isDominantIntegral {lam : M}
    (hlam : b.IsDominantIntegral lam) :
    P.IsMinusculeWeight lam ↔
      ∀ mu : M, b.IsDominantIntegral mu → lam - mu ∈ TauCeti.posRootCone P b → mu = lam := by
  classical
  refine ⟨fun hmin ↦ ?_, b.isMinusculeWeight_of_forall_eq_of_isDominantIntegral hlam⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨mu₁, hmu₁_dom, hmu₁_cone, hmu₁_ne⟩ := hnot
  set D' : Finset M := (P.dominantWeightsBelow b lam).erase lam
  have hmu₁_mem : mu₁ ∈ D' := Finset.mem_erase.mpr
    ⟨hmu₁_ne, (P.mem_dominantWeightsBelow).mpr ⟨hmu₁_cone, hmu₁_dom⟩⟩
  obtain ⟨mu₀, hmu₀_mem, hmu₀_min⟩ :=
    D'.exists_min_image (fun mu ↦ (P.dominantWeightsBelow b mu).card) ⟨mu₁, hmu₁_mem⟩
  obtain ⟨hmu₀_ne, hmu₀_below⟩ := Finset.mem_erase.mp hmu₀_mem
  obtain ⟨hmu₀_cone, hmu₀_dom⟩ := (P.mem_dominantWeightsBelow).mp hmu₀_below
  have hmu₀_minuscule : P.IsMinusculeWeight mu₀ := by
    refine b.isMinusculeWeight_of_forall_eq_of_isDominantIntegral hmu₀_dom
      fun mu' hmu'_dom hcone' ↦ ?_
    by_contra hne'
    have hmu'_below_mu₀ : mu' ∈ P.dominantWeightsBelow b mu₀ :=
      (P.mem_dominantWeightsBelow).mpr ⟨hcone', hmu'_dom⟩
    have hcard_lt : (P.dominantWeightsBelow b mu').card < (P.dominantWeightsBelow b mu₀).card :=
      Finset.card_lt_card (P.dominantWeightsBelow_ssubset_of_mem_of_ne hmu₀_dom hmu'_below_mu₀ hne')
    have hmu'_below_lam : mu' ∈ P.dominantWeightsBelow b lam :=
      P.dominantWeightsBelow_subset_of_mem hmu₀_below hmu'_below_mu₀
    have hmu'_ne_lam : mu' ≠ lam := fun heq ↦ by
      subst heq
      have hzero :=
        TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b hmu₀_cone hcone' (by abel)
      exact hmu₀_ne (sub_eq_zero.mp hzero).symm
    exact hcard_lt.not_ge (hmu₀_min mu' (Finset.mem_erase.mpr ⟨hmu'_ne_lam, hmu'_below_lam⟩))
  have hsub_span : lam - mu₀ ∈ P.rootSpan ℤ := by
    obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp hmu₀_cone
    rw [hf]
    exact Submodule.sum_mem _ fun j _ ↦
      AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨j, rfl⟩) (f j)
  exact hmu₀_ne (b.eq_of_isDominantIntegral_of_isMinusculeWeight_of_sub_mem_rootSpan
    hlam hmin hmu₀_dom hmu₀_minuscule hsub_span).symm

/-- **The highest-coroot test for minuscule weights**: when `P` is moreover irreducible and `ι` is
nonempty, a dominant integral weight `lam ∈ M` is minuscule if and only if `lam = 0` or its pairing
with the highest root `b.flip.highestRoot` of the dual system `P.flip` equals `1`. -/
theorem isMinusculeWeight_iff_eq_zero_or_coroot'_highestRoot_flip_eq_one
    [P.IsIrreducible] [Nonempty ι] {lam : M} (hlam : b.IsDominantIntegral lam) :
    P.IsMinusculeWeight lam ↔ lam = 0 ∨ P.coroot' b.flip.highestRoot lam = 1 := by
  have := P.flip_isReduced
  obtain ⟨f, hf_pos, hθ_sum⟩ := b.flip.exists_root_highestRoot_eq_sum_nat
  have hθ_cone : P.flip.root b.flip.highestRoot ∈ TauCeti.posRootCone P.flip b.flip :=
    (TauCeti.mem_posRootCone P.flip b.flip).mpr ⟨f, hθ_sum⟩
  obtain ⟨nθ, hnθ⟩ :=
    b.exists_natCast_toLinearMap_of_mem_closure hlam (b.mem_closure_of_mem_posRootCone_flip hθ_cone)
  refine ⟨fun hmin ↦ ?_, fun hor ↦ ?_⟩
  · obtain ⟨z, hz1, hz⟩ := hmin b.flip.highestRoot
    have hzn : z = (nθ : ℤ) := Int.cast_injective (α := R) (hz.symm.trans (by simpa using hnθ))
    have hzb := abs_le.mp hz1
    rcases (by omega : nθ = 0 ∨ nθ = 1) with rfl | rfl
    · left
      choose g hg using fun i : b.support ↦ hlam i i.property
      have hsum_nat : ((∑ i : b.support, f i * g i : ℕ) : R) = 0 := by
        have hval : P.toLinearMap lam (P.coroot b.flip.highestRoot) = 0 := by simpa using hnθ
        have hθ_cor : P.coroot b.flip.highestRoot = ∑ i ∈ b.support, f i • P.coroot i := hθ_sum
        rw [hθ_cor, map_sum, ← Finset.sum_coe_sort b.support] at hval
        rw [Nat.cast_sum]
        convert hval using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_nsmul, Nat.cast_mul, nsmul_eq_mul]
        exact congrArg ((f i : R) * ·) (hg i).symm
      have hsum0 := Finset.sum_eq_zero_iff.mp (Nat.cast_eq_zero.mp hsum_nat)
      have hker : ∀ i ∈ b.support, P.coroot' i lam = 0 := fun i hi ↦ by
        have hgi : g ⟨i, hi⟩ = 0 :=
          (mul_eq_zero.mp (hsum0 ⟨i, hi⟩ (Finset.mem_univ _))).resolve_left (hf_pos i hi).ne'
        simpa [hgi] using hg ⟨i, hi⟩
      exact P.eq_zero_iff_forall_coroot'_eq_zero.mpr
        (P.coroot'_eq_zero_of_forall_mem_support b hker)
    · right
      simpa using hnθ
  · rcases hor with rfl | h1
    · exact P.isMinusculeWeight_zero
    · have h1' : P.toLinearMap lam (P.coroot b.flip.highestRoot) = 1 := h1
      have hle_pos : ∀ k ∈ TauCeti.posRoots P b,
          ∃ nk : ℕ, nk ≤ 1 ∧ P.coroot' k lam = (nk : R) := fun k hk ↦ by
        obtain ⟨d, hd⟩ := b.exists_natCast_toLinearMap_of_mem_closure hlam <|
          b.mem_closure_of_mem_posRootCone_flip (b.flip.root_highestRoot_sub_mem_posRootCone k)
        obtain ⟨nk, hnk⟩ := b.exists_natCast_coroot'_of_mem_posRoots hlam hk
        have hadd : ((nk + d : ℕ) : R) = ((1 : ℕ) : R) := by
          push_cast
          have hnk' : P.toLinearMap lam (P.coroot k) = (nk : R) := hnk
          have hd' : P.toLinearMap lam (P.coroot b.flip.highestRoot - P.coroot k) = (d : R) := hd
          rw [map_sub, h1', hnk'] at hd'
          linear_combination -hd'
        have hadd_nat : nk + d = 1 := Nat.cast_injective (R := R) hadd
        exact ⟨nk, by omega, hnk⟩
      intro j
      rcases TauCeti.mem_posRoots_or_mem_negRoots P b j with hj | hj
      · obtain ⟨nj, hnj_le, hnj⟩ := hle_pos j hj
        exact ⟨nj, by rw [abs_le]; omega, by simpa using hnj⟩
      · obtain ⟨nj, hnj_le, hnj⟩ :=
          hle_pos _ ((TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b j).mpr hj)
        rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply] at hnj
        exact ⟨-(nj : ℤ), by rw [abs_le]; omega,
          by rw [neg_eq_iff_eq_neg.mp hnj]; push_cast; rfl⟩

end Stembridge

end Base

end RootPairing

/-! ### Domain-Authentic `A₂` Witnesses on `Fin 2 → ℚ` -/

namespace TauCeti.DynkinType

/-- In the rational `A₂` root system on `Fin 2 → ℚ`, the `k`-th fundamental weight of
`rationalBase (.A 2)` (indexed via `simpleSupportEquiv`) is the standard basis vector
`Pi.single k 1`. -/
theorem fundamentalWeightBasis_rationalBase_A_two (k : Fin (A 2).rank) :
    ((A 2).rationalBase (by decide)).fundamentalWeightBasis
      ((A 2).simpleSupportEquiv (by decide) k) = Pi.single k 1 := by
  have ht : (A 2).Valid := by decide
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  refine b.fundamentalWeightBasis.ext_elem fun j ↦ ?_
  obtain ⟨m, rfl⟩ := e.surjective j
  rw [Basis.repr_self, Finsupp.single_apply, b.fundamentalWeightBasis_repr]
  have hcor : (((A 2).rationalRootSystem ht).coroot' (e m)) (Pi.single k 1) =
      Pi.single k (1 : ℚ) ⬝ᵥ ((A 2).rationalRootSystem ht).coroot (e m) := by
    rw [LinearMap.flip_apply, toLinearMap_rationalRootSystem]
  rw [hcor, if_congr e.apply_eq_iff_eq rfl rfl, coe_simpleSupportEquiv, single_dotProduct, one_mul,
    coroot_rationalRootSystem, coroot_simpleIndex, Pi.single_apply]
  rw [apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  exact if_congr eq_comm rfl rfl

/-- Both fundamental weights `ϖ₀, ϖ₁` of the rational `A₂` root system on `Fin 2 → ℚ` are nonzero
dominant integral minuscule weights. -/
theorem isMinusculeWeight_fundamentalWeight_A_two (k : Fin (A 2).rank) :
    ((A 2).rationalBase (by decide)).fundamentalWeightBasis
        ((A 2).simpleSupportEquiv (by decide) k) ≠ 0 ∧
      ((A 2).rationalBase (by decide)).IsDominantIntegral
        (((A 2).rationalBase (by decide)).fundamentalWeightBasis
          ((A 2).simpleSupportEquiv (by decide) k)) ∧
      ((A 2).rationalRootSystem (by decide)).IsMinusculeWeight
        (((A 2).rationalBase (by decide)).fundamentalWeightBasis
          ((A 2).simpleSupportEquiv (by decide) k)) := by
  have ht : (A 2).Valid := by decide
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  refine ⟨b.fundamentalWeightBasis.ne_zero (e k),
    b.isDominantIntegral_fundamentalWeightBasis (e k), ?_⟩
  rw [fundamentalWeightBasis_rationalBase_A_two k]
  intro i
  refine ⟨((A 2).simplyConnectedRootDatum ht).coroot i k, ?_, ?_⟩
  · have hcor : ((A 2).simplyConnectedRootDatum ht).coroot i k =
        (typeASimplyConnectedRootDatum 2).coroot
          (Fin.cast (numRoots_A 2) i) (Fin.cast (rank_A 2) k) := by
      rw [simplyConnectedRootDatum_A 2 ht]; rfl
    obtain ⟨p, hp⟩ := (typeAIndexEquiv 2).surjective (Fin.cast (numRoots_A 2) i)
    rw [hcor, ← hp, coroot_typeAIndexEquiv]
    split_ifs <;> norm_num
  · rw [LinearMap.flip_apply, toLinearMap_rationalRootSystem, single_dotProduct, one_mul,
      coroot_rationalRootSystem]

/-- Every negated fundamental weight `-ϖ_k` of the rational `A₂` root system on `Fin 2 → ℚ` is a
nonzero minuscule weight that is **not** dominant integral (`⟨-ϖ_k, α_k^∨⟩ = -1`). -/
theorem not_isDominantIntegral_neg_fundamentalWeight_A_two (k : Fin (A 2).rank) :
    -((A 2).rationalBase (by decide)).fundamentalWeightBasis
        ((A 2).simpleSupportEquiv (by decide) k) ≠ 0 ∧
      ((A 2).rationalRootSystem (by decide)).IsMinusculeWeight
        (-((A 2).rationalBase (by decide)).fundamentalWeightBasis
          ((A 2).simpleSupportEquiv (by decide) k)) ∧
      ¬ ((A 2).rationalBase (by decide)).IsDominantIntegral
        (-((A 2).rationalBase (by decide)).fundamentalWeightBasis
          ((A 2).simpleSupportEquiv (by decide) k)) := by
  have ht : (A 2).Valid := by decide
  set P := (A 2).rationalRootSystem ht
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  obtain ⟨hne, -, hmin⟩ := isMinusculeWeight_fundamentalWeight_A_two k
  refine ⟨neg_ne_zero.mpr hne, hmin.neg, fun hdom ↦ ?_⟩
  obtain ⟨n, hn⟩ := hdom (e k) (e k).property
  rw [map_neg, LinearMap.flip_apply, b.toLinearMap_fundamentalWeightBasis_coroot] at hn
  simp only [↓reduceIte] at hn
  have hneg : (-1 : ℚ) = (n : ℚ) := hn
  have h0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  linarith

/-- The rational `A₂` root system has `6` roots, so its root index type is nonempty. -/
scoped instance instNonemptyFinNumRootsATwo : Nonempty (Fin (A 2).numRoots) := ⟨⟨0, by decide⟩⟩

open scoped TauCeti.DynkinType in
/-- The highest root `θ = α₀ + α₁` of the rational `A₂` root system on `Fin 2 → ℚ` is a nonzero
dominant integral weight that is **not** minuscule (`⟨θ, θ^∨⟩ = 2`). -/
theorem not_isMinusculeWeight_highestRoot_A_two :
    ((A 2).rationalRootSystem (by decide)).root
        ((A 2).rationalBase (by decide)).highestRoot ≠ 0 ∧
      ((A 2).rationalBase (by decide)).IsDominantIntegral
        (((A 2).rationalRootSystem (by decide)).root
          ((A 2).rationalBase (by decide)).highestRoot) ∧
      ¬ ((A 2).rationalRootSystem (by decide)).IsMinusculeWeight
        (((A 2).rationalRootSystem (by decide)).root
          ((A 2).rationalBase (by decide)).highestRoot) := by
  have ht : (A 2).Valid := by decide
  let P := (A 2).rationalRootSystem ht
  let b := (A 2).rationalBase ht
  refine ⟨P.ne_zero b.highestRoot, fun i hi ↦ ?_, fun hmin ↦ ?_⟩
  · have hnonneg : 0 ≤ P.pairingIn ℤ b.highestRoot i := b.pairingIn_highestRoot_nonneg hi
    have hp : P.pairing b.highestRoot i = ((P.pairingIn ℤ b.highestRoot i : ℤ) : ℚ) := by
      simpa using (P.algebraMap_pairingIn ℤ b.highestRoot i).symm
    exact ⟨(P.pairingIn ℤ b.highestRoot i).toNat, by
      rw [P.root_coroot'_eq_pairing, hp, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]⟩
  · obtain ⟨z, hz1, hz⟩ := hmin b.highestRoot
    rw [P.root_coroot'_eq_pairing, P.pairing_same] at hz
    have hz2 : z = 2 := by exact_mod_cast hz.symm
    rw [hz2] at hz1
    norm_num at hz1

/-- Twice any fundamental weight `2 • ϖ_k` of the rational `A₂` root system on `Fin 2 → ℚ` is a
nonzero dominant integral weight that is **not** minuscule (`⟨2 • ϖ_k, α_k^∨⟩ = 2`). -/
theorem not_isMinusculeWeight_two_smul_fundamentalWeight_A_two (k : Fin (A 2).rank) :
    (2 : ℕ) • ((A 2).rationalBase (by decide)).fundamentalWeightBasis
        ((A 2).simpleSupportEquiv (by decide) k) ≠ 0 ∧
      ((A 2).rationalBase (by decide)).IsDominantIntegral
        ((2 : ℕ) • ((A 2).rationalBase (by decide)).fundamentalWeightBasis
          ((A 2).simpleSupportEquiv (by decide) k)) ∧
      ¬ ((A 2).rationalRootSystem (by decide)).IsMinusculeWeight
        ((2 : ℕ) • ((A 2).rationalBase (by decide)).fundamentalWeightBasis
          ((A 2).simpleSupportEquiv (by decide) k)) := by
  have ht : (A 2).Valid := by decide
  set P := (A 2).rationalRootSystem ht
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  refine ⟨fun h0 ↦ ?_, fun i hi ↦ ?_, fun hmin ↦ ?_⟩
  · have hcor := congrArg (P.coroot' (e k)) h0
    rw [map_nsmul, map_zero, LinearMap.flip_apply,
      b.toLinearMap_fundamentalWeightBasis_coroot] at hcor
    simp at hcor
  · obtain ⟨n, hn⟩ := b.isDominantIntegral_fundamentalWeightBasis (e k) i hi
    exact ⟨2 * n, by rw [map_nsmul, hn, nsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨z, hz1, hz⟩ := hmin (e k)
    rw [map_nsmul, LinearMap.flip_apply, b.toLinearMap_fundamentalWeightBasis_coroot] at hz
    simp only [↓reduceIte, nsmul_eq_mul, mul_one] at hz
    have hz2 : z = 2 := by exact_mod_cast hz.symm
    rw [hz2] at hz1
    norm_num at hz1

/-- In the rational `A₂` root system on `Fin 2 → ℚ`, the connection index `[Λ_W : Λ_R]` equals
`|det C(A₂)| = 3`. -/
theorem relIndex_rootSpan_weightLattice_A_two :
    (((A 2).rationalRootSystem (by decide)).rootSpan ℤ).toAddSubgroup.relIndex
      ((A 2).rationalRootSystem (by decide)).weightLattice.toAddSubgroup = 3 := by
  have ht : (A 2).Valid := by decide
  let b := (A 2).rationalBase ht
  let e := (A 2).simpleSupportEquiv ht
  rw [b.relIndex_rootSpan_weightLattice]
  have hmat : b.cartanMatrix.submatrix e e = CartanMatrix.A 2 := by
    ext i j
    rw [Matrix.submatrix_apply, cartanMatrix_rationalBase (A 2) ht i j, cartanMatrix_A]
  have hdet : b.cartanMatrix.det = (CartanMatrix.A 2).det :=
    (Matrix.det_submatrix_equiv_self e b.cartanMatrix).symm.trans
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M.det) hmat)
  rw [hdet]
  decide

end TauCeti.DynkinType
