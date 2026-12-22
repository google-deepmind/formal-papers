module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Second Generic Construction Evaluation Codes and Character-Sum Weights

This module develops the coordinate-free second generic construction of linear codes from a
bilinear form `B : LinearMap.BilinForm F V` and an arbitrary subset `S ⊆ V`, together with its
subspace-saturation dimension criterion, balancedness and character-sum vanishing on subspaces,
prime-field character-sum Hamming weight formulas (including the ternary integrality identity for
symmetric subsets), and fiber-counting weight distributions and minimum distances:

1. **Second generic construction linear codes (`InformationTheory.genericEvalCode`)**: the
   nonzero-element index subtype `InformationTheory.nonzeroSubset S`, the `F`-linear evaluation map
   `InformationTheory.genericEvalMap B S : V →ₗ[F] (nonzeroSubset S → F)`, the linear code
   `InformationTheory.genericEvalCode B S`, and the dot-product specialization
   `InformationTheory.euclideanGenericEvalCode`.
2. **Kernel, subspace saturation, and exact dimension**: identification of
   `LinearMap.ker (genericEvalMap B S)` with `B.orthogonal (Submodule.span F S)` for reflexive
   bilinear forms (`InformationTheory.ker_genericEvalMap`,
   `InformationTheory.ker_euclideanGenericEvalMap`), the exact dimension formula
   `Module.finrank F (genericEvalCode B S) = Module.finrank F (Submodule.span F S)`
   for nondegenerate reflexive forms (`InformationTheory.finrank_genericEvalCode`), and the
   subspace-saturation criterion (`InformationTheory.ker_genericEvalMap_eq_orthogonal_of_subset`,
   `InformationTheory.finrank_genericEvalCode_eq_of_subset`) showing that any `S ⊆ W` with
   `Fintype.card F ^ (Module.finrank F W - 1) < Fintype.card (nonzeroSubset S)` spans `W`.
3. **Balancedness of linear functionals on subspaces**: uniform fiber cardinality
   `Fintype.card {x : W // B u x.1 = c} = Fintype.card F ^ (Module.finrank F W - 1)` whenever
   `u ∉ B.orthogonal W` (`InformationTheory.card_bilin_eq_on_submodule_of_not_mem_orthogonal`),
   and vanishing of primitive additive character sums `∑ x : W, ψ (B u x.1) = 0` over `ZMod p`
   (`InformationTheory.sum_addChar_bilin_submodule_eq_zero`).
4. **Character-sum Hamming weight formulas**: over `ZMod p`, the primitive-character Hamming
   weight formula `InformationTheory.card_mul_hammingNorm_genericEvalMap` over `nonzeroSubset S`,
   its full-set form `InformationTheory.card_mul_hammingNorm_genericEvalMap_toFinset` over
   `S.toFinset` (where the `x = 0` terms cancel identically), and the ternary (`p = 3`) integrality
   and weight formulas `InformationTheory.exists_int_sum_exp_ternary_of_neg_mem` and
   `InformationTheory.exists_int_sum_exp_ternary_of_neg_mem_toFinset` for symmetric sets `S = -S`.
5. **Fiber-counting weight distribution, minimum distance, and concrete ternary examples**:
   fiber-counting identity `InformationTheory.card_fiber_hammingNorm_genericEvalMap`, exact
   division formula `InformationTheory.weightDistribution_genericEvalCode_eq_div`, minimum-distance
   characterization `InformationTheory.hammingMinDist_genericEvalCode_eq`, and concrete parameter
   computations on `Fin 3 → ZMod 3` for the `[26, 3, 18]_3` one-weight simplex code
   (`InformationTheory.ternarySimplexUnivEvalCode_parameters`) and the `[18, 3, 12]_3` two-weight
   code (`InformationTheory.ternaryTwoWeightEvalCode_parameters`).

## Main declarations

* `InformationTheory.nonzeroSubset`, `InformationTheory.nonzeroSubset_mem`,
  `InformationTheory.nonzeroSubset_ne_zero`, `InformationTheory.range_val_nonzeroSubset`,
  `InformationTheory.ncard_nonzeroSubset_eq`,
  `InformationTheory.ncard_nonzeroSubset_of_zero_mem`,
  `InformationTheory.ncard_nonzeroSubset_of_zero_notMem`,
  `InformationTheory.fintype_card_nonzeroSubset_eq`,
  `InformationTheory.fintype_card_nonzeroSubset_eq_card_erase`,
  `InformationTheory.fintype_card_nonzeroSubset_of_zero_mem`,
  `InformationTheory.fintype_card_nonzeroSubset_of_zero_notMem`.
* `InformationTheory.genericEvalMap`, `InformationTheory.genericEvalMap_def`,
  `InformationTheory.genericEvalMap_apply`, `InformationTheory.genericEvalCode`,
  `InformationTheory.genericEvalCode_def`, `InformationTheory.mem_genericEvalCode_iff`,
  `InformationTheory.euclideanGenericEvalCode`, `InformationTheory.euclideanGenericEvalCode_def`,
  `InformationTheory.euclideanGenericEvalMap_apply`.
* `InformationTheory.ker_genericEvalMap`, `InformationTheory.ker_euclideanGenericEvalMap`,
  `InformationTheory.finrank_genericEvalCode`,
  `InformationTheory.finrank_euclideanGenericEvalCode`, `InformationTheory.span_eq_of_subset`,
  `InformationTheory.ker_genericEvalMap_eq_orthogonal_of_subset`,
  `InformationTheory.finrank_genericEvalCode_eq_of_subset`.
* `InformationTheory.card_bilin_eq_on_submodule_of_not_mem_orthogonal`,
  `InformationTheory.sum_addChar_bilin_submodule_eq_zero`.
* `InformationTheory.card_mul_hammingNorm_genericEvalMap`,
  `InformationTheory.card_mul_hammingNorm_genericEvalMap_toFinset`,
  `InformationTheory.exists_int_sum_exp_ternary_of_neg_mem`,
  `InformationTheory.exists_int_sum_exp_ternary_of_neg_mem_toFinset`.
* `InformationTheory.card_fiber_hammingNorm_genericEvalMap`,
  `InformationTheory.weightDistribution_genericEvalCode_eq_div`,
  `InformationTheory.weightDistribution_genericEvalCode_eq_div_pow`,
  `InformationTheory.genericEvalCode_ne_bot_iff`,
  `InformationTheory.hammingMinDist_genericEvalCode_eq`,
  `InformationTheory.exists_hammingNorm_eq_hammingMinDist_genericEvalCode`,
  `InformationTheory.le_hammingMinDist_genericEvalCode_iff`.
* `InformationTheory.ternarySimplexUnivEvalCode_parameters`,
  `InformationTheory.ternaryTwoWeightEvalCode_parameters`.

## References

* Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*,
  arXiv:2201.07113 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix TauCeti

namespace InformationTheory

/-! ### 1. Second generic construction linear codes -/

section NonzeroSubset

variable {V : Type*} [Zero V]

/-- The subtype of nonzero vectors belonging to a subset `S : Set V`. -/
abbrev nonzeroSubset (S : Set V) : Type _ :=
  {x : V // x ∈ S ∧ x ≠ 0}

/-- Every element of `nonzeroSubset S` belongs to `S`. -/
@[simp]
theorem nonzeroSubset_mem {S : Set V} (x : nonzeroSubset S) : x.val ∈ S :=
  x.property.1

/-- Every element of `nonzeroSubset S` is nonzero. -/
@[simp]
theorem nonzeroSubset_ne_zero {S : Set V} (x : nonzeroSubset S) : x.val ≠ 0 :=
  x.property.2

/-- The range of coercion from `nonzeroSubset S` to `V` is `S \ {0}`. -/
theorem range_val_nonzeroSubset (S : Set V) :
    Set.range (Subtype.val : nonzeroSubset S → V) = S \ {0} := by
  ext x
  simp

/-- The natural cardinality of `nonzeroSubset S` equals `(S \ {0}).ncard`. -/
theorem ncard_nonzeroSubset_eq (S : Set V) :
    Nat.card (nonzeroSubset S) = (S \ {0}).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)

/-- When `0 ∈ S`, `Nat.card (nonzeroSubset S) = S.ncard - 1`. -/
@[simp]
theorem ncard_nonzeroSubset_of_zero_mem {S : Set V} (h0 : (0 : V) ∈ S) :
    Nat.card (nonzeroSubset S) = S.ncard - 1 := by
  rw [ncard_nonzeroSubset_eq, Set.ncard_sdiff_singleton_of_mem h0]

/-- When `0 ∉ S`, `Nat.card (nonzeroSubset S) = S.ncard`. -/
@[simp]
theorem ncard_nonzeroSubset_of_zero_notMem {S : Set V} (h0 : (0 : V) ∉ S) :
    Nat.card (nonzeroSubset S) = S.ncard := by
  rw [ncard_nonzeroSubset_eq, Set.sdiff_singleton_eq_self h0]

/-- The `Fintype.card` of `nonzeroSubset S` equals `(S \ {0}).ncard`. -/
@[simp]
theorem fintype_card_nonzeroSubset_eq (S : Set V) [Fintype (nonzeroSubset S)] :
    Fintype.card (nonzeroSubset S) = (S \ {0}).ncard := by
  rw [Fintype.card_eq_nat_card, ncard_nonzeroSubset_eq]

/-- With decidable equality, `Fintype.card (nonzeroSubset S)` equals `(S.toFinset.erase 0).card`. -/
theorem fintype_card_nonzeroSubset_eq_card_erase [DecidableEq V] (S : Set V)
    [Fintype S] [Fintype (nonzeroSubset S)] :
    Fintype.card (nonzeroSubset S) = (S.toFinset.erase 0).card := by
  rw [← Fintype.card_coe (S.toFinset.erase 0)]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2,
      Set.mem_toFinset.mpr x.property.1⟩⟩
      invFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mp (Finset.mem_of_mem_erase x.property),
        Finset.ne_of_mem_erase x.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- When `0 ∈ S`, `Fintype.card (nonzeroSubset S) = S.toFinset.card - 1`. -/
theorem fintype_card_nonzeroSubset_of_zero_mem {S : Set V}
    [Fintype S] [Fintype (nonzeroSubset S)] (h0 : (0 : V) ∈ S) :
    Fintype.card (nonzeroSubset S) = S.toFinset.card - 1 := by
  classical
  rw [fintype_card_nonzeroSubset_eq_card_erase, Finset.card_erase_of_mem (Set.mem_toFinset.mpr h0)]

/-- When `0 ∉ S`, `Fintype.card (nonzeroSubset S) = S.toFinset.card`. -/
theorem fintype_card_nonzeroSubset_of_zero_notMem {S : Set V}
    [Fintype S] [Fintype (nonzeroSubset S)] (h0 : (0 : V) ∉ S) :
    Fintype.card (nonzeroSubset S) = S.toFinset.card := by
  classical
  rw [fintype_card_nonzeroSubset_eq_card_erase,
    Finset.erase_eq_of_notMem (mt Set.mem_toFinset.mp h0)]

end NonzeroSubset

section GenericEvalDef

variable {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- The `F`-linear evaluation map `V →ₗ[F] (nonzeroSubset S → F)` associated to a bilinear form
`B : LinearMap.BilinForm F V` and a subset `S ⊆ V`, sending `u` to `fun x ↦ B u x.1`. -/
def genericEvalMap (B : LinearMap.BilinForm F V) (S : Set V) :
    V →ₗ[F] (nonzeroSubset S → F) where
  toFun u x := B u x.val
  map_add' u v := by
    ext x
    exact B.add_left u v x.val
  map_smul' a u := by
    ext x
    exact B.smul_left a u x.val

/-- Definitional expansion of `InformationTheory.genericEvalMap`. -/
theorem genericEvalMap_def (B : LinearMap.BilinForm F V) (S : Set V) (u : V) :
    genericEvalMap B S u = fun x ↦ B u x.val :=
  rfl

/-- Pointwise evaluation of `genericEvalMap B S`. -/
@[simp, grind =]
theorem genericEvalMap_apply (B : LinearMap.BilinForm F V) (S : Set V) (u : V)
    (x : nonzeroSubset S) :
    genericEvalMap B S u x = B u x.val :=
  rfl

/-- The second generic construction linear code
`C_S = { (B u x)_{x ∈ S \ {0}} : u ∈ V } ≤ nonzeroSubset S → F`. -/
def genericEvalCode (B : LinearMap.BilinForm F V) (S : Set V) :
    TauCeti.LinearCode F (nonzeroSubset S) :=
  LinearMap.range (genericEvalMap B S)

/-- Definitional expansion of `InformationTheory.genericEvalCode`. -/
theorem genericEvalCode_def (B : LinearMap.BilinForm F V) (S : Set V) :
    genericEvalCode B S = LinearMap.range (genericEvalMap B S) :=
  rfl

/-- Membership characterization for `InformationTheory.genericEvalCode`. -/
@[simp, grind =]
theorem mem_genericEvalCode_iff {B : LinearMap.BilinForm F V} {S : Set V}
    {c : nonzeroSubset S → F} :
    c ∈ genericEvalCode B S ↔ ∃ u : V, genericEvalMap B S u = c :=
  LinearMap.mem_range

/-- Specialization of `genericEvalCode` to tuple space `ι → F` equipped with the standard
Euclidean dot product `dotProductBilin F F`. -/
def euclideanGenericEvalCode {ι : Type*} [Fintype ι] (S : Set (ι → F)) :
    TauCeti.LinearCode F (nonzeroSubset S) :=
  genericEvalCode (dotProductBilin F F) S

/-- Definitional expansion of `InformationTheory.euclideanGenericEvalCode`. -/
theorem euclideanGenericEvalCode_def {ι : Type*} [Fintype ι] (S : Set (ι → F)) :
    euclideanGenericEvalCode S = genericEvalCode (dotProductBilin F F) S :=
  rfl

/-- Pointwise evaluation of `genericEvalMap` for the standard Euclidean dot product. -/
theorem euclideanGenericEvalMap_apply {ι : Type*} [Fintype ι]
    (S : Set (ι → F)) (u : ι → F) (x : nonzeroSubset S) :
    genericEvalMap (dotProductBilin F F) S u x = u ⬝ᵥ x.val :=
  dotProductBilin_apply_apply F F u x.val

end GenericEvalDef

/-! ### 2. Kernel, subspace saturation, and exact dimension -/

section KernelAndDimension

/-- For any reflexive bilinear form `B`, the kernel of `genericEvalMap B S` is the orthogonal
complement `B.orthogonal (Submodule.span F S)`. -/
theorem ker_genericEvalMap {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {B : LinearMap.BilinForm F V} (hB : B.IsRefl) (S : Set V) :
    LinearMap.ker (genericEvalMap B S) = B.orthogonal (Submodule.span F S) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
  change (fun x : nonzeroSubset S ↦ B u x.val) = 0 ↔ u ∈ (Submodule.span F S).orthogonalBilin B
  rw [Submodule.mem_orthogonalBilin_span]
  constructor
  · intro hu x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact B.zero_left u
    · exact hB.eq_iff.mp (congrFun hu ⟨x, hx, hx0⟩)
  · intro hu
    ext ⟨x, hx, _⟩
    exact hB.eq_iff.mp (hu hx)

/-- For the standard Euclidean dot product on `ι → F`, the kernel of `genericEvalMap` is the
Euclidean dual `Submodule.euclideanDual (Submodule.span F S)`. -/
theorem ker_euclideanGenericEvalMap {F ι : Type*} [CommSemiring F] [Fintype ι]
    (S : Set (ι → F)) :
    LinearMap.ker (genericEvalMap (dotProductBilin F F) S) =
      Submodule.euclideanDual (Submodule.span F S) := by
  rw [ker_genericEvalMap (TauCeti.isSymm_dotProductBilin (R := F) (ι := ι)).isRefl S,
    Submodule.euclideanDual_eq_orthogonalBilin]
  rfl

/-- Over a field `F`, for any reflexive nondegenerate bilinear form `B` on a finite-dimensional
space `V`, the dimension of `genericEvalCode B S` equals `Module.finrank F (Submodule.span F S)`. -/
theorem finrank_genericEvalCode {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hBsym : B.IsRefl)
    (hBnd : B.Nondegenerate) (S : Set V) :
    Module.finrank F (genericEvalCode B S) = Module.finrank F (Submodule.span F S) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (genericEvalMap B S)
  rw [ker_genericEvalMap hBsym S, LinearMap.BilinForm.finrank_orthogonal hBnd] at hrk
  have hle : Module.finrank F (Submodule.span F S) ≤ Module.finrank F V :=
    Submodule.finrank_le _
  change Module.finrank F (genericEvalCode B S) +
      (Module.finrank F V - Module.finrank F (Submodule.span F S)) = Module.finrank F V at hrk
  omega

/-- Over a field `F`, the dimension of `euclideanGenericEvalCode S` equals
`Module.finrank F (Submodule.span F S)`. -/
theorem finrank_euclideanGenericEvalCode {F ι : Type*} [Field F] [Fintype ι]
    (S : Set (ι → F)) :
    Module.finrank F (euclideanGenericEvalCode S) = Module.finrank F (Submodule.span F S) :=
  finrank_genericEvalCode (TauCeti.isSymm_dotProductBilin (R := F) (ι := ι)).isRefl
    (TauCeti.dotProductBilin_isPerfPair F ι).nondegenerate S

/-- **Subspace saturation**: if `S ⊆ W` inside a finite-dimensional `F`-vector space over a finite
field `F`, with `1 ≤ finrank F W` and `|F| ^ (finrank F W - 1) < Fintype.card (nonzeroSubset S)`,
then `Submodule.span F S = W`. -/
theorem span_eq_of_subset {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Set V} {W : Submodule F V} (hSW : S ⊆ W)
    (hW : 1 ≤ Module.finrank F W) [Fintype (nonzeroSubset S)]
    (hcard : Fintype.card F ^ (Module.finrank F W - 1) < Fintype.card (nonzeroSubset S)) :
    Submodule.span F S = W := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  have hspan_le : Submodule.span F S ≤ W := Submodule.span_le.mpr hSW
  by_contra hne
  have hlt : Module.finrank F (Submodule.span F S) < Module.finrank F W :=
    lt_of_le_of_ne (Submodule.finrank_mono hspan_le)
      (fun heq ↦ hne (Submodule.eq_of_le_of_finrank_le hspan_le heq.ge))
  have hdim_le : Module.finrank F (Submodule.span F S) ≤ Module.finrank F W - 1 := by
    have := Nat.sub_add_cancel hW
    omega
  have hinj : Function.Injective (fun x : nonzeroSubset S ↦
      (⟨x.val, Submodule.subset_span x.property.1⟩ : Submodule.span F S)) :=
    fun x y hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
  have hcard_le : Fintype.card (nonzeroSubset S) ≤ Fintype.card (Submodule.span F S) :=
    Fintype.card_le_of_injective _ hinj
  have hspan_card : Fintype.card (Submodule.span F S) =
      Fintype.card F ^ Module.finrank F (Submodule.span F S) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card]
  have hpow_le : Fintype.card F ^ Module.finrank F (Submodule.span F S) ≤
      Fintype.card F ^ (Module.finrank F W - 1) :=
    Nat.pow_le_pow_right Fintype.card_pos hdim_le
  omega

/-- Under the subspace-saturation hypothesis `|F| ^ (finrank F W - 1) < |nonzeroSubset S|`, the
kernel of `genericEvalMap B S` equals `B.orthogonal W`. -/
theorem ker_genericEvalMap_eq_orthogonal_of_subset {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {S : Set V} {W : Submodule F V} (hSW : S ⊆ W)
    (hW : 1 ≤ Module.finrank F W) (hBsym : B.IsRefl) [Fintype (nonzeroSubset S)]
    (hcard : Fintype.card F ^ (Module.finrank F W - 1) < Fintype.card (nonzeroSubset S)) :
    LinearMap.ker (genericEvalMap B S) = B.orthogonal W := by
  rw [ker_genericEvalMap hBsym S, span_eq_of_subset hSW hW hcard]

/-- Under the subspace-saturation hypothesis `|F| ^ (finrank F W - 1) < |nonzeroSubset S|`, the
dimension of `genericEvalCode B S` equals `Module.finrank F W`. -/
theorem finrank_genericEvalCode_eq_of_subset {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {S : Set V} {W : Submodule F V} (hSW : S ⊆ W)
    (hW : 1 ≤ Module.finrank F W) (hBsym : B.IsRefl) (hBnd : B.Nondegenerate)
    [Fintype (nonzeroSubset S)]
    (hcard : Fintype.card F ^ (Module.finrank F W - 1) < Fintype.card (nonzeroSubset S)) :
    Module.finrank F (genericEvalCode B S) = Module.finrank F W := by
  rw [finrank_genericEvalCode hBsym hBnd S, span_eq_of_subset hSW hW hcard]

end KernelAndDimension

/-! ### 3. Balancedness of linear functionals on subspaces -/

section SubspaceBalancedness

/-- **Balancedness on subspaces**: if `W ≤ V` is a submodule, `B` is reflexive, and
`u ∉ B.orthogonal W`, then for every scalar `c : F`, the fiber `{x : W // B u x.1 = c}` has
cardinality `|F| ^ (finrank F W - 1)`. -/
theorem card_bilin_eq_on_submodule_of_not_mem_orthogonal {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (W : Submodule F V) [Fintype W] (hBsym : B.IsRefl)
    (u : V) (hu : u ∉ B.orthogonal W) (c : F) :
    Fintype.card {x : W // B u x.val = c} = Fintype.card F ^ (Module.finrank F W - 1) := by
  classical
  let φ : W →ₗ[F] F :=
    { toFun := fun x ↦ B u x.val
      map_add' := fun x y ↦ B.add_right u x.val y.val
      map_smul' := fun a x ↦ by simp [B.smul_right] }
  have hex : ∃ w : W, φ w ≠ 0 := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
    push Not at hu
    obtain ⟨w, hwW, hwu⟩ := hu
    exact ⟨⟨w, hwW⟩, fun h0 ↦ hwu (hBsym.eq_iff.mp h0)⟩
  obtain ⟨w₀, hw₀⟩ := hex
  have hsurj : Function.Surjective φ := fun a ↦
    ⟨(a * (φ w₀)⁻¹) • w₀, by simp [mul_assoc, inv_mul_cancel₀ hw₀]⟩
  obtain ⟨x_c, hx_c⟩ := hsurj c
  have hequiv : LinearMap.ker φ ≃ {x : W // B u x.val = c} :=
    { toFun := fun y ↦ ⟨x_c + y.val, by
        have hy : φ y.val = 0 := LinearMap.mem_ker.mp y.property
        change φ (x_c + y.val) = c
        rw [map_add, hx_c, hy, add_zero]⟩
      invFun := fun x ↦ ⟨x.val - x_c, by
        rw [LinearMap.mem_ker, map_sub]
        change φ x.val - φ x_c = 0
        rw [hx_c]
        exact sub_eq_zero.mpr x.property⟩
      left_inv := fun y ↦ Subtype.ext (add_sub_cancel_left x_c y.val)
      right_inv := fun x ↦ Subtype.ext (add_sub_cancel x_c x.val) }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrk
  have hker_dim : Module.finrank F (LinearMap.ker φ) = Module.finrank F W - 1 := by omega
  rw [← Fintype.card_congr hequiv, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F), hker_dim, Nat.card_eq_fintype_card]

/-- Over `ZMod p`, if `B` is reflexive and `u ∉ B.orthogonal W`, then for any primitive additive
character `ψ : AddChar (ZMod p) ℂ`, the character sum `∑ x : W, ψ (B u x.1)` vanishes. -/
theorem sum_addChar_bilin_submodule_eq_zero {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V} (W : Submodule (ZMod p) V)
    [Fintype W] (hBsym : B.IsRefl) (u : V) (hu : u ∉ B.orthogonal W)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    ∑ x : W, ψ (B u x.val) = 0 := by
  let φ : AddChar W ℂ := ψ.compAddMonoidHom
    { toFun := fun x ↦ B u x.val
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [B.add_right] }
  have hne : φ ≠ 1 := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
    push Not at hu
    obtain ⟨w, hwW, hwu⟩ := hu
    have hbu : B u w ≠ 0 := fun h0 ↦ hwu (hBsym.eq_iff.mp h0)
    rw [AddChar.ne_one_iff]
    refine ⟨⟨w, hwW⟩, ?_⟩
    change ψ (B u w) ≠ 1
    rwa [Ne, hψ.zmod_char_eq_one_iff p]
  exact AddChar.sum_eq_zero_of_ne_one hne

end SubspaceBalancedness

/-! ### 4. Character-sum Hamming weight formulas -/

section CharacterSumWeight

private lemma sub_sum_erase_zero_addChar {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}
    (hψ : ψ.IsPrimitive) (a : ZMod p) :
    (p - 1 : ℂ) - ∑ y ∈ Finset.univ.erase (0 : ZMod p), ψ (y * a) =
      if a = 0 then 0 else (p : ℂ) := by
  have horth : ∑ y : ZMod p, ψ (y * a) = if a = 0 then (p : ℂ) else 0 := by
    simpa [ZMod.card] using AddChar.sum_mulShift a hψ
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun y ↦ ψ (y * a)) (Finset.mem_univ (0 : ZMod p))
  rw [zero_mul, AddChar.map_zero_eq_one] at hsplit
  rw [← hsplit] at horth
  split_ifs at horth ⊢ <;> linear_combination -horth

/-- **Character-sum Hamming weight formula**: over `ZMod p`, for any `S : Set V`, `u : V`, and
primitive additive character `ψ : AddChar (ZMod p) ℂ`,
`p * wt_H(genericEvalMap B S u)` equals
`(p - 1) * |nonzeroSubset S| - ∑_{y ≠ 0} ∑_{x ∈ S \ {0}} ψ(y * B u x)`. -/
theorem card_mul_hammingNorm_genericEvalMap {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V) (S : Set V)
    [Fintype (nonzeroSubset S)] (u : V) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    (p : ℂ) * (hammingNorm (genericEvalMap B S u) : ℂ) =
      (p - 1 : ℂ) * (Fintype.card (nonzeroSubset S) : ℂ) -
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ x : nonzeroSubset S, ψ (y * B u x.val) := by
  have hsum :
      ∑ x : nonzeroSubset S,
        ((p - 1 : ℂ) - ∑ y ∈ Finset.univ.erase (0 : ZMod p), ψ (y * B u x.val)) =
      ∑ x : nonzeroSubset S, (if B u x.val = 0 then (0 : ℂ) else (p : ℂ)) :=
    Finset.sum_congr rfl fun x _ ↦ sub_sum_erase_zero_addChar hψ (B u x.val)
  have hlhs :
      ∑ x : nonzeroSubset S,
        ((p - 1 : ℂ) - ∑ y ∈ Finset.univ.erase (0 : ZMod p), ψ (y * B u x.val)) =
      (p - 1 : ℂ) * (Fintype.card (nonzeroSubset S) : ℂ) -
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ x : nonzeroSubset S, ψ (y * B u x.val) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      Finset.sum_comm]
  have hrhs :
      ∑ x : nonzeroSubset S, (if B u x.val = 0 then (0 : ℂ) else (p : ℂ)) =
        (p : ℂ) * (hammingNorm (genericEvalMap B S u) : ℂ) := by
    have hite : ∀ x : nonzeroSubset S,
        (if B u x.val = 0 then (0 : ℂ) else (p : ℂ)) =
          if genericEvalMap B S u x ≠ 0 then (p : ℂ) else 0 := fun x ↦ by
      by_cases hx : B u x.val = 0 <;> simp [hx]
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  exact hrhs.symm.trans (hsum.symm.trans hlhs)

/-- Full-set version of `card_mul_hammingNorm_genericEvalMap` summed over `S.toFinset`: the `x = 0`
terms cancel identically between `(p - 1) * |S|` and `∑_{y ≠ 0} ψ(y * B u 0) = p - 1`. -/
theorem card_mul_hammingNorm_genericEvalMap_toFinset {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V)
    (S : Set V) [Fintype S] [Fintype (nonzeroSubset S)] (u : V)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    (p : ℂ) * (hammingNorm (genericEvalMap B S u) : ℂ) =
      (p - 1 : ℂ) * (S.toFinset.card : ℂ) -
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), ∑ x ∈ S.toFinset, ψ (y * B u x) := by
  classical
  have herase_sum : ∀ y : ZMod p,
      ∑ x ∈ S.toFinset.erase 0, ψ (y * B u x) = ∑ x : nonzeroSubset S, ψ (y * B u x.val) := by
    intro y
    refine Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp (Finset.mem_of_mem_erase hx),
      Finset.ne_of_mem_erase hx⟩) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro x _
      exact ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Set.mem_toFinset.mpr x.property.1⟩,
        Subtype.ext rfl⟩
    · intro _ _
      rfl
  rw [card_mul_hammingNorm_genericEvalMap B S u hψ]
  by_cases h0 : (0 : V) ∈ S
  · have h0fin : (0 : V) ∈ S.toFinset := Set.mem_toFinset.mpr h0
    have hcard_S : (S.toFinset.card : ℂ) = (Fintype.card (nonzeroSubset S) : ℂ) + 1 := by
      have h1 : S.toFinset.card = (S.toFinset.erase 0).card + 1 :=
        (Finset.card_erase_add_one h0fin).symm
      rw [← fintype_card_nonzeroSubset_eq_card_erase S] at h1
      exact_mod_cast h1
    have hsum_S : ∀ y : ZMod p,
        ∑ x ∈ S.toFinset, ψ (y * B u x) = 1 + ∑ x : nonzeroSubset S, ψ (y * B u x.val) := by
      intro y
      rw [← Finset.add_sum_erase S.toFinset (fun x ↦ ψ (y * B u x)) h0fin, B.zero_right, mul_zero,
        AddChar.map_zero_eq_one, herase_sum]
    have herase_card : ((Finset.univ.erase (0 : ZMod p)).card : ℂ) = (p - 1 : ℂ) := by
      have hc : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hp1 : 1 ≤ p := Nat.Prime.one_lt Fact.out |>.le
      rw [hc, Nat.cast_sub hp1, Nat.cast_one]
    simp_rw [hsum_S]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, herase_card, hcard_S]
    ring
  · have h0fin : (0 : V) ∉ S.toFinset := mt Set.mem_toFinset.mp h0
    have herase_eq : S.toFinset.erase 0 = S.toFinset := Finset.erase_eq_of_notMem h0fin
    have hcard_S : S.toFinset.card = Fintype.card (nonzeroSubset S) := by
      rw [fintype_card_nonzeroSubset_eq_card_erase S, herase_eq]
    have hsum_S : ∀ y : ZMod p,
        ∑ x ∈ S.toFinset, ψ (y * B u x) = ∑ x : nonzeroSubset S, ψ (y * B u x.val) := by
      intro y
      rw [← herase_eq, herase_sum]
    simp_rw [hsum_S]
    rw [hcard_S]

private lemma zmod_three_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma exp_two_pi_I_div_three_primitive :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma one_add_omega_add_omega_sq :
    1 + Complex.exp (2 * Real.pi * Complex.I / 3) +
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 = 0 := by
  have hprim := exp_two_pi_I_div_three_primitive
  have hgeom := hprim.geom_sum_eq_zero (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ, add_assoc] using hgeom

/-- **Ternary symmetric-set character sum and weight formula (over `nonzeroSubset S`)**: over
`ZMod 3`, if `S` is symmetric (`∀ x ∈ S, -x ∈ S`), then
`∑ x : nonzeroSubset S, exp(2πi / 3) ^ (B u x.1).val` equals an integer `Z : ℤ` and
`3 * wt_H(genericEvalMap B S u) = 2 * |nonzeroSubset S| - 2 * Z`. -/
theorem exists_int_sum_exp_ternary_of_neg_mem {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V} [Fintype (nonzeroSubset S)]
    (hS : ∀ x ∈ S, -x ∈ S) (u : V) :
    ∃ Z : ℤ,
      ∑ x : nonzeroSubset S, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x.val).val = (Z : ℂ) ∧
        (3 : ℤ) * (hammingNorm (genericEvalMap B S u) : ℤ) =
          2 * (Fintype.card (nonzeroSubset S) : ℤ) - 2 * Z := by
  classical
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let U : Finset (nonzeroSubset S) := Finset.univ
  let F0 := U.filter fun x ↦ B u x.val = 0
  let F1 := U.filter fun x ↦ B u x.val = 1
  let F2 := U.filter fun x ↦ B u x.val = 2
  have hneg_mem : ∀ x : nonzeroSubset S, -x.val ∈ S ∧ -x.val ≠ 0 := fun x ↦
    ⟨hS x.val x.property.1, neg_ne_zero.mpr x.property.2⟩
  have hcard12 : F1.card = F2.card := by
    refine Finset.card_bij (fun x _ ↦ ⟨-x.val, hneg_mem x⟩) ?_ ?_ ?_
    · intro x hx
      have hx1 : B u x.val = 1 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change B u (-x.val) = 2
      rw [B.neg_right, hx1]
      decide
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (neg_injective (congrArg Subtype.val h))
    · intro y hy
      have hy2 : B u y.val = 2 := (Finset.mem_filter.mp hy).2
      refine ⟨⟨-y.val, hneg_mem y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Subtype.ext (neg_neg y.val)⟩
      change B u (-y.val) = 1
      rw [B.neg_right, hy2]
      decide
  have hpart : ∀ x ∈ U, (B u x.val = 0 ∨ B u x.val = 1) ∨ B u x.val = 2 := fun x _ ↦ by
    rcases zmod_three_cases (B u x.val) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hdisj01 : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hdisj012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun x hx01 hx2 ↦ by
    have h2 : B u x.val = 2 := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · rw [(Finset.mem_filter.mp hx0).2] at h2; exact absurd h2 (by decide)
    · rw [(Finset.mem_filter.mp hx1).2] at h2; exact absurd h2 (by decide)
  have hunion : (F0 ∪ F1) ∪ F2 = U := by
    ext x
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hpart x hx with (h | h) | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
  have hcard_total : Fintype.card (nonzeroSubset S) = F0.card + 2 * F1.card := by
    have hc : U.card = F0.card + F1.card + F2.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj012,
        Finset.card_union_of_disjoint hdisj01]
    rw [Finset.card_univ] at hc
    omega
  have hwt : hammingNorm (genericEvalMap B S u) = 2 * F1.card := by
    have hfilt : (Finset.univ.filter fun x : nonzeroSubset S ↦ genericEvalMap B S u x ≠ 0) =
        F1 ∪ F2 := by
      ext x
      dsimp only [F1, F2, U]
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        genericEvalMap_apply]
      simp only [Finset.mem_univ, ne_eq, true_and]
      rcases zmod_three_cases (B u x.val) with h | h | h <;> rw [h] <;> decide
    have hdisj12 : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
      rw [h1] at h2
      exact absurd h2 (by decide)
    change (Finset.univ.filter fun x : nonzeroSubset S ↦ genericEvalMap B S u x ≠ 0).card = _
    rw [hfilt, Finset.card_union_of_disjoint hdisj12, hcard12]
    omega
  have hsum :
      ∑ x : nonzeroSubset S, ω ^ (B u x.val).val = ((F0.card : ℤ) - (F1.card : ℤ) : ℂ) := by
    change ∑ x ∈ U, ω ^ (B u x.val).val = _
    rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hs0 : ∑ x ∈ F0, ω ^ (B u x.val).val = (F0.card : ℂ) := by
      have hterm : ∀ x ∈ F0, ω ^ (B u x.val).val = 1 := fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs1 : ∑ x ∈ F1, ω ^ (B u x.val).val = (F1.card : ℂ) * ω := by
      have hterm : ∀ x ∈ F1, ω ^ (B u x.val).val = ω := fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2]
        have hval : (1 : ZMod 3).val = 1 := rfl
        rw [hval, pow_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ F2, ω ^ (B u x.val).val = (F1.card : ℂ) * ω ^ 2 := by
      have hterm : ∀ x ∈ F2, ω ^ (B u x.val).val = ω ^ 2 := fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2]
        have hval : (2 : ZMod 3).val = 2 := rfl
        rw [hval]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard12]
    have hω : 1 + ω + ω ^ 2 = 0 := one_add_omega_add_omega_sq
    rw [hs0, hs1, hs2]
    push_cast
    linear_combination (F1.card : ℂ) * hω
  dsimp only [ω] at hsum
  have hsum' : ∑ x : nonzeroSubset S,
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x.val).val =
      (((F0.card : ℤ) - (F1.card : ℤ) : ℤ) : ℂ) := by
    simpa using hsum
  refine ⟨(F0.card : ℤ) - (F1.card : ℤ), hsum', ?_⟩
  omega

/-- **Ternary symmetric-set character sum and weight formula (over `S.toFinset`)**: over
`ZMod 3`, if `S` is symmetric (`∀ x ∈ S, -x ∈ S`), then
`∑ x ∈ S.toFinset, exp(2πi / 3) ^ (B u x).val` equals an integer `Z : ℤ` and
`3 * wt_H(genericEvalMap B S u) = 2 * S.toFinset.card - 2 * Z`. -/
theorem exists_int_sum_exp_ternary_of_neg_mem_toFinset {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] (B : LinearMap.BilinForm (ZMod 3) V) {S : Set V}
    [Fintype S] [Fintype (nonzeroSubset S)] (hS : ∀ x ∈ S, -x ∈ S) (u : V) :
    ∃ Z : ℤ,
      ∑ x ∈ S.toFinset, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (B u x).val = (Z : ℂ) ∧
        (3 : ℤ) * (hammingNorm (genericEvalMap B S u) : ℤ) =
          2 * (S.toFinset.card : ℤ) - 2 * Z := by
  classical
  obtain ⟨Z₀, hsum₀, hwt₀⟩ := exists_int_sum_exp_ternary_of_neg_mem B hS u
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have herase :
      ∑ x ∈ S.toFinset.erase 0, ω ^ (B u x).val = ∑ x : nonzeroSubset S, ω ^ (B u x.val).val := by
    refine Finset.sum_bij (fun x hx ↦ ⟨x, Set.mem_toFinset.mp (Finset.mem_of_mem_erase hx),
      Finset.ne_of_mem_erase hx⟩) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro x _
      exact ⟨x.val, Finset.mem_erase.mpr ⟨x.property.2, Set.mem_toFinset.mpr x.property.1⟩,
        Subtype.ext rfl⟩
    · intro _ _; rfl
  by_cases h0 : (0 : V) ∈ S
  · have h0fin : (0 : V) ∈ S.toFinset := Set.mem_toFinset.mpr h0
    refine ⟨Z₀ + 1, ?_, ?_⟩
    · change ∑ x ∈ S.toFinset, ω ^ (B u x).val = ((Z₀ + 1 : ℤ) : ℂ)
      rw [← Finset.add_sum_erase S.toFinset (fun x ↦ ω ^ (B u x).val) h0fin, B.zero_right,
        ZMod.val_zero, pow_zero, herase, hsum₀]
      push_cast
      ring
    · have hc : S.toFinset.card = Fintype.card (nonzeroSubset S) + 1 := by
        rw [fintype_card_nonzeroSubset_eq_card_erase S, Finset.card_erase_add_one h0fin]
      omega
  · have h0fin : (0 : V) ∉ S.toFinset := mt Set.mem_toFinset.mp h0
    have heq : S.toFinset.erase 0 = S.toFinset := Finset.erase_eq_of_notMem h0fin
    refine ⟨Z₀, ?_, ?_⟩
    · change ∑ x ∈ S.toFinset, ω ^ (B u x).val = (Z₀ : ℂ)
      rw [← heq, herase, hsum₀]
    · have hc : S.toFinset.card = Fintype.card (nonzeroSubset S) := by
        rw [fintype_card_nonzeroSubset_eq_card_erase S, heq]
      omega

end CharacterSumWeight

/-! ### 5. Fiber-counting weight distribution, minimum distance, and concrete witnesses -/

section WeightDistributionAndMinDist

/-- **Fiber-counting formula**: for every weight `w : ℕ`, the number of vectors `u : V` whose
evaluation `genericEvalMap B S u` has Hamming weight `w` equals
`Fintype.card (LinearMap.ker (genericEvalMap B S))` times
`Set.weightDistribution (genericEvalCode B S : Set _) w`. -/
theorem card_fiber_hammingNorm_genericEvalMap {F V : Type*} [CommRing F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] (B : LinearMap.BilinForm F V) (S : Set V)
    [Fintype (nonzeroSubset S)] [Fintype (LinearMap.ker (genericEvalMap B S))] (w : ℕ) :
    Fintype.card {u : V // hammingNorm (genericEvalMap B S u) = w} =
      Fintype.card (LinearMap.ker (genericEvalMap B S)) *
        Set.weightDistribution (genericEvalCode B S : Set (nonzeroSubset S → F)) w := by
  let _ : DecidableEq V := Classical.decEq V
  let f := genericEvalMap B S
  let C : Set (nonzeroSubset S → F) := (genericEvalCode B S : Set (nonzeroSubset S → F))
  let Uw : Finset V := Finset.univ.filter fun u : V ↦ hammingNorm (f u) = w
  let Tw : Finset (nonzeroSubset S → F) := Uw.image f
  have hmaps : ∀ u ∈ Uw, f u ∈ Tw := fun u hu ↦ Finset.mem_image_of_mem f hu
  have hfib_card : ∀ c ∈ Tw,
      (Uw.filter fun u ↦ f u = c).card = Fintype.card (LinearMap.ker f) := by
    intro c hc
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hc
    have hwc : hammingNorm (f u₀) = w := (Finset.mem_filter.mp hu₀).2
    have heq : Uw.filter (fun u ↦ f u = f u₀) =
        Finset.univ.image (fun k : LinearMap.ker f ↦ u₀ + k.val) := by
      ext u
      simp only [Uw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, hfu⟩
        refine ⟨⟨u - u₀, ?_⟩, add_sub_cancel u₀ u⟩
        rw [LinearMap.mem_ker, map_sub, hfu, sub_self]
      · rintro ⟨k, rfl⟩
        have hk : f k.val = 0 := LinearMap.mem_ker.mp k.property
        have hfu : f (u₀ + k.val) = f u₀ := by rw [map_add, hk, add_zero]
        exact ⟨hfu ▸ hwc, hfu⟩
    have hinj : Function.Injective (fun k : LinearMap.ker f ↦ u₀ + k.val) :=
      fun k₁ k₂ h ↦ Subtype.ext (add_left_cancel h)
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hTw : Tw.card = Set.weightDistribution C w := by
    rw [Set.weightDistribution_def, ← Fintype.card_coe Tw, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun c ↦ ⟨c.val, by
          obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp c.property
          exact ⟨⟨u, hfu⟩, hfu ▸ (Finset.mem_filter.mp hu).2⟩⟩
        invFun := fun c ↦ ⟨c.val, by
          obtain ⟨⟨u, hfu⟩, hwc⟩ := c.property
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu.symm ▸ hwc⟩,
            hfu⟩⟩
        left_inv := fun c ↦ Subtype.ext rfl
        right_inv := fun c ↦ Subtype.ext rfl }
  have hUw : Fintype.card {u : V // hammingNorm (f u) = w} = Uw.card := by
    rw [Fintype.card_subtype]
  rw [hUw, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib_card,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hTw, mul_comm]

/-- Exact division formula for the weight distribution of `genericEvalCode B S`. -/
theorem weightDistribution_genericEvalCode_eq_div {F V : Type*} [CommRing F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] (B : LinearMap.BilinForm F V) (S : Set V)
    [Fintype (nonzeroSubset S)] [Fintype (LinearMap.ker (genericEvalMap B S))] (w : ℕ) :
    Set.weightDistribution (genericEvalCode B S : Set (nonzeroSubset S → F)) w =
      Fintype.card {u : V // hammingNorm (genericEvalMap B S u) = w} /
        Fintype.card (LinearMap.ker (genericEvalMap B S)) := by
  rw [card_fiber_hammingNorm_genericEvalMap B S w, Nat.mul_div_cancel_left _ Fintype.card_pos]

/-- Power-of-`|F|` division formula for the weight distribution of `genericEvalCode B S` when `B`
is reflexive and nondegenerate. -/
theorem weightDistribution_genericEvalCode_eq_div_pow {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    {B : LinearMap.BilinForm F V} (hBsym : B.IsRefl) (hBnd : B.Nondegenerate) (S : Set V)
    [Fintype (nonzeroSubset S)] (w : ℕ) :
    Set.weightDistribution (genericEvalCode B S : Set (nonzeroSubset S → F)) w =
      Fintype.card {u : V // hammingNorm (genericEvalMap B S u) = w} /
        Fintype.card F ^ (Module.finrank F V - Module.finrank F (Submodule.span F S)) := by
  classical
  rw [weightDistribution_genericEvalCode_eq_div B S w]
  congr 1
  have hrk := LinearMap.finrank_range_add_finrank_ker (genericEvalMap B S)
  rw [← genericEvalCode_def, finrank_genericEvalCode hBsym hBnd S] at hrk
  have hker_dim : Module.finrank F (LinearMap.ker (genericEvalMap B S)) =
      Module.finrank F V - Module.finrank F (Submodule.span F S) := by omega
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hker_dim,
    Nat.card_eq_fintype_card]

/-- `genericEvalCode B S` is nonzero if and only if `LinearMap.ker (genericEvalMap B S) ≠ ⊤`. -/
theorem genericEvalCode_ne_bot_iff {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    (B : LinearMap.BilinForm F V) (S : Set V) :
    genericEvalCode B S ≠ ⊥ ↔ LinearMap.ker (genericEvalMap B S) ≠ ⊤ := by
  rw [ne_eq, ne_eq, genericEvalCode_def, LinearMap.range_eq_bot, LinearMap.ker_eq_top]

/-- Characterization of `Set.hammingMinDist (genericEvalCode B S : Set _)` as the infimum of
`hammingNorm (genericEvalMap B S u)` over `u ∉ LinearMap.ker (genericEvalMap B S)`. -/
theorem hammingMinDist_genericEvalCode_eq {F V : Type*} [CommRing F] [DecidableEq F]
    [AddCommGroup V] [Module F V] (B : LinearMap.BilinForm F V) (S : Set V)
    [Fintype (nonzeroSubset S)] :
    Set.hammingMinDist (genericEvalCode B S : Set (nonzeroSubset S → F)) =
      sInf {d : ℕ | ∃ u : V, u ∉ LinearMap.ker (genericEvalMap B S) ∧
        hammingNorm (genericEvalMap B S u) = d} := by
  rw [← Submodule.coe_toAddSubgroup, Set.hammingMinDist_eq_sInf_hammingNorm]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Submodule.mem_toAddSubgroup,
    mem_genericEvalCode_iff, LinearMap.mem_ker]
  constructor
  · rintro ⟨c, ⟨u, rfl⟩, hu0, rfl⟩
    exact ⟨u, hu0, rfl⟩
  · rintro ⟨u, hu0, rfl⟩
    exact ⟨genericEvalMap B S u, ⟨u, rfl⟩, hu0, rfl⟩

/-- When `genericEvalCode B S ≠ ⊥`, its minimum distance is attained by `genericEvalMap B S u`
for some `u ∉ LinearMap.ker (genericEvalMap B S)`. -/
theorem exists_hammingNorm_eq_hammingMinDist_genericEvalCode {F V : Type*} [CommRing F]
    [DecidableEq F] [AddCommGroup V] [Module F V] (B : LinearMap.BilinForm F V) (S : Set V)
    [Fintype (nonzeroSubset S)] (hC : genericEvalCode B S ≠ ⊥) :
    ∃ u : V, u ∉ LinearMap.ker (genericEvalMap B S) ∧
      hammingNorm (genericEvalMap B S u) =
        Set.hammingMinDist (genericEvalCode B S : Set (nonzeroSubset S → F)) := by
  have hC' : (genericEvalCode B S).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0, hd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'
  rw [Submodule.coe_toAddSubgroup] at hd
  have hc' : c ∈ genericEvalCode B S := hc
  obtain ⟨u, hu⟩ := mem_genericEvalCode_iff.mp hc'
  refine ⟨u, fun hker ↦ hc0 (hu ▸ LinearMap.mem_ker.mp hker), ?_⟩
  rw [hu]
  exact hd

/-- Lower-bound characterization of the minimum distance of a nonzero `genericEvalCode B S`. -/
theorem le_hammingMinDist_genericEvalCode_iff {F V : Type*} [CommRing F] [DecidableEq F]
    [AddCommGroup V] [Module F V] (B : LinearMap.BilinForm F V) (S : Set V)
    [Fintype (nonzeroSubset S)] (hC : genericEvalCode B S ≠ ⊥) {d : ℕ} :
    d ≤ Set.hammingMinDist (genericEvalCode B S : Set (nonzeroSubset S → F)) ↔
      ∀ u : V, u ∉ LinearMap.ker (genericEvalMap B S) → d ≤ hammingNorm (genericEvalMap B S u) := by
  have hC' : (genericEvalCode B S).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC']
  constructor
  · intro h u hu
    exact h (genericEvalMap B S u) ⟨u, rfl⟩ (fun h0 ↦ hu (LinearMap.mem_ker.mpr h0))
  · rintro h c hc hc0
    have hc' : c ∈ genericEvalCode B S := hc
    obtain ⟨u, hu⟩ := mem_genericEvalCode_iff.mp hc'
    rw [← hu] at hc0 ⊢
    exact h u (fun hker ↦ hc0 (LinearMap.mem_ker.mp hker))

end WeightDistributionAndMinDist

/-! ### 6. Concrete ternary non-vacuity and parameter witnesses -/

section ConcreteWitnesses

private lemma finrank_fin_three_zmod_three :
    Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 3 := by
  simp

private lemma card_fin_three_zmod_three :
    Fintype.card (Fin 3 → ZMod 3) = 27 := by
  simp [ZMod.card]

private lemma card_univ_nonzeroSubset_fin_three_zmod_three :
    Fintype.card (nonzeroSubset (Set.univ : Set (Fin 3 → ZMod 3))) = 26 := by
  have h0 : (0 : Fin 3 → ZMod 3) ∈ (Set.univ : Set (Fin 3 → ZMod 3)) := Set.mem_univ 0
  rw [fintype_card_nonzeroSubset_of_zero_mem h0]
  simp [ZMod.card]

private lemma hammingNorm_euclidean_univ_eq {u : Fin 3 → ZMod 3} (hu : u ≠ 0) :
    hammingNorm
      (genericEvalMap (dotProductBilin (ZMod 3) (ZMod 3)) Set.univ u) = 18 := by
  classical
  let B : LinearMap.BilinForm (ZMod 3) (Fin 3 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  have hnd : B.Nondegenerate :=
    (TauCeti.dotProductBilin_isPerfPair (ZMod 3) (Fin 3)).nondegenerate
  have hsym : B.IsRefl :=
    (TauCeti.isSymm_dotProductBilin (R := ZMod 3) (ι := Fin 3)).isRefl
  have hu_orth : u ∉ B.orthogonal ⊤ := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hnd, Submodule.mem_bot]
    exact hu
  have hfib := card_bilin_eq_on_submodule_of_not_mem_orthogonal
    (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) hsym u hu_orth 0
  rw [finrank_top, finrank_fin_three_zmod_three, ZMod.card] at hfib
  norm_num at hfib
  have hzero_all : (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ u ⬝ᵥ x = 0).card = 9 := by
    have heq : (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ u ⬝ᵥ x = 0).card =
        Fintype.card {x : (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) //
          B u x.val = 0} := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun x _ ↦ ⟨x, Submodule.mem_top⟩) ?_ ?_ ?_
      · intro x hx
        have hux : u ⬝ᵥ x = 0 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [B] using hux⟩
      · intro x₁ _ x₂ _ h
        exact congrArg Subtype.val h
      · intro x hx
        exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [B] using (Finset.mem_filter.mp hx).2⟩, Subtype.ext rfl⟩
    rw [heq, hfib]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3 → ZMod 3))) (fun x ↦ u ⬝ᵥ x = 0)
  rw [Finset.card_univ, card_fin_three_zmod_three, hzero_all] at hpart
  have hbij : hammingNorm (genericEvalMap B Set.univ u) =
      (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ ¬ u ⬝ᵥ x = 0).card := by
    change (Finset.univ.filter fun x : nonzeroSubset (Set.univ : Set (Fin 3 → ZMod 3)) ↦
      genericEvalMap B Set.univ u x ≠ 0).card = _
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      have hne : u ⬝ᵥ x.val ≠ 0 := by simpa [B] using (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro x hx
      have hne : u ⬝ᵥ x ≠ 0 := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact ⟨⟨x, Set.mem_univ x, hx0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [B] using hne⟩, rfl⟩
  change hammingNorm (genericEvalMap B Set.univ u) = 18
  omega

/-- **Concrete witness 1 (`[26, 3, 18]_3` ternary simplex code)**: on `Fin 3 → ZMod 3` with
`S = Set.univ`, `euclideanGenericEvalCode Set.univ` has length `26`, dimension `3`, minimum
distance `18`, and one-weight distribution `A_0 = 1`, `A_{18} = 26`, and `A_w = 0` otherwise. -/
theorem ternarySimplexUnivEvalCode_parameters :
    let S : Set (Fin 3 → ZMod 3) := Set.univ
    let C := euclideanGenericEvalCode S
    Fintype.card (nonzeroSubset S) = 26 ∧
      Module.finrank (ZMod 3) C = 3 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 18 then 26 else 0) ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 18 := by
  dsimp only
  let S : Set (Fin 3 → ZMod 3) := Set.univ
  have hlen : Fintype.card (nonzeroSubset S) = 26 :=
    card_univ_nonzeroSubset_fin_three_zmod_three
  classical
  let B : LinearMap.BilinForm (ZMod 3) (Fin 3 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  have hsym : B.IsRefl := (TauCeti.isSymm_dotProductBilin (R := ZMod 3) (ι := Fin 3)).isRefl
  have hnd : B.Nondegenerate :=
    (TauCeti.dotProductBilin_isPerfPair (ZMod 3) (Fin 3)).nondegenerate
  have hspan : Submodule.span (ZMod 3) S = ⊤ := Submodule.span_univ
  have hdim : Module.finrank (ZMod 3) (euclideanGenericEvalCode S) = 3 := by
    rw [euclideanGenericEvalCode_def, finrank_genericEvalCode hsym hnd S, hspan, finrank_top,
      finrank_fin_three_zmod_three]
  have hker : LinearMap.ker (genericEvalMap B S) = ⊥ := by
    rw [ker_genericEvalMap hsym S, hspan, LinearMap.BilinForm.orthogonal_top_eq_bot hnd]
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B S)) = 1 := by
    rw [hker]
    exact Fintype.card_unique
  have hwt_u : ∀ u : Fin 3 → ZMod 3,
      hammingNorm (genericEvalMap B S u) = if u = 0 then 0 else 18 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      simp
    · simp only [hu, ite_false]
      exact hammingNorm_euclidean_univ_eq hu
  have hwdist : ∀ w : ℕ,
      Set.weightDistribution (euclideanGenericEvalCode S : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 18 then 26 else 0 := by
    intro w
    rw [euclideanGenericEvalCode_def, weightDistribution_genericEvalCode_eq_div B S w,
      hker_card, Nat.div_one, Fintype.card_subtype]
    simp_rw [hwt_u]
    by_cases hw0 : w = 0
    · subst hw0
      have hfilt : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
          (if u = 0 then 0 else 18) = 0) = {0} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hu : u = 0 <;> simp [hu]
      rw [hfilt, Finset.card_singleton]
      simp
    · by_cases hw18 : w = 18
      · subst hw18
        have hfilt : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
            (if u = 0 then 0 else 18) = 18) = Finset.univ.erase 0 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hu : u = 0 <;> simp [hu]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          card_fin_three_zmod_three]
        simp
      · have hfilt : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
            (if u = 0 then 0 else 18) = w) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hu : u = 0 <;> simp [hu] <;> omega
        rw [hfilt, Finset.card_empty]
        simp [hw0, hw18]
  have hmindist :
      Set.hammingMinDist (euclideanGenericEvalCode S : Set (nonzeroSubset S → ZMod 3)) = 18 := by
    have hne : euclideanGenericEvalCode S ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank (ZMod 3) (euclideanGenericEvalCode S) = 0 := by
        rw [hbot, finrank_bot]
      omega
    obtain ⟨u, hu_ker, hu_min⟩ :=
      exists_hammingNorm_eq_hammingMinDist_genericEvalCode B S hne
    have hu0 : u ≠ 0 := by
      intro h0
      subst h0
      exact hu_ker (Submodule.zero_mem _)
    rw [euclideanGenericEvalCode_def, ← hu_min]
    exact hammingNorm_euclidean_univ_eq hu0
  exact ⟨hlen, hdim, hwdist, hmindist⟩

private abbrev ternaryFirstCoordNeZero : Set (Fin 3 → ZMod 3) :=
  {x | x 0 ≠ 0}

private lemma card_nonzero_zmod_three :
    Fintype.card {a : ZMod 3 // a ≠ 0} = 2 := by
  have hzero : Fintype.card {a : ZMod 3 // a = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨a, ha⟩ ↦ Subtype.ext ha⟩
  have hsub := Fintype.card_subtype_compl (fun a : ZMod 3 ↦ a = 0)
  rw [hzero, ZMod.card] at hsub
  exact hsub

private lemma card_nonzeroSubset_ternaryFirstCoordNeZero :
    Fintype.card (nonzeroSubset ternaryFirstCoordNeZero) = 18 := by
  have h0 : (0 : Fin 3 → ZMod 3) ∉ ternaryFirstCoordNeZero := by simp
  rw [fintype_card_nonzeroSubset_of_zero_notMem h0]
  classical
  have heq : ternaryFirstCoordNeZero.toFinset =
      Finset.univ.image (fun p : {a : ZMod 3 // a ≠ 0} × (ZMod 3 × ZMod 3) ↦
        (![p.1.val, p.2.1, p.2.2] : Fin 3 → ZMod 3)) := by
    ext x
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists, Subtype.exists]
    constructor
    · intro hx0
      refine ⟨x 0, hx0, x 1, x 2, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨a, ha, b, c, rfl⟩
      simpa using ha
  have hinj : Function.Injective (fun p : {a : ZMod 3 // a ≠ 0} × (ZMod 3 × ZMod 3) ↦
      (![p.1.val, p.2.1, p.2.2] : Fin 3 → ZMod 3)) := by
    rintro ⟨⟨a₁, _⟩, b₁, c₁⟩ ⟨⟨a₂, _⟩, b₂, c₂⟩ h
    have ha : a₁ = a₂ := by simpa using congrFun h 0
    have hb : b₁ = b₂ := by simpa using congrFun h 1
    have hc : c₁ = c₂ := by simpa using congrFun h 2
    subst ha hb hc
    rfl
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, card_nonzero_zmod_three, ZMod.card]

private lemma hammingNorm_ternaryFirstCoordNeZero (u : Fin 3 → ZMod 3) :
    hammingNorm (genericEvalMap (dotProductBilin (ZMod 3) (ZMod 3)) ternaryFirstCoordNeZero u) =
      if u = 0 then 0 else if u 1 = 0 ∧ u 2 = 0 then 18 else 12 := by
  let e : {a : ZMod 3 // a ≠ 0} × (ZMod 3 × ZMod 3) ≃ nonzeroSubset ternaryFirstCoordNeZero :=
    { toFun := fun p ↦ ⟨![p.1.val, p.2.1, p.2.2],
        ⟨by simpa using p.1.property, fun h ↦ p.1.property (by simpa using congrFun h 0)⟩⟩
      invFun := fun x ↦ ⟨⟨x.val 0, x.property.1⟩, (x.val 1, x.val 2)⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> rfl) }
  have hwt_eq :
      hammingNorm (genericEvalMap (dotProductBilin (ZMod 3) (ZMod 3))
        ternaryFirstCoordNeZero u) =
      (Finset.univ.filter fun p : {a : ZMod 3 // a ≠ 0} × (ZMod 3 × ZMod 3) ↦
        u 0 * p.1.val + (u 1 * p.2.1 + u 2 * p.2.2) ≠ 0).card := by
    change (Finset.univ.filter fun x : nonzeroSubset ternaryFirstCoordNeZero ↦
      genericEvalMap (dotProductBilin (ZMod 3) (ZMod 3)) ternaryFirstCoordNeZero u x ≠ 0).card = _
    refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_
    · intro x hx
      have hne : u ⬝ᵥ x.val ≠ 0 := by simpa using (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [dotProduct, Fin.sum_univ_three, add_assoc] at hne
      exact hne
    · intro x₁ _ x₂ _ h
      exact e.symm.injective h
    · intro p hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
      have hne : u 0 * p.1.val + (u 1 * p.2.1 + u 2 * p.2.2) ≠ 0 := (Finset.mem_filter.mp hp).2
      rw [genericEvalMap_apply, dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_three,
        add_assoc]
      simpa [e] using hne
  rw [hwt_eq]
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · simp only [hu0, ite_false]
    by_cases hu12 : u 1 = 0 ∧ u 2 = 0
    · obtain ⟨hu1, hu2⟩ := hu12
      have hu0_coord : u 0 ≠ 0 := by
        intro h0
        apply hu0
        ext i
        fin_cases i <;> simp [h0, hu1, hu2]
      have hfilt : (Finset.univ.filter fun p : {a : ZMod 3 // a ≠ 0} × (ZMod 3 × ZMod 3) ↦
          u 0 * p.1.val + (u 1 * p.2.1 + u 2 * p.2.2) ≠ 0) = Finset.univ := by
        ext p
        simp [hu1, hu2, hu0_coord, p.1.property]
      rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        card_nonzero_zmod_three, ZMod.card]
      simp [hu1, hu2]
    · simp only [hu12, ite_false]
      have hinner : ∀ a : {a : ZMod 3 // a ≠ 0},
          (Finset.univ.filter fun bc : ZMod 3 × ZMod 3 ↦
            u 0 * a.val + (u 1 * bc.1 + u 2 * bc.2) ≠ 0).card = 6 := by
        intro a
        have hzero : (Finset.univ.filter fun bc : ZMod 3 × ZMod 3 ↦
            u 0 * a.val + (u 1 * bc.1 + u 2 * bc.2) = 0).card = 3 := by
          by_cases hu1 : u 1 = 0
          · have hu2 : u 2 ≠ 0 := fun h2 ↦ hu12 ⟨hu1, h2⟩
            have heq : (Finset.univ.filter fun bc : ZMod 3 × ZMod 3 ↦
                u 0 * a.val + (u 1 * bc.1 + u 2 * bc.2) = 0) =
                Finset.univ.image (fun b : ZMod 3 ↦ (b, -(u 0 * a.val) * (u 2)⁻¹)) := by
              ext ⟨b, c⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu1, zero_mul, zero_add,
                Finset.mem_image, Prod.mk.injEq]
              constructor
              · intro h
                refine ⟨b, rfl, ?_⟩
                have hc : u 2 * c = -(u 0 * a.val) := eq_neg_of_add_eq_zero_right h
                calc -(u 0 * a.val) * (u 2)⁻¹
                    = (u 2)⁻¹ * -(u 0 * a.val) := mul_comm _ _
                  _ = (u 2)⁻¹ * (u 2 * c) := by rw [hc]
                  _ = c := inv_mul_cancel_left₀ hu2 c
              · rintro ⟨_, rfl, rfl⟩
                calc u 0 * a.val + u 2 * (-(u 0 * a.val) * (u 2)⁻¹)
                    = u 0 * a.val - u 0 * a.val * (u 2 * (u 2)⁻¹) := by ring
                  _ = 0 := by rw [mul_inv_cancel₀ hu2]; ring
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
              Finset.card_univ, ZMod.card]
          · have heq : (Finset.univ.filter fun bc : ZMod 3 × ZMod 3 ↦
                u 0 * a.val + (u 1 * bc.1 + u 2 * bc.2) = 0) =
                Finset.univ.image (fun c : ZMod 3 ↦ (-(u 0 * a.val + u 2 * c) * (u 1)⁻¹, c)) := by
              ext ⟨b, c⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Prod.mk.injEq]
              constructor
              · intro h
                refine ⟨c, ?_, rfl⟩
                have hb : u 1 * b = -(u 0 * a.val + u 2 * c) := by
                  linear_combination h
                calc -(u 0 * a.val + u 2 * c) * (u 1)⁻¹
                    = (u 1)⁻¹ * -(u 0 * a.val + u 2 * c) := mul_comm _ _
                  _ = (u 1)⁻¹ * (u 1 * b) := by rw [hb]
                  _ = b := inv_mul_cancel_left₀ hu1 b
              · rintro ⟨c', rfl, rfl⟩
                calc u 0 * a.val + (u 1 * (-(u 0 * a.val + u 2 * c') * (u 1)⁻¹) + u 2 * c')
                    = u 0 * a.val - (u 0 * a.val + u 2 * c') * (u 1 * (u 1)⁻¹) + u 2 * c' := by ring
                  _ = 0 := by rw [mul_inv_cancel₀ hu1]; ring
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
              Finset.card_univ, ZMod.card]
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod 3 × ZMod 3)))
          (fun bc ↦ u 0 * a.val + (u 1 * bc.1 + u 2 * bc.2) = 0)
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card, hzero] at hpart
        simp only [ne_eq] at *
        omega
      have hprod_filt :
          (Finset.univ.filter fun p : {a : ZMod 3 // a ≠ 0} × (ZMod 3 × ZMod 3) ↦
            u 0 * p.1.val + (u 1 * p.2.1 + u 2 * p.2.2) ≠ 0) =
          (Finset.univ : Finset {a : ZMod 3 // a ≠ 0}).biUnion
            (fun a ↦ (Finset.univ.filter fun bc : ZMod 3 × ZMod 3 ↦
              u 0 * a.val + (u 1 * bc.1 + u 2 * bc.2) ≠ 0).map
              ⟨fun bc ↦ (a, bc), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
        ext ⟨a, bc⟩
        rw [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, h⟩
          exact ⟨a, Finset.mem_univ _,
            Finset.mem_map.mpr ⟨bc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
        · rintro ⟨a', _, hmap⟩
          obtain ⟨bc', hbc', heq⟩ := Finset.mem_map.mp hmap
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbc').2⟩
      rw [hprod_filt, Finset.card_biUnion]
      · simp_rw [Finset.card_map, hinner]
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_nonzero_zmod_three]
        norm_num
      · intro a₁ _ a₂ _ ha
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨a, bc⟩ h1 h2
        obtain ⟨_, _, h1⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, h2⟩ := Finset.mem_map.mp h2
        exact ha ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

/-- **Concrete witness 2 (`[18, 3, 12]_3` ternary two-weight code)**: on `Fin 3 → ZMod 3` with
`S = {x | x 0 ≠ 0}`, `euclideanGenericEvalCode S` has length `18`, dimension `3` (by subspace
saturation since `3 ^ (3 - 1) = 9 < 18`), minimum distance `12`, and two-weight distribution
`A_0 = 1`, `A_{12} = 24`, `A_{18} = 2`, and `A_w = 0` otherwise. -/
theorem ternaryTwoWeightEvalCode_parameters :
    let S : Set (Fin 3 → ZMod 3) := {x | x 0 ≠ 0}
    let C := euclideanGenericEvalCode S
    Fintype.card (nonzeroSubset S) = 18 ∧
      Module.finrank (ZMod 3) C = 3 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 12 then 24 else if w = 18 then 2 else 0) ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 12 := by
  dsimp only
  have hlen : Fintype.card (nonzeroSubset ternaryFirstCoordNeZero) = 18 :=
    card_nonzeroSubset_ternaryFirstCoordNeZero
  let B : LinearMap.BilinForm (ZMod 3) (Fin 3 → ZMod 3) := dotProductBilin (ZMod 3) (ZMod 3)
  let _ : Fintype (LinearMap.ker (genericEvalMap B ternaryFirstCoordNeZero)) :=
    Fintype.ofFinite _
  have hsym : B.IsRefl := (TauCeti.isSymm_dotProductBilin (R := ZMod 3) (ι := Fin 3)).isRefl
  have hnd : B.Nondegenerate :=
    (TauCeti.dotProductBilin_isPerfPair (ZMod 3) (Fin 3)).nondegenerate
  have hsat : Fintype.card (ZMod 3) ^
      (Module.finrank (ZMod 3) (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) - 1) <
      Fintype.card (nonzeroSubset ternaryFirstCoordNeZero) := by
    rw [finrank_top, finrank_fin_three_zmod_three, ZMod.card, hlen]
    norm_num
  have hW : 1 ≤ Module.finrank (ZMod 3) (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) := by
    rw [finrank_top, finrank_fin_three_zmod_three]
    norm_num
  have hdim : Module.finrank (ZMod 3) (euclideanGenericEvalCode ternaryFirstCoordNeZero) = 3 := by
    rw [euclideanGenericEvalCode_def,
      finrank_genericEvalCode_eq_of_subset (Set.subset_univ _) hW hsym hnd hsat,
      finrank_top, finrank_fin_three_zmod_three]
  have hker : LinearMap.ker (genericEvalMap B ternaryFirstCoordNeZero) = ⊥ := by
    rw [ker_genericEvalMap_eq_orthogonal_of_subset (Set.subset_univ _) hW hsym hsat,
      LinearMap.BilinForm.orthogonal_top_eq_bot hnd]
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B ternaryFirstCoordNeZero)) = 1 := by
    rw [Fintype.card_eq_nat_card, hker, Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  have hwt_u (u : Fin 3 → ZMod 3) :
      hammingNorm (genericEvalMap B ternaryFirstCoordNeZero u) =
        if u = 0 then 0 else if u 1 = 0 ∧ u 2 = 0 then 18 else 12 :=
    hammingNorm_ternaryFirstCoordNeZero u
  have hwdist : ∀ w : ℕ,
      Set.weightDistribution (euclideanGenericEvalCode ternaryFirstCoordNeZero :
        Set (nonzeroSubset ternaryFirstCoordNeZero → ZMod 3)) w =
        if w = 0 then 1 else if w = 12 then 24 else if w = 18 then 2 else 0 := by
    intro w
    rw [euclideanGenericEvalCode_def,
      weightDistribution_genericEvalCode_eq_div B ternaryFirstCoordNeZero w,
      hker_card, Nat.div_one, Fintype.card_subtype]
    simp_rw [hwt_u]
    by_cases hw0 : w = 0
    · subst hw0
      have hfilt : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
          (if u = 0 then 0 else if u 1 = 0 ∧ u 2 = 0 then 18 else 12) = 0) = {0} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hu : u = 0
        · simp [hu]
        · by_cases h12 : u 1 = 0 ∧ u 2 = 0 <;> simp [hu, h12]
      rw [hfilt, Finset.card_singleton]
      simp
    · by_cases hw12 : w = 12
      · subst hw12
        have hsub : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
            u = 0 ∨ (u 1 = 0 ∧ u 2 = 0)) =
            Finset.univ.image (fun a : ZMod 3 ↦ (![a, 0, 0] : Fin 3 → ZMod 3)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨0, by ext i; fin_cases i <;> rfl⟩
            · exact ⟨u 0, by ext i; fin_cases i <;> simp [h1, h2]⟩
          · rintro ⟨a, rfl⟩
            by_cases ha : a = 0
            · left; subst ha; ext i; fin_cases i <;> rfl
            · right; simp
        have hinj : Function.Injective (fun a : ZMod 3 ↦ (![a, 0, 0] : Fin 3 → ZMod 3)) :=
          fun a₁ a₂ h ↦ by simpa using congrFun h 0
        have hsub_card : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
            u = 0 ∨ (u 1 = 0 ∧ u 2 = 0)).card = 3 := by
          rw [hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 3 → ZMod 3)))
          (fun u ↦ u = 0 ∨ (u 1 = 0 ∧ u 2 = 0))
        rw [Finset.card_univ, card_fin_three_zmod_three, hsub_card] at hpart
        have hfilt : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
            (if u = 0 then 0 else if u 1 = 0 ∧ u 2 = 0 then 18 else 12) = 12) =
            Finset.univ.filter (fun u : Fin 3 → ZMod 3 ↦ ¬ (u = 0 ∨ (u 1 = 0 ∧ u 2 = 0))) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          by_cases hu : u = 0
          · simp [hu]
          · by_cases h12 : u 1 = 0 ∧ u 2 = 0 <;> simp [hu, h12]
        rw [hfilt]
        simp only [hw0, ite_false, ite_true]
        omega
      · by_cases hw18 : w = 18
        · subst hw18
          have hsub : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
              (if u = 0 then 0 else if u 1 = 0 ∧ u 2 = 0 then 18 else 12) = 18) =
              (Finset.univ.erase (0 : ZMod 3)).image
                (fun a : ZMod 3 ↦ (![a, 0, 0] : Fin 3 → ZMod 3)) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_erase]
            constructor
            · intro h
              have hu0 : u ≠ 0 := by intro h0; subst h0; simp at h
              have h12 : u 1 = 0 ∧ u 2 = 0 := by
                by_contra h12; simp [hu0, h12] at h
              have hu0c : u 0 ≠ 0 := fun h0 ↦ hu0
                (by ext i; fin_cases i <;> simp [h0, h12.1, h12.2])
              exact ⟨u 0, ⟨hu0c, trivial⟩, by ext i; fin_cases i <;> simp [h12.1, h12.2]⟩
            · rintro ⟨a, ⟨ha0, _⟩, rfl⟩
              have hu0 : (![a, 0, 0] : Fin 3 → ZMod 3) ≠ 0 :=
                fun h ↦ ha0 (by simpa using congrFun h 0)
              simp [hu0]
          have hinj : Function.Injective (fun a : ZMod 3 ↦ (![a, 0, 0] : Fin 3 → ZMod 3)) :=
            fun a₁ a₂ h ↦ by simpa using congrFun h 0
          rw [hsub, Finset.card_image_of_injective _ hinj,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          simp [hw0, hw12]
        · have hfilt : (Finset.univ.filter fun u : Fin 3 → ZMod 3 ↦
              (if u = 0 then 0 else if u 1 = 0 ∧ u 2 = 0 then 18 else 12) = w) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            by_cases hu : u = 0
            · simp [hu]
              omega
            · by_cases h12 : u 1 = 0 ∧ u 2 = 0 <;> simp [hu, h12] <;> omega
          rw [hfilt, Finset.card_empty]
          simp [hw0, hw12, hw18]
  have hmindist : Set.hammingMinDist
      (euclideanGenericEvalCode ternaryFirstCoordNeZero :
        Set (nonzeroSubset ternaryFirstCoordNeZero → ZMod 3)) = 12 := by
    have hne : euclideanGenericEvalCode ternaryFirstCoordNeZero ≠ ⊥ := by
      intro hbot
      have h0 :
          Module.finrank (ZMod 3) (euclideanGenericEvalCode ternaryFirstCoordNeZero) = 0 := by
        rw [hbot, finrank_bot]
      omega
    rw [euclideanGenericEvalCode_def] at hne ⊢
    change Set.hammingMinDist
      (genericEvalCode B ternaryFirstCoordNeZero :
        Set (nonzeroSubset ternaryFirstCoordNeZero → ZMod 3)) = 12
    apply le_antisymm
    · have hu1 : (![0, 1, 0] : Fin 3 → ZMod 3) ∉
          LinearMap.ker (genericEvalMap B ternaryFirstCoordNeZero) := by
        rw [hker, Submodule.mem_bot]
        intro h
        exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (by simpa using congrFun h 1)
      have hle := (le_hammingMinDist_genericEvalCode_iff B ternaryFirstCoordNeZero hne).mp le_rfl
        (![0, 1, 0] : Fin 3 → ZMod 3) hu1
      have hwt1 : hammingNorm
          (genericEvalMap B ternaryFirstCoordNeZero (![0, 1, 0] : Fin 3 → ZMod 3)) = 12 := by
        rw [hwt_u]
        have h0 : (![0, 1, 0] : Fin 3 → ZMod 3) ≠ 0 :=
          fun h ↦ (one_ne_zero : (1 : ZMod 3) ≠ 0) (by simpa using congrFun h 1)
        simp [h0]
      omega
    · rw [le_hammingMinDist_genericEvalCode_iff B ternaryFirstCoordNeZero hne]
      intro u hu
      have hu0 : u ≠ 0 := fun h0 ↦ hu (by subst h0; exact Submodule.zero_mem _)
      rw [hwt_u u]
      by_cases h12 : u 1 = 0 ∧ u 2 = 0 <;> simp [hu0, h12]
  exact ⟨hlen, hdim, hwdist, hmindist⟩

end ConcreteWitnesses

end InformationTheory
