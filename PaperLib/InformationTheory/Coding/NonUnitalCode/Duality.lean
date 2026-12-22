module

public import PaperLib.InformationTheory.Coding.NonUnitalCode.FineRing
public import PaperLib.InformationTheory.Coding.Hull

/-!
# Left Linear Codes over Fine's Ring E, Residue-Torsion Decomposition, and Duality

This module develops the general theory of left linear codes over Fine's non-unital,
non-commutative ring $E$ of order $4$ (`InformationTheory.Coding.FineRingE`; Fine 1993; Shi, Wu,
and Solé 2022; Alahmadi, Melaibari, and Solé 2023; Kushwaha, Debnath, and Prakash 2025) over
arbitrary universe-polymorphic coordinate types `ι κ ρ σ : Type*`.

A left `FineRingE`-linear code `C : FineRingECode ι` is an additive subgroup of `ι → FineRingE`
closed under coordinatewise left multiplication by elements of `FineRingE`, hence automatically a
`(ZMod 2)`-submodule. Its binary residue code `C.residueCode` and torsion code `C.torsionCode`
satisfy `C.residueCode ≤ C.torsionCode`, yielding the $\zeta$-adic decomposition
`x ∈ C ↔ piVec x ∈ C.residueCode ∧ zetaPartVec x ∈ C.torsionCode` and cardinality formula
`Nat.card C = Nat.card C.residueCode * Nat.card C.torsionCode`.

For free codes (`C.IsFree`, i.e. `C.residueCode = C.torsionCode`), `Nat.card C = 4 ^ C.codeRank`,
generator matrices lift along `FineRingE.kappaMatrix`, minimal generating sets have cardinality
`C.codeRank`, and minimum Hamming distance agrees with `C.residueCode`. Because `FineRingE` is
non-commutative, left, right, and two-sided Euclidean duals behave asymmetrically: `C.leftDual`
is always free with residue and torsion codes `C.residueCode.euclideanDual`; `C.rightDual` has
residue code `C.torsionCode.euclideanDual` and torsion code `⊤` (so it is free iff `C = ⊥`);
and `C.dual = C.leftDual ⊓ C.rightDual` has residue code `C.torsionCode.euclideanDual` and
torsion code `C.residueCode.euclideanDual`, giving `C.dual.dual = C` and rank duality
`C.codeRank + C.dual.codeRank = Fintype.card ι` for free codes. Coordinate reindexing and
permutation equivalence preserve freeness, rank, minimum distance, and duality, reducing
permutation equivalence of free codes to permutation equivalence of their binary residue codes.

## Main declarations

* `InformationTheory.Coding.FineRingECode`: left `FineRingE`-linear codes with `SetLike`,
  `AddSubgroupClass`, and `CompleteLattice` instances, plus `toZMod2Submodule`.
* `InformationTheory.Coding.FineRingECode.leftSpan`, `addSpan`, `span`, `mem_span_iff_mem_sup`,
  `generatedBy`, `IsGeneratorMatrix`: spans and generator matrices over `FineRingE`.
* `InformationTheory.Coding.FineRingECode.residueCode`, `torsionCode`,
  `residueCode_le_torsionCode`,
  `mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode`,
  `natCard_eq_mul_natCard_residueCode_torsionCode`: residue/torsion decomposition.
* `InformationTheory.Coding.FineRingECode.IsFree`, `codeRank`,
  `IsFree.isGeneratorMatrix_kappaMatrix`, `IsFree.hammingMinDist_eq_residueCode`: freeness, rank,
  generator lifts, and minimum Hamming distance.
* `InformationTheory.Coding.FineRingECode.leftDual`, `rightDual`, `dual`, `IsParityCheckMatrix`,
  `isFree_leftDual`, `isFree_rightDual_iff`, `isFree_dual_iff`: left/right/two-sided duals.
* `InformationTheory.Coding.FineRingECode.reindex`, `IsPermutationEquivalent`,
  `IsFree.isPermutationEquivalent_iff_residueCode`: reindexing and permutation equivalence.

## References

* Anup Kushwaha, Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring*,
  arXiv:2512.12335 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

/-! ### 1. Left `FineRingE`-Linear Codes and Complete Lattice Structure -/

/-- A left `FineRingE`-linear code over index type `ι` is a subset of `ι → FineRingE`
containing `0`, closed under addition, and closed under coordinatewise left multiplication by
elements of `FineRingE`. -/
@[ext]
structure FineRingECode (ι : Type*) where
  /-- The underlying set of codewords. -/
  carrier : Set (ι → FineRingE)
  /-- Closure under the zero codeword. -/
  zero_mem' : (0 : ι → FineRingE) ∈ carrier
  /-- Closure under codeword addition. -/
  add_mem' : ∀ {x y : ι → FineRingE}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under coordinatewise left multiplication by `FineRingE`. -/
  left_mul_mem' : ∀ (a : FineRingE) {x : ι → FineRingE},
    x ∈ carrier → (fun i ↦ a * x i) ∈ carrier

namespace FineRingECode

section Lattice

variable {ι : Type*}

/-- `SetLike` instance viewing a `FineRingECode ι` as a set of vectors `ι → FineRingE`. -/
instance instSetLike : SetLike (FineRingECode ι) (ι → FineRingE) where
  coe C := C.carrier
  coe_injective C D h := by cases C; cases D; congr

/-- Partial order by codeword inclusion on `FineRingECode ι`. -/
instance instPartialOrder : PartialOrder (FineRingECode ι) :=
  .ofSetLike (FineRingECode ι)

/-- Every `FineRingECode ι` is an additive subgroup of `ι → FineRingE`, since `-x = x` in
characteristic `2`. -/
instance instAddSubgroupClass : AddSubgroupClass (FineRingECode ι) (ι → FineRingE) where
  zero_mem C := C.zero_mem'
  add_mem {C} := C.add_mem'
  neg_mem {C x} hx := by
    have hneg : -x = x := funext fun i ↦ FineRingE.neg_eq_self (x i)
    rwa [hneg]

/-- Membership in `C.carrier` agrees with membership in `C`. -/
@[simp] theorem mem_carrier {C : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ C.carrier ↔ x ∈ C := Iff.rfl

/-- Membership in an explicitly constructed `FineRingECode`. -/
@[simp] theorem mem_mk {S : Set (ι → FineRingE)} {h0 ha hm} {x : ι → FineRingE} :
    x ∈ (⟨S, h0, ha, hm⟩ : FineRingECode ι) ↔ x ∈ S := Iff.rfl

/-- Underlying set equality for `C.carrier`. -/
theorem carrier_eq_coe (C : FineRingECode ι) : C.carrier = (C : Set (ι → FineRingE)) := rfl

/-- Closure of a `FineRingECode` under coordinatewise left multiplication by `FineRingE`. -/
theorem left_mul_mem (C : FineRingECode ι) (a : FineRingE) {x : ι → FineRingE} (hx : x ∈ C) :
    (fun i ↦ a * x i) ∈ C :=
  C.left_mul_mem' a hx

/-- Closure of a `FineRingECode` under scalar multiplication by `ZMod 2`. -/
theorem smul_mem (C : FineRingECode ι) (c : ZMod 2) {x : ι → FineRingE} (hx : x ∈ C) :
    c • x ∈ C := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · simp [zero_mem C]
  · simp [hx]

/-- View a `FineRingECode ι` as a `(ZMod 2)`-submodule of `ι → FineRingE`. -/
def toZMod2Submodule (C : FineRingECode ι) : Submodule (ZMod 2) (ι → FineRingE) where
  carrier := C
  zero_mem' := zero_mem C
  add_mem' := add_mem
  smul_mem' c _ hx := C.smul_mem c hx

/-- Membership in `C.toZMod2Submodule` coincides with membership in `C`. -/
@[simp] theorem mem_toZMod2Submodule {C : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ C.toZMod2Submodule ↔ x ∈ C := Iff.rfl

/-- The underlying set of `C.toZMod2Submodule` equals `(C : Set (ι → FineRingE))`. -/
theorem coe_toZMod2Submodule (C : FineRingECode ι) :
    (C.toZMod2Submodule : Set (ι → FineRingE)) = C := by rfl

/-- Arbitrary intersection of left `FineRingE`-linear codes. -/
instance instInfSet : InfSet (FineRingECode ι) where
  sInf S :=
    { carrier := ⋂ C ∈ S, (C : Set (ι → FineRingE))
      zero_mem' := Set.mem_biInter fun C _ ↦ zero_mem C
      add_mem' := fun hx hy ↦ Set.mem_biInter fun C hC ↦
        add_mem (Set.mem_iInter₂.mp hx C hC) (Set.mem_iInter₂.mp hy C hC)
      left_mul_mem' := fun a {_} hx ↦ Set.mem_biInter fun C hC ↦
        C.left_mul_mem a (Set.mem_iInter₂.mp hx C hC) }

/-- Complete lattice structure on `FineRingECode ι`, ordered by codeword inclusion. -/
instance instCompleteLattice : CompleteLattice (FineRingECode ι) :=
  completeLatticeOfInf (FineRingECode ι) fun _ ↦
    IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- Order inclusion on `FineRingECode ι` coincides with subset inclusion of carriers. -/
theorem le_def {C D : FineRingECode ι} : C ≤ D ↔ (C : Set (ι → FineRingE)) ⊆ D := Iff.rfl

/-- Membership in an arbitrary infimum `sInf S` of left `FineRingE`-linear codes. -/
@[simp] theorem mem_sInf {S : Set (FineRingECode ι)} {x : ι → FineRingE} :
    x ∈ sInf S ↔ ∀ C ∈ S, x ∈ C := Set.mem_iInter₂

/-- Membership in the intersection `C ⊓ D` of two left `FineRingE`-linear codes. -/
@[simp] theorem mem_inf {C D : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ C ⊓ D ↔ x ∈ C ∧ x ∈ D := by
  change x ∈ sInf {C, D} ↔ x ∈ C ∧ x ∈ D
  rw [mem_sInf]
  simp

private def zeroCode (ι : Type*) : FineRingECode ι where
  carrier := {0}
  zero_mem' := rfl
  add_mem' := by rintro _ _ rfl rfl; simp
  left_mul_mem' := by intro a _ rfl; funext i; simp

/-- Only the zero word belongs to `⊥ : FineRingECode ι`. -/
@[simp]
theorem mem_bot {x : ι → FineRingE} : x ∈ (⊥ : FineRingECode ι) ↔ x = 0 := by
  constructor
  · intro hx
    change x ∈ sInf (Set.univ : Set (FineRingECode ι)) at hx
    rw [mem_sInf] at hx
    exact hx (zeroCode ι) (Set.mem_univ _)
  · rintro rfl
    exact zero_mem _

/-- Every word belongs to `⊤ : FineRingECode ι`. -/
@[simp]
theorem mem_top (x : ι → FineRingE) : x ∈ (⊤ : FineRingECode ι) := by
  change x ∈ sInf (∅ : Set (FineRingECode ι))
  rw [mem_sInf]
  simp

/-- The carrier of `⊥ : FineRingECode ι` is `{0}`. -/
theorem coe_bot : ((⊥ : FineRingECode ι) : Set (ι → FineRingE)) = {0} := by
  ext x; simp

/-- The carrier of `⊤ : FineRingECode ι` is `Set.univ`. -/
theorem coe_top : ((⊤ : FineRingECode ι) : Set (ι → FineRingE)) = Set.univ := by
  ext x; simp

/-- The carrier of `C ⊓ D` is the intersection of the carriers of `C` and `D`. -/
theorem coe_inf (C D : FineRingECode ι) :
    ((C ⊓ D : FineRingECode ι) : Set (ι → FineRingE)) = (C : Set _) ∩ D := by
  ext x; simp

private def sumCode (C D : FineRingECode ι) : FineRingECode ι where
  carrier := {z | ∃ u ∈ C, ∃ v ∈ D, u + v = z}
  zero_mem' := ⟨0, zero_mem C, 0, zero_mem D, zero_add 0⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ + u₂, add_mem hu₁ hu₂, v₁ + v₂, add_mem hv₁ hv₂, by abel⟩
  left_mul_mem' := by
    rintro a _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨fun i ↦ a * u i, C.left_mul_mem a hu, fun i ↦ a * v i, D.left_mul_mem a hv, ?_⟩
    funext i
    exact (left_distrib a (u i) (v i)).symm

/-- Membership in the join `C ⊔ D` of two left `FineRingE`-linear codes. -/
theorem mem_sup {C D : FineRingECode ι} {y : ι → FineRingE} :
    y ∈ C ⊔ D ↔ ∃ u ∈ C, ∃ v ∈ D, u + v = y := by
  constructor
  · intro hy
    have hle : C ⊔ D ≤ sumCode C D := sup_le
      (by rw [le_def]; exact fun u hu ↦ ⟨u, hu, 0, zero_mem D, add_zero u⟩)
      (by rw [le_def]; exact fun v hv ↦ ⟨0, zero_mem C, v, hv, zero_add v⟩)
    exact (le_def.mp hle) hy
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact add_mem (le_def.mp le_sup_left hu) (le_def.mp le_sup_right hv)

/-- `toZMod2Submodule` preserves joins. -/
theorem toZMod2Submodule_sup (C D : FineRingECode ι) :
    (C ⊔ D).toZMod2Submodule = C.toZMod2Submodule ⊔ D.toZMod2Submodule := by
  ext y
  rw [mem_toZMod2Submodule, mem_sup, Submodule.mem_sup]
  rfl

/-- `toZMod2Submodule` preserves meets. -/
theorem toZMod2Submodule_inf (C D : FineRingECode ι) :
    (C ⊓ D).toZMod2Submodule = C.toZMod2Submodule ⊓ D.toZMod2Submodule := by
  ext y; simp

/-- `toZMod2Submodule` sends `⊥` to `⊥`. -/
theorem toZMod2Submodule_bot : (⊥ : FineRingECode ι).toZMod2Submodule = ⊥ := by
  ext y; simp

/-- `toZMod2Submodule` sends `⊤` to `⊤`. -/
theorem toZMod2Submodule_top : (⊤ : FineRingECode ι).toZMod2Submodule = ⊤ := by
  ext y; simp

/-- `toZMod2Submodule` is injective. -/
theorem toZMod2Submodule_injective :
    Function.Injective
      (toZMod2Submodule : FineRingECode ι → Submodule (ZMod 2) (ι → FineRingE)) := by
  intro C D h
  ext x
  exact SetLike.ext_iff.mp h x

end Lattice

/-! ### 2. Spans and Generator Matrices -/

section SpanAndGenerator

variable {ι ρ : Type*}

/-- The `(ZMod 2)`-linear span of all left `FineRingE`-multiples of elements of `X`. -/
def leftSpan (X : Set (ι → FineRingE)) : Submodule (ZMod 2) (ι → FineRingE) :=
  Submodule.span (ZMod 2) {y | ∃ a : FineRingE, ∃ x ∈ X, y = fun i ↦ a * x i}

/-- Definitional unfolding of `FineRingECode.leftSpan`. -/
theorem leftSpan_def (X : Set (ι → FineRingE)) :
    leftSpan X =
      Submodule.span (ZMod 2) {y | ∃ a : FineRingE, ∃ x ∈ X, y = fun i ↦ a * x i} := by
  rfl

/-- The `(ZMod 2)`-linear additive span of a set `X : Set (ι → FineRingE)`. -/
def addSpan (X : Set (ι → FineRingE)) : Submodule (ZMod 2) (ι → FineRingE) :=
  Submodule.span (ZMod 2) X

/-- Definitional unfolding of `FineRingECode.addSpan`. -/
theorem addSpan_def (X : Set (ι → FineRingE)) : addSpan X = Submodule.span (ZMod 2) X := by
  rfl

/-- The smallest left `FineRingE`-linear code containing `X`. -/
def span (X : Set (ι → FineRingE)) : FineRingECode ι :=
  sInf {C : FineRingECode ι | X ⊆ C}

/-- Definitional unfolding of `FineRingECode.span`. -/
theorem span_def (X : Set (ι → FineRingE)) : span X = sInf {C : FineRingECode ι | X ⊆ C} := by
  rfl

/-- Every element of `X` belongs to `span X`. -/
theorem subset_span {X : Set (ι → FineRingE)} : X ⊆ (span X : Set (ι → FineRingE)) := by
  intro x hx
  rw [SetLike.mem_coe, span_def, mem_sInf]
  exact fun _ hC ↦ hC hx

/-- Galois insertion characterization of `FineRingECode.span`. -/
@[simp]
theorem span_le {X : Set (ι → FineRingE)} {C : FineRingECode ι} : span X ≤ C ↔ X ⊆ C := by
  constructor
  · exact fun h ↦ subset_span.trans (le_def.mp h)
  · intro h
    rw [span_def]
    exact sInf_le (Set.mem_ofPred.mpr h)

/-- `leftSpan X` is contained in `(span X).toZMod2Submodule`. -/
theorem leftSpan_le_span (X : Set (ι → FineRingE)) :
    leftSpan X ≤ (span X).toZMod2Submodule := by
  rw [leftSpan_def, Submodule.span_le]
  rintro y ⟨a, x, hx, rfl⟩
  exact (span X).left_mul_mem a (subset_span hx)

/-- `addSpan X` is contained in `(span X).toZMod2Submodule`. -/
theorem addSpan_le_span (X : Set (ι → FineRingE)) :
    addSpan X ≤ (span X).toZMod2Submodule := by
  rw [addSpan_def, Submodule.span_le]
  exact subset_span

private def leftMulLinear (a : FineRingE) : (ι → FineRingE) →ₗ[ZMod 2] (ι → FineRingE) where
  toFun z i := a * z i
  map_add' z₁ z₂ := funext fun i ↦ left_distrib a (z₁ i) (z₂ i)
  map_smul' c z := funext fun i ↦ mul_smul_comm c a (z i)

private lemma leftMulLinear_mem_leftSpan (a : FineRingE) {X : Set (ι → FineRingE)}
    {z : ι → FineRingE} (hz : z ∈ leftSpan X ⊔ addSpan X) :
    leftMulLinear a z ∈ leftSpan X := by
  have hle : leftSpan X ⊔ addSpan X ≤ Submodule.comap (leftMulLinear a) (leftSpan X) := by
    refine sup_le ?_ ?_
    · rw [leftSpan_def, Submodule.span_le]
      rintro y ⟨b, x, hx, rfl⟩
      refine Submodule.subset_span ⟨a * b, x, hx, ?_⟩
      funext i
      exact (mul_assoc a b (x i)).symm
    · rw [addSpan_def, Submodule.span_le]
      intro x hx
      exact Submodule.subset_span ⟨a, x, hx, rfl⟩
  exact hle hz

/-- A vector belongs to `span X` if and only if it belongs to `leftSpan X ⊔ addSpan X`. -/
theorem mem_span_iff_mem_sup {X : Set (ι → FineRingE)} {y : ι → FineRingE} :
    y ∈ span X ↔ y ∈ leftSpan X ⊔ addSpan X := by
  constructor
  · intro hy
    let S : FineRingECode ι :=
      { carrier := ((leftSpan X ⊔ addSpan X : Submodule (ZMod 2) (ι → FineRingE)) :
          Set (ι → FineRingE))
        zero_mem' := Submodule.zero_mem _
        add_mem' := Submodule.add_mem _
        left_mul_mem' := fun a {_} hz ↦
          SetLike.mem_coe.mpr (Submodule.mem_sup_left (leftMulLinear_mem_leftSpan a hz)) }
    have hle : span X ≤ S := by
      rw [span_le]
      intro x hx
      exact SetLike.mem_coe.mpr (Submodule.mem_sup_right (Submodule.subset_span hx))
    exact (le_def.mp hle) hy
  · intro hy
    exact sup_le (leftSpan_le_span X) (addSpan_le_span X) hy

/-- The underlying `(ZMod 2)`-submodule of `span X` is `leftSpan X ⊔ addSpan X`. -/
theorem toZMod2Submodule_span (X : Set (ι → FineRingE)) :
    (span X).toZMod2Submodule = leftSpan X ⊔ addSpan X := by
  ext y
  exact mem_span_iff_mem_sup

/-- If every `x ∈ X` is fixed on the left by `FineRingE.kappa`, then `addSpan X ≤ leftSpan X`. -/
theorem addSpan_le_leftSpan_of_kappa_mul {X : Set (ι → FineRingE)}
    (hX : ∀ x ∈ X, (fun i ↦ FineRingE.kappa * x i) = x) :
    addSpan X ≤ leftSpan X := by
  rw [addSpan_def, Submodule.span_le]
  intro x hx
  exact Submodule.subset_span ⟨FineRingE.kappa, x, hx, (hX x hx).symm⟩

/-- Under left `kappa`-invariance on `X`, `(span X).toZMod2Submodule` equals `leftSpan X`. -/
theorem toZMod2Submodule_span_of_kappa_mul {X : Set (ι → FineRingE)}
    (hX : ∀ x ∈ X, (fun i ↦ FineRingE.kappa * x i) = x) :
    (span X).toZMod2Submodule = leftSpan X := by
  rw [toZMod2Submodule_span, sup_eq_left.mpr (addSpan_le_leftSpan_of_kappa_mul hX)]

/-- Under left `kappa`-invariance on `X`, `(span X : Set _)` equals the union of `leftSpan X`
and `addSpan X`. -/
theorem coe_span_eq_leftSpan_union_addSpan_of_kappa_mul {X : Set (ι → FineRingE)}
    (hX : ∀ x ∈ X, (fun i ↦ FineRingE.kappa * x i) = x) :
    (span X : Set (ι → FineRingE)) =
      (leftSpan X : Set (ι → FineRingE)) ∪ (addSpan X : Set (ι → FineRingE)) := by
  have hle : addSpan X ≤ leftSpan X := addSpan_le_leftSpan_of_kappa_mul hX
  rw [← coe_toZMod2Submodule, toZMod2Submodule_span_of_kappa_mul hX,
    Set.union_eq_self_of_subset_right hle]

/-- The left `FineRingE`-linear code generated by the rows of a matrix `G`. -/
def generatedBy (G : Matrix ρ ι FineRingE) : FineRingECode ι :=
  span (Set.range G.row)

/-- Definitional unfolding of `FineRingECode.generatedBy`. -/
theorem generatedBy_def (G : Matrix ρ ι FineRingE) :
    generatedBy G = span (Set.range G.row) := by rfl

/-- Every row of `G` belongs to `generatedBy G`. -/
theorem row_mem_generatedBy (G : Matrix ρ ι FineRingE) (r : ρ) :
    G.row r ∈ generatedBy G := by
  rw [generatedBy_def]
  exact subset_span (Set.mem_range_self r)

/-- `generatedBy G ≤ C` if and only if every row of `G` belongs to `C`. -/
@[simp] theorem generatedBy_le_iff {G : Matrix ρ ι FineRingE} {C : FineRingECode ι} :
    generatedBy G ≤ C ↔ ∀ r, G.row r ∈ C := by
  rw [generatedBy_def, span_le]
  exact Set.range_subset_iff

/-- Predicate stating that `G` is a generator matrix for the left `FineRingE`-linear code `C`. -/
def IsGeneratorMatrix (C : FineRingECode ι) (G : Matrix ρ ι FineRingE) : Prop :=
  generatedBy G = C

/-- `C.IsGeneratorMatrix G` unfolds to `generatedBy G = C`. -/
@[simp] theorem isGeneratorMatrix_def (C : FineRingECode ι) (G : Matrix ρ ι FineRingE) :
    C.IsGeneratorMatrix G ↔ generatedBy G = C := Iff.rfl

/-- `G` is always a generator matrix of `generatedBy G`. -/
theorem isGeneratorMatrix_generatedBy (G : Matrix ρ ι FineRingE) :
    (generatedBy G).IsGeneratorMatrix G := by rfl

end SpanAndGenerator

/-! ### 3. Residue and Torsion Codes, Decomposition, Freeness, and Rank -/

section ResidueAndTorsion

variable {ι ρ : Type*}

private def piVecLinearMap : (ι → FineRingE) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun := FineRingE.piVec
  map_add' := FineRingE.piVec_add
  map_smul' := FineRingE.piVec_smul

private def zetaVecLinearMap : (ι → ZMod 2) →ₗ[ZMod 2] (ι → FineRingE) where
  toFun := FineRingE.zetaVec
  map_add' := FineRingE.zetaVec_add
  map_smul' := FineRingE.zetaVec_smul

/-- The binary *residue code* `C.residueCode` of a left `FineRingE`-linear code `C`, consisting of
all coordinatewise residue vectors `FineRingE.piVec x` for `x ∈ C`. -/
def residueCode (C : FineRingECode ι) : TauCeti.LinearCode (ZMod 2) ι :=
  C.toZMod2Submodule.map piVecLinearMap

/-- The binary *torsion code* `C.torsionCode` of a left `FineRingE`-linear code `C`, consisting
of all binary vectors `v` with `FineRingE.zetaVec v ∈ C`. -/
def torsionCode (C : FineRingECode ι) : TauCeti.LinearCode (ZMod 2) ι :=
  C.toZMod2Submodule.comap zetaVecLinearMap

/-- Membership in `C.residueCode`. -/
@[simp]
theorem mem_residueCode {C : FineRingECode ι} {u : ι → ZMod 2} :
    u ∈ C.residueCode ↔ ∃ x ∈ C, FineRingE.piVec x = u := by
  exact Submodule.mem_map

/-- Membership in `C.torsionCode`. -/
@[simp]
theorem mem_torsionCode {C : FineRingECode ι} {v : ι → ZMod 2} :
    v ∈ C.torsionCode ↔ FineRingE.zetaVec v ∈ C := by
  exact Iff.rfl

/-- Carrier set of `C.residueCode`. -/
theorem coe_residueCode (C : FineRingECode ι) :
    (C.residueCode : Set (ι → ZMod 2)) = FineRingE.piVec '' C := by
  ext u; simp

/-- Carrier set of `C.torsionCode`. -/
theorem coe_torsionCode (C : FineRingECode ι) :
    (C.torsionCode : Set (ι → ZMod 2)) = FineRingE.zetaVec ⁻¹' C := by
  ext v; simp

/-- Lifting any codeword of `C.residueCode` along `FineRingE.kappaVec` yields a codeword of
`C`. -/
theorem kappaVec_mem_of_mem_residueCode {C : FineRingECode ι} {u : ι → ZMod 2}
    (hu : u ∈ C.residueCode) :
    FineRingE.kappaVec u ∈ C := by
  obtain ⟨x, hx, rfl⟩ := mem_residueCode.mp hu
  rw [← FineRingE.kappa_mul_vec]
  exact C.left_mul_mem FineRingE.kappa hx

/-- `FineRingE.kappaVec u ∈ C` if and only if `u ∈ C.residueCode`. -/
@[simp]
theorem kappaVec_mem_iff_mem_residueCode {C : FineRingECode ι} {u : ι → ZMod 2} :
    FineRingE.kappaVec u ∈ C ↔ u ∈ C.residueCode :=
  ⟨fun h ↦ mem_residueCode.mpr ⟨_, h, FineRingE.piVec_kappaVec u⟩,
    kappaVec_mem_of_mem_residueCode⟩

/-- Embedding any codeword of `C.torsionCode` along `FineRingE.zetaVec` yields a codeword of
`C`. -/
theorem zetaVec_mem_of_mem_torsionCode {C : FineRingECode ι} {v : ι → ZMod 2}
    (hv : v ∈ C.torsionCode) :
    FineRingE.zetaVec v ∈ C :=
  mem_torsionCode.mp hv

/-- The residue code is always contained in the torsion code (`C.residueCode ≤ C.torsionCode`). -/
theorem residueCode_le_torsionCode (C : FineRingECode ι) : C.residueCode ≤ C.torsionCode := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_residueCode.mp hu
  rw [mem_torsionCode, ← FineRingE.zeta_mul_vec]
  exact C.left_mul_mem FineRingE.zeta hx

/-- $\zeta$-adic characterization of codeword membership in `C`. -/
theorem mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode
    {C : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ C ↔ FineRingE.piVec x ∈ C.residueCode ∧ FineRingE.zetaPartVec x ∈ C.torsionCode := by
  constructor
  · intro hx
    refine ⟨mem_residueCode.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [mem_torsionCode]
    have hk : FineRingE.kappaVec (FineRingE.piVec x) ∈ C := by
      rw [← FineRingE.kappa_mul_vec]
      exact C.left_mul_mem FineRingE.kappa hx
    have hsum : FineRingE.zetaVec (FineRingE.zetaPartVec x) =
        x + FineRingE.kappaVec (FineRingE.piVec x) := by
      funext i
      have hi : FineRingE.kappaVec (FineRingE.piVec x) i +
          FineRingE.zetaVec (FineRingE.zetaPartVec x) i = x i :=
        congrFun (FineRingE.kappaVec_add_zetaVec_eq x) i
      rw [Pi.add_apply, ← hi, add_comm (FineRingE.kappaVec _ i), add_assoc,
        FineRingE.add_self_eq_zero, add_zero]
    rw [hsum]
    exact add_mem hx hk
  · rintro ⟨hres, htor⟩
    rw [← FineRingE.kappaVec_add_zetaVec_eq x]
    exact add_mem (kappaVec_mem_of_mem_residueCode hres) (zetaVec_mem_of_mem_torsionCode htor)

/-- Inclusion of left `FineRingE`-linear codes is equivalent to joint inclusion of residue and
torsion codes. -/
theorem le_iff_residueCode_le_and_torsionCode_le {C D : FineRingECode ι} :
    C ≤ D ↔ C.residueCode ≤ D.residueCode ∧ C.torsionCode ≤ D.torsionCode := by
  constructor
  · intro hCD
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_residueCode.mp hu
      exact mem_residueCode.mpr ⟨x, le_def.mp hCD hx, rfl⟩
    · exact le_def.mp hCD (mem_torsionCode.mp hv)
  · rintro ⟨hres, htor⟩
    rw [le_def]
    intro x hx
    rw [SetLike.mem_coe, mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode] at hx ⊢
    exact ⟨hres hx.1, htor hx.2⟩

/-- A left `FineRingE`-linear code is uniquely determined by its residue and torsion codes. -/
theorem eq_iff_residueCode_eq_and_torsionCode_eq {C D : FineRingECode ι} :
    C = D ↔ C.residueCode = D.residueCode ∧ C.torsionCode = D.torsionCode := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hres, htor⟩
    exact le_antisymm
      (le_iff_residueCode_le_and_torsionCode_le.mpr ⟨hres.le, htor.le⟩)
      (le_iff_residueCode_le_and_torsionCode_le.mpr ⟨hres.ge, htor.ge⟩)

/-- The residue code of `⊥` is `⊥`. -/
@[simp]
theorem residueCode_bot : (⊥ : FineRingECode ι).residueCode = ⊥ := by
  ext u; simp [eq_comm]

/-- The torsion code of `⊥` is `⊥`. -/
@[simp]
theorem torsionCode_bot : (⊥ : FineRingECode ι).torsionCode = ⊥ := by
  ext v; simp

/-- The residue code of `⊤` is `⊤`. -/
@[simp]
theorem residueCode_top : (⊤ : FineRingECode ι).residueCode = ⊤ := by
  ext u
  simp only [mem_residueCode, mem_top, true_and, Submodule.mem_top, iff_true]
  exact ⟨FineRingE.kappaVec u, FineRingE.piVec_kappaVec u⟩

/-- The torsion code of `⊤` is `⊤`. -/
@[simp]
theorem torsionCode_top : (⊤ : FineRingECode ι).torsionCode = ⊤ := by
  ext v; simp

/-- Residue codes commute with meets. -/
@[simp]
theorem residueCode_inf (C D : FineRingECode ι) :
    (C ⊓ D).residueCode = C.residueCode ⊓ D.residueCode := by
  ext u
  simp only [mem_residueCode, mem_inf, Submodule.mem_inf]
  constructor
  · rintro ⟨x, ⟨hxC, hxD⟩, rfl⟩
    exact ⟨⟨x, hxC, rfl⟩, ⟨x, hxD, rfl⟩⟩
  · rintro ⟨huC, huD⟩
    exact ⟨FineRingE.kappaVec u,
      ⟨kappaVec_mem_of_mem_residueCode huC, kappaVec_mem_of_mem_residueCode huD⟩,
      FineRingE.piVec_kappaVec u⟩

/-- Torsion codes commute with meets. -/
@[simp]
theorem torsionCode_inf (C D : FineRingECode ι) :
    (C ⊓ D).torsionCode = C.torsionCode ⊓ D.torsionCode := by
  ext v; simp

/-- Residue codes commute with joins. -/
@[simp]
theorem residueCode_sup (C D : FineRingECode ι) :
    (C ⊔ D).residueCode = C.residueCode ⊔ D.residueCode := by
  rw [residueCode, toZMod2Submodule_sup, Submodule.map_sup]
  rfl

/-- Torsion codes commute with joins. -/
@[simp]
theorem torsionCode_sup (C D : FineRingECode ι) :
    (C ⊔ D).torsionCode = C.torsionCode ⊔ D.torsionCode := by
  ext v
  rw [mem_torsionCode, mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hzx : FineRingE.zetaPartVec x ∈ C.torsionCode :=
      (mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp hx).2
    have hzy : FineRingE.zetaPartVec y ∈ D.torsionCode :=
      (mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp hy).2
    refine ⟨FineRingE.zetaPartVec x, hzx, FineRingE.zetaPartVec y, hzy, ?_⟩
    have hz := congrArg FineRingE.zetaPartVec hxy
    simpa [FineRingE.zetaPartVec_add, FineRingE.zetaPartVec_zetaVec] using hz
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨FineRingE.zetaVec v₁, hv₁, FineRingE.zetaVec v₂, hv₂,
      (FineRingE.zetaVec_add v₁ v₂).symm⟩

/-- The residue code of `span X` is the `(ZMod 2)`-span of `FineRingE.piVec '' X`. -/
theorem residueCode_span (X : Set (ι → FineRingE)) :
    (span X).residueCode = Submodule.span (ZMod 2) (FineRingE.piVec '' X) := by
  apply le_antisymm
  · rintro u hu
    obtain ⟨y, hy, rfl⟩ := mem_residueCode.mp hu
    have hy' : y ∈ leftSpan X ⊔ addSpan X := mem_span_iff_mem_sup.mp hy
    have hle : leftSpan X ⊔ addSpan X ≤
        Submodule.comap piVecLinearMap (Submodule.span (ZMod 2) (FineRingE.piVec '' X)) := by
      refine sup_le ?_ ?_
      · rw [leftSpan_def, Submodule.span_le]
        rintro z ⟨a, x, hx, rfl⟩
        change FineRingE.piVec (fun i ↦ a * x i) ∈ Submodule.span (ZMod 2) (FineRingE.piVec '' X)
        have hpi : FineRingE.piVec (fun i ↦ a * x i) = a.res • FineRingE.piVec x := by
          funext i; simp
        rw [hpi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hx))
      · rw [addSpan_def, Submodule.span_le]
        intro x hx
        exact Submodule.subset_span (Set.mem_image_of_mem _ hx)
    exact hle hy'
  · rw [Submodule.span_le]
    rintro u ⟨x, hx, rfl⟩
    exact mem_residueCode.mpr ⟨x, subset_span hx, rfl⟩

/-- The residue code of `generatedBy (FineRingE.kappaMatrix G)` equals `G.generatedBy`. -/
@[simp]
theorem residueCode_generatedBy_kappaMatrix [Fintype ρ] (G : Matrix ρ ι (ZMod 2)) :
    (generatedBy (FineRingE.kappaMatrix G)).residueCode = G.generatedBy := by
  rw [generatedBy_def, residueCode_span, Matrix.generatedBy_eq_span_rows]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun r ↦ ?_
  change FineRingE.piVec (FineRingE.kappaMatrix G r) = u ↔ G r = u
  rw [FineRingE.kappaMatrix_row, FineRingE.piVec_kappaVec]

/-- The torsion code of `generatedBy (FineRingE.kappaMatrix G)` equals `G.generatedBy`. -/
@[simp]
theorem torsionCode_generatedBy_kappaMatrix [Fintype ρ] (G : Matrix ρ ι (ZMod 2)) :
    (generatedBy (FineRingE.kappaMatrix G)).torsionCode = G.generatedBy := by
  apply le_antisymm
  · intro v hv
    rw [mem_torsionCode, generatedBy_def, mem_span_iff_mem_sup] at hv
    have hkappa : ∀ x ∈ Set.range (FineRingE.kappaMatrix G).row,
        (fun i ↦ FineRingE.kappa * x i) = x := by
      rintro _ ⟨r, rfl⟩
      funext i
      simp [Matrix.row_apply, mul_smul_comm]
    have hv' : FineRingE.zetaVec v ∈ leftSpan (Set.range (FineRingE.kappaMatrix G).row) := by
      rwa [sup_eq_left.mpr (addSpan_le_leftSpan_of_kappa_mul hkappa)] at hv
    let zetaPartLinear : (ι → FineRingE) →ₗ[ZMod 2] (ι → ZMod 2) :=
      { toFun := FineRingE.zetaPartVec
        map_add' := FineRingE.zetaPartVec_add
        map_smul' := FineRingE.zetaPartVec_smul }
    have hle : leftSpan (Set.range (FineRingE.kappaMatrix G).row) ≤
        Submodule.comap zetaPartLinear G.generatedBy := by
      rw [leftSpan_def, Submodule.span_le]
      rintro z ⟨a, _, ⟨r, rfl⟩, rfl⟩
      change FineRingE.zetaPartVec (fun i ↦ a * (FineRingE.kappaMatrix G).row r i) ∈ G.generatedBy
      have hzp : FineRingE.zetaPartVec (fun i ↦ a * (FineRingE.kappaMatrix G).row r i) =
          a.tor • G.row r := by
        funext i; simp
      rw [hzp]
      exact G.generatedBy.smul_mem a.tor (Matrix.row_mem_generatedBy G r)
    simpa [zetaPartLinear] using hle hv'
  · rw [← residueCode_generatedBy_kappaMatrix G]
    exact residueCode_le_torsionCode _

/-- Canonical bijection `C ≃ C.residueCode × C.torsionCode` via `(piVec x, zetaPartVec x)`. -/
def residueTorsionEquiv (C : FineRingECode ι) : C ≃ C.residueCode × C.torsionCode where
  toFun x :=
    let hx := mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp x.property
    (⟨FineRingE.piVec x.val, hx.1⟩, ⟨FineRingE.zetaPartVec x.val, hx.2⟩)
  invFun p :=
    ⟨FineRingE.kappaVec p.1.val + FineRingE.zetaVec p.2.val,
      add_mem (kappaVec_mem_of_mem_residueCode p.1.property)
          (zetaVec_mem_of_mem_torsionCode p.2.property)⟩
  left_inv x := Subtype.ext (FineRingE.kappaVec_add_zetaVec_eq x.val)
  right_inv p := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- Forward evaluation of `residueTorsionEquiv`. -/
@[simp]
theorem residueTorsionEquiv_apply (C : FineRingECode ι) (x : C) :
    C.residueTorsionEquiv x =
      (⟨FineRingE.piVec x.val,
          (mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp x.property).1⟩,
        ⟨FineRingE.zetaPartVec x.val,
          (mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp x.property).2⟩) := by
  rfl

/-- Inverse evaluation of `residueTorsionEquiv`. -/
@[simp]
theorem residueTorsionEquiv_symm_apply (C : FineRingECode ι)
    (p : C.residueCode × C.torsionCode) :
    (C.residueTorsionEquiv.symm p : ι → FineRingE) =
      FineRingE.kappaVec p.1.val + FineRingE.zetaVec p.2.val := by
  rfl

/-- Cardinality decomposition `Nat.card C = Nat.card C.residueCode * Nat.card C.torsionCode`. -/
theorem natCard_eq_mul_natCard_residueCode_torsionCode (C : FineRingECode ι) :
    Nat.card C = Nat.card C.residueCode * Nat.card C.torsionCode := by
  rw [Nat.card_congr C.residueTorsionEquiv, Nat.card_prod]

/-! ### 4. Freeness, Rank, Generator-Matrix Lifts, and Minimum Hamming Distance -/

/-- A left `FineRingE`-linear code `C` is *free* when its residue and torsion codes coincide. -/
def IsFree (C : FineRingECode ι) : Prop :=
  C.residueCode = C.torsionCode

/-- Definitional unfolding of `FineRingECode.IsFree`. -/
theorem isFree_def (C : FineRingECode ι) : C.IsFree ↔ C.residueCode = C.torsionCode := Iff.rfl

/-- Since `C.residueCode ≤ C.torsionCode` always holds, `C.IsFree` is equivalent to
`C.torsionCode ≤ C.residueCode`. -/
theorem isFree_iff_torsionCode_le_residueCode (C : FineRingECode ι) :
    C.IsFree ↔ C.torsionCode ≤ C.residueCode :=
  ⟨fun h ↦ (isFree_def C).mp h |>.ge,
    fun h ↦ (isFree_def C).mpr (le_antisymm C.residueCode_le_torsionCode h)⟩

/-- The zero code `⊥` is free. -/
@[simp] theorem isFree_bot : (⊥ : FineRingECode ι).IsFree := by simp [isFree_def]

/-- The ambient code `⊤` is free. -/
@[simp] theorem isFree_top : (⊤ : FineRingECode ι).IsFree := by simp [isFree_def]

/-- Every code generated by a `kappa`-lifted binary matrix is free. -/
@[simp] theorem isFree_generatedBy_kappaMatrix (G : Matrix ρ ι (ZMod 2)) :
    (generatedBy (FineRingE.kappaMatrix G)).IsFree := by
  rw [isFree_iff_torsionCode_le_residueCode]
  intro v hv
  rw [mem_torsionCode, generatedBy_def, mem_span_iff_mem_sup] at hv
  have hkappa : ∀ x ∈ Set.range (FineRingE.kappaMatrix G).row,
      (fun i ↦ FineRingE.kappa * x i) = x := by
    rintro _ ⟨r, rfl⟩
    funext i
    simp [Matrix.row_apply, mul_smul_comm]
  have hv' : FineRingE.zetaVec v ∈ leftSpan (Set.range (FineRingE.kappaMatrix G).row) := by
    rwa [sup_eq_left.mpr (addSpan_le_leftSpan_of_kappa_mul hkappa)] at hv
  let swapToKappa : (ι → FineRingE) →ₗ[ZMod 2] (ι → FineRingE) :=
    { toFun := fun w ↦ FineRingE.kappaVec (FineRingE.zetaPartVec w)
      map_add' := fun w₁ w₂ ↦ by rw [FineRingE.zetaPartVec_add, FineRingE.kappaVec_add]
      map_smul' := fun c w ↦ by rw [FineRingE.zetaPartVec_smul, FineRingE.kappaVec_smul]; rfl }
  have hle : leftSpan (Set.range (FineRingE.kappaMatrix G).row) ≤
      Submodule.comap swapToKappa (leftSpan (Set.range (FineRingE.kappaMatrix G).row)) := by
    rw [leftSpan_def, Submodule.span_le]
    rintro z ⟨a, _, ⟨r, rfl⟩, rfl⟩
    refine Submodule.subset_span
      ⟨a.tor • FineRingE.kappa, _, ⟨r, rfl⟩, funext fun i ↦ ?_⟩
    simp [swapToKappa, Matrix.row_apply, mul_smul_comm, smul_smul, mul_comm]
  have hk : FineRingE.kappaVec v ∈ leftSpan (Set.range (FineRingE.kappaMatrix G).row) := by
    simpa [swapToKappa] using hle hv'
  exact kappaVec_mem_iff_mem_residueCode.mp (leftSpan_le_span _ hk)

/-- The rank of a left `FineRingE`-linear code `C`, defined as the `(ZMod 2)`-dimension of its
residue code `C.residueCode`. -/
noncomputable def codeRank (C : FineRingECode ι) : ℕ :=
  Module.finrank (ZMod 2) C.residueCode

/-- Definitional unfolding of `FineRingECode.codeRank`. -/
theorem codeRank_def (C : FineRingECode ι) :
    C.codeRank = Module.finrank (ZMod 2) C.residueCode := by rfl

/-- The zero code has rank `0`. -/
@[simp]
theorem codeRank_bot : (⊥ : FineRingECode ι).codeRank = 0 := by
  rw [codeRank_def, residueCode_bot, finrank_bot]

/-- The ambient code on a finite coordinate set `ι` has rank `Fintype.card ι`. -/
@[simp]
theorem codeRank_top [Fintype ι] : (⊤ : FineRingECode ι).codeRank = Fintype.card ι := by
  rw [codeRank_def, residueCode_top, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- The rank of `generatedBy (FineRingE.kappaMatrix G)` equals the binary matrix rank `G.rank`. -/
@[simp] theorem codeRank_generatedBy_kappaMatrix [Finite ρ] [Finite ι]
    (G : Matrix ρ ι (ZMod 2)) :
    (generatedBy (FineRingE.kappaMatrix G)).codeRank = G.rank := by
  rw [codeRank_def, generatedBy_def, residueCode_span]
  have hset :
      FineRingE.piVec '' Set.range (FineRingE.kappaMatrix G).row = Set.range G.row := by
    ext u
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun r ↦ ?_
    change FineRingE.piVec (FineRingE.kappaMatrix G r) = u ↔ G r = u
    rw [FineRingE.kappaMatrix_row, FineRingE.piVec_kappaVec]
  rw [hset, G.finrank_span_range_row]

/-- A free code of rank `k` over a finite coordinate set has cardinality `4 ^ k`. -/
theorem IsFree.natCard_eq [Finite ι] {C : FineRingECode ι} (hC : C.IsFree) :
    Nat.card C = 4 ^ C.codeRank := by
  rw [natCard_eq_mul_natCard_residueCode_torsionCode, ← (isFree_def C).mp hC,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, ← codeRank_def]
  calc
    2 ^ C.codeRank * 2 ^ C.codeRank = (2 * 2) ^ C.codeRank := (Nat.mul_pow 2 2 C.codeRank).symm
    _ = 4 ^ C.codeRank := by norm_num

/-- A code on a finite coordinate set is free if and only if it is generated by the `kappa`-lift
of a binary matrix with linearly independent rows. -/
theorem isFree_iff_exists_kappa_basis [Finite ι] (C : FineRingECode ι) :
    C.IsFree ↔ ∃ (k : ℕ) (b : Fin k → (ι → ZMod 2)),
      LinearIndependent (ZMod 2) b ∧ C = generatedBy (FineRingE.kappaMatrix (Matrix.of b)) := by
  constructor
  · intro hC
    let b' := Module.finBasis (ZMod 2) C.residueCode
    let b : Fin C.codeRank → (ι → ZMod 2) := fun r ↦ (b' r : ι → ZMod 2)
    have hb : LinearIndependent (ZMod 2) b :=
      b'.linearIndependent.map' C.residueCode.subtype (Submodule.ker_subtype C.residueCode)
    have hgen : (Matrix.of b).generatedBy = C.residueCode := by
      rw [Matrix.generatedBy_eq_span_rows]
      have hrow : Set.range (Matrix.of b).row = Set.range b := by ext u; rfl
      rw [hrow]
      have hspan := congrArg (Submodule.map C.residueCode.subtype) b'.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
        ← Set.range_comp] at hspan
      exact hspan
    refine ⟨C.codeRank, b, hb, ?_⟩
    rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_generatedBy_kappaMatrix,
      torsionCode_generatedBy_kappaMatrix, hgen]
    exact ⟨rfl, ((isFree_def C).mp hC).symm⟩
  · rintro ⟨k, b, _, rfl⟩
    exact isFree_generatedBy_kappaMatrix _

/-- Every free code on a finite coordinate set is generated by the `kappa`-lift of a linearly
independent binary family. -/
theorem IsFree.exists_kappa_basis [Finite ι] {C : FineRingECode ι} (hC : C.IsFree) :
    ∃ (k : ℕ) (b : Fin k → (ι → ZMod 2)),
      LinearIndependent (ZMod 2) b ∧ C = generatedBy (FineRingE.kappaMatrix (Matrix.of b)) :=
  (isFree_iff_exists_kappa_basis C).mp hC

/-- Every generating set `X` of `C` has cardinality at least `C.codeRank`. -/
theorem codeRank_le_ncard_generatingSet [Finite ι] {C : FineRingECode ι}
    {X : Set (ι → FineRingE)} (hX : span X = C) :
    C.codeRank ≤ X.ncard := by
  rw [codeRank_def, ← hX, residueCode_span]
  have hfin : (FineRingE.piVec '' X).Finite := (Set.toFinite X).image _
  exact (finrank_span_le_ncard _ hfin).trans (Set.ncard_image_le (Set.toFinite X))

/-- Every free code on a finite coordinate set admits a generating set of cardinality
`C.codeRank`. -/
theorem IsFree.exists_generatingSet_ncard_eq_codeRank [Finite ι] {C : FineRingECode ι}
    (hC : C.IsFree) :
    ∃ X : Set (ι → FineRingE), span X = C ∧ X.ncard = C.codeRank := by
  obtain ⟨k, b, hb, hCeq⟩ := hC.exists_kappa_basis
  cases nonempty_fintype ι
  refine ⟨Set.range (FineRingE.kappaMatrix (Matrix.of b)).row, hCeq.symm, ?_⟩
  have hinj : Function.Injective (FineRingE.kappaMatrix (Matrix.of b)).row := by
    intro r s hrs
    have hpi := congrArg FineRingE.piVec hrs
    change FineRingE.piVec (FineRingE.kappaMatrix (Matrix.of b) r) =
      FineRingE.piVec (FineRingE.kappaMatrix (Matrix.of b) s) at hpi
    simp only [FineRingE.kappaMatrix_row, FineRingE.piVec_kappaVec] at hpi
    exact hb.injective hpi
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hrank : C.codeRank = k := by
    rw [hCeq, codeRank_generatedBy_kappaMatrix]
    have hgen : (Matrix.of b).generatedBy = Submodule.span (ZMod 2) (Set.range b) := by
      rw [Matrix.generatedBy_eq_span_rows]; rfl
    rw [← Matrix.finrank_generatedBy, hgen, finrank_span_eq_card hb, Fintype.card_fin]
  exact hrank.symm

/-- For a free code `C`, `FineRingE.kappaMatrix G` is a generator matrix of `C` if and only if
`G` is a generator matrix of `C.residueCode`. -/
theorem IsFree.isGeneratorMatrix_kappaMatrix_iff [Fintype ρ] {C : FineRingECode ι}
    (hC : C.IsFree) (G : Matrix ρ ι (ZMod 2)) :
    C.IsGeneratorMatrix (FineRingE.kappaMatrix G) ↔ C.residueCode.IsGeneratorMatrix G := by
  rw [isGeneratorMatrix_def, eq_iff_residueCode_eq_and_torsionCode_eq,
    residueCode_generatedBy_kappaMatrix, torsionCode_generatedBy_kappaMatrix,
    ← (isFree_def C).mp hC, and_self, TauCeti.LinearCode.isGeneratorMatrix_def]

/-- Lifting any generator matrix `G` of `C.residueCode` along `FineRingE.kappaMatrix` produces a
generator matrix of a free code `C`. -/
theorem IsFree.isGeneratorMatrix_kappaMatrix [Fintype ρ] {C : FineRingECode ι} (hC : C.IsFree)
    {G : Matrix ρ ι (ZMod 2)} (hG : C.residueCode.IsGeneratorMatrix G) :
    C.IsGeneratorMatrix (FineRingE.kappaMatrix G) :=
  (hC.isGeneratorMatrix_kappaMatrix_iff G).mpr hG

/-- The Hamming weight of `FineRingE.piVec x` is at most that of `x`. -/
theorem hammingNorm_piVec_le [Fintype ι] (x : ι → FineRingE) :
    hammingNorm (FineRingE.piVec x) ≤ hammingNorm x := by
  refine TauCeti.hammingNorm_le_hammingNorm_of_support_subset fun i hi hx0 ↦ ?_
  apply hi
  simp [hx0]

/-- The Hamming weight of `FineRingE.zetaPartVec x` is at most that of `x`. -/
theorem hammingNorm_zetaPartVec_le [Fintype ι] (x : ι → FineRingE) :
    hammingNorm (FineRingE.zetaPartVec x) ≤ hammingNorm x := by
  refine TauCeti.hammingNorm_le_hammingNorm_of_support_subset fun i hi hx0 ↦ ?_
  apply hi
  simp [hx0]

/-- Lifting along `FineRingE.kappaVec` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_kappaVec [Fintype ι] (u : ι → ZMod 2) :
    hammingNorm (FineRingE.kappaVec u) = hammingNorm u := by
  refine TauCeti.hammingNorm_eq_hammingNorm_of_support_eq ?_
  ext i
  simp [FineRingE.ext_iff]

/-- Embedding along `FineRingE.zetaVec` preserves Hamming weight. -/
@[simp]
theorem hammingNorm_zetaVec [Fintype ι] (v : ι → ZMod 2) :
    hammingNorm (FineRingE.zetaVec v) = hammingNorm v := by
  refine TauCeti.hammingNorm_eq_hammingNorm_of_support_eq ?_
  ext i
  simp [FineRingE.ext_iff]

/-- A free code has the same minimum Hamming distance as its binary residue code. -/
theorem IsFree.hammingMinDist_eq_residueCode [Fintype ι] {C : FineRingECode ι}
    (hC : C.IsFree) :
    (C : Set (ι → FineRingE)).hammingMinDist =
      (C.residueCode : Set (ι → ZMod 2)).hammingMinDist := by
  by_cases hbot : C = ⊥
  · subst hbot
    rw [coe_bot, residueCode_bot, Submodule.bot_coe]
    simp [Set.hammingMinDist_singleton]
  · have hres_ne : C.residueCode ≠ ⊥ := by
      intro hres
      apply hbot
      rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_bot, torsionCode_bot]
      exact ⟨hres, ((isFree_def C).mp hC).symm.trans hres⟩
    have hE : C.toZMod2Submodule.toAddSubgroup ≠ ⊥ := by
      intro heq
      apply hbot
      ext x
      have hx : x ∈ C.toZMod2Submodule.toAddSubgroup ↔ x = 0 := by rw [heq, AddSubgroup.mem_bot]
      simpa using hx
    have hR : C.residueCode.toAddSubgroup ≠ ⊥ := by
      intro heq
      apply hres_ne
      ext u
      have hu : u ∈ C.residueCode.toAddSubgroup ↔ u = 0 := by rw [heq, AddSubgroup.mem_bot]
      simpa using hu
    obtain ⟨u, hu_mem, hu_ne, hu_dist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hR
    have hle : (C : Set (ι → FineRingE)).hammingMinDist ≤
        (C.residueCode : Set (ι → ZMod 2)).hammingMinDist := by
      calc
        (C : Set (ι → FineRingE)).hammingMinDist
            ≤ hammingNorm (FineRingE.kappaVec u) :=
          Set.hammingMinDist_le_hammingNorm (zero_mem C)
            (kappaVec_mem_of_mem_residueCode hu_mem) (by simpa using hu_ne)
        _ = hammingNorm u := hammingNorm_kappaVec u
        _ = (C.residueCode : Set (ι → ZMod 2)).hammingMinDist := hu_dist
    obtain ⟨x, hx_mem, hx_ne, hx_dist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hE
    have hge : (C.residueCode : Set (ι → ZMod 2)).hammingMinDist ≤
        (C : Set (ι → FineRingE)).hammingMinDist := by
      have hx_parts := mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp hx_mem
      by_cases hpi : FineRingE.piVec x = 0
      · have hzp : FineRingE.zetaPartVec x ≠ 0 := by
          intro h0
          apply hx_ne
          rw [← FineRingE.kappaVec_add_zetaVec_eq x, hpi, h0]
          simp
        have hzp_res : FineRingE.zetaPartVec x ∈ C.residueCode := by
          rw [(isFree_def C).mp hC]
          exact hx_parts.2
        calc
          (C.residueCode : Set (ι → ZMod 2)).hammingMinDist
              ≤ hammingNorm (FineRingE.zetaPartVec x) :=
            Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hzp_res hzp
          _ ≤ hammingNorm x := hammingNorm_zetaPartVec_le x
          _ = (C : Set (ι → FineRingE)).hammingMinDist := hx_dist
      · calc
          (C.residueCode : Set (ι → ZMod 2)).hammingMinDist
              ≤ hammingNorm (FineRingE.piVec x) :=
            Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hx_parts.1 hpi
          _ ≤ hammingNorm x := hammingNorm_piVec_le x
          _ = (C : Set (ι → FineRingE)).hammingMinDist := hx_dist
    exact le_antisymm hle hge

end ResidueAndTorsion

/-! ### 5. Left, Right, and Two-Sided Euclidean Duals and Parity-Check Matrices -/

section Duals

variable {ι ρ : Type*} [Fintype ι]

/-- The left Euclidean dual `{z | ∀ x ∈ C, z ⬝ᵥ x = 0}` of a left `FineRingE`-linear code `C`. -/
def leftDual (C : FineRingECode ι) : FineRingECode ι where
  carrier := {z : ι → FineRingE | ∀ x ∈ C, z ⬝ᵥ x = 0}
  zero_mem' _ _ := zero_dotProduct _
  add_mem' {z₁ z₂} hz₁ hz₂ x hx := by rw [add_dotProduct, hz₁ x hx, hz₂ x hx, add_zero]
  left_mul_mem' a {z} hz x hx := by
    have hdot : (fun i ↦ a * z i) ⬝ᵥ x = a * (z ⬝ᵥ x) := by
      simp only [dotProduct, mul_assoc, Finset.mul_sum]
    rw [hdot, hz x hx, mul_zero]

/-- The right Euclidean dual `{z | ∀ x ∈ C, x ⬝ᵥ z = 0}` of `C`. Because multiplication in
`FineRingE` satisfies `x * (a * y) = a.res • (x * y)`, this is again a left `FineRingE`-linear
code. -/
def rightDual (C : FineRingECode ι) : FineRingECode ι where
  carrier := {z : ι → FineRingE | ∀ x ∈ C, x ⬝ᵥ z = 0}
  zero_mem' _ _ := dotProduct_zero _
  add_mem' {z₁ z₂} hz₁ hz₂ x hx := by rw [dotProduct_add, hz₁ x hx, hz₂ x hx, add_zero]
  left_mul_mem' a {z} hz x hx := by
    have hdot : x ⬝ᵥ (fun i ↦ a * z i) = a.res • (x ⬝ᵥ z) := by
      simp only [dotProduct, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [FineRingE.mul_eq_smul_pi (x i) (a * z i), FineRingE.mul_eq_smul_pi (x i) (z i),
        FineRingE.mul_res, smul_smul]
    rw [hdot, hz x hx, smul_zero]

/-- The two-sided Euclidean dual `C.leftDual ⊓ C.rightDual` of `C`. -/
def dual (C : FineRingECode ι) : FineRingECode ι :=
  C.leftDual ⊓ C.rightDual

/-- Definitional unfolding of `FineRingECode.dual`. -/
theorem dual_def (C : FineRingECode ι) : C.dual = C.leftDual ⊓ C.rightDual := by rfl

/-- Membership in `C.leftDual`. -/
@[simp] theorem mem_leftDual {C : FineRingECode ι} {z : ι → FineRingE} :
    z ∈ C.leftDual ↔ ∀ x ∈ C, z ⬝ᵥ x = 0 := Iff.rfl

/-- Membership in `C.rightDual`. -/
@[simp] theorem mem_rightDual {C : FineRingECode ι} {z : ι → FineRingE} :
    z ∈ C.rightDual ↔ ∀ x ∈ C, x ⬝ᵥ z = 0 := Iff.rfl

/-- Membership in `C.dual`. -/
@[simp] theorem mem_dual {C : FineRingECode ι} {z : ι → FineRingE} :
    z ∈ C.dual ↔ z ∈ C.leftDual ∧ z ∈ C.rightDual := by
  rw [dual_def, mem_inf]

/-- Explicit orthogonality characterization of membership in `C.dual`. -/
theorem mem_dual_iff {C : FineRingECode ι} {z : ι → FineRingE} :
    z ∈ C.dual ↔ (∀ x ∈ C, z ⬝ᵥ x = 0) ∧ (∀ x ∈ C, x ⬝ᵥ z = 0) :=
  mem_dual

/-- Predicate stating that `H` is a parity-check matrix for `C`, i.e., a generator matrix for
`C.dual`. -/
def IsParityCheckMatrix (C : FineRingECode ι) (H : Matrix ρ ι FineRingE) : Prop :=
  C.dual.IsGeneratorMatrix H

/-- `C.IsParityCheckMatrix H` unfolds to `C.dual.IsGeneratorMatrix H`. -/
@[simp] theorem isParityCheckMatrix_def (C : FineRingECode ι) (H : Matrix ρ ι FineRingE) :
    C.IsParityCheckMatrix H ↔ C.dual.IsGeneratorMatrix H := Iff.rfl

/-- The residue code of `C.leftDual` equals `C.residueCode.euclideanDual`. -/
@[simp]
theorem residueCode_leftDual (C : FineRingECode ι) :
    C.leftDual.residueCode = C.residueCode.euclideanDual := by
  ext u
  rw [mem_residueCode, Submodule.mem_euclideanDual']
  constructor
  · rintro ⟨z, hz, rfl⟩ w hw
    obtain ⟨x, hx, rfl⟩ := mem_residueCode.mp hw
    exact ((FineRingE.dotProduct_eq_zero_iff z x).mp (mem_leftDual.mp hz x hx)).1
  · intro hu
    refine ⟨FineRingE.kappaVec u, mem_leftDual.mpr fun x hx ↦ ?_, FineRingE.piVec_kappaVec u⟩
    rw [FineRingE.kappaVec_dotProduct, hu (FineRingE.piVec x) (mem_residueCode.mpr ⟨x, hx, rfl⟩),
      zero_smul]

/-- The torsion code of `C.leftDual` equals `C.residueCode.euclideanDual`. -/
@[simp]
theorem torsionCode_leftDual (C : FineRingECode ι) :
    C.leftDual.torsionCode = C.residueCode.euclideanDual := by
  ext v
  rw [mem_torsionCode, mem_leftDual, Submodule.mem_euclideanDual']
  constructor
  · intro hv u hu
    obtain ⟨x, hx, rfl⟩ := mem_residueCode.mp hu
    have hdot := hv x hx
    rw [FineRingE.zetaVec_dotProduct] at hdot
    exact (FineRingE.smul_kappa_add_smul_zeta_eq_zero_iff 0 _).mp (by simpa using hdot) |>.2
  · intro hv x hx
    rw [FineRingE.zetaVec_dotProduct, hv (FineRingE.piVec x) (mem_residueCode.mpr ⟨x, hx, rfl⟩),
      zero_smul]

/-- The residue code of `C.rightDual` equals `C.torsionCode.euclideanDual`. -/
@[simp]
theorem residueCode_rightDual (C : FineRingECode ι) :
    C.rightDual.residueCode = C.torsionCode.euclideanDual := by
  ext u
  rw [mem_residueCode, Submodule.mem_euclideanDual]
  constructor
  · rintro ⟨z, hz, rfl⟩ v hv
    have hdot := mem_rightDual.mp hz (FineRingE.zetaVec v) (zetaVec_mem_of_mem_torsionCode hv)
    rw [FineRingE.zetaVec_dotProduct] at hdot
    exact (FineRingE.smul_kappa_add_smul_zeta_eq_zero_iff 0 _).mp (by simpa using hdot) |>.2
  · intro hu
    refine ⟨FineRingE.kappaVec u, mem_rightDual.mpr fun x hx ↦ ?_, FineRingE.piVec_kappaVec u⟩
    have hx_parts := mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp hx
    rw [FineRingE.dotProduct_eq_zero_iff, FineRingE.piVec_kappaVec]
    exact ⟨hu (FineRingE.piVec x) (C.residueCode_le_torsionCode hx_parts.1),
      hu (FineRingE.zetaPartVec x) hx_parts.2⟩

/-- The torsion code of `C.rightDual` is the full space `⊤`. -/
@[simp]
theorem torsionCode_rightDual (C : FineRingECode ι) : C.rightDual.torsionCode = ⊤ := by
  ext v; simp

/-- The residue code of `C.dual` equals `C.torsionCode.euclideanDual`. -/
@[simp]
theorem residueCode_dual (C : FineRingECode ι) :
    C.dual.residueCode = C.torsionCode.euclideanDual := by
  rw [dual_def, residueCode_inf, residueCode_leftDual, residueCode_rightDual]
  exact inf_of_le_right (Submodule.euclideanDual_antitone C.residueCode_le_torsionCode)

/-- The torsion code of `C.dual` equals `C.residueCode.euclideanDual`. -/
@[simp]
theorem torsionCode_dual (C : FineRingECode ι) :
    C.dual.torsionCode = C.residueCode.euclideanDual := by
  rw [dual_def, torsionCode_inf, torsionCode_leftDual, torsionCode_rightDual, inf_top_eq]

/-- Two-sided Euclidean duality is an involution on `FineRingECode ι`. -/
@[simp]
theorem dual_dual (C : FineRingECode ι) : C.dual.dual = C := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_dual, torsionCode_dual,
    torsionCode_dual, residueCode_dual, Submodule.euclideanDual_euclideanDual,
    Submodule.euclideanDual_euclideanDual]
  exact ⟨rfl, rfl⟩

/-- The two-sided dual of `⊥` is `⊤`. -/
@[simp] theorem dual_bot : (⊥ : FineRingECode ι).dual = ⊤ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- The two-sided dual of `⊤` is `⊥`. -/
@[simp] theorem dual_top : (⊤ : FineRingECode ι).dual = ⊥ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- The left dual of `⊥` is `⊤`. -/
@[simp] theorem leftDual_bot : (⊥ : FineRingECode ι).leftDual = ⊤ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- The left dual of `⊤` is `⊥`. -/
@[simp] theorem leftDual_top : (⊤ : FineRingECode ι).leftDual = ⊥ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- The right dual of `⊥` is `⊤`. -/
@[simp] theorem rightDual_bot : (⊥ : FineRingECode ι).rightDual = ⊤ := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp

/-- Membership in `(⊤ : FineRingECode ι).rightDual` characterizes zero residue projection. -/
theorem mem_rightDual_top {z : ι → FineRingE} :
    z ∈ (⊤ : FineRingECode ι).rightDual ↔ FineRingE.piVec z = 0 := by
  simp only [mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode,
    residueCode_rightDual, torsionCode_top, Submodule.euclideanDual_top_eq_bot,
    torsionCode_rightDual, Submodule.mem_bot, Submodule.mem_top, and_true]

/-- The right dual of `⊤` is the torsion subspace spanned by `Set.range FineRingE.zetaVec`. -/
theorem rightDual_top :
    (⊤ : FineRingECode ι).rightDual = span (Set.range FineRingE.zetaVec) := by
  apply le_antisymm
  · rw [le_def]
    intro z hz
    have hpi : FineRingE.piVec z = 0 := mem_rightDual_top.mp (SetLike.mem_coe.mp hz)
    have hz_eq : z = FineRingE.zetaVec (FineRingE.zetaPartVec z) := by
      have h := (FineRingE.kappaVec_add_zetaVec_eq z).symm
      simpa [hpi] using h
    rw [hz_eq]
    exact subset_span (Set.mem_range_self _)
  · rw [span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, mem_rightDual]
    intro x _
    exact FineRingE.dotProduct_zetaVec x v

/-- The left Euclidean dual of any code is free. -/
@[simp]
theorem isFree_leftDual (C : FineRingECode ι) : C.leftDual.IsFree := by
  simp [isFree_def]

/-- The right Euclidean dual `C.rightDual` is free if and only if `C = ⊥`. -/
@[simp]
theorem isFree_rightDual_iff (C : FineRingECode ι) : C.rightDual.IsFree ↔ C = ⊥ := by
  rw [isFree_def, residueCode_rightDual, torsionCode_rightDual,
    ← Submodule.euclideanDual_bot_eq_top (R := ZMod 2) (ι := ι),
    Submodule.euclideanDual_injective.eq_iff, eq_iff_residueCode_eq_and_torsionCode_eq,
    residueCode_bot, torsionCode_bot]
  exact ⟨fun htor ↦ ⟨le_antisymm (C.residueCode_le_torsionCode.trans htor.le) bot_le, htor⟩,
    fun h ↦ h.2⟩

/-- Any nonzero code has a non-free right Euclidean dual. -/
theorem not_isFree_rightDual {C : FineRingECode ι} (hC : C ≠ ⊥) : ¬ C.rightDual.IsFree :=
  (isFree_rightDual_iff C).not.mpr hC

/-- The two-sided Euclidean dual `C.dual` is free if and only if `C` is free. -/
@[simp]
theorem isFree_dual_iff (C : FineRingECode ι) : C.dual.IsFree ↔ C.IsFree := by
  rw [isFree_def, isFree_def, residueCode_dual, torsionCode_dual,
    Submodule.euclideanDual_injective.eq_iff, eq_comm]

/-- For a free code `C`, the ranks of `C` and `C.dual` sum to `Fintype.card ι`. -/
theorem IsFree.codeRank_add_codeRank_dual {C : FineRingECode ι} (hC : C.IsFree) :
    C.codeRank + C.dual.codeRank = Fintype.card ι := by
  rw [codeRank_def, codeRank_def, residueCode_dual, ← (isFree_def C).mp hC]
  exact Submodule.finrank_add_finrank_euclideanDual C.residueCode

/-- For a free code `C`, `FineRingE.kappaMatrix H` is a parity-check matrix of `C` if and only
if `H` is a parity-check matrix of `C.residueCode`. -/
theorem IsFree.isParityCheckMatrix_kappaMatrix_iff [Finite ρ] {C : FineRingECode ι}
    (hC : C.IsFree) (H : Matrix ρ ι (ZMod 2)) :
    C.IsParityCheckMatrix (FineRingE.kappaMatrix H) ↔ C.residueCode.IsParityCheckMatrix H := by
  cases nonempty_fintype ρ
  rw [isParityCheckMatrix_def,
    ((isFree_dual_iff C).mpr hC).isGeneratorMatrix_kappaMatrix_iff H, residueCode_dual,
    ← (isFree_def C).mp hC,
    ← TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual]

end Duals

/-! ### 6. Coordinate Reindexing and Permutation Equivalence -/

section ReindexAndEquivalence

variable {ι κ σ : Type*}

/-- Reindex a left `FineRingE`-linear code along a coordinate equivalence `e : κ ≃ ι`. The
transported codeword has value `x (e j)` at coordinate `j : κ`. -/
def reindex (C : FineRingECode ι) (e : κ ≃ ι) : FineRingECode κ where
  carrier := {y : κ → FineRingE | (fun i ↦ y (e.symm i)) ∈ C}
  zero_mem' := zero_mem C
  add_mem' {_ _} hy₁ hy₂ := add_mem hy₁ hy₂
  left_mul_mem' a {_} hy := C.left_mul_mem a hy

/-- Carrier set characterization of `reindex C e`. -/
theorem coe_reindex (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e : Set (κ → FineRingE)) =
      {y : κ → FineRingE | (fun i ↦ y (e.symm i)) ∈ C} := by
  rfl

/-- Direct membership characterization in `reindex C e` via `e.symm`. -/
theorem mem_reindex_iff {C : FineRingECode ι} {e : κ ≃ ι} {y : κ → FineRingE} :
    y ∈ reindex C e ↔ (fun i ↦ y (e.symm i)) ∈ C := by
  exact Iff.rfl

/-- Existential membership characterization in `reindex C e`. -/
@[simp]
theorem mem_reindex {C : FineRingECode ι} {e : κ ≃ ι} {y : κ → FineRingE} :
    y ∈ reindex C e ↔ ∃ x ∈ C, ∀ j, x (e j) = y j := by
  rw [mem_reindex_iff]
  constructor
  · intro hy
    exact ⟨fun i ↦ y (e.symm i), hy, fun j ↦ by simp⟩
  · rintro ⟨x, hx, hxy⟩
    have hxeq : (fun i ↦ y (e.symm i)) = x := funext fun i ↦ by rw [← hxy (e.symm i)]; simp
    rwa [hxeq]

/-- Reindexing along `Equiv.refl ι` fixes every code. -/
@[simp]
theorem reindex_refl (C : FineRingECode ι) : reindex C (Equiv.refl ι) = C := by
  ext y; rw [mem_carrier, mem_carrier, mem_reindex_iff]; simp

/-- Successive coordinate reindexings compose contravariantly. -/
@[simp]
theorem reindex_reindex (C : FineRingECode ι) (e : κ ≃ ι) (f : σ ≃ κ) :
    reindex (reindex C e) f = reindex C (f.trans e) := by
  ext y; rw [mem_carrier, mem_carrier, mem_reindex_iff, mem_reindex_iff, mem_reindex_iff]; rfl

/-- Reindexing commutes with taking the residue code. -/
@[simp]
theorem residueCode_reindex (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).residueCode = TauCeti.reindex C.residueCode e := by
  ext u
  rw [mem_residueCode, TauCeti.mem_reindex]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨FineRingE.piVec (fun i ↦ y (e.symm i)),
      mem_residueCode.mpr ⟨_, mem_reindex_iff.mp hy, rfl⟩, fun j ↦ by simp⟩
  · rintro ⟨w, hw, hwu⟩
    obtain ⟨x, hx, rfl⟩ := mem_residueCode.mp hw
    refine ⟨fun j ↦ x (e j), mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩, ?_⟩
    funext j; exact hwu j

/-- Reindexing commutes with taking the torsion code. -/
@[simp]
theorem torsionCode_reindex (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).torsionCode = TauCeti.reindex C.torsionCode e := by
  ext v
  rw [mem_torsionCode, mem_reindex_iff, TauCeti.mem_reindex]
  constructor
  · intro hv
    refine ⟨fun i ↦ v (e.symm i), mem_torsionCode.mpr ?_, fun j ↦ by simp⟩
    have hzeta : FineRingE.zetaVec (fun i ↦ v (e.symm i)) =
        fun i ↦ FineRingE.zetaVec v (e.symm i) := rfl
    rw [hzeta]
    exact hv
  · rintro ⟨w, hw, hwu⟩
    have hzeta : (fun i ↦ FineRingE.zetaVec v (e.symm i)) = FineRingE.zetaVec w := by
      funext i
      rw [FineRingE.zetaVec_apply, FineRingE.zetaVec_apply,
        ← hwu (e.symm i), Equiv.apply_symm_apply]
    rw [hzeta]
    exact mem_torsionCode.mp hw

/-- Reindexing preserves freeness. -/
@[simp]
theorem isFree_reindex_iff (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).IsFree ↔ C.IsFree := by
  rw [isFree_def, isFree_def, residueCode_reindex, torsionCode_reindex]
  constructor
  · intro h
    have h' := congrArg (fun D ↦ TauCeti.reindex D e.symm) h
    simpa using h'
  · intro h; rw [h]

/-- Reindexing preserves rank. -/
@[simp]
theorem codeRank_reindex (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).codeRank = C.codeRank := by
  rw [codeRank_def, codeRank_def, residueCode_reindex, TauCeti.finrank_reindex]

/-- Reindexing commutes with taking the left Euclidean dual. -/
@[simp]
theorem leftDual_reindex [Fintype ι] [Fintype κ] (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).leftDual = reindex C.leftDual e := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp [TauCeti.euclideanDual_reindex]

/-- Reindexing commutes with taking the right Euclidean dual. -/
@[simp]
theorem rightDual_reindex [Fintype ι] [Fintype κ] (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).rightDual = reindex C.rightDual e := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp [TauCeti.euclideanDual_reindex]

/-- Reindexing commutes with taking the two-sided Euclidean dual. -/
@[simp]
theorem dual_reindex [Fintype ι] [Fintype κ] (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).dual = reindex C.dual e := by
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]; simp [TauCeti.euclideanDual_reindex]

/-- Reindexing preserves the minimum Hamming distance. -/
@[simp]
theorem hammingMinDist_reindex [Fintype ι] [Fintype κ] (C : FineRingECode ι) (e : κ ≃ ι) :
    ((reindex C e : FineRingECode κ) : Set (κ → FineRingE)).hammingMinDist =
      (C : Set (ι → FineRingE)).hammingMinDist := by
  let f : (ι → FineRingE) → (κ → FineRingE) := fun x j ↦ x (e j)
  have him : f '' (C : Set (ι → FineRingE)) = (reindex C e : Set (κ → FineRingE)) := by
    ext y; simp [f, funext_iff]
  rw [← him]
  exact Set.hammingMinDist_image f fun x _ y _ _ ↦ Equiv.hammingDist_comp e x y

/-- Two left `FineRingE`-linear codes are *permutation equivalent* when a coordinate bijection
reindexes one onto the other. -/
def IsPermutationEquivalent (C : FineRingECode ι) (D : FineRingECode κ) : Prop :=
  ∃ e : ι ≃ κ, reindex D e = C

/-- Definitional unfolding of `FineRingECode.IsPermutationEquivalent`. -/
theorem isPermutationEquivalent_def (C : FineRingECode ι) (D : FineRingECode κ) :
    C.IsPermutationEquivalent D ↔ ∃ e : ι ≃ κ, reindex D e = C := by
  exact Iff.rfl

/-- Symmetric form of permutation equivalence. -/
theorem isPermutationEquivalent_iff_exists_symm (C : FineRingECode ι) (D : FineRingECode κ) :
    C.IsPermutationEquivalent D ↔ ∃ e : κ ≃ ι, reindex C e = D := by
  constructor <;> (rintro ⟨e, rfl⟩; exact ⟨e.symm, by simp⟩)

/-- Every reindexed code is permutation equivalent to the original code. -/
theorem isPermutationEquivalent_reindex (C : FineRingECode ι) (e : κ ≃ ι) :
    (reindex C e).IsPermutationEquivalent C :=
  ⟨e, rfl⟩

/-- Reflexivity of permutation equivalence. -/
theorem IsPermutationEquivalent.refl (C : FineRingECode ι) : C.IsPermutationEquivalent C :=
  ⟨Equiv.refl ι, reindex_refl C⟩

/-- Symmetry of permutation equivalence. -/
theorem IsPermutationEquivalent.symm {C : FineRingECode ι} {D : FineRingECode κ}
    (h : C.IsPermutationEquivalent D) : D.IsPermutationEquivalent C :=
  (isPermutationEquivalent_iff_exists_symm C D).mp h

/-- Transitivity of permutation equivalence. -/
theorem IsPermutationEquivalent.trans {C : FineRingECode ι} {D : FineRingECode κ}
    {E : FineRingECode σ} (h₁ : C.IsPermutationEquivalent D)
    (h₂ : D.IsPermutationEquivalent E) : C.IsPermutationEquivalent E := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, (reindex_reindex E e₂ e₁).symm⟩

/-- Permutation equivalence preserves freeness. -/
theorem IsPermutationEquivalent.isFree_iff {C : FineRingECode ι} {D : FineRingECode κ}
    (h : C.IsPermutationEquivalent D) : C.IsFree ↔ D.IsFree := by
  obtain ⟨e, rfl⟩ := h; exact isFree_reindex_iff D e

/-- Permutation equivalence preserves code rank. -/
theorem IsPermutationEquivalent.codeRank_eq {C : FineRingECode ι} {D : FineRingECode κ}
    (h : C.IsPermutationEquivalent D) : C.codeRank = D.codeRank := by
  obtain ⟨e, rfl⟩ := h; exact codeRank_reindex D e

/-- Permutation equivalence preserves minimum Hamming distance. -/
theorem IsPermutationEquivalent.hammingMinDist_eq [Fintype ι] [Fintype κ]
    {C : FineRingECode ι} {D : FineRingECode κ} (h : C.IsPermutationEquivalent D) :
    (C : Set (ι → FineRingE)).hammingMinDist = (D : Set (κ → FineRingE)).hammingMinDist := by
  obtain ⟨e, rfl⟩ := h; exact hammingMinDist_reindex D e

/-- Permutation equivalence commutes with taking the two-sided Euclidean dual. -/
theorem IsPermutationEquivalent.dual [Fintype ι] [Fintype κ]
    {C : FineRingECode ι} {D : FineRingECode κ} (h : C.IsPermutationEquivalent D) :
    C.dual.IsPermutationEquivalent D.dual := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e, (dual_reindex D e).symm⟩

/-- Permutation equivalence commutes with taking the left Euclidean dual. -/
theorem IsPermutationEquivalent.leftDual [Fintype ι] [Fintype κ]
    {C : FineRingECode ι} {D : FineRingECode κ} (h : C.IsPermutationEquivalent D) :
    C.leftDual.IsPermutationEquivalent D.leftDual := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e, (leftDual_reindex D e).symm⟩

/-- Permutation equivalence commutes with taking the right Euclidean dual. -/
theorem IsPermutationEquivalent.rightDual [Fintype ι] [Fintype κ]
    {C : FineRingECode ι} {D : FineRingECode κ} (h : C.IsPermutationEquivalent D) :
    C.rightDual.IsPermutationEquivalent D.rightDual := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e, (rightDual_reindex D e).symm⟩

/-- Two free left `FineRingE`-linear codes are permutation equivalent if and only if their binary
residue codes are permutation equivalent. -/
theorem IsFree.isPermutationEquivalent_iff_residueCode {C : FineRingECode ι}
    {D : FineRingECode κ} (hC : C.IsFree) (hD : D.IsFree) :
    C.IsPermutationEquivalent D ↔
      TauCeti.IsPermutationEquivalent C.residueCode D.residueCode := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [residueCode_reindex]
    exact TauCeti.isPermutationEquivalent_reindex D.residueCode e
  · intro hres
    rw [TauCeti.isPermutationEquivalent_iff] at hres
    obtain ⟨e, he⟩ := hres
    refine ⟨e, ?_⟩
    have hre : TauCeti.reindex D.residueCode e = C.residueCode := by
      have h1 : TauCeti.reindex C.residueCode e.symm = D.residueCode := by
        simpa [TauCeti.reindex_def] using he
      have h2 := congrArg (fun R ↦ TauCeti.reindex R e) h1
      simpa using h2.symm
    rw [eq_iff_residueCode_eq_and_torsionCode_eq, residueCode_reindex, torsionCode_reindex, hre,
      ← (isFree_def D).mp hD, ← (isFree_def C).mp hC, hre]
    exact ⟨rfl, rfl⟩

end ReindexAndEquivalence

end FineRingECode

end InformationTheory.Coding
