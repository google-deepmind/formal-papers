module

public import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
public import TauCeti.RepresentationTheory.CharacterTable.SimpleModuleCount
public import TauCeti.RepresentationTheory.FDRep.Pivotal

import PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Semisimple.Split
import TauCeti.RepresentationTheory.Augmentation.Basic
import TauCeti.RepresentationTheory.Maschke

/-!
# Maschke Finite Semisimplicity, Fusion Structure, and Pseudo-Unitarity of `FDRep k G`

This module establishes the finite semisimple, fusion, Frobenius–Perron, and pseudo-unitary
properties of the category `FDRep k G` of finite-dimensional representations of a finite group
`G : Type v` over a field `k : Type u`:

1. **Comparison of simple-class types (`TauCeti.simpleFDRepClassesEquivSimpleClasses`)**: over any
   ring `R` and monoid `M`, `TauCeti.SimpleFDRepClasses R M` (the skeleton of the full subcategory
   of simple objects) is canonically in bijection with `TauCeti.SimpleClasses (FDRep R M)` (the
   simple subtype of the skeleton of `FDRep R M`), transporting simple-representation dimension
   via `TauCeti.SimpleFDRepClasses.finrank`.
2. **Maschke finite semisimplicity and simple-class cardinality**: when `G` is a finite group and
   `[NeZero (Nat.card G : k)]`, every monomorphism and epimorphism in `FDRep k G` splits, every
   object is projective and injective, `FDRep k G` is a finite semisimple abelian category
   (`TauCeti.IsFiniteSemisimpleCategory (FDRep k G)`), and its set of simple isomorphism classes is
   finite of cardinality at most `Nat.card (ConjClasses G)`.
3. **Algebraically closed simple-class count and Burnside–Wedderburn sum of squares**: when `k` is
   also algebraically closed, `Nat.card (TauCeti.SimpleClasses (FDRep k G)) =
   Nat.card (ConjClasses G)` and `∑ S, Module.finrank k S.repr ^ 2 = Nat.card G` (together with
   their `TauCeti.SimpleFDRepClasses k G` and `finsum` counterparts).
4. **General modular converse, Maschke iff criterion, and `C₂` separation**: for any finite group
   `G` and field `k` with `(Nat.card G : k) = 0` (in particular when `p ∣ Nat.card G` under
   `[CharP k p]`), the shrunk regular augmentation epimorphism `FDRep.regularAugmentation k G`
   does not split, so `FDRep k G` is finite semisimple if and only if `(Nat.card G : k) ≠ 0`
   (`FDRep.isFiniteSemisimpleCategory_iff`), concretely separating
   `FDRep (ZMod 2) (Multiplicative (ZMod 2))` from `FDRep ℚ (Multiplicative (ZMod 2))`.
5. **Simplicity of the tensor unit, Frobenius–Perron dimensions, and complex pseudo-unitarity**:
   `𝟙_ (FDRep k M)` is simple for any field `k` and monoid `M`; over an algebraically closed field
   `k` with `[NeZero (Nat.card G : k)]`, the Frobenius–Perron character of `FDRep k G` equals the
   virtual-dimension homomorphism `TauCeti.repRingRank k G`, giving
   `TauCeti.frobeniusPerronDim k V = Module.finrank k V` and
   `TauCeti.frobeniusPerronGlobalDim k (FDRep k G) = Nat.card G`; over `ℂ`, `FDRep ℂ G` is
   pseudo-unitary with `TauCeti.globalDim (FDRep ℂ G) = (Nat.card G : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G))` and
   its standard spherical structure is the unique positive pivotal structure.

## Main declarations

- `TauCeti.simpleFDRepClassesEquivSimpleClasses`, `TauCeti.SimpleFDRepClasses.finrank`,
  `FDRep.instSplitMonoCategory`, `FDRep.instSplitEpiCategory`, `FDRep.instProjective`,
  `FDRep.instInjective`, `FDRep.instIsFiniteSemisimpleCategory`: Maschke splitting and finite
  semisimplicity of `FDRep k G`.
- `TauCeti.instFiniteSimpleFDRepClasses`, `FDRep.instFiniteSimpleClasses`,
  `TauCeti.card_simpleFDRepClasses_le_card_conjClasses`,
  `FDRep.card_simpleClasses_le_card_conjClasses`,
  `TauCeti.card_simpleFDRepClasses_eq_card_conjClasses`,
  `FDRep.card_simpleClasses_eq_card_conjClasses`,
  `FDRep.finsum_finrank_sq_simpleClasses`, `FDRep.sum_finrank_sq_simpleClasses`,
  `TauCeti.finsum_finrank_sq_simpleFDRepClasses`, `TauCeti.sum_finrank_sq_simpleFDRepClasses`:
  finiteness, conjugacy-class count, and Burnside–Wedderburn sum of squared dimensions.
- `FDRep.regularAugmentation`, `FDRep.epi_regularAugmentation`,
  `FDRep.not_isSplitEpi_regularAugmentation_of_natCard_eq_zero`,
  `FDRep.not_isFiniteSemisimpleCategory_of_natCard_eq_zero`,
  `FDRep.not_isFiniteSemisimpleCategory_of_charP_dvd`, `FDRep.isFiniteSemisimpleCategory_iff`,
  `FDRep.augmentationZModTwo`, `FDRep.not_isFiniteSemisimpleCategory_zmod_two`,
  `FDRep.isFiniteSemisimpleCategory_rat_zmod_two`: general modular converse, Maschke `iff`
  characterization, and concrete separation witnesses on `Multiplicative (ZMod 2)`.
- `FDRep.instSimpleTensorUnit`, `FDRep.frobeniusPerronChar_eq_repRingRank`,
  `FDRep.frobeniusPerronDim_eq_finrank`, `FDRep.frobeniusPerronGlobalDim_eq_card`: simplicity of
  the monoidal unit and Frobenius–Perron invariants.
- `FDRep.leftDim_eq_finrank_smul`, `FDRep.rightDim_eq_finrank_smul`,
  `FDRep.instIsFiniteSemisimpleCategoryOfCharZero`, `FDRep.instFiniteSimpleClassesOfCharZero`,
  `FDRep.instIsPseudoUnitaryComplex`, `FDRep.globalDim_complex`,
  `FDRep.eq_standardPivotal_of_leftDim_eq_frobeniusPerronDim`: categorical dimensions, complex
  pseudo-unitarity, and uniqueness of the positive spherical structure.

## References

* Aditya Khanna, *Enumeration of Odd-Dimensional Partitions modulo 4*, arXiv:2207.07513 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra BigOperators

universe u v

/-! ### Equivalence between `SimpleFDRepClasses` and `SimpleClasses (FDRep R M)` -/

namespace TauCeti

section SimpleClassBridge

variable (R : Type u) (M : Type v) [Ring R] [Monoid M]

/-- Canonical bijection between `TauCeti.SimpleFDRepClasses R M` (the skeleton of the full
subcategory of simple objects of `FDRep R M`) and `TauCeti.SimpleClasses (FDRep R M)` (the simple
subtype of the skeleton of `FDRep R M`), over any ring `R` and monoid `M`. -/
noncomputable def simpleFDRepClassesEquivSimpleClasses :
    SimpleFDRepClasses R M ≃ SimpleClasses (FDRep R M) where
  toFun := SimpleFDRepClasses.lift (fun X ↦ SimpleClasses.classOf X)
    fun X Y _ _ h ↦ (SimpleClasses.classOf_eq_iff_nonempty_iso X Y).mpr h
  invFun S := SimpleFDRepClasses.mk S.repr
  left_inv c := by
    induction c using SimpleFDRepClasses.ind with
    | h X _ =>
      simp only [SimpleFDRepClasses.lift_mk]
      exact (SimpleFDRepClasses.mk_eq_mk_iff _ X).mpr ⟨SimpleClasses.classOfReprIso X⟩
  right_inv S := by
    simp only [SimpleFDRepClasses.lift_mk, SimpleClasses.classOf_repr]

variable {R M}

/-- Explicit forward evaluation formula for `TauCeti.simpleFDRepClassesEquivSimpleClasses`. -/
theorem simpleFDRepClassesEquivSimpleClasses_apply (c : SimpleFDRepClasses R M) :
    simpleFDRepClassesEquivSimpleClasses R M c =
      SimpleFDRepClasses.lift (fun X ↦ SimpleClasses.classOf X)
        (fun X Y _ _ h ↦ (SimpleClasses.classOf_eq_iff_nonempty_iso X Y).mpr h) c :=
  (rfl)

/-- Evaluating `TauCeti.simpleFDRepClassesEquivSimpleClasses` on `SimpleFDRepClasses.mk X` yields
`SimpleClasses.classOf X`. -/
@[simp, grind =]
theorem simpleFDRepClassesEquivSimpleClasses_mk (X : FDRep R M) [Simple X] :
    simpleFDRepClassesEquivSimpleClasses R M (SimpleFDRepClasses.mk X) =
      SimpleClasses.classOf X := by
  rw [simpleFDRepClassesEquivSimpleClasses_apply, SimpleFDRepClasses.lift_mk]

/-- Inverse evaluation formula for `TauCeti.simpleFDRepClassesEquivSimpleClasses` on an arbitrary
simple isomorphism class `S`. -/
theorem simpleFDRepClassesEquivSimpleClasses_symm_apply (S : SimpleClasses (FDRep R M)) :
    (simpleFDRepClassesEquivSimpleClasses R M).symm S = SimpleFDRepClasses.mk S.repr :=
  (rfl)

/-- Evaluating `(TauCeti.simpleFDRepClassesEquivSimpleClasses R M).symm` on
`SimpleClasses.classOf X` yields `SimpleFDRepClasses.mk X`. -/
@[simp, grind =]
theorem simpleFDRepClassesEquivSimpleClasses_symm_classOf (X : FDRep R M) [Simple X] :
    (simpleFDRepClassesEquivSimpleClasses R M).symm (SimpleClasses.classOf X) =
      SimpleFDRepClasses.mk X :=
  (simpleFDRepClassesEquivSimpleClasses R M).injective (by simp)

end SimpleClassBridge

namespace SimpleFDRepClasses

section Finrank

variable {k : Type u} {M : Type v} [Field k] [Monoid M]

/-- The `k`-vector space dimension of a simple isomorphism class in `FDRep k M`, well-defined
because isomorphic representations have linearly equivalent underlying vector spaces. -/
noncomputable def finrank : SimpleFDRepClasses k M → ℕ :=
  lift (fun X ↦ Module.finrank k X)
    fun _ _ _ _ ⟨i⟩ ↦ (FDRep.isoToLinearEquiv i).finrank_eq

/-- Explicit unfolding equation for `TauCeti.SimpleFDRepClasses.finrank`. -/
theorem finrank_def (c : SimpleFDRepClasses k M) :
    finrank c =
      lift (fun (X : FDRep k M) [Simple X] ↦ Module.finrank k X)
        (fun _ _ _ _ ⟨i⟩ ↦ (FDRep.isoToLinearEquiv i).finrank_eq) c :=
  (rfl)

/-- The dimension of the simple class `SimpleFDRepClasses.mk X` is `Module.finrank k X`. -/
@[simp, grind =]
theorem finrank_mk (X : FDRep k M) [Simple X] :
    finrank (mk X) = Module.finrank k X := by
  rw [finrank_def, lift_mk]

/-- Transporting a simple class `S : SimpleClasses (FDRep k M)` along
`(simpleFDRepClassesEquivSimpleClasses k M).symm` preserves its dimension. -/
@[simp, grind =]
theorem finrank_symm_eq (S : SimpleClasses (FDRep k M)) :
    finrank ((simpleFDRepClassesEquivSimpleClasses k M).symm S) = Module.finrank k S.repr := by
  rw [simpleFDRepClassesEquivSimpleClasses_symm_apply, finrank_mk]

/-- The dimension of a simple class `c : SimpleFDRepClasses k M` agrees with `Module.finrank k` of
the chosen representative `(simpleFDRepClassesEquivSimpleClasses k M c).repr`. -/
theorem finrank_equiv_eq (c : SimpleFDRepClasses k M) :
    Module.finrank k (simpleFDRepClassesEquivSimpleClasses k M c).repr = finrank c := by
  induction c using ind with
  | h X _ =>
    rw [simpleFDRepClassesEquivSimpleClasses_mk, finrank_mk]
    exact (FDRep.isoToLinearEquiv (SimpleClasses.classOfReprIso X)).finrank_eq

end Finrank

end SimpleFDRepClasses

end TauCeti

/-! ### Maschke splitting, finite semisimplicity, and simple-class cardinality -/

section MaschkeSemisimple

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]

namespace FDRep

omit [Finite G] in
/-- Maschke's theorem for monomorphisms in `FDRep k G`: when `Nat.card G` is nonzero in the field
`k`, every monomorphism in `FDRep k G` is a split monomorphism. -/
theorem isSplitMono_of_mono {X Y : FDRep k G} (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  let F := forget₂ (FDRep k G) (Rep k G)
  have hF : Mono (F.map f) := inferInstance
  obtain ⟨r, hr⟩ := (F.map f).hom.exists_leftInverse_of_injective
    ((Rep.mono_iff_injective (F.map f)).mp hF)
  refine IsSplitMono.mk' ⟨F.preimage (ConcreteCategory.ofHom r), ?_⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, F.map_id]
  apply Rep.hom_ext
  simpa only [Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_id] using hr

/-- Over a field `k` in which `Nat.card G ≠ 0`, every monomorphism in `FDRep k G` splits. -/
noncomputable instance instSplitMonoCategory : SplitMonoCategory (FDRep k G) :=
  ⟨fun f _ ↦ isSplitMono_of_mono f⟩

/-- **Maschke finite semisimplicity of `FDRep k G`**: when `G` is a finite group and
`Nat.card G ≠ 0` in the field `k`, `FDRep k G` is a finite semisimple abelian category. -/
noncomputable instance instIsFiniteSemisimpleCategory :
    TauCeti.IsFiniteSemisimpleCategory (FDRep k G) :=
  TauCeti.IsFiniteSemisimpleCategory.of_faithful (Action.forget (FGModuleCat.{u} k) G)

omit [Finite G] in
/-- Every finite-dimensional representation of a finite group `G` over a field `k` with
`Nat.card G ≠ 0` in `k` is isomorphic to a finite biproduct of simple representations. -/
theorem exists_biproduct_simples (V : FDRep k G) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → FDRep k G) (_ : ∀ i, Simple (f i))
      (_ : HasBiproduct f), Nonempty (V ≅ ⨁ f) :=
  TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples V

omit [Finite G] in
/-- Maschke's theorem for epimorphisms in `FDRep k G`: when `Nat.card G` is nonzero in `k`, every
epimorphism in `FDRep k G` is a split epimorphism. -/
theorem isSplitEpi_of_epi {X Y : FDRep k G} (p : X ⟶ Y) [Epi p] : IsSplitEpi p := by
  obtain ⟨s⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact
    ((TauCeti.ExactStructure.abelian_conflation _).mp
      (TauCeti.ExactStructure.abelian_conflation_of_epi p))
  exact IsSplitEpi.mk' ⟨s.s, s.s_g⟩

/-- Over a field `k` in which `Nat.card G ≠ 0`, every epimorphism in `FDRep k G` splits. -/
noncomputable instance instSplitEpiCategory : SplitEpiCategory (FDRep k G) :=
  ⟨fun p _ ↦ isSplitEpi_of_epi p⟩

/-- Universe-polymorphic Maschke projectivity: every object of `FDRep k G` is projective when `G` is
finite and `Nat.card G ≠ 0` in `k`. -/
instance instProjective (V : FDRep k G) : Projective V where
  factors f e _ := by
    have := CategoryTheory.isSplitEpi_of_epi e
    exact ⟨f ≫ section_ e, by simp⟩

/-- Universe-polymorphic Maschke injectivity: every object of `FDRep k G` is injective when `G` is
finite and `Nat.card G ≠ 0` in `k`. -/
instance instInjective (V : FDRep k G) : Injective V :=
  TauCeti.IsFiniteSemisimpleCategory.injective V

end FDRep

namespace TauCeti

/-- Over a field `k` in which `Nat.card G ≠ 0`, `FDRep k G` has only finitely many isomorphism
classes of simple objects (`TauCeti.SimpleFDRepClasses k G`). -/
instance instFiniteSimpleFDRepClasses : Finite (SimpleFDRepClasses k G) :=
  Finite.of_injective _ SimpleFDRepClasses.toSimpleSubmoduleClasses_injective

/-- Over any field `k` in which `Nat.card G ≠ 0`, the number of isomorphism classes of simple
objects in `FDRep k G` (`TauCeti.SimpleFDRepClasses k G`) is at most the number of conjugacy classes
of `G`. -/
theorem card_simpleFDRepClasses_le_card_conjClasses :
    Nat.card (SimpleFDRepClasses k G) ≤ Nat.card (ConjClasses G) :=
  (Nat.card_le_card_of_injective _
    SimpleFDRepClasses.toSimpleSubmoduleClasses_injective).trans
    (card_simpleSubmoduleClasses_le_card_conjClasses k G)

end TauCeti

namespace FDRep

/-- Over a field `k` in which `Nat.card G ≠ 0`, `TauCeti.SimpleClasses (FDRep k G)` is finite. -/
instance instFiniteSimpleClasses : Finite (TauCeti.SimpleClasses (FDRep k G)) :=
  Finite.of_equiv _ (TauCeti.simpleFDRepClassesEquivSimpleClasses k G)

/-- Over any field `k` in which `Nat.card G ≠ 0`, the number of simple isomorphism classes
`TauCeti.SimpleClasses (FDRep k G)` is at most the number of conjugacy classes of `G`. -/
theorem card_simpleClasses_le_card_conjClasses :
    Nat.card (TauCeti.SimpleClasses (FDRep k G)) ≤ Nat.card (ConjClasses G) := by
  rw [← Nat.card_congr (TauCeti.simpleFDRepClassesEquivSimpleClasses k G)]
  exact TauCeti.card_simpleFDRepClasses_le_card_conjClasses

end FDRep

end MaschkeSemisimple

/-! ### Algebraically closed simple-class count and Burnside–Wedderburn sum of squares -/

private lemma simple_fdRepOf_blockRepresentation {k : Type u} {M : Type v} [Field k] [Monoid M]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : k[M] ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i : Fin n) :
    Simple (FDRep.of (TauCeti.blockRepresentation e i)) :=
  (FDRep.simple_iff_isIrreducible _).mpr (TauCeti.isIrreducible_blockRepresentation e i)

section AlgClosed

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]

private noncomputable def blockSimpleClassesEquiv {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : k[G] ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) :
    Fin n ≃ TauCeti.SimpleClasses (FDRep k G) := by
  have hS := simple_fdRepOf_blockRepresentation e
  let f : Fin n → TauCeti.SimpleClasses (FDRep k G) := fun i ↦
    @TauCeti.SimpleClasses.classOf (FDRep k G) _ _
      (FDRep.of (TauCeti.blockRepresentation e i)) (hS i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    let _ := hS i; let _ := hS j
    have hiso := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hij
    obtain ⟨φ⟩ := TauCeti.nonempty_fdRepIso_iff.mp hiso
    exact (TauCeti.isEmpty_equiv_blockRepresentation e hne).elim φ
  have hcard : n = Nat.card (ConjClasses G) := by
    simpa using e.card_eq_card_conjClasses_of_pi_matrix
  exact Equiv.ofBijective f
    (hf_inj.bijective_of_nat_card_le
      (FDRep.card_simpleClasses_le_card_conjClasses.trans (by rw [Nat.card_fin, hcard])))

private lemma finrank_blockSimpleClassesEquiv_repr {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : k[G] ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) (i : Fin n) :
    Module.finrank k (blockSimpleClassesEquiv e i).repr = d i := by
  let _ := simple_fdRepOf_blockRepresentation e i
  have hiso : (blockSimpleClassesEquiv e i).repr ≅ FDRep.of (TauCeti.blockRepresentation e i) :=
    TauCeti.SimpleClasses.classOfReprIso (FDRep.of (TauCeti.blockRepresentation e i))
  exact (FDRep.isoToLinearEquiv hiso).finrank_eq.trans (Module.finrank_fin_fun k)

variable [IsAlgClosed k]

namespace FDRep

/-- Over an algebraically closed field `k` in which `Nat.card G ≠ 0`, the number of isomorphism
classes of simple objects in `FDRep k G` (`TauCeti.SimpleClasses (FDRep k G)`) equals the number of
conjugacy classes of `G`. -/
theorem card_simpleClasses_eq_card_conjClasses :
    Nat.card (TauCeti.SimpleClasses (FDRep k G)) = Nat.card (ConjClasses G) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix k G
  let _ := hd
  rw [← Nat.card_congr (blockSimpleClassesEquiv e), Nat.card_fin]
  simpa using e.card_eq_card_conjClasses_of_pi_matrix

/-- **Burnside–Wedderburn sum-of-squares formula (`finsum` form)**: over an algebraically closed
field `k` in which `Nat.card G ≠ 0`, the squared dimensions of the simple isomorphism classes in
`FDRep k G` sum to `Nat.card G`. -/
theorem finsum_finrank_sq_simpleClasses :
    ∑ᶠ S : TauCeti.SimpleClasses (FDRep k G), Module.finrank k S.repr ^ 2 = Nat.card G := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix k G
  let _ := hd
  rw [← finsum_comp_equiv (blockSimpleClassesEquiv e), finsum_eq_sum_of_fintype]
  simp_rw [finrank_blockSimpleClassesEquiv_repr e]
  exact e.sum_sq_eq_card_of_pi_matrix

/-- **Burnside–Wedderburn sum-of-squares formula (`Finset.univ` form)**: over an algebraically
closed field `k` in which `Nat.card G ≠ 0`, `∑ S, Module.finrank k S.repr ^ 2 = Nat.card G`. -/
theorem sum_finrank_sq_simpleClasses [Fintype (TauCeti.SimpleClasses (FDRep k G))] :
    ∑ S : TauCeti.SimpleClasses (FDRep k G), Module.finrank k S.repr ^ 2 = Nat.card G := by
  rw [← finsum_eq_sum_of_fintype, finsum_finrank_sq_simpleClasses]

end FDRep

namespace TauCeti

/-- Over an algebraically closed field `k` in which `Nat.card G ≠ 0`, the number of isomorphism
classes of simple finite-dimensional representations (`TauCeti.SimpleFDRepClasses k G`) equals the
number of conjugacy classes of `G`. -/
theorem card_simpleFDRepClasses_eq_card_conjClasses :
    Nat.card (SimpleFDRepClasses k G) = Nat.card (ConjClasses G) := by
  rw [Nat.card_congr (simpleFDRepClassesEquivSimpleClasses k G)]
  exact FDRep.card_simpleClasses_eq_card_conjClasses

/-- **Burnside–Wedderburn sum-of-squares formula on `SimpleFDRepClasses` (`finsum` form)**: over an
algebraically closed field `k` with `Nat.card G ≠ 0`, `∑ᶠ c, c.finrank ^ 2 = Nat.card G`. -/
theorem finsum_finrank_sq_simpleFDRepClasses :
    ∑ᶠ c : SimpleFDRepClasses k G, c.finrank ^ 2 = Nat.card G := by
  rw [← finsum_comp_equiv (simpleFDRepClassesEquivSimpleClasses k G).symm]
  simp_rw [SimpleFDRepClasses.finrank_symm_eq]
  exact FDRep.finsum_finrank_sq_simpleClasses

/-- **Burnside–Wedderburn sum-of-squares formula on `SimpleFDRepClasses` (`Finset.univ` form)**:
over an algebraically closed field `k` with `Nat.card G ≠ 0`, `∑ c, c.finrank ^ 2 = Nat.card G`. -/
theorem sum_finrank_sq_simpleFDRepClasses [Fintype (SimpleFDRepClasses k G)] :
    ∑ c : SimpleFDRepClasses k G, c.finrank ^ 2 = Nat.card G := by
  rw [← finsum_eq_sum_of_fintype, finsum_finrank_sq_simpleFDRepClasses]

end TauCeti

end AlgClosed

/-! ### Modular sharpness and characteristic-zero separation on `Multiplicative (ZMod 2)` -/

namespace FDRep

section ModularSharpness

section GeneralModularConverse

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

variable (k G) in
/-- Universe-polymorphic regular augmentation morphism from `FDRep.ofShrink (leftRegular k G)` onto
`𝟙_ (FDRep k G)`, summing standard-basis coordinates along `FDRep.ofShrinkEquiv`. -/
noncomputable def regularAugmentation :
    FDRep.ofShrink (Representation.leftRegular k G) ⟶ 𝟙_ (FDRep k G) where
  hom := FGModuleCat.ofHom ((MonoidAlgebra.basis G k).sumCoords ∘ₗ
    (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).toLinearMap)
  comm g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (MonoidAlgebra.basis G k).sumCoords
        ((FDRep.ofShrinkEquiv (Representation.leftRegular k G)).toLinearMap
          ((FDRep.ofShrink (Representation.leftRegular k G)).ρ g v)) =
      (MonoidAlgebra.basis G k).sumCoords
        ((FDRep.ofShrinkEquiv (Representation.leftRegular k G)).toLinearMap v)
    have hcomm := LinearMap.congr_fun
      ((FDRep.ofShrinkEquiv (Representation.leftRegular k G)).isIntertwining' g) v
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, TauCeti.sumCoords_basis_ofMulAction]

/-- Explicit unfolding equation for `FDRep.regularAugmentation`. -/
theorem regularAugmentation_def :
    (regularAugmentation k G).hom =
      FGModuleCat.ofHom ((MonoidAlgebra.basis G k).sumCoords ∘ₗ
        (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).toLinearMap) :=
  (rfl)

/-- Underlying `ModuleCat` morphism of `FDRep.regularAugmentation`. -/
@[simp]
theorem regularAugmentation_hom_hom :
    (regularAugmentation k G).hom.hom =
      ModuleCat.ofHom ((MonoidAlgebra.basis G k).sumCoords ∘ₗ
        (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).toLinearMap) :=
  (rfl)

/-- For any finite group `G` and field `k`, `FDRep.regularAugmentation k G` is an epimorphism in
`FDRep k G`. -/
theorem epi_regularAugmentation : Epi (regularAugmentation k G) := by
  have hsurj : Function.Surjective (regularAugmentation k G).hom.hom.hom :=
    (MonoidAlgebra.basis G k).sumCoords_surjective.comp
      (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).surjective
  have hEpiMod :
      Epi ((forget₂ (FGModuleCat k) (ModuleCat k)).map (regularAugmentation k G).hom) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hEpiFG : Epi (regularAugmentation k G).hom :=
    (forget₂ (FGModuleCat k) (ModuleCat k)).epi_of_epi_map hEpiMod
  exact (Action.forget (FGModuleCat k) G).epi_of_epi_map hEpiFG

/-- When `(Nat.card G : k) = 0`, the regular augmentation epimorphism
`FDRep.regularAugmentation k G` does not split in `FDRep k G`. -/
theorem not_isSplitEpi_regularAugmentation_of_natCard_eq_zero
    (hcard : (Nat.card G : k) = 0) : ¬ IsSplitEpi (regularAugmentation k G) := by
  intro hSplit
  let _ : Fintype G := Fintype.ofFinite G
  let s := section_ (regularAugmentation k G)
  let e := FDRep.ofShrinkEquiv (Representation.leftRegular k G)
  let v : MonoidAlgebra k G := e.toLinearMap (s.hom.hom.hom (1 : k))
  have hfix (g : G) : Representation.leftRegular k G g v = v := by
    have hs : (FDRep.ofShrink (Representation.leftRegular k G)).ρ g (s.hom.hom.hom (1 : k)) =
        s.hom.hom.hom (1 : k) :=
      (congrArg (fun t : (𝟙_ (FDRep k G)).V ⟶ _ ↦ t.hom.hom (1 : k)) (s.comm g)).symm
    have hcomm := LinearMap.congr_fun (e.isIntertwining' g) (s.hom.hom.hom (1 : k))
    simp only [LinearMap.comp_apply] at hcomm
    exact hcomm.symm.trans (congrArg e.toLinearMap hs)
  have hcoord (g : G) : v.coeff g = v.coeff 1 := by
    have hg := congrArg (fun f : MonoidAlgebra k G ↦ f.coeff g) (hfix g)
    rw [Representation.coeff_ofMulAction] at hg
    simpa using hg.symm
  have hsum1 : (MonoidAlgebra.basis G k).sumCoords v = 1 :=
    congrArg (fun φ : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G) ↦ φ.hom.hom.hom (1 : k))
      (IsSplitEpi.id (regularAugmentation k G))
  have hsum0 : (MonoidAlgebra.basis G k).sumCoords v = 0 := by
    rw [Module.Basis.coe_sumCoords_of_fintype, LinearMap.sum_apply]
    have hconst : ∀ g : G, (MonoidAlgebra.basis G k).coord g v = v.coeff 1 := fun g ↦ by
      rw [Module.Basis.coord_apply, MonoidAlgebra.basis_repr]
      exact hcoord g
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      nsmul_eq_mul, hcard, zero_mul]
  exact one_ne_zero (hsum1.symm.trans hsum0)

/-- **General modular converse of Maschke's theorem in `FDRep k G`**: if `G` is a finite group whose
order vanishes in `k`, then `FDRep k G` is not a finite semisimple abelian category. -/
theorem not_isFiniteSemisimpleCategory_of_natCard_eq_zero
    (hcard : (Nat.card G : k) = 0) : ¬ TauCeti.IsFiniteSemisimpleCategory (FDRep k G) := by
  intro hSS
  have _ : TauCeti.IsFiniteSemisimpleCategory (FDRep k G) := hSS
  have hInj : Injective (𝟙_ (FDRep k G)) := inferInstance
  have hProj : Projective (𝟙_ (FDRep k G)) :=
    (PaperLib.CategoryTheory.projective_unit_iff_injective_unit (C := FDRep k G)).mpr hInj
  have _ : Epi (regularAugmentation k G) := epi_regularAugmentation
  obtain ⟨s, hs⟩ := hProj.factors (𝟙 (𝟙_ (FDRep k G))) (regularAugmentation k G)
  exact not_isSplitEpi_regularAugmentation_of_natCard_eq_zero hcard (IsSplitEpi.mk' ⟨s, hs⟩)

/-- **Characteristic-divisibility converse of Maschke's theorem in `FDRep k G`**: if `k` has
characteristic `p` dividing `Nat.card G`, then `FDRep k G` is not a finite semisimple abelian
category. -/
theorem not_isFiniteSemisimpleCategory_of_charP_dvd {p : ℕ} [CharP k p]
    (hp : p ∣ Nat.card G) : ¬ TauCeti.IsFiniteSemisimpleCategory (FDRep k G) :=
  not_isFiniteSemisimpleCategory_of_natCard_eq_zero ((CharP.cast_eq_zero_iff k p _).mpr hp)

/-- **Exact Maschke criterion for finite semisimplicity of `FDRep k G`**: for any finite group `G`
and field `k`, `FDRep k G` is a finite semisimple abelian category if and only if
`(Nat.card G : k) ≠ 0`. -/
@[simp, grind =]
theorem isFiniteSemisimpleCategory_iff :
    TauCeti.IsFiniteSemisimpleCategory (FDRep k G) ↔ (Nat.card G : k) ≠ 0 :=
  ⟨fun h h0 ↦ not_isFiniteSemisimpleCategory_of_natCard_eq_zero h0 h,
    fun hne ↦ by have _ : NeZero (Nat.card G : k) := ⟨hne⟩; infer_instance⟩

end GeneralModularConverse

/-- The augmentation morphism `𝔽₂[C₂] ⟶ 𝟙` in `FDRep (ZMod 2) (Multiplicative (ZMod 2))` from the
left regular representation onto the monoidal unit, summing the standard basis coordinates. -/
noncomputable def augmentationZModTwo :
    FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) ⟶
      𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))) where
  hom := FGModuleCat.ofHom (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 2)).sumCoords
  comm g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact TauCeti.sumCoords_basis_ofMulAction (ZMod 2)
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) g v

/-- Explicit unfolding equation for `FDRep.augmentationZModTwo`. -/
theorem augmentationZModTwo_def :
    augmentationZModTwo.hom =
      FGModuleCat.ofHom (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 2)).sumCoords :=
  (rfl)

/-- The underlying `ModuleCat` morphism of `FDRep.augmentationZModTwo` is the standard-basis
coordinate sum. -/
@[simp]
theorem augmentationZModTwo_hom_hom :
    augmentationZModTwo.hom.hom =
      ModuleCat.ofHom (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 2)).sumCoords :=
  (rfl)

/-- The regular augmentation morphism `FDRep.augmentationZModTwo` in modular characteristic `2` is
an epimorphism in `FDRep (ZMod 2) (Multiplicative (ZMod 2))`. -/
theorem epi_augmentationZModTwo : Epi augmentationZModTwo := by
  have hsurj : Function.Surjective augmentationZModTwo.hom.hom.hom :=
    (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 2)).sumCoords_surjective
  have hEpiMod : Epi ((forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map
      augmentationZModTwo.hom) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hEpiFG : Epi augmentationZModTwo.hom :=
    (forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).epi_of_epi_map hEpiMod
  exact (Action.forget (FGModuleCat (ZMod 2)) (Multiplicative (ZMod 2))).epi_of_epi_map hEpiFG

/-- **Modular non-splitting of the augmentation surjection**: in characteristic `2`, the
augmentation epimorphism `𝔽₂[C₂] ↠ 𝟙` in `FDRep (ZMod 2) (Multiplicative (ZMod 2))` does not
split, because every `C₂`-invariant element of `𝔽₂[C₂]` has equal coordinates and hence coordinate
sum `0` in `ZMod 2`. -/
theorem not_isSplitEpi_augmentationZModTwo : ¬ IsSplitEpi augmentationZModTwo := by
  intro hSplit
  let C₂ := Multiplicative (ZMod 2)
  let s := section_ augmentationZModTwo
  let v : MonoidAlgebra (ZMod 2) C₂ := s.hom.hom.hom (1 : ZMod 2)
  let g0 : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
  have hfix : Representation.leftRegular (ZMod 2) C₂ g0 v = v :=
    (congrArg (fun t : (𝟙_ (FDRep (ZMod 2) C₂)).V ⟶ _ ↦ t.hom.hom (1 : ZMod 2)) (s.comm g0)).symm
  have hcoord : v.coeff (Multiplicative.ofAdd 1) = v.coeff (Multiplicative.ofAdd 0) := by
    have h1 := congrArg (fun f : MonoidAlgebra (ZMod 2) C₂ ↦ f.coeff (Multiplicative.ofAdd 1)) hfix
    rw [Representation.coeff_ofMulAction] at h1
    have hsmul : g0⁻¹ • (Multiplicative.ofAdd 1 : C₂) = Multiplicative.ofAdd 0 := by decide
    exact (hsmul ▸ h1).symm
  have hsum1 : (MonoidAlgebra.basis C₂ (ZMod 2)).sumCoords v = 1 :=
    congrArg (fun φ : 𝟙_ (FDRep (ZMod 2) C₂) ⟶ 𝟙_ (FDRep (ZMod 2) C₂) ↦ φ.hom.hom.hom (1 : ZMod 2))
      (IsSplitEpi.id augmentationZModTwo)
  have hsum0 : (MonoidAlgebra.basis C₂ (ZMod 2)).sumCoords v = 0 := by
    rw [Module.Basis.coe_sumCoords_of_fintype]
    have huniv : (Finset.univ : Finset C₂) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} := by decide
    rw [huniv, Finset.sum_pair (by decide), LinearMap.add_apply, Module.Basis.coord_apply,
      Module.Basis.coord_apply, MonoidAlgebra.basis_repr, hcoord]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (v.coeff (Multiplicative.ofAdd 0)) with
      ha | ha <;>
      · rw [ha]; decide
  exact one_ne_zero (hsum1.symm.trans hsum0)

/-- In modular characteristic `2`, not every epimorphism in
`FDRep (ZMod 2) (Multiplicative (ZMod 2))` splits. -/
theorem not_splitEpiCategory_zmod_two :
    ¬ SplitEpiCategory (FDRep (ZMod 2) (Multiplicative (ZMod 2))) := by
  intro h
  have := epi_augmentationZModTwo
  exact not_isSplitEpi_augmentationZModTwo
    (@SplitEpiCategory.isSplitEpi_of_epi _ _ h _ _ augmentationZModTwo inferInstance)

/-- In modular characteristic `2`, not every monomorphism in
`FDRep (ZMod 2) (Multiplicative (ZMod 2))` splits. -/
theorem not_splitMonoCategory_zmod_two :
    ¬ SplitMonoCategory (FDRep (ZMod 2) (Multiplicative (ZMod 2))) := by
  intro h
  refine PaperLib.CategoryTheory.not_injective_unit_fdRep_zmod_two ?_
  exact (TauCeti.injective_iff_forall_isSplitMono _).mpr fun _ f _ ↦
    @SplitMonoCategory.isSplitMono_of_mono _ _ h _ _ f inferInstance

/-- **Modular failure of finite semisimplicity**: when `p = 2` divides `|C₂| = 2`, the category
`FDRep (ZMod 2) (Multiplicative (ZMod 2))` is not a finite semisimple abelian category. -/
theorem not_isFiniteSemisimpleCategory_zmod_two :
    ¬ TauCeti.IsFiniteSemisimpleCategory (FDRep (ZMod 2) (Multiplicative (ZMod 2))) := by
  intro h
  exact PaperLib.CategoryTheory.not_injective_unit_fdRep_zmod_two
    (@TauCeti.IsFiniteSemisimpleCategory.injective _ _ _ h _)

/-- **Characteristic-zero positive witness**: over `ℚ`, where `|C₂| = 2 ≠ 0`, the category
`FDRep ℚ (Multiplicative (ZMod 2))` is a finite semisimple abelian category (with nontrivial unit
endomorphism algebra). -/
theorem isFiniteSemisimpleCategory_rat_zmod_two :
    TauCeti.IsFiniteSemisimpleCategory (FDRep ℚ (Multiplicative (ZMod 2))) := by
  have : NeZero (Nat.card (Multiplicative (ZMod 2)) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  infer_instance

end ModularSharpness

/-! ### Simplicity of the monoidal unit and Frobenius–Perron dimensions -/

/-- For any field `k` and monoid `M`, the monoidal unit `𝟙_ (FDRep k M)` (the one-dimensional
trivial representation on `k`) is a simple object of `FDRep k M`. -/
instance instSimpleTensorUnit (k : Type u) (M : Type v) [Field k] [Monoid M] :
    Simple (𝟙_ (FDRep k M)) := by
  rw [FDRep.simple_iff_isIrreducible]
  change (Representation.trivial k M k).IsIrreducible
  exact Representation.isIrreducible_trivial_self

section FrobeniusPerron

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

omit [Finite G] in
/-- Over an algebraically closed field `k` in which `Nat.card G ≠ 0`, the Frobenius–Perron
character of the fusion category `FDRep k G` coincides with the virtual-dimension homomorphism
`TauCeti.repRingRank k G` cast into `ℝ`. -/
theorem frobeniusPerronChar_eq_repRingRank :
    TauCeti.SplitK0.frobeniusPerronChar.{max u v} k (FDRep k G) =
      (Int.castRingHom ℝ).comp (TauCeti.repRingRank k G) := by
  symm
  apply TauCeti.SplitK0.eq_frobeniusPerronChar k
  intro S
  rw [TauCeti.SplitK0.simpleBasis_apply, RingHom.comp_apply, TauCeti.repRingRank_of, map_natCast]
  exact Nat.cast_nonneg _

omit [Finite G] in
/-- In the fusion category `FDRep k G` over an algebraically closed field `k` with
`Nat.card G ≠ 0`, the Frobenius–Perron dimension of every object `V` equals its vector-space
dimension `Module.finrank k V`. -/
@[simp]
theorem frobeniusPerronDim_eq_finrank (V : FDRep k G) :
    TauCeti.frobeniusPerronDim.{max u v} k V = (Module.finrank k V : ℝ) := by
  rw [← TauCeti.SplitK0.frobeniusPerronChar_of, frobeniusPerronChar_eq_repRingRank,
    RingHom.comp_apply, TauCeti.repRingRank_of, map_natCast]

/-- In the fusion category `FDRep k G` over an algebraically closed field `k` with
`Nat.card G ≠ 0`, the Frobenius–Perron global dimension equals `(Nat.card G : ℝ)`. -/
@[simp]
theorem frobeniusPerronGlobalDim_eq_card
    [Fintype (TauCeti.SimpleClasses (FDRep k G))] :
    TauCeti.frobeniusPerronGlobalDim.{max u v} k (FDRep k G) = (Nat.card G : ℝ) := by
  rw [TauCeti.frobeniusPerronGlobalDim_def]
  simp_rw [frobeniusPerronDim_eq_finrank]
  exact_mod_cast sum_finrank_sq_simpleClasses (k := k) (G := G)

end FrobeniusPerron

/-! ### Quantum dimensions, characteristic-zero instances, and complex pseudo-unitarity -/

section PivotalDimensions

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Under the standard spherical structure on `FDRep k G`, the categorical left dimension of `V` is
scalar multiplication by `(Module.finrank k V : k)` on the monoidal unit. -/
@[simp]
theorem leftDim_eq_finrank_smul (V : FDRep k G) :
    TauCeti.leftDim V = (Module.finrank k V : k) • 𝟙 (𝟙_ (FDRep k G)) := by
  rw [← TauCeti.quantumDim_eq_leftDim, FDRep.quantumDim_eq_smul]

/-- Under the standard spherical structure on `FDRep k G`, the categorical right dimension of `V`
is scalar multiplication by `(Module.finrank k V : k)` on the monoidal unit. -/
@[simp]
theorem rightDim_eq_finrank_smul (V : FDRep k G) :
    TauCeti.rightDim V = (Module.finrank k V : k) • 𝟙 (𝟙_ (FDRep k G)) := by
  rw [← TauCeti.quantumDim_eq_rightDim, FDRep.quantumDim_eq_smul]

end PivotalDimensions

section CharZeroSemisimple

variable {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Finite G]

/-- Over any field `k` of characteristic zero, `FDRep k G` for a finite group `G` is automatically
a finite semisimple abelian category without needing an explicit `[NeZero (Nat.card G : k)]`
binder. -/
noncomputable instance instIsFiniteSemisimpleCategoryOfCharZero :
    TauCeti.IsFiniteSemisimpleCategory (FDRep k G) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  infer_instance

/-- Over any field `k` of characteristic zero, `TauCeti.SimpleClasses (FDRep k G)` for a finite
group `G` is automatically finite. -/
instance instFiniteSimpleClassesOfCharZero :
    Finite (TauCeti.SimpleClasses (FDRep k G)) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  infer_instance

end CharZeroSemisimple

section ComplexPseudoUnitary

variable {G : Type v} [Group G] [Finite G]

/-- Over `ℂ`, the categorical left dimension of any `V : FDRep ℂ G` equals
`(TauCeti.frobeniusPerronDim ℂ V : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G))`. -/
theorem leftDim_complex_eq_frobeniusPerronDim_smul (V : FDRep ℂ G) :
    TauCeti.leftDim V = (TauCeti.frobeniusPerronDim.{v} ℂ V : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G)) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [leftDim_eq_finrank_smul, frobeniusPerronDim_eq_finrank]
  simp

/-- Over `ℂ`, the categorical right dimension of any `V : FDRep ℂ G` equals
`(TauCeti.frobeniusPerronDim ℂ V : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G))`. -/
theorem rightDim_complex_eq_frobeniusPerronDim_smul (V : FDRep ℂ G) :
    TauCeti.rightDim V = (TauCeti.frobeniusPerronDim.{v} ℂ V : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G)) := by
  rw [← TauCeti.leftDim_eq_rightDim, leftDim_complex_eq_frobeniusPerronDim_smul]

/-- Equipped with its standard spherical structure, the complex fusion category `FDRep ℂ G` of a
finite group `G` is pseudo-unitary. -/
instance instIsPseudoUnitaryComplex [Fintype (TauCeti.SimpleClasses (FDRep ℂ G))] :
    TauCeti.IsPseudoUnitary.{v} (FDRep ℂ G) :=
  TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦
    leftDim_complex_eq_frobeniusPerronDim_smul X

/-- Over `ℂ`, the categorical global dimension of `FDRep ℂ G` under its standard spherical
pivotal structure equals `(Nat.card G : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G))`. -/
@[simp]
theorem globalDim_complex [Fintype (TauCeti.SimpleClasses (FDRep ℂ G))] :
    TauCeti.globalDim (FDRep ℂ G) = (Nat.card G : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G)) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [TauCeti.IsPseudoUnitary.globalDim_eq.{v}, frobeniusPerronGlobalDim_eq_card]
  simp

/-- Any pivotal structure on `FDRep ℂ G` whose left dimensions on simple objects coincide with
their Frobenius–Perron dimensions equals the standard spherical pivotal structure. -/
theorem eq_standardPivotal_of_leftDim_eq_frobeniusPerronDim
    (P : TauCeti.PivotalCategory (FDRep ℂ G))
    (hP : ∀ (X : FDRep ℂ G) [Simple X],
      @TauCeti.leftDim (FDRep ℂ G) _ _ _ P X =
        (TauCeti.frobeniusPerronDim.{v} ℂ X : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G))) :
    P = TauCeti.symmetricPivotalCategory :=
  TauCeti.PivotalCategory.eq_of_leftDim_eq_frobeniusPerronDim.{v} hP fun X _ ↦
    leftDim_complex_eq_frobeniusPerronDim_smul X

end ComplexPseudoUnitary

end FDRep

end
