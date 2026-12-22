module

public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Analysis.CStarAlgebra.RealRankZero
public import PaperLib.Analysis.KasparovAssembly.KKGroup
public import PaperLib.Analysis.OperatorAlgebraClassification.BottPeriodicity
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import PaperLib.Analysis.VonNeumannAlgebra.EndomorphismSector
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import Mathlib.Topology.Algebra.StarSubalgebra

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# $K_0$-Liftability, Purely Infinite $C^*$-Algebras, Cuntz Algebras, and Spatial Tensor Products
This module builds the (under standard Lean axioms) infrastructure for Pasnicu–Rørdam's
characterization of real rank
zero in purely infinite $C^*$-algebras and spatial tensor products with $\mathcal{O}_2$ and
$\mathcal{O}_\infty$:
1. **$K_0$-liftability (`CStarAlgebra.IsK0Liftable`)**: proves the six-term-sequence criterion
   `NonUnitalK0.surjective_map_iff_k1_injective`, defines `IsK0Liftable A` with a 3-way TFAE
   (`isK0Liftable_tfae`), $*$-isomorphism invariance, simple $C^*$-algebra results, and positive
   ($\mathbb{C}$, $\mathrm{M}_k(\mathbb{C})$, $\mathbb{C} \times \mathbb{C}$) and negative
   ($C([0, 1], \mathbb{C})$) witnesses.
2. **Non-simple purely infinite $C^*$-algebras (`CStarAlgebra.closedIdealSpan`,
   `CStarAlgebra.IsPurelyInfinite`, Kirchberg–Rørdam 2000)**: proves $*$-isomorphism invariance,
   quotient permanence (`IsPurelyInfinite.quotient`), exact agreement with `IsPurelyInfiniteSimple`
   for simple $C^*$-algebras, and negative witnesses ($\mathbb{C}$, $\mathrm{M}_k(\mathbb{C})$,
   $C(\mathbb{T}, \mathbb{C})$).
3. **Cuntz algebras and spatial $C^*$-tensor products (`IsCuntzOInftyGeneratorSeq`,
   `IsCuntzOInftyAlgebra`, `CuntzO2`, `CuntzOInfty`, `SpatialTensorProduct`)**: constructs concrete
   separable nontrivial unital models `CuntzO2.{u}` and `CuntzOInfty.{u}` in `Type u` on
   $\ell^2(\mathbb{N}, \mathbb{C})$, constructs `SpatialTensorProduct A B`, and proves
   unconditionally that it satisfies `PaperLib.IsSpatialCStarTensorProduct A B`.
## Main declarations
- `CStarAlgebra.NonUnitalK0.surjective_map_iff_k1_injective`, `CStarAlgebra.IsK0Liftable`,
  `CStarAlgebra.isK0Liftable_tfae`, `StarAlgEquiv.isK0Liftable_iff`,
  `CStarAlgebra.isK0Liftable_of_isSimpleCStarAlgebra`,
  `CStarAlgebra.hasTopologicalDimensionZero_of_isSimpleCStarAlgebra`,
  `CStarAlgebra.isK0Liftable_complex`, `CStarAlgebra.isK0Liftable_cstarMatrix`,
  `CStarAlgebra.isK0Liftable_complex_prod`,
  `CStarAlgebra.not_isK0Liftable_continuousMap_unitInterval`.
- `CStarAlgebra.closedIdealSpan`, `CStarAlgebra.IsPurelyInfinite`,
  `StarAlgEquiv.isPurelyInfinite_iff`, `CStarAlgebra.IsPurelyInfinite.quotient`,
  `CStarAlgebra.isPurelyInfinite_iff_isPurelyInfiniteSimple_of_isSimple`,
  `CStarAlgebra.not_isPurelyInfinite_complex`, `CStarAlgebra.not_isPurelyInfinite_cstarMatrix`,
  `CStarAlgebra.not_isPurelyInfinite_continuousMap_circle`.
- `CStarAlgebra.IsCuntzOInftyGeneratorSeq`, `CStarAlgebra.isCuntzOInftyGeneratorSeq_evenOddPow`,
  `CStarAlgebra.IsCuntzOInftyAlgebra`, `StarAlgEquiv.isCuntzOInftyAlgebra_iff`,
  `CStarAlgebra.CuntzO2`, `CStarAlgebra.CuntzOInfty`, `CStarAlgebra.SpatialTensorProduct`,
  `CStarAlgebra.SpatialTensorProduct.tmul`,
  `CStarAlgebra.isSpatialCStarTensorProduct_spatialTensorProduct`,
  `CStarAlgebra.isSpatialCStarTensorProduct_complex_left`.

## References

* Alexander Frei, Azin Shahiri, *The tilted CHSH games: an operator algebraic classification*,
  arXiv:2302.08475 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct Topology
open TopologicalSpace

namespace CStarAlgebra

universe u

private lemma isClosed_bot_ideal {A : Type*} [NonUnitalCStarAlgebra A] :
    IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
  convert isClosed_singleton (x := (0 : A)); exact Set.ext fun _ ↦ TwoSidedIdeal.mem_bot A

private lemma isClosed_top_ideal {A : Type*} [NonUnitalCStarAlgebra A] :
    IsClosed ((⊤ : TwoSidedIdeal A) : Set A) := by
  convert isClosed_univ (X := A); exact Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

private lemma continuous_nonUnitalStarAlgHom {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) : Continuous φ :=
  LipschitzWith.continuous (K := 1) fun a b ↦ by
    simpa [edist_dist, dist_eq_norm, ← map_sub] using
      ENNReal.ofReal_le_ofReal (NonUnitalStarAlgHom.norm_apply_le φ (a - b))

private lemma mkStarAlgHom_eq_zero_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] {a : A} :
    TwoSidedIdeal.Quotient.mkStarAlgHom I a = 0 ↔ a ∈ I := by
  rw [← TwoSidedIdeal.mem_ker (TwoSidedIdeal.Quotient.mkStarAlgHom I),
    TwoSidedIdeal.Quotient.ker_mkStarAlgHom]

private lemma mkStarAlgHom_eq_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] {a b : A} :
    TwoSidedIdeal.Quotient.mkStarAlgHom I a = TwoSidedIdeal.Quotient.mkStarAlgHom I b ↔
      a - b ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mkStarAlgHom_eq_zero_iff]

/-! ### Section 1: Exactness Criterion and $K_0$-Liftability -/

section K0Liftable

private lemma subsingleton_nonUnitalK1_of_subsingleton {A : Type*} [NonUnitalCStarAlgebra A]
    [Subsingleton A] : Subsingleton (NonUnitalK1 A) := by
  let e : SuspCStar A ≃⋆ₐ[ℂ] ConeCStar A :=
    { toFun := fun f ↦ ⟨f.val, f.property.1⟩
      invFun := fun f ↦ ⟨f.val, f.property, Subsingleton.elim _ _⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have h0 (x : NonUnitalK1 A) : x = 0 := by
    apply (NonUnitalK1.suspEquiv A).injective
    rw [map_zero]
    have hid : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
        NonUnitalStarAlgHom.id ℂ (SuspCStar A) := by ext f t; rfl
    calc NonUnitalK1.suspEquiv A x
        = NonUnitalK0.map (NonUnitalStarAlgHom.id ℂ _) (NonUnitalK1.suspEquiv A x) := by simp
      _ = NonUnitalK0.map e.symm.toNonUnitalStarAlgHom
            (NonUnitalK0.map e.toNonUnitalStarAlgHom (NonUnitalK1.suspEquiv A x)) := by
          rw [← hid, NonUnitalK0.map_comp, AddMonoidHom.comp_apply]
      _ = 0 := by rw [NonUnitalK0.cone_eq_zero A (NonUnitalK0.map e.toNonUnitalStarAlgHom _),
          map_zero]
  exact ⟨fun x y ↦ by rw [h0 x, h0 y]⟩

private lemma nonUnitalK1_map_injective_of_equiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    Function.Injective (NonUnitalK1.map e.toNonUnitalStarAlgHom) := by
  intro x y hxy
  have h1 := congrArg (NonUnitalK1.map e.symm.toNonUnitalStarAlgHom) hxy
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp] at h1
  have hid : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ A := by ext a; exact e.symm_apply_apply a
  simpa [hid] using h1

private lemma nonUnitalK1_map_surjective_of_equiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    Function.Surjective (NonUnitalK1.map e.toNonUnitalStarAlgHom) := by
  intro y
  refine ⟨NonUnitalK1.map e.symm.toNonUnitalStarAlgHom y, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp]
  have hid : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ B := by ext b; exact e.apply_symm_apply b
  simp [hid]

/-- **Six-term exactness criterion for $K_0$-lifting**: for any short exact sequence
$0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$ of complex $C^*$-algebras in `Type u`,
$K_0(q)$ is surjective if and only if $K_1(j)$ is injective. -/
theorem NonUnitalK0.surjective_map_iff_k1_injective {I E Q : Type u}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e : E, q e = 0 ↔ e ∈ Set.range j) :
    Function.Surjective (NonUnitalK0.map q) ↔ Function.Injective (NonUnitalK1.map j) := by
  have hjS : Function.Injective (SuspCStar.map j) := SuspCStar.map_injective hj
  have hqS : Function.Surjective (SuspCStar.map q) := SuspCStar.map_surjective hq
  have hexS : ∀ e : SuspCStar E, SuspCStar.map q e = 0 ↔ e ∈ Set.range (SuspCStar.map j) :=
    SuspCStar.exact hj hexact
  have hsurj_iff : Function.Surjective (NonUnitalK0.map q) ↔
      Function.Surjective (NonUnitalK1.map (SuspCStar.map q)) := by
    constructor
    · intro hsurj y
      obtain ⟨z, hz⟩ := hsurj (bottEquiv Q y)
      refine ⟨(bottEquiv E).symm z, (bottEquiv Q).injective ?_⟩
      rw [← bottEquiv_natural q, AddEquiv.apply_symm_apply, hz]
    · intro hsurj y
      obtain ⟨z, hz⟩ := hsurj ((bottEquiv Q).symm y)
      exact ⟨bottEquiv E z, by rw [bottEquiv_natural q, hz, AddEquiv.apply_symm_apply]⟩
  have hinj_iff : Function.Injective (NonUnitalK1.map j) ↔
      Function.Injective (NonUnitalK0.map (SuspCStar.map j)) := by
    constructor
    · intro hinj x₁ x₂ hx
      apply (NonUnitalK1.suspEquiv I).symm.injective
      apply hinj
      apply (NonUnitalK1.suspEquiv E).injective
      rw [← NonUnitalK1.suspEquiv_natural j, ← NonUnitalK1.suspEquiv_natural j,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hx]
    · intro hinj x₁ x₂ hx
      apply (NonUnitalK1.suspEquiv I).injective
      apply hinj
      rw [NonUnitalK1.suspEquiv_natural j, NonUnitalK1.suspEquiv_natural j, hx]
  rw [hsurj_iff, hinj_iff, injective_iff_map_eq_zero]
  constructor
  · intro hsurj x hx
    obtain ⟨y, rfl⟩ := (NonUnitalK0.ker_map_eq_range_indexMap hjS hqS hexS x).mp hx
    exact (NonUnitalK1.indexMap_ker_eq_range hjS hqS hexS y).mpr (hsurj y)
  · intro hinj y
    refine (NonUnitalK1.indexMap_ker_eq_range hjS hqS hexS y).mp ?_
    exact hinj _ ((NonUnitalK0.ker_map_eq_range_indexMap hjS hqS hexS _).mpr ⟨y, rfl⟩)

/-- A complex $C^*$-algebra `A` is **$K_0$-liftable** if for every pair of norm-closed two-sided
ideals $I \le J$ of `A`, the quotient map $J \to J / (I \cap J)$ induces a surjection on $K_0$. -/
def IsK0Liftable (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (I J : TwoSidedIdeal A) [IsClosed (I : Set A)] [IsClosed (J : Set A)], I ≤ J →
    Function.Surjective
      (NonUnitalK0.map (TwoSidedIdeal.Quotient.mkStarAlgHom (I.comap J.starAlgHom)))

/-- Definitional equality for `CStarAlgebra.IsK0Liftable`. -/
theorem isK0Liftable_def (A : Type u) [NonUnitalCStarAlgebra A] :
    IsK0Liftable A =
      (∀ (I J : TwoSidedIdeal A) [IsClosed (I : Set A)] [IsClosed (J : Set A)], I ≤ J →
        Function.Surjective
          (NonUnitalK0.map (TwoSidedIdeal.Quotient.mkStarAlgHom (I.comap J.starAlgHom)))) := rfl

/-- Characterization of `CStarAlgebra.IsK0Liftable` by surjectivity of $K_0$ on subquotients. -/
@[simp, grind =]
theorem isK0Liftable_iff (A : Type u) [NonUnitalCStarAlgebra A] :
    IsK0Liftable A ↔
      ∀ (I J : TwoSidedIdeal A) [IsClosed (I : Set A)] [IsClosed (J : Set A)], I ≤ J →
        Function.Surjective
          (NonUnitalK0.map (TwoSidedIdeal.Quotient.mkStarAlgHom (I.comap J.starAlgHom))) :=
  Iff.rfl

private lemma ideal_subquotient_exact {A : Type u} [NonUnitalCStarAlgebra A]
    {I J : TwoSidedIdeal A} [hI : IsClosed (I : Set A)] [hJ : IsClosed (J : Set A)] (hIJ : I ≤ J) :
    Function.Injective (TwoSidedIdeal.inclusionStarAlgHom hIJ) ∧
      Function.Surjective (TwoSidedIdeal.Quotient.mkStarAlgHom (I.comap J.starAlgHom)) ∧
      ∀ x : J, TwoSidedIdeal.Quotient.mkStarAlgHom (I.comap J.starAlgHom) x = 0 ↔
        x ∈ Set.range (TwoSidedIdeal.inclusionStarAlgHom hIJ) := by
  refine ⟨fun x y h ↦ Subtype.ext (by
      have hval := congrArg Subtype.val h
      simpa [TwoSidedIdeal.coe_inclusionStarAlgHom_apply] using hval),
    TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _, fun x ↦ ?_⟩
  rw [mkStarAlgHom_eq_zero_iff, TwoSidedIdeal.mem_comap, TwoSidedIdeal.starAlgHom_apply]
  exact ⟨fun hxI ↦ ⟨⟨x.val, hxI⟩, Subtype.ext (TwoSidedIdeal.coe_inclusionStarAlgHom_apply hIJ _)⟩,
    by rintro ⟨y, rfl⟩; simp [TwoSidedIdeal.coe_inclusionStarAlgHom_apply]⟩

/-- **Three-way TFAE characterization of $K_0$-liftability**: for any complex $C^*$-algebra `A`,
the following are equivalent:
1. `IsK0Liftable A` ($K_0(J) \to K_0(J/I)$ is surjective for all closed ideals $I \le J$).
2. $K_1(I) \to K_1(J)$ is injective for all closed ideals $I \le J$.
3. $K_1(I) \to K_1(A)$ is injective for every closed ideal $I$ of `A`. -/
theorem isK0Liftable_tfae (A : Type u) [NonUnitalCStarAlgebra A] :
    List.TFAE [
      IsK0Liftable A,
      ∀ (I J : TwoSidedIdeal A) [IsClosed (I : Set A)] [IsClosed (J : Set A)] (hIJ : I ≤ J),
        Function.Injective (NonUnitalK1.map (TwoSidedIdeal.inclusionStarAlgHom hIJ)),
      ∀ (I : TwoSidedIdeal A) [IsClosed (I : Set A)],
        Function.Injective (NonUnitalK1.map I.starAlgHom)
    ] := by
  tfae_have 1 ↔ 2 := by
    refine forall_congr' fun I ↦ forall_congr' fun J ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ forall_congr' fun hIJ ↦ ?_
    obtain ⟨hj, hq, hex⟩ := ideal_subquotient_exact hIJ
    exact NonUnitalK0.surjective_map_iff_k1_injective hj hq hex
  tfae_have 2 → 3 := fun h I _ ↦ by
    have : IsClosed ((⊤ : TwoSidedIdeal A) : Set A) := isClosed_top_ideal
    have hinj := h I ⊤ le_top
    let eTop : (⊤ : TwoSidedIdeal A) ≃⋆ₐ[ℂ] A :=
      { toFun := Subtype.val, invFun := fun a ↦ ⟨a, trivial⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
    have hcomp : I.starAlgHom =
        eTop.toNonUnitalStarAlgHom.comp (TwoSidedIdeal.inclusionStarAlgHom (le_top : I ≤ ⊤)) := by
      ext x
      simp [eTop, TwoSidedIdeal.starAlgHom_apply, TwoSidedIdeal.coe_inclusionStarAlgHom_apply]
    rw [hcomp, NonUnitalK1.map_comp]
    exact (nonUnitalK1_map_injective_of_equiv eTop).comp hinj
  tfae_have 3 → 2 := fun h I J _ _ hIJ ↦ by
    have hcomp : I.starAlgHom = J.starAlgHom.comp (TwoSidedIdeal.inclusionStarAlgHom hIJ) := by
      ext x; simp [TwoSidedIdeal.starAlgHom_apply, TwoSidedIdeal.coe_inclusionStarAlgHom_apply]
    have hI_inj := h I
    rw [hcomp, NonUnitalK1.map_comp] at hI_inj
    exact Function.Injective.of_comp hI_inj
  tfae_finish

/-- `IsK0Liftable A` iff every closed ideal inclusion $I \hookrightarrow J$ is $K_1$-injective. -/
theorem isK0Liftable_iff_k1_injective_of_le (A : Type u) [NonUnitalCStarAlgebra A] :
    IsK0Liftable A ↔
      ∀ (I J : TwoSidedIdeal A) [IsClosed (I : Set A)] [IsClosed (J : Set A)] (hIJ : I ≤ J),
        Function.Injective (NonUnitalK1.map (TwoSidedIdeal.inclusionStarAlgHom hIJ)) :=
  (isK0Liftable_tfae A).out 1 2

/-- `IsK0Liftable A` iff every closed ideal inclusion $I \hookrightarrow A$ is $K_1$-injective. -/
theorem isK0Liftable_iff_forall_ideal_k1_injective (A : Type u) [NonUnitalCStarAlgebra A] :
    IsK0Liftable A ↔
      ∀ (I : TwoSidedIdeal A) [IsClosed (I : Set A)],
        Function.Injective (NonUnitalK1.map I.starAlgHom) :=
  (isK0Liftable_tfae A).out 1 3

private lemma isK0Liftable_of_equiv {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (hA : IsK0Liftable A) : IsK0Liftable B := by
  rw [isK0Liftable_iff_forall_ideal_k1_injective] at hA ⊢
  intro J hJ
  let I : TwoSidedIdeal A := J.comap e.toNonUnitalStarAlgHom
  have hI_closed : IsClosed (I : Set A) := by
    have hset : (I : Set A) = e ⁻¹' (J : Set B) :=
      Set.ext fun _ ↦ TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom
    rw [hset]; exact hJ.preimage (StarAlgEquiv.isometry e).continuous
  let eIJ : I ≃⋆ₐ[ℂ] J :=
    { toFun := fun x ↦ ⟨e x.val, (TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom).mp x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, (TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom).mpr
        (by simp [y.property])⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      map_star' := fun _ ↦ Subtype.ext (map_star e _) }
  have hcomm : J.starAlgHom.comp eIJ.toNonUnitalStarAlgHom =
      e.toNonUnitalStarAlgHom.comp I.starAlgHom := by
    ext x; simp [eIJ, TwoSidedIdeal.starAlgHom_apply]
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := nonUnitalK1_map_surjective_of_equiv eIJ y₁
  obtain ⟨x₂, rfl⟩ := nonUnitalK1_map_surjective_of_equiv eIJ y₂
  have hcomp : NonUnitalK1.map (e.toNonUnitalStarAlgHom.comp I.starAlgHom) x₁ =
      NonUnitalK1.map (e.toNonUnitalStarAlgHom.comp I.starAlgHom) x₂ := by
    rw [← hcomm, NonUnitalK1.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hy]
  rw [NonUnitalK1.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hcomp
  rw [hA I (nonUnitalK1_map_injective_of_equiv e hcomp)]

/-- $K_0$-liftability is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isK0Liftable_iff {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) : IsK0Liftable A ↔ IsK0Liftable B :=
  ⟨isK0Liftable_of_equiv e, isK0Liftable_of_equiv e.symm⟩

private lemma k1_map_top_injective {A : Type u} [NonUnitalCStarAlgebra A]
    [IsClosed ((⊤ : TwoSidedIdeal A) : Set A)] :
    Function.Injective (NonUnitalK1.map (⊤ : TwoSidedIdeal A).starAlgHom) := by
  let eTop : (⊤ : TwoSidedIdeal A) ≃⋆ₐ[ℂ] A :=
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, trivial⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have heq : (⊤ : TwoSidedIdeal A).starAlgHom = eTop.toNonUnitalStarAlgHom := by
    ext x; simp [eTop, TwoSidedIdeal.starAlgHom_apply]
  rw [heq]; exact nonUnitalK1_map_injective_of_equiv eTop

/-- Every simple $C^*$-algebra is $K_0$-liftable. -/
theorem isK0Liftable_of_isSimpleCStarAlgebra {A : Type u} [NonUnitalCStarAlgebra A]
    (hS : IsSimpleCStarAlgebra A) : IsK0Liftable A := by
  rw [isK0Liftable_iff_forall_ideal_k1_injective]
  intro I hI
  rcases hS.2 I hI with rfl | rfl
  · have : Subsingleton (⊥ : TwoSidedIdeal A) := ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.val = 0 := (TwoSidedIdeal.mem_bot A).mp x.property
      have hy : y.val = 0 := (TwoSidedIdeal.mem_bot A).mp y.property
      rw [hx, hy]⟩
    have := subsingleton_nonUnitalK1_of_subsingleton (A := (⊥ : TwoSidedIdeal A))
    exact Function.injective_of_subsingleton _
  · exact k1_map_top_injective

/-- Every simple $C^*$-algebra has topological dimension zero. -/
theorem hasTopologicalDimensionZero_of_isSimpleCStarAlgebra {A : Type u} [NonUnitalCStarAlgebra A]
    (hS : IsSimpleCStarAlgebra A) : HasTopologicalDimensionZero A := by
  have : Subsingleton (PrimIdealSpace A) := ⟨fun P Q ↦ PrimIdealSpace.ext <| by
    have hP : P.ideal = ⊥ :=
      (hS.2 P.ideal P.isPrimitive.isClosed).resolve_right P.isPrimitive.ne_top
    have hQ : Q.ideal = ⊥ :=
      (hS.2 Q.ideal Q.isPrimitive.isClosed).resolve_right Q.isPrimitive.ne_top
    rw [hP, hQ]⟩
  exact hasTopologicalDimensionZero_of_subsingleton_primIdealSpace

/-- $\mathbb{C}$ is $K_0$-liftable. -/
theorem isK0Liftable_complex : IsK0Liftable ℂ :=
  isK0Liftable_of_isSimpleCStarAlgebra isSimpleCStarAlgebra_complex

/-- Every matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ with $k \ge 1$ is $K_0$-liftable. -/
theorem isK0Liftable_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    IsK0Liftable (CStarMatrix (Fin k) (Fin k) ℂ) :=
  isK0Liftable_of_isSimpleCStarAlgebra (isSimpleCStarAlgebra_cstarMatrix hk)

/-- $\mathbb{C} \times \mathbb{C}$ is $K_0$-liftable. -/
theorem isK0Liftable_complex_prod : IsK0Liftable (ℂ × ℂ) := by
  rw [isK0Liftable_iff_forall_ideal_k1_injective]
  intro I _
  have hK1_C : Subsingleton (NonUnitalK1 ℂ) :=
    ⟨fun x y ↦ (NonUnitalK1.unitalEquiv ℂ).injective <| by
      rw [NonUnitalK1.k1Group_complex_eq_zero (NonUnitalK1.unitalEquiv ℂ x),
        NonUnitalK1.k1Group_complex_eq_zero (NonUnitalK1.unitalEquiv ℂ y)]⟩
  have hsub_of_equiv {D : Type} [NonUnitalCStarAlgebra D] (e : I ≃⋆ₐ[ℂ] D)
      [Subsingleton (NonUnitalK1 D)] : Subsingleton (NonUnitalK1 I) :=
    ⟨fun x y ↦ nonUnitalK1_map_injective_of_equiv e (Subsingleton.elim _ _)⟩
  by_cases h1 : ((1 : ℂ), (0 : ℂ)) ∈ I <;> by_cases h2 : ((0 : ℂ), (1 : ℂ)) ∈ I
  · have htop : I = ⊤ := TwoSidedIdeal.ext fun ⟨a, b⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      have heq : (a, b) = (a, (0 : ℂ)) * (1, 0) + ((0 : ℂ), b) * (0, 1) :=
        Prod.ext (by simp) (by simp)
      rw [heq]; exact I.add_mem (I.mul_mem_left _ _ h1) (I.mul_mem_left _ _ h2)⟩
    subst htop; exact k1_map_top_injective
  · have hmem : ∀ p : ℂ × ℂ, p ∈ I → p.2 = 0 := fun ⟨a, b⟩ hp ↦ by
      by_contra hb
      have hmul : ((0 : ℂ), b⁻¹) * (a, b) = (0, 1) := Prod.ext (zero_mul a) (inv_mul_cancel₀ hb)
      exact h2 (hmul ▸ I.mul_mem_left _ _ hp)
    let e1 : I ≃⋆ₐ[ℂ] ℂ :=
      { toFun := fun p ↦ p.val.1
        invFun := fun a ↦ ⟨(a, 0), by
          have : (a, (0 : ℂ)) = (a, 0) * (1, 0) := Prod.ext (by simp) (by simp)
          rw [this]; exact I.mul_mem_left _ _ h1⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (hmem p.val p.property).symm)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
    have := hsub_of_equiv e1; exact Function.injective_of_subsingleton _
  · have hmem : ∀ p : ℂ × ℂ, p ∈ I → p.1 = 0 := fun ⟨a, b⟩ hp ↦ by
      by_contra ha
      have hmul : (a⁻¹, (0 : ℂ)) * (a, b) = (1, 0) := Prod.ext (inv_mul_cancel₀ ha) (zero_mul b)
      exact h1 (hmul ▸ I.mul_mem_left _ _ hp)
    let e2 : I ≃⋆ₐ[ℂ] ℂ :=
      { toFun := fun p ↦ p.val.2
        invFun := fun b ↦ ⟨(0, b), by
          have : ((0 : ℂ), b) = (0, b) * (0, 1) := Prod.ext (by simp) (by simp)
          rw [this]; exact I.mul_mem_left _ _ h2⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (hmem p.val p.property).symm rfl)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
    have := hsub_of_equiv e2; exact Function.injective_of_subsingleton _
  · have hsubI : Subsingleton I := ⟨fun x y ↦ Subtype.ext <| by
      have hzero (p : ℂ × ℂ) (hp : p ∈ I) : p = 0 := Prod.ext
        (by by_contra ha
            have hmul : (p.1⁻¹, (0 : ℂ)) * p = (1, 0) := Prod.ext (inv_mul_cancel₀ ha) (zero_mul _)
            exact h1 (hmul ▸ I.mul_mem_left _ _ hp))
        (by by_contra hb
            have hmul : ((0 : ℂ), p.2⁻¹) * p = (0, 1) := Prod.ext (zero_mul _) (inv_mul_cancel₀ hb)
            exact h2 (hmul ▸ I.mul_mem_left _ _ hp))
      rw [hzero x.val x.property, hzero y.val y.property]⟩
    have := subsingleton_nonUnitalK1_of_subsingleton (A := I)
    exact Function.injective_of_subsingleton _

/-- $C([0, 1], \mathbb{C})$ is not $K_0$-liftable: its closed ideal $S\mathbb{C} = \{f : f(0) =
f(1) = 0\}$ has nontrivial $K_1(S\mathbb{C}) \simeq K_0(\mathbb{C}) \ne 0$ while
$K_1(C([0, 1], \mathbb{C})) = 0$. -/
theorem not_isK0Liftable_continuousMap_unitInterval :
    ¬ IsK0Liftable C(unitInterval, ℂ) := by
  rw [isK0Liftable_iff_forall_ideal_k1_injective]
  intro hlift
  let ev0 : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] ℂ :=
    (ContinuousMap.evalStarAlgHom ℂ ℂ (0 : unitInterval)).toNonUnitalStarAlgHom
  let ev1 : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] ℂ :=
    (ContinuousMap.evalStarAlgHom ℂ ℂ (1 : unitInterval)).toNonUnitalStarAlgHom
  let I : TwoSidedIdeal C(unitInterval, ℂ) := TwoSidedIdeal.ker ev0 ⊓ TwoSidedIdeal.ker ev1
  have hI_closed : IsClosed (I : Set C(unitInterval, ℂ)) :=
    (NonUnitalStarAlgHom.isClosed_ker ev0).inter (NonUnitalStarAlgHom.isClosed_ker ev1)
  have hK1_C : Subsingleton (NonUnitalK1 ℂ) :=
    ⟨fun x y ↦ (NonUnitalK1.unitalEquiv ℂ).injective
      (by rw [NonUnitalK1.k1Group_complex_eq_zero (NonUnitalK1.unitalEquiv ℂ x),
        NonUnitalK1.k1Group_complex_eq_zero (NonUnitalK1.unitalEquiv ℂ y)])⟩
  have hmul_le1 (t s : unitInterval) : (t : ℝ) * (s : ℝ) ≤ 1 :=
    (mul_le_of_le_one_right t.property.1 s.property.2).trans t.property.2
  have hK1_int : Subsingleton (NonUnitalK1 C(unitInterval, ℂ)) := by
    let H : unitInterval → (C(unitInterval, ℂ) →⋆ₙₐ[ℂ] C(unitInterval, ℂ)) := fun t ↦
      { toFun := fun f ↦
          ⟨fun s ↦ f ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.property.1 s.property.1, hmul_le1 t s⟩,
            f.continuous.comp ((continuous_const.mul continuous_subtypeVal).subtype_mk _)⟩
        map_zero' := by ext s; rfl
        map_add' := fun _ _ ↦ by ext s; rfl
        map_mul' := fun _ _ ↦ by ext s; rfl
        map_smul' := fun _ _ ↦ by ext s; rfl
        map_star' := fun _ ↦ by ext s; rfl }
    have hH_cont (f : C(unitInterval, ℂ)) : Continuous (fun t : unitInterval ↦ H t f) := by
      rw [Metric.continuous_iff]; intro t ε hε
      have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun t' ht' ↦ (ContinuousMap.dist_lt_iff hε).mpr fun s ↦ ?_⟩
      have hdist : dist
          (⟨(t' : ℝ) * (s : ℝ), mul_nonneg t'.property.1 s.property.1, hmul_le1 t' s⟩ :
              unitInterval)
          ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.property.1 s.property.1, hmul_le1 t s⟩ < δ := by
        change |(t' : ℝ) * (s : ℝ) - (t : ℝ) * (s : ℝ)| < δ
        rw [← sub_mul, abs_mul, abs_of_nonneg s.property.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) s.property.2).trans_lt ht'
      exact (hδ_uc hdist).trans (half_lt_self hε)
    have hH01 : NonUnitalK1.map (H 0) = NonUnitalK1.map (H 1) :=
      NonUnitalK1.map_eq_of_homotopy hH_cont
    have hH1 : H 1 = NonUnitalStarAlgHom.id ℂ C(unitInterval, ℂ) := by
      ext f s; exact congrArg f (Subtype.ext (one_mul (s : ℝ)))
    let constMap : ℂ →⋆ₙₐ[ℂ] C(unitInterval, ℂ) :=
      { toFun := fun c ↦ ContinuousMap.const unitInterval c
        map_zero' := by ext s; rfl, map_add' := fun _ _ ↦ by ext s; rfl,
        map_mul' := fun _ _ ↦ by ext s; rfl, map_smul' := fun _ _ ↦ by ext s; rfl,
        map_star' := fun _ ↦ by ext s; rfl }
    have hH0 : H 0 = constMap.comp ev0 := by
      ext f s; exact congrArg f (Subtype.ext (zero_mul (s : ℝ)))
    refine ⟨fun x y ↦ ?_⟩
    calc x = NonUnitalK1.map (H 1) x := by rw [hH1, NonUnitalK1.map_id]; rfl
      _ = NonUnitalK1.map (H 0) x := by rw [← hH01]
      _ = NonUnitalK1.map constMap (NonUnitalK1.map ev0 x) := by
          rw [hH0, NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
      _ = NonUnitalK1.map constMap (NonUnitalK1.map ev0 y) := by
          rw [Subsingleton.elim (NonUnitalK1.map ev0 x) _]
      _ = NonUnitalK1.map (H 0) y := by rw [hH0, NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
      _ = NonUnitalK1.map (H 1) y := by rw [hH01]
      _ = y := by rw [hH1, NonUnitalK1.map_id]; rfl
  let eSusp : SuspCStar ℂ ≃⋆ₐ[ℂ] I :=
    { toFun := fun f ↦ ⟨f.val, ⟨f.property.1, f.property.2⟩⟩
      invFun := fun f ↦ ⟨f.val, f.property.1, f.property.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hntS : Nontrivial (NonUnitalK1 (SuspCStar ℂ)) :=
    (bottEquiv ℂ).toEquiv.nontrivial_congr.mpr nontrivial_nonUnitalK0_complex
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (NonUnitalK1 (SuspCStar ℂ))
  have hinj := (hlift I).comp (nonUnitalK1_map_injective_of_equiv eSusp)
  exact hxy (hinj (Subsingleton.elim _ _))

end K0Liftable

/-! ### Section 2: Closed Ideal Span and Non-Simple Purely Infinite $C^*$-Algebras -/

section PurelyInfinite

/-- The closed two-sided ideal generated by a subset `S` of a complex $C^*$-algebra `A`. -/
def closedIdealSpan {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) : TwoSidedIdeal A :=
  sInf {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ S ⊆ (I : Set A)}

/-- Definitional equality for `CStarAlgebra.closedIdealSpan`. -/
theorem closedIdealSpan_def {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) :
    closedIdealSpan S = sInf {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ S ⊆ (I : Set A)} := rfl

/-- `closedIdealSpan S` is always norm-closed. -/
instance isClosed_closedIdealSpan {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) :
    IsClosed (closedIdealSpan S : Set A) := by
  have hcoe : (closedIdealSpan S : Set A) =
      ⋂ I ∈ {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ S ⊆ (I : Set A)}, (I : Set A) := by
    ext a; simp [closedIdealSpan, TwoSidedIdeal.mem_sInf]
  rw [hcoe]; exact isClosed_biInter fun _ hI ↦ hI.1

/-- Every element of `S` belongs to `closedIdealSpan S`. -/
theorem subset_closedIdealSpan {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) :
    S ⊆ (closedIdealSpan S : Set A) := fun _ ha ↦ by
  rw [SetLike.mem_coe, closedIdealSpan_def, TwoSidedIdeal.mem_sInf]
  exact fun _ hI ↦ hI.2 ha

/-- `closedIdealSpan S` is the least closed two-sided ideal containing `S`. -/
theorem closedIdealSpan_le_iff {A : Type*} [NonUnitalCStarAlgebra A] {S : Set A}
    {I : TwoSidedIdeal A} [hI : IsClosed (I : Set A)] :
    closedIdealSpan S ≤ I ↔ S ⊆ (I : Set A) :=
  ⟨fun h ↦ (subset_closedIdealSpan S).trans h, fun hS ↦ sInf_le ⟨hI, hS⟩⟩

/-- Every element `a` lies in `closedIdealSpan {a}`. -/
@[simp]
theorem mem_closedIdealSpan_singleton_self {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    a ∈ closedIdealSpan {a} :=
  subset_closedIdealSpan {a} (Set.mem_singleton a)

/-- `closedIdealSpan {0} = ⊥`. -/
@[simp]
theorem closedIdealSpan_singleton_zero {A : Type*} [NonUnitalCStarAlgebra A] :
    closedIdealSpan ({(0 : A)} : Set A) = ⊥ := by
  have : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := isClosed_bot_ideal
  exact le_antisymm (closedIdealSpan_le_iff.mpr fun _ hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact (⊥ : TwoSidedIdeal A).zero_mem) bot_le

/-- A (possibly non-simple, non-unital) ordered complex $C^*$-algebra `A` is **purely infinite**
(Kirchberg–Rørdam 2000) if it has no nonzero abelian quotients and whenever $0 \le a, b \in A$
satisfy $a \in \overline{AbA}$ (`closedIdealSpan {b}`), we have $a \precsim_{\mathrm{Cu}} b$. -/
def IsPurelyInfinite (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] : Prop :=
  (∀ (I : TwoSidedIdeal A) [IsClosed (I : Set A)], I ≠ ⊤ → ∃ x y : A ⧸ I, x * y ≠ y * x) ∧
    (∀ a b : A, 0 ≤ a → 0 ≤ b → a ∈ closedIdealSpan {b} → CuntzSubequiv a b)

/-- Definitional equality for `CStarAlgebra.IsPurelyInfinite`. -/
theorem isPurelyInfinite_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] :
    IsPurelyInfinite A =
      ((∀ (I : TwoSidedIdeal A) [IsClosed (I : Set A)], I ≠ ⊤ → ∃ x y : A ⧸ I, x * y ≠ y * x) ∧
        (∀ a b : A, 0 ≤ a → 0 ≤ b → a ∈ closedIdealSpan {b} → CuntzSubequiv a b)) := rfl

/-- Characterization of `CStarAlgebra.IsPurelyInfinite` by noncommutativity of nonzero quotients
and ideal-generated Cuntz domination. -/
@[simp, grind =]
theorem isPurelyInfinite_iff (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] :
    IsPurelyInfinite A ↔
      (∀ (I : TwoSidedIdeal A) [IsClosed (I : Set A)], I ≠ ⊤ → ∃ x y : A ⧸ I, x * y ≠ y * x) ∧
        (∀ a b : A, 0 ≤ a → 0 ≤ b → a ∈ closedIdealSpan {b} → CuntzSubequiv a b) := Iff.rfl

private lemma isPurelyInfinite_of_equiv {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsPurelyInfinite A) : IsPurelyInfinite B := by
  refine ⟨fun J hJ hJtop ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · let I : TwoSidedIdeal A := J.comap e.toNonUnitalStarAlgHom
    have hI_closed : IsClosed (I : Set A) := by
      have hset : (I : Set A) = e ⁻¹' (J : Set B) :=
        Set.ext fun _ ↦ TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom
      rw [hset]; exact hJ.preimage (StarAlgEquiv.isometry e).continuous
    have hItop : I ≠ ⊤ := fun htop ↦ hJtop <| TwoSidedIdeal.ext fun b ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      have hmem : e.symm b ∈ I := by rw [htop]; trivial
      simpa [I, TwoSidedIdeal.mem_comap] using hmem⟩
    obtain ⟨x, y, hxy⟩ := hA.1 I hItop
    let πI := TwoSidedIdeal.Quotient.mkStarAlgHom I
    let πJ := TwoSidedIdeal.Quotient.mkStarAlgHom J
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I x
    obtain ⟨c, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I y
    refine ⟨πJ (e a), πJ (e c), fun hcomm ↦ hxy ?_⟩
    rw [← map_mul πJ, ← map_mul πJ, mkStarAlgHom_eq_iff, ← map_mul e, ← map_mul e, ← map_sub e]
      at hcomm
    rw [← map_mul πI, ← map_mul πI, mkStarAlgHom_eq_iff]
    exact (TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom).mpr hcomm
  · have hmap_nonneg {x : B} (hx : 0 ≤ x) : 0 ≤ e.symm x := by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      rw [map_mul, map_star]; exact star_mul_self_nonneg (e.symm y)
    have hmem : e.symm a ∈ closedIdealSpan {e.symm b} := by
      let K : TwoSidedIdeal B := (closedIdealSpan {e.symm b}).comap e.symm.toNonUnitalStarAlgHom
      have hK_closed : IsClosed (K : Set B) := by
        have hset : (K : Set B) = e.symm ⁻¹' (closedIdealSpan {e.symm b} : Set A) :=
          Set.ext fun _ ↦ TwoSidedIdeal.mem_comap e.symm.toNonUnitalStarAlgHom
        rw [hset]; exact (isClosed_closedIdealSpan _).preimage
          (StarAlgEquiv.isometry e.symm).continuous
      have hle : closedIdealSpan {b} ≤ K := closedIdealSpan_le_iff.mpr fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact (TwoSidedIdeal.mem_comap _).mpr
          (mem_closedIdealSpan_singleton_self _)
      exact (TwoSidedIdeal.mem_comap _).mp (hle hab)
    simpa using (hA.2 (e.symm a) (e.symm b) (hmap_nonneg ha) (hmap_nonneg hb) hmem).map
      e.toNonUnitalStarAlgHom

/-- Pure infiniteness is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isPurelyInfinite_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    IsPurelyInfinite A ↔ IsPurelyInfinite B :=
  ⟨isPurelyInfinite_of_equiv e, isPurelyInfinite_of_equiv e.symm⟩

/-- Quotients of purely infinite $C^*$-algebras by closed two-sided ideals are purely infinite. -/
theorem IsPurelyInfinite.quotient {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsPurelyInfinite A) (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder (A ⧸ I)
    IsPurelyInfinite (A ⧸ I) := by
  let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder (A ⧸ I)
  let _ : StarOrderedRing (A ⧸ I) := CStarAlgebra.spectralOrderedRing (A ⧸ I)
  let π : A →⋆ₙₐ[ℂ] A ⧸ I := TwoSidedIdeal.Quotient.mkStarAlgHom I
  refine ⟨fun K hK hKtop ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
  · let J : TwoSidedIdeal A := K.comap π
    have hJ_closed : IsClosed (J : Set A) := by
      have hset : (J : Set A) = π ⁻¹' (K : Set (A ⧸ I)) :=
        Set.ext fun _ ↦ TwoSidedIdeal.mem_comap π
      rw [hset]; exact hK.preimage (continuous_nonUnitalStarAlgHom π)
    have hJtop : J ≠ ⊤ := fun htop ↦ hKtop <| TwoSidedIdeal.ext fun q ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I q
      have haJ : a ∈ J := by rw [htop]; trivial
      exact (TwoSidedIdeal.mem_comap π).mp haJ⟩
    obtain ⟨u, v, huv⟩ := hA.1 J hJtop
    let πJ := TwoSidedIdeal.Quotient.mkStarAlgHom J
    let πK := TwoSidedIdeal.Quotient.mkStarAlgHom K
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J u
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J v
    refine ⟨πK (π a), πK (π b), fun hcomm ↦ huv ?_⟩
    rw [← map_mul πK, ← map_mul πK, mkStarAlgHom_eq_iff, ← map_mul π, ← map_mul π, ← map_sub π]
      at hcomm
    rw [← map_mul πJ, ← map_mul πJ, mkStarAlgHom_eq_iff]
    exact (TwoSidedIdeal.mem_comap π).mpr hcomm
  · obtain ⟨a, ha_nn, hπa, -⟩ := TwoSidedIdeal.Quotient.exists_nonneg_lift_norm_eq (I := I) hx
    obtain ⟨b, hb_nn, hπb, -⟩ := TwoSidedIdeal.Quotient.exists_nonneg_lift_norm_eq (I := I) hy
    let Jb : TwoSidedIdeal A := closedIdealSpan {b} ⊔ I
    have hJb_closed : IsClosed (Jb : Set A) := TwoSidedIdeal.isClosed_sup (closedIdealSpan {b}) I
    have hmem_Jb : a ∈ Jb := by
      let fJb : (A ⧸ I) →⋆ₙₐ[ℂ] (A ⧸ Jb) :=
        TwoSidedIdeal.Quotient.factorStarAlgHom (le_sup_right : I ≤ Jb)
      let K : TwoSidedIdeal (A ⧸ I) := TwoSidedIdeal.ker fJb
      have hK_closed : IsClosed (K : Set (A ⧸ I)) := NonUnitalStarAlgHom.isClosed_ker fJb
      have hmemK (c : A) : π c ∈ K ↔ c ∈ Jb := by
        rw [TwoSidedIdeal.mem_ker, ← NonUnitalStarAlgHom.comp_apply,
          TwoSidedIdeal.Quotient.factorStarAlgHom_comp_mkStarAlgHom]
        exact mkStarAlgHom_eq_zero_iff Jb
      have hyK : y ∈ K := by
        rw [← hπb]; exact (hmemK b).mpr (le_sup_left (a := closedIdealSpan {b})
          (mem_closedIdealSpan_singleton_self b))
      have hxK : x ∈ K := (closedIdealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr hyK)) hxy
      rw [← hπa] at hxK
      exact (hmemK a).mp hxK
    obtain ⟨u, hu_span, v, hvI, huv⟩ :=
      (Set.ext_iff.mp (TwoSidedIdeal.coe_sup_eq (closedIdealSpan {b}) I) a).mp hmem_Jb
    let a' : A := star u * u
    have ha'_mem : a' ∈ closedIdealSpan {b} := (closedIdealSpan {b}).mul_mem_left (star u) u hu_span
    have ha'_nn : 0 ≤ a' := star_mul_self_nonneg u
    have hsub_u : CuntzSubequiv a' b := hA.2 a' b ha'_nn hb_nn ha'_mem
    have hsub_x : CuntzSubequiv (x * x) y := by
      have hπv : π v = 0 := (mkStarAlgHom_eq_zero_iff I).mpr hvI
      have hπu_eq : π u = x := by
        have := congrArg π huv; rw [map_add, hπv, add_zero] at this
        exact this.trans hπa
      have hπa' : π a' = x * x := by
        dsimp only [a']; rw [map_mul, map_star, hπu_eq, hx.isSelfAdjoint.star_eq]
      rw [← hπa', ← hπb]; exact hsub_u.map π
    exact (cuntzEquiv_mul_self hx).1.trans hsub_x

private lemma exists_character_of_commutant_eq_bot {U H : Type*} [NonUnitalCStarAlgebra U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (ρ : U →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hUcomm : ∀ x y : U, x * y = y * x) (hbot : ρ.commutant = ⊥) :
    ∃ χ : U →⋆ₙₐ[ℂ] ℂ, ∀ x, ρ x = algebraMap ℂ (H →L[ℂ] H) (χ x) := by
  have hscal (x : U) : ∃ c : ℂ, ρ x = algebraMap ℂ (H →L[ℂ] H) c := by
    have hmem : ρ x ∈ ρ.commutant :=
      NonUnitalStarAlgHom.mem_commutant_iff.mpr fun y ↦ by rw [← map_mul, ← map_mul, hUcomm]
    rw [hbot, VonNeumannAlgebra.mem_bot] at hmem
    rcases hmem with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  choose χ hχ using hscal
  have hinj : Function.Injective (algebraMap ℂ (H →L[ℂ] H)) := fun c₁ c₂ h ↦ by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
    have h1 := DFunLike.congr_fun h ξ
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] at h1
    exact smul_left_injective ℂ hξ h1
  refine ⟨{
    toFun := χ
    map_zero' := hinj (by rw [← hχ, map_zero, map_zero])
    map_add' := fun x y ↦ hinj (by rw [← hχ, map_add, hχ, hχ, map_add])
    map_mul' := fun x y ↦ hinj (by rw [← hχ, map_mul, hχ, hχ, map_mul])
    map_smul' := fun c x ↦ hinj (by
      rw [← hχ, map_smul, hχ, MonoidHom.id_apply, smul_eq_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul])
    map_star' := fun x ↦ hinj (by
      rw [← hχ, map_star, hχ, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, star_smul, star_one]) }, hχ⟩

/-- For a simple ordered $C^*$-algebra `A`, `IsPurelyInfinite A` coincides with
`IsPurelyInfiniteSimple A`. -/
theorem isPurelyInfinite_iff_isPurelyInfiniteSimple_of_isSimple {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hS : IsSimpleCStarAlgebra A) :
    IsPurelyInfinite A ↔ IsPurelyInfiniteSimple A := by
  have hbot_closed : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := isClosed_bot_ideal
  constructor
  · intro hPI
    refine ⟨hS, ⟨fun e ↦ ?_⟩, fun a b ha ha0 hb ↦ ?_⟩
    · have hbot_ne_top : (⊥ : TwoSidedIdeal A) ≠ ⊤ := fun h ↦ by
        obtain ⟨x, hx⟩ := @exists_ne A hS.1 0
        have hmem : x ∈ (⊥ : TwoSidedIdeal A) := by rw [h]; trivial
        exact hx ((TwoSidedIdeal.mem_bot A).mp hmem)
      obtain ⟨x, y, hxy⟩ := hPI.1 ⊥ hbot_ne_top
      obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (⊥ : TwoSidedIdeal A) x
      obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (⊥ : TwoSidedIdeal A) y
      apply hxy
      have hab : a * b = b * a := e.injective (by rw [map_mul, map_mul, mul_comm])
      rw [← map_mul, ← map_mul, hab]
    · have hne : closedIdealSpan {a} ≠ ⊥ := fun h ↦ ha0 <| (TwoSidedIdeal.mem_bot A).mp
        (h ▸ mem_closedIdealSpan_singleton_self a)
      have htop : closedIdealSpan {a} = ⊤ :=
        (hS.2 (closedIdealSpan {a}) (isClosed_closedIdealSpan {a})).resolve_left hne
      exact hPI.2 b a hb ha (by rw [htop]; trivial)
  · intro hPIS
    refine ⟨fun I hI hItop ↦ ?_, fun a b ha hb hab ↦ ?_⟩
    · have hIbot : I = ⊥ := (hS.2 I hI).resolve_right hItop
      subst hIbot
      by_contra hcomm; push Not at hcomm
      have hAcomm : ∀ a b : A, a * b = b * a := fun a b ↦ by
        let π := TwoSidedIdeal.Quotient.mkStarAlgHom (⊥ : TwoSidedIdeal A)
        have hq := hcomm (π a) (π b)
        rw [← map_mul, ← map_mul, mkStarAlgHom_eq_iff, TwoSidedIdeal.mem_bot] at hq
        exact sub_eq_zero.mp hq
      have hUcomm : ∀ x y : Unitization ℂ A, x * y = y * x := fun x y ↦ Unitization.ext
        (by simp [Unitization.fst_mul, mul_comm])
        (by simp [Unitization.snd_mul, hAcomm, add_comm])
      let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
      have : Nontrivial (Unitization ℂ A) := ⟨⟨0, 1, fun h ↦
        zero_ne_one (congrArg (fun v : Unitization ℂ A ↦ v.fst) h)⟩⟩
      obtain ⟨a₀, ha₀⟩ := @exists_ne A hS.1 0
      obtain ⟨φ, hφ_ext, hφ_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self
        (a₀ : Unitization ℂ A)
      have hπ_irr := (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ_ext.1).mp hφ_ext
      let ω := TauCeti.stateToPositiveLinearMap φ hφ_ext.1
      have hcomm_bot : ω.gnsNonUnitalStarAlgHom.commutant = ⊥ :=
        (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp hπ_irr).2
      have : Nontrivial ω.GNS :=
        (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hπ_irr).1
      obtain ⟨χU, hχU⟩ := exists_character_of_commutant_eq_bot
        ω.gnsNonUnitalStarAlgHom hUcomm hcomm_bot
      let inrH : A →⋆ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalStarAlgHom ℂ A
      let χ : A →⋆ₙₐ[ℂ] ℂ := χU.comp inrH
      have hχ_ne : χ (star a₀ * a₀) ≠ 0 := fun h0 ↦ by
        have hpi0 : ω.gnsNonUnitalStarAlgHom (inrH (star a₀ * a₀)) = 0 := by
          rw [hχU, show χU (inrH (star a₀ * a₀)) = 0 from h0, map_zero]
        have hval0 : φ (star (a₀ : Unitization ℂ A) * (a₀ : Unitization ℂ A)) = 0 := by
          have h2 : (star (a₀ : Unitization ℂ A) * (a₀ : Unitization ℂ A)) =
              inrH (star a₀ * a₀) := by
            change star (inrH a₀) * inrH a₀ = inrH (star a₀ * a₀); rw [map_mul, map_star]
          change ω (star (a₀ : Unitization ℂ A) * (a₀ : Unitization ℂ A)) = 0
          rw [h2, ← ω.inner_gnsVector_coe, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector,
            hpi0, zero_apply, inner_zero_right]
        rw [hφ_val] at hval0
        have : ‖(a₀ : Unitization ℂ A)‖ = 0 := by
          have hsq : ((‖(a₀ : Unitization ℂ A)‖ ^ 2 : ℝ) : ℂ) = 0 := by
            simpa [Complex.ofReal_pow] using hval0
          exact sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hsq)
        exact ha₀ (Unitization.inr_injective (R := ℂ) (norm_eq_zero.mp this))
      have hker_bot : TwoSidedIdeal.ker χ = ⊥ :=
        (hS.2 (TwoSidedIdeal.ker χ) (NonUnitalStarAlgHom.isClosed_ker χ)).resolve_right fun htop ↦
          hχ_ne ((TwoSidedIdeal.mem_ker χ).mp (by rw [htop]; trivial))
      have hχ_inj : Function.Injective χ := fun a b hab ↦ by
        have hmem : a - b ∈ TwoSidedIdeal.ker χ :=
          (TwoSidedIdeal.mem_ker χ).mpr (by rw [map_sub, hab, sub_self])
        rw [hker_bot, TwoSidedIdeal.mem_bot] at hmem
        exact sub_eq_zero.mp hmem
      have hχ_surj : Function.Surjective χ := fun z ↦
        ⟨(z * (χ (star a₀ * a₀))⁻¹) • (star a₀ * a₀), by
          rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hχ_ne, mul_one]⟩
      let eC : A ≃⋆ₐ[ℂ] ℂ :=
        { Equiv.ofBijective χ ⟨hχ_inj, hχ_surj⟩ with
          map_mul' := map_mul χ, map_add' := map_add χ,
          map_smul' := map_smul χ, map_star' := map_star χ }
      exact hPIS.2.1.false eC
    · by_cases hb0 : b = 0
      · subst hb0
        rw [closedIdealSpan_singleton_zero, TwoSidedIdeal.mem_bot] at hab
        subst hab; exact CuntzSubequiv.refl ha
      · exact hPIS.2.2 b a hb hb0 ha

/-- $\mathbb{C}$ is not purely infinite. -/
theorem not_isPurelyInfinite_complex : ¬ IsPurelyInfinite ℂ := fun h ↦
  not_isPurelyInfiniteSimple_complex
    ((isPurelyInfinite_iff_isPurelyInfiniteSimple_of_isSimple isSimpleCStarAlgebra_complex).mp h)

/-- No nonzero matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is purely infinite. -/
theorem not_isPurelyInfinite_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPurelyInfinite (CStarMatrix (Fin k) (Fin k) ℂ) := fun h ↦
  not_isPurelyInfiniteSimple_cstarMatrix k
    ((isPurelyInfinite_iff_isPurelyInfiniteSimple_of_isSimple
      (isSimpleCStarAlgebra_cstarMatrix hk)).mp h)

/-- $C(\mathbb{T}, \mathbb{C})$ is not purely infinite (it is commutative and nontrivial). -/
theorem not_isPurelyInfinite_continuousMap_circle : ¬ IsPurelyInfinite C(Circle, ℂ) := fun h ↦ by
  have : IsClosed ((⊥ : TwoSidedIdeal C(Circle, ℂ)) : Set C(Circle, ℂ)) := isClosed_bot_ideal
  have hne : (⊥ : TwoSidedIdeal C(Circle, ℂ)) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : C(Circle, ℂ)) ∈ (⊥ : TwoSidedIdeal C(Circle, ℂ)) := by rw [htop]; trivial
    exact one_ne_zero (congrArg (fun f : C(Circle, ℂ) ↦ f 1) ((TwoSidedIdeal.mem_bot _).mp h1))
  obtain ⟨x, y, hxy⟩ := h.1 ⊥ hne
  obtain ⟨f, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (⊥ : TwoSidedIdeal _) x
  obtain ⟨g, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (⊥ : TwoSidedIdeal _) y
  exact hxy (by rw [← map_mul, ← map_mul, mul_comm])

end PurelyInfinite

/-! ### Section 3: Cuntz Algebras $\mathcal{O}_2$, $\mathcal{O}_\infty$, and Spatial Tensors -/

section CuntzAndSpatialTensor

/-- A sequence `s : ℕ → A` in a unital $*$-ring `A` is a **Cuntz $\mathcal{O}_\infty$ generator
sequence** if it consists of pairwise orthogonal isometries: $s_n^* s_n = 1$ for all $n$ and
$s_m^* s_n = 0$ for all $m \ne n$. -/
def IsCuntzOInftyGeneratorSeq {A : Type*} [Ring A] [StarRing A] (s : ℕ → A) : Prop :=
  (∀ n : ℕ, star (s n) * s n = 1) ∧ (∀ m n : ℕ, m ≠ n → star (s m) * s n = 0)

/-- Definitional equality for `CStarAlgebra.IsCuntzOInftyGeneratorSeq`. -/
theorem isCuntzOInftyGeneratorSeq_def {A : Type*} [Ring A] [StarRing A] (s : ℕ → A) :
    IsCuntzOInftyGeneratorSeq s =
      ((∀ n : ℕ, star (s n) * s n = 1) ∧ (∀ m n : ℕ, m ≠ n → star (s m) * s n = 0)) := rfl

/-- Characterization of `CStarAlgebra.IsCuntzOInftyGeneratorSeq`. -/
@[simp, grind =]
theorem isCuntzOInftyGeneratorSeq_iff {A : Type*} [Ring A] [StarRing A] {s : ℕ → A} :
    IsCuntzOInftyGeneratorSeq s ↔
      (∀ n : ℕ, star (s n) * s n = 1) ∧ (∀ m n : ℕ, m ≠ n → star (s m) * s n = 0) := Iff.rfl

/-- Concrete `[Nontrivial]` Cuntz $\mathcal{O}_\infty$ generator sequence on
$\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$: $s_k = S_0^k S_1$ where $(S_0, S_1) =
(\mathrm{evenShift}, \mathrm{oddShift})$. -/
theorem isCuntzOInftyGeneratorSeq_evenOddPow :
    IsCuntzOInftyGeneratorSeq (fun k : ℕ ↦ lp.evenShift ^ k * lp.oddShift) := by
  have hC := isCuntzO2GeneratorPair_evenShift_oddShift
  obtain ⟨_, h10⟩ := hC.star_mul_eq_zero
  have hpow_iso : ∀ k : ℕ, star (lp.evenShift ^ k) * lp.evenShift ^ k = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc star (lp.evenShift ^ (k + 1)) * lp.evenShift ^ (k + 1)
          = star lp.evenShift * (star (lp.evenShift ^ k) * lp.evenShift ^ k) * lp.evenShift := by
            rw [pow_succ, star_mul]; simp only [mul_assoc]
        _ = 1 := by rw [ih, mul_one, hC.1]
  have hpow_lt : ∀ {m n : ℕ}, m < n →
      star (lp.evenShift ^ m * lp.oddShift) * (lp.evenShift ^ n * lp.oddShift) = 0 := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    calc star (lp.evenShift ^ m * lp.oddShift) * (lp.evenShift ^ (m + d + 1) * lp.oddShift)
        = star lp.oddShift * ((star (lp.evenShift ^ m) * lp.evenShift ^ m) *
            (lp.evenShift * lp.evenShift ^ d)) * lp.oddShift := by
          rw [star_mul, add_assoc, pow_add, pow_succ']; simp only [mul_assoc]
      _ = (star lp.oddShift * lp.evenShift) * lp.evenShift ^ d * lp.oddShift := by
          rw [hpow_iso m, one_mul]; simp only [mul_assoc]
      _ = 0 := by rw [h10, zero_mul, zero_mul]
  refine ⟨fun k ↦ ?_, fun m n hmn ↦ ?_⟩
  · calc star (lp.evenShift ^ k * lp.oddShift) * (lp.evenShift ^ k * lp.oddShift)
        = star lp.oddShift * (star (lp.evenShift ^ k) * lp.evenShift ^ k) * lp.oddShift := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hpow_iso k, mul_one, hC.2.1]
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hpow_lt hlt
    · simpa [star_mul, star_star, star_zero] using congrArg star (hpow_lt hgt)

/-- Canonical Kirchberg–Phillips characterization of the Cuntz algebra $\mathcal{O}_\infty$:
a unital Kirchberg algebra in the UCT bootstrap class $\mathcal{N}$ with
$(K_0(A), [1_A]_0) \simeq (\mathbb{Z}, 1)$ and $K_1(A) = 0$. -/
def IsCuntzOInftyAlgebra (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  IsKirchbergAlgebra A ∧ InBootstrapClass A ∧
    (∃ e : StarProjection.OrderedK0 A ≃+ ℤ, e (StarProjection.k0Unit A) = 1) ∧
    Subsingleton (K1Group A)

/-- Definitional equality for `CStarAlgebra.IsCuntzOInftyAlgebra`. -/
theorem isCuntzOInftyAlgebra_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsCuntzOInftyAlgebra A =
      (IsKirchbergAlgebra A ∧ InBootstrapClass A ∧
        (∃ e : StarProjection.OrderedK0 A ≃+ ℤ, e (StarProjection.k0Unit A) = 1) ∧
        Subsingleton (K1Group A)) := rfl

/-- Characterization of `CStarAlgebra.IsCuntzOInftyAlgebra`. -/
@[simp, grind =]
theorem isCuntzOInftyAlgebra_iff (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    IsCuntzOInftyAlgebra A ↔
      IsKirchbergAlgebra A ∧ InBootstrapClass A ∧
        (∃ e : StarProjection.OrderedK0 A ≃+ ℤ, e (StarProjection.k0Unit A) = 1) ∧
        Subsingleton (K1Group A) := Iff.rfl

/-- Being a Cuntz $\mathcal{O}_\infty$ algebra is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isCuntzOInftyAlgebra_iff.{v} {A B : Type v} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) : IsCuntzOInftyAlgebra A ↔ IsCuntzOInftyAlgebra B := by
  refine and_congr e.isKirchbergAlgebra_iff
    (and_congr ⟨InBootstrapClass.of_equiv e, InBootstrapClass.of_equiv e.symm⟩
      (and_congr ?_ (K1Group.congr e).toEquiv.subsingleton_congr))
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(StarProjection.OrderedK0.congrStarAlgEquiv e.symm).trans f, ?_⟩
    change f (StarProjection.OrderedK0.map e.symm.toStarAlgHom (StarProjection.k0Unit B)) = 1
    rw [StarProjection.OrderedK0.map_k0Unit, hf]
  · rintro ⟨f, hf⟩
    refine ⟨(StarProjection.OrderedK0.congrStarAlgEquiv e).trans f, ?_⟩
    change f (StarProjection.OrderedK0.map e.toStarAlgHom (StarProjection.k0Unit A)) = 1
    rw [StarProjection.OrderedK0.map_k0Unit, hf]

/-- $\mathbb{C}$ is not a Cuntz $\mathcal{O}_\infty$ algebra. -/
theorem not_isCuntzOInftyAlgebra_complex : ¬ IsCuntzOInftyAlgebra ℂ :=
  fun h ↦ not_isKirchbergAlgebra_complex h.1

/-- No matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ is a Cuntz $\mathcal{O}_\infty$ algebra. -/
theorem not_isCuntzOInftyAlgebra_cstarMatrix (k : ℕ) :
    ¬ IsCuntzOInftyAlgebra (CStarMatrix (Fin k) (Fin k) ℂ) :=
  fun h ↦ not_isKirchbergAlgebra_cstarMatrix k h.1

/-- No Cuntz $\mathcal{O}_2$ algebra is a Cuntz $\mathcal{O}_\infty$ algebra
($K_0(\mathcal{O}_2) = 0$ whereas $K_0(\mathcal{O}_\infty) \simeq \mathbb{Z}$). -/
theorem not_isCuntzOInftyAlgebra_of_isCuntzO2Algebra {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hO2 : IsCuntzO2Algebra A) : ¬ IsCuntzOInftyAlgebra A := by
  rintro ⟨-, -, ⟨e, he⟩, -⟩
  have hsub : Subsingleton (StarProjection.OrderedK0 A) := hO2.2.2.1
  have h0 : StarProjection.k0Unit A = 0 := Subsingleton.elim _ _
  rw [h0, map_zero] at he
  exact zero_ne_one he

private def wordLayer {A : Type*} [Monoid A] (G : Set A) : ℕ → Set A
  | 0 => {1}
  | n + 1 => {x : A | ∃ a ∈ G, ∃ b ∈ wordLayer G n, x = a * b}

private def sumLayer {A : Type*} [AddMonoid A] (W : Set A) : ℕ → Set A
  | 0 => {0}
  | n + 1 => {x : A | ∃ w ∈ W, ∃ y ∈ sumLayer W n, x = w + y}

private lemma separableSpace_adjoin_topologicalClosure {A : Type*} [CStarAlgebra A]
    {S : Set A} (hS : S.Countable) :
    SeparableSpace (StarAlgebra.adjoin ℂ S).topologicalClosure := by
  let Q : Set ℂ := Set.range fun p : ℚ × ℚ ↦ ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I
  have hQ_count : Q.Countable := Set.countable_range _
  have hQ_dense : Dense Q := by
    rw [Metric.dense_iff]
    intro z r hr
    obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_dist_lt z.re (show 0 < r / 2 by positivity)
    obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_dist_lt z.im (show 0 < r / 2 by positivity)
    refine ⟨((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I, ?_, ⟨(q₁, q₂), rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I) - z =
        (((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have h1 : |(q₁ : ℝ) - z.re| < r / 2 := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hq₁
    have h2 : |(q₂ : ℝ) - z.im| < r / 2 := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hq₂
    rw [hsplit]
    calc ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < r / 2 + r / 2 := add_lt_add h1 h2
      _ = r := add_halves r
  let G : Set A := (algebraMap ℂ A '' Q) ∪ S ∪ (star '' S)
  have hG_count : G.Countable := ((hQ_count.image _).union hS).union (hS.image _)
  have hwords_count : ∀ n, (wordLayer G n).Countable := fun n ↦ by
    induction n with
    | zero => exact Set.countable_singleton 1
    | succ n ih =>
      exact ((hG_count.prod ih).image fun p : A × A ↦ p.1 * p.2).mono fun x hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  let W : Set A := ⋃ n : ℕ, wordLayer G n
  have hW_count : W.Countable := Set.countable_iUnion hwords_count
  let D : Set A := (AddSubmonoid.closure W : Set A)
  have hD_count : D.Countable := by
    have hsums_count : ∀ n, (sumLayer W n).Countable := fun n ↦ by
      induction n with
      | zero => exact Set.countable_singleton 0
      | succ n ih =>
        exact ((hW_count.prod ih).image fun p : A × A ↦ p.1 + p.2).mono fun x hx ↦ by
          obtain ⟨w, hw, y, hy, rfl⟩ := hx
          exact ⟨(w, y), ⟨hw, hy⟩, rfl⟩
    have hsub : D ⊆ ⋃ n : ℕ, sumLayer W n := fun x hx ↦ by
      refine AddSubmonoid.closure_induction
        (motive := fun x _ ↦ x ∈ ⋃ n : ℕ, sumLayer W n) ?_ ?_ ?_ hx
      · intro w hw; exact Set.mem_iUnion.mpr ⟨1, w, hw, 0, Set.mem_singleton 0, (add_zero w).symm⟩
      · exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 0⟩
      · intro a b ha_cl _ ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        clear ha_cl ha
        induction m generalizing a with
        | zero =>
          rw [Set.mem_singleton_iff.mp hm, zero_add]; exact Set.mem_iUnion.mpr ⟨n, hn⟩
        | succ m ihm =>
          obtain ⟨w, hw, y, hy, rfl⟩ := hm
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ihm y hy)
          exact Set.mem_iUnion.mpr ⟨k + 1, w, hw, y + b, hk, add_assoc w y b⟩
    exact (Set.countable_iUnion hsums_count).mono hsub
  have hG_sub : G ⊆ (StarAlgebra.adjoin ℂ S : Set A) := by
    rintro x ((⟨z, -, rfl⟩ | hxS) | ⟨s, hsS, rfl⟩)
    · exact algebraMap_mem _ z
    · exact StarAlgebra.subset_adjoin ℂ S hxS
    · exact star_mem (StarAlgebra.subset_adjoin ℂ S hsS)
  have hW_sub : W ⊆ (StarAlgebra.adjoin ℂ S : Set A) := Set.iUnion_subset fun n ↦ by
    induction n with
    | zero => intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact one_mem _
    | succ n ih => rintro x ⟨a, ha, b, hb, rfl⟩; exact mul_mem (hG_sub ha) (ih hb)
  have hD_sub : D ⊆ ((StarAlgebra.adjoin ℂ S).topologicalClosure : Set A) := fun x hx ↦
    AddSubmonoid.closure_induction
      (motive := fun x _ ↦ x ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure)
      (fun _ hw ↦ StarSubalgebra.le_topologicalClosure _ (hW_sub hw))
      (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb) hx
  have hW_mul : ∀ {x y : A}, x ∈ W → y ∈ W → x * y ∈ W := fun {x y} hx hy ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; clear hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    induction m generalizing x with
    | zero => rw [Set.mem_singleton_iff.mp hm, one_mul]; exact Set.mem_iUnion.mpr ⟨n, hn⟩
    | succ m ihm =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hm
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ihm hb)
      exact Set.mem_iUnion.mpr ⟨k + 1, a, ha, b * y, hk, mul_assoc a b y⟩
  have hG_star : ∀ {a : A}, a ∈ G → star a ∈ G := by
    rintro a ((⟨z, ⟨⟨q₁, q₂⟩, rfl⟩, rfl⟩ | haS) | ⟨s, hsS, rfl⟩)
    · left; left
      refine ⟨((q₁ : ℝ) : ℂ) + (((-q₂ : ℚ) : ℝ) : ℂ) * Complex.I, ⟨(q₁, -q₂), rfl⟩, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      congr 1; apply Complex.ext <;> simp
    · right; exact ⟨a, haS, rfl⟩
    · left; right; simpa using hsS
  have hW_star : ∀ {x : A}, x ∈ W → star x ∈ W := fun {x} hx ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; clear hx
    induction m generalizing x with
    | zero => rw [Set.mem_singleton_iff.mp hm, star_one]; exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    | succ m ihm =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hm
      rw [star_mul]
      exact hW_mul (ihm hb) (Set.mem_iUnion.mpr ⟨1, star a, hG_star ha, 1, rfl, (mul_one _).symm⟩)
  have hD_mul : ∀ {x y : A}, x ∈ D → y ∈ D → x * y ∈ D := fun {x y} hx hy ↦ by
    refine AddSubmonoid.closure_induction (motive := fun x _ ↦ x * y ∈ D) ?_ ?_ ?_ hx
    · intro w hw
      refine AddSubmonoid.closure_induction (motive := fun y _ ↦ w * y ∈ D) ?_ ?_ ?_ hy
      · intro v hv; exact AddSubmonoid.subset_closure (hW_mul hw hv)
      · rw [mul_zero]; exact zero_mem _
      · intro b₁ b₂ _ _ hb₁ hb₂; rw [mul_add]; exact add_mem hb₁ hb₂
    · rw [zero_mul]; exact zero_mem _
    · intro a₁ a₂ _ _ ha₁ ha₂; rw [add_mul]; exact add_mem ha₁ ha₂
  have hD_star : ∀ {x : A}, x ∈ D → star x ∈ D := fun hx ↦
    AddSubmonoid.closure_induction (motive := fun x _ ↦ star x ∈ D)
      (fun w hw ↦ AddSubmonoid.subset_closure (hW_star hw))
      (by rw [star_zero]; exact zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [star_add]; exact add_mem ha hb) hx
  let C : StarSubalgebra ℂ A :=
    { carrier := closure D
      mul_mem' := fun ha hb ↦ map_mem_closure₂ continuous_mul ha hb fun _ hx _ hy ↦ hD_mul hx hy
      one_mem' := subset_closure (AddSubmonoid.subset_closure (Set.mem_iUnion.mpr ⟨0, rfl⟩))
      add_mem' := fun ha hb ↦ map_mem_closure₂ continuous_add ha hb fun _ hx _ hy ↦ add_mem hx hy
      zero_mem' := subset_closure (zero_mem _)
      algebraMap_mem' := fun z ↦
        map_mem_closure (continuous_algebraMap ℂ A) (hQ_dense z) fun q hq ↦
          AddSubmonoid.subset_closure (Set.mem_iUnion.mpr
            ⟨1, algebraMap ℂ A q, Or.inl (Or.inl ⟨q, hq, rfl⟩), 1, rfl, (mul_one _).symm⟩)
      star_mem' := fun ha ↦ map_mem_closure continuous_star ha fun _ hx ↦ hD_star hx }
  have hle_C : (StarAlgebra.adjoin ℂ S).topologicalClosure ≤ C :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le fun s hs ↦ subset_closure (AddSubmonoid.subset_closure
        (Set.mem_iUnion.mpr ⟨1, s, Or.inl (Or.inr hs), 1, rfl, (mul_one _).symm⟩)))
      isClosed_closure
  refine ⟨⟨Subtype.val ⁻¹' D, hD_count.preimage Subtype.val_injective, ?_⟩⟩
  rw [Metric.dense_iff]
  intro ⟨a, ha⟩ r hr
  obtain ⟨d, hdD, hda⟩ := Metric.mem_closure_iff.mp (hle_C ha) r hr
  exact ⟨⟨d, hD_sub hdD⟩, by simpa [Subtype.dist_eq, dist_comm] using hda, hdD⟩

/-- The closed $*$-subalgebra of $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ generated by
`lp.evenShift` and `lp.oddShift`. -/
noncomputable def cuntzO2Subalgebra :
    StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  (StarAlgebra.adjoin ℂ ({lp.evenShift, lp.oddShift} :
    Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))).topologicalClosure

/-- The closed $*$-subalgebra of $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ generated by
`{lp.evenShift ^ k * lp.oddShift | k : ℕ}`. -/
noncomputable def cuntzOInftySubalgebra :
    StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  (StarAlgebra.adjoin ℂ
    (Set.range fun k : ℕ ↦ lp.evenShift ^ k * lp.oddShift)).topologicalClosure

instance : IsClosed
    (cuntzO2Subalgebra : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
  StarSubalgebra.isClosed_topologicalClosure _

instance : IsClosed
    (cuntzOInftySubalgebra : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Concrete operator-algebraic realization of the Cuntz algebra $\mathcal{O}_2$ as the
$C^*$-subalgebra of $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ generated by
`lp.evenShift` and `lp.oddShift`, universe-lifted to `Type u`. -/
def CuntzO2 : Type u := ULift.{u} cuntzO2Subalgebra

/-- Concrete operator-algebraic realization of the Cuntz algebra $\mathcal{O}_\infty$ as the
$C^*$-subalgebra of $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ generated by
`{lp.evenShift ^ k * lp.oddShift | k : ℕ}`, universe-lifted to `Type u`. -/
def CuntzOInfty : Type u := ULift.{u} cuntzOInftySubalgebra

noncomputable instance : CStarAlgebra CuntzO2.{u} :=
  inferInstanceAs (CStarAlgebra (ULift.{u} cuntzO2Subalgebra))

noncomputable instance : PartialOrder CuntzO2.{u} := CStarAlgebra.spectralOrder CuntzO2.{u}

instance : StarOrderedRing CuntzO2.{u} := CStarAlgebra.spectralOrderedRing CuntzO2.{u}

noncomputable instance : CStarAlgebra CuntzOInfty.{u} :=
  inferInstanceAs (CStarAlgebra (ULift.{u} cuntzOInftySubalgebra))

noncomputable instance : PartialOrder CuntzOInfty.{u} := CStarAlgebra.spectralOrder CuntzOInfty.{u}

instance : StarOrderedRing CuntzOInfty.{u} := CStarAlgebra.spectralOrderedRing CuntzOInfty.{u}

private lemma l2Op_zero_ne_one :
    (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ 1 := fun h ↦ by
  have h01 := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    T (lp.single 2 (0 : ℕ) (1 : ℂ)) 0) h
  simp at h01

private noncomputable def cuntzO2ToOp :
    CuntzO2.{u} →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  { toFun := fun x ↦ x.down.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }

private noncomputable def cuntzOInftyToOp :
    CuntzOInfty.{u} →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  { toFun := fun x ↦ x.down.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }

instance : Nontrivial CuntzO2.{u} :=
  ⟨⟨0, 1, fun h ↦ l2Op_zero_ne_one (by simpa [cuntzO2ToOp] using congrArg cuntzO2ToOp.{u} h)⟩⟩

instance : Nontrivial CuntzOInfty.{u} :=
  ⟨⟨0, 1, fun h ↦
    l2Op_zero_ne_one (by simpa [cuntzOInftyToOp] using congrArg cuntzOInftyToOp.{u} h)⟩⟩

instance : SeparableSpace CuntzO2.{u} := by
  have : SeparableSpace cuntzO2Subalgebra :=
    separableSpace_adjoin_topologicalClosure
      ((Set.countable_singleton _).union (Set.countable_singleton _))
  exact (ULift.up_surjective).denseRange.separableSpace
    (Isometry.continuous (f := (ULift.up : cuntzO2Subalgebra → CuntzO2.{u})) fun _ _ ↦ rfl)

instance : SeparableSpace CuntzOInfty.{u} := by
  have : SeparableSpace cuntzOInftySubalgebra :=
    separableSpace_adjoin_topologicalClosure (Set.countable_range _)
  exact (ULift.up_surjective).denseRange.separableSpace
    (Isometry.continuous (f := (ULift.up : cuntzOInftySubalgebra → CuntzOInfty.{u})) fun _ _ ↦ rfl)

/-- The first canonical generating isometry of `CuntzO2.{u}`. -/
noncomputable def CuntzO2.gen1 : CuntzO2.{u} :=
  ULift.up ⟨lp.evenShift, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩

/-- The second canonical generating isometry of `CuntzO2.{u}`. -/
noncomputable def CuntzO2.gen2 : CuntzO2.{u} :=
  ULift.up ⟨lp.oddShift, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩

/-- The canonical generators of `CuntzO2.{u}` satisfy the Cuntz $\mathcal{O}_2$ relations. -/
theorem CuntzO2.isCuntzO2GeneratorPair :
    IsCuntzO2GeneratorPair CuntzO2.gen1.{u} CuntzO2.gen2.{u} := by
  have h := isCuntzO2GeneratorPair_evenShift_oddShift
  have hinj : Function.Injective cuntzO2ToOp.{u} := fun _ _ hx ↦ ULift.ext (Subtype.ext hx)
  refine ⟨hinj ?_, hinj ?_, hinj ?_⟩
  · rw [map_mul, map_star, map_one]; exact h.1
  · rw [map_mul, map_star, map_one]; exact h.2.1
  · rw [map_add, map_mul, map_mul, map_star, map_star, map_one]; exact h.2.2

/-- The $k$-th canonical generating isometry of `CuntzOInfty.{u}`. -/
noncomputable def CuntzOInfty.gen (k : ℕ) : CuntzOInfty.{u} :=
  ULift.up ⟨lp.evenShift ^ k * lp.oddShift, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨k, rfl⟩)⟩

/-- The canonical generators of `CuntzOInfty.{u}` satisfy the Cuntz $\mathcal{O}_\infty$
relations. -/
theorem CuntzOInfty.isCuntzOInftyGeneratorSeq :
    IsCuntzOInftyGeneratorSeq CuntzOInfty.gen.{u} := by
  have h := isCuntzOInftyGeneratorSeq_evenOddPow
  have hinj : Function.Injective cuntzOInftyToOp.{u} := fun _ _ hx ↦ ULift.ext (Subtype.ext hx)
  refine ⟨fun n ↦ hinj ?_, fun m n hmn ↦ hinj ?_⟩
  · rw [map_mul, map_star, map_one]; exact h.1 n
  · rw [map_mul, map_star, map_zero]; exact h.2 m n hmn

/-! #### Concrete Spatial $C^*$-Tensor Product `SpatialTensorProduct A B` -/

/-- The canonical universal GNS Hilbert space associated to a (possibly non-unital) complex
$C^*$-algebra `A`, using its canonical spectral order. -/
def SpectralGNSSpace (A : Type u) [NonUnitalCStarAlgebra A] : Type u :=
  @UniversalGNSSpace A _ (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A)

noncomputable instance (A : Type u) [NonUnitalCStarAlgebra A] :
    NormedAddCommGroup (SpectralGNSSpace A) :=
  inferInstanceAs (NormedAddCommGroup
    (@UniversalGNSSpace A _ (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A)))

noncomputable instance (A : Type u) [NonUnitalCStarAlgebra A] :
    InnerProductSpace ℂ (SpectralGNSSpace A) :=
  inferInstanceAs (InnerProductSpace ℂ
    (@UniversalGNSSpace A _ (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A)))

instance (A : Type u) [NonUnitalCStarAlgebra A] : CompleteSpace (SpectralGNSSpace A) :=
  inferInstanceAs (CompleteSpace
    (@UniversalGNSSpace A _ (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A)))

/-- The canonical faithful universal GNS $*$-representation of `A` on `SpectralGNSSpace A`. -/
noncomputable def nonUnitalSpectralGNSRep (A : Type u) [NonUnitalCStarAlgebra A] :
    A →⋆ₙₐ[ℂ] (SpectralGNSSpace A →L[ℂ] SpectralGNSSpace A) :=
  @gelfandNaimarkRep A _ (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A)

/-- `nonUnitalSpectralGNSRep A` is injective. -/
theorem injective_spectralGNSRep (A : Type u) [NonUnitalCStarAlgebra A] :
    Function.Injective (nonUnitalSpectralGNSRep A) :=
  @injective_gelfandNaimarkRep A _ (CStarAlgebra.spectralOrder A) (spectralOrderedRing A)

/-- The Hilbert-space tensor product $\mathcal{H}_{\mathrm{univ}}(A) \widehat{\otimes}
\mathcal{H}_{\mathrm{univ}}(B)$ carrying the spatial tensor product of `A` and `B`. -/
abbrev SpatialHilbert (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] : Type u :=
  UniformSpace.Completion (SpectralGNSSpace A ⊗[ℂ] SpectralGNSSpace B)

/-- Continuous extension of a bounded operator on `E ⊗[ℂ] F` to the Hilbert-space completion
`UniformSpace.Completion (E ⊗[ℂ] F)`. -/
noncomputable def extendTensorOp {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :
    UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
  ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E ⊗[ℂ] F)).toLinearMap.comp
    T.toLinearMap).extendOfNorm
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E ⊗[ℂ] F)).toLinearMap

/-- Action of `extendTensorOp T` on elements of `E ⊗[ℂ] F`. -/
theorem extendTensorOp_coe {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) (x : E ⊗[ℂ] F) :
    extendTensorOp T (x : UniformSpace.Completion (E ⊗[ℂ] F)) =
      (T x : UniformSpace.Completion (E ⊗[ℂ] F)) := by
  dsimp only [extendTensorOp]
  exact LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe
    ⟨‖T‖, fun y ↦ by simpa using T.le_opNorm y⟩ x

/-- Two bounded operators on `UniformSpace.Completion (E ⊗[ℂ] F)` agreeing on all simple tensors
`ξ ⊗ₜ η` are equal. -/
theorem extendTensorOp_ext {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S T : UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F)}
    (h : ∀ (ξ : E) (η : F), S ((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) =
      T ((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F))) : S = T := by
  apply ContinuousLinearMap.ext
  intro ζ
  refine UniformSpace.Completion.induction_on ζ (isClosed_eq S.continuous T.continuous) fun x ↦ ?_
  refine TensorProduct.inductionOn x h ?_
  intro x₁ x₂ hx₁ hx₂
  rw [UniformSpace.Completion.coe_add, map_add, map_add, hx₁, hx₂]

/-- The elementary tensor operator $\pi_A(a) \otimes \pi_B(b)$ on `SpatialHilbert A B`. -/
noncomputable def spatialElemOp (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (a : A) (b : B) :
    SpatialHilbert A B →L[ℂ] SpatialHilbert A B :=
  extendTensorOp (TensorProduct.mapL (nonUnitalSpectralGNSRep A a) (nonUnitalSpectralGNSRep B b))

/-- Action of `spatialElemOp A B a b` on a simple tensor `ξ ⊗ₜ η`. -/
theorem spatialElemOp_tmul (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (a : A) (b : B)
    (ξ : SpectralGNSSpace A) (η : SpectralGNSSpace B) :
    spatialElemOp A B a b ((ξ ⊗ₜ[ℂ] η : _) : SpatialHilbert A B) =
      (((nonUnitalSpectralGNSRep A a ξ) ⊗ₜ[ℂ] (nonUnitalSpectralGNSRep B b η) : _) :
        SpatialHilbert A B) := by
  dsimp only [spatialElemOp]
  rw [extendTensorOp_coe, TensorProduct.mapL_tmul]

/-- Multiplicativity of elementary tensor operators. -/
theorem spatialElemOp_mul (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (a₁ a₂ : A) (b₁ b₂ : B) :
    spatialElemOp A B a₁ b₁ * spatialElemOp A B a₂ b₂ =
      spatialElemOp A B (a₁ * a₂) (b₁ * b₂) := by
  refine extendTensorOp_ext fun ξ η ↦ ?_
  simp only [mul_apply_eq_comp, spatialElemOp_tmul, map_mul]

/-- Adjoint of an elementary tensor operator. -/
theorem spatialElemOp_star (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (a : A) (b : B) :
    star (spatialElemOp A B a b) = spatialElemOp A B (star a) (star b) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun ζ₁ ↦ ext_inner_right ℂ fun ζ₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  refine UniformSpace.Completion.induction_on₂ ζ₁ ζ₂
    (isClosed_eq (Continuous.inner continuous_fst (by fun_prop))
      (Continuous.inner (by fun_prop) continuous_snd)) fun x y ↦ ?_
  refine TensorProduct.inductionOn x (fun ξ₁ η₁ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun ξ₂ η₂ ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · rw [spatialElemOp_tmul, spatialElemOp_tmul, UniformSpace.Completion.inner_coe,
        UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
        map_star, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left]
    · simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, hy₁, hy₂]
  · simp only [UniformSpace.Completion.coe_add, map_add, inner_add_left, hx₁, hx₂]

/-- The algebraic $*$-subalgebra spanned by elementary tensors `spatialElemOp A B a b`. -/
noncomputable def spatialTensorAlgSpan (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    NonUnitalStarSubalgebra ℂ (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :=
  let M : Submodule ℂ (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :=
    Submodule.span ℂ {T | ∃ (a : A) (b : B), T = spatialElemOp A B a b}
  { carrier := (M : Set _), add_mem' := M.add_mem, zero_mem' := M.zero_mem,
    smul_mem' := fun c _ hx ↦ M.smul_mem c hx
    mul_mem' := fun {x y} hx hy ↦ by
      refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ M) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a₁, b₁, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦ spatialElemOp A B a₁ b₁ * y ∈ M)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨a₂, b₂, rfl⟩
          rw [spatialElemOp_mul]; exact Submodule.subset_span ⟨a₁ * a₂, b₁ * b₂, rfl⟩
        · rw [mul_zero]; exact M.zero_mem
        · intro u v _ _ hu hv; rw [mul_add]; exact M.add_mem hu hv
        · intro c u _ hu; rw [mul_smul_comm]; exact M.smul_mem c hu
      · rw [zero_mul]; exact M.zero_mem
      · intro u v _ _ hu hv; rw [add_mul]; exact M.add_mem hu hv
      · intro c u _ hu; rw [smul_mul_assoc]; exact M.smul_mem c hu
    star_mem' := fun {x} hx ↦ by
      refine Submodule.span_induction (p := fun x _ ↦ star x ∈ M) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, b, rfl⟩
        rw [spatialElemOp_star]; exact Submodule.subset_span ⟨star a, star b, rfl⟩
      · rw [star_zero]; exact M.zero_mem
      · intro u v _ _ hu hv; rw [star_add]; exact M.add_mem hu hv
      · intro c u _ hu; rw [star_smul]; exact M.smul_mem (star c) hu }

/-- Norm closure of `spatialTensorAlgSpan A B` in `SpatialHilbert A B →L[ℂ] SpatialHilbert A B`. -/
noncomputable def spatialTensorSubalgebra (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    NonUnitalStarSubalgebra ℂ (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :=
  (spatialTensorAlgSpan A B).topologicalClosure

instance isClosed_spatialTensorSubalgebra (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    IsClosed (spatialTensorSubalgebra A B : Set (SpatialHilbert A B →L[ℂ] SpatialHilbert A B)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- The concrete **minimal (spatial) $C^*$-tensor product** $A \otimes_{\min} B$ of two complex
$C^*$-algebras `A, B : Type u`, constructed in `Type u` on the Hilbert tensor product of their
universal GNS spaces. -/
def SpatialTensorProduct (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    Type u := spatialTensorSubalgebra A B

noncomputable instance (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    NonUnitalCStarAlgebra (SpatialTensorProduct A B) :=
  inferInstanceAs (NonUnitalCStarAlgebra (spatialTensorSubalgebra A B))

noncomputable instance (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    PartialOrder (SpatialTensorProduct A B) := CStarAlgebra.spectralOrder (SpatialTensorProduct A B)

instance (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    StarOrderedRing (SpatialTensorProduct A B) :=
  CStarAlgebra.spectralOrderedRing (SpatialTensorProduct A B)

/-- Extensionality for `SpatialTensorProduct A B`. -/
@[ext]
theorem SpatialTensorProduct.ext {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {x y : SpatialTensorProduct A B} (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- The canonical elementary tensor bilinear map
$\iota : A \to_{\mathbb{C}} B \to_{\mathbb{C}} A \otimes_{\min} B$. -/
noncomputable def SpatialTensorProduct.tmul (A B : Type u) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : A →ₗ[ℂ] B →ₗ[ℂ] SpatialTensorProduct A B where
  toFun a :=
    { toFun := fun b ↦ ⟨spatialElemOp A B a b,
        NonUnitalStarSubalgebra.le_topologicalClosure _ (Submodule.subset_span ⟨a, b, rfl⟩)⟩
      map_add' := fun b₁ b₂ ↦ SpatialTensorProduct.ext <| extendTensorOp_ext fun ξ η ↦ by
        change spatialElemOp A B a (b₁ + b₂) _ = (spatialElemOp A B a b₁ + spatialElemOp A B a b₂) _
        rw [spatialElemOp_tmul, add_apply, spatialElemOp_tmul, spatialElemOp_tmul, map_add,
          add_apply, TensorProduct.tmul_add, UniformSpace.Completion.coe_add]
      map_smul' := fun c b ↦ SpatialTensorProduct.ext <| extendTensorOp_ext fun ξ η ↦ by
        change spatialElemOp A B a (c • b) _ = (c • spatialElemOp A B a b) _
        rw [spatialElemOp_tmul, smul_apply, spatialElemOp_tmul, map_smul, smul_apply,
          TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul] }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦
    SpatialTensorProduct.ext <| extendTensorOp_ext fun ξ η ↦ by
      change spatialElemOp A B (a₁ + a₂) b _ = (spatialElemOp A B a₁ b + spatialElemOp A B a₂ b) _
      rw [spatialElemOp_tmul, add_apply, spatialElemOp_tmul, spatialElemOp_tmul, map_add,
        add_apply, TensorProduct.add_tmul, UniformSpace.Completion.coe_add]
  map_smul' c a := LinearMap.ext fun b ↦
    SpatialTensorProduct.ext <| extendTensorOp_ext fun ξ η ↦ by
      dsimp only [LinearMap.smul_apply, RingHom.id_apply]
      change spatialElemOp A B (c • a) b _ = (c • spatialElemOp A B a b) _
      rw [spatialElemOp_tmul, smul_apply, spatialElemOp_tmul, map_smul, smul_apply,
        ← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]

/-- **Under standard Lean axioms, existence of spatial $C^*$-tensor products**: for every pair of
complex
$C^*$-algebras `A, B : Type u`, `(SpatialTensorProduct A B, SpatialTensorProduct.tmul A B)`
satisfies `PaperLib.IsSpatialCStarTensorProduct A B`. -/
theorem isSpatialCStarTensorProduct_spatialTensorProduct (A B : Type u)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    PaperLib.IsSpatialCStarTensorProduct A B (SpatialTensorProduct A B)
      (SpatialTensorProduct.tmul A B) := by
  have hdense_T : Dense (Submodule.span ℂ
      {t : SpatialTensorProduct A B | ∃ (a : A) (b : B), t = SpatialTensorProduct.tmul A B a b} :
      Set (SpatialTensorProduct A B)) := by
    rw [Metric.dense_iff]
    intro ⟨T, hT⟩ ε hε
    have hTcl : T ∈ closure (spatialTensorAlgSpan A B : Set _) := hT
    obtain ⟨S, hS, hST⟩ := Metric.mem_closure_iff.mp hTcl ε hε
    refine ⟨⟨S, NonUnitalStarSubalgebra.le_topologicalClosure _ hS⟩,
      Metric.mem_ball.mpr (by change dist S T < ε; rw [dist_comm]; exact hST), ?_⟩
    have hmem : S ∈ Submodule.span ℂ {U | ∃ (a : A) (b : B), U = spatialElemOp A B a b} := hS
    refine Submodule.span_induction
      (p := fun U hU ↦ (⟨U, NonUnitalStarSubalgebra.le_topologicalClosure _
        (show U ∈ spatialTensorAlgSpan A B from hU)⟩ : SpatialTensorProduct A B) ∈
        Submodule.span ℂ {t : SpatialTensorProduct A B |
          ∃ (a : A) (b : B), t = SpatialTensorProduct.tmul A B a b}) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, b, rfl⟩; exact Submodule.subset_span ⟨a, b, rfl⟩
    · exact Submodule.zero_mem _
    · intro u v _ _ h1 h2; exact Submodule.add_mem _ h1 h2
    · intro c u _ h1; exact Submodule.smul_mem _ c h1
  let τ : SpectralGNSSpace A →ₗ[ℂ] SpectralGNSSpace B →ₗ[ℂ] SpatialHilbert A B :=
    { toFun := fun ξ ↦
        { toFun := fun η ↦ ((ξ ⊗ₜ[ℂ] η : _) : SpatialHilbert A B)
          map_add' := fun η₁ η₂ ↦ by rw [TensorProduct.tmul_add, UniformSpace.Completion.coe_add]
          map_smul' := fun c η ↦ by
            rw [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]; rfl }
      map_add' := fun ξ₁ ξ₂ ↦ LinearMap.ext fun η ↦ by
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [TensorProduct.add_tmul, UniformSpace.Completion.coe_add]
      map_smul' := fun c ξ ↦ LinearMap.ext fun η ↦ by
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        rw [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul] }
  have hdense_H : Dense (Submodule.span ℂ
      {ζ : SpatialHilbert A B | ∃ (ξ : SpectralGNSSpace A) (η : SpectralGNSSpace B), ζ = τ ξ η} :
      Set (SpatialHilbert A B)) := by
    refine UniformSpace.Completion.denseRange_coe.mono ?_
    rintro _ ⟨x, rfl⟩
    refine TensorProduct.inductionOn x (fun ξ η ↦ Submodule.subset_span ⟨ξ, η, rfl⟩)
      fun x₁ x₂ h₁ h₂ ↦ by rw [UniformSpace.Completion.coe_add]; exact Submodule.add_mem _ h₁ h₂
  let πT : SpatialTensorProduct A B →⋆ₙₐ[ℂ] (SpatialHilbert A B →L[ℂ] SpatialHilbert A B) :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  refine ⟨hdense_T, SpectralGNSSpace A, SpectralGNSSpace B, SpatialHilbert A B,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    nonUnitalSpectralGNSRep A, nonUnitalSpectralGNSRep B, πT, τ,
    injective_spectralGNSRep A, injective_spectralGNSRep B, Subtype.val_injective,
    hdense_H, fun ξ₁ ξ₂ η₁ η₂ ↦ ?_, fun a b ξ η ↦ ?_⟩
  · change ⟪((ξ₁ ⊗ₜ[ℂ] η₁ : _) : SpatialHilbert A B),
        ((ξ₂ ⊗ₜ[ℂ] η₂ : _) : SpatialHilbert A B)⟫_ℂ = ⟪ξ₁, ξ₂⟫_ℂ * ⟪η₁, η₂⟫_ℂ
    rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
  · change spatialElemOp A B a b _ = _; exact spatialElemOp_tmul A B a b ξ η

/-- **Under standard Lean axioms, scalar spatial tensor base case**: scalar multiplication
realizes
$\mathbb{C} \otimes_{\min} D \cong D$ for every complex $C^*$-algebra `D : Type 0`. -/
theorem isSpatialCStarTensorProduct_complex_left (D : Type) [NonUnitalCStarAlgebra D] :
    PaperLib.IsSpatialCStarTensorProduct ℂ D D (LinearMap.lsmul ℂ D) := by
  have hdense_D : Dense (Submodule.span ℂ
      {t : D | ∃ (c : ℂ) (d : D), t = LinearMap.lsmul ℂ D c d} : Set D) :=
    dense_iff_closure_eq.mpr <| Set.eq_univ_of_forall fun d ↦
      subset_closure (Submodule.subset_span ⟨1, d, by simp⟩)
  let πC : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).toNonUnitalStarAlgHom
  have hπC : Function.Injective πC := fun z₁ z₂ h ↦ by simpa [πC] using DFunLike.congr_fun h 1
  have hdense_H : Dense (Submodule.span ℂ
      {ζ : SpectralGNSSpace D | ∃ (c : ℂ) (η : SpectralGNSSpace D),
        ζ = LinearMap.lsmul ℂ (SpectralGNSSpace D) c η} : Set (SpectralGNSSpace D)) :=
    dense_iff_closure_eq.mpr <| Set.eq_univ_of_forall fun ζ ↦
      subset_closure (Submodule.subset_span ⟨1, ζ, by simp⟩)
  refine ⟨hdense_D, ℂ, SpectralGNSSpace D, SpectralGNSSpace D,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    πC, nonUnitalSpectralGNSRep D, nonUnitalSpectralGNSRep D,
    LinearMap.lsmul ℂ (SpectralGNSSpace D),
    hπC, injective_spectralGNSRep D, injective_spectralGNSRep D, hdense_H,
    fun z₁ z₂ η₁ η₂ ↦ ?_, fun c d z η ↦ ?_⟩
  · simp only [LinearMap.lsmul_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]; ring
  · simp only [LinearMap.lsmul_apply, LinearMap.smul_apply, map_smul, smul_apply, πC,
      StarAlgHom.coe_toNonUnitalStarAlgHom, StarAlgHom.ofId_apply,
      Algebra.algebraMap_eq_smul_one, one_apply_eq_self, smul_smul, mul_comm]

end CuntzAndSpatialTensor

end CStarAlgebra
