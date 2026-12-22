module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Coproduct
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Homological Acyclicity and Derived Tensor Vanishing for Regular Sequences

This module develops the homological properties of regular elements and weakly regular sequences
over commutative rings:

- **Short exact sequence reduction and transfer of weak regularity**
  (`Submodule.mapQ_ofList_injective_of_isWeaklyRegular`, `Submodule.mapQ_ofList_surjective`,
  `Submodule.mapQ_ofList_exact_of_isWeaklyRegular`,
  `RingTheory.Sequence.IsWeaklyRegular.of_shortExact_left_right`,
  `RingTheory.Sequence.IsWeaklyRegular.of_shortExact_mid_right`): for any short exact sequence
  `0 → A → B → C → 0` of `R`-modules and `rs : List R`, weak regularity of `rs` on `C` keeps the
  reduced sequence modulo `Ideal.ofList rs • ⊤` short exact, and weak regularity transfers from
  `(A, C)` to `B` and from `(B, C)` to `A`.
- **Acyclicity of chain complexes modulo weakly regular sequences** (`ChainComplex.quotOfList`,
  `ChainComplex.isWeaklyRegular_range_d`, `ChainComplex.exactAt_succ_quotOfList`,
  `ChainComplex.quotOfListHomologyZeroEquiv`,
  `ChainComplex.exactAt_quotOfList_of_surjective_d_one_zero`): weak-regularity transfer to boundary
  submodules and positive-degree exactness of quotient complexes for `ℕ`-indexed chain complexes in
  `ModuleCat.{v} R` that are exact in positive degrees with `rs` weakly regular on every `C_k` and
  on `H_0(C)`.
- **Derived tensor (`Tor`) calculation and vanishing**
  (`ModuleCat.isZero_Tor_add_two_quotSMulTop`, `ModuleCat.torOneQuotSMulTopLinearEquiv`,
  `ModuleCat.isZero_Tor_add_two_quotient_span_singleton`,
  `ModuleCat.torOneQuotientSpanSingletonLinearEquiv`,
  `ModuleCat.isZero_Tor_one_quotient_span_singleton_iff`,
  `ModuleCat.isZero_Tor_succ_quotient_ofList_of_flat`,
  `ModuleCat.isZero_Tor_succ_quotient_ofList_of_flat_of_ring`,
  `ModuleCat.isZero_Tor_succ_quotient_ofList`): vanishing of `Tor_{k+2}^R(F ⧸ x F, M)` and the
  connecting-morphism isomorphism `Tor_1^R(F ⧸ x F, M) ≃ₗ[R] Submodule.torsionBy R (F ⊗[R] M) x`
  for flat `F` and `F`-regular `x`, specialized to `R ⧸ Ideal.span {x}`, together with positive
  `Tor` vanishing `Tor_{k+1}^R(F ⧸ I F, M) = 0` and `Tor_{k+1}^R(R ⧸ I, M) = 0` for mutually
  weakly regular sequences.
- **Concrete `[Nontrivial]` `Tor_1` witnesses** over `ℤ`
  (`ModuleCat.nontrivial_tor_one_int_quotient_two_self`,
  `ModuleCat.isZero_tor_one_int_quotient_two_three`).

## Main declarations

- `Submodule.mapQ_ofList_surjective`, `Submodule.mapQ_ofList_exact_of_isWeaklyRegular`,
  `Submodule.mapQ_ofList_injective_of_isWeaklyRegular`,
  `RingTheory.Sequence.IsWeaklyRegular.of_shortExact_left_right`,
  `RingTheory.Sequence.IsWeaklyRegular.of_shortExact_mid_right`
- `ChainComplex.quotOfList`, `ChainComplex.quotOfList_def`, `ChainComplex.quotOfList_X`,
  `ChainComplex.quotOfList_d`, `ChainComplex.isWeaklyRegular_range_d`,
  `ChainComplex.exactAt_succ_quotOfList`, `ChainComplex.quotOfListHomologyZeroEquiv`,
  `ChainComplex.exactAt_quotOfList_of_surjective_d_one_zero`
- `ModuleCat.isZero_Tor_add_two_quotSMulTop`, `ModuleCat.torOneQuotSMulTopLinearEquiv`,
  `ModuleCat.isZero_Tor_add_two_quotient_span_singleton`,
  `ModuleCat.torOneQuotientSpanSingletonLinearEquiv`,
  `ModuleCat.isZero_Tor_one_quotient_span_singleton_iff`,
  `ModuleCat.isZero_Tor_succ_quotient_ofList_of_flat`,
  `ModuleCat.isZero_Tor_succ_quotient_ofList_of_flat_of_ring`,
  `ModuleCat.isZero_Tor_succ_quotient_ofList`
- `ModuleCat.nontrivial_tor_one_int_quotient_two_self`,
  `ModuleCat.isZero_tor_one_int_quotient_two_three`
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory RingTheory.Sequence
open scoped Pointwise TensorProduct

/-! ### 1. Short exact sequence reduction and transfer of weak regularity -/

section ShortExactSurjective

variable {R : Type u} [CommRing R] {B C : Type*}
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Reducing a surjective `R`-linear map `g : B →ₗ[R] C` modulo `Ideal.ofList rs • ⊤` produces a
surjective `R`-linear map `B ⧸ (rs) B →ₗ[R] C ⧸ (rs) C`. -/
theorem Submodule.mapQ_ofList_surjective {g : B →ₗ[R] C} (hg : Function.Surjective g)
    (rs : List R) :
    Function.Surjective
      (Submodule.mapQ _ _ g (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) g)) := by
  intro y
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨b, rfl⟩ := hg c
  exact ⟨Submodule.Quotient.mk b, rfl⟩

end ShortExactSurjective

section ShortExactTransfer

variable {R : Type u} [CommRing R] {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- For a right-exact sequence `A → B → C → 0` of `R`-modules and any sequence `rs : List R`,
the reduced maps modulo `Ideal.ofList rs • ⊤` are exact at `B ⧸ (rs) B`. -/
theorem Submodule.mapQ_ofList_exact_of_isWeaklyRegular {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (rs : List R) :
    Function.Exact
      (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) f))
      (Submodule.mapQ _ _ g (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) g)) :=
  (hfg.exact_mapQ_iff (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) f)
    (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) g)).mpr (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
      exact inf_le_right)

/-- For a short exact sequence `0 → A → B → C → 0` of `R`-modules and a weakly `C`-regular sequence
`rs : List R`, the reduced map `A ⧸ (rs) A →ₗ[R] B ⧸ (rs) B` modulo `Ideal.ofList rs • ⊤` is
injective. -/
theorem Submodule.mapQ_ofList_injective_of_isWeaklyRegular {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {rs : List R} (hC : IsWeaklyRegular C rs) :
    Function.Injective
      (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) f)) := by
  have hex := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective PUnit.{1} f).mpr hf) hfg hg hC
  have hzero : Submodule.mapQ _ _ (0 : PUnit.{1} →ₗ[R] A)
      (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) (0 : PUnit.{1} →ₗ[R] A)) = 0 :=
    Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl
  rwa [hzero, LinearMap.exact_zero_iff_injective] at hex

/-- Across a short exact sequence `0 → A → B → C → 0` of `R`-modules, any sequence `rs : List R`
that is both weakly `A`-regular and weakly `C`-regular is weakly `B`-regular. -/
theorem RingTheory.Sequence.IsWeaklyRegular.of_shortExact_left_right
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {rs : List R} (hA : IsWeaklyRegular A rs) (hC : IsWeaklyRegular C rs) :
    IsWeaklyRegular B rs := by
  induction rs generalizing A B C with
  | nil => exact .nil R B
  | cons x rs' ih =>
    obtain ⟨hAx, hArs'⟩ := (isWeaklyRegular_cons_iff A x rs').mp hA
    obtain ⟨hCx, hCrs'⟩ := (isWeaklyRegular_cons_iff C x rs').mp hC
    have hBx : IsSMulRegular B x :=
      isSMulRegular_of_range_eq_ker hf hfg.linearMap_ker_eq.symm hAx hCx
    have hf' : Function.Injective (QuotSMulTop.map x f) := by
      have hex := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
        ((LinearMap.exact_zero_iff_injective PUnit.{1} f).mpr hf) hfg hCx
      rwa [map_zero, LinearMap.exact_zero_iff_injective] at hex
    exact .cons hBx (ih hf' (QuotSMulTop.map_surjective x hg) (QuotSMulTop.map_exact x hfg hg)
      hArs' hCrs')

/-- Across a short exact sequence `0 → A → B → C → 0` of `R`-modules, any sequence `rs : List R`
that is both weakly `B`-regular and weakly `C`-regular is weakly `A`-regular. -/
theorem RingTheory.Sequence.IsWeaklyRegular.of_shortExact_mid_right
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    {rs : List R} (hB : IsWeaklyRegular B rs) (hC : IsWeaklyRegular C rs) :
    IsWeaklyRegular A rs := by
  induction rs generalizing A B C with
  | nil => exact .nil R A
  | cons x rs' ih =>
    obtain ⟨hBx, hBrs'⟩ := (isWeaklyRegular_cons_iff B x rs').mp hB
    obtain ⟨hCx, hCrs'⟩ := (isWeaklyRegular_cons_iff C x rs').mp hC
    have hAx : IsSMulRegular A x := hBx.of_injective f hf
    have hf' : Function.Injective (QuotSMulTop.map x f) := by
      have hex := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
        ((LinearMap.exact_zero_iff_injective PUnit.{1} f).mpr hf) hfg hCx
      rwa [map_zero, LinearMap.exact_zero_iff_injective] at hex
    exact .cons hAx (ih hf' (QuotSMulTop.map_surjective x hg) (QuotSMulTop.map_exact x hfg hg)
      hBrs' hCrs')

end ShortExactTransfer

/-! ### 2. Acyclicity of chain complexes modulo weakly regular sequences -/

namespace ChainComplex

section QuotOfList

variable {R : Type u} [CommRing R]

/-- The reduced `ℕ`-indexed chain complex `C ⧸ (rs) C` in `ModuleCat.{v} R` obtained by reducing
each term `C.X k` and differential `C.d i j` modulo `Ideal.ofList rs • ⊤`. -/
@[expose]
noncomputable def quotOfList (C : ChainComplex (ModuleCat.{v} R) ℕ) (rs : List R) :
    ChainComplex (ModuleCat.{v} R) ℕ where
  X k := ModuleCat.of R ((C.X k) ⧸ (Ideal.ofList rs • (⊤ : Submodule R (C.X k))))
  d i j := ModuleCat.ofHom <| Submodule.mapQ _ _ (C.d i j).hom
    (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) (C.d i j).hom)
  shape i j hij := by
    apply ModuleCat.hom_ext
    refine Submodule.quot_hom_ext _ _ _ fun c ↦ ?_
    simp [C.shape i j hij]
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    refine Submodule.quot_hom_ext _ _ _ fun c ↦ ?_
    simpa using congrArg (Submodule.Quotient.mk (p := Ideal.ofList rs • ⊤))
      (HomologicalComplex.d_comp_d_apply C i j k c)

/-- Explicit structural unfolding of `ChainComplex.quotOfList`. -/
theorem quotOfList_def (C : ChainComplex (ModuleCat.{v} R) ℕ) (rs : List R) :
    C.quotOfList rs =
      { X := fun k ↦ ModuleCat.of R ((C.X k) ⧸ (Ideal.ofList rs • (⊤ : Submodule R (C.X k))))
        d := fun i j ↦ ModuleCat.ofHom <| Submodule.mapQ _ _ (C.d i j).hom
          (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) (C.d i j).hom)
        shape := fun i j hij ↦ by
          apply ModuleCat.hom_ext
          refine Submodule.quot_hom_ext _ _ _ fun c ↦ ?_
          simp [C.shape i j hij]
        d_comp_d' := fun i j k _ _ ↦ by
          apply ModuleCat.hom_ext
          refine Submodule.quot_hom_ext _ _ _ fun c ↦ ?_
          simpa using congrArg (Submodule.Quotient.mk (p := Ideal.ofList rs • ⊤))
            (HomologicalComplex.d_comp_d_apply C i j k c) } := rfl

/-- The degree-`k` object of `C.quotOfList rs` is `C.X k ⧸ (Ideal.ofList rs • ⊤)`. -/
@[simp, grind =]
theorem quotOfList_X (C : ChainComplex (ModuleCat.{v} R) ℕ) (rs : List R) (k : ℕ) :
    (C.quotOfList rs).X k =
      ModuleCat.of R ((C.X k) ⧸ (Ideal.ofList rs • (⊤ : Submodule R (C.X k)))) := rfl

/-- The differential `(C.quotOfList rs).d i j` is induced by `C.d i j` via `Submodule.mapQ`. -/
@[simp, grind =]
theorem quotOfList_d (C : ChainComplex (ModuleCat.{v} R) ℕ) (rs : List R) (i j : ℕ) :
    (C.quotOfList rs).d i j =
      ModuleCat.ofHom (Submodule.mapQ _ _ (C.d i j).hom
        (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) (C.d i j).hom)) := rfl

private noncomputable def homologyZeroCokerEquiv (C : ChainComplex (ModuleCat.{v} R) ℕ) :
    (C.homology 0) ≃ₗ[R] (C.X 0) ⧸ LinearMap.range (C.d 1 0).hom :=
  ((C.isoHomologyι 0 0 (by simp) (C.shape 0 0 (by simp))) ≪≫
    ShortComplex.opcyclesMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫
    (C.sc' 1 0 0).moduleCatOpcyclesIso).toLinearEquiv

private noncomputable def quotRangeMapQEquiv {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : M →ₗ[R] N) :
    ((N ⧸ (I • (⊤ : Submodule R N))) ⧸
      LinearMap.range (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f))) ≃ₗ[R]
    ((N ⧸ LinearMap.range f) ⧸ (I • (⊤ : Submodule R (N ⧸ LinearMap.range f)))) := by
  let q1 : N →ₗ[R] (N ⧸ (I • (⊤ : Submodule R N))) ⧸
      LinearMap.range (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f)) :=
    (LinearMap.range (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f))).mkQ ∘ₗ
      (I • (⊤ : Submodule R N)).mkQ
  let q2 : N →ₗ[R] (N ⧸ LinearMap.range f) ⧸ (I • (⊤ : Submodule R (N ⧸ LinearMap.range f))) :=
    (I • (⊤ : Submodule R (N ⧸ LinearMap.range f))).mkQ ∘ₗ (LinearMap.range f).mkQ
  have hsurj1 : Function.Surjective q1 :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  have hsurj2 : Function.Surjective q2 :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  have hker1 : LinearMap.ker q1 = (I • (⊤ : Submodule R N)) ⊔ LinearMap.range f := by
    ext x
    simp only [q1, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      induction y using Submodule.Quotient.induction_on with | H m => ?_
      have hx : f m - x ∈ I • (⊤ : Submodule R N) := (Submodule.Quotient.eq _).mp hy
      rw [sup_comm]
      exact Submodule.mem_sup.mpr ⟨f m, ⟨m, rfl⟩, x - f m, by simpa using neg_mem hx, by abel⟩
    · rw [sup_comm]
      rintro h
      obtain ⟨_, ⟨m, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp h
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      change Submodule.Quotient.mk (f m) = Submodule.Quotient.mk (f m + z)
      rw [Submodule.Quotient.eq]
      simpa using neg_mem hz
  have hker2 : LinearMap.ker q2 = (I • (⊤ : Submodule R N)) ⊔ LinearMap.range f := by
    have hk : LinearMap.ker q2 =
        Submodule.comap (LinearMap.range f).mkQ
          (I • (⊤ : Submodule R (N ⧸ LinearMap.range f))) := by
      ext x
      simp [q2]
    rw [hk, Submodule.comap_smul_top_of_surjective I (LinearMap.range f).mkQ
      (Submodule.mkQ_surjective _), Submodule.ker_mkQ, sup_comm]
  exact (q1.quotKerEquivOfSurjective hsurj1).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (hker1.trans hker2.symm) ≪≫ₗ
    q2.quotKerEquivOfSurjective hsurj2

/-- Canonical `R`-linear isomorphism identifying the zeroth homology of `C.quotOfList rs` with
`(C.homology 0) ⧸ (Ideal.ofList rs • ⊤)`. -/
noncomputable def quotOfListHomologyZeroEquiv (C : ChainComplex (ModuleCat.{v} R) ℕ)
    (rs : List R) :
    ((C.quotOfList rs).homology 0) ≃ₗ[R]
      (C.homology 0) ⧸ (Ideal.ofList rs • (⊤ : Submodule R (C.homology 0))) :=
  homologyZeroCokerEquiv (C.quotOfList rs) ≪≫ₗ
    quotRangeMapQEquiv (Ideal.ofList rs) (C.d 1 0).hom ≪≫ₗ
    Submodule.Quotient.equiv
      (Ideal.ofList rs • (⊤ : Submodule R ((C.X 0) ⧸ LinearMap.range (C.d 1 0).hom)))
      (Ideal.ofList rs • (⊤ : Submodule R (C.homology 0)))
      (homologyZeroCokerEquiv C).symm
      (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])

/-- **Weak-regularity transfer to boundary submodules.** Let `C` be an `ℕ`-indexed chain complex of
`R`-modules that is exact in all positive degrees. If `rs : List R` is weakly regular on every
`C.X k` and on `C.homology 0`, then `rs` is weakly regular on every boundary submodule
`LinearMap.range (C.d (k + 1) k).hom`. -/
theorem isWeaklyRegular_range_d (C : ChainComplex (ModuleCat.{v} R) ℕ) {rs : List R}
    (hex : ∀ k : ℕ, C.ExactAt (k + 1)) (hX : ∀ k : ℕ, IsWeaklyRegular (C.X k) rs)
    (hH₀ : IsWeaklyRegular (C.homology 0) rs) :
    ∀ k : ℕ, IsWeaklyRegular (LinearMap.range (C.d (k + 1) k).hom) rs := by
  intro k
  induction k with
  | zero =>
    have hCoker : IsWeaklyRegular ((C.X 0) ⧸ LinearMap.range (C.d 1 0).hom) rs :=
      ((homologyZeroCokerEquiv C).isWeaklyRegular_congr rs).mp hH₀
    exact IsWeaklyRegular.of_shortExact_mid_right (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) (hX 0) hCoker
  | succ k ih =>
    have hex_k := HomologicalComplex.exact_subtype_rangeRestrict
      (i := k + 2) (j := k + 1) (k := k) (by simp) (by simp) (hex k)
    exact IsWeaklyRegular.of_shortExact_mid_right (Submodule.injective_subtype _)
      (LinearMap.surjective_rangeRestrict _) hex_k (hX (k + 1)) ih

/-- **Positive-degree exactness of quotient chain complexes.** Let `C` be an `ℕ`-indexed chain
complex of `R`-modules that is exact in all positive degrees. If `rs : List R` is weakly regular on
every `C.X k` and on `C.homology 0`, then the reduced complex `C.quotOfList rs` is exact in all
positive degrees. -/
theorem exactAt_succ_quotOfList (C : ChainComplex (ModuleCat.{v} R) ℕ) {rs : List R}
    (hex : ∀ k : ℕ, C.ExactAt (k + 1)) (hX : ∀ k : ℕ, IsWeaklyRegular (C.X k) rs)
    (hH₀ : IsWeaklyRegular (C.homology 0) rs) :
    ∀ k : ℕ, (C.quotOfList rs).ExactAt (k + 1) := by
  intro k
  have hB := isWeaklyRegular_range_d C hex hX hH₀
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  set I := Ideal.ofList rs
  set B₁ := LinearMap.range (C.d (k + 2) (k + 1)).hom
  set B₀ := LinearMap.range (C.d (k + 1) k).hom
  have hex_k := HomologicalComplex.exact_subtype_rangeRestrict
    (i := k + 2) (j := k + 1) (k := k) (by simp) (by simp) (hex k)
  let p₁ : (C.X (k + 2) ⧸ (I • (⊤ : Submodule R (C.X (k + 2))))) →ₗ[R]
      (B₁ ⧸ (I • (⊤ : Submodule R B₁))) :=
    Submodule.mapQ _ _ (C.d (k + 2) (k + 1)).hom.rangeRestrict
      (Submodule.smul_top_le_comap_smul_top I _)
  let i₁ : (B₁ ⧸ (I • (⊤ : Submodule R B₁))) →ₗ[R]
      (C.X (k + 1) ⧸ (I • (⊤ : Submodule R (C.X (k + 1))))) :=
    Submodule.mapQ _ _ B₁.subtype (Submodule.smul_top_le_comap_smul_top I _)
  let p₀ : (C.X (k + 1) ⧸ (I • (⊤ : Submodule R (C.X (k + 1))))) →ₗ[R]
      (B₀ ⧸ (I • (⊤ : Submodule R B₀))) :=
    Submodule.mapQ _ _ (C.d (k + 1) k).hom.rangeRestrict
      (Submodule.smul_top_le_comap_smul_top I _)
  let i₀ : (B₀ ⧸ (I • (⊤ : Submodule R B₀))) →ₗ[R]
      (C.X k ⧸ (I • (⊤ : Submodule R (C.X k)))) :=
    Submodule.mapQ _ _ B₀.subtype (Submodule.smul_top_le_comap_smul_top I _)
  have hp₁ : Function.Surjective p₁ :=
    Submodule.mapQ_ofList_surjective (LinearMap.surjective_rangeRestrict _) rs
  have hex_red : Function.Exact i₁ p₀ :=
    Submodule.mapQ_ofList_exact_of_isWeaklyRegular (LinearMap.surjective_rangeRestrict _) hex_k rs
  have hi₀ : Function.Injective i₀ := by
    cases k with
    | zero =>
      have hCoker : IsWeaklyRegular ((C.X 0) ⧸ B₀) rs :=
        ((homologyZeroCokerEquiv C).isWeaklyRegular_congr rs).mp hH₀
      exact Submodule.mapQ_ofList_injective_of_isWeaklyRegular (Submodule.injective_subtype _)
        (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) hCoker
    | succ k' =>
      have hex_prev := HomologicalComplex.exact_subtype_rangeRestrict
        (i := k' + 2) (j := k' + 1) (k := k') (by simp) (by simp) (hex k')
      exact Submodule.mapQ_ofList_injective_of_isWeaklyRegular (Submodule.injective_subtype _)
        (LinearMap.surjective_rangeRestrict _) hex_prev (hB k')
  change Function.Exact
    (Submodule.mapQ (I • (⊤ : Submodule R (C.X (k + 2))))
      (I • (⊤ : Submodule R (C.X (k + 1)))) (C.d (k + 2) (k + 1)).hom
      (Submodule.smul_top_le_comap_smul_top I _))
    (Submodule.mapQ (I • (⊤ : Submodule R (C.X (k + 1))))
      (I • (⊤ : Submodule R (C.X k))) (C.d (k + 1) k).hom
      (Submodule.smul_top_le_comap_smul_top I _))
  have hd₂ : Submodule.mapQ (I • (⊤ : Submodule R (C.X (k + 2))))
      (I • (⊤ : Submodule R (C.X (k + 1)))) (C.d (k + 2) (k + 1)).hom
      (Submodule.smul_top_le_comap_smul_top I _) = i₁ ∘ₗ p₁ :=
    Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl
  have hd₁ : Submodule.mapQ (I • (⊤ : Submodule R (C.X (k + 1))))
      (I • (⊤ : Submodule R (C.X k))) (C.d (k + 1) k).hom
      (Submodule.smul_top_le_comap_smul_top I _) = i₀ ∘ₗ p₀ :=
    Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl
  rw [hd₂, hd₁, LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hp₁), LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr hi₀)]
  exact hex_red.linearMap_ker_eq

/-- When `C` is exact in all positive degrees, `C.d 1 0` is surjective (i.e. `C` is exact in all
degrees `≥ 0`), and `rs : List R` is weakly regular on every `C.X k`, the reduced chain complex
`C.quotOfList rs` is exact in all degrees `k : ℕ`. -/
theorem exactAt_quotOfList_of_surjective_d_one_zero (C : ChainComplex (ModuleCat.{v} R) ℕ)
    {rs : List R} (hex : ∀ k : ℕ, C.ExactAt (k + 1)) (hX : ∀ k : ℕ, IsWeaklyRegular (C.X k) rs)
    (hsurj : Function.Surjective (C.d 1 0).hom) :
    ∀ k : ℕ, (C.quotOfList rs).ExactAt k := by
  have hsub : Subsingleton (C.homology 0) := by
    have : Subsingleton ((C.X 0) ⧸ LinearMap.range (C.d 1 0).hom) :=
      Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
    exact (homologyZeroCokerEquiv C).toEquiv.subsingleton
  have hH₀ : IsWeaklyRegular (C.homology 0) rs := IsWeaklyRegular.of_subsingleton rs
  intro k
  cases k with
  | zero =>
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hsurj_q : Function.Surjective ((C.quotOfList rs).d 1 0).hom :=
      Submodule.mapQ_ofList_surjective hsurj rs
    have : Subsingleton (((C.quotOfList rs).X 0) ⧸
        LinearMap.range ((C.quotOfList rs).d 1 0).hom) :=
      Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj_q)
    have : Subsingleton ((C.quotOfList rs).homology 0) :=
      (homologyZeroCokerEquiv (C.quotOfList rs)).toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  | succ k' =>
    exact exactAt_succ_quotOfList C hex hX hH₀ k'

end QuotOfList

end ChainComplex

/-! ### 3. Derived tensor (`Tor`) calculation and vanishing for regular sequences -/

namespace ModuleCat

section TorRegularElement

variable {R : Type u} [CommRing R]

private abbrev torTensorResolution {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (X : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex

private abbrev torTensorResolutionShortComplex {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (S : ShortComplex (ModuleCat.{u} R)) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex) (by
      ext n : 2
      simp [← comp_whiskerRight])

private lemma shortExact_torTensorResolutionShortComplex {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (torTensorResolutionShortComplex P S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

/-- If `F` is a flat `R`-module and `x : R` is `F`-regular, then
`Tor_{k+2}^R(F ⧸ x F, M) = 0` for every `R`-module `M` and every `k : ℕ`. -/
theorem isZero_Tor_add_two_quotSMulTop {F : ModuleCat.{u} R} [Module.Flat R F] {x : R}
    (hx : IsSMulRegular F x) (M : ModuleCat.{u} R) :
    ∀ k : ℕ, IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 2)).obj
      (ModuleCat.of R (QuotSMulTop x F))).obj M) := fun k ↦
  hx.smulShortComplex_shortExact.isZero_Tor_succ_X₃ M
    (ModuleCat.isZero_Tor_succ_of_flat F M (k + 1))
    (ModuleCat.isZero_Tor_succ_of_flat F M k)

/-- If `F` is a flat `R`-module and `x : R` is `F`-regular, the connecting homomorphism of the
short exact sequence `0 → F →^{·x} F → F ⧸ x F → 0` induces a canonical `R`-linear isomorphism
between `Tor_1^R(F ⧸ x F, M)` and the `x`-torsion submodule `Submodule.torsionBy R (F ⊗[R] M) x`. -/
noncomputable def torOneQuotSMulTopLinearEquiv {F : ModuleCat.{u} R} [Module.Flat R F] {x : R}
    (hx : IsSMulRegular F x) (M : ModuleCat.{u} R) :
    (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (QuotSMulTop x F))).obj M) ≃ₗ[R]
      Submodule.torsionBy R (F ⊗[R] M) x := by
  let P := CategoryTheory.projectiveResolution M
  let S : ShortComplex (ModuleCat.{u} R) := F.smulShortComplex x
  have hS : S.ShortExact := hx.smulShortComplex_shortExact
  have hT := shortExact_torTensorResolutionShortComplex P hS
  let e (X : ModuleCat.{u} R) : (torTensorResolution P X).homology 0 ⟶ X ⊗ M :=
    (torTensorResolution P X).homologyι 0 ≫ P.fromLeftDerivedZero' ((tensoringLeft _).obj X)
  have heIso (X : ModuleCat.{u} R) : IsIso (e X) := by
    change IsIso ((ChainComplex.isoHomologyι₀ (torTensorResolution P X)).hom ≫
      P.fromLeftDerivedZero' ((tensoringLeft _).obj X))
    infer_instance
  have key : HomologicalComplex.homologyMap (torTensorResolutionShortComplex P S).f 0 ≫ e S.X₂ =
      e S.X₁ ≫ S.f ▷ M := by
    simp only [e, HomologicalComplex.homologyι_naturality_assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
    simp only [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact (whisker_exchange S.f (P.π.f 0)).symm
  let isoTor : ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (QuotSMulTop x F))).obj M ≅
      (torTensorResolutionShortComplex P S).X₃.homology 1 :=
    P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) 1
  have hzero_F : IsZero ((torTensorResolutionShortComplex P S).X₂.homology 1) :=
    (ModuleCat.isZero_Tor_succ_of_flat F M 0).of_iso
      (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₂) 1).symm
  have hrel10 : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let δ := hT.δ 1 0 hrel10
  have : Mono δ := hT.mono_δ 1 0 hrel10 hzero_F
  have : IsIso (e S.X₁) := heIso S.X₁
  have : IsIso (e S.X₂) := heIso S.X₂
  let φ : ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (QuotSMulTop x F))).obj M ⟶ F ⊗ M :=
    isoTor.hom ≫ δ ≫ e S.X₁
  have hinj_φ : Function.Injective φ.hom :=
    (ModuleCat.mono_iff_injective φ).mp (mono_comp isoTor.hom (δ ≫ e S.X₁))
  have hex_mod : Function.Exact δ.hom
      (HomologicalComplex.homologyMap (torTensorResolutionShortComplex P S).f 0).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hT.homology_exact₁ 1 0 hrel10)
  have hsmul_hom : ((x • 𝟙 F) ▷ M).hom = LinearMap.lsmul R (F ⊗[R] M) x :=
    TensorProduct.ext' fun f m ↦ (TensorProduct.smul_tmul' x f m).symm
  have hsmul (w : F ⊗[R] M) : (S.f ▷ M).hom w = x • w := by
    change (((x • 𝟙 F) ▷ M).hom) w = x • w
    rw [hsmul_hom]; rfl
  have hφ_zero : φ ≫ S.f ▷ M = 0 := by
    have hδ : δ ≫ HomologicalComplex.homologyMap (torTensorResolutionShortComplex P S).f 0 = 0 :=
      hT.δ_comp 1 0 hrel10
    calc
      (isoTor.hom ≫ δ ≫ e S.X₁) ≫ S.f ▷ M
          = isoTor.hom ≫ δ ≫ (e S.X₁ ≫ S.f ▷ M) := by simp only [Category.assoc]
      _ = isoTor.hom ≫
          (δ ≫ HomologicalComplex.homologyMap (torTensorResolutionShortComplex P S).f 0) ≫
          e S.X₂ := by
          rw [← key, Category.assoc]
      _ = 0 := by rw [hδ, zero_comp, comp_zero]
  let eIso₁ : (torTensorResolutionShortComplex P S).X₁.homology 0 ≅ S.X₁ ⊗ M := asIso (e S.X₁)
  let eIso₂ : (torTensorResolutionShortComplex P S).X₂.homology 0 ≅ S.X₂ ⊗ M := asIso (e S.X₂)
  have hbij_e₁ : Function.Bijective (e S.X₁).hom := eIso₁.toLinearEquiv.bijective
  have hbij_e₂ : Function.Bijective (e S.X₂).hom := eIso₂.toLinearEquiv.bijective
  have hrange : LinearMap.range φ.hom = Submodule.torsionBy R (F ⊗[R] M) x := by
    apply Submodule.ext
    intro (z : F ⊗[R] M)
    change z ∈ LinearMap.range φ.hom ↔ x • z = 0
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rw [← hsmul]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hφ_zero) w
    · intro hz
      obtain ⟨u, hu⟩ := hbij_e₁.2 z
      have hz' :
          (HomologicalComplex.homologyMap (torTensorResolutionShortComplex P S).f 0).hom u = 0 := by
        apply hbij_e₂.1
        rw [map_zero]
        have hk := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) u
        change (e S.X₂).hom
            ((HomologicalComplex.homologyMap (torTensorResolutionShortComplex P S).f 0).hom u) =
          (S.f ▷ M).hom ((e S.X₁).hom u) at hk
        rw [hk, hu, hsmul]
        exact hz
      obtain ⟨y, hy⟩ := (hex_mod u).mp hz'
      refine ⟨isoTor.inv.hom y, ?_⟩
      change (e S.X₁).hom (δ.hom ((isoTor.inv ≫ isoTor.hom).hom y)) = z
      rw [Iso.inv_hom_id]
      change (e S.X₁).hom (δ.hom y) = z
      rw [hy, hu]
  exact LinearEquiv.ofInjective φ.hom hinj_φ ≪≫ₗ LinearEquiv.ofEq _ _ hrange

private noncomputable def quotSpanSingletonIsoQuotSMulTop (x : R) :
    ModuleCat.of R (R ⧸ Ideal.span {x}) ≅ ModuleCat.of R (QuotSMulTop x R) :=
  (Submodule.quotEquivOfEq (Ideal.span {x}) (x • (⊤ : Submodule R R))
    (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])).toModuleIso

private noncomputable def torsionByLidEquiv (M : ModuleCat.{u} R) (x : R) :
    Submodule.torsionBy R (R ⊗[R] M) x ≃ₗ[R] Submodule.torsionBy R M x :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.lid R M).toLinearMap.restrict fun z hz ↦ by
      rw [Submodule.mem_torsionBy_iff] at hz ⊢
      rw [← map_smul, hz, map_zero])
    ((TensorProduct.lid R M).symm.toLinearMap.restrict fun m hm ↦ by
      rw [Submodule.mem_torsionBy_iff] at hm ⊢
      rw [← map_smul, hm, map_zero])
    (LinearMap.ext fun m ↦ Subtype.ext ((TensorProduct.lid R M).apply_symm_apply m.val))
    (LinearMap.ext fun z ↦ Subtype.ext ((TensorProduct.lid R M).symm_apply_apply z.val))

/-- If `x : R` is `R`-regular, then `Tor_{k+2}^R(R ⧸ Ideal.span {x}, M) = 0` for every `R`-module
`M` and every `k : ℕ`. -/
theorem isZero_Tor_add_two_quotient_span_singleton {x : R} (hx : IsSMulRegular R x)
    (M : ModuleCat.{u} R) :
    ∀ k : ℕ, IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 2)).obj
      (ModuleCat.of R (R ⧸ Ideal.span {x}))).obj M) := fun k ↦ by
  have hx' : IsSMulRegular (ModuleCat.of R R) x := hx
  exact (isZero_Tor_add_two_quotSMulTop hx' M k).of_iso
    (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 2)).mapIso
      (quotSpanSingletonIsoQuotSMulTop x)).app M)

/-- If `x : R` is `R`-regular, there is a canonical `R`-linear isomorphism
`Tor_1^R(R ⧸ Ideal.span {x}, M) ≃ₗ[R] Submodule.torsionBy R M x`. -/
noncomputable def torOneQuotientSpanSingletonLinearEquiv {x : R} (hx : IsSMulRegular R x)
    (M : ModuleCat.{u} R) :
    (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (R ⧸ Ideal.span {x}))).obj M) ≃ₗ[R] Submodule.torsionBy R M x := by
  have hx' : IsSMulRegular (ModuleCat.of R R) x := hx
  exact (((CategoryTheory.Tor (ModuleCat.{u} R) 1).mapIso
      (quotSpanSingletonIsoQuotSMulTop x)).app M).toLinearEquiv ≪≫ₗ
    torOneQuotSMulTopLinearEquiv hx' M ≪≫ₗ
    torsionByLidEquiv M x

/-- For an `R`-regular element `x : R` and an `R`-module `M`, `Tor_1^R(R ⧸ Ideal.span {x}, M)`
vanishes if and only if `x` is `M`-regular. -/
theorem isZero_Tor_one_quotient_span_singleton_iff {x : R} (hx : IsSMulRegular R x)
    (M : ModuleCat.{u} R) :
    IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (R ⧸ Ideal.span {x}))).obj M) ↔ IsSMulRegular M x := by
  let e := torOneQuotientSpanSingletonLinearEquiv hx M
  rw [isSMulRegular_iff_torsionBy_eq_bot M x, ← Submodule.subsingleton_iff_eq_bot,
    ← e.toEquiv.subsingleton_congr]
  exact ⟨fun h ↦ ModuleCat.subsingleton_of_isZero h, fun _ ↦ ModuleCat.isZero_of_subsingleton _⟩

end TorRegularElement

section TorRegularSequence

variable {R : Type u} [CommRing R]

private noncomputable def quotSMulTopTensorEquivTensorQuotSMulTop (F M : ModuleCat.{u} R)
    (I : Ideal R) :
    ((F ⧸ (I • (⊤ : Submodule R F))) ⊗[R] M) ≃ₗ[R]
      F ⊗[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
  (TensorProduct.tensorQuotEquivQuotSMul F I).symm.rTensor M ≪≫ₗ
    TensorProduct.assoc R F (R ⧸ I) M ≪≫ₗ
    (TensorProduct.quotTensorEquivQuotSMul M I).lTensor F

/-- Let `F` be a flat `R`-module, `M` an `R`-module, and `rs : List R` a finite sequence in `R`.
If `rs` is both weakly `F`-regular and weakly `M`-regular, then
`Tor_{k+1}^R(F ⧸ (Ideal.ofList rs • ⊤), M) = 0` for all `k : ℕ`. -/
theorem isZero_Tor_succ_quotient_ofList_of_flat {F M : ModuleCat.{u} R} [Module.Flat R F]
    {rs : List R} (hF : IsWeaklyRegular F rs) (hM : IsWeaklyRegular M rs) :
    ∀ k : ℕ, IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R (F ⧸ (Ideal.ofList rs • (⊤ : Submodule R F))))).obj M) := by
  induction rs using List.reverseRecOn with
  | nil =>
    intro k
    let iso₀ : ModuleCat.of R (F ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R F))) ≅ F :=
      (Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])).toModuleIso
    exact (ModuleCat.isZero_Tor_succ_of_flat F M k).of_iso
      (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).mapIso iso₀).app M)
  | append_singleton rs' x ih =>
    intro k
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hF hM
    set I' := Ideal.ofList rs'
    set Q' := ModuleCat.of R (F ⧸ (I' • (⊤ : Submodule R F)))
    have ihQ' : ∀ m : ℕ, IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (m + 1)).obj Q').obj M) :=
      ih hF.1 hM.1
    have hS : (Q'.smulShortComplex x).ShortExact := hF.2.smulShortComplex_shortExact
    let eQuot : (F ⧸ (Ideal.ofList (rs' ++ [x]) • (⊤ : Submodule R F))) ≃ₗ[R]
        QuotSMulTop x Q' :=
      Submodule.quotEquivOfEq _ _ (by
        rw [Ideal.ofList_append, Ideal.ofList_singleton, Submodule.sup_smul,
          Submodule.ideal_span_singleton_smul]) ≪≫ₗ
        (Submodule.quotientQuotientEquivQuotientSup
          (I' • (⊤ : Submodule R F)) (x • (⊤ : Submodule R F))).symm ≪≫ₗ
        Submodule.quotEquivOfEq _ _ (by
          rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ])
    let isoX₃ : ModuleCat.of R (F ⧸ (Ideal.ofList (rs' ++ [x]) • (⊤ : Submodule R F))) ≅
        (Q'.smulShortComplex x).X₃ := eQuot.toModuleIso
    suffices IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj
        (Q'.smulShortComplex x).X₃).obj M) from
      this.of_iso (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).mapIso isoX₃).app M)
    cases k with
    | zero =>
      refine hS.isZero_Tor_one_X₃ M (ihQ' 0) ?_
      have hreg_tensor : IsSMulRegular (F ⊗[R] (M ⧸ (I' • (⊤ : Submodule R M)))) x :=
        hM.2.lTensor F
      have hreg_Q'M : IsSMulRegular (Q' ⊗[R] M) x :=
        ((quotSMulTopTensorEquivTensorQuotSMulTop F M I').isSMulRegular_congr x).mpr hreg_tensor
      have hsf : (LinearMap.lsmul R Q' x).rTensor M = LinearMap.lsmul R (Q' ⊗[R] M) x :=
        TensorProduct.ext' fun q m ↦ (TensorProduct.smul_tmul' x q m).symm
      change Function.Injective ((LinearMap.lsmul R Q' x).rTensor M)
      rw [hsf]
      exact hreg_Q'M
    | succ k' =>
      exact hS.isZero_Tor_succ_X₃ M (ihQ' (k' + 1)) (ihQ' k')

/-- If `F` is a flat `R`-module and `rs : List R` is both weakly `R`-regular and weakly
`M`-regular, then `rs` is automatically weakly `F`-regular and
`Tor_{k+1}^R(F ⧸ (Ideal.ofList rs • ⊤), M) = 0` for all `k : ℕ`. -/
theorem isZero_Tor_succ_quotient_ofList_of_flat_of_ring (F : ModuleCat.{u} R) [Module.Flat R F]
    {M : ModuleCat.{u} R} {rs : List R} (hR : IsWeaklyRegular R rs)
    (hM : IsWeaklyRegular M rs) :
    ∀ k : ℕ, IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R (F ⧸ (Ideal.ofList rs • (⊤ : Submodule R F))))).obj M) :=
  isZero_Tor_succ_quotient_ofList_of_flat
    (((TensorProduct.rid R F).isWeaklyRegular_congr rs).mp hR.isWeaklyRegular_lTensor) hM

/-- If `rs : List R` is both weakly `R`-regular and weakly `M`-regular, then
`Tor_{k+1}^R(R ⧸ Ideal.ofList rs, M) = 0` for all `k : ℕ`. -/
theorem isZero_Tor_succ_quotient_ofList {M : ModuleCat.{u} R} {rs : List R}
    (hR : IsWeaklyRegular R rs) (hM : IsWeaklyRegular M rs) :
    ∀ k : ℕ, IsZero (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).obj
      (ModuleCat.of R (R ⧸ Ideal.ofList rs))).obj M) := fun k ↦ by
  let isoR : ModuleCat.of R (R ⧸ Ideal.ofList rs) ≅
      ModuleCat.of R
        ((ModuleCat.of R R) ⧸ (Ideal.ofList rs • (⊤ : Submodule R (ModuleCat.of R R)))) :=
    (Submodule.quotEquivOfEq (Ideal.ofList rs) (Ideal.ofList rs • (⊤ : Submodule R R))
      (by rw [Ideal.smul_eq_mul, Ideal.mul_top])).toModuleIso
  exact (isZero_Tor_succ_quotient_ofList_of_flat_of_ring (ModuleCat.of R R) hR hM k).of_iso
    (((CategoryTheory.Tor (ModuleCat.{u} R) (k + 1)).mapIso isoR).app M)

end TorRegularSequence

end ModuleCat

/-! ### 4. Concrete `[Nontrivial]` `Tor_1` witnesses over `ℤ` -/

section Witnesses

private lemma isSMulRegular_int_two : IsSMulRegular ℤ (2 : ℤ) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro a ha
  exact (mul_eq_zero.mp ha).resolve_left (by decide)

/-- Over `ℤ`, `Tor_1^ℤ(ℤ ⧸ (2), ℤ ⧸ (2))` is nontrivial because `2` annihilates the nontrivial
quotient `ℤ ⧸ (2)`. -/
theorem ModuleCat.nontrivial_tor_one_int_quotient_two_self :
    Nontrivial (((CategoryTheory.Tor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))) := by
  let Q := ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})
  let e := ModuleCat.torOneQuotientSpanSingletonLinearEquiv isSMulRegular_int_two Q
  have hmem :
      (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 : Q) ∈ Submodule.torsionBy ℤ Q (2 : ℤ) := by
    rw [Submodule.mem_torsionBy_iff]
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 2 = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 2)
  have hne : (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 : Q) ≠ 0 := by
    intro h0
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    omega
  have : Nontrivial (Submodule.torsionBy ℤ Q (2 : ℤ)) :=
    ⟨⟨0, ⟨_, hmem⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩⟩
  exact e.toEquiv.nontrivial

/-- Over `ℤ`, `Tor_1^ℤ(ℤ ⧸ (2), ℤ ⧸ (3))` vanishes because multiplication by `2` is injective on
`ℤ ⧸ (3)`. -/
theorem ModuleCat.isZero_tor_one_int_quotient_two_three :
    IsZero (((CategoryTheory.Tor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(3 : ℤ)}))) := by
  rw [ModuleCat.isZero_Tor_one_quotient_span_singleton_iff isSMulRegular_int_two]
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro a ha
  rw [smul_eq_mul, Ideal.mem_span_singleton] at ha
  rw [Ideal.mem_span_singleton]
  obtain ⟨k, hk⟩ := ha
  refine ⟨a - k, ?_⟩
  omega

end Witnesses
