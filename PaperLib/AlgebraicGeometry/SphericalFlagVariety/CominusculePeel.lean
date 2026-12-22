module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalBase

import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Sl2.Weyl.Cartan
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Killing

/-!
# Intrinsic Killing-Form Criterion and Cominuscule Linear Peeling

This module develops intrinsic Lie-algebraic tools inside `K ⊗[ℚ] t.lieAlgebra ht` for proving
symmetric double-flag sphericity (`IsLieSphericalDoubleFlag`) without matrix realizations.

## Main declarations

- `killingForm_map_innerAut`: inner automorphisms of `K ⊗[ℚ] t.lieAlgebra ht` preserve the Killing
  form.
- `parabolicNilradical_eq_killingForm_orthogonal`: the Killing orthogonal complement of
  `t.parabolicLieSubalgebra ht K J` is `t.parabolicNilradical ht K J`.
- `isLieSphericalDoubleFlag_of_killing_disjoint`: reduces sphericity to exhibiting
  `φ₁, φ₂ ∈ Int(𝔤_K)` with `φ₁ • y₁ + φ₂ • y₂ ∈ 𝔫⁺ → y₁ = 0 ∧ y₂ = 0` on `𝔲_J`.
- `exists_w0_innerAut`: lifts the longest Weyl element `w₀` to an inner automorphism.
- `coroot_rootEquiv_eq_sum_h`: expands Killing coroots in the numbered Cartan basis `hᵢ`.
- `isLieSphericalDoubleFlag_of_cominuscule_peel`: reduces cominuscule sphericity
  (`parabolicHeight J ∈ {-1, 0, 1}`) to linear Cartan and positive-Levi equations.
- `checkPeelStep`, `runPeelSteps`, `checkPeelData`, `peel_of_checkPeelData`: computable linear
  peeling checker and its soundness theorem.
- `weylWord`, `evalWeylCoroot`, `coroot_weylWord`: generates explicit root indices with computable
  integral coroot coordinates purely from the Cartan matrix.
-/

public section

open scoped Matrix TensorProduct
open LieAlgebra LieAlgebra.IsKilling LieModule

namespace TauCeti.DynkinType

universe u

section KillingCriterion

variable (t : DynkinType) (ht : t.Valid) (K : Type u) [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, every inner automorphism of `K ⊗[ℚ] t.lieAlgebra ht`
preserves its Killing form. -/
theorem killingForm_map_innerAut (g : t.innerAutGroup ht K)
    (x y : K ⊗[ℚ] t.lieAlgebra ht) :
    killingForm K (K ⊗[ℚ] t.lieAlgebra ht) (g.val • x) (g.val • y) =
      killingForm K (K ⊗[ℚ] t.lieAlgebra ht) x y :=
  LieAlgebra.killingForm_of_equiv_apply (t.innerAutLieEquiv ht K g) x y

private theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp

private theorem linearEquiv_map_sum {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (s : Finset ι) (f : ι → M) :
    e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) :=
  map_sum e f s

private theorem linearEquiv_map_neg {R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (x : M) :
    e (-x) = -e x :=
  map_neg e x

private theorem submodule_list_sum_mem {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (S : Submodule R M) {ls : List M} (h : ∀ x ∈ ls, x ∈ S) : ls.sum ∈ S := by
  induction ls with
  | nil => exact S.zero_mem
  | cons x xs ih =>
    exact S.add_mem (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem list_sum_map_neg {G : Type*} [AddCommGroup G] (ls : List G) :
    (ls.map Neg.neg).sum = -ls.sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private noncomputable def basisHeight (J : Set (Fin t.rank)) : Fin t.rank ⊕ Fin t.numRoots → ℚ
  | .inl _ => 0
  | .inr γ => t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ)

private theorem repr_bracket_eq_zero_of_height_ne (J : Set (Fin t.rank))
    (a b c : Fin t.rank ⊕ Fin t.numRoots)
    (hne : t.basisHeight ht J c ≠ t.basisHeight ht J a + t.basisHeight ht J b) :
    (t.chevalleyBasisK ht K).repr
        ⁅t.chevalleyBasisK ht K a, t.chevalleyBasisK ht K b⁆ c = 0 := by
  let B := t.chevalleyBasisK ht K
  have hrat_add : ∀ {α β γ : Fin t.numRoots},
      (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β →
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) =
        t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) +
          t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) := by
    intro α β γ hγ
    rw [← map_add]
    congr 1
    ext k
    have hk := congrFun hγ k
    simp only [Pi.add_apply] at hk
    simp only [root_rationalRootSystem, Pi.add_apply]
    exact_mod_cast hk
  have hcartan : ∀ (z : t.cartanSubalgebra ht) (γ : Fin t.numRoots),
      B.repr ((1 : K) ⊗ₜ[ℚ] (z : t.lieAlgebra ht)) (.inr γ) = 0 := by
    intro z γ
    have hrepr := congrArg (t.cartanSubalgebra ht).incl ((t.cartanBasis ht).sum_repr z)
    rw [map_sum] at hrepr
    change ∑ i, (t.cartanSubalgebra ht).incl
      (((t.cartanBasis ht).repr z) i • t.cartanBasis ht i) = (z : t.lieAlgebra ht) at hrepr
    rw [← hrepr, TensorProduct.tmul_sum, map_sum, finsupp_sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, LieSubalgebra.coe_incl, coe_cartanBasis, TensorProduct.tmul_smul,
      ← algebraMap_smul K, map_smul, smul_apply, ← t.chevalleyBasisK_inl ht K i,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne' Sum.inl_ne_inr, smul_zero]
  rcases a with i | α <;> rcases b with j | β
  · rw [t.chevalleyBasisK_inl ht K i, t.chevalleyBasisK_inl ht K j,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, LieAlgebra.Basis.lie_h_h,
      TensorProduct.tmul_zero, map_zero, zero_apply]
  · rw [t.chevalleyBasisK_inl ht K i, t.chevalleyBasisK_inr ht K β,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
      t.lie_lieBasis_h_chevalleySystem ht β i, TensorProduct.tmul_smul,
      ← algebraMap_smul K, map_smul, smul_apply, ← t.chevalleyBasisK_inr ht K β,
      Module.Basis.repr_self]
    have hne' : Sum.inr β ≠ c := by
      intro h; subst h; simp only [basisHeight, zero_add] at hne; exact hne rfl
    rw [Finsupp.single_eq_of_ne' hne', smul_zero]
  · rw [t.chevalleyBasisK_inr ht K α, t.chevalleyBasisK_inl ht K j,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, ← lie_skew,
      t.lie_lieBasis_h_chevalleySystem ht α j, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
      ← algebraMap_smul K, map_neg, map_smul, neg_apply, smul_apply,
      ← t.chevalleyBasisK_inr ht K α, Module.Basis.repr_self]
    have hne' : Sum.inr α ≠ c := by
      intro h; subst h; simp only [basisHeight, add_zero] at hne; exact hne rfl
    rw [Finsupp.single_eq_of_ne' hne', smul_zero, neg_zero]
  · rw [t.chevalleyBasisK_inr ht K α, t.chevalleyBasisK_inr ht K β,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    by_cases hsum : (t.simplyConnectedRootDatum ht).root α +
        (t.simplyConnectedRootDatum ht).root β ∈
        Set.range (t.simplyConnectedRootDatum ht).root
    · obtain ⟨γ, hγ⟩ := hsum
      rw [lie_chevalleySystem_eq_structureConstant_zsmul hγ, ← Int.cast_smul_eq_zsmul ℚ,
        TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul, smul_apply,
        ← t.chevalleyBasisK_inr ht K γ, Module.Basis.repr_self]
      have hne' : Sum.inr γ ≠ c := by
        intro h; subst h
        exact hne (hrat_add hγ)
      rw [Finsupp.single_eq_of_ne' hne', smul_zero]
    · by_cases hzero : (t.simplyConnectedRootDatum ht).root α +
          (t.simplyConnectedRootDatum ht).root β = 0
      · have hβ_eq : β = (t.simplyConnectedRootDatum ht).reflectionPerm α α := by
          apply (t.simplyConnectedRootDatum ht).root.injective
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          exact eq_neg_of_add_eq_zero_right hzero
        subst hβ_eq
        rw [t.lie_chevalleySystem_reflectionPerm_self ht α]
        rcases c with k | γ
        · exfalso
          apply hne
          simp only [basisHeight, t.parabolicHeight_root_reflectionPerm_self ht J α,
            add_neg_cancel]
        · exact hcartan _ γ
      · rw [lie_chevalleySystem_eq_zero hsum hzero, TensorProduct.tmul_zero, map_zero,
          zero_apply]

/-- Over a characteristic-zero field `K`, the Killing orthogonal complement of
`t.parabolicLieSubalgebra ht K J` is precisely the parabolic nilradical
`t.parabolicNilradical ht K J`. -/
theorem parabolicNilradical_eq_killingForm_orthogonal (J : Set (Fin t.rank)) :
    (t.parabolicNilradical ht K J).toSubmodule =
      (killingForm K (K ⊗[ℚ] t.lieAlgebra ht)).orthogonal
        (t.parabolicLieSubalgebra ht K J).toSubmodule := by
  let L := K ⊗[ℚ] t.lieAlgebra ht
  let B := t.chevalleyBasisK ht K
  have hKill : IsKilling K L :=
    (TauCeti.isKilling_baseChange_iff ℚ K (t.lieAlgebra ht)).2 (t.instIsKillingLieAlgebra ht)
  have hnondeg : (killingForm K L).Nondegenerate :=
    @IsKilling.killingForm_nondegenerate K L _ _ _ hKill
  have hgen : ∀ a b : Fin t.rank ⊕ Fin t.numRoots,
      0 ≤ t.basisHeight ht J a → 0 < t.basisHeight ht J b →
      killingForm K L (B a) (B b) = 0 := by
    intro a b ha hb
    change LinearMap.trace K L ((ad K L (B a)).comp (ad K L (B b))) = 0
    rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
    change B.repr ⁅B a, ⁅B b, B k⁆⁆ k = 0
    rw [← B.sum_repr ⁅B b, B k⁆, lie_sum, map_sum, finsupp_sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [lie_smul, map_smul, smul_apply, smul_eq_mul]
    by_cases hm : t.basisHeight ht J m = t.basisHeight ht J b + t.basisHeight ht J k
    · have hne : t.basisHeight ht J k ≠ t.basisHeight ht J a + t.basisHeight ht J m := by
        linarith
      rw [t.repr_bracket_eq_zero_of_height_ne ht K J a m k hne, mul_zero]
    · rw [t.repr_bracket_eq_zero_of_height_ne ht K J b k m hm, zero_mul]
  have hle : (t.parabolicNilradical ht K J).toSubmodule ≤
      (killingForm K L).orthogonal (t.parabolicLieSubalgebra ht K J).toSubmodule := by
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro p hp
    rw [← B.sum_repr p, ← B.sum_repr u, map_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    by_cases hb : 0 < t.basisHeight ht J b
    · rw [map_sum, LinearMap.sum_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases ha : 0 ≤ t.basisHeight ht J a
      · rw [hgen a b ha hb, mul_zero]
      · have hpa : B.repr p a = 0 := by
          rcases a with i | δ
          · exact (ha le_rfl).elim
          · exact (t.mem_parabolicLieSubalgebra_iff_repr ht K J p).mp hp δ fun hδ ↦
              ha ((t.mem_parabolicRootSet_iff ht J).mp hδ)
        rw [hpa, zero_mul]
    · have hbu : B.repr u b = 0 := by
        rcases b with i | γ
        · exact ((t.mem_parabolicNilradical_iff_repr ht K J u).mp hu).1 i
        · refine ((t.mem_parabolicNilradical_iff_repr ht K J u).mp hu).2 γ fun hγ ↦ hb ?_
          exact (t.mem_parabolicNilradicalRootSet_iff ht J).mp hγ
      rw [hbu, zero_mul]
  have hfin : Module.finrank K (t.parabolicNilradical ht K J).toSubmodule =
      Module.finrank K
        ((killingForm K L).orthogonal (t.parabolicLieSubalgebra ht K J).toSubmodule) := by
    have hsum := t.finrank_parabolicLieSubalgebra_add_finrank_parabolicNilradical ht K J
    have horth := (killingForm K L).finrank_orthogonal hnondeg
      (t.parabolicLieSubalgebra ht K J).toSubmodule
    have hle' : Module.finrank K (t.parabolicLieSubalgebra ht K J).toSubmodule ≤
        Module.finrank K L := Submodule.finrank_le _
    dsimp only [L] at horth hle' ⊢
    change Module.finrank K (t.parabolicLieSubalgebra ht K J).toSubmodule +
      Module.finrank K (t.parabolicNilradical ht K J).toSubmodule =
      Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) at hsum
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- **Intrinsic Killing-form spherical witness criterion**: over a characteristic-zero field `K`,
if there exist `φ₁, φ₂ ∈ Int(𝔤_K)` such that `φ₁ • y₁ + φ₂ • y₂ ∈ 𝔫⁺` implies `y₁ = 0 ∧ y₂ = 0`
for all `y₁, y₂ ∈ 𝔲_J`, then `t.IsLieSphericalDoubleFlag ht K J`. -/
theorem isLieSphericalDoubleFlag_of_killing_disjoint (J : Set (Fin t.rank))
    (φ₁ φ₂ : t.innerAutGroup ht K)
    (hdisj : ∀ y₁ ∈ t.parabolicNilradical ht K J, ∀ y₂ ∈ t.parabolicNilradical ht K J,
      φ₁.val • y₁ + φ₂.val • y₂ ∈ t.borelNilradical ht K → y₁ = 0 ∧ y₂ = 0) :
    t.IsLieSphericalDoubleFlag ht K J := by
  let L := K ⊗[ℚ] t.lieAlgebra ht
  have hKill : IsKilling K L :=
    (TauCeti.isKilling_baseChange_iff ℚ K (t.lieAlgebra ht)).2 (t.instIsKillingLieAlgebra ht)
  have hnondeg : (killingForm K L).Nondegenerate :=
    @IsKilling.killingForm_nondegenerate K L _ _ _ hKill
  have hsymm : (killingForm K L).IsSymm := ⟨LieModule.traceForm_comm K L L⟩
  rw [t.isLieSphericalDoubleFlag_iff_sup_and_inf ht K J]
  exact ⟨φ₁, φ₂, sup_and_inf_eq_top_of_orthogonal_disjoint (killingForm K L)
    hsymm hnondeg
    (t.borelLieSubalgebra ht K).toSubmodule
    (t.parabolicLieSubalgebra ht K J).toSubmodule
    (t.borelNilradical ht K).toSubmodule
    (t.parabolicNilradical ht K J).toSubmodule
    (t.parabolicNilradical_eq_killingForm_orthogonal ht K ∅)
    (t.parabolicNilradical_eq_killingForm_orthogonal ht K J)
    φ₁.val φ₂.val
    (t.killingForm_map_innerAut ht K φ₁) (t.killingForm_map_innerAut ht K φ₂) hdisj⟩

end KillingCriterion

section LongestWeylElement

variable (t : DynkinType) (ht : t.Valid) (K : Type u) [Field K] [CharZero K]

private theorem exists_weyl_innerAut_reflection (α : Fin t.numRoots) :
    ∃ g : t.innerAutGroup ht K,
      (∀ i : Fin t.rank, ∀ γ : Fin t.numRoots,
        (t.chevalleyBasisK ht K).repr
          (g.val • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) (.inr γ) = 0) ∧
      (∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
        g.val • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
          c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
            ((RootPairing.Equiv.reflection (t.rationalRootSystem ht) α).indexEquiv γ))) := by
  let B := t.chevalleyBasisK ht K
  refine ⟨⟨t.weylGL ht K α, t.weylGL_mem_innerAutGroup ht K α⟩, ?_, ?_⟩
  · intro i γ
    rw [t.weylGL_tmul ht K α 1 ((t.lieBasis ht).h i)]
    have hhi : (t.lieBasis ht).h i = ((t.cartanBasis ht i : t.cartanSubalgebra ht) :
        t.lieAlgebra ht) := (t.coe_cartanBasis ht i).symm
    rw [hhi]
    have hfα : t.chevalleySystem ht ((t.simplyConnectedRootDatum ht).reflectionPerm α α) ∈
        rootSpace (t.cartanSubalgebra ht)
          (-(t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))) := by
      have hm := t.chevalleySystem_mem_rootSpace ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α)
      rwa [rootEquiv_reflectionPerm_self, LieAlgebra.IsKilling.val_neg_root] at hm
    rw [(t.isSl2Triple_chevalleySystem ht α).weylAut_apply_coe_of_mem_rootSpace
      (i := t.rootEquiv ht α)
      (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
      (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero
      (t.chevalleySystem_mem_rootSpace ht α) hfα (t.cartanBasis ht i)]
    let z : t.cartanSubalgebra ht :=
      (rootSystem (t.cartanSubalgebra ht)).coreflection (t.rootEquiv ht α) (t.cartanBasis ht i)
    have hrepr := congrArg (t.cartanSubalgebra ht).incl ((t.cartanBasis ht).sum_repr z)
    rw [map_sum] at hrepr
    change ∑ j, (t.cartanSubalgebra ht).incl
      (((t.cartanBasis ht).repr z) j • t.cartanBasis ht j) = (z : t.lieAlgebra ht) at hrepr
    rw [← hrepr, TensorProduct.tmul_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LieSubalgebra.coe_incl, coe_cartanBasis, TensorProduct.tmul_smul,
      ← algebraMap_smul K, LinearEquiv.map_smul B.repr, smul_apply,
      ← t.chevalleyBasisK_inl ht K j, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne' Sum.inl_ne_inr, smul_zero]
  · intro γ
    let ε : ℤˣ := t.chevalleyWeylSign ht α γ
    refine ⟨((ε : ℤ) : K), ?_, ?_⟩
    · have hε : (ε : ℤ) ≠ 0 := Units.ne_zero ε
      exact_mod_cast hε
    · have hrefl : (RootPairing.Equiv.reflection (t.rationalRootSystem ht) α).indexEquiv γ =
          (t.simplyConnectedRootDatum ht).reflectionPerm α γ := by
        rw [← reflectionPerm_rationalRootSystem]
        exact congrArg (fun e : Fin t.numRoots ≃ Fin t.numRoots ↦ e γ)
          (RootPairing.Equiv.reflection_indexEquiv (t.rationalRootSystem ht) α)
      rw [hrefl, t.weylGL_chevalleySystem ht K α γ, Int.cast_smul_eq_zsmul]

private theorem exists_weyl_innerAut (w : (t.rationalRootSystem ht).Aut)
    (hw : w ∈ (t.rationalRootSystem ht).weylGroup) :
    ∃ g : t.innerAutGroup ht K,
      (∀ i : Fin t.rank, ∀ γ : Fin t.numRoots,
        (t.chevalleyBasisK ht K).repr
          (g.val • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) (.inr γ) = 0) ∧
      (∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
        g.val • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
          c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (w.indexEquiv γ))) := by
  let B := t.chevalleyBasisK ht K
  induction hw using RootPairing.weylGroup.induction with
  | mem α => exact t.exists_weyl_innerAut_reflection ht K α
  | one =>
    refine ⟨1, ?_, ?_⟩
    · intro i γ
      change B.repr ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) (.inr γ) = 0
      rw [← t.chevalleyBasisK_inl ht K i, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne' Sum.inl_ne_inr]
    · intro γ
      exact ⟨1, one_ne_zero, by simp⟩
  | mul x z hx hz ihx ihz =>
    obtain ⟨gx, hgxH, hgxR⟩ := ihx
    obtain ⟨gz, hgzH, hgzR⟩ := ihz
    have hsmul_x : ∀ (c : K) (u : K ⊗[ℚ] t.lieAlgebra ht),
        gx.val • (c • u) = c • (gx.val • u) := fun c u ↦ map_smul gx.val.val c u
    refine ⟨gx * gz, ?_, ?_⟩
    · intro i γ
      let v := gz.val • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)
      change B.repr (gx.val • v) (.inr γ) = 0
      rw [← B.sum_repr v, Finset.smul_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hsmul_x, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul]
      rcases k with j | δ
      · rw [t.chevalleyBasisK_inl ht K j]
        exact mul_eq_zero_of_right _ (hgxH j γ)
      · dsimp only [B, v]
        rw [hgzH i δ, zero_mul]
    · intro γ
      obtain ⟨cz, hcz, hz_eq⟩ := hgzR γ
      obtain ⟨cx, hcx, hx_eq⟩ := hgxR (z.indexEquiv γ)
      refine ⟨cz * cx, mul_ne_zero hcz hcx, ?_⟩
      have hind : (x * z).indexEquiv γ = x.indexEquiv (z.indexEquiv γ) := rfl
      rw [Subgroup.coe_mul, mul_smul, hz_eq, hsmul_x, hx_eq, smul_smul, hind]

private theorem w0_pos_eq_zero (w0 : t.innerAutGroup ht K)
    (hw0H : ∀ i : Fin t.rank, ∀ γ : Fin t.numRoots,
      (t.chevalleyBasisK ht K).repr
        (w0.val • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) (.inr γ) = 0)
    (hw0R : ∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
      w0.val • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          (((t.rationalRootSystem ht).weylGroupToPerm
            (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))) γ)))
    (x : K ⊗[ℚ] t.lieAlgebra ht) (hx : w0.val • x ∈ t.borelNilradical ht K) :
    ∀ γ : Fin t.numRoots, (t.rationalBase ht).IsPos γ →
      (t.chevalleyBasisK ht K).repr x (.inr γ) = 0 := by
  let B := t.chevalleyBasisK ht K
  let σ : Equiv.Perm (Fin t.numRoots) := (t.rationalRootSystem ht).weylGroupToPerm
    (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))
  have hsmul_w0 : ∀ (c : K) (u : K ⊗[ℚ] t.lieAlgebra ht),
      w0.val • (c • u) = c • (w0.val • u) := fun c u ↦ map_smul w0.val.val c u
  obtain ⟨_, hxR⟩ := (t.mem_parabolicNilradical_iff_repr ht K ∅ (w0.val • x)).mp hx
  intro γ hγ
  have hnotpos : ¬ (t.rationalBase ht).IsPos (σ γ) := by
    rw [TauCeti.isPos_weylGroupToPerm_longestElement_iff]
    exact not_not.mpr hγ
  have hnotmem : σ γ ∉ t.parabolicNilradicalRootSet ht ∅ := by
    rw [t.mem_parabolicNilradicalRootSet_iff ht ∅, t.parabolicHeight_empty_root ht (σ γ)]
    intro hlt
    exact hnotpos ((RootPairing.Base.isPos_iff _).mpr (by exact_mod_cast hlt))
  have h0 : B.repr (w0.val • x) (.inr (σ γ)) = 0 := hxR (σ γ) hnotmem
  rw [← B.sum_repr x, Finset.smul_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply,
    Fintype.sum_sum_type] at h0
  have hH0 : ∑ i : Fin t.rank,
      B.repr (w0.val • (B.repr x (.inl i) • B (.inl i))) (.inr (σ γ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hsmul_w0, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
      t.chevalleyBasisK_inl ht K i, hw0H i (σ γ), mul_zero]
  rw [hH0, zero_add] at h0
  obtain ⟨cγ, hcγ, hwγ⟩ := hw0R γ
  have hR : ∑ δ : Fin t.numRoots,
      B.repr (w0.val • (B.repr x (.inr δ) • B (.inr δ))) (.inr (σ γ)) =
      B.repr x (.inr γ) * cγ := by
    rw [Finset.sum_eq_single γ]
    · rw [hsmul_w0, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
        t.chevalleyBasisK_inr ht K γ, hwγ, LinearEquiv.map_smul B.repr, smul_apply,
        smul_eq_mul, ← t.chevalleyBasisK_inr ht K (σ γ), Module.Basis.repr_self,
        Finsupp.single_eq_same, mul_one]
    · intro δ _ hδγ
      obtain ⟨cδ, _, hwδ⟩ := hw0R δ
      rw [hsmul_w0, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
        t.chevalleyBasisK_inr ht K δ, hwδ, LinearEquiv.map_smul B.repr, smul_apply,
        smul_eq_mul, ← t.chevalleyBasisK_inr ht K (σ δ), Module.Basis.repr_self]
      have hne : (Sum.inr (σ δ) : Fin t.rank ⊕ Fin t.numRoots) ≠ Sum.inr (σ γ) :=
        fun h ↦ hδγ (σ.injective (Sum.inr.inj h))
      rw [Finsupp.single_eq_of_ne' hne, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ γ)).elim
  rw [hR] at h0
  exact (mul_eq_zero.mp h0).resolve_right hcγ

private theorem w0_cartan_eq_zero (w0 : t.innerAutGroup ht K)
    (hw0H : ∀ i : Fin t.rank, ∀ γ : Fin t.numRoots,
      (t.chevalleyBasisK ht K).repr
        (w0.val • ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i)) (.inr γ) = 0)
    (hw0R : ∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
      w0.val • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          (((t.rationalRootSystem ht).weylGroupToPerm
            (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))) γ)))
    (x : K ⊗[ℚ] t.lieAlgebra ht) (hx : w0.val • x ∈ t.borelNilradical ht K) :
    ∀ i : Fin t.rank, (t.chevalleyBasisK ht K).repr x (.inl i) = 0 := by
  let B := t.chevalleyBasisK ht K
  let σ : Equiv.Perm (Fin t.numRoots) := (t.rationalRootSystem ht).weylGroupToPerm
    (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))
  have hsmul_w0 : ∀ (c : K) (u : K ⊗[ℚ] t.lieAlgebra ht),
      w0.val • (c • u) = c • (w0.val • u) := fun c u ↦ map_smul w0.val.val c u
  obtain ⟨hxH, _⟩ := (t.mem_parabolicNilradical_iff_repr ht K ∅ (w0.val • x)).mp hx
  let xH : K ⊗[ℚ] t.lieAlgebra ht := ∑ i : Fin t.rank, B.repr x (.inl i) • B (.inl i)
  have hwxH : w0.val • xH = 0 := by
    apply B.repr.injective
    ext k
    rw [LinearEquiv.map_zero B.repr, zero_apply]
    rcases k with j | γ
    · have h0 := hxH j
      rw [← B.sum_repr x, Fintype.sum_sum_type, smul_add, LinearEquiv.map_add B.repr,
        add_apply] at h0
      have hR0 : B.repr (w0.val • ∑ δ : Fin t.numRoots, B.repr x (.inr δ) • B (.inr δ))
          (.inl j) = 0 := by
        rw [Finset.smul_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply]
        refine Finset.sum_eq_zero fun δ _ ↦ ?_
        obtain ⟨cδ, _, hwδ⟩ := hw0R δ
        rw [hsmul_w0, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
          t.chevalleyBasisK_inr ht K δ, hwδ, LinearEquiv.map_smul B.repr, smul_apply,
          smul_eq_mul, ← t.chevalleyBasisK_inr ht K (σ δ), Module.Basis.repr_self,
          Finsupp.single_eq_of_ne' Sum.inr_ne_inl, mul_zero, mul_zero]
      rw [hR0, add_zero] at h0
      exact h0
    · dsimp only [xH]
      rw [Finset.smul_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hsmul_w0, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
        t.chevalleyBasisK_inl ht K i, hw0H i γ, mul_zero]
  have hxH0 : xH = 0 := by
    have h := congrArg (fun z ↦ w0.val⁻¹ • z) hwxH
    simpa only [inv_smul_smul, smul_zero] using h
  intro i
  have h := congrArg (fun z ↦ B.repr z (.inl i)) hxH0
  rw [LinearEquiv.map_zero B.repr, zero_apply] at h
  dsimp only [xH] at h
  rw [linearEquiv_map_sum B.repr, finsupp_sum_apply, Finset.sum_eq_single i] at h
  · rw [LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at h
    exact h
  · intro j _ hji
    rw [LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne' (fun heq ↦ hji (Sum.inl.inj heq)), mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Over a characteristic-zero field `K`, lifting the longest Weyl element `w₀` to an inner
automorphism `w0 ∈ Int(𝔤_K)`: if `w0 • x ∈ 𝔫⁺`, then `x` has zero Cartan part and zero
positive-root coordinates. -/
theorem exists_w0_innerAut :
    ∃ w0 : t.innerAutGroup ht K,
      ∀ x : K ⊗[ℚ] t.lieAlgebra ht,
        w0.val • x ∈ t.borelNilradical ht K →
        (∀ i : Fin t.rank, (t.chevalleyBasisK ht K).repr x (.inl i) = 0) ∧
        (∀ γ : Fin t.numRoots, (t.rationalBase ht).IsPos γ →
          (t.chevalleyBasisK ht K).repr x (.inr γ) = 0) := by
  let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
  obtain ⟨w0, hw0H, hw0R⟩ := t.exists_weyl_innerAut ht K w₀.val w₀.property
  exact ⟨w0, fun x hx ↦ ⟨t.w0_cartan_eq_zero ht K w0 hw0H hw0R x hx,
    t.w0_pos_eq_zero ht K w0 hw0H hw0R x hx⟩⟩

end LongestWeylElement

section CominusculePeel

variable (t : DynkinType) (ht : t.Valid) (K : Type u) [Field K] [CharZero K]

/-- Every Killing coroot `α^∨` of `t.lieAlgebra ht` expands in the numbered Cartan basis `hᵢ`
with coefficients equal to the integral coroot coordinates of `α`. -/
theorem coroot_rootEquiv_eq_sum_h (α : Fin t.numRoots) :
    ((coroot (t.rootEquiv ht α : Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
        t.cartanSubalgebra ht) : t.lieAlgebra ht) =
      ∑ i : Fin t.rank,
        (((t.simplyConnectedRootDatum ht).coroot α i : ℤ) : ℚ) • (t.lieBasis ht).h i := by
  simpa only [Int.cast_smul_eq_zsmul ℚ] using t.coroot_rootEquiv_eq_sum ht α

private noncomputable def gradedHeightSubmodule (J : Set (Fin t.rank)) (h : ℚ) :
    Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
  Submodule.span K (t.chevalleyBasisK ht K ''
    {k : Fin t.rank ⊕ Fin t.numRoots | t.basisHeight ht J k = h})

private theorem mem_gradedHeightSubmodule_iff (J : Set (Fin t.rank)) (h : ℚ)
    (z : K ⊗[ℚ] t.lieAlgebra ht) :
    z ∈ t.gradedHeightSubmodule ht K J h ↔
      ∀ k : Fin t.rank ⊕ Fin t.numRoots, t.basisHeight ht J k ≠ h →
        (t.chevalleyBasisK ht K).repr z k = 0 := by
  rw [gradedHeightSubmodule, Module.Basis.mem_span_image]
  constructor
  · intro hz k hk
    by_contra hne
    exact hk (hz (Finsupp.mem_support_iff.mpr hne))
  · intro hz k hk
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hk) (hz k hne)

private theorem bracket_mem_gradedHeightSubmodule (J : Set (Fin t.rank))
    (α : Fin t.numRoots) (h : ℚ) (z : K ⊗[ℚ] t.lieAlgebra ht)
    (hα : t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) = 1)
    (hz : z ∈ t.gradedHeightSubmodule ht K J h) :
    ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α),
      z⁆ ∈ t.gradedHeightSubmodule ht K J (h - 1) := by
  let B := t.chevalleyBasisK ht K
  rw [t.mem_gradedHeightSubmodule_iff ht K J] at hz ⊢
  intro c hc
  let negα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
  have hnegα : t.basisHeight ht J (.inr negα) = -1 := by
    simp only [basisHeight, negα, t.parabolicHeight_root_reflectionPerm_self ht J α, hα]
  rw [← B.sum_repr z, lie_sum, map_sum, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [lie_smul, map_smul, smul_apply, smul_eq_mul]
  by_cases hk : t.basisHeight ht J k = h
  · rw [← t.chevalleyBasisK_inr ht K negα]
    have hne : t.basisHeight ht J c ≠
        t.basisHeight ht J (.inr negα) + t.basisHeight ht J k := by
      intro heq; apply hc; rw [hnegα, hk] at heq; linarith
    rw [t.repr_bracket_eq_zero_of_height_ne ht K J (.inr negα) k c hne, mul_zero]
  · rw [hz k hk, zero_mul]

private theorem exp_step_cominuscule (J : Set (Fin t.rank))
    (hcomin : ∀ γ : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = -1 ∨
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0 ∨
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 1)
    (α : Fin t.numRoots)
    (hα : t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) = 1)
    (y v₀ vm1 : K ⊗[ℚ] t.lieAlgebra ht)
    (hy : y ∈ t.gradedHeightSubmodule ht K J 1)
    (hv₀ : v₀ ∈ t.gradedHeightSubmodule ht K J 0)
    (hvm1 : vm1 ∈ t.gradedHeightSubmodule ht K J (-1)) :
    ∃ wm1 ∈ t.gradedHeightSubmodule ht K J (-1),
      t.rootExpGL ht K ((t.simplyConnectedRootDatum ht).reflectionPerm α α) 1 •
          (y + v₀ + vm1) =
        y + (v₀ + ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y⁆) + wm1 := by
  let L := K ⊗[ℚ] t.lieAlgebra ht
  let B := t.chevalleyBasisK ht K
  let V := t.gradedHeightSubmodule ht K J
  have hV_m2_zero : ∀ z : L, z ∈ V (-2) → z = 0 := by
    intro z hz
    rw [t.mem_gradedHeightSubmodule_iff ht K J] at hz
    apply B.repr.injective
    ext k
    rw [map_zero, zero_apply]
    refine hz k ?_
    rcases k with i | γ
    · simp only [basisHeight]; norm_num
    · rcases hcomin γ with h | h | h <;> simp only [basisHeight, h] <;> norm_num
  let negα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
  let e : L := (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht negα
  have h1y : ⁅e, y⁆ ∈ V 0 := by
    have := t.bracket_mem_gradedHeightSubmodule ht K J α 1 y hα hy; rwa [sub_self] at this
  have h2y : ⁅e, ⁅e, y⁆⁆ ∈ V (-1) := by
    have := t.bracket_mem_gradedHeightSubmodule ht K J α 0 ⁅e, y⁆ hα h1y; rwa [zero_sub] at this
  have h3y : ⁅e, ⁅e, ⁅e, y⁆⁆⁆ = 0 :=
    hV_m2_zero _ (by
      have := t.bracket_mem_gradedHeightSubmodule ht K J α (-1) ⁅e, ⁅e, y⁆⁆ hα h2y
      norm_num at this; exact this)
  have h1v₀ : ⁅e, v₀⁆ ∈ V (-1) := by
    have := t.bracket_mem_gradedHeightSubmodule ht K J α 0 v₀ hα hv₀; rwa [zero_sub] at this
  have h2v₀ : ⁅e, ⁅e, v₀⁆⁆ = 0 :=
    hV_m2_zero _ (by
      have := t.bracket_mem_gradedHeightSubmodule ht K J α (-1) ⁅e, v₀⁆ hα h1v₀
      norm_num at this; exact this)
  have h1vm1 : ⁅e, vm1⁆ = 0 :=
    hV_m2_zero _ (by
      have := t.bracket_mem_gradedHeightSubmodule ht K J α (-1) vm1 hα hvm1
      norm_num at this; exact this)
  let instRat : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  have hsmul_rat_V : ∀ (q : ℚ) (z : L), z ∈ V (-1) →
      (@HSMul.hSMul ℚ L L (@instHSMul ℚ L instRat.toModule.toSMul)) q z ∈ V (-1) := by
    intro q z hz
    have heq : instRat.toModule = Module.compHom L (algebraMap ℚ K) := Subsingleton.elim _ _
    have hsmul : (@HSMul.hSMul ℚ L L (@instHSMul ℚ L instRat.toModule.toSMul)) q z =
        (algebraMap ℚ K q) • z := by
      rw [heq]; rfl
    rw [hsmul]
    exact (V (-1)).smul_mem _ hz
  have hnil := (t.isNilpotent_ad_tmul_chevalleySystem ht K negα 1).exists_pow_apply_eq_zero
  have hexp_y := @TauCeti.expAd_apply_of_lie_lie_lie_eq_zero K L _ _ _
    instRat e y hnil h3y
  rw [← t.rootExpGL_smul_eq_expAd ht K negα 1 y] at hexp_y
  have hexp_v₀ := @TauCeti.expAd_apply_of_lie_lie_eq_zero K L _ _ _
    instRat e v₀ hnil h2v₀
  rw [← t.rootExpGL_smul_eq_expAd ht K negα 1 v₀] at hexp_v₀
  have hexp_vm1 := @TauCeti.expAd_apply_of_lie_eq_zero K L _ _ _
    instRat e vm1 hnil h1vm1
  rw [← t.rootExpGL_smul_eq_expAd ht K negα 1 vm1] at hexp_vm1
  refine ⟨vm1 + ⁅e, v₀⁆ +
      (@HSMul.hSMul ℚ L L (@instHSMul ℚ L instRat.toModule.toSMul)) 2⁻¹ ⁅e, ⁅e, y⁆⁆,
    (V (-1)).add_mem ((V (-1)).add_mem hvm1 h1v₀) (hsmul_rat_V 2⁻¹ _ h2y), ?_⟩
  rw [smul_add, smul_add, hexp_y, hexp_v₀, hexp_vm1]
  abel

private noncomputable def prodExp (ls : List (Fin t.numRoots)) : t.innerAutGroup ht K :=
  ls.foldr (fun α g ↦
    ⟨t.rootExpGL ht K ((t.simplyConnectedRootDatum ht).reflectionPerm α α) 1,
      t.rootExpGL_mem_innerAutGroup ht K _ 1⟩ * g) 1

private theorem prodExp_expand (J : Set (Fin t.rank))
    (hcomin : ∀ γ : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = -1 ∨
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0 ∨
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 1)
    (ls : List (Fin t.numRoots))
    (hls : ∀ α ∈ ls, t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) = 1)
    (y : K ⊗[ℚ] t.lieAlgebra ht) (hy : y ∈ t.gradedHeightSubmodule ht K J 1) :
    ∃ vm1 ∈ t.gradedHeightSubmodule ht K J (-1),
      (t.prodExp ht K ls).val • y =
        y + (ls.map fun α ↦ ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y⁆).sum + vm1 := by
  induction ls with
  | nil =>
    refine ⟨0, (t.gradedHeightSubmodule ht K J (-1)).zero_mem, ?_⟩
    change (1 : LinearMap.GeneralLinearGroup K (K ⊗[ℚ] t.lieAlgebra ht)) • y = y + 0 + 0
    simp
  | cons α rest ih =>
    have hα : t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) = 1 :=
      hls α List.mem_cons_self
    have hrest :
        ∀ β ∈ rest, t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1 :=
      fun β hβ ↦ hls β (List.mem_cons_of_mem α hβ)
    obtain ⟨vm1, hvm1, hrec⟩ := ih hrest
    have hv₀ : (rest.map fun β ↦ ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm β β), y⁆).sum ∈
        t.gradedHeightSubmodule ht K J 0 := by
      refine submodule_list_sum_mem _ fun z hz ↦ ?_
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hz
      have := t.bracket_mem_gradedHeightSubmodule ht K J β 1 y (hrest β hβ) hy
      rwa [sub_self] at this
    obtain ⟨wm1, hwm1, hstep⟩ := t.exp_step_cominuscule ht K J hcomin α hα y _ vm1 hy hv₀ hvm1
    refine ⟨wm1, hwm1, ?_⟩
    have hmul : (t.prodExp ht K (α :: rest)).val • y =
        t.rootExpGL ht K ((t.simplyConnectedRootDatum ht).reflectionPerm α α) 1 •
          ((t.prodExp ht K rest).val • y) := by
      simp only [prodExp, List.foldr_cons, Subgroup.coe_mul, mul_smul]
    rw [hmul, hrec, hstep, List.map_cons, List.sum_cons]
    abel

private theorem repr_bracket_neg_chevalley_inl
    (y : K ⊗[ℚ] t.lieAlgebra ht) (f : Fin t.numRoots → K)
    (hy : y = ∑ β : Fin t.numRoots, f β • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β))
    (α : Fin t.numRoots) (i : Fin t.rank) :
    (t.chevalleyBasisK ht K).repr
      ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y⁆ (.inl i) =
      -((((t.simplyConnectedRootDatum ht).coroot α i : ℤ) : K) * f α) := by
  let B := t.chevalleyBasisK ht K
  let negα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
  conv_lhs => rw [hy]
  rw [lie_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply, Finset.sum_eq_single α]
  · rw [lie_smul, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
      ← lie_skew, t.lie_chevalleySystem_reflectionPerm_self ht α,
      t.coroot_rootEquiv_eq_sum_h ht α, TensorProduct.tmul_neg, linearEquiv_map_neg B.repr,
      neg_apply, TensorProduct.tmul_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply,
      Finset.sum_eq_single i]
    · rw [TensorProduct.tmul_smul, ← algebraMap_smul K, LinearEquiv.map_smul B.repr,
        smul_apply, smul_eq_mul, ← t.chevalleyBasisK_inl ht K i,
        Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      simp only [map_intCast]
      ring
    · intro j _ hji
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K, LinearEquiv.map_smul B.repr,
        smul_apply, smul_eq_mul, ← t.chevalleyBasisK_inl ht K j,
        Module.Basis.repr_self,
        Finsupp.single_eq_of_ne' (fun h ↦ hji (Sum.inl.inj h)), mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro β _ hβα
    rw [lie_smul, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    by_cases hsum : (t.simplyConnectedRootDatum ht).root negα +
        (t.simplyConnectedRootDatum ht).root β ∈
        Set.range (t.simplyConnectedRootDatum ht).root
    · obtain ⟨γ, hγ⟩ := hsum
      rw [lie_chevalleySystem_eq_structureConstant_zsmul hγ, ← Int.cast_smul_eq_zsmul ℚ,
        TensorProduct.tmul_smul, ← algebraMap_smul K, LinearEquiv.map_smul B.repr,
        smul_apply, smul_eq_mul, ← t.chevalleyBasisK_inr ht K γ,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne' Sum.inr_ne_inl, mul_zero, mul_zero]
    · have hne0 : (t.simplyConnectedRootDatum ht).root negα +
          (t.simplyConnectedRootDatum ht).root β ≠ 0 := by
        intro hz
        apply hβα
        apply (t.simplyConnectedRootDatum ht).root.injective
        have hna : (t.simplyConnectedRootDatum ht).root negα =
            -(t.simplyConnectedRootDatum ht).root α := by
          simp [negα]
        rw [hna] at hz
        exact (eq_of_neg_add_eq_zero hz).symm
      rw [lie_chevalleySystem_eq_zero hsum hne0, TensorProduct.tmul_zero,
        LinearEquiv.map_zero B.repr, zero_apply, mul_zero]
  · intro hα; exact (hα (Finset.mem_univ α)).elim

private theorem repr_bracket_neg_chevalley_inr
    (y : K ⊗[ℚ] t.lieAlgebra ht) (f : Fin t.numRoots → K)
    (hy : y = ∑ β : Fin t.numRoots, f β • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β))
    (α γ : Fin t.numRoots) :
    (∑ β : Fin t.numRoots,
      if (t.simplyConnectedRootDatum ht).root β =
          (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ
      then ((t.structureConstant ht
            ((t.simplyConnectedRootDatum ht).reflectionPerm α α) β : ℤ) : K) * f β
      else 0) =
      (t.chevalleyBasisK ht K).repr
        ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
          ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y⁆ (.inr γ) := by
  let B := t.chevalleyBasisK ht K
  let negα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
  have hna : (t.simplyConnectedRootDatum ht).root negα =
      -(t.simplyConnectedRootDatum ht).root α := by simp [negα]
  conv_rhs => rw [hy]
  rw [lie_sum, linearEquiv_map_sum B.repr, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [lie_smul, LinearEquiv.map_smul B.repr, smul_apply, smul_eq_mul,
    LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  by_cases hbeq : (t.simplyConnectedRootDatum ht).root β =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ
  · simp only [eq_true hbeq, ↓reduceIte]
    have hγeq : (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root negα + (t.simplyConnectedRootDatum ht).root β := by
      rw [hna, hbeq]; abel
    rw [lie_chevalleySystem_eq_structureConstant_zsmul hγeq, ← Int.cast_smul_eq_zsmul ℚ,
      TensorProduct.tmul_smul, ← algebraMap_smul K, LinearEquiv.map_smul B.repr,
      smul_apply, smul_eq_mul, ← t.chevalleyBasisK_inr ht K γ,
      Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, map_intCast, mul_comm]
  · simp only [eq_false hbeq, ↓reduceIte]
    symm
    refine mul_eq_zero_of_right _ ?_
    by_cases hsum : (t.simplyConnectedRootDatum ht).root negα +
        (t.simplyConnectedRootDatum ht).root β ∈
        Set.range (t.simplyConnectedRootDatum ht).root
    · obtain ⟨δ, hδ⟩ := hsum
      rw [lie_chevalleySystem_eq_structureConstant_zsmul hδ, ← Int.cast_smul_eq_zsmul ℚ,
        TensorProduct.tmul_smul, ← algebraMap_smul K, LinearEquiv.map_smul B.repr,
        smul_apply, smul_eq_mul, ← t.chevalleyBasisK_inr ht K δ,
        Module.Basis.repr_self]
      have hδγ : (Sum.inr δ : Fin t.rank ⊕ Fin t.numRoots) ≠ Sum.inr γ := by
        intro h
        have heq := Sum.inr.inj h
        subst heq
        apply hbeq
        rw [hna] at hδ
        rw [hδ]; abel
      rw [Finsupp.single_eq_of_ne' hδγ, mul_zero]
    · by_cases hzero : (t.simplyConnectedRootDatum ht).root negα +
          (t.simplyConnectedRootDatum ht).root β = 0
      · have hβα : β = α := by
          apply (t.simplyConnectedRootDatum ht).root.injective
          rw [hna] at hzero
          exact (eq_of_neg_add_eq_zero hzero).symm
        subst hβα
        rw [← lie_skew, t.lie_chevalleySystem_reflectionPerm_self ht β,
          t.coroot_rootEquiv_eq_sum_h ht β, TensorProduct.tmul_neg, linearEquiv_map_neg B.repr,
          neg_apply, TensorProduct.tmul_sum, linearEquiv_map_sum B.repr,
          finsupp_sum_apply]
        rw [Finset.sum_eq_zero fun j _ ↦ ?_, neg_zero]
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K, LinearEquiv.map_smul B.repr,
          smul_apply, smul_eq_mul, ← t.chevalleyBasisK_inl ht K j,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne' Sum.inl_ne_inr, mul_zero]
      · rw [lie_chevalleySystem_eq_zero hsum hzero, TensorProduct.tmul_zero,
          LinearEquiv.map_zero B.repr, zero_apply]

/-- **Cominuscule linear-peeling criterion** for `IsLieSphericalDoubleFlag` over a
characteristic-zero field `K`: when every root has `parabolicHeight J ∈ {-1, 0, 1}`, choosing
`φ₁ = w₀` and `φ₂ = w₀ * ∏_{α ∈ S} rootExpGL (-α) 1` reduces sphericity purely to the linear
Cartan and positive-Levi equations of `∑_{α ∈ S} ⁅1 ⊗ₜ e_{-α}, y₂⁆`. -/
theorem isLieSphericalDoubleFlag_of_cominuscule_peel
    (J : Set (Fin t.rank))
    (hcomin : ∀ γ : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = -1 ∨
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0 ∨
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 1)
    (S : List (Fin t.numRoots))
    (hS_ht : ∀ α ∈ S, t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) = 1)
    (hS_indep : ∀ f : Fin t.numRoots → K,
      (∀ i : Fin t.rank,
        (S.map fun α ↦
          (((t.simplyConnectedRootDatum ht).coroot α i : ℤ) : K) * f α).sum = 0) →
      ∀ α ∈ S, f α = 0)
    (hpeel : ∀ f : Fin t.numRoots → K,
      (∀ β : Fin t.numRoots,
        t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) ≠ 1 → f β = 0) →
      (∀ α ∈ S, f α = 0) →
      (∀ γ : Fin t.numRoots, (t.rationalBase ht).IsPos γ →
        t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0 →
        (S.map fun α ↦
          ∑ β : Fin t.numRoots,
            if (t.simplyConnectedRootDatum ht).root β =
                (t.simplyConnectedRootDatum ht).root α +
                  (t.simplyConnectedRootDatum ht).root γ
            then ((t.structureConstant ht
                  ((t.simplyConnectedRootDatum ht).reflectionPerm α α) β : ℤ) : K) * f β
            else 0).sum = 0) →
      ∀ β : Fin t.numRoots,
        t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1 → f β = 0) :
    t.IsLieSphericalDoubleFlag ht K J := by
  let L := K ⊗[ℚ] t.lieAlgebra ht
  let B := t.chevalleyBasisK ht K
  let V := t.gradedHeightSubmodule ht K J
  have hrepr_list_sum : ∀ (ls : List L) (k : Fin t.rank ⊕ Fin t.numRoots),
      B.repr ls.sum k = (ls.map fun x ↦ B.repr x k).sum := by
    intro ls k
    induction ls with
    | nil => simp
    | cons x xs ih => simp [ih]
  obtain ⟨w0, hw0⟩ := t.exists_w0_innerAut ht K
  let u : t.innerAutGroup ht K := t.prodExp ht K S
  refine t.isLieSphericalDoubleFlag_of_killing_disjoint ht K J w0 (w0 * u) ?_
  intro y₁ hy₁ y₂ hy₂ hsum
  have hy_V1 : ∀ y ∈ t.parabolicNilradical ht K J, y ∈ V 1 := by
    intro y hy
    rw [t.mem_gradedHeightSubmodule_iff ht K J]
    obtain ⟨hH, hR⟩ := (t.mem_parabolicNilradical_iff_repr ht K J y).mp hy
    rintro (i | γ) hk
    · exact hH i
    · refine hR γ fun hγ ↦ hk ?_
      have hpos := (t.mem_parabolicNilradicalRootSet_iff ht J).mp hγ
      rcases hcomin γ with h | h | h
      · linarith
      · linarith
      · exact h
  have hy₁V : y₁ ∈ V 1 := hy_V1 y₁ hy₁
  have hy₂V : y₂ ∈ V 1 := hy_V1 y₂ hy₂
  have hwx : w0.val • (y₁ + u.val • y₂) ∈ t.borelNilradical ht K := by
    rw [smul_add, ← mul_smul]
    exact hsum
  obtain ⟨hCart, hPos⟩ := hw0 (y₁ + u.val • y₂) hwx
  obtain ⟨vm1, hvm1, hu_eq⟩ := t.prodExp_expand ht K J hcomin S hS_ht y₂ hy₂V
  let linSum : L := (S.map fun α ↦ ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
    ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y₂⁆).sum
  have hlin_zero : ∀ k : Fin t.rank ⊕ Fin t.numRoots,
      t.basisHeight ht J k = 0 → B.repr (y₁ + u.val • y₂) k = 0 → B.repr linSum k = 0 := by
    intro k hk h0
    rw [show u.val • y₂ = y₂ + linSum + vm1 from hu_eq] at h0
    have hy₁k : B.repr y₁ k = 0 :=
      (t.mem_gradedHeightSubmodule_iff ht K J 1 y₁).mp hy₁V k (by linarith)
    have hy₂k : B.repr y₂ k = 0 :=
      (t.mem_gradedHeightSubmodule_iff ht K J 1 y₂).mp hy₂V k (by linarith)
    have hvm1k : B.repr vm1 k = 0 :=
      (t.mem_gradedHeightSubmodule_iff ht K J (-1) vm1).mp hvm1 k (by linarith)
    simp only [LinearEquiv.map_add, add_apply, hy₁k, hy₂k, hvm1k, zero_add, add_zero] at h0
    exact h0
  let f : Fin t.numRoots → K := fun β ↦ B.repr y₂ (.inr β)
  have hf_out : ∀ β : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) ≠ 1 → f β = 0 :=
    fun β hβ ↦ (t.mem_gradedHeightSubmodule_iff ht K J 1 y₂).mp hy₂V (.inr β) hβ
  have hy₂_sum :
      y₂ = ∑ β : Fin t.numRoots, f β • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht β) := by
    rw [← B.sum_repr y₂, Fintype.sum_sum_type]
    have hH0 : ∑ i : Fin t.rank, B.repr y₂ (.inl i) • B (.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [((t.mem_parabolicNilradical_iff_repr ht K J y₂).mp hy₂).1 i, zero_smul]
    rw [hH0, zero_add]
    refine Finset.sum_congr rfl fun β _ ↦ by rw [t.chevalleyBasisK_inr ht K β]
  have hS_zero : ∀ α ∈ S, f α = 0 := by
    refine hS_indep f fun i ↦ ?_
    have h0 := hlin_zero (.inl i) rfl (hCart i)
    dsimp only [linSum] at h0
    rw [hrepr_list_sum, List.map_map] at h0
    have hmap : S.map (fun α ↦ B.repr ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y₂⁆ (.inl i)) =
        (S.map fun α ↦ (((t.simplyConnectedRootDatum ht).coroot α i : ℤ) : K) * f α).map
          Neg.neg := by
      rw [List.map_map]
      exact List.map_congr_left fun α _ ↦
        t.repr_bracket_neg_chevalley_inl ht K y₂ f hy₂_sum α i
    change (S.map (fun α ↦ B.repr ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y₂⁆ (.inl i))).sum = 0 at h0
    rw [hmap, list_sum_map_neg] at h0
    exact neg_eq_zero.mp h0
  have hf_zero : ∀ β : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1 → f β = 0 := by
    refine hpeel f hf_out hS_zero fun γ hγ_pos hγ_ht ↦ ?_
    have h0 := hlin_zero (.inr γ) hγ_ht (hPos γ hγ_pos)
    dsimp only [linSum] at h0
    rw [hrepr_list_sum, List.map_map] at h0
    change (S.map fun α ↦ B.repr ⁅(1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht
      ((t.simplyConnectedRootDatum ht).reflectionPerm α α), y₂⁆ (.inr γ)).sum = 0 at h0
    refine Eq.trans ?_ h0
    congr 1
    exact List.map_congr_left fun α _ ↦
      t.repr_bracket_neg_chevalley_inr ht K y₂ f hy₂_sum α γ
  have hy₂0 : y₂ = 0 := by
    apply B.repr.injective
    ext k
    rw [LinearEquiv.map_zero B.repr, zero_apply]
    rcases k with i | β
    · exact ((t.mem_parabolicNilradical_iff_repr ht K J y₂).mp hy₂).1 i
    · by_cases hβ : t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1
      · exact hf_zero β hβ
      · exact hf_out β hβ
  refine ⟨?_, hy₂0⟩
  rw [hy₂0, smul_zero, add_zero] at hwx
  have h1pos := (hw0 y₁ hwx).2
  apply B.repr.injective
  ext k
  rw [LinearEquiv.map_zero B.repr, zero_apply]
  rcases k with i | γ
  · exact ((t.mem_parabolicNilradical_iff_repr ht K J y₁).mp hy₁).1 i
  · by_cases hγ : γ ∈ t.parabolicNilradicalRootSet ht J
    · refine h1pos γ ?_
      by_contra hnp
      have hle := t.parabolicHeight_root_nonpos_of_not_isPos ht J hnp
      have hgt := (t.mem_parabolicNilradicalRootSet_iff ht J).mp hγ
      linarith
    · exact ((t.mem_parabolicNilradical_iff_repr ht K J y₁).mp hy₁).2 γ hγ

/-- One computable peeling step: `(g, a, b)` peels `b` from `a ∈ S` via positive Levi root `g`,
provided every other `(a', b')` with `a' ∈ S` and `b' = a' + g` already lies in `killed`. -/
@[expose] def checkPeelStep {N r : ℕ} (vec : Fin N → (Fin r → ℤ)) (node : Fin r)
    (S killed : List (Fin N)) (g a b : Fin N) : Bool :=
  (vec g node == 0) &&
  (a ∈ S) &&
  (vec b == vec a + vec g) &&
  S.all fun a' ↦ (List.finRange N).all fun b' ↦
    (vec b' != vec a' + vec g) || (b' == b) || (b' ∈ killed)

/-- Execute a list of peeling steps starting from `killed`, returning the accumulated killed set. -/
@[expose] def runPeelSteps {N r : ℕ} (vec : Fin N → (Fin r → ℤ)) (node : Fin r)
    (S killed : List (Fin N)) : List (Fin N × Fin N × Fin N) → Option (List (Fin N))
  | [] => some killed
  | (g, a, b) :: rest =>
      if checkPeelStep vec node S killed g a b then
        runPeelSteps vec node S (b :: killed) rest
      else none

/-- Full computable verification that `steps` peels every root of `U_J` (`vec b node = 1`). -/
@[expose] def checkPeelData {N r : ℕ} (vec : Fin N → (Fin r → ℤ)) (node : Fin r)
    (S : List (Fin N)) (steps : List (Fin N × Fin N × Fin N)) : Bool :=
  match runPeelSteps vec node S S steps with
  | none => false
  | some finalKilled =>
      (List.finRange N).all fun b ↦ (vec b node != 1) || (b ∈ finalKilled)

/-- Over a characteristic-zero field `K`, soundness of the computable peeling checker
`checkPeelData`: whenever `checkPeelData = true`, every function `f` vanishing on `S` and
satisfying the positive-Levi equations vanishes on all `U_J` roots (roots of height `1`). -/
theorem peel_of_checkPeelData {N : ℕ} (J : Set (Fin t.rank)) (node : Fin t.rank)
    (posIdx : Fin N → Fin t.numRoots) (vec : Fin N → (Fin t.rank → ℤ))
    (hpos_inj : Function.Injective posIdx)
    (hpos_isPos : ∀ i : Fin N, (t.rationalBase ht).IsPos (posIdx i))
    (hpos_ht : ∀ i : Fin N,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root (posIdx i)) = (vec i node : ℚ))
    (hpos_surj : ∀ β : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1 →
        ∃ b : Fin N, posIdx b = β)
    (hadd_iff : ∀ a b c : Fin N,
      (t.simplyConnectedRootDatum ht).root (posIdx c) =
        (t.simplyConnectedRootDatum ht).root (posIdx a) +
          (t.simplyConnectedRootDatum ht).root (posIdx b) ↔
      vec c = vec a + vec b)
    (S : List (Fin N)) (hS_nd : S.Nodup)
    (hS_ht : ∀ a ∈ S, vec a node = 1)
    (steps : List (Fin N × Fin N × Fin N))
    (hcheck : checkPeelData vec node S steps = true)
    (f : Fin t.numRoots → K)
    (hfS : ∀ a ∈ S, f (posIdx a) = 0)
    (heq : ∀ γ : Fin t.numRoots, (t.rationalBase ht).IsPos γ →
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) = 0 →
      ((S.map posIdx).map fun α ↦
        ∑ β : Fin t.numRoots,
          if (t.simplyConnectedRootDatum ht).root β =
              (t.simplyConnectedRootDatum ht).root α +
                (t.simplyConnectedRootDatum ht).root γ
          then ((t.structureConstant ht
                ((t.simplyConnectedRootDatum ht).reflectionPerm α α) β : ℤ) : K) * f β
          else 0).sum = 0) :
    ∀ β : Fin t.numRoots,
      t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1 → f β = 0 := by
  have hrun : ∀ (st : List (Fin N × Fin N × Fin N)) (killed finalKilled : List (Fin N)),
      runPeelSteps vec node S killed st = some finalKilled →
      (∀ x ∈ killed, f (posIdx x) = 0) →
      ∀ x ∈ finalKilled, f (posIdx x) = 0 := by
    intro st
    induction st with
    | nil =>
      intro killed finalKilled h hk
      simp only [runPeelSteps, Option.some.injEq] at h
      subst h; exact hk
    | cons gab rest ih =>
      rcases gab with ⟨g, a, b⟩
      intro killed finalKilled h hk
      simp only [runPeelSteps] at h
      split at h
      · rename_i hstep
        have hstep' : (vec g node = 0 ∧ a ∈ S ∧ vec b = vec a + vec g) ∧
            ∀ a' ∈ S, ∀ b' : Fin N, vec b' = vec a' + vec g → b' = b ∨ b' ∈ killed := by
          simp only [checkPeelStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true, bne_iff_ne, List.mem_finRange, true_implies] at hstep
          refine ⟨⟨hstep.1.1.1, hstep.1.1.2, hstep.1.2⟩, fun a' ha' b' hb' ↦ ?_⟩
          have h1 := hstep.2 a' ha' b'
          rcases h1 with (hne | hbb) | hmem
          · exact (hne hb').elim
          · exact Or.inl hbb
          · exact Or.inr hmem
        obtain ⟨⟨hg0, haS, hbag⟩, huniq⟩ := hstep'
        have hfb : f (posIdx b) = 0 := by
          have hg_ht : t.parabolicHeight ht J ((t.rationalRootSystem ht).root (posIdx g)) = 0 := by
            rw [hpos_ht g, hg0, Int.cast_zero]
          have h0 := heq (posIdx g) (hpos_isPos g) hg_ht
          rw [List.map_map] at h0
          let term : Fin N → K := fun a' ↦
            ∑ β : Fin t.numRoots,
              if (t.simplyConnectedRootDatum ht).root β =
                  (t.simplyConnectedRootDatum ht).root (posIdx a') +
                    (t.simplyConnectedRootDatum ht).root (posIdx g)
              then ((t.structureConstant ht
                    ((t.simplyConnectedRootDatum ht).reflectionPerm (posIdx a') (posIdx a')) β :
                      ℤ) : K) * f β
              else 0
          change (S.map term).sum = 0 at h0
          have hterm_ne : ∀ a' ∈ S, a' ≠ a → term a' = 0 := by
            intro a' ha' hne
            refine Finset.sum_eq_zero fun β _ ↦ ?_
            split_ifs with hβ
            · have hβ_ht : t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) = 1 := by
                have hrat : (t.rationalRootSystem ht).root β =
                    (t.rationalRootSystem ht).root (posIdx a') +
                      (t.rationalRootSystem ht).root (posIdx g) := by
                  ext k
                  have hβk := congrFun hβ k
                  simp only [Pi.add_apply] at hβk
                  simp only [root_rationalRootSystem, Pi.add_apply]
                  exact_mod_cast hβk
                rw [hrat, map_add, hpos_ht a', hS_ht a' ha', hg_ht, Int.cast_one, add_zero]
              obtain ⟨b', rfl⟩ := hpos_surj β hβ_ht
              have hb'eq : vec b' = vec a' + vec g := (hadd_iff a' g b').mp hβ
              rcases huniq a' ha' b' hb'eq with hbb | hb'k
              · exfalso
                rw [hbb] at hβ
                have haeq : (t.simplyConnectedRootDatum ht).root (posIdx a') =
                    (t.simplyConnectedRootDatum ht).root (posIdx a) := by
                  have h1 : (t.simplyConnectedRootDatum ht).root (posIdx b) =
                      (t.simplyConnectedRootDatum ht).root (posIdx a) +
                        (t.simplyConnectedRootDatum ht).root (posIdx g) :=
                    (hadd_iff a g b).mpr hbag
                  have h2 := hβ.symm.trans h1
                  exact add_right_cancel h2
                exact hne (hpos_inj ((t.simplyConnectedRootDatum ht).root.injective haeq))
              · rw [hk b' hb'k, mul_zero]
            · rfl
          have hterm_a : term a =
              ((t.structureConstant ht
                ((t.simplyConnectedRootDatum ht).reflectionPerm (posIdx a) (posIdx a))
                (posIdx b) : ℤ) : K) * f (posIdx b) := by
            dsimp only [term]
            rw [Finset.sum_eq_single (posIdx b)]
            · simp only [eq_true ((hadd_iff a g b).mpr hbag), ↓reduceIte]
            · intro β _ hβne
              split_ifs with hβ
              · exfalso
                exact hβne ((t.simplyConnectedRootDatum ht).root.injective
                  (hβ.trans ((hadd_iff a g b).mpr hbag).symm))
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hsum_single : (S.map term).sum = term a := by
            have hmem := List.mem_iff_append.mp haS
            obtain ⟨l₁, l₂, rfl⟩ := hmem
            have hnd := List.nodup_append.mp hS_nd
            have h1 : (l₁.map term).sum = 0 := by
              refine List.sum_eq_zero fun x hx ↦ ?_
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hx
              exact hterm_ne a' (List.mem_append_left _ ha')
                (fun heq ↦ (hnd.2.2 a' ha' a (List.mem_cons_self)) heq)
            have h2 : (l₂.map term).sum = 0 := by
              refine List.sum_eq_zero fun x hx ↦ ?_
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hx
              exact hterm_ne a' (List.mem_append_right _ (List.mem_cons_of_mem a ha'))
                (fun heq ↦ ((List.nodup_cons.mp hnd.2.1).1) (heq ▸ ha'))
            simp [List.map_append, List.sum_append, h1, h2]
          rw [hsum_single, hterm_a] at h0
          have hsc_ne : ((t.structureConstant ht
              ((t.simplyConnectedRootDatum ht).reflectionPerm (posIdx a) (posIdx a))
              (posIdx b) : ℤ) : K) ≠ 0 := by
            have hne0 : t.structureConstant ht
                ((t.simplyConnectedRootDatum ht).reflectionPerm (posIdx a) (posIdx a))
                (posIdx b) ≠ 0 := by
              refine t.structureConstant_ne_zero (ht := ht) ⟨posIdx g, ?_⟩
              have hna : (t.simplyConnectedRootDatum ht).root
                  ((t.simplyConnectedRootDatum ht).reflectionPerm (posIdx a) (posIdx a)) =
                  -(t.simplyConnectedRootDatum ht).root (posIdx a) := by simp
              rw [hna, (hadd_iff a g b).mpr hbag]; abel
            exact_mod_cast hne0
          exact (mul_eq_zero.mp h0).resolve_left hsc_ne
        refine ih (b :: killed) finalKilled h fun x hx ↦ ?_
        rcases List.mem_cons.mp hx with rfl | hxk
        · exact hfb
        · exact hk x hxk
      · simp at h
  simp only [checkPeelData] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i finalKilled hrun_eq
    have hkill := hrun steps S finalKilled hrun_eq hfS
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
      List.mem_finRange, true_implies] at hcheck
    intro β hβ
    obtain ⟨b, rfl⟩ := hpos_surj β hβ
    have hb1 : vec b node = 1 := by
      rw [hpos_ht b] at hβ
      exact_mod_cast hβ
    rcases hcheck b with hne | hmem
    · exact (hne hb1).elim
    · exact hkill b hmem

end CominusculePeel

section WeylWordGenerator

/-- Apply a word of simple reflections (from right to left) to simple root `i`. -/
noncomputable def weylWord (t : DynkinType) (ht : t.Valid) :
    List (Fin t.rank) → Fin t.rank → Fin t.numRoots
  | [], i => t.simpleIndex ht i
  | s :: rest, i =>
      (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht s)
        (weylWord t ht rest i)

/-- Computable coroot vector of `weylWord t ht w i` computed solely from the Cartan matrix `A`. -/
@[expose] def evalWeylCoroot {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    List (Fin r) → Fin r → (Fin r → ℤ)
  | [], i => Pi.single i 1
  | s :: rest, i =>
      let v := evalWeylCoroot A rest i
      v - (A s ⬝ᵥ v) • Pi.single s 1

/-- The integral coroot of `weylWord t ht w i` equals the computable vector
`evalWeylCoroot t.cartanMatrix w i`. -/
@[simp] theorem coroot_weylWord (t : DynkinType) (ht : t.Valid) (w : List (Fin t.rank))
    (i : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).coroot (weylWord t ht w i) =
      evalWeylCoroot t.cartanMatrix w i := by
  induction w with
  | nil =>
    simp only [weylWord, evalWeylCoroot, coroot_simpleIndex]
  | cons s rest ih =>
    simp only [weylWord, evalWeylCoroot]
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
      t.coroot_simpleIndex ht s, ← RootPairing.root_coroot_eq_pairing,
      t.toLinearMap_simplyConnectedRootDatum_apply_apply ht, t.root_simpleIndex ht s, ih]

end WeylWordGenerator

end TauCeti.DynkinType
