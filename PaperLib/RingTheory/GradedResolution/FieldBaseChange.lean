/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Depth.Grade
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.MvPolynomial.Ideal

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Monomial Subquotient Bases and Field Base Change for Grade

Linear-algebraic basis decomposition of monomial subquotients `I / (I ⊓ J)`, preservation of
monomial ideals and weakly regular sequences under scalar extension, and monotonicity of grade at
the irrelevant maximal ideal along arbitrary field extensions `K ↪ L`:

- **Monomial basis equivalence** (`PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp`,
  `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_apply`,
  `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_symm_apply`,
  `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_mk_monomial`): for any monomial ideals
  `I, J` in `MvPolynomial V F` over a commutative ring `F`, the `F`-module `I / (I ⊓ J)`
  identifies with finitely supported `F`-valued functions on the exponent set
  `{α : V →₀ ℕ | monomial α 1 ∈ I ∧ monomial α 1 ∉ J}`.
- **Monomial ideal extension** (`PaperLib.MvPolynomial.monomial_mem_map_algebraMap_iff`,
  `PaperLib.MvPolynomial.isMonomialIdeal_map_algebraMap`): extending scalars along any
  commutative semiring algebra map `K →+* L` preserves monomial ideals and (when `Nontrivial L`)
  monomial membership.
- **Weakly regular sequences under flat base change**
  (`PaperLib.TensorProduct.lTensorModule`, `PaperLib.TensorProduct.lTensorModule_smul_tmul`,
  `PaperLib.RingTheory.Sequence.isWeaklyRegular_lTensor`): tensoring on the left with a
  flat `K`-module `L` preserves weakly regular sequences for any `S`-module `N`.
- **Field base-change monotonicity for grade**
  (`PaperLib.MvPolynomial.depth_idealOfVars_baseChange`): for any field extension
  `[Field K] [Field L] [Algebra K L]` and finite variable type `V`, extending scalars gives
  `depth_𝔪 (I / (I ⊓ J)) ≤ depth_{𝔪_L} (I_L / (I_L ⊓ J_L))`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp`,
  `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_apply`,
  `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_symm_apply`,
  `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_mk_monomial`
* `PaperLib.MvPolynomial.monomial_mem_map_algebraMap_iff`,
  `PaperLib.MvPolynomial.isMonomialIdeal_map_algebraMap`
* `PaperLib.TensorProduct.lTensorModule`, `PaperLib.TensorProduct.lTensorModule_smul_tmul`,
  `PaperLib.RingTheory.Sequence.isWeaklyRegular_lTensor`
* `PaperLib.MvPolynomial.depth_idealOfVars_baseChange`

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1998.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2011.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987.
* Dorin Popescu, Andrei Zarojanu, *Depth of some special monomial ideals*, arXiv:1301.5171
  (2013) (source licensed under CC-PDDC).
-/

public section

open scoped BigOperators Pointwise TensorProduct

universe u v w

namespace PaperLib

/-! ### 1. Monomial-basis equivalence for monomial subquotients -/

namespace MvPolynomial

open _root_.MvPolynomial

section MonomialBasis

private noncomputable def monomialSubquotientToF {F : Type u} {V : Type v} [CommRing F]
    {I J : Ideal (MvPolynomial V F)} :
    (I : Submodule (MvPolynomial V F) (MvPolynomial V F)) →ₗ[F]
      (↥{α : V →₀ ℕ | monomial α (1 : F) ∈ I ∧ monomial α (1 : F) ∉ J} →₀ F) where
  toFun f :=
    { support := f.val.support.preimage Subtype.val Subtype.val_injective.injOn
      toFun := fun α ↦ f.val.coeff α.val
      mem_support_toFun := fun α ↦ by simp [mem_support_iff] }
  map_add' f g := by
    ext α
    change (f.val + g.val).coeff α.val = f.val.coeff α.val + g.val.coeff α.val
    simp
  map_smul' c f := by
    ext α
    simp [smul_eq_C_mul, coeff_C_mul]

private noncomputable def monomialSubquotientFwd {F : Type u} {V : Type v} [CommRing F]
    {I J : Ideal (MvPolynomial V F)} (hJ : IsMonomialIdeal J) :
    ((I : Submodule (MvPolynomial V F) (MvPolynomial V F)) ⧸
        Submodule.comap (I : Submodule (MvPolynomial V F) (MvPolynomial V F)).subtype
          (J : Submodule (MvPolynomial V F) (MvPolynomial V F))) →ₗ[F]
      (↥{α : V →₀ ℕ | monomial α (1 : F) ∈ I ∧ monomial α (1 : F) ∉ J} →₀ F) :=
  let S := MvPolynomial V F
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  (Jsub.restrictScalars F).liftQ (monomialSubquotientToF (I := I) (J := J)) fun ⟨f, _⟩ hfJ ↦ by
    have hfJ' : f ∈ J := hfJ
    rw [LinearMap.mem_ker]
    ext α
    change f.coeff α.val = 0
    by_contra hne
    exact α.property.2 (hJ.mem_iff.mp hfJ' α.val (mem_support_iff.mpr hne))

/-- Over any commutative ring `F`, the `F`-module `I / (I ⊓ J)` for monomial ideals `I, J` in
`MvPolynomial V F` is linearly equivalent to finitely supported functions on the exponents
`α : V →₀ ℕ` with `monomial α 1 ∈ I` and `monomial α 1 ∉ J`. -/
noncomputable def monomialSubquotientEquivFinsupp {F : Type u} {V : Type v} [CommRing F]
    {I J : Ideal (MvPolynomial V F)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    ((I : Submodule (MvPolynomial V F) (MvPolynomial V F)) ⧸
        Submodule.comap (I : Submodule (MvPolynomial V F) (MvPolynomial V F)).subtype
          (J : Submodule (MvPolynomial V F) (MvPolynomial V F))) ≃ₗ[F]
      (↥{α : V →₀ ℕ | monomial α (1 : F) ∈ I ∧ monomial α (1 : F) ∉ J} →₀ F) := by
  classical
  let S := MvPolynomial V F
  let A := {α : V →₀ ℕ | monomial α (1 : F) ∈ I ∧ monomial α (1 : F) ∉ J}
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  let toF := monomialSubquotientToF (F := F) (V := V) (I := I) (J := J)
  let fwd := monomialSubquotientFwd (F := F) (V := V) (I := I) hJ
  let invFun : (↥A →₀ F) →ₗ[F] ((I : Submodule S S) ⧸ Jsub) :=
    { toFun := fun c ↦ Submodule.Quotient.mk ⟨c.sum fun α a ↦ monomial α.val a,
        I.sum_mem fun α _ ↦ by
          dsimp only
          rw [← mul_one (c α), ← C_mul_monomial]
          exact I.mul_mem_left (C (c α)) α.property.1⟩
      map_add' := fun c₁ c₂ ↦ by
        congr 1; apply Subtype.ext
        change (c₁ + c₂).sum (fun α a ↦ monomial α.val a) =
          (c₁.sum fun α a ↦ monomial α.val a) + (c₂.sum fun α a ↦ monomial α.val a)
        exact Finsupp.sum_add_index' (fun _ ↦ monomial_zero)
          (fun _ _ _ ↦ map_add (monomial _) _ _)
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply]
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        change (r • c).sum (fun α a ↦ monomial α.val a) = r • c.sum fun α a ↦ monomial α.val a
        rw [Finsupp.sum_smul_index' (fun _ ↦ monomial_zero), Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only
        rw [smul_monomial] }
  refine
    { toLinearMap := fwd
      invFun := invFun
      left_inv := fun y ↦ by
        induction y using Submodule.Quotient.induction_on with | H x =>
        symm
        change Submodule.Quotient.mk x = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change x.val - ((toF x).sum fun α a ↦ monomial α.val a) ∈ J
        have hdiff : x.val - ((toF x).sum fun α a ↦ monomial α.val a) =
            ∑ m ∈ x.val.support, if m ∈ A then 0 else monomial m (x.val.coeff m) := by
          conv_lhs => rw [x.val.as_sum]
          have hsum_A : ((toF x).sum fun α a ↦ monomial α.val a) =
              ∑ m ∈ x.val.support, if m ∈ A then monomial m (x.val.coeff m) else 0 := by
            rw [Finsupp.sum]
            have himg : x.val.support.filter (· ∈ A) = (toF x).support.image Subtype.val := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_image, Finsupp.mem_support_iff]
              refine ⟨fun ⟨hm, hmA⟩ ↦ ⟨⟨m, hmA⟩, mem_support_iff.mp hm, rfl⟩,
                fun ⟨α, hα, heq⟩ ↦ heq ▸ ⟨mem_support_iff.mpr hα, α.property⟩⟩
            rw [← Finset.sum_filter, himg,
              Finset.sum_image (fun a _ b _ hab ↦ Subtype.val_injective hab)]
            rfl
          rw [hsum_A, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> simp
        rw [hdiff]
        refine J.sum_mem fun m hm ↦ ?_
        split_ifs with hmA
        · exact J.zero_mem
        · have hmI : monomial m (1 : F) ∈ I := hI.mem_iff.mp x.property m hm
          have hmJ : monomial m (1 : F) ∈ J := by
            by_contra hnot
            exact hmA ⟨hmI, hnot⟩
          rw [← mul_one (x.val.coeff m), ← C_mul_monomial]
          exact J.mul_mem_left _ hmJ
      right_inv := fun c ↦ by
        change fwd (invFun c) = c
        ext α
        change (c.sum fun β b ↦ monomial β.val b).coeff α.val = c α
        rw [Finsupp.sum, coeff_sum]
        by_cases hα : α ∈ c.support
        · rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hβα; simp [Subtype.coe_injective.ne hβα.symm]
          · exact fun hnot ↦ absurd hα hnot
        · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hα]
          intro β hβ
          have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
          simp [Subtype.coe_injective.ne hne.symm] }

/-- Forward coordinate evaluation of `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp`. -/
@[simp, grind =]
theorem monomialSubquotientEquivFinsupp_apply {F : Type u} {V : Type v} [CommRing F]
    {I J : Ideal (MvPolynomial V F)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    (x : (I : Submodule (MvPolynomial V F) (MvPolynomial V F)))
    (α : ↥{α : V →₀ ℕ | monomial α (1 : F) ∈ I ∧ monomial α (1 : F) ∉ J}) :
    monomialSubquotientEquivFinsupp hI hJ (Submodule.Quotient.mk x) α = x.val.coeff α.val := by
  rfl

/-- Inverse evaluation of `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp` on finitely
supported coefficients. -/
theorem monomialSubquotientEquivFinsupp_symm_apply {F : Type u} {V : Type v} [CommRing F]
    {I J : Ideal (MvPolynomial V F)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    (c : ↥{α : V →₀ ℕ | monomial α (1 : F) ∈ I ∧ monomial α (1 : F) ∉ J} →₀ F) :
    (monomialSubquotientEquivFinsupp hI hJ).symm c =
      Submodule.Quotient.mk ⟨c.sum fun α a ↦ monomial α.val a,
        I.sum_mem fun α _ ↦ by
          dsimp only
          rw [← mul_one (c α), ← C_mul_monomial]
          exact I.mul_mem_left (C (c α)) α.property.1⟩ := by
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp` on the class of a
monomial. -/
theorem monomialSubquotientEquivFinsupp_mk_monomial {F : Type u} {V : Type v} [CommRing F]
    {I J : Ideal (MvPolynomial V F)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    {α : V →₀ ℕ} (hαI : monomial α (1 : F) ∈ I) (hαJ : monomial α (1 : F) ∉ J) :
    monomialSubquotientEquivFinsupp hI hJ
        (Submodule.Quotient.mk ⟨monomial α (1 : F), hαI⟩) =
      Finsupp.single ⟨α, hαI, hαJ⟩ (1 : F) := by
  classical
  ext β
  rw [monomialSubquotientEquivFinsupp_apply, coeff_monomial, Finsupp.single_apply]
  simp [Subtype.ext_iff]

end MonomialBasis

/-! ### 2. Monomial ideal preservation under scalar extension -/

section MonomialIdealBaseChange

private lemma map_algebraMap_eq_span_monomial {K L V : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    I.map (MvPolynomial.map (algebraMap K L)) =
      Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : L)) ''
        {β : V →₀ ℕ | monomial β (1 : K) ∈ I}) := by
  conv_lhs => rw [hI.eq_span_monomial]
  rw [Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp [map_monomial]⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨monomial β (1 : K), ⟨β, hβ, rfl⟩, by simp [map_monomial]⟩

/-- Scalar extension of a monomial ideal `I` along an algebra map `K →+* L` (with `Nontrivial L`)
preserves monic monomial membership: `monomial α 1 ∈ I.map (MvPolynomial.map (algebraMap K L))`
if and only if `monomial α 1 ∈ I`. -/
theorem monomial_mem_map_algebraMap_iff {K L V : Type*} [CommSemiring K] [CommSemiring L]
    [Nontrivial L] [Algebra K L] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (α : V →₀ ℕ) :
    monomial α (1 : L) ∈ I.map (MvPolynomial.map (algebraMap K L)) ↔
      monomial α (1 : K) ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ by
    simpa [map_monomial] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K L)) hmem⟩
  rw [map_algebraMap_eq_span_monomial hI, mem_ideal_span_monomial_image] at hmem
  have hsupp : α ∈ (monomial α (1 : L)).support := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  obtain ⟨β, hβ, hβα⟩ := hmem α hsupp
  have hmul : monomial (α - β) (1 : K) * monomial β (1 : K) = monomial α (1 : K) := by
    rw [monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hβα]
  exact hmul ▸ I.mul_mem_left _ hβ

/-- Extending scalars of a monomial ideal along `MvPolynomial.map (algebraMap K L)` yields a
monomial ideal. -/
theorem isMonomialIdeal_map_algebraMap {K L V : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    IsMonomialIdeal (I.map (MvPolynomial.map (algebraMap K L))) := by
  rw [map_algebraMap_eq_span_monomial hI]
  exact isMonomialIdeal_span_monomial_image _

end MonomialIdealBaseChange

end MvPolynomial

/-! ### 3. Weakly regular sequences under flat tensor product and ring extension -/

namespace TensorProduct

section RightScalarModule

private noncomputable def tensorSMulAct {K S M : Type*} [CommSemiring K] [Semiring S] [Algebra K S]
    [AddCommMonoid M] [Module K M] [Module S M] [IsScalarTower K S M] (r : S) : M →ₗ[K] M where
  toFun m := r • m
  map_add' x y := smul_add r x y
  map_smul' c x := by
    rw [RingHom.id_apply, ← algebraMap_smul S c x, ← algebraMap_smul S c (r • x), ← mul_smul,
      ← mul_smul, Algebra.commutes]

/-- Left `S`-module structure on `L ⊗[K] M` acting on the right tensor factor `M` when `S` and `L`
are `K`-algebras (or `K`-modules) and `M` is a compatible `(K, S)`-module. -/
@[instance_reducible]
noncomputable def lTensorModule (K L S M : Type*) [CommSemiring K] [AddCommMonoid L] [Module K L]
    [Semiring S] [Algebra K S] [AddCommMonoid M] [Module K M] [Module S M]
    [IsScalarTower K S M] : Module S (L ⊗[K] M) where
  smul r x := (tensorSMulAct (K := K) r).lTensor L x
  one_smul x := by
    have h1 : tensorSMulAct (K := K) (M := M) (1 : S) = LinearMap.id := by
      ext m; simp [tensorSMulAct]
    change ((tensorSMulAct (K := K) (M := M) (1 : S)).lTensor L) x = x
    rw [h1, LinearMap.lTensor_id]; rfl
  mul_smul r₁ r₂ x := by
    have hm : tensorSMulAct (K := K) (M := M) (r₁ * r₂) =
        (tensorSMulAct (K := K) r₁).comp (tensorSMulAct (K := K) r₂) := by
      ext m; simp [tensorSMulAct, mul_smul]
    change ((tensorSMulAct (K := K) (M := M) (r₁ * r₂)).lTensor L) x = _
    rw [hm, LinearMap.lTensor_comp]; rfl
  smul_zero r := map_zero ((tensorSMulAct (K := K) r).lTensor L)
  smul_add r x y := map_add ((tensorSMulAct (K := K) r).lTensor L) x y
  add_smul r₁ r₂ x := by
    have ha : tensorSMulAct (K := K) (M := M) (r₁ + r₂) =
        tensorSMulAct (K := K) r₁ + tensorSMulAct (K := K) r₂ := by
      ext m; simp [tensorSMulAct, add_smul]
    change ((tensorSMulAct (K := K) (M := M) (r₁ + r₂)).lTensor L) x = _
    rw [ha, LinearMap.lTensor_add]; rfl
  zero_smul x := by
    have hz : tensorSMulAct (K := K) (M := M) (0 : S) = 0 := by ext m; simp [tensorSMulAct]
    change ((tensorSMulAct (K := K) (M := M) (0 : S)).lTensor L) x = 0
    rw [hz, LinearMap.lTensor_zero]; rfl

/-- Action of `PaperLib.TensorProduct.lTensorModule` on pure tensors `l ⊗ₜ[K] m`. -/
theorem lTensorModule_smul_tmul (K L S M : Type*) [CommSemiring K] [AddCommMonoid L] [Module K L]
    [Semiring S] [Algebra K S] [AddCommMonoid M] [Module K M] [Module S M]
    [IsScalarTower K S M] (l : L) (m : M) (r : S) :
    @HSMul.hSMul S (L ⊗[K] M) (L ⊗[K] M)
        (@instHSMul S (L ⊗[K] M) (lTensorModule K L S M).toSMul) r (l ⊗ₜ[K] m) =
      l ⊗ₜ[K] (r • m) := by
  rfl

end RightScalarModule

end TensorProduct

namespace RingTheory.Sequence

section WeaklyRegularBaseChange

private lemma lTensor_smul_eq_act {K L S N : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    [CommRing S] [Algebra K S] [AddCommGroup N] [Module K N] [Module S N] [IsScalarTower K S N]
    [Module S (L ⊗[K] N)]
    (hsmul : ∀ (r : S) (l : L) (n : N), r • (l ⊗ₜ[K] n) = l ⊗ₜ[K] (r • n))
    (r : S) (z : L ⊗[K] N) :
    ((PaperLib.TensorProduct.tensorSMulAct (K := K) r).lTensor L) z = r • z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul l n =>
    rw [LinearMap.lTensor_tmul]
    exact (hsmul r l n).symm
  | add a b ha hb =>
    rw [map_add, ha, hb, smul_add]

/-- Tensoring on the left with a flat `K`-module `L` preserves weakly regular sequences on any
compatible `S`-module `N`, for any `S`-module structure on `L ⊗[K] N` acting on the right tensor
factor. -/
theorem isWeaklyRegular_lTensor {K L S : Type*} [CommRing K]
    [AddCommGroup L] [Module K L] [Module.Flat K L]
    [CommRing S] [Algebra K S] (rs : List S) :
    ∀ (N : Type*) [AddCommGroup N] [Module K N] [Module S N] [IsScalarTower K S N]
      [Module S (L ⊗[K] N)],
      (∀ (r : S) (l : L) (n : N), r • (l ⊗ₜ[K] n) = l ⊗ₜ[K] (r • n)) →
      _root_.RingTheory.Sequence.IsWeaklyRegular N rs →
      _root_.RingTheory.Sequence.IsWeaklyRegular (L ⊗[K] N) rs := by
  intro N _ _ _ _ _ hsmul hreg
  induction rs generalizing N with
  | nil =>
    exact _root_.RingTheory.Sequence.IsWeaklyRegular.nil S (L ⊗[K] N)
  | cons r rs ih =>
    rw [_root_.RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    obtain ⟨hr, hrs⟩ := hreg
    let _towerQ : IsScalarTower K S (QuotSMulTop r N) :=
      IsScalarTower.of_algebraMap_smul fun c q ↦ by
        induction q using Submodule.Quotient.induction_on with | H n =>
        change Submodule.Quotient.mk (algebraMap K S c • n) = c • Submodule.Quotient.mk n
        rw [algebraMap_smul, ← Submodule.Quotient.mk_smul]
    let _modQ : Module S (L ⊗[K] QuotSMulTop r N) :=
      PaperLib.TensorProduct.lTensorModule K L S (QuotSMulTop r N)
    have hrsQ := ih (QuotSMulTop r N)
      (fun s l q ↦ PaperLib.TensorProduct.lTensorModule_smul_tmul K L S (QuotSMulTop r N) l q s)
      hrs
    let actR : N →ₗ[K] N := PaperLib.TensorProduct.tensorSMulAct (K := K) r
    have hregLN : IsSMulRegular (L ⊗[K] N) r := by
      have hinj : Function.Injective actR := hr
      have hL := Module.Flat.lTensor_preserves_injective_linearMap (M := L) actR hinj
      intro x y hxy
      change r • x = r • y at hxy
      apply hL
      rw [lTensor_smul_eq_act hsmul r x, lTensor_smul_eq_act hsmul r y]
      exact hxy
    let π : N →ₗ[K] QuotSMulTop r N := (r • (⊤ : Submodule S N)).mkQ.restrictScalars K
    have hex : Function.Exact actR π := fun n ↦ by
      change (r • (⊤ : Submodule S N)).mkQ n = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, trivial, hm⟩⟩
    have hπ_surj : Function.Surjective π := Submodule.mkQ_surjective (r • (⊤ : Submodule S N))
    have hL_ex : Function.Exact (actR.lTensor L) (π.lTensor L) :=
      lTensor_exact L hex hπ_surj
    have hL_surj : Function.Surjective (π.lTensor L) :=
      LinearMap.lTensor_surjective L hπ_surj
    have hker : ∀ z : L ⊗[K] N,
        (π.lTensor L) z = 0 ↔ z ∈ (r • (⊤ : Submodule S (L ⊗[K] N))) := by
      intro z
      rw [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun hz ↦ ?_, fun ⟨w, _, hw⟩ ↦ ?_⟩
      · obtain ⟨w, hw⟩ := (hL_ex z).mp hz
        exact ⟨w, trivial, (lTensor_smul_eq_act hsmul r w).symm.trans hw⟩
      · exact (hL_ex z).mpr ⟨w, (lTensor_smul_eq_act hsmul r w).trans hw⟩
    let fwdQ : QuotSMulTop r (L ⊗[K] N) →ₗ[S] (L ⊗[K] QuotSMulTop r N) :=
      { toFun := QuotientAddGroup.lift (r • (⊤ : Submodule S (L ⊗[K] N))).toAddSubgroup
          ((π.lTensor L).toAddMonoidHom) fun z hz ↦ by
            rw [AddMonoidHom.mem_ker]
            exact (hker z).mpr hz
        map_add' := fun x y ↦ map_add _ x y
        map_smul' := fun s x ↦ by
          rw [RingHom.id_apply]
          induction x using Submodule.Quotient.induction_on with | H z =>
          change (π.lTensor L) (s • z) = s • (π.lTensor L) z
          induction z using _root_.TensorProduct.inductionOn with
          | tmul l n =>
            have hpi : π (s • n) = s • π n := by
              change (r • (⊤ : Submodule S N)).mkQ (s • n) =
                s • (r • (⊤ : Submodule S N)).mkQ n
              rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
            rw [hsmul s l n, LinearMap.lTensor_tmul, hpi]
            exact (PaperLib.TensorProduct.lTensorModule_smul_tmul K L S
              (QuotSMulTop r N) l (π n) s).symm
          | add a b ha hb =>
            rw [smul_add, map_add, ha, hb, map_add, smul_add] }
    have hfwd_bij : Function.Bijective fwdQ := by
      refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
      · rw [← sub_eq_zero, ← map_sub] at hxy
        induction xy : x - y using Submodule.Quotient.induction_on with | H z =>
        rw [xy] at hxy
        change (π.lTensor L) z = 0 at hxy
        have hz : z ∈ (r • (⊤ : Submodule S (L ⊗[K] N))) := (hker z).mp hxy
        have h0 : x - y = 0 := xy ▸ (Submodule.Quotient.mk_eq_zero _).mpr hz
        exact sub_eq_zero.mp h0
      · obtain ⟨z, rfl⟩ := hL_surj w
        exact ⟨Submodule.Quotient.mk z, rfl⟩
    let eQ : QuotSMulTop r (L ⊗[K] N) ≃ₗ[S] L ⊗[K] QuotSMulTop r N :=
      LinearEquiv.ofBijective fwdQ hfwd_bij
    rw [_root_.RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨hregLN, (eQ.symm.isWeaklyRegular_congr rs).mp hrsQ⟩

end WeaklyRegularBaseChange

end RingTheory.Sequence

/-! ### 4. Field base-change monotonicity for grade at the irrelevant maximal ideal -/

namespace MvPolynomial

open _root_.MvPolynomial

section FieldBaseChange

/-- Extending scalars from a field `K` to any field extension `L` (`[Algebra K L]`) does not
decrease the grade of any monomial subquotient `I / (I ⊓ J)` at the homogeneous maximal ideal. -/
theorem depth_idealOfVars_baseChange {K : Type u} {V : Type v} {L : Type w}
    [Field K] [Field L] [Algebra K L] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
            Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
              (J : Submodule (MvPolynomial V K) (MvPolynomial V K)))) ≤
      (idealOfVars V L).depth
        (ModuleCat.of (MvPolynomial V L)
          ((I.map (MvPolynomial.map (algebraMap K L)) :
              Submodule (MvPolynomial V L) (MvPolynomial V L)) ⧸
            Submodule.comap
              (I.map (MvPolynomial.map (algebraMap K L)) :
                Submodule (MvPolynomial V L) (MvPolynomial V L)).subtype
              (J.map (MvPolynomial.map (algebraMap K L)) :
                Submodule (MvPolynomial V L) (MvPolynomial V L)))) := by
  classical
  let S := MvPolynomial V K
  let SL := MvPolynomial V L
  let φ : S →+* SL := MvPolynomial.map (algebraMap K L)
  let IL : Ideal SL := I.map φ
  let JL : Ideal SL := J.map φ
  have hIL : IsMonomialIdeal IL := isMonomialIdeal_map_algebraMap hI
  have hJL : IsMonomialIdeal JL := isMonomialIdeal_map_algebraMap hJ
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  let M := (I : Submodule S S) ⧸ Jsub
  let JLsub : Submodule SL IL :=
    Submodule.comap (IL : Submodule SL SL).subtype (JL : Submodule SL SL)
  let ML := (IL : Submodule SL SL) ⧸ JLsub
  have key : ∀ k : ℕ, (k : ℕ∞) ≤ (idealOfVars V K).depth (ModuleCat.of S M) →
      (k : ℕ∞) ≤ (idealOfVars V L).depth (ModuleCat.of SL ML) := by
    intro k hk
    obtain ⟨rs, hlen, hmem, hreg⟩ :=
      (idealOfVars V K).exists_isWeaklyRegular_of_le_depth (ModuleCat.of S M) hk
    let _ : Module S (L ⊗[K] M) := PaperLib.TensorProduct.lTensorModule K L S M
    have hreg_LM : _root_.RingTheory.Sequence.IsWeaklyRegular (L ⊗[K] M) rs :=
      PaperLib.RingTheory.Sequence.isWeaklyRegular_lTensor rs M
        (fun s l m ↦ PaperLib.TensorProduct.lTensorModule_smul_tmul K L S M l m s) hreg
    let A := {α : V →₀ ℕ | monomial α (1 : K) ∈ I ∧ monomial α (1 : K) ∉ J}
    let AL := {α : V →₀ ℕ | monomial α (1 : L) ∈ IL ∧ monomial α (1 : L) ∉ JL}
    have hA_eq : A = AL := Set.ext fun α ↦ by
      dsimp only [A, AL, IL, JL, φ]
      simp only [Set.mem_ofPred_eq,
        monomial_mem_map_algebraMap_iff hI, monomial_mem_map_algebraMap_iff hJ]
    let eK : M ≃ₗ[K] (↥A →₀ K) := monomialSubquotientEquivFinsupp hI hJ
    let eL : ML ≃ₗ[L] (↥AL →₀ L) := monomialSubquotientEquivFinsupp hIL hJL
    let eA_eq : ↥A ≃ ↥AL :=
      { toFun := fun α ↦ ⟨α.val, hA_eq ▸ α.property⟩
        invFun := fun α ↦ ⟨α.val, hA_eq.symm ▸ α.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eA : (↥A →₀ L) ≃ₗ[L] (↥AL →₀ L) := Finsupp.domLCongr eA_eq
    let eTensor : (L ⊗[K] M) ≃ₗ[L] (L ⊗[K] (↥A →₀ K)) :=
      _root_.TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) eK
    let eFinsupp : (L ⊗[K] (↥A →₀ K)) ≃ₗ[L] (↥A →₀ L) :=
      _root_.TensorProduct.finsuppScalarRight K L L ↥A
    let eBaseL : (L ⊗[K] M) ≃ₗ[L] ML := (eTensor.trans eFinsupp).trans (eA.trans eL.symm)
    let _ : Algebra S SL := φ.toAlgebra
    let _ : Module S ML := Module.compHom ML φ
    let _ : IsScalarTower S SL ML := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have heBaseL_one_mon : ∀ (α : V →₀ ℕ) (hαI : monomial α (1 : K) ∈ I),
        eBaseL ((1 : L) ⊗ₜ[K] Submodule.Quotient.mk ⟨monomial α (1 : K), hαI⟩) =
          Submodule.Quotient.mk ⟨monomial α (1 : L),
            (monomial_mem_map_algebraMap_iff hI α).mpr hαI⟩ := by
      intro α hαI
      by_cases hαJ : monomial α (1 : K) ∈ J
      · have hm0 : (Submodule.Quotient.mk ⟨monomial α (1 : K), hαI⟩ : M) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hαJ
        have hml0 : (Submodule.Quotient.mk ⟨monomial α (1 : L),
            (monomial_mem_map_algebraMap_iff hI α).mpr hαI⟩ : ML) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ((monomial_mem_map_algebraMap_iff hJ α).mpr hαJ)
        rw [hm0, _root_.TensorProduct.tmul_zero, map_zero, hml0]
      · have hαIL : monomial α (1 : L) ∈ IL := (monomial_mem_map_algebraMap_iff hI α).mpr hαI
        have hαJL : monomial α (1 : L) ∉ JL :=
          fun hmem ↦ hαJ ((monomial_mem_map_algebraMap_iff hJ α).mp hmem)
        have h1 : eTensor ((1 : L) ⊗ₜ[K] Submodule.Quotient.mk ⟨monomial α (1 : K), hαI⟩) =
            (1 : L) ⊗ₜ[K] Finsupp.single ⟨α, hαI, hαJ⟩ (1 : K) := by
          dsimp only [eTensor]
          rw [_root_.TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
            monomialSubquotientEquivFinsupp_mk_monomial hI hJ hαI hαJ]
        have h2 : eFinsupp ((1 : L) ⊗ₜ[K] Finsupp.single ⟨α, hαI, hαJ⟩ (1 : K)) =
            Finsupp.single ⟨α, hαI, hαJ⟩ (1 : L) := by
          ext β
          rw [_root_.TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.single_apply,
            Finsupp.single_apply]
          split_ifs with h <;> simp
        have h3 : eA (Finsupp.single ⟨α, hαI, hαJ⟩ (1 : L)) =
            Finsupp.single ⟨α, hαIL, hαJL⟩ (1 : L) :=
          Finsupp.domLCongr_single _ _ _
        have h4 : eL (Submodule.Quotient.mk ⟨monomial α (1 : L), hαIL⟩) =
            Finsupp.single ⟨α, hαIL, hαJL⟩ (1 : L) :=
          monomialSubquotientEquivFinsupp_mk_monomial hIL hJL hαIL hαJL
        change eL.symm (eA (eFinsupp (eTensor _))) = _
        rw [h1, h2, h3, ← h4, LinearEquiv.symm_apply_apply]
    have hsmul_comm_ML : ∀ (r : S) (l : L) (y : ML), r • (l • y) = l • (r • y) := by
      intro r l y
      induction y using Submodule.Quotient.induction_on with | H x =>
      rcases x with ⟨a, ha⟩
      have hl_smul : ∀ (b : SL) (hb : b ∈ IL),
          l • (Submodule.Quotient.mk ⟨b, hb⟩ : ML) =
            Submodule.Quotient.mk ⟨C l * b, IL.mul_mem_left (C l) hb⟩ := by
        intro b hb
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        change l • b = C l * b
        exact smul_eq_C_mul b l
      have hr_smul : ∀ (b : SL) (hb : b ∈ IL),
          r • (Submodule.Quotient.mk ⟨b, hb⟩ : ML) =
            Submodule.Quotient.mk ⟨φ r * b, IL.mul_mem_left (φ r) hb⟩ := by
        intro b hb
        rfl
      rw [hl_smul, hr_smul, hr_smul, hl_smul]
      congr 1; apply Subtype.ext
      ring
    have hBase_C : ∀ (c : K) (z : L ⊗[K] M),
        eBaseL ((C c : S) • z) = (C c : S) • eBaseL z := by
      intro c z
      induction z using _root_.TensorProduct.inductionOn with
      | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
      | tmul l m =>
        have hcM : (C c : S) • m = c • m := by
          induction m using Submodule.Quotient.induction_on with | H x =>
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext
          change C c * x.val = c • x.val
          rw [smul_eq_C_mul]
        have hLHS : (C c : S) • (l ⊗ₜ[K] m) = algebraMap K L c • (l ⊗ₜ[K] m) := by
          rw [PaperLib.TensorProduct.lTensorModule_smul_tmul, hcM,
            ← _root_.TensorProduct.smul_tmul, Algebra.smul_def,
            ← smul_eq_mul, ← _root_.TensorProduct.smul_tmul']
        have hRHS : (C c : S) • eBaseL (l ⊗ₜ[K] m) = algebraMap K L c • eBaseL (l ⊗ₜ[K] m) := by
          change φ (C c) • eBaseL (l ⊗ₜ[K] m) = _
          dsimp only [φ]
          rw [MvPolynomial.map_C]
          induction eBaseL (l ⊗ₜ[K] m) using Submodule.Quotient.induction_on with | H y =>
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext
          change C (algebraMap K L c) * y.val = algebraMap K L c • y.val
          rw [smul_eq_C_mul]
        rw [hLHS, hRHS, map_smul]
    have hBase_X_one : ∀ (v : V) (m : M),
        eBaseL ((X v : S) • ((1 : L) ⊗ₜ[K] m)) = (X v : S) • eBaseL ((1 : L) ⊗ₜ[K] m) := by
      intro v m
      have h_single : ∀ (α : ↥A),
          eBaseL ((X v : S) •
              ((1 : L) ⊗ₜ[K] Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩)) =
            (X v : S) • eBaseL ((1 : L) ⊗ₜ[K]
              Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩) := by
        intro α
        have hXv_monK : (X v : S) * monomial α.val (1 : K) =
            monomial (Finsupp.single v 1 + α.val) (1 : K) := by
          rw [X, monomial_mul_monomial, one_mul]
        have hXv_monL : (X v : SL) * monomial α.val (1 : L) =
            monomial (Finsupp.single v 1 + α.val) (1 : L) := by
          rw [X, monomial_mul_monomial, one_mul]
        have hmK : (X v : S) • (Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩ : M) =
            Submodule.Quotient.mk ⟨monomial (Finsupp.single v 1 + α.val) (1 : K),
              hXv_monK ▸ I.mul_mem_left (X v) α.property.1⟩ := by
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; exact hXv_monK
        have hmL : (X v : S) • (Submodule.Quotient.mk ⟨monomial α.val (1 : L),
              (monomial_mem_map_algebraMap_iff hI α.val).mpr α.property.1⟩ : ML) =
            Submodule.Quotient.mk ⟨monomial (Finsupp.single v 1 + α.val) (1 : L),
              (monomial_mem_map_algebraMap_iff hI (Finsupp.single v 1 + α.val)).mpr
                (hXv_monK ▸ I.mul_mem_left (X v) α.property.1)⟩ := by
          have hact : (X v : S) • (Submodule.Quotient.mk ⟨monomial α.val (1 : L),
                (monomial_mem_map_algebraMap_iff hI α.val).mpr α.property.1⟩ : ML) =
              φ (X v) • Submodule.Quotient.mk ⟨monomial α.val (1 : L),
                (monomial_mem_map_algebraMap_iff hI α.val).mpr α.property.1⟩ := rfl
          rw [hact, ← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext
          change φ (X v) * monomial α.val (1 : L) = _
          dsimp only [φ]
          rw [MvPolynomial.map_X, hXv_monL]
        rw [PaperLib.TensorProduct.lTensorModule_smul_tmul, hmK, heBaseL_one_mon,
          heBaseL_one_mon, hmL]
      let g : ↥A →₀ K := eK m
      have hm_eq : m = eK.symm g := (eK.symm_apply_apply m).symm
      rw [hm_eq]
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ hg₁ hg₂ =>
        rw [map_add, _root_.TensorProduct.tmul_add, smul_add, map_add, hg₁, hg₂, map_add,
          smul_add]
      | single α c =>
        have hc_eq : eK.symm (Finsupp.single α c) =
            c • (Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩ : M) := by
          conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
          rw [map_smul]
          congr 1
          exact eK.symm_apply_eq.mpr
            (monomialSubquotientEquivFinsupp_mk_monomial hI hJ α.property.1 α.property.2).symm
        rw [hc_eq]
        have hLHS : (X v : S) • ((1 : L) ⊗ₜ[K]
              (c • (Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩ : M))) =
            algebraMap K L c • ((X v : S) • ((1 : L) ⊗ₜ[K]
              (Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩ : M))) := by
          rw [PaperLib.TensorProduct.lTensorModule_smul_tmul,
            PaperLib.TensorProduct.lTensorModule_smul_tmul, smul_comm (X v : S) c,
            ← _root_.TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
            ← _root_.TensorProduct.smul_tmul']
        have hRHS : (1 : L) ⊗ₜ[K]
              (c • (Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩ : M)) =
            algebraMap K L c • ((1 : L) ⊗ₜ[K]
              (Submodule.Quotient.mk ⟨monomial α.val (1 : K), α.property.1⟩ : M)) := by
          rw [← _root_.TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
            ← _root_.TensorProduct.smul_tmul']
        rw [hLHS, map_smul, h_single α, hRHS, map_smul, hsmul_comm_ML]
    have hBase_X : ∀ (v : V) (z : L ⊗[K] M),
        eBaseL ((X v : S) • z) = (X v : S) • eBaseL z := by
      intro v z
      induction z using _root_.TensorProduct.inductionOn with
      | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
      | tmul l m =>
        have hl : l ⊗ₜ[K] m = l • ((1 : L) ⊗ₜ[K] m) := by
          rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hr_lm : (X v : S) • (l ⊗ₜ[K] m) = l • ((X v : S) • ((1 : L) ⊗ₜ[K] m)) := by
          rw [PaperLib.TensorProduct.lTensorModule_smul_tmul,
            PaperLib.TensorProduct.lTensorModule_smul_tmul,
            _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hr_lm, map_smul, hBase_X_one, ← hsmul_comm_ML, ← map_smul, ← hl]
    have hBase_S : ∀ (r : S) (z : L ⊗[K] M), eBaseL (r • z) = r • eBaseL z := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => exact hBase_C c
      | add p q hp hq =>
        intro z
        rw [add_smul, map_add, hp, hq, add_smul]
      | mul_X p v hp =>
        intro z
        rw [mul_smul, hp, hBase_X, mul_smul]
    let eBaseS : (L ⊗[K] M) ≃ₗ[S] ML := { eBaseL.toAddEquiv with map_smul' := hBase_S }
    have hreg_ML_S : _root_.RingTheory.Sequence.IsWeaklyRegular ML rs :=
      (eBaseS.isWeaklyRegular_congr rs).mp hreg_LM
    have hreg_ML : _root_.RingTheory.Sequence.IsWeaklyRegular ML (rs.map φ) :=
      (_root_.RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff SL ML rs).mpr hreg_ML_S
    have hmap_m : (idealOfVars V K).map φ = idealOfVars V L := by
      rw [idealOfVars, Ideal.map_span, idealOfVars]
      congr 1; ext p
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, by rw [← hv]; dsimp only [φ]; rw [MvPolynomial.map_X]⟩,
        fun ⟨v, hv⟩ ↦ ⟨X v, ⟨v, rfl⟩, by rw [← hv]; dsimp only [φ]; rw [MvPolynomial.map_X]⟩⟩
    have hmem_L : ∀ x ∈ rs.map φ, x ∈ idealOfVars V L := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨r, hr, rfl⟩
      exact hmap_m ▸ Ideal.mem_map_of_mem φ (hmem r hr)
    rw [← hlen, ← List.length_map φ]
    exact (idealOfVars V L).length_le_depth_of_isWeaklyRegular (ModuleCat.of SL ML) (rs.map φ)
      hreg_ML hmem_L
  cases hd : (idealOfVars V K).depth (ModuleCat.of S M) with
  | top =>
    rw [top_le_iff, ENat.eq_top_iff_forall_ge]
    intro k
    exact key k (hd ▸ le_top)
  | coe k =>
    exact key k (le_of_eq hd.symm)

end FieldBaseChange

end MvPolynomial

end PaperLib
