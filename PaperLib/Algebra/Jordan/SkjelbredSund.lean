module

public import PaperLib.Algebra.Jordan.OrbitCriterion
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

import Mathlib.Tactic.FinCases

/-!
# Skjelbred--Sund Classification of Finite-Dimensional Nilpotent Jordan Algebras

Reusable theory completing the Jordan analogue of the Skjelbred--Sund method for
finite-dimensional nilpotent commutative Jordan algebras over an arbitrary field `K`:

1. **Central-component decomposition and cancellation**:
   `CommJordan.hasCentralComponent_iff_exists_prodAlg_abelian`,
   `CommJordan.hasCentralComponent_nilpotent_iff`, `CommJordan.equiv_of_prodAlg_abelian_equiv`,
   `CommJordan.equiv_abelian_of_finrank_eq_one`, and
   `CommJordan.one_le_finrank_annihilator_lt_of_not_hasCentralComponent`.
2. **Allowable subspaces and fixed-quotient Skjelbred--Sund bijection**:
   `CommJordan.CommJordanAlg`, `CommJordan.allowableSubspaces`, `CommJordan.autOrbitSetoid`,
   `CommJordan.cocycleOfAllowable`, `CommJordan.FixedQuotientExtension`, and
   `CommJordan.extOfAllowableEquiv`.
3. **Global Skjelbred--Sund classification bijection**: `CommJordan.FiniteNilpotentJordan`,
   `CommJordan.NoCentralCompNilpotentJordan`, universe-lowering constructors `.ofUniversal`,
   `CommJordan.skjelbredSundEquiv`, and a sharp two-orbit rational witness
   `CommJordan.skjelbredSund_dim_three_rank_one_rat`.

## Main declarations

- `CommJordan.hasCentralComponent_iff_exists_prodAlg_abelian`,
  `CommJordan.hasCentralComponent_nilpotent_iff`, `CommJordan.equiv_of_prodAlg_abelian_equiv`,
  `CommJordan.equiv_abelian_of_finrank_eq_one`,
  `CommJordan.one_le_finrank_annihilator_lt_of_not_hasCentralComponent`
- `CommJordan.CommJordanAlg`, `CommJordan.CommJordanAlg.isoSetoid`,
  `CommJordan.allowableSubspaces`, `CommJordan.autOrbitSetoid`,
  `CommJordan.cocycleOfAllowable`, `CommJordan.FixedQuotientExtension`,
  `CommJordan.fixedQuotientSetoid`, `CommJordan.extOfAllowableEquiv`
- `CommJordan.FiniteNilpotentJordan`, `CommJordan.finiteNilpotentJordanSetoid`,
  `CommJordan.FiniteNilpotentJordan.ofUniversal`,
  `CommJordan.NoCentralCompNilpotentJordan`, `CommJordan.noCentralCompNilpotentJordanSetoid`,
  `CommJordan.NoCentralCompNilpotentJordan.ofUniversal`,
  `CommJordan.skjelbredSundEquiv`, `CommJordan.skjelbredSund_dim_three_rank_one_rat`

## References

* A. S. Hegazi, H. Abdelwahab, *Construction of Nilpotent Jordan Algebras Over any Arbitrary
  Fields*, arXiv:1301.6349 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

universe u v w

namespace CommJordan

open LinearMap (BilinAlg)

/-! ### 1. Central-Component Decomposition, Cancellation, and Dimension Bounds -/

section SplitAndCancellation

variable {K : Type u} [Field K]

private noncomputable def prodAbelianSplitEquiv {J : Type v} [NonUnitalNonAssocCommRing J]
    [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    (I₁ : NonAssocAlgebra.Ideal K J) (e : J) (he0 : e ≠ 0)
    (heann : e ∈ NonAssocAlgebra.annihilator K J)
    (hcomp : IsCompl I₁.toSubmodule (Submodule.span K {e})) :
    J ≃ₙₐ[K] ProdAlg (↥I₁.toNonUnitalSubalgebra) (Abelian K) :=
  let proj : J →ₗ[K] I₁.toSubmodule :=
    Submodule.projectionOnto I₁.toSubmodule (Submodule.span K {e}) hcomp
  let coeff : J →ₗ[K] K :=
    ((LinearEquiv.toSpanNonzeroSingleton K J e he0).symm : Submodule.span K {e} →ₗ[K] K).comp
      (Submodule.projectionOnto (Submodule.span K {e}) I₁.toSubmodule hcomp.symm)
  have hdecomp : ∀ x : J, x = (proj x).val + coeff x • e := fun x ↦ by
    have h1 := Submodule.projection_add_projection_eq_self hcomp x
    have h2 : ((Submodule.projectionOnto (Submodule.span K {e}) I₁.toSubmodule hcomp.symm x :
        Submodule.span K {e}) : J) = coeff x • e := by
      have h3 := congrArg Subtype.val
        ((LinearEquiv.toSpanNonzeroSingleton K J e he0).apply_symm_apply
          (Submodule.projectionOnto (Submodule.span K {e}) I₁.toSubmodule hcomp.symm x))
      simp only [coeff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.toSpanNonzeroSingleton_apply] at h3 ⊢
      exact h3.symm
    have h1' : (proj x).val + ((Submodule.projectionOnto (Submodule.span K {e}) I₁.toSubmodule
        hcomp.symm x : Submodule.span K {e}) : J) = x := h1
    rw [h2] at h1'
    exact h1'.symm
  { toFun := fun x ↦ ⟨⟨(proj x).val, (proj x).property⟩, Abelian.mk (coeff x)⟩
    invFun := fun p ↦ p.fst.val + p.snd.val • e
    left_inv := fun x ↦ (hdecomp x).symm
    right_inv := fun p ↦ by
      refine ProdAlg.ext (Subtype.ext ?_) (Abelian.ext ?_)
      · simp only [map_add, proj, Submodule.projectionOnto_apply_left hcomp
          ⟨p.fst.val, p.fst.property⟩, Submodule.projectionOnto_apply_of_mem_right hcomp
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)),
          add_zero]
      · change coeff (p.fst.val + p.snd.val • e) = p.snd.val
        rw [map_add, map_smul, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_of_mem_right hcomp.symm p.fst.property, map_zero, zero_add]
        have h1 : Submodule.projectionOnto (Submodule.span K {e}) I₁.toSubmodule hcomp.symm e =
            ⟨e, Submodule.mem_span_singleton_self e⟩ :=
          Submodule.projectionOnto_apply_left hcomp.symm
            ⟨e, Submodule.mem_span_singleton_self e⟩
        have h2 : (LinearEquiv.toSpanNonzeroSingleton K J e he0).symm
            ⟨e, Submodule.mem_span_singleton_self e⟩ = 1 :=
          (LinearEquiv.symm_apply_eq _).mpr
            (LinearEquiv.toSpanNonzeroSingleton_one K J e he0).symm
        change p.snd.val •
            ((LinearEquiv.toSpanNonzeroSingleton K J e he0).symm
              (Submodule.projectionOnto (Submodule.span K {e}) I₁.toSubmodule hcomp.symm e)) =
          p.snd.val
        rw [h1, h2, smul_eq_mul, mul_one]
    map_add' := fun x y ↦ ProdAlg.ext (Subtype.ext (congrArg Subtype.val (map_add proj x y)))
      (Abelian.ext (map_add coeff x y))
    map_smul' := fun r x ↦ ProdAlg.ext (Subtype.ext (congrArg Subtype.val (map_smul proj r x)))
      (Abelian.ext (map_smul coeff r x))
    map_mul' := fun x y ↦ by
      have ha := NonAssocAlgebra.mem_annihilator_iff.mp heann
      have hmul : x * y = (proj x).val * (proj y).val := by
        conv_lhs => rw [hdecomp x, hdecomp y]
        simp [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          (ha (proj y).val).1, (ha (proj x).val).2, (ha e).1]
      refine ProdAlg.ext (Subtype.ext ?_) (Abelian.ext ?_)
      · change (proj (x * y)).val = (proj x).val * (proj y).val
        rw [hmul]
        exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hcomp
          ⟨(proj x).val * (proj y).val, I₁.mul_mem_right (proj x).property (proj y).val⟩)
      · change coeff (x * y) = 0
        rw [hmul]
        simp [coeff, Submodule.projectionOnto_apply_of_mem_right hcomp.symm
          (I₁.mul_mem_right (proj x).property (proj y).val)] }

private theorem hasCentralComponent_prodAlg_abelian {B : Type v}
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] :
    HasCentralComponent K (ProdAlg B (Abelian K)) := by
  rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule]
  intro hle
  let z : ProdAlg B (Abelian K) := ⟨0, Abelian.mk 1⟩
  have hz_ann : z ∈ NonAssocAlgebra.annihilator K (ProdAlg B (Abelian K)) := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    exact ⟨ProdAlg.ext (zero_mul y.fst) rfl, ProdAlg.ext (mul_zero y.fst) rfl⟩
  have hsq_ker : NonAssocAlgebra.squareSubmodule K (ProdAlg B (Abelian K)) ≤
      LinearMap.ker (NonAssocAlgebra.Ideal.homToLinearMap (ProdAlg.sndHom K B (Abelian K))) := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro p _ q _
    rw [LinearMap.mem_ker, NonAssocAlgebra.Ideal.homToLinearMap_apply, ProdAlg.sndHom_apply,
      ProdAlg.mul_snd, Abelian.mul_eq_zero]
  have hz_ker : z ∈ LinearMap.ker
      (NonAssocAlgebra.Ideal.homToLinearMap (ProdAlg.sndHom K B (Abelian K))) :=
    hsq_ker (hle hz_ann)
  rw [LinearMap.mem_ker, NonAssocAlgebra.Ideal.homToLinearMap_apply, ProdAlg.sndHom_apply] at hz_ker
  exact one_ne_zero (congrArg Abelian.val hz_ker)

/-- A commutative Jordan `K`-algebra has a nonzero central component if and only if it splits as
`ProdAlg B (Abelian K)` for some commutative Jordan `K`-algebra `B`. -/
theorem hasCentralComponent_iff_exists_prodAlg_abelian {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] :
    HasCentralComponent K J ↔
      ∃ (B : Type v) (_ : NonUnitalNonAssocCommRing B) (_ : Module K B)
        (_ : IsScalarTower K B B) (_ : SMulCommClass K B B) (_ : IsCommJordan B),
        Nonempty (J ≃ₙₐ[K] ProdAlg B (Abelian K)) := by
  constructor
  · rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule]
    intro hnot
    obtain ⟨z, hzann, hzsq⟩ := not_le_iff_exists_mem_notMem.mp hnot
    let S := NonAssocAlgebra.squareSubmodule K J
    have hz0 : z ≠ 0 := fun h0 ↦ hzsq (h0 ▸ S.zero_mem)
    have hqz : S.mkQ z ≠ 0 := fun h0 ↦ hzsq ((Submodule.Quotient.mk_eq_zero S).mp h0)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span K {S.mkQ z})
    let I₁Sub : Submodule K J := Q.comap S.mkQ
    have hS_le : S ≤ I₁Sub := fun x hx ↦ by
      rw [Submodule.mem_comap]
      change S.mkQ x ∈ Q
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
      exact Q.zero_mem
    let I₁ : NonAssocAlgebra.Ideal K J := NonAssocAlgebra.Ideal.ofMulMem I₁Sub
      (fun a _ _ ↦ hS_le (NonAssocAlgebra.mul_mem_squareSubmodule a _))
      (fun _ _ a ↦ hS_le (NonAssocAlgebra.mul_mem_squareSubmodule _ a))
    have hcomp : IsCompl I₁.toSubmodule (Submodule.span K {z}) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
      refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
      · rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx2
        have hqmem : r • S.mkQ z ∈ Submodule.span K {S.mkQ z} ⊓ Q := by
          refine ⟨Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, ?_⟩
          have hx1' : S.mkQ (r • z) ∈ Q := hx1
          rwa [map_smul] at hx1'
        rw [hQ.inf_eq_bot, Submodule.mem_bot, smul_eq_zero] at hqmem
        rcases hqmem with rfl | hqm
        · simp
        · exact False.elim (hqz hqm)
      · have hsup : S.mkQ x ∈ Submodule.span K {S.mkQ z} ⊔ Q := by rw [hQ.sup_eq_top]; trivial
        obtain ⟨u, hu, q, hq, huq⟩ := Submodule.mem_sup.mp hsup
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hdiff : x - r • z ∈ I₁.toSubmodule := by
          change S.mkQ (x - r • z) ∈ Q
          rw [map_sub, map_smul, ← huq]
          simpa using hq
        rw [← sub_add_cancel x (r • z)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩))
    exact ⟨↥I₁.toNonUnitalSubalgebra, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ⟨prodAbelianSplitEquiv I₁ z hz0 hzann hcomp⟩⟩
  · rintro ⟨B, _, _, _, _, _, ⟨Φ⟩⟩
    exact (hasCentralComponent_congr Φ).mpr (hasCentralComponent_prodAlg_abelian (B := B))

/-- Finite-dimensional nilpotent Jordan counterpart of
`hasCentralComponent_iff_exists_prodAlg_abelian`: `J` has a nonzero central component iff
`J ≃ₙₐ[K] ProdAlg B (Abelian K)` with `B` finite-dimensional, nilpotent, and of dimension
`finrank K J - 1`. -/
theorem hasCentralComponent_nilpotent_iff {J : Type v} [NonUnitalNonAssocCommRing J]
    [Module K J] [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    [FiniteDimensional K J] (hnil : NonAssocAlgebra.IsNilpotent K J) :
    HasCentralComponent K J ↔
      ∃ (B : Type v) (_ : NonUnitalNonAssocCommRing B) (_ : Module K B)
        (_ : IsScalarTower K B B) (_ : SMulCommClass K B B) (_ : IsCommJordan B),
        Module.Finite K B ∧ NonAssocAlgebra.IsNilpotent K B ∧
          Module.finrank K B + 1 = Module.finrank K J ∧
          Nonempty (J ≃ₙₐ[K] ProdAlg B (Abelian K)) := by
  refine ⟨fun h ↦ ?_, fun ⟨B, _, _, _, _, _, _, _, _, ⟨Φ⟩⟩ ↦
    (hasCentralComponent_congr Φ).mpr (hasCentralComponent_prodAlg_abelian (B := B))⟩
  obtain ⟨B, _, _, _, _, _, ⟨Φ⟩⟩ := hasCentralComponent_iff_exists_prodAlg_abelian.mp h
  have : FiniteDimensional K (ProdAlg B (Abelian K)) :=
    Module.Finite.equiv (NonAssocAlgebra.toLinearEquiv Φ)
  have hfinB : Module.Finite K B :=
    Module.Finite.of_injective
      (NonAssocAlgebra.Ideal.homToLinearMap (ProdAlg.inl K B (Abelian K)))
      (ProdAlg.inl_injective (R := K) (L := B) (M := Abelian K))
  have hnilP : NonAssocAlgebra.IsNilpotent K (ProdAlg B (Abelian K)) :=
    (NonAssocAlgebra.isNilpotent_congr Φ).mp hnil
  have hnilB : NonAssocAlgebra.IsNilpotent K B :=
    NonAssocAlgebra.IsNilpotent.map_surjective
      (ProdAlg.fstHom_surjective (R := K) (L := B) (M := Abelian K)) hnilP
  have hdim : Module.finrank K B + 1 = Module.finrank K J := by
    let eLin : ProdAlg B (Abelian K) ≃ₗ[K] B × K :=
      (ProdAlg.toProdLinearEquiv K B (Abelian K)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl K B) (Abelian.toLinearEquiv K K))
    rw [(NonAssocAlgebra.toLinearEquiv Φ).finrank_eq, eLin.finrank_eq,
      Module.finrank_prod (R := K) (M := B) (M' := K), Module.finrank_self]
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfinB, hnilB,
    hdim, ⟨Φ⟩⟩

private lemma squareSubmodule_prodAlg_abelian_snd_eq_zero {B : Type*}
    [NonUnitalNonAssocCommRing B] [Module K B]
    (p : ProdAlg B (Abelian K))
    (hp : p ∈ NonAssocAlgebra.squareSubmodule K (ProdAlg B (Abelian K))) : p.snd = 0 := by
  have hle : NonAssocAlgebra.squareSubmodule K (ProdAlg B (Abelian K)) ≤
      LinearMap.ker (NonAssocAlgebra.Ideal.homToLinearMap (ProdAlg.sndHom K B (Abelian K))) := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u _ v _
    rfl
  exact hle hp

/-- Cancellation of `Abelian K` from direct-product isomorphisms: if
`ProdAlg B₁ (Abelian K) ≃ₙₐ[K] ProdAlg B₂ (Abelian K)`, then `B₁ ≃ₙₐ[K] B₂`. -/
theorem equiv_of_prodAlg_abelian_equiv {B₁ : Type v} {B₂ : Type w}
    [NonUnitalNonAssocCommRing B₁] [Module K B₁] [IsScalarTower K B₁ B₁] [SMulCommClass K B₁ B₁]
    [NonUnitalNonAssocCommRing B₂] [Module K B₂] [IsScalarTower K B₂ B₂] [SMulCommClass K B₂ B₂]
    (Φ : ProdAlg B₁ (Abelian K) ≃ₙₐ[K] ProdAlg B₂ (Abelian K)) :
    Nonempty (B₁ ≃ₙₐ[K] B₂) := by
  let z₁ : ProdAlg B₁ (Abelian K) := ⟨0, Abelian.mk 1⟩
  let b₂ : B₂ := (Φ z₁).fst
  let c : K := (Φ z₁).snd.val
  have hz₁_ann : z₁ ∈ NonAssocAlgebra.annihilator K (ProdAlg B₁ (Abelian K)) := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro p
    exact ⟨ProdAlg.ext (zero_mul p.fst) rfl, ProdAlg.ext (mul_zero p.fst) rfl⟩
  have hΦz₁_ann : Φ z₁ ∈ NonAssocAlgebra.annihilator K (ProdAlg B₂ (Abelian K)) := by
    rw [← NonAssocAlgebra.annihilator_map Φ]
    exact ⟨z₁, hz₁_ann, rfl⟩
  have hb₂_ann : b₂ ∈ NonAssocAlgebra.annihilator K B₂ := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    have hy := NonAssocAlgebra.mem_annihilator_iff.mp hΦz₁_ann ⟨y, 0⟩
    exact ⟨congrArg ProdAlg.fst hy.1, congrArg ProdAlg.fst hy.2⟩
  have hz₁_nsq : z₁ ∉ NonAssocAlgebra.squareSubmodule K (ProdAlg B₁ (Abelian K)) := fun h ↦ by
    have h0 := congrArg Abelian.val (squareSubmodule_prodAlg_abelian_snd_eq_zero z₁ h)
    exact one_ne_zero (h0 : (1 : K) = 0)
  have hΦz₁_nsq : Φ z₁ ∉ NonAssocAlgebra.squareSubmodule K (ProdAlg B₂ (Abelian K)) := fun h ↦ by
    rw [← NonAssocAlgebra.squareSubmodule_map Φ] at h
    obtain ⟨q, hq, hqeq⟩ := h
    exact hz₁_nsq (Φ.injective hqeq ▸ hq)
  let inl₁ := ProdAlg.inl K B₁ (Abelian K)
  by_cases hc : c ≠ 0
  · let ψ : ProdAlg B₂ (Abelian K) →ₙₐ[K] B₂ :=
      { toFun := fun p ↦ p.fst - (p.snd.val / c) • b₂
        map_zero' := by simp
        map_add' := fun p q ↦ by
          change (p.fst + q.fst) - ((p.snd.val + q.snd.val) / c) • b₂ =
            (p.fst - (p.snd.val / c) • b₂) + (q.fst - (q.snd.val / c) • b₂)
          rw [add_div, add_smul]
          abel
        map_smul' := fun r p ↦ by
          change r • p.fst - (r * p.snd.val / c) • b₂ =
            r • (p.fst - (p.snd.val / c) • b₂)
          rw [smul_sub, mul_div_assoc, mul_smul]
        map_mul' := fun p q ↦ by
          change p.fst * q.fst - ((0 : K) / c) • b₂ =
            (p.fst - (p.snd.val / c) • b₂) * (q.fst - (q.snd.val / c) • b₂)
          have ha := NonAssocAlgebra.mem_annihilator_iff.mp hb₂_ann
          simp [sub_eq_add_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            (ha q.fst).1, (ha p.fst).2, (ha b₂).1] }
    have hψz₁ : ψ (Φ z₁) = 0 := by
      change b₂ - (c / c) • b₂ = 0
      rw [div_self hc, one_smul, sub_self]
    let eLin : B₁ →ₗ[K] B₂ :=
      (NonAssocAlgebra.Ideal.homToLinearMap ψ).comp
        ((NonAssocAlgebra.toLinearEquiv Φ).toLinearMap.comp
          (NonAssocAlgebra.Ideal.homToLinearMap inl₁))
    have hinj : Function.Injective eLin := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx
      have hker : Φ ⟨x, 0⟩ = ((Φ ⟨x, 0⟩).snd.val / c) • Φ z₁ := by
        refine ProdAlg.ext (sub_eq_zero.mp hx) (Abelian.ext ?_)
        change (Φ ⟨x, 0⟩).snd.val = ((Φ ⟨x, 0⟩).snd.val / c) * c
        rw [div_mul_cancel₀ _ hc]
      have hpre := Φ.injective (hker.trans (map_smul Φ _ z₁).symm)
      exact (Submodule.mem_bot K).mpr (by simpa [z₁] using congrArg ProdAlg.fst hpre)
    have hsurj : Function.Surjective eLin := fun y ↦ by
      let p := Φ.symm ⟨y, 0⟩
      refine ⟨p.fst, ?_⟩
      have hp : (⟨p.fst, (0 : Abelian K)⟩ : ProdAlg B₁ (Abelian K)) = p - p.snd.val • z₁ := by
        refine ProdAlg.ext (by simp [z₁]) (Abelian.ext ?_)
        change (0 : K) = p.snd.val - p.snd.val * (1 : K)
        simp
      have hΦp : Φ ⟨p.fst, 0⟩ = ⟨y, 0⟩ - p.snd.val • Φ z₁ := by
        rw [hp, map_sub, map_smul]
        simp [p]
      change ψ (Φ ⟨p.fst, 0⟩) = y
      rw [hΦp, map_sub, map_smul, hψz₁, smul_zero, sub_zero]
      change y - ((0 : K) / c) • b₂ = y
      simp
    let eB := LinearEquiv.ofBijective eLin ⟨hinj, hsurj⟩
    exact ⟨{ toFun := eB
             invFun := eB.symm
             left_inv := eB.left_inv
             right_inv := eB.right_inv
             map_add' := map_add eB
             map_smul' := map_smul eB
             map_mul' := fun x y ↦ by
               change ψ (Φ (inl₁ (x * y))) = _
               rw [map_mul inl₁, map_mul Φ, map_mul ψ]
               rfl }⟩
  · push Not at hc
    have hΦz₁_eq : Φ z₁ = ⟨b₂, 0⟩ := ProdAlg.ext rfl (Abelian.ext hc)
    let inl₂ := ProdAlg.inl K B₂ (Abelian K)
    have hb₂_nsq : b₂ ∉ NonAssocAlgebra.squareSubmodule K B₂ := fun h ↦ by
      have hinl : (⟨b₂, (0 : Abelian K)⟩ : ProdAlg B₂ (Abelian K)) ∈
          NonAssocAlgebra.squareSubmodule K (ProdAlg B₂ (Abelian K)) := by
        have hle : (NonAssocAlgebra.squareSubmodule K B₂).map
            (NonAssocAlgebra.Ideal.homToLinearMap inl₂) ≤
            NonAssocAlgebra.squareSubmodule K (ProdAlg B₂ (Abelian K)) := by
          rw [NonAssocAlgebra.squareSubmodule_def, Submodule.map_le_iff_le_comap,
            NonAssocAlgebra.mulSubmodule_le_iff]
          intro u _ v _
          rw [Submodule.mem_comap, NonAssocAlgebra.Ideal.homToLinearMap_apply, map_mul]
          exact NonAssocAlgebra.mul_mem_squareSubmodule (inl₂ u) (inl₂ v)
        exact hle ⟨b₂, h, rfl⟩
      rw [← hΦz₁_eq] at hinl
      exact hΦz₁_nsq hinl
    have hb₂_ne : b₂ ≠ 0 := fun h0 ↦ hb₂_nsq (h0 ▸ Submodule.zero_mem _)
    let P := NonAssocAlgebra.squareSubmodule K B₂
    have hq_ne : P.mkQ b₂ ≠ 0 := fun h ↦ hb₂_nsq ((Submodule.Quotient.mk_eq_zero P).mp h)
    obtain ⟨H₀, hH₀⟩ := Submodule.exists_isCompl (Submodule.span K {P.mkQ b₂})
    let HSub : Submodule K B₂ := H₀.comap P.mkQ
    have hPH : P ≤ HSub := fun x hx ↦ by
      change P.mkQ x ∈ H₀
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx]
      exact H₀.zero_mem
    let H : NonAssocAlgebra.Ideal K B₂ := NonAssocAlgebra.Ideal.ofMulMem HSub
      (fun a _ _ ↦ hPH (NonAssocAlgebra.mul_mem_squareSubmodule a _))
      (fun _ _ a ↦ hPH (NonAssocAlgebra.mul_mem_squareSubmodule _ a))
    have hcompH : IsCompl H.toSubmodule (Submodule.span K {b₂}) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
      · rcases Submodule.mem_inf.mp hx with ⟨hxH, hxb⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hxb
        have hq : P.mkQ (t • b₂) ∈ Submodule.span K {P.mkQ b₂} ⊓ H₀ :=
          Submodule.mem_inf.mpr ⟨Submodule.mem_span_singleton.mpr ⟨t, (map_smul _ _ _).symm⟩, hxH⟩
        rw [hH₀.disjoint.eq_bot, Submodule.mem_bot, map_smul, smul_eq_zero] at hq
        rcases hq with rfl | hq0
        · simp
        · exact False.elim (hq_ne hq0)
      · have hqx : P.mkQ x ∈ Submodule.span K {P.mkQ b₂} ⊔ H₀ := by
          rw [hH₀.codisjoint.eq_top]; trivial
        obtain ⟨q₁, hq₁, q₂, hq₂, hqeq⟩ := Submodule.mem_sup.mp hqx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq₁
        obtain ⟨y, hy⟩ := P.mkQ_surjective q₂
        have hyH : y ∈ HSub := by change P.mkQ y ∈ H₀; rwa [hy]
        have hsub : x - t • b₂ - y ∈ P := by
          rw [← P.ker_mkQ, LinearMap.mem_ker, map_sub, map_sub, map_smul, hy, ← hqeq]; abel
        have hxH : x - t • b₂ ∈ H.toSubmodule := by
          rw [← sub_add_cancel (x - t • b₂) y]
          exact HSub.add_mem (hPH hsub) hyH
        rw [← sub_add_cancel x (t • b₂)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hxH)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
    let E₂ : B₂ ≃ₙₐ[K] ProdAlg (↥H.toNonUnitalSubalgebra) (Abelian K) :=
      prodAbelianSplitEquiv H b₂ hb₂_ne hb₂_ann hcompH
    let projH : ProdAlg B₂ (Abelian K) →ₙₐ[K] ProdAlg (↥H.toNonUnitalSubalgebra) (Abelian K) :=
      { toFun := fun p ↦ ⟨(E₂ p.fst).fst, p.snd⟩
        map_zero' := ProdAlg.ext (by simp) rfl
        map_add' := fun p q ↦ ProdAlg.ext (by
          change (E₂ (p.fst + q.fst)).fst = (E₂ p.fst).fst + (E₂ q.fst).fst
          rw [map_add E₂]
          rfl) rfl
        map_smul' := fun r p ↦ ProdAlg.ext (by
          change (E₂ (r • p.fst)).fst = r • (E₂ p.fst).fst
          rw [map_smul E₂]
          rfl) rfl
        map_mul' := fun p q ↦ ProdAlg.ext (by
          change (E₂ (p.fst * q.fst)).fst = (E₂ p.fst).fst * (E₂ q.fst).fst
          rw [map_mul E₂]
          rfl) rfl }
    have hEb₂ : (E₂ b₂).fst = 0 := by
      have h1 : E₂.symm ⟨(E₂ b₂).fst, (E₂ b₂).snd⟩ = b₂ := E₂.symm_apply_apply b₂
      have h2 : E₂.symm ⟨0, Abelian.mk 1⟩ = b₂ := by
        change (0 : ↥H.toNonUnitalSubalgebra).val + (1 : K) • b₂ = b₂
        simp
      exact congrArg ProdAlg.fst (E₂.symm.injective (h1.trans h2.symm))
    let eLin : B₁ →ₗ[K] ProdAlg (↥H.toNonUnitalSubalgebra) (Abelian K) :=
      (NonAssocAlgebra.Ideal.homToLinearMap projH).comp
        ((NonAssocAlgebra.toLinearEquiv Φ).toLinearMap.comp
          (NonAssocAlgebra.Ideal.homToLinearMap inl₁))
    have hinj : Function.Injective eLin := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx
      have hp1 : (E₂ (Φ ⟨x, 0⟩).fst).fst = 0 := congrArg ProdAlg.fst hx
      have hp2 : (Φ ⟨x, 0⟩).snd = 0 := congrArg ProdAlg.snd hx
      let t := (E₂ (Φ ⟨x, 0⟩).fst).snd.val
      have hb_eq : (Φ ⟨x, 0⟩).fst = t • b₂ := by
        have h1 := E₂.symm_apply_apply (Φ ⟨x, 0⟩).fst
        rw [← h1]
        change ((E₂ (Φ ⟨x, 0⟩).fst).fst).val + t • b₂ = t • b₂
        rw [hp1]
        simp
      have hΦeq : Φ ⟨x, 0⟩ = t • Φ z₁ := by
        rw [hΦz₁_eq]
        exact ProdAlg.ext hb_eq (by simp [hp2])
      exact (Submodule.mem_bot K).mpr
        (by simpa [z₁] using congrArg ProdAlg.fst (Φ.injective (hΦeq.trans (map_smul Φ t z₁).symm)))
    have hsurj : Function.Surjective eLin := fun q ↦ by
      let b₂' : B₂ := q.fst.val
      let p := Φ.symm ⟨b₂', q.snd⟩
      refine ⟨p.fst, ?_⟩
      have hp : (⟨p.fst, (0 : Abelian K)⟩ : ProdAlg B₁ (Abelian K)) = p - p.snd.val • z₁ := by
        refine ProdAlg.ext (by simp [z₁]) (Abelian.ext ?_)
        change (0 : K) = p.snd.val - p.snd.val * (1 : K)
        simp
      have hΦp : Φ ⟨p.fst, 0⟩ = ⟨b₂', q.snd⟩ - p.snd.val • Φ z₁ := by
        rw [hp, map_sub, map_smul]
        simp [p]
      change projH (Φ ⟨p.fst, 0⟩) = q
      rw [hΦp, hΦz₁_eq]
      refine ProdAlg.ext ?_ ?_
      · change (E₂ (b₂' - p.snd.val • b₂)).fst = q.fst
        rw [map_sub, map_smul, ProdAlg.sub_fst, ProdAlg.smul_fst, hEb₂, smul_zero, sub_zero]
        have hE : E₂ b₂' = ⟨q.fst, 0⟩ := by
          apply E₂.symm.injective
          change E₂.symm (E₂ b₂') = E₂.symm ⟨q.fst, 0⟩
          rw [E₂.symm_apply_apply]
          change b₂' = q.fst.val + (0 : K) • b₂
          simp [b₂']
        rw [hE]
      · change q.snd - p.snd.val • (0 : Abelian K) = q.snd
        simp
    let eB := LinearEquiv.ofBijective eLin ⟨hinj, hsurj⟩
    let e₁ : B₁ ≃ₙₐ[K] ProdAlg (↥H.toNonUnitalSubalgebra) (Abelian K) :=
      { toFun := eB
        invFun := eB.symm
        left_inv := eB.left_inv
        right_inv := eB.right_inv
        map_add' := map_add eB
        map_smul' := map_smul eB
        map_mul' := fun x y ↦ by
          change projH (Φ (inl₁ (x * y))) = _
          rw [map_mul inl₁, map_mul Φ, map_mul projH]
          rfl }
    exact ⟨e₁.trans E₂.symm⟩

/-- Every 1-dimensional nilpotent commutative non-associative `K`-algebra is isomorphic to
`Abelian K`. -/
theorem equiv_abelian_of_finrank_eq_one {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] (hdim : Module.finrank K J = 1)
    (hnil : NonAssocAlgebra.IsNilpotent K J) : Nonempty (J ≃ₙₐ[K] Abelian K) := by
  have hfin : Module.Finite K J := Module.finite_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have hnt : Nontrivial J := Module.nontrivial_of_finrank_pos (R := K) (M := J)
    (by rw [hdim]; exact zero_lt_one)
  have hann_ne : NonAssocAlgebra.annihilator K J ≠ ⊥ :=
    NonAssocAlgebra.annihilator_ne_bot_of_isNilpotent hnil
  have hann_top : NonAssocAlgebra.annihilator K J = ⊤ := by
    have : Nontrivial (NonAssocAlgebra.annihilator K J) :=
      Submodule.nontrivial_iff_ne_bot.mpr hann_ne
    have hpos : 0 < Module.finrank K (NonAssocAlgebra.annihilator K J) := Module.finrank_pos
    have hle : Module.finrank K (NonAssocAlgebra.annihilator K J) ≤ 1 :=
      hdim ▸ Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim]; omega)
  let eLin : J ≃ₗ[K] Abelian K :=
    ((Module.finBasis K J).reindex (finCongr hdim)).equivFun.trans
      ((LinearEquiv.funUnique (Fin 1) K K).trans (Abelian.toLinearEquiv K K).symm)
  let e : J ≃ₙₐ[K] Abelian K :=
    { toFun := eLin
      invFun := eLin.symm
      left_inv := eLin.symm_apply_apply
      right_inv := eLin.apply_symm_apply
      map_add' := map_add eLin
      map_smul' := map_smul eLin
      map_mul' := fun x y ↦ by
        have hx : x ∈ NonAssocAlgebra.annihilator K J := hann_top ▸ Submodule.mem_top
        rw [(NonAssocAlgebra.mem_annihilator_iff.mp hx y).1]
        change eLin 0 = 0
        rw [map_zero] }
  exact ⟨e⟩

/-- A 1-dimensional commutative `K`-algebra cannot be isomorphic to `ProdAlg B (Abelian K)` for
any nontrivial `B`. -/
theorem not_exists_nontrivial_prodAlg_abelian_of_finrank_eq_one {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] (hdim : Module.finrank K J = 1) :
    ¬ ∃ (B : Type v) (_ : NonUnitalNonAssocCommRing B) (_ : Module K B),
        Nontrivial B ∧ Nonempty (J ≃ₙₐ[K] ProdAlg B (Abelian K)) := by
  rintro ⟨B, _, _, hnt, ⟨e⟩⟩
  have : Module.Finite K J :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have : Module.Finite K (ProdAlg B (Abelian K)) :=
    Module.Finite.equiv (NonAssocAlgebra.toLinearEquiv e)
  have hfinB : Module.Finite K B :=
    Module.Finite.of_injective
      (NonAssocAlgebra.Ideal.homToLinearMap (ProdAlg.inl K B (Abelian K)))
      (ProdAlg.inl_injective (R := K) (L := B) (M := Abelian K))
  have hpos : 0 < Module.finrank K B := Module.finrank_pos
  let eLin : ProdAlg B (Abelian K) ≃ₗ[K] B × K :=
    (ProdAlg.toProdLinearEquiv K B (Abelian K)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K B) (Abelian.toLinearEquiv K K))
  have h1 : Module.finrank K B + 1 = Module.finrank K J := by
    rw [(NonAssocAlgebra.toLinearEquiv e).finrank_eq, eLin.finrank_eq,
      Module.finrank_prod (R := K) (M := B) (M' := K), Module.finrank_self]
  omega

/-- Every nontrivial finite-dimensional nilpotent commutative non-associative `K`-algebra without a
nonzero central component satisfies `1 ≤ finrank K (Z(J)) < finrank K J` (in particular
`2 ≤ finrank K J`). -/
theorem one_le_finrank_annihilator_lt_of_not_hasCentralComponent {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [FiniteDimensional K J] [Nontrivial J] (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hns : ¬ HasCentralComponent K J) :
    1 ≤ Module.finrank K (NonAssocAlgebra.annihilator K J) ∧
      Module.finrank K (NonAssocAlgebra.annihilator K J) < Module.finrank K J := by
  have hann_ne : NonAssocAlgebra.annihilator K J ≠ ⊥ :=
    NonAssocAlgebra.annihilator_ne_bot_of_isNilpotent hnil
  have : Nontrivial (NonAssocAlgebra.annihilator K J) :=
    Submodule.nontrivial_iff_ne_bot.mpr hann_ne
  have h1 : 1 ≤ Module.finrank K (NonAssocAlgebra.annihilator K J) := Module.finrank_pos
  refine ⟨h1, ?_⟩
  by_contra hge
  have hle : Module.finrank K J ≤ Module.finrank K (NonAssocAlgebra.annihilator K J) := by omega
  have hann_top : NonAssocAlgebra.annihilator K J = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)
  have hsq_bot : NonAssocAlgebra.squareSubmodule K J = ⊥ := by
    rw [eq_bot_iff, NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    have hx : x ∈ NonAssocAlgebra.annihilator K J := hann_top ▸ Submodule.mem_top
    rw [Submodule.mem_bot]
    exact (NonAssocAlgebra.mem_annihilator_iff.mp hx y).1
  apply hns
  rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule, hann_top, hsq_bot]
  intro htop
  obtain ⟨z, hz⟩ := exists_ne (0 : J)
  exact hz ((Submodule.mem_bot K).mp (htop Submodule.mem_top))

end SplitAndCancellation

/-! ### 2. Allowable Subspaces, `Aut(A)`-Orbits, and Skjelbred--Sund Classification -/

/-- Bundled commutative Jordan algebra over `K` in universe `u`. -/
structure CommJordanAlg (K : Type u) [Field K] : Type (u + 1) where
  /-- Underlying carrier type of the algebra. -/
  carrier : Type u
  /-- Non-unital non-associative commutative ring structure. -/
  instCommRing : NonUnitalNonAssocCommRing carrier
  /-- `K`-module structure. -/
  instModule : Module K carrier
  /-- Left scalar tower structure. -/
  instIsScalarTower : IsScalarTower K carrier carrier
  /-- Right scalar commutativity structure. -/
  instSMulCommClass : SMulCommClass K carrier carrier
  /-- Commutative Jordan identity. -/
  instIsCommJordan : IsCommJordan carrier

namespace CommJordanAlg

instance instCoeSort (K : Type u) [Field K] : CoeSort (CommJordanAlg K) (Type u) :=
  ⟨CommJordanAlg.carrier⟩

attribute [instance] CommJordanAlg.instCommRing CommJordanAlg.instModule
  CommJordanAlg.instIsScalarTower CommJordanAlg.instSMulCommClass CommJordanAlg.instIsCommJordan

/-- Isomorphism relation on `CommJordanAlg K`. -/
def isoSetoid (K : Type u) [Field K] : Setoid (CommJordanAlg K) where
  r A B := Nonempty (A ≃ₙₐ[K] B)
  iseqv :=
    ⟨fun _ ↦ ⟨NonUnitalAlgEquiv.refl K _⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp] theorem isoSetoid_iff {K : Type u} [Field K] (A B : CommJordanAlg K) :
    isoSetoid K A B ↔ Nonempty (A ≃ₙₐ[K] B) :=
  Iff.rfl

end CommJordanAlg

section AllowableSubspaces

variable (K : Type u) (A : Type v) [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsCommJordan A]

/-- The set `𝒢_s(A)` (denoted `U_s(A)` in Skjelbred--Sund theory) of `s`-dimensional subspaces
`W ≤ H^2(A, K)` whose subspace radical `Z(A) ∩ W^⊥` vanishes. -/
def allowableSubspaces (s : ℕ) : Type (max u v) :=
  { W : Submodule K (H2 K A K) // Module.finrank K W = s ∧ subspaceRadical W = ⊥ }

/-- The `Aut_K(A)`-orbit equivalence relation on `allowableSubspaces K A s`. -/
def autOrbitSetoid (s : ℕ) : Setoid (allowableSubspaces K A s) where
  r W₁ W₂ := ∃ φ : A ≃ₙₐ[K] A,
    W₁.val.map (actH2 (V := K) φ : H2 K A K →ₗ[K] H2 K A K) = W₂.val
  iseqv :=
    ⟨fun W ↦ ⟨NonUnitalAlgEquiv.refl K A, by
       ext c
       simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, actH2_refl, exists_eq_right]⟩,
     fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by
       rw [← hφ]
       ext c
       simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
       refine ⟨fun ⟨y, ⟨x, hx, hy⟩, hc⟩ ↦ ?_, fun hc ↦ ⟨actH2 (V := K) φ c, ⟨c, hc, rfl⟩, ?_⟩⟩
       · rw [← hc, ← hy, ← actH2_symm, (actH2 (V := K) φ).symm_apply_apply]
         exact hx
       · rw [← actH2_symm, (actH2 (V := K) φ).symm_apply_apply]⟩,
     fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by
       rw [← hψ, ← hφ]
       ext c
       simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
       refine ⟨fun ⟨x, hx, hc⟩ ↦ ⟨actH2 (V := K) φ x, ⟨x, hx, rfl⟩, ?_⟩,
         fun ⟨y, ⟨x, hx, hy⟩, hc⟩ ↦ ⟨x, hx, ?_⟩⟩
       · rw [← hc, actH2_trans]
       · rw [← hc, ← hy, actH2_trans]⟩⟩

variable {K A}

@[simp] theorem allowableSubspaces_finrank {s : ℕ} (W : allowableSubspaces K A s) :
    Module.finrank K W.val = s :=
  W.property.1

@[simp] theorem allowableSubspaces_subspaceRadical {s : ℕ} (W : allowableSubspaces K A s) :
    subspaceRadical W.val = ⊥ :=
  W.property.2

@[simp] theorem autOrbitSetoid_iff {s : ℕ} (W₁ W₂ : allowableSubspaces K A s) :
    autOrbitSetoid K A s W₁ W₂ ↔
      ∃ φ : A ≃ₙₐ[K] A, W₁.val.map (actH2 (V := K) φ : H2 K A K →ₗ[K] H2 K A K) = W₂.val :=
  Iff.rfl

/-- Chooses a Jordan 2-cocycle `θ ∈ Z^2(A, Fin s → K)` whose coordinate classes form a basis of
`W ∈ allowableSubspaces K A s`. -/
noncomputable def cocycleOfAllowable {s : ℕ} [NeZero s] (W : allowableSubspaces K A s) :
    cocycleSubmodule K A (Fin s → K) :=
  let _ : Module.Finite K W.val :=
      Module.finite_of_finrank_pos (by rw [W.property.1]; exact NeZero.pos s)
  let b : Module.Basis (Fin s) K W.val := (Module.finBasis K W.val).reindex (finCongr W.property.1)
  piCocycle fun i ↦ Classical.choose (H2.mk_surjective (b i).val)

@[simp] theorem coordSpan_cocycleOfAllowable {s : ℕ} [NeZero s] (W : allowableSubspaces K A s) :
    coordSpan (cocycleOfAllowable W) = W.val := by
  let _ : Module.Finite K W.val :=
      Module.finite_of_finrank_pos (by rw [W.property.1]; exact NeZero.pos s)
  let b : Module.Basis (Fin s) K W.val := (Module.finBasis K W.val).reindex (finCongr W.property.1)
  have hmk : ∀ i : Fin s, H2.mk K A K (coordCocycle (cocycleOfAllowable W) i) = (b i).val :=
    fun i ↦ by
      change H2.mk K A K (coordCocycle (piCocycle fun j ↦
        Classical.choose (H2.mk_surjective (b j).val)) i) = (b i).val
      rw [coordCocycle_piCocycle]
      exact Classical.choose_spec (H2.mk_surjective (b i).val)
  rw [coordSpan_def]
  have hrange : Set.range (fun i ↦ H2.mk K A K (coordCocycle (cocycleOfAllowable W) i)) =
      W.val.subtype '' Set.range b := by
    ext c
    simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(b i).val, (b i).property, ⟨i, rfl⟩, (hmk i).symm.trans hi⟩,
      fun ⟨_, _, ⟨i, hi1⟩, hi2⟩ ↦ ⟨i, (hmk i).trans (congrArg Subtype.val hi1 |>.trans hi2)⟩⟩
  rw [hrange, ← Submodule.map_span W.val.subtype (Set.range b), b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

@[simp] theorem annihilator_inf_cocycleRadical_cocycleOfAllowable {s : ℕ} [NeZero s]
    (W : allowableSubspaces K A s) :
    NonAssocAlgebra.annihilator K A ⊓
        cocycleRadical (cocycleOfAllowable W : A →ₗ[K] A →ₗ[K] (Fin s → K)) = ⊥ := by
  rw [annihilator_inf_cocycleRadical_eq_subspaceRadical, coordSpan_cocycleOfAllowable]
  exact W.property.2

theorem not_hasCentralComponent_centralExt_cocycleOfAllowable {s : ℕ} [NeZero s]
    (W : allowableSubspaces K A s) :
    ¬ HasCentralComponent K (CentralExt (cocycleOfAllowable W)) := by
  rw [CentralExt.hasCentralComponent_iff_not_linearIndependent (cocycleOfAllowable W)
    (annihilator_inf_cocycleRadical_cocycleOfAllowable W), not_not]
  let _ : Module.Finite K W.val :=
      Module.finite_of_finrank_pos (by rw [W.property.1]; exact NeZero.pos s)
  let b : Module.Basis (Fin s) K W.val := (Module.finBasis K W.val).reindex (finCongr W.property.1)
  have hmk : ∀ i : Fin s, H2.mk K A K (coordCocycle (cocycleOfAllowable W) i) = (b i).val :=
    fun i ↦ by
      change H2.mk K A K (coordCocycle (piCocycle fun j ↦
        Classical.choose (H2.mk_surjective (b j).val)) i) = (b i).val
      rw [coordCocycle_piCocycle]
      exact Classical.choose_spec (H2.mk_surjective (b i).val)
  simp_rw [hmk]
  exact b.linearIndependent.map' W.val.subtype (Submodule.ker_subtype W.val)

/-- Orbit-equivalent allowable subspaces yield isomorphic central extensions. -/
theorem cocycleOfAllowable_equiv_of_orbit {s : ℕ} [NeZero s]
    (W₁ W₂ : allowableSubspaces K A s) (h : autOrbitSetoid K A s W₁ W₂) :
    Nonempty (CentralExt (cocycleOfAllowable W₁) ≃ₙₐ[K] CentralExt (cocycleOfAllowable W₂)) := by
  obtain ⟨φ, hφ⟩ := h
  rw [CentralExt.equiv_iff_exists_aut_map_coordSpan
    (cocycleOfAllowable W₁) (cocycleOfAllowable W₂)
    (annihilator_inf_cocycleRadical_cocycleOfAllowable W₁)
    (annihilator_inf_cocycleRadical_cocycleOfAllowable W₂)
    (not_hasCentralComponent_centralExt_cocycleOfAllowable W₁)
    (not_hasCentralComponent_centralExt_cocycleOfAllowable W₂)]
  refine ⟨φ, ?_⟩
  rwa [coordSpan_cocycleOfAllowable, coordSpan_cocycleOfAllowable]

/-- Isomorphic central extensions arising from allowable subspaces lie in the same
`Aut(A)`-orbit. -/
theorem orbit_of_cocycleOfAllowable_equiv {s : ℕ} [NeZero s]
    (W₁ W₂ : allowableSubspaces K A s)
    (heq : Nonempty (CentralExt (cocycleOfAllowable W₁) ≃ₙₐ[K]
      CentralExt (cocycleOfAllowable W₂))) :
    autOrbitSetoid K A s W₁ W₂ := by
  rw [CentralExt.equiv_iff_exists_aut_map_coordSpan
    (cocycleOfAllowable W₁) (cocycleOfAllowable W₂)
    (annihilator_inf_cocycleRadical_cocycleOfAllowable W₁)
    (annihilator_inf_cocycleRadical_cocycleOfAllowable W₂)
    (not_hasCentralComponent_centralExt_cocycleOfAllowable W₁)
    (not_hasCentralComponent_centralExt_cocycleOfAllowable W₂)] at heq
  obtain ⟨φ, hφ⟩ := heq
  rw [coordSpan_cocycleOfAllowable, coordSpan_cocycleOfAllowable] at hφ
  exact ⟨φ, hφ⟩

/-- Realizes a central-component-free Jordan algebra `J₀` with `J₀ ⧸ Z(J₀) ≃ₙₐ[K] A` and
`finrank K Z(J₀) = s` from an allowable subspace `W ∈ allowableSubspaces K A s`. -/
theorem exists_allowable_equiv_of_quotient_equiv {J₀ : Type w}
    [NonUnitalNonAssocCommRing J₀] [Module K J₀] [IsScalarTower K J₀ J₀] [SMulCommClass K J₀ J₀]
    [IsCommJordan J₀] {s : ℕ} [NeZero s]
    (hJns : ¬ HasCentralComponent K J₀)
    (hJann : Module.finrank K (NonAssocAlgebra.annihilator K J₀) = s)
    (eA : (J₀ ⧸ annihilatorIdeal K J₀) ≃ₙₐ[K] A) :
    ∃ W : allowableSubspaces K A s,
      Nonempty (CentralExt (cocycleOfAllowable W) ≃ₙₐ[K] J₀) := by
  have : FiniteDimensional K (NonAssocAlgebra.annihilator K J₀) :=
    Module.finite_of_finrank_pos (by rw [hJann]; exact NeZero.pos s)
  obtain ⟨θ₀, hθ₀, ⟨Φ₀⟩⟩ :=
    CentralExt.exists_equiv_fin_quotient_annihilator (K := K) (J := J₀) hJann
  let θ : cocycleSubmodule K A (Fin s → K) := comapCocycle eA.symm θ₀
  have hθ : NonAssocAlgebra.annihilator K A ⊓
      cocycleRadical (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) = ⊥ := by
    dsimp only [θ, comapCocycle_coe]
    rw [annihilator_inf_cocycleRadical_comapBilin, hθ₀, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr eA.symm.injective]
  have hΦ : CentralExt θ ≃ₙₐ[K] J₀ :=
    (CentralExt.equivOfEquiv eA (LinearEquiv.refl K (Fin s → K)) θ₀).trans Φ₀
  have hnsθ : ¬ HasCentralComponent K (CentralExt θ) := fun hs ↦
    hJns ((hasCentralComponent_congr hΦ).mp hs)
  have hli : LinearIndependent K (fun i : Fin s ↦ H2.mk K A K (coordCocycle θ i)) := by
    by_contra hdep
    exact hnsθ ((CentralExt.hasCentralComponent_iff_not_linearIndependent θ hθ).mpr hdep)
  let b : Module.Basis (Fin s) K (coordSpan θ) := Module.Basis.span hli
  let W : allowableSubspaces K A s :=
    ⟨coordSpan θ, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin],
      by rw [← annihilator_inf_cocycleRadical_eq_subspaceRadical, hθ]⟩
  have heqv : Nonempty (CentralExt (cocycleOfAllowable W) ≃ₙₐ[K] CentralExt θ) := by
    rw [CentralExt.equiv_iff_exists_aut_map_coordSpan
      (cocycleOfAllowable W) θ (annihilator_inf_cocycleRadical_cocycleOfAllowable W)
      hθ (not_hasCentralComponent_centralExt_cocycleOfAllowable W) hnsθ]
    refine ⟨NonUnitalAlgEquiv.refl K A, ?_⟩
    rw [coordSpan_cocycleOfAllowable]
    ext c
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, actH2_refl, exists_eq_right, W]
  obtain ⟨Φ₁⟩ := heqv
  exact ⟨W, ⟨Φ₁.trans hΦ⟩⟩

end AllowableSubspaces

section FixedQuotientBijection

variable (K : Type u) (A : Type u) [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [IsCommJordan A]

/-- Bundled central-component-free nilpotent Jordan algebras `J` with `finrank K Z(J) = s` and
`J ⧸ Z(J) ≃ₙₐ[K] A`. -/
def FixedQuotientExtension (s : ℕ) : Type (u + 1) :=
  { J : CommJordanAlg K //
    NonAssocAlgebra.IsNilpotent K J ∧ ¬ HasCentralComponent K J ∧
      Module.finrank K (NonAssocAlgebra.annihilator K J) = s ∧
      Nonempty ((J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] A) }

/-- Isomorphism equivalence relation on `FixedQuotientExtension K A s`. -/
def fixedQuotientSetoid (s : ℕ) : Setoid (FixedQuotientExtension K A s) :=
  (CommJordanAlg.isoSetoid K).comap Subtype.val

section
variable {K A}
omit [IsScalarTower K A A] [SMulCommClass K A A] [IsCommJordan A] in
@[simp] theorem fixedQuotientSetoid_iff {s : ℕ} (J₁ J₂ : FixedQuotientExtension K A s) :
    fixedQuotientSetoid K A s J₁ J₂ ↔ Nonempty (J₁.val ≃ₙₐ[K] J₂.val) :=
  Iff.rfl
end

/-- Fixed-quotient Skjelbred--Sund bijection: `Aut(A)`-orbits in `allowableSubspaces K A s`
biject onto isomorphism classes of central-component-free nilpotent extensions of `A` with
`s`-dimensional center. -/
noncomputable def extOfAllowableEquiv (s : ℕ) [NeZero s]
    (hA : NonAssocAlgebra.IsNilpotent K A) :
    Quotient (autOrbitSetoid K A s) ≃ Quotient (fixedQuotientSetoid K A s) := by
  let f : allowableSubspaces K A s → FixedQuotientExtension K A s := fun W ↦
    ⟨⟨CentralExt (cocycleOfAllowable W), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance⟩,
      isNilpotent_centralExt_of_isNilpotent (cocycleOfAllowable W) hA,
      not_hasCentralComponent_centralExt_cocycleOfAllowable W,
      by rw [CentralExt.finrank_annihilator_eq (cocycleOfAllowable W)
            (annihilator_inf_cocycleRadical_cocycleOfAllowable W),
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin],
      ⟨CentralExt.quotientAnnihilatorEquiv K (cocycleOfAllowable W)
        (annihilator_inf_cocycleRadical_cocycleOfAllowable W)⟩⟩
  let F : Quotient (autOrbitSetoid K A s) → Quotient (fixedQuotientSetoid K A s) :=
    Quotient.map f fun W₁ W₂ h ↦ cocycleOfAllowable_equiv_of_orbit W₁ W₂ h
  refine Equiv.ofBijective F ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨W₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨W₂, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (orbit_of_cocycleOfAllowable_equiv W₁ W₂ (Quotient.exact hq))
  · obtain ⟨⟨J₀, _, hJns, hJann, ⟨eA⟩⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨W, ⟨Φ⟩⟩ := exists_allowable_equiv_of_quotient_equiv hJns hJann eA
    exact ⟨⟦W⟧, Quotient.sound ⟨Φ⟩⟩

end FixedQuotientBijection

section GlobalSkjelbredSund

variable (K : Type u) [Field K]

/-- Bundled `m`-dimensional finite-dimensional nilpotent commutative Jordan `K`-algebras. -/
def FiniteNilpotentJordan (m : ℕ) : Type (u + 1) :=
  { A : CommJordanAlg K //
    Module.Finite K A ∧ Module.finrank K A = m ∧ NonAssocAlgebra.IsNilpotent K A }

/-- Isomorphism equivalence relation on `FiniteNilpotentJordan K m`. -/
def finiteNilpotentJordanSetoid (m : ℕ) : Setoid (FiniteNilpotentJordan K m) :=
  (CommJordanAlg.isoSetoid K).comap Subtype.val

section
variable {K}
@[simp] theorem finiteNilpotentJordanSetoid_iff {m : ℕ}
    (A B : FiniteNilpotentJordan K m) :
    finiteNilpotentJordanSetoid K m A B ↔ Nonempty (A.val ≃ₙₐ[K] B.val) :=
  Iff.rfl
end

/-- Transfers any `m`-dimensional nilpotent commutative Jordan algebra `A : Type v` (in an
arbitrary universe) to an isomorphic representative in `FiniteNilpotentJordan K m` in universe `u`
via `LinearMap.BilinAlg`. -/
noncomputable def FiniteNilpotentJordan.ofUniversal {A : Type v}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsCommJordan A] [Module.Finite K A] {m : ℕ} (hm : Module.finrank K A = m)
    (hnil : NonAssocAlgebra.IsNilpotent K A) :
    Σ A₀ : FiniteNilpotentJordan K m, A ≃ₙₐ[K] A₀.val := by
  let eLin : A ≃ₗ[K] (Fin m → K) := ((Module.finBasis K A).reindex (finCongr hm)).equivFun
  let μ := transportMul eLin
  let _instR : NonUnitalNonAssocCommRing (BilinAlg μ) :=
    bilinAlgCommRingOfSymm (transportMul_symm eLin)
  let _instJ : IsCommJordan (BilinAlg μ) :=
    bilinAlgIsCommJordanOf (transportMul_symm eLin) (transportMul_jordan eLin)
  let eAlg : A ≃ₙₐ[K] BilinAlg μ := transportAlgEquiv eLin
  let _instFin : Module.Finite K (BilinAlg μ) :=
    Module.Finite.equiv (NonAssocAlgebra.toLinearEquiv eAlg)
  have hdim : Module.finrank K (BilinAlg μ) = m := by
    rw [← (NonAssocAlgebra.toLinearEquiv eAlg).finrank_eq, hm]
  exact ⟨⟨⟨BilinAlg μ, _instR, inferInstance, inferInstance, inferInstance, _instJ⟩,
    _instFin, hdim, (NonAssocAlgebra.isNilpotent_congr eAlg).mp hnil⟩, eAlg⟩

/-- Bundled central-component-free `n`-dimensional nilpotent commutative Jordan `K`-algebras with
`s`-dimensional center. -/
def NoCentralCompNilpotentJordan (n s : ℕ) : Type (u + 1) :=
  { J : CommJordanAlg K //
    Module.Finite K J ∧ Module.finrank K J = n ∧ NonAssocAlgebra.IsNilpotent K J ∧
      ¬ HasCentralComponent K J ∧ Module.finrank K (NonAssocAlgebra.annihilator K J) = s }

/-- Isomorphism equivalence relation on `NoCentralCompNilpotentJordan K n s`. -/
def noCentralCompNilpotentJordanSetoid (n s : ℕ) :
    Setoid (NoCentralCompNilpotentJordan K n s) :=
  (CommJordanAlg.isoSetoid K).comap Subtype.val

section
variable {K}
@[simp] theorem noCentralCompNilpotentJordanSetoid_iff {n s : ℕ}
    (J₁ J₂ : NoCentralCompNilpotentJordan K n s) :
    noCentralCompNilpotentJordanSetoid K n s J₁ J₂ ↔ Nonempty (J₁.val ≃ₙₐ[K] J₂.val) :=
  Iff.rfl
end

/-- Transfers any `n`-dimensional central-component-free nilpotent Jordan algebra `J : Type v` with
`s`-dimensional center to an isomorphic representative in `NoCentralCompNilpotentJordan K n s` in
universe `u` via `LinearMap.BilinAlg`. -/
noncomputable def NoCentralCompNilpotentJordan.ofUniversal {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] {n s : ℕ} (hn : Module.finrank K J = n)
    (hnil : NonAssocAlgebra.IsNilpotent K J) (hns : ¬ HasCentralComponent K J)
    (hs : Module.finrank K (NonAssocAlgebra.annihilator K J) = s) :
    Σ J₀ : NoCentralCompNilpotentJordan K n s, J ≃ₙₐ[K] J₀.val := by
  let eLin : J ≃ₗ[K] (Fin n → K) := ((Module.finBasis K J).reindex (finCongr hn)).equivFun
  let μ := transportMul eLin
  let _instR : NonUnitalNonAssocCommRing (BilinAlg μ) :=
    bilinAlgCommRingOfSymm (transportMul_symm eLin)
  let _instJ : IsCommJordan (BilinAlg μ) :=
    bilinAlgIsCommJordanOf (transportMul_symm eLin) (transportMul_jordan eLin)
  let eAlg : J ≃ₙₐ[K] BilinAlg μ := transportAlgEquiv eLin
  let _instFin : Module.Finite K (BilinAlg μ) :=
    Module.Finite.equiv (NonAssocAlgebra.toLinearEquiv eAlg)
  have hdim : Module.finrank K (BilinAlg μ) = n := by
    rw [← (NonAssocAlgebra.toLinearEquiv eAlg).finrank_eq, hn]
  have hann : Module.finrank K (NonAssocAlgebra.annihilator K (BilinAlg μ)) = s := by
    rw [← NonAssocAlgebra.annihilator_map eAlg, ((NonAssocAlgebra.toLinearEquiv eAlg).submoduleMap
      (NonAssocAlgebra.annihilator K J)).symm.finrank_eq, hs]
  exact ⟨⟨⟨BilinAlg μ, _instR, inferInstance, inferInstance, inferInstance, _instJ⟩,
    _instFin, hdim, (NonAssocAlgebra.isNilpotent_congr eAlg).mp hnil,
    fun h ↦ hns ((hasCentralComponent_congr eAlg).mpr h), hann⟩, eAlg⟩

/-- Skjelbred--Sund classification bijection for commutative nilpotent Jordan algebras:
for `1 ≤ s < n`, the disjoint union `⨆ [A], allowableSubspaces K A s / Aut(A)` over isomorphism
classes `[A]` of `(n - s)`-dimensional nilpotent Jordan algebras maps bijectively onto isomorphism
classes of central-component-free `n`-dimensional nilpotent Jordan algebras with `s`-dimensional
center. -/
noncomputable def skjelbredSundEquiv {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    (Σ c : Quotient (finiteNilpotentJordanSetoid K (n - s)),
        Quotient (autOrbitSetoid K c.out.val s)) ≃
      Quotient (noCentralCompNilpotentJordanSetoid K n s) := by
  have : NeZero s := ⟨by omega⟩
  let build : ∀ c : Quotient (finiteNilpotentJordanSetoid K (n - s)),
      allowableSubspaces K c.out.val s → NoCentralCompNilpotentJordan K n s := fun c W ↦
    let A := c.out.val
    let _ : Module.Finite K A := c.out.property.1
    let θ := cocycleOfAllowable W
    ⟨⟨CentralExt θ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
      Module.Finite.equiv (CentralExt.toProdLinearEquiv (R := K) θ).symm,
      by
        rw [(CentralExt.toProdLinearEquiv (R := K) θ).finrank_eq, Module.finrank_prod,
          c.out.property.2.1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        omega,
      isNilpotent_centralExt_of_isNilpotent θ c.out.property.2.2,
      not_hasCentralComponent_centralExt_cocycleOfAllowable W,
      by
        rw [CentralExt.finrank_annihilator_eq θ
            (annihilator_inf_cocycleRadical_cocycleOfAllowable W),
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]⟩
  let F : (Σ c : Quotient (finiteNilpotentJordanSetoid K (n - s)),
      Quotient (autOrbitSetoid K c.out.val s)) →
        Quotient (noCentralCompNilpotentJordanSetoid K n s) :=
    fun ⟨c, q⟩ ↦ Quotient.liftOn q (fun W ↦ ⟦build c W⟧) fun W₁ W₂ h ↦
      Quotient.sound (cocycleOfAllowable_equiv_of_orbit W₁ W₂ h)
  refine Equiv.ofBijective F ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨W₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨W₂, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨Φ⟩ : Nonempty (CentralExt (cocycleOfAllowable W₁) ≃ₙₐ[K]
        CentralExt (cocycleOfAllowable W₂)) := Quotient.exact hq
    have hq₁ := CentralExt.quotientAnnihilatorEquiv K (cocycleOfAllowable W₁)
      (annihilator_inf_cocycleRadical_cocycleOfAllowable W₁)
    have hq₂ := CentralExt.quotientAnnihilatorEquiv K (cocycleOfAllowable W₂)
      (annihilator_inf_cocycleRadical_cocycleOfAllowable W₂)
    let I₁ := annihilatorIdeal K (CentralExt (cocycleOfAllowable W₁))
    let I₂ := annihilatorIdeal K (CentralExt (cocycleOfAllowable W₂))
    let fQ : (CentralExt (cocycleOfAllowable W₁) ⧸ I₁) →ₙₐ[K]
        (CentralExt (cocycleOfAllowable W₂) ⧸ I₂) :=
      I₁.liftQ (I₂.mkQ.comp (Φ : _ →ₙₐ[K] _)) fun p hp ↦ by
        rw [NonAssocAlgebra.Ideal.mem_ker, NonUnitalAlgHom.comp_apply]
        change I₂.mkQ (Φ p) = 0
        rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, mem_annihilatorIdeal_iff]
        rw [mem_annihilatorIdeal_iff] at hp
        rw [← NonAssocAlgebra.annihilator_map Φ]
        exact ⟨p, hp, rfl⟩
    let gQ : (CentralExt (cocycleOfAllowable W₂) ⧸ I₂) →ₙₐ[K]
        (CentralExt (cocycleOfAllowable W₁) ⧸ I₁) :=
      I₂.liftQ (I₁.mkQ.comp (Φ.symm : _ →ₙₐ[K] _)) fun p hp ↦ by
        rw [NonAssocAlgebra.Ideal.mem_ker, NonUnitalAlgHom.comp_apply]
        change I₁.mkQ (Φ.symm p) = 0
        rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, mem_annihilatorIdeal_iff]
        rw [mem_annihilatorIdeal_iff] at hp
        rw [← NonAssocAlgebra.annihilator_map Φ.symm]
        exact ⟨p, hp, rfl⟩
    let eQ : (CentralExt (cocycleOfAllowable W₁) ⧸ I₁) ≃ₙₐ[K]
        (CentralExt (cocycleOfAllowable W₂) ⧸ I₂) :=
      { toFun := fQ
        invFun := gQ
        left_inv := fun q ↦ by
          obtain ⟨p, rfl⟩ := I₁.mkQ_surjective q
          dsimp only [fQ, gQ]
          rw [NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply,
            NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply]
          change I₁.mkQ (Φ.symm (Φ p)) = I₁.mkQ p
          rw [Φ.symm_apply_apply]
        right_inv := fun q ↦ by
          obtain ⟨p, rfl⟩ := I₂.mkQ_surjective q
          dsimp only [fQ, gQ]
          rw [NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply,
            NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply]
          change I₂.mkQ (Φ (Φ.symm p)) = I₂.mkQ p
          rw [Φ.apply_symm_apply]
        map_mul' := map_mul fQ
        map_add' := map_add fQ
        map_smul' := map_smul fQ }
    have hc : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound ⟨hq₁.symm.trans (eQ.trans hq₂)⟩
    subst hc
    exact Sigma.ext rfl
      (heq_of_eq (Quotient.sound (orbit_of_cocycleOfAllowable_equiv W₁ W₂ ⟨Φ⟩)))
  · obtain ⟨J, rfl⟩ := Quotient.exists_rep q
    rcases J with ⟨J₀, hJfin, hJdim, hJnil, hJns, hJann⟩
    have : Module.Finite K J₀ := hJfin
    let I := annihilatorIdeal K J₀
    let A₀ := J₀ ⧸ I
    have hAdim : Module.finrank K A₀ = n - s := by
      have hsum : Module.finrank K A₀ + Module.finrank K I.toSubmodule = Module.finrank K J₀ :=
        Submodule.finrank_quotient_add_finrank I.toSubmodule
      change Module.finrank K A₀ + Module.finrank K (NonAssocAlgebra.annihilator K J₀) =
        Module.finrank K J₀ at hsum
      rw [hJdim, hJann] at hsum
      omega
    have hAnil : NonAssocAlgebra.IsNilpotent K A₀ :=
      NonAssocAlgebra.IsNilpotent.map_surjective I.mkQ_surjective hJnil
    have : Module.Finite K A₀ := inferInstanceAs (Module.Finite K (J₀ ⧸ I.toSubmodule))
    let Aobj : FiniteNilpotentJordan K (n - s) :=
      ⟨⟨A₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
        inferInstance, hAdim, hAnil⟩
    let c : Quotient (finiteNilpotentJordanSetoid K (n - s)) := ⟦Aobj⟧
    obtain ⟨eA0⟩ : Nonempty (c.out.val ≃ₙₐ[K] Aobj.val) := Quotient.exact (Quotient.out_eq c)
    obtain ⟨W, ⟨Φ⟩⟩ := exists_allowable_equiv_of_quotient_equiv hJns hJann eA0.symm
    exact ⟨⟨c, ⟦W⟧⟩, Quotient.sound ⟨Φ⟩⟩

end GlobalSkjelbredSund

/-! ### 3. Sharpness Bounds and Nontrivial Domain Witness on `Abelian (Fin 2 → ℚ)` -/

section Witness

/-- For any `s ≥ 2`, `allowableSubspaces K (Abelian K) s` is empty, since `H^2(Abelian K, K)`
is at most 1-dimensional. -/
theorem isEmpty_allowableSubspaces_abelian_of_two_le {K : Type u} [Field K] {s : ℕ}
    (hs : 2 ≤ s) : IsEmpty (allowableSubspaces K (Abelian K) s) := by
  refine ⟨fun ⟨W, hdim, _⟩ ↦ ?_⟩
  let η₀ : cocycleSubmodule K (Abelian K) K :=
    ⟨LinearMap.mk₂ K (fun x y ↦ x.val * y.val)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
     ⟨fun _ _ ↦ mul_comm _ _, fun _ _ ↦ by simp⟩⟩
  let c₀ := H2.mk K (Abelian K) K η₀
  have hspan : W ≤ Submodule.span K {c₀} := fun c _ ↦ by
    induction c using H2.induction_on with
    | h θ =>
      let r : K := (θ : Abelian K →ₗ[K] Abelian K →ₗ[K] K) (Abelian.mk 1) (Abelian.mk 1)
      have hθ : θ = r • η₀ := by
        refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
        have hx : x = x.val • (Abelian.mk 1 : Abelian K) :=
          Abelian.ext (by change x.val = x.val • (1 : K); simp)
        have hy : y = y.val • (Abelian.mk 1 : Abelian K) :=
          Abelian.ext (by change y.val = y.val • (1 : K); simp)
        conv_lhs => rw [hx, hy]
        simp only [LinearMap.map_smul, smul_eq_mul, SetLike.val_smul,
          LinearMap.smul_apply, η₀, LinearMap.mk₂_apply]
        change x.val * (y.val * r) = r * (x.val * y.val)
        ring
      rw [hθ, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton c₀))
  have hle : Module.finrank K W ≤ Module.finrank K (Submodule.span K {c₀}) :=
    Submodule.finrank_mono hspan
  have h1 : Module.finrank K (Submodule.span K {c₀}) ≤ 1 := by
    by_cases hc0 : c₀ = 0
    · rw [hc0, Submodule.span_zero_singleton, finrank_bot]
      omega
    · rw [finrank_span_singleton hc0]
  omega

private def witnessPosCocycleRat :
    cocycleSubmodule ℚ (Abelian (Fin 2 → ℚ)) ℚ :=
  ⟨LinearMap.mk₂ ℚ (fun x y ↦ x.val 0 * y.val 0 + x.val 1 * y.val 1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
   ⟨fun x y ↦ by dsimp; ring, fun x y ↦ by simp⟩⟩

private theorem witnessPosCocycleRat_apply (x y : Abelian (Fin 2 → ℚ)) :
    (witnessPosCocycleRat : _ →ₗ[ℚ] _ →ₗ[ℚ] ℚ) x y = x.val 0 * y.val 0 + x.val 1 * y.val 1 :=
  rfl

private def witnessSplitCocycleRat :
    cocycleSubmodule ℚ (Abelian (Fin 2 → ℚ)) ℚ :=
  ⟨LinearMap.mk₂ ℚ (fun x y ↦ x.val 0 * y.val 0 - x.val 1 * y.val 1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
   ⟨fun x y ↦ by dsimp; ring, fun x y ↦ by simp⟩⟩

private theorem witnessSplitCocycleRat_apply (x y : Abelian (Fin 2 → ℚ)) :
    (witnessSplitCocycleRat : _ →ₗ[ℚ] _ →ₗ[ℚ] ℚ) x y = x.val 0 * y.val 0 - x.val 1 * y.val 1 :=
  rfl

/-- Concrete `[Nontrivial]` Skjelbred--Sund witness over `ℚ`: on `A = Abelian (Fin 2 → ℚ)`,
the two 1-dimensional allowable subspaces spanned by `x₀y₀ + x₁y₁` and `x₀y₀ - x₁y₁` lie in
distinct `Aut(A)`-orbits, producing two non-isomorphic 3-dimensional central-component-free
nilpotent Jordan algebras over `ℚ` with 1-dimensional center via `skjelbredSundEquiv`. -/
theorem skjelbredSund_dim_three_rank_one_rat :
    ∃ (c : Quotient (finiteNilpotentJordanSetoid ℚ 2))
      (W₁ W₂ : allowableSubspaces ℚ c.out.val 1),
      ⟦W₁⟧ ≠ (⟦W₂⟧ : Quotient (autOrbitSetoid ℚ c.out.val 1)) ∧
      skjelbredSundEquiv ℚ (n := 3) (s := 1) le_rfl (by omega) ⟨c, ⟦W₁⟧⟩ ≠
        skjelbredSundEquiv ℚ (n := 3) (s := 1) le_rfl (by omega) ⟨c, ⟦W₂⟧⟩ := by
  let _instFin : Module.Finite ℚ (Abelian (Fin 2 → ℚ)) :=
    Module.Finite.equiv (Abelian.toLinearEquiv ℚ (Fin 2 → ℚ)).symm
  have hdim : Module.finrank ℚ (Abelian (Fin 2 → ℚ)) = 2 := by
    rw [(Abelian.toLinearEquiv ℚ (Fin 2 → ℚ)).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hnil : NonAssocAlgebra.IsNilpotent ℚ (Abelian (Fin 2 → ℚ)) := by
    refine ⟨2, by omega, ?_⟩
    rw [eq_bot_iff, NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    rw [Submodule.mem_bot]
    exact Abelian.mul_eq_zero x y
  let A₀ : FiniteNilpotentJordan ℚ 2 :=
    ⟨⟨Abelian (Fin 2 → ℚ), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance⟩, _instFin, hdim, hnil⟩
  let c : Quotient (finiteNilpotentJordanSetoid ℚ 2) := ⟦A₀⟧
  obtain ⟨e⟩ : Nonempty (c.out.val ≃ₙₐ[ℚ] A₀.val) := Quotient.exact (Quotient.out_eq c)
  have hmul0 : ∀ x y : c.out.val, x * y = 0 := fun x y ↦
    e.injective (by rw [map_mul, map_zero]; exact Abelian.mul_eq_zero (e x) (e y))
  let θ₁ : cocycleSubmodule ℚ c.out.val ℚ := comapCocycle e witnessPosCocycleRat
  let θ₂ : cocycleSubmodule ℚ c.out.val ℚ := comapCocycle e witnessSplitCocycleRat
  let x₁ := H2.mk ℚ c.out.val ℚ θ₁
  let x₂ := H2.mk ℚ c.out.val ℚ θ₂
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp (H2.mk_eq_zero_iff.mp h0)
    have hev := LinearMap.congr_fun
      (LinearMap.congr_fun hf (e.symm ⟨![1, 0]⟩)) (e.symm ⟨![1, 0]⟩)
    simp only [θ₁, comapCocycle_coe, comapBilin_apply, e.apply_symm_apply, coboundaryBilin_apply,
      hmul0, map_zero] at hev
    rw [witnessPosCocycleRat_apply] at hev
    norm_num at hev
  have hx₂_ne : x₂ ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp (H2.mk_eq_zero_iff.mp h0)
    have hev := LinearMap.congr_fun
      (LinearMap.congr_fun hf (e.symm ⟨![1, 0]⟩)) (e.symm ⟨![1, 0]⟩)
    simp only [θ₂, comapCocycle_coe, comapBilin_apply, e.apply_symm_apply, coboundaryBilin_apply,
      hmul0, map_zero] at hev
    rw [witnessSplitCocycleRat_apply] at hev
    norm_num at hev
  let U₁ : Submodule ℚ (H2 ℚ c.out.val ℚ) := Submodule.span ℚ {x₁}
  let U₂ : Submodule ℚ (H2 ℚ c.out.val ℚ) := Submodule.span ℚ {x₂}
  have hU₁_dim : Module.finrank ℚ U₁ = 1 := finrank_span_singleton hx₁_ne
  have hU₂_dim : Module.finrank ℚ U₂ = 1 := finrank_span_singleton hx₂_ne
  have hU₁_rad : subspaceRadical U₁ = ⊥ := by
    let Θ₁ := piCocycle ![θ₁]
    have hsp : coordSpan Θ₁ = U₁ := by
      rw [coordSpan_def]
      congr 1
      ext y
      simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff, Matrix.cons_val_zero,
        Θ₁, coordCocycle_piCocycle, x₁, Fin.isValue]
      tauto
    rw [← hsp, ← annihilator_inf_cocycleRadical_eq_subspaceRadical, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_cocycleRadical_iff] at hv
    have hv0 : (e v).val 0 = 0 := by
      have h := congrFun (hv.2 (e.symm ⟨![1, 0]⟩)) 0
      rw [← coordCocycle_apply Θ₁ 0 v (e.symm ⟨![1, 0]⟩)] at h
      simp only [Θ₁, θ₁, coordCocycle_piCocycle, Matrix.cons_val_zero, Fin.isValue,
        comapCocycle_coe, comapBilin_apply, e.apply_symm_apply] at h
      rw [witnessPosCocycleRat_apply] at h
      simpa using h
    have hv1 : (e v).val 1 = 0 := by
      have h := congrFun (hv.2 (e.symm ⟨![0, 1]⟩)) 0
      rw [← coordCocycle_apply Θ₁ 0 v (e.symm ⟨![0, 1]⟩)] at h
      simp only [Θ₁, θ₁, coordCocycle_piCocycle, Matrix.cons_val_zero, Fin.isValue,
        comapCocycle_coe, comapBilin_apply, e.apply_symm_apply] at h
      rw [witnessPosCocycleRat_apply] at h
      simpa using h
    rw [Submodule.mem_bot]
    apply e.injective
    rw [map_zero]
    apply Abelian.ext
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
  have hU₂_rad : subspaceRadical U₂ = ⊥ := by
    let Θ₂ := piCocycle ![θ₂]
    have hsp : coordSpan Θ₂ = U₂ := by
      rw [coordSpan_def]
      congr 1
      ext y
      simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff, Matrix.cons_val_zero,
        Θ₂, coordCocycle_piCocycle, x₂, Fin.isValue]
      tauto
    rw [← hsp, ← annihilator_inf_cocycleRadical_eq_subspaceRadical, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_cocycleRadical_iff] at hv
    have hv0 : (e v).val 0 = 0 := by
      have h := congrFun (hv.2 (e.symm ⟨![1, 0]⟩)) 0
      rw [← coordCocycle_apply Θ₂ 0 v (e.symm ⟨![1, 0]⟩)] at h
      simp only [Θ₂, θ₂, coordCocycle_piCocycle, Matrix.cons_val_zero, Fin.isValue,
        comapCocycle_coe, comapBilin_apply, e.apply_symm_apply] at h
      rw [witnessSplitCocycleRat_apply] at h
      simpa using h
    have hv1 : (e v).val 1 = 0 := by
      have h := congrFun (hv.2 (e.symm ⟨![0, 1]⟩)) 0
      rw [← coordCocycle_apply Θ₂ 0 v (e.symm ⟨![0, 1]⟩)] at h
      simp only [Θ₂, θ₂, coordCocycle_piCocycle, Matrix.cons_val_zero, Fin.isValue,
        comapCocycle_coe, comapBilin_apply, e.apply_symm_apply] at h
      rw [witnessSplitCocycleRat_apply] at h
      simpa using h
    rw [Submodule.mem_bot]
    apply e.injective
    rw [map_zero]
    apply Abelian.ext
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
  let W₁ : allowableSubspaces ℚ c.out.val 1 := ⟨U₁, hU₁_dim, hU₁_rad⟩
  let W₂ : allowableSubspaces ℚ c.out.val 1 := ⟨U₂, hU₂_dim, hU₂_rad⟩
  have hne : ⟦W₁⟧ ≠ (⟦W₂⟧ : Quotient (autOrbitSetoid ℚ c.out.val 1)) := by
    intro hq
    obtain ⟨φ, hφ⟩ := Quotient.exact hq
    have hmem : actH2 (V := ℚ) φ x₁ ∈ U₂ := by
      have hsub : actH2 (V := ℚ) φ x₁ ∈ W₂.val :=
        hφ ▸ Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton x₁))
      exact hsub
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hmk : H2.mk ℚ c.out.val ℚ (actCocycle (V := ℚ) φ θ₁) =
        H2.mk ℚ c.out.val ℚ (r • θ₂) := by
      rw [map_smul, ← actH2_mk]
      exact hr.symm
    obtain ⟨f, hf⟩ := H2.mk_eq_mk_iff.mp hmk
    have hev0 := LinearMap.congr_fun
      (LinearMap.congr_fun hf (e.symm ⟨![1, 0]⟩)) (e.symm ⟨![1, 0]⟩)
    have hev1 := LinearMap.congr_fun
      (LinearMap.congr_fun hf (e.symm ⟨![0, 1]⟩)) (e.symm ⟨![0, 1]⟩)
    simp only [actCocycle_apply_coe, actBilin_apply, θ₁, θ₂, comapCocycle_coe, comapBilin_apply,
      e.apply_symm_apply, LinearMap.add_apply, SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul,
      coboundaryBilin_apply, hmul0, map_zero, add_zero] at hev0 hev1
    rw [witnessPosCocycleRat_apply, witnessSplitCocycleRat_apply] at hev0 hev1
    have hsq0 : (e (φ (e.symm ⟨![1, 0]⟩))).val 0 ^ 2 +
        (e (φ (e.symm ⟨![1, 0]⟩))).val 1 ^ 2 = r := by
      simpa [pow_two] using hev0
    have hsq1 : (e (φ (e.symm ⟨![0, 1]⟩))).val 0 ^ 2 +
        (e (φ (e.symm ⟨![0, 1]⟩))).val 1 ^ 2 = -r := by
      simpa [pow_two] using hev1
    have hu0 : (e (φ (e.symm ⟨![1, 0]⟩))).val 0 = 0 := by nlinarith
    have hu1 : (e (φ (e.symm ⟨![1, 0]⟩))).val 1 = 0 := by nlinarith
    have h0 : φ (e.symm ⟨![1, 0]⟩) = 0 := by
      apply e.injective
      rw [map_zero]
      apply Abelian.ext
      ext i
      fin_cases i
      · simpa using hu0
      · simpa using hu1
    have h1 : (⟨![1, 0]⟩ : Abelian (Fin 2 → ℚ)) = 0 :=
      e.symm.injective (φ.injective (h0.trans (map_zero φ).symm) |>.trans (map_zero e.symm).symm)
    have h10 := congrArg (fun u : Abelian (Fin 2 → ℚ) ↦ u.val 0) h1
    simp at h10
  refine ⟨c, W₁, W₂, hne, fun h ↦ ?_⟩
  have hinj := (skjelbredSundEquiv ℚ (n := 3) (s := 1) le_rfl (by omega)).injective h
  exact hne (by simpa using hinj)

end Witness

end CommJordan
