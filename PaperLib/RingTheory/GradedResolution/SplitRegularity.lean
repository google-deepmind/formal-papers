module

public import PaperLib.RingTheory.GradedResolution.TensorResolution

import PaperLib.RingTheory.GradedResolution.DisjointSum
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Splitting Regularity Along Short Exact Sequences, Ideal Products, and Disjoint Supports

Over a field `k` and finite variable types `V`, `V₁`, `V₂`, this module formalizes the Hoa–Tam
splitting regularity lemmas:

1. **Short-exact-sequence regularity equalities**: exact `≠`-criteria along any short exact
   sequence `0 → X₁ → X₂ → X₃ → 0` of finitely generated graded `MvPolynomial V k`-modules
   (`TauCeti.polyReg_X₂_eq_max_of_ne`, `TauCeti.polyReg_X₁_eq_max_of_ne`,
   `TauCeti.polyReg_X₃_eq_max_of_ne`).
2. **Disjoint-variable ideal products**: the canonical graded isomorphism
   `I₁ ⊗[k] I₂ ≅ (I₁_ext * I₂_ext)` (`TauCeti.tensorOfIdealIso`) and the resulting regularity
   formulas for ideals and quotients (`TauCeti.polyReg_ofIdealObj_disjointMul`,
   `TauCeti.polyReg_quotientIdealObj_disjointMul`).
3. **Same-ring disjoint-support ideal sums**: invariance under `MvPolynomial.rename Subtype.val`
   (`TauCeti.polyReg_quotientIdealObj_rename_subtype`) and additivity of quotient regularity for
   sums of ideals generated on disjoint variable subsets `s₁, s₂ : Set V`
   (`TauCeti.polyReg_quotientIdealObj_disjointSubtypeSum`,
   `TauCeti.polyReg_quotientIdealObj_sup_of_disjoint_vars`).
4. **Domain-authentic witnesses over `ℚ`**: sharpness of nonzeroness in
   `polyReg_quotientIdealObj_disjointMul` (`TauCeti.witness_hoaTam_disjointMul_bot_sharp_rat`)
   and same-ring disjoint-support splitting on `Fin 3`
   (`TauCeti.witness_disjointSupport_finThree_rat`).

## Main declarations

* `TauCeti.polyReg_X₂_eq_max_of_ne`, `TauCeti.polyReg_X₁_eq_max_of_ne`,
  `TauCeti.polyReg_X₃_eq_max_of_ne`: Hoa–Tam regularity equalities along short exact sequences.
* `TauCeti.tensorOfIdealIso`, `TauCeti.polyReg_ofIdealObj_disjointMul`,
  `TauCeti.polyReg_quotientIdealObj_disjointMul`: ideal-product regularity laws in disjoint
  variable sets.
* `TauCeti.polyReg_quotientIdealObj_rename_subtype`,
  `TauCeti.polyReg_quotientIdealObj_disjointSubtypeSum`,
  `TauCeti.polyReg_quotientIdealObj_sup_of_disjoint_vars`: same-ring disjoint-support quotient
  regularity additivity.
* `TauCeti.witness_hoaTam_disjointMul_bot_sharp_rat`,
  `TauCeti.witness_disjointSupport_finThree_rat`: concrete witnesses over `ℚ`.

## References

* Jiawen Shan, Dancheng Lu, *Regularity of powers of path ideals of line graphs*,
  arXiv:2305.00670 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

section HoaTam

open CategoryTheory CategoryTheory.Abelian

universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

/-! ### 1. Hoa–Tam short-exact-sequence regularity equalities -/

section ShortExactEquality

variable [Finite V] {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))}
  [Module.Finite (MvPolynomial V k) S.X₁] [Module.Finite (MvPolynomial V k) S.X₂]
  [Module.Finite (MvPolynomial V k) S.X₃]

/-- **Hoa–Tam SES regularity equality (middle)**: along `0 → X₁ → X₂ → X₃ → 0`,
`polyReg X₂ = max (polyReg X₁) (polyReg X₃)` whenever `polyReg X₃ ≠ polyReg X₁ + (-1 : ℤ)`. -/
theorem polyReg_X₂_eq_max_of_ne (hS : S.ShortExact)
    (hne : polyReg S.X₃ ≠ polyReg S.X₁ + (-1 : ℤ)) :
    polyReg S.X₂ = max (polyReg S.X₁) (polyReg S.X₃) := by
  cases h₃ : polyReg S.X₃ with
  | bot =>
      cases h₁ : polyReg S.X₁ with
      | bot =>
          rw [h₃, h₁, WithBot.bot_add] at hne
          exact absurd rfl hne
      | coe a =>
          have hlt : polyReg S.X₃ + 1 < polyReg S.X₁ := by
            rw [h₃, WithBot.bot_add, h₁]
            exact WithBot.bot_lt_coe a
          rw [polyReg_X₂_eq_X₁_of_X₃_add_one_lt hS hlt, max_bot_right, h₁]
  | coe c =>
      rcases le_or_gt (polyReg S.X₁) (c : WithBot ℤ) with hle | hlt
      · have hle' : polyReg S.X₁ ≤ polyReg S.X₃ := h₃ ▸ hle
        rw [polyReg_X₂_eq_X₃_of_X₁_le hS hle', h₃, max_eq_right hle]
      · have hlt1 : polyReg S.X₃ + 1 < polyReg S.X₁ := by
          cases h₁ : polyReg S.X₁ with
          | bot => rw [h₁] at hlt; exact (not_lt_bot hlt).elim
          | coe a =>
              rw [h₁, WithBot.coe_lt_coe] at hlt
              rw [h₃, h₁, ← WithBot.coe_add, ne_eq, WithBot.coe_eq_coe] at hne
              rw [h₃, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe]
              omega
        rw [polyReg_X₂_eq_X₁_of_X₃_add_one_lt hS hlt1, max_eq_left hlt.le]

/-- **Hoa–Tam SES regularity equality (left)**: along `0 → X₁ → X₂ → X₃ → 0`,
`polyReg X₁ = max (polyReg X₂) (polyReg X₃ + 1)` whenever `polyReg X₂ ≠ polyReg X₃`. -/
theorem polyReg_X₁_eq_max_of_ne (hS : S.ShortExact)
    (hne : polyReg S.X₂ ≠ polyReg S.X₃) :
    polyReg S.X₁ = max (polyReg S.X₂) (polyReg S.X₃ + 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h3le : polyReg S.X₃ ≤ polyReg S.X₃ + 1 := by
      cases polyReg S.X₃ with
      | bot => exact bot_le
      | coe c => rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]; omega
    rw [polyReg_X₁_eq_X₃_add_one_of_X₂_lt hS hlt, max_eq_right (hlt.le.trans h3le)]
  · have h31 : polyReg S.X₃ + 1 ≤ polyReg S.X₂ := by
      cases h₃ : polyReg S.X₃ with
      | bot => exact bot_le
      | coe c => cases h₂ : polyReg S.X₂ with
          | bot => rw [h₂] at hgt; exact (not_lt_bot hgt).elim
          | coe b =>
              rw [h₃, h₂, WithBot.coe_lt_coe] at hgt
              rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]; omega
    refine le_antisymm (polyReg_X₁_le hS) ?_
    rw [max_eq_left h31]
    exact (le_max_iff.mp (polyReg_X₂_le hS)).resolve_right (not_le.mpr hgt)

/-- **Hoa–Tam SES regularity equality (right)**: along `0 → X₁ → X₂ → X₃ → 0`,
`polyReg X₃ = max (polyReg X₁ + (-1 : ℤ)) (polyReg X₂)` whenever `polyReg X₁ ≠ polyReg X₂`. -/
theorem polyReg_X₃_eq_max_of_ne (hS : S.ShortExact)
    (hne : polyReg S.X₁ ≠ polyReg S.X₂) :
    polyReg S.X₃ = max (polyReg S.X₁ + (-1 : ℤ)) (polyReg S.X₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1le2 : polyReg S.X₁ + (-1 : ℤ) ≤ polyReg S.X₂ := by
      cases h₁ : polyReg S.X₁ with
      | bot => exact bot_le
      | coe a => cases h₂ : polyReg S.X₂ with
          | bot => rw [h₂] at hlt; exact (not_lt_bot hlt).elim
          | coe b =>
              rw [h₁, h₂, WithBot.coe_lt_coe] at hlt
              rw [← WithBot.coe_add, WithBot.coe_le_coe]; omega
    rw [← polyReg_X₂_eq_X₃_of_lt hS hlt, max_eq_right h1le2]
  · have h13 := polyReg_X₁_eq_X₃_add_one_of_lt hS hgt
    cases h₁ : polyReg S.X₁ with
    | bot => rw [h₁] at hgt; exact (not_lt_bot hgt).elim
    | coe a => cases h₂ : polyReg S.X₂ with
        | bot =>
            cases h₃ : polyReg S.X₃ with
            | bot => rw [h₁, h₃, WithBot.bot_add] at h13; exact absurd h13 WithBot.coe_ne_bot
            | coe c =>
                rw [h₁, h₃, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at h13
                rw [max_bot_right, ← WithBot.coe_add, WithBot.coe_eq_coe]; omega
        | coe b =>
            rw [h₁, h₂, WithBot.coe_lt_coe] at hgt
            cases h₃ : polyReg S.X₃ with
            | bot => rw [h₁, h₃, WithBot.bot_add] at h13; exact absurd h13 WithBot.coe_ne_bot
            | coe c =>
                rw [h₁, h₃, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at h13
                rw [← WithBot.coe_add, ← WithBot.coe_max, WithBot.coe_eq_coe]; omega

end ShortExactEquality

/-! ### 2. Disjoint-variable ideal products -/

section DisjointMul

variable {V₁ V₂ : Type u}
attribute [local instance] tensorModuleOfSum tensorModuleOfSum_isScalarTower

private theorem tensorEquivSum_tmul' (a : MvPolynomial V₁ k) (b : MvPolynomial V₂ k) :
    MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b) =
      MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b := by
  have h1 : (MvPolynomial.tensorEquivSum k V₁ V₂ k).toAlgHom.comp
      Algebra.TensorProduct.includeLeft = MvPolynomial.rename Sum.inl :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  have h2 : (MvPolynomial.tensorEquivSum k V₁ V₂ k).toAlgHom.comp
      Algebra.TensorProduct.includeRight = MvPolynomial.rename Sum.inr :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] b) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun h1 a) (AlgHom.congr_fun h2 b)

/-- Canonical graded isomorphism identifying the external tensor product
`tensorGradedObj (ofIdealObj V₁ k I₁ hI₁) (ofIdealObj V₂ k I₂ hI₂)` with
`ofIdealObj (V₁ ⊕ V₂) k (I₁_ext * I₂_ext) _` for homogeneous ideals in disjoint variable sets. -/
noncomputable def tensorOfIdealIso
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    tensorGradedObj (ofIdealObj V₁ k I₁ hI₁) (ofIdealObj V₂ k I₂ hI₂) ≅
      ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ *
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).mul (isHomogeneous_map_rename Sum.inr hI₂)) := by
  let J₁ : Ideal (MvPolynomial (V₁ ⊕ V₂) k) := Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁
  let J₂ : Ideal (MvPolynomial (V₁ ⊕ V₂) k) := Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
  let hJ := (isHomogeneous_map_rename Sum.inl hI₁).mul (isHomogeneous_map_rename Sum.inr hI₂)
  let M₁ := ofIdealObj V₁ k I₁ hI₁; let M₂ := ofIdealObj V₂ k I₂ hI₂
  let bil : M₁ →ₗ[k] M₂ →ₗ[k] ↥(J₁ * J₂) :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            ⟨MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr b.val,
              Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ a.property)
                  (Ideal.mem_map_of_mem _ b.property)⟩
          map_add' := fun b₁ b₂ ↦ Subtype.ext (by
            change MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr (b₁.val +
                b₂.val) = _
            rw [map_add, mul_add]; rfl)
          map_smul' := fun c b ↦ Subtype.ext (by
            simp only [RingHom.id_apply]
            change MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr (c • b.val) =
              c • (MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr b.val)
            rw [map_smul, mul_smul_comm]) }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ Subtype.ext (by
        change MvPolynomial.rename Sum.inl (a₁.val + a₂.val) * _ = _
        rw [map_add, add_mul]; rfl)
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ Subtype.ext (by
        simp only [RingHom.id_apply]
        change MvPolynomial.rename Sum.inl (c • a.val) * MvPolynomial.rename Sum.inr b.val =
          c • (MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr b.val)
        rw [map_smul, smul_mul_assoc]) }
  let φk : M₁ ⊗[k] M₂ →ₗ[k] ↥(J₁ * J₂) := TensorProduct.lift bil
  have hφ_smul : ∀ (s : MvPolynomial (V₁ ⊕ V₂) k) (z : tensorGradedObj M₁ M₂),
      φk (s • z) = s • φk z := by
    intro s z
    obtain ⟨w, rfl⟩ := (MvPolynomial.tensorEquivSum k V₁ V₂ k).surjective s
    induction w using TensorProduct.inductionOn with
    | add _ _ hu hv => rw [map_add, add_smul, add_smul, map_add, hu, hv]
    | tmul c d => induction z using TensorProduct.inductionOn with
      | add _ _ hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
      | tmul a b =>
          change φk ((MvPolynomial.tensorEquivSum k V₁ V₂ k (c ⊗ₜ[k] d)) •
            ((a ⊗ₜ[k] b : M₁ ⊗[k] M₂) : tensorGradedObj M₁ M₂)) = _
          rw [tensorModuleOfSum_smul_tmul (V₁ := V₁) (V₂ := V₂) c d a b]
          apply Subtype.ext
          change MvPolynomial.rename Sum.inl (c * a.val) * MvPolynomial.rename Sum.inr (d * b.val) =
            MvPolynomial.tensorEquivSum k V₁ V₂ k (c ⊗ₜ[k] d) *
              (MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr b.val)
          rw [tensorEquivSum_tmul', map_mul, map_mul]; ring
  let φ : tensorGradedObj M₁ M₂ ⟶ ofIdealObj (V₁ ⊕ V₂) k (J₁ * J₂) hJ := GradedModuleCat.ofHom
    { toFun := φk, map_add' := map_add φk,
      map_smul' := fun s z ↦ by dsimp only [RingHom.id_apply]; exact hφ_smul s z }
    (LinearMap.isHomogeneous_def.mpr fun p z hz ↦ by
      rw [add_zero]
      exact (InternalGrading.tensorProduct_piece_le M₁.grading M₂.grading
        (C := ((ofIdealObj (V₁ ⊕ V₂) k (J₁ * J₂) hJ).grading.piece p).comap φk)
        fun r a ha b hb ↦ by
          change φk (a ⊗ₜ[k] b) ∈ (ofIdealObj (V₁ ⊕ V₂) k (J₁ * J₂) hJ).grading.piece p
          rw [GradedModuleCat.mem_ofIdeal_piece_iff]
          rw [GradedModuleCat.mem_ofIdeal_piece_iff] at ha hb
          exact (show r + (p - r) = p by omega) ▸
            SetLike.mul_mem_graded (rename_mem_mvPolynomialGrade Sum.inl ha)
              (rename_mem_mvPolynomialGrade Sum.inr hb)) hz)
  have hinj : Function.Injective φ.hom := by
    let ι₁ : M₁ →ₗ[k] MvPolynomial V₁ k := I₁.subtype.restrictScalars k
    let ι₂ : M₂ →ₗ[k] MvPolynomial V₂ k := I₂.subtype.restrictScalars k
    have hcomp_inj : Function.Injective ((MvPolynomial.tensorEquivSum k V₁ V₂ k).toLinearMap.comp
        ((ι₂.lTensor (MvPolynomial V₁ k)).comp (ι₁.rTensor M₂))) :=
      (MvPolynomial.tensorEquivSum k V₁ V₂ k).injective.comp
        ((Module.Flat.lTensor_preserves_injective_linearMap ι₂ Subtype.val_injective).comp
          (Module.Flat.rTensor_preserves_injective_linearMap ι₁ Subtype.val_injective))
    have hfac : ∀ z : M₁ ⊗[k] M₂, (φ.hom z).val =
        (MvPolynomial.tensorEquivSum k V₁ V₂ k).toLinearMap.comp
          ((ι₂.lTensor (MvPolynomial V₁ k)).comp (ι₁.rTensor M₂)) z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ hu hv => simp [map_add, hu, hv]
      | tmul a b =>
          simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
          change MvPolynomial.rename Sum.inl a.val * MvPolynomial.rename Sum.inr b.val =
            MvPolynomial.tensorEquivSum k V₁ V₂ k (a.val ⊗ₜ[k] b.val)
          exact (tensorEquivSum_tmul' a.val b.val).symm
    exact fun z₁ z₂ hz ↦
      hcomp_inj ((hfac z₁).symm.trans ((congrArg Subtype.val hz).trans (hfac z₂)))
  have hsurj : Function.Surjective φ.hom := by
    let K : Ideal (MvPolynomial (V₁ ⊕ V₂) k) :=
      Submodule.map (J₁ * J₂).subtype (LinearMap.range φ.hom)
    have hJK : J₁ * J₂ ≤ K := Ideal.mul_le.mpr fun x hx y hy ↦ by
      have hcol : x ∈ K.colon (J₂ : Set (MvPolynomial (V₁ ⊕ V₂) k)) :=
        (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
          rw [Ideal.mem_comap, Submodule.mem_colon]
          intro y' hy'
          rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← Submodule.mem_colon_singleton]
          exact (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ by
            rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
            exact ⟨⟨MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b,
              Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb)⟩,
              ⟨(⟨a, ha⟩ : M₁) ⊗ₜ[k] (⟨b, hb⟩ : M₂), rfl⟩, rfl⟩) hy') hx
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp hcol y hy
    intro ⟨y, hy⟩
    obtain ⟨_, ⟨w, hw⟩, hwy⟩ := hJK hy
    exact ⟨w, Subtype.ext (hw.symm ▸ hwy)⟩
  have : IsIso φ := (GradedModuleCat.isIso_iff_bijective φ).mpr ⟨hinj, hsurj⟩
  exact asIso φ

/-- **Disjoint-variable ideal-product regularity (ideal form)**: for homogeneous ideals `I₁`, `I₂`
in disjoint variable sets, `polyReg (I₁_ext * I₂_ext) = polyReg I₁ + polyReg I₂`. -/
theorem polyReg_ofIdealObj_disjointMul [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    polyReg (ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ *
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).mul (isHomogeneous_map_rename Sum.inr hI₂))) =
      polyReg (ofIdealObj V₁ k I₁ hI₁) + polyReg (ofIdealObj V₂ k I₂ hI₂) := by
  let e := tensorOfIdealIso I₁ hI₁ I₂ hI₂
  have : Module.Finite (MvPolynomial (V₁ ⊕ V₂) k)
      (tensorGradedObj (ofIdealObj V₁ k I₁ hI₁) (ofIdealObj V₂ k I₂ hI₂)) :=
    Module.Finite.equiv (LinearEquiv.ofLinearMap e.inv.hom e.hom.hom
      (congrArg GradedModuleCat.Hom.hom e.hom_inv_id)
      (congrArg GradedModuleCat.Hom.hom e.inv_hom_id))
  rw [polyReg_def, polyReg_def, polyReg_def, ← polyBettiSeries_of_iso e,
    polyBettiSeries_tensorGradedObj, Bigraded.regularity_mul]

private lemma le_idealOfVars_of_ne_top {W : Type u} {I : Ideal (MvPolynomial W k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade W k)) (hItop : I ≠ ⊤) : I ≤ idealOfVars W k := by
  classical
  rw [show idealOfVars W k = MvPolynomial.idealOfVars W k from rfl,
    ← MvPolynomial.ker_constantCoeff]
  intro f hf; rw [RingHom.mem_ker]; by_contra hcc
  have hsum := DirectSum.sum_support_decompose (mvPolynomialGrade W k) f
  have hcc0 : MvPolynomial.constantCoeff
      (DirectSum.decompose (mvPolynomialGrade W k) f 0 : MvPolynomial W k) =
      MvPolynomial.constantCoeff f := by
    conv_rhs => rw [← hsum, map_sum]
    rw [Finset.sum_eq_single 0]
    · intro p _ hp0
      have hq0 : Ideal.Quotient.mk (idealOfVars W k)
          (DirectSum.decompose (mvPolynomialGrade W k) f p : MvPolynomial W k) = 0 :=
        (Submodule.eq_bot_iff _).mp (mvPolynomialResidueObj_piece_eq_bot W k hp0) _
          ((mem_quotientIdealGrading_piece_iff W k (isHomogeneous_idealOfVars W k)).mpr
            ⟨_, (DirectSum.decompose (mvPolynomialGrade W k) f p).property, rfl⟩)
      exact RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := W) (R := k)).symm ▸
        Ideal.Quotient.eq_zero_iff_mem.mp hq0)
    · intro hnot; simp [DFinsupp.notMem_support_iff.mp hnot]
  have h0' : (DirectSum.decompose (mvPolynomialGrade W k) f 0 : MvPolynomial W k) ∈
      MvPolynomial.homogeneousSubmodule W k 0 := by
    rw [← mvPolynomialGrade_natCast W k 0]
    exact (DirectSum.decompose (mvPolynomialGrade W k) f 0).property
  have hdeg0 :
      (DirectSum.decompose (mvPolynomialGrade W k) f 0 : MvPolynomial W k).IsHomogeneous 0 :=
    (MvPolynomial.mem_homogeneousSubmodule 0 _).mp h0'
  have heq0 : (DirectSum.decompose (mvPolynomialGrade W k) f 0 : MvPolynomial W k) =
      MvPolynomial.C (MvPolynomial.constantCoeff f) := by
    rw [← hcc0]
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hdeg0)
  exact hItop (Ideal.eq_top_of_isUnit_mem I (heq0 ▸ hI 0 hf)
    (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hcc)))

/-- **Disjoint-variable ideal-product regularity (quotient form)**: for nonzero proper homogeneous
ideals `I₁`, `I₂` in disjoint variable sets,
`polyReg (S / (I₁_ext * I₂_ext)) = polyReg (S₁ / I₁) + polyReg (S₂ / I₂) + 1`. -/
theorem polyReg_quotientIdealObj_disjointMul [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (hI₁bot : I₁ ≠ ⊥) (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k))
    (hI₂bot : I₂ ≠ ⊥) (hI₂top : I₂ ≠ ⊤) :
    polyReg (quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ *
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).mul (isHomogeneous_map_rename Sum.inr hI₂))) =
      polyReg (quotientIdealObj V₁ k I₁ hI₁) + polyReg (quotientIdealObj V₂ k I₂ hI₂) + 1 := by
  let J₁ : Ideal (MvPolynomial (V₁ ⊕ V₂) k) := Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁
  let J₂ : Ideal (MvPolynomial (V₁ ⊕ V₂) k) := Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
  let hJ := (isHomogeneous_map_rename Sum.inl hI₁).mul (isHomogeneous_map_rename Sum.inr hI₂)
  have hJbot : J₁ * J₂ ≠ ⊥ := by
    obtain ⟨f₁, hf₁I, hf₁0⟩ : ∃ f ∈ I₁, f ≠ 0 := by_contra fun h ↦ by
      push Not at h; exact hI₁bot ((Submodule.eq_bot_iff _).mpr h)
    obtain ⟨f₂, hf₂I, hf₂0⟩ : ∃ f ∈ I₂, f ≠ 0 := by_contra fun h ↦ by
      push Not at h; exact hI₂bot ((Submodule.eq_bot_iff _).mpr h)
    have hne : MvPolynomial.rename Sum.inl f₁ * MvPolynomial.rename Sum.inr f₂ ≠ 0 :=
      mul_ne_zero (fun h ↦ hf₁0 (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
        (by simpa using h))) (fun h ↦ hf₂0 (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
        (by simpa using h)))
    exact fun hbot ↦ hne ((Submodule.eq_bot_iff _).mp hbot _
      (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hf₁I) (Ideal.mem_map_of_mem _ hf₂I)))
  have hJtop : J₁ * J₂ ≠ ⊤ := fun htop ↦ by
    have hleJ : J₁ * J₂ ≤ idealOfVars (V₁ ⊕ V₂) k :=
      Ideal.mul_le_right.trans (Ideal.map_le_iff_le_comap.mpr
        ((le_idealOfVars_of_ne_top hI₂ hI₂top).trans fun f hf ↦ by
          change MvPolynomial.rename Sum.inr f ∈ MvPolynomial.idealOfVars (V₁ ⊕ V₂) k
          rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_rename]
          exact RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := V₂) (R := k)).symm ▸ hf)))
    exact (idealOfVars_isMaximal (V₁ ⊕ V₂) k).ne_top (top_unique (htop ▸ hleJ))
  have h1 := polyReg_quotientIdealObj_add_one hI₁ hI₁bot hI₁top
  have h2 := polyReg_quotientIdealObj_add_one hI₂ hI₂bot hI₂top
  have h3 := polyReg_quotientIdealObj_add_one hJ hJbot hJtop
  have hmul := polyReg_ofIdealObj_disjointMul I₁ hI₁ I₂ hI₂
  have hnt1 : Nontrivial (quotientIdealObj V₁ k I₁ hI₁) := Ideal.Quotient.nontrivial_iff.mpr hI₁top
  have hnt2 : Nontrivial (quotientIdealObj V₂ k I₂ hI₂) := Ideal.Quotient.nontrivial_iff.mpr hI₂top
  have hnt3 : Nontrivial (quotientIdealObj (V₁ ⊕ V₂) k (J₁ * J₂) hJ) :=
    Ideal.Quotient.nontrivial_iff.mpr hJtop
  cases hq1 : polyReg (quotientIdealObj V₁ k I₁ hI₁) with
  | bot => exact absurd ((polyReg_eq_bot_iff _).mp hq1) (not_subsingleton _)
  | coe a => cases hq2 : polyReg (quotientIdealObj V₂ k I₂ hI₂) with
    | bot => exact absurd ((polyReg_eq_bot_iff _).mp hq2) (not_subsingleton _)
    | coe b => cases hq3 : polyReg (quotientIdealObj (V₁ ⊕ V₂) k (J₁ * J₂) hJ) with
      | bot => exact absurd ((polyReg_eq_bot_iff _).mp hq3) (not_subsingleton _)
      | coe c =>
          rw [hq3] at h3; rw [hq1] at h1; rw [hq2] at h2; rw [← h3, ← h1, ← h2] at hmul
          simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hmul ⊢
          omega

end DisjointMul

/-! ### 3. Same-ring disjoint-support ideal sums -/

section SameRingDisjointSupport

variable [Finite V]

private theorem isHomogeneous_comap_rename {V₁ V₂ : Type u} (f : V₁ → V₂)
    {I : Ideal (MvPolynomial V₂ k)} (hI : I.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    (I.comap (MvPolynomial.rename f).toRingHom).IsHomogeneous (mvPolynomialGrade V₁ k) := by
  classical
  intro p x hx
  have hsum : MvPolynomial.rename f x =
      ∑ i ∈ (DirectSum.decompose (mvPolynomialGrade V₁ k) x).support,
        MvPolynomial.rename f
          (DirectSum.decompose (mvPolynomialGrade V₁ k) x i : MvPolynomial V₁ k) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (mvPolynomialGrade V₁ k) x, map_sum]
  have hmem : ∀ i ∈ (DirectSum.decompose (mvPolynomialGrade V₁ k) x).support,
      MvPolynomial.rename f
        (DirectSum.decompose (mvPolynomialGrade V₁ k) x i : MvPolynomial V₁ k) ∈
        mvPolynomialGrade V₂ k i := fun i _ ↦
    rename_mem_mvPolynomialGrade f (DirectSum.decompose (mvPolynomialGrade V₁ k) x i).property
  by_cases hp : p ∈ (DirectSum.decompose (mvPolynomialGrade V₁ k) x).support
  · have hdec_fin : ∀ t : Finset ℤ,
        (∀ i ∈ t, MvPolynomial.rename f
          (DirectSum.decompose (mvPolynomialGrade V₁ k) x i : MvPolynomial V₁ k) ∈
            mvPolynomialGrade V₂ k i) →
        (DirectSum.decompose (mvPolynomialGrade V₂ k)
          (∑ i ∈ t, MvPolynomial.rename f
            (DirectSum.decompose (mvPolynomialGrade V₁ k) x i : MvPolynomial V₁ k)) p :
            MvPolynomial V₂ k) =
          ∑ i ∈ t, if i = p then
            MvPolynomial.rename f
              (DirectSum.decompose (mvPolynomialGrade V₁ k) x i : MvPolynomial V₁ k)
            else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha, DirectSum.decompose_add, DirectSum.add_apply,
            AddSubmonoid.coe_add, Finset.sum_insert ha,
            ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)]
          have ha_mem := ht a (Finset.mem_insert_self a t)
          by_cases hap : a = p
          · subst hap
            rw [DirectSum.decompose_of_mem_same _ ha_mem]; simp
          · rw [DirectSum.decompose_of_mem_ne _ ha_mem hap,
              ite_eq_right_iff.mpr fun h ↦ absurd h hap, zero_add]
    have hdec : (DirectSum.decompose (mvPolynomialGrade V₂ k)
          (MvPolynomial.rename f x) p : MvPolynomial V₂ k) =
        MvPolynomial.rename f
          (DirectSum.decompose (mvPolynomialGrade V₁ k) x p : MvPolynomial V₁ k) := by
      rw [hsum, hdec_fin _ hmem, Finset.sum_eq_single p
        (fun _ _ hip ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hip) (fun hnot ↦ absurd hp hnot)]
      simp
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hdec]
    exact hI p hx
  · rw [DFinsupp.notMem_support_iff.mp hp, ZeroMemClass.coe_zero]
    exact Ideal.zero_mem _

private noncomputable def subtypeComplEquiv (s : Set V) : ↥s ⊕ ↥sᶜ ≃ V := by
  classical
  exact
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if hv : v ∈ s then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · have hnot : v ∉ s := hv; simp [hnot]
      right_inv := fun v ↦ by by_cases hv : v ∈ s <;> simp [hv] }

private noncomputable def disjointUnionComplEquiv {s₁ s₂ : Set V} (hdisj : Disjoint s₁ s₂) :
    (↥s₁ ⊕ ↥s₂) ⊕ ↥((s₁ ∪ s₂)ᶜ) ≃ V := by
  classical
  exact
    { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
      invFun := fun v ↦
        if hv1 : v ∈ s₁ then Sum.inl (Sum.inl ⟨v, hv1⟩)
        else if hv2 : v ∈ s₂ then Sum.inl (Sum.inr ⟨v, hv2⟩)
        else Sum.inr ⟨v, fun h ↦ h.elim hv1 hv2⟩
      left_inv := by
        rintro ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩)
        · simp [hv]
        · simp [hdisj.notMem_of_mem_right hv, hv]
        · have hv1 : v ∉ s₁ := fun h ↦ hv (Or.inl h)
          have hv2 : v ∉ s₂ := fun h ↦ hv (Or.inr h)
          simp [hv1, hv2]
      right_inv := fun v ↦ by
        by_cases hv1 : v ∈ s₁
        · simp [hv1]
        · by_cases hv2 : v ∈ s₂ <;> simp [hv1, hv2] }

/-- Extending a homogeneous ideal from a variable subset `s : Set V` to `V` via
`MvPolynomial.rename Subtype.val` preserves `polyReg` of the quotient. -/
theorem polyReg_quotientIdealObj_rename_subtype (s : Set V) (I : Ideal (MvPolynomial s k))
    (hI : I.IsHomogeneous (mvPolynomialGrade s k)) :
    polyReg (quotientIdealObj V k (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I)
        (isHomogeneous_map_rename Subtype.val hI)) =
      polyReg (quotientIdealObj s k I hI) := by
  let e := subtypeComplEquiv s
  have hcomp : (MvPolynomial.rename (R := k) e).toRingHom.comp
      (MvPolynomial.rename (R := k) (Sum.inl : ↥s → ↥s ⊕ ↥sᶜ)).toRingHom =
      (MvPolynomial.rename (R := k) (Subtype.val : s → V)).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [e, subtypeComplEquiv])
  have hmap : Ideal.map (MvPolynomial.rename e).toRingHom
      (Ideal.map (MvPolynomial.rename (Sum.inl : ↥s → ↥s ⊕ ↥sᶜ)).toRingHom I) =
      Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I := by
    rw [Ideal.map_map, hcomp]
  exact (polyReg_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    ((polyReg_quotientIdealObj_renameEquiv e _ _).trans (polyReg_quotientIdealObj_rename_inl I hI))

/-- Quotient regularity is additive for the sum of two homogeneous ideals supported on disjoint
variable subsets `s₁, s₂ : Set V`. -/
theorem polyReg_quotientIdealObj_disjointSubtypeSum {s₁ s₂ : Set V} (hdisj : Disjoint s₁ s₂)
    (I₁ : Ideal (MvPolynomial s₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade s₁ k))
    (I₂ : Ideal (MvPolynomial s₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade s₂ k)) :
    polyReg (quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₂)
        ((isHomogeneous_map_rename Subtype.val hI₁).sup
          (isHomogeneous_map_rename Subtype.val hI₂))) =
      polyReg (quotientIdealObj s₁ k I₁ hI₁) + polyReg (quotientIdealObj s₂ k I₂ hI₂) := by
  let e := disjointUnionComplEquiv hdisj
  let Jsum : Ideal (MvPolynomial (↥s₁ ⊕ ↥s₂) k) :=
    Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
  have hJsum := (isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂)
  let inlSum : ↥s₁ ⊕ ↥s₂ → (↥s₁ ⊕ ↥s₂) ⊕ ↥((s₁ ∪ s₂)ᶜ) := Sum.inl
  have h1 : (MvPolynomial.rename (R := k) e).toRingHom.comp
      ((MvPolynomial.rename (R := k) inlSum).toRingHom.comp
        (MvPolynomial.rename (R := k) (Sum.inl : ↥s₁ → ↥s₁ ⊕ ↥s₂)).toRingHom) =
      (MvPolynomial.rename (R := k) (Subtype.val : s₁ → V)).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp)
      (fun _ ↦ by simp [e, inlSum, disjointUnionComplEquiv])
  have h2 : (MvPolynomial.rename (R := k) e).toRingHom.comp
      ((MvPolynomial.rename (R := k) inlSum).toRingHom.comp
        (MvPolynomial.rename (R := k) (Sum.inr : ↥s₂ → ↥s₁ ⊕ ↥s₂)).toRingHom) =
      (MvPolynomial.rename (R := k) (Subtype.val : s₂ → V)).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp)
      (fun _ ↦ by simp [e, inlSum, disjointUnionComplEquiv])
  have hmap : Ideal.map (MvPolynomial.rename e).toRingHom
      (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom Jsum) =
      Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₁ ⊔
        Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₂ := by
    simp only [Jsum, Ideal.map_sup, Ideal.map_map]
    exact congrArg₂ (· ⊔ ·) (congrArg (fun φ ↦ Ideal.map φ I₁) h1)
      (congrArg (fun φ ↦ Ideal.map φ I₂) h2)
  exact (polyReg_of_iso (eqToIso (by congr 1; exact hmap.symm))).trans
    ((polyReg_quotientIdealObj_renameEquiv e _ _).trans
      ((polyReg_quotientIdealObj_rename_inl Jsum hJsum).trans
        (polyReg_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂)))

/-- Same-ring disjoint-support regularity splitting: if `G₁, G₂ : Set (MvPolynomial V k)` have
variables supported in disjoint sets `s₁, s₂ : Set V` and generate homogeneous ideals, then
`polyReg (R / (I₁ ⊔ I₂)) = polyReg (R / I₁) + polyReg (R / I₂)`. -/
theorem polyReg_quotientIdealObj_sup_of_disjoint_vars {s₁ s₂ : Set V} (hdisj : Disjoint s₁ s₂)
    {G₁ G₂ : Set (MvPolynomial V k)}
    (hG₁ : ∀ p ∈ G₁, (p.vars : Set V) ⊆ s₁) (hG₂ : ∀ p ∈ G₂, (p.vars : Set V) ⊆ s₂)
    (hI₁ : (Ideal.span G₁).IsHomogeneous (mvPolynomialGrade V k))
    (hI₂ : (Ideal.span G₂).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj V k (Ideal.span G₁ ⊔ Ideal.span G₂) (hI₁.sup hI₂)) =
      polyReg (quotientIdealObj V k (Ideal.span G₁) hI₁) +
        polyReg (quotientIdealObj V k (Ideal.span G₂) hI₂) := by
  let I₁ := (Ideal.span G₁).comap (MvPolynomial.rename (Subtype.val : s₁ → V)).toRingHom
  let I₂ := (Ideal.span G₂).comap (MvPolynomial.rename (Subtype.val : s₂ → V)).toRingHom
  have hI₁' : I₁.IsHomogeneous (mvPolynomialGrade s₁ k) :=
    isHomogeneous_comap_rename Subtype.val hI₁
  have hI₂' : I₂.IsHomogeneous (mvPolynomialGrade s₂ k) :=
    isHomogeneous_comap_rename Subtype.val hI₂
  have hmap_eq : ∀ {s : Set V} {G : Set (MvPolynomial V k)},
      (∀ p ∈ G, (p.vars : Set V) ⊆ s) →
      Ideal.map (MvPolynomial.rename (Subtype.val : s → V)).toRingHom
        ((Ideal.span G).comap (MvPolynomial.rename (Subtype.val : s → V)).toRingHom) =
        Ideal.span G := fun {s G} hG ↦ by
    refine le_antisymm Ideal.map_comap_le (Ideal.span_le.mpr fun p hp ↦ ?_)
    obtain ⟨q, hq⟩ := MvPolynomial.coe_vars_subset_iff.mp (hG p hp)
    have hq_mem :
        q ∈ (Ideal.span G).comap (MvPolynomial.rename (Subtype.val : s → V)).toRingHom :=
      Ideal.mem_comap.mpr (hq ▸ Ideal.subset_span hp)
    exact hq ▸ Ideal.mem_map_of_mem (MvPolynomial.rename (Subtype.val : s → V)).toRingHom hq_mem
  have hm₁ := hmap_eq hG₁
  have hm₂ := hmap_eq hG₂
  have hsup := polyReg_quotientIdealObj_disjointSubtypeSum hdisj I₁ hI₁' I₂ hI₂'
  rw [← polyReg_quotientIdealObj_rename_subtype s₁ I₁ hI₁',
    ← polyReg_quotientIdealObj_rename_subtype s₂ I₂ hI₂'] at hsup
  have hL : polyReg (quotientIdealObj V k (Ideal.span G₁ ⊔ Ideal.span G₂) (hI₁.sup hI₂)) =
      polyReg (quotientIdealObj V k
        (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₂)
        ((isHomogeneous_map_rename Subtype.val hI₁').sup
          (isHomogeneous_map_rename Subtype.val hI₂'))) :=
    polyReg_of_iso (eqToIso (by congr 1; exact (congrArg₂ (· ⊔ ·) hm₁ hm₂).symm))
  have hR₁ : polyReg (quotientIdealObj V k (Ideal.span G₁) hI₁) =
      polyReg (quotientIdealObj V k (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₁)
        (isHomogeneous_map_rename Subtype.val hI₁')) :=
    polyReg_of_iso (eqToIso (by congr 1; exact hm₁.symm))
  have hR₂ : polyReg (quotientIdealObj V k (Ideal.span G₂) hI₂) =
      polyReg (quotientIdealObj V k (Ideal.map (MvPolynomial.rename Subtype.val).toRingHom I₂)
        (isHomogeneous_map_rename Subtype.val hI₂')) :=
    polyReg_of_iso (eqToIso (by congr 1; exact hm₂.symm))
  rw [hL, hR₁, hR₂]; exact hsup

end SameRingDisjointSupport

end HoaTam

/-! ### 4. Domain-authentic witnesses over `ℚ` -/

section Witnesses

attribute [local instance] mvPolynomialGradedAlgebra

private noncomputable def quotientBotIsoRegular' {W : Type}
    {K : Ideal (MvPolynomial W ℚ)} (hK : K.IsHomogeneous (mvPolynomialGrade W ℚ))
    (hKbot : K = ⊥) :
    quotientIdealObj W ℚ K hK ≅ GradedModuleCat.regular (𝒜 := mvPolynomialGrade W ℚ) :=
  let e := RingEquiv.quotientBot (MvPolynomial W ℚ)
  let eqv := Ideal.quotientEquivAlgOfEq ℚ hKbot
  GradedModuleCat.isoMk
    { toFun := fun x ↦ e (eqv x)
      invFun := fun a ↦ eqv.symm (e.symm a)
      left_inv := fun x ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
        change e (eqv (Ideal.Quotient.mk K (r * a))) = r * e (eqv (Ideal.Quotient.mk K a))
        rw [map_mul, map_mul]; rfl } fun _ x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
    change Ideal.Quotient.mk K a ∈ (quotientIdealObj W ℚ K hK).grading.piece _ ↔
      e (eqv (Ideal.Quotient.mk K a)) ∈ _
    have hev : e (eqv (Ideal.Quotient.mk K a)) = a := by
      change e (Ideal.Quotient.mk ⊥ a) = a; rfl
    rw [hev, mem_quotientIdealGrading_piece_iff, InternalGrading.ofDecomposition_piece]
    refine ⟨fun ⟨b, hb, hmk⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hsub : b - a = 0 := (Submodule.mem_bot (R := MvPolynomial W ℚ)).mp
      (hKbot ▸ Ideal.Quotient.eq.mp hmk)
    simpa [← sub_eq_zero.mp hsub] using hb

/-- Sharpness witness for disjoint-variable ideal-product regularity: when `I₁ = ⊥` and
`I₂ = (X 0)` in `Fin 1`, `polyReg (S / (I₁_ext * I₂_ext)) = 0 ≠ 0 + polyReg (S₂ / I₂) + 1`. -/
theorem witness_hoaTam_disjointMul_bot_sharp_rat :
    let I₁ : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    let I₂ : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {MvPolynomial.X (0 : Fin 1)}
    let hI₁ : I₁.IsHomogeneous (mvPolynomialGrade (Fin 1) ℚ) := fun _ _ hx ↦ by
      rw [Submodule.mem_bot] at hx; subst hx; simp
    let hI₂ : I₂.IsHomogeneous (mvPolynomialGrade (Fin 1) ℚ) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one _ _ 0⟩)
    let J : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) :=
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ *
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
    let hJ : J.IsHomogeneous (mvPolynomialGrade (Fin 1 ⊕ Fin 1) ℚ) :=
      Ideal.IsHomogeneous.mul (isHomogeneous_map_rename Sum.inl hI₁)
        (isHomogeneous_map_rename Sum.inr hI₂)
    polyReg (quotientIdealObj (Fin 1) ℚ I₁ hI₁) = 0 ∧
      polyReg (quotientIdealObj (Fin 1) ℚ I₂ hI₂) = 0 ∧
      polyReg (quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) = 0 ∧
      polyReg (quotientIdealObj (Fin 1 ⊕ Fin 1) ℚ J hJ) ≠
        polyReg (quotientIdealObj (Fin 1) ℚ I₁ hI₁) +
          polyReg (quotientIdealObj (Fin 1) ℚ I₂ hI₂) + 1 := by
  intro I₁ I₂ hI₁ hI₂ J hJ
  have hqBot : ∀ {W : Type} [Finite W] {K : Ideal (MvPolynomial W ℚ)}
      (hK : K.IsHomogeneous (mvPolynomialGrade W ℚ)), K = ⊥ →
      polyReg (quotientIdealObj W ℚ K hK) = 0 := fun hK hKbot ↦ by
    rw [polyReg_of_iso (quotientBotIsoRegular' hK hKbot), polyReg_regular]
  have hreg1 := hqBot hI₁ rfl
  have hreg2 : polyReg (quotientIdealObj (Fin 1) ℚ I₂ hI₂) = 0 :=
    witness_finOne_rat_span_X0.2.2.2.1
  have hregJ := hqBot hJ (by dsimp only [J, I₁]; simp)
  refine ⟨hreg1, hreg2, hregJ, ?_⟩; rw [hregJ, hreg1, hreg2]; decide

/-- Positive same-ring disjoint-support witness over `ℚ`: for `(X 0 * X 1) ⊔ (X 2)` in
`MvPolynomial (Fin 3) ℚ`, `polyReg (R / ((X 0 * X 1) ⊔ (X 2))) = polyReg (R / (X 0 * X 1)) +
polyReg (R / (X 2)) = 1`. -/
theorem witness_disjointSupport_finThree_rat :
    let G₁ : Set (MvPolynomial (Fin 3) ℚ) := {MvPolynomial.X 0 * MvPolynomial.X 1}
    let G₂ : Set (MvPolynomial (Fin 3) ℚ) := {MvPolynomial.X 2}
    have hI₁ : (Ideal.span G₁).IsHomogeneous (mvPolynomialGrade (Fin 3) ℚ) :=
      Ideal.homogeneous_span _ _ (by
        rintro _ rfl
        refine ⟨2, ?_⟩
        simpa using SetLike.mul_mem_graded
          (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 0)
          (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1))
    have hI₂ : (Ideal.span G₂).IsHomogeneous (mvPolynomialGrade (Fin 3) ℚ) :=
      Ideal.homogeneous_span _ _ (by
        rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one (Fin 3) ℚ 2⟩)
    polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₁) hI₁) = 1 ∧
      polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₂) hI₂) = 0 ∧
      polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₁ ⊔ Ideal.span G₂) (hI₁.sup hI₂)) = 1 := by
  intro G₁ G₂ hI₁ hI₂
  have hf₁ : MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 ∈ mvPolynomialGrade (Fin 3) ℚ 2 := by
    simpa using SetLike.mul_mem_graded
      (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 0) (X_mem_mvPolynomialGrade_one (Fin 3) ℚ 1)
  have hf₁0 : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have h1bot : Ideal.span G₁ ≠ ⊥ := fun hbot ↦ hf₁0 ((Submodule.eq_bot_iff _).mp hbot _
    (Ideal.mem_span_singleton_self _))
  have h1top : Ideal.span G₁ ≠ ⊤ := fun htop ↦ by
    have h1 := Ideal.mem_span_singleton'.mp
      (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span G₁)
    obtain ⟨g, hg⟩ := h1
    have hc := congrArg MvPolynomial.constantCoeff hg
    simp at hc
  have hadd1 := polyReg_quotientIdealObj_add_one hI₁ h1bot h1top
  rw [polyReg_ofIdealObj_span_singleton hf₁ hf₁0 hI₁] at hadd1
  have hreg1 : polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₁) hI₁) = 1 := by
    cases hq : polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₁) hI₁) with
    | bot => rw [hq, WithBot.bot_add] at hadd1; exact absurd hadd1 WithBot.bot_ne_coe
    | coe c =>
        rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd1
        exact WithBot.coe_eq_coe.mpr (by omega)
  have hf₂ : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ) ∈
      mvPolynomialGrade (Fin 3) ℚ 1 := X_mem_mvPolynomialGrade_one (Fin 3) ℚ 2
  have hf₂0 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 2
  have h2bot : Ideal.span G₂ ≠ ⊥ := fun hbot ↦ hf₂0 ((Submodule.eq_bot_iff _).mp hbot _
    (Ideal.mem_span_singleton_self _))
  have h2top : Ideal.span G₂ ≠ ⊤ := fun htop ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp
      (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span G₂)
    have hc := congrArg MvPolynomial.constantCoeff hg
    simp at hc
  have hadd2 := polyReg_quotientIdealObj_add_one hI₂ h2bot h2top
  rw [polyReg_ofIdealObj_span_singleton hf₂ hf₂0 hI₂] at hadd2
  have hreg2 : polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₂) hI₂) = 0 := by
    cases hq : polyReg (quotientIdealObj (Fin 3) ℚ (Ideal.span G₂) hI₂) with
    | bot => rw [hq, WithBot.bot_add] at hadd2; exact absurd hadd2 WithBot.bot_ne_coe
    | coe c =>
        rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd2
        exact WithBot.coe_eq_coe.mpr (by omega)
  have hdisj : Disjoint ({(0 : Fin 3), 1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
    rw [Set.disjoint_left]; rintro x (rfl | rfl) hx <;> simp at hx
  have hG₁ : ∀ p ∈ G₁, (p.vars : Set (Fin 3)) ⊆ {(0 : Fin 3), 1} := by
    rintro _ rfl
    intro v hv
    have hsub := MvPolynomial.vars_mul (MvPolynomial.X (0 : Fin 3)) (MvPolynomial.X (1 : Fin 3))
      (Finset.mem_coe.mp hv)
    simp only [MvPolynomial.vars_X, Finset.mem_union, Finset.mem_singleton] at hsub
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hsub
  have hG₂ : ∀ p ∈ G₂, (p.vars : Set (Fin 3)) ⊆ {(2 : Fin 3)} := by
    rintro _ rfl; intro v hv; simpa using hv
  have hsup := polyReg_quotientIdealObj_sup_of_disjoint_vars hdisj hG₁ hG₂ hI₁ hI₂
  rw [hreg1, hreg2] at hsup
  exact ⟨hreg1, hreg2, hsup⟩

end Witnesses

end TauCeti
