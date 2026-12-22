module

public import PaperLib.Algebra.Bialgebra.Quotient
public import PaperLib.Algebra.Coalgebra.LeftComodule
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite

import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Intersection

/-!
# One-Sided Coideals, Annihilator Duality, and Convolution Endomorphisms

Left and right coideals of an `R`-coalgebra `C` and their annihilator duality in
`TauCeti.ConvolutionDual R C`, the algebra isomorphism `C* ≃ₐ[R] LeftComodEnd R C C`, closure of
principal one-sided ideals, comodule extension for disjoint left coideals, and subcoalgebra dual
restriction `(C* ⧸ D^⊥) ≃ₐ[K] D*`. The foundational definitions of `Coalgebra.LeftComodule`,
`Coalgebra.LeftComodHom`, and `Coalgebra.LeftComodEnd` live in
`PaperLib.Algebra.Coalgebra.LeftComodule`.

## Main declarations

- `Coalgebra.IsLeftCoideal`, `Coalgebra.IsRightCoideal`,
  `Coalgebra.isLeftCoideal_iff_forall_mul_mem_convAnnihilator`,
  `Coalgebra.isRightCoideal_iff_forall_mul_mem_convAnnihilator`,
  `Coalgebra.isLeftCoideal_convCoannihilator_of_ideal`,
  `Coalgebra.isRightCoideal_convCoannihilator_of_rightMul`,
  `Coalgebra.isLeftCoideal_of_subcoalgebra`,
  `Coalgebra.IsLeftCoideal.subtypeLeftComodHom`, `Coalgebra.IsLeftCoideal.mkQLeftComodHom`,
  `Coalgebra.IsLeftCoideal.convAnnihilatorLeftIdeal`,
  `Coalgebra.IsLeftCoideal.quotientConvAnnihilatorLinearEquivDual`,
  `Coalgebra.IsLeftCoideal.dualQuotientLinearEquivConvAnnihilator`,
  `Coalgebra.IsLeftCoideal.exists_gt_finiteDimensional_quotient`: one-sided coideals and their
  annihilator duality.
- `Coalgebra.leftComodEndOfDual`, `Coalgebra.dualAlgEquivLeftComodEnd`,
  `Coalgebra.rightComodEndOfDual`, `Coalgebra.convAnnihilator_convCoannihilator_span_singleton`,
  `Coalgebra.convAnnihilator_convCoannihilator_rightPrincipal`,
  `Coalgebra.exists_leftComodEndOfDual_eq_zero_and_id`: convolution endomorphisms, principal ideal
  closure, and the comodule extension lemma.
- `TauCeti.Subcoalgebra.dualRestrictAlgHom`, `TauCeti.Subcoalgebra.quotientConvAnnihilatorAlgEquiv`,
  `Coalgebra.isLeftCoideal_subcoalgebra_iff`: subcoalgebra dual restriction and left-coideal
  descent.
- Witnesses: `Coalgebra.isLeftCoideal_top_rat_and_dualAlgEquiv`,
  `Coalgebra.exists_isLeftCoideal_and_not_isLeftCoideal_finsupp_rat`,
  `Coalgebra.exists_isRightCoideal_and_not_isRightCoideal_finsupp_rat`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w x y

private lemma lid_rTensor_lTensor {R C M N : Type*}
    [CommSemiring R] [AddCommMonoid C] [Module R C]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (a : Module.Dual R C) (f : M →ₗ[R] N) (z : C ⊗[R] M) :
    _root_.TensorProduct.lid R N (a.rTensor N (f.lTensor C z)) =
      f (_root_.TensorProduct.lid R M (a.rTensor M z)) := by
  have h : (_root_.TensorProduct.lid R N).toLinearMap ∘ₗ a.rTensor N ∘ₗ f.lTensor C =
      f ∘ₗ (_root_.TensorProduct.lid R M).toLinearMap ∘ₗ a.rTensor M :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun h z

private lemma assoc_rTensor_lTensor {R C M N : Type*}
    [CommSemiring R] [AddCommMonoid C] [Module R C]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (Δ : C →ₗ[R] C ⊗[R] C) (f : M →ₗ[R] N) (z : C ⊗[R] M) :
    _root_.TensorProduct.assoc R C C N (Δ.rTensor N (f.lTensor C z)) =
      (f.lTensor C).lTensor C (_root_.TensorProduct.assoc R C C M (Δ.rTensor M z)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul c m =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]; generalize Δ c = w
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp only [_root_.TensorProduct.add_tmul, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-! ### 1. Left and right coideals, lattice closure, induced comodules, and annihilator duality -/

section OneSidedCoideals

section CommSemiring

variable (R : Type u) {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C]

private lemma range_lTensor_subtype_mono {X Y : Submodule R C} (h : X ≤ Y) :
    LinearMap.range (X.subtype.lTensor C) ≤ LinearMap.range (Y.subtype.lTensor C) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(Submodule.inclusion h).lTensor C t, by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.subtype_comp_inclusion]⟩

private lemma range_rTensor_subtype_mono {X Y : Submodule R C} (h : X ≤ Y) :
    LinearMap.range (X.subtype.rTensor C) ≤ LinearMap.range (Y.subtype.rTensor C) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(Submodule.inclusion h).rTensor C t, by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]⟩

variable [CoalgebraStruct R C]

/-- A submodule `X ≤ C` is a **left coideal** of `C` if `Δ(X) ⊆ C ⊗ X`. -/
def IsLeftCoideal (X : Submodule R C) : Prop :=
  ∀ ⦃x : C⦄, x ∈ X → Coalgebra.comul (R := R) x ∈ LinearMap.range (X.subtype.lTensor C)

/-- A submodule `X ≤ C` is a **right coideal** of `C` if `Δ(X) ⊆ X ⊗ C`. -/
def IsRightCoideal (X : Submodule R C) : Prop :=
  ∀ ⦃x : C⦄, x ∈ X → Coalgebra.comul (R := R) x ∈ LinearMap.range (X.subtype.rTensor C)

/-- Definitional unfolding of `Coalgebra.IsLeftCoideal`. -/
theorem isLeftCoideal_def (X : Submodule R C) :
    IsLeftCoideal R X ↔
      ∀ ⦃x : C⦄, x ∈ X → Coalgebra.comul (R := R) x ∈ LinearMap.range (X.subtype.lTensor C) :=
  Iff.rfl

/-- Definitional unfolding of `Coalgebra.IsRightCoideal`. -/
theorem isRightCoideal_def (X : Submodule R C) :
    IsRightCoideal R X ↔
      ∀ ⦃x : C⦄, x ∈ X → Coalgebra.comul (R := R) x ∈ LinearMap.range (X.subtype.rTensor C) :=
  Iff.rfl

/-- The zero submodule `⊥` is a left coideal of `C`. -/
theorem isLeftCoideal_bot : IsLeftCoideal R (⊥ : Submodule R C) := fun _ hx ↦ by
  rw [(Submodule.mem_bot R).mp hx, map_zero]; exact zero_mem _

/-- The zero submodule `⊥` is a right coideal of `C`. -/
theorem isRightCoideal_bot : IsRightCoideal R (⊥ : Submodule R C) := fun _ hx ↦ by
  rw [(Submodule.mem_bot R).mp hx, map_zero]; exact zero_mem _

/-- The full submodule `⊤` is a left coideal of `C`. -/
theorem isLeftCoideal_top : IsLeftCoideal R (⊤ : Submodule R C) := fun x _ ↦
  LinearMap.mem_range.mpr (LinearMap.lTensor_surjective C
    (fun c ↦ ⟨⟨c, Submodule.mem_top⟩, rfl⟩) (Coalgebra.comul x))

/-- The full submodule `⊤` is a right coideal of `C`. -/
theorem isRightCoideal_top : IsRightCoideal R (⊤ : Submodule R C) := fun x _ ↦
  LinearMap.mem_range.mpr (LinearMap.rTensor_surjective C
    (fun c ↦ ⟨⟨c, Submodule.mem_top⟩, rfl⟩) (Coalgebra.comul x))

/-- The indexed supremum of left coideals is a left coideal. -/
theorem isLeftCoideal_iSup {ι : Sort*} {X : ι → Submodule R C}
    (hX : ∀ i, IsLeftCoideal R (X i)) : IsLeftCoideal R (⨆ i, X i) := by
  change (⨆ i, X i) ≤ (LinearMap.range ((⨆ i, X i).subtype.lTensor C)).comap Coalgebra.comul
  exact iSup_le fun i _ hx ↦ range_lTensor_subtype_mono R (le_iSup X i) (hX i hx)

/-- The indexed supremum of right coideals is a right coideal. -/
theorem isRightCoideal_iSup {ι : Sort*} {X : ι → Submodule R C}
    (hX : ∀ i, IsRightCoideal R (X i)) : IsRightCoideal R (⨆ i, X i) := by
  change (⨆ i, X i) ≤ (LinearMap.range ((⨆ i, X i).subtype.rTensor C)).comap Coalgebra.comul
  exact iSup_le fun i _ hx ↦ range_rTensor_subtype_mono R (le_iSup X i) (hX i hx)

/-- Any set-indexed supremum of left coideals is a left coideal. -/
theorem isLeftCoideal_sSup {S : Set (Submodule R C)} (hS : ∀ X ∈ S, IsLeftCoideal R X) :
    IsLeftCoideal R (sSup S) := by
        rw [sSup_eq_iSup']; exact isLeftCoideal_iSup R fun X ↦ hS X.val X.property

/-- Any set-indexed supremum of right coideals is a right coideal. -/
theorem isRightCoideal_sSup {S : Set (Submodule R C)} (hS : ∀ X ∈ S, IsRightCoideal R X) :
    IsRightCoideal R (sSup S) := by
  rw [sSup_eq_iSup']; exact isRightCoideal_iSup R fun X ↦ hS X.val X.property

/-- The binary sum of two left coideals is a left coideal. -/
theorem isLeftCoideal_sup {X Y : Submodule R C}
    (hX : IsLeftCoideal R X) (hY : IsLeftCoideal R Y) : IsLeftCoideal R (X ⊔ Y) := by
  rw [← sSup_pair]; exact isLeftCoideal_sSup R <| by rintro _ (rfl | rfl) <;> assumption

/-- The binary sum of two right coideals is a right coideal. -/
theorem isRightCoideal_sup {X Y : Submodule R C}
    (hX : IsRightCoideal R X) (hY : IsRightCoideal R Y) : IsRightCoideal R (X ⊔ Y) := by
  rw [← sSup_pair]; exact isRightCoideal_sSup R <| by rintro _ (rfl | rfl) <;> assumption

/-- Every subcoalgebra of `C` is a left coideal of `C`. -/
theorem isLeftCoideal_of_subcoalgebra (D : TauCeti.Subcoalgebra R C) :
    IsLeftCoideal R D.toSubmodule := fun _ hc ↦ by
  obtain ⟨t, ht⟩ := D.comul_mem hc
  exact ⟨D.carrier.subtype.rTensor D.carrier t, by
    change (D.carrier.subtype.lTensor C ∘ₗ D.carrier.subtype.rTensor D.carrier) t = _
    rw [LinearMap.lTensor_comp_rTensor, ht]⟩

/-- Every subcoalgebra of `C` is a right coideal of `C`. -/
theorem isRightCoideal_of_subcoalgebra (D : TauCeti.Subcoalgebra R C) :
    IsRightCoideal R D.toSubmodule := fun _ hc ↦ by
  obtain ⟨t, ht⟩ := D.comul_mem hc
  exact ⟨D.carrier.subtype.lTensor D.carrier t, by
    change (D.carrier.subtype.rTensor C ∘ₗ D.carrier.subtype.lTensor D.carrier) t = _
    rw [LinearMap.rTensor_comp_lTensor, ht]⟩

end CommSemiring

section FieldOneSided

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C]

private lemma mem_range_lTensor_subtype_iff (X : Submodule K C) (z : C ⊗[K] C) :
    z ∈ LinearMap.range (X.subtype.lTensor C) ↔
      ∀ f : Module.Dual K C, _root_.TensorProduct.lid K C (f.rTensor C z) ∈ X := by
  rw [← _root_.lTensor_mkQ, LinearMap.mem_ker]
  refine ⟨fun hz f ↦ ?_, fun hf ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← lid_rTensor_lTensor f X.mkQ, hz,
      map_zero, map_zero]
  · rw [← map_eq_zero_iff (_root_.TensorProduct.comm K C (C ⧸ X))
      (_root_.TensorProduct.comm K C (C ⧸ X)).injective]
    apply _root_.TensorProduct.tensor_eq_of_forall_tensorComponent_eq; intro f; rw [map_zero]
    have hcomp : LinearMap.tensorComponent f ∘ₗ
        (_root_.TensorProduct.comm K C (C ⧸ X)).toLinearMap ∘ₗ X.mkQ.lTensor C =
        X.mkQ ∘ₗ (_root_.TensorProduct.lid K C).toLinearMap ∘ₗ f.rTensor C :=
      _root_.TensorProduct.ext' fun _ _ ↦ by simp
    have h := LinearMap.congr_fun hcomp z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
    rw [h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hf f

private lemma mem_range_rTensor_subtype_iff (X : Submodule K C) (z : C ⊗[K] C) :
    z ∈ LinearMap.range (X.subtype.rTensor C) ↔
      ∀ f : Module.Dual K C, LinearMap.tensorComponent f z ∈ X := by
  simpa only [LinearMap.rTensor_def] using
    Submodule.tensor_mem_range_iff_forall_tensorComponent_mem X z

variable [Coalgebra K C]

/-- Over a field `K`, the intersection of two left coideals is a left coideal. -/
theorem isLeftCoideal_inf {X Y : Submodule K C}
    (hX : IsLeftCoideal K X) (hY : IsLeftCoideal K Y) : IsLeftCoideal K (X ⊓ Y) := fun _ hx ↦
  (mem_range_lTensor_subtype_iff (X ⊓ Y) (Coalgebra.comul _)).mpr fun f ↦
    ⟨(mem_range_lTensor_subtype_iff X _).mp (hX hx.1) f,
     (mem_range_lTensor_subtype_iff Y _).mp (hY hx.2) f⟩

/-- Over a field `K`, the intersection of two right coideals is a right coideal. -/
theorem isRightCoideal_inf {X Y : Submodule K C}
    (hX : IsRightCoideal K X) (hY : IsRightCoideal K Y) : IsRightCoideal K (X ⊓ Y) := fun _ hx ↦
  (mem_range_rTensor_subtype_iff (X ⊓ Y) (Coalgebra.comul _)).mpr fun f ↦
    ⟨(mem_range_rTensor_subtype_iff X _).mp (hX hx.1) f,
     (mem_range_rTensor_subtype_iff Y _).mp (hY hx.2) f⟩

/-- Over a field `K`, a subspace `X ≤ C` that is both a left and a right coideal is a subcoalgebra.
-/
def subcoalgebraOfLeftRightCoideal {X : Submodule K C}
    (hL : IsLeftCoideal K X) (hR : IsRightCoideal K X) : TauCeti.Subcoalgebra K C where
  carrier := X
  comul_mem' {_} hx := by
    rw [Submodule.range_map_subtype_subtype X X
      (Module.Flat.lTensor_preserves_injective_linearMap X.subtype Subtype.val_injective)]
    exact ⟨hL hx, hR hx⟩

@[simp] theorem toSubmodule_subcoalgebraOfLeftRightCoideal {X : Submodule K C}
    (hL : IsLeftCoideal K X) (hR : IsRightCoideal K X) :
    (subcoalgebraOfLeftRightCoideal hL hR).toSubmodule = X := (rfl)

/-- Over a field `K`, `X ≤ C` is a left coideal iff `convAnnihilator X` is closed under left
multiplication by `C*`. -/
theorem isLeftCoideal_iff_forall_mul_mem_convAnnihilator (X : Submodule K C) :
    IsLeftCoideal K X ↔
      ∀ a ∈ convAnnihilator (R := K) (X : Set C), ∀ g : TauCeti.ConvolutionDual K C,
        g * a ∈ convAnnihilator (R := K) (X : Set C) := by
  refine ⟨fun hX a ha g ↦ ?_, fun hmul x hx ↦ ?_⟩
  · rw [mem_convAnnihilator] at ha ⊢; intro x hx
    exact (TauCeti.ConvolutionDual.mul_apply_eq_rTensor g a x).trans
      (ha _ ((mem_range_lTensor_subtype_iff X (Coalgebra.comul x)).mp (hX hx) g.ofConv))
  · rw [mem_range_lTensor_subtype_iff]; intro f
    rw [← convCoannihilator_convAnnihilator_eq X, mem_convCoannihilator]; intro a ha
    exact (TauCeti.ConvolutionDual.mul_apply_eq_rTensor (WithConv.toConv f) a x).symm.trans
      ((mem_convAnnihilator.mp (hmul a ha (WithConv.toConv f))) x hx)

/-- Over a field `K`, `X ≤ C` is a right coideal iff `convAnnihilator X` is closed under right
multiplication by `C*`. -/
theorem isRightCoideal_iff_forall_mul_mem_convAnnihilator (X : Submodule K C) :
    IsRightCoideal K X ↔
      ∀ a ∈ convAnnihilator (R := K) (X : Set C), ∀ g : TauCeti.ConvolutionDual K C,
        a * g ∈ convAnnihilator (R := K) (X : Set C) := by
  refine ⟨fun hX a ha g ↦ ?_, fun hmul x hx ↦ ?_⟩
  · rw [mem_convAnnihilator] at ha ⊢; intro x hx
    exact (LinearMap.congr_fun (LinearMap.convMul_eq_comp_tensorComponent a g) x).trans
      (ha _ ((mem_range_rTensor_subtype_iff X (Coalgebra.comul x)).mp (hX hx) g.ofConv))
  · rw [mem_range_rTensor_subtype_iff]; intro f
    rw [← convCoannihilator_convAnnihilator_eq X, mem_convCoannihilator]; intro a ha
    exact (LinearMap.congr_fun (LinearMap.convMul_eq_comp_tensorComponent a
      (WithConv.toConv f)) x).symm.trans
      ((mem_convAnnihilator.mp (hmul a ha (WithConv.toConv f))) x hx)

/-- Over a field `K`, the primal annihilator `I^⊤` of any left ideal `I` of `C*` is a left coideal.
-/
theorem isLeftCoideal_convCoannihilator_of_ideal (I : Ideal (TauCeti.ConvolutionDual K C)) :
    IsLeftCoideal K (convCoannihilator (I : Set (TauCeti.ConvolutionDual K C))) := fun x hx ↦ by
  rw [mem_range_lTensor_subtype_iff]; intro f; rw [mem_convCoannihilator]; intro a ha
  exact (TauCeti.ConvolutionDual.mul_apply_eq_rTensor (WithConv.toConv f) a x).symm.trans
    (mem_convCoannihilator.mp hx (WithConv.toConv f * a) (I.mul_mem_left (WithConv.toConv f) ha))

/-- Over a field `K`, the primal annihilator `S^⊤` of any right-multiplication-closed subset
`S ⊆ C*` is a right coideal of `C`. -/
theorem isRightCoideal_convCoannihilator_of_rightMul (S : Set (TauCeti.ConvolutionDual K C))
    (hS : ∀ a ∈ S, ∀ g : TauCeti.ConvolutionDual K C, a * g ∈ S) :
    IsRightCoideal K (convCoannihilator S) := fun x hx ↦ by
  rw [mem_range_rTensor_subtype_iff]; intro f; rw [mem_convCoannihilator]; intro a ha
  exact (LinearMap.congr_fun (LinearMap.convMul_eq_comp_tensorComponent a
    (WithConv.toConv f)) x).symm.trans
    (mem_convCoannihilator.mp hx (a * WithConv.toConv f) (hS a ha (WithConv.toConv f)))

namespace IsLeftCoideal

variable {X : Submodule K C}

/-- Induced left `C`-comodule structure on a left coideal `X` over a field `K`. -/
@[instance_reducible]
noncomputable def instLeftComodule (hX : IsLeftCoideal K X) : LeftComodule K C X :=
  let ρ : X →ₗ[K] C ⊗[K] X :=
    LinearMap.codRestrictOfInjective ((Coalgebra.comul (R := K) (A := C)).comp X.subtype)
      (X.subtype.lTensor C)
      (Module.Flat.lTensor_preserves_injective_linearMap X.subtype Subtype.val_injective)
      (fun x ↦ hX x.property)
  have hρ : ∀ x : X, X.subtype.lTensor C (ρ x) = Coalgebra.comul (R := K) (x : C) :=
    LinearMap.codRestrictOfInjective_comp_apply _ _ _ _
  { lcoact := ρ
    lcoassoc := by
      ext x
      apply Module.Flat.lTensor_preserves_injective_linearMap (X.subtype.lTensor C)
        (Module.Flat.lTensor_preserves_injective_linearMap X.subtype Subtype.val_injective) (M := C)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [← assoc_rTensor_lTensor Coalgebra.comul X.subtype, hρ x]
      have hcomp : (X.subtype.lTensor C).lTensor C ∘ₗ ρ.lTensor C =
          (Coalgebra.comul (R := K) (A := C)).lTensor C ∘ₗ X.subtype.lTensor C := by
        rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]; congr 1; exact LinearMap.ext hρ
      have hR := LinearMap.congr_fun hcomp (ρ x)
      simp only [LinearMap.comp_apply] at hR; rw [hR, hρ x, Coalgebra.coassoc_apply]
    lcounit := by
      ext x; apply (_root_.TensorProduct.lid K X).injective; apply Subtype.val_injective
      simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
        _root_.TensorProduct.lid_tmul, one_smul]
      change X.subtype (_root_.TensorProduct.lid K X
        ((Coalgebra.counit (R := K) (A := C)).rTensor X (ρ x))) = (x : C)
      rw [← lid_rTensor_lTensor, hρ x, Coalgebra.rTensor_counit_comul,
        _root_.TensorProduct.lid_tmul, one_smul] }

@[simp] theorem subtype_lTensor_lcoact (hX : IsLeftCoideal K X) (x : X) :
    X.subtype.lTensor C
      (@LeftComodule.lcoact K C X _ _ _ _ _ _ hX.instLeftComodule x) =
      Coalgebra.comul (R := K) (x : C) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x

/-- The inclusion `X → C` of a left coideal as a left `C`-comodule morphism. -/
noncomputable def subtypeLeftComodHom (hX : IsLeftCoideal K X) :
    @LeftComodHom K C X C _ _ _ _ _ _ hX.instLeftComodule _ _ _ :=
  let _ := hX.instLeftComodule
  { toLinearMap := X.subtype, map_lcoact' := LinearMap.ext fun x ↦ hX.subtype_lTensor_lcoact x }

@[simp] theorem subtypeLeftComodHom_apply (hX : IsLeftCoideal K X) (x : X) :
    hX.subtypeLeftComodHom x = (x : C) := (rfl)

/-- Induced left `C`-comodule structure on the quotient `C ⧸ X` by a left coideal `X`. -/
@[instance_reducible]
def instLeftComoduleQuotient (hX : IsLeftCoideal K X) : LeftComodule K C (C ⧸ X) :=
  let ρ : (C ⧸ X) →ₗ[K] C ⊗[K] (C ⧸ X) :=
    X.liftQ (X.mkQ.lTensor C ∘ₗ Coalgebra.comul (R := K) (A := C)) fun _ hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, _root_.lTensor_mkQ]
      exact hX hx
  { lcoact := ρ
    lcoassoc := by
      apply Submodule.linearMap_qext; ext c
      have hcomp : ρ.lTensor C ∘ₗ X.mkQ.lTensor C =
          (X.mkQ.lTensor C).lTensor C ∘ₗ (Coalgebra.comul (R := K) (A := C)).lTensor C := by
        rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]; congr 1
      have hR := LinearMap.congr_fun hcomp (Coalgebra.comul c)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply] at hR ⊢
      change _root_.TensorProduct.assoc K C C (C ⧸ X)
          ((Coalgebra.comul (R := K) (A := C)).rTensor (C ⧸ X)
            (X.mkQ.lTensor C (Coalgebra.comul c))) =
        ρ.lTensor C (X.mkQ.lTensor C (Coalgebra.comul c))
      rw [assoc_rTensor_lTensor Coalgebra.comul X.mkQ, hR, Coalgebra.coassoc_apply]
    lcounit := by
      apply Submodule.linearMap_qext; ext c
      change ((Coalgebra.counit (R := K) (A := C)).rTensor (C ⧸ X) ∘ₗ X.mkQ.lTensor C)
        (Coalgebra.comul c) = 1 ⊗ₜ[K] Submodule.Quotient.mk c
      rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
        Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul, Submodule.mkQ_apply] }

@[simp] theorem lcoact_mk (hX : IsLeftCoideal K X) (c : C) :
    @LeftComodule.lcoact K C (C ⧸ X) _ _ _ _ _ _ hX.instLeftComoduleQuotient
      (Submodule.Quotient.mk (p := X) c) =
      X.mkQ.lTensor C (Coalgebra.comul c) := (rfl)

/-- The quotient projection `C → C ⧸ X` of a left coideal as a left `C`-comodule morphism. -/
def mkQLeftComodHom (hX : IsLeftCoideal K X) :
    @LeftComodHom K C C (C ⧸ X) _ _ _ _ _ _ _ _ _ hX.instLeftComoduleQuotient :=
  let _ := hX.instLeftComoduleQuotient
  { toLinearMap := X.mkQ, map_lcoact' := LinearMap.ext fun _ ↦ rfl }

@[simp] theorem mkQLeftComodHom_apply (hX : IsLeftCoideal K X) (c : C) :
    hX.mkQLeftComodHom c = Submodule.Quotient.mk c := (rfl)

/-- For a left coideal `X` over a field `K`, its annihilator `X^⊥` as a left ideal of `C*`. -/
noncomputable def convAnnihilatorLeftIdeal (hX : IsLeftCoideal K X) :
    Ideal (TauCeti.ConvolutionDual K C) where
  carrier := (convAnnihilator (R := K) (X : Set C) : Set (TauCeti.ConvolutionDual K C))
  add_mem' hf hg := (convAnnihilator (R := K) (X : Set C)).add_mem hf hg
  zero_mem' := (convAnnihilator (R := K) (X : Set C)).zero_mem
  smul_mem' g {_} hf := (isLeftCoideal_iff_forall_mul_mem_convAnnihilator X).mp hX _ hf g

@[simp, grind =] theorem mem_convAnnihilatorLeftIdeal (hX : IsLeftCoideal K X)
    {f : TauCeti.ConvolutionDual K C} :
    f ∈ hX.convAnnihilatorLeftIdeal ↔ ∀ x ∈ X, f.ofConv x = 0 := mem_convAnnihilator

@[simp] theorem restrictScalars_convAnnihilatorLeftIdeal (hX : IsLeftCoideal K X) :
    hX.convAnnihilatorLeftIdeal.restrictScalars K = convAnnihilator (R := K) (X : Set C) := (rfl)

/-- Left `C*`-linear restriction map `C* →ₗ[C*] Module.Dual K X` for a left coideal `X`. -/
noncomputable def dualRestrictLinearMap (hX : IsLeftCoideal K X) :
    @LinearMap (TauCeti.ConvolutionDual K C) (TauCeti.ConvolutionDual K C) _ _
      (RingHom.id _) (TauCeti.ConvolutionDual K C) (Module.Dual K X) _ _ _
      (@LeftComodule.instModuleConvDual K C X _ _ _ _ _ _ hX.instLeftComodule) :=
  let _ := hX.instLeftComodule
  { toFun := fun f ↦ f.ofConv ∘ₗ X.subtype
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
    map_smul' := fun g f ↦ by
      have h := hX.subtypeLeftComodHom.dualLinearMap.map_smul g f.ofConv
      have hsub : ∀ ψ : Module.Dual K C,
          hX.subtypeLeftComodHom.dualLinearMap ψ = ψ ∘ₗ X.subtype :=
        fun ψ ↦ LinearMap.ext fun x ↦ LeftComodHom.dualLinearMap_apply _ ψ x
      rw [hsub, hsub] at h
      simpa only [RingHom.id_apply, smul_eq_mul, LeftComodule.smul_dual_self_eq_mul,
        WithConv.toConv_ofConv] using h }

@[simp, grind =] theorem dualRestrictLinearMap_apply (hX : IsLeftCoideal K X)
    (f : TauCeti.ConvolutionDual K C) (x : X) : hX.dualRestrictLinearMap f x = f.ofConv x := (rfl)

/-- The left `C*`-linear dual restriction `C* → Module.Dual K X` is surjective over a field `K`. -/
theorem dualRestrictLinearMap_surjective (hX : IsLeftCoideal K X) :
    Function.Surjective hX.dualRestrictLinearMap := fun φ ↦ by
  obtain ⟨ψ, hψ⟩ := Subspace.dualRestrict_surjective (W := X) φ; exact ⟨WithConv.toConv ψ, hψ⟩

/-- The kernel of `hX.dualRestrictLinearMap` is `hX.convAnnihilatorLeftIdeal`. -/
theorem ker_dualRestrictLinearMap (hX : IsLeftCoideal K X) :
    @LinearMap.ker (TauCeti.ConvolutionDual K C) (TauCeti.ConvolutionDual K C)
      (TauCeti.ConvolutionDual K C) (Module.Dual K X) _ _ _ _ _
      (@LeftComodule.instModuleConvDual K C X _ _ _ _ _ _ hX.instLeftComodule)
      (RingHom.id _) hX.dualRestrictLinearMap = hX.convAnnihilatorLeftIdeal := by
  let _ := hX.instLeftComodule; ext f
  simp only [LinearMap.mem_ker, mem_convAnnihilatorLeftIdeal, LinearMap.ext_iff,
    dualRestrictLinearMap_apply, LinearMap.zero_apply, Subtype.forall]

/-- Canonical left `C*`-linear isomorphism `(C* ⧸ X^⊥) ≃ₗ[C*] X*` for a left coideal `X`. -/
noncomputable def quotientConvAnnihilatorLinearEquivDual (hX : IsLeftCoideal K X) :
    @LinearEquiv (TauCeti.ConvolutionDual K C) (TauCeti.ConvolutionDual K C) _ _
      (RingHom.id _) (RingHom.id _) _ _
      (TauCeti.ConvolutionDual K C ⧸ hX.convAnnihilatorLeftIdeal) (Module.Dual K X) _ _ _
      (@LeftComodule.instModuleConvDual K C X _ _ _ _ _ _ hX.instLeftComodule) :=
  let _ := hX.instLeftComodule
  (Submodule.quotEquivOfEq hX.convAnnihilatorLeftIdeal (LinearMap.ker hX.dualRestrictLinearMap)
      (ker_dualRestrictLinearMap hX).symm).trans
    (hX.dualRestrictLinearMap.quotKerEquivOfSurjective hX.dualRestrictLinearMap_surjective)

@[simp, grind =] theorem quotientConvAnnihilatorLinearEquivDual_mk (hX : IsLeftCoideal K X)
    (f : TauCeti.ConvolutionDual K C) (x : X) :
    hX.quotientConvAnnihilatorLinearEquivDual (Submodule.Quotient.mk f) x = f.ofConv x := by
  let _ := hX.instLeftComodule; rfl

/-- Canonical left `C*`-linear isomorphism `(C ⧸ X)* ≃ₗ[C*] X^⊥` for a left coideal `X`. -/
noncomputable def dualQuotientLinearEquivConvAnnihilator (hX : IsLeftCoideal K X) :
    @LinearEquiv (TauCeti.ConvolutionDual K C) (TauCeti.ConvolutionDual K C) _ _
      (RingHom.id _) (RingHom.id _) _ _
      (Module.Dual K (C ⧸ X)) hX.convAnnihilatorLeftIdeal _ _
      (@LeftComodule.instModuleConvDual K C (C ⧸ X) _ _ _ _ _ _ hX.instLeftComoduleQuotient) _ :=
  let _ := hX.instLeftComoduleQuotient
  { toFun := fun φ ↦ ⟨WithConv.toConv (φ ∘ₗ X.mkQ), (mem_convAnnihilatorLeftIdeal hX).mpr fun x hx ↦
      by simp [(Submodule.Quotient.mk_eq_zero X).mpr hx]⟩
    invFun := fun f ↦ X.liftQ f.val.ofConv fun x hx ↦
      LinearMap.mem_ker.mpr ((mem_convAnnihilatorLeftIdeal hX).mp f.property x hx)
    map_add' := fun _ _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun g φ ↦ Subtype.ext <| WithConv.ext <| by
      have h := hX.mkQLeftComodHom.dualLinearMap.map_smul g φ
      have hmk : ∀ ψ : Module.Dual K (C ⧸ X),
          hX.mkQLeftComodHom.dualLinearMap ψ = ψ ∘ₗ X.mkQ :=
        fun ψ ↦ LinearMap.ext fun c ↦ LeftComodHom.dualLinearMap_apply _ ψ c
      rw [hmk, hmk] at h
      rwa [LeftComodule.smul_dual_self_eq_mul] at h
    left_inv := fun φ ↦ LinearMap.ext fun q ↦ by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective X q; rfl
    right_inv := fun f ↦ Subtype.ext <| WithConv.ext <| X.liftQ_mkQ f.val.ofConv _ }

@[simp, grind =] theorem dualQuotientLinearEquivConvAnnihilator_apply (hX : IsLeftCoideal K X)
    (φ : Module.Dual K (C ⧸ X)) (c : C) :
    ((hX.dualQuotientLinearEquivConvAnnihilator φ : TauCeti.ConvolutionDual K C).ofConv c) =
      φ (Submodule.Quotient.mk c) := (rfl)

@[simp, grind =] theorem dualQuotientLinearEquivConvAnnihilator_symm_apply_mk
    (hX : IsLeftCoideal K X) (f : hX.convAnnihilatorLeftIdeal) (c : C) :
    (hX.dualQuotientLinearEquivConvAnnihilator.symm f) (Submodule.Quotient.mk c) =
      f.val.ofConv c := (rfl)

/-- Every proper left coideal `X ≠ ⊤` over a field `K` is strictly contained in a left coideal `Y`
with finite-dimensional quotient `Y ⧸ (X ∩ Y)`. -/
theorem exists_gt_finiteDimensional_quotient (hX : IsLeftCoideal K X) (hne : X ≠ ⊤) :
    ∃ Y : Submodule K C, IsLeftCoideal K Y ∧ X < Y ∧
      Module.Finite K (Y ⧸ X.comap Y.subtype) := by
  have ⟨x, hx⟩ : ∃ x : C, x ∉ X := by by_contra! hall; exact hne (top_unique fun c _ ↦ hall c)
  obtain ⟨D, hDfin, hxD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
  let Y : Submodule K C := X ⊔ D.toSubmodule
  let π : D.toSubmodule →ₗ[K] (Y ⧸ X.comap Y.subtype) :=
    (X.comap Y.subtype).mkQ ∘ₗ Submodule.inclusion (le_sup_right : D.toSubmodule ≤ Y)
  have hsurj : Function.Surjective π := fun q ↦ by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u, hu, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨d, hd⟩, ?_⟩
    change Submodule.Quotient.mk (⟨d, Submodule.mem_sup_right hd⟩ : Y) =
      Submodule.Quotient.mk (⟨u + d, hy⟩ : Y)
    rw [Submodule.Quotient.eq]; simpa [Submodule.mem_comap] using X.neg_mem hu
  exact ⟨Y, isLeftCoideal_sup K hX (isLeftCoideal_of_subcoalgebra K D),
    lt_of_le_of_ne le_sup_left fun hEq ↦ hx (hEq ▸ Submodule.mem_sup_right hxD),
    Module.Finite.of_surjective π hsurj⟩

end IsLeftCoideal

end FieldOneSided

end OneSidedCoideals

/-! ### 3. Convolution dual as left comodule endomorphisms (`C* ≃ₐ[R] LeftComodEnd R C C`) -/

section ConvolutionEndomorphisms

section LeftComodEndOfDual

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The left `C`-comodule endomorphism `overline{f}(c) = ∑ c₁ f(c₂)` associated to
`f : TauCeti.ConvolutionDual R C`, realized directly on `TauCeti.Comodule.convolutionAction f`. -/
noncomputable def leftComodEndOfDual (f : TauCeti.ConvolutionDual R C) : LeftComodEnd R C C where
  toLinearMap := TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C) f
  map_lcoact' := LinearMap.ext fun c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LeftComodule.lcoact_self]
    have hact : TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C) f =
        LinearMap.tensorComponent f.ofConv ∘ₗ Coalgebra.comul (R := R) (A := C) :=
      LinearMap.ext fun x ↦ TauCeti.Comodule.convolutionAction_apply (R := R) (C := C) (M := C) f x
    have hcomp : TauCeti.Comodule.coactComponent (R := R) (C := C) (M := C) f.ofConv c =
        TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C) f c :=
      (TauCeti.Comodule.coactComponent_apply f.ofConv c).trans
        (TauCeti.Comodule.convolutionAction_apply (R := R) (C := C) (M := C) f c).symm
    have hco := (TauCeti.Comodule.coact_coactComponent (R := R) (C := C) (M := C) f.ofConv c).symm
    rwa [TauCeti.Comodule.instSelf_coact, hcomp, ← hact] at hco

/-- Definitional underlying linear map of `Coalgebra.leftComodEndOfDual`. -/
theorem leftComodEndOfDual_def (f : TauCeti.ConvolutionDual R C) :
    (leftComodEndOfDual f).toLinearMap =
      TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C) f := (rfl)

@[simp, grind =] theorem leftComodEndOfDual_apply (f : TauCeti.ConvolutionDual R C) (c : C) :
    leftComodEndOfDual f c = LinearMap.tensorComponent f.ofConv (Coalgebra.comul c) :=
  TauCeti.Comodule.convolutionAction_apply (R := R) (C := C) (M := C) f c

/-- Counit evaluation recovers `f`: `ε(overline{f}(c)) = f(c)`. -/
theorem counit_leftComodEndOfDual (f : TauCeti.ConvolutionDual R C) (c : C) :
    Coalgebra.counit (R := R) (leftComodEndOfDual f c) = f.ofConv c := by
  rw [leftComodEndOfDual_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.rTensor_counit_comul,
    _root_.TensorProduct.lid_tmul, one_smul] using
    LinearMap.congr_fun
      (LinearMap.comp_tensorComponent (Coalgebra.counit (R := R) (A := C)) f.ofConv)
      (Coalgebra.comul (R := R) c)

/-- Evaluation of convolution product via `leftComodEndOfDual`: `(a * f)(c) = a(overline{f}(c))`. -/
theorem mul_apply_eq_eval_leftComodEndOfDual (a f : TauCeti.ConvolutionDual R C) (c : C) :
    (a * f).ofConv c = a.ofConv (leftComodEndOfDual f c) := by
  rw [leftComodEndOfDual_apply]
  exact LinearMap.congr_fun (LinearMap.convMul_eq_comp_tensorComponent a f) c

/-- Every left `C`-comodule endomorphism `φ` of `C` is uniquely determined by `ε ∘ φ`. -/
theorem leftComodEndOfDual_counit_comp (φ : LeftComodEnd R C C) :
    leftComodEndOfDual (WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap)) =
      φ := by
  ext c; rw [leftComodEndOfDual_apply, WithConv.ofConv_toConv]
  have hnat : LinearMap.tensorComponent (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap)
        (Coalgebra.comul c) =
      LinearMap.tensorComponent (Coalgebra.counit (R := R) (A := C))
        (φ.toLinearMap.lTensor C (Coalgebra.comul c)) := by
    rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
  rw [hnat, ← LeftComodule.lcoact_self, φ.map_lcoact_apply, LeftComodule.lcoact_self,
    LinearMap.tensorComponent_def, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul, one_smul]

end LeftComodEndOfDual

/-- Canonical `R`-algebra isomorphism `TauCeti.ConvolutionDual R C ≃ₐ[R] LeftComodEnd R C C`
sending `f` to `overline{f}(c) = ∑ c₁ f(c₂)` with inverse `φ ↦ ε ∘ φ`. -/
noncomputable def dualAlgEquivLeftComodEnd (R : Type u) (C : Type v) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    TauCeti.ConvolutionDual R C ≃ₐ[R] LeftComodEnd R C C :=
  AlgEquiv.ofCommutes
    { toFun := leftComodEndOfDual
      invFun := fun φ ↦ WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap)
      left_inv := fun f ↦ WithConv.ext <| LinearMap.ext fun c ↦ counit_leftComodEndOfDual f c
      right_inv := leftComodEndOfDual_counit_comp
      map_mul' := fun f g ↦ LeftComodHom.toLinearMap_injective <| by
        rw [leftComodEndOfDual_def, LeftComodEnd.mul_toLinearMap, leftComodEndOfDual_def,
          leftComodEndOfDual_def]
        exact map_mul (TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C)) f g
      map_add' := fun f g ↦ LeftComodHom.toLinearMap_injective <| by
        change (leftComodEndOfDual (f + g)).toLinearMap =
          (leftComodEndOfDual f).toLinearMap + (leftComodEndOfDual g).toLinearMap
        rw [leftComodEndOfDual_def, leftComodEndOfDual_def, leftComodEndOfDual_def]
        exact map_add (TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C)) f g }
    fun r ↦ LeftComodHom.ext fun c ↦ by
      change TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C)
          (algebraMap R (TauCeti.ConvolutionDual R C) r) c = r • c
      rw [(TauCeti.Comodule.convolutionAction (R := R) (C := C) (M := C)).commutes r,
        Module.algebraMap_end_apply]

section RightComodEndOfDual

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

@[simp, grind =] theorem dualAlgEquivLeftComodEnd_apply (f : TauCeti.ConvolutionDual R C) :
    dualAlgEquivLeftComodEnd R C f = leftComodEndOfDual f := (rfl)

@[simp, grind =] theorem dualAlgEquivLeftComodEnd_symm_apply (φ : LeftComodEnd R C C) :
    (dualAlgEquivLeftComodEnd R C).symm φ =
      WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap) := (rfl)

@[simp] theorem leftComodEndOfDual_one :
    leftComodEndOfDual (1 : TauCeti.ConvolutionDual R C) = 1 :=
  map_one (dualAlgEquivLeftComodEnd R C)

@[simp] theorem leftComodEndOfDual_mul (f g : TauCeti.ConvolutionDual R C) :
    leftComodEndOfDual (f * g) = leftComodEndOfDual f * leftComodEndOfDual g :=
  map_mul (dualAlgEquivLeftComodEnd R C) f g

@[simp] theorem leftComodEndOfDual_pow (f : TauCeti.ConvolutionDual R C) (n : ℕ) :
    leftComodEndOfDual (f ^ n) = leftComodEndOfDual f ^ n :=
  map_pow (dualAlgEquivLeftComodEnd R C) f n

/-- Symmetric right-side comodule endomorphism `c ↦ ∑ f(c₁) c₂` associated to
`f : TauCeti.ConvolutionDual R C`, bundled as a right `C`-comodule morphism `TauCeti.Comodule.Hom`.
-/
noncomputable def rightComodEndOfDual (f : TauCeti.ConvolutionDual R C) :
    TauCeti.Comodule.Hom R C C C where
  toLinearMap := (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C ∘ₗ
    Coalgebra.comul (R := R) (A := C)
  map_coact := LinearMap.ext fun c ↦ by
    have hcomm : _root_.TensorProduct.map
            ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ f.ofConv.rTensor C)
            (LinearMap.id : C →ₗ[R] C) ∘ₗ (_root_.TensorProduct.assoc R C C C).symm.toLinearMap =
          (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ f.ofConv.rTensor (C ⊗[R] C) :=
      _root_.TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [_root_.TensorProduct.smul_tmul']
    simp only [LinearMap.comp_apply, TauCeti.Comodule.instSelf_coact, LinearEquiv.coe_toLinearMap]
    rw [← lid_rTensor_lTensor f.ofConv (Coalgebra.comul (R := R) (A := C)), ← LinearMap.rTensor_def]
    have h1 := LinearMap.congr_fun hcomm
      ((Coalgebra.comul (R := R) (A := C)).lTensor C (Coalgebra.comul c))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.coassoc_symm_apply]
      at h1
    rw [← h1]; simp only [LinearMap.rTensor_def, _root_.TensorProduct.map_map, LinearMap.comp_id]
    rfl

@[simp, grind =] theorem rightComodEndOfDual_apply (f : TauCeti.ConvolutionDual R C) (c : C) :
    rightComodEndOfDual f c =
      _root_.TensorProduct.lid R C (f.ofConv.rTensor C (Coalgebra.comul c)) := (rfl)

/-- Evaluation of convolution product via `rightComodEndOfDual`:
`(f * a)(c) = a(rightComodEndOfDual f c)`. -/
theorem mul_apply_eq_eval_rightComodEndOfDual (f a : TauCeti.ConvolutionDual R C) (c : C) :
    (f * a).ofConv c = a.ofConv (rightComodEndOfDual f c) :=
  TauCeti.ConvolutionDual.mul_apply_eq_rTensor f a c

/-- `rightComodEndOfDual` is anti-multiplicative. -/
theorem rightComodEndOfDual_mul (f g : TauCeti.ConvolutionDual R C) :
    rightComodEndOfDual (f * g) = (rightComodEndOfDual g).comp (rightComodEndOfDual f) := by
  ext c; exact (LeftComodule.lid_rTensor_lcoact_comp g f c).symm

@[simp] theorem rightComodEndOfDual_one :
    rightComodEndOfDual (1 : TauCeti.ConvolutionDual R C) = TauCeti.Comodule.Hom.id R C C := by
  ext c
  rw [rightComodEndOfDual_apply, LinearMap.ofConv_one_eq_counit, Coalgebra.rTensor_counit_comul,
    _root_.TensorProduct.lid_tmul, one_smul, TauCeti.Comodule.Hom.id_apply]

/-- Composing `rightComodEndOfDual f` with the counit recovers the functional `f`. -/
theorem counit_rightComodEndOfDual (f : TauCeti.ConvolutionDual R C) (c : C) :
    Coalgebra.counit (R := R) (rightComodEndOfDual f c) = f.ofConv c := by
  simpa [LinearMap.ofConv_one_eq_counit] using (mul_apply_eq_eval_rightComodEndOfDual f 1 c).symm

end RightComodEndOfDual

end ConvolutionEndomorphisms

/-! ### 4. Principal ideal closure, comodule extension, and subcoalgebra dual restriction -/

section PrincipalAndExtension

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C]

private lemma exists_dual_comp_eq_of_ker_le {T : C →ₗ[K] C} {h : Module.Dual K C}
    (hker : LinearMap.ker T ≤ LinearMap.ker h) : ∃ a : Module.Dual K C, a ∘ₗ T = h := by
  let g_im : Module.Dual K (LinearMap.range T) :=
    (LinearMap.ker T).liftQ h hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨a, ha⟩ := Subspace.dualRestrict_surjective (W := LinearMap.range T) g_im
  refine ⟨a, LinearMap.ext fun c ↦ ?_⟩
  have h1 : a (T c) = g_im ⟨T c, ⟨c, rfl⟩⟩ := LinearMap.congr_fun ha ⟨T c, ⟨c, rfl⟩⟩
  have hsymm : T.quotKerEquivRange.symm ⟨T c, ⟨c, rfl⟩⟩ = Submodule.Quotient.mk c :=
    T.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  simp [h1, g_im, hsymm]

variable [Coalgebra K C]

/-- For any `f : C*`, the primal annihilator `(C* · f)^⊤` equals `ker (leftComodEndOfDual f)`. -/
theorem convCoannihilator_span_singleton_eq_ker (f : TauCeti.ConvolutionDual K C) :
    convCoannihilator (Ideal.span ({f} : Set (TauCeti.ConvolutionDual K C)) :
        Set (TauCeti.ConvolutionDual K C)) =
      LinearMap.ker (leftComodEndOfDual f).toLinearMap := by
  ext c; rw [mem_convCoannihilator, LinearMap.mem_ker, LeftComodHom.coe_toLinearMap]
  refine ⟨fun hc ↦ (Module.forall_dual_apply_eq_zero_iff K _).mp fun a ↦ ?_, fun hker g hg ↦ ?_⟩
  · simpa only [mul_apply_eq_eval_leftComodEndOfDual, WithConv.ofConv_toConv] using
      hc _ (Ideal.mul_mem_left _ (WithConv.toConv a) (Ideal.subset_span rfl))
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton'] at hg
    obtain ⟨a, rfl⟩ := hg; rw [mul_apply_eq_eval_leftComodEndOfDual, hker, map_zero]

/-- Every principal left ideal `Ideal.span {f}` of `C*` is closed: `((C* · f)^⊤)^⊥ = C* · f`. -/
theorem convAnnihilator_convCoannihilator_span_singleton (f : TauCeti.ConvolutionDual K C) :
    convAnnihilator (R := K)
        (convCoannihilator (Ideal.span ({f} : Set (TauCeti.ConvolutionDual K C)) :
          Set (TauCeti.ConvolutionDual K C)) : Set C) =
      (Ideal.span ({f} : Set (TauCeti.ConvolutionDual K C))).restrictScalars K := by
  ext h
  rw [mem_convAnnihilator, convCoannihilator_span_singleton_eq_ker, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton']
  refine ⟨fun hh ↦ ?_, fun ⟨a, ha⟩ c hc ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_dual_comp_eq_of_ker_le (T := (leftComodEndOfDual f).toLinearMap)
      (h := h.ofConv) fun c hc ↦ LinearMap.mem_ker.mpr (hh c hc)
    refine ⟨WithConv.toConv a, WithConv.ext <| LinearMap.ext fun c ↦ ?_⟩
    rw [mul_apply_eq_eval_leftComodEndOfDual, WithConv.ofConv_toConv]
    exact LinearMap.congr_fun ha c
  · rw [← ha, mul_apply_eq_eval_leftComodEndOfDual,
      show leftComodEndOfDual f c = 0 from LinearMap.mem_ker.mp hc, map_zero]

/-- For any `f : C*`, the primal annihilator `(f · C*)^⊤` equals `ker (rightComodEndOfDual f)`. -/
theorem convCoannihilator_rightPrincipal_eq_ker (f : TauCeti.ConvolutionDual K C) :
    convCoannihilator {g : TauCeti.ConvolutionDual K C | ∃ a, g = f * a} =
      LinearMap.ker (rightComodEndOfDual f).toLinearMap := by
  ext c; rw [mem_convCoannihilator, LinearMap.mem_ker, TauCeti.Comodule.Hom.coe_toLinearMap]
  refine ⟨fun hc ↦ (Module.forall_dual_apply_eq_zero_iff K _).mp fun a ↦ ?_, ?_⟩
  · simpa only [mul_apply_eq_eval_rightComodEndOfDual, WithConv.ofConv_toConv] using
      hc (f * WithConv.toConv a) ⟨WithConv.toConv a, rfl⟩
  · rintro hker _ ⟨a, rfl⟩; rw [mul_apply_eq_eval_rightComodEndOfDual, hker, map_zero]

/-- Every principal right ideal `{f * a | a : C*}` of `C*` is closed:
`((f · C*)^⊤)^⊥ = {f * a | a : C*}`. -/
theorem convAnnihilator_convCoannihilator_rightPrincipal (f : TauCeti.ConvolutionDual K C) :
    (convAnnihilator (R := K)
        (convCoannihilator {g : TauCeti.ConvolutionDual K C | ∃ a, g = f * a} : Set C) :
          Set (TauCeti.ConvolutionDual K C)) =
      {g : TauCeti.ConvolutionDual K C | ∃ a, g = f * a} := by
  ext h
  rw [SetLike.mem_coe, mem_convAnnihilator, convCoannihilator_rightPrincipal_eq_ker,
    Set.mem_ofPred_eq]
  refine ⟨fun hh ↦ ?_, fun ⟨a, ha⟩ c hc ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_dual_comp_eq_of_ker_le (T := (rightComodEndOfDual f).toLinearMap)
      (h := h.ofConv) fun c hc ↦ LinearMap.mem_ker.mpr (hh c hc)
    refine ⟨WithConv.toConv a, (WithConv.ext <| LinearMap.ext fun c ↦ ?_).symm⟩
    rw [mul_apply_eq_eval_rightComodEndOfDual, WithConv.ofConv_toConv]
    exact LinearMap.congr_fun ha c
  · rw [ha, mul_apply_eq_eval_rightComodEndOfDual,
      show rightComodEndOfDual f c = 0 from LinearMap.mem_ker.mp hc, map_zero]

/-- **Comodule extension lemma**: for any disjoint left coideals `M, N ≤ C` over a field `K`,
there exists `h : C*` such that `leftComodEndOfDual h` vanishes on `M` and fixes `N` pointwise. -/
theorem exists_leftComodEndOfDual_eq_zero_and_id {M N : Submodule K C}
    (hM : IsLeftCoideal K M) (hN : IsLeftCoideal K N) (hd : Disjoint M N) :
    ∃ h : TauCeti.ConvolutionDual K C,
      (∀ x ∈ M, leftComodEndOfDual h x = 0) ∧ (∀ y ∈ N, leftComodEndOfDual h y = y) := by
  let S : Submodule K C := M ⊔ N
  have hcompl : IsCompl (M.comap S.subtype) (N.comap S.subtype) := by
    refine ⟨?_, codisjoint_iff.mpr <| top_unique fun z _ ↦ ?_⟩
    · rw [Submodule.disjoint_def] at hd ⊢; exact fun z h1 h2 ↦ Subtype.ext (hd z.val h1 h2)
    · obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp z.property
      exact Submodule.mem_sup.mpr
        ⟨⟨x, Submodule.mem_sup_left hx⟩, hx, ⟨y, Submodule.mem_sup_right hy⟩, hy, Subtype.ext hxy⟩
  obtain ⟨h₀, hh₀⟩ := Subspace.dualRestrict_surjective (W := S)
    (LinearMap.ofIsCompl hcompl 0 (Coalgebra.counit (R := K) (A := C) ∘ₗ S.subtype ∘ₗ
      (N.comap S.subtype).subtype))
  refine ⟨WithConv.toConv h₀, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hM hx
    have hcomp : h₀ ∘ₗ M.subtype = 0 := LinearMap.ext fun m ↦
      (LinearMap.congr_fun hh₀ ⟨m.val, Submodule.mem_sup_left m.property⟩).trans
        (LinearMap.ofIsCompl_apply_left hcompl ⟨⟨m.val, Submodule.mem_sup_left m.property⟩,
            m.property⟩)
    rw [leftComodEndOfDual_apply, WithConv.ofConv_toConv, ← ht, LinearMap.lTensor_def,
      LinearMap.tensorComponent_map, hcomp, map_zero, LinearMap.zero_apply, LinearMap.id_apply]
  · obtain ⟨t, ht⟩ := hN hy
    have hcomp : h₀ ∘ₗ N.subtype = Coalgebra.counit (R := K) (A := C) ∘ₗ N.subtype :=
      LinearMap.ext fun n ↦
        (LinearMap.congr_fun hh₀ ⟨n.val, Submodule.mem_sup_right n.property⟩).trans
          (LinearMap.ofIsCompl_apply_right hcompl ⟨⟨n.val, Submodule.mem_sup_right n.property⟩,
              n.property⟩)
    rw [leftComodEndOfDual_apply, WithConv.ofConv_toConv, ← ht, LinearMap.lTensor_def,
      LinearMap.tensorComponent_map, hcomp, ← LinearMap.tensorComponent_map,
      ← LinearMap.lTensor_def, ht, LinearMap.tensorComponent_def, LinearMap.comp_apply,
      Coalgebra.lTensor_counit_comul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul,
          one_smul]

end PrincipalAndExtension

end Coalgebra

/-! ### 5. Subcoalgebra dual restriction `(C* ⧸ D^⊥) ≃ₐ[K] D*` -/

namespace TauCeti.Subcoalgebra

universe u v

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Dual restriction `K`-algebra homomorphism `C* →ₐ[K] D*` for a subcoalgebra `D`. -/
noncomputable def dualRestrictAlgHom (D : Subcoalgebra K C) :
    TauCeti.ConvolutionDual K C →ₐ[K] TauCeti.ConvolutionDual K D :=
  (PaperLib.Subcoalgebra.subtypeCoalgHom D).convPrecomp

/-- Definitional formula for `TauCeti.Subcoalgebra.dualRestrictAlgHom`. -/
theorem dualRestrictAlgHom_def (D : Subcoalgebra K C) :
    D.dualRestrictAlgHom = (PaperLib.Subcoalgebra.subtypeCoalgHom D).convPrecomp := (rfl)

@[simp, grind =] theorem dualRestrictAlgHom_apply (D : Subcoalgebra K C)
    (f : TauCeti.ConvolutionDual K C) (d : D) :
    (D.dualRestrictAlgHom f).ofConv d = f.ofConv d := by
  change f.ofConv (PaperLib.Subcoalgebra.subtypeCoalgHom D d) = f.ofConv d
  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]

/-- Over a field `K`, the dual restriction algebra homomorphism `C* →ₐ[K] D*` is surjective. -/
theorem dualRestrictAlgHom_surjective (D : Subcoalgebra K C) :
    Function.Surjective D.dualRestrictAlgHom := fun g ↦ by
  obtain ⟨f, hf⟩ := Subspace.dualRestrict_surjective (W := D.toSubmodule)
    (g.ofConv ∘ₗ (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D).toLinearMap)
  refine ⟨WithConv.toConv f, WithConv.ext <| LinearMap.ext fun d ↦ ?_⟩
  rw [dualRestrictAlgHom_apply, WithConv.ofConv_toConv]
  have hd : PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D ⟨d.val, d.property⟩ = d :=
    Subtype.ext (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def D ⟨d.val, d.property⟩)
  simpa only [Submodule.dualRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hd]
    using LinearMap.congr_fun hf ⟨d.val, d.property⟩

/-- The ring kernel of `D.dualRestrictAlgHom : C* →ₐ[K] D*` equals `D.convAnnihilatorIdeal`. -/
theorem ker_dualRestrictAlgHom (D : Subcoalgebra K C) :
    RingHom.ker D.dualRestrictAlgHom.toRingHom = D.convAnnihilatorIdeal := by
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    mem_convAnnihilatorIdeal]
  refine ⟨fun hf c hc ↦ ?_, fun hf ↦ WithConv.ext <| LinearMap.ext fun d ↦ ?_⟩
  · simpa only [dualRestrictAlgHom_apply, WithConv.ofConv_zero, LinearMap.zero_apply] using
      DFunLike.congr_fun (congrArg WithConv.ofConv hf) ⟨c, hc⟩
  · rw [dualRestrictAlgHom_apply, WithConv.ofConv_zero, LinearMap.zero_apply]; exact hf d.val
      d.property

/-- Canonical `K`-algebra isomorphism `(C* ⧸ D^⊥) ≃ₐ[K] D*` for any subcoalgebra `D`. -/
noncomputable def quotientConvAnnihilatorAlgEquiv (D : Subcoalgebra K C) :
    (TauCeti.ConvolutionDual K C ⧸ D.convAnnihilatorIdeal) ≃ₐ[K] TauCeti.ConvolutionDual K D :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ D.convAnnihilatorIdeal D.dualRestrictAlgHom fun f hf ↦ by
      rw [← D.ker_dualRestrictAlgHom, RingHom.mem_ker] at hf; exact hf)
    ⟨fun x y hxy ↦ by
       obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
       obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
       rw [Ideal.Quotient.eq, ← D.ker_dualRestrictAlgHom, RingHom.mem_ker,
         AlgHom.toRingHom_eq_coe, map_sub]
       exact sub_eq_zero.mpr hxy,
     fun g ↦ by
       obtain ⟨f, rfl⟩ := D.dualRestrictAlgHom_surjective g
       exact ⟨Ideal.Quotient.mk D.convAnnihilatorIdeal f, rfl⟩⟩

@[simp, grind =] theorem quotientConvAnnihilatorAlgEquiv_mk (D : Subcoalgebra K C)
    (f : TauCeti.ConvolutionDual K C) (d : D) :
    (D.quotientConvAnnihilatorAlgEquiv (Ideal.Quotient.mk D.convAnnihilatorIdeal f)).ofConv d =
      f.ofConv d :=
  D.dualRestrictAlgHom_apply f d

end TauCeti.Subcoalgebra

namespace Coalgebra

universe u v

/-- A `K`-subspace `X` contained in a subcoalgebra `D` is a left coideal of `C` if and only if
its transported copy inside `D` is a left coideal of `D`. -/
theorem isLeftCoideal_subcoalgebra_iff {K : Type u} {C : Type v} [Field K] [AddCommGroup C]
    [Module K C] [Coalgebra K C] (D : TauCeti.Subcoalgebra K C) {X : Submodule K C}
    (hX : X ≤ D.toSubmodule) :
    IsLeftCoideal K X ↔
      IsLeftCoideal K
        ((X.comap D.toSubmodule.subtype).map
          (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D).toLinearMap) := by
  let j := PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D
  have hjcoe : ∀ w : D.toSubmodule, (j.toLinearMap w : C) = w.val :=
    PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def D
  rw [isLeftCoideal_iff_forall_mul_mem_convAnnihilator,
    isLeftCoideal_iff_forall_mul_mem_convAnnihilator]
  refine ⟨fun hL a ha g ↦ ?_, fun hL a ha g ↦ ?_⟩
  · obtain ⟨a', rfl⟩ := D.dualRestrictAlgHom_surjective a
    obtain ⟨g', rfl⟩ := D.dualRestrictAlgHom_surjective g
    rw [← map_mul]; rw [mem_convAnnihilator] at ha ⊢; rintro _ ⟨w, hw, rfl⟩
    rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, hjcoe]
    exact (mem_convAnnihilator.mp <| hL a' (mem_convAnnihilator.mpr fun x hx ↦ by
      have hmem : j.toLinearMap ⟨x, hX hx⟩ ∈ (X.comap D.toSubmodule.subtype).map j.toLinearMap :=
        ⟨⟨x, hX hx⟩, hx, rfl⟩
      simpa only [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, hjcoe] using ha _ hmem) g') w.val
          hw
  · rw [mem_convAnnihilator] at ha ⊢; intro x hx
    have ha' : D.dualRestrictAlgHom a ∈ convAnnihilator (R := K)
        (((X.comap D.toSubmodule.subtype).map j.toLinearMap : Submodule K D) : Set D) := by
      rw [mem_convAnnihilator]; rintro _ ⟨w, hw, rfl⟩
      rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, hjcoe]; exact ha w.val hw
    have hmul := hL _ ha' (D.dualRestrictAlgHom g)
    rw [← map_mul, mem_convAnnihilator] at hmul
    have hmem : j.toLinearMap ⟨x, hX hx⟩ ∈ (X.comap D.toSubmodule.subtype).map j.toLinearMap :=
      ⟨⟨x, hX hx⟩, hx, rfl⟩
    simpa only [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply, hjcoe] using hmul _ hmem

/-! ### 6. Non-vacuity witnesses -/

/-- Positive `[Nontrivial]` witness: over `ℚ`, `⊤` is a left coideal and
`dualAlgEquivLeftComodEnd ℚ ℚ` acts by multiplication by `f(1)`. -/
theorem isLeftCoideal_top_rat_and_dualAlgEquiv :
    IsLeftCoideal ℚ (⊤ : Submodule ℚ ℚ) ∧
      ∀ (f : TauCeti.ConvolutionDual ℚ ℚ) (q : ℚ),
        dualAlgEquivLeftComodEnd ℚ ℚ f q = f.ofConv 1 * q := by
  refine ⟨isLeftCoideal_top ℚ, fun f q ↦ ?_⟩
  rw [dualAlgEquivLeftComodEnd_apply, leftComodEndOfDual_apply, CommSemiring.comul_apply,
    LinearMap.tensorComponent_tmul, smul_eq_mul, mul_one]
  simpa only [smul_eq_mul, mul_one, mul_comm] using map_smul f.ofConv q (1 : ℚ)

/-- Positive and negative `[Nontrivial]` witness on `Fin 2 →₀ ℚ`: `span {δ₀}` is a left coideal,
whereas the diagonal `span {δ₀ + δ₁}` is not a left coideal. -/
theorem exists_isLeftCoideal_and_not_isLeftCoideal_finsupp_rat :
    ∃ (X Y : Submodule ℚ (Fin 2 →₀ ℚ)), IsLeftCoideal ℚ X ∧ ¬ IsLeftCoideal ℚ Y := by
  let v : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 1
  refine ⟨Submodule.span ℚ {Finsupp.single (0 : Fin 2) (1 : ℚ)}, Submodule.span ℚ {v}, ?_, ?_⟩
  · intro x hx; rw [Submodule.mem_span_singleton] at hx; obtain ⟨r, rfl⟩ := hx
    exact ⟨Finsupp.single (0 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ]
      ⟨r • Finsupp.single (0 : Fin 2) (1 : ℚ),
        Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩, by simp [Finsupp.comul_single]⟩
  · intro hY
    have hmem := (mem_range_lTensor_subtype_iff (Submodule.span ℚ {v}) (Coalgebra.comul v)).mp
      (hY (Submodule.subset_span rfl)) (FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (0 : Fin 2))
    have heval : _root_.TensorProduct.lid ℚ (Fin 2 →₀ ℚ)
        ((FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (0 : Fin 2)).rTensor (Fin 2 →₀ ℚ)
          (Coalgebra.comul v)) =
        Finsupp.single (0 : Fin 2) (1 : ℚ) := by simp [v, Finsupp.comul_single]
    rw [heval, Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
    have h0 := congrArg (fun f : Fin 2 →₀ ℚ ↦ f 0) hr
    have h1 := congrArg (fun f : Fin 2 →₀ ℚ ↦ f 1) hr
    simp [v] at h0 h1; linarith

/-- Positive and negative `[Nontrivial]` witness on `Fin 2 →₀ ℚ`: `span {δ₀}` is a right coideal,
whereas the diagonal `span {δ₀ + δ₁}` is not a right coideal. -/
theorem exists_isRightCoideal_and_not_isRightCoideal_finsupp_rat :
    ∃ (X Y : Submodule ℚ (Fin 2 →₀ ℚ)), IsRightCoideal ℚ X ∧ ¬ IsRightCoideal ℚ Y := by
  let v : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 1
  refine ⟨Submodule.span ℚ {Finsupp.single (0 : Fin 2) (1 : ℚ)}, Submodule.span ℚ {v}, ?_, ?_⟩
  · intro x hx; rw [Submodule.mem_span_singleton] at hx; obtain ⟨r, rfl⟩ := hx
    exact ⟨⟨Finsupp.single (0 : Fin 2) (1 : ℚ), Submodule.subset_span rfl⟩ ⊗ₜ[ℚ]
      (r • Finsupp.single (0 : Fin 2) (1 : ℚ)), by simp [Finsupp.comul_single]⟩
  · intro hY
    have hmem := (mem_range_rTensor_subtype_iff (Submodule.span ℚ {v}) (Coalgebra.comul v)).mp
      (hY (Submodule.subset_span rfl)) (FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (0 : Fin 2))
    have heval : LinearMap.tensorComponent (FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (0 : Fin 2))
        (Coalgebra.comul v) =
        Finsupp.single (0 : Fin 2) (1 : ℚ) := by
      simp [v, Finsupp.comul_single, LinearMap.tensorComponent_tmul]
    rw [heval, Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
    have h0 := congrArg (fun f : Fin 2 →₀ ℚ ↦ f 0) hr
    have h1 := congrArg (fun f : Fin 2 →₀ ℚ ↦ f 1) hr
    simp [v] at h0 h1; linarith

end Coalgebra
