module

public import PaperLib.Algebra.Coalgebra.Cotensor.Basic

/-!
# Three-Fold Associativity of the Cotensor Product

This module constructs the canonical associativity equivalence
`(U □_C V) □_C W ≃ₗ[K] U □_C (V □_C W)` for bicomodules over a coalgebra `C` over a field `K`,
and proves its left and right bicomodule equivariance.

## Main declarations

- `Coalgebra.cotensorAssoc`: canonical `K`-linear equivalence
  `(U □_C V) □_C W ≃ₗ[K] U □_C (V □_C W)` on `Coalgebra.cotensorProduct`.
- `Coalgebra.cotensorAssoc_apply`, `Coalgebra.cotensorAssoc_symm_apply`,
  `Coalgebra.cotensorAssoc_def`: characteristic underlying tensor equations and definitional
  characterization of `Coalgebra.cotensorAssoc`.
- `Coalgebra.cotensorAssoc_lcoact`, `Coalgebra.cotensorAssoc_coact`: left `L`-comodule and right
  `L'`-comodule equivariance of `Coalgebra.cotensorAssoc`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w x y

section TensorHelpers

private lemma rTensor_injective_of_injective {K A B M : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommMonoid M] [Module K M] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.rTensor M) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine Function.LeftInverse.injective (g := g.rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg, LinearMap.rTensor_id,
    LinearMap.id_apply]

private lemma lTensor_injective_of_injective {K A B M : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommMonoid M] [Module K M] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.lTensor M) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine Function.LeftInverse.injective (g := g.lTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id,
    LinearMap.id_apply]

variable {R : Type*} [CommSemiring R]

private lemma lTensor_rTensor_assoc (A B C : Type*) {D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : B →ₗ[R] D) :
    (f.rTensor C).lTensor A ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R A D C).toLinearMap ∘ₗ (f.lTensor A).rTensor C :=
  _root_.TensorProduct.map_map_comp_assoc_eq
    (LinearMap.id : A →ₗ[R] A) f (LinearMap.id : C →ₗ[R] C)

private lemma lTensor_lTensor_assoc (A B : Type*) {C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : C →ₗ[R] D) :
    (f.lTensor B).lTensor A ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R A B D).toLinearMap ∘ₗ f.lTensor (A ⊗[R] B) := by
  simpa only [LinearMap.lTensor_def, _root_.TensorProduct.map_id] using
    _root_.TensorProduct.map_map_comp_assoc_eq
      (LinearMap.id : A →ₗ[R] A) (LinearMap.id : B →ₗ[R] B) f

private lemma rTensor_rTensor_assoc_symm (B C : Type*) {A D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : A →ₗ[R] D) :
    (f.rTensor B).rTensor C ∘ₗ (_root_.TensorProduct.assoc R A B C).symm.toLinearMap =
      (_root_.TensorProduct.assoc R D B C).symm.toLinearMap ∘ₗ f.rTensor (B ⊗[R] C) := by
  simpa only [LinearMap.rTensor_def, _root_.TensorProduct.map_id] using
    _root_.TensorProduct.map_map_comp_assoc_symm_eq
      f (LinearMap.id : B →ₗ[R] B) (LinearMap.id : C →ₗ[R] C)

private lemma rTensor_lTensor_assoc_symm (A B C : Type*) {D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : B →ₗ[R] D) :
    (f.lTensor A).rTensor C ∘ₗ (_root_.TensorProduct.assoc R A B C).symm.toLinearMap =
      (_root_.TensorProduct.assoc R A D C).symm.toLinearMap ∘ₗ (f.rTensor C).lTensor A :=
  _root_.TensorProduct.map_map_comp_assoc_symm_eq
    (LinearMap.id : A →ₗ[R] A) f (LinearMap.id : C →ₗ[R] C)

private lemma lTensor_tensor_assoc_symm (A B : Type*) {C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : C →ₗ[R] D) :
    f.lTensor (A ⊗[R] B) ∘ₗ (_root_.TensorProduct.assoc R A B C).symm.toLinearMap =
      (_root_.TensorProduct.assoc R A B D).symm.toLinearMap ∘ₗ (f.lTensor B).lTensor A := by
  simpa only [LinearMap.lTensor_def, _root_.TensorProduct.map_id] using
    _root_.TensorProduct.map_map_comp_assoc_symm_eq
      (LinearMap.id : A →ₗ[R] A) (LinearMap.id : B →ₗ[R] B) f

private lemma assoc_pentagon_middle_lcoact (U V C W : Type*)
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    [AddCommMonoid C] [Module R C] [AddCommMonoid W] [Module R W]
    (g : W →ₗ[R] C ⊗[R] W) :
    (_root_.TensorProduct.assoc R U (V ⊗[R] C) W).toLinearMap ∘ₗ
        (_root_.TensorProduct.assoc R U V C).toLinearMap.rTensor W ∘ₗ
        (_root_.TensorProduct.assoc R (U ⊗[R] V) C W).symm.toLinearMap ∘ₗ
        g.lTensor (U ⊗[R] V) =
      ((_root_.TensorProduct.assoc R V C W).symm.toLinearMap ∘ₗ g.lTensor V).lTensor U ∘ₗ
        (_root_.TensorProduct.assoc R U V W).toLinearMap :=
  _root_.TensorProduct.ext_threefold fun u v w ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul]
    induction g w using _root_.TensorProduct.inductionOn with
    | tmul c w' => rfl
    | add a b ha hb => simp only [_root_.TensorProduct.tmul_add, map_add, ha, hb]

private lemma assoc_pentagon_forward_R (U C V W : Type*)
    [AddCommMonoid U] [Module R U] [AddCommMonoid C] [Module R C]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (g : V →ₗ[R] C ⊗[R] V) :
    (_root_.TensorProduct.assoc R (U ⊗[R] C) V W).toLinearMap ∘ₗ
        ((_root_.TensorProduct.assoc R U C V).symm.toLinearMap ∘ₗ g.lTensor U).rTensor W =
      (_root_.TensorProduct.assoc R U C (V ⊗[R] W)).symm.toLinearMap ∘ₗ
        (((_root_.TensorProduct.assoc R C V W).toLinearMap ∘ₗ g.rTensor W).lTensor U) ∘ₗ
        (_root_.TensorProduct.assoc R U V W).toLinearMap :=
  _root_.TensorProduct.ext_threefold fun u v w ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, _root_.TensorProduct.assoc_tmul]
    induction g v using _root_.TensorProduct.inductionOn with
    | tmul c v' => rfl
    | add a b ha hb => simp only [_root_.TensorProduct.tmul_add,
        _root_.TensorProduct.add_tmul, map_add, ha, hb]

private lemma assoc_pentagon_backward_lcoact (U C V W : Type*)
    [AddCommMonoid U] [Module R U] [AddCommMonoid C] [Module R C]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (g : V →ₗ[R] C ⊗[R] V) :
    (_root_.TensorProduct.assoc R (U ⊗[R] C) V W).symm.toLinearMap ∘ₗ
        (_root_.TensorProduct.assoc R U C (V ⊗[R] W)).symm.toLinearMap ∘ₗ
        ((_root_.TensorProduct.assoc R C V W).toLinearMap ∘ₗ g.rTensor W).lTensor U =
      ((_root_.TensorProduct.assoc R U C V).symm.toLinearMap ∘ₗ g.lTensor U).rTensor W ∘ₗ
        (_root_.TensorProduct.assoc R U V W).symm.toLinearMap :=
  _root_.TensorProduct.ext_threefold' fun u v w ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    induction g v using _root_.TensorProduct.inductionOn with
    | tmul c v' => rfl
    | add a b ha hb => simp only [_root_.TensorProduct.tmul_add,
        _root_.TensorProduct.add_tmul, map_add, ha, hb]

private lemma assoc_pentagon_backward_R (U V C W : Type*)
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    [AddCommMonoid C] [Module R C] [AddCommMonoid W] [Module R W]
    (g : W →ₗ[R] C ⊗[R] W) :
    (_root_.TensorProduct.assoc R U V C).symm.toLinearMap.rTensor W ∘ₗ
        (_root_.TensorProduct.assoc R U (V ⊗[R] C) W).symm.toLinearMap ∘ₗ
        ((_root_.TensorProduct.assoc R V C W).symm.toLinearMap ∘ₗ g.lTensor V).lTensor U =
      (_root_.TensorProduct.assoc R (U ⊗[R] V) C W).symm.toLinearMap ∘ₗ
        g.lTensor (U ⊗[R] V) ∘ₗ (_root_.TensorProduct.assoc R U V W).symm.toLinearMap :=
  _root_.TensorProduct.ext_threefold' fun u v w ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul]
    induction g w using _root_.TensorProduct.inductionOn with
    | tmul c w' => rfl
    | add a b ha hb => simp only [_root_.TensorProduct.tmul_add, map_add, ha, hb]

private lemma assoc_pentagon_left_coact (L A B C : Type*) [AddCommMonoid L] [Module R L]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    (f : A →ₗ[R] L ⊗[R] A) :
    (_root_.TensorProduct.assoc R A B C).toLinearMap.lTensor L ∘ₗ
        (_root_.TensorProduct.assoc R L (A ⊗[R] B) C).toLinearMap ∘ₗ
        ((_root_.TensorProduct.assoc R L A B).toLinearMap ∘ₗ f.rTensor B).rTensor C =
      (_root_.TensorProduct.assoc R L A (B ⊗[R] C)).toLinearMap ∘ₗ
        f.rTensor (B ⊗[R] C) ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap :=
  _root_.TensorProduct.ext_threefold fun a b c ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      _root_.TensorProduct.assoc_tmul]
    induction f a using _root_.TensorProduct.inductionOn with
    | tmul l a' => rfl
    | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]

private lemma assoc_pentagon_right_coact (L' A B C : Type*) [AddCommMonoid L'] [Module R L']
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
    (g : C →ₗ[R] C ⊗[R] L') :
    (_root_.TensorProduct.assoc R A B C).toLinearMap.rTensor L' ∘ₗ
        (_root_.TensorProduct.assoc R (A ⊗[R] B) C L').symm.toLinearMap ∘ₗ
        g.lTensor (A ⊗[R] B) =
      (_root_.TensorProduct.assoc R A (B ⊗[R] C) L').symm.toLinearMap ∘ₗ
        (((_root_.TensorProduct.assoc R B C L').symm.toLinearMap ∘ₗ g.lTensor B).lTensor A) ∘ₗ
        (_root_.TensorProduct.assoc R A B C).toLinearMap :=
  _root_.TensorProduct.ext_threefold fun a b c ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
      _root_.TensorProduct.assoc_tmul]
    induction g c using _root_.TensorProduct.inductionOn with
    | tmul c' l' => rfl
    | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]

end TensorHelpers

private def cotensorDiff (K : Type u) (C : Type v) (V : Type x) (W : Type y)
    [CommRing K] [AddCommMonoid C] [Module K C] [Coalgebra K C]
    [AddCommGroup V] [Module K V] [TauCeti.Comodule K C V]
    [AddCommGroup W] [Module K W] [LeftComodule K C W] :
    V ⊗[K] W →ₗ[K] (V ⊗[K] C) ⊗[K] W :=
  (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W -
    (_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
      (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V

private lemma exact_subtype_cotensorDiff {K : Type u} {C : Type v} {V : Type x} {W : Type y}
    [CommRing K] [AddCommMonoid C] [Module K C] [Coalgebra K C]
    [AddCommGroup V] [Module K V] [TauCeti.Comodule K C V]
    [AddCommGroup W] [Module K W] [LeftComodule K C W] :
    Function.Exact (cotensorProduct K C V W).subtype (cotensorDiff K C V W) := by
  intro z
  rw [Set.mem_range, Subtype.exists]
  refine ⟨fun hz ↦ ⟨z, mem_cotensorProduct_iff.mpr (sub_eq_zero.mp hz), rfl⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact sub_eq_zero.mpr (mem_cotensorProduct_iff.mp hw)

/-! ### Three-fold associativity `cotensorAssoc` and bicomodule equivariance -/

section CotensorAssoc

variable (K : Type u) (C : Type v) (U : Type w) (V : Type x) (W : Type y)
  [Field K] [AddCommMonoid C] [Module K C] [Coalgebra K C]
  [AddCommGroup U] [Module K U] [TauCeti.Comodule K C U]
  [AddCommGroup V] [Module K V] [LeftComodule K C V] [TauCeti.Comodule K C V]
  [Bicomodule K C C V]
  [AddCommGroup W] [Module K W] [LeftComodule K C W]

private lemma cotensorAssoc_forward_mem_range
    (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    _root_.TensorProduct.assoc K U V W ((cotensorProduct K C U V).subtype.rTensor W x.val) ∈
      LinearMap.range ((cotensorProduct K C V W).subtype.lTensor U) := by
  have hex := Module.Flat.lTensor_exact U
    (exact_subtype_cotensorDiff (K := K) (C := C) (V := V) (W := W))
  rw [LinearMap.exact_iff] at hex
  rw [← hex, LinearMap.mem_ker]
  let ι₁ := (cotensorProduct K C U V).subtype
  let t : (U ⊗[K] V) ⊗[K] W := ι₁.rTensor W x.val
  have hx' := congrArg ((ι₁.rTensor C).rTensor W) (mem_cotensorProduct_iff.mp x.property)
  have hco :
      ι₁.rTensor C ∘ₗ TauCeti.Comodule.coact (R := K) (C := C) (M := cotensorProduct K C U V) =
        (_root_.TensorProduct.assoc K U V C).symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U ∘ₗ ι₁ :=
    LinearMap.ext coe_coact_cotensorProduct
  have hL1 := LinearMap.congr_fun (congrArg (fun f ↦ f.rTensor W) hco) x.val
  simp only [LinearMap.rTensor_comp, LinearMap.comp_apply] at hL1
  have hmR1 :
      (ι₁.rTensor C).rTensor W ∘ₗ
          (_root_.TensorProduct.assoc K (cotensorProduct K C U V) C W).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor
            (cotensorProduct K C U V) =
        (_root_.TensorProduct.assoc K (U ⊗[K] V) C W).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor (U ⊗[K] V) ∘ₗ
          ι₁.rTensor W := by
    rw [← LinearMap.comp_assoc, rTensor_rTensor_assoc_symm, LinearMap.comp_assoc,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  have hR1 := LinearMap.congr_fun hmR1 x.val
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hR1
  rw [hL1, hR1] at hx'
  let Φ : ((U ⊗[K] V) ⊗[K] C) ⊗[K] W ≃ₗ[K] U ⊗[K] ((V ⊗[K] C) ⊗[K] W) :=
    (_root_.TensorProduct.assoc K U V C).rTensor W ≪≫ₗ
      _root_.TensorProduct.assoc K U (V ⊗[K] C) W
  have hPhi :
      Φ.toLinearMap =
        (_root_.TensorProduct.assoc K U (V ⊗[K] C) W).toLinearMap ∘ₗ
          (_root_.TensorProduct.assoc K U V C).toLinearMap.rTensor W := by
    rw [LinearEquiv.coe_trans, LinearEquiv.coe_rTensor]
  have hmL2 :
      Φ.toLinearMap ∘ₗ
          (((_root_.TensorProduct.assoc K U V C).symm.toLinearMap ∘ₗ
            (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U).rTensor W) =
        ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W).lTensor U ∘ₗ
          (_root_.TensorProduct.assoc K U V W).toLinearMap := by
    have hstep :
        (_root_.TensorProduct.assoc K U V C).toLinearMap.rTensor W ∘ₗ
            ((_root_.TensorProduct.assoc K U V C).symm.toLinearMap ∘ₗ
              (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U).rTensor W =
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U).rTensor W := by
      rw [LinearMap.rTensor_comp, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
      have hid :
          (_root_.TensorProduct.assoc K U V C).toLinearMap ∘ₗ
              (_root_.TensorProduct.assoc K U V C).symm.toLinearMap =
            LinearMap.id :=
        LinearMap.ext (_root_.TensorProduct.assoc K U V C).apply_symm_apply
      rw [hid, LinearMap.rTensor_id, LinearMap.id_comp]
    rw [hPhi, LinearMap.comp_assoc, hstep, lTensor_rTensor_assoc]
  have hL2 := LinearMap.congr_fun hmL2 t
  have hmR2 :
      Φ.toLinearMap ∘ₗ
          (_root_.TensorProduct.assoc K (U ⊗[K] V) C W).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor (U ⊗[K] V) =
        (((_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V).lTensor U) ∘ₗ
          (_root_.TensorProduct.assoc K U V W).toLinearMap := by
    rw [hPhi, LinearMap.comp_assoc]
    exact assoc_pentagon_middle_lcoact (R := K) U V C W
      (LeftComodule.lcoact (R := K) (C := C) (M := W))
  have hR2 := LinearMap.congr_fun hmR2 t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hL2 hR2
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at hx'
  rw [cotensorDiff, LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, ← hL2, ← hR2]
  exact congrArg Φ hx'

private noncomputable def cotensorAssocForwardAux
    (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    U ⊗[K] cotensorProduct K C V W :=
  (LinearEquiv.ofInjective ((cotensorProduct K C V W).subtype.lTensor U)
    (lTensor_injective_of_injective _ Subtype.val_injective)).symm
    ⟨_root_.TensorProduct.assoc K U V W ((cotensorProduct K C U V).subtype.rTensor W x.val),
      cotensorAssoc_forward_mem_range K C U V W x⟩

private lemma lTensor_cotensorAssocForwardAux
    (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    (cotensorProduct K C V W).subtype.lTensor U (cotensorAssocForwardAux K C U V W x) =
      _root_.TensorProduct.assoc K U V W ((cotensorProduct K C U V).subtype.rTensor W x.val) :=
  LinearEquiv.ofInjective_symm_apply
    ((cotensorProduct K C V W).subtype.lTensor U)
    ⟨_root_.TensorProduct.assoc K U V W ((cotensorProduct K C U V).subtype.rTensor W x.val),
      cotensorAssoc_forward_mem_range K C U V W x⟩

private lemma cotensorAssocForwardAux_mem
    (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    cotensorAssocForwardAux K C U V W x ∈
      cotensorProduct K C U (cotensorProduct K C V W) := by
  rw [mem_cotensorProduct_iff]
  let ι₁ := (cotensorProduct K C U V).subtype
  let ι₂ := (cotensorProduct K C V W).subtype
  apply lTensor_injective_of_injective ι₂ Subtype.val_injective
  have hL :
      (ι₂.lTensor (U ⊗[K] C))
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := U)).rTensor
            (cotensorProduct K C V W) (cotensorAssocForwardAux K C U V W x)) =
        (TauCeti.Comodule.coact (R := K) (C := C) (M := U)).rTensor (V ⊗[K] W)
          (_root_.TensorProduct.assoc K U V W (ι₁.rTensor W x.val)) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, lTensor_cotensorAssocForwardAux]
  have hcomp :
      ι₂.lTensor C ∘ₗ
          LeftComodule.lcoact (R := K) (C := C) (M := cotensorProduct K C V W) =
        ((_root_.TensorProduct.assoc K C V W).toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := V)).rTensor W) ∘ₗ ι₂ :=
    LinearMap.ext coe_lcoact_cotensorProduct
  have hR :
      (ι₂.lTensor (U ⊗[K] C))
          ((_root_.TensorProduct.assoc K U C (cotensorProduct K C V W)).symm
            ((LeftComodule.lcoact (R := K) (C := C) (M := cotensorProduct K C V W)).lTensor U
              (cotensorAssocForwardAux K C U V W x))) =
        (_root_.TensorProduct.assoc K U C (V ⊗[K] W)).symm
          (((_root_.TensorProduct.assoc K C V W).toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := V)).rTensor W).lTensor U
            (_root_.TensorProduct.assoc K U V W (ι₁.rTensor W x.val))) := by
    have hm :
        ι₂.lTensor (U ⊗[K] C) ∘ₗ
            (_root_.TensorProduct.assoc K U C (cotensorProduct K C V W)).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := cotensorProduct K C V W)).lTensor U =
          (_root_.TensorProduct.assoc K U C (V ⊗[K] W)).symm.toLinearMap ∘ₗ
            (((_root_.TensorProduct.assoc K C V W).toLinearMap ∘ₗ
              (LeftComodule.lcoact (R := K) (C := C) (M := V)).rTensor W).lTensor U) ∘ₗ
            ι₂.lTensor U := by
      rw [← LinearMap.comp_assoc, lTensor_tensor_assoc_symm U C ι₂, LinearMap.comp_assoc,
        ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_comp]
    have hmz := LinearMap.congr_fun hm (cotensorAssocForwardAux K C U V W x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmz
    rw [hmz, lTensor_cotensorAssocForwardAux]
  rw [hL, hR]
  let t : (U ⊗[K] V) ⊗[K] W := ι₁.rTensor W x.val
  have hdiff :
      ((TauCeti.Comodule.coact (R := K) (C := C) (M := U)).rTensor V -
          (_root_.TensorProduct.assoc K U C V).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := V)).lTensor U) ∘ₗ ι₁ = 0 :=
    LinearMap.ext fun z ↦ sub_eq_zero.mpr (mem_cotensorProduct_iff.mp z.property)
  have ht := LinearMap.congr_fun (congrArg (fun f ↦ f.rTensor W) hdiff) x.val
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.rTensor_sub,
    LinearMap.sub_apply, LinearMap.rTensor_zero, LinearMap.zero_apply, sub_eq_zero] at ht
  let Ψ := _root_.TensorProduct.assoc K (U ⊗[K] C) V W
  have hmL2 := LinearMap.congr_fun (congrArg (fun f ↦ Ψ.toLinearMap ∘ₗ f)
    (rTensor_rTensor_assoc_symm (R := K) V W
      (TauCeti.Comodule.coact (R := K) (C := C) (M := U))))
    ((_root_.TensorProduct.assoc K U V W) t)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, Ψ] at hmL2
  have hmR2 := LinearMap.congr_fun
    (assoc_pentagon_forward_R (R := K) U C V W
      (LeftComodule.lcoact (R := K) (C := C) (M := V))) t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmR2
  rw [← hmL2, ← hmR2]
  exact congrArg Ψ ht

private lemma cotensorAssoc_backward_mem_range
    (y : cotensorProduct K C U (cotensorProduct K C V W)) :
    (_root_.TensorProduct.assoc K U V W).symm ((cotensorProduct K C V W).subtype.lTensor U y.val) ∈
      LinearMap.range ((cotensorProduct K C U V).subtype.rTensor W) := by
  have hex := Module.Flat.rTensor_exact W
    (exact_subtype_cotensorDiff (K := K) (C := C) (V := U) (W := V))
  rw [LinearMap.exact_iff] at hex
  rw [← hex, LinearMap.mem_ker]
  let ι₂ := (cotensorProduct K C V W).subtype
  let s : U ⊗[K] (V ⊗[K] W) := ι₂.lTensor U y.val
  have hy' := congrArg (ι₂.lTensor (U ⊗[K] C)) (mem_cotensorProduct_iff.mp y.property)
  have hmL1 :
      ι₂.lTensor (U ⊗[K] C) ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := C) (M := U)).rTensor
            (cotensorProduct K C V W) =
        (TauCeti.Comodule.coact (R := K) (C := C) (M := U)).rTensor (V ⊗[K] W) ∘ₗ
          ι₂.lTensor U := by
    rw [LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  have hL1 := LinearMap.congr_fun hmL1 y.val
  simp only [LinearMap.comp_apply] at hL1
  have hco :
      ι₂.lTensor C ∘ₗ LeftComodule.lcoact (R := K) (C := C) (M := cotensorProduct K C V W) =
        ((_root_.TensorProduct.assoc K C V W).toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := V)).rTensor W) ∘ₗ ι₂ :=
    LinearMap.ext coe_lcoact_cotensorProduct
  have hmR1 :
      (ι₂.lTensor (U ⊗[K] C) ∘ₗ
          (_root_.TensorProduct.assoc K U C (cotensorProduct K C V W)).symm.toLinearMap) ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := cotensorProduct K C V W)).lTensor U =
        (_root_.TensorProduct.assoc K U C (V ⊗[K] W)).symm.toLinearMap ∘ₗ
          (((_root_.TensorProduct.assoc K C V W).toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := V)).rTensor W).lTensor U) ∘ₗ
          ι₂.lTensor U := by
    rw [lTensor_tensor_assoc_symm U C ι₂, LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hco,
      LinearMap.lTensor_comp]
  have hR1 := LinearMap.congr_fun hmR1 y.val
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hR1
  rw [hL1, hR1] at hy'
  let Φ : (U ⊗[K] C) ⊗[K] (V ⊗[K] W) ≃ₗ[K] ((U ⊗[K] C) ⊗[K] V) ⊗[K] W :=
    (_root_.TensorProduct.assoc K (U ⊗[K] C) V W).symm
  have hL2 := (LinearMap.congr_fun
    (rTensor_rTensor_assoc_symm (R := K) V W
      (TauCeti.Comodule.coact (R := K) (C := C) (M := U))) s).symm
  have hR2 := LinearMap.congr_fun
    (assoc_pentagon_backward_lcoact (R := K) U C V W
      (LeftComodule.lcoact (R := K) (C := C) (M := V))) s
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hL2 hR2
  rw [cotensorDiff, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero, ← hL2, ← hR2]
  exact congrArg Φ hy'

private noncomputable def cotensorAssocBackwardAux
    (y : cotensorProduct K C U (cotensorProduct K C V W)) :
    cotensorProduct K C U V ⊗[K] W :=
  (LinearEquiv.ofInjective ((cotensorProduct K C U V).subtype.rTensor W)
    (rTensor_injective_of_injective (M := W) _ Subtype.val_injective)).symm
    ⟨(_root_.TensorProduct.assoc K U V W).symm ((cotensorProduct K C V W).subtype.lTensor U y.val),
      cotensorAssoc_backward_mem_range K C U V W y⟩

private lemma rTensor_cotensorAssocBackwardAux
    (y : cotensorProduct K C U (cotensorProduct K C V W)) :
    (cotensorProduct K C U V).subtype.rTensor W (cotensorAssocBackwardAux K C U V W y) =
      (_root_.TensorProduct.assoc K U V W).symm
        ((cotensorProduct K C V W).subtype.lTensor U y.val) :=
  LinearEquiv.ofInjective_symm_apply
    ((cotensorProduct K C U V).subtype.rTensor W)
    ⟨(_root_.TensorProduct.assoc K U V W).symm ((cotensorProduct K C V W).subtype.lTensor U y.val),
      cotensorAssoc_backward_mem_range K C U V W y⟩

private lemma cotensorAssocBackwardAux_mem
    (y : cotensorProduct K C U (cotensorProduct K C V W)) :
    cotensorAssocBackwardAux K C U V W y ∈
      cotensorProduct K C (cotensorProduct K C U V) W := by
  rw [mem_cotensorProduct_iff]
  let ι₁ := (cotensorProduct K C U V).subtype
  let ι₂ := (cotensorProduct K C V W).subtype
  apply rTensor_injective_of_injective (M := W) (ι₁.rTensor C)
    (rTensor_injective_of_injective (M := C) ι₁ Subtype.val_injective)
  have hco :
      ι₁.rTensor C ∘ₗ TauCeti.Comodule.coact (R := K) (C := C) (M := cotensorProduct K C U V) =
        (_root_.TensorProduct.assoc K U V C).symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U ∘ₗ ι₁ :=
    LinearMap.ext coe_coact_cotensorProduct
  have hL :
      ((ι₁.rTensor C).rTensor W)
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := cotensorProduct K C U V)).rTensor W
            (cotensorAssocBackwardAux K C U V W y)) =
        ((_root_.TensorProduct.assoc K U V C).symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U).rTensor W
          ((_root_.TensorProduct.assoc K U V W).symm (ι₂.lTensor U y.val)) := by
    have hm := LinearMap.congr_fun (congrArg (fun f ↦ f.rTensor W) hco)
      (cotensorAssocBackwardAux K C U V W y)
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply] at hm
    rw [hm, rTensor_cotensorAssocBackwardAux, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hR :
      ((ι₁.rTensor C).rTensor W)
          ((_root_.TensorProduct.assoc K (cotensorProduct K C U V) C W).symm
            ((LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor
              (cotensorProduct K C U V) (cotensorAssocBackwardAux K C U V W y))) =
        (_root_.TensorProduct.assoc K (U ⊗[K] V) C W).symm
          ((LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor (U ⊗[K] V)
            ((_root_.TensorProduct.assoc K U V W).symm (ι₂.lTensor U y.val))) := by
    have hm :
        (ι₁.rTensor C).rTensor W ∘ₗ
            (_root_.TensorProduct.assoc K (cotensorProduct K C U V) C W).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor
              (cotensorProduct K C U V) =
          (_root_.TensorProduct.assoc K (U ⊗[K] V) C W).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor (U ⊗[K] V) ∘ₗ
            ι₁.rTensor W := by
      rw [← LinearMap.comp_assoc, rTensor_rTensor_assoc_symm, LinearMap.comp_assoc,
        LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    have hmz := LinearMap.congr_fun hm (cotensorAssocBackwardAux K C U V W y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmz
    rw [hmz, rTensor_cotensorAssocBackwardAux]
  rw [hL, hR]
  let s : U ⊗[K] (V ⊗[K] W) := ι₂.lTensor U y.val
  have hdiff :
      ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W -
          (_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V) ∘ₗ ι₂ = 0 :=
    LinearMap.ext fun z ↦ sub_eq_zero.mpr (mem_cotensorProduct_iff.mp z.property)
  have hs := LinearMap.congr_fun (congrArg (fun f ↦ f.lTensor U) hdiff) y.val
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_sub,
    LinearMap.sub_apply, LinearMap.lTensor_zero, LinearMap.zero_apply, sub_eq_zero] at hs
  let Ψ : U ⊗[K] ((V ⊗[K] C) ⊗[K] W) ≃ₗ[K] ((U ⊗[K] V) ⊗[K] C) ⊗[K] W :=
    (_root_.TensorProduct.assoc K U (V ⊗[K] C) W).symm ≪≫ₗ
      (_root_.TensorProduct.assoc K U V C).symm.rTensor W
  have hPsi :
      Ψ.toLinearMap =
        (_root_.TensorProduct.assoc K U V C).symm.toLinearMap.rTensor W ∘ₗ
          (_root_.TensorProduct.assoc K U (V ⊗[K] C) W).symm.toLinearMap := by
    rw [LinearEquiv.coe_trans, LinearEquiv.coe_rTensor]
  have hmL2 := LinearMap.congr_fun (congrArg (fun f ↦ Ψ.toLinearMap ∘ₗ f)
    (lTensor_rTensor_assoc (R := K) U V W
      (TauCeti.Comodule.coact (R := K) (C := C) (M := V))))
    ((_root_.TensorProduct.assoc K U V W).symm s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at hmL2
  have hL2 :
      Ψ (((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W).lTensor U s) =
        ((_root_.TensorProduct.assoc K U V C).symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U).rTensor W
          ((_root_.TensorProduct.assoc K U V W).symm s) := by
    rw [hmL2]
    change (LinearEquiv.rTensor W (_root_.TensorProduct.assoc K U V C).symm)
      ((_root_.TensorProduct.assoc K U (V ⊗[K] C) W).symm
        ((_root_.TensorProduct.assoc K U (V ⊗[K] C) W)
          (((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor U).rTensor W
            ((_root_.TensorProduct.assoc K U V W).symm s)))) = _
    rw [LinearEquiv.symm_apply_apply, ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_rTensor,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hmR2 := LinearMap.congr_fun
    (assoc_pentagon_backward_R (R := K) U V C W
      (LeftComodule.lcoact (R := K) (C := C) (M := W))) s
  rw [← LinearMap.comp_assoc, ← hPsi] at hmR2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmR2
  rw [← hL2, ← hmR2]
  exact congrArg Ψ hs

/-- Three-fold associativity equivalence for cotensor products:
`(U □_C V) □_C W ≃ₗ[K] U □_C (V □_C W)`. -/
noncomputable def cotensorAssoc :
    cotensorProduct K C (cotensorProduct K C U V) W ≃ₗ[K]
      cotensorProduct K C U (cotensorProduct K C V W) where
  toFun x := ⟨cotensorAssocForwardAux K C U V W x, cotensorAssocForwardAux_mem K C U V W x⟩
  invFun y := ⟨cotensorAssocBackwardAux K C U V W y, cotensorAssocBackwardAux_mem K C U V W y⟩
  map_add' x₁ x₂ := Subtype.ext <| by
    apply lTensor_injective_of_injective (cotensorProduct K C V W).subtype Subtype.val_injective
    change (cotensorProduct K C V W).subtype.lTensor U
        (cotensorAssocForwardAux K C U V W (x₁ + x₂)) =
      (cotensorProduct K C V W).subtype.lTensor U
        (cotensorAssocForwardAux K C U V W x₁ + cotensorAssocForwardAux K C U V W x₂)
    simp only [map_add, lTensor_cotensorAssocForwardAux, Submodule.coe_add]
  map_smul' r x := Subtype.ext <| by
    apply lTensor_injective_of_injective (cotensorProduct K C V W).subtype Subtype.val_injective
    change (cotensorProduct K C V W).subtype.lTensor U
        (cotensorAssocForwardAux K C U V W (r • x)) =
      (cotensorProduct K C V W).subtype.lTensor U
        (r • cotensorAssocForwardAux K C U V W x)
    simp only [map_smul, lTensor_cotensorAssocForwardAux, Submodule.coe_smul]
  left_inv x := Subtype.ext <| by
    apply rTensor_injective_of_injective (cotensorProduct K C U V).subtype Subtype.val_injective
    rw [rTensor_cotensorAssocBackwardAux, lTensor_cotensorAssocForwardAux,
      LinearEquiv.symm_apply_apply]
  right_inv y := Subtype.ext <| by
    apply lTensor_injective_of_injective (cotensorProduct K C V W).subtype Subtype.val_injective
    rw [lTensor_cotensorAssocForwardAux, rTensor_cotensorAssocBackwardAux,
      LinearEquiv.apply_symm_apply]

/-- Characteristic underlying tensor equation for `Coalgebra.cotensorAssoc`. -/
@[simp, grind =]
theorem cotensorAssoc_apply (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    (cotensorProduct K C V W).subtype.lTensor U (cotensorAssoc K C U V W x).val =
      _root_.TensorProduct.assoc K U V W ((cotensorProduct K C U V).subtype.rTensor W x.val) :=
  lTensor_cotensorAssocForwardAux K C U V W x

/-- Characteristic underlying tensor equation for `(Coalgebra.cotensorAssoc).symm`. -/
@[simp, grind =]
theorem cotensorAssoc_symm_apply (y : cotensorProduct K C U (cotensorProduct K C V W)) :
    (cotensorProduct K C U V).subtype.rTensor W ((cotensorAssoc K C U V W).symm y).val =
      (_root_.TensorProduct.assoc K U V W).symm
        ((cotensorProduct K C V W).subtype.lTensor U y.val) :=
  rTensor_cotensorAssocBackwardAux K C U V W y

/-- Definitional characterization of `Coalgebra.cotensorAssoc` via its unique underlying tensor
embedding into `U ⊗[K] (V ⊗[K] W)`. -/
theorem cotensorAssoc_def :
    ((cotensorProduct K C V W).subtype.lTensor U).comp
        ((cotensorProduct K C U (cotensorProduct K C V W)).subtype.comp
          (cotensorAssoc K C U V W).toLinearMap) =
      (_root_.TensorProduct.assoc K U V W).toLinearMap.comp
        (((cotensorProduct K C U V).subtype.rTensor W).comp
          (cotensorProduct K C (cotensorProduct K C U V) W).subtype) :=
  LinearMap.ext fun x ↦ cotensorAssoc_apply K C U V W x

/-- `cotensorAssoc` intertwines the induced left `L`-coactions when `U` is an
`(L, C)`-bicomodule. -/
theorem cotensorAssoc_lcoact {L : Type*} [AddCommMonoid L] [Module K L] [Coalgebra K L]
    [LeftComodule K L U] [Bicomodule K L C U]
    (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    (cotensorAssoc K C U V W).toLinearMap.lTensor L
        (LeftComodule.lcoact (R := K) (C := L) x) =
      LeftComodule.lcoact (R := K) (C := L) (cotensorAssoc K C U V W x) := by
  let ι₁ := (cotensorProduct K C U V).subtype
  let ι₂ := (cotensorProduct K C V W).subtype
  let ι₁₂ := (cotensorProduct K C (cotensorProduct K C U V) W).subtype
  let ι₂₃ := (cotensorProduct K C U (cotensorProduct K C V W)).subtype
  apply lTensor_injective_of_injective (ι₂.lTensor U ∘ₗ ι₂₃)
    ((lTensor_injective_of_injective ι₂ Subtype.val_injective).comp Subtype.val_injective)
  have hco1 :
      ι₁.lTensor L ∘ₗ LeftComodule.lcoact (R := K) (C := L) (M := cotensorProduct K C U V) =
        ((_root_.TensorProduct.assoc K L U V).toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor V) ∘ₗ ι₁ :=
    LinearMap.ext coe_lcoact_cotensorProduct
  have hco1W :
      (ι₁.lTensor L).rTensor W ∘ₗ
          (LeftComodule.lcoact (R := K) (C := L) (M := cotensorProduct K C U V)).rTensor W =
        ((_root_.TensorProduct.assoc K L U V).toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor V).rTensor W ∘ₗ
          ι₁.rTensor W := by
    rw [← LinearMap.rTensor_comp, hco1, LinearMap.rTensor_comp]
  have hco1Wx := LinearMap.congr_fun hco1W x.val
  simp only [LinearMap.comp_apply] at hco1Wx
  have hL :
      (ι₂.lTensor U ∘ₗ ι₂₃).lTensor L
          ((cotensorAssoc K C U V W).toLinearMap.lTensor L
            (LeftComodule.lcoact (R := K) (C := L) x)) =
        (_root_.TensorProduct.assoc K U V W).toLinearMap.lTensor L
          (_root_.TensorProduct.assoc K L (U ⊗[K] V) W
            (((_root_.TensorProduct.assoc K L U V).toLinearMap ∘ₗ
              (LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor V).rTensor W
              (ι₁.rTensor W x.val))) := by
    have hcomp : (ι₂.lTensor U ∘ₗ ι₂₃) ∘ₗ (cotensorAssoc K C U V W).toLinearMap =
        (_root_.TensorProduct.assoc K U V W).toLinearMap ∘ₗ ι₁.rTensor W ∘ₗ ι₁₂ :=
      LinearMap.ext fun z ↦ cotensorAssoc_apply K C U V W z
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_comp,
      LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply,
      coe_lcoact_cotensorProduct]
    refine congrArg ((_root_.TensorProduct.assoc K U V W).toLinearMap.lTensor L) ?_
    have hm := LinearMap.congr_fun
      (lTensor_rTensor_assoc L (cotensorProduct K C U V) W ι₁)
      ((LeftComodule.lcoact (R := K) (C := L) (M := cotensorProduct K C U V)).rTensor W x.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
    rw [hm, hco1Wx]
  have hR :
      (ι₂.lTensor U ∘ₗ ι₂₃).lTensor L
          (LeftComodule.lcoact (R := K) (C := L) (cotensorAssoc K C U V W x)) =
        _root_.TensorProduct.assoc K L U (V ⊗[K] W)
          ((LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor (V ⊗[K] W)
            (_root_.TensorProduct.assoc K U V W (ι₁.rTensor W x.val))) := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, coe_lcoact_cotensorProduct]
    have h2 := LinearMap.congr_fun (lTensor_lTensor_assoc L U ι₂)
      ((LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor
        (cotensorProduct K C V W) (cotensorAssoc K C U V W x).val)
    have hcomm :
        ι₂.lTensor (L ⊗[K] U) ∘ₗ
            (LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor (cotensorProduct K C V W) =
          (LeftComodule.lcoact (R := K) (C := L) (M := U)).rTensor (V ⊗[K] W) ∘ₗ ι₂.lTensor U := by
      rw [LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    have h1 := LinearMap.congr_fun hcomm (cotensorAssoc K C U V W x).val
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
    rw [h2, h1, cotensorAssoc_apply]
  rw [hL, hR]
  have hp := LinearMap.congr_fun
    (assoc_pentagon_left_coact (R := K) L U V W
      (LeftComodule.lcoact (R := K) (C := L) (M := U))) (ι₁.rTensor W x.val)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hp

/-- `cotensorAssoc` intertwines the induced right `L'`-coactions when `W` is a
`(C, L')`-bicomodule. -/
theorem cotensorAssoc_coact {L' : Type*} [AddCommMonoid L'] [Module K L'] [Coalgebra K L']
    [TauCeti.Comodule K L' W] [Bicomodule K C L' W]
    (x : cotensorProduct K C (cotensorProduct K C U V) W) :
    (cotensorAssoc K C U V W).toLinearMap.rTensor L'
        (TauCeti.Comodule.coact (R := K) (C := L') x) =
      TauCeti.Comodule.coact (R := K) (C := L') (cotensorAssoc K C U V W x) := by
  let ι₁ := (cotensorProduct K C U V).subtype
  let ι₂ := (cotensorProduct K C V W).subtype
  let ι₁₂ := (cotensorProduct K C (cotensorProduct K C U V) W).subtype
  let ι₂₃ := (cotensorProduct K C U (cotensorProduct K C V W)).subtype
  apply rTensor_injective_of_injective (ι₂.lTensor U ∘ₗ ι₂₃)
    ((lTensor_injective_of_injective ι₂ Subtype.val_injective).comp Subtype.val_injective)
  have hco2 :
      ι₂.rTensor L' ∘ₗ
          TauCeti.Comodule.coact (R := K) (C := L') (M := cotensorProduct K C V W) =
        ((_root_.TensorProduct.assoc K V W L').symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V) ∘ₗ ι₂ :=
    LinearMap.ext coe_coact_cotensorProduct
  have hco2U :
      (ι₂.rTensor L').lTensor U ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := L') (M := cotensorProduct K C V W)).lTensor U =
        ((_root_.TensorProduct.assoc K V W L').symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V).lTensor U ∘ₗ
          ι₂.lTensor U := by
    rw [← LinearMap.lTensor_comp, hco2, LinearMap.lTensor_comp]
  have hco2Ux := LinearMap.congr_fun hco2U (cotensorAssoc K C U V W x).val
  simp only [LinearMap.comp_apply] at hco2Ux
  have hL :
      (ι₂.lTensor U ∘ₗ ι₂₃).rTensor L'
          ((cotensorAssoc K C U V W).toLinearMap.rTensor L'
            (TauCeti.Comodule.coact (R := K) (C := L') x)) =
        (_root_.TensorProduct.assoc K U V W).toLinearMap.rTensor L'
          ((_root_.TensorProduct.assoc K (U ⊗[K] V) W L').symm
            ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor (U ⊗[K] V)
              (ι₁.rTensor W x.val))) := by
    have hcomp : (ι₂.lTensor U ∘ₗ ι₂₃) ∘ₗ (cotensorAssoc K C U V W).toLinearMap =
        (_root_.TensorProduct.assoc K U V W).toLinearMap ∘ₗ ι₁.rTensor W ∘ₗ ι₁₂ :=
      LinearMap.ext fun z ↦ cotensorAssoc_apply K C U V W z
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, LinearMap.rTensor_comp,
      LinearMap.comp_apply, LinearMap.rTensor_comp, LinearMap.comp_apply,
      coe_coact_cotensorProduct]
    refine congrArg ((_root_.TensorProduct.assoc K U V W).toLinearMap.rTensor L') ?_
    have hm := LinearMap.congr_fun
      (rTensor_rTensor_assoc_symm W L' ι₁)
      ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor (cotensorProduct K C U V) x.val)
    have hcomm :
        ι₁.rTensor (W ⊗[K] L') ∘ₗ
            (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor
              (cotensorProduct K C U V) =
          (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor (U ⊗[K] V) ∘ₗ
            ι₁.rTensor W := by
      rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    have h1 := LinearMap.congr_fun hcomm x.val
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm h1
    rw [hm, h1]
  have hR :
      (ι₂.lTensor U ∘ₗ ι₂₃).rTensor L'
          (TauCeti.Comodule.coact (R := K) (C := L') (cotensorAssoc K C U V W x)) =
        (_root_.TensorProduct.assoc K U (V ⊗[K] W) L').symm
          (((_root_.TensorProduct.assoc K V W L').symm.toLinearMap ∘ₗ
            (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V).lTensor U
            (_root_.TensorProduct.assoc K U V W (ι₁.rTensor W x.val))) := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, coe_coact_cotensorProduct]
    have h2 := LinearMap.congr_fun
      (rTensor_lTensor_assoc_symm U (cotensorProduct K C V W) L' ι₂)
      ((TauCeti.Comodule.coact (R := K) (C := L') (M := cotensorProduct K C V W)).lTensor U
        (cotensorAssoc K C U V W x).val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [h2, hco2Ux, cotensorAssoc_apply]
  rw [hL, hR]
  have hp := LinearMap.congr_fun
    (assoc_pentagon_right_coact (R := K) L' U V W
      (TauCeti.Comodule.coact (R := K) (C := L') (M := W))) (ι₁.rTensor W x.val)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hp

end CotensorAssoc

end Coalgebra
