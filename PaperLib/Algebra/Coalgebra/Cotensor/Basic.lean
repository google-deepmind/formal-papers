module

public import PaperLib.Algebra.HopfAlgebra.BiGalois

/-!
# Cotensor Products of Bicomodules and Counital Unitors

This module develops functoriality, induced bicomodule structures, and counital unitors for the
cotensor product `Coalgebra.cotensorProduct`:

1. **Functoriality**: `Coalgebra.cotensorMap` sends a right `C`-colinear map and a left
   `C`-colinear map to a linear map between cotensor products, preserving identities and
   composition.
2. **Induced bicomodule structures**: when `V` is an `(L, C)`-bicomodule and `W` is a
   `(C, L')`-bicomodule over a field `K`, `Coalgebra.cotensorProduct K C V W` inherits a left
   `L`-comodule structure (`Coalgebra.instLeftComoduleCotensorProduct`), a right `L'`-comodule
   structure (`Coalgebra.instComoduleCotensorProduct`), and an `(L, L')`-bicomodule structure
   (`Coalgebra.instBicomoduleCotensorProduct`), functorial in colinear maps.
3. **Counital unitors**: `Coalgebra.cotensorLeftSelfEquiv` establishes `C □_C W ≃ₗ[R] W`, and
   both `Coalgebra.cotensorLeftSelfEquiv` and `Coalgebra.cotensorSelfEquiv` intertwine the induced
   left and right coactions.

Three-fold associativity of `Coalgebra.cotensorProduct` is developed in
`PaperLib.Algebra.Coalgebra.Cotensor.Associativity`.

## Main declarations

- `Coalgebra.cotensorMap_mem`, `Coalgebra.cotensorMap`, `Coalgebra.cotensorMap_def`,
  `Coalgebra.cotensorMap_apply`, `Coalgebra.cotensorMap_id`, `Coalgebra.cotensorMap_comp`:
  functoriality of `Coalgebra.cotensorProduct` in right- and left-colinear maps.
- `Coalgebra.lcoactCotensorLinearMap`, `Coalgebra.instLeftComoduleCotensorProduct`,
  `Coalgebra.coe_lcoact_cotensorProduct`, `Coalgebra.coactCotensorLinearMap`,
  `Coalgebra.instComoduleCotensorProduct`, `Coalgebra.coe_coact_cotensorProduct`,
  `Coalgebra.instBicomoduleCotensorProduct`: induced left, right, and `(L, L')`-bicomodule
  structures on `Coalgebra.cotensorProduct K C V W`.
- `Coalgebra.lcoact_cotensorMap`, `Coalgebra.coact_cotensorMap`: equivariance of
  `Coalgebra.cotensorMap` with respect to induced left and right coactions.
- `Coalgebra.lcoact_mem_cotensorProduct`, `Coalgebra.cotensorLeftSelfEquiv`,
  `Coalgebra.cotensorLeftSelfEquiv_def`, `Coalgebra.cotensorLeftSelfEquiv_apply`,
  `Coalgebra.coe_cotensorLeftSelfEquiv_symm_apply`: left counit unitor `C □_C W ≃ₗ[R] W`.
- `Coalgebra.cotensorLeftSelfEquiv_symm_lcoact`, `Coalgebra.cotensorLeftSelfEquiv_lcoact`,
  `Coalgebra.cotensorLeftSelfEquiv_symm_coact`, `Coalgebra.cotensorLeftSelfEquiv_coact`,
  `Coalgebra.cotensorSelfEquiv_rightCoact`, `Coalgebra.cotensorSelfEquiv_symm_rightCoact`,
  `Coalgebra.cotensorSelfEquiv_lcoact`, `Coalgebra.cotensorSelfEquiv_symm_lcoact`:
  coaction compatibility for the left and right counit unitors.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w x y z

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

private lemma rTensor_rTensor_assoc (B C : Type*) {A D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : A →ₗ[R] D) :
    f.rTensor (B ⊗[R] C) ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R D B C).toLinearMap ∘ₗ (f.rTensor B).rTensor C :=
  _root_.TensorProduct.ext_threefold fun _ _ _ ↦ rfl

end TensorHelpers

/-! ### 1. Functoriality and bicomodule structures on `Coalgebra.cotensorProduct` -/

section CotensorFunctoriality

variable {R : Type u} {C : Type v} {V₁ : Type w} {V₂ : Type x} {W₁ : Type y} {W₂ : Type z}
  [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup V₁] [Module R V₁] [TauCeti.Comodule R C V₁]
  [AddCommGroup V₂] [Module R V₂] [TauCeti.Comodule R C V₂]
  [AddCommGroup W₁] [Module R W₁] [LeftComodule R C W₁]
  [AddCommGroup W₂] [Module R W₂] [LeftComodule R C W₂]

/-- The tensor product of a right `C`-colinear map and a left `C`-colinear map preserves the
cotensor product submodule. -/
theorem cotensorMap_mem (f : TauCeti.Comodule.Hom R C V₁ V₂) (g : LeftComodHom R C W₁ W₂)
    {z : V₁ ⊗[R] W₁} (hz : z ∈ cotensorProduct R C V₁ W₁) :
    _root_.TensorProduct.map f.toLinearMap g.toLinearMap z ∈ cotensorProduct R C V₂ W₂ := by
  rw [mem_cotensorProduct_iff] at hz ⊢
  have hL :
      (TauCeti.Comodule.coact (R := R) (C := C) (M := V₂)).rTensor W₂ ∘ₗ
          _root_.TensorProduct.map f.toLinearMap g.toLinearMap =
        _root_.TensorProduct.map (_root_.TensorProduct.map f.toLinearMap LinearMap.id)
          g.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := R) (C := C) (M := V₁)).rTensor W₁ := by
    rw [LinearMap.rTensor_comp_map, ← f.map_coact_eq, LinearMap.rTensor_def,
      ← _root_.TensorProduct.map_comp, LinearMap.comp_id]
  have hR :
      (_root_.TensorProduct.assoc R V₂ C W₂).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := R) (C := C) (M := W₂)).lTensor V₂ ∘ₗ
          _root_.TensorProduct.map f.toLinearMap g.toLinearMap =
        _root_.TensorProduct.map (_root_.TensorProduct.map f.toLinearMap LinearMap.id)
          g.toLinearMap ∘ₗ
          (_root_.TensorProduct.assoc R V₁ C W₁).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := R) (C := C) (M := W₁)).lTensor V₁ := by
    rw [LinearMap.lTensor_comp_map, ← g.map_lcoact']
    have h1 :
        _root_.TensorProduct.map f.toLinearMap
            (g.toLinearMap.lTensor C ∘ₗ LeftComodule.lcoact (R := R) (C := C) (M := W₁)) =
          _root_.TensorProduct.map f.toLinearMap
            (_root_.TensorProduct.map (LinearMap.id : C →ₗ[R] C) g.toLinearMap) ∘ₗ
            (LeftComodule.lcoact (R := R) (C := C) (M := W₁)).lTensor V₁ := by
      rw [LinearMap.lTensor_def, LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp,
        LinearMap.comp_id]
    rw [h1, ← LinearMap.comp_assoc, ← _root_.TensorProduct.map_map_comp_assoc_symm_eq,
      LinearMap.comp_assoc]
  have hLz := LinearMap.congr_fun hL z
  have hRz := LinearMap.congr_fun hR z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hLz hRz
  rw [hLz, hRz, hz]

/-- Functoriality of `Coalgebra.cotensorProduct`: given right `C`-colinear
`f : TauCeti.Comodule.Hom R C V₁ V₂` and left `C`-colinear `g : LeftComodHom R C W₁ W₂`,
`f ⊗ g` restricts to `cotensorProduct R C V₁ W₁ →ₗ[R] cotensorProduct R C V₂ W₂`. -/
noncomputable def cotensorMap (f : TauCeti.Comodule.Hom R C V₁ V₂) (g : LeftComodHom R C W₁ W₂) :
    cotensorProduct R C V₁ W₁ →ₗ[R] cotensorProduct R C V₂ W₂ :=
  (_root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
    (cotensorProduct R C V₁ W₁).subtype).codRestrict
      (cotensorProduct R C V₂ W₂) (fun z ↦ cotensorMap_mem f g z.property)

/-- Definitional unfolding of `Coalgebra.cotensorMap`. -/
theorem cotensorMap_def (f : TauCeti.Comodule.Hom R C V₁ V₂) (g : LeftComodHom R C W₁ W₂) :
    cotensorMap f g =
      (_root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
        (cotensorProduct R C V₁ W₁).subtype).codRestrict
          (cotensorProduct R C V₂ W₂) (fun z ↦ cotensorMap_mem f g z.property) := (rfl)

/-- Pointwise action of `Coalgebra.cotensorMap f g` on underlying tensors. -/
@[simp, grind =]
theorem cotensorMap_apply (f : TauCeti.Comodule.Hom R C V₁ V₂) (g : LeftComodHom R C W₁ W₂)
    (z : cotensorProduct R C V₁ W₁) :
    (cotensorMap f g z : V₂ ⊗[R] W₂) =
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap z.val := (rfl)

/-- `Coalgebra.cotensorMap` preserves identity morphisms. -/
theorem cotensorMap_id :
    cotensorMap (TauCeti.Comodule.Hom.id R C V₁) (LeftComodHom.id R C W₁) = LinearMap.id := by
  ext z
  change _root_.TensorProduct.map LinearMap.id (LinearMap.id : W₁ →ₗ[R] W₁) z.val = z.val
  rw [_root_.TensorProduct.map_id, LinearMap.id_apply]

/-- `Coalgebra.cotensorMap` preserves composition of morphisms. -/
@[simp]
theorem cotensorMap_comp {V₃ W₃ : Type*}
    [AddCommGroup V₃] [Module R V₃] [TauCeti.Comodule R C V₃]
    [AddCommGroup W₃] [Module R W₃] [LeftComodule R C W₃]
    (f₂ : TauCeti.Comodule.Hom R C V₂ V₃) (f₁ : TauCeti.Comodule.Hom R C V₁ V₂)
    (g₂ : LeftComodHom R C W₂ W₃) (g₁ : LeftComodHom R C W₁ W₂) :
    cotensorMap (f₂.comp f₁) (g₂.comp g₁) = (cotensorMap f₂ g₂).comp (cotensorMap f₁ g₁) := by
  ext z
  have hg : (g₂.comp g₁).toLinearMap = g₂.toLinearMap ∘ₗ g₁.toLinearMap :=
    LinearMap.ext fun m ↦ g₂.comp_apply g₁ m
  simp only [cotensorMap_apply, TauCeti.Comodule.Hom.comp_toLinearMap, hg,
    _root_.TensorProduct.map_comp, LinearMap.comp_apply]

end CotensorFunctoriality

private def cotensorDiff (K : Type u) (C : Type v) (V : Type y) (W : Type z)
    [CommRing K] [AddCommMonoid C] [Module K C] [Coalgebra K C]
    [AddCommGroup V] [Module K V] [TauCeti.Comodule K C V]
    [AddCommGroup W] [Module K W] [LeftComodule K C W] :
    V ⊗[K] W →ₗ[K] (V ⊗[K] C) ⊗[K] W :=
  (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W -
    (_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
      (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V

private lemma exact_subtype_cotensorDiff {K : Type u} {C : Type v} {V : Type y} {W : Type z}
    [CommRing K] [AddCommMonoid C] [Module K C] [Coalgebra K C]
    [AddCommGroup V] [Module K V] [TauCeti.Comodule K C V]
    [AddCommGroup W] [Module K W] [LeftComodule K C W] :
    Function.Exact (cotensorProduct K C V W).subtype (cotensorDiff K C V W) := by
  intro z
  rw [Set.mem_range, Subtype.exists]
  refine ⟨fun hz ↦ ⟨z, mem_cotensorProduct_iff.mpr (sub_eq_zero.mp hz), rfl⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact sub_eq_zero.mpr (mem_cotensorProduct_iff.mp hw)

private noncomputable def tensorLeftCoact (K : Type u) (L : Type w) (V : Type y) (W : Type z)
    [CommSemiring K] [AddCommMonoid L] [Module K L] [Coalgebra K L]
    [AddCommGroup V] [Module K V] [LeftComodule K L V] [AddCommGroup W] [Module K W] :
    V ⊗[K] W →ₗ[K] L ⊗[K] (V ⊗[K] W) :=
  (_root_.TensorProduct.assoc K L V W).toLinearMap ∘ₗ
    (LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W

private noncomputable def tensorRightCoact (K : Type u) (L' : Type x) (V : Type y) (W : Type z)
    [CommSemiring K] [AddCommMonoid L'] [Module K L'] [Coalgebra K L']
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [TauCeti.Comodule K L' W] :
    V ⊗[K] W →ₗ[K] (V ⊗[K] W) ⊗[K] L' :=
  (_root_.TensorProduct.assoc K V W L').symm.toLinearMap ∘ₗ
    (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V

section CotensorBicomodule

variable {K : Type u} {C : Type v} {L : Type w} {L' : Type x} {V : Type y} {W : Type z}
  [Field K]
  [AddCommMonoid C] [Module K C] [Coalgebra K C]
  [AddCommMonoid L] [Module K L] [Coalgebra K L]
  [AddCommMonoid L'] [Module K L'] [Coalgebra K L']
  [AddCommGroup V] [Module K V] [TauCeti.Comodule K C V]
  [AddCommGroup W] [Module K W] [LeftComodule K C W]

private lemma tensorLeftCoact_mem_range [LeftComodule K L V] [Bicomodule K L C V]
    {z : V ⊗[K] W} (hz : z ∈ cotensorProduct K C V W) :
    tensorLeftCoact K L V W z ∈
      LinearMap.range ((cotensorProduct K C V W).subtype.lTensor L) := by
  let _ := Module.addCommMonoidToAddCommGroup K (M := L)
  have hex := Module.Flat.lTensor_exact L
    (exact_subtype_cotensorDiff (K := K) (C := C) (V := V) (W := W))
  rw [LinearMap.exact_iff] at hex
  rw [← hex, LinearMap.mem_ker]
  let Ψ := (_root_.TensorProduct.assoc K L (V ⊗[K] C) W).symm
  let F₁ : (V ⊗[K] C) ⊗[K] W →ₗ[K] (L ⊗[K] (V ⊗[K] C)) ⊗[K] W :=
    (_root_.TensorProduct.assoc K L V C).toLinearMap.rTensor W ∘ₗ
      ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor C).rTensor W
  have hL :
      Ψ.toLinearMap ∘ₗ
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W).lTensor L ∘ₗ
          tensorLeftCoact K L V W =
        F₁ ∘ₗ (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W := by
    rw [tensorLeftCoact, ← LinearMap.comp_assoc _ (_root_.TensorProduct.assoc K L V W).toLinearMap,
      lTensor_rTensor_assoc, LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
    have hPsi : Ψ.toLinearMap ∘ₗ (_root_.TensorProduct.assoc K L (V ⊗[K] C) W).toLinearMap =
        LinearMap.id := LinearMap.ext Ψ.apply_symm_apply
    rw [← LinearMap.comp_assoc, hPsi, LinearMap.id_comp, ← Bicomodule.bicomodule_compat,
      LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_assoc]
  have hR :
      Ψ.toLinearMap ∘ₗ
          ((_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V).lTensor L ∘ₗ
          tensorLeftCoact K L V W =
        F₁ ∘ₗ (_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V :=
    _root_.TensorProduct.ext' fun v w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorLeftCoact, Ψ, F₁]
      have h1 : ∀ cw : C ⊗[K] W,
          ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor C).rTensor W
              ((_root_.TensorProduct.assoc K V C W).symm (v ⊗ₜ[K] cw)) =
            (_root_.TensorProduct.assoc K (L ⊗[K] V) C W).symm
              (LeftComodule.lcoact (R := K) (C := L) v ⊗ₜ[K] cw) := fun cw ↦ by
        induction cw using _root_.TensorProduct.inductionOn with
        | tmul c w' => simp
        | add a b ha hb => simp only [_root_.TensorProduct.tmul_add, map_add, ha, hb]
      have h2 : ∀ lv : L ⊗[K] V,
          ((LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V).lTensor L
              (_root_.TensorProduct.assoc K L V W (lv ⊗ₜ[K] w)) =
            _root_.TensorProduct.assoc K L V (C ⊗[K] W)
              (lv ⊗ₜ[K] LeftComodule.lcoact (R := K) (C := C) w) := fun lv ↦ by
        induction lv using _root_.TensorProduct.inductionOn with
        | tmul l v' => simp
        | add a b ha hb => simp only [_root_.TensorProduct.add_tmul, map_add, ha, hb]
      have h3 : ∀ (lv : L ⊗[K] V) (cw : C ⊗[K] W),
          (_root_.TensorProduct.assoc K L (V ⊗[K] C) W).symm
              ((_root_.TensorProduct.assoc K V C W).symm.toLinearMap.lTensor L
                (_root_.TensorProduct.assoc K L V (C ⊗[K] W) (lv ⊗ₜ[K] cw))) =
            (_root_.TensorProduct.assoc K L V C).toLinearMap.rTensor W
              ((_root_.TensorProduct.assoc K (L ⊗[K] V) C W).symm (lv ⊗ₜ[K] cw)) := by
        intro lv cw
        induction lv using _root_.TensorProduct.inductionOn with
        | tmul l v' =>
          induction cw using _root_.TensorProduct.inductionOn with
          | tmul c w' => simp
          | add a b ha hb => simp only [_root_.TensorProduct.tmul_add, map_add, ha, hb]
        | add a b ha hb => simp only [_root_.TensorProduct.add_tmul, map_add, ha, hb]
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_comp, LinearMap.comp_apply, h2, h3,
        LinearMap.lTensor_tmul, h1]
  rw [cotensorDiff, LinearMap.lTensor_sub, LinearMap.sub_apply]
  apply Ψ.injective
  rw [map_sub, map_zero, sub_eq_zero]
  exact (LinearMap.congr_fun hL z).trans
    ((congrArg F₁ (mem_cotensorProduct_iff.mp hz)).trans (LinearMap.congr_fun hR z).symm)

private lemma tensorRightCoact_mem_range [TauCeti.Comodule K L' W] [Bicomodule K C L' W]
    {z : V ⊗[K] W} (hz : z ∈ cotensorProduct K C V W) :
    tensorRightCoact K L' V W z ∈
      LinearMap.range ((cotensorProduct K C V W).subtype.rTensor L') := by
  let _ := Module.addCommMonoidToAddCommGroup K (M := L')
  have hex := Module.Flat.rTensor_exact L'
    (exact_subtype_cotensorDiff (K := K) (C := C) (V := V) (W := W))
  rw [LinearMap.exact_iff] at hex
  rw [← hex, LinearMap.mem_ker]
  let Ψ := _root_.TensorProduct.assoc K (V ⊗[K] C) W L'
  let F₁ : V ⊗[K] (C ⊗[K] W) →ₗ[K] (V ⊗[K] C) ⊗[K] (W ⊗[K] L') :=
    (_root_.TensorProduct.assoc K V C (W ⊗[K] L')).symm.toLinearMap ∘ₗ
      ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor C).lTensor V
  have hL :
      Ψ.toLinearMap ∘ₗ
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W).rTensor L' ∘ₗ
          tensorRightCoact K L' V W =
        F₁ ∘ₗ (_root_.TensorProduct.assoc K V C W).toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W :=
    _root_.TensorProduct.ext' fun v w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorRightCoact, Ψ, F₁]
      have h1 : ∀ vc : V ⊗[K] C,
          (_root_.TensorProduct.assoc K V C (W ⊗[K] L')).symm
              (((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor C).lTensor V
                (_root_.TensorProduct.assoc K V C W (vc ⊗ₜ[K] w))) =
            vc ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := L') w := fun vc ↦ by
        induction vc using _root_.TensorProduct.inductionOn with
        | tmul v' c => simp
        | add a b ha hb => simp only [_root_.TensorProduct.add_tmul, map_add, ha, hb]
      have h2 : ∀ wl : W ⊗[K] L',
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W).rTensor L'
              ((_root_.TensorProduct.assoc K V W L').symm (v ⊗ₜ[K] wl)) =
            (_root_.TensorProduct.assoc K (V ⊗[K] C) W L').symm
              (TauCeti.Comodule.coact (R := K) (C := C) v ⊗ₜ[K] wl) := fun wl ↦ by
        induction wl using _root_.TensorProduct.inductionOn with
        | tmul w' l' => simp
        | add a b ha hb => simp only [_root_.TensorProduct.tmul_add, map_add, ha, hb]
      rw [LinearMap.lTensor_tmul, h2, LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul, h1]
  have hR :
      Ψ.toLinearMap ∘ₗ
          (((_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
            (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V).rTensor L') ∘ₗ
          tensorRightCoact K L' V W =
        F₁ ∘ₗ (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V :=
    _root_.TensorProduct.ext' fun v w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorRightCoact,
        LinearMap.lTensor_tmul, Ψ, F₁]
      have hbc := congrArg (fun t : C ⊗[K] (W ⊗[K] L') ↦
        (_root_.TensorProduct.assoc K V C (W ⊗[K] L')).symm (v ⊗ₜ[K] t))
        (Bicomodule.bicomodule_compat_apply (R := K) (L := C) (K := L') w)
      have h1 :
          Ψ ((((_root_.TensorProduct.assoc K V C W).symm.toLinearMap ∘ₗ
              (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V).rTensor L')
              ((_root_.TensorProduct.assoc K V W L').symm
                (v ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := L') w))) =
            (_root_.TensorProduct.assoc K V C (W ⊗[K] L')).symm
              (v ⊗ₜ[K] _root_.TensorProduct.assoc K C W L'
                ((LeftComodule.lcoact (R := K) (C := C) (M := W)).rTensor L'
                  (TauCeti.Comodule.coact (R := K) (C := L') w))) := by
        generalize TauCeti.Comodule.coact (R := K) (C := L') w = wl
        induction wl using _root_.TensorProduct.inductionOn with
        | tmul w' l' =>
          simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
            LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, Ψ]
          generalize LeftComodule.lcoact (R := K) (C := C) w' = cw
          induction cw using _root_.TensorProduct.inductionOn with
          | tmul c w'' =>
            simp only [_root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.assoc_tmul]
          | add x y hx hy => simp only [_root_.TensorProduct.tmul_add,
              _root_.TensorProduct.add_tmul, map_add, hx, hy]
        | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
      have h2 :
          (_root_.TensorProduct.assoc K V C (W ⊗[K] L')).symm
              (((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor C).lTensor V
                (v ⊗ₜ[K] LeftComodule.lcoact (R := K) (C := C) w)) =
            (_root_.TensorProduct.assoc K V C (W ⊗[K] L')).symm
              (v ⊗ₜ[K] ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor C
                (LeftComodule.lcoact (R := K) (C := C) w))) := by
        generalize LeftComodule.lcoact (R := K) (C := C) w = cw
        induction cw using _root_.TensorProduct.inductionOn with
        | tmul c w' => simp only [LinearMap.lTensor_tmul]
        | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
      exact (h1.trans hbc).trans h2.symm
  have hz' :
      _root_.TensorProduct.assoc K V C W
          ((TauCeti.Comodule.coact (R := K) (C := C) (M := V)).rTensor W z) =
        (LeftComodule.lcoact (R := K) (C := C) (M := W)).lTensor V z := by
    rw [mem_cotensorProduct_iff.mp hz, LinearEquiv.apply_symm_apply]
  rw [cotensorDiff, LinearMap.rTensor_sub, LinearMap.sub_apply]
  apply Ψ.injective
  rw [map_sub, map_zero, sub_eq_zero]
  have hLz := LinearMap.congr_fun hL z
  have hRz := LinearMap.congr_fun hR z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hLz hRz
  exact hLz.trans ((congrArg F₁ hz').trans hRz.symm)

/-- Underlying left `L`-coaction linear map on `Coalgebra.cotensorProduct K C V W`. -/
noncomputable def lcoactCotensorLinearMap [LeftComodule K L V] [Bicomodule K L C V] :
    cotensorProduct K C V W →ₗ[K] L ⊗[K] cotensorProduct K C V W :=
  (LinearEquiv.ofInjective ((cotensorProduct K C V W).subtype.lTensor L)
    (lTensor_injective_of_injective _ Subtype.val_injective)).symm.toLinearMap ∘ₗ
    (tensorLeftCoact K L V W ∘ₗ (cotensorProduct K C V W).subtype).codRestrict _
      (fun z ↦ tensorLeftCoact_mem_range z.property)

private lemma coe_lcoactCotensorLinearMap [LeftComodule K L V] [Bicomodule K L C V]
    (z : cotensorProduct K C V W) :
    (cotensorProduct K C V W).subtype.lTensor L (lcoactCotensorLinearMap z) =
      _root_.TensorProduct.assoc K L V W
        ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W z.val) := by
  simp only [lcoactCotensorLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply]
  rfl

/-- Induced left `L`-comodule structure on `Coalgebra.cotensorProduct K C V W` when `V` is an
`(L, C)`-bicomodule. -/
noncomputable instance instLeftComoduleCotensorProduct
    [LeftComodule K L V] [Bicomodule K L C V] :
    LeftComodule K L (cotensorProduct K C V W) where
  lcoact := lcoactCotensorLinearMap
  lcoassoc := by
    let _ := Module.addCommMonoidToAddCommGroup K (M := L)
    let ι := (cotensorProduct K C V W).subtype
    ext z
    apply lTensor_injective_of_injective (M := L) (ι.lTensor L)
      (lTensor_injective_of_injective (M := L) ι Subtype.val_injective)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hcomp : ι.lTensor L ∘ₗ lcoactCotensorLinearMap (K := K) (C := C) (L := L) (V := V)
        (W := W) = tensorLeftCoact K L V W ∘ₗ ι := LinearMap.ext coe_lcoactCotensorLinearMap
    have hL :
        (ι.lTensor L).lTensor L
            (_root_.TensorProduct.assoc K L L (cotensorProduct K C V W)
              ((Coalgebra.comul (R := K) (A := L)).rTensor (cotensorProduct K C V W)
                (lcoactCotensorLinearMap z))) =
          _root_.TensorProduct.assoc K L L (V ⊗[K] W)
            ((Coalgebra.comul (R := K) (A := L)).rTensor (V ⊗[K] W)
              (_root_.TensorProduct.assoc K L V W
                ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W z.val))) := by
      have hm := LinearMap.congr_fun (lTensor_lTensor_assoc (R := K) L L ι)
        ((Coalgebra.comul (R := K) (A := L)).rTensor (cotensorProduct K C V W)
          (lcoactCotensorLinearMap z))
      have hmap :
          _root_.TensorProduct.map (Coalgebra.comul (R := K) (A := L)) ι =
            (Coalgebra.comul (R := K) (A := L)).rTensor (V ⊗[K] W) ∘ₗ ι.lTensor L := by
        rw [LinearMap.rTensor_def, LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.id_comp]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
      rw [hm, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, hmap, LinearMap.comp_apply,
        coe_lcoactCotensorLinearMap]
    have hR :
        (ι.lTensor L).lTensor L
            ((lcoactCotensorLinearMap (K := K) (C := C) (L := L) (V := V) (W := W)).lTensor L
              (lcoactCotensorLinearMap z)) =
          (_root_.TensorProduct.assoc K L V W).toLinearMap.lTensor L
            (_root_.TensorProduct.assoc K L (L ⊗[K] V) W
              (((_root_.TensorProduct.assoc K L L V).toLinearMap ∘ₗ
                (Coalgebra.comul (R := K) (A := L)).rTensor V).rTensor W
                ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W z.val))) := by
      have hsub :
          (ι.lTensor L).lTensor L ∘ₗ
              (lcoactCotensorLinearMap (K := K) (C := C) (L := L) (V := V) (W := W)).lTensor L ∘ₗ
              lcoactCotensorLinearMap (K := K) (C := C) (L := L) (V := V) (W := W) =
            (tensorLeftCoact K L V W).lTensor L ∘ₗ tensorLeftCoact K L V W ∘ₗ ι := by
        rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_comp,
          LinearMap.comp_assoc, hcomp, ← LinearMap.comp_assoc]
      have hsubz := LinearMap.congr_fun hsub z
      simp only [LinearMap.comp_apply] at hsubz
      rw [hsubz]
      have hm :
          (tensorLeftCoact K L V W).lTensor L ∘ₗ tensorLeftCoact K L V W =
            (_root_.TensorProduct.assoc K L V W).toLinearMap.lTensor L ∘ₗ
              (_root_.TensorProduct.assoc K L (L ⊗[K] V) W).toLinearMap ∘ₗ
              ((_root_.TensorProduct.assoc K L L V).toLinearMap ∘ₗ
                (Coalgebra.comul (R := K) (A := L)).rTensor V).rTensor W ∘ₗ
              (LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W := by
        have hstep1 :
            ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W).lTensor L ∘ₗ
                (_root_.TensorProduct.assoc K L V W).toLinearMap ∘ₗ
                (LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W =
              (_root_.TensorProduct.assoc K L (L ⊗[K] V) W).toLinearMap ∘ₗ
                ((_root_.TensorProduct.assoc K L L V).toLinearMap ∘ₗ
                  (Coalgebra.comul (R := K) (A := L)).rTensor V).rTensor W ∘ₗ
                (LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W := by
          rw [← LinearMap.comp_assoc, lTensor_rTensor_assoc, LinearMap.comp_assoc,
            ← LinearMap.rTensor_comp, ← LeftComodule.lcoassoc (R := K) (C := L) (M := V),
            ← LinearMap.comp_assoc, LinearMap.rTensor_comp]
        rw [tensorLeftCoact, LinearMap.lTensor_comp, LinearMap.comp_assoc, hstep1]
      have hmz := LinearMap.congr_fun hm z.val
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmz
      exact hmz
    have h1 :
        (_root_.TensorProduct.assoc K L L (V ⊗[K] W)).toLinearMap ∘ₗ
            (Coalgebra.comul (R := K) (A := L)).rTensor (V ⊗[K] W) ∘ₗ
            (_root_.TensorProduct.assoc K L V W).toLinearMap =
          (_root_.TensorProduct.assoc K L V W).toLinearMap.lTensor L ∘ₗ
            (_root_.TensorProduct.assoc K L (L ⊗[K] V) W).toLinearMap ∘ₗ
            ((_root_.TensorProduct.assoc K L L V).toLinearMap ∘ₗ
              (Coalgebra.comul (R := K) (A := L)).rTensor V).rTensor W :=
      _root_.TensorProduct.ext_threefold fun l v w ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
          _root_.TensorProduct.assoc_tmul]
        induction Coalgebra.comul (R := K) l using _root_.TensorProduct.inductionOn with
        | tmul a b => rfl
        | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
    have h1z := LinearMap.congr_fun h1
      ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W z.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1z
    rw [hL, hR, h1z]
  lcounit := by
    let ι := (cotensorProduct K C V W).subtype
    ext z
    apply lTensor_injective_of_injective (M := K) ι Subtype.val_injective
    simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply]
    have hm :
        ι.lTensor K ∘ₗ (Coalgebra.counit (R := K) (A := L)).rTensor (cotensorProduct K C V W) =
          (Coalgebra.counit (R := K) (A := L)).rTensor (V ⊗[K] W) ∘ₗ ι.lTensor L :=
      _root_.TensorProduct.ext' fun l x ↦ by simp
    have hmz := LinearMap.congr_fun hm (lcoactCotensorLinearMap z)
    simp only [LinearMap.comp_apply] at hmz
    have hR : ι.lTensor K ((1 : K) ⊗ₜ[K] z) = (1 : K) ⊗ₜ[K] z.val := by simp [ι]
    rw [hmz, coe_lcoactCotensorLinearMap, hR]
    have hcounit :
        (Coalgebra.counit (R := K) (A := L)).rTensor (V ⊗[K] W) ∘ₗ tensorLeftCoact K L V W =
          _root_.TensorProduct.mk K K (V ⊗[K] W) 1 :=
      _root_.TensorProduct.ext' fun v w ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorLeftCoact,
          _root_.TensorProduct.mk_apply]
        have hlc := congrArg (fun t : K ⊗[K] V ↦
          _root_.TensorProduct.assoc K K V W (t ⊗ₜ[K] w))
          (LeftComodule.lcounit_apply (R := K) (C := L) v)
        have h1 :
            (Coalgebra.counit (R := K) (A := L)).rTensor (V ⊗[K] W)
                (_root_.TensorProduct.assoc K L V W
                  ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W (v ⊗ₜ[K] w))) =
              _root_.TensorProduct.assoc K K V W
                (((Coalgebra.counit (R := K) (A := L)).rTensor V
                  (LeftComodule.lcoact (R := K) (C := L) v)) ⊗ₜ[K] w) := by
          simp only [LinearMap.rTensor_tmul]
          induction LeftComodule.lcoact (R := K) (C := L) v using
              _root_.TensorProduct.inductionOn with
          | tmul l v' =>
            simp only [_root_.TensorProduct.assoc_tmul, LinearMap.rTensor_tmul]
          | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
        rw [h1, hlc]
        simp [_root_.TensorProduct.assoc_tmul]
    exact LinearMap.congr_fun hcounit z.val

/-- Underlying tensor formula for the left `L`-coaction on `Coalgebra.cotensorProduct K C V W`. -/
@[simp]
theorem coe_lcoact_cotensorProduct [LeftComodule K L V] [Bicomodule K L C V]
    (z : cotensorProduct K C V W) :
    (cotensorProduct K C V W).subtype.lTensor L
        (LeftComodule.lcoact (R := K) (C := L) z) =
      _root_.TensorProduct.assoc K L V W
        ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W z.val) :=
  coe_lcoactCotensorLinearMap z

/-- Underlying right `L'`-coaction linear map on `Coalgebra.cotensorProduct K C V W`. -/
noncomputable def coactCotensorLinearMap [TauCeti.Comodule K L' W] [Bicomodule K C L' W] :
    cotensorProduct K C V W →ₗ[K] cotensorProduct K C V W ⊗[K] L' :=
  (LinearEquiv.ofInjective ((cotensorProduct K C V W).subtype.rTensor L')
    (rTensor_injective_of_injective _ Subtype.val_injective)).symm.toLinearMap ∘ₗ
    (tensorRightCoact K L' V W ∘ₗ (cotensorProduct K C V W).subtype).codRestrict _
      (fun z ↦ tensorRightCoact_mem_range z.property)

private lemma coe_coactCotensorLinearMap [TauCeti.Comodule K L' W] [Bicomodule K C L' W]
    (z : cotensorProduct K C V W) :
    (cotensorProduct K C V W).subtype.rTensor L' (coactCotensorLinearMap z) =
      (_root_.TensorProduct.assoc K V W L').symm
        ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V z.val) := by
  simp only [coactCotensorLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply]
  rfl

/-- Induced right `L'`-comodule structure on `Coalgebra.cotensorProduct K C V W` when `W` is a
`(C, L')`-bicomodule. -/
noncomputable instance instComoduleCotensorProduct
    [TauCeti.Comodule K L' W] [Bicomodule K C L' W] :
    TauCeti.Comodule K L' (cotensorProduct K C V W) where
  coact := coactCotensorLinearMap
  coassoc := by
    let ι := (cotensorProduct K C V W).subtype
    ext z
    apply rTensor_injective_of_injective (M := L' ⊗[K] L') ι Subtype.val_injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hcomp : ι.rTensor L' ∘ₗ coactCotensorLinearMap (K := K) (C := C) (L' := L') (V := V)
        (W := W) = tensorRightCoact K L' V W ∘ₗ ι := LinearMap.ext coe_coactCotensorLinearMap
    have hL :
        ι.rTensor (L' ⊗[K] L')
            (_root_.TensorProduct.assoc K (cotensorProduct K C V W) L' L'
              ((coactCotensorLinearMap (K := K) (C := C) (L' := L') (V := V) (W := W)).rTensor L'
                (coactCotensorLinearMap z))) =
          _root_.TensorProduct.assoc K (V ⊗[K] W) L' L'
            ((tensorRightCoact K L' V W).rTensor L' (tensorRightCoact K L' V W z.val)) := by
      have hm := LinearMap.congr_fun (rTensor_rTensor_assoc L' L' ι)
        ((coactCotensorLinearMap (K := K) (C := C) (L' := L') (V := V) (W := W)).rTensor L'
          (coactCotensorLinearMap z))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
      rw [hm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, LinearMap.rTensor_comp,
        LinearMap.comp_apply, coe_coactCotensorLinearMap]
      rfl
    have hR :
        ι.rTensor (L' ⊗[K] L')
            ((Coalgebra.comul (R := K) (A := L')).lTensor (cotensorProduct K C V W)
              (coactCotensorLinearMap z)) =
          (Coalgebra.comul (R := K) (A := L')).lTensor (V ⊗[K] W)
            (tensorRightCoact K L' V W z.val) := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, coe_coactCotensorLinearMap]
      rfl
    rw [hL, hR]
    have hassoc :
        (_root_.TensorProduct.assoc K (V ⊗[K] W) L' L').toLinearMap ∘ₗ
            (tensorRightCoact K L' V W).rTensor L' ∘ₗ tensorRightCoact K L' V W =
          (Coalgebra.comul (R := K) (A := L')).lTensor (V ⊗[K] W) ∘ₗ tensorRightCoact K L' V W :=
      _root_.TensorProduct.ext' fun v w ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        conv_lhs => rw [tensorRightCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.lTensor_tmul]
        conv_rhs => rw [tensorRightCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.lTensor_tmul]
        have hrc := congrArg (fun t : W ⊗[K] (L' ⊗[K] L') ↦
          _root_.TensorProduct.assoc K (V ⊗[K] W) L' L'
            ((_root_.TensorProduct.assoc K V W L').symm.rTensor L'
              ((_root_.TensorProduct.assoc K V (W ⊗[K] L') L').symm
                (v ⊗ₜ[K] (_root_.TensorProduct.assoc K W L' L').symm t))))
          (TauCeti.Comodule.coassoc_apply (R := K) (C := L') w)
        have h1 :
            _root_.TensorProduct.assoc K (V ⊗[K] W) L' L'
                ((tensorRightCoact K L' V W).rTensor L'
                  ((_root_.TensorProduct.assoc K V W L').symm
                    (v ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := L') w))) =
              _root_.TensorProduct.assoc K (V ⊗[K] W) L' L'
                ((_root_.TensorProduct.assoc K V W L').symm.rTensor L'
                  ((_root_.TensorProduct.assoc K V (W ⊗[K] L') L').symm
                    (v ⊗ₜ[K] (TauCeti.Comodule.coact (R := K) (C := L') (M := W)).rTensor L'
                      (TauCeti.Comodule.coact (R := K) (C := L') w)))) := by
          generalize TauCeti.Comodule.coact (R := K) (C := L') w = wl
          induction wl using _root_.TensorProduct.inductionOn with
          | tmul w' l' =>
            simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
              tensorRightCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                  LinearMap.lTensor_tmul]
            generalize TauCeti.Comodule.coact (R := K) (C := L') w' = wl'
            induction wl' using _root_.TensorProduct.inductionOn with
            | tmul w'' l'' => simp
            | add x y hx hy => simp only [_root_.TensorProduct.add_tmul,
                _root_.TensorProduct.tmul_add, map_add, hx, hy]
          | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
        have h2 :
            (Coalgebra.comul (R := K) (A := L')).lTensor (V ⊗[K] W)
                ((_root_.TensorProduct.assoc K V W L').symm
                  (v ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := L') w)) =
              _root_.TensorProduct.assoc K (V ⊗[K] W) L' L'
                ((_root_.TensorProduct.assoc K V W L').symm.rTensor L'
                  ((_root_.TensorProduct.assoc K V (W ⊗[K] L') L').symm
                    (v ⊗ₜ[K] (_root_.TensorProduct.assoc K W L' L').symm
                      ((Coalgebra.comul (R := K) (A := L')).lTensor W
                        (TauCeti.Comodule.coact (R := K) (C := L') w))))) := by
          generalize TauCeti.Comodule.coact (R := K) (C := L') w = wl
          induction wl using _root_.TensorProduct.inductionOn with
          | tmul w' l' =>
            simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul]
            generalize Coalgebra.comul (R := K) l' = ll
            induction ll using _root_.TensorProduct.inductionOn with
            | tmul l₁ l₂ => simp
            | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
          | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
        simp only [LinearEquiv.symm_apply_apply] at hrc
        exact (h1.trans hrc).trans h2.symm
    exact LinearMap.congr_fun hassoc z.val
  lTensor_counit_comp_coact := by
    let ι := (cotensorProduct K C V W).subtype
    ext z
    apply rTensor_injective_of_injective (M := K) ι Subtype.val_injective
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
    have hm :
        ι.rTensor K ∘ₗ (Coalgebra.counit (R := K) (A := L')).lTensor (cotensorProduct K C V W) =
          (Coalgebra.counit (R := K) (A := L')).lTensor (V ⊗[K] W) ∘ₗ ι.rTensor L' :=
      _root_.TensorProduct.ext' fun x l ↦ by simp
    have hmz := LinearMap.congr_fun hm (coactCotensorLinearMap z)
    simp only [LinearMap.comp_apply] at hmz
    have hR : ι.rTensor K (z ⊗ₜ[K] (1 : K)) = z.val ⊗ₜ[K] (1 : K) := by simp [ι]
    rw [hmz, coe_coactCotensorLinearMap, hR]
    have hcounit :
        (Coalgebra.counit (R := K) (A := L')).lTensor (V ⊗[K] W) ∘ₗ tensorRightCoact K L' V W =
          (_root_.TensorProduct.mk K (V ⊗[K] W) K).flip 1 :=
      _root_.TensorProduct.ext' fun v w ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorRightCoact,
          LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
        have hrc := congrArg (fun t : W ⊗[K] K ↦
          (_root_.TensorProduct.assoc K V W K).symm (v ⊗ₜ[K] t))
          (TauCeti.Comodule.lTensor_counit_coact (R := K) (C := L') w)
        have h1 :
            (Coalgebra.counit (R := K) (A := L')).lTensor (V ⊗[K] W)
                ((_root_.TensorProduct.assoc K V W L').symm
                  ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V (v ⊗ₜ[K] w))) =
              (_root_.TensorProduct.assoc K V W K).symm
                (v ⊗ₜ[K] ((Coalgebra.counit (R := K) (A := L')).lTensor W
                  (TauCeti.Comodule.coact (R := K) (C := L') w))) := by
          simp only [LinearMap.lTensor_tmul]
          induction TauCeti.Comodule.coact (R := K) (C := L') w using
              _root_.TensorProduct.inductionOn with
          | tmul w' l' =>
            simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul]
          | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
        rw [h1, hrc]
        simp [_root_.TensorProduct.assoc_symm_tmul]
    exact LinearMap.congr_fun hcounit z.val

/-- Underlying tensor formula for the right `L'`-coaction on `Coalgebra.cotensorProduct K C V W`. -/
@[simp]
theorem coe_coact_cotensorProduct [TauCeti.Comodule K L' W] [Bicomodule K C L' W]
    (z : cotensorProduct K C V W) :
    (cotensorProduct K C V W).subtype.rTensor L'
        (TauCeti.Comodule.coact (R := K) (C := L') z) =
      (_root_.TensorProduct.assoc K V W L').symm
        ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V z.val) :=
  coe_coactCotensorLinearMap z

/-- Induced `(L, L')`-bicomodule structure on `Coalgebra.cotensorProduct K C V W` when `V` is an
`(L, C)`-bicomodule and `W` is a `(C, L')`-bicomodule. -/
noncomputable instance instBicomoduleCotensorProduct
    [LeftComodule K L V] [Bicomodule K L C V]
    [TauCeti.Comodule K L' W] [Bicomodule K C L' W] :
    Bicomodule K L L' (cotensorProduct K C V W) where
  bicomodule_compat := by
    let _ := Module.addCommMonoidToAddCommGroup K (M := L')
    let ι := (cotensorProduct K C V W).subtype
    ext z
    apply lTensor_injective_of_injective (M := L) (ι.rTensor L')
      (rTensor_injective_of_injective (M := L') ι Subtype.val_injective)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hL :
        (ι.rTensor L').lTensor L
            (_root_.TensorProduct.assoc K L (cotensorProduct K C V W) L'
              ((LeftComodule.lcoact (R := K) (C := L)
                (M := cotensorProduct K C V W)).rTensor L'
                (TauCeti.Comodule.coact (R := K) (C := L') z))) =
          _root_.TensorProduct.assoc K L (V ⊗[K] W) L'
            ((tensorLeftCoact K L V W).rTensor L' (tensorRightCoact K L' V W z.val)) := by
      have hm := LinearMap.congr_fun (lTensor_rTensor_assoc L (cotensorProduct K C V W) L' ι)
        ((LeftComodule.lcoact (R := K) (C := L)
          (M := cotensorProduct K C V W)).rTensor L'
          (TauCeti.Comodule.coact (R := K) (C := L') z))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
      have hcomp :
          ι.lTensor L ∘ₗ LeftComodule.lcoact (R := K) (C := L)
              (M := cotensorProduct K C V W) =
            tensorLeftCoact K L V W ∘ₗ ι :=
        LinearMap.ext coe_lcoact_cotensorProduct
      rw [hm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, LinearMap.rTensor_comp,
        LinearMap.comp_apply, coe_coact_cotensorProduct]
      rfl
    have hR :
        (ι.rTensor L').lTensor L
            ((TauCeti.Comodule.coact (R := K) (C := L')
              (M := cotensorProduct K C V W)).lTensor L
              (LeftComodule.lcoact (R := K) (C := L) z)) =
          (tensorRightCoact K L' V W).lTensor L (tensorLeftCoact K L V W z.val) := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hcomp :
          ι.rTensor L' ∘ₗ TauCeti.Comodule.coact (R := K) (C := L')
              (M := cotensorProduct K C V W) =
            tensorRightCoact K L' V W ∘ₗ ι :=
        LinearMap.ext coe_coact_cotensorProduct
      rw [hcomp, LinearMap.lTensor_comp, LinearMap.comp_apply, coe_lcoact_cotensorProduct]
      rfl
    rw [hL, hR]
    have hassoc :
        (_root_.TensorProduct.assoc K L (V ⊗[K] W) L').toLinearMap ∘ₗ
            (tensorLeftCoact K L V W).rTensor L' ∘ₗ tensorRightCoact K L' V W =
          (tensorRightCoact K L' V W).lTensor L ∘ₗ tensorLeftCoact K L V W :=
      _root_.TensorProduct.ext' fun v w ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorLeftCoact,
            tensorRightCoact,
          LinearMap.rTensor_comp, LinearMap.lTensor_comp, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul]
        have h1 : ∀ wl : W ⊗[K] L',
            ((LeftComodule.lcoact (R := K) (C := L) (M := V)).rTensor W).rTensor L'
                ((_root_.TensorProduct.assoc K V W L').symm (v ⊗ₜ[K] wl)) =
              (_root_.TensorProduct.assoc K (L ⊗[K] V) W L').symm
                (LeftComodule.lcoact (R := K) (C := L) v ⊗ₜ[K] wl) := fun wl ↦ by
          induction wl using _root_.TensorProduct.inductionOn with
          | tmul w' l' => simp
          | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
        have h2 : ∀ lv : L ⊗[K] V,
            ((TauCeti.Comodule.coact (R := K) (C := L') (M := W)).lTensor V).lTensor L
                (_root_.TensorProduct.assoc K L V W (lv ⊗ₜ[K] w)) =
              _root_.TensorProduct.assoc K L V (W ⊗[K] L')
                (lv ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := L') w) := fun lv ↦ by
          induction lv using _root_.TensorProduct.inductionOn with
          | tmul l v' => simp
          | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
        have h3 : ∀ (lv : L ⊗[K] V) (wl : W ⊗[K] L'),
            _root_.TensorProduct.assoc K L (V ⊗[K] W) L'
                ((_root_.TensorProduct.assoc K L V W).toLinearMap.rTensor L'
                  ((_root_.TensorProduct.assoc K (L ⊗[K] V) W L').symm (lv ⊗ₜ[K] wl))) =
              (_root_.TensorProduct.assoc K V W L').symm.toLinearMap.lTensor L
                (_root_.TensorProduct.assoc K L V (W ⊗[K] L') (lv ⊗ₜ[K] wl)) := by
          intro lv wl
          induction lv using _root_.TensorProduct.inductionOn with
          | tmul l v' =>
            induction wl using _root_.TensorProduct.inductionOn with
            | tmul w' l' => simp
            | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
          | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
        rw [h1, h2, h3]
    exact LinearMap.congr_fun hassoc z.val

/-- `cotensorMap f g` intertwines the induced left `L`-coactions when `f` is left `L`-colinear. -/
theorem lcoact_cotensorMap {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [LeftComodule K L V₁] [TauCeti.Comodule K C V₁]
    [Bicomodule K L C V₁]
    [AddCommGroup V₂] [Module K V₂] [LeftComodule K L V₂] [TauCeti.Comodule K C V₂]
    [Bicomodule K L C V₂]
    [AddCommGroup W₁] [Module K W₁] [LeftComodule K C W₁]
    [AddCommGroup W₂] [Module K W₂] [LeftComodule K C W₂]
    (f : TauCeti.Comodule.Hom K C V₁ V₂) (g : LeftComodHom K C W₁ W₂)
    (hf : f.toLinearMap.lTensor L ∘ₗ LeftComodule.lcoact (R := K) (C := L) (M := V₁) =
      LeftComodule.lcoact (R := K) (C := L) (M := V₂) ∘ₗ f.toLinearMap)
    (z : cotensorProduct K C V₁ W₁) :
    (cotensorMap f g).lTensor L (LeftComodule.lcoact (R := K) (C := L) z) =
      LeftComodule.lcoact (R := K) (C := L) (cotensorMap f g z) := by
  let ι₂ := (cotensorProduct K C V₂ W₂).subtype
  apply lTensor_injective_of_injective ι₂ Subtype.val_injective
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hsub : ι₂ ∘ₗ cotensorMap f g =
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (cotensorProduct K C V₁ W₁).subtype :=
    rfl
  rw [hsub, LinearMap.lTensor_comp, LinearMap.comp_apply, coe_lcoact_cotensorProduct,
    coe_lcoact_cotensorProduct, cotensorMap_apply]
  have hm :
      (_root_.TensorProduct.map f.toLinearMap g.toLinearMap).lTensor L ∘ₗ
          (_root_.TensorProduct.assoc K L V₁ W₁).toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := L) (M := V₁)).rTensor W₁ =
        (_root_.TensorProduct.assoc K L V₂ W₂).toLinearMap ∘ₗ
          (LeftComodule.lcoact (R := K) (C := L) (M := V₂)).rTensor W₂ ∘ₗ
          _root_.TensorProduct.map f.toLinearMap g.toLinearMap := by
    rw [LinearMap.lTensor_def, ← LinearMap.comp_assoc,
      _root_.TensorProduct.map_map_comp_assoc_eq
        (LinearMap.id : L →ₗ[K] L) f.toLinearMap g.toLinearMap,
      LinearMap.comp_assoc, LinearMap.rTensor_comp_map]
    refine congrArg ((_root_.TensorProduct.assoc K L V₂ W₂).toLinearMap.comp ·) ?_
    rw [LinearMap.rTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
      ← LinearMap.lTensor_def, hf]
  have hmz := LinearMap.congr_fun hm z.val
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmz
  exact hmz

/-- `cotensorMap f g` intertwines the induced right `L'`-coactions when `g` is right
`L'`-colinear. -/
theorem coact_cotensorMap {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [TauCeti.Comodule K C V₁]
    [AddCommGroup V₂] [Module K V₂] [TauCeti.Comodule K C V₂]
    [AddCommGroup W₁] [Module K W₁] [LeftComodule K C W₁] [TauCeti.Comodule K L' W₁]
    [Bicomodule K C L' W₁]
    [AddCommGroup W₂] [Module K W₂] [LeftComodule K C W₂] [TauCeti.Comodule K L' W₂]
    [Bicomodule K C L' W₂]
    (f : TauCeti.Comodule.Hom K C V₁ V₂) (g : LeftComodHom K C W₁ W₂)
    (hg : g.toLinearMap.rTensor L' ∘ₗ TauCeti.Comodule.coact (R := K) (C := L') (M := W₁) =
      TauCeti.Comodule.coact (R := K) (C := L') (M := W₂) ∘ₗ g.toLinearMap)
    (z : cotensorProduct K C V₁ W₁) :
    (cotensorMap f g).rTensor L' (TauCeti.Comodule.coact (R := K) (C := L') z) =
      TauCeti.Comodule.coact (R := K) (C := L') (cotensorMap f g z) := by
  let ι₂ := (cotensorProduct K C V₂ W₂).subtype
  apply rTensor_injective_of_injective ι₂ Subtype.val_injective
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hsub : ι₂ ∘ₗ cotensorMap f g =
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (cotensorProduct K C V₁ W₁).subtype :=
    rfl
  rw [hsub, LinearMap.rTensor_comp, LinearMap.comp_apply, coe_coact_cotensorProduct,
    coe_coact_cotensorProduct, cotensorMap_apply]
  have hm :
      (_root_.TensorProduct.map f.toLinearMap g.toLinearMap).rTensor L' ∘ₗ
          (_root_.TensorProduct.assoc K V₁ W₁ L').symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := L') (M := W₁)).lTensor V₁ =
        (_root_.TensorProduct.assoc K V₂ W₂ L').symm.toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := L') (M := W₂)).lTensor V₂ ∘ₗ
          _root_.TensorProduct.map f.toLinearMap g.toLinearMap := by
    rw [LinearMap.rTensor_def, ← LinearMap.comp_assoc,
      _root_.TensorProduct.map_map_comp_assoc_symm_eq
        f.toLinearMap g.toLinearMap (LinearMap.id : L' →ₗ[K] L'),
      LinearMap.comp_assoc, LinearMap.lTensor_comp_map]
    refine congrArg ((_root_.TensorProduct.assoc K V₂ W₂ L').symm.toLinearMap.comp ·) ?_
    rw [LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
      ← LinearMap.rTensor_def, hg]
  have hmz := LinearMap.congr_fun hm z.val
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmz
  exact hmz

end CotensorBicomodule

/-! ### 2. Left counit unitor `cotensorLeftSelfEquiv` and coaction compatibility -/

section CotensorUnitor

section LeftUnitor

variable {R : Type u} {C : Type v} {W : Type w}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup W] [Module R W] [LeftComodule R C W]

/-- For any left `C`-comodule `W`, `lcoact w` lies in `cotensorProduct R C C W`. -/
theorem lcoact_mem_cotensorProduct (w : W) :
    LeftComodule.lcoact (R := R) (C := C) w ∈ cotensorProduct R C C W := by
  rw [mem_cotensorProduct_iff, TauCeti.Comodule.instSelf_coact,
    ← LeftComodule.lcoassoc_apply (R := R) (C := C) w, LinearEquiv.symm_apply_apply]

variable (R C W) in
/-- Canonical `R`-linear left counit equivalence `cotensorProduct R C C W ≃ₗ[R] W` sending
`z ↦ lid ((counit ⊗ id_W)(z))` with inverse `w ↦ lcoact w`. -/
noncomputable def cotensorLeftSelfEquiv : cotensorProduct R C C W ≃ₗ[R] W :=
  LinearEquiv.ofLinearMap
    ((_root_.TensorProduct.lid R W).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := C)).rTensor W ∘ₗ
      (cotensorProduct R C C W).subtype)
    ((LeftComodule.lcoact (R := R) (C := C) (M := W)).codRestrict
      (cotensorProduct R C C W) lcoact_mem_cotensorProduct)
    (LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap]
      exact LeftComodule.lid_rTensor_counit_lcoact (R := R) (C := C) w)
    (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      have hmem := mem_cotensorProduct_iff.mp hz
      rw [TauCeti.Comodule.instSelf_coact] at hmem
      have hmem' :
          (LeftComodule.lcoact (R := R) (C := C) (M := W)).lTensor C z =
            _root_.TensorProduct.assoc R C C W
              ((Coalgebra.comul (R := R) (A := C)).rTensor W z) := by
        rw [hmem, LinearEquiv.apply_symm_apply]
      have hcomm :
          LeftComodule.lcoact (R := R) (C := C) (M := W) ∘ₗ
              (_root_.TensorProduct.lid R W).toLinearMap ∘ₗ
                (Coalgebra.counit (R := R) (A := C)).rTensor W =
            (_root_.TensorProduct.lid R (C ⊗[R] W)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := C)).rTensor (C ⊗[R] W) ∘ₗ
                (LeftComodule.lcoact (R := R) (C := C) (M := W)).lTensor C :=
        _root_.TensorProduct.ext' fun c w ↦ by
          simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
            _root_.TensorProduct.lid_tmul, LinearMap.lTensor_tmul, map_smul]
      have hlid :
          (_root_.TensorProduct.lid R (C ⊗[R] W)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := C)).rTensor (C ⊗[R] W) ∘ₗ
                (_root_.TensorProduct.assoc R C C W).toLinearMap ∘ₗ
                  (Coalgebra.comul (R := R) (A := C)).rTensor W =
            LinearMap.id := by
        have hstep :
            (_root_.TensorProduct.lid R (C ⊗[R] W)).toLinearMap ∘ₗ
                ((Coalgebra.counit (R := R) (A := C)).rTensor (C ⊗[R] W) ∘ₗ
                  (_root_.TensorProduct.assoc R C C W).toLinearMap) =
              ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
                (Coalgebra.counit (R := R) (A := C)).rTensor C).rTensor W :=
          _root_.TensorProduct.ext_threefold fun c₁ c₂ w ↦ by
            simp [_root_.TensorProduct.smul_tmul']
        calc
          (_root_.TensorProduct.lid R (C ⊗[R] W)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := C)).rTensor (C ⊗[R] W) ∘ₗ
                (_root_.TensorProduct.assoc R C C W).toLinearMap ∘ₗ
                  (Coalgebra.comul (R := R) (A := C)).rTensor W
              = ((_root_.TensorProduct.lid R (C ⊗[R] W)).toLinearMap ∘ₗ
                  ((Coalgebra.counit (R := R) (A := C)).rTensor (C ⊗[R] W) ∘ₗ
                    (_root_.TensorProduct.assoc R C C W).toLinearMap)) ∘ₗ
                  (Coalgebra.comul (R := R) (A := C)).rTensor W := by
                simp only [LinearMap.comp_assoc]
          _ = ((_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
                (Coalgebra.counit (R := R) (A := C)).rTensor C ∘ₗ
                  Coalgebra.comul (R := R) (A := C)).rTensor W := by
                rw [hstep, ← LinearMap.rTensor_comp, LinearMap.comp_assoc]
          _ = LinearMap.id := by
                rw [Coalgebra.rTensor_counit_comp_comul]
                exact _root_.TensorProduct.ext' fun c w ↦ by simp
      have h1 := LinearMap.congr_fun hcomm z
      have h2 := LinearMap.congr_fun hlid z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at h1 h2
      change LeftComodule.lcoact (R := R) (C := C)
        (_root_.TensorProduct.lid R W ((Coalgebra.counit (R := R) (A := C)).rTensor W z)) = z
      rw [h1, hmem']
      exact h2)

/-- Definitional unfolding of `Coalgebra.cotensorLeftSelfEquiv`. -/
theorem cotensorLeftSelfEquiv_def :
    cotensorLeftSelfEquiv R C W =
      LinearEquiv.ofLinearMap
        ((_root_.TensorProduct.lid R W).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := C)).rTensor W ∘ₗ
          (cotensorProduct R C C W).subtype)
        ((LeftComodule.lcoact (R := R) (C := C) (M := W)).codRestrict
          (cotensorProduct R C C W) lcoact_mem_cotensorProduct)
        (LinearMap.ext fun w ↦ by
          change (cotensorLeftSelfEquiv R C W) ((cotensorLeftSelfEquiv R C W).symm w) = w
          exact (cotensorLeftSelfEquiv R C W).right_inv w)
        (LinearMap.ext fun z ↦ by
          change (cotensorLeftSelfEquiv R C W).symm ((cotensorLeftSelfEquiv R C W) z) = z
          exact (cotensorLeftSelfEquiv R C W).left_inv z) := (rfl)

/-- Forward evaluation of `Coalgebra.cotensorLeftSelfEquiv`. -/
@[simp, grind =]
theorem cotensorLeftSelfEquiv_apply (z : cotensorProduct R C C W) :
    cotensorLeftSelfEquiv R C W z =
      _root_.TensorProduct.lid R W ((Coalgebra.counit (R := R) (A := C)).rTensor W z.val) := (rfl)

/-- Underlying tensor of `(Coalgebra.cotensorLeftSelfEquiv R C W).symm w`. -/
@[simp, grind =]
theorem coe_cotensorLeftSelfEquiv_symm_apply (w : W) :
    ((cotensorLeftSelfEquiv R C W).symm w : C ⊗[R] W) =
      LeftComodule.lcoact (R := R) (C := C) w := (rfl)

end LeftUnitor

section LeftUnitorCoactionCompat

variable {K : Type u} {C : Type v} {L' : Type x} {W : Type z}
  [Field K]
  [AddCommGroup C] [Module K C] [Coalgebra K C]
  [AddCommMonoid L'] [Module K L'] [Coalgebra K L']
  [AddCommGroup W] [Module K W] [LeftComodule K C W]

/-- `(cotensorLeftSelfEquiv K C W).symm` intertwines `lcoact` on `W` with the induced left
`C`-coaction on `C □_C W`. -/
theorem cotensorLeftSelfEquiv_symm_lcoact (w : W) :
    (cotensorLeftSelfEquiv K C W).symm.toLinearMap.lTensor C
        (LeftComodule.lcoact (R := K) (C := C) w) =
      LeftComodule.lcoact (R := K) (C := C) ((cotensorLeftSelfEquiv K C W).symm w) := by
  let ι := (cotensorProduct K C C W).subtype
  apply lTensor_injective_of_injective ι Subtype.val_injective
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, coe_lcoact_cotensorProduct,
    coe_cotensorLeftSelfEquiv_symm_apply]
  have hcomp : ι ∘ₗ (cotensorLeftSelfEquiv K C W).symm.toLinearMap =
      LeftComodule.lcoact (R := K) (C := C) (M := W) :=
    LinearMap.ext coe_cotensorLeftSelfEquiv_symm_apply
  rw [hcomp, LeftComodule.lcoact_self, ← LeftComodule.lcoassoc_apply]

/-- `cotensorLeftSelfEquiv K C W` intertwines the induced left `C`-coaction on `C □_C W` with
`lcoact` on `W`. -/
theorem cotensorLeftSelfEquiv_lcoact (z : cotensorProduct K C C W) :
    (cotensorLeftSelfEquiv K C W).toLinearMap.lTensor C
        (LeftComodule.lcoact (R := K) (C := C) z) =
      LeftComodule.lcoact (R := K) (C := C) (cotensorLeftSelfEquiv K C W z) := by
  have hz : z = (cotensorLeftSelfEquiv K C W).symm (cotensorLeftSelfEquiv K C W z) :=
    ((cotensorLeftSelfEquiv K C W).symm_apply_apply z).symm
  conv_lhs => rw [hz, ← cotensorLeftSelfEquiv_symm_lcoact]
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hid : (cotensorLeftSelfEquiv K C W).toLinearMap ∘ₗ
      (cotensorLeftSelfEquiv K C W).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorLeftSelfEquiv K C W).apply_symm_apply
  rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]

/-- `(cotensorLeftSelfEquiv K C W).symm` intertwines the right `L'`-coaction on `W` with the
induced right `L'`-coaction on `C □_C W`. -/
theorem cotensorLeftSelfEquiv_symm_coact [TauCeti.Comodule K L' W] [Bicomodule K C L' W] (w : W) :
    (cotensorLeftSelfEquiv K C W).symm.toLinearMap.rTensor L'
        (TauCeti.Comodule.coact (R := K) (C := L') w) =
      TauCeti.Comodule.coact (R := K) (C := L') ((cotensorLeftSelfEquiv K C W).symm w) := by
  let ι := (cotensorProduct K C C W).subtype
  apply rTensor_injective_of_injective (M := L') ι Subtype.val_injective
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, coe_coact_cotensorProduct,
    coe_cotensorLeftSelfEquiv_symm_apply]
  have hcomp : ι ∘ₗ (cotensorLeftSelfEquiv K C W).symm.toLinearMap =
      LeftComodule.lcoact (R := K) (C := C) (M := W) :=
    LinearMap.ext coe_cotensorLeftSelfEquiv_symm_apply
  rw [hcomp, ← Bicomodule.bicomodule_compat_apply (R := K) (L := C) (K := L') w,
    LinearEquiv.symm_apply_apply]

/-- `cotensorLeftSelfEquiv K C W` intertwines the induced right `L'`-coaction on `C □_C W` with
the right `L'`-coaction on `W`. -/
theorem cotensorLeftSelfEquiv_coact [TauCeti.Comodule K L' W] [Bicomodule K C L' W]
    (z : cotensorProduct K C C W) :
    (cotensorLeftSelfEquiv K C W).toLinearMap.rTensor L'
        (TauCeti.Comodule.coact (R := K) (C := L') z) =
      TauCeti.Comodule.coact (R := K) (C := L') (cotensorLeftSelfEquiv K C W z) := by
  have hz : z = (cotensorLeftSelfEquiv K C W).symm (cotensorLeftSelfEquiv K C W z) :=
    ((cotensorLeftSelfEquiv K C W).symm_apply_apply z).symm
  conv_lhs => rw [hz, ← cotensorLeftSelfEquiv_symm_coact]
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hid : (cotensorLeftSelfEquiv K C W).toLinearMap ∘ₗ
      (cotensorLeftSelfEquiv K C W).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorLeftSelfEquiv K C W).apply_symm_apply
  rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]

end LeftUnitorCoactionCompat

section RightUnitorCoactionCompat

variable {K : Type u} {C : Type v} {L : Type w} {V : Type y}
  [Field K]
  [AddCommGroup C] [Module K C] [Coalgebra K C]
  [AddCommMonoid L] [Module K L] [Coalgebra K L]
  [AddCommGroup V] [Module K V] [TauCeti.Comodule K C V]

/-- `cotensorSelfEquiv K C V` intertwines the right `C`-coaction on `V` with the induced right
`C`-coaction on `V □_C C`. -/
theorem cotensorSelfEquiv_rightCoact (v : V) :
    (cotensorSelfEquiv K C V).toLinearMap.rTensor C
        (TauCeti.Comodule.coact (R := K) (C := C) v) =
      TauCeti.Comodule.coact (R := K) (C := C) (cotensorSelfEquiv K C V v) := by
  let ι := (cotensorProduct K C V C).subtype
  apply rTensor_injective_of_injective ι Subtype.val_injective
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, coe_coact_cotensorProduct,
    coe_cotensorSelfEquiv_apply]
  have hcomp : ι ∘ₗ (cotensorSelfEquiv K C V).toLinearMap =
      TauCeti.Comodule.coact (R := K) (C := C) (M := V) :=
    LinearMap.ext coe_cotensorSelfEquiv_apply
  rw [hcomp, TauCeti.Comodule.instSelf_coact, ← TauCeti.Comodule.coassoc_apply,
    LinearEquiv.symm_apply_apply]

/-- `(cotensorSelfEquiv K C V).symm` intertwines the induced right `C`-coaction on `V □_C C` with
the right `C`-coaction on `V`. -/
theorem cotensorSelfEquiv_symm_rightCoact (z : cotensorProduct K C V C) :
    (cotensorSelfEquiv K C V).symm.toLinearMap.rTensor C
        (TauCeti.Comodule.coact (R := K) (C := C) z) =
      TauCeti.Comodule.coact (R := K) (C := C) ((cotensorSelfEquiv K C V).symm z) := by
  have hz : z = cotensorSelfEquiv K C V ((cotensorSelfEquiv K C V).symm z) :=
    ((cotensorSelfEquiv K C V).apply_symm_apply z).symm
  conv_lhs => rw [hz, ← cotensorSelfEquiv_rightCoact]
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hid : (cotensorSelfEquiv K C V).symm.toLinearMap ∘ₗ
      (cotensorSelfEquiv K C V).toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorSelfEquiv K C V).symm_apply_apply
  rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]

/-- `cotensorSelfEquiv K C V` intertwines the left `L`-coaction on `V` with the induced left
`L`-coaction on `V □_C C`. -/
theorem cotensorSelfEquiv_lcoact [LeftComodule K L V] [Bicomodule K L C V] (v : V) :
    (cotensorSelfEquiv K C V).toLinearMap.lTensor L
        (LeftComodule.lcoact (R := K) (C := L) v) =
      LeftComodule.lcoact (R := K) (C := L) (cotensorSelfEquiv K C V v) := by
  let ι := (cotensorProduct K C V C).subtype
  apply lTensor_injective_of_injective ι Subtype.val_injective
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, coe_lcoact_cotensorProduct,
    coe_cotensorSelfEquiv_apply]
  have hcomp : ι ∘ₗ (cotensorSelfEquiv K C V).toLinearMap =
      TauCeti.Comodule.coact (R := K) (C := C) (M := V) :=
    LinearMap.ext coe_cotensorSelfEquiv_apply
  rw [hcomp, Bicomodule.bicomodule_compat_apply (R := K) (L := L) (K := C) v]

/-- `(cotensorSelfEquiv K C V).symm` intertwines the induced left `L`-coaction on `V □_C C` with
the left `L`-coaction on `V`. -/
theorem cotensorSelfEquiv_symm_lcoact [LeftComodule K L V] [Bicomodule K L C V]
    (z : cotensorProduct K C V C) :
    (cotensorSelfEquiv K C V).symm.toLinearMap.lTensor L
        (LeftComodule.lcoact (R := K) (C := L) z) =
      LeftComodule.lcoact (R := K) (C := L) ((cotensorSelfEquiv K C V).symm z) := by
  have hz : z = cotensorSelfEquiv K C V ((cotensorSelfEquiv K C V).symm z) :=
    ((cotensorSelfEquiv K C V).apply_symm_apply z).symm
  conv_lhs => rw [hz, ← cotensorSelfEquiv_lcoact]
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hid : (cotensorSelfEquiv K C V).symm.toLinearMap ∘ₗ
      (cotensorSelfEquiv K C V).toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorSelfEquiv K C V).symm_apply_apply
  rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]

end RightUnitorCoactionCompat

end CotensorUnitor

end Coalgebra
