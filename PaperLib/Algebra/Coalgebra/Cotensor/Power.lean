module

public import PaperLib.Algebra.Coalgebra.Cotensor.Associativity

/-!
# Iterated Cotensor Powers and Deconcatenation Splits

This module constructs the `n`-fold iterated cotensor powers `Coalgebra.cotensorPower K S M n` of
an `(S, S)`-bicomodule `M` over a `K`-coalgebra `S` (with `K` a field), together with their
induced `(S, S)`-bicomodule structures, low-degree linear equivalences, and coassociative,
counital deconcatenation splits `Coalgebra.cotensorSplit K S M i j`:

1. **Iterated cotensor powers**:
   - `Coalgebra.cotensorPower K S M n`: `0`-th power isomorphic to `S` via
     `Coalgebra.cotensorPowerZeroEquiv` and `(n + 1)`-st power isomorphic to
     `cotensorProduct K S M (cotensorPower K S M n)` via `Coalgebra.cotensorPowerSuccEquiv`,
     carrying `(S, S)`-bicomodule structures for all `n : ℕ`.
   - `Coalgebra.cotensorPowerOneEquiv` (`cotensorPower K S M 1 ≃ₗ[K] M`) and degree-cast
     equivalences `Coalgebra.cotensorPowerCongr`, all intertwining left and right `S`-coactions.
2. **Deconcatenation splits**:
   - `Coalgebra.cotensorSplit K S M i j`: linear maps
     `cotensorPower K S M (i + j) →ₗ[K] cotensorPower K S M i ⊗[K] cotensorPower K S M j` landing
     in `cotensorProduct K S (cotensorPower K S M i) (cotensorPower K S M j)` and intertwining
     left and right `S`-coactions.
   - `Coalgebra.lid_counit_cotensorSplit_zero`, `Coalgebra.rid_counit_cotensorSplit_zero`,
     `Coalgebra.cotensorSplit_one_succ`, and `Coalgebra.cotensorSplit_coassoc`: left/right
     counitality, degree-`(1, n)` projection compatibility, and coassociativity.

The direct-sum cotensor coalgebra `Coalgebra.CotensorCoalgebra K S M` and its pointedness are
developed in `PaperLib.Algebra.Coalgebra.Cotensor.Coalgebra`, and Radford's universal property
is developed in `PaperLib.Algebra.Coalgebra.Cotensor.Cofree`.

## Main declarations

- `Coalgebra.cotensorPower`, `Coalgebra.cotensorPowerZeroEquiv`, `Coalgebra.cotensorPowerSuccEquiv`,
  `Coalgebra.cotensorPowerOneEquiv`, `Coalgebra.cotensorPowerCongr`: iterated cotensor powers and
  canonical equivalences with left and right `S`-coaction equivariance.
- `Coalgebra.cotensorSplit`, `Coalgebra.cotensorSplit_mem_cotensorProduct`,
  `Coalgebra.cotensorSplit_lcoact`, `Coalgebra.cotensorSplit_coact`,
  `Coalgebra.cotensorSplit_one`, `Coalgebra.cotensorSplit_one_succ`,
  `Coalgebra.cotensorSplit_one_injective`, `Coalgebra.lid_counit_cotensorSplit_zero`,
  `Coalgebra.rid_counit_cotensorSplit_zero`, `Coalgebra.cotensorSplit_coassoc`,
  `Coalgebra.cotensorSplit_coassoc_apply`: deconcatenation splits and their comodule, counital, and
  coassociative laws.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct DirectSum

namespace Coalgebra

universe u v w x

section TensorHelpers

private lemma rTensor_injective {K A B M : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommMonoid M] [Module K M] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.rTensor M) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine Function.LeftInverse.injective (g := g.rTensor M) fun z ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg, LinearMap.rTensor_id,
    LinearMap.id_apply]

private lemma lTensor_injective {K A B M : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommMonoid M] [Module K M] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.lTensor M) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine Function.LeftInverse.injective (g := g.lTensor M) fun z ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id,
    LinearMap.id_apply]

private lemma lTensor_rTensor_assoc {R : Type*} [CommSemiring R] (A B C : Type*) {D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : B →ₗ[R] D) :
    (f.rTensor C).lTensor A ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R A D C).toLinearMap ∘ₗ (f.lTensor A).rTensor C :=
  _root_.TensorProduct.map_map_comp_assoc_eq
    (LinearMap.id : A →ₗ[R] A) f (LinearMap.id : C →ₗ[R] C)

private lemma lTensor_lTensor_assoc {R : Type*} [CommSemiring R] (A B : Type*) {C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : C →ₗ[R] D) :
    (f.lTensor B).lTensor A ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R A B D).toLinearMap ∘ₗ f.lTensor (A ⊗[R] B) := by
  simpa only [LinearMap.lTensor_def, _root_.TensorProduct.map_id] using
    _root_.TensorProduct.map_map_comp_assoc_eq
      (LinearMap.id : A →ₗ[R] A) (LinearMap.id : B →ₗ[R] B) f

private lemma rTensor_rTensor_assoc {R : Type*} [CommSemiring R] (B C : Type*) {A D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : A →ₗ[R] D) :
    f.rTensor (B ⊗[R] C) ∘ₗ (_root_.TensorProduct.assoc R A B C).toLinearMap =
      (_root_.TensorProduct.assoc R D B C).toLinearMap ∘ₗ (f.rTensor B).rTensor C :=
  _root_.TensorProduct.ext_threefold fun _ _ _ ↦ rfl

private lemma rTensor_lTensor_assoc_symm {R : Type*} [CommSemiring R] (A B C : Type*) {D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : B →ₗ[R] D) :
    (f.lTensor A).rTensor C ∘ₗ (_root_.TensorProduct.assoc R A B C).symm.toLinearMap =
      (_root_.TensorProduct.assoc R A D C).symm.toLinearMap ∘ₗ (f.rTensor C).lTensor A :=
  _root_.TensorProduct.map_map_comp_assoc_symm_eq
    (LinearMap.id : A →ₗ[R] A) f (LinearMap.id : C →ₗ[R] C)

private lemma lTensor_tensor_assoc_symm {R : Type*} [CommSemiring R] (A B : Type*) {C D : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] (f : C →ₗ[R] D) :
    f.lTensor (A ⊗[R] B) ∘ₗ (_root_.TensorProduct.assoc R A B C).symm.toLinearMap =
      (_root_.TensorProduct.assoc R A B D).symm.toLinearMap ∘ₗ (f.lTensor B).lTensor A := by
  simpa only [LinearMap.lTensor_def, _root_.TensorProduct.map_id] using
    _root_.TensorProduct.map_map_comp_assoc_symm_eq
      (LinearMap.id : A →ₗ[R] A) (LinearMap.id : B →ₗ[R] B) f

private lemma pentagon_assoc_symm {R : Type*} [CommSemiring R] (A B C D : Type*)
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] :
    (_root_.TensorProduct.assoc R (A ⊗[R] B) C D).toLinearMap ∘ₗ
        (_root_.TensorProduct.assoc R A B C).symm.toLinearMap.rTensor D ∘ₗ
        (_root_.TensorProduct.assoc R A (B ⊗[R] C) D).symm.toLinearMap =
      (_root_.TensorProduct.assoc R A B (C ⊗[R] D)).symm.toLinearMap ∘ₗ
        (_root_.TensorProduct.assoc R B C D).toLinearMap.lTensor A := by
  refine _root_.TensorProduct.ext' fun a u ↦ ?_
  induction u using _root_.TensorProduct.inductionOn with
  | tmul bc d =>
    induction bc using _root_.TensorProduct.inductionOn with
    | tmul b c => rfl
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add, map_add, hx₁, hx₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [_root_.TensorProduct.tmul_add, map_add, hu₁, hu₂]

end TensorHelpers

/-! ### 1. Iterated cotensor powers and deconcatenation splits -/

section CotensorPower

/-- Left `S`-comodule structure on `ULift S` transported along `ULift.moduleEquiv`. -/
@[expose, instance_reducible]
noncomputable def uliftLeftComodule (K : Type u) (S : Type v)
    [CommRing K] [AddCommGroup S] [Module K S] [Coalgebra K S] :
    LeftComodule K S (ULift.{w, v} S) where
  lcoact := (ULift.moduleEquiv.{u, v, w}.symm.toLinearMap).lTensor S ∘ₗ
    Coalgebra.comul (R := K) (A := S) ∘ₗ ULift.moduleEquiv.{u, v, w}.toLinearMap
  lcoassoc := by
    ext x
    let e : ULift.{w, v} S ≃ₗ[K] S := ULift.moduleEquiv.{u, v, w}
    have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ULift.moduleEquiv_apply]
    have h1 :
        (Coalgebra.comul (R := K) (A := S)).rTensor (ULift.{w, v} S)
            (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down)) =
          e.symm.toLinearMap.lTensor (S ⊗[K] S)
            ((Coalgebra.comul (R := K) (A := S)).rTensor S
              (Coalgebra.comul (R := K) x.down)) := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    have h2 :
        _root_.TensorProduct.assoc K S S (ULift.{w, v} S)
            (e.symm.toLinearMap.lTensor (S ⊗[K] S)
              ((Coalgebra.comul (R := K) (A := S)).rTensor S
                (Coalgebra.comul (R := K) x.down))) =
          (e.symm.toLinearMap.lTensor S).lTensor S
            (_root_.TensorProduct.assoc K S S S
              ((Coalgebra.comul (R := K) (A := S)).rTensor S
                (Coalgebra.comul (R := K) x.down))) := by
      have hm := LinearMap.congr_fun
        (lTensor_lTensor_assoc (R := K) S S e.symm.toLinearMap)
        ((Coalgebra.comul (R := K) (A := S)).rTensor S (Coalgebra.comul (R := K) x.down))
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hm.symm
    change _root_.TensorProduct.assoc K S S (ULift.{w, v} S)
        ((Coalgebra.comul (R := K) (A := S)).rTensor (ULift.{w, v} S)
          (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down))) =
      (e.symm.toLinearMap.lTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
          e.toLinearMap).lTensor S
        (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down))
    rw [h1, h2, Coalgebra.coassoc_apply,
      ← LinearMap.comp_apply (LinearMap.lTensor S (LinearMap.lTensor S e.symm.toLinearMap)),
      ← LinearMap.lTensor_comp]
    have hR :
        (e.symm.toLinearMap.lTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
            e.toLinearMap).lTensor S
          (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down)) =
        ((e.symm.toLinearMap.lTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
            e.toLinearMap) ∘ₗ e.symm.toLinearMap).lTensor S (Coalgebra.comul (R := K) x.down) := by
      rw [← LinearMap.comp_apply (LinearMap.lTensor S _), ← LinearMap.lTensor_comp]
    rw [hR, LinearMap.comp_assoc, LinearMap.comp_assoc, hid, LinearMap.comp_id]
  lcounit := by
    ext x
    let e : ULift.{w, v} S ≃ₗ[K] S := ULift.moduleEquiv.{u, v, w}
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.mk_apply,
      ULift.moduleEquiv_apply]
    change (Coalgebra.counit (R := K) (A := S)).rTensor (ULift.{w, v} S)
        (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down)) = 1 ⊗ₜ[K] x
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
      Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul]
    rfl

/-- Right `S`-comodule structure on `ULift S` transported along `ULift.moduleEquiv`. -/
@[expose, instance_reducible]
noncomputable def uliftComodule (K : Type u) (S : Type v)
    [CommRing K] [AddCommGroup S] [Module K S] [Coalgebra K S] :
    TauCeti.Comodule K S (ULift.{w, v} S) where
  coact := (ULift.moduleEquiv.{u, v, w}.symm.toLinearMap).rTensor S ∘ₗ
    Coalgebra.comul (R := K) (A := S) ∘ₗ ULift.moduleEquiv.{u, v, w}.toLinearMap
  coassoc := by
    ext x
    let e : ULift.{w, v} S ≃ₗ[K] S := ULift.moduleEquiv.{u, v, w}
    have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ULift.moduleEquiv_apply]
    change _root_.TensorProduct.assoc K (ULift.{w, v} S) S S
        ((e.symm.toLinearMap.rTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
            e.toLinearMap).rTensor S
          (e.symm.toLinearMap.rTensor S (Coalgebra.comul (R := K) x.down))) =
      (Coalgebra.comul (R := K) (A := S)).lTensor (ULift.{w, v} S)
        (e.symm.toLinearMap.rTensor S (Coalgebra.comul (R := K) x.down))
    rw [← LinearMap.comp_apply _ (e.symm.toLinearMap.rTensor S), ← LinearMap.rTensor_comp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hid, LinearMap.comp_id, LinearMap.rTensor_comp,
      LinearMap.comp_apply]
    have h2 := LinearMap.congr_fun
      (rTensor_rTensor_assoc (R := K) S S e.symm.toLinearMap)
      ((Coalgebra.comul (R := K) (A := S)).rTensor S (Coalgebra.comul (R := K) x.down))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [← h2, Coalgebra.coassoc_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  lTensor_counit_comp_coact := by
    ext x
    let e : ULift.{w, v} S ≃ₗ[K] S := ULift.moduleEquiv.{u, v, w}
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
      _root_.TensorProduct.mk_apply, ULift.moduleEquiv_apply]
    change (Coalgebra.counit (R := K) (A := S)).lTensor (ULift.{w, v} S)
        (e.symm.toLinearMap.rTensor S (Coalgebra.comul (R := K) x.down)) = x ⊗ₜ[K] 1
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul]
    rfl

/-- `(S, S)`-bicomodule structure on `ULift S` transported along `ULift.moduleEquiv`. -/
theorem uliftBicomodule (K : Type u) (S : Type v)
    [CommRing K] [AddCommGroup S] [Module K S] [Coalgebra K S] :
    let _ := uliftLeftComodule.{u, v, w} K S
    let _ := uliftComodule.{u, v, w} K S
    Bicomodule K S S (ULift.{w, v} S) :=
  let _ := uliftLeftComodule.{u, v, w} K S
  let _ := uliftComodule.{u, v, w} K S
  { bicomodule_compat := by
      ext x
      let e : ULift.{w, v} S ≃ₗ[K] S := ULift.moduleEquiv.{u, v, w}
      have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext e.apply_symm_apply
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      change _root_.TensorProduct.assoc K S (ULift.{w, v} S) S
          ((e.symm.toLinearMap.lTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
              e.toLinearMap).rTensor S
            (e.symm.toLinearMap.rTensor S (Coalgebra.comul (R := K) x.down))) =
        (e.symm.toLinearMap.rTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
            e.toLinearMap).lTensor S
          (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down))
      have hL :
          ((e.symm.toLinearMap.lTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
              e.toLinearMap).rTensor S
            (e.symm.toLinearMap.rTensor S (Coalgebra.comul (R := K) x.down))) =
          (e.symm.toLinearMap.lTensor S).rTensor S
            ((Coalgebra.comul (R := K) (A := S)).rTensor S (Coalgebra.comul (R := K) x.down)) := by
        rw [← LinearMap.comp_apply _ (e.symm.toLinearMap.rTensor S), ← LinearMap.rTensor_comp,
          LinearMap.comp_assoc, LinearMap.comp_assoc, hid, LinearMap.comp_id,
          LinearMap.rTensor_comp, LinearMap.comp_apply]
      have hR :
          ((e.symm.toLinearMap.rTensor S ∘ₗ Coalgebra.comul (R := K) (A := S) ∘ₗ
              e.toLinearMap).lTensor S
            (e.symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) x.down))) =
          (e.symm.toLinearMap.rTensor S).lTensor S
            ((Coalgebra.comul (R := K) (A := S)).lTensor S (Coalgebra.comul (R := K) x.down)) := by
        rw [← LinearMap.comp_apply _ (e.symm.toLinearMap.lTensor S), ← LinearMap.lTensor_comp,
          LinearMap.comp_assoc, LinearMap.comp_assoc, hid, LinearMap.comp_id,
          LinearMap.lTensor_comp, LinearMap.comp_apply]
      rw [hL, hR]
      have hassoc := LinearMap.congr_fun
        (lTensor_rTensor_assoc (R := K) S S S e.symm.toLinearMap)
        ((Coalgebra.comul (R := K) (A := S)).rTensor S (Coalgebra.comul (R := K) x.down))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hassoc
      rw [← hassoc, Coalgebra.coassoc_apply] }

/-- Recursive bundle constructing `cotensorPower K S M n` together with its `AddCommGroup`,
`Module K`, `LeftComodule K S`, `TauCeti.Comodule K S`, and `Bicomodule K S S` instances. -/
@[expose] noncomputable def cotensorPowerTower (K : Type u) (S : Type v) (M : Type w)
    [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
    [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M]
    [Bicomodule K S S M] :
    ℕ → Σ' (A : Type (max v w)) (_ : AddCommGroup A) (_ : Module K A)
      (_ : LeftComodule K S A) (_ : TauCeti.Comodule K S A), Bicomodule K S S A
  | 0 => ⟨ULift.{w, v} S, inferInstance, inferInstance,
      uliftLeftComodule.{u, v, w} K S, uliftComodule.{u, v, w} K S,
      uliftBicomodule.{u, v, w} K S⟩
  | n + 1 =>
    let prev := cotensorPowerTower K S M n
    let _ := prev.2.1
    let _ := prev.2.2.1
    let _ := prev.2.2.2.1
    let _ := prev.2.2.2.2.1
    let _ := prev.2.2.2.2.2
    ⟨cotensorProduct K S M prev.1, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance⟩

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M]
  [Bicomodule K S S M]

/-- The `n`-fold iterated cotensor power `M □_S ⋯ □_S M` of an `(S, S)`-bicomodule `M`,
with `0`-th power isomorphic to `S` and `(n + 1)`-st power isomorphic to
`cotensorProduct K S M (cotensorPower K S M n)`. -/
noncomputable abbrev cotensorPower (n : ℕ) : Type (max v w) :=
  (cotensorPowerTower K S M n).1

/-- Additive commutative group structure on `cotensorPower K S M n`. -/
noncomputable instance instAddCommGroupCotensorPower (n : ℕ) :
    AddCommGroup (cotensorPower K S M n) :=
  (cotensorPowerTower K S M n).2.1

/-- `K`-module structure on `cotensorPower K S M n`. -/
noncomputable instance instModuleCotensorPower (n : ℕ) :
    Module K (cotensorPower K S M n) :=
  (cotensorPowerTower K S M n).2.2.1

/-- Left `S`-comodule structure on `cotensorPower K S M n`. -/
noncomputable instance instLeftComoduleCotensorPower (n : ℕ) :
    LeftComodule K S (cotensorPower K S M n) :=
  (cotensorPowerTower K S M n).2.2.2.1

/-- Right `S`-comodule structure on `cotensorPower K S M n`. -/
noncomputable instance instComoduleCotensorPower (n : ℕ) :
    TauCeti.Comodule K S (cotensorPower K S M n) :=
  (cotensorPowerTower K S M n).2.2.2.2.1

/-- `(S, S)`-bicomodule structure on `cotensorPower K S M n`. -/
noncomputable instance instBicomoduleCotensorPower (n : ℕ) :
    Bicomodule K S S (cotensorPower K S M n) :=
  (cotensorPowerTower K S M n).2.2.2.2.2

/-- Canonical `K`-linear equivalence `cotensorPower K S M 0 ≃ₗ[K] S`. -/
noncomputable def cotensorPowerZeroEquiv : cotensorPower K S M 0 ≃ₗ[K] S :=
  ULift.moduleEquiv

/-- Canonical `K`-linear equivalence
`cotensorPower K S M (n + 1) ≃ₗ[K] cotensorProduct K S M (cotensorPower K S M n)`. -/
noncomputable def cotensorPowerSuccEquiv (n : ℕ) :
    cotensorPower K S M (n + 1) ≃ₗ[K] cotensorProduct K S M (cotensorPower K S M n) :=
  LinearEquiv.refl K (cotensorPower K S M (n + 1))

variable {K S M}

/-- `cotensorPowerSuccEquiv K S M n` intertwines left `S`-coactions. -/
theorem cotensorPowerSuccEquiv_lcoact (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    (cotensorPowerSuccEquiv K S M n).toLinearMap.lTensor S
        (LeftComodule.lcoact (R := K) (C := S) x) =
      LeftComodule.lcoact (R := K) (C := S) (cotensorPowerSuccEquiv K S M n x) := by
  change LinearMap.id.lTensor S _ = _
  rw [LinearMap.lTensor_id, LinearMap.id_apply]
  rfl

/-- `(cotensorPowerSuccEquiv K S M n).symm` intertwines left `S`-coactions. -/
theorem cotensorPowerSuccEquiv_symm_lcoact (n : ℕ)
    (x : cotensorProduct K S M (cotensorPower K S M n)) :
    (cotensorPowerSuccEquiv K S M n).symm.toLinearMap.lTensor S
        (LeftComodule.lcoact (R := K) (C := S) x) =
      LeftComodule.lcoact (R := K) (C := S) ((cotensorPowerSuccEquiv K S M n).symm x) := by
  change LinearMap.id.lTensor S _ = _
  rw [LinearMap.lTensor_id, LinearMap.id_apply]
  rfl

/-- `cotensorPowerSuccEquiv K S M n` intertwines right `S`-coactions. -/
theorem cotensorPowerSuccEquiv_coact (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    (cotensorPowerSuccEquiv K S M n).toLinearMap.rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S) x) =
      TauCeti.Comodule.coact (R := K) (C := S) (cotensorPowerSuccEquiv K S M n x) := by
  change LinearMap.id.rTensor S _ = _
  rw [LinearMap.rTensor_id, LinearMap.id_apply]
  rfl

/-- `(cotensorPowerSuccEquiv K S M n).symm` intertwines right `S`-coactions. -/
theorem cotensorPowerSuccEquiv_symm_coact (n : ℕ)
    (x : cotensorProduct K S M (cotensorPower K S M n)) :
    (cotensorPowerSuccEquiv K S M n).symm.toLinearMap.rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S) x) =
      TauCeti.Comodule.coact (R := K) (C := S) ((cotensorPowerSuccEquiv K S M n).symm x) := by
  change LinearMap.id.rTensor S _ = _
  rw [LinearMap.rTensor_id, LinearMap.id_apply]
  rfl

/-- `cotensorPowerZeroEquiv K S M` intertwines the left `S`-coaction on `cotensorPower K S M 0`
with `Coalgebra.comul` on `S`. -/
theorem cotensorPowerZeroEquiv_lcoact (x : cotensorPower K S M 0) :
    (cotensorPowerZeroEquiv K S M).toLinearMap.lTensor S
        (LeftComodule.lcoact (R := K) (C := S) x) =
      Coalgebra.comul (R := K) (cotensorPowerZeroEquiv K S M x) := by
  change ((cotensorPowerZeroEquiv K S M).toLinearMap.lTensor S ∘ₗ
    (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor S)
      (Coalgebra.comul (R := K) x.down) = _
  rw [← LinearMap.lTensor_comp]
  have hid : (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorPowerZeroEquiv K S M).apply_symm_apply
  rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
  rfl

/-- `(cotensorPowerZeroEquiv K S M).symm` intertwines `Coalgebra.comul` on `S` with the left
`S`-coaction on `cotensorPower K S M 0`. -/
theorem cotensorPowerZeroEquiv_symm_lcoact (s : S) :
    (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor S (Coalgebra.comul (R := K) s) =
      LeftComodule.lcoact (R := K) (C := S) ((cotensorPowerZeroEquiv K S M).symm s) := (rfl)

/-- `cotensorPowerZeroEquiv K S M` intertwines the right `S`-coaction on `cotensorPower K S M 0`
with `Coalgebra.comul` on `S`. -/
theorem cotensorPowerZeroEquiv_coact (x : cotensorPower K S M 0) :
    (cotensorPowerZeroEquiv K S M).toLinearMap.rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S) x) =
      Coalgebra.comul (R := K) (cotensorPowerZeroEquiv K S M x) := by
  change ((cotensorPowerZeroEquiv K S M).toLinearMap.rTensor S ∘ₗ
    (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor S)
      (Coalgebra.comul (R := K) x.down) = _
  rw [← LinearMap.rTensor_comp]
  have hid : (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorPowerZeroEquiv K S M).apply_symm_apply
  rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]
  rfl

/-- `(cotensorPowerZeroEquiv K S M).symm` intertwines `Coalgebra.comul` on `S` with the right
`S`-coaction on `cotensorPower K S M 0`. -/
theorem cotensorPowerZeroEquiv_symm_coact (s : S) :
    (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor S (Coalgebra.comul (R := K) s) =
      TauCeti.Comodule.coact (R := K) (C := S) ((cotensorPowerZeroEquiv K S M).symm s) := (rfl)

variable (K S M)

private noncomputable def zeroLeftComodHom :
    LeftComodHom K S (cotensorPower K S M 0) S where
  toLinearMap := (cotensorPowerZeroEquiv K S M).toLinearMap
  map_lcoact' := LinearMap.ext (cotensorPowerZeroEquiv_lcoact (K := K) (S := S) (M := M))

private noncomputable def zeroLeftComodHomSymm :
    LeftComodHom K S S (cotensorPower K S M 0) where
  toLinearMap := (cotensorPowerZeroEquiv K S M).symm.toLinearMap
  map_lcoact' := LinearMap.ext (cotensorPowerZeroEquiv_symm_lcoact (K := K) (S := S) (M := M))

private noncomputable def cotensorPowerOneToSelfEquiv :
    cotensorPower K S M 1 ≃ₗ[K] cotensorProduct K S M S where
  toFun x := cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHom K S M)
    (cotensorPowerSuccEquiv K S M 0 x)
  invFun y := (cotensorPowerSuccEquiv K S M 0).symm
    (cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHomSymm K S M) y)
  map_add' x₁ x₂ := by simp only [map_add]
  map_smul' r x := by simp only [map_smul, RingHom.id_apply]
  left_inv x := by
    have hid : (zeroLeftComodHomSymm K S M).comp (zeroLeftComodHom K S M) =
        LeftComodHom.id K S (cotensorPower K S M 0) :=
      LeftComodHom.ext fun z ↦ (cotensorPowerZeroEquiv K S M).symm_apply_apply z
    have hcomp := LinearMap.congr_fun
      (cotensorMap_comp (TauCeti.Comodule.Hom.id K S M) (TauCeti.Comodule.Hom.id K S M)
        (zeroLeftComodHomSymm K S M) (zeroLeftComodHom K S M))
      (cotensorPowerSuccEquiv K S M 0 x)
    rw [TauCeti.Comodule.Hom.comp_id, hid, cotensorMap_id] at hcomp
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.symm_apply_apply] using
      congrArg (cotensorPowerSuccEquiv K S M 0).symm hcomp.symm
  right_inv y := by
    have hid : (zeroLeftComodHom K S M).comp (zeroLeftComodHomSymm K S M) =
        LeftComodHom.id K S S :=
      LeftComodHom.ext fun s ↦ (cotensorPowerZeroEquiv K S M).apply_symm_apply s
    have hcomp := LinearMap.congr_fun
      (cotensorMap_comp (TauCeti.Comodule.Hom.id K S M) (TauCeti.Comodule.Hom.id K S M)
        (zeroLeftComodHom K S M) (zeroLeftComodHomSymm K S M)) y
    rw [TauCeti.Comodule.Hom.comp_id, hid, cotensorMap_id] at hcomp
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.apply_symm_apply] using
      hcomp.symm

/-- Canonical `K`-linear equivalence `cotensorPower K S M 1 ≃ₗ[K] M`. -/
noncomputable def cotensorPowerOneEquiv : cotensorPower K S M 1 ≃ₗ[K] M :=
  (cotensorPowerOneToSelfEquiv K S M).trans (cotensorSelfEquiv K S M).symm

variable {K S M}

@[simp, grind =] theorem cotensorPowerOneEquiv_apply (x : cotensorPower K S M 1) :
    cotensorPowerOneEquiv K S M x =
      _root_.TensorProduct.rid K M
        ((Coalgebra.counit (R := K) (A := S) ∘ₗ
          (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor M
          (cotensorPowerSuccEquiv K S M 0 x).val) := by
  change (cotensorSelfEquiv K S M).symm (cotensorPowerOneToSelfEquiv K S M x) = _
  rw [cotensorSelfEquiv_symm_apply]
  congr 1
  have h1 : (cotensorPowerOneToSelfEquiv K S M x : M ⊗[K] S) =
      (cotensorPowerZeroEquiv K S M).toLinearMap.lTensor M
        (cotensorPowerSuccEquiv K S M 0 x).val := by
    change (cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHom K S M)
      (cotensorPowerSuccEquiv K S M 0 x) : M ⊗[K] S) = _
    rw [cotensorMap_apply, LinearMap.lTensor_def]
    rfl
  rw [h1, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]

@[simp, grind =] theorem coe_cotensorPowerOneEquiv_symm_apply (m : M) :
    (cotensorPowerSuccEquiv K S M 0 ((cotensorPowerOneEquiv K S M).symm m)).val =
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor M
        (TauCeti.Comodule.coact (R := K) (C := S) m) := by
  have h1 : cotensorPowerSuccEquiv K S M 0 ((cotensorPowerOneEquiv K S M).symm m) =
      cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHomSymm K S M)
        (cotensorSelfEquiv K S M m) := by
    change cotensorPowerSuccEquiv K S M 0
      ((cotensorPowerSuccEquiv K S M 0).symm
        (cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHomSymm K S M)
          (cotensorSelfEquiv K S M m))) = _
    exact (cotensorPowerSuccEquiv K S M 0).apply_symm_apply _
  rw [h1, cotensorMap_apply, coe_cotensorSelfEquiv_apply, LinearMap.lTensor_def]
  rfl

/-- `cotensorPowerOneEquiv K S M` intertwines the left `S`-coaction on `cotensorPower K S M 1`
with the left `S`-coaction on `M`. -/
theorem cotensorPowerOneEquiv_lcoact (x : cotensorPower K S M 1) :
    (cotensorPowerOneEquiv K S M).toLinearMap.lTensor S
        (LeftComodule.lcoact (R := K) (C := S) x) =
      LeftComodule.lcoact (R := K) (C := S) (cotensorPowerOneEquiv K S M x) := by
  let f : cotensorProduct K S M (cotensorPower K S M 0) →ₗ[K] cotensorProduct K S M S :=
    cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHom K S M)
  have hcomp : (cotensorPowerOneEquiv K S M).toLinearMap =
      (cotensorSelfEquiv K S M).symm.toLinearMap ∘ₗ f ∘ₗ
        (cotensorPowerSuccEquiv K S M 0).toLinearMap := LinearMap.ext fun _ ↦ rfl
  rw [hcomp, LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, cotensorPowerSuccEquiv_lcoact]
  have h1 : f.lTensor S (LeftComodule.lcoact (R := K) (C := S)
        (cotensorPowerSuccEquiv K S M 0 x)) =
      LeftComodule.lcoact (R := K) (C := S) (f (cotensorPowerSuccEquiv K S M 0 x)) :=
    lcoact_cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHom K S M)
      (by ext m; simp) (cotensorPowerSuccEquiv K S M 0 x)
  rw [h1, cotensorSelfEquiv_symm_lcoact]
  rfl

/-- `(cotensorPowerOneEquiv K S M).symm` intertwines the left `S`-coaction on `M` with the
left `S`-coaction on `cotensorPower K S M 1`. -/
theorem cotensorPowerOneEquiv_symm_lcoact (m : M) :
    (cotensorPowerOneEquiv K S M).symm.toLinearMap.lTensor S
        (LeftComodule.lcoact (R := K) (C := S) m) =
      LeftComodule.lcoact (R := K) (C := S) ((cotensorPowerOneEquiv K S M).symm m) := by
  have hm : m = cotensorPowerOneEquiv K S M ((cotensorPowerOneEquiv K S M).symm m) :=
    ((cotensorPowerOneEquiv K S M).apply_symm_apply m).symm
  conv_lhs => rw [hm, ← cotensorPowerOneEquiv_lcoact]
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hid : (cotensorPowerOneEquiv K S M).symm.toLinearMap ∘ₗ
      (cotensorPowerOneEquiv K S M).toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorPowerOneEquiv K S M).symm_apply_apply
  rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]

/-- `cotensorPowerOneEquiv K S M` intertwines the right `S`-coaction on `cotensorPower K S M 1`
with the right `S`-coaction on `M`. -/
theorem cotensorPowerOneEquiv_coact (x : cotensorPower K S M 1) :
    (cotensorPowerOneEquiv K S M).toLinearMap.rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S) x) =
      TauCeti.Comodule.coact (R := K) (C := S) (cotensorPowerOneEquiv K S M x) := by
  let f : cotensorProduct K S M (cotensorPower K S M 0) →ₗ[K] cotensorProduct K S M S :=
    cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHom K S M)
  have hcomp : (cotensorPowerOneEquiv K S M).toLinearMap =
      (cotensorSelfEquiv K S M).symm.toLinearMap ∘ₗ f ∘ₗ
        (cotensorPowerSuccEquiv K S M 0).toLinearMap := LinearMap.ext fun _ ↦ rfl
  rw [hcomp, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, cotensorPowerSuccEquiv_coact]
  have h1 : f.rTensor S (TauCeti.Comodule.coact (R := K) (C := S)
        (cotensorPowerSuccEquiv K S M 0 x)) =
      TauCeti.Comodule.coact (R := K) (C := S) (f (cotensorPowerSuccEquiv K S M 0 x)) :=
    coact_cotensorMap (TauCeti.Comodule.Hom.id K S M) (zeroLeftComodHom K S M)
      (LinearMap.ext (cotensorPowerZeroEquiv_coact (K := K) (S := S) (M := M)))
      (cotensorPowerSuccEquiv K S M 0 x)
  rw [h1, cotensorSelfEquiv_symm_rightCoact]
  rfl

/-- `(cotensorPowerOneEquiv K S M).symm` intertwines the right `S`-coaction on `M` with the
right `S`-coaction on `cotensorPower K S M 1`. -/
theorem cotensorPowerOneEquiv_symm_coact (m : M) :
    (cotensorPowerOneEquiv K S M).symm.toLinearMap.rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S) m) =
      TauCeti.Comodule.coact (R := K) (C := S) ((cotensorPowerOneEquiv K S M).symm m) := by
  have hm : m = cotensorPowerOneEquiv K S M ((cotensorPowerOneEquiv K S M).symm m) :=
    ((cotensorPowerOneEquiv K S M).apply_symm_apply m).symm
  conv_lhs => rw [hm, ← cotensorPowerOneEquiv_coact]
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hid : (cotensorPowerOneEquiv K S M).symm.toLinearMap ∘ₗ
      (cotensorPowerOneEquiv K S M).toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorPowerOneEquiv K S M).symm_apply_apply
  rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]

variable (K S M)

/-- Canonical `K`-linear equivalence `cotensorPower K S M m ≃ₗ[K] cotensorPower K S M n`
induced by an equality of degrees `h : m = n`. -/
noncomputable def cotensorPowerCongr {m n : ℕ} (h : m = n) :
    cotensorPower K S M m ≃ₗ[K] cotensorPower K S M n :=
  h ▸ LinearEquiv.refl K (cotensorPower K S M m)

variable {K S M}

@[simp] theorem cotensorPowerCongr_self {n : ℕ} (h : n = n) (x : cotensorPower K S M n) :
    cotensorPowerCongr K S M h x = x := (rfl)

@[simp] theorem cotensorPowerCongr_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (x : cotensorPower K S M m) :
    cotensorPowerCongr K S M h₂ (cotensorPowerCongr K S M h₁ x) =
      cotensorPowerCongr K S M (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

@[simp] theorem cotensorPowerCongr_symm {m n : ℕ} (h : m = n) :
    (cotensorPowerCongr K S M h).symm = cotensorPowerCongr K S M h.symm := by
  subst h; rfl

theorem cotensorPowerCongr_lcoact {m n : ℕ} (h : m = n) (x : cotensorPower K S M m) :
    (cotensorPowerCongr K S M h).toLinearMap.lTensor S
        (LeftComodule.lcoact (R := K) (C := S) x) =
      LeftComodule.lcoact (R := K) (C := S) (cotensorPowerCongr K S M h x) := by
  subst h; simp [cotensorPowerCongr]

theorem cotensorPowerCongr_coact {m n : ℕ} (h : m = n) (x : cotensorPower K S M m) :
    (cotensorPowerCongr K S M h).toLinearMap.rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S) x) =
      TauCeti.Comodule.coact (R := K) (C := S) (cotensorPowerCongr K S M h x) := by
  subst h; simp [cotensorPowerCongr]

private lemma coe_cotensorPowerSuccEquiv_congr {m n : ℕ} (h : m = n)
    (x : cotensorPower K S M (m + 1)) :
    (cotensorPowerSuccEquiv K S M n
        (cotensorPowerCongr K S M (congrArg (· + 1) h) x)).val =
      (cotensorPowerCongr K S M h).toLinearMap.lTensor M
        (cotensorPowerSuccEquiv K S M m x).val := by
  subst h
  simp [cotensorPowerCongr]

end CotensorPower

/-! ### 2. Deconcatenation splits `cotensorSplit` -/

section CotensorSplit

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M]
  [Bicomodule K S S M]

private noncomputable def succSymmRightComodHom (n : ℕ) :
    TauCeti.Comodule.Hom K S
      (cotensorProduct K S M (cotensorPower K S M n)) (cotensorPower K S M (n + 1)) where
  toLinearMap := (cotensorPowerSuccEquiv K S M n).symm.toLinearMap
  map_coact := by
    ext x
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.rTensor_def]
    exact (cotensorPowerSuccEquiv_symm_coact (K := K) (S := S) (M := M) n x)

private def CotensorSplitInv (i j : ℕ)
    (F : cotensorPower K S M (i + j) →ₗ[K]
      cotensorPower K S M i ⊗[K] cotensorPower K S M j) : Prop :=
  (∀ x, F x ∈ cotensorProduct K S (cotensorPower K S M i) (cotensorPower K S M j)) ∧
  (F.lTensor S ∘ₗ LeftComodule.lcoact (R := K) (C := S) =
    (_root_.TensorProduct.assoc K S
        (cotensorPower K S M i) (cotensorPower K S M j)).toLinearMap ∘ₗ
      (LeftComodule.lcoact (R := K) (C := S)).rTensor (cotensorPower K S M j) ∘ₗ F)

private noncomputable def cotensorSplitLComodHom (i j : ℕ)
    (prev : { F // CotensorSplitInv K S M i j F }) :
    LeftComodHom K S (cotensorPower K S M (i + j))
      (cotensorProduct K S (cotensorPower K S M i) (cotensorPower K S M j)) where
  toLinearMap := prev.val.codRestrict _ prev.property.1
  map_lcoact' := by
    ext x
    apply lTensor_injective (cotensorProduct K S (cotensorPower K S M i)
      (cotensorPower K S M j)).subtype Subtype.val_injective
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (LinearMap.lTensor S _), ← LinearMap.lTensor_comp]
    have hsub : (cotensorProduct K S (cotensorPower K S M i)
        (cotensorPower K S M j)).subtype ∘ₗ prev.val.codRestrict _ prev.property.1 = prev.val := rfl
    rw [hsub, coe_lcoact_cotensorProduct]
    exact LinearMap.congr_fun prev.property.2 x

private noncomputable def cotensorSplitZero (j : ℕ) :
    cotensorPower K S M (0 + j) →ₗ[K] cotensorPower K S M 0 ⊗[K] cotensorPower K S M j :=
  (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M j) ∘ₗ
    LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M j) ∘ₗ
    (cotensorPowerCongr K S M (Nat.zero_add j)).toLinearMap

private lemma cotensorSplitZero_mem (j : ℕ) (x : cotensorPower K S M (0 + j)) :
    cotensorSplitZero K S M j x ∈
      cotensorProduct K S (cotensorPower K S M 0) (cotensorPower K S M j) := by
  let fHom : TauCeti.Comodule.Hom K S S (cotensorPower K S M 0) :=
    { toLinearMap := (cotensorPowerZeroEquiv K S M).symm.toLinearMap
      map_coact := by
        ext s; simp only [LinearMap.comp_apply]; rw [← LinearMap.rTensor_def]
        exact (cotensorPowerZeroEquiv_symm_coact (K := K) (S := S) (M := M) s) }
  exact cotensorMap_mem fHom (LeftComodHom.id K S (cotensorPower K S M j))
    (lcoact_mem_cotensorProduct (R := K) (C := S) (cotensorPowerCongr K S M (Nat.zero_add j) x))

private lemma cotensorSplitZero_lcoact (j : ℕ) :
    (cotensorSplitZero K S M j).lTensor S ∘ₗ LeftComodule.lcoact (R := K) (C := S) =
      (_root_.TensorProduct.assoc K S
          (cotensorPower K S M 0) (cotensorPower K S M j)).toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := K) (C := S)).rTensor (cotensorPower K S M j) ∘ₗ
        cotensorSplitZero K S M j := by
  ext x
  simp only [cotensorSplitZero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.lTensor_comp]
  have h1 :
      ((LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M j)).lTensor S
          (LeftComodule.lcoact (R := K) (C := S)
            (cotensorPowerCongr K S M (Nat.zero_add j) x))) =
        _root_.TensorProduct.assoc K S S (cotensorPower K S M j)
          ((Coalgebra.comul (R := K) (A := S)).rTensor (cotensorPower K S M j)
            (LeftComodule.lcoact (R := K) (C := S)
              (cotensorPowerCongr K S M (Nat.zero_add j) x))) :=
    (LeftComodule.lcoassoc_apply _).symm
  rw [cotensorPowerCongr_lcoact, h1]
  have h2 := LinearMap.congr_fun
    (lTensor_rTensor_assoc (R := K) S S (cotensorPower K S M j)
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
    ((Coalgebra.comul (R := K) (A := S)).rTensor (cotensorPower K S M j)
      (LeftComodule.lcoact (R := K) (C := S) (cotensorPowerCongr K S M (Nat.zero_add j) x)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
  rw [h2, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hlco : (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor S ∘ₗ
      Coalgebra.comul (R := K) (A := S) =
      LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M 0) ∘ₗ
        (cotensorPowerZeroEquiv K S M).symm.toLinearMap :=
    LinearMap.ext (cotensorPowerZeroEquiv_symm_lcoact (K := K) (S := S) (M := M))
  rw [hlco, LinearMap.rTensor_comp]
  rfl

private noncomputable def cotensorSplitSuccZero (i : ℕ) :
    cotensorPower K S M ((i + 1) + 0) →ₗ[K]
      cotensorPower K S M (i + 1) ⊗[K] cotensorPower K S M 0 :=
  (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor (cotensorPower K S M (i + 1)) ∘ₗ
    TauCeti.Comodule.coact (R := K) (C := S) (M := cotensorPower K S M (i + 1))

private lemma cotensorSplitSuccZero_mem (i : ℕ) (x : cotensorPower K S M ((i + 1) + 0)) :
    cotensorSplitSuccZero K S M i x ∈
      cotensorProduct K S (cotensorPower K S M (i + 1)) (cotensorPower K S M 0) := by
  let gHom : LeftComodHom K S S (cotensorPower K S M 0) :=
    { toLinearMap := (cotensorPowerZeroEquiv K S M).symm.toLinearMap
      map_lcoact' :=
        LinearMap.ext (cotensorPowerZeroEquiv_symm_lcoact (K := K) (S := S) (M := M)) }
  exact cotensorMap_mem (TauCeti.Comodule.Hom.id K S (cotensorPower K S M (i + 1))) gHom
    (coact_mem_cotensorProduct (R := K) (K := S) x)

private lemma cotensorSplitSuccZero_lcoact (i : ℕ) :
    (cotensorSplitSuccZero K S M i).lTensor S ∘ₗ LeftComodule.lcoact (R := K) (C := S) =
      (_root_.TensorProduct.assoc K S
          (cotensorPower K S M (i + 1)) (cotensorPower K S M 0)).toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := K) (C := S)).rTensor (cotensorPower K S M 0) ∘ₗ
        cotensorSplitSuccZero K S M i := by
  ext x
  simp only [cotensorSplitSuccZero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.lTensor_comp]
  have h1 :
      ((TauCeti.Comodule.coact (R := K) (C := S)
          (M := cotensorPower K S M (i + 1))).lTensor S
          (LeftComodule.lcoact (R := K) (C := S) x)) =
        _root_.TensorProduct.assoc K S (cotensorPower K S M (i + 1)) S
          ((LeftComodule.lcoact (R := K) (C := S)
            (M := cotensorPower K S M (i + 1))).rTensor S
            (TauCeti.Comodule.coact (R := K) (C := S) x)) :=
    (Bicomodule.bicomodule_compat_apply (R := K) (L := S) (K := S) x).symm
  rw [h1]
  have h2 := LinearMap.congr_fun
    (lTensor_lTensor_assoc (R := K) S (cotensorPower K S M (i + 1))
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
    ((LeftComodule.lcoact (R := K) (C := S)
      (M := cotensorPower K S M (i + 1))).rTensor S (TauCeti.Comodule.coact (R := K) (C := S) x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
  rw [h2, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  rfl

private noncomputable def cotensorSplitSuccSucc (i j : ℕ)
    (prev : { F // CotensorSplitInv K S M i (j + 1) F }) :
    cotensorPower K S M ((i + 1) + (j + 1)) →ₗ[K]
      cotensorPower K S M (i + 1) ⊗[K] cotensorPower K S M (j + 1) :=
  (cotensorProduct K S (cotensorPower K S M (i + 1))
    (cotensorPower K S M (j + 1))).subtype ∘ₗ
    cotensorMap (succSymmRightComodHom K S M i)
      (LeftComodHom.id K S (cotensorPower K S M (j + 1))) ∘ₗ
    (cotensorAssoc K S M (cotensorPower K S M i)
      (cotensorPower K S M (j + 1))).symm.toLinearMap ∘ₗ
    cotensorMap (TauCeti.Comodule.Hom.id K S M) (cotensorSplitLComodHom K S M i (j + 1) prev) ∘ₗ
    (cotensorPowerSuccEquiv K S M (i + (j + 1))).toLinearMap ∘ₗ
    (cotensorPowerCongr K S M (Nat.succ_add i (j + 1))).toLinearMap

private lemma cotensorSplitSuccSucc_mem (i j : ℕ)
    (prev : { F // CotensorSplitInv K S M i (j + 1) F })
    (x : cotensorPower K S M ((i + 1) + (j + 1))) :
    cotensorSplitSuccSucc K S M i j prev x ∈
      cotensorProduct K S (cotensorPower K S M (i + 1)) (cotensorPower K S M (j + 1)) :=
  Subtype.prop _

private lemma cotensorSplitSuccSucc_lcoact (i j : ℕ)
    (prev : { F // CotensorSplitInv K S M i (j + 1) F }) :
    (cotensorSplitSuccSucc K S M i j prev).lTensor S ∘ₗ
        LeftComodule.lcoact (R := K) (C := S) =
      (_root_.TensorProduct.assoc K S
          (cotensorPower K S M (i + 1)) (cotensorPower K S M (j + 1))).toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := K) (C := S)).rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        cotensorSplitSuccSucc K S M i j prev := by
  let gHom := cotensorSplitLComodHom K S M i (j + 1) prev
  let castMap : cotensorPower K S M ((i + 1) + (j + 1)) →ₗ[K]
      cotensorProduct K S M (cotensorPower K S M (i + (j + 1))) :=
    (cotensorPowerSuccEquiv K S M (i + (j + 1))).toLinearMap ∘ₗ
      (cotensorPowerCongr K S M (Nat.succ_add i (j + 1))).toLinearMap
  let cmap := cotensorMap (TauCeti.Comodule.Hom.id K S M) gHom
  let assocEquiv := cotensorAssoc K S M (cotensorPower K S M i) (cotensorPower K S M (j + 1))
  let assocMap := assocEquiv.symm.toLinearMap
  let uncastMap := cotensorMap (succSymmRightComodHom K S M i)
    (LeftComodHom.id K S (cotensorPower K S M (j + 1)))
  let subMap := (cotensorProduct K S (cotensorPower K S M (i + 1))
    (cotensorPower K S M (j + 1))).subtype
  have hcast : ∀ x, castMap.lTensor S (LeftComodule.lcoact (R := K) (C := S) x) =
      LeftComodule.lcoact (R := K) (C := S) (castMap x) := fun x ↦ by
    simp only [castMap, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      cotensorPowerCongr_lcoact, cotensorPowerSuccEquiv_lcoact]
  have hcmap : ∀ y, cmap.lTensor S (LeftComodule.lcoact (R := K) (C := S) y) =
      LeftComodule.lcoact (R := K) (C := S) (cmap y) :=
    lcoact_cotensorMap (TauCeti.Comodule.Hom.id K S M) gHom (by ext m; simp)
  have hassoc : ∀ z, assocMap.lTensor S (LeftComodule.lcoact (R := K) (C := S) z) =
      LeftComodule.lcoact (R := K) (C := S) (assocMap z) := fun z ↦ by
    have h := cotensorAssoc_lcoact (K := K) (C := S) (L := S) (U := M)
      (V := cotensorPower K S M i) (W := cotensorPower K S M (j + 1)) (assocMap z)
    have he : assocEquiv (assocMap z) = z := assocEquiv.apply_symm_apply z
    rw [show cotensorAssoc K S M (cotensorPower K S M i) (cotensorPower K S M (j + 1))
        (assocMap z) = z from he] at h
    have h' := congrArg (assocMap.lTensor S) h.symm
    conv_rhs at h' => rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hid : assocMap ∘ₗ assocEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext assocEquiv.symm_apply_apply
    rw [hid, LinearMap.lTensor_id, LinearMap.id_apply] at h'
    exact h'
  have huncast : ∀ w, uncastMap.lTensor S (LeftComodule.lcoact (R := K) (C := S) w) =
      LeftComodule.lcoact (R := K) (C := S) (uncastMap w) :=
    lcoact_cotensorMap (succSymmRightComodHom K S M i)
      (LeftComodHom.id K S (cotensorPower K S M (j + 1)))
      (LinearMap.ext (cotensorPowerSuccEquiv_symm_lcoact (K := K) (S := S) (M := M) i))
  ext x
  have h1 : (cotensorSplitSuccSucc K S M i j prev).lTensor S
      (LeftComodule.lcoact (R := K) (C := S) x) =
      subMap.lTensor S (uncastMap.lTensor S (assocMap.lTensor S (cmap.lTensor S
        (castMap.lTensor S (LeftComodule.lcoact (R := K) (C := S) x))))) := by
    dsimp only [subMap, uncastMap, assocMap, assocEquiv, cmap, gHom, castMap]
    simp only [cotensorSplitSuccSucc, LinearMap.lTensor_comp, LinearMap.comp_apply]
  rw [LinearMap.comp_apply, h1, hcast x, hcmap _, hassoc _, huncast _,
    coe_lcoact_cotensorProduct]
  rfl

private noncomputable def cotensorSplitData :
    ∀ i j : ℕ, { F // CotensorSplitInv K S M i j F }
  | 0, j => ⟨cotensorSplitZero K S M j, cotensorSplitZero_mem K S M j,
      cotensorSplitZero_lcoact K S M j⟩
  | i + 1, 0 => ⟨cotensorSplitSuccZero K S M i, cotensorSplitSuccZero_mem K S M i,
      cotensorSplitSuccZero_lcoact K S M i⟩
  | i + 1, j + 1 =>
    let prev := cotensorSplitData i (j + 1)
    ⟨cotensorSplitSuccSucc K S M i j prev, cotensorSplitSuccSucc_mem K S M i j prev,
      cotensorSplitSuccSucc_lcoact K S M i j prev⟩

/-- Deconcatenation split `cotensorSplit K S M i j : cotensorPower K S M (i + j) →ₗ[K]
cotensorPower K S M i ⊗[K] cotensorPower K S M j` on iterated cotensor powers. -/
noncomputable def cotensorSplit (i j : ℕ) :
    cotensorPower K S M (i + j) →ₗ[K] cotensorPower K S M i ⊗[K] cotensorPower K S M j :=
  (cotensorSplitData K S M i j).val

variable {K S M}

/-- Every deconcatenation split `cotensorSplit K S M i j x` lies in the cotensor product
`cotensorProduct K S (cotensorPower K S M i) (cotensorPower K S M j)`. -/
theorem cotensorSplit_mem_cotensorProduct (i j : ℕ) (x : cotensorPower K S M (i + j)) :
    cotensorSplit K S M i j x ∈
      cotensorProduct K S (cotensorPower K S M i) (cotensorPower K S M j) :=
  (cotensorSplitData K S M i j).property.1 x

/-- Left `S`-colinearity of `cotensorSplit K S M i j`. -/
theorem cotensorSplit_lcoact (i j : ℕ) :
    (cotensorSplit K S M i j).lTensor S ∘ₗ LeftComodule.lcoact (R := K) (C := S) =
      (_root_.TensorProduct.assoc K S
          (cotensorPower K S M i) (cotensorPower K S M j)).toLinearMap ∘ₗ
        (LeftComodule.lcoact (R := K) (C := S)).rTensor (cotensorPower K S M j) ∘ₗ
        cotensorSplit K S M i j :=
  (cotensorSplitData K S M i j).property.2

/-- `cotensorSplit K S M 0 j` evaluates via the left `S`-coaction on `cotensorPower K S M j`. -/
@[simp] theorem cotensorSplit_zero (j : ℕ) (x : cotensorPower K S M (0 + j)) :
    cotensorSplit K S M 0 j x =
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M j)
        (LeftComodule.lcoact (R := K) (C := S) (cotensorPowerCongr K S M (Nat.zero_add j) x)) :=
  (rfl)

/-- `cotensorSplit K S M (i + 1) 0` evaluates via the right `S`-coaction on
`cotensorPower K S M (i + 1)`. -/
@[simp] theorem cotensorSplit_succ_zero (i : ℕ) (x : cotensorPower K S M (i + 1 + 0)) :
    cotensorSplit K S M (i + 1) 0 x =
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor (cotensorPower K S M (i + 1))
        (TauCeti.Comodule.coact (R := K) (C := S) x) := (rfl)

private lemma cotensorSplit_zero_eq (j : ℕ) :
    cotensorSplit K S M 0 j =
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M j) ∘ₗ
        LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M j) ∘ₗ
        (cotensorPowerCongr K S M (Nat.zero_add j)).toLinearMap :=
  rfl

private lemma cotensorSplit_succ_zero_eq (i : ℕ) :
    cotensorSplit K S M (i + 1) 0 =
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor (cotensorPower K S M (i + 1)) ∘ₗ
        TauCeti.Comodule.coact (R := K) (C := S) (M := cotensorPower K S M (i + 1)) :=
  rfl

/-- Compatibility of `cotensorSplit` with degree-cast equivalences `cotensorPowerCongr`. -/
theorem cotensorSplit_congr {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (x : cotensorPower K S M (i₁ + j₁)) :
    _root_.TensorProduct.map (cotensorPowerCongr K S M hi).toLinearMap
        (cotensorPowerCongr K S M hj).toLinearMap (cotensorSplit K S M i₁ j₁ x) =
      cotensorSplit K S M i₂ j₂
        (cotensorPowerCongr K S M (congrArg₂ (· + ·) hi hj) x) := by
  subst hi; subst hj; simp [cotensorPowerCongr]

private lemma cotensorSplit_congr_r {i₁ i₂ j : ℕ} (hi : i₁ = i₂)
    (x : cotensorPower K S M (i₁ + j)) :
    (cotensorPowerCongr K S M hi).toLinearMap.rTensor (cotensorPower K S M j)
        (cotensorSplit K S M i₁ j x) =
      cotensorSplit K S M i₂ j (cotensorPowerCongr K S M (congrArg (· + j) hi) x) := by
  subst hi; simp [cotensorPowerCongr]

private lemma cotensorSplit_congr_l {i j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (x : cotensorPower K S M (i + j₁)) :
    (cotensorPowerCongr K S M hj).toLinearMap.lTensor (cotensorPower K S M i)
        (cotensorSplit K S M i j₁ x) =
      cotensorSplit K S M i j₂ (cotensorPowerCongr K S M (congrArg (i + ·) hj) x) := by
  subst hj; simp [cotensorPowerCongr]

private noncomputable def succSubtype (n : ℕ) :
    cotensorPower K S M (n + 1) →ₗ[K] M ⊗[K] cotensorPower K S M n :=
  (cotensorProduct K S M (cotensorPower K S M n)).subtype ∘ₗ
    (cotensorPowerSuccEquiv K S M n).toLinearMap

private lemma succSubtype_injective (n : ℕ) :
    Function.Injective (succSubtype (K := K) (S := S) (M := M) n) :=
  Subtype.val_injective.comp (cotensorPowerSuccEquiv K S M n).injective

private theorem coe_cotensorSplit_succ_succ (i j : ℕ)
    (x : cotensorPower K S M ((i + 1) + (j + 1))) :
    (succSubtype (K := K) (S := S) (M := M) i).rTensor (cotensorPower K S M (j + 1))
        (cotensorSplit K S M (i + 1) (j + 1) x) =
      (_root_.TensorProduct.assoc K M (cotensorPower K S M i)
        (cotensorPower K S M (j + 1))).symm
        ((cotensorSplit K S M i (j + 1)).lTensor M
          (succSubtype (K := K) (S := S) (M := M) (i + (j + 1))
            (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x))) := by
  let gHom := cotensorSplitLComodHom K S M i (j + 1) (cotensorSplitData K S M i (j + 1))
  let y := (cotensorAssoc K S M (cotensorPower K S M i) (cotensorPower K S M (j + 1))).symm
    (cotensorMap (TauCeti.Comodule.Hom.id K S M) gHom
      (cotensorPowerSuccEquiv K S M (i + (j + 1))
        (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x)))
  have h0 : cotensorSplit K S M (i + 1) (j + 1) x =
      _root_.TensorProduct.map
          (cotensorPowerSuccEquiv K S M i).symm.toLinearMap LinearMap.id y.val :=
    cotensorMap_apply (succSymmRightComodHom K S M i)
      (LeftComodHom.id K S (cotensorPower K S M (j + 1))) y
  rw [h0, succSubtype, LinearMap.rTensor_comp, LinearMap.comp_apply, ← LinearMap.rTensor_def]
  have hid : (cotensorPowerSuccEquiv K S M i).toLinearMap ∘ₗ
      (cotensorPowerSuccEquiv K S M i).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorPowerSuccEquiv K S M i).apply_symm_apply
  rw [← LinearMap.comp_apply ((cotensorPowerSuccEquiv K S M i).toLinearMap.rTensor _),
    ← LinearMap.rTensor_comp, hid, LinearMap.rTensor_id, LinearMap.id_apply]
  have hass := cotensorAssoc_symm_apply K S M (cotensorPower K S M i)
    (cotensorPower K S M (j + 1))
    (cotensorMap (TauCeti.Comodule.Hom.id K S M) gHom
      (cotensorPowerSuccEquiv K S M (i + (j + 1))
        (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x)))
  rw [hass, cotensorMap_apply]
  congr 1
  change (cotensorProduct K S (cotensorPower K S M i)
      (cotensorPower K S M (j + 1))).subtype.lTensor M
      (gHom.toLinearMap.lTensor M _) = _
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-- Recursive characterization of `cotensorSplit K S M (i + 1) (j + 1)` on underlying tensors
via `cotensorPowerSuccEquiv`. -/
theorem cotensorSplit_succ_succ (i j : ℕ) (x : cotensorPower K S M ((i + 1) + (j + 1))) :
    ((cotensorProduct K S M (cotensorPower K S M i)).subtype ∘ₗ
        (cotensorPowerSuccEquiv K S M i).toLinearMap).rTensor (cotensorPower K S M (j + 1))
        (cotensorSplit K S M (i + 1) (j + 1) x) =
      (_root_.TensorProduct.assoc K M (cotensorPower K S M i)
        (cotensorPower K S M (j + 1))).symm
        ((cotensorSplit K S M i (j + 1)).lTensor M
          (cotensorPowerSuccEquiv K S M (i + (j + 1))
            (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x)).val) :=
  coe_cotensorSplit_succ_succ i j x

/-- Right `S`-colinearity of `cotensorSplit K S M i j`. -/
theorem cotensorSplit_coact (i j : ℕ) :
    (_root_.TensorProduct.assoc K (cotensorPower K S M i) (cotensorPower K S M j) S).toLinearMap ∘ₗ
        (cotensorSplit K S M i j).rTensor S ∘ₗ TauCeti.Comodule.coact (R := K) (C := S) =
      (TauCeti.Comodule.coact (R := K) (C := S)).lTensor (cotensorPower K S M i) ∘ₗ
        cotensorSplit K S M i j := by
  induction i generalizing j with
  | zero =>
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotensorSplit_zero_eq,
      LinearMap.rTensor_comp, cotensorPowerCongr_coact]
    have h1 := LinearMap.congr_fun
      (rTensor_rTensor_assoc (R := K) (cotensorPower K S M j) S
        (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
      ((LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M j)).rTensor S
        (TauCeti.Comodule.coact (R := K) (C := S)
          (cotensorPowerCongr K S M (Nat.zero_add j) x)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
    rw [← h1, Bicomodule.bicomodule_compat_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    rfl
  | succ i ih =>
    cases j with
    | zero =>
      ext x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotensorSplit_succ_zero_eq,
        LinearMap.rTensor_comp]
      have h1 := LinearMap.congr_fun
        (lTensor_rTensor_assoc (R := K) (cotensorPower K S M (i + 1)) S S
          (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
        ((TauCeti.Comodule.coact (R := K) (C := S)
          (M := cotensorPower K S M (i + 1))).rTensor S
          (TauCeti.Comodule.coact (R := K) (C := S) x))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      rw [← h1, TauCeti.Comodule.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hco : (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor S ∘ₗ
          Coalgebra.comul (R := K) (A := S) =
          TauCeti.Comodule.coact (R := K) (C := S) (M := cotensorPower K S M 0) ∘ₗ
            (cotensorPowerZeroEquiv K S M).symm.toLinearMap :=
        LinearMap.ext (cotensorPowerZeroEquiv_symm_coact (K := K) (S := S) (M := M))
      rw [hco, LinearMap.lTensor_comp]
      rfl
    | succ j =>
      ext x
      let ι₁ := succSubtype (K := K) (S := S) (M := M) i
      apply rTensor_injective (M := cotensorPower K S M (j + 1) ⊗[K] S)
        ι₁ (succSubtype_injective i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hstep := LinearMap.congr_fun
        (rTensor_rTensor_assoc (R := K) (cotensorPower K S M (j + 1)) S ι₁)
        ((cotensorSplit K S M (i + 1) (j + 1)).rTensor S
          (TauCeti.Comodule.coact (R := K) (C := S) x))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hstep
      rw [hstep, ← LinearMap.comp_apply (LinearMap.rTensor S _), ← LinearMap.rTensor_comp]
      have hcompL : ι₁.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
          cotensorSplit K S M (i + 1) (j + 1) =
          (_root_.TensorProduct.assoc K M (cotensorPower K S M i)
            (cotensorPower K S M (j + 1))).symm.toLinearMap ∘ₗ
            (cotensorSplit K S M i (j + 1)).lTensor M ∘ₗ
            succSubtype (K := K) (S := S) (M := M) (i + (j + 1)) ∘ₗ
            (cotensorPowerCongr K S M (Nat.succ_add i (j + 1))).toLinearMap :=
        LinearMap.ext (coe_cotensorSplit_succ_succ i j)
      have hsucc_coact :
          (succSubtype (K := K) (S := S) (M := M) (i + (j + 1)) ∘ₗ
              (cotensorPowerCongr K S M (Nat.succ_add i (j + 1))).toLinearMap).rTensor S
              (TauCeti.Comodule.coact (R := K) (C := S) x) =
            (_root_.TensorProduct.assoc K M (cotensorPower K S M (i + (j + 1))) S).symm
              ((TauCeti.Comodule.coact (R := K) (C := S)
                (M := cotensorPower K S M (i + (j + 1)))).lTensor M
                (succSubtype (K := K) (S := S) (M := M) (i + (j + 1))
                  (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x))) := by
        simp only [succSubtype, LinearMap.rTensor_comp, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap,
          Submodule.coe_subtype, cotensorPowerCongr_coact, cotensorPowerSuccEquiv_coact,
          coe_coact_cotensorProduct]
      rw [hcompL, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, hsucc_coact]
      have hcommz := LinearMap.congr_fun
        (rTensor_lTensor_assoc_symm (R := K) M (cotensorPower K S M (i + (j + 1))) S
          (cotensorSplit K S M i (j + 1)))
        ((TauCeti.Comodule.coact (R := K) (C := S)
          (M := cotensorPower K S M (i + (j + 1)))).lTensor M
          (succSubtype (K := K) (S := S) (M := M) (i + (j + 1))
            (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x)))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcommz
      rw [hcommz]
      have hR :
          ι₁.rTensor (cotensorPower K S M (j + 1) ⊗[K] S)
              ((TauCeti.Comodule.coact (R := K) (C := S)
                (M := cotensorPower K S M (j + 1))).lTensor (cotensorPower K S M (i + 1))
                (cotensorSplit K S M (i + 1) (j + 1) x)) =
            ((TauCeti.Comodule.coact (R := K) (C := S)
              (M := cotensorPower K S M (j + 1))).lTensor (M ⊗[K] cotensorPower K S M i))
              (ι₁.rTensor (cotensorPower K S M (j + 1))
                (cotensorSplit K S M (i + 1) (j + 1) x)) := by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor]; rfl
      rw [hR, coe_cotensorSplit_succ_succ]
      have hcommR := LinearMap.congr_fun
        (lTensor_tensor_assoc_symm (R := K) M (cotensorPower K S M i)
          (TauCeti.Comodule.coact (R := K) (C := S) (M := cotensorPower K S M (j + 1))))
        ((cotensorSplit K S M i (j + 1)).lTensor M
          (succSubtype (K := K) (S := S) (M := M) (i + (j + 1))
            (cotensorPowerCongr K S M (Nat.succ_add i (j + 1)) x)))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcommR
      rw [hcommR]
      conv_lhs => rw [← LinearMap.comp_apply (LinearMap.lTensor M _), ← LinearMap.lTensor_comp]
      conv_rhs =>
        rw [← LinearMap.comp_apply (LinearMap.lTensor M _), ← LinearMap.lTensor_comp,
          ← ih (j + 1), LinearMap.lTensor_comp, LinearMap.comp_apply]
      exact LinearMap.congr_fun
        (pentagon_assoc_symm (R := K) M (cotensorPower K S M i) (cotensorPower K S M (j + 1)) S) _

/-- Left counitality on degree `0` for `cotensorSplit`. -/
theorem lid_counit_cotensorSplit_zero (j : ℕ) (x : cotensorPower K S M (0 + j)) :
    _root_.TensorProduct.lid K (cotensorPower K S M j)
        ((Coalgebra.counit (R := K) (A := S) ∘ₗ
          (cotensorPowerZeroEquiv K S M).toLinearMap).rTensor (cotensorPower K S M j)
          (cotensorSplit K S M 0 j x)) =
      cotensorPowerCongr K S M (Nat.zero_add j) x := by
  rw [cotensorSplit_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.comp_assoc]
  have hid : (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (cotensorPowerZeroEquiv K S M).apply_symm_apply
  rw [hid, LinearMap.comp_id]
  exact LeftComodule.lid_rTensor_counit_lcoact (R := K) (C := S)
    (cotensorPowerCongr K S M (Nat.zero_add j) x)

/-- Right counitality on degree `0` for `cotensorSplit`. -/
theorem rid_counit_cotensorSplit_zero (i : ℕ) (x : cotensorPower K S M (i + 0)) :
    _root_.TensorProduct.rid K (cotensorPower K S M i)
        ((Coalgebra.counit (R := K) (A := S) ∘ₗ
          (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor (cotensorPower K S M i)
          (cotensorSplit K S M i 0 x)) =
      x := by
  cases i with
  | zero =>
    rw [cotensorSplit_zero, cotensorPowerCongr_self]
    have hcomm :
        (Coalgebra.counit (R := K) (A := S) ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor (cotensorPower K S M 0) ∘ₗ
          (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M 0) =
        (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor K ∘ₗ
          (Coalgebra.counit (R := K) (A := S) ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor S := by
      rw [LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    have hx := LinearMap.congr_fun hcomm (LeftComodule.lcoact (R := K) (C := S) x)
    simp only [LinearMap.comp_apply] at hx
    rw [hx, LinearMap.lTensor_comp, LinearMap.comp_apply, cotensorPowerZeroEquiv_lcoact,
      Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul]
    simp
  | succ i =>
    rw [cotensorSplit_succ_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.comp_assoc]
    have hid : (cotensorPowerZeroEquiv K S M).toLinearMap ∘ₗ
        (cotensorPowerZeroEquiv K S M).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext (cotensorPowerZeroEquiv K S M).apply_symm_apply
    rw [hid, LinearMap.comp_id, TauCeti.Comodule.lTensor_counit_coact,
      _root_.TensorProduct.rid_tmul, one_smul]

/-- Degree-`(1, j)` deconcatenation split identifies via `cotensorPowerOneEquiv` with the
canonical subspace inclusion `cotensorPowerSuccEquiv`. -/
theorem cotensorSplit_one (j : ℕ) (x : cotensorPower K S M (1 + j)) :
    (cotensorPowerOneEquiv K S M).toLinearMap.rTensor (cotensorPower K S M j)
        (cotensorSplit K S M 1 j x) =
      (cotensorPowerSuccEquiv K S M j
        (cotensorPowerCongr K S M (Nat.add_comm 1 j) x)).val := by
  cases j with
  | zero =>
    rw [cotensorSplit_succ_zero 0 x, cotensorPowerCongr_self, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
      cotensorPowerOneEquiv_coact]
    have h1 := coe_cotensorPowerOneEquiv_symm_apply (K := K) (S := S) (M := M)
      (cotensorPowerOneEquiv K S M x)
    rw [(cotensorPowerOneEquiv K S M).symm_apply_apply] at h1
    exact h1.symm
  | succ j =>
    have h1 : (cotensorPowerOneEquiv K S M).toLinearMap =
        (_root_.TensorProduct.rid K M).toLinearMap ∘ₗ
          (Coalgebra.counit (R := K) (A := S) ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor M ∘ₗ
          succSubtype (K := K) (S := S) (M := M) 0 :=
      LinearMap.ext (cotensorPowerOneEquiv_apply (K := K) (S := S) (M := M))
    rw [h1, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, coe_cotensorSplit_succ_succ 0 j x]
    have hmid :
        ((_root_.TensorProduct.rid K M).toLinearMap.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
          ((Coalgebra.counit (R := K) (A := S) ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap).lTensor M).rTensor
              (cotensorPower K S M (j + 1)) ∘ₗ
          (_root_.TensorProduct.assoc K M (cotensorPower K S M 0)
            (cotensorPower K S M (j + 1))).symm.toLinearMap) =
        ((_root_.TensorProduct.lid K (cotensorPower K S M (j + 1))).toLinearMap ∘ₗ
          (Coalgebra.counit (R := K) (A := S) ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap).rTensor
              (cotensorPower K S M (j + 1))).lTensor M := by
      refine _root_.TensorProduct.ext_threefold' fun m p w ↦ ?_
      simp [_root_.TensorProduct.smul_tmul]
    have hmidx := LinearMap.congr_fun hmid
      ((cotensorSplit K S M 0 (j + 1)).lTensor M
        (succSubtype (K := K) (S := S) (M := M) (0 + (j + 1))
          (cotensorPowerCongr K S M (Nat.succ_add 0 (j + 1)) x)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hmidx
    rw [hmidx, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hlid :
        (_root_.TensorProduct.lid K (cotensorPower K S M (j + 1))).toLinearMap ∘ₗ
          (Coalgebra.counit (R := K) (A := S) ∘ₗ
            (cotensorPowerZeroEquiv K S M).toLinearMap).rTensor
              (cotensorPower K S M (j + 1)) ∘ₗ
          cotensorSplit K S M 0 (j + 1) =
        (cotensorPowerCongr K S M (Nat.zero_add (j + 1))).toLinearMap :=
      LinearMap.ext (lid_counit_cotensorSplit_zero (K := K) (S := S) (M := M) (j + 1))
    rw [LinearMap.comp_assoc, hlid]
    have hcongr := coe_cotensorPowerSuccEquiv_congr (K := K) (S := S) (M := M)
      (Nat.zero_add (j + 1)) (cotensorPowerCongr K S M (Nat.succ_add 0 (j + 1)) x)
    rw [cotensorPowerCongr_trans] at hcongr
    exact hcongr.symm

/-- Degree-`(1, n + 1)` deconcatenation split identifies via `cotensorPowerOneEquiv` with
`cotensorPowerSuccEquiv`. -/
theorem cotensorSplit_one_succ (n : ℕ) (x : cotensorPower K S M (1 + (n + 1))) :
    (cotensorPowerOneEquiv K S M).toLinearMap.rTensor (cotensorPower K S M (n + 1))
        (cotensorSplit K S M 1 (n + 1) x) =
      (cotensorPowerSuccEquiv K S M (n + 1)
        (cotensorPowerCongr K S M (Nat.add_comm 1 (n + 1)) x)).val :=
  cotensorSplit_one (n + 1) x

/-- The degree-`(1, j)` deconcatenation split `cotensorSplit K S M 1 j` is injective. -/
theorem cotensorSplit_one_injective (j : ℕ) :
    Function.Injective (cotensorSplit K S M 1 j) := by
  intro x y hxy
  have h1 := congrArg
    ((cotensorPowerOneEquiv K S M).toLinearMap.rTensor (cotensorPower K S M j)) hxy
  rw [cotensorSplit_one, cotensorSplit_one] at h1
  exact (cotensorPowerCongr K S M (Nat.add_comm 1 j)).injective <|
    (cotensorPowerSuccEquiv K S M j).injective (Subtype.ext h1)

/-- Coassociativity of `cotensorSplit`. -/
theorem cotensorSplit_coassoc (i j k : ℕ) :
    (_root_.TensorProduct.assoc K (cotensorPower K S M i) (cotensorPower K S M j)
        (cotensorPower K S M k)).toLinearMap ∘ₗ
        (cotensorSplit K S M i j).rTensor (cotensorPower K S M k) ∘ₗ
        cotensorSplit K S M (i + j) k =
      (cotensorSplit K S M j k).lTensor (cotensorPower K S M i) ∘ₗ
        cotensorSplit K S M i (j + k) ∘ₗ
        (cotensorPowerCongr K S M (Nat.add_assoc i j k)).toLinearMap := by
  induction i generalizing j k with
  | zero =>
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotensorSplit_zero_eq,
      LinearMap.rTensor_comp, cotensorPowerCongr_trans]
    rw [cotensorSplit_congr_r (Nat.zero_add j) x]
    have hm := LinearMap.congr_fun
      (rTensor_rTensor_assoc (R := K) (cotensorPower K S M j) (cotensorPower K S M k)
        (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
      ((LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M j)).rTensor
        (cotensorPower K S M k)
        (cotensorSplit K S M j k
          (cotensorPowerCongr K S M (congrArg (· + k) (Nat.zero_add j)) x)))
    have hlco := LinearMap.congr_fun (cotensorSplit_lcoact (K := K) (S := S) (M := M) j k)
      (cotensorPowerCongr K S M (congrArg (· + k) (Nat.zero_add j)) x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm hlco
    rw [← hm, ← hlco, ← LinearMap.comp_apply (LinearMap.rTensor _ _),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    rfl
  | succ i ih =>
    cases j with
    | zero =>
      cases k with
      | zero =>
        ext x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotensorSplit_succ_zero_eq,
          cotensorSplit_zero_eq, cotensorPowerCongr_self, LinearMap.rTensor_comp,
          LinearMap.lTensor_comp]
        have hm1 := LinearMap.congr_fun
          (lTensor_rTensor_assoc (R := K) (cotensorPower K S M (i + 1)) S
            (cotensorPower K S M 0) (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
          ((TauCeti.Comodule.coact (R := K) (C := S)
            (M := cotensorPower K S M (i + 1))).rTensor (cotensorPower K S M 0)
            ((cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor (cotensorPower K S M (i + 1))
              (TauCeti.Comodule.coact (R := K) (C := S) x)))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm1
        rw [← hm1]; congr 1
        have hswap :
            (TauCeti.Comodule.coact (R := K) (C := S)
                (M := cotensorPower K S M (i + 1))).rTensor (cotensorPower K S M 0)
                ((cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor
                  (cotensorPower K S M (i + 1)) (TauCeti.Comodule.coact (R := K) (C := S) x)) =
              (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor
                (cotensorPower K S M (i + 1) ⊗[K] S)
                ((TauCeti.Comodule.coact (R := K) (C := S)
                  (M := cotensorPower K S M (i + 1))).rTensor S
                  (TauCeti.Comodule.coact (R := K) (C := S) x)) := by
          rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
            ← LinearMap.lTensor_comp_rTensor]; rfl
        rw [hswap]
        have hm2 := LinearMap.congr_fun
          (lTensor_lTensor_assoc (R := K) (cotensorPower K S M (i + 1)) S
            (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
          ((TauCeti.Comodule.coact (R := K) (C := S)
            (M := cotensorPower K S M (i + 1))).rTensor S
            (TauCeti.Comodule.coact (R := K) (C := S) x))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm2
        rw [← hm2, TauCeti.Comodule.coassoc_apply, ← LinearMap.comp_apply (LinearMap.lTensor _ _),
          ← LinearMap.lTensor_comp]
        have hlco : (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor S ∘ₗ
            Coalgebra.comul (R := K) (A := S) =
            LeftComodule.lcoact (R := K) (C := S) (M := cotensorPower K S M 0) ∘ₗ
              (cotensorPowerZeroEquiv K S M).symm.toLinearMap :=
          LinearMap.ext (cotensorPowerZeroEquiv_symm_lcoact (K := K) (S := S) (M := M))
        rw [hlco, LinearMap.lTensor_comp, LinearMap.comp_apply, cotensorSplit_succ_zero]
        have hcongr0 : (cotensorPowerCongr K S M (Nat.zero_add 0)).toLinearMap = LinearMap.id :=
          LinearMap.ext fun y ↦ cotensorPowerCongr_self (Nat.zero_add 0) y
        rw [hcongr0, LinearMap.lTensor_id, LinearMap.id_apply]
      | succ k =>
        ext x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotensorSplit_succ_zero_eq,
          cotensorSplit_zero_eq, LinearMap.rTensor_comp, LinearMap.lTensor_comp]
        have hcot := mem_cotensorProduct_iff.mp
          (cotensorSplit_mem_cotensorProduct (i + 1) (k + 1) x)
        have hL2 := LinearMap.congr_fun
          (lTensor_rTensor_assoc (R := K) (cotensorPower K S M (i + 1)) S
            (cotensorPower K S M (k + 1)) (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
          ((TauCeti.Comodule.coact (R := K) (C := S)
            (M := cotensorPower K S M (i + 1))).rTensor (cotensorPower K S M (k + 1))
            (cotensorSplit K S M (i + 1) (k + 1) x))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hL2
        have hRcongr :
            cotensorSplit K S M (i + 1) (0 + (k + 1))
                (cotensorPowerCongr K S M (Nat.add_assoc (i + 1) 0 (k + 1)) x) =
              (cotensorPowerCongr K S M (Nat.zero_add (k + 1))).symm.toLinearMap.lTensor
                (cotensorPower K S M (i + 1)) (cotensorSplit K S M (i + 1) (k + 1) x) := by
          rw [cotensorPowerCongr_symm, cotensorSplit_congr_l]
        rw [← hL2, hcot, LinearEquiv.apply_symm_apply, hRcongr,
          ← LinearMap.comp_apply (LinearMap.lTensor _ (cotensorPowerCongr K S M _).toLinearMap),
          ← LinearMap.lTensor_comp]
        have hid : (cotensorPowerCongr K S M (Nat.zero_add (k + 1))).toLinearMap ∘ₗ
            (cotensorPowerCongr K S M (Nat.zero_add (k + 1))).symm.toLinearMap = LinearMap.id :=
          LinearMap.ext (cotensorPowerCongr K S M (Nat.zero_add (k + 1))).apply_symm_apply
        rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
    | succ j =>
      cases k with
      | zero =>
        ext x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotensorSplit_succ_zero_eq,
          cotensorPowerCongr_self, LinearMap.lTensor_comp]
        have hco := LinearMap.congr_fun (cotensorSplit_coact (i + 1) (j + 1)) x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco
        have hswap :
            (cotensorSplit K S M (i + 1) (j + 1)).rTensor (cotensorPower K S M 0)
                ((cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor
                  (cotensorPower K S M (i + 1 + (j + 1)))
                  (TauCeti.Comodule.coact (R := K) (C := S) x)) =
              (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor
                (cotensorPower K S M (i + 1) ⊗[K] cotensorPower K S M (j + 1))
                ((cotensorSplit K S M (i + 1) (j + 1)).rTensor S
                  (TauCeti.Comodule.coact (R := K) (C := S) x)) := by
          rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
            ← LinearMap.lTensor_comp_rTensor]; rfl
        have hm := LinearMap.congr_fun
          (lTensor_lTensor_assoc (R := K) (cotensorPower K S M (i + 1))
            (cotensorPower K S M (j + 1)) (cotensorPowerZeroEquiv K S M).symm.toLinearMap)
          ((cotensorSplit K S M (i + 1) (j + 1)).rTensor S
            (TauCeti.Comodule.coact (R := K) (C := S) x))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
        have hsp0 : cotensorSplit K S M (i + 1 + (j + 1)) 0 x =
            (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor
              (cotensorPower K S M (i + 1 + (j + 1)))
              (TauCeti.Comodule.coact (R := K) (C := S) x) :=
          cotensorSplit_succ_zero (i + 1 + j) x
        rw [hsp0, hswap, ← hm, hco]
      | succ k =>
        ext x
        let ι₁ := succSubtype (K := K) (S := S) (M := M) i
        apply rTensor_injective
          (M := cotensorPower K S M (j + 1) ⊗[K] cotensorPower K S M (k + 1))
          ι₁ (succSubtype_injective i)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hstep := LinearMap.congr_fun
          (rTensor_rTensor_assoc (R := K) (cotensorPower K S M (j + 1))
            (cotensorPower K S M (k + 1)) ι₁)
          ((cotensorSplit K S M (i + 1) (j + 1)).rTensor (cotensorPower K S M (k + 1))
            (cotensorSplit K S M ((i + 1) + (j + 1)) (k + 1) x))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hstep
        rw [hstep, ← LinearMap.comp_apply (LinearMap.rTensor _ _), ← LinearMap.rTensor_comp]
        have hcomp1 : ι₁.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
            cotensorSplit K S M (i + 1) (j + 1) =
            (_root_.TensorProduct.assoc K M (cotensorPower K S M i)
              (cotensorPower K S M (j + 1))).symm.toLinearMap ∘ₗ
              (cotensorSplit K S M i (j + 1)).lTensor M ∘ₗ
              succSubtype (K := K) (S := S) (M := M) (i + (j + 1)) ∘ₗ
              (cotensorPowerCongr K S M (Nat.succ_add i (j + 1))).toLinearMap :=
          LinearMap.ext (coe_cotensorSplit_succ_succ i j)
        rw [hcomp1, LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.rTensor_comp,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          cotensorSplit_congr_r (Nat.succ_add i (j + 1)),
          coe_cotensorSplit_succ_succ (i + (j + 1)) k, cotensorPowerCongr_trans]
        have hcommL := LinearMap.congr_fun
          (rTensor_lTensor_assoc_symm (R := K) M (cotensorPower K S M (i + (j + 1)))
            (cotensorPower K S M (k + 1)) (cotensorSplit K S M i (j + 1)))
          ((cotensorSplit K S M (i + (j + 1)) (k + 1)).lTensor M
            (succSubtype (K := K) (S := S) (M := M) ((i + (j + 1)) + (k + 1))
              (cotensorPowerCongr K S M
                ((congrArg (· + (k + 1)) (Nat.succ_add i (j + 1))).trans
                  (Nat.succ_add (i + (j + 1)) (k + 1))) x)))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcommL
        rw [hcommL]
        have hR1 :
            ι₁.rTensor (cotensorPower K S M (j + 1) ⊗[K] cotensorPower K S M (k + 1))
                ((cotensorSplit K S M (j + 1) (k + 1)).lTensor (cotensorPower K S M (i + 1))
                  (cotensorSplit K S M (i + 1) ((j + 1) + (k + 1))
                    (cotensorPowerCongr K S M (Nat.add_assoc (i + 1) (j + 1) (k + 1)) x))) =
              (cotensorSplit K S M (j + 1) (k + 1)).lTensor (M ⊗[K] cotensorPower K S M i)
                (ι₁.rTensor (cotensorPower K S M ((j + 1) + (k + 1)))
                  (cotensorSplit K S M (i + 1) ((j + 1) + (k + 1))
                    (cotensorPowerCongr K S M (Nat.add_assoc (i + 1) (j + 1) (k + 1)) x))) := by
          rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
            ← LinearMap.lTensor_comp_rTensor]; rfl
        rw [hR1]
        have hsuccR :
            (succSubtype (K := K) (S := S) (M := M) i).rTensor
                (cotensorPower K S M ((j + 1) + (k + 1)))
                (cotensorSplit K S M (i + 1) ((j + 1) + (k + 1))
                  (cotensorPowerCongr K S M (Nat.add_assoc (i + 1) (j + 1) (k + 1)) x)) =
              (_root_.TensorProduct.assoc K M (cotensorPower K S M i)
                (cotensorPower K S M ((j + 1) + (k + 1)))).symm
                ((cotensorSplit K S M i ((j + 1) + (k + 1))).lTensor M
                  (succSubtype (K := K) (S := S) (M := M) (i + ((j + 1) + (k + 1)))
                    (cotensorPowerCongr K S M (Nat.succ_add i ((j + 1) + (k + 1)))
                      (cotensorPowerCongr K S M
                        (Nat.add_assoc (i + 1) (j + 1) (k + 1)) x)))) :=
          coe_cotensorSplit_succ_succ i ((j + 1) + k) _
        dsimp only [ι₁]
        rw [hsuccR, cotensorPowerCongr_trans]
        have hcommR := LinearMap.congr_fun
          (lTensor_tensor_assoc_symm (R := K) M (cotensorPower K S M i)
            (cotensorSplit K S M (j + 1) (k + 1)))
          ((cotensorSplit K S M i ((j + 1) + (k + 1))).lTensor M
            (succSubtype (K := K) (S := S) (M := M) (i + ((j + 1) + (k + 1)))
              (cotensorPowerCongr K S M
                ((Nat.add_assoc (i + 1) (j + 1) (k + 1)).trans
                  (Nat.succ_add i ((j + 1) + (k + 1)))) x)))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcommR
        rw [hcommR]
        have hsubC :
            succSubtype (K := K) (S := S) (M := M) (i + ((j + 1) + (k + 1)))
                (cotensorPowerCongr K S M
                  ((Nat.add_assoc (i + 1) (j + 1) (k + 1)).trans
                    (Nat.succ_add i ((j + 1) + (k + 1)))) x) =
              (cotensorPowerCongr K S M (Nat.add_assoc i (j + 1) (k + 1))).toLinearMap.lTensor M
                (succSubtype (K := K) (S := S) (M := M) ((i + (j + 1)) + (k + 1))
                  (cotensorPowerCongr K S M
                    ((congrArg (· + (k + 1)) (Nat.succ_add i (j + 1))).trans
                      (Nat.succ_add (i + (j + 1)) (k + 1))) x)) := by
          have hc := coe_cotensorPowerSuccEquiv_congr (K := K) (S := S) (M := M)
            (Nat.add_assoc i (j + 1) (k + 1))
            (cotensorPowerCongr K S M
              ((congrArg (· + (k + 1)) (Nat.succ_add i (j + 1))).trans
                (Nat.succ_add (i + (j + 1)) (k + 1))) x)
          rw [cotensorPowerCongr_trans] at hc
          exact hc
        rw [hsubC]
        conv_lhs => rw [← LinearMap.comp_apply (LinearMap.lTensor M _), ← LinearMap.lTensor_comp]
        conv_rhs =>
          rw [← LinearMap.comp_apply (LinearMap.lTensor M _), ← LinearMap.lTensor_comp,
            ← LinearMap.comp_apply (LinearMap.lTensor M _), ← LinearMap.lTensor_comp,
            LinearMap.comp_assoc, ← ih (j + 1) (k + 1),
            LinearMap.lTensor_comp, LinearMap.comp_apply]
        exact LinearMap.congr_fun
          (pentagon_assoc_symm (R := K) M (cotensorPower K S M i)
            (cotensorPower K S M (j + 1)) (cotensorPower K S M (k + 1))) _

/-- Pointwise coassociativity of `cotensorSplit`. -/
theorem cotensorSplit_coassoc_apply (i j k : ℕ) (x : cotensorPower K S M ((i + j) + k)) :
    _root_.TensorProduct.assoc K (cotensorPower K S M i) (cotensorPower K S M j)
        (cotensorPower K S M k)
        ((cotensorSplit K S M i j).rTensor (cotensorPower K S M k)
          (cotensorSplit K S M (i + j) k x)) =
      (cotensorSplit K S M j k).lTensor (cotensorPower K S M i)
        (cotensorSplit K S M i (j + k)
          (cotensorPowerCongr K S M (Nat.add_assoc i j k) x)) :=
  LinearMap.congr_fun (cotensorSplit_coassoc i j k) x

end CotensorSplit

end Coalgebra
