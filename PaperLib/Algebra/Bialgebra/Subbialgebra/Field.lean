module

public import PaperLib.Algebra.Bialgebra.Subbialgebra.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Subbialgebras over a Field: Complete Lattice, Induced Bialgebra Structure, and Corestriction

This module develops subbialgebras over a field `K`, proving intersection closure and the complete
lattice structure on `TauCeti.Subbialgebra K B`, constructing the unique induced `Coalgebra K S`
and `Bialgebra K S` structures on every bundled subbialgebra `S`, defining the canonical inclusion
and codomain/range restriction bialgebra homomorphisms, and supplying positive and negative
`ℚ[C_3]` subbialgebra witnesses.

## Main declarations

- `Subalgebra.IsSubbialgebra.inf`, `Subalgebra.IsSubbialgebra.iInf`,
  `TauCeti.Subbialgebra.instCompleteLattice`: intersection closure and complete lattice structure
  on bundled subbialgebras over a field.
- `TauCeti.Subbialgebra.instCoalgebra`, `TauCeti.Subbialgebra.instBialgebra`,
  `TauCeti.Subbialgebra.eq_instCoalgebra`, `TauCeti.Subbialgebra.eq_instBialgebra`: unique induced
  coalgebra and bialgebra structures on `S : TauCeti.Subbialgebra K B`.
- `TauCeti.Subbialgebra.subtypeBialgHom`, `BialgHom.codRestrict`, `BialgHom.rangeRestrict`,
  `Subalgebra.zmod3InvFixedSubalgebra`, `Subalgebra.not_isSubbialgebra_zmod3InvFixedSubalgebra`:
  inclusion and codomain-restriction morphisms over a field and `ℚ[C_3]` witnesses.
-/

public section

/-! ### Complete lattice, induced bialgebra structure, and codomain restriction over a field -/

section SubbialgebrasOverField

open scoped TensorProduct

universe u v w

variable {K : Type u} [Field K] {B : Type v} [Ring B] [Bialgebra K B]

/-- Over a field `K`, the binary intersection `S₁ ⊓ S₂` of two subbialgebras is a subbialgebra. -/
theorem Subalgebra.IsSubbialgebra.inf {S₁ S₂ : Subalgebra K B}
    (h₁ : S₁.IsSubbialgebra) (h₂ : S₂.IsSubbialgebra) : (S₁ ⊓ S₂).IsSubbialgebra := by
  let D₁ := TauCeti.Subcoalgebra.ofSubmodule (Subalgebra.toSubmodule S₁)
    ((Subalgebra.isSubbialgebra_iff S₁).mp h₁)
  let D₂ := TauCeti.Subcoalgebra.ofSubmodule (Subalgebra.toSubmodule S₂)
    ((Subalgebra.isSubbialgebra_iff S₂).mp h₂)
  rw [Subalgebra.isSubbialgebra_iff]
  intro x hx
  have hmem := (D₁ ⊓ D₂).comul_mem hx
  have hsub : (D₁ ⊓ D₂).carrier = Subalgebra.toSubmodule (S₁ ⊓ S₂) := by
    rw [← TauCeti.Subcoalgebra.toSubmodule_carrier, TauCeti.Subcoalgebra.inf_toSubmodule,
      TauCeti.Subcoalgebra.toSubmodule_carrier, TauCeti.Subcoalgebra.toSubmodule_carrier,
      TauCeti.Subcoalgebra.ofSubmodule_carrier, TauCeti.Subcoalgebra.ofSubmodule_carrier,
      Algebra.inf_toSubmodule]
  rwa [hsub] at hmem

/-- Over a field `K`, any indexed intersection `⨅ i, S i` of subbialgebras is a subbialgebra. -/
theorem Subalgebra.IsSubbialgebra.iInf {ι : Sort*} {S : ι → Subalgebra K B}
    (hS : ∀ i, (S i).IsSubbialgebra) : (⨅ i, S i).IsSubbialgebra := by
  let D : ι → TauCeti.Subcoalgebra K B := fun i ↦
    TauCeti.Subcoalgebra.ofSubmodule (Subalgebra.toSubmodule (S i))
      ((Subalgebra.isSubbialgebra_iff (S i)).mp (hS i))
  have heq : Subalgebra.toSubmodule (⨅ i, S i) = (⨅ i, D i).toSubmodule := by
    rw [TauCeti.Subcoalgebra.iInf_toSubmodule]; ext x; simp [D]
  rw [Subalgebra.isSubbialgebra_iff]
  intro x hx
  have hx' : x ∈ ⨅ i, D i := by rw [← TauCeti.Subcoalgebra.mem_toSubmodule, ← heq]; exact hx
  have hmem := (⨅ i, D i).comul_mem hx'
  rw [← TauCeti.Subcoalgebra.toSubmodule_carrier, ← heq] at hmem
  exact hmem

namespace TauCeti.Subbialgebra

/-- Binary intersection `S₁ ⊓ S₂` of bundled subbialgebras over a field `K`. -/
instance instMin : Min (Subbialgebra K B) where
  min S₁ S₂ := ⟨S₁.toSubalgebra ⊓ S₂.toSubalgebra, S₁.isSubbialgebra.inf S₂.isSubbialgebra⟩

/-- Arbitrary intersection `sInf 𝒜` of bundled subbialgebras over a field `K`. -/
instance instInfSet : InfSet (Subbialgebra K B) where
  sInf 𝒜 := ⟨⨅ S ∈ 𝒜, S.toSubalgebra,
    Subalgebra.IsSubbialgebra.iInf fun S ↦
      Subalgebra.IsSubbialgebra.iInf fun _ ↦ S.isSubbialgebra⟩

/-- Underlying subalgebra of `S₁ ⊓ S₂` is `S₁.toSubalgebra ⊓ S₂.toSubalgebra`. -/
@[simp]
theorem toSubalgebra_inf (S₁ S₂ : Subbialgebra K B) :
    (S₁ ⊓ S₂).toSubalgebra = S₁.toSubalgebra ⊓ S₂.toSubalgebra := (rfl)

/-- Underlying subalgebra of `sInf 𝒜` is `⨅ S ∈ 𝒜, S.toSubalgebra`. -/
@[simp]
theorem toSubalgebra_sInf (𝒜 : Set (Subbialgebra K B)) :
    (sInf 𝒜).toSubalgebra = ⨅ S ∈ 𝒜, S.toSubalgebra := (rfl)

/-- Underlying subalgebra of `⨅ i, S i` is `⨅ i, (S i).toSubalgebra`. -/
@[simp]
theorem toSubalgebra_iInf {ι : Sort*} (S : ι → Subbialgebra K B) :
    (⨅ i, S i).toSubalgebra = ⨅ i, (S i).toSubalgebra := by
  change (sInf (Set.range S)).toSubalgebra = ⨅ i, (S i).toSubalgebra
  rw [toSubalgebra_sInf, iInf_range]

/-- Complete lattice structure on `TauCeti.Subbialgebra K B` over a field `K`, constructed via
term-mode `where`. -/
instance instCompleteLattice : CompleteLattice (Subbialgebra K B) where
  le := (· ≤ ·); lt := (· < ·)
  le_refl := le_refl; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge; le_antisymm _ _ := le_antisymm
  sup := (· ⊔ ·); le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf := (· ⊓ ·)
  inf_le_left _ _ := toSubalgebra_le_toSubalgebra.mp inf_le_left
  inf_le_right _ _ := toSubalgebra_le_toSubalgebra.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := toSubalgebra_le_toSubalgebra.mp
    (le_inf (toSubalgebra_le_toSubalgebra.mpr h₁) (toSubalgebra_le_toSubalgebra.mpr h₂))
  sSup := sSup; isLUB_sSup := isLUB_sSup
  sInf := sInf
  isGLB_sInf 𝒜 :=
    ⟨fun S hS ↦ toSubalgebra_le_toSubalgebra.mp
        (iInf₂_le (f := fun (T : Subbialgebra K B) (_ : T ∈ 𝒜) ↦ T.toSubalgebra) S hS),
     fun _ hT ↦ toSubalgebra_le_toSubalgebra.mp
        (le_iInf₂ fun _ hS ↦ toSubalgebra_le_toSubalgebra.mpr (hT hS))⟩
  top := ⊤; le_top _ := le_top; bot := ⊥; bot_le _ := bot_le

/-- Injectivity of `Algebra.TensorProduct.map S.val S.val : S ⊗[K] S →ₐ[K] B ⊗[K] B` over `K`. -/
theorem tensorProductMap_val_injective (S : Subbialgebra K B) :
    Function.Injective (Algebra.TensorProduct.map S.val S.val) := by
  change Function.Injective (TensorProduct.map S.val.toLinearMap S.val.toLinearMap)
  rw [← LinearMap.lTensor_comp_rTensor]
  exact (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective).comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)

private lemma mem_range_tensorProductMap_val (S : Subbialgebra K B) (x : S) :
    ((Bialgebra.comulAlgHom K B).comp S.val) x ∈
      (Algebra.TensorProduct.map S.val S.val).range := by
  rw [AlgHom.mem_range, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, val_apply]
  obtain ⟨z, hz⟩ := (Subalgebra.isSubbialgebra_iff S.toSubalgebra).mp S.isSubbialgebra x.property
  let e : Subalgebra.toSubmodule S.toSubalgebra →ₗ[K] S :=
    { toFun := fun a ↦ ⟨a.val, a.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨TensorProduct.map e e z, ?_⟩
  have hmap : (Algebra.TensorProduct.map S.val S.val).toLinearMap ∘ₗ TensorProduct.map e e =
      TensorProduct.map (Subalgebra.toSubmodule S.toSubalgebra).subtype
        (Subalgebra.toSubmodule S.toSubalgebra).subtype :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact (LinearMap.congr_fun hmap z).trans hz

/-- Induced comultiplication `K`-algebra map `S →ₐ[K] S ⊗[K] S` on `S : Subbialgebra K B`. -/
noncomputable def comulAlgHom' (S : Subbialgebra K B) : S →ₐ[K] S ⊗[K] S :=
  (AlgEquiv.ofInjective (Algebra.TensorProduct.map S.val S.val)
    S.tensorProductMap_val_injective).symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom K B).comp S.val).codRestrict
      (Algebra.TensorProduct.map S.val S.val).range S.mem_range_tensorProductMap_val)

/-- Pushing `S.comulAlgHom' x` forward along `S.val ⊗ S.val` recovers
`Coalgebra.comul (x : B)`. -/
@[simp]
theorem map_val_comulAlgHom' (S : Subbialgebra K B) (x : S) :
    Algebra.TensorProduct.map S.val S.val (S.comulAlgHom' x) =
      Coalgebra.comul (R := K) (x : B) := by
  have h := AlgEquiv.apply_symm_apply
    (AlgEquiv.ofInjective (Algebra.TensorProduct.map S.val S.val) S.tensorProductMap_val_injective)
    ((((Bialgebra.comulAlgHom K B).comp S.val).codRestrict
      (Algebra.TensorProduct.map S.val S.val).range S.mem_range_tensorProductMap_val) x)
  exact congrArg Subtype.val h

/-- Induced `Coalgebra K S` instance on a bundled subbialgebra `S` over a field `K`. -/
noncomputable instance instCoalgebra (S : Subbialgebra K B) : Coalgebra K S where
  comul := S.comulAlgHom'.toLinearMap
  counit := ((Bialgebra.counitAlgHom K B).comp S.val).toLinearMap
  coassoc := by
    let ι : S →ₗ[K] B := S.val.toLinearMap
    let ι₂ : S ⊗[K] S →ₗ[K] B ⊗[K] B := TensorProduct.map ι ι
    have hinj : Function.Injective (TensorProduct.map ι ι₂) := by
      rw [← LinearMap.lTensor_comp_rTensor]
      exact (Module.Flat.lTensor_preserves_injective_linearMap ι₂
        S.tensorProductMap_val_injective).comp
        (Module.Flat.rTensor_preserves_injective_linearMap ι Subtype.val_injective)
    ext x; apply hinj
    have hcx : ∀ y : S, ι₂ (S.comulAlgHom' y) = Coalgebra.comul (y : B) := S.map_val_comulAlgHom'
    have h1 : TensorProduct.map ι ι₂ ∘ₗ (TensorProduct.assoc K S S S).toLinearMap =
        (TensorProduct.assoc K B B B).toLinearMap ∘ₗ TensorProduct.map ι₂ ι := by ext a b c; rfl
    have h2 : TensorProduct.map ι₂ ι ∘ₗ S.comulAlgHom'.toLinearMap.rTensor S =
        Coalgebra.comul.rTensor B ∘ₗ ι₂ :=
      TensorProduct.ext' fun a b ↦ congrArg (· ⊗ₜ[K] (b : B)) (hcx a)
    have h3 : TensorProduct.map ι ι₂ ∘ₗ S.comulAlgHom'.toLinearMap.lTensor S =
        Coalgebra.comul.lTensor B ∘ₗ ι₂ :=
      TensorProduct.ext' fun a b ↦ congrArg ((a : B) ⊗ₜ[K] ·) (hcx b)
    have hL := LinearMap.congr_fun
      (show TensorProduct.map ι ι₂ ∘ₗ (TensorProduct.assoc K S S S).toLinearMap ∘ₗ
          S.comulAlgHom'.toLinearMap.rTensor S =
          (TensorProduct.assoc K B B B).toLinearMap ∘ₗ Coalgebra.comul.rTensor B ∘ₗ ι₂ by
        rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, h2])
      (S.comulAlgHom' x)
    have hR := LinearMap.congr_fun h3 (S.comulAlgHom' x)
    exact hL.trans ((congrArg _ (congrArg _ (hcx x))).trans
      ((Coalgebra.coassoc_apply (R := K) (x : B)).trans
        ((congrArg _ (hcx x)).symm.trans hR.symm)))
  rTensor_counit_comp_comul := by
    let ι : S →ₗ[K] B := S.val.toLinearMap; ext x
    apply Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
    have hmap : ι.lTensor K ∘ₗ
        (((Bialgebra.counitAlgHom K B).comp S.val).toLinearMap).rTensor S =
        Coalgebra.counit.rTensor B ∘ₗ TensorProduct.map ι ι := by ext a b; rfl
    exact (LinearMap.congr_fun hmap (S.comulAlgHom' x)).trans
      ((congrArg (Coalgebra.counit.rTensor B) (S.map_val_comulAlgHom' x)).trans
        (Coalgebra.rTensor_counit_comul (R := K) (x : B)))
  lTensor_counit_comp_comul := by
    let ι : S →ₗ[K] B := S.val.toLinearMap; ext x
    apply Module.Flat.rTensor_preserves_injective_linearMap ι Subtype.val_injective
    have hmap : ι.rTensor K ∘ₗ
        (((Bialgebra.counitAlgHom K B).comp S.val).toLinearMap).lTensor S =
        Coalgebra.counit.lTensor B ∘ₗ TensorProduct.map ι ι := by ext a b; rfl
    exact (LinearMap.congr_fun hmap (S.comulAlgHom' x)).trans
      ((congrArg (Coalgebra.counit.lTensor B) (S.map_val_comulAlgHom' x)).trans
        (Coalgebra.lTensor_counit_comul (R := K) (x : B)))

/-- Induced `Bialgebra K S` instance on a bundled subbialgebra `S` over a field `K`. -/
noncomputable instance instBialgebra (S : Subbialgebra K B) : Bialgebra K S :=
  Bialgebra.mk' K S
    (map_one ((Bialgebra.counitAlgHom K B).comp S.val))
    (fun {a b} ↦ map_mul ((Bialgebra.counitAlgHom K B).comp S.val) a b)
    (map_one S.comulAlgHom')
    (fun {a b} ↦ map_mul S.comulAlgHom' a b)

/-- The induced counit on `S` agrees with the ambient counit on `B`. -/
@[simp]
theorem counit_coe (S : Subbialgebra K B) (x : S) :
    Coalgebra.counit (R := K) x = Coalgebra.counit (R := K) (x : B) := (rfl)

/-- The inclusion `S.val ⊗ S.val` intertwines the induced comultiplication on `S` with `B`. -/
@[simp]
theorem map_val_comul (S : Subbialgebra K B) (x : S) :
    Algebra.TensorProduct.map S.val S.val (Coalgebra.comul (R := K) x) =
      Coalgebra.comul (R := K) (x : B) :=
  S.map_val_comulAlgHom' x

/-- Uniqueness of the induced `Coalgebra K S` structure on `S : Subbialgebra K B`. -/
theorem eq_instCoalgebra (S : Subbialgebra K B) (inst : Coalgebra K S)
    (hcomul : (Algebra.TensorProduct.map S.val S.val).toLinearMap ∘ₗ inst.comul =
      Coalgebra.comul ∘ₗ S.val.toLinearMap)
    (hcounit : inst.counit = Coalgebra.counit ∘ₗ S.val.toLinearMap) :
    inst = S.instCoalgebra := by
  have hcm : inst.comul = S.instCoalgebra.comul := LinearMap.ext fun x ↦
    S.tensorProductMap_val_injective <|
      (LinearMap.congr_fun hcomul x).trans (S.map_val_comulAlgHom' x).symm
  have hcu : inst.counit = S.instCoalgebra.counit := hcounit
  generalize S.instCoalgebra = c₂ at hcm hcu ⊢
  have hcs : inst.toCoalgebraStruct = c₂.toCoalgebraStruct := by
    revert hcm hcu
    generalize inst.toCoalgebraStruct = cs₁; generalize c₂.toCoalgebraStruct = cs₂
    cases cs₁; cases cs₂; dsimp; rintro ⟨⟩ ⟨⟩; rfl
  cases inst; cases c₂; congr

/-- Uniqueness of the induced `Bialgebra K S` structure extending `S.instAlgebra`. -/
theorem eq_instBialgebra (S : Subbialgebra K B) (inst : Bialgebra K S)
    (halg : inst.toAlgebra = S.instAlgebra)
    (hcomul : (Algebra.TensorProduct.map S.val S.val).toLinearMap ∘ₗ
        (halg ▸ inst.toCoalgebra : Coalgebra K S).comul = Coalgebra.comul ∘ₗ S.val.toLinearMap)
    (hcounit : (halg ▸ inst.toCoalgebra : Coalgebra K S).counit =
        Coalgebra.counit ∘ₗ S.val.toLinearMap) :
    inst = S.instBialgebra := by
  have hgen : ∀ {A : Type v} [Semiring A] {b₁ b₂ : Bialgebra K A}
      (ha : b₁.toAlgebra = b₂.toAlgebra),
      (ha ▸ b₁.toCoalgebra) = b₂.toCoalgebra → b₁ = b₂ := by
    rintro A _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; rfl
  exact hgen halg (S.eq_instCoalgebra (halg ▸ inst.toCoalgebra) hcomul hcounit)

/-- Canonical injective bialgebra homomorphism `S →ₐc[K] B` of `S : Subbialgebra K B`. -/
noncomputable def subtypeBialgHom (S : Subbialgebra K B) : S →ₐc[K] B :=
  BialgHom.ofAlgHom S.val rfl (AlgHom.ext fun x ↦ S.map_val_comul x)

/-- Evaluating `S.subtypeBialgHom` at `x : S` returns `(x : B)`. -/
@[simp, grind =]
theorem subtypeBialgHom_apply (S : Subbialgebra K B) (x : S) : S.subtypeBialgHom x = (x : B) :=
  (rfl)

/-- Underlying `K`-algebra homomorphism of `S.subtypeBialgHom` is `S.val`. -/
@[simp]
theorem coe_subtypeBialgHom_toAlgHom (S : Subbialgebra K B) :
    (S.subtypeBialgHom : S →ₐ[K] B) = S.val := (rfl)

/-- The canonical bialgebra inclusion `S.subtypeBialgHom : S →ₐc[K] B` of a subbialgebra is
injective. -/
theorem subtypeBialgHom_injective (S : Subbialgebra K B) :
    Function.Injective S.subtypeBialgHom := Subtype.val_injective

end TauCeti.Subbialgebra

/-- Codomain restriction of a `K`-bialgebra homomorphism `f : A →ₐc[K] B` to a subbialgebra
`S : TauCeti.Subbialgebra K B` containing its image. -/
noncomputable def BialgHom.codRestrict {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) (S : TauCeti.Subbialgebra K B) (h : ∀ x, f x ∈ S) : A →ₐc[K] S := by
  let g : A →ₐ[K] S := (f : A →ₐ[K] B).codRestrict S.toSubalgebra h
  refine BialgHom.ofAlgHom g (AlgHom.ext fun x ↦ CoalgHomClass.counit_comp_apply f x)
    (AlgHom.ext fun x ↦ S.tensorProductMap_val_injective ?_)
  have hmap : (Algebra.TensorProduct.map S.val S.val).comp (Algebra.TensorProduct.map g g) =
      Algebra.TensorProduct.map (f : A →ₐ[K] B) (f : A →ₐ[K] B) := by ext a <;> rfl
  exact (AlgHom.congr_fun hmap (Coalgebra.comul (R := K) x)).trans
    ((AlgHom.congr_fun f.map_comp_comulAlgHom x).trans (S.map_val_comul (g x)).symm)

/-- Definitional underlying algebra homomorphism of `BialgHom.codRestrict`. -/
theorem BialgHom.codRestrict_def {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) (S : TauCeti.Subbialgebra K B) (h : ∀ x, f x ∈ S) :
    (BialgHom.codRestrict f S h : A →ₐ[K] S) = (f : A →ₐ[K] B).codRestrict S.toSubalgebra h :=
  (rfl)

/-- Coercion of `BialgHom.codRestrict f S h x` to `B` equals `f x`. -/
@[simp, grind =]
theorem BialgHom.coe_codRestrict_apply {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) (S : TauCeti.Subbialgebra K B) (h : ∀ x, f x ∈ S) (x : A) :
    (BialgHom.codRestrict f S h x : B) = f x := (rfl)

/-- Composing `S.subtypeBialgHom` with `BialgHom.codRestrict f S h` recovers `f`. -/
@[simp]
theorem BialgHom.subtypeBialgHom_comp_codRestrict {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) (S : TauCeti.Subbialgebra K B) (h : ∀ x, f x ∈ S) :
    S.subtypeBialgHom.comp (BialgHom.codRestrict f S h) = f := by ext x; rfl

/-- Corestriction of `f : A →ₐc[K] B` onto its bundled image subbialgebra `f.rangeBialg`. -/
noncomputable def BialgHom.rangeRestrict {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) : A →ₐc[K] f.rangeBialg :=
  BialgHom.codRestrict f f.rangeBialg fun x ↦ f.mem_rangeBialg.mpr ⟨x, rfl⟩

/-- Definitional unfolding of `BialgHom.rangeRestrict`. -/
theorem BialgHom.rangeRestrict_def {A : Type w} [Semiring A] [Bialgebra K A] (f : A →ₐc[K] B) :
    BialgHom.rangeRestrict f =
      BialgHom.codRestrict f f.rangeBialg (fun x ↦ f.mem_rangeBialg.mpr ⟨x, rfl⟩) := (rfl)

/-- Coercion of `BialgHom.rangeRestrict f x` to `B` equals `f x`. -/
@[simp, grind =]
theorem BialgHom.coe_rangeRestrict_apply {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) (x : A) : (BialgHom.rangeRestrict f x : B) = f x := (rfl)

/-- Corestricting a `K`-bialgebra homomorphism `f : A →ₐc[K] B` onto `f.rangeBialg` yields a
surjective `K`-bialgebra homomorphism. -/
theorem BialgHom.rangeRestrict_surjective {A : Type w} [Semiring A] [Bialgebra K A]
    (f : A →ₐc[K] B) : Function.Surjective (BialgHom.rangeRestrict f) := by
  intro y
  obtain ⟨x, hx⟩ := f.mem_rangeBialg.mp y.property
  exact ⟨x, Subtype.ext hx⟩

/-- Inversion-fixed `ℚ`-subalgebra of `MonoidAlgebra ℚ (Multiplicative (ZMod 3))`. -/
noncomputable def Subalgebra.zmod3InvFixedSubalgebra :
    Subalgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
  AlgHom.equalizer
    (MonoidAlgebra.domCongr ℚ ℚ (MulEquiv.inv (Multiplicative (ZMod 3)))).toAlgHom
    (AlgHom.id ℚ _)

/-- Definitional unfolding of `Subalgebra.zmod3InvFixedSubalgebra`. -/
theorem Subalgebra.zmod3InvFixedSubalgebra_def :
    Subalgebra.zmod3InvFixedSubalgebra =
      AlgHom.equalizer
        (MonoidAlgebra.domCongr ℚ ℚ (MulEquiv.inv (Multiplicative (ZMod 3)))).toAlgHom
        (AlgHom.id ℚ _) := (rfl)

/-- Membership characterization for `Subalgebra.zmod3InvFixedSubalgebra`. -/
@[simp, grind =]
theorem Subalgebra.mem_zmod3InvFixedSubalgebra
    (p : MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :
    p ∈ Subalgebra.zmod3InvFixedSubalgebra ↔
      MonoidAlgebra.domCongr ℚ ℚ (MulEquiv.inv (Multiplicative (ZMod 3))) p = p := Iff.rfl

/-- Positive `[Nontrivial]` witness: `⊤` in `MonoidAlgebra ℚ (Multiplicative (ZMod 3))` is a
subbialgebra. -/
theorem Subalgebra.isSubbialgebra_top_zmod3 :
    (⊤ : Subalgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))).IsSubbialgebra :=
  Subalgebra.IsSubbialgebra.top

/-- Negative `[Nontrivial]` witness: `Subalgebra.zmod3InvFixedSubalgebra` on
`MonoidAlgebra ℚ (Multiplicative (ZMod 3))` is not a subbialgebra. -/
theorem Subalgebra.not_isSubbialgebra_zmod3InvFixedSubalgebra :
    ¬ Subalgebra.zmod3InvFixedSubalgebra.IsSubbialgebra := by
  intro h
  let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let g₂ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
  have hg₁_inv : g₁⁻¹ = g₂ := by decide
  have hg₂_inv : g₂⁻¹ = g₁ := by decide
  have hne : g₁ ≠ g₂ := by decide
  let u : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) :=
    MonoidAlgebra.single g₁ 1 + MonoidAlgebra.single g₂ 1
  have hu : u ∈ Subalgebra.zmod3InvFixedSubalgebra := by
    rw [Subalgebra.mem_zmod3InvFixedSubalgebra]
    simp [u, map_add, MonoidAlgebra.domCongr_single, hg₁_inv, hg₂_inv, add_comm]
  let φ : Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
    (FunLike.evalLinearMap ℚ _ g₁).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hmem := ((Submodule.mem_range_mapIncl_iff_forall_dual
    (Subalgebra.toSubmodule Subalgebra.zmod3InvFixedSubalgebra)
    (Subalgebra.toSubmodule Subalgebra.zmod3InvFixedSubalgebra)
    (Coalgebra.comul (R := ℚ) u)).mp
      ((Subalgebra.isSubbialgebra_iff _).mp h hu)).1 φ
  have hhit : LinearMap.tensorComponent φ (Coalgebra.comul (R := ℚ) u) =
      MonoidAlgebra.single g₁ 1 := by simp [u, φ, hne]
  rw [hhit, Subalgebra.mem_toSubmodule, Subalgebra.mem_zmod3InvFixedSubalgebra] at hmem
  change (MonoidAlgebra.domCongr ℚ ℚ (MulEquiv.inv (Multiplicative (ZMod 3))))
      (MonoidAlgebra.single g₁ 1) = MonoidAlgebra.single g₁ 1 at hmem
  rw [MonoidAlgebra.domCongr_single, MulEquiv.inv_apply, hg₁_inv] at hmem
  have h01 := congrArg (fun p ↦ p.coeff g₁) hmem
  simp [hne.symm] at h01

end SubbialgebrasOverField
