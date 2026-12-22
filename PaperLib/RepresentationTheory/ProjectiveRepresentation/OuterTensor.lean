module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Induction

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Outer Tensor Products of Projective Representations

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.Induction`, this module
develops the outer tensor product of projective representations:

1. **Outer tensor factor sets and lifts**: `ProjectiveRep.outerTensorFactorSet`,
   `ProjectiveRep.instIsFactorSetOuterTensorFactorSet`, `ProjectiveRep.outerTensorProjectiveRep`,
   and `TauCeti.IsProjectiveRep.outerTensor`.
2. **Outer tensor irreducibility**: necessity over any field
   (`ProjectiveRep.isIrreducibleProjectiveRep_and_of_outerTensorProjectiveRep`), sufficiency and
   equivalence over an algebraically closed field
   (`ProjectiveRep.isIrreducibleProjectiveRep_outerTensorProjectiveRep`,
   `ProjectiveRep.isIrreducibleProjectiveRep_outerTensorProjectiveRep_iff`) via projective Burnside
   density.
3. **Domain-authentic `[Nontrivial]` witness over `ℂ`**:
   `ProjectiveRep.exists_nontrivial_outerTensorProjectiveRep_kleinPauli_complex` separating the
   irreducible Pauli tensor square from a reducible trivial-factor tensor product on
   `KleinFour × KleinFour`.

## Main declarations

* `ProjectiveRep.outerTensorFactorSet`, `ProjectiveRep.outerTensorFactorSet_def`,
  `ProjectiveRep.outerTensorFactorSet_apply`, `ProjectiveRep.outerTensorProjectiveRep`,
  `ProjectiveRep.outerTensorProjectiveRep_def`, `ProjectiveRep.outerTensorProjectiveRep_apply`,
  `ProjectiveRep.outerTensorProjectiveRep_tmul`,
  `ProjectiveRep.instIsFactorSetOuterTensorFactorSet`,
  `TauCeti.IsProjectiveRep.outerTensor`.
* `ProjectiveRep.isIrreducibleProjectiveRep_outerTensorProjectiveRep`,
  `ProjectiveRep.isIrreducibleProjectiveRep_and_of_outerTensorProjectiveRep`,
  `ProjectiveRep.isIrreducibleProjectiveRep_outerTensorProjectiveRep_iff`.
* `ProjectiveRep.exists_nontrivial_outerTensorProjectiveRep_kleinPauli_complex`.

## References

* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProjectiveRep

open TauCeti

section OuterTensorDefs

open scoped TensorProduct

section PureDefs

variable {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- **Outer tensor factor set** on `G₁ × G₂`: `(p, q) ↦ α₁ p.1 q.1 * α₂ p.2 q.2`. -/
def outerTensorFactorSet (α₁ : G₁ → G₁ → kˣ) (α₂ : G₂ → G₂ → kˣ) (p q : G₁ × G₂) : kˣ :=
  α₁ p.1 q.1 * α₂ p.2 q.2

/-- Definitional unfolding of `ProjectiveRep.outerTensorFactorSet`. -/
theorem outerTensorFactorSet_def (α₁ : G₁ → G₁ → kˣ) (α₂ : G₂ → G₂ → kˣ) (p q : G₁ × G₂) :
    outerTensorFactorSet α₁ α₂ p q = α₁ p.1 q.1 * α₂ p.2 q.2 := (rfl)

/-- Pointwise evaluation of `outerTensorFactorSet`. -/
@[simp, grind =]
theorem outerTensorFactorSet_apply (α₁ : G₁ → G₁ → kˣ) (α₂ : G₂ → G₂ → kˣ)
    (g₁ h₁ : G₁) (g₂ h₂ : G₂) :
    outerTensorFactorSet α₁ α₂ (g₁, g₂) (h₁, h₂) = α₁ g₁ h₁ * α₂ g₂ h₂ := (rfl)

/-- **Outer tensor product** `ρ₁ ⊠ ρ₂` of projective lifts acting on `V₁ ⊗[k] V₂`. -/
def outerTensorProjectiveRep (ρ₁ : G₁ → V₁ ≃ₗ[k] V₁) (ρ₂ : G₂ → V₂ ≃ₗ[k] V₂)
    (p : G₁ × G₂) : (V₁ ⊗[k] V₂) ≃ₗ[k] (V₁ ⊗[k] V₂) :=
  TensorProduct.congr (ρ₁ p.1) (ρ₂ p.2)

/-- Definitional unfolding of `ProjectiveRep.outerTensorProjectiveRep`. -/
theorem outerTensorProjectiveRep_def (ρ₁ : G₁ → V₁ ≃ₗ[k] V₁) (ρ₂ : G₂ → V₂ ≃ₗ[k] V₂)
    (p : G₁ × G₂) :
    outerTensorProjectiveRep ρ₁ ρ₂ p = TensorProduct.congr (ρ₁ p.1) (ρ₂ p.2) := (rfl)

/-- Evaluation of `outerTensorProjectiveRep` on `p = (g₁, g₂)`. -/
@[simp, grind =]
theorem outerTensorProjectiveRep_apply (ρ₁ : G₁ → V₁ ≃ₗ[k] V₁) (ρ₂ : G₂ → V₂ ≃ₗ[k] V₂)
    (g₁ : G₁) (g₂ : G₂) :
    outerTensorProjectiveRep ρ₁ ρ₂ (g₁, g₂) = TensorProduct.congr (ρ₁ g₁) (ρ₂ g₂) := (rfl)

/-- Evaluation of `outerTensorProjectiveRep` on a pure tensor `v₁ ⊗ₜ[k] v₂`. -/
@[simp, grind =]
theorem outerTensorProjectiveRep_tmul (ρ₁ : G₁ → V₁ ≃ₗ[k] V₁) (ρ₂ : G₂ → V₂ ≃ₗ[k] V₂)
    (p : G₁ × G₂) (v₁ : V₁) (v₂ : V₂) :
    outerTensorProjectiveRep ρ₁ ρ₂ p (v₁ ⊗ₜ[k] v₂) = ρ₁ p.1 v₁ ⊗ₜ[k] ρ₂ p.2 v₂ := (rfl)

end PureDefs

variable {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid G₁] [Monoid G₂]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- The outer tensor product of two normalized factor sets is a normalized factor set on
`G₁ × G₂`. -/
instance instIsFactorSetOuterTensorFactorSet (α₁ : G₁ → G₁ → kˣ) (α₂ : G₂ → G₂ → kˣ)
    [IsFactorSet α₁] [IsFactorSet α₂] : IsFactorSet (outerTensorFactorSet α₁ α₂) := by
  have _ : IsFactorSet (fun p q : G₁ × G₂ ↦ α₁ p.1 q.1) :=
    IsFactorSet.comp (MonoidHom.fst G₁ G₂) α₁
  have _ : IsFactorSet (fun p q : G₁ × G₂ ↦ α₂ p.2 q.2) :=
    IsFactorSet.comp (MonoidHom.snd G₁ G₂) α₂
  exact IsFactorSet.mul (fun p q : G₁ × G₂ ↦ α₁ p.1 q.1) (fun p q : G₁ × G₂ ↦ α₂ p.2 q.2)


end OuterTensorDefs
end ProjectiveRep

namespace TauCeti.IsProjectiveRep

open scoped TensorProduct
open ProjectiveRep

section OuterTensor
variable {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid G₁] [Monoid G₂]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- The outer tensor product of projective representations of `G₁` and `G₂` is a projective
representation of `G₁ × G₂` with factor set `outerTensorFactorSet α₁ α₂`. -/
theorem outerTensor {ρ₁ : G₁ → V₁ ≃ₗ[k] V₁} {ρ₂ : G₂ → V₂ ≃ₗ[k] V₂}
    {α₁ : G₁ → G₁ → kˣ} {α₂ : G₂ → G₂ → kˣ}
    (h₁ : IsProjectiveRep ρ₁ α₁) (h₂ : IsProjectiveRep ρ₂ α₂) :
    IsProjectiveRep (outerTensorProjectiveRep ρ₁ ρ₂) (outerTensorFactorSet α₁ α₂) :=
  (h₁.comp (MonoidHom.fst G₁ G₂)).tensorProduct (h₂.comp (MonoidHom.snd G₁ G₂))

end OuterTensor
end TauCeti.IsProjectiveRep

namespace ProjectiveRep

open TauCeti

section OuterTensorIrreducible

open scoped TensorProduct

/-- **Outer tensor product irreducibility**: over an algebraically closed field `k`, the outer
tensor product `outerTensorProjectiveRep ρ₁ ρ₂` of irreducible projective representations of
arbitrary monoids `G₁` and `G₂` (with `V₁` finite-dimensional) is irreducible. -/
theorem isIrreducibleProjectiveRep_outerTensorProjectiveRep
    {k G₁ G₂ V₁ V₂ : Type*} [Field k] [IsAlgClosed k] [Monoid G₁] [Monoid G₂]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G₁ → V₁ ≃ₗ[k] V₁} {ρ₂ : G₂ → V₂ ≃ₗ[k] V₂} {α₁ : G₁ → G₁ → kˣ} {α₂ : G₂ → G₂ → kˣ}
    (h₁ : IsProjectiveRep ρ₁ α₁) (h₂ : IsProjectiveRep ρ₂ α₂)
    (hirr₁ : IsIrreducibleProjectiveRep ρ₁) (hirr₂ : IsIrreducibleProjectiveRep ρ₂) :
    IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρ₁ ρ₂) := by
  let _ := h₁.isFactorSet; let _ := hirr₁.nontrivial; let _ := hirr₂.nontrivial
  obtain ⟨v₁₀, hv₁₀⟩ := exists_ne (0 : V₁); obtain ⟨v₂₀, hv₂₀⟩ := exists_ne (0 : V₂)
  refine isIrreducibleProjectiveRep_iff.mpr
    ⟨⟨⟨v₁₀ ⊗ₜ[k] v₂₀, 0, tmul_ne_zero hv₁₀ hv₂₀⟩⟩, fun W hW ↦ or_iff_not_imp_left.mpr fun hWne ↦ ?_⟩
  obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hW_left : ∀ (g₁ : G₁) (w : V₁ ⊗[k] V₂), w ∈ W →
      (ρ₁ g₁ : V₁ →ₗ[k] V₁).rTensor V₂ w ∈ W := fun g₁ w hw ↦ by
    have hact : (outerTensorProjectiveRep ρ₁ ρ₂ (g₁, 1) : (V₁ ⊗[k] V₂) →ₗ[k] _) w ∈ W :=
      isProjectiveSubmodule_iff.mp hW (g₁, 1) w hw
    rwa [show (outerTensorProjectiveRep ρ₁ ρ₂ (g₁, 1) : (V₁ ⊗[k] V₂) →ₗ[k] _) =
      (ρ₁ g₁ : V₁ →ₗ[k] V₁).rTensor V₂ by ext v₁ v₂; simp [h₂.map_one]] at hact
  have hW_alg : ∀ r : twistedMonoidAlgebra k G₁ α₁, (h₁.toAlgHom r).rTensor V₂ z ∈ W := by
    let φ := Finsupp.linearCombination k (TwistedMonoidAlgebra.basis k G₁ α₁)
    suffices ∀ f : G₁ →₀ k, (h₁.toAlgHom (φ f)).rTensor V₂ z ∈ W from fun r ↦ by
      simpa [φ, (TwistedMonoidAlgebra.basis k G₁ α₁).linearCombination_repr] using
        this ((TwistedMonoidAlgebra.basis k G₁ α₁).repr r)
    intro f; induction f using Finsupp.induction with
    | zero => simp
    | single_add g₁ c s _ _ hs =>
      rw [map_add, Finsupp.linearCombination_single, map_add, map_smul,
        TwistedMonoidAlgebra.basis_apply, h₁.toAlgHom_of, LinearMap.rTensor_add,
        LinearMap.rTensor_smul, LinearMap.add_apply, LinearMap.smul_apply]
      exact W.add_mem (W.smul_mem c (hW_left g₁ z hzW)) hs
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V₁, TensorProduct.lid k V₂ (f.rTensor V₂ z) ≠ 0 := by
    by_contra! H; apply hz0
    exact tensor_eq_zero_of_forall_rTensor_eq_zero (fun f : Module.Dual k V₁ ↦ f)
      (fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff k v).1 hv) z
      fun f ↦ (TensorProduct.lid k V₂).injective (by simpa only [map_zero] using H f)
  set m : V₂ := TensorProduct.lid k V₂ (f.rTensor V₂ z)
  have hm_all : ∀ v₁ : V₁, v₁ ⊗ₜ[k] m ∈ W := fun v₁ ↦ by
    obtain ⟨r, hr⟩ := toAlgHom_surjective h₁ hirr₁ (f.smulRight v₁)
    have key : ∀ w : V₁ ⊗[k] V₂, (f.smulRight v₁).rTensor V₂ w =
        v₁ ⊗ₜ[k] TensorProduct.lid k V₂ (f.rTensor V₂ w) := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul x y => simp [TensorProduct.smul_tmul]
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂, TensorProduct.tmul_add]
    have hmem := hW_alg r; rwa [hr, key] at hmem
  let U : Submodule k V₂ :=
    { carrier := {v₂ : V₂ | ∀ v₁ : V₁, v₁ ⊗ₜ[k] v₂ ∈ W}
      add_mem' h₁ h₂ v₁ := by rw [TensorProduct.tmul_add]; exact W.add_mem (h₁ v₁) (h₂ v₁)
      zero_mem' v₁ := by rw [TensorProduct.tmul_zero]; exact W.zero_mem
      smul_mem' c _ h v₁ := by rw [TensorProduct.tmul_smul]; exact W.smul_mem c (h v₁) }
  have hU_inv : IsProjectiveSubmodule ρ₂ U := isProjectiveSubmodule_iff.mpr fun g₂ v₂ hv₂ v₁ ↦ by
    simpa [h₁.map_one] using isProjectiveSubmodule_iff.mp hW (1, g₂) (v₁ ⊗ₜ[k] v₂) (hv₂ v₁)
  have hU_top : U = ⊤ := (hirr₂.eq_bot_or_eq_top hU_inv).resolve_left fun hbot ↦
    hf (by have hmU : m ∈ U := hm_all; rwa [hbot] at hmU)
  refine Submodule.eq_top_iff'.mpr fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul v₁ v₂ => exact (hU_top ▸ Submodule.mem_top : v₂ ∈ U) v₁
  | add w₁ w₂ hw₁ hw₂ => exact W.add_mem hw₁ hw₂

private theorem isIrreducible_left_of_outerTensor
    {k G₁ G₂ V₁ V₂ : Type*} [Field k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G₁ → V₁ ≃ₗ[k] V₁} {ρ₂ : G₂ → V₂ ≃ₗ[k] V₂}
    (hnt₁ : Nontrivial V₁) (hnt₂ : Nontrivial V₂)
    (hirr : IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρ₁ ρ₂)) :
    IsIrreducibleProjectiveRep ρ₁ := by
  refine isIrreducibleProjectiveRep_iff.mpr ⟨hnt₁, fun W₁ hW₁ ↦ ?_⟩
  let P : Submodule k (V₁ ⊗[k] V₂) := LinearMap.range (W₁.subtype.rTensor V₂)
  have hP : IsProjectiveSubmodule (outerTensorProjectiveRep ρ₁ ρ₂) P := by
    rw [isProjectiveSubmodule_iff]; rintro ⟨g₁, g₂⟩ _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul w₁ v₂ =>
      exact ⟨⟨ρ₁ g₁ w₁.val, isProjectiveSubmodule_iff.mp hW₁ g₁ w₁.val w₁.property⟩ ⊗ₜ[k] ρ₂ g₂
          v₂, by simp⟩
    | add x y hx hy => rw [map_add, map_add]; exact P.add_mem hx hy
  obtain ⟨v₂₀, hv₂₀⟩ := exists_ne (0 : V₂)
  rcases hirr.eq_bot_or_eq_top hP with hbot | htop
  · refine Or.inl ((Submodule.eq_bot_iff W₁).mpr fun w hw ↦ ?_)
    have hmem : w ⊗ₜ[k] v₂₀ ∈ P := ⟨⟨w, hw⟩ ⊗ₜ[k] v₂₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; by_contra hw0; exact tmul_ne_zero hw0 hv₂₀ hmem
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun v₁ ↦ ?_)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv₂₀
    obtain ⟨x, hx⟩ : v₁ ⊗ₜ[k] v₂₀ ∈ P := htop ▸ Submodule.mem_top
    have hcomp : ∀ u : W₁ ⊗[k] V₂,
        (TensorProduct.rid k V₁) (φ.lTensor V₁ (W₁.subtype.rTensor V₂ u)) ∈ W₁ := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul w v =>
        simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul]; exact W₁.smul_mem _ w.property
      | add a b ha hb => rw [map_add, map_add, map_add]; exact W₁.add_mem ha hb
    have hmem : (φ v₂₀) • v₁ ∈ W₁ := by simpa [hx] using hcomp x
    simpa [inv_smul_smul₀ hφ] using W₁.smul_mem (φ v₂₀)⁻¹ hmem

private theorem nontrivial_left_of_nontrivial_tensor {k V₁ V₂ : Type*} [CommSemiring k]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (h : Nontrivial (V₁ ⊗[k] V₂)) : Nontrivial V₁ := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have _ : Subsingleton (V₁ ⊗[k] V₂) := ⟨fun x y ↦ by
    have h0 : ∀ z : V₁ ⊗[k] V₂, z = 0 := fun z ↦ TensorProduct.inductionOn z
      (fun v₁ _ ↦ by rw [Subsingleton.elim v₁ 0, TensorProduct.zero_tmul])
      (fun _ _ h1 h2 ↦ by rw [h1, h2, add_zero])
    exact (h0 x).trans (h0 y).symm⟩
  exact false_of_nontrivial_of_subsingleton (V₁ ⊗[k] V₂)

/-- Over any field `k`, if the outer tensor product `outerTensorProjectiveRep ρ₁ ρ₂` is
irreducible, then both factors `ρ₁` and `ρ₂` are irreducible. -/
theorem isIrreducibleProjectiveRep_and_of_outerTensorProjectiveRep
    {k G₁ G₂ V₁ V₂ : Type*} [Field k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G₁ → V₁ ≃ₗ[k] V₁} {ρ₂ : G₂ → V₂ ≃ₗ[k] V₂}
    (hirr : IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρ₁ ρ₂)) :
    IsIrreducibleProjectiveRep ρ₁ ∧ IsIrreducibleProjectiveRep ρ₂ := by
  let swap := TensorProduct.comm k V₁ V₂
  have _ := hirr.nontrivial
  have hnt₁ := nontrivial_left_of_nontrivial_tensor hirr.nontrivial
  have hnt₂ := nontrivial_left_of_nontrivial_tensor swap.symm.toEquiv.nontrivial
  refine ⟨isIrreducible_left_of_outerTensor hnt₁ hnt₂ hirr, ?_⟩
  have hirr_swap : IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρ₂ ρ₁) := by
    refine isIrreducibleProjectiveRep_iff.mpr ⟨swap.symm.toEquiv.nontrivial, fun W hW ↦ ?_⟩
    let W' : Submodule k (V₁ ⊗[k] V₂) := W.comap swap.toLinearMap
    have hcomm : ∀ (g₁ : G₁) (g₂ : G₂) (y : V₁ ⊗[k] V₂), swap (outerTensorProjectiveRep ρ₁ ρ₂
        (g₁, g₂) y) = outerTensorProjectiveRep ρ₂ ρ₁ (g₂, g₁) (swap y) := fun g₁ g₂ y ↦ by
      induction y using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ ha hb => simp only [map_add, ha, hb]
    have hW' : IsProjectiveSubmodule (outerTensorProjectiveRep ρ₁ ρ₂) W' := by
      rw [isProjectiveSubmodule_iff]; rintro ⟨g₁, g₂⟩ x hx
      change swap (outerTensorProjectiveRep ρ₁ ρ₂ (g₁, g₂) x) ∈ W; rw [hcomm]
      exact isProjectiveSubmodule_iff.mp hW (g₂, g₁) (swap x) hx
    have hmap : W'.map swap.toLinearMap = W :=
      Submodule.map_comap_eq_of_surjective swap.surjective W
    rcases hirr.eq_bot_or_eq_top hW' with hbot | htop
    · exact Or.inl (by rw [← hmap, hbot, Submodule.map_bot])
    · exact Or.inr (by rw [← hmap, htop, Submodule.map_top, LinearEquiv.range])
  exact isIrreducible_left_of_outerTensor hnt₂ hnt₁ hirr_swap

/-- **Outer tensor irreducibility equivalence**: over an algebraically closed field `k`, when
`V₁` is finite-dimensional, `outerTensorProjectiveRep ρ₁ ρ₂` is irreducible iff both `ρ₁` and
`ρ₂` are irreducible. -/
theorem isIrreducibleProjectiveRep_outerTensorProjectiveRep_iff
    {k G₁ G₂ V₁ V₂ : Type*} [Field k] [IsAlgClosed k] [Monoid G₁] [Monoid G₂]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G₁ → V₁ ≃ₗ[k] V₁} {ρ₂ : G₂ → V₂ ≃ₗ[k] V₂} {α₁ : G₁ → G₁ → kˣ} {α₂ : G₂ → G₂ → kˣ}
    (h₁ : IsProjectiveRep ρ₁ α₁) (h₂ : IsProjectiveRep ρ₂ α₂) :
    IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρ₁ ρ₂) ↔
      IsIrreducibleProjectiveRep ρ₁ ∧ IsIrreducibleProjectiveRep ρ₂ :=
  ⟨fun hirr ↦ isIrreducibleProjectiveRep_and_of_outerTensorProjectiveRep hirr,
   fun ⟨hirr₁, hirr₂⟩ ↦ isIrreducibleProjectiveRep_outerTensorProjectiveRep h₁ h₂ hirr₁ hirr₂⟩

end OuterTensorIrreducible

section Witnesses

open scoped TensorProduct

/-- **Witness 3 (Outer tensor product irreducibility vs reducibility over `ℂ`)**:
`outerTensorProjectiveRep (kleinPauliRep ℂ) (kleinPauliRep ℂ)` is a `4`-dimensional irreducible
projective representation of `KleinFour × KleinFour` on `(ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)`, whereas replacing
the first factor by the trivial lift on `ℂ × ℂ` yields a reducible outer tensor product. -/
theorem exists_nontrivial_outerTensorProjectiveRep_kleinPauli_complex :
    let ρP := kleinPauliRep ℂ
    let ρT : KleinFour → ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) := fun _ ↦ LinearEquiv.refl ℂ (ℂ × ℂ)
    Nontrivial ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) ∧ Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) = 4 ∧
      IsProjectiveRep (outerTensorProjectiveRep ρP ρP)
        (outerTensorFactorSet (kleinFourCocycle ℂ) (kleinFourCocycle ℂ)) ∧
      IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρP ρP) ∧
      IsProjectiveRep (outerTensorProjectiveRep ρT ρP)
        (outerTensorFactorSet (1 : KleinFour → KleinFour → ℂˣ) (kleinFourCocycle ℂ)) ∧
      ¬ IsIrreducibleProjectiveRep (outerTensorProjectiveRep ρT ρP) := by
  have hirrP := isIrreducibleProjectiveRep_kleinPauliRep (by simp : ringChar ℂ ≠ 2)
  have hirrPP := isIrreducibleProjectiveRep_outerTensorProjectiveRep
    (isProjectiveRep_kleinPauliRep ℂ) (isProjectiveRep_kleinPauliRep ℂ) hirrP hirrP
  have hT : IsProjectiveRep (fun _ : KleinFour ↦ LinearEquiv.refl ℂ (ℂ × ℂ))
      (1 : KleinFour → KleinFour → ℂˣ) := IsProjectiveRep.of_monoidHom 1
  have hnotT : ¬ IsIrreducibleProjectiveRep (fun _ : KleinFour ↦ LinearEquiv.refl ℂ (ℂ × ℂ)) := by
    intro hirrT; let W : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
    rcases hirrT.eq_bot_or_eq_top (W := W) (isProjectiveSubmodule_iff.mpr fun _ _ hw ↦ hw) with
      hbot | htop
    · have h0 : ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := hbot ▸ (by simp [W])
      exact one_ne_zero (congrArg Prod.fst h0)
    · have hmem : ((0 : ℂ), (1 : ℂ)) ∈ W := htop ▸ Submodule.mem_top; simp [W] at hmem
  refine ⟨hirrPP.nontrivial, by simp [Module.finrank_tensorProduct],
    (isProjectiveRep_kleinPauliRep ℂ).outerTensor (isProjectiveRep_kleinPauliRep ℂ), hirrPP,
    hT.outerTensor (isProjectiveRep_kleinPauliRep ℂ),
    fun h ↦ hnotT (isIrreducibleProjectiveRep_and_of_outerTensorProjectiveRep h).1⟩

end Witnesses

end ProjectiveRep
