module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Complex.Conjugation

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

/-!
# Linear-Algebraic CR Subspaces and Canonical $(1, 0)$-Cotangent Fibers

Foundational linear-algebraic theory for Cauchy–Riemann (CR) subspaces inside the complexification
`ℂ ⊗[ℝ] W` of a real vector space `W`: conjugate subspaces `conjSubmodule V`, underlying real
distributions `realDistributionSubmodule V`, real-part linear equivalences, dimension and real-basis
theorems under CR transversality `Disjoint V (conjSubmodule V)`, concrete positive and negative
transversality witnesses on `ℝ × ℝ × ℝ`, and canonical `(1, 0)`-cotangent fibers `lambda10Fiber V`
with their dual isomorphism `lambda10Fiber V ≃ₗ[ℂ] Module.Dual ℂ V`.

## Main declarations

- `CRManifold.conjSubmodule`, `CRManifold.conjSubmodule_def`, `CRManifold.mem_conjSubmodule_iff`,
  `CRManifold.conjSubmodule_conjSubmodule`, `CRManifold.conjSubmodule_bot`,
  `CRManifold.conjSubmodule_sup`, `CRManifold.conjSubmodule_inf`,
  `CRManifold.conjSubmoduleSemilinearEquiv`, `CRManifold.finrank_conjSubmodule`.
- `CRManifold.realDistributionSubmodule`, `CRManifold.realDistributionSubmodule_def`,
  `CRManifold.mem_realDistributionSubmodule_iff`,
  `CRManifold.realDistributionSubmodule_conjSubmodule`, `CRManifold.finrank_sup_conjSubmodule`,
  `CRManifold.twoRealPartLinearEquiv`, `CRManifold.finrank_realDistributionSubmodule`,
  `CRManifold.realDistributionBasis`.
- `CRManifold.standardCRModelGenerator`, `CRManifold.standardCRModelSubmodule`,
  `CRManifold.disjoint_standardCRModelSubmodule`, `CRManifold.finrank_standardCRModelSubmodule`,
  `CRManifold.realLineComplexSubmodule`, `CRManifold.not_disjoint_realLineComplexSubmodule`.
- `CRManifold.b10Submodule`, `CRManifold.b10Submodule_def`, `CRManifold.mem_b10Submodule_iff`,
  `CRManifold.contactAnnihilatorSubmodule`, `CRManifold.contactAnnihilatorSubmodule_def`,
  `CRManifold.mem_contactAnnihilatorSubmodule_iff`,
  `CRManifold.contactAnnihilatorSubmodule_le_b10Submodule`, `CRManifold.lambda10Fiber`,
  `CRManifold.lambda10FiberEquivDual`, `CRManifold.lambda10FiberEquivDual_apply_mk`,
  `CRManifold.finrank_lambda10Fiber`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Module Set TauCeti
open scoped TensorProduct

namespace CRManifold

/-! ### 1. Linear-algebraic CR subspaces and real distributions -/

section LinearCR

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The **conjugate complex subspace** `V̄ = {z ∈ ℂ ⊗[ℝ] W | z̄ ∈ V}` of `V ⊆ ℂ ⊗[ℝ] W` under
`TauCeti.tmulConj`. -/
def conjSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℂ (ℂ ⊗[ℝ] W) where
  carrier := {z | tmulConj W z ∈ V}
  add_mem' {z w} hz hw := by rw [Set.mem_ofPred_eq, map_add]; exact V.add_mem hz hw
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact V.zero_mem
  smul_mem' c z hz := by rw [Set.mem_ofPred_eq, map_smulₛₗ]; exact V.smul_mem _ hz

/-- Carrier characterization of `CRManifold.conjSubmodule`. -/
theorem conjSubmodule_def (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    (conjSubmodule V : Set (ℂ ⊗[ℝ] W)) = {z | tmulConj W z ∈ V} := (rfl)

@[simp, grind =]
theorem mem_conjSubmodule_iff {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {z : ℂ ⊗[ℝ] W} :
    z ∈ conjSubmodule V ↔ tmulConj W z ∈ V := (Iff.rfl)

/-- Conjugation symmetry of membership in `CRManifold.conjSubmodule`. -/
theorem tmulConj_mem_conjSubmodule_iff {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {z : ℂ ⊗[ℝ] W} :
    tmulConj W z ∈ conjSubmodule V ↔ z ∈ V := by rw [mem_conjSubmodule_iff, tmulConj_tmulConj]

/-- Conjugating a complex subspace twice recovers the original subspace. -/
@[simp]
theorem conjSubmodule_conjSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    conjSubmodule (conjSubmodule V) = V := by
  ext z; rw [mem_conjSubmodule_iff, mem_conjSubmodule_iff, tmulConj_tmulConj]

/-- The conjugate of the zero complex subspace is zero. -/
@[simp]
theorem conjSubmodule_bot : conjSubmodule (⊥ : Submodule ℂ (ℂ ⊗[ℝ] W)) = ⊥ := by
  ext z
  rw [mem_conjSubmodule_iff, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa [h] using (tmulConj_tmulConj W z).symm, fun h ↦ by simp [h]⟩

/-- Complex conjugation of subspaces distributes over `⊔`. -/
@[simp]
theorem conjSubmodule_sup (V₁ V₂ : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    conjSubmodule (V₁ ⊔ V₂) = conjSubmodule V₁ ⊔ conjSubmodule V₂ := by
  refine le_antisymm (fun z hz ↦ ?_)
    (sup_le (fun _ h ↦ Submodule.mem_sup_left h) (fun _ h ↦ Submodule.mem_sup_right h))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz
  have hz_eq : z = tmulConj W a + tmulConj W b := by rw [← tmulConj_tmulConj W z, ← hab, map_add]
  rw [hz_eq]
  exact Submodule.add_mem_sup (tmulConj_mem_conjSubmodule_iff.mpr ha)
    (tmulConj_mem_conjSubmodule_iff.mpr hb)

/-- Complex conjugation of subspaces distributes over `⊓`. -/
@[simp]
theorem conjSubmodule_inf (V₁ V₂ : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    conjSubmodule (V₁ ⊓ V₂) = conjSubmodule V₁ ⊓ conjSubmodule V₂ := by ext z; simp

/-- Conjugate-linear isomorphism `V ≃ₛₗ[starRingEnd ℂ] conjSubmodule V` induced by `tmulConj`. -/
def conjSubmoduleSemilinearEquiv (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    V ≃ₛₗ[starRingEnd ℂ] conjSubmodule V where
  toFun z := ⟨tmulConj W z.val, tmulConj_mem_conjSubmodule_iff.mpr z.property⟩
  map_add' z w := Subtype.ext (map_add (tmulConj W) z.val w.val)
  map_smul' c z := Subtype.ext (map_smulₛₗ (tmulConj W) c z.val)
  invFun w := ⟨tmulConj W w.val, w.property⟩
  left_inv z := Subtype.ext (tmulConj_tmulConj W z.val)
  right_inv w := Subtype.ext (tmulConj_tmulConj W w.val)

@[simp]
theorem coe_conjSubmoduleSemilinearEquiv_apply (V : Submodule ℂ (ℂ ⊗[ℝ] W)) (z : V) :
    (conjSubmoduleSemilinearEquiv V z : ℂ ⊗[ℝ] W) = tmulConj W z.val := (rfl)

@[simp]
theorem coe_conjSubmoduleSemilinearEquiv_symm_apply (V : Submodule ℂ (ℂ ⊗[ℝ] W))
    (w : conjSubmodule V) :
    ((conjSubmoduleSemilinearEquiv V).symm w : ℂ ⊗[ℝ] W) = tmulConj W w.val := (rfl)

private def conjSubmoduleRealLinearEquiv (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    V ≃ₗ[ℝ] conjSubmodule V where
  toFun := conjSubmoduleSemilinearEquiv V
  map_add' := map_add (conjSubmoduleSemilinearEquiv V)
  map_smul' r z := Subtype.ext <| by
    change tmulConj W ((r : ℂ) • z.val) = (r : ℂ) • tmulConj W z.val
    rw [map_smulₛₗ, Complex.conj_ofReal]
  invFun := (conjSubmoduleSemilinearEquiv V).symm
  left_inv := (conjSubmoduleSemilinearEquiv V).left_inv
  right_inv := (conjSubmoduleSemilinearEquiv V).right_inv

/-- Complex conjugation preserves complex `finrank`: `dim_ℂ V̄ = dim_ℂ V`. -/
theorem finrank_conjSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    Module.finrank ℂ (conjSubmodule V) = Module.finrank ℂ V := by
  have hreal := (conjSubmoduleRealLinearEquiv V).symm.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ ↥(conjSubmodule V),
    ← Module.finrank_mul_finrank ℝ ℂ ↥V, Complex.finrank_real_complex] at hreal
  exact Nat.mul_left_cancel zero_lt_two hreal

/-- If `V` is finite-dimensional over `ℂ`, then so is `conjSubmodule V`. -/
instance instModuleFiniteConjSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) [Module.Finite ℂ V] :
    Module.Finite ℂ (conjSubmodule V) := by
  have : Module.Finite ℝ V := FiniteDimensional.trans ℝ ℂ V
  have : Module.Finite ℝ (conjSubmodule V) := Module.Finite.equiv (conjSubmoduleRealLinearEquiv V)
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (conjSubmodule V)

/-- Under CR transversality `V ∩ V̄ = {0}`, `dim_ℂ (V + V̄) = 2 * dim_ℂ V`. -/
theorem finrank_sup_conjSubmodule {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) [Module.Finite ℂ V] :
    Module.finrank ℂ ↥(V ⊔ conjSubmodule V) = 2 * Module.finrank ℂ V := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V (conjSubmodule V)
  rwa [hdisj.eq_bot, finrank_bot, add_zero, finrank_conjSubmodule, ← two_mul] at hgrass

/-- The **underlying real distribution subspace**
`P = {v ∈ W | 1 ⊗ₜ v ∈ V ⊔ conjSubmodule V}` associated to `V ⊆ ℂ ⊗[ℝ] W`. -/
def realDistributionSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℝ W where
  carrier := {v : W | (1 : ℂ) ⊗ₜ[ℝ] v ∈ V ⊔ conjSubmodule V}
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_add]; exact (V ⊔ conjSubmodule V).add_mem hu hv
  zero_mem' := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_zero]; exact (V ⊔ conjSubmodule V).zero_mem
  smul_mem' r v hv := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_smul]; exact (V ⊔ conjSubmodule V).smul_mem (r : ℂ) hv

/-- Carrier characterization of `CRManifold.realDistributionSubmodule`. -/
theorem realDistributionSubmodule_def (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    (realDistributionSubmodule V : Set W) = {v : W | (1 : ℂ) ⊗ₜ[ℝ] v ∈ V ⊔ conjSubmodule V} :=
  (rfl)

@[simp, grind =]
theorem mem_realDistributionSubmodule_iff {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {v : W} :
    v ∈ realDistributionSubmodule V ↔ (1 : ℂ) ⊗ₜ[ℝ] v ∈ V ⊔ conjSubmodule V := (Iff.rfl)

/-- `realDistributionSubmodule` is invariant under replacing `V` by `conjSubmodule V`. -/
@[simp]
theorem realDistributionSubmodule_conjSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    realDistributionSubmodule (conjSubmodule V) = realDistributionSubmodule V := by
  ext v; simp [sup_comm]

private theorem one_tmul_two_smul_realPart (u : ℂ ⊗[ℝ] W) :
    (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • realPart W u) = u + tmulConj W u := by
  calc
    (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • realPart W u) =
        ((1 : ℂ) ⊗ₜ[ℝ] realPart W u + Complex.I ⊗ₜ[ℝ] imaginaryPart W u) +
          ((1 : ℂ) ⊗ₜ[ℝ] realPart W u - Complex.I ⊗ₜ[ℝ] imaginaryPart W u) := by
      rw [two_smul, TensorProduct.tmul_add]; abel
    _ = u + tmulConj W u := by
      rw [one_tmul_realPart_add_I_tmul_imaginaryPart, ← tmulConj_eq_one_tmul_sub_I_tmul]

/-- For every `z ∈ V`, `2 • realPart W z ∈ realDistributionSubmodule V`. -/
theorem two_smul_realPart_mem_realDistributionSubmodule {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    {z : ℂ ⊗[ℝ] W} (hz : z ∈ V) : (2 : ℝ) • realPart W z ∈ realDistributionSubmodule V := by
  rw [mem_realDistributionSubmodule_iff, one_tmul_two_smul_realPart]
  exact Submodule.add_mem_sup hz (tmulConj_mem_conjSubmodule_iff.mpr hz)

/-- For every `z ∈ V`, `realPart W z ∈ realDistributionSubmodule V`. -/
theorem realPart_mem_realDistributionSubmodule {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    {z : ℂ ⊗[ℝ] W} (hz : z ∈ V) : realPart W z ∈ realDistributionSubmodule V := by
  have h := (realDistributionSubmodule V).smul_mem (2⁻¹ : ℝ)
    (two_smul_realPart_mem_realDistributionSubmodule hz)
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h

/-- For every `z ∈ V`, `imaginaryPart W z ∈ realDistributionSubmodule V`. -/
theorem imaginaryPart_mem_realDistributionSubmodule {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    {z : ℂ ⊗[ℝ] W} (hz : z ∈ V) : imaginaryPart W z ∈ realDistributionSubmodule V := by
  simpa using realPart_mem_realDistributionSubmodule (V.smul_mem (-Complex.I) hz)

/-- **Real-part isomorphism for CR subspaces**: when `V ∩ V̄ = {0}`, `z ↦ 2 • realPart W z` is an
`ℝ`-linear isomorphism `V.restrictScalars ℝ ≃ₗ[ℝ] realDistributionSubmodule V`. -/
def twoRealPartLinearEquiv {V : Submodule ℂ (ℂ ⊗[ℝ] W)} (hdisj : Disjoint V (conjSubmodule V)) :
    V.restrictScalars ℝ ≃ₗ[ℝ] realDistributionSubmodule V :=
  LinearEquiv.ofBijective
    { toFun := fun z ↦
        ⟨(2 : ℝ) • realPart W z.val, two_smul_realPart_mem_realDistributionSubmodule z.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [smul_add])
      map_smul' := fun r z ↦ Subtype.ext <| by
        change (2 : ℝ) • realPart W (r • z.val) = r • ((2 : ℝ) • realPart W z.val)
        rw [map_smul, smul_comm] } ⟨by
    rw [injective_iff_map_eq_zero]; intro z hz
    have h2 : (2 : ℝ) • realPart W z.val = 0 := congrArg Subtype.val hz
    have hsum : z.val + tmulConj W z.val = 0 := by
      rw [← one_tmul_two_smul_realPart, h2, TensorProduct.tmul_zero]
    have hconj : z.val ∈ conjSubmodule V := by
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact (conjSubmodule V).neg_mem (tmulConj_mem_conjSubmodule_iff.mpr z.property)
    exact Subtype.ext (hdisj.le_bot ⟨z.property, hconj⟩), by
    rintro ⟨v, hv⟩
    obtain ⟨z, hz, u, hu, hvu⟩ := Submodule.mem_sup.mp hv
    set w : ℂ ⊗[ℝ] W := tmulConj W u
    have hw : w ∈ V := hu
    rw [show u = tmulConj W w from (tmulConj_tmulConj W u).symm] at hvu
    have hvu_conj : (1 : ℂ) ⊗ₜ[ℝ] v = tmulConj W z + w := by
      calc (1 : ℂ) ⊗ₜ[ℝ] v = tmulConj W ((1 : ℂ) ⊗ₜ[ℝ] v) := by simp
        _ = tmulConj W (z + tmulConj W w) := by rw [hvu]
        _ = tmulConj W z + w := by rw [map_add, tmulConj_tmulConj]
    have hdiff_fix : tmulConj W (z - w) = z - w := by
      rw [map_sub]
      calc tmulConj W z - tmulConj W w
          = (tmulConj W z + w) - (z + tmulConj W w) + (z - w) := by abel
        _ = (1 : ℂ) ⊗ₜ[ℝ] v - (1 : ℂ) ⊗ₜ[ℝ] v + (z - w) := by rw [← hvu_conj, ← hvu]
        _ = z - w := by abel
    have hzw_V : z - w ∈ V := V.sub_mem hz hw
    have hzw_conj : z - w ∈ conjSubmodule V := by rw [mem_conjSubmodule_iff, hdiff_fix]; exact hzw_V
    rw [(sub_eq_zero.mp (hdisj.le_bot ⟨hzw_V, hzw_conj⟩)).symm, ← one_tmul_two_smul_realPart] at hvu
    have hv_eq : (2 : ℝ) • realPart W z = v := by simpa using congrArg (realPart W) hvu
    exact ⟨⟨z, hz⟩, Subtype.ext hv_eq⟩⟩

@[simp]
theorem coe_twoRealPartLinearEquiv_apply {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (z : V.restrictScalars ℝ) :
    (twoRealPartLinearEquiv hdisj z : W) = (2 : ℝ) • realPart W z.val := (rfl)

@[simp]
theorem realPart_twoRealPartLinearEquiv_symm_apply {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (v : realDistributionSubmodule V) :
    realPart W ((twoRealPartLinearEquiv hdisj).symm v).val = (2⁻¹ : ℝ) • v.val := by
  have h := coe_twoRealPartLinearEquiv_apply hdisj ((twoRealPartLinearEquiv hdisj).symm v)
  rw [LinearEquiv.apply_symm_apply] at h; rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

@[simp]
theorem twoRealPartLinearEquiv_symm_apply_add_tmulConj {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (v : realDistributionSubmodule V) :
    ((twoRealPartLinearEquiv hdisj).symm v).val +
        tmulConj W ((twoRealPartLinearEquiv hdisj).symm v).val = (1 : ℂ) ⊗ₜ[ℝ] v.val := by
  rw [← one_tmul_two_smul_realPart, realPart_twoRealPartLinearEquiv_symm_apply, smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul]

@[simp]
theorem twoRealPartLinearEquiv_symm_apply_realPart {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) {z : ℂ ⊗[ℝ] W} (hz : z ∈ V) :
    ((twoRealPartLinearEquiv hdisj).symm
        ⟨realPart W z, realPart_mem_realDistributionSubmodule hz⟩).val = (2⁻¹ : ℝ) • z := by
  have heq : (twoRealPartLinearEquiv hdisj).symm
      ⟨realPart W z, realPart_mem_realDistributionSubmodule hz⟩ =
      ⟨(2⁻¹ : ℝ) • z, V.smul_mem ((2⁻¹ : ℝ) : ℂ) hz⟩ := by
    rw [LinearEquiv.symm_apply_eq]; apply Subtype.ext
    rw [coe_twoRealPartLinearEquiv_apply, map_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
      one_smul]
  exact congrArg Subtype.val heq

@[simp]
theorem twoRealPartLinearEquiv_symm_apply_imaginaryPart {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) {z : ℂ ⊗[ℝ] W} (hz : z ∈ V) :
    ((twoRealPartLinearEquiv hdisj).symm
        ⟨imaginaryPart W z, imaginaryPart_mem_realDistributionSubmodule hz⟩).val =
      (2⁻¹ : ℝ) • ((-Complex.I) • z) := by
  have hzI : (-Complex.I) • z ∈ V := V.smul_mem (-Complex.I) hz
  have him : (⟨imaginaryPart W z, imaginaryPart_mem_realDistributionSubmodule hz⟩ :
      realDistributionSubmodule V) =
      ⟨realPart W ((-Complex.I) • z), realPart_mem_realDistributionSubmodule hzI⟩ :=
    Subtype.ext (by simp)
  rw [him]; exact twoRealPartLinearEquiv_symm_apply_realPart hdisj hzI

private def restrictScalarsRealLinearEquiv (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    V ≃ₗ[ℝ] V.restrictScalars ℝ :=
  { toFun := fun z ↦ ⟨z.val, z.property⟩, invFun := fun z ↦ ⟨z.val, z.property⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Under CR transversality `V ∩ V̄ = {0}`, `dim_ℝ P = 2 * dim_ℂ V`. -/
theorem finrank_realDistributionSubmodule {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) :
    Module.finrank ℝ (realDistributionSubmodule V) = 2 * Module.finrank ℂ V := by
  rw [← ((restrictScalarsRealLinearEquiv V).trans (twoRealPartLinearEquiv hdisj)).finrank_eq,
    ← Module.finrank_mul_finrank ℝ ℂ ↥V, Complex.finrank_real_complex]

/-- **Real basis of the underlying CR distribution**: given `hdisj : Disjoint V (conjSubmodule V)`
and `b : Module.Basis (Fin n) ℂ V`, the vectors `realPart W (b j).1` (on `Sum.inl j`) and
`imaginaryPart W (b j).1` (on `Sum.inr j`) form an `ℝ`-basis of `realDistributionSubmodule V`. -/
def realDistributionBasis {n : ℕ} {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (b : Module.Basis (Fin n) ℂ V) :
    Module.Basis (Fin n ⊕ Fin n) ℝ (realDistributionSubmodule V) := by
  have : Module.Finite ℂ V := Module.Finite.of_basis b
  have : Module.Finite ℝ V := FiniteDimensional.trans ℝ ℂ V
  let eVR := (restrictScalarsRealLinearEquiv V).trans (twoRealPartLinearEquiv hdisj)
  have : FiniteDimensional ℝ (realDistributionSubmodule V) := Module.Finite.equiv eVR
  let fam : Fin n ⊕ Fin n → realDistributionSubmodule V :=
    Sum.elim
      (fun j ↦ ⟨realPart W (b j).val, realPart_mem_realDistributionSubmodule (b j).property⟩)
      (fun j ↦ ⟨imaginaryPart W (b j).val,
        imaginaryPart_mem_realDistributionSubmodule (b j).property⟩)
  have hli : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgW : ∑ j : Fin n,
        (g (Sum.inl j) • realPart W (b j).val + g (Sum.inr j) • imaginaryPart W (b j).val) = 0 := by
      simpa [fam, Fintype.sum_sum_type, Finset.sum_add_distrib] using congrArg Subtype.val hg
    let c : Fin n → ℂ := fun j ↦
      ((2⁻¹ * g (Sum.inl j) : ℝ) : ℂ) - ((2⁻¹ * g (Sum.inr j) : ℝ) : ℂ) * Complex.I
    have hz : ∑ j : Fin n, c j • b j = 0 := by
      refine (map_eq_zero_iff eVR eVR.injective).mp (Subtype.ext ?_)
      simp only [eVR, LinearEquiv.trans_apply, coe_twoRealPartLinearEquiv_apply,
        restrictScalarsRealLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_zero, Submodule.coe_sum, map_sum, ← hgW]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Submodule.coe_smul, realPart_smul]
      have hre : (c j).re = 2⁻¹ * g (Sum.inl j) := by simp [c]
      have him : (c j).im = -(2⁻¹ * g (Sum.inr j)) := by simp [c]
      rw [hre, him, smul_sub, smul_smul, smul_smul]; module
    have hc0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hz
    rintro (j | j)
    · have hre : (c j).re = 0 := by rw [hc0 j, Complex.zero_re]
      simp only [c, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero] at hre
      linarith
    · have him : (c j).im = 0 := by rw [hc0 j, Complex.zero_im]
      simp only [c, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_eq_zero] at him
      linarith
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ (realDistributionSubmodule V) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, finrank_realDistributionSubmodule hdisj,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact basisOfLinearIndependentOfCardEqFinrank' fam hli hcard

@[simp]
theorem coe_realDistributionBasis_inl {n : ℕ} {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (b : Module.Basis (Fin n) ℂ V) (j : Fin n) :
    (realDistributionBasis hdisj b (Sum.inl j) : W) = realPart W (b j).val := by
  simp [realDistributionBasis]

@[simp]
theorem coe_realDistributionBasis_inr {n : ℕ} {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (b : Module.Basis (Fin n) ℂ V) (j : Fin n) :
    (realDistributionBasis hdisj b (Sum.inr j) : W) = imaginaryPart W (b j).val := by
  simp [realDistributionBasis]

end LinearCR

/-! ### 2. Concrete CR transversality witnesses on `ℝ × ℝ × ℝ` -/

section LinearCRWitnesses

/-- Canonical `(1, 0)`-generator `1 ⊗ₜ (1, 0, 0) - I ⊗ₜ (0, 1, 0)` on `ℝ × ℝ × ℝ`. -/
def standardCRModelGenerator : ℂ ⊗[ℝ] (ℝ × ℝ × ℝ) :=
  (1 : ℂ) ⊗ₜ[ℝ] ((1, 0, 0) : ℝ × ℝ × ℝ) - Complex.I ⊗ₜ[ℝ] ((0, 1, 0) : ℝ × ℝ × ℝ)

/-- Definitional formula for `CRManifold.standardCRModelGenerator`. -/
theorem standardCRModelGenerator_def :
    standardCRModelGenerator =
      (1 : ℂ) ⊗ₜ[ℝ] ((1, 0, 0) : ℝ × ℝ × ℝ) - Complex.I ⊗ₜ[ℝ] ((0, 1, 0) : ℝ × ℝ × ℝ) := (rfl)

/-- Positive CR subspace witness `span_ℂ {1 ⊗ₜ (1, 0, 0) - I ⊗ₜ (0, 1, 0)}` in
`ℂ ⊗[ℝ] (ℝ × ℝ × ℝ)`. -/
def standardCRModelSubmodule : Submodule ℂ (ℂ ⊗[ℝ] (ℝ × ℝ × ℝ)) :=
  Submodule.span ℂ {standardCRModelGenerator}

/-- Definitional formula for `CRManifold.standardCRModelSubmodule`. -/
theorem standardCRModelSubmodule_def :
    standardCRModelSubmodule = Submodule.span ℂ {standardCRModelGenerator} := (rfl)

/-- The canonical `(1, 0)`-generator on `ℝ × ℝ × ℝ` is nonzero. -/
theorem standardCRModelGenerator_ne_zero : standardCRModelGenerator ≠ 0 := fun h ↦ by
  have hre : realPart (ℝ × ℝ × ℝ) standardCRModelGenerator = (1, 0, 0) := by
    simp [standardCRModelGenerator]
  rw [h, map_zero] at hre; have h1 := congrArg Prod.fst hre; norm_num at h1

/-- Positive witness: `standardCRModelSubmodule` has complex dimension `1`. -/
theorem finrank_standardCRModelSubmodule : Module.finrank ℂ standardCRModelSubmodule = 1 :=
  finrank_span_singleton standardCRModelGenerator_ne_zero

/-- Positive witness: `standardCRModelSubmodule` satisfies `V ∩ V̄ = {0}`. -/
theorem disjoint_standardCRModelSubmodule :
    Disjoint standardCRModelSubmodule (conjSubmodule standardCRModelSubmodule) := by
  rw [Submodule.disjoint_def]; intro u hu hconj
  rw [standardCRModelSubmodule, Submodule.mem_span_singleton] at hu
  rw [mem_conjSubmodule_iff, standardCRModelSubmodule, Submodule.mem_span_singleton] at hconj
  obtain ⟨c, rfl⟩ := hu; obtain ⟨d, hd⟩ := hconj
  have hre := congrArg (realPart (ℝ × ℝ × ℝ)) hd.symm
  have him := congrArg (imaginaryPart (ℝ × ℝ × ℝ)) hd.symm
  simp only [realPart_tmulConj, imaginaryPart_tmulConj, realPart_smul, imaginaryPart_smul,
    standardCRModelGenerator, map_sub, realPart_tmul, imaginaryPart_tmul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at hre him
  have h1 : c.re = d.re := by simpa using congrArg Prod.fst hre
  have h2 : c.im = d.im := by simpa using congrArg (Prod.fst ∘ Prod.snd) hre
  have h3 : -c.im = d.im := by simpa using congrArg Prod.fst him
  have h4 : c.re = -d.re := by simpa using congrArg (Prod.fst ∘ Prod.snd) him
  rw [show c = 0 from Complex.ext (by simp; linarith) (by simp; linarith), zero_smul]

/-- Negative CR transversality witness `span_ℂ {1 ⊗ₜ (1, 0, 0)}` in `ℂ ⊗[ℝ] (ℝ × ℝ × ℝ)`. -/
def realLineComplexSubmodule : Submodule ℂ (ℂ ⊗[ℝ] (ℝ × ℝ × ℝ)) :=
  Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] ((1, 0, 0) : ℝ × ℝ × ℝ)}

/-- Definitional formula for `CRManifold.realLineComplexSubmodule`. -/
theorem realLineComplexSubmodule_def :
    realLineComplexSubmodule =
      Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] ((1, 0, 0) : ℝ × ℝ × ℝ)} := (rfl)

/-- Negative witness: a complexified real line fails CR transversality `V ∩ V̄ = {0}`. -/
theorem not_disjoint_realLineComplexSubmodule :
    ¬ Disjoint realLineComplexSubmodule (conjSubmodule realLineComplexSubmodule) := fun hdisj ↦ by
  let v : ℂ ⊗[ℝ] (ℝ × ℝ × ℝ) := (1 : ℂ) ⊗ₜ[ℝ] ((1, 0, 0) : ℝ × ℝ × ℝ)
  have hv : v ∈ realLineComplexSubmodule := Submodule.mem_span_singleton_self v
  have hv0 : v = 0 := Submodule.disjoint_def.mp hdisj v hv (by simpa [v] using hv)
  have hre : realPart (ℝ × ℝ × ℝ) v = (1, 0, 0) := by simp [v]
  rw [hv0, map_zero] at hre; have h1 := congrArg Prod.fst hre; norm_num at h1

end LinearCRWitnesses

/-! ### 3. Canonical $(1, 0)$-cotangent fiber -/

section CanonicalCotangentFiber

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The complex covector subspace `B^{1,0} = {η ∈ (ℂ ⊗[ℝ] W)* | η|_{V̄} = 0}`. -/
def b10Submodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] W)) where
  carrier := {η | ∀ z ∈ conjSubmodule V, η z = 0}
  add_mem' {η₁ η₂} h₁ h₂ z hz := by simp [h₁ z hz, h₂ z hz]
  zero_mem' _ _ := rfl
  smul_mem' c η h z hz := by simp [h z hz]

/-- Carrier characterization of `CRManifold.b10Submodule`. -/
theorem b10Submodule_def (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    (b10Submodule V : Set (Module.Dual ℂ (ℂ ⊗[ℝ] W))) = {η | ∀ z ∈ conjSubmodule V, η z = 0} :=
  (rfl)

theorem mem_b10Submodule_iff {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {η : Module.Dual ℂ (ℂ ⊗[ℝ] W)} :
    η ∈ b10Submodule V ↔ ∀ z ∈ conjSubmodule V, η z = 0 := (Iff.rfl)

/-- The **contact annihilator subspace** `A = {η ∈ (ℂ ⊗[ℝ] W)* | η|_{V + V̄} = 0}`. -/
def contactAnnihilatorSubmodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    Submodule ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] W)) where
  carrier := {η | ∀ z ∈ V ⊔ conjSubmodule V, η z = 0}
  add_mem' {η₁ η₂} h₁ h₂ z hz := by simp [h₁ z hz, h₂ z hz]
  zero_mem' _ _ := rfl
  smul_mem' c η h z hz := by simp [h z hz]

/-- Carrier characterization of `CRManifold.contactAnnihilatorSubmodule`. -/
theorem contactAnnihilatorSubmodule_def (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    (contactAnnihilatorSubmodule V : Set (Module.Dual ℂ (ℂ ⊗[ℝ] W))) =
      {η | ∀ z ∈ V ⊔ conjSubmodule V, η z = 0} := (rfl)

theorem mem_contactAnnihilatorSubmodule_iff {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    {η : Module.Dual ℂ (ℂ ⊗[ℝ] W)} :
    η ∈ contactAnnihilatorSubmodule V ↔ ∀ z ∈ V ⊔ conjSubmodule V, η z = 0 := (Iff.rfl)

/-- Every covector annihilating `V ⊔ conjSubmodule V` annihilates `conjSubmodule V`. -/
theorem contactAnnihilatorSubmodule_le_b10Submodule (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    contactAnnihilatorSubmodule V ≤ b10Submodule V :=
  fun _ hη _ hz ↦ hη _ (Submodule.mem_sup_right hz)

/-- The **canonical `(1, 0)`-cotangent fiber** `Λ^{1,0} = B^{1,0} / A`. -/
abbrev lambda10Fiber (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Type _ :=
  b10Submodule V ⧸ (contactAnnihilatorSubmodule V).comap (b10Submodule V).subtype

private def b10RestrictToDual (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    b10Submodule V →ₗ[ℂ] Module.Dual ℂ V :=
  { toFun := fun η ↦ η.val ∘ₗ V.subtype, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem ker_b10RestrictToDual (V : Submodule ℂ (ℂ ⊗[ℝ] W)) :
    LinearMap.ker (b10RestrictToDual V) =
      (contactAnnihilatorSubmodule V).comap (b10Submodule V).subtype := by
  ext η
  simp only [LinearMap.mem_ker, b10RestrictToDual, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.ext_iff, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply,
    Submodule.mem_comap, mem_contactAnnihilatorSubmodule_iff]
  refine ⟨fun hV z hz ↦ ?_, fun hA v ↦ hA v.val (Submodule.mem_sup_left v.property)⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, hV ⟨v, hv⟩, η.property w hw, add_zero]

private theorem surjective_b10RestrictToDual {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) : Function.Surjective (b10RestrictToDual V) := fun ℓ ↦ by
  obtain ⟨C, hC⟩ := (V ⊔ conjSubmodule V).exists_isCompl
  let Q : Submodule ℂ (ℂ ⊗[ℝ] W) := conjSubmodule V ⊔ C
  have hVQ : IsCompl V Q := ⟨Submodule.disjoint_def.mpr fun v hv hvQ ↦ by
    obtain ⟨w, hw, c, hc, hvwc⟩ := Submodule.mem_sup.mp hvQ
    have hc_mem : c ∈ (V ⊔ conjSubmodule V) ⊓ C := ⟨by
      rw [eq_sub_of_add_eq' hvwc]
      exact (V ⊔ conjSubmodule V).sub_mem (Submodule.mem_sup_left hv)
        (Submodule.mem_sup_right hw), hc⟩
    have hc0 : c = 0 := by simpa [hC.inf_eq_bot] using hc_mem
    rw [hc0, add_zero] at hvwc; exact hdisj.le_bot ⟨hv, hvwc ▸ hw⟩,
    codisjoint_iff.mpr ((sup_assoc V (conjSubmodule V) C).symm.trans hC.sup_eq_top)⟩
  let η : Module.Dual ℂ (ℂ ⊗[ℝ] W) := LinearMap.ofIsCompl hVQ ℓ 0
  have hη : η ∈ b10Submodule V := fun w hw ↦
    LinearMap.ofIsCompl_apply_right hVQ ⟨w, Submodule.mem_sup_left hw⟩
  exact ⟨⟨η, hη⟩, LinearMap.ext fun v ↦ LinearMap.ofIsCompl_apply_left hVQ v⟩

/-- **Canonical `(1, 0)`-cotangent isomorphism**: when `V ∩ V̄ = {0}`, restriction to `V` induces
`lambda10Fiber V ≃ₗ[ℂ] Module.Dual ℂ V` without any finite-dimensionality assumption. -/
def lambda10FiberEquivDual {V : Submodule ℂ (ℂ ⊗[ℝ] W)} (hdisj : Disjoint V (conjSubmodule V)) :
    lambda10Fiber V ≃ₗ[ℂ] Module.Dual ℂ V :=
  (Submodule.quotEquivOfEq _ _ (ker_b10RestrictToDual V).symm).trans
    (LinearMap.quotKerEquivOfSurjective (b10RestrictToDual V) (surjective_b10RestrictToDual hdisj))

@[simp, grind =]
theorem lambda10FiberEquivDual_apply_mk {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) (η : b10Submodule V) :
    lambda10FiberEquivDual hdisj (Submodule.Quotient.mk η) = η.val ∘ₗ V.subtype := (rfl)

/-- Under CR transversality `V ∩ V̄ = {0}`, `dim_ℂ Λ^{1,0} = dim_ℂ V` when finite-dimensional
(and `0 = 0` otherwise). -/
theorem finrank_lambda10Fiber {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hdisj : Disjoint V (conjSubmodule V)) :
    Module.finrank ℂ (lambda10Fiber V) = Module.finrank ℂ V :=
  (lambda10FiberEquivDual hdisj).finrank_eq.trans Subspace.dual_finrank_eq

end CanonicalCotangentFiber

end CRManifold
