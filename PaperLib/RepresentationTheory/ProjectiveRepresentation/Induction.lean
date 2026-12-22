module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import Mathlib.Basic.Complex.Basic

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Conjugate, Induced, and Inflated Projective Representations

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.{Maschke,RegularElement,
Schur,Abelian}`, this module develops Clifford conjugation (`ProjectiveRep.conjProjectiveScalar`,
`ProjectiveRep.conjProjectiveRep`), projective induction and Frobenius reciprocity
(`ProjectiveRep.indProjectiveScalar`, `ProjectiveRep.indProjectiveRep`,
`ProjectiveRep.projectiveFrobeniusReciprocity`), normal restriction and Mackey's irreducibility
criterion (`ProjectiveRep.resIndProjectiveIntertwiningEquiv`,
`ProjectiveRep.isIrreducibleProjectiveRep_indProjectiveRep_iff`,
`ProjectiveRep.isIrreducibleProjectiveRep_indProjectiveRep_transversal_iff`), inflation
irreducibility and cohomological lifts (`ProjectiveRep.isIrreducibleProjectiveRep_comp_iff`,
`ProjectiveRep.exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap`), projective Burnside
density (`ProjectiveRep.toAlgHom_surjective`), and domain-authentic `[Nontrivial]` witnesses over
`ℂ` and `ℚ` for `KleinFour` (`ProjectiveRep.kleinFirstSubgroup`).

## Main declarations

* `ProjectiveRep.conjProjectiveScalar`, `ProjectiveRep.conjProjectiveScalar_eq_mul_inv`,
  `TauCeti.TwistedMonoidAlgebra.inv_ofUnit_mul_of_mul_ofUnit`,
  `ProjectiveRep.conjProjectiveRep`, `ProjectiveRep.isProjectiveRep_conjProjectiveRep`,
  `ProjectiveRep.conjProjectiveRep_one`, `ProjectiveRep.conjProjectiveRepLinearEquivOfMem`,
  `ProjectiveRep.isIrreducibleProjectiveRep_conjProjectiveRep_iff`.
* `ProjectiveRep.quotientSectionOne`, `ProjectiveRep.transversalSection`,
  `ProjectiveRep.indProjectiveScalar`, `TauCeti.TwistedMonoidAlgebra.of_mul_of_section`,
  `ProjectiveRep.indProjectiveRep`, `ProjectiveRep.isProjectiveRep_indProjectiveRep`,
  `ProjectiveRep.finrank_indProjectiveRep`, `ProjectiveRep.projectiveFrobeniusReciprocity`.
* `ProjectiveRep.indProjectiveRep_mem_normal_single`,
  `ProjectiveRep.resIndProjectiveIntertwiningEquiv`,
  `TauCeti.IsProjectiveRep.isIrreducibleProjectiveRep_of_finrank_endSubalgebra_eq_one`,
  `TauCeti.IsProjectiveRep.isIrreducibleProjectiveRep_iff_finrank_endSubalgebra_eq_one`,
  `ProjectiveRep.isIrreducibleProjectiveRep_indProjectiveRep_iff`,
  `ProjectiveRep.isIrreducibleProjectiveRep_indProjectiveRep_transversal_iff`.
* `ProjectiveRep.isIrreducibleProjectiveRep_comp_iff`,
  `ProjectiveRep.exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap`,
  `ProjectiveRep.toAlgHom_surjective`.
* `ProjectiveRep.kleinFirstSubgroup`, `ProjectiveRep.kleinTrivSubgroupRep`,
  `ProjectiveRep.exists_nontrivial_indProjectiveRep_kleinFour`,
  `ProjectiveRep.exists_nontrivial_conjProjectiveRep_sharpness`.

## References

* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProjectiveRep

open TauCeti

/-! ### 1. Conjugate Projective Representations -/

section ConjScalar

variable {k G : Type*} [CommSemiring k] [Group G]

/-- Scalar factor `(α (x * g) g⁻¹)⁻¹ * (α g (g⁻¹ * x * g))⁻¹ * α g g⁻¹` appearing when
conjugating an `α`-projective representation of a normal subgroup by `g : G`. -/
def conjProjectiveScalar (α : G → G → kˣ) (g x : G) : kˣ :=
  (α (x * g) g⁻¹)⁻¹ * (α g (g⁻¹ * x * g))⁻¹ * α g g⁻¹

/-- Definitional unfolding of `ProjectiveRep.conjProjectiveScalar`. -/
theorem conjProjectiveScalar_def (α : G → G → kˣ) (g x : G) :
    conjProjectiveScalar α g x = (α (x * g) g⁻¹)⁻¹ * (α g (g⁻¹ * x * g))⁻¹ * α g g⁻¹ := (rfl)

/-- For the trivial factor set `1`, `conjProjectiveScalar` is identically `1`. -/
@[simp, grind =]
theorem conjProjectiveScalar_trivial (g x : G) :
    conjProjectiveScalar (1 : G → G → kˣ) g x = 1 := by simp [conjProjectiveScalar_def]

section FactorSet

variable {α : G → G → kˣ} [IsFactorSet α]

/-- For a normalized factor set `α`, `conjProjectiveScalar α g x` simplifies to
`α x g * (α g (g⁻¹ * x * g))⁻¹` via the `2`-cocycle identity at `(x, g, g⁻¹)`. -/
theorem conjProjectiveScalar_eq_mul_inv (g x : G) :
    conjProjectiveScalar α g x = α x g * (α g (g⁻¹ * x * g))⁻¹ := by
  have hcoc := IsFactorSet.cocycle (α := α) x g g⁻¹
  rw [mul_inv_cancel, IsFactorSet.one_right (α := α), mul_one] at hcoc
  rw [conjProjectiveScalar_def, mul_right_comm, show (α (x * g) g⁻¹)⁻¹ * α g g⁻¹ = α x g by
    rw [← hcoc, inv_mul_cancel_left]]

/-- Conjugating by `1 : G` gives scalar `1`. -/
@[simp, grind =]
theorem conjProjectiveScalar_one_left (x : G) : conjProjectiveScalar α 1 x = 1 := by
  simp [conjProjectiveScalar_eq_mul_inv, IsFactorSet.one_left (α := α),
    IsFactorSet.one_right (α := α)]

/-- Conjugating the identity element `1 : G` gives scalar `1`. -/
@[simp, grind =]
theorem conjProjectiveScalar_one_right (g : G) : conjProjectiveScalar α g 1 = 1 := by
  simp [conjProjectiveScalar_eq_mul_inv, IsFactorSet.one_left (α := α),
    IsFactorSet.one_right (α := α)]

/-- `conjProjectiveScalar α g x` coincides with `twistedConjScalar α g⁻¹ x` in `k_α[G]`. -/
theorem conjProjectiveScalar_eq_twistedConjScalar_inv (g x : G) :
    conjProjectiveScalar α g x = twistedConjScalar α g⁻¹ x := by
  have hcoc := IsFactorSet.cocycle (α := α) g g⁻¹ x
  rw [mul_inv_cancel, IsFactorSet.one_left (α := α), one_mul] at hcoc
  have hcoc2 : α x g * α g (g⁻¹ * x) = α (g⁻¹ * x) g * α g (g⁻¹ * x * g) := by
    simpa [mul_assoc] using IsFactorSet.cocycle (α := α) g (g⁻¹ * x) g
  have h1 : α g (g⁻¹ * x) = α g g⁻¹ * (α g⁻¹ x)⁻¹ :=
    eq_mul_inv_of_mul_eq (by rw [mul_comm, ← hcoc])
  rw [h1] at hcoc2
  rw [conjProjectiveScalar_eq_mul_inv, twistedConjScalar_def, inv_inv,
    (IsFactorSet.apply_inv_eq_inv_apply α g).symm]
  apply Additive.ofMul.injective
  have hsub : Additive.ofMul (α x g * (α g g⁻¹ * (α g⁻¹ x)⁻¹)) -
      Additive.ofMul (α (g⁻¹ * x) g * α g (g⁻¹ * x * g)) = 0 :=
    sub_eq_zero.mpr (congrArg Additive.ofMul hcoc2)
  simp only [ofMul_mul, ofMul_inv] at hsub ⊢
  rw [← sub_eq_zero, ← hsub]; abel


end FactorSet
end ConjScalar
end ProjectiveRep

namespace TauCeti.TwistedMonoidAlgebra

open ProjectiveRep

section ConjTwisted
variable {k G : Type*} [CommSemiring k] [Group G] {α : G → G → kˣ} [IsFactorSet α]

/-- **Inverse basis conjugation formula in `k_α[G]`**: conjugating `of x` on the left by
`(ofUnit g)⁻¹` and on the right by `ofUnit g` scales `of (g⁻¹ * x * g)` by
`conjProjectiveScalar α g x`. -/
theorem inv_ofUnit_mul_of_mul_ofUnit (g x : G) :
    Units.val (ofUnit (k := k) (α := α) g)⁻¹ * of x *
        Units.val (ofUnit (k := k) (α := α) g) =
      (conjProjectiveScalar α g x : k) • of (g⁻¹ * x * g) := by
  have h1 : Units.val (ofUnit (k := k) (α := α) g)⁻¹ =
      (((α g g⁻¹)⁻¹ : kˣ) : k) • Units.val (ofUnit (k := k) (α := α) g⁻¹) := by
    rw [val_inv_ofUnit, val_ofUnit]
  have h2 : Units.val (ofUnit (k := k) (α := α) g) =
      (α g⁻¹ g : k) • Units.val (ofUnit (k := k) (α := α) g⁻¹)⁻¹ := by
    rw [val_ofUnit, val_inv_ofUnit, inv_inv, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
  rw [h1, h2, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    ← Units.val_mul, IsFactorSet.apply_inv_eq_inv_apply α g, inv_mul_cancel, Units.val_one,
    one_smul, ofUnit_conj_of, ← conjProjectiveScalar_eq_twistedConjScalar_inv]
  simp [mul_assoc]

end ConjTwisted
end TauCeti.TwistedMonoidAlgebra

namespace ProjectiveRep
open TauCeti
section ConjScalar
variable {k G : Type*} [CommSemiring k] [Group G]
section FactorSet
variable {α : G → G → kˣ} [IsFactorSet α]

/-- Multiplicative law for `conjProjectiveScalar` on a group `G`, deduced from conjugation in
`twistedMonoidAlgebra k G α`. -/
theorem conjProjectiveScalar_mul (g x y : G) :
    conjProjectiveScalar α g x * conjProjectiveScalar α g y *
        α (g⁻¹ * x * g) (g⁻¹ * y * g) =
      α x y * conjProjectiveScalar α g (x * y) := by
  let A := twistedMonoidAlgebra k G α; let ug : Aˣ := TwistedMonoidAlgebra.ofUnit g
  have hprod : ((ug⁻¹).val * TwistedMonoidAlgebra.of x * ug.val) *
      ((ug⁻¹).val * TwistedMonoidAlgebra.of y * ug.val) =
      (ug⁻¹).val * (TwistedMonoidAlgebra.of x * TwistedMonoidAlgebra.of y) * ug.val := by
    calc ((ug⁻¹).val * TwistedMonoidAlgebra.of x * ug.val) *
          ((ug⁻¹).val * TwistedMonoidAlgebra.of y * ug.val)
        = (ug⁻¹).val * TwistedMonoidAlgebra.of x *
            (ug.val * (ug⁻¹).val * TwistedMonoidAlgebra.of y * ug.val) := by simp only [mul_assoc]
      _ = (ug⁻¹).val * (TwistedMonoidAlgebra.of x * TwistedMonoidAlgebra.of y) * ug.val := by
          rw [ug.mul_inv, one_mul]; simp only [mul_assoc]
  rw [TwistedMonoidAlgebra.inv_ofUnit_mul_of_mul_ofUnit,
    TwistedMonoidAlgebra.inv_ofUnit_mul_of_mul_ofUnit, TwistedMonoidAlgebra.of_mul_of,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    TwistedMonoidAlgebra.inv_ofUnit_mul_of_mul_ofUnit, TwistedMonoidAlgebra.of_mul_of,
    smul_smul, smul_smul, smul_smul] at hprod
  rw [show g⁻¹ * x * g * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g by group] at hprod
  have heq := TwistedMonoidAlgebra.eq_of_smul_of_eq hprod
  rw [mul_comm (conjProjectiveScalar α g y : k)] at heq
  exact Units.ext (by simpa only [Units.val_mul] using heq)

end FactorSet

end ConjScalar

section ConjRep

variable {k G V : Type*} [CommSemiring k] [Group G] {H : Subgroup G} [H.Normal]
  [AddCommMonoid V] [Module k V]

/-- **Conjugate projective lift** of `ρ : H → V ≃ₗ[k] V` by `g : G` for a normal subgroup
`H ≤ G`, sending `x : H` to `conjProjectiveScalar α g x • ρ ⟨g⁻¹ * x * g, _⟩`. -/
def conjProjectiveRep (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) (x : H) : V ≃ₗ[k] V :=
  (ρ ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩).trans
    (LinearEquiv.smulOfUnit (conjProjectiveScalar α g x))

/-- Definitional unfolding of `ProjectiveRep.conjProjectiveRep`. -/
theorem conjProjectiveRep_def (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) (x : H) :
    conjProjectiveRep α ρ g x =
      (ρ ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩).trans
        (LinearEquiv.smulOfUnit (conjProjectiveScalar α g x)) := (rfl)

/-- Pointwise evaluation of `conjProjectiveRep α ρ g x` on `v : V`. -/
@[simp, grind =]
theorem conjProjectiveRep_apply (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) (x : H) (v : V) :
    conjProjectiveRep α ρ g x v =
      (conjProjectiveScalar α g x : k) •
        ρ ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩ v := (rfl)

/-- Conjugating `ρ` by `1 : G` returns `ρ` when `α` is a normalized factor set. -/
@[simp]
theorem conjProjectiveRep_one {α : G → G → kˣ} [IsFactorSet α] (ρ : H → V ≃ₗ[k] V) :
    conjProjectiveRep α ρ 1 = ρ := by
  funext x; ext v
  have hx : (⟨1⁻¹ * (x : G) * 1, Subgroup.Normal.conj_mem' inferInstance x.val x.property 1⟩ : H)
      = x :=
    Subtype.ext (by simp)
  rw [conjProjectiveRep_apply, conjProjectiveScalar_one_left, hx, Units.val_one, one_smul]

/-- **Conjugate projective representation theorem** (without faithfulness): if `ρ` is a projective
representation of a normal subgroup `H` with restricted factor set `α|_{H × H}` and
`[IsFactorSet α]`, then `conjProjectiveRep α ρ g` is again a projective representation of `H`
with the same factor set `α|_{H × H}`. -/
theorem isProjectiveRep_conjProjectiveRep {α : G → G → kˣ} [IsFactorSet α]
    {ρ : H → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) (g : G) :
    IsProjectiveRep (conjProjectiveRep α ρ g) (fun x y : H ↦ α x y) where
  isFactorSet := hρ.isFactorSet
  map_one := LinearEquiv.ext fun v ↦ by
    have h1 : (⟨g⁻¹ * ((1 : H) : G) * g,
        Subgroup.Normal.conj_mem' inferInstance (1 : H).val (1 : H).property g⟩ : H) = 1 :=
      Subtype.ext (by simp)
    have h1s : conjProjectiveScalar α g ((1 : H) : G) = 1 := conjProjectiveScalar_one_right g
    rw [conjProjectiveRep_apply, h1s, Units.val_one, one_smul,
      congrArg (fun z : H ↦ ρ z v) h1, hρ.map_one]
  mul_apply x y v := by
    let x' : H := ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩
    let y' : H := ⟨g⁻¹ * (y : G) * g, Subgroup.Normal.conj_mem' inferInstance y.val y.property g⟩
    let xy' : H :=
      ⟨g⁻¹ * ((x * y : H) : G) * g, Subgroup.Normal.conj_mem' inferInstance _ (x * y).property g⟩
    have hxy : x' * y' = xy' := Subtype.ext (by simp [x', y', xy']; group)
    change (conjProjectiveScalar α g x : k) • ρ x' ((conjProjectiveScalar α g y : k) • ρ y' v) =
      (α x y : k) • ((conjProjectiveScalar α g (x * y) : k) • ρ xy' v)
    rw [map_smul, hρ.mul_apply x' y' v, hxy, smul_smul, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    exact congrArg (fun u : kˣ ↦ (u : k) • ρ xy' v) (by
      simpa only [x', y', mul_assoc] using conjProjectiveScalar_mul (α := α) g x y)

/-- When `g ∈ H`, `ρ ⟨g, hg⟩` yields an explicit `ProjectiveLinearEquiv` between
`conjProjectiveRep α ρ g` and `ρ`. -/
def conjProjectiveRepLinearEquivOfMem {α : G → G → kˣ} {ρ : H → V ≃ₗ[k] V}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) {g : G} (hg : g ∈ H) :
    ProjectiveLinearEquiv (conjProjectiveRep α ρ g) ρ where
  toLinearEquiv := ρ ⟨g, hg⟩
  map_apply' x v := by
    let g₀ : H := ⟨g, hg⟩
    let x' : H := ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩
    have hx' : g₀ * x' = x * g₀ := Subtype.ext (by simp [g₀, x']; group)
    have hcoc := hρ.isFactorSet.cocycle x g₀ g₀⁻¹
    rw [mul_inv_cancel g₀, hρ.isFactorSet.one_right x, mul_one] at hcoc
    have hscal : conjProjectiveScalar α g x * α g₀ x' = α x g₀ := by
      rw [conjProjectiveScalar_def]
      change (α ((x * g₀ : H) : G) ((g₀⁻¹ : H) : G))⁻¹ * (α (g₀ : G) (x' : G))⁻¹ *
          α (g₀ : G) ((g₀⁻¹ : H) : G) * α (g₀ : G) (x' : G) = α (x : G) (g₀ : G)
      calc (α ((x * g₀ : H) : G) ((g₀⁻¹ : H) : G))⁻¹ * (α (g₀ : G) (x' : G))⁻¹ *
            α (g₀ : G) ((g₀⁻¹ : H) : G) * α (g₀ : G) (x' : G)
          = (α ((x * g₀ : H) : G) ((g₀⁻¹ : H) : G))⁻¹ * α (g₀ : G) ((g₀⁻¹ : H) : G) *
              ((α (g₀ : G) (x' : G))⁻¹ * α (g₀ : G) (x' : G)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = α (x : G) (g₀ : G) := by rw [inv_mul_cancel, mul_one, ← hcoc, inv_mul_cancel_left]
    change ρ g₀ ((conjProjectiveScalar α g x : k) • ρ x' v) = ρ x (ρ g₀ v)
    rw [map_smul, hρ.mul_apply g₀ x' v, hρ.mul_apply x g₀ v, hx', smul_smul, ← Units.val_mul, hscal]

/-- Evaluation of `conjProjectiveRepLinearEquivOfMem`. -/
@[simp, grind =]
theorem conjProjectiveRepLinearEquivOfMem_apply {α : G → G → kˣ} {ρ : H → V ≃ₗ[k] V}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) {g : G} (hg : g ∈ H) (v : V) :
    conjProjectiveRepLinearEquivOfMem hρ hg v = ρ ⟨g, hg⟩ v := (rfl)

/-- For `g ∈ H`, `conjProjectiveRep α ρ g` is linearly projectively equivalent to `ρ`. -/
theorem isLinearlyProjectiveEquiv_conjProjectiveRep_of_mem {α : G → G → kˣ}
    {ρ : H → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) {g : G} (hg : g ∈ H) :
    IsLinearlyProjectiveEquiv (conjProjectiveRep α ρ g) ρ :=
  isLinearlyProjectiveEquiv_iff.mpr ⟨conjProjectiveRepLinearEquivOfMem hρ hg⟩

/-- A `k`-submodule `W ≤ V` is invariant under `conjProjectiveRep α ρ g` iff it is invariant under
`ρ` (without assuming `IsFactorSet α` or `IsProjectiveRep`). -/
@[simp]
theorem isProjectiveSubmodule_conjProjectiveRep_iff (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V)
    (g : G) (W : Submodule k V) :
    IsProjectiveSubmodule (conjProjectiveRep α ρ g) W ↔ IsProjectiveSubmodule ρ W := by
  simp only [isProjectiveSubmodule_iff, conjProjectiveRep_apply]
  refine ⟨fun h y w hw ↦ ?_, fun h x w hw ↦ W.smul_mem _ (h _ w hw)⟩
  let x : H := ⟨g * (y : G) * g⁻¹, ‹H.Normal›.conj_mem y.val y.property g⟩
  have hx : (⟨g⁻¹ * (x : G) * g, ‹H.Normal›.conj_mem' x.val x.property g⟩ : H) = y :=
    Subtype.ext (by simp [x]; group)
  have hmem := h x w hw; rw [hx] at hmem
  simpa [smul_smul, ← Units.val_mul] using
    W.smul_mem (((conjProjectiveScalar α g x)⁻¹ : kˣ) : k) hmem

/-- Conjugation by `g : G` preserves irreducibility of a projective lift of `H`. -/
@[simp]
theorem isIrreducibleProjectiveRep_conjProjectiveRep_iff (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V)
    (g : G) :
    IsIrreducibleProjectiveRep (conjProjectiveRep α ρ g) ↔ IsIrreducibleProjectiveRep ρ := by
  simp only [isIrreducibleProjectiveRep_iff, isProjectiveSubmodule_conjProjectiveRep_iff]

end ConjRep

/-! ### 2. Induced Projective Representations and Projective Frobenius Reciprocity -/

section QuotientSections

variable {G : Type*} [Group G]

/-- Normalized left-coset section `G ⧸ H → G` sending `QuotientGroup.mk 1` to `1`. -/
noncomputable def quotientSectionOne (H : Subgroup G) (q : G ⧸ H) : G := by
  classical exact if q = QuotientGroup.mk (1 : G) then 1 else Quotient.out q

/-- `quotientSectionOne H` sends `QuotientGroup.mk 1` to `1 : G`. -/
@[simp]
theorem quotientSectionOne_mk_one (H : Subgroup G) :
    quotientSectionOne H (QuotientGroup.mk (1 : G)) = 1 := by classical simp [quotientSectionOne]

/-- When `H` is normal, `quotientSectionOne H 1 = 1`. -/
@[simp]
theorem quotientSectionOne_one (H : Subgroup G) [H.Normal] : quotientSectionOne H 1 = 1 := by
  rw [← QuotientGroup.mk_one]; exact quotientSectionOne_mk_one H

/-- `quotientSectionOne H` is a right inverse to `QuotientGroup.mk`. -/
@[simp]
theorem quotientGroup_mk_quotientSectionOne (H : Subgroup G) (q : G ⧸ H) :
    QuotientGroup.mk (quotientSectionOne H q) = q := by
  classical dsimp only [quotientSectionOne]
  split_ifs with hq
  · exact hq.symm
  · exact QuotientGroup.out_eq' q

/-- Left-coset section `G ⧸ H → G` extracted from a bijection `T ≃ G ⧸ H` on `T : Set G`. -/
noncomputable def transversalSection {H : Subgroup G} (T : Set G)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val)) (q : G ⧸ H) : G :=
  ((Equiv.ofBijective _ hbij).symm q).val

/-- `transversalSection T hbij` is a right inverse to `QuotientGroup.mk`. -/
@[simp]
theorem quotientGroup_mk_transversalSection {H : Subgroup G} (T : Set G)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val)) (q : G ⧸ H) :
    QuotientGroup.mk (s := H) (transversalSection T hbij q) = q :=
  (Equiv.ofBijective _ hbij).apply_symm_apply q

/-- Every value of `transversalSection T hbij` lies in `T`. -/
theorem mem_transversalSection {H : Subgroup G} (T : Set G)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val)) (q : G ⧸ H) :
    transversalSection T hbij q ∈ T := ((Equiv.ofBijective _ hbij).symm q).property

/-- When `(1 : G) ∈ T`, `transversalSection T hbij (QuotientGroup.mk 1) = 1`. -/
@[simp]
theorem transversalSection_mk_one {H : Subgroup G} (T : Set G) (h1 : (1 : G) ∈ T)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val)) :
    transversalSection T hbij (QuotientGroup.mk (1 : G)) = 1 :=
  congrArg Subtype.val ((Equiv.ofBijective _ hbij).symm_apply_eq.mpr
    (rfl : QuotientGroup.mk (s := H) (⟨1, h1⟩ : T).val = QuotientGroup.mk 1))

/-- When `H` is normal and `(1 : G) ∈ T`, `transversalSection T hbij 1 = 1`. -/
@[simp]
theorem transversalSection_one {H : Subgroup G} [H.Normal] (T : Set G) (h1 : (1 : G) ∈ T)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val)) :
    transversalSection T hbij 1 = 1 := by
  rw [← QuotientGroup.mk_one]; exact transversalSection_mk_one T h1 hbij

/-- When `(1 : G) ∈ T`, `transversalSection T hbij q = 1 ↔ q = QuotientGroup.mk 1`. -/
theorem transversalSection_eq_one_iff {H : Subgroup G} {T : Set G} (h1 : (1 : G) ∈ T)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val)) (q : G ⧸ H) :
    transversalSection T hbij q = 1 ↔ q = QuotientGroup.mk (1 : G) :=
  ⟨fun hq ↦ by rw [← quotientGroup_mk_transversalSection T hbij q, hq],
   fun hq ↦ hq ▸ transversalSection_mk_one T h1 hbij⟩

/-- For any left-coset section `s : G ⧸ H → G`, `(s (g • j))⁻¹ * g * s j` belongs to `H`. -/
theorem quotientSection_inv_mul_mem {H : Subgroup G} (s : G ⧸ H → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (g : G) (j : G ⧸ H) :
    (s (g • j))⁻¹ * g * s j ∈ H := by
  rw [mul_assoc, ← QuotientGroup.eq, hs (g • j)]
  conv_lhs => rw [← hs j, MulAction.Quotient.smul_mk]
  rfl

end QuotientSections

section IndDefs

variable {k G V : Type*} [CommSemiring k] [Group G] {H : Subgroup G}
  [AddCommMonoid V] [Module k V]

/-- Scalar multiplier `α g (s j) * (α (s (g • j)) ((s (g • j))⁻¹ * g * s j))⁻¹` in the induced
projective representation attached to a left-coset section `s : G ⧸ H → G`. -/
def indProjectiveScalar (s : G ⧸ H → G) (α : G → G → kˣ) (g : G) (j : G ⧸ H) : kˣ :=
  α g (s j) * (α (s (g • j)) ((s (g • j))⁻¹ * g * s j))⁻¹

/-- Definitional unfolding of `ProjectiveRep.indProjectiveScalar`. -/
theorem indProjectiveScalar_def (s : G ⧸ H → G) (α : G → G → kˣ) (g : G) (j : G ⧸ H) :
    indProjectiveScalar s α g j =
      α g (s j) * (α (s (g • j)) ((s (g • j))⁻¹ * g * s j))⁻¹ := (rfl)

/-- For the trivial factor set `1`, `indProjectiveScalar` is identically `1`. -/
@[simp, grind =]
theorem indProjectiveScalar_trivial (s : G ⧸ H → G) (g : G) (j : G ⧸ H) :
    indProjectiveScalar s (1 : G → G → kˣ) g j = 1 := by simp [indProjectiveScalar_def]

/-- For a normalized factor set `α` and section `s`, `indProjectiveScalar s α 1 j = 1`. -/
@[simp, grind =]
theorem indProjectiveScalar_one_left (s : G ⧸ H → G) {α : G → G → kˣ} [IsFactorSet α]
    (j : G ⧸ H) : indProjectiveScalar s α 1 j = 1 := by
  simp [indProjectiveScalar_def, IsFactorSet.one_left (α := α), IsFactorSet.one_right (α := α)]

private def indFiberEquiv (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) (j : G ⧸ H) : V ≃ₗ[k] V :=
  (ρ ⟨(s (g • j))⁻¹ * g * s j, quotientSection_inv_mul_mem s hs g j⟩).trans
    (LinearEquiv.smulOfUnit (indProjectiveScalar s α g j))

/-- **Induced projective representation** `Ind_H^G(ρ)` on `(G ⧸ H) →₀ V` attached to a left-coset
section `s : G ⧸ H → G` (`hs : ∀ q, QuotientGroup.mk (s q) = q`), sending
`Finsupp.single j v ↦ Finsupp.single (g • j) (indProjectiveScalar s α g j • ρ h_{g,j} v)`. -/
noncomputable def indProjectiveRep (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) :
    ((G ⧸ H) →₀ V) ≃ₗ[k] ((G ⧸ H) →₀ V) :=
  LinearEquiv.ofLinearMap
    (Finsupp.lsum k fun j ↦
      (Finsupp.lsingle (g • j)).comp (indFiberEquiv s hs α ρ g j : V →ₗ[k] V))
    (Finsupp.lsum k fun q ↦
      (Finsupp.lsingle (g⁻¹ • q)).comp ((indFiberEquiv s hs α ρ g (g⁻¹ • q)).symm : V →ₗ[k] V))
    (Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun v ↦ by simp [smul_inv_smul])
    (Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, Finsupp.lsum_single, Finsupp.lsingle_apply,
        LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      change Finsupp.single (g⁻¹ • (g • j))
          ((indFiberEquiv s hs α ρ g (g⁻¹ • (g • j))).symm (indFiberEquiv s hs α ρ g j v)) =
        Finsupp.single j v
      rw [inv_smul_smul, LinearEquiv.symm_apply_apply])

/-- Action of `indProjectiveRep s hs α ρ g` on `Finsupp.single j v`. -/
@[simp, grind =]
theorem indProjectiveRep_apply_single (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) (j : G ⧸ H) (v : V) :
    indProjectiveRep s hs α ρ g (Finsupp.single j v) =
      Finsupp.single (g • j)
        ((indProjectiveScalar s α g j : k) •
          ρ ⟨(s (g • j))⁻¹ * g * s j, quotientSection_inv_mul_mem s hs g j⟩ v) := by
  simp [indProjectiveRep, Finsupp.lsum_single, indFiberEquiv]

/-- Coordinatewise evaluation of `indProjectiveRep s hs α ρ g x` at coset `q : G ⧸ H`. -/
@[simp, grind =]
theorem indProjectiveRep_apply_eval (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (α : G → G → kˣ) (ρ : H → V ≃ₗ[k] V) (g : G) (x : (G ⧸ H) →₀ V) (q : G ⧸ H) :
    indProjectiveRep s hs α ρ g x q =
      (indProjectiveScalar s α g (g⁻¹ • q) : k) •
        ρ ⟨(s q)⁻¹ * g * s (g⁻¹ • q),
            by simpa only [smul_inv_smul] using quotientSection_inv_mul_mem s hs g (g⁻¹ • q)⟩
          (x (g⁻¹ • q)) := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j v x _ _ ih =>
    rw [map_add, FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply, map_add,
      smul_add, ih, indProjectiveRep_apply_single]
    congr 1
    by_cases hj : g • j = q
    · have hj' : j = g⁻¹ • q := eq_inv_smul_iff.mpr hj
      subst hj'; simp [Finsupp.single_eq_same, smul_inv_smul]
    · have hj' : j ≠ g⁻¹ • q := fun heq ↦ hj (by rw [heq, smul_inv_smul])
      simp [Finsupp.single_eq_of_ne (Ne.symm hj), Finsupp.single_eq_of_ne (Ne.symm hj')]


end IndDefs
end ProjectiveRep

namespace TauCeti.TwistedMonoidAlgebra

open ProjectiveRep

section IndTwisted
variable {k G : Type*} [CommSemiring k] [Group G] {H : Subgroup G}

/-- In `k_α[G]`, `of g * of (s j)` equals `indProjectiveScalar s α g j • (of (s (g • j)) * of h)`
where `h = (s (g • j))⁻¹ * g * s j`. -/
theorem of_mul_of_section {α : G → G → kˣ} [IsFactorSet α]
    (s : G ⧸ H → G) (g : G) (j : G ⧸ H) :
    (of g : twistedMonoidAlgebra k G α) * of (s j) =
      (indProjectiveScalar s α g j : k) •
        (of (s (g • j)) * of ((s (g • j))⁻¹ * g * s j)) := by
  have hgrp : s (g • j) * ((s (g • j))⁻¹ * g * s j) = g * s j := by group
  rw [of_mul_of, of_mul_of, hgrp, smul_smul, ← Units.val_mul, indProjectiveScalar_def,
    inv_mul_cancel_right]

end IndTwisted
end TauCeti.TwistedMonoidAlgebra

namespace ProjectiveRep
open TauCeti
section IndDefs
variable {k G V : Type*} [CommSemiring k] [Group G] {H : Subgroup G}
  [AddCommMonoid V] [Module k V]

/-- Multiplicative identity for `indProjectiveScalar` on a group `G`, deduced from associativity
in `twistedMonoidAlgebra k G α`. -/
theorem indProjectiveScalar_mul {α : G → G → kˣ} [IsFactorSet α] (s : G ⧸ H → G)
    (g₁ g₂ : G) (j : G ⧸ H) :
    indProjectiveScalar s α g₁ (g₂ • j) * indProjectiveScalar s α g₂ j *
        α ((s ((g₁ * g₂) • j))⁻¹ * g₁ * s (g₂ • j)) ((s (g₂ • j))⁻¹ * g₂ * s j) =
      α g₁ g₂ * indProjectiveScalar s α (g₁ * g₂) j := by
  let A := twistedMonoidAlgebra k G α
  let h₁ : G := (s ((g₁ * g₂) • j))⁻¹ * g₁ * s (g₂ • j)
  let h₂ : G := (s (g₂ • j))⁻¹ * g₂ * s j
  let h₁₂ : G := (s ((g₁ * g₂) • j))⁻¹ * (g₁ * g₂) * s j
  have hh : h₁ * h₂ = h₁₂ := by simp [h₁, h₂, h₁₂]; group
  have hs_smul : g₁ • (g₂ • j) = (g₁ * g₂) • j := (mul_smul g₁ g₂ j).symm
  have hL : ((TwistedMonoidAlgebra.of g₁ : A) * TwistedMonoidAlgebra.of g₂) *
      TwistedMonoidAlgebra.of (s j) =
      ((α g₁ g₂ * indProjectiveScalar s α (g₁ * g₂) j *
          α (s ((g₁ * g₂) • j)) h₁₂ : kˣ) : k) •
        TwistedMonoidAlgebra.of (s ((g₁ * g₂) • j) * h₁₂) := by
    rw [TwistedMonoidAlgebra.of_mul_of, Algebra.smul_mul_assoc,
      TwistedMonoidAlgebra.of_mul_of_section, TwistedMonoidAlgebra.of_mul_of, smul_smul, smul_smul,
      Units.val_mul, Units.val_mul, mul_assoc]
  have hR : (TwistedMonoidAlgebra.of g₁ : A) *
      (TwistedMonoidAlgebra.of g₂ * TwistedMonoidAlgebra.of (s j)) =
      ((indProjectiveScalar s α g₂ j * indProjectiveScalar s α g₁ (g₂ • j) *
          α h₁ h₂ * α (s ((g₁ * g₂) • j)) h₁₂ : kˣ) : k) •
        TwistedMonoidAlgebra.of (s ((g₁ * g₂) • j) * h₁₂) := by
    rw [TwistedMonoidAlgebra.of_mul_of_section s g₂ j, Algebra.mul_smul_comm, ← mul_assoc,
      TwistedMonoidAlgebra.of_mul_of_section s g₁ (g₂ • j), Algebra.smul_mul_assoc,
      mul_assoc (TwistedMonoidAlgebra.of (s (g₁ • (g₂ • j)))), hs_smul]
    change (indProjectiveScalar s α g₂ j : k) • ((indProjectiveScalar s α g₁ (g₂ • j) : k) •
        (TwistedMonoidAlgebra.of (s ((g₁ * g₂) • j)) *
          (TwistedMonoidAlgebra.of h₁ * TwistedMonoidAlgebra.of h₂))) = _
    rw [TwistedMonoidAlgebra.of_mul_of h₁ h₂, Algebra.mul_smul_comm,
      TwistedMonoidAlgebra.of_mul_of, hh, smul_smul, smul_smul, smul_smul]
    simp only [Units.val_mul, mul_assoc]
  have heq := hR.symm.trans ((mul_assoc (TwistedMonoidAlgebra.of g₁ : A) _ _).symm.trans hL)
  have hscal := mul_right_cancel (b := α (s ((g₁ * g₂) • j)) h₁₂)
    (Units.ext (TwistedMonoidAlgebra.eq_of_smul_of_eq heq))
  simpa [h₁, h₂, mul_assoc, mul_comm, mul_left_comm] using hscal

/-- **Induced projective representation theorem** (without normality of `H` or faithfulness):
if `ρ` is a projective representation of `H` with factor set `α|_{H × H}` and `[IsFactorSet α]`,
then `indProjectiveRep s hs α ρ` is a projective representation of `G` with factor set `α`. -/
theorem isProjectiveRep_indProjectiveRep {s : G ⧸ H → G} (hs : ∀ q, QuotientGroup.mk (s q) = q)
    {α : G → G → kˣ} [IsFactorSet α] {ρ : H → V ≃ₗ[k] V}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) :
    IsProjectiveRep (indProjectiveRep s hs α ρ) α where
  isFactorSet := inferInstance
  map_one := LinearEquiv.ext fun x ↦ by
    classical
    induction x using Finsupp.induction with
    | zero => simp
    | single_add j v x _ _ ih =>
      change indProjectiveRep s hs α ρ 1 (Finsupp.single j v + x) = Finsupp.single j v + x
      rw [map_add, ih]; congr 1
      have h1 : (⟨(s ((1 : G) • j))⁻¹ * 1 * s j,
          quotientSection_inv_mul_mem s hs 1 j⟩ : H) = 1 := Subtype.ext (by simp)
      have hrho : ρ ⟨(s ((1 : G) • j))⁻¹ * 1 * s j,
          quotientSection_inv_mul_mem s hs 1 j⟩ v = v :=
        (congrArg (fun z : H ↦ ρ z v) h1).trans (by rw [hρ.map_one]; rfl)
      rw [indProjectiveRep_apply_single, indProjectiveScalar_one_left, Units.val_one, hrho,
        one_smul, one_smul]
  mul_apply g₁ g₂ x := by
    classical
    induction x using Finsupp.induction with
    | zero => simp
    | single_add j v x _ _ ih =>
      simp only [map_add, smul_add, ih]; congr 1
      let h₁ : H := ⟨(s ((g₁ * g₂) • j))⁻¹ * g₁ * s (g₂ • j), by
        simpa [mul_smul] using quotientSection_inv_mul_mem s hs g₁ (g₂ • j)⟩
      let h₂ : H := ⟨(s (g₂ • j))⁻¹ * g₂ * s j, quotientSection_inv_mul_mem s hs g₂ j⟩
      let h₁₂ : H := ⟨(s ((g₁ * g₂) • j))⁻¹ * (g₁ * g₂) * s j,
        quotientSection_inv_mul_mem s hs (g₁ * g₂) j⟩
      have hmul : h₁ * h₂ = h₁₂ := Subtype.ext (by simp [h₁, h₂, h₁₂]; group)
      have h1j : (⟨(s (g₁ • (g₂ • j)))⁻¹ * g₁ * s (g₂ • j),
          quotientSection_inv_mul_mem s hs g₁ (g₂ • j)⟩ : H) = h₁ := by
        ext; simp [h₁, mul_smul]
      rw [indProjectiveRep_apply_single, ← Finsupp.smul_single, map_smul,
        indProjectiveRep_apply_single, indProjectiveRep_apply_single,
        congrArg (fun z : H ↦ ρ z (ρ h₂ v)) h1j, hρ.mul_apply h₁ h₂ v,
        congrArg (fun z : H ↦ ρ z v) hmul, Finsupp.smul_single, Finsupp.smul_single]
      refine congrArg₂ Finsupp.single (mul_smul g₁ g₂ j).symm ?_
      rw [smul_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        mul_comm (indProjectiveScalar s α g₂ j) (indProjectiveScalar s α g₁ (g₂ • j)),
        indProjectiveScalar_mul s g₁ g₂ j]

end IndDefs

/-- Rank formula for the carrier `(G ⧸ H) →₀ V` of `indProjectiveRep`. -/
theorem finrank_indProjectiveRep (k G : Type*) [Semiring k] [StrongRankCondition k] [Group G]
    (H : Subgroup G) (V : Type*) [AddCommMonoid V] [Module k V] [Module.Free k V] :
    Module.finrank k ((G ⧸ H) →₀ V) = Nat.card (G ⧸ H) * Module.finrank k V := by
  rw [Module.finrank, Module.finrank, rank_finsupp, Cardinal.toNat_mul, Cardinal.toNat_lift,
    Cardinal.toNat_lift, Nat.card]

section FrobeniusReciprocity

variable {k G V W : Type*} [CommSemiring k] [Group G] {H : Subgroup G}
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

private theorem indProjectiveRep_mem_single_mk_one {s : G ⧸ H → G}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (hs1 : s (QuotientGroup.mk (1 : G)) = 1)
    {α : G → G → kˣ} [IsFactorSet α] (ρ : H → V ≃ₗ[k] V) (h : H) (v : V) :
    indProjectiveRep s hs α ρ (h : G) (Finsupp.single (QuotientGroup.mk (1 : G)) v) =
      Finsupp.single (QuotientGroup.mk (1 : G)) (ρ h v) := by
  have hsmul : (h : G) • QuotientGroup.mk (s := H) (1 : G) = QuotientGroup.mk (1 : G) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]; simp
  have hscal : indProjectiveScalar s α (h : G) (QuotientGroup.mk (1 : G)) = 1 := by
    simp [indProjectiveScalar_def, hs1, hsmul, IsFactorSet.one_left (α := α),
      IsFactorSet.one_right (α := α)]
  have helem : (⟨(s ((h : G) • QuotientGroup.mk (1 : G)))⁻¹ * (h : G) *
      s (QuotientGroup.mk (1 : G)),
      quotientSection_inv_mul_mem s hs (h : G) (QuotientGroup.mk (1 : G))⟩ : H) = h := by
    ext; simp [hs1, hsmul]
  rw [indProjectiveRep_apply_single, hscal, congrArg (fun z : H ↦ ρ z v) helem, hsmul,
    Units.val_one, one_smul]

private theorem indProjectiveRep_section_single_mk_one {s : G ⧸ H → G}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (hs1 : s (QuotientGroup.mk (1 : G)) = 1)
    {α : G → G → kˣ} [IsFactorSet α] {ρ : H → V ≃ₗ[k] V}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) (q : G ⧸ H) (v : V) :
    indProjectiveRep s hs α ρ (s q) (Finsupp.single (QuotientGroup.mk (1 : G)) v) =
      Finsupp.single q v := by
  have hsmul : (s q) • QuotientGroup.mk (s := H) (1 : G) = q := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hs q]
  have helem : (⟨(s (s q • QuotientGroup.mk (1 : G)))⁻¹ * s q * s (QuotientGroup.mk (1 : G)),
      quotientSection_inv_mul_mem s hs (s q) (QuotientGroup.mk (1 : G))⟩ : H) = 1 := by
    ext; simp [hsmul, hs1]
  have hscal : indProjectiveScalar s α (s q) (QuotientGroup.mk (1 : G)) = 1 := by
    simp [indProjectiveScalar_def, hs1, hsmul, IsFactorSet.one_right (α := α)]
  rw [indProjectiveRep_apply_single, hscal]
  have hrho : ρ ⟨(s (s q • QuotientGroup.mk (1 : G)))⁻¹ * s q * s (QuotientGroup.mk (1 : G)),
      quotientSection_inv_mul_mem s hs (s q) (QuotientGroup.mk (1 : G))⟩ v = v :=
    (congrArg (fun z : H ↦ ρ z v) helem).trans (by rw [hρ.map_one]; rfl)
  rw [hrho, hsmul, Units.val_one, one_smul]

/-- **Projective Frobenius Reciprocity**: for any left-coset section `s : G ⧸ H → G` with
`s (QuotientGroup.mk 1) = 1`, `α|_{H × H}`-projective lift `ρ`, and `α`-projective lift `σ`,
restriction to `Finsupp.lsingle (QuotientGroup.mk 1)` yields a `k`-linear isomorphism between
`G`-intertwiners `Ind_H^G(ρ) → σ` and `H`-intertwiners `ρ → σ|_H`. -/
noncomputable def projectiveFrobeniusReciprocity {s : G ⧸ H → G}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (hs1 : s (QuotientGroup.mk (1 : G)) = 1)
    {α : G → G → kˣ} {ρ : H → V ≃ₗ[k] V} {σ : G → W ≃ₗ[k] W}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) (hσ : IsProjectiveRep σ α) :
    projectiveIntertwiningSubmodule (indProjectiveRep s hs α ρ) σ ≃ₗ[k]
      projectiveIntertwiningSubmodule ρ (fun h : H ↦ σ h) :=
  let _ := hσ.isFactorSet
  { toFun Φ :=
      ⟨(Φ : ((G ⧸ H) →₀ V) →ₗ[k] W).comp (Finsupp.lsingle (QuotientGroup.mk (1 : G))),
        mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun h v ↦ by
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
          rw [← indProjectiveRep_mem_single_mk_one hs hs1 (α := α) ρ h v]
          exact isProjectiveIntertwining_iff.mp (mem_projectiveIntertwiningSubmodule.mp Φ.property)
            (h : G) (Finsupp.single (QuotientGroup.mk (1 : G)) v)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun φ :=
      ⟨Finsupp.lsum k fun q ↦ (σ (s q) : W →ₗ[k] W).comp (φ : V →ₗ[k] W),
        mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun g x ↦ by
          classical
          induction x using Finsupp.induction with
          | zero => simp
          | single_add j v x _ _ ih =>
            simp only [map_add, ih]
            let h : H := ⟨(s (g • j))⁻¹ * g * s j, quotientSection_inv_mul_mem s hs g j⟩
            have hg : g * s j = s (g • j) * (h : G) := by simp [h]; group
            simp only [indProjectiveRep_apply_single, Finsupp.lsum_single, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, map_smul]
            rw [isProjectiveIntertwining_iff.mp
                (mem_projectiveIntertwiningSubmodule.mp φ.property) h v,
              hσ.mul_apply g (s j) (φ.val v), hσ.mul_apply (s (g • j)) (h : G) (φ.val v), ← hg,
              smul_smul, ← Units.val_mul, indProjectiveScalar_def]
            simp [h]⟩
    left_inv Φ := Subtype.ext <| Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
        LinearEquiv.coe_toLinearMap]
      rw [← indProjectiveRep_section_single_mk_one hs hs1 hρ q v]
      exact (isProjectiveIntertwining_iff.mp (mem_projectiveIntertwiningSubmodule.mp Φ.property)
        (s q) (Finsupp.single (QuotientGroup.mk (1 : G)) v)).symm
    right_inv φ := Subtype.ext <| LinearMap.ext fun v ↦ by simp [hs1, hσ.map_one] }

/-- Evaluation of `projectiveFrobeniusReciprocity` on `v : V`. -/
@[simp, grind =]
theorem projectiveFrobeniusReciprocity_apply {s : G ⧸ H → G}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (hs1 : s (QuotientGroup.mk (1 : G)) = 1)
    {α : G → G → kˣ} {ρ : H → V ≃ₗ[k] V} {σ : G → W ≃ₗ[k] W}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) (hσ : IsProjectiveRep σ α)
    (Φ : projectiveIntertwiningSubmodule (indProjectiveRep s hs α ρ) σ) (v : V) :
    (projectiveFrobeniusReciprocity hs hs1 hρ hσ Φ : V →ₗ[k] W) v =
      (Φ : ((G ⧸ H) →₀ V) →ₗ[k] W) (Finsupp.single (QuotientGroup.mk (1 : G)) v) := (rfl)

/-- Evaluation of `(projectiveFrobeniusReciprocity).symm` on `Finsupp.single q v`. -/
@[simp, grind =]
theorem projectiveFrobeniusReciprocity_symm_apply {s : G ⧸ H → G}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) (hs1 : s (QuotientGroup.mk (1 : G)) = 1)
    {α : G → G → kˣ} {ρ : H → V ≃ₗ[k] V} {σ : G → W ≃ₗ[k] W}
    (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y)) (hσ : IsProjectiveRep σ α)
    (φ : projectiveIntertwiningSubmodule ρ (fun h : H ↦ σ h)) (q : G ⧸ H) (v : V) :
    ((projectiveFrobeniusReciprocity hs hs1 hρ hσ).symm φ : ((G ⧸ H) →₀ V) →ₗ[k] W)
        (Finsupp.single q v) =
      σ (s q) ((φ : V →ₗ[k] W) v) := by
  change (Finsupp.lsum k fun r ↦ (σ (s r) : W →ₗ[k] W).comp (φ : V →ₗ[k] W))
      (Finsupp.single q v) = σ (s q) ((φ : V →ₗ[k] W) v)
  simp

end FrobeniusReciprocity

/-! ### 3. Normal Restriction of Induced Representations and Projective Mackey Criterion -/

section NormalRestriction

variable {k G V : Type*} [CommSemiring k] [Group G] {H : Subgroup G} [H.Normal]
  [AddCommMonoid V] [Module k V]

/-- Every element of a normal subgroup `H` acts trivially on the left-coset space `G ⧸ H`. -/
theorem quotient_smul_eq_self_of_normal (h : H) (q : G ⧸ H) : (h : G) • q = q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (h⁻¹).val (h⁻¹).property g

/-- **Normal restriction coordinatewise formula**: when `H` is normal,
`(indProjectiveRep s hs α ρ h x) q = conjProjectiveRep α ρ (s q) h (x q)` for all `x` and `q`. -/
theorem indProjectiveRep_mem_normal_apply {α : G → G → kˣ} [IsFactorSet α]
    (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (ρ : H → V ≃ₗ[k] V)
    (h : H) (x : (G ⧸ H) →₀ V) (q : G ⧸ H) :
    indProjectiveRep s hs α ρ (h : G) x q = conjProjectiveRep α ρ (s q) h (x q) := by
  have hinv : (h : G)⁻¹ • q = q := by
    simpa only [Subgroup.coe_inv] using quotient_smul_eq_self_of_normal h⁻¹ q
  have hscal : indProjectiveScalar s α (h : G) ((h : G)⁻¹ • q) =
      conjProjectiveScalar α (s q) h := by
    rw [hinv, indProjectiveScalar_def, quotient_smul_eq_self_of_normal,
      conjProjectiveScalar_eq_mul_inv]
  have hmem : (s q)⁻¹ * (h : G) * s ((h : G)⁻¹ • q) ∈ H := by
    simpa only [smul_inv_smul] using quotientSection_inv_mul_mem s hs (h : G) ((h : G)⁻¹ • q)
  have helem : (⟨(s q)⁻¹ * (h : G) * s ((h : G)⁻¹ • q), hmem⟩ : H) =
      ⟨(s q)⁻¹ * (h : G) * s q, Subgroup.Normal.conj_mem' inferInstance h.val h.property
          (s q)⟩ := by
    ext; simp [hinv]
  rw [indProjectiveRep_apply_eval, hscal, conjProjectiveRep_apply,
    congrArg (fun z : H ↦ ρ z (x ((h : G)⁻¹ • q))) helem, hinv]

/-- **Normal restriction formula on basis elements**: when `H` is normal, `indProjectiveRep`
restricted to `h : H` acts on `Finsupp.single q v` via `conjProjectiveRep α ρ (s q) h v`. -/
theorem indProjectiveRep_mem_normal_single {α : G → G → kˣ} [IsFactorSet α]
    (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (ρ : H → V ≃ₗ[k] V)
    (h : H) (q : G ⧸ H) (v : V) :
    indProjectiveRep s hs α ρ (h : G) (Finsupp.single q v) =
      Finsupp.single q (conjProjectiveRep α ρ (s q) h v) := by
  classical refine Finsupp.ext fun r ↦ ?_
  rw [indProjectiveRep_mem_normal_apply]
  by_cases hqr : q = r <;> simp [hqr]

/-- When `H` is normal and `G ⧸ H` is finite, `H`-intertwiners from `ρ` into
`(indProjectiveRep s hs α ρ)|_H` decompose across `q : G ⧸ H` into intertwiners
`ρ → conjProjectiveRep α ρ (s q)`. -/
noncomputable def resIndProjectiveIntertwiningEquiv {α : G → G → kˣ} [IsFactorSet α]
    [Finite (G ⧸ H)] (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (ρ : H → V ≃ₗ[k] V) :
    projectiveIntertwiningSubmodule ρ (fun h : H ↦ indProjectiveRep s hs α ρ h) ≃ₗ[k]
      (Π q : G ⧸ H, projectiveIntertwiningSubmodule ρ (conjProjectiveRep α ρ (s q))) :=
  let _ := Fintype.ofFinite (G ⧸ H)
  { toFun f q :=
      ⟨(FunLike.evalLinearMap k ((G ⧸ H) →₀ V) q).comp (f : V →ₗ[k] ((G ⧸ H) →₀ V)),
        mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun h v ↦ by
          simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply]
          rw [isProjectiveIntertwining_iff.mp
              (mem_projectiveIntertwiningSubmodule.mp f.property) h v,
            indProjectiveRep_mem_normal_apply]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun φ :=
      ⟨(Finsupp.linearEquivFunOnFinite k V (G ⧸ H)).symm.toLinearMap.comp
          (LinearMap.pi fun q ↦ (φ q : V →ₗ[k] V)),
        mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun h v ↦ by
          refine Finsupp.ext fun q ↦ ?_
          rw [indProjectiveRep_mem_normal_apply]
          exact isProjectiveIntertwining_iff.mp
            (mem_projectiveIntertwiningSubmodule.mp (φ q).property) h v⟩
    left_inv f := Subtype.ext <| LinearMap.ext fun v ↦ Finsupp.ext fun q ↦ rfl
    right_inv φ := funext fun q ↦ Subtype.ext <| LinearMap.ext fun v ↦ rfl }

/-- Evaluation of `resIndProjectiveIntertwiningEquiv f q v`. -/
@[simp, grind =]
theorem resIndProjectiveIntertwiningEquiv_apply {α : G → G → kˣ} [IsFactorSet α]
    [Finite (G ⧸ H)] (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (ρ : H → V ≃ₗ[k] V)
    (f : projectiveIntertwiningSubmodule ρ (fun h : H ↦ indProjectiveRep s hs α ρ h))
    (q : G ⧸ H) (v : V) :
    (resIndProjectiveIntertwiningEquiv s hs ρ f q : V →ₗ[k] V) v =
      (f : V →ₗ[k] ((G ⧸ H) →₀ V)) v q := (rfl)

/-- Coordinatewise evaluation of `(resIndProjectiveIntertwiningEquiv).symm φ v q`. -/
@[simp, grind =]
theorem resIndProjectiveIntertwiningEquiv_symm_apply {α : G → G → kˣ} [IsFactorSet α]
    [Finite (G ⧸ H)] (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (ρ : H → V ≃ₗ[k] V)
    (φ : Π q : G ⧸ H, projectiveIntertwiningSubmodule ρ (conjProjectiveRep α ρ (s q)))
    (v : V) (q : G ⧸ H) :
    ((resIndProjectiveIntertwiningEquiv s hs ρ).symm φ : V →ₗ[k] ((G ⧸ H) →₀ V)) v q =
      (φ q : V →ₗ[k] V) v := (rfl)

end NormalRestriction

section MackeyCriterion

private def endSubalgebraLinearEquivSubmodule {k G V : Type*} [CommSemiring k]
    [AddCommMonoid V] [Module k V] (ρ : G → V ≃ₗ[k] V) :
    projectiveIntertwiningEndSubalgebra ρ ≃ₗ[k] projectiveIntertwiningSubmodule ρ ρ where
  toFun f := ⟨f.val, mem_projectiveIntertwiningSubmodule.mpr
    (mem_projectiveIntertwiningEndSubalgebra.mp f.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.val, mem_projectiveIntertwiningEndSubalgebra.mpr
    (mem_projectiveIntertwiningSubmodule.mp f.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
end MackeyCriterion
end ProjectiveRep

namespace TauCeti.IsProjectiveRep

section MackeyDim

variable {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]

/-- **Maschke irreducibility criterion via intertwining dimension**: if `G` is finite with
`(Nat.card G : k) ≠ 0` and `Module.finrank k (projectiveIntertwiningEndSubalgebra σ) = 1`, then
`σ` is irreducible (even without algebraic closedness). -/
theorem isIrreducibleProjectiveRep_of_finrank_endSubalgebra_eq_one
    {σ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hσ : IsProjectiveRep σ α)
    (hchar : (Nat.card G : k) ≠ 0)
    (hfin : Module.finrank k (projectiveIntertwiningEndSubalgebra σ) = 1) :
    IsIrreducibleProjectiveRep σ := by
  have hV : Nontrivial V := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have _ : Subsingleton (projectiveIntertwiningEndSubalgebra σ) :=
      ⟨fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton] at hfin; exact zero_ne_one hfin
  refine isIrreducibleProjectiveRep_iff.mpr ⟨hV, fun W hW ↦ ?_⟩
  obtain ⟨U, hU, hCompl⟩ := hσ.exists_isProjectiveSubmodule_isCompl hchar hW
  let p : Module.End k V := W.projection U hCompl
  have hpm : ∀ x ∈ W, p x = x := fun x hx ↦ by
    rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_left hCompl hx]
  have hp0 : ∀ x ∈ U, p x = 0 := fun x hx ↦ by
    rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_right hCompl hx]
    rfl
  have hp_mem : p ∈ projectiveIntertwiningEndSubalgebra σ := by
    rw [mem_projectiveIntertwiningEndSubalgebra, isProjectiveIntertwining_iff]; intro g v
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp
      (hCompl.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ U)
    rw [← hwu, map_add, map_add, map_add, hpm w hw, hp0 u hu,
      hpm _ (isProjectiveSubmodule_iff.mp hW g w hw),
      hp0 _ (isProjectiveSubmodule_iff.mp hU g u hu), add_zero, add_zero]
  have h1ne : (1 : projectiveIntertwiningEndSubalgebra σ) ≠ 0 := fun h01 ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv0 := congrArg (fun f : projectiveIntertwiningEndSubalgebra σ ↦ (f : Module.End k V) v)
      h01
    exact hv (by simpa using hv0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1ne).mp hfin ⟨p, hp_mem⟩
  have hpc : p = c • LinearMap.id := by
    have hsm : (((c • (1 : projectiveIntertwiningEndSubalgebra σ)) :
        projectiveIntertwiningEndSubalgebra σ) : Module.End k V) = c • LinearMap.id := rfl
    rw [← hsm, congrArg Subtype.val hc]
  have hc2 : c * c = c := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hv := congrArg (fun f : Module.End k V ↦ f v₀)
      (LinearMap.ext fun v ↦ hpm _ (W.projectionOnto U hCompl v).property : p.comp p = p)
    rw [hpc] at hv
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at hv
    exact smul_left_injective k hv₀ hv
  rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, hc2, sub_self] : c * (c - 1) = 0) with rfl | hc1
  · refine Or.inl ((Submodule.eq_bot_iff W).mpr fun w hw ↦ ?_)
    have hw_fix := hpm w hw; rwa [hpc, zero_smul, LinearMap.zero_apply, eq_comm] at hw_fix
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hv_mem : p v ∈ W := (W.projectionOnto U hCompl v).property
    rwa [hpc, sub_eq_zero.mp hc1, one_smul, LinearMap.id_apply] at hv_mem

/-- Over an algebraically closed field `k` with `(Nat.card G : k) ≠ 0`, a finite-dimensional
projective representation `σ` is irreducible iff
`Module.finrank k (projectiveIntertwiningEndSubalgebra σ) = 1`. -/
theorem isIrreducibleProjectiveRep_iff_finrank_endSubalgebra_eq_one
    [IsAlgClosed k] [Module.Finite k V] {σ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hσ : IsProjectiveRep σ α) (hchar : (Nat.card G : k) ≠ 0) :
    IsIrreducibleProjectiveRep σ ↔
      Module.finrank k (projectiveIntertwiningEndSubalgebra σ) = 1 :=
  ⟨fun hirr ↦ by
    rw [← hirr.endSubalgebraAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_self],
   fun hfin ↦ hσ.isIrreducibleProjectiveRep_of_finrank_endSubalgebra_eq_one hchar hfin⟩


end MackeyDim
end TauCeti.IsProjectiveRep

namespace ProjectiveRep
open TauCeti
section MackeyCriterion

variable {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]

omit [Group G] [Finite G] in
private theorem finrank_projectiveIntertwiningSubmodule_eq_zero_iff
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (h₂ : IsIrreducibleProjectiveRep ρ₂) :
    Module.finrank k (projectiveIntertwiningSubmodule ρ₁ ρ₂) = 0 ↔
      ¬ IsLinearlyProjectiveEquiv ρ₁ ρ₂ := by
  rw [Module.finrank_zero_iff]
  refine ⟨fun hsub heq ↦ ?_, fun hne ↦ not_nontrivial_iff_subsingleton.mp fun hnt ↦ hne ?_⟩
  · obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heq
    let _ := h₁.nontrivial; obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    have h0 : (⟨e.toLinearEquiv.toLinearMap, mem_projectiveIntertwiningSubmodule.mpr
        e.isProjectiveIntertwining_toLinearMap⟩ : projectiveIntertwiningSubmodule ρ₁ ρ₂) = 0 :=
      Subsingleton.elim _ _
    exact hv (e.toLinearEquiv.injective
      (by simpa using LinearMap.congr_fun (congrArg Subtype.val h0) v))
  · obtain ⟨⟨f, hf⟩, hne0⟩ := exists_ne (0 : projectiveIntertwiningSubmodule ρ₁ ρ₂)
    exact isLinearlyProjectiveEquiv_iff.mpr ⟨h₁.projectiveLinearEquivOfNeZero h₂
      (mem_projectiveIntertwiningSubmodule.mp hf) fun h0 ↦ hne0 (Subtype.ext h0)⟩

/-- **Projective Mackey's Irreducibility Criterion**: let `G` be a finite group, `k` an
algebraically closed field with `(Nat.card G : k) ≠ 0`, `H` a normal subgroup of `G`, `s` a
left-coset section with `s 1 = 1`, and `ρ` a finite-dimensional irreducible `α|_{H × H}`-projective
representation of `H`. Then `indProjectiveRep s hs α ρ` is irreducible if and only if `ρ` is not
linearly projectively equivalent to `conjProjectiveRep α ρ (s q)` for any coset `q ≠ 1`. -/
theorem isIrreducibleProjectiveRep_indProjectiveRep_iff [IsAlgClosed k]
    (hchar : (Nat.card G : k) ≠ 0) {H : Subgroup G} [H.Normal]
    (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (hs1 : s 1 = 1)
    [Module.Finite k V] {α : G → G → kˣ} [IsFactorSet α]
    {ρ : H → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y))
    (hirr : IsIrreducibleProjectiveRep ρ) :
    IsIrreducibleProjectiveRep (indProjectiveRep s hs α ρ) ↔
      ∀ q : G ⧸ H, q ≠ 1 → ¬ IsLinearlyProjectiveEquiv ρ (conjProjectiveRep α ρ (s q)) := by
  classical
  let Ind := indProjectiveRep s hs α ρ
  have hInd : IsProjectiveRep Ind α := isProjectiveRep_indProjectiveRep hs hρ
  have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have _ : Module.Finite k ((G ⧸ H) →₀ V) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite k V (G ⧸ H)).symm
  rw [hInd.isIrreducibleProjectiveRep_iff_finrank_endSubalgebra_eq_one hchar]
  have hs1' : s (QuotientGroup.mk (1 : G)) = 1 := by rwa [QuotientGroup.mk_one]
  let eEnd := (endSubalgebraLinearEquivSubmodule Ind).trans
    ((projectiveFrobeniusReciprocity hs hs1' hρ hInd).trans
      (resIndProjectiveIntertwiningEquiv s hs ρ))
  rw [eEnd.finrank_eq.trans (Module.finrank_pi_fintype k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G ⧸ H)),
    show Module.finrank k (projectiveIntertwiningSubmodule ρ (conjProjectiveRep α ρ (s 1))) = 1 by
      rw [hs1, conjProjectiveRep_one, ← (endSubalgebraLinearEquivSubmodule ρ).finrank_eq,
        ← hirr.endSubalgebraAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_self],
    Nat.add_eq_left, Finset.sum_eq_zero_iff]
  refine ⟨fun h q hq ↦ (finrank_projectiveIntertwiningSubmodule_eq_zero_iff hirr
      ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α ρ (s q)).mpr hirr)).mp
      (h q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)), fun h q hq ↦ ?_⟩
  rw [Finset.mem_erase] at hq
  exact (finrank_projectiveIntertwiningSubmodule_eq_zero_iff hirr
    ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α ρ (s q)).mpr hirr)).mpr (h q hq.1)

/-- **Projective Mackey's Irreducibility Criterion (transversal form)**: for a left transversal
`T : Set G` of a normal subgroup `H` with `1 ∈ T`, `indProjectiveRep` along `transversalSection T
hbij` is irreducible iff `ρ` is not linearly projectively equivalent to `conjProjectiveRep α ρ t`
for any `t ∈ T` with `t ≠ 1`. -/
theorem isIrreducibleProjectiveRep_indProjectiveRep_transversal_iff [IsAlgClosed k]
    (hchar : (Nat.card G : k) ≠ 0) {H : Subgroup G} [H.Normal]
    (T : Set G) (h1 : (1 : G) ∈ T)
    (hbij : Function.Bijective (fun t : T ↦ QuotientGroup.mk (s := H) t.val))
    [Module.Finite k V] {α : G → G → kˣ} [IsFactorSet α]
    {ρ : H → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ (fun x y : H ↦ α x y))
    (hirr : IsIrreducibleProjectiveRep ρ) :
    IsIrreducibleProjectiveRep
        (indProjectiveRep (transversalSection T hbij)
          (quotientGroup_mk_transversalSection T hbij) α ρ) ↔
      ∀ t ∈ T, t ≠ 1 → ¬ IsLinearlyProjectiveEquiv ρ (conjProjectiveRep α ρ t) := by
  rw [isIrreducibleProjectiveRep_indProjectiveRep_iff hchar (transversalSection T hbij)
    (quotientGroup_mk_transversalSection T hbij) (transversalSection_one T h1 hbij) hρ hirr]
  refine ⟨fun h t ht ht1 ↦ ?_, fun h q hq1 ↦ ?_⟩
  · let q : G ⧸ H := QuotientGroup.mk t
    have hsq : transversalSection T hbij q = t := congrArg Subtype.val
      ((Equiv.ofBijective _ hbij).symm_apply_eq.mpr
        (rfl : QuotientGroup.mk (s := H) (⟨t, ht⟩ : T).val = q))
    have hq1 : q ≠ 1 := fun hq ↦ by
      rw [← hsq, hq, transversalSection_one T h1 hbij] at ht1; exact ht1 rfl
    rw [← hsq]; exact h q hq1
  · exact h (transversalSection T hbij q) (mem_transversalSection T hbij q)
      (mt (transversalSection_eq_one_iff h1 hbij q).mp (by rwa [QuotientGroup.mk_one]))

end MackeyCriterion

/-! ### 4. Inflation Irreducibility and Cohomological Realization -/

section Inflation

variable {k G Q V : Type*} [Semiring k] [Monoid G] [Monoid Q]
  [AddCommMonoid V] [Module k V]

/-- Along any surjective monoid homomorphism `π : G →* Q`, invariance under the inflation
`fun g ↦ ρ (π g)` coincides with invariance under `ρ`. -/
@[simp]
theorem isProjectiveSubmodule_comp_iff (π : G →* Q) (hπ : Function.Surjective π)
    (ρ : Q → V ≃ₗ[k] V) (W : Submodule k V) :
    IsProjectiveSubmodule (fun g ↦ ρ (π g)) W ↔ IsProjectiveSubmodule ρ W :=
  ⟨fun h ↦ isProjectiveSubmodule_iff.mpr fun q w hw ↦ by
    obtain ⟨g, rfl⟩ := hπ q; exact isProjectiveSubmodule_iff.mp h g w hw,
   fun h ↦ isProjectiveSubmodule_iff.mpr fun g w hw ↦ isProjectiveSubmodule_iff.mp h (π g) w hw⟩

/-- **Inflation irreducibility**: pulling a projective lift `ρ : Q → V ≃ₗ[k] V` back along a
surjective monoid homomorphism `π : G →* Q` preserves irreducibility over any semiring `k`,
with no finiteness assumptions. -/
@[simp]
theorem isIrreducibleProjectiveRep_comp_iff (π : G →* Q) (hπ : Function.Surjective π)
    (ρ : Q → V ≃ₗ[k] V) :
    IsIrreducibleProjectiveRep (fun g ↦ ρ (π g)) ↔ IsIrreducibleProjectiveRep ρ := by
  simp only [isIrreducibleProjectiveRep_iff, isProjectiveSubmodule_comp_iff π hπ]

end Inflation

section InflationCohomology

attribute [local instance] trivialMulDistribMulAction

variable {k G Q : Type} [CommSemiring k] [Group G] [Group Q]
  {V : Type*} [AddCommMonoid V] [Module k V]

/-- **Cohomological realization of irreducible inflations**: if `σ` is an irreducible
`β`-projective representation of `Q`, `π : G →* Q` is surjective, and `α : G → G → kˣ` is a
normalized factor set whose cohomology class in `schurMultiplier k G` equals that of the pullback
`β ∘ (π × π)`, then some normalized unit rescaling of `σ ∘ π` is an irreducible `α`-projective
representation of `G`. -/
theorem exists_isIrreducibleProjectiveRep_of_cohomologyClass_eq_comap
    (π : G →* Q) (hπ : Function.Surjective π)
    {σ : Q → V ≃ₗ[k] V} {β : Q → Q → kˣ}
    (hβ : IsProjectiveRep σ β) (hirr : IsIrreducibleProjectiveRep σ)
    {α : G → G → kˣ} [IsFactorSet α]
    (heq : (IsFactorSet.toFactorSet α trivialMulDistribMulAction_smul).cohomologyClass =
      (hβ.comp π).cohomologyClass) :
    ∃ c : G → kˣ, c 1 = 1 ∧
      IsProjectiveRep (fun g ↦ (σ (π g)).trans (LinearEquiv.smulOfUnit (c g))) α ∧
      IsIrreducibleProjectiveRep (fun g ↦ (σ (π g)).trans (LinearEquiv.smulOfUnit (c g))) := by
  rw [(hβ.comp π).cohomologyClass_def] at heq
  obtain ⟨c, hc⟩ := (FactorSet.cohomologyClass_eq_iff _ _).mp heq
  have hc1 : c 1 = 1 := by
    have h1 := hc 1 1
    simp only [trivialMulDistribMulAction_smul, IsFactorSet.toFactorSet_apply,
      IsProjectiveRep.factorSet_apply, mul_one, π.map_one, IsFactorSet.one_left (α := α),
      hβ.isFactorSet.one_left] at h1
    simpa [div_eq_mul_inv] using h1
  have hcob : (fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * β (π g₁) (π g₂)) = α := by
    funext g₁ g₂; have hg := hc g₁ g₂
    simp only [trivialMulDistribMulAction_smul, IsFactorSet.toFactorSet_apply,
      IsProjectiveRep.factorSet_apply] at hg
    rw [eq_comm, div_eq_iff_eq_mul] at hg; rw [hg]; simp [div_eq_mul_inv, mul_comm, mul_assoc]
  refine ⟨c, hc1, hcob ▸ (hβ.comp π).rescale c hc1, ?_⟩
  rw [isIrreducibleProjectiveRep_rescale_iff, isIrreducibleProjectiveRep_comp_iff π hπ]; exact hirr

end InflationCohomology

/-! ### 5. Outer Tensor Products and Irreducibility via Burnside Density -/

/-! ### 5. Projective Burnside Density Theorem -/

section BurnsideDensity

/-- **Projective Burnside Density Theorem**: over an algebraically closed field `k`, the algebra
homomorphism `hρ.toAlgHom : k_α[G] →ₐ[k] Module.End k V` attached to any finite-dimensional
irreducible projective representation `ρ` of an arbitrary monoid `G` is surjective. -/
theorem toAlgHom_surjective
    {k G V : Type*} [Field k] [IsAlgClosed k] [Monoid G] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ) :
    Function.Surjective hρ.toAlgHom := by
  let _ := hρ.isFactorSet; let _ := TwistedMonoidAlgebra.instRing α; let _ := hρ.toTwistedModule
  have _ : IsScalarTower k (twistedMonoidAlgebra k G α) V :=
    IsScalarTower.of_algebraMap_smul fun c v ↦ by
      rw [hρ.toTwistedModule_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]
  have _ : IsSimpleOrder (Submodule (twistedMonoidAlgebra k G α) V) :=
    hρ.isIrreducibleProjectiveRep_iff_isSimpleOrder_twistedSubmodule.mp hirr
  have _ : IsSimpleModule (twistedMonoidAlgebra k G α) V := ⟨⟩
  have hscalar : ∀ f : Module.End (twistedMonoidAlgebra k G α) V,
      ∃ c : k, ∀ v : V, f v = c • v := fun f ↦ by
    have hf_int : IsProjectiveIntertwining ρ ρ (f.restrictScalars k) := by
      rw [isProjectiveIntertwining_iff]; intro g v; change f (ρ g v) = ρ g (f v)
      have hact : ∀ w : V, ρ g w = (TwistedMonoidAlgebra.of g : twistedMonoidAlgebra k G α) • w :=
        fun w ↦ by rw [hρ.toTwistedModule_smul, hρ.toAlgHom_of]; rfl
      rw [hact v, hact (f v), f.map_smul]
    obtain ⟨c, hc, -⟩ := hirr.existsUnique_eq_smul_id hf_int
    exact ⟨c, fun v ↦ LinearMap.congr_fun hc v⟩
  intro T; obtain ⟨r, hr⟩ := Algebra.lsmul_surjective_of_forall_end_eq_smul hscalar T
  refine ⟨r, LinearMap.ext fun v ↦ ?_⟩
  simpa only [Algebra.lsmul_apply, hρ.toTwistedModule_smul] using LinearMap.congr_fun hr v


end BurnsideDensity

/-! ### 6. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

open scoped TensorProduct

/-- Normal subgroup `⟨(1, 0)⟩ = {(a, 0) | a ∈ ZMod 2}` of `KleinFour`. -/
def kleinFirstSubgroup : Subgroup KleinFour where
  carrier := {g : KleinFour | g.toAdd.2 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.snd_add] at *; simp [ha, hb]
  one_mem' := rfl
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.snd_neg] at *; simp [ha]

/-- Definitional unfolding of `ProjectiveRep.kleinFirstSubgroup`. -/
theorem kleinFirstSubgroup_def :
    (kleinFirstSubgroup : Set KleinFour) = {g : KleinFour | g.toAdd.2 = 0} := (rfl)

/-- Membership criterion for `ProjectiveRep.kleinFirstSubgroup`. -/
@[simp, grind =]
theorem mem_kleinFirstSubgroup {g : KleinFour} :
    g ∈ kleinFirstSubgroup ↔ g.toAdd.2 = 0 := Iff.rfl

/-- Trivial `1`-dimensional lift on `kleinFirstSubgroup` over `k`. -/
def kleinTrivSubgroupRep (k : Type*) [CommRing k] : kleinFirstSubgroup → (k ≃ₗ[k] k) :=
  fun _ ↦ LinearEquiv.refl k k

/-- Definitional unfolding of `ProjectiveRep.kleinTrivSubgroupRep`. -/
theorem kleinTrivSubgroupRep_def (k : Type*) [CommRing k] (x : kleinFirstSubgroup) :
    kleinTrivSubgroupRep k x = LinearEquiv.refl k k := (rfl)

/-- Pointwise evaluation of `kleinTrivSubgroupRep k`. -/
@[simp, grind =]
theorem kleinTrivSubgroupRep_apply (k : Type*) [CommRing k] (x : kleinFirstSubgroup) (v : k) :
    kleinTrivSubgroupRep k x v = v := (rfl)

private theorem isProjectiveRep_kleinTrivSubgroupRep (k : Type*) [CommRing k] :
    IsProjectiveRep (kleinTrivSubgroupRep k)
      (fun x y : kleinFirstSubgroup ↦ kleinFourCocycle k x y) where
  isFactorSet :=
    have htriv : (fun x y : kleinFirstSubgroup ↦ kleinFourCocycle k x y) = 1 := by
      funext x y; have hx : (x : KleinFour).toAdd.2 = 0 :=
          x.property; simp [kleinFourCocycle_def, hx]
    htriv ▸ inferInstance
  map_one := rfl
  mul_apply x _ v := by
    have hx : (x : KleinFour).toAdd.2 = 0 := x.property
    simp [kleinTrivSubgroupRep, kleinFourCocycle_def, hx]

private theorem isIrreducibleProjectiveRep_kleinTrivSubgroupRep (k : Type*) [Field k] :
    IsIrreducibleProjectiveRep (kleinTrivSubgroupRep k) :=
  isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W _ ↦ eq_bot_or_eq_top W⟩

private theorem kleinFour_quotient_eq_one_or (q : KleinFour ⧸ kleinFirstSubgroup) :
    q = 1 ∨ q = QuotientGroup.mk (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨⟨_, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl
    · left; rw [QuotientGroup.eq_one_iff, mem_kleinFirstSubgroup]; rfl
    · right; rw [QuotientGroup.eq, mem_kleinFirstSubgroup]
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.neg_mk, ZMod.neg_eq_self_mod_two,
        Prod.mk_add_mk, add_zero]
      decide

private theorem not_isLinearlyProjectiveEquiv_kleinTriv_conj {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {g : KleinFour} (hg : g.toAdd.2 = 1) :
    ¬ IsLinearlyProjectiveEquiv (kleinTrivSubgroupRep k)
      (conjProjectiveRep (kleinFourCocycle k) (kleinTrivSubgroupRep k) g) := by
  intro heq; obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heq
  let x : kleinFirstSubgroup := ⟨Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)), rfl⟩
  have he := e.map_apply x 1
  have hg_inv_x : g⁻¹ * (x : KleinFour) * g = (x : KleinFour) := by
    rw [mul_comm g⁻¹ (x : KleinFour), mul_assoc, inv_mul_cancel, mul_one]
  have hx0 : (x : KleinFour).toAdd.2 = 0 := x.property
  have hx1 : (x : KleinFour).toAdd.1 = 1 := rfl
  have hscal : conjProjectiveScalar (kleinFourCocycle k) g x = -1 := by
    rw [conjProjectiveScalar_eq_mul_inv, hg_inv_x,
      show kleinFourCocycle k x g = 1 by simp [kleinFourCocycle_def, hx0],
      show kleinFourCocycle k g x = -1 by simp [kleinFourCocycle_def, hg, hx1],
      one_mul, inv_neg, inv_one]
  simp only [kleinTrivSubgroupRep_apply, conjProjectiveRep_apply, hscal, Units.val_neg,
    Units.val_one, neg_smul, one_smul] at he
  rcases mul_eq_zero.mp (by simpa [two_mul] using eq_neg_iff_add_eq_zero.mp he : (2 : k) * e 1 = 0)
    with h20 | he1
  · exact h2 h20
  · exact one_ne_zero (e.injective (he1.trans (map_zero e).symm))

private theorem kleinQuot_snd_ne_one {q : KleinFour ⧸ kleinFirstSubgroup} (hq : q ≠ 1) :
    (quotientSectionOne kleinFirstSubgroup q).toAdd.2 = 1 := by
  rcases kleinFour_quotient_eq_one_or q with rfl | rfl
  · exact False.elim (hq rfl)
  · have hmk := quotientGroup_mk_quotientSectionOne kleinFirstSubgroup
      (QuotientGroup.mk (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))))
    rw [QuotientGroup.eq, mem_kleinFirstSubgroup] at hmk
    simpa only [toAdd_mul, toAdd_inv, Prod.snd_add, Prod.snd_neg, toAdd_ofAdd,
      neg_add_eq_zero] using hmk

/-- **Witness 1 (Induced irreducible projective representation of `KleinFour`)**: inducing the
trivial `1`-dimensional projective representation of `kleinFirstSubgroup` produces a
`2`-dimensional irreducible `kleinFourCocycle`-projective representation over both `ℂ` (via
Mackey's irreducibility criterion) and `ℚ` (via Frobenius reciprocity + Maschke). -/
theorem exists_nontrivial_indProjectiveRep_kleinFour :
    (let H := kleinFirstSubgroup; let s := quotientSectionOne H
     let hs := quotientGroup_mk_quotientSectionOne H
     let IndC := indProjectiveRep s hs (kleinFourCocycle ℂ) (kleinTrivSubgroupRep ℂ)
     Nontrivial ((KleinFour ⧸ H) →₀ ℂ) ∧ Module.finrank ℂ ((KleinFour ⧸ H) →₀ ℂ) = 2 ∧
       IsProjectiveRep IndC (kleinFourCocycle ℂ) ∧ IsIrreducibleProjectiveRep IndC) ∧
    (let H := kleinFirstSubgroup; let s := quotientSectionOne H
     let hs := quotientGroup_mk_quotientSectionOne H
     let IndQ := indProjectiveRep s hs (kleinFourCocycle ℚ) (kleinTrivSubgroupRep ℚ)
     Nontrivial ((KleinFour ⧸ H) →₀ ℚ) ∧ Module.finrank ℚ ((KleinFour ⧸ H) →₀ ℚ) = 2 ∧
       IsProjectiveRep IndQ (kleinFourCocycle ℚ) ∧ IsIrreducibleProjectiveRep IndQ) := by
  classical
  have hcardK : Nat.card KleinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hcardH : Nat.card kleinFirstSubgroup = 2 := by
    rw [show Nat.card kleinFirstSubgroup = Nat.card {g : KleinFour // g.toAdd.2 = 0} from rfl,
      Nat.card_eq_fintype_card]; decide
  have hcardQ : Nat.card (KleinFour ⧸ kleinFirstSubgroup) = 2 := by
    have hmul := kleinFirstSubgroup.card_mul_index
    rw [hcardH, hcardK, Subgroup.index_eq_card] at hmul; omega
  let s := quotientSectionOne kleinFirstSubgroup
  let hs := quotientGroup_mk_quotientSectionOne kleinFirstSubgroup
  have hirrC : IsIrreducibleProjectiveRep
      (indProjectiveRep s hs (kleinFourCocycle ℂ) (kleinTrivSubgroupRep ℂ)) :=
    (isIrreducibleProjectiveRep_indProjectiveRep_iff (by rw [hcardK]; norm_num :
        (Nat.card KleinFour : ℂ) ≠ 0) s hs (quotientSectionOne_one kleinFirstSubgroup)
      (isProjectiveRep_kleinTrivSubgroupRep ℂ)
      (isIrreducibleProjectiveRep_kleinTrivSubgroupRep ℂ)).mpr fun q hq ↦
        not_isLinearlyProjectiveEquiv_kleinTriv_conj two_ne_zero (kleinQuot_snd_ne_one hq)
  let IndQ := indProjectiveRep s hs (kleinFourCocycle ℚ) (kleinTrivSubgroupRep ℚ)
  have hIndQ : IsProjectiveRep IndQ (kleinFourCocycle ℚ) :=
    isProjectiveRep_indProjectiveRep hs (isProjectiveRep_kleinTrivSubgroupRep ℚ)
  have hirrQ : IsIrreducibleProjectiveRep IndQ := by
    have _ : Fintype (KleinFour ⧸ kleinFirstSubgroup) := Fintype.ofFinite _
    let eEnd := (endSubalgebraLinearEquivSubmodule IndQ).trans
      ((projectiveFrobeniusReciprocity hs (quotientSectionOne_mk_one kleinFirstSubgroup)
        (isProjectiveRep_kleinTrivSubgroupRep ℚ) hIndQ).trans
        (resIndProjectiveIntertwiningEquiv s hs (kleinTrivSubgroupRep ℚ)))
    have hfinQ : Module.finrank ℚ (projectiveIntertwiningEndSubalgebra IndQ) = 1 := by
      rw [eEnd.finrank_eq, Module.finrank_pi_fintype,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : KleinFour ⧸ kleinFirstSubgroup))]
      have h1 : Module.finrank ℚ (projectiveIntertwiningSubmodule (kleinTrivSubgroupRep ℚ)
          (conjProjectiveRep (kleinFourCocycle ℚ) (kleinTrivSubgroupRep ℚ) (s 1))) = 1 := by
        rw [show s 1 = 1 from quotientSectionOne_one kleinFirstSubgroup, conjProjectiveRep_one,
          show projectiveIntertwiningSubmodule (kleinTrivSubgroupRep ℚ) (kleinTrivSubgroupRep ℚ) =
            ⊤ from Submodule.eq_top_iff'.mpr fun f ↦ mem_projectiveIntertwiningSubmodule.mpr
              (isProjectiveIntertwining_iff.mpr fun _ _ ↦ rfl), finrank_top]
        simp
      have hrest : ∀ q ∈ Finset.univ.erase (1 : KleinFour ⧸ kleinFirstSubgroup),
          Module.finrank ℚ (projectiveIntertwiningSubmodule (kleinTrivSubgroupRep ℚ)
            (conjProjectiveRep (kleinFourCocycle ℚ) (kleinTrivSubgroupRep ℚ) (s q))) = 0 := by
        intro q hq; rw [Finset.mem_erase] at hq
        exact (finrank_projectiveIntertwiningSubmodule_eq_zero_iff
          (isIrreducibleProjectiveRep_kleinTrivSubgroupRep ℚ)
          ((isIrreducibleProjectiveRep_conjProjectiveRep_iff _ _ _).mpr
            (isIrreducibleProjectiveRep_kleinTrivSubgroupRep ℚ))).mpr
          (not_isLinearlyProjectiveEquiv_kleinTriv_conj two_ne_zero (kleinQuot_snd_ne_one hq.1))
      rw [h1, Finset.sum_eq_zero hrest, add_zero]
    exact hIndQ.isIrreducibleProjectiveRep_of_finrank_endSubalgebra_eq_one
      (by rw [hcardK]; norm_num) hfinQ
  refine ⟨⟨hirrC.nontrivial, ?_,
      isProjectiveRep_indProjectiveRep hs (isProjectiveRep_kleinTrivSubgroupRep ℂ), hirrC⟩,
    ⟨hirrQ.nontrivial, ?_, hIndQ, hirrQ⟩⟩ <;>
  · rw [finrank_indProjectiveRep, hcardQ, Module.finrank_self, mul_one]

/-- **Witness 2 (Sharpness of `q ≠ 1` in Mackey's criterion and `conjProjectiveRep`)**: for the
normal subgroup `kleinFirstSubgroup ≤ KleinFour` and its trivial representation over `ℚ`,
conjugation by `g₁ = (1, 0) ∈ H` yields a representation linearly projectively equivalent to `ρ`,
whereas conjugation by `g₂ = (0, 1) ∉ H` yields a linearly inequivalent representation. -/
theorem exists_nontrivial_conjProjectiveRep_sharpness :
    let H := kleinFirstSubgroup
    let g₁ : KleinFour := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
    let g₂ : KleinFour := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
    Nontrivial ℚ ∧ g₁ ∈ H ∧ g₁ ≠ 1 ∧ g₂ ∉ H ∧
      IsLinearlyProjectiveEquiv
        (conjProjectiveRep (kleinFourCocycle ℚ) (kleinTrivSubgroupRep ℚ) g₁)
        (kleinTrivSubgroupRep ℚ) ∧
      ¬ IsLinearlyProjectiveEquiv
        (kleinTrivSubgroupRep ℚ)
        (conjProjectiveRep (kleinFourCocycle ℚ) (kleinTrivSubgroupRep ℚ) g₂) :=
  ⟨inferInstance, rfl, by decide, by simp [mem_kleinFirstSubgroup],
    isLinearlyProjectiveEquiv_conjProjectiveRep_of_mem
      (isProjectiveRep_kleinTrivSubgroupRep ℚ) (by rfl),
    not_isLinearlyProjectiveEquiv_kleinTriv_conj two_ne_zero rfl⟩


end Witnesses

end ProjectiveRep
