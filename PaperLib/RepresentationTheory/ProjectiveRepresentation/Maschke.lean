module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule

import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.ZMod.Two

/-!
# Twisted Maschke Splitting and Semisimplicity of Twisted Group Algebras

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule`, this module
develops conjugation cancellation on `Module.End k V`, twisted Reynolds averaging, the relative
and absolute twisted Maschke splitting theorems, semisimplicity of `twistedMonoidAlgebra k G α`,
and the characteristic-`2` modular failure counterexample.

1. **Twisted conjugation cancellation (`TauCeti.projectiveConjEnd`)**: for any projective
   representation `ρ : G → V ≃ₗ[k] V` with factor set `α`, conjugation
   `f ↦ ρ g ∘ₗ f ∘ₗ (ρ g).symm` cancels the scalars `α(x, g)` and `α(x, g)⁻¹`, assembling into an
   untwisted group/monoid homomorphism `IsProjectiveRep.projectiveConjEndHom` whose fixed-point set
   is `projectiveIntertwiningEndSubalgebra ρ`.
2. **Twisted Reynolds averaging (`TauCeti.twistedReynolds`)**: for a finite group `G` with
   `hu : IsUnit (Nat.card G : k)`, averaging `projectiveConjEnd ρ g f` produces a `ρ`-intertwining
   endomorphism that preserves invariant submodules containing `LinearMap.range f` and converts
   `k`-linear projections onto `W` into `ρ`-equivariant idempotent projections onto `W`.
3. **Relative and absolute twisted Maschke theory (`TauCeti.projectiveMaschkeEquiv`,
   `TauCeti.TwistedMonoidAlgebra.isSemisimpleRing`)**: over a commutative ring with `|G| ∈ kˣ`, an
   invariant submodule admits a `ρ`-invariant complement iff it admits a `k`-linear complement; over
   a field `k` with `(Nat.card G : k) ≠ 0` (equivalently `¬ (ringChar k ∣ Nat.card G)`), the
   invariant subspace lattice is complemented, every `toTwistedModule` is semisimple, and
   `twistedMonoidAlgebra k G α` is a semisimple ring.
4. **Modular failure (`TauCeti.modularShearProjectiveRep`)**: over `ZMod 2` for
   `Multiplicative (ZMod 2)`, the `1`-dimensional invariant line `modularShearFixedLine` in
   `ZMod 2 × ZMod 2` admits no invariant complement, and `twistedMonoidAlgebra` fails to be
   semisimple, paired with a `[Nontrivial]` `ℚ × ℚ` splitting witness.

## Main declarations

* `TauCeti.projectiveConjEnd`, `TauCeti.IsProjectiveRep.projectiveConjEnd_one`,
  `TauCeti.IsProjectiveRep.projectiveConjEnd_mul`,
  `TauCeti.IsProjectiveRep.projectiveConjEndHom`,
  `TauCeti.forall_projectiveConjEnd_eq_self_iff`.
* `TauCeti.twistedReynolds`, `TauCeti.IsProjectiveRep.isProjectiveIntertwining_twistedReynolds`,
  `TauCeti.twistedReynolds_eq_self_of_intertwining`, `TauCeti.range_twistedReynolds_le`,
  `TauCeti.IsProjectiveRep.twistedReynolds_apply_of_mem`,
  `TauCeti.IsProjectiveRep.range_twistedReynolds_eq`,
  `TauCeti.IsProjectiveRep.isIdempotentElem_twistedReynolds`.
* `TauCeti.TwistedMonoidAlgebra.instRing`, `TauCeti.TwistedMonoidAlgebra.idealOrderIso`,
  `TauCeti.projectiveMaschkeEquiv`,
  `TauCeti.IsProjectiveRep.exists_isProjectiveSubmodule_isCompl_iff`,
  `TauCeti.IsProjectiveRep.exists_isProjectiveSubmodule_isCompl`,
  `TauCeti.IsProjectiveRep.complementedLatticeIsProjectiveSubmodule`,
  `TauCeti.IsProjectiveRep.isSemisimpleModule_toTwistedModule`,
  `TauCeti.TwistedMonoidAlgebra.isSemisimpleRing`.
* `TauCeti.modularShearProjectiveRep`, `TauCeti.modularShearFixedLine`,
  `TauCeti.not_exists_isProjectiveSubmodule_isCompl_modularShearFixedLine`,
  `TauCeti.not_isSemisimpleRing_twistedMonoidAlgebra_zmod_two`,
  `TauCeti.exists_nontrivial_projectiveMaschke_split_and_nonsplit`.

## References

* B. V. Rajarama Bhat, Purbayan Chakraborty, Uwe Franz, *Error Basis and Quantum Channel*,
  arXiv:2305.14274 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### 1. Twisted Conjugation Cancellation and Untwisted Action on Endomorphisms -/

section ConjEndBasic

variable {k G V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Conjugation `k`-semialgebra automorphism `f ↦ (ρ g) ∘ₗ f ∘ₗ (ρ g).symm` of `Module.End k V`
induced by a projective lift `ρ : G → V ≃ₗ[k] V` at `g : G`. -/
def projectiveConjEnd (ρ : G → V ≃ₗ[k] V) (g : G) : Module.End k V ≃ₐ[k] Module.End k V :=
  (ρ g).conjAlgEquiv k

/-- Definitional unfolding of `projectiveConjEnd` via `LinearEquiv.conjAlgEquiv`. -/
theorem projectiveConjEnd_def (ρ : G → V ≃ₗ[k] V) (g : G) :
    projectiveConjEnd ρ g = (ρ g).conjAlgEquiv k := (rfl)

/-- Underlying linear-map composition formula for `projectiveConjEnd ρ g f`. -/
theorem projectiveConjEnd_toLinearMap (ρ : G → V ≃ₗ[k] V) (g : G) (f : Module.End k V) :
    projectiveConjEnd ρ g f = (ρ g : V →ₗ[k] V) ∘ₗ f ∘ₗ ((ρ g).symm : V →ₗ[k] V) := (rfl)

/-- Pointwise evaluation of `projectiveConjEnd ρ g` on `f : Module.End k V` and `v : V`. -/
@[simp, grind =] theorem projectiveConjEnd_apply (ρ : G → V ≃ₗ[k] V) (g : G)
    (f : Module.End k V) (v : V) :
    projectiveConjEnd ρ g f v = ρ g (f ((ρ g).symm v)) := (rfl)

/-- Pointwise evaluation of `(projectiveConjEnd ρ g).symm` on `f : Module.End k V` and `v : V`. -/
@[simp, grind =] theorem projectiveConjEnd_symm_apply (ρ : G → V ≃ₗ[k] V) (g : G)
    (f : Module.End k V) (v : V) :
    (projectiveConjEnd ρ g).symm f v = (ρ g).symm (f (ρ g v)) := (rfl)

/-- Rescaling a projective lift `ρ` by unit scalars `c : G → kˣ` leaves `projectiveConjEnd`
unchanged at every `g : G`. -/
@[simp] theorem projectiveConjEnd_rescale (ρ : G → V ≃ₗ[k] V) (c : G → kˣ) (g : G) :
    projectiveConjEnd (fun x ↦ (ρ x).trans (LinearEquiv.smulOfUnit (c x))) g =
      projectiveConjEnd ρ g := by
  ext f v
  have hsymm : (LinearEquiv.smulOfUnit (c g)).symm v = (((c g)⁻¹ : kˣ) : k) • v := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.smulOfUnit_apply, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  simp [LinearEquiv.smulOfUnit_apply, hsymm, smul_smul, ← Units.val_mul]

/-- An endomorphism `f` is fixed by `projectiveConjEnd ρ g` if and only if `f` commutes with `ρ g`
on every vector of `V`. -/
theorem projectiveConjEnd_eq_self_iff {ρ : G → V ≃ₗ[k] V} {g : G} {f : Module.End k V} :
    projectiveConjEnd ρ g f = f ↔ ∀ v : V, f (ρ g v) = ρ g (f v) := by
  refine ⟨fun h v ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · have hv := LinearMap.congr_fun h (ρ g v)
    rw [projectiveConjEnd_apply, LinearEquiv.symm_apply_apply] at hv
    exact hv.symm
  · rw [projectiveConjEnd_apply, ← h ((ρ g).symm v), LinearEquiv.apply_symm_apply]

/-- An endomorphism `f : Module.End k V` is fixed by `projectiveConjEnd ρ g` for all `g : G` if
and only if `f` is a `ρ`-equivariant intertwiner (`IsProjectiveIntertwining ρ ρ f`). -/
theorem forall_projectiveConjEnd_eq_self_iff {ρ : G → V ≃ₗ[k] V} {f : Module.End k V} :
    (∀ g : G, projectiveConjEnd ρ g f = f) ↔ IsProjectiveIntertwining ρ ρ f := by
  rw [isProjectiveIntertwining_iff]
  exact forall_congr' fun _ ↦ projectiveConjEnd_eq_self_iff

/-- The global fixed-point set of `projectiveConjEnd ρ` on `Module.End k V` coincides with the
carrier of `projectiveIntertwiningEndSubalgebra ρ`. -/
theorem setOf_forall_projectiveConjEnd_eq_self (ρ : G → V ≃ₗ[k] V) :
    {f : Module.End k V | ∀ g : G, projectiveConjEnd ρ g f = f} =
      (projectiveIntertwiningEndSubalgebra ρ : Set (Module.End k V)) := by
  ext f
  simp only [Set.mem_ofPred, SetLike.mem_coe, mem_projectiveIntertwiningEndSubalgebra,
    forall_projectiveConjEnd_eq_self_iff]

end ConjEndBasic

section ConjEndMonoid

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- For a projective representation `ρ`, conjugation at `1 : G` is the identity automorphism of
`Module.End k V`. -/
theorem IsProjectiveRep.projectiveConjEnd_one (hρ : IsProjectiveRep ρ α) :
    projectiveConjEnd ρ 1 = AlgEquiv.refl := by
  ext f v; simp [hρ.map_one, LinearEquiv.one_eq_refl]

/-- **Factor-set cancellation on endomorphisms**: iterating `projectiveConjEnd ρ x` after
`projectiveConjEnd ρ g` cancels `α x g` against `(α x g)⁻¹`, giving
`projectiveConjEnd ρ (x * g)`. -/
theorem IsProjectiveRep.projectiveConjEnd_mul_apply (hρ : IsProjectiveRep ρ α) (x g : G)
    (f : Module.End k V) :
    projectiveConjEnd ρ x (projectiveConjEnd ρ g f) = projectiveConjEnd ρ (x * g) f := by
  ext v
  have hsymm : (ρ (x * g)).symm v = (α x g : k) • (ρ g).symm ((ρ x).symm v) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, ← hρ.mul_apply]; simp
  have hsymm' : (ρ g).symm ((ρ x).symm v) = (((α x g)⁻¹ : kˣ) : k) • (ρ (x * g)).symm v := by
    rw [hsymm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [projectiveConjEnd_apply, projectiveConjEnd_apply, hsymm', map_smul, map_smul, map_smul,
    hρ.mul_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
    projectiveConjEnd_apply]

/-- Multiplicativity of `projectiveConjEnd ρ` in the automorphism group of `Module.End k V`. -/
theorem IsProjectiveRep.projectiveConjEnd_mul (hρ : IsProjectiveRep ρ α) (x g : G) :
    projectiveConjEnd ρ (x * g) = projectiveConjEnd ρ x * projectiveConjEnd ρ g :=
  AlgEquiv.ext fun f ↦ (hρ.projectiveConjEnd_mul_apply x g f).symm

/-- Untwisted homomorphism `G →* (Module.End k V ≃ₐ[k] Module.End k V)` induced by conjugation
under a projective representation `ρ`. -/
def IsProjectiveRep.projectiveConjEndHom (hρ : IsProjectiveRep ρ α) :
    G →* (Module.End k V ≃ₐ[k] Module.End k V) where
  toFun := projectiveConjEnd ρ
  map_one' := hρ.projectiveConjEnd_one
  map_mul' := hρ.projectiveConjEnd_mul

/-- Underlying function of `IsProjectiveRep.projectiveConjEndHom`. -/
theorem IsProjectiveRep.projectiveConjEndHom_def (hρ : IsProjectiveRep ρ α) :
    ⇑hρ.projectiveConjEndHom = projectiveConjEnd ρ := (rfl)

/-- Evaluation of `IsProjectiveRep.projectiveConjEndHom` at `g : G`. -/
@[simp, grind =] theorem IsProjectiveRep.projectiveConjEndHom_apply (hρ : IsProjectiveRep ρ α)
    (g : G) : hρ.projectiveConjEndHom g = projectiveConjEnd ρ g := (rfl)

end ConjEndMonoid

section ConjEndGroup

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Over a group `G`, `projectiveConjEnd ρ g⁻¹` is the inverse algebra automorphism
`(projectiveConjEnd ρ g).symm`. -/
theorem IsProjectiveRep.projectiveConjEnd_inv (hρ : IsProjectiveRep ρ α) (g : G) :
    projectiveConjEnd ρ g⁻¹ = (projectiveConjEnd ρ g).symm :=
  hρ.projectiveConjEndHom.map_inv g

end ConjEndGroup

/-! ### 2. Twisted Reynolds Averaging -/

section ReynoldsDefs

variable {k G V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- **Twisted Reynolds averaging operator** sending `f : Module.End k V` to
`((hu.unit⁻¹ : kˣ) : k) • ∑ᶠ g : G, projectiveConjEnd ρ g f` when `hu : IsUnit (Nat.card G : k)`. -/
noncomputable def twistedReynolds (ρ : G → V ≃ₗ[k] V) (hu : IsUnit (Nat.card G : k))
    (f : Module.End k V) : Module.End k V :=
  ((hu.unit⁻¹ : kˣ) : k) • ∑ᶠ g : G, projectiveConjEnd ρ g f

/-- Definitional unfolding of `twistedReynolds`. -/
theorem twistedReynolds_def (ρ : G → V ≃ₗ[k] V) (hu : IsUnit (Nat.card G : k))
    (f : Module.End k V) :
    twistedReynolds ρ hu f = ((hu.unit⁻¹ : kˣ) : k) • ∑ᶠ g : G, projectiveConjEnd ρ g f := (rfl)

/-- Finite-sum presentation of `twistedReynolds` under `[Fintype G]`. -/
theorem twistedReynolds_fintype [Fintype G] (ρ : G → V ≃ₗ[k] V) (hu : IsUnit (Nat.card G : k))
    (f : Module.End k V) :
    twistedReynolds ρ hu f = ((hu.unit⁻¹ : kˣ) : k) • ∑ g : G, projectiveConjEnd ρ g f := by
  rw [twistedReynolds_def, finsum_eq_sum_of_fintype]

/-- Pointwise evaluation of `twistedReynolds` under `[Fintype G]`. -/
@[simp, grind =] theorem twistedReynolds_apply_fintype [Fintype G] (ρ : G → V ≃ₗ[k] V)
    (hu : IsUnit (Nat.card G : k)) (f : Module.End k V) (v : V) :
    twistedReynolds ρ hu f v =
      ((hu.unit⁻¹ : kˣ) : k) • ∑ g : G, ρ g (f ((ρ g).symm v)) := by
  rw [twistedReynolds_fintype, LinearMap.smul_apply, LinearMap.sum_apply]; rfl

/-- If `W` is `ρ`-invariant and contains `LinearMap.range f`, then `W` also contains
`LinearMap.range (twistedReynolds ρ hu f)`. -/
theorem range_twistedReynolds_le {ρ : G → V ≃ₗ[k] V} {hu : IsUnit (Nat.card G : k)}
    {f : Module.End k V} {W : Submodule k V} (hW : IsProjectiveSubmodule ρ W)
    (hf : LinearMap.range f ≤ W) :
    LinearMap.range (twistedReynolds ρ hu f) ≤ W := by
  rintro _ ⟨v, rfl⟩
  rw [twistedReynolds_def, LinearMap.smul_apply]
  refine W.smul_mem _ ?_
  exact finsum_induction (p := fun h : Module.End k V ↦ ∀ x : V, h x ∈ W)
    (fun _ ↦ W.zero_mem)
    (fun _ _ hh₁ hh₂ x ↦ W.add_mem (hh₁ x) (hh₂ x))
    (fun g x ↦ isProjectiveSubmodule_iff.mp hW g (f ((ρ g).symm x)) (hf ⟨(ρ g).symm x, rfl⟩)) v

/-- On a finite index type `G`, `twistedReynolds` fixes every `ρ`-intertwining endomorphism `f`. -/
theorem twistedReynolds_eq_self_of_intertwining [Finite G] {ρ : G → V ≃ₗ[k] V}
    {hu : IsUnit (Nat.card G : k)} {f : Module.End k V} (hf : IsProjectiveIntertwining ρ ρ f) :
    twistedReynolds ρ hu f = f := by
  let _ := Fintype.ofFinite G
  have hfix : ∀ g : G, projectiveConjEnd ρ g f = f :=
    forall_projectiveConjEnd_eq_self_iff.mpr hf
  rw [twistedReynolds_fintype, Finset.sum_congr rfl fun g _ ↦ hfix g, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    hu.val_inv_mul, one_smul]

end ReynoldsDefs

section ReynoldsGroup

variable {k G V : Type*} [CommSemiring k] [Group G] [Finite G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Equivariance of twisted Reynolds averaging**: for a projective representation `ρ` of a finite
group `G` with `hu : IsUnit (Nat.card G : k)`, `twistedReynolds ρ hu f` intertwines `ρ` with
itself. -/
theorem IsProjectiveRep.isProjectiveIntertwining_twistedReynolds (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) (f : Module.End k V) :
    IsProjectiveIntertwining ρ ρ (twistedReynolds ρ hu f) := by
  let _ := Fintype.ofFinite G
  refine forall_projectiveConjEnd_eq_self_iff.mp fun x ↦ ?_
  rw [twistedReynolds_fintype, map_smul, map_sum]
  congr 1
  exact Fintype.sum_bijective (x * ·) (Group.mulLeft_bijective x) _ _ fun g ↦
    hρ.projectiveConjEnd_mul_apply x g f

/-- The averaged endomorphism `twistedReynolds ρ hu f` belongs to
`projectiveIntertwiningEndSubalgebra ρ`. -/
theorem IsProjectiveRep.twistedReynolds_mem_endSubalgebra (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) (f : Module.End k V) :
    twistedReynolds ρ hu f ∈ projectiveIntertwiningEndSubalgebra ρ :=
  mem_projectiveIntertwiningEndSubalgebra.mpr (hρ.isProjectiveIntertwining_twistedReynolds hu f)

/-- Idempotence of the operator `twistedReynolds ρ hu` on `Module.End k V`. -/
theorem IsProjectiveRep.twistedReynolds_twistedReynolds (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) (f : Module.End k V) :
    twistedReynolds ρ hu (twistedReynolds ρ hu f) = twistedReynolds ρ hu f :=
  twistedReynolds_eq_self_of_intertwining (hρ.isProjectiveIntertwining_twistedReynolds hu f)

/-- If `W` is a `ρ`-invariant submodule on which `f` acts as the identity, then
`twistedReynolds ρ hu f` also fixes every element of `W`. -/
theorem IsProjectiveRep.twistedReynolds_apply_of_mem (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) {f : Module.End k V} {W : Submodule k V}
    (hW : IsProjectiveSubmodule ρ W) (hf : ∀ w ∈ W, f w = w) :
    ∀ w ∈ W, twistedReynolds ρ hu f w = w := by
  let _ := Fintype.ofFinite G
  intro w hw
  have hterm : ∀ g : G, ρ g (f ((ρ g).symm w)) = w := fun g ↦ by
    rw [hf _ (hW.symm_mem hρ g hw), LinearEquiv.apply_symm_apply]
  rw [twistedReynolds_apply_fintype, Finset.sum_congr rfl fun g _ ↦ hterm g, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    hu.val_inv_mul, one_smul]

/-- If `W` is `ρ`-invariant, `LinearMap.range f ≤ W`, and `f` fixes `W` pointwise, then
`LinearMap.range (twistedReynolds ρ hu f) = W`. -/
theorem IsProjectiveRep.range_twistedReynolds_eq (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) {f : Module.End k V} {W : Submodule k V}
    (hW : IsProjectiveSubmodule ρ W) (hrange : LinearMap.range f ≤ W) (hf : ∀ w ∈ W, f w = w) :
    LinearMap.range (twistedReynolds ρ hu f) = W :=
  le_antisymm (range_twistedReynolds_le hW hrange) fun w hw ↦
    ⟨w, hρ.twistedReynolds_apply_of_mem hu hW hf w hw⟩

/-- Self-composition idempotence of `twistedReynolds ρ hu f` when `f` maps `V` into a `ρ`-invariant
submodule `W` and fixes `W` pointwise. -/
theorem IsProjectiveRep.twistedReynolds_comp_self (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) {f : Module.End k V} {W : Submodule k V}
    (hW : IsProjectiveSubmodule ρ W) (hrange : LinearMap.range f ≤ W) (hf : ∀ w ∈ W, f w = w) :
    (twistedReynolds ρ hu f).comp (twistedReynolds ρ hu f) = twistedReynolds ρ hu f :=
  LinearMap.ext fun v ↦
    hρ.twistedReynolds_apply_of_mem hu hW hf _ (range_twistedReynolds_le hW hrange ⟨v, rfl⟩)

/-- Ring-theoretic idempotence (`IsIdempotentElem`) of `twistedReynolds ρ hu f` in `Module.End k V`
when `f` maps `V` into a `ρ`-invariant submodule `W` and fixes `W` pointwise. -/
theorem IsProjectiveRep.isIdempotentElem_twistedReynolds (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) {f : Module.End k V} {W : Submodule k V}
    (hW : IsProjectiveSubmodule ρ W) (hrange : LinearMap.range f ≤ W) (hf : ∀ w ∈ W, f w = w) :
    IsIdempotentElem (twistedReynolds ρ hu f) :=
  hρ.twistedReynolds_comp_self hu hW hrange hf

end ReynoldsGroup

/-! ### 3. Relative and Absolute Twisted Maschke Theorem -/

section TwistedAlgebraRing

namespace TwistedMonoidAlgebra

/-- Unital associative ring structure on `twistedMonoidAlgebra k G α` over a commutative ring `k`,
inherited from `Subalgebra.toRing` inside `Module.End k (G →₀ k)`. -/
noncomputable instance instRing {k G : Type*} [CommRing k] [Monoid G]
    (α : G → G → kˣ) [IsFactorSet α] : Ring (twistedMonoidAlgebra k G α) :=
  Subalgebra.toRing (R := k) (A := Module.End k (G →₀ k)) (twistedMonoidAlgebra k G α)

end TwistedMonoidAlgebra

end TwistedAlgebraRing

section SubmoduleLatticeCompl

/-- Two `ρ`-invariant submodules are complementary in
`{W : Submodule k V // IsProjectiveSubmodule ρ W}` if and only if their underlying `k`-submodules
are complementary in `V`. -/
@[simp, grind =] theorem IsProjectiveSubmodule.isCompl_iff {k G V : Type*} [Semiring k]
    [AddCommMonoid V] [Module k V] {ρ : G → V ≃ₗ[k] V}
    {W₁ W₂ : {W : Submodule k V // IsProjectiveSubmodule ρ W}} :
    IsCompl W₁ W₂ ↔ IsCompl W₁.val W₂.val := by
  rw [_root_.isCompl_iff, _root_.isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff,
    codisjoint_iff, ← Subtype.coe_inj, ← Subtype.coe_inj, coe_inf, coe_bot, coe_sup, coe_top]

/-- For any projective representation `ρ` of a monoid `G` over a commutative ring `k`, `V` equipped
with `hρ.toTwistedModule` is a semisimple `twistedMonoidAlgebra k G α`-module if and only if the
lattice of `ρ`-invariant `k`-submodules of `V` is complemented. -/
theorem IsProjectiveRep.isSemisimpleModule_toTwistedModule_iff {k G V : Type*} [CommRing k]
    [Monoid G] [AddCommGroup V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) :
    let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
    IsSemisimpleModule (twistedMonoidAlgebra k G α) V ↔
      ComplementedLattice {W : Submodule k V // IsProjectiveSubmodule ρ W} :=
  let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
  (isSemisimpleModule_iff (twistedMonoidAlgebra k G α) V).trans
    hρ.twistedSubmoduleOrderIso.complementedLattice_iff

end SubmoduleLatticeCompl

section MaschkeEquiv

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Bundled `ProjectiveLinearEquiv` decomposing `ρ` as the direct-sum product of
`projectiveSubrep hρ hW` and `projectiveSubrep hρ hU` along complementary `ρ`-invariant submodules
`W` and `U` (`IsCompl W U`). -/
noncomputable def projectiveMaschkeEquiv (hρ : IsProjectiveRep ρ α)
    {W U : Submodule k V} (hW : IsProjectiveSubmodule ρ W) (hU : IsProjectiveSubmodule ρ U)
    (hCompl : IsCompl W U) :
    ProjectiveLinearEquiv
      (fun g ↦ LinearEquiv.prodCongr (projectiveSubrep hρ hW g) (projectiveSubrep hρ hU g))
      ρ where
  toLinearEquiv := Submodule.prodEquivOfIsCompl W U hCompl
  map_apply' g x := by
    change (projectiveSubrep hρ hW g x.1 : V) + (projectiveSubrep hρ hU g x.2 : V) =
      ρ g ((x.1 : V) + (x.2 : V))
    rw [coe_projectiveSubrep_apply, coe_projectiveSubrep_apply, map_add]

/-- Underlying `LinearEquiv` of `projectiveMaschkeEquiv`. -/
theorem projectiveMaschkeEquiv_def (hρ : IsProjectiveRep ρ α)
    {W U : Submodule k V} (hW : IsProjectiveSubmodule ρ W) (hU : IsProjectiveSubmodule ρ U)
    (hCompl : IsCompl W U) :
    (projectiveMaschkeEquiv hρ hW hU hCompl).toLinearEquiv =
      Submodule.prodEquivOfIsCompl W U hCompl := (rfl)

/-- Evaluation of `projectiveMaschkeEquiv` on `(w, u) : W × U`. -/
@[simp, grind =] theorem projectiveMaschkeEquiv_apply (hρ : IsProjectiveRep ρ α)
    {W U : Submodule k V} (hW : IsProjectiveSubmodule ρ W) (hU : IsProjectiveSubmodule ρ U)
    (hCompl : IsCompl W U) (x : W × U) :
    projectiveMaschkeEquiv hρ hW hU hCompl x = (x.1 : V) + (x.2 : V) := (rfl)

/-- Inverse of `projectiveMaschkeEquiv` evaluated on an element of the first summand `W`. -/
@[simp, grind =] theorem projectiveMaschkeEquiv_symm_apply_left (hρ : IsProjectiveRep ρ α)
    {W U : Submodule k V} (hW : IsProjectiveSubmodule ρ W) (hU : IsProjectiveSubmodule ρ U)
    (hCompl : IsCompl W U) (w : W) :
    (projectiveMaschkeEquiv hρ hW hU hCompl).symm (w : V) = (w, 0) := by
  rw [← ProjectiveLinearEquiv.coe_toLinearEquiv, ProjectiveLinearEquiv.toLinearEquiv_symm,
    projectiveMaschkeEquiv_def, Submodule.prodEquivOfIsCompl_symm_apply_left]

/-- Inverse of `projectiveMaschkeEquiv` evaluated on an element of the second summand `U`. -/
@[simp, grind =] theorem projectiveMaschkeEquiv_symm_apply_right (hρ : IsProjectiveRep ρ α)
    {W U : Submodule k V} (hW : IsProjectiveSubmodule ρ W) (hU : IsProjectiveSubmodule ρ U)
    (hCompl : IsCompl W U) (u : U) :
    (projectiveMaschkeEquiv hρ hW hU hCompl).symm (u : V) = (0, u) := by
  rw [← ProjectiveLinearEquiv.coe_toLinearEquiv, ProjectiveLinearEquiv.toLinearEquiv_symm,
    projectiveMaschkeEquiv_def, Submodule.prodEquivOfIsCompl_symm_apply_right]

/-- Complementary `ρ`-invariant submodules exhibit `ρ` as linearly projectively equivalent to the
binary product of the induced subrepresentations. -/
theorem IsProjectiveRep.isLinearlyProjectiveEquiv_of_isCompl (hρ : IsProjectiveRep ρ α)
    {W U : Submodule k V} (hW : IsProjectiveSubmodule ρ W) (hU : IsProjectiveSubmodule ρ U)
    (hCompl : IsCompl W U) :
    IsLinearlyProjectiveEquiv
      (fun g ↦ LinearEquiv.prodCongr (projectiveSubrep hρ hW g) (projectiveSubrep hρ hU g))
      ρ :=
  isLinearlyProjectiveEquiv_iff.mpr ⟨projectiveMaschkeEquiv hρ hW hU hCompl⟩

end MaschkeEquiv

section RelativeMaschke

variable {k G V : Type*} [CommRing k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Relative Twisted Maschke Theorem**: for a finite group `G` and commutative ring `k` in which
`hu : IsUnit (Nat.card G : k)`, a `ρ`-invariant submodule `W` of `V` admits a `ρ`-invariant
direct-sum complement `U` if and only if `W` admits a `k`-linear direct-sum complement `U₀`. -/
theorem IsProjectiveRep.exists_isProjectiveSubmodule_isCompl_iff (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) {W : Submodule k V} (hW : IsProjectiveSubmodule ρ W) :
    (∃ U : Submodule k V, IsProjectiveSubmodule ρ U ∧ IsCompl W U) ↔
      ∃ U₀ : Submodule k V, IsCompl W U₀ := by
  refine ⟨fun ⟨U, _, hCompl⟩ ↦ ⟨U, hCompl⟩, fun ⟨U₀, hCompl₀⟩ ↦ ?_⟩
  let π : Module.End k V := W.projection U₀ hCompl₀
  have hrange : LinearMap.range π ≤ W := by
    rintro _ ⟨v, rfl⟩; exact (W.projectionOnto U₀ hCompl₀ v).property
  have hfix : ∀ w ∈ W, π w = w := fun w hw ↦ by
    change (W.projectionOnto U₀ hCompl₀ w : V) = w
    rw [Submodule.projectionOnto_apply_of_mem_left hCompl₀ hw]
  let q : Module.End k V := twistedReynolds ρ hu π
  have hq_int : IsProjectiveIntertwining ρ ρ q := hρ.isProjectiveIntertwining_twistedReynolds hu π
  have hq_range : LinearMap.range q ≤ W := range_twistedReynolds_le hW hrange
  have hq_fix : ∀ w ∈ W, q w = w := hρ.twistedReynolds_apply_of_mem hu hW hfix
  have hq_idem : q.comp q = q := hρ.twistedReynolds_comp_self hu hW hrange hfix
  refine ⟨LinearMap.ker q, hq_int.ker, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hxW, hxq⟩
    change q x = 0 at hxq
    rw [Submodule.mem_bot, ← hq_fix x hxW, hxq]
  · rw [codisjoint_iff_le_sup]
    intro v _
    refine Submodule.mem_sup.mpr ⟨q v, hq_range ⟨v, rfl⟩, v - q v, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hq_idem, sub_self]

/-- Relative twisted Maschke splitting witness bundling both the `ρ`-invariant complement `U` and
the `ProjectiveLinearEquiv` direct-sum decomposition. -/
theorem IsProjectiveRep.exists_isProjectiveSubmodule_isCompl_of_isCompl (hρ : IsProjectiveRep ρ α)
    (hu : IsUnit (Nat.card G : k)) {W U₀ : Submodule k V} (hW : IsProjectiveSubmodule ρ W)
    (hCompl₀ : IsCompl W U₀) :
    ∃ (U : Submodule k V) (hU : IsProjectiveSubmodule ρ U),
      IsCompl W U ∧
        IsLinearlyProjectiveEquiv
          (fun g ↦ LinearEquiv.prodCongr (projectiveSubrep hρ hW g) (projectiveSubrep hρ hU g))
          ρ := by
  obtain ⟨U, hU, hCompl⟩ :=
    (hρ.exists_isProjectiveSubmodule_isCompl_iff hu hW).mpr ⟨U₀, hCompl₀⟩
  exact ⟨U, hU, hCompl, hρ.isLinearlyProjectiveEquiv_of_isCompl hW hU hCompl⟩

end RelativeMaschke

section IdealOrderIso

namespace TwistedMonoidAlgebra

variable (k G : Type*) [CommSemiring k] [Group G] (α : G → G → kˣ) [IsFactorSet α]

/-- Carrier-preserving order isomorphism between left ideals of `twistedMonoidAlgebra k G α` and
`k`-submodules invariant under the regular left-multiplication projective lift
`projectiveRepOfAlgHom (Algebra.lmul k (twistedMonoidAlgebra k G α))`. -/
noncomputable def idealOrderIso :
    Ideal (twistedMonoidAlgebra k G α) ≃o
      {W : Submodule k (twistedMonoidAlgebra k G α) //
        IsProjectiveSubmodule
          (projectiveRepOfAlgHom (Algebra.lmul k (twistedMonoidAlgebra k G α))) W} where
  toFun I := ⟨I.restrictScalars k, isProjectiveSubmodule_iff.mpr fun g x hx ↦ by
    simpa [projectiveRepOfAlgHom_apply] using I.smul_mem (of g) hx⟩
  invFun W :=
    { toAddSubmonoid := W.val.toAddSubmonoid
      smul_mem' a x hx := by
        have hmem := (isProjectiveRep_projectiveRepOfAlgHom
          (Algebra.lmul k (twistedMonoidAlgebra k G α))).forall_toAlgHom_mem_iff.mpr W.property a
              x hx
        simpa [toAlgHom_projectiveRepOfAlgHom, smul_eq_mul] using hmem }
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := Subtype.ext (SetLike.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := Iff.rfl

/-- Membership in `TwistedMonoidAlgebra.idealOrderIso k G α I` coincides with membership in `I`. -/
@[simp] theorem mem_idealOrderIso_apply
    (I : Ideal (twistedMonoidAlgebra k G α)) (x : twistedMonoidAlgebra k G α) :
    x ∈ (idealOrderIso k G α I : Submodule k (twistedMonoidAlgebra k G α)) ↔
      x ∈ I := Iff.rfl

/-- Carrier set of `TwistedMonoidAlgebra.idealOrderIso k G α I`. -/
@[simp] theorem coe_idealOrderIso_apply
    (I : Ideal (twistedMonoidAlgebra k G α)) :
    ((idealOrderIso k G α I :
      Submodule k (twistedMonoidAlgebra k G α)) : Set (twistedMonoidAlgebra k G α)) =
      (I : Set (twistedMonoidAlgebra k G α)) := (rfl)

/-- Membership in `(TwistedMonoidAlgebra.idealOrderIso k G α).symm W` coincides with membership in
`W`. -/
@[simp] theorem mem_idealOrderIso_symm_apply
    (W : {W : Submodule k (twistedMonoidAlgebra k G α) //
      IsProjectiveSubmodule
        (projectiveRepOfAlgHom (Algebra.lmul k (twistedMonoidAlgebra k G α))) W})
    (x : twistedMonoidAlgebra k G α) :
    x ∈ (idealOrderIso k G α).symm W ↔
      x ∈ (W : Submodule k (twistedMonoidAlgebra k G α)) := Iff.rfl

/-- Carrier set of `(TwistedMonoidAlgebra.idealOrderIso k G α).symm W`. -/
@[simp] theorem coe_idealOrderIso_symm_apply
    (W : {W : Submodule k (twistedMonoidAlgebra k G α) //
      IsProjectiveSubmodule
        (projectiveRepOfAlgHom (Algebra.lmul k (twistedMonoidAlgebra k G α))) W}) :
    ((idealOrderIso k G α).symm W : Set (twistedMonoidAlgebra k G α)) =
      ((W : Submodule k (twistedMonoidAlgebra k G α)) : Set (twistedMonoidAlgebra k G α)) := (rfl)

end TwistedMonoidAlgebra

end IdealOrderIso

section SemisimpleCharacterization

namespace TwistedMonoidAlgebra

variable {k G : Type*} [CommRing k] [Group G] {α : G → G → kˣ} [IsFactorSet α]

/-- `twistedMonoidAlgebra k G α` is a semisimple ring if and only if the lattice of `k`-submodules
invariant under left multiplication by basis elements is complemented. -/
theorem isSemisimpleRing_iff :
    IsSemisimpleRing (twistedMonoidAlgebra k G α) ↔
      ComplementedLattice {W : Submodule k (twistedMonoidAlgebra k G α) //
        IsProjectiveSubmodule
          (projectiveRepOfAlgHom (Algebra.lmul k (twistedMonoidAlgebra k G α))) W} :=
  (isSemisimpleModule_iff (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)).trans
    (idealOrderIso k G α).complementedLattice_iff

end TwistedMonoidAlgebra

end SemisimpleCharacterization

section FieldMaschke

variable {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- **Twisted Maschke Theorem over fields** (`(Nat.card G : k) ≠ 0`): every `ρ`-invariant
`k`-subspace `W` of `V` admits a `ρ`-invariant direct-sum complement `U`. -/
theorem IsProjectiveRep.exists_isProjectiveSubmodule_isCompl (hρ : IsProjectiveRep ρ α)
    (hcard : (Nat.card G : k) ≠ 0) {W : Submodule k V} (hW : IsProjectiveSubmodule ρ W) :
    ∃ U : Submodule k V, IsProjectiveSubmodule ρ U ∧ IsCompl W U :=
  (hρ.exists_isProjectiveSubmodule_isCompl_iff (IsUnit.mk0 _ hcard) hW).mpr W.exists_isCompl

/-- **Twisted Maschke Theorem over fields** (`¬ (ringChar k ∣ Nat.card G)`): every `ρ`-invariant
`k`-subspace `W` of `V` admits a `ρ`-invariant direct-sum complement `U`. -/
theorem IsProjectiveRep.exists_isProjectiveSubmodule_isCompl_of_not_ringChar_dvd
    (hρ : IsProjectiveRep ρ α) (hchar : ¬ (ringChar k ∣ Nat.card G))
    {W : Submodule k V} (hW : IsProjectiveSubmodule ρ W) :
    ∃ U : Submodule k V, IsProjectiveSubmodule ρ U ∧ IsCompl W U :=
  hρ.exists_isProjectiveSubmodule_isCompl (mt (ringChar.spec k (Nat.card G)).mp hchar) hW

/-- Over a field `k` with `(Nat.card G : k) ≠ 0`, the lattice of `ρ`-invariant `k`-subspaces of `V`
is complemented. -/
theorem IsProjectiveRep.complementedLatticeIsProjectiveSubmodule (hρ : IsProjectiveRep ρ α)
    (hcard : (Nat.card G : k) ≠ 0) :
    ComplementedLattice {W : Submodule k V // IsProjectiveSubmodule ρ W} :=
  ⟨fun ⟨_, hW⟩ ↦
    let ⟨U, hU, hCompl⟩ := hρ.exists_isProjectiveSubmodule_isCompl hcard hW
    ⟨⟨U, hU⟩, IsProjectiveSubmodule.isCompl_iff.mpr hCompl⟩⟩

/-- Over a field `k` with `¬ (ringChar k ∣ Nat.card G)`, the lattice of `ρ`-invariant `k`-subspaces
of `V` is complemented. -/
theorem IsProjectiveRep.complementedLatticeIsProjectiveSubmodule_of_not_ringChar_dvd
    (hρ : IsProjectiveRep ρ α) (hchar : ¬ (ringChar k ∣ Nat.card G)) :
    ComplementedLattice {W : Submodule k V // IsProjectiveSubmodule ρ W} :=
  hρ.complementedLatticeIsProjectiveSubmodule (mt (ringChar.spec k (Nat.card G)).mp hchar)

/-- Over a field `k` with `(Nat.card G : k) ≠ 0`, every projective representation `ρ` makes `V`
(equipped with `hρ.toTwistedModule`) a semisimple `twistedMonoidAlgebra k G α`-module. -/
theorem IsProjectiveRep.isSemisimpleModule_toTwistedModule (hρ : IsProjectiveRep ρ α)
    (hcard : (Nat.card G : k) ≠ 0) :
    let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
    IsSemisimpleModule (twistedMonoidAlgebra k G α) V :=
  hρ.isSemisimpleModule_toTwistedModule_iff.mpr
    (hρ.complementedLatticeIsProjectiveSubmodule hcard)

/-- Over a field `k` with `¬ (ringChar k ∣ Nat.card G)`, every projective representation `ρ` makes
`V` (equipped with `hρ.toTwistedModule`) a semisimple `twistedMonoidAlgebra k G α`-module. -/
theorem IsProjectiveRep.isSemisimpleModule_toTwistedModule_of_not_ringChar_dvd
    (hρ : IsProjectiveRep ρ α) (hchar : ¬ (ringChar k ∣ Nat.card G)) :
    let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
    IsSemisimpleModule (twistedMonoidAlgebra k G α) V :=
  hρ.isSemisimpleModule_toTwistedModule (mt (ringChar.spec k (Nat.card G)).mp hchar)

end FieldMaschke

section FieldTwistedMonoidAlgebra

namespace TwistedMonoidAlgebra

variable {k G : Type*} [Field k] [Group G] [Finite G] (α : G → G → kˣ) [IsFactorSet α]

/-- **Semisimplicity of the twisted group algebra** (`(Nat.card G : k) ≠ 0`): for any finite group
`G`, field `k` with `(Nat.card G : k) ≠ 0`, and normalized factor set `α`, the twisted group
algebra `twistedMonoidAlgebra k G α` is a semisimple ring. -/
theorem isSemisimpleRing (hcard : (Nat.card G : k) ≠ 0) :
    IsSemisimpleRing (twistedMonoidAlgebra k G α) :=
  isSemisimpleRing_iff.mpr <|
    (isProjectiveRep_projectiveRepOfAlgHom
      (Algebra.lmul k (twistedMonoidAlgebra k G α))).complementedLatticeIsProjectiveSubmodule hcard

/-- **Semisimplicity of the twisted group algebra** (`¬ (ringChar k ∣ Nat.card G)`): for any finite
group `G`, field `k` whose characteristic does not divide `|G|`, and normalized factor set `α`,
`twistedMonoidAlgebra k G α` is a semisimple ring. -/
theorem isSemisimpleRing_of_not_ringChar_dvd
    (hchar : ¬ (ringChar k ∣ Nat.card G)) :
    IsSemisimpleRing (twistedMonoidAlgebra k G α) :=
  isSemisimpleRing α (mt (ringChar.spec k (Nat.card G)).mp hchar)

end TwistedMonoidAlgebra

end FieldTwistedMonoidAlgebra

/-! ### 4. Modular Failure of Twisted Maschke Splitting and `[Nontrivial]` Witnesses -/

section ModularFailure

/-- Characteristic-`2` upper-triangular shear projective lift on `ZMod 2 × ZMod 2` indexed by
`g : Multiplicative (ZMod 2)`, sending `(u, v)` to `(u + Multiplicative.toAdd g * v, v)`. -/
def modularShearProjectiveRep (g : Multiplicative (ZMod 2)) :
    (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun p := (p.1 + Multiplicative.toAdd g * p.2, p.2)
  map_add' _ _ := Prod.ext (by dsimp; ring) rfl
  map_smul' _ _ := Prod.ext (by dsimp; ring) rfl
  invFun p := (p.1 - Multiplicative.toAdd g * p.2, p.2)
  left_inv _ := Prod.ext (by dsimp; ring) rfl
  right_inv _ := Prod.ext (by dsimp; ring) rfl

/-- Underlying map of `modularShearProjectiveRep g`. -/
theorem modularShearProjectiveRep_def (g : Multiplicative (ZMod 2)) :
    ⇑(modularShearProjectiveRep g) = fun p ↦ (p.1 + Multiplicative.toAdd g * p.2, p.2) := (rfl)

/-- Pointwise evaluation of `modularShearProjectiveRep g`. -/
@[simp, grind =] theorem modularShearProjectiveRep_apply (g : Multiplicative (ZMod 2))
    (p : ZMod 2 × ZMod 2) :
    modularShearProjectiveRep g p = (p.1 + Multiplicative.toAdd g * p.2, p.2) := (rfl)

/-- Pointwise evaluation of `(modularShearProjectiveRep g).symm`. -/
@[simp, grind =] theorem modularShearProjectiveRep_symm_apply (g : Multiplicative (ZMod 2))
    (p : ZMod 2 × ZMod 2) :
    (modularShearProjectiveRep g).symm p = (p.1 - Multiplicative.toAdd g * p.2, p.2) := (rfl)

/-- At `1 : Multiplicative (ZMod 2)`, `modularShearProjectiveRep` is `LinearEquiv.refl`. -/
@[simp] theorem modularShearProjectiveRep_one :
    modularShearProjectiveRep 1 = LinearEquiv.refl (ZMod 2) (ZMod 2 × ZMod 2) := by
  ext p <;> simp

/-- `modularShearProjectiveRep` is a projective representation of `Multiplicative (ZMod 2)` over
`ZMod 2` with the unique normalized factor set `1`. -/
theorem isProjectiveRep_modularShearProjectiveRep :
    IsProjectiveRep modularShearProjectiveRep
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 2)ˣ) where
  isFactorSet := inferInstance
  map_one := by ext p <;> simp [LinearEquiv.one_eq_refl]
  mul_apply g₁ g₂ p := Prod.ext (by simp [toAdd_mul]; ring) (by simp)

/-- The `1`-dimensional fixed line `𝔽₂ · (1, 0)` inside `ZMod 2 × ZMod 2`. -/
def modularShearFixedLine : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
  Submodule.span (ZMod 2) {(1, 0)}

/-- Definitional unfolding of `modularShearFixedLine`. -/
theorem modularShearFixedLine_def :
    modularShearFixedLine = Submodule.span (ZMod 2) {(1, 0)} := (rfl)

/-- Membership in `modularShearFixedLine` holds iff the second coordinate vanishes. -/
@[simp, grind =] theorem mem_modularShearFixedLine {p : ZMod 2 × ZMod 2} :
    p ∈ modularShearFixedLine ↔ p.2 = 0 := by
  rw [modularShearFixedLine_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hp2 ↦ ⟨p.1, Prod.ext (by simp) hp2.symm⟩⟩
  simpa using (congrArg Prod.snd ha).symm

/-- `modularShearFixedLine` is a nonzero subspace of `ZMod 2 × ZMod 2`. -/
theorem modularShearFixedLine_ne_bot : modularShearFixedLine ≠ ⊥ := by
  intro hbot
  have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈ modularShearFixedLine := by simp
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

/-- `modularShearFixedLine` is a proper subspace of `ZMod 2 × ZMod 2`. -/
theorem modularShearFixedLine_ne_top : modularShearFixedLine ≠ ⊤ := by
  intro htop
  have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ modularShearFixedLine := by
    rw [htop]; exact Submodule.mem_top
  simp at hmem

/-- `modularShearFixedLine` has `ZMod 2`-dimension `1`. -/
theorem finrank_modularShearFixedLine :
    Module.finrank (ZMod 2) modularShearFixedLine = 1 := by
  rw [modularShearFixedLine_def]
  exact finrank_span_singleton fun h ↦ one_ne_zero (congrArg Prod.fst h)

/-- `modularShearFixedLine` is invariant under `modularShearProjectiveRep`. -/
theorem isProjectiveSubmodule_modularShearFixedLine :
    IsProjectiveSubmodule modularShearProjectiveRep modularShearFixedLine := by
  rw [isProjectiveSubmodule_iff]
  intro g p hp
  rw [mem_modularShearFixedLine] at hp ⊢
  exact hp

/-- **Modular failure of twisted Maschke splitting**: the `1`-dimensional invariant subspace
`modularShearFixedLine` admits no `modularShearProjectiveRep`-invariant direct-sum complement in
`ZMod 2 × ZMod 2`. -/
theorem not_exists_isProjectiveSubmodule_isCompl_modularShearFixedLine :
    ¬ ∃ U : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
      IsProjectiveSubmodule modularShearProjectiveRep U ∧ IsCompl modularShearFixedLine U := by
  rintro ⟨U, hU, hCompl⟩
  have htop : ((0 : ZMod 2), (1 : ZMod 2)) ∈ modularShearFixedLine ⊔ U := by
    rw [hCompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp htop
  have hw2 : w.2 = 0 := mem_modularShearFixedLine.mp hw
  have hu2 : u.2 = 1 := by
    have hsnd := congrArg Prod.snd hwu; dsimp at hsnd; rwa [hw2, zero_add] at hsnd
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hdiff : modularShearProjectiveRep σ u - u ∈ U :=
    U.sub_mem (isProjectiveSubmodule_iff.mp hU σ u hu) hu
  have hdiff_eq : modularShearProjectiveRep σ u - u = (1, 0) := by
    rw [modularShearProjectiveRep_apply]
    refine Prod.ext ?_ (sub_self u.2)
    dsimp [σ]; rw [hu2]; ring
  rw [hdiff_eq] at hdiff
  have hbot : ((1 : ZMod 2), (0 : ZMod 2)) ∈ (⊥ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :=
    hCompl.disjoint.le_bot ⟨by simp, hdiff⟩
  rw [Submodule.mem_bot] at hbot
  exact one_ne_zero (congrArg Prod.fst hbot)

/-- **Non-semisimplicity in dividing characteristic**: the twisted group algebra
`twistedMonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) 1` is not a semisimple ring. -/
theorem not_isSemisimpleRing_twistedMonoidAlgebra_zmod_two :
    ¬ IsSemisimpleRing
      (twistedMonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
        (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 2)ˣ)) := by
  intro hss
  let A := twistedMonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
    (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 2)ˣ)
  let _ : IsSemisimpleRing A := hss
  let _ : Module A (ZMod 2 × ZMod 2) := isProjectiveRep_modularShearProjectiveRep.toTwistedModule
  have hmod : IsSemisimpleModule A (ZMod 2 × ZMod 2) := IsSemisimpleRing.isSemisimpleModule
  have _ : ComplementedLattice
      {W : Submodule (ZMod 2) (ZMod 2 × ZMod 2) //
        IsProjectiveSubmodule modularShearProjectiveRep W} :=
    isProjectiveRep_modularShearProjectiveRep.isSemisimpleModule_toTwistedModule_iff.mp hmod
  obtain ⟨⟨U, hU⟩, hCompl⟩ :=
    exists_isCompl (⟨modularShearFixedLine, isProjectiveSubmodule_modularShearFixedLine⟩ :
      {W // IsProjectiveSubmodule modularShearProjectiveRep W})
  exact not_exists_isProjectiveSubmodule_isCompl_modularShearFixedLine
    ⟨U, hU, IsProjectiveSubmodule.isCompl_iff.mp hCompl⟩

/-- Combined `[Nontrivial]` witness exhibiting both positive Maschke splitting / twisted-algebra
semisimplicity on `ℚ × ℚ` when `¬ (ringChar ℚ ∣ Nat.card (Multiplicative (ZMod 2)))` and modular
splitting / semisimplicity failure on `ZMod 2 × ZMod 2` when
`ringChar (ZMod 2) ∣ Nat.card (Multiplicative (ZMod 2))`. -/
theorem exists_nontrivial_projectiveMaschke_split_and_nonsplit :
    (∃ (ρ : Multiplicative (ZMod 2) → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ))) (W : Submodule ℚ (ℚ × ℚ)),
      Nontrivial (ℚ × ℚ) ∧
      ¬ (ringChar ℚ ∣ Nat.card (Multiplicative (ZMod 2))) ∧
      IsProjectiveRep ρ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) ∧
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsProjectiveSubmodule ρ W ∧
      (∃ U : Submodule ℚ (ℚ × ℚ), IsProjectiveSubmodule ρ U ∧ IsCompl W U) ∧
      IsSemisimpleRing
        (twistedMonoidAlgebra ℚ (Multiplicative (ZMod 2))
          (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ))) ∧
    (Nontrivial (ZMod 2 × ZMod 2) ∧
      (ringChar (ZMod 2) ∣ Nat.card (Multiplicative (ZMod 2))) ∧
      IsProjectiveRep modularShearProjectiveRep
        (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 2)ˣ) ∧
      modularShearFixedLine ≠ ⊥ ∧ modularShearFixedLine ≠ ⊤ ∧
      IsProjectiveSubmodule modularShearProjectiveRep modularShearFixedLine ∧
      (∃ U₀ : Submodule (ZMod 2) (ZMod 2 × ZMod 2), IsCompl modularShearFixedLine U₀) ∧
      (¬ ∃ U : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
        IsProjectiveSubmodule modularShearProjectiveRep U ∧ IsCompl modularShearFixedLine U) ∧
      ¬ IsSemisimpleRing
        (twistedMonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
          (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 2)ˣ))) := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hchar_rat : ¬ (ringChar ℚ ∣ Nat.card (Multiplicative (ZMod 2))) := by
    rw [ringChar.eq ℚ 0, hcard, zero_dvd_iff]; exact two_ne_zero
  have hchar_zmod : ringChar (ZMod 2) ∣ Nat.card (Multiplicative (ZMod 2)) := by
    rw [ZMod.ringChar_zmod_n 2, hcard]
  let diag : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)
  have hdiag_ne_bot : diag ≠ ⊥ := by
    intro hbot
    have hmem : ((1 : ℚ), (1 : ℚ)) ∈ diag := by simp [diag]
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)
  have hdiag_ne_top : diag ≠ ⊤ := by
    intro htop
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ diag := by rw [htop]; exact Submodule.mem_top
    simp [diag] at hmem
  have hdiag_inv : IsProjectiveSubmodule swapZModTwoRatProdRep diag :=
    isProjectiveSubmodule_iff.mpr fun g x hx ↦ by
      rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
      · simpa using hx
      · simpa [diag, sub_eq_zero, eq_comm] using hx
  have hsplit_rat :=
    IsProjectiveRep.exists_isProjectiveSubmodule_isCompl_of_not_ringChar_dvd
      isProjectiveRep_swapZModTwoRatProdRep hchar_rat hdiag_inv
  refine ⟨⟨swapZModTwoRatProdRep, diag, inferInstance, hchar_rat,
    isProjectiveRep_swapZModTwoRatProdRep, hdiag_ne_bot, hdiag_ne_top, hdiag_inv, hsplit_rat,
    TwistedMonoidAlgebra.isSemisimpleRing_of_not_ringChar_dvd _ hchar_rat⟩,
    ⟨inferInstance, hchar_zmod, isProjectiveRep_modularShearProjectiveRep,
      modularShearFixedLine_ne_bot, modularShearFixedLine_ne_top,
      isProjectiveSubmodule_modularShearFixedLine, modularShearFixedLine.exists_isCompl,
      not_exists_isProjectiveSubmodule_isCompl_modularShearFixedLine,
      not_isSemisimpleRing_twistedMonoidAlgebra_zmod_two⟩⟩

end ModularFailure

end TauCeti
