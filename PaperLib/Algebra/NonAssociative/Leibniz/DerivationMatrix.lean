module

public import PaperLib.Algebra.NonAssociative.Leibniz.Derivation
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Matrix

/-!
# Derivation Lie Subalgebras, Characteristic-Submodule Invariance, and Matrix Representations

This module realizes the derivation Lie algebra `LeftLeibnizAlgebra.derivationLieAlgebra R L` of a
left Leibniz algebra `L` as a Lie subalgebra of `Module.End R L` under the commutator bracket,
bridges it with `LeftLeibnizDerivation R L` and Mathlib's `LieDerivation`, establishes invariance
of the Leibniz kernel, derived ideal, left center, right center, and two-sided center under
derivations and algebra equivalences, proves conjugation invariance and coordinate-matrix
representations in finite bases, and exhibits a non-abelian derivation algebra witness on
`CyclicLeibniz R` over every nontrivial commutative ring.

## Main declarations

- `LeftLeibnizAlgebra.derivationLieAlgebra`: the Lie subalgebra of `Module.End R L` consisting of
  `R`-linear derivations of `L`, with `mem_derivationLieAlgebra`, `derivationLieAlgebra.leibniz`,
  `derivationLieAlgebra.ext`, `derivationLieAlgebra.coe_bracket_apply`, and
  `derivationLieAlgebra.mem_of_basis`.
- `LeftLeibnizAlgebra.adLeft`, `LeftLeibnizDerivation.equivDerivationLieAlgebra`: left adjoint
  homomorphism into `derivationLieAlgebra R L` and canonical Lie algebra isomorphism from
  `LeftLeibnizDerivation R L`.
- `LeftLeibnizAlgebra.derivationLieAlgebra.map_leibnizKernel_le`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.map_derivedIdeal_le`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.map_leftCenter_le`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.map_rightCenter_le`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.map_center_le`: invariance of `leibnizKernel`,
  `derivedIdeal`, `leftCenter`, `rightCenter`, and `center` under every derivation.
- `LeibnizEquiv.map_leibnizKernel`, `LeibnizEquiv.map_derivedIdeal`,
  `LeibnizEquiv.map_leftCenter`, `LeibnizEquiv.map_rightCenter`, `LeibnizEquiv.map_center`,
  `LeibnizEquiv.finrank_leibnizKernel_eq`, `LeibnizEquiv.finrank_derivedIdeal_eq`,
  `LeibnizEquiv.finrank_leftCenter_eq`, `LeibnizEquiv.finrank_rightCenter_eq`,
  `LeibnizEquiv.finrank_center_eq`: transport of characteristic ideals and submodules along
  `LeibnizEquiv`.
- `LeftLeibnizAlgebra.derivationLieAlgebra.congr`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.toMatrixHom`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.equivRangeToMatrixHom`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.range_toMatrixHom_eq_of_equiv`,
  `LeftLeibnizAlgebra.derivationLieAlgebra.mem_range_toMatrixHom_iff`,
  `LeftLeibnizAlgebra.derivationLieAlgebraEquivLieDerivation`: isomorphism transport, basis-matrix
  representation, and bridge to `LieDerivation`.
- `CyclicLeibniz.gradingDeriv`, `CyclicLeibniz.shiftDeriv`,
  `CyclicLeibniz.not_isLieAbelian_derivationLieAlgebra`: explicit witness over every nontrivial
  commutative ring showing `derivationLieAlgebra R (CyclicLeibniz R)` is non-abelian.

## References

* Leonid A. Kurdachenko, Oleksandr O. Pypka, Mykola M. Semko, *Derivation Algebras of
  Three-Dimensional Leibniz Algebras: A Complete Description*, arXiv:2609.24323 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace LeftLeibnizAlgebra

/-! ### Derivations of left Leibniz algebras as a Lie subalgebra -/

section DerivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The Lie algebra `Der_R(L)` of `R`-linear derivations of a left Leibniz algebra `L`, realized as
a Lie subalgebra of `Module.End R L` under the commutator bracket. -/
def derivationLieAlgebra : LieSubalgebra R (Module.End R L) where
  carrier := {D | ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆}
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, LeftLeibnizRing.add_lie,
      LeftLeibnizRing.lie_add]
    abel
  zero_mem' x y := by simp
  smul_mem' r _ hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul]
  lie_mem' hD hE x y := by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, hE x y, hD x y, map_add, hD _ y, hD x _, hE _ y, hE x _,
      LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub]
    abel

/-- The left adjoint derivation `x ↦ (y ↦ ⁅x, y⁆)` of a left Leibniz algebra into
`derivationLieAlgebra R L`. -/
def adLeft : LeibnizHom R L (derivationLieAlgebra R L) where
  toLinearMap :=
    { toFun := fun x ↦
        ⟨bracketBil R L x, fun y z ↦ leibniz_lie x y z⟩
      map_add' := fun x y ↦ Subtype.ext <| LinearMap.ext fun z ↦ by simp
      map_smul' := fun r x ↦ Subtype.ext <| LinearMap.ext fun z ↦ by simp }
  map_lie' x y := Subtype.ext <| LinearMap.ext fun z ↦ by
    change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆
    rw [leibniz_lie x y z]
    abel

variable {R L}

/-- An `R`-linear endomorphism `D` belongs to `derivationLieAlgebra R L` iff it satisfies the
Leibniz derivation identity `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆` for all `x, y : L`. -/
@[simp] theorem mem_derivationLieAlgebra {D : Module.End R L} :
    D ∈ derivationLieAlgebra R L ↔ ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ :=
  Iff.rfl

/-- Evaluating `adLeft R L x` on `y` equals `⁅x, y⁆`. -/
@[simp] theorem coe_adLeft_apply (x y : L) :
    ((adLeft R L x : derivationLieAlgebra R L) : Module.End R L) y = ⁅x, y⁆ :=
  rfl

namespace derivationLieAlgebra

/-- Every derivation `D : derivationLieAlgebra R L` differentiates brackets. -/
@[simp] theorem leibniz (D : derivationLieAlgebra R L) (x y : L) :
    (D : Module.End R L) ⁅x, y⁆ =
      ⁅(D : Module.End R L) x, y⁆ + ⁅x, (D : Module.End R L) y⁆ :=
  D.property x y

/-- Two derivations of `L` are equal if their underlying endomorphisms agree pointwise on `L`. -/
@[ext] theorem ext {D E : derivationLieAlgebra R L}
    (h : ∀ x : L, (D : Module.End R L) x = (E : Module.End R L) x) : D = E :=
  Subtype.ext (LinearMap.ext h)

/-- Evaluating the Lie bracket `⁅D, E⁆` of two derivations on `x : L` gives
`D (E x) - E (D x)`. -/
@[simp] theorem coe_bracket_apply (D E : derivationLieAlgebra R L) (x : L) :
    ((⁅D, E⁆ : derivationLieAlgebra R L) : Module.End R L) x =
      (D : Module.End R L) ((E : Module.End R L) x) -
        (E : Module.End R L) ((D : Module.End R L) x) :=
  rfl

/-- An `R`-linear endomorphism `D` is a derivation iff it satisfies the derivation identity on
every pair `(b i, b j)` of a basis `b`. -/
theorem mem_of_basis {ι : Type*} (b : Module.Basis ι R L) (D : Module.End R L)
    (h : ∀ i j : ι, D ⁅b i, b j⁆ = ⁅D (b i), b j⁆ + ⁅b i, D (b j)⁆) :
    D ∈ derivationLieAlgebra R L := by
  let lhs : L →ₗ[R] L →ₗ[R] L := (LinearMap.llcomp R L L L D).comp (bracketBil R L)
  let rhs : L →ₗ[R] L →ₗ[R] L :=
    (bracketBil R L).comp D + (bracketBil R L).compl₂ D
  have heq : lhs = rhs := by
    refine b.ext fun i ↦ b.ext fun j ↦ ?_
    simpa [lhs, rhs] using h i j
  rw [mem_derivationLieAlgebra]
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

end derivationLieAlgebra

end DerivationLieAlgebra

/-! ### Invariance of characteristic ideals and central submodules -/

section Invariance

variable {R : Type u} {L : Type v} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

namespace derivationLieAlgebra

/-- Every derivation `D` maps `leibnizKernel R L` into itself. -/
theorem apply_mem_leibnizKernel (D : derivationLieAlgebra R L) {u : L}
    (hu : u ∈ leibnizKernel R L) : (D : Module.End R L) u ∈ leibnizKernel R L := by
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨x, rfl⟩
    rw [leibniz]
    exact lie_add_swap_mem_leibnizKernel ((D : Module.End R L) x) x
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- `Submodule.map (D : Module.End R L) (leibnizKernel R L) ≤ leibnizKernel R L`. -/
theorem map_leibnizKernel_le (D : derivationLieAlgebra R L) :
    Submodule.map (D : Module.End R L) (leibnizKernel R L) ≤ leibnizKernel R L := by
  rintro _ ⟨u, hu, rfl⟩
  exact apply_mem_leibnizKernel D hu

/-- Every derivation `D` maps `(derivedIdeal R L).toSubmodule` into itself. -/
theorem apply_mem_derivedIdeal (D : derivationLieAlgebra R L) {u : L}
    (hu : u ∈ (derivedIdeal R L).toSubmodule) :
    (D : Module.End R L) u ∈ (derivedIdeal R L).toSubmodule := by
  change u ∈ bracketSubmodule R L ⊤ ⊤ at hu
  rw [bracketSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨x, _, y, _, rfl⟩
    rw [leibniz]
    exact Submodule.add_mem _
      (lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top)
      (lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top)
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- `Submodule.map (D : Module.End R L) (derivedIdeal R L).toSubmodule ≤
(derivedIdeal R L).toSubmodule`. -/
theorem map_derivedIdeal_le (D : derivationLieAlgebra R L) :
    Submodule.map (D : Module.End R L) (derivedIdeal R L).toSubmodule ≤
      (derivedIdeal R L).toSubmodule := by
  rintro _ ⟨u, hu, rfl⟩
  exact apply_mem_derivedIdeal D hu

/-- Every derivation `D` stabilizes `(leftCenter R L).toSubmodule`. -/
theorem apply_mem_leftCenter (D : derivationLieAlgebra R L) {z : L}
    (hz : z ∈ (leftCenter R L).toSubmodule) :
    (D : Module.End R L) z ∈ (leftCenter R L).toSubmodule := by
  rw [LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff] at hz ⊢
  intro x
  have hzero : (D : Module.End R L) ⁅z, x⁆ = 0 := by rw [hz x, map_zero]
  rw [leibniz, hz ((D : Module.End R L) x), add_zero] at hzero
  exact hzero

/-- `Submodule.map (D : Module.End R L) (leftCenter R L).toSubmodule ≤
(leftCenter R L).toSubmodule`. -/
theorem map_leftCenter_le (D : derivationLieAlgebra R L) :
    Submodule.map (D : Module.End R L) (leftCenter R L).toSubmodule ≤
      (leftCenter R L).toSubmodule := by
  rintro _ ⟨z, hz, rfl⟩
  exact apply_mem_leftCenter D hz

/-- Every derivation `D` stabilizes `(rightCenter R L).toSubmodule`. -/
theorem apply_mem_rightCenter (D : derivationLieAlgebra R L) {z : L}
    (hz : z ∈ (rightCenter R L).toSubmodule) :
    (D : Module.End R L) z ∈ (rightCenter R L).toSubmodule := by
  rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff] at hz ⊢
  intro x
  have hzero : (D : Module.End R L) ⁅x, z⁆ = 0 := by rw [hz x, map_zero]
  rw [leibniz, hz ((D : Module.End R L) x), zero_add] at hzero
  exact hzero

/-- `Submodule.map (D : Module.End R L) (rightCenter R L).toSubmodule ≤
(rightCenter R L).toSubmodule`. -/
theorem map_rightCenter_le (D : derivationLieAlgebra R L) :
    Submodule.map (D : Module.End R L) (rightCenter R L).toSubmodule ≤
      (rightCenter R L).toSubmodule := by
  rintro _ ⟨z, hz, rfl⟩
  exact apply_mem_rightCenter D hz

/-- Every derivation `D` stabilizes `(center R L).toSubmodule`. -/
theorem apply_mem_center (D : derivationLieAlgebra R L) {z : L}
    (hz : z ∈ (center R L).toSubmodule) :
    (D : Module.End R L) z ∈ (center R L).toSubmodule := by
  rw [LeftLeibnizIdeal.mem_toSubmodule, mem_center_iff] at hz ⊢
  exact ⟨apply_mem_leftCenter D hz.1, apply_mem_rightCenter D hz.2⟩

/-- `Submodule.map (D : Module.End R L) (center R L).toSubmodule ≤
(center R L).toSubmodule`. -/
theorem map_center_le (D : derivationLieAlgebra R L) :
    Submodule.map (D : Module.End R L) (center R L).toSubmodule ≤
      (center R L).toSubmodule := by
  rintro _ ⟨z, hz, rfl⟩
  exact apply_mem_center D hz

end derivationLieAlgebra

end Invariance

end LeftLeibnizAlgebra

namespace LeibnizEquiv

open LeftLeibnizAlgebra

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- A left Leibniz equivalence maps `leibnizKernel R L₁` onto `leibnizKernel R L₂`. -/
@[simp] theorem map_leibnizKernel (e : LeibnizEquiv R L₁ L₂) :
    Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (leibnizKernel R L₁) = leibnizKernel R L₂ := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      LeftLeibnizAlgebra.leibnizKernel_def]
    exact Submodule.subset_span ⟨e x, (e.map_lie x x).symm⟩
  · rw [leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    refine ⟨⁅e.symm y, e.symm y⁆, lie_self_mem_leibnizKernel _, ?_⟩
    simp

/-- A left Leibniz equivalence maps `(derivedIdeal R L₁).toSubmodule` onto
`(derivedIdeal R L₂).toSubmodule`. -/
theorem map_derivedIdeal (e : LeibnizEquiv R L₁ L₂) :
    Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (derivedIdeal R L₁).toSubmodule =
      (derivedIdeal R L₂).toSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    change bracketSubmodule R L₁ ⊤ ⊤ ≤ Submodule.comap (e : L₁ ≃ₗ[R] L₂).toLinearMap
      (derivedIdeal R L₂).toSubmodule
    rw [bracketSubmodule_le_iff]
    intro x _ y _
    change e ⁅x, y⁆ ∈ (derivedIdeal R L₂).toSubmodule
    rw [map_lie]
    exact lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  · change bracketSubmodule R L₂ ⊤ ⊤ ≤ _
    rw [bracketSubmodule_le_iff]
    intro x _ y _
    refine ⟨⁅e.symm x, e.symm y⁆,
      lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top, ?_⟩
    simp

/-- A left Leibniz equivalence maps `(leftCenter R L₁).toSubmodule` onto
`(leftCenter R L₂).toSubmodule`. -/
@[simp] theorem map_leftCenter (e : LeibnizEquiv R L₁ L₂) :
    Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (leftCenter R L₁).toSubmodule =
      (leftCenter R L₂).toSubmodule := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff] at hx ⊢
    intro z
    have hxz : ⁅x, e.symm z⁆ = 0 := hx _
    calc
      ⁅e x, z⁆ = ⁅e x, e (e.symm z)⁆ := by simp
      _ = e ⁅x, e.symm z⁆ := (e.map_lie _ _).symm
      _ = 0 := by rw [hxz, map_zero]
  · intro hy
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff]
    intro x
    apply EquivLike.injective e
    rw [e.map_lie, e.apply_symm_apply, map_zero]
    exact hy (e x)

/-- A left Leibniz equivalence maps `(rightCenter R L₁).toSubmodule` onto
`(rightCenter R L₂).toSubmodule`. -/
@[simp] theorem map_rightCenter (e : LeibnizEquiv R L₁ L₂) :
    Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (rightCenter R L₁).toSubmodule =
      (rightCenter R L₂).toSubmodule := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff] at hx ⊢
    intro z
    have hzx : ⁅e.symm z, x⁆ = 0 := hx _
    calc
      ⁅z, e x⁆ = ⁅e (e.symm z), e x⁆ := by simp
      _ = e ⁅e.symm z, x⁆ := (e.map_lie _ _).symm
      _ = 0 := by rw [hzx, map_zero]
  · intro hy
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [LeftLeibnizSubalgebra.mem_toSubmodule, mem_rightCenter_iff]
    intro x
    apply EquivLike.injective e
    rw [e.map_lie, e.apply_symm_apply, map_zero]
    exact hy (e x)

/-- A left Leibniz equivalence maps `(center R L₁).toSubmodule` onto
`(center R L₂).toSubmodule`. -/
@[simp] theorem map_center (e : LeibnizEquiv R L₁ L₂) :
    Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (center R L₁).toSubmodule =
      (center R L₂).toSubmodule := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_center_iff] at hx ⊢
    have hl : e x ∈ Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (leftCenter R L₁).toSubmodule :=
      ⟨x, hx.1, rfl⟩
    have hr : e x ∈ Submodule.map (e : L₁ ≃ₗ[R] L₂).toLinearMap (rightCenter R L₁).toSubmodule :=
      ⟨x, hx.2, rfl⟩
    rw [e.map_leftCenter] at hl
    rw [e.map_rightCenter] at hr
    exact ⟨hl, hr⟩
  · intro hy
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_center_iff] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_center_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · apply EquivLike.injective e; rw [e.map_lie, e.apply_symm_apply, map_zero]; exact hy.1 (e x)
    · apply EquivLike.injective e; rw [e.map_lie, e.apply_symm_apply, map_zero]; exact hy.2 (e x)

/-- The dimension (`finrank`) of `leibnizKernel` is preserved by any `LeibnizEquiv`. -/
theorem finrank_leibnizKernel_eq (e : LeibnizEquiv R L₁ L₂) :
    Module.finrank R (leibnizKernel R L₁) = Module.finrank R (leibnizKernel R L₂) := by
  rw [← e.map_leibnizKernel]
  exact (LinearEquiv.finrank_map_eq (e : L₁ ≃ₗ[R] L₂) (leibnizKernel R L₁)).symm

/-- The dimension (`finrank`) of `derivedIdeal` is preserved by any `LeibnizEquiv`. -/
theorem finrank_derivedIdeal_eq (e : LeibnizEquiv R L₁ L₂) :
    Module.finrank R (derivedIdeal R L₁) = Module.finrank R (derivedIdeal R L₂) := by
  have h := LinearEquiv.finrank_map_eq (e : L₁ ≃ₗ[R] L₂) (derivedIdeal R L₁).toSubmodule
  rw [e.map_derivedIdeal] at h
  exact h.symm

/-- The dimension (`finrank`) of `leftCenter` is preserved by any `LeibnizEquiv`. -/
theorem finrank_leftCenter_eq (e : LeibnizEquiv R L₁ L₂) :
    Module.finrank R (leftCenter R L₁) = Module.finrank R (leftCenter R L₂) := by
  have h := LinearEquiv.finrank_map_eq (e : L₁ ≃ₗ[R] L₂) (leftCenter R L₁).toSubmodule
  rw [e.map_leftCenter] at h
  exact h.symm

/-- The dimension (`finrank`) of `rightCenter` is preserved by any `LeibnizEquiv`. -/
theorem finrank_rightCenter_eq (e : LeibnizEquiv R L₁ L₂) :
    Module.finrank R (rightCenter R L₁) = Module.finrank R (rightCenter R L₂) := by
  have h := LinearEquiv.finrank_map_eq (e : L₁ ≃ₗ[R] L₂) (rightCenter R L₁).toSubmodule
  rw [e.map_rightCenter] at h
  exact h.symm

/-- The dimension (`finrank`) of `center` is preserved by any `LeibnizEquiv`. -/
theorem finrank_center_eq (e : LeibnizEquiv R L₁ L₂) :
    Module.finrank R (center R L₁) = Module.finrank R (center R L₂) := by
  have h := LinearEquiv.finrank_map_eq (e : L₁ ≃ₗ[R] L₂) (center R L₁).toSubmodule
  rw [e.map_center] at h
  exact h.symm

end LeibnizEquiv

namespace LeftLeibnizDerivation

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Canonical Lie algebra isomorphism between bundled `LeftLeibnizDerivation R L` and the
derivation Lie subalgebra `LeftLeibnizAlgebra.derivationLieAlgebra R L` of `Module.End R L`. -/
def equivDerivationLieAlgebra :
    LeftLeibnizDerivation R L ≃ₗ⁅R⁆ LeftLeibnizAlgebra.derivationLieAlgebra R L where
  toFun D := ⟨D.toLinearMap, D.leibniz'⟩
  invFun D := ⟨(D : Module.End R L), D.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivDerivationLieAlgebra_apply (D : LeftLeibnizDerivation R L) (x : L) :
    (equivDerivationLieAlgebra D : Module.End R L) x = D x :=
  rfl

@[simp] theorem equivDerivationLieAlgebra_symm_apply
    (D : LeftLeibnizAlgebra.derivationLieAlgebra R L) (x : L) :
    (equivDerivationLieAlgebra.symm D) x = (D : Module.End R L) x :=
  rfl

end LeftLeibnizDerivation

namespace LeftLeibnizAlgebra

/-! ### Transport by isomorphism, matrix representations, and Lie bridge -/

section CongrAndMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Conjugating an endomorphism by a `LeibnizEquiv` preserves and reflects membership in
`derivationLieAlgebra`. -/
theorem lieConj_mem_derivationLieAlgebra_iff (e : LeibnizEquiv R L₁ L₂)
    {D : Module.End R L₁} :
    (e : L₁ ≃ₗ[R] L₂).lieConj D ∈ derivationLieAlgebra R L₂ ↔
      D ∈ derivationLieAlgebra R L₁ := by
  rw [mem_derivationLieAlgebra, mem_derivationLieAlgebra]
  refine ⟨fun h x y ↦ EquivLike.injective e ?_, fun h x y ↦ ?_⟩
  · have hxy := h (e x) (e y)
    rw [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply] at hxy
    change e (D (e.symm ⁅e x, e y⁆)) =
      ⁅e (D (e.symm (e x))), e y⁆ + ⁅e x, e (D (e.symm (e y)))⁆ at hxy
    rw [← e.map_lie x y] at hxy
    simp only [LeibnizEquiv.symm_apply_apply] at hxy
    rw [map_add, e.map_lie, e.map_lie]
    exact hxy
  · rw [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply]
    change e (D (e.symm ⁅x, y⁆)) =
      ⁅e (D (e.symm x)), y⁆ + ⁅x, e (D (e.symm y))⁆
    have hxy := congrArg e (h (e.symm x) (e.symm y))
    simpa only [LeibnizEquiv.map_lie, map_add, LeibnizEquiv.apply_symm_apply] using hxy

namespace derivationLieAlgebra

/-- An equivalence of left Leibniz algebras induces a Lie algebra isomorphism of their
derivation Lie algebras via conjugation. -/
def congr (e : LeibnizEquiv R L₁ L₂) :
    derivationLieAlgebra R L₁ ≃ₗ⁅R⁆ derivationLieAlgebra R L₂ :=
  LieEquiv.ofSubalgebras _ _ (e : L₁ ≃ₗ[R] L₂).lieConj <| by
    refine SetLike.ext fun D ↦ ?_
    obtain ⟨D, rfl⟩ := (e : L₁ ≃ₗ[R] L₂).lieConj.surjective D
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, lieConj_mem_derivationLieAlgebra_iff]

/-- Pointwise evaluation of `derivationLieAlgebra.congr e D`. -/
@[simp] theorem congr_apply (e : LeibnizEquiv R L₁ L₂) (D : derivationLieAlgebra R L₁) (x : L₂) :
    (congr e D : Module.End R L₂) x = e ((D : Module.End R L₁) (e.symm x)) := by
  simp only [congr, LieEquiv.ofSubalgebras_apply, LinearEquiv.lieConj_apply,
    LinearEquiv.conj_apply_apply]
  rfl

/-- Pointwise evaluation of `(derivationLieAlgebra.congr e).symm D`. -/
@[simp] theorem congr_symm_apply (e : LeibnizEquiv R L₁ L₂) (D : derivationLieAlgebra R L₂)
    (x : L₁) :
    ((congr e).symm D : Module.End R L₁) x = e.symm ((D : Module.End R L₂) (e x)) := by
  simp only [congr, LieEquiv.ofSubalgebras_symm_apply, LinearEquiv.lieConj_symm,
    LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply]
  rfl

/-- Applying `derivationLieAlgebra.congr` to the identity equivalence gives `LieEquiv.refl`. -/
@[simp] theorem congr_refl :
    congr (LeibnizEquiv.refl : LeibnizEquiv R L L) = LieEquiv.refl := by
  ext D x; simp

section MatrixRep

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Given a finite basis `b` of `L`, `toMatrixHom b` maps each derivation to its column matrix
in `Matrix n n R`, giving an injective homomorphism of Lie algebras. -/
noncomputable def toMatrixHom (b : Module.Basis n R L) :
    derivationLieAlgebra R L →ₗ⁅R⁆ Matrix n n R :=
  (LinearMap.toMatrixAlgEquiv b).toLieEquiv.toLieHom.comp (derivationLieAlgebra R L).incl

/-- The `(i, j)` entry of `toMatrixHom b D` is the `i`-th `b`-coordinate of `D (b j)`. -/
@[simp] theorem toMatrixHom_apply (b : Module.Basis n R L) (D : derivationLieAlgebra R L)
    (i j : n) : toMatrixHom b D i j = b.repr ((D : Module.End R L) (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply b (D : Module.End R L) i j

/-- `toMatrixHom b` is injective. -/
theorem toMatrixHom_injective (b : Module.Basis n R L) : Function.Injective (toMatrixHom b) :=
  (LinearMap.toMatrixAlgEquiv b).toLieEquiv.injective.comp Subtype.coe_injective

/-- Lie algebra isomorphism from `derivationLieAlgebra R L` onto its matrix image
`(toMatrixHom b).range`. -/
noncomputable def equivRangeToMatrixHom (b : Module.Basis n R L) :
    derivationLieAlgebra R L ≃ₗ⁅R⁆ (toMatrixHom b).range :=
  LieEquiv.ofInjective (toMatrixHom b) (toMatrixHom_injective b)

/-- Applying `equivRangeToMatrixHom b` evaluates `toMatrixHom b`. -/
@[simp] theorem coe_equivRangeToMatrixHom_apply (b : Module.Basis n R L)
    (D : derivationLieAlgebra R L) :
    ((equivRangeToMatrixHom b D : (toMatrixHom b).range) : Matrix n n R) = toMatrixHom b D :=
  rfl

/-- Conjugating a derivation along an equivalence sending basis `b₁` to `b₂` leaves the
represented matrix unchanged. -/
theorem toMatrixHom_congr (e : LeibnizEquiv R L₁ L₂) (b₁ : Module.Basis n R L₁)
    (b₂ : Module.Basis n R L₂) (he : ∀ i : n, e (b₁ i) = b₂ i)
    (D : derivationLieAlgebra R L₁) :
    toMatrixHom b₂ (congr e D) = toMatrixHom b₁ D := by
  ext i j
  rw [toMatrixHom_apply, congr_apply, ← he j, e.symm_apply_apply, toMatrixHom_apply]
  have hb : b₂ = b₁.map (e : L₁ ≃ₗ[R] L₂) := by
    ext k; simp [he k]
  rw [hb, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change (b₁.repr (e.symm (e ((D : Module.End R L₁) (b₁ j))))) i =
    (b₁.repr ((D : Module.End R L₁) (b₁ j))) i
  rw [e.symm_apply_apply]

/-- Transporting along a `LeibnizEquiv` sending `b₁` to `b₂` equates the matrix derivation ranges
`(toMatrixHom b₁).range` and `(toMatrixHom b₂).range`. -/
theorem range_toMatrixHom_eq_of_equiv (e : LeibnizEquiv R L₁ L₂) (b₁ : Module.Basis n R L₁)
    (b₂ : Module.Basis n R L₂) (he : ∀ i : n, e (b₁ i) = b₂ i) :
    (toMatrixHom b₁).range = (toMatrixHom b₂).range := by
  ext M
  rw [LieHom.mem_range, LieHom.mem_range]
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨congr e D, toMatrixHom_congr e b₁ b₂ he D⟩
  · rintro ⟨D, rfl⟩
    refine ⟨(congr e).symm D, ?_⟩
    rw [← toMatrixHom_congr e b₁ b₂ he ((congr e).symm D), LieEquiv.apply_symm_apply]

/-- Conjugating the matrix representation by an invertible basis-change matrix `P` agrees with
conjugating the endomorphism by `Matrix.toLinAlgEquiv b P` and `Matrix.toLinAlgEquiv b P⁻¹`. -/
theorem toMatrixHom_lieConj_eq (b : Module.Basis n R L) (P : Matrix n n R) (hP : Invertible P)
    (D : derivationLieAlgebra R L) :
    P.lieConj hP (toMatrixHom b D) =
      LinearMap.toMatrixAlgEquiv b
        ((Matrix.toLinAlgEquiv b P) * (D : Module.End R L) * (Matrix.toLinAlgEquiv b P⁻¹)) := by
  simp only [Matrix.lieConj_apply, map_mul, LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  rfl

/-- Characterization of `(toMatrixHom b).range`: a matrix `M` represents a derivation iff its
corresponding endomorphism `Matrix.toLinAlgEquiv b M` preserves brackets on all basis pairs
`(b i, b j)`. -/
theorem mem_range_toMatrixHom_iff (b : Module.Basis n R L) (M : Matrix n n R) :
    M ∈ (toMatrixHom b).range ↔
      ∀ i j : n,
        (Matrix.toLinAlgEquiv b M) ⁅b i, b j⁆ =
          ⁅(Matrix.toLinAlgEquiv b M) (b i), b j⁆ +
            ⁅b i, (Matrix.toLinAlgEquiv b M) (b j)⁆ := by
  rw [LieHom.mem_range]
  constructor
  · rintro ⟨D, rfl⟩ i j
    have hD : Matrix.toLinAlgEquiv b (toMatrixHom b D) = (D : Module.End R L) :=
      Matrix.toLinAlgEquiv_toMatrixAlgEquiv b (D : Module.End R L)
    rw [hD, leibniz D]
  · intro h
    refine ⟨⟨Matrix.toLinAlgEquiv b M, mem_of_basis b _ h⟩, ?_⟩
    exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv b M

end MatrixRep

end derivationLieAlgebra

end CongrAndMatrix

section LieAlgebraBridge

variable (R : Type u) (H : Type v) [CommRing R] [LieRing H] [LieAlgebra R H]

/-- For a Lie algebra `H` over `R`, `derivationLieAlgebra R H` is canonically isomorphic as a Lie
algebra to `LieDerivation R H H`. -/
def derivationLieAlgebraEquivLieDerivation :
    derivationLieAlgebra R H ≃ₗ⁅R⁆ LieDerivation R H H where
  toFun D :=
    ⟨(D : Module.End R H), fun a b ↦ by
      rw [derivationLieAlgebra.leibniz D, ← lie_skew ((D : Module.End R H) a) b,
        sub_eq_add_neg, add_comm]⟩
  invFun D :=
    ⟨(D : Module.End R H), mem_derivationLieAlgebra.mpr fun a b ↦ by
      simp only [LieDerivation.coeFn_coe, LieDerivation.apply_lie_eq_add, add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `derivationLieAlgebraEquivLieDerivation R H D` at `x` yields
`(D : Module.End R H) x`. -/
@[simp] theorem derivationLieAlgebraEquivLieDerivation_apply
    (D : derivationLieAlgebra R H) (x : H) :
    derivationLieAlgebraEquivLieDerivation R H D x = (D : Module.End R H) x :=
  rfl

/-- Evaluating `(derivationLieAlgebraEquivLieDerivation R H).symm D` at `x` yields `D x`. -/
@[simp] theorem derivationLieAlgebraEquivLieDerivation_symm_apply
    (D : LieDerivation R H H) (x : H) :
    ((derivationLieAlgebraEquivLieDerivation R H).symm D : Module.End R H) x = D x :=
  rfl

end LieAlgebraBridge

end LeftLeibnizAlgebra

/-! ### Non-abelian derivation algebra witness on `CyclicLeibniz` -/

namespace CyclicLeibniz

open LeftLeibnizAlgebra

section Derivations

variable (R : Type u) [CommRing R]

/-- The grading derivation `(a, b) ↦ (a, 2 • b)` on `CyclicLeibniz R`. -/
def gradingDeriv : derivationLieAlgebra R (CyclicLeibniz R) :=
  ⟨{ toFun := fun x ↦ mk x.1 ((2 : ℕ) • x.2)
     map_add' := fun _ _ ↦ Prod.ext rfl (nsmul_add _ _ _)
     map_smul' := fun r x ↦ Prod.ext rfl (smul_comm r (2 : ℕ) x.2).symm },
   mem_derivationLieAlgebra.mpr fun x y ↦
     Prod.ext (add_zero (0 : R)).symm (two_nsmul (x.1 * y.1))⟩

/-- Applying `gradingDeriv R` to `mk a b` yields `mk a (2 • b)`. -/
@[simp] theorem gradingDeriv_apply (a b : R) :
    (gradingDeriv R : Module.End R (CyclicLeibniz R)) (mk a b) = mk a ((2 : ℕ) • b) :=
  rfl

/-- The shift derivation `(a, b) ↦ (0, a)` on `CyclicLeibniz R`. -/
def shiftDeriv : derivationLieAlgebra R (CyclicLeibniz R) :=
  ⟨{ toFun := fun x ↦ mk 0 x.1
     map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
     map_smul' := fun r _ ↦ Prod.ext (smul_zero r).symm rfl },
   mem_derivationLieAlgebra.mpr fun x y ↦
     Prod.ext (add_zero (0 : R)).symm <| by
       change (0 : R) = 0 * y.1 + x.1 * 0
       rw [zero_mul, mul_zero, add_zero]⟩

/-- Applying `shiftDeriv R` to `mk a b` yields `mk 0 a`. -/
@[simp] theorem shiftDeriv_apply (a b : R) :
    (shiftDeriv R : Module.End R (CyclicLeibniz R)) (mk a b) = mk 0 a :=
  rfl

/-- Evaluating the bracket `⁅gradingDeriv R, shiftDeriv R⁆` at `mk 1 0` produces `mk 0 1`,
uniformly across every commutative ring `R` (including characteristic two). -/
theorem bracket_gradingDeriv_shiftDeriv_apply :
    ((⁅gradingDeriv R, shiftDeriv R⁆ : derivationLieAlgebra R (CyclicLeibniz R)) :
      Module.End R (CyclicLeibniz R)) (mk (1 : R) 0) = mk 0 1 := by
  rw [derivationLieAlgebra.coe_bracket_apply]
  change mk (0 : R) ((2 : ℕ) • (1 : R)) - mk (0 : R) 1 = mk 0 1
  refine Prod.ext (sub_self 0) ?_
  change (2 : ℕ) • (1 : R) - 1 = 1
  rw [two_nsmul, add_sub_cancel_right]

/-- Over every nontrivial commutative ring `R`, `derivationLieAlgebra R (CyclicLeibniz R)` is not
Lie-abelian. -/
theorem not_isLieAbelian_derivationLieAlgebra [Nontrivial R] :
    ¬ IsLieAbelian (derivationLieAlgebra R (CyclicLeibniz R)) := by
  intro hab
  have h0 : (⁅gradingDeriv R, shiftDeriv R⁆ : derivationLieAlgebra R (CyclicLeibniz R)) = 0 :=
    trivial_lie_zero _ _ _ _
  have h1 := bracket_gradingDeriv_shiftDeriv_apply R
  rw [h0] at h1
  exact one_ne_zero (α := R) (congrArg Prod.snd h1).symm

end Derivations

end CyclicLeibniz
