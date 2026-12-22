module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.LinearAlgebra.Complex.Conjugation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Dynamical Decomposition of Finite-Dimensional Real Lie Algebras

Given a Lie algebra automorphism `ξ : L ≃ₗ⁅ℝ⁆ L` of a finite-dimensional real Lie algebra `L`,
the complexified endomorphism `ξ_ℂ` decomposes `ℂ ⊗[ℝ] L` into generalized eigenspaces
`maxGenEigenspace ξ_ℂ α`. Grouping eigenvalues by modulus yields the `ξ`-invariant **unstable**
(`|α| > 1`), **stable** (`|α| < 1`), and **center** (`|α| = 1`) Lie subalgebras `𝔤⁺`, `𝔤⁻`,
`𝔤⁰` of `L`, together with the **center-unstable** (`𝔤⁺⁰ = 𝔤⁺ ⊕ 𝔤⁰`) and **center-stable**
(`𝔤⁻⁰ = 𝔤⁻ ⊕ 𝔤⁰`) Lie subalgebras.

## Main declarations

* `LieHom.pow_sub_smul_one_apply_lie_eq_zero`, `LieHom.lie_mem_maxGenEigenspace_mul`:
  multiplicativity of generalized eigenspaces under the Lie bracket.
* `LieEquiv.maxGenEigenspace_symm_inv`, `LieEquiv.maxGenEigenspace_zero_eq_bot`:
  generalized eigenspace reversal and triviality of the zero eigenspace for automorphisms.
* `LieEquiv.complexifiedMap`, `LieEquiv.unstableSubalgebra`, `LieEquiv.stableSubalgebra`,
  `LieEquiv.centerSubalgebra`, `LieEquiv.centerUnstableSubalgebra`,
  `LieEquiv.centerStableSubalgebra`: real dynamical Lie subalgebras.
* `LieEquiv.isCompl_centerUnstable_stable`, `LieEquiv.isCompl_centerStable_unstable`,
  `LieEquiv.iSup_unstable_center_stable`: direct-sum splittings.
* `LieEquiv.isNilpotent_unstableSubalgebra`, `LieEquiv.isNilpotent_stableSubalgebra`:
  nilpotency of `𝔤⁺` and `𝔤⁻`, and ideal properties inside `𝔤⁺⁰` and `𝔤⁻⁰`.
* `LieEquiv.unstableSubalgebra_symm`, `LieEquiv.stableSubalgebra_symm`,
  `LieEquiv.centerSubalgebra_symm`: reversal symmetry for `ξ⁻¹`.
* `LieEquiv.map_unstableSubalgebra_eq`, `LieEquiv.map_stableSubalgebra_eq`,
  `LieEquiv.map_centerSubalgebra_eq`: naturality under surjective Lie homomorphisms.

## References

* Thiago Cavalheiro, Alexandre Santana, João Cossich, Victor Ayala, *Controllability of
  discrete-time linear systems on solvable Lie groups*, arXiv:2302.00145 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Module.End TensorProduct
open scoped Topology

section GeneralizedEigenspaces

namespace LieHom

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- One-step twisted Leibniz identity for a Lie algebra endomorphism `ξ`:
`(ξ - (α * β) • 1) ⁅x, y⁆ = ⁅(ξ - α • 1) x, ξ y⁆ + α • ⁅x, (ξ - β • 1) y⁆`. -/
theorem sub_mul_smul_one_lie (ξ : L →ₗ⁅R⁆ L) (α β : R) (x y : L) :
    ((ξ : Module.End R L) - (α * β) • 1) ⁅x, y⁆ =
      ⁅((ξ : Module.End R L) - α • 1) x, ξ y⁆ +
        α • ⁅x, ((ξ : Module.End R L) - β • 1) y⁆ := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    LieHom.coe_toLinearMap, map_lie, sub_lie, lie_sub, smul_lie, lie_smul, smul_sub, smul_smul]
  abel

private theorem pow_add_sub_mul_smul_one_lie_eq_zero (ξ : L →ₗ⁅R⁆ L) (α β : R) :
    ∀ n p q : ℕ, p + q = n → ∀ x y : L,
      (((ξ : Module.End R L) - α • 1) ^ (p + 1)) x = 0 →
      (((ξ : Module.End R L) - β • 1) ^ (q + 1)) y = 0 →
      (((ξ : Module.End R L) - (α * β) • 1) ^ (n + 1)) ⁅x, y⁆ = 0 := by
  intro n
  induction n with
  | zero =>
    intro p q hpq x y hx hy
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨Nat.eq_zero_of_add_eq_zero_right hpq,
      Nat.eq_zero_of_add_eq_zero_left hpq⟩
    simp only [zero_add, pow_one] at hx hy ⊢
    rw [sub_mul_smul_one_lie, hx, hy, zero_lie, lie_zero, smul_zero, add_zero]
  | succ n ih =>
    intro p q hpq x y hx hy
    rw [pow_succ, mul_apply_eq_comp, sub_mul_smul_one_lie, map_add, map_smul]
    have h1 : (((ξ : Module.End R L) - (α * β) • 1) ^ (n + 1))
        ⁅((ξ : Module.End R L) - α • 1) x, ξ y⁆ = 0 := by
      rcases p with _ | p
      · simp only [zero_add, pow_one] at hx
        rw [hx, zero_lie, map_zero]
      · refine ih p q (by omega) _ (ξ y) ?_ ?_
        · rwa [← mul_apply_eq_comp, ← pow_succ]
        · have hcomm : Commute (((ξ : Module.End R L) - β • 1) ^ (q + 1))
              (ξ : Module.End R L) := by
            refine Commute.pow_left ?_ (q + 1)
            ext z; simp [map_sub, map_smul]
          have hcomp := congrArg (fun f ↦ f y) hcomm.eq
          simp only [mul_apply_eq_comp, LieHom.coe_toLinearMap] at hcomp
          rw [hcomp, hy, map_zero]
    have h2 : (((ξ : Module.End R L) - (α * β) • 1) ^ (n + 1))
        ⁅x, ((ξ : Module.End R L) - β • 1) y⁆ = 0 := by
      rcases q with _ | q
      · simp only [zero_add, pow_one] at hy
        rw [hy, lie_zero, map_zero]
      · refine ih p q (by omega) x _ hx ?_
        rwa [← mul_apply_eq_comp, ← pow_succ]
    rw [h1, h2, smul_zero, add_zero]

/-- If `((ξ : Module.End R L) - α • 1) ^ p x = 0` and `((ξ : Module.End R L) - β • 1) ^ q y = 0`
with `p, q ≥ 1`, then `((ξ : Module.End R L) - (α * β) • 1) ^ (p + q - 1) ⁅x, y⁆ = 0`. -/
theorem pow_sub_smul_one_apply_lie_eq_zero (ξ : L →ₗ⁅R⁆ L) {α β : R} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {x y : L}
    (hx : (((ξ : Module.End R L) - α • 1) ^ p) x = 0)
    (hy : (((ξ : Module.End R L) - β • 1) ^ q) y = 0) :
    (((ξ : Module.End R L) - (α * β) • 1) ^ (p + q - 1)) ⁅x, y⁆ = 0 := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  have heq : p' + 1 + (q' + 1) - 1 = (p' + q') + 1 := by omega
  rw [heq]
  exact pow_add_sub_mul_smul_one_lie_eq_zero ξ α β (p' + q') p' q' rfl x y hx hy

/-- For a Lie algebra endomorphism `ξ`, the Lie bracket of a generalized `α`-eigenvector and a
generalized `β`-eigenvector is a generalized `(α * β)`-eigenvector. -/
theorem lie_mem_maxGenEigenspace_mul (ξ : L →ₗ⁅R⁆ L) {α β : R} {x y : L}
    (hx : x ∈ maxGenEigenspace (ξ : Module.End R L) α)
    (hy : y ∈ maxGenEigenspace (ξ : Module.End R L) β) :
    ⁅x, y⁆ ∈ maxGenEigenspace (ξ : Module.End R L) (α * β) := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨p, hx⟩ := hx
  obtain ⟨q, hy⟩ := hy
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, one_apply_eq_self] at hx
    exact ⟨0, by simp [hx]⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [pow_zero, one_apply_eq_self] at hy
      exact ⟨0, by simp [hy]⟩
    · exact ⟨p + q - 1, pow_sub_smul_one_apply_lie_eq_zero ξ hp hq hx hy⟩

end LieHom

namespace LieEquiv

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private theorem symm_sub_inv_smul_one_eq (ξ : L ≃ₗ⁅K⁆ L) {α : K} (hα : α ≠ 0) :
    ((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) - α⁻¹ • 1 =
      ((-α⁻¹) • ((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L)) ∘ₗ
        (((ξ : L →ₗ⁅K⁆ L) : Module.End K L) - α • 1) := by
  ext x
  change ξ.symm x - α⁻¹ • x = (-α⁻¹) • ξ.symm (ξ x - α • x)
  rw [map_sub, map_smul, LieEquiv.symm_apply_apply, smul_sub, smul_smul, neg_mul,
    inv_mul_cancel₀ hα]
  module

private theorem commute_symm_sub (ξ : L ≃ₗ⁅K⁆ L) (α : K) :
    Commute (((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L))
      (((ξ : L →ₗ⁅K⁆ L) : Module.End K L) - α • 1) := by
  ext x
  change ξ.symm (ξ x - α • x) = ξ (ξ.symm x) - α • ξ.symm x
  rw [map_sub, map_smul, LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]

/-- For an invertible Lie algebra automorphism `ξ` and nonzero scalar `α`, the generalized
`α⁻¹`-eigenspace of `ξ⁻¹` equals the generalized `α`-eigenspace of `ξ`. -/
theorem maxGenEigenspace_symm_inv (ξ : L ≃ₗ⁅K⁆ L) {α : K} (hα : α ≠ 0) :
    maxGenEigenspace ((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) α⁻¹ =
      maxGenEigenspace ((ξ : L →ₗ⁅K⁆ L) : Module.End K L) α := by
  ext x
  simp only [Module.End.mem_maxGenEigenspace]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · have hmul : ((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) - α⁻¹ • 1 =
        (-α⁻¹) • (((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) *
          (((ξ : L →ₗ⁅K⁆ L) : Module.End K L) - α • 1)) := by
      rw [symm_sub_inv_smul_one_eq ξ hα]; rfl
    rw [hmul, smul_pow, (commute_symm_sub ξ α).mul_pow] at hn
    simp only [LinearMap.smul_apply, mul_apply_eq_comp] at hn
    have hpow : (-α⁻¹) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero hα))
    have h1 : (((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) ^ n)
        ((((((ξ : L →ₗ⁅K⁆ L) : Module.End K L) - α • 1) ^ n)) x) = 0 :=
      (smul_eq_zero.mp hn).resolve_left hpow
    clear hn hpow hmul
    induction n generalizing x with
    | zero => simpa using h1
    | succ k ih =>
      have hk := congrArg ξ h1
      simp only [pow_succ', mul_apply_eq_comp, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
        LieEquiv.apply_symm_apply, map_zero] at hk
      rw [pow_succ', mul_apply_eq_comp]
      have hinj : Function.Injective (((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) ^ k) := by
        clear ih hk h1
        induction k with
        | zero => simp [Function.injective_id]
        | succ m ihm =>
          rw [pow_succ]
          exact ihm.comp ξ.symm.injective
      exact hinj (by simpa only [map_zero] using hk)
  · have hmul : ((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) - α⁻¹ • 1 =
        (-α⁻¹) • (((ξ.symm : L →ₗ⁅K⁆ L) : Module.End K L) *
          (((ξ : L →ₗ⁅K⁆ L) : Module.End K L) - α • 1)) := by
      rw [symm_sub_inv_smul_one_eq ξ hα]; rfl
    rw [hmul, smul_pow, (commute_symm_sub ξ α).mul_pow]
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, hn, map_zero, smul_zero]

/-- For a Lie algebra automorphism `ξ`, the generalized `0`-eigenspace is trivial. -/
theorem maxGenEigenspace_zero_eq_bot (ξ : L ≃ₗ⁅K⁆ L) :
    maxGenEigenspace ((ξ : L →ₗ⁅K⁆ L) : Module.End K L) 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Module.End.mem_maxGenEigenspace] at hx
  obtain ⟨n, hn⟩ := hx
  simp only [zero_smul, sub_zero] at hn
  rw [Submodule.mem_bot]
  induction n with
  | zero => simpa using hn
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp] at hn
    exact ih (ξ.injective (by simpa using hn))

end LieEquiv

end GeneralizedEigenspaces

section RealDynamicalDecomposition

namespace LieEquiv

/-- Canonical real-to-complex Lie embedding `x ↦ 1 ⊗ₜ x`. -/
@[expose] noncomputable def toComplexLieHom (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    L →ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (ℂ ⊗[ℝ] L) where
  __ := (TensorProduct.mk ℝ ℂ L 1 : L →ₗ[ℝ] ℂ ⊗[ℝ] L)
  map_lie' {x y} := by
    change 1 ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆
    simp

@[simp]
theorem toComplexLieHom_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x : L) :
    toComplexLieHom L x = (RestrictScalars.addEquiv ℝ ℂ (ℂ ⊗[ℝ] L)).symm (1 ⊗ₜ[ℝ] x) := rfl

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The `ℂ`-linear Lie algebra automorphism of `ℂ ⊗[ℝ] L` induced by `ξ : L ≃ₗ⁅ℝ⁆ L`. -/
@[expose] noncomputable def complexifiedMap (ξ : L ≃ₗ⁅ℝ⁆ L) : ℂ ⊗[ℝ] L ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L :=
  LieEquiv.baseChange ℂ ξ

/-- Definitional identity for `LieEquiv.complexifiedMap`. -/
theorem complexifiedMap_def (ξ : L ≃ₗ⁅ℝ⁆ L) :
    complexifiedMap ξ = LieEquiv.baseChange ℂ ξ := rfl

@[simp]
theorem complexifiedMap_tmul (ξ : L ≃ₗ⁅ℝ⁆ L) (c : ℂ) (x : L) :
    complexifiedMap ξ (c ⊗ₜ[ℝ] x) = c ⊗ₜ[ℝ] ξ x :=
  LieEquiv.baseChange_tmul ℂ ξ c x

@[simp]
theorem complexifiedMap_symm (ξ : L ≃ₗ⁅ℝ⁆ L) :
    (complexifiedMap ξ).symm = complexifiedMap ξ.symm :=
  LieEquiv.baseChange_symm ℂ ξ

/-- Complex conjugation `tmulConj L` commutes with `complexifiedMap ξ`. -/
@[simp]
theorem tmulConj_complexifiedMap (ξ : L ≃ₗ⁅ℝ⁆ L) (u : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L (complexifiedMap ξ u) = complexifiedMap ξ (TauCeti.tmulConj L u) := by
  induction u with
  | tmul c x => simp
  | add u v hu hv => simp [hu, hv]

private theorem tmulConj_sub_smul_pow (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (n : ℕ) (u : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L
        (((((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L)) -
          α • 1) ^ n) u) =
      ((((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L)) -
          (starRingEnd ℂ α) • 1) ^ n) (TauCeti.tmulConj L u) := by
  induction n generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, map_sub, map_smulₛₗ,
      tmulConj_complexifiedMap]

/-- Complex conjugation maps the generalized `α`-eigenspace of `complexifiedMap ξ` to the
generalized `conj α`-eigenspace. -/
theorem tmulConj_mem_maxGenEigenspace_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (α : ℂ) (u : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L u ∈
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) (starRingEnd ℂ α) ↔
      u ∈ maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α := by
  simp only [Module.End.mem_maxGenEigenspace, ← tmulConj_sub_smul_pow]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg (TauCeti.tmulConj L) hn
    simpa only [TauCeti.tmulConj_tmulConj, map_zero] using h
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn, map_zero]⟩

private noncomputable def eigenspaceSubalgebraℂ (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop)
    (hP : ∀ α β : ℂ, P α → P β → P (α * β)) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) where
  toSubmodule := ⨆ (α : {α : ℂ // P α}),
    maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
      Module.End ℂ (ℂ ⊗[ℝ] L)) α.val
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add c d _ _ hc hd => rw [lie_add]; exact Submodule.add_mem _ hc hd
      | mem β b hb =>
        refine Submodule.mem_iSup_of_mem ⟨α.val * β.val, hP α.val β.val α.property β.property⟩ ?_
        exact (complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L).lie_mem_maxGenEigenspace_mul ha hb

private noncomputable def eigenspaceSubalgebraℝ (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop)
    (hP : ∀ α β : ℂ, P α → P β → P (α * β)) : LieSubalgebra ℝ L where
  __ := ((eigenspaceSubalgebraℂ ξ P hP).toSubmodule.restrictScalars ℝ).comap
    (TensorProduct.mk ℝ ℂ L 1)
  lie_mem' {x y} hx hy := by
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ ∈ eigenspaceSubalgebraℂ ξ P hP
    have hlie : (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ := by simp
    rw [hlie]
    exact (eigenspaceSubalgebraℂ ξ P hP).lie_mem hx hy

private theorem mem_eigenspaceSubalgebraℝ_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop)
    (hP : ∀ α β : ℂ, P α → P β → P (α * β)) (x : L) :
    x ∈ eigenspaceSubalgebraℝ ξ P hP ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // P α}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

private theorem eigenspaceSubalgebraℝ_congr (ξ : L ≃ₗ⁅ℝ⁆ L) {P Q : ℂ → Prop}
    (hP : ∀ α β : ℂ, P α → P β → P (α * β))
    (hQ : ∀ α β : ℂ, Q α → Q β → Q (α * β))
    (hPQ : ∀ α : ℂ, P α ↔ Q α) :
    eigenspaceSubalgebraℝ ξ P hP = eigenspaceSubalgebraℝ ξ Q hQ := by
  ext x
  simp only [mem_eigenspaceSubalgebraℝ_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha => exact Submodule.mem_iSup_of_mem ⟨α.val, (hPQ α.val).mp α.property⟩ ha
  · generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha => exact Submodule.mem_iSup_of_mem ⟨α.val, (hPQ α.val).mpr α.property⟩ ha

/-- The **unstable Lie subalgebra** `𝔤⁺` of `ξ : L ≃ₗ⁅ℝ⁆ L`, consisting of elements whose
complexification lies in the direct sum of generalized eigenspaces with `‖α‖ > 1`. -/
noncomputable def unstableSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ L :=
  eigenspaceSubalgebraℝ ξ (fun α ↦ 1 < ‖α‖) fun _ _ ha hb ↦ by
    rw [norm_mul]; exact one_lt_mul_of_le_of_lt ha.le hb

/-- Membership characterization of `LieEquiv.unstableSubalgebra`. -/
theorem unstableSubalgebra_def (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    x ∈ ξ.unstableSubalgebra ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // 1 < ‖α‖}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

/-- The **stable Lie subalgebra** `𝔤⁻` of `ξ : L ≃ₗ⁅ℝ⁆ L`, consisting of elements whose
complexification lies in the direct sum of generalized eigenspaces with `‖α‖ < 1`. -/
noncomputable def stableSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ L :=
  eigenspaceSubalgebraℝ ξ (fun α ↦ ‖α‖ < 1) fun _ _ ha hb ↦ by
    rw [norm_mul]
    calc ‖_‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
      _ = ‖_‖ := one_mul _
      _ < 1 := hb

/-- Membership characterization of `LieEquiv.stableSubalgebra`. -/
theorem stableSubalgebra_def (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    x ∈ ξ.stableSubalgebra ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // ‖α‖ < 1}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

/-- The **center Lie subalgebra** `𝔤⁰` of `ξ : L ≃ₗ⁅ℝ⁆ L`, consisting of elements whose
complexification lies in the direct sum of generalized eigenspaces with `‖α‖ = 1`. -/
noncomputable def centerSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ L :=
  eigenspaceSubalgebraℝ ξ (fun α ↦ ‖α‖ = 1) fun _ _ ha hb ↦ by
    rw [norm_mul, ha, hb, mul_one]

/-- Membership characterization of `LieEquiv.centerSubalgebra`. -/
theorem centerSubalgebra_def (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    x ∈ ξ.centerSubalgebra ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // ‖α‖ = 1}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

/-- The **center-unstable Lie subalgebra** `𝔤⁺⁰` of `ξ : L ≃ₗ⁅ℝ⁆ L` (`‖α‖ ≥ 1`). -/
noncomputable def centerUnstableSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ L :=
  eigenspaceSubalgebraℝ ξ (fun α ↦ 1 ≤ ‖α‖) fun _ _ ha hb ↦ by
    rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb

/-- Membership characterization of `LieEquiv.centerUnstableSubalgebra`. -/
theorem centerUnstableSubalgebra_def (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    x ∈ ξ.centerUnstableSubalgebra ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // 1 ≤ ‖α‖}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

/-- The **center-stable Lie subalgebra** `𝔤⁻⁰` of `ξ : L ≃ₗ⁅ℝ⁆ L` (`‖α‖ ≤ 1`). -/
noncomputable def centerStableSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) : LieSubalgebra ℝ L :=
  eigenspaceSubalgebraℝ ξ (fun α ↦ ‖α‖ ≤ 1) fun _ _ ha hb ↦ by
    rw [norm_mul]
    calc ‖_‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖_‖ := one_mul _
      _ ≤ 1 := hb

/-- Membership characterization of `LieEquiv.centerStableSubalgebra`. -/
theorem centerStableSubalgebra_def (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    x ∈ ξ.centerStableSubalgebra ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // ‖α‖ ≤ 1}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

private theorem tmulConj_mem_iSup_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop)
    (hPconj : ∀ α : ℂ, P (starRingEnd ℂ α) ↔ P α) (u : ℂ ⊗[ℝ] L) :
    TauCeti.tmulConj L u ∈ (⨆ (α : {α : ℂ // P α}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val) ↔
      u ∈ (⨆ (α : {α : ℂ // P α}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val) := by
  let S := ⨆ (α : {α : ℂ // P α}),
    maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
      Module.End ℂ (ℂ ⊗[ℝ] L)) α.val
  have hfwd : ∀ v : ℂ ⊗[ℝ] L, v ∈ S → TauCeti.tmulConj L v ∈ S := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem ⟨starRingEnd ℂ α.val, (hPconj α.val).mpr α.property⟩ ?_
      exact (tmulConj_mem_maxGenEigenspace_iff ξ α.val a).mpr ha
  refine ⟨fun h ↦ ?_, hfwd u⟩
  have h' := hfwd (TauCeti.tmulConj L u) h
  simpa only [TauCeti.tmulConj_tmulConj] using h'

private theorem eq_of_tmul_eq {x y : L} (h : (1 : ℂ) ⊗ₜ[ℝ] x = (1 : ℂ) ⊗ₜ[ℝ] y) : x = y := by
  have hr := congrArg (TauCeti.realPart L) h
  simpa only [TauCeti.realPart_one_tmul] using hr

private theorem sup_eigenspaceSubalgebraℝ_of_or (ξ : L ≃ₗ⁅ℝ⁆ L)
    (P Q : ℂ → Prop)
    (hP : ∀ α β : ℂ, P α → P β → P (α * β))
    (hQ : ∀ α β : ℂ, Q α → Q β → Q (α * β))
    (hPQ : ∀ α β : ℂ, (P α ∨ Q α) → (P β ∨ Q β) → (P (α * β) ∨ Q (α * β)))
    (hPconj : ∀ α : ℂ, P (starRingEnd ℂ α) ↔ P α)
    (hQconj : ∀ α : ℂ, Q (starRingEnd ℂ α) ↔ Q α)
    (hDisj : ∀ α : ℂ, ¬ (P α ∧ Q α)) :
    (eigenspaceSubalgebraℝ ξ P hP).toSubmodule ⊔ (eigenspaceSubalgebraℝ ξ Q hQ).toSubmodule =
        (eigenspaceSubalgebraℝ ξ (fun α ↦ P α ∨ Q α) hPQ).toSubmodule ∧
      Disjoint (eigenspaceSubalgebraℝ ξ P hP).toSubmodule
        (eigenspaceSubalgebraℝ ξ Q hQ).toSubmodule := by
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have hindep := Module.End.independent_maxGenEigenspace f
  let SP := ⨆ (α : {α : ℂ // P α}), maxGenEigenspace f α.val
  let SQ := ⨆ (α : {α : ℂ // Q α}), maxGenEigenspace f α.val
  let SPQ := ⨆ (α : {α : ℂ // P α ∨ Q α}), maxGenEigenspace f α.val
  have hSPQ_eq : SP ⊔ SQ = SPQ := by
    apply le_antisymm
    · refine sup_le (iSup_le fun α ↦ le_iSup_of_le ⟨α.val, Or.inl α.property⟩ le_rfl)
        (iSup_le fun α ↦ le_iSup_of_le ⟨α.val, Or.inr α.property⟩ le_rfl)
    · refine iSup_le fun α ↦ ?_
      rcases α.property with h1 | h2
      · exact le_sup_of_le_left (le_iSup_of_le ⟨α.val, h1⟩ le_rfl)
      · exact le_sup_of_le_right (le_iSup_of_le ⟨α.val, h2⟩ le_rfl)
  have hDisjℂ : Disjoint SP SQ := by
    rw [show SP = ⨆ α ∈ {α : ℂ | P α}, maxGenEigenspace f α by simp [SP, iSup_subtype],
      show SQ = ⨆ α ∈ {α : ℂ | Q α}, maxGenEigenspace f α by simp [SQ, iSup_subtype]]
    refine hindep.disjoint_biSup_biSup ?_
    rw [Set.disjoint_left]
    intro α h1 h2
    exact hDisj α ⟨h1, h2⟩
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff] at hx ⊢
      change 1 ⊗ₜ[ℝ] x ∈ SPQ
      rw [← hSPQ_eq]
      exact Submodule.mem_sup_left hx
    · rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff] at hx ⊢
      change 1 ⊗ₜ[ℝ] x ∈ SPQ
      rw [← hSPQ_eq]
      exact Submodule.mem_sup_right hx
  · intro x hx
    rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff] at hx
    change 1 ⊗ₜ[ℝ] x ∈ SPQ at hx
    rw [← hSPQ_eq, Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, huv⟩ := hx
    have hconj : TauCeti.tmulConj L u + TauCeti.tmulConj L v = 1 ⊗ₜ[ℝ] x := by
      rw [← map_add, huv, TauCeti.tmulConj_tmul, map_one]
    have hcu : TauCeti.tmulConj L u ∈ SP := (tmulConj_mem_iSup_iff ξ P hPconj u).mpr hu
    have hcv : TauCeti.tmulConj L v ∈ SQ := (tmulConj_mem_iSup_iff ξ Q hQconj v).mpr hv
    have hdiff : TauCeti.tmulConj L u - u = v - TauCeti.tmulConj L v := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm v, hconj, huv]
    have hmem : TauCeti.tmulConj L u - u ∈ SP ⊓ SQ :=
      ⟨Submodule.sub_mem _ hcu hu, hdiff ▸ Submodule.sub_mem _ hv hcv⟩
    rw [hDisjℂ.eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    have hvconj : TauCeti.tmulConj L v = v := by
      rw [← sub_eq_zero, ← neg_sub, ← hdiff, hmem, sub_self, neg_zero]
    obtain ⟨x₁, hx₁⟩ := (TauCeti.tmulConj_eq_self_iff L u).mp hmem
    obtain ⟨x₂, hx₂⟩ := (TauCeti.tmulConj_eq_self_iff L v).mp hvconj
    have hx_eq : x = x₁ + x₂ := eq_of_tmul_eq (by rw [← huv, hx₁, hx₂, TensorProduct.tmul_add])
    rw [hx_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff, ← hx₁]; exact hu
    · rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff, ← hx₂]; exact hv
  · rw [Submodule.disjoint_def]
    intro x hxP hxQ
    rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff] at hxP hxQ
    have hbot : (1 : ℂ) ⊗ₜ[ℝ] x ∈ SP ⊓ SQ := ⟨hxP, hxQ⟩
    rw [hDisjℂ.eq_bot, Submodule.mem_bot] at hbot
    exact eq_of_tmul_eq (by simpa only [TensorProduct.tmul_zero] using hbot)

/-- `𝔤⁺⁰ = 𝔤⁺ ⊔ 𝔤⁰` as real submodules, and `Disjoint 𝔤⁺ 𝔤⁰`. -/
theorem centerUnstableSubalgebra_eq_sup (ξ : L ≃ₗ⁅ℝ⁆ L) :
    (ξ.centerUnstableSubalgebra : Submodule ℝ L) =
        (ξ.unstableSubalgebra : Submodule ℝ L) ⊔ (ξ.centerSubalgebra : Submodule ℝ L) ∧
      Disjoint (ξ.unstableSubalgebra : Submodule ℝ L) (ξ.centerSubalgebra : Submodule ℝ L) := by
  have h := sup_eigenspaceSubalgebraℝ_of_or ξ (fun α ↦ 1 < ‖α‖) (fun α ↦ ‖α‖ = 1)
    (fun _ _ ha hb ↦ by rw [norm_mul]; exact one_lt_mul_of_le_of_lt ha.le hb)
    (fun _ _ ha hb ↦ by rw [norm_mul, ha, hb, mul_one])
    (fun _ _ ha hb ↦ by
      rw [norm_mul]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (one_lt_mul_of_le_of_lt ha.le hb)
      · exact Or.inl (by rw [hb, mul_one]; exact ha)
      · exact Or.inl (by rw [ha, one_mul]; exact hb)
      · exact Or.inr (by rw [ha, hb, mul_one]))
    (fun α ↦ by simp)
    (fun α ↦ by simp)
    (fun α ⟨h1, h2⟩ ↦ by linarith)
  have heq : eigenspaceSubalgebraℝ ξ (fun α ↦ 1 < ‖α‖ ∨ ‖α‖ = 1)
      (fun _ _ ha hb ↦ by
        rw [norm_mul]
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (one_lt_mul_of_le_of_lt ha.le hb)
        · exact Or.inl (by rw [hb, mul_one]; exact ha)
        · exact Or.inl (by rw [ha, one_mul]; exact hb)
        · exact Or.inr (by rw [ha, hb, mul_one])) = ξ.centerUnstableSubalgebra :=
    eigenspaceSubalgebraℝ_congr ξ _ _ fun α ↦ ⟨fun h1 ↦ h1.elim le_of_lt ge_of_eq,
      fun h1 ↦ (lt_or_eq_of_le h1).imp_right Eq.symm⟩
  rw [heq] at h
  exact ⟨h.1.symm, h.2⟩

/-- `𝔤⁻⁰ = 𝔤⁻ ⊔ 𝔤⁰` as real submodules, and `Disjoint 𝔤⁻ 𝔤⁰`. -/
theorem centerStableSubalgebra_eq_sup (ξ : L ≃ₗ⁅ℝ⁆ L) :
    (ξ.centerStableSubalgebra : Submodule ℝ L) =
        (ξ.stableSubalgebra : Submodule ℝ L) ⊔ (ξ.centerSubalgebra : Submodule ℝ L) ∧
      Disjoint (ξ.stableSubalgebra : Submodule ℝ L) (ξ.centerSubalgebra : Submodule ℝ L) := by
  have h := sup_eigenspaceSubalgebraℝ_of_or ξ (fun α ↦ ‖α‖ < 1) (fun α ↦ ‖α‖ = 1)
    (fun _ _ ha hb ↦ by
      rw [norm_mul]
      calc ‖_‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
        _ = ‖_‖ := one_mul _
        _ < 1 := hb)
    (fun _ _ ha hb ↦ by rw [norm_mul, ha, hb, mul_one])
    (fun _ _ ha hb ↦ by
      rw [norm_mul]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (by
          calc ‖_‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
            _ = ‖_‖ := one_mul _
            _ < 1 := hb)
      · exact Or.inl (by rw [hb, mul_one]; exact ha)
      · exact Or.inl (by rw [ha, one_mul]; exact hb)
      · exact Or.inr (by rw [ha, hb, mul_one]))
    (fun α ↦ by simp)
    (fun α ↦ by simp)
    (fun α ⟨h1, h2⟩ ↦ by linarith)
  have heq : eigenspaceSubalgebraℝ ξ (fun α ↦ ‖α‖ < 1 ∨ ‖α‖ = 1)
      (fun _ _ ha hb ↦ by
        rw [norm_mul]
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (by
            calc ‖_‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
              _ = ‖_‖ := one_mul _
              _ < 1 := hb)
        · exact Or.inl (by rw [hb, mul_one]; exact ha)
        · exact Or.inl (by rw [ha, one_mul]; exact hb)
        · exact Or.inr (by rw [ha, hb, mul_one])) = ξ.centerStableSubalgebra :=
    eigenspaceSubalgebraℝ_congr ξ _ _ fun α ↦ ⟨fun h1 ↦ h1.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩
  rw [heq] at h
  exact ⟨h.1.symm, h.2⟩

/-- `𝔤⁺` is a Lie ideal of `𝔤⁺⁰` (brackets of `𝔤⁺⁰` with `𝔤⁺` lie in `𝔤⁺`). -/
theorem lie_mem_unstable_of_mem_centerUnstable (ξ : L ≃ₗ⁅ℝ⁆ L) {x y : L}
    (hx : x ∈ ξ.centerUnstableSubalgebra) (hy : y ∈ ξ.unstableSubalgebra) :
    ⁅x, y⁆ ∈ ξ.unstableSubalgebra := by
  rw [unstableSubalgebra_def]
  rw [centerUnstableSubalgebra_def] at hx
  rw [unstableSubalgebra_def] at hy
  have hlie : (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ := by simp
  rw [hlie]
  generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
  generalize hv : (1 : ℂ) ⊗ₜ[ℝ] y = v at hy
  clear hu hv
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | mem α a ha =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add c d _ _ hc hd => rw [lie_add]; exact Submodule.add_mem _ hc hd
    | mem β b hb =>
      refine Submodule.mem_iSup_of_mem ⟨α.val * β.val, ?_⟩
        ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L).lie_mem_maxGenEigenspace_mul ha hb)
      rw [norm_mul]
      exact one_lt_mul_of_le_of_lt α.property β.property

/-- `𝔤⁻` is a Lie ideal of `𝔤⁻⁰` (brackets of `𝔤⁻⁰` with `𝔤⁻` lie in `𝔤⁻`). -/
theorem lie_mem_stable_of_mem_centerStable (ξ : L ≃ₗ⁅ℝ⁆ L) {x y : L}
    (hx : x ∈ ξ.centerStableSubalgebra) (hy : y ∈ ξ.stableSubalgebra) :
    ⁅x, y⁆ ∈ ξ.stableSubalgebra := by
  rw [stableSubalgebra_def]
  rw [centerStableSubalgebra_def] at hx
  rw [stableSubalgebra_def] at hy
  have hlie : (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ := by simp
  rw [hlie]
  generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
  generalize hv : (1 : ℂ) ⊗ₜ[ℝ] y = v at hy
  clear hu hv
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | mem α a ha =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add c d _ _ hc hd => rw [lie_add]; exact Submodule.add_mem _ hc hd
    | mem β b hb =>
      refine Submodule.mem_iSup_of_mem ⟨α.val * β.val, ?_⟩
        ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L).lie_mem_maxGenEigenspace_mul ha hb)
      rw [norm_mul]
      calc ‖α.val‖ * ‖β.val‖ ≤ 1 * ‖β.val‖ := mul_le_mul_of_nonneg_right α.property (norm_nonneg _)
        _ = ‖β.val‖ := one_mul _
        _ < 1 := β.property

/-- Reversal symmetry: the unstable subalgebra of `ξ⁻¹` is the stable subalgebra of `ξ`. -/
@[simp]
theorem unstableSubalgebra_symm (ξ : L ≃ₗ⁅ℝ⁆ L) :
    ξ.symm.unstableSubalgebra = ξ.stableSubalgebra := by
  ext x
  simp only [unstableSubalgebra_def, stableSubalgebra_def]
  have heq : ∀ α : ℂ, α ≠ 0 →
      maxGenEigenspace ((complexifiedMap ξ.symm : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
        Module.End ℂ (ℂ ⊗[ℝ] L)) α =
      maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
        Module.End ℂ (ℂ ⊗[ℝ] L)) α⁻¹ := fun α hα ↦ by
    rw [← complexifiedMap_symm]
    simpa [inv_inv] using (complexifiedMap ξ).maxGenEigenspace_symm_inv (inv_ne_zero hα)
  constructor
  · intro hx
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      have hα : α.val ≠ 0 := fun h0 ↦ by have h1 := α.property; simp [h0] at h1; linarith
      rw [heq α.val hα] at ha
      refine Submodule.mem_iSup_of_mem ⟨α.val⁻¹, ?_⟩ ha
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ α.property
  · intro hx
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      by_cases hα : α.val = 0
      · rw [hα, maxGenEigenspace_zero_eq_bot, Submodule.mem_bot] at ha
        simp [ha]
      · refine Submodule.mem_iSup_of_mem ⟨α.val⁻¹, ?_⟩ ?_
        · rw [norm_inv]
          exact (one_lt_inv₀ (norm_pos_iff.mpr hα)).mpr α.property
        · rw [heq α.val⁻¹ (inv_ne_zero hα), inv_inv]
          exact ha

/-- Reversal symmetry: the stable subalgebra of `ξ⁻¹` is the unstable subalgebra of `ξ`. -/
@[simp]
theorem stableSubalgebra_symm (ξ : L ≃ₗ⁅ℝ⁆ L) :
    ξ.symm.stableSubalgebra = ξ.unstableSubalgebra := by
  have h := unstableSubalgebra_symm ξ.symm
  simpa only [LieEquiv.symm_symm] using h.symm

/-- Reversal symmetry: the center subalgebra of `ξ⁻¹` equals that of `ξ`. -/
@[simp]
theorem centerSubalgebra_symm (ξ : L ≃ₗ⁅ℝ⁆ L) :
    ξ.symm.centerSubalgebra = ξ.centerSubalgebra := by
  ext x
  simp only [centerSubalgebra_def]
  have heq : ∀ α : ℂ, ‖α‖ = 1 →
      maxGenEigenspace ((complexifiedMap ξ.symm : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
        Module.End ℂ (ℂ ⊗[ℝ] L)) α =
      maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
        Module.End ℂ (ℂ ⊗[ℝ] L)) α⁻¹ := fun α hα ↦ by
    have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
    rw [← complexifiedMap_symm]
    simpa [inv_inv] using (complexifiedMap ξ).maxGenEigenspace_symm_inv (inv_ne_zero hne)
  constructor
  · intro hx
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      rw [heq α.val α.property] at ha
      exact Submodule.mem_iSup_of_mem ⟨α.val⁻¹, by simp [α.property]⟩ ha
  · intro hx
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem ⟨α.val⁻¹, by simp [α.property]⟩ ?_
      rw [heq α.val⁻¹ (by simp [α.property]), inv_inv]
      exact ha

/-- `ξ` preserves its unstable subalgebra. -/
theorem map_mem_unstableSubalgebra_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    ξ x ∈ ξ.unstableSubalgebra ↔ x ∈ ξ.unstableSubalgebra := by
  simp only [unstableSubalgebra_def, ← complexifiedMap_tmul]
  have hinv (α : ℂ) : (complexifiedMap ξ) ''
      (maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
        Module.End ℂ (ℂ ⊗[ℝ] L)) α : Set (ℂ ⊗[ℝ] L)) ⊆
      maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
        Module.End ℂ (ℂ ⊗[ℝ] L)) α := by
    rintro _ ⟨u, hu, rfl⟩
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) α hu
  constructor
  · intro hx
    have hmem : (1 : ℂ) ⊗ₜ[ℝ] x =
        (complexifiedMap ξ).symm ((complexifiedMap ξ) (1 ⊗ₜ[ℝ] x)) := by simp
    rw [hmem]
    generalize hu : (complexifiedMap ξ) (1 ⊗ₜ[ℝ] x) = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α ?_
      exact Module.End.mapsTo_maxGenEigenspace_of_comm (by
        ext u; simp [mul_apply_eq_comp]) α.val ha
  · intro hx
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α (hinv α.val ⟨a, ha, rfl⟩)

/-- `ξ` preserves its stable subalgebra. -/
theorem map_mem_stableSubalgebra_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    ξ x ∈ ξ.stableSubalgebra ↔ x ∈ ξ.stableSubalgebra := by
  rw [← unstableSubalgebra_symm]
  have h := map_mem_unstableSubalgebra_iff ξ.symm (ξ x)
  simpa using h.symm

/-- `ξ` preserves its center subalgebra. -/
theorem map_mem_centerSubalgebra_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    ξ x ∈ ξ.centerSubalgebra ↔ x ∈ ξ.centerSubalgebra := by
  simp only [centerSubalgebra_def, ← complexifiedMap_tmul]
  constructor
  · intro hx
    have hmem : (1 : ℂ) ⊗ₜ[ℝ] x =
        (complexifiedMap ξ).symm ((complexifiedMap ξ) (1 ⊗ₜ[ℝ] x)) := by simp
    rw [hmem]
    generalize hu : (complexifiedMap ξ) (1 ⊗ₜ[ℝ] x) = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α ?_
      exact Module.End.mapsTo_maxGenEigenspace_of_comm (by
        ext u; simp [mul_apply_eq_comp]) α.val ha
  · intro hx
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α ?_
      exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) α.val ha

section FiniteDim

variable [FiniteDimensional ℝ L]

/-- In finite dimensions, `𝔤 = 𝔤⁺⁰ ⊕ 𝔤⁻` as complementary submodules. -/
theorem isCompl_centerUnstable_stable (ξ : L ≃ₗ⁅ℝ⁆ L) :
    IsCompl (ξ.centerUnstableSubalgebra : Submodule ℝ L)
      (ξ.stableSubalgebra : Submodule ℝ L) := by
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have htop : ⨆ α : ℂ, maxGenEigenspace f α = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  have h := sup_eigenspaceSubalgebraℝ_of_or ξ (fun α ↦ 1 ≤ ‖α‖) (fun α ↦ ‖α‖ < 1)
    (fun _ _ ha hb ↦ by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb)
    (fun _ _ ha hb ↦ by
      rw [norm_mul]
      calc ‖_‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
        _ = ‖_‖ := one_mul _
        _ < 1 := hb)
    (fun _ _ _ _ ↦ le_or_gt 1 _)
    (fun α ↦ by simp)
    (fun α ↦ by simp)
    (fun α ⟨h1, h2⟩ ↦ by linarith)
  have htop' : (eigenspaceSubalgebraℝ ξ (fun α ↦ 1 ≤ ‖α‖ ∨ ‖α‖ < 1)
      (fun _ _ _ _ ↦ le_or_gt 1 _)).toSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [LieSubalgebra.mem_toSubmodule, mem_eigenspaceSubalgebraℝ_iff]
    have hx : (1 : ℂ) ⊗ₜ[ℝ] x ∈ ⨆ α : ℂ, maxGenEigenspace f α := htop ▸ Submodule.mem_top
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha => exact Submodule.mem_iSup_of_mem ⟨α, le_or_gt 1 ‖α‖⟩ ha
  rw [htop'] at h
  change (ξ.centerUnstableSubalgebra : Submodule ℝ L) ⊔ (ξ.stableSubalgebra : Submodule ℝ L) = ⊤ ∧
    Disjoint (ξ.centerUnstableSubalgebra : Submodule ℝ L) (ξ.stableSubalgebra : Submodule ℝ L) at h
  exact ⟨h.2, codisjoint_iff.mpr h.1⟩

/-- In finite dimensions, `𝔤 = 𝔤⁻⁰ ⊕ 𝔤⁺` as complementary submodules. -/
theorem isCompl_centerStable_unstable (ξ : L ≃ₗ⁅ℝ⁆ L) :
    IsCompl (ξ.centerStableSubalgebra : Submodule ℝ L)
      (ξ.unstableSubalgebra : Submodule ℝ L) := by
  have h := isCompl_centerUnstable_stable ξ.symm
  have h1 : ξ.symm.centerUnstableSubalgebra = ξ.centerStableSubalgebra := by
    ext x
    rw [← LieSubalgebra.mem_toSubmodule, ← LieSubalgebra.mem_toSubmodule,
      (centerUnstableSubalgebra_eq_sup ξ.symm).1, (centerStableSubalgebra_eq_sup ξ).1,
      unstableSubalgebra_symm, centerSubalgebra_symm]
  rw [h1, stableSubalgebra_symm] at h
  exact h

/-- `𝔤 = 𝔤⁺ ⊔ 𝔤⁰ ⊔ 𝔤⁻` in finite dimensions. -/
theorem iSup_unstable_center_stable (ξ : L ≃ₗ⁅ℝ⁆ L) :
    (ξ.unstableSubalgebra : Submodule ℝ L) ⊔ (ξ.centerSubalgebra : Submodule ℝ L) ⊔
      (ξ.stableSubalgebra : Submodule ℝ L) = ⊤ := by
  rw [← (centerUnstableSubalgebra_eq_sup ξ).1]
  exact (isCompl_centerUnstable_stable ξ).codisjoint.eq_top

private theorem isNilpotent_eigenspaceSubalgebra_of_norm_gt (ξ : L ≃ₗ⁅ℝ⁆ L) :
    LieRing.IsNilpotent ξ.unstableSubalgebra := by
  classical
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have hfin : {α : ℂ | maxGenEigenspace f α ≠ ⊥}.Finite := by
    have hli : LinearIndependent ℂ (fun α : {α : ℂ // maxGenEigenspace f α ≠ ⊥} ↦
        (Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot α.property) : ℂ ⊗[ℝ] L)) :=
      (Module.End.independent_maxGenEigenspace f).comp Subtype.coe_injective
        |>.linearIndependent _ (fun α ↦ Classical.choose_spec
          (Submodule.exists_mem_ne_zero_of_ne_bot α.property) |>.1)
        (fun α ↦ (Classical.choose_spec
          (Submodule.exists_mem_ne_zero_of_ne_bot α.property)).2)
    let _ : Finite {α : ℂ // maxGenEigenspace f α ≠ ⊥} := hli.finite
    exact Set.toFinite _
  let S₀ : Finset ℂ := hfin.toFinset.filter (fun α ↦ 1 < ‖α‖)
  by_cases hS₀ : S₀.Nonempty
  · let r : ℝ := (S₀.image norm).min' (hS₀.image norm)
    let M : ℝ := (S₀.image norm).max' (hS₀.image norm)
    have hr_gt : 1 < r := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨α, hα, rfl⟩
      exact (Finset.mem_filter.mp hα).2
    have hM_nonneg : 0 ≤ M :=
      (norm_nonneg _).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hS₀.choose_spec))
    let k : ℕ := Classical.choose (pow_unbounded_of_one_lt (M / r + 1) hr_gt)
    have hk : M / r + 1 < r ^ k :=
      Classical.choose_spec (pow_unbounded_of_one_lt (M / r + 1) hr_gt)
    have hk_bound : ∀ α ∈ S₀, M < r ^ k * ‖α‖ := fun α hα ↦ by
      have hαr : r ≤ ‖α‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hα)
      have hr0 : 0 < r := zero_lt_one.trans hr_gt
      have h1 : M < r ^ (k + 1) := by
        calc M < r * (M / r + 1) := by
              rw [mul_add, mul_div_cancel₀ _ hr0.ne', mul_one]; linarith
          _ < r * r ^ k := mul_lt_mul_of_pos_left hk hr0
          _ = r ^ (k + 1) := by rw [pow_succ']
      calc M < r ^ (k + 1) := h1
        _ = r ^ k * r := by rw [pow_succ]
        _ ≤ r ^ k * ‖α‖ := mul_le_mul_of_nonneg_left hαr (pow_nonneg hr0.le k)
    have key : ∀ n : ℕ, ∀ z ∈ LieModule.lowerCentralSeries ℝ ξ.unstableSubalgebra
        ξ.unstableSubalgebra n,
        ∀ (u : ℂ ⊗[ℝ] L), u = 1 ⊗ₜ[ℝ] (z : L) →
          u ∈ ⨆ (α : {α : ℂ // α ∈ S₀ ∧ r ^ n * r ≤ ‖α‖}), maxGenEigenspace f α.val := by
      intro n
      induction n with
      | zero =>
        intro z _ u rfl
        have hz : (z : L) ∈ ξ.unstableSubalgebra := z.property
        rw [unstableSubalgebra_def] at hz
        generalize hw : (1 : ℂ) ⊗ₜ[ℝ] (z : L) = w at hz
        clear hw
        induction hz using Submodule.iSup_induction' with
        | zero => simp
        | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
        | mem α a ha =>
          by_cases hne : maxGenEigenspace f α.val = ⊥
          · rw [hne, Submodule.mem_bot] at ha; simp [ha]
          · have hmemS : α.val ∈ S₀ :=
              Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hne, α.property⟩
            have hle : r ^ 0 * r ≤ ‖α.val‖ := by
              rw [pow_zero, one_mul]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmemS)
            exact Submodule.mem_iSup_of_mem ⟨α.val, hmemS, hle⟩ ha
      | succ n ih =>
        intro z hz u rfl
        rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨a, _, b, hb, rfl⟩ := hw
          have ha : (a : L) ∈ ξ.unstableSubalgebra := a.property
          rw [unstableSubalgebra_def] at ha
          have hbu := ih b hb (1 ⊗ₜ[ℝ] (b : L)) rfl
          have hlie : (1 : ℂ) ⊗ₜ[ℝ] ((⁅a, b⁆ : ξ.unstableSubalgebra) : L) =
              ⁅(1 : ℂ) ⊗ₜ[ℝ] (a : L), (1 : ℂ) ⊗ₜ[ℝ] (b : L)⁆ := by simp
          rw [hlie]
          generalize hva : (1 : ℂ) ⊗ₜ[ℝ] (a : L) = va at ha
          generalize hvb : (1 : ℂ) ⊗ₜ[ℝ] (b : L) = vb at hbu
          clear hva hvb
          induction ha using Submodule.iSup_induction' with
          | zero => simp
          | add x y _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
          | mem α x hx =>
            induction hbu using Submodule.iSup_induction' with
            | zero => simp
            | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
            | mem β y hy =>
              by_cases hneα : maxGenEigenspace f α.val = ⊥
              · rw [hneα, Submodule.mem_bot] at hx
                simp [hx]
              · have hxy :=
                  (complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L).lie_mem_maxGenEigenspace_mul hx hy
                by_cases hne : maxGenEigenspace f (α.val * β.val) = ⊥
                · rw [hne, Submodule.mem_bot] at hxy; simp [hxy]
                · have hrα : r ≤ ‖α.val‖ :=
                    Finset.min'_le _ _ (Finset.mem_image_of_mem _
                      (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hneα, α.property⟩))
                  have hmul_gt : 1 < ‖α.val * β.val‖ := by
                    rw [norm_mul]
                    exact one_lt_mul_of_le_of_lt α.property.le
                      (lt_of_lt_of_le hr_gt (le_trans (le_mul_of_one_le_left
                        (zero_lt_one.trans hr_gt).le (one_le_pow₀ hr_gt.le)) β.property.2))
                  have hmemS : α.val * β.val ∈ S₀ :=
                    Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hne, hmul_gt⟩
                  have hle : r ^ (n + 1) * r ≤ ‖α.val * β.val‖ := by
                    rw [norm_mul, pow_succ, mul_assoc, ← mul_assoc]
                    exact (mul_le_mul β.property.2 hrα (zero_lt_one.trans hr_gt).le
                      (norm_nonneg _)).trans_eq (mul_comm _ _)
                  exact Submodule.mem_iSup_of_mem ⟨α.val * β.val, hmemS, hle⟩ hxy
        | zero => simp
        | smul c w _ hw =>
          have hsmul : (1 : ℂ) ⊗ₜ[ℝ] ((c • w : ξ.unstableSubalgebra) : L) =
              (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (w : L)) := by
            simp [Algebra.smul_def, TensorProduct.smul_tmul']
          rw [hsmul]
          exact Submodule.smul_mem _ _ hw
        | add w₁ w₂ _ _ hw₁ hw₂ =>
          have hadd : (1 : ℂ) ⊗ₜ[ℝ] ((w₁ + w₂ : ξ.unstableSubalgebra) : L) =
              1 ⊗ₜ[ℝ] (w₁ : L) + 1 ⊗ₜ[ℝ] (w₂ : L) := by simp [TensorProduct.tmul_add]
          rw [hadd]
          exact Submodule.add_mem _ hw₁ hw₂
    rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff ℝ]
    refine ⟨k, eq_bot_iff.mpr fun z hz ↦ ?_⟩
    have hmem := key k z hz (1 ⊗ₜ[ℝ] (z : L)) rfl
    have hempty : ∀ α : {α : ℂ // α ∈ S₀ ∧ r ^ k * r ≤ ‖α‖}, False := fun ⟨α, hαS, hαle⟩ ↦ by
      have hαM : ‖α‖ ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hαS)
      have h1 : M < r ^ k * ‖α‖ := hk_bound α hαS
      have hr0 : 0 < r := zero_lt_one.trans hr_gt
      have hαle' : r ^ (k + 1) ≤ ‖α‖ := by simpa [pow_succ] using hαle
      have hM' : M < r ^ (k + 1) := by
        calc M < r * (M / r + 1) := by
              rw [mul_add, mul_div_cancel₀ _ hr0.ne', mul_one]; linarith
          _ < r * r ^ k := mul_lt_mul_of_pos_left hk hr0
          _ = r ^ (k + 1) := by rw [pow_succ']
      linarith
    have hbot : (⨆ (α : {α : ℂ // α ∈ S₀ ∧ r ^ k * r ≤ ‖α‖}), maxGenEigenspace f α.val) = ⊥ :=
      iSup_eq_bot.mpr fun α ↦ (hempty α).elim
    rw [hbot, Submodule.mem_bot] at hmem
    exact Subtype.ext (eq_of_tmul_eq (by simpa using hmem))
  · rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff ℝ]
    refine ⟨0, eq_bot_iff.mpr fun z _ ↦ ?_⟩
    have hz : (z : L) ∈ ξ.unstableSubalgebra := z.property
    rw [unstableSubalgebra_def] at hz
    have hzero : (1 : ℂ) ⊗ₜ[ℝ] (z : L) = 0 := by
      generalize hw : (1 : ℂ) ⊗ₜ[ℝ] (z : L) = w at hz
      clear hw
      induction hz using Submodule.iSup_induction' with
      | zero => rfl
      | add a b _ _ ha hb => rw [ha, hb, add_zero]
      | mem α a ha =>
        by_cases hne : maxGenEigenspace f α.val = ⊥
        · rw [hne, Submodule.mem_bot] at ha; exact ha
        · exfalso
          exact hS₀ ⟨α.val, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hne, α.property⟩⟩
    exact Subtype.ext (eq_of_tmul_eq (by simpa using hzero))

/-- In finite dimensions, `𝔤⁺` is nilpotent. -/
theorem isNilpotent_unstableSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) :
    LieRing.IsNilpotent ξ.unstableSubalgebra :=
  isNilpotent_eigenspaceSubalgebra_of_norm_gt ξ

/-- In finite dimensions, `𝔤⁻` is nilpotent. -/
theorem isNilpotent_stableSubalgebra (ξ : L ≃ₗ⁅ℝ⁆ L) :
    LieRing.IsNilpotent ξ.stableSubalgebra := by
  have h := isNilpotent_unstableSubalgebra ξ.symm
  rwa [unstableSubalgebra_symm] at h

private noncomputable def eigenspaceSubmoduleℝ (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop) : Submodule ℝ L :=
  (⨆ (α : {α : ℂ // P α}),
    maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
      Module.End ℂ (ℂ ⊗[ℝ] L)) α.val).restrictScalars ℝ
    |>.comap (toComplexLieHom L).toLinearMap

omit [FiniteDimensional ℝ L] in
private theorem mem_eigenspaceSubmoduleℝ_iff (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop) (x : L) :
    x ∈ eigenspaceSubmoduleℝ ξ P ↔
      1 ⊗ₜ[ℝ] x ∈ ⨆ (α : {α : ℂ // P α}),
        maxGenEigenspace ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) :
          Module.End ℂ (ℂ ⊗[ℝ] L)) α.val :=
  Iff.rfl

private theorem isCompl_eigenspaceSubmoduleℝ (ξ : L ≃ₗ⁅ℝ⁆ L) (P : ℂ → Prop)
    (hPconj : ∀ α : ℂ, P (starRingEnd ℂ α) ↔ P α) :
    IsCompl (eigenspaceSubmoduleℝ ξ P) (eigenspaceSubmoduleℝ ξ (fun α ↦ ¬ P α)) := by
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have htop : ⨆ α : ℂ, maxGenEigenspace f α = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  have hindep := Module.End.independent_maxGenEigenspace f
  let SP := ⨆ (α : {α : ℂ // P α}), maxGenEigenspace f α.val
  let SQ := ⨆ (α : {α : ℂ // ¬ P α}), maxGenEigenspace f α.val
  have hDisjℂ : Disjoint SP SQ := by
    rw [show SP = ⨆ α ∈ {α : ℂ | P α}, maxGenEigenspace f α by simp [SP, iSup_subtype],
      show SQ = ⨆ α ∈ {α : ℂ | ¬ P α}, maxGenEigenspace f α by simp [SQ, iSup_subtype]]
    refine hindep.disjoint_biSup_biSup ?_
    rw [Set.disjoint_left]
    intro α h1 h2
    exact h2 h1
  have hSPQ : SP ⊔ SQ = ⊤ := by
    rw [eq_top_iff]
    intro u hu_top
    clear hu_top
    have hu : u ∈ ⨆ α : ℂ, maxGenEigenspace f α := by rw [htop]; trivial
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      by_cases hα : P α
      · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨α, hα⟩ ha)
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨α, hα⟩ ha)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxP hxQ
    rw [mem_eigenspaceSubmoduleℝ_iff] at hxP hxQ
    have hbot : (1 : ℂ) ⊗ₜ[ℝ] x ∈ SP ⊓ SQ := ⟨hxP, hxQ⟩
    rw [hDisjℂ.eq_bot, Submodule.mem_bot] at hbot
    exact eq_of_tmul_eq (by simpa only [TensorProduct.tmul_zero] using hbot)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : (1 : ℂ) ⊗ₜ[ℝ] x ∈ SP ⊔ SQ := hSPQ ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, huv⟩ := hx
    have hconj : TauCeti.tmulConj L u + TauCeti.tmulConj L v = 1 ⊗ₜ[ℝ] x := by
      rw [← map_add, huv, TauCeti.tmulConj_tmul, map_one]
    have hcu : TauCeti.tmulConj L u ∈ SP := (tmulConj_mem_iSup_iff ξ P hPconj u).mpr hu
    have hcv : TauCeti.tmulConj L v ∈ SQ :=
      (tmulConj_mem_iSup_iff ξ (fun α ↦ ¬ P α) (fun α ↦ not_congr (hPconj α)) v).mpr hv
    have hdiff : TauCeti.tmulConj L u - u = v - TauCeti.tmulConj L v := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm v, hconj, huv]
    have hmem : TauCeti.tmulConj L u - u ∈ SP ⊓ SQ :=
      ⟨Submodule.sub_mem _ hcu hu, hdiff ▸ Submodule.sub_mem _ hv hcv⟩
    rw [hDisjℂ.eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    have hvconj : TauCeti.tmulConj L v = v := by
      rw [← sub_eq_zero, ← neg_sub, ← hdiff, hmem, sub_self, neg_zero]
    obtain ⟨x₁, hx₁⟩ := (TauCeti.tmulConj_eq_self_iff L u).mp hmem
    obtain ⟨x₂, hx₂⟩ := (TauCeti.tmulConj_eq_self_iff L v).mp hvconj
    have hx_eq : x = x₁ + x₂ := eq_of_tmul_eq (by rw [← huv, hx₁, hx₂, TensorProduct.tmul_add])
    rw [hx_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_eigenspaceSubmoduleℝ_iff, ← hx₁]; exact hu
    · rw [mem_eigenspaceSubmoduleℝ_iff, ← hx₂]; exact hv

private theorem map_eigenspaceSubalgebraℝ_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [FiniteDimensional ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (ξ₁ : L₁ ≃ₗ⁅ℝ⁆ L₁) (ξ₂ : L₂ ≃ₗ⁅ℝ⁆ L₂) (η : L₁ →ₗ⁅ℝ⁆ L₂)
    (hη : Function.Surjective η)
    (hcomm : ∀ x : L₁, η (ξ₁ x) = ξ₂ (η x))
    (P : ℂ → Prop)
    (hP : ∀ α β : ℂ, P α → P β → P (α * β))
    (hPconj : ∀ α : ℂ, P (starRingEnd ℂ α) ↔ P α) :
    (eigenspaceSubalgebraℝ ξ₁ P hP).map η = eigenspaceSubalgebraℝ ξ₂ P hP := by
  let ηℂ : ℂ ⊗[ℝ] L₁ →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L₂ := LieHom.baseChange ℂ η
  let f₁ : Module.End ℂ (ℂ ⊗[ℝ] L₁) :=
    ((complexifiedMap ξ₁ : ℂ ⊗[ℝ] L₁ →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L₁) : Module.End ℂ (ℂ ⊗[ℝ] L₁))
  let f₂ : Module.End ℂ (ℂ ⊗[ℝ] L₂) :=
    ((complexifiedMap ξ₂ : ℂ ⊗[ℝ] L₂ →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L₂) : Module.End ℂ (ℂ ⊗[ℝ] L₂))
  have hcommℂ : ∀ u : ℂ ⊗[ℝ] L₁, ηℂ (f₁ u) = f₂ (ηℂ u) := fun u ↦ by
    induction u with
    | tmul c x =>
      dsimp only [ηℂ, f₁, f₂]
      rw [LieHom.baseChange_tmul]
      change LieHom.baseChange ℂ η (complexifiedMap ξ₁ (c ⊗ₜ[ℝ] x)) =
        complexifiedMap ξ₂ (c ⊗ₜ[ℝ] η x)
      rw [complexifiedMap_tmul, LieHom.baseChange_tmul, complexifiedMap_tmul, hcomm x]
    | add a b ha hb => simp [map_add, ha, hb]
  have hpow : ∀ (α : ℂ) (n : ℕ) (u : ℂ ⊗[ℝ] L₁),
      ηℂ (((f₁ - α • 1) ^ n) u) = ((f₂ - α • 1) ^ n) (ηℂ u) := fun α n u ↦ by
    induction n generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, ih]
      simp [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hcommℂ]
  have hle_sub : ∀ (Q : ℂ → Prop) (x : L₁),
      x ∈ eigenspaceSubmoduleℝ ξ₁ Q → η x ∈ eigenspaceSubmoduleℝ ξ₂ Q := by
    intro Q x hx
    rw [mem_eigenspaceSubmoduleℝ_iff] at hx ⊢
    have htmul : (1 : ℂ) ⊗ₜ[ℝ] η x = ηℂ ((1 : ℂ) ⊗ₜ[ℝ] x) :=
      (LieHom.baseChange_tmul ℂ η 1 x).symm
    rw [htmul]
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α ?_
      rw [Module.End.mem_maxGenEigenspace] at ha ⊢
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, by rw [← hpow, hn, map_zero]⟩
  have hle : (eigenspaceSubalgebraℝ ξ₁ P hP).map η ≤ eigenspaceSubalgebraℝ ξ₂ P hP := by
    rintro y ⟨x, hx, rfl⟩
    exact hle_sub P x hx
  refine le_antisymm hle fun y hy ↦ ?_
  have hcomp₁ := isCompl_eigenspaceSubmoduleℝ ξ₁ P hPconj
  have hcomp₂ := isCompl_eigenspaceSubmoduleℝ ξ₂ P hPconj
  obtain ⟨x, rfl⟩ := hη y
  have hx : x ∈ eigenspaceSubmoduleℝ ξ₁ P ⊔ eigenspaceSubmoduleℝ ξ₁ (fun α ↦ ¬ P α) :=
    hcomp₁.codisjoint.eq_top ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  have hηx₁ : η x₁ ∈ eigenspaceSubmoduleℝ ξ₂ P := hle_sub P x₁ hx₁
  have hηx₂ : η x₂ ∈ eigenspaceSubmoduleℝ ξ₂ (fun α ↦ ¬ P α) := hle_sub (fun α ↦ ¬ P α) x₂ hx₂
  have hsub_eq : η (x₁ + x₂) - η x₁ = η x₂ := by rw [map_add]; abel
  have hηx₂_in_P : η x₂ ∈ eigenspaceSubmoduleℝ ξ₂ P := by
    rw [← hsub_eq]
    exact Submodule.sub_mem _ hy hηx₁
  have hzero : η x₂ = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← hcomp₂.disjoint.eq_bot]
    exact ⟨hηx₂_in_P, hηx₂⟩
  refine ⟨x₁, hx₁, ?_⟩
  simp [map_add, hzero]

/-- Naturality of `unstableSubalgebra` under a surjective Lie homomorphism commuting with
automorphisms. -/
theorem map_unstableSubalgebra_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [FiniteDimensional ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (ξ₁ : L₁ ≃ₗ⁅ℝ⁆ L₁) (ξ₂ : L₂ ≃ₗ⁅ℝ⁆ L₂) (η : L₁ →ₗ⁅ℝ⁆ L₂)
    (hη : Function.Surjective η) (hcomm : ∀ x : L₁, η (ξ₁ x) = ξ₂ (η x)) :
    ξ₁.unstableSubalgebra.map η = ξ₂.unstableSubalgebra :=
  map_eigenspaceSubalgebraℝ_eq ξ₁ ξ₂ η hη hcomm _ _ fun α ↦ by simp

/-- Naturality of `stableSubalgebra` under a surjective Lie homomorphism commuting with
automorphisms. -/
theorem map_stableSubalgebra_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [FiniteDimensional ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (ξ₁ : L₁ ≃ₗ⁅ℝ⁆ L₁) (ξ₂ : L₂ ≃ₗ⁅ℝ⁆ L₂) (η : L₁ →ₗ⁅ℝ⁆ L₂)
    (hη : Function.Surjective η) (hcomm : ∀ x : L₁, η (ξ₁ x) = ξ₂ (η x)) :
    ξ₁.stableSubalgebra.map η = ξ₂.stableSubalgebra :=
  map_eigenspaceSubalgebraℝ_eq ξ₁ ξ₂ η hη hcomm _ _ fun α ↦ by simp

/-- Naturality of `centerSubalgebra` under a surjective Lie homomorphism commuting with
automorphisms. -/
theorem map_centerSubalgebra_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [FiniteDimensional ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (ξ₁ : L₁ ≃ₗ⁅ℝ⁆ L₁) (ξ₂ : L₂ ≃ₗ⁅ℝ⁆ L₂) (η : L₁ →ₗ⁅ℝ⁆ L₂)
    (hη : Function.Surjective η) (hcomm : ∀ x : L₁, η (ξ₁ x) = ξ₂ (η x)) :
    ξ₁.centerSubalgebra.map η = ξ₂.centerSubalgebra :=
  map_eigenspaceSubalgebraℝ_eq ξ₁ ξ₂ η hη hcomm _ _ fun α ↦ by simp

/-- Naturality of `centerUnstableSubalgebra` under a surjective Lie homomorphism commuting with
automorphisms. -/
theorem map_centerUnstableSubalgebra_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [FiniteDimensional ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (ξ₁ : L₁ ≃ₗ⁅ℝ⁆ L₁) (ξ₂ : L₂ ≃ₗ⁅ℝ⁆ L₂) (η : L₁ →ₗ⁅ℝ⁆ L₂)
    (hη : Function.Surjective η) (hcomm : ∀ x : L₁, η (ξ₁ x) = ξ₂ (η x)) :
    ξ₁.centerUnstableSubalgebra.map η = ξ₂.centerUnstableSubalgebra :=
  map_eigenspaceSubalgebraℝ_eq ξ₁ ξ₂ η hη hcomm _ _ fun α ↦ by simp

/-- Naturality of `centerStableSubalgebra` under a surjective Lie homomorphism commuting with
automorphisms. -/
theorem map_centerStableSubalgebra_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [FiniteDimensional ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (ξ₁ : L₁ ≃ₗ⁅ℝ⁆ L₁) (ξ₂ : L₂ ≃ₗ⁅ℝ⁆ L₂) (η : L₁ →ₗ⁅ℝ⁆ L₂)
    (hη : Function.Surjective η) (hcomm : ∀ x : L₁, η (ξ₁ x) = ξ₂ (η x)) :
    ξ₁.centerStableSubalgebra.map η = ξ₂.centerStableSubalgebra :=
  map_eigenspaceSubalgebraℝ_eq ξ₁ ξ₂ η hη hcomm _ _ fun α ↦ by simp

private theorem map_incl_eigenspaceSubalgebraℝ_eq (ξ : L ≃ₗ⁅ℝ⁆ L) (N : LieSubalgebra ℝ L)
    (ξN : N ≃ₗ⁅ℝ⁆ N) (hξN : ∀ x : N, (ξN x : L) = ξ (x : L))
    (P : ℂ → Prop) (hP : ∀ α β : ℂ, P α → P β → P (α * β))
    (hPconj : ∀ α : ℂ, P (starRingEnd ℂ α) ↔ P α) :
    (eigenspaceSubalgebraℝ ξN P hP).map N.incl = N ⊓ eigenspaceSubalgebraℝ ξ P hP := by
  let ιℂ : ℂ ⊗[ℝ] N →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L := LieHom.baseChange ℂ N.incl
  let fN : Module.End ℂ (ℂ ⊗[ℝ] N) :=
    ((complexifiedMap ξN : ℂ ⊗[ℝ] N →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] N) : Module.End ℂ (ℂ ⊗[ℝ] N))
  let fL : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have hcommℂ : ∀ u : ℂ ⊗[ℝ] N, ιℂ (fN u) = fL (ιℂ u) := fun u ↦ by
    induction u with
    | tmul c x =>
      dsimp only [ιℂ, fN, fL]
      rw [LieHom.baseChange_tmul]
      change LieHom.baseChange ℂ N.incl (complexifiedMap ξN (c ⊗ₜ[ℝ] x)) =
        complexifiedMap ξ (c ⊗ₜ[ℝ] (x : L))
      rw [complexifiedMap_tmul, LieHom.baseChange_tmul, complexifiedMap_tmul]
      change c ⊗ₜ[ℝ] (ξN x : L) = c ⊗ₜ[ℝ] ξ (x : L)
      rw [hξN x]
    | add a b ha hb => simp [map_add, ha, hb]
  have hpow : ∀ (α : ℂ) (n : ℕ) (u : ℂ ⊗[ℝ] N),
      ιℂ (((fN - α • 1) ^ n) u) = ((fL - α • 1) ^ n) (ιℂ u) := fun α n u ↦ by
    induction n generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, ih]
      simp [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hcommℂ]
  have hle : (eigenspaceSubalgebraℝ ξN P hP).map N.incl ≤ N ⊓ eigenspaceSubalgebraℝ ξ P hP := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨x.property, ?_⟩
    change x ∈ eigenspaceSubalgebraℝ ξN P hP at hx
    change (N.incl x : L) ∈ eigenspaceSubalgebraℝ ξ P hP
    rw [mem_eigenspaceSubalgebraℝ_iff] at hx ⊢
    have htmul : (1 : ℂ) ⊗ₜ[ℝ] (N.incl x : L) = ιℂ ((1 : ℂ) ⊗ₜ[ℝ] x) :=
      (LieHom.baseChange_tmul ℂ N.incl 1 x).symm
    rw [htmul]
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] x = u at hx
    clear hu
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α ?_
      rw [Module.End.mem_maxGenEigenspace] at ha ⊢
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, by rw [← hpow, hn, map_zero]⟩
  refine le_antisymm hle fun y ⟨hyN, hyP⟩ ↦ ?_
  let x : N := ⟨y, hyN⟩
  have hcompN := isCompl_eigenspaceSubmoduleℝ ξN P hPconj
  have hcompL := isCompl_eigenspaceSubmoduleℝ ξ P hPconj
  have hx : x ∈ eigenspaceSubmoduleℝ ξN P ⊔ eigenspaceSubmoduleℝ ξN (fun α ↦ ¬ P α) :=
    hcompN.codisjoint.eq_top ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := hx
  have hle_sub : ∀ (Q : ℂ → Prop) (z : N),
      z ∈ eigenspaceSubmoduleℝ ξN Q → (z : L) ∈ eigenspaceSubmoduleℝ ξ Q := by
    intro Q z hz
    rw [mem_eigenspaceSubmoduleℝ_iff] at hz ⊢
    have htmul : (1 : ℂ) ⊗ₜ[ℝ] (z : L) = ιℂ ((1 : ℂ) ⊗ₜ[ℝ] z) :=
      (LieHom.baseChange_tmul ℂ N.incl 1 z).symm
    rw [htmul]
    generalize hu : (1 : ℂ) ⊗ₜ[ℝ] z = u at hz
    clear hu
    induction hz using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem α a ha =>
      refine Submodule.mem_iSup_of_mem α ?_
      rw [Module.End.mem_maxGenEigenspace] at ha ⊢
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, by rw [← hpow, hn, map_zero]⟩
  have hx₁L : (x₁ : L) ∈ eigenspaceSubmoduleℝ ξ P := hle_sub P x₁ hx₁
  have hx₂L : (x₂ : L) ∈ eigenspaceSubmoduleℝ ξ (fun α ↦ ¬ P α) :=
    hle_sub (fun α ↦ ¬ P α) x₂ hx₂
  have hy_eq : y = (x₁ : L) + (x₂ : L) := congrArg Subtype.val hsum.symm
  have hx₂_in_P : (x₂ : L) ∈ eigenspaceSubmoduleℝ ξ P := by
    have : (x₂ : L) = y - (x₁ : L) := by rw [hy_eq]; abel
    rw [this]
    exact Submodule.sub_mem _ hyP hx₁L
  have hx₂_zero : (x₂ : L) = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← hcompL.disjoint.eq_bot]
    exact ⟨hx₂_in_P, hx₂L⟩
  refine ⟨x₁, hx₁, ?_⟩
  simp [hy_eq, hx₂_zero]

/-- Restriction of `unstableSubalgebra` to a `ξ`-invariant and `ξ⁻¹`-invariant Lie
subalgebra `N`. -/
theorem map_incl_unstableSubalgebra_eq (ξ : L ≃ₗ⁅ℝ⁆ L) (N : LieSubalgebra ℝ L)
    (ξN : N ≃ₗ⁅ℝ⁆ N) (hξN : ∀ x : N, (ξN x : L) = ξ (x : L)) :
    ξN.unstableSubalgebra.map N.incl = N ⊓ ξ.unstableSubalgebra :=
  map_incl_eigenspaceSubalgebraℝ_eq ξ N ξN hξN _ _ fun α ↦ by simp

/-- Restriction of `stableSubalgebra` to a `ξ`-invariant and `ξ⁻¹`-invariant Lie
subalgebra `N`. -/
theorem map_incl_stableSubalgebra_eq (ξ : L ≃ₗ⁅ℝ⁆ L) (N : LieSubalgebra ℝ L)
    (ξN : N ≃ₗ⁅ℝ⁆ N) (hξN : ∀ x : N, (ξN x : L) = ξ (x : L)) :
    ξN.stableSubalgebra.map N.incl = N ⊓ ξ.stableSubalgebra :=
  map_incl_eigenspaceSubalgebraℝ_eq ξ N ξN hξN _ _ fun α ↦ by simp

/-- Restriction of `centerSubalgebra` to a `ξ`-invariant and `ξ⁻¹`-invariant Lie
subalgebra `N`. -/
theorem map_incl_centerSubalgebra_eq (ξ : L ≃ₗ⁅ℝ⁆ L) (N : LieSubalgebra ℝ L)
    (ξN : N ≃ₗ⁅ℝ⁆ N) (hξN : ∀ x : N, (ξN x : L) = ξ (x : L)) :
    ξN.centerSubalgebra.map N.incl = N ⊓ ξ.centerSubalgebra :=
  map_incl_eigenspaceSubalgebraℝ_eq ξ N ξN hξN _ _ fun α ↦ by simp

/-- Restriction of `centerUnstableSubalgebra` to a `ξ`-invariant and `ξ⁻¹`-invariant Lie
subalgebra `N`. -/
theorem map_incl_centerUnstableSubalgebra_eq (ξ : L ≃ₗ⁅ℝ⁆ L) (N : LieSubalgebra ℝ L)
    (ξN : N ≃ₗ⁅ℝ⁆ N) (hξN : ∀ x : N, (ξN x : L) = ξ (x : L)) :
    ξN.centerUnstableSubalgebra.map N.incl = N ⊓ ξ.centerUnstableSubalgebra :=
  map_incl_eigenspaceSubalgebraℝ_eq ξ N ξN hξN _ _ fun α ↦ by simp

/-- Restriction of `centerStableSubalgebra` to a `ξ`-invariant and `ξ⁻¹`-invariant Lie
subalgebra `N`. -/
theorem map_incl_centerStableSubalgebra_eq (ξ : L ≃ₗ⁅ℝ⁆ L) (N : LieSubalgebra ℝ L)
    (ξN : N ≃ₗ⁅ℝ⁆ N) (hξN : ∀ x : N, (ξN x : L) = ξ (x : L)) :
    ξN.centerStableSubalgebra.map N.incl = N ⊓ ξ.centerStableSubalgebra :=
  map_incl_eigenspaceSubalgebraℝ_eq ξ N ξN hξN _ _ fun α ↦ by simp

end FiniteDim

end LieEquiv

end RealDynamicalDecomposition


