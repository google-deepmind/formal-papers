/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPowerSeries.CoordAuto
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.GroupTheory.CompletedGroup.Basic

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.FiniteType
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Congruence Subgroups, Finite-Order Jet Groups, and Abelian Quotients

Building on `PaperLib.RingTheory.MvPowerSeries.CoordAuto`, this module formalizes the
congruence filtration on `MvPowerSeries.CoordAuto σ R`, the finite-order jet groups
`G_k(σ, R) = CoordAuto σ R ⧸ K_k(σ, R)`, their polynomial truncation realizations and affine
Krull dimensions, the projective limit isomorphism onto `TauCeti.completedGroup`, the commutator
filtration, the abelian structure of `G_{k, m}(σ, R)` for `1 ≤ m ≤ k ≤ 2 * m`, and the sharpness
witness at `(k, m) = (3, 1)`.

## Main declarations

- `MvPowerSeries.CoordAuto.congruenceSubgroup`: the normal `k`-th congruence subgroup
  `K_k(σ, R)` of automorphisms tangent to the identity to order `k`.
- `MvPowerSeries.CoordAuto.JetGroup`, `MvPowerSeries.CoordAuto.jetMk`,
  `MvPowerSeries.CoordAuto.jetProj`, `MvPowerSeries.CoordAuto.relCongruenceKernel`: the
  `k`-th formal jet group `G_k(σ, R)`, truncation projections `π_{k, m}`, and relative congruence
  kernels `G_{k, m}(σ, R)`.
- `MvPowerSeries.CoordAuto.jetGroupOneEquivGL`: canonical isomorphism `G_1(σ, R) ≃* GL σ R`.
- `MvPowerSeries.CoordAuto.jetTruncSpace`, `MvPowerSeries.CoordAuto.jetPolySet`,
  `MvPowerSeries.CoordAuto.jetGroupEquivJetPoly`,
  `MvPowerSeries.CoordAuto.universalOriginJacobianDet`,
  `MvPowerSeries.CoordAuto.ringKrullDim_jetPolyCoordRing`: polynomial truncation realization
  `G_k(σ, R) ≃ P_k(σ, R)` and the affine Krull dimension of `K[V_k(σ, K)]_{\det J}`.
- `MvPowerSeries.CoordAuto.jetGroupTower`,
  `MvPowerSeries.CoordAuto.coordAutoEquivCompletedGroup`: projective limit isomorphism
  `CoordAuto σ R ≃* TauCeti.completedGroup (jetGroupTower σ R)`.
- `MvPowerSeries.CoordAuto.commutator_congruenceSubgroup_le`,
  `MvPowerSeries.CoordAuto.isMulCommutative_relCongruenceKernel`,
  `MvPowerSeries.CoordAuto.truncTotalFamily_mul_of_mem_congruenceSubgroup`,
  `MvPowerSeries.CoordAuto.truncTotalFamily_pow_of_mem_congruenceSubgroup`,
  `MvPowerSeries.CoordAuto.relCongruenceKernelEquivDirectSum`,
  `MvPowerSeries.CoordAuto.relCongruenceKernelEquivHomog`: commutator filtration, power
  linearity, and additive direct-sum identification of `G_{k, m}(σ, R)` for `1 ≤ m ≤ k ≤ 2 * m`.
- `MvPowerSeries.CoordAuto.shearProd`, `MvPowerSeries.CoordAuto.shearSq`,
  `MvPowerSeries.CoordAuto.not_commute_relCongruenceKernel_three_one`,
  `MvPowerSeries.CoordAuto.not_isMulCommutative_relCongruenceKernel_three_one`: sharpness witness
  showing non-abelianness of `G_{3, 1}(σ, R)` whenever `2 ≤ Nat.card σ` and `R` is nontrivial.

## References

* Xue Zhang, *Periodic multivariate formal power series*, arXiv:2206.05525 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory Opposite
open scoped commutatorElement DirectSum

namespace MvPowerSeries

namespace CoordAuto

/-! ### Congruence subgroups, finite-order jet groups, and relative kernels -/

section CongruenceFiltration

section CongruenceBasics

/-- The `k`-th **congruence subgroup** `K_k(σ, R)` of `CoordAuto σ R`, consisting of formal
coordinate automorphisms whose degree-`≤ k` truncation agrees with `X_{\le k}` (equivalently
`ord(φ i - X i) ≥ k + 1` for all `i`). -/
def congruenceSubgroup (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    Subgroup (CoordAuto σ R) where
  carrier := {φ : CoordAuto σ R |
    truncTotalFamily k (φ : σ → MvPowerSeries σ R) =
      truncTotalFamily k (X : σ → MvPowerSeries σ R)}
  mul_mem' {φ ψ} hφ hψ := by
    change truncTotalFamily k ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) = _
    rw [coe_mul, truncTotalFamily_substComp_eq_truncTotalFamily _ ψ.constantCoeff_apply k,
      hφ, hψ, ← truncTotalFamily_substComp_eq_truncTotalFamily _ constantCoeff_X k,
      substComp_X_right]
  one_mem' := by change truncTotalFamily k ((1 : CoordAuto σ R) : _) = _; rw [coe_one]
  inv_mem' {φ} hφ := by
    have hinv := truncTotalFamily_eq_inv (φ := φ) (ψ := 1) k (by rw [mul_one, coe_one]; exact hφ)
    rw [coe_one] at hinv; exact hinv.symm

@[simp, grind =] theorem mem_congruenceSubgroup_iff {σ R : Type*} [CommRing R] [Finite σ]
    {k : ℕ} {φ : CoordAuto σ R} :
    φ ∈ congruenceSubgroup σ R k ↔
      truncTotalFamily k (φ : σ → MvPowerSeries σ R) =
        truncTotalFamily k (X : σ → MvPowerSeries σ R) := Iff.rfl

/-- For `1 ≤ k`, membership in `K_k(σ, R)` means `φ_{\le k} = X`. -/
theorem mem_congruenceSubgroup_iff_of_pos {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ}
    (hk : 1 ≤ k) {φ : CoordAuto σ R} :
    φ ∈ congruenceSubgroup σ R k ↔
      truncTotalFamily k (φ : σ → MvPowerSeries σ R) = X := by
  rw [mem_congruenceSubgroup_iff, truncTotalFamily_X_of_pos hk]

/-- Order-theoretic characterization of `K_k(σ, R)`: `φ ∈ K_k(σ, R)` iff
`k + 1 ≤ order (φ i - X i)` for every coordinate `i`. -/
theorem mem_congruenceSubgroup_iff_order {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ}
    {φ : CoordAuto σ R} :
    φ ∈ congruenceSubgroup σ R k ↔
      ∀ i : σ, ((k + 1 : ℕ) : ℕ∞) ≤ (φ i - X i).order := by
  rw [mem_congruenceSubgroup_iff, truncTotalFamily_eq_iff_le_order]

/-- Every congruence subgroup `K_k(σ, R)` is normal in `CoordAuto σ R`. -/
instance congruenceSubgroup_normal (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    (congruenceSubgroup σ R k).Normal where
  conj_mem φ hφ γ := by
    rw [mem_congruenceSubgroup_iff, coe_mul, coe_mul,
      truncTotalFamily_substComp_eq_truncTotalFamily _ (constantCoeff_inv γ) k,
      truncTotalFamily_substComp_eq_truncTotalFamily _ φ.constantCoeff_apply k,
      mem_congruenceSubgroup_iff.mp hφ,
      ← truncTotalFamily_substComp_eq_truncTotalFamily _ constantCoeff_X k, substComp_X_right,
      ← truncTotalFamily_substComp_eq_truncTotalFamily _ (constantCoeff_inv γ) k,
      ← coe_mul, mul_inv_cancel, coe_one]

/-- The congruence filtration is antitone: `m ≤ k → K_k(σ, R) ≤ K_m(σ, R)`. -/
theorem congruenceSubgroup_antitone (σ R : Type*) [CommRing R] [Finite σ] {m k : ℕ}
    (hmk : m ≤ k) : congruenceSubgroup σ R k ≤ congruenceSubgroup σ R m := by
  intro φ hφ
  rw [mem_congruenceSubgroup_iff] at hφ ⊢
  rw [← truncTotalFamily_truncTotalFamily_of_le hmk (φ : σ → MvPowerSeries σ R), hφ,
    truncTotalFamily_truncTotalFamily_of_le hmk]

/-- At order `0`, the congruence subgroup is all of `CoordAuto σ R`. -/
@[simp] theorem congruenceSubgroup_zero (σ R : Type*) [CommRing R] [Finite σ] :
    congruenceSubgroup σ R 0 = ⊤ := by
  rw [eq_top_iff]; intro φ _
  rw [mem_congruenceSubgroup_iff, truncTotalFamily_zero_eq_constFamily, truncTotalFamily_X_zero]
  funext i; rw [constFamily_apply, φ.constantCoeff_apply, map_zero, Pi.zero_apply]

/-- The congruence filtration separates points: `⨅ k, K_k(σ, R) = ⊥`. -/
@[simp] theorem iInf_congruenceSubgroup (σ R : Type*) [CommRing R] [Finite σ] :
    ⨅ k : ℕ, congruenceSubgroup σ R k = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ
  rw [Subgroup.mem_bot, DFunLike.ext_iff]; intro i
  apply MvPowerSeries.ext; intro d
  have hd := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i))
    (mem_congruenceSubgroup_iff.mp (Subgroup.mem_iInf.mp hφ d.degree))
  rw [coeff_truncTotalFamily, coeff_truncTotalFamily, ite_eq_left le_rfl,
    ite_eq_left le_rfl] at hd
  rw [coe_one]; exact hd

/-- The `k`-th order **formal jet group** `G_k(σ, R) = CoordAuto σ R ⧸ K_k(σ, R)`. -/
abbrev JetGroup (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) : Type _ :=
  CoordAuto σ R ⧸ congruenceSubgroup σ R k

/-- Canonical quotient homomorphism `CoordAuto σ R →* JetGroup σ R k`. -/
noncomputable def jetMk (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    CoordAuto σ R →* JetGroup σ R k :=
  QuotientGroup.mk' (congruenceSubgroup σ R k)

/-- Definitional formula for `jetMk`. -/
theorem jetMk_def (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    jetMk σ R k = QuotientGroup.mk' (congruenceSubgroup σ R k) := by rfl

/-- The canonical quotient homomorphism `jetMk σ R k : CoordAuto σ R →* JetGroup σ R k` is
surjective. -/
theorem jetMk_surjective (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    Function.Surjective (jetMk σ R k) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem ker_jetMk (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    (jetMk σ R k).ker = congruenceSubgroup σ R k :=
  QuotientGroup.ker_mk' _

/-- Two formal coordinate automorphisms represent the same `k`-jet iff their degree-`≤ k`
truncations agree. -/
theorem jetMk_eq_iff {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ} {φ ψ : CoordAuto σ R} :
    jetMk σ R k φ = jetMk σ R k ψ ↔
      truncTotalFamily k (φ : σ → MvPowerSeries σ R) =
        truncTotalFamily k (ψ : σ → MvPowerSeries σ R) := by
  rw [jetMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    mem_congruenceSubgroup_iff]
  constructor
  · intro h
    have hcc : ∀ i, constantCoeff (((φ⁻¹ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) i) = 0 :=
      (φ⁻¹ * ψ).constantCoeff_apply
    calc truncTotalFamily k (φ : σ → MvPowerSeries σ R)
        = truncTotalFamily k (substComp (φ : σ → MvPowerSeries σ R) X) := by rw [substComp_X_right]
      _ = truncTotalFamily k (substComp (truncTotalFamily k (φ : _)) (truncTotalFamily k X)) :=
          truncTotalFamily_substComp_eq_truncTotalFamily _ constantCoeff_X k
      _ = truncTotalFamily k (substComp (truncTotalFamily k (φ : _))
            (truncTotalFamily k ((φ⁻¹ * ψ : CoordAuto σ R) : _))) := by rw [h]
      _ = truncTotalFamily k ((φ * (φ⁻¹ * ψ) : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
          rw [← truncTotalFamily_substComp_eq_truncTotalFamily (φ : σ → MvPowerSeries σ R) hcc k,
            ← coe_mul]
      _ = truncTotalFamily k (ψ : σ → MvPowerSeries σ R) := by rw [mul_inv_cancel_left]
  · intro h
    calc truncTotalFamily k ((φ⁻¹ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R)
        = truncTotalFamily k (substComp (truncTotalFamily k ((φ⁻¹ : CoordAuto σ R) : _))
            (truncTotalFamily k (ψ : _))) := by
          rw [coe_mul, truncTotalFamily_substComp_eq_truncTotalFamily _ ψ.constantCoeff_apply k]
      _ = truncTotalFamily k (substComp (truncTotalFamily k ((φ⁻¹ : CoordAuto σ R) : _))
            (truncTotalFamily k (φ : _))) := by rw [h]
      _ = truncTotalFamily k (X : σ → MvPowerSeries σ R) := by
          rw [← truncTotalFamily_substComp_eq_truncTotalFamily _ φ.constantCoeff_apply k,
            ← coe_mul, inv_mul_cancel, coe_one]

/-- A formal coordinate automorphism has trivial `k`-jet iff it lies in
`congruenceSubgroup σ R k`. -/
theorem jetMk_eq_one_iff {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ} {φ : CoordAuto σ R} :
    jetMk σ R k φ = 1 ↔ φ ∈ congruenceSubgroup σ R k := by
  rw [← MonoidHom.mem_ker, ker_jetMk]

/-- The order-`0` jet group `G_0(σ, R)` is trivial (`Subsingleton`). -/
theorem subsingleton_jetGroup_zero (σ R : Type*) [CommRing R] [Finite σ] :
    Subsingleton (JetGroup σ R 0) :=
  ⟨fun a b ↦ by
    obtain ⟨φ, rfl⟩ := jetMk_surjective σ R 0 a
    obtain ⟨ψ, rfl⟩ := jetMk_surjective σ R 0 b
    rw [jetMk_eq_iff, truncTotalFamily_zero_eq_constFamily, truncTotalFamily_zero_eq_constFamily]
    funext i; simp [φ.constantCoeff_apply, ψ.constantCoeff_apply]⟩

/-- The canonical **jet truncation projection** `π_{k, m} : G_k(σ, R) →* G_m(σ, R)` for `m ≤ k`. -/
noncomputable def jetProj (σ R : Type*) [CommRing R] [Finite σ] {k m : ℕ} (h : m ≤ k) :
    JetGroup σ R k →* JetGroup σ R m :=
  QuotientGroup.map (congruenceSubgroup σ R k) (congruenceSubgroup σ R m) (MonoidHom.id _)
    (by simpa [Subgroup.comap_id] using congruenceSubgroup_antitone σ R h)

@[simp, grind =] theorem jetProj_mk {σ R : Type*} [CommRing R] [Finite σ] {k m : ℕ} (h : m ≤ k)
    (φ : CoordAuto σ R) :
    jetProj σ R h (jetMk σ R k φ) = jetMk σ R m φ := by
  rw [jetProj, jetMk_def, jetMk_def, QuotientGroup.map_mk', MonoidHom.id_apply,
    QuotientGroup.mk'_apply]

/-- Every jet truncation projection `jetProj σ R h : G_k(σ, R) →* G_m(σ, R)` is surjective. -/
theorem jetProj_surjective (σ R : Type*) [CommRing R] [Finite σ] {k m : ℕ} (h : m ≤ k) :
    Function.Surjective (jetProj σ R h) :=
  fun x ↦ let ⟨φ, hφ⟩ := jetMk_surjective σ R m x; ⟨jetMk σ R k φ, by simp [hφ]⟩

@[simp] theorem jetProj_refl (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    jetProj σ R (le_rfl : k ≤ k) = MonoidHom.id (JetGroup σ R k) := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := jetMk_surjective σ R k x
  simp

/-- Functorial composition of jet truncation projections:
`jetProj hnm ∘ jetProj hmk = jetProj (le_trans hnm hmk)`. -/
theorem jetProj_comp (σ R : Type*) [CommRing R] [Finite σ] {k m n : ℕ} (hnm : n ≤ m)
    (hmk : m ≤ k) : (jetProj σ R hnm).comp (jetProj σ R hmk) = jetProj σ R (le_trans hnm hmk) := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := jetMk_surjective σ R k x
  simp

/-- The **relative congruence kernel** `G_{k, m}(σ, R) = K_m(σ, R) / K_k(σ, R)` inside `G_k(σ, R)`.
When `m ≤ k`, it equals `ker π_{k, m}`. -/
noncomputable def relCongruenceKernel (σ R : Type*) [CommRing R] [Finite σ] (k m : ℕ) :
    Subgroup (JetGroup σ R k) :=
  (congruenceSubgroup σ R m).map (jetMk σ R k)

/-- Definitional formula for `relCongruenceKernel`. -/
theorem relCongruenceKernel_def (σ R : Type*) [CommRing R] [Finite σ] (k m : ℕ) :
    relCongruenceKernel σ R k m = (congruenceSubgroup σ R m).map (jetMk σ R k) := by rfl

/-- Every relative congruence kernel `G_{k, m}(σ, R)` is normal in `G_k(σ, R)`. -/
instance relCongruenceKernel_normal (σ R : Type*) [CommRing R] [Finite σ] (k m : ℕ) :
    (relCongruenceKernel σ R k m).Normal :=
  Subgroup.Normal.map (congruenceSubgroup_normal σ R m) (jetMk σ R k) (jetMk_surjective σ R k)

/-- Membership in `G_{k, m}(σ, R)` (`m ≤ k`) is equivalent to membership of a representative in
`K_m(σ, R)`. -/
theorem mem_relCongruenceKernel_iff {σ R : Type*} [CommRing R] [Finite σ] {k m : ℕ} (hmk : m ≤ k)
    (φ : CoordAuto σ R) :
    jetMk σ R k φ ∈ relCongruenceKernel σ R k m ↔ φ ∈ congruenceSubgroup σ R m := by
  rw [relCongruenceKernel_def, Subgroup.mem_map]
  refine ⟨?_, fun h ↦ ⟨φ, h, rfl⟩⟩
  rintro ⟨ψ, hψ, hEq⟩
  have hker : φ⁻¹ * ψ ∈ congruenceSubgroup σ R k := by
    rw [← ker_jetMk, MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
  have hm := congruenceSubgroup_antitone σ R hmk hker
  have hmul := (congruenceSubgroup σ R m).mul_mem hm ((congruenceSubgroup σ R m).inv_mem hψ)
  simpa [mul_assoc] using (congruenceSubgroup σ R m).inv_mem hmul

/-- For `m ≤ k`, `relCongruenceKernel σ R k m` equals the kernel of `jetProj`. -/
theorem relCongruenceKernel_eq_ker_jetProj (σ R : Type*) [CommRing R] [Finite σ] {k m : ℕ}
    (hmk : m ≤ k) : relCongruenceKernel σ R k m = (jetProj σ R hmk).ker := by
  ext x; obtain ⟨φ, rfl⟩ := jetMk_surjective σ R k x
  rw [mem_relCongruenceKernel_iff hmk, MonoidHom.mem_ker, jetProj_mk, jetMk_eq_one_iff]

end CongruenceBasics

section CongruenceOne

/-- The **first congruence subgroup** `K_1(σ, R)` equals `ker jacobianHom`. -/
theorem congruenceSubgroup_one (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ] :
    congruenceSubgroup σ R 1 = (jacobianHom (σ := σ) (R := R)).ker := by
  ext φ
  rw [mem_congruenceSubgroup_iff_of_pos le_rfl, mem_ker_jacobianHom_iff]
  constructor
  · intro h; rw [← originJacobian_truncTotalFamily (m := 1) le_rfl, h, originJacobian_X]
  · intro h
    rw [truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_succ, Finset.sum_range_one,
      homogCompFamily_zero_eq_constFamily]
    have hconst : constFamily (φ : σ → MvPowerSeries σ R) = 0 := funext fun i ↦ by
      rw [constFamily_apply, φ.constantCoeff_apply, map_zero, Pi.zero_apply]
    rw [hconst, zero_add]; funext i
    rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily, h, linearFamily_one]

/-- The **first-order jet group isomorphism** `G_1(σ, R) ≃* GL σ R` induced by `jacobianHom`. -/
noncomputable def jetGroupOneEquivGL (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ] :
    JetGroup σ R 1 ≃* Matrix.GeneralLinearGroup σ R :=
  (QuotientGroup.quotientMulEquivOfEq (congruenceSubgroup_one σ R)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (jacobianHom (σ := σ) (R := R))
      jacobianHom_surjective)

@[simp] theorem jetGroupOneEquivGL_apply {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (φ : CoordAuto σ R) :
    jetGroupOneEquivGL σ R (jetMk σ R 1 φ) = jacobianHom φ := by
  rw [jetGroupOneEquivGL, MulEquiv.trans_apply, jetMk_def, QuotientGroup.mk'_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective]
  exact QuotientGroup.kerLift_mk _ φ

end CongruenceOne
end CongruenceFiltration

/-! ### Polynomial truncation realization, affine space, and Krull dimension -/

section PolynomialRealization
section TruncPolyFamily

variable {σ R : Type*} [CommRing R] [Finite σ]

/-- Total-degree-`k` polynomial truncation family `i ↦ (f i).truncTotal (k + 1)`. -/
noncomputable def truncPolyFamily (k : ℕ) (f : σ → MvPowerSeries σ R) : σ → MvPolynomial σ R :=
  fun i ↦ (f i).truncTotal (k + 1)

/-- Definitional formula for `truncPolyFamily`. -/
theorem truncPolyFamily_def (k : ℕ) (f : σ → MvPowerSeries σ R) :
    truncPolyFamily k f = fun i ↦ (f i).truncTotal (k + 1) := by rfl

@[simp, grind =] theorem truncPolyFamily_apply (k : ℕ) (f : σ → MvPowerSeries σ R) (i : σ) :
    truncPolyFamily k f i = (f i).truncTotal (k + 1) := by rfl

/-- Coercing `truncPolyFamily k f` into `MvPowerSeries σ R` yields `truncTotalFamily k f`. -/
theorem coe_truncPolyFamily (k : ℕ) (f : σ → MvPowerSeries σ R) :
    (fun i ↦ ((truncPolyFamily k f i : MvPolynomial σ R) : MvPowerSeries σ R)) =
      truncTotalFamily k f := funext fun i ↦ by rw [truncPolyFamily_apply, truncTotalFamily_apply]

/-- Coordinatewise coercion of `truncPolyFamily k f i` agrees with `truncTotalFamily k f i`. -/
theorem coe_truncPolyFamily_apply (k : ℕ) (f : σ → MvPowerSeries σ R) (i : σ) :
    ((truncPolyFamily k f i : MvPolynomial σ R) : MvPowerSeries σ R) = truncTotalFamily k f i := by
  rw [truncPolyFamily_apply, truncTotalFamily_apply]

@[simp] theorem truncPolyFamily_X {k : ℕ} (hk : 1 ≤ k) :
    truncPolyFamily k (X : σ → MvPowerSeries σ R) = MvPolynomial.X := by
  classical
  funext i; ext d
  rw [truncPolyFamily_apply, ← MvPolynomial.coeff_coe, ← truncTotalFamily_apply,
    truncTotalFamily_X_of_pos hk, coeff_X, MvPolynomial.coeff_X]

end TruncPolyFamily

section BandSpaces

private lemma finite_degree_band (σ : Type*) [Finite σ] (a b : ℕ) :
    Finite {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} :=
  have hsub : {d : σ →₀ ℕ | a ≤ d.degree ∧ d.degree ≤ b} ⊆ {d : σ →₀ ℕ | d.degree ≤ b} :=
    fun _ h ↦ h.2
  ((Finsupp.finite_of_degree_le b (σ := σ)).subset hsub).to_subtype

private noncomputable def bandLinearEquiv (σ R : Type*) [CommRing R] [Finite σ] (a b : ℕ)
    (S : Submodule R (σ → MvPolynomial σ R))
    (hS : ∀ p : σ → MvPolynomial σ R,
      p ∈ S ↔ ∀ i (d : σ →₀ ℕ), ¬ (a ≤ d.degree ∧ d.degree ≤ b) → (p i).coeff d = 0) :
    S ≃ₗ[R] (σ × {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} → R) := by
  classical
  have hfin : Finite {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} := finite_degree_band σ a b
  let _ : Fintype {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} := Fintype.ofFinite _
  exact
    { toFun := fun p id ↦ (p.val id.1).coeff id.2.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun i ↦ ∑ d : {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b},
        MvPolynomial.monomial d.val (c (i, d)), (hS _).mpr fun i d hd ↦ by
          rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun e _ ↦ by
            rw [MvPolynomial.coeff_monomial, ite_eq_right]; rintro rfl; exact hd e.property⟩
      left_inv := fun p ↦ Subtype.ext (funext fun i ↦ MvPolynomial.ext _ _ fun d ↦ by
        rw [MvPolynomial.coeff_sum]
        by_cases hd : a ≤ d.degree ∧ d.degree ≤ b
        · rw [Finset.sum_eq_single ⟨d, hd⟩]
          · simp
          · intro e _ he
            rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ he (Subtype.ext h.symm)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero]
          · exact ((hS p.val).mp p.property i d hd).symm
          · intro e _; rw [MvPolynomial.coeff_monomial, ite_eq_right]; rintro rfl; exact hd
              e.property)
      right_inv := fun c ↦ funext fun ⟨i, d⟩ ↦ by
        dsimp only; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
        · simp
        · intro e _ he
          rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ he (Subtype.ext h.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem }

/-- The `R`-submodule `V_k(σ, R)` of constant-free polynomial tuples of total degree at most `k`. -/
def jetTruncSpace (σ R : Type*) [CommRing R] (k : ℕ) : Submodule R (σ → MvPolynomial σ R) where
  carrier := {p : σ → MvPolynomial σ R |
    ∀ i, (∀ d : σ →₀ ℕ, k < d.degree → (p i).coeff d = 0) ∧ MvPolynomial.constantCoeff (p i) = 0}
  zero_mem' _ := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' {p q} hp hq i := ⟨fun d hd ↦ by simp [(hp i).1 d hd, (hq i).1 d hd],
    by simp [(hp i).2, (hq i).2]⟩
  smul_mem' r {p} hp i := ⟨fun d hd ↦ by simp [(hp i).1 d hd],
    by rw [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
      (hp i).2, mul_zero]⟩

@[simp, grind =] theorem mem_jetTruncSpace_iff {σ R : Type*} [CommRing R] {k : ℕ}
    {p : σ → MvPolynomial σ R} :
    p ∈ jetTruncSpace σ R k ↔
      ∀ i, (∀ d : σ →₀ ℕ, k < d.degree → (p i).coeff d = 0) ∧
        MvPolynomial.constantCoeff (p i) = 0 := Iff.rfl

/-- Constant-free families truncate into `V_k(σ, R)`. -/
theorem truncPolyFamily_mem_jetTruncSpace {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    {f : σ → MvPowerSeries σ R} (hf₀ : ∀ i, constantCoeff (f i) = 0) :
    truncPolyFamily k f ∈ jetTruncSpace σ R k := fun i ↦
  ⟨fun d hd ↦ by rw [truncPolyFamily_apply, coeff_truncTotal_eq_zero _ (Nat.succ_le_of_lt hd)],
   by rw [truncPolyFamily_apply, constantCoeff_truncTotal_eq_ite, ite_eq_left (Nat.succ_pos k),
        hf₀ i]⟩

/-- If `p ∈ V_k(σ, R)`, then truncating `p` at total degree `k` returns `p`. -/
theorem truncPolyFamily_coe_of_mem_jetTruncSpace {σ R : Type*} [CommRing R] [Finite σ] {k : ℕ}
    {p : σ → MvPolynomial σ R} (hp : p ∈ jetTruncSpace σ R k) :
    truncPolyFamily k (fun i ↦ (p i : MvPowerSeries σ R)) = p := by
  funext i; ext d; rw [truncPolyFamily_apply, coeff_truncTotal_eq_ite]
  split_ifs with hd
  · rw [MvPolynomial.coeff_coe]
  · exact ((hp i).1 d (by omega)).symm

/-- Index type of non-constant monomial coordinates of total degree `≤ k` across all `σ`
components. -/
abbrev jetMonomialIdx (σ : Type*) (k : ℕ) : Type _ :=
  σ × {d : σ →₀ ℕ // 1 ≤ d.degree ∧ d.degree ≤ k}

/-- Linear isomorphism identifying `jetTruncSpace σ R k` with its monomial coefficient array. -/
noncomputable def jetTruncSpaceEquivFun (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    jetTruncSpace σ R k ≃ₗ[R] (jetMonomialIdx σ k → R) :=
  bandLinearEquiv σ R 1 k (jetTruncSpace σ R k) fun p ↦ by
    rw [mem_jetTruncSpace_iff]
    refine ⟨fun hp i d hd ↦ ?_, fun hp i ↦ ⟨fun d hd ↦ hp i d (by omega), ?_⟩⟩
    · by_cases hk : k < d.degree
      · exact (hp i).1 d hk
      · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
        subst hdz; rw [← MvPolynomial.constantCoeff_eq]; exact (hp i).2
    · rw [MvPolynomial.constantCoeff_eq]; exact hp i 0 (by simp)

/-- Forward evaluation of `jetTruncSpaceEquivFun`. -/
@[simp, grind =] theorem jetTruncSpaceEquivFun_apply (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ)
    (p : jetTruncSpace σ R k) (idx : jetMonomialIdx σ k) :
    jetTruncSpaceEquivFun σ R k p idx = (p.val idx.1).coeff idx.2.val := by
  rfl

/-- Inverse coefficient evaluation of `jetTruncSpaceEquivFun`. -/
@[simp] theorem jetTruncSpaceEquivFun_symm_apply_coeff (σ R : Type*) [CommRing R] [Finite σ]
    (k : ℕ) (c : jetMonomialIdx σ k → R) (i : σ) (d : σ →₀ ℕ) :
    (((jetTruncSpaceEquivFun σ R k).symm c : σ → MvPolynomial σ R) i).coeff d =
      if h : 1 ≤ d.degree ∧ d.degree ≤ k then c (i, ⟨d, h⟩) else 0 := by
  classical
  by_cases h : 1 ≤ d.degree ∧ d.degree ≤ k
  · rw [dite_eq_left h]
    have hcoeff := congrArg (fun f : jetMonomialIdx σ k → R ↦ f (i, ⟨d, h⟩))
      ((jetTruncSpaceEquivFun σ R k).apply_symm_apply c)
    simpa [jetTruncSpaceEquivFun_apply] using hcoeff
  · rw [dite_eq_right h]
    by_cases hk : k < d.degree
    · exact (((jetTruncSpaceEquivFun σ R k).symm c).property i).1 d hk
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      subst hdz
      rw [← MvPolynomial.constantCoeff_eq]
      exact (((jetTruncSpaceEquivFun σ R k).symm c).property i).2

/-- The affine subspace `⨁_{j=m+1}^k (R[X_σ]_j)^σ` parameterizing `G_{k, m}(σ, R)` for
`1 ≤ m ≤ k`. -/
def jetRelAffineSpace (σ R : Type*) [CommRing R] (k m : ℕ) :
    Submodule R (σ → MvPolynomial σ R) where
  carrier := {p : σ → MvPolynomial σ R |
    ∀ i, (∀ d : σ →₀ ℕ, k < d.degree → (p i).coeff d = 0) ∧
      (∀ d : σ →₀ ℕ, d.degree ≤ m → (p i).coeff d = 0)}
  zero_mem' _ := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {p q} hp hq i := ⟨fun d hd ↦ by simp [(hp i).1 d hd, (hq i).1 d hd],
    fun d hd ↦ by simp [(hp i).2 d hd, (hq i).2 d hd]⟩
  smul_mem' r {p} hp i := ⟨fun d hd ↦ by simp [(hp i).1 d hd], fun d hd ↦ by simp [(hp i).2 d hd]⟩

@[simp, grind =] theorem mem_jetRelAffineSpace_iff {σ R : Type*} [CommRing R] {k m : ℕ}
    {p : σ → MvPolynomial σ R} :
    p ∈ jetRelAffineSpace σ R k m ↔
      ∀ i, (∀ d : σ →₀ ℕ, k < d.degree → (p i).coeff d = 0) ∧
        (∀ d : σ →₀ ℕ, d.degree ≤ m → (p i).coeff d = 0) := Iff.rfl

private lemma jetRelAffineSpace_band_iff {σ R : Type*} [CommRing R] {k m : ℕ}
    (p : σ → MvPolynomial σ R) :
    p ∈ jetRelAffineSpace σ R k m ↔
      ∀ i (d : σ →₀ ℕ), ¬ (m + 1 ≤ d.degree ∧ d.degree ≤ k) → (p i).coeff d = 0 := by
  rw [mem_jetRelAffineSpace_iff]
  constructor
  · intro hp i d hd
    by_cases hk : k < d.degree
    · exact (hp i).1 d hk
    · exact (hp i).2 d (by omega)
  · intro hp i
    exact ⟨fun d hd ↦ hp i d (by omega), fun d hd ↦ hp i d (by omega)⟩

private lemma originJacobian_eq_one_of_coeff_single {σ R : Type*} [CommRing R] [DecidableEq σ]
    {f : σ → MvPowerSeries σ R} (hf : ∀ i j, coeff (Finsupp.single j 1) (f i - X i) = 0) :
    originJacobian f = 1 := by
  rw [← originJacobian_X (σ := σ) (R := R)]
  ext i j
  rw [originJacobian_eq_coeff_single, originJacobian_eq_coeff_single,
    ← sub_eq_zero, ← map_sub]
  exact hf i j

end BandSpaces

section PolyLocus

/-- The locus `P_k(σ, R) ⊆ V_k(σ, R)` of truncated polynomial tuples with invertible Jacobian. -/
def jetPolySet (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ] (k : ℕ) :
    Set (σ → MvPolynomial σ R) :=
  {p : σ → MvPolynomial σ R | p ∈ jetTruncSpace σ R k ∧
    IsUnit (originJacobian (fun i ↦ (p i : MvPowerSeries σ R))).det}

@[simp, grind =] theorem mem_jetPolySet_iff {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {k : ℕ} {p : σ → MvPolynomial σ R} :
    p ∈ jetPolySet σ R k ↔ p ∈ jetTruncSpace σ R k ∧
      IsUnit (originJacobian (fun i ↦ (p i : MvPowerSeries σ R))).det := Iff.rfl

/-- Every polynomial tuple in `P_k(σ, R)` induces a formal coordinate automorphism. -/
theorem isFormalCoordAuto_coe_of_mem_jetPolySet {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {k : ℕ} {p : σ → MvPolynomial σ R} (hp : p ∈ jetPolySet σ R k) :
    IsFormalCoordAuto (fun i ↦ (p i : MvPowerSeries σ R)) :=
  have hp' := mem_jetPolySet_iff.mp hp
  isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨fun i ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq, (mem_jetTruncSpace_iff.mp hp'.1 i).2],
    hp'.2⟩

/-- Every `φ : CoordAuto σ R` with `1 ≤ k` truncates into `P_k(σ, R)`. -/
theorem truncPolyFamily_mem_jetPolySet {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 1 ≤ k) (φ : CoordAuto σ R) :
    truncPolyFamily k (φ : σ → MvPowerSeries σ R) ∈ jetPolySet σ R k := by
  refine ⟨truncPolyFamily_mem_jetTruncSpace k φ.constantCoeff_apply, ?_⟩
  rw [coe_truncPolyFamily, originJacobian_truncTotalFamily hk]
  exact φ.isUnit_det_originJacobian

/-- For `k ≥ 1`, the canonical bijection `G_k(σ, R) ≃ P_k(σ, R)` sending `φ K_k ↦ φ_{\le k}`. -/
noncomputable def jetGroupEquivJetPoly (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 1 ≤ k) : JetGroup σ R k ≃ jetPolySet σ R k where
  toFun x := Quotient.liftOn' x
    (fun φ ↦ ⟨truncPolyFamily k (φ : σ → MvPowerSeries σ R), truncPolyFamily_mem_jetPolySet hk φ⟩)
    (fun φ ψ h ↦ Subtype.ext <| by
      have hmk : jetMk σ R k φ = jetMk σ R k ψ := by
        rw [jetMk_def]
        exact Quotient.sound h
      rw [jetMk_eq_iff] at hmk
      funext i; ext d
      have := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) hmk
      simpa [truncTotalFamily_apply, truncPolyFamily_apply, MvPolynomial.coeff_coe] using this)
  invFun p := jetMk σ R k ⟨fun i ↦ (p.val i : MvPowerSeries σ R),
    isFormalCoordAuto_coe_of_mem_jetPolySet p.property⟩
  left_inv x := by
    obtain ⟨φ, rfl⟩ := jetMk_surjective σ R k x
    rw [jetMk_eq_iff]
    change truncTotalFamily k
        (fun i ↦ ((truncPolyFamily k (φ : _) i : MvPolynomial σ R) : MvPowerSeries σ R)) =
      truncTotalFamily k (φ : σ → MvPowerSeries σ R)
    rw [coe_truncPolyFamily, truncTotalFamily_idem]
  right_inv p := Subtype.ext <|
    truncPolyFamily_coe_of_mem_jetTruncSpace (mem_jetPolySet_iff.mp p.property).1

@[simp] theorem jetGroupEquivJetPoly_mk {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 1 ≤ k) (φ : CoordAuto σ R) :
    (jetGroupEquivJetPoly σ R hk (jetMk σ R k φ) : σ → MvPolynomial σ R) =
      truncPolyFamily k (φ : σ → MvPowerSeries σ R) := by rfl

theorem jetGroupEquivJetPoly_symm_mk {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 1 ≤ k) (p : jetPolySet σ R k) :
    (jetGroupEquivJetPoly σ R hk).symm p =
      jetMk σ R k ⟨fun i ↦ (p.val i : MvPowerSeries σ R),
        isFormalCoordAuto_coe_of_mem_jetPolySet p.property⟩ := by rfl

@[simp] theorem jetGroupEquivJetPoly_one {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 1 ≤ k) :
    (jetGroupEquivJetPoly σ R hk 1 : σ → MvPolynomial σ R) = MvPolynomial.X := by
  rw [← (jetMk σ R k).map_one, jetGroupEquivJetPoly_mk, coe_one, truncPolyFamily_X hk]

/-- Under `jetGroupEquivJetPoly`, group multiplication corresponds to truncated composition
`(p ∘_subst q)_{\le k}`. -/
theorem jetGroupEquivJetPoly_mul {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 1 ≤ k) (x y : JetGroup σ R k) :
    (jetGroupEquivJetPoly σ R hk (x * y) : σ → MvPolynomial σ R) =
      truncPolyFamily k (substComp
        (fun i ↦ ((jetGroupEquivJetPoly σ R hk x : σ → MvPolynomial σ R) i : MvPowerSeries σ R))
        (fun i ↦ ((jetGroupEquivJetPoly σ R hk y : σ → MvPolynomial σ R) i :
          MvPowerSeries σ R))) := by
  obtain ⟨φ, rfl⟩ := jetMk_surjective σ R k x
  obtain ⟨ψ, rfl⟩ := jetMk_surjective σ R k y
  rw [← map_mul, jetGroupEquivJetPoly_mk, jetGroupEquivJetPoly_mk, jetGroupEquivJetPoly_mk,
    coe_truncPolyFamily, coe_truncPolyFamily]
  funext i; ext d
  simp only [truncPolyFamily_apply, ← MvPolynomial.coeff_coe, ← truncTotalFamily_apply]
  rw [coe_mul, truncTotalFamily_substComp_eq_truncTotalFamily _ ψ.constantCoeff_apply k]

/-- Under `jetGroupEquivJetPoly`, `jetProj` (`1 ≤ m ≤ k`) corresponds to `p ↦ p_{\le m}`. -/
theorem jetGroupEquivJetPoly_jetProj {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (x : JetGroup σ R k) :
    (jetGroupEquivJetPoly σ R hm (jetProj σ R hmk x) : σ → MvPolynomial σ R) =
      truncPolyFamily m
        (fun i ↦ ((jetGroupEquivJetPoly σ R (le_trans hm hmk) x : σ → MvPolynomial σ R) i :
          MvPowerSeries σ R)) := by
  obtain ⟨φ, rfl⟩ := jetMk_surjective σ R k x
  rw [jetProj_mk, jetGroupEquivJetPoly_mk, jetGroupEquivJetPoly_mk, coe_truncPolyFamily]
  funext i; ext d
  simp only [truncPolyFamily_apply, ← MvPolynomial.coeff_coe, ← truncTotalFamily_apply]
  rw [truncTotalFamily_truncTotalFamily_of_le hmk]

/-- The universal origin Jacobian determinant polynomial on the affine coordinate ring
`R[V_k(σ, R)]` (`k ≥ 1`). -/
noncomputable def universalOriginJacobianDet (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (hk : 1 ≤ k) : MvPolynomial (jetMonomialIdx σ k) R :=
  (Matrix.of fun i j ↦
    MvPolynomial.X (i, ⟨Finsupp.single j 1, by simp [hk]⟩)).det

/-- Evaluating `universalOriginJacobianDet` at the monomial coordinates of `p ∈ V_k(σ, R)` yields
`det J(p)`. -/
theorem eval_universalOriginJacobianDet (σ R : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (hk : 1 ≤ k) (p : jetTruncSpace σ R k) :
    MvPolynomial.eval (fun id ↦ (p.val id.1).coeff id.2.val)
        (universalOriginJacobianDet σ R k hk) =
      (originJacobian (fun i ↦ (p.val i : MvPowerSeries σ R))).det := by
  rw [universalOriginJacobianDet, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X,
    originJacobian_eq_coeff_single, MvPolynomial.coeff_coe]

/-- Over a nontrivial commutative ring, `universalOriginJacobianDet` is nonzero (`det J(X) = 1`). -/
theorem universalOriginJacobianDet_ne_zero (σ R : Type*) [CommRing R] [Nontrivial R] [Fintype σ]
    [DecidableEq σ] (k : ℕ) (hk : 1 ≤ k) :
    universalOriginJacobianDet σ R k hk ≠ 0 := by
  intro h0
  have hX : (MvPolynomial.X : σ → MvPolynomial σ R) ∈ jetTruncSpace σ R k := fun i ↦
    ⟨fun d hd ↦ by rw [MvPolynomial.coeff_X, ite_eq_right]; rintro rfl; simp at hd; omega, by simp⟩
  have hev := eval_universalOriginJacobianDet σ R k hk ⟨MvPolynomial.X, hX⟩
  rw [h0, map_zero] at hev
  have h1 : (originJacobian (fun i ↦ ((MvPolynomial.X i : MvPolynomial σ R) :
      MvPowerSeries σ R))).det = 1 := by
    have hcoe : (fun i ↦ ((MvPolynomial.X i : MvPolynomial σ R) : MvPowerSeries σ R)) =
        (X : σ → MvPowerSeries σ R) := funext fun i ↦ MvPolynomial.coe_X i
    rw [hcoe, originJacobian_X, Matrix.det_one]
  exact one_ne_zero (h1.symm.trans hev.symm)

/-- Adding any `p ∈ jetRelAffineSpace σ R k m` (`1 ≤ m`, `1 ≤ k`) to `MvPolynomial.X` yields a
polynomial tuple in `P_k(σ, R)` whose origin Jacobian is `1`. -/
theorem add_X_mem_jetPolySet {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {p : σ → MvPolynomial σ R}
    (hp : p ∈ jetRelAffineSpace σ R k m) : (MvPolynomial.X + p) ∈ jetPolySet σ R k := by
  have h1 : ∀ (i : σ) (d : σ →₀ ℕ), d.degree ≤ 1 → (p i).coeff d = 0 :=
    fun i d hd ↦ ((mem_jetRelAffineSpace_iff.mp hp) i).2 d (le_trans hd hm)
  refine ⟨fun i ↦ ⟨fun d hd ↦ ?_, ?_⟩, ?_⟩
  · rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, add_apply,
      ((mem_jetRelAffineSpace_iff.mp hp) i).1 d hd, add_zero, MvPolynomial.coeff_X, ite_eq_right]
    rintro rfl; simp at hd; omega
  · rw [Pi.add_apply, map_add, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_eq,
      h1 i 0 (by simp), zero_add]
  · have hJ : originJacobian (fun i ↦
        ((((MvPolynomial.X : σ → MvPolynomial σ R) + p) i : MvPolynomial σ R) :
          MvPowerSeries σ R)) = 1 := originJacobian_eq_one_of_coeff_single fun i j ↦ by
      rw [Pi.add_apply, MvPolynomial.coe_add, MvPolynomial.coe_X, add_sub_cancel_left,
        MvPolynomial.coeff_coe, h1 i (Finsupp.single j 1) (by simp)]
    rw [hJ, Matrix.det_one]; exact isUnit_one

/-- For `1 ≤ m ≤ k`, `G_{k, m}(σ, R)` bijects onto `jetRelAffineSpace σ R k m` via
`φ K_k ↦ φ_{\le k} - X`. -/
noncomputable def relCongruenceKernelEquivAffine (σ R : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    relCongruenceKernel σ R k m ≃ jetRelAffineSpace σ R k m where
  toFun x := ⟨(jetGroupEquivJetPoly σ R (le_trans hm hmk) x.val : σ → MvPolynomial σ R) -
      MvPolynomial.X, by
    obtain ⟨φ, hφ⟩ := jetMk_surjective σ R k x.val
    have hφm := (mem_relCongruenceKernel_iff hmk φ).mp (hφ ▸ x.property)
    rw [← hφ, jetGroupEquivJetPoly_mk, mem_jetRelAffineSpace_iff]
    intro i; refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
    · rw [Pi.sub_apply, AddMonoidAlgebra.coeff_sub_apply,
        ((truncPolyFamily_mem_jetTruncSpace k φ.constantCoeff_apply) i).1 d hd, zero_sub,
        neg_eq_zero, MvPolynomial.coeff_X, ite_eq_right]
      rintro rfl; simp at hd; omega
    · have hX := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i))
        ((mem_congruenceSubgroup_iff_of_pos hm).mp hφm)
      rw [coeff_truncTotalFamily, ite_eq_left hd] at hX
      rw [Pi.sub_apply, AddMonoidAlgebra.coeff_sub_apply, truncPolyFamily_apply,
        coeff_truncTotal_eq_ite, ite_eq_left (Nat.lt_succ_of_le (le_trans hd hmk)),
        ← MvPolynomial.coeff_coe, MvPolynomial.coe_X, hX, sub_self]⟩
  invFun p :=
    let q := (MvPolynomial.X : σ → MvPolynomial σ R) + p.val
    have hq := add_X_mem_jetPolySet (le_trans hm hmk) hm p.property
    ⟨(jetGroupEquivJetPoly σ R (le_trans hm hmk)).symm ⟨q, hq⟩, by
      rw [jetGroupEquivJetPoly_symm_mk (le_trans hm hmk) ⟨q, hq⟩,
        mem_relCongruenceKernel_iff hmk, mem_congruenceSubgroup_iff_of_pos hm]
      funext i; ext d; rw [coeff_truncTotalFamily, coe_mk]
      split_ifs with hd
      · simp only [q, Pi.add_apply, MvPolynomial.coe_add, MvPolynomial.coe_X, map_add,
          MvPolynomial.coeff_coe, (p.property i).2 d hd, add_zero]
      · rw [coeff_X, ite_eq_right]; rintro rfl; simp at hd; omega⟩
  left_inv x := Subtype.ext <| by
    dsimp only; rw [Equiv.symm_apply_eq]; apply Subtype.ext; funext i; simp
  right_inv p := Subtype.ext <| by
    dsimp only
    have hback := congrArg Subtype.val
      ((jetGroupEquivJetPoly σ R (le_trans hm hmk)).apply_symm_apply
        ⟨MvPolynomial.X + p.val, add_X_mem_jetPolySet (le_trans hm hmk) hm p.property⟩)
    rw [hback, add_sub_cancel_left]

/-- Forward evaluation of `relCongruenceKernelEquivAffine`. -/
@[simp] theorem relCongruenceKernelEquivAffine_apply (σ R : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (x : relCongruenceKernel σ R k m) :
    (relCongruenceKernelEquivAffine σ R hm hmk x : σ → MvPolynomial σ R) =
      (jetGroupEquivJetPoly σ R (le_trans hm hmk) x.val : σ → MvPolynomial σ R) -
        MvPolynomial.X := by rfl

/-- Inverse evaluation of `relCongruenceKernelEquivAffine`. -/
@[simp] theorem relCongruenceKernelEquivAffine_symm_apply (σ R : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (p : jetRelAffineSpace σ R k m) :
    ((relCongruenceKernelEquivAffine σ R hm hmk).symm p : JetGroup σ R k) =
      (jetGroupEquivJetPoly σ R (le_trans hm hmk)).symm
        ⟨MvPolynomial.X + p.val, add_X_mem_jetPolySet (le_trans hm hmk) hm p.property⟩ := by rfl

end PolyLocus

section Dimensions

/-- Combinatorial stars-and-bars count of multi-indices `d : σ →₀ ℕ` of total degree `j`. -/
theorem card_degree_eq (σ : Type*) [Fintype σ] (j : ℕ) :
    Nat.card {d : σ →₀ ℕ // d.degree = j} = (Fintype.card σ + j - 1).choose j := by
  classical
  have h1 : {d : σ →₀ ℕ // d.degree = j} ≃ Sym σ j :=
    (Equiv.subtypeEquivRight fun d ↦ by simp [Finsupp.degree_apply, Finsupp.sum]).trans
      (Sym.equivNatSum σ j).symm
  rw [Nat.card_congr h1, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

private lemma card_degree_band (σ : Type*) [Fintype σ] (a b : ℕ) :
    Nat.card {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} =
      ∑ j ∈ Finset.Icc a b, (Fintype.card σ + j - 1).choose j := by
  classical
  have hfinBand := finite_degree_band σ a b
  have hfinDeg : ∀ j : Finset.Icc a b, Finite {d : σ →₀ ℕ // d.degree = j.val} := fun j ↦
    (Finsupp.finite_of_degree_eq j.val (σ := σ)).to_subtype
  let _ : Fintype {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} := Fintype.ofFinite _
  let _ : ∀ j : Finset.Icc a b, Fintype {d : σ →₀ ℕ // d.degree = j.val} :=
      fun j ↦ Fintype.ofFinite _
  let f : {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} → Finset.Icc a b :=
    fun d ↦ ⟨d.val.degree, Finset.mem_Icc.mpr d.property⟩
  have hfib : (j : Finset.Icc a b) × {d : σ →₀ ℕ // d.degree = j.val} ≃
      (j : Finset.Icc a b) × {d : {d : σ →₀ ℕ // a ≤ d.degree ∧ d.degree ≤ b} // f d = j} :=
    Equiv.sigmaCongrRight fun j ↦
      { toFun := fun d ↦ ⟨⟨d.val, d.property.symm ▸ Finset.mem_Icc.mp j.property⟩, Subtype.ext
          d.property⟩
        invFun := fun x ↦ ⟨x.val.val, congrArg Subtype.val x.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans hfib.symm), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  trans ∑ j : Finset.Icc a b, (Fintype.card σ + j.val - 1).choose j.val
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.card_eq_fintype_card, card_degree_eq]
  · exact Finset.sum_coe_sort (Finset.Icc a b) fun j ↦ (Fintype.card σ + j - 1).choose j

/-- Cardinality of the coordinate index `jetMonomialIdx σ k`. -/
theorem card_jetMonomialIdx (σ : Type*) [Fintype σ] (k : ℕ) :
    Nat.card (jetMonomialIdx σ k) =
      Fintype.card σ * ∑ j ∈ Finset.Icc 1 k, (Fintype.card σ + j - 1).choose j := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, card_degree_band]

/-- Over a field `K`, the vector-space dimension of `V_k(σ, K)` is
`|σ| * ∑_{j=1}^k binom(|σ| + j - 1, j)`. -/
theorem finrank_jetTruncSpace (σ K : Type*) [Field K] [Fintype σ] (k : ℕ) :
    Module.finrank K (jetTruncSpace σ K k) =
      Fintype.card σ * ∑ j ∈ Finset.Icc 1 k, (Fintype.card σ + j - 1).choose j := by
  classical
  have hfinBand := finite_degree_band σ 1 k
  have hfin : Finite (jetMonomialIdx σ k) := inferInstance
  let _ : Fintype (jetMonomialIdx σ k) := Fintype.ofFinite _
  rw [LinearEquiv.finrank_eq (jetTruncSpaceEquivFun σ K k), Module.finrank_pi_fintype,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, Module.finrank_self, mul_one,
    ← Nat.card_eq_fintype_card, card_jetMonomialIdx]

/-- Over a field `K`, the relative affine space `jetRelAffineSpace σ K k m` has dimension
`|σ| * ∑_{j=m+1}^k binom(|σ| + j - 1, j)`. -/
theorem finrank_jetRelAffineSpace (σ K : Type*) [Field K] [Fintype σ] (k m : ℕ) :
    Module.finrank K (jetRelAffineSpace σ K k m) =
      Fintype.card σ * ∑ j ∈ Finset.Icc (m + 1) k, (Fintype.card σ + j - 1).choose j := by
  classical
  let idx := σ × {d : σ →₀ ℕ // m + 1 ≤ d.degree ∧ d.degree ≤ k}
  have hfinBand := finite_degree_band σ (m + 1) k; have hfin : Finite idx := inferInstance
  let _ : Fintype idx := Fintype.ofFinite _
  rw [LinearEquiv.finrank_eq (bandLinearEquiv σ K (m + 1) k (jetRelAffineSpace σ K k m)
      jetRelAffineSpace_band_iff), Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Module.finrank_self, mul_one, ← Nat.card_eq_fintype_card, Nat.card_prod,
    Nat.card_eq_fintype_card, card_degree_band]

/-- When `|σ| = 1`, `finrank_jetRelAffineSpace` simplifies to `k - m`. -/
theorem finrank_jetRelAffineSpace_of_card_eq_one (σ K : Type*) [Field K] [Fintype σ]
    (hσ : Fintype.card σ = 1) (k m : ℕ) :
    Module.finrank K (jetRelAffineSpace σ K k m) = k - m := by
  rw [finrank_jetRelAffineSpace, hσ, one_mul]
  have hsum : ∑ j ∈ Finset.Icc (m + 1) k, (1 + j - 1).choose j =
      ∑ _j ∈ Finset.Icc (m + 1) k, 1 := Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

/-- The Krull dimension of the principal Zariski-open locus coordinate ring
`K[V_k(σ, K)]_{\det J}` equals `|σ| * ∑_{j=1}^k binom(|σ| + j - 1, j)`. -/
theorem ringKrullDim_jetPolyCoordRing (σ K : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (hk : 1 ≤ k) :
    ringKrullDim (Localization.Away (universalOriginJacobianDet σ K k hk)) =
      ((Fintype.card σ * ∑ j ∈ Finset.Icc 1 k, (Fintype.card σ + j - 1).choose j : ℕ) :
        WithBot ℕ∞) := by
  have hfinBand := finite_degree_band σ 1 k
  have hfin : Finite (jetMonomialIdx σ k) := inferInstance
  rw [TauCeti.ringKrullDim_localization_away K (universalOriginJacobianDet_ne_zero σ K k hk)
      (Localization.Away (universalOriginJacobianDet σ K k hk)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, card_jetMonomialIdx]

end Dimensions

end PolynomialRealization

/-! ### Projective limit isomorphism onto `TauCeti.completedGroup` -/

section ProjectiveLimit

universe u v

/-- The inverse-system functor `ℕᵒᵖ ⥤ GrpCat` of finite-order jet groups `G_k(σ, R)` and
truncation projections `π_{k, m}`. -/
@[expose] noncomputable def jetGroupTower (σ : Type u) (R : Type v) [CommRing R] [Finite σ] :
    ℕᵒᵖ ⥤ GrpCat.{max u v} where
  obj n := GrpCat.of (JetGroup σ R n.unop)
  map f := GrpCat.ofHom (jetProj σ R (leOfHom f.unop))
  map_id _ := by apply GrpCat.hom_ext; exact jetProj_refl σ R _
  map_comp f g := by
    apply GrpCat.hom_ext
    exact (jetProj_comp σ R (leOfHom g.unop) (leOfHom f.unop)).symm

/-- Every successive transition map in `jetGroupTower σ R` is surjective. -/
theorem jetGroupTower_surjective (σ : Type u) (R : Type v) [CommRing R] [Finite σ] (n : ℕ) :
    Function.Surjective ((jetGroupTower σ R).map (homOfLE (Nat.le_succ n)).op) :=
  jetProj_surjective σ R (Nat.le_succ n)

private noncomputable def towerMk (σ : Type u) (R : Type v) [CommRing R] [Finite σ]
    (k : ℕ) : CoordAuto σ R →* ((jetGroupTower σ R).obj (op k)) :=
  jetMk σ R k

private lemma towerMk_compat (σ : Type u) (R : Type v) [CommRing R] [Finite σ] (k l : ℕ)
    (h : k ≤ l) :
    ((jetGroupTower σ R).map (homOfLE h).op).hom.comp (towerMk σ R l) = towerMk σ R k :=
  MonoidHom.ext fun φ ↦ jetProj_mk h φ

/-- Canonical **projective limit isomorphism** `CoordAuto σ R ≃* completedGroup (jetGroupTower σ R)`
sending `φ` to `(φ K_k)_{k ∈ ℕ}`. -/
noncomputable def coordAutoEquivCompletedGroup (σ : Type u) (R : Type v) [CommRing R] [Finite σ] :
    CoordAuto σ R ≃* TauCeti.completedGroup (jetGroupTower σ R) :=
  MulEquiv.ofBijective (TauCeti.CompletedGroup.lift (towerMk σ R) (towerMk_compat σ R))
    ⟨(injective_iff_map_eq_one _).mpr fun φ hφ ↦ by
      have hmem : φ ∈ ⨅ k : ℕ, congruenceSubgroup σ R k := Subgroup.mem_iInf.mpr fun k ↦ by
        rw [← ker_jetMk, MonoidHom.mem_ker]
        have hpk := congrArg (TauCeti.CompletedGroup.projection k) hφ
        rwa [map_one, TauCeti.CompletedGroup.projection_lift] at hpk
      rwa [iInf_congruenceSubgroup, Subgroup.mem_bot] at hmem,
    by
      classical
      cases nonempty_fintype σ
      intro g
      choose ψ hψ using fun k ↦ jetMk_surjective σ R k (TauCeti.CompletedGroup.projection k g)
      have hcompatTrunc : ∀ {m k : ℕ}, m ≤ k →
          truncTotalFamily m (ψ k : σ → MvPowerSeries σ R) =
            truncTotalFamily m (ψ m : σ → MvPowerSeries σ R) := fun {m k} hmk ↦ by
        rw [← jetMk_eq_iff, ← jetProj_mk hmk (ψ k)]
        exact (congrArg ((jetGroupTower σ R).map (homOfLE hmk).op) (hψ k)).trans
          ((TauCeti.CompletedGroup.map_projection m k hmk g).trans (hψ m).symm)
      let fam : σ → MvPowerSeries σ R := fun i d ↦
        coeff d ((ψ (max d.degree 1) : σ → MvPowerSeries σ R) i)
      have hcoeff : ∀ (k : ℕ), 1 ≤ k → ∀ (i : σ) (d : σ →₀ ℕ), d.degree ≤ k →
          coeff d (fam i) = coeff d ((ψ k : σ → MvPowerSeries σ R) i) := fun k hk i d hdk ↦ by
        rw [coeff_apply]
        have hc := congrArg (fun u : σ → MvPowerSeries σ R ↦ coeff d (u i))
          (hcompatTrunc (max_le hdk hk))
        rw [coeff_truncTotalFamily, coeff_truncTotalFamily, ite_eq_left (le_max_left _ _),
          ite_eq_left (le_max_left _ _)] at hc; exact hc.symm
      have hfam0 : ∀ i, constantCoeff (fam i) = 0 := fun i ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply, hcoeff 1 le_rfl i 0 (by simp),
          coeff_zero_eq_constantCoeff_apply, (ψ 1).constantCoeff_apply]
      have hJ : originJacobian fam = originJacobian (ψ 1 : σ → MvPowerSeries σ R) := by
        ext i j; rw [originJacobian_eq_coeff_single, originJacobian_eq_coeff_single,
          hcoeff 1 le_rfl i (Finsupp.single j 1) (by simp)]
      have hfamAuto : IsFormalCoordAuto fam := isFormalCoordAuto_iff_isUnit_det.mpr
        ⟨hfam0, hJ ▸ (ψ 1).isUnit_det_originJacobian⟩
      refine ⟨⟨fam, hfamAuto⟩, TauCeti.CompletedGroup.ext fun k ↦ ?_⟩
      rw [TauCeti.CompletedGroup.projection_lift]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact @Subsingleton.elim (JetGroup σ R 0) (subsingleton_jetGroup_zero σ R) _ _
      · refine Eq.trans (jetMk_eq_iff.mpr <| funext fun i ↦ MvPowerSeries.ext fun d ↦ ?_) (hψ k)
        rw [coeff_truncTotalFamily, coeff_truncTotalFamily]
        split_ifs with hd
        · exact hcoeff k hk i d hd
        · rfl⟩

@[simp] theorem projection_coordAutoEquivCompletedGroup (σ : Type u) (R : Type v) [CommRing R]
    [Finite σ] (k : ℕ) (φ : CoordAuto σ R) :
    TauCeti.CompletedGroup.projection k (coordAutoEquivCompletedGroup σ R φ) = jetMk σ R k φ :=
  TauCeti.CompletedGroup.projection_lift (towerMk σ R) (towerMk_compat σ R) k φ

end ProjectiveLimit

/-! ### Commutator filtration and abelian quotients `G_{k, m}(σ, R)` -/

section AbelianQuotients

section CommutatorFiltration

variable {σ R : Type*} [CommRing R] [Finite σ]

private lemma le_order_substComp_sub_linearized {a b : ℕ}
    {φ ψ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R a) (hψ : ψ ∈ congruenceSubgroup σ R b)
    (i : σ) :
    ((a + b + 1 : ℕ) : ℕ∞) ≤
      (substComp (φ : σ → MvPowerSeries σ R) ψ i - (φ i + ψ i - X i)).order := by
  have ha := (mem_congruenceSubgroup_iff_order).mp hφ i
  have hb : ∀ j, ((b + 1 : ℕ) : ℕ∞) ≤ (ψ j - X j).order :=
    (mem_congruenceSubgroup_iff_order).mp hψ
  have hsub := le_order_subst_sub_subst ha
    (hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply)
    (hasSubst_of_constantCoeff_zero constantCoeff_X)
    ψ.constantCoeff_apply constantCoeff_X hb
  have heq : (φ i - X i).subst (ψ : σ → MvPowerSeries σ R) - (φ i - X i).subst X =
      substComp (φ : σ → MvPowerSeries σ R) ψ i - (φ i + ψ i - X i) := by
    rw [subst_sub (hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply),
      subst_X (hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply), subst_self,
      substComp_apply]
    change subst (⇑ψ) (φ i) - ψ i - (φ i - X i) = subst (⇑ψ) (φ i) - (φ i + ψ i - X i)
    ring
  rw [heq] at hsub
  refine le_trans ?_ hsub
  exact_mod_cast (by omega : a + b + 1 ≤ b + 1 + (a + 1) - 1)

private lemma truncTotalFamily_mul_eq_add_sub {a b : ℕ}
    {φ ψ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R a) (hψ : ψ ∈ congruenceSubgroup σ R b) :
    truncTotalFamily (a + b) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily (a + b)
        ((φ : σ → MvPowerSeries σ R) + (ψ : σ → MvPowerSeries σ R) - X) := by
  rw [coe_mul, truncTotalFamily_eq_iff_le_order]
  intro i
  simpa [Pi.sub_apply, Pi.add_apply] using le_order_substComp_sub_linearized hφ hψ i

/-- **Commutator truncation symmetry**: for `φ ∈ K_a(σ, R)` and `ψ ∈ K_b(σ, R)`,
`(φ * ψ)_{\le a + b} = (ψ * φ)_{\le a + b}`. -/
theorem truncTotalFamily_mul_comm_of_mem_congruenceSubgroup (a b : ℕ)
    {φ ψ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R a) (hψ : ψ ∈ congruenceSubgroup σ R b) :
    truncTotalFamily (a + b) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily (a + b) ((ψ * φ : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  rw [truncTotalFamily_mul_eq_add_sub hφ hψ, add_comm a b, truncTotalFamily_mul_eq_add_sub hψ hφ,
    add_comm (φ : σ → MvPowerSeries σ R) (ψ : σ → MvPowerSeries σ R)]

/-- **Commutator filtration**: `[K_a(σ, R), K_b(σ, R)] ≤ K_{a + b}(σ, R)` for all `a, b : ℕ`. -/
theorem commutator_congruenceSubgroup_le (a b : ℕ) :
    ⁅congruenceSubgroup σ R a, congruenceSubgroup σ R b⁆ ≤ congruenceSubgroup σ R (a + b) := by
  rw [Subgroup.commutator_le]; intro φ hφ ψ hψ
  rw [← ker_jetMk, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv,
    map_inv, mul_assoc (jetMk σ R (a + b) φ * _), ← mul_inv_rev, mul_inv_eq_one, ← map_mul,
    ← map_mul, jetMk_eq_iff]
  exact truncTotalFamily_mul_comm_of_mem_congruenceSubgroup a b hφ hψ

/-- **Abelianness of relative congruence kernels**: whenever `k ≤ 2 * m` (in particular for
`m ≤ k ≤ 2 * m`), `G_{k, m}(σ, R)` is abelian. -/
theorem isMulCommutative_relCongruenceKernel {k m : ℕ} (hk2m : k ≤ 2 * m) :
    IsMulCommutative (relCongruenceKernel σ R k m) := by
  have hbot : ⁅relCongruenceKernel σ R k m, relCongruenceKernel σ R k m⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]; rintro x ⟨φ, hφ, rfl⟩ y ⟨ψ, hψ, rfl⟩
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, ← map_mul, ← map_mul, jetMk_eq_iff,
      ← truncTotalFamily_truncTotalFamily_of_le hk2m ((φ * ψ : CoordAuto σ R) : _),
      ← truncTotalFamily_truncTotalFamily_of_le hk2m ((ψ * φ : CoordAuto σ R) : _),
      show 2 * m = m + m by omega, truncTotalFamily_mul_comm_of_mem_congruenceSubgroup m m hφ hψ]
  exact Subgroup.commutator_self_eq_bot_iff.mp hbot

/-- **Linearized multiplication at order `2m`**: for `1 ≤ m` and `φ, ψ ∈ K_m(σ, R)`,
`(φ * ψ)_{\le 2m} = X + (φ_{\le 2m} - X) + (ψ_{\le 2m} - X)`. -/
theorem truncTotalFamily_mul_of_mem_congruenceSubgroup {m : ℕ} (hm : 1 ≤ m)
    {φ ψ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R m) (hψ : ψ ∈ congruenceSubgroup σ R m) :
    truncTotalFamily (2 * m) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      (X : σ → MvPowerSeries σ R) +
        (truncTotalFamily (2 * m) (φ : σ → MvPowerSeries σ R) - X) +
        (truncTotalFamily (2 * m) (ψ : σ → MvPowerSeries σ R) - X) := by
  rw [show 2 * m = m + m by omega, truncTotalFamily_mul_eq_add_sub hφ hψ, truncTotalFamily_sub,
    truncTotalFamily_add, truncTotalFamily_X_of_pos (by omega : 0 < m + m)]
  abel

/-- **Linearized multiplication at order `k`** for `1 ≤ m`, `1 ≤ k`, and `k ≤ 2m`. -/
theorem truncTotalFamily_mul_of_mem_congruenceSubgroup_of_le {k m : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hk2m : k ≤ 2 * m) {φ ψ : CoordAuto σ R}
    (hφ : φ ∈ congruenceSubgroup σ R m) (hψ : ψ ∈ congruenceSubgroup σ R m) :
    truncTotalFamily k ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      (X : σ → MvPowerSeries σ R) +
        (truncTotalFamily k (φ : σ → MvPowerSeries σ R) - X) +
        (truncTotalFamily k (ψ : σ → MvPowerSeries σ R) - X) := by
  calc truncTotalFamily k ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R)
      = truncTotalFamily k (truncTotalFamily (2 * m) ((φ * ψ : CoordAuto σ R) : _)) :=
          (truncTotalFamily_truncTotalFamily_of_le hk2m _).symm
    _ = (X : σ → MvPowerSeries σ R) + (truncTotalFamily k (φ : _) - X) +
          (truncTotalFamily k (ψ : _) - X) := by
          rw [truncTotalFamily_mul_of_mem_congruenceSubgroup hm hφ hψ]
          simp only [truncTotalFamily_add, truncTotalFamily_sub, truncTotalFamily_X_of_pos hk,
            truncTotalFamily_truncTotalFamily_of_le hk2m]

private lemma truncTotalFamily_nsmul (k s : ℕ) (f : σ → MvPowerSeries σ R) :
    truncTotalFamily k (s • f) = s • truncTotalFamily k f := by
  induction s with
  | zero => simp
  | succ s ih => rw [succ_nsmul, truncTotalFamily_add, ih, succ_nsmul]

/-- **Power linearity at order `2m`**: for `1 ≤ m`, `φ ∈ K_m(σ, R)`, and `s : ℕ`,
`(φ ^ s)_{\le 2m} = X + s • (φ_{\le 2m} - X)`. -/
theorem truncTotalFamily_pow_of_mem_congruenceSubgroup {m : ℕ} (hm : 1 ≤ m)
    {φ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R m) (s : ℕ) :
    truncTotalFamily (2 * m) ((φ ^ s : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      (X : σ → MvPowerSeries σ R) + s • (truncTotalFamily (2 * m) (φ : _) - X) := by
  induction s with
  | zero =>
    rw [pow_zero, coe_one, truncTotalFamily_X_of_pos (by omega : 0 < 2 * m), zero_smul, add_zero]
  | succ s ih =>
    have hpowm : φ ^ s ∈ congruenceSubgroup σ R m := (congruenceSubgroup σ R m).pow_mem hφ s
    rw [pow_succ, truncTotalFamily_mul_of_mem_congruenceSubgroup hm hpowm hφ, ih, succ_nsmul']
    abel

/-- **Power linearity at order `k`** for `1 ≤ m`, `1 ≤ k`, and `k ≤ 2m`. -/
theorem truncTotalFamily_pow_of_mem_congruenceSubgroup_of_le {k m : ℕ} (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hk2m : k ≤ 2 * m) {φ : CoordAuto σ R}
    (hφ : φ ∈ congruenceSubgroup σ R m) (s : ℕ) :
    truncTotalFamily k ((φ ^ s : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      (X : σ → MvPowerSeries σ R) + s • (truncTotalFamily k (φ : _) - X) := by
  calc truncTotalFamily k ((φ ^ s : CoordAuto σ R) : σ → MvPowerSeries σ R)
      = truncTotalFamily k (truncTotalFamily (2 * m) ((φ ^ s : CoordAuto σ R) : _)) :=
          (truncTotalFamily_truncTotalFamily_of_le hk2m _).symm
    _ = (X : σ → MvPowerSeries σ R) + s • (truncTotalFamily k (φ : _) - X) := by
          rw [truncTotalFamily_pow_of_mem_congruenceSubgroup hm hφ s, truncTotalFamily_add,
            truncTotalFamily_X_of_pos hk, truncTotalFamily_nsmul, truncTotalFamily_sub,
            truncTotalFamily_X_of_pos hk, truncTotalFamily_truncTotalFamily_of_le hk2m]

end CommutatorFiltration

section DirectSumIso

variable {σ R : Type*} [CommRing R]

/-- Any direct sum of homogeneous components in degrees `m + 1 .. k` lies in
`jetRelAffineSpace σ R k m`. -/
theorem sum_homog_mem_jetRelAffineSpace {k m : ℕ}
    (g : (j : Finset.Icc (m + 1) k) → (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) :
    (fun i ↦ ∑ j : Finset.Icc (m + 1) k, (g j i : MvPolynomial σ R)) ∈
      jetRelAffineSpace σ R k m := by
  have hzero : ∀ (i : σ) (d : σ →₀ ℕ), ¬ (m + 1 ≤ d.degree ∧ d.degree ≤ k) →
      (∑ j : Finset.Icc (m + 1) k, (g j i : MvPolynomial σ R)).coeff d = 0 := fun i d hd ↦ by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.property
    exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (g j i).property).coeff_eq_zero (by omega)
  exact fun i ↦ ⟨fun d hd ↦ hzero i d (by omega), fun d hd ↦ hzero i d (by omega)⟩

/-- A degree-`k` (`2 ≤ k`) homogeneous polynomial tuple lies in
`jetRelAffineSpace σ R k (k - 1)`. -/
theorem homog_mem_jetRelAffineSpace {k : ℕ} (hk : 2 ≤ k)
    (p : σ → MvPolynomial.homogeneousSubmodule σ R k) :
    (fun i ↦ (p i : MvPolynomial σ R)) ∈ jetRelAffineSpace σ R k (k - 1) := fun i ↦
  ⟨fun d hd ↦ ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (p i).property).coeff_eq_zero
      (by omega),
   fun d hd ↦ ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (p i).property).coeff_eq_zero
       (by omega)⟩

private noncomputable def jetRelAffineSpace_to_directSum (k m : ℕ) :
    (jetRelAffineSpace σ R k m : Type _) ≃+
      (⨁ j : Finset.Icc (m + 1) k, (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) := by
  classical
  let e1 : (jetRelAffineSpace σ R k m : Type _) ≃+
      ((j : Finset.Icc (m + 1) k) → (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) :=
    { toFun := fun p j i ↦ ⟨MvPolynomial.homogeneousComponent j.val (p.val i),
        MvPolynomial.homogeneousComponent_mem _ _⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
      invFun := fun g ↦ ⟨_, sum_homog_mem_jetRelAffineSpace g⟩
      left_inv := fun p ↦ Subtype.ext (funext fun i ↦ MvPolynomial.ext _ _ fun d ↦ by
        dsimp only; rw [MvPolynomial.coeff_sum]
        by_cases hd : d.degree ∈ Finset.Icc (m + 1) k
        · rw [Finset.sum_eq_single ⟨d.degree, hd⟩]
          · simp [MvPolynomial.coeff_homogeneousComponent]
          · intro j _ hj; rw [MvPolynomial.coeff_homogeneousComponent,
              ite_eq_right fun h ↦ hj (Subtype.ext h.symm)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero]
          · rw [Finset.mem_Icc] at hd
            rcases lt_or_ge k d.degree with hk | hk
            · exact ((p.property i).1 d hk).symm
            · exact ((p.property i).2 d (by omega)).symm
          · intro j _; rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right]
            intro heq; exact absurd (heq ▸ j.property) hd)
      right_inv := fun g ↦ funext fun j ↦ funext fun i ↦ Subtype.ext (by
        dsimp only; rw [map_sum, Finset.sum_eq_single j]
        · rw [MvPolynomial.homogeneousComponent_of_mem (g j i).property, ite_eq_left rfl]
        · intro j' _ hj'; rw [MvPolynomial.homogeneousComponent_of_mem (g j' i).property,
            ite_eq_right fun h ↦ hj' (Subtype.ext h.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem) }
  exact e1.trans (DirectSum.addEquivProd (fun j : Finset.Icc (m + 1) k ↦
    (σ → MvPolynomial.homogeneousSubmodule σ R j.val))).symm

private lemma jetRelAffineSpace_to_directSum_apply (k m : ℕ) (p : jetRelAffineSpace σ R k m)
    (j : Finset.Icc (m + 1) k) (i : σ) :
    ((jetRelAffineSpace_to_directSum k m p) j i : MvPolynomial σ R) =
      MvPolynomial.homogeneousComponent j.val (p.val i) := by
  classical
  unfold jetRelAffineSpace_to_directSum
  dsimp only [AddEquiv.trans_apply]
  exact congrArg (fun fn : ((j : Finset.Icc (m + 1) k) →
      (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) ↦ (fn j i : MvPolynomial σ R))
    ((DirectSum.addEquivProd _).apply_symm_apply
      (fun j i ↦ ⟨MvPolynomial.homogeneousComponent j.val (p.val i),
        MvPolynomial.homogeneousComponent_mem _ _⟩))

variable [Fintype σ] [DecidableEq σ]

private lemma coeff_relCongruenceKernelEquivAffine {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (γ : CoordAuto σ R) (hγ : jetMk σ R k γ ∈ relCongruenceKernel σ R k m)
    (i : σ) (d : σ →₀ ℕ) :
    ((relCongruenceKernelEquivAffine σ R hm hmk ⟨jetMk σ R k γ, hγ⟩ :
      σ → MvPolynomial σ R) i).coeff d =
      coeff d (truncTotalFamily k (γ : σ → MvPowerSeries σ R) i - X i) := by
  change (truncPolyFamily k (γ : _) i - MvPolynomial.X i).coeff d = _
  rw [AddMonoidAlgebra.coeff_sub_apply, map_sub, ← MvPolynomial.coeff_coe,
    coe_truncPolyFamily_apply, ← MvPolynomial.coeff_coe, MvPolynomial.coe_X]

/-- **Additive direct-sum isomorphism**: for `1 ≤ m ≤ k ≤ 2m`,
`G_{k, m}(σ, R) ≃* Multiplicative (⨁ j : Icc (m + 1) k, (σ → R[X_σ]_j))`. -/
noncomputable def relCongruenceKernelEquivDirectSum {k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk2m : k ≤ 2 * m) :
    relCongruenceKernel σ R k m ≃*
      Multiplicative (⨁ j : Finset.Icc (m + 1) k,
        (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) :=
  let e : relCongruenceKernel σ R k m ≃* Multiplicative (jetRelAffineSpace σ R k m) :=
    { toEquiv := (relCongruenceKernelEquivAffine σ R hm hmk).trans Multiplicative.ofAdd
      map_mul' := fun x y ↦ by
        obtain ⟨φ, hφeq⟩ := jetMk_surjective σ R k x.val
        obtain ⟨ψ, hψeq⟩ := jetMk_surjective σ R k y.val
        have hxmem : jetMk σ R k φ ∈ relCongruenceKernel σ R k m := hφeq ▸ x.property
        have hymem : jetMk σ R k ψ ∈ relCongruenceKernel σ R k m := hψeq ▸ y.property
        have hxymem : jetMk σ R k (φ * ψ) ∈ relCongruenceKernel σ R k m := by
          rw [map_mul, hφeq, hψeq]; exact
              (relCongruenceKernel σ R k m).mul_mem x.property y.property
        have hmul := truncTotalFamily_mul_of_mem_congruenceSubgroup_of_le hm (le_trans hm hmk) hk2m
          ((mem_relCongruenceKernel_iff hmk φ).mp hxmem)
          ((mem_relCongruenceKernel_iff hmk ψ).mp hymem)
        have hx : x = ⟨jetMk σ R k φ, hxmem⟩ := Subtype.ext hφeq.symm
        have hy : y = ⟨jetMk σ R k ψ, hymem⟩ := Subtype.ext hψeq.symm
        have hxy : x * y = ⟨jetMk σ R k (φ * ψ), hxymem⟩ := Subtype.ext (by
          change x.val * y.val = jetMk σ R k (φ * ψ); rw [← hφeq, ← hψeq, map_mul])
        apply Equiv.injective Multiplicative.toAdd; rw [toAdd_mul]; apply Subtype.ext
        funext i; ext d
        change ((relCongruenceKernelEquivAffine σ R hm hmk (x * y) :
            σ → MvPolynomial σ R) i).coeff d =
          ((relCongruenceKernelEquivAffine σ R hm hmk x : σ → MvPolynomial σ R) i +
            (relCongruenceKernelEquivAffine σ R hm hmk y : σ → MvPolynomial σ R) i).coeff d
        rw [AddMonoidAlgebra.coeff_add, add_apply, hxy, hx, hy,
          coeff_relCongruenceKernelEquivAffine hm hmk _ hxymem,
          coeff_relCongruenceKernelEquivAffine hm hmk _ hxmem,
          coeff_relCongruenceKernelEquivAffine hm hmk _ hymem, hmul]
        simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]; abel }
  e.trans (AddEquiv.toMultiplicative (jetRelAffineSpace_to_directSum k m))

/-- Specialization of `relCongruenceKernelEquivDirectSum` at `k ≥ 2`, `m = k - 1`:
`G_{k, k - 1}(σ, R) ≃* Multiplicative (σ → R[X_σ]_k)`. -/
noncomputable def relCongruenceKernelEquivHomog {k : ℕ} (hk : 2 ≤ k) :
    relCongruenceKernel σ R k (k - 1) ≃*
      Multiplicative (σ → MvPolynomial.homogeneousSubmodule σ R k) :=
  let hkmem : k ∈ Finset.Icc (k - 1 + 1) k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  let eProd : ((j : Finset.Icc (k - 1 + 1) k) →
        (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) ≃+
      (σ → MvPolynomial.homogeneousSubmodule σ R k) :=
    { toFun := fun g i ↦ g ⟨k, hkmem⟩ i
      map_add' := fun _ _ ↦ rfl
      invFun := fun f j i ↦ ⟨(f i : MvPolynomial σ R), by
        have hj := Finset.mem_Icc.mp j.property
        have heq : j.val = k := by omega
        exact heq.symm ▸ (f i).property⟩
      left_inv := fun g ↦ funext fun j ↦ funext fun i ↦ Subtype.ext (by
        have hj := Finset.mem_Icc.mp j.property
        have hjk : j = ⟨k, hkmem⟩ := Subtype.ext (show j.val = k by omega)
        rw [hjk])
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  (relCongruenceKernelEquivDirectSum (by omega : 1 ≤ k - 1) (Nat.sub_le k 1)
    (by omega : k ≤ 2 * (k - 1))).trans
    (AddEquiv.toMultiplicative ((DirectSum.addEquivProd _).trans eProd))

/-- Forward evaluation of `relCongruenceKernelEquivDirectSum`. -/
@[simp] theorem relCongruenceKernelEquivDirectSum_apply_coe {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk2m : k ≤ 2 * m) (x : relCongruenceKernel σ R k m)
    (j : Finset.Icc (m + 1) k) (i : σ) :
    (Multiplicative.toAdd
        (relCongruenceKernelEquivDirectSum (σ := σ) (R := R) hm hmk hk2m x) j i :
        MvPolynomial σ R) =
      MvPolynomial.homogeneousComponent j.val
        ((relCongruenceKernelEquivAffine σ R hm hmk x : σ → MvPolynomial σ R) i) := by
  unfold relCongruenceKernelEquivDirectSum
  exact jetRelAffineSpace_to_directSum_apply k m (relCongruenceKernelEquivAffine σ R hm hmk x) j i

/-- Inverse evaluation of `relCongruenceKernelEquivDirectSum` on `Multiplicative.ofAdd g`. -/
@[simp] theorem relCongruenceKernelEquivDirectSum_symm_ofAdd {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk2m : k ≤ 2 * m)
    (g : ⨁ j : Finset.Icc (m + 1) k, (σ → MvPolynomial.homogeneousSubmodule σ R j.val)) :
    ((relCongruenceKernelEquivDirectSum (σ := σ) (R := R) hm hmk hk2m).symm
        (Multiplicative.ofAdd g) : JetGroup σ R k) =
      (jetGroupEquivJetPoly σ R (le_trans hm hmk)).symm
        ⟨MvPolynomial.X + fun i ↦ ∑ j : Finset.Icc (m + 1) k, (g j i : MvPolynomial σ R),
          add_X_mem_jetPolySet (le_trans hm hmk) hm (sum_homog_mem_jetRelAffineSpace g)⟩ := by
  unfold relCongruenceKernelEquivDirectSum
  exact relCongruenceKernelEquivAffine_symm_apply σ R hm hmk _

/-- Forward evaluation of `relCongruenceKernelEquivHomog`. -/
@[simp] theorem relCongruenceKernelEquivHomog_apply_coe {k : ℕ} (hk : 2 ≤ k)
    (x : relCongruenceKernel σ R k (k - 1)) (i : σ) :
    (Multiplicative.toAdd (relCongruenceKernelEquivHomog (σ := σ) (R := R) hk x) i :
        MvPolynomial σ R) =
      MvPolynomial.homogeneousComponent k
        ((relCongruenceKernelEquivAffine σ R (by omega : 1 ≤ k - 1) (Nat.sub_le k 1) x :
          σ → MvPolynomial σ R) i) := by
  unfold relCongruenceKernelEquivHomog
  exact relCongruenceKernelEquivDirectSum_apply_coe (by omega : 1 ≤ k - 1) (Nat.sub_le k 1)
    (by omega : k ≤ 2 * (k - 1)) x ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ i

/-- Inverse evaluation of `relCongruenceKernelEquivHomog` on `Multiplicative.ofAdd p`. -/
@[simp] theorem relCongruenceKernelEquivHomog_symm_ofAdd {k : ℕ} (hk : 2 ≤ k)
    (p : σ → MvPolynomial.homogeneousSubmodule σ R k) :
    ((relCongruenceKernelEquivHomog (σ := σ) (R := R) hk).symm (Multiplicative.ofAdd p) :
        JetGroup σ R k) =
      (jetGroupEquivJetPoly σ R (by omega : 1 ≤ k)).symm
        ⟨MvPolynomial.X + fun i ↦ (p i : MvPolynomial σ R),
          add_X_mem_jetPolySet (by omega : 1 ≤ k) (by omega : 1 ≤ k - 1)
            (homog_mem_jetRelAffineSpace hk p)⟩ := by
  apply (jetGroupEquivJetPoly σ R (by omega : 1 ≤ k)).injective
  rw [Equiv.apply_symm_apply]
  let hkmem : k ∈ Finset.Icc (k - 1 + 1) k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  let g : ⨁ j : Finset.Icc (k - 1 + 1) k, (σ → MvPolynomial.homogeneousSubmodule σ R j.val) :=
    (DirectSum.addEquivProd _).symm fun j i ↦ ⟨(p i : MvPolynomial σ R), by
      have hj := Finset.mem_Icc.mp j.property
      rw [show j.val = k by omega]
      exact (p i).property⟩
  have hstep : ((relCongruenceKernelEquivHomog (σ := σ) (R := R) hk).symm
      (Multiplicative.ofAdd p) : JetGroup σ R k) =
      ((relCongruenceKernelEquivDirectSum (σ := σ) (R := R) (by omega : 1 ≤ k - 1)
        (Nat.sub_le k 1) (by omega : k ≤ 2 * (k - 1))).symm (Multiplicative.ofAdd g) :
        JetGroup σ R k) := by
    unfold relCongruenceKernelEquivHomog; rfl
  rw [hstep, relCongruenceKernelEquivDirectSum_symm_ofAdd, Equiv.apply_symm_apply]
  apply Subtype.ext; funext i; dsimp only; rw [Pi.add_apply, Pi.add_apply]; congr 1
  rw [Finset.sum_eq_single ⟨k, hkmem⟩]
  · simp [g, DirectSum.addEquivProd, DFinsupp.equivFunOnFintype]
  · intro j _ hjk
    have hj := Finset.mem_Icc.mp j.property
    have hjeq : j.val = k := by omega
    exact absurd (Subtype.ext hjeq) hjk
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end DirectSumIso
end AbelianQuotients

/-! ### Sharpness witness for `k ≤ 2m` at `(k, m) = (3, 1)` -/

section Sharpness
variable {σ R : Type*} [CommRing R]

/-- Quadratic off-diagonal shear `X_{i₀} ↦ X_{i₀} + X_{i₀} X_{i₁}` leaving `j ≠ i₀` fixed. -/
noncomputable def shearProd [DecidableEq σ] (i₀ i₁ : σ) : σ → MvPowerSeries σ R :=
  fun j ↦ if j = i₀ then X i₀ + X i₀ * X i₁ else X j

/-- Definitional formula for `shearProd i₀ i₁`. -/
theorem shearProd_def [DecidableEq σ] (i₀ i₁ : σ) :
    shearProd (R := R) i₀ i₁ = fun j ↦ if j = i₀ then X i₀ + X i₀ * X i₁ else X j := by rfl

@[simp] theorem shearProd_self [DecidableEq σ] (i₀ i₁ : σ) :
    shearProd (R := R) i₀ i₁ i₀ = X i₀ + X i₀ * X i₁ := ite_eq_left rfl

@[simp] theorem shearProd_of_ne [DecidableEq σ] {i₀ i₁ j : σ} (hj : j ≠ i₀) :
    shearProd (R := R) i₀ i₁ j = X j := ite_eq_right hj

/-- Quadratic shear `X_{i₁} ↦ X_{i₁} + X_{i₀}^2` leaving `j ≠ i₁` fixed. -/
noncomputable def shearSq [DecidableEq σ] (i₀ i₁ : σ) : σ → MvPowerSeries σ R :=
  fun j ↦ if j = i₁ then X i₁ + X i₀ ^ 2 else X j

/-- Definitional formula for `shearSq i₀ i₁`. -/
theorem shearSq_def [DecidableEq σ] (i₀ i₁ : σ) :
    shearSq (R := R) i₀ i₁ = fun j ↦ if j = i₁ then X i₁ + X i₀ ^ 2 else X j := by rfl

@[simp] theorem shearSq_self [DecidableEq σ] (i₀ i₁ : σ) :
    shearSq (R := R) i₀ i₁ i₁ = X i₁ + X i₀ ^ 2 := ite_eq_left rfl

@[simp] theorem shearSq_of_ne [DecidableEq σ] {i₀ i₁ j : σ} (hj : j ≠ i₁) :
    shearSq (R := R) i₀ i₁ j = X j := ite_eq_right hj

private lemma constantCoeff_shearProd [DecidableEq σ] (i₀ i₁ i : σ) :
    constantCoeff (shearProd (R := R) i₀ i₁ i) = 0 := by by_cases hi : i = i₀ <;> simp [hi]

private lemma constantCoeff_shearSq [DecidableEq σ] (i₀ i₁ i : σ) :
    constantCoeff (shearSq (R := R) i₀ i₁ i) = 0 := by by_cases hi : i = i₁ <;> simp [hi]

private lemma originJacobian_shearProd [DecidableEq σ] (i₀ i₁ : σ) :
    originJacobian (shearProd (R := R) i₀ i₁) = 1 := by
  refine originJacobian_eq_one_of_coeff_single fun i j ↦ ?_
  by_cases hi : i = i₀
  · subst hi; rw [shearProd_self, add_sub_cancel_left, coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hpq)
    simp only [map_add, Finsupp.degree_single] at hdeg
    by_cases hp0 : pq.1 = 0
    · rw [hp0, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, zero_mul]
    · by_cases hq0 : pq.2 = 0
      · rw [hq0, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, mul_zero]
      · have hp1 : 1 ≤ pq.1.degree := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦
          hp0 ((Finsupp.degree_eq_zero_iff _).mp h))
        have hq1 : 1 ≤ pq.2.degree := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦
          hq0 ((Finsupp.degree_eq_zero_iff _).mp h))
        omega
  · rw [shearProd_of_ne hi, sub_self, map_zero]

private lemma originJacobian_shearSq [DecidableEq σ] (i₀ i₁ : σ) :
    originJacobian (shearSq (R := R) i₀ i₁) = 1 := by
  refine originJacobian_eq_one_of_coeff_single fun i j ↦ ?_
  by_cases hi : i = i₁
  · subst hi; rw [shearSq_self, add_sub_cancel_left, coeff_X_pow, ite_eq_right]
    intro h; have hd := congrArg Finsupp.degree h; simp at hd
  · rw [shearSq_of_ne hi, sub_self, map_zero]

/-- `shearProd i₀ i₁` is a formal coordinate automorphism over any commutative ring `R`. -/
theorem isFormalCoordAuto_shearProd [Finite σ] [DecidableEq σ] (i₀ i₁ : σ) :
    IsFormalCoordAuto (shearProd (R := R) i₀ i₁) := by
  cases nonempty_fintype σ
  exact isFormalCoordAuto_iff_isUnit_det.mpr ⟨constantCoeff_shearProd i₀ i₁,
    by rw [originJacobian_shearProd, Matrix.det_one]; exact isUnit_one⟩

/-- `shearSq i₀ i₁` is a formal coordinate automorphism over any commutative ring `R`. -/
theorem isFormalCoordAuto_shearSq [Finite σ] [DecidableEq σ] (i₀ i₁ : σ) :
    IsFormalCoordAuto (shearSq (R := R) i₀ i₁) := by
  cases nonempty_fintype σ; exact isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨constantCoeff_shearSq i₀ i₁, by rw [originJacobian_shearSq, Matrix.det_one]; exact isUnit_one⟩

/-- Bundled `CoordAuto` shear `X_{i₀} ↦ X_{i₀} + X_{i₀} X_{i₁}` lying in `K_1(σ, R)`. -/
noncomputable def coordAutoShearProd [Finite σ] [DecidableEq σ] (i₀ i₁ : σ) : CoordAuto σ R :=
  ⟨shearProd i₀ i₁, isFormalCoordAuto_shearProd i₀ i₁⟩

/-- Bundled `CoordAuto` shear `X_{i₁} ↦ X_{i₁} + X_{i₀}^2` lying in `K_1(σ, R)`. -/
noncomputable def coordAutoShearSq [Finite σ] [DecidableEq σ] (i₀ i₁ : σ) : CoordAuto σ R :=
  ⟨shearSq i₀ i₁, isFormalCoordAuto_shearSq i₀ i₁⟩

/-- `coordAutoShearProd i₀ i₁` lies in the first congruence subgroup `K_1(σ, R)`. -/
theorem coordAutoShearProd_mem_congruenceSubgroup_one [Finite σ] [DecidableEq σ] (i₀ i₁ : σ) :
    coordAutoShearProd (R := R) i₀ i₁ ∈ congruenceSubgroup σ R 1 := by
  cases nonempty_fintype σ; rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]
  exact originJacobian_shearProd i₀ i₁

/-- `coordAutoShearSq i₀ i₁` lies in the first congruence subgroup `K_1(σ, R)`. -/
theorem coordAutoShearSq_mem_congruenceSubgroup_one [Finite σ] [DecidableEq σ] (i₀ i₁ : σ) :
    coordAutoShearSq (R := R) i₀ i₁ ∈ congruenceSubgroup σ R 1 := by
  cases nonempty_fintype σ; rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]
  exact originJacobian_shearSq i₀ i₁

/-- For `i₀ ≠ i₁`, the `X_{i₀}^3` coefficient in `(φ * ψ)_{i₀}` is `1`, while in `(ψ * φ)_{i₀}`
it is `0`. -/
theorem coeff_coordAutoShearProd_mul_shearSq [Finite σ] [DecidableEq σ] {i₀ i₁ : σ}
    (h : i₀ ≠ i₁) :
    coeff (Finsupp.single i₀ 3)
        (((coordAutoShearProd (R := R) i₀ i₁ * coordAutoShearSq i₀ i₁ : CoordAuto σ R) :
          σ → MvPowerSeries σ R) i₀) = 1 ∧
      coeff (Finsupp.single i₀ 3)
        (((coordAutoShearSq (R := R) i₀ i₁ * coordAutoShearProd i₀ i₁ : CoordAuto σ R) :
          σ → MvPowerSeries σ R) i₀) = 0 := by
  have h1 : ((coordAutoShearProd (R := R) i₀ i₁ * coordAutoShearSq i₀ i₁ : CoordAuto σ R) :
      σ → MvPowerSeries σ R) i₀ = X i₀ + X i₀ * X i₁ + X i₀ ^ 3 := by
    rw [coe_mul, substComp_apply]; change subst (shearSq i₀ i₁) (shearProd i₀ i₁ i₀) = _
    have hs := hasSubst_of_constantCoeff_zero (constantCoeff_shearSq (R := R) i₀ i₁)
    rw [shearProd_self, ← substAlgHom_apply hs, map_add, map_mul]
    simp only [substAlgHom_apply, subst_X hs, shearSq_of_ne h, shearSq_self]; ring
  have h2 : ((coordAutoShearSq (R := R) i₀ i₁ * coordAutoShearProd i₀ i₁ : CoordAuto σ R) :
      σ → MvPowerSeries σ R) i₀ = X i₀ + X i₀ * X i₁ := by
    rw [coe_mul, substComp_apply]; change subst (shearProd i₀ i₁) (shearSq i₀ i₁ i₀) = _
    have hs := hasSubst_of_constantCoeff_zero (constantCoeff_shearProd (R := R) i₀ i₁)
    rw [shearSq_of_ne h, subst_X hs, shearProd_self]
  have hcX : coeff (Finsupp.single i₀ 3) (X i₀ : MvPowerSeries σ R) = 0 := by
    rw [coeff_X, ite_eq_right]; intro heq
    have hd := congrArg (fun d : σ →₀ ℕ ↦ d i₀) heq; simp at hd
  have hcXX : coeff (Finsupp.single i₀ 3) (X i₀ * X i₁ : MvPowerSeries σ R) = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hpq
    by_cases hp : pq.1 = Finsupp.single i₀ 1
    · have hq : pq.2 = Finsupp.single i₀ 2 := by
        ext j; have hjv := congrArg (fun d : σ →₀ ℕ ↦ d j) hsum; rw [hp] at hjv
        by_cases hj : j = i₀ <;> simp [hj] at hjv ⊢ <;> omega
      have hne : Finsupp.single i₀ 2 ≠ Finsupp.single i₁ 1 := fun heq ↦ by
        have hd := congrArg (fun d : σ →₀ ℕ ↦ d i₀) heq; simp [h] at hd
      rw [hq, coeff_X (σ := σ) (R := R) (s := i₁), ite_eq_right hne, mul_zero]
    · rw [coeff_X, ite_eq_right hp, zero_mul]
  have hcX3 : coeff (Finsupp.single i₀ 3) (X i₀ ^ 3 : MvPowerSeries σ R) = 1 := by
    rw [coeff_X_pow, ite_eq_left rfl]
  rw [h1, h2, map_add, map_add, hcX, hcXX, hcX3, zero_add, zero_add]; exact ⟨rfl, rfl⟩

/-- **Sharpness witness**: whenever `2 ≤ Nat.card σ` and `R` is nontrivial, the relative
congruence kernel `G_{3, 1}(σ, R)` is non-abelian (the elements `jetMk 3 coordAutoShearProd` and
`jetMk 3 coordAutoShearSq` fail to commute). -/
theorem not_commute_relCongruenceKernel_three_one [Finite σ] (hσ : 2 ≤ Nat.card σ) [Nontrivial R] :
    ∃ x y : relCongruenceKernel σ R 3 1, ¬ Commute x y := by
  classical
  cases nonempty_fintype σ
  have hcard : 1 < Fintype.card σ := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hcard
  refine ⟨⟨jetMk σ R 3 (coordAutoShearProd i₀ i₁), (mem_relCongruenceKernel_iff (by decide : 1 ≤ 3)
      _).mpr (coordAutoShearProd_mem_congruenceSubgroup_one i₀ i₁)⟩,
    ⟨jetMk σ R 3 (coordAutoShearSq i₀ i₁), (mem_relCongruenceKernel_iff (by decide : 1 ≤ 3)
      _).mpr (coordAutoShearSq_mem_congruenceSubgroup_one i₀ i₁)⟩, fun hcomm ↦ ?_⟩
  have hmk : jetMk σ R 3 (coordAutoShearProd i₀ i₁ * coordAutoShearSq i₀ i₁) =
      jetMk σ R 3 (coordAutoShearSq i₀ i₁ * coordAutoShearProd i₀ i₁) := by
    simpa [Subtype.ext_iff, Commute, SemiconjBy] using hcomm
  rw [jetMk_eq_iff] at hmk
  have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff (Finsupp.single i₀ 3) (f i₀)) hmk
  rw [coeff_truncTotalFamily, coeff_truncTotalFamily,
    ite_eq_left (by simp : (Finsupp.single i₀ 3).degree ≤ 3),
    ite_eq_left (by simp : (Finsupp.single i₀ 3).degree ≤ 3)] at hc
  obtain ⟨h1, h0⟩ := coeff_coordAutoShearProd_mul_shearSq (R := R) hne
  rw [h1, h0] at hc; exact one_ne_zero hc

/-- Whenever `2 ≤ Nat.card σ` and `R` is nontrivial, `G_{3, 1}(σ, R)` is not commutative, proving
the bound `k ≤ 2m` is sharp. -/
theorem not_isMulCommutative_relCongruenceKernel_three_one [Finite σ] (hσ : 2 ≤ Nat.card σ)
    [Nontrivial R] : ¬ IsMulCommutative (relCongruenceKernel σ R 3 1) := fun hcomm ↦
  let ⟨x, y, hnc⟩ := not_commute_relCongruenceKernel_three_one (R := R) hσ
  hnc (hcomm.is_comm.comm x y)

end Sharpness
end CoordAuto
end MvPowerSeries
