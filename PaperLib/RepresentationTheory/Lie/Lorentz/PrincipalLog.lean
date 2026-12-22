module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Algebra.Rat
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
public import TauCeti.RingTheory.Nilpotent.Log

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Conjugation-Invariant Principal Matrix Logarithm via Jordan–Chevalley Decomposition

This module constructs a canonical principal logarithm (under standard Lean axioms) on complex and
real square matrices using the Jordan–Chevalley decomposition
(`Module.End.exists_isNilpotent_isSemisimple`), Lagrange-interpolated functional calculus on
semisimple endomorphisms, and the finite nilpotent logarithm (`IsNilpotent.log`).

Unlike the local power-series logarithm `NormedSpace.log`, whose domain `‖A - 1‖ < 1` is NOT
invariant under unbounded similarity `A ↦ g A g⁻¹`, the Jordan–Chevalley principal logarithm
satisfies **unconditional conjugation equivariance** for ALL invertible matrices `g` (with no norm
bound on `g` or `g⁻¹`), while inverting `NormedSpace.exp` on the entire spectral strip
`∀ μ, |Im μ| < π` (in particular on the norm ball `‖X‖ < π`) and agreeing with `NormedSpace.log`
on the open unit ball `‖A - 1‖ < 1`.

## Main definitions

- `PaperLib.LieAlgebra.jcNilpotent`, `PaperLib.LieAlgebra.jcSemisimple`: the nilpotent and
  semisimple parts in the Jordan–Chevalley decomposition of a complex endomorphism.
- `PaperLib.LieAlgebra.semisimpleFunctionalCalc`: Lagrange-interpolated functional calculus `φ(S)`
  on a finite-dimensional complex endomorphism `S`.
- `PaperLib.LieAlgebra.principalEndLog`: canonical Jordan–Chevalley principal logarithm on
  `Module.End ℂ V`.
- `PaperLib.LieAlgebra.principalMatrixLog`: canonical principal matrix logarithm on
  `Matrix m m ℂ`.
- `PaperLib.LieAlgebra.principalRealMatrixLog`: canonical real-matrix restriction
  `(principalMatrixLog (A.map Complex.ofReal)).map Complex.re` on `Matrix m m ℝ`.

## Main results

- `PaperLib.LieAlgebra.principalMatrixLog_units_conj`: unconditional conjugation equivariance
  `principalMatrixLog (g * A * g⁻¹) = g * principalMatrixLog A * g⁻¹` for all
  `g : (Matrix m m ℂ)ˣ`.
- `PaperLib.LieAlgebra.exp_principalMatrixLog_of_isUnit`:
  `NormedSpace.exp (principalMatrixLog A) = A` for every invertible complex matrix `A`.
- `PaperLib.LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im`: spectral inversion
  `principalMatrixLog (NormedSpace.exp X) = X` whenever every eigenvalue `μ` of `X` satisfies
  `-Real.pi < μ.im ∧ μ.im ≤ Real.pi`.
- `PaperLib.LieAlgebra.principalMatrixLog_exp_of_norm_lt_pi`: norm-ball inversion
  `principalMatrixLog (NormedSpace.exp X) = X` for all `X` with `‖X‖ < Real.pi`.
- `PaperLib.LieAlgebra.principalMatrixLog_eq_log_of_norm_sub_one_lt`,
  `PaperLib.LieAlgebra.eventually_principalMatrixLog_eq_log`: agreement with `NormedSpace.log` on
  the open unit ball `‖A - 1‖ < 1`.
- `PaperLib.LieAlgebra.principalRealMatrixLog_units_conj`,
  `PaperLib.LieAlgebra.exists_pos_principalRealMatrixLog_conj_exp_eq`,
  `PaperLib.LieAlgebra.principalRealMatrixLog_eq_log_of_norm_sub_one_lt`: unconditional conjugation
  equivariance, uniform conjugation-invariant inversion, and agreement with `NormedSpace.log` on
  `‖A - 1‖ < 1` for real matrices.

## References

- Nicholas J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  DOI: `10.1137/1.9780898717778`.
- Nicolas Bourbaki, *Lie Groups and Lie Algebras: Chapters 1–3*, Springer, 1998,
  ISBN: `3540642420`.
-/

public section

open Filter Matrix Metric NormedSpace Set Topology

namespace PaperLib.LieAlgebra

/-! ### 1. Jordan–Chevalley components and semisimple functional calculus -/

section EndomorphismLog

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The unique nilpotent part `N` in the Jordan–Chevalley decomposition `f = N + S` of an
endomorphism `f : Module.End ℂ V`. -/
noncomputable def jcNilpotent (f : Module.End ℂ V) : Module.End ℂ V :=
  (Module.End.exists_isNilpotent_isSemisimple (f := f)).choose

/-- The unique semisimple part `S` in the Jordan–Chevalley decomposition `f = N + S` of an
endomorphism `f : Module.End ℂ V`. -/
noncomputable def jcSemisimple (f : Module.End ℂ V) : Module.End ℂ V :=
  (Module.End.exists_isNilpotent_isSemisimple (f := f)).choose_spec.2.choose

private lemma jc_spec (f : Module.End ℂ V) :
    jcNilpotent f ∈ Algebra.adjoin ℂ ({f} : Set (Module.End ℂ V)) ∧
    jcSemisimple f ∈ Algebra.adjoin ℂ ({f} : Set (Module.End ℂ V)) ∧
    IsNilpotent (jcNilpotent f) ∧
    (jcSemisimple f).IsSemisimple ∧
    f = jcNilpotent f + jcSemisimple f := by
  have h1 := (Module.End.exists_isNilpotent_isSemisimple (f := f)).choose_spec
  have h2 := h1.2.choose_spec
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

theorem jcNilpotent_isNilpotent (f : Module.End ℂ V) : IsNilpotent (jcNilpotent f) :=
  (jc_spec f).2.2.1

theorem jcSemisimple_isSemisimple (f : Module.End ℂ V) : (jcSemisimple f).IsSemisimple :=
  (jc_spec f).2.2.2.1

theorem jcNilpotent_add_jcSemisimple (f : Module.End ℂ V) :
    jcNilpotent f + jcSemisimple f = f :=
  (jc_spec f).2.2.2.2.symm

theorem jcNilpotent_commute_jcSemisimple (f : Module.End ℂ V) :
    Commute (jcNilpotent f) (jcSemisimple f) := by
  have hN := (jc_spec f).1
  have hS := (jc_spec f).2.1
  have hfN : Commute (jcNilpotent f) f := (Algebra.commute_of_mem_adjoin_self hN).symm
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute hS hfN

theorem jc_eq_of_decomp {f N S : Module.End ℂ V}
    (hN : IsNilpotent N) (hS : S.IsSemisimple) (hC : Commute N S) (hadd : N + S = f) :
    N = jcNilpotent f ∧ S = jcSemisimple f :=
  Module.End.isNilpotent_isSemisimple_unique hN hS (jcNilpotent_isNilpotent f)
    (jcSemisimple_isSemisimple f) hC (jcNilpotent_commute_jcSemisimple f)
    (hadd.trans (jcNilpotent_add_jcSemisimple f).symm)

private lemma jc_conj_pair (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) :
    e.conj (jcNilpotent f) = jcNilpotent (e.conj f) ∧
      e.conj (jcSemisimple f) = jcSemisimple (e.conj f) := by
  have hN : IsNilpotent (e.conj (jcNilpotent f)) :=
    (jcNilpotent_isNilpotent f).map (e.conjAlgEquiv (R := ℂ)).toRingHom
  have hS : (e.conj (jcSemisimple f)).IsSemisimple := by
    refine (e.isSemisimple_iff (jcSemisimple f) (e.conj (jcSemisimple f)) ?_).mp
      (jcSemisimple_isSemisimple f)
    ext v
    simp [LinearEquiv.conj_apply]
  have hC : Commute (e.conj (jcNilpotent f)) (e.conj (jcSemisimple f)) :=
    (jcNilpotent_commute_jcSemisimple f).map (e.conjAlgEquiv (R := ℂ)).toRingHom
  have hadd : e.conj (jcNilpotent f) + e.conj (jcSemisimple f) = e.conj f := by
    rw [← map_add, jcNilpotent_add_jcSemisimple]
  exact jc_eq_of_decomp hN hS hC hadd

theorem jcNilpotent_conj (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) :
    jcNilpotent (e.conj f) = e.conj (jcNilpotent f) :=
  (jc_conj_pair e f).1.symm

theorem jcSemisimple_conj (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) :
    jcSemisimple (e.conj f) = e.conj (jcSemisimple f) :=
  (jc_conj_pair e f).2.symm

private lemma isUnit_one_add_of_isNilpotent {A : Type*} [Ring A] [Algebra ℚ A] {u : A}
    (hu : IsNilpotent u) : IsUnit (1 + u) := by
  have h1 : IsNilpotent ((1 + u) - 1) := by simpa using hu
  rw [← IsNilpotent.exp_log h1]
  exact IsNilpotent.isUnit_exp (IsNilpotent.isNilpotent_log h1)

theorem isUnit_iff_isUnit_jcSemisimple [Module ℚ V] [IsScalarTower ℚ ℂ V] (f : Module.End ℂ V) :
    IsUnit f ↔ IsUnit (jcSemisimple f) := by
  set N := jcNilpotent f
  set S := jcSemisimple f
  have hN := jcNilpotent_isNilpotent f
  have hC : Commute N S := jcNilpotent_commute_jcSemisimple f
  have hadd : N + S = f := jcNilpotent_add_jcSemisimple f
  constructor
  · rintro ⟨u, hu⟩
    have huN : Commute (u⁻¹ : (Module.End ℂ V)ˣ).val N := by
      have hfu : Commute (u : Module.End ℂ V) N := by
        rw [hu, ← hadd]
        exact (Commute.refl N).add_left hC.symm
      exact hfu.units_inv_left
    have hnil : IsNilpotent (-(u⁻¹ : (Module.End ℂ V)ˣ).val * N) := by
      rw [neg_mul]
      exact (huN.isNilpotent_mul_left hN).neg
    have hfac : S = (u : Module.End ℂ V) * (1 + -(u⁻¹ : (Module.End ℂ V)ˣ).val * N) := by
      rw [mul_add, mul_one, neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, hu, ← hadd]
      abel
    rw [hfac]
    exact u.isUnit.mul (isUnit_one_add_of_isNilpotent hnil)
  · rintro ⟨u, hu⟩
    have huN : Commute (u⁻¹ : (Module.End ℂ V)ˣ).val N := by
      have hSu : Commute (u : Module.End ℂ V) N := by rw [hu]; exact hC.symm
      exact hSu.units_inv_left
    have hnil : IsNilpotent ((u⁻¹ : (Module.End ℂ V)ˣ).val * N) :=
      huN.isNilpotent_mul_left hN
    have hfac : f = (u : Module.End ℂ V) * (1 + (u⁻¹ : (Module.End ℂ V)ˣ).val * N) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu, add_comm, hadd]
    rw [hfac]
    exact u.isUnit.mul (isUnit_one_add_of_isNilpotent hnil)

/-- Every eigenvalue of the semisimple part `jcSemisimple f` is an eigenvalue of `f`. -/
theorem hasEigenvalue_of_hasEigenvalue_jcSemisimple {f : Module.End ℂ V} {μ : ℂ}
    (hμ : (jcSemisimple f).HasEigenvalue μ) : f.HasEigenvalue μ := by
  classical
  set N := jcNilpotent f
  set S := jcSemisimple f
  have hC : Commute N S := jcNilpotent_commute_jcSemisimple f
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  obtain ⟨k, hk⟩ := jcNilpotent_isNilpotent f
  have hex : ∃ m : ℕ, (N ^ m) v = 0 := ⟨k, by rw [hk]; rfl⟩
  set m := Nat.find hex with hm_def
  have hm_zero : (N ^ m) v = 0 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm_zero
    exact hv_ne hm_zero
  set w : V := (N ^ (m - 1)) v
  have hw_ne : w ≠ 0 := Nat.find_min hex (hm_def ▸ Nat.sub_lt hm_pos zero_lt_one)
  have hNw : N w = 0 := by
    change (N * N ^ (m - 1)) v = 0
    rw [← pow_succ', Nat.sub_add_cancel hm_pos]
    exact hm_zero
  have hSw : S w = μ • w := by
    have hcomm : S * N ^ (m - 1) = N ^ (m - 1) * S := (hC.pow_left (m - 1)).symm.eq
    calc S w = (S * N ^ (m - 1)) v := rfl
      _ = (N ^ (m - 1) * S) v := by rw [hcomm]
      _ = (N ^ (m - 1)) (S v) := rfl
      _ = (N ^ (m - 1)) (μ • v) := by rw [Module.End.mem_eigenspace_iff.mp hv_mem]
      _ = μ • w := map_smul _ _ _
  have hfw : f w = μ • w := by
    rw [← jcNilpotent_add_jcSemisimple f]
    change N w + S w = μ • w
    rw [hNw, hSw, zero_add]
  exact Module.End.hasEigenvalue_iff.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨w, Module.End.mem_eigenspace_iff.mpr hfw, hw_ne⟩)

omit [FiniteDimensional ℂ V] in
private lemma aeval_apply_of_mem_eigenspace {S : Module.End ℂ V} {μ : ℂ} {v : V}
    (hv : v ∈ S.eigenspace μ) (P : Polynomial ℂ) :
    Polynomial.aeval S P v = P.eval μ • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
      have hpow : ∀ k : ℕ, (S ^ k) v = μ ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
              Module.End.mem_eigenspace_iff.mp hv, smul_smul, mul_comm, pow_succ']
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
      change (a • (1 : Module.End ℂ V)) ((S ^ n) v) = (a * μ ^ n) • v
      rw [LinearMap.smul_apply, one_apply_eq_self, hpow n, smul_smul]

/-- Lagrange-interpolated functional calculus `φ(S)` for a complex endomorphism `S` on a
finite-dimensional vector space `V`. When `S` is semisimple, `semisimpleFunctionalCalc S φ` is
the unique endomorphism acting as scalar multiplication by `φ μ` on each eigenspace
`S.eigenspace μ`. -/
noncomputable def semisimpleFunctionalCalc (S : Module.End ℂ V) (φ : ℂ → ℂ) :
    Module.End ℂ V :=
  let _ := Classical.decEq ℂ
  Polynomial.aeval S (Lagrange.interpolate (minpoly ℂ S).roots.toFinset id φ)

theorem semisimpleFunctionalCalc_apply_of_mem_eigenspace (S : Module.End ℂ V) (φ : ℂ → ℂ)
    {μ : ℂ} {v : V} (hv : v ∈ S.eigenspace μ) :
    semisimpleFunctionalCalc S φ v = φ μ • v := by
  classical
  by_cases hv0 : v = 0
  · simp [hv0]
  have hmin_ne : minpoly ℂ S ≠ 0 := minpoly.ne_zero_of_finite ℂ S
  have hroot : (minpoly ℂ S).IsRoot μ := by
    have h0 : Polynomial.aeval S (minpoly ℂ S) v = 0 := by rw [minpoly.aeval]; rfl
    rw [aeval_apply_of_mem_eigenspace hv] at h0
    exact (smul_eq_zero.mp h0).resolve_right hv0
  have hmem : μ ∈ (minpoly ℂ S).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmin_ne).mpr hroot)
  rw [semisimpleFunctionalCalc, aeval_apply_of_mem_eigenspace hv]
  have heval := Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) hmem
  simpa only [id_eq] using congrArg (· • v) heval

theorem semisimpleFunctionalCalc_unique {S T : Module.End ℂ V} (hS : S.IsSemisimple) (φ : ℂ → ℂ)
    (hT : ∀ μ : ℂ, ∀ v ∈ S.eigenspace μ, T v = φ μ • v) :
    T = semisimpleFunctionalCalc S φ := by
  have hle : (⨆ μ : ℂ, S.eigenspace μ) ≤ LinearMap.eqLocus T (semisimpleFunctionalCalc S φ) := by
    refine iSup_le fun μ v hv ↦ ?_
    rw [LinearMap.mem_eqLocus, hT μ v hv,
      semisimpleFunctionalCalc_apply_of_mem_eigenspace S φ hv]
  rw [hS.iSup_eigenspace_eq_top, top_le_iff] at hle
  ext v
  have hv : v ∈ LinearMap.eqLocus T (semisimpleFunctionalCalc S φ) := hle ▸ trivial
  exact hv

theorem semisimpleFunctionalCalc_isSemisimple {S : Module.End ℂ V} (hS : S.IsSemisimple)
    (φ : ℂ → ℂ) : (semisimpleFunctionalCalc S φ).IsSemisimple :=
  hS.aeval _

omit [FiniteDimensional ℂ V] in
theorem semisimpleFunctionalCalc_commute_of_commute {S T : Module.End ℂ V} (φ : ℂ → ℂ)
    (hST : Commute S T) : Commute (semisimpleFunctionalCalc S φ) T := by
  classical
  have hmem : semisimpleFunctionalCalc S φ ∈ Algebra.adjoin ℂ ({S} : Set (Module.End ℂ V)) :=
    Polynomial.aeval_mem_adjoin_singleton ℂ _
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute hmem hST.symm).symm

omit [FiniteDimensional ℂ V] in
theorem semisimpleFunctionalCalc_conj (e : V ≃ₗ[ℂ] V) (S : Module.End ℂ V) (φ : ℂ → ℂ) :
    semisimpleFunctionalCalc (e.conj S) φ = e.conj (semisimpleFunctionalCalc S φ) := by
  classical
  have hmin : minpoly ℂ (e.conj S) = minpoly ℂ S :=
    minpoly.algEquiv_eq (e.conjAlgEquiv (R := ℂ)) S
  rw [semisimpleFunctionalCalc, semisimpleFunctionalCalc, hmin]
  have h := Polynomial.aeval_algHom_apply (e.conjAlgEquiv (R := ℂ)).toAlgHom S
    (Lagrange.interpolate (minpoly ℂ S).roots.toFinset id φ)
  change Polynomial.aeval ((e.conjAlgEquiv (R := ℂ)).toAlgHom S) _ =
    (e.conjAlgEquiv (R := ℂ)).toAlgHom (Polynomial.aeval S _)
  exact h

variable [Module ℚ V]

/-- Canonical Jordan–Chevalley principal logarithm on `Module.End ℂ V`:
for `f = N + S` with `S` invertible, `principalEndLog f = log(S) + log(1 + S⁻¹ N)`.
Takes the junk value `0` when `f` is singular (`¬ IsUnit f`). -/
noncomputable def principalEndLog (f : Module.End ℂ V) : Module.End ℂ V :=
  let _ := Classical.propDecidable (IsUnit (jcSemisimple f))
  if IsUnit (jcSemisimple f) then
    semisimpleFunctionalCalc (jcSemisimple f) Complex.log +
      IsNilpotent.log (1 + Ring.inverse (jcSemisimple f) * jcNilpotent f)
  else
    0

theorem principalEndLog_of_isUnit [IsScalarTower ℚ ℂ V] {f : Module.End ℂ V} (hf : IsUnit f) :
    principalEndLog f =
      semisimpleFunctionalCalc (jcSemisimple f) Complex.log +
        IsNilpotent.log (1 + Ring.inverse (jcSemisimple f) * jcNilpotent f) := by
  classical
  have hS : IsUnit (jcSemisimple f) := (isUnit_iff_isUnit_jcSemisimple f).mp hf
  simp [principalEndLog, hS]

theorem principalEndLog_one [IsScalarTower ℚ ℂ V] : principalEndLog (1 : Module.End ℂ V) = 0 := by
  have hjc := jc_eq_of_decomp (f := (1 : Module.End ℂ V)) IsNilpotent.zero
    Module.End.isSemisimple_id (Commute.zero_left _) (zero_add 1)
  rw [principalEndLog_of_isUnit isUnit_one, ← hjc.1, ← hjc.2, mul_zero, add_zero,
    IsNilpotent.log_one, add_zero]
  refine (semisimpleFunctionalCalc_unique Module.End.isSemisimple_id Complex.log ?_).symm
  intro μ v hv
  by_cases hμ : μ = 1
  · subst hμ; simp
  · have hv0 : v = 0 := by
      have h1 : v = μ • v := Module.End.mem_eigenspace_iff.mp hv
      have h2 : (1 - μ) • v = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact h1
      exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hμ))
    simp [hv0]

/-- Unconditional conjugation equivariance of `principalEndLog` for every linear automorphism
`e : V ≃ₗ[ℂ] V`. -/
theorem principalEndLog_conj (e : V ≃ₗ[ℂ] V) (f : Module.End ℂ V) :
    principalEndLog (e.conj f) = e.conj (principalEndLog f) := by
  classical
  let φ := e.conjAlgEquiv (R := ℂ)
  have hS : jcSemisimple (e.conj f) = φ (jcSemisimple f) := jcSemisimple_conj e f
  have hN : jcNilpotent (e.conj f) = φ (jcNilpotent f) := jcNilpotent_conj e f
  have hu_iff : IsUnit (jcSemisimple (e.conj f)) ↔ IsUnit (jcSemisimple f) := by
    rw [hS]
    exact MulEquiv.isUnit_map φ.toMulEquiv
  by_cases hunit : IsUnit (jcSemisimple f)
  · have hunit' : IsUnit (jcSemisimple (e.conj f)) := hu_iff.mpr hunit
    simp only [principalEndLog, hunit', hunit, ↓reduceIte]
    have hinv : Ring.inverse (jcSemisimple (e.conj f)) = φ (Ring.inverse (jcSemisimple f)) := by
      rw [hS]
      obtain ⟨u, hu⟩ := hunit
      have hφu : φ (u : Module.End ℂ V) = (Units.map φ.toMonoidHom u : Module.End ℂ V) := rfl
      rw [← hu, hφu, Ring.inverse_unit, Ring.inverse_unit]
      rfl
    have hnil_u : IsNilpotent (Ring.inverse (jcSemisimple f) * jcNilpotent f) := by
      obtain ⟨u, hu⟩ := hunit
      rw [← hu, Ring.inverse_unit]
      have hSu : Commute (u : Module.End ℂ V) (jcNilpotent f) := by
        rw [hu]; exact (jcNilpotent_commute_jcSemisimple f).symm
      exact hSu.units_inv_left.isNilpotent_mul_left (jcNilpotent_isNilpotent f)
    have hnil_1 : IsNilpotent ((1 + Ring.inverse (jcSemisimple f) * jcNilpotent f) - 1) := by
      simpa using hnil_u
    have hlog_nil : IsNilpotent.log (1 + Ring.inverse (jcSemisimple (e.conj f)) *
        jcNilpotent (e.conj f)) =
        φ (IsNilpotent.log (1 + Ring.inverse (jcSemisimple f) * jcNilpotent f)) := by
      have harg : 1 + Ring.inverse (jcSemisimple (e.conj f)) * jcNilpotent (e.conj f) =
          φ (1 + Ring.inverse (jcSemisimple f) * jcNilpotent f) := by
        rw [hinv, hN, map_add, map_one, map_mul]
      rw [harg]
      exact (IsNilpotent.map_log hnil_1 φ.toRingHom).symm
    have hlog_ss : semisimpleFunctionalCalc (jcSemisimple (e.conj f)) Complex.log =
        φ (semisimpleFunctionalCalc (jcSemisimple f) Complex.log) := by
      rw [hS]
      exact semisimpleFunctionalCalc_conj e (jcSemisimple f) Complex.log
    rw [hlog_ss, hlog_nil, ← map_add φ]
    rfl
  · have hunit' : ¬ IsUnit (jcSemisimple (e.conj f)) := mt hu_iff.mp hunit
    simp only [principalEndLog, hunit', hunit, ↓reduceIte, map_zero]

end EndomorphismLog

/-! ### 2. Canonical principal matrix logarithm on `Matrix m m ℂ` -/

section ComplexMatrixLog

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Canonical conjugation-invariant principal logarithm on complex square matrices `Matrix m m ℂ`,
defined via the Jordan–Chevalley decomposition on `Module.End ℂ (m → ℂ)`. -/
noncomputable def principalMatrixLog (A : Matrix m m ℂ) : Matrix m m ℂ :=
  LinearMap.toMatrixAlgEquiv' (principalEndLog (Matrix.toLinAlgEquiv' A))

/-- Definitional unfolding of `PaperLib.LieAlgebra.principalMatrixLog`. -/
theorem principalMatrixLog_def (A : Matrix m m ℂ) :
    principalMatrixLog A =
      LinearMap.toMatrixAlgEquiv' (principalEndLog (Matrix.toLinAlgEquiv' A)) := by
  rw [principalMatrixLog]

@[simp]
theorem principalMatrixLog_one : principalMatrixLog (1 : Matrix m m ℂ) = 0 := by
  rw [principalMatrixLog_def, map_one, principalEndLog_one, map_zero]

/-- **Unconditional conjugation equivariance of `principalMatrixLog`**: for EVERY invertible
complex matrix `g : (Matrix m m ℂ)ˣ` (with NO norm bound on `g` or `g⁻¹`) and EVERY complex matrix
`A : Matrix m m ℂ`, `principalMatrixLog (g * A * g⁻¹) = g * principalMatrixLog A * g⁻¹`. -/
theorem principalMatrixLog_units_conj (g : (Matrix m m ℂ)ˣ) (A : Matrix m m ℂ) :
    principalMatrixLog ((g : Matrix m m ℂ) * A * ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)) =
      (g : Matrix m m ℂ) * principalMatrixLog A * ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by
  let e : (m → ℂ) ≃ₗ[ℂ] (m → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLinAlgEquiv' (g : Matrix m m ℂ))
      (Matrix.toLinAlgEquiv' ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ))
      (by
        change Matrix.toLinAlgEquiv' (g : Matrix m m ℂ) *
            Matrix.toLinAlgEquiv' ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) = 1
        rw [← map_mul, Units.mul_inv, map_one])
      (by
        change Matrix.toLinAlgEquiv' ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) *
            Matrix.toLinAlgEquiv' (g : Matrix m m ℂ) = 1
        rw [← map_mul, Units.inv_mul, map_one])
  have hconj : ∀ B : Matrix m m ℂ,
      Matrix.toLinAlgEquiv' ((g : Matrix m m ℂ) * B * ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)) =
        e.conj (Matrix.toLinAlgEquiv' B) := by
    intro B
    ext v i
    simp [e, LinearEquiv.conj_apply, Matrix.mul_assoc]
  rw [principalMatrixLog_def, hconj A, principalEndLog_conj e]
  have hback : e.conj (principalEndLog (Matrix.toLinAlgEquiv' A)) =
      Matrix.toLinAlgEquiv' ((g : Matrix m m ℂ) * principalMatrixLog A *
        ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)) := by
    rw [hconj (principalMatrixLog A), principalMatrixLog_def,
      Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rw [hback, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']

/-- Conjugation equivariance of `principalMatrixLog` for an arbitrary `IsUnit g`. -/
theorem principalMatrixLog_conj (g A : Matrix m m ℂ) (hg : IsUnit g) :
    principalMatrixLog (g * A * g⁻¹) = g * principalMatrixLog A * g⁻¹ := by
  obtain ⟨u, rfl⟩ := hg
  simpa only [Matrix.coe_units_inv] using principalMatrixLog_units_conj u A

private lemma exp_mulVec_of_eigenvector (A : Matrix m m ℂ) {μ : ℂ} {v : m → ℂ}
    (hv : A *ᵥ v = μ • v) :
    (NormedSpace.exp A) *ᵥ v = Complex.exp μ • v := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
          pow_succ']
  open scoped Matrix.Norms.Operator in
  let _ : TopologicalSpace (Matrix m m ℂ) := Matrix.linftyOpTopologicalSpace m m ℂ
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (A ^ k)) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  let L : Matrix m m ℂ →ₗ[ℂ] (m → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  have hLcont : Continuous L := by
    change Continuous (fun M : Matrix m m ℂ ↦ M *ᵥ v)
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun M : Matrix m m ℂ ↦ ∑ j : m, M i j * v j)
    fun_prop
  have hLsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * μ ^ k) • v)
      ((NormedSpace.exp A) *ᵥ v) := by
    have h1 := hsum.map L.toAddMonoidHom hLcont
    refine h1.congr_fun fun k ↦ ?_
    change ((k.factorial : ℂ)⁻¹ * μ ^ k) • v = ((k.factorial : ℂ)⁻¹ • (A ^ k)) *ᵥ v
    rw [Matrix.smul_mulVec, hpow k, smul_smul]
  have hexp_c : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * μ ^ k) (Complex.exp μ) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [smul_eq_mul] using h
  have hRsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * μ ^ k) • v) (Complex.exp μ • v) :=
    hexp_c.smul_const v
  exact hLsum.unique hRsum

private lemma toLin_exp_eq_semisimpleFunctionalCalc {S : Matrix m m ℂ}
    (hS : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S : Module.End ℂ (m → ℂ))) :
    (Matrix.toLinAlgEquiv' (NormedSpace.exp S) : Module.End ℂ (m → ℂ)) =
      semisimpleFunctionalCalc (Matrix.toLinAlgEquiv' S : Module.End ℂ (m → ℂ)) Complex.exp := by
  refine semisimpleFunctionalCalc_unique hS Complex.exp fun μ v hv ↦ ?_
  have hv' : S *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  exact exp_mulVec_of_eigenvector S hv'

/-- For every invertible complex matrix `A`, `NormedSpace.exp (principalMatrixLog A) = A`. -/
theorem exp_principalMatrixLog_of_isUnit {A : Matrix m m ℂ} (hA : IsUnit A) :
    NormedSpace.exp (principalMatrixLog A) = A := by
  set f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' A
  have hf_unit : IsUnit f := Matrix.isUnit_mulVecLin_iff.mpr hA
  have hS_unit : IsUnit (jcSemisimple f) := (isUnit_iff_isUnit_jcSemisimple f).mp hf_unit
  set S_end : Module.End ℂ (m → ℂ) := jcSemisimple f
  set N_end : Module.End ℂ (m → ℂ) := jcNilpotent f
  set L_S_end : Module.End ℂ (m → ℂ) := semisimpleFunctionalCalc S_end Complex.log
  set U_end : Module.End ℂ (m → ℂ) := Ring.inverse S_end * N_end
  set L_N_end : Module.End ℂ (m → ℂ) := IsNilpotent.log (1 + U_end)
  have hU_nil : IsNilpotent U_end := by
    obtain ⟨u, hu⟩ := hS_unit
    rw [show U_end = (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val * N_end by
      simp only [U_end, ← hu, Ring.inverse_unit]]
    have hSu : Commute (u : Module.End ℂ (m → ℂ)) N_end := by
      rw [hu]; exact (jcNilpotent_commute_jcSemisimple f).symm
    exact hSu.units_inv_left.isNilpotent_mul_left (jcNilpotent_isNilpotent f)
  have hU_comm_S : Commute S_end U_end := by
    obtain ⟨u, hu⟩ := hS_unit
    have h1 : Commute (u : Module.End ℂ (m → ℂ)) (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val := by
      simp [Commute, SemiconjBy]
    have h2 : Commute (u : Module.End ℂ (m → ℂ)) N_end := by
      rw [hu]; exact (jcNilpotent_commute_jcSemisimple f).symm
    simpa only [U_end, ← hu, Ring.inverse_unit] using h1.mul_right h2
  have hLN_nil : IsNilpotent L_N_end :=
    IsNilpotent.isNilpotent_log (by simpa using hU_nil)
  have hLS_comm_LN : Commute L_S_end L_N_end := by
    have hS_comm_LN : Commute S_end L_N_end := by
      rw [show L_N_end = IsNilpotent.log (1 + U_end) from rfl, IsNilpotent.log_def]
      apply Commute.sum_right
      intro i _
      have hsub : (1 + U_end) - 1 = U_end := add_sub_cancel_left 1 U_end
      rw [hsub]
      exact (hU_comm_S.pow_right i).smul_right _
    exact semisimpleFunctionalCalc_commute_of_commute Complex.log hS_comm_LN
  set L_S := LinearMap.toMatrixAlgEquiv' L_S_end
  set L_N := LinearMap.toMatrixAlgEquiv' L_N_end
  have hlog_eq : principalMatrixLog A = L_S + L_N := by
    rw [principalMatrixLog_def, principalEndLog_of_isUnit hf_unit, map_add]
  have hcomm_mat : Commute L_S L_N :=
    hLS_comm_LN.map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := m))
  rw [hlog_eq, Matrix.exp_add_of_commute L_S L_N hcomm_mat]
  have hexp_S : (Matrix.toLinAlgEquiv' (NormedSpace.exp L_S) : Module.End ℂ (m → ℂ)) = S_end := by
    have hLS_ss : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' L_S : Module.End ℂ (m → ℂ)) := by
      rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
      exact semisimpleFunctionalCalc_isSemisimple (jcSemisimple_isSemisimple f) Complex.log
    rw [toLin_exp_eq_semisimpleFunctionalCalc hLS_ss]
    have hS_ss := jcSemisimple_isSemisimple f
    have hle : (⨆ μ : ℂ, S_end.eigenspace μ) ≤
        LinearMap.eqLocus
          (semisimpleFunctionalCalc (Matrix.toLinAlgEquiv' L_S : Module.End ℂ (m → ℂ)) Complex.exp)
          S_end := by
      refine iSup_le fun μ v hv ↦ ?_
      rw [LinearMap.mem_eqLocus]
      by_cases hv0 : v = 0
      · simp [hv0]
      have hμ_ne : μ ≠ 0 := by
        intro hμ0
        have hSv : S_end v = 0 := by
          rw [Module.End.mem_eigenspace_iff.mp hv, hμ0, zero_smul]
        obtain ⟨u, hu⟩ := hS_unit
        have : v = 0 := by
          calc v = ((u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val * u.val) v := by simp
            _ = (u⁻¹ : (Module.End ℂ (m → ℂ))ˣ).val (S_end v) := by rw [hu]; rfl
            _ = 0 := by rw [hSv, map_zero]
        exact hv0 this
      have hv_LS : v ∈ Module.End.eigenspace
          (Matrix.toLinAlgEquiv' L_S : Module.End ℂ (m → ℂ)) (Complex.log μ) := by
        rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', Module.End.mem_eigenspace_iff]
        exact semisimpleFunctionalCalc_apply_of_mem_eigenspace S_end Complex.log hv
      rw [semisimpleFunctionalCalc_apply_of_mem_eigenspace _ Complex.exp hv_LS,
        Complex.exp_log hμ_ne, Module.End.mem_eigenspace_iff.mp hv]
    rw [hS_ss.iSup_eigenspace_eq_top, top_le_iff] at hle
    apply LinearMap.ext
    intro v
    have hv : v ∈ LinearMap.eqLocus
        (semisimpleFunctionalCalc (Matrix.toLinAlgEquiv' L_S : Module.End ℂ (m → ℂ)) Complex.exp)
        S_end := hle ▸ trivial
    exact hv
  have hexp_N : (Matrix.toLinAlgEquiv' (NormedSpace.exp L_N) : Module.End ℂ (m → ℂ)) =
      1 + U_end := by
    have hLN_mat_nil : IsNilpotent L_N :=
      hLN_nil.map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := m))
    rw [IsNilpotent.normedSpace_exp_eq_exp hLN_mat_nil]
    have hmap : Matrix.toLinAlgEquiv' (IsNilpotent.exp L_N) =
        IsNilpotent.exp (Matrix.toLinAlgEquiv' L_N : Module.End ℂ (m → ℂ)) :=
      IsNilpotent.map_exp hLN_mat_nil (Matrix.toLinAlgEquiv' (R := ℂ) (n := m))
    rw [hmap, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    have hU_sub : IsNilpotent ((1 + U_end) - 1) := by simpa using hU_nil
    exact IsNilpotent.exp_log hU_sub
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, hexp_S, hexp_N, mul_add, mul_one]
  change S_end + S_end * (Ring.inverse S_end * N_end) = f
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hS_unit, one_mul, add_comm,
    jcNilpotent_add_jcSemisimple]

/-- **Spectral inversion of `principalMatrixLog`**: for ANY complex matrix `X : Matrix m m ℂ`
whose eigenvalues all lie in the strip `-π < Im(μ) ≤ π`,
`principalMatrixLog (NormedSpace.exp X) = X`. -/
theorem principalMatrixLog_exp_of_eigenvalue_im {X : Matrix m m ℂ}
    (hX : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' X : Module.End ℂ (m → ℂ)) μ →
      -Real.pi < μ.im ∧ μ.im ≤ Real.pi) :
    principalMatrixLog (NormedSpace.exp X) = X := by
  set f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' X
  set S_end : Module.End ℂ (m → ℂ) := jcSemisimple f
  set N_end : Module.End ℂ (m → ℂ) := jcNilpotent f
  set S_mat := LinearMap.toMatrixAlgEquiv' S_end
  set N_mat := LinearMap.toMatrixAlgEquiv' N_end
  have hX_split : X = S_mat + N_mat := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_add, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
      add_comm, jcNilpotent_add_jcSemisimple]
  have hcomm_mat : Commute S_mat N_mat :=
    (jcNilpotent_commute_jcSemisimple f).symm.map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := m))
  have hexp_split : NormedSpace.exp X = NormedSpace.exp S_mat * NormedSpace.exp N_mat := by
    rw [hX_split]
    exact Matrix.exp_add_of_commute S_mat N_mat hcomm_mat
  have hS_ss : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' S_mat : Module.End ℂ (m → ℂ)) := by
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    exact jcSemisimple_isSemisimple f
  have hN_mat_nil : IsNilpotent N_mat :=
    (jcNilpotent_isNilpotent f).map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := m))
  set ES_end : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' (NormedSpace.exp S_mat)
  set EN_end : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' (NormedSpace.exp N_mat)
  have hES_eq : ES_end = semisimpleFunctionalCalc S_end Complex.exp := by
    have h := toLin_exp_eq_semisimpleFunctionalCalc hS_ss
    have hSmat_eq : (Matrix.toLinAlgEquiv' S_mat : Module.End ℂ (m → ℂ)) = S_end :=
      Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' S_end
    rw [hSmat_eq] at h
    exact h
  have hES_ss : ES_end.IsSemisimple := by
    rw [hES_eq]
    exact semisimpleFunctionalCalc_isSemisimple (jcSemisimple_isSemisimple f) Complex.exp
  have hEN_eq : EN_end = IsNilpotent.exp N_end := by
    rw [show EN_end = Matrix.toLinAlgEquiv' (NormedSpace.exp N_mat) from rfl,
      IsNilpotent.normedSpace_exp_eq_exp hN_mat_nil]
    have hmap : Matrix.toLinAlgEquiv' (IsNilpotent.exp N_mat) =
        IsNilpotent.exp (Matrix.toLinAlgEquiv' N_mat : Module.End ℂ (m → ℂ)) :=
      IsNilpotent.map_exp hN_mat_nil (Matrix.toLinAlgEquiv' (R := ℂ) (n := m))
    rw [hmap, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  have hEN_sub_nil : IsNilpotent (EN_end - 1) := by
    rw [hEN_eq]
    exact IsNilpotent.isNilpotent_exp_sub_one (jcNilpotent_isNilpotent f)
  have hcomm_ES_EN : Commute ES_end EN_end := by
    have h1 : Commute (NormedSpace.exp S_mat) (NormedSpace.exp N_mat) :=
      open scoped Matrix.Norms.Operator in
      let _ := TauCeti.normedAlgebraRatOfReal (R := Matrix m m ℂ)
      hcomm_mat.exp
    exact h1.map Matrix.toLinAlgEquiv'.toAlgHom.toRingHom
  have hcomm_ES_sub : Commute ES_end (EN_end - 1) :=
    hcomm_ES_EN.sub_right (Commute.one_right ES_end)
  have hN'_nil : IsNilpotent (ES_end * (EN_end - 1)) :=
    hcomm_ES_sub.isNilpotent_mul_left hEN_sub_nil
  have hN'_comm : Commute (ES_end * (EN_end - 1)) ES_end :=
    (Commute.refl ES_end).mul_left hcomm_ES_sub.symm
  have hadd' : ES_end * (EN_end - 1) + ES_end =
      (Matrix.toLinAlgEquiv' (NormedSpace.exp X) : Module.End ℂ (m → ℂ)) := by
    rw [hexp_split, map_mul, mul_sub, mul_one, sub_add_cancel]
  have hjc_exp := jc_eq_of_decomp hN'_nil hES_ss hN'_comm hadd'
  have hES_unit : IsUnit ES_end := Matrix.isUnit_mulVecLin_iff.mpr (Matrix.isUnit_exp S_mat)
  have hexpX_unit : IsUnit (Matrix.toLinAlgEquiv' (NormedSpace.exp X) : Module.End ℂ (m → ℂ)) :=
    Matrix.isUnit_mulVecLin_iff.mpr (Matrix.isUnit_exp X)
  have hlog_end : principalEndLog (Matrix.toLinAlgEquiv' (NormedSpace.exp X)) = f := by
    rw [principalEndLog_of_isUnit hexpX_unit, ← hjc_exp.1, ← hjc_exp.2]
    have hnil_term :
        IsNilpotent.log (1 + Ring.inverse ES_end * (ES_end * (EN_end - 1))) = N_end := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hES_unit, one_mul, add_sub_cancel, hEN_eq]
      exact IsNilpotent.log_exp (jcNilpotent_isNilpotent f)
    have hss_term : semisimpleFunctionalCalc ES_end Complex.log = S_end := by
      have hS_ss' := jcSemisimple_isSemisimple f
      have hle : (⨆ μ : ℂ, S_end.eigenspace μ) ≤
          LinearMap.eqLocus (semisimpleFunctionalCalc ES_end Complex.log) S_end := by
        refine iSup_le fun μ v hv ↦ ?_
        rw [LinearMap.mem_eqLocus]
        by_cases hv0 : v = 0
        · simp [hv0]
        have hμ_S : S_end.HasEigenvalue μ :=
          Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩)
        have hμ_f : f.HasEigenvalue μ := hasEigenvalue_of_hasEigenvalue_jcSemisimple hμ_S
        obtain ⟨him1, him2⟩ := hX μ hμ_f
        have hv_ES : v ∈ ES_end.eigenspace (Complex.exp μ) := by
          rw [hES_eq, Module.End.mem_eigenspace_iff]
          exact semisimpleFunctionalCalc_apply_of_mem_eigenspace S_end Complex.exp hv
        rw [semisimpleFunctionalCalc_apply_of_mem_eigenspace ES_end Complex.log hv_ES,
          Complex.log_exp him1 him2, Module.End.mem_eigenspace_iff.mp hv]
      rw [hS_ss'.iSup_eigenspace_eq_top, top_le_iff] at hle
      apply LinearMap.ext
      intro v
      have hv : v ∈ LinearMap.eqLocus (semisimpleFunctionalCalc ES_end Complex.log) S_end :=
        hle ▸ trivial
      exact hv
    rw [hss_term, hnil_term, add_comm, jcNilpotent_add_jcSemisimple]
  rw [principalMatrixLog_def, hlog_end, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']

/-- Spectral inversion of `principalMatrixLog` on the open strip `|Im(μ)| < π`. -/
theorem principalMatrixLog_exp_of_eigenvalue_abs_im_lt_pi {X : Matrix m m ℂ}
    (hX : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' X : Module.End ℂ (m → ℂ)) μ →
      |μ.im| < Real.pi) :
    principalMatrixLog (NormedSpace.exp X) = X :=
  principalMatrixLog_exp_of_eigenvalue_im fun μ hμ ↦
    let ⟨h1, h2⟩ := abs_lt.mp (hX μ hμ)
    ⟨h1, h2.le⟩

section OperatorNorm

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

/-- Every eigenvalue `μ` of a complex matrix `A` satisfies `‖μ‖ ≤ ‖A‖` in the `L∞` operator norm. -/
theorem norm_eigenvalue_le_linftyOpNorm {A : Matrix m m ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) μ) :
    ‖μ‖ ≤ ‖A‖ := by
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  have hv : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hm : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv_ne (Subsingleton.elim v 0)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hvi_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := by
      ext j
      have hj : ‖v j‖ ≤ 0 := (hi₀ j (Finset.mem_univ j)).trans hle
      exact norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
    exact hv_ne hv0
  have hrow : ∑ j : m, ‖A i₀ j‖ ≤ ‖A‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : (∑ j : m, ‖A i₀ j‖₊) ≤ Finset.univ.sup (fun i ↦ ∑ j : m, ‖A i j‖₊) :=
      Finset.le_sup (f := fun i ↦ ∑ j : m, ‖A i j‖₊) (Finset.mem_univ i₀)
    have hsup' : ((∑ j : m, ‖A i₀ j‖₊ : NNReal) : ℝ) ≤
        ((Finset.univ.sup (fun i ↦ ∑ j : m, ‖A i j‖₊) : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr hsup
    simpa only [NNReal.coe_sum, coe_nnNorm] using hsup'
  have hmul : ‖μ‖ * ‖v i₀‖ ≤ ‖A‖ * ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖(μ • v) i₀‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ = ‖(A *ᵥ v) i₀‖ := by rw [← hv]
      _ = ‖∑ j : m, A i₀ j * v j‖ := rfl
      _ ≤ ∑ j : m, ‖A i₀ j * v j‖ := norm_sum_le _ _
      _ = ∑ j : m, ‖A i₀ j‖ * ‖v j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : m, ‖A i₀ j‖ * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : m, ‖A i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖A‖ * ‖v i₀‖ := mul_le_mul_of_nonneg_right hrow hvi_pos.le
  exact le_of_mul_le_mul_right hmul hvi_pos

/-- **Norm-ball inversion of `principalMatrixLog`**: for ANY `X : Matrix m m ℂ` with `‖X‖ < π`,
`principalMatrixLog (NormedSpace.exp X) = X`. -/
theorem principalMatrixLog_exp_of_norm_lt_pi {X : Matrix m m ℂ} (hX : ‖X‖ < Real.pi) :
    principalMatrixLog (NormedSpace.exp X) = X :=
  principalMatrixLog_exp_of_eigenvalue_abs_im_lt_pi fun μ hμ ↦
    calc |μ.im| ≤ ‖μ‖ := Complex.abs_im_le_norm μ
      _ ≤ ‖X‖ := norm_eigenvalue_le_linftyOpNorm hμ
      _ < Real.pi := hX

/-- **Uniform conjugation-invariant inversion on complex matrices**: for EVERY invertible matrix
`g : (Matrix m m ℂ)ˣ` (with NO norm bound on `g` or `g⁻¹`) and EVERY `X : Matrix m m ℂ` with
`‖X‖ < π`, `principalMatrixLog (g * NormedSpace.exp X * g⁻¹) = g * X * g⁻¹`. -/
theorem principalMatrixLog_conj_exp_of_norm_lt_pi (g : (Matrix m m ℂ)ˣ) {X : Matrix m m ℂ}
    (hX : ‖X‖ < Real.pi) :
    principalMatrixLog ((g : Matrix m m ℂ) * NormedSpace.exp X *
        ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)) =
      (g : Matrix m m ℂ) * X * ((g⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := by
  rw [principalMatrixLog_units_conj, principalMatrixLog_exp_of_norm_lt_pi hX]

private lemma exp_log_of_norm_sub_one_lt {A : Matrix m m ℂ} (hA : ‖A - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log A) = A := by
  by_cases hA1 : A = 1
  · subst hA1; simp [NormedSpace.log_one, NormedSpace.exp_zero]
  have hpos : 0 < ‖A - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA1)
  set R : ℝ := ‖A - 1‖⁻¹
  have h1R : (1 : ℝ) < R := (one_lt_inv₀ hpos).mpr hA
  let γ : ℂ → Matrix m m ℂ := fun z ↦ 1 + z • (A - 1)
  have hγ_maps : ∀ z ∈ Metric.ball (0 : ℂ) R, γ z ∈ Metric.ball (1 : Matrix m m ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : γ z - 1 = z • (A - 1) := by simp [γ]
    rw [hsub, norm_smul]
    calc ‖z‖ * ‖A - 1‖ < R * ‖A - 1‖ := mul_lt_mul_of_pos_right hz hpos
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hγ_an : AnalyticOnNhd ℂ γ (Metric.ball (0 : ℂ) R) := by
    intro z _
    exact (analyticAt_const).add ((analyticAt_id).smul analyticAt_const)
  have hlog_an : AnalyticOnNhd ℂ (NormedSpace.log : Matrix m m ℂ → Matrix m m ℂ)
      (Metric.ball (1 : Matrix m m ℂ) 1) := by
    intro B hB
    have hball := NormedSpace.log_hasFPowerSeriesOnBall ℂ (Matrix m m ℂ)
    exact hball.analyticAt_of_mem
      (by simpa [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_one] using hB)
  have hexp_an : AnalyticOnNhd ℂ (NormedSpace.exp : Matrix m m ℂ → Matrix m m ℂ) Set.univ := by
    let _ : ContinuousSMul ℚ ℂ := IsScalarTower.continuousSMul ℝ
    intro B _
    exact NormedSpace.exp_analytic B
  have hF_an : AnalyticOnNhd ℂ (fun z ↦ NormedSpace.exp (NormedSpace.log (γ z)))
      (Metric.ball (0 : ℂ) R) :=
    fun z hz ↦ (hexp_an _ (Set.mem_univ _)).comp ((hlog_an _ (hγ_maps z hz)).comp (hγ_an z hz))
  have hev : (fun z ↦ NormedSpace.exp (NormedSpace.log (γ z))) =ᶠ[𝓝 (0 : ℂ)] γ := by
    have hcont : ContinuousAt γ 0 := (hγ_an 0 (Metric.mem_ball_self (by positivity))).continuousAt
    have ht : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 (1 : Matrix m m ℂ)) := by
      simpa [γ] using hcont.tendsto
    exact ht.eventually (NormedSpace.eventually_exp_log (Matrix m m ℂ))
  have heq := hF_an.eqOn_of_preconnected_of_eventuallyEq hγ_an
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self (by positivity)) hev
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; exact h1R
  have h1 := heq h1mem
  simpa [γ] using h1

private lemma log_mulVec_of_eigenvector {A : Matrix m m ℂ} (hA : ‖A - 1‖ < 1) {μ : ℂ} {v : m → ℂ}
    (hv : A *ᵥ v = μ • v) (hv_ne : v ≠ 0) :
    (NormedSpace.log A) *ᵥ v = Complex.log μ • v := by
  have hsub_v : (A - 1) *ᵥ v = (μ - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_smul, one_smul]
  have hμ_eig : Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' (A - 1) : Module.End ℂ (m → ℂ)) (μ - 1) :=
    Module.End.hasEigenvalue_iff.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr hsub_v, hv_ne⟩)
  have hμ_lt : ‖μ - 1‖ < 1 := (norm_eigenvalue_le_linftyOpNorm hμ_eig).trans_lt hA
  have hpow : ∀ k : ℕ, ((A - 1) ^ k) *ᵥ v = (μ - 1) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hsub_v, smul_smul, mul_comm,
          pow_succ']
  have hsum : HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ (k + 1) / k) • (A - 1) ^ k)
      (NormedSpace.log A) := by
    rw [NormedSpace.log_eq_tsum ℂ]
    exact (NormedSpace.logSeries_summable_of_norm_lt_one ℂ (Matrix m m ℂ) hA).hasSum
  let L : Matrix m m ℂ →ₗ[ℂ] (m → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  have hLcont : Continuous L := by
    change Continuous (fun M : Matrix m m ℂ ↦ M *ᵥ v)
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun M : Matrix m m ℂ ↦ ∑ j : m, M i j * v j)
    fun_prop
  have hLsum : HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ (k + 1) * (μ - 1) ^ k / k) • v)
      ((NormedSpace.log A) *ᵥ v) := by
    have h1 := hsum.map L.toAddMonoidHom hLcont
    refine h1.congr_fun fun k ↦ ?_
    change (((-1 : ℂ) ^ (k + 1) * (μ - 1) ^ k / k) • v) =
      (((-1 : ℂ) ^ (k + 1) / k) • (A - 1) ^ k) *ᵥ v
    rw [Matrix.smul_mulVec, hpow k, smul_smul, div_mul_eq_mul_div]
  have hRsum : HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ (k + 1) * (μ - 1) ^ k / k) • v)
      (Complex.log μ • v) := by
    have h := Complex.hasSum_taylorSeries_log hμ_lt
    rw [add_sub_cancel] at h
    exact h.smul_const v
  exact hLsum.unique hRsum

/-- **Agreement with `NormedSpace.log` on the open unit ball**: for EVERY `A : Matrix m m ℂ` with
`‖A - 1‖ < 1`, `principalMatrixLog A = NormedSpace.log A`. -/
theorem principalMatrixLog_eq_log_of_norm_sub_one_lt {A : Matrix m m ℂ} (hA : ‖A - 1‖ < 1) :
    principalMatrixLog A = NormedSpace.log A := by
  set X := NormedSpace.log A
  have hexp : NormedSpace.exp X = A := exp_log_of_norm_sub_one_lt hA
  rw [← hexp]
  refine principalMatrixLog_exp_of_eigenvalue_abs_im_lt_pi fun lam hlam ↦ ?_
  set W : Submodule ℂ (m → ℂ) :=
    Module.End.eigenspace (Matrix.toLinAlgEquiv' X : Module.End ℂ (m → ℂ)) lam
  have hcomm_XA : Commute X A := (Commute.refl A).log_left
  have hmaps : MapsTo (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)) W W := by
    intro v hv
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hv ⊢
    have hAX : X *ᵥ (A *ᵥ v) = A *ᵥ (X *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm_XA.eq]
    change X *ᵥ (A *ᵥ v) = lam • (A *ᵥ v)
    rw [hAX, show X *ᵥ v = lam • v from hv, Matrix.mulVec_smul]
  have hW_nontriv : Nontrivial W := by
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hlam
    exact ⟨⟨⟨v, hv_mem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
  let A_W : Module.End ℂ W := (Matrix.toLinAlgEquiv' A : Module.End ℂ (m → ℂ)).restrict hmaps
  obtain ⟨μ, hμ_W⟩ := Module.End.exists_eigenvalue A_W
  obtain ⟨⟨w, hw_W⟩, hw_eig, hw_ne_sub⟩ := (Submodule.ne_bot_iff _).mp hμ_W
  have hw_ne : w ≠ 0 := fun h ↦ hw_ne_sub (Subtype.ext h)
  have hAw : A *ᵥ w = μ • w := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_eig)
  have hXw : X *ᵥ w = lam • w := Module.End.mem_eigenspace_iff.mp hw_W
  have hlog_w : X *ᵥ w = Complex.log μ • w := log_mulVec_of_eigenvector hA hAw hw_ne
  have hlam_eq : lam = Complex.log μ := by
    have h0 : (lam - Complex.log μ) • w = 0 := by
      rw [sub_smul, sub_eq_zero, ← hXw, hlog_w]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw_ne)
  have hsub_w : (A - 1) *ᵥ w = (μ - 1) • w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAw, sub_smul, one_smul]
  have hμ1_eig : Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' (A - 1) : Module.End ℂ (m → ℂ)) (μ - 1) :=
    Module.End.hasEigenvalue_iff.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨w, Module.End.mem_eigenspace_iff.mpr hsub_w, hw_ne⟩)
  have hμ1_lt : ‖μ - 1‖ < 1 := (norm_eigenvalue_le_linftyOpNorm hμ1_eig).trans_lt hA
  have hμ_re : 0 < μ.re := by
    have hre_le : |μ.re - 1| ≤ ‖μ - 1‖ := by
      simpa using Complex.abs_re_le_norm (μ - 1)
    linarith [(abs_lt.mp (hre_le.trans_lt hμ1_lt)).1]
  rw [hlam_eq, Complex.log_im]
  exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hμ_re)).trans (by linarith [Real.pi_pos])

/-- `principalMatrixLog` agrees with `NormedSpace.log` on a neighborhood of `1`. -/
theorem eventually_principalMatrixLog_eq_log :
    ∀ᶠ A in 𝓝 (1 : Matrix m m ℂ), principalMatrixLog A = NormedSpace.log A := by
  filter_upwards [Metric.ball_mem_nhds (1 : Matrix m m ℂ) zero_lt_one] with A hA
  rw [Metric.mem_ball, dist_eq_norm] at hA
  exact principalMatrixLog_eq_log_of_norm_sub_one_lt hA

end OperatorNorm

end ComplexMatrixLog

/-! ### 3. Canonical principal real matrix logarithm on `Matrix m m ℝ` -/

section RealMatrixHelpers

variable {m : Type*}

private lemma map_ofReal_one [DecidableEq m] :
    (1 : Matrix m m ℝ).map Complex.ofReal = (1 : Matrix m m ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_mul [Fintype m] (A B : Matrix m m ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_re_map_ofReal (A : Matrix m m ℝ) :
    (A.map Complex.ofReal).map Complex.re = A := by
  ext i j
  simp

private lemma map_re_mul_ofReal_left [Fintype m] (A : Matrix m m ℝ) (B : Matrix m m ℂ) :
    (A.map Complex.ofReal * B).map Complex.re = A * B.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_re_mul_ofReal_right [Fintype m] (A : Matrix m m ℂ) (B : Matrix m m ℝ) :
    (A * B.map Complex.ofReal).map Complex.re = A.map Complex.re * B := by
  ext i j
  simp [Matrix.mul_apply]

end RealMatrixHelpers

section RealMatrixLog

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Canonical conjugation-invariant principal logarithm on real square matrices `Matrix m m ℝ`,
defined as the real part of `principalMatrixLog (A.map Complex.ofReal)`. -/
noncomputable def principalRealMatrixLog (A : Matrix m m ℝ) : Matrix m m ℝ :=
  (principalMatrixLog (A.map Complex.ofReal)).map Complex.re

/-- Definitional unfolding of `PaperLib.LieAlgebra.principalRealMatrixLog`. -/
theorem principalRealMatrixLog_def (A : Matrix m m ℝ) :
    principalRealMatrixLog A = (principalMatrixLog (A.map Complex.ofReal)).map Complex.re := by
  rw [principalRealMatrixLog]

private lemma exp_map_ofReal (A : Matrix m m ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := TauCeti.normedAlgebraRatOfReal
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  let φ : Matrix m m ℝ →+* Matrix m m ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_one' := map_ofReal_one
      map_mul' := map_ofReal_mul
      map_zero' := by ext _ _; simp
      map_add' := fun M N ↦ by ext i j; simp }
  have hcont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact NormedSpace.map_exp φ hcont A

@[simp]
theorem principalRealMatrixLog_one : principalRealMatrixLog (1 : Matrix m m ℝ) = 0 := by
  rw [principalRealMatrixLog_def, map_ofReal_one, principalMatrixLog_one]
  ext _ _
  simp

/-- **Unconditional conjugation equivariance of `principalRealMatrixLog`**: for EVERY invertible
real matrix `g : (Matrix m m ℝ)ˣ` (with NO norm bound on `g` or `g⁻¹`) and EVERY real matrix
`A : Matrix m m ℝ`,
`principalRealMatrixLog (g * A * g⁻¹) = g * principalRealMatrixLog A * g⁻¹`. -/
theorem principalRealMatrixLog_units_conj (g : (Matrix m m ℝ)ˣ) (A : Matrix m m ℝ) :
    principalRealMatrixLog ((g : Matrix m m ℝ) * A * ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) =
      (g : Matrix m m ℝ) * principalRealMatrixLog A * ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  let gC : (Matrix m m ℂ)ˣ :=
    { val := (g : Matrix m m ℝ).map Complex.ofReal
      inv := ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ).map Complex.ofReal
      val_inv := by rw [← map_ofReal_mul, Units.mul_inv, map_ofReal_one]
      inv_val := by rw [← map_ofReal_mul, Units.inv_mul, map_ofReal_one] }
  rw [principalRealMatrixLog_def, map_ofReal_mul, map_ofReal_mul]
  change (principalMatrixLog ((gC : Matrix m m ℂ) * A.map Complex.ofReal *
      ((gC⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ))).map Complex.re = _
  rw [principalMatrixLog_units_conj gC (A.map Complex.ofReal)]
  change (((g : Matrix m m ℝ).map Complex.ofReal * principalMatrixLog (A.map Complex.ofReal)) *
      ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ).map Complex.ofReal).map Complex.re = _
  rw [map_re_mul_ofReal_right, map_re_mul_ofReal_left, principalRealMatrixLog_def]

/-- Conjugation equivariance of `principalRealMatrixLog` for an arbitrary `IsUnit g`. -/
theorem principalRealMatrixLog_conj (g A : Matrix m m ℝ) (hg : IsUnit g) :
    principalRealMatrixLog (g * A * g⁻¹) = g * principalRealMatrixLog A * g⁻¹ := by
  obtain ⟨u, rfl⟩ := hg
  simpa only [Matrix.coe_units_inv] using principalRealMatrixLog_units_conj u A

/-- Spectral inversion of `principalRealMatrixLog`: if every complex eigenvalue `μ` of
`X.map Complex.ofReal` satisfies `-π < Im(μ) ≤ π`, then
`principalRealMatrixLog (NormedSpace.exp X) = X`. -/
theorem principalRealMatrixLog_exp_of_eigenvalue_im {X : Matrix m m ℝ}
    (hX : ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLinAlgEquiv' (X.map Complex.ofReal) : Module.End ℂ (m → ℂ)) μ →
      -Real.pi < μ.im ∧ μ.im ≤ Real.pi) :
    principalRealMatrixLog (NormedSpace.exp X) = X := by
  rw [principalRealMatrixLog_def, exp_map_ofReal, principalMatrixLog_exp_of_eigenvalue_im hX,
    map_re_map_ofReal]

section RealOperatorNorm

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

private lemma linftyOpNorm_map_ofReal (A : Matrix m m ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  simp [Matrix.linfty_opNorm_def]

/-- **Norm-ball inversion of `principalRealMatrixLog`**: for ANY `X : Matrix m m ℝ` with
`‖X‖ < π`, `principalRealMatrixLog (NormedSpace.exp X) = X`. -/
theorem principalRealMatrixLog_exp_of_norm_lt_pi {X : Matrix m m ℝ} (hX : ‖X‖ < Real.pi) :
    principalRealMatrixLog (NormedSpace.exp X) = X := by
  have hexp : (NormedSpace.exp X).map Complex.ofReal = NormedSpace.exp (X.map Complex.ofReal) :=
    exp_map_ofReal X
  rw [principalRealMatrixLog_def, hexp,
    principalMatrixLog_exp_of_norm_lt_pi (by rwa [linftyOpNorm_map_ofReal]),
    map_re_map_ofReal]

/-- **Uniform conjugation-invariant inversion on real matrices**: for EVERY invertible real matrix
`g : (Matrix m m ℝ)ˣ` (with NO norm bound on `g` or `g⁻¹`) and EVERY `v : Matrix m m ℝ` with
`‖v‖ < π`, `principalRealMatrixLog (g * NormedSpace.exp v * g⁻¹) = g * v * g⁻¹`. -/
theorem principalRealMatrixLog_conj_exp_of_norm_lt_pi (g : (Matrix m m ℝ)ˣ) {v : Matrix m m ℝ}
    (hv : ‖v‖ < Real.pi) :
    principalRealMatrixLog ((g : Matrix m m ℝ) * NormedSpace.exp v *
        ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) =
      (g : Matrix m m ℝ) * v * ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  rw [principalRealMatrixLog_units_conj, principalRealMatrixLog_exp_of_norm_lt_pi hv]

/-- Existential form of uniform conjugation-invariant inversion on real matrices (with uniform
`δ = π` independent of `g`): there exists `δ > 0` such that for ALL `g : (Matrix m m ℝ)ˣ` and ALL
`v : Matrix m m ℝ` with `‖v‖ < δ`,
`principalRealMatrixLog (g * NormedSpace.exp v * g⁻¹) = g * v * g⁻¹`. -/
theorem exists_pos_principalRealMatrixLog_conj_exp_eq :
    ∃ δ > 0, ∀ (g : (Matrix m m ℝ)ˣ) (v : Matrix m m ℝ), ‖v‖ < δ →
      principalRealMatrixLog ((g : Matrix m m ℝ) * NormedSpace.exp v *
          ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) =
        (g : Matrix m m ℝ) * v * ((g⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) :=
  ⟨Real.pi, Real.pi_pos, fun g _ hv ↦ principalRealMatrixLog_conj_exp_of_norm_lt_pi g hv⟩

/-- **Agreement with `NormedSpace.log` on the open unit ball**: for EVERY `A : Matrix m m ℝ` with
`‖A - 1‖ < 1`, `principalRealMatrixLog A = NormedSpace.log A`. -/
theorem principalRealMatrixLog_eq_log_of_norm_sub_one_lt {A : Matrix m m ℝ} (hA : ‖A - 1‖ < 1) :
    principalRealMatrixLog A = NormedSpace.log A := by
  let φ : Matrix m m ℝ →+* Matrix m m ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_one' := map_ofReal_one
      map_mul' := map_ofReal_mul
      map_zero' := by ext _ _; simp
      map_add' := fun M N ↦ by ext i j; simp }
  have hcont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have hAC : ‖A.map Complex.ofReal - 1‖ < 1 := by
    have hsub : A.map Complex.ofReal - 1 = (A - 1).map Complex.ofReal := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rwa [hsub, linftyOpNorm_map_ofReal]
  have hmap : (NormedSpace.log A).map Complex.ofReal = NormedSpace.log (A.map Complex.ofReal) :=
    NormedSpace.map_log_of_mem_ball φ hcont (by simpa [Metric.mem_ball, dist_eq_norm] using hA)
  rw [principalRealMatrixLog_def, principalMatrixLog_eq_log_of_norm_sub_one_lt hAC, ← hmap]
  exact map_re_map_ofReal (NormedSpace.log A)

/-- `principalRealMatrixLog` agrees with `NormedSpace.log` on a neighborhood of `1`. -/
theorem eventually_principalRealMatrixLog_eq_log :
    ∀ᶠ A in 𝓝 (1 : Matrix m m ℝ), principalRealMatrixLog A = NormedSpace.log A := by
  filter_upwards [Metric.ball_mem_nhds (1 : Matrix m m ℝ) zero_lt_one] with A hA
  rw [Metric.mem_ball, dist_eq_norm] at hA
  exact principalRealMatrixLog_eq_log_of_norm_sub_one_lt hA

end RealOperatorNorm

end RealMatrixLog

end PaperLib.LieAlgebra
