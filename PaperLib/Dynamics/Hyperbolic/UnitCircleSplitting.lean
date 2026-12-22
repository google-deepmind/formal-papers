/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.Analysis.Normed.Group.CompatibleNorm

import PaperLib.Dynamics.DifferenceEquation.LinearInstability
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.LinearAlgebra.Eigenspace.Minpoly

/-!
# Unit-Circle Spectral Splitting and Adapted Norms

Factorization of nonzero real polynomials across the closed unit disc `{z : ℂ | ‖z‖ ≤ 1}` versus
its exterior `{z : ℂ | 1 < ‖z‖}`, invariant subspace decomposition `Ecs × Eu ≃L[ℝ] E` of a
bounded linear operator `A : E →L[ℝ] E` on a finite-dimensional real normed space `E`, and
Lyapunov/Mather adapted-norm renorming yielding `1 < ρ < β` with `‖Acs‖ ≤ ρ` and
`‖Au⁻¹‖ ≤ β⁻¹`.

Unlike hyperbolic splitting across the imaginary axis (`SpectralSplitting`), the unit-circle
splitting does not exclude eigenvalues of modulus `1` from the center-stable factor `Ecs`, so it
applies directly to center-stable invariant manifold theory for discrete-time diffeomorphisms and
gradient/proximal maps.

## Main declarations

- `Polynomial.exists_isCoprime_mul_eq_norm_le_one`: coprime factorization `p_cs * p_u = p` across
  `‖z‖ ≤ 1` and `1 < ‖z‖`, together with `Polynomial.exists_unitCircle_bezout`.
- `Dynamics.opOrbitNormVal`, `Dynamics.OpOrbitRenorm`: equivalent norm renorming `V` so an
  operator `T` with `∀ n v, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖` satisfies `‖T‖ ≤ r⁻¹`.
- `Dynamics.UnitCircleSplitting`, `Dynamics.exists_unitCircleSplitting`,
  `Dynamics.exists_unitCircleSplitting_of_real_eigenvector`: full invariant splitting
  `(Ecs × Eu) ≃L[ℝ] E` with `1 < ρ < β`, `‖Acs‖ ≤ ρ`, `‖Au.symm‖ ≤ β⁻¹`, and `Nontrivial Eu`
  whenever `minpoly ℝ A` has a complex root of modulus `> 1` or `A` has a real eigenvalue `|μ| > 1`.
- `Dynamics.exists_nontrivial_unitCircleSplitting_two_smul`,
  `Dynamics.subsingleton_unitCircleSplitting_id_eu`: standard-axiom non-vacuity and unit-circle
  sharpness witnesses.

## References

* Roussel Desmond Nzoyem, David A. W. Barton, Tom Deakin, *Neural Context Flows for
  Meta-Learning of Dynamical Systems*, arXiv:2405.02154 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Metric Polynomial Set
open scoped NNReal Uniformity

/-! ### 1. Real Polynomial Factorization Across the Unit Circle -/

section PolynomialUnitCircle

namespace Polynomial

/-- **Unit-circle coprime factorization of a nonzero real polynomial**: any nonzero `p : ℝ[X]`
splits as `p_cs * p_u` with `IsCoprime p_cs p_u`, where every complex root of `p_cs` satisfies
`‖z‖ ≤ 1` and every complex root of `p_u` satisfies `1 < ‖z‖`. -/
theorem exists_isCoprime_mul_eq_norm_le_one {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ p_cs p_u : ℝ[X],
      IsCoprime p_cs p_u ∧ p_cs * p_u = p ∧
      (∀ z : ℂ, aeval z p_cs = 0 → ‖z‖ ≤ 1) ∧
      (∀ z : ℂ, aeval z p_u = 0 → 1 < ‖z‖) := by
  classical
  let S : ℝ[X] → Prop := fun q ↦ ∀ z : ℂ, aeval z q = 0 → ‖z‖ ≤ 1
  let F := UniqueFactorizationMonoid.normalizedFactors p
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have hroot (s : Multiset ℝ[X]) (z : ℂ) (h : aeval z s.prod = 0) :
      ∃ q ∈ s, aeval z q = 0 := by
    rwa [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
  have hcs (z : ℂ) (h : aeval z ((F.filter S).prod * (u : ℝ[X])) = 0) : ‖z‖ ≤ 1 := by
    rw [map_mul] at h
    obtain ⟨q, hq, hqz⟩ :=
      hroot _ z ((mul_eq_zero.mp h).resolve_right (u.isUnit.map (aeval z)).ne_zero)
    exact (Multiset.mem_filter.mp hq).2 z hqz
  have hu' (z : ℂ) (h : aeval z (F.filter (¬S ·)).prod = 0) : 1 < ‖z‖ := by
    obtain ⟨q, hq, hqz⟩ := hroot _ z h
    obtain ⟨hqF, hqS⟩ := Multiset.mem_filter.mp hq
    obtain ⟨w, hw, hwgt⟩ : ∃ w : ℂ, aeval w q = 0 ∧ 1 < ‖w‖ := by
      simpa [S, not_le] using hqS
    have hzw := (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqF
      ).norm_eq_of_aeval_eq_zero hqz hw
    exact hzw ▸ hwgt
  refine ⟨(F.filter S).prod * (u : ℝ[X]), (F.filter (¬S ·)).prod, ?_, ?_, hcs, hu'⟩
  · refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦ ?_
    by_cases hz : aeval z ((F.filter S).prod * (u : ℝ[X])) = 0
    · exact .inr fun hz' ↦ (hcs z hz).not_gt (hu' z hz')
    · exact .inl hz
  · rw [mul_right_comm, Multiset.prod_filter_mul_prod_filter_not, hu]

/-- **Unit-circle factorization with explicit Bézout cofactors and uniform spectral radius
margin**: produces `p_cs`, `p_u`, `e_cs`, `e_u`, and a margin `β_min > 1` below all complex roots
of `p_u` (`∀ z : ℂ, aeval z p_u = 0 → β_min ≤ ‖z‖`). -/
theorem exists_unitCircle_bezout {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ p_cs p_u e_cs e_u : ℝ[X], ∃ β_min : ℝ,
      1 < β_min ∧
      p_cs * p_u = p ∧
      e_cs * p_cs + e_u * p_u = 1 ∧
      IsCoprime X p_u ∧
      (∀ z : ℂ, aeval z p_cs = 0 → ‖z‖ ≤ 1) ∧
      (∀ z : ℂ, aeval z p_u = 0 → β_min ≤ ‖z‖) := by
  classical
  obtain ⟨p_cs, p_u, hcop, hmul, hcs, hu⟩ := exists_isCoprime_mul_eq_norm_le_one hp
  obtain ⟨e_cs, e_u, hbez⟩ := hcop
  have hpu0 : p_u ≠ 0 := by rintro rfl; rw [mul_zero] at hmul; exact hp hmul.symm
  have hXcop : IsCoprime X p_u := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦ ?_
    by_cases hz : z = 0
    · exact .inr fun hz' ↦ by have h1 := hu z hz'; rw [hz, norm_zero] at h1; linarith
    · exact .inl (by simpa using hz)
  let qC : ℂ[X] := p_u.map (algebraMap ℝ ℂ)
  have hqC0 : qC ≠ 0 := Polynomial.map_ne_zero hpu0
  have hmem_iff (z : ℂ) : z ∈ qC.roots.toFinset ↔ aeval z p_u = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hqC0, Polynomial.IsRoot,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  obtain ⟨β_min, hβ_gt, hβ_le⟩ :
      ∃ β_min : ℝ, 1 < β_min ∧ ∀ z : ℂ, aeval z p_u = 0 → β_min ≤ ‖z‖ := by
    rcases qC.roots.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨2, by norm_num, fun z hz ↦ False.elim ?_⟩
      have hmem : z ∈ qC.roots.toFinset := (hmem_iff z).2 hz
      rw [he] at hmem
      exact Finset.notMem_empty z hmem
    · obtain ⟨z₀, hz₀, hmin⟩ := qC.roots.toFinset.exists_min_image (fun z : ℂ ↦ ‖z‖) hne
      have hz₀_eval : aeval z₀ p_u = 0 := (hmem_iff z₀).1 hz₀
      refine ⟨‖z₀‖, hu z₀ hz₀_eval, fun z hz ↦ hmin z ((hmem_iff z).2 hz)⟩
  exact ⟨p_cs, p_u, e_cs, e_u, β_min, hβ_gt, hmul, hbez, hXcop, hcs, hβ_le⟩

end Polynomial

end PolynomialUnitCircle

/-! ### 2. Operator-Orbit Adapted Norm Renorming -/

namespace Dynamics

universe u

section OpOrbitNormVal

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Adapted norm functional `‖v‖_ad := ⨆ n : ℕ, r ^ n * ‖(T ^ n) v‖` for an operator `T` with
`∀ n v, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖` (`0 < r`). -/
noncomputable def opOrbitNormVal (T : V →L[ℝ] V) (r : ℝ) (v : V) : ℝ :=
  ⨆ n : ℕ, r ^ n * ‖(T ^ n) v‖

/-- Definitional unfolding of `Dynamics.opOrbitNormVal`. -/
theorem opOrbitNormVal_def (T : V →L[ℝ] V) (r : ℝ) (v : V) :
    opOrbitNormVal T r v = ⨆ n : ℕ, r ^ n * ‖(T ^ n) v‖ := rfl

private lemma bddAbove_opOrbit (T : V →L[ℝ] V) {r C : ℝ}
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (v : V) :
    BddAbove (Set.range fun n : ℕ ↦ r ^ n * ‖(T ^ n) v‖) :=
  ⟨C * ‖v‖, by rintro _ ⟨n, rfl⟩; exact hbd n v⟩

/-- Original norm is bounded by `opOrbitNormVal`: `‖v‖ ≤ opOrbitNormVal T r v`. -/
theorem norm_le_opOrbitNormVal (T : V →L[ℝ] V) {r C : ℝ}
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (v : V) :
    ‖v‖ ≤ opOrbitNormVal T r v := by
  have h0 : ‖v‖ = r ^ 0 * ‖(T ^ 0) v‖ := by simp
  rw [h0]
  exact le_ciSup (bddAbove_opOrbit T hbd v) 0

/-- Upper equivalence bound `opOrbitNormVal T r v ≤ C * ‖v‖`. -/
theorem opOrbitNormVal_le (T : V →L[ℝ] V) {r C : ℝ}
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (v : V) :
    opOrbitNormVal T r v ≤ C * ‖v‖ :=
  ciSup_le fun n ↦ hbd n v

@[simp]
theorem opOrbitNormVal_zero (T : V →L[ℝ] V) (r : ℝ) : opOrbitNormVal T r 0 = 0 := by
  simp [opOrbitNormVal]

@[simp]
theorem opOrbitNormVal_neg (T : V →L[ℝ] V) (r : ℝ) (v : V) :
    opOrbitNormVal T r (-v) = opOrbitNormVal T r v := by
  simp [opOrbitNormVal]

/-- Scalar homogeneity of `Dynamics.opOrbitNormVal`. -/
theorem opOrbitNormVal_smul (T : V →L[ℝ] V) {r C : ℝ}
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (c : ℝ) (v : V) :
    opOrbitNormVal T r (c • v) = |c| * opOrbitNormVal T r v := by
  by_cases hc : c = 0
  · subst hc; simp
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
  · rw [map_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm (r ^ n) |c|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_opOrbit T hbd v) n) hc_pos.le
  · rw [← le_div_iff₀' hc_pos]
    refine ciSup_le fun n ↦ ?_
    rw [le_div_iff₀' hc_pos, mul_left_comm, ← Real.norm_eq_abs, ← norm_smul, ← map_smul]
    exact le_ciSup (bddAbove_opOrbit T hbd (c • v)) n

/-- Triangle inequality for `Dynamics.opOrbitNormVal`. -/
theorem opOrbitNormVal_add_le (T : V →L[ℝ] V) {r C : ℝ} (hr : 0 < r)
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (u v : V) :
    opOrbitNormVal T r (u + v) ≤ opOrbitNormVal T r u + opOrbitNormVal T r v := by
  refine ciSup_le fun n ↦ ?_
  calc r ^ n * ‖(T ^ n) (u + v)‖
      = r ^ n * ‖(T ^ n) u + (T ^ n) v‖ := by rw [map_add]
    _ ≤ r ^ n * (‖(T ^ n) u‖ + ‖(T ^ n) v‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hr.le n)
    _ = r ^ n * ‖(T ^ n) u‖ + r ^ n * ‖(T ^ n) v‖ := mul_add _ _ _
    _ ≤ opOrbitNormVal T r u + opOrbitNormVal T r v :=
        add_le_add (le_ciSup (bddAbove_opOrbit T hbd u) n) (le_ciSup (bddAbove_opOrbit T hbd v) n)

/-- One-step contraction bound `opOrbitNormVal T r (T v) ≤ r⁻¹ * opOrbitNormVal T r v`. -/
theorem opOrbitNormVal_apply_le (T : V →L[ℝ] V) {r C : ℝ} (hr : 0 < r)
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (v : V) :
    opOrbitNormVal T r (T v) ≤ r⁻¹ * opOrbitNormVal T r v := by
  refine ciSup_le fun n ↦ ?_
  have hmul : (T ^ n) (T v) = (T ^ (n + 1)) v := by rw [pow_succ]; rfl
  have hstep : r ^ n * ‖(T ^ n) (T v)‖ = r⁻¹ * (r ^ (n + 1) * ‖(T ^ (n + 1)) v‖) := by
    calc r ^ n * ‖(T ^ n) (T v)‖
        = (r⁻¹ * r) * (r ^ n * ‖(T ^ (n + 1)) v‖) := by
          rw [inv_mul_cancel₀ hr.ne', one_mul, hmul]
      _ = r⁻¹ * (r ^ (n + 1) * ‖(T ^ (n + 1)) v‖) := by
          rw [pow_succ]; ring
  rw [hstep]
  exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_opOrbit T hbd v) (n + 1))
    (inv_nonneg.2 hr.le)

/-- `AddGroupNorm` bundled from `opOrbitNormVal`. -/
noncomputable def opOrbitAddGroupNorm (T : V →L[ℝ] V) {r C : ℝ} (hr : 0 < r)
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) : AddGroupNorm V where
  toFun := opOrbitNormVal T r
  map_zero' := opOrbitNormVal_zero T r
  add_le' := opOrbitNormVal_add_le T hr hbd
  neg' := opOrbitNormVal_neg T r
  eq_zero_of_map_eq_zero' v hv := norm_eq_zero.mp <|
    le_antisymm ((norm_le_opOrbitNormVal T hbd v).trans_eq hv) (norm_nonneg v)

/-- Evaluation of `Dynamics.opOrbitAddGroupNorm`. -/
@[simp, grind =]
theorem opOrbitAddGroupNorm_apply (T : V →L[ℝ] V) {r C : ℝ} (hr : 0 < r)
    (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) (v : V) :
    opOrbitAddGroupNorm T hr hbd v = opOrbitNormVal T r v := rfl

/-- The uniformity induced by `opOrbitAddGroupNorm` equals the uniformity of `V`. -/
theorem uniformity_opOrbitAddGroupNorm (T : V →L[ℝ] V) {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖) :
    𝓤 V = @uniformity V (opOrbitAddGroupNorm T hr hbd).toNormedAddCommGroup.toUniformSpace := by
  let C' : ℝ≥0 := Real.toNNReal C
  have hC'_coe : (C' : ℝ) = C := Real.coe_toNNReal C hC
  refine (opOrbitAddGroupNorm T hr hbd).uniformity_eq_of_le (C := C') (D := 1)
    (fun v ↦ ?_) (fun v ↦ ?_)
  · change opOrbitNormVal T r v ≤ (C' : ℝ) * ‖v‖
    rw [hC'_coe]
    exact opOrbitNormVal_le T hbd v
  · change ‖v‖ ≤ ((1 : ℝ≥0) : ℝ) * opOrbitNormVal T r v
    simpa only [NNReal.coe_one, one_mul] using norm_le_opOrbitNormVal T hbd v

end OpOrbitNormVal

/-- Type synonym equipping `V` with the equivalent orbit-adapted norm `opOrbitNormVal T r` while
retaining the uniformity and topology of `V` definitionally. -/
def OpOrbitRenorm {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (_T : V →L[ℝ] V) (_r _C : ℝ) (_hr : 0 < _r) (_hC : 0 ≤ _C)
    (_hbd : ∀ n : ℕ, ∀ v : V, _r ^ n * ‖(_T ^ n) v‖ ≤ _C * ‖v‖) : Type u := V

namespace OpOrbitRenorm

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : V →L[ℝ] V} {r C : ℝ} {hr : 0 < r} {hC : 0 ≤ C}
  {hbd : ∀ n : ℕ, ∀ v : V, r ^ n * ‖(T ^ n) v‖ ≤ C * ‖v‖}

/-- Map from `V` into the renormed space `OpOrbitRenorm`. -/
def ofOriginal (x : V) : OpOrbitRenorm T r C hr hC hbd := x

/-- Map from `OpOrbitRenorm` back to `V`. -/
def val (x : OpOrbitRenorm T r C hr hC hbd) : V := x

@[simp] theorem val_ofOriginal (x : V) :
    val (ofOriginal (T := T) (r := r) (C := C) (hr := hr) (hC := hC) (hbd := hbd) x) = x := rfl

@[simp] theorem ofOriginal_val (x : OpOrbitRenorm T r C hr hC hbd) : ofOriginal (val x) = x := rfl

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (OpOrbitRenorm T r C hr hC hbd) :=
  (opOrbitAddGroupNorm T hr hbd).toNormedAddCommGroupOfUniformity
    (uniformity_opOrbitAddGroupNorm T hr hC hbd)

instance instModule : Module ℝ (OpOrbitRenorm T r C hr hC hbd) :=
  inferInstanceAs (Module ℝ V)

instance instNormedSpace : NormedSpace ℝ (OpOrbitRenorm T r C hr hC hbd) where
  norm_smul_le c x := by
    change opOrbitNormVal T r (c • val x) ≤ ‖c‖ * opOrbitNormVal T r (val x)
    rw [opOrbitNormVal_smul T hbd, Real.norm_eq_abs]

instance instCompleteSpace [CompleteSpace V] : CompleteSpace (OpOrbitRenorm T r C hr hC hbd) :=
  inferInstanceAs (CompleteSpace V)

@[simp, grind =]
theorem norm_eq (x : OpOrbitRenorm T r C hr hC hbd) : ‖x‖ = opOrbitNormVal T r (val x) := rfl

/-- Canonical continuous linear equivalence from `OpOrbitRenorm` back to `V`. -/
noncomputable def toOriginal : OpOrbitRenorm T r C hr hC hbd ≃L[ℝ] V where
  toFun := val
  invFun := ofOriginal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (LinearMap.mkContinuous
    ({ toFun := val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      OpOrbitRenorm T r C hr hC hbd →ₗ[ℝ] V) 1
    fun x ↦ by
      change ‖val x‖ ≤ 1 * opOrbitNormVal T r (val x)
      simpa only [one_mul] using norm_le_opOrbitNormVal T hbd (val x)).continuous
  continuous_invFun := (LinearMap.mkContinuous
    ({ toFun := ofOriginal, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      V →ₗ[ℝ] OpOrbitRenorm T r C hr hC hbd) C
    fun x ↦ by
      change opOrbitNormVal T r x ≤ C * ‖x‖
      exact opOrbitNormVal_le T hbd x).continuous

@[simp] theorem toOriginal_apply (x : OpOrbitRenorm T r C hr hC hbd) :
    (toOriginal (T := T) (r := r) (C := C) (hr := hr) (hC := hC) (hbd := hbd)) x = val x := rfl

@[simp] theorem toOriginal_symm_apply (x : V) :
    (toOriginal (T := T) (r := r) (C := C) (hr := hr) (hC := hC) (hbd := hbd)).symm x =
      ofOriginal x := rfl

instance instFiniteDimensional [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (OpOrbitRenorm T r C hr hC hbd) :=
  (toOriginal (T := T) (r := r) (C := C) (hr := hr) (hC := hC)
    (hbd := hbd)).symm.toLinearEquiv.finiteDimensional

/-- Conjugated operator on `OpOrbitRenorm` whose operator norm is at most `r⁻¹`. -/
noncomputable def conjCLM (S : V →L[ℝ] V) (hS : ∀ v : V, opOrbitNormVal T r (S v) ≤
    r⁻¹ * opOrbitNormVal T r v) :
    OpOrbitRenorm T r C hr hC hbd →L[ℝ] OpOrbitRenorm T r C hr hC hbd :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ofOriginal (S (val x))
      map_add' := fun x y ↦ by
        change ofOriginal (S (val x + val y)) = ofOriginal (S (val x) + S (val y))
        rw [map_add]
      map_smul' := fun c x ↦ by
        change ofOriginal (S (c • val x)) = ofOriginal (c • S (val x))
        rw [map_smul] }
    r⁻¹
    fun x ↦ by
      change opOrbitNormVal T r (S (val x)) ≤ r⁻¹ * opOrbitNormVal T r (val x)
      exact hS (val x)

@[simp] theorem conjCLM_apply (S : V →L[ℝ] V) (hS : ∀ v : V, opOrbitNormVal T r (S v) ≤
    r⁻¹ * opOrbitNormVal T r v) (x : OpOrbitRenorm T r C hr hC hbd) :
    conjCLM (T := T) (r := r) (C := C) (hr := hr) (hC := hC) (hbd := hbd) S hS x =
      ofOriginal (S (val x)) := rfl

theorem norm_conjCLM_le (S : V →L[ℝ] V) (hS : ∀ v : V, opOrbitNormVal T r (S v) ≤
    r⁻¹ * opOrbitNormVal T r v) :
    ‖conjCLM (T := T) (r := r) (C := C) (hr := hr) (hC := hC) (hbd := hbd) S hS‖ ≤ r⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 hr.le) _

end OpOrbitRenorm

/-! ### 3. Unit-Circle Spectral Splitting and Adapted Norms -/

section UnitCircleSplittingProof

private lemma aeval_complexify_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) {p : ℝ[X]} (hp : aeval B p = 0) :
    aeval B.complexify (p.map (algebraMap ℝ ℂ)) = 0 := by
  rw [aeval_map_algebraMap, ← ContinuousLinearMap.complexifyAlgHom_apply, aeval_algHom_apply, hp,
    map_zero]

private lemma exists_pow_bound_of_spectrum_lt {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : V →L[ℝ] V) {p : ℝ[X]}
    (hp : aeval B p = 0) {R : ℝ} (hR : R < 1)
    (hroots : ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ v : V, ‖(B ^ n) v‖ ≤ C * ‖v‖ := by
  rcases subsingleton_or_nontrivial V with _ | ⟨⟨v₀, v₁, hvne⟩⟩
  · refine ⟨1, one_pos, fun n v ↦ ?_⟩
    rw [Subsingleton.elim v 0, map_zero, norm_zero, mul_zero]
  have hV_nt : Nontrivial V := ⟨⟨v₀, v₁, hvne⟩⟩
  have hC_nt : Nontrivial (TauCeti.Complexification V) := by
    let e := (TauCeti.Complexification.equivProd V).symm
    refine ⟨⟨e (v₀, 0), e (v₁, 0), fun h ↦ hvne ?_⟩⟩
    exact congrArg Prod.fst (e.injective h)
  let instNT_op : Nontrivial (TauCeti.Complexification V →L[ℂ] TauCeti.Complexification V) :=
    ⟨⟨1, 0, fun h ↦ by
      obtain ⟨w, hw⟩ := exists_ne (0 : TauCeti.Complexification V)
      exact hw (by simpa using DFunLike.congr_fun h w)⟩⟩
  have hcomp : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hfinR : FiniteDimensional ℝ (TauCeti.Complexification V) :=
    (TauCeti.Complexification.equivProd V).symm.toLinearEquiv.finiteDimensional
  have hfinC : FiniteDimensional ℂ (TauCeti.Complexification V) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let instNA : NormedAlgebra ℚ (TauCeti.Complexification V →L[ℂ] TauCeti.Complexification V) :=
    .restrictScalars ℚ ℂ _
  have hspec : ∀ z ∈ spectrum ℂ B.complexify, ‖z‖ₑ < (1 : ℝ≥0) := by
    intro z hz
    have hzp : aeval z p = 0 := by
      have hsub := spectrum.subset_polynomial_aeval B.complexify (p.map (algebraMap ℝ ℂ))
        ⟨z, hz, rfl⟩
      rw [aeval_complexify_eq_zero B hp, spectrum.zero_eq, Set.mem_singleton_iff] at hsub
      change eval z (p.map (algebraMap ℝ ℂ)) = 0 at hsub
      rw [eval_map, ← Polynomial.aeval_def] at hsub
      exact hsub
    exact ENNReal.coe_lt_coe.mpr <| show ‖z‖₊ < 1 from (hroots z hzp).trans_lt hR
  have hρ := spectrum.spectralRadius_lt_of_forall_lt _ hspec
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_one, ENNReal.ofReal_lt_one] at hρ
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hρ
  simp only [one_pow, mul_one] at hC
  refine ⟨C, hC0, fun n v ↦ ?_⟩
  have hpow : ‖B ^ n‖ = ‖B.complexify ^ n‖ := by
    rw [← ContinuousLinearMap.norm_complexify (B ^ n)]
    congr 1
    rw [← ContinuousLinearMap.complexifyAlgHom_apply, map_pow,
      ContinuousLinearMap.complexifyAlgHom_apply]
  calc ‖(B ^ n) v‖ ≤ ‖B ^ n‖ * ‖v‖ := (B ^ n).le_opNorm v
    _ = ‖B.complexify ^ n‖ * ‖v‖ := by rw [hpow]
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg v)

private lemma aeval_symm_reverse_eq_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V ≃L[ℝ] V) {p : ℝ[X]} (hp : aeval (A : V →L[ℝ] V) p = 0) :
    aeval (A.symm : V →L[ℝ] V) p.reverse = 0 := by
  let S : V →L[ℝ] V := (A.symm : V →L[ℝ] V)
  let T : V →L[ℝ] V := (A : V →L[ℝ] V)
  have hST : S * T = 1 := ContinuousLinearMap.ext fun v ↦ by
    change A.symm (A v) = v; exact A.symm_apply_apply v
  have hmul : S ^ p.natDegree * aeval T p = aeval S p.reverse := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum]
    have hdeg_le : p.reverse.natDegree ≤ p.natDegree := p.reverse_natDegree_le
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) ?_]
    · rw [← Finset.sum_range_reflect (fun i ↦ S ^ p.natDegree * (p.coeff i • T ^ i))
        (p.natDegree + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hidx : p.natDegree + 1 - 1 - i = p.natDegree - i := by omega
      simp only [hidx]
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      have hcomm : S ^ p.natDegree * ((p.coeff (p.natDegree - i) • (1 : V →L[ℝ] V)) *
          T ^ (p.natDegree - i)) =
          (p.coeff (p.natDegree - i) • (1 : V →L[ℝ] V)) *
            (S ^ p.natDegree * T ^ (p.natDegree - i)) := by
        simp only [smul_mul_assoc, mul_smul_comm, one_mul]
      rw [hcomm, p.coeff_reverse i, revAt_le hi']
      congr 1
      have hpow_sub : S ^ p.natDegree = S ^ i * S ^ (p.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi']
      calc S ^ p.natDegree * T ^ (p.natDegree - i)
          = S ^ i * (S ^ (p.natDegree - i) * T ^ (p.natDegree - i)) := by
            rw [hpow_sub, mul_assoc]
        _ = S ^ i * 1 := by
            congr 1
            induction (p.natDegree - i) with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc S T, hST, one_mul, ih]
        _ = S ^ i := mul_one _
    · intro i _ hi
      have hlt : p.reverse.natDegree < i := by
        rw [Finset.mem_range, not_lt] at hi; exact hi
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  rw [← hmul, hp, mul_zero]

private lemma norm_inv_le_of_aeval_reverse_eq_zero {p : ℝ[X]} (hp : p ≠ 0) {β_min : ℝ}
    (hβ : 0 < β_min) (hroots : ∀ z : ℂ, aeval z p = 0 → β_min ≤ ‖z‖)
    {z : ℂ} (hz : aeval z p.reverse = 0) : ‖z‖ ≤ β_min⁻¹ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hc : aeval (0 : ℂ) p.reverse = (p.reverse.coeff 0 : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rw [hc, p.coeff_zero_reverse] at hz
    exact hp (Polynomial.leadingCoeff_eq_zero.mp (by exact_mod_cast hz))
  have hinv_z : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have hrev := Polynomial.eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ p
  have hinv_eq : (⅟(z⁻¹) : ℂ) = z := by simp [invOf_eq_inv]
  have hz_eval : aeval z⁻¹ p = 0 := by
    rw [Polynomial.aeval_def, ← hrev, hinv_eq]
    have h0 : eval₂ (algebraMap ℝ ℂ) z p.reverse = 0 := hz
    rw [h0, zero_mul]
  have hβ_inv : β_min ≤ ‖z⁻¹‖ := hroots z⁻¹ hz_eval
  rw [norm_inv] at hβ_inv
  exact (le_inv_comm₀ hβ (norm_pos_iff.mpr hz0)).mp hβ_inv

end UnitCircleSplittingProof

/-! ### 4. Unit-Circle Spectral Splitting Structure and Existence -/

/-- Invariant center-stable / unstable decomposition of `A : E →L[ℝ] E` across the unit circle,
equipped with adapted norms on `Ecs` and `Eu` such that `1 < ρ < β`, `‖Acs‖ ≤ ρ`, and
`‖Au.symm‖ ≤ β⁻¹`. -/
structure UnitCircleSplitting {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (ρ β : ℝ) where
  /-- Center-stable subspace equipped with an adapted norm. -/
  Ecs : Type u
  [normedAddCommGroupEcs : NormedAddCommGroup Ecs]
  [normedSpaceEcs : NormedSpace ℝ Ecs]
  [finiteDimensionalEcs : FiniteDimensional ℝ Ecs]
  /-- Unstable subspace equipped with an adapted norm. -/
  Eu : Type u
  [normedAddCommGroupEu : NormedAddCommGroup Eu]
  [normedSpaceEu : NormedSpace ℝ Eu]
  [finiteDimensionalEu : FiniteDimensional ℝ Eu]
  /-- Topological linear isomorphism `(Ecs × Eu) ≃L[ℝ] E`. -/
  equiv : (Ecs × Eu) ≃L[ℝ] E
  /-- Center-stable restriction `Acs : Ecs →L[ℝ] Ecs`. -/
  Acs : Ecs →L[ℝ] Ecs
  /-- Invertible unstable restriction `Au : Eu ≃L[ℝ] Eu`. -/
  Au : Eu ≃L[ℝ] Eu
  /-- Lower bound `1 < ρ`. -/
  one_lt_rho : 1 < ρ
  /-- Spectral gap `ρ < β`. -/
  rho_lt_beta : ρ < β
  /-- Adapted center-stable operator norm bound `‖Acs‖ ≤ ρ`. -/
  norm_Acs_le : ‖Acs‖ ≤ ρ
  /-- Adapted unstable inverse contraction bound `‖Au.symm‖ ≤ β⁻¹`. -/
  norm_Au_symm_le : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹
  /-- Conjugation law `A (equiv (x, y)) = equiv (Acs x, Au y)`. -/
  conj_apply : ∀ x : Ecs, ∀ y : Eu, A (equiv (x, y)) = equiv (Acs x, Au y)

attribute [instance] UnitCircleSplitting.normedAddCommGroupEcs
  UnitCircleSplitting.normedSpaceEcs UnitCircleSplitting.finiteDimensionalEcs
  UnitCircleSplitting.normedAddCommGroupEu UnitCircleSplitting.normedSpaceEu
  UnitCircleSplitting.finiteDimensionalEu

namespace UnitCircleSplitting

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E} {ρ β : ℝ}

/-- Conjugated action `equiv.symm (A (equiv (x, y))) = (Acs x, Au y)`. -/
@[simp]
theorem equiv_symm_apply_map (S : UnitCircleSplitting A ρ β) (x : S.Ecs) (y : S.Eu) :
    S.equiv.symm (A (S.equiv (x, y))) = (S.Acs x, S.Au y) := by
  rw [S.conj_apply, S.equiv.symm_apply_apply]

/-- Unstable inverse expansion lower bound `β * ‖y‖ ≤ ‖S.Au y‖`. -/
theorem beta_mul_norm_le_norm_Au (S : UnitCircleSplitting A ρ β) (y : S.Eu) :
    β * ‖y‖ ≤ ‖S.Au y‖ := by
  have hβ : 0 < β := by linarith [S.one_lt_rho, S.rho_lt_beta]
  have hle : ‖y‖ ≤ β⁻¹ * ‖S.Au y‖ := by
    calc ‖y‖ = ‖S.Au.symm (S.Au y)‖ := by rw [S.Au.symm_apply_apply]
      _ ≤ ‖(S.Au.symm : S.Eu →L[ℝ] S.Eu)‖ * ‖S.Au y‖ := S.Au.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ β⁻¹ * ‖S.Au y‖ := mul_le_mul_of_nonneg_right S.norm_Au_symm_le (norm_nonneg _)
  calc β * ‖y‖ ≤ β * (β⁻¹ * ‖S.Au y‖) := mul_le_mul_of_nonneg_left hle hβ.le
    _ = ‖S.Au y‖ := by rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]

/-- Positive constants `1 < β`. -/
theorem one_lt_beta (S : UnitCircleSplitting A ρ β) : 1 < β :=
  S.one_lt_rho.trans S.rho_lt_beta

end UnitCircleSplitting

private lemma aeval_sub_eq_zero_of_dvd {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {W : Submodule ℝ E} (_hW : ∀ v ∈ W, A v ∈ W)
    (B : W →L[ℝ] W) (hBW : ∀ w : W, (B w : E) = A w) :
    ∀ q : ℝ[X], ∀ w : W, (aeval B q w : E) = aeval A q (w : E) := by
  intro q
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro w
    simp only [map_add, add_apply, Submodule.coe_add, hp w, hq w]
  | monomial n a =>
    intro w
    have hpow : ∀ k : ℕ, ∀ u : W, ((B ^ k) u : E) = (A ^ k) (u : E) := by
      intro k
      induction k with
      | zero => intro u; rfl
      | succ k ih =>
        intro u
        rw [pow_succ', pow_succ']
        change (B ((B ^ k) u) : E) = A ((A ^ k) u)
        rw [hBW, ih u]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    change ((a • (1 : W →L[ℝ] W)) ((B ^ n) w) : E) =
      (a • (1 : E →L[ℝ] E)) ((A ^ n) (w : E))
    simp only [smul_apply, one_apply_eq_self, Submodule.coe_smul, hpow n w]

/-- **Existence of unit-circle spectral splitting and adapted norms** on any finite-dimensional
real normed space `E` for any bounded linear operator `A : E →L[ℝ] E`, with `Nontrivial Eu`
whenever `minpoly ℝ A` has a complex root of modulus strictly greater than `1`. -/
theorem exists_unitCircleSplitting {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    ∃ ρ β : ℝ, ∃ S : UnitCircleSplitting A ρ β,
      ((∃ ζ : ℂ, aeval ζ (minpoly ℝ A) = 0 ∧ 1 < ‖ζ‖) → Nontrivial S.Eu) := by
  classical
  let p := minpoly ℝ A
  have hp0 : p ≠ 0 := minpoly.ne_zero_of_finite (A := ℝ) A
  have hAp : aeval A p = 0 := minpoly.aeval ℝ A
  obtain ⟨p_cs, p_u, e_cs, e_u, β_min, hβ_min, hmul, hbez, hXcop, hcs_roots, hu_roots⟩ :=
    Polynomial.exists_unitCircle_bezout hp0
  let P_cs : E →L[ℝ] E := aeval A (e_u * p_u)
  let P_u : E →L[ℝ] E := aeval A (e_cs * p_cs)
  have hPsum : P_cs + P_u = 1 := by
    change aeval A (e_u * p_u) + aeval A (e_cs * p_cs) = 1
    rw [← map_add, add_comm, hbez, map_one]
  have hPcs_u : P_cs * P_u = 0 := by
    change aeval A (e_u * p_u) * aeval A (e_cs * p_cs) = 0
    rw [← map_mul, show e_u * p_u * (e_cs * p_cs) = (e_u * e_cs) * (p_cs * p_u) by ring,
      hmul, map_mul, hAp, mul_zero]
  have hPu_cs : P_u * P_cs = 0 := by
    change aeval A (e_cs * p_cs) * aeval A (e_u * p_u) = 0
    rw [← map_mul, show e_cs * p_cs * (e_u * p_u) = (e_cs * e_u) * (p_cs * p_u) by ring,
      hmul, map_mul, hAp, mul_zero]
  have hPcs_idem : P_cs * P_cs = P_cs := by
    calc P_cs * P_cs = P_cs * (1 - P_u) := by rw [← hPsum, add_sub_cancel_right]
      _ = P_cs - P_cs * P_u := mul_sub _ _ _
      _ = P_cs := by rw [hPcs_u, sub_zero]
  let W_cs : Submodule ℝ E := LinearMap.range (P_cs : E →ₗ[ℝ] E)
  let W_u : Submodule ℝ E := LinearMap.range (P_u : E →ₗ[ℝ] E)
  have hcompl : IsCompl W_cs W_u := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have hx' : P_cs x = v := hx
        have hy' : P_u y = v := hy
        calc v = P_cs x := hx'.symm
          _ = (P_cs * P_cs) x := (DFunLike.congr_fun hPcs_idem x).symm
          _ = P_cs (P_cs x) := rfl
          _ = P_cs v := by rw [hx']
          _ = P_cs (P_u y) := by rw [← hy']
          _ = (P_cs * P_u) y := rfl
          _ = 0 := by rw [hPcs_u]; rfl
      · rintro rfl; exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = P_cs v + P_u v := by
        simpa using (DFunLike.congr_fun hPsum v).symm
      rw [hv]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hcomm_cs : Commute A P_cs := by
    simpa only [aeval_X] using (Commute.all (X : ℝ[X]) (e_u * p_u)).map (aeval A)
  have hcomm_u : Commute A P_u := by
    simpa only [aeval_X] using (Commute.all (X : ℝ[X]) (e_cs * p_cs)).map (aeval A)
  have hWcs_inv : ∀ v ∈ W_cs, A v ∈ W_cs := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A x, (DFunLike.congr_fun hcomm_cs.eq x).symm⟩
  have hWu_inv : ∀ v ∈ W_u, A v ∈ W_u := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A x, (DFunLike.congr_fun hcomm_u.eq x).symm⟩
  let eW : (W_cs × W_u) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl W_cs W_u hcompl).toContinuousLinearEquiv
  let B_cs : W_cs →L[ℝ] W_cs :=
    ((A : E →ₗ[ℝ] E).restrict hWcs_inv).toContinuousLinearMap
  let B_u : W_u →L[ℝ] W_u :=
    ((A : E →ₗ[ℝ] E).restrict hWu_inv).toContinuousLinearMap
  have hBcs_val (w : W_cs) : (B_cs w : E) = A w := rfl
  have hBu_val (w : W_u) : (B_u w : E) = A w := rfl
  have hBcs_ann : aeval B_cs p_cs = 0 := by
    ext1 w
    apply Subtype.coe_injective
    obtain ⟨x, hx⟩ := w.property
    have hx' : P_cs x = (w : E) := hx
    have h1 : ((aeval B_cs p_cs w : W_cs) : E) = 0 := by
      rw [aeval_sub_eq_zero_of_dvd A hWcs_inv B_cs hBcs_val p_cs w, ← hx']
      change aeval A p_cs (aeval A (e_u * p_u) x) = 0
      rw [← mul_apply_eq_comp, ← map_mul,
        show p_cs * (e_u * p_u) = e_u * (p_cs * p_u) by ring, hmul, map_mul, hAp, mul_zero,
        zero_apply]
    simpa only [zero_apply, Submodule.coe_zero] using h1
  have hBu_ann : aeval B_u p_u = 0 := by
    ext1 w
    apply Subtype.coe_injective
    obtain ⟨x, hx⟩ := w.property
    have hx' : P_u x = (w : E) := hx
    have h1 : ((aeval B_u p_u w : W_u) : E) = 0 := by
      rw [aeval_sub_eq_zero_of_dvd A hWu_inv B_u hBu_val p_u w, ← hx']
      change aeval A p_u (aeval A (e_cs * p_cs) x) = 0
      rw [← mul_apply_eq_comp, ← map_mul,
        show p_u * (e_cs * p_cs) = e_cs * (p_cs * p_u) by ring, hmul, map_mul, hAp, mul_zero,
        zero_apply]
    simpa only [zero_apply, Submodule.coe_zero] using h1
  obtain ⟨a_inv, b_inv, hbez_u⟩ := hXcop
  let S_inv : W_u →L[ℝ] W_u := aeval B_u a_inv
  have hSB : S_inv * B_u = 1 := by
    calc S_inv * B_u = aeval B_u (a_inv * (X : ℝ[X])) := by rw [map_mul, aeval_X]
      _ = aeval B_u (1 - b_inv * p_u) := by rw [eq_sub_of_add_eq hbez_u]
      _ = 1 := by rw [map_sub, map_one, map_mul, hBu_ann, mul_zero, sub_zero]
  have hBS : B_u * S_inv = 1 := by
    calc B_u * S_inv = aeval B_u ((X : ℝ[X]) * a_inv) := by rw [map_mul, aeval_X]
      _ = aeval B_u (1 - b_inv * p_u) := by rw [mul_comm, eq_sub_of_add_eq hbez_u]
      _ = 1 := by rw [map_sub, map_one, map_mul, hBu_ann, mul_zero, sub_zero]
  let eBu : W_u ≃L[ℝ] W_u :=
    { toFun := B_u
      invFun := S_inv
      left_inv := fun w ↦ by
        change (S_inv * B_u) w = w; rw [hSB]; rfl
      right_inv := fun w ↦ by
        change (B_u * S_inv) w = w; rw [hBS]; rfl
      map_add' := map_add B_u
      map_smul' := map_smul B_u
      continuous_toFun := B_u.continuous
      continuous_invFun := S_inv.continuous }
  have hS_ann : aeval (eBu.symm : W_u →L[ℝ] W_u) p_u.reverse = 0 :=
    aeval_symm_reverse_eq_zero eBu hBu_ann
  let β : ℝ := (1 + β_min) / 2
  let ρ : ℝ := (1 + β) / 2
  have h1_lt_ρ : 1 < ρ := by dsimp only [ρ, β]; linarith
  have hρ_lt_β : ρ < β := by dsimp only [ρ, β]; linarith
  have hβ_lt_min : β < β_min := by dsimp only [β]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hβ_pos : 0 < β := by linarith
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.2 hρ_pos
  have hTcs_ann : aeval (ρ⁻¹ • B_cs) (p_cs.comp (C ρ * X)) = 0 := by
    rw [aeval_comp]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    exact hBcs_ann
  obtain ⟨C_cs, hCcs_pos, hbd_cs'⟩ :=
    exists_pow_bound_of_spectrum_lt (ρ⁻¹ • B_cs) hTcs_ann (inv_lt_one_of_one_lt₀ h1_lt_ρ)
      fun z hz ↦ by
        rw [aeval_comp, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
        have h1 := hcs_roots ((ρ : ℂ) * z) hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at h1
        exact le_inv_mul_iff₀ hρ_pos |>.2 h1 |>.trans_eq (by rw [mul_one])
  have hbd_cs : ∀ n : ℕ, ∀ v : W_cs, (ρ⁻¹) ^ n * ‖(B_cs ^ n) v‖ ≤ C_cs * ‖v‖ := fun n v ↦ by
    have hpow : ((ρ⁻¹ • B_cs) ^ n) v = (ρ⁻¹) ^ n • (B_cs ^ n) v := by
      rw [smul_pow, smul_apply]
    simpa [hpow, norm_smul, Real.norm_of_nonneg hρ_inv_pos.le, abs_of_pos hρ_pos] using hbd_cs' n v
  have hTu_ann : aeval (β • S_inv) (p_u.reverse.comp (C β⁻¹ * X)) = 0 := by
    rw [aeval_comp]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
    exact hS_ann
  have hpu0 : p_u ≠ 0 := by rintro rfl; rw [mul_zero] at hmul; exact hp0 hmul.symm
  obtain ⟨C_u, hCu_pos, hbd_u'⟩ :=
    exists_pow_bound_of_spectrum_lt (β • S_inv) hTu_ann (R := β * β_min⁻¹)
      (by
        rw [← div_eq_mul_inv, div_lt_one (by linarith)]
        exact hβ_lt_min)
      fun z hz ↦ by
        rw [aeval_comp, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hz
        have h1 := norm_inv_le_of_aeval_reverse_eq_zero hpu0 (by linarith) hu_roots hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hβ_pos.le)] at h1
        calc ‖z‖ = β * (β⁻¹ * ‖z‖) := by rw [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
          _ ≤ β * β_min⁻¹ := mul_le_mul_of_nonneg_left h1 hβ_pos.le
  have hbd_u : ∀ n : ℕ, ∀ v : W_u, β ^ n * ‖(S_inv ^ n) v‖ ≤ C_u * ‖v‖ := fun n v ↦ by
    have hpow : ((β • S_inv) ^ n) v = β ^ n • (S_inv ^ n) v := by
      rw [smul_pow, smul_apply]
    simpa [hpow, norm_smul, Real.norm_of_nonneg hβ_pos.le] using hbd_u' n v
  let Ecs := OpOrbitRenorm B_cs ρ⁻¹ C_cs hρ_inv_pos hCcs_pos.le hbd_cs
  let Eu := OpOrbitRenorm S_inv β C_u hβ_pos hCu_pos.le hbd_u
  let e_cs_orig : Ecs ≃L[ℝ] W_cs := OpOrbitRenorm.toOriginal
  let e_u_orig : Eu ≃L[ℝ] W_u := OpOrbitRenorm.toOriginal
  let Acs : Ecs →L[ℝ] Ecs := OpOrbitRenorm.conjCLM B_cs
    (fun v ↦ opOrbitNormVal_apply_le B_cs hρ_inv_pos hbd_cs v)
  let Au_inv : Eu →L[ℝ] Eu := OpOrbitRenorm.conjCLM S_inv
    (fun v ↦ opOrbitNormVal_apply_le S_inv hβ_pos hbd_u v)
  let Au : Eu ≃L[ℝ] Eu := (e_u_orig.trans eBu).trans e_u_orig.symm
  have hAcs_le : ‖Acs‖ ≤ ρ := by
    have h := OpOrbitRenorm.norm_conjCLM_le (T := B_cs) (r := ρ⁻¹) (C := C_cs)
      (hr := hρ_inv_pos) (hC := hCcs_pos.le) (hbd := hbd_cs) B_cs
      (fun v ↦ opOrbitNormVal_apply_le B_cs hρ_inv_pos hbd_cs v)
    simpa [inv_inv] using h
  have hAu_inv_eq : (Au.symm : Eu →L[ℝ] Eu) = Au_inv := by
    ext y
    have heBu_symm (w : W_u) : eBu.symm w = S_inv w := rfl
    change e_u_orig.symm (eBu.symm (e_u_orig y)) = Au_inv y
    rw [heBu_symm, OpOrbitRenorm.toOriginal_symm_apply, OpOrbitRenorm.toOriginal_apply,
      OpOrbitRenorm.conjCLM_apply]
  have hAu_symm_le : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹ := by
    rw [hAu_inv_eq]
    exact OpOrbitRenorm.norm_conjCLM_le S_inv
      (fun v ↦ opOrbitNormVal_apply_le S_inv hβ_pos hbd_u v)
  have heW (u : W_cs) (v : W_u) : eW (u, v) = (u : E) + (v : E) :=
    Submodule.coe_prodEquivOfIsCompl' W_cs W_u hcompl (u, v)
  let S : UnitCircleSplitting A ρ β :=
    { Ecs := Ecs
      Eu := Eu
      equiv := (e_cs_orig.prodCongr e_u_orig).trans eW
      Acs := Acs
      Au := Au
      one_lt_rho := h1_lt_ρ
      rho_lt_beta := hρ_lt_β
      norm_Acs_le := hAcs_le
      norm_Au_symm_le := hAu_symm_le
      conj_apply := fun x y ↦ by
        change A (eW (e_cs_orig x, e_u_orig y)) =
          eW (e_cs_orig (Acs x), e_u_orig (e_u_orig.symm (eBu (e_u_orig y))))
        have hecs : e_cs_orig (Acs x) = B_cs (e_cs_orig x) := rfl
        have hebu : eBu (e_u_orig y) = B_u (e_u_orig y) := rfl
        rw [e_u_orig.apply_symm_apply, heW, heW, map_add, hecs, hebu, hBcs_val, hBu_val] }
  refine ⟨ρ, β, S, fun ⟨ζ, hζp, hζ_gt⟩ ↦ ?_⟩
  by_contra hnot
  have hsub_Eu : Subsingleton S.Eu := not_nontrivial_iff_subsingleton.mp hnot
  have hsub_Wu : Subsingleton W_u := e_u_orig.symm.injective.subsingleton
  have hPu0 : P_u = 0 := by
    ext v
    have hmem : P_u v ∈ W_u := ⟨v, rfl⟩
    have hz : (⟨P_u v, hmem⟩ : W_u) = 0 := Subsingleton.elim _ 0
    exact congrArg Subtype.val hz
  have hPcs1 : P_cs = 1 := by
    rw [← hPsum, hPu0, add_zero]
  have hApcs0 : aeval A p_cs = 0 := by
    ext v
    have hv : P_cs v = v := by rw [hPcs1]; rfl
    calc aeval A p_cs v = aeval A p_cs (P_cs v) := by rw [hv]
      _ = (aeval A p_cs * P_cs) v := rfl
      _ = aeval A (p_cs * (e_u * p_u)) v := by rw [← map_mul]
      _ = (aeval A e_u * aeval A p) v := by
        rw [← map_mul, show p_cs * (e_u * p_u) = e_u * (p_cs * p_u) by ring, hmul]
      _ = 0 := by rw [hAp, mul_zero, zero_apply]
  have hdvd : p ∣ p_cs := minpoly.dvd ℝ A hApcs0
  have hunit_pu : IsUnit p_u := by
    obtain ⟨k, hk⟩ := hdvd
    have hmul_k : p_cs * (p_u * k) = p_cs * 1 := by
      calc p_cs * (p_u * k) = (p_cs * p_u) * k := (mul_assoc _ _ _).symm
        _ = p * k := by rw [hmul]
        _ = p_cs := hk.symm
        _ = p_cs * 1 := (mul_one _).symm
    have hpcs0 : p_cs ≠ 0 := by rintro rfl; rw [zero_mul] at hmul; exact hp0 hmul.symm
    exact isUnit_iff_exists_inv.mpr ⟨k, mul_left_cancel₀ hpcs0 hmul_k⟩
  have hζ_pu : aeval ζ p_u = 0 := by
    change aeval ζ p = 0 at hζp
    rw [← hmul, map_mul] at hζp
    refine (mul_eq_zero.mp hζp).resolve_left fun hzcs ↦ ?_
    exact (hcs_roots ζ hzcs).not_gt hζ_gt
  exact (hunit_pu.map (aeval ζ)).ne_zero hζ_pu

/-- If `A : E →L[ℝ] E` has a real eigenvector with eigenvalue `|μ| > 1`, then
`exists_unitCircleSplitting` produces a splitting with `Nontrivial S.Eu`. -/
theorem exists_unitCircleSplitting_of_real_eigenvector {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) {v : E} (hv : v ≠ 0) {μ : ℝ}
    (hAv : A v = μ • v) (hμ : 1 < |μ|) :
    ∃ ρ β : ℝ, ∃ S : UnitCircleSplitting A ρ β, Nontrivial S.Eu := by
  obtain ⟨ρ, β, S, hnt⟩ := exists_unitCircleSplitting A
  refine ⟨ρ, β, S, hnt ⟨(μ : ℂ), ?_, ?_⟩⟩
  · have hpow : ∀ n : ℕ, (A ^ n) v = μ ^ n • v := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hAv, smul_smul, mul_comm, ← pow_succ']
    have haeval : aeval A (minpoly ℝ A) v = (aeval μ (minpoly ℝ A)) • v := by
      rw [aeval_eq_sum_range, aeval_eq_sum_range]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hpow, smul_smul,
        ← Finset.sum_smul]
      rfl
    rw [minpoly.aeval ℝ A, zero_apply] at haeval
    have hμ0 : aeval μ (minpoly ℝ A) = 0 := (smul_eq_zero.mp haeval.symm).resolve_right hv
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hμ0, map_zero]
  · simpa [Complex.norm_real] using hμ

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- **Positive nontrivial witness**: on any nontrivial finite-dimensional real normed space `F`,
`2 • id` admits a unit-circle splitting with `Nontrivial S.Eu`. -/
theorem exists_nontrivial_unitCircleSplitting_two_smul (F : Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] :
    ∃ ρ β : ℝ, ∃ S : UnitCircleSplitting ((2 : ℝ) • ContinuousLinearMap.id ℝ F) ρ β,
      Nontrivial S.Eu := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  exact exists_unitCircleSplitting_of_real_eigenvector ((2 : ℝ) • ContinuousLinearMap.id ℝ F) hv
    (μ := 2) (by simp) (by norm_num)

/-- **Unit-circle sharpness witness**: for the identity operator `ContinuousLinearMap.id ℝ F`,
every unit-circle splitting `S` must have a trivial unstable block `Subsingleton S.Eu` (showing
that eigenvalues of modulus `1` cannot enter `Eu`). -/
theorem subsingleton_unitCircleSplitting_id_eu {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ β : ℝ} (S : UnitCircleSplitting (ContinuousLinearMap.id ℝ F) ρ β) :
    Subsingleton S.Eu := by
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  suffices h0 : ∀ y : S.Eu, y = 0 by rw [h0 y₁, h0 y₂]
  intro y
  have hAu : S.Au y = y := by
    have hconj := S.conj_apply 0 y
    simp only [ContinuousLinearMap.id_apply, map_zero] at hconj
    have hpair := S.equiv.injective hconj
    exact congrArg Prod.snd hpair |>.symm
  have hle : β * ‖y‖ ≤ ‖y‖ := by
    have h1 := S.beta_mul_norm_le_norm_Au y
    rwa [hAu] at h1
  have hβ : 1 < β := S.one_lt_beta
  have hnorm0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
  exact norm_eq_zero.mp hnorm0

end Dynamics
