module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Group.CompatibleNorm

/-!
# Discrete Hyperbolic Splittings, Mather Adapted Norms, and Linear Green's Operators

This module develops discrete exponential dichotomies, Mather's adapted norm renormalization, and
the two-sided discrete hyperbolic Green's operator for continuous linear automorphisms on real
seminormed, normed, and Banach spaces: permanence under inversion, products, and linear-isometry
conjugation, bounded-orbit characterizations and uniqueness of stable/unstable splittings,
one-step dichotomy construction, finite-window separation, metric two-sided expansivity,
adapted-norm uniformity equivalence, strict one-step contraction, bounded bi-infinite difference
inversion on `ℤ →ᵇ E` with operator-norm bound `C * (1 + lam) / (1 - lam)` and Mather-norm bound
`(1 - ρ)⁻¹`, invertibility of `I - T`, and `[Nontrivial]` separation witnesses.

## Main declarations
- `Dynamics.HasDiscreteDichotomyWith`, `Dynamics.HasDiscreteDichotomy`: discrete exponential
  dichotomy predicates, inversion, product, and conjugation permanence, and one-step construction.
- `Dynamics.HasDiscreteDichotomyWith.mem_range_proj_iff_isBounded_forwardOrbit`,
  `Dynamics.HasDiscreteDichotomyWith.mem_ker_proj_iff_isBounded_backwardOrbit`,
  `Dynamics.HasDiscreteDichotomyWith.eq_zero_of_isBounded_twoSidedOrbit`,
  `Dynamics.HasDiscreteDichotomyWith.proj_eq`,
  `Dynamics.HasDiscreteDichotomyWith.norm_sub_le_of_finiteWindow`,
  `Dynamics.HasDiscreteDichotomyWith.eq_of_bounded_disp_semiconj`,
  `Dynamics.HasDiscreteDichotomy.exists_lt_dist_zpow`: bounded-orbit criteria, uniqueness,
  finite-window separation, and expansivity.
- `Dynamics.matherAdaptedNorm`, `Dynamics.matherAddGroupNorm`,
  `Dynamics.uniformity_eq_matherAddGroupNorm`, `Dynamics.matherAdaptedNorm_apply_proj_le`: Mather's
  adapted norm, uniformity equivalence, and strict one-step contraction.
- `Dynamics.discreteDiffCLM`, `Dynamics.discreteGreenSeq`, `Dynamics.discreteGreenCLM`,
  `Dynamics.discreteGreenCLE`, `Dynamics.idSubCLE`,
  `Dynamics.matherAdaptedNorm_discreteGreenCLM_le`: Green's operator on `ℤ →ᵇ E` and `(I - T)⁻¹`.
- `Dynamics.hyperbolicScaleCLE`, `Dynamics.hasDiscreteDichotomyWith_hyperbolicScaleCLE`,
  `Dynamics.not_hasDiscreteDichotomy_refl`, `Dynamics.not_hasDiscreteDichotomyWith_refl`,
  `Dynamics.exists_nontrivial_not_hasDiscreteDichotomyWith`: `[Nontrivial]` positive and negative
  witnesses.

## References

* Bastien Dubail, Laurent Massoulié, *Accelerating Abelian Random Walks with Hyperbolic
  Dynamics*, arXiv:2106.10079 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BoundedContinuousFunction NNReal Topology Uniformity

namespace Dynamics

section CLEIterateHelpers
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma cle_one_apply (v : E) : (1 : E ≃L[ℝ] E) v = v := rfl

private lemma cle_mul_apply (T S : E ≃L[ℝ] E) (v : E) : (T * S) v = T (S v) := rfl

private lemma cle_pow_zero_apply (T : E ≃L[ℝ] E) (v : E) : (T ^ (0 : ℕ)) v = v := rfl

private lemma cle_pow_succ_apply (T : E ≃L[ℝ] E) (n : ℕ) (v : E) :
    (T ^ (n + 1)) v = T ((T ^ n) v) := by rw [pow_succ', cle_mul_apply]

private lemma cle_pow_succ_apply' (T : E ≃L[ℝ] E) (n : ℕ) (v : E) :
    (T ^ (n + 1)) v = (T ^ n) (T v) := by rw [pow_succ, cle_mul_apply]

private lemma cle_pow_toCLM (T : E ≃L[ℝ] E) (n : ℕ) :
    ((T ^ n : E ≃L[ℝ] E) : E →L[ℝ] E) = (T : E →L[ℝ] E) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ']; ext x; rw [mul_apply_eq_comp, ← ih]; rfl

private lemma cle_pow_apply_commute {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    (hTP : Commute (T : E →L[ℝ] E) P) (n : ℕ) (v : E) : (T ^ n) (P v) = P ((T ^ n) v) := by
  simpa only [mul_apply_eq_comp, ← cle_pow_toCLM, ContinuousLinearEquiv.coe_coe] using
    DFunLike.congr_fun (hTP.pow_left n).eq v

private lemma cle_symm_commute {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    (hTP : Commute (T : E →L[ℝ] E) P) : Commute (T.symm : E →L[ℝ] E) P :=
  ContinuousLinearMap.ext fun v ↦ T.injective <| by
    simpa only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe, T.apply_symm_apply] using
      (DFunLike.congr_fun hTP.eq (T.symm v)).symm

private lemma cle_symm_pow_pow_apply (T : E ≃L[ℝ] E) (n : ℕ) (v : E) :
    (T.symm ^ n) ((T ^ n) v) = v := by
  rw [show T.symm = T⁻¹ from rfl, ← cle_mul_apply, inv_pow, inv_mul_cancel, cle_one_apply]

private lemma cle_pow_symm_pow_apply (T : E ≃L[ℝ] E) (n : ℕ) (v : E) :
    (T ^ n) ((T.symm ^ n) v) = v :=
  cle_symm_pow_pow_apply T.symm n v

private lemma cle_prodCongr_pow_apply (T : E ≃L[ℝ] E) (S : F ≃L[ℝ] F) (n : ℕ) (x : E × F) :
    ((T.prodCongr S) ^ n) x = ((T ^ n) x.1, (S ^ n) x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [cle_pow_succ_apply, cle_pow_succ_apply, cle_pow_succ_apply, ih]; rfl

private lemma cle_symm_zpow_apply (T : E ≃L[ℝ] E) (n : ℤ) (v : E) :
    (T.symm ^ n) v = (T ^ (-n)) v := by
  rw [show T.symm = T⁻¹ from rfl, inv_zpow, ← zpow_neg]

private lemma cle_toHomeomorph_zpow_apply (T : E ≃L[ℝ] E) (n : ℤ) (v : E) :
    (T.toHomeomorph ^ n) v = (T ^ n) v := by
  let φ : (E ≃L[ℝ] E) →* (E ≃ₜ E) := ⟨⟨ContinuousLinearEquiv.toHomeomorph, rfl⟩, fun _ _ ↦ rfl⟩
  change ((φ T) ^ n) v = (T ^ n) v; rw [← map_zpow φ T n]; rfl

private lemma idempotent_apply_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    P (P v) = P v := by simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq v

private lemma idempotent_apply_sub_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    P (v - P v) = 0 := by rw [map_sub, idempotent_apply_self hP, sub_self]

end CLEIterateHelpers

/-! ### Section 1: Discrete exponential dichotomy and Mather adapted norm functional -/
section DichotomyDefs
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete exponential dichotomy of `T : E ≃L[ℝ] E` with projection `P : E →L[ℝ] E`, constant
`C ≥ 1`, and rate `0 < lam < 1`: `P` is idempotent and commutes with `T`, `T ^ n (P v)` decays at
rate `C * lam ^ n`, and `T.symm ^ n (v - P v)` decays at rate `C * lam ^ n`. -/
@[expose] def HasDiscreteDichotomyWith (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (C lam : ℝ) : Prop :=
  IsIdempotentElem P ∧ Commute (T : E →L[ℝ] E) P ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
    (∀ n : ℕ, ∀ v : E, ‖(T ^ n) (P v)‖ ≤ C * lam ^ n * ‖v‖) ∧
    (∀ n : ℕ, ∀ v : E, ‖(T.symm ^ n) (v - P v)‖ ≤ C * lam ^ n * ‖v‖)

lemma hasDiscreteDichotomyWith_def (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (C lam : ℝ) :
    HasDiscreteDichotomyWith T P C lam =
      (IsIdempotentElem P ∧ Commute (T : E →L[ℝ] E) P ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ n : ℕ, ∀ v : E, ‖(T ^ n) (P v)‖ ≤ C * lam ^ n * ‖v‖) ∧
        (∀ n : ℕ, ∀ v : E, ‖(T.symm ^ n) (v - P v)‖ ≤ C * lam ^ n * ‖v‖)) := rfl

@[simp, grind =] lemma hasDiscreteDichotomyWith_iff {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ} :
    HasDiscreteDichotomyWith T P C lam ↔
      IsIdempotentElem P ∧ Commute (T : E →L[ℝ] E) P ∧ 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        (∀ n : ℕ, ∀ v : E, ‖(T ^ n) (P v)‖ ≤ C * lam ^ n * ‖v‖) ∧
        (∀ n : ℕ, ∀ v : E, ‖(T.symm ^ n) (v - P v)‖ ≤ C * lam ^ n * ‖v‖) := Iff.rfl

/-- Idempotence `P * P = P` of the projection in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.isIdempotentElem {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : IsIdempotentElem P := h.1

/-- Commutation `T * P = P * T` in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.commute {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : Commute (T : E →L[ℝ] E) P := h.2.1

/-- Lower bound `1 ≤ C` on the dichotomy constant in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.one_le_const {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : 1 ≤ C := h.2.2.1

/-- Positivity `0 < lam` of the contraction rate in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.rate_pos {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : 0 < lam := h.2.2.2.1

/-- Sub-unit bound `lam < 1` on the contraction rate in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.rate_lt_one {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : lam < 1 := h.2.2.2.2.1

/-- Forward exponential decay bound on `P v` in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.norm_pow_proj_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (n : ℕ) (v : E) :
    ‖(T ^ n) (P v)‖ ≤ C * lam ^ n * ‖v‖ := h.2.2.2.2.2.1 n v

/-- Backward exponential decay bound on `v - P v` in `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.norm_symm_pow_sub_proj_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (n : ℕ) (v : E) :
    ‖(T.symm ^ n) (v - P v)‖ ≤ C * lam ^ n * ‖v‖ := h.2.2.2.2.2.2 n v

/-- Existential discrete exponential dichotomy predicate for `T : E ≃L[ℝ] E`. -/
@[expose] def HasDiscreteDichotomy (T : E ≃L[ℝ] E) : Prop :=
  ∃ P C lam, HasDiscreteDichotomyWith T P C lam

lemma hasDiscreteDichotomy_def (T : E ≃L[ℝ] E) :
    HasDiscreteDichotomy T = ∃ P C lam, HasDiscreteDichotomyWith T P C lam := rfl

@[simp, grind =] lemma hasDiscreteDichotomy_iff {T : E ≃L[ℝ] E} :
    HasDiscreteDichotomy T ↔ ∃ P C lam, HasDiscreteDichotomyWith T P C lam := Iff.rfl

/-- Introduction of `Dynamics.HasDiscreteDichotomy` from `Dynamics.HasDiscreteDichotomyWith`. -/
lemma HasDiscreteDichotomyWith.hasDiscreteDichotomy {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : HasDiscreteDichotomy T := ⟨P, C, lam, h⟩

/-- Mather's adapted norm functional `‖v‖_{T, P, ρ}` associated with `T : E ≃L[ℝ] E`,
`P : E →L[ℝ] E`, and scale parameter `ρ : ℝ`. -/
@[expose] noncomputable def matherAdaptedNorm (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ρ : ℝ) (v : E) : ℝ :=
  max (sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖))
    (sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) (v - P v)‖))

lemma matherAdaptedNorm_def (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ρ : ℝ) (v : E) :
    matherAdaptedNorm T P ρ v =
      max (sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖))
        (sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) (v - P v)‖)) := rfl

@[simp] lemma matherAdaptedNorm_zero (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ρ : ℝ) :
    matherAdaptedNorm T P ρ 0 = 0 := by
  have hr : (Set.range fun _ : ℕ ↦ (0 : ℝ)) = {0} :=
    Set.ext fun x ↦ ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  simp [matherAdaptedNorm, hr]

@[simp] lemma matherAdaptedNorm_neg (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ρ : ℝ) (v : E) :
    matherAdaptedNorm T P ρ (-v) = matherAdaptedNorm T P ρ v := by
  rw [matherAdaptedNorm, matherAdaptedNorm, show -v - P (-v) = -(v - P v) by rw [map_neg]; abel]
  simp only [map_neg, norm_neg]

private lemma sSup_range_nonneg_of_nonneg_zero (f : ℕ → ℝ) (h0 : 0 ≤ f 0) :
    0 ≤ sSup (Set.range f) := by
  by_cases hbd : BddAbove (Set.range f)
  · exact h0.trans (le_csSup hbd ⟨0, rfl⟩)
  · simp [Real.sSup_of_not_bddAbove hbd]

/-- Nonnegativity `0 ≤ matherAdaptedNorm T P ρ v`. -/
lemma matherAdaptedNorm_nonneg (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ρ : ℝ) (v : E) :
    0 ≤ matherAdaptedNorm T P ρ v :=
  le_max_of_le_left (sSup_range_nonneg_of_nonneg_zero _ (by simp))

/-- Decomposition `matherAdaptedNorm T P ρ v = max ‖P v‖_{T,P,ρ} ‖v - P v‖_{T,P,ρ}` for an
idempotent projection `P`. -/
theorem matherAdaptedNorm_eq_max_proj (T : E ≃L[ℝ] E) {P : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (ρ : ℝ) (v : E) :
    matherAdaptedNorm T P ρ v =
      max (matherAdaptedNorm T P ρ (P v)) (matherAdaptedNorm T P ρ (v - P v)) := by
  have hs0 : sSup (Set.range fun _ : ℕ ↦ (0 : ℝ)) = 0 := by
    have hr : (Set.range fun _ : ℕ ↦ (0 : ℝ)) = {0} :=
      Set.ext fun x ↦ ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    rw [hr, csSup_singleton]
  have h1 : matherAdaptedNorm T P ρ (P v) =
      sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖) := by
    rw [matherAdaptedNorm, idempotent_apply_self hP, sub_self]
    simp only [map_zero, norm_zero, mul_zero, hs0]
    exact max_eq_left (sSup_range_nonneg_of_nonneg_zero _ (by simp))
  have h2 : matherAdaptedNorm T P ρ (v - P v) =
      sSup (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) (v - P v)‖) := by
    rw [matherAdaptedNorm, idempotent_apply_sub_self hP, sub_zero]
    simp only [map_zero, norm_zero, mul_zero, hs0]
    exact max_eq_right (sSup_range_nonneg_of_nonneg_zero _ (by simp))
  rw [h1, h2, matherAdaptedNorm]

/-- Projection bound `matherAdaptedNorm T P ρ (P v) ≤ matherAdaptedNorm T P ρ v`. -/
lemma matherAdaptedNorm_proj_le (T : E ≃L[ℝ] E) {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (ρ : ℝ) (v : E) : matherAdaptedNorm T P ρ (P v) ≤ matherAdaptedNorm T P ρ v := by
  rw [matherAdaptedNorm_eq_max_proj T hP ρ v]; exact le_max_left _ _

/-- Complementary projection bound `matherAdaptedNorm T P ρ (v - P v) ≤ ...`. -/
lemma matherAdaptedNorm_sub_proj_le (T : E ≃L[ℝ] E) {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (ρ : ℝ) (v : E) : matherAdaptedNorm T P ρ (v - P v) ≤ matherAdaptedNorm T P ρ v := by
  rw [matherAdaptedNorm_eq_max_proj T hP ρ v]; exact le_max_right _ _

/-- Absolute scalar homogeneity of Mather's adapted norm functional:
`matherAdaptedNorm T P ρ (c • v) = |c| * matherAdaptedNorm T P ρ v`. -/
theorem matherAdaptedNorm_smul (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ρ c : ℝ) (v : E) :
    matherAdaptedNorm T P ρ (c • v) = |c| * matherAdaptedNorm T P ρ v := by
  have hsub : c • v - P (c • v) = c • (v - P v) := by rw [map_smul, smul_sub]
  rw [matherAdaptedNorm, matherAdaptedNorm, hsub, sSup_range, sSup_range, sSup_range, sSup_range,
    mul_max_of_nonneg _ _ (abs_nonneg c), Real.mul_iSup_of_nonneg (abs_nonneg c),
    Real.mul_iSup_of_nonneg (abs_nonneg c)]
  congr 1 <;> refine iSup_congr fun n ↦ ?_ <;>
    simp only [map_smul, norm_smul, Real.norm_eq_abs] <;> ring

end DichotomyDefs

/-! ### Section 2: Permanence, bounded-orbit characterizations, and Mather adapted norm -/
section Permanence
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Under `HasDiscreteDichotomyWith T P C lam`, `P` commutes with `T.symm`. -/
theorem HasDiscreteDichotomyWith.commute_symm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : Commute (T.symm : E →L[ℝ] E) P :=
  cle_symm_commute h.commute

/-- Inversion permanence: if `T` admits a discrete exponential dichotomy with `(P, C, lam)`, then
`T.symm` admits a discrete exponential dichotomy with `(1 - P, C, lam)`. -/
theorem HasDiscreteDichotomyWith.symm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    HasDiscreteDichotomyWith T.symm (1 - P) C lam := by
  refine ⟨h.isIdempotentElem.one_sub, (Commute.one_right _).sub_right h.commute_symm,
    h.one_le_const, h.rate_pos, h.rate_lt_one, fun n v ↦ ?_, fun n v ↦ ?_⟩
  · rw [show (1 - P) v = v - P v by rw [sub_apply, one_apply_eq_self]]
    exact h.norm_symm_pow_sub_proj_le n v
  · rw [show v - (1 - P) v = P v by rw [sub_apply, one_apply_eq_self, sub_sub_cancel]]
    exact h.norm_pow_proj_le n v

/-- Existential inversion permanence for `Dynamics.HasDiscreteDichotomy`. -/
theorem HasDiscreteDichotomy.symm {T : E ≃L[ℝ] E} (h : HasDiscreteDichotomy T) :
    HasDiscreteDichotomy T.symm := by
  rcases h with ⟨P, C, lam, hT⟩; exact ⟨1 - P, C, lam, hT.symm⟩

/-- `T.symm` admits a discrete exponential dichotomy if and only if `T` does. -/
theorem hasDiscreteDichotomy_symm_iff {T : E ≃L[ℝ] E} :
    HasDiscreteDichotomy T.symm ↔ HasDiscreteDichotomy T :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

private lemma prod_dichotomy_bound {C Cm lam Lm : ℝ} (hC : 1 ≤ C) (hlam : 0 < lam)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : C ≤ Cm) (hl : lam ≤ Lm) :
    C * lam ^ n * a ≤ Cm * Lm ^ n * b := by
  have hCm : 0 ≤ Cm := le_trans (by linarith) hc
  exact mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ hlam.le hl n) (pow_nonneg hlam.le n) hCm)
    hab ha (mul_nonneg hCm (pow_nonneg (le_trans hlam.le hl) n))

/-- Product permanence: if `T : E ≃L[ℝ] E` and `S : F ≃L[ℝ] F` admit discrete exponential
dichotomies with `(P, C, lam)` and `(Q, C', lam')`, then `T.prodCongr S` admits one with
`(P.prodMap Q, max C C', max lam lam')`. -/
theorem HasDiscreteDichotomyWith.prodCongr {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    {S : F ≃L[ℝ] F} {Q : F →L[ℝ] F} {C' lam' : ℝ}
    (hT : HasDiscreteDichotomyWith T P C lam) (hS : HasDiscreteDichotomyWith S Q C' lam') :
    HasDiscreteDichotomyWith (T.prodCongr S) (P.prodMap Q) (max C C') (max lam lam') := by
  have hComm : Commute ((T.prodCongr S : (E × F) ≃L[ℝ] E × F) : E × F →L[ℝ] E × F)
      (P.prodMap Q) := ContinuousLinearMap.ext fun x ↦ by
    have h1 := DFunLike.congr_fun hT.commute.eq x.1
    have h2 := DFunLike.congr_fun hS.commute.eq x.2
    simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at h1 h2; exact Prod.ext h1 h2
  refine ⟨ContinuousLinearMap.ext fun x ↦ Prod.ext (idempotent_apply_self hT.isIdempotentElem x.1)
      (idempotent_apply_self hS.isIdempotentElem x.2), hComm,
    le_trans hT.one_le_const (le_max_left C C'),
    lt_of_lt_of_le hT.rate_pos (le_max_left _ _), max_lt hT.rate_lt_one hS.rate_lt_one,
    fun n x ↦ ?_, fun n x ↦ ?_⟩
  · rw [show (P.prodMap Q) x = (P x.1, Q x.2) from rfl, cle_prodCongr_pow_apply, Prod.norm_def]
    exact max_le
      ((hT.norm_pow_proj_le n x.1).trans (prod_dichotomy_bound hT.one_le_const hT.rate_pos n
        (norm_nonneg _) (le_max_left ‖x.1‖ ‖x.2‖) (le_max_left _ _) (le_max_left _ _)))
      ((hS.norm_pow_proj_le n x.2).trans (prod_dichotomy_bound hS.one_le_const hS.rate_pos n
        (norm_nonneg _) (le_max_right ‖x.1‖ ‖x.2‖) (le_max_right _ _) (le_max_right _ _)))
  · rw [show (T.prodCongr S).symm = T.symm.prodCongr S.symm from rfl,
      show x - (P.prodMap Q) x = (x.1 - P x.1, x.2 - Q x.2) from rfl,
      cle_prodCongr_pow_apply, Prod.norm_def]
    exact max_le
      ((hT.norm_symm_pow_sub_proj_le n x.1).trans (prod_dichotomy_bound hT.one_le_const
        hT.rate_pos n (norm_nonneg _) (le_max_left ‖x.1‖ ‖x.2‖) (le_max_left _ _)
        (le_max_left _ _)))
      ((hS.norm_symm_pow_sub_proj_le n x.2).trans (prod_dichotomy_bound hS.one_le_const
        hS.rate_pos n (norm_nonneg _) (le_max_right ‖x.1‖ ‖x.2‖) (le_max_right _ _)
        (le_max_right _ _)))

/-- Existential product permanence for `Dynamics.HasDiscreteDichotomy`. -/
theorem HasDiscreteDichotomy.prodCongr {T : E ≃L[ℝ] E} {S : F ≃L[ℝ] F}
    (hT : HasDiscreteDichotomy T) (hS : HasDiscreteDichotomy S) :
    HasDiscreteDichotomy (T.prodCongr S) := by
  rcases hT with ⟨P, C, lam, hT'⟩; rcases hS with ⟨Q, C', lam', hS'⟩
  exact ⟨P.prodMap Q, max C C', max lam lam', hT'.prodCongr hS'⟩

/-- Commutation `(T ^ n) (P v) = P ((T ^ n) v)` for `HasDiscreteDichotomyWith`. -/
theorem HasDiscreteDichotomyWith.pow_proj_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (n : ℕ) (v : E) :
    (T ^ n) (P v) = P ((T ^ n) v) :=
  cle_pow_apply_commute h.commute n v

/-- Commutation `(T.symm ^ n) (P v) = P ((T.symm ^ n) v)` for `HasDiscreteDichotomyWith`. -/
theorem HasDiscreteDichotomyWith.symm_pow_proj_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (n : ℕ) (v : E) :
    (T.symm ^ n) (P v) = P ((T.symm ^ n) v) :=
  cle_pow_apply_commute h.commute_symm n v

/-- Any continuous linear idempotent `P : E →L[ℝ] E` splits `E` as `range P ⊕ ker P`. -/
theorem isCompl_range_ker_of_isIdempotentElem {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range (P : E →ₗ[ℝ] E)) (LinearMap.ker (P : E →ₗ[ℝ] E)) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]; ext v
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, Submodule.mem_bot]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨⟨w, rfl⟩, hu⟩; rw [idempotent_apply_self hP w] at hu; exact hu
    · subst hv; exact ⟨⟨0, map_zero P⟩, map_zero P⟩
  · rw [codisjoint_iff, eq_top_iff]; intro v _; rw [← add_sub_cancel (P v) v]
    exact Submodule.add_mem_sup ⟨v, rfl⟩
      (by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact idempotent_apply_sub_self hP v)

/-- Complementary splitting `E = range P ⊕ ker P` for `HasDiscreteDichotomyWith`. -/
theorem HasDiscreteDichotomyWith.isCompl_range_ker {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    IsCompl (LinearMap.range (P : E →ₗ[ℝ] E)) (LinearMap.ker (P : E →ₗ[ℝ] E)) :=
  isCompl_range_ker_of_isIdempotentElem h.isIdempotentElem

/-- Forward invariance of `LinearMap.range P` under `T`. -/
theorem HasDiscreteDichotomyWith.mapsTo_range_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    Set.MapsTo T (LinearMap.range (P : E →ₗ[ℝ] E)) (LinearMap.range (P : E →ₗ[ℝ] E)) := by
  rintro _ ⟨v, rfl⟩
  have hc := DFunLike.congr_fun h.commute.eq v
  simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
  exact ⟨T v, hc.symm⟩

/-- Backward invariance of `LinearMap.range P` under `T.symm`. -/
theorem HasDiscreteDichotomyWith.mapsTo_symm_range_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) :
    Set.MapsTo T.symm (LinearMap.range (P : E →ₗ[ℝ] E)) (LinearMap.range (P : E →ₗ[ℝ] E)) := by
  rintro _ ⟨v, rfl⟩
  have hc := DFunLike.congr_fun h.commute_symm.eq v
  simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
  exact ⟨T.symm v, hc.symm⟩

/-- Forward invariance of `LinearMap.ker P` under `T`. -/
theorem HasDiscreteDichotomyWith.mapsTo_ker_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    Set.MapsTo T (LinearMap.ker (P : E →ₗ[ℝ] E)) (LinearMap.ker (P : E →ₗ[ℝ] E)) := by
  intro v hv
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
  have hc := DFunLike.congr_fun h.commute.eq v
  simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
  rw [← hc, hv, map_zero]

/-- Backward invariance of `LinearMap.ker P` under `T.symm`. -/
theorem HasDiscreteDichotomyWith.mapsTo_symm_ker_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    Set.MapsTo T.symm (LinearMap.ker (P : E →ₗ[ℝ] E)) (LinearMap.ker (P : E →ₗ[ℝ] E)) := by
  intro v hv
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
  have hc := DFunLike.congr_fun h.commute_symm.eq v
  simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hc
  rw [← hc, hv, map_zero]

/-- Monotonicity of `Dynamics.HasDiscreteDichotomyWith` in the constant `C`. -/
theorem HasDiscreteDichotomyWith.mono_const {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C C' lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hCC' : C ≤ C') :
    HasDiscreteDichotomyWith T P C' lam :=
  ⟨h.isIdempotentElem, h.commute, h.one_le_const.trans hCC', h.rate_pos, h.rate_lt_one,
    fun n v ↦ (h.norm_pow_proj_le n v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (pow_nonneg h.rate_pos.le n)) (norm_nonneg v),
    fun n v ↦ (h.norm_symm_pow_sub_proj_le n v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (pow_nonneg h.rate_pos.le n)) (norm_nonneg v)⟩

/-- Iterated forward exponential contraction from one-step contraction on `range P`. -/
theorem norm_pow_proj_le_of_one_step {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {lam : ℝ}
    (hP : IsIdempotentElem P) (hcomm : Commute (T : E →L[ℝ] E) P) (hlam0 : 0 ≤ lam)
    (hstep : ∀ v : E, ‖T (P v)‖ ≤ lam * ‖P v‖) (n : ℕ) (v : E) :
    ‖(T ^ n) (P v)‖ ≤ lam ^ n * ‖P v‖ := by
  induction n with
  | zero => rw [cle_pow_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    have hcomm' : P ((T ^ n) (P v)) = (T ^ n) (P v) := by
      rw [← cle_pow_apply_commute hcomm n (P v), idempotent_apply_self hP]
    calc ‖(T ^ (n + 1)) (P v)‖ = ‖T ((T ^ n) (P v))‖ := by rw [cle_pow_succ_apply]
      _ = ‖T (P ((T ^ n) (P v)))‖ := by rw [hcomm']
      _ ≤ lam * ‖P ((T ^ n) (P v))‖ := hstep _
      _ = lam * ‖(T ^ n) (P v)‖ := by rw [hcomm']
      _ ≤ lam * (lam ^ n * ‖P v‖) := mul_le_mul_of_nonneg_left ih hlam0
      _ = lam ^ (n + 1) * ‖P v‖ := by ring

/-- Iterated backward exponential contraction from one-step backward contraction on `ker P`. -/
theorem norm_symm_pow_sub_proj_le_of_one_step {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {lam : ℝ}
    (hP : IsIdempotentElem P) (hcomm : Commute (T : E →L[ℝ] E) P) (hlam0 : 0 ≤ lam)
    (hstep : ∀ v : E, ‖T.symm (v - P v)‖ ≤ lam * ‖v - P v‖) (n : ℕ) (v : E) :
    ‖(T.symm ^ n) (v - P v)‖ ≤ lam ^ n * ‖v - P v‖ := by
  have h := norm_pow_proj_le_of_one_step hP.one_sub ((Commute.one_right _).sub_right
    (cle_symm_commute hcomm)) hlam0 (fun w ↦ by
    simpa only [sub_apply, one_apply_eq_self] using hstep w) n v
  simpa only [sub_apply, one_apply_eq_self] using h

/-- Construct `Dynamics.HasDiscreteDichotomyWith` from one-step forward/backward contractions and
projection norm bounds. -/
theorem hasDiscreteDichotomyWith_of_one_step {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (hP : IsIdempotentElem P) (hcomm : Commute (T : E →L[ℝ] E) P) (hC : 1 ≤ C)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hPbd : ∀ v : E, ‖P v‖ ≤ C * ‖v‖) (hQbd : ∀ v : E, ‖v - P v‖ ≤ C * ‖v‖)
    (hfwd : ∀ v : E, ‖T (P v)‖ ≤ lam * ‖P v‖)
    (hbwd : ∀ v : E, ‖T.symm (v - P v)‖ ≤ lam * ‖v - P v‖) :
    HasDiscreteDichotomyWith T P C lam := by
  refine ⟨hP, hcomm, hC, hlam0, hlam1, fun n v ↦ ?_, fun n v ↦ ?_⟩
  · exact (norm_pow_proj_le_of_one_step hP hcomm hlam0.le hfwd n v).trans
      ((mul_le_mul_of_nonneg_left (hPbd v) (pow_nonneg hlam0.le n)).trans_eq (by ring))
  · exact (norm_symm_pow_sub_proj_le_of_one_step hP hcomm hlam0.le hbwd n v).trans
      ((mul_le_mul_of_nonneg_left (hQbd v) (pow_nonneg hlam0.le n)).trans_eq (by ring))

private lemma conj_cle_pow_apply {T : E ≃L[ℝ] E} (e : E ≃ₗᵢ[ℝ] F) (n : ℕ) (w : F) :
    ((e.toContinuousLinearEquiv.symm.trans (T.trans e.toContinuousLinearEquiv) ^ n)) w =
      e ((T ^ n) (e.symm w)) := by
  induction n with
  | zero => rw [cle_pow_zero_apply, cle_pow_zero_apply, e.apply_symm_apply]
  | succ n ih =>
    rw [cle_pow_succ_apply, cle_pow_succ_apply, ih]
    change e (T (e.symm (e ((T ^ n) (e.symm w))))) = e (T ((T ^ n) (e.symm w)))
    rw [e.symm_apply_apply]

/-- Linear-isometry conjugation invariance of `Dynamics.HasDiscreteDichotomyWith`. -/
theorem HasDiscreteDichotomyWith.conj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (e : E ≃ₗᵢ[ℝ] F) :
    HasDiscreteDichotomyWith
      (e.toContinuousLinearEquiv.symm.trans (T.trans e.toContinuousLinearEquiv))
      ((e : E →L[ℝ] F).comp (P.comp (e.symm : F →L[ℝ] E))) C lam := by
  have hIdem : IsIdempotentElem ((e : E →L[ℝ] F).comp (P.comp (e.symm : F →L[ℝ] E))) :=
    ContinuousLinearMap.ext fun w ↦ by
      change e (P (e.symm (e (P (e.symm w))))) = e (P (e.symm w))
      rw [e.symm_apply_apply, idempotent_apply_self h.isIdempotentElem]
  have hComm : Commute
      ((e.toContinuousLinearEquiv.symm.trans (T.trans e.toContinuousLinearEquiv) :
        F ≃L[ℝ] F) : F →L[ℝ] F)
      ((e : E →L[ℝ] F).comp (P.comp (e.symm : F →L[ℝ] E))) :=
    ContinuousLinearMap.ext fun w ↦ by
      change e (T (e.symm (e (P (e.symm w))))) = e (P (e.symm (e (T (e.symm w)))))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      simpa only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] using
        congrArg (e : E → F) (DFunLike.congr_fun h.commute.eq (e.symm w))
  refine ⟨hIdem, hComm, h.one_le_const, h.rate_pos, h.rate_lt_one, fun n w ↦ ?_, fun n w ↦ ?_⟩
  · change ‖((e.toContinuousLinearEquiv.symm.trans (T.trans e.toContinuousLinearEquiv) ^ n))
        (e (P (e.symm w)))‖ ≤ C * lam ^ n * ‖w‖
    rw [conj_cle_pow_apply, e.symm_apply_apply, e.norm_map, ← e.symm.norm_map w]
    exact h.norm_pow_proj_le n (e.symm w)
  · have hsub : w - ((e : E →L[ℝ] F).comp (P.comp (e.symm : F →L[ℝ] E))) w =
        e (e.symm w - P (e.symm w)) := by
      change w - e (P (e.symm w)) = e (e.symm w - P (e.symm w))
      rw [map_sub, e.apply_symm_apply]
    have hsymm : (e.toContinuousLinearEquiv.symm.trans
        (T.trans e.toContinuousLinearEquiv)).symm =
        e.toContinuousLinearEquiv.symm.trans (T.symm.trans e.toContinuousLinearEquiv) := rfl
    rw [hsub, hsymm, conj_cle_pow_apply, e.symm_apply_apply, e.norm_map, ← e.symm.norm_map w]
    exact h.norm_symm_pow_sub_proj_le n (e.symm w)

end Permanence
section BoundedOrbitsAndMatherNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `v ∈ LinearMap.range P` converges to `0` under forward iterates `(T ^ n) v`. -/
theorem HasDiscreteDichotomyWith.tendsto_pow_zero_of_mem_range_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) {v : E}
    (hv : v ∈ LinearMap.range (P : E →ₗ[ℝ] E)) :
    Filter.Tendsto (fun n : ℕ ↦ (T ^ n) v) Filter.atTop (𝓝 0) := by
  obtain ⟨w, hw⟩ := hv
  have hPv : P v = v := by rw [← hw]; exact idempotent_apply_self h.isIdempotentElem w
  have htend := ((tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_pos.le h.rate_lt_one).const_mul
    C).mul_const ‖v‖
  rw [mul_zero, zero_mul] at htend
  exact squeeze_zero_norm (fun n ↦ by simpa only [hPv] using h.norm_pow_proj_le n v) htend

/-- `v ∈ LinearMap.range P` iff the forward orbit `{(T ^ n) v | n : ℕ}` is bounded in `E`. -/
theorem HasDiscreteDichotomyWith.mem_range_proj_iff_isBounded_forwardOrbit {T : E ≃L[ℝ] E}
    {P : E →L[ℝ] E} {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (v : E) :
    v ∈ LinearMap.range (P : E →ₗ[ℝ] E) ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (T ^ n) v) := by
  refine ⟨fun hv ↦ Metric.isBounded_range_of_tendsto _ (h.tendsto_pow_zero_of_mem_range_proj hv),
    fun hb ↦ ?_⟩
  obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.mp hb
  set u : E := v - P v
  have hC0 : 0 ≤ C := by linarith [h.one_le_const]
  have hu_le : ∀ n : ℕ, ‖u‖ ≤ C * (‖v‖ + B + C * ‖v‖) * lam ^ n := fun n ↦ by
    have hPTu : P ((T ^ n) u) = 0 := by
      rw [← cle_pow_apply_commute h.commute n u, idempotent_apply_sub_self h.isIdempotentElem v,
        map_zero]
    have hd := hB n 0; rw [cle_pow_zero_apply, dist_eq_norm] at hd
    have hTu : ‖(T ^ n) u‖ ≤ ‖v‖ + B + C * ‖v‖ := by
      rw [show (T ^ n) u = (T ^ n) v - (T ^ n) (P v) from map_sub _ _ _]
      exact (norm_sub_le _ _).trans (add_le_add (by linarith [norm_le_insert' ((T ^ n) v) v])
        ((h.norm_pow_proj_le n v).trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hC0 (pow_le_one₀ h.rate_pos.le h.rate_lt_one.le))
          (norm_nonneg v))))
    rw [show u = (T.symm ^ n) ((T ^ n) u - P ((T ^ n) u)) by
      rw [hPTu, sub_zero, cle_symm_pow_pow_apply]]
    exact (h.norm_symm_pow_sub_proj_le n ((T ^ n) u)).trans
      ((mul_le_mul_of_nonneg_left hTu (mul_nonneg hC0 (pow_nonneg h.rate_pos.le n))).trans_eq
        (by ring))
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_pos.le h.rate_lt_one).const_mul
    (C * (‖v‖ + B + C * ‖v‖))
  rw [mul_zero] at htend
  exact ⟨v, (sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto htend (Filter.Eventually.of_forall hu_le)))).symm⟩

private lemma mem_ker_iff_mem_range_one_sub {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    v ∈ LinearMap.ker (P : E →ₗ[ℝ] E) ↔ v ∈ LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
  ⟨fun hv ↦ ⟨v, by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv; simp [hv]⟩,
    fun ⟨w, hw⟩ ↦ by rw [← hw]; exact idempotent_apply_sub_self hP w⟩

/-- Every `v ∈ LinearMap.ker P` converges to `0` under backward iterates `(T.symm ^ n) v`. -/
theorem HasDiscreteDichotomyWith.tendsto_symm_pow_zero_of_mem_ker_proj {T : E ≃L[ℝ] E}
    {P : E →L[ℝ] E} {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) {v : E}
    (hv : v ∈ LinearMap.ker (P : E →ₗ[ℝ] E)) :
    Filter.Tendsto (fun n : ℕ ↦ (T.symm ^ n) v) Filter.atTop (𝓝 0) :=
  h.symm.tendsto_pow_zero_of_mem_range_proj
    ((mem_ker_iff_mem_range_one_sub h.isIdempotentElem v).mp hv)

/-- `v ∈ LinearMap.ker P` iff the backward orbit `{(T.symm ^ n) v | n : ℕ}` is bounded in `E`. -/
theorem HasDiscreteDichotomyWith.mem_ker_proj_iff_isBounded_backwardOrbit {T : E ≃L[ℝ] E}
    {P : E →L[ℝ] E} {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (v : E) :
    v ∈ LinearMap.ker (P : E →ₗ[ℝ] E) ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (T.symm ^ n) v) :=
  (mem_ker_iff_mem_range_one_sub h.isIdempotentElem v).trans
    (h.symm.mem_range_proj_iff_isBounded_forwardOrbit v)

/-- Uniqueness of bounded bi-infinite orbits: if `{(T ^ n) v | n : ℤ}` is bounded, `v = 0`. -/
theorem HasDiscreteDichotomyWith.eq_zero_of_isBounded_twoSidedOrbit {T : E ≃L[ℝ] E}
    {P : E →L[ℝ] E} {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) {v : E}
    (hb : Bornology.IsBounded (Set.range fun n : ℤ ↦ (T ^ n) v)) : v = 0 := by
  obtain ⟨w, hw⟩ := (h.mem_range_proj_iff_isBounded_forwardOrbit v).mpr
    (hb.subset fun _ ⟨n, hn⟩ ↦ ⟨(n : ℤ), by simpa only [zpow_natCast] using hn⟩)
  have hker := (h.mem_ker_proj_iff_isBounded_backwardOrbit v).mpr (hb.subset fun _ ⟨n, hn⟩ ↦
    ⟨-(n : ℤ), by
      rw [← hn]; change (T ^ (-(n : ℤ))) v = _; rw [← cle_symm_zpow_apply, zpow_natCast]⟩)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker
  exact (by rw [← hw]; exact idempotent_apply_self h.isIdempotentElem w : P v = v).symm.trans hker

private lemma cle_zpow_eq_of_step {T : E ≃L[ℝ] E} {ζ : ℤ → E}
    (hstep : ∀ n : ℤ, ζ n = T (ζ (n - 1))) (n : ℤ) : (T ^ n) (ζ 0) = ζ n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    induction m with
    | zero => rw [Nat.cast_zero, cle_pow_zero_apply]
    | succ m ih =>
      rw [cle_pow_succ_apply, ih, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
        hstep ((m : ℤ) + 1), add_sub_cancel_right]
  | negSucc m =>
    change (T ^ (-((m + 1 : ℕ) : ℤ))) (ζ 0) = ζ (-((m + 1 : ℕ) : ℤ))
    rw [← cle_symm_zpow_apply, zpow_natCast]
    induction m + 1 with
    | zero => rw [Nat.cast_zero, neg_zero, cle_pow_zero_apply]
    | succ k ih =>
      rw [cle_pow_succ_apply, ih]
      exact T.injective (by
        rw [T.apply_symm_apply, hstep (-(k : ℤ)),
          show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring])

/-- Injectivity of `I - T` under a discrete exponential dichotomy. -/
theorem HasDiscreteDichotomyWith.injective_id_sub {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    Function.Injective (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E)) := fun x y hxy ↦ by
  have hdiff : (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E)) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, sub_eq_zero] at hdiff
  have hz := cle_zpow_eq_of_step (ζ := fun _ : ℤ ↦ x - y) (fun _ ↦ hdiff)
  exact sub_eq_zero.mp (h.eq_zero_of_isBounded_twoSidedOrbit
    (Metric.isBounded_range_iff.mpr ⟨0, fun m n ↦ by rw [hz m, hz n, dist_self]⟩))

/-- Every hyperbolic linear automorphism separates distinct orbits beyond any constant `c : ℝ`. -/
theorem HasDiscreteDichotomyWith.eq_of_forall_dist_zpow_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) {c : ℝ} {x y : E}
    (hdist : ∀ m : ℤ, dist ((T.toHomeomorph ^ m) x) ((T.toHomeomorph ^ m) y) ≤ c) : x = y :=
  sub_eq_zero.mp <| h.eq_zero_of_isBounded_twoSidedOrbit <|
    Metric.isBounded_range_iff.mpr ⟨2 * c, fun m n ↦ by
      have hm := hdist m
      have hn := hdist n
      rw [cle_toHomeomorph_zpow_apply, cle_toHomeomorph_zpow_apply, dist_eq_norm,
        ← map_sub] at hm hn
      exact (dist_le_norm_add_norm _ _).trans ((add_le_add hm hn).trans_eq (two_mul c).symm)⟩

/-- Metric two-sided expansivity of `T.toHomeomorph` from `Dynamics.HasDiscreteDichotomyWith`. -/
theorem HasDiscreteDichotomyWith.exists_lt_dist_zpow {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (c : ℝ) {x y : E} (hxy : x ≠ y) :
    ∃ m : ℤ, c < dist ((T.toHomeomorph ^ m) x) ((T.toHomeomorph ^ m) y) := by
  by_contra! hdist; exact hxy (h.eq_of_forall_dist_zpow_le hdist)

/-- Metric two-sided expansivity of `T.toHomeomorph` from `Dynamics.HasDiscreteDichotomy`. -/
theorem HasDiscreteDichotomy.exists_lt_dist_zpow {T : E ≃L[ℝ] E}
    (h : HasDiscreteDichotomy T) (c : ℝ) {x y : E} (hxy : x ≠ y) :
    ∃ m : ℤ, c < dist ((T.toHomeomorph ^ m) x) ((T.toHomeomorph ^ m) y) := by
  rcases h with ⟨P, C, lam, hT⟩; exact hT.exists_lt_dist_zpow c hxy

private lemma mather_term_fwd_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (n : ℕ) (v : E) :
    ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖ ≤ C * ‖v‖ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le h.rate_pos hρ
  have hratio : (ρ⁻¹ * lam) ^ n ≤ 1 :=
    pow_le_one₀ (mul_nonneg (inv_nonneg.mpr hρ0.le) h.rate_pos.le)
      ((inv_mul_le_iff₀ hρ0).mpr (by linarith))
  calc
    ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖ ≤ ρ⁻¹ ^ n * (C * lam ^ n * ‖v‖) :=
      mul_le_mul_of_nonneg_left (h.norm_pow_proj_le n v) (pow_nonneg (inv_nonneg.mpr hρ0.le) n)
    _ = C * (ρ⁻¹ * lam) ^ n * ‖v‖ := by rw [mul_pow]; ring
    _ ≤ C * 1 * ‖v‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio (by linarith [h.one_le_const])) (norm_nonneg v)
    _ = C * ‖v‖ := by ring

private lemma mather_term_bwd_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (n : ℕ) (v : E) :
    ρ⁻¹ ^ n * ‖(T.symm ^ n) (v - P v)‖ ≤ C * ‖v‖ := by
  simpa only [sub_apply, one_apply_eq_self] using mather_term_fwd_le h.symm hρ n v

private lemma bddAbove_mather_fwd {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    BddAbove (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖) :=
  ⟨C * ‖v‖, by rintro _ ⟨n, rfl⟩; exact mather_term_fwd_le h hρ n v⟩

private lemma bddAbove_mather_bwd {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    BddAbove (Set.range fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) (v - P v)‖) :=
  ⟨C * ‖v‖, by rintro _ ⟨n, rfl⟩; exact mather_term_bwd_le h hρ n v⟩

/-- Triangle inequality for `Dynamics.matherAdaptedNorm` under `lam ≤ ρ`. -/
theorem matherAdaptedNorm_add_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (u v : E) :
    matherAdaptedNorm T P ρ (u + v) ≤ matherAdaptedNorm T P ρ u + matherAdaptedNorm T P ρ v := by
  have hρn : ∀ n : ℕ, 0 ≤ ρ⁻¹ ^ n := fun n ↦
    pow_nonneg (inv_nonneg.mpr (h.rate_pos.trans_le hρ).le) n
  refine max_le (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_) <;>
    rintro _ ⟨n, rfl⟩
  · change ρ⁻¹ ^ n * ‖(T ^ n) (P (u + v))‖ ≤ _
    rw [map_add, map_add]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hρn n)).trans ((mul_add _ _ _).le.trans
      (add_le_add ((le_csSup (bddAbove_mather_fwd h hρ u) ⟨n, rfl⟩).trans (le_max_left _ _))
        ((le_csSup (bddAbove_mather_fwd h hρ v) ⟨n, rfl⟩).trans (le_max_left _ _))))
  · change ρ⁻¹ ^ n * ‖(T.symm ^ n) (u + v - P (u + v))‖ ≤ _
    rw [show u + v - P (u + v) = (u - P u) + (v - P v) by rw [map_add]; abel, map_add]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hρn n)).trans ((mul_add _ _ _).le.trans
      (add_le_add ((le_csSup (bddAbove_mather_bwd h hρ u) ⟨n, rfl⟩).trans (le_max_right _ _))
        ((le_csSup (bddAbove_mather_bwd h hρ v) ⟨n, rfl⟩).trans (le_max_right _ _))))

/-- Lower bound `(1 / 2) * ‖v‖ ≤ matherAdaptedNorm T P ρ v` for `lam ≤ ρ`. -/
theorem half_norm_le_matherAdaptedNorm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ≤ matherAdaptedNorm T P ρ v := by
  have h1 : ‖P v‖ ≤ matherAdaptedNorm T P ρ v := ((show (fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T ^ n) (P v)‖) 0 =
      ‖P v‖ by dsimp only; rw [pow_zero, one_mul, cle_pow_zero_apply]) ▸
      le_csSup (bddAbove_mather_fwd h hρ v) ⟨0, rfl⟩).trans (le_max_left _ _)
  have h2 : ‖v - P v‖ ≤ matherAdaptedNorm T P ρ v :=
    ((show (fun n : ℕ ↦ ρ⁻¹ ^ n * ‖(T.symm ^ n) (v - P v)‖) 0 = ‖v - P v‖ by
      dsimp only; rw [pow_zero, one_mul, cle_pow_zero_apply]) ▸
      le_csSup (bddAbove_mather_bwd h hρ v) ⟨0, rfl⟩).trans (le_max_right _ _)
  have hv : ‖v‖ ≤ ‖P v‖ + ‖v - P v‖ := by
    simpa only [add_sub_cancel] using norm_add_le (P v) (v - P v)
  linarith

/-- Upper bound `matherAdaptedNorm T P ρ v ≤ C * ‖v‖` for `lam ≤ ρ`. -/
theorem matherAdaptedNorm_le_mul_norm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    matherAdaptedNorm T P ρ v ≤ C * ‖v‖ := by
  rw [matherAdaptedNorm, max_le_iff]
  refine ⟨csSup_le (Set.range_nonempty _) ?_, csSup_le (Set.range_nonempty _) ?_⟩
  · rintro _ ⟨n, rfl⟩; exact mather_term_fwd_le h hρ n v
  · rintro _ ⟨n, rfl⟩; exact mather_term_bwd_le h hρ n v

/-- Mather's adapted norm bundled as an `AddGroupNorm E` for `lam ≤ ρ`. -/
@[expose] noncomputable def matherAddGroupNorm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) : AddGroupNorm E where
  toFun := matherAdaptedNorm T P ρ
  map_zero' := matherAdaptedNorm_zero T P ρ
  add_le' := matherAdaptedNorm_add_le h hρ
  neg' := matherAdaptedNorm_neg T P ρ
  eq_zero_of_map_eq_zero' v hv := by
    have hle := half_norm_le_matherAdaptedNorm h hρ v; rw [hv] at hle
    exact norm_le_zero_iff.mp (by linarith)

@[simp, grind =] lemma matherAddGroupNorm_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    matherAddGroupNorm h hρ v = matherAdaptedNorm T P ρ v := rfl

/-- `Dynamics.matherAddGroupNorm` induces the original norm uniformity on `E`. -/
theorem uniformity_eq_matherAddGroupNorm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) :
    𝓤 E = @uniformity E (matherAddGroupNorm h hρ).toNormedAddCommGroup.toUniformSpace := by
  refine AddGroupNorm.uniformity_eq_of_le (matherAddGroupNorm h hρ)
    (C := ⟨C, by linarith [h.one_le_const]⟩) (D := 2)
    (fun v ↦ matherAdaptedNorm_le_mul_norm h hρ v) (fun v ↦ ?_)
  have hhalf := half_norm_le_matherAdaptedNorm h hρ v
  change ‖v‖ ≤ (2 : ℝ) * matherAdaptedNorm T P ρ v; linarith

/-- One-step forward contraction `matherAdaptedNorm T P ρ (T (P v)) ≤ ρ * ...` for `lam ≤ ρ`. -/
theorem matherAdaptedNorm_apply_proj_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    matherAdaptedNorm T P ρ (T (P v)) ≤ ρ * matherAdaptedNorm T P ρ (P v) := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le h.rate_pos hρ
  have hPTPv : P (T (P v)) = T (P v) := by
    have hcomm := DFunLike.congr_fun h.commute.eq (P v)
    simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at hcomm
    rw [← hcomm, idempotent_apply_self h.isIdempotentElem]
  refine max_le (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_) <;>
    rintro _ ⟨n, rfl⟩
  · change ρ⁻¹ ^ n * ‖(T ^ n) (P (T (P v)))‖ ≤ ρ * matherAdaptedNorm T P ρ (P v)
    rw [show ρ⁻¹ ^ n * ‖(T ^ n) (P (T (P v)))‖ =
        ρ * ((fun k : ℕ ↦ ρ⁻¹ ^ k * ‖(T ^ k) (P (P v))‖) (n + 1)) by
      dsimp only; rw [hPTPv, idempotent_apply_self h.isIdempotentElem v, cle_pow_succ_apply',
        pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]]
    exact mul_le_mul_of_nonneg_left
      ((le_csSup (bddAbove_mather_fwd h hρ (P v)) ⟨n + 1, rfl⟩).trans (le_max_left _ _)) hρ_pos.le
  · change ρ⁻¹ ^ n * ‖(T.symm ^ n) (T (P v) - P (T (P v)))‖ ≤ ρ * matherAdaptedNorm T P ρ (P v)
    rw [hPTPv, sub_self, map_zero, norm_zero, mul_zero]
    exact mul_nonneg hρ_pos.le (le_trans (by positivity) (half_norm_le_matherAdaptedNorm h hρ _))

/-- One-step backward contraction on `v - P v` in `matherAdaptedNorm` for `lam ≤ ρ`. -/
theorem matherAdaptedNorm_symm_apply_sub_proj_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (v : E) :
    matherAdaptedNorm T P ρ (T.symm (v - P v)) ≤ ρ * matherAdaptedNorm T P ρ (v - P v) := by
  have hsymm_norm : ∀ x : E, matherAdaptedNorm T.symm (1 - P) ρ x = matherAdaptedNorm T P ρ x := by
    intro x
    rw [matherAdaptedNorm, matherAdaptedNorm,
      show x - (1 - P) x = P x by rw [sub_apply, one_apply_eq_self, sub_sub_cancel],
      show (1 - P) x = x - P x by rw [sub_apply, one_apply_eq_self],
      show T.symm.symm = T from rfl]
    exact max_comm _ _
  have hstep := matherAdaptedNorm_apply_proj_le h.symm hρ v
  rwa [show (1 - P) v = v - P v by rw [sub_apply, one_apply_eq_self], hsymm_norm, hsymm_norm]
    at hstep

/-- Uniqueness of the dichotomy projection: if `P` and `Q` both witness discrete dichotomies for
`T`, then `P = Q`. -/
theorem HasDiscreteDichotomyWith.proj_eq {T : E ≃L[ℝ] E} {P Q : E →L[ℝ] E} {C C' lam lam' : ℝ}
    (hP : HasDiscreteDichotomyWith T P C lam) (hQ : HasDiscreteDichotomyWith T Q C' lam') :
    P = Q := by
  ext v
  obtain ⟨w, hw⟩ := (hQ.mem_range_proj_iff_isBounded_forwardOrbit (P v)).mpr
    ((hP.mem_range_proj_iff_isBounded_forwardOrbit (P v)).mp ⟨v, rfl⟩)
  have hker := (hQ.mem_ker_proj_iff_isBounded_backwardOrbit (v - P v)).mpr
    ((hP.mem_ker_proj_iff_isBounded_backwardOrbit (v - P v)).mp
      (by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
          exact idempotent_apply_sub_self hP.isIdempotentElem v))
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hker
  have hQP : Q (P v) = P v := by rw [← hw]; exact idempotent_apply_self hQ.isIdempotentElem w
  exact hQP.symm.trans hker.symm

/-- Finite-window exponential separation bound: if `dist ((T ^ n) x) ((T ^ n) y) ≤ M` for all
`|n| ≤ N`, then `‖x - y‖ ≤ 2 * C * lam ^ N * M`. -/
theorem HasDiscreteDichotomyWith.norm_sub_le_of_finiteWindow {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (N : ℕ) {M : ℝ} {x y : E}
    (hwin : ∀ n : ℤ, |n| ≤ (N : ℤ) → dist ((T ^ n) x) ((T ^ n) y) ≤ M) :
    ‖x - y‖ ≤ 2 * C * lam ^ N * M := by
  set v : E := x - y
  have hnorm_zpow : ∀ n : ℤ, |n| ≤ (N : ℤ) → ‖(T ^ n) v‖ ≤ M := fun n hn ↦ by
    rw [show (T ^ n) v = (T ^ n) x - (T ^ n) y from map_sub (T ^ n) x y, ← dist_eq_norm]
    exact hwin n hn
  have hC0 : 0 ≤ C * lam ^ N :=
    mul_nonneg (by linarith [h.one_le_const]) (pow_nonneg h.rate_pos.le N)
  set wNeg : E := (T.symm ^ N) v
  have hwNeg_norm : ‖wNeg‖ ≤ M := by
    have hneg : (T ^ (-(N : ℤ))) v = wNeg := by
      dsimp [wNeg]; rw [← cle_symm_zpow_apply, zpow_natCast]
    rw [← hneg]
    exact hnorm_zpow (-(N : ℤ)) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg N)])
  have hs_le : ‖P v‖ ≤ C * lam ^ N * M := by
    rw [show P v = (T ^ N) (P wNeg) by
      dsimp [wNeg]; rw [← h.symm_pow_proj_apply, cle_pow_symm_pow_apply]]
    exact (h.norm_pow_proj_le N wNeg).trans (mul_le_mul_of_nonneg_left hwNeg_norm hC0)
  set wPos : E := (T ^ N) v
  have hwPos_norm : ‖wPos‖ ≤ M := by
    rw [show wPos = (T ^ (N : ℤ)) v by rw [zpow_natCast]]
    exact hnorm_zpow (N : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg N)])
  have hu_le : ‖v - P v‖ ≤ C * lam ^ N * M := by
    rw [show v - P v = (T.symm ^ N) (wPos - P wPos) by
      dsimp [wPos]; rw [← h.pow_proj_apply, ← map_sub, cle_symm_pow_pow_apply T]]
    exact (h.norm_symm_pow_sub_proj_le N wPos).trans (mul_le_mul_of_nonneg_left hwPos_norm hC0)
  calc ‖x - y‖ = ‖P v + (v - P v)‖ := by dsimp [v]; rw [add_sub_cancel]
    _ ≤ ‖P v‖ + ‖v - P v‖ := norm_add_le _ _
    _ ≤ C * lam ^ N * M + C * lam ^ N * M := add_le_add hs_le hu_le
    _ = 2 * C * lam ^ N * M := by ring

/-- Uniqueness of bounded-displacement semiconjugacies between `f : E ≃ₜ E` and `T`. -/
theorem HasDiscreteDichotomyWith.eq_of_bounded_disp_semiconj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (f : E ≃ₜ E) {h₁ h₂ : E → E}
    (hb₁ : Bornology.IsBounded (Set.range fun x : E ↦ h₁ x - x))
    (hb₂ : Bornology.IsBounded (Set.range fun x : E ↦ h₂ x - x))
    (hh₁ : ∀ x : E, h₁ (f x) = T (h₁ x)) (hh₂ : ∀ x : E, h₂ (f x) = T (h₂ x))
    (x : E) : h₁ x = h₂ x := by
  have hzpow : ∀ (m : ℤ) (z : E), (T ^ m) (h₁ z - h₂ z) = h₁ ((f ^ m) z) - h₂ ((f ^ m) z) := by
    have hs : ∀ (g : E → E), (∀ u, g (f u) = T (g u)) → ∀ y, T.symm (g y) = g (f.symm y) :=
      fun g hg y ↦ T.injective (by rw [T.apply_symm_apply, ← hg (f.symm y), f.apply_symm_apply])
    intro m z
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, zpow_add, zpow_one]
      change T ((T ^ (k : ℤ)) (h₁ z - h₂ z)) = h₁ (f ((f ^ (k : ℤ)) z)) - h₂ (f ((f ^ (k : ℤ)) z))
      rw [ih, hh₁, hh₂, ← map_sub]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one]
      change T.symm ((T ^ (-(k : ℤ))) (h₁ z - h₂ z)) =
        h₁ (f.symm ((f ^ (-(k : ℤ))) z)) - h₂ (f.symm ((f ^ (-(k : ℤ))) z))
      rw [ih, map_sub, hs h₁ hh₁, hs h₂ hh₂]
  obtain ⟨B₁, hB₁⟩ := Metric.isBounded_range_iff.mp hb₁
  obtain ⟨B₂, hB₂⟩ := Metric.isBounded_range_iff.mp hb₂
  have hpoint : ∀ m : ℤ,
      ‖(T ^ m) (h₁ x - h₂ x)‖ ≤ ‖h₁ x - x‖ + ‖h₂ x - x‖ + (B₁ + B₂) := fun m ↦ by
    rw [hzpow m x]
    set y := (f ^ m) x
    have h1 := hB₁ y x; have h2 := hB₂ y x; rw [dist_eq_norm] at h1 h2
    calc ‖h₁ y - h₂ y‖ = ‖(h₁ y - y) - (h₂ y - y)‖ := by abel_nf
      _ ≤ ‖h₁ y - y‖ + ‖h₂ y - y‖ := norm_sub_le _ _
      _ ≤ (‖h₁ x - x‖ + B₁) + (‖h₂ x - x‖ + B₂) := by
        linarith [norm_le_insert' (h₁ y - y) (h₁ x - x), norm_le_insert' (h₂ y - y) (h₂ x - x)]
      _ = ‖h₁ x - x‖ + ‖h₂ x - x‖ + (B₁ + B₂) := by ring
  set R : ℝ := ‖h₁ x - x‖ + ‖h₂ x - x‖ + (B₁ + B₂)
  exact sub_eq_zero.mp <| h.eq_zero_of_isBounded_twoSidedOrbit <|
    Metric.isBounded_range_iff.mpr ⟨2 * R, fun m n ↦
      (dist_le_norm_add_norm _ _).trans
        ((add_le_add (hpoint m) (hpoint n)).trans_eq (two_mul R).symm)⟩

/-- Continuity of `matherAdaptedNorm T P ρ` for `lam ≤ ρ`. -/
theorem continuous_matherAdaptedNorm {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) :
    Continuous (matherAdaptedNorm T P ρ) := by
  have h0 : 0 < C := by linarith [h.one_le_const]
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / C, div_pos hε h0, fun y hy ↦ ?_⟩
  have h1 : matherAdaptedNorm T P ρ y - matherAdaptedNorm T P ρ x ≤
      matherAdaptedNorm T P ρ (y - x) := by
    have := matherAdaptedNorm_add_le h hρ x (y - x); rw [add_sub_cancel] at this; linarith
  have h2 : matherAdaptedNorm T P ρ x - matherAdaptedNorm T P ρ y ≤
      matherAdaptedNorm T P ρ (y - x) := by
    have := matherAdaptedNorm_add_le h hρ y (x - y)
    rw [add_sub_cancel, ← neg_sub y x, matherAdaptedNorm_neg] at this; linarith
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt <|
    (matherAdaptedNorm_le_mul_norm h hρ (y - x)).trans_lt <|
      (mul_lt_mul_of_pos_left hy h0).trans_eq (mul_div_cancel₀ ε h0.ne')

/-- Strict one-step forward contraction on nonzero vectors in `range P` for `lam ≤ ρ < 1`. -/
theorem matherAdaptedNorm_apply_lt_of_mem_range_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam ρ : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (hρ1 : ρ < 1)
    {v : E} (hv : v ∈ LinearMap.range (P : E →ₗ[ℝ] E)) (hne : v ≠ 0) :
    matherAdaptedNorm T P ρ (T v) < matherAdaptedNorm T P ρ v := by
  obtain ⟨w, rfl⟩ := hv
  have hpos : 0 < matherAdaptedNorm T P ρ (P w) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr hne))
      (half_norm_le_matherAdaptedNorm h hρ _)
  exact (matherAdaptedNorm_apply_proj_le h hρ w).trans_lt (mul_lt_of_lt_one_left hpos hρ1)

/-- Strict one-step backward contraction on nonzero vectors in `ker P` for `lam ≤ ρ < 1`. -/
theorem matherAdaptedNorm_symm_apply_lt_of_mem_ker_proj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam ρ : ℝ} (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (hρ1 : ρ < 1)
    {v : E} (hv : v ∈ LinearMap.ker (P : E →ₗ[ℝ] E)) (hne : v ≠ 0) :
    matherAdaptedNorm T P ρ (T.symm v) < matherAdaptedNorm T P ρ v := by
  have hPv : P v = 0 := hv
  have hpos : 0 < matherAdaptedNorm T P ρ (v - P v) := by
    rw [hPv, sub_zero]
    exact lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr hne))
      (half_norm_le_matherAdaptedNorm h hρ _)
  simpa only [hPv, sub_zero] using
    (matherAdaptedNorm_symm_apply_sub_proj_le h hρ v).trans_lt (mul_lt_of_lt_one_left hpos hρ1)

/-- Iterated forward contraction on `P v` in `matherAdaptedNorm` for `lam ≤ ρ`. -/
theorem matherAdaptedNorm_pow_proj_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (k : ℕ) (v : E) :
    matherAdaptedNorm T P ρ ((T ^ k) (P v)) ≤ ρ ^ k * matherAdaptedNorm T P ρ (P v) := by
  have hρ0 : 0 ≤ ρ := (h.rate_pos.trans_le hρ).le
  induction k with
  | zero => rw [cle_pow_zero_apply, pow_zero, one_mul]
  | succ k ih =>
    rw [cle_pow_succ_apply, h.pow_proj_apply]
    calc matherAdaptedNorm T P ρ (T (P ((T ^ k) v)))
        ≤ ρ * matherAdaptedNorm T P ρ (P ((T ^ k) v)) := matherAdaptedNorm_apply_proj_le h hρ _
      _ = ρ * matherAdaptedNorm T P ρ ((T ^ k) (P v)) := by rw [h.pow_proj_apply]
      _ ≤ ρ * (ρ ^ k * matherAdaptedNorm T P ρ (P v)) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (k + 1) * matherAdaptedNorm T P ρ (P v) := by ring

/-- Iterated backward contraction on `v - P v` in `matherAdaptedNorm` for `lam ≤ ρ`. -/
theorem matherAdaptedNorm_symm_pow_sub_proj_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (k : ℕ) (v : E) :
    matherAdaptedNorm T P ρ ((T.symm ^ k) (v - P v)) ≤
      ρ ^ k * matherAdaptedNorm T P ρ (v - P v) := by
  have hsymm_norm : ∀ x : E, matherAdaptedNorm T.symm (1 - P) ρ x = matherAdaptedNorm T P ρ x := by
    intro x
    rw [matherAdaptedNorm, matherAdaptedNorm,
      show x - (1 - P) x = P x by rw [sub_apply, one_apply_eq_self, sub_sub_cancel],
      show (1 - P) x = x - P x by rw [sub_apply, one_apply_eq_self],
      show T.symm.symm = T from rfl]
    exact max_comm _ _
  have hstep := matherAdaptedNorm_pow_proj_le h.symm hρ k v
  rwa [show (1 - P) v = v - P v by rw [sub_apply, one_apply_eq_self], hsymm_norm, hsymm_norm]
    at hstep

end BoundedOrbitsAndMatherNorm

/-! ### Section 3: Two-sided discrete hyperbolic Green's operator on `ℤ →ᵇ E` -/
section DiscreteDiffOperator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded linear difference operator `𝓛_T : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)` sending a bounded
bi-infinite sequence `η` to `n ↦ η n - T (η (n - 1))`. -/
@[expose] noncomputable def discreteDiffCLM (T : E ≃L[ℝ] E) : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E) :=
  have hbd : ∀ (η : ℤ →ᵇ E) (n : ℤ), ‖η n - T (η (n - 1))‖ ≤ (1 + ‖(T : E →L[ℝ] E)‖) * ‖η‖ :=
    fun η n ↦ (norm_sub_le _ _).trans <|
      (add_le_add (η.norm_coe_le_norm n) ((T : E →L[ℝ] E).le_opNorm _)).trans <|
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (η.norm_coe_le_norm _) (norm_nonneg _))).trans_eq (by ring)
  LinearMap.mkContinuous
    { toFun := fun η ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n : ℤ ↦ η n - T (η (n - 1))) ((1 + ‖(T : E →L[ℝ] E)‖) * ‖η‖) (hbd η)
      map_add' := fun _ _ ↦ by ext n; simp; abel
      map_smul' := fun _ _ ↦ by ext n; simp [smul_sub] }
    (1 + ‖(T : E →L[ℝ] E)‖)
    fun η ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr (hbd η)

@[simp, grind =] lemma discreteDiffCLM_apply (T : E ≃L[ℝ] E) (η : ℤ →ᵇ E) (n : ℤ) :
    discreteDiffCLM T η n = η n - T (η (n - 1)) := rfl

/-- Pointwise series formula for the two-sided discrete hyperbolic Green's operator at `n : ℤ`. -/
@[expose] noncomputable def discreteGreenSeq (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ξ : ℤ →ᵇ E)
    (n : ℤ) : E :=
  (∑' k : ℕ, (T ^ k) (P (ξ (n - k)))) -
    ∑' k : ℕ, (T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ))))

lemma discreteGreenSeq_def (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (ξ : ℤ →ᵇ E) (n : ℤ) :
    discreteGreenSeq T P ξ n =
      (∑' k : ℕ, (T ^ k) (P (ξ (n - k)))) -
        ∑' k : ℕ, (T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ)))) := rfl

private lemma norm_greenFwd_term_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) (k : ℕ) :
    ‖(T ^ k) (P (ξ (n - k)))‖ ≤ C * ‖ξ‖ * lam ^ k :=
  ((h.norm_pow_proj_le k (ξ (n - k))).trans (mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _)
    (mul_nonneg (by linarith [h.one_le_const]) (pow_nonneg h.rate_pos.le k)))).trans_eq (by ring)

private lemma norm_greenBwd_term_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) (k : ℕ) :
    ‖(T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ))))‖ ≤
      C * lam * ‖ξ‖ * lam ^ k :=
  ((h.norm_symm_pow_sub_proj_le (k + 1) _).trans (mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _)
    (mul_nonneg (by linarith [h.one_le_const]) (pow_nonneg h.rate_pos.le (k + 1))))).trans_eq
    (by rw [pow_succ]; ring)

/-- Absolute summability of the forward (stable) series in `Dynamics.discreteGreenSeq`. -/
theorem summable_norm_discreteGreenFwd {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) :
    Summable fun k : ℕ ↦ ‖(T ^ k) (P (ξ (n - k)))‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_greenFwd_term_le h ξ n)
    ((summable_geometric_of_lt_one h.rate_pos.le h.rate_lt_one).mul_left (C * ‖ξ‖))

/-- Absolute summability of the backward (unstable) series in `Dynamics.discreteGreenSeq`. -/
theorem summable_norm_discreteGreenBwd {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) :
    Summable fun k : ℕ ↦
      ‖(T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ))))‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_greenBwd_term_le h ξ n)
    ((summable_geometric_of_lt_one h.rate_pos.le h.rate_lt_one).mul_left (C * lam * ‖ξ‖))

/-- Pointwise bound `‖discreteGreenSeq T P ξ n‖ ≤ C * (1 + lam) / (1 - lam) * ‖ξ‖`. -/
theorem norm_discreteGreenSeq_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) :
    ‖discreteGreenSeq T P ξ n‖ ≤ C * (1 + lam) / (1 - lam) * ‖ξ‖ := by
  have hsf := summable_norm_discreteGreenFwd h ξ n
  have hsb := summable_norm_discreteGreenBwd h ξ n
  have hgeom := summable_geometric_of_lt_one h.rate_pos.le h.rate_lt_one
  have htsum := tsum_geometric_of_lt_one h.rate_pos.le h.rate_lt_one
  exact (norm_sub_le _ _).trans <|
    (add_le_add (norm_tsum_le_tsum_norm hsf) (norm_tsum_le_tsum_norm hsb)).trans <|
    (add_le_add
      ((hsf.tsum_le_tsum (norm_greenFwd_term_le h ξ n) (hgeom.mul_left _)).trans_eq
        (tsum_mul_left.trans (congrArg _ htsum)))
      ((hsb.tsum_le_tsum (norm_greenBwd_term_le h ξ n) (hgeom.mul_left _)).trans_eq
        (tsum_mul_left.trans (congrArg _ htsum)))).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Injectivity of `Dynamics.discreteDiffCLM T` under `HasDiscreteDichotomyWith`. -/
theorem HasDiscreteDichotomyWith.injective_discreteDiffCLM {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C lam : ℝ} (h : HasDiscreteDichotomyWith T P C lam) :
    Function.Injective (discreteDiffCLM T) := fun η₁ η₂ hη ↦ by
  set ζ : ℤ →ᵇ E := η₁ - η₂
  have hζ0 : discreteDiffCLM T ζ = 0 := by rw [map_sub, hη, sub_self]
  have hz := cle_zpow_eq_of_step (T := T) (ζ := ζ) fun n ↦
    sub_eq_zero.mp (by
      simpa only [discreteDiffCLM_apply, zero_apply] using DFunLike.congr_fun hζ0 n)
  have hζ0_zero := h.eq_zero_of_isBounded_twoSidedOrbit
    (ζ.isBounded_range.subset fun _ ⟨n, hn⟩ ↦ ⟨n, (hz n).symm.trans hn⟩)
  exact sub_eq_zero.mp (BoundedContinuousFunction.ext fun n ↦ by
    rw [← hz n, hζ0_zero, map_zero, zero_apply])

end DiscreteDiffOperator
section DiscreteGreenBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Summability in `E` of the forward (stable) series in `Dynamics.discreteGreenSeq`. -/
theorem summable_discreteGreenFwd {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) :
    Summable fun k : ℕ ↦ (T ^ k) (P (ξ (n - k))) :=
  (summable_norm_discreteGreenFwd h ξ n).of_norm

/-- Summability in `E` of the backward (unstable) series in `Dynamics.discreteGreenSeq`. -/
theorem summable_discreteGreenBwd {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) :
    Summable fun k : ℕ ↦
      (T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ)))) :=
  (summable_norm_discreteGreenBwd h ξ n).of_norm

private lemma discreteGreenSeq_add {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ₁ ξ₂ : ℤ →ᵇ E) (n : ℤ) :
    discreteGreenSeq T P (ξ₁ + ξ₂) n =
      discreteGreenSeq T P ξ₁ n + discreteGreenSeq T P ξ₂ n := by
  rw [discreteGreenSeq, discreteGreenSeq, discreteGreenSeq,
    show (fun k : ℕ ↦ (T ^ k) (P ((ξ₁ + ξ₂) (n - k)))) =
      fun k : ℕ ↦ (T ^ k) (P (ξ₁ (n - k))) + (T ^ k) (P (ξ₂ (n - k))) by funext k; simp,
    show (fun k : ℕ ↦
      (T.symm ^ (k + 1)) ((ξ₁ + ξ₂) (n + (k + 1 : ℕ)) - P ((ξ₁ + ξ₂) (n + (k + 1 : ℕ))))) =
      fun k : ℕ ↦ (T.symm ^ (k + 1)) (ξ₁ (n + (k + 1 : ℕ)) - P (ξ₁ (n + (k + 1 : ℕ)))) +
        (T.symm ^ (k + 1)) (ξ₂ (n + (k + 1 : ℕ)) - P (ξ₂ (n + (k + 1 : ℕ)))) by
      funext k; rw [show (ξ₁ + ξ₂) (n + (k + 1 : ℕ)) - P ((ξ₁ + ξ₂) (n + (k + 1 : ℕ))) =
        (ξ₁ (n + (k + 1 : ℕ)) - P (ξ₁ (n + (k + 1 : ℕ)))) +
          (ξ₂ (n + (k + 1 : ℕ)) - P (ξ₂ (n + (k + 1 : ℕ)))) by simp only [add_apply, map_add]; abel,
        map_add],
    (summable_discreteGreenFwd h ξ₁ n).tsum_add (summable_discreteGreenFwd h ξ₂ n),
    (summable_discreteGreenBwd h ξ₁ n).tsum_add (summable_discreteGreenBwd h ξ₂ n)]
  abel

private lemma discreteGreenSeq_smul {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (c : ℝ) (ξ : ℤ →ᵇ E) (n : ℤ) :
    discreteGreenSeq T P (c • ξ) n = c • discreteGreenSeq T P ξ n := by
  let S : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  rw [discreteGreenSeq, discreteGreenSeq,
    show (fun k : ℕ ↦ (T ^ k) (P ((c • ξ) (n - k)))) =
      (⇑S ∘ fun k : ℕ ↦ (T ^ k) (P (ξ (n - k)))) by funext k; simp [S],
    show (fun k : ℕ ↦
      (T.symm ^ (k + 1)) ((c • ξ) (n + (k + 1 : ℕ)) - P ((c • ξ) (n + (k + 1 : ℕ))))) =
      (⇑S ∘ fun k : ℕ ↦ (T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ))))) by
      funext k; simp [S, smul_sub],
    ((summable_discreteGreenFwd h ξ n).hasSum.map S S.continuous).tsum_eq,
    ((summable_discreteGreenBwd h ξ n).hasSum.map S S.continuous).tsum_eq]
  simp [S, smul_sub]

/-- Two-sided discrete hyperbolic Green's operator `𝓖_{T, P} : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)`. -/
@[expose] noncomputable def discreteGreenCLM {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (discreteGreenSeq T P ξ) (C * (1 + lam) / (1 - lam) * ‖ξ‖) (norm_discreteGreenSeq_le h ξ)
      map_add' := fun ξ₁ ξ₂ ↦ by ext n; exact discreteGreenSeq_add h ξ₁ ξ₂ n
      map_smul' := fun c ξ ↦ by ext n; exact discreteGreenSeq_smul h c ξ n }
    (C * (1 + lam) / (1 - lam))
    fun ξ ↦ (BoundedContinuousFunction.norm_le (mul_nonneg (div_nonneg
      (mul_nonneg (by linarith [h.one_le_const]) (by linarith [h.rate_pos]))
      (sub_nonneg.mpr h.rate_lt_one.le)) (norm_nonneg ξ))).mpr (norm_discreteGreenSeq_le h ξ)

@[simp, grind =] lemma discreteGreenCLM_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) (n : ℤ) :
    discreteGreenCLM h ξ n = discreteGreenSeq T P ξ n := rfl

/-- Operator-norm bound `‖discreteGreenCLM h‖ ≤ C * (1 + lam) / (1 - lam)`. -/
theorem norm_discreteGreenCLM_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    ‖discreteGreenCLM h‖ ≤ C * (1 + lam) / (1 - lam) :=
  LinearMap.mkContinuous_norm_le _
    (div_nonneg (mul_nonneg (by linarith [h.one_le_const]) (by linarith [h.rate_pos]))
      (sub_nonneg.mpr h.rate_lt_one.le)) _

/-- Pointwise supremum-norm bound `‖discreteGreenCLM h ξ‖ ≤ C * (1 + lam) / (1 - lam) * ‖ξ‖`. -/
theorem norm_discreteGreenCLM_apply_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) :
    ‖discreteGreenCLM h ξ‖ ≤ C * (1 + lam) / (1 - lam) * ‖ξ‖ :=
  ((discreteGreenCLM h).le_opNorm ξ).trans
    (mul_le_mul_of_nonneg_right (norm_discreteGreenCLM_le h) (norm_nonneg ξ))

omit [CompleteSpace E] in
private lemma matherAdaptedNorm_sum_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (s : Finset ℕ) (g : ℕ → E) :
    matherAdaptedNorm T P ρ (∑ k ∈ s, g k) ≤ ∑ k ∈ s, matherAdaptedNorm T P ρ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matherAdaptedNorm_add_le h hρ _ _).trans (add_le_add_right ih _)

omit [CompleteSpace E] in
private lemma matherAdaptedNorm_tsum_le_geometric {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (hρ1 : ρ < 1) {M : ℝ} (hM : 0 ≤ M)
    {g : ℕ → E} (hg_sum : Summable g)
    (hg_le : ∀ k : ℕ, matherAdaptedNorm T P ρ (g k) ≤ ρ ^ k * M) :
    matherAdaptedNorm T P ρ (∑' k : ℕ, g k) ≤ (1 - ρ)⁻¹ * M := by
  have hρ0 : 0 ≤ ρ := (h.rate_pos.trans_le hρ).le
  have hgeom : Summable fun k : ℕ ↦ ρ ^ k * M :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_right M
  have htend : Filter.Tendsto (fun s : Finset ℕ ↦ matherAdaptedNorm T P ρ (∑ k ∈ s, g k))
      Filter.atTop (𝓝 (matherAdaptedNorm T P ρ (∑' k : ℕ, g k))) :=
    ((continuous_matherAdaptedNorm h hρ).tendsto _).comp hg_sum.hasSum
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun s ↦ ?_)
  calc matherAdaptedNorm T P ρ (∑ k ∈ s, g k)
      ≤ ∑ k ∈ s, matherAdaptedNorm T P ρ (g k) := matherAdaptedNorm_sum_le h hρ s g
    _ ≤ ∑ k ∈ s, ρ ^ k * M := Finset.sum_le_sum fun k _ ↦ hg_le k
    _ ≤ ∑' k : ℕ, ρ ^ k * M := hgeom.sum_le_tsum s (fun k _ ↦ mul_nonneg (pow_nonneg hρ0 k) hM)
    _ = (1 - ρ)⁻¹ * M := by rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]

/-- Pointwise Mather-norm bound on `discreteGreenCLM h ξ n` for `lam ≤ ρ < 1`:
if `matherAdaptedNorm T P ρ (ξ m) ≤ M` for all `m : ℤ`, then
`matherAdaptedNorm T P ρ (discreteGreenCLM h ξ n) ≤ (1 - ρ)⁻¹ * M`. -/
theorem matherAdaptedNorm_discreteGreenCLM_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam ρ : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (hρ : lam ≤ ρ) (hρ1 : ρ < 1)
    (ξ : ℤ →ᵇ E) {M : ℝ} (hM : 0 ≤ M)
    (hξ : ∀ m : ℤ, matherAdaptedNorm T P ρ (ξ m) ≤ M) (n : ℤ) :
    matherAdaptedNorm T P ρ (discreteGreenCLM h ξ n) ≤ (1 - ρ)⁻¹ * M := by
  have hρ0 : 0 ≤ ρ := (h.rate_pos.trans_le hρ).le
  let fwd : ℕ → E := fun k ↦ (T ^ k) (P (ξ (n - k)))
  let bwd : ℕ → E := fun k ↦ (T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ))))
  have hfwd_sum : Summable fwd := summable_discreteGreenFwd h ξ n
  have hbwd_sum : Summable bwd := summable_discreteGreenBwd h ξ n
  have hη_eq : discreteGreenCLM h ξ n = (∑' k : ℕ, fwd k) - ∑' k : ℕ, bwd k := rfl
  have hP_fwd : P (∑' k : ℕ, fwd k) = ∑' k : ℕ, fwd k := by
    rw [← (hfwd_sum.hasSum.map P P.continuous).tsum_eq]
    refine congrArg tsum (funext fun k ↦ ?_)
    dsimp [fwd]; rw [← h.pow_proj_apply, idempotent_apply_self h.isIdempotentElem]
  have hP_bwd : P (∑' k : ℕ, bwd k) = 0 := by
    rw [← (hbwd_sum.hasSum.map P P.continuous).tsum_eq]
    have hzero : (fun k : ℕ ↦ P (bwd k)) = fun _ ↦ (0 : E) := by
      ext k; dsimp [bwd]
      rw [← h.symm_pow_proj_apply, idempotent_apply_sub_self h.isIdempotentElem, map_zero]
    change ∑' k : ℕ, P (bwd k) = 0; rw [hzero, tsum_zero]
  have hP_η : P (discreteGreenCLM h ξ n) = ∑' k : ℕ, fwd k := by
    rw [hη_eq, map_sub, hP_fwd, hP_bwd, sub_zero]
  have hQ_η : discreteGreenCLM h ξ n - P (discreteGreenCLM h ξ n) = -∑' k : ℕ, bwd k := by
    rw [hP_η, hη_eq]; abel
  have hfwd_bd : matherAdaptedNorm T P ρ (∑' k : ℕ, fwd k) ≤ (1 - ρ)⁻¹ * M :=
    matherAdaptedNorm_tsum_le_geometric h hρ hρ1 hM hfwd_sum fun k ↦
      (matherAdaptedNorm_pow_proj_le h hρ k (ξ (n - k))).trans <|
        mul_le_mul_of_nonneg_left
          ((matherAdaptedNorm_proj_le T h.isIdempotentElem ρ _).trans (hξ (n - k)))
          (pow_nonneg hρ0 k)
  have hbwd_bd : matherAdaptedNorm T P ρ (∑' k : ℕ, bwd k) ≤ (1 - ρ)⁻¹ * M := by
    refine matherAdaptedNorm_tsum_le_geometric h hρ hρ1 hM hbwd_sum fun k ↦ ?_
    have hpow : ρ ^ (k + 1) ≤ ρ ^ k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ0 k) hρ1.le
    calc matherAdaptedNorm T P ρ (bwd k)
        ≤ ρ ^ (k + 1) * matherAdaptedNorm T P ρ
            (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ)))) :=
          matherAdaptedNorm_symm_pow_sub_proj_le h hρ (k + 1) _
      _ ≤ ρ ^ (k + 1) * matherAdaptedNorm T P ρ (ξ (n + (k + 1 : ℕ))) :=
          mul_le_mul_of_nonneg_left (matherAdaptedNorm_sub_proj_le T h.isIdempotentElem ρ _)
            (pow_nonneg hρ0 (k + 1))
      _ ≤ ρ ^ (k + 1) * M := mul_le_mul_of_nonneg_left (hξ _) (pow_nonneg hρ0 (k + 1))
      _ ≤ ρ ^ k * M := mul_le_mul_of_nonneg_right hpow hM
  rw [matherAdaptedNorm_eq_max_proj T h.isIdempotentElem, hQ_η, hP_η, matherAdaptedNorm_neg]
  exact max_le hfwd_bd hbwd_bd

/-- Right-inverse identity `discreteDiffCLM T (discreteGreenCLM h ξ) = ξ`. -/
@[simp] theorem discreteDiffCLM_discreteGreenCLM {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) :
    discreteDiffCLM T (discreteGreenCLM h ξ) = ξ := by
  ext n
  rw [discreteDiffCLM_apply, discreteGreenCLM_apply, discreteGreenCLM_apply]
  have hTf : T (∑' k : ℕ, (T ^ k) (P (ξ (n - 1 - k)))) =
      ∑' k : ℕ, (T ^ (k + 1)) (P (ξ (n - (k + 1 : ℕ)))) :=
    (((summable_discreteGreenFwd h ξ (n - 1)).hasSum.map (T : E →L[ℝ] E)
      (T : E →L[ℝ] E).continuous).tsum_eq.symm).trans (tsum_congr fun k ↦ by
      rw [Function.comp_apply, ContinuousLinearEquiv.coe_coe, ← cle_pow_succ_apply,
        show n - 1 - (k : ℤ) = n - ((k + 1 : ℕ) : ℤ) by push_cast; ring])
  have hsb_map := (summable_discreteGreenBwd h ξ (n - 1)).hasSum.map (T : E →L[ℝ] E)
    (T : E →L[ℝ] E).continuous
  have hterm : (⇑(T : E →L[ℝ] E) ∘ fun j : ℕ ↦
      (T.symm ^ (j + 1)) (ξ (n - 1 + (j + 1 : ℕ)) - P (ξ (n - 1 + (j + 1 : ℕ))))) =
      fun k : ℕ ↦ (T.symm ^ k) (ξ (n + k) - P (ξ (n + k))) := funext fun k ↦ by
    rw [Function.comp_apply, ContinuousLinearEquiv.coe_coe, cle_pow_succ_apply,
      T.apply_symm_apply, show n - 1 + ((k + 1 : ℕ) : ℤ) = n + (k : ℤ) by push_cast; ring]
  have hTb : T (∑' k : ℕ,
      (T.symm ^ (k + 1)) (ξ (n - 1 + (k + 1 : ℕ)) - P (ξ (n - 1 + (k + 1 : ℕ))))) =
      (ξ n - P (ξ n)) +
        ∑' k : ℕ, (T.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - P (ξ (n + (k + 1 : ℕ)))) := by
    have hmap : T (∑' k : ℕ, _) = ∑' k : ℕ, (⇑(T : E →L[ℝ] E) ∘ _) k := hsb_map.tsum_eq.symm
    have hshift : Summable fun k : ℕ ↦ (T.symm ^ k) (ξ (n + k) - P (ξ (n + k))) :=
      hterm ▸ ⟨_, hsb_map⟩
    rw [hmap, hterm, hshift.tsum_eq_zero_add, cle_pow_zero_apply, Nat.cast_zero, add_zero]
  have hsplit_f : (∑' k : ℕ, (T ^ k) (P (ξ (n - k)))) =
      P (ξ n) + ∑' k : ℕ, (T ^ (k + 1)) (P (ξ (n - (k + 1 : ℕ)))) := by
    rw [(summable_discreteGreenFwd h ξ n).tsum_eq_zero_add, cle_pow_zero_apply, Nat.cast_zero,
      sub_zero]
  rw [discreteGreenSeq, discreteGreenSeq, map_sub, hTf, hTb, hsplit_f]; abel

/-- Left-inverse identity `discreteGreenCLM h (discreteDiffCLM T η) = η`. -/
@[simp] theorem discreteGreenCLM_discreteDiffCLM {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (η : ℤ →ᵇ E) :
    discreteGreenCLM h (discreteDiffCLM T η) = η :=
  h.injective_discreteDiffCLM (discreteDiffCLM_discreteGreenCLM h (discreteDiffCLM T η))

/-- Continuous linear equivalence `(ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E)` inverting `discreteDiffCLM T`. -/
@[expose] noncomputable def discreteGreenCLE {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : (ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (discreteDiffCLM T) (discreteGreenCLM h)
    (ContinuousLinearMap.ext (discreteDiffCLM_discreteGreenCLM h))
    (ContinuousLinearMap.ext (discreteGreenCLM_discreteDiffCLM h))

@[simp] lemma discreteGreenCLE_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (η : ℤ →ᵇ E) :
    discreteGreenCLE h η = discreteDiffCLM T η := rfl

@[simp] lemma discreteGreenCLE_symm_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) :
    (discreteGreenCLE h).symm ξ = discreteGreenCLM h ξ := rfl

/-- Unique solvability of `∀ n : ℤ, η n - T (η (n - 1)) = ξ n` in `ℤ →ᵇ E`. -/
theorem existsUnique_bounded_discreteDiff_eq {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (ξ : ℤ →ᵇ E) :
    ∃! η : ℤ →ᵇ E, ∀ n : ℤ, η n - T (η (n - 1)) = ξ n := by
  refine ⟨discreteGreenCLM h ξ, fun n ↦ ?_, fun η hη ↦ ?_⟩
  · simpa only [discreteDiffCLM_apply] using
      DFunLike.congr_fun (discreteDiffCLM_discreteGreenCLM h ξ) n
  · have hdiff : discreteDiffCLM T η = ξ := BoundedContinuousFunction.ext hη
    rw [← hdiff, discreteGreenCLM_discreteDiffCLM]

private lemma discreteGreenCLM_const_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (w : E) (n : ℤ) :
    discreteGreenCLM h (BoundedContinuousFunction.const ℤ w) n =
      (∑' k : ℕ, (T ^ k) (P w)) - ∑' k : ℕ, (T.symm ^ (k + 1)) (w - P w) := by
  simp only [discreteGreenCLM_apply, discreteGreenSeq, BoundedContinuousFunction.const_apply]

/-- Continuous linear automorphism `I - T : E ≃L[ℝ] E` under `HasDiscreteDichotomyWith`. -/
noncomputable def idSubCLE {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E))
    (LinearMap.mkContinuous
      { toFun := fun w ↦ discreteGreenCLM h (BoundedContinuousFunction.const ℤ w) 0
        map_add' := fun w₁ w₂ ↦ by
          rw [show BoundedContinuousFunction.const ℤ (w₁ + w₂) =
            BoundedContinuousFunction.const ℤ w₁ + BoundedContinuousFunction.const ℤ w₂ from rfl,
            map_add, add_apply]
        map_smul' := fun c w ↦ by
          rw [show BoundedContinuousFunction.const ℤ (c • w) =
            c • BoundedContinuousFunction.const ℤ w from rfl, map_smul, smul_apply,
            RingHom.id_apply] }
      (C * (1 + lam) / (1 - lam)) fun w ↦
      ((discreteGreenCLM h (BoundedContinuousFunction.const ℤ w)).norm_coe_le_norm 0).trans
        ((norm_discreteGreenCLM_apply_le h _).trans_eq (by simp)))
    (ContinuousLinearMap.ext fun w ↦ by
      have h0 := DFunLike.congr_fun
        (discreteDiffCLM_discreteGreenCLM h (BoundedContinuousFunction.const ℤ w)) 0
      rwa [discreteDiffCLM_apply, zero_sub, discreteGreenCLM_const_apply,
        ← discreteGreenCLM_const_apply h w 0, BoundedContinuousFunction.const_apply] at h0)
    (ContinuousLinearMap.ext fun w ↦ by
      have h0 := DFunLike.congr_fun
        (discreteGreenCLM_discreteDiffCLM h (BoundedContinuousFunction.const ℤ w)) 0
      rwa [show discreteDiffCLM T (BoundedContinuousFunction.const ℤ w) =
        BoundedContinuousFunction.const ℤ (w - T w) by ext n; simp] at h0)

@[simp] lemma idSubCLE_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (v : E) : idSubCLE h v = v - T v := by
  change (ContinuousLinearMap.id ℝ E - (T : E →L[ℝ] E)) v = v - T v
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]

/-- Explicit Neumann-type forward/backward series formula for `(I - T)⁻¹ w`. -/
theorem idSubCLE_symm_apply {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (w : E) :
    (idSubCLE h).symm w =
      (∑' k : ℕ, (T ^ k) (P w)) - ∑' k : ℕ, (T.symm ^ (k + 1)) (w - P w) :=
  discreteGreenCLM_const_apply h w 0

/-- Norm bound `‖(idSubCLE h).symm w‖ ≤ C * (1 + lam) / (1 - lam) * ‖w‖` on `(I - T)⁻¹ w`. -/
theorem norm_idSubCLE_symm_apply_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) (w : E) :
    ‖(idSubCLE h).symm w‖ ≤ C * (1 + lam) / (1 - lam) * ‖w‖ :=
  ((discreteGreenCLM h (BoundedContinuousFunction.const ℤ w)).norm_coe_le_norm 0).trans
    ((norm_discreteGreenCLM_apply_le h _).trans_eq
      (by rw [BoundedContinuousFunction.norm_const_eq]))

/-- Operator-norm bound `‖((idSubCLE h).symm : E →L[ℝ] E)‖ ≤ C * (1 + lam) / (1 - lam)`. -/
theorem norm_idSubCLE_symm_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) :
    ‖((idSubCLE h).symm : E →L[ℝ] E)‖ ≤ C * (1 + lam) / (1 - lam) :=
  ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg (by linarith [h.one_le_const]) (by linarith [h.rate_pos]))
      (sub_nonneg.mpr h.rate_lt_one.le)) (norm_idSubCLE_symm_apply_le h)

end DiscreteGreenBanach

/-! ### Section 4: Hyperbolic scaling model and nontrivial separation witnesses -/
section Witnesses

/-- Hyperbolic scaling automorphism `(x, y) ↦ (α • x, α⁻¹ • y)` on `F × F` for `α ≠ 0`. -/
@[expose] noncomputable def hyperbolicScaleCLE (F : Type*) [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} (hα : α ≠ 0) : (F × F) ≃L[ℝ] (F × F) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 α hα)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 α hα)⁻¹)

@[simp, grind =]
lemma hyperbolicScaleCLE_apply (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : α ≠ 0) (p : F × F) : hyperbolicScaleCLE F hα p = (α • p.1, α⁻¹ • p.2) := rfl

@[simp, grind =]
lemma hyperbolicScaleCLE_symm_apply (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : α ≠ 0) (p : F × F) :
    (hyperbolicScaleCLE F hα).symm p = (α⁻¹ • p.1, α • p.2) :=
  (hyperbolicScaleCLE F hα).injective <| by
    rw [(hyperbolicScaleCLE F hα).apply_symm_apply, hyperbolicScaleCLE_apply]
    ext <;> simp [smul_smul, mul_inv_cancel₀ hα, inv_mul_cancel₀ hα]

/-- For `0 < α < 1`, `hyperbolicScaleCLE F` admits a discrete dichotomy with constant `1` and rate
`α` along `(inl ℝ F F).comp (fst ℝ F F)`. -/
theorem hasDiscreteDichotomyWith_hyperbolicScaleCLE (F : Type*) [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDiscreteDichotomyWith (hyperbolicScaleCLE F hα0.ne')
      ((ContinuousLinearMap.inl ℝ F F).comp (ContinuousLinearMap.fst ℝ F F)) 1 α := by
  set P : F × F →L[ℝ] F × F := (ContinuousLinearMap.inl ℝ F F).comp (ContinuousLinearMap.fst ℝ F F)
  have hComm : Commute ((hyperbolicScaleCLE F hα0.ne' : (F × F) ≃L[ℝ] F × F) :
      F × F →L[ℝ] F × F) P := ContinuousLinearMap.ext fun p ↦ by
    change (α • p.1, α⁻¹ • (0 : F)) = (α • p.1, 0); rw [smul_zero]
  have hpow : ∀ n : ℕ, (∀ x : F, ((hyperbolicScaleCLE F hα0.ne') ^ n) (x, 0) = (α ^ n • x, 0)) ∧
      (∀ y : F, ((hyperbolicScaleCLE F hα0.ne').symm ^ n) (0, y) = (0, α ^ n • y)) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ ↦ by rw [cle_pow_zero_apply, pow_zero, one_smul],
        fun _ ↦ by rw [cle_pow_zero_apply, pow_zero, one_smul]⟩
    | succ n ih => exact ⟨fun x ↦ by rw [cle_pow_succ_apply, ih.1, hyperbolicScaleCLE_apply,
        smul_zero, smul_smul, pow_succ'], fun y ↦ by rw [cle_pow_succ_apply, ih.2,
        hyperbolicScaleCLE_symm_apply, smul_zero, smul_smul, pow_succ']⟩
  refine ⟨ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl, hComm, le_rfl, hα0, hα1,
    fun n p ↦ ?_, fun n p ↦ ?_⟩
  · rw [show P p = (p.1, 0) from rfl, (hpow n).1, Prod.norm_def, norm_zero, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα0.le n), max_eq_left (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) (pow_nonneg hα0.le n)
  · rw [show p - P p = (0, p.2) from Prod.ext (sub_self p.1) (sub_zero p.2), (hpow n).2,
      Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα0.le n),
      max_eq_right (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (pow_nonneg hα0.le n)

/-- Existential discrete exponential dichotomy of `Dynamics.hyperbolicScaleCLE` for `0 < α < 1`. -/
theorem hasDiscreteDichotomy_hyperbolicScaleCLE (F : Type*) [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDiscreteDichotomy (hyperbolicScaleCLE F hα0.ne') :=
  (hasDiscreteDichotomyWith_hyperbolicScaleCLE F hα0 hα1).hasDiscreteDichotomy

/-- On any nontrivial real normed space `F`, `refl ℝ F` has no discrete dichotomy. -/
theorem not_hasDiscreteDichotomy_refl
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ¬ HasDiscreteDichotomy (ContinuousLinearEquiv.refl ℝ F) := by
  rintro ⟨P, C, lam, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hrefl : ContinuousLinearEquiv.refl ℝ F = (1 : F ≃L[ℝ] F) := rfl
  exact hv (h.eq_zero_of_isBounded_twoSidedOrbit
    (Metric.isBounded_range_iff.mpr ⟨0, fun m n ↦ by rw [hrefl, one_zpow, one_zpow, dist_self]⟩))

/-- On any nontrivial real normed space `F`, `refl ℝ F` admits no discrete dichotomy with any
projection `P`, constant `C`, and rate `lam`. -/
theorem not_hasDiscreteDichotomyWith_refl
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    (P : F →L[ℝ] F) (C lam : ℝ) :
    ¬ HasDiscreteDichotomyWith (ContinuousLinearEquiv.refl ℝ F) P C lam :=
  fun h ↦ not_hasDiscreteDichotomy_refl F h.hasDiscreteDichotomy

/-- Non-vacuity witness: `F × F` is nontrivial and carries an automorphism with a dichotomy. -/
theorem exists_nontrivial_hasDiscreteDichotomy (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] :
    Nontrivial (F × F) ∧ ∃ T : (F × F) ≃L[ℝ] (F × F), HasDiscreteDichotomy T :=
  ⟨inferInstance, hyperbolicScaleCLE F (by norm_num : (1 / 2 : ℝ) ≠ 0),
    hasDiscreteDichotomy_hyperbolicScaleCLE F (by norm_num) (by norm_num)⟩

/-- Non-tautology witness: every nontrivial normed space `F` has a non-hyperbolic automorphism. -/
theorem exists_nontrivial_not_hasDiscreteDichotomy (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] :
    ∃ T : F ≃L[ℝ] F, ¬ HasDiscreteDichotomy T :=
  ⟨ContinuousLinearEquiv.refl ℝ F, not_hasDiscreteDichotomy_refl F⟩

/-- Non-tautology witness for `HasDiscreteDichotomyWith` on any nontrivial real normed space `F`. -/
theorem exists_nontrivial_not_hasDiscreteDichotomyWith (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] :
    ∃ T : F ≃L[ℝ] F, ∀ (P : F →L[ℝ] F) (C lam : ℝ), ¬ HasDiscreteDichotomyWith T P C lam :=
  ⟨ContinuousLinearEquiv.refl ℝ F, not_hasDiscreteDichotomyWith_refl F⟩

end Witnesses

end Dynamics
