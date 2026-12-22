/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.Complex.Fuchsian.Jorgensen
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.GroupTheory.FreeGroup.PingPong
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Two-generator free subgroups of torsion-free Fuchsian groups

Every two non-commuting elements of a discrete torsion-free subgroup
$\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ freely generate a rank-two free subgroup
(`FreeGroup.lift ![g₁, g₂]` is injective).

## Main declarations

* `Fuchsian.two_le_abs_trace_of_discrete_torsionFree`: `2 ≤ |trace A|` for lifts in `Γ`.
* `Fuchsian.trace_commutatorElement_ne_two_of_discrete_noncomm`: `trace ⁅A, B⁆ ≠ 2`.
* `Fuchsian.injective_freeGroupLift_of_two_le_trace_of_trace_mul_le_neg_two`: ping-pong (`≤ -2`).
* `Fuchsian.injective_freeGroupLift_of_trace_commutatorElement_le_neg_two`: four-arc ping-pong.
* `Fuchsian.injective_freeGroupLift_of_discrete_torsionFree_noncomm`: main freeness theorem.
* `Fuchsian.not_injective_freeGroupLift_psl2z`: sharpness counterexample in `PSL(2, ℤ)`.

## Source correspondence

* Standalone Layer 3 Fuchsian group theory via the Fricke–Nielsen–Klein ping-pong method (Beardon,
  *The Geometry of Discrete Groups*, §5.4, §8; Katok, *Fuchsian Groups*, §2.4; Purzitsky 1972).
-/

public section
noncomputable section

open Filter MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation transvection)
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom)
open scoped MatrixGroups Pointwise commutatorElement

namespace Fuchsian

private abbrev tr (A : SL(2, ℝ)) : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ).trace

private lemma tr_neg (A : SL(2, ℝ)) : tr (-A) = -tr A := by simp [tr]

private lemma tr_conj (P A : SL(2, ℝ)) : tr (P * A * P⁻¹) = tr A :=
  Matrix.SpecialLinearGroup.trace_mul_mul_inv P A

private lemma tr_inv (A : SL(2, ℝ)) : tr A⁻¹ = tr A := by
  simp [tr, Matrix.trace_fin_two, Matrix.adjugate_fin_two, add_comm]

private lemma tr_comm_swap (A B : SL(2, ℝ)) : tr ⁅B, A⁆ = tr ⁅A, B⁆ := by
  rw [show ⁅B, A⁆ = ⁅A, B⁆⁻¹ by simp [commutatorElement_def]; group, tr_inv]

private lemma tr_comm_inv_right (A B : SL(2, ℝ)) : tr ⁅A, B⁻¹⁆ = tr ⁅A, B⁆ := by
  rw [show ⁅A, B⁻¹⁆ = B⁻¹ * ⁅B, A⁆ * (B⁻¹)⁻¹ by simp [commutatorElement_def]; group,
    tr_conj, tr_comm_swap]

private lemma tr_comm_mul_left (A B : SL(2, ℝ)) : tr ⁅A, A * B⁆ = tr ⁅A, B⁆ := by
  rw [show ⁅A, A * B⁆ = A * ⁅A, B⁆ * A⁻¹ by simp [commutatorElement_def]; group, tr_conj]

private lemma det_eq (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.det_coe; rwa [Matrix.det_fin_two] at h

private lemma tr_mul_add_tr_mul_inv (A B : SL(2, ℝ)) :
    tr (A * B) + tr (A * B⁻¹) = tr A * tr B := by
  simp only [tr, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]; ring

private lemma tr_dilation_mul (s : ℝ) (B : SL(2, ℝ)) :
    tr (dilation s * B) = Real.exp (s / 2) * B 0 0 + (Real.exp (s / 2))⁻¹ * B 1 1 := by
  rw [tr, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp [Real.exp_neg]

private lemma neg_of_dilation_mul_le {p s l : ℝ} (hl : 1 < l) (hps : 2 ≤ p + s)
    (hAB : l * p + l⁻¹ * s ≤ -2) : p < 0 := by
  have h1 : (l - l⁻¹) * p = (l * p + l⁻¹ * s) - l⁻¹ * (p + s) := by ring
  have h2 : 0 < l - l⁻¹ := by rw [sub_pos, inv_lt_iff_one_lt_mul₀ (by linarith)]; nlinarith
  nlinarith [show 0 < l⁻¹ * (p + s) by positivity]

private def slS : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S

private lemma slS_conj_dilation (s : ℝ) : slS * dilation s * slS⁻¹ = dilation (-s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slS, ModularGroup.coe_S, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, neg_div]

private lemma slS_conj_inv_apply (M : SL(2, ℝ)) :
    (slS * M⁻¹ * slS⁻¹ : SL(2, ℝ)) 0 0 = M 0 0 ∧ (slS * M⁻¹ * slS⁻¹ : SL(2, ℝ)) 1 1 = M 1 1 ∧
      (slS * M⁻¹ * slS⁻¹ : SL(2, ℝ)) 1 0 = M 0 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [slS, ModularGroup.coe_S, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]

private lemma tr_comm_conj_of_mk_eq {P A B D : SL(2, ℝ)}
    (hPA : ((P * A * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = D) : tr ⁅D, P * B * P⁻¹⁆ = tr ⁅A, B⁆ := by
  rw [← tr_conj P ⁅A, B⁆, ← show ⁅P * A * P⁻¹, P * B * P⁻¹⁆ = P * ⁅A, B⁆ * P⁻¹ by
    simp only [commutatorElement_def]; group]
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.1 hPA.symm with h | h <;>
    simp [h, commutatorElement_def]

private lemma injective_lift_conj_mk {P A B : SL(2, ℝ)} :
    Function.Injective (FreeGroup.lift
        ![((P * A * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)), ((P * B * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ))]) ↔
      Function.Injective (FreeGroup.lift ![(A : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  let e := MulAut.conj (P : PSL(2, ℝ))
  rw [show FreeGroup.lift ![((P * A * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)),
      ((P * B * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ))] =
      e.toMonoidHom.comp (FreeGroup.lift ![(A : PSL(2, ℝ)), (B : PSL(2, ℝ))]) by
    ext i; fin_cases i <;> simp [e, MulAut.conj_apply], MonoidHom.coe_comp]
  exact ⟨Function.Injective.of_comp, fun h ↦ e.injective.comp h⟩

private lemma injective_lift_comp_equiv {G : Type*} [Group G]
    (e : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) {g₁ g₂ h₁ h₂ : G}
    (hc : FreeGroup.lift ![h₁, h₂] = (FreeGroup.lift ![g₁, g₂]).comp e.toMonoidHom) :
    Function.Injective (FreeGroup.lift ![h₁, h₂]) ↔ Function.Injective (FreeGroup.lift ![g₁, g₂]) :=
  hc ▸ ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective, (·.comp e.injective)⟩

private lemma injective_lift_swap {G : Type*} [Group G] (g₁ g₂ : G) :
    Function.Injective (FreeGroup.lift ![g₂, g₁]) ↔ Function.Injective (FreeGroup.lift ![g₁, g₂]) :=
  injective_lift_comp_equiv (FreeGroup.freeGroupCongr (.swap 0 1)) (by ext i; fin_cases i <;> simp)

private lemma injective_lift_inv_right {G : Type*} [Group G] (g₁ g₂ : G) :
    Function.Injective (FreeGroup.lift ![g₁, g₂⁻¹]) ↔
      Function.Injective (FreeGroup.lift ![g₁, g₂]) := by
  let φ := FreeGroup.lift ![FreeGroup.of (0 : Fin 2), (FreeGroup.of 1)⁻¹]
  have h : φ.comp φ = .id _ := by ext i; fin_cases i <;> simp [φ]
  exact injective_lift_comp_equiv (φ.toMulEquiv φ h h) (by ext i; fin_cases i <;> simp [φ])

private lemma injective_lift_inv_both {G : Type*} [Group G] (g₁ g₂ : G) :
    Function.Injective (FreeGroup.lift ![g₁⁻¹, g₂⁻¹]) ↔
      Function.Injective (FreeGroup.lift ![g₁, g₂]) := by
  rw [injective_lift_inv_right, injective_lift_swap, injective_lift_inv_right, injective_lift_swap]

private lemma injective_lift_mul_left {G : Type*} [Group G] (g₁ g₂ : G) :
    Function.Injective (FreeGroup.lift ![g₁, g₁ * g₂]) ↔
      Function.Injective (FreeGroup.lift ![g₁, g₂]) := by
  let φ := FreeGroup.lift ![FreeGroup.of (0 : Fin 2), FreeGroup.of 0 * FreeGroup.of 1]
  let ψ := FreeGroup.lift ![FreeGroup.of (0 : Fin 2), (FreeGroup.of 0)⁻¹ * FreeGroup.of 1]
  exact injective_lift_comp_equiv (MonoidHom.toMulEquiv φ ψ (by ext i; fin_cases i <;> simp [φ, ψ])
    (by ext i; fin_cases i <;> simp [φ, ψ])) (by ext i; fin_cases i <;> simp [φ])

private lemma exists_conj_dilation_pos {A : SL(2, ℝ)} (htr : 2 < |tr A|) :
    ∃ (P : SL(2, ℝ)) (s₀ : ℝ), 0 < s₀ ∧
      ((P * A * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = (dilation s₀ : PSL(2, ℝ)) := by
  obtain ⟨g, s, hs, hAg⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨P, hP⟩ := QuotientGroup.mk_surjective (TauCeti.pslS * g⁻¹)
    refine ⟨P, -s, neg_pos.mpr hneg, ?_⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hP, hAg,
      show TauCeti.pslS * g⁻¹ * (g * (dilation s : PSL(2, ℝ)) * g⁻¹) * (TauCeti.pslS * g⁻¹)⁻¹ =
        TauCeti.pslS * (dilation s : PSL(2, ℝ)) * TauCeti.pslS by
        simp only [mul_inv_rev, TauCeti.pslS_inv]; group]
    exact TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS s
  · obtain ⟨P, hP⟩ := QuotientGroup.mk_surjective g⁻¹; refine ⟨P, s, hpos, ?_⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hP, hAg]; group

/-- Every lift `A ∈ SL(2, ℝ)` of an element of a discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)`
satisfies `2 ≤ |trace A|`: an element with `|trace A| < 2` is elliptic, hence fixes a point of `ℍ`
whose stabilizer in `Γ` is finite by proper discontinuity, contradicting torsion-freeness. -/
theorem two_le_abs_trace_of_discrete_torsionFree (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) : 2 ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  by_contra hlt; push Not at hlt
  have hellA : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
    (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt
  let z : ℍ := UpperHalfPlane.fixedPt _ hellA
  have hAz : (A : PSL(2, ℝ)) • z = z := UpperHalfPlane.pslMk_smul A z ▸
    (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hellA).2 rfl
  let x : stabilizer Γ z := ⟨⟨(A : PSL(2, ℝ)), hA⟩, hAz⟩
  have hpow : (A : PSL(2, ℝ)) ^ orderOf x = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
      congrArg (fun q : stabilizer Γ z ↦ ((q : Γ) : PSL(2, ℝ))) (pow_orderOf_eq_one x)
  have hA1 := htf _ hA (orderOf x) (orderOf_pos x) hpow
  rw [QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hA1
  rcases hA1 with rfl | rfl <;> norm_num [Matrix.trace_fin_two] at hlt

private lemma false_of_dilation_mem_of_upperTri {Γ' : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ']
    {s : ℝ} (hs : s ≠ 0) (hD : (dilation s : PSL(2, ℝ)) ∈ Γ')
    {X : SL(2, ℝ)} (hX : (X : PSL(2, ℝ)) ∈ Γ') (h10 : X 1 0 = 0) (h01 : X 0 1 ≠ 0) : False := by
  open Matrix.SpecialLinearGroup in
  let C : SL(2, ℝ) := ⁅dilation s, X⁆; set w : ℝ := (Real.exp s - 1) * X 0 0 * X 0 1
  have hCmem : (C : PSL(2, ℝ)) ∈ Γ' := by
    simp only [C, commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact Γ'.mul_mem (Γ'.mul_mem (Γ'.mul_mem hD hX) (Γ'.inv_mem hD)) (Γ'.inv_mem hX)
  have hdetX : X 0 0 * X 1 1 = 1 := by have h := det_eq X; rw [h10] at h; linarith
  have hCeq : C = transvection (zero_ne_one' (Fin 2)) w := by
    have hmul : C = dilation s * X * dilation (-s) * X⁻¹ := by
      simp [C, commutatorElement_def, dilation_inv]
    refine Subtype.ext (Matrix.ext <| Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
      rw [hmul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [dilation_conj_apply_zero_zero, dilation_conj_apply_zero_one,
        dilation_conj_apply_one_zero, dilation_conj_apply_one_one, transvection_coe, h10, hdetX,
        w] <;> [ring; linarith]
  have hw_ne : w ≠ 0 := mul_ne_zero (mul_ne_zero
    (by rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact hs)
    (left_ne_zero_of_mul_eq_one hdetX)) h01
  let ε : ℤ := if 0 < s then -1 else 1; have hεs : (ε : ℝ) * s = -|s| := by
    by_cases hp : 0 < s
    · simp [ε, hp, abs_of_pos hp]
    · simp [ε, hp, abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) hs)]
  let M (n : ℕ) : SL(2, ℝ) := dilation ((n * ε : ℤ) * s) * C * dilation (-((n * ε : ℤ) * s))
  have hMmem : ∀ n, (M n : PSL(2, ℝ)) ∈ Γ' := fun n ↦ by
    have hpow : (dilation ((n * ε : ℤ) * s) : PSL(2, ℝ)) ∈ Γ' := by
      rw [← dilation_zpow, QuotientGroup.mk_zpow]; exact Γ'.zpow_mem hD _
    simp only [M, ← dilation_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact Γ'.mul_mem (Γ'.mul_mem hpow hCmem) (Γ'.inv_mem hpow)
  have hM01 : ∀ n, M n 0 1 = (Real.exp (-|s|)) ^ n * w := fun n ↦ by
    simp only [M, dilation_conj_apply_zero_one, hCeq, transvection_coe, Matrix.add_apply,
      Matrix.one_apply_ne zero_ne_one, zero_add, Matrix.single_apply_same, ← Real.exp_natCast_mul]
    congr 2; push_cast; rw [mul_assoc, hεs]
  have hMtend : Tendsto M atTop (𝓝 (1 : SL(2, ℝ))) := by
    refine tendsto_iff_tendsto_apply.mpr
      (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · simp [M, hCeq, dilation_conj_apply_zero_zero, transvection_coe]
    · simp only [hM01]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hs)))).mul_const w
    · simp [M, hCeq, dilation_conj_apply_one_zero, transvection_coe]
    · simp [M, hCeq, dilation_conj_apply_one_one, transvection_coe]
  obtain ⟨n, hn⟩ := (Subgroup.eventually_mk_eq_of_tendsto hMmem Γ'.one_mem hMtend).exists
  rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff, mem_center_iff_eq_one_or_eq_neg_one] at hn
  have h0 : M n 0 1 = 0 := by rcases hn with h | h <;> simp [h]
  exact mul_ne_zero (pow_ne_zero n (Real.exp_ne_zero _)) hw_ne (hM01 n ▸ h0)

/-- For lifts `A, B ∈ SL(2, ℝ)` of non-commuting elements of a discrete subgroup `Γ ≤ PSL(2, ℝ)`
with `2 ≤ |trace A|`, the commutator trace `trace ⁅A, B⁆` is never `2`. -/
theorem trace_commutatorElement_ne_two_of_discrete_noncomm
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    {A B : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) (hB : (B : PSL(2, ℝ)) ∈ Γ)
    (hnc : (A : PSL(2, ℝ)) * B ≠ B * A) (htrA : 2 ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ((⁅A, B⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 2 := by
  rcases eq_or_lt_of_le htrA with heq | hgt
  · rcases Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four (a := A)
      (by rw [← sq_abs, ← heq]; norm_num) with hA1 | hpar
    · exact absurd (by rw [hA1, one_mul, mul_one]) hnc
    · have hJ := Subgroup.one_le_abs_trace_commutatorElement_sub_two_of_isParabolic hA hB hpar
        (fun h ↦ hnc (mul_inv_eq_iff_eq_mul.mp h).symm)
      intro h2; rw [h2, sub_self, abs_zero] at hJ; norm_num at hJ
  · intro h2; change tr ⁅A, B⁆ = 2 at h2
    obtain ⟨P, s, hs_pos, hPA⟩ := exists_conj_dilation_pos hgt
    let Γ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct (P : PSL(2, ℝ)) • Γ
    have : DiscreteTopology Γ' := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
    have hDmem : (dilation s : PSL(2, ℝ)) ∈ Γ' := by
      simp only [← hPA, QuotientGroup.mk_mul, QuotientGroup.mk_inv]; exact ⟨_, hA, rfl⟩
    let X : SL(2, ℝ) := P * B * P⁻¹; have hXmem : (X : PSL(2, ℝ)) ∈ Γ' := by
      simp only [X, QuotientGroup.mk_mul, QuotientGroup.mk_inv]; exact ⟨_, hB, rfl⟩
    rw [← tr_comm_conj_of_mk_eq hPA, tr, Matrix.SpecialLinearGroup.trace_commutatorElement_dilation]
      at h2
    have huv : Real.exp (s / 2) - Real.exp (-(s / 2)) ≠ 0 := by
      rw [sub_ne_zero, Ne, Real.exp_eq_exp]; linarith
    have hprod : X 0 1 * X 1 0 = 0 := (mul_eq_zero.1
      (by linarith : (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 * (X 0 1 * X 1 0) = 0)
      ).resolve_left (pow_ne_zero 2 huv)
    have hdiag_false : X 0 1 = 0 → X 1 0 = 0 → False := fun h01 h10 ↦ by
      have hcommP : (X : PSL(2, ℝ)) * dilation s = (dilation s : PSL(2, ℝ)) * X := by
        have h := congrArg (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ))
          (Matrix.SpecialLinearGroup.conj_dilation_eq_dilation s h01 h10)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h; exact mul_inv_eq_iff_eq_mul.1 h
      rw [← hPA, show (X : PSL(2, ℝ)) = (P : PSL(2, ℝ)) * B * (P : PSL(2, ℝ))⁻¹ by simp [X],
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hcommP
      exact hnc (by simpa [mul_assoc] using
        (congrArg (fun z : PSL(2, ℝ) ↦ (P : PSL(2, ℝ))⁻¹ * z * P) hcommP).symm)
    rcases mul_eq_zero.1 hprod with h01 | h10
    · rcases eq_or_ne (X 1 0) 0 with h10' | h10'
      · exact hdiag_false h01 h10'
      · let Γ'' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct (slS : PSL(2, ℝ)) • Γ'
        have : DiscreteTopology Γ'' := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
        have hD'' : (dilation (-s) : PSL(2, ℝ)) ∈ Γ'' := by
          simp only [← slS_conj_dilation, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          exact ⟨_, hDmem, rfl⟩
        have hYmem : ((slS * X * slS⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ'' := by
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; exact ⟨_, hXmem, rfl⟩
        exact false_of_dilation_mem_of_upperTri (neg_ne_zero.2 hs_pos.ne') hD'' hYmem
          (by simp [slS, ModularGroup.coe_S, Matrix.adjugate_fin_two, Matrix.mul_apply,
                Fin.sum_univ_two, h01])
          (by suffices (slS * X * slS⁻¹) 0 1 = -X 1 0 by rw [this, neg_ne_zero]; exact h10'
              simp [slS, ModularGroup.coe_S, Matrix.adjugate_fin_two, Matrix.mul_apply,
                Fin.sum_univ_two])
    · rcases eq_or_ne (X 0 1) 0 with h01' | h01'
      · exact hdiag_false h01' h10
      · exact false_of_dilation_mem_of_upperTri hs_pos.ne' hDmem hXmem h10 h01'

private lemma pow_succ_smul_mem {G α : Type*} [Monoid G] [MulAction G α] {g : G} {U V : Set α}
    (hUV : ∀ w ∈ U, g • w ∈ V) (hVV : ∀ w ∈ V, g • w ∈ V) : ∀ m : ℕ, ∀ w ∈ U, g ^ (m + 1) • w ∈ V
  | 0, w, hw => by simpa using hUV w hw
  | m + 1, w, hw => by rw [pow_succ', mul_smul]; exact hVV _ (pow_succ_smul_mem hUV hVV m w hw)

private lemma zpow_smul_subset_of_maps {G α : Type*} [Group G] [MulAction G α] {g : G}
    {U V W T : Set α} (hUV : ∀ w ∈ U, g • w ∈ V) (hVV : ∀ w ∈ V, g • w ∈ V) (hVT : V ⊆ T)
    (hUW : ∀ w ∈ U, g⁻¹ • w ∈ W) (hWW : ∀ w ∈ W, g⁻¹ • w ∈ W) (hWT : W ⊆ T) :
    ∀ n : ℤ, n ≠ 0 → g ^ n • U ⊆ T := by
  rintro n hn _ ⟨w, hw, rfl⟩; rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    rw [zpow_natCast]; exact hVT (pow_succ_smul_mem hUV hVV m w hw)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hWT (pow_succ_smul_mem hUW hWW m w hw)

private lemma mobius_coe_eq (M : SL(2, ℝ)) {x : ℝ} (hden : M 1 0 * x + M 1 1 ≠ 0) :
    (M : PSL(2, ℝ)) • (x : OnePoint ℝ) =
      (((M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1) : ℝ) : OnePoint ℝ) := by
  open Matrix.SpecialLinearGroup in
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]; simp [coe_GL_coe_matrix, hden]

private lemma mobius_infty_eq (M : SL(2, ℝ)) (h10 : M 1 0 ≠ 0) :
    (M : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ((M 0 0 / M 1 0 : ℝ) : OnePoint ℝ) := by
  open Matrix.SpecialLinearGroup in
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]; simp [coe_GL_coe_matrix, h10]

private lemma mobius_inv_coe_eq (B : SL(2, ℝ)) {x : ℝ} (hden : -B 1 0 * x + B 0 0 ≠ 0) :
    (B : PSL(2, ℝ))⁻¹ • (x : OnePoint ℝ) =
      (((B 1 1 * x - B 0 1) / (-B 1 0 * x + B 0 0) : ℝ) : OnePoint ℝ) := by
  rw [← QuotientGroup.mk_inv, mobius_coe_eq B⁻¹ (by simpa using hden)]
  congr 1; simp [sub_eq_add_neg]

private lemma mobius_inv_infty_eq (B : SL(2, ℝ)) (h10 : B 1 0 ≠ 0) :
    (B : PSL(2, ℝ))⁻¹ • (∞ : OnePoint ℝ) = ((-B 1 1 / B 1 0 : ℝ) : OnePoint ℝ) := by
  rw [← QuotientGroup.mk_inv, mobius_infty_eq B⁻¹ (by simp [h10])]; congr 1; simp [div_neg, neg_div]

private lemma mobius_lt_of_lt {a b c d x y : ℝ} (hdet : a * d - b * c = 1) (hxy : x < y)
    (hsign : 0 < (c * x + d) * (c * y + d)) :
    (a * x + b) / (c * x + d) < (a * y + b) / (c * y + d) := by
  rw [← sub_pos, div_sub_div _ _ (fun h ↦ by simp [h] at hsign) (fun h ↦ by simp [h] at hsign),
    show (a * y + b) * (c * x + d) - (c * y + d) * (a * x + b) = y - x by
      linear_combination (y - x) * hdet, mul_comm (c * y + d)]
  exact div_pos (sub_pos.mpr hxy) hsign

private lemma mobius_lt_div {a b c d x : ℝ} (hdet : a * d - b * c = 1)
    (hpos : 0 < c * (c * x + d)) : (a * x + b) / (c * x + d) < a / c := by
  rw [← sub_neg, div_sub_div _ _ (fun h ↦ by simp [h] at hpos) (fun h ↦ by simp [h] at hpos),
    show (a * x + b) * c - (c * x + d) * a = -1 by linear_combination -hdet, mul_comm (c * x + d)]
  exact div_neg_of_neg_of_pos (by norm_num) hpos

private lemma div_lt_mobius {a b c d x : ℝ} (hdet : a * d - b * c = 1)
    (hneg : c * (c * x + d) < 0) : a / c < (a * x + b) / (c * x + d) := by
  rw [← sub_pos, div_sub_div _ _ (fun h ↦ by simp [h] at hneg) (fun h ↦ by simp [h] at hneg),
    show (a * x + b) * c - (c * x + d) * a = -1 by linear_combination -hdet, mul_comm (c * x + d)]
  exact div_pos_of_neg_of_neg (by norm_num) hneg

private lemma inv_mobius_lt_of_lt {p q r s x y : ℝ} (hdet : p * s - q * r = 1) (hxy : x < y)
    (hsign : 0 < (-r * x + p) * (-r * y + p)) :
    (s * x - q) / (-r * x + p) < (s * y - q) / (-r * y + p) := by
  simpa only [sub_eq_add_neg] using
    mobius_lt_of_lt (a := s) (b := -q) (c := -r) (d := p) (by linarith) hxy hsign

private lemma inv_mobius_lt_neg_div {p q r s x : ℝ} (hdet : p * s - q * r = 1)
    (hr : 0 < r) (hden : -r * x + p < 0) : (s * x - q) / (-r * x + p) < -s / r := by
  simpa only [div_neg, neg_div, sub_eq_add_neg] using mobius_lt_div (a := s) (b := -q) (c := -r)
    (d := p) (by linarith) (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hden)

private lemma neg_div_lt_inv_mobius {p q r s x : ℝ} (hdet : p * s - q * r = 1)
    (hr : 0 < r) (hden : 0 < -r * x + p) : -s / r < (s * x - q) / (-r * x + p) := by
  simpa only [div_neg, neg_div, sub_eq_add_neg] using div_lt_mobius (a := s) (b := -q) (c := -r)
    (d := p) (by linarith) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hden)

private lemma injective_lift_parabolic_case {u : ℝ} (hu : u = 1 ∨ u = -1) {B : SL(2, ℝ)}
    (htrB : 2 ≤ tr B) (htrAB : tr (transvection (zero_ne_one' (Fin 2)) u * B) ≤ -2) :
    Function.Injective (FreeGroup.lift
      ![(transvection (zero_ne_one' (Fin 2)) u : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  let A : SL(2, ℝ) := transvection (zero_ne_one' (Fin 2)) u
  have habs_u : |u| = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hps : 2 ≤ B 0 0 + B 1 1 := by simpa [tr, Matrix.trace_fin_two] using htrB
  have hAB_tr : B 0 0 + B 1 1 + u * B 1 0 ≤ -2 := by
    linarith [show tr (A * B) = B 0 0 + B 1 1 + u * B 1 0 by
      simp [A, tr, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.transvection_coe]; ring]
  have hr_ge : B 0 0 + B 1 1 + 2 ≤ |B 1 0| := (show B 0 0 + B 1 1 + 2 ≤ -(u * B 1 0) by
    linarith).trans ((neg_le_abs _).trans_eq (by rw [abs_mul, habs_u, one_mul]))
  let c : ℝ := (B 0 0 - B 1 1) / (2 * B 1 0); have hr_pos : 0 < |B 1 0| := by linarith
  have hr_ne : B 1 0 ≠ 0 := abs_pos.mp hr_pos; have hdet := det_eq B
  let U_B : Set (OnePoint ℝ) := (↑) '' Ioo (c - 1 / 2) (c + 1 / 2)
  let U_A : Set (OnePoint ℝ) := ((↑) '' Icc (c - 1 / 2) (c + 1 / 2))ᶜ
  let D_pos : Set (OnePoint ℝ) := (↑) '' {x : ℝ | |B 1 0 * x + B 1 1| < 1}
  let D_neg : Set (OnePoint ℝ) := (↑) '' {x : ℝ | |B 1 0 * x - B 0 0| < 1}
  have hA_pp : ∀ n : ℤ, n ≠ 0 → (A : PSL(2, ℝ)) ^ n • U_B ⊆ U_A := by
    rintro n hn _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
    change (y : OnePoint ℝ) = (A : PSL(2, ℝ)) ^ n • (x : OnePoint ℝ) at hxy
    rw [show (A : PSL(2, ℝ)) ^ n = upperRightHom ((n : ℝ) * u) by
      rw [show (A : PSL(2, ℝ)) = upperRightHom u by
          simp [A, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply],
        ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul],
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_coe] at hxy
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : |x - c| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h3 : |y - c| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h4 : |(n : ℝ) * u| ≤ |y - c| + |x - c| := (congrArg abs (show (n : ℝ) * u =
      (y - c) - (x - c) by linarith [OnePoint.coe_injective hxy.symm])).trans_le (abs_sub _ _)
    rw [abs_mul, habs_u, mul_one] at h4; linarith
  have hxc_bounds : ∀ x : ℝ, |B 1 0| * |x - c| ≤ |B 1 0 * x - B 0 0| + (B 0 0 + B 1 1) / 2 ∧
      |B 1 0| * |x - c| ≤ |B 1 0 * x + B 1 1| + (B 0 0 + B 1 1) / 2 := fun x ↦ by
    have h1 : B 1 0 * (x - c) = (B 1 0 * x - B 0 0) + (B 0 0 + B 1 1) / 2 := by
      simp only [c]; field_simp [hr_ne]; ring
    have h2 : B 1 0 * (x - c) = (B 1 0 * x + B 1 1) - (B 0 0 + B 1 1) / 2 := by
      simp only [c]; field_simp [hr_ne]; ring
    have ha := h1 ▸ abs_add_le (B 1 0 * x - B 0 0) ((B 0 0 + B 1 1) / 2)
    have hb := h2 ▸ abs_sub (B 1 0 * x + B 1 1) ((B 0 0 + B 1 1) / 2)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (B 0 0 + B 1 1) / 2), abs_mul] at ha hb
    exact ⟨ha, hb⟩
  have hdisc_sub : ∀ x : ℝ, |B 1 0 * x - B 0 0| < 1 ∨ |B 1 0 * x + B 1 1| < 1 →
      x ∈ Ioo (c - 1 / 2) (c + 1 / 2) := fun x h ↦ by
    have ⟨ha, hb⟩ := hxc_bounds x
    have hmul : |B 1 0| * |x - c| < |B 1 0| * (1 / 2) := by rcases h with h | h <;> linarith
    have hlt := abs_sub_lt_iff.mp (lt_of_mul_lt_mul_left hmul hr_pos.le)
    exact ⟨by linarith, by linarith⟩
  have houtside : ∀ x : ℝ, (x : OnePoint ℝ) ∈ U_A →
      1 < |B 1 0 * x + B 1 1| ∧ 1 < |B 1 0 * x - B 0 0| := fun x hx ↦ by
    have hxc : 1 / 2 < |x - c| := by
      by_contra h; rw [not_lt, abs_sub_le_iff] at h; exact hx ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
    have ⟨ha, hb⟩ := hxc_bounds x; have hmul := mul_lt_mul_of_pos_left hxc hr_pos
    exact ⟨by linarith, by linarith⟩
  have hB_map : ∀ x : ℝ, 1 < |B 1 0 * x + B 1 1| → (B : PSL(2, ℝ)) • (x : OnePoint ℝ) ∈ D_neg := by
    intro x hx; have hden : B 1 0 * x + B 1 1 ≠ 0 := fun h ↦ by rw [h, abs_zero] at hx; linarith
    rw [mobius_coe_eq B hden]; refine ⟨(B 0 0 * x + B 0 1) / (B 1 0 * x + B 1 1), ?_, rfl⟩
    have hid : B 1 0 * ((B 0 0 * x + B 0 1) / (B 1 0 * x + B 1 1)) - B 0 0 =
        -1 / (B 1 0 * x + B 1 1) := by
      rw [eq_div_iff hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]; linear_combination -hdet
    rwa [Set.mem_ofPred_eq, hid, abs_div, abs_neg, abs_one, div_lt_one (by linarith)]
  have hBinv_map : ∀ x : ℝ, 1 < |B 1 0 * x - B 0 0| →
      (B : PSL(2, ℝ))⁻¹ • (x : OnePoint ℝ) ∈ D_pos := fun x hx ↦ by
    have habs : |-B 1 0 * x + B 0 0| = |B 1 0 * x - B 0 0| := by
      rw [show -B 1 0 * x + B 0 0 = -(B 1 0 * x - B 0 0) by ring, abs_neg]
    have hden : -B 1 0 * x + B 0 0 ≠ 0 := fun h ↦ by rw [h, abs_zero] at habs; linarith
    rw [mobius_inv_coe_eq B hden]; refine ⟨(B 1 1 * x - B 0 1) / (-B 1 0 * x + B 0 0), ?_, rfl⟩
    have hid : B 1 0 * ((B 1 1 * x - B 0 1) / (-B 1 0 * x + B 0 0)) + B 1 1 =
        1 / (-B 1 0 * x + B 0 0) := by
      rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]; linear_combination hdet
    rwa [Set.mem_ofPred_eq, hid, abs_div, abs_one, habs, div_lt_one (by linarith)]
  have htri_discs : ∀ x : ℝ, B 0 0 + B 1 1 ≤ |B 1 0 * x + B 1 1| + |B 1 0 * x - B 0 0| := fun x ↦ by
    have h := abs_sub (B 1 0 * x + B 1 1) (B 1 0 * x - B 0 0)
    rwa [show (B 1 0 * x + B 1 1) - (B 1 0 * x - B 0 0) = B 0 0 + B 1 1 by ring,
      abs_of_nonneg (by linarith)] at h
  have hdisj : Disjoint U_A U_B :=
    Set.disjoint_left.mpr fun _ hxA ⟨x, hxB, hx⟩ ↦ hxA ⟨x, ⟨hxB.1.le, hxB.2.le⟩, hx⟩
  refine FreeGroup.injective_lift_of_ping_pong_pair ⟨∞, by simp [U_A]⟩ hdisj hA_pp
    (zpow_smul_subset_of_maps (g := (B : PSL(2, ℝ))) (U := U_A) (V := D_neg) (W := D_pos) (T := U_B)
      (fun w hw ↦ by induction w using OnePoint.rec with
        | infty =>
          rw [mobius_infty_eq B hr_ne]
          exact ⟨_, by rw [Set.mem_ofPred_eq, mul_div_cancel₀ _ hr_ne]; norm_num, rfl⟩
        | coe x => exact hB_map x (houtside x hw).1)
      (by rintro _ ⟨x, hx, rfl⟩; exact hB_map x (by linarith [htri_discs x, hx.out]))
      (Set.image_mono fun x hx ↦ hdisc_sub x (Or.inl hx))
      (fun w hw ↦ by induction w using OnePoint.rec with
        | infty =>
          rw [mobius_inv_infty_eq B hr_ne]
          exact ⟨_, by rw [Set.mem_ofPred_eq, mul_div_cancel₀ _ hr_ne]; norm_num, rfl⟩
        | coe x => exact hBinv_map x (houtside x hw).2)
      (by rintro _ ⟨x, hx, rfl⟩; exact hBinv_map x (by linarith [htri_discs x, hx.out]))
      (Set.image_mono fun x hx ↦ hdisc_sub x (Or.inr hx)))

private lemma hyp_pingpong_algebra {p q r s l : ℝ} (hl : 1 < l) (hr : 0 < r)
    (hdet : p * s - q * r = 1) (hps : 2 ≤ p + s) (hAB : l * p + l⁻¹ * s ≤ -2) :
    ∃ t₁ α β : ℝ, 0 < t₁ ∧ -l ^ 2 * t₁ < -s / r ∧ -s / r < α ∧ α ≤ β ∧ β < p / r ∧ p / r < -t₁ ∧
      (∀ x : ℝ, r * x ^ 2 + (s - p) * x - q = r * (x - α) * (x - β)) ∧
      (p * (-l ^ 2 * t₁) + q) / (r * (-l ^ 2 * t₁) + s) ≤ -t₁ ∧
      -l ^ 2 * t₁ ≤ (s * (-t₁) - q) / (-r * (-t₁) + p) := by
  have hl_pos : 0 < l := by linarith
  have hl_sq : 1 < l ^ 2 := by nlinarith
  have hAB_sq : l ^ 2 * p + s ≤ -2 * l := by
    have h := mul_le_mul_of_nonneg_left hAB hl_pos.le
    rw [mul_add, ← mul_assoc, ← sq, mul_inv_cancel_left₀ hl_pos.ne'] at h; linarith
  obtain ⟨d, hd_nn, hd_sq⟩ : ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 = (p + s) ^ 2 - 4 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t, 2 * r * l ^ 2 * t = s - p * l ^ 2 :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨α, hα_eq⟩ : ∃ α, 2 * r * α = p - s - d := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨β, hβ_eq⟩ : ∃ β, 2 * r * β = p - s + d := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have hp_neg := neg_of_dilation_mul_le hl hps hAB; have hd_lt : d < p + s := by nlinarith
  have h_pole_gt : -l ^ 2 * t₁ < -s / r := by rw [lt_div_iff₀ hr]; nlinarith
  have h_pr_lt : p / r < -t₁ := by rw [div_lt_iff₀ hr]; nlinarith
  have hαβ_mul : (2 * r * α) * (2 * r * β) = (p - s) ^ 2 - d ^ 2 := by rw [hα_eq, hβ_eq]; ring
  have hQ1 : r * l ^ 2 * t₁ ^ 2 + (p * l ^ 2 - s) * t₁ - q ≤ 0 := by
    have hmul : 4 * r * l ^ 2 * (r * l ^ 2 * t₁ ^ 2 + (p * l ^ 2 - s) * t₁ - q) =
        -((l ^ 2 * p + s) ^ 2 - 4 * l ^ 2) := by
      linear_combination (2 * r * l ^ 2 * t₁ + p * l ^ 2 - s) * ht₁ + 4 * l ^ 2 * hdet
    nlinarith [show (0 : ℝ) < 4 * r * l ^ 2 by positivity]
  have hden1 : r * (-l ^ 2 * t₁) + s < 0 := by linarith [(lt_div_iff₀ hr).mp h_pole_gt]
  have hden2 : -r * (-t₁) + p < 0 := by linarith [(div_lt_iff₀ hr).mp h_pr_lt]
  refine ⟨t₁, α, β, by nlinarith [show 0 < 2 * r * l ^ 2 by positivity], h_pole_gt,
    by rw [div_lt_iff₀ hr]; nlinarith, by nlinarith, by rw [lt_div_iff₀ hr]; nlinarith, h_pr_lt,
    fun x ↦ mul_left_cancel₀ (show (4 * r : ℝ) ≠ 0 by positivity)
      (by linear_combination (2 * r * x) * (hα_eq + hβ_eq) - hαβ_mul + hd_sq + 4 * hdet),
    by rw [div_le_iff_of_neg hden1]; linarith, by rw [le_div_iff_of_neg hden2]; linarith⟩

private lemma injective_lift_hyperbolic_case {s₀ : ℝ} (hs₀ : 0 < s₀)
    {B : SL(2, ℝ)} (htrB : 2 ≤ tr B) (htrAB : tr (dilation s₀ * B) ≤ -2) (hr : 0 < B 1 0) :
    Function.Injective (FreeGroup.lift ![(dilation s₀ : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  let A : SL(2, ℝ) := dilation s₀; let l : ℝ := Real.exp (s₀ / 2)
  have hl : 1 < l := Real.one_lt_exp_iff.mpr (by linarith)
  have hl_exp : Real.exp s₀ = l ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  set p := B 0 0; set q := B 0 1; set r := B 1 0; set s := B 1 1; have hdet := det_eq B
  obtain ⟨t₁, α, β, ht₁, h_pole_gt, h_sr_α, hαβ, h_β_pr, h_pr_lt, hquad, hB_l2t1, hBinv_t1⟩ :=
    hyp_pingpong_algebra hl hr hdet (by simpa [tr, Matrix.trace_fin_two] using htrB)
      (by rw [← tr_dilation_mul]; exact htrAB)
  let U_B : Set (OnePoint ℝ) := (↑) '' Ioo (-l ^ 2 * t₁) (-t₁)
  let U_A : Set (OnePoint ℝ) := ((↑) '' Icc (-l ^ 2 * t₁) (-t₁))ᶜ
  let V : Set (OnePoint ℝ) := (↑) '' Ioo β (-t₁)
  let W : Set (OnePoint ℝ) := (↑) '' Ioo (-l ^ 2 * t₁) α
  have hA_pp : ∀ n : ℤ, n ≠ 0 → (A : PSL(2, ℝ)) ^ n • U_B ⊆ U_A := by
    rintro n hn _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
    change (y : OnePoint ℝ) = (A : PSL(2, ℝ)) ^ n • (x : OnePoint ℝ) at hxy
    rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow,
      TauCeti.UpperHalfPlane.dilation_smul_coe] at hxy
    have hEq := OnePoint.coe_injective hxy.symm; rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hexp : Real.exp (n * s₀) ≤ (l ^ 2)⁻¹ := by
        rw [← hl_exp, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith)
      have h2 := (mul_le_mul_of_nonneg_right hexp (by positivity)).trans_eq
        (inv_mul_cancel_left₀ (by positivity) t₁)
      linarith [mul_lt_mul_of_pos_left hx.1 (Real.exp_pos (n * s₀)), hy.2]
    · have hge : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have hexp : l ^ 2 ≤ Real.exp (n * s₀) := hl_exp ▸ Real.exp_le_exp.mpr (by nlinarith)
      linarith [mul_le_mul_of_nonpos_right hexp (by linarith [hx.2] : x ≤ 0),
        mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < l ^ 2), hy.1]
  have hden_β : 0 < r * β + s := by linarith [(div_lt_iff₀ hr).mp (h_sr_α.trans_le hαβ)]
  have hden_l2t1 : r * (-l ^ 2 * t₁) + s < 0 := by linarith [(lt_div_iff₀ hr).mp h_pole_gt]
  have hden_α : 0 < -r * α + p := by linarith [(lt_div_iff₀ hr).mp (hαβ.trans_lt h_β_pr)]
  have hden_t1_inv : -r * (-t₁) + p < 0 := by linarith [(div_lt_iff₀ hr).mp h_pr_lt]
  have hβ_fix : (p * β + q) / (r * β + s) = β :=
    (div_eq_iff hden_β.ne').mpr (by have := hquad β; simp at this; linarith)
  have hα_fix : (s * α - q) / (-r * α + p) = α :=
    (div_eq_iff hden_α.ne').mpr (by have := hquad α; simp at this; linarith)
  have hB_gt_β : ∀ x : ℝ, β < x → (B : PSL(2, ℝ)) • (x : OnePoint ℝ) ∈ V := fun x hx ↦ by
    have hden : 0 < r * x + s := by nlinarith
    rw [mobius_coe_eq B hden.ne']
    exact ⟨_, ⟨hβ_fix ▸ mobius_lt_of_lt hdet hx (mul_pos hden_β hden),
      (mobius_lt_div hdet (mul_pos hr hden)).trans h_pr_lt⟩, rfl⟩
  have hBinv_lt_α : ∀ x : ℝ, x < α → (B : PSL(2, ℝ))⁻¹ • (x : OnePoint ℝ) ∈ W := fun x hx ↦ by
    have hden : 0 < -r * x + p := by nlinarith
    rw [mobius_inv_coe_eq B hden.ne']
    exact ⟨_, ⟨h_pole_gt.trans (neg_div_lt_inv_mobius hdet hr hden),
      hα_fix ▸ inv_mobius_lt_of_lt hdet hx (mul_pos hden hden_α)⟩, rfl⟩
  have hdisj : Disjoint U_A U_B :=
    Set.disjoint_left.mpr fun _ hxA ⟨x, hxB, hx⟩ ↦ hxA ⟨x, ⟨hxB.1.le, hxB.2.le⟩, hx⟩
  refine FreeGroup.injective_lift_of_ping_pong_pair ⟨∞, by simp [U_A]⟩ hdisj hA_pp
    (zpow_smul_subset_of_maps (g := (B : PSL(2, ℝ))) (U := U_A) (V := V) (W := W) (T := U_B)
      (fun w hw ↦ by
        induction w using OnePoint.rec with
        | infty => rw [mobius_infty_eq B hr.ne']; exact ⟨p / r, ⟨h_β_pr, h_pr_lt⟩, rfl⟩
        | coe x =>
          rcases (by by_contra h; push Not at h; exact hw ⟨x, h, rfl⟩ :
            x < -l ^ 2 * t₁ ∨ -t₁ < x) with hlt | hgt
          · have hden : r * x + s < 0 := by nlinarith
            rw [mobius_coe_eq B hden.ne]; exact ⟨_,
              ⟨h_β_pr.trans (div_lt_mobius hdet (mul_neg_of_pos_of_neg hr hden)),
                (mobius_lt_of_lt hdet hlt (mul_pos_of_neg_of_neg hden hden_l2t1)).trans_le
                  hB_l2t1⟩, rfl⟩
          · exact hB_gt_β x (by linarith))
      (by rintro _ ⟨x, hx, rfl⟩; exact hB_gt_β x hx.1)
      (Set.image_mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
      (fun w hw ↦ by
        induction w using OnePoint.rec with
        | infty => rw [mobius_inv_infty_eq B hr.ne']; exact ⟨-s / r, ⟨h_pole_gt, h_sr_α⟩, rfl⟩
        | coe x =>
          rcases (by by_contra h; push Not at h; exact hw ⟨x, h, rfl⟩ :
            x < -l ^ 2 * t₁ ∨ -t₁ < x) with hlt | hgt
          · exact hBinv_lt_α x (by linarith)
          · have hden : -r * x + p < 0 := by nlinarith
            have hlt1 := inv_mobius_lt_of_lt hdet hgt (mul_pos_of_neg_of_neg hden_t1_inv hden)
            rw [mobius_inv_coe_eq B hden.ne]; exact ⟨_, ⟨hBinv_t1.trans_lt hlt1,
              (inv_mobius_lt_neg_div hdet hr hden).trans h_sr_α⟩, rfl⟩)
      (by rintro _ ⟨x, hx, rfl⟩; exact hBinv_lt_α x hx.2)
      (Set.image_mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩))

/-- **Klein ping-pong for negative product trace**: if `A, B ∈ SL(2, ℝ)` satisfy `2 ≤ trace A`,
`2 ≤ trace B`, and `trace (A * B) ≤ -2`, then their images in `PSL(2, ℝ)` freely generate a
rank-two free group. -/
theorem injective_freeGroupLift_of_two_le_trace_of_trace_mul_le_neg_two
    {A B : SL(2, ℝ)} (htrA : 2 ≤ (A : Matrix (Fin 2) (Fin 2) ℝ).trace)
    (htrB : 2 ≤ (B : Matrix (Fin 2) (Fin 2) ℝ).trace)
    (htrAB : ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ -2) :
    Function.Injective (FreeGroup.lift ![(A : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup in
  have hA_ne_one : (A : PSL(2, ℝ)) ≠ 1 := fun h ↦ by
    rw [QuotientGroup.eq_one_iff, mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with rfl | rfl
    · simp only [one_mul] at htrAB; linarith
    · norm_num [Matrix.trace_fin_two] at htrA
  rcases eq_or_lt_of_le htrA with hA2 | hAgt
  · have hpar := (eq_one_or_isParabolic_of_trace_sq_eq_four (a := A)
      (by rw [← hA2]; norm_num)).resolve_left hA_ne_one
    obtain ⟨σ, w, hw, hAσ⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
    let t : ℝ := -Real.log |w|; let u : ℝ := if 0 < w then 1 else -1
    have htu : Real.exp (t / 2) ^ 2 * w = u := by
      rw [sq, ← Real.exp_add, add_halves, show t = -Real.log |w| from rfl, Real.exp_neg,
        Real.exp_log (abs_pos.mpr hw)]
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · simp [u, not_lt.mpr hneg.le, abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
      · simp [u, hpos, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    obtain ⟨P, hP⟩ := QuotientGroup.mk_surjective ((dilation t : PSL(2, ℝ)) * σ⁻¹)
    let T_u : SL(2, ℝ) := transvection (zero_ne_one' (Fin 2)) u
    have hconjA : ((P * A * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = (T_u : PSL(2, ℝ)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hP,
        show (dilation t : PSL(2, ℝ)) * σ⁻¹ * A * ((dilation t : PSL(2, ℝ)) * σ⁻¹)⁻¹ =
          (dilation t : PSL(2, ℝ)) * upperRightHom w * (dilation t : PSL(2, ℝ))⁻¹ by
          rw [hAσ]; group, mk_mul_upperRightHom_mul_inv _ (by simp)]
      simp [T_u, upperRightHom_apply, htu]
    have hPA : P * A * P⁻¹ = T_u := (mk_eq_mk_iff.1 hconjA.symm).resolve_right fun h ↦ by
      have h1 : tr (P * A * P⁻¹) = 2 := by rw [tr_conj]; exact hA2.symm
      have h2 : tr (-T_u) = -2 := by simp [T_u, tr, transvection_coe]
      rw [h, h2] at h1; norm_num at h1
    have hinj : Function.Injective
        (FreeGroup.lift ![(T_u : PSL(2, ℝ)), ((P * B * P⁻¹ : SL(2, ℝ)) : PSL(2, ℝ))]) :=
      injective_lift_parabolic_case (by simp only [u]; split_ifs <;> simp) (B := P * B * P⁻¹)
        (by simpa only [tr_conj] using htrB)
        (by rw [show T_u * (P * B * P⁻¹) = P * (A * B) * P⁻¹ by rw [← hPA]; group, tr_conj]
            exact htrAB)
    rwa [← hPA, injective_lift_conj_mk] at hinj
  · obtain ⟨P, s₀, hs₀, hPA_psl⟩ := exists_conj_dilation_pos (hAgt.trans_le (le_abs_self _))
    have hPA : P * A * P⁻¹ = dilation s₀ := (mk_eq_mk_iff.1 hPA_psl.symm).resolve_right fun h ↦ by
      have h1 : 0 < tr (P * A * P⁻¹) := by rw [tr_conj]; linarith
      have h2 : tr (-dilation s₀) < 0 := by
        rw [tr_neg, tr, trace_dilation]; linarith [Real.exp_pos (s₀ / 2), Real.exp_pos (-(s₀ / 2))]
      rw [h] at h1; linarith
    let B' : SL(2, ℝ) := P * B * P⁻¹; have htrB' : 2 ≤ tr B' := by simpa [B', tr_conj] using htrB
    have htrAB' : tr (dilation s₀ * B') ≤ -2 := by
      rw [show dilation s₀ * B' = P * (A * B) * P⁻¹ by rw [← hPA]; simp [B'], tr_conj]; exact htrAB
    have hinj : Function.Injective
        (FreeGroup.lift ![(dilation s₀ : PSL(2, ℝ)), (B' : PSL(2, ℝ))]) := by
      by_cases hr_pos : 0 < B' 1 0
      · exact injective_lift_hyperbolic_case hs₀ htrB' htrAB' hr_pos
      · have hps' : 2 ≤ B' 0 0 + B' 1 1 := by simpa [tr, Matrix.trace_fin_two] using htrB'
        have hp_neg := neg_of_dilation_mul_le (Real.one_lt_exp_iff.mpr (by linarith : 0 < s₀ / 2))
          hps' (tr_dilation_mul s₀ B' ▸ htrAB')
        have hq_pos : 0 < B' 0 1 := by
          by_contra hq; exact absurd
            (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hq) (not_lt.mp hr_pos))
            (by nlinarith [det_eq B'])
        obtain ⟨h00, h11, h10⟩ := slS_conj_inv_apply B'
        have h := injective_lift_hyperbolic_case hs₀ (B := slS * B'⁻¹ * slS⁻¹)
          (by simp only [tr, Matrix.trace_fin_two, h00, h11]; exact hps')
          (by rw [tr_dilation_mul, h00, h11, ← tr_dilation_mul]; exact htrAB') (h10.symm ▸ hq_pos)
        have hD : dilation s₀ = slS * (dilation s₀)⁻¹ * slS⁻¹ := by
          rw [dilation_inv, slS_conj_dilation, neg_neg]
        rwa [hD, injective_lift_conj_mk, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
          injective_lift_inv_both] at h
    rwa [← hPA, injective_lift_conj_mk] at hinj

private lemma four_arc_points {p q s l : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hl : 1 < l)
    (hdet : p * s - q ^ 2 = 1) (hq_ineq : 4 * l ^ 2 ≤ q ^ 2 * (l ^ 2 - 1) ^ 2) :
    ∃ p₀ p₁ p₂ p₃ : ℝ, p₁ < -s / q ∧ -s / q < p₂ ∧ p₂ < 0 ∧ 0 < p₃ ∧ p₃ < p / q ∧ p / q < p₀ ∧
      p₂ = (l ^ 2)⁻¹ * p₁ ∧ p₃ = (l ^ 2)⁻¹ * p₀ ∧
      (p * p₁ + q) / (q * p₁ + s) = p₀ ∧ (p * p₂ + q) / (q * p₂ + s) = p₃ ∧
      (s * p₀ - q) / (-q * p₀ + p) = p₁ ∧ (s * p₃ - q) / (-q * p₃ + p) = p₂ := by
  have hl_sq : 1 < l ^ 2 := by nlinarith
  obtain ⟨r, hr_nn, hr_sq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = q ^ 2 * (l ^ 2 - 1) ^ 2 - 4 * l ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  obtain ⟨p₀, hp0_eq⟩ : ∃ p₀, 2 * s * p₀ = q * (l ^ 2 + 1) + r :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨p₁, hp1_def⟩ : ∃ p₁, p₁ = (s * p₀ - q) / (-q * p₀ + p) := ⟨_, rfl⟩
  obtain ⟨p₂, hp2_def⟩ : ∃ p₂, p₂ = (l ^ 2)⁻¹ * p₁ := ⟨_, rfl⟩
  obtain ⟨p₃, hp3_def⟩ : ∃ p₃, p₃ = (l ^ 2)⁻¹ * p₀ := ⟨_, rfl⟩
  have hp0_vert : q * (l ^ 2 + 1) ≤ 2 * s * p₀ := by linarith
  have hp0_root : s * p₀ ^ 2 - q * (l ^ 2 + 1) * p₀ + l ^ 2 * p = 0 :=
    mul_left_cancel₀ (show (4 * s : ℝ) ≠ 0 by positivity)
      (by linear_combination (2 * s * p₀ - q * (l ^ 2 + 1) + r) * hp0_eq + hr_sq + 4 * l ^ 2 * hdet)
  have hq2_gt : 2 < q ^ 2 * (l ^ 2 - 1) := by
    have h1 : 4 * l ^ 2 / (l ^ 2 - 1) ≤ q ^ 2 * (l ^ 2 - 1) := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 4 < 4 * l ^ 2 / (l ^ 2 - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hp0_gt_pq : p / q < p₀ := by rw [div_lt_iff₀ hq]; nlinarith [hp0_vert, hdet]
  have hden1 : -q * p₀ + p < 0 := by linarith [(div_lt_iff₀ hq).mp hp0_gt_pq]
  have hnum1 : 0 < s * p₀ - q := by
    have hqs : q / s < p / q := (div_lt_div_iff₀ hs hq).mpr (by linarith)
    linarith [(div_lt_iff₀ hs).mp (hqs.trans hp0_gt_pq)]
  have hp1_eq : (-q * p₀ + p) * p₁ = s * p₀ - q := hp1_def ▸ mul_div_cancel₀ _ hden1.ne
  have hp2_eq : l ^ 2 * p₂ = p₁ := hp2_def ▸ mul_inv_cancel_left₀ (by positivity) p₁
  have hp3_eq : l ^ 2 * p₃ = p₀ := hp3_def ▸ mul_inv_cancel_left₀ (by positivity) p₀
  have hp1_pole : q * p₁ + s < 0 := by
    nlinarith [show (-q * p₀ + p) * (q * p₁ + s) = 1 by linear_combination q * hp1_eq + hdet]
  have hp2_pole : 0 < q * p₂ + s := by
    have hnum_pos : 0 < q * s * (l ^ 2 - 1) * p₀ - (p * s * l ^ 2 - q ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hp0_vert (mul_pos hq (by linarith : 0 < l ^ 2 - 1)).le]
    have hid : l ^ 2 * (q * p₀ - p) * (q * p₂ + s) =
        q * s * (l ^ 2 - 1) * p₀ - (p * s * l ^ 2 - q ^ 2) := by
      linear_combination (q * p₀ - p) * q * hp2_eq - q * hp1_eq
    nlinarith [show (0 : ℝ) < l ^ 2 * (q * p₀ - p) by nlinarith]
  have hBp1 : (p * p₁ + q) / (q * p₁ + s) = p₀ :=
    (div_eq_iff hp1_pole.ne).mpr (by linear_combination hp1_eq)
  have hBp2 : (p * p₂ + q) / (q * p₂ + s) = p₃ := by
    rw [div_eq_iff hp2_pole.ne']
    apply mul_left_cancel₀ (mul_ne_zero (show l ^ 4 ≠ 0 by positivity) hden1.ne)
    linear_combination l ^ 2 * (-q * p₀ + p) * (p - q * p₃) * hp2_eq -
      (-q * p₀ + p) * (l ^ 2 * s + q * p₁) * hp3_eq + (l ^ 2 * p - q * p₀) * hp1_eq +
      q * (l ^ 2 - 1) * hp0_root
  have hp3_lt_pq : p₃ < p / q := hBp2 ▸ mobius_lt_div (by linarith) (mul_pos hq hp2_pole)
  have hden3 : 0 < -q * p₃ + p := by linarith [(lt_div_iff₀ hq).mp hp3_lt_pq]
  have hBinv_p3 : (s * p₃ - q) / (-q * p₃ + p) = p₂ :=
    (div_eq_iff hden3.ne').mpr (by linear_combination -((div_eq_iff hp2_pole.ne').mp hBp2))
  refine ⟨p₀, p₁, p₂, p₃, by rw [lt_div_iff₀ hq]; linarith, by rw [div_lt_iff₀ hq]; linarith,
    hp2_def ▸ mul_neg_of_pos_of_neg (by positivity) (hp1_def ▸ div_neg_of_pos_of_neg hnum1 hden1),
    hp3_def ▸ mul_pos (by positivity) ((div_pos hp hq).trans hp0_gt_pq), hp3_lt_pq, hp0_gt_pq,
    hp2_def, hp3_def, hBp1, hBp2, hp1_def.symm, hBinv_p3⟩

private lemma injective_lift_four_arc_case {s₀ : ℝ} (hs₀ : 0 < s₀)
    {B : SL(2, ℝ)} (hp : 0 < B 0 0) (hq : 0 < B 0 1) (hs : 0 < B 1 1) (hsym : B 1 0 = B 0 1)
    (hcomm : 4 ≤ B 0 1 ^ 2 * (Real.exp (s₀ / 2) - Real.exp (-(s₀ / 2))) ^ 2) :
    Function.Injective (FreeGroup.lift ![(dilation s₀ : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  let A : SL(2, ℝ) := dilation s₀; let l : ℝ := Real.exp (s₀ / 2)
  have hl : 1 < l := Real.one_lt_exp_iff.mpr (by linarith)
  have hl_exp : Real.exp s₀ = l ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  have hl_exp_neg : Real.exp (-s₀) = (l ^ 2)⁻¹ := by rw [Real.exp_neg, hl_exp]
  have hdet : B 0 0 * B 1 1 - B 0 1 ^ 2 = 1 := by have h := det_eq B; rwa [hsym, ← sq] at h
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 0 1 = 1 := by linarith
  have hq_ineq : 4 * l ^ 2 ≤ B 0 1 ^ 2 * (l ^ 2 - 1) ^ 2 := by
    rw [Real.exp_neg] at hcomm
    have h1 : B 0 1 ^ 2 * (l - l⁻¹) ^ 2 * l ^ 2 = B 0 1 ^ 2 * (l ^ 2 - 1) ^ 2 := by
      field_simp [show l ≠ 0 by linarith]
    nlinarith [mul_le_mul_of_nonneg_right hcomm (sq_nonneg l)]
  obtain ⟨p₀, p₁, p₂, p₃, hp1_sr, hsr_p2, hp2_neg, hp3_pos, hp3_pq, hp0_pq,
      hp2_def, hp3_def, hBp1, hBp2, hBinv_p0, hBinv_p3⟩ :=
    four_arc_points hp hq hs hl hdet hq_ineq
  have hp1_pole : B 0 1 * p₁ + B 1 1 < 0 := by linarith [(lt_div_iff₀ hq).mp hp1_sr]
  have hp2_pole : 0 < B 0 1 * p₂ + B 1 1 := by linarith [(div_lt_iff₀ hq).mp hsr_p2]
  have hp0_den : -B 0 1 * p₀ + B 0 0 < 0 := by linarith [(div_lt_iff₀ hq).mp hp0_pq]
  have hp3_den : 0 < -B 0 1 * p₃ + B 0 0 := by linarith [(lt_div_iff₀ hq).mp hp3_pq]
  let I₁ : Set (OnePoint ℝ) := {∞} ∪ (↑) '' {x : ℝ | p₀ < x ∨ x < p₁}
  let I₂ : Set (OnePoint ℝ) := (↑) '' Ioo p₁ p₂; let I₃ : Set (OnePoint ℝ) := (↑) '' Ioo p₂ p₃
  let I₄ : Set (OnePoint ℝ) := (↑) '' Ioo p₃ p₀; let X := I₁ ∪ I₃; let Y := I₂ ∪ I₄
  have hXY_disj : Disjoint X Y := Set.disjoint_left.mpr fun w hwX hwY ↦ by
    rcases hwY with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hwX with (hinf | ⟨x, hx | hx, hxy⟩) | ⟨x, hx, hxy⟩
    all_goals try exact OnePoint.coe_ne_infty y hinf
    all_goals obtain rfl := OnePoint.coe_injective hxy
    all_goals first | linarith [hy.1, hy.2] | linarith [hx.1, hx.2, hy.1, hy.2]
  have hA_on (x) (hx : p₃ < x ∨ x < p₂) : (A : PSL(2, ℝ)) • (x : OnePoint ℝ) ∈ I₁ := by
    rw [TauCeti.UpperHalfPlane.dilation_smul_coe, hl_exp]; rcases hx with hx | hx
    · exact Or.inr ⟨_, Or.inl (by
        rw [← show l ^ 2 * p₃ = p₀ by rw [hp3_def, mul_inv_cancel_left₀ (by positivity)]]
        exact mul_lt_mul_of_pos_left hx (by positivity)), rfl⟩
    · exact Or.inr ⟨_, Or.inr (by
        rw [← show l ^ 2 * p₂ = p₁ by rw [hp2_def, mul_inv_cancel_left₀ (by positivity)]]
        exact mul_lt_mul_of_pos_left hx (by positivity)), rfl⟩
  have hAinv_on (x) (h1 : p₁ < x) (h2 : x < p₀) : (A : PSL(2, ℝ))⁻¹ • (x : OnePoint ℝ) ∈ I₃ := by
    rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
      TauCeti.UpperHalfPlane.dilation_smul_coe, hl_exp_neg]
    exact ⟨_, ⟨hp2_def ▸ mul_lt_mul_of_pos_left h1 (by positivity),
      hp3_def ▸ mul_lt_mul_of_pos_left h2 (by positivity)⟩, rfl⟩
  have hB_on (x) (hx : p₂ < x ∨ x < p₁) : (B : PSL(2, ℝ)) • (x : OnePoint ℝ) ∈ I₄ := by
    rcases hx with hx | hx
    · have hden : 0 < B 0 1 * x + B 1 1 := by nlinarith
      rw [mobius_coe_eq B (by rw [hsym]; exact hden.ne'), hsym]
      exact ⟨_, ⟨hBp2 ▸ mobius_lt_of_lt hdet' hx (mul_pos hp2_pole hden),
        (mobius_lt_div hdet' (mul_pos hq hden)).trans hp0_pq⟩, rfl⟩
    · have hden : B 0 1 * x + B 1 1 < 0 := by nlinarith
      rw [mobius_coe_eq B (by rw [hsym]; exact hden.ne), hsym]
      exact ⟨_, ⟨hp3_pq.trans (div_lt_mobius hdet' (mul_neg_of_pos_of_neg hq hden)),
        hBp1 ▸ mobius_lt_of_lt hdet' hx (mul_pos_of_neg_of_neg hden hp1_pole)⟩, rfl⟩
  have hBinv_on (x) (hx : p₀ < x ∨ x < p₃) : (B : PSL(2, ℝ))⁻¹ • (x : OnePoint ℝ) ∈ I₂ := by
    rcases hx with hx | hx
    · have hden : -B 0 1 * x + B 0 0 < 0 := by nlinarith
      have hlt1 := inv_mobius_lt_of_lt hdet' hx (mul_pos_of_neg_of_neg hp0_den hden)
      rw [mobius_inv_coe_eq B (by rw [hsym]; exact hden.ne), hsym]
      exact ⟨_, ⟨hBinv_p0 ▸ hlt1, (inv_mobius_lt_neg_div hdet' hq hden).trans hsr_p2⟩, rfl⟩
    · have hden : 0 < -B 0 1 * x + B 0 0 := by nlinarith
      rw [mobius_inv_coe_eq B (by rw [hsym]; exact hden.ne'), hsym]
      exact ⟨_, ⟨hp1_sr.trans (neg_div_lt_inv_mobius hdet' hq hden),
        hBinv_p3 ▸ inv_mobius_lt_of_lt hdet' hx (mul_pos hden hp3_den)⟩, rfl⟩
  have hB_inf : (B : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ∈ I₄ := by
    rw [mobius_infty_eq B (hsym.trans_ne hq.ne'), hsym]; exact ⟨_, ⟨hp3_pq, hp0_pq⟩, rfl⟩
  have hBinv_inf : (B : PSL(2, ℝ))⁻¹ • (∞ : OnePoint ℝ) ∈ I₂ := by
    rw [mobius_inv_infty_eq B (hsym.trans_ne hq.ne'), hsym]; exact ⟨_, ⟨hp1_sr, hsr_p2⟩, rfl⟩
  refine FreeGroup.injective_lift_of_ping_pong_pair ⟨∞, Or.inl (Or.inl rfl)⟩ hXY_disj
    (zpow_smul_subset_of_maps (g := (A : PSL(2, ℝ))) (U := Y) (V := I₁) (W := I₃) (T := X)
      (fun _ hw ↦ hw.elim (fun ⟨x, hx, hw⟩ ↦ hw ▸ hA_on x (Or.inr hx.2))
        fun ⟨x, hx, hw⟩ ↦ hw ▸ hA_on x (Or.inl hx.1))
      (by rintro _ (rfl | ⟨x, hx | hx, rfl⟩)
          · rw [TauCeti.UpperHalfPlane.dilation_smul_infty]; exact Or.inl rfl
          · exact hA_on x (Or.inl (by linarith))
          · exact hA_on x (Or.inr (by linarith)))
      Set.subset_union_left (fun _ hw ↦ hw.elim
        (fun ⟨x, hx, hw⟩ ↦ hw ▸ hAinv_on x hx.1 (by linarith [hx.2]))
        fun ⟨x, hx, hw⟩ ↦ hw ▸ hAinv_on x (by linarith [hx.1]) hx.2)
      (by rintro _ ⟨x, hx, rfl⟩; exact hAinv_on x (by linarith [hx.1]) (by linarith [hx.2]))
      Set.subset_union_right)
    (zpow_smul_subset_of_maps (g := (B : PSL(2, ℝ))) (U := X) (V := I₄) (W := I₂) (T := Y)
      (fun _ hw ↦ hw.elim (fun h1 ↦ h1.elim (fun h ↦ h.symm ▸ hB_inf) fun ⟨x, hx, hw⟩ ↦
        hw ▸ hB_on x (hx.elim (fun h ↦ Or.inl (by linarith)) Or.inr))
        fun ⟨x, hx, hw⟩ ↦ hw ▸ hB_on x (Or.inl hx.1))
      (by rintro _ ⟨x, hx, rfl⟩; exact hB_on x (Or.inl (by linarith [hx.1])))
      Set.subset_union_right (fun _ hw ↦ hw.elim
        (fun h1 ↦ h1.elim (fun h ↦ h.symm ▸ hBinv_inf) fun ⟨x, hx, hw⟩ ↦
          hw ▸ hBinv_on x (hx.elim Or.inl fun h ↦ Or.inr (by linarith)))
        fun ⟨x, hx, hw⟩ ↦ hw ▸ hBinv_on x (Or.inr hx.2))
      (by rintro _ ⟨x, hx, rfl⟩; exact hBinv_on x (Or.inr (by linarith [hx.2])))
      Set.subset_union_left)

/-- **Four-arc Klein ping-pong for negative commutator trace**: if `A, B ∈ SL(2, ℝ)` satisfy
`trace ⁅A, B⁆ ≤ -2`, then their images in `PSL(2, ℝ)` freely generate a rank-two free group. -/
theorem injective_freeGroupLift_of_trace_commutatorElement_le_neg_two {A B : SL(2, ℝ)}
    (hcomm : ((⁅A, B⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ -2) :
    Function.Injective (FreeGroup.lift ![(A : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup in
  have htrA : 2 < |tr A| := by
    by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
    · rcases eq_one_or_isParabolic_of_trace_sq_eq_four (a := A)
        (by rw [← sq_abs, heq]; norm_num) with hA1 | hpar
      · rw [QuotientGroup.eq_one_iff, mem_center_iff_eq_one_or_eq_neg_one] at hA1
        rcases hA1 with rfl | rfl <;>
          norm_num [commutatorElement_def, Matrix.trace_fin_two] at hcomm
      · obtain ⟨σ, x, _, hAσ⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
        obtain ⟨P, rfl⟩ := QuotientGroup.mk_surjective σ
        have hT : ((P⁻¹ * A * P : SL(2, ℝ)) : PSL(2, ℝ)) = upperRightHom x := by
          rw [mk_inv_mul_mul, hAσ]; group
        have htr : tr ⁅A, B⁆ - 2 = x ^ 2 * (P⁻¹ * B * P) 1 0 ^ 2 := by
          rw [← tr_conj P⁻¹ ⁅A, B⁆, ← show ⁅P⁻¹ * A * P, P⁻¹ * B * P⁆ = P⁻¹ * ⁅A, B⁆ * (P⁻¹)⁻¹ by
            simp only [commutatorElement_def]; group]
          exact trace_commutatorElement_sub_two_of_mk_eq_upperRightHom hT (P⁻¹ * B * P)
        nlinarith [sq_nonneg x, sq_nonneg ((P⁻¹ * B * P) 1 0)]
    · have he : (mapGL ℝ A).IsElliptic := (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt
      let z : ℍ := UpperHalfPlane.fixedPt _ he
      have hAz : A • z = z := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) he).2 rfl
      have htr := trace_commutatorElement_of_smul_eq_self hAz B
      nlinarith [show 0 < 4 - tr A ^ 2 by nlinarith [sq_abs (tr A), abs_nonneg (tr A)],
        Real.one_le_cosh (dist (B • z) z)]
  obtain ⟨P, s₀, hs₀, hPA_psl⟩ := exists_conj_dilation_pos htrA; let B₁ : SL(2, ℝ) := P * B * P⁻¹
  have hcomm₁ : tr ⁅dilation s₀, B₁⁆ ≤ -2 := (tr_comm_conj_of_mk_eq hPA_psl).trans_le hcomm
  rw [tr, trace_commutatorElement_dilation] at hcomm₁
  have huv_pos : 0 < (Real.exp (s₀ / 2) - Real.exp (-(s₀ / 2))) ^ 2 :=
    pow_two_pos_of_ne_zero (by rw [sub_ne_zero, Ne, Real.exp_eq_exp]; linarith)
  have hbc_pos : 0 < B₁ 0 1 * B₁ 1 0 := by nlinarith
  have hb_ne : B₁ 0 1 ≠ 0 := fun h ↦ by simp [h] at hbc_pos
  have hdiv_pos : 0 < B₁ 1 0 / B₁ 0 1 := (lt_or_gt_of_ne hb_ne).elim
    (fun h ↦ div_pos_of_neg_of_neg (by nlinarith) h) (fun h ↦ div_pos (by nlinarith) h)
  let t : ℝ := Real.log (B₁ 1 0 / B₁ 0 1) / 2; let B₂ : SL(2, ℝ) := dilation t * B₁ * dilation (-t)
  have hB₂_sym : B₂ 1 0 = B₂ 0 1 := by
    simp only [B₂, dilation_conj_apply_one_zero, dilation_conj_apply_zero_one, Real.exp_neg]
    rw [inv_mul_eq_iff_eq_mul₀ (Real.exp_ne_zero t), ← mul_assoc, ← Real.exp_add,
      show t + t = Real.log (B₁ 1 0 / B₁ 0 1) by ring, Real.exp_log hdiv_pos,
      div_mul_cancel₀ _ hb_ne]
  have hB₂_sq : B₂ 0 1 ^ 2 = B₁ 0 1 * B₁ 1 0 :=
    calc B₂ 0 1 ^ 2 = B₂ 0 1 * B₂ 1 0 := by rw [hB₂_sym, sq]
      _ = (Real.exp t * B₁ 0 1) * (Real.exp (-t) * B₁ 1 0) := by
          simp only [B₂, dilation_conj_apply_zero_one, dilation_conj_apply_one_zero]
      _ = B₁ 0 1 * B₁ 1 0 := by
          rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hB₂_diag : 0 < B₂ 0 0 * B₂ 1 1 := by
    have h := det_eq B₂; rw [hB₂_sym, ← sq] at h; nlinarith [sq_nonneg (B₂ 0 1)]
  obtain ⟨B₃, hB₃_psl, hB₃_00, hB₃_11, hB₃_sym, hB₃_sq⟩ :
      ∃ B₃ : SL(2, ℝ), (B₃ : PSL(2, ℝ)) = (B₂ : PSL(2, ℝ)) ∧ 0 < B₃ 0 0 ∧ 0 < B₃ 1 1 ∧
        B₃ 1 0 = B₃ 0 1 ∧ B₃ 0 1 ^ 2 = B₁ 0 1 * B₁ 1 0 := by
    by_cases h : 0 < B₂ 0 0
    · exact ⟨B₂, rfl, h, by nlinarith, hB₂_sym, hB₂_sq⟩
    · have hneg := lt_of_le_of_ne (not_lt.1 h) (fun h0 ↦ by simp [h0] at hB₂_diag)
      exact ⟨-B₂, by simp, by simp [hneg], by simp; nlinarith, by simp [hB₂_sym], by simp [hB₂_sq]⟩
  have hB₃_01_ne : B₃ 0 1 ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hB₃_sq; linarith
  have hcomm₃ : 4 ≤ B₃ 0 1 ^ 2 * (Real.exp (s₀ / 2) - Real.exp (-(s₀ / 2))) ^ 2 := by
    rw [hB₃_sq]; linarith
  have hinj₃ : Function.Injective
      (FreeGroup.lift ![(dilation s₀ : PSL(2, ℝ)), (B₃ : PSL(2, ℝ))]) := by
    rcases lt_or_gt_of_ne hB₃_01_ne with hneg | hpos
    · have h := injective_lift_four_arc_case hs₀ (B := B₃⁻¹) (by simp [hB₃_11]) (by simp [hneg])
        (by simp [hB₃_00]) (by simp [hB₃_sym]) (by simpa using hcomm₃)
      rwa [QuotientGroup.mk_inv, injective_lift_inv_right] at h
    · exact injective_lift_four_arc_case hs₀ hB₃_00 hpos hB₃_11 hB₃_sym hcomm₃
  rw [hB₃_psl] at hinj₃
  have hD_comm : (dilation t * dilation s₀ * (dilation t)⁻¹ : SL(2, ℝ)) = dilation s₀ := by
    rw [dilation_inv, ← dilation_add, ← dilation_add]; congr 1; ring
  rwa [← hD_comm, show B₂ = dilation t * B₁ * (dilation t)⁻¹ by simp [B₂, dilation_inv],
    injective_lift_conj_mk, ← hPA_psl, injective_lift_conj_mk] at hinj₃

private lemma injective_lift_of_two_lt_trace_commutator (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {c S₀ : ℝ} (hc : 0 < c) (hS₀ : 4 ≤ S₀) : ∀ k : ℕ, ∀ A B : SL(2, ℝ),
      (A : PSL(2, ℝ)) ∈ Γ → (B : PSL(2, ℝ)) ∈ Γ → tr ⁅A, B⁆ = 2 + c →
      2 ≤ tr A → 2 ≤ tr B → tr A + tr B ≤ S₀ → Nat.floor ((tr A + tr B) / (c / S₀ ^ 2)) = k →
      Function.Injective (FreeGroup.lift ![(A : PSL(2, ℝ)), (B : PSL(2, ℝ))]) := by
  set δ : ℝ := c / S₀ ^ 2; have hδ_pos : 0 < δ := div_pos hc (by positivity)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B hA hB hcomm hA2 hB2 hsum hk
    suffices hordered : ∀ A' B' : SL(2, ℝ),
        (A' : PSL(2, ℝ)) ∈ Γ → (B' : PSL(2, ℝ)) ∈ Γ → tr ⁅A', B'⁆ = 2 + c →
        2 ≤ tr A' → tr A' ≤ tr B' → tr A' + tr B' ≤ S₀ → Nat.floor ((tr A' + tr B') / δ) = k →
        Function.Injective (FreeGroup.lift ![(A' : PSL(2, ℝ)), (B' : PSL(2, ℝ))]) by
      rcases le_total (tr A) (tr B) with hle | hle
      · exact hordered A B hA hB hcomm hA2 hle hsum hk
      · rw [← injective_lift_swap]
        exact hordered B A hB hA (tr_comm_swap A B ▸ hcomm) hB2 hle (by linarith)
          (add_comm (tr A) (tr B) ▸ hk)
    intro A' B' hA' hB' hcomm' hA'2 hle hsum' hk'
    suffices hmin : ∀ B'' : SL(2, ℝ),
        (B'' : PSL(2, ℝ)) ∈ Γ → tr ⁅A', B''⁆ = 2 + c → tr A' ≤ tr B'' → tr A' + tr B'' ≤ S₀ →
        Nat.floor ((tr A' + tr B'') / δ) = k → tr (A' * B'') ≤ tr A' * tr B'' / 2 →
        Function.Injective (FreeGroup.lift ![(A' : PSL(2, ℝ)), (B'' : PSL(2, ℝ))]) by
      have hprod_sum := tr_mul_add_tr_mul_inv A' B'
      rcases le_total (tr (A' * B')) (tr (A' * B'⁻¹)) with h1 | h1
      · exact hmin B' hB' hcomm' hle hsum' hk' (by linarith)
      · rw [← injective_lift_inv_right, ← QuotientGroup.mk_inv]
        exact hmin B'⁻¹ (by rw [QuotientGroup.mk_inv]; exact Γ.inv_mem hB')
          (tr_comm_inv_right A' B' ▸ hcomm') ((tr_inv B').symm ▸ hle) ((tr_inv B').symm ▸ hsum')
          ((tr_inv B').symm ▸ hk') (by rw [tr_inv]; linarith)
    intro B'' hB'' hcomm'' hle'' hsum'' hk'' hz_le
    set x := tr A'; set y := tr B''; set z := tr (A' * B''); have hB''2 : 2 ≤ y := hA'2.trans hle''
    have hAB_mem : ((A' * B'' : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ := by
      rw [QuotientGroup.mk_mul]; exact Γ.mul_mem hA' hB''
    rcases le_abs.mp (two_le_abs_trace_of_discrete_torsionFree Γ htf hAB_mem) with hz_ge2 | hz_neg2
    · have hfricke : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4 = c := by
        have h := Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two A' B''
        change tr ⁅A', B''⁆ = x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 at h; linarith
      have hprod_ge : c ≤ (y - z) * (x * y - y - z) := by
        rw [show (y - z) * (x * y - y - z) = c + (x - 2) * (y ^ 2 - x - 2) by
          linear_combination hfricke]
        nlinarith [mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ y ^ 2 - x - 2 by nlinarith)]
      have hfac2_pos : 0 < x * y - y - z := (eq_or_lt_of_le (by nlinarith)).resolve_left
        fun h0 ↦ by rw [← h0, mul_zero] at hprod_ge; linarith
      have hyz_ge : δ ≤ y - z := (div_le_iff₀ (by positivity)).mpr
        (hprod_ge.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith : 0 ≤ y - z)))
      have hfloor_lt : Nat.floor ((x + z) / δ) < k := by
        rw [← hk'']; have h1 : (x + z) / δ + 1 ≤ (x + y) / δ := by
          rw [add_comm, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hδ_pos]; linarith
        have h2 := Nat.floor_add_one (div_nonneg (by linarith : 0 ≤ x + z) hδ_pos.le)
        have h3 := Nat.floor_mono h1; omega
      rw [← injective_lift_mul_left, ← QuotientGroup.mk_mul]
      exact ih _ hfloor_lt A' (A' * B'') hA' hAB_mem (tr_comm_mul_left A' B'' ▸ hcomm'') hA'2
        hz_ge2 (by linarith) rfl
    · exact injective_freeGroupLift_of_two_le_trace_of_trace_mul_le_neg_two hA'2 hB''2 (by linarith)

private lemma exists_nonneg_trace_lift {A : SL(2, ℝ)} (htr : 2 ≤ |tr A|) :
    ∃ A' : SL(2, ℝ), (A' : PSL(2, ℝ)) = A ∧ 2 ≤ tr A' ∧ (A' = A ∨ A' = -A) := by
  by_cases h : 0 ≤ tr A
  · exact ⟨A, rfl, by rwa [abs_of_nonneg h] at htr, Or.inl rfl⟩
  · exact ⟨-A, by simp, by rw [tr_neg]; rwa [abs_of_neg (not_le.mp h)] at htr, Or.inr rfl⟩

/-- **Two-generator free subgroup theorem for torsion-free Fuchsian groups**: any two non-commuting
elements of a discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)` freely generate a rank-two free
group. -/
theorem injective_freeGroupLift_of_discrete_torsionFree_noncomm
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {g₁ g₂ : PSL(2, ℝ)} (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (hnc : g₁ * g₂ ≠ g₂ * g₁) : Function.Injective (FreeGroup.lift ![g₁, g₂]) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g₂
  have htrA := two_le_abs_trace_of_discrete_torsionFree Γ htf hg₁
  have htrB := two_le_abs_trace_of_discrete_torsionFree Γ htf hg₂
  have hCmem : ((⁅A, B⁆ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ := by
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg₁ hg₂) (Γ.inv_mem hg₁)) (Γ.inv_mem hg₂)
  rcases le_abs.mp (two_le_abs_trace_of_discrete_torsionFree Γ htf hCmem) with hge2 | hle_neg2
  · have hgt2 := lt_of_le_of_ne hge2
      (trace_commutatorElement_ne_two_of_discrete_noncomm Γ hg₁ hg₂ hnc htrA).symm
    obtain ⟨A', hA'psl, hA'2, hA's⟩ := exists_nonneg_trace_lift htrA
    obtain ⟨B', hB'psl, hB'2, hB's⟩ := exists_nonneg_trace_lift htrB
    have hcomm' : tr ⁅A', B'⁆ = tr ⁅A, B⁆ := by
      rcases hA's with rfl | rfl <;> rcases hB's with rfl | rfl <;> simp [commutatorElement_def]
    rw [← hA'psl, ← hB'psl]
    exact injective_lift_of_two_lt_trace_commutator Γ htf (c := tr ⁅A, B⁆ - 2)
      (S₀ := tr A' + tr B') (by linarith) (by linarith) _ A' B'
      (hA'psl.symm ▸ hg₁) (hB'psl.symm ▸ hg₂) (by linarith) hA'2 hB'2 le_rfl rfl
  · exact injective_freeGroupLift_of_trace_commutatorElement_le_neg_two (by linarith)

/-- **Sharpness of torsion-freeness**: inside the discrete modular group `psl2zToPSL2R.range`,
the standard generators `S` and `T` are non-commuting elements moving `I ∈ ℍ` by strictly less
than `log (3 + 2 * √2)`, yet `FreeGroup.lift ![S, T]` is not injective because `S ^ 2 = 1`. -/
theorem not_injective_freeGroupLift_psl2z :
    sl2zToPSL2R ModularGroup.S ∈ psl2zToPSL2R.range ∧
    sl2zToPSL2R ModularGroup.T ∈ psl2zToPSL2R.range ∧
    sl2zToPSL2R ModularGroup.S * sl2zToPSL2R ModularGroup.T ≠
      sl2zToPSL2R ModularGroup.T * sl2zToPSL2R ModularGroup.S ∧
    ¬ Function.Injective
      (FreeGroup.lift ![sl2zToPSL2R ModularGroup.S, sl2zToPSL2R ModularGroup.T]) ∧
    max (dist (sl2zToPSL2R ModularGroup.S • UpperHalfPlane.I) UpperHalfPlane.I)
      (dist (sl2zToPSL2R ModularGroup.T • UpperHalfPlane.I) UpperHalfPlane.I) <
      Real.log (3 + 2 * Real.sqrt 2) := by
  open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup in
  let gS := sl2zToPSL2R ModularGroup.S; let gT := sl2zToPSL2R ModularGroup.T
  have hS_eq : gS = TauCeti.pslS := by dsimp only [gS]; rw [TauCeti.pslS_def, psl2zToPSL2R_mk]
  have hT_eq : gT = upperRightHom (1 : ℝ) := by
    dsimp only [gT]; rw [sl2zToPSL2R_apply, upperRightHom_apply]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, transvection_coe]
  have hnc : gS * gT ≠ gT * gS := fun h ↦ by
    have h0 := congrArg (fun g : PSL(2, ℝ) ↦ g • ((0 : ℝ) : OnePoint ℝ)) h
    rw [mul_smul, mul_smul, hS_eq, hT_eq, TauCeti.UpperHalfPlane.pslS_smul_zero,
      upperRightHom_smul_infty, upperRightHom_smul_coe, zero_add] at h0
    have hS1 : TauCeti.pslS • ((1 : ℝ) : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
      rw [TauCeti.pslS_def, psl2zToPSL2R_mk, sl2zToPSL2R_apply, OnePoint.pslMk_smul,
        OnePoint.smul_some_eq_ite]; simp [ModularGroup.coe_S]
    exact OnePoint.coe_ne_infty (-1 : ℝ) (hS1 ▸ h0)
  have hnotinj : ¬ Function.Injective (FreeGroup.lift ![gS, gT]) := fun hinj ↦ by
    have hEq : FreeGroup.lift ![gS, gT] (FreeGroup.of 0 * FreeGroup.of 0) =
        FreeGroup.lift ![gS, gT] 1 := by simp [hS_eq]
    have hw := congrArg FreeGroup.toWord (hinj hEq); simp [FreeGroup.toWord_mul] at hw
  have hlog : 0 < Real.log (3 + 2 * Real.sqrt 2) := Real.log_pos (by linarith [Real.sqrt_nonneg 2])
  have hSI : gS • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [hS_eq, TauCeti.UpperHalfPlane.pslS_smul]
    exact UpperHalfPlane.coe_injective
      (by simp [ModularGroup.coe_S, UpperHalfPlane.coe_specialLinearGroup_apply])
  have hcoshT : Real.cosh (dist (gT • UpperHalfPlane.I) UpperHalfPlane.I) = 3 / 2 := by
    dsimp only [gT]; rw [sl2zToPSL2R_apply, UpperHalfPlane.pslMk_smul, cosh_dist_smul_I]
    simp [ModularGroup.coe_T]; norm_num
  have hcoshL : Real.cosh (Real.log (3 + 2 * Real.sqrt 2)) = 3 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by positivity),
      show (3 + 2 * Real.sqrt 2)⁻¹ = 3 - 2 * Real.sqrt 2 from (eq_inv_of_mul_eq_one_right
        (by linear_combination -4 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))).symm]; ring
  have hdistT : dist (gT • UpperHalfPlane.I) UpperHalfPlane.I < Real.log (3 + 2 * Real.sqrt 2) := by
    have h := Real.cosh_lt_cosh.mp (by rw [hcoshT, hcoshL]; norm_num :
      Real.cosh (dist (gT • UpperHalfPlane.I) UpperHalfPlane.I) <
        Real.cosh (Real.log (3 + 2 * Real.sqrt 2)))
    rwa [abs_of_nonneg dist_nonneg, abs_of_pos hlog] at h
  exact ⟨TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨_, rfl⟩,
    TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨_, rfl⟩,
    hnc, hnotinj, max_lt (by rw [hSI, dist_self]; exact hlog) hdistT⟩

end Fuchsian
