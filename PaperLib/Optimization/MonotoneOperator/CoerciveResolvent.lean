module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Coercive Linear Operators, Warped Resolvents, and Gram Contractions

Positive semidefinite and coercive (not necessarily symmetric) continuous linear operators on real
inner product and Hilbert spaces, Lax–Milgram invertibility with coercive inverse bounds, coercive
Gram operators $C C^\dagger$ for surjective linear operators via Banach's open mapping theorem,
warped / preconditioned resolvents $(I + \lambda E M)^{-1}$ for coercive $E$ and maximally monotone
$M$, generalized one-sided parallel-sum formulas $(M^{-1} + \lambda E)^{-1}$, Gram-contraction
characterizations for $I - \alpha C C^\dagger$, and non-vacuity and sharpness witnesses.

## Main declarations

- Positive semidefiniteness & coercivity: `IsPosSemidefCLM`, `isPosSemidefCLM_def`,
  `isPosSemidefCLM_iff`, `IsPosSemidefCLM.isMaximalMonotone_ofFun`, `IsPosSemidefCLM.add`,
  `IsPosSemidefCLM.smul`, `IsPosSemidefCLM.comp_adjoint`, `IsPosSemidefCLM.adjoint_comp`,
  `IsCoerciveCLM`, `isCoerciveCLM_def`, `isCoerciveCLM_iff`, `IsCoerciveCLM.isPosSemidefCLM`,
  `isCoerciveCLM_id`, `IsCoerciveCLM.smul`, `IsCoerciveCLM.add_isPosSemidefCLM`,
  `IsCoerciveCLM.subsingleton_of_eq_zero`.
- Lax–Milgram invertibility: `IsCoerciveCLM.equiv`, `IsCoerciveCLM.equiv_apply`,
  `IsCoerciveCLM.toContinuousLinearMap_equiv`, `IsCoerciveCLM.apply_equiv_symm`,
  `IsCoerciveCLM.equiv_symm_apply`, `IsCoerciveCLM.equiv_symm_eq_of_eq`,
  `IsCoerciveCLM.bijective`, `IsCoerciveCLM.div_norm_sq_le_inner_symm`, `IsCoerciveCLM.symm`.
- Surjective Gram coercivity: `IsCoerciveCLM.comp_adjoint_of_surjective`,
  `IsCoerciveCLM.comp_adjoint_of_finrank`.
- Warped / preconditioned resolvent: `compCLMLeft`, `compCLMLeft_def`, `mem_compCLMLeft_iff`,
  `compCLMLeft_id`, `IsCoerciveCLM.mem_setResolvent_compCLMLeft_iff`,
  `IsCoerciveCLM.existsUnique_mem_setResolvent_compCLMLeft`,
  `IsCoerciveCLM.setResolvent_compCLMLeft_eq_singleton`,
  `IsCoerciveCLM.resolvent_compCLMLeft_mem`, `IsCoerciveCLM.eq_resolvent_compCLMLeft_iff`,
  `IsCoerciveCLM.norm_resolvent_compCLMLeft_sub_le`,
  `IsCoerciveCLM.lipschitzWith_resolvent_compCLMLeft`,
  `IsCoerciveCLM.exists_lipschitzWith_resolvent_compCLMLeft`.
- One-sided parallel sum: `mem_opInv_opAdd_smul_ofFun_iff`,
  `IsCoerciveCLM.opInv_opAdd_smul_eq_singleton`,
  `opInv_opAdd_smul_id_eq_singleton_yosidaApprox`.
- Gram & coercive contractions: `norm_one_sub_smul_comp_adjoint_le_one`,
  `norm_one_sub_smul_comp_adjoint_le_one_of_mem_Icc`,
  `norm_one_sub_smul_comp_adjoint_le_one_iff`, `IsCoerciveCLM.norm_one_sub_smul_lt_one`,
  `IsCoerciveCLM.exists_pos_norm_one_sub_smul_lt_one`.
- Non-vacuity & sharpness witnesses: `skewCoercive2`, `isCoerciveCLM_skewCoercive2`,
  `not_isSymmetric_skewCoercive2`, `exists_nontrivial_isCoerciveCLM_not_isSymmetric`,
  `not_isPosSemidefCLM_neg_id`, `not_isCoerciveCLM_neg_id`, `not_isCoerciveCLM_zero`,
  `projFirst2`, `isCoerciveCLM_projFirst2_comp_adjoint`,
  `norm_one_sub_two_smul_id_comp_adjoint_eq_one`,
  `one_lt_norm_one_sub_smul_id_comp_adjoint_of_notMem`.

## References

* Samir Adly, Ba Khiet Le, *New General Fixed-Point Approach to Compute the Resolvent of
  Composite Operators*, arXiv:2502.01664 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-! ### Positive Semidefinite and Coercive Continuous Linear Operators -/

section PosSemidefAndCoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous linear operator $E : H \to_L H$ on a real inner product space is
*positive semidefinite* if $\langle E x, x \rangle \ge 0$ for all $x \in H$ (without requiring
symmetry). -/
def IsPosSemidefCLM (E : H →L[ℝ] H) : Prop :=
  ∀ x : H, 0 ≤ ⟪E x, x⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsPosSemidefCLM`. -/
theorem isPosSemidefCLM_def (E : H →L[ℝ] H) :
    IsPosSemidefCLM E ↔ ∀ x : H, 0 ≤ ⟪E x, x⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.MonotoneOperator.IsPosSemidefCLM`. -/
@[grind =]
theorem isPosSemidefCLM_iff {E : H →L[ℝ] H} :
    IsPosSemidefCLM E ↔ ∀ x : H, 0 ≤ ⟪E x, x⟫_ℝ :=
  Iff.rfl

/-- Every positive semidefinite continuous linear operator defines a maximally monotone
single-valued operator `ofFun E`. -/
theorem IsPosSemidefCLM.isMaximalMonotone_ofFun {E : H →L[ℝ] H} (hE : IsPosSemidefCLM E) :
    IsMaximalMonotone (ofFun E) :=
  isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ by rw [real_inner_comm]; exact hE x

/-- Sum of two positive semidefinite continuous linear operators is positive semidefinite. -/
theorem IsPosSemidefCLM.add {E P : H →L[ℝ] H}
    (hE : IsPosSemidefCLM E) (hP : IsPosSemidefCLM P) :
    IsPosSemidefCLM (E + P) := fun x ↦ by
  rw [add_apply, inner_add_left]
  exact add_nonneg (hE x) (hP x)

/-- Nonnegative scalar multiplication preserves positive semidefiniteness. -/
theorem IsPosSemidefCLM.smul {E : H →L[ℝ] H} (hE : IsPosSemidefCLM E)
    {a : ℝ} (ha : 0 ≤ a) : IsPosSemidefCLM (a • E) := fun x ↦ by
  rw [smul_apply, real_inner_smul_left]
  exact mul_nonneg ha (hE x)

/-- A continuous linear operator $E : H \to_L H$ on a real inner product space is *coercive* if
there exists $c > 0$ such that $c \|x\|^2 \le \langle E x, x \rangle$ for all $x \in H$ (without
requiring symmetry). -/
def IsCoerciveCLM (E : H →L[ℝ] H) : Prop :=
  ∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsCoerciveCLM`. -/
theorem isCoerciveCLM_def (E : H →L[ℝ] H) :
    IsCoerciveCLM E ↔ ∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.MonotoneOperator.IsCoerciveCLM`. -/
@[grind =]
theorem isCoerciveCLM_iff {E : H →L[ℝ] H} :
    IsCoerciveCLM E ↔ ∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ :=
  Iff.rfl

/-- Every coercive continuous linear operator is positive semidefinite. -/
theorem IsCoerciveCLM.isPosSemidefCLM {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    IsPosSemidefCLM E := by
  obtain ⟨c, hc, hle⟩ := hE
  exact fun x ↦ (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hle x)

/-- The identity operator `ContinuousLinearMap.id ℝ H` is coercive on any real inner product space.
-/
theorem isCoerciveCLM_id : IsCoerciveCLM (ContinuousLinearMap.id ℝ H) :=
  ⟨1, zero_lt_one, fun x ↦ by simp⟩

/-- Positive scalar multiplication preserves coercivity of continuous linear operators. -/
theorem IsCoerciveCLM.smul {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {a : ℝ} (ha : 0 < a) : IsCoerciveCLM (a • E) := by
  obtain ⟨c, hc, hle⟩ := hE
  refine ⟨a * c, mul_pos ha hc, fun x ↦ ?_⟩
  rw [smul_apply, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle x) ha.le

/-- Adding a positive semidefinite continuous linear operator to a coercive operator yields a
coercive operator. -/
theorem IsCoerciveCLM.add_isPosSemidefCLM {E P : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) (hP : IsPosSemidefCLM P) :
    IsCoerciveCLM (E + P) := by
  obtain ⟨c, hc, hle⟩ := hE
  refine ⟨c, hc, fun x ↦ ?_⟩
  rw [add_apply, inner_add_left]
  linarith [hle x, hP x]

/-- If the zero operator is coercive on $H$, then $H$ is a subsingleton. -/
theorem IsCoerciveCLM.subsingleton_of_eq_zero {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) (h0 : E = 0) : Subsingleton H := by
  obtain ⟨c, hc, hle⟩ := hE
  refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
  have hxy := hle (x - y)
  rw [h0, zero_apply, inner_zero_left] at hxy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hxy hc) (sq_nonneg _)))

end PosSemidefAndCoercive

section AdjointGramPosSemidef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- For any bounded linear operator $C : H_1 \to_L H_2$ between real Hilbert spaces,
$C \circ C^\dagger$ is positive semidefinite. -/
theorem IsPosSemidefCLM.comp_adjoint (C : H₁ →L[ℝ] H₂) :
    IsPosSemidefCLM (C.comp C.adjoint) := fun x ↦ by
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg

/-- For any bounded linear operator $C : H_1 \to_L H_2$ between real Hilbert spaces,
$C^\dagger \circ C$ is positive semidefinite. -/
theorem IsPosSemidefCLM.adjoint_comp (C : H₁ →L[ℝ] H₂) :
    IsPosSemidefCLM (C.adjoint.comp C) := fun x ↦ by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact real_inner_self_nonneg

end AdjointGramPosSemidef

/-! ### Lax–Milgram Invertibility and Coercive Inverse -/

section LaxMilgramCoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lax–Milgram equivalence $H \simeq_L H$ associated with a coercive continuous linear operator
$E : H \to_L H$ on a real Hilbert space. -/
noncomputable def IsCoerciveCLM.equiv {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) : H ≃L[ℝ] H :=
  have hB : IsCoercive
      (((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap).comp E) := by
    obtain ⟨c, hc, hle⟩ := hE
    refine ⟨c, hc, fun u ↦ ?_⟩
    change c * ‖u‖ * ‖u‖ ≤ ⟪E u, u⟫_ℝ
    simpa only [mul_assoc, ← sq] using hle u
  hB.continuousLinearEquivOfBilin

/-- Pointwise evaluation of `IsCoerciveCLM.equiv`: `hE.equiv x = E x`. -/
@[simp]
theorem IsCoerciveCLM.equiv_apply {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) (x : H) :
    hE.equiv x = E x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [IsCoerciveCLM.equiv, IsCoercive.continuousLinearEquivOfBilin_apply]
  rfl

/-- Coercion of `IsCoerciveCLM.equiv` to a continuous linear map recovers `E`. -/
@[simp]
theorem IsCoerciveCLM.toContinuousLinearMap_equiv {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    hE.equiv.toContinuousLinearMap = E :=
  ContinuousLinearMap.ext hE.equiv_apply

/-- Right inverse evaluation for `IsCoerciveCLM.equiv`: `E (hE.equiv.symm x) = x`. -/
@[simp]
theorem IsCoerciveCLM.apply_equiv_symm {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) (x : H) :
    E (hE.equiv.symm x) = x := by
  rw [← hE.equiv_apply, hE.equiv.apply_symm_apply]

/-- Left inverse evaluation for `IsCoerciveCLM.equiv`: `hE.equiv.symm (E x) = x`. -/
@[simp]
theorem IsCoerciveCLM.equiv_symm_apply {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) (x : H) :
    hE.equiv.symm (E x) = x := by
  rw [← hE.equiv_apply, hE.equiv.symm_apply_apply]

/-- Recovery of `hE.equiv.symm x` from `E y = x`. -/
theorem IsCoerciveCLM.equiv_symm_eq_of_eq {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {x y : H} (h : E y = x) : hE.equiv.symm x = y := by
  rw [← h, hE.equiv_symm_apply]

/-- Every coercive continuous linear operator on a real Hilbert space is bijective. -/
theorem IsCoerciveCLM.bijective {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    Function.Bijective E := by
  have hb := hE.equiv.bijective
  convert hb using 1
  exact (funext hE.equiv_apply).symm

/-- Explicit coercivity bound for the Lax–Milgram inverse $E^{-1}$ when $E \ne 0$: if
$c \|x\|^2 \le \langle E x, x \rangle$ with $c > 0$, then
$\frac{c}{\|E\|^2} \|y\|^2 \le \langle E^{-1} y, y \rangle$ for all $y \in H$. -/
theorem IsCoerciveCLM.div_norm_sq_le_inner_symm {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    (hE0 : E ≠ 0) {c : ℝ} (hc : 0 < c) (hle : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ) (y : H) :
    (c / ‖E‖ ^ 2) * ‖y‖ ^ 2 ≤ ⟪hE.equiv.symm.toContinuousLinearMap y, y⟫_ℝ := by
  have hEnorm : 0 < ‖E‖ := norm_pos_iff.mpr hE0
  set x : H := hE.equiv.symm y
  have hEx : E x = y := hE.apply_equiv_symm y
  have hnorm_y : ‖y‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖x‖ ^ 2 := by
    calc ‖y‖ ^ 2 = ‖E x‖ ^ 2 := by rw [hEx]
      _ ≤ (‖E‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm x) 2
      _ = ‖E‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hdiv : (c / ‖E‖ ^ 2) * ‖y‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hEnorm)]
    nlinarith [hc.le]
  calc (c / ‖E‖ ^ 2) * ‖y‖ ^ 2 ≤ c * ‖x‖ ^ 2 := hdiv
    _ ≤ ⟪E x, x⟫_ℝ := hle x
    _ = ⟪hE.equiv.symm.toContinuousLinearMap y, y⟫_ℝ := by
        rw [hEx, real_inner_comm]; rfl

/-- The Lax–Milgram inverse of a coercive continuous linear operator on a real Hilbert space is
coercive (including the degenerate `Subsingleton` case $E = 0$). -/
theorem IsCoerciveCLM.symm {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    IsCoerciveCLM hE.equiv.symm.toContinuousLinearMap := by
  by_cases hE0 : E = 0
  · have hsub : Subsingleton H := hE.subsingleton_of_eq_zero hE0
    refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    rw [Subsingleton.elim y 0]
    simp
  · have ⟨c, hc, hle⟩ := hE
    exact ⟨c / ‖E‖ ^ 2, div_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hE0)),
      hE.div_norm_sq_le_inner_symm hE0 hc hle⟩

end LaxMilgramCoercive

/-! ### Coercivity of $C C^\dagger$ for Surjective Bounded Linear Operators -/

section SurjectiveGram

/-- If $C : H_1 \to_L H_2$ is a surjective bounded linear operator between real Hilbert spaces,
then $C \circ C^\dagger$ is coercive. -/
theorem IsCoerciveCLM.comp_adjoint_of_surjective {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {C : H₁ →L[ℝ] H₂} (hsurj : Function.Surjective C) :
    IsCoerciveCLM (C.comp C.adjoint) := by
  have hopen : IsOpen (C '' Metric.ball (0 : H₁) 1) := C.isOpenMap hsurj _ Metric.isOpen_ball
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨0, Metric.mem_ball_self zero_lt_one, map_zero C⟩)
  let R : ℝ := 2 / r
  have hR : 0 < R := div_pos zero_lt_two hr
  have hpre : ∀ w : H₂, ∃ x : H₁, C x = w ∧ ‖x‖ ≤ R * ‖w‖ := fun w ↦ by
    by_cases hw : w = 0
    · exact ⟨0, by rw [hw, map_zero], by simp [hw]⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let t : ℝ := (r / 2) / ‖w‖
      have ht : 0 < t := div_pos (half_pos hr) hw_pos
      have htw_ball : t • w ∈ Metric.ball (0 : H₂) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [t]
        rw [div_mul_cancel₀ _ hw_pos.ne']
        exact half_lt_self hr
      obtain ⟨u, hu_ball, hCu⟩ := hr_sub htw_ball
      have hu_lt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
      refine ⟨t⁻¹ • u, by rw [map_smul, hCu, inv_smul_smul₀ ht.ne'], ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      calc t⁻¹ * ‖u‖ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left hu_lt.le (inv_nonneg.mpr ht.le)
        _ = R * ‖w‖ := by dsimp only [t, R]; field_simp [hr.ne', hw_pos.ne']
  refine ⟨(R ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hR), fun z ↦ ?_⟩
  obtain ⟨x, hCx, hx_norm⟩ := hpre z
  have hzd : ‖z‖ ≤ R * ‖C.adjoint z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    · have hsq : ‖z‖ ^ 2 ≤ (R * ‖C.adjoint z‖) * ‖z‖ := by
        calc ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
          _ = ⟪z, C x⟫_ℝ := by rw [hCx]
          _ = ⟪C.adjoint z, x⟫_ℝ := (C.adjoint_inner_left x z).symm
          _ ≤ ‖C.adjoint z‖ * ‖x‖ := real_inner_le_norm _ _
          _ ≤ ‖C.adjoint z‖ * (R * ‖z‖) :=
              mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
          _ = (R * ‖C.adjoint z‖) * ‖z‖ := by ring
      exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) (norm_pos_iff.mpr hz)
  have hsq_le : ‖z‖ ^ 2 ≤ R ^ 2 * ‖C.adjoint z‖ ^ 2 := by
    calc ‖z‖ ^ 2 ≤ (R * ‖C.adjoint z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzd 2
      _ = R ^ 2 * ‖C.adjoint z‖ ^ 2 := by ring
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, inv_mul_le_iff₀ (sq_pos_of_pos hR)]
  exact hsq_le

/-- Finite-dimensional full-row-rank specialization: if
$C : \mathbb{R}^n \to_L \mathbb{R}^m$ has $\mathrm{rank}(C) = m$, then $C \circ C^\dagger$ is
coercive. -/
theorem IsCoerciveCLM.comp_adjoint_of_finrank {m n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hC : Module.finrank ℝ (LinearMap.range C.toLinearMap) = m) :
    IsCoerciveCLM (C.comp C.adjoint) :=
  IsCoerciveCLM.comp_adjoint_of_surjective <|
    LinearMap.range_eq_top.mp <|
      Submodule.eq_top_of_finrank_eq (hC.trans finrank_euclideanSpace_fin.symm)

end SurjectiveGram

/-! ### Warped / Preconditioned Resolvents for `compCLMLeft E M` -/

section CompCLMLeftDefs

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]

/-- Left-precomposition of a set-valued operator $M : H \to \mathcal{P}(H)$ by a continuous linear
operator $E : H \to_L H$: $(E M)(x) := E(M(x)) = \{E u \mid u \in M(x)\}$. -/
@[expose]
def compCLMLeft (E : H →L[ℝ] H) (M : H → Set H) (x : H) : Set H :=
  E '' M x

/-- Definitional unfolding of `PaperLib.MonotoneOperator.compCLMLeft`. -/
theorem compCLMLeft_def (E : H →L[ℝ] H) (M : H → Set H) (x : H) :
    compCLMLeft E M x = E '' M x :=
  rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.compCLMLeft`. -/
@[grind =]
theorem mem_compCLMLeft_iff {E : H →L[ℝ] H} {M : H → Set H} {x u : H} :
    u ∈ compCLMLeft E M x ↔ ∃ v ∈ M x, E v = u :=
  Iff.rfl

/-- Left-precomposition by the identity continuous linear map leaves $M$ unchanged. -/
@[simp]
theorem compCLMLeft_id (M : H → Set H) :
    compCLMLeft (ContinuousLinearMap.id ℝ H) M = M := by
  funext x; ext u; simp [mem_compCLMLeft_iff]

end CompCLMLeftDefs

section WarpedResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Characterization of the set-valued warped resolvent $J_{\lambda E M}(x)$ for coercive $E$
and $\lambda > 0$: $z \in (I + \lambda E M)^{-1}(x) \iff \lambda^{-1} E^{-1}(x - z) \in M(z)$. -/
theorem IsCoerciveCLM.mem_setResolvent_compCLMLeft_iff {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {M : H → Set H} {lam : ℝ} (hlam : 0 < lam) {x z : H} :
    z ∈ setResolvent (compCLMLeft E M) lam x ↔ lam⁻¹ • hE.equiv.symm (x - z) ∈ M z := by
  rw [mem_setResolvent_iff_mem hlam.ne', mem_compCLMLeft_iff]
  constructor
  · rintro ⟨v, hv, heq⟩
    have hveq : v = lam⁻¹ • hE.equiv.symm (x - z) := by
      rw [← map_smul, ← heq, hE.equiv_symm_apply]
    rwa [← hveq]
  · intro hv
    exact ⟨lam⁻¹ • hE.equiv.symm (x - z), hv, by rw [map_smul, hE.apply_equiv_symm]⟩

/-- Unique solvability of the warped resolvent $(I + \lambda E M)^{-1}(x)$ for coercive $E$,
maximally monotone $M$, and $\lambda > 0$ on a real Hilbert space. -/
theorem IsCoerciveCLM.existsUnique_mem_setResolvent_compCLMLeft {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {M : H → Set H} (hM : IsMaximalMonotone M)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ∃! z : H, z ∈ setResolvent (compCLMLeft E M) lam x := by
  obtain ⟨c', hc', hle'⟩ := hE.symm
  let L : H →L[ℝ] H := lam⁻¹ • hE.equiv.symm.toContinuousLinearMap
  let k : ℝ := c' / lam
  have hk_pos : 0 < k := div_pos hc' hlam
  let S : H →L[ℝ] H := k⁻¹ • L - 1
  have hS : ∀ z : H, 0 ≤ ⟪z, S z⟫_ℝ := fun z ↦ by
    have hcoeff : k⁻¹ * lam⁻¹ = c'⁻¹ := by dsimp only [k]; field_simp [hc'.ne', hlam.ne']
    have hS_apply : S z = c'⁻¹ • hE.equiv.symm.toContinuousLinearMap z - z := by
      dsimp only [S, L]
      rw [sub_apply, smul_apply, smul_apply, one_apply_eq_self, smul_smul, hcoeff]
    rw [hS_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (hE.equiv.symm.toContinuousLinearMap z) z]
    have hmul : ‖z‖ ^ 2 ≤ c'⁻¹ * ⟪hE.equiv.symm.toContinuousLinearMap z, z⟫_ℝ := by
      rw [mul_comm, le_mul_inv_iff₀ hc', mul_comm]
      exact hle' z
    linarith
  have hmax : IsMaximalMonotone (opAdd (opSmul k⁻¹ M) (ofFun S)) :=
    (hM.opSmul (inv_pos.mpr hk_pos)).add_continuousLinearMap hS
  obtain ⟨z, hz⟩ := hmax.surjective_id_add (k⁻¹ • L x)
  simp only [mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff] at hz
  obtain ⟨_, ⟨u, hu, rfl⟩, _, rfl, heq⟩ := hz
  have hu_eq : u = lam⁻¹ • hE.equiv.symm (x - z) := by
    have hadd : k⁻¹ • u + (k⁻¹ • L z - z) = k⁻¹ • L x - z := heq
    have hsub : k⁻¹ • u = k⁻¹ • L (x - z) := by
      rw [map_sub]
      have h0 : k⁻¹ • u + k⁻¹ • L z = k⁻¹ • L x := by
        have h1 : (k⁻¹ • u + (k⁻¹ • L z - z)) + z = (k⁻¹ • L x - z) + z := congrArg (· + z) hadd
        simpa [sub_add_cancel, add_assoc] using h1
      rw [smul_sub]
      exact eq_sub_of_add_eq h0
    have huL : u = L (x - z) := smul_right_injective H (inv_ne_zero hk_pos.ne') hsub
    exact huL
  have hz_mem : z ∈ setResolvent (compCLMLeft E M) lam x :=
    (hE.mem_setResolvent_compCLMLeft_iff hlam).mpr (hu_eq ▸ hu)
  refine ⟨z, hz_mem, fun z' hz' ↦ ?_⟩
  dsimp only at hz'
  rw [hE.mem_setResolvent_compCLMLeft_iff hlam] at hz'
  have hu' : lam⁻¹ • hE.equiv.symm (x - z') ∈ M z' := hz'
  have hmono := hM.isSetMonotone hu' (hu_eq ▸ hu)
  have hdiff : lam⁻¹ • hE.equiv.symm (x - z') - lam⁻¹ • hE.equiv.symm (x - z) =
      -(lam⁻¹ • hE.equiv.symm (z' - z)) := by
    rw [← smul_sub, ← map_sub, show (x - z') - (x - z) = -(z' - z) by abel, map_neg, smul_neg]
  rw [hdiff, inner_neg_right, real_inner_smul_right, neg_nonneg, real_inner_comm] at hmono
  have hle0 : ⟪hE.equiv.symm.toContinuousLinearMap (z' - z), z' - z⟫_ℝ ≤ 0 :=
    nonpos_of_mul_nonpos_right hmono (inv_pos.mpr hlam)
  have hsq0 : c' * ‖z' - z‖ ^ 2 ≤ 0 := (hle' (z' - z)).trans hle0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hsq0 hc') (sq_nonneg _))))

/-- Under coercivity of $E$, maximal monotonicity of $M$, and $\lambda > 0$, the set-valued
warped resolvent `setResolvent (compCLMLeft E M) lam x` is the singleton
`{resolvent (compCLMLeft E M) lam x}`. -/
theorem IsCoerciveCLM.setResolvent_compCLMLeft_eq_singleton {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {M : H → Set H} (hM : IsMaximalMonotone M)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    setResolvent (compCLMLeft E M) lam x = {resolvent (compCLMLeft E M) lam x} := by
  obtain ⟨z, hz, huniq⟩ := hE.existsUnique_mem_setResolvent_compCLMLeft hM hlam x
  have hex : ∃ w : H, ∃ u ∈ compCLMLeft E M w, w + lam • u = x :=
    ⟨z, mem_setResolvent_iff.mp hz⟩
  have hres : resolvent (compCLMLeft E M) lam x ∈ setResolvent (compCLMLeft E M) lam x :=
    mem_setResolvent_iff.mpr (resolvent_spec_of_exists hex)
  ext w
  rw [Set.mem_singleton_iff]
  exact ⟨fun hw ↦ (huniq w hw).trans (huniq _ hres).symm, fun hw ↦ hw ▸ hres⟩

/-- Fundamental inclusion for the warped resolvent:
$\lambda^{-1} E^{-1}(x - J_{\lambda E M}(x)) \in M(J_{\lambda E M}(x))$. -/
theorem IsCoerciveCLM.resolvent_compCLMLeft_mem {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {M : H → Set H} (hM : IsMaximalMonotone M) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    lam⁻¹ • hE.equiv.symm (x - resolvent (compCLMLeft E M) lam x) ∈
      M (resolvent (compCLMLeft E M) lam x) := by
  rw [← hE.mem_setResolvent_compCLMLeft_iff hlam,
    hE.setResolvent_compCLMLeft_eq_singleton hM hlam x, Set.mem_singleton_iff]

/-- Inclusion characterization of the warped resolvent:
$z = J_{\lambda E M}(x) \iff \lambda^{-1} E^{-1}(x - z) \in M(z)$. -/
theorem IsCoerciveCLM.eq_resolvent_compCLMLeft_iff {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {M : H → Set H} (hM : IsMaximalMonotone M) {lam : ℝ} (hlam : 0 < lam) {x z : H} :
    z = resolvent (compCLMLeft E M) lam x ↔ lam⁻¹ • hE.equiv.symm (x - z) ∈ M z := by
  rw [← hE.mem_setResolvent_compCLMLeft_iff hlam,
    hE.setResolvent_compCLMLeft_eq_singleton hM hlam x, Set.mem_singleton_iff]

/-- Explicit Lipschitz bound for the warped resolvent $J_{\lambda E M}$: if $c' > 0$ is a
coercivity constant of $E^{-1}$, then
$\|J_{\lambda E M}(x_1) - J_{\lambda E M}(x_2)\| \le \frac{\|E^{-1}\|}{c'} \|x_1 - x_2\|$. -/
theorem IsCoerciveCLM.norm_resolvent_compCLMLeft_sub_le {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {M : H → Set H} (hM : IsMaximalMonotone M) {lam c' : ℝ} (hlam : 0 < lam) (hc' : 0 < c')
    (hle' : ∀ z : H, c' * ‖z‖ ^ 2 ≤ ⟪hE.equiv.symm.toContinuousLinearMap z, z⟫_ℝ)
    (x₁ x₂ : H) :
    ‖resolvent (compCLMLeft E M) lam x₁ - resolvent (compCLMLeft E M) lam x₂‖ ≤
      (‖hE.equiv.symm.toContinuousLinearMap‖ / c') * ‖x₁ - x₂‖ := by
  set r₁ : H := resolvent (compCLMLeft E M) lam x₁
  set r₂ : H := resolvent (compCLMLeft E M) lam x₂
  have hmono := hM.isSetMonotone (hE.resolvent_compCLMLeft_mem hM hlam x₁)
    (hE.resolvent_compCLMLeft_mem hM hlam x₂)
  have hdiff : lam⁻¹ • hE.equiv.symm (x₁ - r₁) - lam⁻¹ • hE.equiv.symm (x₂ - r₂) =
      lam⁻¹ • (hE.equiv.symm (x₁ - x₂) - hE.equiv.symm (r₁ - r₂)) := by
    rw [← smul_sub, ← map_sub, ← map_sub]
    congr 2
    abel
  rw [hdiff, real_inner_smul_right, inner_sub_right] at hmono
  have hsub_nn := nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hlam)
  have hinner : ⟪hE.equiv.symm.toContinuousLinearMap (r₁ - r₂), r₁ - r₂⟫_ℝ ≤
      ⟪r₁ - r₂, hE.equiv.symm.toContinuousLinearMap (x₁ - x₂)⟫_ℝ := by
    change ⟪hE.equiv.symm (r₁ - r₂), r₁ - r₂⟫_ℝ ≤ ⟪r₁ - r₂, hE.equiv.symm (x₁ - x₂)⟫_ℝ
    rw [real_inner_comm (r₁ - r₂) (hE.equiv.symm (r₁ - r₂))]
    linarith
  have hquad : c' * ‖r₁ - r₂‖ ^ 2 ≤
      (‖hE.equiv.symm.toContinuousLinearMap‖ * ‖x₁ - x₂‖) * ‖r₁ - r₂‖ := by
    calc c' * ‖r₁ - r₂‖ ^ 2 ≤ ⟪hE.equiv.symm.toContinuousLinearMap (r₁ - r₂), r₁ - r₂⟫_ℝ :=
          hle' (r₁ - r₂)
      _ ≤ ⟪r₁ - r₂, hE.equiv.symm.toContinuousLinearMap (x₁ - x₂)⟫_ℝ := hinner
      _ ≤ ‖r₁ - r₂‖ * ‖hE.equiv.symm.toContinuousLinearMap (x₁ - x₂)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖r₁ - r₂‖ * (‖hE.equiv.symm.toContinuousLinearMap‖ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hE.equiv.symm.toContinuousLinearMap.le_opNorm _)
            (norm_nonneg _)
      _ = (‖hE.equiv.symm.toContinuousLinearMap‖ * ‖x₁ - x₂‖) * ‖r₁ - r₂‖ := by ring
  by_cases hr : r₁ - r₂ = 0
  · rw [hr, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hc'.le) (norm_nonneg _)
  · have hmul : c' * ‖r₁ - r₂‖ ≤ ‖hE.equiv.symm.toContinuousLinearMap‖ * ‖x₁ - x₂‖ :=
      le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hquad) (norm_pos_iff.mpr hr)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc', mul_comm]
    exact hmul

/-- Lipschitz continuity of the warped resolvent `resolvent (compCLMLeft E M) lam` with explicit
constant `‖hE.equiv.symm.toContinuousLinearMap‖ / c'`. -/
theorem IsCoerciveCLM.lipschitzWith_resolvent_compCLMLeft {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {M : H → Set H} (hM : IsMaximalMonotone M) {lam c' : ℝ} (hlam : 0 < lam) (hc' : 0 < c')
    (hle' : ∀ z : H, c' * ‖z‖ ^ 2 ≤ ⟪hE.equiv.symm.toContinuousLinearMap z, z⟫_ℝ) :
    LipschitzWith ⟨‖hE.equiv.symm.toContinuousLinearMap‖ / c',
        div_nonneg (norm_nonneg _) hc'.le⟩ (resolvent (compCLMLeft E M) lam) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hE.norm_resolvent_compCLMLeft_sub_le hM hlam hc' hle' x₁ x₂

/-- Every warped resolvent `resolvent (compCLMLeft E M) lam` for coercive $E$, maximally
monotone $M$, and $\lambda > 0$ is globally Lipschitz continuous. -/
theorem IsCoerciveCLM.exists_lipschitzWith_resolvent_compCLMLeft {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {M : H → Set H} (hM : IsMaximalMonotone M)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ≥0, LipschitzWith K (resolvent (compCLMLeft E M) lam) := by
  obtain ⟨c', hc', hle'⟩ := hE.symm
  exact ⟨_, hE.lipschitzWith_resolvent_compCLMLeft hM hlam hc' hle'⟩

end WarpedResolvent

/-! ### Generalized One-Sided Parallel-Sum Identity -/

section ParallelSum

/-- Membership characterization for the one-sided parallel sum $(M^{-1} + \lambda E)^{-1}$:
$u \in (M^{-1} + \lambda E)^{-1}(x) \iff u \in M(x - \lambda E u)$. -/
theorem mem_opInv_opAdd_smul_ofFun_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {M : H → Set H} {E : H → H} {lam : ℝ} {x u : H} :
    u ∈ opInv (opAdd (opInv M) (ofFun fun y ↦ lam • E y)) x ↔ u ∈ M (x - lam • E u) := by
  simp only [mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · rintro ⟨a, ha, _, rfl, heq⟩
    rwa [show x - lam • E u = a by rw [← heq]; abel]
  · intro hu
    exact ⟨x - lam • E u, hu, lam • E u, rfl, sub_add_cancel x (lam • E u)⟩

section HilbertParallelSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Generalized one-sided parallel-sum formula**: for coercive $E : H \to_L H$, maximally
monotone $M$, and $\lambda > 0$,
$(M^{-1} + \lambda E)^{-1}(x) = \{\lambda^{-1} E^{-1}(x - J_{\lambda E M}(x))\}$. -/
theorem IsCoerciveCLM.opInv_opAdd_smul_eq_singleton {E : H →L[ℝ] H} (hE : IsCoerciveCLM E)
    {M : H → Set H} (hM : IsMaximalMonotone M) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    opInv (opAdd (opInv M) (ofFun fun y ↦ lam • E y)) x =
      {lam⁻¹ • hE.equiv.symm (x - resolvent (compCLMLeft E M) lam x)} := by
  ext u
  rw [Set.mem_singleton_iff, mem_opInv_opAdd_smul_ofFun_iff]
  constructor
  · intro hu
    have hmem : lam⁻¹ • hE.equiv.symm (x - (x - lam • E u)) ∈ M (x - lam • E u) := by
      rwa [sub_sub_cancel, map_smul, hE.equiv_symm_apply, inv_smul_smul₀ hlam.ne']
    have heq := (hE.eq_resolvent_compCLMLeft_iff hM hlam).mpr hmem
    have hE_eq : E u = E (lam⁻¹ • hE.equiv.symm (x - resolvent (compCLMLeft E M) lam x)) := by
      rw [map_smul, hE.apply_equiv_symm, ← heq, sub_sub_cancel, inv_smul_smul₀ hlam.ne']
    simpa only [hE.equiv_symm_apply] using congrArg hE.equiv.symm hE_eq
  · intro hu
    subst hu
    have hx_sub : x - lam • E (lam⁻¹ • hE.equiv.symm (x - resolvent (compCLMLeft E M) lam x)) =
        resolvent (compCLMLeft E M) lam x := by
      rw [map_smul, hE.apply_equiv_symm, smul_inv_smul₀ hlam.ne', sub_sub_cancel]
    rw [hx_sub]
    exact hE.resolvent_compCLMLeft_mem hM hlam x

/-- Specialization of the one-sided parallel-sum formula to $E = \mathrm{Id}$:
$(M^{-1} + \lambda I)^{-1}(x) = \{{}^\lambda M(x)\}$. -/
theorem opInv_opAdd_smul_id_eq_singleton_yosidaApprox {M : H → Set H} (hM : IsMaximalMonotone M)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    opInv (opAdd (opInv M) (ofFun fun y : H ↦ lam • y)) x = {yosidaApprox M lam x} := by
  have heq := (isCoerciveCLM_id (H := H)).opInv_opAdd_smul_eq_singleton hM hlam x
  have hsymm : (isCoerciveCLM_id (H := H)).equiv.symm
      (x - resolvent (compCLMLeft (ContinuousLinearMap.id ℝ H) M) lam x) =
      x - resolvent M lam x := by
    rw [compCLMLeft_id]
    exact (isCoerciveCLM_id (H := H)).equiv_symm_eq_of_eq rfl
  simpa only [ContinuousLinearMap.id_apply, hsymm, yosidaApprox_apply] using heq

end HilbertParallelSum

end ParallelSum

/-! ### Gram Contractions and Step-Size Contraction Bounds -/

section GramContraction

section HilbertGram

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Sufficient condition for $I - \alpha C C^\dagger$ to be nonexpansive: if $0 \le \alpha$ and
$\alpha \|C\|^2 \le 2$, then $\|I - \alpha C C^\dagger\| \le 1$. -/
theorem norm_one_sub_smul_comp_adjoint_le_one (C : H₁ →L[ℝ] H₂) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α * ‖C‖ ^ 2 ≤ 2) :
    ‖(1 : H₂ →L[ℝ] H₂) - α • (C.comp C.adjoint)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq : ‖((1 : H₂ →L[ℝ] H₂) - α • (C.comp C.adjoint)) z‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * α * ‖C.adjoint z‖ ^ 2 + α ^ 2 * ‖C (C.adjoint z)‖ ^ 2 := by
    rw [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, mul_pow,
      real_inner_smul_right, ← C.adjoint_inner_left (C.adjoint z) z,
      real_inner_self_eq_norm_sq]
    ring
  have hCnorm : ‖C (C.adjoint z)‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖C.adjoint z‖ ^ 2 := by
    calc ‖C (C.adjoint z)‖ ^ 2 ≤ (‖C‖ * ‖C.adjoint z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
      _ = ‖C‖ ^ 2 * ‖C.adjoint z‖ ^ 2 := by ring
  have hdiff : α ^ 2 * ‖C (C.adjoint z)‖ ^ 2 ≤ 2 * α * ‖C.adjoint z‖ ^ 2 := by
    calc α ^ 2 * ‖C (C.adjoint z)‖ ^ 2 ≤ α ^ 2 * (‖C‖ ^ 2 * ‖C.adjoint z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hCnorm (sq_nonneg _)
      _ = α * (α * ‖C‖ ^ 2) * ‖C.adjoint z‖ ^ 2 := by ring
      _ ≤ α * 2 * ‖C.adjoint z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 hα0) (sq_nonneg _)
      _ = 2 * α * ‖C.adjoint z‖ ^ 2 := by ring
  linarith

/-- Interval corollary of `norm_one_sub_smul_comp_adjoint_le_one`: if
$\alpha \in [0, 2 / \|C\|^2]$, then $\|I - \alpha C C^\dagger\| \le 1$. -/
theorem norm_one_sub_smul_comp_adjoint_le_one_of_mem_Icc (C : H₁ →L[ℝ] H₂) {α : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / ‖C‖ ^ 2)) :
    ‖(1 : H₂ →L[ℝ] H₂) - α • (C.comp C.adjoint)‖ ≤ 1 := by
  refine norm_one_sub_smul_comp_adjoint_le_one C hα.1 ?_
  by_cases hC0 : C = 0
  · simp [hC0]
  · have hCpos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC0)
    exact (le_div_iff₀ hCpos).mp hα.2

/-- Exact Gram-contraction characterization: for any nonzero bounded linear operator
$C : H_1 \to_L H_2$ between real Hilbert spaces,
$\|I - \alpha C C^\dagger\| \le 1 \iff \alpha \in [0, 2 / \|C\|^2]$. -/
theorem norm_one_sub_smul_comp_adjoint_le_one_iff {C : H₁ →L[ℝ] H₂} (hC : C ≠ 0) (α : ℝ) :
    ‖(1 : H₂ →L[ℝ] H₂) - α • (C.comp C.adjoint)‖ ≤ 1 ↔ α ∈ Set.Icc 0 (2 / ‖C‖ ^ 2) := by
  refine ⟨fun hT ↦ ?_, norm_one_sub_smul_comp_adjoint_le_one_of_mem_Icc C⟩
  set G : H₂ →L[ℝ] H₂ := C.comp C.adjoint
  set T : H₂ →L[ℝ] H₂ := (1 : H₂ →L[ℝ] H₂) - α • G
  have hG_symm : (G : H₂ →ₗ[ℝ] H₂).IsSymmetric := fun x y ↦ by
    simp only [G, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hG_norm : ‖G‖ = ‖C‖ ^ 2 := by
    have hG_eq : G = C.adjoint.adjoint.comp C.adjoint := by simp [G]
    rw [hG_eq, ContinuousLinearMap.norm_adjoint_comp_self, LinearIsometryEquiv.norm_map, sq]
  have hray_G : ∀ z : H₂, G.rayleighQuotient z = ‖C.adjoint z‖ ^ 2 / ‖z‖ ^ 2 := fun z ↦ by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    simp only [G, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hray_T : ∀ z : H₂, z ≠ 0 → T.rayleighQuotient z = 1 - α * G.rayleighQuotient z := by
    intro z hz
    have hzn : ‖z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne'
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, hray_G]
    simp only [T, sub_apply, one_apply_eq_self, smul_apply, G, ContinuousLinearMap.comp_apply,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [← C.adjoint_inner_right (C.adjoint z) z, real_inner_self_eq_norm_sq]
    field_simp [hzn]
  have hbounds : ∀ z : H₂, z ≠ 0 → 0 ≤ α * G.rayleighQuotient z ∧ α * G.rayleighQuotient z ≤ 2 :=
    fun z hz ↦ by
      have habs : |1 - α * G.rayleighQuotient z| ≤ 1 := by
        rw [← hray_T z hz]
        exact (T.rayleighQuotient_le_norm z).trans hT
      rw [abs_le] at habs
      constructor <;> linarith
  have hadj_ne : C.adjoint ≠ 0 := fun h ↦ hC (by simpa using congrArg ContinuousLinearMap.adjoint h)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : H₂, C.adjoint z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hadj_ne (ContinuousLinearMap.ext hall)
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀ (by rw [h, map_zero])
  have hGz₀ : 0 < G.rayleighQuotient z₀ := by
    rw [hray_G]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz₀))
      (sq_pos_of_pos (norm_pos_iff.mpr hz₀_ne))
  have hα0 : 0 ≤ α := nonneg_of_mul_nonneg_left (hbounds z₀ hz₀_ne).1 hGz₀
  refine ⟨hα0, ?_⟩
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · positivity
  · have hsup_le : ∀ z : H₂, |G.rayleighQuotient z| ≤ 2 / α := fun z ↦ by
      have hGnn : 0 ≤ G.rayleighQuotient z := by rw [hray_G]; positivity
      rw [abs_of_nonneg hGnn, le_div_iff₀ hα_pos, mul_comm]
      by_cases hz : z = 0
      · simp [hz]
      · exact (hbounds z hz).2
    have hnorm_le : ‖C‖ ^ 2 ≤ 2 / α := by
      rw [← hG_norm, G.norm_eq_iSup_rayleighQuotient hG_symm]
      exact ciSup_le hsup_le
    have hCpos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC)
    exact (le_div_iff₀ hCpos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hα_pos).mp hnorm_le)

end HilbertGram

section CoerciveContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quantitative contraction bound for $I - \alpha E$ when $E$ is coercive (not necessarily
symmetric): if $c \|x\|^2 \le \langle E x, x \rangle$ for all $x \in H$, $0 < \alpha$, and
$\alpha \|E\|^2 < 2 c$ (which forces $c > 0$), then $\|I - \alpha E\| < 1$. -/
theorem IsCoerciveCLM.norm_one_sub_smul_lt_one {E : H →L[ℝ] H} {c α : ℝ}
    (hle : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ)
    (hα0 : 0 < α) (hα_lt : α * ‖E‖ ^ 2 < 2 * c) :
    ‖(1 : H →L[ℝ] H) - α • E‖ < 1 := by
  by_cases hsub : Subsingleton H
  · have hzero : (1 : H →L[ℝ] H) - α • E = 0 :=
      ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ 0
    rw [hzero, norm_zero]
    exact zero_lt_one
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hc_le : c ≤ ‖E‖ := by
      have h1 : c * ‖v‖ ^ 2 ≤ ‖E‖ * ‖v‖ ^ 2 := by
        calc c * ‖v‖ ^ 2 ≤ ⟪E v, v⟫_ℝ := hle v
          _ ≤ ‖E v‖ * ‖v‖ := real_inner_le_norm (E v) v
          _ ≤ (‖E‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (E.le_opNorm v) (norm_nonneg v)
          _ = ‖E‖ * ‖v‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right h1 hv_pos
    let q : ℝ := 1 - 2 * α * c + α ^ 2 * ‖E‖ ^ 2
    have hq_nn : 0 ≤ q := by
      have h1 : (1 - α * ‖E‖) ^ 2 ≤ q := by
        dsimp only [q]
        nlinarith [mul_nonneg hα0.le (sub_nonneg.mpr hc_le)]
      exact (sq_nonneg _).trans h1
    have hq_lt : q < 1 := by
      dsimp only [q]
      have hpos : 0 < α * (2 * c - α * ‖E‖ ^ 2) := mul_pos hα0 (sub_pos.mpr hα_lt)
      linarith
    have hbound : ‖(1 : H →L[ℝ] H) - α • E‖ ≤ Real.sqrt q := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg q) fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg x)),
        mul_pow, Real.sq_sqrt hq_nn]
      have hsq : ‖((1 : H →L[ℝ] H) - α • E) x‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * α * ⟪E x, x⟫_ℝ + α ^ 2 * ‖E x‖ ^ 2 := by
        rw [sub_apply, one_apply_eq_self, smul_apply, norm_sub_sq_real, norm_smul,
          Real.norm_of_nonneg hα0.le, mul_pow, real_inner_smul_right, real_inner_comm x (E x)]
        ring
      have hEx : ‖E x‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖x‖ ^ 2 := by
        calc ‖E x‖ ^ 2 ≤ (‖E‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm x) 2
          _ = ‖E‖ ^ 2 * ‖x‖ ^ 2 := by ring
      have h2ac : 2 * α * (c * ‖x‖ ^ 2) ≤ 2 * α * ⟪E x, x⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hle x) (by linarith)
      have ha2 : α ^ 2 * ‖E x‖ ^ 2 ≤ α ^ 2 * (‖E‖ ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hEx (sq_nonneg _)
      dsimp only [q]
      linarith
    exact hbound.trans_lt (by simpa using Real.sqrt_lt_sqrt hq_nn hq_lt)

/-- For every coercive continuous linear operator $E : H \to_L H$ and every $\lambda > 0$, there
exists $\mu > 0$ such that $\|I - (\lambda \mu) E\| < 1$. -/
theorem IsCoerciveCLM.exists_pos_norm_one_sub_smul_lt_one {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ mu > 0, ‖(1 : H →L[ℝ] H) - (lam * mu) • E‖ < 1 := by
  by_cases hsub : Subsingleton H
  · refine ⟨1, zero_lt_one, ?_⟩
    have hzero : (1 : H →L[ℝ] H) - (lam * 1) • E = 0 :=
      ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ 0
    rw [hzero, norm_zero]
    exact zero_lt_one
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨c, hc, hle⟩ := hE
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hE0 : E ≠ 0 := fun h0 ↦
      hv (@Subsingleton.elim H (IsCoerciveCLM.subsingleton_of_eq_zero ⟨c, hc, hle⟩ h0) v 0)
    have hEnorm : 0 < ‖E‖ := norm_pos_iff.mpr hE0
    let mu : ℝ := c / (lam * ‖E‖ ^ 2)
    have hmu : 0 < mu := div_pos hc (mul_pos hlam (sq_pos_of_pos hEnorm))
    have hα_pos : 0 < lam * mu := mul_pos hlam hmu
    have hα_eq : (lam * mu) * ‖E‖ ^ 2 = c := by
      dsimp only [mu]
      field_simp [hlam.ne', hEnorm.ne']
    exact ⟨mu, hmu, IsCoerciveCLM.norm_one_sub_smul_lt_one hle hα_pos (by linarith)⟩

end CoerciveContraction

end GramContraction

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-symmetric coercive continuous linear operator on $\mathbb{R}^2$:
$(x_0, x_1) \mapsto (x_0 - x_1,\, x_0 + x_1)$. -/
noncomputable def skewCoercive2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 - x 1 else x 0 + x 1
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
theorem skewCoercive2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    skewCoercive2 x 0 = x 0 - x 1 := by
  simp [skewCoercive2]

@[simp]
theorem skewCoercive2_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    skewCoercive2 x 1 = x 0 + x 1 := by
  simp [skewCoercive2]

/-- `skewCoercive2` is coercive with constant $1$. -/
theorem isCoerciveCLM_skewCoercive2 : IsCoerciveCLM skewCoercive2 := by
  refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
  rw [one_mul, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, skewCoercive2_apply_zero,
    skewCoercive2_apply_one]
  ring_nf
  exact le_rfl

/-- `skewCoercive2` is not symmetric on $\mathbb{R}^2$. -/
theorem not_isSymmetric_skewCoercive2 : ¬ skewCoercive2.toLinearMap.IsSymmetric := by
  intro hsymm
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
  have heq := hsymm e₀ e₁
  rw [ContinuousLinearMap.coe_coe] at heq
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at heq
  simp only [RCLike.inner_apply, conj_trivial, skewCoercive2_apply_zero,
    skewCoercive2_apply_one, e₀, e₁] at heq
  norm_num at heq

/-- Nontrivial witness of a non-symmetric coercive continuous linear operator on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isCoerciveCLM_not_isSymmetric :
    ∃ E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsCoerciveCLM E ∧ ¬ E.toLinearMap.IsSymmetric :=
  ⟨skewCoercive2, isCoerciveCLM_skewCoercive2, not_isSymmetric_skewCoercive2⟩

/-- Negative witness: `-ContinuousLinearMap.id ℝ H` is not positive semidefinite on any nontrivial
real inner product space. -/
theorem not_isPosSemidefCLM_neg_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsPosSemidefCLM (-ContinuousLinearMap.id ℝ H) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle := h v
  simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
    real_inner_self_eq_norm_sq, neg_nonneg] at hle
  linarith

/-- Negative witness: `-ContinuousLinearMap.id ℝ H` is not coercive on any nontrivial real inner
product space. -/
theorem not_isCoerciveCLM_neg_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ¬ IsCoerciveCLM (-ContinuousLinearMap.id ℝ H) := fun h ↦
  not_isPosSemidefCLM_neg_id h.isPosSemidefCLM

/-- Sharpness witness separating `IsPosSemidefCLM` from `IsCoerciveCLM`: the zero operator is
positive semidefinite, yet not coercive on any nontrivial real inner product space. -/
theorem not_isCoerciveCLM_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    IsPosSemidefCLM (0 : H →L[ℝ] H) ∧ ¬ IsCoerciveCLM (0 : H →L[ℝ] H) :=
  ⟨fun x ↦ by simp, fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have := h.subsingleton_of_eq_zero rfl
    exact hv (Subsingleton.elim v 0)⟩

/-- Coordinate projection $\mathbb{R}^2 \to_L \mathbb{R}^1$, $(x_0, x_1) \mapsto x_0$, witnessing
a surjective rectangular map with coercive $C C^\dagger$. -/
noncomputable def projFirst2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

/-- `projFirst2.comp projFirst2.adjoint` is coercive via `IsCoerciveCLM.comp_adjoint_of_finrank`.
-/
theorem isCoerciveCLM_projFirst2_comp_adjoint :
    IsCoerciveCLM (projFirst2.comp projFirst2.adjoint) := by
  refine IsCoerciveCLM.comp_adjoint_of_finrank projFirst2 ?_
  have htop : LinearMap.range projFirst2.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y 0 else 0, ?_⟩
    ext i
    fin_cases i
    simp [projFirst2]
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- Boundary witness for `norm_one_sub_smul_comp_adjoint_le_one_iff`: for
$C = \mathrm{Id}_H$ on a nontrivial real Hilbert space, $\alpha = 2 / \|C\|^2 = 2$ attains
$\|I - 2 C C^\dagger\| = 1$. -/
theorem norm_one_sub_two_smul_id_comp_adjoint_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ‖(1 : H →L[ℝ] H) - (2 : ℝ) • ((ContinuousLinearMap.id ℝ H).comp
      (ContinuousLinearMap.id ℝ H).adjoint)‖ = 1 := by
  have heq : (1 : H →L[ℝ] H) - (2 : ℝ) • ((ContinuousLinearMap.id ℝ H).comp
      (ContinuousLinearMap.id ℝ H).adjoint) = -ContinuousLinearMap.id ℝ H := by
    ext x
    rw [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, neg_apply,
      ContinuousLinearMap.id_apply, two_smul]
    abel
  rw [heq, norm_neg, ContinuousLinearMap.norm_id]

/-- Sharpness witness for `norm_one_sub_smul_comp_adjoint_le_one_iff`: for
$C = \mathrm{Id}_H$ on a nontrivial real Hilbert space, every $\alpha \notin [0, 2]$ violates
$\|I - \alpha C C^\dagger\| \le 1$. -/
theorem one_lt_norm_one_sub_smul_id_comp_adjoint_of_notMem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {α : ℝ}
    (hα : α ∉ Set.Icc (0 : ℝ) 2) :
    1 < ‖(1 : H →L[ℝ] H) - α • ((ContinuousLinearMap.id ℝ H).comp
      (ContinuousLinearMap.id ℝ H).adjoint)‖ := by
  have hne : ContinuousLinearMap.id ℝ H ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    exact hv (by simpa using congrArg (fun L : H →L[ℝ] H ↦ L v) h0)
  have hiff := norm_one_sub_smul_comp_adjoint_le_one_iff hne α
  rw [ContinuousLinearMap.norm_id, one_pow, div_one] at hiff
  exact lt_of_not_ge (fun hle ↦ hα (hiff.mp hle))

end Witnesses

end PaperLib.MonotoneOperator
