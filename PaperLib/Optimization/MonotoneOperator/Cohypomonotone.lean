module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

/-!
# Hypomonotone and Co-Hypomonotone Set-Valued Operators

Hypomonotonicity, co-hypomonotonicity (weak cocoercivity), and the weak Minty variational
inequality for set-valued operators $A : H \to \mathcal{P}(H)$ on real inner product and Hilbert
spaces, resolvent single-valuedness and cocoercivity for hypomonotone operators, the
forward-backward residual operator, and planar rotation-scaling and sharpness witnesses.

## Main declarations

- **Core predicates**: `MonotoneOperator.IsSetHypomonotone`,
  `MonotoneOperator.isSetHypomonotone_def`, `MonotoneOperator.isSetHypomonotone_iff`,
  `MonotoneOperator.isSetHypomonotone_iff_isSetStronglyMonotone`,
  `MonotoneOperator.IsSetCohypomonotone`, `MonotoneOperator.isSetCohypomonotone_def`,
  `MonotoneOperator.isSetCohypomonotone_iff`, `MonotoneOperator.IsWeakMintyAt`,
  `MonotoneOperator.isWeakMintyAt_def`, `MonotoneOperator.isWeakMintyAt_iff`.
- **Equivalences & transfers**: `MonotoneOperator.isSetCohypomonotone_zero_iff`,
  `MonotoneOperator.isSetHypomonotone_zero_iff`, `MonotoneOperator.isSetCohypomonotone_iff_opInv`,
  `MonotoneOperator.isSetCohypomonotone_iff_isSetStronglyMonotone_opInv`,
  `MonotoneOperator.isSetCohypomonotone_neg_ofFun_iff`,
  `MonotoneOperator.IsSetMonotone.isSetCohypomonotone`,
  `MonotoneOperator.IsSetMonotone.isSetHypomonotone`,
  `MonotoneOperator.IsSetCohypomonotone.mono`, `MonotoneOperator.IsSetHypomonotone.mono`,
  `MonotoneOperator.IsSetCohypomonotone.isWeakMintyAt`,
  `MonotoneOperator.isSetHypomonotone_of_norm_sub_le`,
  `MonotoneOperator.isSetHypomonotone_of_lipschitzWith`,
  `MonotoneOperator.isSetCohypomonotone_of_hypomonotone_and_subregular`.
- **Hypomonotone resolvents & single-valued resolvent API**:
  `MonotoneOperator.isSetStronglyMonotone_id_add_opSmul_of_isSetHypomonotone`,
  `MonotoneOperator.isAtMostSingleValued_setResolvent_of_isSetHypomonotone`,
  `MonotoneOperator.isCocoercive_of_mem_setResolvent_isSetHypomonotone`,
  `MonotoneOperator.lipschitzWith_of_mem_setResolvent_isSetHypomonotone`,
  `MonotoneOperator.HasSingleValuedResolvent`, `MonotoneOperator.hasSingleValuedResolvent_def`,
  `MonotoneOperator.hasSingleValuedResolvent_iff`,
  `MonotoneOperator.HasSingleValuedResolvent.mem_setResolvent`,
  `MonotoneOperator.HasSingleValuedResolvent.eq_of_mem_setResolvent`,
  `MonotoneOperator.HasSingleValuedResolvent.isAtMostSingleValued`,
  `MonotoneOperator.HasSingleValuedResolvent.eq_iff`,
  `MonotoneOperator.HasSingleValuedResolvent.eq_iff_mem`,
  `MonotoneOperator.HasSingleValuedResolvent.resolvent_eq`,
  `MonotoneOperator.IsMaximalMonotone.hasSingleValuedResolvent`.
- **Forward-backward residual**: `MonotoneOperator.fbResidual`, `MonotoneOperator.fbResidual_def`,
  `MonotoneOperator.fbResidual_apply`, `MonotoneOperator.fbResidual_sub_mem`,
  `MonotoneOperator.fbResidual_eq_zero_iff_mem_zeroSet`,
  `MonotoneOperator.norm_fbResidual_le_norm_of_mem`.
- **Planar spiral operator & sharpness witnesses**: `MonotoneOperator.planarSpiralOp`,
  `MonotoneOperator.planarSpiralOp_def`, `MonotoneOperator.planarSpiralOp_apply_zero`,
  `MonotoneOperator.planarSpiralOp_apply_one`, `MonotoneOperator.planarSpiralOp_zero`,
  `MonotoneOperator.planarSpiralOp_sub`, `MonotoneOperator.inner_planarSpiralOp_self`,
  `MonotoneOperator.norm_sq_planarSpiralOp`, `MonotoneOperator.lipschitzWith_planarSpiralOp`,
  `MonotoneOperator.isSetCohypomonotone_planarSpiralOp`,
  `MonotoneOperator.not_isSetMonotone_planarSpiralOp`,
  `MonotoneOperator.exists_nontrivial_isSetCohypomonotone_not_isSetMonotone`,
  `MonotoneOperator.exists_isWeakMintyAt_not_isSetCohypomonotone`,
  `MonotoneOperator.isSetHypomonotone_ofFun_neg_one`,
  `MonotoneOperator.setResolvent_ofFun_neg_one_zero_eq_univ`,
  `MonotoneOperator.exists_isSetHypomonotone_not_isAtMostSingleValued_setResolvent`,
  `MonotoneOperator.exists_nontrivial_fbResidual_witness`.

## References

* Quoc Tran-Dinh, *Extragradient-Type Methods with $\mathcal{O} (1/k)$ Last-Iterate Convergence
  Rates for Co-Hypomonotone Inclusions*, arXiv:2302.04099 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Hypomonotonicity, Co-Hypomonotonicity, and Weak Minty Conditions -/

section HypoCohypoDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ on a real inner product space is
*$\mu$-hypomonotone* if $-\mu \|x - y\|^2 \le \langle x - y, u - v \rangle$ for all
$(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsSetHypomonotone (μ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsSetHypomonotone`. -/
theorem isSetHypomonotone_def (μ : ℝ) (A : H → Set H) :
    IsSetHypomonotone μ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsSetHypomonotone`. -/
@[simp, grind =]
theorem isSetHypomonotone_iff {μ : ℝ} {A : H → Set H} :
    IsSetHypomonotone μ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- A set-valued operator $A$ is $\mu$-hypomonotone iff it is $(-\mu)$-strongly monotone. -/
theorem isSetHypomonotone_iff_isSetStronglyMonotone {μ : ℝ} {A : H → Set H} :
    IsSetHypomonotone μ A ↔ IsSetStronglyMonotone (-μ) A := Iff.rfl

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ on a real inner product space is
*$\rho$-co-hypomonotone* if $-\rho \|u - v\|^2 \le \langle u - v, x - y \rangle$ for all
$(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsSetCohypomonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsSetCohypomonotone`. -/
theorem isSetCohypomonotone_def (ρ : ℝ) (A : H → Set H) :
    IsSetCohypomonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsSetCohypomonotone`. -/
@[simp, grind =]
theorem isSetCohypomonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsSetCohypomonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → -ρ * ‖u - v‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ := Iff.rfl

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ satisfies the *$\rho$-weak Minty variational
inequality at $x^* \in H$* if $-\rho \|u\|^2 \le \langle u, x - x^* \rangle$ for all
$(x, u) \in \mathrm{gra}(A)$. -/
def IsWeakMintyAt (ρ : ℝ) (A : H → Set H) (xStar : H) : Prop :=
  ∀ ⦃x u : H⦄, u ∈ A x → -ρ * ‖u‖ ^ 2 ≤ ⟪u, x - xStar⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsWeakMintyAt`. -/
theorem isWeakMintyAt_def (ρ : ℝ) (A : H → Set H) (xStar : H) :
    IsWeakMintyAt ρ A xStar ↔ ∀ ⦃x u : H⦄, u ∈ A x → -ρ * ‖u‖ ^ 2 ≤ ⟪u, x - xStar⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsWeakMintyAt`. -/
@[simp, grind =]
theorem isWeakMintyAt_iff {ρ : ℝ} {A : H → Set H} {xStar : H} :
    IsWeakMintyAt ρ A xStar ↔ ∀ ⦃x u : H⦄, u ∈ A x → -ρ * ‖u‖ ^ 2 ≤ ⟪u, x - xStar⟫_ℝ := Iff.rfl

end HypoCohypoDefs

/-! ### Equivalences, Inversion, Lipschitz Bounds, and Subregularity -/

section HypoCohypoProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $0$-co-hypomonotonicity coincides with set-valued monotonicity. -/
theorem isSetCohypomonotone_zero_iff {A : H → Set H} :
    IsSetCohypomonotone 0 A ↔ IsSetMonotone A := by
  simp only [isSetCohypomonotone_iff, isSetMonotone_iff, neg_zero, zero_mul]
  exact ⟨fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact h hu hv,
    fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact h hu hv⟩

/-- $0$-hypomonotonicity coincides with set-valued monotonicity. -/
theorem isSetHypomonotone_zero_iff {A : H → Set H} :
    IsSetHypomonotone 0 A ↔ IsSetMonotone A := by
  simp only [isSetHypomonotone_iff, isSetMonotone_iff, neg_zero, zero_mul]

/-- $A$ is $\rho$-co-hypomonotone if and only if its relational inverse $A^{-1}$ is
$\rho$-hypomonotone. -/
theorem isSetCohypomonotone_iff_opInv {ρ : ℝ} {A : H → Set H} :
    IsSetCohypomonotone ρ A ↔ IsSetHypomonotone ρ (opInv A) := by
  simp only [isSetCohypomonotone_iff, isSetHypomonotone_iff, mem_opInv_iff]
  exact ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hu hv ↦ h hu hv⟩

/-- $A$ is $\rho$-co-hypomonotone if and only if $A^{-1}$ is $(-\rho)$-strongly monotone. -/
theorem isSetCohypomonotone_iff_isSetStronglyMonotone_opInv {ρ : ℝ} {A : H → Set H} :
    IsSetCohypomonotone ρ A ↔ IsSetStronglyMonotone (-ρ) (opInv A) :=
  isSetCohypomonotone_iff_opInv.trans isSetHypomonotone_iff_isSetStronglyMonotone

/-- For single-valued $F : H \to H$, `ofFun F` is $(-\beta)$-co-hypomonotone if and only if $F$ is
$\beta$-cocoercive. -/
theorem isSetCohypomonotone_neg_ofFun_iff {β : ℝ} {F : H → H} :
    IsSetCohypomonotone (-β) (ofFun F) ↔ IsCocoercive β F := by
  simp only [isSetCohypomonotone_iff, mem_ofFun_iff, isCocoercive_iff, neg_neg]
  exact ⟨fun h x y ↦ h rfl rfl, fun h x y u v hu hv ↦ by subst hu; subst hv; exact h x y⟩

/-- Every monotone set-valued operator is $\rho$-co-hypomonotone for all $\rho \ge 0$. -/
theorem IsSetMonotone.isSetCohypomonotone {A : H → Set H} (hA : IsSetMonotone A)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : IsSetCohypomonotone ρ A := fun _ _ _ _ hu hv ↦
  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (sq_nonneg _)).trans
    (by rw [real_inner_comm]; exact hA hu hv)

/-- Every monotone set-valued operator is $\mu$-hypomonotone for all $\mu \ge 0$. -/
theorem IsSetMonotone.isSetHypomonotone {A : H → Set H} (hA : IsSetMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) : IsSetHypomonotone μ A := fun _ _ _ _ hu hv ↦
  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sq_nonneg _)).trans (hA hu hv)

/-- Co-hypomonotonicity is monotone in the parameter $\rho$: $\rho_1 \le \rho_2$ implies
$\rho_2$-co-hypomonotonicity. -/
theorem IsSetCohypomonotone.mono {ρ₁ ρ₂ : ℝ} {A : H → Set H}
    (hA : IsSetCohypomonotone ρ₁ A) (h : ρ₁ ≤ ρ₂) : IsSetCohypomonotone ρ₂ A :=
  fun _ _ _ _ hu hv ↦ (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)).trans (hA hu hv)

/-- Hypomonotonicity is monotone in the parameter $\mu$: $\mu_1 \le \mu_2$ implies
$\mu_2$-hypomonotonicity. -/
theorem IsSetHypomonotone.mono {μ₁ μ₂ : ℝ} {A : H → Set H}
    (hA : IsSetHypomonotone μ₁ A) (h : μ₁ ≤ μ₂) : IsSetHypomonotone μ₂ A :=
  fun _ _ _ _ hu hv ↦ (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)).trans (hA hu hv)

/-- Any $\rho$-co-hypomonotone operator satisfies the $\rho$-weak Minty variational inequality at
every point $x^* \in \mathrm{zer}(A)$. -/
theorem IsSetCohypomonotone.isWeakMintyAt {ρ : ℝ} {A : H → Set H} {xStar : H}
    (hA : IsSetCohypomonotone ρ A) (hx : xStar ∈ zeroSet A) : IsWeakMintyAt ρ A xStar :=
  fun _ _ hu ↦ by simpa only [sub_zero] using hA hu (mem_zeroSet_iff.mp hx)

/-- Every map $F : H \to H$ satisfying $\|F(x) - F(y)\| \le L \|x - y\|$ yields an
$L$-hypomonotone operator `ofFun F`. -/
theorem isSetHypomonotone_of_norm_sub_le {L : ℝ} {F : H → H}
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) : IsSetHypomonotone L (ofFun F) := by
  rintro x y _ _ rfl rfl
  have hcs : -⟪x - y, F x - F y⟫_ℝ ≤ ‖x - y‖ * ‖F x - F y‖ := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm (x - y) (-(F x - F y))).trans_eq (by rw [norm_neg])
  have hmul : ‖x - y‖ * ‖F x - F y‖ ≤ L * ‖x - y‖ ^ 2 := by
    calc ‖x - y‖ * ‖F x - F y‖ ≤ ‖x - y‖ * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hF x y) (norm_nonneg _)
      _ = L * ‖x - y‖ ^ 2 := by ring
  linarith

/-- Every $L$-Lipschitz map $F : H \to H$ yields an $L$-hypomonotone operator `ofFun F`. -/
theorem isSetHypomonotone_of_lipschitzWith {L : NNReal} {F : H → H}
    (hF : LipschitzWith L F) : IsSetHypomonotone (L : ℝ) (ofFun F) :=
  isSetHypomonotone_of_norm_sub_le fun x y ↦ by simpa [dist_eq_norm] using hF.dist_le_mul x y

/-- A $\mu$-hypomonotone operator ($\mu \ge 0$) satisfying the subregularity / inverse-Lipschitz
bound $\|x - y\| \le \kappa \|u - v\|$ ($\kappa \ge 0$) across $\mathrm{gra}(A)$ is
$(\mu \kappa^2)$-co-hypomonotone. -/
theorem isSetCohypomonotone_of_hypomonotone_and_subregular {μ κ : ℝ} {A : H → Set H}
    (hA : IsSetHypomonotone μ A) (hμ : 0 ≤ μ) (hκ : 0 ≤ κ)
    (hsub : ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ‖x - y‖ ≤ κ * ‖u - v‖) :
    IsSetCohypomonotone (μ * κ ^ 2) A := by
  intro x y u v hu hv
  have hsq : ‖x - y‖ ^ 2 ≤ κ ^ 2 * ‖u - v‖ ^ 2 := by
    have hmul := mul_le_mul (hsub hu hv) (hsub hu hv) (norm_nonneg _)
      (mul_nonneg hκ (norm_nonneg _))
    linarith [show ‖x - y‖ ^ 2 = ‖x - y‖ * ‖x - y‖ by ring,
      show κ ^ 2 * ‖u - v‖ ^ 2 = (κ * ‖u - v‖) * (κ * ‖u - v‖) by ring]
  have hbound : -(μ * κ ^ 2) * ‖u - v‖ ^ 2 ≤ -μ * ‖x - y‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hμ]
  exact hbound.trans (by rw [real_inner_comm]; exact hA hu hv)

end HypoCohypoProps

/-! ### Resolvents of Hypomonotone Operators and Single-Valued Resolvent API -/

section HypoResolvent

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $T : H \to \mathcal{P}(H)$ is $\mu$-hypomonotone and $\eta \ge 0$, then
$\mathrm{Id} + \eta T$ is $(1 - \eta \mu)$-strongly monotone. -/
theorem isSetStronglyMonotone_id_add_opSmul_of_isSetHypomonotone {μ η : ℝ} {T : H → Set H}
    (hT : IsSetHypomonotone μ T) (hη : 0 ≤ η) :
    IsSetStronglyMonotone (1 - η * μ) (opAdd (ofFun id) (opSmul η T)) := by
  rw [isSetStronglyMonotone_iff]
  rintro x y _ _ ⟨w₁, hw₁, _, ⟨u, hu, rfl⟩, rfl⟩ ⟨w₂, hw₂, _, ⟨v, hv, rfl⟩, rfl⟩
  rw [mem_ofFun_iff, id_eq] at hw₁ hw₂
  rw [hw₁, hw₂]
  dsimp only
  rw [show (x + η • u) - (y + η • v) = (x - y) + η • (u - v) by rw [smul_sub]; abel,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  have hmul : η * (-μ * ‖x - y‖ ^ 2) ≤ η * ⟪x - y, u - v⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hT hu hv) hη
  linarith

/-- If $T$ is $\mu$-hypomonotone, $\eta \ge 0$, and $\eta \mu < 1$, then the set-valued resolvent
$J_{\eta T}$ is at most single-valued. -/
theorem isAtMostSingleValued_setResolvent_of_isSetHypomonotone {μ η : ℝ} {T : H → Set H}
    (hT : IsSetHypomonotone μ T) (hη : 0 ≤ η) (hημ : η * μ < 1) :
    IsAtMostSingleValued (setResolvent T η) := by
  rw [isAtMostSingleValued_iff]
  intro y x₁ hx₁ x₂ hx₂
  have h1 : y ∈ opAdd (ofFun id) (opSmul η T) x₁ := by
    rwa [setResolvent_def, mem_opInv_iff] at hx₁
  have h2 : y ∈ opAdd (ofFun id) (opSmul η T) x₂ := by
    rwa [setResolvent_def, mem_opInv_iff] at hx₂
  have hstrong := isSetStronglyMonotone_id_add_opSmul_of_isSetHypomonotone hT hη h1 h2
  rw [sub_self, inner_zero_right] at hstrong
  have hpos : 0 < 1 - η * μ := sub_pos.mpr hημ
  have hle0 : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hstrong hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

/-- If $T$ is $\mu$-hypomonotone and $\eta \ge 0$, then every selection $J : H \to H$ satisfying
$J(u) \in J_{\eta T}(u)$ for all $u \in H$ is $(1 - \eta \mu)$-cocoercive. -/
theorem isCocoercive_of_mem_setResolvent_isSetHypomonotone {μ η : ℝ} {T : H → Set H}
    (hT : IsSetHypomonotone μ T) (hη : 0 ≤ η) {J : H → H} (hJ : ∀ u : H, J u ∈ setResolvent T η u) :
    IsCocoercive (1 - η * μ) J := by
  rw [isCocoercive_iff]
  intro u v
  have h1 : u ∈ opAdd (ofFun id) (opSmul η T) (J u) := by
    simpa only [setResolvent_def, mem_opInv_iff] using hJ u
  have h2 : v ∈ opAdd (ofFun id) (opSmul η T) (J v) := by
    simpa only [setResolvent_def, mem_opInv_iff] using hJ v
  exact isSetStronglyMonotone_id_add_opSmul_of_isSetHypomonotone hT hη h1 h2

/-- If $T$ is $\mu$-hypomonotone, $\eta \ge 0$, $\eta \mu < 1$, and $J(u) \in J_{\eta T}(u)$
for all $u \in H$, then $J$ is $(1 - \eta \mu)^{-1}$-Lipschitz. -/
theorem lipschitzWith_of_mem_setResolvent_isSetHypomonotone {μ η : ℝ} {T : H → Set H}
    (hT : IsSetHypomonotone μ T) (hη : 0 ≤ η) (hημ : η * μ < 1) {J : H → H}
    (hJ : ∀ u : H, J u ∈ setResolvent T η u) :
    LipschitzWith (Real.toNNReal (1 - η * μ)⁻¹) J :=
  (isCocoercive_of_mem_setResolvent_isSetHypomonotone hT hη hJ).lipschitzWith (sub_pos.mpr hημ)

end InnerProduct

section SingleValuedResolvent

section Monoid

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- A single-valued map $J : H \to H$ is a *single-valued resolvent* of $T : H \to \mathcal{P}(H)$
at step $\eta \in \mathbb{R}$ if $J_{\eta T}(u) = \{J(u)\}$ for every $u \in H$. -/
def HasSingleValuedResolvent (T : H → Set H) (η : ℝ) (J : H → H) : Prop :=
  ∀ u : H, setResolvent T η u = {J u}

/-- Definitional unfolding of `MonotoneOperator.HasSingleValuedResolvent`. -/
theorem hasSingleValuedResolvent_def (T : H → Set H) (η : ℝ) (J : H → H) :
    HasSingleValuedResolvent T η J ↔ ∀ u : H, setResolvent T η u = {J u} := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.HasSingleValuedResolvent`. -/
@[simp, grind =]
theorem hasSingleValuedResolvent_iff {T : H → Set H} {η : ℝ} {J : H → H} :
    HasSingleValuedResolvent T η J ↔ ∀ u : H, setResolvent T η u = {J u} := Iff.rfl

/-- Membership in the set-valued resolvent for a `HasSingleValuedResolvent` witness. -/
theorem HasSingleValuedResolvent.mem_setResolvent {T : H → Set H} {η : ℝ} {J : H → H}
    (hJ : HasSingleValuedResolvent T η J) (u : H) : J u ∈ setResolvent T η u := by
  rw [hJ u]; exact Set.mem_singleton (J u)

/-- Uniqueness of solutions in `setResolvent T η u` for a `HasSingleValuedResolvent` witness. -/
theorem HasSingleValuedResolvent.eq_of_mem_setResolvent {T : H → Set H} {η : ℝ} {J : H → H}
    (hJ : HasSingleValuedResolvent T η J) {u x : H} (hx : x ∈ setResolvent T η u) : x = J u := by
  rwa [hJ u, Set.mem_singleton_iff] at hx

/-- A `HasSingleValuedResolvent` witness guarantees `IsAtMostSingleValued (setResolvent T η)`. -/
theorem HasSingleValuedResolvent.isAtMostSingleValued {T : H → Set H} {η : ℝ} {J : H → H}
    (hJ : HasSingleValuedResolvent T η J) : IsAtMostSingleValued (setResolvent T η) :=
  fun u ↦ by rw [hJ u]; exact Set.subsingleton_singleton

/-- Resolvent-equation characterization of a single-valued resolvent:
$J(u) = x \iff \exists v \in T(x),\, x + \eta v = u$. -/
theorem HasSingleValuedResolvent.eq_iff {T : H → Set H} {η : ℝ} {J : H → H}
    (hJ : HasSingleValuedResolvent T η J) {u x : H} :
    J u = x ↔ ∃ v ∈ T x, x + η • v = u := by
  rw [eq_comm, ← Set.mem_singleton_iff, ← hJ u, mem_setResolvent_iff]

/-- Any single-valued resolvent `J` coincides with the selected `resolvent T η`. -/
theorem HasSingleValuedResolvent.resolvent_eq {T : H → Set H} {η : ℝ} {J : H → H}
    (hJ : HasSingleValuedResolvent T η J) : resolvent T η = J := by
  funext u
  have hex : ∃ x : H, ∃ v ∈ T x, x + η • v = u :=
    ⟨J u, mem_setResolvent_iff.mp (hJ.mem_setResolvent u)⟩
  exact hJ.eq_of_mem_setResolvent (mem_setResolvent_iff.mpr (resolvent_spec_of_exists hex))

end Monoid

/-- Inclusion characterization of a single-valued resolvent for $\eta \ne 0$:
$J(u) = x \iff \eta^{-1}(u - x) \in T(x)$. -/
theorem HasSingleValuedResolvent.eq_iff_mem {H : Type*} [AddCommGroup H] [Module ℝ H]
    {T : H → Set H} {η : ℝ} {J : H → H} (hJ : HasSingleValuedResolvent T η J) (hη : η ≠ 0)
    {u x : H} : J u = x ↔ η⁻¹ • (u - x) ∈ T x := by
  rw [eq_comm, ← Set.mem_singleton_iff, ← hJ u, mem_setResolvent_iff_mem hη]

/-- Every maximally monotone operator $T$ on a real Hilbert space has single-valued resolvent
`resolvent T η` for every $\eta > 0$. -/
theorem IsMaximalMonotone.hasSingleValuedResolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → Set H} (hT : IsMaximalMonotone T)
    {η : ℝ} (hη : 0 < η) : HasSingleValuedResolvent T η (resolvent T η) :=
  fun u ↦ hT.setResolvent_eq_singleton_resolvent hη u

end SingleValuedResolvent

end HypoResolvent

/-! ### Forward-Backward Residual Operator -/

section ForwardBackwardResidual

section GroupDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The forward-backward residual operator
$\mathcal{G}_\eta(x) = \eta^{-1}(x - J(x - \eta F(x)))$. -/
noncomputable def fbResidual (F J : H → H) (η : ℝ) (x : H) : H :=
  η⁻¹ • (x - J (x - η • F x))

/-- Definitional unfolding of `MonotoneOperator.fbResidual`. -/
theorem fbResidual_def (F J : H → H) (η : ℝ) :
    fbResidual F J η = fun x ↦ η⁻¹ • (x - J (x - η • F x)) := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.fbResidual`. -/
@[simp, grind =]
theorem fbResidual_apply (F J : H → H) (η : ℝ) (x : H) :
    fbResidual F J η x = η⁻¹ • (x - J (x - η • F x)) := rfl

/-- Fundamental forward-backward inclusion: for $\eta \ne 0$ and a single-valued resolvent $J$ of
$T$, $\mathcal{G}_\eta(x) - F(x) \in T(J(x - \eta F(x)))$. -/
theorem fbResidual_sub_mem {T : H → Set H} {F J : H → H} {η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) (x : H) :
    fbResidual F J η x - F x ∈ T (J (x - η • F x)) := by
  have hmem := (hJ.eq_iff_mem hη).mp (rfl : J (x - η • F x) = J (x - η • F x))
  have hrew : η⁻¹ • ((x - η • F x) - J (x - η • F x)) = fbResidual F J η x - F x := by
    rw [show (x - η • F x) - J (x - η • F x) = (x - J (x - η • F x)) - η • F x by abel,
      smul_sub, inv_smul_smul₀ hη, fbResidual_apply]
  rwa [← hrew]

/-- For $\eta \ne 0$ and a single-valued resolvent $J$ of $T$, the forward-backward residual
$\mathcal{G}_\eta(x)$ vanishes if and only if $x \in \mathrm{zer}(F + T)$. -/
theorem fbResidual_eq_zero_iff_mem_zeroSet {T : H → Set H} {F J : H → H} {η : ℝ}
    (hη : η ≠ 0) (hJ : HasSingleValuedResolvent T η J) (x : H) :
    fbResidual F J η x = 0 ↔ x ∈ zeroSet (opAdd (ofFun F) T) := by
  rw [mem_zeroSet_iff, mem_opAdd_iff, fbResidual_apply, smul_eq_zero,
    or_iff_right (inv_ne_zero hη), sub_eq_zero, eq_comm, hJ.eq_iff_mem hη]
  have hneg : η⁻¹ • ((x - η • F x) - x) = -F x := by
    rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hη]
  rw [hneg]
  refine ⟨fun hFx ↦ ⟨F x, rfl, -F x, hFx, add_neg_cancel _⟩, ?_⟩
  rintro ⟨_, h1, v, hv, hsum⟩
  rw [mem_ofFun_iff] at h1
  rw [h1] at hsum
  rw [← eq_neg_of_add_eq_zero_right hsum]
  exact hv

end GroupDefs

/-- For $\eta > 0$, a $1$-Lipschitz single-valued resolvent $J$ of $T$, and any
$w \in (F + T)(x)$, the forward-backward residual satisfies $\|\mathcal{G}_\eta(x)\| \le \|w\|$.
-/
theorem norm_fbResidual_le_norm_of_mem {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : H → Set H} {F J : H → H} {η : ℝ} (hη : 0 < η) (hJ : HasSingleValuedResolvent T η J)
    (hJ_lip : LipschitzWith 1 J) {x w : H} (hw : w ∈ opAdd (ofFun F) T x) :
    ‖fbResidual F J η x‖ ≤ ‖w‖ := by
  rcases mem_opAdd_iff.mp hw with ⟨_, hFx, v, hv, rfl⟩
  rw [mem_ofFun_iff] at hFx
  subst hFx
  have hfixed : J (x - η • F x + η • (F x + v)) = x := by
    rw [hJ.eq_iff_mem hη.ne']
    have hrew : (x - η • F x + η • (F x + v)) - x = η • v := by
      rw [smul_add]; abel
    rwa [hrew, inv_smul_smul₀ hη.ne']
  have hdist : ‖J (x - η • F x + η • (F x + v)) - J (x - η • F x)‖ ≤
      ‖(x - η • F x + η • (F x + v)) - (x - η • F x)‖ := by
    simpa [dist_eq_norm] using hJ_lip.dist_le_mul (x - η • F x + η • (F x + v)) (x - η • F x)
  rw [hfixed, add_sub_cancel_left] at hdist
  rw [fbResidual_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
  calc η⁻¹ * ‖x - J (x - η • F x)‖
      ≤ η⁻¹ * ‖η • (F x + v)‖ := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hη.le)
    _ = ‖F x + v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη.le, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]

end ForwardBackwardResidual

/-! ### Planar Rotation-Scaling Operator and Sharpness Witnesses -/

section PlanarSpiral

/-- The planar linear rotation-scaling operator
$S_{a,b}(x_0, x_1) = (a x_0 - b x_1,\, b x_0 + a x_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def planarSpiralOp (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * x 0 - b * x 1, b * x 0 + a * x 1]

/-- Definitional unfolding of `MonotoneOperator.planarSpiralOp`. -/
theorem planarSpiralOp_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSpiralOp a b x = WithLp.toLp 2 ![a * x 0 - b * x 1, b * x 0 + a * x 1] := rfl

/-- First coordinate evaluation of `MonotoneOperator.planarSpiralOp`. -/
@[simp, grind =]
theorem planarSpiralOp_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSpiralOp a b x 0 = a * x 0 - b * x 1 := rfl

/-- Second coordinate evaluation of `MonotoneOperator.planarSpiralOp`. -/
@[simp, grind =]
theorem planarSpiralOp_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSpiralOp a b x 1 = b * x 0 + a * x 1 := rfl

/-- `planarSpiralOp a b` vanishes at `0`. -/
@[simp]
theorem planarSpiralOp_zero (a b : ℝ) : planarSpiralOp a b 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Linearity under subtraction for `MonotoneOperator.planarSpiralOp`. -/
theorem planarSpiralOp_sub (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarSpiralOp a b (x - y) = planarSpiralOp a b x - planarSpiralOp a b y := by
  ext i; fin_cases i <;> simp <;> ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

/-- Inner-product identity $\langle S_{a,b}(x), x \rangle = a \|x\|^2$. -/
theorem inner_planarSpiralOp_self (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarSpiralOp a b x, x⟫_ℝ = a * ‖x‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, norm_sq_finTwo]
  simp only [RCLike.inner_apply, conj_trivial, planarSpiralOp_apply_zero, planarSpiralOp_apply_one]
  ring

/-- Squared-norm identity $\|S_{a,b}(x)\|^2 = (a^2 + b^2)\|x\|^2$. -/
theorem norm_sq_planarSpiralOp (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSpiralOp a b x‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_sq_finTwo, norm_sq_finTwo, planarSpiralOp_apply_zero, planarSpiralOp_apply_one]
  ring

/-- `planarSpiralOp a b` is $\sqrt{a^2 + b^2}$-Lipschitz. -/
theorem lipschitzWith_planarSpiralOp (a b : ℝ) :
    LipschitzWith ⟨Real.sqrt (a ^ 2 + b ^ 2), Real.sqrt_nonneg _⟩ (planarSpiralOp a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← planarSpiralOp_sub]
  have hsq : ‖planarSpiralOp a b (x - y)‖ ^ 2 ≤
      (Real.sqrt (a ^ 2 + b ^ 2) * ‖x - y‖) ^ 2 := by
    rw [norm_sq_planarSpiralOp, mul_pow, Real.sq_sqrt (by positivity)]
  have hnn : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) * ‖x - y‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- For $a^2 + b^2 > 0$, `ofFun (planarSpiralOp a b)` is $(-a / (a^2 + b^2))$-co-hypomonotone. -/
theorem isSetCohypomonotone_planarSpiralOp {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    IsSetCohypomonotone (-a / (a ^ 2 + b ^ 2)) (ofFun (planarSpiralOp a b)) := by
  rw [isSetCohypomonotone_iff]
  rintro x y _ _ rfl rfl
  rw [← planarSpiralOp_sub, inner_planarSpiralOp_self, norm_sq_planarSpiralOp]
  have hcancel : -(-a / (a ^ 2 + b ^ 2)) * ((a ^ 2 + b ^ 2) * ‖x - y‖ ^ 2) = a * ‖x - y‖ ^ 2 := by
    field_simp [hab.ne']
  linarith

/-- For $a < 0$, `ofFun (planarSpiralOp a b)` is not monotone. -/
theorem not_isSetMonotone_planarSpiralOp {a b : ℝ} (ha : a < 0) :
    ¬ IsSetMonotone (ofFun (planarSpiralOp a b)) := by
  intro hmono
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hineq := hmono (x := e₀) (y := 0) rfl rfl
  rw [sub_zero, planarSpiralOp_zero, sub_zero, real_inner_comm, inner_planarSpiralOp_self,
    norm_sq_finTwo] at hineq
  have he0 : e₀ 0 = 1 := rfl
  have he1 : e₀ 1 = 0 := rfl
  rw [he0, he1] at hineq
  linarith

end PlanarSpiral

section Witnesses

/-- Nontrivial planar witness separating co-hypomonotonicity from monotonicity:
`ofFun (planarSpiralOp (-1) 2)` on `EuclideanSpace ℝ (Fin 2)` is $(1/5)$-co-hypomonotone and
non-monotone. -/
theorem exists_nontrivial_isSetCohypomonotone_not_isSetMonotone :
    ∃ (ρ : ℝ) (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))),
      0 < ρ ∧ (graph A).Nonempty ∧ IsSetCohypomonotone ρ A ∧ ¬ IsSetMonotone A := by
  refine ⟨1 / 5, ofFun (planarSpiralOp (-1) 2), by norm_num, ⟨(0, 0), by simp⟩, ?_,
    not_isSetMonotone_planarSpiralOp (b := 2) (by norm_num)⟩
  have h := isSetCohypomonotone_planarSpiralOp (a := -1) (b := 2) (by norm_num)
  rwa [show -((-1 : ℝ)) / ((-1 : ℝ) ^ 2 + 2 ^ 2) = 1 / 5 by norm_num] at h

/-- Sharpness witness on $\mathbb{R}$ separating weak Minty from co-hypomonotonicity:
the spike operator $A(x) = \{1\}$ for $x = 1$ and $\{0\}$ otherwise satisfies
$0 \in \mathrm{zer}(A)$ and the $0$-weak Minty condition at $0$, yet is not $\rho$-co-hypomonotone
for any $\rho \in \mathbb{R}$. -/
theorem exists_isWeakMintyAt_not_isSetCohypomonotone :
    ∃ A : ℝ → Set ℝ, (0 : ℝ) ∈ zeroSet A ∧ IsWeakMintyAt 0 A 0 ∧
      ∀ ρ : ℝ, ¬ IsSetCohypomonotone ρ A := by
  classical
  let f : ℝ → ℝ := fun x ↦ if x = 1 then 1 else 0
  refine ⟨ofFun f, by simp [f], ?_, fun ρ hco ↦ ?_⟩
  · intro x u hu
    rw [mem_ofFun_iff] at hu
    subst hu
    by_cases hx : x = 1 <;> simp [f, hx]
  · let y : ℝ := 2 + max 0 ρ
    have hy_ne : y ≠ 1 := by linarith [le_max_left 0 ρ]
    have hle := hco (x := 1) (y := y) (u := 1) (v := 0) (by simp [f]) (by simp [f, hy_ne])
    simp only [sub_zero, norm_one, one_pow, mul_one, real_inner_eq_re_inner,
      RCLike.re_to_real] at hle
    have hin : ⟪(1 : ℝ), 1 - y⟫_ℝ = 1 - y := by simp
    rw [hin] at hle
    linarith [le_max_right 0 ρ]

/-- On any real inner product space, `ofFun (-id)` is $1$-hypomonotone. -/
theorem isSetHypomonotone_ofFun_neg_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsSetHypomonotone (1 : ℝ) (ofFun (fun x : H ↦ -x)) := by
  rintro x y _ _ rfl rfl
  rw [show -x - (-y) = -(x - y) by abel, inner_neg_right, real_inner_self_eq_norm_sq, neg_one_mul]

/-- For `T = ofFun (fun x : H ↦ -x)` at step $\eta = 1$, `setResolvent T 1 0 = Set.univ`. -/
theorem setResolvent_ofFun_neg_one_zero_eq_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : setResolvent (ofFun (fun x : H ↦ -x)) 1 0 = Set.univ := by
  ext x
  simp only [mem_setResolvent_iff, mem_ofFun_iff, one_smul, Set.mem_univ, iff_true]
  exact ⟨-x, rfl, add_neg_cancel x⟩

/-- Threshold sharpness witness at $\eta \mu = 1$: on any nontrivial real inner product space,
$T(x) = \{-x\}$ is $1$-hypomonotone, yet at $\eta = 1$ ($\eta \mu = 1$) `setResolvent T 1` is not
at most single-valued. -/
theorem exists_isSetHypomonotone_not_isAtMostSingleValued_setResolvent (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ η : ℝ) (T : H → Set H), 0 ≤ η ∧ η * μ = 1 ∧ IsSetHypomonotone μ T ∧
      ¬ IsAtMostSingleValued (setResolvent T η) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨1, 1, ofFun (fun x : H ↦ -x), zero_le_one, one_mul 1, isSetHypomonotone_ofFun_neg_one, ?_⟩
  intro hsingle
  have hsub := hsingle 0
  rw [setResolvent_ofFun_neg_one_zero_eq_univ] at hsub
  exact hv (hsub trivial trivial)

/-- Non-degenerate joint witness for `HasSingleValuedResolvent` and `fbResidual` on
`EuclideanSpace ℝ (Fin 2)` with $T = \mathrm{Id}$, $F = S_{-1,2}$, $\eta = 1$, and
$J(u) = \tfrac{1}{2} u$. -/
theorem exists_nontrivial_fbResidual_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (F J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      HasSingleValuedResolvent T 1 J ∧ LipschitzWith 1 J ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        fbResidual F J 1 x = 0 ↔ x ∈ zeroSet (opAdd (ofFun F) T)) ∧
      (∀ x w : EuclideanSpace ℝ (Fin 2),
        w ∈ opAdd (ofFun F) T x → ‖fbResidual F J 1 x‖ ≤ ‖w‖) ∧
      fbResidual F J 1 x₀ ≠ 0 := by
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun id
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp (-1) 2
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ (1 / 2 : ℝ) • u
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hJ_res : HasSingleValuedResolvent T 1 J := by
    intro u
    ext x
    rw [mem_setResolvent_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, hsum⟩
      rw [mem_ofFun_iff, id_eq] at hv
      rw [hv, one_smul] at hsum
      have h2 : (2 : ℝ) • x = u := by
        calc (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = u := hsum
      calc x = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by rw [smul_smul]; norm_num
        _ = J u := by rw [h2]
    · rintro rfl
      refine ⟨J u, rfl, ?_⟩
      rw [one_smul]
      calc (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • u :=
            (add_smul _ _ _).symm
        _ = u := by norm_num
  have hJ_lip : LipschitzWith 1 J := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    dsimp only [J]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg (u - v)]
  refine ⟨T, F, J, x₀, hJ_res, hJ_lip,
    fun x ↦ fbResidual_eq_zero_iff_mem_zeroSet one_ne_zero hJ_res x,
    fun x w hw ↦ norm_fbResidual_le_norm_of_mem zero_lt_one hJ_res hJ_lip hw, ?_⟩
  intro h0
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
  have hF1 : F x₀ 1 = 2 := by
    dsimp only [F, x₀]
    rw [planarSpiralOp_apply_one]
    change 2 * (1 : ℝ) + -1 * 0 = 2
    norm_num
  have hx1 : x₀ 1 = 0 := rfl
  simp only [fbResidual_apply, inv_one, one_smul, PiLp.sub_apply, PiLp.smul_apply, J,
    smul_eq_mul, hx1, hF1, PiLp.zero_apply] at h1
  norm_num at h1

end Witnesses

end MonotoneOperator
