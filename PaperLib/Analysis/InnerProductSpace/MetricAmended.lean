module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Metric-Amended Hilbert Spaces and Dyson Unitary Equivalences

Given a strictly positive bounded operator $\Theta \in \mathcal{B}(H)$ on an inner product space
$H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`), replacing the ambient inner
product by the $\Theta$-weighted pairing $\langle u, v \rangle_\Theta = \langle u, \Theta v \rangle$
produces the metric-amended inner product space `InnerProductSpace.MetricAmended Θ hΘ`. Elementary
coercivity and Cauchy--Schwarz estimates show that the induced norm is equivalent to the ambient
norm, making the canonical identification `MetricAmended.iota` a continuous linear and uniform
isomorphism and transferring completeness from $H$ to `MetricAmended Θ hΘ`.

For complete Hilbert spaces $H, H'$ and a bounded invertible linear isomorphism
$\Omega \colon H \xrightarrow{\sim} H'$, we construct the induced metric operator
`InnerProductSpace.dysonMetric Ω = Ω† ∘L Ω` and pullback metric
`InnerProductSpace.pullbackMetric Ω Θ' = Ω† ∘L Θ' ∘L Ω`, prove strict positivity of both,
construct the unitary equivalences `MetricAmended.dysonUnitary` and `MetricAmended.pullbackUnitary`,
characterize self-adjointness of bounded operators in $\mathcal{H}_\Theta$ via the intertwining
identity $A^\dagger \Theta = \Theta A$, and establish composition laws under
$\Omega_1.\mathrm{trans}\;\Omega_2$.

## Main declarations

* `ContinuousLinearMap.isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit`,
  `IsStrictlyPositive.isSymmetric`, `IsStrictlyPositive.re_inner_nonneg`,
  `InnerProductSpace.IsStrictlyPositive.isSelfAdjoint`: characterizations and projections for
  strictly positive bounded operators.
* `InnerProductSpace.re_inner_le_opNorm_mul_norm_sq`,
  `InnerProductSpace.exists_coercive_bound`: elementary Cauchy--Schwarz upper bound and uniform
  quadratic-form coercivity lower bound for strictly positive operators over `RCLike 𝕜`.
* `InnerProductSpace.MetricAmended`, `InnerProductSpace.MetricAmended.of`,
  `InnerProductSpace.MetricAmended.innerCore`, `InnerProductSpace.MetricAmended.inner_def`,
  `InnerProductSpace.MetricAmended.norm_sq_eq`, `InnerProductSpace.MetricAmended.norm_eq`,
  `InnerProductSpace.MetricAmended.norm_le`,
  `InnerProductSpace.MetricAmended.exists_norm_symm_le`,
  `InnerProductSpace.MetricAmended.iota`, `InnerProductSpace.MetricAmended.uniformEquiv`,
  `InnerProductSpace.MetricAmended.instCompleteSpace`: the $\Theta$-amended inner product and
  Hilbert space structure, norm equivalence, topological/uniform isomorphism, and completeness.
* `InnerProductSpace.MetricAmended.braFunctional`,
  `InnerProductSpace.MetricAmended.braFunctional_apply`,
  `InnerProductSpace.MetricAmended.braFunctional_eq_ambient`: amended bra functional in
  `StrongDual 𝕜 (MetricAmended Θ hΘ)` and its ambient Riesz representation.
* `InnerProductSpace.MetricAmended.conjIota`,
  `InnerProductSpace.MetricAmended.isSelfAdjoint_conjIota_iff`,
  `InnerProductSpace.isSelfAdjoint_dysonConj_iff`,
  `InnerProductSpace.dysonMetric_eq_one_iff`: conjugation of bounded operators to
  `MetricAmended Θ hΘ`, characterization of $\Theta$-self-adjointness via
  $A^\dagger \Theta = \Theta A$, and unitarity criterion $\Omega^\dagger \Omega = I$.
* `InnerProductSpace.dysonMetric`, `InnerProductSpace.pullbackMetric`,
  `InnerProductSpace.isStrictlyPositive_dysonMetric`,
  `InnerProductSpace.isStrictlyPositive_pullbackMetric`,
  `InnerProductSpace.MetricAmended.congr`,
  `InnerProductSpace.MetricAmended.dysonUnitary`,
  `InnerProductSpace.MetricAmended.pullbackUnitary`,
  `InnerProductSpace.dysonMetric_trans`, `InnerProductSpace.pullbackMetric_trans`,
  `InnerProductSpace.dysonUnitary_trans`, `InnerProductSpace.pullbackUnitary_trans`: induced
  metrics, strict positivity, unitary equivalences, and composition laws.

## References

* Miloslav Znojil, *Hybrid form of quantum theory with non-Hermitian Hamiltonians*,
  arXiv:2211.10633 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

/-! ### Strictly Positive Bounded Operators -/

namespace ContinuousLinearMap

section StrictPositivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A bounded operator `Θ : H →L[𝕜] H` over `RCLike 𝕜` is strictly positive if and only if it is
symmetric, has nonnegative quadratic form `RCLike.re ⟪x, Θ x⟫_𝕜`, and is a unit in `H →L[𝕜] H`. -/
theorem isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit (Θ : H →L[𝕜] H) :
    IsStrictlyPositive Θ ↔
      Θ.IsSymmetric ∧ (∀ x : H, 0 ≤ RCLike.re ⟪x, Θ x⟫_𝕜) ∧ IsUnit Θ := by
  rw [IsStrictlyPositive.iff_of_unital, nonneg_iff_isPositive, isPositive_def, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun x ↦ ?_
  rw [reApplyInnerSelf_apply, inner_re_symm]

end StrictPositivity

end ContinuousLinearMap

namespace IsStrictlyPositive

section InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A strictly positive bounded operator on an inner product space is symmetric. -/
theorem isSymmetric {Θ : H →L[𝕜] H} (hΘ : IsStrictlyPositive Θ) : Θ.IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hΘ.nonneg).isSymmetric

/-- A strictly positive bounded operator on an inner product space satisfies
`0 ≤ RCLike.re ⟪x, Θ x⟫_𝕜` for all `x : H`. -/
theorem re_inner_nonneg {Θ : H →L[𝕜] H} (hΘ : IsStrictlyPositive Θ) (x : H) :
    0 ≤ RCLike.re ⟪x, Θ x⟫_𝕜 :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hΘ.nonneg).re_inner_nonneg_right x

end InnerProductSpace

end IsStrictlyPositive

namespace InnerProductSpace

section Coercivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A strictly positive bounded operator on a complete Hilbert space over `RCLike 𝕜` is
self-adjoint. -/
theorem IsStrictlyPositive.isSelfAdjoint [CompleteSpace H] {Θ : H →L[𝕜] H}
    (hΘ : IsStrictlyPositive Θ) : IsSelfAdjoint Θ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hΘ.nonneg).isSelfAdjoint

/-- Cauchy--Schwarz quadratic-form upper bound `RCLike.re ⟪x, Θ x⟫_𝕜 ≤ ‖Θ‖ * ‖x‖ ^ 2`. -/
theorem re_inner_le_opNorm_mul_norm_sq (Θ : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪x, Θ x⟫_𝕜 ≤ ‖Θ‖ * ‖x‖ ^ 2 := by
  calc RCLike.re ⟪x, Θ x⟫_𝕜
      ≤ ‖⟪x, Θ x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖Θ x‖ := norm_inner_le_norm x (Θ x)
    _ ≤ ‖x‖ * (‖Θ‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Θ.le_opNorm x) (norm_nonneg x)
    _ = ‖Θ‖ * ‖x‖ ^ 2 := by ring

/-- Elementary uniform coercivity bound for a strictly positive bounded operator `Θ` on an inner
product space `H` over `RCLike 𝕜`: there exists `c > 0` such that
`c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Θ x⟫_𝕜` for all `x : H`. -/
theorem exists_coercive_bound {Θ : H →L[𝕜] H} (hΘ : IsStrictlyPositive Θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Θ x⟫_𝕜 := by
  obtain ⟨u, hu⟩ := hΘ.isUnit
  set Θ_inv : H →L[𝕜] H := ↑u⁻¹
  have hinv_apply (x : H) : Θ_inv (Θ x) = x := by
    have hmul : Θ_inv * Θ = 1 := by rw [← hu, u.inv_mul]
    have hpt := DFunLike.congr_fun hmul x
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hpt
  set M : ℝ := ‖Θ‖ + 1
  set K : ℝ := ‖Θ_inv‖ + 1
  have hM : 0 < M := by positivity
  have hK : 0 < K := by positivity
  refine ⟨3 / (4 * M * K ^ 2), by positivity, fun x ↦ ?_⟩
  set y : H := Θ x
  set t : ℝ := -(2 * M)⁻¹
  have hnonneg : 0 ≤ RCLike.re ⟪x + (t : 𝕜) • y, Θ (x + (t : 𝕜) • y)⟫_𝕜 :=
    hΘ.re_inner_nonneg (x + (t : 𝕜) • y)
  have hsymm : ⟪x, Θ y⟫_𝕜 = ⟪y, y⟫_𝕜 := (hΘ.isSymmetric.apply_clm x y).symm
  have hexp : RCLike.re ⟪x + (t : 𝕜) • y, Θ (x + (t : 𝕜) • y)⟫_𝕜 =
      RCLike.re ⟪x, Θ x⟫_𝕜 + 2 * t * ‖y‖ ^ 2 + t ^ 2 * RCLike.re ⟪y, Θ y⟫_𝕜 := by
    rw [Θ.map_add, Θ.map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, mul_add]
    rw [hsymm, inner_self_eq_norm_sq (𝕜 := 𝕜) y]
    ring
  have hy_upper : RCLike.re ⟪y, Θ y⟫_𝕜 ≤ M * ‖y‖ ^ 2 := by
    calc RCLike.re ⟪y, Θ y⟫_𝕜
        ≤ ‖Θ‖ * ‖y‖ ^ 2 := re_inner_le_opNorm_mul_norm_sq Θ y
      _ ≤ M * ‖y‖ ^ 2 := by gcongr; linarith
  have ht_lin : 2 * t * ‖y‖ ^ 2 = -M⁻¹ * ‖y‖ ^ 2 := by
    have h2t : 2 * t = -M⁻¹ := by simp only [t]; field_simp
    rw [h2t]
  have ht_quad : t ^ 2 * RCLike.re ⟪y, Θ y⟫_𝕜 ≤ (4 * M)⁻¹ * ‖y‖ ^ 2 := by
    calc t ^ 2 * RCLike.re ⟪y, Θ y⟫_𝕜
        ≤ t ^ 2 * (M * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hy_upper (sq_nonneg t)
      _ = (4 * M)⁻¹ * ‖y‖ ^ 2 := by simp only [t]; field_simp; ring
  have hy_lower : 3 / (4 * M) * ‖y‖ ^ 2 ≤ RCLike.re ⟪x, Θ x⟫_𝕜 := by
    have h1 : 0 ≤ RCLike.re ⟪x, Θ x⟫_𝕜 + (-M⁻¹ * ‖y‖ ^ 2) + (4 * M)⁻¹ * ‖y‖ ^ 2 := by
      linarith
    have h2 : (-M⁻¹ * ‖y‖ ^ 2) + (4 * M)⁻¹ * ‖y‖ ^ 2 = -(3 / (4 * M) * ‖y‖ ^ 2) := by
      field_simp; ring
    linarith
  have hx_le_y : ‖x‖ ^ 2 ≤ K ^ 2 * ‖y‖ ^ 2 := by
    have hx1 : ‖x‖ ≤ K * ‖y‖ := by
      calc ‖x‖ = ‖Θ_inv y‖ := by rw [← hinv_apply x]
        _ ≤ ‖Θ_inv‖ * ‖y‖ := Θ_inv.le_opNorm y
        _ ≤ K * ‖y‖ := by gcongr; linarith
    have hx2 : ‖x‖ ^ 2 ≤ (K * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) hx1 2
    linarith [show (K * ‖y‖) ^ 2 = K ^ 2 * ‖y‖ ^ 2 by ring]
  calc 3 / (4 * M * K ^ 2) * ‖x‖ ^ 2
      ≤ 3 / (4 * M * K ^ 2) * (K ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hx_le_y (by positivity)
    _ = 3 / (4 * M) * ‖y‖ ^ 2 := by field_simp
    _ ≤ RCLike.re ⟪x, Θ x⟫_𝕜 := hy_lower

end Coercivity

/-! ### Metric-Amended Inner Product and Hilbert Space -/

/-- The $\Theta$-amended inner product space $\mathcal{H}_\Theta$ associated with a strictly
positive bounded operator `Θ : H →L[𝕜] H`, carrying the same underlying vector space `H` equipped
with the amended inner product `⟪u, v⟫_𝕜 = ⟪u.val, Θ v.val⟫_𝕜`. -/
@[ext]
structure MetricAmended {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) where
  /-- The underlying vector in the ambient inner product space `H`. -/
  val : H

namespace MetricAmended

section Basic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {Θ : H →L[𝕜] H} {hΘ : IsStrictlyPositive Θ}

/-- Additive commutative group structure on `MetricAmended Θ hΘ` inherited from `H`. -/
instance instAddCommGroup : AddCommGroup (MetricAmended Θ hΘ) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc u v w := by ext; exact add_assoc u.val v.val w.val
  zero_add u := by ext; exact zero_add u.val
  add_zero u := by ext; exact add_zero u.val
  nsmul_zero u := by ext; exact zero_nsmul u.val
  nsmul_succ n u := by ext; exact succ_nsmul u.val n
  zsmul_zero' u := by ext; exact zero_zsmul u.val
  zsmul_succ' n u := by ext; exact SubNegMonoid.zsmul_succ' n u.val
  zsmul_neg' n u := by ext; exact SubNegMonoid.zsmul_neg' n u.val
  sub_eq_add_neg u v := by ext; exact sub_eq_add_neg u.val v.val
  neg_add_cancel u := by ext; exact neg_add_cancel u.val
  add_comm u v := by ext; exact add_comm u.val v.val

/-- `𝕜`-module structure on `MetricAmended Θ hΘ` inherited from `H`. -/
instance instModule : Module 𝕜 (MetricAmended Θ hΘ) where
  smul c u := ⟨c • u.val⟩
  one_smul u := by ext; exact one_smul 𝕜 u.val
  mul_smul c d u := by ext; exact mul_smul c d u.val
  smul_zero c := by ext; exact smul_zero c
  smul_add c u v := by ext; exact smul_add c u.val v.val
  add_smul c d u := by ext; exact add_smul c d u.val
  zero_smul u := by ext; exact zero_smul 𝕜 u.val

/-- Underlying vector of `0` in `MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem val_zero : (0 : MetricAmended Θ hΘ).val = 0 := rfl

/-- Underlying vector of `u + v` in `MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem val_add (u v : MetricAmended Θ hΘ) : (u + v).val = u.val + v.val := rfl

/-- Underlying vector of `-u` in `MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem val_neg (u : MetricAmended Θ hΘ) : (-u).val = -u.val := rfl

/-- Underlying vector of `u - v` in `MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem val_sub (u v : MetricAmended Θ hΘ) : (u - v).val = u.val - v.val := rfl

/-- Underlying vector of `c • u` in `MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem val_smul (c : 𝕜) (u : MetricAmended Θ hΘ) : (c • u).val = c • u.val := rfl

/-- Canonical `𝕜`-linear equivalence identifying `H` with `MetricAmended Θ hΘ`. -/
def of : H ≃ₗ[𝕜] MetricAmended Θ hΘ where
  toFun x := ⟨x⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `MetricAmended.of`. -/
theorem of_def : (of (Θ := Θ) (hΘ := hΘ) : H → MetricAmended Θ hΘ) = MetricAmended.mk := by
  rw [of]; rfl

/-- Forward evaluation of `MetricAmended.of`. -/
@[simp, grind =]
theorem of_apply (x : H) : of (Θ := Θ) (hΘ := hΘ) x = ⟨x⟩ := by
  rw [of]; rfl

/-- Inverse evaluation of `MetricAmended.of`. -/
@[simp, grind =]
theorem of_symm_apply (u : MetricAmended Θ hΘ) : (of (Θ := Θ) (hΘ := hΘ)).symm u = u.val := by
  rw [of]; rfl

variable (Θ hΘ) in
/-- Inner product space core on `MetricAmended Θ hΘ` defined by `⟪u, v⟫_𝕜 = ⟪u.val, Θ v.val⟫_𝕜`. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core 𝕜 (MetricAmended Θ hΘ) where
  inner u v := ⟪u.val, Θ v.val⟫_𝕜
  conj_inner_symm u v := by
    rw [inner_conj_symm, hΘ.isSymmetric.apply_clm]
  re_inner_nonneg u := hΘ.re_inner_nonneg u.val
  definite u hu := by
    obtain ⟨c, hc, hcoer⟩ := exists_coercive_bound hΘ
    have hre : RCLike.re ⟪u.val, Θ u.val⟫_𝕜 = 0 := by rw [hu, map_zero]
    have hle : c * ‖u.val‖ ^ 2 ≤ 0 := hre ▸ hcoer u.val
    have hsq_le : ‖u.val‖ ^ 2 ≤ 0 := by nlinarith
    have hsq_eq : ‖u.val‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact MetricAmended.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))
  add_left u v w := by
    change ⟪u.val + v.val, Θ w.val⟫_𝕜 = ⟪u.val, Θ w.val⟫_𝕜 + ⟪v.val, Θ w.val⟫_𝕜
    exact inner_add_left u.val v.val (Θ w.val)
  smul_left u v c := by
    change ⟪c • u.val, Θ v.val⟫_𝕜 = starRingEnd 𝕜 c * ⟪u.val, Θ v.val⟫_𝕜
    exact inner_smul_left u.val (Θ v.val) c

/-- Local `InnerProductSpace.Core` instance for `MetricAmended Θ hΘ`. -/
local instance instMetricAmendedCore : InnerProductSpace.Core 𝕜 (MetricAmended Θ hΘ) :=
  innerCore Θ hΘ

/-- Normed additive commutative group structure on `MetricAmended Θ hΘ` induced by
`MetricAmended.innerCore`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MetricAmended Θ hΘ) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore Θ hΘ)

/-- `𝕜`-inner product space structure on `MetricAmended Θ hΘ` induced by
`MetricAmended.innerCore`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (MetricAmended Θ hΘ) :=
  fast_instance% InnerProductSpace.ofCore (innerCore Θ hΘ).toCore

/-- Definitional formula for the inner product on `MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem inner_def (u v : MetricAmended Θ hΘ) : ⟪u, v⟫_𝕜 = ⟪u.val, Θ v.val⟫_𝕜 := rfl

/-- Squared norm formula `‖u‖ ^ 2 = RCLike.re ⟪u.val, Θ u.val⟫_𝕜` on `MetricAmended Θ hΘ`. -/
theorem norm_sq_eq (u : MetricAmended Θ hΘ) : ‖u‖ ^ 2 = RCLike.re ⟪u.val, Θ u.val⟫_𝕜 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜) u, inner_def]

/-- Norm formula `‖u‖ = Real.sqrt (RCLike.re ⟪u.val, Θ u.val⟫_𝕜)` on `MetricAmended Θ hΘ`. -/
theorem norm_eq (u : MetricAmended Θ hΘ) :
    ‖u‖ = Real.sqrt (RCLike.re ⟪u.val, Θ u.val⟫_𝕜) := by
  rw [← norm_sq_eq u, Real.sqrt_sq (norm_nonneg u)]

/-- Upper bound `‖u‖ ≤ Real.sqrt ‖Θ‖ * ‖u.val‖` on `MetricAmended Θ hΘ`. -/
theorem norm_le (u : MetricAmended Θ hΘ) : ‖u‖ ≤ Real.sqrt ‖Θ‖ * ‖u.val‖ := by
  rw [norm_eq u]
  calc Real.sqrt (RCLike.re ⟪u.val, Θ u.val⟫_𝕜)
      ≤ Real.sqrt (‖Θ‖ * ‖u.val‖ ^ 2) :=
        Real.sqrt_le_sqrt (re_inner_le_opNorm_mul_norm_sq Θ u.val)
    _ = Real.sqrt ‖Θ‖ * ‖u.val‖ := by
        rw [Real.sqrt_mul (norm_nonneg Θ), Real.sqrt_sq (norm_nonneg u.val)]

/-- Reverse norm bound: there exists `C > 0` such that `‖u.val‖ ≤ C * ‖u‖` for all
`u : MetricAmended Θ hΘ`. -/
theorem exists_norm_symm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u : MetricAmended Θ hΘ, ‖u.val‖ ≤ C * ‖u‖ := by
  obtain ⟨c, hc, hcoer⟩ := exists_coercive_bound hΘ
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.mpr hsc, fun u ↦ ?_⟩
  have h1 : (Real.sqrt c * ‖u.val‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    calc (Real.sqrt c * ‖u.val‖) ^ 2
        = Real.sqrt c ^ 2 * ‖u.val‖ ^ 2 := by ring
      _ = c * ‖u.val‖ ^ 2 := by rw [Real.sq_sqrt hc.le]
      _ ≤ RCLike.re ⟪u.val, Θ u.val⟫_𝕜 := hcoer u.val
      _ = ‖u‖ ^ 2 := (norm_sq_eq u).symm
  have h2 : Real.sqrt c * ‖u.val‖ ≤ ‖u‖ :=
    le_of_sq_le_sq h1 (norm_nonneg u)
  rw [inv_mul_eq_div, le_div_iff₀' hsc]
  exact h2

/-- Canonical continuous `𝕜`-linear equivalence `iota : MetricAmended Θ hΘ ≃L[𝕜] H` identifying
`MetricAmended Θ hΘ` topologically and linearly with `H`. -/
def iota : MetricAmended Θ hΘ ≃L[𝕜] H where
  toLinearEquiv := (of (Θ := Θ) (hΘ := hΘ)).symm
  continuous_toFun := by
    obtain ⟨C, _, hC⟩ := exists_norm_symm_le (Θ := Θ) (hΘ := hΘ)
    exact AddMonoidHomClass.continuous_of_bound
      (of (Θ := Θ) (hΘ := hΘ)).symm.toLinearMap C hC
  continuous_invFun :=
    AddMonoidHomClass.continuous_of_bound
      (of (Θ := Θ) (hΘ := hΘ)).toLinearMap (Real.sqrt ‖Θ‖) fun x ↦ norm_le ⟨x⟩

/-- Definitional characterization of `MetricAmended.iota`. -/
theorem iota_def : (iota (Θ := Θ) (hΘ := hΘ) : MetricAmended Θ hΘ → H) = MetricAmended.val := by
  ext u; rw [iota]; rfl

/-- Forward evaluation of `MetricAmended.iota`. -/
@[simp, grind =]
theorem iota_apply (u : MetricAmended Θ hΘ) :
    iota (Θ := Θ) (hΘ := hΘ) u = u.val := by
  rw [iota]; rfl

/-- Inverse evaluation of `MetricAmended.iota`. -/
@[simp, grind =]
theorem iota_symm_apply (x : H) :
    (iota (Θ := Θ) (hΘ := hΘ)).symm x = ⟨x⟩ := by
  rw [iota]; rfl

/-- Canonical uniform equivalence `uniformEquiv : MetricAmended Θ hΘ ≃ᵤ H` induced by
`MetricAmended.iota`. -/
def uniformEquiv : MetricAmended Θ hΘ ≃ᵤ H where
  toFun u := iota (Θ := Θ) (hΘ := hΘ) u
  invFun x := (iota (Θ := Θ) (hΘ := hΘ)).symm x
  left_inv := (iota (Θ := Θ) (hΘ := hΘ)).left_inv
  right_inv := (iota (Θ := Θ) (hΘ := hΘ)).right_inv
  uniformContinuous_toFun :=
    (iota (Θ := Θ) (hΘ := hΘ) : MetricAmended Θ hΘ →L[𝕜] H).uniformContinuous
  uniformContinuous_invFun :=
    ((iota (Θ := Θ) (hΘ := hΘ)).symm : H →L[𝕜] MetricAmended Θ hΘ).uniformContinuous

/-- Definitional characterization of `MetricAmended.uniformEquiv`. -/
theorem uniformEquiv_def :
    (uniformEquiv (Θ := Θ) (hΘ := hΘ) : MetricAmended Θ hΘ → H) = MetricAmended.val := by
  ext u; rw [uniformEquiv]; exact iota_apply u

/-- Forward evaluation of `MetricAmended.uniformEquiv`. -/
@[simp, grind =]
theorem uniformEquiv_apply (u : MetricAmended Θ hΘ) :
    uniformEquiv (Θ := Θ) (hΘ := hΘ) u = u.val := by
  rw [uniformEquiv]; exact iota_apply u

/-- Inverse evaluation of `MetricAmended.uniformEquiv`. -/
@[simp, grind =]
theorem uniformEquiv_symm_apply (x : H) :
    (uniformEquiv (Θ := Θ) (hΘ := hΘ)).symm x = ⟨x⟩ := by
  rw [uniformEquiv]; exact iota_symm_apply x

/-- Completeness transfers from `H` to `MetricAmended Θ hΘ` via `MetricAmended.uniformEquiv`. -/
instance instCompleteSpace [CompleteSpace H] : CompleteSpace (MetricAmended Θ hΘ) :=
  (uniformEquiv (Θ := Θ) (hΘ := hΘ)).completeSpace_iff.mpr inferInstance

/-- Unitary equivalence `MetricAmended Θ₁ hΘ₁ ≃ₗᵢ[𝕜] MetricAmended Θ₂ hΘ₂` induced by an equality
`Θ₁ = Θ₂` of strictly positive metric operators. -/
def congr {Θ₁ Θ₂ : H →L[𝕜] H} {hΘ₁ : IsStrictlyPositive Θ₁}
    {hΘ₂ : IsStrictlyPositive Θ₂} (h : Θ₁ = Θ₂) :
    MetricAmended Θ₁ hΘ₁ ≃ₗᵢ[𝕜] MetricAmended Θ₂ hΘ₂ where
  toFun u := ⟨u.val⟩
  invFun u := ⟨u.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by subst h; rfl

/-- Forward evaluation of `MetricAmended.congr`. -/
@[simp, grind =]
theorem congr_apply {Θ₁ Θ₂ : H →L[𝕜] H} {hΘ₁ : IsStrictlyPositive Θ₁}
    {hΘ₂ : IsStrictlyPositive Θ₂} (h : Θ₁ = Θ₂) (u : MetricAmended Θ₁ hΘ₁) :
    congr (hΘ₁ := hΘ₁) (hΘ₂ := hΘ₂) h u = (⟨u.val⟩ : MetricAmended Θ₂ hΘ₂) := by
  rw [congr]; rfl

/-- Inverse evaluation of `MetricAmended.congr`. -/
@[simp, grind =]
theorem congr_symm_apply {Θ₁ Θ₂ : H →L[𝕜] H} {hΘ₁ : IsStrictlyPositive Θ₁}
    {hΘ₂ : IsStrictlyPositive Θ₂} (h : Θ₁ = Θ₂) (u : MetricAmended Θ₂ hΘ₂) :
    (congr (hΘ₁ := hΘ₁) (hΘ₂ := hΘ₂) h).symm u = (⟨u.val⟩ : MetricAmended Θ₁ hΘ₁) := by
  rw [congr]; rfl

/-! ### Amended Bra Functional and Bounded Operator Conjugation -/

/-- The amended bra functional `u ↦ ⟪⟨ψ⟩, u⟫_𝕜 = ⟪ψ, Θ u.val⟫_𝕜` in
`StrongDual 𝕜 (MetricAmended Θ hΘ)` induced by `ψ : H`. -/
def braFunctional [CompleteSpace H] (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) (ψ : H) :
    StrongDual 𝕜 (MetricAmended Θ hΘ) :=
  InnerProductSpace.toDual 𝕜 (MetricAmended Θ hΘ) ⟨ψ⟩

/-- Definitional characterization of `MetricAmended.braFunctional`. -/
theorem braFunctional_def [CompleteSpace H] (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ)
    (ψ : H) :
    braFunctional Θ hΘ ψ = InnerProductSpace.toDual 𝕜 (MetricAmended Θ hΘ) ⟨ψ⟩ := by
  rw [braFunctional]

/-- Evaluation of `MetricAmended.braFunctional` on `u : MetricAmended Θ hΘ`. -/
@[simp, grind =]
theorem braFunctional_apply [CompleteSpace H] (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ)
    (ψ : H) (u : MetricAmended Θ hΘ) :
    braFunctional Θ hΘ ψ u = ⟪ψ, Θ u.val⟫_𝕜 := by
  rw [braFunctional, InnerProductSpace.toDual_apply_apply, inner_def]

/-- Coincidence of `MetricAmended.braFunctional Θ hΘ ψ` with the ambient Riesz functional
`InnerProductSpace.toDual 𝕜 H (Θ ψ)` pulled back along `MetricAmended.iota`. -/
theorem braFunctional_eq_ambient [CompleteSpace H] (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ)
    (ψ : H) :
    braFunctional Θ hΘ ψ =
      (InnerProductSpace.toDual 𝕜 H (Θ ψ)).comp
        (iota (Θ := Θ) (hΘ := hΘ)).toContinuousLinearMap := by
  ext u
  simp only [braFunctional_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, iota_apply, InnerProductSpace.toDual_apply_apply]
  exact (hΘ.isSymmetric.apply_clm ψ u.val).symm

/-- The $\Theta$-amended realization `ι⁻¹ ∘L A ∘L ι` of a bounded operator `A : H →L[𝕜] H` on
`MetricAmended Θ hΘ`. -/
def conjIota (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) (A : H →L[𝕜] H) :
    MetricAmended Θ hΘ →L[𝕜] MetricAmended Θ hΘ :=
  ((iota (Θ := Θ) (hΘ := hΘ)).symm : H →L[𝕜] MetricAmended Θ hΘ).comp
    (A.comp (iota (Θ := Θ) (hΘ := hΘ) : MetricAmended Θ hΘ →L[𝕜] H))

/-- Definitional characterization of `MetricAmended.conjIota`. -/
theorem conjIota_def (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) (A : H →L[𝕜] H) :
    conjIota Θ hΘ A =
      ((iota (Θ := Θ) (hΘ := hΘ)).symm : H →L[𝕜] MetricAmended Θ hΘ).comp
        (A.comp (iota (Θ := Θ) (hΘ := hΘ) : MetricAmended Θ hΘ →L[𝕜] H)) := by
  rw [conjIota]

/-- Underlying ambient vector of `conjIota Θ hΘ A u`. -/
theorem val_conjIota (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) (A : H →L[𝕜] H)
    (u : MetricAmended Θ hΘ) : (conjIota Θ hΘ A u).val = A u.val := by
  rw [conjIota_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, iota_apply,
    iota_symm_apply]

/-- Pointwise evaluation of `MetricAmended.conjIota`. -/
@[simp, grind =]
theorem conjIota_apply (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) (A : H →L[𝕜] H)
    (u : MetricAmended Θ hΘ) : conjIota Θ hΘ A u = ⟨A u.val⟩ := by
  ext; exact val_conjIota Θ hΘ A u

/-- `MetricAmended.conjIota` preserves the identity operator. -/
@[simp, grind =]
theorem conjIota_id (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) :
    conjIota Θ hΘ (ContinuousLinearMap.id 𝕜 H) =
      ContinuousLinearMap.id 𝕜 (MetricAmended Θ hΘ) := by
  ext u; simp

/-- `MetricAmended.conjIota` is multiplicative under composition. -/
@[simp, grind =]
theorem conjIota_comp (Θ : H →L[𝕜] H) (hΘ : IsStrictlyPositive Θ) (A B : H →L[𝕜] H) :
    conjIota Θ hΘ (A.comp B) = (conjIota Θ hΘ A).comp (conjIota Θ hΘ B) := by
  ext u; simp

/-- Characterization of self-adjointness of `MetricAmended.conjIota Θ hΘ A` on `MetricAmended Θ hΘ`
as the quasi-Hermiticity intertwining identity `A† ∘L Θ = Θ ∘L A`. -/
theorem isSelfAdjoint_conjIota_iff [CompleteSpace H] (Θ : H →L[𝕜] H)
    (hΘ : IsStrictlyPositive Θ) (A : H →L[𝕜] H) :
    IsSelfAdjoint (conjIota Θ hΘ A) ↔ A.adjoint.comp Θ = Θ.comp A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hsymm_iff :
      (conjIota Θ hΘ A : MetricAmended Θ hΘ →ₗ[𝕜] MetricAmended Θ hΘ).IsSymmetric ↔
        ∀ x y : H, ⟪A x, Θ y⟫_𝕜 = ⟪x, Θ (A y)⟫_𝕜 := by
    refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
    · simpa [inner_def, conjIota_apply] using h ⟨x⟩ ⟨y⟩
    · simpa [inner_def, conjIota_apply] using h u.val v.val
  rw [hsymm_iff]
  refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
  · ext x
    refine ext_inner_left 𝕜 fun y ↦ ?_
    change ⟪y, A.adjoint (Θ x)⟫_𝕜 = ⟪y, Θ (A x)⟫_𝕜
    rw [ContinuousLinearMap.adjoint_inner_right, h y x]
  · calc ⟪A x, Θ y⟫_𝕜 = ⟪x, A.adjoint (Θ y)⟫_𝕜 :=
          (ContinuousLinearMap.adjoint_inner_right A x (Θ y)).symm
      _ = ⟪x, (A.adjoint.comp Θ) y⟫_𝕜 := rfl
      _ = ⟪x, (Θ.comp A) y⟫_𝕜 := by rw [h]
      _ = ⟪x, Θ (A y)⟫_𝕜 := rfl

/-- Pointwise inner-product form of `isSelfAdjoint_conjIota_iff`. -/
theorem isSelfAdjoint_conjIota_iff_forall [CompleteSpace H] (Θ : H →L[𝕜] H)
    (hΘ : IsStrictlyPositive Θ) (A : H →L[𝕜] H) :
    IsSelfAdjoint (conjIota Θ hΘ A) ↔ ∀ x y : H, ⟪A x, Θ y⟫_𝕜 = ⟪x, Θ (A y)⟫_𝕜 := by
  rw [isSelfAdjoint_conjIota_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · calc ⟪A x, Θ y⟫_𝕜 = ⟪x, A.adjoint (Θ y)⟫_𝕜 :=
        (ContinuousLinearMap.adjoint_inner_right A x (Θ y)).symm
      _ = ⟪x, (A.adjoint.comp Θ) y⟫_𝕜 := rfl
      _ = ⟪x, (Θ.comp A) y⟫_𝕜 := by rw [h]
      _ = ⟪x, Θ (A y)⟫_𝕜 := rfl
  · ext x
    refine ext_inner_left 𝕜 fun y ↦ ?_
    change ⟪y, A.adjoint (Θ x)⟫_𝕜 = ⟪y, Θ (A x)⟫_𝕜
    rw [ContinuousLinearMap.adjoint_inner_right, h y x]

end Basic

end MetricAmended

/-! ### Induced Dyson Metric, Pullback Metric, and Unitary Equivalences -/

section Dyson

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

/-- The induced Dyson metric operator `Ω† ∘L Ω` on `H` for a continuous linear equivalence
`Ω : H ≃L[𝕜] H'`. -/
def dysonMetric (Ω : H ≃L[𝕜] H') : H →L[𝕜] H :=
  (Ω : H →L[𝕜] H').adjoint.comp (Ω : H →L[𝕜] H')

/-- Definitional expansion of `InnerProductSpace.dysonMetric`. -/
theorem dysonMetric_def (Ω : H ≃L[𝕜] H') :
    dysonMetric Ω = (Ω : H →L[𝕜] H').adjoint.comp (Ω : H →L[𝕜] H') := by
  rw [dysonMetric]

/-- Pointwise evaluation of `InnerProductSpace.dysonMetric`. -/
@[simp, grind =]
theorem dysonMetric_apply (Ω : H ≃L[𝕜] H') (x : H) :
    dysonMetric Ω x = (Ω : H →L[𝕜] H').adjoint (Ω x) := by
  rw [dysonMetric_def]; rfl

/-- Inner product identity for `InnerProductSpace.dysonMetric`. -/
theorem inner_dysonMetric_apply (Ω : H ≃L[𝕜] H') (x y : H) :
    ⟪x, dysonMetric Ω y⟫_𝕜 = ⟪Ω x, Ω y⟫_𝕜 := by
  rw [dysonMetric_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Characterization of when `dysonMetric Ω = 1`: `Ω† ∘L Ω = 1` iff `(Ω : H →L[𝕜] H')` equals
`(Ω.symm : H' →L[𝕜] H)†`. -/
theorem dysonMetric_eq_one_iff (Ω : H ≃L[𝕜] H') :
    dysonMetric Ω = 1 ↔
      (Ω : H →L[𝕜] H') = (Ω.symm : H' →L[𝕜] H).adjoint := by
  have hΩ_rl : (Ω : H →L[𝕜] H').comp (Ω.symm : H' →L[𝕜] H) = ContinuousLinearMap.id 𝕜 H' := by
    ext y; exact Ω.apply_symm_apply y
  have hΩ_lr : (Ω.symm : H' →L[𝕜] H).comp (Ω : H →L[𝕜] H') = ContinuousLinearMap.id 𝕜 H := by
    ext x; exact Ω.symm_apply_apply x
  have hadj_lr : (Ω.symm : H' →L[𝕜] H).adjoint.comp (Ω : H →L[𝕜] H').adjoint =
      ContinuousLinearMap.id 𝕜 H' := by
    rw [← ContinuousLinearMap.adjoint_comp, hΩ_rl, ContinuousLinearMap.adjoint_id]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (Ω : H →L[𝕜] H')
        = (ContinuousLinearMap.id 𝕜 H').comp (Ω : H →L[𝕜] H') := rfl
      _ = ((Ω.symm : H' →L[𝕜] H).adjoint.comp (Ω : H →L[𝕜] H').adjoint).comp
            (Ω : H →L[𝕜] H') := by rw [hadj_lr]
      _ = (Ω.symm : H' →L[𝕜] H).adjoint.comp (dysonMetric Ω) := by
            rw [ContinuousLinearMap.comp_assoc, dysonMetric_def]
      _ = (Ω.symm : H' →L[𝕜] H).adjoint.comp (ContinuousLinearMap.id 𝕜 H) := by
            rw [h, ContinuousLinearMap.one_def]
      _ = (Ω.symm : H' →L[𝕜] H).adjoint := ContinuousLinearMap.comp_id _
  · rw [dysonMetric_def]
    conv_lhs => lhs; rw [h, ContinuousLinearMap.adjoint_adjoint]
    rw [hΩ_lr, ContinuousLinearMap.one_def]

/-- The pullback metric operator `Ω† ∘L Θ' ∘L Ω` on `H` of `Θ' : H' →L[𝕜] H'` along
`Ω : H ≃L[𝕜] H'`. -/
def pullbackMetric (Ω : H ≃L[𝕜] H') (Θ' : H' →L[𝕜] H') : H →L[𝕜] H :=
  (Ω : H →L[𝕜] H').adjoint.comp (Θ'.comp (Ω : H →L[𝕜] H'))

/-- Definitional expansion of `InnerProductSpace.pullbackMetric`. -/
theorem pullbackMetric_def (Ω : H ≃L[𝕜] H') (Θ' : H' →L[𝕜] H') :
    pullbackMetric Ω Θ' = (Ω : H →L[𝕜] H').adjoint.comp (Θ'.comp (Ω : H →L[𝕜] H')) := by
  rw [pullbackMetric]

/-- Pointwise evaluation of `InnerProductSpace.pullbackMetric`. -/
@[simp, grind =]
theorem pullbackMetric_apply (Ω : H ≃L[𝕜] H') (Θ' : H' →L[𝕜] H') (x : H) :
    pullbackMetric Ω Θ' x = (Ω : H →L[𝕜] H').adjoint (Θ' (Ω x)) := by
  rw [pullbackMetric_def]; rfl

/-- Inner product identity for `InnerProductSpace.pullbackMetric`. -/
theorem inner_pullbackMetric_apply (Ω : H ≃L[𝕜] H') (Θ' : H' →L[𝕜] H') (x y : H) :
    ⟪x, pullbackMetric Ω Θ' y⟫_𝕜 = ⟪Ω x, Θ' (Ω y)⟫_𝕜 := by
  rw [pullbackMetric_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Pulling back the identity operator `1 : H' →L[𝕜] H'` along `Ω` recovers `dysonMetric Ω`. -/
@[simp, grind =]
theorem pullbackMetric_one (Ω : H ≃L[𝕜] H') :
    pullbackMetric Ω (1 : H' →L[𝕜] H') = dysonMetric Ω := by
  ext x; simp

/-- Pulling back a strictly positive metric operator `Θ'` along a continuous linear equivalence
`Ω : H ≃L[𝕜] H'` yields a strictly positive operator `pullbackMetric Ω Θ'` on `H`. -/
theorem isStrictlyPositive_pullbackMetric (Ω : H ≃L[𝕜] H') {Θ' : H' →L[𝕜] H'}
    (hΘ' : IsStrictlyPositive Θ') : IsStrictlyPositive (pullbackMetric Ω Θ') := by
  refine IsStrictlyPositive.iff_of_unital.mpr ⟨?_, ?_⟩
  · rw [pullbackMetric_def, ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hΘ'.nonneg).adjoint_conj
      (Ω : H →L[𝕜] H')
  · obtain ⟨u, hu⟩ := hΘ'.isUnit
    set Θ'_inv : H' →L[𝕜] H' := ↑u⁻¹
    set Ω_clm : H →L[𝕜] H' := (Ω : H →L[𝕜] H')
    set Ω_symm_clm : H' →L[𝕜] H := (Ω.symm : H' →L[𝕜] H)
    have hΩ_rl : Ω_clm.comp Ω_symm_clm = ContinuousLinearMap.id 𝕜 H' := by
      ext y; exact Ω.apply_symm_apply y
    have hΩ_lr : Ω_symm_clm.comp Ω_clm = ContinuousLinearMap.id 𝕜 H := by
      ext x; exact Ω.symm_apply_apply x
    have hadj_rl : Ω_clm.adjoint.comp Ω_symm_clm.adjoint = ContinuousLinearMap.id 𝕜 H := by
      rw [← ContinuousLinearMap.adjoint_comp, hΩ_lr, ContinuousLinearMap.adjoint_id]
    have hadj_lr : Ω_symm_clm.adjoint.comp Ω_clm.adjoint = ContinuousLinearMap.id 𝕜 H' := by
      rw [← ContinuousLinearMap.adjoint_comp, hΩ_rl, ContinuousLinearMap.adjoint_id]
    have hΘ_rl : Θ'.comp Θ'_inv = ContinuousLinearMap.id 𝕜 H' := by
      ext y
      have hmul : Θ' * Θ'_inv = 1 := by rw [← hu, u.mul_inv]
      have hpt := DFunLike.congr_fun hmul y
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hpt
    have hΘ_lr : Θ'_inv.comp Θ' = ContinuousLinearMap.id 𝕜 H' := by
      ext y
      have hmul : Θ'_inv * Θ' = 1 := by rw [← hu, u.inv_mul]
      have hpt := DFunLike.congr_fun hmul y
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hpt
    refine isUnit_iff_exists.mpr ⟨Ω_symm_clm.comp (Θ'_inv.comp Ω_symm_clm.adjoint), ?_, ?_⟩
    · ext x
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, pullbackMetric_apply, ContinuousLinearMap.comp_apply]
      have h1 : Ω_clm (Ω_symm_clm (Θ'_inv (Ω_symm_clm.adjoint x))) =
          Θ'_inv (Ω_symm_clm.adjoint x) := DFunLike.congr_fun hΩ_rl _
      have h2 : Θ' (Θ'_inv (Ω_symm_clm.adjoint x)) = Ω_symm_clm.adjoint x :=
        DFunLike.congr_fun hΘ_rl _
      have h3 : Ω_clm.adjoint (Ω_symm_clm.adjoint x) = x := DFunLike.congr_fun hadj_rl _
      change Ω_clm.adjoint (Θ' (Ω_clm (Ω_symm_clm (Θ'_inv (Ω_symm_clm.adjoint x))))) = x
      rw [h1, h2, h3]
    · ext x
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply, pullbackMetric_apply, ContinuousLinearMap.comp_apply]
      have h1 : Ω_symm_clm.adjoint (Ω_clm.adjoint (Θ' (Ω_clm x))) = Θ' (Ω_clm x) :=
        DFunLike.congr_fun hadj_lr _
      have h2 : Θ'_inv (Θ' (Ω_clm x)) = Ω_clm x := DFunLike.congr_fun hΘ_lr _
      have h3 : Ω_symm_clm (Ω_clm x) = x := DFunLike.congr_fun hΩ_lr _
      change Ω_symm_clm (Θ'_inv (Ω_symm_clm.adjoint (Ω_clm.adjoint (Θ' (Ω_clm x))))) = x
      rw [h1, h2, h3]

/-- The induced Dyson metric `dysonMetric Ω = Ω† ∘L Ω` is strictly positive on `H`. -/
theorem isStrictlyPositive_dysonMetric (Ω : H ≃L[𝕜] H') :
    IsStrictlyPositive (dysonMetric Ω) := by
  have hone : IsStrictlyPositive (1 : H' →L[𝕜] H') :=
    isUnit_one.isStrictlyPositive
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
  exact pullbackMetric_one Ω ▸ isStrictlyPositive_pullbackMetric Ω hone

/-- Unitary equivalence `MetricAmended (dysonMetric Ω) _ ≃ₗᵢ[𝕜] H'` induced by a Dyson map
`Ω : H ≃L[𝕜] H'`. -/
def MetricAmended.dysonUnitary (Ω : H ≃L[𝕜] H') :
    MetricAmended (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω) ≃ₗᵢ[𝕜] H' where
  toFun u := Ω u.val
  invFun y := ⟨Ω.symm y⟩
  left_inv u := MetricAmended.ext (Ω.symm_apply_apply u.val)
  right_inv y := Ω.apply_symm_apply y
  map_add' u v := Ω.map_add u.val v.val
  map_smul' c u := Ω.map_smul c u.val
  norm_map' u := by
    change ‖Ω u.val‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), MetricAmended.norm_sq_eq,
      inner_dysonMetric_apply, norm_sq_eq_re_inner (𝕜 := 𝕜)]

/-- Definitional characterization of `MetricAmended.dysonUnitary`. -/
theorem MetricAmended.dysonUnitary_def (Ω : H ≃L[𝕜] H') :
    (MetricAmended.dysonUnitary Ω :
      MetricAmended (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω) → H') =
      fun u ↦ Ω u.val := by
  ext u; rw [MetricAmended.dysonUnitary]; rfl

/-- Forward evaluation of `MetricAmended.dysonUnitary`. -/
@[simp, grind =]
theorem MetricAmended.dysonUnitary_apply (Ω : H ≃L[𝕜] H')
    (u : MetricAmended (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω)) :
    MetricAmended.dysonUnitary Ω u = Ω u.val := by
  rw [MetricAmended.dysonUnitary]; rfl

/-- Inverse evaluation of `MetricAmended.dysonUnitary`. -/
@[simp, grind =]
theorem MetricAmended.dysonUnitary_symm_apply (Ω : H ≃L[𝕜] H') (y : H') :
    (MetricAmended.dysonUnitary Ω).symm y = ⟨Ω.symm y⟩ := by
  rw [MetricAmended.dysonUnitary]; rfl

/-- Unitary equivalence
`MetricAmended (pullbackMetric Ω Θ') _ ≃ₗᵢ[𝕜] MetricAmended Θ' hΘ'` induced by a Dyson map
`Ω : H ≃L[𝕜] H'` and a strictly positive metric operator `Θ'` on `H'`. -/
def MetricAmended.pullbackUnitary (Ω : H ≃L[𝕜] H') (Θ' : H' →L[𝕜] H')
    (hΘ' : IsStrictlyPositive Θ') :
    MetricAmended (pullbackMetric Ω Θ') (isStrictlyPositive_pullbackMetric Ω hΘ') ≃ₗᵢ[𝕜]
      MetricAmended Θ' hΘ' where
  toFun u := ⟨Ω u.val⟩
  invFun v := ⟨Ω.symm v.val⟩
  left_inv u := MetricAmended.ext (Ω.symm_apply_apply u.val)
  right_inv v := MetricAmended.ext (Ω.apply_symm_apply v.val)
  map_add' u v := MetricAmended.ext (Ω.map_add u.val v.val)
  map_smul' c u := MetricAmended.ext (Ω.map_smul c u.val)
  norm_map' u := by
    change ‖(⟨Ω u.val⟩ : MetricAmended Θ' hΘ')‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), MetricAmended.norm_sq_eq,
      MetricAmended.norm_sq_eq, inner_pullbackMetric_apply]

/-- Forward evaluation of `MetricAmended.pullbackUnitary`. -/
@[simp, grind =]
theorem MetricAmended.pullbackUnitary_apply (Ω : H ≃L[𝕜] H') {Θ' : H' →L[𝕜] H'}
    {hΘ' : IsStrictlyPositive Θ'}
    (u : MetricAmended (pullbackMetric Ω Θ') (isStrictlyPositive_pullbackMetric Ω hΘ')) :
    MetricAmended.pullbackUnitary Ω Θ' hΘ' u = ⟨Ω u.val⟩ := by
  rw [MetricAmended.pullbackUnitary]; rfl

/-- Inverse evaluation of `MetricAmended.pullbackUnitary`. -/
@[simp, grind =]
theorem MetricAmended.pullbackUnitary_symm_apply (Ω : H ≃L[𝕜] H') {Θ' : H' →L[𝕜] H'}
    {hΘ' : IsStrictlyPositive Θ'} (v : MetricAmended Θ' hΘ') :
    (MetricAmended.pullbackUnitary Ω Θ' hΘ').symm v = ⟨Ω.symm v.val⟩ := by
  rw [MetricAmended.pullbackUnitary]; rfl

/-- Bounded operator `A : H →L[𝕜] H` has self-adjoint Dyson conjugate `Ω ∘L A ∘L Ω⁻¹` on `H'`
if and only if `A` is `dysonMetric Ω`-quasi-Hermitian
(`A† ∘L dysonMetric Ω = dysonMetric Ω ∘L A`). -/
theorem isSelfAdjoint_dysonConj_iff (Ω : H ≃L[𝕜] H') (A : H →L[𝕜] H) :
    IsSelfAdjoint ((Ω : H →L[𝕜] H').comp (A.comp (Ω.symm : H' →L[𝕜] H))) ↔
      A.adjoint.comp (dysonMetric Ω) = (dysonMetric Ω).comp A := by
  have hconj : (Ω : H →L[𝕜] H').comp (A.comp (Ω.symm : H' →L[𝕜] H)) =
      (MetricAmended.dysonUnitary Ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((MetricAmended.conjIota (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω) A).comp
          ((MetricAmended.dysonUnitary Ω).symm.toContinuousLinearEquiv :
            H' →L[𝕜] MetricAmended (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω))) := by
    ext y; simp
  rw [hconj, ← MetricAmended.isSelfAdjoint_conjIota_iff (dysonMetric Ω)
    (isStrictlyPositive_dysonMetric Ω) A]
  set e := (MetricAmended.dysonUnitary Ω).conjStarAlgEquiv
  have heq : e (MetricAmended.conjIota (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω) A) =
      (MetricAmended.dysonUnitary Ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((MetricAmended.conjIota (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω) A).comp
          ((MetricAmended.dysonUnitary Ω).symm.toContinuousLinearEquiv :
            H' →L[𝕜] MetricAmended (dysonMetric Ω) (isStrictlyPositive_dysonMetric Ω))) := by
    ext y; simp [e, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [← heq]
  constructor
  · intro h
    exact e.injective (by simpa [IsSelfAdjoint, ← map_star] using h)
  · intro h
    simpa [IsSelfAdjoint, ← map_star] using congrArg e h

end Dyson

section Composition

variable {𝕜 H₀ H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Composition law for induced Dyson metrics:
`dysonMetric (Ω₁.trans Ω₂) = pullbackMetric Ω₁ (dysonMetric Ω₂)`. -/
theorem dysonMetric_trans (Ω₁ : H₀ ≃L[𝕜] H₁) (Ω₂ : H₁ ≃L[𝕜] H₂) :
    dysonMetric (Ω₁.trans Ω₂) = pullbackMetric Ω₁ (dysonMetric Ω₂) := by
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [inner_dysonMetric_apply, inner_pullbackMetric_apply, inner_dysonMetric_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]

/-- Composition law for pullback metrics:
`pullbackMetric (Ω₁.trans Ω₂) Θ₂ = pullbackMetric Ω₁ (pullbackMetric Ω₂ Θ₂)`. -/
theorem pullbackMetric_trans (Ω₁ : H₀ ≃L[𝕜] H₁) (Ω₂ : H₁ ≃L[𝕜] H₂) (Θ₂ : H₂ →L[𝕜] H₂) :
    pullbackMetric (Ω₁.trans Ω₂) Θ₂ = pullbackMetric Ω₁ (pullbackMetric Ω₂ Θ₂) := by
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [inner_pullbackMetric_apply, inner_pullbackMetric_apply, inner_pullbackMetric_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]

/-- Composition law for Dyson unitary equivalences: `dysonUnitary (Ω₁.trans Ω₂)` factors
through `pullbackUnitary Ω₁ (dysonMetric Ω₂) _` followed by `dysonUnitary Ω₂`. -/
theorem dysonUnitary_trans (Ω₁ : H₀ ≃L[𝕜] H₁) (Ω₂ : H₁ ≃L[𝕜] H₂) :
    MetricAmended.dysonUnitary (Ω₁.trans Ω₂) =
      (MetricAmended.congr (dysonMetric_trans Ω₁ Ω₂)).trans
        ((MetricAmended.pullbackUnitary Ω₁ (dysonMetric Ω₂)
          (isStrictlyPositive_dysonMetric Ω₂)).trans (MetricAmended.dysonUnitary Ω₂)) := by
  ext u
  simp

/-- Composition law for pullback unitary equivalences: `pullbackUnitary (Ω₁.trans Ω₂) Θ₂ hΘ₂`
factors through `pullbackUnitary Ω₁ (pullbackMetric Ω₂ Θ₂) _` followed by
`pullbackUnitary Ω₂ Θ₂ hΘ₂`. -/
theorem pullbackUnitary_trans (Ω₁ : H₀ ≃L[𝕜] H₁) (Ω₂ : H₁ ≃L[𝕜] H₂)
    (Θ₂ : H₂ →L[𝕜] H₂) (hΘ₂ : IsStrictlyPositive Θ₂) :
    MetricAmended.pullbackUnitary (Ω₁.trans Ω₂) Θ₂ hΘ₂ =
      (MetricAmended.congr (pullbackMetric_trans Ω₁ Ω₂ Θ₂)).trans
        ((MetricAmended.pullbackUnitary Ω₁ (pullbackMetric Ω₂ Θ₂)
          (isStrictlyPositive_pullbackMetric Ω₂ hΘ₂)).trans
          (MetricAmended.pullbackUnitary Ω₂ Θ₂ hΘ₂)) := by
  ext u
  simp

end Composition

end InnerProductSpace

end
