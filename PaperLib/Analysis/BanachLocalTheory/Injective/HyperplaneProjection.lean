module

public import PaperLib.Analysis.BanachLocalTheory.Injective.Basic

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hyperplane Projections and the Blatter–Cheney Formula on $\ell_\infty(\mathbb{N}, \mathbb{K})$

This module develops the rank-one parametrization of bounded linear retractions onto closed
hyperplanes $\ker f$ of a normed $\mathbb{K}$-space, the universal upper bound
$\lambda_{\mathbb{K}}(\ker f, X) \le 2$, the canonical $\ell_1 \oplus_1 \mathcal{S}$ decomposition
of the dual space $\ell_\infty(\mathbb{N}, \mathbb{K})^*$ into $\ell_1$-functionals and singular
functionals vanishing on $c_0$, the Blatter–Cheney norm-additivity identity
$\|\iota(g) + \varphi\| = \|g\|_1 + \|\varphi\|$, and the exact Blatter–Cheney formula for the
operator norm of a hyperplane retraction in $\ell_\infty(\mathbb{N}, \mathbb{K})$.

All definitions and theorems are established under standard Lean axioms.

## Main declarations

- `Submodule.hyperplaneRetraction`, `Submodule.hyperplaneRetraction_coe`,
  `Submodule.hyperplaneRetraction_fix`, `Submodule.norm_hyperplaneRetraction_le`,
  `Submodule.exists_unique_hyperplaneRetraction_eq`,
  `Submodule.relativeProjectionConstant_ker_le_two`: rank-one parametrization of bounded
  retractions onto $\ker f$ by normalized transverse vectors $z$ ($f(z) = 1$), uniqueness of the
  parametrizing vector, and the universal upper bound $\lambda_{\mathbb{K}}(\ker f, X) \le 2$.
- `lp.stdUnitVec`, `lp.l1ToDualInfty`, `lp.norm_l1ToDualInfty`, `lp.IsSingularFunctional`:
  canonical unit vectors $e_k \in \ell_\infty(\mathbb{N}, \mathbb{K})$, isometric embedding
  $\ell_1(\mathbb{N}, \mathbb{K}) \hookrightarrow \ell_\infty(\mathbb{N}, \mathbb{K})^*$, and
  singular functionals vanishing on every $e_k$.
- `lp.exists_unique_l1_singular_decomp`, `lp.norm_l1ToDualInfty_add_singular`: unique
  $\ell_1$–singular decomposition of $\ell_\infty(\mathbb{N}, \mathbb{K})^*$ and exact $\ell_1$-sum
  norm additivity.
- `lp.bddAbove_range_hyperplaneRetraction_lp_infty`, `lp.norm_hyperplaneRetraction_lp_infty`,
  `lp.norm_hyperplaneRetraction_lp_infty_of_singular`: exact Blatter–Cheney norm formula for
  hyperplane retractions in $\ell_\infty(\mathbb{N}, \mathbb{K})$ and its purely singular
  specialization $\|P\| = 1 + \|z\|_\infty$.

## References

* Tomasz Kania, Grzegorz Lewicki, *$(λ^+)$-injective Banach spaces*, arXiv:2603.09710 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

universe u v

namespace Submodule

section HyperplaneRetraction

variable {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The rank-one hyperplane retraction onto `LinearMap.ker f.toLinearMap` determined by a
functional `f : StrongDual 𝕜 X` and a transverse vector `z : X` satisfying `f z = 1`, sending
`x ↦ x - f x • z`. -/
noncomputable def hyperplaneRetraction (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1) :
    X →L[𝕜] LinearMap.ker f.toLinearMap :=
  (ContinuousLinearMap.id 𝕜 X - f.smulRight z).codRestrict (LinearMap.ker f.toLinearMap) fun x ↦ by
    change f (x - f x • z) = 0
    rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]

/-- Defining formula for `Submodule.hyperplaneRetraction`. -/
theorem hyperplaneRetraction_def (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1) :
    hyperplaneRetraction f hz =
      (ContinuousLinearMap.id 𝕜 X - f.smulRight z).codRestrict (LinearMap.ker f.toLinearMap)
        fun x ↦ by
          change f (x - f x • z) = 0
          rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self] :=
  (rfl)

/-- Value of `Submodule.hyperplaneRetraction f hz` coerced to the ambient space `X`. -/
@[simp, grind =]
theorem hyperplaneRetraction_coe (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1) (x : X) :
    (hyperplaneRetraction f hz x : X) = x - f x • z :=
  (rfl)

/-- Pointwise evaluation of `Submodule.hyperplaneRetraction f hz` as an element of `ker f`. -/
theorem hyperplaneRetraction_apply (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1) (x : X) :
    hyperplaneRetraction f hz x =
      ⟨x - f x • z, by
        change f (x - f x • z) = 0
        rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]⟩ :=
  Subtype.ext (hyperplaneRetraction_coe f hz x)

/-- `Submodule.hyperplaneRetraction f hz` fixes every element of `LinearMap.ker f.toLinearMap`. -/
@[simp, grind =]
theorem hyperplaneRetraction_fix (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1)
    (y : LinearMap.ker f.toLinearMap) :
    hyperplaneRetraction f hz y = y := by
  apply Subtype.ext
  have hy : f y = 0 := y.property
  simp [hy]

/-- `Submodule.hyperplaneRetraction f hz` annihilates its parametrizing vector `z`. -/
@[simp, grind =]
theorem hyperplaneRetraction_self (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1) :
    hyperplaneRetraction f hz z = 0 := by
  apply Subtype.ext
  simp [hz]

/-- Triangle-inequality upper bound `‖hyperplaneRetraction f hz‖ ≤ 1 + ‖f‖ * ‖z‖`. -/
theorem norm_hyperplaneRetraction_le (f : StrongDual 𝕜 X) {z : X} (hz : f z = 1) :
    ‖hyperplaneRetraction f hz‖ ≤ 1 + ‖f‖ * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc ‖hyperplaneRetraction f hz x‖
      = ‖x - f x • z‖ := rfl
    _ ≤ ‖x‖ + ‖f x • z‖ := norm_sub_le _ _
    _ = ‖x‖ + ‖f x‖ * ‖z‖ := by rw [norm_smul]
    _ ≤ ‖x‖ + (‖f‖ * ‖x‖) * ‖z‖ := by
        gcongr
        exact f.le_opNorm x
    _ = (1 + ‖f‖ * ‖z‖) * ‖x‖ := by ring

/-- When `‖f‖ ≤ 1`, `‖hyperplaneRetraction f hz‖ ≤ 1 + ‖z‖`. -/
theorem norm_hyperplaneRetraction_le_of_norm_le_one {f : StrongDual 𝕜 X} {z : X} (hz : f z = 1)
    (hf : ‖f‖ ≤ 1) : ‖hyperplaneRetraction f hz‖ ≤ 1 + ‖z‖ := by
  refine (norm_hyperplaneRetraction_le f hz).trans ?_
  have hmul : ‖f‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg z)
  linarith

/-- **Rank-one parametrization of hyperplane retractions.** If `f : StrongDual 𝕜 X` is nonzero and
`P : X →L[𝕜] LinearMap.ker f.toLinearMap` fixes `ker f`, then there is a unique `z : X` with
`f z = 1` such that `(P x : X) = x - f x • z` for all `x : X`. -/
theorem exists_unique_hyperplaneRetraction_eq {f : StrongDual 𝕜 X} (hf : f ≠ 0)
    (P : X →L[𝕜] LinearMap.ker f.toLinearMap)
    (hP : ∀ y : LinearMap.ker f.toLinearMap, P y = y) :
    ∃! z : X, f z = 1 ∧ ∀ x : X, (P x : X) = x - f x • z := by
  have hex : ∃ u₀ : X, f u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (ContinuousLinearMap.ext hall)
  obtain ⟨u₀, hu₀⟩ := hex
  let u : X := (f u₀)⁻¹ • u₀
  have hu : f u = 1 := by
    simp [u, map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  let z : X := u - (P u : X)
  have hz1 : f z = 1 := by
    have hPu : f (P u : X) = 0 := (P u).property
    simp [z, hu, hPu]
  have hPz : ∀ x : X, (P x : X) = x - f x • z := by
    intro x
    let y : LinearMap.ker f.toLinearMap :=
      ⟨x - f x • u, by
        change f (x - f x • u) = 0
        rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]⟩
    have hPy : (P y : X) = x - f x • u := congrArg Subtype.val (hP y)
    have hPy' : (P y : X) = (P x : X) - f x • (P u : X) := by
      change (P (x - f x • u) : X) = _
      rw [map_sub, map_smul]
      rfl
    calc (P x : X) = ((P x : X) - f x • (P u : X)) + f x • (P u : X) := by abel
      _ = (x - f x • u) + f x • (P u : X) := by rw [← hPy', hPy]
      _ = x - f x • (u - (P u : X)) := by rw [smul_sub]; abel
      _ = x - f x • z := rfl
  refine ⟨z, ⟨hz1, hPz⟩, ?_⟩
  rintro z' ⟨hz'1, hPz'⟩
  have h1 : (P z : X) = 0 := by rw [hPz z, hz1, one_smul, sub_self]
  have h2 : (P z : X) = z - z' := by rw [hPz' z, hz1, one_smul]
  exact (sub_eq_zero.1 (h2.symm.trans h1)).symm

/-- **Universal hyperplane projection constant bound.** Every closed hyperplane `ker f`
(`f : StrongDual 𝕜 X`, `f ≠ 0`) of a normed `𝕜`-space has relative projection constant at most `2`.
-/
theorem relativeProjectionConstant_ker_le_two {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (LinearMap.ker f.toLinearMap).relativeProjectionConstant ≤ 2 := by
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.2 hf
  have hle_add : ∀ ε : ℝ, 0 < ε →
      (LinearMap.ker f.toLinearMap).relativeProjectionConstant ≤ ENNReal.ofReal (2 + ε) := by
    intro ε hε
    set c : ℝ := ‖f‖ / (1 + ε)
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hc_nonneg : 0 ≤ c := div_nonneg hfnorm_pos.le h1ε_pos.le
    have hc_lt : c < ‖f‖ := by
      rw [div_lt_iff₀ h1ε_pos]
      nlinarith
    have hex : ∃ x : X, c * ‖x‖ < ‖f x‖ := by
      by_contra hno
      push Not at hno
      exact not_le_of_gt hc_lt (ContinuousLinearMap.opNorm_le_bound f hc_nonneg hno)
    obtain ⟨x, hx⟩ := hex
    have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_lt (mul_nonneg hc_nonneg (norm_nonneg x)) hx
    have hfx_ne : f x ≠ 0 := norm_pos_iff.1 hfx_pos
    let z : X := (f x)⁻¹ • x
    have hz : f z = 1 := by
      simp [z, map_smul, smul_eq_mul, inv_mul_cancel₀ hfx_ne]
    have hfz_lt : ‖f‖ * ‖z‖ < 1 + ε := by
      have hmul : ‖f‖ * ‖x‖ < (1 + ε) * ‖f x‖ := by
        have := (div_lt_iff₀ h1ε_pos).1 (by
          simpa only [c, div_mul_eq_mul_div] using hx)
        linarith
      calc ‖f‖ * ‖z‖ = ‖f‖ * (‖f x‖⁻¹ * ‖x‖) := by rw [norm_smul, norm_inv]
        _ = (‖f‖ * ‖x‖) / ‖f x‖ := by ring
        _ < ((1 + ε) * ‖f x‖) / ‖f x‖ := div_lt_div_of_pos_right hmul hfx_pos
        _ = 1 + ε := mul_div_cancel_right₀ (1 + ε) hfx_pos.ne'
    let P := hyperplaneRetraction f hz
    have hP_le : ‖P‖ ≤ 2 + ε := by
      have h1 : ‖P‖ ≤ 1 + ‖f‖ * ‖z‖ := norm_hyperplaneRetraction_le f hz
      linarith
    refine (relativeProjectionConstant_le_of_retraction P (hyperplaneRetraction_fix f hz)).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hP_le
  by_contra hgt
  push Not at hgt
  have hlt_top : (LinearMap.ker f.toLinearMap).relativeProjectionConstant < ⊤ :=
    (hle_add 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  set r : ℝ := (LinearMap.ker f.toLinearMap).relativeProjectionConstant.toReal
  have hr_gt : 2 < r := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have := (ENNReal.toReal_lt_toReal (by simp) hlt_top.ne).2 hgt
    simpa [r] using this
  have hε : 0 < (r - 2) / 2 := by linarith
  have hbound := hle_add ((r - 2) / 2) hε
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by linarith)] at htoReal
  change r ≤ 2 + (r - 2) / 2 at htoReal
  linarith

end HyperplaneRetraction

end Submodule

namespace lp

/-- The `k`-th standard basis unit vector `e_k ∈ ℓ_∞(ℕ, 𝕜)` having entry `1` at `k` and `0`
elsewhere. -/
noncomputable def stdUnitVec (𝕜 : Type u) [RCLike 𝕜] (k : ℕ) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  lp.single ∞ k (1 : 𝕜)

/-- Defining formula for `lp.stdUnitVec`. -/
theorem stdUnitVec_def (𝕜 : Type u) [RCLike 𝕜] (k : ℕ) :
    stdUnitVec 𝕜 k = lp.single ∞ k (1 : 𝕜) :=
  (rfl)

section L1SingularDecomp

variable {𝕜 : Type u} [RCLike 𝕜]

/-- For `c : 𝕜`, `unitSign c` is a scalar of norm at most `1` satisfying `c * unitSign c = ‖c‖`. -/
private noncomputable def unitSign (c : 𝕜) : 𝕜 :=
  if c = 0 then 0 else ((‖c‖ : ℝ) : 𝕜) / c

private theorem norm_unitSign_le (c : 𝕜) : ‖unitSign c‖ ≤ 1 := by
  unfold unitSign
  split_ifs with hc
  · simp
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg c), div_self hpos.ne']

private theorem mul_unitSign (c : 𝕜) : c * unitSign c = ((‖c‖ : ℝ) : 𝕜) := by
  unfold unitSign
  split_ifs with hc
  · simp [hc]
  · exact mul_div_cancel₀ _ hc

private theorem summable_norm_l1 (g : lp (fun _ : ℕ ↦ 𝕜) 1) :
    Summable fun k : ℕ ↦ ‖g k‖ := by
  have h := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at h
  simpa using h

private theorem norm_l1_eq_tsum (g : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖g‖ = ∑' k : ℕ, ‖g k‖ := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) g
  simpa using h

private theorem memℓp_one_of_summable {a : ℕ → 𝕜} (ha : Summable fun k : ℕ ↦ ‖a k‖) :
    Memℓp a 1 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simpa using ha

private theorem summable_norm_l1_mul_infty (g : lp (fun _ : ℕ ↦ 𝕜) 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : Summable fun k : ℕ ↦ ‖g k * x k‖ := by
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_l1 g).mul_right ‖x‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x k) (norm_nonneg _)

private theorem summable_l1_mul_infty (g : lp (fun _ : ℕ ↦ 𝕜) 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : Summable fun k : ℕ ↦ g k * x k :=
  (summable_norm_l1_mul_infty g x).of_norm

/-- Coordinate evaluation of `lp.stdUnitVec`. -/
@[simp, grind =]
theorem stdUnitVec_apply (k j : ℕ) :
    stdUnitVec 𝕜 k j = if j = k then 1 else 0 := by
  rw [stdUnitVec_def, lp.single_apply, Pi.single_apply]

/-- Diagonal coordinate evaluation of `lp.stdUnitVec`. -/
@[grind =]
theorem stdUnitVec_apply_self (k : ℕ) : stdUnitVec 𝕜 k k = 1 := by
  simp

/-- Off-diagonal coordinate evaluation of `lp.stdUnitVec`. -/
theorem stdUnitVec_apply_ne {k j : ℕ} (h : j ≠ k) : stdUnitVec 𝕜 k j = 0 := by
  simp [h]

/-- Every standard unit vector in `ℓ_∞(ℕ, 𝕜)` has norm `1`. -/
@[simp, grind =]
theorem norm_stdUnitVec (k : ℕ) : ‖stdUnitVec 𝕜 k‖ = 1 := by
  rw [stdUnitVec_def, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞), norm_one]

/-- Canonical pairing embedding `ℓ_1(ℕ, 𝕜) ↪ (ℓ_∞(ℕ, 𝕜))*`, sending `g` to the functional
`x ↦ ∑' k, g k * x k`. -/
noncomputable def l1ToDualInfty (g : lp (fun _ : ℕ ↦ 𝕜) 1) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℕ, g k * x k
      map_add' := fun x y ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, mul_add]
        exact (summable_l1_mul_infty g x).tsum_add (summable_l1_mul_infty g y)
      map_smul' := fun c x ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun k : ℕ ↦ g k * (c * x k)) = fun k : ℕ ↦ c * (g k * x k) := by
          ext k; ring
        rw [h, tsum_mul_left] }
    ‖g‖
    (fun x ↦ by
      have hsum : Summable fun k : ℕ ↦ ‖g k * x k‖ := summable_norm_l1_mul_infty g x
      calc ‖∑' k : ℕ, g k * x k‖
          ≤ ∑' k : ℕ, ‖g k * x k‖ := norm_tsum_le_tsum_norm hsum
        _ ≤ ∑' k : ℕ, ‖g k‖ * ‖x‖ := by
            refine hsum.tsum_le_tsum (fun k ↦ ?_) ((summable_norm_l1 g).mul_right ‖x‖)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero x k) (norm_nonneg _)
        _ = (∑' k : ℕ, ‖g k‖) * ‖x‖ := tsum_mul_right
        _ = ‖g‖ * ‖x‖ := by rw [norm_l1_eq_tsum])

/-- Defining formula for `lp.l1ToDualInfty` on a sequence `x`. -/
theorem l1ToDualInfty_def (g : lp (fun _ : ℕ ↦ 𝕜) 1) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    l1ToDualInfty g x = ∑' k : ℕ, g k * x k :=
  (rfl)

/-- Pointwise evaluation of `lp.l1ToDualInfty`. -/
@[simp, grind =]
theorem l1ToDualInfty_apply (g : lp (fun _ : ℕ ↦ 𝕜) 1) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    l1ToDualInfty g x = ∑' k : ℕ, g k * x k :=
  (rfl)

/-- `lp.l1ToDualInfty g` recovers the `k`-th coordinate `g k` on `stdUnitVec 𝕜 k`. -/
@[grind =]
theorem l1ToDualInfty_stdUnitVec (g : lp (fun _ : ℕ ↦ 𝕜) 1) (k : ℕ) :
    l1ToDualInfty g (stdUnitVec 𝕜 k) = g k := by
  rw [l1ToDualInfty_apply, tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

@[simp, grind =]
theorem l1ToDualInfty_zero : l1ToDualInfty (0 : lp (fun _ : ℕ ↦ 𝕜) 1) = 0 := by
  ext x
  simp

theorem l1ToDualInfty_add (g₁ g₂ : lp (fun _ : ℕ ↦ 𝕜) 1) :
    l1ToDualInfty (g₁ + g₂) = l1ToDualInfty g₁ + l1ToDualInfty g₂ := by
  ext x
  simp only [l1ToDualInfty_apply, FunLike.coe_add, Pi.add_apply, add_mul, FunLike.coe_add]
  exact (summable_l1_mul_infty g₁ x).tsum_add (summable_l1_mul_infty g₂ x)

theorem l1ToDualInfty_sub (g₁ g₂ : lp (fun _ : ℕ ↦ 𝕜) 1) :
    l1ToDualInfty (g₁ - g₂) = l1ToDualInfty g₁ - l1ToDualInfty g₂ := by
  ext x
  simp only [l1ToDualInfty_apply, FunLike.coe_sub, Pi.sub_apply, sub_mul, FunLike.coe_sub]
  exact (summable_l1_mul_infty g₁ x).tsum_sub (summable_l1_mul_infty g₂ x)

theorem l1ToDualInfty_smul (c : 𝕜) (g : lp (fun _ : ℕ ↦ 𝕜) 1) :
    l1ToDualInfty (c • g) = c • l1ToDualInfty g := by
  ext x
  simp only [l1ToDualInfty_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    FunLike.coe_smul]
  rw [tsum_mul_left]

/-- `lp.l1ToDualInfty` is an isometric embedding `ℓ_1(ℕ, 𝕜) ↪ (ℓ_∞(ℕ, 𝕜))*`. -/
@[simp, grind =]
theorem norm_l1ToDualInfty (g : lp (fun _ : ℕ ↦ 𝕜) 1) : ‖l1ToDualInfty g‖ = ‖g‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _) ?_
  let x : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun k ↦ unitSign (g k), lp.memℓp_infty_of_forall_le 1 fun k ↦ norm_unitSign_le (g k)⟩
  have hx_norm : ‖x‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one fun k ↦ norm_unitSign_le (g k)
  have hval : l1ToDualInfty g x = ((‖g‖ : ℝ) : 𝕜) := by
    rw [l1ToDualInfty_apply, norm_l1_eq_tsum]
    have hterm : (fun k : ℕ ↦ g k * x k) = fun k : ℕ ↦ ((‖g k‖ : ℝ) : 𝕜) := by
      ext k
      exact mul_unitSign (g k)
    rw [hterm]
    exact (RCLike.ofRealCLM.map_tsum (summable_norm_l1 g)).symm
  have hle : ‖l1ToDualInfty g x‖ ≤ ‖l1ToDualInfty g‖ := by
    calc ‖l1ToDualInfty g x‖ ≤ ‖l1ToDualInfty g‖ * ‖x‖ := (l1ToDualInfty g).le_opNorm x
      _ ≤ ‖l1ToDualInfty g‖ * 1 :=
          mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      _ = ‖l1ToDualInfty g‖ := mul_one _
  rw [hval, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg g)] at hle
  exact hle

/-- A bounded linear functional `φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` is **singular** if it
vanishes on every standard unit vector `e_k` (equivalently, on `c_0`). -/
def IsSingularFunctional (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) : Prop :=
  ∀ k : ℕ, φ (stdUnitVec 𝕜 k) = 0

/-- Defining formula for `lp.IsSingularFunctional`. -/
theorem isSingularFunctional_def (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    IsSingularFunctional φ = ∀ k : ℕ, φ (stdUnitVec 𝕜 k) = 0 :=
  (rfl)

/-- Logical unfolding equivalence for `lp.IsSingularFunctional`. -/
@[simp, grind =]
theorem isSingularFunctional_iff {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} :
    IsSingularFunctional φ ↔ ∀ k : ℕ, φ (stdUnitVec 𝕜 k) = 0 :=
  Iff.rfl

theorem isSingularFunctional_zero :
    IsSingularFunctional (0 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :=
  fun _ ↦ rfl

theorem IsSingularFunctional.add {φ ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) (hψ : IsSingularFunctional ψ) :
    IsSingularFunctional (φ + ψ) := fun k ↦ by
  simp [hφ k, hψ k]

theorem IsSingularFunctional.neg {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) : IsSingularFunctional (-φ) := fun k ↦ by
  simp [hφ k]

theorem IsSingularFunctional.sub {φ ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) (hψ : IsSingularFunctional ψ) :
    IsSingularFunctional (φ - ψ) := fun k ↦ by
  simp [hφ k, hψ k]

theorem IsSingularFunctional.smul {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (c : 𝕜) (hφ : IsSingularFunctional φ) : IsSingularFunctional (c • φ) := fun k ↦ by
  simp [hφ k]

/-- A singular functional vanishes on every finitely supported sequence in `ℓ_∞(ℕ, 𝕜)`. -/
theorem IsSingularFunctional.eq_zero_of_finite_support {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) {x : lp (fun _ : ℕ ↦ 𝕜) ∞} {s : Finset ℕ}
    (hs : ∀ k, k ∉ s → x k = 0) : φ x = 0 := by
  have hx : x = ∑ k ∈ s, x k • stdUnitVec 𝕜 k := by
    ext j
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      stdUnitVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · exact hs j hj
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hφ k, smul_zero]

/-- Two sequences in `ℓ_∞(ℕ, 𝕜)` that eventually agree have the same image under any singular
functional. -/
theorem IsSingularFunctional.eq_of_eventually_eq {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) {x y : lp (fun _ : ℕ ↦ 𝕜) ∞} {N : ℕ}
    (hxy : ∀ k, N ≤ k → x k = y k) : φ x = φ y := by
  have hsub : φ (x - y) = 0 := hφ.eq_zero_of_finite_support (s := Finset.range N) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    simp [hxy k hk]
  exact sub_eq_zero.1 (by rwa [map_sub] at hsub)

/-- **Canonical `ℓ_1`–singular decomposition of `(ℓ_∞(ℕ, 𝕜))^*`.** Every bounded linear functional
`f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` decomposes uniquely as `f = l1ToDualInfty g + φ` with
`g ∈ ℓ_1(ℕ, 𝕜)` (`g k = f (stdUnitVec 𝕜 k)`) and `φ` singular. -/
theorem exists_unique_l1_singular_decomp (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    ∃! p : lp (fun _ : ℕ ↦ 𝕜) 1 × StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsSingularFunctional p.2 ∧ f = l1ToDualInfty p.1 + p.2 := by
  let a : ℕ → 𝕜 := fun k ↦ f (stdUnitVec 𝕜 k)
  have hsum_a : Summable fun k : ℕ ↦ ‖a k‖ := by
    refine summable_of_sum_le (c := ‖f‖) (fun k ↦ norm_nonneg _) fun s ↦ ?_
    let xs : lp (fun _ : ℕ ↦ 𝕜) ∞ := ∑ k ∈ s, unitSign (a k) • stdUnitVec 𝕜 k
    have hxs_norm : ‖xs‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      have hj : xs j = if j ∈ s then unitSign (a j) else 0 := by
        simp only [xs, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, stdUnitVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      rw [hj]
      split_ifs
      · exact norm_unitSign_le (a j)
      · simp
    have hfxs : f xs = ((∑ k ∈ s, ‖a k‖ : ℝ) : 𝕜) := by
      have h1 : f xs = ∑ k ∈ s, unitSign (a k) * a k := by
        simp [xs, a]
      rw [h1]
      calc ∑ k ∈ s, unitSign (a k) * a k
          = ∑ k ∈ s, a k * unitSign (a k) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = ∑ k ∈ s, ((‖a k‖ : ℝ) : 𝕜) := Finset.sum_congr rfl fun k _ ↦ mul_unitSign (a k)
        _ = ((∑ k ∈ s, ‖a k‖ : ℝ) : 𝕜) :=
            (map_sum (RCLike.ofRealCLM (K := 𝕜)) (fun k ↦ ‖a k‖) s).symm
    have hle : ‖f xs‖ ≤ ‖f‖ := by
      calc ‖f xs‖ ≤ ‖f‖ * ‖xs‖ := f.le_opNorm xs
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hxs_norm (norm_nonneg f)
        _ = ‖f‖ := mul_one _
    rw [hfxs, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hle
    exact hle
  let g : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨a, memℓp_one_of_summable hsum_a⟩
  let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := f - l1ToDualInfty g
  have hφ_sing : IsSingularFunctional φ := fun k ↦ by
    simp [φ, g, a]
  refine ⟨(g, φ), ⟨hφ_sing, by simp [φ]⟩, ?_⟩
  rintro ⟨g', φ'⟩ ⟨hφ'_sing, hf'⟩
  have hg_eq : g' = g := by
    ext k
    have hk := congrArg (fun T : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) ↦ T (stdUnitVec 𝕜 k)) hf'
    simpa [g, a, hφ'_sing k] using hk.symm
  have hφ_eq : φ' = φ := by
    rw [hg_eq] at hf'
    simpa [φ] using (eq_sub_of_add_eq' hf'.symm)
  exact Prod.ext hg_eq hφ_eq

/-- **Blatter–Cheney norm additivity.** For every `g ∈ ℓ_1(ℕ, 𝕜)` and every singular functional
`φ ∈ (ℓ_∞(ℕ, 𝕜))^*`, `‖l1ToDualInfty g + φ‖ = ‖g‖ + ‖φ‖`. -/
theorem norm_l1ToDualInfty_add_singular (g : lp (fun _ : ℕ ↦ 𝕜) 1)
    {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : IsSingularFunctional φ) :
    ‖l1ToDualInfty g + φ‖ = ‖g‖ + ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖l1ToDualInfty g + φ‖ ≤ ‖l1ToDualInfty g‖ + ‖φ‖ := norm_add_le _ _
      _ = ‖g‖ + ‖φ‖ := by rw [norm_l1ToDualInfty]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsum_g : Summable fun k : ℕ ↦ ‖g k‖ := summable_norm_l1 g
    have htend := hsum_g.hasSum.tendsto_sum_nat
    rw [← norm_l1_eq_tsum g, Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (ε / 3) (by linarith)
    have hhead : ‖g‖ - ε / 3 < ∑ k ∈ Finset.range N, ‖g k‖ := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have htail : ∑' k : ℕ, ‖g (k + N)‖ < ε / 3 := by
      have hsplit := hsum_g.sum_add_tsum_nat_add N
      rw [← norm_l1_eq_tsum g] at hsplit
      linarith
    have hex_u : ∃ u : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖u‖ ≤ 1 ∧ ‖φ‖ - ε / 3 ≤ ‖φ u‖ := by
      by_cases hφ0 : φ = 0
      · refine ⟨0, by simp, ?_⟩
        simp [hφ0]
        linarith
      · set c : ℝ := max 0 (‖φ‖ - ε / 3)
        have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.2 hφ0
        have hc_lt : c < ‖φ‖ := max_lt hφ_pos (by linarith)
        have hex : ∃ v : lp (fun _ : ℕ ↦ 𝕜) ∞, c * ‖v‖ < ‖φ v‖ := by
          by_contra hno
          push Not at hno
          exact not_le_of_gt hc_lt (ContinuousLinearMap.opNorm_le_bound φ (le_max_left _ _) hno)
        obtain ⟨v, hv⟩ := hex
        have hv_pos : 0 < ‖v‖ := by
          by_contra h0
          push Not at h0
          have hv0 : v = 0 := norm_le_zero_iff.1 h0
          simp [hv0] at hv
        let u : lp (fun _ : ℕ ↦ 𝕜) ∞ := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
            inv_mul_cancel₀ hv_pos.ne']
        have hφu : ‖φ‖ - ε / 3 ≤ ‖φ u‖ := by
          have hcalc : ‖φ u‖ = ‖φ v‖ / ‖v‖ := by
            rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
              div_eq_inv_mul]
          rw [hcalc, le_div_iff₀ hv_pos]
          exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le).trans hv.le
        exact ⟨u, hu_norm, hφu⟩
    obtain ⟨u, hu_norm, hu_ge⟩ := hex_u
    let u' : lp (fun _ : ℕ ↦ 𝕜) ∞ := unitSign (φ u) • u
    have hu'_norm : ‖u'‖ ≤ 1 := by
      calc ‖u'‖ = ‖unitSign (φ u)‖ * ‖u‖ := norm_smul _ _
        _ ≤ 1 * 1 := mul_le_mul (norm_unitSign_le _) hu_norm (norm_nonneg u) zero_le_one
        _ = 1 := one_mul 1
    have hφu' : φ u' = ((‖φ u‖ : ℝ) : 𝕜) := by
      rw [map_smul, smul_eq_mul, mul_comm, mul_unitSign]
    let xFun : ℕ → 𝕜 := fun k ↦ if k < N then unitSign (g k) else u' k
    have hxFun_le : ∀ k : ℕ, ‖xFun k‖ ≤ 1 := fun k ↦ by
      dsimp only [xFun]
      split_ifs
      · exact norm_unitSign_le (g k)
      · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero u' k).trans hu'_norm
    let x : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨xFun, lp.memℓp_infty_of_forall_le 1 hxFun_le⟩
    have hx_norm : ‖x‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hxFun_le
    have hφx : φ x = ((‖φ u‖ : ℝ) : 𝕜) := by
      rw [← hφu']
      exact hφ.eq_of_eventually_eq (N := N) fun k hk ↦ by
        change xFun k = u' k
        simp [xFun, not_lt.2 hk]
    have hgx : l1ToDualInfty g x =
        ((∑ k ∈ Finset.range N, ‖g k‖ : ℝ) : 𝕜) + ∑' k : ℕ, g (k + N) * x (k + N) := by
      rw [l1ToDualInfty_apply, ← (summable_l1_mul_infty g x).sum_add_tsum_nat_add N]
      congr 1
      calc ∑ k ∈ Finset.range N, g k * x k
          = ∑ k ∈ Finset.range N, ((‖g k‖ : ℝ) : 𝕜) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k < N := Finset.mem_range.1 hk
            have hx_k : xFun k = unitSign (g k) := by simp [xFun, hk']
            change g k * xFun k = _
            rw [hx_k]
            exact mul_unitSign (g k)
        _ = ((∑ k ∈ Finset.range N, ‖g k‖ : ℝ) : 𝕜) := by
            simp only [RCLike.ofReal_alg, map_sum]
    have htail_norm : ‖∑' k : ℕ, g (k + N) * x (k + N)‖ < ε / 3 := by
      have hsum_t : Summable fun k : ℕ ↦ ‖g (k + N) * x (k + N)‖ :=
        (summable_nat_add_iff N).2 (summable_norm_l1_mul_infty g x)
      have hsum_gn : Summable fun k : ℕ ↦ ‖g (k + N)‖ :=
        (summable_nat_add_iff N).2 hsum_g
      calc ‖∑' k : ℕ, g (k + N) * x (k + N)‖
          ≤ ∑' k : ℕ, ‖g (k + N) * x (k + N)‖ := norm_tsum_le_tsum_norm hsum_t
        _ ≤ ∑' k : ℕ, ‖g (k + N)‖ := by
            refine hsum_t.tsum_le_tsum (fun k ↦ ?_) hsum_gn
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hxFun_le (k + N))
        _ < ε / 3 := htail
    set S : ℝ := (∑ k ∈ Finset.range N, ‖g k‖) + ‖φ u‖
    have hS_nonneg : 0 ≤ S :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    have hval : (l1ToDualInfty g + φ) x =
        ((S : ℝ) : 𝕜) + ∑' k : ℕ, g (k + N) * x (k + N) := by
      simp only [FunLike.coe_add, Pi.add_apply, hgx, hφx, S, RCLike.ofReal_add]
      ring
    have hfx_ge : S - ‖∑' k : ℕ, g (k + N) * x (k + N)‖ ≤ ‖(l1ToDualInfty g + φ) x‖ := by
      have htri : ‖((S : ℝ) : 𝕜)‖ ≤
          ‖(l1ToDualInfty g + φ) x‖ + ‖∑' k : ℕ, g (k + N) * x (k + N)‖ := by
        calc ‖((S : ℝ) : 𝕜)‖
            = ‖(l1ToDualInfty g + φ) x - ∑' k : ℕ, g (k + N) * x (k + N)‖ := by
              rw [hval, add_sub_cancel_right]
          _ ≤ ‖(l1ToDualInfty g + φ) x‖ + ‖∑' k : ℕ, g (k + N) * x (k + N)‖ :=
              norm_sub_le _ _
      rw [RCLike.norm_ofReal, abs_of_nonneg hS_nonneg] at htri
      linarith
    have hfx_le : ‖(l1ToDualInfty g + φ) x‖ ≤ ‖l1ToDualInfty g + φ‖ := by
      calc ‖(l1ToDualInfty g + φ) x‖ ≤ ‖l1ToDualInfty g + φ‖ * ‖x‖ :=
            (l1ToDualInfty g + φ).le_opNorm x
        _ ≤ ‖l1ToDualInfty g + φ‖ * 1 :=
            mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = ‖l1ToDualInfty g + φ‖ := mul_one _
    linarith

end L1SingularDecomp

section BlatterCheney

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Boundedness above of the Blatter–Cheney coordinate supremum family on `ℓ_∞(ℕ, 𝕜)`. -/
theorem bddAbove_range_hyperplaneRetraction_lp_infty
    {g : lp (fun _ : ℕ ↦ 𝕜) 1} {φ f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) (hf : f = l1ToDualInfty g + φ) (hfnorm : ‖f‖ = 1)
    (z : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    BddAbove (Set.range fun k : ℕ ↦ ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖)) := by
  refine ⟨1 + ‖z‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hgk_le : ‖g k‖ ≤ 1 := by
    have hsum : ‖g‖ + ‖φ‖ = 1 := by rw [← norm_l1ToDualInfty_add_singular g hφ, ← hf, hfnorm]
    have hgk_g : ‖g k‖ ≤ ‖g‖ := lp.norm_apply_le_norm one_ne_zero g k
    linarith [norm_nonneg φ]
  have hzk_le : ‖z k‖ ≤ ‖z‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero z k
  have h1 : ‖(1 : 𝕜) - g k * z k‖ ≤ 1 + ‖g k‖ * ‖z k‖ := by
    calc ‖(1 : 𝕜) - g k * z k‖ ≤ ‖(1 : 𝕜)‖ + ‖g k * z k‖ := norm_sub_le _ _
      _ = 1 + ‖g k‖ * ‖z k‖ := by rw [norm_one, norm_mul]
  nlinarith

/-- **Blatter–Cheney exact hyperplane projection norm formula on `ℓ_∞(ℕ, 𝕜)`.** If
`f = l1ToDualInfty g + φ` with `g ∈ ℓ_1(ℕ, 𝕜)`, `φ` singular, `‖f‖ = 1`, and `f z = 1`, then the
operator norm of `Submodule.hyperplaneRetraction f hz` equals
`⨆ k : ℕ, (‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖))`. -/
theorem norm_hyperplaneRetraction_lp_infty
    {g : lp (fun _ : ℕ ↦ 𝕜) 1} {φ f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : IsSingularFunctional φ) (hf : f = l1ToDualInfty g + φ) (hfnorm : ‖f‖ = 1)
    {z : lp (fun _ : ℕ ↦ 𝕜) ∞} (hz : f z = 1) :
    ‖Submodule.hyperplaneRetraction f hz‖ =
      ⨆ k : ℕ, (‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖)) := by
  have hsum_norm : ‖g‖ + ‖φ‖ = 1 := by
    rw [← norm_l1ToDualInfty_add_singular g hφ, ← hf, hfnorm]
  let P := Submodule.hyperplaneRetraction f hz
  let hk : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦ lp.single 1 k (1 : 𝕜) - z k • g
  let ψk : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := fun k ↦ (-z k) • φ
  let Ψ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := fun k ↦ l1ToDualInfty (hk k) + ψk k
  have hΨ_apply : ∀ k x, Ψ k x = (P x : lp (fun _ : ℕ ↦ 𝕜) ∞) k := by
    intro k x
    have hsingle : l1ToDualInfty (lp.single 1 k (1 : 𝕜)) x = x k := by
      rw [l1ToDualInfty_apply, tsum_eq_single k]
      · simp
      · intro j hj
        have h0 : (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜)) j = 0 := by
          rw [lp.single_apply, Pi.single_eq_of_ne hj]
        rw [h0, zero_mul]
    calc Ψ k x
        = l1ToDualInfty (lp.single 1 k (1 : 𝕜)) x - z k * l1ToDualInfty g x - z k * φ x := by
          simp only [Ψ, hk, ψk, l1ToDualInfty_sub, l1ToDualInfty_smul,
            FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
          ring
      _ = x k - (l1ToDualInfty g x + φ x) * z k := by rw [hsingle]; ring
      _ = x k - f x * z k := by rw [hf, FunLike.coe_add, Pi.add_apply]
      _ = (P x : lp (fun _ : ℕ ↦ 𝕜) ∞) k := by
          have hP : (P x : lp (fun _ : ℕ ↦ 𝕜) ∞) = x - f x • z :=
            Submodule.hyperplaneRetraction_coe f hz x
          rw [hP, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hΨ_norm : ∀ k : ℕ, ‖Ψ k‖ = ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖) := by
    intro k
    rw [norm_l1ToDualInfty_add_singular (hk k) (hφ.smul (-z k))]
    have hhk_norm : ‖hk k‖ = ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (‖g‖ - ‖g k‖) := by
      have hsum_hk : Summable fun j : ℕ ↦ ‖hk k j‖ := summable_norm_l1 (hk k)
      have hsum_g : Summable fun j : ℕ ↦ ‖g j‖ := summable_norm_l1 g
      rw [norm_l1_eq_tsum (hk k), hsum_hk.tsum_eq_add_tsum_ite k]
      have hdiag : ‖hk k k‖ = ‖(1 : 𝕜) - g k * z k‖ := by
        have hk_eq : hk k k = 1 - g k * z k := by
          simp only [hk, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, lp.single_apply_self]
          ring
        rw [hk_eq]
      have hoff : (∑' j : ℕ, if j = k then (0 : ℝ) else ‖hk k j‖) =
          ‖z k‖ * (∑' j : ℕ, if j = k then (0 : ℝ) else ‖g j‖) := by
        rw [← tsum_mul_left]
        congr 1
        ext j
        split_ifs with hjk
        · simp
        · have h0 : (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜)) j = 0 := by
            rw [lp.single_apply, Pi.single_eq_of_ne hjk]
          have hk_eq : hk k j = - (z k * g j) := by
            simp only [hk, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, h0, zero_sub]
          rw [hk_eq]
          simp [norm_mul]
      have hg_split : (∑' j : ℕ, if j = k then (0 : ℝ) else ‖g j‖) = ‖g‖ - ‖g k‖ := by
        have h := hsum_g.tsum_eq_add_tsum_ite k
        rw [← norm_l1_eq_tsum g] at h
        linarith
      rw [hdiag, hoff, hg_split]
    have hψk_norm : ‖ψk k‖ = ‖z k‖ * ‖φ‖ := by
      simp [ψk, norm_smul]
    rw [hhk_norm, hψk_norm]
    have : ‖g‖ - ‖g k‖ + ‖φ‖ = 1 - ‖g k‖ := by linarith
    calc ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (‖g‖ - ‖g k‖) + ‖z k‖ * ‖φ‖
        = ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (‖g‖ - ‖g k‖ + ‖φ‖) := by ring
      _ = ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖) := by rw [this]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖Ψ k‖) := by
    simpa only [hΨ_norm] using bddAbove_range_hyperplaneRetraction_lp_infty hφ hf hfnorm z
  have hsup_nonneg : 0 ≤ ⨆ k : ℕ, ‖Ψ k‖ :=
    le_trans (norm_nonneg (Ψ 0)) (le_ciSup hbdd 0)
  have hP_eq_sup : ‖P‖ = ⨆ k : ℕ, ‖Ψ k‖ := by
    refine le_antisymm ?_ (ciSup_le fun k ↦ ?_)
    · refine ContinuousLinearMap.opNorm_le_bound P hsup_nonneg fun x ↦ ?_
      refine lp.norm_le_of_forall_le (mul_nonneg hsup_nonneg (norm_nonneg x)) fun k ↦ ?_
      have hcoord : ‖(P x : lp (fun _ : ℕ ↦ 𝕜) ∞) k‖ ≤ (⨆ j : ℕ, ‖Ψ j‖) * ‖x‖ := by
        rw [← hΨ_apply k x]
        exact ((Ψ k).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (le_ciSup hbdd k) (norm_nonneg x))
      exact hcoord
    · refine ContinuousLinearMap.opNorm_le_bound (Ψ k) (norm_nonneg P) fun x ↦ ?_
      rw [hΨ_apply k x]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (P x : lp (fun _ : ℕ ↦ 𝕜) ∞) k).trans
        (P.le_opNorm x)
  simpa only [hΨ_norm] using hP_eq_sup

/-- **Purely singular specialization of Blatter–Cheney.** If
`φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` is singular with `‖φ‖ = 1` and `φ z = 1`, then
`‖Submodule.hyperplaneRetraction φ hz‖ = 1 + ‖z‖`. -/
theorem norm_hyperplaneRetraction_lp_infty_of_singular
    {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : IsSingularFunctional φ) (hφnorm : ‖φ‖ = 1)
    {z : lp (fun _ : ℕ ↦ 𝕜) ∞} (hz : φ z = 1) :
    ‖Submodule.hyperplaneRetraction φ hz‖ = 1 + ‖z‖ := by
  have hbc := norm_hyperplaneRetraction_lp_infty (g := (0 : lp (fun _ : ℕ ↦ 𝕜) 1)) hφ
    (by simp) hφnorm hz
  have hsimp : (fun k : ℕ ↦ ‖(1 : 𝕜) - (0 : lp (fun _ : ℕ ↦ 𝕜) 1) k * z k‖ +
      ‖z k‖ * (1 - ‖(0 : lp (fun _ : ℕ ↦ 𝕜) 1) k‖)) = fun k : ℕ ↦ 1 + ‖z k‖ := by
    ext k
    simp
  rw [hbc, hsimp]
  have hbdd_add : BddAbove (Set.range fun k : ℕ ↦ 1 + ‖z k‖) := by
    refine ⟨1 + ‖z‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact add_le_add_right (lp.norm_apply_le_norm ENNReal.top_ne_zero z k) 1
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦
      add_le_add_right (lp.norm_apply_le_norm ENNReal.top_ne_zero z k) 1
  · rw [lp.norm_eq_ciSup]
    have hle : ⨆ k : ℕ, ‖z k‖ ≤ (⨆ k : ℕ, (1 + ‖z k‖)) - 1 := by
      refine ciSup_le fun k ↦ ?_
      have hk : 1 + ‖z k‖ ≤ ⨆ j : ℕ, (1 + ‖z j‖) := le_ciSup hbdd_add k
      linarith
    linarith

end BlatterCheney

end lp
