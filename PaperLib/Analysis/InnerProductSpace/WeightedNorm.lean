module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Krein's Undeformed-Norm Inequality for Deformed Inner Products

Given a positive operator `K : H →L[𝕜] H` (`0 ≤ K`) on an inner product space `H` over `𝕜`
(`[RCLike 𝕜]`), the `K`-deformed sesquilinear form `⟪ξ, K η⟫_𝕜` is positive semidefinite and
induces a seminorm `K.deformedNorm ξ = √(RCLike.re ⟪ξ, K ξ⟫_𝕜)`. An operator `X' : H →L[𝕜] H` is a
`K`-deformed adjoint of `X : H →L[𝕜] H` when `⟪X' ξ, K η⟫_𝕜 = ⟪ξ, K (X η)⟫_𝕜` for all `ξ, η : H`
(equivalently `K ∘L X' = X† ∘L K` when `H` is complete).

The main result is Krein's inequality (Bożejko--Speicher's undeformed-norm estimate): if `0 ≤ K`
and `K.IsDeformedAdjoint X X'`, then
`RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ≤ ‖X‖ * ‖X'‖ * RCLike.re ⟪ξ, K ξ⟫_𝕜`,
`K.deformedNorm (X ξ) ≤ √(‖X‖ * ‖X'‖) * K.deformedNorm ξ`, and
`K.deformedOpSeminorm X ≤ √(‖X‖ * ‖X'‖)`. The proof uses positive-semidefinite Cauchy--Schwarz
and dyadic iteration on powers of `T = X' ∘L X`, avoiding operator-monotonicity gaps.

## Main declarations

* `ContinuousLinearMap.deformedInner`, `ContinuousLinearMap.deformedNorm`,
  `ContinuousLinearMap.sq_norm_deformedInner_le`
* `ContinuousLinearMap.IsDeformedAdjoint`, `ContinuousLinearMap.isDeformedAdjoint_iff`,
  `ContinuousLinearMap.isDeformedAdjoint_one_iff`, `ContinuousLinearMap.isDeformedAdjoint_adjoint`
* `ContinuousLinearMap.deformedOpSeminorm`, `ContinuousLinearMap.deformedOpSeminorm_le`,
  `ContinuousLinearMap.deformedNorm_map_le_deformedOpSeminorm`
* `ContinuousLinearMap.re_deformedInner_map_self_le`, `ContinuousLinearMap.deformedNorm_map_le`,
  `ContinuousLinearMap.deformedOpSeminorm_le_sqrt_norm_mul`
* `ContinuousLinearMap.exists_isDeformedAdjoint_krein_sharp_finTwo`,
  `ContinuousLinearMap.exists_not_isDeformedAdjoint_unbounded_finTwo`,
  `ContinuousLinearMap.exists_not_nonneg_krein_fails_finTwo`

## References

* Michael Anshelevich, Jacob Mashburn, *Some Fock spaces with depth two action*,
  arXiv:2103.13936 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace ContinuousLinearMap

section DeformedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `K`-deformed sesquilinear form `⟪ξ, K η⟫_𝕜` associated with `K : H →L[𝕜] H`. -/
def deformedInner (K : H →L[𝕜] H) (ξ η : H) : 𝕜 := ⟪ξ, K η⟫_𝕜

theorem deformedInner_def (K : H →L[𝕜] H) (ξ η : H) : K.deformedInner ξ η = ⟪ξ, K η⟫_𝕜 := rfl

@[simp, grind =]
theorem deformedInner_apply (K : H →L[𝕜] H) (ξ η : H) : K.deformedInner ξ η = ⟪ξ, K η⟫_𝕜 := rfl

/-- The `K`-deformed seminorm `√(RCLike.re ⟪ξ, K ξ⟫_𝕜)` associated with `K : H →L[𝕜] H`. -/
def deformedNorm (K : H →L[𝕜] H) (ξ : H) : ℝ := Real.sqrt (RCLike.re (K.deformedInner ξ ξ))

theorem deformedNorm_def (K : H →L[𝕜] H) (ξ : H) :
    K.deformedNorm ξ = Real.sqrt (RCLike.re (K.deformedInner ξ ξ)) := rfl

/-- The `K`-deformed seminorm is nonnegative. -/
theorem deformedNorm_nonneg (K : H →L[𝕜] H) (ξ : H) : 0 ≤ K.deformedNorm ξ := Real.sqrt_nonneg _

/-- The `K`-deformed seminorm vanishes at `0`. -/
@[simp, grind =]
theorem deformedNorm_zero (K : H →L[𝕜] H) : K.deformedNorm 0 = 0 := by simp [deformedNorm_def]

/-- Scalar homogeneity of `K.deformedNorm`. -/
@[simp, grind =]
theorem deformedNorm_smul (K : H →L[𝕜] H) (c : 𝕜) (ξ : H) :
    K.deformedNorm (c • ξ) = ‖c‖ * K.deformedNorm ξ := by
  rw [deformedNorm_def, deformedInner_apply, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c), deformedNorm_def,
    deformedInner_apply]

/-- For `K = 1`, `deformedNorm` coincides with the ambient norm. -/
@[simp, grind =]
theorem deformedNorm_one (ξ : H) : (1 : H →L[𝕜] H).deformedNorm ξ = ‖ξ‖ := by
  simp [deformedNorm_def]

/-- For `0 ≤ K`, the quadratic form `RCLike.re ⟪ξ, K ξ⟫_𝕜` is nonnegative. -/
theorem re_deformedInner_self_nonneg {K : H →L[𝕜] H} (hK : 0 ≤ K) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, K ξ⟫_𝕜 := (nonneg_iff_isPositive.mp hK).re_inner_nonneg_right ξ

/-- Squaring `K.deformedNorm ξ` recovers `RCLike.re ⟪ξ, K ξ⟫_𝕜` when `0 ≤ K`. -/
theorem sq_deformedNorm {K : H →L[𝕜] H} (hK : 0 ≤ K) (ξ : H) :
    K.deformedNorm ξ ^ 2 = RCLike.re ⟪ξ, K ξ⟫_𝕜 := Real.sq_sqrt (re_deformedInner_self_nonneg hK ξ)

/-- Upper bound `RCLike.re ⟪ξ, K ξ⟫_𝕜 ≤ ‖K‖ * ‖ξ‖ ^ 2`. -/
theorem re_deformedInner_self_le (K : H →L[𝕜] H) (ξ : H) :
    RCLike.re ⟪ξ, K ξ⟫_𝕜 ≤ ‖K‖ * ‖ξ‖ ^ 2 := by
  calc RCLike.re ⟪ξ, K ξ⟫_𝕜 ≤ ‖⟪ξ, K ξ⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖ξ‖ * ‖K ξ‖ := norm_inner_le_norm ξ (K ξ)
    _ ≤ ‖ξ‖ * (‖K‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (K.le_opNorm ξ) (norm_nonneg ξ)
    _ = ‖K‖ * ‖ξ‖ ^ 2 := by ring

/-- Upper bound `K.deformedNorm ξ ≤ Real.sqrt ‖K‖ * ‖ξ‖`. -/
theorem deformedNorm_le (K : H →L[𝕜] H) (ξ : H) : K.deformedNorm ξ ≤ Real.sqrt ‖K‖ * ‖ξ‖ := by
  rw [deformedNorm_def, deformedInner_apply]
  calc Real.sqrt (RCLike.re ⟪ξ, K ξ⟫_𝕜)
      ≤ Real.sqrt (‖K‖ * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (re_deformedInner_self_le K ξ)
    _ = Real.sqrt ‖K‖ * ‖ξ‖ := by rw [Real.sqrt_mul (norm_nonneg K), Real.sqrt_sq (norm_nonneg ξ)]

/-- Conjugate symmetry of `K.deformedInner` for a positive operator `K`. -/
theorem deformedInner_conj {K : H →L[𝕜] H} (hK : 0 ≤ K) (ξ η : H) :
    conj (K.deformedInner ξ η) = K.deformedInner η ξ := by
  rw [deformedInner_apply, deformedInner_apply, inner_conj_symm,
    (nonneg_iff_isPositive.mp hK).inner_left_eq_inner_right]

/-- **Positive-semidefinite Cauchy--Schwarz inequality**: for `0 ≤ K` and all `x, y : H`,
`‖⟪x, K y⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪x, K x⟫_𝕜 * RCLike.re ⟪y, K y⟫_𝕜`. -/
theorem sq_norm_deformedInner_le {K : H →L[𝕜] H} (hK : 0 ≤ K) (x y : H) :
    ‖⟪x, K y⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪x, K x⟫_𝕜 * RCLike.re ⟪y, K y⟫_𝕜 := by
  set a := RCLike.re ⟪x, K x⟫_𝕜; set b := RCLike.re ⟪y, K y⟫_𝕜; set r := ‖⟪x, K y⟫_𝕜‖ ^ 2
  have ha := re_deformedInner_self_nonneg hK x; have hb := re_deformedInner_self_nonneg hK y
  have hsymm : ⟪y, K x⟫_𝕜 = conj ⟪x, K y⟫_𝕜 := by
    rw [inner_conj_symm, (nonneg_iff_isPositive.mp hK).inner_left_eq_inner_right]
  have hquad (t : ℝ) : 0 ≤ a + 2 * t * r + t ^ 2 * r * b := by
    let c : 𝕜 := (t : 𝕜) * conj ⟪x, K y⟫_𝕜
    have hnonneg := re_deformedInner_self_nonneg hK (x + c • y)
    have hre1 : RCLike.re (c * ⟪x, K y⟫_𝕜) = t * r := by
      have hmul : c * ⟪x, K y⟫_𝕜 = ((t * r : ℝ) : 𝕜) := by
        simp only [c, r, mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      rw [hmul, RCLike.ofReal_re]
    have hre2 : RCLike.re (conj c * ⟪y, K x⟫_𝕜) = t * r := by
      rw [hsymm, ← map_mul, RCLike.conj_re, hre1]
    have hre3 : RCLike.re (c * conj c * ⟪y, K y⟫_𝕜) = t ^ 2 * r * b := by
      have hc : c * conj c = ((t ^ 2 * r : ℝ) : 𝕜) := by
        rw [mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]
        simp only [c, r, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, mul_pow, sq_abs,
          RCLike.ofReal_mul, RCLike.ofReal_pow]
      rw [hc, RCLike.re_ofReal_mul]
    have hexp : RCLike.re ⟪x + c • y, K (x + c • y)⟫_𝕜 = a + 2 * t * r + t ^ 2 * r * b := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, mul_add, ← mul_assoc]
      rw [hre1, hre2, hre3]
      change a + t * r + (t * r + t ^ 2 * r * b) = a + 2 * t * r + t ^ 2 * r * b; ring
    linarith
  by_cases hr0 : r = 0
  · rw [hr0]; exact mul_nonneg ha hb
  · have hr_pos : 0 < r := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hr0)
    by_cases hb0 : b = 0
    · have hval := hquad (-(a + 1) / (2 * r)); rw [hb0, mul_zero, add_zero] at hval
      have hmul : 2 * (-(a + 1) / (2 * r)) * r = -(a + 1) := by field_simp [hr_pos.ne']
      linarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hval := hquad (-b⁻¹)
      have hsimp : a + 2 * (-b⁻¹) * r + (-b⁻¹) ^ 2 * r * b = (a * b - r) / b := by
        field_simp [hb_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hval
      rcases hval with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

end DeformedForm

section DeformedAdjoint

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `X'` is a `K`-deformed adjoint of `X` if `⟪X' ξ, K η⟫_𝕜 = ⟪ξ, K (X η)⟫_𝕜` for all
`ξ, η : H`. -/
def IsDeformedAdjoint (K X X' : H →L[𝕜] H) : Prop :=
  ∀ ξ η : H, ⟪X' ξ, K η⟫_𝕜 = ⟪ξ, K (X η)⟫_𝕜

theorem isDeformedAdjoint_def (K X X' : H →L[𝕜] H) :
    K.IsDeformedAdjoint X X' ↔ ∀ ξ η : H, ⟪X' ξ, K η⟫_𝕜 = ⟪ξ, K (X η)⟫_𝕜 := Iff.rfl

/-- Symmetry of `K.IsDeformedAdjoint` when `K` is symmetric (in particular when `0 ≤ K`). -/
theorem IsDeformedAdjoint.symm {K X X' : H →L[𝕜] H} (hK : K.IsSymmetric)
    (hX : K.IsDeformedAdjoint X X') : K.IsDeformedAdjoint X' X := fun ξ η ↦ by
  have h1 := congrArg star (hX η ξ)
  simp only [RCLike.star_def, inner_conj_symm, hK.apply_clm] at h1
  exact h1.symm

/-- Composition reverses the order of `K`-deformed adjoints. -/
theorem IsDeformedAdjoint.comp {K X X' Y Y' : H →L[𝕜] H}
    (hX : K.IsDeformedAdjoint X X') (hY : K.IsDeformedAdjoint Y Y') :
    K.IsDeformedAdjoint (X.comp Y) (Y'.comp X') := fun ξ η ↦ by
  calc ⟪(Y'.comp X') ξ, K η⟫_𝕜 = ⟪X' ξ, K (Y η)⟫_𝕜 := hY _ _
    _ = ⟪ξ, K (X (Y η))⟫_𝕜 := hX _ _

/-- When `K` is symmetric and `K.IsDeformedAdjoint X X'`, `T = X' ∘L X` is `K`-self-adjoint. -/
theorem IsDeformedAdjoint.comp_self_isSymmetric {K X X' : H →L[𝕜] H} (hK : K.IsSymmetric)
    (hX : K.IsDeformedAdjoint X X') : K.IsDeformedAdjoint (X'.comp X) (X'.comp X) :=
  (hX.symm hK).comp hX

section Complete

variable [CompleteSpace H]

/-- On a complete space with `0 ≤ K`, `K.IsDeformedAdjoint X X'` is equivalent to
`K.comp X' = (X†).comp K`. -/
theorem isDeformedAdjoint_iff {K X X' : H →L[𝕜] H} (hK : 0 ≤ K) :
    K.IsDeformedAdjoint X X' ↔ K.comp X' = (X†).comp K := by
  have hsymm := (nonneg_iff_isPositive.mp hK).isSymmetric
  constructor
  · intro h; ext ξ; refine ext_inner_right 𝕜 fun η ↦ ?_
    change ⟪K (X' ξ), η⟫_𝕜 = ⟪(X†) (K ξ), η⟫_𝕜
    rw [hsymm.apply_clm, h ξ η, adjoint_inner_left, hsymm.apply_clm]
  · intro h ξ η
    have hinner := congrArg (fun z ↦ ⟪z, η⟫_𝕜) (DFunLike.congr_fun h ξ)
    dsimp only [comp_apply] at hinner
    rwa [hsymm.apply_clm, adjoint_inner_left, hsymm.apply_clm] at hinner

/-- For `K = 1` on a complete space, `(1 : H →L[𝕜] H).IsDeformedAdjoint X X'` iff `X' = X†`. -/
@[simp, grind =]
theorem isDeformedAdjoint_one_iff (X X' : H →L[𝕜] H) :
    (1 : H →L[𝕜] H).IsDeformedAdjoint X X' ↔ X' = X† := by
  rw [isDeformedAdjoint_iff (nonneg_iff_isPositive.mpr isPositive_one), one_def, id_comp, comp_id]

/-- On a complete space, the Hilbert adjoint `X†` is the `1`-deformed adjoint of `X`. -/
theorem isDeformedAdjoint_adjoint (X : H →L[𝕜] H) :
    (1 : H →L[𝕜] H).IsDeformedAdjoint X (X†) := (isDeformedAdjoint_one_iff X (X†)).mpr rfl

end Complete

end DeformedAdjoint

section DeformedOpSeminorm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `K`-deformed operator seminorm of `X : H →L[𝕜] H` relative to `K.deformedNorm`.
(Takes the default `0` if `X` admits no finite `K`-deformed bound.) -/
def deformedOpSeminorm (K X : H →L[𝕜] H) : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧ ∀ ξ : H, K.deformedNorm (X ξ) ≤ C * K.deformedNorm ξ }

theorem deformedOpSeminorm_def (K X : H →L[𝕜] H) :
    K.deformedOpSeminorm X =
      sInf { C : ℝ | 0 ≤ C ∧ ∀ ξ : H, K.deformedNorm (X ξ) ≤ C * K.deformedNorm ξ } := rfl

/-- The `K`-deformed operator seminorm is nonnegative. -/
theorem deformedOpSeminorm_nonneg (K X : H →L[𝕜] H) : 0 ≤ K.deformedOpSeminorm X :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Upper bound on `K.deformedOpSeminorm X` from a uniform `K`-deformed bound. -/
theorem deformedOpSeminorm_le {K X : H →L[𝕜] H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ : H, K.deformedNorm (X ξ) ≤ C * K.deformedNorm ξ) : K.deformedOpSeminorm X ≤ C :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC, h⟩

/-- If `X` admits a finite `K`-deformed bound, then `K.deformedOpSeminorm X` bounds
`K.deformedNorm (X ξ)` for every `ξ : H`. -/
theorem deformedNorm_map_le_deformedOpSeminorm {K X : H →L[𝕜] H}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : H, K.deformedNorm (X ξ) ≤ C * K.deformedNorm ξ) (ξ : H) :
    K.deformedNorm (X ξ) ≤ K.deformedOpSeminorm X * K.deformedNorm ξ := by
  rcases hbdd with ⟨C0, hC0, h0⟩
  by_cases hξ : K.deformedNorm ξ = 0
  · have hXeq : K.deformedNorm (X ξ) = 0 :=
      le_antisymm (by simpa [hξ] using h0 ξ) (deformedNorm_nonneg K (X ξ))
    simp [hξ, hXeq]
  · have hξ_pos : 0 < K.deformedNorm ξ := lt_of_le_of_ne (deformedNorm_nonneg K ξ) (Ne.symm hξ)
    rw [← div_le_iff₀ hξ_pos]
    exact le_csInf ⟨C0, hC0, h0⟩ fun _ hC ↦ (div_le_iff₀ hξ_pos).mpr (hC.2 ξ)

/-- For `K = 1`, `deformedOpSeminorm` coincides with the standard operator norm `‖X‖`. -/
@[simp, grind =]
theorem deformedOpSeminorm_one (X : H →L[𝕜] H) : (1 : H →L[𝕜] H).deformedOpSeminorm X = ‖X‖ := by
  apply le_antisymm
  · exact deformedOpSeminorm_le (norm_nonneg X) fun ξ ↦ by simpa using X.le_opNorm ξ
  · refine opNorm_le_bound _ (deformedOpSeminorm_nonneg 1 X) fun ξ ↦ ?_
    simpa using deformedNorm_map_le_deformedOpSeminorm (K := (1 : H →L[𝕜] H))
      ⟨‖X‖, norm_nonneg X, fun v ↦ by simpa using X.le_opNorm v⟩ ξ

end DeformedOpSeminorm

section KreinInequality

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem sq_re_deformedInner_pow_le {K T : H →L[𝕜] H} (hK : 0 ≤ K)
    (hT : K.IsDeformedAdjoint T T) (k : ℕ) (ξ : H) :
    RCLike.re ⟪(T ^ k) ξ, K ((T ^ k) ξ)⟫_𝕜 ^ 2 ≤
      RCLike.re ⟪ξ, K ξ⟫_𝕜 * RCLike.re ⟪(T ^ (2 * k)) ξ, K ((T ^ (2 * k)) ξ)⟫_𝕜 := by
  have hpow : ∀ n : ℕ, K.IsDeformedAdjoint (T ^ n) (T ^ n) := fun n ↦ by
    induction n with
    | zero => intro u v; simp
    | succ n ih => simpa only [← mul_def, ← pow_succ, ← pow_succ'] using ih.comp hT
  have hinner : ⟪(T ^ k) ξ, K ((T ^ k) ξ)⟫_𝕜 = ⟪ξ, K ((T ^ (2 * k)) ξ)⟫_𝕜 := by
    rw [hpow k ξ _, two_mul, pow_add, mul_apply_eq_comp]
  have hre : RCLike.re ⟪(T ^ k) ξ, K ((T ^ k) ξ)⟫_𝕜 ≤ ‖⟪ξ, K ((T ^ (2 * k)) ξ)⟫_𝕜‖ :=
    hinner ▸ RCLike.re_le_norm _
  exact (pow_le_pow_left₀ (re_deformedInner_self_nonneg hK _) hre 2).trans
    (sq_norm_deformedInner_le hK ξ ((T ^ (2 * k)) ξ))

private theorem dyadic_pow_re_deformedInner_le {K X X' : H →L[𝕜] H} (hK : 0 ≤ K)
    (hX : K.IsDeformedAdjoint X X') (ξ : H) {m : ℕ} (hm : 1 ≤ m) :
    RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ^ (2 ^ m) ≤ RCLike.re ⟪ξ, K ξ⟫_𝕜 ^ (2 ^ m - 1) *
      RCLike.re ⟪((X'.comp X) ^ (2 ^ (m - 1))) ξ, K (((X'.comp X) ^ (2 ^ (m - 1))) ξ)⟫_𝕜 := by
  set T := X'.comp X; have hsymm := (nonneg_iff_isPositive.mp hK).isSymmetric
  have hT := hX.comp_self_isSymmetric hsymm
  induction m, hm using Nat.le_induction with
  | base =>
    have hre : RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ≤ ‖⟪ξ, K (T ξ)⟫_𝕜‖ :=
      ((hX.symm hsymm) ξ (X ξ)) ▸ RCLike.re_le_norm _
    simpa [T] using (pow_le_pow_left₀ (re_deformedInner_self_nonneg hK _) hre 2).trans
      (sq_norm_deformedInner_le hK ξ (T ξ))
  | succ m hm ih =>
    have hpow_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
      cases m with | zero => omega | succ k => simp [pow_succ', two_mul]
    have hstep := by simpa [hpow_eq] using sq_re_deformedInner_pow_le hK hT (2 ^ (m - 1)) ξ
    have ha₀ := re_deformedInner_self_nonneg hK ξ; have ha₁ := re_deformedInner_self_nonneg hK (X ξ)
    have hpow_sub : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    calc RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ^ (2 ^ (m + 1))
        = (RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ^ (2 ^ m)) ^ 2 := by rw [Nat.pow_succ, pow_mul]
      _ ≤ (RCLike.re ⟪ξ, K ξ⟫_𝕜 ^ (2 ^ m - 1) *
            RCLike.re ⟪(T ^ (2 ^ (m - 1))) ξ, K ((T ^ (2 ^ (m - 1))) ξ)⟫_𝕜) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ RCLike.re ⟪ξ, K ξ⟫_𝕜 ^ (2 * (2 ^ m - 1)) *
            (RCLike.re ⟪ξ, K ξ⟫_𝕜 * RCLike.re ⟪(T ^ (2 ^ m)) ξ, K ((T ^ (2 ^ m)) ξ)⟫_𝕜) := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = RCLike.re ⟪ξ, K ξ⟫_𝕜 ^ (2 ^ (m + 1) - 1) *
            RCLike.re ⟪(T ^ (2 ^ ((m + 1) - 1))) ξ, K ((T ^ (2 ^ ((m + 1) - 1))) ξ)⟫_𝕜 := by
          rw [← mul_assoc, ← pow_succ, hpow_sub, Nat.add_sub_cancel]

/-- **Krein's inequality (Bożejko--Speicher undeformed-norm estimate)** in quadratic-form
version: if `0 ≤ K` and `K.IsDeformedAdjoint X X'`, then for every `ξ : H`,
`RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ≤ ‖X‖ * ‖X'‖ * RCLike.re ⟪ξ, K ξ⟫_𝕜`. -/
theorem re_deformedInner_map_self_le {K X X' : H →L[𝕜] H} (hK : 0 ≤ K)
    (hX : K.IsDeformedAdjoint X X') (ξ : H) :
    RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜 ≤ ‖X‖ * ‖X'‖ * RCLike.re ⟪ξ, K ξ⟫_𝕜 := by
  set a₀ := RCLike.re ⟪ξ, K ξ⟫_𝕜; set c₁ := RCLike.re ⟪X ξ, K (X ξ)⟫_𝕜; set T := X'.comp X
  have ha₀ := re_deformedInner_self_nonneg hK ξ; have hc₁ := re_deformedInner_self_nonneg hK (X ξ)
  have hsymm := (nonneg_iff_isPositive.mp hK).isSymmetric
  by_contra hlt; push Not at hlt
  have hc₁_pos : 0 < c₁ := lt_of_le_of_lt (by positivity) hlt
  by_cases ha₀0 : a₀ = 0
  · have h1' : c₁ ^ 2 ≤ a₀ * RCLike.re ⟪T ξ, K (T ξ)⟫_𝕜 := by
      simpa [a₀, c₁, T] using dyadic_pow_re_deformedInner_le hK hX ξ (m := 1) le_rfl
    rw [ha₀0, zero_mul] at h1'; linarith [sq_pos_of_pos hc₁_pos]
  · have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha₀0)
    by_cases hM0 : ‖X‖ * ‖X'‖ = 0
    · rcases mul_eq_zero.mp hM0 with hX0 | hX'0
      · linarith [show c₁ = 0 by simp [c₁, norm_eq_zero.mp hX0]]
      · have heq := (hX.symm hsymm) ξ (X ξ)
        have hTeq : T = 0 := by simp [T, norm_eq_zero.mp hX'0]
        change ⟪X ξ, K (X ξ)⟫_𝕜 = ⟪ξ, K (T ξ)⟫_𝕜 at heq
        linarith [show c₁ = 0 by simp [c₁, heq, hTeq]]
    · have hM_pos : 0 < ‖X‖ * ‖X'‖ := lt_of_le_of_ne (by positivity) (Ne.symm hM0)
      set M := ‖X‖ * ‖X'‖; set B := ‖K‖ * ‖ξ‖ ^ 2; set r := c₁ / (M * a₀)
      have hr : 1 < r := (one_lt_div (by positivity)).mpr hlt
      have hpow_le {m : ℕ} (hm : 1 ≤ m) : r ^ (2 ^ m) ≤ B / a₀ := by
        have hdyad := dyadic_pow_re_deformedInner_le hK hX ξ hm
        have hTnorm : ‖T‖ ≤ M := (opNorm_comp_le X' X).trans_eq (mul_comm ‖X'‖ ‖X‖)
        have hpow2 : (M ^ (2 ^ (m - 1))) ^ 2 = M ^ (2 ^ m) := by
          rw [← pow_mul]; congr 1; cases m with | zero => omega | succ k => simp [Nat.pow_succ]
        have h2 : ‖(T ^ (2 ^ (m - 1))) ξ‖ ≤ M ^ (2 ^ (m - 1)) * ‖ξ‖ :=
          ((T ^ _).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right
            ((norm_pow_le' T (Nat.pos_of_ne_zero (by positivity))).trans
              (pow_le_pow_left₀ (norm_nonneg T) hTnorm _)) (norm_nonneg ξ))
        have htail : RCLike.re ⟪(T ^ (2 ^ (m - 1))) ξ, K ((T ^ (2 ^ (m - 1))) ξ)⟫_𝕜 ≤
            B * M ^ (2 ^ m) :=
          (re_deformedInner_self_le K _).trans ((by gcongr : ‖K‖ * _ ^ 2 ≤
            ‖K‖ * (M ^ (2 ^ (m - 1)) * ‖ξ‖) ^ 2).trans_eq (by rw [mul_pow, hpow2]; ring))
        have hbound := hdyad.trans (mul_le_mul_of_nonneg_left htail (by positivity))
        rw [div_pow, div_le_iff₀ (by positivity)]
        have ha₀_pow : a₀ ^ (2 ^ m) = a₀ * a₀ ^ (2 ^ m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
        have hrhs : (B / a₀) * (M * a₀) ^ (2 ^ m) = a₀ ^ (2 ^ m - 1) * (B * M ^ (2 ^ m)) := by
          rw [mul_pow, ha₀_pow]; field_simp [ha₀_pos.ne']
        exact hbound.trans_eq hrhs.symm
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / a₀) hr
      have hN_le : N ≤ 2 ^ (N + 1) :=
        le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      linarith [hpow_le (m := N + 1) (by omega), hN.trans_le (pow_le_pow_right₀ hr.le hN_le)]

/-- **Krein's inequality (Bożejko--Speicher undeformed-norm estimate)** in seminorm form:
if `0 ≤ K` and `K.IsDeformedAdjoint X X'`, then for every `ξ : H`,
`K.deformedNorm (X ξ) ≤ √(‖X‖ * ‖X'‖) * K.deformedNorm ξ`. -/
theorem deformedNorm_map_le {K X X' : H →L[𝕜] H} (hK : 0 ≤ K)
    (hX : K.IsDeformedAdjoint X X') (ξ : H) :
    K.deformedNorm (X ξ) ≤ Real.sqrt (‖X‖ * ‖X'‖) * K.deformedNorm ξ := by
  rw [deformedNorm_def, deformedNorm_def, deformedInner_apply, deformedInner_apply,
    ← Real.sqrt_mul (mul_nonneg (norm_nonneg X) (norm_nonneg X'))]
  exact Real.sqrt_le_sqrt (re_deformedInner_map_self_le hK hX ξ)

/-- **Krein's operator-seminorm estimate**: if `0 ≤ K` and `K.IsDeformedAdjoint X X'`, then
`K.deformedOpSeminorm X ≤ √(‖X‖ * ‖X'‖)`. -/
theorem deformedOpSeminorm_le_sqrt_norm_mul {K X X' : H →L[𝕜] H} (hK : 0 ≤ K)
    (hX : K.IsDeformedAdjoint X X') : K.deformedOpSeminorm X ≤ Real.sqrt (‖X‖ * ‖X'‖) :=
  deformedOpSeminorm_le (Real.sqrt_nonneg _) (deformedNorm_map_le hK hX)

/-- Specialization of Krein's inequality to a `K`-self-adjoint operator `K.IsDeformedAdjoint X X`:
`K.deformedNorm (X ξ) ≤ ‖X‖ * K.deformedNorm ξ` for all `ξ : H`. -/
theorem deformedNorm_map_le_of_self {K X : H →L[𝕜] H} (hK : 0 ≤ K)
    (hX : K.IsDeformedAdjoint X X) (ξ : H) : K.deformedNorm (X ξ) ≤ ‖X‖ * K.deformedNorm ξ := by
  have h := deformedNorm_map_le hK hX ξ
  rwa [← sq, Real.sqrt_sq (norm_nonneg X)] at h

end KreinInequality

section Witnesses

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private def finTwoCLM (a b c d : ℂ) : E2 →L[ℂ] E2 :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private theorem finTwoCLM_apply_zero (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 0 = a * x 0 + b * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem finTwoCLM_apply_one (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 1 = c * x 0 + d * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem inner_finTwoCLM_right (a b c d : ℂ) (x y : E2) :
    ⟪x, finTwoCLM a b c d y⟫_ℂ =
      (a * y 0 + b * y 1) * conj (x 0) + (c * y 0 + d * y 1) * conj (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private theorem inner_finTwoCLM_left (a b c d : ℂ) (x y : E2) :
    ⟪finTwoCLM a b c d x, y⟫_ℂ =
      y 0 * conj (a * x 0 + b * x 1) + y 1 * conj (c * x 0 + d * x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private theorem nonneg_diag_finTwoCLM {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ finTwoCLM (a : ℂ) 0 0 (d : ℂ) := by
  rw [nonneg_iff_isPositive, isPositive_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [coe_coe, inner_finTwoCLM_left, inner_finTwoCLM_right, map_mul,
      Complex.conj_ofReal, zero_mul, add_zero, zero_add]; ring
  · rw [RCLike.nonneg_iff (K := ℂ), inner_finTwoCLM_left]
    have hterm (r : ℝ) (z : ℂ) : z * conj ((r : ℂ) * z) = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, mul_comm z, RCLike.conj_mul,
        ← RCLike.ofReal_pow]; push_cast; rfl
    have hsum : x 0 * conj ((a : ℂ) * x 0 + 0 * x 1) + x 1 * conj (0 * x 0 + (d : ℂ) * x 1) =
        ((a * ‖x 0‖ ^ 2 + d * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [zero_mul, add_zero, zero_add, hterm, ← Complex.ofReal_add]
    rw [hsum]; exact ⟨add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hd (sq_nonneg _)),
      Complex.ofReal_im (a * ‖x 0‖ ^ 2 + d * ‖x 1‖ ^ 2)⟩

private theorem norm_finTwoCLM_offdiag (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖finTwoCLM 0 (b : ℂ) (c : ℂ) 0‖ ≤ max b c := by
  set M := max b c; have hM : 0 ≤ M := le_trans hb (le_max_left b c)
  have hb2 : b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb (le_max_left b c) 2
  have hc2 : c ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hc (le_max_right b c) 2
  refine opNorm_le_bound _ hM fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖finTwoCLM 0 (b : ℂ) (c : ℂ) 0 x 0‖ ^ 2 +
    ‖finTwoCLM 0 (b : ℂ) (c : ℂ) 0 x 1‖ ^ 2 ≤ M ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
  simp only [finTwoCLM_apply_zero, finTwoCLM_apply_one, zero_mul, zero_add, add_zero,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- **Positive nontriviality and sharpness witness**: on `EuclideanSpace ℂ (Fin 2)`,
`K = diag(1, 2) ≥ 0`, `X = [[0, 1], [0, 0]]`, and `X' = [[0, 0], [1/2, 0]]` satisfy
`K.IsDeformedAdjoint X X'` with `X' ≠ X†`, equality in Krein's bound at `e₁`, strict inequality at
`e₀`, and `K.deformedOpSeminorm X = √(‖X‖ * ‖X'‖) < ‖X‖`. -/
theorem exists_isDeformedAdjoint_krein_sharp_finTwo :
    ∃ (K X X' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (ξ_eq ξ_lt : EuclideanSpace ℂ (Fin 2)),
      0 ≤ K ∧ K.IsDeformedAdjoint X X' ∧ X' ≠ X† ∧
        K.deformedNorm (X ξ_eq) = Real.sqrt (‖X‖ * ‖X'‖) * K.deformedNorm ξ_eq ∧
        K.deformedNorm (X ξ_lt) < Real.sqrt (‖X‖ * ‖X'‖) * K.deformedNorm ξ_lt ∧
        K.deformedOpSeminorm X = Real.sqrt (‖X‖ * ‖X'‖) ∧ K.deformedOpSeminorm X < ‖X‖ := by
  let K := finTwoCLM ((1 : ℝ) : ℂ) 0 0 ((2 : ℝ) : ℂ)
  let X := finTwoCLM 0 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) 0
  let X' := finTwoCLM 0 ((0 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ)) 0
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have hK : 0 ≤ K := nonneg_diag_finTwoCLM (by norm_num) (by norm_num)
  have hXadj : K.IsDeformedAdjoint X X' := fun ξ η ↦ by
    dsimp only [K, X, X']; rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero,
      finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one]
    simp only [Complex.ofReal_zero, map_mul, map_zero, zero_mul, add_zero, zero_add,
      Complex.conj_ofReal]; push_cast; ring
  have hne : X' ≠ X† := fun h ↦ by
    have hi := congrArg (fun T : E2 →L[ℂ] E2 ↦ ⟪T e₀, e₁⟫_ℂ) h
    rw [adjoint_inner_left] at hi; dsimp only [X, X'] at hi
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right] at hi
    simp only [e₀, e₁, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, Complex.ofReal_zero, map_zero,
      zero_mul, add_zero, zero_add, one_mul, mul_one, Complex.conj_ofReal] at hi; norm_num at hi
  have hnormX : ‖X‖ = 1 := le_antisymm
    ((norm_finTwoCLM_offdiag 1 0 zero_le_one le_rfl).trans_eq (by norm_num)) (by
      have hXe1 : ‖X e₁‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change Real.sqrt (‖X e₁ 0‖ ^ 2 + ‖X e₁ 1‖ ^ 2) = 1
        simp [X, e₁, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simpa [e₁, hXe1] using X.le_opNorm e₁)
  have hnormX' : ‖X'‖ = 1 / 2 := le_antisymm
    ((norm_finTwoCLM_offdiag 0 (1 / 2) le_rfl (by norm_num)).trans_eq (by norm_num)) (by
      have hX'e0 : ‖X' e₀‖ = 1 / 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change Real.sqrt (‖X' e₀ 0‖ ^ 2 + ‖X' e₀ 1‖ ^ 2) = 1 / 2
        simp [X', e₀, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simpa [e₀, hX'e0] using X'.le_opNorm e₀)
  have hdn_e1 : K.deformedNorm e₁ = Real.sqrt 2 := by
    simp [deformedNorm_def, K, e₁, inner_finTwoCLM_right]
  have heq : K.deformedNorm (X e₁) = Real.sqrt (‖X‖ * ‖X'‖) * K.deformedNorm e₁ := by
    have hdn_Xe1 : K.deformedNorm (X e₁) = 1 := by
      simp [deformedNorm_def, K, X, e₁, inner_finTwoCLM_right, finTwoCLM_apply_zero,
        finTwoCLM_apply_one]
    rw [hdn_Xe1, hdn_e1, hnormX, hnormX', one_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hlt : K.deformedNorm (X e₀) < Real.sqrt (‖X‖ * ‖X'‖) * K.deformedNorm e₀ := by
    have hdn_e0 : K.deformedNorm e₀ = 1 := by simp [deformedNorm_def, K, e₀, inner_finTwoCLM_right]
    have hdn_Xe0 : K.deformedNorm (X e₀) = 0 := by
      simp [deformedNorm_def, K, X, e₀, inner_finTwoCLM_right, finTwoCLM_apply_zero,
        finTwoCLM_apply_one]
    rw [hdn_Xe0, hdn_e0, hnormX, hnormX', mul_one, one_mul, Real.sqrt_pos]; norm_num
  have hsemi : K.deformedOpSeminorm X = Real.sqrt (‖X‖ * ‖X'‖) := by
    refine le_antisymm (deformedOpSeminorm_le_sqrt_norm_mul hK hXadj) ?_
    have h1 := deformedNorm_map_le_deformedOpSeminorm
      ⟨Real.sqrt (‖X‖ * ‖X'‖), Real.sqrt_nonneg _, deformedNorm_map_le hK hXadj⟩ e₁
    rw [heq] at h1; exact le_of_mul_le_mul_right h1 (by rw [hdn_e1]; positivity)
  have hlt_norm : K.deformedOpSeminorm X < ‖X‖ := by
    rw [hsemi, hnormX, hnormX', one_mul, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨K, X, X', e₁, e₀, hK, hXadj, hne, heq, hlt, hsemi, hlt_norm⟩

/-- **Sharpness witness (necessity of `IsDeformedAdjoint`)**: on `EuclideanSpace ℂ (Fin 2)`,
`K = diag(1, 0) ≥ 0` and `X = [[0, 1], [0, 0]]` admit no `K`-deformed adjoint `X'`, and
`K.deformedNorm e₁ = 0` while `K.deformedNorm (X e₁) = 1`. -/
theorem exists_not_isDeformedAdjoint_unbounded_finTwo :
    ∃ (K X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (ξ : EuclideanSpace ℂ (Fin 2)),
      0 ≤ K ∧ (¬ ∃ X' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        K.IsDeformedAdjoint X X') ∧ K.deformedNorm ξ = 0 ∧ K.deformedNorm (X ξ) = 1 := by
  let K := finTwoCLM ((1 : ℝ) : ℂ) 0 0 ((0 : ℝ) : ℂ); let X := finTwoCLM 0 1 0 0
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have hno : ¬ ∃ X', K.IsDeformedAdjoint X X' := by
    rintro ⟨X', hX'⟩; have h0 := hX' e₀ e₁
    have hKe1 : K e₁ = 0 := by
      ext i; fin_cases i <;> simp [K, e₁, finTwoCLM_apply_zero, finTwoCLM_apply_one]
    rw [hKe1, inner_zero_right] at h0
    simp [K, X, e₀, e₁, inner_finTwoCLM_right, finTwoCLM_apply_zero, finTwoCLM_apply_one] at h0
  exact ⟨K, X, e₁, nonneg_diag_finTwoCLM (by norm_num) le_rfl, hno,
    by simp [deformedNorm_def, K, e₁, inner_finTwoCLM_right], by
      simp [deformedNorm_def, K, X, e₁, inner_finTwoCLM_right, finTwoCLM_apply_zero,
        finTwoCLM_apply_one]⟩

/-- **Sharpness witness (necessity of `0 ≤ K`)**: on `EuclideanSpace ℂ (Fin 2)`, `K = diag(1, -1)`
satisfies `K.IsDeformedAdjoint X X'` for `X = [[0, 1], [0, 0]]` and `X' = [[0, 0], [-1, 0]]`, yet
`¬ (0 ≤ K)` and Krein's quadratic inequality fails at `e₁`. -/
theorem exists_not_nonneg_krein_fails_finTwo :
    ∃ (K X X' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (ξ : EuclideanSpace ℂ (Fin 2)),
      ¬ (0 ≤ K) ∧ K.IsDeformedAdjoint X X' ∧
        ‖X‖ * ‖X'‖ * RCLike.re ⟪ξ, K ξ⟫_ℂ < RCLike.re ⟪X ξ, K (X ξ)⟫_ℂ := by
  let K := finTwoCLM 1 0 0 (-1); let X := finTwoCLM 0 1 0 0; let X' := finTwoCLM 0 0 (-1) 0
  let e₁ : E2 := EuclideanSpace.single 1 1
  have hnot_nonneg : ¬ (0 ≤ K) := fun hK ↦ by
    have hre := re_deformedInner_self_nonneg hK e₁
    simp [K, e₁, inner_finTwoCLM_right] at hre; norm_num at hre
  have hXadj : K.IsDeformedAdjoint X X' := fun ξ η ↦ by
    dsimp only [K, X, X']; rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero,
      finTwoCLM_apply_one, finTwoCLM_apply_zero, finTwoCLM_apply_one]; simp
  have hre_Xe1 : RCLike.re ⟪X e₁, K (X e₁)⟫_ℂ = 1 := by
    simp [K, X, e₁, inner_finTwoCLM_right, finTwoCLM_apply_zero, finTwoCLM_apply_one]
  exact ⟨K, X, X', e₁, hnot_nonneg, hXadj, by
    rw [show RCLike.re ⟪e₁, K e₁⟫_ℂ = -1 by simp [K, e₁, inner_finTwoCLM_right], hre_Xe1]
    nlinarith [norm_nonneg X, norm_nonneg X']⟩

end Witnesses

end ContinuousLinearMap
