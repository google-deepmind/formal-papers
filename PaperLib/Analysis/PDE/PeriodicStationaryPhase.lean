module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Analysis.PDE.PeriodicAntiDivergence
public import PaperLib.Analysis.PDE.PeriodicHolder
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Periodic Stationary Phase Estimates for Anti-Divergence Operators

Scale-invariant derivative and Hölder interpolation estimates on `Torus d`, the iterated
oscillatory divergence-form integration-by-parts identity, and stationary phase $C^{0,\alpha}$
bounds for the periodic anti-divergence operators `antiDivGradC`, `antiDivGrad`, `antiDivMatC`,
and `antiDivMat`. All results are proved under standard Lean axioms.

## Main declarations

- **Scale-invariant interpolation**: `PeriodicPDE.exists_derivSeminorm_div_pow_le`,
  `PeriodicPDE.exists_holderSeminorm_div_pow_le`.
- **Oscillatory divergence-form identity**: `PeriodicPDE.oscExp_mul_eq_div_add_rem`.
- **Scalar anti-divergence stationary phase**:
  `PeriodicPDE.exists_stationary_phase_antiDivGradC_sharp`,
  `PeriodicPDE.exists_stationary_phase_antiDivGradC`,
  `PeriodicPDE.exists_stationary_phase_antiDivGrad_re_sharp`,
  `PeriodicPDE.exists_stationary_phase_antiDivGrad_re`,
  `PeriodicPDE.exists_stationary_phase_antiDivGrad_real`.
- **Matrix anti-divergence stationary phase on `Torus3`**:
  `PeriodicPDE.exists_stationary_phase_antiDivMatC_sharp`,
  `PeriodicPDE.exists_stationary_phase_antiDivMatC`,
  `PeriodicPDE.exists_stationary_phase_antiDivMat_re_sharp`,
  `PeriodicPDE.exists_stationary_phase_antiDivMat_re`,
  `PeriodicPDE.exists_stationary_phase_antiDivMat_entry_re`,
  `PeriodicPDE.exists_stationary_phase_antiDivMat_real`.

## References

* Tao Tao, Liqun Zhang, *On The Continuous Periodic Weak Solutions Of Boussinesq Equations*,
  arXiv:1511.03448 (2015) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Frobenius

namespace PeriodicPDE

/-! ## Section 1: Scale-Invariant Interpolation on `Torus d` -/

section ScaleInterpolation

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scale-invariant Landau–Kolmogorov derivative interpolation on `Torus d`:
for `m₁ ≤ m₂`, there is a constant `C > 0` independent of `R > 0` and `f` such that
`[f]_{m₁} / R^{m₁} ≤ C ([f]_{m₂} / R^{m₂} + ‖f‖_0)`. -/
theorem exists_derivSeminorm_div_pow_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ f : Torus d → F, IsPeriodicSmooth f →
      derivSeminorm m₁ f / R ^ m₁ ≤ C * (derivSeminorm m₂ f / R ^ m₂ + supNorm f) := by
  induction m₂ generalizing m₁ with
  | zero =>
    obtain rfl : m₁ = 0 := by omega
    refine ⟨1, one_pos, fun {R} _ f _ ↦ ?_⟩
    rw [pow_zero, div_one, one_mul, derivSeminorm_zero_eq_supNorm]
    linarith [supNorm_nonneg f]
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | hlt
    · refine ⟨1, one_pos, fun {R} _ f _ ↦ ?_⟩
      rw [one_mul]; linarith [supNorm_nonneg f]
    · cases n with
      | zero =>
        obtain rfl : m₁ = 0 := by omega
        refine ⟨1, one_pos, fun {R} hR f _ ↦ ?_⟩
        rw [pow_zero, div_one, one_mul, derivSeminorm_zero_eq_supNorm]
        have := derivSeminorm_nonneg 1 f
        linarith [div_nonneg this (pow_nonneg hR.le 1)]
      | succ k =>
        have htop : ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ f : Torus d → F, IsPeriodicSmooth f →
            derivSeminorm (k + 1) f / R ^ (k + 1) ≤
              C * (derivSeminorm (k + 2) f / R ^ (k + 2) + supNorm f) := by
          cases k with
          | zero =>
            refine ⟨2, by positivity, fun {R} hR f hf ↦ ?_⟩
            have hL := derivSeminorm_succ_le_landau (k := 0) (hf.contDiff 2) (inv_pos.mpr hR)
            rw [derivSeminorm_zero_eq_supNorm] at hL
            have hdiv := div_le_div_of_nonneg_right hL hR.le
            have h1 : (2 * supNorm f / R⁻¹ + derivSeminorm 2 f * R⁻¹) / R =
                2 * supNorm f + derivSeminorm 2 f / R ^ 2 := by
              field_simp [hR.ne']
            rw [h1] at hdiv
            rw [zero_add, pow_one]
            have := derivSeminorm_nonneg 2 f
            linarith [div_nonneg this (sq_nonneg R)]
          | succ k' =>
            obtain ⟨C₁, hC₁, hih⟩ := ih (m₁ := k' + 1) (by omega)
            set B : ℝ := 4 * C₁
            have hB : 0 < B := by positivity
            refine ⟨max 2 (4 * C₁ * B ^ (k' + 1)), by positivity, fun {R} hR f hf ↦ ?_⟩
            have hL := derivSeminorm_succ_le_landau (k := k' + 1) (hf.contDiff (k' + 3))
              (inv_pos.mpr hR)
            have hL' : derivSeminorm (k' + 2) f / R ^ (k' + 2) ≤
                2 * (derivSeminorm (k' + 1) f / R ^ (k' + 1)) +
                  derivSeminorm (k' + 3) f / R ^ (k' + 3) := by
              have hdiv := div_le_div_of_nonneg_right hL (pow_nonneg hR.le (k' + 2))
              have hr : (2 * derivSeminorm (k' + 1) f / R⁻¹ +
                    derivSeminorm (k' + 3) f * R⁻¹) / R ^ (k' + 2) =
                  2 * (derivSeminorm (k' + 1) f / R ^ (k' + 1)) +
                    derivSeminorm (k' + 3) f / R ^ (k' + 3) := by
                field_simp [hR.ne']; ring
              rwa [hr] at hdiv
            have hBR : 0 < B * R := mul_pos hB hR
            have hsub := hih hBR f hf
            have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 * B ^ (k' + 1) by positivity)
            have hlhs : 2 * B ^ (k' + 1) * (derivSeminorm (k' + 1) f / (B * R) ^ (k' + 1)) =
                2 * (derivSeminorm (k' + 1) f / R ^ (k' + 1)) := by
              rw [mul_pow B R]; field_simp [hB.ne', hR.ne']
            have hrhs : 2 * B ^ (k' + 1) *
                  (C₁ * (derivSeminorm (k' + 2) f / (B * R) ^ (k' + 2) + supNorm f)) =
                (1 / 2 : ℝ) * (derivSeminorm (k' + 2) f / R ^ (k' + 2)) +
                  2 * C₁ * B ^ (k' + 1) * supNorm f := by
              rw [mul_pow B R, pow_succ B (k' + 1)]
              have hB_eq : B = 4 * C₁ := rfl
              field_simp [hB.ne', hR.ne', hC₁.ne']
              rw [hB_eq]; ring
            rw [hlhs, hrhs] at hmul
            have h2 : derivSeminorm (k' + 2) f / R ^ (k' + 2) ≤
                2 * (derivSeminorm (k' + 3) f / R ^ (k' + 3)) +
                  4 * C₁ * B ^ (k' + 1) * supNorm f := by linarith
            have hd_nn : 0 ≤ derivSeminorm (k' + 3) f / R ^ (k' + 3) :=
              div_nonneg (derivSeminorm_nonneg _ f) (pow_nonneg hR.le _)
            have hs_nn : 0 ≤ supNorm f := supNorm_nonneg f
            calc derivSeminorm (k' + 2) f / R ^ (k' + 2)
                ≤ 2 * (derivSeminorm (k' + 3) f / R ^ (k' + 3)) +
                    4 * C₁ * B ^ (k' + 1) * supNorm f := h2
              _ ≤ max 2 (4 * C₁ * B ^ (k' + 1)) * (derivSeminorm (k' + 3) f / R ^ (k' + 3)) +
                    max 2 (4 * C₁ * B ^ (k' + 1)) * supNorm f :=
                  add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nn)
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)
              _ = max 2 (4 * C₁ * B ^ (k' + 1)) *
                    (derivSeminorm (k' + 3) f / R ^ (k' + 3) + supNorm f) := by ring
        by_cases heq : m₁ = k + 1
        · subst heq; exact htop
        · obtain ⟨C₁, hC₁, h1⟩ := ih (m₁ := m₁) (by omega)
          obtain ⟨C₂, hC₂, h2⟩ := htop
          refine ⟨C₁ * (C₂ + 1), by positivity, fun {R} hR f hf ↦ ?_⟩
          have hd_nn : 0 ≤ derivSeminorm (k + 2) f / R ^ (k + 2) :=
            div_nonneg (derivSeminorm_nonneg _ f) (pow_nonneg hR.le _)
          have hstep1 := h1 hR f hf
          have hstep2 := h2 hR f hf
          nlinarith

/-- Weighted derivative and Hölder seminorm interpolation for intermediate orders `1 ≤ j ≤ m`
and frequency scale `R ≥ 1`. -/
theorem exists_holderSeminorm_div_pow_le {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ f : Torus d → F, IsPeriodicSmooth f →
      derivSeminorm (j - 1) f / R ^ ((j : ℝ) - α) + holderSeminorm (j - 1) α f / R ^ j ≤
        C * (supNorm f / R ^ (1 - α) + derivSeminorm m f / R ^ ((m : ℝ) - α)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_derivSeminorm_div_pow_le (d := d) (F := F)
    (m₁ := j - 1) (m₂ := m) (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := exists_derivSeminorm_div_pow_le (d := d) (F := F)
    (m₁ := j) (m₂ := m) hjm
  refine ⟨3 * C₁ + C₂, by positivity, fun {R} hR f hf ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR
  have hR_1a_pos : 0 < R ^ (1 - α) := Real.rpow_pos_of_pos hR_pos (1 - α)
  have hj_eq : ((j - 1 : ℕ) : ℝ) + (1 - α) = (j : ℝ) - α := by
    rw [Nat.cast_sub hj1, Nat.cast_one]; ring
  have hpow_split : R ^ ((j : ℝ) - α) = R ^ (j - 1) * R ^ (1 - α) := by
    rw [← hj_eq, Real.rpow_add hR_pos, Real.rpow_natCast]
  have hpow_m_le : R ^ ((m : ℝ) - α) ≤ R ^ m * R ^ (1 - α) := by
    rw [← Real.rpow_natCast R m, ← Real.rpow_add hR_pos]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hdiv_mono : (derivSeminorm m f / R ^ m + supNorm f) / R ^ (1 - α) ≤
      supNorm f / R ^ (1 - α) + derivSeminorm m f / R ^ ((m : ℝ) - α) := by
    rw [add_div, div_div, add_comm]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (derivSeminorm_nonneg m f)
      (Real.rpow_pos_of_pos hR_pos _) hpow_m_le)
  have hterm1 : derivSeminorm (j - 1) f / R ^ ((j : ℝ) - α) ≤
      C₁ * (supNorm f / R ^ (1 - α) + derivSeminorm m f / R ^ ((m : ℝ) - α)) := by
    rw [hpow_split, ← div_div]
    exact (div_le_div_of_nonneg_right (h1 hR_pos f hf) hR_1a_pos.le).trans
      ((by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_mono hC₁.le))
  have hterm2 : holderSeminorm (j - 1) α f / R ^ j ≤
      (2 * C₁ + C₂) * (supNorm f / R ^ (1 - α) + derivSeminorm m f / R ^ ((m : ℝ) - α)) := by
    have hsucc : j - 1 + 1 = j := by omega
    have hcdj : ContDiff ℝ ((j - 1 : ℕ) + 1 : WithTop ℕ∞) (lift f) := by
      have hcast : ((j - 1 : ℕ) + 1 : WithTop ℕ∞) = (j : ℕ) := by
        rw [← hsucc]; norm_cast
      rw [hcast]; exact hf.contDiff j
    have heps := holderSeminorm_le_eps (m := j - 1) hα0.le hα1.le hcdj (inv_pos.mpr hR_pos)
    rw [hsucc] at heps
    have hinv1 : (R⁻¹) ^ (-α) = R ^ α := by
      rw [Real.inv_rpow hR_pos.le, Real.rpow_neg hR_pos.le, inv_inv]
    have hinv2 : (R⁻¹) ^ (1 - α) = (R ^ (1 - α))⁻¹ := Real.inv_rpow hR_pos.le (1 - α)
    rw [hinv1, hinv2] at heps
    have hdiv := div_le_div_of_nonneg_right heps (pow_nonneg hR_pos.le j)
    have hrewrite1 : 2 * R ^ α * derivSeminorm (j - 1) f / R ^ j =
        2 * (derivSeminorm (j - 1) f / R ^ ((j : ℝ) - α)) := by
      have hRj : R ^ j = R ^ ((j : ℝ) - α) * R ^ α := by
        rw [← Real.rpow_natCast R j, ← Real.rpow_add hR_pos]; congr 1; ring
      have hpa : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR_pos α).ne'
      have hpja : R ^ ((j : ℝ) - α) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
      rw [hRj]; field_simp [hpa, hpja]
    have hrewrite2 : (R ^ (1 - α))⁻¹ * derivSeminorm j f / R ^ j =
        (derivSeminorm j f / R ^ j) / R ^ (1 - α) := by
      field_simp [hR_1a_pos.ne', (pow_pos hR_pos j).ne']
    rw [add_div, hrewrite1, hrewrite2] at hdiv
    have hpart2 : (derivSeminorm j f / R ^ j) / R ^ (1 - α) ≤
        C₂ * (supNorm f / R ^ (1 - α) + derivSeminorm m f / R ^ ((m : ℝ) - α)) :=
      (div_le_div_of_nonneg_right (h2 hR_pos f hf) hR_1a_pos.le).trans
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_mono hC₂.le)
    linarith
  linarith

end ScaleInterpolation

/-! ## Section 2: Oscillatory Divergence-Form Integration by Parts -/

section OscillatoryDivIBP

variable {d : ℕ}

private def unitDir (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ‖freqVec k‖⁻¹ • freqVec k

private lemma norm_unitDir {k : Fin d → ℤ} (hk : k ≠ 0) : ‖unitDir k‖ = 1 := by
  simp [unitDir, norm_smul, inv_mul_cancel₀ (norm_freqVec_pos hk).ne']

private lemma norm_unitDir_apply_le {k : Fin d → ℤ} (hk : k ≠ 0) (j : Fin d) :
    ‖((unitDir k).ofLp j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (unitDir k) j).trans_eq (norm_unitDir hk)

private lemma inner_freq_unitDir {k : Fin d → ℤ} (hk : k ≠ 0) (lam : ℕ) :
    ∑ j : Fin d, ((unitDir k).ofLp j : ℂ) * (((lam : ℤ) * k j : ℤ) : ℂ) =
      (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ) := by
  have hk_pos : 0 < ‖freqVec k‖ := norm_freqVec_pos hk
  have hreal : ∑ j : Fin d, (unitDir k).ofLp j * ((lam : ℝ) * (k j : ℝ)) =
      (lam : ℝ) * ‖freqVec k‖ := by
    have hsq : ∑ j : Fin d, (k j : ℝ) ^ 2 = ‖freqVec k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [freqVec_apply, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ j : Fin d, (unitDir k).ofLp j * ((lam : ℝ) * (k j : ℝ)) =
        (lam : ℝ) * ‖freqVec k‖⁻¹ * (k j : ℝ) ^ 2 := fun j ↦ by
      simp only [unitDir, PiLp.smul_apply, smul_eq_mul, freqVec_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum, hsq]; field_simp [hk_pos.ne']
  rw [← hreal, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl

private def dirDeriv (v : EuclideanSpace ℝ (Fin d)) (c : Torus d → ℂ) (x : Torus d) : ℂ :=
  ∑ j : Fin d, (v.ofLp j : ℂ) * pDeriv j c x

private lemma isPeriodicSmooth_dirDeriv (v : EuclideanSpace ℝ (Fin d)) {c : Torus d → ℂ}
    (hc : IsPeriodicSmooth c) : IsPeriodicSmooth (dirDeriv v c) := by
  rw [isPeriodicSmooth_iff, show lift (dirDeriv v c) =
      fun x ↦ ∑ j : Fin d, (v.ofLp j : ℂ) * lift (pDeriv j c) x by
    ext x; simp [lift_apply, dirDeriv]]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((isPeriodicSmooth_iff _).mp (hc.pDeriv j))

private lemma isPeriodicSmooth_dirDeriv_iterate (v : EuclideanSpace ℝ (Fin d)) (r : ℕ)
    {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) : IsPeriodicSmooth ((dirDeriv v)^[r] c) := by
  induction r generalizing c with
  | zero => simpa using hc
  | succ r ih => rw [Function.iterate_succ_apply]; exact ih (isPeriodicSmooth_dirDeriv v hc)

private lemma lift_dirDeriv (v : EuclideanSpace ℝ (Fin d)) (c : Torus d → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : lift (dirDeriv v c) x = fderiv ℝ (lift c) x v := by
  simp only [lift_apply, dirDeriv]
  conv_rhs => rw [show v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := congrFun (lift_pDeriv j c) x; rw [lift_apply] at h1
  rw [map_smul, Complex.real_smul, h1]

private lemma lift_dirDeriv_iterate (v : EuclideanSpace ℝ (Fin d)) (r : ℕ) {c : Torus d → ℂ}
    (hc : IsPeriodicSmooth c) (x : EuclideanSpace ℝ (Fin d)) :
    lift ((dirDeriv v)^[r] c) x = iteratedFDeriv ℝ r (lift c) x (fun _ ↦ v) := by
  induction r generalizing c with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih (isPeriodicSmooth_dirDeriv v hc),
      show lift (dirDeriv v c) = (ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ (lift c) from
        funext fun y ↦ lift_dirDeriv v c y,
      (ContinuousLinearMap.apply ℝ ℂ v).iteratedFDeriv_comp_left
        (((hc.contDiff (r + 1)).fderiv_right (m := (r : ℕ)) (by norm_cast)).contDiffAt) le_rfl,
      iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]; rfl

private lemma supNorm_dirDeriv_iterate_le {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (r : ℕ)
    {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) :
    supNorm ((dirDeriv v)^[r] c) ≤ derivSeminorm r c := by
  refine (supNorm_le_iff (isPeriodicSmooth_dirDeriv_iterate v r hc).continuous).mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := surjective_toTorus d x
  have hl := lift_dirDeriv_iterate v r hc y; rw [lift_apply] at hl; rw [hl]
  exact ((iteratedFDeriv ℝ r (lift c) y).le_opNorm _).trans
    (by simpa [hv] using norm_iteratedFDeriv_le_derivSeminorm (hc.contDiff r) y)

private lemma holderSeminorm_dirDeriv_iterate_le {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (r : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) :
    holderSeminorm 0 α ((dirDeriv v)^[r] c) ≤ holderSeminorm r α c := by
  have hnn := holderSeminorm_nonneg r α c
  refine (holderSeminorm_le_of_holderWith (C := (holderSeminorm r α c).toNNReal) ?_).trans_eq
    (Real.coe_toNNReal _ hnn)
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hα0,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0, ← ENNReal.ofReal_mul hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : ∀ z, iteratedFDeriv ℝ 0 (lift ((dirDeriv v)^[r] c)) z =
      (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (iteratedFDeriv ℝ r (lift c) z (fun _ ↦ v)) := fun z ↦ by
    ext w
    simp only [iteratedFDeriv_zero_apply, continuousMultilinearCurryFin0_symm_apply]
    exact lift_dirDeriv_iterate v r hc z
  rw [h0 x, h0 y, ← map_sub,
    (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℂ).symm.norm_map,
    ← sub_apply]
  have hw := holderWith_iteratedFDeriv (m := r) hα0 hα1 (hc.contDiff (r + 1)) x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hα0,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0, ← ENNReal.ofReal_mul hnn] at hw
  have hnd := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw
  exact ((iteratedFDeriv ℝ r (lift c) x - iteratedFDeriv ℝ r (lift c) y).le_opNorm _).trans
    (by simpa [hv] using hnd)

private lemma holderNorm_mul_oscExp_le {k : Fin d → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {g : Torus d → ℂ} (hg : IsPeriodicSmooth g) :
    holderNorm 0 α (fun x ↦ g x * oscExp (fun j ↦ (lam : ℤ) * k j) x) ≤
      3 * ((lam : ℝ) * ‖freqVec k‖) ^ α * supNorm g + holderSeminorm 0 α g := by
  let n : Fin d → ℤ := fun j ↦ (lam : ℤ) * k j
  set R : ℝ := (lam : ℝ) * ‖freqVec k‖
  have hlam_ge : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hR_ge : 1 ≤ R := one_le_mul_of_one_le_of_one_le hlam_ge (one_le_norm_freqVec hk)
  have hfreq : ‖freqVec n‖ = R := by
    rw [show freqVec n = (lam : ℝ) • freqVec k by ext i; simp [n, freqVec_apply],
      norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsup_osc : supNorm (oscExp n) ≤ 1 :=
    (supNorm_le_iff (isPeriodicSmooth_oscExp n).continuous).mpr fun x ↦ (norm_oscExp n x).le
  have hhs_osc : holderSeminorm 0 α (oscExp n) ≤ 2 * R ^ α := by
    have h := holderSeminorm_oscExp_le n 0 hα0 hα1
    rw [pow_zero, mul_one, pow_one, hfreq] at h
    have h2 : (2 : ℝ) ^ (1 - α) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hsup_mul : supNorm (fun x ↦ g x * oscExp n x) ≤ supNorm g :=
    (supNorm_le_iff (hg.continuous.mul (isPeriodicSmooth_oscExp n).continuous)).mpr fun x ↦ by
      change ‖g x * oscExp n x‖ ≤ supNorm g
      rw [norm_mul, norm_oscExp, mul_one]; exact norm_le_supNorm hg.continuous x
  have hhs_mul : holderSeminorm 0 α (fun x ↦ g x * oscExp n x) ≤
      holderSeminorm 0 α g + 2 * R ^ α * supNorm g := by
    have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by simp
    have hbi := holderSeminorm_zero_bilin_le (ContinuousLinearMap.mul ℝ ℂ) hα0 hα1
      (hg.contDiff 1) ((isPeriodicSmooth_oscExp n).contDiff 1)
    have h1 : holderSeminorm 0 α (fun x ↦ g x * oscExp n x) ≤
        1 * (holderSeminorm 0 α g * supNorm (oscExp n) +
          supNorm g * holderSeminorm 0 α (oscExp n)) :=
      hbi.trans (mul_le_mul_of_nonneg_right hB (by
        have := holderSeminorm_nonneg 0 α g; have := supNorm_nonneg (oscExp n)
        have := supNorm_nonneg g; have := holderSeminorm_nonneg 0 α (oscExp n); positivity))
    rw [one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hsup_osc (holderSeminorm_nonneg 0 α g)
    have h3 := mul_le_mul_of_nonneg_left hhs_osc (supNorm_nonneg g)
    linarith
  have h1_le_Ra : 1 ≤ R ^ α := Real.one_le_rpow hR_ge hα0
  have hsup_le : supNorm g ≤ R ^ α * supNorm g := by nlinarith [supNorm_nonneg g]
  rw [holderNorm_def, cmNorm_def, Finset.sum_range_one, derivSeminorm_zero_eq_supNorm]; linarith

private lemma oscExp_mul_step {k : Fin d → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) (x : Torus d) :
    let n : Fin d → ℤ := fun j ↦ (lam : ℤ) * k j
    let η : ℂ := (Complex.I * (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ))⁻¹
    c x * oscExp n x =
      η * ∑ j : Fin d, pDeriv j (fun y ↦ ((unitDir k).ofLp j : ℂ) * c y * oscExp n y) x -
      η * dirDeriv (unitDir k) c x * oscExp n x := by
  intro n η
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam
  have hR_pos : (0 : ℝ) < (lam : ℝ) * ‖freqVec k‖ := mul_pos hlam_pos (norm_freqVec_pos hk)
  have hden : Complex.I * (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hterm : ∀ j : Fin d,
      pDeriv j (fun y ↦ ((unitDir k).ofLp j : ℂ) * c y * oscExp n y) x =
        ((unitDir k).ofLp j : ℂ) * pDeriv j c x * oscExp n x +
        Complex.I * (((unitDir k).ofLp j : ℂ) * (n j : ℂ)) * (c x * oscExp n x) := fun j ↦ by
    have hf1 : Differentiable ℝ (lift (fun y ↦ ((unitDir k).ofLp j : ℂ) * c y)) :=
      ((IsPeriodicSmooth.const ((unitDir k).ofLp j : ℂ)).mul hc).differentiable
    have hpd1 : pDeriv j (fun y ↦ ((unitDir k).ofLp j : ℂ) * c y) x =
        ((unitDir k).ofLp j : ℂ) * pDeriv j c x := by
      have hfun : (fun y ↦ ((unitDir k).ofLp j : ℂ) * c y) = ((unitDir k).ofLp j : ℂ) • c := rfl
      rw [hfun, congrFun (pDeriv_smul j ((unitDir k).ofLp j : ℂ) hc.differentiable) x]; rfl
    rw [pDeriv_mul j hf1 (isPeriodicSmooth_oscExp n).differentiable x, hpd1, pDeriv_oscExp]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [inner_freq_unitDir hk lam]
  change c x * oscExp n x = η * (dirDeriv (unitDir k) c x * oscExp n x +
    Complex.I * (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ) * (c x * oscExp n x)) -
    η * dirDeriv (unitDir k) c x * oscExp n x
  rw [mul_add, show η * (Complex.I * (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ) * (c x * oscExp n x)) =
      (η * (Complex.I * (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ))) * (c x * oscExp n x) by ring,
    inv_mul_cancel₀ hden, one_mul]; ring

/-- **`m`-step oscillatory divergence-form integration-by-parts identity** on `Torus d`:
for any nonzero integer frequency `k`, `1 ≤ lam`, and smooth complex amplitude `c`,
`c * oscExp (lam * k)` decomposes into a spatial divergence of order-`≤ m - 1` amplitudes
scaled by `(lam * ‖k‖)^{-(r+1)}` plus an order-`m` remainder scaled by `(lam * ‖k‖)^{-m}`. -/
theorem oscExp_mul_eq_div_add_rem {k : Fin d → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    (m : ℕ) {c : Torus d → ℂ} (hc : IsPeriodicSmooth c) :
    let n : Fin d → ℤ := fun j ↦ (lam : ℤ) * k j
    let η : ℂ := (Complex.I * (((lam : ℝ) * ‖freqVec k‖ : ℝ) : ℂ))⁻¹
    let v : EuclideanSpace ℝ (Fin d) := ‖freqVec k‖⁻¹ • freqVec k
    (fun x ↦ c x * oscExp n x) =
      (fun x ↦ ∑ j : Fin d, pDeriv j (fun y ↦
        (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) * (v.ofLp j : ℂ) *
          (fun g z ↦ ∑ a : Fin d, (v.ofLp a : ℂ) * pDeriv a g z)^[r] c y) * oscExp n y) x) +
      (fun x ↦ (-η) ^ m *
        ((fun g z ↦ ∑ a : Fin d, (v.ofLp a : ℂ) * pDeriv a g z)^[m] c x) * oscExp n x) := by
  intro n η v
  change (fun x ↦ c x * oscExp n x) =
    (fun x ↦ ∑ j : Fin d, pDeriv j (fun y ↦
      (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) *
        (dirDeriv (unitDir k))^[r] c y) * oscExp n y) x) +
    (fun x ↦ (-η) ^ m * ((dirDeriv (unitDir k))^[m] c x) * oscExp n x)
  induction m with
  | zero =>
    ext x
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, Pi.add_apply, pow_zero, one_mul,
      Function.iterate_zero_apply]
    have h0 : ∀ j : Fin d, pDeriv j (fun _ : Torus d ↦ (0 : ℂ)) x = 0 := fun j ↦ by
      rw [pDeriv_const]; rfl
    simp only [h0, Finset.sum_const_zero, zero_add]
  | succ m ih =>
    ext x
    have ihx := congrFun ih x
    simp only [Pi.add_apply] at ihx ⊢
    rw [ihx]
    have hcm := isPeriodicSmooth_dirDeriv_iterate (unitDir k) m hc
    have hstep := oscExp_mul_step hk hlam hcm x
    dsimp only at hstep
    have hrem_eq : (-η) ^ m * ((dirDeriv (unitDir k))^[m] c x) * oscExp n x =
        (-1 : ℂ) ^ m * η ^ (m + 1) * ∑ j : Fin d,
          pDeriv j (fun y ↦ ((unitDir k).ofLp j : ℂ) *
            ((dirDeriv (unitDir k))^[m] c y) * oscExp n y) x +
        (-η) ^ (m + 1) * ((dirDeriv (unitDir k))^[m + 1] c x) * oscExp n x := by
      rw [mul_assoc, hstep, Function.iterate_succ_apply']
      have h1 : (-η) ^ m = (-1 : ℂ) ^ m * η ^ m := by rw [neg_eq_neg_one_mul, mul_pow]
      have h2 : (-η) ^ (m + 1) = -((-η) ^ m * η) := by rw [pow_succ]; ring
      rw [h2, h1]; ring
    rw [hrem_eq, ← add_assoc]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm_sum : IsPeriodicSmooth (fun y ↦
        (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) *
          (dirDeriv (unitDir k))^[r] c y) * oscExp n y) := by
      have h1 : IsPeriodicSmooth (fun y ↦ ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) *
          ((unitDir k).ofLp j : ℂ) * (dirDeriv (unitDir k))^[r] c y) := by
        rw [isPeriodicSmooth_iff, show lift (fun y ↦ ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r *
            η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) * (dirDeriv (unitDir k))^[r] c y) =
            fun y ↦ ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) *
              ((unitDir k).ofLp j : ℂ) * lift ((dirDeriv (unitDir k))^[r] c) y by
          ext y; simp [lift_apply]]
        exact ContDiff.sum fun r _ ↦ contDiff_const.mul
          ((isPeriodicSmooth_iff _).mp (isPeriodicSmooth_dirDeriv_iterate (unitDir k) r hc))
      exact h1.mul (isPeriodicSmooth_oscExp n)
    have hsm_last : IsPeriodicSmooth (fun y ↦
        ((unitDir k).ofLp j : ℂ) * (dirDeriv (unitDir k))^[m] c y * oscExp n y) :=
      ((IsPeriodicSmooth.const _).mul hcm).mul (isPeriodicSmooth_oscExp n)
    have hadd_f : (fun y ↦ (∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r * η ^ (r + 1) *
          ((unitDir k).ofLp j : ℂ) * (dirDeriv (unitDir k))^[r] c y) * oscExp n y) =
        (fun y ↦ (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) *
          (dirDeriv (unitDir k))^[r] c y) * oscExp n y) +
        (((-1 : ℂ) ^ m * η ^ (m + 1)) • (fun y ↦ ((unitDir k).ofLp j : ℂ) *
          (dirDeriv (unitDir k))^[m] c y * oscExp n y)) := by
      ext y
      simp only [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]; ring
    rw [hadd_f, pDeriv_add j hsm_sum.differentiable (hsm_last.smul _).differentiable,
      pDeriv_smul j _ hsm_last.differentiable]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Core Hölder norm bounds for the divergence-flux terms and remainder in
`oscExp_mul_eq_div_add_rem`. -/
private lemma exists_ibp_flux_and_rem_bounds (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin d → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus d → ℂ), IsPeriodicSmooth c →
        let n : Fin d → ℤ := fun j ↦ (lam : ℤ) * k j
        let R : ℝ := (lam : ℝ) * ‖freqVec k‖
        let η : ℂ := (Complex.I * (R : ℂ))⁻¹
        let F : Torus d → Fin d → ℂ := fun y j ↦
          (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) *
            (dirDeriv (unitDir k))^[r] c y) * oscExp n y
        let rem : Torus d → ℂ := fun y ↦ (-η) ^ m * (dirDeriv (unitDir k))^[m] c y * oscExp n y
        (∀ j : Fin d, holderNorm 0 α (fun y ↦ F y j) ≤
          C * (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α))) ∧
        holderNorm 0 α rem ≤
          3 * (derivSeminorm m c / R ^ ((m : ℝ) - α) + holderSeminorm m α c / R ^ m) := by
  have hflux_r : ∀ r ∈ Finset.range m, ∃ Cr > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ c : Torus d → ℂ,
      IsPeriodicSmooth c →
        derivSeminorm r c / R ^ ((r + 1 : ℕ) - α) + holderSeminorm r α c / R ^ (r + 1) ≤
          Cr * (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) := fun r hr ↦ by
    have hrm : r + 1 ≤ m := Finset.mem_range.mp hr
    obtain ⟨Cr, hCr, h⟩ := exists_holderSeminorm_div_pow_le (d := d) (F := ℂ)
      (j := r + 1) (m := m) (by omega) hrm hα0 hα1
    exact ⟨Cr, hCr, fun {R} hR c hc ↦ by simpa [Nat.add_sub_cancel] using h hR c hc⟩
  choose Cr hCr_pos hCr_bd using hflux_r
  let Csum : ℝ := ∑ r ∈ (Finset.range m).attach, 3 * Cr r.val r.property
  refine ⟨Csum + 1, by
    have hnn : 0 ≤ Csum := Finset.sum_nonneg fun r _ ↦ by linarith [hCr_pos r.val r.property]
    linarith, fun k hk lam hlam c hc ↦ ?_⟩
  intro n R η F rem
  have hlam_ge : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hR_ge : 1 ≤ R := one_le_mul_of_one_le_of_one_le hlam_ge (one_le_norm_freqVec hk)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge
  have hη_norm : ‖η‖ = R⁻¹ := by
    simp [η, norm_inv, Complex.norm_I, Real.norm_of_nonneg hR_pos.le]
  have hv_norm : ‖unitDir k‖ = 1 := norm_unitDir hk
  constructor
  · intro j
    have hF_eq : (fun y ↦ F y j) = ∑ r ∈ Finset.range m,
        (((-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ)) •
          fun y ↦ (dirDeriv (unitDir k))^[r] c y * oscExp n y) := by
      ext y; simp only [F, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hF_eq]
    have hcd : ∀ r ∈ Finset.range m, ContDiff ℝ 1 (lift
        (((-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ)) •
          fun y ↦ (dirDeriv (unitDir k))^[r] c y * oscExp n y)) := fun r _ ↦
      (((isPeriodicSmooth_dirDeriv_iterate (unitDir k) r hc).mul
        (isPeriodicSmooth_oscExp n)).smul _).contDiff 1
    refine (holderNorm_sum_le (Finset.range m) 0 hα0.le hα1.le _ hcd).trans ?_
    have hterm_le : ∀ r (hr : r ∈ Finset.range m),
        holderNorm 0 α (((-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ)) •
          fun y ↦ (dirDeriv (unitDir k))^[r] c y * oscExp n y) ≤
          3 * Cr r hr * (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) := by
      intro r hr
      have hg := isPeriodicSmooth_dirDeriv_iterate (unitDir k) r hc
      have hcd_r : ContDiff ℝ 1
          (lift (fun y ↦ (dirDeriv (unitDir k))^[r] c y * oscExp n y)) :=
        (hg.mul (isPeriodicSmooth_oscExp n)).contDiff 1
      rw [holderNorm_smul hα0.le hα1.le _ hcd_r]
      have hcoef : ‖(-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ)‖ ≤ (R ^ (r + 1))⁻¹ := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          hη_norm, inv_pow]
        exact mul_le_of_le_one_right (by positivity) (norm_unitDir_apply_le hk j)
      have hprod := (holderNorm_mul_oscExp_le hk hlam hα0.le hα1.le hg).trans
        (add_le_add (mul_le_mul_of_nonneg_left (supNorm_dirDeriv_iterate_le hv_norm r hc)
          (by positivity)) (holderSeminorm_dirDeriv_iterate_le hv_norm r hα0.le hα1.le hc))
      have hstep : ‖(-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ)‖ *
            holderNorm 0 α (fun y ↦ (dirDeriv (unitDir k))^[r] c y * oscExp n y) ≤
          (R ^ (r + 1))⁻¹ * (3 * R ^ α * derivSeminorm r c + holderSeminorm r α c) :=
        mul_le_mul hcoef hprod (holderNorm_nonneg 0 α _) (by positivity)
      have hrew : (R ^ (r + 1))⁻¹ * (3 * R ^ α * derivSeminorm r c + holderSeminorm r α c) =
          3 * (derivSeminorm r c / R ^ (((r + 1 : ℕ) : ℝ) - α)) +
            holderSeminorm r α c / R ^ (r + 1) := by
        rw [mul_add, ← Real.rpow_natCast R (r + 1), Real.rpow_sub hR_pos,
          Real.rpow_natCast R (r + 1)]
        have h1 : R ^ (r + 1) ≠ 0 := (pow_pos hR_pos (r + 1)).ne'
        have h2 : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR_pos α).ne'
        field_simp [h1, h2]
      have hbound := hCr_bd r hr hR_ge c hc
      have hhs_nn : 0 ≤ holderSeminorm r α c / R ^ (r + 1) :=
        div_nonneg (holderSeminorm_nonneg r α c) (pow_nonneg hR_pos.le _)
      linarith
    have hsum_le : ∑ r ∈ Finset.range m,
        holderNorm 0 α (((-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ)) •
          fun y ↦ (dirDeriv (unitDir k))^[r] c y * oscExp n y) ≤
        Csum * (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) := by
      rw [← Finset.sum_attach (Finset.range m), Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ hterm_le r.val r.property
    have hbase_nn : 0 ≤ supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α) :=
      add_nonneg (div_nonneg (supNorm_nonneg c) (Real.rpow_pos_of_pos hR_pos _).le)
        (div_nonneg (derivSeminorm_nonneg m c) (Real.rpow_pos_of_pos hR_pos _).le)
    linarith
  · have hcm := isPeriodicSmooth_dirDeriv_iterate (unitDir k) m hc
    have hrem_eq : rem = ((-η) ^ m) • fun y ↦ (dirDeriv (unitDir k))^[m] c y * oscExp n y := by
      ext y; simp only [rem, Pi.smul_apply, smul_eq_mul]; ring
    have hcd_m : ContDiff ℝ 1
        (lift (fun y ↦ (dirDeriv (unitDir k))^[m] c y * oscExp n y)) :=
      (hcm.mul (isPeriodicSmooth_oscExp n)).contDiff 1
    rw [hrem_eq, holderNorm_smul hα0.le hα1.le _ hcd_m,
      norm_pow, norm_neg, hη_norm, inv_pow]
    have hprod := (holderNorm_mul_oscExp_le hk hlam hα0.le hα1.le hcm).trans
      (add_le_add (mul_le_mul_of_nonneg_left (supNorm_dirDeriv_iterate_le hv_norm m hc)
        (by positivity)) (holderSeminorm_dirDeriv_iterate_le hv_norm m hα0.le hα1.le hc))
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    have hrew : (R ^ m)⁻¹ * (3 * R ^ α * derivSeminorm m c + holderSeminorm m α c) =
        3 * (derivSeminorm m c / R ^ ((m : ℝ) - α)) + holderSeminorm m α c / R ^ m := by
      rw [mul_add, Real.rpow_sub hR_pos, Real.rpow_natCast R m]
      have h1 : R ^ m ≠ 0 := (pow_pos hR_pos m).ne'
      have h2 : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR_pos α).ne'
      field_simp [h1, h2]
    rw [hrew]
    have hhs_nn : 0 ≤ holderSeminorm m α c / R ^ m :=
      div_nonneg (holderSeminorm_nonneg m α c) (pow_nonneg hR_pos.le m)
    linarith

private lemma stationary_rhs_mono {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα1 : α < 1)
    {k : Fin d → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : Torus d → F) :
    supNorm c / ((lam : ℝ) * ‖freqVec k‖) ^ (1 - α) +
      derivSeminorm m c / ((lam : ℝ) * ‖freqVec k‖) ^ ((m : ℝ) - α) +
      holderSeminorm m α c / ((lam : ℝ) * ‖freqVec k‖) ^ m ≤
    supNorm c / (lam : ℝ) ^ (1 - α) +
      derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
      holderSeminorm m α c / (lam : ℝ) ^ m := by
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam
  have hR_ge : (lam : ℝ) ≤ (lam : ℝ) * ‖freqVec k‖ :=
    le_mul_of_one_le_right hlam_pos.le (one_le_norm_freqVec hk)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact add_le_add
    (add_le_add
      (div_le_div_of_nonneg_left (supNorm_nonneg c) (Real.rpow_pos_of_pos hlam_pos _)
        (Real.rpow_le_rpow hlam_pos.le hR_ge (by linarith)))
      (div_le_div_of_nonneg_left (derivSeminorm_nonneg m c) (Real.rpow_pos_of_pos hlam_pos _)
        (Real.rpow_le_rpow hlam_pos.le hR_ge (by linarith))))
    (div_le_div_of_nonneg_left (holderSeminorm_nonneg m α c) (pow_pos hlam_pos m)
      (pow_le_pow_left₀ hlam_pos.le hR_ge m))

private lemma ofReal_comp_seminorm_bounds (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {a : Torus d → ℝ} (ha : IsPeriodicSmooth a) :
    supNorm (Complex.ofRealCLM ∘ a) ≤ supNorm a ∧
    derivSeminorm m (Complex.ofRealCLM ∘ a) ≤ derivSeminorm m a ∧
    holderSeminorm m α (Complex.ofRealCLM ∘ a) ≤ holderSeminorm m α a := by
  have haC : IsPeriodicSmooth (Complex.ofRealCLM ∘ a) := ha.comp_smooth Complex.ofRealCLM.contDiff
  have hof : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    simp [Complex.norm_real]
  have hlift : lift (Complex.ofRealCLM ∘ a) = Complex.ofRealCLM ∘ lift a := by
    ext x; simp [lift_apply]
  refine ⟨?_, ?_, ?_⟩
  · exact (supNorm_le_iff haC.continuous).mpr fun x ↦ by
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact norm_le_supNorm ha.continuous x
  · exact (derivSeminorm_le_iff (haC.contDiff m)).mpr fun x ↦ by
      rw [hlift]
      exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left ((ha.contDiff m).contDiffAt)
        le_rfl).trans ((mul_le_mul_of_nonneg_right hof (norm_nonneg _)).trans
        (by rw [one_mul]; exact norm_iteratedFDeriv_le_derivSeminorm (ha.contDiff m) x))
  · have hnn := holderSeminorm_nonneg m α a
    refine (holderSeminorm_le_of_holderWith (C := (holderSeminorm m α a).toNNReal) ?_).trans_eq
      (Real.coe_toNNReal _ hnn)
    have hcomp : iteratedFDeriv ℝ m (lift (Complex.ofRealCLM ∘ a)) =
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ ℂ Complex.ofRealCLM) ∘
          iteratedFDeriv ℝ m (lift a) := funext fun x ↦ by
      rw [hlift]
      exact Complex.ofRealCLM.iteratedFDeriv_comp_left ((ha.contDiff m).contDiffAt) le_rfl
    rw [hcomp]
    let Φ := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ ℂ Complex.ofRealCLM
    have hΦ : ‖Φ‖₊ ≤ 1 := by
      change (‖Φ‖ : ℝ) ≤ 1
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦
        (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ M).trans
          (mul_le_mul_of_nonneg_right hof (norm_nonneg M))
    have hhw := Φ.lipschitzWith.holderWith.comp (holderWith_iteratedFDeriv hα0 hα1
      (ha.contDiff (m + 1)))
    simp only [NNReal.coe_one, NNReal.rpow_one, one_mul] at hhw
    exact hhw.mono (by simpa using mul_le_mul_of_nonneg_right hΦ zero_le)

end OscillatoryDivIBP

/-! ## Section 3: Stationary Phase Estimates for `antiDivGradC` and `antiDivGrad` -/

section StationaryPhaseGrad

/-- **Sharp stationary phase estimate for complex `antiDivGradC`** on `Torus (n + 1)`
(valid for every `m : ℕ`, with constant independent of `k ≠ 0` and `lam ≥ 1`). -/
theorem exists_stationary_phase_antiDivGradC_sharp (n m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin (n + 1) → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus (n + 1) → ℂ), IsPeriodicSmooth c → ∀ i : Fin (n + 1),
        holderNorm 0 α
            (fun x ↦ antiDivGradC (fun y ↦ c y * oscExp (fun j ↦ (lam : ℤ) * k j) y) x i) ≤
          C * (supNorm c / ((lam : ℝ) * ‖freqVec k‖) ^ (1 - α) +
            derivSeminorm m c / ((lam : ℝ) * ‖freqVec k‖) ^ ((m : ℝ) - α) +
            holderSeminorm m α c / ((lam : ℝ) * ‖freqVec k‖) ^ m) := by
  obtain ⟨C₀, hC₀, hsch0⟩ := exists_holderNorm_antiDivGradC_le n hα0 hα1
  obtain ⟨Cdiv, hCdiv, hsch_div⟩ := exists_holderNorm_antiDivGradC_div_le n hα0 hα1
  obtain ⟨Cibp, hCibp, hibp⟩ := exists_ibp_flux_and_rem_bounds (d := n + 1) m hα0 hα1
  refine ⟨Cdiv * (n + 1 : ℝ) * Cibp + 3 * C₀, by positivity, fun k hk lam hlam c hc i ↦ ?_⟩
  let nvec : Fin (n + 1) → ℤ := fun j ↦ (lam : ℤ) * k j
  set R : ℝ := (lam : ℝ) * ‖freqVec k‖
  let η : ℂ := (Complex.I * (R : ℂ))⁻¹
  let F : Torus (n + 1) → Fin (n + 1) → ℂ := fun y j ↦
    (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) *
      (dirDeriv (unitDir k))^[r] c y) * oscExp nvec y
  let divPart : Torus (n + 1) → ℂ := fun x ↦ ∑ j : Fin (n + 1), pDeriv j (fun y ↦ F y j) x
  let remPart : Torus (n + 1) → ℂ :=
    fun y ↦ (-η) ^ m * (dirDeriv (unitDir k))^[m] c y * oscExp nvec y
  have hF_s : ∀ j : Fin (n + 1), IsPeriodicSmooth (fun y ↦ F y j) := fun j ↦ by
    have h1 : IsPeriodicSmooth (fun y ↦ ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) *
        ((unitDir k).ofLp j : ℂ) * (dirDeriv (unitDir k))^[r] c y) := by
      rw [isPeriodicSmooth_iff, show lift (fun y ↦ ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r *
          η ^ (r + 1) * ((unitDir k).ofLp j : ℂ) * (dirDeriv (unitDir k))^[r] c y) =
          fun y ↦ ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * η ^ (r + 1) *
            ((unitDir k).ofLp j : ℂ) * lift ((dirDeriv (unitDir k))^[r] c) y by
        ext y; simp [lift_apply]]
      exact ContDiff.sum fun r _ ↦ contDiff_const.mul
        ((isPeriodicSmooth_iff _).mp (isPeriodicSmooth_dirDeriv_iterate (unitDir k) r hc))
    exact h1.mul (isPeriodicSmooth_oscExp nvec)
  have hdiv_s : IsPeriodicSmooth divPart := by
    rw [isPeriodicSmooth_iff, show lift divPart =
        fun x ↦ ∑ j : Fin (n + 1), lift (pDeriv j (fun y ↦ F y j)) x by
      ext x; simp [lift_apply, divPart]]
    exact ContDiff.sum fun j _ ↦ (isPeriodicSmooth_iff _).mp ((hF_s j).pDeriv j)
  have hrem_s : IsPeriodicSmooth remPart :=
    ((IsPeriodicSmooth.const _).mul (isPeriodicSmooth_dirDeriv_iterate (unitDir k) m hc)).mul
      (isPeriodicSmooth_oscExp nvec)
  have hdecomp : (fun y ↦ c y * oscExp nvec y) = divPart + remPart := by
    have h := oscExp_mul_eq_div_add_rem hk hlam m hc
    dsimp only at h
    exact h
  have hsplit : (fun x ↦ antiDivGradC (fun y ↦ c y * oscExp nvec y) x i) =
      (fun x ↦ antiDivGradC divPart x i) + (fun x ↦ antiDivGradC remPart x i) := by
    ext x; rw [hdecomp, antiDivGradC_add hdiv_s hrem_s]; rfl
  rw [hsplit]
  have hadd := holderNorm_add_le hα0.le hα1.le
    ((isPeriodicSmooth_antiDivGradC hdiv_s i).contDiff 1)
    ((isPeriodicSmooth_antiDivGradC hrem_s i).contDiff 1)
  obtain ⟨hF_bd, hrem_bd⟩ := hibp k hk lam hlam c hc
  have hb1 : holderNorm 0 α (fun x ↦ antiDivGradC divPart x i) ≤
      Cdiv * (n + 1 : ℝ) * Cibp *
        (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) := by
    refine (hsch_div F hF_s i).trans ?_
    calc Cdiv * ∑ j : Fin (n + 1), holderNorm 0 α (fun x ↦ F x j)
        ≤ Cdiv * ∑ _j : Fin (n + 1), Cibp *
            (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hF_bd j) hCdiv.le
      _ = Cdiv * (n + 1 : ℝ) * Cibp *
            (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; ring
  have hb2 : holderNorm 0 α (fun x ↦ antiDivGradC remPart x i) ≤
      3 * C₀ * (derivSeminorm m c / R ^ ((m : ℝ) - α) + holderSeminorm m α c / R ^ m) :=
    (hsch0 remPart hrem_s i).trans
      ((mul_le_mul_of_nonneg_left hrem_bd hC₀.le).trans_eq (by ring))
  have hR_pos : 0 < R := mul_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam)
    (norm_freqVec_pos hk)
  have h1_nn : 0 ≤ supNorm c / R ^ (1 - α) :=
    div_nonneg (supNorm_nonneg c) (Real.rpow_pos_of_pos hR_pos _).le
  have h3_nn : 0 ≤ holderSeminorm m α c / R ^ m :=
    div_nonneg (holderSeminorm_nonneg m α c) (pow_nonneg hR_pos.le m)
  have h1' : Cdiv * (n + 1 : ℝ) * Cibp *
      (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α)) ≤
      Cdiv * (n + 1 : ℝ) * Cibp *
        (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α) +
          holderSeminorm m α c / R ^ m) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h3_nn) (by positivity)
  have h2' : 3 * C₀ * (derivSeminorm m c / R ^ ((m : ℝ) - α) + holderSeminorm m α c / R ^ m) ≤
      3 * C₀ * (supNorm c / R ^ (1 - α) + derivSeminorm m c / R ^ ((m : ℝ) - α) +
        holderSeminorm m α c / R ^ m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Stationary phase estimate for complex `antiDivGradC`** on `Torus (n + 1)`
(for `1 ≤ m`, dropping `‖freqVec k‖ ≥ 1` with constant independent of `k ≠ 0` and `lam ≥ 1`). -/
theorem exists_stationary_phase_antiDivGradC (n m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin (n + 1) → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus (n + 1) → ℂ), IsPeriodicSmooth c → ∀ i : Fin (n + 1),
        holderNorm 0 α
            (fun x ↦ antiDivGradC (fun y ↦ c y * oscExp (fun j ↦ (lam : ℤ) * k j) y) x i) ≤
          C * (supNorm c / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α c / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hsharp⟩ := exists_stationary_phase_antiDivGradC_sharp n m hα0 hα1
  exact ⟨C, hC, fun k hk lam hlam c hc i ↦
    (hsharp k hk lam hlam c hc i).trans
      (mul_le_mul_of_nonneg_left (stationary_rhs_mono hm hα1 hk hlam c) hC.le)⟩

/-- **Sharp stationary phase estimate for real `antiDivGrad`** applied to
`x ↦ Re(c(x) * oscExp (lam * k) x)` on `Torus (n + 1)`. -/
theorem exists_stationary_phase_antiDivGrad_re_sharp (n m : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin (n + 1) → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus (n + 1) → ℂ), IsPeriodicSmooth c →
        holderNorm 0 α
            (antiDivGrad (fun y ↦ (c y * oscExp (fun j ↦ (lam : ℤ) * k j) y).re)) ≤
          C * (supNorm c / ((lam : ℝ) * ‖freqVec k‖) ^ (1 - α) +
            derivSeminorm m c / ((lam : ℝ) * ‖freqVec k‖) ^ ((m : ℝ) - α) +
            holderSeminorm m α c / ((lam : ℝ) * ‖freqVec k‖) ^ m) := by
  obtain ⟨C, hC, hCbd⟩ := exists_stationary_phase_antiDivGradC_sharp n m hα0 hα1
  refine ⟨(n + 1 : ℝ) * C, by positivity, fun k hk lam hlam c hc ↦ ?_⟩
  let b : Torus (n + 1) → ℂ := fun y ↦ c y * oscExp (fun j ↦ (lam : ℤ) * k j) y
  have hb : IsPeriodicSmooth b := hc.mul (isPeriodicSmooth_oscExp _)
  have hbre : IsPeriodicSmooth (fun y ↦ (b y).re) := hb.comp_smooth Complex.reCLM.contDiff
  have hre_op : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hcoord : ∀ i : Fin (n + 1),
      holderNorm 0 α (fun x ↦ antiDivGrad (fun y ↦ (b y).re) x i) ≤
        C * (supNorm c / ((lam : ℝ) * ‖freqVec k‖) ^ (1 - α) +
          derivSeminorm m c / ((lam : ℝ) * ‖freqVec k‖) ^ ((m : ℝ) - α) +
          holderSeminorm m α c / ((lam : ℝ) * ‖freqVec k‖) ^ m) := fun i ↦ by
    have heq : (fun x ↦ antiDivGrad (fun y ↦ (b y).re) x i) =
        Complex.reCLM ∘ (fun x ↦ antiDivGradC b x i) := funext fun x ↦ antiDivGrad_re hb x i
    rw [heq]
    exact ((holderNorm_clm_comp_le Complex.reCLM 0 hα0.le hα1.le
      ((isPeriodicSmooth_antiDivGradC hb i).contDiff 1)).trans
      ((mul_le_mul_of_nonneg_right hre_op (holderNorm_nonneg 0 α _)).trans_eq (one_mul _))).trans
      (hCbd k hk lam hlam c hc i)
  refine (holderNorm_vec_le_sum_coords 0 hα0.le hα1.le (isPeriodicSmooth_antiDivGrad hbre)).trans
    ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]; ring

/-- **Stationary phase estimate for real `antiDivGrad`** applied to
`x ↦ Re(c(x) * oscExp (lam * k) x)` on `Torus (n + 1)` (`1 ≤ m`). -/
theorem exists_stationary_phase_antiDivGrad_re (n m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin (n + 1) → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus (n + 1) → ℂ), IsPeriodicSmooth c →
        holderNorm 0 α
            (antiDivGrad (fun y ↦ (c y * oscExp (fun j ↦ (lam : ℤ) * k j) y).re)) ≤
          C * (supNorm c / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α c / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hsharp⟩ := exists_stationary_phase_antiDivGrad_re_sharp n m hα0 hα1
  exact ⟨C, hC, fun k hk lam hlam c hc ↦
    (hsharp k hk lam hlam c hc).trans
      (mul_le_mul_of_nonneg_left (stationary_rhs_mono hm hα1 hk hlam c) hC.le)⟩

/-- Real-amplitude stationary phase estimate for `antiDivGrad`: for real smooth `a` and complex
phase factor `ζ : ℂ`, `‖antiDivGrad (a · Re(ζ e^{i lam k·x}))‖_{0,α} ≤ C ‖ζ‖ (...)`. -/
theorem exists_stationary_phase_antiDivGrad_real (n m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin (n + 1) → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam → ∀ (ζ : ℂ),
      ∀ (a : Torus (n + 1) → ℝ), IsPeriodicSmooth a →
        holderNorm 0 α
            (antiDivGrad (fun y ↦ a y * (ζ * oscExp (fun j ↦ (lam : ℤ) * k j) y).re)) ≤
          C * ‖ζ‖ * (supNorm a / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m a / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α a / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hbd⟩ := exists_stationary_phase_antiDivGrad_re n m hm hα0 hα1
  refine ⟨C, hC, fun k hk lam hlam ζ a ha ↦ ?_⟩
  let c : Torus (n + 1) → ℂ := ζ • (Complex.ofRealCLM ∘ a)
  have haC : IsPeriodicSmooth (Complex.ofRealCLM ∘ a) := ha.comp_smooth Complex.ofRealCLM.contDiff
  have hc : IsPeriodicSmooth c := haC.smul ζ
  have heq : (fun y ↦ a y * (ζ * oscExp (fun j ↦ (lam : ℤ) * k j) y).re) =
      fun y ↦ (c y * oscExp (fun j ↦ (lam : ℤ) * k j) y).re := by
    ext y
    simp only [c, Pi.smul_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [show ζ * (a y : ℂ) * oscExp (fun j ↦ (lam : ℤ) * k j) y =
        (a y : ℂ) * (ζ * oscExp (fun j ↦ (lam : ℤ) * k j) y) by ring, Complex.re_ofReal_mul]
  rw [heq]
  obtain ⟨hsup_aC, hds_aC, hhs_aC⟩ := ofReal_comp_seminorm_bounds m hα0.le hα1.le ha
  have hsup : supNorm c ≤ ‖ζ‖ * supNorm a := by
    rw [supNorm_smul]; exact mul_le_mul_of_nonneg_left hsup_aC (norm_nonneg ζ)
  have hds : derivSeminorm m c ≤ ‖ζ‖ * derivSeminorm m a := by
    rw [derivSeminorm_smul ζ (haC.contDiff m)]
    exact mul_le_mul_of_nonneg_left hds_aC (norm_nonneg ζ)
  have hhs : holderSeminorm m α c ≤ ‖ζ‖ * holderSeminorm m α a := by
    rw [holderSeminorm_smul hα0.le hα1.le ζ (haC.contDiff (m + 1))]
    exact mul_le_mul_of_nonneg_left hhs_aC (norm_nonneg ζ)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam
  refine (hbd k hk lam hlam c hc).trans ?_
  calc C * (supNorm c / (lam : ℝ) ^ (1 - α) + derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
          holderSeminorm m α c / (lam : ℝ) ^ m)
      ≤ C * ((‖ζ‖ * supNorm a) / (lam : ℝ) ^ (1 - α) +
          (‖ζ‖ * derivSeminorm m a) / (lam : ℝ) ^ ((m : ℝ) - α) +
          (‖ζ‖ * holderSeminorm m α a) / (lam : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (div_le_div_of_nonneg_right hsup (Real.rpow_pos_of_pos hlam_pos _).le)
          (div_le_div_of_nonneg_right hds (Real.rpow_pos_of_pos hlam_pos _).le))
          (div_le_div_of_nonneg_right hhs (pow_nonneg hlam_pos.le m))) hC.le
    _ = C * ‖ζ‖ * (supNorm a / (lam : ℝ) ^ (1 - α) +
          derivSeminorm m a / (lam : ℝ) ^ ((m : ℝ) - α) +
          holderSeminorm m α a / (lam : ℝ) ^ m) := by ring

end StationaryPhaseGrad

/-! ## Section 4: Stationary Phase Estimates for `antiDivMatC` and `antiDivMat` on `Torus3` -/

section StationaryPhaseMat

/-- **Sharp stationary phase estimate for complex `antiDivMatC`** on `Torus3`
(valid for every `m : ℕ`, with constant independent of `k ≠ 0` and `lam ≥ 1`). -/
theorem exists_stationary_phase_antiDivMatC_sharp (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus3 → (Fin 3 → ℂ)), (∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ c x j)) →
      ∀ i₁ i₂ : Fin 3,
        holderNorm 0 α (fun x ↦ antiDivMatC
            (fun y j ↦ c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y) x i₁ i₂) ≤
          C * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / ((lam : ℝ) * ‖freqVec k‖) ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / ((lam : ℝ) * ‖freqVec k‖) ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / ((lam : ℝ) * ‖freqVec k‖) ^ m) := by
  obtain ⟨C₀, hC₀, hsch0⟩ := exists_holderNorm_antiDivMatC_le hα0 hα1
  obtain ⟨Cdiv, hCdiv, hsch_div⟩ := exists_holderNorm_antiDivMatC_div_le hα0 hα1
  obtain ⟨Cibp, hCibp, hibp⟩ := exists_ibp_flux_and_rem_bounds (d := 3) m hα0 hα1
  refine ⟨3 * Cdiv * Cibp + 3 * C₀, by positivity, fun k hk lam hlam c hc i₁ i₂ ↦ ?_⟩
  let nvec : Fin 3 → ℤ := fun r ↦ (lam : ℤ) * k r
  set R : ℝ := (lam : ℝ) * ‖freqVec k‖
  let η : ℂ := (Complex.I * (R : ℂ))⁻¹
  let F : Torus3 → Fin 3 → Fin 3 → ℂ := fun y j r ↦
    (∑ s ∈ Finset.range m, (-1 : ℂ) ^ s * η ^ (s + 1) * ((unitDir k).ofLp r : ℂ) *
      (dirDeriv (unitDir k))^[s] (fun z ↦ c z j) y) * oscExp nvec y
  let divVec : Torus3 → Fin 3 → ℂ := fun y j ↦ ∑ r : Fin 3, pDeriv r (fun z ↦ F z j r) y
  let remVec : Torus3 → Fin 3 → ℂ := fun y j ↦
    (-η) ^ m * (dirDeriv (unitDir k))^[m] (fun z ↦ c z j) y * oscExp nvec y
  have hF_s : ∀ j r : Fin 3, IsPeriodicSmooth (fun y ↦ F y j r) := fun j r ↦ by
    have h1 : IsPeriodicSmooth (fun y ↦ ∑ s ∈ Finset.range m, (-1 : ℂ) ^ s * η ^ (s + 1) *
        ((unitDir k).ofLp r : ℂ) * (dirDeriv (unitDir k))^[s] (fun z ↦ c z j) y) := by
      rw [isPeriodicSmooth_iff, show lift (fun y ↦ ∑ s ∈ Finset.range m, (-1 : ℂ) ^ s *
          η ^ (s + 1) * ((unitDir k).ofLp r : ℂ) *
          (dirDeriv (unitDir k))^[s] (fun z ↦ c z j) y) =
          fun y ↦ ∑ s ∈ Finset.range m, (-1 : ℂ) ^ s * η ^ (s + 1) *
            ((unitDir k).ofLp r : ℂ) *
            lift ((dirDeriv (unitDir k))^[s] (fun z ↦ c z j)) y by
        ext y; simp [lift_apply]]
      exact ContDiff.sum fun s _ ↦ contDiff_const.mul
        ((isPeriodicSmooth_iff _).mp (isPeriodicSmooth_dirDeriv_iterate (unitDir k) s (hc j)))
    exact h1.mul (isPeriodicSmooth_oscExp nvec)
  have hdiv_s : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ divVec y j) := fun j ↦ by
    rw [isPeriodicSmooth_iff, show lift (fun y ↦ divVec y j) =
        fun x ↦ ∑ r : Fin 3, lift (pDeriv r (fun z ↦ F z j r)) x by
      ext x; simp [lift_apply, divVec]]
    exact ContDiff.sum fun r _ ↦ (isPeriodicSmooth_iff _).mp ((hF_s j r).pDeriv r)
  have hrem_s : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ remVec y j) := fun j ↦
    ((IsPeriodicSmooth.const _).mul (isPeriodicSmooth_dirDeriv_iterate (unitDir k) m (hc j))).mul
      (isPeriodicSmooth_oscExp nvec)
  have hdecomp : (fun y j ↦ c y j * oscExp nvec y) = divVec + remVec := by
    ext y j
    have h := congrFun (oscExp_mul_eq_div_add_rem hk hlam m (hc j)) y
    dsimp only at h
    exact h
  have hsplit : (fun x ↦ antiDivMatC (fun y j ↦ c y j * oscExp nvec y) x i₁ i₂) =
      (fun x ↦ antiDivMatC divVec x i₁ i₂) + (fun x ↦ antiDivMatC remVec x i₁ i₂) := by
    ext x; rw [hdecomp, antiDivMatC_add hdiv_s hrem_s]; rfl
  rw [hsplit]
  have hadd := holderNorm_add_le hα0.le hα1.le
    ((isPeriodicSmooth_antiDivMatC hdiv_s i₁ i₂).contDiff 1)
    ((isPeriodicSmooth_antiDivMatC hrem_s i₁ i₂).contDiff 1)
  have hF_bd : ∀ j r : Fin 3, holderNorm 0 α (fun y ↦ F y j r) ≤
      Cibp * (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
        derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α)) := fun j r ↦
    (hibp k hk lam hlam (fun z ↦ c z j) (hc j)).1 r
  have hrem_bd : ∀ j : Fin 3, holderNorm 0 α (fun y ↦ remVec y j) ≤
      3 * (derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
        holderSeminorm m α (fun x ↦ c x j) / R ^ m) := fun j ↦
    (hibp k hk lam hlam (fun z ↦ c z j) (hc j)).2
  have hR_pos : 0 < R := mul_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam)
    (norm_freqVec_pos hk)
  have hb1 : holderNorm 0 α (fun x ↦ antiDivMatC divVec x i₁ i₂) ≤
      3 * Cdiv * Cibp * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
        derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α)) := by
    refine (hsch_div F hF_s i₁ i₂).trans ?_
    calc Cdiv * ∑ j : Fin 3, ∑ r : Fin 3, holderNorm 0 α (fun x ↦ F x j r)
        ≤ Cdiv * ∑ j : Fin 3, ∑ _r : Fin 3, Cibp * (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hF_bd j r) hCdiv.le
      _ = 3 * Cdiv * Cibp * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.mul_sum]; ring
  have hb2 : holderNorm 0 α (fun x ↦ antiDivMatC remVec x i₁ i₂) ≤
      3 * C₀ * ∑ j : Fin 3, (derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
        holderSeminorm m α (fun x ↦ c x j) / R ^ m) := by
    refine (hsch0 remVec hrem_s i₁ i₂).trans ?_
    calc C₀ * ∑ j : Fin 3, holderNorm 0 α (fun x ↦ remVec x j)
        ≤ C₀ * ∑ j : Fin 3, 3 * (derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / R ^ m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hrem_bd j) hC₀.le
      _ = 3 * C₀ * ∑ j : Fin 3, (derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / R ^ m) := by
          rw [← Finset.mul_sum]; ring
  have hsum_le1 : ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
        derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α)) ≤
      ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
        derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
        holderSeminorm m α (fun x ↦ c x j) / R ^ m) :=
    Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_right
      (div_nonneg (holderSeminorm_nonneg m α _) (pow_nonneg hR_pos.le m))
  have hsum_le2 : ∑ j : Fin 3, (derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
        holderSeminorm m α (fun x ↦ c x j) / R ^ m) ≤
      ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / R ^ (1 - α) +
        derivSeminorm m (fun x ↦ c x j) / R ^ ((m : ℝ) - α) +
        holderSeminorm m α (fun x ↦ c x j) / R ^ m) :=
    Finset.sum_le_sum fun j _ ↦ by
      have hnn : 0 ≤ supNorm (fun x ↦ c x j) / R ^ (1 - α) :=
        div_nonneg (supNorm_nonneg _) (Real.rpow_pos_of_pos hR_pos _).le
      linarith
  have h1' := mul_le_mul_of_nonneg_left hsum_le1 (show 0 ≤ 3 * Cdiv * Cibp by positivity)
  have h2' := mul_le_mul_of_nonneg_left hsum_le2 (show 0 ≤ 3 * C₀ by positivity)
  linarith

/-- **Stationary phase estimate for complex `antiDivMatC`** on `Torus3` (`1 ≤ m`). -/
theorem exists_stationary_phase_antiDivMatC (m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus3 → (Fin 3 → ℂ)), (∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ c x j)) →
      ∀ i₁ i₂ : Fin 3,
        holderNorm 0 α (fun x ↦ antiDivMatC
            (fun y j ↦ c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y) x i₁ i₂) ≤
          C * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hsharp⟩ := exists_stationary_phase_antiDivMatC_sharp m hα0 hα1
  exact ⟨C, hC, fun k hk lam hlam c hc i₁ i₂ ↦
    (hsharp k hk lam hlam c hc i₁ i₂).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ stationary_rhs_mono hm hα1 hk hlam (fun x ↦ c x j))
        hC.le)⟩

/-- **Sharp stationary phase estimate for real `antiDivMat`** on `Torus3` (full `Mat3` Hölder norm,
valid for every `m : ℕ`). -/
theorem exists_stationary_phase_antiDivMat_re_sharp (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus3 → (Fin 3 → ℂ)), (∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ c x j)) →
        holderNorm 0 α (antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
            (c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / ((lam : ℝ) * ‖freqVec k‖) ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / ((lam : ℝ) * ‖freqVec k‖) ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / ((lam : ℝ) * ‖freqVec k‖) ^ m) := by
  obtain ⟨C, hC, hCbd⟩ := exists_stationary_phase_antiDivMatC_sharp m hα0 hα1
  refine ⟨9 * C, by positivity, fun k hk lam hlam c hc ↦ ?_⟩
  let vc : Torus3 → Fin 3 → ℂ := fun y j ↦ c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y
  have hvc : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ vc y j) := fun j ↦
    (hc j).mul (isPeriodicSmooth_oscExp _)
  let v : Torus3 → Vec3 := fun y ↦ WithLp.toLp 2 fun j ↦ (vc y j).re
  have hv : IsPeriodicSmooth v := by
    rw [isPeriodicSmooth_iff]
    have hl : lift v = (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘
        fun x j ↦ (lift (fun y ↦ vc y j) x).re := by ext x j; simp [lift_apply, v]
    rw [hl]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr fun j ↦ Complex.reCLM.contDiff.comp ((isPeriodicSmooth_iff _).mp (hvc j)))
  refine (holderNorm_antiDivMat_re_le hα0.le hα1.le hvc hv rfl).trans
    ((Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
      hCbd k hk lam hlam c hc i₁ i₂).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Stationary phase estimate for real `antiDivMat`** on `Torus3` (full `Mat3` Hölder norm,
`1 ≤ m`). -/
theorem exists_stationary_phase_antiDivMat_re (m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus3 → (Fin 3 → ℂ)), (∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ c x j)) →
        holderNorm 0 α (antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
            (c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hsharp⟩ := exists_stationary_phase_antiDivMat_re_sharp m hα0 hα1
  exact ⟨C, hC, fun k hk lam hlam c hc ↦
    (hsharp k hk lam hlam c hc).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ stationary_rhs_mono hm hα1 hk hlam (fun x ↦ c x j))
        hC.le)⟩

/-- Entrywise stationary phase estimate for real `antiDivMat` on `Torus3` (`1 ≤ m`). -/
theorem exists_stationary_phase_antiDivMat_entry_re (m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : Torus3 → (Fin 3 → ℂ)), (∀ j : Fin 3, IsPeriodicSmooth (fun x ↦ c x j)) →
      ∀ i₁ i₂ : Fin 3,
        holderNorm 0 α (fun x ↦ antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
            (c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y).re) x i₁ i₂) ≤
          C * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hCbd⟩ := exists_stationary_phase_antiDivMatC m hm hα0 hα1
  refine ⟨C, hC, fun k hk lam hlam c hc i₁ i₂ ↦ ?_⟩
  let vc : Torus3 → Fin 3 → ℂ := fun y j ↦ c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y
  have hvc : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ vc y j) := fun j ↦
    (hc j).mul (isPeriodicSmooth_oscExp _)
  have heq : (fun x ↦ antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦ (vc y j).re) x i₁ i₂) =
      Complex.reCLM ∘ (fun x ↦ antiDivMatC vc x i₁ i₂) :=
    funext fun x ↦ antiDivMat_re hvc x i₁ i₂
  rw [heq]
  have hre_op : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  exact ((holderNorm_clm_comp_le Complex.reCLM 0 hα0.le hα1.le
    ((isPeriodicSmooth_antiDivMatC hvc i₁ i₂).contDiff 1)).trans
    ((mul_le_mul_of_nonneg_right hre_op (holderNorm_nonneg 0 α _)).trans_eq (one_mul _))).trans
    (hCbd k hk lam hlam c hc i₁ i₂)

/-- Real-amplitude stationary phase estimate for `antiDivMat` on `Torus3`: for a real smooth scalar
amplitude `a : Torus3 → ℝ` and complex polarization vector `B : Fin 3 → ℂ`,
`‖antiDivMat (a · Re(B e^{i lam k·x}))‖_{0,α} ≤ C (∑ j, ‖B j‖) (...)`. -/
theorem exists_stationary_phase_antiDivMat_real (m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam → ∀ (B : Fin 3 → ℂ),
      ∀ (a : Torus3 → ℝ), IsPeriodicSmooth a →
        holderNorm 0 α (antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
            a y * (B j * oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C * (∑ j : Fin 3, ‖B j‖) * (supNorm a / (lam : ℝ) ^ (1 - α) +
            derivSeminorm m a / (lam : ℝ) ^ ((m : ℝ) - α) +
            holderSeminorm m α a / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hbd⟩ := exists_stationary_phase_antiDivMat_re m hm hα0 hα1
  refine ⟨C, hC, fun k hk lam hlam B a ha ↦ ?_⟩
  let c : Torus3 → Fin 3 → ℂ := fun y j ↦ B j * (a y : ℂ)
  have haC : IsPeriodicSmooth (Complex.ofRealCLM ∘ a) := ha.comp_smooth Complex.ofRealCLM.contDiff
  have hc : ∀ j : Fin 3, IsPeriodicSmooth (fun y ↦ c y j) := fun j ↦ haC.smul (B j)
  have heq : (fun y ↦ WithLp.toLp 2 fun j ↦ a y * (B j * oscExp (fun r ↦ (lam : ℤ) * k r) y).re) =
      fun y ↦ WithLp.toLp 2 fun j ↦ (c y j * oscExp (fun r ↦ (lam : ℤ) * k r) y).re := by
    ext y j
    simp only [c]
    rw [show B j * (a y : ℂ) * oscExp (fun r ↦ (lam : ℤ) * k r) y =
        (a y : ℂ) * (B j * oscExp (fun r ↦ (lam : ℤ) * k r) y) by ring, Complex.re_ofReal_mul]
  rw [heq]
  obtain ⟨hsup_aC, hds_aC, hhs_aC⟩ := ofReal_comp_seminorm_bounds m hα0.le hα1.le ha
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hlam
  refine (hbd k hk lam hlam c hc).trans ?_
  calc C * ∑ j : Fin 3, (supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
          derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
          holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m)
      ≤ C * ∑ j : Fin 3, ‖B j‖ * (supNorm a / (lam : ℝ) ^ (1 - α) +
          derivSeminorm m a / (lam : ℝ) ^ ((m : ℝ) - α) +
          holderSeminorm m α a / (lam : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hC.le
        have hcj : (fun x ↦ c x j) = B j • (Complex.ofRealCLM ∘ a) := rfl
        rw [hcj, supNorm_smul, derivSeminorm_smul (B j) (haC.contDiff m),
          holderSeminorm_smul hα0.le hα1.le (B j) (haC.contDiff (m + 1))]
        have h1 := mul_le_mul_of_nonneg_left hsup_aC (norm_nonneg (B j))
        have h2 := mul_le_mul_of_nonneg_left hds_aC (norm_nonneg (B j))
        have h3 := mul_le_mul_of_nonneg_left hhs_aC (norm_nonneg (B j))
        have hle := add_le_add (add_le_add
          (div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hlam_pos (1 - α)).le)
          (div_le_div_of_nonneg_right h2 (Real.rpow_pos_of_pos hlam_pos ((m : ℝ) - α)).le))
          (div_le_div_of_nonneg_right h3 (pow_nonneg hlam_pos.le m))
        exact hle.trans_eq (by ring)
    _ = C * (∑ j : Fin 3, ‖B j‖) * (supNorm a / (lam : ℝ) ^ (1 - α) +
          derivSeminorm m a / (lam : ℝ) ^ ((m : ℝ) - α) +
          holderSeminorm m α a / (lam : ℝ) ^ m) := by rw [← Finset.sum_mul, mul_assoc]

end StationaryPhaseMat

end PeriodicPDE
