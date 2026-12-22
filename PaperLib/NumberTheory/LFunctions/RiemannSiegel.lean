module

public import PaperLib.NumberTheory.LSeries.SelfDual
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Completed Dirichlet $\xi$-Functions, Riemann–Siegel $\theta$-Functions, and Gram Points

Develops the completed Dirichlet $\xi$-function, the classical and generalized Riemann–Siegel
$\theta$-functions (via `TauCeti.logGamma`), classical and generalized Gram points, Gram's law
sign-change zero detection, explicit Stirling vertical asymptotics, and asymptotic recovery of
modulus and archimedean parity from generalized Gram points:

1. **Parity & completed $\xi$-function** (`DirichletCharacter.parity`, `completedXi`): defines
   $a(\chi) \in \{0, 1\}$ over any commutative ring and $\xi(s, \chi) := q^{(s + a)/2}\Lambda(s,
   \chi)$, bridging to `TauCeti.LFunctions.dirichletData` and matching $(q/\pi)^{(s + a)/2}
   \Gamma((s + a)/2) L(s, \chi)$ off Gamma poles, with unconditional global functional equation
   $\xi(1 - s, \chi) = \varepsilon(\chi)\,\xi(s, \chi^{-1})$ for primitive $\chi$.
2. **Riemann–Siegel $\theta$-functions & polar identities** (`RiemannSiegel.theta`,
   `DirichletCharacter.riemannSiegelTheta`): differentiability, continuity, negation symmetry
   $\theta(-t, \chi) = -\theta(t, \chi) - \arg\varepsilon(\chi)$, level-1 agreement, and
   branch-cut-free polar decompositions via `_root_.hardyZ` and `(dirichletData χ hχ).hardyZ`
   (including $\varepsilon(\chi) = -1$).
3. **Gram points & Gram's law** (`RiemannSiegel.IsGramPoint`, `DirichletCharacter.IsGramPoint`):
   reality on the critical line, sign-change zero detection between consecutive Gram points, and
   positive/negative `[Nontrivial]` witnesses.
4. **Stirling vertical asymptotics & recovery** (`abs_riemannSiegelTheta_sub_asymp_le`,
   `gramModulusEstimator`, `gramPhaseEstimator`, `gramParityEstimator`): via
   `TauCeti.norm_logGamma_sub_stirling_le` ($\delta = \pi/2$), proves the uniform error bound
   $\le 5/t$ for $t > 0$, $\theta(t, \chi) \to \pm\infty$, strictly increasing positive Gram
   sequences, convergence and rounding recovery, and modulus/parity uniqueness from shared points.

## Main declarations

- `DirichletCharacter.parity`, `DirichletCharacter.completedXi`,
  `DirichletCharacter.completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction`,
  `DirichletCharacter.completedXi_one_sub`,
  `DirichletCharacter.completedXi_eq_rootNumber_mul_one_sub`.
- `DirichletCharacter.riemannSiegelTheta`,
  `DirichletCharacter.exp_I_riemannSiegelTheta_mul_LFunction`, `DirichletCharacter.IsGramPoint`,
  `DirichletCharacter.exists_LFunction_zero_Ioo_of_isGramPoint`.
- `DirichletCharacter.abs_riemannSiegelTheta_sub_asymp_le`,
  `DirichletCharacter.isBigO_riemannSiegelTheta_sub_asymp`,
  `DirichletCharacter.tendsto_riemannSiegelTheta_atTop`,
  `DirichletCharacter.exists_strictMono_isGramPoint`.
- `DirichletCharacter.gramModulusEstimator`, `DirichletCharacter.gramPhaseEstimator`,
  `DirichletCharacter.gramParityEstimator`, `DirichletCharacter.tendsto_gramPhaseEstimator`,
  `DirichletCharacter.tendsto_gramModulusEstimator`,
  `DirichletCharacter.tendsto_gramParityEstimator`,
  `DirichletCharacter.modulus_eq_of_shared_isGramPoint`,
  `DirichletCharacter.parity_eq_of_shared_isGramPoint`.
- `RiemannSiegel.theta`, `RiemannSiegel.exp_I_theta_mul_riemannZeta`,
  `RiemannSiegel.IsGramPoint`, `RiemannSiegel.exists_riemannZeta_zero_Ioo_of_isGramPoint`.

## References

* Jan Moser, *On statistical arc length of the Riemann $Z(t)$-curve*, arXiv:1506.02395 (2015)
  (source licensed under CC BY 3.0).
-/

public section

open Complex ComplexConjugate Filter Topology Asymptotics PaperLib.LSeries

/-! ### Internal helpers -/

private lemma conj_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : conj z ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢; exact hz.imp (by simpa using ·) (by simpa using ·)

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' (conj z)) : HasDerivAt (fun w : ℂ ↦ conj (f (conj w))) (conj f') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h0 : Tendsto (fun t : ℂ ↦ conj t) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_conj.tendsto (0 : ℂ)
  have hcomp : Tendsto (fun t : ℂ ↦ conj t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr ht)
  refine ((Complex.continuous_conj.tendsto f').comp (hf.comp hcomp)).congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    Complex.conj_conj]

private lemma logGamma_conj {z : ℂ} (hz : z ∈ slitPlane) :
    TauCeti.logGamma (conj z) = conj (TauCeti.logGamma z) := by
  have hdiff : DifferentiableOn ℂ (fun w ↦ conj (TauCeti.logGamma (conj w))) slitPlane := fun w hw ↦
    (hasDerivAt_conj_comp_conj (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds (conj_mem_slitPlane hw))).hasDerivAt).differentiableAt
      |>.differentiableWithinAt
  have hexp : ∀ w ∈ slitPlane,
      Complex.exp (conj (TauCeti.logGamma (conj w))) = Complex.Gamma w := fun w hw ↦ by
    rw [Complex.exp_conj, TauCeti.exp_logGamma (conj_mem_slitPlane hw),
      Complex.Gamma_conj, Complex.conj_conj]
  simpa using congrArg conj (TauCeti.eqOn_logGamma hdiff.continuousOn hexp (by simp [map_ofNat]) hz)

private lemma exp_I_im_logGamma {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.exp (I * (TauCeti.logGamma z).im) = Complex.Gamma z / (‖Complex.Gamma z‖ : ℂ) := by
  have hΓ0 : Complex.Gamma z ≠ 0 := by rw [← TauCeti.exp_logGamma hz]; exact Complex.exp_ne_zero _
  have hnp : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr hΓ0
  have hsplit : TauCeti.logGamma z = ((TauCeti.logGamma z).re : ℂ) + I * (TauCeti.logGamma z).im :=
    by simpa [mul_comm] using (Complex.re_add_im (TauCeti.logGamma z)).symm
  have hΓ : Complex.Gamma z = (‖Complex.Gamma z‖ : ℂ) * Complex.exp (I * (TauCeti.logGamma z).im) :=
    (TauCeti.exp_logGamma hz).symm.trans <| (congrArg Complex.exp hsplit).trans <| by
      rw [Complex.exp_add, ← Complex.ofReal_exp, TauCeti.logGamma_re hz, Real.exp_log hnp]
  exact (eq_div_iff (ofReal_ne_zero.mpr hnp.ne')).mpr (by rw [mul_comm, ← hΓ])

private lemma gammaR_div_norm_eq_exp_I {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Complex.Gammaℝ ((2 * σ : ℂ) + t * I) / (‖Complex.Gammaℝ ((2 * σ : ℂ) + t * I)‖ : ℂ) =
      Complex.exp (I * (((TauCeti.logGamma ((σ : ℂ) + (t / 2 : ℂ) * I)).im -
        t / 2 * Real.log Real.pi : ℝ) : ℂ)) := by
  set z : ℂ := (2 * σ : ℂ) + t * I
  set w : ℂ := (σ : ℂ) + (t / 2 : ℂ) * I
  have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w, hσ]))
  have hπ_norm : ‖(Real.pi : ℂ) ^ (-z / 2)‖ = Real.pi ^ (-σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; congr 1; simp [z]; ring
  have hπ_pow : (Real.pi : ℂ) ^ (-z / 2) =
      ((Real.pi ^ (-σ) : ℝ) : ℂ) * Complex.exp (I * (-(t / 2 * Real.log Real.pi) : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; simp only [z, ofReal_neg, ofReal_mul, ofReal_div, ofReal_ofNat]; ring
  rw [Complex.Gammaℝ_def, norm_mul, Complex.ofReal_mul, hπ_norm,
    show z / 2 = w by simp [z, w]; ring, hπ_pow, mul_div_mul_comm,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos (-σ)).ne'),
    ← exp_I_im_logGamma hw_slit, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma differentiable_im_logGamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Differentiable ℝ (fun t : ℝ ↦ (TauCeti.logGamma ((σ : ℂ) + (t / 2 : ℂ) * I)).im) := fun t ↦
  Complex.imCLM.differentiableAt.comp t <|
    ((TauCeti.differentiableOn_logGamma.differentiableAt (isOpen_slitPlane.mem_nhds
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hσ]))))).restrictScalars ℝ).comp t <|
      (differentiableAt_const _).add ((Complex.ofRealCLM.differentiableAt.div_const 2).mul_const I)

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (differentiable_id.sub Real.differentiable_arctan).differentiableOn fun u _ ↦ by
        have hd : HasDerivAt (fun v : ℝ ↦ v - Real.arctan v) (1 - 1 / (1 + u ^ 2)) u :=
          (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
        rw [hd.deriv]; linarith [div_le_one_of_le₀ (by nlinarith : 1 ≤ 1 + u ^ 2) (by positivity)]
  have h := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [sub_zero, Real.arctan_zero] at h; linarith

private lemma exists_zero_Ioo_of_gram_sign {Z : ℝ → ℝ} (hZ : Continuous Z) {m : ℤ} {g₁ g₂ : ℝ}
    (hlt : g₁ < g₂) (hsign : 0 < ((-1 : ℝ) ^ m * Z g₁) * ((-1 : ℝ) ^ (m + 1) * Z g₂)) :
    ∃ t ∈ Set.Ioo g₁ g₂, Z t = 0 := by
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, ← mul_assoc, ← zpow_add₀ (by norm_num),
      show m + m = 2 * m by ring, zpow_mul]; norm_num
  have hneg : Z g₁ * Z g₂ < 0 := by
    have : ((-1 : ℝ) ^ m * Z g₁) * ((-1 : ℝ) ^ (m + 1) * Z g₂) = -(Z g₁ * Z g₂) := by
      calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) * (Z g₁ * Z g₂) := by ring
        _ = -(Z g₁ * Z g₂) := by rw [hsq, neg_one_mul]
    linarith
  have hne : Z g₁ ≠ 0 ∧ Z g₂ ≠ 0 := ⟨fun h ↦ by simp [h] at hneg, fun h ↦ by simp [h] at hneg⟩
  rcases lt_or_gt_of_ne hne.1 with ha | ha
  · have hb : 0 < Z g₂ := by nlinarith
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hlt.le hZ.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact ha.ne hz),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact hb.ne' hz)⟩, hz⟩
  · have hb : Z g₂ < 0 := by nlinarith
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hlt.le hZ.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact ha.ne' hz),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact hb.ne hz)⟩, hz⟩

private lemma exp_I_mul_int_mul_pi (m : ℤ) :
    Complex.exp (I * ((m * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
  rw [show I * ((m * Real.pi : ℝ) : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * I) by push_cast; ring,
    exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_neg {α : Type*} [DivisionRing α] (m : ℤ) :
    (-1 : α) ^ (-m) = (-1 : α) ^ m := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-! ### Character parity and completed Dirichlet $\xi$-function -/

namespace DirichletCharacter

section Parity

variable {R : Type*} [CommRing R] {q : ℕ} (χ : DirichletCharacter R q)

/-- The **archimedean parity bit**: `0` if `χ` is even (`χ (-1) = 1`) and `1` otherwise. -/
noncomputable def parity : ℕ := by classical exact if χ.Even then 0 else 1

theorem parity_def : χ.parity = by classical exact if χ.Even then 0 else 1 := (rfl)

@[simp, grind =]
theorem parity_of_even (h : χ.Even) : χ.parity = 0 := by classical simp [parity_def, h]

@[simp, grind =]
theorem parity_of_odd [NeZero (2 : R)] (h : χ.Odd) : χ.parity = 1 := by
  classical simp [parity_def, h.not_even]

@[simp, grind =]
theorem parity_eq_zero_iff : χ.parity = 0 ↔ χ.Even := by
  classical rw [parity_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem parity_eq_one_iff : χ.parity = 1 ↔ ¬ χ.Even := by
  classical rw [parity_def]; split_ifs with h <;> simp [h]

/-- Over a domain with `2 ≠ 0`, `χ.parity = 1` iff `χ.Odd`. -/
theorem parity_eq_one_iff_odd [NoZeroDivisors R] [NeZero (2 : R)] : χ.parity = 1 ↔ χ.Odd :=
  χ.parity_eq_one_iff.trans ⟨fun h ↦ χ.even_or_odd.resolve_left h, fun h ↦ h.not_even⟩

@[simp]
theorem parity_inv : χ⁻¹.parity = χ.parity := by classical simp [parity_def, even_inv_iff]

/-- The parity bit of any Dirichlet character is at most `1`. -/
theorem parity_le_one : χ.parity ≤ 1 := by classical rw [parity_def]; split_ifs <;> omega

/-- The trivial Dirichlet character `1` has parity `0`. -/
@[grind =]
theorem parity_one : (1 : DirichletCharacter R q).parity = 0 := parity_of_even _ even_one

/-- At levels `q ≤ 2`, every Dirichlet character is even and has parity `0`. -/
theorem parity_of_le_two [NeZero q] (hq : q ≤ 2) : χ.parity = 0 :=
  χ.parity_of_even (χ.even_of_le_two hq)

end Parity

/-- The archimedean gamma factor of a complex Dirichlet character is `Gammaℝ (s + χ.parity)`. -/
theorem gammaFactor_eq_Gammaℝ_add_parity {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ.gammaFactor s = Complex.Gammaℝ (s + (χ.parity : ℂ)) := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, χ.parity_of_even he, Nat.cast_zero, add_zero]
  · rw [ho.gammaFactor_def, χ.parity_of_odd ho, Nat.cast_one]

section CompletedXi

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The **completed Dirichlet $\xi$-function** $\xi(s, \chi) := q^{(s + a)/2}\Lambda(s, \chi)$,
matching $(q/\pi)^{(s + a)/2}\Gamma((s + a)/2)L(s, \chi)$ off Gamma poles and satisfying
$\xi(1 - s, \chi) = \varepsilon(\chi)\,\xi(s, \chi^{-1})$ globally for primitive $\chi$. -/
noncomputable def completedXi (s : ℂ) : ℂ :=
  (q : ℂ) ^ ((s + (χ.parity : ℂ)) / 2) * χ.completedLFunction s

theorem completedXi_def (s : ℂ) :
    χ.completedXi s = (q : ℂ) ^ ((s + (χ.parity : ℂ)) / 2) * χ.completedLFunction s := (rfl)

/-- Bridge relating `χ.completedXi` to `(TauCeti.LFunctions.dirichletData χ hχ).completed`. -/
theorem completedXi_eq_cpow_mul_dirichletData_completed (hχ : χ.IsPrimitive) (s : ℂ) :
    χ.completedXi s =
      (q : ℂ) ^ ((χ.parity : ℂ) / 2) * (TauCeti.LFunctions.dirichletData χ hχ).completed s := by
  rw [completedXi_def, TauCeti.LFunctions.dirichletData_completed, ← mul_assoc,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  congr 2; ring

/-- At level `q = 1`, `χ.completedXi` coincides with `completedRiemannZeta`. -/
@[simp]
theorem completedXi_modOne (χ : DirichletCharacter ℂ 1) (s : ℂ) :
    χ.completedXi s = completedRiemannZeta s := by
  rw [completedXi_def, Nat.cast_one, Complex.one_cpow, one_mul, completedLFunction_modOne_eq]

/-- Away from poles of `Gamma ((s + χ.parity) / 2)`, `χ.completedXi s` equals the classical formula
`(q / π) ^ ((s + a) / 2) * Gamma ((s + a) / 2) * L(s, χ)`. -/
theorem completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction {s : ℂ}
    (hΓ : Complex.Gamma ((s + (χ.parity : ℂ)) / 2) ≠ 0) :
    χ.completedXi s = ((q : ℂ) / Real.pi) ^ ((s + (χ.parity : ℂ)) / 2) *
      Complex.Gamma ((s + (χ.parity : ℂ)) / 2) * χ.LFunction s := by
  have h0 : s ≠ 0 ∨ q ≠ 1 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
    rw [χ.parity_of_le_two (by decide), Nat.cast_zero, add_zero, zero_div,
      Complex.Gamma_zero] at hΓ
    exact hΓ rfl
  have hγ : χ.gammaFactor s ≠ 0 := by
    rw [gammaFactor_eq_Gammaℝ_add_parity, Complex.Gammaℝ_def]
    exact mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) hΓ
  have hL : χ.completedLFunction s = χ.LFunction s * χ.gammaFactor s := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s h0, div_mul_cancel₀ _ hγ]
  have hdiv : ((q : ℂ) / Real.pi) ^ ((s + (χ.parity : ℂ)) / 2) =
      (q : ℂ) ^ ((s + (χ.parity : ℂ)) / 2) * (Real.pi : ℂ) ^ (-(s + (χ.parity : ℂ)) / 2) := by
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hπne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero hqne hπne), Complex.cpow_def_of_ne_zero hqne,
      Complex.cpow_def_of_ne_zero hπne, ← Complex.exp_add, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_log (div_pos hqpos Real.pi_pos).le,
      ← Complex.ofReal_log hqpos.le, ← Complex.ofReal_log Real.pi_pos.le,
      Real.log_div hqpos.ne' Real.pi_pos.ne']
    congr 1; push_cast; ring
  rw [completedXi_def, hL, gammaFactor_eq_Gammaℝ_add_parity, Complex.Gammaℝ_def, hdiv]; ring

/-- On the positive half-plane `0 < s.re`, `χ.completedXi s` equals the classical formula. -/
theorem completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    χ.completedXi s = ((q : ℂ) / Real.pi) ^ ((s + (χ.parity : ℂ)) / 2) *
      Complex.Gamma ((s + (χ.parity : ℂ)) / 2) * χ.LFunction s :=
  χ.completedXi_eq_div_pi_cpow_mul_Gamma_mul_LFunction <| Complex.Gamma_ne_zero_of_re_pos <| by
    have hp : (0 : ℝ) ≤ χ.parity := Nat.cast_nonneg _
    simp only [div_ofNat_re, add_re, natCast_re]; linarith

/-- **Global functional equation of `completedXi` (`1 - s` form)** for primitive `χ`. -/
theorem completedXi_one_sub {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (s : ℂ) :
    χ.completedXi (1 - s) = χ.rootNumber * χ⁻¹.completedXi s := by
  have hpow : (q : ℂ) ^ ((1 - s + (χ.parity : ℂ)) / 2) * (q : ℂ) ^ (s - 1 / 2) =
      (q : ℂ) ^ ((s + (χ.parity : ℂ)) / 2) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]; congr 1; ring
  rw [completedXi_def, hχ.completedLFunction_one_sub s, completedXi_def, parity_inv]
  linear_combination χ.rootNumber * χ⁻¹.completedLFunction s * hpow

/-- **Global functional equation of `completedXi` (`s` form)** for primitive `χ`. -/
theorem completedXi_eq_rootNumber_mul_one_sub {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (s : ℂ) : χ.completedXi s = χ.rootNumber * χ⁻¹.completedXi (1 - s) := by
  simpa [sub_sub_cancel] using completedXi_one_sub hχ (1 - s)

/-- Self-dual specialization of `completedXi_one_sub` when `χ⁻¹ = χ`. -/
theorem completedXi_one_sub_of_inv_eq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hinv : χ⁻¹ = χ) (s : ℂ) : χ.completedXi (1 - s) = χ.rootNumber * χ.completedXi s := by
  simpa [hinv] using completedXi_one_sub hχ s

/-- Conjugation symmetry of `completedXi` away from poles. -/
theorem completedXi_inv_conj {s : ℂ} (h0 : s ≠ 0 ∨ q ≠ 1) (h1 : s ≠ 1 ∨ χ ≠ 1) :
    χ⁻¹.completedXi s = conj (χ.completedXi (conj s)) := by
  have hpow : conj ((q : ℂ) ^ ((conj s + (χ.parity : ℂ)) / 2)) =
      (q : ℂ) ^ ((s + (χ.parity : ℂ)) / 2) := by
    simpa [map_div₀, map_add, map_natCast, map_ofNat, Complex.conj_conj] using
      (TauCeti.ofReal_cpow_conj (Nat.cast_nonneg q) ((conj s + (χ.parity : ℂ)) / 2)).symm
  rw [completedXi_def, completedXi_def, parity_inv, map_mul, hpow,
    χ.completedLFunction_inv_conj h0 h1]

/-- For every nonprincipal Dirichlet character `χ ≠ 1`, `χ.completedXi` is entire. -/
theorem differentiable_completedXi {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    Differentiable ℂ χ.completedXi :=
  (((differentiable_id.add_const _).div_const 2).const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))).mul
    (DirichletCharacter.differentiable_completedLFunction hne)

end CompletedXi

/-! ### Generalized Riemann–Siegel $\theta$-function and generalized Gram points -/

section Theta

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The **generalized Riemann–Siegel $\theta$-function** for `χ` modulo `q`:
$\theta(t, \chi) := \mathrm{Im}(\mathrm{logGamma}(1/4 + a(\chi)/2 + it/2)) - \frac{t}{2}\log(\pi/q)
- \frac{1}{2}\arg\varepsilon(\chi)$. -/
noncomputable def riemannSiegelTheta (t : ℝ) : ℝ :=
  (TauCeti.logGamma ((1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + (t / 2 : ℂ) * I)).im -
    t / 2 * Real.log (Real.pi / q) - (1 / 2) * Complex.arg χ.rootNumber

theorem riemannSiegelTheta_def (t : ℝ) :
    χ.riemannSiegelTheta t =
      (TauCeti.logGamma ((1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + (t / 2 : ℂ) * I)).im -
        t / 2 * Real.log (Real.pi / q) - (1 / 2) * Complex.arg χ.rootNumber := (rfl)

/-- Value of `χ.riemannSiegelTheta` at `t = 0`. -/
theorem riemannSiegelTheta_zero :
    χ.riemannSiegelTheta 0 = -(1 / 2) * Complex.arg χ.rootNumber := by
  rw [riemannSiegelTheta_def, show (1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + ((0 : ℝ) / 2 : ℂ) * I =
      ((1 / 4 + (χ.parity : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    TauCeti.logGamma_ofReal (by positivity), ofReal_im]; ring

/-- Negation symmetry: `θ(-t, χ) = -θ(t, χ) - arg(rootNumber χ)`. -/
theorem riemannSiegelTheta_neg (t : ℝ) :
    χ.riemannSiegelTheta (-t) = -χ.riemannSiegelTheta t - Complex.arg χ.rootNumber := by
  rw [riemannSiegelTheta_def, riemannSiegelTheta_def]
  have hconj : (1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + ((-t : ℝ) / 2 : ℂ) * I =
      conj ((1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + (t / 2 : ℂ) * I) := by
    simp [Complex.ext_iff, map_div₀, map_ofNat]; ring
  have hslit : (1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + (t / 2 : ℂ) * I ∈ slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hp : (0 : ℝ) ≤ χ.parity := Nat.cast_nonneg _
    simp only [add_re, div_ofNat_re, one_re, natCast_re, mul_I_re]; norm_num; linarith
  rw [hconj, logGamma_conj hslit, conj_im]; ring

/-- When `χ.rootNumber = 1`, `χ.riemannSiegelTheta` is an odd function. -/
theorem riemannSiegelTheta_neg_of_rootNumber_eq_one (hε : χ.rootNumber = 1) (t : ℝ) :
    χ.riemannSiegelTheta (-t) = -χ.riemannSiegelTheta t := by
  rw [riemannSiegelTheta_neg, hε, Complex.arg_one, sub_zero]

/-- When `χ.rootNumber = 1`, `χ.riemannSiegelTheta 0 = 0`. -/
theorem riemannSiegelTheta_zero_of_rootNumber_eq_one (hε : χ.rootNumber = 1) :
    χ.riemannSiegelTheta 0 = 0 := by rw [riemannSiegelTheta_zero, hε, Complex.arg_one, mul_zero]

/-- `χ.riemannSiegelTheta` is everywhere real-differentiable. -/
theorem differentiable_riemannSiegelTheta : Differentiable ℝ χ.riemannSiegelTheta := by
  set σ : ℝ := 1 / 4 + (χ.parity : ℝ) / 2
  rw [show χ.riemannSiegelTheta = fun t : ℝ ↦
      (TauCeti.logGamma ((σ : ℂ) + (t / 2 : ℂ) * I)).im - t / 2 * Real.log (Real.pi / q) -
        (1 / 2) * Complex.arg χ.rootNumber by
      ext t; rw [riemannSiegelTheta_def, show (σ : ℂ) = 1 / 4 + (χ.parity : ℂ) / 2 by simp [σ]]]
  exact ((differentiable_im_logGamma_vertical (by positivity : 0 < σ)).sub
    ((differentiable_id.div_const 2).mul_const _)).sub_const _

/-- `χ.riemannSiegelTheta` is everywhere continuous. -/
theorem continuous_riemannSiegelTheta : Continuous χ.riemannSiegelTheta :=
  χ.differentiable_riemannSiegelTheta.continuous

/-- **Branch-cut-free polar identity for primitive Dirichlet $L$-functions**:
$e^{i\theta(t, \chi)}\,L(1/2 + it, \chi) = Z_\chi(t)$ via
`(TauCeti.LFunctions.dirichletData χ hχ).hardyZ`, valid for all primitive `χ` (including `-1`). -/
theorem exp_I_riemannSiegelTheta_mul_LFunction (hχ : χ.IsPrimitive) (t : ℝ) :
    Complex.exp (I * (χ.riemannSiegelTheta t : ℂ)) * χ.LFunction (1 / 2 + t * I) =
      (hardyZ (TauCeti.LFunctions.dirichletData χ hχ) t : ℂ) := by
  set s : ℂ := 1 / 2 + t * I
  set σ : ℝ := 1 / 4 + (χ.parity : ℝ) / 2
  set q14 : ℝ := (q : ℝ) ^ (1 / 4 : ℝ)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hp : (TauCeti.LFunctions.dirichletData χ hχ).polarOrder s = 0 := by
    rw [TauCeti.LFunctions.dirichletData_polarOrder]; split_ifs
    · rw [add_apply, Finsupp.single_eq_of_ne (by norm_num [s, Complex.ext_iff]),
        Finsupp.single_eq_of_ne (by norm_num [s, Complex.ext_iff]), add_zero]
    · rfl
  have hε_norm : ‖χ.rootNumber‖ = 1 := DirichletCharacter.norm_rootNumber hχ
  have hroot : rootPhase (TauCeti.LFunctions.dirichletData χ hχ) =
      Complex.exp (I * (-(1 / 2 * Complex.arg χ.rootNumber) : ℝ)) := by
    rw [dirichletData_rootPhase,
      Complex.cpow_def_of_ne_zero (norm_ne_zero_iff.mp (hε_norm.trans_ne one_ne_zero)),
      Complex.log, hε_norm, Real.log_one, ofReal_zero, zero_add]
    congr 1; push_cast; ring
  have hq_phase : (q : ℂ) ^ (s / 2) / (q14 : ℂ) = Complex.exp (I * (t / 2 * Real.log q : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)),
      show q14 = Real.exp (Real.log (q : ℝ) * (1 / 4)) from Real.rpow_def_of_pos hqpos _,
      Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hqpos.le]
    congr 1; simp only [s, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_one]; ring
  have hL : χ.completedLFunction s = χ.gammaFactor s * χ.LFunction s := by
    rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl (by norm_num [s, Complex.ext_iff])),
      mul_div_cancel₀ _ (χ.gammaFactor_ne_zero_of_re_pos (by simp [s]))]
  have hγ_phase : χ.gammaFactor s / (‖χ.gammaFactor s‖ : ℂ) =
      Complex.exp (I * (((TauCeti.logGamma ((1 / 4 : ℂ) + (χ.parity : ℂ) / 2 +
        (t / 2 : ℂ) * I)).im - t / 2 * Real.log Real.pi : ℝ) : ℂ)) := by
    rw [gammaFactor_eq_Gammaℝ_add_parity,
      show s + (χ.parity : ℂ) = (2 * σ : ℂ) + t * I by simp only [σ, s]; push_cast; ring,
      gammaR_div_norm_eq_exp_I (by positivity : 0 < σ) t]
    congr 4; simp only [σ]; push_cast; ring
  rw [ofReal_hardyZ
      (TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ) hp,
    TauCeti.LFunctions.dirichletData_completed, TauCeti.LFunctions.dirichletData_conductor,
    PNat.mk_coe, TauCeti.LFunctions.dirichletData_gammaFactor, Complex.ofReal_mul, hL]
  calc Complex.exp (I * (χ.riemannSiegelTheta t : ℂ)) * χ.LFunction s
      = (Complex.exp (I * (-(1 / 2 * Complex.arg χ.rootNumber) : ℝ)) *
          Complex.exp (I * (t / 2 * Real.log q : ℝ)) *
          Complex.exp (I * (((TauCeti.logGamma ((1 / 4 : ℂ) + (χ.parity : ℂ) / 2 +
            (t / 2 : ℂ) * I)).im - t / 2 * Real.log Real.pi : ℝ) : ℂ))) * χ.LFunction s := by
        congr 1; rw [← Complex.exp_add, ← Complex.exp_add, riemannSiegelTheta_def,
          Real.log_div Real.pi_pos.ne' hqpos.ne']; congr 1; push_cast; ring
    _ = (rootPhase (TauCeti.LFunctions.dirichletData χ hχ) * ((q : ℂ) ^ (s / 2) / (q14 : ℂ)) *
          (χ.gammaFactor s / (‖χ.gammaFactor s‖ : ℂ))) * χ.LFunction s := by
        rw [hroot, hq_phase, hγ_phase]
    _ = (rootPhase (TauCeti.LFunctions.dirichletData χ hχ) *
          ((q : ℂ) ^ (s / 2) * (χ.gammaFactor s * χ.LFunction s))) /
          ((q14 : ℂ) * (‖χ.gammaFactor s‖ : ℂ)) := by ring

/-- **Inverted polar decomposition**: $L(1/2 + it, \chi) = e^{-i\theta(t, \chi)}\,Z_\chi(t)$. -/
theorem LFunction_criticalLine_eq (hχ : χ.IsPrimitive) (t : ℝ) :
    χ.LFunction (1 / 2 + t * I) = Complex.exp (-I * (χ.riemannSiegelTheta t : ℂ)) *
      (hardyZ (TauCeti.LFunctions.dirichletData χ hχ) t : ℂ) := by
  rw [← χ.exp_I_riemannSiegelTheta_mul_LFunction hχ t, ← mul_assoc, ← Complex.exp_add,
    show -I * (χ.riemannSiegelTheta t : ℂ) + I * (χ.riemannSiegelTheta t : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul]

/-- Reality of $e^{i\theta(t, \chi)}\,L(1/2 + it, \chi)$ on the critical line. -/
theorem im_exp_I_riemannSiegelTheta_mul_LFunction (hχ : χ.IsPrimitive) (t : ℝ) :
    (Complex.exp (I * (χ.riemannSiegelTheta t : ℂ)) * χ.LFunction (1 / 2 + t * I)).im = 0 := by
  rw [χ.exp_I_riemannSiegelTheta_mul_LFunction hχ t, ofReal_im]

/-- A real height `g` is a **generalized Gram point of index `m : ℤ`** for `χ` if
`χ.riemannSiegelTheta g = m * π`. -/
def IsGramPoint (m : ℤ) (g : ℝ) : Prop := χ.riemannSiegelTheta g = (m : ℝ) * Real.pi

theorem isGramPoint_def (m : ℤ) (g : ℝ) :
    χ.IsGramPoint m g = (χ.riemannSiegelTheta g = (m : ℝ) * Real.pi) := (rfl)

@[simp, grind =]
theorem isGramPoint_iff (m : ℤ) (g : ℝ) :
    χ.IsGramPoint m g ↔ χ.riemannSiegelTheta g = (m : ℝ) * Real.pi := Iff.rfl

/-- At a generalized Gram point of index `m`, `exp (I * χ.riemannSiegelTheta g) = (-1) ^ m`. -/
theorem exp_I_riemannSiegelTheta_of_isGramPoint {m : ℤ} {g : ℝ} (hg : χ.IsGramPoint m g) :
    Complex.exp (I * (χ.riemannSiegelTheta g : ℂ)) = (-1 : ℂ) ^ m := by
  rw [(χ.isGramPoint_iff m g).mp hg]; exact exp_I_mul_int_mul_pi m

/-- At a generalized Gram point of index `m`, `L(1/2 + ig, χ) = (-1)^m * Z_χ(g)`. -/
theorem LFunction_of_isGramPoint (hχ : χ.IsPrimitive) {m : ℤ} {g : ℝ} (hg : χ.IsGramPoint m g) :
    χ.LFunction (1 / 2 + g * I) =
      (((-1 : ℝ) ^ m * hardyZ (TauCeti.LFunctions.dirichletData χ hχ) g : ℝ) : ℂ) := by
  rw [χ.LFunction_criticalLine_eq hχ g,
    show -I * (χ.riemannSiegelTheta g : ℂ) = -(I * (χ.riemannSiegelTheta g : ℂ)) by ring,
    Complex.exp_neg, χ.exp_I_riemannSiegelTheta_of_isGramPoint hg, ← zpow_neg, neg_one_zpow_neg]
  push_cast; rfl

/-- At a generalized Gram point, `L(1/2 + ig, χ)` is real (zero imaginary part). -/
theorem im_LFunction_eq_zero_of_isGramPoint (hχ : χ.IsPrimitive) {m : ℤ} {g : ℝ}
    (hg : χ.IsGramPoint m g) : (χ.LFunction (1 / 2 + g * I)).im = 0 := by
  rw [χ.LFunction_of_isGramPoint hχ hg, ofReal_im]

/-- At a generalized Gram point of index `m`, `Re(L(1/2 + ig, χ)) = (-1)^m * Z_χ(g)`. -/
theorem re_LFunction_of_isGramPoint (hχ : χ.IsPrimitive) {m : ℤ} {g : ℝ}
    (hg : χ.IsGramPoint m g) :
    (χ.LFunction (1 / 2 + g * I)).re =
      (-1 : ℝ) ^ m * hardyZ (TauCeti.LFunctions.dirichletData χ hχ) g := by
  rw [χ.LFunction_of_isGramPoint hχ hg, ofReal_re]

/-- **Generalized Gram's law sign-change detection**: consecutive Gram points with the same strict
sign of `Re(L(1/2 + ig, χ))` enclose a critical-line zero of `L(s, χ)`. -/
theorem exists_LFunction_zero_Ioo_of_isGramPoint (hχ : χ.IsPrimitive) {m : ℤ} {g₁ g₂ : ℝ}
    (hlt : g₁ < g₂) (hg₁ : χ.IsGramPoint m g₁) (hg₂ : χ.IsGramPoint (m + 1) g₂)
    (hsign : 0 < (χ.LFunction (1 / 2 + g₁ * I)).re * (χ.LFunction (1 / 2 + g₂ * I)).re) :
    ∃ t ∈ Set.Ioo g₁ g₂, χ.LFunction (1 / 2 + t * I) = 0 := by
  rw [χ.re_LFunction_of_isGramPoint hχ hg₁, χ.re_LFunction_of_isGramPoint hχ hg₂] at hsign
  obtain ⟨t, ht, hz⟩ := exists_zero_Ioo_of_gram_sign
    (continuous_dirichletData_hardyZ χ hχ) hlt hsign
  exact ⟨t, ht, (dirichletData_hardyZ_eq_zero_iff χ hχ t).mp hz⟩

/-- Any Gram point of index `m` is strictly disjoint from index `m + 1`. -/
theorem not_isGramPoint_add_one {m : ℤ} {g : ℝ} (hg : χ.IsGramPoint m g) :
    ¬ χ.IsGramPoint (m + 1) g := fun h ↦ by
  rw [isGramPoint_iff] at hg h
  have : ((m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * Real.pi := h.symm.trans hg
  push_cast at this; linarith [Real.pi_pos]

/-! ### Explicit Stirling vertical asymptotics and existence of Gram points -/

/-- **Uniform Stirling vertical asymptotic for `χ.riemannSiegelTheta`**: error `≤ 5 / t` for every
`t > 0`, uniformly in `q ≥ 1` and `χ`. -/
theorem abs_riemannSiegelTheta_sub_asymp_le {t : ℝ} (ht : 0 < t) :
    |χ.riemannSiegelTheta t -
      ((t / 2) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) +
        (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber)| ≤
      5 / t := by
  set σ : ℝ := 1 / 4 + (χ.parity : ℝ) / 2
  set z : ℂ := (σ : ℂ) + (t / 2 : ℂ) * I
  have hp_le : (χ.parity : ℝ) ≤ 1 := by exact_mod_cast χ.parity_le_one
  have hp_nn : (0 : ℝ) ≤ χ.parity := Nat.cast_nonneg _
  have hσ_pos : 0 < σ := by simp only [σ]; linarith
  have hσ_le : σ ≤ 3 / 4 := by simp only [σ]; linarith
  have hσ_sub : |σ - 1 / 2| = 1 / 4 := by
    rcases (show χ.parity = 0 ∨ χ.parity = 1 by have := χ.parity_le_one; omega) with h | h <;>
      (simp only [σ, h, Nat.cast_zero, Nat.cast_one]; norm_num)
  have hz_re : z.re = σ := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz_re; linarith
  have hst : ‖TauCeti.logGamma z -
      ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))‖ ≤ 2 / ‖z‖ := by
    rw [← TauCeti.stirlingRemainder_def]
    calc ‖TauCeti.stirlingRemainder z‖
        ≤ 1 / (6 * ‖z‖) :=
          (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (by linarith [hz_re]) hz_ne).le
      _ ≤ 12 / (6 * ‖z‖) := by gcongr; norm_num
      _ = 2 / ‖z‖ := by ring
  have hst_im : |(TauCeti.logGamma z).im -
      ((σ - 1 / 2) * z.arg + (t / 2) * Real.log ‖z‖ - t / 2)| ≤ 4 / t := by
    have hre_im : (TauCeti.logGamma z -
        ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))).im =
        (TauCeti.logGamma z).im - ((σ - 1 / 2) * z.arg + (t / 2) * Real.log ‖z‖ - t / 2) := by
      simp only [sub_im, add_im, mul_im, Complex.log_re, Complex.log_im, ofReal_im, div_ofNat_im,
        one_im, hz_re, hz_im, sub_re, div_ofNat_re, one_re, zero_div, sub_zero, add_zero]
    have hz_ge : t / 2 ≤ ‖z‖ := by
      simpa [hz_im, abs_of_pos (by linarith : 0 < t / 2)] using Complex.abs_im_le_norm z
    calc _ = |(TauCeti.logGamma z - ((z - 1 / 2) * Complex.log z - z +
          ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))).im| := by rw [hre_im]
      _ ≤ ‖TauCeti.logGamma z - ((z - 1 / 2) * Complex.log z - z +
          ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))‖ := Complex.abs_im_le_norm _
      _ ≤ 2 / ‖z‖ := hst
      _ ≤ 2 / (t / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hz_ge
      _ = 4 / t := by ring
  have harg_err : |z.arg - Real.pi / 2| ≤ 2 * σ / t := by
    have htan : Real.tan z.arg = z.im / z.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne]
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne; field_simp
    have harg_eq : z.arg = Real.arctan (z.im / z.re) := (Real.arctan_eq_of_tan_eq htan
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hz_re]))))).symm
    rw [harg_eq, hz_re, hz_im]
    have hinv := Real.arctan_inv_of_pos (show 0 < (t / 2) / σ by positivity)
    rw [inv_div, show σ / (t / 2) = 2 * σ / t by ring] at hinv
    rw [show Real.arctan ((t / 2) / σ) - Real.pi / 2 = -Real.arctan (2 * σ / t) by linarith,
      abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]
    exact arctan_le_self_of_nonneg (by positivity)
  have hnorm_err : |(t / 2) * (Real.log ‖z‖ - Real.log (t / 2))| ≤ σ ^ 2 / t := by
    have hsq : ‖z‖ ^ 2 = (t / 2) ^ 2 * (1 + 4 * σ ^ 2 / t ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]; field_simp; ring
    have hlog_eq : Real.log ‖z‖ - Real.log (t / 2) =
        (1 / 2) * Real.log (1 + 4 * σ ^ 2 / t ^ 2) := by
      have h1 : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by rw [Real.log_pow]; norm_num
      have h2 : Real.log ((t / 2) ^ 2 * (1 + 4 * σ ^ 2 / t ^ 2)) =
          2 * Real.log (t / 2) + Real.log (1 + 4 * σ ^ 2 / t ^ 2) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      rw [hsq] at h1; linarith
    have hlog_nn : 0 ≤ Real.log (1 + 4 * σ ^ 2 / t ^ 2) :=
      Real.log_nonneg (by linarith [show 0 ≤ 4 * σ ^ 2 / t ^ 2 by positivity])
    have hlog_le : Real.log (1 + 4 * σ ^ 2 / t ^ 2) ≤ 4 * σ ^ 2 / t ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * σ ^ 2 / t ^ 2 by positivity)]
    rw [hlog_eq, abs_of_nonneg (by positivity)]
    calc t / 2 * (1 / 2 * Real.log (1 + 4 * σ ^ 2 / t ^ 2))
        ≤ t / 2 * (1 / 2 * (4 * σ ^ 2 / t ^ 2)) := by gcongr
      _ = σ ^ 2 / t := by field_simp; ring
  have hlog_main : Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) =
      Real.log (t / 2) - 1 - Real.log (Real.pi / q) := by
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hqpos.ne' ht.ne',
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_mul two_ne_zero Real.pi_pos.ne',
      Real.log_exp, Real.log_div ht.ne' two_ne_zero, Real.log_div Real.pi_pos.ne' hqpos.ne']; ring
  have hdecomp : χ.riemannSiegelTheta t -
      ((t / 2) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) +
        (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber) =
      ((TauCeti.logGamma z).im - ((σ - 1 / 2) * z.arg + (t / 2) * Real.log ‖z‖ - t / 2)) +
      (σ - 1 / 2) * (z.arg - Real.pi / 2) + (t / 2) * (Real.log ‖z‖ - Real.log (t / 2)) := by
    rw [riemannSiegelTheta_def, show (1 / 4 : ℂ) + (χ.parity : ℂ) / 2 + (t / 2 : ℂ) * I = z by
      simp only [z, σ]; push_cast; ring, hlog_main]; simp only [σ]; ring
  have hterm2 : |(σ - 1 / 2) * (z.arg - Real.pi / 2)| ≤ 3 / (8 * t) := by
    rw [abs_mul, hσ_sub]
    calc (1 / 4 : ℝ) * |z.arg - Real.pi / 2| ≤ (1 / 4 : ℝ) * (2 * σ / t) := by gcongr
      _ ≤ (1 / 4 : ℝ) * (2 * (3 / 4) / t) := by gcongr
      _ = 3 / (8 * t) := by ring
  have hterm3 : σ ^ 2 / t ≤ 9 / (16 * t) :=
    calc σ ^ 2 / t ≤ (3 / 4 : ℝ) ^ 2 / t := by gcongr
      _ = 9 / (16 * t) := by ring
  rw [hdecomp]
  calc _ ≤ |(TauCeti.logGamma z).im - ((σ - 1 / 2) * z.arg + (t / 2) * Real.log ‖z‖ - t / 2)| +
        |(σ - 1 / 2) * (z.arg - Real.pi / 2)| + |(t / 2) * (Real.log ‖z‖ - Real.log (t / 2))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 4 / t + 3 / (8 * t) + 9 / (16 * t) :=
      add_le_add (add_le_add hst_im hterm2) (hnorm_err.trans hterm3)
    _ = (79 / 16 : ℝ) / t := by ring
    _ ≤ 5 / t := div_le_div_of_nonneg_right (by norm_num) ht.le

/-- Existential form of the Stirling vertical asymptotic for `χ.riemannSiegelTheta` on `[1, ∞)`. -/
theorem exists_abs_riemannSiegelTheta_sub_asymp_le :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |χ.riemannSiegelTheta t -
        ((t / 2) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) +
          (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber)| ≤ C / t :=
  ⟨5, fun _ ht ↦ χ.abs_riemannSiegelTheta_sub_asymp_le (by linarith)⟩

/-- Big-$O$ form of the Stirling vertical asymptotic: error is `O(t⁻¹)` as `t → +∞`. -/
theorem isBigO_riemannSiegelTheta_sub_asymp :
    (fun t : ℝ ↦ χ.riemannSiegelTheta t -
      ((t / 2) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) +
        (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber))
      =O[atTop] (fun t : ℝ ↦ t⁻¹) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_mul_inv]
  exact χ.abs_riemannSiegelTheta_sub_asymp_le ht

/-- Limit form of the Stirling vertical asymptotic: error tends to `0` as `t → +∞`. -/
theorem tendsto_riemannSiegelTheta_sub_asymp_atTop :
    Tendsto (fun t : ℝ ↦ χ.riemannSiegelTheta t -
      ((t / 2) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) +
        (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id (a := (5 : ℝ)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact χ.abs_riemannSiegelTheta_sub_asymp_le ht

/-- `χ.riemannSiegelTheta t → +∞` as `t → +∞`. -/
theorem tendsto_riemannSiegelTheta_atTop : Tendsto χ.riemannSiegelTheta atTop atTop := by
  set c : ℝ := (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
      (tendsto_const_nhds (x := c - 1)))
  filter_upwards [eventually_gt_atTop (max (5 : ℝ) (2 * Real.pi * Real.exp 1 * Real.exp 1 / q))]
    with t ht
  have ht5 : 5 < t := (le_max_left _ _).trans_lt ht
  have ht0 : 0 < t := by linarith
  have hlog_ge : 1 ≤ Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) := by
    have hdiv : Real.exp 1 ≤ (q : ℝ) * t / (2 * Real.pi * Real.exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hqpos).mp ((le_max_right _ _).trans_lt ht)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hdiv
  have herr := (abs_le.mp (χ.abs_riemannSiegelTheta_sub_asymp_le ht0)).1
  have h5t : 5 / t ≤ 1 := (div_le_one ht0).mpr ht5.le
  have hmul : t / 2 ≤ t / 2 * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) := by
    simpa using mul_le_mul_of_nonneg_left hlog_ge (by linarith : 0 ≤ t / 2)
  dsimp only [c, id_eq] at herr ⊢; linarith

/-- `χ.riemannSiegelTheta t → -∞` as `t → -∞`. -/
theorem tendsto_riemannSiegelTheta_atBot : Tendsto χ.riemannSiegelTheta atBot atBot :=
  ((tendsto_neg_atTop_atBot.comp
    (χ.tendsto_riemannSiegelTheta_atTop.comp tendsto_neg_atBot_atTop)).atBot_add
    (tendsto_const_nhds (x := -Complex.arg χ.rootNumber))).congr fun t ↦ by
      have := χ.riemannSiegelTheta_neg (-t); rw [neg_neg] at this
      simp only [Function.comp_apply]; linarith

/-- If `m n → +∞` and `g n` are eventually `χ`-Gram points of index `m n`, then `g n → +∞`. -/
theorem tendsto_atTop_of_isGramPoint {m : ℕ → ℤ} {g : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) : Tendsto g atTop atTop := by
  rw [tendsto_atTop]; intro R
  obtain ⟨L, hL⟩ := eventually_atBot.mp (χ.tendsto_riemannSiegelTheta_atBot.eventually_le_atBot 0)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (min_le_right L R))
    χ.continuous_riemannSiegelTheta.continuousOn
  set B : ℝ := max 0 (χ.riemannSiegelTheta x)
  have hbdd : ∀ t ≤ R, χ.riemannSiegelTheta t ≤ B := fun t ht ↦ by
    by_cases hta : t ≤ min L R
    · exact (hL t (hta.trans (min_le_left L R))).trans (le_max_left _ _)
    · exact (isMaxOn_iff.mp hx t ⟨le_of_not_ge hta, ht⟩).trans (le_max_right _ _)
  filter_upwards [hgram,
    ((tendsto_intCast_atTop_atTop.comp hm).atTop_mul_const Real.pi_pos).eventually_gt_atTop B]
    with n hgn hBn
  rw [isGramPoint_iff] at hgn; simp only [Function.comp_apply] at hBn
  by_contra hlt; linarith [hbdd (g n) (le_of_not_ge hlt)]

/-- **Existence of strictly increasing positive sequences of generalized Gram points** for every
Dirichlet character `χ` modulo `q ≥ 1`. -/
theorem exists_strictMono_isGramPoint :
    ∃ M₀ : ℕ, ∃ g : ℕ → ℝ, StrictMono g ∧ (∀ n, 0 < g n) ∧ Tendsto g atTop atTop ∧
      ∀ n : ℕ, χ.IsGramPoint ((M₀ : ℤ) + n) (g n) := by
  have hstep : ∀ (a y : ℝ), χ.riemannSiegelTheta a < y →
      ∃ c : ℝ, a < c ∧ χ.riemannSiegelTheta c = y := fun a y hay ↦ by
    obtain ⟨B, hB⟩ := eventually_atTop.mp (χ.tendsto_riemannSiegelTheta_atTop.eventually_gt_atTop y)
    obtain ⟨c, hc, hθc⟩ := intermediate_value_Icc
      (by linarith [le_max_left (a + 1) B] : a ≤ max (a + 1) B)
      χ.continuous_riemannSiegelTheta.continuousOn
      ⟨hay.le, (hB (max (a + 1) B) (le_max_right _ _)).le⟩
    exact ⟨c, lt_of_le_of_ne hc.1 (by rintro rfl; exact hay.ne hθc), hθc⟩
  set M₀ : ℕ := ⌊max 0 (χ.riemannSiegelTheta 0 / Real.pi)⌋₊ + 1
  have hM₀ : χ.riemannSiegelTheta 0 < (M₀ : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans_lt
      (by simpa [M₀] using Nat.lt_floor_add_one (max 0 (χ.riemannSiegelTheta 0 / Real.pi))))
  let g0_ex := hstep 0 ((M₀ : ℝ) * Real.pi) hM₀
  let next : ∀ (n : ℕ) (a : ℝ), χ.riemannSiegelTheta a = ((M₀ + n : ℕ) : ℝ) * Real.pi →
      {c : ℝ // a < c ∧ χ.riemannSiegelTheta c = ((M₀ + (n + 1) : ℕ) : ℝ) * Real.pi} :=
    fun n a ha ↦
      have hlt : χ.riemannSiegelTheta a < ((M₀ + (n + 1) : ℕ) : ℝ) * Real.pi := by
        rw [ha]; push_cast; linarith [Real.pi_pos]
      ⟨Classical.choose (hstep a _ hlt), Classical.choose_spec (hstep a _ hlt)⟩
  let seq : ∀ n : ℕ, {r : ℝ // 0 < r ∧ χ.riemannSiegelTheta r = ((M₀ + n : ℕ) : ℝ) * Real.pi} :=
    fun n ↦ Nat.recOn n ⟨Classical.choose g0_ex, by
      have hs := Classical.choose_spec g0_ex; exact ⟨hs.1, by simpa using hs.2⟩⟩
      fun k ih ↦
        let s := next k ih.val ih.property.2
        ⟨s.val, ih.property.1.trans s.property.1, s.property.2⟩
  let g : ℕ → ℝ := fun n ↦ (seq n).val
  have hg_gram : ∀ n : ℕ, χ.IsGramPoint ((M₀ : ℤ) + n) (g n) := fun n ↦ by
    rw [isGramPoint_iff]; push_cast; simpa [g] using (seq n).property.2
  exact ⟨M₀, g,
    strictMono_nat_of_lt_succ fun n ↦ (next n (seq n).val (seq n).property.2).property.1,
    fun n ↦ (seq n).property.1, χ.tendsto_atTop_of_isGramPoint
      (tendsto_atTop_add_const_left atTop (M₀ : ℤ) (tendsto_natCast_atTop_atTop (R := ℤ)))
      (.of_forall hg_gram), hg_gram⟩

/-- Positive witness: every Dirichlet character has a positive generalized Gram point. -/
theorem exists_pos_isGramPoint : ∃ m : ℤ, ∃ g : ℝ, 0 < g ∧ χ.IsGramPoint m g := by
  obtain ⟨M₀, g, -, hpos, -, hgram⟩ := χ.exists_strictMono_isGramPoint
  exact ⟨M₀, g 0, hpos 0, by simpa using hgram 0⟩

/-- Concrete `[Nontrivial]` witness at modulus `q = 4`: `ZMod.χ₄` lifted to `ℂ` is primitive, odd
(`parity = 1`), and admits both a positive Gram point and a non-Gram index at the same height. -/
theorem exists_nontrivial_isGramPoint_and_not :
    ∃ χ : DirichletCharacter ℂ 4, χ.IsPrimitive ∧ χ.parity = 1 ∧
      ∃ m : ℤ, ∃ g : ℝ, 0 < g ∧ χ.IsGramPoint m g ∧ ¬ χ.IsGramPoint (m + 1) g := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have h1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  have hχ : χ.IsPrimitive := (DirichletCharacter.isPrimitive_def χ).mpr
    (DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three χ <| by
      rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply]; norm_num [h1, h3])
  have hodd : χ.Odd := by
    change χ (-1 : ZMod 4) = -1
    rw [show (-1 : ZMod 4) = (3 : ZMod 4) by decide, MulChar.ringHomComp_apply, h3]; norm_num
  obtain ⟨m, g, hg_pos, hg⟩ := χ.exists_pos_isGramPoint
  exact ⟨χ, hχ, χ.parity_of_odd hodd, m, g, hg_pos, hg, χ.not_isGramPoint_add_one hg⟩

end Theta

/-! ### Asymptotic recovery and uniqueness from generalized Gram points -/

section Recovery

/-- Closed-form Stirling estimator `2πe · exp(2mπ / g) / g` for the modulus `q`. -/
noncomputable def gramModulusEstimator (m : ℤ) (g : ℝ) : ℝ :=
  2 * Real.pi * Real.exp 1 * Real.exp (2 * (m : ℝ) * Real.pi / g) / g

theorem gramModulusEstimator_def (m : ℤ) (g : ℝ) :
    gramModulusEstimator m g =
      2 * Real.pi * Real.exp 1 * Real.exp (2 * (m : ℝ) * Real.pi / g) / g := (rfl)

/-- Closed-form Stirling phase estimator `mπ - (g / 2) log(qg / (2πe))`. -/
noncomputable def gramPhaseEstimator (q : ℕ) (m : ℤ) (g : ℝ) : ℝ :=
  (m : ℝ) * Real.pi - (g / 2) * Real.log ((q : ℝ) * g / (2 * Real.pi * Real.exp 1))

theorem gramPhaseEstimator_def (q : ℕ) (m : ℤ) (g : ℝ) :
    gramPhaseEstimator q m g =
      (m : ℝ) * Real.pi - (g / 2) * Real.log ((q : ℝ) * g / (2 * Real.pi * Real.exp 1)) := (rfl)

/-- Closed-form Stirling parity estimator `(4/π) · gramPhaseEstimator q m g + 1/2`. -/
noncomputable def gramParityEstimator (q : ℕ) (m : ℤ) (g : ℝ) : ℝ :=
  (4 / Real.pi) * gramPhaseEstimator q m g + 1 / 2

theorem gramParityEstimator_def (q : ℕ) (m : ℤ) (g : ℝ) :
    gramParityEstimator q m g = (4 / Real.pi) * gramPhaseEstimator q m g + 1 / 2 := (rfl)

private lemma eventually_nat_floor_add_half_eq {f : ℕ → ℝ} {n : ℕ}
    (htend : Tendsto f atTop (𝓝 (n : ℝ))) : ∀ᶠ k in atTop, ⌊f k + 1 / 2⌋₊ = n := by
  filter_upwards [htend.eventually (Ioo_mem_nhds (a := (n : ℝ) - 1 / 2) (b := (n : ℝ) + 1 / 2)
    (by linarith) (by linarith))] with k hk
  rw [Nat.floor_eq_iff (by linarith [hk.1, Nat.cast_nonneg (α := ℝ) n])]
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- **Convergence of `gramPhaseEstimator`** along generalized Gram points with `g n → +∞`. -/
theorem tendsto_gramPhaseEstimator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) :
    Tendsto (fun n ↦ gramPhaseEstimator q (m n) (g n)) atTop
      (𝓝 ((2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber)) := by
  set φ : ℝ := (2 * (χ.parity : ℝ) - 1) * Real.pi / 8 - (1 / 2) * Complex.arg χ.rootNumber
  have hsub : Tendsto (fun n ↦ gramPhaseEstimator q (m n) (g n) - φ) atTop (𝓝 0) := by
    refine (χ.tendsto_riemannSiegelTheta_sub_asymp_atTop.comp hg).congr' ?_
    filter_upwards [hgram] with n hn
    rw [Function.comp_apply, (χ.isGramPoint_iff _ _).mp hn, gramPhaseEstimator_def]
    simp only [φ]; ring
  simpa using hsub.add_const φ

/-- **Convergence of `gramModulusEstimator`** to `q` along generalized Gram points with `g → +∞`
(for arbitrary `χ`, without restricting `χ.rootNumber`). -/
theorem tendsto_gramModulusEstimator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) :
    Tendsto (fun n ↦ gramModulusEstimator (m n) (g n)) atTop (𝓝 (q : ℝ)) := by
  have hexp : Tendsto (fun n ↦ (2 / g n) * gramPhaseEstimator q (m n) (g n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hg).mul (χ.tendsto_gramPhaseEstimator hg hgram)
  have hlim : Tendsto (fun n ↦ (q : ℝ) * Real.exp ((2 / g n) * gramPhaseEstimator q (m n) (g n)))
      atTop (𝓝 (q : ℝ)) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp hexp).const_mul (q : ℝ)
  refine hlim.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with n hn
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have harg : (2 / g n) * gramPhaseEstimator q (m n) (g n) = 2 * (m n : ℝ) * Real.pi / g n -
      Real.log ((q : ℝ) * g n / (2 * Real.pi * Real.exp 1)) := by
    rw [gramPhaseEstimator_def]; field_simp
  rw [harg, Real.exp_sub, Real.exp_log (by positivity : 0 < (q : ℝ) * g n /
    (2 * Real.pi * Real.exp 1)), gramModulusEstimator_def]; field_simp

/-- **Convergence of `gramParityEstimator` (general root number)** to
`χ.parity - (2 / π) * arg(χ.rootNumber)`. -/
theorem tendsto_gramParityEstimator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) :
    Tendsto (fun n ↦ gramParityEstimator q (m n) (g n)) atTop
      (𝓝 ((χ.parity : ℝ) - (2 / Real.pi) * Complex.arg χ.rootNumber)) := by
  have h := ((χ.tendsto_gramPhaseEstimator hg hgram).const_mul (4 / Real.pi)).add_const (1 / 2)
  have hval : (4 / Real.pi) * ((2 * (χ.parity : ℝ) - 1) * Real.pi / 8 -
      (1 / 2) * Complex.arg χ.rootNumber) + 1 / 2 =
      (χ.parity : ℝ) - (2 / Real.pi) * Complex.arg χ.rootNumber := by
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  rw [← hval]; exact h.congr fun n ↦ (gramParityEstimator_def q (m n) (g n)).symm

/-- **Convergence of `gramParityEstimator` when `χ.rootNumber = 1`**: converges to `χ.parity`. -/
theorem tendsto_gramParityEstimator_of_rootNumber_eq_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hε : χ.rootNumber = 1) {m : ℕ → ℤ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) :
    Tendsto (fun n ↦ gramParityEstimator q (m n) (g n)) atTop (𝓝 (χ.parity : ℝ)) := by
  simpa [hε, Complex.arg_one] using χ.tendsto_gramParityEstimator hg hgram

/-- **Eventual exact modulus recovery by rounding**. -/
theorem eventually_floor_gramModulusEstimator_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) :
    ∀ᶠ n in atTop, ⌊gramModulusEstimator (m n) (g n) + 1 / 2⌋₊ = q :=
  eventually_nat_floor_add_half_eq (χ.tendsto_gramModulusEstimator hg hgram)

/-- **Eventual exact parity recovery by rounding** when `χ.rootNumber = 1`. -/
theorem eventually_floor_gramParityEstimator_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hε : χ.rootNumber = 1) {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hgram : ∀ᶠ n in atTop, χ.IsGramPoint (m n) (g n)) :
    ∀ᶠ n in atTop, ⌊gramParityEstimator q (m n) (g n) + 1 / 2⌋₊ = χ.parity :=
  eventually_nat_floor_add_half_eq (χ.tendsto_gramParityEstimator_of_rootNumber_eq_one hε hg hgram)

/-- **Uniqueness of modulus from frequently shared generalized Gram points**. -/
theorem modulus_eq_of_frequently_shared_isGramPoint {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hshared : ∃ᶠ n in atTop, χ₁.IsGramPoint (m n) (g n) ∧ χ₂.IsGramPoint (m n) (g n)) :
    q₁ = q₂ := by
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hshared
  have hg' : Tendsto (g ∘ φ) atTop atTop := hg.comp hφ_mono.tendsto_atTop
  exact Nat.cast_injective (R := ℝ) <| tendsto_nhds_unique
    (χ₁.tendsto_gramModulusEstimator hg' (.of_forall fun k ↦ (hφ k).1))
    (χ₂.tendsto_gramModulusEstimator hg' (.of_forall fun k ↦ (hφ k).2))

/-- **Uniqueness of modulus from eventually shared generalized Gram points**. -/
theorem modulus_eq_of_shared_isGramPoint {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (h1 : ∀ᶠ n in atTop, χ₁.IsGramPoint (m n) (g n))
    (h2 : ∀ᶠ n in atTop, χ₂.IsGramPoint (m n) (g n)) : q₁ = q₂ :=
  modulus_eq_of_frequently_shared_isGramPoint χ₁ χ₂ hg (h1.and h2).frequently

/-- **Uniqueness of parity from frequently shared generalized Gram points** when both characters
have root number `1`. -/
theorem parity_eq_of_frequently_shared_isGramPoint {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hε₁ : χ₁.rootNumber = 1) (hε₂ : χ₂.rootNumber = 1)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hshared : ∃ᶠ n in atTop, χ₁.IsGramPoint (m n) (g n) ∧ χ₂.IsGramPoint (m n) (g n)) :
    χ₁.parity = χ₂.parity := by
  have hq : q₁ = q₂ := modulus_eq_of_frequently_shared_isGramPoint χ₁ χ₂ hg hshared
  subst hq
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hshared
  have hg' : Tendsto (g ∘ φ) atTop atTop := hg.comp hφ_mono.tendsto_atTop
  exact Nat.cast_injective (R := ℝ) <| tendsto_nhds_unique
    (χ₁.tendsto_gramParityEstimator_of_rootNumber_eq_one hε₁ hg' (.of_forall fun k ↦ (hφ k).1))
    (χ₂.tendsto_gramParityEstimator_of_rootNumber_eq_one hε₂ hg' (.of_forall fun k ↦ (hφ k).2))

/-- **Uniqueness of parity from eventually shared generalized Gram points** when both characters
have root number `1`. -/
theorem parity_eq_of_shared_isGramPoint {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hε₁ : χ₁.rootNumber = 1) (hε₂ : χ₂.rootNumber = 1)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (h1 : ∀ᶠ n in atTop, χ₁.IsGramPoint (m n) (g n))
    (h2 : ∀ᶠ n in atTop, χ₂.IsGramPoint (m n) (g n)) : χ₁.parity = χ₂.parity :=
  parity_eq_of_frequently_shared_isGramPoint χ₁ χ₂ hε₁ hε₂ hg (h1.and h2).frequently

/-- **Equivalence of evenness from shared generalized Gram points** with root number `1`. -/
theorem even_iff_of_shared_isGramPoint {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hε₁ : χ₁.rootNumber = 1) (hε₂ : χ₂.rootNumber = 1)
    {m : ℕ → ℤ} {g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (h1 : ∀ᶠ n in atTop, χ₁.IsGramPoint (m n) (g n))
    (h2 : ∀ᶠ n in atTop, χ₂.IsGramPoint (m n) (g n)) : χ₁.Even ↔ χ₂.Even := by
  rw [← parity_eq_zero_iff, ← parity_eq_zero_iff,
    parity_eq_of_shared_isGramPoint χ₁ χ₂ hε₁ hε₂ hg h1 h2]

end Recovery

end DirichletCharacter

/-! ### Classical Riemann–Siegel $\theta$-function, Gram points, and Stirling asymptotics -/

namespace RiemannSiegel

/-- The classical **Riemann–Siegel $\theta$-function**:
$\theta(t) := \mathrm{Im}(\mathrm{logGamma}(1/4 + it/2)) - \frac{t}{2}\log \pi$. -/
noncomputable def theta (t : ℝ) : ℝ :=
  (TauCeti.logGamma (1 / 4 + (t / 2 : ℂ) * I)).im - t / 2 * Real.log Real.pi

theorem theta_def (t : ℝ) :
    theta t = (TauCeti.logGamma (1 / 4 + (t / 2 : ℂ) * I)).im - t / 2 * Real.log Real.pi := (rfl)

/-- A real height `g` is a **classical Gram point of index `m : ℤ`** if `theta g = m * π`. -/
def IsGramPoint (m : ℤ) (g : ℝ) : Prop := theta g = (m : ℝ) * Real.pi

theorem isGramPoint_def (m : ℤ) (g : ℝ) : IsGramPoint m g = (theta g = (m : ℝ) * Real.pi) := (rfl)

@[simp, grind =]
theorem isGramPoint_iff (m : ℤ) (g : ℝ) : IsGramPoint m g ↔ theta g = (m : ℝ) * Real.pi := Iff.rfl

private lemma isPrimitive_modOne : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
  (DirichletCharacter.isPrimitive_def _).mpr DirichletCharacter.conductor_one

end RiemannSiegel

namespace DirichletCharacter

/-- At level `q = 1`, `χ.riemannSiegelTheta` recovers `RiemannSiegel.theta`. -/
@[simp]
theorem riemannSiegelTheta_modOne (χ : DirichletCharacter ℂ 1) (t : ℝ) :
    χ.riemannSiegelTheta t = RiemannSiegel.theta t := by
  rw [riemannSiegelTheta_def, RiemannSiegel.theta_def, χ.parity_of_le_two (by decide),
    χ.rootNumber_modOne, Complex.arg_one]; simp

/-- At level `q = 1`, generalized Gram points coincide with classical Gram points. -/
theorem isGramPoint_modOne_iff (χ : DirichletCharacter ℂ 1) (m : ℤ) (g : ℝ) :
    χ.IsGramPoint m g ↔ RiemannSiegel.IsGramPoint m g := by
  rw [isGramPoint_iff, RiemannSiegel.isGramPoint_iff, riemannSiegelTheta_modOne]

end DirichletCharacter

namespace RiemannSiegel

private lemma theta_eq_modOne : theta = (1 : DirichletCharacter ℂ 1).riemannSiegelTheta :=
  funext fun t ↦ (DirichletCharacter.riemannSiegelTheta_modOne 1 t).symm

@[simp]
theorem theta_zero : theta 0 = 0 := by
  rw [theta_eq_modOne,
    (1 : DirichletCharacter ℂ 1).riemannSiegelTheta_zero_of_rootNumber_eq_one
      (DirichletCharacter.rootNumber_modOne 1)]

@[simp]
theorem theta_neg (t : ℝ) : theta (-t) = -theta t := by
  rw [theta_eq_modOne,
    (1 : DirichletCharacter ℂ 1).riemannSiegelTheta_neg_of_rootNumber_eq_one
      (DirichletCharacter.rootNumber_modOne 1)]

/-- `RiemannSiegel.theta` is everywhere real-differentiable. -/
theorem differentiable_theta : Differentiable ℝ theta :=
  theta_eq_modOne ▸ (1 : DirichletCharacter ℂ 1).differentiable_riemannSiegelTheta

/-- `RiemannSiegel.theta` is everywhere continuous. -/
theorem continuous_theta : Continuous theta := differentiable_theta.continuous

/-- **Polar identity for $\zeta$**: $e^{i\theta(t)}\,\zeta(1/2 + it) = Z(t)$. -/
theorem exp_I_theta_mul_riemannZeta (t : ℝ) :
    Complex.exp (I * (theta t : ℂ)) * riemannZeta (1 / 2 + t * I) = (_root_.hardyZ t : ℂ) := by
  simpa [DirichletCharacter.riemannSiegelTheta_modOne, TauCeti.LFunctions.dirichletData_modOne,
    riemannZetaData_hardyZ] using
    (1 : DirichletCharacter ℂ 1).exp_I_riemannSiegelTheta_mul_LFunction isPrimitive_modOne t

/-- **Inverted polar decomposition of $\zeta$**: $\zeta(1/2 + it) = e^{-i\theta(t)}\,Z(t)$. -/
theorem riemannZeta_criticalLine_eq (t : ℝ) :
    riemannZeta (1 / 2 + t * I) = Complex.exp (-I * (theta t : ℂ)) * (_root_.hardyZ t : ℂ) := by
  simpa [DirichletCharacter.riemannSiegelTheta_modOne, TauCeti.LFunctions.dirichletData_modOne,
    riemannZetaData_hardyZ] using
    (1 : DirichletCharacter ℂ 1).LFunction_criticalLine_eq isPrimitive_modOne t

/-- Reality of $e^{i\theta(t)}\,\zeta(1/2 + it)$ on the critical line. -/
theorem im_exp_I_theta_mul_riemannZeta (t : ℝ) :
    (Complex.exp (I * (theta t : ℂ)) * riemannZeta (1 / 2 + t * I)).im = 0 := by
  rw [exp_I_theta_mul_riemannZeta, ofReal_im]

/-- At a classical Gram point of index `m`, `exp (I * theta g) = (-1) ^ m`. -/
theorem exp_I_theta_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    Complex.exp (I * (theta g : ℂ)) = (-1 : ℂ) ^ m := by
  simpa [DirichletCharacter.riemannSiegelTheta_modOne] using
    (1 : DirichletCharacter ℂ 1).exp_I_riemannSiegelTheta_of_isGramPoint
      ((DirichletCharacter.isGramPoint_modOne_iff 1 m g).mpr hg)

/-- At a classical Gram point of index `m`, `ζ(1/2 + ig) = (-1)^m * Z(g)`. -/
theorem riemannZeta_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    riemannZeta (1 / 2 + g * I) = (((-1 : ℝ) ^ m * _root_.hardyZ g : ℝ) : ℂ) := by
  simpa [TauCeti.LFunctions.dirichletData_modOne, riemannZetaData_hardyZ] using
    (1 : DirichletCharacter ℂ 1).LFunction_of_isGramPoint isPrimitive_modOne
      ((DirichletCharacter.isGramPoint_modOne_iff 1 m g).mpr hg)

/-- At a classical Gram point, `ζ(1/2 + ig)` is real (zero imaginary part). -/
theorem im_riemannZeta_eq_zero_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    (riemannZeta (1 / 2 + g * I)).im = 0 := by rw [riemannZeta_of_isGramPoint hg, ofReal_im]

/-- At a classical Gram point of index `m`, `Re(ζ(1/2 + ig)) = (-1)^m * Z(g)`. -/
theorem re_riemannZeta_of_isGramPoint {m : ℤ} {g : ℝ} (hg : IsGramPoint m g) :
    (riemannZeta (1 / 2 + g * I)).re = (-1 : ℝ) ^ m * _root_.hardyZ g := by
  rw [riemannZeta_of_isGramPoint hg, ofReal_re]

/-- **Classical Gram's law sign-change detection**: consecutive Gram points with the same strict
sign of `Re(ζ(1/2 + ig))` enclose a critical-line zero of `ζ`. -/
theorem exists_riemannZeta_zero_Ioo_of_isGramPoint {m : ℤ} {g₁ g₂ : ℝ} (hlt : g₁ < g₂)
    (hg₁ : IsGramPoint m g₁) (hg₂ : IsGramPoint (m + 1) g₂)
    (hsign : 0 < (riemannZeta (1 / 2 + g₁ * I)).re * (riemannZeta (1 / 2 + g₂ * I)).re) :
    ∃ t ∈ Set.Ioo g₁ g₂, riemannZeta (1 / 2 + t * I) = 0 := by
  simpa using (1 : DirichletCharacter ℂ 1).exists_LFunction_zero_Ioo_of_isGramPoint
    isPrimitive_modOne hlt ((DirichletCharacter.isGramPoint_modOne_iff 1 m g₁).mpr hg₁)
    ((DirichletCharacter.isGramPoint_modOne_iff 1 (m + 1) g₂).mpr hg₂) (by simpa using hsign)

/-- Positive witness: `g = 0` is a classical Gram point of index `0`. -/
theorem isGramPoint_zero_zero : IsGramPoint 0 0 := by simp [isGramPoint_iff]

/-- Negative witness: `g = 0` is not a classical Gram point of index `1`. -/
theorem not_isGramPoint_one_zero : ¬ IsGramPoint 1 0 := by
  simp [isGramPoint_iff, Real.pi_ne_zero.symm]

/-- Uniform Stirling asymptotic for `RiemannSiegel.theta`: error `≤ 5 / t` for all `t > 0`. -/
theorem abs_theta_sub_asymp_le {t : ℝ} (ht : 0 < t) :
    |theta t - ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8)| ≤ 5 / t := by
  have h := (1 : DirichletCharacter ℂ 1).abs_riemannSiegelTheta_sub_asymp_le ht
  convert h using 2
  simp [DirichletCharacter.riemannSiegelTheta_modOne, DirichletCharacter.rootNumber_modOne,
    Complex.arg_one]; ring

/-- Big-$O$ form of the classical Stirling vertical asymptotic for `RiemannSiegel.theta`. -/
theorem isBigO_theta_sub_asymp :
    (fun t : ℝ ↦ theta t - ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8))
      =O[atTop] (fun t : ℝ ↦ t⁻¹) := by
  refine (1 : DirichletCharacter ℂ 1).isBigO_riemannSiegelTheta_sub_asymp.congr (fun t ↦ ?_)
    (fun _ ↦ rfl)
  simp [DirichletCharacter.riemannSiegelTheta_modOne, DirichletCharacter.rootNumber_modOne,
    Complex.arg_one]; ring

/-- Limit form of the classical Stirling vertical asymptotic for `RiemannSiegel.theta`. -/
theorem tendsto_theta_sub_asymp_atTop :
    Tendsto
      (fun t : ℝ ↦ theta t - ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8))
      atTop (𝓝 0) := by
  refine (1 : DirichletCharacter ℂ 1).tendsto_riemannSiegelTheta_sub_asymp_atTop.congr fun t ↦ ?_
  simp [DirichletCharacter.riemannSiegelTheta_modOne, DirichletCharacter.rootNumber_modOne,
    Complex.arg_one]; ring

/-- `RiemannSiegel.theta t → +∞` as `t → +∞`. -/
theorem tendsto_theta_atTop : Tendsto theta atTop atTop :=
  (1 : DirichletCharacter ℂ 1).tendsto_riemannSiegelTheta_atTop.congr
    (DirichletCharacter.riemannSiegelTheta_modOne 1)

/-- Existence of a strictly increasing positive sequence of classical Gram points tending to
`+∞`. -/
theorem exists_strictMono_isGramPoint :
    ∃ M₀ : ℕ, ∃ g : ℕ → ℝ, StrictMono g ∧ (∀ n, 0 < g n) ∧ Tendsto g atTop atTop ∧
      ∀ n : ℕ, IsGramPoint ((M₀ : ℤ) + n) (g n) := by
  obtain ⟨M₀, g, hmono, hpos, htop, hgram⟩ :=
    (1 : DirichletCharacter ℂ 1).exists_strictMono_isGramPoint
  exact ⟨M₀, g, hmono, hpos, htop, fun n ↦
    (DirichletCharacter.isGramPoint_modOne_iff 1 _ _).mp (hgram n)⟩

end RiemannSiegel
