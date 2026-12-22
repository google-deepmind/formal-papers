module

public import PaperLib.Analysis.Polynomial.RudinShapiro.MixedMoments

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Closed-Unit-Disk Continuous Equidistribution and Saffari's $L^q$-Mean Asymptotics

This module lifts Rodgers's Mixed-Moment Theorem for the normalized Rudin–Shapiro circle functions
$u_k(t) = P_k(e^{it}) / \sqrt{2^{k+1}}$ and $v_k(t) = Q_k(e^{it}) / \sqrt{2^{k+1}}$ to continuous
test functions on the closed unit disk $\overline{D} = \{z \in \mathbb{C} : |z| \le 1\}$ and
deduces Saffari's $L^q$-mean asymptotics under standard Lean axioms:

1. **Polar unit-disk integrals and monomial area moments**: evaluates the normalized Lebesgue area
   moments $\pi^{-1} \int_{\overline{D}} z^a \overline{z}^b\,\mathrm{d}A(z) = \delta_{a,b}/(a+1)$
   via polar coordinates (`Polynomial.integral_closedBall_pow_mul_conj`) together with the radial
   reduction formulas `Polynomial.integral_closedBall_radial` and
   `Polynomial.integral_closedBall_comp_norm_sq`.
2. **Continuous equidistribution on $\overline{D}$**: applies the complex Stone–Weierstrass
   theorem on $\overline{D}$ to establish
   $(2\pi)^{-1} \int_0^{2\pi} f(u_k(t))\,\mathrm{d}t \to \pi^{-1} \int_{\overline{D}} f(z)\,
   \mathrm{d}A(z)$ (and identically for $v_k$) for all complex-valued and real-valued continuous
   functions on $\overline{D}$.
3. **Saffari's $L^q$-mean asymptotics**: specializes real continuous equidistribution to
   $z \mapsto |z|^q$ ($q > 0$) to prove
   $M_q(P_k) / \sqrt{2^{k+1}} = M_q(Q_k) / \sqrt{2^{k+1}} \to (q/2 + 1)^{-1/q}$ and the asymptotic
   equivalences $M_q(P_k) \sim \sqrt{2^{k+1}} / (q/2 + 1)^{1/q}$ and
   $M_q(Q_k) \sim \sqrt{2^{k+1}} / (q/2 + 1)^{1/q}$.

## Main declarations

- `Polynomial.integral_closedBall_pow_mul_conj`,
  `Polynomial.integral_closedBall_radial`,
  `Polynomial.integral_closedBall_comp_norm_sq`.
- `Polynomial.tendsto_circleAverage_comp_rudinShapiroNormP`,
  `Polynomial.tendsto_circleAverage_comp_rudinShapiroNormQ`,
  `Polynomial.tendsto_circleAverage_real_comp_rudinShapiroNormP`,
  `Polynomial.tendsto_circleAverage_real_comp_rudinShapiroNormQ`.
- `Polynomial.tendsto_circleLpNorm_rudinShapiroP_div_sqrt`,
  `Polynomial.tendsto_circleLpNorm_rudinShapiroQ_div_sqrt`,
  `Polynomial.isEquivalent_circleLpNorm_rudinShapiroP`,
  `Polynomial.isEquivalent_circleLpNorm_rudinShapiroQ`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real ENNReal Asymptotics

namespace Polynomial

/-! ### Unit-Disk Polar Integrals and Monomial Moments -/

section DiskMoments

private lemma volume_closedBall_zero_one_toReal :
    (MeasureTheory.volume (Metric.closedBall (0 : ℂ) 1)).toReal = Real.pi := by
  simp [Complex.volume_closedBall]

private lemma volume_closedBall_zero_one_lt_top :
    MeasureTheory.volume (Metric.closedBall (0 : ℂ) 1) < ⊤ := by
  simp [Complex.volume_closedBall]

private lemma integral_closedBall_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    ∫ z in Metric.closedBall (0 : ℂ) 1, f z =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • f (Complex.polarCoord.symm p) := by
  rw [← MeasureTheory.integral_indicator measurableSet_closedBall,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hinter :
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc, Set.mem_Ioo]
    tauto
  rw [← hinter, ← MeasureTheory.setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  refine MeasureTheory.setIntegral_congr_fun
    (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ ⟨hr0, hθ⟩ ↦ ?_
  have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
  by_cases hr1 : r ≤ 1
  · have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr1
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (⟨⟨hr0, hr1⟩, hθ⟩ :
      (r, θ) ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)]
  · have hmem : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr1
    rw [Set.indicator_of_notMem hmem, smul_zero,
      Set.indicator_of_notMem (fun h ↦ hr1 h.1.2 :
        (r, θ) ∉ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)]

private lemma polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  rw [Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

private lemma integral_Ioo_neg_pi_pi_exp_I_mul_int (m : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases hm : m = 0
  · subst hm; simp [Complex.real_smul]; ring
  · simp only [hm, ↓reduceIte]
    have hmc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hmc]
    have hper : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

/-- Exact normalized area moments on the closed unit disk:
$\pi^{-1} \int_{\overline{D}} z^a \overline{z}^b\,\mathrm{d}A(z) = \delta_{a,b} / (a + 1)$
for all `a, b : ℕ`. -/
theorem integral_closedBall_pow_mul_conj (a b : ℕ) :
    (Real.pi : ℂ)⁻¹ *
        ∫ z in Metric.closedBall (0 : ℂ) 1, z ^ a * (starRingEnd ℂ z) ^ b =
      if a = b then ((a + 1 : ℂ)⁻¹) else 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [integral_closedBall_eq_polar]
  have hprod :
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 • ((Complex.polarCoord.symm p) ^ a *
            (starRingEnd ℂ (Complex.polarCoord.symm p)) ^ b) =
        (∫ r in Set.Ioc (0 : ℝ) 1, (r : ℂ) ^ (a + b + 1)) *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← MeasureTheory.setIntegral_prod_mul, MeasureTheory.Measure.volume_eq_prod]
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioc.prod measurableSet_Ioo) fun ⟨r, θ⟩ _ ↦ ?_
    rw [polarCoord_symm_eq_mul_exp, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_pow, mul_pow,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    have hexp : Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp ((b : ℂ) * (-Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hrpow : (r : ℂ) * (r : ℂ) ^ a * (r : ℂ) ^ b = (r : ℂ) ^ (a + b + 1) := by
      rw [pow_succ, pow_add]; ring
    linear_combination (r : ℂ) ^ (a + b + 1) * hexp +
      Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * hrpow
  have hr_int :
      ∫ r in Set.Ioc (0 : ℝ) 1, (r : ℂ) ^ (a + b + 1) = ((a + b + 2 : ℂ)⁻¹) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcom := Complex.ofRealCLM.intervalIntegral_comp_comm
      ((continuous_pow (a + b + 1)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at hcom
    have hreal : (∫ r in (0 : ℝ)..1, r ^ (a + b + 1)) = ((a + b + 2 : ℝ)⁻¹) := by
      rw [integral_pow]; norm_num [Nat.cast_add]; ring
    rw [hcom, hreal]; push_cast; rfl
  rw [hprod, hr_int, integral_Ioo_neg_pi_pi_exp_I_mul_int ((a : ℤ) - (b : ℤ))]
  by_cases hab : a = b
  · subst hab
    have ha1 : (a + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have ha2 : (a + a + 2 : ℂ) = 2 * (a + 1 : ℂ) := by ring
    simp only [sub_self, ↓reduceIte, ha2]; field_simp [hpi, ha1]
  · simp [hab, sub_ne_zero.mpr (Nat.cast_injective.ne hab)]

/-- Polar radial reduction on the closed unit disk: for every radial profile `h : ℝ → ℝ`,
$\pi^{-1} \int_{\overline{D}} h(\|z\|)\,\mathrm{d}A(z) = 2 \int_0^1 r\, h(r)\,\mathrm{d}r$. -/
theorem integral_closedBall_radial (h : ℝ → ℝ) :
    Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, h ‖z‖ =
      2 * ∫ r in (0 : ℝ)..1, r * h r := by
  rw [integral_closedBall_eq_polar]
  have hprod :
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 • h ‖Complex.polarCoord.symm p‖ =
        (∫ r in Set.Ioc (0 : ℝ) 1, r * h r) *
          ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [← MeasureTheory.setIntegral_prod_mul, MeasureTheory.Measure.volume_eq_prod]
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioc.prod measurableSet_Ioo) fun ⟨r, θ⟩ ⟨hr, _⟩ ↦ ?_
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1, smul_eq_mul, mul_one]
  have hθ_int : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [hprod, hθ_int, ← intervalIntegral.integral_of_le zero_le_one]
  field_simp [Real.pi_pos.ne']

/-- Squared-modulus radial substitution on the closed unit disk: for every continuous function
`ψ : ℝ → ℝ`, $\pi^{-1} \int_{\overline{D}} \psi(\|z\|^2)\,\mathrm{d}A(z) =
\int_0^1 \psi(u)\,\mathrm{d}u$. -/
theorem integral_closedBall_comp_norm_sq {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, ψ (‖z‖ ^ 2) =
      ∫ u in (0 : ℝ)..1, ψ u := by
  rw [integral_closedBall_radial (fun r ↦ ψ (r ^ 2))]
  have hmul : 2 * ∫ r in (0 : ℝ)..1, r * ψ (r ^ 2) =
      ∫ r in (0 : ℝ)..1, ψ (r ^ 2) * (2 * r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r :=
    fun r _ ↦ by convert hasDerivAt_pow 2 r using 1; norm_num
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv (by fun_prop) hψ
  dsimp only [Function.comp_def] at hsub
  rw [hmul, hsub]; norm_num

end DiskMoments

/-! ### Complex and Real Continuous Equidistribution on the Closed Unit Disk -/

section ContinuousEquidistribution

private lemma monomial_span_starSubalgebra_le {K : Set ℂ} :
    let zId : C(K, ℂ) := ContinuousMap.restrict K (.id ℂ)
    (StarAlgebra.adjoin ℂ {zId} : Set C(K, ℂ)) ⊆
      Submodule.span ℂ {g : C(K, ℂ) | ∃ a b : ℕ, g = zId ^ a * (star zId) ^ b} := by
  intro zId
  let M : Submodule ℂ C(K, ℂ) :=
    Submodule.span ℂ {g : C(K, ℂ) | ∃ a b : ℕ, g = zId ^ a * (star zId) ^ b}
  have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | zero => simpa only [zero_mul] using M.zero_mem
    | add x₁ x₂ _ _ ih₁ ih₂ => simpa only [add_mul] using M.add_mem ih₁ ih₂
    | smul c x₁ _ ih => simpa only [smul_mul_assoc] using M.smul_mem c ih
    | mem x₁ hx₁ =>
      obtain ⟨a₁, b₁, rfl⟩ := hx₁
      induction hy using Submodule.span_induction with
      | zero => simpa only [mul_zero] using M.zero_mem
      | add y₁ y₂ _ _ ih₁ ih₂ => simpa only [mul_add] using M.add_mem ih₁ ih₂
      | smul c y₁ _ ih => simpa only [mul_smul_comm] using M.smul_mem c ih
      | mem y₁ hy₁ =>
        obtain ⟨a₂, b₂, rfl⟩ := hy₁
        exact Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, by rw [pow_add, pow_add]; ring⟩
  have hM_star : ∀ x ∈ M, star x ∈ M := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | zero => simpa only [star_zero] using M.zero_mem
    | add x₁ x₂ _ _ ih₁ ih₂ => simpa only [star_add] using M.add_mem ih₁ ih₂
    | smul c x₁ _ ih => simpa only [star_smul] using M.smul_mem (star c) ih
    | mem x₁ hx₁ =>
      obtain ⟨a, b, rfl⟩ := hx₁
      exact Submodule.subset_span ⟨b, a, by rw [star_mul, star_pow, star_pow, star_star, mul_comm]⟩
  intro g hg
  induction hg using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx; exact Submodule.subset_span ⟨1, 0, by simp⟩
  | algebraMap r =>
    rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem r (Submodule.subset_span ⟨0, 0, by simp⟩)
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | mul x y _ _ hx hy => exact hM_mul x hx y hy
  | star x _ hx => exact hM_star x hx

private lemma tendsto_circleAverage_comp_of_moments {u : ℕ → ℝ → ℂ}
    (hu_cont : ∀ k, Continuous (u k)) (hu_norm : ∀ k t, ‖u k t‖ ≤ 1)
    (hu_mom : ∀ a b : ℕ, Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (u k t) ^ a * (starRingEnd ℂ (u k t)) ^ b)
      Filter.atTop (nhds (if a = b then ((a + 1 : ℂ)⁻¹) else 0)))
    {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
      Filter.atTop
      (nhds ((Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)) := by
  classical
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hK_comp : IsCompact K := isCompact_closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hu_mem : ∀ k t, u k t ∈ K := fun k t ↦ by simpa [K, dist_zero_right] using hu_norm k t
  let zId : C(K, ℂ) := ContinuousMap.restrict K (.id ℂ)
  let A : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ {zId}
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      fun x y hxy ↦ ⟨zId, ⟨zId, StarAlgebra.subset_adjoin ℂ {zId} rfl, rfl⟩,
        fun h ↦ hxy (Subtype.ext h)⟩
  let extK : C(K, ℂ) → ℂ → ℂ := fun g z ↦ if hz : z ∈ K then g ⟨z, hz⟩ else 0
  let circAvg : ℕ → C(K, ℂ) → ℂ := fun k g ↦
    (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g ⟨u k t, hu_mem k t⟩
  let diskAvg : C(K, ℂ) → ℂ := fun g ↦ (Real.pi : ℂ)⁻¹ * ∫ z in K, extK g z
  have hint_u : ∀ (k : ℕ) (g : C(K, ℂ)),
      IntervalIntegrable (fun t : ℝ ↦ g ⟨u k t, hu_mem k t⟩)
        MeasureTheory.volume 0 (2 * Real.pi) := fun k g ↦
    (g.continuous.comp ((hu_cont k).subtype_mk (hu_mem k))).intervalIntegrable 0 (2 * Real.pi)
  have hint_K : ∀ (g : C(K, ℂ)), MeasureTheory.IntegrableOn (extK g) K MeasureTheory.volume :=
    fun g ↦ ContinuousOn.integrableOn_compact hK_comp (continuousOn_iff_continuous_domRestrict.mpr
      (by have hsub : K.domRestrict (extK g) = g := by ext ⟨z, hz⟩; simp [extK, hz]
          rw [hsub]; exact g.continuous))
  have hcirc_sub : ∀ k g₁ g₂, circAvg k (g₁ - g₂) = circAvg k g₁ - circAvg k g₂ :=
    fun k g₁ g₂ ↦ by
      dsimp only [circAvg]; simp only [sub_apply]
      rw [intervalIntegral.integral_sub (hint_u k g₁) (hint_u k g₂), mul_sub]
  have hdisk_sub : ∀ g₁ g₂, diskAvg (g₁ - g₂) = diskAvg g₁ - diskAvg g₂ := fun g₁ g₂ ↦ by
    have heq : (fun z ↦ extK (g₁ - g₂) z) = fun z ↦ extK g₁ z - extK g₂ z := by
      ext z; simp only [extK]; split_ifs <;> simp
    dsimp only [diskAvg]; rw [heq, MeasureTheory.integral_sub (hint_K g₁) (hint_K g₂), mul_sub]
  have hcirc_norm : ∀ k (g : C(K, ℂ)), ‖circAvg k g‖ ≤ ‖g‖ := fun k g ↦ by
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun t ↦ g ⟨u k t, hu_mem k t⟩) fun t _ ↦ g.norm_coe_le_norm _
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    dsimp only [circAvg]
    rw [norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg Real.two_pi_pos.le]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hdisk_norm : ∀ (g : C(K, ℂ)), ‖diskAvg g‖ ≤ ‖g‖ := fun g ↦ by
    have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      volume_closedBall_zero_one_lt_top (f := extK g) fun z hz ↦ by
        dsimp only [extK]; rw [dite_eq_left hz]; exact g.norm_coe_le_norm ⟨z, hz⟩
    rw [MeasureTheory.measureReal_def, volume_closedBall_zero_one_toReal] at hint_le
    dsimp only [diskAvg]; rw [norm_mul, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
      (by field_simp [Real.pi_pos.ne'])
  have hM_tendsto : ∀ g ∈ Submodule.span ℂ
      {g : C(K, ℂ) | ∃ a b : ℕ, g = zId ^ a * (star zId) ^ b},
      Filter.Tendsto (fun k ↦ circAvg k g) Filter.atTop (nhds (diskAvg g)) := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | zero =>
      simp [circAvg, diskAvg, extK]
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hc : ∀ k, circAvg k (g₁ + g₂) = circAvg k g₁ + circAvg k g₂ := fun k ↦ by
        dsimp only [circAvg]; simp only [add_apply]
        rw [intervalIntegral.integral_add (hint_u k g₁) (hint_u k g₂), mul_add]
      have hd : diskAvg (g₁ + g₂) = diskAvg g₁ + diskAvg g₂ := by
        have heq : (fun z ↦ extK (g₁ + g₂) z) = fun z ↦ extK g₁ z + extK g₂ z := by
          ext z; simp only [extK]; split_ifs <;> simp
        dsimp only [diskAvg]; rw [heq, MeasureTheory.integral_add (hint_K g₁) (hint_K g₂), mul_add]
      simpa [hc, hd] using ih₁.add ih₂
    | smul c g₁ _ ih =>
      have hc : ∀ k, circAvg k (c • g₁) = c * circAvg k g₁ := fun k ↦ by
        dsimp only [circAvg]; simp only [smul_apply, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul, mul_left_comm]
      have hd : diskAvg (c • g₁) = c * diskAvg g₁ := by
        have heq : (fun z ↦ extK (c • g₁) z) = fun z ↦ c • extK g₁ z := by
          ext z; simp only [extK]; split_ifs <;> simp
        dsimp only [diskAvg]; rw [heq, MeasureTheory.integral_smul, smul_eq_mul, mul_left_comm]
      simpa [hc, hd] using tendsto_const_nhds.mul ih
    | mem g₁ hg₁ =>
      obtain ⟨a, b, rfl⟩ := hg₁
      have hc : ∀ k : ℕ, circAvg k (zId ^ a * (star zId) ^ b) = (2 * Real.pi : ℂ)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), (u k t) ^ a * (starRingEnd ℂ (u k t)) ^ b := fun k ↦ by
        dsimp only [circAvg]
        simp only [mul_apply, pow_apply, ContinuousMap.star_apply,
          ContinuousMap.restrict_apply, ContinuousMap.id_apply, Complex.star_def, zId]
      have hd : diskAvg (zId ^ a * (star zId) ^ b) = if a = b then ((a + 1 : ℂ)⁻¹) else 0 := by
        rw [← integral_closedBall_pow_mul_conj a b]; dsimp only [diskAvg]; congr 1
        exact MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ by
          dsimp only [extK]; rw [dite_eq_left hz]
          simp only [mul_apply, pow_apply, ContinuousMap.star_apply,
            ContinuousMap.restrict_apply, ContinuousMap.id_apply, Complex.star_def, zId]
      simpa only [hc, hd] using hu_mom a b
  let g₀ : C(K, ℂ) := ⟨fun z : K ↦ f z.val, hf.domRestrict⟩
  have hdisk_g₀ : diskAvg g₀ = (Real.pi : ℂ)⁻¹ * ∫ z in K, f z := by
    dsimp only [diskAvg]; congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ by
      dsimp only [extK]; rw [dite_eq_left hz]; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg₀_mem : g₀ ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hA_dense]; trivial
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hg₀_mem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hM_tendsto g (monomial_span_starSubalgebra_le hgA)) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  change dist (circAvg k g₀) ((Real.pi : ℂ)⁻¹ * ∫ z in K, f z) < ε
  rw [← hdisk_g₀, dist_eq_norm]
  have h1 : ‖circAvg k g₀ - circAvg k g‖ < ε / 3 := by
    rw [← hcirc_sub]; exact (hcirc_norm k (g₀ - g)).trans_lt hdist
  have h2 : ‖circAvg k g - diskAvg g‖ < ε / 3 := by simpa only [dist_eq_norm] using hN k hk
  have h3 : ‖diskAvg g - diskAvg g₀‖ < ε / 3 := by
    rw [← hdisk_sub]; exact (hdisk_norm (g - g₀)).trans_lt (norm_sub_rev g g₀ ▸ hdist)
  have htri : ‖circAvg k g₀ - diskAvg g₀‖ ≤
      ‖circAvg k g₀ - circAvg k g‖ + ‖circAvg k g - diskAvg g‖ + ‖diskAvg g - diskAvg g₀‖ :=
    (norm_add_le _ _).trans' (by rw [show circAvg k g₀ - diskAvg g₀ =
      circAvg k g₀ - circAvg k g + (circAvg k g - diskAvg g) + (diskAvg g - diskAvg g₀) by ring])
    |>.trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- **Continuous equidistribution on the closed unit disk** for the normalized Rudin–Shapiro
functions $u_k$: for every $f \in C(\overline{D}, \mathbb{C})$,
$(2\pi)^{-1} \int_0^{2\pi} f(u_k(t))\,\mathrm{d}t \to \pi^{-1} \int_{\overline{D}} f(z)\,
\mathrm{d}A(z)$ as $k \to \infty$. -/
theorem tendsto_circleAverage_comp_rudinShapiroNormP {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (rudinShapiroNormP k t))
      Filter.atTop
      (nhds ((Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)) :=
  tendsto_circleAverage_comp_of_moments continuous_rudinShapiroNormP norm_rudinShapiroNormP_le_one
    tendsto_circleAverage_rudinShapiroNormP_pow_mul_conj hf

/-- **Continuous equidistribution on the closed unit disk** for the companion normalized
Rudin–Shapiro functions $v_k$: for every $f \in C(\overline{D}, \mathbb{C})$,
$(2\pi)^{-1} \int_0^{2\pi} f(v_k(t))\,\mathrm{d}t \to \pi^{-1} \int_{\overline{D}} f(z)\,
\mathrm{d}A(z)$ as $k \to \infty$. -/
theorem tendsto_circleAverage_comp_rudinShapiroNormQ {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (rudinShapiroNormQ k t))
      Filter.atTop
      (nhds ((Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)) :=
  tendsto_circleAverage_comp_of_moments continuous_rudinShapiroNormQ norm_rudinShapiroNormQ_le_one
    tendsto_circleAverage_rudinShapiroNormQ_pow_mul_conj hf

private lemma tendsto_circleAverage_real_comp_of_complex {u : ℕ → ℝ → ℂ}
    (hu_cont : ∀ k, Continuous (u k)) (hu_norm : ∀ k t, ‖u k t‖ ≤ 1)
    (hu_eq : ∀ {f : ℂ → ℂ}, ContinuousOn f (Metric.closedBall 0 1) →
      Filter.Tendsto
        (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
        Filter.atTop
        (nhds ((Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)))
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
      Filter.atTop
      (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)) := by
  have hfC : ContinuousOn (fun z : ℂ ↦ (f z : ℂ)) (Metric.closedBall 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have hint_K : MeasureTheory.IntegrableOn f (Metric.closedBall (0 : ℂ) 1) MeasureTheory.volume :=
    hf.integrableOn_compact (isCompact_closedBall 0 1)
  have hcom_K : ∫ z in Metric.closedBall (0 : ℂ) 1, (f z : ℂ) =
      ((∫ z in Metric.closedBall (0 : ℂ) 1, f z : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_K
  have hC := Complex.reCLM.continuous.continuousAt.tendsto.comp (hu_eq hfC)
  rw [show Complex.reCLM ((Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, (f z : ℂ)) =
      Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z by
    rw [hcom_K, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.reCLM_apply,
      Complex.ofReal_re]] at hC
  refine hC.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ f (u k t)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.domRestrict.comp ((hu_cont k).subtype_mk fun t ↦ by
      simpa [dist_zero_right] using hu_norm k t)).intervalIntegrable 0 (2 * Real.pi)
  have hcom_t : ∫ t in (0 : ℝ)..(2 * Real.pi), (f (u k t) : ℂ) =
      ((∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm hint_t
  dsimp only [Function.comp_def]
  rw [hcom_t, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]

/-- Real-valued **continuous equidistribution on the closed unit disk** for $u_k$:
$(2\pi)^{-1} \int_0^{2\pi} f(u_k(t))\,\mathrm{d}t \to \pi^{-1} \int_{\overline{D}} f(z)\,
\mathrm{d}A(z)$ as $k \to \infty$. -/
theorem tendsto_circleAverage_real_comp_rudinShapiroNormP {f : ℂ → ℝ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (rudinShapiroNormP k t))
      Filter.atTop (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)) :=
  tendsto_circleAverage_real_comp_of_complex continuous_rudinShapiroNormP
    norm_rudinShapiroNormP_le_one (fun hf' ↦ tendsto_circleAverage_comp_rudinShapiroNormP hf') hf

/-- Real-valued **continuous equidistribution on the closed unit disk** for $v_k$:
$(2\pi)^{-1} \int_0^{2\pi} f(v_k(t))\,\mathrm{d}t \to \pi^{-1} \int_{\overline{D}} f(z)\,
\mathrm{d}A(z)$ as $k \to \infty$. -/
theorem tendsto_circleAverage_real_comp_rudinShapiroNormQ {f : ℂ → ℝ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) :
    Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (rudinShapiroNormQ k t))
      Filter.atTop (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)) :=
  tendsto_circleAverage_real_comp_of_complex continuous_rudinShapiroNormQ
    norm_rudinShapiroNormQ_le_one (fun hf' ↦ tendsto_circleAverage_comp_rudinShapiroNormQ hf') hf

end ContinuousEquidistribution

/-! ### Saffari's $L^q$-Mean Asymptotics -/

section SaffariLqMeans

private lemma circleLpNorm_rudinShapiroP_div_sqrt_eq (k : ℕ) {q : ℝ} (hq : 0 < q) :
    (rudinShapiroP k).circleLpNorm q / √((2 : ℝ) ^ (k + 1)) =
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖rudinShapiroNormP k t‖ ^ q) ^ q⁻¹ := by
  set S : ℝ := √((2 : ℝ) ^ (k + 1))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ t : ℝ, ‖(rudinShapiroP k).eval (circleMap 0 1 t)‖ ^ q =
      S ^ q * ‖rudinShapiroNormP k t‖ ^ q := fun t ↦ by
    have hnorm : ‖(rudinShapiroP k).eval (circleMap 0 1 t)‖ = S * ‖rudinShapiroNormP k t‖ := by
      rw [show circleMap 0 1 t = Complex.exp (Complex.I * (t : ℂ)) by
          simp [circleMap, mul_comm Complex.I], rudinShapiroNormP_def, norm_div,
        Complex.norm_of_nonneg hS_pos.le, mul_div_cancel₀ _ hS_pos.ne']
    rw [hnorm, Real.mul_rpow hS_pos.le (norm_nonneg _)]
  rw [circleLpNorm_def, Real.circleAverage_def, smul_eq_mul]
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hint_nonneg : 0 ≤ (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖rudinShapiroNormP k t‖ ^ q :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)
  rw [mul_left_comm, Real.mul_rpow (Real.rpow_nonneg hS_pos.le q) hint_nonneg,
    Real.rpow_rpow_inv hS_pos.le hq.ne', mul_div_cancel_left₀ _ hS_pos.ne']

/-- **Saffari's $L^q$-mean asymptotics for $P_k$**: for every real exponent $q > 0$,
`M_q(P_k) / √(2^(k+1)) → (q / 2 + 1) ^ (-q⁻¹)` as `k → ∞`. -/
theorem tendsto_circleLpNorm_rudinShapiroP_div_sqrt (q : ℝ) (hq : 0 < q) :
    Filter.Tendsto (fun k : ℕ ↦ (rudinShapiroP k).circleLpNorm q / √((2 : ℝ) ^ (k + 1)))
      Filter.atTop (nhds ((q / 2 + 1) ^ (-q⁻¹))) := by
  have hdisk : Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, ‖z‖ ^ q = (q / 2 + 1)⁻¹ := by
    rw [integral_closedBall_radial (fun r : ℝ ↦ r ^ q)]
    have hcongr : ∫ r in (0 : ℝ)..1, r * r ^ q = ∫ r in (0 : ℝ)..1, r ^ (q + 1) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · rw [zero_mul, Real.zero_rpow (by linarith)]
      · nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hrpos, add_comm]
    rw [hcongr, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q + 1)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, show q + 1 + 1 = q + 2 by ring]
    field_simp
  have hmom := tendsto_circleAverage_real_comp_rudinShapiroNormP (f := fun z : ℂ ↦ ‖z‖ ^ q)
    (((Real.continuous_rpow_const hq.le).comp continuous_norm).continuousOn)
  rw [hdisk] at hmom
  have hpow := hmom.rpow_const (p := q⁻¹) (Or.inl (inv_ne_zero (by linarith)))
  rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)] at hpow
  exact hpow.congr fun k ↦ (circleLpNorm_rudinShapiroP_div_sqrt_eq k hq).symm

/-- **Saffari's $L^q$-mean asymptotics for $Q_k$**: for every real exponent $q > 0$,
`M_q(Q_k) / √(2^(k+1)) → (q / 2 + 1) ^ (-q⁻¹)` as `k → ∞`. -/
theorem tendsto_circleLpNorm_rudinShapiroQ_div_sqrt (q : ℝ) (hq : 0 < q) :
    Filter.Tendsto (fun k : ℕ ↦ (rudinShapiroQ k).circleLpNorm q / √((2 : ℝ) ^ (k + 1)))
      Filter.atTop (nhds ((q / 2 + 1) ^ (-q⁻¹))) :=
  (tendsto_circleLpNorm_rudinShapiroP_div_sqrt q hq).congr fun k ↦ by
    rw [circleLpNorm_rudinShapiroP_eq_Q]

private lemma isEquivalent_of_tendsto_div_sqrt {f : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (ht : Filter.Tendsto (fun k : ℕ ↦ f k / √((2 : ℝ) ^ (k + 1))) Filter.atTop
      (nhds ((q / 2 + 1) ^ (-q⁻¹)))) :
    f ~[Filter.atTop] (fun k : ℕ ↦ √((2 : ℝ) ^ (k + 1)) / (q / 2 + 1) ^ q⁻¹) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  have hmul := ht.mul (tendsto_const_nhds (x := (q / 2 + 1) ^ q⁻¹))
  rw [← Real.rpow_add (by linarith : 0 < q / 2 + 1), neg_add_cancel, Real.rpow_zero] at hmul
  exact hmul.congr fun k ↦ by rw [Pi.div_apply, div_div_eq_mul_div, mul_div_right_comm]

/-- Asymptotic equivalence form of **Saffari's $L^q$-mean asymptotics** for $P_k$:
`M_q(P_k) ~ 2^((k+1)/2) / (q/2 + 1)^(1/q)` as `k → ∞`. -/
theorem isEquivalent_circleLpNorm_rudinShapiroP (q : ℝ) (hq : 0 < q) :
    (fun k : ℕ ↦ (rudinShapiroP k).circleLpNorm q) ~[Filter.atTop]
      (fun k : ℕ ↦ √((2 : ℝ) ^ (k + 1)) / (q / 2 + 1) ^ q⁻¹) :=
  isEquivalent_of_tendsto_div_sqrt hq (tendsto_circleLpNorm_rudinShapiroP_div_sqrt q hq)

/-- Asymptotic equivalence form of **Saffari's $L^q$-mean asymptotics** for $Q_k$:
`M_q(Q_k) ~ 2^((k+1)/2) / (q/2 + 1)^(1/q)` as `k → ∞`. -/
theorem isEquivalent_circleLpNorm_rudinShapiroQ (q : ℝ) (hq : 0 < q) :
    (fun k : ℕ ↦ (rudinShapiroQ k).circleLpNorm q) ~[Filter.atTop]
      (fun k : ℕ ↦ √((2 : ℝ) ^ (k + 1)) / (q / 2 + 1) ^ q⁻¹) :=
  isEquivalent_of_tendsto_div_sqrt hq (tendsto_circleLpNorm_rudinShapiroQ_div_sqrt q hq)

end SaffariLqMeans

end Polynomial
