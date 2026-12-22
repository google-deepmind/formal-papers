module

public import PaperLib.Analysis.ODE.CaputoODE.Matignon

import PaperLib.Analysis.ODE.CaputoODE.MeasurableVariation
import PaperLib.Analysis.ODE.CaputoODE.MittagLefflerResidue
import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma

/-!
# Matignon Linearization Instability for Caputo Fractional Differential Equations

Establishes Matignon's first-approximation instability theorem for autonomous Diethelm--Caputo
fractional differential equations $({}^C D_{t_0^+}^m x)(t) = f(x(t))$ of order $m \in (0, 1]$ on
subsets $U \subseteq \mathbb{R}^n$:

1. **Matignon sectorial linearization instability**
   (`PaperLib.ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_unstable`): if $f(x^*) = 0$ and the
   Jacobian $J = D f(x^*)$ has at least one nonzero complex eigenvalue $\lambda \in \mathbb{C}$ in
   the open unstable sector $|\arg(\lambda)| < m \pi / 2$, then $x^*$ is not Lyapunov stable in
   $U$.
2. **Positive real eigenvalue corollary**
   (`PaperLib.ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_pos_eigenvalue`): in particular, if $J$
   has a real eigenvalue $\lambda > 0$, then $x^*$ is not Lyapunov stable in $U$.

## References

* Shuvojit Mondal, Nandadulal Bairagi, *On the stability of fractional order Leslie-Gower type
  model with non-monotone functional response of intermediate predator*, arXiv:2401.06734 (2024)
  (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace PaperLib.ODE

open PaperLib.MeasureTheory

public section

section MatignonInstability

private lemma exists_left_eigvec_of_aeval_charpoly_eq_zero {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) {lam : ℂ} (hcp : Polynomial.aeval lam J.charpoly = 0) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧
      ∀ v : Fin n → ℂ,
        dotProduct w ((J.map (algebraMap ℝ ℂ)).mulVec v) = lam * dotProduct w v := by
  let JC : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  have hdet : ((Matrix.scalar (Fin n) lam - JC).transpose).det = 0 := by
    have hev := RingHom.map_det (Polynomial.evalRingHom lam) (Matrix.charmatrix JC)
    have hmap : (Polynomial.evalRingHom lam).mapMatrix (Matrix.charmatrix JC) =
        Matrix.scalar (Fin n) lam - JC := by
      ext i j; by_cases hij : i = j <;>
        simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, hij]
    rw [Matrix.det_transpose, ← hmap, ← hev]
    change Polynomial.eval lam JC.charpoly = 0
    rw [show JC = J.map (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hcp
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨w, hw_ne, fun v ↦ ?_⟩
  have hrow : ∀ j : Fin n, ∑ i : Fin n, w i * JC i j = lam * w j := fun j ↦ by
    have hj := congrFun hw_ker j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hj
    simp_rw [mul_comm (JC _ j)] at hj; exact (sub_eq_zero.mp hj).symm
  calc dotProduct w (JC.mulVec v) = ∑ j : Fin n, (∑ i : Fin n, w i * JC i j) * v j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = lam * dotProduct w v := by simp [dotProduct, Finset.mul_sum, mul_assoc, hrow]


private lemma integral_Ioi_exp_neg_mul_rpow {m a : ℝ} (hm0 : 0 < m) (ha0 : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r) * r ^ (m - 1)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), Real.exp (-a * r) * r ^ (m - 1)) = Real.Gamma m / a ^ m := by
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r) * r ^ (m - 1)) (Ioi 0) := by
    have hΓ := (integrable_indicator_iff measurableSet_Ioi).mpr
      (Real.GammaIntegral_convergent (s := m) hm0)
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine ((hΓ.comp_mul_left' ha0.ne').const_mul ((a ^ (m - 1))⁻¹)).congr
      (ae_of_all _ fun r ↦ ?_)
    by_cases hr : 0 < r
    · simp only [indicator_of_mem (mem_Ioi.mpr hr), indicator_of_mem (mem_Ioi.mpr (mul_pos ha0 hr)),
        Real.mul_rpow ha0.le hr.le]
      field_simp [(Real.rpow_pos_of_pos ha0 _).ne']
    · have har : ¬ 0 < a * r := fun h ↦ hr ((mul_pos_iff_of_pos_left ha0).mp h)
      simp [hr, har]
  refine ⟨hint, ?_⟩
  have hc := Complex.integral_exp_neg_mul_rpow_eq hm0 (z := (a : ℂ)) (by simp [ha0])
  have hcast : (∫ u in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) * (u : ℂ))) *
      ((u ^ (m - 1) : ℝ) : ℂ)) =
      ((∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * u ^ (m - 1) : ℝ) : ℂ) := by
    trans ∫ u in Ioi (0 : ℝ), ((Real.exp (-a * u) * u ^ (m - 1) : ℝ) : ℂ)
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]
    · exact integral_ofReal (f := fun u : ℝ ↦ Real.exp (-a * u) * u ^ (m - 1))
        (μ := volume.restrict (Ioi 0))
  rw [hcast, ← Complex.ofReal_log ha0.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_inj] at hc
  rw [hc, neg_mul, Real.exp_neg, Real.rpow_def_of_pos ha0, mul_comm m, inv_mul_eq_div]

private lemma integral_Ioi_exp_neg {a : ℝ} (ha0 : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), Real.exp (-a * r)) = 1 / a := by
  have ⟨hi, hv⟩ := integral_Ioi_exp_neg_mul_rpow zero_lt_one ha0
  refine ⟨hi.congr_fun (fun r _ ↦ by simp) measurableSet_Ioi, ?_⟩
  have h1 : (∫ r in Ioi (0 : ℝ), Real.exp (-a * r)) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-a * r) * r ^ ((1 : ℝ) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp
  rw [h1, hv, Real.Gamma_one, Real.rpow_one]

private lemma setIntegral_sub_Ioo_eq {F : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    (∫ τ in Ioo 0 u, F (u - τ)) = ∫ r in Ioo 0 u, F r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu, ← intervalIntegral.integral_of_le hu]
  simp [intervalIntegral.integral_comp_sub_left F u]

private lemma integrableOn_sub_comp_Ioo {F : ℝ → ℝ} {u : ℝ}
    (hF : IntegrableOn F (Ioi 0)) : IntegrableOn (fun τ : ℝ ↦ F (u - τ)) (Ioo 0 u) := by
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine ((((integrable_indicator_iff measurableSet_Ioi).mpr hF).comp_sub_left u).indicator
    (s := Ioo 0 u) measurableSet_Ioo).congr (ae_of_all _ fun τ ↦ ?_)
  by_cases hτ : τ ∈ Ioo 0 u
  · simp [hτ, sub_pos.mpr hτ.2]
  · simp [hτ]

private lemma norm_conv_rpow_exp_le {m β γ u C G : ℝ} (hm0 : 0 < m) (_hβ0 : 0 ≤ β)
    (hβγ : β < γ) (hγ0 : 0 < γ) (hu : 0 ≤ u) (hC : 0 ≤ C) (hG : 0 ≤ G) {K g : ℝ → ℂ}
    (hK_bd : ∀ r : ℝ, 0 < r → ‖K r‖ ≤ C * (r ^ (m - 1) + Real.exp (β * r)))
    (hg_bd : ∀ τ ∈ Ioo 0 u, ‖g τ‖ ≤ G * Real.exp (γ * τ)) :
    Real.exp (-γ * u) * ‖∫ τ in Ioo 0 u, K (u - τ) * g τ‖ ≤
      C * (Real.Gamma m / γ ^ m + 1 / (γ - β)) * G := by
  have hδ_pos : 0 < γ - β := sub_pos.mpr hβγ
  have ⟨hi1, hv1⟩ := integral_Ioi_exp_neg_mul_rpow hm0 hγ0
  have ⟨hi2, hv2⟩ := integral_Ioi_exp_neg hδ_pos
  let F : ℝ → ℝ := fun r ↦ C * G * (Real.exp (-γ * r) * r ^ (m - 1) + Real.exp (-(γ - β) * r))
  have hF_oi : IntegrableOn F (Ioi 0) := (hi1.add hi2).const_mul _
  have hdom : ∀ᵐ τ ∂volume.restrict (Ioo 0 u),
      ‖K (u - τ) * g τ‖ ≤ Real.exp (γ * u) * F (u - τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hut : 0 < u - τ := sub_pos.mpr hτ.2
    rw [norm_mul]
    have hker := mul_le_mul (hK_bd (u - τ) hut) (hg_bd τ hτ) (norm_nonneg _) (by positivity)
    have hexp1 : Real.exp (γ * τ) ≤ Real.exp (γ * u) * Real.exp (-γ * (u - τ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (β * (u - τ)) * Real.exp (γ * τ) =
        Real.exp (γ * u) * Real.exp (-(γ - β) * (u - τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hadd : (u - τ) ^ (m - 1) * Real.exp (γ * τ) +
        Real.exp (β * (u - τ)) * Real.exp (γ * τ) ≤
        Real.exp (γ * u) * (Real.exp (-γ * (u - τ)) * (u - τ) ^ (m - 1) +
          Real.exp (-(γ - β) * (u - τ))) := by
      have := mul_le_mul_of_nonneg_left hexp1 (Real.rpow_pos_of_pos hut (m - 1)).le
      linarith [hexp2]
    dsimp [F]
    calc ‖K (u - τ)‖ * ‖g τ‖
        ≤ C * G * ((u - τ) ^ (m - 1) * Real.exp (γ * τ) +
            Real.exp (β * (u - τ)) * Real.exp (γ * τ)) := hker.trans_eq (by ring)
      _ ≤ Real.exp (γ * u) * (C * G * (Real.exp (-γ * (u - τ)) * (u - τ) ^ (m - 1) +
            Real.exp (-(γ - β) * (u - τ)))) := by
          have := mul_le_mul_of_nonneg_left hadd (mul_nonneg hC hG)
          linarith
  have hint_le := norm_integral_le_of_norm_le ((integrableOn_sub_comp_Ioo hF_oi).const_mul _) hdom
  rw [integral_const_mul, setIntegral_sub_Ioo_eq hu] at hint_le
  have hsub_oi : (∫ r in Ioo 0 u, F r) ≤ C * (Real.Gamma m / γ ^ m + 1 / (γ - β)) * G := by
    have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ F r := fun r (hr : 0 < r) ↦ by
      dsimp [F]
      exact mul_nonneg (mul_nonneg hC hG) (add_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hr _).le) (Real.exp_pos _).le)
    exact (setIntegral_mono_set hF_oi (Filter.eventually_of_mem
      (ae_restrict_mem measurableSet_Ioi) hnn)
      (ae_of_all _ fun _ (h : _ ∈ Ioo 0 u) ↦ h.1)).trans_eq (by
      dsimp [F]; rw [integral_const_mul, integral_add hi1 hi2, hv1, hv2]; ring)
  have hcancel : Real.exp (-γ * u) * Real.exp (γ * u) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-γ * u) * ‖∫ τ in Ioo 0 u, K (u - τ) * g τ‖
      ≤ Real.exp (-γ * u) * (Real.exp (γ * u) * ∫ r in Ioo 0 u, F r) :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = ∫ r in Ioo 0 u, F r := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := hsub_oi

private lemma exists_subcritical_mode_bound {m γ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hγ0 : 0 < γ) (μ : ℂ) (hμ_lt : modePoleRe m μ < γ) :
    ∃ A_sub > 0, ∃ B_sub > 0, ∀ (q g : ℝ → ℂ) (G_g : ℝ),
      ContinuousOn q (Ici 0) → AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
      (∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 q (μ * q u + g u) u) →
      (∀ τ ∈ Ici (0 : ℝ), ‖g τ‖ ≤ G_g * Real.exp (γ * τ)) → 0 ≤ G_g →
      ∀ u ∈ Ici (0 : ℝ), Real.exp (-γ * u) * ‖q u‖ ≤ A_sub * ‖q 0‖ + B_sub * G_g := by
  let β : ℝ := max (modePoleRe m μ) (γ / 2)
  have hβ_pos : 0 < β := lt_of_lt_of_le (half_pos hγ0) (le_max_right _ _)
  have hβ_lt : β < γ := max_lt hμ_lt (half_lt_self hγ0)
  obtain ⟨⟨C_E, hC_E, hML1⟩, ⟨C_K, hC_K, hML2⟩⟩ :=
    exists_ml_upper_bounds_of_poleRe_le hm0 hm1 hβ_pos μ (le_max_left _ _)
  let A_sub : ℝ := max C_E 1
  let B_sub : ℝ := C_K * (Real.Gamma m / γ ^ m + 1 / (γ - β))
  have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  have hδ_pos : 0 < γ - β := sub_pos.mpr hβ_lt
  refine ⟨A_sub, by positivity, B_sub, by positivity,
    fun q g G_g hq_cont hg_meas hq_cap hg_growth hGg u (hu : 0 ≤ u) ↦ ?_⟩
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp; nlinarith [le_max_right C_E 1, norm_nonneg (q 0), (by positivity : 0 < B_sub)]
  · have hvoc := caputo_linear_voc_of_bdd_aestronglyMeasurable hm0 hm1 hu_pos.le
      (Mg := G_g * Real.exp (γ * u)) (by positivity) μ (hq_cont.mono Icc_subset_Ici_self)
      (hg_meas.mono_set Ioo_subset_Ioi_self)
      (fun τ hτ ↦ (hg_growth τ hτ.1.le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hγ0.le)) hGg))
      (fun τ hτ ↦ hq_cap τ hτ.1)
    have h1 : Real.exp (-γ * u) *
        ‖q 0 * Complex.mittagLefflerOne (m : ℂ) (μ * ((u ^ m : ℝ) : ℂ))‖ ≤ A_sub * ‖q 0‖ := by
      rw [norm_mul]
      have hexp : Real.exp (-γ * u) * Real.exp (β * u) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
      have h0 : Real.exp (-γ * u) *
            (‖q 0‖ * ‖Complex.mittagLefflerOne (m : ℂ) (μ * ((u ^ m : ℝ) : ℂ))‖) ≤
          C_E * ‖q 0‖ * (Real.exp (-γ * u) * Real.exp (β * u)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hML1 u hu_pos.le)
          (norm_nonneg (q 0))) (Real.exp_pos (-γ * u)).le
        linarith
      have hle : C_E * ‖q 0‖ * (Real.exp (-γ * u) * Real.exp (β * u)) ≤ C_E * ‖q 0‖ :=
        mul_le_of_le_one_right (by positivity) hexp
      nlinarith [le_max_left C_E 1, norm_nonneg (q 0)]
    let K : ℝ → ℂ := fun r ↦ ((r ^ (m - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ))
    have hK_bd : ∀ r : ℝ, 0 < r → ‖K r‖ ≤ C_K * (r ^ (m - 1) + Real.exp (β * r)) := fun r hr ↦ by
      dsimp [K]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hr _).le]
      exact hML2 r hr
    have hint_eq : (∫ τ in Ioo 0 u, ((u - τ) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((u - τ) ^ m : ℝ)) * g τ)) =
        ∫ τ in Ioo 0 u, K (u - τ) * g τ :=
      setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
        dsimp [K]; simp only [mul_assoc]
    have h2 : Real.exp (-γ * u) * ‖∫ τ in Ioo 0 u, ((u - τ) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((u - τ) ^ m : ℝ)) * g τ)‖ ≤ B_sub * G_g := by
      rw [hint_eq]
      exact norm_conv_rpow_exp_le hm0 hβ_pos.le hβ_lt hγ0 hu_pos.le hC_K.le hGg hK_bd
        fun τ hτ ↦ hg_growth τ hτ.1.le
    rw [hvoc]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans (by linarith)

private lemma exists_supercritical_mode_bound {m γ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hγ0 : 0 < γ) {μ : ℂ} (hμ_ne : μ ≠ 0) (hμ_arg : |μ.arg| < m * Real.pi / 2)
    (hγ_lt : γ < (Complex.exp (Complex.log μ * ((1 / m : ℝ) : ℂ))).re) :
    ∃ A_sup > 0, ∃ B_sup > 0, ∀ (q g : ℝ → ℂ) (S_q G_g : ℝ),
      ContinuousOn q (Ici 0) → AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
      (∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 q (μ * q u + g u) u) →
      (∀ u ∈ Ici (0 : ℝ), ‖q u‖ ≤ S_q * Real.exp (γ * u)) →
      (∀ τ ∈ Ici (0 : ℝ), ‖g τ‖ ≤ G_g * Real.exp (γ * τ)) → 0 ≤ S_q → 0 ≤ G_g →
      ∀ u ∈ Ici (0 : ℝ), Real.exp (-γ * u) * ‖q u‖ ≤ A_sup * ‖q 0‖ + B_sup * G_g := by
  let s_i : ℂ := Complex.exp (Complex.log μ * ((1 / m : ℝ) : ℂ))
  have hs_re_gt : γ < s_i.re := hγ_lt
  have hs_re_pos : 0 < s_i.re := lt_trans hγ0 hs_re_gt
  have hδ_pos : 0 < s_i.re - γ := sub_pos.mpr hs_re_gt
  let c_res : ℂ := s_i / ((m : ℂ) * μ)
  let H₁ : ℝ → ℂ := fun r ↦ Complex.mittagLefflerOne (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ)) -
    (1 / (m : ℂ)) * Complex.exp (s_i * (r : ℂ))
  let H₂ : ℝ → ℂ := fun r ↦ ((r ^ (m - 1) : ℝ) : ℂ) *
    Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((r ^ m : ℝ) : ℂ)) -
    c_res * Complex.exp (s_i * (r : ℂ))
  obtain ⟨⟨C_H1, hC_H1, hH₁_ub⟩, ⟨C_H2, hC_H2, hH₂_ub⟩⟩ :=
    exists_ml_residue_error_bounds hm0 hm1 hμ_ne hμ_arg.le
  let A_sup : ℝ := max C_H1 1
  let B_conv : ℝ := C_H2 * (Real.Gamma m / γ ^ m + 1 / γ)
  let B_sup : ℝ := ‖c_res‖ / (s_i.re - γ) + B_conv
  have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  refine ⟨A_sup, by positivity, B_sup, by positivity,
    fun q g S_q G_g hq_cont hg_meas hq_cap hq_growth hg_growth hSq hGg ↦ ?_⟩
  have hm_re : 0 < (m : ℂ).re := by simpa using hm0
  have hH2_conv : ∀ u : ℝ, 0 ≤ u →
      Real.exp (-γ * u) * ‖∫ τ in Ioo 0 u, H₂ (u - τ) * g τ‖ ≤ B_conv * G_g := fun u hu ↦ by
    have hK_bd : ∀ r : ℝ, 0 < r → ‖H₂ r‖ ≤ C_H2 * (r ^ (m - 1) + Real.exp (0 * r)) :=
      fun r hr ↦ by
        dsimp [H₂, c_res, s_i]
        simpa only [zero_mul, Real.exp_zero, one_div, Complex.ofReal_inv] using hH₂_ub r hr
    simpa [B_conv] using norm_conv_rpow_exp_le hm0 le_rfl hγ0 hγ0 hu hC_H2.le hGg hK_bd
      fun τ hτ ↦ hg_growth τ hτ.1.le
  have hvoc_split : ∀ u : ℝ, 0 < u → q u = Complex.exp (s_i * (u : ℂ)) * ((1 / (m : ℂ)) * q 0 +
      c_res * ∫ τ in Ioo 0 u, Complex.exp (-(s_i * (τ : ℂ))) * g τ) +
      q 0 * H₁ u + ∫ τ in Ioo 0 u, H₂ (u - τ) * g τ := fun u hu_pos ↦ by
    have hvoc := caputo_linear_voc_of_bdd_aestronglyMeasurable hm0 hm1 hu_pos.le
      (Mg := G_g * Real.exp (γ * u)) (by positivity) μ (hq_cont.mono Icc_subset_Ici_self)
      (hg_meas.mono_set Ioo_subset_Ioi_self)
      (fun τ hτ ↦ (hg_growth τ hτ.1.le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hγ0.le)) hGg))
      (fun τ hτ ↦ hq_cap τ hτ.1)
    have hml1_eq : Complex.mittagLefflerOne (m : ℂ) (μ * ((u ^ m : ℝ) : ℂ)) =
        (1 / (m : ℂ)) * Complex.exp (s_i * (u : ℂ)) + H₁ u := by dsimp [H₁]; ring
    have hg_bd_u : ∀ τ ∈ Ioo 0 u, ‖g τ‖ ≤ G_g * Real.exp (γ * u) := fun τ hτ ↦
      (hg_growth τ hτ.1.le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hγ0.le)) hGg)
    have hi1 : IntegrableOn (fun τ : ℝ ↦ (c_res * Complex.exp (s_i * ((u - τ : ℝ) : ℂ))) * g τ)
        (Ioo 0 u) := by
      have hc1 : Continuous fun τ : ℝ ↦ c_res * Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) := by fun_prop
      have hc_on : ContinuousOn (fun τ : ℝ ↦ c_res * Complex.exp (s_i * ((u - τ : ℝ) : ℂ)))
          (Icc 0 u) := hc1.continuousOn
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_on
      refine (integrableOn_const (C := max M₁ 0 * (G_g * Real.exp (γ * u)))
        (hs := measure_Ioo_lt_top.ne)).mono'
        (hc1.aestronglyMeasurable.mul (hg_meas.mono_set Ioo_subset_Ioi_self))
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun τ hτ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul ((hM₁ τ (Ioo_subset_Icc_self hτ)).trans (le_max_left _ _))
        (hg_bd_u τ hτ) (norm_nonneg _) (by positivity)
    have hi2 : IntegrableOn (fun τ : ℝ ↦ H₂ (u - τ) * g τ) (Ioo 0 u) := by
      have hc_ml : Continuous fun τ : ℝ ↦
          Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * (((u - τ) ^ m : ℝ) : ℂ)) :=
        (Complex.differentiable_mittagLeffler hm_re (m : ℂ)).continuous.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hm0.le)))
      have hc_exp : Continuous fun τ : ℝ ↦ c_res * Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) := by
        fun_prop
      have hH₂_m : AEStronglyMeasurable (fun τ : ℝ ↦ H₂ (u - τ)) (volume.restrict (Ioo 0 u)) :=
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hτ : _ ∈ Ioo 0 u) ↦
            Or.inl (sub_ne_zero.mpr hτ.2.ne')).aestronglyMeasurable measurableSet_Ioo) |>.mul
          hc_ml.aestronglyMeasurable).sub hc_exp.aestronglyMeasurable)
      have hi_on := (Real.integrableOn_sub_rpow_Ioo hm0 u).add
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
      refine (hi_on.const_mul (C_H2 * (G_g * Real.exp (γ * u)))).mono'
        (hH₂_m.mul (hg_meas.mono_set Ioo_subset_Ioi_self))
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun τ hτ ↦ by
          rw [norm_mul]; simp only [Pi.add_apply]
          exact (mul_le_mul (hH₂_ub (u - τ) (sub_pos.mpr hτ.2)) (hg_bd_u τ hτ)
            (norm_nonneg _) (add_nonneg (Real.rpow_pos_of_pos
              (sub_pos.mpr hτ.2) _).le zero_le_one |> fun h ↦
              mul_nonneg hC_H2.le h)).trans_eq (by ring))
    have hpoint : ∀ τ ∈ Ioo 0 u, ((u - τ) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((u - τ) ^ m : ℝ)) * g τ) =
        (c_res * Complex.exp (s_i * ((u - τ : ℝ) : ℂ))) * g τ + H₂ (u - τ) * g τ := fun τ _ ↦ by
      rw [Complex.real_smul]; dsimp [H₂]; ring
    have hint_split : (∫ τ in Ioo 0 u, ((u - τ) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (μ * ((u - τ) ^ m : ℝ)) * g τ)) =
        Complex.exp (s_i * (u : ℂ)) *
          (c_res * ∫ τ in Ioo 0 u, Complex.exp (-(s_i * (τ : ℂ))) * g τ) +
        ∫ τ in Ioo 0 u, H₂ (u - τ) * g τ := by
      rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_add hi1 hi2]; congr 1
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      have hexp : Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) =
          Complex.exp (s_i * (u : ℂ)) * Complex.exp (-(s_i * (τ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hvoc, hml1_eq, hint_split]; ring
  have ⟨hi_tail_base, _⟩ := integral_Ioi_exp_neg hδ_pos
  have hint_full : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(s_i * (τ : ℂ))) * g τ) (Ioi 0) := by
    refine (hi_tail_base.const_mul G_g).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun τ (hτ : 0 < τ) ↦ ?_)
    rw [norm_mul, Complex.norm_exp]; simp only [Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hexp : Real.exp (-(s_i.re * τ)) * Real.exp (γ * τ) = Real.exp (-(s_i.re - γ) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left (hg_growth τ hτ.le) (Real.exp_pos _).le).trans_eq
      (by rw [← mul_assoc, mul_comm _ G_g, mul_assoc, hexp])
  let I_inf : ℂ := ∫ τ in Ioi (0 : ℝ), Complex.exp (-(s_i * (τ : ℂ))) * g τ
  have hshoot : (1 / (m : ℂ)) * q 0 + c_res * I_inf = 0 := by
    have hexp_decay : ∀ c > 0, Tendsto (fun u : ℝ ↦ Real.exp (-(c * u))) atTop (𝓝 0) := fun c hc ↦
      Real.tendsto_exp_atBot.comp ((Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0)
        tendsto_id).congr fun _ ↦ by simp)
    have ht_lhs : Tendsto (fun u : ℝ ↦ Complex.exp (-(s_i * (u : ℂ))) * q u) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) ?_ (by simpa using (hexp_decay (s_i.re - γ) hδ_pos).const_mul S_q))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [norm_mul, Complex.norm_exp]; simp only [Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hexp : Real.exp (-(s_i.re * u)) * Real.exp (γ * u) = Real.exp (-((s_i.re - γ) * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left (hq_growth u hu) (Real.exp_pos _).le).trans_eq
        (by rw [← mul_assoc, mul_comm _ S_q, mul_assoc, hexp])
    have ht_h1 : Tendsto (fun u : ℝ ↦ Complex.exp (-(s_i * (u : ℂ))) * (q 0 * H₁ u))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) ?_ (by simpa using (hexp_decay s_i.re hs_re_pos).const_mul (‖q 0‖ * C_H1)))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [norm_mul, norm_mul, Complex.norm_exp]; simp only [Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hH₁_ub u hu) (norm_nonneg _))
        (Real.exp_pos _).le).trans_eq (by ring)
    have ht_h2 : Tendsto (fun u : ℝ ↦
        Complex.exp (-(s_i * (u : ℂ))) * ∫ τ in Ioo 0 u, H₂ (u - τ) * g τ) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) ?_
        (by simpa using (hexp_decay (s_i.re - γ) hδ_pos).const_mul (B_conv * G_g)))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [norm_mul, Complex.norm_exp]; simp only [Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hexp : Real.exp (-(s_i.re * u)) =
          Real.exp (-((s_i.re - γ) * u)) * Real.exp (-γ * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hH2_conv u hu) (Real.exp_pos _).le).trans_eq (by ring)
    have ht_int : Tendsto (fun u : ℝ ↦
        ∫ τ in Ioo 0 u, Complex.exp (-(s_i * (τ : ℂ))) * g τ) atTop (𝓝 I_inf) := by
      let f_oi : ℝ → ℂ := fun τ ↦ Complex.exp (-(s_i * (τ : ℂ))) * g τ
      have hconv := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (l := (atTop : Filter ℝ)) (f := f_oi)
        (F := fun u ↦ (Ioo 0 u).indicator f_oi) (μ := volume.restrict (Ioi 0))
        (fun τ : ℝ ↦ G_g * Real.exp (-(s_i.re - γ) * τ))
        (Eventually.of_forall fun u ↦ hint_full.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun u ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
          by_cases hτu : τ ∈ Ioo 0 u
          · simp only [indicator_of_mem hτu, f_oi, norm_mul, Complex.norm_exp, Complex.neg_re,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            have hexp : Real.exp (-(s_i.re * τ)) * Real.exp (γ * τ) =
                Real.exp (-(s_i.re - γ) * τ) := by rw [← Real.exp_add]; congr 1; ring
            exact (mul_le_mul_of_nonneg_left (hg_growth τ hτ.le) (Real.exp_pos _).le).trans_eq
              (by rw [← mul_assoc, mul_comm _ G_g, mul_assoc, hexp])
          · simp only [indicator_of_notMem hτu, norm_zero]; positivity)
        (hi_tail_base.const_mul G_g)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
          refine (tendsto_const_nhds (x := f_oi τ)).congr' ?_
          filter_upwards [eventually_gt_atTop τ] with u hu
          simp [indicator_of_mem (show τ ∈ Ioo 0 u from ⟨hτ, hu⟩)])
      refine hconv.congr fun u ↦ ?_
      by_cases hu : 0 ≤ u
      · rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
      · push Not at hu
        rw [Ioo_eq_empty (not_lt.mpr hu.le), indicator_empty, integral_zero, Measure.restrict_empty,
          integral_zero_measure]
    have ht_rhs : Tendsto (fun u : ℝ ↦ Complex.exp (-(s_i * (u : ℂ))) * q u) atTop
        (𝓝 ((1 / (m : ℂ)) * q 0 + c_res * I_inf)) := by
      have hcomb := (((tendsto_const_nhds (x := (1 / (m : ℂ)) * q 0)).add
        ((tendsto_const_nhds (x := c_res)).mul ht_int)).add (ht_h1.add ht_h2))
      simp only [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [hvoc_split u hu]
      have hcancel : Complex.exp (-(s_i * (u : ℂ))) * Complex.exp (s_i * (u : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      trans (Complex.exp (-(s_i * (u : ℂ))) * Complex.exp (s_i * (u : ℂ))) *
          ((1 / (m : ℂ)) * q 0 +
            c_res * ∫ τ in Ioo 0 u, Complex.exp (-(s_i * (τ : ℂ))) * g τ) +
          Complex.exp (-(s_i * (u : ℂ))) * (q 0 * H₁ u) +
          Complex.exp (-(s_i * (u : ℂ))) * ∫ τ in Ioo 0 u, H₂ (u - τ) * g τ
      · rw [hcancel, one_mul]; ring
      · ring
    exact tendsto_nhds_unique ht_rhs ht_lhs
  intro u (hu : 0 ≤ u)
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp; nlinarith [le_max_right C_H1 1, norm_nonneg (q 0), (by positivity : 0 < B_sup)]
  · have hsplit_oi : I_inf = (∫ τ in Ioo 0 u, Complex.exp (-(s_i * (τ : ℂ))) * g τ) +
        ∫ τ in Ioi u, Complex.exp (-(s_i * (τ : ℂ))) * g τ := by
      dsimp [I_inf]; rw [(Ioc_union_Ioi_eq_Ioi hu_pos.le).symm,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi hu_pos.le)),
        integral_Ioc_eq_integral_Ioo]
    have hcoeff_eq : (1 / (m : ℂ)) * q 0 + c_res * ∫ τ in Ioo 0 u,
        Complex.exp (-(s_i * (τ : ℂ))) * g τ =
        -c_res * ∫ τ in Ioi u, Complex.exp (-(s_i * (τ : ℂ))) * g τ := by
      rw [hsplit_oi, mul_add] at hshoot; linear_combination hshoot
    have hq_rep : q u = -c_res * (∫ τ in Ioi u, Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) * g τ) +
        q 0 * H₁ u + ∫ τ in Ioo 0 u, H₂ (u - τ) * g τ := by
      have hsub : Complex.exp (s_i * (u : ℂ)) *
            (-c_res * ∫ τ in Ioi u, Complex.exp (-(s_i * (τ : ℂ))) * g τ) =
          -c_res * ∫ τ in Ioi u, Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) * g τ := by
        rw [← mul_assoc, mul_comm (Complex.exp _) (-c_res), mul_assoc, ← integral_const_mul]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have hexp : Complex.exp (s_i * (u : ℂ)) * Complex.exp (-(s_i * (τ : ℂ))) =
            Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← mul_assoc, hexp]
      rw [hvoc_split u hu_pos, hcoeff_eq, hsub]
    have hterm1 : Real.exp (-γ * u) *
        ‖-c_res * ∫ τ in Ioi u, Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) * g τ‖ ≤
        (‖c_res‖ / (s_i.re - γ)) * G_g := by
      rw [norm_mul, norm_neg]
      have hrew : ∀ τ : ℝ, Real.exp (s_i.re * (u - τ)) * (G_g * Real.exp (γ * τ)) =
          G_g * Real.exp (γ * u) * Real.exp (-(s_i.re - γ) * (τ - u)) := fun τ ↦ by
        have he : Real.exp (s_i.re * (u - τ)) * Real.exp (γ * τ) =
            Real.exp (γ * u) * Real.exp (-(s_i.re - γ) * (τ - u)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = G_g * (Real.exp (s_i.re * (u - τ)) * Real.exp (γ * τ)) := by ring
          _ = _ := by rw [he, mul_assoc]
      have hint_u : IntegrableOn (fun τ : ℝ ↦
          Real.exp (s_i.re * (u - τ)) * (G_g * Real.exp (γ * τ))) (Ioi u) := by
        simp_rw [hrew]; rw [← integrable_indicator_iff measurableSet_Ioi]
        refine (((integrable_indicator_iff measurableSet_Ioi).mpr
          (hi_tail_base.const_mul (G_g * Real.exp (γ * u)))).comp_sub_right u).congr
          (ae_of_all _ fun τ ↦ ?_)
        by_cases hτ : u < τ <;> simp [hτ, sub_pos]
      have hint_val : (∫ τ in Ioi u, Real.exp (s_i.re * (u - τ)) * (G_g * Real.exp (γ * τ))) =
          G_g * Real.exp (γ * u) * (1 / (s_i.re - γ)) := by
        simp_rw [hrew]; rw [integral_const_mul]; congr 1
        have hshift : (∫ τ in Ioi u, Real.exp (-(s_i.re - γ) * (τ - u))) =
            ∫ r in Ioi (0 : ℝ), Real.exp (-(s_i.re - γ) * r) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_add_right_eq_self (fun τ : ℝ ↦
              (Ioi u).indicator (fun τ ↦ Real.exp (-(s_i.re - γ) * (τ - u))) τ) u]
          congr 1; ext r; by_cases hr : 0 < r
          · simp [hr, show u < r + u by linarith]
          · simp [hr, show ¬ u < r + u by linarith]
        rw [hshift, (integral_Ioi_exp_neg hδ_pos).2]
      have hint_le : ‖∫ τ in Ioi u, Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) * g τ‖ ≤
          G_g * Real.exp (γ * u) * (1 / (s_i.re - γ)) :=
        (norm_integral_le_of_norm_le hint_u (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : u < τ)
          rw [norm_mul, Complex.norm_exp]; simp only [Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_left (hg_growth τ (hu_pos.le.trans hτ.le))
            (Real.exp_pos _).le)).trans_eq
          hint_val
      have hcancel : Real.exp (-γ * u) * Real.exp (γ * u) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-γ * u) * (‖c_res‖ * ‖∫ τ in Ioi u, _‖)
          ≤ (‖c_res‖ / (s_i.re - γ)) * G_g * (Real.exp (-γ * u) * Real.exp (γ * u)) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _))
              (Real.exp_pos _).le).trans_eq (by ring)
        _ = (‖c_res‖ / (s_i.re - γ)) * G_g := by rw [hcancel, mul_one]
    have hterm2 : Real.exp (-γ * u) * ‖q 0 * H₁ u‖ ≤ A_sup * ‖q 0‖ := by
      rw [norm_mul]
      have he1 : Real.exp (-γ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-γ * u) * (‖q 0‖ * ‖H₁ u‖) ≤ 1 * (‖q 0‖ * C_H1) := mul_le_mul he1
            (mul_le_mul_of_nonneg_left (hH₁_ub u hu_pos.le) (norm_nonneg _))
            (by positivity) zero_le_one
        _ ≤ A_sup * ‖q 0‖ := by nlinarith [le_max_left C_H1 1, norm_nonneg (q 0)]
    have hterm3 := hH2_conv u hu_pos.le
    rw [hq_rep]
    have hmul : Real.exp (-γ * u) *
        ‖-c_res * (∫ τ in Ioi u, Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) * g τ) +
          q 0 * H₁ u + ∫ τ in Ioo 0 u, H₂ (u - τ) * g τ‖ ≤
        Real.exp (-γ * u) *
          (‖-c_res * (∫ τ in Ioi u, Complex.exp (s_i * ((u - τ : ℝ) : ℂ)) * g τ)‖ +
            ‖q 0 * H₁ u‖ + ‖∫ τ in Ioo 0 u, H₂ (u - τ) * g τ‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        (Real.exp_pos (-γ * u)).le
    rw [mul_add, mul_add] at hmul
    dsimp [B_sup]; linarith

private def vecCDot {n : ℕ} (w : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  { toLinearMap :=
      { toFun := fun v ↦ dotProduct w (fun i ↦ (v i : ℂ))
        map_add' := fun a b ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by simp [dotProduct, mul_left_comm, Finset.mul_sum] }
    cont := by
      change Continuous fun v : Fin n → ℝ ↦ ∑ i : Fin n, w i * (v i : ℂ)
      fun_prop }

private lemma vecCDot_apply {n : ℕ} (w : Fin n → ℂ) (v : Fin n → ℝ) :
    vecCDot w v = dotProduct w (fun i ↦ (v i : ℂ)) := rfl

private lemma exists_schur_upperTriangular_with_unstable_diag {n : ℕ}
    {m : ℝ} (hm0 : 0 < m) (J : Matrix (Fin n) (Fin n) ℝ)
    {lam_init : ℂ} (hcp_init : Polynomial.aeval lam_init (Matrix.charpoly J) = 0)
    (hlam_init_ne : lam_init ≠ 0) (harg_init : |lam_init.arg| < m * Real.pi / 2) :
    ∃ (P P_inv T : Matrix (Fin n) (Fin n) ℂ) (i_star : Fin n),
      P * P_inv = 1 ∧ P_inv * P = 1 ∧ T = P_inv * J.map (algebraMap ℝ ℂ) * P ∧
      T.IsUpperTriangular ∧ Polynomial.aeval (T i_star i_star) (Matrix.charpoly J) = 0 ∧
      0 < modePoleRe m (T i_star i_star) ∧
      ∀ i : Fin n, modePoleRe m (T i i) ≤ modePoleRe m (T i_star i_star) := by
  let JC : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  obtain ⟨Q, hQ_mem, hT_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular JC
  have hPP_inv : (Q : Matrix (Fin n) (Fin n) ℂ) * star Q = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hQ_mem
  have hP_invP : (star Q : Matrix (Fin n) (Fin n) ℂ) * Q = 1 := mul_eq_one_comm.mp hPP_inv
  let T : Matrix (Fin n) (Fin n) ℂ := star Q * JC * Q
  have hcp_JC : JC.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i)) :=
    Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hQ_mem hT_tri
  have hroots : ∀ μ : ℂ, Polynomial.aeval μ (Matrix.charpoly J) = 0 ↔ ∃ i : Fin n, T i i = μ := by
    intro μ
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map J (algebraMap ℝ ℂ)]
    change Polynomial.eval μ JC.charpoly = 0 ↔ _
    rw [hcp_JC, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    exact exists_congr fun _ ↦ eq_comm
  obtain ⟨i₀, hi₀_eq⟩ := (hroots lam_init).mp hcp_init
  obtain ⟨i_star, _, hi_star_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n ↦ modePoleRe m (T i i)) ⟨i₀, Finset.mem_univ i₀⟩
  have hs_pos : 0 < modePoleRe m (T i_star i_star) := lt_of_lt_of_le
    (by rw [hi₀_eq]; exact (modePoleRe_pos_iff hm0).mpr ⟨hlam_init_ne, harg_init⟩)
    (hi_star_max i₀ (Finset.mem_univ i₀))
  exact ⟨Q, star Q, T, i_star, hPP_inv, hP_invP, rfl, hT_tri,
    (hroots (T i_star i_star)).mpr ⟨i_star, rfl⟩, hs_pos, fun i ↦ hi_star_max i (Finset.mem_univ i)⟩

private lemma exists_perron_growth_of_small_rem {n : ℕ} [NeZero n] {m γ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hγ0 : 0 < γ)
    (J : Matrix (Fin n) (Fin n) ℝ) (P P_inv T : Matrix (Fin n) (Fin n) ℂ)
    (hPP_inv : P * P_inv = 1) (_hP_invP : P_inv * P = 1)
    (hT_def : T = P_inv * J.map (algebraMap ℝ ℂ) * P) (hT_tri : T.IsUpperTriangular)
    (hγ_ne_all : ∀ i : Fin n, modePoleRe m (T i i) ≠ γ) :
    ∃ η_p > 0, ∃ C_perron > 0, ∀ (ε α η : ℝ), 0 < ε → 0 ≤ α → 0 ≤ η → η ≤ η_p →
      ∀ (y r_fn : ℝ → (Fin n → ℝ)), ContinuousOn y (Ici 0) → ‖y 0‖ ≤ α →
        (∀ u ∈ Ici (0 : ℝ), ‖y u‖ ≤ ε) →
        (∀ u ∈ Ici (0 : ℝ), ‖r_fn u‖ ≤ η * ‖y u‖) →
        (∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 y (J.mulVec (y u) + r_fn u) u) →
        ∀ u ∈ Ici (0 : ℝ), ‖y u‖ ≤ C_perron * α * Real.exp (γ * u) := by
  have hmode_ex : ∀ i : Fin n, ∃ A_i > 0, ∃ B_i > 0,
      ∀ (q_i g_i : ℝ → ℂ) (S_q G_g : ℝ),
        ContinuousOn q_i (Ici 0) → AEStronglyMeasurable g_i (volume.restrict (Ioi 0)) →
        (∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 q_i (T i i * q_i u + g_i u) u) →
        (∀ u ∈ Ici (0 : ℝ), ‖q_i u‖ ≤ S_q * Real.exp (γ * u)) →
        (∀ τ ∈ Ici (0 : ℝ), ‖g_i τ‖ ≤ G_g * Real.exp (γ * τ)) → 0 ≤ S_q → 0 ≤ G_g →
        ∀ u ∈ Ici (0 : ℝ), Real.exp (-γ * u) * ‖q_i u‖ ≤ A_i * ‖q_i 0‖ + B_i * G_g := by
    intro i; rcases lt_or_gt_of_ne (hγ_ne_all i) with hlt | hgt
    · obtain ⟨A_s, hAs, B_s, hBs, hbd⟩ := exists_subcritical_mode_bound hm0 hm1 hγ0 (T i i) hlt
      exact ⟨A_s, hAs, B_s, hBs, fun q_i g_i _ G_g hqc hgm hqcap _ hgg _ hGg u hu ↦
        hbd q_i g_i G_g hqc hgm hqcap hgg hGg u hu⟩
    · have hunst_i := (modePoleRe_pos_iff hm0).mp (lt_trans hγ0 hgt)
      have hgt' : γ < (Complex.exp (Complex.log (T i i) * ((1 / m : ℝ) : ℂ))).re := by
        have heq : modePoleRe m (T i i) =
            (Complex.exp (Complex.log (T i i) * ((1 / m : ℝ) : ℂ))).re := by
          rw [modePoleRe_def]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (And.intro hunst_i.1 hunst_i.2.le) h
        rwa [heq] at hgt
      exact exists_supercritical_mode_bound hm0 hm1 hγ0 hunst_i.1 hunst_i.2 hgt'
  choose A_i hAi_pos B_i hBi_pos hmode_i using hmode_ex
  let A_diag : ℝ := (∑ i : Fin n, A_i i) + 1
  let B_diag : ℝ := (∑ i : Fin n, B_i i) + 1
  have hA_diag_pos : 0 < A_diag := by
    have : 0 ≤ ∑ i : Fin n, A_i i := Finset.sum_nonneg fun i _ ↦ (hAi_pos i).le; linarith
  have hB_diag_pos : 0 < B_diag := by
    have : 0 ≤ ∑ i : Fin n, B_i i := Finset.sum_nonneg fun i _ ↦ (hBi_pos i).le; linarith
  have hmode_all : ∀ (i : Fin n) (q_i g_i : ℝ → ℂ) (S_q G_g : ℝ),
      ContinuousOn q_i (Ici 0) → AEStronglyMeasurable g_i (volume.restrict (Ioi 0)) →
      (∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 q_i (T i i * q_i u + g_i u) u) →
      (∀ u ∈ Ici (0 : ℝ), ‖q_i u‖ ≤ S_q * Real.exp (γ * u)) →
      (∀ τ ∈ Ici (0 : ℝ), ‖g_i τ‖ ≤ G_g * Real.exp (γ * τ)) → 0 ≤ S_q → 0 ≤ G_g →
      ∀ u ∈ Ici (0 : ℝ), Real.exp (-γ * u) * ‖q_i u‖ ≤ A_diag * ‖q_i 0‖ + B_diag * G_g :=
    fun i q_i g_i S_q G_g hqc hgm hqcap hqg hgg hSq hGg u hu ↦ by
      have hAi : A_i i ≤ A_diag := (Finset.single_le_sum (fun j _ ↦ (hAi_pos j).le)
        (Finset.mem_univ i)).trans (by dsimp [A_diag]; linarith)
      have hBi : B_i i ≤ B_diag := (Finset.single_le_sum (fun j _ ↦ (hBi_pos j).le)
        (Finset.mem_univ i)).trans (by dsimp [B_diag]; linarith)
      exact (hmode_i i q_i g_i S_q G_g hqc hgm hqcap hqg hgg hSq hGg u hu).trans
        (add_le_add (mul_le_mul_of_nonneg_right hAi (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hBi hGg))
  let C_P : ℝ := (∑ i : Fin n, ∑ j : Fin n, (‖P i j‖ + ‖P_inv i j‖)) + 1
  have hC_P_pos : 0 < C_P := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (‖P i j‖ + ‖P_inv i j‖) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hP_entry : ∀ i j : Fin n, ‖P i j‖ ≤ C_P ∧ ‖P_inv i j‖ ≤ C_P := fun i j ↦ by
    have h1 := Finset.single_le_sum
      (fun j' _ ↦ add_nonneg (norm_nonneg (P i j')) (norm_nonneg (P_inv i j'))) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, (‖P i' j'‖ + ‖P_inv i' j'‖))
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_univ i)
    dsimp [C_P]; exact ⟨by linarith [norm_nonneg (P_inv i j)], by linarith [norm_nonneg (P i j)]⟩
  have hPinv_row : ∀ (u : Fin n → ℂ) (i : Fin n), ‖(P_inv.mulVec u) i‖ ≤ C_P * ‖u‖ := fun u i ↦ by
    dsimp [Matrix.mulVec, dotProduct]
    have hsum_Pinv : (∑ j : Fin n, ‖P_inv i j‖) ≤ C_P := by
      have h1 : (∑ j : Fin n, ‖P_inv i j‖) ≤ ∑ j : Fin n, (‖P i j‖ + ‖P_inv i j‖) :=
        Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_left (norm_nonneg _)
      have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin n, (‖P i' j‖ + ‖P_inv i' j‖))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i)
      dsimp [C_P]; linarith
    calc ‖∑ j : Fin n, P_inv i j * u j‖
        ≤ ∑ j : Fin n, ‖P_inv i j * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖P_inv i j‖ * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖P_inv i j‖) * ‖u‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ C_P * ‖u‖ := mul_le_mul_of_nonneg_right hsum_Pinv (norm_nonneg _)
  have hP_row : ∀ (u : Fin n → ℂ) (i : Fin n),
      ‖(P.mulVec u) i‖ ≤ C_P * ∑ j : Fin n, ‖u j‖ := fun u i ↦ by
    dsimp [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hP_entry i j).1 (norm_nonneg _)).trans_eq
      (Finset.mul_sum _ _ _).symm)
  let C_T : ℝ := (∑ i : Fin n, ∑ j : Fin n, ‖T i j‖) + 1
  have hT_entry : ∀ i j : Fin n, ‖T i j‖ ≤ C_T := fun i j ↦ by
    have h1 := Finset.single_le_sum (fun j' _ ↦ norm_nonneg (T i j')) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, ‖T i' j'‖)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    dsimp [C_T]; linarith
  let ρ_b : ℝ := min 1 (1 / (2 * (n : ℝ) * B_diag * (C_T + 1) + 1))
  have hρ_pos : 0 < ρ_b := by positivity
  have hρ_le1 : ρ_b ≤ 1 := min_le_left _ _
  have hρ_step : B_diag * C_T * ρ_b ≤ 1 / (2 * (n : ℝ)) := by
    have hden_pos : 0 < 2 * (n : ℝ) * B_diag * (C_T + 1) + 1 := by positivity
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    calc B_diag * C_T * ρ_b
        ≤ B_diag * C_T * (1 / (2 * (n : ℝ) * B_diag * (C_T + 1) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ 1 / (2 * (n : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
  let B_eta : ℝ := (n : ℝ) * B_diag * C_P ^ 2 / ρ_b ^ n + 1
  let C_S : ℝ := 4 * (n : ℝ) * A_diag * C_P / ρ_b ^ n + 1
  refine ⟨1 / (4 * B_eta), by positivity, C_P * C_S, by positivity, ?_⟩
  intro ε α η hε hα hη hη_le y r_fn hy_cont hy0 hy_bd hr_bd hcap_y
  let JC : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  let q : ℝ → (Fin n → ℂ) := fun u ↦ P_inv.mulVec (fun j ↦ (y u j : ℂ))
  let r_q : ℝ → (Fin n → ℂ) := fun u ↦ P_inv.mulVec (fun j ↦ (r_fn u j : ℂ))
  have hq_cont : ∀ i : Fin n, ContinuousOn (fun u ↦ q u i) (Ici 0) := fun i ↦
    (vecCDot (fun j ↦ P_inv i j)).continuous.comp_continuousOn hy_cont
  let g_coord : Fin n → ℝ → ℂ := fun i u ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), T i j * q u j) + r_q u i
  have hq_cap : ∀ (i : Fin n) (u : ℝ), u ∈ Ioi (0 : ℝ) →
      HasCaputoDerivAt m 0 (fun s ↦ q s i) (T i i * q u i + g_coord i u) u := fun i u hu ↦ by
    have hL := PaperLib.ContinuousLinearMap.comp_hasCaputoDerivAt (vecCDot (fun j ↦ P_inv i j)) hm1
      (hy_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (u + 1) ⊆ Ici 0))
      (⟨hu, lt_add_one u⟩ : u ∈ Ioo 0 (u + 1)) (hcap_y u hu)
    have hL_val : vecCDot (fun j ↦ P_inv i j) (J.mulVec (y u) + r_fn u) =
        T i i * q u i + g_coord i u := by
      rw [map_add]; dsimp [vecCDot_apply, r_q, g_coord]
      have hJC : (fun j : Fin n ↦ ((J.mulVec (y u)) j : ℂ)) =
          JC.mulVec (fun j ↦ (y u j : ℂ)) := by
        ext j; simp [JC, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      have hT_mul :
          (P_inv.mulVec (JC.mulVec (fun j ↦ (y u j : ℂ)))) i = (T.mulVec (q u)) i := by
        dsimp [q, JC]
        calc (P_inv.mulVec ((J.map (algebraMap ℝ ℂ)).mulVec (fun j ↦ (y u j : ℂ)))) i
            = ((P_inv * J.map (algebraMap ℝ ℂ)).mulVec (fun j ↦ (y u j : ℂ))) i := by
                rw [Matrix.mulVec_mulVec]
          _ = (((P_inv * J.map (algebraMap ℝ ℂ)) * (P * P_inv)).mulVec
                (fun j ↦ (y u j : ℂ))) i := by
                rw [hPP_inv, Matrix.mul_one]
          _ = (((P_inv * J.map (algebraMap ℝ ℂ) * P) * P_inv).mulVec
                (fun j ↦ (y u j : ℂ))) i := by
                simp only [Matrix.mul_assoc]
          _ = (T.mulVec (P_inv.mulVec (fun j ↦ (y u j : ℂ)))) i := by
                rw [← hT_def, Matrix.mulVec_mulVec]
      have hvec : (fun j : Fin n ↦ P_inv i j) ⬝ᵥ (fun j ↦ ((J.mulVec (y u)) j : ℂ)) =
          (T.mulVec (q u)) i := by rw [← hT_mul, hJC]; rfl
      have hsum_split : (∑ j : Fin n, T i j * q u j) =
          T i i * q u i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), T i j * q u j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ i < j), add_comm]
        congr 1
        refine Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun h ↦ by simp at h)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        rw [hT_tri (lt_of_le_of_ne hj hji), zero_mul]
      rw [hvec, Matrix.mulVec, dotProduct, hsum_split]
      dsimp only [r_q, Matrix.mulVec]; ring
    change HasCaputoDerivAt m 0 (fun s ↦ q s i)
      (vecCDot (fun j ↦ P_inv i j) (J.mulVec (y u) + r_fn u)) u at hL
    rwa [hL_val] at hL
  let S : Fin n → ℝ := fun i ↦ sSup ((fun u : ℝ ↦ Real.exp (-γ * u) * ‖q u i‖) '' Ici 0)
  have hS_bdd : ∀ i : Fin n, BddAbove ((fun u : ℝ ↦ Real.exp (-γ * u) * ‖q u i‖) '' Ici 0) :=
    fun i ↦ ⟨C_P * ε, by
      rintro _ ⟨u, (hu : 0 ≤ u), rfl⟩
      have he1 : Real.exp (-γ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hq_bd : ‖q u i‖ ≤ C_P * ε := (hPinv_row _ i).trans (mul_le_mul_of_nonneg_left
        (by rw [pi_norm_le_iff_of_nonneg hε.le]; intro k
            simpa using (norm_le_pi_norm (y u) k).trans (hy_bd u hu)) hC_P_pos.le)
      exact (mul_le_of_le_one_left (norm_nonneg _) he1).trans hq_bd⟩
  have hS_nn : ∀ i : Fin n, 0 ≤ S i := fun i ↦
    le_csSup_of_le (hS_bdd i) ⟨0, self_mem_Ici, rfl⟩ (by positivity)
  have hq_growth : ∀ (i : Fin n) (u : ℝ), u ∈ Ici (0 : ℝ) →
      ‖q u i‖ ≤ S i * Real.exp (γ * u) := fun i u hu ↦ by
    have h1 := le_csSup (hS_bdd i) ⟨u, hu, rfl⟩
    have hcancel : Real.exp (γ * u) * Real.exp (-γ * u) = 1 := by rw [← Real.exp_add]; simp
    calc ‖q u i‖ = Real.exp (γ * u) * (Real.exp (-γ * u) * ‖q u i‖) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ S i * Real.exp (γ * u) := by
          rw [mul_comm (S i)]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  let S_sum : ℝ := ∑ k : Fin n, S k
  have hS_sum_nn : 0 ≤ S_sum := Finset.sum_nonneg fun k _ ↦ hS_nn k
  have hy_le_S : ∀ u ∈ Ici (0 : ℝ), ‖y u‖ ≤ C_P * S_sum * Real.exp (γ * u) := fun u hu ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    have hPq : P.mulVec (q u) = fun j ↦ (y u j : ℂ) := by
      dsimp [q]; rw [Matrix.mulVec_mulVec, hPP_inv, Matrix.one_mulVec]
    rw [show ‖y u i‖ = ‖(P.mulVec (q u)) i‖ by rw [congrFun hPq i, Complex.norm_real]]
    calc ‖(P.mulVec (q u)) i‖ ≤ C_P * ∑ j : Fin n, ‖q u j‖ := hP_row (q u) i
      _ ≤ C_P * ∑ j : Fin n, S j * Real.exp (γ * u) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hq_growth j u hu) hC_P_pos.le
      _ = C_P * S_sum * Real.exp (γ * u) := by rw [← Finset.sum_mul]; dsimp [S_sum]; ring
  have hS_step : ∀ i : Fin n, S i ≤ A_diag * ‖q 0 i‖ + B_diag *
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖T i j‖ * S j) +
        C_P ^ 2 * η * S_sum) := fun i ↦ by
    refine csSup_le ⟨Real.exp (-γ * 0) * ‖q 0 i‖, 0, self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    let G_i : ℝ :=
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖T i j‖ * S j) + C_P ^ 2 * η * S_sum
    have hg_meas : AEStronglyMeasurable (g_coord i) (volume.restrict (Ioi 0)) := by
      have hcap_m : Measurable (caputoRegularizedDeriv m 0 (fun s ↦ q s i)) := by
        have hfn : caputoRegularizedDeriv m 0 (fun s ↦ q s i) = fun t ↦
            if m = 1 then deriv (fun s ↦ q s i) t
            else deriv (riemannLiouvilleIntegral (1 - m) 0 (fun s ↦ q s i - q 0 i)) t :=
          funext fun t ↦ by simp only [caputoRegularizedDeriv_def, riemannLiouvilleDeriv_def]
        rw [hfn]; split_ifs <;> exact measurable_deriv _
      have hq_m : AEStronglyMeasurable (fun u ↦ T i i * q u i) (volume.restrict (Ioi 0)) :=
        (((hq_cont i).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi).const_mul (T i i)
      refine (hcap_m.aestronglyMeasurable.sub hq_m).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsub : ((caputoRegularizedDeriv m 0 fun s ↦ q s i) - fun u ↦ T i i * q u i) s =
          caputoRegularizedDeriv m 0 (fun s ↦ q s i) s - T i i * q s i := rfl
      rw [hsub, (hq_cap i s hs).caputoRegularizedDeriv]; ring
    have hg_growth : ∀ τ ∈ Ici (0 : ℝ), ‖g_coord i τ‖ ≤ G_i * Real.exp (γ * τ) := fun τ hτ ↦ by
      have h1_g : ‖∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), T i j * q τ j‖ ≤
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖T i j‖ * S j) *
            Real.exp (γ * τ) := by
        calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), T i j * q τ j‖
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
                (‖T i j‖ * S j) * Real.exp (γ * τ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_left (hq_growth j τ hτ) (norm_nonneg _))
          _ = _ := (Finset.sum_mul _ _ _).symm
      have h2_g : ‖r_q τ i‖ ≤ C_P ^ 2 * η * S_sum * Real.exp (γ * τ) := by
        have hr_bd' : ‖(fun k : Fin n ↦ (r_fn τ k : ℂ))‖ ≤
            η * (C_P * S_sum * Real.exp (γ * τ)) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
          simp only [Complex.norm_real, Real.norm_eq_abs]
          exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ k)).trans
            ((hr_bd τ hτ).trans (mul_le_mul_of_nonneg_left (hy_le_S τ hτ) hη))
        exact (hPinv_row _ i).trans
          ((mul_le_mul_of_nonneg_left hr_bd' hC_P_pos.le).trans_eq (by ring))
      exact (norm_add_le _ _).trans ((add_le_add h1_g h2_g).trans_eq (by dsimp [G_i]; ring))
    have hGi_nn : 0 ≤ G_i := add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hS_nn j))
      (mul_nonneg (mul_nonneg (pow_nonneg hC_P_pos.le 2) hη) hS_sum_nn)
    exact hmode_all i (fun s ↦ q s i) (g_coord i) (S i) G_i (hq_cont i) hg_meas
      (hq_cap i) (hq_growth i) hg_growth (hS_nn i) hGi_nn u hu
  let w_back : Fin n → ℝ := fun i ↦ ρ_b ^ (n - 1 - i.val)
  have hw_pos : ∀ i : Fin n, 0 < w_back i := fun _ ↦ by dsimp [w_back]; positivity
  have hw_le1 : ∀ i : Fin n, w_back i ≤ 1 := fun _ ↦ pow_le_one₀ hρ_pos.le hρ_le1
  have hw_ge_pow : ∀ i : Fin n, ρ_b ^ n ≤ w_back i := fun _ ↦
    pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by omega)
  let W_sum : ℝ := ∑ i : Fin n, w_back i * S i
  have hS_le_W : S_sum ≤ W_sum / ρ_b ^ n := by
    rw [le_div_iff₀ (by positivity)]
    calc S_sum * ρ_b ^ n = ∑ i : Fin n, S i * ρ_b ^ n := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin n, w_back i * S i := Finset.sum_le_sum fun i _ ↦ by
          rw [mul_comm (w_back i)]; exact mul_le_mul_of_nonneg_left (hw_ge_pow i) (hS_nn i)
  have hq0_sum : (∑ i : Fin n, ‖q 0 i‖) ≤ (n : ℝ) * C_P * α := by
    have hq0_i : ∀ i : Fin n, ‖q 0 i‖ ≤ C_P * α := fun i ↦ (hPinv_row _ i).trans
      (mul_le_mul_of_nonneg_left (by
        rw [pi_norm_le_iff_of_nonneg hα]; intro j
        simpa using (norm_le_pi_norm (y 0) j).trans hy0) hC_P_pos.le)
    exact (Finset.sum_le_sum fun i _ ↦ hq0_i i).trans_eq (by simp [Finset.sum_const]; ring)
  have h_init : (∑ i : Fin n, w_back i * (A_diag * ‖q 0 i‖)) ≤ A_diag * ((n : ℝ) * C_P * α) :=
    ((Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (by positivity) (hw_le1 i)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hq0_sum hA_diag_pos.le)
  have h_tri_sum : (∑ i : Fin n, w_back i *
      (B_diag * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖T i j‖ * S j)) ≤
      (1 / 2) * W_sum := by
    have h_row : ∀ i : Fin n, w_back i *
        (B_diag * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖T i j‖ * S j) ≤
        (1 / (2 * (n : ℝ))) * W_sum := fun i ↦ by
      calc w_back i * (B_diag * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ‖T i j‖ * S j)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
              (1 / (2 * (n : ℝ))) * (w_back j * S j) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
            have hij : i < j := (Finset.mem_filter.mp hj).2
            have hratio : w_back i / w_back j ≤ ρ_b := by
              dsimp [w_back]
              have hexp : n - 1 - i.val = (n - 1 - j.val) + (j.val - i.val) := by omega
              rw [hexp, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hρ_pos.ne')]
              exact pow_le_of_le_one hρ_pos.le hρ_le1 (by omega)
            have hcoeff : w_back i * (B_diag * ‖T i j‖) ≤ (1 / (2 * (n : ℝ))) * w_back j := by
              rw [← div_le_iff₀ (hw_pos j)]
              exact ((by ring : w_back i * (B_diag * ‖T i j‖) / w_back j =
                B_diag * ‖T i j‖ * (w_back i / w_back j)).le.trans
                (mul_le_mul (mul_le_mul_of_nonneg_left (hT_entry i j) hB_diag_pos.le) hratio
                  (by positivity) (by positivity))).trans hρ_step
            calc w_back i * (B_diag * (‖T i j‖ * S j))
                = (w_back i * (B_diag * ‖T i j‖)) * S j := by ring
              _ ≤ ((1 / (2 * (n : ℝ))) * w_back j) * S j :=
                  mul_le_mul_of_nonneg_right hcoeff (hS_nn j)
              _ = (1 / (2 * (n : ℝ))) * (w_back j * S j) := by ring
        _ ≤ ∑ j : Fin n, (1 / (2 * (n : ℝ))) * (w_back j * S j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
              mul_nonneg (by positivity) (mul_nonneg (hw_pos j).le (hS_nn j))
        _ = (1 / (2 * (n : ℝ))) * W_sum := by rw [← Finset.mul_sum]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact (Finset.sum_le_sum fun i _ ↦ h_row i).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_ne])
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hS_nn i)
  have h_eta_sum : (∑ i : Fin n, w_back i * (B_diag * (C_P ^ 2 * η * S_sum))) ≤
      B_eta * η * W_sum := by
    have h1 : (∑ i : Fin n, w_back i * (B_diag * (C_P ^ 2 * η * S_sum))) ≤
        (n : ℝ) * B_diag * C_P ^ 2 * η * (W_sum / ρ_b ^ n) :=
      ((Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (by positivity) (hw_le1 i)).trans_eq
        (by simp [Finset.sum_const]; ring)).trans
        (mul_le_mul_of_nonneg_left hS_le_W (by positivity))
    have hB_le : (n : ℝ) * B_diag * C_P ^ 2 / ρ_b ^ n ≤ B_eta := by
      dsimp [B_eta]; linarith
    exact h1.trans (calc (n : ℝ) * B_diag * C_P ^ 2 * η * (W_sum / ρ_b ^ n)
        = ((n : ℝ) * B_diag * C_P ^ 2 / ρ_b ^ n) * (η * W_sum) := by ring
      _ ≤ B_eta * (η * W_sum) := mul_le_mul_of_nonneg_right hB_le (mul_nonneg hη hW_nn)
      _ = B_eta * η * W_sum := by ring)
  have hW_ineq : W_sum ≤ A_diag * ((n : ℝ) * C_P * α) + (1 / 2) * W_sum + B_eta * η * W_sum := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦
      mul_le_mul_of_nonneg_left (hS_step i) (hw_pos i).le
    simp only [mul_add, Finset.sum_add_distrib] at h1; linarith
  have hB_eta_le : B_eta * η ≤ 1 / 4 := by
    have hB_pos : 0 < B_eta := by dsimp [B_eta]; positivity
    rw [le_div_iff₀ (by positivity)] at hη_le; linarith
  have hW_le : W_sum ≤ 4 * (A_diag * ((n : ℝ) * C_P * α)) := by nlinarith
  have hS_sum_le : S_sum ≤ C_S * α :=
    (hS_le_W.trans (div_le_div_of_nonneg_right hW_le (by positivity))).trans
      (by rw [show 4 * (A_diag * ((n : ℝ) * C_P * α)) / ρ_b ^ n =
          (4 * (n : ℝ) * A_diag * C_P / ρ_b ^ n) * α by ring]
          exact mul_le_mul_of_nonneg_right (by dsimp [C_S]; linarith) hα)
  exact fun u hu ↦ calc ‖y u‖
      ≤ C_P * S_sum * Real.exp (γ * u) := hy_le_S u hu
    _ ≤ C_P * (C_S * α) * Real.exp (γ * u) := by gcongr
    _ = C_P * C_S * α * Real.exp (γ * u) := by ring

/-- **Matignon's linearization instability theorem**: for an autonomous Caputo fractional
differential equation $({}^C D_{t_0^+}^m x)(t) = f(x(t))$ of order $m \in (0, 1]$ on a set
$U \subseteq \mathbb{R}^n$, if $x^*$ is an equilibrium ($f(x^*) = 0$) where $f$ is Fréchet
differentiable with Jacobian $J = D f(x^*)$ having at least one nonzero complex eigenvalue
$\lambda \in \mathbb{C}$ in the open unstable sector $|\arg(\lambda)| < m \pi / 2$, then $x^*$
is not Lyapunov stable in $U$. -/
public theorem not_isCaputoLyapunovStable_of_hasFDerivAt_unstable {n : ℕ} {m t₀ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin n → ℝ)} {xstar : Fin n → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_eq : f xstar = 0)
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hf_deriv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) xstar)
    (hunst : ∃ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 ∧
      lam ≠ 0 ∧ |Complex.arg lam| < m * Real.pi / 2) :
    ¬ IsCaputoLyapunovStableOn m f t₀ U xstar := by
  intro hstable
  obtain ⟨lam_init, hcp_init, hlam_init_ne, harg_init⟩ := hunst
  by_cases hn0 : n = 0
  · let _ : IsEmpty (Fin n) := hn0 ▸ Fin.isEmpty
    change Polynomial.aeval lam_init (Matrix.charmatrix J).det = 0 at hcp_init
    rw [Matrix.det_isEmpty, map_one] at hcp_init
    exact one_ne_zero hcp_init
  · have : NeZero n := ⟨hn0⟩
    let JC : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
    obtain ⟨P, P_inv, T, i_star, hPP_inv, hP_invP, hT_def, hT_tri,
      hcp_lam_star, hs_star_pos, _⟩ :=
      exists_schur_upperTriangular_with_unstable_diag hm0 J hcp_init hlam_init_ne harg_init
    let lam_star : ℂ := T i_star i_star
    let s_star : ℝ := modePoleRe m lam_star
    have hlam_star_unst := (modePoleRe_pos_iff hm0).mp hs_star_pos
    let S_poles : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ modePoleRe m (T i i))
    obtain ⟨γ, hγ_mem, hγ_not_pole⟩ :=
      ((Set.Ioo_infinite hs_star_pos).sdiff S_poles.finite_toSet).nonempty
    have hγ0 : 0 < γ := hγ_mem.1; have hγ_lt_s : γ < s_star := hγ_mem.2
    have hγ_ne_all : ∀ i : Fin n, modePoleRe m (T i i) ≠ γ := fun i heq ↦
      hγ_not_pole (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩))
    obtain ⟨η_p, hη_p, C_perron, hC_perron, hperron_bd⟩ := exists_perron_growth_of_small_rem
      hm0 hm1 hγ0 J P P_inv T hPP_inv hP_invP hT_def hT_tri hγ_ne_all
    obtain ⟨w, hw_ne, hw_left⟩ := exists_left_eigvec_of_aeval_charpoly_eq_zero J hcp_lam_star
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin n, w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    let y_dir : Fin n → ℝ := Pi.single j₀ 1
    have hy_dir_norm : ‖y_dir‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      dsimp [y_dir]; rw [Pi.single_apply]; split_ifs <;> simp
    obtain ⟨hs₀_eq, ⟨R₀, hR₀_ge1, c₀, hc₀_pos, hML1_lb⟩, ⟨C_K_star, hCK_star_pos, hML2_ub⟩⟩ :=
      exists_unstable_ml_bounds hm0 hm1 hlam_star_unst.1 hlam_star_unst.2
    have hs₀_re_eq : (Complex.exp (Complex.log lam_star * ((1 / m : ℝ) : ℂ))).re = s_star := by
      dsimp [s_star]; rw [modePoleRe_def]
      exact (ite_eq_left_iff.mpr fun h ↦
        absurd (And.intro hlam_star_unst.1 hlam_star_unst.2.le) h).symm
    rw [hs₀_re_eq] at hML1_lb hML2_ub
    let w_norm : ℝ := (∑ i : Fin n, ‖w i‖) + 1
    let δ_sg : ℝ := s_star - γ
    have hδ_sg_pos : 0 < δ_sg := sub_pos.mpr hγ_lt_s
    let M_um : ℝ := 1 / (m * δ_sg) + 1
    let C_duh : ℝ := C_K_star * w_norm * C_perron * (M_um + 1 / δ_sg) + 1
    let η : ℝ := min η_p ((c₀ * ‖w j₀‖) / (2 * C_duh))
    have hη_pos : 0 < η := by have : 0 < ‖w j₀‖ := norm_pos_iff.mpr hj₀_ne; positivity
    obtain ⟨r_rem, hr_rem_pos, hrem_spec⟩ := Metric.tendsto_nhds_nhds.mp
      (hasFDerivAt_iff_tendsto.mp hf_deriv) η hη_pos
    have hrem_ball : ∀ v : Fin n → ℝ, ‖v‖ < r_rem → ‖f (xstar + v) - J.mulVec v‖ ≤ η * ‖v‖ := by
      intro v hv; rcases eq_or_ne v 0 with rfl | hv_ne
      · simp [hf_eq]
      · have h1 := hrem_spec (x := xstar + v) (by simpa [dist_eq_norm] using hv)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hf_eq, sub_zero,
          add_sub_cancel_left, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          inv_mul_eq_div, div_lt_iff₀ (norm_pos_iff.mpr hv_ne)] at h1
        exact h1.le
    let ε : ℝ := min (r_rem / 2) 1; have hε_pos : 0 < ε := by positivity
    obtain ⟨_, _, hlyap⟩ := isCaputoLyapunovStableOn_iff m f t₀ U xstar |>.mp hstable
    obtain ⟨δ, hδ_pos, _, hex_sol, hball_sol⟩ := hlyap ε hε_pos
    let α : ℝ := min (δ / 2) (ε / 2); have hα_pos : 0 < α := by positivity
    let x₀ : Fin n → ℝ := xstar + α • y_dir
    have hx₀_ball : x₀ ∈ Metric.ball xstar δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hα_pos.le]
      have := mul_le_mul_of_nonneg_left hy_dir_norm hα_pos.le
      have := min_le_left (δ / 2) (ε / 2); linarith [half_lt_self hδ_pos]
    obtain ⟨x, hsol_x, hxU⟩ := hex_sol x₀ hx₀_ball
    have hsol_xt₀ : IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x := by rw [hsol_x.init]; exact hsol_x
    have hx_lt_ε : ∀ t ∈ Ici t₀, ‖x t - xstar‖ < ε := fun t ht ↦ by
      simpa [dist_eq_norm] using hball_sol x hsol_xt₀ hxU (hsol_x.init.symm ▸ hx₀_ball) t ht
    let y : ℝ → (Fin n → ℝ) := fun u ↦ x (t₀ + u) - xstar
    let r_rem_fn : ℝ → (Fin n → ℝ) := fun u ↦ f (xstar + y u) - J.mulVec (y u)
    have hy_cont : ContinuousOn y (Ici 0) :=
      (hsol_x.continuousOn.comp ((continuous_const.add continuous_id).continuousOn (s := Ici 0))
        fun u (hu : 0 ≤ u) ↦ show t₀ + u ∈ Ici t₀ by simp only [mem_Ici]; linarith).sub
        continuousOn_const
    have hy_lt_ε : ∀ u ∈ Ici (0 : ℝ), ‖y u‖ < ε := fun u (hu : 0 ≤ u) ↦
      hx_lt_ε (t₀ + u) (by simp only [mem_Ici]; linarith)
    have hrem_pt : ∀ u ∈ Ici (0 : ℝ), ‖r_rem_fn u‖ ≤ η * ‖y u‖ := fun u hu ↦
      hrem_ball (y u)
        ((hy_lt_ε u hu).trans_le ((min_le_left _ _).trans (half_le_self hr_rem_pos.le)))
    have hcap_y : ∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 y (J.mulVec (y u) + r_rem_fn u) u := by
      intro u (hu : 0 < u)
      have hcap_x := hsol_x.hasCaputoDerivAt (t := t₀ + u) (by simp only [mem_Ioi]; linarith)
      have heq_f : J.mulVec (y u) + r_rem_fn u = f (x (t₀ + u)) := by
        dsimp [r_rem_fn, y]; simp only [add_sub_cancel]
      rw [heq_f]; rcases hm1.eq_or_lt with rfl | hlt
      · rw [hasCaputoDerivAt_one_iff] at hcap_x ⊢
        have hd : HasDerivAt (fun s ↦ x (t₀ + s)) (f (x (t₀ + u))) u :=
          (HasDerivAt.scomp u hcap_x ((hasDerivAt_id' u).const_add t₀)).congr_deriv (one_smul ℝ _)
        exact hd.sub_const xstar
      · rw [hasCaputoDerivAt_of_ne_one_iff hlt.ne] at hcap_x ⊢
        have hrl_eq : riemannLiouvilleIntegral (1 - m) 0 (fun s ↦ y s - y 0) =
            fun r ↦ riemannLiouvilleIntegral (1 - m) t₀ (fun τ ↦ x τ - x t₀) (t₀ + r) := by
          funext r
          simp only [riemannLiouvilleIntegral_def, y, sub_sub_sub_cancel_right, add_zero]
          have hchg := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun τ ↦
            (Ioo t₀ (t₀ + r)).indicator (fun τ ↦
              ((t₀ + r - τ) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) • (x τ - x t₀)) τ) t₀
          rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
            ← hchg]
          congr 1; funext s; by_cases hs : s ∈ Ioo 0 r
          · have hs' : s + t₀ ∈ Ioo t₀ (t₀ + r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            simp only [indicator_of_mem hs, indicator_of_mem hs']
            rw [add_comm s t₀, add_sub_add_left_eq_sub]
          · have hs' : s + t₀ ∉ Ioo t₀ (t₀ + r) :=
              fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
            simp only [indicator_of_notMem hs, indicator_of_notMem hs']
        rw [hrl_eq]
        exact (HasDerivAt.scomp u hcap_x ((hasDerivAt_id' u).const_add t₀)).congr_deriv
          (one_smul ℝ _)
    have hy0_le : ‖y 0‖ ≤ α := by
      have hy0 : y 0 = α • y_dir := by dsimp [y]; rw [add_zero, hsol_x.init]; simp [x₀]
      rw [hy0, norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact mul_le_of_le_one_right hα_pos.le hy_dir_norm
    have hy_perron := hperron_bd ε α η hε_pos hα_pos.le hη_pos.le (min_le_left _ _) y r_rem_fn
      hy_cont hy0_le (fun u hu ↦ (hy_lt_ε u hu).le) hrem_pt hcap_y
    let z : ℝ → ℂ := fun u ↦ vecCDot w (y u)
    let g_w : ℝ → ℂ := fun u ↦ vecCDot w (r_rem_fn u)
    have hz_cont : ContinuousOn z (Ici 0) := (vecCDot w).continuous.comp_continuousOn hy_cont
    have hz0 : z 0 = (α : ℂ) * w j₀ := by
      have hy0 : y 0 = α • y_dir := by dsimp [y]; rw [add_zero, hsol_x.init]; simp [x₀]
      dsimp [z, vecCDot_apply, dotProduct, y_dir]; rw [hy0]
      rw [Finset.sum_eq_single j₀]
      · simp [y_dir, mul_comm]
      · intro j _ hj; simp [y_dir, hj]
      · intro h; simp at h
    have hz_cap : ∀ u ∈ Ioi (0 : ℝ), HasCaputoDerivAt m 0 z (lam_star * z u + g_w u) u :=
      fun u hu ↦ by
        have hL := PaperLib.ContinuousLinearMap.comp_hasCaputoDerivAt (vecCDot w) hm1
          (hy_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (u + 1) ⊆ Ici 0))
          (⟨hu, lt_add_one u⟩ : u ∈ Ioo 0 (u + 1)) (hcap_y u hu)
        have hJC : (fun i : Fin n ↦ ((J.mulVec (y u)) i : ℂ)) =
            JC.mulVec (fun i ↦ (y u i : ℂ)) := by
          ext i; simp [JC, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
        have hL_val : vecCDot w (J.mulVec (y u) + r_rem_fn u) = lam_star * z u + g_w u := by
          rw [map_add]; dsimp [vecCDot_apply, z, g_w]; rw [hJC, hw_left]
        change HasCaputoDerivAt m 0 z (vecCDot w (J.mulVec (y u) + r_rem_fn u)) u at hL
        rwa [hL_val] at hL
    have hdot_bd : ∀ (v : Fin n → ℝ) {B : ℝ}, ‖v‖ ≤ B → ‖vecCDot w v‖ ≤ w_norm * B :=
      fun v {B} hB ↦ by
        have hB_nn : 0 ≤ B := (norm_nonneg v).trans hB
        calc ‖∑ i : Fin n, w i * (v i : ℂ)‖
            ≤ ∑ i : Fin n, ‖w i‖ * B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul, Complex.norm_real]
              exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm v i).trans hB) (norm_nonneg _))
          _ = (∑ i : Fin n, ‖w i‖) * B := (Finset.sum_mul _ _ _).symm
          _ ≤ w_norm * B := mul_le_mul_of_nonneg_right (by dsimp [w_norm]; linarith) hB_nn
    have hgw_bd : ∀ τ ∈ Ici (0 : ℝ), ‖g_w τ‖ ≤ w_norm * η * C_perron * α * Real.exp (γ * τ) :=
      fun τ hτ ↦ (hdot_bd _ ((hrem_pt τ hτ).trans (mul_le_mul_of_nonneg_left (hy_perron τ hτ)
        hη_pos.le))).trans_eq (by ring)
    have hz_ub : ∀ u ∈ Ici (0 : ℝ), ‖z u‖ ≤ w_norm * C_perron * α * Real.exp (γ * u) :=
      fun u hu ↦ (hdot_bd _ (hy_perron u hu)).trans_eq (by ring)
    have hz_lb : ∀ u : ℝ, R₀ ≤ u → (1 / 2) * c₀ * ‖w j₀‖ * α * Real.exp (s_star * u) ≤ ‖z u‖ := by
      intro u hu; have hu1 : 1 ≤ u := hR₀_ge1.trans hu; have hu_pos : 0 < u := by linarith
      have hgw_meas : AEStronglyMeasurable g_w (volume.restrict (Ioo 0 u)) := by
        have hcap_m : Measurable (caputoRegularizedDeriv m 0 z) := by
          have hfn : caputoRegularizedDeriv m 0 z = fun t ↦
              if m = 1 then deriv z t
              else deriv (riemannLiouvilleIntegral (1 - m) 0 (fun s ↦ z s - z 0)) t :=
            funext fun t ↦ by simp only [caputoRegularizedDeriv_def, riemannLiouvilleDeriv_def]
          rw [hfn]; split_ifs <;> exact measurable_deriv _
        have hz_m : AEStronglyMeasurable (fun s ↦ lam_star * z s) (volume.restrict (Ioo 0 u)) :=
          ((hz_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioo).const_mul lam_star
        refine (hcap_m.aestronglyMeasurable.sub hz_m).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : (caputoRegularizedDeriv m 0 z - fun s ↦ lam_star * z s) s =
            caputoRegularizedDeriv m 0 z s - lam_star * z s := rfl
        rw [hsub, (hz_cap s hs.1).caputoRegularizedDeriv]; ring
      have hvoc := caputo_linear_voc_of_bdd_aestronglyMeasurable hm0 hm1 hu_pos.le
        (Mg := w_norm * η * C_perron * α * Real.exp (γ * u)) (by positivity) lam_star
        (hz_cont.mono Icc_subset_Ici_self) hgw_meas
        (fun τ hτ ↦ (hgw_bd τ hτ.1.le).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hγ0.le)) (by positivity)))
        (fun τ hτ ↦ hz_cap τ hτ.1)
      have hhom_lb : c₀ * ‖w j₀‖ * α * Real.exp (s_star * u) ≤
          ‖z 0 * Complex.mittagLefflerOne (m : ℂ) (lam_star * ((u ^ m : ℝ) : ℂ))‖ := by
        rw [norm_mul, hz0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        exact (mul_le_mul_of_nonneg_left (hML1_lb u hu) (by positivity)).trans_eq' (by ring)
      have hduh_ub : ‖∫ τ in Ioo 0 u, ((u - τ) ^ (m - 1) : ℝ) •
          (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam_star * ((u - τ) ^ m : ℝ)) * g_w τ)‖ ≤
          C_duh * η * α * Real.exp (s_star * u) := by
        let G_c : ℝ := w_norm * η * C_perron * α
        have hi1 := Real.integrableOn_sub_rpow_Ioo hm0 u
        have hi2 := (integral_Ioi_exp_neg hδ_sg_pos).1.mono_set
          (show Ioo 0 u ⊆ Ioi 0 from fun _ h ↦ h.1)
        refine (norm_integral_le_of_norm_le (((hi1.const_mul (Real.exp (γ * u))).add
          (hi2.const_mul (Real.exp (s_star * u)))).const_mul (C_K_star * G_c)) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hut : 0 < u - τ := sub_pos.mpr hτ.2
          rw [norm_smul, norm_mul, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hut _), ← mul_assoc]
          have hker := mul_le_mul (hML2_ub (u - τ) hut)
            (hgw_bd τ hτ.1.le) (norm_nonneg _) (by positivity)
          have hexp1 : Real.exp (γ * τ) ≤ Real.exp (γ * u) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hγ0.le)
          have hexp2 : Real.exp (s_star * (u - τ)) * Real.exp (γ * τ) =
              Real.exp (s_star * u) * Real.exp (-δ_sg * τ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ_sg]; ring
          dsimp [G_c]
          calc (u - τ) ^ (m - 1) *
                ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam_star * ((u - τ) ^ m : ℝ))‖ * ‖g_w τ‖
              ≤ C_K_star * G_c * ((u - τ) ^ (m - 1) * Real.exp (γ * τ) +
                  Real.exp (s_star * (u - τ)) * Real.exp (γ * τ)) :=
                hker.trans_eq (by dsimp [G_c]; ring)
            _ ≤ C_K_star * G_c * (Real.exp (γ * u) * (u - τ) ^ (m - 1) +
                  Real.exp (s_star * u) * Real.exp (-δ_sg * τ)) := by
                rw [hexp2, mul_comm ((u - τ) ^ (m - 1)) (Real.exp (γ * τ))]
                have hpow : 0 ≤ (u - τ) ^ (m - 1) := (Real.rpow_pos_of_pos hut _).le
                have hCG : 0 ≤ C_K_star * G_c := by positivity
                gcongr
        · rw [integral_const_mul]
          simp only [Pi.add_apply]
          rw [integral_add (hi1.const_mul (Real.exp (γ * u)))
                (hi2.const_mul (Real.exp (s_star * u))),
              integral_const_mul, integral_const_mul, Real.integral_sub_rpow_Ioo hm0 hu_pos.le]
          have hsub_oi : (∫ τ in Ioo 0 u, Real.exp (-δ_sg * τ)) ≤ 1 / δ_sg :=
            (setIntegral_mono_set (integral_Ioi_exp_neg hδ_sg_pos).1
              (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun _ _ ↦
                (Real.exp_pos _).le)
              (Filter.Eventually.of_forall fun _ (h : _ ∈ Ioo 0 u) ↦ h.1)).trans_eq
              (integral_Ioi_exp_neg hδ_sg_pos).2
          have hexp_split : Real.exp (s_star * u) = Real.exp (γ * u) * Real.exp (δ_sg * u) := by
            rw [← Real.exp_add]; congr 1; dsimp [δ_sg]; ring
          have hum_exp : Real.exp (γ * u) * (u ^ m / m) ≤ M_um * Real.exp (s_star * u) := by
            rw [hexp_split, mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have humu : u ^ m ≤ u := Real.rpow_le_self_of_one_le hu1 hm1
            have heu : u ≤ (1 / δ_sg) * Real.exp (δ_sg * u) := by
              rw [one_div_mul_eq_div, le_div_iff₀ hδ_sg_pos]
              linarith [Real.add_one_le_exp (δ_sg * u)]
            calc u ^ m / m ≤ u / m := div_le_div_of_nonneg_right humu hm0.le
              _ ≤ ((1 / δ_sg) * Real.exp (δ_sg * u)) / m := div_le_div_of_nonneg_right heu hm0.le
              _ = (1 / (m * δ_sg)) * Real.exp (δ_sg * u) := by ring_nf
              _ ≤ M_um * Real.exp (δ_sg * u) :=
                  mul_le_mul_of_nonneg_right (by dsimp [M_um]; linarith) (Real.exp_pos _).le
          have hC_ge : C_K_star * w_norm * C_perron * (M_um + 1 / δ_sg) ≤ C_duh := by
            dsimp [C_duh]; linarith
          calc C_K_star * G_c * (Real.exp (γ * u) * (u ^ m / m) +
                Real.exp (s_star * u) * ∫ τ in Ioo 0 u, Real.exp (-δ_sg * τ))
              ≤ C_K_star * G_c *
                  (M_um * Real.exp (s_star * u) + Real.exp (s_star * u) * (1 / δ_sg)) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add hum_exp (mul_le_mul_of_nonneg_left hsub_oi (Real.exp_pos _).le))
                  (by positivity)
            _ = (C_K_star * w_norm * C_perron * (M_um + 1 / δ_sg)) *
                  (η * α * Real.exp (s_star * u)) := by dsimp [G_c]; ring
            _ ≤ C_duh * η * α * Real.exp (s_star * u) := by
                rw [mul_assoc C_duh, mul_assoc C_duh]
                exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
      have hduh_half : C_duh * η * α * Real.exp (s_star * u) ≤
          (1 / 2) * c₀ * ‖w j₀‖ * α * Real.exp (s_star * u) := by
        have h2 : η ≤ (c₀ * ‖w j₀‖) / (2 * C_duh) := min_le_right _ _
        have hC_pos : 0 < C_duh := by dsimp [C_duh]; positivity
        rw [le_div_iff₀ (by positivity)] at h2
        calc C_duh * η * α * Real.exp (s_star * u) = (C_duh * η) * (α * Real.exp (s_star * u)) :=
              by ring
          _ ≤ ((1 / 2) * c₀ * ‖w j₀‖) * (α * Real.exp (s_star * u)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      rw [hvoc]
      have hrev := norm_sub_norm_le
        (z 0 * Complex.mittagLefflerOne (m : ℂ) (lam_star * ((u ^ m : ℝ) : ℂ)))
        (-∫ τ in Ioo 0 u, ((u - τ) ^ (m - 1) : ℝ) •
          (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam_star * ((u - τ) ^ m : ℝ)) * g_w τ))
      rw [sub_neg_eq_add, norm_neg] at hrev; linarith
    have hcontra_lim : Tendsto (fun u : ℝ ↦
        ((1 / 2) * c₀ * ‖w j₀‖ * α) * Real.exp (δ_sg * u)) atTop atTop :=
      Tendsto.const_mul_atTop (by have : 0 < ‖w j₀‖ := norm_pos_iff.mpr hj₀_ne; positivity)
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hδ_sg_pos tendsto_id))
    obtain ⟨u₁, hu₁⟩ :=
      eventually_atTop.mp (hcontra_lim.eventually_gt_atTop (w_norm * C_perron * α))
    let u_big : ℝ := max R₀ u₁
    have hlb := hz_lb u_big (le_max_left _ _)
    have hub := hz_ub u_big
      (mem_Ici.mpr (by dsimp only [u_big]; linarith [hR₀_ge1, le_max_left R₀ u₁]))
    have hgt := hu₁ u_big (le_max_right _ _)
    have hexp_eq : Real.exp (s_star * u_big) = Real.exp (γ * u_big) * Real.exp (δ_sg * u_big) := by
      rw [← Real.exp_add]; congr 1; dsimp [δ_sg]; ring
    have h1 : (((1 / 2) * c₀ * ‖w j₀‖ * α) * Real.exp (δ_sg * u_big)) * Real.exp (γ * u_big) ≤
        (w_norm * C_perron * α) * Real.exp (γ * u_big) := by
      calc (((1 / 2) * c₀ * ‖w j₀‖ * α) * Real.exp (δ_sg * u_big)) * Real.exp (γ * u_big)
          = (1 / 2) * c₀ * ‖w j₀‖ * α * Real.exp (s_star * u_big) := by rw [hexp_eq]; ring
        _ ≤ ‖z u_big‖ := hlb
        _ ≤ _ := by linarith [hub]
    linarith [hgt, le_of_mul_le_mul_right h1 (Real.exp_pos (γ * u_big))]

/-- **Positive real eigenvalue instability corollary**: if $f(x^*) = 0$ and the Jacobian
$J = D f(x^*)$ at $x^*$ has a real eigenvalue $\lambda > 0$, then $x^*$ is not Lyapunov
stable in $U$ for $({}^C D_{t_0^+}^m x)(t) = f(x(t))$ ($m \in (0, 1]$). -/
public theorem not_isCaputoLyapunovStable_of_hasFDerivAt_pos_eigenvalue {n : ℕ} {m t₀ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin n → ℝ)} {xstar : Fin n → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_eq : f xstar = 0)
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hf_deriv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) xstar)
    (hpos : ∃ lam : ℝ, 0 < lam ∧ Polynomial.aeval lam J.charpoly = 0) :
    ¬ IsCaputoLyapunovStableOn m f t₀ U xstar := by
  obtain ⟨lam, hlam_pos, hcp⟩ := hpos
  refine not_isCaputoLyapunovStable_of_hasFDerivAt_unstable hm0 hm1 hf_eq hf_deriv
    ⟨(lam : ℂ), ?_, Complex.ofReal_ne_zero.mpr hlam_pos.ne', ?_⟩
  · rw [Polynomial.aeval_def]
    change Polynomial.eval₂ ((algebraMap ℝ ℂ).comp (RingHom.id ℝ))
      ((algebraMap ℝ ℂ) lam) J.charpoly = 0
    rw [← Polynomial.hom_eval₂]
    change (algebraMap ℝ ℂ) (Polynomial.aeval lam J.charpoly) = 0
    rw [hcp, map_zero]
  · rw [Complex.arg_ofReal_of_nonneg hlam_pos.le, abs_zero]; positivity

end MatignonInstability

end

end PaperLib.ODE
