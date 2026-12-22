module

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import PaperLib.Analysis.Approximation.Jackson.Direct
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Trigonometric Derivatives, Iterated-Derivative Jackson Rates, and Bernstein's Inequality

The analytic trigonometric derivative operator `trigPolyDeriv` on `trigPolySubspace T N`,
single-step and iterated-derivative Jackson approximation rates for smooth `T`-periodic functions
(`bestTrigError_liftPeriodic_le_deriv`, `bestTrigError_liftPeriodic_le_iteratedDeriv`), Riesz's
discrete interpolation formula (`sum_abs_rieszWeight`, `trigPolyDeriv_apply_eq_sum_rieszWeight`,
`deriv_coe_eq_sum_rieszWeight`), and Bernstein's sharp trigonometric derivative inequality with
exponential and cosine sharpness witnesses (`norm_trigPolyDeriv_le`,
`norm_iterate_trigPolyDeriv_le`, `norm_trigPolyDeriv_fourier`, `norm_trigPolyDeriv_trigCosine`).

## Main declarations

* `AddCircle.trigPolyDeriv`, `AddCircle.coe_trigPolyDeriv_fourier`,
  `AddCircle.hasDerivAt_coe_trigPoly`, `AddCircle.deriv_coe_trigPoly`: analytic derivative
  endomorphism on `trigPolySubspace T N`.
* `AddCircle.bestTrigError_liftPeriodic_le_deriv`,
  `AddCircle.bestTrigError_liftPeriodic_le_iteratedDeriv`,
  `AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv`: higher-derivative Jackson rates.
* `AddCircle.sum_abs_rieszWeight`, `AddCircle.trigPolyDeriv_apply_eq_sum_rieszWeight`,
  `AddCircle.deriv_coe_eq_sum_rieszWeight`: Riesz's discrete interpolation identity and exact
  $\ell^1$-norm of the Riesz weights.
* `AddCircle.norm_trigPolyDeriv_le`, `AddCircle.norm_iterate_trigPolyDeriv_le`,
  `AddCircle.norm_trigPolyDeriv_fourier`, `AddCircle.norm_trigPolyDeriv_trigCosine`: Bernstein's
  sharp trigonometric derivative inequality and its sharpness witnesses.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Finset NNReal Real

namespace AddCircle

private lemma fourier_neg_arg {T : ℝ} {n : ℤ} (x : AddCircle T) :
    fourier (T := T) n (-x) = fourier (T := T) (-n) x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change fourier (T := T) n (-(t : AddCircle T)) = fourier (T := T) (-n) (t : AddCircle T)
  rw [← AddCircle.coe_neg, fourier_coe_apply, fourier_coe_apply]; congr 1; push_cast; ring

section BernsteinAndSmoothJackson

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The **analytic trigonometric derivative** `P ↦ P'` on `trigPolySubspace T N`. -/
def trigPolyDeriv (N : ℕ) : trigPolySubspace T N →ₗ[ℂ] trigPolySubspace T N :=
  (trigPolyBasis (T := T) N).constr ℂ fun k ↦
    ((2 * (Real.pi : ℂ) * Complex.I * k.val / T) : ℂ) • trigPolyBasis (T := T) N k

/-- Definitional equation for `AddCircle.trigPolyDeriv`. -/
theorem trigPolyDeriv_def (N : ℕ) :
    trigPolyDeriv (T := T) N = (trigPolyBasis (T := T) N).constr ℂ fun k ↦
      ((2 * (Real.pi : ℂ) * Complex.I * k.val / T) : ℂ) • trigPolyBasis (T := T) N k := by rfl

@[simp, grind =] theorem trigPolyDeriv_basis (N : ℕ) (k : Finset.Icc (-(N : ℤ)) N) :
    trigPolyDeriv (T := T) N (trigPolyBasis (T := T) N k) =
      ((2 * (Real.pi : ℂ) * Complex.I * k.val / T) : ℂ) • trigPolyBasis (T := T) N k :=
  Module.Basis.constr_basis (trigPolyBasis (T := T) N) ℂ _ k

/-- Action of `trigPolyDeriv N` on `fourier k` (`|k| ≤ N`). -/
theorem coe_trigPolyDeriv_fourier {N : ℕ} {k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    (trigPolyDeriv (T := T) N ⟨fourier (T := T) k, fourier_mem_trigPolySubspace hk⟩ :
      C(AddCircle T, ℂ)) = ((2 * (Real.pi : ℂ) * Complex.I * k / T) : ℂ) • fourier (T := T) k := by
  let idx : Finset.Icc (-(N : ℤ)) N := ⟨k, Finset.mem_Icc.mpr (abs_le.mp hk)⟩
  rw [show (⟨fourier (T := T) k, fourier_mem_trigPolySubspace hk⟩ : trigPolySubspace T N) =
    trigPolyBasis (T := T) N idx by ext x; simp [idx],
    trigPolyDeriv_basis, Submodule.coe_smul_of_tower, coe_trigPolyBasis]

/-- **Real-line derivative identity** for every `P ∈ trigPolySubspace T N`. -/
theorem hasDerivAt_coe_trigPoly {N : ℕ} (P : trigPolySubspace T N) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (P : C(AddCircle T, ℂ)) (t : AddCircle T))
      ((trigPolyDeriv (T := T) N P : C(AddCircle T, ℂ)) (x : AddCircle T)) x := by
  rw [← (trigPolyBasis (T := T) N).sum_repr P, map_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coe_trigPolyBasis, map_smul, trigPolyDeriv_basis]
  exact HasDerivAt.fun_sum fun k _ ↦ by
    simpa only [mul_assoc] using (hasDerivAt_fourier T k.val x).const_mul _

/-- Pointwise `deriv` formula for `t ↦ P (t : AddCircle T)` (`P ∈ trigPolySubspace T N`). -/
theorem deriv_coe_trigPoly {N : ℕ} (P : trigPolySubspace T N) (x : ℝ) :
    deriv (fun t : ℝ ↦ (P : C(AddCircle T, ℂ)) (t : AddCircle T)) x =
      (trigPolyDeriv (T := T) N P : C(AddCircle T, ℂ)) (x : AddCircle T) :=
  (hasDerivAt_coe_trigPoly P x).deriv

@[simp, grind =] theorem trigPolyDeriv_zero : trigPolyDeriv (T := T) 0 = 0 := by
  ext ⟨P, hP⟩ x; have hb : ∀ k : Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ),
      trigPolyDeriv (T := T) 0 (trigPolyBasis (T := T) 0 k) = 0 := fun k ↦ by
    rw [trigPolyDeriv_basis, show k.val = 0 by have := Finset.mem_Icc.mp k.property; omega]; simp
  conv_lhs => rw [← (trigPolyBasis (T := T) 0).sum_repr ⟨P, hP⟩, map_sum]
  simp [map_smul, hb]

private lemma exists_trigPoly_antideriv {N : ℕ} {Q₀ : C(AddCircle T, ℂ)}
    (hQ₀ : Q₀ ∈ trigPolySubspace T N) (hmean : fourierCoeff Q₀ 0 = 0) :
    ∃ R ∈ trigPolySubspace T N, ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ R (t : AddCircle T)) (Q₀ (x : AddCircle T)) x := by
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  set b := trigPolyBasis (T := T) N; set c := b.repr ⟨Q₀, hQ₀⟩
  set d : Finset.Icc (-(N : ℤ)) N → ℂ := fun k ↦
    if k.val = 0 then 0 else c k * (T : ℂ) / (2 * Real.pi * Complex.I * k.val)
  let R : trigPolySubspace T N := ∑ k : Finset.Icc (-(N : ℤ)) N, d k • b k
  refine ⟨R, R.property, fun x ↦ ?_⟩; have hDR : trigPolyDeriv (T := T) N R = ⟨Q₀, hQ₀⟩ := by
    rw [show R = ∑ k : Finset.Icc (-(N : ℤ)) N, d k • b k from rfl, map_sum, ← b.sum_repr ⟨Q₀, hQ₀⟩]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, trigPolyDeriv_basis, smul_smul]; congr 1
    change d k * (2 * (Real.pi : ℂ) * Complex.I * k.val / T) = c k; by_cases hk0 : k.val = 0
    · have hc0 : c k = 0 := by
        rw [show c k =
            fourierCoeff Q₀ k.val from trigPolyBasis_repr_apply N ⟨Q₀, hQ₀⟩ k, hk0, hmean]
      simp [d, hk0, hc0]
    · simp only [d, hk0, ↓reduceIte]
      field_simp [hT_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Int.cast_ne_zero.mpr hk0,
        Complex.I_ne_zero]
  simpa only [hDR] using hasDerivAt_coe_trigPoly R x

private lemma lipschitzWith_of_periodic_hasDerivAt_le {G G' : ℝ → ℂ}
    (hG : ∀ x : ℝ, HasDerivAt G (G' x) x) {M : ℝ≥0} (hM : ∀ x : ℝ, ‖G' x‖ ≤ M)
    (g : C(AddCircle T, ℂ)) (hg : ∀ x : ℝ, g (x : AddCircle T) = G x) : LipschitzWith M g := by
  have hlip_R : LipschitzWith M G :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hG x).differentiableAt) fun x ↦ by
      rw [(hG x).deriv, ← NNReal.coe_le_coe, coe_nnNorm]; exact hM x
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  set ybar : AddCircle T := (y₀ : AddCircle T)
  change dist (g x) (g ybar) ≤ (M : ℝ) * dist x ybar; set z := equivIoc T (-(T / 2)) (x - ybar)
  have hz_coe : ((z : ℝ) : AddCircle T) = x - ybar := coe_equivIoc (p := T) (a := -(T / 2))
  have hz_abs : |(z : ℝ)| ≤ |T| / 2 := by
    rw [abs_of_pos hT.out, abs_le]; exact ⟨by linarith [z.property.1], by linarith [z.property.2]⟩
  rw [show dist x ybar = |(z : ℝ)| by
        rw [dist_eq_norm, ← hz_coe, (norm_coe_eq_abs_iff (p := T) hT.out.ne').mpr hz_abs],
      show x = ((y₀ + (z : ℝ) : ℝ) : AddCircle T) by
        rw [AddCircle.coe_add, hz_coe]; change x = ybar + (x - ybar); abel,
      hg (y₀ + (z : ℝ)), hg y₀]
  simpa only [Real.dist_eq, add_sub_cancel_left] using hlip_R.dist_le_mul (y₀ + (z : ℝ)) y₀

/-- **Single-step derivative Jackson inequality** for `T`-periodic `C^1` `F : ℝ → ℂ`. -/
theorem bestTrigError_liftPeriodic_le_deriv (N : ℕ) {F : ℝ → ℂ}
    (hper : Function.Periodic F T) (hF : ContDiff ℝ 1 F) :
    bestTrigError N (liftPeriodic (T := T) F hper hF.continuous) ≤
      (2 * (2 + Real.sqrt 2) * T / ((N : ℝ) + 1)) * bestTrigError N
        (liftPeriodic (T := T) (deriv F) hper.deriv (hF.continuous_deriv le_rfl)) := by
  set f := liftPeriodic (T := T) F hper hF.continuous
  set f' := liftPeriodic (T := T) (deriv F) hper.deriv (hF.continuous_deriv le_rfl)
  obtain ⟨Q, hQ_mem, hQ_err⟩ := exists_mem_trigPolySubspace_norm_sub_eq N f'
  have hf'_zero : fourierCoeff f' 0 = 0 := by
    have h1 := TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 f' 0
    have h2 := TauCeti.fourierCoeffOn_iteratedDeriv (T := T) hF hper 0 0 (j := 1) le_rfl
    simp only [f', liftPeriodic_coe, iteratedDeriv_one, Int.cast_zero, mul_zero, zero_div,
      pow_one, zero_mul] at h1 h2; exact h1.trans h2
  have hfc_sub (u v : C(AddCircle T, ℂ)) :
      fourierCoeff (⇑(u - v)) 0 = fourierCoeff u 0 - fourierCoeff v 0 := by
    have hadd := congr_fun (fourierCoeff_add
      ((u - v).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (v.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))) 0
    rw [show ⇑(u - v) + ⇑v = (⇑u : AddCircle T → ℂ) by ext x; simp, Pi.add_apply] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have hQ0_le : ‖fourierCoeff Q 0‖ ≤ bestTrigError N f' := by
    rw [show fourierCoeff Q 0 = -fourierCoeff (⇑(f' - Q)) 0 by
      rw [hfc_sub, hf'_zero, zero_sub, neg_neg], norm_neg, fourierCoeff, neg_zero, ← hQ_err]
    simp only [fourier_zero, one_smul]
    exact (norm_integral_le_of_norm_le (integrable_const ‖f' - Q‖)
      (Eventually.of_forall (f' - Q).norm_coe_le_norm)).trans_eq (by simp)
  set Q₀ : C(AddCircle T, ℂ) := Q - fourierCoeff Q 0 • fourier (T := T) 0
  have hQ₀_mem : Q₀ ∈ trigPolySubspace T N :=
    Submodule.sub_mem _ hQ_mem (Submodule.smul_mem _ _ (fourier_mem_trigPolySubspace (by simp)))
  have hQ₀_mean : fourierCoeff Q₀ 0 = 0 := by
    rw [hfc_sub]; change fourierCoeff Q 0 - fourierCoeff (fourierCoeff Q 0 • ⇑(fourier 0)) 0 = 0
    rw [fourierCoeff_const_smul, fourierCoeff_fourier, Pi.single_eq_same, smul_eq_mul, mul_one,
      sub_self]
  have hQ₀_err : ‖f' - Q₀‖ ≤ 2 * bestTrigError N f' := by
    rw [show f' - Q₀ = (f' - Q) + fourierCoeff Q 0 • fourier (T := T) 0 by ext x; simp [Q₀]; ring]
    exact (norm_add_le _ _).trans (by rw [norm_smul, fourier_norm, mul_one, hQ_err]; linarith)
  obtain ⟨R, hR_mem, hR_deriv⟩ := exists_trigPoly_antideriv hQ₀_mem hQ₀_mean
  set M : ℝ≥0 := ⟨2 * bestTrigError N f', mul_nonneg zero_le_two (bestTrigError_nonneg N f')⟩
  have hlip : LipschitzWith M (f - R) := lipschitzWith_of_periodic_hasDerivAt_le
    (fun x ↦ ((hF.differentiable one_ne_zero x).hasDerivAt).sub (hR_deriv x)) (fun x ↦ by
      rw [show deriv F x - Q₀ (x : AddCircle T) = (f' - Q₀) (x : AddCircle T) by simp [f']]
      exact ((f' - Q₀).norm_coe_le_norm _).trans hQ₀_err) (f - R) (fun x ↦ by simp [f])
  rw [← bestTrigError_sub_eq_of_mem f hR_mem]
  refine (bestTrigError_le_of_lipschitzWith N hlip).trans_eq ?_
  change (2 + Real.sqrt 2) * T * (2 * bestTrigError N f') / ((N : ℝ) + 1) = _; ring

/-- **Iterated-derivative Jackson inequality** for `T`-periodic `C^k` `F` (`k N : ℕ`). -/
theorem bestTrigError_liftPeriodic_le_iteratedDeriv (k N : ℕ)
    {F : ℝ → ℂ} (hper : Function.Periodic F T) (hF : ContDiff ℝ k F) :
    bestTrigError N (liftPeriodic (T := T) F hper hF.continuous) ≤
      (2 * (2 + Real.sqrt 2) * T / ((N : ℝ) + 1)) ^ k *
        bestTrigError N (liftPeriodic (T := T) (iteratedDeriv k F)
          (hper.iteratedDeriv k) (hF.continuous_iteratedDeriv k le_rfl)) := by
  induction k generalizing F with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega))
    have hF_deriv : ContDiff ℝ (r : WithTop ℕ∞) (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
    have hstep1 := bestTrigError_liftPeriodic_le_deriv N hper hF1
    have hstep2 := ih hper.deriv hF_deriv
    have heq_iter : liftPeriodic (T := T) (iteratedDeriv r (deriv F))
        (hper.deriv.iteratedDeriv r) (hF_deriv.continuous_iteratedDeriv r le_rfl) =
        liftPeriodic (T := T) (iteratedDeriv (r + 1) F) (hper.iteratedDeriv (r + 1))
          (hF.continuous_iteratedDeriv (r + 1) le_rfl) := by
      ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change liftPeriodic (T := T) (iteratedDeriv r (deriv F)) _ _ (t : AddCircle T) =
        liftPeriodic (T := T) (iteratedDeriv (r + 1) F) _ _ (t : AddCircle T)
      rw [liftPeriodic_coe, liftPeriodic_coe, ← iteratedDeriv_succ']
    rw [heq_iter] at hstep2
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by have := hT.out; positivity))).trans_eq
      (by rw [← mul_assoc, ← pow_succ'])

/-- **Sup-norm iterated-derivative Jackson bound** for `T`-periodic `C^k` `F` (`k N : ℕ`). -/
theorem bestTrigError_liftPeriodic_le_norm_iteratedDeriv (k N : ℕ)
    {F : ℝ → ℂ} (hper : Function.Periodic F T) (hF : ContDiff ℝ k F) :
    bestTrigError N (liftPeriodic (T := T) F hper hF.continuous) ≤
      (2 * (2 + Real.sqrt 2) * T / ((N : ℝ) + 1)) ^ k * ‖liftPeriodic (T := T) (iteratedDeriv k F)
        (hper.iteratedDeriv k) (hF.continuous_iteratedDeriv k le_rfl)‖ :=
  (bestTrigError_liftPeriodic_le_iteratedDeriv k N hper hF).trans
    (mul_le_mul_of_nonneg_left (bestTrigError_le_norm N _) (by have := hT.out; positivity))

private lemma sin_riesz_angle_pos {N m : ℕ} (hN : 1 ≤ N) (hm : m < 2 * N) :
    0 < Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm_lt : 2 * (m : ℝ) + 1 < 4 * (N : ℝ) := by exact_mod_cast (show 2 * m + 1 < 4 * N by omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))

private lemma fourier_rieszNode_eq {N : ℕ} (hN : 1 ≤ N) (r : ℤ) (m : ℕ) :
    fourier (T := T) r (rieszNode T N m : AddCircle T) =
      Complex.exp (Complex.I * (Real.pi * (r : ℝ) / (2 * (N : ℝ)))) *
        (Complex.exp (Complex.I * (Real.pi * (r : ℝ) / (N : ℝ)))) ^ m := by
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [fourier_coe_apply, rieszNode_def, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hT_ne, hN_ne]; ring

private lemma sum_fourier_rieszNode {N : ℕ} (hN : 1 ≤ N) (r : ℤ) :
    ∑ m ∈ Finset.range (2 * N), fourier (T := T) r (rieszNode T N m : AddCircle T) =
      if (2 * (N : ℤ)) ∣ r then
        (2 * (N : ℂ)) * Complex.exp (Complex.I * (Real.pi * (r : ℝ) / (2 * (N : ℝ)))) else 0 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_cne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hexp_iff : Complex.exp (Complex.I * (Real.pi * (r : ℝ) / (N : ℝ))) = 1 ↔
      (2 * (N : ℤ)) ∣ r := by
    rw [show Complex.I * (Real.pi * (r : ℝ) / (N : ℝ)) =
      ((r : ℝ) / (2 * (N : ℝ))) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_eq_one_iff]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨q, by subst hq; push_cast; field_simp [hN_cne]⟩⟩
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) at hq
    have hmul : (r : ℝ) = (q : ℝ) * (2 * (N : ℝ)) :=
      (div_eq_iff (by positivity)).mp (by exact_mod_cast hq)
    exact ⟨q, by exact_mod_cast (show (r : ℝ) = (2 * (N : ℤ) * q : ℤ) by push_cast; linarith)⟩
  simp_rw [fourier_rieszNode_eq (T := T) hN r, ← Finset.mul_sum]
  set ζ : ℂ := Complex.exp (Complex.I * (Real.pi * (r : ℝ) / (N : ℝ)))
  by_cases hdvd : (2 * (N : ℤ)) ∣ r
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, hexp_iff.mpr hdvd, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    rw [geom_sum_eq fun h ↦ hdvd (hexp_iff.mp h)]
    have hpow : ζ ^ (2 * N) = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_natCast_mul,
        show ((2 * N : ℕ) : ℂ) * (Complex.I * (Real.pi * (r : ℝ) / (N : ℝ))) =
          (r : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN_cne]]
      exact Complex.exp_int_mul_two_pi_mul_I r
    rw [hpow, sub_self, zero_div, mul_zero]

private lemma fejer_two_mul_rieszNode {N m : ℕ} (hN : 1 ≤ N) (hm : m < 2 * N) :
    circleFejerKernel (2 * N) (rieszNode T N m : AddCircle T) = ((1 / (2 * (N : ℝ) *
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * (N : ℝ))) ^ 2) : ℝ) : ℂ) := by
  have hT_ne : T ≠ 0 := hT.out.ne'; have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have harg1 : Real.pi * rieszNode T N m / T = (2 * (m : ℝ) + 1) * Real.pi / (4 * (N : ℝ)) := by
    rw [rieszNode_def]; field_simp [hT_ne, hN_ne]
  rw [circleFejerKernel_coe_of_sin_ne_zero (by omega : 0 < 2 * N)
    (by rw [harg1]; exact (sin_riesz_angle_pos hN hm).ne'), harg1]; congr 1
  have hsin2 : Real.sin (((2 * N : ℕ) : ℝ) * Real.pi * rieszNode T N m / T) ^ 2 = 1 := by
    rw [show ((2 * N : ℕ) : ℝ) * Real.pi * rieszNode T N m / T = (m : ℝ) * Real.pi + Real.pi / 2 by
      rw [rieszNode_def]; push_cast; field_simp [hT_ne, hN_ne]; ring,
      Real.sin_add_pi_div_two, ← Int.cast_natCast m, Real.cos_int_mul_pi, sq_eq_one_iff]
    rcases neg_one_pow_eq_or ℝ m with h1 | h1 <;> [left; right] <;> exact_mod_cast h1
  rw [div_pow, hsin2]; push_cast; field_simp [hN_ne]

private lemma fourier_N_rieszNode {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    fourier (T := T) (N : ℤ) (rieszNode T N m : AddCircle T) = Complex.I * (-1 : ℂ) ^ m ∧
      fourier (T := T) (-(N : ℤ)) (rieszNode T N m : AddCircle T) = -Complex.I * (-1 : ℂ) ^ m := by
  rw [fourier_rieszNode_eq (T := T) hN (N : ℤ) m, fourier_rieszNode_eq (T := T) hN (-(N : ℤ)) m]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hb1 : Complex.exp (Complex.I * (Real.pi * ((N : ℤ) : ℝ) / (N : ℝ))) = -1 := by
    rw [show Complex.I * (Real.pi * ((N : ℤ) : ℝ) / (N : ℝ)) = Real.pi * Complex.I by
      push_cast; field_simp [hN_ne], Complex.exp_pi_mul_I]
  have hb2 : Complex.exp (Complex.I * (Real.pi * ((-(N : ℤ) : ℤ) : ℝ) / (N : ℝ))) = -1 := by
    rw [show Complex.I * (Real.pi * ((-(N : ℤ) : ℤ) : ℝ) / (N : ℝ)) = -(Real.pi * Complex.I) by
      push_cast; field_simp [hN_ne], Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hl1 : Complex.exp (Complex.I * (Real.pi * ((N : ℤ) : ℝ) / (2 * (N : ℝ)))) = Complex.I := by
    rw [show Complex.I * (Real.pi * ((N : ℤ) : ℝ) / (2 * (N : ℝ))) = Real.pi / 2 * Complex.I by
      push_cast; field_simp [hN_ne], Complex.exp_pi_div_two_mul_I]
  have hl2 : Complex.exp (Complex.I * (Real.pi * ((-(N : ℤ) : ℤ) : ℝ) / (2 * (N : ℝ)))) =
      -Complex.I := by
    rw [show Complex.I * (Real.pi * ((-(N : ℤ) : ℤ) : ℝ) / (2 * (N : ℝ))) =
      -(Real.pi / 2 * Complex.I) by push_cast; field_simp [hN_ne],
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hb1, hb2, hl1, hl2]; exact ⟨rfl, rfl⟩

private lemma sum_fejer_shift_nonneg {N : ℕ} (hN : 1 ≤ N) {s : ℤ}
    (hs0 : 0 ≤ s) (hs2N : s ≤ 2 * (N : ℤ)) :
    ∑ r ∈ Finset.Ioo (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ), ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (2 * N), fourier (T := T) (r + s) (rieszNode T N m : AddCircle T) =
      ((2 * (N : ℤ) - 2 * s : ℤ) : ℂ) := by
  have hN_cne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1N : (1 : ℤ) ≤ N := by exact_mod_cast hN
  set S : Finset ℤ := Finset.Ioo (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ)
  have hterm : ∀ r ∈ S, ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (2 * N), fourier (T := T) (r + s) (rieszNode T N m : AddCircle T) =
      (if r = -s then ((2 * (N : ℤ) - s : ℤ) : ℂ) else 0) +
        (if r = 2 * (N : ℤ) - s then -(s : ℂ) else 0) := fun r hr ↦ by
    have hr_mem := Finset.mem_Ioo.mp hr; have hr1 : -(2 * (N : ℤ)) < r := by simpa using hr_mem.1
    have hr2 : r < 2 * (N : ℤ) := by simpa using hr_mem.2
    rw [sum_fourier_rieszNode (T := T) hN (r + s)]; by_cases h1 : r = -s
    · have hne2 : r ≠ 2 * (N : ℤ) - s := by omega
      subst h1; have habs : |((-s : ℤ) : ℝ)| = (s : ℝ) := by
        rw [Int.cast_neg, abs_neg, abs_of_nonneg (by exact_mod_cast hs0)]
      have hexp0 :
          Complex.exp (Complex.I * (Real.pi * ((0 : ℤ) : ℝ) / (2 * (N : ℝ)))) = 1 := by simp
      simp only [neg_add_cancel, dvd_zero, ↓reduceIte, hexp0, mul_one, hne2, add_zero, habs]
      push_cast; field_simp [hN_cne]
    · by_cases h2 : r = 2 * (N : ℤ) - s
      · subst h2; have hexp2N : Complex.exp
            (Complex.I * (Real.pi * ((2 * (N : ℤ) : ℤ) : ℝ) / (2 * (N : ℝ)))) = -1 := by
          rw [show Complex.I * (Real.pi * ((2 * (N : ℤ) : ℤ) : ℝ) / (2 * (N : ℝ))) =
            Real.pi * Complex.I by push_cast; field_simp [hN_cne]]; exact Complex.exp_pi_mul_I
        have habs : |((2 * (N : ℤ) - s : ℤ) : ℝ)| = 2 * (N : ℝ) - (s : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ 2 * (N : ℤ) - s by omega))]; push_cast; rfl
        rw [show 2 * (N : ℤ) - s + s = 2 * (N : ℤ) by omega]
        simp only [dvd_refl, ↓reduceIte, hexp2N, h1, zero_add, habs]
        push_cast; field_simp [hN_cne]; ring
      · have hndvd : ¬ ((2 * (N : ℤ)) ∣ (r + s)) := by
          rintro ⟨q, hq⟩; have : -1 < q := by nlinarith
          have : q < 2 := by nlinarith
          rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
          · exact h1 (by omega)
          · exact h2 (by omega)
        simp [hndvd, h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h0S : (0 : ℤ) ∈ S := by rw [Finset.mem_Ioo]; omega
  by_cases hs_zero : s = 0
  · subst hs_zero; have hm2 : 2 * (N : ℤ) - 0 ∉ S := by rw [Finset.mem_Ioo]; omega
    simp only [neg_zero, h0S, ↓reduceIte, hm2]; push_cast; ring
  · by_cases hs_top : s = 2 * (N : ℤ)
    · subst hs_top; have hm1 : -(2 * (N : ℤ)) ∉ S := by rw [Finset.mem_Ioo]; omega
      simp only [hm1, sub_self, h0S, ↓reduceIte]; push_cast; ring
    · have hm1 : -s ∈ S := by rw [Finset.mem_Ioo]; omega
      have hm2 : 2 * (N : ℤ) - s ∈ S := by rw [Finset.mem_Ioo]; omega
      simp only [hm1, hm2, ↓reduceIte]; push_cast; ring

/-- **Exact $\ell^1$-norm of the Riesz weights** (`1 ≤ N`). -/
theorem sum_abs_rieszWeight {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (2 * N), |rieszWeight N m| = (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let h1_fact : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hterm : ∀ m ∈ Finset.range (2 * N), ((|rieszWeight N m| : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * circleFejerKernel (2 * N) (rieszNode 1 N m : AddCircle (1 : ℝ)) := by
    intro m hm; rw [Finset.mem_range] at hm; have hsin_pos := sin_riesz_angle_pos hN hm
    rw [rieszWeight_def, abs_div, abs_neg_one_pow,
      abs_of_pos (by positivity : 0 < 4 * (N : ℝ) * _ ^ 2),
      fejer_two_mul_rieszNode (T := (1 : ℝ)) hN hm, ← Complex.ofReal_mul]
    congr 1; field_simp [hN_pos.ne', hsin_pos.ne']; ring
  suffices hC : (∑ m ∈ Finset.range (2 * N), ((|rieszWeight N m| : ℝ) : ℂ)) = (N : ℂ) by
    rw [← Complex.ofReal_sum] at hC; exact Complex.ofReal_injective hC
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; simp_rw [circleFejerKernel_def]
  rw [Finset.sum_comm]
  have hs0 := sum_fejer_shift_nonneg (T := (1 : ℝ)) hN (s := 0) le_rfl (by positivity)
  simp only [add_zero, mul_zero, sub_zero, Finset.mul_sum] at hs0; rw [hs0]; push_cast; ring

private lemma sum_rieszWeight_mul_fourier {N : ℕ} (hN : 1 ≤ N) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) N) : ∑ m ∈ Finset.range (2 * N),
      (rieszWeight N m : ℂ) * fourier (T := T) k (rieszNode T N m : AddCircle T) =
        Complex.I * (k : ℂ) := by
  have hN_cne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN); rw [Finset.mem_Icc] at hk
  set S : Finset ℤ := Finset.Ioo (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ)
  set y : ℕ → AddCircle T := fun m ↦ (rieszNode T N m : AddCircle T)
  have hw_eq : ∀ m ∈ Finset.range (2 * N), (rieszWeight N m : ℂ) * fourier (T := T) k (y m) =
      (1 / (4 * Complex.I)) * ∑ r ∈ S, ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
        (fourier (T := T) (r + (N + k)) (y m) -
          fourier (T := T) ((-r) + (N - k)) (-(y m))) := fun m hm ↦ by
    rw [Finset.mem_range] at hm; obtain ⟨heN, hemN⟩ := fourier_N_rieszNode (T := T) hN m
    have hw_fej : (rieszWeight N m : ℂ) = (1 / (4 * Complex.I)) *
        (fourier (T := T) (N : ℤ) (y m) - fourier (T := T) (-(N : ℤ)) (y m)) *
        circleFejerKernel (2 * N) (y m) := by
      rw [show fourier (T := T) (N : ℤ) (y m) - fourier (T := T) (-(N : ℤ)) (y m) =
          2 * Complex.I * (-1 : ℂ) ^ m by dsimp only [y]; rw [heN, hemN]; ring,
        fejer_two_mul_rieszNode (T := T) hN hm, rieszWeight_def]; push_cast
      field_simp [hN_cne, Complex.ofReal_ne_zero.mpr (sin_riesz_angle_pos hN hm).ne',
        Complex.I_ne_zero]
    rw [hw_fej, circleFejerKernel_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : fourier (T := T) r (y m) * fourier (T := T) (N : ℤ) (y m) * fourier (T := T) k (y m) =
        fourier (T := T) (r + (N + k)) (y m) := by rw [← fourier_add, ← fourier_add, add_assoc]
    have h2 : fourier (T := T) r (y m) * fourier (T := T) (-(N : ℤ)) (y m) *
        fourier (T := T) k (y m) = fourier (T := T) ((-r) + (N - k)) (-(y m)) := by
      rw [← fourier_add, ← fourier_add, fourier_neg_arg]; congr 2; omega
    linear_combination (1 / (4 * Complex.I)) * ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) * (h1 - h2)
  rw [Finset.sum_congr rfl hw_eq, ← Finset.mul_sum, Finset.sum_comm]
  have hconj_sum : ∑ r ∈ S, ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (2 * N), fourier (T := T) ((-r) + (N - k)) (-(y m)) =
      conj (∑ r ∈ S, ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range (2 * N), fourier (T := T) (r + (N - k)) (y m)) := by
    rw [map_sum]
    refine Finset.sum_nbij (fun r ↦ -r) (fun r hr ↦ by rw [Finset.mem_Ioo] at hr ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun r hr ↦ by
        rw [Finset.mem_coe, Finset.mem_Ioo] at hr
        exact ⟨-r, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), neg_neg r⟩) fun r _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, Int.cast_neg, abs_neg, map_sum]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← fourier_neg, fourier_neg_arg]
  rw [show (∑ r ∈ S, ∑ m ∈ Finset.range (2 * N), ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
        (fourier (T := T) (r + (N + k)) (y m) - fourier (T := T) ((-r) + (N - k)) (-(y m)))) =
      (∑ r ∈ S, ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range (2 * N), fourier (T := T) (r + (N + k)) (y m)) -
      conj (∑ r ∈ S, ((1 - |(r : ℝ)| / (2 * N : ℕ) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range (2 * N), fourier (T := T) (r + (N - k)) (y m)) by
      rw [← hconj_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub],
    sum_fejer_shift_nonneg hN (by omega) (by omega),
    sum_fejer_shift_nonneg hN (by omega) (by omega), map_intCast]
  push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- **Riesz's Discrete Interpolation Formula** on `AddCircle T` (`1 ≤ N`). -/
theorem trigPolyDeriv_apply_eq_sum_rieszWeight {N : ℕ} (hN : 1 ≤ N)
    (P : trigPolySubspace T N) (x : AddCircle T) :
    (trigPolyDeriv (T := T) N P : C(AddCircle T, ℂ)) x =
      (2 * (Real.pi : ℂ) / T) * ∑ m ∈ Finset.range (2 * N),
        (rieszWeight N m : ℂ) * (P : C(AddCircle T, ℂ)) (x + (rieszNode T N m : AddCircle T)) := by
  rw [← (trigPolyBasis (T := T) N).sum_repr P, map_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coe_trigPolyBasis, map_smul, trigPolyDeriv_basis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hshift : ∀ m ∈ Finset.range (2 * N),
      (2 * (Real.pi : ℂ) / T) * ((rieszWeight N m : ℂ) *
        ((trigPolyBasis (T := T) N).repr P k *
          fourier (T := T) k.val (x + (rieszNode T N m : AddCircle T)))) =
        (2 * (Real.pi : ℂ) / T) * ((trigPolyBasis (T := T) N).repr P k * fourier (T := T) k.val x) *
          ((rieszWeight N m : ℂ) * fourier (T := T) k.val (rieszNode T N m : AddCircle T)) := by
    intro m _; rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
      TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply]; ring
  rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum, sum_rieszWeight_mul_fourier hN k.property];
      ring

/-- **Riesz's Discrete Interpolation Formula** (real-line `deriv` form, `1 ≤ N`). -/
theorem deriv_coe_eq_sum_rieszWeight {N : ℕ} (hN : 1 ≤ N) {P : C(AddCircle T, ℂ)}
    (hP : P ∈ trigPolySubspace T N) (x : ℝ) : deriv (fun t : ℝ ↦ P (t : AddCircle T)) x =
      (2 * (Real.pi : ℂ) / T) * ∑ m ∈ Finset.range (2 * N),
        (rieszWeight N m : ℂ) * P ((x + rieszNode T N m : ℝ) : AddCircle T) := by
  rw [deriv_coe_trigPoly ⟨P, hP⟩ x, trigPolyDeriv_apply_eq_sum_rieszWeight hN ⟨P, hP⟩]; rfl

/-- **Bernstein's Trigonometric Derivative Inequality** on `AddCircle T`. -/
theorem norm_trigPolyDeriv_le (N : ℕ) (P : trigPolySubspace T N) :
    ‖(trigPolyDeriv (T := T) N P : C(AddCircle T, ℂ))‖ ≤
      (2 * Real.pi * (N : ℝ) / T) * ‖(P : C(AddCircle T, ℂ))‖ := by
  rcases eq_or_ne N 0 with rfl | hN0; · simp
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0; have hT_pos := hT.out
  rw [ContinuousMap.norm_le _ (by positivity)]; intro x
  rw [trigPolyDeriv_apply_eq_sum_rieszWeight hN P x, norm_mul,
    show ‖(2 * (Real.pi : ℂ) / T)‖ = 2 * Real.pi / T by
      rw [show (2 * (Real.pi : ℂ) / T) = ((2 * Real.pi / T : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have hsum_le : ‖∑ m ∈ Finset.range (2 * N),
      (rieszWeight N m : ℂ) * (P : C(AddCircle T, ℂ)) (x + (rieszNode T N m : AddCircle T))‖ ≤
      ∑ m ∈ Finset.range (2 * N), |rieszWeight N m| * ‖(P : C(AddCircle T, ℂ))‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((P : C(AddCircle T, ℂ)).norm_coe_le_norm _) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by rw [← Finset.sum_mul, sum_abs_rieszWeight hN]; ring)

/-- **Iterated Bernstein Trigonometric Inequality** for all `N r : ℕ`. -/
theorem norm_iterate_trigPolyDeriv_le (N r : ℕ) (P : trigPolySubspace T N) :
    ‖(((trigPolyDeriv (T := T) N)^[r] P) : C(AddCircle T, ℂ))‖ ≤
      (2 * Real.pi * (N : ℝ) / T) ^ r * ‖(P : C(AddCircle T, ℂ))‖ := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (norm_trigPolyDeriv_le N _).trans
      (mul_le_mul_of_nonneg_left ih (by have := hT.out; positivity))

/-- **Sharpness witness 1** (complex exponential mode `fourier N`). -/
theorem norm_trigPolyDeriv_fourier (N : ℕ) : ‖(trigPolyDeriv (T := T) N
    ⟨fourier (T := T) N, fourier_mem_trigPolySubspace (by simp)⟩ : C(AddCircle T, ℂ))‖ =
      (2 * Real.pi * (N : ℝ) / T) * ‖fourier (T := T) N‖ := by
  have hT_pos := hT.out
  rw [coe_trigPolyDeriv_fourier (by simp), norm_smul, fourier_norm, mul_one, mul_one,
    show (2 * (Real.pi : ℂ) * Complex.I * (N : ℤ) / T : ℂ) =
      ((2 * Real.pi * (N : ℝ) / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Sharpness witness 2** (real-valued cosine `trigCosine T N`). -/
theorem norm_trigPolyDeriv_trigCosine (N : ℕ) :
    ‖(trigPolyDeriv (T := T) N ⟨trigCosine T N, trigCosine_mem_trigPolySubspace N⟩ :
        C(AddCircle T, ℂ))‖ = (2 * Real.pi * (N : ℝ) / T) * ‖trigCosine T N‖ := by
  refine le_antisymm (norm_trigPolyDeriv_le N _) ?_
  rcases eq_or_ne N 0 with rfl | hN0; · simp
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hT_pos := hT.out; rw [norm_trigCosine, mul_one]; set x₀ : ℝ := rieszNode T N 0
  have heval := (trigPolyDeriv (T := T) N
    ⟨trigCosine T N, trigCosine_mem_trigPolySubspace N⟩ : C(AddCircle T, ℂ)).norm_coe_le_norm
      (x₀ : AddCircle T)
  have hsub : (⟨trigCosine T N, trigCosine_mem_trigPolySubspace N⟩ : trigPolySubspace T N) =
      ((1 / 2 : ℝ) : ℂ) • (⟨fourier (T := T) N, fourier_mem_trigPolySubspace (by simp)⟩ +
        ⟨fourier (T := T) (-(N : ℤ)), fourier_mem_trigPolySubspace (by simp)⟩) := by
    ext x; simp [trigCosine_def]
  have hval : (trigPolyDeriv (T := T) N ⟨trigCosine T N, trigCosine_mem_trigPolySubspace N⟩ :
      C(AddCircle T, ℂ)) (x₀ : AddCircle T) = -((2 * Real.pi * (N : ℝ) / T : ℝ) : ℂ) := by
    rw [hsub, map_smul, map_add, Submodule.coe_smul_of_tower, Submodule.coe_add,
      coe_trigPolyDeriv_fourier (by simp), coe_trigPolyDeriv_fourier (by simp)]
    simp only [smul_apply, add_apply, smul_eq_mul]
    obtain ⟨heN, hemN⟩ := fourier_N_rieszNode (T := T) hN 0; rw [heN, hemN]
    simp only [pow_zero, mul_one, Int.cast_neg, Int.cast_natCast]
    push_cast; linear_combination (2 * (Real.pi : ℂ) * (N : ℂ) / (T : ℂ)) * Complex.I_sq
  rwa [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at heval

end BernsteinAndSmoothJackson

end AddCircle
