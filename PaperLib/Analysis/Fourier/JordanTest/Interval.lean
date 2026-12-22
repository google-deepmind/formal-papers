module

public import PaperLib.Analysis.Fourier.JordanTest.Convergence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Symmetric-Interval Fourier Series, `a.e.`-Periodic Jordan Test, and Sharpness Witnesses

This module specializes the circle Dirichlet–Jordan pointwise and uniform convergence theorems
(`PaperLib.Analysis.Fourier.JordanTest.Convergence`) to symmetric intervals `[-L, L]` (`0 < L`)
and periodic / almost-everywhere periodic extensions on `ℝ`:
1. symmetric-interval Euler–Fourier coefficients `AddCircle.symmetricFourierCosCoeff`,
   `AddCircle.symmetricFourierSinCoeff` and partial sums `AddCircle.symmetricFourierPartialSum`
   on `[-L, L]`, together with `2 * L`-periodicity and the exact algebraic bridge to
   `AddCircle.circlePartialSum` on `AddCircle (2 * L)`;
2. `2 * L`-periodic pointwise and global uniform Dirichlet–Jordan convergence theorems on `ℝ`, plus
   uniform convergence on `[-L, L]` under periodic endpoint compatibility `f (-L) = f L`;
3. global `a.e.` agreement (`AddCircle.ae_eq_liftIco_of_ae_periodic`) and the
   **almost-everywhere periodic Dirichlet–Jordan test** on both `AddCircle T` and `(-L, L)`;
4. concrete sharpness witnesses: interior jump-midpoint convergence `1 / 2` (and failure of uniform
   convergence) for the `1`-periodic lift of `AddCircle.halfPeriodStep`, endpoint-mismatch
   non-uniformity when `f (-L) ≠ f L`, and full pointwise / non-uniformity behavior of `x ↦ x`
   on `[-L, L]`.

## Main declarations

* `AddCircle.symmetricFourierCosCoeff`, `AddCircle.symmetricFourierSinCoeff`,
  `AddCircle.symmetricFourierPartialSum`, `AddCircle.periodic_symmetricFourierPartialSum`,
  `AddCircle.circlePartialSum_liftIco_ofReal_eq_symmetricFourierPartialSum`: symmetric-interval
  Euler–Fourier system on `[-L, L]` and exact bridge to `AddCircle (2 * L)`.
* `AddCircle.tendsto_symmetricFourierPartialSum_of_periodic_of_boundedVariationOn`,
  `AddCircle.tendstoUniformly_symmetricFourierPartialSum_of_periodic_of_boundedVariationOn`,
  `AddCircle.ae_eq_liftIco_of_ae_periodic`,
  `AddCircle.tendsto_circlePartialSum_liftIco_of_ae_periodic_of_boundedVariationOn`,
  `AddCircle.tendsto_symmetricFourierPartialSum_of_ae_periodic_of_boundedVariationOn`,
  `AddCircle.tendstoUniformlyOn_symmetricFourierPartialSum_of_boundedVariationOn`,
  `AddCircle.tendsto_symmetricFourierPartialSum_of_boundedVariationOn`: periodic, `a.e.`-periodic,
  and periodic-endpoint uniform Dirichlet–Jordan convergence theorems.
* `AddCircle.tendsto_circlePartialSum_liftIoc_halfPeriodStep_half`,
  `AddCircle.not_tendstoUniformly_circlePartialSum_liftIoc_halfPeriodStep`,
  `AddCircle.not_tendstoUniformlyOn_circlePartialSum_liftIco_of_endpoint_ne`,
  `AddCircle.not_tendstoUniformlyOn_symmetricFourierPartialSum_of_endpoint_ne`,
  `AddCircle.not_tendstoUniformlyOn_symmetricFourierPartialSum_id`,
  `AddCircle.tendsto_symmetricFourierPartialSum_id_of_mem_Ioo`,
  `AddCircle.tendsto_symmetricFourierPartialSum_id_endpoints`: jump-midpoint and endpoint-mismatch
  sharpness witnesses.

## References

* Rodrigo López Pouso, *Fourier series for nonperiodic functions*, arXiv:2307.12611 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Finset FourierTransform NNReal Real Topology

namespace AddCircle

/-! ### 1. Symmetric-Interval Euler–Fourier Series on `[-L, L]` and `a.e.`-Periodic Jordan Test -/

section IntervalAndPeriodic

private lemma volume_singleton_addCircle (T : ℝ) [hT : Fact (0 < T)] (x : AddCircle T) :
    (volume : Measure (AddCircle T)) {x} = 0 := by
  simp

private lemma integrable_haarAddCircle_liftIoc_of_intervalIntegrable {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] (a : ℝ) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a (a + T)) :
    Integrable (AddCircle.liftIoc T a f) haarAddCircle := by
  have hf_ioc : IntegrableOn f (Ioc a (a + T)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hT.out])).mp hf
  have hmp : MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc T a)
      (volume : Measure (AddCircle T)) (volume.restrict (Ioc a (a + T))) :=
    (measurePreserving_subtypeVal measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc T)
  have hvol : Integrable (AddCircle.liftIoc T a f) (volume : Measure (AddCircle T)) := by
    simpa only [AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def] using
      hmp.integrable_comp_of_integrable hf_ioc
  rw [volume_eq_smul_haarAddCircle] at hvol
  have hne : (ENNReal.ofReal T)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr hT.out).ne'
  have hsmul := hvol.smul_measure hne
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT.out).ne' ENNReal.ofReal_ne_top,
    one_smul] at hsmul

private lemma integrable_haarAddCircle_liftIco_of_intervalIntegrable {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] (a : ℝ) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a (a + T)) :
    Integrable (AddCircle.liftIco T a f) haarAddCircle := by
  refine (integrable_haarAddCircle_liftIoc_of_intervalIntegrable a hf).congr ?_
  have hsing : haarAddCircle ({(a : AddCircle T)} : Set (AddCircle T)) = 0 := by
    have hv := volume_singleton_addCircle T (a : AddCircle T)
    rw [volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hv
    exact hv.resolve_left (ENNReal.ofReal_pos.mpr hT.out).ne'
  filter_upwards [compl_mem_ae_iff.mpr hsing] with x hx
  exact AddCircle.liftIoc_eq_liftIco_of_ne (by simpa using hx)

private lemma coe_sub_period (T x : ℝ) : ((x - T : ℝ) : AddCircle T) = (x : AddCircle T) := by
  have hp := (AddCircle.coe_add_period T (x - T)).symm
  rwa [sub_add_cancel] at hp

private lemma coe_eq_coe_iff_exists (T x y : ℝ) :
    (x : AddCircle T) = (y : AddCircle T) ↔ ∃ m : ℤ, x - y = (m : ℝ) * T := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (m : ℝ) * T = x - y := by simpa [zsmul_eq_mul] using hm
    exact ⟨m, hm'.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [zsmul_eq_mul]; exact hm.symm⟩

private lemma eVariationOn_sub_le' {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] (f g : α → E) (s : Set α) :
    eVariationOn (fun x ↦ f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [edist_dist, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show f (u (i + 1)) - g (u (i + 1)) - (f (u i) - g (u i)) =
              (f (u (i + 1)) - f (u i)) - (g (u (i + 1)) - g (u i)) by abel]
          exact norm_sub_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
          add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-- The `n`-th symmetric-interval Euler–Fourier cosine coefficient on `[-L, L]`:
`a_n(f; L) = (1 / L) * ∫ x in (-L)..L, f x * cos (n * π * x / L)`. -/
def symmetricFourierCosCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L, f x * Real.cos ((n : ℝ) * Real.pi * x / L)

/-- Function-level definitional formula for `AddCircle.symmetricFourierCosCoeff`. -/
theorem symmetricFourierCosCoeff_def (L : ℝ) (f : ℝ → ℝ) :
    symmetricFourierCosCoeff L f = fun n : ℕ ↦
      (1 / L) * ∫ x in (-L)..L, f x * Real.cos ((n : ℝ) * Real.pi * x / L) :=
  rfl

@[simp, grind =]
theorem symmetricFourierCosCoeff_zero_fun (L : ℝ) (n : ℕ) :
    symmetricFourierCosCoeff L 0 n = 0 := by
  simp [symmetricFourierCosCoeff]

/-- The `n`-th symmetric-interval Euler–Fourier sine coefficient on `[-L, L]`:
`b_n(f; L) = (1 / L) * ∫ x in (-L)..L, f x * sin (n * π * x / L)`. -/
def symmetricFourierSinCoeff (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / L) * ∫ x in (-L)..L, f x * Real.sin ((n : ℝ) * Real.pi * x / L)

/-- Function-level definitional formula for `AddCircle.symmetricFourierSinCoeff`. -/
theorem symmetricFourierSinCoeff_def (L : ℝ) (f : ℝ → ℝ) :
    symmetricFourierSinCoeff L f = fun n : ℕ ↦
      (1 / L) * ∫ x in (-L)..L, f x * Real.sin ((n : ℝ) * Real.pi * x / L) :=
  rfl

@[simp, grind =]
theorem symmetricFourierSinCoeff_zero (L : ℝ) (f : ℝ → ℝ) :
    symmetricFourierSinCoeff L f 0 = 0 := by
  simp [symmetricFourierSinCoeff]

@[simp, grind =]
theorem symmetricFourierSinCoeff_zero_fun (L : ℝ) (n : ℕ) :
    symmetricFourierSinCoeff L 0 n = 0 := by
  simp [symmetricFourierSinCoeff]

/-- The `N`-th symmetric-interval real Fourier partial sum on `[-L, L]`:
`S_{L, N}[f](x) = a_0(f; L) / 2 + ∑_{n = 1}^N (a_n cos(n π x / L) + b_n sin(n π x / L))`. -/
def symmetricFourierPartialSum (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  symmetricFourierCosCoeff L f 0 / 2 +
    ∑ n ∈ Finset.Icc 1 N,
      (symmetricFourierCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L) +
        symmetricFourierSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L))

/-- Function-level definitional formula for `AddCircle.symmetricFourierPartialSum`. -/
theorem symmetricFourierPartialSum_def (L : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    symmetricFourierPartialSum L f N = fun x ↦
      symmetricFourierCosCoeff L f 0 / 2 +
        ∑ n ∈ Finset.Icc 1 N,
          (symmetricFourierCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L) +
            symmetricFourierSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L)) :=
  rfl

@[simp, grind =]
theorem symmetricFourierPartialSum_zero_fun (L : ℝ) (N : ℕ) (x : ℝ) :
    symmetricFourierPartialSum L 0 N x = 0 := by
  simp [symmetricFourierPartialSum]

@[simp, grind =]
theorem symmetricFourierPartialSum_zero_order (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    symmetricFourierPartialSum L f 0 x = symmetricFourierCosCoeff L f 0 / 2 := by
  simp [symmetricFourierPartialSum]

/-- `AddCircle.symmetricFourierPartialSum L f N` is `2 * L`-periodic for `L ≠ 0`. -/
theorem periodic_symmetricFourierPartialSum {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) (N : ℕ) :
    Function.Periodic (symmetricFourierPartialSum L f N) (2 * L) := by
  intro x
  simp only [symmetricFourierPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (n : ℝ) * Real.pi * (x + 2 * L) / L =
      (n : ℝ) * Real.pi * x / L + n * (2 * Real.pi) := by
    field_simp [hL]
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma intervalIntegrable_fourier_mul_ofReal {T : ℝ} {fc : ℝ → ℂ} {a b : ℝ}
    (hfc : IntervalIntegrable fc volume a b) (k : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ fourier k (t : AddCircle T) * fc t) volume a b :=
  hfc.continuousOn_mul ((fourier k).continuous.comp (AddCircle.continuous_mk' T)).continuousOn

/-- Exact bridge between `AddCircle.circlePartialSum` on `AddCircle (2 * L)` and
`AddCircle.symmetricFourierPartialSum L f N` for any integrable `f : ℝ → ℝ` on `[-L, L]`
(`0 < L`). -/
theorem circlePartialSum_liftIco_ofReal_eq_symmetricFourierPartialSum {L : ℝ} (hL : 0 < L)
    [Fact (0 < 2 * L)] {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-L) L) (N : ℕ) (x : ℝ) :
    circlePartialSum N (AddCircle.liftIco (2 * L) (-L) (fun t : ℝ ↦ (f t : ℂ)))
        (x : AddCircle (2 * L)) =
      (symmetricFourierPartialSum L f N x : ℂ) := by
  have hab_eq : -L + 2 * L = L := by ring
  set fc : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hfc_int : IntervalIntegrable fc volume (-L) L := ⟨hf.1.ofReal, hf.2.ofReal⟩
  have hcoeff (k : ℤ) :
      fourierCoeff (AddCircle.liftIco (2 * L) (-L) fc) k =
        ((1 / (2 * L) : ℝ) : ℂ) *
          ∫ t in (-L)..L, fourier (-k) (t : AddCircle (2 * L)) * fc t := by
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [hab_eq]
    have hsub_len : L - -L = 2 * L := by ring
    rw [hsub_len]
  have h0 : fourier (0 : ℤ) (x : AddCircle (2 * L)) •
      fourierCoeff (AddCircle.liftIco (2 * L) (-L) fc) 0 =
        ((symmetricFourierCosCoeff L f 0 / 2 : ℝ) : ℂ) := by
    rw [fourier_zero, one_smul, hcoeff 0]
    simp only [neg_zero, fourier_zero, one_mul, fc, intervalIntegral.integral_ofReal,
      symmetricFourierCosCoeff, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
    push_cast
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hLC]
  have hpair (n : ℕ) :
      fourier (n : ℤ) (x : AddCircle (2 * L)) •
          fourierCoeff (AddCircle.liftIco (2 * L) (-L) fc) (n : ℤ) +
        fourier (-(n : ℤ)) (x : AddCircle (2 * L)) •
          fourierCoeff (AddCircle.liftIco (2 * L) (-L) fc) (-(n : ℤ)) =
        ((symmetricFourierCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L) +
          symmetricFourierSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L) : ℝ) : ℂ) := by
    rw [hcoeff (n : ℤ), hcoeff (-(n : ℤ)), neg_neg]
    simp only [smul_eq_mul]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ fourier (-(n : ℤ)) (t : AddCircle (2 * L)) * fc t)
        volume (-L) L := intervalIntegrable_fourier_mul_ofReal hfc_int (-(n : ℤ))
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ fourier (n : ℤ) (t : AddCircle (2 * L)) * fc t)
        volume (-L) L := intervalIntegrable_fourier_mul_ofReal hfc_int (n : ℤ)
    rw [mul_left_comm (fourier (n : ℤ) _) ((1 / (2 * L) : ℝ) : ℂ),
      mul_left_comm (fourier (-(n : ℤ)) _) ((1 / (2 * L) : ℝ) : ℂ),
      ← mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    have hcos_int : IntervalIntegrable
        (fun t : ℝ ↦ f t * Real.cos ((n : ℝ) * Real.pi * t / L)) volume (-L) L :=
      hf.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    have hsin_int : IntervalIntegrable
        (fun t : ℝ ↦ f t * Real.sin ((n : ℝ) * Real.pi * t / L)) volume (-L) L :=
      hf.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    have hint_real :
        (∫ t in (-L)..L,
          (fourier (n : ℤ) (x : AddCircle (2 * L)) *
              (fourier (-(n : ℤ)) (t : AddCircle (2 * L)) * fc t) +
            fourier (-(n : ℤ)) (x : AddCircle (2 * L)) *
              (fourier (n : ℤ) (t : AddCircle (2 * L)) * fc t))) =
        ((2 * ((∫ t in (-L)..L, f t * Real.cos ((n : ℝ) * Real.pi * t / L)) *
            Real.cos ((n : ℝ) * Real.pi * x / L) +
          (∫ t in (-L)..L, f t * Real.sin ((n : ℝ) * Real.pi * t / L)) *
            Real.sin ((n : ℝ) * Real.pi * x / L)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_add (hcos_int.mul_const _) (hsin_int.mul_const _),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [fc]
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply]
      set αx : ℝ := (n : ℝ) * Real.pi * x / L
      set αt : ℝ := (n : ℝ) * Real.pi * t / L
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have he_px : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ) =
          (αx : ℂ) * Complex.I := by
        dsimp [αx]; push_cast; field_simp [hLC]
      have he_nx : 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ) /
          ((2 * L : ℝ) : ℂ) = ((-αx : ℝ) : ℂ) * Complex.I := by
        dsimp [αx]; push_cast; field_simp [hLC]
      have he_pt : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ) =
          (αt : ℂ) * Complex.I := by
        dsimp [αt]; push_cast; field_simp [hLC]
      have he_nt : 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) /
          ((2 * L : ℝ) : ℂ) = ((-αt : ℝ) : ℂ) * Complex.I := by
        dsimp [αt]; push_cast; field_simp [hLC]
      rw [he_px, he_nx, he_pt, he_nt, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Complex.sin ↑αx * Complex.sin ↑αt * ↑(f t) * 2) * hI2
    rw [hint_real, symmetricFourierCosCoeff, symmetricFourierSinCoeff]
    push_cast
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hLC]
  rw [circlePartialSum_apply, symmetricFourierPartialSum_def, Complex.ofReal_add,
    Complex.ofReal_sum]
  induction N with
  | zero => simpa using h0
  | succ m ih =>
    have hset_int : Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by simp only [Finset.mem_Icc]; omega
    have hset_nat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm3 : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hset_int, Finset.sum_insert hm1, Finset.sum_insert hm2,
      hset_nat, Finset.sum_insert hm3, ← add_assoc, add_comm (fourier (-((m + 1 : ℕ) : ℤ)) _ • _),
      add_assoc, ih, ← hpair (m + 1)]
    abel

private lemma liftIco_coe_eq_of_periodic {L : ℝ} [Fact (0 < 2 * L)]
    {g : ℝ → ℝ} (hper : Function.Periodic g (2 * L)) (t : ℝ) :
    AddCircle.liftIco (2 * L) (-L) g (t : AddCircle (2 * L)) = g t := by
  let y := AddCircle.equivIco (2 * L) (-L) (t : AddCircle (2 * L))
  have hy_coe : ((y : ℝ) : AddCircle (2 * L)) = (t : AddCircle (2 * L)) :=
    AddCircle.coe_equivIco
  obtain ⟨m, hm⟩ := (coe_eq_coe_iff_exists (2 * L) y t).mp hy_coe
  have ht_eq : (y : ℝ) = t + (m : ℝ) * (2 * L) := by linarith
  have hper_y : g y = g t := by
    rw [ht_eq]
    simpa [zsmul_eq_mul, mul_assoc] using hper.int_mul m t
  rw [← hy_coe, AddCircle.liftIco_coe_apply y.property, hper_y]

/-- **`2L`-periodic Dirichlet–Jordan pointwise test on `ℝ`**: if `g : ℝ → ℝ` is `2 * L`-periodic
(`0 < L`), integrable on `[-L, L]`, and locally of bounded variation around `x₀`, then
`symmetricFourierPartialSum L g N x₀` converges to `(rightLim g x₀ + leftLim g x₀) / 2`. -/
theorem tendsto_symmetricFourierPartialSum_of_periodic_of_boundedVariationOn {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hper : Function.Periodic g (2 * L))
    (hg_int : IntervalIntegrable g volume (-L) L) {x₀ : ℝ}
    (hbv : ∃ δ > 0, BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ symmetricFourierPartialSum L g N x₀) atTop
      (𝓝 ((Function.rightLim g x₀ + Function.leftLim g x₀) / 2)) := by
  let h2L : Fact (0 < 2 * L) := ⟨by positivity⟩
  set G : AddCircle (2 * L) → ℝ := AddCircle.liftIco (2 * L) (-L) g
  have hG_coe (t : ℝ) : G (t : AddCircle (2 * L)) = g t := liftIco_coe_eq_of_periodic hper t
  have hG_int : Integrable G haarAddCircle := by
    refine integrable_haarAddCircle_liftIco_of_intervalIntegrable (-L) ?_
    rwa [show -L + 2 * L = L by ring]
  have hG_bv : ∃ δ > 0, BoundedVariationOn (fun t : ℝ ↦ G (t : AddCircle (2 * L)))
      (Icc (x₀ - δ) (x₀ + δ)) := by
    simp_rw [hG_coe]; exact hbv
  have ht := tendsto_re_circlePartialSum_of_boundedVariationOn hG_int hG_bv
  simp_rw [hG_coe] at ht
  refine ht.congr fun N ↦ ?_
  have hcomp : (fun y : AddCircle (2 * L) ↦ (G y : ℂ)) =
      AddCircle.liftIco (2 * L) (-L) (fun t : ℝ ↦ (g t : ℂ)) := rfl
  rw [hcomp, circlePartialSum_liftIco_ofReal_eq_symmetricFourierPartialSum hL hg_int N x₀,
    Complex.ofReal_re]

/-- **`2L`-periodic Dirichlet–Jordan uniform convergence theorem on `ℝ`**: if `g : ℝ → ℝ` is
`2 * L`-periodic (`0 < L`), continuous, and of bounded variation on `[-L, L]`, then
`symmetricFourierPartialSum L g N` converges uniformly to `g` on all of `ℝ`. -/
theorem tendstoUniformly_symmetricFourierPartialSum_of_periodic_of_boundedVariationOn
    {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hper : Function.Periodic g (2 * L))
    (hg_cont : Continuous g) (hbv : BoundedVariationOn g (Icc (-L) L)) :
    TendstoUniformly (symmetricFourierPartialSum L g) g atTop := by
  let h2L : Fact (0 < 2 * L) := ⟨by positivity⟩
  have h2L_eq : -L + 2 * L = L := by ring
  set G : AddCircle (2 * L) → ℝ := AddCircle.liftIco (2 * L) (-L) g
  have hG_cont : Continuous G := by
    refine AddCircle.liftIco_continuous ?_ ?_
    · rw [h2L_eq]; simpa [show -L + 2 * L = L by ring] using (hper (-L)).symm
    · rw [h2L_eq]; exact hg_cont.continuousOn
  have hG_coe (t : ℝ) : G (t : AddCircle (2 * L)) = g t := liftIco_coe_eq_of_periodic hper t
  have hG_bv : BoundedVariationOn (fun t : ℝ ↦ G (t : AddCircle (2 * L)))
      (Icc (-L) (-L + 2 * L)) := by
    simp_rw [hG_coe]; rwa [h2L_eq]
  have hunif := tendstoUniformly_re_circlePartialSum_of_boundedVariationOn (-L) hG_cont hG_bv
  have hpull : TendstoUniformly
      (fun N : ℕ ↦ fun x : ℝ ↦
        (circlePartialSum N (fun y : AddCircle (2 * L) ↦ (G y : ℂ)) (x : AddCircle (2 * L))).re)
      (fun x : ℝ ↦ G (x : AddCircle (2 * L))) atTop :=
    hunif.comp ((↑) : ℝ → AddCircle (2 * L))
  have hg_int : IntervalIntegrable g volume (-L) L := hg_cont.intervalIntegrable _ _
  have hpull' : TendstoUniformly (symmetricFourierPartialSum L g)
      (fun x : ℝ ↦ G (x : AddCircle (2 * L))) atTop := by
    refine (tendstoUniformly_congr (F := fun N : ℕ ↦ fun x : ℝ ↦ (circlePartialSum N
      (fun y : AddCircle (2 * L) ↦ (G y : ℂ)) (x : AddCircle (2 * L))).re)
      (F' := symmetricFourierPartialSum L g) ?_).mp hpull
    refine Eventually.of_forall fun N ↦ funext fun x ↦ ?_
    have hcomp : (fun y : AddCircle (2 * L) ↦ (G y : ℂ)) =
        AddCircle.liftIco (2 * L) (-L) (fun t : ℝ ↦ (g t : ℂ)) := rfl
    dsimp only
    rw [hcomp, circlePartialSum_liftIco_ofReal_eq_symmetricFourierPartialSum hL hg_int N x,
      Complex.ofReal_re]
  rw [← tendstoUniformlyOn_univ]
  exact hpull'.tendstoUniformlyOn.congr_right fun x _ ↦ hG_coe x

/-- **Global almost-everywhere agreement of an a.e.-periodic extension with `AddCircle.liftIco`**:
if `0 < T`, `g : ℝ → α` agrees with `f` a.e. on `(a, a + T)` and satisfies `g (x + T) = g x` for
almost every `x : ℝ`, then `g` agrees almost everywhere on `ℝ` with the strict `T`-periodic lift
`x ↦ AddCircle.liftIco T a f (x : AddCircle T)`. -/
theorem ae_eq_liftIco_of_ae_periodic {α : Type*} {T : ℝ} [hT : Fact (0 < T)] {a : ℝ}
    {f g : ℝ → α} (hfg : g =ᵐ[volume.restrict (Ioo a (a + T))] f)
    (hper : ∀ᵐ x : ℝ ∂volume, g (x + T) = g x) :
    g =ᵐ[volume] fun x : ℝ ↦ AddCircle.liftIco T a f (x : AddCircle T) := by
  have qmp_shift (c : ℝ) : QuasiMeasurePreserving (fun x : ℝ ↦ x + c) volume volume :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving
  have hper_nat : ∀ k : ℕ, ∀ᵐ x : ℝ ∂volume, g (x + (k : ℝ) * T) = g x := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun x ↦ by simp
    | succ k ih =>
      have hshift : ∀ᵐ x : ℝ ∂volume, g ((x + (k : ℝ) * T) + T) = g (x + (k : ℝ) * T) :=
        (qmp_shift ((k : ℝ) * T)).ae hper
      filter_upwards [ih, hshift] with x hx1 hx2
      calc
        g (x + ((k + 1 : ℕ) : ℝ) * T) = g ((x + (k : ℝ) * T) + T) := by push_cast; ring_nf
        _ = g (x + (k : ℝ) * T) := hx2
        _ = g x := hx1
  have hper_int : ∀ m : ℤ, ∀ᵐ x : ℝ ∂volume, g (x + (m : ℝ) * T) = g x := by
    intro m
    cases m with
    | ofNat k => simpa using hper_nat k
    | negSucc k =>
      have hk := (qmp_shift (-(((k + 1 : ℕ) : ℝ) * T))).ae (hper_nat (k + 1))
      filter_upwards [hk] with x hx
      have harg : (x + -(((k + 1 : ℕ) : ℝ) * T)) + ((k + 1 : ℕ) : ℝ) * T = x := by ring
      rw [harg] at hx
      have hcast : ((-1 - (k : ℝ)) * T : ℝ) = -(((k + 1 : ℕ) : ℝ) * T) := by push_cast; ring
      simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, hcast] using hx.symm
  have hfg_global : ∀ᵐ y : ℝ ∂volume, y ∈ Ioo a (a + T) → g y = f y :=
    (ae_restrict_iff' measurableSet_Ioo).mp hfg
  have hcell (m : ℤ) : ∀ᵐ x : ℝ ∂volume,
      x ∈ Ioo (a + (m : ℝ) * T) (a + ((m + 1 : ℤ) : ℝ) * T) →
        g x = AddCircle.liftIco T a f (x : AddCircle T) := by
    have hshift_fg : ∀ᵐ x : ℝ ∂volume,
        x + (-(m : ℝ)) * T ∈ Ioo a (a + T) → g (x + (-(m : ℝ)) * T) = f (x + (-(m : ℝ)) * T) :=
      (qmp_shift ((-(m : ℝ)) * T)).ae hfg_global
    filter_upwards [hper_int (-m), hshift_fg] with x hx_per hx_fg hx_mem
    have hy_mem : x - (m : ℝ) * T ∈ Ioo a (a + T) := by
      refine ⟨by linarith [hx_mem.1], ?_⟩
      have hm1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1] at hx_mem
      linarith [hx_mem.2]
    have h1 : x + (-(m : ℝ)) * T = x - (m : ℝ) * T := by ring
    have hg_eq : g x = f (x - (m : ℝ) * T) := by
      have hx_per' : g (x + (-(m : ℝ)) * T) = g x := by simpa using hx_per
      have hx_fg' := hx_fg (by rw [h1]; exact hy_mem)
      rw [h1] at hx_fg'
      rw [← hx_per', h1]
      exact hx_fg'
    have hcoe_eq : (x : AddCircle T) = ((x - (m : ℝ) * T : ℝ) : AddCircle T) := by
      rw [coe_eq_coe_iff_exists]
      exact ⟨m, by ring⟩
    rw [hg_eq, hcoe_eq, AddCircle.liftIco_coe_apply (Ioo_subset_Ico_self hy_mem)]
  have hall_cells : ∀ᵐ x : ℝ ∂volume, ∀ m : ℤ,
      x ∈ Ioo (a + (m : ℝ) * T) (a + ((m + 1 : ℤ) : ℝ) * T) →
        g x = AddCircle.liftIco T a f (x : AddCircle T) :=
    ae_all_iff.mpr hcell
  set grid : Set ℝ := Set.range (fun m : ℤ ↦ a + (m : ℝ) * T)
  have hgrid_null : volume grid = 0 := (Set.countable_range _).measure_zero volume
  filter_upwards [hall_cells, compl_mem_ae_iff.mpr hgrid_null] with x hx_cells hx_not_grid
  have hT_pos : 0 < T := hT.out
  set m : ℤ := ⌊(x - a) / T⌋
  have hm_le : a + (m : ℝ) * T ≤ x := by
    have h := Int.floor_le ((x - a) / T)
    have hmul := (le_div_iff₀ hT_pos).mp h
    linarith
  have hm_lt_upper : x < a + ((m + 1 : ℤ) : ℝ) * T := by
    have h := Int.lt_floor_add_one ((x - a) / T)
    have hmul := (div_lt_iff₀ hT_pos).mp h
    push_cast; linarith
  have hm_ne : x ≠ a + (m : ℝ) * T := fun heq ↦ hx_not_grid ⟨m, heq.symm⟩
  exact hx_cells m ⟨lt_of_le_of_ne hm_le hm_ne.symm, hm_lt_upper⟩

/-- **Almost-everywhere periodic Dirichlet–Jordan test on `AddCircle T`**: if `f : ℝ → ℂ` is
integrable on `(a, a + T)` (`0 < T`), `g : ℝ → ℂ` satisfies `g = f` a.e. on `(a, a + T)` and
`g (x + T) = g x` for a.e. `x ∈ ℝ`, and `g` has bounded variation on `[x₀ - δ, x₀ + δ]` (`0 < δ`),
then `circlePartialSum N (AddCircle.liftIco T a f) (x₀ : AddCircle T)` converges to
`(2 : ℂ)⁻¹ * (Function.rightLim g x₀ + Function.leftLim g x₀)`. -/
theorem tendsto_circlePartialSum_liftIco_of_ae_periodic_of_boundedVariationOn
    {T : ℝ} [hT : Fact (0 < T)] {a : ℝ} {f g : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioo a (a + T)) volume)
    (hfg : g =ᵐ[volume.restrict (Ioo a (a + T))] f)
    (hper : ∀ᵐ x : ℝ ∂volume, g (x + T) = g x)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hg_bv : BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ circlePartialSum N (AddCircle.liftIco T a f) (x₀ : AddCircle T)) atTop
      (𝓝 ((2 : ℂ)⁻¹ * (Function.rightLim g x₀ + Function.leftLim g x₀))) := by
  have hT_pos : 0 < T := hT.out
  set F : AddCircle T → ℂ := AddCircle.liftIco T a f
  have hf_ivl : IntervalIntegrable f volume a (a + T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact hf_int
  have hF_int : Integrable F haarAddCircle :=
    integrable_haarAddCircle_liftIco_of_intervalIntegrable a hf_ivl
  have hae_global : g =ᵐ[volume] fun x : ℝ ↦ F (x : AddCircle T) :=
    ae_eq_liftIco_of_ae_periodic hfg hper
  have hF_ivl : IntervalIntegrable (fun t : ℝ ↦ F (t : AddCircle T)) volume
      (x₀ - T / 2) (x₀ + T / 2) := by
    have hv : Integrable F (volume : Measure (AddCircle T)) := by
      rw [volume_eq_smul_haarAddCircle]
      exact hF_int.smul_measure ENNReal.ofReal_ne_top
    have hc := (AddCircle.measurePreserving_mk T (x₀ - T / 2)).integrable_comp_of_integrable hv
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hc
    rwa [show x₀ - T / 2 + T = x₀ + T / 2 by ring] at hi
  have hg_ivl : IntervalIntegrable g volume (x₀ - T / 2) (x₀ + T / 2) :=
    hF_ivl.congr_ae (ae_restrict_of_ae hae_global.symm)
  set S : ℂ := (2 : ℂ)⁻¹ * (Function.rightLim g x₀ + Function.leftLim g x₀)
  have hsub_zero : Tendsto (fun N : ℕ ↦ circlePartialSum N F (x₀ : AddCircle T) - S) atTop
      (𝓝 0) := by
    refine (tendsto_symmetric_dirichlet_integral_of_boundedVariationOn hT_pos hδ hg_ivl
      hg_bv).congr fun N ↦ ?_
    rw [circlePartialSum_sub_eq_symmetric_integral hF_int N x₀ S, Complex.real_smul]
    congr 1
    have hae_pos : ∀ᵐ u : ℝ ∂volume, g (x₀ + u) = F ((x₀ + u : ℝ) : AddCircle T) :=
      (measurePreserving_add_left volume x₀).quasiMeasurePreserving.ae hae_global
    have hae_neg : ∀ᵐ u : ℝ ∂volume, g (x₀ - u) = F ((x₀ - u : ℝ) : AddCircle T) := by
      have h1 := (measurePreserving_add_left volume x₀).quasiMeasurePreserving.ae hae_global
      have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
      simpa [sub_eq_add_neg] using h2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_pos, hae_neg, compl_mem_ae_iff.mpr (measure_singleton (T / 2))]
      with u hu_pos hu_neg hu_ne hu
    rw [uIoc_of_le (by linarith)] at hu
    have hu_lt : u < T / 2 := lt_of_le_of_ne hu.2 (by simpa using hu_ne)
    have hkern_pos : 0 < Real.pi * u / T := mul_pos (mul_pos Real.pi_pos hu.1) (inv_pos.mpr hT_pos)
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi hkern_pos ?_).ne'
      calc
        Real.pi * u / T < Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hT_pos.ne']
        _ < Real.pi := half_lt_self Real.pi_pos
    rw [← hu_pos, ← hu_neg, circleDirichletKernel_coe_of_sin_ne_zero N hsin_ne]
    have h2S : (2 : ℕ) • S = Function.rightLim g x₀ + Function.leftLim g x₀ := by
      dsimp [S]; rw [two_nsmul]; ring
    rw [h2S, smul_eq_mul, mul_comm]
  simpa using hsub_zero.add (tendsto_const_nhds (x := S))

/-- **Almost-everywhere `2L`-periodic Dirichlet–Jordan test on `(-L, L)`** (real-valued form): if
`0 < L`, `f : ℝ → ℝ` is integrable on `(-L, L)`, `g : ℝ → ℝ` satisfies `g = f` a.e. on `(-L, L)`
and `g (x + 2 * L) = g x` for a.e. `x ∈ ℝ`, and `g` has bounded variation on `[x₀ - δ, x₀ + δ]`
(`0 < δ`), then `symmetricFourierPartialSum L f N x₀` converges as `N → ∞` to
`(Function.rightLim g x₀ + Function.leftLim g x₀) / 2`. -/
theorem tendsto_symmetricFourierPartialSum_of_ae_periodic_of_boundedVariationOn
    {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo (-L) L) volume)
    (hfg : g =ᵐ[volume.restrict (Ioo (-L) L)] f)
    (hper : ∀ᵐ x : ℝ ∂volume, g (x + 2 * L) = g x)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hg_bv : BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ symmetricFourierPartialSum L f N x₀) atTop
      (𝓝 ((Function.rightLim g x₀ + Function.leftLim g x₀) / 2)) := by
  let h2L : Fact (0 < 2 * L) := ⟨by positivity⟩
  have h2L_eq : -L + 2 * L = L := by ring
  have hfC_int : IntegrableOn (fun t : ℝ ↦ (f t : ℂ)) (Ioo (-L) (-L + 2 * L)) volume := by
    rw [h2L_eq]; exact hf_int.ofReal
  have hfgC : (fun t : ℝ ↦ (g t : ℂ)) =ᵐ[volume.restrict (Ioo (-L) (-L + 2 * L))]
      fun t : ℝ ↦ (f t : ℂ) := by
    rw [h2L_eq]
    exact hfg.mono fun _ hx ↦ congrArg Complex.ofReal hx
  have hperC : ∀ᵐ x : ℝ ∂volume, ((g (x + 2 * L) : ℝ) : ℂ) = (g x : ℂ) :=
    hper.mono fun _ hx ↦ congrArg Complex.ofReal hx
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_circlePartialSum_liftIco_of_ae_periodic_of_boundedVariationOn hfC_int hfgC hperC
      hδ hg_bv.ofReal_comp)
  change Tendsto (fun N : ℕ ↦ (circlePartialSum N (AddCircle.liftIco (2 * L) (-L)
      (fun t : ℝ ↦ (f t : ℂ))) (x₀ : AddCircle (2 * L))).re) atTop
      (𝓝 ((2 : ℂ)⁻¹ * (Function.rightLim (fun t : ℝ ↦ (g t : ℂ)) x₀ +
        Function.leftLim (fun t : ℝ ↦ (g t : ℂ)) x₀)).re) at ht
  rw [BoundedVariationOn.rightLim_ofReal_of_Icc hδ hg_bv,
    BoundedVariationOn.leftLim_ofReal_of_Icc hδ hg_bv] at ht
  have hf_ivl : IntervalIntegrable f volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hf_int
  have hlim_eq : ((2 : ℂ)⁻¹ *
      (((Function.rightLim g x₀ : ℝ) : ℂ) + ((Function.leftLim g x₀ : ℝ) : ℂ))).re =
      (Function.rightLim g x₀ + Function.leftLim g x₀) / 2 := by
    simp only [← Complex.ofReal_add, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [← hlim_eq]
  refine ht.congr fun N ↦ ?_
  rw [circlePartialSum_liftIco_ofReal_eq_symmetricFourierPartialSum hL hf_ivl N x₀,
    Complex.ofReal_re]

/-- **Dirichlet–Jordan Uniform Convergence on `[-L, L]` under Periodic Endpoints**: if `0 < L`,
`f : ℝ → ℝ` is continuous and of bounded variation on `[-L, L]`, and `f (-L) = f L`, then
`symmetricFourierPartialSum L f N` converges uniformly to `f` on `[-L, L]` as `N → ∞`. -/
theorem tendstoUniformlyOn_symmetricFourierPartialSum_of_boundedVariationOn
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf_per : f (-L) = f L)
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L)) :
    TendstoUniformlyOn (symmetricFourierPartialSum L f) f atTop (Icc (-L) L) := by
  let h2L : Fact (0 < 2 * L) := ⟨by positivity⟩
  have h2L_eq : -L + 2 * L = L := by ring
  set F : AddCircle (2 * L) → ℝ := AddCircle.liftIco (2 * L) (-L) f
  have hF_cont : Continuous F := by
    refine AddCircle.liftIco_continuous ?_ ?_
    · rw [h2L_eq]; exact hf_per
    · rw [h2L_eq]; exact hf_cont
  have hF_eqOn : EqOn (fun t : ℝ ↦ F (t : AddCircle (2 * L))) f (Icc (-L) L) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · rw [ht_eq]
      have hcoeL : ((L : ℝ) : AddCircle (2 * L)) = ((-L : ℝ) : AddCircle (2 * L)) := by
        calc
          ((L : ℝ) : AddCircle (2 * L)) = ((-L + 2 * L : ℝ) : AddCircle (2 * L)) := by
            rw [h2L_eq]
          _ = ((-L : ℝ) : AddCircle (2 * L)) := AddCircle.coe_add_period (2 * L) (-L)
      dsimp [F]
      rw [hcoeL, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, hf_per]
    · exact AddCircle.liftIco_coe_apply ⟨ht.1, by linarith⟩
  have hF_bv : BoundedVariationOn (fun t : ℝ ↦ F (t : AddCircle (2 * L)))
      (Icc (-L) (-L + 2 * L)) := by
    rw [h2L_eq]
    exact ne_top_of_le_ne_top hf_bv (le_of_eq (eVariationOn.congr hF_eqOn))
  have hunif := tendstoUniformly_re_circlePartialSum_of_boundedVariationOn (-L) hF_cont hF_bv
  have hpull : TendstoUniformlyOn
      (fun N : ℕ ↦ fun x : ℝ ↦
        (circlePartialSum N (fun y : AddCircle (2 * L) ↦ (F y : ℂ)) (x : AddCircle (2 * L))).re)
      (fun x : ℝ ↦ F (x : AddCircle (2 * L))) atTop (Icc (-L) L) := by
    intro s hs
    filter_upwards [hunif s hs] with N hN x _
    exact hN (x : AddCircle (2 * L))
  have hf_int : IntervalIntegrable f volume (-L) L :=
    hf_cont.intervalIntegrable_of_Icc (by linarith)
  refine (hpull.congr ?_).congr_right hF_eqOn
  filter_upwards with N x _
  have hcomp : (fun y : AddCircle (2 * L) ↦ (F y : ℂ)) =
      AddCircle.liftIco (2 * L) (-L) (fun t : ℝ ↦ (f t : ℂ)) := rfl
  change (circlePartialSum N (fun y : AddCircle (2 * L) ↦ (F y : ℂ))
    (x : AddCircle (2 * L))).re = symmetricFourierPartialSum L f N x
  rw [hcomp, circlePartialSum_liftIco_ofReal_eq_symmetricFourierPartialSum hL hf_int N x,
    Complex.ofReal_re]

/-- Pointwise corollary of `tendstoUniformlyOn_symmetricFourierPartialSum_of_boundedVariationOn`
at every `x ∈ [-L, L]` (including both endpoints `-L` and `L`). -/
theorem tendsto_symmetricFourierPartialSum_of_boundedVariationOn
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf_per : f (-L) = f L)
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L))
    {x : ℝ} (hx : x ∈ Icc (-L) L) :
    Tendsto (fun N : ℕ ↦ symmetricFourierPartialSum L f N x) atTop (𝓝 (f x)) :=
  (tendstoUniformlyOn_symmetricFourierPartialSum_of_boundedVariationOn hL hf_per hf_cont
    hf_bv).tendsto_at hx

end IntervalAndPeriodic

/-! ### 2. Benchmark Witnesses: Jump-Midpoint Convergence and Endpoint-Mismatch Non-Uniformity -/

section SharpnessWitnesses

/-- **Interior jump-midpoint convergence witness**: for the `1`-periodic lift `F` of
`AddCircle.halfPeriodStep = 𝟏_{(-∞, 1/2]}` from `(0, 1]` to `UnitAddCircle`, `F (1 / 2) = 1`
whereas `circlePartialSum N F (1 / 2 : UnitAddCircle) → 1 / 2` as `N → ∞`. -/
theorem tendsto_circlePartialSum_liftIoc_halfPeriodStep_half :
    AddCircle.liftIoc (1 : ℝ) 0 halfPeriodStep ((1 / 2 : ℝ) : UnitAddCircle) = 1 ∧
      Tendsto (fun N : ℕ ↦
        circlePartialSum N (AddCircle.liftIoc (1 : ℝ) 0 halfPeriodStep)
          ((1 / 2 : ℝ) : UnitAddCircle)) atTop (𝓝 (1 / 2 : ℂ)) := by
  let h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set F : UnitAddCircle → ℂ := AddCircle.liftIoc 1 0 halfPeriodStep
  have hval : F ((1 / 2 : ℝ) : UnitAddCircle) = 1 := by
    dsimp [F]
    rw [AddCircle.liftIoc_coe_apply (by norm_num), halfPeriodStep_of_le le_rfl]
  refine ⟨hval, ?_⟩
  have hstep_ivl : IntervalIntegrable halfPeriodStep volume 0 (0 + 1) := by
    rw [zero_add]
    exact boundedVariationOn_halfPeriodStep.intervalIntegrable (by rw [uIcc_of_le zero_le_one])
  have hF_int : Integrable F haarAddCircle :=
    integrable_haarAddCircle_liftIoc_of_intervalIntegrable 0 hstep_ivl
  have heq_sub : EqOn (fun t : ℝ ↦ F (t : UnitAddCircle)) halfPeriodStep
      (Icc (1 / 2 - 1 / 4) (1 / 2 + 1 / 4)) := fun t ht ↦ by
    dsimp [F]
    exact AddCircle.liftIoc_coe_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbv_F : BoundedVariationOn (fun t : ℝ ↦ F (t : UnitAddCircle))
      (Icc (1 / 2 - 1 / 4) (1 / 2 + 1 / 4)) :=
    ne_top_of_le_ne_top
      (boundedVariationOn_halfPeriodStep.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (le_of_eq (eVariationOn.congr heq_sub))
  have hr : Function.rightLim (fun t : ℝ ↦ F (t : UnitAddCircle)) (1 / 2) = 0 := by
    apply rightLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with t ht
    have hmem : t ∈ Icc (1 / 2 - 1 / 4) (1 / 2 + 1 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub : F (t : UnitAddCircle) = halfPeriodStep t := heq_sub hmem
    rw [hsub, halfPeriodStep_of_gt ht.1]
  have hl : Function.leftLim (fun t : ℝ ↦ F (t : UnitAddCircle)) (1 / 2) = 1 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hmem : t ∈ Icc (1 / 2 - 1 / 4) (1 / 2 + 1 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub : F (t : UnitAddCircle) = halfPeriodStep t := heq_sub hmem
    rw [hsub, halfPeriodStep_of_le ht.2.le]
  have ht := tendsto_circlePartialSum_of_boundedVariationOn hF_int ⟨1 / 4, by norm_num, hbv_F⟩
  rw [hr, hl] at ht
  convert ht using 2
  norm_num

/-- **Discontinuous BV non-uniformity witness**: `circlePartialSum N` of the `1`-periodic lift of
`AddCircle.halfPeriodStep` does not converge uniformly (or even pointwise at `1 / 2`) to that lift
on `UnitAddCircle`. -/
theorem not_tendstoUniformly_circlePartialSum_liftIoc_halfPeriodStep :
    ¬ TendstoUniformly
      (fun N : ℕ ↦ circlePartialSum N (AddCircle.liftIoc (1 : ℝ) 0 halfPeriodStep))
      (AddCircle.liftIoc (1 : ℝ) 0 halfPeriodStep) atTop := by
  intro hunif
  obtain ⟨hval, ht_half⟩ := tendsto_circlePartialSum_liftIoc_halfPeriodStep_half
  have ht_val := hunif.tendsto_at ((1 / 2 : ℝ) : UnitAddCircle)
  rw [hval] at ht_val
  have heq : (1 / 2 : ℂ) = 1 := tendsto_nhds_unique ht_half ht_val
  norm_num at heq

/-- **Failure of uniform convergence under endpoint mismatch** (`AddCircle` lift form): if `0 < T`
and `f (a + T) ≠ f a`, then `t ↦ circlePartialSum N (AddCircle.liftIco T a f) (t : AddCircle T)`
cannot converge uniformly to `f` on `[a, a + T]`. -/
theorem not_tendstoUniformlyOn_circlePartialSum_liftIco_of_endpoint_ne
    {T : ℝ} [hT : Fact (0 < T)] {a : ℝ} {f : ℝ → ℂ} (hne : f (a + T) ≠ f a) :
    ¬ TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        circlePartialSum N (AddCircle.liftIco T a f) (t : AddCircle T))
      f atTop (Icc a (a + T)) := by
  intro hunif
  have hT_pos : 0 < T := hT.out
  have hpos : 0 < ‖f (a + T) - f a‖ / 2 :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) two_pos
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif) _ hpos).exists
  have ha_lt := hN a ⟨le_rfl, by linarith⟩
  have hb_lt := hN (a + T) ⟨by linarith, le_rfl⟩
  rw [dist_eq_norm] at ha_lt hb_lt
  have hper_N :
      circlePartialSum N (AddCircle.liftIco T a f) ((a + T : ℝ) : AddCircle T) =
        circlePartialSum N (AddCircle.liftIco T a f) (a : AddCircle T) := by
    rw [AddCircle.coe_add_period]
  have htri : ‖f (a + T) - f a‖ ≤
      ‖f (a + T) - circlePartialSum N (AddCircle.liftIco T a f) ((a + T : ℝ) : AddCircle T)‖ +
        ‖f a - circlePartialSum N (AddCircle.liftIco T a f) (a : AddCircle T)‖ := by
    calc
      ‖f (a + T) - f a‖ =
          ‖(f (a + T) -
              circlePartialSum N (AddCircle.liftIco T a f) ((a + T : ℝ) : AddCircle T)) -
            (f a - circlePartialSum N (AddCircle.liftIco T a f) (a : AddCircle T))‖ := by
            rw [hper_N]; congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- **Failure of uniform convergence under endpoint mismatch on `[-L, L]`**: if `0 < L` and
`f (-L) ≠ f L`, then `symmetricFourierPartialSum L f N` does not converge uniformly to `f` on
`[-L, L]`. -/
theorem not_tendstoUniformlyOn_symmetricFourierPartialSum_of_endpoint_ne
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hne : f (-L) ≠ f L) :
    ¬ TendstoUniformlyOn (symmetricFourierPartialSum L f) f atTop (Icc (-L) L) := by
  intro hunif
  have hpos : 0 < |f L - f (-L)| / 2 :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) two_pos
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif) _ hpos).exists
  have ha_lt := hN (-L) ⟨le_rfl, by linarith⟩
  have hb_lt := hN L ⟨by linarith, le_rfl⟩
  rw [Real.dist_eq] at ha_lt hb_lt
  have hper_N : symmetricFourierPartialSum L f N L = symmetricFourierPartialSum L f N (-L) := by
    simpa [show -L + 2 * L = L by ring] using
      periodic_symmetricFourierPartialSum hL.ne' f N (-L)
  have htri : |f L - f (-L)| ≤
      |f L - symmetricFourierPartialSum L f N L| +
        |f (-L) - symmetricFourierPartialSum L f N (-L)| := by
    calc
      |f L - f (-L)| =
          |(f L - symmetricFourierPartialSum L f N L) -
            (f (-L) - symmetricFourierPartialSum L f N (-L))| := by
            rw [hper_N]; congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith

/-- **Canonical smooth non-periodic counterexample `f(x) = x` on `[-L, L]` (`0 < L`)**: although
`id` is smooth and of bounded variation on `[-L, L]`, `symmetricFourierPartialSum L id N` fails to
converge uniformly to `id` on `[-L, L]`. -/
theorem not_tendstoUniformlyOn_symmetricFourierPartialSum_id {L : ℝ} (hL : 0 < L) :
    ¬ TendstoUniformlyOn (symmetricFourierPartialSum L id) id atTop (Icc (-L) L) :=
  not_tendstoUniformlyOn_symmetricFourierPartialSum_of_endpoint_ne hL (by dsimp; linarith)

/-- For every interior point `x ∈ (-L, L)` (`0 < L`), the Fourier series of `id` on `[-L, L]`
converges pointwise to `x`. -/
theorem tendsto_symmetricFourierPartialSum_id_of_mem_Ioo {L : ℝ} (hL : 0 < L)
    {x : ℝ} (hx : x ∈ Ioo (-L) L) :
    Tendsto (fun N : ℕ ↦ symmetricFourierPartialSum L id N x) atTop (𝓝 x) := by
  let h2L : Fact (0 < 2 * L) := ⟨by positivity⟩
  set g : ℝ → ℝ := fun t ↦ AddCircle.liftIco (2 * L) (-L) id (t : AddCircle (2 * L))
  have hid_int : IntegrableOn (id : ℝ → ℝ) (Ioo (-L) L) volume :=
    ((continuous_id.intervalIntegrable (-L) L).1).mono_set Ioo_subset_Ioc_self
  have hfg : g =ᵐ[volume.restrict (Ioo (-L) L)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [g]
    exact AddCircle.liftIco_coe_apply ⟨ht.1.le, by linarith [ht.2]⟩
  have hper : ∀ᵐ t : ℝ ∂volume, g (t + 2 * L) = g t :=
    Eventually.of_forall fun t ↦ by
      change AddCircle.liftIco (2 * L) (-L) id ((t + 2 * L : ℝ) : AddCircle (2 * L)) =
        AddCircle.liftIco (2 * L) (-L) id (t : AddCircle (2 * L))
      rw [AddCircle.coe_add_period]
  set δ : ℝ := min (x - (-L)) (L - x) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have heq_δ : EqOn g id (Icc (x - δ) (x + δ)) := fun t ht ↦ by
    have ht1 : -L ≤ t := by
      have hle : δ ≤ (x - (-L)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith [ht.1, hx.1]
    have ht2 : t < -L + 2 * L := by
      have hle : δ ≤ (L - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith [ht.2, hx.2]
    dsimp [g]
    exact AddCircle.liftIco_coe_apply ⟨ht1, ht2⟩
  have hg_bv : BoundedVariationOn g (Icc (x - δ) (x + δ)) :=
    ne_top_of_le_ne_top (BoundedVariationOn.id_Icc (x - δ) (x + δ))
      (le_of_eq (eVariationOn.congr heq_δ))
  have hr : Function.rightLim g x = x := by
    apply rightLim_eq_of_tendsto
    have hcont : Tendsto (id : ℝ → ℝ) (𝓝[>] x) (𝓝 x) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show x < x + δ by linarith)] with t ht
    exact (heq_δ ⟨by linarith [ht.1], ht.2.le⟩).symm
  have hl : Function.leftLim g x = x := by
    apply leftLim_eq_of_tendsto
    have hcont : Tendsto (id : ℝ → ℝ) (𝓝[<] x) (𝓝 x) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show x - δ < x by linarith)] with t ht
    exact (heq_δ ⟨ht.1.le, by linarith [ht.2]⟩).symm
  have ht := tendsto_symmetricFourierPartialSum_of_ae_periodic_of_boundedVariationOn hL hid_int
    hfg hper hδ_pos hg_bv
  rw [hr, hl, show (x + x) / 2 = x by ring] at ht
  exact ht

/-- At both endpoints `± L` (`0 < L`), the Fourier series of `id` on `[-L, L]` converges to the
endpoint jump midpoint `0` rather than `± L`. -/
theorem tendsto_symmetricFourierPartialSum_id_endpoints {L : ℝ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ symmetricFourierPartialSum L id N L) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ symmetricFourierPartialSum L id N (-L)) atTop (𝓝 0) := by
  let h2L : Fact (0 < 2 * L) := ⟨by positivity⟩
  set g : ℝ → ℝ := fun t ↦ AddCircle.liftIco (2 * L) (-L) id (t : AddCircle (2 * L))
  have hid_int : IntegrableOn (id : ℝ → ℝ) (Ioo (-L) L) volume :=
    ((continuous_id.intervalIntegrable (-L) L).1).mono_set Ioo_subset_Ioc_self
  have hfg : g =ᵐ[volume.restrict (Ioo (-L) L)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [g]
    exact AddCircle.liftIco_coe_apply ⟨ht.1.le, by linarith [ht.2]⟩
  have hper : ∀ᵐ t : ℝ ∂volume, g (t + 2 * L) = g t :=
    Eventually.of_forall fun t ↦ by
      change AddCircle.liftIco (2 * L) (-L) id ((t + 2 * L : ℝ) : AddCircle (2 * L)) =
        AddCircle.liftIco (2 * L) (-L) id (t : AddCircle (2 * L))
      rw [AddCircle.coe_add_period]
  have hg_left : ∀ t ∈ Ico (L - L / 2) L, g t = t := fun t ht ↦ by
    dsimp [g]
    exact AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg_right : ∀ t ∈ Icc L (L + L / 2), g t = t - 2 * L := fun t ht ↦ by
    dsimp [g]
    have hcoe : (t : AddCircle (2 * L)) = ((t - 2 * L : ℝ) : AddCircle (2 * L)) := by
      rw [coe_sub_period]
    rw [hcoe]
    exact AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbv_right : BoundedVariationOn g (Icc L (L + L / 2)) := by
    have hc : BoundedVariationOn (fun _ : ℝ ↦ (2 * L : ℝ)) (Icc L (L + L / 2)) := by
      rw [BoundedVariationOn, eVariationOn.constant_on]
      · exact ENNReal.zero_ne_top
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl
    have hbv_sub : BoundedVariationOn (fun t : ℝ ↦ t - 2 * L) (Icc L (L + L / 2)) :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨BoundedVariationOn.id_Icc L (L + L / 2), hc⟩)
        (eVariationOn_sub_le' _ _ _)
    exact ne_top_of_le_ne_top hbv_sub (le_of_eq (eVariationOn.congr fun t ht ↦ hg_right t ht))
  have hbv_left : BoundedVariationOn g (Icc (L - L / 2) L) :=
    BoundedVariationOn.of_eqOn_compl_singleton L
      (BoundedVariationOn.id_Icc (L - L / 2) L) fun t ht hne ↦
        hg_left t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hg_bv : BoundedVariationOn g (Icc (L - L / 2) (L + L / 2)) := by
    have hadd := eVariationOn.Icc_add_Icc g (s := univ)
      (a := L - L / 2) (b := L) (c := L + L / 2) (by linarith) (by linarith) (mem_univ L)
    simp only [univ_inter] at hadd
    rw [BoundedVariationOn, ← hadd]
    exact ENNReal.add_ne_top.mpr ⟨hbv_left, hbv_right⟩
  have hr : Function.rightLim g L = -L := by
    apply rightLim_eq_of_tendsto
    have hcont : Continuous (fun t : ℝ ↦ t - 2 * L) := continuous_id.sub continuous_const
    have ht0 : Tendsto (fun t : ℝ ↦ t - 2 * L) (𝓝[>] L) (𝓝 (L - 2 * L)) :=
      (hcont.continuousAt (x := L)).tendsto.mono_left nhdsWithin_le_nhds
    rw [show L - 2 * L = -L by ring] at ht0
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show L < L + L / 2 by linarith)] with t ht
    exact (hg_right t ⟨ht.1.le, ht.2.le⟩).symm
  have hl : Function.leftLim g L = L := by
    apply leftLim_eq_of_tendsto
    have ht0 : Tendsto (id : ℝ → ℝ) (𝓝[<] L) (𝓝 L) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show L - L / 2 < L by linarith)] with t ht
    exact (hg_left t ⟨ht.1.le, ht.2⟩).symm
  have htL := tendsto_symmetricFourierPartialSum_of_ae_periodic_of_boundedVariationOn hL hid_int
    hfg hper (half_pos hL) hg_bv
  rw [hr, hl, show (-L + L) / 2 = 0 by ring] at htL
  refine ⟨htL, htL.congr fun N ↦ ?_⟩
  simpa [show -L + 2 * L = L by ring] using
    (periodic_symmetricFourierPartialSum hL.ne' id N (-L))

end SharpnessWitnesses

end AddCircle
