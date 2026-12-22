module

public import PaperLib.Analysis.Fourier.BesicovitchSpace
public import PaperLib.Analysis.Fourier.BohrCharacters
public import Mathlib.Topology.ContinuousMap.Bounded.Star

import Mathlib.FieldTheory.Finiteness
import Mathlib.MeasureTheory.Group.Integral

/-!
# Multivariate Bochner–Fejér Approximation on the Bohr Compactification

Construction and properties of the one-dimensional Fejér kernel on `Circle` and the multivariate
Bochner–Fejér kernel on `BohrReal`, together with uniform approximation of continuous functions on
`BohrReal` and almost periodic functions on $\mathbb{R}$ by trigonometric polynomials whose Bohr
spectra remain contained in the Bohr spectrum of the approximated function.

## Main declarations

- `Fourier.fejer1D`, `Fourier.fejer1D_def`, `Fourier.fejer1D_nonneg`,
  `Fourier.fejer1D_le_of_dist_ge`: one-dimensional Fejér kernel on `Circle` and its decay bound.
- `Fourier.bochnerFejerKernel`, `Fourier.bochnerFejerKernel_def`,
  `Fourier.bochnerFejerKernel_nonneg`, `Fourier.bochnerFejerKernel_continuous`,
  `Fourier.integral_bochnerFejerKernel_eq_one`: multivariate Bochner–Fejér kernel on `BohrReal`.
- `Fourier.bohrSpectrum_trigPoly_ofFinsupp`: Bohr spectrum of a finite trigonometric polynomial.
- `Fourier.exists_trigPoly_approx_bohrCts`, `Fourier.exists_trigPoly_tendsto_of_mem_AP`,
  `Fourier.exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra`: uniform spectrum-preserving
  trigonometric polynomial approximation on `BohrReal` and $AP(\mathbb{R})$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction

namespace Fourier

/-! ### 1. One-dimensional Fejér kernel on `Circle` -/

/-- One-dimensional Fejér kernel $F_N(z) = \frac{1}{N+1} \left|\sum_{r=0}^N z^r\right|^2$ on
`Circle`. -/
@[expose] def fejer1D (N : ℕ) (z : Circle) : ℝ :=
  (1 / ((N : ℝ) + 1)) * ‖∑ r ∈ Finset.range (N + 1), (z : ℂ) ^ r‖ ^ 2

/-- Definitional unfolding of `fejer1D`. -/
theorem fejer1D_def (N : ℕ) (z : Circle) :
    fejer1D N z = (1 / ((N : ℝ) + 1)) * ‖∑ r ∈ Finset.range (N + 1), (z : ℂ) ^ r‖ ^ 2 := rfl

/-- Nonnegativity of the one-dimensional Fejér kernel. -/
theorem fejer1D_nonneg (N : ℕ) (z : Circle) : 0 ≤ fejer1D N z := by
  rw [fejer1D_def]; positivity

private theorem geom_sum_mul_sub_one (w : ℂ) (M : ℕ) :
    (w - 1) * (∑ r ∈ Finset.range M, w ^ r) = w ^ M - 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Off-identity decay bound for the one-dimensional Fejér kernel on `Circle`. -/
theorem fejer1D_le_of_dist_ge {N : ℕ} {z : Circle} {delta : ℝ}
    (hdelta : 0 < delta) (hz : delta ≤ dist z 1) :
    fejer1D N z ≤ (2 / delta) ^ 2 / ((N : ℝ) + 1) := by
  rw [fejer1D_def]
  have hnorm_prod : ‖(z : ℂ) - 1‖ * ‖∑ r ∈ Finset.range (N + 1), (z : ℂ) ^ r‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul_sub_one (z : ℂ) (N + 1)]
    calc ‖(z : ℂ) ^ (N + 1) - 1‖ ≤ ‖(z : ℂ) ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, Circle.norm_coe, one_pow, norm_one]
      _ = 2 := by norm_num
  have hdist_eq : dist z 1 = ‖(z : ℂ) - 1‖ := by
    change dist (z : ℂ) ((1 : Circle) : ℂ) = ‖(z : ℂ) - 1‖; rw [dist_eq_norm, Circle.coe_one]
  have hsum_le : ‖∑ r ∈ Finset.range (N + 1), (z : ℂ) ^ r‖ ≤ 2 / delta := by
    rw [le_div_iff₀' hdelta]
    exact (mul_le_mul_of_nonneg_right (hdist_eq ▸ hz) (norm_nonneg _)).trans hnorm_prod
  have hsq : ‖∑ r ∈ Finset.range (N + 1), (z : ℂ) ^ r‖ ^ 2 ≤ (2 / delta) ^ 2 := by gcongr
  calc (1 / ((N : ℝ) + 1)) * ‖∑ r ∈ Finset.range (N + 1), (z : ℂ) ^ r‖ ^ 2
      ≤ (1 / ((N : ℝ) + 1)) * (2 / delta) ^ 2 := by gcongr
    _ = (2 / delta) ^ 2 / ((N : ℝ) + 1) := by ring

private theorem bohrChar_two_pi_mul (b : ℝ) (eta : BohrReal) :
    ((bohrChar (2 * Real.pi * b) eta : Circle) : ℂ) = (bohrEval eta b : ℂ) := by
  rw [bohrEval_apply]

private theorem bohrChar_nsmul_two_pi_mul (n : ℕ) (b : ℝ) (eta : BohrReal) :
    ((bohrChar ((n : ℝ) * (2 * Real.pi * b)) eta : Circle) : ℂ) =
      ((bohrEval eta b : Circle) : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi * b) =
        (n : ℝ) * (2 * Real.pi * b) + 2 * Real.pi * b := by push_cast; ring
    have hmul : ((bohrChar ((n : ℝ) * (2 * Real.pi * b) + 2 * Real.pi * b) eta : Circle) : ℂ) =
        ((bohrChar ((n : ℝ) * (2 * Real.pi * b)) eta : Circle) : ℂ) *
          ((bohrChar (2 * Real.pi * b) eta : Circle) : ℂ) := by rw [bohrChar_add]; rfl
    rw [hadd, hmul, ih, bohrChar_two_pi_mul, pow_succ]

private theorem fejer1D_complex_eq_sum (N : ℕ) (b : ℝ) (eta : BohrReal) :
    ((fejer1D N (bohrEval eta b) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
        ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) *
          bohrCharCts (((r : ℝ) - (s : ℝ)) * (2 * Real.pi * b)) eta := by
  rw [fejer1D_def]
  let w : ℂ := ∑ r ∈ Finset.range (N + 1), ((bohrEval eta b : Circle) : ℂ) ^ r
  have hnormSq : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  rw [Complex.ofReal_mul, hnormSq]
  change ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) *
      ((∑ r ∈ Finset.range (N + 1), ((bohrEval eta b : Circle) : ℂ) ^ r) *
        star (∑ s ∈ Finset.range (N + 1), ((bohrEval eta b : Circle) : ℂ) ^ s)) = _
  rw [star_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have harg : (((r : ℝ) - (s : ℝ)) * (2 * Real.pi * b)) =
      (r : ℝ) * (2 * Real.pi * b) - (s : ℝ) * (2 * Real.pi * b) := by ring
  rw [harg, bohrCharCts_sub_apply, bohrCharCts_apply, bohrCharCts_apply,
    bohrChar_nsmul_two_pi_mul, bohrChar_nsmul_two_pi_mul, star_pow]

/-! ### 2. Multivariate Bochner–Fejér kernel on `BohrReal` -/

/-- Multivariate Bochner–Fejér kernel $K_N(\eta) = \prod_i F_N(\mathrm{ev}(\eta)(v_i))$ on
`BohrReal` indexed by a finite family `v : ι → ℝ`, where
$\mathrm{ev}(\eta)(t) = \chi_{2\pi t}(\eta)$ is `bohrEval`. -/
@[expose] def bochnerFejerKernel {ι : Type*} [Fintype ι] (v : ι → ℝ) (N : ℕ)
    (eta : BohrReal) : ℝ :=
  ∏ i : ι, fejer1D N (bohrEval eta (v i))

/-- Definitional unfolding of `bochnerFejerKernel`. -/
theorem bochnerFejerKernel_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (N : ℕ) (eta : BohrReal) :
    bochnerFejerKernel v N eta = ∏ i : ι, fejer1D N (bohrEval eta (v i)) := rfl

/-- Nonnegativity of the multivariate Bochner–Fejér kernel. -/
theorem bochnerFejerKernel_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) (N : ℕ)
    (eta : BohrReal) : 0 ≤ bochnerFejerKernel v N eta :=
  Finset.prod_nonneg fun _ _ ↦ fejer1D_nonneg N _

/-- Continuity of the multivariate Bochner–Fejér kernel on `BohrReal`. -/
theorem bochnerFejerKernel_continuous {ι : Type*} [Fintype ι] (v : ι → ℝ) (N : ℕ) :
    Continuous (bochnerFejerKernel v N) := by
  simp only [funext fun eta ↦ bochnerFejerKernel_def v N eta, fejer1D_def]; fun_prop

private theorem bochnerFejerKernel_complex_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (N : ℕ) (eta : BohrReal) :
    ((bochnerFejerKernel v N eta : ℝ) : ℂ) =
      ∑ j : ι → Finset.range (N + 1) × Finset.range (N + 1),
        (((1 / ((N : ℝ) + 1)) ^ Fintype.card ι : ℝ) : ℂ) *
          bohrCharCts
            (∑ i : ι, (((j i).1.val : ℝ) - ((j i).2.val : ℝ)) * (2 * Real.pi * v i)) eta := by
  rw [bochnerFejerKernel_def, Complex.ofReal_prod]
  have hfactor : ∀ i : ι, ((fejer1D N (bohrEval eta (v i)) : ℝ) : ℂ) =
      ∑ p : Finset.range (N + 1) × Finset.range (N + 1),
        ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) *
          bohrCharCts (((p.1.val : ℝ) - (p.2.val : ℝ)) * (2 * Real.pi * v i)) eta := fun i ↦ by
    rw [fejer1D_complex_eq_sum]
    simp_rw [← Finset.sum_coe_sort (Finset.range (N + 1))]
    rw [← Fintype.sum_prod_type']
  simp only [hfactor]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Complex.ofReal_pow]; congr 1
  let U : Finset ι := Finset.univ
  change (∏ i ∈ U,
      bohrCharCts ((((j i).1.val : ℝ) - ((j i).2.val : ℝ)) * (2 * Real.pi * v i)) eta) =
    bohrCharCts (∑ i ∈ U, (((j i).1.val : ℝ) - ((j i).2.val : ℝ)) * (2 * Real.pi * v i)) eta
  induction U using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, bohrCharCts_zero, one_apply]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, bohrCharCts_add, mul_apply, ih]

private theorem integral_finset_sum_bohr {J : Type*} (s : Finset J)
    (f : J → BohrReal → ℂ) (hf : ∀ j ∈ s, Integrable (f j) bohrMeasure) :
    (∫ eta, ∑ j ∈ s, f j eta ∂bohrMeasure) = ∑ j ∈ s, ∫ eta, f j eta ∂bohrMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsum : (fun eta ↦ ∑ k ∈ insert j s, f k eta) =
        fun eta ↦ f j eta + ∑ k ∈ s, f k eta := by ext eta; exact Finset.sum_insert hj
    have hint_s : Integrable (fun eta ↦ ∑ k ∈ s, f k eta) bohrMeasure := by
      clear ih hj hsum
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha iht =>
        have h' : (fun eta ↦ ∑ k ∈ insert a t, f k eta) =
            fun eta ↦ f a eta + ∑ k ∈ t, f k eta := by ext eta; exact Finset.sum_insert ha
        rw [h']
        exact (hf a (by simp)).add (iht fun k hk ↦ hf k (by
          rcases Finset.mem_insert.mp hk with rfl | hkt
          · simp
          · simp [hkt]))
    rw [hsum, Finset.sum_insert hj, integral_add (hf j (Finset.mem_insert_self j s)) hint_s,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- For a $\mathbb{Q}$-linearly independent frequency tuple `v : ι → ℝ`, the multivariate
Bochner–Fejér kernel has unit integral over `BohrReal`. -/
theorem integral_bochnerFejerKernel_eq_one {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : LinearIndependent ℚ v) (N : ℕ) :
    ∫ eta, bochnerFejerKernel v N eta ∂bohrMeasure = 1 := by
  classical
  let freq : (ι → Finset.range (N + 1) × Finset.range (N + 1)) → ℝ := fun j ↦
    ∑ i : ι, (((j i).1.val : ℝ) - ((j i).2.val : ℝ)) * (2 * Real.pi * v i)
  let c : ℂ := (((1 / ((N : ℝ) + 1)) ^ Fintype.card ι : ℝ) : ℂ)
  have hcomplex : ((∫ eta, bochnerFejerKernel v N eta ∂bohrMeasure : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [bochnerFejerKernel_complex_eq_sum]
    rw [integral_finset_sum_bohr Finset.univ _ fun j _ ↦
      (Continuous.integrable_of_hasCompactSupport
        (by fun_prop : Continuous fun eta : BohrReal ↦ c * bohrCharCts (freq j) eta)
        (HasCompactSupport.of_compactSpace _))]
    have hterm : ∀ j, (∫ eta, c * bohrCharCts (freq j) eta ∂bohrMeasure) =
        if ∀ i : ι, (j i).1 = (j i).2 then c else 0 := fun j ↦ by
      rw [integral_const_mul, integral_bohrChar_eq_ite]
      have hiff : freq j = 0 ↔ ∀ i : ι, (j i).1 = (j i).2 := by
        constructor
        · intro hsum0
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hq : ∑ i : ι, (((j i).1.val : ℤ) - ((j i).2.val : ℤ) : ℚ) • v i = 0 := by
            have hfactor : freq j = (2 * Real.pi) *
                ∑ i : ι, ((((j i).1.val : ℤ) - ((j i).2.val : ℤ) : ℚ) : ℝ) * v i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
            rw [hfactor, mul_eq_zero, or_iff_right hpi] at hsum0
            simpa [Rat.smul_def] using hsum0
          have hzero := Fintype.linearIndependent_iff.mp hv
            (fun i : ι ↦ (((j i).1.val : ℤ) - ((j i).2.val : ℤ) : ℚ)) hq
          intro i
          have hdiff : ((j i).1.val : ℤ) - ((j i).2.val : ℤ) = 0 := by exact_mod_cast hzero i
          exact Subtype.ext (Nat.cast_injective (sub_eq_zero.mp hdiff))
        · intro hall
          exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i]; simp
      by_cases hall : ∀ i : ι, (j i).1 = (j i).2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hiff.mpr hall))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall)), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hall (hiff.mp h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hall h)), mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    let diag : Finset (Finset.range (N + 1) × Finset.range (N + 1)) :=
      Finset.univ.filter fun p ↦ p.1 = p.2
    have hcard_diag : diag.card = N + 1 := by
      have hbij : diag = Finset.univ.image (fun r : Finset.range (N + 1) ↦ (r, r)) := by
        ext p; simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp⟩, fun ⟨_, hr⟩ ↦ hr ▸ rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_coe, Finset.card_range]
    have hfilter_eq : (Finset.univ.filter fun j : ι → Finset.range (N + 1) × Finset.range (N + 1) ↦
        ∀ i : ι, (j i).1 = (j i).2) = Fintype.piFinset (fun _ : ι ↦ diag) := by
      ext j; simp [diag]
    rw [hfilter_eq, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, hcard_diag,
      Finset.card_univ, nsmul_eq_mul]
    dsimp [c]; push_cast; rw [← mul_pow]
    have hpos : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
    rw [mul_one_div_cancel hpos, one_pow]
  exact Complex.ofReal_inj.mp hcomplex

/-! ### 3. Bohr spectrum of trigonometric polynomials -/

/-- The Bohr spectrum of a trigonometric polynomial `TrigPoly.ofFinsupp a` equals `a.support`. -/
theorem bohrSpectrum_trigPoly_ofFinsupp (a : ℝ →₀ ℂ) :
    BesicovitchSpace.bohrSpectrum (trigPolyToBesicovitch (TrigPoly.ofFinsupp a)) =
      (a.support : Set ℝ) := by
  classical
  rw [bohrSpectrum_eq_bohrSpectrumL2, besicovitchToL2Bohr_trigPoly]
  ext lam
  rw [bohrSpectrumL2_def, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff]
  have hcoeff : bohrCoeffL2 (∑ mu ∈ a.support, a mu • bohrCharLp mu) lam = a lam := by
    rw [← bohrTransformL2_symm_apply]
    have hsum : (∑ mu ∈ a.support, a mu • bohrCharLp mu) =
        bohrTransformL2 (∑ mu ∈ a.support, lp.single (E := fun _ : ℝ ↦ ℂ) 2 mu (a mu)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun mu _ ↦ (bohrTransformL2_single_smul mu (a mu)).symm
    rw [hsum, LinearIsometryEquiv.symm_apply_apply, FunLike.coe_sum, Finset.sum_apply]
    by_cases hlam : lam ∈ a.support
    · rw [Finset.sum_eq_single lam]
      · simp
      · intro mu _ hmu; simp [lp.single_apply, Ne.symm hmu]
      · intro hnot; exact False.elim (hnot hlam)
    · rw [Finsupp.notMem_support_iff.mp hlam, Finset.sum_eq_zero]
      intro mu hmu
      have hne : lam ≠ mu := fun h ↦ hlam (h ▸ hmu)
      simp [lp.single_apply, Pi.single_eq_of_ne hne]
  rw [hcoeff]

/-! ### 4. Uniform approximation on `BohrReal` and `almostPeriodicSubalgebra` -/

private theorem integral_bohrCharCts_conv (F : C(BohrReal, ℂ)) (lam : ℝ) (xi : BohrReal) :
    (∫ eta, F (xi * eta⁻¹) * bohrCharCts lam eta ∂bohrMeasure) =
      bohrCoeffL2 (ContinuousMap.toLp 2 bohrMeasure ℂ F) lam * bohrCharCts lam xi := by
  have hinv : (∫ eta, F (xi * eta⁻¹) * bohrCharCts lam eta ∂bohrMeasure) =
      ∫ eta, F (xi * eta) * bohrCharCts lam eta⁻¹ ∂bohrMeasure := by
    simpa only [inv_inv] using (MeasureTheory.integral_inv_eq_self
      (fun eta : BohrReal ↦ F (xi * eta⁻¹) * bohrCharCts lam eta) bohrMeasure).symm
  have hmul : (∫ eta, F (xi * eta) * bohrCharCts lam eta⁻¹ ∂bohrMeasure) =
      ∫ eta, F (xi * (xi⁻¹ * eta)) * bohrCharCts lam (xi⁻¹ * eta)⁻¹ ∂bohrMeasure :=
    (MeasureTheory.integral_mul_left_eq_self
      (fun eta : BohrReal ↦ F (xi * eta) * bohrCharCts lam eta⁻¹) xi⁻¹).symm
  rw [hinv, hmul, bohrCoeffL2_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure F] with eta heta
  have hgroup : (xi⁻¹ * eta)⁻¹ = xi * eta⁻¹ := by rw [mul_comm xi⁻¹ eta, mul_inv_rev, inv_inv]
  rw [heta, ← mul_assoc, mul_inv_cancel, one_mul, hgroup,
    bohrCharCts_apply, bohrCharCts_apply, bohrCharCts_apply]
  have hchar : ((bohrChar lam (xi * eta⁻¹) : Circle) : ℂ) =
      ((bohrChar lam xi : Circle) : ℂ) * star ((bohrChar lam eta : Circle) : ℂ) := by
    rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]; rfl
  rw [hchar]; ring

private theorem exists_integral_basis_of_finset (S : Finset ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (v : ι → ℝ) (c : ℝ → ι → ℤ),
      LinearIndependent ℚ v ∧ ∀ t ∈ S, t = ∑ i : ι, (c t i : ℝ) * v i := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  have hfd : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let bQ := IsNoetherian.finsetBasis ℚ V
  let ι := IsNoetherian.finsetBasisIndex ℚ V
  let coord : ℝ → ι → ℚ := fun t i ↦
    if ht : t ∈ S then bQ.repr ⟨t, Submodule.subset_span ht⟩ i else 0
  let D : ℕ := ∏ t ∈ S, ∏ i : ι, (coord t i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (coord t i).den_nz
  let v : ι → ℝ := fun i ↦ (D : ℝ)⁻¹ * (bQ i : ℝ)
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have hfactor : ∑ i : ι, g i • v i = (D : ℝ)⁻¹ * ∑ i : ι, g i • (bQ i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Rat.smul_def, mul_left_comm]
    rw [hfactor, mul_eq_zero, or_iff_right (inv_ne_zero hDR)] at hg
    exact Fintype.linearIndependent_iff.mp bQ.linearIndependent g (Subtype.ext (by simpa using hg))
  let coeffInt : ℝ → ι → ℤ := fun t i ↦ (coord t i).num * ((D / (coord t i).den : ℕ) : ℤ)
  refine ⟨ι, inferInstance, inferInstance, v, coeffInt, hv_li, fun t ht ↦ ?_⟩
  have htV : (⟨t, Submodule.subset_span ht⟩ : V) = ∑ i : ι, coord t i • bQ i := by
    have hc : ∀ i : ι, coord t i = bQ.repr ⟨t, Submodule.subset_span ht⟩ i :=
      fun i ↦ by simp [coord, ht]
    simp_rw [hc]; exact (bQ.sum_repr ⟨t, Submodule.subset_span ht⟩).symm
  conv_lhs => rw [show t = ∑ i : ι, (coord t i : ℝ) * (bQ i : ℝ) by
    simpa [Rat.smul_def] using congrArg Subtype.val htV]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdvd : (coord t i).den ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j : ι ↦ (coord t j).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun s : ℝ ↦ ∏ j : ι, (coord s j).den) ht)
  have hmul_den : ((D / (coord t i).den : ℕ) : ℝ) * ((coord t i).den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hdenR : ((coord t i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (coord t i).den_nz
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  dsimp [coeffInt, v]; rw [Rat.cast_def (coord t i)]; push_cast
  calc ((coord t i).num : ℝ) / ((coord t i).den : ℝ) * (bQ i : ℝ)
      = ((coord t i).num : ℝ) * (((D / (coord t i).den : ℕ) : ℝ) * ((coord t i).den : ℝ) /
          ((coord t i).den : ℝ)) * ((D : ℝ)⁻¹ * (bQ i : ℝ)) := by
        rw [hmul_den]; field_simp [hDR, hdenR]
    _ = ((coord t i).num : ℝ) * ((D / (coord t i).den : ℕ) : ℝ) * ((D : ℝ)⁻¹ * (bQ i : ℝ)) := by
        rw [mul_div_cancel_right₀ _ hdenR]

private theorem exists_nhds_one_sub_dist_lt (F : C(BohrReal, ℂ)) {eps : ℝ} (heps : 0 < eps) :
    ∃ U ∈ 𝓝 (1 : BohrReal),
      ∀ xi eta : BohrReal, eta ∈ U → dist (F (xi * eta⁻¹)) (F xi) < eps := by
  let phi : BohrReal × BohrReal → ℝ := fun p ↦ dist (F (p.1 * p.2⁻¹)) (F p.1)
  have htube : ∀ xi : BohrReal, ∃ (V W : Set BohrReal),
      IsOpen V ∧ IsOpen W ∧ xi ∈ V ∧ (1 : BohrReal) ∈ W ∧
      ∀ a b : BohrReal, a ∈ V → b ∈ W → dist (F (a * b⁻¹)) (F a) < eps := fun xi ↦ by
    have hopen : IsOpen (phi ⁻¹' Set.Iio eps) :=
      isOpen_Iio.preimage (by dsimp [phi]; fun_prop)
    rw [isOpen_prod_iff] at hopen
    obtain ⟨V, W, hVo, hWo, hxiV, h1W, hsub⟩ := hopen xi 1 (by simp [phi, heps])
    exact ⟨V, W, hVo, hWo, hxiV, h1W, fun a b ha hb ↦ hsub (Set.mk_mem_prod ha hb)⟩
  choose V W hVo hWo hxiV h1W hsub using htube
  obtain ⟨K, hK⟩ :=
    isCompact_univ.elim_finite_subcover V hVo (fun xi _ ↦ Set.mem_iUnion.mpr ⟨xi, hxiV xi⟩)
  refine ⟨⋂ xi ∈ K, W xi, (biInter_finset_mem K).mpr fun xi _ ↦ (hWo xi).mem_nhds (h1W xi), ?_⟩
  intro xi eta heta
  obtain ⟨xi0, hxi0K, hxiV0⟩ := Set.mem_iUnion₂.mp (hK (Set.mem_univ xi))
  exact hsub xi0 xi eta hxiV0 (Set.mem_iInter₂.mp heta xi0 hxi0K)

private theorem exists_basis_box_subset_nhds {U : Set BohrReal} (hU : U ∈ 𝓝 (1 : BohrReal)) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℝ) (delta : ℝ),
      LinearIndependent ℚ v ∧ 0 < delta ∧
      ∀ eta : BohrReal, (∀ i : ι, dist (bohrEval eta (v i)) 1 < delta) → eta ∈ U := by
  classical
  have hbohr1 : bohrEval 1 = fun _ : ℝ ↦ (1 : Circle) :=
    funext fun t ↦ by rw [bohrEval_apply, map_one]
  rw [isInducing_bohrEval.nhds_eq_comap, hbohr1, Filter.mem_comap] at hU
  obtain ⟨W, hW_nhds, hW_sub⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hW_nhds
  obtain ⟨I, hI_fin, t_set, ht_nhds, hI_sub⟩ := hW_nhds
  let S : Finset ℝ := hI_fin.toFinset
  have hS_ball : ∃ delta0 > 0, ∀ eta : BohrReal,
      (∀ t ∈ S, dist (bohrEval eta t) 1 < delta0) → eta ∈ U := by
    by_cases hS : S.Nonempty
    · choose d hd_pos hd_sub using fun t : S ↦ Metric.mem_nhds_iff.mp (ht_nhds t.val)
      let delta0 := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hS.coe_sort) d
      refine ⟨delta0, (Finset.lt_inf'_iff _).mpr fun t _ ↦ hd_pos t, fun eta heta ↦
        hW_sub (hI_sub fun t htI ↦ ?_)⟩
      have htS : t ∈ S := hI_fin.mem_toFinset.mpr htI
      exact hd_sub ⟨t, htS⟩ (lt_of_lt_of_le (heta t htS) (Finset.inf'_le d (Finset.mem_univ _)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, zero_lt_one, fun eta _ ↦ hW_sub (hI_sub fun t htI ↦ ?_)⟩
      have htS : t ∈ S := hI_fin.mem_toFinset.mpr htI; rw [hS] at htS; simp at htS
  obtain ⟨delta0, hdelta0_pos, hS_imp_U⟩ := hS_ball
  obtain ⟨ι, hFin, _, v, c, hv_li, hS_span⟩ := exists_integral_basis_of_finset S
  by_cases hS : S.Nonempty
  · have hnhds_t : ∀ t : S,
        {z : ι → Circle | dist (∏ i : ι, (z i) ^ (c t.val i)) 1 < delta0} ∈
          𝓝 (fun _ : ι ↦ (1 : Circle)) := fun t ↦
      (isOpen_lt ((by fun_prop : Continuous fun z : ι → Circle ↦
        ∏ i : ι, (z i) ^ (c t.val i)).dist continuous_const) continuous_const).mem_nhds
        (by simpa using hdelta0_pos)
    obtain ⟨delta, hdelta_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.iInter_mem.mpr hnhds_t)
    refine ⟨ι, hFin, v, delta, hv_li, hdelta_pos, fun eta heta ↦ hS_imp_U eta fun t htS ↦ ?_⟩
    have hz_mem : (fun i : ι ↦ bohrEval eta (v i)) ∈
        Metric.ball (fun _ : ι ↦ (1 : Circle)) delta := by
      rw [Metric.mem_ball, dist_pi_lt_iff hdelta_pos]; exact heta
    have hprod_dist := Set.mem_iInter.mp (hball hz_mem) ⟨t, htS⟩
    have heta_t : bohrEval eta t = ∏ i : ι, (bohrEval eta (v i)) ^ (c t i) := by
      conv_lhs => rw [hS_span t htS]
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.prod_empty, bohrEval_zero]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, bohrEval_add eta, ih, Finset.prod_insert hi]; congr 1
        induction c t i using Int.induction_on with
        | zero => rw [Int.cast_zero, zero_mul, bohrEval_zero, zpow_zero]
        | succ k ihk =>
          rw [show (((k : ℤ) + 1 : ℤ) : ℝ) * v i = ((k : ℤ) : ℝ) * v i + v i by push_cast; ring,
            bohrEval_add eta, ihk, zpow_add_one]
        | pred k ihk =>
          rw [show ((-k - 1 : ℤ) : ℝ) * v i = ((-k : ℤ) : ℝ) * v i - v i by push_cast; ring,
            bohrEval_sub eta, ihk, zpow_sub_one, div_eq_mul_inv]
    rwa [heta_t]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨ι, hFin, v, 1, hv_li, zero_lt_one, fun eta _ ↦ hS_imp_U eta fun t htS ↦ ?_⟩
    rw [hS] at htS; simp at htS

private theorem integral_bochnerFejerKernel_compl_box_le {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : LinearIndependent ℚ v) {delta : ℝ} (hdelta : 0 < delta) (N : ℕ) :
    ∫ eta in ({eta : BohrReal | ∀ i : ι, dist (bohrEval eta (v i)) 1 < delta})ᶜ,
        bochnerFejerKernel v N eta ∂bohrMeasure ≤
      (Fintype.card ι : ℝ) * ((2 / delta) ^ 2 / ((N : ℝ) + 1)) := by
  classical
  let A : ι → Set BohrReal := fun i ↦ {eta : BohrReal | delta ≤ dist (bohrEval eta (v i)) 1}
  let C : ℝ := (2 / delta) ^ 2 / ((N : ℝ) + 1)
  have hint_K : Integrable (bochnerFejerKernel v N) bohrMeasure :=
    (bochnerFejerKernel_continuous v N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq_compl :
      ({eta : BohrReal | ∀ i : ι, dist (bohrEval eta (v i)) 1 < delta})ᶜ = ⋃ i : ι, A i := by
    ext eta; simp [A]
  rw [heq_compl]
  have hmeas_i : ∀ i : ι, MeasurableSet (A i) := fun i ↦
    (isClosed_le continuous_const
      ((continuous_bohrEval_apply (v i)).dist continuous_const)).measurableSet
  have hle_sum : (∫ eta in (⋃ i : ι, A i), bochnerFejerKernel v N eta ∂bohrMeasure) ≤
      ∑ i : ι, ∫ eta in A i, bochnerFejerKernel v N eta ∂bohrMeasure := by
    rw [show (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i by simp]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      set B := ⋃ j ∈ s, A j
      have hB : MeasurableSet B := Finset.measurableSet_biUnion s fun j _ ↦ hmeas_i j
      rw [(Set.union_sdiff_self (s := A i) (t := B)).symm,
        setIntegral_union disjoint_sdiff_self_right (hB.diff (hmeas_i i))
          hint_K.integrableOn hint_K.integrableOn]
      have hdiff : ∫ eta in B \ A i, bochnerFejerKernel v N eta ∂bohrMeasure ≤
          ∫ eta in B, bochnerFejerKernel v N eta ∂bohrMeasure :=
        setIntegral_mono_set hint_K.integrableOn
          (Eventually.of_forall (bochnerFejerKernel_nonneg v N))
          (Eventually.of_forall fun _ h ↦ h.1)
      linarith
  have heach_i : ∀ i : ι, ∫ eta in A i, bochnerFejerKernel v N eta ∂bohrMeasure ≤ C := fun i ↦ by
    let v_erase : {j : ι // j ≠ i} → ℝ := fun j ↦ v j.val
    have hv_erase_li : LinearIndependent ℚ v_erase :=
      hv.comp (fun j : {j : ι // j ≠ i} ↦ j.val) (fun _ _ h ↦ Subtype.ext h)
    have hint_erase : Integrable (bochnerFejerKernel v_erase N) bohrMeasure :=
      (bochnerFejerKernel_continuous v_erase N).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ eta ∈ A i, bochnerFejerKernel v N eta ≤ C * bochnerFejerKernel v_erase N eta :=
      fun eta heta ↦ by
        have hsplit : bochnerFejerKernel v N eta =
            fejer1D N (bohrEval eta (v i)) * bochnerFejerKernel v_erase N eta := by
          rw [bochnerFejerKernel_def, bochnerFejerKernel_def]; dsimp only [v_erase]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          exact congrArg _ (Finset.prod_subtype (Finset.univ.erase i) (fun _ ↦ by simp) _)
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (fejer1D_le_of_dist_ge hdelta heta)
          (bochnerFejerKernel_nonneg v_erase N eta)
    calc ∫ eta in A i, bochnerFejerKernel v N eta ∂bohrMeasure
        ≤ ∫ eta in A i, C * bochnerFejerKernel v_erase N eta ∂bohrMeasure :=
          setIntegral_mono_on hint_K.integrableOn (hint_erase.const_mul C).integrableOn
            (hmeas_i i) hpt
      _ = C * ∫ eta in A i, bochnerFejerKernel v_erase N eta ∂bohrMeasure := integral_const_mul _ _
      _ ≤ C * ∫ eta, bochnerFejerKernel v_erase N eta ∂bohrMeasure :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_erase
              (Eventually.of_forall (bochnerFejerKernel_nonneg v_erase N)))
                (by dsimp [C]; positivity)
      _ = C := by rw [integral_bochnerFejerKernel_eq_one hv_erase_li N, mul_one]
  calc ∫ eta in (⋃ i : ι, A i), bochnerFejerKernel v N eta ∂bohrMeasure
      ≤ ∑ i : ι, ∫ eta in A i, bochnerFejerKernel v N eta ∂bohrMeasure := hle_sum
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ ↦ heach_i i
    _ = (Fintype.card ι : ℝ) * C := by simp

private theorem finset_sum_finsupp_single_apply {J : Type*} (s : Finset J)
    (f : J → ℝ) (c : J → ℂ) (lam : ℝ) :
    (∑ j ∈ s, Finsupp.single (f j) (c j)) lam = ∑ j ∈ s, (Finsupp.single (f j) (c j)) lam := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply, ih]

private theorem finset_sum_finsupp_single_sum {J : Type*} (s : Finset J)
    (f : J → ℝ) (c : J → ℂ) (g : ℝ → ℂ → ℂ) (hg0 : ∀ lam : ℝ, g lam 0 = 0)
    (hg_add : ∀ (lam : ℝ) (c1 c2 : ℂ), g lam (c1 + c2) = g lam c1 + g lam c2) :
    (∑ j ∈ s, Finsupp.single (f j) (c j)).sum g = ∑ j ∈ s, g (f j) (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      Finsupp.sum_add_index (fun lam _ ↦ hg0 lam) (fun lam _ c1 c2 ↦ hg_add lam c1 c2),
      Finsupp.sum_single_index (hg0 (f j)), ih]

/-- Multivariate Bochner–Fejér approximation on `BohrReal`: every continuous function
$F \in C(\mathbb{R}_B, \mathbb{C})$ can be uniformly approximated within $\varepsilon > 0$ by a
finite trigonometric polynomial whose Bohr spectrum is contained in $\Sigma(F)$. -/
theorem exists_trigPoly_approx_bohrCts (F : C(BohrReal, ℂ)) {eps : ℝ} (heps : 0 < eps) :
    ∃ a : ℝ →₀ ℂ,
      BesicovitchSpace.bohrSpectrum (trigPolyToBesicovitch (TrigPoly.ofFinsupp a)) ⊆
        bohrSpectrumL2 (ContinuousMap.toLp 2 bohrMeasure ℂ F) ∧
      ∀ xi : BohrReal, ‖(∑ lam ∈ a.support, a lam * bohrCharCts lam xi) - F xi‖ < eps := by
  classical
  obtain ⟨U, hU_nhds, hU_one⟩ := exists_nhds_one_sub_dist_lt F (by linarith : 0 < eps / 4)
  obtain ⟨ι, hFin, v, delta, hv_li, hdelta_pos, hV_imp_U⟩ := exists_basis_box_subset_nhds hU_nhds
  let M_const : ℝ := 2 * ‖F‖ * (Fintype.card ι : ℝ) * (2 / delta) ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (M_const / (eps / 4))
  have hN_bound : M_const / ((N : ℝ) + 1) ≤ eps / 4 := by
    have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    by_cases hM0 : M_const = 0
    · simp [hM0]; linarith
    · have h1 : M_const / (eps / 4) < (N : ℝ) + 1 := lt_trans hN (lt_add_one _)
      rw [div_lt_iff₀ (by linarith)] at h1; rw [div_le_iff₀ hposN]; nlinarith
  have hK_int_one := integral_bochnerFejerKernel_eq_one hv_li N
  let fL2 : Lp ℂ 2 bohrMeasure := ContinuousMap.toLp 2 bohrMeasure ℂ F
  let freqOf : (ι → Finset.range (N + 1) × Finset.range (N + 1)) → ℝ := fun j ↦
    ∑ i : ι, (((j i).1.val : ℝ) - ((j i).2.val : ℝ)) * (2 * Real.pi * v i)
  let coeffC : ℂ := (((1 / ((N : ℝ) + 1)) ^ Fintype.card ι : ℝ) : ℂ)
  let a : ℝ →₀ ℂ := ∑ j : ι → Finset.range (N + 1) × Finset.range (N + 1),
    Finsupp.single (freqOf j) (coeffC * bohrCoeffL2 fL2 (freqOf j))
  refine ⟨a, ?_, ?_⟩
  · rw [bohrSpectrum_trigPoly_ofFinsupp]
    intro lam hlam
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hlam
    change (∑ j ∈ Finset.univ,
      Finsupp.single (freqOf j) (coeffC * bohrCoeffL2 fL2 (freqOf j))) lam ≠ 0 at hlam
    rw [finset_sum_finsupp_single_apply] at hlam
    by_contra hnot
    have hcoeff0 : bohrCoeffL2 fL2 lam = 0 := by by_contra hne; exact hnot hne
    refine hlam (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hj : freqOf j = lam
    · subst hj; simp [hcoeff0]
    · simp [hj]
  · intro xi
    let K : BohrReal → ℂ := fun eta ↦ ((bochnerFejerKernel v N eta : ℝ) : ℂ)
    let g : BohrReal → ℂ := fun eta ↦ (F (xi * eta⁻¹) - F xi) * K eta
    have hcont_K : Continuous K :=
      Complex.continuous_ofReal.comp (bochnerFejerKernel_continuous v N)
    have hpoly : (∑ lam ∈ a.support, a lam * bohrCharCts lam xi) =
        ∫ eta, F (xi * eta⁻¹) * K eta ∂bohrMeasure := by
      have ha_eval : (∑ lam ∈ a.support, a lam * bohrCharCts lam xi) =
          ∑ j : ι → Finset.range (N + 1) × Finset.range (N + 1),
            (coeffC * bohrCoeffL2 fL2 (freqOf j)) * bohrCharCts (freqOf j) xi :=
        finset_sum_finsupp_single_sum Finset.univ freqOf
          (fun j ↦ coeffC * bohrCoeffL2 fL2 (freqOf j))
          (fun lam c ↦ c * bohrCharCts lam xi) (fun _ ↦ zero_mul _) (fun _ c1 c2 ↦ add_mul c1 c2 _)
      rw [ha_eval]; simp_rw [K, bochnerFejerKernel_complex_eq_sum, Finset.mul_sum]
      rw [integral_finset_sum_bohr Finset.univ _ fun j _ ↦
        (Continuous.integrable_of_hasCompactSupport
          (by fun_prop : Continuous fun eta : BohrReal ↦
            F (xi * eta⁻¹) * (coeffC * bohrCharCts (freqOf j) eta))
          (HasCompactSupport.of_compactSpace _))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [show ∀ eta : BohrReal, F (xi * eta⁻¹) * (coeffC * bohrCharCts (freqOf j) eta) =
        coeffC * (F (xi * eta⁻¹) * bohrCharCts (freqOf j) eta) from fun _ ↦ by ring]
      rw [integral_const_mul, integral_bohrCharCts_conv F (freqOf j) xi]; ring
    have hF_const : F xi = ∫ eta, F xi * K eta ∂bohrMeasure := by
      rw [integral_const_mul, integral_complex_ofReal, hK_int_one]; simp
    have hint1 : Integrable (fun eta ↦ F (xi * eta⁻¹) * K eta) bohrMeasure :=
      ((F.continuous.comp (continuous_const.mul continuous_inv)).mul hcont_K
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hint2 : Integrable (fun eta ↦ F xi * K eta) bohrMeasure :=
      (continuous_const.mul hcont_K).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_int : (∫ eta, F (xi * eta⁻¹) * K eta ∂bohrMeasure) -
        (∫ eta, F xi * K eta ∂bohrMeasure) = ∫ eta, g eta ∂bohrMeasure := by
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [g, sub_mul])
    rw [hpoly]; conv_lhs => rw [hF_const]
    rw [hsub_int]
    let U_box : Set BohrReal :=
      {eta : BohrReal | ∀ i : ι, dist (bohrEval eta (v i)) 1 < delta}
    have hU_box_meas : MeasurableSet U_box := by
      rw [show U_box = ⋂ i : ι, {eta : BohrReal | dist (bohrEval eta (v i)) 1 < delta} by
        ext eta; simp [U_box]]
      exact (isOpen_iInter_of_finite fun i ↦
        isOpen_lt ((continuous_bohrEval_apply (v i)).dist continuous_const)
          continuous_const).measurableSet
    have hint_diff : Integrable g bohrMeasure :=
      (((F.continuous.comp (continuous_const.mul continuous_inv)).sub continuous_const).mul
        hcont_K).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_K : Integrable (bochnerFejerKernel v N) bohrMeasure :=
      (bochnerFejerKernel_continuous v N).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add_compl hU_box_meas hint_diff]
    have hnorm_in : ‖∫ eta in U_box, g eta ∂bohrMeasure‖ ≤ eps / 4 := by
      calc ‖∫ eta in U_box, g eta ∂bohrMeasure‖
          ≤ ∫ eta in U_box, ‖g eta‖ ∂bohrMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ eta in U_box, (eps / 4) * bochnerFejerKernel v N eta ∂bohrMeasure := by
            refine setIntegral_mono_on hint_diff.norm.integrableOn
              (hint_K.const_mul _).integrableOn hU_box_meas fun eta heta ↦ ?_
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (bochnerFejerKernel_nonneg v N eta), ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (hU_one xi eta (hV_imp_U eta heta)).le
              (bochnerFejerKernel_nonneg v N eta)
        _ = (eps / 4) * ∫ eta in U_box, bochnerFejerKernel v N eta ∂bohrMeasure :=
            integral_const_mul _ _
        _ ≤ (eps / 4) * ∫ eta, bochnerFejerKernel v N eta ∂bohrMeasure :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hint_K
                (Eventually.of_forall (bochnerFejerKernel_nonneg v N))) (by positivity)
        _ = eps / 4 := by rw [hK_int_one, mul_one]
    have hnorm_out : ‖∫ eta in U_boxᶜ, g eta ∂bohrMeasure‖ ≤ eps / 4 := by
      calc ‖∫ eta in U_boxᶜ, g eta ∂bohrMeasure‖
          ≤ ∫ eta in U_boxᶜ, ‖g eta‖ ∂bohrMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ eta in U_boxᶜ, (2 * ‖F‖) * bochnerFejerKernel v N eta ∂bohrMeasure := by
            refine setIntegral_mono_on hint_diff.norm.integrableOn
              (hint_K.const_mul _).integrableOn hU_box_meas.compl fun eta _ ↦ ?_
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (bochnerFejerKernel_nonneg v N eta)]
            have hboundF : ‖F (xi * eta⁻¹) - F xi‖ ≤ 2 * ‖F‖ := by
              calc ‖F (xi * eta⁻¹) - F xi‖ ≤ ‖F (xi * eta⁻¹)‖ + ‖F xi‖ := norm_sub_le _ _
                _ ≤ ‖F‖ + ‖F‖ := add_le_add (ContinuousMap.norm_coe_le_norm F _)
                    (ContinuousMap.norm_coe_le_norm F _)
                _ = 2 * ‖F‖ := (two_mul ‖F‖).symm
            exact mul_le_mul_of_nonneg_right hboundF (bochnerFejerKernel_nonneg v N eta)
        _ = (2 * ‖F‖) * ∫ eta in U_boxᶜ, bochnerFejerKernel v N eta ∂bohrMeasure :=
            integral_const_mul _ _
        _ ≤ (2 * ‖F‖) * ((Fintype.card ι : ℝ) * ((2 / delta) ^ 2 / ((N : ℝ) + 1))) := by
            gcongr; exact integral_bochnerFejerKernel_compl_box_le hv_li hdelta_pos N
        _ = M_const / ((N : ℝ) + 1) := by dsimp [M_const]; ring
        _ ≤ eps / 4 := hN_bound
    calc ‖(∫ eta in U_box, g eta ∂bohrMeasure) + ∫ eta in U_boxᶜ, g eta ∂bohrMeasure‖
        ≤ ‖∫ eta in U_box, g eta ∂bohrMeasure‖ + ‖∫ eta in U_boxᶜ, g eta ∂bohrMeasure‖ :=
          norm_add_le _ _
      _ ≤ eps / 4 + eps / 4 := add_le_add hnorm_in hnorm_out
      _ < eps := by linarith

/-- Every almost periodic function $f \in AP(\mathbb{R})$ is the uniform limit on $\mathbb{R}$ of a
sequence of trigonometric polynomials whose Bohr spectra are contained in $\Sigma(f)$. -/
theorem exists_trigPoly_tendsto_of_mem_AP (f : almostPeriodicSubalgebra) :
    ∃ p : ℕ → TrigPoly,
      (∀ n : ℕ, BesicovitchSpace.bohrSpectrum (trigPolyToBesicovitch (p n)) ⊆
        BesicovitchSpace.bohrSpectrum (apToBesicovitch f)) ∧
      TendstoUniformly (fun n (x : ℝ) ↦ p n x) (f : ℝ → ℂ) atTop := by
  have hseq : ∀ n : ℕ, ∃ a_n : ℝ →₀ ℂ,
      BesicovitchSpace.bohrSpectrum (trigPolyToBesicovitch (TrigPoly.ofFinsupp a_n)) ⊆
        bohrSpectrumL2 (ContinuousMap.toLp 2 bohrMeasure ℂ (apBohrEquiv f)) ∧
      ∀ xi : BohrReal,
        ‖(∑ lam ∈ a_n.support, a_n lam * bohrCharCts lam xi) - apBohrEquiv f xi‖ <
          1 / ((n : ℝ) + 1) := fun n ↦
    exists_trigPoly_approx_bohrCts (apBohrEquiv f) (by positivity)
  choose a ha_spec ha_unif using hseq
  refine ⟨fun n ↦ TrigPoly.ofFinsupp (a n), fun n ↦ ?_, ?_⟩
  · rw [bohrSpectrum_eq_bohrSpectrumL2 (apToBesicovitch f), besicovitchToL2Bohr_apToBesicovitch]
    exact ha_spec n
  · rw [Metric.tendstoUniformly_iff]
    intro eps heps
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have h1 : 1 / ((n : ℝ) + 1) < eps := by
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgt : 1 / eps < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      rw [div_lt_iff₀ hpos_n, mul_comm, ← div_lt_iff₀ heps]; exact hgt
    have heval : TrigPoly.ofFinsupp (a n) x =
        ∑ lam ∈ (a n).support, (a n) lam * bohrCharCts lam (realToBohr x) := by
      rw [TrigPoly.ofFinsupp_apply, trigPolyOfFinsupp_def]
      exact Finset.sum_congr rfl fun lam _ ↦ by rw [bohrCharCts_apply, bohrChar_realToBohr]
    rw [dist_comm, dist_eq_norm, heval]
    have hfval : (f : ℝ → ℂ) x = apBohrEquiv f (realToBohr x) :=
      (apBohrEquiv_apply_realToBohr f x).symm
    rw [hfval]
    exact lt_trans (ha_unif n (realToBohr x)) h1

/-- Uniform trigonometric polynomial approximation for a bounded continuous function
$f \in (\mathbb{R} \toᵇ \mathbb{C})$ belonging to `almostPeriodicSubalgebra`, preserving Bohr
spectral containment. -/
theorem exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra {f : ℝ →ᵇ ℂ}
    (hf : f ∈ almostPeriodicSubalgebra) :
    ∃ p : ℕ → TrigPoly,
      (∀ n : ℕ, BesicovitchSpace.bohrSpectrum (trigPolyToBesicovitch (p n)) ⊆
        BesicovitchSpace.bohrSpectrum (apToBesicovitch (mkAP f hf))) ∧
      TendstoUniformly (fun n (x : ℝ) ↦ p n x) (f : ℝ → ℂ) atTop := by
  simpa [mkAP_coe] using exists_trigPoly_tendsto_of_mem_AP (mkAP f hf)

end Fourier
