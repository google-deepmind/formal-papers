module

public import PaperLib.Probability.CentralLimitTheorem.ProductWeakLaw
public import PaperLib.Probability.GaussianComparison.MatrixSmallBall
public import PaperLib.Statistics.HighDimensional.MEstimator.MoreauGordonBridge

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Empirical Coercivity and Norm Boundedness for High-Dimensional M-Estimators

Proves unconditional norm-boundedness and zero-norm convergence (for Dirac noise components) of
ridge-regularized empirical M-estimators under Gaussian design `G ~ stdGaussianMatrix n (p n)`
(`p n / n → γ ∈ (0, 1)`) and additive noise `ε_i = δ_i + σ_n z_i` (`σ_n → 0`), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`measurePreserving_cgmtNoiseProd`, `measureReal_stdGaussianMatrix_submatrix_ellOne_le`,
`dirac_mEstimator_norm_tendsto_zero`, and `cgmt_mEstimator_norm_bounded`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Noise coupling and submatrix comparison -/

section CouplingAndSubmatrix

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Measure-preserving coupling from independent coordinate product vectors `(δ, z)` to the
additive noise vector `ε_i = δ_i + σ z_i` in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_cgmtNoiseProd
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    (σ : ℝ) (n : ℕ) :
    MeasurePreserving
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ WithLp.toLp 2 fun i : Fin n ↦ x.1 i + σ * x.2 i)
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (Measure.pi fun _ : Fin n ↦ F_smooth))
      ((Measure.pi fun _ : Fin n ↦
        (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)).map
        (WithLp.equiv 2 (Fin n → ℝ)).symm) := by
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ F_tilde) (fun _ ↦ F_smooth)).symm
  have hm : Measurable (fun q : ℝ × ℝ ↦ q.1 + σ * q.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hg : MeasurePreserving (fun z : Fin n → ℝ × ℝ ↦ fun i ↦ (z i).1 + σ * (z i).2)
      (Measure.pi fun _ : Fin n ↦ F_tilde.prod F_smooth)
      (Measure.pi fun _ : Fin n ↦ (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)) :=
    ⟨Measurable.of_eval fun i ↦ hm.comp (measurable_pi_apply i),
      Measure.pi_map_pi (μ := fun _ : Fin n ↦ F_tilde.prod F_smooth) (fun _ ↦ hm.aemeasurable)⟩
  exact (MeasurePreserving.mk (WithLp.measurable_toLp 2 (Fin n → ℝ)) rfl).comp (hg.comp he)

private lemma continuous_matrix_entry {m p : ℕ} (j : Fin m) (l : Fin p) :
    Continuous (fun G : Matrix (Fin m) (Fin p) ℝ ↦ G j l) :=
  (continuous_apply l).comp (continuous_apply j : Continuous fun G : Fin m → Fin p → ℝ ↦ G j)

private lemma measurableSet_ellOne_smallBall_ec (m p : ℕ) (c : ℝ) :
    MeasurableSet {G : Matrix (Fin m) (Fin p) ℝ |
      ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) j| < c} := by
  rw [show {G : Matrix (Fin m) (Fin p) ℝ |
      ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) j| < c} =
      ⋃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        {G : Matrix (Fin m) (Fin p) ℝ |
          (m : ℝ)⁻¹ * ∑ j : Fin m, |∑ l : Fin p, G j l * h l| < c} by
    ext G; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  exact (isOpen_biUnion fun h _ ↦ isOpen_lt (continuous_const.mul (continuous_finset_sum_real
    Finset.univ fun j _ ↦ (continuous_finset_sum_real Finset.univ fun l _ ↦
      (continuous_matrix_entry j l).mul continuous_const).abs)) continuous_const).measurableSet

/-- Monotonicity of uniform `ℓ₁` small-ball probabilities under row submatrix selection
`ι : Fin m ↪ Fin n` and column-dimension increase `p ≤ k'`. -/
theorem measureReal_stdGaussianMatrix_submatrix_ellOne_le
    {m n p k' : ℕ} (ι : Fin m ↪ Fin n) (hpk : p ≤ k') (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ∃ h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
            (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h) (ι j)| < c} ≤
      (TauCeti.Probability.stdGaussianMatrix m k').real
        {G' : Matrix (Fin m) (Fin k') ℝ |
          ∃ h' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k')) 1,
            (m : ℝ)⁻¹ * ∑ j : Fin m, |(G'.toEuclideanLin h') j| < c} := by
  classical
  rw [measureReal_stdGaussianMatrix_submatrix_ellOne_eq ι c]
  let R : Matrix (Fin k') (Fin p) ℝ := Matrix.of fun a b ↦ if a = Fin.castLE hpk b then 1 else 0
  have hR : Rᵀ * R = 1 := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, R, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      (Fin.castLE_injective hpk).eq_iff]
  have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m) hR
  rw [← hmp.measureReal_preimage (measurableSet_ellOne_smallBall_ec m p c).nullMeasurableSet]
  refine measureReal_mono fun G' ⟨h, hh, hc⟩ ↦ ⟨R.toEuclideanLin h, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right] at hh ⊢
    have hsq : ‖R.toEuclideanLin h‖ ^ 2 = ‖h‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      let J := Finset.univ.map (Fin.castLEEmb hpk)
      have hcompl : ∑ a ∈ Jᶜ, ((R.toEuclideanLin h) a) ^ 2 = 0 := Finset.sum_eq_zero fun a ha ↦ by
        have hne : ∀ b : Fin p, a ≠ Fin.castLE hpk b := fun b hb ↦
          (Finset.mem_compl.mp ha) (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, R, hne]
      rw [← Finset.sum_add_sum_compl J, hcompl, add_zero, Finset.sum_map]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, R, (Fin.castLE_injective hpk).eq_iff]
    exact (sq_eq_one_iff.mp (by rw [hsq, hh, one_pow])).resolve_right
      (by linarith only [norm_nonneg (R.toEuclideanLin h)])
  · simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hc

end CouplingAndSubmatrix

/-! ### 2. Convexity, measurability, and deterministic coercivity helpers -/

section DeterministicHelpers

private lemma normLoss_one_eq {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0) : normLoss ρ₀ 1 = ρ₀ := by
  ext x; simp [normLoss_def, hρ0]

private lemma sum_abs_le_sqrt_card_mul_norm_ec {d : ℕ} (s : Finset (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ∑ i ∈ s, |u i| ≤ √(s.card : ℝ) * ‖u‖ := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if i ∈ s then (1 : ℝ) else 0
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ |u i|
  have ha : ‖a‖ = √(s.card : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg a)]; congr 1
    simp [a, EuclideanSpace.norm_sq_eq, apply_ite (fun t : ℝ ↦ t ^ 2)]
  have hb : ‖b‖ = ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg b) (norm_nonneg u)).mp (by simp [b, EuclideanSpace.norm_sq_eq])
  have hin : ∑ i ∈ s, |u i| = ⟪a, b⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, a, b,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  exact hin.le.trans ((le_abs_self _).trans ((abs_real_inner_le_norm a b).trans_eq
    (by rw [ha, hb])))

private lemma sum_abs_image_ge_of_sphere_ellOne {n m p : ℕ} (hm : 1 ≤ m) {c₀ R : ℝ} (hR : 0 < R)
    (ι : Fin m ↪ Fin n) {G : Matrix (Fin n) (Fin p) ℝ}
    (hG : ∀ h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      c₀ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h₀) (ι j)|)
    {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = R) :
    c₀ * (m : ℝ) * R ≤ ∑ j : Fin m, |(G.toEuclideanLin h) (ι j)| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsc := hG (R⁻¹ • h) (by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hh, inv_mul_cancel₀ hR.ne'])
  simp_rw [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hR.le), ← Finset.mul_sum] at hsc
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hm_pos.le) hR.le
  rw [← mul_assoc (m : ℝ), mul_inv_cancel₀ hm_pos.ne', one_mul, ← mul_assoc R R⁻¹,
    mul_inv_cancel₀ hR.ne', one_mul] at h1; linarith only [h1]

private lemma convexOn_mEstimatorObj {ρ₀ : ℝ → ℝ} {n p : ℕ} {μ : ℝ} (hconv : ConvexOn ℝ univ ρ₀)
    (hμ : 0 ≤ μ) (ε : EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin n) (Fin p) ℝ) :
    ConvexOn ℝ univ (fun h : EuclideanSpace ℝ (Fin p) ↦
      shiftedEmpiricalLoss ρ₀ ε (G.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2) := by
  have h1 : ConvexOn ℝ univ (fun h ↦ shiftedEmpiricalLoss ρ₀ ε (G.toEuclideanLin h)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simpa only [map_add, map_smul] using
        (convexOn_shiftedEmpiricalLoss hconv ε).2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hsq : ConvexOn ℝ univ (fun h : EuclideanSpace ℝ (Fin p) ↦ ‖h‖ ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
        (by simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)
      simp only [smul_eq_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
        nlinarith only [show a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) by
          rw [hab, one_mul], mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))])⟩
  exact h1.add (hsq.smul (div_nonneg hμ zero_le_two))

private lemma norm_le_of_convexOn_pos_sphere {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_conv : ConvexOn ℝ univ f) (hf0 : f 0 = 0)
    {r : ℝ} (hr : 0 < r) (hf_pos : ∀ h : EuclideanSpace ℝ (Fin p), ‖h‖ = r → 0 < f h)
    {hHat : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn f univ hHat) : ‖hHat‖ ≤ r := by
  by_contra! hgt
  have hhat_pos : 0 < ‖hHat‖ := hr.trans hgt; let t := r / ‖hHat‖
  have ht0 : 0 ≤ t := div_nonneg hr.le hhat_pos.le
  have hbd_pos := hf_pos (t • hHat)
    (by simp only [norm_smul, Real.norm_of_nonneg ht0, t]; exact div_mul_cancel₀ r hhat_pos.ne')
  have hconv_ineq := hf_conv.2 (mem_univ (0 : EuclideanSpace ℝ (Fin p))) (mem_univ hHat)
    (sub_nonneg.mpr ((div_lt_one hhat_pos).mpr hgt).le) ht0 (sub_add_cancel 1 t)
  rw [smul_zero, zero_add, hf0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv_ineq
  linarith only [hbd_pos, hconv_ineq, mul_nonpos_of_nonneg_of_nonpos ht0
    (by simpa [hf0] using hmin (mem_univ (0 : EuclideanSpace ℝ (Fin p))) : f hHat ≤ 0)]

private lemma measurableSet_isMinOn_mEstimatorObj {ρ₀ : ℝ → ℝ} {n p : ℕ} {μ : ℝ}
    (hLip : LipschitzWith 1 ρ₀)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmeas : Measurable hHat) :
    MeasurableSet {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) | IsMinOn
      (fun h : EuclideanSpace ℝ (Fin p) ↦
        shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2) univ (hHat q)} := by
  let f : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → ℝ := fun q h ↦
    shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2
  have hf_cont : Continuous (Function.uncurry f) := by
    let X := (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin p)
    have hlin : ∀ i : Fin n, Continuous (fun x : X ↦ (x.1.1.toEuclideanLin x.2) i) := fun i ↦ by
      rw [show (fun x : X ↦ (x.1.1.toEuclideanLin x.2) i) = fun x ↦ ∑ j : Fin p, x.1.1 i j * x.2 j
        by ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
      exact continuous_finset_sum_real Finset.univ fun j _ ↦
        ((continuous_matrix_entry i j).comp (continuous_fst.comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp continuous_snd)
    have hε : ∀ i : Fin n, Continuous (fun x : X ↦ x.1.2 i) := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp (continuous_snd.comp continuous_fst)
    have hloss : Continuous (fun x : X ↦
        shiftedEmpiricalLoss ρ₀ x.1.2 (x.1.1.toEuclideanLin x.2)) := by
      rw [show (fun x : X ↦ shiftedEmpiricalLoss ρ₀ x.1.2 (x.1.1.toEuclideanLin x.2)) =
          fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (ρ₀ (x.1.2 i - (x.1.1.toEuclideanLin x.2) i) -
            ρ₀ (x.1.2 i)) by ext x; simp [shiftedEmpiricalLoss_def]]
      exact continuous_const.mul (continuous_finset_sum_real Finset.univ fun i _ ↦
        (hLip.continuous.comp ((hε i).sub (hlin i))).sub (hLip.continuous.comp (hε i)))
    exact hloss.add (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))
  let d := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin p))
  rw [show {q | IsMinOn (f q) univ (hHat q)} = ⋂ k : ℕ, {q | f q (hHat q) ≤ f q (d k)} by
    ext q; simp only [mem_ofPred_eq, mem_iInter, isMinOn_univ_iff]
    refine ⟨fun hmin k ↦ hmin (d k), fun hdense h ↦ ?_⟩
    have hcl := (isClosed_le continuous_const
      (hf_cont.comp (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
      (by rintro _ ⟨k, rfl⟩; exact hdense k : range d ⊆ _)
    rw [(TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin p))).closure_range] at hcl
    exact hcl (mem_univ h)]
  exact MeasurableSet.iInter fun k ↦ measurableSet_le
    (hf_cont.measurable.comp (measurable_id.prodMk hmeas))
    (hf_cont.measurable.comp (measurable_id.prodMk measurable_const))

private lemma shiftedEmpiricalLoss_zero_lower_of_good_matrix {n p : ℕ} (hn : 1 ≤ n)
    {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0) (hconv : ConvexOn ℝ univ ρ₀) (hmin : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r) {G : Matrix (Fin n) (Fin p) ℝ}
    (hG_ell1 : ∀ h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      c₀ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(G.toEuclideanLin h₀) i|)
    (hG_op : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ))
    {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = r) :
    (c₀ ^ 2 / 36) * min (ρ₀ (c₀ * r / 2)) (ρ₀ (-(c₀ * r / 2))) ≤
      shiftedEmpiricalLoss ρ₀ 0 (G.toEuclideanLin h) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let u := G.toEuclideanLin h; let t₁ := c₀ * r / 2; have ht₁ : 0 < t₁ := by positivity
  let S₁ := Finset.univ.filter fun i : Fin n ↦ t₁ < |u i|
  have hell1 := sum_abs_image_ge_of_sphere_ellOne hn hr (Function.Embedding.refl (Fin n)) hG_ell1 hh
  simp only [Function.Embedding.refl_apply] at hell1
  have hell2 : ‖u‖ ^ 2 ≤ 9 * r ^ 2 * (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg u) ((G.toEuclideanLin.toContinuousLinearMap.le_opNorm
      h).trans (mul_le_mul_of_nonneg_right hG_op (norm_nonneg h))) 2
    rw [hh, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at hsq; linarith only [hsq]
  have hSc_sum : ∑ i ∈ S₁ᶜ, |u i| ≤ t₁ * (n : ℝ) := by
    refine (Finset.sum_le_sum fun i hi ↦ by simpa [S₁] using hi :
      ∑ i ∈ S₁ᶜ, |u i| ≤ ∑ _ ∈ S₁ᶜ, t₁).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (S₁ᶜ.card_le_univ).trans_eq (Fintype.card_fin n)) ht₁.le
  have hS_sum : t₁ * (n : ℝ) ≤ ∑ i ∈ S₁, |u i| := by
    linarith only [hell1, hSc_sum, (Finset.sum_add_sum_compl S₁ (fun i ↦ |u i|)).symm,
      show c₀ * (n : ℝ) * r - t₁ * (n : ℝ) = t₁ * (n : ℝ) by dsimp [t₁]; ring]
  have hsq_rhs : (∑ i ∈ S₁, |u i|) ^ 2 ≤ (S₁.card : ℝ) * ‖u‖ ^ 2 :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (sum_abs_le_sqrt_card_mul_norm_ec S₁ u) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
  have hcard : (c₀ ^ 2 / 36) * (n : ℝ) ≤ (S₁.card : ℝ) := le_of_mul_le_mul_right (by
    linarith only [pow_le_pow_left₀ (by positivity) hS_sum 2, hsq_rhs,
      show (t₁ * (n : ℝ)) ^ 2 = (c₀ ^ 2 * r ^ 2 / 4) * (n : ℝ) ^ 2 by dsimp [t₁]; ring,
      show ((c₀ ^ 2 / 36) * (n : ℝ)) * (9 * r ^ 2 * (n : ℝ)) =
        (c₀ ^ 2 * r ^ 2 / 4) * (n : ℝ) ^ 2 by ring,
      mul_le_mul_of_nonneg_left hell2 (Nat.cast_nonneg S₁.card)] :
    ((c₀ ^ 2 / 36) * (n : ℝ)) * (9 * r ^ 2 * (n : ℝ)) ≤ (S₁.card : ℝ) * (9 * r ^ 2 * (n : ℝ)))
    (by positivity)
  let m₀ := min (ρ₀ t₁) (ρ₀ (-t₁))
  have hρ_nn : ∀ x : ℝ, 0 ≤ ρ₀ x := fun x ↦ if hx : x = 0 then by rw [hx, hρ0] else (hmin x hx).le
  have hsum_ge : (S₁.card : ℝ) * m₀ ≤ ∑ i : Fin n, ρ₀ (-u i) :=
    (by simp : (S₁.card : ℝ) * m₀ = ∑ _ ∈ S₁, m₀).trans_le ((Finset.sum_le_sum fun i hi ↦ by
      simpa [m₀, normLoss_one_eq hρ0] using monotone_away_zero_normLoss (L := 1) one_pos hconv
        (fun x hx ↦ by rw [hρ0]; exact hmin x hx) ht₁
        (by rw [abs_neg]; exact (Finset.mem_filter.mp hi).2.le)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hρ_nn (-u i)))
  have hstep2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcard
    (le_min (hρ_nn t₁) (hρ_nn (-t₁)))).trans hsum_ge) (inv_nonneg.mpr hn_pos.le)
  rw [show shiftedEmpiricalLoss ρ₀ 0 u = (n : ℝ)⁻¹ * ∑ i : Fin n, ρ₀ (-u i) by
    simp [shiftedEmpiricalLoss_def, hρ0]]
  linarith only [hstep2, show (n : ℝ)⁻¹ * (((c₀ ^ 2 / 36) * (n : ℝ)) * m₀) =
    (c₀ ^ 2 / 36) * m₀ by field_simp [hn_pos.ne']]

private lemma shiftedEmpiricalLoss_lower_of_good_submatrix {n m p : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0) (hLip : LipschitzWith 1 ρ₀) {r₀ c₀ η M R σ : ℝ} (hr₀ : 0 < r₀)
    (hcoerc : ∀ x : ℝ, r₀ * (|x| - 1) ≤ ρ₀ x) (hc₀ : 0 < c₀) (hη : 0 ≤ η) (hR : 0 < R)
    (hm_div : (1 - 3 * η) / 2 ≤ (m : ℝ) / (n : ℝ))
    (h3sqrt : 3 * √(4 * η) ≤ r₀ * c₀ * (1 - 3 * η) / 4)
    (hR_eq : (r₀ * c₀ * (1 - 3 * η) / 4) * R = (r₀ * (M + 2) + (M + 1)) + 1)
    (ι : Fin m ↪ Fin n) (δ z : Fin n → ℝ) (hgood : ∀ j : Fin m, |δ (ι j)| ≤ M ∧ |σ * z (ι j)| ≤ 1)
    (hcard_bad : (((Finset.univ.map ι)ᶜ).card : ℝ) ≤ 4 * η * (n : ℝ)) {G : Matrix (Fin n) (Fin p) ℝ}
    (hG_op : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ))
    (hG_ell1 : ∀ h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      c₀ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h₀) (ι j)|)
    {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = R) :
    1 ≤ shiftedEmpiricalLoss ρ₀ (WithLp.toLp 2 fun i ↦ δ i + σ * z i) (G.toEuclideanLin h) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ε : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ δ i + σ * z i
  let u := G.toEuclideanLin h; let J := Finset.univ.map ι; let C_M := r₀ * (M + 2) + (M + 1)
  have hJ_term : ∀ j : Fin m,
      r₀ * |u (ι j)| - C_M ≤ ρ₀ (ε (ι j) - u (ι j)) - ρ₀ (ε (ι j)) := fun j ↦ by
    have hεj : |ε (ι j)| ≤ M + 1 := by
      simpa [ε] using (abs_add_le _ _).trans (add_le_add (hgood j).1 (hgood j).2)
    have h1 := hLip.dist_le_mul (ε (ι j)) 0
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hρ0, sub_zero] at h1
    have htri : |u (ι j)| - |ε (ι j)| ≤ |ε (ι j) - u (ι j)| := by
      have := abs_sub_abs_le_abs_sub (u (ι j)) (ε (ι j)); rwa [abs_sub_comm] at this
    have hρ_diff := (mul_le_mul_of_nonneg_left (by linarith only [htri, hεj] :
      |u (ι j)| - (M + 2) ≤ |ε (ι j) - u (ι j)| - 1) hr₀.le).trans (hcoerc _)
    dsimp [C_M]; linarith only [hρ_diff, (le_abs_self _).trans (h1.trans hεj)]
  have hJ_sum_n : r₀ * c₀ * (m : ℝ) * R - (n : ℝ) * C_M ≤
      ∑ i ∈ J, (ρ₀ (ε i - u i) - ρ₀ (ε i)) := by
    rw [Finset.sum_map, Finset.sum_sub_distrib]
    have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hJ_term j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum1
    have hC_nn : 0 ≤ C_M := by
      have hM : 0 ≤ M := (abs_nonneg _).trans (hgood ⟨0, hm⟩).1; dsimp [C_M]; positivity
    linarith only [hsum1, mul_le_mul_of_nonneg_left
      (sum_abs_image_ge_of_sphere_ellOne hm hR ι hG_ell1 hh) hr₀.le, mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by simpa [J] using J.card_le_univ : m ≤ n) : (m : ℝ) ≤ n) hC_nn]
  have hJc_bd : ∑ i ∈ Jᶜ, |u i| ≤ 3 * √(4 * η) * (n : ℝ) * R := by
    have hnorm_u := (G.toEuclideanLin.toContinuousLinearMap.le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hG_op (norm_nonneg h)); rw [hh] at hnorm_u
    calc ∑ i ∈ Jᶜ, |u i| ≤ √((Jᶜ).card : ℝ) * ‖u‖ := sum_abs_le_sqrt_card_mul_norm_ec Jᶜ u
      _ ≤ (√(4 * η) * √(n : ℝ)) * (3 * √(n : ℝ) * R) := mul_le_mul
          ((Real.sqrt_le_sqrt hcard_bad).trans_eq (Real.sqrt_mul (by positivity) (n : ℝ)))
          hnorm_u (norm_nonneg u) (by positivity)
      _ = 3 * √(4 * η) * (n : ℝ) * R := by
          rw [show (√(4 * η) * √(n : ℝ)) * (3 * √(n : ℝ) * R) =
            3 * √(4 * η) * (√(n : ℝ) * √(n : ℝ)) * R by ring, Real.mul_self_sqrt hn_pos.le]
  have hJc_sum : -(3 * √(4 * η) * (n : ℝ) * R) ≤ ∑ i ∈ Jᶜ, (ρ₀ (ε i - u i) - ρ₀ (ε i)) := by
    have h1 : ∑ i ∈ Jᶜ, -|u i| ≤ ∑ i ∈ Jᶜ, (ρ₀ (ε i - u i) - ρ₀ (ε i)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have h := hLip.dist_le_mul (ε i - u i) (ε i)
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_cancel_left, abs_neg] at h
        linarith only [(abs_le.mp h).1]
    rw [Finset.sum_neg_distrib] at h1; linarith only [h1, hJc_bd]
  have hdiv := mul_le_mul_of_nonneg_left (by
    linarith only [(Finset.sum_add_sum_compl J (fun i ↦ ρ₀ (ε i - u i) - ρ₀ (ε i))).symm,
      hJ_sum_n, hJc_sum] : r₀ * c₀ * (m : ℝ) * R - 3 * √(4 * η) * (n : ℝ) * R - (n : ℝ) * C_M ≤
      ∑ i : Fin n, (ρ₀ (ε i - u i) - ρ₀ (ε i))) (inv_nonneg.mpr hn_pos.le)
  have hlhs : (n : ℝ)⁻¹ * (r₀ * c₀ * (m : ℝ) * R - 3 * √(4 * η) * (n : ℝ) * R - (n : ℝ) * C_M) =
      r₀ * c₀ * ((m : ℝ) / (n : ℝ)) * R - 3 * √(4 * η) * R - C_M := by field_simp [hn_pos.ne']
  have hslope := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm_div (by positivity : 0 ≤ r₀ * c₀)) hR.le
  rw [shiftedEmpiricalLoss_def]; dsimp [C_M] at hdiv hlhs
  linarith only [hdiv, hlhs, hslope, mul_le_mul_of_nonneg_right h3sqrt hR.le,
    show r₀ * c₀ * ((1 - 3 * η) / 2) * R = 2 * ((r₀ * c₀ * (1 - 3 * η) / 4) * R) by ring, hR_eq]

end DeterministicHelpers

/-! ### 3. Asymptotic norm theorems for M-estimators -/

section Asymptotics

private lemma measure_pi_dirac_zero_compl {n : ℕ} :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) {δ : Fin n → ℝ | δ ≠ 0} = 0 := by
  have hsub : {δ : Fin n → ℝ | δ ≠ 0} ⊆ ⋃ i : Fin n, {δ : Fin n → ℝ | δ i ≠ 0} := fun δ hδ ↦ by
    by_contra hnot; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    exact hδ (funext hnot)
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have heval := measurePreserving_eval (fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) i
  rw [show {δ : Fin n → ℝ | δ i ≠ 0} = Function.eval i ⁻¹' ({(0 : ℝ)} : Set ℝ)ᶜ by ext δ; simp,
    heval.measure_preimage (measurableSet_singleton (0 : ℝ)).compl.nullMeasurableSet]; simp

private lemma isProbabilityMeasure_cgmtLaw
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    (σ : ℝ) (n : ℕ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ (F_tilde.prod F_smooth).map
      (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm) := by
  have h1 : ∀ _ : Fin n, IsProbabilityMeasure ((F_tilde.prod F_smooth).map
      (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)) := fun _ ↦ (Measure.isProbabilityMeasure_map_iff
    (continuous_fst.add (continuous_const.mul continuous_snd)).measurable.aemeasurable).mpr
    inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable).mpr inferInstance

private lemma measurable_card_filter_ec {α : Type*} [MeasurableSpace α] {n : ℕ}
    (P : α → Fin n → Prop) [∀ x i, Decidable (P x i)]
    (hP : ∀ i : Fin n, MeasurableSet {x : α | P x i}) :
    Measurable (fun x : α ↦ ((Finset.univ.filter fun i : Fin n ↦ P x i).card : ℝ)) := by
  rw [show (fun x : α ↦ ((Finset.univ.filter fun i : Fin n ↦ P x i).card : ℝ)) =
      fun x ↦ ∑ i : Fin n, if P x i then (1 : ℝ) else 0 by ext x; simp [Finset.sum_boole]]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hP i) measurable_const measurable_const

private lemma measureReal_le_inter_of_ae_meas {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {A E : Set α}
    (hE_meas : MeasurableSet E) (hE_ae : ∀ᵐ x ∂μ, x ∈ E) : μ.real A ≤ μ.real (A ∩ E) := by
  have hdiff : μ (A \ E) = 0 := measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hE_ae)
  have heq : μ A = μ (A ∩ E) := by rw [← measure_inter_add_sdiff A hE_meas, hdiff, add_zero]
  simp only [Measure.real, heq, le_rfl]

private lemma dirac_mEstimator_pointwise_le {n p : ℕ} (hn : 1 ≤ n) {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0)
    (hLip : LipschitzWith 1 ρ₀) (hconv : ConvexOn ℝ univ ρ₀) (hmin : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    {c₀ r μ : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r) (hμ : 0 ≤ μ) {G : Matrix (Fin n) (Fin p) ℝ}
    {ε : EuclideanSpace ℝ (Fin n)} (hG_ell1 : ∀ h₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      c₀ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(G.toEuclideanLin h₀) i|)
    (hG_op : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * √(n : ℝ))
    (hε : ((Finset.univ.filter fun i : Fin n ↦
        (c₀ ^ 2 / 36 * min (ρ₀ (c₀ * r / 2)) (ρ₀ (-(c₀ * r / 2)))) / 8 < |ε i|).card : ℝ) <
      ((c₀ ^ 2 / 36 * min (ρ₀ (c₀ * r / 2)) (ρ₀ (-(c₀ * r / 2)))) / (24 * r)) ^ 2 * (n : ℝ))
    {hHat : EuclideanSpace ℝ (Fin p)} (hopt : IsMinOn (fun h : EuclideanSpace ℝ (Fin p) ↦
      shiftedEmpiricalLoss ρ₀ ε (G.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2) univ hHat) :
    ‖hHat‖ ≤ r := by
  let t₁ := c₀ * r / 2; have ht₁ : 0 < t₁ := by positivity
  let gap₀ := c₀ ^ 2 / 36 * min (ρ₀ t₁) (ρ₀ (-t₁))
  have hgap₀ : 0 < gap₀ :=
    mul_pos (by positivity) (lt_min (hmin t₁ ht₁.ne') (hmin (-t₁) (neg_ne_zero.mpr ht₁.ne')))
  have hpos_sphere : ∀ h : EuclideanSpace ℝ (Fin p), ‖h‖ = r →
      0 < shiftedEmpiricalLoss ρ₀ ε (G.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2 := fun h hh ↦ by
    have h0 : gap₀ ≤ shiftedEmpiricalLoss ρ₀ 0 (G.toEuclideanLin h) :=
      shiftedEmpiricalLoss_zero_lower_of_good_matrix hn hρ0 hconv hmin hc₀ hr hG_ell1 hG_op hh
    have hpert :=
      shiftedEmpiricalLoss_perturbation_le hn hLip (by positivity : 0 < gap₀ / 8) G h ε 0
    simp only [PiLp.zero_apply, sub_zero] at hpert
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h3' := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt ((div_le_iff₀ hn_pos).mpr hε.le)).trans_eq (Real.sqrt_sq (by positivity)))
      zero_le_two) ((div_le_iff₀ hsqrt_pos).mpr hG_op)
      (div_nonneg (norm_nonneg _) hsqrt_pos.le) (by positivity)) (norm_nonneg h)
    rw [hh] at h3'
    have h4' : 2 * √(((Finset.univ.filter fun i : Fin n ↦ gap₀ / 8 < |ε i|).card : ℝ) /
        (n : ℝ)) * (‖G.toEuclideanLin.toContinuousLinearMap‖ / √(n : ℝ)) * ‖h‖ ≤ gap₀ / 4 := by
      rw [hh]
      linarith only [h3', show 2 * (gap₀ / (24 * r)) * 3 * r = gap₀ / 4 by
        field_simp [hr.ne']; ring]
    have hpert_le : |shiftedEmpiricalLoss ρ₀ ε (G.toEuclideanLin h) -
        shiftedEmpiricalLoss ρ₀ 0 (G.toEuclideanLin h)| ≤ gap₀ / 2 := by
      linarith only [hpert, h4', show 2 * (gap₀ / 8) = gap₀ / 4 by ring]
    linarith only [h0, (abs_le.mp hpert_le).1,
      mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg ‖h‖), hgap₀]
  exact norm_le_of_convexOn_pos_sphere (convexOn_mEstimatorObj hconv hμ ε G)
    (by simp) hr hpos_sphere hopt

/-- When `F_tilde = Measure.dirac 0` and `σ n → 0`, any measurable sequence of regularized
empirical M-estimators satisfies `‖hHat n‖ →^p 0`. -/
theorem dirac_mEstimator_norm_tendsto_zero
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {μ σ : ℕ → ℝ} (hμ0 : ∀ n : ℕ, 0 ≤ μ n) (hσ : Tendsto σ atTop (𝓝 0))
    {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0) (hLip : LipschitzWith 1 ρ₀)
    (hconv : ConvexOn ℝ univ ρ₀) (hmin : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    (F_smooth : Measure ℝ) [IsProbabilityMeasure F_smooth]
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n : ℕ in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        ((Measure.pi fun _ : Fin n ↦ ((Measure.dirac (0 : ℝ)).prod F_smooth).map
          (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm)),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ n / 2) * ‖h‖ ^ 2) univ (hHat n q))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        ((Measure.pi fun _ : Fin n ↦ ((Measure.dirac (0 : ℝ)).prod F_smooth).map
          (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm)).real
        {q | r < ‖hHat n q‖}) atTop (𝓝 0) := by
  let θ := (1 + γ) / 2
  have hmp : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (p n : ℝ) ≤ θ * (n : ℝ) := by
    filter_upwards [Ici_mem_atTop 1, hp.eventually (ge_mem_nhds
      (by dsimp [θ]; linarith only [hγ1] : γ < θ))] with n hn hpn
    exact ⟨hn, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hpn⟩
  obtain ⟨c₀, hc₀, hgordon⟩ := gordon_ellOne_smallBall_tendsto (by dsimp [θ]; linarith only [hγ0])
    (by dsimp [θ]; linarith only [hγ1]) (m := id) (p := p) tendsto_id hmp
  dsimp only [id] at hgordon; have hop := opNorm_stdGaussianMatrix_gt_three_tendsto hγ1 hp
  let t₁ := c₀ * r / 2; have ht₁ : 0 < t₁ := by positivity
  let gap₀ := c₀ ^ 2 / 36 * min (ρ₀ t₁) (ρ₀ (-t₁))
  have hgap₀ : 0 < gap₀ :=
    mul_pos (by positivity) (lt_min (hmin t₁ ht₁.ne') (hmin (-t₁) (neg_ne_zero.mpr ht₁.ne')))
  let η_noise := gap₀ / 8; let δ_frac := (gap₀ / (24 * r)) ^ 2
  have hnoise_z := measureReal_pi_count_mul_abs_gt_ge_tendsto F_smooth hσ
    (by positivity : 0 < η_noise) (by positivity : 0 < δ_frac)
  let με (n : ℕ) := (Measure.pi fun _ : Fin n ↦ ((Measure.dirac (0 : ℝ)).prod F_smooth).map
    (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm
  let B_ell1 (n : ℕ) := {G : Matrix (Fin n) (Fin (p n)) ℝ | ∃ h ∈ Metric.sphere
    (0 : EuclideanSpace ℝ (Fin (p n))) 1, (n : ℝ)⁻¹ * ∑ i : Fin n, |(G.toEuclideanLin h) i| < c₀}
  let B_op (n : ℕ) := {G : Matrix (Fin n) (Fin (p n)) ℝ |
    3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}
  let B_z (n : ℕ) := {z : Fin n → ℝ |
    δ_frac * (n : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ η_noise < |σ n * z i|).card : ℝ)}
  let B_ε (n : ℕ) := {ε : EuclideanSpace ℝ (Fin n) |
    δ_frac * (n : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ η_noise < |ε i|).card : ℝ)}
  have hε_bound : ∀ n : ℕ, (με n).real (B_ε n) ≤
      (Measure.pi fun _ : Fin n ↦ F_smooth).real (B_z n) := fun n ↦ by
    have hBε_meas : MeasurableSet (B_ε n) := measurableSet_le measurable_const
      (measurable_card_filter_ec (fun (ε : EuclideanSpace ℝ (Fin n)) i ↦ η_noise < |ε i|) fun i ↦
        measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable))
    rw [← (measurePreserving_cgmtNoiseProd (Measure.dirac (0 : ℝ)) F_smooth (σ n)
      n).measureReal_preimage hBε_meas.nullMeasurableSet]
    let μδ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Measure.dirac (0 : ℝ)
    let μz : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F_smooth
    have hsub : (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ WithLp.toLp 2 fun i ↦ x.1 i + σ n * x.2 i) ⁻¹'
        (B_ε n) ⊆ {δ : Fin n → ℝ | δ ≠ 0} ×ˢ univ ∪ univ ×ˢ B_z n := fun ⟨δ, z⟩ hmem ↦
      if hδ0 : δ = 0 then Or.inr ⟨mem_univ _, by simpa [B_ε, B_z, hδ0] using hmem⟩
      else Or.inl ⟨hδ0, mem_univ _⟩
    simpa only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul, μδ,
      measure_pi_dirac_zero_compl, ENNReal.toReal_zero, zero_add] using (measureReal_mono
      (μ := μδ.prod μz) hsub).trans (measureReal_union_le (μ := μδ.prod μz)
        ({δ : Fin n → ℝ | δ ≠ 0} ×ˢ univ) (univ ×ˢ B_z n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (hgordon.add hop).add hnoise_z)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1, hopt] with n (hn : 1 ≤ n) hopt_n
  let μG := TauCeti.Probability.stdGaussianMatrix n (p n)
  have : IsProbabilityMeasure (με n) := isProbabilityMeasure_cgmtLaw _ F_smooth (σ n) n
  let E_opt := {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) | IsMinOn
    (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
      shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ n / 2) * ‖h‖ ^ 2) univ (hHat n q)}
  have hstep := measureReal_le_inter_of_ae_meas (μG.prod (με n))
    (measurableSet_isMinOn_mEstimatorObj hLip (hmeas n)) hopt_n (A := {q | r < ‖hHat n q‖})
  have hsub : {q | r < ‖hHat n q‖} ∩ E_opt ⊆
      (B_ell1 n ×ˢ univ ∪ B_op n ×ˢ univ) ∪ (univ ×ˢ B_ε n) := by
    rintro ⟨G, ε⟩ ⟨hgt, h4⟩
    by_cases h1 : G ∈ B_ell1 n; · exact Or.inl (Or.inl ⟨h1, mem_univ _⟩)
    by_cases h2 : G ∈ B_op n; · exact Or.inl (Or.inr ⟨h2, mem_univ _⟩)
    by_cases h3 : ε ∈ B_ε n; · exact Or.inr ⟨mem_univ _, h3⟩
    exact absurd (dirac_mEstimator_pointwise_le hn hρ0 hLip hconv hmin hc₀ hr (hμ0 n)
      (fun h₀ hh₀ ↦ by by_contra! hlt; exact h1 ⟨h₀, hh₀, hlt⟩)
      (by by_contra! hlt; exact h2 hlt) (by by_contra! hge; exact h3 hge) h4)
      (not_le_of_gt hgt)
  have hmono := (hstep.trans (measureReal_mono (μ := μG.prod (με n)) hsub)).trans
    ((measureReal_union_le (μ := μG.prod (με n)) _ _).trans
      (add_le_add (measureReal_union_le (μ := μG.prod (με n)) _ _) le_rfl))
  have hε' := hε_bound n
  simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul] at hmono hε' ⊢
  dsimp only [μG, με] at hmono ⊢; linarith only [hmono, hε']

private lemma cgmt_mEstimator_fiber_le {n m k' : ℕ} (p : ℕ → ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hpk : p n ≤ k') {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0) (hLip : LipschitzWith 1 ρ₀)
    (hconv : ConvexOn ℝ univ ρ₀) {r₀ c₀ η M R μ σ : ℝ} (hμ : 0 ≤ μ) (hr₀ : 0 < r₀)
    (hcoerc : ∀ x : ℝ, r₀ * (|x| - 1) ≤ ρ₀ x) (hc₀ : 0 < c₀) (hη : 0 ≤ η) (hR : 0 < R)
    (hm_le : (m : ℝ) ≤ (1 - 3 * η) * (n : ℝ)) (hm_gt : (1 - 3 * η) * (n : ℝ) - 1 < (m : ℝ))
    (hm_div : (1 - 3 * η) / 2 ≤ (m : ℝ) / (n : ℝ)) (hηn : 1 ≤ η * (n : ℝ))
    (h3sqrt : 3 * √(4 * η) ≤ r₀ * c₀ * (1 - 3 * η) / 4)
    (hR_eq : (r₀ * c₀ * (1 - 3 * η) / 4) * R = (r₀ * (M + 2) + (M + 1)) + 1)
    (μδ μz : Measure (Fin n → ℝ)) [IsProbabilityMeasure μδ] [IsProbabilityMeasure μz]
    (με : Measure (EuclideanSpace ℝ (Fin n)))
    (hmp_ε : MeasurePreserving
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ WithLp.toLp 2 fun i : Fin n ↦ x.1 i + σ * x.2 i)
      (μδ.prod μz) με)
    {hHat : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : Measurable hHat) (hopt : ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      με), IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2) univ (hHat q)) :
    ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod με).real {q | R < ‖hHat q‖} ≤
      μδ.real {δ : Fin n → ℝ |
          ((Finset.univ.filter fun i : Fin n ↦ |δ i| ≤ M).card : ℝ) < (1 - 2 * η) * (n : ℝ)} +
        μz.real {z : Fin n → ℝ |
          η * (n : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ 1 < |σ * z i|).card : ℝ)} +
        (TauCeti.Probability.stdGaussianMatrix n (p n)).real {G : Matrix (Fin n) (Fin (p n)) ℝ |
          3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} +
        (TauCeti.Probability.stdGaussianMatrix m k').real {G' : Matrix (Fin m) (Fin k') ℝ |
          ∃ h' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k')) 1,
            (m : ℝ)⁻¹ * ∑ j : Fin m, |(G'.toEuclideanLin h') j| < c₀} := by
  let μG := TauCeti.Probability.stdGaussianMatrix n (p n)
  let B_δ := {δ : Fin n → ℝ |
    ((Finset.univ.filter fun i : Fin n ↦ |δ i| ≤ M).card : ℝ) < (1 - 2 * η) * (n : ℝ)}
  let B_z := {z : Fin n → ℝ |
    η * (n : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ 1 < |σ * z i|).card : ℝ)}
  let B_op := {G : Matrix (Fin n) (Fin (p n)) ℝ |
    3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}
  let B_gordon := {G' : Matrix (Fin m) (Fin k') ℝ | ∃ h' ∈ Metric.sphere
    (0 : EuclideanSpace ℝ (Fin k')) 1, (m : ℝ)⁻¹ * ∑ j : Fin m, |(G'.toEuclideanLin h') j| < c₀}
  let B_H := {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) | R < ‖hHat q‖}
  let E_opt := {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) | IsMinOn
    (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
      shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ / 2) * ‖h‖ ^ 2) univ (hHat q)}
  have hBH_meas : MeasurableSet B_H :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp hmeas)
  have hEopt_meas : MeasurableSet E_opt := measurableSet_isMinOn_mEstimatorObj hLip hmeas
  have hBH_le_inter := measureReal_le_inter_of_ae_meas (μG.prod με) hEopt_meas hopt (A := B_H)
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ x.1 i + σ * x.2 i
  let T := Prod.map (id : Matrix (Fin n) (Fin (p n)) ℝ → _) Φ
  have hT_mp := (MeasurePreserving.id μG).prod hmp_ε
  have hpre_eq := (hT_mp.measureReal_preimage (hBH_meas.inter hEopt_meas).nullMeasurableSet).symm
  let E_δz := B_δᶜ ×ˢ B_zᶜ; let S := (T ⁻¹' (B_H ∩ E_opt)) ∩ (univ ×ˢ E_δz)
  have hEδz_meas : MeasurableSet E_δz := (measurableSet_lt (measurable_card_filter_ec
    (fun (δ : Fin n → ℝ) i ↦ |δ i| ≤ M) fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
    measurable_const).compl.prod (measurableSet_le measurable_const (measurable_card_filter_ec
      (fun (z : Fin n → ℝ) i ↦ 1 < |σ * z i|) fun i ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_const.mul (measurable_pi_apply i))))).compl
  have hS_meas : MeasurableSet S := ((hBH_meas.inter hEopt_meas).preimage hT_mp.measurable).inter
    (MeasurableSet.univ.prod hEδz_meas)
  have hT_split : (μG.prod (μδ.prod μz)).real (T ⁻¹' (B_H ∩ E_opt)) ≤
      (μG.prod (μδ.prod μz)).real S + μδ.real B_δ + μz.real B_z := by
    have h1 := (measureReal_mono (μ := μG.prod (μδ.prod μz)) (fun x hx ↦
      if hx' : x.2 ∈ E_δz then Or.inl ⟨hx, mem_univ _, hx'⟩ else Or.inr ⟨mem_univ _, hx'⟩ :
      T ⁻¹' (B_H ∩ E_opt) ⊆ S ∪ (univ ×ˢ E_δzᶜ))).trans
      (measureReal_union_le (μ := μG.prod (μδ.prod μz)) S (univ ×ˢ E_δzᶜ))
    have h2 := (measureReal_mono (μ := μδ.prod μz) (fun y hy ↦ by
      by_cases hδ : y.1 ∈ B_δ; · exact Or.inl ⟨hδ, mem_univ _⟩
      · right; refine ⟨mem_univ _, ?_⟩; by_contra hz; exact hy ⟨hδ, hz⟩ :
      E_δzᶜ ⊆ (B_δ ×ˢ univ) ∪ (univ ×ˢ B_z))).trans
      (measureReal_union_le (μ := μδ.prod μz) (B_δ ×ˢ univ) (univ ×ˢ B_z))
    simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul] at h1 h2 ⊢
    linarith only [h1, h2]
  let B_const :=
    μG B_op + ENNReal.ofReal ((TauCeti.Probability.stdGaussianMatrix m k').real B_gordon)
  have hfiber_le : ∀ y : (Fin n → ℝ) × (Fin n → ℝ),
      μG {G : Matrix (Fin n) (Fin (p n)) ℝ | (G, y) ∈ S} ≤ B_const := fun ⟨δ, z⟩ ↦ by
    by_cases hy : (δ, z) ∈ E_δz
    · rcases hy with ⟨hδ_good, hz_good⟩
      let S_δ := Finset.univ.filter fun i : Fin n ↦ |δ i| ≤ M
      let S_z := Finset.univ.filter fun i : Fin n ↦ 1 < |σ * z i|; let I_good := S_δ \ S_z
      have hm_le_I : m ≤ I_good.card := by
        have hsc : (S_δ.card : ℝ) ≤ (I_good.card : ℝ) + (S_z.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card (fun i hi ↦ if hz : i ∈ S_z then
            Finset.mem_union_right _ hz else Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hi, hz⟩) : S_δ ⊆ I_good ∪ S_z)).trans
            (Finset.card_union_le _ _)
        have h1 : (1 - 2 * η) * (n : ℝ) ≤ (S_δ.card : ℝ) := by simpa [B_δ, S_δ] using hδ_good
        have h2 : (S_z.card : ℝ) < η * (n : ℝ) := by simpa [B_z, S_z] using hz_good
        exact_mod_cast (by linarith only [hsc, h1, h2, hm_le] : (m : ℝ) ≤ (I_good.card : ℝ))
      let ι_emb : Fin m ↪ Fin n := ((Fin.castLEEmb hm_le_I).trans
        I_good.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
      let B_ell1_ι : Set (Matrix (Fin n) (Fin (p n)) ℝ) := {G | ∃ h₀ ∈ Metric.sphere
        (0 : EuclideanSpace ℝ (Fin (p n))) 1,
        (m : ℝ)⁻¹ * ∑ j : Fin m, |(G.toEuclideanLin h₀) (ι_emb j)| < c₀}
      have hfiber_sub : {G : Matrix (Fin n) (Fin (p n)) ℝ | (G, (δ, z)) ∈ S} ⊆
          B_op ∪ B_ell1_ι := fun G hG ↦ by
        by_cases h1 : G ∈ B_op; · exact Or.inl h1
        by_cases h2 : G ∈ B_ell1_ι; · exact Or.inr h2
        exfalso
        have hcard_bad : (((Finset.univ.map ι_emb)ᶜ).card : ℝ) ≤ 4 * η * (n : ℝ) := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ,
            Fintype.card_fin, Nat.cast_sub (by simpa using (Finset.univ.map ι_emb).card_le_univ)]
          linarith only [hm_gt, hηn]
        have hgood_ι : ∀ j : Fin m, |δ (ι_emb j)| ≤ M ∧ |σ * z (ι_emb j)| ≤ 1 := fun j ↦ by
          have hj : ι_emb j ∈ I_good := (I_good.equivFin.symm (Fin.castLE hm_le_I j)).property
          rcases Finset.mem_sdiff.mp hj with ⟨h1', h2'⟩
          exact ⟨(Finset.mem_filter.mp h1').2,
            not_lt.mp fun hlt ↦ h2' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩
        have hpos_sphere : ∀ h : EuclideanSpace ℝ (Fin (p n)), ‖h‖ = R →
            0 < shiftedEmpiricalLoss ρ₀ (Φ (δ, z)) (G.toEuclideanLin h) +
              (μ / 2) * ‖h‖ ^ 2 := fun h hh ↦ by
          have hlower := shiftedEmpiricalLoss_lower_of_good_submatrix hn hm hρ0 hLip hr₀ hcoerc
            hc₀ hη hR hm_div h3sqrt hR_eq ι_emb δ z hgood_ι hcard_bad
            (by by_contra! hlt; exact h1 hlt)
            (fun h₀ hh₀ ↦ by by_contra! hlt; exact h2 ⟨h₀, hh₀, hlt⟩) hh
          linarith only [hlower, mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg ‖h‖)]
        rcases hG with ⟨⟨hgt, hopt_G⟩, _⟩
        exact not_le_of_gt hgt (norm_le_of_convexOn_pos_sphere
          (convexOn_mEstimatorObj hconv hμ (Φ (δ, z)) G) (by simp) hR hpos_sphere hopt_G)
      refine ((measure_mono hfiber_sub).trans (measure_union_le B_op B_ell1_ι)).trans
        (add_le_add le_rfl ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μG B_ell1_ι)]
      exact ENNReal.ofReal_le_ofReal
        (measureReal_stdGaussianMatrix_submatrix_ellOne_le ι_emb hpk c₀)
    · rw [show {G : Matrix (Fin n) (Fin (p n)) ℝ | (G, (δ, z)) ∈ S} = ∅ by
        ext G; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, S, mem_inter_iff,
          mem_prod, mem_univ, true_and]; exact fun hmem ↦ hy hmem.2, measure_empty]; exact bot_le
  have hlintegral : (μG.prod (μδ.prod μz)) S ≤ B_const := by
    rw [Measure.prod_apply_symm hS_meas]; exact (lintegral_mono hfiber_le).trans_eq (by simp)
  have hreal_le : (μG.prod (μδ.prod μz)).real S ≤
      μG.real B_op + (TauCeti.Probability.stdGaussianMatrix m k').real B_gordon := by
    have h1 := ENNReal.toReal_mono (by simp [B_const]) hlintegral
    dsimp only [B_const] at h1
    rwa [ENNReal.toReal_add (measure_ne_top μG _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal measureReal_nonneg] at h1
  linarith only [hBH_le_inter, hpre_eq, hT_split, hreal_le]

/-- For arbitrary probability noise components `F_tilde, F_smooth` and `σ n → 0`, any measurable
sequence of regularized empirical M-estimators is bounded in probability:
there exists `R > 0` such that `ℙ(‖hHat n‖ > R) → 0`. -/
theorem cgmt_mEstimator_norm_bounded
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {μ σ : ℕ → ℝ} (hμ0 : ∀ n : ℕ, 0 ≤ μ n) (hσ : Tendsto σ atTop (𝓝 0))
    {ρ₀ : ℝ → ℝ} (hρ0 : ρ₀ 0 = 0) (hLip : LipschitzWith 1 ρ₀)
    (hconv : ConvexOn ℝ univ ρ₀) (hmin : ∀ x : ℝ, x ≠ 0 → 0 < ρ₀ x)
    (F_tilde F_smooth : Measure ℝ) [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth]
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ᶠ n : ℕ in atTop, ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        ((Measure.pi fun _ : Fin n ↦ (F_tilde.prod F_smooth).map
          (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm)),
      IsMinOn (fun h : EuclideanSpace ℝ (Fin (p n)) ↦
        shiftedEmpiricalLoss ρ₀ q.2 (q.1.toEuclideanLin h) + (μ n / 2) * ‖h‖ ^ 2) univ (hHat n q)) :
    ∃ R > (0 : ℝ), Tendsto (fun n ↦
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        ((Measure.pi fun _ : Fin n ↦ (F_tilde.prod F_smooth).map
          (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm)).real
        {q | R < ‖hHat n q‖}) atTop (𝓝 0) := by
  let θ₀ := (1 + γ) / 2; have hθ0_strict : 0 < θ₀ := by dsimp [θ₀]; linarith only [hγ0]
  let k_gordon : ℕ → ℕ := fun k ↦ ⌊θ₀ * (k : ℝ)⌋₊
  have hmp_gordon : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ (k_gordon k : ℝ) ≤ θ₀ * (k : ℝ) := by
    filter_upwards [Ici_mem_atTop 1] with k hk; exact ⟨hk, Nat.floor_le (by positivity)⟩
  obtain ⟨c₀, hc₀, hgordon⟩ := gordon_ellOne_smallBall_tendsto hθ0_strict.le
    (by dsimp [θ₀]; linarith only [hγ1]) (m := id) (p := k_gordon) tendsto_id hmp_gordon
  dsimp only [id] at hgordon
  obtain ⟨r₀, hr₀_pos, _, hcoerc_norm⟩ := coercive_normLoss (L := 1) one_pos hconv
    (show LipschitzWith ⟨1, zero_le_one⟩ ρ₀ from hLip) (fun x hx ↦ by rw [hρ0]; exact hmin x hx)
  have hcoerc : ∀ x : ℝ, r₀ * (|x| - 1) ≤ ρ₀ x :=
    fun x ↦ by simpa [normLoss_one_eq hρ0] using hcoerc_norm x
  let η₁ := (θ₀ - γ) / (6 * θ₀); let η₂ := (r₀ * c₀) ^ 2 / 4096; let η := min (1 / 6) (min η₁ η₂)
  have hη₁_pos : 0 < η₁ := div_pos (by dsimp [θ₀]; linarith only [hγ1]) (by positivity)
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hη₁_pos (by positivity))
  have h13η_ge : 1 / 2 ≤ 1 - 3 * η := by linarith only [min_le_left (1 / 6) (min η₁ η₂)]
  have h13η_pos : 0 < 1 - 3 * η := by linarith only [h13η_ge]
  have hγ_lt_prod : γ < θ₀ * (1 - 3 * η) := by
    have hmul := mul_le_mul_of_nonneg_left (by
      linarith only [(min_le_right (1 / 6) (min η₁ η₂)).trans (min_le_left η₁ η₂),
        show 3 * η₁ = (θ₀ - γ) / (2 * θ₀) by dsimp [η₁]; field_simp [hθ0_strict.ne']; ring] :
      1 - (θ₀ - γ) / (2 * θ₀) ≤ 1 - 3 * η) hθ0_strict.le
    rw [show θ₀ * (1 - (θ₀ - γ) / (2 * θ₀)) = (θ₀ + γ) / 2 by
      field_simp [hθ0_strict.ne']; ring] at hmul; dsimp [θ₀] at hmul ⊢; linarith only [hmul, hγ1]
  have h3sqrt_le : 3 * √(4 * η) ≤ r₀ * c₀ * (1 - 3 * η) / 4 := by
    have h4η : 4 * η ≤ (r₀ * c₀ / 24) ^ 2 := by
      have h3 : (r₀ * c₀) ^ 2 / 1024 ≤ (r₀ * c₀ / 24) ^ 2 := by rw [div_pow]; gcongr; norm_num
      linarith only [(min_le_right (1 / 6) (min η₁ η₂)).trans (min_le_right η₁ η₂),
        show 4 * η₂ = (r₀ * c₀) ^ 2 / 1024 by dsimp [η₂]; ring, h3]
    linarith only [(Real.sqrt_le_sqrt h4η).trans_eq (Real.sqrt_sq (by positivity)),
      mul_le_mul_of_nonneg_left h13η_ge (by positivity : 0 ≤ r₀ * c₀)]
  have hFM_tend : Tendsto (fun k : ℕ ↦ F_tilde.real {w : ℝ | |w| ≤ (k : ℝ)}) atTop (𝓝 1) := by
    have hmt := tendsto_measure_iUnion_atTop (μ := F_tilde)
      (s := fun k : ℕ ↦ {w : ℝ | |w| ≤ (k : ℝ)})
      (fun a _ hab w hw ↦ le_trans (show |w| ≤ (a : ℝ) from hw) (Nat.cast_le.mpr hab))
    rw [show (⋃ k : ℕ, {w : ℝ | |w| ≤ (k : ℝ)}) = univ by
      ext w; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact exists_nat_ge |w|,
      measure_univ] at hmt
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmt
  obtain ⟨M_nat, hFM⟩ :=
    (hFM_tend.eventually (lt_mem_nhds (by linarith only [hη_pos] : 1 - η < 1))).exists
  let slope := r₀ * c₀ * (1 - 3 * η) / 4; have hslope_pos : 0 < slope := by positivity
  let R := ((r₀ * ((M_nat : ℝ) + 2) + ((M_nat : ℝ) + 1)) + 1) / slope
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, ?_⟩
  let m : ℕ → ℕ := fun n ↦ ⌊(1 - 3 * η) * (n : ℝ)⌋₊
  have hm_tend : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_const_nhds.pos_mul_atTop h13η_pos tendsto_natCast_atTop_atTop)
  have hcount_δ := measureReal_pi_count_abs_le_lt_tendsto F_tilde hη_pos hFM
  have hcount_z := measureReal_pi_count_mul_abs_gt_ge_tendsto F_smooth hσ one_pos hη_pos
  have hop := opNorm_stdGaussianMatrix_gt_three_tendsto hγ1 hp
  have hgordon_m := hgordon.comp hm_tend; dsimp only [Function.comp_def] at hgordon_m
  have hn_cond : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ m n ∧ p n ≤ k_gordon (m n) ∧
      1 ≤ η * (n : ℝ) ∧ (1 - 3 * η) / 2 ≤ (m n : ℝ) / (n : ℝ) := by
    have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [Ici_mem_atTop 1, hm_tend.eventually (eventually_ge_atTop 1),
      hp.eventually (ge_mem_nhds (by linarith only [hγ_lt_prod] : γ < (γ + θ₀ * (1 - 3 * η)) / 2)),
      (tendsto_const_nhds.pos_mul_atTop (by linarith only [hγ_lt_prod] :
        0 < (θ₀ * (1 - 3 * η) - γ) / 2) ht).eventually (eventually_ge_atTop (θ₀ + 1)),
      (tendsto_const_nhds.pos_mul_atTop hη_pos ht).eventually (eventually_ge_atTop 1),
      (tendsto_const_nhds.pos_mul_atTop (half_pos h13η_pos) ht).eventually
        (eventually_ge_atTop 1)] with n hn hm1 hdiv hlin hηn h13n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hm_gt : (1 - 3 * η) * (n : ℝ) - 1 < (m n : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((1 - 3 * η) * (n : ℝ))]
    have hpk : p n ≤ k_gordon (m n) := by
      exact_mod_cast (by linarith only [(div_le_iff₀ hn_pos).mp hdiv, hlin,
        mul_le_mul_of_nonneg_left hm_gt.le hθ0_strict.le,
        Nat.lt_floor_add_one (θ₀ * (m n : ℝ))] : (p n : ℝ) ≤ (k_gordon (m n) : ℝ))
    exact ⟨hn, hm1, hpk, hηn, (le_div_iff₀ hn_pos).mpr (by linarith only [hm_gt, h13n])⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ((hcount_δ.add hcount_z).add hop).add hgordon_m)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_cond, hopt] with n ⟨hn, hm1, hpk, hηn, hm_div⟩ hopt_n
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ (F_tilde.prod F_smooth).map
      (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2)).map (WithLp.equiv 2 (Fin n → ℝ)).symm) :=
    isProbabilityMeasure_cgmtLaw F_tilde F_smooth (σ n) n
  exact cgmt_mEstimator_fiber_le p hn hm1 hpk hρ0 hLip hconv (hμ0 n) hr₀_pos hcoerc hc₀
    hη_pos.le hR_pos (Nat.floor_le (by positivity))
    (by linarith only [Nat.lt_floor_add_one ((1 - 3 * η) * (n : ℝ))]) hm_div hηn h3sqrt_le
    (mul_div_cancel₀ _ hslope_pos.ne') (Measure.pi fun _ : Fin n ↦ F_tilde)
    (Measure.pi fun _ : Fin n ↦ F_smooth) _ (measurePreserving_cgmtNoiseProd F_tilde F_smooth
      (σ n) n) (hmeas n) hopt_n

end Asymptotics
end ProbabilityTheory
end
end
