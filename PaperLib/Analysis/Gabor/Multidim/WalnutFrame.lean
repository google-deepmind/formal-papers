module

public import PaperLib.Analysis.Gabor.Multidim.WienerSpace
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Walnut's Multidimensional Gabor Frame Theorem

Unconditional Bessel bounds and Walnut's multidimensional Gabor frame theorem for windows in
the Wiener amalgam space $W(L^\infty, \ell^1)(\mathbb{R}^d)$ on `EuclideanSpace ℝ (Fin d)`
(Walnut, *J. Math. Anal. Appl.* 165, 1992; Gröchenig, *Foundations of Time-Frequency Analysis*,
Birkhäuser, 2001, Theorem 6.5.2), together with unit-cube indicator witnesses and overspaced
lattice non-frame sharpness.

## Main declarations

- Unitary dilation intertwining & Bessel bound (`Gabor`):
  `dilateLinearIsometryEquiv_euclidTimeFreqShiftLp`, `MemEuclidWienerSpace.isBesselFamily`.
- Walnut's Gabor frame theorem & lattice-set corollary (`Gabor`):
  `exists_gaborFrame_of_memEuclidWienerSpace`, `exists_gaborSetFrame_of_memEuclidWienerSpace`.
- Concrete witnesses & sharpness (`Gabor`):
  `exists_gaborFrame_indicator_unitCube_finTwo`,
  `not_isHilbertFrame_indicator_unitCube_of_one_lt`.

## References

* Philipp Grohs, Lukas Liehr, *Non-uniqueness theory in sampled STFT phase retrieval*,
  arXiv:2207.05628 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Pointwise
  ComplexConjugate

namespace Gabor

section WalnutFrame

variable {d : ℕ}

/-! ### 1. Scalar inequalities, unitary dilation intertwining, and fibered Parseval identity -/

private lemma mul_le_one_add_sq_mul (u v : ℝ) (hu : 0 ≤ u) :
    u * v ≤ u + u * v ^ 2 := by
  nlinarith [sq_nonneg (1 - v)]

private lemma mul_le_add_sq_mul (w u v : ℝ) (hw : 0 ≤ w) :
    w * (u * v) ≤ w * u ^ 2 + w * v ^ 2 := by
  nlinarith [sq_nonneg (u - v / 2), sq_nonneg v]

private lemma mul_le_half_sq_add_half_sq_mul (u v w : ℝ) (hw : 0 ≤ w) :
    u * v * w ≤ (1 / 2) * (u ^ 2 * w) + (1 / 2) * (v ^ 2 * w) := by
  nlinarith [sq_nonneg (u - v)]

private lemma norm_sq_tsum_le_weighted' {ι : Type*} (a c : ι → ℂ)
    (hsa : Summable (fun i ↦ ‖a i‖)) (hsc : Summable (fun i ↦ ‖a i‖ * ‖c i‖ ^ 2)) :
    Summable (fun i ↦ a i * c i) ∧
      ‖∑' i, a i * c i‖ ^ 2 ≤ (∑' i, ‖a i‖) * (∑' i, ‖a i‖ * ‖c i‖ ^ 2) := by
  have hsum_norm : Summable (fun i ↦ ‖a i‖ * ‖c i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ mul_le_one_add_sq_mul ‖a i‖ ‖c i‖ (norm_nonneg _)) (hsa.add hsc)
  have hsum_ac : Summable (fun i ↦ ‖a i * c i‖) := by simpa only [norm_mul] using hsum_norm
  refine ⟨hsum_ac.of_norm, (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_ac) 2).trans
    (le_of_tendsto (hsum_norm.hasSum.pow 2) (.of_forall fun s ↦ ?_))⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt ‖a i‖)
    (fun i ↦ Real.sqrt ‖a i‖ * ‖c i‖)
  have h1 : (∑ i ∈ s, ‖a i‖ * ‖c i‖) ^ 2 ≤
      (∑ i ∈ s, ‖a i‖) * (∑ i ∈ s, ‖a i‖ * ‖c i‖ ^ 2) := by
    refine (le_of_eq ?_).trans (hcs.trans (le_of_eq ?_))
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    · congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (norm_nonneg _)
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact h1.trans (mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ norm_nonneg _)
    (hsc.sum_le_tsum s fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (tsum_nonneg fun _ ↦ norm_nonneg _))

/-- Intertwining of unitary `L²(ℝᵈ)` dilation with multidimensional time-frequency shifts:
`D_c (M_s T_t f) = M_{c • s} T_{c⁻¹ • t} (D_c f)`. -/
theorem dilateLinearIsometryEquiv_euclidTimeFreqShiftLp {c : ℝ} (hc : c ≠ 0)
    (t s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ c hc (euclidTimeFreqShiftLp t s f) =
      euclidTimeFreqShiftLp (c⁻¹ • t) (c • s)
        (Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ c hc f) := Lp.ext (by
  have hqmp_c := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hc
  have hqmp_t := (measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (c⁻¹ • t)).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (euclidTimeFreqShiftLp t s f),
    hqmp_c.ae_eq_comp (coeFn_euclidTimeFreqShiftLp t s f),
    coeFn_euclidTimeFreqShiftLp (c⁻¹ • t) (c • s)
      (Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ c hc f),
    hqmp_t.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv c hc f)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, euclidTimeFreqShiftFun_apply, Complex.real_smul] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, show c • (x - c⁻¹ • t) = c • x - t by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul],
    real_inner_smul_right, real_inner_smul_left]; ring)

private lemma fiber_l2_decomp_euclid (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ᵐ ξ ∂(volume.restrict (unitCubeIco d)), Summable fun n : Fin d → ℤ ↦
      ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2) ∧
    Integrable (fun ξ ↦ ∑' n : Fin d → ℤ,
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2)
      (volume.restrict (unitCubeIco d)) ∧
    (∫ ξ in unitCubeIco d, ∑' n : Fin d → ℤ,
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2 ∂volume = ‖f‖ ^ 2) := by
  have hf_norm_sq : ∫ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  have hf_lint : ∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_norm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas_n : ∀ n : Fin d → ℤ, AEStronglyMeasurable
      (fun ξ ↦ ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2)
      (volume.restrict (unitCubeIco d)) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_restrict_unitCubeIco (euclidIntVec n))).norm.pow 2
  have hmeas_en : ∀ n : Fin d → ℤ, AEMeasurable
      (fun ξ ↦ ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ₑ ^ 2)
      (volume.restrict (unitCubeIco d)) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_restrict_unitCubeIco (euclidIntVec n))).eNorm.pow_const 2
  have hf_lintegral : ∫⁻ ξ in unitCubeIco d,
      ∑' n : Fin d → ℤ, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_tsum hmeas_en, ← hf_lint, lintegral_eq_tsum_unitCubeIco]
  have hfib_summable : ∀ᵐ ξ ∂(volume.restrict (unitCubeIco d)), Summable fun n : Fin d → ℤ ↦
      ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2 := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en)
      (hf_lintegral.trans_lt ENNReal.ofReal_lt_top).ne] with ξ hξ
    simp_rw [show ∀ n : Fin d → ℤ,
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ₑ ^ 2 =
        ENNReal.ofReal (‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2) from
      fun n ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]] at hξ
    exact (ENNReal.summable_toReal hξ.ne).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hlint_eq : ∫⁻ ξ in unitCubeIco d,
      ‖∑' n : Fin d → ℤ, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2‖ₑ ∂volume =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_lintegral]; refine lintegral_congr_ae (hfib_summable.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ]
    exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfib_int_able : Integrable (fun ξ ↦ ∑' n : Fin d → ℤ,
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2)
      (volume.restrict (unitCubeIco d)) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hmeas_n n)
      (hfib_summable.mono fun _ hξ ↦ tendsto_sum_euclidIntCubeBox_of_hasSum hξ.hasSum),
      hlint_eq.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hfib_summable, hfib_int_able, (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfib_int_able
    (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _), ← hlint_eq]
  exact setLIntegral_congr_fun (measurableSet_unitCubeIco d) fun _ _ ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]

private lemma hasSum_sq_norm_inner_hilbertBasis' {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i : ι ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  simp only [Complex.reCLM_apply] at h
  refine (h.congr_fun fun i ↦ ?_).trans ?_
  · rw [← inner_conj_symm x (b i), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma schur_fiber_sq_le {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {γ : ℝ} (hγ : 0 < γ) (ξ : EuclideanSpace ℝ (Fin d)) (c : (Fin d → ℤ) → ℂ)
    (hc : Summable (fun n : Fin d → ℤ ↦ ‖c n‖ ^ 2)) :
    let C₁ : ℝ := (((⌊(1 : ℝ)⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
    let Cγ : ℝ := (((⌊γ⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
    (∀ k : Fin d → ℤ, Summable fun n : Fin d → ℤ ↦
      star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n) ∧
    Summable (fun k : Fin d → ℤ ↦
      ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n‖ ^ 2) ∧
    (∑' k : Fin d → ℤ,
      ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n‖ ^ 2) ≤
      (C₁ * Cγ) * ∑' n : Fin d → ℤ, ‖c n‖ ^ 2 := by
  intro C₁ Cγ
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hw0)
  have hrow1 : ∀ x, Summable (fun n : Fin d → ℤ ↦ ‖g₀ (x + euclidIntVec n)‖) ∧
      (∑' n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖) ≤ C₁ := fun x ↦ by
    simpa only [one_smul] using
      summable_norm_add_smul_of_majorant_unitCubeIco hw0 hwsum hbound zero_lt_one x
  have hrowγ := summable_norm_sub_smul_of_majorant_unitCubeIco hw0 hwsum hbound hγ
  have hg₀_le : ∀ x, ‖g₀ x‖ ≤ C₁ := fun x ↦ by
    simpa only [euclidIntVec_zero, add_zero] using
      ((hrow1 x).1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans (hrow1 x).2
  have hshift : ∀ k n : Fin d → ℤ,
      ξ + euclidIntVec n - γ • euclidIntVec k = (ξ - γ • euclidIntVec k) + euclidIntVec n :=
    fun _ _ ↦ by abel
  have hrow : ∀ k : Fin d → ℤ,
      Summable (fun n : Fin d → ℤ ↦ star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n) ∧
      ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n‖ ^ 2 ≤
        C₁ * ∑' n : Fin d → ℤ, ‖g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)‖ * ‖c n‖ ^ 2 :=
    fun k ↦ by
      have ha1 := (hrow1 (ξ - γ • euclidIntVec k)).1
      have ha2 := (hrow1 (ξ - γ • euclidIntVec k)).2
      simp_rw [← hshift k] at ha1 ha2
      have hcs := norm_sq_tsum_le_weighted'
        (fun n ↦ star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k))) c
        (by simpa only [norm_star] using ha1)
        (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (fun n ↦ mul_le_mul_of_nonneg_right (by rw [norm_star]; exact hg₀_le _) (sq_nonneg _))
          (hc.mul_left C₁))
      simp only [norm_star] at hcs
      exact ⟨hcs.1, hcs.2.trans (mul_le_mul_of_nonneg_right ha2
        (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))⟩
  have hswap : Summable (fun nk : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖g₀ (ξ + euclidIntVec nk.1 - γ • euclidIntVec nk.2)‖ * ‖c nk.1‖ ^ 2) := by
    refine (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
      ⟨fun n ↦ (hrowγ (ξ + euclidIntVec n)).1.mul_right (‖c n‖ ^ 2),
        Summable.of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun n ↦ ?_)
          (hc.mul_left Cγ)⟩
    dsimp only; rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hrowγ (ξ + euclidIntVec n)).2 (sq_nonneg _)
  have hprod_sum : Summable (fun kn : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖g₀ (ξ + euclidIntVec kn.2 - γ • euclidIntVec kn.1)‖ * ‖c kn.2‖ ^ 2) :=
    (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.mp hswap
  have houter_dom : Summable (fun k : Fin d → ℤ ↦
      C₁ * ∑' n : Fin d → ℤ, ‖g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)‖ * ‖c n‖ ^ 2) :=
    ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp
      hprod_sum).2.mul_left C₁
  have houter : Summable (fun k : Fin d → ℤ ↦
      ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (hrow k).2) houter_dom
  refine ⟨fun k ↦ (hrow k).1, houter, ?_⟩
  calc ∑' k : Fin d → ℤ,
        ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) * c n‖ ^ 2
      ≤ C₁ * ∑' k : Fin d → ℤ, ∑' n : Fin d → ℤ,
          ‖g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)‖ * ‖c n‖ ^ 2 :=
        (houter.tsum_le_tsum (fun k ↦ (hrow k).2) houter_dom).trans_eq tsum_mul_left
    _ = C₁ * ∑' n : Fin d → ℤ, ∑' k : Fin d → ℤ,
          ‖g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)‖ * ‖c n‖ ^ 2 := by
        congr 1; rw [← hprod_sum.tsum_prod, ← (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq]
        exact hswap.tsum_prod
    _ ≤ (C₁ * Cγ) * ∑' n : Fin d → ℤ, ‖c n‖ ^ 2 := by
        rw [mul_assoc C₁ Cγ]; refine mul_le_mul_of_nonneg_left ?_ hC₁0; rw [← tsum_mul_left]
        exact ((summable_prod_of_nonneg (fun _ ↦
          mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hswap).2.tsum_le_tsum (fun n ↦ by
            rw [tsum_mul_right]
            exact mul_le_mul_of_nonneg_right (hrowγ (ξ + euclidIntVec n)).2 (sq_nonneg _))
          (hc.mul_left Cγ)

private lemma fibered_parseval_euclid_one {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hg₀_meas : Measurable g₀) (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {γ : ℝ} (hγ : 0 < γ) :
    let hg₀ : MemEuclidWienerSpace g₀ :=
      memEuclidWienerSpace_of_majorant_unitCubeIco hg₀_meas.aestronglyMeasurable hw0 hwsum hbound
    let v : (Fin d → ℤ) × (Fin d → ℤ) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun km ↦ euclidTimeFreqShiftLp (γ • euclidIntVec km.1) (euclidIntVec km.2)
        (hg₀.memLp_two.toLp g₀)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Summable (fun km ↦ ‖⟪v km, f⟫_ℂ‖ ^ 2) ∧
      (∑' km, ‖⟪v km, f⟫_ℂ‖ ^ 2) ≤ M * ‖f‖ ^ 2 ∧
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑' k : Fin d → ℤ,
        ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
          (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2)
        (volume.restrict (unitCubeIco d)) ∧
      (∑' km, ‖⟪v km, f⟫_ℂ‖ ^ 2 =
        ∫ ξ in unitCubeIco d, ∑' k : Fin d → ℤ,
          ‖∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
            (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2 ∂volume) := by
  intro hg₀ v
  let C₁ : ℝ := (((⌊(1 : ℝ)⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
  let Cγ : ℝ := (((⌊γ⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
  refine ⟨C₁ * Cγ, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hw0))
    (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hw0)), fun f ↦ ?_⟩
  obtain ⟨hfib_summable, hfib_int_able, hfib_int⟩ := fiber_l2_decomp_euclid f
  let P : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun k ξ ↦
    ∑' n : Fin d → ℤ, star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
      (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)
  have hP_ae : ∀ᵐ ξ ∂(volume.restrict (unitCubeIco d)),
      (∀ k : Fin d → ℤ, Summable fun n : Fin d → ℤ ↦
        star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
          (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)) ∧
      Summable (fun k : Fin d → ℤ ↦ ‖P k ξ‖ ^ 2) ∧
      (∑' k : Fin d → ℤ, ‖P k ξ‖ ^ 2) ≤ (C₁ * Cγ) * ∑' n : Fin d → ℤ,
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)‖ ^ 2 :=
    hfib_summable.mono fun ξ hc ↦ schur_fiber_sq_le hw0 hwsum hbound hγ ξ _ hc
  have hterm_meas : ∀ k n : Fin d → ℤ, AEStronglyMeasurable
      (fun ξ ↦ star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
        (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n))
      (volume.restrict (unitCubeIco d)) := fun k n ↦
    (continuous_star.measurable.comp (hg₀_meas.comp
      ((measurable_id.add_const _).sub_const _))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_restrict_unitCubeIco (euclidIntVec n)))
  have hP_meas : ∀ k : Fin d → ℤ, AEStronglyMeasurable (P k) (volume.restrict (unitCubeIco d)) :=
    fun k ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hterm_meas k n)
      (hP_ae.mono fun _ hξ ↦ tendsto_sum_euclidIntCubeBox_of_hasSum (hξ.1 k).hasSum)
  have hP_memLp : ∀ k : Fin d → ℤ, MemLp (P k) 2 (volume.restrict (unitCubeIco d)) := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hP_meas k)).mpr
      ((hfib_int_able.const_mul (C₁ * Cγ)).mono' ((hP_meas k).norm.pow 2)
        (hP_ae.mono fun _ hξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (hξ.2.1.le_tsum k fun _ _ ↦ sq_nonneg _).trans hξ.2.2))
  have houter_int : Integrable (fun ξ ↦ ∑' k : Fin d → ℤ, ‖P k ξ‖ ^ 2)
      (volume.restrict (unitCubeIco d)) :=
    (hfib_int_able.const_mul (C₁ * Cγ)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hP_meas k).norm.pow 2)
        (hP_ae.mono fun _ hξ ↦ tendsto_sum_euclidIntCubeBox_of_hasSum hξ.2.1.hasSum))
      (hP_ae.mono fun _ hξ ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hξ.2.2)
  have hcoeff : ∀ k m : Fin d → ℤ,
      ⟪unitCubeIcoExpHilbertBasis d m, (hP_memLp k).toLp (P k)⟫_ℂ = ⟪v (k, m), f⟫_ℂ :=
    fun k m ↦ by
      rw [unitCubeIcoExpHilbertBasis_apply, L2.inner_def, L2.inner_def]
      have hae_lhs : (fun ξ ↦ ⟪(expBasisLp (unitCubeIco d) (by simp) (zLatticeVec m) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ,
          ((hP_memLp k).toLp (P k) : EuclideanSpace ℝ (Fin d) → ℂ) ξ⟫_ℂ) =ᵐ[
          volume.restrict (unitCubeIco d)]
          fun ξ ↦ star (expBasisFun (zLatticeVec m) ξ) * P k ξ := by
        filter_upwards [coeFn_expBasisLp (unitCubeIco d) (by simp) (zLatticeVec m),
          (hP_memLp k).coeFn_toLp] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
      rw [integral_congr_ae hae_lhs]
      have hexp_per : ∀ (n : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)),
          star (expBasisFun (zLatticeVec m) (ξ + euclidIntVec n)) =
            star (expBasisFun (zLatticeVec m) ξ) := fun n ξ ↦ by
        rw [expBasisFun_add_right, star_mul]
        have h1 : expBasisFun (zLatticeVec m) (euclidIntVec n) = 1 := by
          rw [expBasisFun_eq_exp]
          have hdot : ⟪zLatticeVec m, euclidIntVec n⟫_ℝ = ((∑ i : Fin d, m i * n i : ℤ) : ℝ) := by
            rw [← euclidIntVec_eq_zLatticeVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
          rw [hdot, show 2 * (Real.pi : ℂ) * Complex.I * (((∑ i : Fin d, m i * n i : ℤ) : ℝ) : ℂ) =
            ((∑ i : Fin d, m i * n i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I _
        rw [h1, star_one, one_mul]
      simp_rw [show ∀ ξ : EuclideanSpace ℝ (Fin d),
          star (expBasisFun (zLatticeVec m) ξ) * P k ξ =
          ∑' n : Fin d → ℤ, star (expBasisFun (zLatticeVec m) (ξ + euclidIntVec n)) *
            (star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
              (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)) from fun ξ ↦ by
        simp only [P, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [hexp_per n ξ]]
      have hint_gf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          star (g₀ (x - γ • euclidIntVec k)) * (f : EuclideanSpace ℝ (Fin d) → ℂ) x) volume :=
        ((hg₀.memLp_two.comp_measurePreserving (measurePreserving_sub_right volume
          (γ • euclidIntVec k))).norm.mono'
          (continuous_star.measurable.comp (hg₀_meas.comp
            (measurable_id.sub_const _))).aestronglyMeasurable
          (.of_forall fun _ ↦ by simp)).integrable_mul (Lp.memLp f)
      have htot : ∑' n : Fin d → ℤ, ∫⁻ ξ in unitCubeIco d,
          ‖star (expBasisFun (zLatticeVec m) (ξ + euclidIntVec n)) *
            (star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
              (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n))‖ₑ ∂volume ≠ ⊤ := by
        have hsum_eq : ∑' n : Fin d → ℤ, ∫⁻ ξ in unitCubeIco d,
            ‖star (expBasisFun (zLatticeVec m) (ξ + euclidIntVec n)) *
              (star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
                (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n))‖ₑ ∂volume =
            ∫⁻ x, ‖star (g₀ (x - γ • euclidIntVec k)) *
              (f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ∂volume := by
          rw [lintegral_eq_tsum_unitCubeIco]
          refine tsum_congr fun n ↦ setLIntegral_congr_fun (measurableSet_unitCubeIco d) fun ξ _ ↦
            by rw [← ofReal_norm, norm_mul, norm_star, norm_expBasisFun, one_mul, ofReal_norm]
        rw [hsum_eq]; exact hint_gf.2.ne
      have hmeas_full : ∀ n : Fin d → ℤ, AEStronglyMeasurable
          (fun ξ ↦ star (expBasisFun (zLatticeVec m) (ξ + euclidIntVec n)) *
            (star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
              (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)))
          (volume.restrict (unitCubeIco d)) := fun n ↦
        (continuous_star.measurable.comp ((measurable_expBasisFun _).comp
          (measurable_id.add_const _))).aestronglyMeasurable.mul (hterm_meas k n)
      rw [integral_tsum hmeas_full htot]
      simp_rw [show ∀ n : Fin d → ℤ, ∫ ξ in unitCubeIco d,
          star (expBasisFun (zLatticeVec m) (ξ + euclidIntVec n)) *
            (star (g₀ (ξ + euclidIntVec n - γ • euclidIntVec k)) *
              (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)) ∂volume =
          ∫ x in euclidIntVec n +ᵥ unitCubeIco d,
            star (expBasisFun (zLatticeVec m) x) *
              (star (g₀ (x - γ • euclidIntVec k)) *
                (f : EuclideanSpace ℝ (Fin d) → ℂ) x) ∂volume from fun n ↦
        (setIntegral_euclidIntVec_vadd_unitCubeIco (fun x ↦ star (expBasisFun (zLatticeVec m) x) *
          (star (g₀ (x - γ • euclidIntVec k)) * (f : EuclideanSpace ℝ (Fin d) → ℂ) x)) n).symm]
      have hint_all : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          star (expBasisFun (zLatticeVec m) x) *
            (star (g₀ (x - γ • euclidIntVec k)) * (f : EuclideanSpace ℝ (Fin d) → ℂ) x)) volume :=
        hint_gf.norm.mono'
          ((continuous_star.measurable.comp (measurable_expBasisFun _)).aestronglyMeasurable.mul
            hint_gf.aestronglyMeasurable)
          (.of_forall fun _ ↦ by rw [norm_mul, norm_star, norm_expBasisFun, one_mul])
      have hsum_int := hasSum_integral_iUnion (fun _ ↦ (measurableSet_unitCubeIco d).const_vadd _)
        (pairwiseDisjoint_euclidIntVec_vadd_unitCubeIco d) hint_all.integrableOn
      rw [iUnion_euclidIntVec_vadd_unitCubeIco d, Measure.restrict_univ] at hsum_int
      rw [hsum_int.tsum_eq]; refine integral_congr_ae ?_
      filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp (γ • euclidIntVec k) (euclidIntVec m)
        hg₀.memLp_two] with x hx
      dsimp only [v]
      rw [RCLike.inner_apply, hx, euclidTimeFreqShiftFun_apply, map_mul,
        ← Complex.star_def, expBasisFun_eq_exp, euclidIntVec_eq_zLatticeVec m]
      ring
  have hrow_parseval : ∀ k : Fin d → ℤ, HasSum (fun m : Fin d → ℤ ↦ ‖⟪v (k, m), f⟫_ℂ‖ ^ 2)
      (∫ ξ in unitCubeIco d, ‖P k ξ‖ ^ 2 ∂volume) := fun k ↦ by
    have hp := hasSum_sq_norm_inner_hilbertBasis' (unitCubeIcoExpHilbertBasis d)
      ((hP_memLp k).toLp (P k))
    have hnorm : ‖(hP_memLp k).toLp (P k)‖ ^ 2 = ∫ ξ in unitCubeIco d, ‖P k ξ‖ ^ 2 ∂volume := by
      have h1 := congrArg (RCLike.re (K := ℂ))
        (L2.inner_def (f := (hP_memLp k).toLp (P k)) (g := (hP_memLp k).toLp (P k)))
      rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at h1
      have h2 : ‖(hP_memLp k).toLp (P k)‖ ^ 2 =
          ∫ ξ in unitCubeIco d, ‖((hP_memLp k).toLp (P k) : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2
            ∂volume := by simpa only [inner_self_eq_norm_sq] using h1
      rw [h2]
      exact integral_congr_ae ((hP_memLp k).coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [hnorm] at hp; exact hp.congr_fun fun m ↦ by rw [hcoeff k m]
  have hlint_fin : ∑' k : Fin d → ℤ, ∫⁻ ξ in unitCubeIco d, ‖‖P k ξ‖ ^ 2‖ₑ ∂volume < ⊤ := by
    rw [← lintegral_tsum (f := fun (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) ↦ ‖‖P k ξ‖ ^ 2‖ₑ)
      fun k ↦ ((hP_meas k).norm.pow 2).eNorm]
    refine (lintegral_mono_ae (hP_ae.mono fun _ hξ ↦ ?_)).trans_lt houter_int.2
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ.2.1]
    exact le_of_eq (tsum_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
  have houter_summable : Summable (fun k : Fin d → ℤ ↦
      ∫ ξ in unitCubeIco d, ‖P k ξ‖ ^ 2 ∂volume) := by
    have heq : ∀ k : Fin d → ℤ, ENNReal.ofReal (∫ ξ in unitCubeIco d, ‖P k ξ‖ ^ 2 ∂volume) =
        ∫⁻ ξ in unitCubeIco d, ‖‖P k ξ‖ ^ 2‖ₑ ∂volume := fun k ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hP_memLp k).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun (measurableSet_unitCubeIco d) fun _ _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact (ENNReal.summable_toReal (by simpa only [heq] using hlint_fin.ne)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_prod : Summable (fun km : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖⟪v km, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun k ↦ (hrow_parseval k).summable,
      by simpa only [fun k ↦ (hrow_parseval k).tsum_eq] using houter_summable⟩
  have htsum_eq : ∑' km : (Fin d → ℤ) × (Fin d → ℤ), ‖⟪v km, f⟫_ℂ‖ ^ 2 =
      ∫ ξ in unitCubeIco d, ∑' k : Fin d → ℤ, ‖P k ξ‖ ^ 2 ∂volume := by
    rw [hsum_prod.tsum_prod]; simp_rw [(hrow_parseval _).tsum_eq]
    exact (integral_tsum (fun k ↦ (hP_meas k).norm.pow 2) hlint_fin.ne).symm
  refine ⟨hsum_prod, ?_, houter_int, htsum_eq⟩
  rw [htsum_eq, ← hfib_int, ← integral_const_mul]
  exact integral_mono_ae houter_int (hfib_int_able.const_mul (C₁ * Cγ))
    (hP_ae.mono fun _ hξ ↦ hξ.2.2)

private lemma dilate_inner_gabor_sq {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₀ : MemEuclidWienerSpace g₀) {α β : ℝ} (hβ : 0 < β)
    (hh : MemEuclidWienerSpace (fun x ↦ g₀ (β⁻¹ • x)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (km : (Fin d → ℤ) × (Fin d → ℤ)) :
    ‖⟪euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
      (hg₀.memLp_two.toLp g₀), f⟫_ℂ‖ ^ 2 =
    β⁻¹ ^ d * ‖⟪euclidTimeFreqShiftLp ((α * β) • euclidIntVec km.1) (euclidIntVec km.2)
      (hh.memLp_two.toLp (fun x ↦ g₀ (β⁻¹ • x))),
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ β⁻¹
        (inv_ne_zero hβ.ne') f⟫_ℂ‖ ^ 2 := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  let s : ℝ := |β⁻¹| ^ ((d : ℝ) / 2)
  have hs_sq : s ^ 2 = β⁻¹ ^ d := by
    dsimp only [s]
    rw [abs_of_pos (inv_pos.mpr hβ), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_pos.mpr hβ).le,
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr (inv_ne_zero hβ.ne')) _
  let D := Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ β⁻¹ (inv_ne_zero hβ.ne')
  have hdil : D (hg₀.memLp_two.toLp g₀) = (s : ℂ) • hh.memLp_two.toLp (fun x ↦ g₀ (β⁻¹ • x)) :=
    Lp.ext (by
      filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv β⁻¹ (inv_ne_zero hβ.ne')
          (hg₀.memLp_two.toLp g₀),
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')).ae_eq_comp
          hg₀.memLp_two.coeFn_toLp,
        Lp.coeFn_smul (s : ℂ) (hh.memLp_two.toLp (fun x ↦ g₀ (β⁻¹ • x))),
        hh.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
      simp only [D, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin, s]
        at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4])
  rw [← D.inner_map_map, show D (euclidTimeFreqShiftLp (α • euclidIntVec km.1)
      (β • euclidIntVec km.2) (hg₀.memLp_two.toLp g₀)) =
    (s : ℂ) • euclidTimeFreqShiftLp ((α * β) • euclidIntVec km.1) (euclidIntVec km.2)
      (hh.memLp_two.toLp (fun x ↦ g₀ (β⁻¹ • x))) by
    simp only [D, dilateLinearIsometryEquiv_euclidTimeFreqShiftLp (inv_ne_zero hβ.ne'), hdil,
      map_smul, inv_inv, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, mul_comm β α],
    inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg hs_pos.le, hs_sq]

/-- Every window `g ∈ W(L∞, ℓ¹)(ℝᵈ)` generates a Bessel Gabor system at any lattice `(α, β)` with
`0 < α` and `0 < β`. -/
theorem MemEuclidWienerSpace.isBesselFamily {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ
      (fun km : (Fin d → ℤ) × (Fin d → ℤ) ↦
        euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
          (hg.memLp_two.toLp g)) B := by
  obtain ⟨g₀, w, hg₀_meas, hg₀_ae, hw0, hwsum, hbound⟩ := hg.exists_ae_eq_majorant_unitCubeIco
  let hg₀ : MemEuclidWienerSpace g₀ :=
    memEuclidWienerSpace_of_majorant_unitCubeIco hg₀_meas.aestronglyMeasurable hw0 hwsum hbound
  have htoLp : hg.memLp_two.toLp g = hg₀.memLp_two.toLp g₀ :=
    Lp.ext ((hg.memLp_two.coeFn_toLp.trans hg₀_ae.symm).trans hg₀.memLp_two.coeFn_toLp.symm)
  obtain ⟨w', hw'0, hw'sum, hh_bound⟩ := exists_majorant_inv_smul_unitCubeIco hw0 hwsum hbound hβ
  have hh_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ g₀ (β⁻¹ • x)) :=
    hg₀_meas.comp (measurable_const_smul β⁻¹)
  let hh : MemEuclidWienerSpace (fun x ↦ g₀ (β⁻¹ • x)) :=
    memEuclidWienerSpace_of_majorant_unitCubeIco hh_meas.aestronglyMeasurable hw'0 hw'sum hh_bound
  obtain ⟨M, hM0, hM⟩ := fibered_parseval_euclid_one hh_meas hw'0 hw'sum hh_bound (mul_pos hα hβ)
  let D := Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ β⁻¹ (inv_ne_zero hβ.ne')
  refine ⟨β⁻¹ ^ d * M, InnerProductSpace.isBesselFamily_iff.mpr
    ⟨mul_nonneg (pow_nonneg (inv_nonneg.mpr hβ.le) d) hM0, fun f ↦ ?_⟩⟩
  rw [htoLp]; simp_rw [dilate_inner_gabor_sq hg₀ hβ hh f]
  obtain ⟨hsum_Df, hle_Df, _, _⟩ := hM (D f)
  refine ⟨hsum_Df.mul_left _, ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [D.norm_map] using hle_Df)
    (pow_nonneg (inv_nonneg.mpr hβ.le) d)

/-! ### 2. Off-diagonal correlation decay, diagonal dominance, and Walnut's theorem -/

private lemma walnut_offdiag_tail_bound {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β : ℝ, 0 < β → β ≤ β₀ →
      ∀ x : EuclideanSpace ℝ (Fin d),
        let term : (Fin d → ℤ) → ℝ := fun n ↦ if n = 0 then 0 else
          ‖∑' k : Fin d → ℤ, star (g₀ (x - α • euclidIntVec k)) *
            g₀ (x + β⁻¹ • euclidIntVec n - α • euclidIntVec k)‖
        Summable term ∧ (∑' n, term n) ≤ ε := by
  let Cα : ℝ := (((⌊α⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ)
  let S : ℝ := ∑' m : Fin d → ℤ, w m
  have hS0 : 0 ≤ S := tsum_nonneg hw0
  by_cases hS_zero : S = 0
  · refine ⟨1, zero_lt_one, fun β _ _ x ↦ ?_⟩
    have hw_zero : ∀ m, w m = 0 := fun m ↦
      le_antisymm ((hwsum.le_tsum m fun _ _ ↦ hw0 _).trans_eq hS_zero) (hw0 m)
    have hg₀_zero : ∀ y : EuclideanSpace ℝ (Fin d), g₀ y = 0 := fun y ↦ by
      have h := hbound (y - euclidIntVec (euclidFloor y)) (sub_euclidFloor_mem_unitCubeIco y)
        (euclidFloor y)
      rw [sub_add_cancel, hw_zero] at h; exact norm_le_zero_iff.mp h
    intro term
    have hfn : term = fun _ ↦ (0 : ℝ) := by ext n; dsimp only [term]; split_ifs <;> simp [hg₀_zero]
    rw [hfn]; exact ⟨summable_zero, by simpa using hε.le⟩
  · have hS_pos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS_zero)
    have hCα_pos : 0 < Cα := by positivity
    have hδ_pos : 0 < ε / (2 * (Cα * (2 ^ d : ℝ) * S)) := by positivity
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hwsum.hasSum _ hδ_pos
    let R : ℕ := F.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (m i).natAbs
    have hF_sub : F ⊆ euclidIntCubeBox d R := fun m hm ↦ mem_euclidIntCubeBox.mpr fun i ↦ by
      have h1 : (m i).natAbs ≤ R :=
        (Finset.le_sup (f := fun j : Fin d ↦ (m j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun q : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (q j).natAbs) hm)
      exact ⟨by omega, by omega⟩
    let wtail : (Fin d → ℤ) → ℝ := fun m ↦ if m ∈ euclidIntCubeBox d R then (0 : ℝ) else w m
    have hwtail0 : ∀ m, 0 ≤ wtail m := fun m ↦ by dsimp only [wtail]; split_ifs <;> simp [hw0 m]
    have hwtail_sum : Summable wtail :=
      Summable.of_nonneg_of_le hwtail0 (fun m ↦ by dsimp only [wtail]; split_ifs <;> simp [hw0 m])
        hwsum
    have htail_w : (∑' m : Fin d → ℤ, wtail m) ≤ ε / (2 * (Cα * (2 ^ d : ℝ) * S)) := by
      have hsplit : (∑ m ∈ euclidIntCubeBox d R, w m) + ∑' m : Fin d → ℤ, wtail m = S := by
        have h1 : (fun m : Fin d → ℤ ↦
            (if m ∈ euclidIntCubeBox d R then w m else 0) + wtail m) = w := by
          ext m; dsimp only [wtail]; by_cases hm : m ∈ euclidIntCubeBox d R <;> simp [hm]
        have hfin : Summable (fun m : Fin d → ℤ ↦
            if m ∈ euclidIntCubeBox d R then w m else (0 : ℝ)) :=
          summable_of_ne_finset_zero (s := euclidIntCubeBox d R) fun m hm ↦ by simp [hm]
        have hsum_in : (∑' m : Fin d → ℤ, if m ∈ euclidIntCubeBox d R then w m else 0) =
            ∑ m ∈ euclidIntCubeBox d R, w m := by
          rw [tsum_eq_sum (s := euclidIntCubeBox d R) fun m hm ↦ by simp [hm]]
          exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
        rw [← hsum_in, ← hfin.tsum_add hwtail_sum, h1]
      have hdist := hF (euclidIntCubeBox d R) hF_sub
      rw [Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hwsum.sum_le_tsum _ fun _ _ ↦ hw0 _))] at hdist
      linarith only [hsplit, hdist]
    refine ⟨(2 * (R : ℝ) + 4)⁻¹, by positivity, fun β hβ hβle x ↦ ?_⟩
    intro term
    have hinv_ge : 2 * (R : ℝ) + 4 ≤ β⁻¹ := by rw [le_inv_comm₀ (by positivity) hβ]; exact hβle
    have h1_le_inv : (1 : ℝ) ≤ β⁻¹ := by
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith only [hinv_ge, hR0]
    have hpoint : ∀ y : EuclideanSpace ℝ (Fin d), ‖g₀ y‖ ≤ w (euclidFloor y) := fun y ↦ by
      have h := hbound (y - euclidIntVec (euclidFloor y)) (sub_euclidFloor_mem_unitCubeIco y)
        (euclidFloor y)
      rwa [sub_add_cancel] at h
    have habs_floor : ∀ (v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
        |v j - (euclidFloor v j : ℝ)| ≤ 1 := fun v j ↦ by
      rw [euclidFloor_apply]
      exact abs_le.mpr ⟨by linarith [Int.floor_le (v j)], by linarith [Int.lt_floor_add_one (v j)]⟩
    have hdisj : ∀ (y : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ),
        n ≠ 0 → euclidFloor y ∈ euclidIntCubeBox d R →
          euclidFloor (y + β⁻¹ • euclidIntVec n) ∉ euclidIntCubeBox d R :=
      fun y n hn hyR hmem ↦ by
        have ⟨i, hi⟩ : ∃ i : Fin d, n i ≠ 0 := by
          by_contra hall; push Not at hall; exact hn (funext hall)
        have h1 : |(euclidFloor y i : ℝ)| ≤ (R : ℝ) := by
          have hb := mem_euclidIntCubeBox.mp hyR i
          exact abs_le.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
        have h2 : |(euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ)| ≤ (R : ℝ) := by
          have hb := mem_euclidIntCubeBox.mp hmem i
          exact abs_le.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
        have hni : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        have hfl1 : |(y i + β⁻¹ * (n i : ℝ)) -
            (euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ)| ≤ 1 := by
          simpa only [PiLp.add_apply, PiLp.smul_apply, euclidIntVec_apply, smul_eq_mul] using
            habs_floor (y + β⁻¹ • euclidIntVec n) i
        have hfl2 : |(euclidFloor y i : ℝ) - y i| ≤ 1 := by
          rw [abs_sub_comm]; exact habs_floor y i
        have hfl3 : |(euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ) - (euclidFloor y i : ℝ)| ≤
            2 * (R : ℝ) :=
          (abs_sub _ _).trans (by linarith only [h1, h2])
        have htri : |β⁻¹ * (n i : ℝ)| ≤ 2 * (R : ℝ) + 2 := by
          have ha := abs_add_three
            ((y i + β⁻¹ * (n i : ℝ)) - (euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ))
            ((euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ) - (euclidFloor y i : ℝ))
            ((euclidFloor y i : ℝ) - y i)
          rw [show (y i + β⁻¹ * (n i : ℝ)) - (euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ) +
            ((euclidFloor (y + β⁻¹ • euclidIntVec n) i : ℝ) - (euclidFloor y i : ℝ)) +
            ((euclidFloor y i : ℝ) - y i) = β⁻¹ * (n i : ℝ) by ring] at ha
          linarith only [ha, hfl1, hfl2, hfl3]
        have hbig : 2 * (R : ℝ) + 4 ≤ |β⁻¹ * (n i : ℝ)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hβ)]
          have hmul : β⁻¹ * 1 ≤ β⁻¹ * |(n i : ℝ)| :=
            mul_le_mul_of_nonneg_left hni (inv_pos.mpr hβ).le
          linarith only [hinv_ge, hmul]
        linarith only [htri, hbig]
    have hfin_bound : ∀ s : Finset (Fin d → ℤ), ∑ n ∈ s, term n ≤ ε := fun s ↦ by
      have hk_sum_x : ∀ n : Fin d → ℤ, Summable (fun k : Fin d → ℤ ↦
          ‖g₀ (x - α • euclidIntVec k)‖ *
            ‖g₀ (x + β⁻¹ • euclidIntVec n - α • euclidIntVec k)‖) := fun n ↦
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_left
            ((hpoint _).trans (hwsum.le_tsum _ fun _ _ ↦ hw0 _)) (norm_nonneg _))
          ((summable_norm_sub_smul_of_majorant_unitCubeIco hw0 hwsum hbound hα x).1.mul_right S)
      let s' : Finset (Fin d → ℤ) := s.filter (· ≠ 0)
      have h1 : ∑ n ∈ s, term n ≤ ∑ n ∈ s', ∑' k : Fin d → ℤ,
          ‖g₀ (x - α • euclidIntVec k)‖ *
            ‖g₀ (x + β⁻¹ • euclidIntVec n - α • euclidIntVec k)‖ := by
        rw [← Finset.sum_filter_ne_zero]
        have hsub : (s.filter fun n ↦ term n ≠ 0) ⊆ s' := fun n hn ↦ by
          simp only [Finset.mem_filter, s', term] at hn ⊢
          exact ⟨hn.1, fun h0 ↦ hn.2 (by simp [h0])⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by
          dsimp only [term]; split_ifs <;> positivity).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
        dsimp only [term]
        rw [ite_eq_right_iff.mpr fun h0 ↦ (hn0 h0).elim]
        have hk_norm : Summable (fun k : Fin d → ℤ ↦
            ‖star (g₀ (x - α • euclidIntVec k)) *
              g₀ (x + β⁻¹ • euclidIntVec n - α • euclidIntVec k)‖) :=
          (hk_sum_x n).congr fun k ↦ by rw [norm_mul, norm_star]
        exact (norm_tsum_le_tsum_norm hk_norm).trans_eq
          (tsum_congr fun k ↦ by rw [norm_mul, norm_star])
      have h2 : ∑ n ∈ s', ∑' k : Fin d → ℤ, ‖g₀ (x - α • euclidIntVec k)‖ *
            ‖g₀ (x + β⁻¹ • euclidIntVec n - α • euclidIntVec k)‖ =
          ∑' k : Fin d → ℤ, ‖g₀ (x - α • euclidIntVec k)‖ *
            ∑ n ∈ s', ‖g₀ (x - α • euclidIntVec k + β⁻¹ • euclidIntVec n)‖ := by
        rw [← Summable.tsum_finsetSum (fun n _ ↦ hk_sum_x n)]
        refine tsum_congr fun k ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sub_add_eq_add_sub]
      have hinner_all : ∀ y, ∑ n ∈ s', ‖g₀ (y + β⁻¹ • euclidIntVec n)‖ ≤ (2 ^ d : ℝ) * S :=
        fun y ↦ (Finset.sum_le_sum fun _ _ ↦ hpoint _).trans (by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using sum_comp_le_of_fiber_card_le s'
            (fun n ↦ euclidFloor (y + β⁻¹ • euclidIntVec n)) w hw0 hwsum
            (card_filter_euclidFloor_add_smul_le_two_pow h1_le_inv s' y))
      have hinner_in : ∀ y, euclidFloor y ∈ euclidIntCubeBox d R →
          ∑ n ∈ s', ‖g₀ (y + β⁻¹ • euclidIntVec n)‖ ≤ (2 ^ d : ℝ) * ∑' m, wtail m :=
        fun y hyR ↦ (Finset.sum_le_sum
          (g := fun n ↦ wtail (euclidFloor (y + β⁻¹ • euclidIntVec n))) fun n hn ↦ by
            have hnotR := hdisj y n (Finset.mem_filter.mp hn).2 hyR
            have hwt : wtail (euclidFloor (y + β⁻¹ • euclidIntVec n)) =
                w (euclidFloor (y + β⁻¹ • euclidIntVec n)) :=
              ite_eq_right_iff.mpr fun h ↦ (hnotR h).elim
            exact (hpoint _).trans_eq hwt.symm).trans (by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using sum_comp_le_of_fiber_card_le s'
            (fun n ↦ euclidFloor (y + β⁻¹ • euclidIntVec n)) wtail hwtail0 hwtail_sum
            (card_filter_euclidFloor_add_smul_le_two_pow h1_le_inv s' y))
      have houter_le : ∀ t : Finset (Fin d → ℤ),
          ∑ k ∈ t, ‖g₀ (x - α • euclidIntVec k)‖ *
            ∑ n ∈ s', ‖g₀ (x - α • euclidIntVec k + β⁻¹ • euclidIntVec n)‖ ≤ ε := fun t ↦ by
        let p : (Fin d → ℤ) → (Fin d → ℤ) := fun k ↦ euclidFloor (x - α • euclidIntVec k)
        have hcard_α : ∀ m : Fin d → ℤ, (t.filter fun k ↦ p k = m).card ≤ (⌊α⁻¹⌋₊ + 4) ^ d := by
          intro m; let t' : Finset (Fin d → ℤ) := t.image Neg.neg
          have hbij : (t.filter fun k ↦ p k = m).card =
              (t'.filter fun j ↦ euclidFloor (x + α • euclidIntVec j) = m).card := by
            refine Finset.card_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
              (fun j hj ↦ ?_)
            · simp only [Finset.mem_filter, t', Finset.mem_image, p] at hk ⊢
              exact ⟨⟨k, hk.1, rfl⟩,
                by simpa [euclidIntVec_neg, smul_neg, ← sub_eq_add_neg] using hk.2⟩
            · simp only [Finset.mem_filter, t', Finset.mem_image] at hj
              obtain ⟨⟨k, hk, rfl⟩, hfl⟩ := hj
              exact ⟨k, Finset.mem_filter.mpr ⟨hk, by
                simpa [p, euclidIntVec_neg, smul_neg, ← sub_eq_add_neg] using hfl⟩, rfl⟩
          rw [hbij]; exact card_filter_euclidFloor_add_smul_le hα t' x m
        have hterm_split : ∀ k : Fin d → ℤ,
            ‖g₀ (x - α • euclidIntVec k)‖ *
              ∑ n ∈ s', ‖g₀ (x - α • euclidIntVec k + β⁻¹ • euclidIntVec n)‖ ≤
            w (p k) * ((2 ^ d : ℝ) * ∑' m, wtail m) + wtail (p k) * ((2 ^ d : ℝ) * S) :=
          fun k ↦ by
            by_cases hkR : p k ∈ euclidIntCubeBox d R
            · exact (mul_le_mul (hpoint _) (hinner_in _ hkR)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hw0 _)).trans
                (le_add_of_nonneg_right (mul_nonneg (hwtail0 _) (by positivity)))
            · have hwt : wtail (p k) = w (p k) := ite_eq_right_iff.mpr fun h ↦ (hkR h).elim
              refine (mul_le_mul (hpoint _) (hinner_all _)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hw0 _)).trans ?_
              rw [hwt]
              exact le_add_of_nonneg_left (mul_nonneg (hw0 _) (mul_nonneg (by positivity)
                (tsum_nonneg hwtail0)))
        calc ∑ k ∈ t, ‖g₀ (x - α • euclidIntVec k)‖ *
              ∑ n ∈ s', ‖g₀ (x - α • euclidIntVec k + β⁻¹ • euclidIntVec n)‖
            ≤ ∑ k ∈ t, (w (p k) * ((2 ^ d : ℝ) * ∑' m, wtail m) +
                wtail (p k) * ((2 ^ d : ℝ) * S)) := Finset.sum_le_sum fun k _ ↦ hterm_split k
          _ = (∑ k ∈ t, w (p k)) * ((2 ^ d : ℝ) * ∑' m, wtail m) +
              (∑ k ∈ t, wtail (p k)) * ((2 ^ d : ℝ) * S) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ (Cα * S) * ((2 ^ d : ℝ) * ∑' m, wtail m) +
              (Cα * ∑' m, wtail m) * ((2 ^ d : ℝ) * S) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (sum_comp_le_of_fiber_card_le t p w hw0 hwsum hcard_α)
                  (mul_nonneg (by positivity) (tsum_nonneg hwtail0)))
                (mul_le_mul_of_nonneg_right
                  (sum_comp_le_of_fiber_card_le t p wtail hwtail0 hwtail_sum hcard_α)
                  (by positivity))
          _ = 2 * (Cα * (2 ^ d : ℝ) * S) * ∑' m, wtail m := by ring
          _ ≤ 2 * (Cα * (2 ^ d : ℝ) * S) * (ε / (2 * (Cα * (2 ^ d : ℝ) * S))) :=
              mul_le_mul_of_nonneg_left htail_w (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact h1.trans (h2.le.trans ((summable_of_sum_le (fun _ ↦ mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) houter_le).tsum_le_of_sum_le houter_le))
    have hsum_tail := summable_of_sum_le (fun n ↦ by dsimp only [term]; split_ifs <;> positivity)
      hfin_bound
    exact ⟨hsum_tail, hsum_tail.tsum_le_of_sum_le hfin_bound⟩

private lemma fiber_triple_summable {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : EuclideanSpace ℝ (Fin d))
    (c : (Fin d → ℤ) → ℂ) (hc : Summable (fun n : Fin d → ℤ ↦ ‖c n‖ ^ 2)) :
    Summable (fun knm : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) ↦
      ‖g₀ (β⁻¹ • (ξ + euclidIntVec knm.2.1) - α • euclidIntVec knm.1)‖ *
        ‖g₀ (β⁻¹ • (ξ + euclidIntVec knm.2.2) - α • euclidIntVec knm.1)‖ *
        (‖c knm.2.1‖ * ‖c knm.2.2‖)) := by
  let x : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun n ↦ β⁻¹ • (ξ + euclidIntVec n)
  have hrowβ : ∀ y, Summable (fun m : Fin d → ℤ ↦ ‖g₀ (y + β⁻¹ • euclidIntVec m)‖) ∧
      (∑' m : Fin d → ℤ, ‖g₀ (y + β⁻¹ • euclidIntVec m)‖) ≤
        (((⌊β⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m := fun y ↦ by
    simpa only [inv_inv] using
      summable_norm_add_smul_of_majorant_unitCubeIco hw0 hwsum hbound (inv_pos.mpr hβ) y
  have hrowα := summable_norm_sub_smul_of_majorant_unitCubeIco hw0 hwsum hbound hα
  let Cβ : ℝ := (((⌊β⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
  let Cα : ℝ := (((⌊α⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
  let f₁ : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) → ℝ := fun knm ↦
    ‖g₀ (x knm.2.1 - α • euclidIntVec knm.1)‖ * ‖g₀ (x knm.2.2 - α • euclidIntVec knm.1)‖ *
      ‖c knm.2.1‖ ^ 2
  have hpart1 : Summable f₁ := by
    let e : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ) ≃
        (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hcomp : Summable (fun p : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ) ↦
        ‖g₀ (x p.1.1 - α • euclidIntVec p.1.2)‖ * ‖g₀ (x p.2 - α • euclidIntVec p.1.2)‖ *
          ‖c p.1.1‖ ^ 2) := by
      refine (summable_prod_of_nonneg (fun _ ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _))).mpr
        ⟨fun nk ↦ ?_, ?_⟩
      · have hm := (hrowβ (β⁻¹ • ξ - α • euclidIntVec nk.2)).1
        refine (hm.mul_left
          (‖g₀ (x nk.1 - α • euclidIntVec nk.2)‖ * ‖c nk.1‖ ^ 2)).congr fun m ↦ ?_
        have hxm : x m - α • euclidIntVec nk.2 =
            β⁻¹ • ξ - α • euclidIntVec nk.2 + β⁻¹ • euclidIntVec m := by
          simp only [x, smul_add]; abel
        rw [hxm]; ring
      · have hnk_sum : Summable (fun nk : (Fin d → ℤ) × (Fin d → ℤ) ↦
            ‖g₀ (x nk.1 - α • euclidIntVec nk.2)‖ * ‖c nk.1‖ ^ 2) :=
          (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
            ⟨fun n ↦ (hrowα (x n)).1.mul_right (‖c n‖ ^ 2),
              Summable.of_nonneg_of_le
                (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
                (fun n ↦ by
                  dsimp only; rw [tsum_mul_right]
                  exact mul_le_mul_of_nonneg_right (hrowα (x n)).2 (sq_nonneg _))
                (hc.mul_left Cα)⟩
        refine Summable.of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (sq_nonneg _)) (fun nk ↦ ?_) (hnk_sum.mul_right Cβ)
        have hsum_m : (∑' m : Fin d → ℤ, ‖g₀ (x nk.1 - α • euclidIntVec nk.2)‖ *
            ‖g₀ (x m - α • euclidIntVec nk.2)‖ * ‖c nk.1‖ ^ 2) =
            (‖g₀ (x nk.1 - α • euclidIntVec nk.2)‖ * ‖c nk.1‖ ^ 2) *
              ∑' m : Fin d → ℤ,
                ‖g₀ (β⁻¹ • ξ - α • euclidIntVec nk.2 + β⁻¹ • euclidIntVec m)‖ := by
          rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
          have hxm : x m - α • euclidIntVec nk.2 =
              β⁻¹ • ξ - α • euclidIntVec nk.2 + β⁻¹ • euclidIntVec m := by
            simp only [x, smul_add]; abel
          rw [hxm]; ring
        rw [hsum_m]
        exact mul_le_mul_of_nonneg_left (hrowβ (β⁻¹ • ξ - α • euclidIntVec nk.2)).2
          (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    exact e.summable_iff.mp hcomp
  let f₂ : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) → ℝ := fun knm ↦
    ‖g₀ (x knm.2.1 - α • euclidIntVec knm.1)‖ * ‖g₀ (x knm.2.2 - α • euclidIntVec knm.1)‖ *
      ‖c knm.2.2‖ ^ 2
  have hpart2 : Summable f₂ := by
    let σ : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) ≃
        (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) :=
      { toFun := fun q ↦ (q.1, (q.2.2, q.2.1))
        invFun := fun q ↦ (q.1, (q.2.2, q.2.1))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    exact (σ.summable_iff.mpr hpart1).congr fun ⟨k, ⟨n, m⟩⟩ ↦ by
      simp only [f₁, f₂, σ, Function.comp_apply, Equiv.coe_fn_mk]; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun ⟨k, ⟨n, m⟩⟩ ↦ mul_le_add_sq_mul
      (‖g₀ (x n - α • euclidIntVec k)‖ * ‖g₀ (x m - α • euclidIntVec k)‖) ‖c n‖ ‖c m‖
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (hpart1.add hpart2)

private lemma hermitian_kernel_quad_bounds {ι : Type*} [DecidableEq ι] (G : ι → ι → ℂ)
    (D : ι → ℝ) (c : ι → ℂ) {S a b R : ℝ} (hc : Summable (fun n ↦ ‖c n‖ ^ 2))
    (hD_nonneg : ∀ n, 0 ≤ D n) (hD_bounds : ∀ n, a ≤ D n ∧ D n ≤ b)
    (hG_diag : ∀ n, G n n = (D n : ℂ)) (hG_symm : ∀ n m, ‖G m n‖ = ‖G n m‖)
    (hrow_G : ∀ n, Summable (fun m ↦ if n = m then (0 : ℝ) else ‖G n m‖) ∧
      (∑' m, if n = m then (0 : ℝ) else ‖G n m‖) ≤ R)
    (hnm_norm_sum : Summable (fun nm : ι × ι ↦ ‖c nm.1 * star (c nm.2) * G nm.1 nm.2‖))
    (hmain : (S : ℂ) = ∑' nm : ι × ι, c nm.1 * star (c nm.2) * G nm.1 nm.2) :
    (a - R) * (∑' n, ‖c n‖ ^ 2) ≤ S ∧ S ≤ (b + R) * (∑' n, ‖c n‖ ^ 2) := by
  let f_diag : ι × ι → ℂ := fun nm ↦ if nm.1 = nm.2 then c nm.1 * star (c nm.2) * G nm.1 nm.2 else 0
  let f_off : ι × ι → ℂ := fun nm ↦ if nm.1 = nm.2 then 0 else c nm.1 * star (c nm.2) * G nm.1 nm.2
  have hdiag_sum : Summable f_diag := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by dsimp only [f_diag]; split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl])
    hnm_norm_sum).of_norm
  have hoff_norm : Summable (fun nm : ι × ι ↦ ‖f_off nm‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by dsimp only [f_off]; split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl])
      hnm_norm_sum
  have hsplit_C : (∑' nm : ι × ι, c nm.1 * star (c nm.2) * G nm.1 nm.2) =
      (∑' nm, f_diag nm) + (∑' nm, f_off nm) := by
    rw [← hdiag_sum.tsum_add hoff_norm.of_norm]
    refine tsum_congr fun nm ↦ ?_; dsimp only [f_diag, f_off]; by_cases h : nm.1 = nm.2 <;> simp [h]
  have hdiag_real_sum : Summable (fun n ↦ ‖c n‖ ^ 2 * D n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hD_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_left (hD_bounds n).2 (sq_nonneg _)) (hc.mul_right b)
  have hdiag_eq : (∑' nm, f_diag nm) = ((∑' n, ‖c n‖ ^ 2 * D n : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hdiag_real_sum, hdiag_sum.tsum_prod]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_single n (fun m hm ↦ by simp [f_diag, Ne.symm hm])]
    simp only [f_diag, ↓reduceIte, Complex.ofRealCLM_apply, hG_diag n]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hoff_norm_le : ‖∑' nm, f_off nm‖ ≤ R * ∑' n, ‖c n‖ ^ 2 := by
    let f_abs : ι × ι → ℝ := fun nm ↦ if nm.1 = nm.2 then 0 else ‖c nm.1‖ * ‖c nm.2‖ * ‖G nm.1 nm.2‖
    have hnorm_eq : (fun nm ↦ ‖f_off nm‖) = f_abs := funext fun nm ↦ by
      dsimp only [f_off, f_abs]; split_ifs <;> simp
    have hoff_abs : Summable f_abs := hnorm_eq ▸ hoff_norm
    have hstep1 : ‖∑' nm, f_off nm‖ ≤ ∑' nm, f_abs nm :=
      (norm_tsum_le_tsum_norm hoff_norm).trans_eq (congrArg tsum hnorm_eq)
    let h₁_fn : ι × ι → ℝ := fun nm ↦ if nm.1 = nm.2 then 0 else ‖c nm.1‖ ^ 2 * ‖G nm.1 nm.2‖
    have hrow_h₁ : ∀ n, (∑' m, h₁_fn (n, m)) ≤ ‖c n‖ ^ 2 * R := fun n ↦ by
      have : (∑' m, h₁_fn (n, m)) = ‖c n‖ ^ 2 * ∑' m, if n = m then (0 : ℝ) else ‖G n m‖ := by
        rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; dsimp only [h₁_fn]; split_ifs <;> ring
      rw [this]; exact mul_le_mul_of_nonneg_left (hrow_G n).2 (sq_nonneg _)
    have hhalf1 : Summable h₁_fn :=
      (summable_prod_of_nonneg (fun _ ↦ by dsimp only [h₁_fn]; split_ifs <;> positivity)).mpr
        ⟨fun n ↦ ((hrow_G n).1.mul_left (‖c n‖ ^ 2)).congr fun m ↦ by
            dsimp only [h₁_fn]; split_ifs <;> ring,
          Summable.of_nonneg_of_le
            (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp only [h₁_fn]; split_ifs <;> positivity)
            hrow_h₁ (hc.mul_right R)⟩
    let h₂_fn : ι × ι → ℝ := fun nm ↦ if nm.1 = nm.2 then 0 else ‖c nm.2‖ ^ 2 * ‖G nm.1 nm.2‖
    have hhalf2 : Summable h₂_fn :=
      ((Equiv.prodComm ι ι).summable_iff.mpr hhalf1).congr fun ⟨n, m⟩ ↦ by
        simp only [h₁_fn, h₂_fn, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
          hG_symm n m]
        by_cases h : n = m <;> simp [h, eq_comm]
    have hsum_half1 : (∑' nm, h₁_fn nm) ≤ R * ∑' n, ‖c n‖ ^ 2 := by
      rw [hhalf1.tsum_prod, ← tsum_mul_left]
      exact ((summable_prod_of_nonneg (fun _ ↦ by dsimp only [h₁_fn]; split_ifs <;> positivity)).mp
        hhalf1).2.tsum_le_tsum (fun n ↦ by rw [mul_comm R]; exact hrow_h₁ n) (hc.mul_left R)
    have hsum_half2 : (∑' nm, h₂_fn nm) = ∑' nm, h₁_fn nm := by
      rw [← (Equiv.prodComm ι ι).tsum_eq h₁_fn]
      refine tsum_congr fun ⟨n, m⟩ ↦ ?_
      simp only [h₁_fn, h₂_fn, Equiv.prodComm_apply, Prod.swap_prod_mk, hG_symm n m]
      by_cases h : n = m <;> simp [h, eq_comm]
    refine hstep1.trans ((hoff_abs.tsum_le_tsum (fun nm ↦ by
      dsimp only [f_abs, h₁_fn, h₂_fn]; split_ifs
      · simp
      · exact mul_le_half_sq_add_half_sq_mul ‖c nm.1‖ ‖c nm.2‖ ‖G nm.1 nm.2‖ (norm_nonneg _))
      ((hhalf1.mul_left (1 / 2)).add (hhalf2.mul_left (1 / 2)))).trans ?_)
    have hlin : (∑' nm, ((1 / 2) * h₁_fn nm + (1 / 2) * h₂_fn nm)) =
        (1 / 2) * (∑' nm, h₁_fn nm) + (1 / 2) * (∑' nm, h₁_fn nm) := by
      rw [Summable.tsum_add (hhalf1.mul_left _) (hhalf2.mul_left _),
        tsum_mul_left, tsum_mul_left, hsum_half2]
    linarith only [hlin, hsum_half1]
  have hre : S = (∑' n, ‖c n‖ ^ 2 * D n) + (∑' nm, f_off nm).re := by
    have h := congrArg Complex.re (hmain.trans (hsplit_C.trans (by rw [hdiag_eq])))
    simpa only [Complex.ofReal_re, Complex.add_re] using h
  have hdiag_lo : a * ∑' n, ‖c n‖ ^ 2 ≤ ∑' n, ‖c n‖ ^ 2 * D n := by
    rw [← tsum_mul_left]
    exact (hc.mul_left a).tsum_le_tsum (fun n ↦ by
      rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (hD_bounds n).1 (sq_nonneg _))
      hdiag_real_sum
  have hdiag_hi : (∑' n, ‖c n‖ ^ 2 * D n) ≤ b * ∑' n, ‖c n‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact hdiag_real_sum.tsum_le_tsum (fun n ↦ by
      rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (hD_bounds n).2 (sq_nonneg _))
      (hc.mul_left b)
  obtain ⟨hre_lo, hre_hi⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans hoff_norm_le)
  exact ⟨by linarith only [hre, hdiag_lo, hre_lo], by linarith only [hre, hdiag_hi, hre_hi]⟩

private lemma fiber_walnut_bounds {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {α β a b R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ξ : EuclideanSpace ℝ (Fin d)) (c : (Fin d → ℤ) → ℂ)
    (hc : Summable (fun n : Fin d → ℤ ↦ ‖c n‖ ^ 2))
    (hdiag : ∀ n : Fin d → ℤ,
      a ≤ (∑' k : Fin d → ℤ, ‖g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k)‖ ^ 2) ∧
      (∑' k : Fin d → ℤ, ‖g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k)‖ ^ 2) ≤ b)
    (hoff : ∀ n : Fin d → ℤ,
      let term : (Fin d → ℤ) → ℝ := fun m ↦ if m = 0 then 0 else
        ‖∑' k : Fin d → ℤ, star (g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k)) *
          g₀ (β⁻¹ • (ξ + euclidIntVec n) + β⁻¹ • euclidIntVec m - α • euclidIntVec k)‖
      Summable term ∧ (∑' m, term m) ≤ R) :
    let S : ℝ := ∑' k : Fin d → ℤ,
      ‖∑' n : Fin d → ℤ, star (g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k)) * c n‖ ^ 2
    (a - R) * (∑' n : Fin d → ℤ, ‖c n‖ ^ 2) ≤ S ∧
      S ≤ (b + R) * (∑' n : Fin d → ℤ, ‖c n‖ ^ 2) := by
  classical
  intro S
  let x : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun n ↦ β⁻¹ • (ξ + euclidIntVec n)
  let G : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun n m ↦
    ∑' k : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * g₀ (x m - α • euclidIntVec k)
  have hx_shift : ∀ n m : Fin d → ℤ, x m = x n + β⁻¹ • euclidIntVec (m - n) := fun n m ↦ by
    simp only [x, euclidIntVec_sub, smul_add, smul_sub]; abel
  have hrowβ : ∀ y, Summable (fun n : Fin d → ℤ ↦ ‖g₀ (y + β⁻¹ • euclidIntVec n)‖) ∧
      (∑' n : Fin d → ℤ, ‖g₀ (y + β⁻¹ • euclidIntVec n)‖) ≤
        (((⌊β⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m := fun y ↦ by
    simpa only [inv_inv] using
      summable_norm_add_smul_of_majorant_unitCubeIco hw0 hwsum hbound (inv_pos.mpr hβ) y
  have hrowα := summable_norm_sub_smul_of_majorant_unitCubeIco hw0 hwsum hbound hα
  let Cβ : ℝ := (((⌊β⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m, w m
  have hg₀_le : ∀ y, ‖g₀ y‖ ≤ Cβ := fun y ↦ by
    simpa only [euclidIntVec_zero, smul_zero, add_zero] using
      ((hrowβ y).1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans (hrowβ y).2
  have htriple := fiber_triple_summable hw0 hwsum hbound hα hβ ξ c hc
  let F : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) → ℂ := fun ⟨k, ⟨n, m⟩⟩ ↦
    (star (g₀ (x n - α • euclidIntVec k)) * c n) *
      star (star (g₀ (x m - α • euclidIntVec k)) * c m)
  have hF_norm : ∀ p, ‖F p‖ = ‖g₀ (x p.2.1 - α • euclidIntVec p.1)‖ *
      ‖g₀ (x p.2.2 - α • euclidIntVec p.1)‖ * (‖c p.2.1‖ * ‖c p.2.2‖) := fun ⟨k, ⟨n, m⟩⟩ ↦ by
    simp only [F, norm_mul, norm_star]; ring
  have hF_sum : Summable F := (htriple.congr fun p ↦ (hF_norm p).symm).of_norm
  have hinner_k : ∀ k : Fin d → ℤ,
      ((‖∑' n : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * c n‖ ^ 2 : ℝ) : ℂ) =
      ∑' nm : (Fin d → ℤ) × (Fin d → ℤ), F (k, nm) := fun k ↦ by
    have hsn : Summable (fun n : Fin d → ℤ ↦ ‖star (g₀ (x n - α • euclidIntVec k)) * c n‖) := by
      have ha1 : Summable (fun n : Fin d → ℤ ↦ ‖star (g₀ (x n - α • euclidIntVec k))‖) := by
        simpa only [norm_star, show ∀ n, x n - α • euclidIntVec k =
            β⁻¹ • ξ - α • euclidIntVec k + β⁻¹ • euclidIntVec n from
          fun n ↦ by simp only [x, smul_add]; abel] using (hrowβ (β⁻¹ • ξ - α • euclidIntVec k)).1
      have hsc : Summable (fun n : Fin d → ℤ ↦
          ‖star (g₀ (x n - α • euclidIntVec k))‖ * ‖c n‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (fun n ↦ mul_le_mul_of_nonneg_right (by rw [norm_star]; exact hg₀_le _) (sq_nonneg _))
          (hc.mul_left Cβ)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (ha1.add hsc)
      rw [norm_mul]
      exact mul_le_one_add_sq_mul ‖star (g₀ (x n - α • euclidIntVec k))‖ ‖c n‖ (norm_nonneg _)
    have hsm : Summable (fun m : Fin d → ℤ ↦
        ‖star (star (g₀ (x m - α • euclidIntVec k)) * c m)‖) :=
      hsn.congr fun m ↦ (norm_star _).symm
    have hsq : ((‖∑' n : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * c n‖ ^ 2 : ℝ) : ℂ) =
        (∑' n : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * c n) *
          star (∑' m : Fin d → ℤ, star (g₀ (x m - α • euclidIntVec k)) * c m) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq, Complex.star_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    simp only [Complex.conjCLE_apply, ← Complex.star_def]
    exact tsum_mul_tsum_of_summable_norm hsn hsm
  have hsum_k : Summable (fun k : Fin d → ℤ ↦
      ‖∑' n : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * c n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp htriple).2
    have hle := norm_tsum_le_tsum_norm (hF_sum.prod_factor k).norm
    have hnorm_lhs : ‖((‖∑' n : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * c n‖ ^ 2 : ℝ) :
        ℂ)‖ = ‖∑' n : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) * c n‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← hnorm_lhs, hinner_k k]; exact hle.trans_eq (tsum_congr fun nm ↦ hF_norm (k, nm))
  let τ : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ) ≃
      (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) :=
    { toFun := fun p ↦ (p.2, p.1)
      invFun := fun q ↦ (q.2, q.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmain_complex : (S : ℂ) =
      ∑' nm : (Fin d → ℤ) × (Fin d → ℤ), c nm.1 * star (c nm.2) * G nm.1 nm.2 := by
    let F' : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ) → ℂ := F ∘ τ
    have hF'_sum : Summable F' := τ.summable_iff.mpr hF_sum
    dsimp only [S]
    rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hsum_k]
    simp_rw [Complex.ofRealCLM_apply, hinner_k]
    rw [← hF_sum.tsum_prod, ← τ.tsum_eq F]
    change (∑' p, F' p) = _
    rw [hF'_sum.tsum_prod]
    refine tsum_congr fun ⟨n, m⟩ ↦ ?_
    simp only [F', F, τ, Function.comp_apply, Equiv.coe_fn_mk, G, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by simp only [star_mul, star_star]; ring
  have hnm_norm_sum : Summable (fun nm : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖c nm.1 * star (c nm.2) * G nm.1 nm.2‖) := by
    let T : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) → ℝ := fun knm ↦
      ‖g₀ (x knm.2.1 - α • euclidIntVec knm.1)‖ *
        ‖g₀ (x knm.2.2 - α • euclidIntVec knm.1)‖ * (‖c knm.2.1‖ * ‖c knm.2.2‖)
    let T' : ((Fin d → ℤ) × (Fin d → ℤ)) × (Fin d → ℤ) → ℝ := T ∘ τ
    have hT'_sum : Summable T' := τ.summable_iff.mpr htriple
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨n, m⟩ ↦ ?_)
      ((summable_prod_of_nonneg (f := T')
        (fun p ↦ by dsimp only [T', T, Function.comp_apply]; positivity)).mp hT'_sum).2
    simp only [G, norm_mul, norm_star]
    have hk_sum : Summable (fun k : Fin d → ℤ ↦
        ‖star (g₀ (x n - α • euclidIntVec k)) * g₀ (x m - α • euclidIntVec k)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hg₀_le _) (norm_nonneg _))
        ((hrowα (x n)).1.mul_right Cβ)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hk_sum) (by positivity)).trans_eq ?_
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    simp only [T', T, τ, Function.comp_apply, Equiv.coe_fn_mk, norm_mul, norm_star]; ring
  have hG_diag : ∀ n : Fin d → ℤ,
      G n n = ((∑' k : Fin d → ℤ, ‖g₀ (x n - α • euclidIntVec k)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    have hk_sq : Summable (fun k : Fin d → ℤ ↦ ‖g₀ (x n - α • euclidIntVec k)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by rw [sq]; exact mul_le_mul_of_nonneg_left (hg₀_le _) (norm_nonneg _))
        ((hrowα (x n)).1.mul_right Cβ)
    dsimp only [G]
    rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hk_sq]
    exact tsum_congr fun k ↦ by
      rw [Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hG_symm : ∀ n m : Fin d → ℤ, ‖G m n‖ = ‖G n m‖ := fun n m ↦ by
    have : G m n = star (G n m) := by
      simp only [G, Complex.star_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
      exact tsum_congr fun k ↦ by
        simp only [Complex.conjCLE_apply, ← Complex.star_def, star_mul, star_star, mul_comm]
    rw [this, norm_star]
  have hrow_G : ∀ n : Fin d → ℤ,
      Summable (fun m : Fin d → ℤ ↦ if n = m then (0 : ℝ) else ‖G n m‖) ∧
      (∑' m : Fin d → ℤ, if n = m then (0 : ℝ) else ‖G n m‖) ≤ R := fun n ↦ by
    let σ : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subRight n
    have hfun : (fun m : Fin d → ℤ ↦ if n = m then (0 : ℝ) else ‖G n m‖) =
        (fun p : Fin d → ℤ ↦ if p = 0 then (0 : ℝ) else
          ‖∑' k : Fin d → ℤ, star (g₀ (x n - α • euclidIntVec k)) *
            g₀ (x n + β⁻¹ • euclidIntVec p - α • euclidIntVec k)‖) ∘ σ := by
      ext m; simp only [Function.comp_apply, σ, Equiv.subRight_apply, sub_eq_zero]
      by_cases hnm : n = m
      · subst hnm; simp
      · simp only [hnm, Ne.symm hnm, ↓reduceIte, G, hx_shift n m]
    rw [hfun]; exact ⟨σ.summable_iff.mpr (hoff n).1, (σ.tsum_eq _).le.trans (hoff n).2⟩
  exact hermitian_kernel_quad_bounds G
    (fun n ↦ ∑' k : Fin d → ℤ, ‖g₀ (x n - α • euclidIntVec k)‖ ^ 2) c hc
    (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hdiag hG_diag hG_symm hrow_G hnm_norm_sum
    hmain_complex

/-- **Walnut's Multidimensional Gabor Frame Theorem** (Walnut 1992; Gröchenig, *Foundations of
Time-Frequency Analysis*, Theorem 6.5.2): if `g ∈ W(L∞, ℓ¹)(ℝᵈ)`, `α > 0`, `a > 0`, and the
periodized squared window `∑' k, ‖g (x - α • k)‖²` is essentially bounded between `a` and `b`,
then there exists `β₀ > 0` such that for every `0 < β ≤ β₀`, the Gabor system
`{M_{β m} T_{α k} g}_{(k, m) ∈ ℤᵈ × ℤᵈ}` is a Hilbert frame of `L²(ℝᵈ, ℂ)`. -/
theorem exists_gaborFrame_of_memEuclidWienerSpace {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hbounds : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      a ≤ (∑' k : Fin d → ℤ, ‖g (x - α • euclidIntVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g (x - α • euclidIntVec k)‖ ^ 2) ≤ b) :
    ∃ β₀ > 0, ∀ β : ℝ, 0 < β → β ≤ β₀ →
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun km : (Fin d → ℤ) × (Fin d → ℤ) ↦
          euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
            (hg.memLp_two.toLp g)) A B := by
  obtain ⟨g₀, w, hg₀_meas, hg₀_ae, hw0, hwsum, hbound⟩ := hg.exists_ae_eq_majorant_unitCubeIco
  let hg₀ : MemEuclidWienerSpace g₀ :=
    memEuclidWienerSpace_of_majorant_unitCubeIco hg₀_meas.aestronglyMeasurable hw0 hwsum hbound
  have htoLp : hg.memLp_two.toLp g = hg₀.memLp_two.toLp g₀ :=
    Lp.ext ((hg.memLp_two.coeFn_toLp.trans hg₀_ae.symm).trans hg₀.memLp_two.coeFn_toLp.symm)
  have hbounds₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      a ≤ (∑' k : Fin d → ℤ, ‖g₀ (x - α • euclidIntVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g₀ (x - α • euclidIntVec k)‖ ^ 2) ≤ b := by
    filter_upwards [hbounds, eventually_countable_forall.mpr fun k ↦
      (measurePreserving_sub_right volume (α • euclidIntVec k)).quasiMeasurePreserving.ae_eq_comp
        hg₀_ae] with x hx hxeq
    have hxeq' : ∀ k : Fin d → ℤ,
        g (x - α • euclidIntVec k) = g₀ (x - α • euclidIntVec k) := fun k ↦ (hxeq k).symm
    simpa only [hxeq'] using hx
  obtain ⟨β₀, hβ₀, htail⟩ := walnut_offdiag_tail_bound hw0 hwsum hbound hα (half_pos ha)
  refine ⟨β₀, hβ₀, fun β hβ hβle ↦ ?_⟩
  obtain ⟨w', hw'0, hw'sum, hh_bound⟩ := exists_majorant_inv_smul_unitCubeIco hw0 hwsum hbound hβ
  let h : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ g₀ (β⁻¹ • x)
  have hh_meas : Measurable h := hg₀_meas.comp (measurable_const_smul β⁻¹)
  let hh : MemEuclidWienerSpace h :=
    memEuclidWienerSpace_of_majorant_unitCubeIco hh_meas.aestronglyMeasurable hw'0 hw'sum hh_bound
  obtain ⟨_, _, hM⟩ := fibered_parseval_euclid_one hh_meas hw'0 hw'sum hh_bound (mul_pos hα hβ)
  let D := Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ β⁻¹ (inv_ne_zero hβ.ne')
  have hab : a ≤ b := let ⟨_, hx⟩ := hbounds₀.exists; hx.1.trans hx.2
  refine ⟨β⁻¹ ^ d * (a - a / 2), β⁻¹ ^ d * (b + a / 2), InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨mul_pos (pow_pos (inv_pos.mpr hβ) d) (by linarith only [ha]),
      mul_le_mul_of_nonneg_left (by linarith only [ha, hab]) (pow_nonneg (inv_nonneg.mpr hβ.le) d),
      fun f ↦ ?_⟩⟩
  rw [htoLp]; simp_rw [dilate_inner_gabor_sq hg₀ hβ hh f]
  obtain ⟨hsum_Df, _, hint_Df, heq_Df⟩ := hM (D f)
  obtain ⟨hfib_sum, hfib_int_able, hfib_int⟩ := fiber_l2_decomp_euclid (D f)
  have hdiag_ae : ∀ᵐ ξ ∂(volume.restrict (unitCubeIco d)), ∀ n : Fin d → ℤ,
      a ≤ (∑' k : Fin d → ℤ, ‖g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k)‖ ^ 2) ≤ b :=
    eventually_countable_forall.mpr fun n ↦
      ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')).comp
        (quasiMeasurePreserving_add_restrict_unitCubeIco (euclidIntVec n))).ae_eq_comp
        (by simpa [Filter.EventuallyEq] using hbounds₀ :
          (fun x ↦ a ≤ (∑' k : Fin d → ℤ, ‖g₀ (x - α • euclidIntVec k)‖ ^ 2) ∧
            (∑' k : Fin d → ℤ, ‖g₀ (x - α • euclidIntVec k)‖ ^ 2) ≤ b) =ᵐ[volume] fun _ ↦ True) |>
      fun hp ↦ hp.mono fun _ hξ ↦ by simpa using hξ
  have hpw_bounds := (hfib_sum.and hdiag_ae).mono fun ξ ⟨hξ_sum, hξ_diag⟩ ↦ by
    have harg : ∀ k n : Fin d → ℤ, h (ξ + euclidIntVec n - (α * β) • euclidIntVec k) =
        g₀ (β⁻¹ • (ξ + euclidIntVec n) - α • euclidIntVec k) := fun _ _ ↦ by
      simp only [h, smul_sub, smul_smul, show β⁻¹ * (α * β) = α by field_simp [hβ.ne']]
    simpa only [← harg] using fiber_walnut_bounds hw0 hwsum hbound hα hβ ξ
      (fun n ↦ (D f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ + euclidIntVec n)) hξ_sum hξ_diag
      (fun n ↦ htail β hβ hβle (β⁻¹ • (ξ + euclidIntVec n)))
  refine ⟨hsum_Df.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hβ.le) d)
    rw [heq_Df, show ‖f‖ = ‖D f‖ from (D.norm_map f).symm, ← hfib_int, ← integral_const_mul]
    exact integral_mono_ae (hfib_int_able.const_mul _) hint_Df
      (hpw_bounds.mono fun _ hp ↦ by dsimp only; exact hp.1)
  · rw [tsum_mul_left, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hβ.le) d)
    rw [heq_Df, show ‖f‖ = ‖D f‖ from (D.norm_map f).symm, ← hfib_int, ← integral_const_mul]
    exact integral_mono_ae hint_Df (hfib_int_able.const_mul _)
      (hpw_bounds.mono fun _ hp ↦ by dsimp only; exact hp.2)

/-- Set-indexed corollary of Walnut's multidimensional Gabor frame theorem over the separable
time-frequency lattice `ℒ = (α ℤᵈ) × (β ℤᵈ) ⊆ ℝᵈ × ℝᵈ`. -/
theorem exists_gaborSetFrame_of_memEuclidWienerSpace {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hbounds : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      a ≤ (∑' k : Fin d → ℤ, ‖g (x - α • euclidIntVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g (x - α • euclidIntVec k)‖ ^ 2) ≤ b) :
    ∃ β₀ > 0, ∀ β : ℝ, 0 < β → β ≤ β₀ →
      let ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        {z | (∃ k : Fin d → ℤ, z.1 = α • euclidIntVec k) ∧
          (∃ m : Fin d → ℤ, z.2 = β • euclidIntVec m)}
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun z : ↥ℒ ↦ euclidTimeFreqShiftLp z.val.1 z.val.2 (hg.memLp_two.toLp g)) A B := by
  obtain ⟨β₀, hβ₀, hframe⟩ := exists_gaborFrame_of_memEuclidWienerSpace hg hα ha hbounds
  refine ⟨β₀, hβ₀, fun β hβ hβle ↦ ?_⟩
  obtain ⟨A, B, hf⟩ := hframe β hβ hβle
  let ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | (∃ k : Fin d → ℤ, z.1 = α • euclidIntVec k) ∧
      (∃ m : Fin d → ℤ, z.2 = β • euclidIntVec m)}
  let φ : (Fin d → ℤ) × (Fin d → ℤ) → ↥ℒ := fun km ↦
    ⟨(α • euclidIntVec km.1, β • euclidIntVec km.2), ⟨⟨km.1, rfl⟩, ⟨km.2, rfl⟩⟩⟩
  have hφ_bij : Function.Bijective φ :=
    ⟨fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h ↦ Prod.ext
        (euclidIntVec_injective
          (smul_right_injective _ hα.ne' (congrArg (fun z : ↥ℒ ↦ z.val.1) h)))
        (euclidIntVec_injective
          (smul_right_injective _ hβ.ne' (congrArg (fun z : ↥ℒ ↦ z.val.2) h))),
      fun ⟨⟨_, _⟩, ⟨⟨k, hk⟩, ⟨m, hm⟩⟩⟩ ↦ ⟨(k, m), Subtype.ext (Prod.ext hk.symm hm.symm)⟩⟩
  let σ : ↥ℒ ≃ (Fin d → ℤ) × (Fin d → ℤ) := (Equiv.ofBijective φ hφ_bij).symm
  refine ⟨A, B, ?_⟩
  have hcomp : (fun z : ↥ℒ ↦ euclidTimeFreqShiftLp z.val.1 z.val.2 (hg.memLp_two.toLp g)) =
      (fun km : (Fin d → ℤ) × (Fin d → ℤ) ↦
        euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
          (hg.memLp_two.toLp g)) ∘ σ := funext fun z ↦ by
    have hφσ : φ (σ z) = z := (Equiv.ofBijective φ hφ_bij).apply_symm_apply z
    simp only [Function.comp_apply]; conv_lhs => rw [← hφσ]
  rw [hcomp]; exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff σ).mpr hf

/-! ### 3. Concrete unit-cube witness on `ℝ²` and overspaced non-frame sharpness -/

/-- Non-degenerate 2D witness instantiating `exists_gaborFrame_of_memEuclidWienerSpace` on the
unit-square indicator `1_{[0, 1]^2}` with translation step `α = 1`. -/
theorem exists_gaborFrame_indicator_unitCube_finTwo :
    ∃ β₀ > 0, ∀ β : ℝ, 0 < β → β ≤ β₀ →
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun km : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
          euclidTimeFreqShiftLp ((1 : ℝ) • euclidIntVec km.1) (β • euclidIntVec km.2)
            ((memEuclidWienerSpace_indicator_unitCube 2).memLp_two.toLp
              ((euclidUnitCubeIcc 2).indicator (fun _ ↦ (1 : ℂ))))) A B := by
  have hg := memEuclidWienerSpace_indicator_unitCube 2
  have hae : (unitCubeIco 2).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      (euclidUnitCubeIcc 2).indicator (fun _ ↦ (1 : ℂ)) := by
    rw [euclidUnitCubeIcc_eq_unitCube]
    exact indicator_ae_eq_of_ae_eq_set (unitCubeIco_ae_eq_unitCube 2)
  refine exists_gaborFrame_of_memEuclidWienerSpace hg zero_lt_one zero_lt_one (b := 1) ?_
  filter_upwards [eventually_countable_forall.mpr fun k ↦
    (measurePreserving_sub_right volume
      ((1 : ℝ) • euclidIntVec k)).quasiMeasurePreserving.ae_eq_comp hae] with x hx
  have hx' : ∀ k : Fin 2 → ℤ,
      (unitCubeIco 2).indicator (fun _ ↦ (1 : ℂ)) (x - euclidIntVec k) =
      (euclidUnitCubeIcc 2).indicator (fun _ ↦ (1 : ℂ)) (x - (1 : ℝ) • euclidIntVec k) :=
    fun k ↦ by simpa only [Function.comp_apply, one_smul] using hx k
  simp_rw [← hx']
  have hsum_one : ∑' k : Fin 2 → ℤ,
      ‖(unitCubeIco 2).indicator (fun _ ↦ (1 : ℂ)) (x - euclidIntVec k)‖ ^ 2 = 1 := by
    rw [tsum_eq_single (euclidFloor x)]
    · simp [sub_euclidFloor_mem_unitCubeIco x]
    · intro k hk
      have hnot : x - euclidIntVec k ∉ unitCubeIco 2 := fun hmem ↦ hk (by
        ext i; have hki := (mem_unitCubeIco_iff.mp hmem) i
        simp only [PiLp.sub_apply, euclidIntVec_apply, Set.mem_Ico] at hki
        exact (euclidFloor_apply x i ▸ Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm)
      simp [Set.indicator_of_notMem hnot]
  rw [hsum_one]; exact ⟨le_rfl, le_rfl⟩

/-- Sharpness of the essential lower-bound hypothesis in Walnut's Gabor frame theorem: in
dimension `d ≥ 1`, although `1_{[0, 1]^d} ∈ W(L∞, ℓ¹)(ℝᵈ)`, for any overspaced translation step
`α > 1`, any modulation step `β : ℝ`, and any bounds `A B : ℝ`, the Gabor system
`{M_{β m} T_{α k} 1_{[0, 1]^d}}` is not a Hilbert frame of `L²(ℝᵈ, ℂ)`. -/
theorem not_isHilbertFrame_indicator_unitCube_of_one_lt {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 1 < α) (β A B : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun km : (Fin d → ℤ) × (Fin d → ℤ) ↦
        euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
          ((memEuclidWienerSpace_indicator_unitCube d).memLp_two.toLp
            ((euclidUnitCubeIcc d).indicator (fun _ ↦ (1 : ℂ))))) A B := by
  intro hframe
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let r : ℝ := (min α 2 - 1) / 2
  have hmin_gt : 1 < min α 2 := lt_min hα one_lt_two
  have hr : 0 < r := by dsimp only [r]; linarith only [hmin_gt]
  have hr_top : 1 + 2 * r ≤ α := by
    have hle := min_le_left α 2; dsimp only [r]; linarith only [hle]
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1 + r / 2)
  let U : Set (EuclideanSpace ℝ (Fin d)) := a +ᵥ (r • unitCubeIco d)
  have hU_eq : U = (fun x : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • (x - a)) ⁻¹' unitCubeIco d := by
    ext x
    simp only [U, Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', show -a + x = x - a by abel]
  have hU_meas : MeasurableSet U :=
    hU_eq ▸ ((measurable_id.sub_const a).const_smul r⁻¹) (measurableSet_unitCubeIco d)
  have hU_vol : volume U = ENNReal.ofReal (r ^ d) := by
    dsimp only [U]
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin,
      volume_unitCubeIco, mul_one]
  have hf_mem : MemLp (U.indicator fun _ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 hU_meas.nullMeasurableSet 1
      (Or.inr (hU_vol ▸ ENNReal.ofReal_ne_top))
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hf_mem.toLp (U.indicator fun _ ↦ (1 : ℂ))
  have hf_ne_zero : f ≠ 0 := fun hf0 ↦ by
    have hae0 : U.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
      hf_mem.coeFn_toLp.symm.trans
        (by rw [show hf_mem.toLp _ = f from rfl, hf0]; exact Lp.coeFn_zero ℂ 2 volume)
    have hnull := ae_iff.mp hae0
    have hset : {x : EuclideanSpace ℝ (Fin d) |
        ¬U.indicator (fun _ ↦ (1 : ℂ)) x = (0 : EuclideanSpace ℝ (Fin d) → ℂ) x} = U := by
      ext x; by_cases hx : x ∈ U <;> simp [hx]
    rw [hset] at hnull
    exact (hU_vol ▸ ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne' hnull
  have hinner_zero : ∀ km : (Fin d → ℤ) × (Fin d → ℤ),
      ⟪euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
        ((memEuclidWienerSpace_indicator_unitCube d).memLp_two.toLp
          ((euclidUnitCubeIcc d).indicator (fun _ ↦ (1 : ℂ)))), f⟫_ℂ = 0 := fun km ↦ by
    rw [L2.inner_def]
    have hae_zero : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪(euclidTimeFreqShiftLp (α • euclidIntVec km.1) (β • euclidIntVec km.2)
          ((memEuclidWienerSpace_indicator_unitCube d).memLp_two.toLp
            ((euclidUnitCubeIcc d).indicator (fun _ ↦ (1 : ℂ)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) x,
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
      filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp (α • euclidIntVec km.1)
          (β • euclidIntVec km.2) (memEuclidWienerSpace_indicator_unitCube d).memLp_two,
        hf_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxU : x ∈ U
      · have hx_pre : r⁻¹ • (x - a) ∈ unitCubeIco d := by rwa [hU_eq] at hxU
        let i₀ : Fin d := ⟨0, hd⟩
        have hi₀ := (mem_unitCubeIco_iff.mp hx_pre) i₀
        simp only [a, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Set.mem_Ico] at hi₀
        have hx_lo : 1 < x i₀ := by
          have h0 : 0 ≤ x i₀ - (1 + r / 2) := by
            have hm := mul_nonneg hr.le hi₀.1
            rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hm
          linarith only [h0, hr]
        have hx_hi : x i₀ < α := by
          have h1 : x i₀ - (1 + r / 2) < r := by
            have hm := mul_lt_mul_of_pos_left hi₀.2 hr
            rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at hm
          linarith only [h1, hr, hr_top]
        have hnot_cube : x - α • euclidIntVec km.1 ∉ euclidUnitCubeIcc d := fun hmem ↦ by
          have hc := mem_euclidUnitCubeIcc.mp hmem i₀
          simp only [PiLp.sub_apply, PiLp.smul_apply, euclidIntVec_apply, smul_eq_mul,
            Set.mem_Icc] at hc
          by_cases hk0 : km.1 i₀ ≤ 0
          · have hkR : (km.1 i₀ : ℝ) ≤ 0 := by exact_mod_cast hk0
            have hle0 : α * (km.1 i₀ : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hkR
            linarith only [hc.2, hx_lo, hle0]
          · have hk1 : 1 ≤ km.1 i₀ := by omega
            have hkR : (1 : ℝ) ≤ (km.1 i₀ : ℝ) := by exact_mod_cast hk1
            have hgeα : α * 1 ≤ α * (km.1 i₀ : ℝ) := mul_le_mul_of_nonneg_left hkR hα_pos.le
            linarith only [hc.1, hx_hi, hgeα]
        simp [euclidTimeFreqShiftFun_apply, Set.indicator_of_notMem hnot_cube]
      · simp [Set.indicator_of_notMem hxU]
    rw [integral_congr_ae hae_zero, integral_zero]
  exact hf_ne_zero (hframe.eq_zero_of_forall_inner_eq_zero hinner_zero)

end WalnutFrame

end Gabor
