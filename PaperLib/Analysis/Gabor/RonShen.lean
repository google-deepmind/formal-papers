module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Gabor Analysis: Ron–Shen Pre-Gramian and Frame Criteria

Bessel bounds for Wiener shift-space windows `W(L∞, ℓ¹)`, fibered Parseval decomposition of Gabor
frame sums at unit modulation step `β = 1`, the Ron–Shen pre-Gramian sufficient condition for
`IsGaborFrame h a 1`, an injective row-selection diagonal-dominance criterion via Schur's test,
and the periodized Fourier Gramian plus synthesis sampling frame criterion.

## Main declarations

- Wiener space & conjugation symmetries (`Gabor`): `MemWienerShiftSpace.comp_star`,
  `isGaborFrame_star_iff`, `MemWienerShiftSpace.isBesselFamily_gaborSystemLp`.
- Ron–Shen pre-Gramian (`Gabor`): `ronShenPreGramian`, `ronShenPreGramian_def`,
  `ronShenPreGramian_apply`, `ronShenPreGramian_finsupp`,
  `MemWienerShiftSpace.summable_ronShenPreGramian_sq`,
  `isGaborFrame_one_of_ronShen_lowerBound`,
  `ronShen_lowerBound_of_rowSelection_diagDominant`.
- Periodized Fourier Gramian & synthesis sampling (`Gabor`): `synthesisFun`, `synthesisFun_def`,
  `synthesisFun_apply`, `l2_norm_synthesisFun_ge_of_periodizedFourierGramian`,
  `isGaborFrame_one_of_sampling_and_fourierGramian`.
- Active witnesses (`Gabor`): `ronShen_diagDominant_witness_indicator_Ico`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Partition, exponential, and Cauchy–Schwarz helpers -/

private lemma iUnion_Ico_int' : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
    mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int' :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma lintegral_eq_tsum_Ico_int' (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume = ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int',
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int']

private lemma preimage_Ico_add_int (k : ℤ) :
    (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 :=
  Set.ext fun _ ↦ by
    simp only [mem_preimage, mem_Ico]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma setLIntegral_Ico_int_shift' (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  rw [← preimage_Ico_add_int k,
    ← (measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (k : ℝ)) f]

private lemma setIntegral_Ico_int_shift' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℤ) :
    ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  rw [← (measurePreserving_add_right volume (k : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (k : ℝ)), preimage_Ico_add_int k]

private lemma qmp_add_restrict (c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x + c) (volume.restrict (Set.Ico (0 : ℝ) 1)) volume :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    ⟨aemeasurable_id, by rw [Measure.map_id']; exact Measure.restrict_le_self.absolutelyContinuous⟩

private lemma tendsto_sum_Icc_of_hasSum' {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (nhds a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma norm_exp_neg_two_pi_I_mul' (a b : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) =
    ((-2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_int_mul' (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma integral_Ico_exp_two_pi_I_int' (k : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
      ∂volume = if k = 0 then 1 else 0 := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      exp_two_pi_I_int_mul' k, Complex.exp_zero, sub_self, zero_div]

private lemma weighted_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u : ι → ℝ) (v : ι → ℂ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i * ‖v i‖) ^ 2 ≤ (∑ i ∈ s, u i) * (∑ i ∈ s, u i * ‖v i‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (u i))
    (fun i ↦ Real.sqrt (u i) * ‖v i‖)
  refine (le_of_eq ?_).trans (hcs.trans (le_of_eq ?_))
  · congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hu i hi)]
  · congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hu i hi)
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hu i hi)]

private lemma norm_sq_tsum_le_weighted {ι : Type*} (a c : ι → ℂ)
    (hsa : Summable (fun i ↦ ‖a i‖)) (hsc : Summable (fun i ↦ ‖a i‖ * ‖c i‖ ^ 2)) :
    Summable (fun i ↦ a i * c i) ∧
      ‖∑' i, a i * c i‖ ^ 2 ≤ (∑' i, ‖a i‖) * (∑' i, ‖a i‖ * ‖c i‖ ^ 2) := by
  have hsum_norm : Summable (fun i ↦ ‖a i‖ * ‖c i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ by nlinarith [sq_nonneg (1 - ‖c i‖), norm_nonneg (a i)])
      ((hsa.add hsc).mul_left (1 / 2))
  have hsum_ac : Summable (fun i ↦ ‖a i * c i‖) := by simpa only [norm_mul] using hsum_norm
  refine ⟨hsum_ac.of_norm, (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_ac) 2).trans
    (le_of_tendsto (hsum_norm.hasSum.pow 2) (.of_forall fun s ↦
      (weighted_cauchy_schwarz_finset s (fun i ↦ ‖a i‖) c fun _ _ ↦ norm_nonneg _).trans
        (mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ norm_nonneg _)
          (hsc.sum_le_tsum s fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (tsum_nonneg fun _ ↦ norm_nonneg _))))⟩

private lemma tsum_norm_sq_add_sqrt_le {ι : Type*} (u v : ι → ℂ)
    (hu : Summable (fun i ↦ ‖u i‖ ^ 2)) (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) :
    Summable (fun i ↦ ‖u i + v i‖ ^ 2) ∧
      Real.sqrt (∑' i, ‖u i + v i‖ ^ 2) ≤
        Real.sqrt (∑' i, ‖u i‖ ^ 2) + Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
  have huv : Summable (fun i ↦ ‖u i + v i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by nlinarith [norm_add_le (u i) (v i), sq_nonneg (‖u i‖ - ‖v i‖),
        norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)])
      ((hu.mul_left 2).add (hv.mul_left 2))
  have hprod : Summable (fun i ↦ ‖u i‖ * ‖v i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ by nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]) ((hu.add hv).mul_left (1 / 2))
  have hcs : ∑' i, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (∑' i, ‖u i‖ ^ 2) * Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (le_of_tendsto (hprod.hasSum.pow 2) (.of_forall fun s ↦
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)).trans
        (mul_le_mul (hu.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (hv.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))))
  refine ⟨huv, Real.sqrt_le_iff.mpr ⟨by positivity, (huv.tsum_le_tsum (fun i ↦ by
    nlinarith [norm_add_le (u i) (v i), norm_nonneg (u i), norm_nonneg (v i),
      norm_nonneg (u i + v i)]) ((hu.add (hprod.mul_left 2)).add hv)).trans ?_⟩⟩
  rw [Summable.tsum_add (hu.add (hprod.mul_left 2)) hv,
    Summable.tsum_add hu (hprod.mul_left 2), tsum_mul_left, add_sq,
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]; linarith

/-! ### Conjugation invariance on `W(L∞, ℓ¹)` and Gabor frames -/

/-- `W(L∞, ℓ¹)` is closed under pointwise complex conjugation. -/
theorem MemWienerShiftSpace.comp_star {h : ℝ → ℂ} (hg : MemWienerShiftSpace h) :
    MemWienerShiftSpace (fun x ↦ star (h x)) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  exact memWienerShiftSpace_iff.mpr ⟨continuous_star.comp_aestronglyMeasurable hmeas, w, hw0, hwsum,
    fun k x hx ↦ by simpa only [norm_star] using hbound k x hx⟩

private lemma isGaborFrameLp_conj {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hconj : (⇑g₂ : ℝ → ℂ) =ᵐ[volume] fun x ↦ star ((⇑g₁ : ℝ → ℂ) x)) (a b : ℝ) :
    IsGaborFrameLp g₂ a b ↔ IsGaborFrameLp g₁ a b := by
  have hstar_mem : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun x : ℝ ↦ star ((⇑f : ℝ → ℂ) x)) 2 volume := fun f ↦
    (Lp.memLp f).norm.mono' (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (.of_forall fun x ↦ by simp)
  let J : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun f ↦ (hstar_mem f).toLp (fun x ↦ star ((⇑f : ℝ → ℂ) x))
  have hJ_norm : ∀ f, ‖J f‖ = ‖f‖ := fun f ↦ by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hstar_mem f).coeFn_toLp,
      eLpNorm_congr_norm_ae (hstar_mem f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
        (.of_forall fun _ ↦ norm_star _)]
  have hJ_invol : ∀ f, J (J f) = f := fun f ↦ Lp.ext (by
    filter_upwards [(hstar_mem (J f)).coeFn_toLp, (hstar_mem f).coeFn_toLp] with x h1 h2
    dsimp only [J] at h1 ⊢; rw [h1, h2, star_star])
  have hinner : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (k m : ℤ),
      ‖⟪gaborSystemLp g₂ a b (k, m), f⟫_ℂ‖ =
        ‖⟪gaborSystemLp g₁ a b (k, -m), J f⟫_ℂ‖ := fun f k m ↦ by
    rw [show ⟪gaborSystemLp g₂ a b (k, m), f⟫_ℂ =
        starRingEnd ℂ ⟪gaborSystemLp g₁ a b (k, -m), J f⟫_ℂ by
      rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
      filter_upwards [coeFn_timeFreqShiftLp (a * k) (b * m) g₂,
        coeFn_timeFreqShiftLp (a * k) (b * (-m : ℤ)) g₁,
        (measurePreserving_sub_right volume (a * k)).quasiMeasurePreserving.ae_eq_comp hconj,
        (hstar_mem f).coeFn_toLp] with x h2 h1 hc hJf
      dsimp only [J] at hJf ⊢
      simp only [gaborSystemLp_apply, RCLike.inner_apply, h2, h1, hJf, timeFreqShiftFun_apply,
        Function.comp_apply] at hc ⊢
      rw [hc]
      simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        ← Complex.exp_conj, Int.cast_neg, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
        mul_neg, neg_neg]
      congr 2; congr 1; congr 1; push_cast; ring, RCLike.norm_conj]
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have hsum_eq : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (Summable (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp g₂ a b km, f⟫_ℂ‖ ^ 2) ↔
        Summable (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp g₁ a b km, J f⟫_ℂ‖ ^ 2)) ∧
      (∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g₂ a b km, f⟫_ℂ‖ ^ 2 =
        ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g₁ a b km, J f⟫_ℂ‖ ^ 2) := fun f ↦ by
    rw [show (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp g₂ a b km, f⟫_ℂ‖ ^ 2) =
        fun km ↦ ‖⟪gaborSystemLp g₁ a b (σ km), J f⟫_ℂ‖ ^ 2 from funext fun ⟨k, m⟩ ↦ by
      simp only [σ, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.neg_apply,
        hinner f k m]]
    exact ⟨σ.summable_iff (f := fun pq ↦ ‖⟪gaborSystemLp g₁ a b pq, J f⟫_ℂ‖ ^ 2),
      σ.tsum_eq (fun pq ↦ ‖⟪gaborSystemLp g₁ a b pq, J f⟫_ℂ‖ ^ 2)⟩
  simp only [isGaborFrameLp_iff, InnerProductSpace.isHilbertFrame_iff]
  refine exists₂_congr fun A B ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h f ↦ by
      have h1 := hsum_eq (J f); rw [hJ_invol] at h1
      have h2 := h (J f); rw [hJ_norm] at h2
      exact ⟨h1.1.mp h2.1, h1.2 ▸ h2.2.1, h1.2 ▸ h2.2.2⟩,
     fun h f ↦ by
      have h1 := hsum_eq f; have h2 := h (J f); rw [hJ_norm] at h2
      exact ⟨h1.1.mpr h2.1, h1.2.symm ▸ h2.2.1, h1.2.symm ▸ h2.2.2⟩⟩

/-- Complex conjugation invariance: `IsGaborFrame (fun x ↦ star (h x)) a b ↔ IsGaborFrame h a b`. -/
theorem isGaborFrame_star_iff (h : ℝ → ℂ) (a b : ℝ) :
    IsGaborFrame (fun x ↦ star (h x)) a b ↔ IsGaborFrame h a b := by
  have hmem : MemLp (fun x ↦ star (h x)) 2 volume ↔ MemLp h 2 volume :=
    ⟨fun hs ↦ hs.norm.mono'
        ((continuous_star.comp_aestronglyMeasurable hs.aestronglyMeasurable).congr
          (.of_forall fun x ↦ by simp)) (.of_forall fun x ↦ by simp),
     fun hh ↦ hh.norm.mono' (continuous_star.comp_aestronglyMeasurable hh.aestronglyMeasurable)
        (.of_forall fun x ↦ by simp)⟩
  simp only [isGaborFrame_iff]
  refine ⟨fun ⟨hs, hf⟩ ↦ ⟨hmem.mp hs, (isGaborFrameLp_conj ?_ a b).mp hf⟩,
    fun ⟨hh, hf⟩ ↦ ⟨hmem.mpr hh, (isGaborFrameLp_conj ?_ a b).mpr hf⟩⟩
  · filter_upwards [hs.coeFn_toLp, (hmem.mp hs).coeFn_toLp] with x h1 h2; rw [h1, h2]
  · filter_upwards [(hmem.mpr hh).coeFn_toLp, hh.coeFn_toLp] with x h1 h2; rw [h1, h2]

/-! ### Ron–Shen pre-Gramian and Schur `ℓ²` boundedness -/

/-- The Ron–Shen pre-Gramian matrix action `(P_ξ c)_j = ∑' k : ℤ, h (ξ + a * j - k) * c k`. -/
def ronShenPreGramian (h : ℝ → ℂ) (a ξ : ℝ) (c : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑' k : ℤ, h (ξ + a * j - k) * c k

/-- Definitional equation for `Gabor.ronShenPreGramian`. -/
theorem ronShenPreGramian_def (h : ℝ → ℂ) (a ξ : ℝ) (c : ℤ → ℂ) (j : ℤ) :
    ronShenPreGramian h a ξ c j = ∑' k : ℤ, h (ξ + a * j - k) * c k := by rfl

/-- Evaluation formula for `Gabor.ronShenPreGramian`. -/
@[simp, grind =] theorem ronShenPreGramian_apply (h : ℝ → ℂ) (a ξ : ℝ) (c : ℤ → ℂ) (j : ℤ) :
    ronShenPreGramian h a ξ c j = ∑' k : ℤ, h (ξ + a * j - k) * c k := by rfl

/-- On a finitely supported sequence `c : ℤ →₀ ℂ`, the Ron–Shen pre-Gramian is a finite sum. -/
theorem ronShenPreGramian_finsupp (h : ℝ → ℂ) (a ξ : ℝ) (c : ℤ →₀ ℂ) (j : ℤ) :
    ronShenPreGramian h a ξ c j = ∑ k ∈ c.support, h (ξ + a * j - k) * c k :=
  tsum_eq_sum fun k hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]

/-- For `h ∈ W(L∞, ℓ¹)`, `a > 0`, and any `ℓ²(ℤ)` sequence `c`, the Ron–Shen pre-Gramian outputs
lie in `ℓ²(ℤ)` with a uniform Schur bound independent of `ξ` and `c`. -/
theorem MemWienerShiftSpace.summable_ronShenPreGramian_sq {h : ℝ → ℂ} (hg : MemWienerShiftSpace h)
    {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ξ : ℝ) (c : ℤ → ℂ), Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) →
      (∀ j : ℤ, Summable (fun k : ℤ ↦ h (ξ + a * j - k) * c k)) ∧
      Summable (fun j : ℤ ↦ ‖ronShenPreGramian h a ξ c j‖ ^ 2) ∧
      (∑' j : ℤ, ‖ronShenPreGramian h a ξ c j‖ ^ 2) ≤ M * ∑' k : ℤ, ‖c k‖ ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hg.summable_shift_scaled zero_lt_one
  obtain ⟨Ca, hCa0, hCa⟩ := hg.summable_shift_scaled ha
  have hC₁_neg : ∀ t : ℝ, Summable (fun k : ℤ ↦ ‖h (t - k)‖) ∧ (∑' k : ℤ, ‖h (t - k)‖) ≤ C₁ :=
    fun t ↦ by
      have h := hC₁ t; simp only [one_mul] at h
      refine ⟨by simpa only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, ← sub_eq_add_neg]
        using (Equiv.neg ℤ).summable_iff.mpr h.1, by
        rw [← (Equiv.neg ℤ).tsum_eq] at h
        simpa only [Equiv.neg_apply, Int.cast_neg, ← sub_eq_add_neg] using h.2⟩
  have hh_bound : ∀ t : ℝ, ‖h t‖ ≤ C₁ := fun t ↦ by
    simpa only [Int.cast_zero, sub_zero] using
      ((hC₁_neg t).1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans (hC₁_neg t).2
  refine ⟨C₁ * Ca, mul_nonneg hC₁0 hCa0, fun ξ c hc ↦ ?_⟩
  have hsh : ∀ k j : ℤ, ξ + a * (j : ℝ) - (k : ℝ) = (ξ - k) + a * j := fun _ _ ↦ by ring
  have hrow : ∀ j : ℤ, Summable (fun k : ℤ ↦ h (ξ + a * j - k) * c k) ∧
      ‖ronShenPreGramian h a ξ c j‖ ^ 2 ≤
        C₁ * ∑' k : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2 := fun j ↦ by
    obtain ⟨hsum, hcs⟩ := norm_sq_tsum_le_weighted (fun k : ℤ ↦ h (ξ + a * j - k)) c
      (hC₁_neg (ξ + a * j)).1 (Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hh_bound _) (sq_nonneg _)) (hc.mul_left C₁))
    exact ⟨hsum, hcs.trans (mul_le_mul_of_nonneg_right (hC₁_neg (ξ + a * j)).2
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))⟩
  have hswap : Summable (fun kj : ℤ × ℤ ↦ ‖h (ξ + a * kj.2 - kj.1)‖ * ‖c kj.1‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
      ⟨fun k ↦ by simpa only [hsh k] using (hCa (ξ - k)).1.mul_right (‖c k‖ ^ 2),
       Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun k ↦ by
          dsimp only; rw [tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (by simpa only [hsh k] using (hCa (ξ - k)).2)
            (sq_nonneg _)) (hc.mul_left Ca)⟩
  have hprod_sum : Summable (fun jk : ℤ × ℤ ↦ ‖h (ξ + a * jk.1 - jk.2)‖ * ‖c jk.2‖ ^ 2) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mp hswap
  have houter_dom : Summable (fun j : ℤ ↦ C₁ * ∑' k : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2) :=
    ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp
      hprod_sum).2.mul_left C₁
  have houter : Summable (fun j : ℤ ↦ ‖ronShenPreGramian h a ξ c j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ (hrow j).2) houter_dom
  refine ⟨fun j ↦ (hrow j).1, houter, ?_⟩
  calc ∑' j : ℤ, ‖ronShenPreGramian h a ξ c j‖ ^ 2
      ≤ C₁ * ∑' j : ℤ, ∑' k : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2 :=
        (houter.tsum_le_tsum (fun j ↦ (hrow j).2) houter_dom).trans_eq tsum_mul_left
    _ = C₁ * ∑' k : ℤ, ∑' j : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2 := by
        congr 1; rw [← hprod_sum.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
        exact hswap.tsum_prod
    _ ≤ (C₁ * Ca) * ∑' k : ℤ, ‖c k‖ ^ 2 := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC₁0; rw [← tsum_mul_left]
        exact ((summable_prod_of_nonneg (fun _ ↦
          mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hswap).2.tsum_le_tsum (fun k ↦ by
            rw [tsum_mul_right]
            exact mul_le_mul_of_nonneg_right (by simpa only [hsh k] using (hCa (ξ - k)).2)
              (sq_nonneg _)) (hc.mul_left Ca)

/-! ### Fibered `L²` decomposition, Parseval at `β = 1`, and Bessel bound -/

private lemma fiber_l2_decomp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ ξ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)) ∧
    Integrable (fun ξ : ℝ ↦ ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
    (∫ ξ in Set.Ico (0 : ℝ) 1, ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 ∂volume = ‖f‖ ^ 2) := by
  have hf_norm_sq : ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  have hf_lint : ∫⁻ x : ℝ, ‖(f : ℝ → ℂ) x‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_norm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas_n : ∀ n : ℤ, AEStronglyMeasurable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict n)).norm.pow 2
  have hmeas_en : ∀ n : ℤ, AEMeasurable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict n)).eNorm.pow_const 2
  have hf_lintegral : ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
      ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_tsum (f := fun (n : ℤ) (ξ : ℝ) ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2) hmeas_en, ← hf_lint,
      lintegral_eq_tsum_Ico_int']
    exact tsum_congr fun n ↦ (setLIntegral_Ico_int_shift' (fun x ↦ ‖(f : ℝ → ℂ) x‖ₑ ^ 2) n).symm
  have hfib_summable : ∀ᵐ ξ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en)
      (hf_lintegral.trans_lt ENNReal.ofReal_lt_top).ne] with ξ hξ
    simp_rw [show ∀ n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2 =
        ENNReal.ofReal (‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) from fun n ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]] at hξ
    exact (ENNReal.summable_toReal hξ.ne).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hlint_eq : ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
      ‖∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2‖ₑ ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_lintegral]; refine lintegral_congr_ae (hfib_summable.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ]
    exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfib_int_able : Integrable (fun ξ : ℝ ↦ ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hmeas_n n)
      (hfib_summable.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum' hξ.hasSum),
      hlint_eq.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hfib_summable, hfib_int_able, (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfib_int_able
    (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _), ← hlint_eq]
  exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]

private lemma fibered_parseval_one {h : ℝ → ℂ} (hg : MemWienerShiftSpace h) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Summable (fun jm : ℤ × ℤ ↦ ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2) ∧
      (∑' jm : ℤ × ℤ, ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2) ≤ B * ‖f‖ ^ 2 ∧
      Integrable (fun ξ : ℝ ↦
        ∑' j : ℤ, ‖∑' n : ℤ, star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)‖ ^ 2)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      (∑' jm : ℤ × ℤ, ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2 =
        ∫ ξ in Set.Ico (0 : ℝ) 1,
          ∑' j : ℤ, ‖∑' n : ℤ, star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)‖ ^ 2 ∂volume) := by
  obtain ⟨M, hM0, hM⟩ := (hg.comp_neg.comp_star).summable_ronShenPreGramian_sq ha
  refine ⟨M, hM0, fun f ↦ ?_⟩
  obtain ⟨hfib_summable, hfib_int_able, hfib_int⟩ := fiber_l2_decomp f
  let P : ℤ → ℝ → ℂ := fun j ξ ↦ ∑' n : ℤ, star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)
  have hP_eq : ∀ (j : ℤ) (ξ : ℝ),
      P j ξ = ronShenPreGramian (fun x ↦ star (h (-x))) a (-ξ)
        (fun n ↦ (f : ℝ → ℂ) (ξ + n)) j := fun _ _ ↦ tsum_congr fun _ ↦ by congr 3; ring
  have hP_ae : ∀ᵐ ξ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (∀ j : ℤ, Summable (fun n : ℤ ↦ star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))) ∧
      Summable (fun j : ℤ ↦ ‖P j ξ‖ ^ 2) ∧
      (∑' j : ℤ, ‖P j ξ‖ ^ 2) ≤ M * ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 := by
    filter_upwards [hfib_summable] with ξ hξ
    obtain ⟨h1, h2, h3⟩ := hM (-ξ) (fun n ↦ (f : ℝ → ℂ) (ξ + n)) hξ
    exact ⟨fun j ↦ (h1 j).congr fun _ ↦ by congr 3; ring,
      by simpa only [← hP_eq] using h2, by simpa only [← hP_eq] using h3⟩
  have hterm_meas : ∀ j n : ℤ, AEStronglyMeasurable
      (fun ξ : ℝ ↦ star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun j n ↦
    (continuous_star.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (by
        simpa only [show (fun ξ : ℝ ↦ ξ + (n : ℝ) - a * (j : ℝ)) =
          (fun ξ : ℝ ↦ ξ + ((n : ℝ) - a * (j : ℝ))) from funext fun _ ↦ by ring] using
          qmp_add_restrict ((n : ℝ) - a * (j : ℝ))))).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict n))
  have hP_meas : ∀ j : ℤ, AEStronglyMeasurable (P j) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    fun j ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hterm_meas j n)
      (hP_ae.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum' (hξ.1 j).hasSum)
  have hP_memLp : ∀ j : ℤ, MemLp (P j) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hP_meas j)).mpr
      ((hfib_int_able.const_mul M).mono' ((hP_meas j).norm.pow 2) (hP_ae.mono fun _ hξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hξ.2.1.le_tsum j fun _ _ ↦ sq_nonneg _).trans hξ.2.2))
  have houter_int : Integrable (fun ξ : ℝ ↦ ∑' j : ℤ, ‖P j ξ‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (hfib_int_able.const_mul M).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hP_meas j).norm.pow 2)
        (hP_ae.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum' hξ.2.1.hasSum))
      (hP_ae.mono fun _ hξ ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hξ.2.2)
  have hcoeff : ∀ j m : ℤ, AddCircle.fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (P j) m =
      ⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 (j, m), f⟫_ℂ := fun j m ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      gaborSystemLp_apply, one_mul, L2.inner_def]
    have hint_hf : Integrable (fun x : ℝ ↦ star (h (x - a * j)) * (f : ℝ → ℂ) x) volume :=
      ((hg.memLp_two.comp_measurePreserving (measurePreserving_sub_right volume (a * j))).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume (a * j)).quasiMeasurePreserving))
        (.of_forall fun _ ↦ by simp)).integrable_mul (Lp.memLp f)
    simp_rw [show ∀ ξ : ℝ, AddCircle.fourier (-m) (ξ : AddCircle (1 : ℝ)) • P j ξ =
        ∑' n : ℤ, Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)) from fun ξ ↦ by
      simp only [AddCircle.fourier_coe_apply, smul_eq_mul, P, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; congr 1
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((ξ + (n : ℝ) : ℝ) : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ξ : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I * ((-(m * n) : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, exp_two_pi_I_int_mul', mul_one]; congr 1; push_cast; ring]
    have htot : ∑' n : ℤ, ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
        ‖Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))‖ₑ ∂volume ≠ ⊤ := by
      rw [show ∑' n : ℤ, ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
            ‖Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
              (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))‖ₑ ∂volume =
            ∫⁻ x : ℝ, ‖star (h (x - a * j)) * (f : ℝ → ℂ) x‖ₑ ∂volume by
        rw [lintegral_eq_tsum_Ico_int']; refine tsum_congr fun n ↦ ?_
        rw [setLIntegral_Ico_int_shift']
        exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
          rw [← ofReal_norm, norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul',
            one_mul, ofReal_norm]]
      exact hint_hf.2.ne
    rw [integral_tsum (f := fun (n : ℤ) (ξ : ℝ) ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)))
      (fun n ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ξ + n : ℝ) : ℂ)))).aestronglyMeasurable).mul (hterm_meas j n)) htot]
    simp_rw [show ∀ n : ℤ, ∫ ξ in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)) ∂volume =
        ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
            (star (h (x - a * j)) * (f : ℝ → ℂ) x) ∂volume from fun n ↦
      (setIntegral_Ico_int_shift' (fun x ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          (star (h (x - a * j)) * (f : ℝ → ℂ) x)) n).symm]
    have hint_all : Integrable (fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          (star (h (x - a * j)) * (f : ℝ → ℂ) x)) volume :=
      hint_hf.norm.mono' ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))).aestronglyMeasurable.mul
        hint_hf.aestronglyMeasurable) (.of_forall fun _ ↦ by
          rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul', one_mul])
    have hsum_int := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int'
      hint_all.integrableOn
    rw [iUnion_Ico_int', Measure.restrict_univ] at hsum_int
    rw [hsum_int.tsum_eq]; refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (a * j) (m : ℝ) hg.memLp_two] with x hx
    rw [RCLike.inner_apply, hx, timeFreqShiftFun_apply, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_intCast,
      ← Complex.star_def, star_intCast]
    rw [show Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * (m : ℂ) * (x : ℂ)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) by congr 1; ring]; ring
  have hrow : ∀ j : ℤ, HasSum
      (fun m : ℤ ↦ ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 (j, m), f⟫_ℂ‖ ^ 2)
      (∫ ξ in Set.Ico (0 : ℝ) 1, ‖P j ξ‖ ^ 2 ∂volume) := fun j ↦ by
    have hP' := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
      (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hP_memLp j :
        MemLp (P j) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    simp only [sub_zero, inv_one, one_smul] at hP'
    simp_rw [hcoeff j] at hP'
    rwa [intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP'
  have hlint_fin : ∑' j : ℤ, ∫⁻ ξ in Set.Ico (0 : ℝ) 1, ‖‖P j ξ‖ ^ 2‖ₑ ∂volume < ⊤ := by
    rw [← lintegral_tsum (f := fun (j : ℤ) (ξ : ℝ) ↦ ‖‖P j ξ‖ ^ 2‖ₑ)
      fun j ↦ ((hP_meas j).norm.pow 2).eNorm]
    refine (lintegral_mono_ae (hP_ae.mono fun _ hξ ↦ ?_)).trans_lt houter_int.2
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ.2.1]
    exact le_of_eq (tsum_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
  have houter_summable : Summable (fun j : ℤ ↦ ∫ ξ in Set.Ico (0 : ℝ) 1, ‖P j ξ‖ ^ 2 ∂volume) := by
    have heq : ∀ j : ℤ, ENNReal.ofReal (∫ ξ in Set.Ico (0 : ℝ) 1, ‖P j ξ‖ ^ 2 ∂volume) =
        ∫⁻ ξ in Set.Ico (0 : ℝ) 1, ‖‖P j ξ‖ ^ 2‖ₑ ∂volume := fun j ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hP_memLp j).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact (ENNReal.summable_toReal (by simpa only [heq] using hlint_fin.ne)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_prod : Summable (fun jm : ℤ × ℤ ↦
      ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun j ↦ (hrow j).summable,
      by simpa only [fun j ↦ (hrow j).tsum_eq] using houter_summable⟩
  have htsum_eq : ∑' jm : ℤ × ℤ, ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2 =
      ∫ ξ in Set.Ico (0 : ℝ) 1, ∑' j : ℤ, ‖P j ξ‖ ^ 2 ∂volume := by
    rw [hsum_prod.tsum_prod]; simp_rw [(hrow _).tsum_eq]
    exact (integral_tsum (fun j ↦ (hP_meas j).norm.pow 2) hlint_fin.ne).symm
  refine ⟨hsum_prod, ?_, houter_int, htsum_eq⟩
  rw [htsum_eq, ← hfib_int, ← integral_const_mul]
  exact integral_mono_ae houter_int (hfib_int_able.const_mul M) (hP_ae.mono fun _ hξ ↦ hξ.2.2)

/-- Every window `h ∈ W(L∞, ℓ¹)` generates a Bessel Gabor system at any lattice `(a, b)` with
`0 < a` and `0 < b`. -/
theorem MemWienerShiftSpace.isBesselFamily_gaborSystemLp {h : ℝ → ℂ} (hg : MemWienerShiftSpace h)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp (hg.memLp_two.toLp h) a b) B := by
  have hgb : MemWienerShiftSpace (fun x ↦ h (x / b)) := hg.comp_div hb.ne'
  obtain ⟨B, hB0, hB⟩ := fibered_parseval_one hgb (mul_pos ha hb)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  let s : ℂ := ((|b⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ b⁻¹ (inv_ne_zero hb.ne')
  have hdil : D (hg.memLp_two.toLp h) = s • hgb.memLp_two.toLp (fun x ↦ h (x / b)) := Lp.ext (by
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv b⁻¹ (inv_ne_zero hb.ne')
        (hg.memLp_two.toLp h),
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb.ne')).ae_eq_comp
        hg.memLp_two.coeFn_toLp,
      Lp.coeFn_smul s (hgb.memLp_two.toLp (fun x ↦ h (x / b))),
      hgb.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
    simp only [D, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin, s,
      inv_mul_eq_div] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4])
  refine ⟨‖s‖ ^ 2 * B, InnerProductSpace.isBesselFamily_iff.mpr
    ⟨mul_nonneg (sq_nonneg _) hB0, fun f ↦ ?_⟩⟩
  simp_rw [show ∀ km : ℤ × ℤ, ‖⟪gaborSystemLp (hg.memLp_two.toLp h) a b km, f⟫_ℂ‖ ^ 2 =
      ‖s‖ ^ 2 * ‖⟪gaborSystemLp (hgb.memLp_two.toLp (fun x ↦ h (x / b)))
        (a * b) 1 km, D f⟫_ℂ‖ ^ 2 from fun ⟨k, m⟩ ↦ by
    rw [← D.inner_map_map, show D (gaborSystemLp (hg.memLp_two.toLp h) a b (k, m)) =
        s • gaborSystemLp (hgb.memLp_two.toLp (fun x ↦ h (x / b))) (a * b) 1 (k, m) by
      simp only [gaborSystemLp_apply, D,
        dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero hb.ne'), hdil, map_smul]
      rw [show a * (k : ℝ) / b⁻¹ = a * b * (k : ℝ) by field_simp [hb.ne'],
        show b⁻¹ * (b * (m : ℝ)) = 1 * (m : ℝ) by field_simp [hb.ne']],
      inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]]
  have hDf := hB (D f)
  refine ⟨hDf.1.mul_left _, ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [D.norm_map] using hDf.2.1) (sq_nonneg _)

/-! ### Ron–Shen pre-Gramian sufficient frame criterion -/

/-- **Ron–Shen pre-Gramian sufficient frame criterion**: if `h ∈ W(L∞, ℓ¹)`, `0 < a`, `0 < C`,
and the Ron–Shen pre-Gramian satisfies the uniform lower bound
`C * ∑ k ∈ c.support, ‖c k‖ ^ 2 ≤ ∑' j : ℤ, ‖∑ k ∈ c.support, h (ξ + a * j - k) * c k‖ ^ 2`
for every `ξ : ℝ` and every finitely supported `c : ℤ →₀ ℂ`, then `IsGaborFrame h a 1`. -/
theorem isGaborFrame_one_of_ronShen_lowerBound {h : ℝ → ℂ} (hg : MemWienerShiftSpace h)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hlow : ∀ (ξ : ℝ) (c : ℤ →₀ ℂ),
      C * (∑ k ∈ c.support, ‖c k‖ ^ 2) ≤
        ∑' j : ℤ, ‖∑ k ∈ c.support, h (ξ + a * j - k) * c k‖ ^ 2) :
    IsGaborFrame h a 1 := by
  obtain ⟨M, _, hM⟩ := hg.summable_ronShenPreGramian_sq ha
  have hlow_l2 : ∀ (ξ : ℝ) (c : ℤ → ℂ), Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) →
      C * (∑' k : ℤ, ‖c k‖ ^ 2) ≤ ∑' j : ℤ, ‖ronShenPreGramian h a ξ c j‖ ^ 2 := by
    intro ξ c hc; classical
    let cN : ℕ → ℤ →₀ ℂ := fun N ↦ Finsupp.onFinset (Finset.Icc (-(N : ℤ)) N)
      (fun k ↦ if k ∈ Finset.Icc (-(N : ℤ)) N then c k else 0)
      fun k hk ↦ by by_contra hmem; simp [hmem] at hk
    let rN : ℕ → ℤ → ℂ := fun N k ↦ c k - cN N k
    have hcN_norm_sq : ∀ N : ℕ, ∑ k ∈ (cN N).support, ‖cN N k‖ ^ 2 =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖c k‖ ^ 2 := fun N ↦
      (Finset.sum_congr rfl fun k hk ↦ by
        simp only [cN, Finsupp.onFinset_apply, Finsupp.support_onFinset_subset hk,
          ↓reduceIte]).trans
        (Finset.sum_subset Finsupp.support_onFinset_subset fun k hk hnot ↦ by
          have h0 := Finsupp.notMem_support_iff.mp hnot
          simp only [cN, Finsupp.onFinset_apply, hk, ↓reduceIte] at h0; simp [h0])
    have hrN_sum : ∀ N : ℕ, Summable (fun k : ℤ ↦ ‖rN N k‖ ^ 2) := fun N ↦
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by simp only [rN, cN, Finsupp.onFinset_apply]; split_ifs <;> simp) hc
    have hrN_tsum : ∀ N : ℕ, ∑' k : ℤ, ‖rN N k‖ ^ 2 =
        (∑' k : ℤ, ‖c k‖ ^ 2) - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖c k‖ ^ 2 := fun N ↦ by
      have heq := (hrN_sum N).tsum_add (summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
        fun k hk ↦ by simp [hk] :
        Summable fun k : ℤ ↦ if k ∈ Finset.Icc (-(N : ℤ)) N then ‖c k‖ ^ 2 else 0)
      simp_rw [show ∀ k : ℤ, ‖rN N k‖ ^ 2 +
        (if k ∈ Finset.Icc (-(N : ℤ)) N then ‖c k‖ ^ 2 else 0) = ‖c k‖ ^ 2 from fun k ↦ by
          simp only [rN, cN, Finsupp.onFinset_apply]; split_ifs <;> simp] at heq
      have hfin_eq : ∑' k : ℤ, (if k ∈ Finset.Icc (-(N : ℤ)) N then ‖c k‖ ^ 2 else 0) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖c k‖ ^ 2 :=
        (tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun k hk ↦ by simp [hk]).trans
          (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
      linarith
    have hlim_sum := tendsto_sum_Icc_of_hasSum' hc.hasSum
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        Real.sqrt (∑' j : ℤ, ‖ronShenPreGramian h a ξ c j‖ ^ 2) +
          Real.sqrt (M * ((∑' k : ℤ, ‖c k‖ ^ 2) - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖c k‖ ^ 2)))
        atTop (nhds (Real.sqrt (∑' j : ℤ, ‖ronShenPreGramian h a ξ c j‖ ^ 2))) := by
      have h :=
        (tendsto_const_nhds (x := Real.sqrt (∑' j : ℤ, ‖ronShenPreGramian h a ξ c j‖ ^ 2))).add
          (((tendsto_const_nhds (x := ∑' k : ℤ, ‖c k‖ ^ 2)).sub hlim_sum).const_mul M).sqrt
      rwa [sub_self, mul_zero, Real.sqrt_zero, add_zero] at h
    have hsqrt_final := le_of_tendsto_of_tendsto ((hlim_sum.const_mul C).sqrt) hlim_rhs
      (.of_forall fun N ↦ by
        have htri := (tsum_norm_sq_add_sqrt_le (fun j ↦ ronShenPreGramian h a ξ c j)
          (fun j ↦ -ronShenPreGramian h a ξ (rN N) j) (hM ξ c hc).2.1
          (by simpa only [norm_neg] using (hM ξ (rN N) (hrN_sum N)).2.1)).2
        simp_rw [show ∀ j : ℤ, ronShenPreGramian h a ξ c j + (-ronShenPreGramian h a ξ (rN N) j) =
            ronShenPreGramian h a ξ (cN N) j from fun j ↦ by
          rw [ronShenPreGramian_def, ronShenPreGramian_def, ronShenPreGramian_def, ← sub_eq_add_neg,
            ← ((hM ξ c hc).1 j).tsum_sub ((hM ξ (rN N) (hrN_sum N)).1 j)]
          exact tsum_congr fun _ ↦ by simp only [rN]; ring, norm_neg] at htri
        exact (Real.sqrt_le_sqrt (by
          rw [← hcN_norm_sq N]; simpa only [ronShenPreGramian_finsupp] using hlow ξ (cN N))).trans
          (htri.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (by
            rw [← hrN_tsum N]; exact (hM ξ (rN N) (hrN_sum N)).2.2)))))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_final 2
    rwa [Real.sq_sqrt (mul_nonneg hC.le (tsum_nonneg fun _ ↦ sq_nonneg _)),
      Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsq
  let g : ℝ → ℂ := fun x ↦ star (h (-x))
  have hg' : MemWienerShiftSpace g := hg.comp_neg.comp_star
  suffices hframe_g : IsGaborFrame g a 1 from
    (isGaborFrame_comp_neg_iff h a 1).mp ((isGaborFrame_star_iff (fun x ↦ h (-x)) a 1).mp hframe_g)
  obtain ⟨B, _, hB⟩ := fibered_parseval_one hg' ha
  refine isGaborFrame_iff.mpr ⟨hg'.memLp_two, isGaborFrameLp_iff.mpr ⟨C, max C B,
    InnerProductSpace.isHilbertFrame_iff.mpr ⟨hC, le_max_left C B, fun f ↦ ?_⟩⟩⟩
  obtain ⟨hsum_prod, hle_B, houter_int, hparseval⟩ := hB f
  obtain ⟨hfib_sum, hfib_int_able, hfib_int⟩ := fiber_l2_decomp f
  refine ⟨hsum_prod, ?_, hle_B.trans (mul_le_mul_of_nonneg_right (le_max_right C B) (sq_nonneg _))⟩
  rw [hparseval, ← hfib_int, ← integral_const_mul]
  refine integral_mono_ae (hfib_int_able.const_mul C) houter_int (hfib_sum.mono fun ξ hξ ↦ ?_)
  simp_rw [show ∀ j : ℤ, (∑' n : ℤ, star (g (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)) =
      ronShenPreGramian h a (-ξ) (fun n ↦ (f : ℝ → ℂ) (ξ + n)) j from fun _ ↦
    tsum_congr fun _ ↦ by simp only [g, star_star]; congr 2; ring]
  exact hlow_l2 (-ξ) (fun n ↦ (f : ℝ → ℂ) (ξ + n)) hξ

/-! ### Injective row-selection diagonal dominance (Schur test) -/

/-- **Injective row-selection diagonal dominance**: if for every `ξ : ℝ` there exists an injective
row selection `j : ℤ → ℤ` whose selected submatrix of the Ron–Shen pre-Gramian has diagonal entries
at least `δ_diag > 0` and off-diagonal row and column `ℓ¹` sums at most `δ_off < δ_diag`, then
`IsGaborFrame h a 1`. -/
theorem ronShen_lowerBound_of_rowSelection_diagDominant {h : ℝ → ℂ}
    (hg : MemWienerShiftSpace h) {a δ_off δ_diag : ℝ} (ha : 0 < a)
    (hδ_off : 0 ≤ δ_off) (hδ_diag : 0 < δ_diag) (hδ : δ_off < δ_diag)
    (hsel : ∀ ξ : ℝ, ∃ j : ℤ → ℤ, Function.Injective j ∧
      (∀ k : ℤ, δ_diag ≤ ‖h (ξ + a * j k - k)‖) ∧
      (∀ k : ℤ, (∑' l : ℤ, if l = k then 0 else ‖h (ξ + a * j k - l)‖) ≤ δ_off) ∧
      (∀ l : ℤ, (∑' k : ℤ, if l = k then 0 else ‖h (ξ + a * j k - l)‖) ≤ δ_off)) :
    IsGaborFrame h a 1 := by
  obtain ⟨_, _, hM⟩ := hg.summable_ronShenPreGramian_sq ha
  obtain ⟨_, _, hCa⟩ := hg.summable_shift_scaled ha
  refine isGaborFrame_one_of_ronShen_lowerBound hg ha (C := (δ_diag - δ_off) ^ 2)
    (sq_pos_of_pos (sub_pos.mpr hδ)) fun ξ c ↦ ?_
  obtain ⟨j, hj_inj, hdiag, hrow_off, hcol_off⟩ := hsel ξ
  let S : Finset ℤ := c.support
  let v : ℤ → ℂ := fun n ↦ ∑ l ∈ S, h (ξ + a * n - l) * c l
  have hv_sum : Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) := by
    simpa only [ronShenPreGramian_finsupp] using (hM ξ c (summable_of_ne_finset_zero (s := S)
      fun _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])).2.1
  let d : ℤ → ℂ := fun k ↦ h (ξ + a * j k - k) * c k
  let e : ℤ → ℂ := fun k ↦ ∑ l ∈ S, (if l = k then (0 : ℂ) else h (ξ + a * j k - l)) * c l
  have hsplit : ∀ k : ℤ, v (j k) = d k + e k := fun k ↦ by
    dsimp only [v, d, e]
    by_cases hk : k ∈ S
    · rw [← Finset.add_sum_erase _ _ hk]; congr 1
      rw [← Finset.add_sum_erase _ _ hk]; simp only [↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun _ hl ↦ by simp [(Finset.mem_erase.mp hl).1]
    · rw [Finsupp.notMem_support_iff.mp hk, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun _ hl ↦ by simp [show _ ≠ k from fun hlk ↦ hk (hlk ▸ hl)]
  have hd_low : δ_diag ^ 2 * (∑ k ∈ S, ‖c k‖ ^ 2) ≤ ∑' k : ℤ, ‖d k‖ ^ 2 := by
    rw [tsum_eq_sum (s := S) fun _ hk ↦ by simp [d, Finsupp.notMem_support_iff.mp hk],
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_diag.le (hdiag k) 2) (sq_nonneg _)
  have hcol_sum : ∀ l : ℤ,
      Summable (fun k : ℤ ↦ if l = k then (0 : ℝ) else ‖h (ξ + a * j k - l)‖) := fun l ↦
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp [norm_nonneg])
      ((by simpa only [show ∀ n : ℤ, (ξ - l) + a * n = ξ + a * (n : ℝ) - (l : ℝ) from
        fun _ ↦ by ring] using (hCa (ξ - l)).1 :
        Summable fun n : ℤ ↦ ‖h (ξ + a * n - l)‖).comp_injective hj_inj)
  have he_pt : ∀ k : ℤ, ‖e k‖ ^ 2 ≤
      δ_off * ∑ l ∈ S, (if l = k then (0 : ℝ) else ‖h (ξ + a * j k - l)‖) * ‖c l‖ ^ 2 := fun k ↦ by
    have hrow_sum : Summable (fun l : ℤ ↦ if l = k then (0 : ℝ) else ‖h (ξ + a * j k - l)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> simp [norm_nonneg]) (hg.summable_norm_shift (ξ + a * j k))
    refine ((pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          by_cases hlk : l = k <;> simp [hlk])) 2).trans
      (weighted_cauchy_schwarz_finset S (fun l ↦ if l = k then (0 : ℝ) else ‖h (ξ + a * j k - l)‖)
        c fun _ _ ↦ by split_ifs <;> positivity)).trans
      (mul_le_mul_of_nonneg_right
        ((hrow_sum.sum_le_tsum S fun _ _ ↦ by split_ifs <;> positivity).trans (hrow_off k))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)))
  have he_dom : Summable (fun k : ℤ ↦
      δ_off * ∑ l ∈ S, (if l = k then (0 : ℝ) else ‖h (ξ + a * j k - l)‖) * ‖c l‖ ^ 2) :=
    (summable_sum fun l _ ↦ (hcol_sum l).mul_right (‖c l‖ ^ 2)).mul_left δ_off
  have he_sum : Summable (fun k : ℤ ↦ ‖e k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) he_pt he_dom
  have he_bound : ∑' k : ℤ, ‖e k‖ ^ 2 ≤ δ_off ^ 2 * ∑ l ∈ S, ‖c l‖ ^ 2 := by
    refine (he_sum.tsum_le_tsum he_pt he_dom).trans ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun l _ ↦ (hcol_sum l).mul_right _),
      sq, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hδ_off; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ by
      rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hcol_off l) (sq_nonneg _)
  have hrev : Real.sqrt (∑' k : ℤ, ‖d k‖ ^ 2) ≤
      Real.sqrt (∑' k : ℤ, ‖v (j k)‖ ^ 2) + Real.sqrt (∑' k : ℤ, ‖e k‖ ^ 2) := by
    simpa only [show ∀ k, v (j k) + -e k = d k from fun k ↦ by rw [hsplit k]; ring, norm_neg] using
      (tsum_norm_sq_add_sqrt_le (fun k ↦ v (j k)) (fun k ↦ -e k)
        (hv_sum.comp_injective hj_inj) (by simpa only [norm_neg] using he_sum)).2
  have hsqrt_low : (δ_diag - δ_off) * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) ≤
      Real.sqrt (∑' k : ℤ, ‖v (j k)‖ ^ 2) := by
    have h1 : δ_diag * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) ≤ Real.sqrt (∑' k : ℤ, ‖d k‖ ^ 2) := by
      rw [← Real.sqrt_sq hδ_diag.le, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt hd_low
    have h2 : Real.sqrt (∑' k : ℤ, ‖e k‖ ^ 2) ≤ δ_off * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) := by
      rw [← Real.sqrt_sq hδ_off, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt he_bound
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hδ.le) (Real.sqrt_nonneg _)) hsqrt_low 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsq
  exact hsq.trans ((hv_sum.comp_injective hj_inj).tsum_le_tsum_of_inj j hj_inj
    (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hv_sum)

/-! ### Periodized Fourier Gramian and synthesis sampling criterion -/

/-- The shift-invariant synthesis function `ξ ↦ ∑ k ∈ c.support, c k * h (ξ - k)` associated with
a window `h : ℝ → ℂ` and finitely supported coefficients `c : ℤ →₀ ℂ`. -/
def synthesisFun (h : ℝ → ℂ) (c : ℤ →₀ ℂ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ c.support, c k * h (ξ - k)

/-- Definitional equation for `Gabor.synthesisFun`. -/
theorem synthesisFun_def (h : ℝ → ℂ) (c : ℤ →₀ ℂ) (ξ : ℝ) :
    synthesisFun h c ξ = ∑ k ∈ c.support, c k * h (ξ - k) := by rfl

/-- Evaluation formula for `Gabor.synthesisFun`. -/
@[simp, grind =] theorem synthesisFun_apply (h : ℝ → ℂ) (c : ℤ →₀ ℂ) (ξ : ℝ) :
    synthesisFun h c ξ = ∑ k ∈ c.support, c k * h (ξ - k) := by rfl

/-- Periodized Fourier Gramian lower bound: if `h ∈ W(L∞, ℓ¹)`, `0 < A`, and
`A ≤ ∑' n : ℤ, ‖𝓕 h (ω + n)‖ ^ 2` for all `ω ∈ [0, 1]`, then for every `c : ℤ →₀ ℂ`,
`A * ∑ k ∈ c.support, ‖c k‖ ^ 2 ≤ ∫ ξ : ℝ, ‖synthesisFun h c ξ‖ ^ 2 ∂volume`. -/
theorem l2_norm_synthesisFun_ge_of_periodizedFourierGramian {h : ℝ → ℂ}
    (hg : MemWienerShiftSpace h) {A : ℝ} (hA : 0 < A)
    (hG : ∀ ω ∈ Set.Icc (0 : ℝ) 1, A ≤ ∑' n : ℤ, ‖𝓕 h (ω + n)‖ ^ 2)
    (c : ℤ →₀ ℂ) :
    A * (∑ k ∈ c.support, ‖c k‖ ^ 2) ≤ ∫ ξ : ℝ, ‖synthesisFun h c ξ‖ ^ 2 ∂volume := by
  let S : Finset ℤ := c.support
  let s : ℝ → ℂ := synthesisFun h c
  have hs_int : Integrable s volume :=
    integrable_finsetSum S fun k _ ↦ (hg.integrable.comp_sub_right (k : ℝ)).const_mul (c k)
  have hs_memLp : MemLp s 2 volume :=
    memLp_finsetSum S fun k _ ↦
      (hg.memLp_two.comp_measurePreserving
        (measurePreserving_sub_right volume (k : ℝ))).const_mul (c k)
  let P : ℝ → ℂ := fun ω ↦
    ∑ k ∈ S, c k * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)))
  have hFs : ∀ ω : ℝ, 𝓕 s ω = P ω * 𝓕 h ω := fun ω ↦ by
    simp only [Real.fourier_eq', s, synthesisFun_apply, smul_eq_mul, Finset.mul_sum]
    have hint_k : ∀ k ∈ S, Integrable (fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * inner ℝ x ω) * Complex.I) * (c k * h (x - k))) volume :=
      fun k _ ↦ ((hg.integrable.comp_sub_right (k : ℝ)).const_mul (c k)).norm.mono'
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ω) * Complex.I)).aestronglyMeasurable.mul
          ((hg.integrable.comp_sub_right (k : ℝ)).const_mul (c k)).aestronglyMeasurable)
        (.of_forall fun _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [integral_finsetSum S hint_k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_add_right_eq_self _ (k : ℝ), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, add_sub_cancel_right]
    rw [show Complex.exp (↑(-2 * Real.pi * (ω * (y + (k : ℝ)))) * Complex.I) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) +
          ↑(-2 * Real.pi * (ω * y)) * Complex.I) by congr 1; push_cast; ring, Complex.exp_add]
    ring
  have hplanch : ∫⁻ ξ : ℝ, ‖s ξ‖ₑ ^ 2 ∂volume = ∫⁻ ω : ℝ, ‖𝓕 s ω‖ₑ ^ 2 ∂volume := by
    have he := hs_int.eLpNorm_fourier_two_eq hs_memLp
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
          (hs_int.memLp_fourier_two hs_memLp).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hs_memLp.aestronglyMeasurable,
      eLpNorm', eLpNorm', show (2 : ℝ≥0∞).toReal = 2 by norm_num] at he
    simp only [ENNReal.rpow_two] at he
    have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) he
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    exact hpow.symm
  have hP_per : ∀ (ω : ℝ) (n : ℤ), P (ω + n) = P ω := fun ω n ↦
    Finset.sum_congr rfl fun k _ ↦ by
      congr 1
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((ω + (n : ℝ) : ℝ) : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I * ((-(k * n) : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, exp_two_pi_I_int_mul', mul_one]
  have hP_norm_sq : ∫ ω in Set.Ico (0 : ℝ) 1, ‖P ω‖ ^ 2 ∂volume = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [show ((∫ ω in Set.Ico (0 : ℝ) 1, ‖P ω‖ ^ 2 ∂volume : ℝ) : ℂ) =
        Complex.ofRealCLM (∫ ω in Set.Ico (0 : ℝ) 1, ‖P ω‖ ^ 2 ∂volume) from rfl,
      ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        ((by fun_prop : Continuous fun ω : ℝ ↦ ‖P ω‖ ^ 2).continuousOn.integrableOn_Icc.mono_set
          Set.Ico_subset_Icc_self)]
    simp only [Complex.ofRealCLM_apply]
    simp_rw [show ∀ ω : ℝ, ((‖P ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ S, ∑ k₂ ∈ S, (c k₁ * star (c k₂)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₂ - k₁ : ℤ) : ℂ) * (ω : ℂ)) from fun ω ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']; dsimp only [P]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast,
        ← Complex.star_def]
      calc _ = (c k₁ * star (c k₂)) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) * (ω : ℂ))) *
              Complex.exp (-(2 * (Real.pi : ℂ) * -Complex.I * (k₂ : ℂ) * (ω : ℂ)))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring]
    have hint_k : ∀ k₁ k₂ : ℤ, IntegrableOn (fun ω : ℝ ↦ (c k₁ * star (c k₂)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₂ - k₁ : ℤ) : ℂ) * (ω : ℂ)))
        (Set.Ico (0 : ℝ) 1) volume := fun k₁ k₂ ↦
      ((by fun_prop : Continuous fun ω : ℝ ↦ (c k₁ * star (c k₂)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((k₂ - k₁ : ℤ) : ℂ) * (ω : ℂ))).continuousOn.integrableOn_Icc).mono_set
        Set.Ico_subset_Icc_self
    rw [integral_finsetSum S fun k₁ _ ↦ integrable_finsetSum S fun k₂ _ ↦ hint_k k₁ k₂,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [integral_finsetSum S fun k₂ _ ↦ hint_k k₁ k₂,
      Finset.sum_congr rfl fun k₂ _ ↦ show ∫ ω in Set.Ico (0 : ℝ) 1, (c k₁ * star (c k₂)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₂ - k₁ : ℤ) : ℂ) * (ω : ℂ)) ∂volume =
          if k₂ = k₁ then ((‖c k₁‖ ^ 2 : ℝ) : ℂ) else 0 by
        rw [integral_const_mul, integral_Ico_exp_two_pi_I_int']
        by_cases h12 : k₂ = k₁
        · subst h12; simp [Complex.mul_conj']
        · simp [h12, sub_ne_zero.mpr h12],
      Finset.sum_ite_eq' S k₁]; simp only [hk₁, ↓reduceIte]
  have hlow_lint : ENNReal.ofReal (A * ∑ k ∈ S, ‖c k‖ ^ 2) ≤ ∫⁻ ξ : ℝ, ‖s ξ‖ₑ ^ 2 ∂volume := by
    rw [hplanch, lintegral_eq_tsum_Ico_int']
    simp_rw [show ∀ n : ℤ, ∫⁻ ω in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖𝓕 s ω‖ₑ ^ 2 ∂volume =
        ∫⁻ ω in Set.Ico (0 : ℝ) 1, ‖P ω‖ₑ ^ 2 * ‖𝓕 h (ω + n)‖ₑ ^ 2 ∂volume from fun n ↦ by
      rw [setLIntegral_Ico_int_shift']
      exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
        rw [hFs, hP_per, eNorm_mul, mul_pow]]
    rw [← lintegral_tsum (f := fun (n : ℤ) (ω : ℝ) ↦ ‖P ω‖ₑ ^ 2 * ‖𝓕 h (ω + n)‖ₑ ^ 2) fun n ↦
      ((by fun_prop : Continuous P).aestronglyMeasurable.eNorm.pow_const 2).mul
        ((hg.integrable.continuous_fourier.comp
          (by fun_prop : Continuous fun ω : ℝ ↦ ω + (n : ℝ))).aestronglyMeasurable.eNorm.pow_const
          2)]
    calc ENNReal.ofReal (A * ∑ k ∈ S, ‖c k‖ ^ 2)
        = ENNReal.ofReal A * ∫⁻ ω in Set.Ico (0 : ℝ) 1, ‖P ω‖ₑ ^ 2 ∂volume := by
          rw [ENNReal.ofReal_mul hA.le, ← hP_norm_sq,
            ofReal_integral_eq_lintegral_ofReal
              ((by fun_prop : Continuous fun ω : ℝ ↦ ‖P ω‖ ^ 2).continuousOn.integrableOn_Icc
                |>.mono_set Set.Ico_subset_Icc_self) (.of_forall fun _ ↦ sq_nonneg _)]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = ∫⁻ ω in Set.Ico (0 : ℝ) 1, ENNReal.ofReal A * ‖P ω‖ₑ ^ 2 ∂volume :=
          (lintegral_const_mul' _ _ (by simp)).symm
      _ ≤ ∫⁻ ω in Set.Ico (0 : ℝ) 1, ∑' n : ℤ, ‖P ω‖ₑ ^ 2 * ‖𝓕 h (ω + n)‖ₑ ^ 2 ∂volume := by
          refine setLIntegral_mono' measurableSet_Ico fun ω hω ↦ ?_
          rw [ENNReal.tsum_mul_left, mul_comm]; gcongr
          have hGω := hG ω ⟨hω.1, hω.2.le⟩
          have hsumω : Summable (fun n : ℤ ↦ ‖𝓕 h (ω + n)‖ ^ 2) := by
            by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hGω; linarith
          refine (ENNReal.ofReal_le_ofReal hGω).trans ?_
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumω]
          exact le_of_eq (tsum_congr fun _ ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp (hlow_lint.trans_eq
    (show ENNReal.ofReal (∫ ξ : ℝ, ‖s ξ‖ ^ 2 ∂volume) = ∫⁻ ξ : ℝ, ‖s ξ‖ₑ ^ 2 ∂volume by
      rw [ofReal_integral_eq_lintegral_ofReal hs_memLp.norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]).symm)

/-- **Synthesis sampling + periodized Fourier Gramian frame criterion**: if `h ∈ W(L∞, ℓ¹)`,
`0 < a`, `0 < A`, `0 < C_samp`, the synthesis map `c ↦ synthesisFun h c` has a lower `L²` bound
`A`, and uniform sampling at step `a` controls the `L²` norm of `synthesisFun h c` with constant
`C_samp`, then `IsGaborFrame h a 1`. -/
theorem isGaborFrame_one_of_sampling_and_fourierGramian {h : ℝ → ℂ}
    (hg : MemWienerShiftSpace h) {a A C_samp : ℝ} (ha : 0 < a) (hA : 0 < A) (hC : 0 < C_samp)
    (hsynth : ∀ c : ℤ →₀ ℂ,
      A * (∑ k ∈ c.support, ‖c k‖ ^ 2) ≤ ∫ ξ : ℝ, ‖synthesisFun h c ξ‖ ^ 2 ∂volume)
    (hsamp : ∀ (ξ : ℝ) (c : ℤ →₀ ℂ),
      ∫ x : ℝ, ‖synthesisFun h c x‖ ^ 2 ∂volume ≤
        C_samp * ∑' j : ℤ, ‖synthesisFun h c (ξ + a * j)‖ ^ 2) :
    IsGaborFrame h a 1 := by
  refine isGaborFrame_one_of_ronShen_lowerBound hg ha (C := A / C_samp) (div_pos hA hC)
    fun ξ c ↦ ((show (A / C_samp) * (∑ k ∈ c.support, ‖c k‖ ^ 2) ≤
      ∑' j : ℤ, ‖synthesisFun h c (ξ + a * j)‖ ^ 2 by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C_samp]
        exact (hsynth c).trans (hsamp ξ c)).trans_eq (tsum_congr fun _ ↦ by
      congr 2; rw [synthesisFun_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-! ### Active non-vacuity witness -/

/-- Active witness for `ronShen_lowerBound_of_rowSelection_diagDominant`: the indicator window
`1_{[0, 1)}` satisfies all hypotheses of the injective row-selection criterion at `a = 1`,
`δ_off = 0`, `δ_diag = 1`. -/
theorem ronShen_diagDominant_witness_indicator_Ico :
    IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 1 := by
  refine ronShen_lowerBound_of_rowSelection_diagDominant memWienerShiftSpace_indicator_Ico
    zero_lt_one le_rfl zero_lt_one zero_lt_one fun ξ ↦ ?_
  have hoff : ∀ k l : ℤ, l ≠ k →
      ξ + 1 * ((k - ⌊ξ⌋ : ℤ) : ℝ) - (l : ℝ) ∉ Set.Ico (0 : ℝ) 1 := fun k l hlk ⟨h1, h2⟩ ↦ by
    rw [show ξ + 1 * ((k - ⌊ξ⌋ : ℤ) : ℝ) - (l : ℝ) =
      (ξ - (⌊ξ⌋ : ℝ)) + ((k - l : ℤ) : ℝ) by push_cast; ring] at h1 h2
    have hfl1 := sub_nonneg.mpr (Int.floor_le ξ)
    have hfl2 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)
    have : (-1 : ℤ) < k - l := by exact_mod_cast (show (-1 : ℝ) < ((k - l : ℤ) : ℝ) by linarith)
    have : k - l < 1 := by exact_mod_cast (show ((k - l : ℤ) : ℝ) < 1 by linarith)
    omega
  have hzero : ∀ k l : ℤ, (if l = k then (0 : ℝ) else
      ‖Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
        (ξ + 1 * ((k - ⌊ξ⌋ : ℤ) : ℝ) - l)‖) = 0 := fun k l ↦ by
    by_cases hlk : l = k
    · simp [hlk]
    · simp only [hlk, ↓reduceIte]; rw [Set.indicator_of_notMem (hoff k l hlk), norm_zero]
  refine ⟨fun k ↦ k - ⌊ξ⌋, fun _ _ h ↦ by dsimp only at h; omega, fun k ↦ ?_,
    fun k ↦ by simp_rw [hzero k, tsum_zero]; exact le_rfl,
    fun l ↦ by simp_rw [fun k ↦ hzero k l, tsum_zero]; exact le_rfl⟩
  rw [Set.indicator_of_mem (by
    rw [show ξ + 1 * ((k - ⌊ξ⌋ : ℤ) : ℝ) - (k : ℝ) = ξ - (⌊ξ⌋ : ℝ) by push_cast; ring]
    exact ⟨sub_nonneg.mpr (Int.floor_le ξ), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)⟩),
    norm_one]

end Gabor
