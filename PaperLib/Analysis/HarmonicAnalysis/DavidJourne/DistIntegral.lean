module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Reproducing

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Distribution–Integral Commutation, Radial Integrals, and BMO Utilities on `V`

Under standard Lean axioms, analytical infrastructure supporting the paraproduct reduction and
reduced $T(1)$ proof:

* `MeasureTheory.distribution_integral_Icc`, `MeasureTheory.distribution_integral_Ioc`,
  `MeasureTheory.distribution_integral_cube`, `MeasureTheory.distribution_integral_V`:
  commutation of any distribution `Λ : 𝓓'(⊤, ℂ)` with smooth compactly supported parametric
  integrals over intervals, cubes, and `V`.
* `MeasureTheory.integrableOn_dist_rpow_neg_compl_ball`,
  `MeasureTheory.integral_dist_rpow_neg_compl_ball`,
  `MeasureTheory.integrableOn_dist_rpow_neg_ball`,
  `MeasureTheory.integral_dist_rpow_neg_ball`: exact radial power integrals outside and inside
  balls in `V`.
* `MeasureTheory.isDoublingMeasureWith_volume`, `MeasureTheory.exists_bmo_L2_oscillation_V`,
  `MeasureTheory.memLp_restrict_ball_of_memBMO`, `MeasureTheory.integrableOn_bmo_tail`:
  doubling constant of Lebesgue measure, $L^2$ John–Nirenberg oscillation bound, local $L^2$
  regularity, and weighted tail integrability for $\mathrm{BMO}(V; \mathbb{C})$.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section DistIntegral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma iteratedFDeriv_uncurry_snd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU : IsOpen U) {F : P × V → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    (k : ℕ) :
    (∀ p ∈ U, ∀ x : V,
      iteratedFDeriv ℝ k (fun w : V ↦ F (p, w)) x =
        (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (ι := Fin k) (F := ℝ)
          fun _ ↦ ContinuousLinearMap.inr ℝ P V) (iteratedFDeriv ℝ k F (p, x))) ∧
    ContinuousOn (fun q : P × V ↦ iteratedFDeriv ℝ k (fun w : V ↦ F (q.1, w)) q.2)
      (U ×ˢ univ) := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (ι := Fin k) (F := ℝ)
    fun _ ↦ ContinuousLinearMap.inr ℝ P V
  have hopen : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  have hD : ∀ p ∈ U, ∀ x : V,
      iteratedFDeriv ℝ k (fun w : V ↦ F (p, w)) x = L (iteratedFDeriv ℝ k F (p, x)) := by
    intro p hp x
    let s : Set (P × V) := (fun q : P × V ↦ ((p, (0 : V)) + q)) ⁻¹' (U ×ˢ univ)
    have hs_open : IsOpen s := hopen.preimage (continuous_const.add continuous_id)
    have hpre : (ContinuousLinearMap.inr ℝ P V) ⁻¹' s = univ := by
      ext w
      simp [s, hp]
    have hshift : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : P × V ↦ F ((p, 0) + q)) s :=
      hF.comp (contDiffOn_const.add contDiffOn_id) fun _ h ↦ h
    have hcomp : (fun w : V ↦ F (p, w)) =
        (fun q : P × V ↦ F ((p, 0) + q)) ∘ ContinuousLinearMap.inr ℝ P V := by
      ext w; simp
    have hmem : ((0 : P), x) ∈ s := by simp [s, hp]
    have hder := (ContinuousLinearMap.inr ℝ P V).iteratedFDerivWithin_comp_right hshift
      hs_open.uniqueDiffOn (by rw [hpre]; exact uniqueDiffOn_univ) (x := x) hmem (i := k) (by simp)
    rw [hpre, iteratedFDerivWithin_univ, ContinuousLinearMap.inr_apply,
      iteratedFDerivWithin_of_isOpen k hs_open hmem] at hder
    rw [hcomp, hder]
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) k (p, (0 : V)) (0, x)
    have hadd_eq : (p, (0 : V)) + ((0 : P), x) = (p, x) := by ext <;> simp
    rw [hadd_eq] at hadd
    simp only [hadd, L]
    rfl
  refine ⟨hD, ?_⟩
  have hcontF : ContinuousOn (iteratedFDeriv ℝ k F) (U ×ˢ univ) := by
    have h1 := hF.continuousOn_iteratedFDerivWithin (m := k) (by simp) hopen.uniqueDiffOn
    refine h1.congr fun q hq ↦ ?_
    exact (iteratedFDerivWithin_of_isOpen k hopen hq).symm
  exact (L.continuous.comp_continuousOn hcontF).congr fun q hq ↦ hD q.1 hq.1 q.2

private lemma setIntegral_Icc_eq_sum_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (N : ℕ) :
    ∫ t in Icc a b, f t =
      ∑ j : Fin (N + 1),
        ∫ t in Ioc (a + (j : ℕ) * ((b - a) / (N + 1 : ℝ)))
            (a + ((j : ℕ) + 1) * ((b - a) / (N + 1 : ℝ))), f t := by
  set h : ℝ := (b - a) / (N + 1 : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  set x : ℕ → ℝ := fun m ↦ a + (m : ℝ) * h
  have hx_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → x m₁ ≤ x m₂ := fun {m₁ m₂} hm ↦ by
    dsimp only [x]
    have : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
    nlinarith
  have hx_le_b : ∀ m ≤ N + 1, x m ≤ b := fun m hm ↦ by
    have hN : x (N + 1) = b := by
      dsimp only [x, h]
      have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    exact (hx_mono hm).trans_eq hN
  have hsub_Icc : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → m₂ ≤ N + 1 → Ioc (x m₁) (x m₂) ⊆ Icc a b :=
    fun {m₁ m₂} h12 h2 t ht ↦ ⟨(hx_mono (Nat.zero_le m₁)).trans_lt ht.1 |>.le |>
      fun h' ↦ by simpa [x] using h', ht.2.trans (hx_le_b m₂ h2)⟩
  have hint : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → m₂ ≤ N + 1 →
      IntegrableOn f (Ioc (x m₁) (x m₂)) volume := fun {m₁ m₂} h12 h2 ↦
    (hf.integrableOn_Icc).mono_set (hsub_Icc h12 h2)
  have hind : ∀ m ≤ N + 1, ∫ t in Ioc a (x m), f t =
      ∑ j ∈ Finset.range m, ∫ t in Ioc (x j) (x (j + 1)), f t := by
    intro m hm
    induction m with
    | zero => simp [x]
    | succ m ih =>
      have hm_le : m ≤ N + 1 := Nat.le_of_succ_le hm
      have ha_le : a ≤ x m := by simpa [x] using hx_mono (Nat.zero_le m)
      have hm_lt : x m ≤ x (m + 1) := hx_mono (Nat.le_succ m)
      rw [Finset.sum_range_succ, ← ih hm_le, ← setIntegral_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (by simpa [x] using hint (Nat.zero_le m) hm_le) (hint (Nat.le_succ m) hm),
        Ioc_union_Ioc_eq_Ioc ha_le hm_lt]
  have hN1 : x (N + 1) = b := by
    dsimp only [x, h]
    push_cast
    field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← hN1, hind (N + 1) le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [x, Nat.cast_add, Nat.cast_one]

private lemma tendsto_riemannSum_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin (N + 1),
      ((b - a) / (N + 1 : ℝ)) • f (a + (j : ℕ) * ((b - a) / (N + 1 : ℝ))))
      atTop (𝓝 (∫ t in Icc a b, f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun N _ ↦ ?_⟩
    simp [hε]
  have huc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  set η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set h : ℝ := (b - a) / (N + 1 : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) (by positivity)
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (b - a) / δ < (N + 1 : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  rw [dist_eq_norm, setIntegral_Icc_eq_sum_Ioc hab hf N, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin (N + 1),
      h • f (a + (j : ℕ) * h) -
        ∫ t in Ioc (a + (j : ℕ) * h) (a + ((j : ℕ) + 1) * h), f t =
      ∫ t in Ioc (a + (j : ℕ) * h) (a + ((j : ℕ) + 1) * h),
        (f (a + (j : ℕ) * h) - f t) := fun j ↦ by
    set c : ℝ := a + (j : ℕ) * h
    set d : ℝ := a + ((j : ℕ) + 1) * h
    have hcd : d - c = h := by dsimp only [c, d]; ring
    have hconst : h • f c = ∫ _ in Ioc c d, f c := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), hcd]
    have hint_f : IntegrableOn f (Ioc c d) volume := by
      refine (hf.integrableOn_Icc).mono_set fun t ht ↦ ?_
      have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast j.isLt
      have hle_b : d ≤ b := by
        dsimp only [d, h]
        have : (((j : ℕ) + 1 : ℝ) * ((b - a) / (N + 1 : ℝ))) ≤ b - a := by
          calc ((j : ℕ) + 1 : ℝ) * ((b - a) / (N + 1 : ℝ))
              ≤ (N + 1 : ℝ) * ((b - a) / (N + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hj1 hh_pos.le
            _ = b - a := mul_div_cancel₀ _ (by positivity)
        linarith
      have hc_ge : a ≤ c := by dsimp only [c]; nlinarith
      exact ⟨hc_ge.trans ht.1.le, ht.2.trans hle_b⟩
    rw [hconst, ← integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hint_f]
  calc ‖∑ j : Fin (N + 1), (h • f (a + (j : ℕ) * h) -
          ∫ t in Ioc (a + (j : ℕ) * h) (a + ((j : ℕ) + 1) * h), f t)‖
      ≤ ∑ j : Fin (N + 1), ‖∫ t in Ioc (a + (j : ℕ) * h) (a + ((j : ℕ) + 1) * h),
          (f (a + (j : ℕ) * h) - f t)‖ := by
        simp_rw [hterm]
        exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin (N + 1), h * η := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set c : ℝ := a + (j : ℕ) * h
        set d : ℝ := a + ((j : ℕ) + 1) * h
        have hcd : d - c = h := by dsimp only [c, d]; ring
        have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast j.isLt
        have hd_le : d ≤ b := by
          dsimp only [d, h]
          have : (((j : ℕ) + 1 : ℝ) * ((b - a) / (N + 1 : ℝ))) ≤ b - a := by
            calc ((j : ℕ) + 1 : ℝ) * ((b - a) / (N + 1 : ℝ))
                ≤ (N + 1 : ℝ) * ((b - a) / (N + 1 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hj1 hh_pos.le
              _ = b - a := mul_div_cancel₀ _ (by positivity)
          linarith
        have hc_mem : c ∈ Icc a b := ⟨by dsimp only [c]; nlinarith, by linarith⟩
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ t in Ioc c d, ‖f c - f t‖
            ≤ ∫ _ in Ioc c d, η := by
              refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne)
                measurableSet_Ioc fun t ht ↦ ?_
              · have hsub : Ioc c d ⊆ Icc a b := fun t ht ↦
                  ⟨by linarith [hc_mem.1, ht.1], ht.2.trans hd_le⟩
                exact ((continuousOn_const.sub hf).norm.integrableOn_Icc).mono_set hsub
              · have ht_mem : t ∈ Icc a b := ⟨by linarith [hc_mem.1, ht.1], ht.2.trans hd_le⟩
                have hdist : dist c t < δ := by
                  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.1), neg_sub]
                  linarith [ht.2, hcd, hh_lt]
                rw [← dist_eq_norm]
                exact (hδ_uc c hc_mem t ht_mem hdist).le
          _ = h * η := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith), hcd, smul_eq_mul]
    _ = (b - a) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          Nat.cast_add, Nat.cast_one]
        dsimp only [h]
        rw [mul_div_cancel₀ _ (by positivity)]
    _ < ε := by
        rw [show ε = (b - a + 1) * η from (mul_div_cancel₀ ε (by linarith)).symm]
        exact mul_lt_mul_of_pos_right (by linarith) hη

/-- **1D distribution–integral commutation** on a compact interval `Icc a b`: a smooth family
`Φ : ℝ → 𝓓(⊤, ℝ)` supported in a common compact set `K` integrates pointwise to a test function
`Ψ ∈ 𝓓(⊤, ℝ)` with `Λ Ψ = ∫ t in Icc a b, Λ (Φ t)` for every distribution `Λ : 𝓓'(⊤, ℂ)`. -/
theorem distribution_integral_Icc {a b : ℝ} (hab : a ≤ b) {U : Set ℝ} (hU : IsOpen U)
    (hIcc : Icc a b ⊆ U) {K : Set V} (hK : IsCompact K) {Φ : ℝ → 𝓓((⊤ : Opens V), ℝ)}
    (hsupp : ∀ t ∈ Icc a b, tsupport (Φ t : V → ℝ) ⊆ K)
    (hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ Φ q.1 q.2) (U ×ˢ univ)) :
    ∃ Ψ : 𝓓((⊤ : Opens V), ℝ),
      (∀ x : V, Ψ x = ∫ t in Icc a b, Φ t x) ∧
      tsupport (Ψ : V → ℝ) ⊆ K ∧
      ContinuousOn Φ (Icc a b) ∧
      ∀ Λ : 𝓓'((⊤ : Opens V), ℂ), Λ Ψ = ∫ t in Icc a b, Λ (Φ t) := by
  have hD_cont : ∀ k : ℕ, ContinuousOn (fun q : ℝ × V ↦ iteratedFDeriv ℝ k (Φ q.1 : V → ℝ) q.2)
      (U ×ˢ univ) := fun k ↦ (iteratedFDeriv_uncurry_snd hU hdiff k).2
  have hzero_out : ∀ k : ℕ, ∀ t ∈ Icc a b, ∀ x ∉ K, iteratedFDeriv ℝ k (Φ t : V → ℝ) x = 0 :=
    fun k t ht x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (hsupp t ht (tsupport_iteratedFDeriv_subset k hm))
  have hbound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : V,
      ‖iteratedFDeriv ℝ k (Φ t : V → ℝ) x‖ ≤ C := fun k ↦ by
    have hcomp : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
    have hsub : Icc a b ×ˢ K ⊆ U ×ˢ (univ : Set V) := prod_mono hIcc (subset_univ _)
    have hbd := (hcomp.image_of_continuousOn ((hD_cont k).mono hsub).norm).isBounded
    obtain ⟨C, hC⟩ := hbd.subset_closedBall 0
    refine ⟨max C 0, le_max_right _ _, fun t ht x ↦ ?_⟩
    by_cases hx : x ∈ K
    · have hm := mem_closedBall_zero_iff.mp (hC ⟨(t, x), ⟨ht, hx⟩, rfl⟩)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · rw [hzero_out k t ht x hx, norm_zero]
      exact le_max_right _ _
  choose C hC0 hC using hbound
  set F : V → ℝ → ℝ := fun x t ↦ Φ t x
  set p : V → ℝ → FormalMultilinearSeries ℝ V ℝ :=
    fun x t k ↦ iteratedFDeriv ℝ k (Φ t : V → ℝ) x
  have htaylor : HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : V ↦ ∫ t in Icc a b, Φ t x) (fun x k ↦ ∫ t in Icc a b, p x t k) univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (μ := volume.restrict (Icc a b)) (F := F) (bound := fun k _ ↦ C k) (p := p) isOpen_univ
      (fun x _ k _ ↦ ?_)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht x _ k _ ↦ hC k t ht x)
      (fun k _ ↦ integrableOn_const measure_Icc_lt_top.ne)
      (.of_forall fun t ↦ hasFTaylorSeriesUpToOn_univ_iff.mpr (Φ t).contDiff.ftaylorSeries)
    have hcont_t : ContinuousOn (fun t : ℝ ↦ p x t k) (Icc a b) :=
      (hD_cont k).comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
        ⟨hIcc ht, mem_univ x⟩
    exact hcont_t.aestronglyMeasurable measurableSet_Icc
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : V ↦ ∫ t in Icc a b, Φ t x) :=
    contDiffOn_univ.mp htaylor.contDiffOn
  have hΨ_supp : tsupport (fun x : V ↦ ∫ t in Icc a b, Φ t x) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra hxK
    apply hx
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hsupp t ht hm)
  let Ψ : 𝓓((⊤ : Opens V), ℝ) :=
    { toFun := fun x ↦ ∫ t in Icc a b, Φ t x
      contDiff' := hΨ_smooth
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport _).trans hΨ_supp)
      tsupport_subset' := subset_univ _ }
  have hΨ_der : ∀ (k : ℕ) (x : V),
      iteratedFDeriv ℝ k (Ψ : V → ℝ) x = ∫ t in Icc a b, p x t k := fun k x ↦ by
    have h1 := htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
      uniqueDiffOn_univ (mem_univ x)
    rw [iteratedFDerivWithin_univ] at h1
    exact h1.symm
  have hΦ_contOn : ContinuousOn Φ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro ⟨t₀, ht₀⟩
    refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (subset_univ _)
      (fun t : Icc a b ↦ hsupp t.val t.property) fun k _ ↦ ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hcomp : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
    have hsub : Icc a b ×ˢ K ⊆ U ×ˢ (univ : Set V) := prod_mono hIcc (subset_univ _)
    have huc := hcomp.uniformContinuousOn_of_continuous ((hD_cont k).mono hsub)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have hmem : (Subtype.val ⁻¹' Metric.ball t₀ δ : Set (Icc a b)) ∈ 𝓝 (⟨t₀, ht₀⟩ : Icc a b) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds t₀ hδ)
    filter_upwards [hmem] with t ht x
    simp only [Set.domRestrict_apply]
    by_cases hx : x ∈ K
    · have hdist : dist (t₀, x) (t.val, x) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
        exact Metric.mem_ball.mp ht
      exact hδ_uc (t₀, x) ⟨ht₀, hx⟩ (t.val, x) ⟨t.property, hx⟩ hdist
    · rw [hzero_out k t₀ ht₀ x hx, hzero_out k t.val t.property x hx, dist_self]
      exact hε
  refine ⟨Ψ, fun _ ↦ rfl, hΨ_supp, hΦ_contOn, fun Λ ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hΨ0 : Ψ = 0 := by ext x; simp [Ψ]
    rw [hΨ0, map_zero]
    simp
  have hcoe_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → 𝓓((⊤ : Opens V), ℝ))
      (w : V), ((∑ i ∈ s, g i : 𝓓((⊤ : Opens V), ℝ)) : V → ℝ) w = ∑ i ∈ s, g i w := by
    intro ι _ s g w
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
  set S : ℕ → 𝓓((⊤ : Opens V), ℝ) := fun N ↦
    ∑ j : Fin (N + 1),
      ((b - a) / (N + 1 : ℝ)) • Φ (a + (j : ℕ) * ((b - a) / (N + 1 : ℝ)))
  have hS_supp : ∀ N : ℕ, tsupport (S N : V → ℝ) ⊆ K := fun N ↦ by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra hxK
    apply hx
    have hval : (S N : V → ℝ) x = ∑ j : Fin (N + 1),
        ((b - a) / (N + 1 : ℝ)) * Φ (a + (j : ℕ) * ((b - a) / (N + 1 : ℝ))) x := by
      dsimp only [S]
      rw [hcoe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hval]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_mem : a + (j : ℕ) * ((b - a) / (N + 1 : ℝ)) ∈ Icc a b := by
      have hh : 0 ≤ (b - a) / (N + 1 : ℝ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
      have hj_le : (j : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast j.isLt.le
      refine ⟨by nlinarith, ?_⟩
      have : (j : ℝ) * ((b - a) / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * ((b - a) / (N + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hj_le hh
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hsupp _ hj_mem hm), mul_zero]
  have hS_tendsto : Tendsto S atTop (𝓝 Ψ) := by
    refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (subset_univ _) hS_supp
      fun k _ ↦ ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    set η : ℝ := ε / (b - a + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    have hcomp : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
    have hsub : Icc a b ×ˢ K ⊆ U ×ˢ (univ : Set V) := prod_mono hIcc (subset_univ _)
    have huc := hcomp.uniformContinuousOn_of_continuous ((hD_cont k).mono hsub)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    filter_upwards [eventually_ge_atTop N₀] with N hN x
    set h : ℝ := (b - a) / (N + 1 : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) (by positivity)
    have hh_lt : h < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (b - a) / δ < (N + 1 : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
      linarith [(div_lt_iff₀ hδ).mp h1]
    have hS_der : iteratedFDeriv ℝ k (S N : V → ℝ) x =
        ∑ j : Fin (N + 1), h • p x (a + (j : ℕ) * h) k := by
      have hfn : (S N : V → ℝ) = fun w : V ↦
          ∑ j : Fin (N + 1), h • (Φ (a + (j : ℕ) * h) : V → ℝ) w := by
        ext w
        dsimp only [S]
        rw [hcoe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [h]
      rw [hfn, iteratedFDeriv_fun_sum_apply
        (fun j _ ↦ (((Φ _).contDiff.const_smul h).of_le (by simp)).contDiffAt)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact iteratedFDeriv_const_smul_apply (a := h)
        (((Φ (a + (j : ℕ) * h)).contDiff.of_le (by simp)).contDiffAt)
    have hcont_t : ContinuousOn (fun t : ℝ ↦ p x t k) (Icc a b) :=
      (hD_cont k).comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
        ⟨hIcc ht, mem_univ x⟩
    rw [dist_comm, dist_eq_norm, hS_der, hΨ_der k x, setIntegral_Icc_eq_sum_Ioc hab hcont_t N,
      ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin (N + 1), (h • p x (a + (j : ℕ) * h) k -
            ∫ t in Ioc (a + (j : ℕ) * h) (a + ((j : ℕ) + 1) * h), p x t k)‖
        ≤ ∑ j : Fin (N + 1), ‖h • p x (a + (j : ℕ) * h) k -
            ∫ t in Ioc (a + (j : ℕ) * h) (a + ((j : ℕ) + 1) * h), p x t k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin (N + 1), h * η := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          set c : ℝ := a + (j : ℕ) * h
          set d : ℝ := a + ((j : ℕ) + 1) * h
          have hcd : d - c = h := by dsimp only [c, d]; ring
          have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast j.isLt
          have hd_le : d ≤ b := by
            dsimp only [d, h]
            have : (((j : ℕ) + 1 : ℝ) * ((b - a) / (N + 1 : ℝ))) ≤ b - a := by
              calc ((j : ℕ) + 1 : ℝ) * ((b - a) / (N + 1 : ℝ))
                  ≤ (N + 1 : ℝ) * ((b - a) / (N + 1 : ℝ)) :=
                    mul_le_mul_of_nonneg_right hj1 hh_pos.le
                _ = b - a := mul_div_cancel₀ _ (by positivity)
            linarith
          have hc_mem : c ∈ Icc a b := ⟨by dsimp only [c]; nlinarith, by linarith⟩
          have hsub_Icc : Ioc c d ⊆ Icc a b := fun t ht ↦
            ⟨by linarith [hc_mem.1, ht.1], ht.2.trans hd_le⟩
          have hconst : h • p x c k = ∫ _ in Ioc c d, p x c k := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith), hcd]
          rw [hconst, ← integral_sub (integrableOn_const measure_Ioc_lt_top.ne)
            ((hcont_t.integrableOn_Icc).mono_set hsub_Icc)]
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ t in Ioc c d, ‖p x c k - p x t k‖
              ≤ ∫ _ in Ioc c d, η := by
                refine setIntegral_mono_on
                  (((continuousOn_const.sub hcont_t).norm.integrableOn_Icc).mono_set hsub_Icc)
                  (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦ ?_
                by_cases hx : x ∈ K
                · have ht_mem := hsub_Icc ht
                  have hdist : dist (c, x) (t, x) < δ := by
                    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                      abs_of_neg (sub_neg.mpr ht.1), neg_sub]
                    linarith [ht.2, hcd, hh_lt]
                  rw [← dist_eq_norm]
                  exact (hδ_uc (c, x) ⟨hc_mem, hx⟩ (t, x) ⟨ht_mem, hx⟩ hdist).le
                · dsimp only [p]
                  rw [hzero_out k c hc_mem x hx, hzero_out k t (hsub_Icc ht) x hx, sub_self,
                    norm_zero]
                  exact hη.le
            _ = h * η := by
                rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (by linarith), hcd, smul_eq_mul]
      _ = (b - a) * η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            Nat.cast_add, Nat.cast_one]
          dsimp only [h]
          rw [mul_div_cancel₀ _ (by positivity)]
      _ < ε := by
          rw [show ε = (b - a + 1) * η from (mul_div_cancel₀ ε (by linarith)).symm]
          exact mul_lt_mul_of_pos_right (by linarith) hη
  have hΛ_lhs : Tendsto (fun N : ℕ ↦ Λ (S N)) atTop (𝓝 (Λ Ψ)) :=
    (Λ.continuous.tendsto Ψ).comp hS_tendsto
  have hΛ_rhs : Tendsto (fun N : ℕ ↦ Λ (S N)) atTop (𝓝 (∫ t in Icc a b, Λ (Φ t))) := by
    have hcont_Λ : ContinuousOn (fun t : ℝ ↦ Λ (Φ t)) (Icc a b) :=
      Λ.continuous.comp_continuousOn hΦ_contOn
    have h1 := tendsto_riemannSum_Icc hab hcont_Λ
    refine h1.congr fun N ↦ ?_
    simp [S, map_sum, map_smul]
  exact tendsto_nhds_unique hΛ_lhs hΛ_rhs

/-- **1D distribution–integral commutation** on a half-open interval `Ioc a b`. -/
theorem distribution_integral_Ioc {a b : ℝ} (hab : a ≤ b) {U : Set ℝ} (hU : IsOpen U)
    (hIcc : Icc a b ⊆ U) {K : Set V} (hK : IsCompact K) {Φ : ℝ → 𝓓((⊤ : Opens V), ℝ)}
    (hsupp : ∀ t ∈ Icc a b, tsupport (Φ t : V → ℝ) ⊆ K)
    (hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ Φ q.1 q.2) (U ×ˢ univ)) :
    ∃ Ψ : 𝓓((⊤ : Opens V), ℝ),
      (∀ x : V, Ψ x = ∫ t in Ioc a b, Φ t x) ∧
      tsupport (Ψ : V → ℝ) ⊆ K ∧
      ContinuousOn Φ (Icc a b) ∧
      ∀ Λ : 𝓓'((⊤ : Opens V), ℂ), Λ Ψ = ∫ t in Ioc a b, Λ (Φ t) := by
  obtain ⟨Ψ, hΨ, hΨK, hcont, hcomm⟩ := distribution_integral_Icc hab hU hIcc hK hsupp hdiff
  exact ⟨Ψ, fun x ↦ (hΨ x).trans integral_Icc_eq_integral_Ioc, hΨK, hcont,
    fun Λ ↦ (hcomm Λ).trans integral_Icc_eq_integral_Ioc⟩

/-- **Multi-dimensional cube distribution–integral commutation** by induction on `d`. -/
theorem distribution_integral_cube (d : ℕ) {a b : ℝ} (hab : a ≤ b) {K : Set V} (hK : IsCompact K)
    {Φ : (Fin d → ℝ) → 𝓓((⊤ : Opens V), ℝ)} (hsupp : ∀ p, tsupport (Φ p : V → ℝ) ⊆ K)
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin d → ℝ) × V ↦ Φ q.1 q.2)) :
    ∃ Ψ : 𝓓((⊤ : Opens V), ℝ),
      (∀ x : V, Ψ x = ∫ p in Set.pi univ (fun _ : Fin d ↦ Icc a b), Φ p x) ∧
      tsupport (Ψ : V → ℝ) ⊆ K ∧
      ∀ Λ : 𝓓'((⊤ : Opens V), ℂ),
        Λ Ψ = ∫ p in Set.pi univ (fun _ : Fin d ↦ Icc a b), Λ (Φ p) := by
  induction d with
  | zero =>
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [show (univ : Set (Fin 0 → ℝ)) = Set.pi univ (fun _ : Fin 0 ↦ univ) by ext; simp,
        MeasureTheory.volume_pi_pi]
      simp
    refine ⟨Φ 0, fun x ↦ ?_, hsupp 0, fun Λ ↦ ?_⟩
    · have hQ : Set.pi univ (fun _ : Fin 0 ↦ Icc a b) = (univ : Set (Fin 0 → ℝ)) := by
        ext p; simp
      rw [hQ, Measure.restrict_univ,
        show (fun p : Fin 0 → ℝ ↦ Φ p x) = fun _ ↦ Φ 0 x from
          funext fun p ↦ by rw [Subsingleton.elim p 0],
        integral_const, Measure.real_def, hvol0, ENNReal.toReal_one, one_smul]
    · have hQ : Set.pi univ (fun _ : Fin 0 ↦ Icc a b) = (univ : Set (Fin 0 → ℝ)) := by
        ext p; simp
      rw [hQ, Measure.restrict_univ,
        show (fun p : Fin 0 → ℝ ↦ Λ (Φ p)) = fun _ ↦ Λ (Φ 0) from
          funext fun p ↦ by rw [Subsingleton.elim p 0],
        integral_const, Measure.real_def, hvol0, ENNReal.toReal_one, one_smul]
  | succ d ih =>
    have hcons_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : (ℝ × (Fin d → ℝ)) × V ↦ Φ (Fin.cons q.1.1 q.1.2) q.2) := by
      change ContDiff ℝ (⊤ : ℕ∞)
        ((fun q : (Fin (d + 1) → ℝ) × V ↦ Φ q.1 q.2) ∘
          fun q : (ℝ × (Fin d → ℝ)) × V ↦ (Fin.cons q.1.1 q.1.2, q.2))
      refine hdiff.comp ?_
      refine ContDiff.prodMk ?_ contDiff_snd
      refine contDiff_pi.mpr fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [Function.comp_def] using
          (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := Fin d → ℝ)).comp
            (contDiff_fst (𝕜 := ℝ) (E := ℝ × (Fin d → ℝ)) (F := V))
      · simpa [Function.comp_def] using
          (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp
            ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin d → ℝ)).comp
              (contDiff_fst (𝕜 := ℝ) (E := ℝ × (Fin d → ℝ)) (F := V)))
    have hstep : ∀ p : Fin d → ℝ, ∃ Φ₁p : 𝓓((⊤ : Opens V), ℝ),
        (∀ x : V, Φ₁p x = ∫ t in Icc a b, Φ (Fin.cons t p) x) ∧
        tsupport (Φ₁p : V → ℝ) ⊆ K ∧
        ∀ Λ : 𝓓'((⊤ : Opens V), ℂ), Λ Φ₁p = ∫ t in Icc a b, Λ (Φ (Fin.cons t p)) := by
      intro p
      have hdiff_p : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ Φ (Fin.cons q.1 p) q.2)
          (univ ×ˢ univ) := by
        have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × V ↦ Φ (Fin.cons q.1 p) q.2) := by
          change ContDiff ℝ (⊤ : ℕ∞)
            ((fun q : (ℝ × (Fin d → ℝ)) × V ↦ Φ (Fin.cons q.1.1 q.1.2) q.2) ∘
              fun q : ℝ × V ↦ ((q.1, p), q.2))
          exact hcons_smooth.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
        exact hcomp.contDiffOn
      obtain ⟨Φ₁p, h1, h2, _, h3⟩ := distribution_integral_Icc hab isOpen_univ (subset_univ _) hK
        (fun t _ ↦ hsupp (Fin.cons t p)) hdiff_p
      exact ⟨Φ₁p, h1, h2, h3⟩
    choose Φ₁ hΦ₁_val hΦ₁_supp hΦ₁_comm using hstep
    have hΦ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin d → ℝ) × V ↦ Φ₁ q.1 q.2) := by
      have heq : (fun q : (Fin d → ℝ) × V ↦ Φ₁ q.1 q.2) =
          fun q : (Fin d → ℝ) × V ↦ ∫ t in Icc a b, Φ (Fin.cons t q.1) q.2 := by
        ext ⟨p, x⟩; exact hΦ₁_val p x
      rw [heq]
      refine ContDiff.parametric_integral (f := fun (q : (Fin d → ℝ) × V) (t : ℝ) ↦
          Φ (Fin.cons t q.1) q.2) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne ?_
      change ContDiff ℝ (⊤ : ℕ∞)
        ((fun q : (ℝ × (Fin d → ℝ)) × V ↦ Φ (Fin.cons q.1.1 q.1.2) q.2) ∘
          fun q : ((Fin d → ℝ) × V) × ℝ ↦ ((q.2, q.1.1), q.1.2))
      exact hcons_smooth.comp
        ((contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst)).prodMk
          (contDiff_snd.comp contDiff_fst))
    obtain ⟨Ψ, hΨ_val, hΨ_supp, hΨ_comm⟩ := ih hΦ₁_supp hΦ₁_smooth
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have he_apply : ∀ t : ℝ, ∀ p : Fin d → ℝ, e (t, p) = Fin.cons t p := fun t p ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
    have hQ_pre : e ⁻¹' Set.pi univ (fun _ : Fin (d + 1) ↦ Icc a b) =
        Icc a b ×ˢ Set.pi univ (fun _ : Fin d ↦ Icc a b) := by
      ext ⟨t, p⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, he_apply]
      exact ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨ht, hp⟩ i ↦ Fin.cases ht hp i⟩
    have hfub : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {g : (Fin (d + 1) → ℝ) → E}, Continuous g →
        ∫ p in Set.pi univ (fun _ : Fin d ↦ Icc a b), ∫ t in Icc a b, g (Fin.cons t p) =
          ∫ q in Set.pi univ (fun _ : Fin (d + 1) ↦ Icc a b), g q := fun {E} _ _ {g} hg ↦ by
      have he_cont : Continuous (e : ℝ × (Fin d → ℝ) → Fin (d + 1) → ℝ) := by
        have : (e : ℝ × (Fin d → ℝ) → Fin (d + 1) → ℝ) = fun z ↦ Fin.cons z.1 z.2 := by
          ext ⟨t, p⟩ i; simp [he_apply]
        rw [this]
        exact continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦
          (continuous_apply j).comp continuous_snd) i
      have hint_prod : Integrable (fun z : ℝ × (Fin d → ℝ) ↦ g (e z))
          ((volume.restrict (Icc a b)).prod
            (volume.restrict (Set.pi univ (fun _ : Fin d ↦ Icc a b)))) := by
        rw [Measure.prod_restrict]
        exact (hg.comp he_cont).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding g
        (Set.pi univ (fun _ : Fin (d + 1) ↦ Icc a b)), hQ_pre,
        show (volume : Measure (ℝ × (Fin d → ℝ))).restrict
          (Icc a b ×ˢ Set.pi univ (fun _ : Fin d ↦ Icc a b)) =
          (volume.restrict (Icc a b)).prod
            (volume.restrict (Set.pi univ (fun _ : Fin d ↦ Icc a b))) from
          (Measure.prod_restrict _ _).symm,
        integral_prod_symm _ hint_prod]
      exact integral_congr_ae (.of_forall fun p ↦ integral_congr_ae (.of_forall fun t ↦ by
        simp only [he_apply]))
    have hΦ_cont : Continuous Φ := TestFunction.continuous_of_contDiff_uncurry hK (subset_univ _)
      hsupp hdiff
    refine ⟨Ψ, fun x ↦ ?_, hΨ_supp, fun Λ ↦ ?_⟩
    · rw [hΨ_val x]
      simp_rw [hΦ₁_val]
      exact hfub (hdiff.continuous.comp (continuous_id.prodMk continuous_const))
    · rw [hΨ_comm Λ]
      simp_rw [hΦ₁_comm]
      exact hfub (Λ.continuous.comp hΦ_cont)

/-- **Full-space distribution–integral commutation** on `V`: if `Φ : V → 𝓓(⊤, ℝ)` is jointly
smooth, vanishes outside a compact set `M`, and has test supports inside a compact set `K`, then
`Ψ(x) = ∫ y, Φ y x` lies in `𝓓(⊤, ℝ)` with `Λ Ψ = ∫ y, Λ (Φ y)` for every `Λ : 𝓓'(⊤, ℂ)`. -/
theorem distribution_integral_V [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {M K : Set V} (hM : IsCompact M) (hK : IsCompact K)
    {Φ : V → 𝓓((⊤ : Opens V), ℝ)} (hM_supp : ∀ y ∉ M, Φ y = 0)
    (hK_supp : ∀ y : V, tsupport (Φ y : V → ℝ) ⊆ K)
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) (fun q : V × V ↦ Φ q.1 q.2)) :
    ∃ Ψ : 𝓓((⊤ : Opens V), ℝ),
      (∀ x : V, Ψ x = ∫ y : V, Φ y x) ∧
      tsupport (Ψ : V → ℝ) ⊆ K ∧
      Continuous Φ ∧
      ∀ Λ : 𝓓'((⊤ : Opens V), ℂ), Λ Ψ = ∫ y : V, Λ (Φ y) := by
  set d := finrank ℝ V
  set b := stdOrthonormalBasis ℝ V
  let e : (Fin d → ℝ) ≃L[ℝ] V :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.trans
      b.repr.symm.toContinuousLinearEquiv
  have he_mp : MeasurePreserving e volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))
  have he_comp : IsCompact (e ⁻¹' M) := e.toHomeomorph.isCompact_preimage.mpr hM
  obtain ⟨R, hR⟩ := he_comp.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set Q : Set (Fin d → ℝ) := Set.pi univ (fun _ : Fin d ↦ Icc (-max R 1) (max R 1))
  have hMQ : e ⁻¹' M ⊆ Q := fun c hc i _ ↦ by
    have hnorm : ‖c‖ ≤ R := mem_closedBall_zero_iff.mp (hR hc)
    have hi : |c i| ≤ R := (norm_le_pi_norm c i).trans hnorm
    have hle : |c i| ≤ max R 1 := hi.trans (le_max_left R 1)
    exact abs_le.mp hle
  have hQ_zero : ∀ c ∉ Q, Φ (e c) = 0 := fun c hc ↦ hM_supp (e c) fun hm ↦ hc (hMQ hm)
  have hdiff_e : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin d → ℝ) × V ↦ Φ (e q.1) q.2) :=
    hdiff.comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨Ψ, hΨ_val, hΨ_supp, hΨ_comm⟩ := distribution_integral_cube d
    (a := -max R 1) (b := max R 1) (by linarith [le_max_right R 1]) hK
    (fun c ↦ hK_supp (e c)) hdiff_e
  have hΦ_cont : Continuous Φ :=
    TestFunction.continuous_of_contDiff_uncurry hK (subset_univ _) hK_supp hdiff
  have hint_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : V → E), (∀ y ∉ M, g y = 0) →
      ∫ c in Q, g (e c) = ∫ y : V, g y := fun {E} _ _ g hg ↦ by
    rw [← he_mp.integral_comp e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc ↦
      hg (e c) fun hm ↦ hc (hMQ hm)
  refine ⟨Ψ, fun x ↦ ?_, hΨ_supp, hΦ_cont, fun Λ ↦ ?_⟩
  · rw [hΨ_val x]
    exact hint_eq (fun y ↦ Φ y x) fun y hy ↦ by rw [hM_supp y hy]; rfl
  · rw [hΨ_comm Λ]
    exact hint_eq (fun y ↦ Λ (Φ y)) fun y hy ↦ by rw [hM_supp y hy, map_zero]

end DistIntegral

section RadialPowerIntegrals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Tail integrability of `dist y x ^ (-(n + δ))` outside `ball x r` (`δ > 0`, `r > 0`). -/
theorem integrableOn_dist_rpow_neg_compl_ball (x : V) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    IntegrableOn (fun y : V ↦ dist y x ^ (-((finrank ℝ V : ℝ) + δ))) (ball x r)ᶜ volume := by
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hmeas : Measurable (fun y : V ↦ dist y x ^ (-((n : ℝ) + δ))) :=
    (continuous_id.dist continuous_const).measurable.pow_const _
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball.compl]
  have hshift : ∫⁻ y : V, (ball x r)ᶜ.indicator (fun y ↦ ‖dist y x ^ (-((n : ℝ) + δ))‖ₑ) y =
      ∫⁻ z : V, (ball (0 : V) r)ᶜ.indicator (fun z ↦ ‖‖z‖ ^ (-((n : ℝ) + δ))‖ₑ) z := by
    rw [← lintegral_add_right_eq_self _ x]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ (ball (0 : V) r)ᶜ
    · have hmem : z + x ∈ (ball x r)ᶜ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hmem, indicator_of_mem hz, dist_eq_norm, add_sub_cancel_right]
    · have hnot : z + x ∉ (ball x r)ᶜ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  rw [hshift]
  set h : ℝ → ℝ≥0∞ := (Ici r).indicator fun ρ ↦ ENNReal.ofReal (ρ ^ (-((n : ℝ) + δ)))
  have hh_meas : Measurable h :=
    (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ici
  have heq : (fun z : V ↦ (ball (0 : V) r)ᶜ.indicator
      (fun z ↦ ‖‖z‖ ^ (-((n : ℝ) + δ))‖ₑ) z) = fun z : V ↦ h ‖z‖ := by
    ext z
    dsimp only [h]
    by_cases hz : r ≤ ‖z‖
    · have hmem : z ∈ (ball (0 : V) r)ᶜ := by simp [mem_ball, not_lt.mpr hz]
      rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr hz),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)]
    · have hnot : z ∉ (ball (0 : V) r)ᶜ := by simp [mem_ball, not_le.mp hz]
      rw [indicator_of_notMem hnot, indicator_of_notMem (by simpa [mem_Ici] using hz)]
  rw [heq, lintegral_comp_norm hh_meas]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ?_
  have hIci : ∫⁻ ρ in Ioi (0 : ℝ), h ρ * ENNReal.ofReal (ρ ^ (n - 1)) =
      ∫⁻ ρ in Ici r, ENNReal.ofReal (ρ ^ (-1 - δ)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun ρ ↦ ?_
    dsimp only [h]
    by_cases hρ : r ≤ ρ
    · have hρ0 : 0 < ρ := hr.trans_le hρ
      rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_mem (mem_Ici.mpr hρ),
        indicator_of_mem (mem_Ici.mpr hρ),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _), ← Real.rpow_natCast ρ (n - 1),
        ← Real.rpow_add hρ0]
      congr 2
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
    · have hnot_r : ρ ∉ Ici r := by simpa [mem_Ici] using hρ
      rw [indicator_of_notMem hnot_r]
      by_cases hρ0 : 0 < ρ
      · rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_notMem hnot_r, zero_mul]
      · rw [indicator_of_notMem (by simpa [mem_Ioi] using hρ0)]
  rw [hIci, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hint1 : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (-1 - δ)) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hr
  rw [← ofReal_integral_eq_lintegral_ofReal hint1
    ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ ↦ Real.rpow_nonneg (hr.trans hρ).le _)]
  exact ENNReal.ofReal_lt_top

/-- Exact value of `∫ y in (ball x r)ᶜ, dist y x ^ (-(n + δ))`. -/
theorem integral_dist_rpow_neg_compl_ball (x : V) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∫ y in (ball x r)ᶜ, dist y x ^ (-((finrank ℝ V : ℝ) + δ)) =
      (finrank ℝ V : ℝ) * (volume (ball (0 : V) 1)).toReal / δ * r ^ (-δ) := by
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hint := integrableOn_dist_rpow_neg_compl_ball x hr hδ
  rw [← integral_indicator measurableSet_ball.compl]
  have hshift : ∫ y : V, (ball x r)ᶜ.indicator (fun y ↦ dist y x ^ (-((n : ℝ) + δ))) y =
      ∫ z : V, (ball (0 : V) r)ᶜ.indicator (fun z ↦ ‖z‖ ^ (-((n : ℝ) + δ))) z := by
    rw [← integral_add_right_eq_self _ x]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ (ball (0 : V) r)ᶜ
    · have hmem : z + x ∈ (ball x r)ᶜ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hmem, indicator_of_mem hz, dist_eq_norm, add_sub_cancel_right]
    · have hnot : z + x ∉ (ball x r)ᶜ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  rw [hshift]
  set h : ℝ → ℝ := (Ici r).indicator fun ρ ↦ ρ ^ (-((n : ℝ) + δ))
  have hh_meas : Measurable h := (measurable_id.pow_const _).indicator measurableSet_Ici
  have heq : (fun z : V ↦ (ball (0 : V) r)ᶜ.indicator (fun z ↦ ‖z‖ ^ (-((n : ℝ) + δ))) z) =
      fun z : V ↦ h ‖z‖ := by
    ext z
    dsimp only [h]
    by_cases hz : r ≤ ‖z‖
    · rw [indicator_of_mem (by simp [mem_ball, not_lt.mpr hz]), indicator_of_mem (mem_Ici.mpr hz)]
    · rw [indicator_of_notMem (by simp [mem_ball, not_le.mp hz]),
        indicator_of_notMem (by simpa [mem_Ici] using hz)]
  have hint_z : Integrable (fun z : V ↦ h ‖z‖) volume := by
    rw [← heq]
    have h0 := (integrable_indicator_iff measurableSet_ball.compl).mpr hint
    have h1 := h0.comp_add_right x
    refine h1.congr (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ (ball (0 : V) r)ᶜ
    · have hmem : z + x ∈ (ball x r)ᶜ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hmem, indicator_of_mem hz, dist_eq_norm, add_sub_cancel_right]
    · have hnot : z + x ∉ (ball x r)ᶜ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  rw [heq, integral_comp_norm hh_meas hint_z]
  have h1d : ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) * h ρ = r ^ (-δ) / δ := by
    have hcongr : ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) * h ρ =
        ∫ ρ in Ioi r, ρ ^ (-1 - δ) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_Ici_eq_integral_Ioi,
        ← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (.of_forall fun ρ ↦ ?_)
      dsimp only [h]
      by_cases hρ : r ≤ ρ
      · have hρ0 : 0 < ρ := hr.trans_le hρ
        rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_mem (mem_Ici.mpr hρ),
          indicator_of_mem (mem_Ici.mpr hρ),
          ← Real.rpow_natCast ρ (n - 1), ← Real.rpow_add hρ0]
        congr 1
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        linarith
      · have hnot_r : ρ ∉ Ici r := by simpa [mem_Ici] using hρ
        rw [indicator_of_notMem hnot_r]
        by_cases hρ0 : 0 < ρ
        · rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_notMem hnot_r, mul_zero]
        · rw [indicator_of_notMem (by simpa [mem_Ioi] using hρ0)]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith) hr]
    have hexp : (-1 - δ) + 1 = -δ := by ring
    rw [hexp]
    field_simp [hδ.ne']
  rw [h1d]
  ring

/-- Local integrability of `dist y x ^ (-α)` on `ball x r` (`α < n`). -/
theorem integrableOn_dist_rpow_neg_ball (x : V) (r : ℝ) {α : ℝ}
    (hα : α < (finrank ℝ V : ℝ)) :
    IntegrableOn (fun y : V ↦ dist y x ^ (-α)) (ball x r) volume := by
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hmeas : Measurable (fun y : V ↦ dist y x ^ (-α)) :=
    (continuous_id.dist continuous_const).measurable.pow_const _
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball]
  have hshift : ∫⁻ y : V, (ball x r).indicator (fun y ↦ ‖dist y x ^ (-α)‖ₑ) y =
      ∫⁻ z : V, (ball (0 : V) r).indicator (fun z ↦ ‖‖z‖ ^ (-α)‖ₑ) z := by
    rw [← lintegral_add_right_eq_self _ x]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : V) r
    · have hmem : z + x ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hmem, indicator_of_mem hz, dist_eq_norm, add_sub_cancel_right]
    · have hnot : z + x ∉ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  rw [hshift]
  set h : ℝ → ℝ≥0∞ := (Iio r).indicator fun ρ ↦ ENNReal.ofReal (ρ ^ (-α))
  have hh_meas : Measurable h :=
    (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Iio
  have heq : (fun z : V ↦ (ball (0 : V) r).indicator (fun z ↦ ‖‖z‖ ^ (-α)‖ₑ) z) =
      fun z : V ↦ h ‖z‖ := by
    ext z
    dsimp only [h]
    by_cases hz : ‖z‖ < r
    · rw [indicator_of_mem (by simp [mem_ball, hz]), indicator_of_mem (mem_Iio.mpr hz),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)]
    · rw [indicator_of_notMem (by simp [mem_ball, hz]),
        indicator_of_notMem (by simpa [mem_Iio] using hz)]
  rw [heq, lintegral_comp_norm hh_meas]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ?_
  have hIoo : ∫⁻ ρ in Ioi (0 : ℝ), h ρ * ENNReal.ofReal (ρ ^ (n - 1)) =
      ∫⁻ ρ in Ioc (0 : ℝ) r, ENNReal.ofReal (ρ ^ ((n : ℝ) - 1 - α)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun ρ ↦ ?_
    dsimp only [h]
    by_cases hρ : ρ ∈ Ioo (0 : ℝ) r
    · rw [indicator_of_mem (mem_Ioi.mpr hρ.1), indicator_of_mem (mem_Iio.mpr hρ.2),
        indicator_of_mem hρ,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.1.le _), ← Real.rpow_natCast ρ (n - 1),
        ← Real.rpow_add hρ.1]
      congr 2
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
    · rw [indicator_of_notMem hρ]
      by_cases hρ0 : 0 < ρ
      · have hnot : ρ ∉ Iio r := fun hm ↦ hρ ⟨hρ0, hm⟩
        rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_notMem hnot, zero_mul]
      · rw [indicator_of_notMem (by simpa [mem_Ioi] using hρ0)]
  rw [hIoo]
  have hint1 : IntegrableOn (fun ρ : ℝ ↦ ρ ^ ((n : ℝ) - 1 - α)) (Ioc 0 r) volume := by
    have hgt : (-1 : ℝ) < (n : ℝ) - 1 - α := by linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hgt).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint1
    ((ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦ Real.rpow_nonneg hρ.1.le _)]
  exact ENNReal.ofReal_lt_top

/-- Exact value of `∫ y in ball x r, dist y x ^ (-α)` (`α < n`, `r > 0`). -/
theorem integral_dist_rpow_neg_ball (x : V) {r α : ℝ} (hr : 0 < r)
    (hα : α < (finrank ℝ V : ℝ)) :
    ∫ y in ball x r, dist y x ^ (-α) =
      (finrank ℝ V : ℝ) * (volume (ball (0 : V) 1)).toReal / ((finrank ℝ V : ℝ) - α) *
        r ^ ((finrank ℝ V : ℝ) - α) := by
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hint := integrableOn_dist_rpow_neg_ball x r hα
  rw [← integral_indicator measurableSet_ball]
  have hshift : ∫ y : V, (ball x r).indicator (fun y ↦ dist y x ^ (-α)) y =
      ∫ z : V, (ball (0 : V) r).indicator (fun z ↦ ‖z‖ ^ (-α)) z := by
    rw [← integral_add_right_eq_self _ x]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ ball (0 : V) r
    · have hmem : z + x ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hmem, indicator_of_mem hz, dist_eq_norm, add_sub_cancel_right]
    · have hnot : z + x ∉ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  rw [hshift]
  set h : ℝ → ℝ := (Iio r).indicator fun ρ ↦ ρ ^ (-α)
  have hh_meas : Measurable h := (measurable_id.pow_const _).indicator measurableSet_Iio
  have heq : (fun z : V ↦ (ball (0 : V) r).indicator (fun z ↦ ‖z‖ ^ (-α)) z) =
      fun z : V ↦ h ‖z‖ := by
    ext z
    dsimp only [h]
    by_cases hz : ‖z‖ < r
    · rw [indicator_of_mem (by simp [mem_ball, hz]), indicator_of_mem (mem_Iio.mpr hz)]
    · rw [indicator_of_notMem (by simp [mem_ball, hz]),
        indicator_of_notMem (by simpa [mem_Iio] using hz)]
  have hint_z : Integrable (fun z : V ↦ h ‖z‖) volume := by
    rw [← heq]
    have h0 := (integrable_indicator_iff measurableSet_ball).mpr hint
    have h1 := h0.comp_add_right x
    refine h1.congr (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ ball (0 : V) r
    · have hmem : z + x ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hmem, indicator_of_mem hz, dist_eq_norm, add_sub_cancel_right]
    · have hnot : z + x ∉ ball x r := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  rw [heq, integral_comp_norm hh_meas hint_z]
  have h1d : ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) * h ρ = r ^ ((n : ℝ) - α) / ((n : ℝ) - α) := by
    have hcongr : ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) * h ρ =
        ∫ ρ in Ioc (0 : ℝ) r, ρ ^ ((n : ℝ) - 1 - α) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun ρ ↦ ?_)
      dsimp only [h]
      by_cases hρ : ρ ∈ Ioo (0 : ℝ) r
      · rw [indicator_of_mem (mem_Ioi.mpr hρ.1), indicator_of_mem (mem_Iio.mpr hρ.2),
          indicator_of_mem hρ,
          ← Real.rpow_natCast ρ (n - 1), ← Real.rpow_add hρ.1]
        congr 1
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        linarith
      · rw [indicator_of_notMem hρ]
        by_cases hρ0 : 0 < ρ
        · have hnot : ρ ∉ Iio r := fun hm ↦ hρ ⟨hρ0, hm⟩
          rw [indicator_of_mem hρ0, indicator_of_notMem hnot, mul_zero]
        · rw [indicator_of_notMem hρ0]
    rw [hcongr, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (n : ℝ) - 1 - α))]
    have hexp : (n : ℝ) - 1 - α + 1 = (n : ℝ) - α := by ring
    rw [hexp, Real.zero_rpow (by linarith), sub_zero]
  rw [h1d]
  ring

end RadialPowerIntegrals

section DoublingAndBMO

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] in
/-- Lebesgue measure on `V` is doubling with constant `2 ^ (finrank ℝ V)`. -/
theorem isDoublingMeasureWith_volume :
    IsDoublingMeasureWith (2 ^ finrank ℝ V) (volume : Measure V) := fun x r hr ↦ by
  rw [Measure.addHaar_closedBall_mul volume x zero_le_two hr.le,
    Measure.addHaar_closedBall_center volume x, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]
  exact le_of_eq (by push_cast; rfl)

omit [Nontrivial V] in
private lemma bmoSeminorm_comp_repr_symm (b : V → ℂ) :
    TauCeti.bmoSeminorm (b ∘ (stdOrthonormalBasis ℝ V).repr.symm)
      (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ V)))) =
      TauCeti.bmoSeminorm b volume := by
  set B := stdOrthonormalBasis ℝ V
  set e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := B.repr
  have hmp : MeasurePreserving e volume volume := B.measurePreserving_repr
  have hball : ∀ (c : EuclideanSpace ℝ (Fin (finrank ℝ V))) (r : ℝ),
      e ⁻¹' ball c r = ball (e.symm c) r := fun c r ↦ by
    ext x
    simp only [mem_preimage, mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply]
  have havg : ∀ (c : EuclideanSpace ℝ (Fin (finrank ℝ V))) (r : ℝ),
      (⨍ y in ball c r, b (e.symm y) ∂volume) = ⨍ x in ball (e.symm c) r, b x ∂volume :=
    fun c r ↦ by
      rw [setAverage_eq, setAverage_eq]
      have hvol : volume (ball c r) = volume (ball (e.symm c) r) := by
        rw [← hball c r,
          hmp.measure_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
      have hint : ∫ y in ball c r, b (e.symm y) ∂volume =
          ∫ x in ball (e.symm c) r, b x ∂volume := by
        rw [← hmp.setIntegral_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding
          (fun y ↦ b (e.symm y)) (ball c r), hball c r]
        exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp
      rw [Measure.real_def, Measure.real_def, hvol, hint]
  have hosc : ∀ (c : EuclideanSpace ℝ (Fin (finrank ℝ V))) (r : ℝ),
      (⨍⁻ y in ball c r,
        ‖b (e.symm y) - ⨍ z in ball c r, b (e.symm z) ∂volume‖ₑ ∂volume) =
      ⨍⁻ x in ball (e.symm c) r, ‖b x - ⨍ z in ball (e.symm c) r, b z ∂volume‖ₑ ∂volume :=
    fun c r ↦ by
      rw [setLAverage_eq, setLAverage_eq, havg c r]
      have hvol : volume (ball c r) = volume (ball (e.symm c) r) := by
        rw [← hball c r,
          hmp.measure_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
      have hlint : ∫⁻ y in ball c r,
          ‖b (e.symm y) - ⨍ z in ball (e.symm c) r, b z ∂volume‖ₑ ∂volume =
          ∫⁻ x in ball (e.symm c) r,
            ‖b x - ⨍ z in ball (e.symm c) r, b z ∂volume‖ₑ ∂volume := by
        rw [← hmp.setLIntegral_comp_preimage_emb
          e.toHomeomorph.isOpenEmbedding.measurableEmbedding
          (fun y ↦ ‖b (e.symm y) - ⨍ z in ball (e.symm c) r, b z ∂volume‖ₑ) (ball c r), hball c r]
        exact setLIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp
      rw [hvol, hlint]
  refine le_antisymm (TauCeti.bmoSeminorm_le fun c r ↦ ?_) (TauCeti.bmoSeminorm_le fun c r ↦ ?_)
  · simpa only [Function.comp_apply, hosc c r] using
      TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume (e.symm c) r
  · have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm (b ∘ e.symm) volume (e c) r
    simpa only [Function.comp_apply, hosc (e c) r, e.symm_apply_apply] using h1

/-- **$L^2$ John–Nirenberg oscillation bound on `V`**: there is a dimensional constant `C : ℝ≥0`
such that for every locally integrable `b : V → ℂ` and every ball `ball c r`,
`⨍⁻_{B(c, r)} ‖b - b_{B(c, r)}‖ₑ ^ 2 ≤ C * bmoSeminorm b volume ^ 2`. -/
theorem exists_bmo_L2_oscillation_V :
    ∃ C : ℝ≥0, ∀ (b : V → ℂ), LocallyIntegrable b volume → ∀ (c : V) (r : ℝ),
      ⨍⁻ x in ball c r, ‖b x - ⨍ y in ball c r, b y‖ₑ ^ (2 : ℝ) ≤
        C * TauCeti.bmoSeminorm b volume ^ (2 : ℝ) := by
  let _ : Nonempty (Fin (finrank ℝ V)) := Fin.pos_iff_nonempty.mp (finrank_pos (R := ℝ) (M := V))
  obtain ⟨C, hC⟩ := TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow
    (ι := Fin (finrank ℝ V)) (p := 2) two_pos
  refine ⟨C, fun b hb c r ↦ ?_⟩
  set B := stdOrthonormalBasis ℝ V
  set e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := B.repr
  have hmp : MeasurePreserving e volume volume := B.measurePreserving_repr
  have hmp_symm : MeasurePreserving e.symm volume volume := B.measurePreserving_repr_symm
  have hb_loc : LocallyIntegrable (b ∘ e.symm) volume := by
    intro y
    obtain ⟨U, hU, hint⟩ := hb (e.symm y)
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    exact (hmp_symm.integrableOn_comp_preimage
      e.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding).mpr hint
  have hball : e ⁻¹' ball (e c) r = ball c r := by
    ext x
    simp only [mem_preimage, mem_ball, ← e.isometry.dist_eq]
  have hvol : volume (ball (e c) r) = volume (ball c r) := by
    rw [← hball, hmp.measure_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding]
  have havg : (⨍ y in ball (e c) r, b (e.symm y) ∂volume) = ⨍ x in ball c r, b x ∂volume := by
    rw [setAverage_eq, setAverage_eq, Measure.real_def, Measure.real_def, hvol]
    have hint : ∫ y in ball (e c) r, b (e.symm y) ∂volume = ∫ x in ball c r, b x ∂volume := by
      rw [← hmp.setIntegral_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding
        (fun y ↦ b (e.symm y)) (ball (e c) r), hball]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp
    rw [hint]
  have hstep := hC hb_loc (e c) r
  rw [bmoSeminorm_comp_repr_symm b] at hstep
  refine le_trans ?_ hstep
  rw [setLAverage_eq, setLAverage_eq, hvol]
  have hlint : ∫⁻ y in ball (e c) r,
      ‖(b ∘ e.symm) y - ⨍ z in ball (e c) r, (b ∘ e.symm) z ∂volume‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ x in ball c r, ‖b x - ⨍ z in ball c r, b z ∂volume‖ₑ ^ (2 : ℝ) ∂volume := by
    simp only [Function.comp_apply, havg]
    rw [← hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding
      (fun y ↦ ‖b (e.symm y) - ⨍ z in ball c r, b z ∂volume‖ₑ ^ (2 : ℝ)) (ball (e c) r), hball]
    exact setLIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp
  rw [hlint]

/-- Every `b ∈ BMO(V; ℂ)` belongs to `L²` on every open ball. -/
theorem memLp_restrict_ball_of_memBMO {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (c : V) (r : ℝ) : MemLp b 2 (volume.restrict (ball c r)) := by
  obtain ⟨C, hC⟩ := exists_bmo_L2_oscillation_V (V := V)
  have hsub : MemLp (fun x : V ↦ b x - ⨍ y in ball c r, b y) 2 (volume.restrict (ball c r)) := by
    have hm : AEStronglyMeasurable (fun x : V ↦ b x - ⨍ y in ball c r, b y)
        (volume.restrict (ball c r)) :=
      hb.locallyIntegrable.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hosc := hC b hb.locallyIntegrable c r
    rw [setLAverage_eq] at hosc
    rcases eq_or_ne (volume (ball c r)) 0 with h0 | h0
    · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]; exact ENNReal.zero_ne_top
    · have hle := (ENNReal.div_le_iff h0 measure_ball_lt_top.ne).mp hosc
      refine (hle.trans_lt ?_).ne
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.rpow_lt_top_of_nonneg two_pos.le hb.bmoSeminorm_ne_top))
        measure_ball_lt_top
  let _ : IsFiniteMeasure (volume.restrict (ball c r)) := ⟨by simp [measure_ball_lt_top]⟩
  have hconst : MemLp (fun _ : V ↦ ⨍ y in ball c r, b y) 2 (volume.restrict (ball c r)) :=
    memLp_const _
  exact (hsub.add hconst).ae_eq (.of_forall fun x ↦ by simp)

/-- Weighted tail integrability for `b ∈ BMO(V; ℂ)`:
`∫_{y ∉ B(x₀, R)} ‖b y - b_{B(x₀, R)}‖ * dist y x₀ ^ (-(n + δ)) < ∞` for all `R > 0`, `δ > 0`. -/
theorem integrableOn_bmo_tail {b : V → ℂ} (hb : TauCeti.MemBMO b volume) (x₀ : V)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    IntegrableOn
      (fun y : V ↦ ‖b y - ⨍ z in ball x₀ R, b z‖ * dist y x₀ ^ (-((finrank ℝ V : ℝ) + δ)))
      (ball x₀ R)ᶜ volume := by
  set n := finrank ℝ V
  set M := TauCeti.bmoSeminorm b volume
  have hM_top : M ≠ ∞ := hb.bmoSeminorm_ne_top
  have hmeas : AEStronglyMeasurable
      (fun y : V ↦ ‖b y - ⨍ z in ball x₀ R, b z‖ * dist y x₀ ^ (-((n : ℝ) + δ)))
      (volume.restrict (ball x₀ R)ᶜ) :=
    ((hb.locallyIntegrable.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm).mul
      ((continuous_id.dist continuous_const).measurable.pow_const _).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  set A : ℕ → Set V := fun j ↦ ball x₀ (2 ^ (j + 1) * R) \ ball x₀ (2 ^ j * R)
  have hcover : (ball x₀ R)ᶜ ⊆ ⋃ j : ℕ, A j := fun y hy ↦ by
    have hge : R ≤ dist y x₀ := not_lt.mp hy
    obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 ^ j * R ≤ dist y x₀ ∧ dist y x₀ < 2 ^ (j + 1) * R := by
      have hpos : 1 ≤ dist y x₀ / R := (one_le_div hR).mpr hge
      obtain ⟨k, hk⟩ : ∃ k : ℕ, dist y x₀ / R < (2 : ℝ) ^ (k + 1) := by
        obtain ⟨k, hk⟩ := exists_nat_gt (dist y x₀ / R)
        refine ⟨k, hk.trans ?_⟩
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))
      have hshell : ∀ m : ℕ, dist y x₀ / R < (2 : ℝ) ^ (m + 1) →
          ∃ j : ℕ, (2 : ℝ) ^ j ≤ dist y x₀ / R ∧ dist y x₀ / R < (2 : ℝ) ^ (j + 1) := by
        intro m
        induction m with
        | zero => intro hm; exact ⟨0, by simpa using hpos, hm⟩
        | succ m ih =>
          intro hm
          by_cases hle : (2 : ℝ) ^ (m + 1) ≤ dist y x₀ / R
          · exact ⟨m + 1, hle, hm⟩
          · exact ih (not_le.mp hle)
      obtain ⟨j, hj1, hj2⟩ := hshell k hk
      exact ⟨j, (le_div_iff₀ hR).mp hj1, (div_lt_iff₀ hR).mp hj2⟩
    exact mem_iUnion.mpr ⟨j, ⟨hj.2, not_lt.mpr hj.1⟩⟩
  have hstep : ∀ j : ℕ,
      ∫⁻ y in A j, ‖‖b y - ⨍ z in ball x₀ R, b z‖ * dist y x₀ ^ (-((n : ℝ) + δ))‖ₑ ≤
        ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal) * R ^ (-δ)) *
          ((j + 3 : ℕ) * 2 ^ n * M) * ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ j) := fun j ↦ by
    have hrj : 0 < 2 ^ j * R := by positivity
    have hrj1 : 0 < 2 ^ (j + 1) * R := by positivity
    have hdist_le : ∀ y ∈ A j,
        dist y x₀ ^ (-((n : ℝ) + δ)) ≤ (2 ^ j * R) ^ (-((n : ℝ) + δ)) := fun y hy ↦ by
      have hge : 2 ^ j * R ≤ dist y x₀ := not_lt.mp hy.2
      rw [Real.rpow_neg (hrj.le.trans hge), Real.rpow_neg hrj.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hrj _) (Real.rpow_le_rpow hrj.le hge (by positivity))
    have hvol : volume (ball x₀ (2 ^ (j + 1) * R)) =
        ENNReal.ofReal ((2 ^ (j + 1) * R) ^ n) * volume (ball (0 : V) 1) := by
      rw [Measure.addHaar_ball volume x₀ hrj1.le]
    have hosc_j : ∫⁻ y in ball x₀ (2 ^ (j + 1) * R),
        ‖b y - ⨍ z in ball x₀ (2 ^ (j + 1) * R), b z‖ₑ ≤
        M * volume (ball x₀ (2 ^ (j + 1) * R)) := by
      have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume x₀
        (2 ^ (j + 1) * R)
      rw [setLAverage_eq] at h1
      exact (ENNReal.div_le_iff (measure_ball_pos volume x₀ hrj1).ne' measure_ball_lt_top.ne).mp h1
    have havg_diff : ‖(⨍ z in ball x₀ (2 ^ (j + 1) * R), b z) - ⨍ z in ball x₀ R, b z‖ₑ ≤
        (j + 2 + 1 : ℕ) * 2 ^ n * M := by
      have h1 := TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le
        hb.locallyIntegrable.aestronglyMeasurable x₀ hR (j + 1)
      have h0 := TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le
        hb.locallyIntegrable.aestronglyMeasurable x₀ hR 0
      rw [pow_zero, one_mul] at h0
      have htri : ‖(⨍ z in ball x₀ (2 ^ (j + 1) * R), b z) - ⨍ z in ball x₀ R, b z‖ₑ ≤
          ‖(⨍ z in ball x₀ (2 ^ (j + 1) * R), b z) - ⨍ z in ball x₀ (2 * R), b z‖ₑ +
          ‖(⨍ z in ball x₀ R, b z) - ⨍ z in ball x₀ (2 * R), b z‖ₑ := by
        simpa only [eDist_eq_eNorm_sub] using
          edist_triangle_right (⨍ z in ball x₀ (2 ^ (j + 1) * R), b z)
            (⨍ z in ball x₀ R, b z) (⨍ z in ball x₀ (2 * R), b z)
      calc ‖(⨍ z in ball x₀ (2 ^ (j + 1) * R), b z) - ⨍ z in ball x₀ R, b z‖ₑ
          ≤ ((j + 1 : ℕ) + 1) * 2 ^ n * M + ((0 : ℕ) + 1) * 2 ^ n * M :=
            htri.trans (add_le_add h1 h0)
        _ = ((j + 2 + 1 : ℕ) : ℝ≥0∞) * 2 ^ n * M := by push_cast; ring
    have hball_int : ∫⁻ y in ball x₀ (2 ^ (j + 1) * R), ‖b y - ⨍ z in ball x₀ R, b z‖ₑ ≤
        ((j + 3 : ℕ) * 2 ^ n * M + M) * volume (ball x₀ (2 ^ (j + 1) * R)) := by
      calc ∫⁻ y in ball x₀ (2 ^ (j + 1) * R), ‖b y - ⨍ z in ball x₀ R, b z‖ₑ
          ≤ ∫⁻ y in ball x₀ (2 ^ (j + 1) * R),
              (‖b y - ⨍ z in ball x₀ (2 ^ (j + 1) * R), b z‖ₑ +
               ‖(⨍ z in ball x₀ (2 ^ (j + 1) * R), b z) - ⨍ z in ball x₀ R, b z‖ₑ) := by
            refine lintegral_mono fun y ↦ ?_
            simpa only [eDist_eq_eNorm_sub] using
              edist_triangle (b y) (⨍ z in ball x₀ (2 ^ (j + 1) * R), b z)
                (⨍ z in ball x₀ R, b z)
        _ = (∫⁻ y in ball x₀ (2 ^ (j + 1) * R),
              ‖b y - ⨍ z in ball x₀ (2 ^ (j + 1) * R), b z‖ₑ) +
            ‖(⨍ z in ball x₀ (2 ^ (j + 1) * R), b z) - ⨍ z in ball x₀ R, b z‖ₑ *
              volume (ball x₀ (2 ^ (j + 1) * R)) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ M * volume (ball x₀ (2 ^ (j + 1) * R)) +
              ((j + 3 : ℕ) * 2 ^ n * M) * volume (ball x₀ (2 ^ (j + 1) * R)) := by
            gcongr
        _ = ((j + 3 : ℕ) * 2 ^ n * M + M) * volume (ball x₀ (2 ^ (j + 1) * R)) := by ring
    have hle_M : ((j + 3 : ℕ) * 2 ^ n * M + M) ≤ 2 * ((j + 3 : ℕ) * 2 ^ n * M) := by
      have h1 : (1 : ℝ≥0∞) ≤ (j + 3 : ℕ) * 2 ^ n := by
        have h1a : (1 : ℝ≥0∞) ≤ (j + 3 : ℕ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_pos _)
        have h1b : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := one_le_pow₀ (by norm_num)
        simpa using mul_le_mul' h1a h1b
      calc ((j + 3 : ℕ) * 2 ^ n * M + M)
          ≤ (j + 3 : ℕ) * 2 ^ n * M + (j + 3 : ℕ) * 2 ^ n * M :=
            add_le_add le_rfl (by simpa using mul_le_mul_left h1 M)
        _ = 2 * ((j + 3 : ℕ) * 2 ^ n * M) := by rw [two_mul]
    calc ∫⁻ y in A j, ‖‖b y - ⨍ z in ball x₀ R, b z‖ * dist y x₀ ^ (-((n : ℝ) + δ))‖ₑ
        ≤ ∫⁻ y in A j, ‖b y - ⨍ z in ball x₀ R, b z‖ₑ *
            ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ))) := by
          have hae_rhs : AEMeasurable
              (fun y : V ↦ ‖b y - ⨍ z in ball x₀ R, b z‖ₑ *
                ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ))))
              (volume.restrict (A j)) :=
            ((hb.locallyIntegrable.aestronglyMeasurable.restrict.sub
              aestronglyMeasurable_const).eNorm).mul_const _
          refine setLIntegral_mono_ae hae_rhs (.of_forall fun y hy ↦ ?_)
          rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hdist_le y hy)) _
      _ ≤ ∫⁻ y in ball x₀ (2 ^ (j + 1) * R), ‖b y - ⨍ z in ball x₀ R, b z‖ₑ *
            ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ))) :=
          lintegral_mono_set sdiff_subset
      _ = (∫⁻ y in ball x₀ (2 ^ (j + 1) * R), ‖b y - ⨍ z in ball x₀ R, b z‖ₑ) *
            ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ))) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ (2 * ((j + 3 : ℕ) * 2 ^ n * M) * volume (ball x₀ (2 ^ (j + 1) * R))) *
            ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ))) := by
          gcongr; exact hball_int.trans (mul_le_mul_left hle_M _)
      _ = ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal) * R ^ (-δ)) *
            ((j + 3 : ℕ) * 2 ^ n * M) * ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ j) := by
          have hreal : (2 : ℝ) * ((2 ^ (j + 1) * R) ^ n * (volume (ball (0 : V) 1)).toReal *
              (2 ^ j * R) ^ (-((n : ℝ) + δ))) =
              (2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal * R ^ (-δ)) *
                ((2 : ℝ) ^ (-δ)) ^ j := by
            have hneg_split : (2 ^ j * R) ^ (-((n : ℝ) + δ)) =
                (((2 : ℝ) ^ j) ^ n * R ^ n * (((2 : ℝ) ^ j) ^ δ * R ^ δ))⁻¹ := by
              rw [Real.rpow_neg hrj.le, Real.rpow_add hrj, Real.rpow_natCast, mul_pow,
                Real.mul_rpow (by positivity) hR.le]
            have h2pow : (2 ^ (j + 1) * R) ^ n = 2 ^ n * ((2 : ℝ) ^ j) ^ n * R ^ n := by
              rw [mul_pow, pow_succ, mul_pow]; ring
            have h2d : ((2 : ℝ) ^ (-δ)) ^ j = (((2 : ℝ) ^ j) ^ δ)⁻¹ := by
              rw [Real.rpow_neg zero_le_two, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ δ) j,
                ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
                Real.rpow_natCast]
            rw [hneg_split, h2pow, h2d, Real.rpow_neg hR.le]
            have h2ne : ((2 : ℝ) ^ j) ^ n ≠ 0 := by positivity
            have hRne : R ^ n ≠ 0 := by positivity
            have h2dne : ((2 : ℝ) ^ j) ^ δ ≠ 0 := by positivity
            have hRdne : R ^ δ ≠ 0 := by positivity
            field_simp [h2ne, hRne, h2dne, hRdne]
            ring
          have hvol_ofReal : volume (ball x₀ (2 ^ (j + 1) * R)) =
              ENNReal.ofReal ((2 ^ (j + 1) * R) ^ n) *
                ENNReal.ofReal (volume (ball (0 : V) 1)).toReal := by
            rw [hvol, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
          calc (2 * ((j + 3 : ℕ) * 2 ^ n * M) * volume (ball x₀ (2 ^ (j + 1) * R))) *
                ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ)))
              = (ENNReal.ofReal 2 * (ENNReal.ofReal ((2 ^ (j + 1) * R) ^ n) *
                  ENNReal.ofReal (volume (ball (0 : V) 1)).toReal *
                  ENNReal.ofReal ((2 ^ j * R) ^ (-((n : ℝ) + δ))))) *
                ((j + 3 : ℕ) * 2 ^ n * M) := by
                rw [hvol_ofReal, ENNReal.ofReal_ofNat]; ring
            _ = ENNReal.ofReal (2 * ((2 ^ (j + 1) * R) ^ n * (volume (ball (0 : V) 1)).toReal *
                  (2 ^ j * R) ^ (-((n : ℝ) + δ)))) * ((j + 3 : ℕ) * 2 ^ n * M) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal * R ^ (-δ)) *
                  ((2 : ℝ) ^ (-δ)) ^ j) * ((j + 3 : ℕ) * 2 ^ n * M) := by rw [hreal]
            _ = ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal) * R ^ (-δ)) *
                  ((j + 3 : ℕ) * 2 ^ n * M) * ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ j) := by
                rw [ENNReal.ofReal_mul (by positivity)]; ring
  have hsum : ∫⁻ y in (ball x₀ R)ᶜ,
      ‖‖b y - ⨍ z in ball x₀ R, b z‖ * dist y x₀ ^ (-((n : ℝ) + δ))‖ₑ ≤
      ∑' j : ℕ, ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal) * R ^ (-δ)) *
        ((j + 3 : ℕ) * 2 ^ n * M) * ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ j) :=
    (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hstep))
  refine lt_of_le_of_lt hsum ?_
  set C₀ : ℝ≥0∞ := ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal) * R ^ (-δ)) *
    (2 ^ n * M)
  have hC₀_top : C₀ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) hM_top)
  have hfactor : (∑' j : ℕ, ENNReal.ofReal ((2 ^ (n + 1) * (volume (ball (0 : V) 1)).toReal) *
      R ^ (-δ)) * ((j + 3 : ℕ) * 2 ^ n * M) * ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ j)) =
      C₀ * ∑' j : ℕ, ENNReal.ofReal (((j + 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (-δ)) ^ j) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    dsimp only [C₀]; ring
  rw [hfactor]
  refine ENNReal.mul_lt_top hC₀_top.lt_top ?_
  set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
  have hsumm : Summable (fun j : ℕ ↦ ((j + 3 : ℕ) : ℝ) * r ^ j) := by
    have h1 : Summable (fun j : ℕ ↦ (j : ℝ) * r ^ j) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
    have h2 : Summable (fun j : ℕ ↦ (3 : ℝ) * r ^ j) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left 3
    refine (h1.add h2).congr fun j ↦ ?_
    push_cast; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm]
  exact ENNReal.ofReal_lt_top

end DoublingAndBMO

end MeasureTheory

end
