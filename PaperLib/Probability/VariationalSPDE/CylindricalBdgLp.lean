module

public import PaperLib.Probability.VariationalSPDE.CylindricalSmoothIto

/-!
# Da Prato–Zabczyk $L^p$ Moment Inequality for Cylindrical Wiener Integrals

Builds on `ProbabilityTheory.integral_norm_rpow_le_setIntegral_of_bounded` via first-hitting-time
localization, Young absorption, and Fatou's lemma to establish the Da Prato–Zabczyk $L^p$ moment
inequality for $p \ge 2$ on a separable complete real Hilbert driver space `U` and a complete real
Hilbert target space `H`:

$$\mathbb{E}\bigl[\|I_b - I_a\|_H^p\bigr]
  \le \left(\frac{p(p-1)}{2}\right)^{p/2} (b - a)^{p/2 - 1}
    \mathbb{E}\!\left[\int_a^b \|\Phi_s\|_{\mathcal{L}_2(U, H)}^p\,\mathrm{d}s\right]$$

together with simultaneous `MemLp (fun ω ↦ I b ω - I a ω) (ENNReal.ofReal p) P`, the $[0, t]$
specialization, and the Fubini-swapped outer time-integral versions.

## Main declarations

* `ProbabilityTheory.integral_setIntegral_hilbertSchmidtNorm_rpow_swap`: Fubini exchange of
  expectation and time integral for `‖Φ s ω‖_HS ^ p` on `Ioc a b`.
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.memLp_and_integral_norm_sub_rpow_le`:
  increment Da Prato–Zabczyk $L^p$ membership and moment bound on `[a, b] ⊆ [0, T]` for `2 ≤ p`.
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le`:
  Da Prato–Zabczyk $L^p$ membership and moment bound on `[0, t] ⊆ [0, T]` for `2 ≤ p`.
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.integral_norm_sub_rpow_le_setIntegral`:
  Fubini-swapped increment $L^p$ moment bound on `Ioc a b`.
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.integral_norm_rpow_le_setIntegral`:
  Fubini-swapped `[0, t]` $L^p$ moment bound on `Icc 0 t`.

## References

* Georgy Chargaziya, Alexei Daletskii, *Stochastic differential equations in a scale of Hilbert
  spaces 2. Global solutions*, arXiv:2107.11875 (2021) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 3: Fubini swap and Da Prato–Zabczyk $L^p$ moment inequalities -/

section DaPratoZabczykLp

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma aestronglyMeasurable_prod_hilbertSchmidtNorm_rpow
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (e : HilbertBasis κ ℝ U)
    {T a b : ℝ≥0} (hbT : b ≤ T) {p : ℝ} (hp : 0 ≤ p)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt) :
    AEStronglyMeasurable
      (fun q : Ω × ℝ ↦ (Φ q.2.toNNReal q.1).hilbertSchmidtNorm ^ p)
      (P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))) := by
  have hsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦ_prog hΦ_hs
  have hrpow_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm ^ p) := by
    intro t ht
    have hc : Continuous (fun x : ℝ ↦ (Real.sqrt x) ^ p) :=
      Real.continuous_sqrt.rpow_const fun _ ↦ Or.inr hp
    have heq : (fun q : Iic t × Ω ↦ (Φ q.1 q.2).hilbertSchmidtNorm ^ p) =
        fun q : Iic t × Ω ↦ (Real.sqrt ((Φ q.1 q.2).hilbertSchmidtNorm ^ 2)) ^ p := by
      funext q
      rw [Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
    rw [heq]
    exact hc.comp_stronglyMeasurable (hsq_prog t ht)
  let φ : Ω × ℝ → Iic T × Ω := fun q ↦ (⟨min q.2.toNNReal T, min_le_right _ _⟩, q.1)
  have hφ : @Measurable (Ω × ℝ) (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    (((continuous_real_toNNReal.measurable.comp measurable_snd).min measurable_const).subtype_mk
      ).prodMk (fun s hs ↦ measurable_fst (ℱ.le T s hs))
  have hsm : StronglyMeasurable
      (fun q : Ω × ℝ ↦ (Φ (min q.2.toNNReal T) q.1).hilbertSchmidtNorm ^ p) :=
    (hrpow_prog T le_rfl).comp_measurable hφ
  refine hsm.aestronglyMeasurable.congr ?_
  have hae : ∀ᵐ q : Ω × ℝ ∂(P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))),
      q.2 ∈ Ioc (a : ℝ) (b : ℝ) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_restrict_mem measurableSet_Ioc)
  exact hae.mono fun q hq ↦ by
    dsimp only
    rw [min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hbT)]

/-- **Fubini exchange** of expectation and time integral for `(Φ s ω).hilbertSchmidtNorm ^ p` on
`Ioc a b` (`b ≤ T`, `0 ≤ p`) for any strongly progressive Hilbert–Schmidt integrand `Φ`. -/
theorem integral_setIntegral_hilbertSchmidtNorm_rpow_swap
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    (e : HilbertBasis κ ℝ U) {T a b : ℝ≥0} (hbT : b ≤ T) {p : ℝ} (hp : 0 ≤ p)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Ioc (a : ℝ) (b : ℝ)))
    (hΦ_int_p : Integrable
      (fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P) :
    ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) ∂P =
      ∫ s in Ioc (a : ℝ) (b : ℝ), (∫ ω, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p ∂P) := by
  have hprod : Integrable
      (fun q : Ω × ℝ ↦ (Φ q.2.toNNReal q.1).hilbertSchmidtNorm ^ p)
      (P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))) := by
    rw [integrable_prod_iff
      (aestronglyMeasurable_prod_hilbertSchmidtNorm_rpow e hbT hp hΦ_prog hΦ_hs)]
    refine ⟨hΦ_ae_p, hΦ_int_p.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (Real.norm_of_nonneg (Real.rpow_nonneg
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p)).symm)⟩
  exact integral_integral_swap hprod

private lemma young_rpow_two_mul {p δ x y : ℝ} (hp : 2 < p) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (p - 2) * y ^ 2 ≤
      ((p - 2) / p) * δ * x ^ p + (2 / p) * δ ^ (-(p - 2) / 2) * y ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 2) / p := by positivity
  have hw2 : 0 ≤ 2 / p := by positivity
  have hw12 : (p - 2) / p + 2 / p = 1 := by field_simp [hp0.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (mul_nonneg hδ.le (Real.rpow_nonneg hx p))
    (mul_nonneg (Real.rpow_nonneg hδ.le (-(p - 2) / 2)) (Real.rpow_nonneg hy p)) hw12
  have ha : (δ * x ^ p) ^ ((p - 2) / p) = δ ^ ((p - 2) / p) * x ^ (p - 2) := by
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hx p), ← Real.rpow_mul hx]
    congr 2; field_simp [hp0.ne']
  have hb : (δ ^ (-(p - 2) / 2) * y ^ p) ^ (2 / p) =
      δ ^ (-((p - 2) / p)) * y ^ 2 := by
    rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hy p),
      ← Real.rpow_mul hδ.le, ← Real.rpow_mul hy]
    congr 1
    · congr 1; field_simp [hp0.ne']
    · have h2 : p * (2 / p) = (2 : ℝ) := by field_simp [hp0.ne']
      rw [h2, Real.rpow_two]
  have hδc : δ ^ ((p - 2) / p) * δ ^ (-((p - 2) / p)) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  have hlhs : (δ * x ^ p) ^ ((p - 2) / p) * (δ ^ (-(p - 2) / 2) * y ^ p) ^ (2 / p) =
      x ^ (p - 2) * y ^ 2 := by
    rw [ha, hb]; calc (δ ^ ((p - 2) / p) * x ^ (p - 2)) * (δ ^ (-((p - 2) / p)) * y ^ 2)
        = (δ ^ ((p - 2) / p) * δ ^ (-((p - 2) / p))) * (x ^ (p - 2) * y ^ 2) := by ring
      _ = x ^ (p - 2) * y ^ 2 := by rw [hδc, one_mul]
  linarith [hgm]

private lemma integrable_setIntegral_Icc_hs_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T u : ℝ≥0} (hu : u ≤ T)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H}
    (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X) :
    Integrable
      (fun ω ↦ ∫ r in Icc (0 : ℝ) u, (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
    hX.isStronglyProgressiveOn (fun _ ht ↦ hX.isHilbertSchmidt ht)
  have hsm := (hprog.stronglyMeasurable_setIntegral_Icc hu).mono (ℱ.le u)
  refine hX.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hu)⟩)

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
private lemma integrable_stopped_norm_rpow_Ioc
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T a b : ℝ≥0} (hbT : b ≤ T) {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X)
    (hX_bd : ∀ r ≤ b, ∀ ω, ‖X r ω‖ ≤ R) :
    Integrable (fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p) P := by
  have hsm : StronglyMeasurable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) b,
        (if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0)) := by
    have hprog : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ if s ∈ Ioc a b then ‖X s ω‖ ^ p else 0) := by
      intro t ht
      let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
      have hset : @MeasurableSet (Iic t × Ω) mP {q : Iic t × Ω | q.1.val ∈ Ioc a b} :=
        measurableSet_Ioc.preimage (measurable_subtypeVal.comp (@measurable_fst (Iic t) Ω _ (ℱ t)))
      have hc : Continuous (fun v : H ↦ ‖v‖ ^ p) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
      have hfn := (hc.comp_stronglyMeasurable
        (hX.hasContinuousSupMoment.isStronglyProgressiveOn t ht)).indicator hset
      have heq : (fun q : Iic t × Ω ↦ if q.1.val ∈ Ioc a b then ‖X q.1 q.2‖ ^ p else 0) =
          {q : Iic t × Ω | q.1.val ∈ Ioc a b}.indicator (fun q : Iic t × Ω ↦ ‖X q.1 q.2‖ ^ p) := by
        funext q; by_cases h : q.1.val ∈ Ioc a b
        · rw [Set.indicator_of_mem (show q ∈ {q : Iic t × Ω | q.1.val ∈ Ioc a b} from h),
            ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
        · rw [Set.indicator_of_notMem (show q ∉ {q : Iic t × Ω | q.1.val ∈ Ioc a b} from h),
            ite_eq_right_iff.mpr fun hm ↦ absurd hm h]
      rwa [heq]
    exact (hprog.stronglyMeasurable_setIntegral_Icc hbT).mono (ℱ.le b)
  have hcongr : (fun ω ↦ ∫ s in Icc (0 : ℝ) b,
      (if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0)) =
      fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p := by
    funext ω
    rw [integral_Icc_eq_integral_Ioc]
    have hrew : ∫ s in Ioc (0 : ℝ) (b : ℝ),
        (if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0) =
        ∫ s in Ioc (0 : ℝ) (b : ℝ),
          (Ioc (a : ℝ) (b : ℝ)).indicator (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ p) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hiff : s.toNNReal ∈ Ioc a b ↔ s ∈ Ioc (a : ℝ) (b : ℝ) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by simpa [Real.coe_toNNReal s hs.1.le] using NNReal.coe_lt_coe.mpr h1,
            by simpa [Real.coe_toNNReal s hs.1.le] using NNReal.coe_le_coe.mpr h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Real.lt_toNNReal_iff_coe_lt.mpr h1, Real.toNNReal_le_iff_le_coe.mpr h2⟩
      by_cases hmem : s ∈ Ioc (a : ℝ) (b : ℝ)
      · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hmem) hn]
      · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hmem]
    have hinter : Ioc (0 : ℝ) (b : ℝ) ∩ Ioc (a : ℝ) (b : ℝ) = Ioc (a : ℝ) (b : ℝ) :=
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_left a.val_nonneg)
    rw [hrew, setIntegral_indicator measurableSet_Ioc, hinter]
  rw [← hcongr]
  refine Integrable.of_bound hsm.aestronglyMeasurable ((b : ℝ) * R ^ p)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) b,
      (if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0) :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ by
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) p
      · exact le_rfl
  rw [Real.norm_of_nonneg hnn]
  have hcont_s : ContinuousOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) b) :=
    (((hX.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hbT)).comp
      continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) b) ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hint_s : IntegrableOn (fun s : ℝ ↦
      if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0) (Icc (0 : ℝ) b) := by
    have hsm_s : AEStronglyMeasurable
        (fun s : ℝ ↦ if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0)
        (volume.restrict (Icc (0 : ℝ) b)) := by
      have hset : MeasurableSet {s : ℝ | s.toNNReal ∈ Ioc a b} :=
        measurableSet_Ioc.preimage continuous_real_toNNReal.measurable
      have hrew : (fun s : ℝ ↦ if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0) =
          {s : ℝ | s.toNNReal ∈ Ioc a b}.indicator (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ p) := by
        funext s; by_cases h : s.toNNReal ∈ Ioc a b
        · rw [Set.indicator_of_mem (show s ∈ {s : ℝ | s.toNNReal ∈ Ioc a b} from h),
            ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
        · rw [Set.indicator_of_notMem (show s ∉ {s : ℝ | s.toNNReal ∈ Ioc a b} from h),
            ite_eq_right_iff.mpr fun hm ↦ absurd hm h]
      rw [hrew]
      exact (hcont_s.aestronglyMeasurable measurableSet_Icc).indicator hset
    refine (integrableOn_const (C := R ^ p) (hs := measure_Icc_lt_top.ne)).mono' hsm_s ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    split_ifs
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (hX_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) (by linarith)
    · rw [norm_zero]; exact Real.rpow_nonneg hR.le p
  calc ∫ s in Icc (0 : ℝ) b,
        (if s.toNNReal ∈ Ioc a b then ‖X s.toNNReal ω‖ ^ p else 0)
      ≤ ∫ _s in Icc (0 : ℝ) b, R ^ p :=
        setIntegral_mono_on hint_s (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun s hs ↦ by
            split_ifs
            · exact Real.rpow_le_rpow (norm_nonneg _)
                (hX_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) (by linarith)
            · exact Real.rpow_nonneg hR.le p
    _ = (b : ℝ) * R ^ p := by
        simp [Measure.real, Real.volume_Icc]

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
private lemma integral_stopped_norm_rpow_Ioc_le_mul_sSup
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T a b : ℝ≥0} (hab : a < b) (hbT : b ≤ T) {p R : ℝ} (hp : 2 < p)
    {Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} (hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X)
    (hX_bd : ∀ r ≤ b, ∀ ω, ‖X r ω‖ ≤ R) :
    let S : ℝ := sSup ((fun u : ℝ≥0 ↦ ∫ ω, ‖X u ω‖ ^ p ∂P) '' Iic b)
    BddAbove ((fun u : ℝ≥0 ↦ ∫ ω, ‖X u ω‖ ^ p ∂P) '' Iic b) ∧
      ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p) ∂P ≤
        ((b : ℝ) - (a : ℝ)) * S := by
  intro S
  have hL : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hS_bdd : BddAbove ((fun u : ℝ≥0 ↦ ∫ ω, ‖X u ω‖ ^ p ∂P) '' Iic b) := by
    refine ⟨R ^ p, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hc : Continuous (fun v : H ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have hsm : StronglyMeasurable (fun ω ↦ ‖X u ω‖ ^ p) :=
      hc.comp_stronglyMeasurable
        ((hX.hasContinuousSupMoment.stronglyAdapted (hu.trans hbT)).mono (ℱ.le u))
    have hint : Integrable (fun ω ↦ ‖X u ω‖ ^ p) P :=
      Integrable.of_bound hsm.aestronglyMeasurable (R ^ p) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hX_bd u hu ω) (by linarith))
    calc ∫ ω, ‖X u ω‖ ^ p ∂P
        ≤ ∫ _ω, R ^ p ∂P := integral_mono hint (integrable_const _) fun ω ↦
          Real.rpow_le_rpow (norm_nonneg _) (hX_bd u hu ω) (by linarith)
      _ = R ^ p := by rw [integral_const, probReal_univ, one_smul]
  refine ⟨hS_bdd, ?_⟩
  have hX_prod_sm : AEStronglyMeasurable
      (fun q : Ω × ℝ ↦ ‖X q.2.toNNReal q.1‖ ^ p)
      (P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))) := by
    let φ : Ω × ℝ → Iic b × Ω := fun q ↦ (⟨min q.2.toNNReal b, min_le_right _ _⟩, q.1)
    have hφ : @Measurable (Ω × ℝ) (Iic b × Ω) inferInstance
        (Subtype.instMeasurableSpace.prod (ℱ b)) φ :=
      (((continuous_real_toNNReal.measurable.comp measurable_snd).min
        measurable_const).subtype_mk).prodMk (fun _ hs ↦ measurable_fst (ℱ.le b _ hs))
    have hc : Continuous (fun v : H ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have hsm : StronglyMeasurable (fun q : Ω × ℝ ↦ ‖X (min q.2.toNNReal b) q.1‖ ^ p) :=
      hc.comp_stronglyMeasurable
        ((hX.hasContinuousSupMoment.isStronglyProgressiveOn b hbT).comp_measurable hφ)
    refine hsm.aestronglyMeasurable.congr ?_
    have hae : ∀ᵐ q : Ω × ℝ ∂(P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))),
        q.2 ∈ Ioc (a : ℝ) (b : ℝ) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    exact hae.mono fun q hq ↦ by
      dsimp only; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hq.2)]
  have hX_prod_int : Integrable (fun q : Ω × ℝ ↦ ‖X q.2.toNNReal q.1‖ ^ p)
      (P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))) := by
    have _ : IsFiniteMeasure (volume.restrict (Ioc (a : ℝ) (b : ℝ))) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound hX_prod_sm (R ^ p) ?_
    have hae : ∀ᵐ q : Ω × ℝ ∂(P.prod (volume.restrict (Ioc (a : ℝ) (b : ℝ)))),
        q.2 ∈ Ioc (a : ℝ) (b : ℝ) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    exact hae.mono fun q hq ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (hX_bd q.2.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hq.2) q.1) (by linarith)
  rw [integral_integral_swap hX_prod_int]
  have hs_int : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖X s.toNNReal ω‖ ^ p ∂P)
      (Ioc (a : ℝ) (b : ℝ)) := hX_prod_int.integral_prod_right
  calc ∫ s in Ioc (a : ℝ) (b : ℝ), (∫ ω, ‖X s.toNNReal ω‖ ^ p ∂P)
      ≤ ∫ _s in Ioc (a : ℝ) (b : ℝ), S :=
        setIntegral_mono_on hs_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun s hs ↦
            le_csSup hS_bdd ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2, rfl⟩
    _ = ((b : ℝ) - (a : ℝ)) * S := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal hL.le, smul_eq_mul]

private lemma integral_stopped_rpow_le_of_strict
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T a b : ℝ≥0}
    (hab : a < b) (hbT : b ≤ T) {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hΦ_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Ioc (a : ℝ) (b : ℝ)))
    (hΦ_int_p : Integrable
      (fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P) :
    let J : ℝ≥0 → Ω → H := fun t ω ↦ I (min (max t a) b) ω - I a ω
    let τ : Ω → ℝ≥0 := firstHitTime b R J
    ∫ ω, ‖J (min b (τ ω)) ω‖ ^ p ∂P ≤
      (p * (p - 1) / 2) ^ (p / 2) * ((b : ℝ) - (a : ℝ)) ^ (p / 2 - 1) *
        ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ),
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) ∂P := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro J τ
  let Φab : ℝ≥0 → Ω → (U →L[ℝ] H) :=
    fun s ω ↦ if s ∈ Ioc a b then (ContinuousLinearMap.id ℝ H).comp (Φ s ω) else 0
  have hJ : IsCylindricalHSWienerIntegral ℱ P β e T Φab J :=
    hI.indicator_Ioc_comp_left hβ hab.le hbT
      (L := fun _ ↦ ContinuousLinearMap.id ℝ H) stronglyMeasurable_const
      zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le)
  have hτ_leb (ω : Ω) : τ ω ≤ b := firstHitTime_le b R J ω
  have hτ_leT (ω : Ω) : τ ω ≤ T := (hτ_leb ω).trans hbT
  have hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t} := by
    intro t _
    by_cases htb : t ≤ b
    · exact measurableSet_firstHitTime_le htb R
        (fun s hs ↦ hJ.hasContinuousSupMoment.stronglyAdapted (hs.trans hbT))
        (fun ω ↦ (hJ.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hbT))
    · have heq : {ω | τ ω ≤ t} = univ :=
        eq_univ_of_forall fun ω ↦ (hτ_leb ω).trans (le_of_not_ge htb)
      rw [heq]; exact MeasurableSet.univ
  let Ψ : ℝ≥0 → Ω → (U →L[ℝ] H) := fun s ω ↦ if s ≤ τ ω then Φab s ω else 0
  let X : ℝ≥0 → Ω → H := fun t ω ↦ J (min t (τ ω)) ω
  have hX : IsCylindricalHSWienerIntegral ℱ P β e T Ψ X := hJ.stopped hβ hτ_leT hτ_stop
  have hX_bd (r : ℝ≥0) (_ : r ≤ b) (ω : Ω) : ‖X r ω‖ ≤ R := by
    rcases eq_or_lt_of_le (zero_le (a := τ ω)) with h0 | hpos
    · dsimp only [X]; rw [← h0, min_zero, hJ.eval_zero ω, norm_zero]; exact hR.le
    · exact norm_le_of_le_firstHitTime_of_pos
        ((hJ.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hbT))
        hpos (min_le_right r (τ ω))
  let K : ℝ := p * (p - 1) / 2
  let L : ℝ := (b : ℝ) - (a : ℝ)
  have hK : 0 < K := by dsimp only [K]; nlinarith
  have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  let δ : ℝ := (K * L)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (mul_pos hK hL)
  let IΦ : ℝ := ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) ∂P
  let S : ℝ := sSup ((fun u : ℝ≥0 ↦ ∫ ω, ‖X u ω‖ ^ p ∂P) '' Iic b)
  obtain ⟨hS_bdd, hX_fubini⟩ := integral_stopped_norm_rpow_Ioc_le_mul_sSup hab hbT hp hX hX_bd
  have hX_p_int : Integrable (fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p) P :=
    integrable_stopped_norm_rpow_Ioc hbT hp hR hX hX_bd
  have hu_bound (u : ℝ≥0) (hu : u ≤ b) :
      ∫ ω, ‖X u ω‖ ^ p ∂P ≤
        ((p - 2) / p) * S + (2 / p) * (K ^ (p / 2) * L ^ (p / 2 - 1) * IΦ) := by
    have hstepC := integral_norm_rpow_le_setIntegral_of_bounded hβ (hu.trans hbT) hp hR hX
      (fun r hr ω ↦ hX_bd r (hr.trans hu) ω)
    have hprog_C : IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ ‖X s ω‖ ^ (p - 2) * (Ψ s ω).hilbertSchmidtNorm ^ 2) := by
      intro t ht
      have hc : Continuous (fun v : H ↦ ‖v‖ ^ (p - 2)) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
      exact (hc.comp_stronglyMeasurable
        (hX.hasContinuousSupMoment.isStronglyProgressiveOn t ht)).mul
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hX.isStronglyProgressiveOn
          (fun _ hr ↦ hX.isHilbertSchmidt hr) t ht)
    have hint_C : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) u,
        ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
      have hQ := integrable_setIntegral_Icc_hs_le (hu.trans hbT) hX
      refine (hQ.const_mul (R ^ (p - 2))).mono'
        ((hprog_C.stronglyMeasurable_setIntegral_Icc (hu.trans hbT)).mono
          (ℱ.le u)).aestronglyMeasurable ?_
      filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      have hω_u := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (hu.trans hbT)))
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)), ← integral_const_mul]
      have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ (p - 2))
          (volume.restrict (Icc (0 : ℝ) u)) :=
        (((hX.hasContinuousSupMoment.continuousOn_path ω).mono
          (Iic_subset_Iic.mpr (hu.trans hbT))).comp continuous_real_toNNReal.continuousOn
            fun s (hs : s ∈ Icc (0 : ℝ) u) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
          ).norm.rpow_const (fun _ _ ↦ Or.inr (by linarith)) |>.aestronglyMeasurable
            measurableSet_Icc
      have hint_s : IntegrableOn (fun s : ℝ ↦
          ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) u) := by
        refine (hω_u.const_mul (R ^ (p - 2))).mono' (hsm_s.mul hω_u.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
          (hX_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hu) ω) (by linarith))
          (sq_nonneg _)
      exact setIntegral_mono_on hint_s (hω_u.const_mul _) measurableSet_Icc fun s hs ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
          (hX_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hu) ω) (by linarith))
          (sq_nonneg _)
    have hyoung_int : ∫ ω, (∫ s in Icc (0 : ℝ) u,
        ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        ((p - 2) / p) * δ * (L * S) + (2 / p) * δ ^ (-(p - 2) / 2) * IΦ := by
      have hdom_int : Integrable (fun ω ↦
          ((p - 2) / p) * δ * (∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p) +
          (2 / p) * δ ^ (-(p - 2) / 2) *
            (∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p)) P :=
        (hX_p_int.const_mul _).fun_add (hΦ_int_p.const_mul _)
      have hmono : ∫ ω, (∫ s in Icc (0 : ℝ) u,
          ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
          ∫ ω, (((p - 2) / p) * δ * (∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p) +
            (2 / p) * δ ^ (-(p - 2) / 2) *
              (∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p)) ∂P := by
        refine integral_mono_ae hint_C hdom_int ?_
        filter_upwards [hX.ae_integrableOn_hilbertSchmidtNorm_sq, hΦ_ae_p] with ω hΨω hΦω
        rw [integral_Icc_eq_integral_Ioc]
        have hΨ_Ioc := hΨω.mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (hu.trans hbT))))
        have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ (p - 2))
            (volume.restrict (Ioc (0 : ℝ) u)) :=
          (((hX.hasContinuousSupMoment.continuousOn_path ω).mono
            (Iic_subset_Iic.mpr (hu.trans hbT))).comp continuous_real_toNNReal.continuousOn
              fun s (hs : s ∈ Ioc (0 : ℝ) u) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
            ).norm.rpow_const (fun _ _ ↦ Or.inr (by linarith)) |>.aestronglyMeasurable
              measurableSet_Ioc
        have hint_lhs : IntegrableOn (fun s : ℝ ↦
            ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            (Ioc (0 : ℝ) u) := by
          refine (hΨ_Ioc.const_mul (R ^ (p - 2))).mono' (hsm_s.mul hΨ_Ioc.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
            (hX_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hu) ω) (by linarith))
            (sq_nonneg _)
        have hX_s_int : IntegrableOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ p) (Ioc (a : ℝ) (b : ℝ)) := by
          have hc : ContinuousOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ p) (Ioc (a : ℝ) (b : ℝ)) :=
            (((hX.hasContinuousSupMoment.continuousOn_path ω).mono
              (Iic_subset_Iic.mpr hbT)).comp continuous_real_toNNReal.continuousOn
                fun s (hs : s ∈ Ioc (a : ℝ) (b : ℝ)) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
              ).norm.rpow_const fun _ _ ↦ Or.inr (by linarith)
          refine (integrableOn_const (C := R ^ p) (hs := measure_Ioc_lt_top.ne)).mono'
            (hc.aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            (hX_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) (by linarith)
        have hsupp : ∫ s in Ioc (0 : ℝ) u,
            ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
            ∫ s in Ioc (0 : ℝ) u ∩ Ioc (a : ℝ) (b : ℝ),
              ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          rw [← setIntegral_indicator measurableSet_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          by_cases hmem : s ∈ Ioc (a : ℝ) (b : ℝ)
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]
            have hnot : s.toNNReal ∉ Ioc a b := fun h ↦ hmem
              ⟨by simpa [Real.coe_toNNReal s hs.1.le] using NNReal.coe_lt_coe.mpr h.1,
                by simpa [Real.coe_toNNReal s hs.1.le] using NNReal.coe_le_coe.mpr h.2⟩
            have hzero : Ψ s.toNNReal ω = 0 := by
              by_cases h1 : s.toNNReal ≤ τ ω
              · simp only [Ψ, Φab, h1, ↓reduceIte, ite_eq_right_iff]
                intro hmem'; exact absurd hmem' hnot
              · simp [Ψ, h1]
            simp [hzero]
        rw [hsupp]
        have hdom_ab : IntegrableOn (fun s : ℝ ↦
            ((p - 2) / p) * δ * ‖X s.toNNReal ω‖ ^ p +
            (2 / p) * δ ^ (-(p - 2) / 2) * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p)
            (Ioc (a : ℝ) (b : ℝ)) :=
          (hX_s_int.const_mul _).fun_add (hΦω.const_mul _)
        calc ∫ s in Ioc (0 : ℝ) u ∩ Ioc (a : ℝ) (b : ℝ),
              ‖X s.toNNReal ω‖ ^ (p - 2) * (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2
            ≤ ∫ s in Ioc (0 : ℝ) u ∩ Ioc (a : ℝ) (b : ℝ),
              (((p - 2) / p) * δ * ‖X s.toNNReal ω‖ ^ p +
                (2 / p) * δ ^ (-(p - 2) / 2) * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) := by
              refine setIntegral_mono_on (hint_lhs.mono_set inter_subset_left)
                (hdom_ab.mono_set inter_subset_right)
                (measurableSet_Ioc.inter measurableSet_Ioc) fun s _ ↦ ?_
              have hΨle : (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
                  (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
                dsimp only [Ψ, Φab]
                split_ifs
                · simp
                · simp [sq_nonneg]
                · simp [sq_nonneg]
              exact (mul_le_mul_of_nonneg_left hΨle (Real.rpow_nonneg (norm_nonneg _) _)).trans
                (young_rpow_two_mul hp hδ (norm_nonneg _)
                  (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          _ ≤ ∫ s in Ioc (a : ℝ) (b : ℝ),
              (((p - 2) / p) * δ * ‖X s.toNNReal ω‖ ^ p +
                (2 / p) * δ ^ (-(p - 2) / 2) * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) :=
              setIntegral_mono_set hdom_ab
                (Eventually.of_forall fun _ ↦ add_nonneg
                  (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
                  (mul_nonneg (by positivity) (Real.rpow_nonneg
                    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) _)))
                (Eventually.of_forall inter_subset_right)
          _ = ((p - 2) / p) * δ * (∫ s in Ioc (a : ℝ) (b : ℝ), ‖X s.toNNReal ω‖ ^ p) +
              (2 / p) * δ ^ (-(p - 2) / 2) *
                (∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) := by
              rw [integral_add (hX_s_int.const_mul _) (hΦω.const_mul _),
                integral_const_mul, integral_const_mul]
      refine hmono.trans ?_
      rw [integral_add (hX_p_int.const_mul _) (hΦ_int_p.const_mul _),
        integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hX_fubini (by positivity)) le_rfl
    have hcoeff1 : K * (((p - 2) / p) * δ * (L * S)) = ((p - 2) / p) * S := by
      dsimp only [δ]; have hKL : K * L ≠ 0 := (mul_pos hK hL).ne'; field_simp [hKL]
    have hcoeff2 : K * ((2 / p) * δ ^ (-(p - 2) / 2) * IΦ) =
        (2 / p) * (K ^ (p / 2) * L ^ (p / 2 - 1) * IΦ) := by
      have hδ_pow : δ ^ (-(p - 2) / 2) = K ^ (p / 2 - 1) * L ^ (p / 2 - 1) := by
        dsimp only [δ]
        rw [Real.inv_rpow (mul_pos hK hL).le, ← Real.rpow_neg (mul_pos hK hL).le,
          show -(-(p - 2) / 2) = p / 2 - 1 by ring, Real.mul_rpow hK.le hL.le]
      have hK_pow : K * K ^ (p / 2 - 1) = K ^ (p / 2) := by
        have h1 : K ^ (1 : ℝ) * K ^ (p / 2 - 1) = K ^ (1 + (p / 2 - 1)) :=
          (Real.rpow_add hK 1 (p / 2 - 1)).symm
        rw [Real.rpow_one] at h1; exact h1.trans (by ring_nf)
      rw [hδ_pow]; calc K * ((2 / p) * (K ^ (p / 2 - 1) * L ^ (p / 2 - 1)) * IΦ)
          = (2 / p) * ((K * K ^ (p / 2 - 1)) * L ^ (p / 2 - 1) * IΦ) := by ring
        _ = (2 / p) * (K ^ (p / 2) * L ^ (p / 2 - 1) * IΦ) := by rw [hK_pow]
    have hmul := mul_le_mul_of_nonneg_left hyoung_int hK.le
    rw [mul_add, hcoeff1, hcoeff2] at hmul
    exact hstepC.trans hmul
  have hS_le : S ≤ ((p - 2) / p) * S + (2 / p) * (K ^ (p / 2) * L ^ (p / 2 - 1) * IΦ) :=
    csSup_le ((nonempty_Iic (a := b)).image _) fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hu_bound u hu
  have hS_solved : S ≤ K ^ (p / 2) * L ^ (p / 2 - 1) * IΦ := by
    have h2p : (0 : ℝ) < 2 / p := by positivity
    have hsub : (2 / p) * S ≤ (2 / p) * (K ^ (p / 2) * L ^ (p / 2 - 1) * IΦ) := by
      have h1 : (1 - (p - 2) / p) * S = (2 / p) * S := by congr 1; field_simp; ring
      linarith
    exact le_of_mul_le_mul_left hsub h2p
  exact (le_csSup hS_bdd ⟨b, le_rfl, rfl⟩).trans hS_solved

/-- **Increment Da Prato–Zabczyk $L^p$ moment inequality** (`2 ≤ p`) for cylindrical
Hilbert–Schmidt Wiener integrals on `[a, b] ⊆ [0, T]`: proves simultaneously that
`I b - I a ∈ L^p(P; H)` and
`E[‖I b - I a‖^p] ≤ (p(p-1)/2)^{p/2} (b - a)^{p/2 - 1} E[∫_a^b ‖Φ s‖_HS^p ds]`. -/
theorem IsCylindricalHSWienerIntegral.memLp_and_integral_norm_sub_rpow_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hΦ_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Ioc (a : ℝ) (b : ℝ)))
    (hΦ_int_p : Integrable
      (fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P) :
    MemLp (fun ω ↦ I b ω - I a ω) (ENNReal.ofReal p) P ∧
      ∫ ω, ‖I b ω - I a ω‖ ^ p ∂P ≤
        (p * (p - 1) / 2) ^ (p / 2) * ((b : ℝ) - (a : ℝ)) ^ (p / 2 - 1) *
          ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ),
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨(MemLp.zero (p := ENNReal.ofReal p) (μ := P)).ae_eq
      (Eventually.of_forall fun ω ↦ by simp), ?_⟩
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · have hmem : MemLp (fun ω ↦ I b ω - I a ω) (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]
      exact (hI.hasContinuousSupMoment.memLp_eval hbT).sub
        (hI.hasContinuousSupMoment.memLp_eval (hab.trans hbT))
    refine ⟨hmem, ?_⟩
    have hconst : ((2 : ℝ) * (2 - 1) / 2) ^ ((2 : ℝ) / 2) *
        ((b : ℝ) - (a : ℝ)) ^ ((2 : ℝ) / 2 - 1) = 1 := by norm_num
    rw [hconst, one_mul]
    simp_rw [Real.rpow_two]
    exact (hI.norm_sub_sq_eq hβ hab hbT).le
  let J : ℝ≥0 → Ω → H := fun t ω ↦ I (min (max t a) b) ω - I a ω
  have hJ_b (ω : Ω) : J b ω = I b ω - I a ω := by simp [J, max_eq_left hab]
  have hJ_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ J t ω) (Iic b) := by
    have hm_maps : MapsTo (fun t : ℝ≥0 ↦ min (max t a) b) (Iic b) (Iic T) := fun _ _ ↦
      (min_le_right _ b).trans hbT
    exact ((hI.hasContinuousSupMoment.continuousOn_path ω).comp
      ((continuous_id.max continuous_const).min continuous_const).continuousOn hm_maps).sub
      continuousOn_const
  let RHS : ℝ := (p * (p - 1) / 2) ^ (p / 2) * ((b : ℝ) - (a : ℝ)) ^ (p / 2 - 1) *
    ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) ∂P
  have hRHS_nn : 0 ≤ RHS := by
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by nlinarith) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) _))
      (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        Real.rpow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p)
  let τ : ℕ → Ω → ℝ≥0 := fun n ↦ firstHitTime b ((n : ℝ) + 1) J
  have hJ_w : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if s ∈ Ioc a b then (ContinuousLinearMap.id ℝ H).comp (Φ s ω) else 0) J :=
    hI.indicator_Ioc_comp_left hβ hab hbT
      (L := fun _ ↦ ContinuousLinearMap.id ℝ H) stronglyMeasurable_const
      zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le)
  have hX_w (n : ℕ) : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if s ≤ τ n ω then
        (if s ∈ Ioc a b then (ContinuousLinearMap.id ℝ H).comp (Φ s ω) else 0) else 0)
      (fun t ω ↦ J (min t (τ n ω)) ω) := by
    refine hJ_w.stopped hβ (fun ω ↦ (firstHitTime_le b _ J ω).trans hbT) fun t _ ↦ ?_
    by_cases htb : t ≤ b
    · exact measurableSet_firstHitTime_le htb _
        (fun s hs ↦ hJ_w.hasContinuousSupMoment.stronglyAdapted (hs.trans hbT))
        (fun ω ↦ (hJ_w.hasContinuousSupMoment.continuousOn_path ω).mono (Iic_subset_Iic.mpr hbT))
    · have heq : {ω | τ n ω ≤ t} = univ :=
        eq_univ_of_forall fun ω ↦ (firstHitTime_le b _ J ω).trans (le_of_not_ge htb)
      rw [heq]; exact MeasurableSet.univ
  have hlint_n (n : ℕ) : ∫⁻ ω, ‖J (min b (τ n ω)) ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal RHS := by
    have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbd := integral_stopped_rpow_le_of_strict hβ hab_lt hbT hp_lt hRpos hI hΦ_ae_p hΦ_int_p
    have hc : Continuous (fun v : H ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have hX_sm : StronglyMeasurable (fun ω ↦ ‖J (min b (τ n ω)) ω‖ ^ p) :=
      hc.comp_stronglyMeasurable
        (((hX_w n).hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le b))
    have hX_int : Integrable (fun ω ↦ ‖J (min b (τ n ω)) ω‖ ^ p) P :=
      Integrable.of_bound hX_sm.aestronglyMeasurable (((n : ℝ) + 1) ^ p)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          have hnorm : ‖J (min b (τ n ω)) ω‖ ≤ (n : ℝ) + 1 := by
            rcases eq_or_lt_of_le (zero_le (a := τ n ω)) with h0 | hpos
            · rw [← h0, min_zero, hJ_w.eval_zero ω, norm_zero]; exact hRpos.le
            · exact norm_le_of_le_firstHitTime_of_pos (hJ_cont ω) hpos (min_le_right b (τ n ω))
          exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith))
    have hlin : ∫⁻ ω, ‖J (min b (τ n ω)) ω‖ₑ ^ p ∂P =
        ENNReal.ofReal (∫ ω, ‖J (min b (τ n ω)) ω‖ ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hX_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    rw [hlin]
    exact ENNReal.ofReal_le_ofReal hbd
  have hliminf_pt (ω : Ω) :
      liminf (fun n ↦ ‖J (min b (τ n ω)) ω‖ₑ ^ p) atTop = ‖I b ω - I a ω‖ₑ ^ p := by
    let Mω := sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic b)
    obtain ⟨N, hN⟩ := exists_nat_gt Mω
    have hev : ∀ᶠ n in atTop, ‖J (min b (τ n ω)) ω‖ₑ ^ p = ‖I b ω - I a ω‖ₑ ^ p := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : Mω < (n : ℝ) + 1 := hN.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      have hτb : τ n ω = b := firstHitTime_eq_of_sSup_lt (hJ_cont ω) hlt
      rw [hτb, min_self, hJ_b ω]
    exact (tendsto_const_nhds.congr' (Eventually.mono hev fun _ h ↦ h.symm)).liminf_eq
  have hfatou : ∫⁻ ω, ‖I b ω - I a ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal RHS := by
    have hmeas_n (n : ℕ) : AEMeasurable (fun ω ↦ ‖J (min b (τ n ω)) ω‖ₑ ^ p) P :=
      (((hX_w n).hasContinuousSupMoment.stronglyAdapted hbT).mono
        (ℱ.le b)).aestronglyMeasurable.eNorm.pow_const p
    calc ∫⁻ ω, ‖I b ω - I a ω‖ₑ ^ p ∂P
        = ∫⁻ ω, liminf (fun n ↦ ‖J (min b (τ n ω)) ω‖ₑ ^ p) atTop ∂P :=
          lintegral_congr fun ω ↦ (hliminf_pt ω).symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖J (min b (τ n ω)) ω‖ₑ ^ p ∂P) atTop :=
          lintegral_liminf_le' hmeas_n
      _ ≤ ENNReal.ofReal RHS :=
          liminf_le_of_frequently_le' (Eventually.of_forall hlint_n).frequently
  have hdiff_asm : AEStronglyMeasurable (fun ω ↦ I b ω - I a ω) P :=
    (((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le b)).sub
      ((hI.hasContinuousSupMoment.stronglyAdapted (hab.trans hbT)).mono
        (ℱ.le a))).aestronglyMeasurable
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmem : MemLp (fun ω ↦ I b ω - I a ω) (ENNReal.ofReal p) P := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top hdiff_asm,
      ENNReal.toReal_ofReal hp_pos.le]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hint_p : Integrable (fun ω ↦ ‖I b ω - I a ω‖ ^ p) P := by
    have h := hmem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using h
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hint_p
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  have heq : (∫⁻ ω, ENNReal.ofReal (‖I b ω - I a ω‖ ^ p) ∂P) =
      ∫⁻ ω, ‖I b ω - I a ω‖ₑ ^ p ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rwa [heq]

/-- **Da Prato–Zabczyk $L^p$ moment inequality** (`2 ≤ p`) for cylindrical Hilbert–Schmidt Wiener
integrals on `[0, t] ⊆ [0, T]`: proves simultaneously `MemLp (I t) (ENNReal.ofReal p) P` and
`E[‖I t‖^p] ≤ (p(p-1)/2)^{p/2} t^{p/2 - 1} E[∫_0^t ‖Φ s‖_HS^p ds]`. -/
theorem IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hΦ_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Icc (0 : ℝ) (t : ℝ)))
    (hΦ_int_p : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P) :
    MemLp (I t) (ENNReal.ofReal p) P ∧
      ∫ ω, ‖I t ω‖ ^ p ∂P ≤
        (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) *
          ∫ ω, (∫ s in Icc (0 : ℝ) (t : ℝ),
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) ∂P := by
  have hae_Ioc : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Ioc ((0 : ℝ≥0) : ℝ) (t : ℝ)) :=
    hΦ_ae_p.mono fun _ hω ↦ hω.mono_set Ioc_subset_Icc_self
  have hint_Ioc : Integrable
      (fun ω ↦ ∫ s in Ioc ((0 : ℝ≥0) : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P :=
    hΦ_int_p.congr (Eventually.of_forall fun _ ↦ by
      simp only [NNReal.coe_zero, integral_Icc_eq_integral_Ioc])
  have h := hI.memLp_and_integral_norm_sub_rpow_le hβ (zero_le (a := t)) ht hp hae_Ioc hint_Ioc
  simp only [hI.eval_zero, sub_zero, NNReal.coe_zero, ← integral_Icc_eq_integral_Ioc] at h
  exact h

/-- **Fubini-swapped increment Da Prato–Zabczyk $L^p$ moment inequality** (`2 ≤ p`) on
`[a, b] ⊆ [0, T]`, with outer time integral on `Ioc a b`. -/
theorem IsCylindricalHSWienerIntegral.integral_norm_sub_rpow_le_setIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hΦ_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Ioc (a : ℝ) (b : ℝ)))
    (hΦ_int_p : Integrable
      (fun ω ↦ ∫ s in Ioc (a : ℝ) (b : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P) :
    ∫ ω, ‖I b ω - I a ω‖ ^ p ∂P ≤
      (p * (p - 1) / 2) ^ (p / 2) * ((b : ℝ) - (a : ℝ)) ^ (p / 2 - 1) *
        ∫ s in Ioc (a : ℝ) (b : ℝ), (∫ ω, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p ∂P) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have h := (hI.memLp_and_integral_norm_sub_rpow_le hβ hab hbT hp hΦ_ae_p hΦ_int_p).2
  rwa [integral_setIntegral_hilbertSchmidtNorm_rpow_swap e hbT (by linarith)
    hI.isStronglyProgressiveOn (fun _ ht ↦ hI.isHilbertSchmidt ht) hΦ_ae_p hΦ_int_p] at h

/-- **Fubini-swapped Da Prato–Zabczyk $L^p$ moment inequality** (`2 ≤ p`) on `[0, t] ⊆ [0, T]`,
with outer time integral on `Icc 0 t`. -/
theorem IsCylindricalHSWienerIntegral.integral_norm_rpow_le_setIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {p : ℝ} (hp : 2 ≤ p)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hΦ_ae_p : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Icc (0 : ℝ) (t : ℝ)))
    (hΦ_int_p : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P) :
    ∫ ω, ‖I t ω‖ ^ p ∂P ≤
      (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) *
        ∫ s in Icc (0 : ℝ) (t : ℝ), (∫ ω, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p ∂P) := by
  have hae_Ioc : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) (Ioc ((0 : ℝ≥0) : ℝ) (t : ℝ)) :=
    hΦ_ae_p.mono fun _ hω ↦ hω.mono_set Ioc_subset_Icc_self
  have hint_Ioc : Integrable
      (fun ω ↦ ∫ s in Ioc ((0 : ℝ≥0) : ℝ) (t : ℝ), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ p) P :=
    hΦ_int_p.congr (Eventually.of_forall fun _ ↦ by
      simp only [NNReal.coe_zero, integral_Icc_eq_integral_Ioc])
  have h := hI.integral_norm_sub_rpow_le_setIntegral hβ (zero_le (a := t)) ht hp hae_Ioc hint_Ioc
  simp only [hI.eval_zero, sub_zero, NNReal.coe_zero, ← integral_Icc_eq_integral_Ioc] at h
  exact h

end DaPratoZabczykLp

end ProbabilityTheory
