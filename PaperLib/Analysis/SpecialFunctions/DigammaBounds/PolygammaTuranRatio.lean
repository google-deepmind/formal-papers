module
public import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
/-!
# Polygamma Tur\'an Ratios and Laplace-Transform Ratio Monotonicity
This module establishes the strict monotonicity of ratios of Laplace transforms with a strictly
increasing weight ratio, the asymptotic limits of $x^{m+1} \psi^{(m)}(x)$ as $x \to 0^+$ and
$x^m \psi^{(m)}(x)$ as $x \to +\infty$, and the strict decreasing monotonicity and exact sharp
range of the polygamma Tur\'an ratio
$$R_n(x) = \frac{(\psi^{(n+1)}(x))^2}{\psi^{(n)}(x)\,\psi^{(n+2)}(x)}$$
on $(0, \infty)$ for every $n \ge 1$, together with the companion boundary case
$x \mapsto \psi^{(2)}(x) / (\psi^{(1)}(x))^2$ on $(0, \infty)$ with sharp range $(-1, 0)$.

## Main declarations
- `Real.strictAntiOn_laplace_ratio_of_strictMonoOn`: strict decreasing monotonicity of Laplace
  transform ratios $(\int_0^\infty A(t) e^{-xt}\,dt) / (\int_0^\infty B(t) e^{-xt}\,dt)$ on
  $(0, \infty)$ whenever $B > 0$ and $A/B$ is strictly increasing on $(0, \infty)$.
- `Real.tendsto_pow_mul_polygamma_nhdsGT_zero`, `Real.tendsto_pow_mul_polygamma_atTop`: boundary
  asymptotics $\lim_{x \to 0^+} x^{m+1} \psi^{(m)}(x) = (-1)^{m+1} m!$ and
  $\lim_{x \to +\infty} x^m \psi^{(m)}(x) = (-1)^{m+1} (m-1)!$ for $m \ge 1$.
- `Real.polygammaTuranRatio`, `Real.polygammaTuranRatio_def`, `Real.polygammaTuranRatio_apply`:
  the polygamma Tur\'an ratio $R_n(x) = (\psi^{(n+1)}(x))^2 / (\psi^{(n)}(x)\,\psi^{(n+2)}(x))$.
- `Real.strictAntiOn_polygammaTuranRatio`, `Real.tendsto_polygammaTuranRatio_nhdsGT_zero`,
  `Real.tendsto_polygammaTuranRatio_atTop`, `Real.range_polygammaTuranRatio_Ioi`: strict
  anti-monotonicity of $R_n$ on $(0, \infty)$ for $n \ge 1$, endpoint limits
  $(n+1)/(n+2)$ and $n/(n+1)$, and exact range $(n/(n+1), (n+1)/(n+2))$.
- `Real.strictAntiOn_polygamma_two_div_polygamma_one_sq`,
  `Real.range_polygamma_two_div_polygamma_one_sq_Ioi`,
  `Real.neg_one_lt_polygamma_two_div_polygamma_one_sq`,
  `Real.polygamma_two_div_polygamma_one_sq_lt_zero`: strict anti-monotonicity and sharp range
  $(-1, 0)$ of $\psi^{(2)}(x) / (\psi^{(1)}(x))^2$ on $(0, \infty)$.

## References

* Feng Qi, *Convexity of a ratio function involving polygamma functions and monotonicity of the
  sectional curvature of the Fisher--Rao manifold*, arXiv:2609.10628 (2026) (source licensed
  under CC BY 4.0).
-/
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology
namespace Real
/-! ### 1. Monotonicity of Laplace-transform ratios -/
private theorem chebyshev_double_integral_pos {S : Set ℝ} (hS : MeasurableSet S)
    (hS_pos : 0 < volume S) {K : ℝ × ℝ → ℝ} (hK_int : IntegrableOn K (S ×ˢ S))
    (hK_diag : ∀ t ∈ S, K (t, t) = 0)
    (hK_symm : ∀ p ∈ {p : ℝ × ℝ | p ∈ S ×ˢ S ∧ p.2 < p.1}, 0 < K p + K p.swap) :
    0 < ∫ p in S ×ˢ S, K p ∂(volume.prod volume) := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ S ×ˢ S ∧ p.2 < p.1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ S ×ˢ S ∧ p.1 < p.2}
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ S ×ˢ S ∧ p.1 = p.2}
  have hS₁ : MeasurableSet S₁ := (hS.prod hS).inter (measurableSet_lt measurable_snd measurable_fst)
  have hS₂ : MeasurableSet S₂ := (hS.prod hS).inter (measurableSet_lt measurable_fst measurable_snd)
  have hD : MeasurableSet D :=
    (hS.prod hS).inter (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hunion : S ×ˢ S = S₁ ∪ S₂ ∪ D := by
    ext ⟨t, s⟩
    simp only [S₁, S₂, D, mem_union, Set.mem_ofPred_eq, mem_prod]
    constructor
    · rintro ⟨ht, hs⟩
      rcases lt_trichotomy s t with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨⟨ht, hs⟩, hlt⟩)
      · exact Or.inr ⟨⟨ht, hs⟩, heq.symm⟩
      · exact Or.inl (Or.inr ⟨⟨ht, hs⟩, hgt⟩)
    · rintro ((h | h) | h) <;> exact h.1
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro p hp₁ hp₂; exact lt_asymm hp₁.2 hp₂.2
  have hdisj₁₂D : Disjoint (S₁ ∪ S₂) D := by
    rw [Set.disjoint_left]; rintro p (hp | hp) hpD
    · exact ne_of_gt hp.2 hpD.2
    · exact ne_of_lt hp.2 hpD.2
  have hint₁ : IntegrableOn K S₁ μ := hK_int.mono_set fun p hp ↦ hp.1
  have hint₂ : IntegrableOn K S₂ μ := hK_int.mono_set fun p hp ↦ hp.1
  have hintD : IntegrableOn K D μ := hK_int.mono_set fun p hp ↦ hp.1
  have hswap_pre : Prod.swap ⁻¹' S₂ = S₁ := by ext ⟨t, s⟩; simp [S₁, S₂, and_comm]
  have hswap_int : ∫ p in S₂, K p ∂μ = ∫ p in S₁, K p.swap ∂μ := by
    have hmp : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
    rw [← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding K S₂, hswap_pre]
  have hD_zero : ∫ p in D, K p ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
      rcases p with ⟨t, s⟩; obtain ⟨⟨ht, _⟩, hts⟩ := hp; dsimp only at ht hts
      have hs : s ∈ S := hts ▸ ht
      rw [hts]; exact hK_diag s hs
  have hint_swap : IntegrableOn (fun p ↦ K p.swap) S₁ μ := by
    have hmp : MeasurePreserving MeasurableEquiv.prodComm μ μ := Measure.measurePreserving_swap
    have h1 := (hmp.integrableOn_comp_preimage
      MeasurableEquiv.prodComm.measurableEmbedding (f := K) (s := S₂)).mpr hint₂
    change IntegrableOn (fun p ↦ K p.swap) (Prod.swap ⁻¹' S₂) μ at h1
    rwa [hswap_pre] at h1
  have hsplit : ∫ p in S ×ˢ S, K p ∂μ = ∫ p in S₁, (K p + K p.swap) ∂μ := by
    rw [hunion, setIntegral_union hdisj₁₂D hD (hint₁.union hint₂) hintD,
      setIntegral_union hdisj₁₂ hS₂ hint₁ hint₂, hD_zero, add_zero, hswap_int,
      ← integral_add hint₁ hint_swap]
  have hS₁_pos : 0 < μ S₁ := by
    by_contra h0
    have hμ₁ : μ S₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hμ₂ : μ S₂ = 0 := by
      have hmp : MeasurePreserving Prod.swap μ μ :=
        Measure.measurePreserving_swap (μ := volume) (ν := volume)
      rw [← hswap_pre, hmp.measure_preimage hS₂.nullMeasurableSet] at hμ₁; exact hμ₁
    have hμD : μ D = 0 := by
      rw [Measure.prod_apply hD,
        lintegral_eq_zero_iff' (measurable_measure_prodMk_left hD).aemeasurable]
      refine Filter.Eventually.of_forall fun t ↦ ?_
      exact measure_mono_null (fun s hs ↦ hs.2.symm) (measure_singleton t)
    have hμ_prod : μ (S ×ˢ S) = 0 := by
      rw [hunion]; exact measure_union_null (measure_union_null hμ₁ hμ₂) hμD
    rw [Measure.prod_prod] at hμ_prod
    exact (mul_ne_zero hS_pos.ne' hS_pos.ne') hμ_prod
  rw [hsplit, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hS₁).mono fun p hp ↦ (hK_symm p hp).le) (hint₁.add hint_swap)]
  exact lt_of_lt_of_le hS₁_pos
    (measure_mono fun p hp ↦ ⟨ne_of_gt (hK_symm p hp), hp⟩)

/-- **Monotonicity of Laplace-transform ratios**: if `B > 0` on `(0, ∞)`, `t ↦ A(t) / B(t)` is
strictly increasing on `(0, ∞)`, and `t ↦ A(t) exp(-x t)` and `t ↦ B(t) exp(-x t)` are integrable on
`(0, ∞)` for every `x > 0`, then
`x ↦ (∫_{t > 0} A(t) exp(-x t) dt) / (∫_{t > 0} B(t) exp(-x t) dt)` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_laplace_ratio_of_strictMonoOn {A B : ℝ → ℝ}
    (hB : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < B t)
    (hmono : StrictMonoOn (fun t ↦ A t / B t) (Set.Ioi 0))
    (hA_int : ∀ x ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun t ↦ A t * exp (-x * t)) (Set.Ioi 0))
    (hB_int : ∀ x ∈ Set.Ioi (0 : ℝ), IntegrableOn (fun t ↦ B t * exp (-x * t)) (Set.Ioi 0)) :
    StrictAntiOn (fun x ↦ (∫ t in Set.Ioi 0, A t * exp (-x * t)) /
      (∫ t in Set.Ioi 0, B t * exp (-x * t))) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hIB_pos {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : 0 < ∫ t in Ioi 0, B t * exp (-x * t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (hB t ht).le (exp_pos _).le) (hB_int x hx)]
    exact lt_of_lt_of_le (by simp)
      (measure_mono fun t ht ↦ ⟨ne_of_gt (mul_pos (hB t ht) (exp_pos _)), ht⟩)
  rw [div_lt_div_iff₀ (hIB_pos hx₂) (hIB_pos hx₁), ← sub_pos]
  let f₁ : ℝ → ℝ := fun t ↦ A t * exp (-x₁ * t)
  let g₂ : ℝ → ℝ := fun s ↦ B s * exp (-x₂ * s)
  let g₁ : ℝ → ℝ := fun t ↦ B t * exp (-x₁ * t)
  let f₂ : ℝ → ℝ := fun s ↦ A s * exp (-x₂ * s)
  have hp₁ : IntegrableOn (fun p : ℝ × ℝ ↦ f₁ p.1 * g₂ p.2)
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact (hA_int x₁ hx₁).mul_prod (hB_int x₂ hx₂)
  have hp₂ : IntegrableOn (fun p : ℝ × ℝ ↦ g₁ p.1 * f₂ p.2)
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact (hB_int x₁ hx₁).mul_prod (hA_int x₂ hx₂)
  have hprod₁ : (∫ t in Ioi 0, f₁ t) * (∫ s in Ioi 0, g₂ s) =
      ∫ p in Ioi 0 ×ˢ Ioi 0, f₁ p.1 * g₂ p.2 ∂(volume.prod volume) :=
    (setIntegral_prod_mul f₁ g₂ (Ioi 0) (Ioi 0)).symm
  have hprod₂ : (∫ t in Ioi 0, f₂ t) * (∫ s in Ioi 0, g₁ s) =
      ∫ p in Ioi 0 ×ˢ Ioi 0, g₁ p.1 * f₂ p.2 ∂(volume.prod volume) := by
    rw [mul_comm, ← setIntegral_prod_mul g₁ f₂ (Ioi 0) (Ioi 0)]
  rw [hprod₁, hprod₂, ← integral_sub hp₁ hp₂]
  refine chebyshev_double_integral_pos measurableSet_Ioi (by simp) (hp₁.sub hp₂)
    (fun t _ ↦ by simp [f₁, f₂, g₁, g₂]; ring) ?_
  rintro ⟨t, s⟩ ⟨⟨ht, hs⟩, hst⟩
  have hAB : A s * B t < A t * B s := by
    have hlt := hmono hs ht hst; rwa [div_lt_div_iff₀ (hB s hs) (hB t ht)] at hlt
  have hexp : exp (-x₁ * s - x₂ * t) < exp (-x₁ * t - x₂ * s) := exp_lt_exp.mpr (by nlinarith)
  have hval : (f₁ t * g₂ s - g₁ t * f₂ s) + (f₁ s * g₂ t - g₁ s * f₂ t) =
      (A t * B s - A s * B t) * (exp (-x₁ * t - x₂ * s) - exp (-x₁ * s - x₂ * t)) := by
    dsimp only [f₁, f₂, g₁, g₂]
    have he₁ : exp (-x₁ * t) * exp (-x₂ * s) = exp (-x₁ * t - x₂ * s) := by
      rw [← exp_add]; congr 1; ring
    have he₂ : exp (-x₁ * s) * exp (-x₂ * t) = exp (-x₁ * s - x₂ * t) := by
      rw [← exp_add]; congr 1; ring
    calc
      A t * exp (-x₁ * t) * (B s * exp (-x₂ * s)) - B t * exp (-x₁ * t) * (A s * exp (-x₂ * s)) +
        (A s * exp (-x₁ * s) * (B t * exp (-x₂ * t)) - B s * exp (-x₁ * s) * (A t * exp (-x₂ * t)))
        = (A t * B s - A s * B t) * (exp (-x₁ * t) * exp (-x₂ * s)) -
            (A t * B s - A s * B t) * (exp (-x₁ * s) * exp (-x₂ * t)) := by ring
      _ = (A t * B s - A s * B t) * (exp (-x₁ * t - x₂ * s) - exp (-x₁ * s - x₂ * t)) := by
          rw [he₁, he₂]; ring
  rw [Prod.swap_prod_mk, hval]
  exact mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hexp)

/-! ### 2. Asymptotics of `Real.polygamma` at `0⁺` and `+∞` -/

/-- **Asymptotic behavior of `x^(m + 1) ψ^{(m)}(x)` as `x → 0⁺`** (`m ≥ 1`):
`lim_{x → 0⁺} x^(m + 1) ψ^{(m)}(x) = (-1)^(m + 1) m!`. -/
theorem tendsto_pow_mul_polygamma_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ x ^ (m + 1) * polygamma m x) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))) := by
  have heq : (fun x : ℝ ↦ x ^ (m + 1) * polygamma m x) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ x ^ (m + 1) * polygamma m (x + 1) + (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hrec := polygamma_add_one_of_pos hm hx
    have hshift : polygamma m x =
        polygamma m (x + 1) - (-1 : ℝ) ^ m * (m.factorial : ℝ) / x ^ (m + 1) := by linarith
    rw [hshift, mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hx.ne'), pow_succ (-1 : ℝ) m]
    ring
  rw [tendsto_congr' heq]
  have hcont : ContinuousAt (polygamma m) 1 :=
    (differentiableAt_polygamma m fun k ↦ by positivity).continuousAt
  have hadd : Tendsto (fun x : ℝ ↦ x + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).add_const (1 : ℝ)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero m)] using
      ((continuous_pow (m + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using
    (hpow.mul (hcont.tendsto.comp hadd)).add_const ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))

/-- **Asymptotic behavior of `x^m ψ^{(m)}(x)` as `x → +∞`** (`m ≥ 1`):
`lim_{x → +∞} x^m ψ^{(m)}(x) = (-1)^(m + 1) (m - 1)!`. -/
theorem tendsto_pow_mul_polygamma_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ x ^ m * polygamma m x) atTop
      (𝓝 ((-1 : ℝ) ^ (m + 1) * ((m - 1).factorial : ℝ))) := by
  have hfac : ((m - 1).factorial : ℝ) * (m : ℝ) = (m.factorial : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Nat.factorial_succ, mul_comm]
  have hstep_lower {u : ℝ} (hu : 0 < u) :
      ((m - 1).factorial : ℝ) * (1 / u ^ m - 1 / (u + 1) ^ m) ≤
        (m.factorial : ℝ) / u ^ (m + 1) := by
    have hu1 : 0 < u + 1 := by linarith
    have hgeom : u * ((u + 1) ^ m - u ^ m) ≤ (m : ℝ) * (u + 1) ^ m := by
      have hid := geom_sum₂_mul (u + 1) u m
      rw [add_sub_cancel_left, mul_one] at hid
      rw [← hid, Finset.mul_sum]
      calc
        ∑ j ∈ Finset.range m, u * ((u + 1) ^ j * u ^ (m - 1 - j))
          ≤ ∑ _j ∈ Finset.range m, (u + 1) ^ m := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j < m := Finset.mem_range.mp hj
            have hexp : m - 1 - j + 1 = m - j := by omega
            have hpow_eq : u * ((u + 1) ^ j * u ^ (m - 1 - j)) = (u + 1) ^ j * u ^ (m - j) := by
              rw [← hexp, pow_succ']; ring
            rw [hpow_eq]
            calc
              (u + 1) ^ j * u ^ (m - j) ≤ (u + 1) ^ j * (u + 1) ^ (m - j) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (by linarith) _) (by positivity)
              _ = (u + 1) ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm.le]
        _ = (m : ℝ) * (u + 1) ^ m := by simp
    have hdiv : (1 / u ^ m - 1 / (u + 1) ^ m) * u ^ (m + 1) ≤ (m : ℝ) := by
      have hdiff_eq : (1 / u ^ m - 1 / (u + 1) ^ m) * u ^ (m + 1) =
          (u * (u + 1) ^ m - u ^ (m + 1)) / (u + 1) ^ m := by
        field_simp [hu.ne', hu1.ne']; ring
      rw [hdiff_eq, div_le_iff₀ (pow_pos hu1 m), pow_succ']
      linarith [hgeom]
    calc
      ((m - 1).factorial : ℝ) * (1 / u ^ m - 1 / (u + 1) ^ m)
        = (((m - 1).factorial : ℝ) * ((1 / u ^ m - 1 / (u + 1) ^ m) * u ^ (m + 1))) /
            u ^ (m + 1) := by
          rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hu.ne')]
      _ ≤ (((m - 1).factorial : ℝ) * (m : ℝ)) / u ^ (m + 1) := by gcongr
      _ = (m.factorial : ℝ) / u ^ (m + 1) := by rw [hfac]
  have hstep_upper {u : ℝ} (hu : 0 < u) :
      (m.factorial : ℝ) / (u + 1) ^ (m + 1) ≤
        ((m - 1).factorial : ℝ) * (1 / u ^ m - 1 / (u + 1) ^ m) := by
    have hu1 : 0 < u + 1 := by linarith
    have hgeom : (m : ℝ) * u ^ (m - 1) ≤ (u + 1) ^ m - u ^ m := by
      have hid := geom_sum₂_mul (u + 1) u m
      rw [add_sub_cancel_left, mul_one] at hid
      rw [← hid]
      calc
        (m : ℝ) * u ^ (m - 1) = ∑ _j ∈ Finset.range m, u ^ (m - 1) := by simp
        _ ≤ ∑ j ∈ Finset.range m, (u + 1) ^ j * u ^ (m - 1 - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j < m := Finset.mem_range.mp hj
            calc
              u ^ (m - 1) = u ^ j * u ^ (m - 1 - j) := by rw [← pow_add]; congr 1; omega
              _ ≤ (u + 1) ^ j * u ^ (m - 1 - j) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le (by linarith) _) (by positivity)
    have hdiv : (m : ℝ) ≤ (1 / u ^ m - 1 / (u + 1) ^ m) * (u + 1) ^ (m + 1) := by
      have hdiff_eq : (1 / u ^ m - 1 / (u + 1) ^ m) * (u + 1) ^ (m + 1) =
          ((u + 1) ^ (m + 1) - u ^ m * (u + 1)) / u ^ m := by
        field_simp [hu.ne', hu1.ne']; ring
      rw [hdiff_eq, le_div_iff₀ (pow_pos hu m), pow_succ']
      have hdiff : 0 ≤ (u + 1) ^ m - u ^ m :=
        sub_nonneg.mpr (pow_le_pow_left₀ hu.le (by linarith) m)
      have hmul1 : (m : ℝ) * u ^ m ≤ ((u + 1) ^ m - u ^ m) * u := by
        have : m - 1 + 1 = m := by omega
        calc
          (m : ℝ) * u ^ m = (m : ℝ) * u ^ (m - 1) * u := by
            nth_rw 2 [← this]; rw [pow_succ']; ring
          _ ≤ ((u + 1) ^ m - u ^ m) * u := by gcongr
      nlinarith
    calc
      (m.factorial : ℝ) / (u + 1) ^ (m + 1)
        = (((m - 1).factorial : ℝ) * (m : ℝ)) / (u + 1) ^ (m + 1) := by rw [hfac]
      _ ≤ (((m - 1).factorial : ℝ) * ((1 / u ^ m - 1 / (u + 1) ^ m) * (u + 1) ^ (m + 1))) /
            (u + 1) ^ (m + 1) := by gcongr
      _ = ((m - 1).factorial : ℝ) * (1 / u ^ m - 1 / (u + 1) ^ m) := by
          rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hu1.ne')]
  have htel {x : ℝ} (hx : 0 < x) :
      HasSum (fun k : ℕ ↦ ((m - 1).factorial : ℝ) * (1 / (x + k) ^ m - 1 / (x + k + 1) ^ m))
        (((m - 1).factorial : ℝ) / x ^ m) := by
    have h1 : HasSum (fun k : ℕ ↦ 1 / (x + k) ^ m - 1 / (x + k + 1) ^ m) (1 / x ^ m) := by
      rw [_root_.hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
        have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hxk m)
          (pow_le_pow_left₀ hxk.le (by linarith) m))]
      have hpsum (N : ℕ) :
          ∑ k ∈ Finset.range N, (1 / (x + k) ^ m - 1 / (x + k + 1) ^ m) =
            1 / x ^ m - 1 / (x + N) ^ m := by
        have hterm (k : ℕ) :
            1 / (x + k) ^ m - 1 / (x + k + 1) ^ m =
              1 / (x + k) ^ m - 1 / (x + ((k + 1 : ℕ) : ℝ)) ^ m := by push_cast; ring
        simp_rw [hterm]
        simpa [add_zero] using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (x + k) ^ m) N
      simp_rw [hpsum]
      have hinv : Tendsto (fun N : ℕ ↦ 1 / (x + N) ^ m) atTop (𝓝 0) := by
        have hpow_top : Tendsto (fun N : ℕ ↦ (x + (N : ℝ)) ^ m) atTop atTop :=
          (tendsto_pow_atTop (by omega : m ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow_top
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    simpa [div_eq_mul_inv] using h1.mul_left ((m - 1).factorial : ℝ)
  have hbounds : ∀ᶠ x : ℝ in atTop,
      ((m - 1).factorial : ℝ) ≤ x ^ m * ((-1 : ℝ) ^ (m + 1) * polygamma m x) ∧
        x ^ m * ((-1 : ℝ) ^ (m + 1) * polygamma m x) ≤
          (m.factorial : ℝ) / x + ((m - 1).factorial : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hseries : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + k) ^ (m + 1))
        ((-1 : ℝ) ^ (m + 1) * polygamma m x) :=
      ((hasSum_polygamma_of_pos hm hx).mul_left ((-1 : ℝ) ^ (m + 1))).congr_fun fun k ↦ by
        rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hlow : ((m - 1).factorial : ℝ) / x ^ m ≤ (-1 : ℝ) ^ (m + 1) * polygamma m x :=
      hasSum_le (fun k ↦ hstep_lower (by linarith [Nat.cast_nonneg (α := ℝ) k])) (htel hx) hseries
    have hup : (-1 : ℝ) ^ (m + 1) * polygamma m x ≤
        (m.factorial : ℝ) / x ^ (m + 1) + ((m - 1).factorial : ℝ) / x ^ m := by
      have hseries' : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + k) ^ (m + 1))
          (((-1 : ℝ) ^ (m + 1) * polygamma m x - (m.factorial : ℝ) / x ^ (m + 1)) +
            ∑ i ∈ Finset.range 1, (m.factorial : ℝ) / (x + i) ^ (m + 1)) := by simpa using hseries
      have hshift : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + ((k + 1 : ℕ) : ℝ)) ^ (m + 1))
          ((-1 : ℝ) ^ (m + 1) * polygamma m x - (m.factorial : ℝ) / x ^ (m + 1)) :=
        (hasSum_nat_add_iff 1).mpr hseries'
      have hle_shift : (-1 : ℝ) ^ (m + 1) * polygamma m x - (m.factorial : ℝ) / x ^ (m + 1) ≤
          ((m - 1).factorial : ℝ) / x ^ m := by
        refine hasSum_le (fun k ↦ ?_) hshift (htel hx)
        have hcast : x + ((k + 1 : ℕ) : ℝ) = (x + k) + 1 := by push_cast; ring
        rw [hcast]; exact hstep_upper (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hxpow : 0 < x ^ m := pow_pos hx m
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hlow hxpow.le
      rwa [mul_div_cancel₀ _ hxpow.ne'] at this
    · have := mul_le_mul_of_nonneg_left hup hxpow.le
      have hrhs : x ^ m * ((m.factorial : ℝ) / x ^ (m + 1) + ((m - 1).factorial : ℝ) / x ^ m) =
          (m.factorial : ℝ) / x + ((m - 1).factorial : ℝ) := by
        rw [mul_add, mul_div_cancel₀ _ hxpow.ne', pow_succ']; field_simp [hx.ne', hxpow.ne']
      rwa [hrhs] at this
  have hlim_abs : Tendsto (fun x : ℝ ↦ x ^ m * ((-1 : ℝ) ^ (m + 1) * polygamma m x)) atTop
      (𝓝 ((m - 1).factorial : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (((m - 1).factorial : ℝ))
  refine (hlim_abs.const_mul ((-1 : ℝ) ^ (m + 1))).congr fun x ↦ ?_
  calc
    (-1 : ℝ) ^ (m + 1) * (x ^ m * ((-1 : ℝ) ^ (m + 1) * polygamma m x))
      = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * (x ^ m * polygamma m x) := by ring
    _ = x ^ m * polygamma m x := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-! ### 3. Strict convexity of `y ↦ y / (exp y - 1)` on `(0, ∞)` -/

private def bernoulliKernel (y : ℝ) : ℝ := y / (exp y - 1)

private def bernoulliKernelDeriv (y : ℝ) : ℝ := (exp y - 1 - y * exp y) / (exp y - 1) ^ 2

private theorem exp_sub_one_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < exp y - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr hy)

private theorem one_sub_exp_neg_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - exp (-y) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))

private theorem one_sub_exp_neg_mul_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 < 1 - exp (-t * s) := by
  rw [neg_mul]; exact one_sub_exp_neg_pos (mul_pos ht hs)

private theorem hasDerivAt_bernoulliKernel {y : ℝ} (hy : 0 < y) :
    HasDerivAt bernoulliKernel (bernoulliKernelDeriv y) y := by
  have h := (hasDerivAt_id' y).div ((Real.hasDerivAt_exp y).sub_const (1 : ℝ))
    (exp_sub_one_pos_of_pos hy).ne'
  refine h.congr_deriv ?_; dsimp [bernoulliKernelDeriv]; ring

private theorem bernoulliKernel_poly_pos {y : ℝ} (hy : 0 < y) :
    0 < (y - 2) * exp y + y + 2 := by
  let p₁ : ℝ → ℝ := fun t ↦ (t - 1) * exp t + 1
  let p₀ : ℝ → ℝ := fun t ↦ (t - 2) * exp t + t + 2
  have hp₁_deriv (t : ℝ) : HasDerivAt p₁ (t * exp t) t := by
    have h := (((hasDerivAt_id' t).sub_const (1 : ℝ)).mul (Real.hasDerivAt_exp t)).add_const (1 : ℝ)
    refine h.congr_deriv ?_; ring
  have hp₁_mono : StrictMonoOn p₁ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hp₁_deriv t).deriv]; exact mul_pos ht (exp_pos t)
  have hp₀_deriv (t : ℝ) : HasDerivAt p₀ (p₁ t) t := by
    have h := ((((hasDerivAt_id' t).sub_const (2 : ℝ)).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id' t)).add_const (2 : ℝ)
    refine h.congr_deriv ?_; dsimp [p₁]; ring
  have hp₀_mono : StrictMonoOn p₀ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hp₀_deriv t).deriv]
    have h0 : p₁ 0 = 0 := by simp [p₁]
    rw [← h0]; exact hp₁_mono self_mem_Ici ht.le ht
  have h0 : p₀ 0 = 0 := by simp [p₀]
  have hpos := hp₀_mono self_mem_Ici hy.le hy
  rwa [h0] at hpos

private theorem strictMonoOn_bernoulliKernelDeriv : StrictMonoOn bernoulliKernelDeriv (Ioi 0) := by
  have hderiv (y : ℝ) (hy : 0 < y) :
      HasDerivAt bernoulliKernelDeriv
        (exp y * ((y - 2) * exp y + y + 2) / (exp y - 1) ^ 3) y := by
    have hne : exp y - 1 ≠ 0 := (exp_sub_one_pos_of_pos hy).ne'
    have hnum : HasDerivAt (fun t ↦ exp t - 1 - t * exp t) (-y * exp y) y := by
      have h := ((Real.hasDerivAt_exp y).sub_const (1 : ℝ)).sub
        ((hasDerivAt_id' y).mul (Real.hasDerivAt_exp y))
      refine h.congr_deriv ?_; ring
    have hden : HasDerivAt (fun t ↦ (exp t - 1) ^ 2) (2 * (exp y - 1) * exp y) y := by
      have h := ((Real.hasDerivAt_exp y).sub_const (1 : ℝ)).pow 2
      refine h.congr_deriv ?_; ring
    refine (hnum.div hden (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp [hne]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi] at hy; rw [(hderiv y hy).deriv]
  have h1 := exp_sub_one_pos_of_pos hy; have h2 := bernoulliKernel_poly_pos hy; positivity

private theorem tendsto_bernoulliKernel_nhdsGT_zero :
    Tendsto bernoulliKernel (𝓝[>] 0) (𝓝 1) := by
  have hslope : Tendsto (fun y : ℝ ↦ (exp y - 1) / y) (𝓝[>] 0) (𝓝 1) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := ({0} : Set ℝ)ᶜ)
        (fun y (hy : 0 < y) ↦ hy.ne'))
    rw [Real.exp_zero] at hd
    refine hd.congr fun y ↦ ?_; simp [smul_eq_mul, div_eq_inv_mul]
  have hinv := hslope.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp [bernoulliKernel, inv_div]

private theorem bernoulliKernel_superadd {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bernoulliKernel x + bernoulliKernel y < 1 + bernoulliKernel (x + y) := by
  let H : ℝ → ℝ := fun z ↦ bernoulliKernel (x + z) - bernoulliKernel z
  have hH_deriv (z : ℝ) (hz : 0 < z) :
      HasDerivAt H (bernoulliKernelDeriv (x + z) - bernoulliKernelDeriv z) z := by
    have h1 : HasDerivAt (fun t ↦ bernoulliKernel (x + t)) (bernoulliKernelDeriv (x + z)) z :=
      ((hasDerivAt_bernoulliKernel (add_pos hx hz)).comp (h₂ := bernoulliKernel) z
        ((hasDerivAt_id' z).const_add x)).congr_deriv (mul_one _)
    exact h1.sub (hasDerivAt_bernoulliKernel hz)
  have hH_mono : StrictMonoOn H (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun z hz ↦ (hH_deriv z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
    rw [interior_Ioi] at hz; rw [(hH_deriv z hz).deriv, sub_pos]
    exact strictMonoOn_bernoulliKernelDeriv hz (add_pos hx hz) (by linarith)
  have hH_lim : Tendsto H (𝓝[>] 0) (𝓝 (bernoulliKernel x - 1)) := by
    have hc : ContinuousAt (fun z ↦ bernoulliKernel (x + z)) 0 := by
      have h1 : HasDerivAt (fun t ↦ bernoulliKernel (x + t)) (bernoulliKernelDeriv (x + 0)) 0 :=
        ((hasDerivAt_bernoulliKernel (by linarith)).comp (h₂ := bernoulliKernel) (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).const_add x)).congr_deriv (mul_one _)
      exact h1.continuousAt
    have hc' : Tendsto (fun z ↦ bernoulliKernel (x + z)) (𝓝[>] 0) (𝓝 (bernoulliKernel x)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hc'.sub tendsto_bernoulliKernel_nhdsGT_zero
  have hle : bernoulliKernel x - 1 < H y := by
    obtain ⟨z, hz0, hzy⟩ := exists_between hy
    have hle0 : bernoulliKernel x - 1 ≤ H z := by
      refine le_of_tendsto hH_lim ?_
      filter_upwards [Ioo_mem_nhdsGT hz0] with w hw; exact (hH_mono hw.1 hz0 hw.2).le
    linarith [hH_mono hz0 hy hzy]
  dsimp [H] at hle; linarith

private theorem hasDerivAt_log_one_sub_exp_neg_mul {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun r ↦ log (1 - exp (-r * a))) ((1 / t) * bernoulliKernel (t * a)) t := by
  have hta : 0 < t * a := mul_pos ht ha
  have hpos : 0 < 1 - exp (-t * a) := one_sub_exp_neg_mul_pos ht ha
  have hinner : HasDerivAt (fun r ↦ 1 - exp (-r * a)) (a * exp (-t * a)) t := by
    have h1 : HasDerivAt (fun r ↦ -r * a) (-a) t := by
      refine ((hasDerivAt_id' t).neg.mul_const a).congr_deriv ?_; ring
    refine (((Real.hasDerivAt_exp (-t * a)).comp t h1).const_sub (1 : ℝ)).congr_deriv ?_; ring
  refine (hinner.log hpos.ne').congr_deriv ?_
  dsimp [bernoulliKernel]
  have hexp_ne : exp (t * a) ≠ 0 := exp_ne_zero _
  have hden_ne : exp (t * a) - 1 ≠ 0 := (exp_sub_one_pos_of_pos hta).ne'
  have hrel : 1 - exp (-t * a) = (exp (t * a) - 1) / exp (t * a) := by
    rw [neg_mul, exp_neg]; field_simp [hexp_ne]
  rw [hrel]; field_simp [ht.ne', hden_ne, hexp_ne]
  rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]

private theorem log_submodular_one_sub_exp {u s t₁ t₂ : ℝ}
    (hu : 1 / 2 < u) (hus : u < s) (hs : s < 1) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    (1 - exp (-t₁ * s)) * (1 - exp (-t₁ * (1 - s))) *
      (1 - exp (-t₂ * u)) * (1 - exp (-t₂ * (1 - u))) <
    (1 - exp (-t₁ * u)) * (1 - exp (-t₁ * (1 - u))) *
      (1 - exp (-t₂ * s)) * (1 - exp (-t₂ * (1 - s))) := by
  let F : ℝ → ℝ := fun t ↦
    log (1 - exp (-t * s)) + log (1 - exp (-t * (1 - s))) -
      log (1 - exp (-t * u)) - log (1 - exp (-t * (1 - u)))
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hu0 : 0 < u := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hF_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt F ((1 / t) * ((bernoulliKernel (t * s) + bernoulliKernel (t * (1 - s))) -
        (bernoulliKernel (t * u) + bernoulliKernel (t * (1 - u))))) t := by
    have h1 := hasDerivAt_log_one_sub_exp_neg_mul hs0 ht
    have h2 := hasDerivAt_log_one_sub_exp_neg_mul h1s ht
    have h3 := hasDerivAt_log_one_sub_exp_neg_mul hu0 ht
    have h4 := hasDerivAt_log_one_sub_exp_neg_mul h1u ht
    refine (((h1.add h2).sub h3).sub h4).congr_deriv ?_; ring
  have hF_mono : StrictMonoOn F (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hF_deriv t ht).deriv]
    let G : ℝ → ℝ := fun r ↦ bernoulliKernel (t * r) + bernoulliKernel (t * (1 - r))
    have hG_deriv (r : ℝ) (hr : r ∈ Ioo (1 / 2 : ℝ) 1) :
        HasDerivAt G (t * (bernoulliKernelDeriv (t * r) -
          bernoulliKernelDeriv (t * (1 - r)))) r := by
      have ha : HasDerivAt (fun x ↦ bernoulliKernel (t * x))
          (bernoulliKernelDeriv (t * r) * t) r :=
        ((hasDerivAt_bernoulliKernel (mul_pos ht (by linarith [hr.1]))).comp
          (h₂ := bernoulliKernel) r ((hasDerivAt_id' r).const_mul t)).congr_deriv (by ring)
      have hb : HasDerivAt (fun x ↦ bernoulliKernel (t * (1 - x)))
          (bernoulliKernelDeriv (t * (1 - r)) * (-t)) r := by
        have hd : HasDerivAt (fun x ↦ t * (1 - x)) (-t) r := by
          refine (((hasDerivAt_id' r).const_sub (1 : ℝ)).const_mul t).congr_deriv ?_; ring
        exact (hasDerivAt_bernoulliKernel (mul_pos ht (sub_pos.mpr hr.2))).comp r hd
      refine (ha.add hb).congr_deriv ?_; ring
    have hG_mono : StrictMonoOn G (Ioo (1 / 2 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (1 / 2) 1)
        (fun r hr ↦ (hG_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
      rw [interior_Ioo] at hr; rw [(hG_deriv r hr).deriv]
      have h1r : 0 < t * (1 - r) := mul_pos ht (sub_pos.mpr hr.2)
      have hr' : 0 < t * r := mul_pos ht (by linarith [hr.1])
      have hlt' : t * (1 - r) < t * r := mul_lt_mul_of_pos_left (by linarith [hr.1]) ht
      have h3 := strictMonoOn_bernoulliKernelDeriv h1r hr' hlt'
      exact mul_pos ht (sub_pos.mpr h3)
    exact mul_pos (one_div_pos.mpr ht)
      (sub_pos.mpr (hG_mono ⟨hu, by linarith⟩ ⟨by linarith, hs⟩ hus))
  have hexp := exp_lt_exp.mpr (hF_mono ht₁ (ht₁.trans ht₁₂) ht₁₂)
  have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
  have hp₁ := one_sub_exp_neg_mul_pos ht₁ hs0
  have hp₂ := one_sub_exp_neg_mul_pos ht₁ h1s
  have hp₃ := one_sub_exp_neg_mul_pos ht₁ hu0
  have hp₄ := one_sub_exp_neg_mul_pos ht₁ h1u
  have hq₁ := one_sub_exp_neg_mul_pos ht₂ hs0
  have hq₂ := one_sub_exp_neg_mul_pos ht₂ h1s
  have hq₃ := one_sub_exp_neg_mul_pos ht₂ hu0
  have hq₄ := one_sub_exp_neg_mul_pos ht₂ h1u
  have heval (t : ℝ) (h1 : 0 < 1 - exp (-t * s)) (h2 : 0 < 1 - exp (-t * (1 - s)))
      (h3 : 0 < 1 - exp (-t * u)) (h4 : 0 < 1 - exp (-t * (1 - u))) :
      exp (F t) = ((1 - exp (-t * s)) * (1 - exp (-t * (1 - s)))) /
        ((1 - exp (-t * u)) * (1 - exp (-t * (1 - u)))) := by
    dsimp [F]
    rw [sub_sub, exp_sub, exp_add, exp_add, exp_log h1, exp_log h2, exp_log h3, exp_log h4]
  rw [heval t₁ hp₁ hp₂ hp₃ hp₄, heval t₂ hq₁ hq₂ hq₃ hq₄,
    div_lt_div_iff₀ (mul_pos hp₃ hp₄) (mul_pos hq₃ hq₄)] at hexp
  convert hexp using 1 <;> ring

/-! ### 4. Beta-Laplace convolution identity -/

private theorem setLIntegral_prod_exp_add {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (x : ℝ) :
    (∫⁻ u in Ioi 0, f u * ENNReal.ofReal (exp (-x * u))) *
      (∫⁻ v in Ioi 0, g v * ENNReal.ofReal (exp (-x * v))) =
      ∫⁻ t in Ioi 0,
        (ENNReal.ofReal t * ∫⁻ s in Ioo 0 1, f (t * s) * g (t * (1 - s))) *
          ENNReal.ofReal (exp (-x * t)) := by
  let F : ℝ → ℝ≥0∞ := fun u ↦ f u * ENNReal.ofReal (exp (-x * u))
  let G : ℝ → ℝ≥0∞ := fun v ↦ g v * ENNReal.ofReal (exp (-x * v))
  have hF : Measurable F := hf.mul (by fun_prop)
  have hG : Measurable G := hg.mul (by fun_prop)
  have hprod : (∫⁻ u in Ioi 0, F u) * (∫⁻ v in Ioi 0, G v) =
      ∫⁻ u in Ioi 0, ∫⁻ v in Ioi 0, F u * G v := by
    rw [← setLIntegral_prod (fun p : ℝ × ℝ ↦ F p.1 * G p.2)
      ((hF.comp measurable_fst).mul (hG.comp measurable_snd)).aemeasurable,
      ← Measure.prod_restrict, lintegral_prod_mul hF.aemeasurable hG.aemeasurable]
  have hshift (u : ℝ) : ∫⁻ v in Ioi 0, F u * G v = ∫⁻ t in Ioi u, F u * G (t - u) := by
    have hmp : MeasurePreserving (fun v ↦ u + v) volume volume :=
      measurePreserving_add_left volume u
    have h1 : ∫⁻ v in Ioi 0, F u * G v = ∫⁻ v, (Ioi (0 : ℝ)).indicator (fun v ↦ F u * G v) v :=
      (lintegral_indicator measurableSet_Ioi _).symm
    have h2 : ∫⁻ t in Ioi u, F u * G (t - u) =
        ∫⁻ t, (Ioi u).indicator (fun t ↦ F u * G (t - u)) t :=
      (lintegral_indicator measurableSet_Ioi _).symm
    rw [h1]
    conv_rhs => rw [h2, ← hmp.lintegral_comp_emb (MeasurableEquiv.addLeft u).measurableEmbedding]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : 0 < v
    · have huv : u < u + v := by linarith
      simp [hv, huv]
    · have huv : ¬ u < u + v := by linarith
      simp [hv, huv]
  rw [hprod]
  simp_rw [hshift]
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦ (Ioi p.1).indicator (fun t ↦ F p.1 * G (t - p.1)) p.2
  have hH_meas : Measurable H := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have heq : H =
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p : ℝ × ℝ ↦ F p.1 * G (p.2 - p.1)) := by
      ext ⟨u, t⟩; by_cases h : u < t <;> simp [H, Set.indicator_apply, h]
    rw [heq]
    exact Measurable.indicator
      ((hF.comp measurable_fst).mul (hG.comp (measurable_snd.sub measurable_fst))) hs
  have hfubini : (∫⁻ u in Ioi 0, ∫⁻ t in Ioi u, F u * G (t - u)) =
      ∫⁻ t in Ioi 0, ∫⁻ u in Ioo 0 t, F u * G (t - u) := by
    have h1 : (∫⁻ u in Ioi 0, ∫⁻ t in Ioi u, F u * G (t - u)) =
        ∫⁻ u in Ioi 0, ∫⁻ t, H (u, t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
        (lintegral_indicator measurableSet_Ioi (fun t ↦ F u * G (t - u))).symm
    have h2 : (∫⁻ u in Ioi 0, ∫⁻ t, H (u, t)) = ∫⁻ t, ∫⁻ u in Ioi 0, H (u, t) := by
      rw [← lintegral_prod _ hH_meas.aemeasurable, lintegral_prod_symm _ hH_meas.aemeasurable]
    have h3 : (∫⁻ t, ∫⁻ u in Ioi 0, H (u, t)) =
        ∫⁻ t in Ioi 0, ∫⁻ u in Ioo 0 t, F u * G (t - u) := by
      have hsplit : (fun t ↦ ∫⁻ u in Ioi 0, H (u, t)) =
          (Ioi (0 : ℝ)).indicator (fun t ↦ ∫⁻ u in Ioo 0 t, F u * G (t - u)) := by
        ext t
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu0 : 0 < u <;> by_cases hut : u < t <;>
            simp [H, Set.indicator_apply, hu0, hut]
        · rw [Set.indicator_of_notMem ht]
          refine setLIntegral_eq_zero measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          have hnot : ¬ t ∈ Ioi u := by simp; linarith
          simp [H, Set.indicator_of_notMem hnot]
      rw [hsplit, lintegral_indicator measurableSet_Ioi]
    rw [h1, h2, h3]
  rw [hfubini]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have himg : (fun s : ℝ ↦ t * s) '' Ioo 0 1 = Ioo 0 t := by
    ext u; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; exact ⟨mul_pos ht hs0, by nlinarith⟩
    · rintro ⟨hu0, hut⟩
      exact ⟨u / t, ⟨div_pos hu0 ht, (div_lt_one ht).mpr hut⟩, mul_div_cancel₀ u ht.ne'⟩
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ t * r) t (Ioo 0 1) s := fun s _ ↦ by
    simpa using ((hasDerivAt_id' s).const_mul t).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ t * r) (Ioo 0 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have habs : ENNReal.ofReal |t| = ENNReal.ofReal t := by rw [abs_of_pos ht]
  simp_rw [habs]
  have hm_prod : Measurable (fun s ↦ f (t * s) * g (t * (1 - s))) :=
    (hf.comp (measurable_const.mul measurable_id)).mul
      (hg.comp (measurable_const.mul (measurable_const.sub measurable_id)))
  have hm_FG : Measurable (fun s ↦ F (t * s) * G (t - t * s)) :=
    (hF.comp (measurable_const.mul measurable_id)).mul
      (hG.comp (measurable_const.sub (measurable_const.mul measurable_id)))
  have hm_rhs : Measurable (fun s ↦ ENNReal.ofReal t * (f (t * s) * g (t * (1 - s)))) :=
    measurable_const.mul hm_prod
  conv_rhs => rw [← lintegral_const_mul (ENNReal.ofReal t) hm_prod,
    ← lintegral_mul_const (ENNReal.ofReal (exp (-x * t))) hm_rhs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  dsimp only [F, G]
  have hts : t - t * s = t * (1 - s) := by ring
  have hexp : ENNReal.ofReal (exp (-x * (t * s))) * ENNReal.ofReal (exp (-x * (t * (1 - s)))) =
      ENNReal.ofReal (exp (-x * t)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  rw [hts]
  calc
    ENNReal.ofReal t * (f (t * s) * ENNReal.ofReal (exp (-x * (t * s))) *
        (g (t * (1 - s)) * ENNReal.ofReal (exp (-x * (t * (1 - s))))))
      = (ENNReal.ofReal t * (f (t * s) * g (t * (1 - s)))) *
          (ENNReal.ofReal (exp (-x * (t * s))) * ENNReal.ofReal (exp (-x * (t * (1 - s))))) := by
        ring
    _ = (ENNReal.ofReal t * (f (t * s) * g (t * (1 - s)))) * ENNReal.ofReal (exp (-x * t)) := by
        rw [hexp]

private def turanBetaIntegrand (a b : ℕ) (t s : ℝ) : ℝ :=
  s ^ a * (1 - s) ^ b / ((1 - exp (-t * s)) * (1 - exp (-t * (1 - s))))

private theorem measurable_turanBetaIntegrand (a b : ℕ) (t : ℝ) :
    Measurable (turanBetaIntegrand a b t) := by
  unfold turanBetaIntegrand
  exact ((measurable_id.pow_const a).mul ((measurable_const.sub measurable_id).pow_const b)).div
    ((measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      (measurable_const.sub
        (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id)))))

private def turanConvKernel (a b : ℕ) (t : ℝ) : ℝ :=
  t ^ (a + b + 1) * ∫ s in Ioo (0 : ℝ) 1, turanBetaIntegrand a b t s

private theorem measurable_turanConvKernel (a b : ℕ) : Measurable (turanConvKernel a b) := by
  have hm : Measurable (Function.uncurry (turanBetaIntegrand a b)) := by
    change Measurable fun p : ℝ × ℝ ↦
      p.2 ^ a * (1 - p.2) ^ b / ((1 - exp (-p.1 * p.2)) * (1 - exp (-p.1 * (1 - p.2))))
    exact ((measurable_snd.pow_const a).mul ((measurable_const.sub measurable_snd).pow_const b)).div
      ((measurable_const.sub
          (Real.measurable_exp.comp (measurable_fst.neg.mul measurable_snd))).mul
        (measurable_const.sub
          (Real.measurable_exp.comp
            (measurable_fst.neg.mul (measurable_const.sub measurable_snd)))))
  exact (measurable_id.pow_const (a + b + 1)).mul
    hm.stronglyMeasurable.integral_prod_right.measurable

private theorem one_sub_exp_neg_ge_div {y : ℝ} (hy : 0 ≤ y) :
    y / (1 + y) ≤ 1 - exp (-y) := by
  have h1y : 0 < 1 + y := by linarith
  have hinv : exp (-y) ≤ 1 / (1 + y) := by
    rw [exp_neg, one_div]; exact inv_anti₀ h1y (by linarith [add_one_le_exp y])
  have hsub : 1 - 1 / (1 + y) = y / (1 + y) := by field_simp [h1y.ne']; ring
  linarith

private theorem one_sub_exp_neg_mul_ge_div {t s : ℝ} (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    t * s / (1 + t) ≤ 1 - exp (-t * s) := by
  have h1 := one_sub_exp_neg_ge_div (mul_nonneg ht.le hs0)
  rw [← neg_mul] at h1
  have h2 : t * s / (1 + t) ≤ t * s / (1 + t * s) :=
    div_le_div_of_nonneg_left (mul_nonneg ht.le hs0) (by positivity) (by nlinarith)
  linarith

private theorem integrableOn_turanBetaIntegrand {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (turanBetaIntegrand a b t) (Ioo (0 : ℝ) 1) := by
  refine IntegrableOn.of_bound (by simp)
    (measurable_turanBetaIntegrand a b t).aestronglyMeasurable (((1 + t) / t) ^ 2) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun s (hs : s ∈ Ioo 0 1) ↦ ?_
  have hs0 : 0 < s := hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hden1 := one_sub_exp_neg_mul_ge_div ht hs0.le hs.2.le
  have hden2 := one_sub_exp_neg_mul_ge_div ht h1s.le (by linarith)
  have hp1 := one_sub_exp_neg_mul_pos ht hs0
  have hp2 := one_sub_exp_neg_mul_pos ht h1s
  have hpos : 0 ≤ turanBetaIntegrand a b t s := by dsimp [turanBetaIntegrand]; positivity
  rw [Real.norm_of_nonneg hpos]
  have hprod_den : (t * s / (1 + t)) * (t * (1 - s) / (1 + t)) ≤
      (1 - exp (-t * s)) * (1 - exp (-t * (1 - s))) :=
    mul_le_mul hden1 hden2 (by positivity) hp1.le
  have hprod_pos : 0 < (t * s / (1 + t)) * (t * (1 - s) / (1 + t)) := by positivity
  have hs_le : s ^ (a - 1) ≤ 1 := pow_le_one₀ hs0.le hs.2.le
  have h1s_le : (1 - s) ^ (b - 1) ≤ 1 := pow_le_one₀ h1s.le (by linarith)
  calc
    turanBetaIntegrand a b t s
      ≤ s ^ a * (1 - s) ^ b / ((t * s / (1 + t)) * (t * (1 - s) / (1 + t))) :=
        div_le_div_of_nonneg_left (by positivity) hprod_pos hprod_den
    _ = ((1 + t) / t) ^ 2 * (s ^ (a - 1) * (1 - s) ^ (b - 1)) := by
        have ha' : a = (a - 1) + 1 := by omega
        have hb' : b = (b - 1) + 1 := by omega
        nth_rw 1 [ha', hb']; rw [pow_succ, pow_succ]; field_simp [ht.ne', hs0.ne', h1s.ne']
    _ ≤ ((1 + t) / t) ^ 2 * (1 * 1) := by gcongr
    _ = ((1 + t) / t) ^ 2 := by ring

private theorem turanConvKernel_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : 0 < t) : 0 < turanConvKernel a b t := by
  have hbeta_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < turanBetaIntegrand a b t s := fun s hs ↦ by
    dsimp [turanBetaIntegrand]
    have hs0 := hs.1; have h1s := sub_pos.mpr hs.2
    have hp1 := one_sub_exp_neg_mul_pos ht hs0; have hp2 := one_sub_exp_neg_mul_pos ht h1s
    positivity
  dsimp [turanConvKernel]
  refine mul_pos (pow_pos ht _) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hbeta_pos s hs).le)
    (integrableOn_turanBetaIntegrand ha hb ht)]
  exact lt_of_lt_of_le (by simp) (measure_mono fun s hs ↦ ⟨ne_of_gt (hbeta_pos s hs), hs⟩)

private theorem polygamma_prod_eq_laplace_turanConvKernel {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t ↦ turanConvKernel a b t * exp (-x * t)) (Ioi 0) ∧
      ((-1 : ℝ) ^ (a + 1) * polygamma a x) * ((-1 : ℝ) ^ (b + 1) * polygamma b x) =
        ∫ t in Ioi 0, turanConvKernel a b t * exp (-x * t) := by
  let f : ℝ → ℝ := fun u ↦ u ^ a / (1 - exp (-u))
  let g : ℝ → ℝ := fun v ↦ v ^ b / (1 - exp (-v))
  have hf_nn {u : ℝ} (hu : 0 < u) : 0 ≤ f u := by
    dsimp [f]; have hu0 := one_sub_exp_neg_pos hu; positivity
  have hg_nn {v : ℝ} (hv : 0 < v) : 0 ≤ g v := by
    dsimp [g]; have hv0 := one_sub_exp_neg_pos hv; positivity
  have hIa : ENNReal.ofReal ((-1 : ℝ) ^ (a + 1) * polygamma a x) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (f u) * ENNReal.ofReal (exp (-x * u)) := by
    rw [neg_one_pow_mul_polygamma_eq_integral ha hx,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi ha hx)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
          have hu0 := one_sub_exp_neg_pos hu; positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [← ENNReal.ofReal_mul (hf_nn hu)]; congr 1; dsimp [f]; ring
  have hIb : ENNReal.ofReal ((-1 : ℝ) ^ (b + 1) * polygamma b x) =
      ∫⁻ v in Ioi 0, ENNReal.ofReal (g v) * ENNReal.ofReal (exp (-x * v)) := by
    rw [neg_one_pow_mul_polygamma_eq_integral hb hx,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hb hx)
        ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ by
          have hv0 := one_sub_exp_neg_pos hv; positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [← ENNReal.ofReal_mul (hg_nn hv)]; congr 1; dsimp [g]; ring
  have hprod_ofReal :
      ENNReal.ofReal (((-1 : ℝ) ^ (a + 1) * polygamma a x) *
        ((-1 : ℝ) ^ (b + 1) * polygamma b x)) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (turanConvKernel a b t * exp (-x * t)) := by
    rw [ENNReal.ofReal_mul (neg_one_pow_mul_polygamma_pos ha hx).le, hIa, hIb,
      setLIntegral_prod_exp_add (by fun_prop) (by fun_prop) x]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hbeta_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ turanBetaIntegrand a b t s := by
      intro s hs
      dsimp [turanBetaIntegrand]
      have hs0 := hs.1; have h1s := sub_pos.mpr hs.2
      have hp1 := one_sub_exp_neg_mul_pos ht hs0
      have hp2 := one_sub_exp_neg_mul_pos ht h1s
      positivity
    have hinner : (∫⁻ s in Ioo 0 1, ENNReal.ofReal (f (t * s)) * ENNReal.ofReal (g (t * (1 - s)))) =
        ENNReal.ofReal (t ^ (a + b)) *
          ENNReal.ofReal (∫ s in Ioo 0 1, turanBetaIntegrand a b t s) := by
      have hm_ofReal : Measurable (fun s ↦ ENNReal.ofReal (turanBetaIntegrand a b t s)) :=
        ENNReal.measurable_ofReal.comp (measurable_turanBetaIntegrand a b t)
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_turanBetaIntegrand ha hb ht)
          ((ae_restrict_mem measurableSet_Ioo).mono hbeta_nn)]
      conv_rhs => rw [← lintegral_const_mul _ hm_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [← ENNReal.ofReal_mul (hf_nn (mul_pos ht hs.1)),
        ← ENNReal.ofReal_mul (pow_nonneg ht.le _)]
      congr 1; dsimp [f, g, turanBetaIntegrand]
      rw [mul_pow, mul_pow, neg_mul t s, neg_mul t (1 - s), div_mul_div_comm, pow_add t a b]
      ring
    have hint_nn : 0 ≤ ∫ s in Ioo 0 1, turanBetaIntegrand a b t s :=
      setIntegral_nonneg measurableSet_Ioo hbeta_nn
    rw [hinner, ← mul_assoc, ← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_mul (mul_nonneg ht.le (pow_nonneg ht.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ht.le (pow_nonneg ht.le _)) hint_nn)]
    congr 1; dsimp [turanConvKernel]; rw [pow_succ' t (a + b)]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ turanConvKernel a b t * exp (-x * t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (turanConvKernel_pos ha hb ht).le (exp_pos _).le
  have hmeas : Measurable (fun t : ℝ ↦ turanConvKernel a b t * exp (-x * t)) :=
    (measurable_turanConvKernel a b).mul (by fun_prop)
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, ← hprod_ofReal]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, ← hprod_ofReal,
      ENNReal.toReal_ofReal (mul_nonneg (neg_one_pow_mul_polygamma_pos ha hx).le
        (neg_one_pow_mul_polygamma_pos hb hx).le)]

/-! ### 5. Polygamma Turán ratio (`n ≥ 1`) -/

/-- **Polygamma Turán ratio**:
`R_n(x) = (ψ^{(n + 1)}(x))^2 / (ψ^{(n)}(x) ψ^{(n + 2)}(x))`. -/
@[expose] def polygammaTuranRatio (n : ℕ) (x : ℝ) : ℝ :=
  (polygamma (n + 1) x) ^ 2 / (polygamma n x * polygamma (n + 2) x)

/-- Definitional unfolding of `Real.polygammaTuranRatio`. -/
theorem polygammaTuranRatio_def (n : ℕ) (x : ℝ) :
    polygammaTuranRatio n x =
      (polygamma (n + 1) x) ^ 2 / (polygamma n x * polygamma (n + 2) x) :=
  rfl

/-- Application simp-lemma for `Real.polygammaTuranRatio`. -/
@[simp, grind =]
theorem polygammaTuranRatio_apply (n : ℕ) (x : ℝ) :
    polygammaTuranRatio n x =
      (polygamma (n + 1) x) ^ 2 / (polygamma n x * polygamma (n + 2) x) :=
  rfl

private theorem polygammaTuranRatio_eq_abs_ratio (n : ℕ) (x : ℝ) :
    polygammaTuranRatio n x =
      ((-1 : ℝ) ^ (n + 2) * polygamma (n + 1) x) ^ 2 /
        (((-1 : ℝ) ^ (n + 1) * polygamma n x) * ((-1 : ℝ) ^ (n + 3) * polygamma (n + 2) x)) := by
  rw [polygammaTuranRatio_def]
  have h1 : ((-1 : ℝ) ^ (n + 2) * polygamma (n + 1) x) ^ 2 = (polygamma (n + 1) x) ^ 2 := by
    have hev : Even ((n + 2) * 2) := ⟨n + 2, by omega⟩
    rw [mul_pow, ← pow_mul, hev.neg_one_pow, one_mul]
  have h2 : ((-1 : ℝ) ^ (n + 1) * polygamma n x) * ((-1 : ℝ) ^ (n + 3) * polygamma (n + 2) x) =
      polygamma n x * polygamma (n + 2) x := by
    have heven : Even ((n + 1) + (n + 3)) := ⟨n + 2, by omega⟩
    calc
      ((-1 : ℝ) ^ (n + 1) * polygamma n x) * ((-1 : ℝ) ^ (n + 3) * polygamma (n + 2) x)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 3)) * (polygamma n x * polygamma (n + 2) x) := by
          ring
      _ = (-1 : ℝ) ^ ((n + 1) + (n + 3)) * (polygamma n x * polygamma (n + 2) x) := by
          rw [← pow_add]
      _ = polygamma n x * polygamma (n + 2) x := by rw [heven.neg_one_pow, one_mul]
  rw [h1, h2]

private theorem setIntegral_Ioo_zero_one_fold {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    ∫ s in Ioo (0 : ℝ) 1, f s = ∫ s in Ioo (1 / 2 : ℝ) 1, (f s + f (1 - s)) := by
  have hunion : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ ({1 / 2} ∪ Ioo (1 / 2) 1) := by
    ext s; simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hs0, hs1⟩
      rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
      · exact Or.inl ⟨hs0, hlt⟩
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨hgt, hs1⟩)
    · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj1 : Disjoint (Ioo (0 : ℝ) (1 / 2)) ({1 / 2} ∪ Ioo (1 / 2) 1) := by
    rw [Set.disjoint_left]; rintro s hs (rfl | hs')
    · linarith [hs.2]
    · linarith [hs.2, hs'.1]
  have hdisj2 : Disjoint ({1 / 2} : Set ℝ) (Ioo (1 / 2) 1) := by
    rw [Set.disjoint_left]; rintro s rfl hs; linarith [hs.1]
  have hint_left : IntegrableOn f (Ioo (0 : ℝ) (1 / 2)) :=
    hf.mono_set fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
  have hint_mid : IntegrableOn f ({1 / 2} : Set ℝ) :=
    hf.mono_set (singleton_subset_iff.mpr (by norm_num))
  have hint_right : IntegrableOn f (Ioo (1 / 2 : ℝ) 1) :=
    hf.mono_set fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have himg : (fun s : ℝ ↦ 1 - s) '' Ioo (1 / 2 : ℝ) 1 = Ioo 0 (1 / 2) := by
    ext s; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hs0, hs1⟩; exact ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ ↦ 1 - r) (-1) (Ioo (1 / 2) 1) s := fun s _ ↦ by
    refine ((hasDerivAt_id' s).const_sub (1 : ℝ)).hasDerivWithinAt.congr_deriv ?_; ring
  have hinj : InjOn (fun r : ℝ ↦ 1 - r) (Ioo (1 / 2 : ℝ) 1) := fun _ _ _ _ h ↦ by linarith
  have hfold : ∫ s in Ioo (0 : ℝ) (1 / 2), f s = ∫ s in Ioo (1 / 2 : ℝ) 1, f (1 - s) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]; simp
  have hint_refl : IntegrableOn (fun s ↦ f (1 - s)) (Ioo (1 / 2 : ℝ) 1) := by
    rw [← himg] at hint_left
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj f
    simpa using hiff.mp hint_left
  rw [hunion, setIntegral_union hdisj1 (measurableSet_singleton _ |>.union measurableSet_Ioo)
      hint_left (hint_mid.union hint_right),
    setIntegral_union hdisj2 measurableSet_Ioo hint_mid hint_right,
    integral_singleton, Measure.real, measure_singleton, ENNReal.toReal_zero, zero_smul, zero_add,
    hfold, add_comm, ← integral_add hint_right hint_refl]

private theorem integrableOn_turanBetaIntegrand_half (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (turanBetaIntegrand (n + 1) (n + 1) t) (Ioo (1 / 2 : ℝ) 1) :=
  (integrableOn_turanBetaIntegrand (by omega) (by omega) ht).mono_set
    fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩

private theorem turanBetaIntegrand_half_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < ∫ s in Ioo (1 / 2 : ℝ) 1, turanBetaIntegrand (n + 1) (n + 1) t s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      dsimp [turanBetaIntegrand]
      have hs0 : 0 < s := by linarith [hs.1]
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have hp1 := one_sub_exp_neg_mul_pos ht hs0
      have hp2 := one_sub_exp_neg_mul_pos ht h1s
      positivity) (integrableOn_turanBetaIntegrand_half n ht)]
  refine lt_of_lt_of_le (by norm_num) (measure_mono fun s hs ↦ ⟨ne_of_gt ?_, hs⟩)
  dsimp [turanBetaIntegrand]
  have hs0 : 0 < s := by linarith [hs.1]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hp1 := one_sub_exp_neg_mul_pos ht hs0
  have hp2 := one_sub_exp_neg_mul_pos ht h1s
  positivity

private theorem integrableOn_mul_turanBetaIntegrand_half {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun s ↦ ((2 * s - 1) ^ 2 / (s * (1 - s))) * turanBetaIntegrand (n + 1) (n + 1) t s)
      (Ioo (1 / 2 : ℝ) 1) := by
  have hm : Measurable
      (fun s ↦ ((2 * s - 1) ^ 2 / (s * (1 - s))) * turanBetaIntegrand (n + 1) (n + 1) t s) :=
    ((((measurable_const.mul measurable_id).sub measurable_const).pow_const 2).div
      (measurable_id.mul (measurable_const.sub measurable_id))).mul
      (measurable_turanBetaIntegrand (n + 1) (n + 1) t)
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable (((1 + t) / t) ^ 2) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun s (hs : s ∈ Ioo (1 / 2 : ℝ) 1) ↦ ?_
  have hs0 : 0 < s := by linarith [hs.1]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hden1 := one_sub_exp_neg_mul_ge_div ht hs0.le hs.2.le
  have hden2 := one_sub_exp_neg_mul_ge_div ht h1s.le (by linarith)
  have hp1 := one_sub_exp_neg_mul_pos ht hs0
  have hp2 := one_sub_exp_neg_mul_pos ht h1s
  have hpos : 0 ≤ ((2 * s - 1) ^ 2 / (s * (1 - s))) *
      turanBetaIntegrand (n + 1) (n + 1) t s := by
    dsimp [turanBetaIntegrand]; positivity
  rw [Real.norm_of_nonneg hpos]
  have hprod_den : (t * s / (1 + t)) * (t * (1 - s) / (1 + t)) ≤
      (1 - exp (-t * s)) * (1 - exp (-t * (1 - s))) :=
    mul_le_mul hden1 hden2 (by positivity) hp1.le
  have hprod_pos : 0 < (t * s / (1 + t)) * (t * (1 - s) / (1 + t)) := by positivity
  have h2s_le : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hs_le : s ^ (n - 1) ≤ 1 := pow_le_one₀ hs0.le hs.2.le
  have h1s_le : (1 - s) ^ (n - 1) ≤ 1 := pow_le_one₀ h1s.le (by linarith)
  calc
    ((2 * s - 1) ^ 2 / (s * (1 - s))) * turanBetaIntegrand (n + 1) (n + 1) t s
      ≤ ((2 * s - 1) ^ 2 / (s * (1 - s))) *
          (s ^ (n + 1) * (1 - s) ^ (n + 1) / ((t * s / (1 + t)) * (t * (1 - s) / (1 + t)))) := by
        dsimp [turanBetaIntegrand]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hprod_pos hprod_den) (by positivity)
    _ = ((1 + t) / t) ^ 2 * ((2 * s - 1) ^ 2 * s ^ (n - 1) * (1 - s) ^ (n - 1)) := by
        have hn' : n + 1 = (n - 1) + 2 := by omega
        nth_rw 1 [hn', hn']; rw [pow_add, pow_add]; field_simp [ht.ne', hs0.ne', h1s.ne']
    _ ≤ ((1 + t) / t) ^ 2 * (1 * 1 * 1) := by gcongr
    _ = ((1 + t) / t) ^ 2 := by ring

private theorem turanKernel_ratio_formula {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    turanConvKernel n (n + 2) t / turanConvKernel (n + 1) (n + 1) t =
      1 + (1 / 2) *
        ((∫ s in Ioo (1 / 2 : ℝ) 1,
            ((2 * s - 1) ^ 2 / (s * (1 - s))) * turanBetaIntegrand (n + 1) (n + 1) t s) /
          (∫ s in Ioo (1 / 2 : ℝ) 1, turanBetaIntegrand (n + 1) (n + 1) t s)) := by
  let W : ℝ → ℝ := turanBetaIntegrand (n + 1) (n + 1) t
  let g : ℝ → ℝ := fun s ↦ (2 * s - 1) ^ 2 / (s * (1 - s))
  have hW_int : IntegrableOn W (Ioo (0 : ℝ) 1) :=
    integrableOn_turanBetaIntegrand (by omega) (by omega) ht
  have hW_symm (s : ℝ) : W (1 - s) = W s := by
    dsimp [W, turanBetaIntegrand]; have h1 : 1 - (1 - s) = s := by ring
    rw [h1]; ring
  have hnum_eq : ∫ s in Ioo (0 : ℝ) 1, W s = 2 * ∫ s in Ioo (1 / 2 : ℝ) 1, W s := by
    rw [setIntegral_Ioo_zero_one_fold hW_int]
    simp_rw [hW_symm, ← two_mul]
    exact integral_const_mul 2 W
  have hden_int : IntegrableOn (turanBetaIntegrand n (n + 2) t) (Ioo (0 : ℝ) 1) :=
    integrableOn_turanBetaIntegrand hn (by omega) ht
  have hW_half : IntegrableOn W (Ioo (1 / 2 : ℝ) 1) := integrableOn_turanBetaIntegrand_half n ht
  have hgW_half : IntegrableOn (fun s ↦ g s * W s) (Ioo (1 / 2 : ℝ) 1) :=
    integrableOn_mul_turanBetaIntegrand_half hn ht
  have hden_eq : ∫ s in Ioo (0 : ℝ) 1, turanBetaIntegrand n (n + 2) t s =
      (2 * ∫ s in Ioo (1 / 2 : ℝ) 1, W s) + (∫ s in Ioo (1 / 2 : ℝ) 1, g s * W s) := by
    rw [setIntegral_Ioo_zero_one_fold hden_int]
    have hpt : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
        turanBetaIntegrand n (n + 2) t s + turanBetaIntegrand n (n + 2) t (1 - s) =
          2 * W s + g s * W s := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      dsimp [W, g, turanBetaIntegrand]
      have h1 : 1 - (1 - s) = s := by ring
      rw [h1]
      have hpow1 : s ^ (n + 1) * (1 - s) ^ (n + 1) = s ^ n * (1 - s) ^ n * (s * (1 - s)) := by
        rw [pow_succ, pow_succ]; ring
      have hpow2 : s ^ n * (1 - s) ^ (n + 2) = s ^ n * (1 - s) ^ n * (1 - s) ^ 2 := by
        rw [pow_add]; ring
      have hpow3 : (1 - s) ^ n * s ^ (n + 2) = s ^ n * (1 - s) ^ n * s ^ 2 := by
        rw [pow_add]; ring
      rw [hpow1, hpow2, hpow3]; field_simp [hs0.ne', h1s.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_add (hW_half.const_mul 2) hgW_half, integral_const_mul]
  have hnum' : ∫ s in Ioo (0 : ℝ) 1, turanBetaIntegrand (n + 1) (n + 1) t s =
      2 * ∫ s in Ioo (1 / 2 : ℝ) 1, turanBetaIntegrand (n + 1) (n + 1) t s := hnum_eq
  have hden' : ∫ s in Ioo (0 : ℝ) 1, turanBetaIntegrand n (n + 2) t s =
      (2 * ∫ s in Ioo (1 / 2 : ℝ) 1, turanBetaIntegrand (n + 1) (n + 1) t s) +
        (∫ s in Ioo (1 / 2 : ℝ) 1,
          ((2 * s - 1) ^ 2 / (s * (1 - s))) * turanBetaIntegrand (n + 1) (n + 1) t s) := hden_eq
  have hexp_eq : n + (n + 2) + 1 = (n + 1) + (n + 1) + 1 := by omega
  have htpow : t ^ ((n + 1) + (n + 1) + 1) ≠ 0 := pow_ne_zero _ ht.ne'
  have hI1_ne : (∫ s in Ioo (1 / 2 : ℝ) 1, turanBetaIntegrand (n + 1) (n + 1) t s) ≠ 0 :=
    (turanBetaIntegrand_half_pos n ht).ne'
  dsimp [turanConvKernel]
  rw [hexp_eq, hnum', hden']
  have hdiv (u a b : ℝ) (hu : u ≠ 0) (ha : a ≠ 0) :
      (u * (2 * a + b)) / (u * (2 * a)) = 1 + (1 / 2) * (b / a) := by
    field_simp [hu, ha]
  exact hdiv _ _ (∫ s in Ioo (1 / 2 : ℝ) 1,
    ((2 * s - 1) ^ 2 / (s * (1 - s))) * turanBetaIntegrand (n + 1) (n + 1) t s) htpow hI1_ne

private theorem strictAntiOn_turanKernel_den_div_num {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun t ↦ turanConvKernel n (n + 2) t / turanConvKernel (n + 1) (n + 1) t)
      (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  dsimp only
  rw [turanKernel_ratio_formula hn ht₁, turanKernel_ratio_formula hn ht₂]
  refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (by norm_num : (0 : ℝ) < 1 / 2)) 1
  let W₁ : ℝ → ℝ := turanBetaIntegrand (n + 1) (n + 1) t₁
  let W₂ : ℝ → ℝ := turanBetaIntegrand (n + 1) (n + 1) t₂
  let g : ℝ → ℝ := fun s ↦ (2 * s - 1) ^ 2 / (s * (1 - s))
  rw [div_lt_div_iff₀ (turanBetaIntegrand_half_pos n ht₂) (turanBetaIntegrand_half_pos n ht₁),
    ← sub_pos]
  let S : Set ℝ := Ioo (1 / 2 : ℝ) 1
  have hp₁ : IntegrableOn (fun p : ℝ × ℝ ↦ (g p.1 * W₁ p.1) * W₂ p.2)
      (S ×ˢ S) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrableOn_mul_turanBetaIntegrand_half hn ht₁).mul_prod
      (integrableOn_turanBetaIntegrand_half n ht₂)
  have hp₂ : IntegrableOn (fun p : ℝ × ℝ ↦ W₁ p.1 * (g p.2 * W₂ p.2))
      (S ×ˢ S) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrableOn_turanBetaIntegrand_half n ht₁).mul_prod
      (integrableOn_mul_turanBetaIntegrand_half hn ht₂)
  have hprod₁ : (∫ s in S, g s * W₁ s) * (∫ u in S, W₂ u) =
      ∫ p in S ×ˢ S, (g p.1 * W₁ p.1) * W₂ p.2 ∂(volume.prod volume) :=
    (setIntegral_prod_mul (fun s ↦ g s * W₁ s) W₂ S S).symm
  have hprod₂ : (∫ s in S, g s * W₂ s) * (∫ u in S, W₁ u) =
      ∫ p in S ×ˢ S, W₁ p.1 * (g p.2 * W₂ p.2) ∂(volume.prod volume) := by
    rw [mul_comm, ← setIntegral_prod_mul W₁ (fun u ↦ g u * W₂ u) S S]
  rw [hprod₁, hprod₂, ← integral_sub hp₁ hp₂]
  refine chebyshev_double_integral_pos measurableSet_Ioo (by norm_num) (hp₁.sub hp₂)
    (fun s _ ↦ by simp; ring) ?_
  rintro ⟨s, u⟩ ⟨⟨hs, hu⟩, hus⟩
  dsimp only at hs hu hus
  have hs0 : 0 < s := by linarith [hs.1]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hu0 : 0 < u := by linarith [hu.1]
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hg_lt : g u < g s := by
    have hid (r : ℝ) (hr0 : 0 < r) (h1r : 0 < 1 - r) : g r = 1 / (r * (1 - r)) - 4 := by
      dsimp [g]; field_simp [hr0.ne', h1r.ne']; ring
    rw [hid u hu0 h1u, hid s hs0 h1s]
    have hden_lt : s * (1 - s) < u * (1 - u) := by nlinarith [hu.1, hus]
    linarith [one_div_lt_one_div_of_lt (mul_pos hs0 h1s) hden_lt]
  have hW_lt : W₁ u * W₂ s < W₁ s * W₂ u := by
    dsimp [W₁, W₂, turanBetaIntegrand]
    have hd1 := mul_pos (one_sub_exp_neg_mul_pos ht₁ hu0) (one_sub_exp_neg_mul_pos ht₁ h1u)
    have hd2 := mul_pos (one_sub_exp_neg_mul_pos ht₂ hs0) (one_sub_exp_neg_mul_pos ht₂ h1s)
    have hd3 := mul_pos (one_sub_exp_neg_mul_pos ht₁ hs0) (one_sub_exp_neg_mul_pos ht₁ h1s)
    have hd4 := mul_pos (one_sub_exp_neg_mul_pos ht₂ hu0) (one_sub_exp_neg_mul_pos ht₂ h1u)
    rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hd1 hd2) (mul_pos hd3 hd4)]
    have hnum_eq : u ^ (n + 1) * (1 - u) ^ (n + 1) * (s ^ (n + 1) * (1 - s) ^ (n + 1)) =
        s ^ (n + 1) * (1 - s) ^ (n + 1) * (u ^ (n + 1) * (1 - u) ^ (n + 1)) := by ring
    rw [hnum_eq]
    have hnum_pos :
        0 < s ^ (n + 1) * (1 - s) ^ (n + 1) * (u ^ (n + 1) * (1 - u) ^ (n + 1)) := by
      positivity
    refine mul_lt_mul_of_pos_left ?_ hnum_pos
    have hsub := log_submodular_one_sub_exp hu.1 hus hs.2 ht₁ ht₁₂
    have hL : (1 - exp (-t₁ * s)) * (1 - exp (-t₁ * (1 - s))) *
          ((1 - exp (-t₂ * u)) * (1 - exp (-t₂ * (1 - u)))) =
        (1 - exp (-t₁ * s)) * (1 - exp (-t₁ * (1 - s))) *
          (1 - exp (-t₂ * u)) * (1 - exp (-t₂ * (1 - u))) := by ring
    have hR : (1 - exp (-t₂ * s)) * (1 - exp (-t₂ * (1 - s))) *
          ((1 - exp (-t₁ * u)) * (1 - exp (-t₁ * (1 - u)))) =
        (1 - exp (-t₁ * u)) * (1 - exp (-t₁ * (1 - u))) *
          (1 - exp (-t₂ * s)) * (1 - exp (-t₂ * (1 - s))) := by ring
    linarith
  have hval : ((g s * W₁ s) * W₂ u - W₁ s * (g u * W₂ u)) +
      ((g u * W₁ u) * W₂ s - W₁ u * (g s * W₂ s)) =
      (g s - g u) * (W₁ s * W₂ u - W₁ u * W₂ s) := by ring
  rw [Prod.swap_prod_mk, hval]
  exact mul_pos (sub_pos.mpr hg_lt) (sub_pos.mpr hW_lt)

/-- **Strict anti-monotonicity of the polygamma Turán ratio**: for every `n ≥ 1`,
`x ↦ (ψ^{(n + 1)}(x))^2 / (ψ^{(n)}(x) ψ^{(n + 2)}(x))` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_polygammaTuranRatio {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (polygammaTuranRatio n) (Set.Ioi 0) := by
  let A : ℝ → ℝ := turanConvKernel (n + 1) (n + 1)
  let B : ℝ → ℝ := turanConvKernel n (n + 2)
  have hA_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < A t := fun _ ht ↦
    turanConvKernel_pos (by omega) (by omega) ht
  have hB_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < B t := fun _ ht ↦
    turanConvKernel_pos hn (by omega) ht
  have hmono : StrictMonoOn (fun t ↦ A t / B t) (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hanti := strictAntiOn_turanKernel_den_div_num hn ht₁ ht₂ ht₁₂
    have hinv := (inv_lt_inv₀ (div_pos (hB_pos t₁ ht₁) (hA_pos t₁ ht₁))
      (div_pos (hB_pos t₂ ht₂) (hA_pos t₂ ht₂))).mpr hanti
    simpa only [inv_div] using hinv
  have hlap := strictAntiOn_laplace_ratio_of_strictMonoOn hB_pos hmono
    (fun _ hx ↦ (polygamma_prod_eq_laplace_turanConvKernel (a := n + 1) (b := n + 1)
      (by omega) (by omega) hx).1)
    (fun _ hx ↦ (polygamma_prod_eq_laplace_turanConvKernel (a := n) (b := n + 2)
      hn (by omega) hx).1)
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have h1 := (polygamma_prod_eq_laplace_turanConvKernel (a := n + 1) (b := n + 1)
    (by omega) (by omega) hx₁).2
  have h2 := (polygamma_prod_eq_laplace_turanConvKernel (a := n) (b := n + 2)
    hn (by omega) hx₁).2
  have h3 := (polygamma_prod_eq_laplace_turanConvKernel (a := n + 1) (b := n + 1)
    (by omega) (by omega) hx₂).2
  have h4 := (polygamma_prod_eq_laplace_turanConvKernel (a := n) (b := n + 2)
    hn (by omega) hx₂).2
  have hlt := hlap hx₁ hx₂ hx₁₂
  dsimp only at hlt
  rw [← h1, ← h2, ← h3, ← h4, ← sq, ← sq] at hlt
  rwa [polygammaTuranRatio_eq_abs_ratio, polygammaTuranRatio_eq_abs_ratio]

/-! ### 6. Endpoint limits and exact range of `polygammaTuranRatio` -/

/-- **Limit of the polygamma Turán ratio as `x → 0⁺`** (`n ≥ 1`):
`lim_{x → 0⁺} R_n(x) = (n + 1) / (n + 2)`. -/
theorem tendsto_polygammaTuranRatio_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (polygammaTuranRatio n) (𝓝[>] 0) (𝓝 (((n : ℝ) + 1) / ((n : ℝ) + 2))) := by
  have heq : polygammaTuranRatio n =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ (x ^ (n + 2) * polygamma (n + 1) x) ^ 2 /
        ((x ^ (n + 1) * polygamma n x) * (x ^ (n + 3) * polygamma (n + 2) x)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [polygammaTuranRatio_def]
    have hxne : x ≠ 0 := hx.ne'
    have hpow : (x ^ (n + 2)) ^ 2 = x ^ (n + 1) * x ^ (n + 3) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc
      (polygamma (n + 1) x) ^ 2 / (polygamma n x * polygamma (n + 2) x)
        = ((x ^ (n + 2)) ^ 2 * (polygamma (n + 1) x) ^ 2) /
            ((x ^ (n + 1) * x ^ (n + 3)) * (polygamma n x * polygamma (n + 2) x)) := by
          nth_rw 1 [hpow]; field_simp [hxne]
      _ = (x ^ (n + 2) * polygamma (n + 1) x) ^ 2 /
            ((x ^ (n + 1) * polygamma n x) * (x ^ (n + 3) * polygamma (n + 2) x)) := by
          rw [mul_pow]; ring
  rw [tendsto_congr' heq]
  have h0 := tendsto_pow_mul_polygamma_nhdsGT_zero hn
  have h1 := tendsto_pow_mul_polygamma_nhdsGT_zero (by omega : 1 ≤ n + 1)
  have h2 := tendsto_pow_mul_polygamma_nhdsGT_zero (by omega : 1 ≤ n + 2)
  have hden_ne : ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) *
      ((-1 : ℝ) ^ (n + 3) * ((n + 2).factorial : ℝ)) ≠ 0 := by positivity
  convert (h1.pow 2).div (h0.mul h2) hden_ne using 1
  have hnum_sq : ((-1 : ℝ) ^ (n + 2) * ((n + 1).factorial : ℝ)) ^ 2 =
      ((n + 1).factorial : ℝ) ^ 2 := by
    have hev : Even ((n + 2) * 2) := ⟨n + 2, by omega⟩
    rw [mul_pow, ← pow_mul, hev.neg_one_pow, one_mul]
  have hden_sign : ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) *
      ((-1 : ℝ) ^ (n + 3) * ((n + 2).factorial : ℝ)) =
      (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by
    have heven : Even ((n + 1) + (n + 3)) := ⟨n + 2, by omega⟩
    calc
      ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) * ((-1 : ℝ) ^ (n + 3) * ((n + 2).factorial : ℝ))
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 3)) *
            ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ ((n + 1) + (n + 3)) * ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) := by
          rw [← pow_add]
      _ = (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by rw [heven.neg_one_pow, one_mul]
  rw [hnum_sq, hden_sign]
  have hf1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [hf2, hf1]
  have hn_pos : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_pos : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn_pos, hn1_pos, hn2_pos]

/-- **Limit of the polygamma Turán ratio as `x → +∞`** (`n ≥ 1`):
`lim_{x → +∞} R_n(x) = n / (n + 1)`. -/
theorem tendsto_polygammaTuranRatio_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (polygammaTuranRatio n) atTop (𝓝 ((n : ℝ) / ((n : ℝ) + 1))) := by
  have heq : polygammaTuranRatio n =ᶠ[atTop]
      fun x : ℝ ↦ (x ^ (n + 1) * polygamma (n + 1) x) ^ 2 /
        ((x ^ n * polygamma n x) * (x ^ (n + 2) * polygamma (n + 2) x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [polygammaTuranRatio_def]
    have hxne : x ≠ 0 := hx.ne'
    have hpow : (x ^ (n + 1)) ^ 2 = x ^ n * x ^ (n + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc
      (polygamma (n + 1) x) ^ 2 / (polygamma n x * polygamma (n + 2) x)
        = ((x ^ (n + 1)) ^ 2 * (polygamma (n + 1) x) ^ 2) /
            ((x ^ n * x ^ (n + 2)) * (polygamma n x * polygamma (n + 2) x)) := by
          nth_rw 1 [hpow]; field_simp [hxne]
      _ = (x ^ (n + 1) * polygamma (n + 1) x) ^ 2 /
            ((x ^ n * polygamma n x) * (x ^ (n + 2) * polygamma (n + 2) x)) := by
          rw [mul_pow]; ring
  rw [tendsto_congr' heq]
  have h0 := tendsto_pow_mul_polygamma_atTop hn
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) * polygamma (n + 1) x) atTop
      (𝓝 ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ))) := by
    simpa only [Nat.add_sub_cancel] using tendsto_pow_mul_polygamma_atTop (by omega : 1 ≤ n + 1)
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (n + 2) * polygamma (n + 2) x) atTop
      (𝓝 ((-1 : ℝ) ^ (n + 3) * ((n + 1).factorial : ℝ))) := by
    have h := tendsto_pow_mul_polygamma_atTop (by omega : 1 ≤ n + 2)
    simpa only [show n + 2 + 1 = n + 3 by omega, show n + 2 - 1 = n + 1 by omega] using h
  have hden_ne : ((-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ)) *
      ((-1 : ℝ) ^ (n + 3) * ((n + 1).factorial : ℝ)) ≠ 0 := by positivity
  convert (h1.pow 2).div (h0.mul h2) hden_ne using 1
  have hnum_sq : ((-1 : ℝ) ^ (n + 2) * (n.factorial : ℝ)) ^ 2 = (n.factorial : ℝ) ^ 2 := by
    have hev : Even ((n + 2) * 2) := ⟨n + 2, by omega⟩
    rw [mul_pow, ← pow_mul, hev.neg_one_pow, one_mul]
  have hden_sign : ((-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ)) *
      ((-1 : ℝ) ^ (n + 3) * ((n + 1).factorial : ℝ)) =
      ((n - 1).factorial : ℝ) * ((n + 1).factorial : ℝ) := by
    have heven : Even ((n + 1) + (n + 3)) := ⟨n + 2, by omega⟩
    calc
      ((-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n + 3) * ((n + 1).factorial : ℝ))
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 3)) *
            (((n - 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ ((n + 1) + (n + 3)) *
            (((n - 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) := by rw [← pow_add]
      _ = ((n - 1).factorial : ℝ) * ((n + 1).factorial : ℝ) := by rw [heven.neg_one_pow, one_mul]
  rw [hnum_sq, hden_sign]
  have hf0 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp [Nat.factorial_succ]
  have hf1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hf1, hf0]
  have hm1_pos : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  have hn1_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1_pos, hn_pos, hn1_pos]

private theorem strictAntiOn_image_Ioi_eq_Ioo {f : ℝ → ℝ} {L U : ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0)) (hanti : StrictAntiOn f (Set.Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 U)) (htop : Tendsto f atTop (𝓝 L)) :
    f '' Set.Ioi 0 = Set.Ioo L U := by
  ext w
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hxy⟩ := exists_gt x
      have hy : 0 < y := hx.trans hxy
      have hle : L ≤ f y := by
        refine le_of_tendsto htop ?_
        filter_upwards [eventually_ge_atTop y] with z hz
        rcases eq_or_lt_of_le hz with rfl | hlt
        · exact le_rfl
        · exact (hanti hy (hy.trans hlt) hlt).le
      exact hle.trans_lt (hanti hx hy hxy)
    · obtain ⟨y, hy0, hyx⟩ := exists_between hx
      have hge : f y ≤ U := by
        refine ge_of_tendsto h0 ?_
        filter_upwards [Ioo_mem_nhdsGT hy0] with z hz; exact (hanti hz.1 hy0 hz.2).le
      exact (hanti hy0 hx hyx).trans_le hge
  · rintro ⟨hwL, hwU⟩
    obtain ⟨b, hb0, hfb⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (htop.eventually (Iio_mem_nhds hwL))).exists
    obtain ⟨a, hfa, ha0⟩ :=
      ((h0.eventually (Ioi_mem_nhds hwU)).and self_mem_nhdsWithin).exists
    have hab : a < b := by
      by_contra hba
      rcases eq_or_lt_of_le (not_lt.mp hba) with rfl | hlt
      · linarith
      · exact absurd (hanti hb0 ha0 hlt) (not_lt.mpr (hfb.trans hfa).le)
    have hsub : Icc a b ⊆ Ioi 0 := fun z hz ↦ ha0.trans_le hz.1
    have hw_mem : w ∈ f '' Ioo a b := by
      rw [(hcont.mono hsub).image_Ioo_of_strictAntiOn hab.le (hanti.mono hsub)]
      exact ⟨hfb, hfa⟩
    rcases hw_mem with ⟨x, hx, rfl⟩
    exact ⟨x, ha0.trans hx.1, rfl⟩

/-- **Exact range of the polygamma Turán ratio on `(0, ∞)`** (`n ≥ 1`):
`R_n '' (0, ∞) = (n / (n + 1), (n + 1) / (n + 2))`. -/
theorem range_polygammaTuranRatio_Ioi {n : ℕ} (hn : 1 ≤ n) :
    polygammaTuranRatio n '' Set.Ioi 0 =
      Set.Ioo ((n : ℝ) / ((n : ℝ) + 1)) (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
  refine strictAntiOn_image_Ioi_eq_Ioo ?_ (strictAntiOn_polygammaTuranRatio hn)
    (tendsto_polygammaTuranRatio_nhdsGT_zero hn) (tendsto_polygammaTuranRatio_atTop hn)
  have hc0 := (contDiffOn_polygamma_Ioi n).continuousOn
  have hc1 := (contDiffOn_polygamma_Ioi (n + 1)).continuousOn
  have hc2 := (contDiffOn_polygamma_Ioi (n + 2)).continuousOn
  refine (hc1.pow 2).div (hc0.mul hc2) fun x (hx : 0 < x) ↦ ?_
  have hp0 : (-1 : ℝ) ^ (n + 1) * polygamma n x ≠ 0 :=
    (neg_one_pow_mul_polygamma_pos hn hx).ne'
  have hp2 : (-1 : ℝ) ^ (n + 3) * polygamma (n + 2) x ≠ 0 :=
    (neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ n + 2) hx).ne'
  exact mul_ne_zero (right_ne_zero_of_mul hp0) (right_ne_zero_of_mul hp2)

/-! ### 7. Boundary ratio `ψ^{(2)}(x) / (ψ^{(1)}(x))^2` (`n = 0`) -/

private def trigammaSqDivTetragammaKernel (t : ℝ) : ℝ := t ^ 2 / (1 - exp (-t))

private theorem strictMonoOn_turanKernel_zero_ratio :
    StrictMonoOn (fun t ↦ turanConvKernel 1 1 t / trigammaSqDivTetragammaKernel t) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  let q : ℝ → ℝ → ℝ := fun t s ↦
    t * s * (1 - s) * (1 - exp (-t)) / ((1 - exp (-t * s)) * (1 - exp (-t * (1 - s))))
  have hrepr {t : ℝ} (ht : 0 < t) :
      turanConvKernel 1 1 t / trigammaSqDivTetragammaKernel t =
        ∫ s in Ioo (0 : ℝ) 1, q t s := by
    dsimp [turanConvKernel, trigammaSqDivTetragammaKernel, turanBetaIntegrand, q]
    have hmul : (t ^ 3 * ∫ s in Ioo (0 : ℝ) 1,
          s ^ 1 * (1 - s) ^ 1 / ((1 - exp (-t * s)) * (1 - exp (-t * (1 - s))))) /
        (t ^ 2 / (1 - exp (-t))) =
        (t * (1 - exp (-t))) * ∫ s in Ioo (0 : ℝ) 1,
          s * (1 - s) / ((1 - exp (-t * s)) * (1 - exp (-t * (1 - s)))) := by
      simp only [pow_one]; field_simp [ht.ne', (one_sub_exp_neg_pos ht).ne']
    rw [hmul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_; ring
  dsimp only
  rw [hrepr ht₁, hrepr ht₂]
  have hq_int {t : ℝ} (ht : 0 < t) : IntegrableOn (q t) (Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun s ↦ (t * (1 - exp (-t))) * turanBetaIntegrand 1 1 t s)
        (Ioo (0 : ℝ) 1) :=
      (integrableOn_turanBetaIntegrand le_rfl le_rfl ht).const_mul (t * (1 - exp (-t)))
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    dsimp [q, turanBetaIntegrand]; simp only [pow_one]; ring
  have hq_lt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : q t₁ s < q t₂ s := by
    have hs0 : 0 < s := hs.1
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    let L : ℝ → ℝ := fun t ↦
      log t + log (1 - exp (-t)) - log (1 - exp (-t * s)) - log (1 - exp (-t * (1 - s)))
    have hL_deriv (t : ℝ) (ht : 0 < t) :
        HasDerivAt L ((1 / t) *
          (1 + bernoulliKernel t - bernoulliKernel (t * s) - bernoulliKernel (t * (1 - s)))) t := by
      have hd1 : HasDerivAt log t⁻¹ t := Real.hasDerivAt_log ht.ne'
      have hd2 : HasDerivAt (fun r ↦ log (1 - exp (-r))) ((1 / t) * bernoulliKernel t) t := by
        simpa using hasDerivAt_log_one_sub_exp_neg_mul zero_lt_one ht
      have hd3 := hasDerivAt_log_one_sub_exp_neg_mul hs0 ht
      have hd4 := hasDerivAt_log_one_sub_exp_neg_mul h1s ht
      refine (((hd1.add hd2).sub hd3).sub hd4).congr_deriv ?_; ring
    have hL_mono : StrictMonoOn L (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Ioi] at ht; rw [(hL_deriv t ht).deriv]
      have hsup := bernoulliKernel_superadd (mul_pos ht hs0) (mul_pos ht h1s)
      have hsum : t * s + t * (1 - s) = t := by ring
      rw [hsum] at hsup
      exact mul_pos (one_div_pos.mpr ht) (by linarith)
    have hexp := exp_lt_exp.mpr (hL_mono ht₁ (ht₁.trans ht₁₂) ht₁₂)
    have heval (t : ℝ) (ht : 0 < t) :
        exp (L t) = t * (1 - exp (-t)) / ((1 - exp (-t * s)) * (1 - exp (-t * (1 - s)))) := by
      dsimp [L]
      rw [sub_sub, exp_sub, exp_add, exp_add,
        exp_log ht, exp_log (one_sub_exp_neg_pos ht),
        exp_log (one_sub_exp_neg_mul_pos ht hs0),
        exp_log (one_sub_exp_neg_mul_pos ht h1s)]
    rw [heval t₁ ht₁, heval t₂ ht₂] at hexp
    have h1 : q t₁ s = (s * (1 - s)) *
        (t₁ * (1 - exp (-t₁)) / ((1 - exp (-t₁ * s)) * (1 - exp (-t₁ * (1 - s))))) := by
      dsimp [q]; ring
    have h2 : q t₂ s = (s * (1 - s)) *
        (t₂ * (1 - exp (-t₂)) / ((1 - exp (-t₂ * s)) * (1 - exp (-t₂ * (1 - s))))) := by
      dsimp [q]; ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hexp (mul_pos hs0 h1s)
  rw [← sub_pos, ← integral_sub (hq_int ht₂) (hq_int ht₁),
    setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ sub_nonneg.mpr (hq_lt hs).le)
      ((hq_int ht₂).sub (hq_int ht₁))]
  exact lt_of_lt_of_le (by simp)
    (measure_mono fun s hs ↦ ⟨ne_of_gt (sub_pos.mpr (hq_lt hs)), hs⟩)

/-- **Strict anti-monotonicity of `ψ^{(2)}(x) / (ψ^{(1)}(x))^2`**: the ratio
`x ↦ ψ^{(2)}(x) / (ψ^{(1)}(x))^2` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_polygamma_two_div_polygamma_one_sq :
    StrictAntiOn (fun x : ℝ ↦ polygamma 2 x / (polygamma 1 x) ^ 2) (Set.Ioi 0) := by
  let A : ℝ → ℝ := turanConvKernel 1 1
  let B : ℝ → ℝ := trigammaSqDivTetragammaKernel
  have hB_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < B t := fun t ht ↦ by
    dsimp [B, trigammaSqDivTetragammaKernel]
    exact div_pos (sq_pos_of_pos ht) (one_sub_exp_neg_pos ht)
  have hB_int : ∀ x ∈ Ioi (0 : ℝ), IntegrableOn (fun t ↦ B t * exp (-x * t)) (Ioi 0) :=
    fun _ hx ↦ (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (by omega : 1 ≤ 2) hx).congr_fun
      (fun t _ ↦ by dsimp [B, trigammaSqDivTetragammaKernel]; ring) measurableSet_Ioi
  have hlap := strictAntiOn_laplace_ratio_of_strictMonoOn hB_pos
    strictMonoOn_turanKernel_zero_ratio
    (fun _ hx ↦ (polygamma_prod_eq_laplace_turanConvKernel le_rfl le_rfl hx).1) hB_int
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hp1_pos {x : ℝ} (hx : 0 < x) : 0 < polygamma 1 x := by
    simpa using neg_one_pow_mul_polygamma_pos le_rfl hx
  have hp2_neg {x : ℝ} (hx : 0 < x) : polygamma 2 x < 0 := by
    have h := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx; norm_num at h; linarith
  have hA_eq {x : ℝ} (hx : 0 < x) : (polygamma 1 x) ^ 2 = ∫ t in Ioi 0, A t * exp (-x * t) := by
    have h := (polygamma_prod_eq_laplace_turanConvKernel le_rfl le_rfl hx).2
    norm_num at h; rw [sq]; dsimp [A]; simpa only [neg_mul] using h
  have hB_eq {x : ℝ} (hx : 0 < x) : -polygamma 2 x = ∫ t in Ioi 0, B t * exp (-x * t) := by
    have h := neg_one_pow_mul_polygamma_eq_integral (by omega : 1 ≤ 2) hx
    norm_num at h; rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp [B, trigammaSqDivTetragammaKernel]; field_simp [ht.ne', (one_sub_exp_neg_pos ht).ne']
  have hlt := hlap hx₁ hx₂ hx₁₂
  dsimp only at hlt ⊢
  rw [← hA_eq hx₁, ← hB_eq hx₁, ← hA_eq hx₂, ← hB_eq hx₂] at hlt
  have hpos₁ : 0 < (polygamma 1 x₁) ^ 2 / (-polygamma 2 x₁) :=
    div_pos (sq_pos_of_pos (hp1_pos hx₁)) (neg_pos.mpr (hp2_neg hx₁))
  have hpos₂ : 0 < (polygamma 1 x₂) ^ 2 / (-polygamma 2 x₂) :=
    div_pos (sq_pos_of_pos (hp1_pos hx₂)) (neg_pos.mpr (hp2_neg hx₂))
  have hinv := (inv_lt_inv₀ hpos₁ hpos₂).mpr hlt
  rw [inv_div, inv_div] at hinv
  have hneg := neg_lt_neg hinv
  have heq (x : ℝ) : -(-polygamma 2 x / (polygamma 1 x) ^ 2) =
      polygamma 2 x / (polygamma 1 x) ^ 2 := by ring
  rwa [heq x₁, heq x₂] at hneg

private theorem tendsto_polygamma_two_div_polygamma_one_sq_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ polygamma 2 x / (polygamma 1 x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun x : ℝ ↦ polygamma 2 x / (polygamma 1 x) ^ 2) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ x * (x ^ 3 * polygamma 2 x) / (x ^ 2 * polygamma 1 x) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); field_simp [hx.ne']
  rw [tendsto_congr' heq]
  have h1 := tendsto_pow_mul_polygamma_nhdsGT_zero (m := 1) le_rfl
  have h2 := tendsto_pow_mul_polygamma_nhdsGT_zero (m := 2) (by omega)
  norm_num at h1 h2
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  convert (hid.mul h2).div (h1.pow 2) (by norm_num) using 1; norm_num

private theorem tendsto_polygamma_two_div_polygamma_one_sq_atTop :
    Tendsto (fun x : ℝ ↦ polygamma 2 x / (polygamma 1 x) ^ 2) atTop (𝓝 (-1)) := by
  have heq : (fun x : ℝ ↦ polygamma 2 x / (polygamma 1 x) ^ 2) =ᶠ[atTop]
      fun x : ℝ ↦ (x ^ 2 * polygamma 2 x) / (x * polygamma 1 x) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
  rw [tendsto_congr' heq]
  have h1 := tendsto_pow_mul_polygamma_atTop (m := 1) le_rfl
  have h2 := tendsto_pow_mul_polygamma_atTop (m := 2) (by omega)
  norm_num at h1 h2; convert h2.div (h1.pow 2) (by norm_num) using 1; norm_num

/-- **Exact range of `ψ^{(2)}(x) / (ψ^{(1)}(x))^2` on `(0, ∞)`**:
`(fun x ↦ ψ^{(2)}(x) / (ψ^{(1)}(x))^2) '' (0, ∞) = (-1, 0)`. -/
theorem range_polygamma_two_div_polygamma_one_sq_Ioi :
    (fun x : ℝ ↦ polygamma 2 x / (polygamma 1 x) ^ 2) '' Set.Ioi 0 = Set.Ioo (-1) 0 := by
  refine strictAntiOn_image_Ioi_eq_Ioo ?_ strictAntiOn_polygamma_two_div_polygamma_one_sq
    tendsto_polygamma_two_div_polygamma_one_sq_nhdsGT_zero
    tendsto_polygamma_two_div_polygamma_one_sq_atTop
  refine (contDiffOn_polygamma_Ioi 2).continuousOn.div
    ((contDiffOn_polygamma_Ioi 1).continuousOn.pow 2) fun x (hx : 0 < x) ↦ ?_
  have h := neg_one_pow_mul_polygamma_pos le_rfl hx; norm_num at h; exact pow_ne_zero 2 h.ne'

/-- **Sharp lower bound `-1 < ψ^{(2)}(x) / (ψ^{(1)}(x))^2` for `x > 0`**. -/
theorem neg_one_lt_polygamma_two_div_polygamma_one_sq {x : ℝ} (hx : 0 < x) :
    -1 < polygamma 2 x / (polygamma 1 x) ^ 2 :=
  ((Set.ext_iff.mp range_polygamma_two_div_polygamma_one_sq_Ioi _).mp ⟨x, hx, rfl⟩).1

/-- **Sharp upper bound `ψ^{(2)}(x) / (ψ^{(1)}(x))^2 < 0` for `x > 0`**. -/
theorem polygamma_two_div_polygamma_one_sq_lt_zero {x : ℝ} (hx : 0 < x) :
    polygamma 2 x / (polygamma 1 x) ^ 2 < 0 :=
  ((Set.ext_iff.mp range_polygamma_two_div_polygamma_one_sq_Ioi _).mp ⟨x, hx, rfl⟩).2
end Real
