module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Polynomial $L^q(\mu)$ Covering Numbers for VC Classes

Distribution-free polynomial $L^q(\mu)$ packing and covering number bounds for indicator function
classes $\mathcal{I}_{\mathcal{C}} = \{\mathbf{1}_C : C \in \mathcal{C}\}$ of measurable
set families $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ having finite Vapnik--Chervonenkis
dimension `HasVCDimLe 𝒞 d` (Pollard / van der Vaart--Wellner polynomial entropy theorem).

## Main declarations

- `ProbabilityTheory.HasVCDimLe.card_le_of_eLpNorm_lt`: polynomial upper bound
  $|\mathcal{G}| \le (35 d^2 + 1)^d \varepsilon^{-2 d q}$ on any finite $\varepsilon$-separated
  subset $\mathcal{G} \subseteq \mathcal{I}_{\mathcal{C}}$ in $L^q(\mu)$ for $1 \le q < \infty$
  and $0 < \varepsilon \le 1$.
- `ProbabilityTheory.HasVCDimLe.exists_finset_eLpNorm_cover`: existence of a finite internal
  $\varepsilon$-cover of $\mathcal{I}_{\mathcal{C}}$ in $L^q(\mu)$ of cardinality at most
  $(35 d^2 + 1)^d \varepsilon^{-2 d q}$.
- `ProbabilityTheory.HasVCDimLe.coveringNumber_image_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.externalCoveringNumber_image_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.packingNumber_image_indicatorClass_le`,
  `ProbabilityTheory.coveringNumber_image_indicatorClass_le_one`,
  `ProbabilityTheory.HasVCDimLe.coveringNumber_lpIndicatorClass_le`,
  `ProbabilityTheory.coveringNumber_lpIndicatorClass_le_one`: `Metric.coveringNumber`,
  `Metric.externalCoveringNumber`, `Metric.packingNumber`, and `MeasureTheory.Lp` specializations.
- `ProbabilityTheory.exists_closedLeftHalfRays_coveringNumber_witness`: non-vacuity and
  polynomial lower-versus-upper witness on `closedLeftHalfRays` under Lebesgue measure
  on $[0, 1]$.

## References

* Luis Alvarez, Cristine Pinto, *A maximal inequality for local empirical processes under weak
  dependence*, arXiv:2307.01328 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace ProbabilityTheory

section PrivateHelpers

private lemma eLpNorm_indicator_sub_indicator_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {C₁ C₂ : Set α} (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤) :
    MeasureTheory.eLpNorm (C₁.indicator (1 : α → ℝ) - C₂.indicator (1 : α → ℝ)) q μ =
      μ (C₁ ∆ C₂) ^ (1 / q.toReal) := by
  rw [MeasureTheory.eLpNorm_indicator_sub_indicator (1 : α → ℝ)
    hC₁.nullMeasurableSet hC₂.nullMeasurableSet]
  change MeasureTheory.eLpNorm ((C₁ ∆ C₂).indicator fun _ : α ↦ (1 : ℝ)) q μ = _
  rw [MeasureTheory.eLpNorm_indicator_const (hC₁.symmDiff hC₂).nullMeasurableSet hq0 hq_top,
    eNorm_one, one_mul]

private lemma set_indicator_eq_indicator_eq_compl_symmDiff {α : Type*} (C₁ C₂ : Set α) :
    {a : α | C₁.indicator (1 : α → ℝ) a = C₂.indicator (1 : α → ℝ) a} = (C₁ ∆ C₂)ᶜ := by
  ext a
  by_cases h1 : a ∈ C₁ <;> by_cases h2 : a ∈ C₂ <;> simp [h1, h2]

private lemma measure_agree_le_exp_of_eLpNorm_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {C₁ C₂ : Set α} (hC₁ : MeasurableSet C₁)
    (hC₂ : MeasurableSet C₂) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {ε : ℝ}
    (hε0 : 0 < ε)
    (hsep : ENNReal.ofReal ε <
      MeasureTheory.eLpNorm (C₁.indicator (1 : α → ℝ) - C₂.indicator (1 : α → ℝ)) q μ) :
    μ {a : α | C₁.indicator (1 : α → ℝ) a = C₂.indicator (1 : α → ℝ) a} ≤
      ENNReal.ofReal (Real.exp (-ε ^ q.toReal)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hp_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [eLpNorm_indicator_sub_indicator_eq μ hC₁ hC₂ hq0 hq_top] at hsep
  have hμ_eq : μ (C₁ ∆ C₂) = ENNReal.ofReal (μ.real (C₁ ∆ C₂)) :=
    (MeasureTheory.ofReal_measureReal (μ := μ) (s := C₁ ∆ C₂)).symm
  rw [hμ_eq, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity)] at hsep
  have hlt_rpow : ε < (μ.real (C₁ ∆ C₂)) ^ (1 / q.toReal) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε0.le).mp hsep
  have hpow : ε ^ q.toReal < μ.real (C₁ ∆ C₂) := by
    have h1 := Real.rpow_lt_rpow hε0.le hlt_rpow hp_pos
    rwa [← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
  rw [set_indicator_eq_indicator_eq_compl_symmDiff]
  have hreal_compl : μ.real (C₁ ∆ C₂)ᶜ ≤ Real.exp (-ε ^ q.toReal) := by
    rw [measureReal_compl (hC₁.symmDiff hC₂), probReal_univ]
    linarith [Real.add_one_le_exp (-ε ^ q.toReal)]
  rw [← MeasureTheory.ofReal_measureReal (μ := μ) (s := (C₁ ∆ C₂)ᶜ)]
  exact ENNReal.ofReal_le_ofReal hreal_compl

private lemma pi_measure_agree_le_exp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {𝒞 : Set (Set α)} (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {ε : ℝ} (hε0 : 0 < ε) (m : ℕ)
    {g₁ g₂ : α → ℝ} (hg₁ : g₁ ∈ indicatorClass 𝒞) (hg₂ : g₂ ∈ indicatorClass 𝒞)
    (hsep : ENNReal.ofReal ε < MeasureTheory.eLpNorm (g₁ - g₂) q μ) :
    (Measure.pi fun _ : Fin m ↦ μ) {x : Fin m → α | ∀ i : Fin m, g₁ (x i) = g₂ (x i)} ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ) * ε ^ q.toReal)) := by
  obtain ⟨C₁, hC₁, rfl⟩ := mem_indicatorClass_iff.mp hg₁
  obtain ⟨C₂, hC₂, rfl⟩ := mem_indicatorClass_iff.mp hg₂
  have hset : {x : Fin m → α | ∀ i : Fin m,
      C₁.indicator (1 : α → ℝ) (x i) = C₂.indicator (1 : α → ℝ) (x i)} =
      Set.univ.pi fun _ : Fin m ↦
        {a : α | C₁.indicator (1 : α → ℝ) a = C₂.indicator (1 : α → ℝ) a} := by
    ext x; simp
  rw [hset, Measure.pi_pi]
  have h1 := measure_agree_le_exp_of_eLpNorm_lt μ (hmeas C₁ hC₁) (hmeas C₂ hC₂) hq1 hq_top
    hε0 hsep
  calc
    (∏ _i : Fin m, μ {a : α | C₁.indicator (1 : α → ℝ) a = C₂.indicator (1 : α → ℝ) a}) ≤
        ∏ _i : Fin m, ENNReal.ofReal (Real.exp (-ε ^ q.toReal)) :=
      Finset.prod_le_prod fun _ _ ↦ h1
    _ = (ENNReal.ofReal (Real.exp (-ε ^ q.toReal))) ^ m := by simp
    _ = ENNReal.ofReal ((Real.exp (-ε ^ q.toReal)) ^ m) :=
      (ENNReal.ofReal_pow (Real.exp_pos _).le m).symm
    _ = ENNReal.ofReal (Real.exp (-(m : ℝ) * ε ^ q.toReal)) := by
      congr 1
      rw [← exp_natCast_mul]
      congr 1
      ring

private lemma card_le_one_of_hasVCDimLe_zero {α : Type*} {𝒞 : Set (Set α)}
    (hvc : HasVCDimLe 𝒞 0) (𝒢 : Finset (α → ℝ)) (h𝒢_sub : (𝒢 : Set (α → ℝ)) ⊆ indicatorClass 𝒞) :
    𝒢.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ ?_
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  obtain ⟨C₁, hC₁, rfl⟩ := mem_indicatorClass_iff.mp (h𝒢_sub hg₁)
  obtain ⟨C₂, hC₂, rfl⟩ := mem_indicatorClass_iff.mp (h𝒢_sub hg₂)
  have hshat : ShattersSet 𝒞 (({a} : Finset α) : Set α) := by
    intro T hT
    rw [Finset.coe_singleton] at hT ⊢
    rcases subset_singleton_iff_eq.mp hT with rfl | rfl
    · by_cases ha1 : a ∈ C₁
      · have ha2 : a ∉ C₂ := fun ha2 ↦ ha (by simp [ha1, ha2])
        refine ⟨C₂, hC₂, eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_⟩
        rw [mem_singleton_iff.mp hx1] at hx2
        exact ha2 hx2
      · refine ⟨C₁, hC₁, eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_⟩
        rw [mem_singleton_iff.mp hx1] at hx2
        exact ha1 hx2
    · by_cases ha1 : a ∈ C₁
      · exact ⟨C₁, hC₁, inter_eq_self_of_subset_left (singleton_subset_iff.mpr ha1)⟩
      · have ha2 : a ∈ C₂ := by
          by_contra ha2
          exact ha (by simp [ha1, ha2])
        exact ⟨C₂, hC₂, inter_eq_self_of_subset_left (singleton_subset_iff.mpr ha2)⟩
  exact hvc {a} (Finset.card_singleton a) hshat

private lemma pow_two_mul_lt_exp_mul {d : ℕ} (hd : 1 ≤ d) {p ε : ℝ} (hε0 : 0 < ε) :
    let m : ℕ := ⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * p)⌉₊ + 1
    ((m : ℝ) + 1) ^ (2 * d) < Real.exp ((m : ℝ) * ε ^ p) := by
  intro m
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε0 p
  have hε2p_pos : 0 < ε ^ (2 * p) := Real.rpow_pos_of_pos hε0 (2 * p)
  have hm_ge_two : 2 ≤ m := by
    have hceil_pos : 1 ≤ ⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * p)⌉₊ :=
      Nat.ceil_pos.mpr (by positivity)
    omega
  have hm_ge_real : (32 * (d : ℝ) ^ 2) / ε ^ (2 * p) ≤ (m : ℝ) := by
    have h1 : (32 * (d : ℝ) ^ 2) / ε ^ (2 * p) ≤ (⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * p)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * p)⌉₊ : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (Nat.le_succ _)
    exact h1.trans h2
  have hm_mul_ge : 32 * (d : ℝ) ^ 2 ≤ (m : ℝ) * ε ^ (2 * p) :=
    (div_le_iff₀ hε2p_pos).mp hm_ge_real
  let y : ℝ := (m : ℝ) * ε ^ p / (2 * (d : ℝ))
  have hy_pos : 0 < y := by positivity
  have hy_sq_div : y ^ 2 / 4 = (m : ℝ) * ((m : ℝ) * (ε ^ p) ^ 2 / (16 * (d : ℝ) ^ 2)) := by
    dsimp only [y]
    ring
  have heps_sq : (ε ^ p) ^ 2 = ε ^ (2 * p) := by
    rw [← Real.rpow_natCast (ε ^ p) 2, ← Real.rpow_mul hε0.le, mul_comm p]
    norm_cast
  have hratio : 2 ≤ (m : ℝ) * (ε ^ p) ^ 2 / (16 * (d : ℝ) ^ 2) := by
    rw [heps_sq, le_div_iff₀ (by positivity)]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
  have hm_step : (m : ℝ) + 1 ≤ y ^ 2 / 4 := by
    calc
      (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      _ = (m : ℝ) * 2 := by ring
      _ ≤ (m : ℝ) * ((m : ℝ) * (ε ^ p) ^ 2 / (16 * (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hratio hm_pos.le
      _ = y ^ 2 / 4 := hy_sq_div.symm
  have hy_lt_exp : y ^ 2 / 4 < Real.exp y := by
    have hexp_half : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
    have hsq : (y / 2 + 1) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp_half 2
    have hsq_eq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
      rw [← exp_natCast_mul]
      congr 1
      ring
    have hstrict : y ^ 2 / 4 < (y / 2 + 1) ^ 2 := by
      have : (y / 2 + 1) ^ 2 = 1 + y + y ^ 2 / 4 := by ring
      linarith
    exact hstrict.trans_le (hsq.trans_eq hsq_eq)
  have hbase : (m : ℝ) + 1 < Real.exp y := hm_step.trans_lt hy_lt_exp
  have hpow : ((m : ℝ) + 1) ^ (2 * d) < (Real.exp y) ^ (2 * d) :=
    pow_lt_pow_left₀ hbase (by positivity) (by omega)
  refine hpow.trans_eq ?_
  rw [← exp_natCast_mul]
  congr 1
  dsimp only [y]
  push_cast
  field_simp [hd_pos.ne']

private lemma add_one_pow_le_poly_bound {d : ℕ} (hd : 1 ≤ d) {p ε : ℝ} (hp : 1 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let m : ℕ := ⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * p)⌉₊ + 1
    ((m : ℝ) + 1) ^ d ≤ ((35 * (d : ℝ) ^ 2 + 1) ^ d) * (1 / ε) ^ (2 * (d : ℝ) * p) := by
  intro m
  have hp_pos : 0 < p := by linarith
  have hε2p_pos : 0 < ε ^ (2 * p) := Real.rpow_pos_of_pos hε0 (2 * p)
  have hε2p_le_one : ε ^ (2 * p) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by positivity)
  have hm_lt : (m : ℝ) < (32 * (d : ℝ) ^ 2) / ε ^ (2 * p) + 2 := by
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ (32 * (d : ℝ) ^ 2) / ε ^ (2 * p) by positivity)
    have hm_eq : (m : ℝ) = (⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * p)⌉₊ : ℝ) + 1 := by
      simp [m]
    linarith
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have h3_le : (3 : ℝ) ≤ (3 * (d : ℝ) ^ 2) / ε ^ (2 * p) := by
    rw [le_div_iff₀ hε2p_pos]
    nlinarith
  have hm1_le : (m : ℝ) + 1 ≤ (35 * (d : ℝ) ^ 2 + 1) / ε ^ (2 * p) := by
    have h1 : (35 * (d : ℝ) ^ 2) / ε ^ (2 * p) ≤ (35 * (d : ℝ) ^ 2 + 1) / ε ^ (2 * p) :=
      div_le_div_of_nonneg_right (by linarith) hε2p_pos.le
    have h2 : (32 * (d : ℝ) ^ 2) / ε ^ (2 * p) + 3 ≤ (35 * (d : ℝ) ^ 2) / ε ^ (2 * p) := by
      have : (32 * (d : ℝ) ^ 2) / ε ^ (2 * p) + (3 * (d : ℝ) ^ 2) / ε ^ (2 * p) =
          (35 * (d : ℝ) ^ 2) / ε ^ (2 * p) := by ring
      linarith
    linarith
  have hpow : ((m : ℝ) + 1) ^ d ≤ ((35 * (d : ℝ) ^ 2 + 1) / ε ^ (2 * p)) ^ d :=
    pow_le_pow_left₀ (by positivity) hm1_le d
  refine hpow.trans_eq ?_
  rw [div_pow, div_eq_mul_inv]
  congr 1
  rw [← inv_pow, ← one_div, ← Real.rpow_natCast (1 / ε ^ (2 * p)) d,
    show 1 / ε ^ (2 * p) = (1 / ε) ^ (2 * p) by
      rw [one_div, one_div, Real.inv_rpow hε0.le],
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma eLpNorm_sub_le_one_of_mem_indicatorClass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {q : ℝ≥0∞}
    {f g : α → ℝ} (hf : f ∈ indicatorClass 𝒞) (hg : g ∈ indicatorClass 𝒞) :
    MeasureTheory.eLpNorm (f - g) q μ ≤ 1 := by
  have haes : AEStronglyMeasurable (f - g) μ :=
    ((measurable_of_mem_indicatorClass hmeas hf).sub
      (measurable_of_mem_indicatorClass hmeas hg)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ‖(f - g) x‖ ≤ (1 : ℝ) := Filter.Eventually.of_forall fun x ↦ by
    obtain ⟨hf0, hf1⟩ := mem_Icc_of_mem_indicatorClass hf x
    obtain ⟨hg0, hg1⟩ := mem_Icc_of_mem_indicatorClass hg x
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine (MeasureTheory.eLpNorm_le_of_ae_bound haes hbound).trans_eq ?_
  simp [measure_univ]

end PrivateHelpers

section VCEntropy

/-- **Pollard / van der Vaart--Wellner polynomial packing bound**: any finite
$\varepsilon$-separated subset $\mathcal{G} \subseteq \mathcal{I}_{\mathcal{C}}$ in $L^q(\mu)$
($1 \le q < \infty$, $0 < \varepsilon \le 1$) has cardinality at most
$(35 d^2 + 1)^d \varepsilon^{-2 d q}$. -/
theorem HasVCDimLe.card_le_of_eLpNorm_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (𝒢 : Finset (α → ℝ)) (h𝒢_sub : (𝒢 : Set (α → ℝ)) ⊆ indicatorClass 𝒞)
    (h𝒢_sep : ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ →
      ENNReal.ofReal ε < MeasureTheory.eLpNorm (g₁ - g₂) q μ) :
    (𝒢.card : ℝ) ≤ ((35 * (d : ℝ) ^ 2 + 1) ^ d) * (1 / ε) ^ (2 * (d : ℝ) * q.toReal) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hcard : 𝒢.card ≤ 1 := card_le_one_of_hasVCDimLe_zero hvc 𝒢 h𝒢_sub
    have hcast : (𝒢.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa using hcast
  · have hp : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
    let m : ℕ := ⌈(32 * (d : ℝ) ^ 2) / ε ^ (2 * q.toReal)⌉₊ + 1
    have hcard_le : 𝒢.card ≤ (m + 1) ^ d := by
      by_contra! hgt
      obtain ⟨ℋ, hℋ𝒢, hℋcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
      let bad : Finset (α → ℝ) → Set (Fin m → α) := fun s ↦
        {x : Fin m → α | ∃ g₁ ∈ s, ∃ g₂ ∈ s, g₁ ≠ g₂ ∧ ∀ i : Fin m, g₁ (x i) = g₂ (x i)}
      have hbad_le : ∀ s ∈ ℋ.powersetCard 2,
          P (bad s) ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * ε ^ q.toReal)) := by
        intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨g₁, g₂, hne, rfl⟩ := Finset.card_eq_two.mp hs.2
        have hg₁ℋ : g₁ ∈ ℋ := hs.1 (by simp)
        have hg₂ℋ : g₂ ∈ ℋ := hs.1 (by simp)
        have hbad_eq : bad {g₁, g₂} =
            {x : Fin m → α | ∀ i : Fin m, g₁ (x i) = g₂ (x i)} := by
          ext x
          constructor
          · rintro ⟨a, ha, b, hb, hab, hxeq⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact hxeq
            · exact fun i ↦ (hxeq i).symm
            · exact (hab rfl).elim
          · exact fun hxeq ↦ ⟨g₁, by simp, g₂, by simp, hne, hxeq⟩
        rw [hbad_eq]
        exact pi_measure_agree_le_exp μ hmeas hq1 hq_top hε0 m
          (h𝒢_sub (hℋ𝒢 hg₁ℋ)) (h𝒢_sub (hℋ𝒢 hg₂ℋ))
          (h𝒢_sep g₁ (hℋ𝒢 hg₁ℋ) g₂ (hℋ𝒢 hg₂ℋ) hne)
      have hunion_le : P (⋃ s ∈ ℋ.powersetCard 2, bad s) ≤
          ((ℋ.powersetCard 2).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(m : ℝ) * ε ^ q.toReal)) := by
        refine (measure_biUnion_finset_le (ℋ.powersetCard 2) bad).trans ?_
        calc
          ∑ s ∈ ℋ.powersetCard 2, P (bad s) ≤
              ∑ _s ∈ ℋ.powersetCard 2, ENNReal.ofReal (Real.exp (-(m : ℝ) * ε ^ q.toReal)) :=
            Finset.sum_le_sum fun s hs ↦ hbad_le s hs
          _ = ((ℋ.powersetCard 2).card : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(m : ℝ) * ε ^ q.toReal)) := by
            simp [Finset.sum_const]
      have hchoose_le : (ℋ.powersetCard 2).card ≤ (m + 1) ^ (2 * d) := by
        rw [Finset.card_powersetCard, hℋcard, Nat.choose_two_right]
        let K : ℕ := (m + 1) ^ d
        have hK1 : 1 ≤ K := Nat.one_le_pow d (m + 1) (Nat.succ_pos m)
        have hdiv : (K + 1) * K / 2 ≤ K ^ 2 := by
          have hmul : (K + 1) * K ≤ 2 * K ^ 2 := by nlinarith
          exact Nat.div_le_of_le_mul (by linarith)
        have hpow_eq : K ^ 2 = (m + 1) ^ (2 * d) := by
          dsimp only [K]
          rw [← pow_mul, mul_comm d 2]
        simpa [K, Nat.add_sub_cancel, hpow_eq] using hdiv
      have hunion_lt : P (⋃ s ∈ ℋ.powersetCard 2, bad s) < 1 := by
        have h1 : ((ℋ.powersetCard 2).card : ℝ≥0∞) ≤
            ENNReal.ofReal (((m : ℝ) + 1) ^ (2 * d)) := by
          have hnat : ((ℋ.powersetCard 2).card : ℝ) ≤ ((m : ℝ) + 1) ^ (2 * d) := by
            exact_mod_cast hchoose_le
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hnat
        have h2 : P (⋃ s ∈ ℋ.powersetCard 2, bad s) ≤
            ENNReal.ofReal (((m : ℝ) + 1) ^ (2 * d) * Real.exp (-(m : ℝ) * ε ^ q.toReal)) := by
          refine hunion_le.trans ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
        have hreal_lt :
            ((m : ℝ) + 1) ^ (2 * d) * Real.exp (-(m : ℝ) * ε ^ q.toReal) < 1 := by
          have hlt_exp := pow_two_mul_lt_exp_mul hd (p := q.toReal) hε0
          dsimp only at hlt_exp
          change ((m : ℝ) + 1) ^ (2 * d) < Real.exp ((m : ℝ) * ε ^ q.toReal) at hlt_exp
          rw [show -(m : ℝ) * ε ^ q.toReal = -((m : ℝ) * ε ^ q.toReal) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
          exact hlt_exp
        exact h2.trans_lt (ENNReal.ofReal_lt_one.mpr hreal_lt)
      have hex_good : ∃ x : Fin m → α, x ∉ ⋃ s ∈ ℋ.powersetCard 2, bad s := by
        by_contra! hall
        have huniv : (⋃ s ∈ ℋ.powersetCard 2, bad s) = Set.univ :=
          Set.eq_univ_iff_forall.mpr hall
        rw [huniv, measure_univ] at hunion_lt
        exact lt_irrefl (1 : ℝ≥0∞) hunion_lt
      obtain ⟨x, hx⟩ := hex_good
      have hsep_x : ∀ g₁ ∈ ℋ, ∀ g₂ ∈ ℋ, g₁ ≠ g₂ → ∃ i : Fin m, g₁ (x i) ≠ g₂ (x i) := by
        intro g₁ hg₁ g₂ hg₂ hne
        by_contra! hsame
        apply hx
        refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩) ?_
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · exact ⟨g₁, by simp, g₂, by simp, hne, hsame⟩
      let witnessSet : (α → ℝ) → Set α := fun g ↦
        if hg : g ∈ indicatorClass 𝒞 then (mem_indicatorClass_iff.mp hg).choose else ∅
      have hwitness_mem : ∀ g ∈ ℋ, witnessSet g ∈ 𝒞 := fun g hg ↦ by
        have hmem : g ∈ indicatorClass 𝒞 := h𝒢_sub (hℋ𝒢 hg)
        simp only [witnessSet, dite_eq_left hmem]
        exact (mem_indicatorClass_iff.mp hmem).choose_spec.1
      have hwitness_ind : ∀ g ∈ ℋ, (witnessSet g).indicator (1 : α → ℝ) = g := fun g hg ↦ by
        have hmem : g ∈ indicatorClass 𝒞 := h𝒢_sub (hℋ𝒢 hg)
        simp only [witnessSet, dite_eq_left hmem]
        exact (mem_indicatorClass_iff.mp hmem).choose_spec.2
      let traceOf : (α → ℝ) → Finset (Fin m) := fun g ↦
        Finset.univ.filter fun i : Fin m ↦ x i ∈ witnessSet g
      have htrace_sub : ∀ g ∈ ℋ, traceOf g ∈ tupleTrace 𝒞 x := fun g hg ↦
        mem_tupleTrace_iff.mpr ⟨witnessSet g, hwitness_mem g hg, fun i ↦ by simp [traceOf]⟩
      have htrace_inj : Set.InjOn traceOf (ℋ : Set (α → ℝ)) := by
        intro g₁ hg₁ g₂ hg₂ heq
        by_contra hne
        obtain ⟨i, hi⟩ := hsep_x g₁ hg₁ g₂ hg₂ hne
        have hmem_iff : x i ∈ witnessSet g₁ ↔ x i ∈ witnessSet g₂ := by
          have hi1 : i ∈ traceOf g₁ ↔ i ∈ traceOf g₂ := by rw [heq]
          simpa [traceOf] using hi1
        have heq_ind : (witnessSet g₁).indicator (1 : α → ℝ) (x i) =
            (witnessSet g₂).indicator (1 : α → ℝ) (x i) := by
          by_cases hxi : x i ∈ witnessSet g₁
          · have hxi2 : x i ∈ witnessSet g₂ := hmem_iff.mp hxi
            simp [hxi, hxi2]
          · have hxi2 : x i ∉ witnessSet g₂ := mt hmem_iff.mpr hxi
            simp [hxi, hxi2]
        rw [hwitness_ind g₁ hg₁, hwitness_ind g₂ hg₂] at heq_ind
        exact hi heq_ind
      have hcard_ℋ_le : ℋ.card ≤ (tupleTrace 𝒞 x).card :=
        Finset.card_le_card_of_injOn traceOf htrace_sub htrace_inj
      have htrace_bound := hvc.card_tupleTrace_le_add_one_pow x
      simp only [Fintype.card_fin] at htrace_bound
      have := hcard_ℋ_le.trans htrace_bound
      omega
    have hcard_real : (𝒢.card : ℝ) ≤ ((m : ℝ) + 1) ^ d := by exact_mod_cast hcard_le
    exact hcard_real.trans (add_one_pow_le_poly_bound hd hp hε0 hε1)

/-- **Existence of a polynomial-size finite $L^q(\mu)$ $\varepsilon$-cover** for
`indicatorClass 𝒞` whenever `HasVCDimLe 𝒞 d` and all members of $\mathcal{C}$ are measurable. -/
theorem HasVCDimLe.exists_finset_eLpNorm_cover {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ 𝒢 : Finset (α → ℝ),
      (𝒢 : Set (α → ℝ)) ⊆ indicatorClass 𝒞 ∧
      (∀ f ∈ indicatorClass 𝒞, ∃ g ∈ 𝒢,
        MeasureTheory.eLpNorm (f - g) q μ ≤ ENNReal.ofReal ε) ∧
      (𝒢.card : ℝ) ≤ ((35 * (d : ℝ) ^ 2 + 1) ^ d) * (1 / ε) ^ (2 * (d : ℝ) * q.toReal) := by
  classical
  let B : ℝ := ((35 * (d : ℝ) ^ 2 + 1) ^ d) * (1 / ε) ^ (2 * (d : ℝ) * q.toReal)
  let S : Set (Finset (α → ℝ)) := {𝒢 | (𝒢 : Set (α → ℝ)) ⊆ indicatorClass 𝒞 ∧
    ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ → ENNReal.ofReal ε < MeasureTheory.eLpNorm (g₁ - g₂) q μ}
  let T : Finset ℕ := (Finset.range (Nat.floor B + 1)).filter fun k ↦ ∃ 𝒢 ∈ S, 𝒢.card = k
  have h0_mem : 0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ∅, ?_, rfl⟩
    simp [S]
  let kmax : ℕ := T.max' ⟨0, h0_mem⟩
  have hkmax_mem : kmax ∈ T := Finset.max'_mem T ⟨0, h0_mem⟩
  obtain ⟨𝒢, h𝒢S, h𝒢card⟩ := (Finset.mem_filter.mp hkmax_mem).2
  refine ⟨𝒢, h𝒢S.1, fun f hf ↦ ?_, hvc.card_le_of_eLpNorm_lt μ hmeas hq1 hq_top hε0 hε1 𝒢
    h𝒢S.1 h𝒢S.2⟩
  by_cases hf𝒢 : f ∈ 𝒢
  · exact ⟨f, hf𝒢, by simp⟩
  · by_contra! hfar
    let 𝒢' : Finset (α → ℝ) := insert f 𝒢
    have h𝒢'S : 𝒢' ∈ S := by
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg𝒢
        · exact hf
        · exact h𝒢S.1 hg𝒢
      · intro g₁ hg₁ g₂ hg₂ hne
        rcases Finset.mem_insert.mp hg₁ with rfl | hg₁𝒢 <;>
          rcases Finset.mem_insert.mp hg₂ with rfl | hg₂𝒢
        · exact (hne rfl).elim
        · exact hfar g₂ hg₂𝒢
        · rw [← MeasureTheory.eLpNorm_neg, neg_sub]
          exact hfar g₁ hg₁𝒢
        · exact h𝒢S.2 g₁ hg₁𝒢 g₂ hg₂𝒢 hne
    have hcard_bound : (𝒢'.card : ℝ) ≤ B :=
      hvc.card_le_of_eLpNorm_lt μ hmeas hq1 hq_top hε0 hε1 𝒢' h𝒢'S.1 h𝒢'S.2
    have h𝒢'_card : 𝒢'.card = kmax + 1 := by
      rw [← h𝒢card]
      exact Finset.card_insert_of_notMem hf𝒢
    have hmem_T : kmax + 1 ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, 𝒢', h𝒢'S, h𝒢'_card⟩
      exact Nat.lt_succ_of_le (Nat.le_floor (h𝒢'_card ▸ hcard_bound))
    exact Nat.not_succ_le_self kmax (Finset.le_max' T (kmax + 1) hmem_T)

/-- **Metric covering number bound for VC indicator classes** (`0 < ε ≤ 1`): for any
pseudo-extended-metric embedding $\iota : (\alpha \to \mathbb{R}) \to E$ isometric to
$L^q(\mu)$ on $\mathcal{I}_{\mathcal{C}}$,
`Metric.coveringNumber ε (ι '' indicatorClass 𝒞) ≤ ⌊(35 d^2 + 1)^d * ε^{-2 d q}⌋₊`. -/
theorem HasVCDimLe.coveringNumber_image_indicatorClass_le {α E : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [PseudoEMetricSpace E] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (ι : (α → ℝ) → E)
    (hι : ∀ f ∈ indicatorClass 𝒞, ∀ g ∈ indicatorClass 𝒞,
      edist (ι f) (ι g) = MeasureTheory.eLpNorm (f - g) q μ)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Metric.coveringNumber ε (ι '' indicatorClass 𝒞) ≤
      (Nat.floor (((35 * (d : ℝ) ^ 2 + 1) ^ d) *
        (1 / (ε : ℝ)) ^ (2 * (d : ℝ) * q.toReal)) : ℕ∞) := by
  obtain ⟨𝒢, h𝒢_sub, h𝒢_cov, h𝒢_card⟩ := hvc.exists_finset_eLpNorm_cover μ hmeas hq1 hq_top
    (NNReal.coe_pos.mpr hε0) hε1
  have hisCover : Metric.IsCover ε (ι '' indicatorClass 𝒞) (ι '' (𝒢 : Set (α → ℝ))) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hdist⟩ := h𝒢_cov f hf
    refine ⟨ι g, ⟨g, hg, rfl⟩, ?_⟩
    change edist (ι f) (ι g) ≤ (ε : ℝ≥0∞)
    rw [hι f hf g (h𝒢_sub hg)]
    simpa [ENNReal.ofReal_coe_nnreal] using hdist
  have hcov_le : Metric.coveringNumber ε (ι '' indicatorClass 𝒞) ≤ (𝒢.card : ℕ∞) := by
    refine (hisCover.coveringNumber_le_encard (Set.image_mono h𝒢_sub)).trans ?_
    exact (Set.encard_image_le ι (𝒢 : Set (α → ℝ))).trans (by simp)
  exact hcov_le.trans (Nat.cast_le.mpr (Nat.le_floor h𝒢_card))

/-- **External covering number bound for VC indicator classes** (`0 < ε ≤ 1`). -/
theorem HasVCDimLe.externalCoveringNumber_image_indicatorClass_le {α E : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [PseudoEMetricSpace E] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (ι : (α → ℝ) → E)
    (hι : ∀ f ∈ indicatorClass 𝒞, ∀ g ∈ indicatorClass 𝒞,
      edist (ι f) (ι g) = MeasureTheory.eLpNorm (f - g) q μ)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Metric.externalCoveringNumber ε (ι '' indicatorClass 𝒞) ≤
      (Nat.floor (((35 * (d : ℝ) ^ 2 + 1) ^ d) *
        (1 / (ε : ℝ)) ^ (2 * (d : ℝ) * q.toReal)) : ℕ∞) :=
  (Metric.externalCoveringNumber_le_coveringNumber ε _).trans
    (hvc.coveringNumber_image_indicatorClass_le μ hmeas hq1 hq_top ι hι hε0 hε1)

/-- **Metric packing number bound for VC indicator classes** (`0 < ε ≤ 1`). -/
theorem HasVCDimLe.packingNumber_image_indicatorClass_le {α E : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [PseudoEMetricSpace E] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (ι : (α → ℝ) → E)
    (hι : ∀ f ∈ indicatorClass 𝒞, ∀ g ∈ indicatorClass 𝒞,
      edist (ι f) (ι g) = MeasureTheory.eLpNorm (f - g) q μ)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Metric.packingNumber ε (ι '' indicatorClass 𝒞) ≤
      (Nat.floor (((35 * (d : ℝ) ^ 2 + 1) ^ d) *
        (1 / (ε : ℝ)) ^ (2 * (d : ℝ) * q.toReal)) : ℕ∞) := by
  classical
  let B : ℝ := ((35 * (d : ℝ) ^ 2 + 1) ^ d) * (1 / (ε : ℝ)) ^ (2 * (d : ℝ) * q.toReal)
  rw [Metric.packingNumber]
  refine iSup₂_le fun C hCsub ↦ iSup_le fun hCsep ↦ ?_
  have hfin_bound : ∀ F : Finset E, (F : Set E) ⊆ C → F.card ≤ Nat.floor B := fun F hFC ↦ by
    let lift : E → (α → ℝ) := fun y ↦
      if hy : y ∈ ι '' indicatorClass 𝒞 then hy.choose else 0
    have hlift_mem : ∀ y ∈ F, lift y ∈ indicatorClass 𝒞 := fun y hy ↦ by
      have hy_img : y ∈ ι '' indicatorClass 𝒞 := hCsub (hFC hy)
      simp only [lift, dite_eq_left hy_img]
      exact hy_img.choose_spec.1
    have hlift_eq : ∀ y ∈ F, ι (lift y) = y := fun y hy ↦ by
      have hy_img : y ∈ ι '' indicatorClass 𝒞 := hCsub (hFC hy)
      simp only [lift, dite_eq_left hy_img]
      exact hy_img.choose_spec.2
    have hinj : Set.InjOn lift (F : Set E) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      rw [← hlift_eq y₁ hy₁, ← hlift_eq y₂ hy₂, heq]
    let 𝒢 : Finset (α → ℝ) := F.image lift
    have h𝒢_sub : (𝒢 : Set (α → ℝ)) ⊆ indicatorClass 𝒞 := by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      exact hlift_mem y hy
    have h𝒢_sep : ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ →
        ENNReal.ofReal (ε : ℝ) < MeasureTheory.eLpNorm (g₁ - g₂) q μ := by
      intro g₁ hg₁ g₂ hg₂ hne
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hg₁
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hg₂
      have hyne : y₁ ≠ y₂ := fun heq ↦ hne (by rw [heq])
      have hsep_edist := hCsep (hFC hy₁) (hFC hy₂) hyne
      rw [← hι (lift y₁) (hlift_mem y₁ hy₁) (lift y₂) (hlift_mem y₂ hy₂),
        hlift_eq y₁ hy₁, hlift_eq y₂ hy₂]
      simpa [ENNReal.ofReal_coe_nnreal] using hsep_edist
    have hcard_eq : 𝒢.card = F.card := Finset.card_image_of_injOn hinj
    have hcard_le := hvc.card_le_of_eLpNorm_lt μ hmeas hq1 hq_top (NNReal.coe_pos.mpr hε0) hε1
      𝒢 h𝒢_sub h𝒢_sep
    rw [hcard_eq] at hcard_le
    exact Nat.le_floor hcard_le
  by_cases hCfin : C.Finite
  · rw [← hCfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (hfin_bound hCfin.toFinset (by simp))
  · exfalso
    obtain ⟨F, hFC, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hCfin (Nat.floor B + 1))
    have hle := hfin_bound F hFC
    omega

/-- Trivial diameter bound for `indicatorClass 𝒞` at scale $\varepsilon \ge 1$:
`Metric.coveringNumber ε (ι '' indicatorClass 𝒞) ≤ 1`. -/
theorem coveringNumber_image_indicatorClass_le_one {α E : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [PseudoEMetricSpace E] {𝒞 : Set (Set α)} (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} (ι : (α → ℝ) → E)
    (hι : ∀ f ∈ indicatorClass 𝒞, ∀ g ∈ indicatorClass 𝒞,
      edist (ι f) (ι g) = MeasureTheory.eLpNorm (f - g) q μ)
    {ε : ℝ≥0} (hε : 1 ≤ (ε : ℝ)) :
    Metric.coveringNumber ε (ι '' indicatorClass 𝒞) ≤ 1 := by
  refine Metric.coveringNumber_le_one_of_ediam_le (Metric.ediam_le fun x hx y hy ↦ ?_)
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  rw [hι f hf g hg]
  refine (eLpNorm_sub_le_one_of_mem_indicatorClass μ hmeas hf hg).trans ?_
  simpa [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_le_ofReal hε)

private lemma lpIndicatorClass_image_isometry {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (q : ℝ≥0∞) :
    ∃ ι : (α → ℝ) → MeasureTheory.Lp ℝ q μ,
      ({F : MeasureTheory.Lp ℝ q μ | ∃ f ∈ indicatorClass 𝒞, (F : α → ℝ) =ᵐ[μ] f} =
        ι '' indicatorClass 𝒞) ∧
      (∀ f ∈ indicatorClass 𝒞, ∀ g ∈ indicatorClass 𝒞,
        edist (ι f) (ι g) = MeasureTheory.eLpNorm (f - g) q μ) := by
  classical
  let ι : (α → ℝ) → MeasureTheory.Lp ℝ q μ := fun f ↦
    if hf : MemLp f q μ then hf.toLp f else 0
  have hmemLp : ∀ f ∈ indicatorClass 𝒞, MemLp f q μ := fun f hf ↦
    MemLp.of_bound (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_indicatorClass hf x)
  refine ⟨ι, ?_, fun f hf g hg ↦ ?_⟩
  · ext F
    constructor
    · rintro ⟨f, hf, hF⟩
      refine ⟨f, hf, ?_⟩
      simp only [ι, dite_eq_left (hmemLp f hf)]
      exact MeasureTheory.Lp.ext ((hmemLp f hf).coeFn_toLp.trans hF.symm)
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f, hf, ?_⟩
      simp only [ι, dite_eq_left (hmemLp f hf)]
      exact (hmemLp f hf).coeFn_toLp
  · simp only [ι, dite_eq_left (hmemLp f hf), dite_eq_left (hmemLp g hg)]
    exact MeasureTheory.Lp.edist_toLp_toLp f g (hmemLp f hf) (hmemLp g hg)

/-- Concrete `MeasureTheory.Lp ℝ q μ` covering number bound (`0 < ε ≤ 1`) for the $L^q(\mu)$
image of `indicatorClass 𝒞`. -/
theorem HasVCDimLe.coveringNumber_lpIndicatorClass_le {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Metric.coveringNumber ε
      ({F : MeasureTheory.Lp ℝ q μ | ∃ f ∈ indicatorClass 𝒞, (F : α → ℝ) =ᵐ[μ] f}) ≤
      (Nat.floor (((35 * (d : ℝ) ^ 2 + 1) ^ d) *
        (1 / (ε : ℝ)) ^ (2 * (d : ℝ) * q.toReal)) : ℕ∞) := by
  obtain ⟨ι, hset, hι⟩ := lpIndicatorClass_image_isometry μ hmeas q
  rw [hset]
  exact hvc.coveringNumber_image_indicatorClass_le μ hmeas Fact.out hq_top ι hι hε0 hε1

/-- Concrete `MeasureTheory.Lp ℝ q μ` covering number bound at scale $\varepsilon \ge 1$. -/
theorem coveringNumber_lpIndicatorClass_le_one {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {𝒞 : Set (Set α)} (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {ε : ℝ≥0} (hε : 1 ≤ (ε : ℝ)) :
    Metric.coveringNumber ε
      ({F : MeasureTheory.Lp ℝ q μ | ∃ f ∈ indicatorClass 𝒞, (F : α → ℝ) =ᵐ[μ] f}) ≤ 1 := by
  obtain ⟨ι, hset, hι⟩ := lpIndicatorClass_image_isometry μ hmeas q
  rw [hset]
  exact coveringNumber_image_indicatorClass_le_one μ hmeas ι hι hε

end VCEntropy

section Witness

/-- Non-vacuity and polynomial lower-versus-upper witness on `closedLeftHalfRays`:
under the uniform probability measure $\mu = \mathrm{Lebesgue}|_{[0,1]}$,
`closedLeftHalfRays` has VC dimension $1$ (failing dimension $0$), and for every $n \ge 1$ there
is an $(n + 1)$-element $(1 / (2n))$-separated subset of `indicatorClass closedLeftHalfRays`
in $L^1(\mu)$, giving an explicit $\Omega(1/\delta)$ lower bound paired with the
`HasVCDimLe.coveringNumber_lpIndicatorClass_le` upper bound at scale $\delta = 1 / (3n)$. -/
theorem exists_closedLeftHalfRays_coveringNumber_witness (n : ℕ) (hn : 1 ≤ n) :
    let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let S : Set (MeasureTheory.Lp ℝ 1 μ) :=
      {F | ∃ f ∈ indicatorClass closedLeftHalfRays, (F : ℝ → ℝ) =ᵐ[μ] f}
    let δ : ℝ≥0 := ⟨1 / (3 * (n : ℝ)), by positivity⟩
    IsProbabilityMeasure μ ∧
      ¬ HasVCDimLe closedLeftHalfRays 0 ∧
      HasVCDimLe closedLeftHalfRays 1 ∧
      (∃ 𝒢 : Finset (ℝ → ℝ),
        (𝒢 : Set (ℝ → ℝ)) ⊆ indicatorClass closedLeftHalfRays ∧
        𝒢.card = n + 1 ∧
        (∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ →
          ENNReal.ofReal (1 / (2 * (n : ℝ))) < MeasureTheory.eLpNorm (g₁ - g₂) 1 μ)) ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ Metric.coveringNumber δ S ∧
      Metric.coveringNumber δ S ≤ (Nat.floor (36 * (3 * (n : ℝ)) ^ 2) : ℕ∞) := by
  classical
  intro μ S δ
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, Real.volume_Icc]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : ℕ → ℝ → ℝ := fun k ↦ (Set.Iic ((k : ℝ) / (n : ℝ))).indicator (1 : ℝ → ℝ)
  have hdist_lt : ∀ {j k : ℕ}, j < k → k ≤ n →
      MeasureTheory.eLpNorm (g j - g k) 1 μ = ENNReal.ofReal (((k : ℝ) - (j : ℝ)) / (n : ℝ)) := by
    intro j k hjk hkn
    have h1 : (j : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjk.le) hn_pos.le
    have hsymm : Set.Iic ((j : ℝ) / (n : ℝ)) ∆ Set.Iic ((k : ℝ) / (n : ℝ)) =
        Set.Ioc ((j : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
        · exact False.elim (hx2 (hx1.trans h1))
        · exact ⟨not_le.mp hx2, hx1⟩
      · rintro ⟨hx1, hx2⟩
        exact Or.inr ⟨hx2, not_le.mpr hx1⟩
    have hsub_icc : Set.Ioc ((j : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨(div_nonneg (Nat.cast_nonneg j) hn_pos.le).trans hx.1.le, hx.2.trans ?_⟩
      exact (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    have heq := eLpNorm_indicator_sub_indicator_eq μ
      (C₁ := Set.Iic ((j : ℝ) / (n : ℝ))) (C₂ := Set.Iic ((k : ℝ) / (n : ℝ)))
      measurableSet_Iic measurableSet_Iic one_ne_zero ENNReal.one_ne_top
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one] at heq
    dsimp only [μ] at heq ⊢
    rw [show g j - g k = (Set.Iic ((j : ℝ) / (n : ℝ))).indicator (1 : ℝ → ℝ) -
        (Set.Iic ((k : ℝ) / (n : ℝ))).indicator (1 : ℝ → ℝ) from rfl, heq, hsymm,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub_icc,
      Real.volume_Ioc]
    congr 1
    ring
  have hdist_ne : ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1), j ≠ k →
      ENNReal.ofReal (1 / (n : ℝ)) ≤ MeasureTheory.eLpNorm (g j - g k) 1 μ := by
    intro j hj k hk hjk
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [hdist_lt hlt hkle]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hn_pos.le)
      have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    · rw [← MeasureTheory.eLpNorm_neg, neg_sub, hdist_lt hgt hjle]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hn_pos.le)
      have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      linarith
  have hinj : Set.InjOn g (Finset.range (n + 1) : Set ℕ) := by
    intro j hj k hk heq
    by_contra hne
    have hge := hdist_ne j (Finset.mem_coe.mp hj) k (Finset.mem_coe.mp hk) hne
    rw [heq, sub_self, MeasureTheory.eLpNorm_zero] at hge
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (hpos.trans_le hge).false
  let 𝒢 : Finset (ℝ → ℝ) := (Finset.range (n + 1)).image g
  have h𝒢_sub : (𝒢 : Set (ℝ → ℝ)) ⊆ indicatorClass closedLeftHalfRays := by
    intro f hf
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    exact ⟨Set.Iic ((k : ℝ) / (n : ℝ)), ⟨_, rfl⟩, rfl⟩
  have h𝒢_card : 𝒢.card = n + 1 := by
    simpa [𝒢] using Finset.card_image_of_injOn hinj
  have h𝒢_sep : ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ →
      ENNReal.ofReal (1 / (2 * (n : ℝ))) < MeasureTheory.eLpNorm (g₁ - g₂) 1 μ := by
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg₂
    have hjk : j ≠ k := fun heq ↦ hne (by rw [heq])
    have hlt : ENNReal.ofReal (1 / (2 * (n : ℝ))) < ENNReal.ofReal (1 / (n : ℝ)) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by
        have h1 : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hn_pos]
          linarith
        exact h1)
    exact hlt.trans_le (hdist_ne j hj k hk hjk)
  have hmeas : ∀ C ∈ closedLeftHalfRays, MeasurableSet C := by
    rintro C ⟨t, rfl⟩
    exact measurableSet_Iic
  have hδ_coe : (δ : ℝ) = 1 / (3 * (n : ℝ)) := rfl
  have hupper : Metric.coveringNumber δ S ≤ (Nat.floor (36 * (3 * (n : ℝ)) ^ 2) : ℕ∞) := by
    have hδ0 : 0 < δ := by
      change (0 : ℝ) < (δ : ℝ)
      rw [hδ_coe]
      positivity
    have hδ1 : (δ : ℝ) ≤ 1 := by
      rw [hδ_coe, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcov := hasVCDimLe_closedLeftHalfRays_one.coveringNumber_lpIndicatorClass_le
      μ hmeas ENNReal.one_ne_top hδ0 hδ1
    refine hcov.trans_eq ?_
    congr 2
    rw [hδ_coe]
    simp only [Nat.cast_one, pow_one, ENNReal.toReal_one, mul_one]
    norm_num
  have hlower : ((n + 1 : ℕ) : ℕ∞) ≤ Metric.coveringNumber δ S := by
    rw [Metric.coveringNumber]
    refine le_iInf fun C ↦ le_iInf fun _hCS ↦ le_iInf fun hCcov ↦ ?_
    have hmemLp : ∀ f ∈ indicatorClass closedLeftHalfRays, MemLp f 1 μ := fun f hf ↦
      MemLp.of_bound (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_indicatorClass hf x)
    let toLpFun : ℕ → MeasureTheory.Lp ℝ 1 μ := fun k ↦
      if hk : k ∈ Finset.range (n + 1) then
        (hmemLp (g k) (h𝒢_sub (Finset.mem_coe.mpr (Finset.mem_image_of_mem g hk)))).toLp (g k)
      else 0
    have hchoose_cov : ∀ k ∈ Finset.range (n + 1), ∃ c ∈ C, edist (toLpFun k) c ≤ δ := by
      intro k hk
      have hmemS : toLpFun k ∈ S := by
        refine ⟨g k, h𝒢_sub (Finset.mem_coe.mpr (Finset.mem_image_of_mem g hk)), ?_⟩
        simp only [toLpFun, dite_eq_left hk]
        exact MemLp.coeFn_toLp _
      exact hCcov hmemS
    let center : ℕ → MeasureTheory.Lp ℝ 1 μ := fun k ↦
      if hk : k ∈ Finset.range (n + 1) then (hchoose_cov k hk).choose else 0
    have hinj_c : Set.InjOn center (Finset.range (n + 1) : Set ℕ) := by
      intro j hj k hk heq
      by_contra hne
      have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_coe.mp hj
      have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_coe.mp hk
      have hdj : edist (toLpFun j) (center j) ≤ δ := by
        simp only [center, dite_eq_left hj_mem]
        exact (hchoose_cov j hj_mem).choose_spec.2
      have hdk : edist (toLpFun k) (center k) ≤ δ := by
        simp only [center, dite_eq_left hk_mem]
        exact (hchoose_cov k hk_mem).choose_spec.2
      have htri : edist (toLpFun j) (toLpFun k) ≤ (δ : ℝ≥0∞) + (δ : ℝ≥0∞) := by
        calc
          edist (toLpFun j) (toLpFun k) ≤ edist (toLpFun j) (center j) +
              edist (center j) (toLpFun k) := edist_triangle _ _ _
          _ = edist (toLpFun j) (center j) + edist (toLpFun k) (center k) := by
            rw [heq, edist_comm (center k) (toLpFun k)]
          _ ≤ (δ : ℝ≥0∞) + (δ : ℝ≥0∞) := add_le_add hdj hdk
      have hedist_ge : ENNReal.ofReal (1 / (n : ℝ)) ≤ edist (toLpFun j) (toLpFun k) := by
        simp only [toLpFun, dite_eq_left hj_mem, dite_eq_left hk_mem,
          MeasureTheory.Lp.edist_toLp_toLp]
        exact hdist_ne j hj_mem k hk_mem hne
      have htwoδ : (δ : ℝ≥0∞) + (δ : ℝ≥0∞) < ENNReal.ofReal (1 / (n : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add δ.coe_nonneg δ.coe_nonneg]
        refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
        rw [hδ_coe, ← two_mul, show 2 * (1 / (3 * (n : ℝ))) = 2 / (3 * (n : ℝ)) by ring,
          div_lt_div_iff₀ (by positivity) hn_pos]
        linarith
      exact (htwoδ.trans_le hedist_ge).not_ge htri
    have hmap_sub : center '' (Finset.range (n + 1) : Set ℕ) ⊆ C := by
      rintro _ ⟨k, hk, rfl⟩
      have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_coe.mp hk
      simp only [center, dite_eq_left hk_mem]
      exact (hchoose_cov k hk_mem).choose_spec.1
    have hcard_eq : (center '' (Finset.range (n + 1) : Set ℕ)).encard = ((n + 1 : ℕ) : ℕ∞) := by
      rw [hinj_c.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    exact hcard_eq.symm.trans_le (Set.encard_le_encard hmap_sub)
  exact ⟨hprob, not_hasVCDimLe_closedLeftHalfRays_zero, hasVCDimLe_closedLeftHalfRays_one,
    ⟨𝒢, h𝒢_sub, h𝒢_card, h𝒢_sep⟩, hlower, hupper⟩

end Witness

end ProbabilityTheory
