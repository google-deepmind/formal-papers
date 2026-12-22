module

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import PaperLib.Dynamics.NonautonomousDichotomy.SackerSell
public import Mathlib.Basic.Real.Sign

/-!
# Two-Sided Nonuniform $\mu$-Dichotomies, Growth Rates, and Dichotomy Spectra

Two-sided growth rates $\mu : \mathbb{R} \to (0, \infty)$ without continuity assumptions alongside
differentiable two-sided growth rates, symmetric half-line extensions and discontinuous separation
witnesses, signed two-sided growth weights and ratio powers, two-sided nonuniform, uniform, and
slow $\mu$-dichotomies on real normed spaces, $(\mathrm{N}\mu, \varepsilon)$-bounded growth,
cocycle and ODE-generator properties of $\mu$-shifted evolution families, two-sided dichotomy
spectra and resolvents with time-rescaling invariances, and positive and `[Nontrivial]` negative
witnesses.

## Main declarations

- `Dynamics.IsTwoSidedGrowthRate`, `Dynamics.isTwoSidedGrowthRate_iff_of_strictMono`,
  `Dynamics.IsDiffTwoSidedGrowthRate`, `Dynamics.IsWholeLineGrowthRate.isTwoSidedGrowthRate`,
  `Dynamics.IsDiffTwoSidedGrowthRate.isWholeLineGrowthRate`, `Dynamics.symmWholeLineGrowthRate`,
  `Dynamics.isTwoSidedGrowthRate_symmWholeLineGrowthRate`, `Dynamics.discontTwoSidedGrowthRate`,
  `Dynamics.isWholeLineGrowthRate_symmWholeLineGrowthRate`,
  `Dynamics.isWholeLineGrowthRate_symmPoly`,
  `Dynamics.isTwoSidedGrowthRate_discontTwoSidedGrowthRate`,
  `Dynamics.not_isWholeLineGrowthRate_discontTwoSidedGrowthRate`,
  `Dynamics.not_isDiffTwoSidedGrowthRate_discontTwoSidedGrowthRate`.
- `Dynamics.growthWeight`, `Dynamics.growthRatioPower`, `Dynamics.HasTwoSidedMuDichotomyWith`,
  `Dynamics.HasTwoSidedMuDichotomy`, `Dynamics.HasUniformTwoSidedMuDichotomy`,
  `Dynamics.HasSlowTwoSidedMuDichotomyWith`, `Dynamics.HasSlowTwoSidedMuDichotomy`,
  `Dynamics.HasNonuniformMuGrowthWith`, `Dynamics.HasNonuniformMuGrowth`,
  `Dynamics.HasUniformMuGrowth`.
- `Dynamics.shiftedEvol_eq_smul`, `Dynamics.shiftedEvol_comp`, `Dynamics.shiftedEvol_comp_symm`,
  `Dynamics.IsInvertibleWholeLineEvol.shifted_mu`, `Dynamics.IsLinearODEEvol.shifted_mu`,
  `Dynamics.twoSidedNonuniformSpectrum`, `Dynamics.twoSidedNonuniformResolvent`,
  `Dynamics.twoSidedUniformSpectrum`, `Dynamics.twoSidedUniformResolvent`,
  `Dynamics.slowNonuniformSpectrum`, `Dynamics.hasTwoSidedMuDichotomyWith_expContractionEvol`,
  `Dynamics.hasUniformTwoSidedMuDichotomy_expContractionEvol`,
  `Dynamics.hasNonuniformMuGrowthWith_expContractionEvol`, `Dynamics.not_hasTwoSidedMuDichotomy_id`,
  `Dynamics.zero_mem_twoSidedNonuniformSpectrum_id`.

## References

* Claudio A. Gallegos, Néstor Jara, *Spectrum invariance dilemma for nonuniformly kinematically
  similar systems*, arXiv:2401.10398 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter Function Set
open scoped Topology
namespace Dynamics

section TwoSidedGrowthRates
/-- A two-sided growth rate on $\mathbb{R}$ is a strictly increasing positive function
$\mu : \mathbb{R} \to (0, \infty)$ (not necessarily continuous) satisfying $\mu(0) = 1$,
$\lim_{t \to +\infty} \mu(t) = +\infty$, and $\lim_{t \to -\infty} \mu(t) = 0$. -/
def IsTwoSidedGrowthRate (μ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < μ t) ∧ μ 0 = 1 ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)

lemma isTwoSidedGrowthRate_def (μ : ℝ → ℝ) :
    IsTwoSidedGrowthRate μ = ((∀ t : ℝ, 0 < μ t) ∧ μ 0 = 1 ∧ StrictMono μ ∧
      Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)) := rfl

@[simp, grind =] lemma isTwoSidedGrowthRate_iff {μ : ℝ → ℝ} :
    IsTwoSidedGrowthRate μ ↔ (∀ t : ℝ, 0 < μ t) ∧ μ 0 = 1 ∧ StrictMono μ ∧
      Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) := Iff.rfl

lemma IsTwoSidedGrowthRate.pos {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (t : ℝ) :
    0 < μ t := hμ.1 t

lemma IsTwoSidedGrowthRate.apply_zero {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    μ 0 = 1 := hμ.2.1

lemma IsTwoSidedGrowthRate.strictMono {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    StrictMono μ := hμ.2.2.1

lemma IsTwoSidedGrowthRate.tendsto_atTop {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    Tendsto μ atTop atTop := hμ.2.2.2.1

lemma IsTwoSidedGrowthRate.tendsto_atBot {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    Tendsto μ atBot (𝓝 0) := hμ.2.2.2.2

/-- Pointwise positivity in `IsTwoSidedGrowthRate` follows automatically from strict monotonicity
and $\lim_{t \to -\infty} \mu(t) = 0$. -/
theorem isTwoSidedGrowthRate_iff_of_strictMono {μ : ℝ → ℝ} :
    IsTwoSidedGrowthRate μ ↔
      μ 0 = 1 ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) := by
  refine ⟨fun h ↦ ⟨h.apply_zero, h.strictMono, h.tendsto_atTop, h.tendsto_atBot⟩, ?_⟩
  rintro ⟨h0, hmono, htop, hbot⟩; refine ⟨fun t ↦ ?_, h0, hmono, htop, hbot⟩
  by_contra hle; push Not at hle
  have hzero : μ t = 0 := le_antisymm hle <|
    le_of_tendsto hbot ((eventually_lt_atBot t).mono fun _ hs ↦ (hmono hs).le)
  have hms : μ (t - 1) < 0 := by simpa [hzero] using hmono (sub_one_lt t)
  have hlim_s : 0 ≤ μ (t - 1) := le_of_tendsto hbot
    ((eventually_le_atBot (t - 1)).mono fun _ hu ↦ hmono.monotone hu)
  linarith

/-- A differentiable two-sided growth rate on $\mathbb{R}$ is a two-sided growth rate that is
everywhere differentiable on $\mathbb{R}$. -/
def IsDiffTwoSidedGrowthRate (μ : ℝ → ℝ) : Prop := IsTwoSidedGrowthRate μ ∧ Differentiable ℝ μ

lemma isDiffTwoSidedGrowthRate_def (μ : ℝ → ℝ) :
    IsDiffTwoSidedGrowthRate μ = (IsTwoSidedGrowthRate μ ∧ Differentiable ℝ μ) := rfl

@[simp, grind =] lemma isDiffTwoSidedGrowthRate_iff {μ : ℝ → ℝ} :
    IsDiffTwoSidedGrowthRate μ ↔ IsTwoSidedGrowthRate μ ∧ Differentiable ℝ μ := Iff.rfl

lemma IsDiffTwoSidedGrowthRate.isTwoSidedGrowthRate {μ : ℝ → ℝ}
    (h : IsDiffTwoSidedGrowthRate μ) : IsTwoSidedGrowthRate μ := h.1

lemma IsDiffTwoSidedGrowthRate.differentiable {μ : ℝ → ℝ}
    (h : IsDiffTwoSidedGrowthRate μ) : Differentiable ℝ μ := h.2

/-- Every continuous whole-line growth rate is a two-sided growth rate. -/
theorem IsWholeLineGrowthRate.isTwoSidedGrowthRate {μ : ℝ → ℝ}
    (h : IsWholeLineGrowthRate μ) : IsTwoSidedGrowthRate μ :=
  ⟨h.pos, h.apply_zero, h.strictMono, h.tendsto_atTop, h.tendsto_atBot⟩

/-- Every differentiable two-sided growth rate is continuous and hence a whole-line growth rate. -/
theorem IsDiffTwoSidedGrowthRate.isWholeLineGrowthRate {μ : ℝ → ℝ}
    (h : IsDiffTwoSidedGrowthRate μ) : IsWholeLineGrowthRate μ :=
  isWholeLineGrowthRate_iff.mpr ⟨h.isTwoSidedGrowthRate.apply_zero, h.differentiable.continuous,
    h.isTwoSidedGrowthRate.strictMono, h.isTwoSidedGrowthRate.tendsto_atTop,
    h.isTwoSidedGrowthRate.tendsto_atBot⟩

/-- The exponential map $t \mapsto e^t$ is a two-sided growth rate. -/
theorem isTwoSidedGrowthRate_exp : IsTwoSidedGrowthRate Real.exp :=
  isWholeLineGrowthRate_exp.isTwoSidedGrowthRate

/-- The exponential map $t \mapsto e^t$ is a differentiable two-sided growth rate. -/
theorem isDiffTwoSidedGrowthRate_exp : IsDiffTwoSidedGrowthRate Real.exp :=
  ⟨isTwoSidedGrowthRate_exp, Real.differentiable_exp⟩

/-- Negative witness: the constant function $t \mapsto 1$ is not a two-sided growth rate. -/
theorem not_isTwoSidedGrowthRate_const_one : ¬ IsTwoSidedGrowthRate (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ lt_irrefl (1 : ℝ) (h.strictMono zero_lt_one)

/-- Symmetric whole-line extension of $\nu : \mathbb{R} \to \mathbb{R}$, given by $\nu(t)$ for
$t \ge 0$ and $\nu(-t)^{-1}$ for $t < 0$. -/
noncomputable def symmWholeLineGrowthRate (ν : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ν t else (ν (-t))⁻¹

lemma symmWholeLineGrowthRate_def (ν : ℝ → ℝ) (t : ℝ) :
    symmWholeLineGrowthRate ν t = if 0 ≤ t then ν t else (ν (-t))⁻¹ := rfl

@[simp, grind =] lemma symmWholeLineGrowthRate_of_nonneg (ν : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    symmWholeLineGrowthRate ν t = ν t := by simp [symmWholeLineGrowthRate_def, ht]

@[simp, grind =] lemma symmWholeLineGrowthRate_of_neg (ν : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    symmWholeLineGrowthRate ν t = (ν (-t))⁻¹ := by
  simp [symmWholeLineGrowthRate_def, not_le.mpr ht]

/-- If $\nu(0) = 1$, $\nu$ is strictly increasing on $[0, \infty)$, and
$\lim_{t \to +\infty} \nu(t) = +\infty$, then `symmWholeLineGrowthRate ν` is a two-sided growth
rate (without requiring continuity of $\nu$). -/
theorem isTwoSidedGrowthRate_symmWholeLineGrowthRate {ν : ℝ → ℝ} (h0 : ν 0 = 1)
    (hmono : StrictMonoOn ν (Ici 0)) (htop : Tendsto ν atTop atTop) :
    IsTwoSidedGrowthRate (symmWholeLineGrowthRate ν) := by
  rw [isTwoSidedGrowthRate_iff_of_strictMono]
  have hgt1 : ∀ {u : ℝ}, 0 < u → 1 < ν u := fun {u} hu ↦ h0 ▸ hmono (le_rfl : (0 : ℝ) ≤ 0) hu.le hu
  have hge1 : ∀ {u : ℝ}, 0 ≤ u → 1 ≤ ν u := fun {u} hu ↦
    h0 ▸ hmono.monotoneOn (le_rfl : (0 : ℝ) ≤ 0) hu hu
  refine ⟨by simp [h0], fun s t hst ↦ ?_, ?_, ?_⟩
  · by_cases hs : 0 ≤ s
    · have ht : 0 ≤ t := hs.trans hst.le
      rw [symmWholeLineGrowthRate_of_nonneg ν hs, symmWholeLineGrowthRate_of_nonneg ν ht]
      exact hmono hs ht hst
    · rw [not_le] at hs; rw [symmWholeLineGrowthRate_of_neg ν hs]
      by_cases ht : 0 ≤ t
      · rw [symmWholeLineGrowthRate_of_nonneg ν ht]
        exact (inv_lt_one_of_one_lt₀ (hgt1 (neg_pos.mpr hs))).trans_le (hge1 ht)
      · rw [not_le] at ht; rw [symmWholeLineGrowthRate_of_neg ν ht]
        have hnt : 0 < -t := neg_pos.mpr ht
        exact (inv_lt_inv₀ (zero_lt_one.trans (hgt1 (neg_pos.mpr hs)))
          (zero_lt_one.trans (hgt1 hnt))).mpr (hmono hnt.le (neg_pos.mpr hs).le (neg_lt_neg hst))
  · exact htop.congr'
      ((eventually_ge_atTop 0).mono fun t ht ↦ (symmWholeLineGrowthRate_of_nonneg ν ht).symm)
  · exact (tendsto_inv_atTop_zero.comp (htop.comp tendsto_neg_atBot_atTop)).congr'
      ((eventually_lt_atBot 0).mono fun t ht ↦ (symmWholeLineGrowthRate_of_neg ν ht).symm)

/-- Symmetric whole-line extension of any continuous-time half-line growth rate $\nu$ is a
continuous-time whole-line growth rate. -/
theorem isWholeLineGrowthRate_symmWholeLineGrowthRate {ν : ℝ → ℝ} (hν : IsHalfLineGrowthRate ν) :
    IsWholeLineGrowthRate (symmWholeLineGrowthRate ν) := by
  have hts := isTwoSidedGrowthRate_symmWholeLineGrowthRate hν.apply_zero hν.strictMonoOn
    hν.tendsto_atTop
  refine isWholeLineGrowthRate_iff.mpr
    ⟨hts.apply_zero, ?_, hts.strictMono, hts.tendsto_atTop, hts.tendsto_atBot⟩
  have hcont_ge : ContinuousOn (symmWholeLineGrowthRate ν) (Ici 0) :=
    hν.continuousOn.congr fun t ht ↦ symmWholeLineGrowthRate_of_nonneg ν ht
  have hcont_le : ContinuousOn (symmWholeLineGrowthRate ν) (Iic 0) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (ν (-t))⁻¹) (Iic 0) :=
      (hν.continuousOn.comp continuous_neg.continuousOn fun _ (ht : _ ∈ Iic (0 : ℝ)) ↦
        neg_nonneg.mpr ht).inv₀ fun _ (ht : _ ∈ Iic (0 : ℝ)) ↦ (hν.pos (neg_nonneg.mpr ht)).ne'
    refine hinv.congr fun t (ht : t ≤ 0) ↦ ?_
    rcases ht.eq_or_lt with rfl | hlt
    · simp [hν.apply_zero]
    · exact symmWholeLineGrowthRate_of_neg ν hlt
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hcont_le t ht.le).continuousAt (Iic_mem_nhds ht)
  · exact continuousAt_iff_continuous_left_right.mpr ⟨hcont_le 0 le_rfl, hcont_ge 0 le_rfl⟩
  · exact (hcont_ge t ht.le).continuousAt (Ici_mem_nhds ht)

/-- Symmetric polynomial growth rate $t \mapsto t + 1$ ($t \ge 0$), $t \mapsto (1 - t)^{-1}$
($t < 0$) is a continuous-time whole-line growth rate. -/
theorem isWholeLineGrowthRate_symmPoly :
    IsWholeLineGrowthRate (symmWholeLineGrowthRate (fun t ↦ t + 1)) := by
  have hpoly : (fun t : ℝ ↦ t + 1) = fun t : ℝ ↦ 1 + t := funext fun t ↦ add_comm t 1
  exact isWholeLineGrowthRate_symmWholeLineGrowthRate (hpoly ▸ isHalfLineGrowthRate_one_add)

/-- Discontinuous two-sided growth-rate witness with jump discontinuities at $t = 0$:
$\mu(t) = (e^{-t} + 1)^{-1}$ for $t < 0$, $\mu(0) = 1$, and $\mu(t) = e^t + 1$ for $t > 0$. -/
noncomputable def discontTwoSidedGrowthRate (t : ℝ) : ℝ :=
  if t < 0 then (Real.exp (-t) + 1)⁻¹ else if t = 0 then 1 else Real.exp t + 1

lemma discontTwoSidedGrowthRate_def (t : ℝ) :
    discontTwoSidedGrowthRate t =
      if t < 0 then (Real.exp (-t) + 1)⁻¹ else if t = 0 then 1 else Real.exp t + 1 := rfl

@[simp, grind =] lemma discontTwoSidedGrowthRate_of_neg {t : ℝ} (ht : t < 0) :
    discontTwoSidedGrowthRate t = (Real.exp (-t) + 1)⁻¹ := by
  simp [discontTwoSidedGrowthRate_def, ht]

@[simp, grind =] lemma discontTwoSidedGrowthRate_zero : discontTwoSidedGrowthRate 0 = 1 := by
  simp [discontTwoSidedGrowthRate_def]

@[simp, grind =] lemma discontTwoSidedGrowthRate_of_pos {t : ℝ} (ht : 0 < t) :
    discontTwoSidedGrowthRate t = Real.exp t + 1 := by
  simp [discontTwoSidedGrowthRate_def, not_lt.mpr ht.le, ht.ne']

/-- `discontTwoSidedGrowthRate` is a genuine two-sided growth rate on $\mathbb{R}$. -/
theorem isTwoSidedGrowthRate_discontTwoSidedGrowthRate :
    IsTwoSidedGrowthRate discontTwoSidedGrowthRate := by
  set ν : ℝ → ℝ := fun t ↦ if t = 0 then 1 else Real.exp t + 1
  have heq : discontTwoSidedGrowthRate = symmWholeLineGrowthRate ν := funext fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [ν, ht, (neg_pos.mpr ht).ne']
    · simp [ν]
    · simp [ν, ht, ht.le, ht.ne']
  rw [heq]
  refine isTwoSidedGrowthRate_symmWholeLineGrowthRate (by simp [ν]) (fun a ha b _ hab ↦ ?_) ?_
  · have hb_pos : 0 < b := lt_of_le_of_lt ha hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [ν, ↓reduceIte, hb_pos.ne']; linarith [Real.one_lt_exp_iff.mpr hb_pos]
    · simp only [ν, ha_pos.ne', hb_pos.ne', ↓reduceIte]; linarith [Real.exp_strictMono hab]
  · refine tendsto_atTop_mono' atTop ?_ Real.tendsto_exp_atTop
    filter_upwards [eventually_gt_atTop 0] with t ht; simp [ν, ht.ne']

/-- Separation witness: `discontTwoSidedGrowthRate` fails `IsWholeLineGrowthRate`. -/
theorem not_isWholeLineGrowthRate_discontTwoSidedGrowthRate :
    ¬ IsWholeLineGrowthRate discontTwoSidedGrowthRate := by
  intro h
  have hlim1 : Tendsto discontTwoSidedGrowthRate (𝓝[>] 0) (𝓝 1) := by
    simpa only [discontTwoSidedGrowthRate_zero] using
      (h.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto discontTwoSidedGrowthRate (𝓝[>] 0) (𝓝 2) := by
    have hev : discontTwoSidedGrowthRate =ᶠ[𝓝[>] 0] fun t ↦ Real.exp t + 1 :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ discontTwoSidedGrowthRate_of_pos ht
    have hc : ContinuousAt (fun t ↦ Real.exp t + 1) 0 :=
      Real.continuous_exp.continuousAt.add continuousAt_const
    have ht0 : Tendsto (fun t ↦ Real.exp t + 1) (𝓝[>] 0) (𝓝 (Real.exp 0 + 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.exp_zero, one_add_one_eq_two] at ht0; exact ht0.congr' hev.symm
  have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique hlim1 hlim2
  norm_num at h12

/-- Separation witness: `discontTwoSidedGrowthRate` fails `IsDiffTwoSidedGrowthRate`. -/
theorem not_isDiffTwoSidedGrowthRate_discontTwoSidedGrowthRate :
    ¬ IsDiffTwoSidedGrowthRate discontTwoSidedGrowthRate :=
  fun h ↦ not_isWholeLineGrowthRate_discontTwoSidedGrowthRate h.isWholeLineGrowthRate
end TwoSidedGrowthRates

section GrowthWeights
/-- Two-sided growth weight $\mu(s)^{\mathrm{sign}(s)\,\theta}$. -/
noncomputable def growthWeight (μ : ℝ → ℝ) (θ s : ℝ) : ℝ := μ s ^ (Real.sign s * θ)

lemma growthWeight_def (μ : ℝ → ℝ) (θ s : ℝ) : growthWeight μ θ s = μ s ^ (Real.sign s * θ) := rfl

/-- Representation $\mu(s)^{\mathrm{sign}(s)\,\theta} = \exp(\theta\,|\log \mu(s)|)$ for any
two-sided growth rate $\mu$. -/
theorem growthWeight_eq_exp_abs_log {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (θ s : ℝ) :
    growthWeight μ θ s = Real.exp (θ * |Real.log (μ s)|) := by
  rw [growthWeight_def, Real.rpow_def_of_pos (hμ.pos s)]; congr 1
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg (Real.log_neg (hμ.pos s)
      (hμ.apply_zero ▸ hμ.strictMono hs))]; ring
  · simp [hμ.apply_zero]
  · rw [Real.sign_of_pos hs, abs_of_pos (Real.log_pos (hμ.apply_zero ▸ hμ.strictMono hs))]; ring

/-- Specialization of `growthWeight` to $\mu = \exp$. -/
theorem growthWeight_exp (θ s : ℝ) : growthWeight Real.exp θ s = Real.exp (θ * |s|) := by
  rw [growthWeight_eq_exp_abs_log isTwoSidedGrowthRate_exp, Real.log_exp]

@[simp, grind =] lemma growthWeight_zero_exp (μ : ℝ → ℝ) (s : ℝ) : growthWeight μ 0 s = 1 := by
  simp [growthWeight_def]

lemma growthWeight_at_zero {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (θ : ℝ) :
    growthWeight μ θ 0 = 1 := by simp [growthWeight_def, hμ.apply_zero]

lemma growthWeight_pos {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (θ s : ℝ) :
    0 < growthWeight μ θ s := Real.rpow_pos_of_pos (hμ.pos s) _

lemma one_le_growthWeight {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {θ : ℝ} (hθ : 0 ≤ θ) (s : ℝ) :
    1 ≤ growthWeight μ θ s :=
  (growthWeight_eq_exp_abs_log hμ θ s).symm ▸ Real.one_le_exp (mul_nonneg hθ (abs_nonneg _))

lemma growthWeight_add {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (θ₁ θ₂ s : ℝ) :
    growthWeight μ (θ₁ + θ₂) s = growthWeight μ θ₁ s * growthWeight μ θ₂ s := by
  rw [growthWeight_def, mul_add, Real.rpow_add (hμ.pos s), ← growthWeight_def, ← growthWeight_def]

lemma growthWeight_mono {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂)
    (s : ℝ) : growthWeight μ θ₁ s ≤ growthWeight μ θ₂ s := by
  rw [growthWeight_eq_exp_abs_log hμ, growthWeight_eq_exp_abs_log hμ]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- Time-rescaling identity for `growthWeight` between whole-line growth rates $\mu$ and $\eta$. -/
theorem growthWeight_rescaled {μ η : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hη : IsWholeLineGrowthRate η) (θ s : ℝ) :
    growthWeight μ θ (wholeLineGrowthInv μ (η s)) = growthWeight η θ s := by
  rw [growthWeight_eq_exp_abs_log hμ.isTwoSidedGrowthRate,
    growthWeight_eq_exp_abs_log hη.isTwoSidedGrowthRate,
    wholeLineGrowthInv_apply_inv hμ (hη.pos s)]

/-- Forward submultiplicative ratio bound for `growthWeight` when $s \le t$ and $0 \le \varepsilon$
for any two-sided growth rate $\mu$. -/
theorem growthWeight_le_mul_ratio_of_le {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {ε t s : ℝ}
    (hε : 0 ≤ ε) (hst : s ≤ t) : growthWeight μ ε t ≤ (μ t / μ s) ^ ε * growthWeight μ ε s := by
  rw [growthWeight_eq_exp_abs_log hμ, growthWeight_eq_exp_abs_log hμ,
    Real.rpow_def_of_pos (div_pos (hμ.pos t) (hμ.pos s)),
    Real.log_div (hμ.pos t).ne' (hμ.pos s).ne', ← Real.exp_add]
  have habs : |Real.log (μ t)| ≤ (Real.log (μ t) - Real.log (μ s)) + |Real.log (μ s)| :=
    (by ring_nf : |Real.log (μ t)| = |(Real.log (μ t) - Real.log (μ s)) + Real.log (μ s)|).trans_le
      ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log (hμ.pos s) (hμ.strictMono.monotone hst)))]))
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left habs hε).trans_eq (by ring))

/-- Backward submultiplicative ratio bound for `growthWeight` when $t \le s$ and
$0 \le \varepsilon$ for any two-sided growth rate $\mu$. -/
theorem growthWeight_le_mul_ratio_of_ge {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {ε t s : ℝ}
    (hε : 0 ≤ ε) (hts : t ≤ s) : growthWeight μ ε t ≤ (μ t / μ s) ^ (-ε) * growthWeight μ ε s := by
  rw [growthWeight_eq_exp_abs_log hμ, growthWeight_eq_exp_abs_log hμ,
    Real.rpow_def_of_pos (div_pos (hμ.pos t) (hμ.pos s)),
    Real.log_div (hμ.pos t).ne' (hμ.pos s).ne', ← Real.exp_add]
  have habs : |Real.log (μ t)| ≤ (Real.log (μ s) - Real.log (μ t)) + |Real.log (μ s)| :=
    (by ring_nf : |Real.log (μ t)| = |Real.log (μ s) - (Real.log (μ s) - Real.log (μ t))|).trans_le
      ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log (hμ.pos t) (hμ.strictMono.monotone hts))), add_comm]))
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left habs hε).trans_eq (by ring))

/-- Signed ratio power $(\mu(t)/\mu(s))^{\mathrm{sign}(t - s)\,a}$. -/
noncomputable def growthRatioPower (μ : ℝ → ℝ) (a t s : ℝ) : ℝ :=
  (μ t / μ s) ^ (Real.sign (t - s) * a)

lemma growthRatioPower_def (μ : ℝ → ℝ) (a t s : ℝ) :
    growthRatioPower μ a t s = (μ t / μ s) ^ (Real.sign (t - s) * a) := rfl

@[simp, grind =] lemma growthRatioPower_self (μ : ℝ → ℝ) (a t : ℝ) :
    growthRatioPower μ a t t = 1 := by simp [growthRatioPower_def]

@[simp, grind =] lemma growthRatioPower_zero_exp (μ : ℝ → ℝ) (t s : ℝ) :
    growthRatioPower μ 0 t s = 1 := by simp [growthRatioPower_def]

/-- Representation $(\mu(t)/\mu(s))^{\mathrm{sign}(t-s)\,a} = \exp(a\,|\log \mu(t) - \log \mu(s)|)$
for any two-sided growth rate $\mu$. -/
theorem growthRatioPower_eq_exp_abs_log {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (a t s : ℝ) :
    growthRatioPower μ a t s = Real.exp (a * |Real.log (μ t) - Real.log (μ s)|) := by
  rw [growthRatioPower_def, Real.rpow_def_of_pos (div_pos (hμ.pos t) (hμ.pos s)),
    Real.log_div (hμ.pos t).ne' (hμ.pos s).ne']; congr 1
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [Real.sign_of_neg (sub_neg.mpr hts),
      abs_of_neg (sub_neg.mpr (Real.log_lt_log (hμ.pos t) (hμ.strictMono hts)))]; ring
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr hst),
      abs_of_pos (sub_pos.mpr (Real.log_lt_log (hμ.pos s) (hμ.strictMono hst)))]; ring

/-- Specialization of `growthRatioPower` to $\mu = \exp$. -/
theorem growthRatioPower_exp (a t s : ℝ) :
    growthRatioPower Real.exp a t s = Real.exp (a * |t - s|) := by
  rw [growthRatioPower_eq_exp_abs_log isTwoSidedGrowthRate_exp, Real.log_exp, Real.log_exp]

lemma growthRatioPower_pos {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (a t s : ℝ) :
    0 < growthRatioPower μ a t s := Real.rpow_pos_of_pos (div_pos (hμ.pos t) (hμ.pos s)) _

lemma growthRatioPower_add {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (a₁ a₂ t s : ℝ) :
    growthRatioPower μ (a₁ + a₂) t s = growthRatioPower μ a₁ t s * growthRatioPower μ a₂ t s := by
  rw [growthRatioPower_def, mul_add, Real.rpow_add (div_pos (hμ.pos t) (hμ.pos s)),
    ← growthRatioPower_def, ← growthRatioPower_def]

lemma growthRatioPower_mono {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂)
    (t s : ℝ) : growthRatioPower μ a₁ t s ≤ growthRatioPower μ a₂ t s := by
  rw [growthRatioPower_eq_exp_abs_log hμ, growthRatioPower_eq_exp_abs_log hμ]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- Time-rescaling identity for `growthRatioPower` between whole-line growth rates. -/
theorem growthRatioPower_rescaled {μ η : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hη : IsWholeLineGrowthRate η) (a t s : ℝ) :
    growthRatioPower μ a (wholeLineGrowthInv μ (η t)) (wholeLineGrowthInv μ (η s)) =
      growthRatioPower η a t s := by
  rw [growthRatioPower_eq_exp_abs_log hμ.isTwoSidedGrowthRate,
    growthRatioPower_eq_exp_abs_log hη.isTwoSidedGrowthRate,
    wholeLineGrowthInv_apply_inv hμ (hη.pos t), wholeLineGrowthInv_apply_inv hμ (hη.pos s)]

/-- Two-sided submultiplicative bound for `growthWeight` via `growthRatioPower` for any two-sided
growth rate $\mu$. -/
theorem growthWeight_le_mul_ratio {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {ε : ℝ} (hε : 0 ≤ ε)
    (t s : ℝ) : growthWeight μ ε t ≤ growthRatioPower μ ε t s * growthWeight μ ε s := by
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [growthRatioPower_def, Real.sign_of_neg (sub_neg.mpr hts), neg_one_mul]
    exact growthWeight_le_mul_ratio_of_ge hμ hε hts.le
  · simp
  · rw [growthRatioPower_def, Real.sign_of_pos (sub_pos.mpr hst), one_mul]
    exact growthWeight_le_mul_ratio_of_le hμ hε hst.le

/-- Two-sided bound $(\mu(t)/\mu(s))^{-\gamma} \le \mathrm{growthRatioPower}\,\mu\,|\gamma|\,t\,s$
for any two-sided growth rate $\mu$. -/
theorem rpow_neg_le_growthRatioPower_abs {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (γ t s : ℝ) :
    (μ t / μ s) ^ (-γ) ≤ growthRatioPower μ |γ| t s := by
  rw [growthRatioPower_eq_exp_abs_log hμ, Real.rpow_def_of_pos (div_pos (hμ.pos t) (hμ.pos s)),
    Real.log_div (hμ.pos t).ne' (hμ.pos s).ne']
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, mul_comm]))
end GrowthWeights

section Dichotomies
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided nonuniform $\mu$-dichotomy with projections $P$ and parameters
$(K, \alpha, \beta, \theta, \nu)$. -/
def HasTwoSidedMuDichotomyWith (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (K α β θ ν : ℝ) : Prop :=
  1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ α + θ < 0 ∧ 0 < β - ν ∧
  (∀ t : ℝ, IsIdempotentElem (P t)) ∧ (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
  (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α * growthWeight μ θ s) ∧
  (∀ t s : ℝ, t ≤ s →
    ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β * growthWeight μ ν s)

lemma hasTwoSidedMuDichotomyWith_def (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (K α β θ ν : ℝ) : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν =
      (1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ α + θ < 0 ∧ 0 < β - ν ∧
       (∀ t : ℝ, IsIdempotentElem (P t)) ∧ (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
       (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α * growthWeight μ θ s) ∧
       (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
         K * (μ t / μ s) ^ β * growthWeight μ ν s)) := rfl

@[simp, grind =] lemma hasTwoSidedMuDichotomyWith_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} {K α β θ ν : ℝ} : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν ↔
      1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ α + θ < 0 ∧ 0 < β - ν ∧
      (∀ t : ℝ, IsIdempotentElem (P t)) ∧ (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
      (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α * growthWeight μ θ s) ∧
      (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
        K * (μ t / μ s) ^ β * growthWeight μ ν s) := Iff.rfl

/-- Existence of a two-sided nonuniform $\mu$-dichotomy for $\Phi$. -/
def HasTwoSidedMuDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → E →L[ℝ] E) (K α β θ ν : ℝ), HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν

lemma hasTwoSidedMuDichotomy_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasTwoSidedMuDichotomy Φ μ =
      ∃ (P : ℝ → E →L[ℝ] E) (K α β θ ν : ℝ), HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν := rfl

@[simp, grind =] lemma hasTwoSidedMuDichotomy_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasTwoSidedMuDichotomy Φ μ ↔
      ∃ (P : ℝ → E →L[ℝ] E) (K α β θ ν : ℝ), HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν := Iff.rfl

/-- Existence of a uniform two-sided $\mu$-dichotomy ($\theta = 0$ and $\nu = 0$). -/
def HasUniformTwoSidedMuDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → E →L[ℝ] E) (K α β : ℝ), HasTwoSidedMuDichotomyWith Φ P μ K α β 0 0

lemma hasUniformTwoSidedMuDichotomy_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasUniformTwoSidedMuDichotomy Φ μ =
      ∃ (P : ℝ → E →L[ℝ] E) (K α β : ℝ), HasTwoSidedMuDichotomyWith Φ P μ K α β 0 0 := rfl

@[simp, grind =] lemma hasUniformTwoSidedMuDichotomy_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasUniformTwoSidedMuDichotomy Φ μ ↔
      ∃ (P : ℝ → E →L[ℝ] E) (K α β : ℝ), HasTwoSidedMuDichotomyWith Φ P μ K α β 0 0 := Iff.rfl

/-- Slow two-sided $\mu$-dichotomy with parameters $(K, \alpha, \beta, \theta, \nu)$. -/
def HasSlowTwoSidedMuDichotomyWith (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (K α β θ ν : ℝ) : Prop :=
  1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧
  (∀ t : ℝ, IsIdempotentElem (P t)) ∧ (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
  (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α * growthWeight μ θ s) ∧
  (∀ t s : ℝ, t ≤ s →
    ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β * growthWeight μ ν s)

lemma hasSlowTwoSidedMuDichotomyWith_def (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (K α β θ ν : ℝ) : HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν =
      (1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧
       (∀ t : ℝ, IsIdempotentElem (P t)) ∧ (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
       (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α * growthWeight μ θ s) ∧
       (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
         K * (μ t / μ s) ^ β * growthWeight μ ν s)) := rfl

@[simp, grind =] lemma hasSlowTwoSidedMuDichotomyWith_iff {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {K α β θ ν : ℝ} :
    HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν ↔
      1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧
      (∀ t : ℝ, IsIdempotentElem (P t)) ∧ (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
      (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α * growthWeight μ θ s) ∧
      (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
        K * (μ t / μ s) ^ β * growthWeight μ ν s) := Iff.rfl

/-- Existence of a slow two-sided $\mu$-dichotomy for $\Phi$. -/
def HasSlowTwoSidedMuDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → E →L[ℝ] E) (K α β θ ν : ℝ), HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν

lemma hasSlowTwoSidedMuDichotomy_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasSlowTwoSidedMuDichotomy Φ μ =
      ∃ (P : ℝ → E →L[ℝ] E) (K α β θ ν : ℝ), HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν := rfl

@[simp, grind =] lemma hasSlowTwoSidedMuDichotomy_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasSlowTwoSidedMuDichotomy Φ μ ↔
      ∃ (P : ℝ → E →L[ℝ] E) (K α β θ ν : ℝ), HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν :=
  Iff.rfl

/-- Every uniform two-sided $\mu$-dichotomy is a two-sided nonuniform $\mu$-dichotomy. -/
theorem HasUniformTwoSidedMuDichotomy.hasTwoSidedMuDichotomy {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (h : HasUniformTwoSidedMuDichotomy Φ μ) : HasTwoSidedMuDichotomy Φ μ :=
  let ⟨P, K, α, β, h⟩ := h; ⟨P, K, α, β, 0, 0, h⟩

/-- Every two-sided nonuniform $\mu$-dichotomy with constants is a slow two-sided
$\mu$-dichotomy. -/
theorem HasTwoSidedMuDichotomyWith.hasSlowTwoSidedMuDichotomyWith {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {K α β θ ν : ℝ}
    (h : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν) :
    HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Every two-sided nonuniform $\mu$-dichotomy is a slow two-sided $\mu$-dichotomy. -/
theorem HasTwoSidedMuDichotomy.hasSlowTwoSidedMuDichotomy {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (h : HasTwoSidedMuDichotomy Φ μ) : HasSlowTwoSidedMuDichotomy Φ μ :=
  let ⟨P, K, α, β, θ, ν, h⟩ := h; ⟨P, K, α, β, θ, ν, h.hasSlowTwoSidedMuDichotomyWith⟩

/-- Monotonicity of `HasTwoSidedMuDichotomyWith` in its growth and nonuniformity parameters for
any two-sided growth rate $\mu$. -/
theorem HasTwoSidedMuDichotomyWith.mono {Φ : ℝ → ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K K' α α' β β' θ θ' ν ν' : ℝ}
    (h : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν) (hK : K ≤ K') (hα : α ≤ α') (hα' : α' < 0)
    (hβ : β' ≤ β) (hβ' : 0 < β') (hθ : θ ≤ θ') (hν : ν ≤ ν') (hdom₁ : α' + θ' < 0)
    (hdom₂ : 0 < β' - ν') : HasTwoSidedMuDichotomyWith Φ P μ K' α' β' θ' ν' := by
  rcases h with ⟨hK₀, -, -, hθ₀, hν₀, -, -, hidem, hcomm, hfwd, hbwd⟩
  refine ⟨hK₀.trans hK, hα', hβ', hθ₀.trans hθ, hν₀.trans hν, hdom₁, hdom₂, hidem, hcomm,
    fun t s hst ↦ (hfwd t s hst).trans ?_, fun t s hts ↦ (hbwd t s hts).trans ?_⟩
  · have hpos := (div_pos (hμ.pos t) (hμ.pos s)).le
    exact mul_le_mul (mul_le_mul hK (Real.rpow_le_rpow_of_exponent_le
      ((_root_.one_le_div (hμ.pos s)).mpr (hμ.strictMono.monotone hst)) hα)
      (Real.rpow_nonneg hpos _) (by linarith)) (growthWeight_mono hμ hθ s)
      (growthWeight_pos hμ θ s).le (mul_nonneg (by linarith) (Real.rpow_nonneg hpos _))
  · have hpos := div_pos (hμ.pos t) (hμ.pos s)
    exact mul_le_mul (mul_le_mul hK (Real.rpow_le_rpow_of_exponent_ge hpos
      ((_root_.div_le_one (hμ.pos s)).mpr (hμ.strictMono.monotone hts)) hβ)
      (Real.rpow_nonneg hpos.le _) (by linarith)) (growthWeight_mono hμ hν s)
      (growthWeight_pos hμ ν s).le (mul_nonneg (by linarith) (Real.rpow_nonneg hpos.le _))

/-- Pushforward of `HasSlowTwoSidedMuDichotomyWith` along whole-line time rescaling. -/
theorem HasSlowTwoSidedMuDichotomyWith.rescaledWholeLine {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ} {K α β θ ν : ℝ}
    (h : HasSlowTwoSidedMuDichotomyWith Φ P μ K α β θ ν)
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasSlowTwoSidedMuDichotomyWith (rescaledWholeLineEvol Φ μ η)
      (fun t ↦ P (wholeLineGrowthInv μ (η t))) η K α β θ ν := by
  rcases h with ⟨hK, hα, hβ, hθ, hν, hidem, hcomm, hfwd, hbwd⟩
  set φ := fun u ↦ wholeLineGrowthInv μ (η u)
  have hφ : Monotone φ := fun u v huv ↦ (strictMonoOn_wholeLineGrowthInv hμ).monotoneOn
    (hη.pos u) (hη.pos v) (hη.strictMono.monotone huv)
  refine ⟨hK, hα, hβ, hθ, hν, fun t ↦ hidem (φ t), fun t s ↦ hcomm (φ t) (φ s),
    fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
  · simpa only [φ, rescaledWholeLineEvol_def, wholeLineGrowthInv_apply_inv hμ (hη.pos t),
      wholeLineGrowthInv_apply_inv hμ (hη.pos s), growthWeight_rescaled hμ hη] using
      hfwd (φ t) (φ s) (hφ hst)
  · simpa only [φ, rescaledWholeLineEvol_def, wholeLineGrowthInv_apply_inv hμ (hη.pos t),
      wholeLineGrowthInv_apply_inv hμ (hη.pos s), growthWeight_rescaled hμ hη] using
      hbwd (φ t) (φ s) (hφ hts)

/-- Pushforward of `HasTwoSidedMuDichotomyWith` along whole-line time rescaling. -/
theorem HasTwoSidedMuDichotomyWith.rescaledWholeLine {Φ : ℝ → ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E}
    {μ η : ℝ → ℝ} {K α β θ ν : ℝ} (h : HasTwoSidedMuDichotomyWith Φ P μ K α β θ ν)
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasTwoSidedMuDichotomyWith (rescaledWholeLineEvol Φ μ η)
      (fun t ↦ P (wholeLineGrowthInv μ (η t))) η K α β θ ν :=
  let hs := h.hasSlowTwoSidedMuDichotomyWith.rescaledWholeLine hμ hη
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩

private lemma rescaledWholeLineEvol_cancel (Φ : ℝ → ℝ → E →L[ℝ] E) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    rescaledWholeLineEvol (rescaledWholeLineEvol Φ μ η) η μ = Φ := by
  ext t s v; simp [rescaledWholeLineEvol_apply, wholeLineGrowthInv_apply_inv hη (hμ.pos t),
    wholeLineGrowthInv_apply_inv hη (hμ.pos s), wholeLineGrowthInv_inv_apply hμ]

/-- Equivalence of `HasTwoSidedMuDichotomy` under whole-line time rescaling. -/
theorem hasTwoSidedMuDichotomy_iff_rescaled {Φ : ℝ → ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasTwoSidedMuDichotomy Φ μ ↔ HasTwoSidedMuDichotomy (rescaledWholeLineEvol Φ μ η) η :=
  ⟨fun ⟨P, K, α, β, θ, ν, h⟩ ↦ ⟨_, K, α, β, θ, ν, h.rescaledWholeLine hμ hη⟩,
   fun ⟨P, K, α, β, θ, ν, h⟩ ↦ ⟨_, K, α, β, θ, ν, by
    simpa only [rescaledWholeLineEvol_cancel Φ hμ hη] using h.rescaledWholeLine hη hμ⟩⟩

/-- Equivalence of `HasUniformTwoSidedMuDichotomy` under whole-line time rescaling. -/
theorem hasUniformTwoSidedMuDichotomy_iff_rescaled {Φ : ℝ → ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasUniformTwoSidedMuDichotomy Φ μ ↔
      HasUniformTwoSidedMuDichotomy (rescaledWholeLineEvol Φ μ η) η :=
  ⟨fun ⟨P, K, α, β, h⟩ ↦ ⟨_, K, α, β, h.rescaledWholeLine hμ hη⟩,
   fun ⟨P, K, α, β, h⟩ ↦ ⟨_, K, α, β, by
    simpa only [rescaledWholeLineEvol_cancel Φ hμ hη] using h.rescaledWholeLine hη hμ⟩⟩

/-- Equivalence of `HasSlowTwoSidedMuDichotomy` under whole-line time rescaling. -/
theorem hasSlowTwoSidedMuDichotomy_iff_rescaled {Φ : ℝ → ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasSlowTwoSidedMuDichotomy Φ μ ↔ HasSlowTwoSidedMuDichotomy (rescaledWholeLineEvol Φ μ η) η :=
  ⟨fun ⟨P, K, α, β, θ, ν, h⟩ ↦ ⟨_, K, α, β, θ, ν, h.rescaledWholeLine hμ hη⟩,
   fun ⟨P, K, α, β, θ, ν, h⟩ ↦ ⟨_, K, α, β, θ, ν, by
    simpa only [rescaledWholeLineEvol_cancel Φ hμ hη] using h.rescaledWholeLine hη hμ⟩⟩

/-- An operator family commuting with an invertible whole-line evolution family is nonzero at some
time iff it is nonzero at all times. -/
theorem IsInvertibleWholeLineEvol.proj_ne_zero_iff {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {P : ℝ → E →L[ℝ] E}
    (hcomm : ∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) :
    (∃ s : ℝ, P s ≠ 0) ↔ ∀ s : ℝ, P s ≠ 0 := by
  refine ⟨fun ⟨s₀, hs₀⟩ s hs ↦ hs₀ ?_, fun h ↦ ⟨0, h 0⟩⟩
  have hc := congrArg (·.comp (Φ s s₀)) (hcomm s₀ s)
  rw [ContinuousLinearMap.comp_assoc, hΦ.comp_symm s₀ s, ContinuousLinearMap.comp_id, hs,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at hc; exact hc

/-- An operator family commuting with an invertible whole-line evolution family differs from
$\mathrm{Id}$ at some time iff it differs from $\mathrm{Id}$ at all times. -/
theorem IsInvertibleWholeLineEvol.proj_ne_id_iff {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {P : ℝ → E →L[ℝ] E}
    (hcomm : ∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) :
    (∃ s : ℝ, P s ≠ ContinuousLinearMap.id ℝ E) ↔ ∀ s : ℝ, P s ≠ ContinuousLinearMap.id ℝ E := by
  have hsub : ∀ s : ℝ, P s ≠ ContinuousLinearMap.id ℝ E ↔ ContinuousLinearMap.id ℝ E - P s ≠ 0 :=
    fun s ↦ not_congr ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩
  simp_rw [hsub]; exact hΦ.proj_ne_zero_iff fun t s ↦ by
    simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hcomm t s]
end Dichotomies

section NonuniformGrowth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided $(\mathrm{N}\mu, \varepsilon)$-bounded growth with constants $(K, a, \varepsilon)$. -/
def HasNonuniformMuGrowthWith (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (K a ε : ℝ) : Prop :=
  1 ≤ K ∧ 0 ≤ a ∧ 0 ≤ ε ∧ ∀ t s : ℝ, ‖Φ t s‖ ≤ K * growthRatioPower μ a t s * growthWeight μ ε s

lemma hasNonuniformMuGrowthWith_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (K a ε : ℝ) :
    HasNonuniformMuGrowthWith Φ μ K a ε = (1 ≤ K ∧ 0 ≤ a ∧ 0 ≤ ε ∧
      ∀ t s : ℝ, ‖Φ t s‖ ≤ K * growthRatioPower μ a t s * growthWeight μ ε s) := rfl

@[simp, grind =] lemma hasNonuniformMuGrowthWith_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {K a ε : ℝ} : HasNonuniformMuGrowthWith Φ μ K a ε ↔ 1 ≤ K ∧ 0 ≤ a ∧ 0 ≤ ε ∧
      ∀ t s : ℝ, ‖Φ t s‖ ≤ K * growthRatioPower μ a t s * growthWeight μ ε s := Iff.rfl

/-- Nonuniform $(\mathrm{N}\mu, \varepsilon)$-bounded growth of $\Phi$. -/
def HasNonuniformMuGrowth (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ K a : ℝ, HasNonuniformMuGrowthWith Φ μ K a ε

lemma hasNonuniformMuGrowth_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (ε : ℝ) :
    HasNonuniformMuGrowth Φ μ ε = ∃ K a : ℝ, HasNonuniformMuGrowthWith Φ μ K a ε := rfl

@[simp, grind =] lemma hasNonuniformMuGrowth_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {ε : ℝ} :
    HasNonuniformMuGrowth Φ μ ε ↔ ∃ K a : ℝ, HasNonuniformMuGrowthWith Φ μ K a ε := Iff.rfl

/-- Uniform $\mu$-bounded growth ($\varepsilon = 0$). -/
def HasUniformMuGrowth (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop := HasNonuniformMuGrowth Φ μ 0

lemma hasUniformMuGrowth_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasUniformMuGrowth Φ μ = HasNonuniformMuGrowth Φ μ 0 := rfl

@[simp, grind =] lemma hasUniformMuGrowth_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasUniformMuGrowth Φ μ ↔ ∃ K a : ℝ, HasNonuniformMuGrowthWith Φ μ K a 0 := Iff.rfl

/-- Monotonicity of `HasNonuniformMuGrowthWith` in $(K, a, \varepsilon)$ for any two-sided growth
rate $\mu$. -/
theorem HasNonuniformMuGrowthWith.mono {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K K' a a' ε ε' : ℝ}
    (h : HasNonuniformMuGrowthWith Φ μ K a ε) (hK : K ≤ K') (ha : a ≤ a') (hε : ε ≤ ε') :
    HasNonuniformMuGrowthWith Φ μ K' a' ε' := by
  rcases h with ⟨hK₀, ha₀, hε₀, hb⟩
  refine ⟨hK₀.trans hK, ha₀.trans ha, hε₀.trans hε, fun t s ↦ (hb t s).trans ?_⟩
  exact mul_le_mul (mul_le_mul hK (growthRatioPower_mono hμ ha t s)
    (growthRatioPower_pos hμ a t s).le (by linarith)) (growthWeight_mono hμ hε s)
    (growthWeight_pos hμ ε s).le (mul_nonneg (by linarith) (growthRatioPower_pos hμ a' t s).le)

/-- Pushforward of `HasNonuniformMuGrowthWith` along whole-line time rescaling. -/
theorem HasNonuniformMuGrowthWith.rescaledWholeLine {Φ : ℝ → ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ}
    {K a ε : ℝ} (h : HasNonuniformMuGrowthWith Φ μ K a ε)
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasNonuniformMuGrowthWith (rescaledWholeLineEvol Φ μ η) η K a ε :=
  ⟨h.1, h.2.1, h.2.2.1, fun t s ↦ by
    simpa only [rescaledWholeLineEvol_def, growthRatioPower_rescaled hμ hη,
      growthWeight_rescaled hμ hη] using
      h.2.2.2 (wholeLineGrowthInv μ (η t)) (wholeLineGrowthInv μ (η s))⟩

/-- Equivalence of `HasNonuniformMuGrowth` under whole-line time rescaling. -/
theorem hasNonuniformMuGrowth_iff_rescaled {Φ : ℝ → ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) {ε : ℝ} :
    HasNonuniformMuGrowth Φ μ ε ↔ HasNonuniformMuGrowth (rescaledWholeLineEvol Φ μ η) η ε :=
  ⟨fun ⟨K, a, h⟩ ↦ ⟨K, a, h.rescaledWholeLine hμ hη⟩, fun ⟨K, a, h⟩ ↦ ⟨K, a, by
    simpa only [rescaledWholeLineEvol_cancel Φ hμ hη] using h.rescaledWholeLine hη hμ⟩⟩

/-- Equivalence of `HasUniformMuGrowth` under whole-line time rescaling. -/
theorem hasUniformMuGrowth_iff_rescaled {Φ : ℝ → ℝ → E →L[ℝ] E} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasUniformMuGrowth Φ μ ↔ HasUniformMuGrowth (rescaledWholeLineEvol Φ μ η) η :=
  hasNonuniformMuGrowth_iff_rescaled hμ hη

/-- Stability of `HasNonuniformMuGrowthWith` under spectral shifts $\gamma$ for any two-sided
growth rate $\mu$. -/
theorem HasNonuniformMuGrowthWith.shifted {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K a ε : ℝ} (h : HasNonuniformMuGrowthWith Φ μ K a ε)
    (γ : ℝ) : HasNonuniformMuGrowthWith (shiftedEvol Φ μ γ) μ K (a + |γ|) ε := by
  rcases h with ⟨hK, ha, hε, hb⟩
  refine ⟨hK, add_nonneg ha (abs_nonneg γ), hε, fun t s ↦ ?_⟩
  rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg
    (Real.rpow_pos_of_pos (div_pos (hμ.pos t) (hμ.pos s)) _).le, growthRatioPower_add hμ]
  exact (mul_le_mul (rpow_neg_le_growthRatioPower_abs hμ γ t s) (hb t s) (norm_nonneg _)
    (growthRatioPower_pos hμ |γ| t s).le).trans_eq (by ring)

/-- Stability of `HasNonuniformMuGrowth` under spectral shifts $\gamma$ for any two-sided growth
rate $\mu$. -/
theorem HasNonuniformMuGrowth.shifted {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {ε : ℝ} (h : HasNonuniformMuGrowth Φ μ ε) (γ : ℝ) :
    HasNonuniformMuGrowth (shiftedEvol Φ μ γ) μ ε :=
  let ⟨K, a, ha⟩ := h; ⟨K, a + |γ|, ha.shifted hμ γ⟩
end NonuniformGrowth

section Spectra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar-shift relation relating `shiftedEvol` at shift $\gamma$ to shift $\gamma_0$ for any
two-sided growth rate $\mu$. -/
theorem shiftedEvol_eq_smul (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (γ γ₀ t s : ℝ) :
    shiftedEvol Φ μ γ t s = (μ t / μ s) ^ (γ₀ - γ) • shiftedEvol Φ μ γ₀ t s := by
  rw [shiftedEvol_def, shiftedEvol_def, smul_smul, ← Real.rpow_add (div_pos (hμ.pos t) (hμ.pos s))]
  congr 2; ring

/-- Diagonal identity `shiftedEvol Φ μ γ t t = Id` for any invertible whole-line evolution family
$\Phi$ and two-sided growth rate $\mu$. -/
theorem shiftedEvol_diag {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (γ t : ℝ) :
    shiftedEvol Φ μ γ t t = ContinuousLinearMap.id ℝ E := by
  simp [shiftedEvol_def, div_self (hμ.pos t).ne', hΦ.diag t]

/-- Cocycle composition law for `shiftedEvol` along any two-sided growth rate $\mu$ (requiring no
continuity of $\mu$). -/
theorem shiftedEvol_comp {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (γ t s r : ℝ) :
    (shiftedEvol Φ μ γ t s).comp (shiftedEvol Φ μ γ s r) = shiftedEvol Φ μ γ t r := by
  ext v
  have hm : (μ t / μ s) * (μ s / μ r) = μ t / μ r := by
    field_simp [(hμ.pos s).ne', (hμ.pos r).ne']
  simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, map_smul, smul_smul,
    hΦ.comp_apply t s r v]
  rw [mul_comm ((μ s / μ r) ^ (-γ)), ← Real.mul_rpow (div_pos (hμ.pos t) (hμ.pos s)).le
    (div_pos (hμ.pos s) (hμ.pos r)).le, hm]

/-- Inverse cocycle identity `(shiftedEvol Φ μ γ t s).comp (shiftedEvol Φ μ γ s t) = Id` for any
invertible whole-line evolution family $\Phi$ and two-sided growth rate $\mu$. -/
theorem shiftedEvol_comp_symm {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (γ t s : ℝ) :
    (shiftedEvol Φ μ γ t s).comp (shiftedEvol Φ μ γ s t) = ContinuousLinearMap.id ℝ E :=
  (shiftedEvol_comp hΦ hμ γ t s t).trans (shiftedEvol_diag hΦ hμ γ t)

lemma shiftedEvol_comp_symm_apply {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (γ t s : ℝ) (v : E) :
    shiftedEvol Φ μ γ t s (shiftedEvol Φ μ γ s t v) = v :=
  DFunLike.congr_fun (shiftedEvol_comp_symm hΦ hμ γ t s) v

/-- Preservation of `IsInvertibleWholeLineEvol` under $\mu$-weighted spectral shifts along any
continuous whole-line growth rate $\mu$. -/
theorem IsInvertibleWholeLineEvol.shifted_mu {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (γ : ℝ) :
    IsInvertibleWholeLineEvol (shiftedEvol Φ μ γ) := by
  refine isInvertibleWholeLineEvol_iff.mpr
    ⟨shiftedEvol_diag hΦ hμ.isTwoSidedGrowthRate γ,
     shiftedEvol_comp hΦ hμ.isTwoSidedGrowthRate γ, fun s v ↦ ?_⟩
  simp_rw [shiftedEvol_apply]
  exact (Continuous.rpow (hμ.continuous.div_const (μ s)) continuous_const fun t ↦
    Or.inl (div_pos (hμ.pos t) (hμ.pos s)).ne').smul (hΦ.continuous s v)

/-- If $\Phi$ is the linear ODE propagator of $x' = A(t) x$ and $\mu$ is a differentiable
two-sided growth rate, then `shiftedEvol Φ μ γ` is the linear ODE propagator of
$y' = (A(t) - \gamma (\mu'(t)/\mu(t)) \mathrm{Id}) y$. -/
theorem IsLinearODEEvol.shifted_mu {A : ℝ → E →L[ℝ] E} {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsLinearODEEvol A Φ) {μ : ℝ → ℝ} (hμ : IsDiffTwoSidedGrowthRate μ) (γ : ℝ) :
    IsLinearODEEvol (fun t ↦ A t - (γ * (deriv μ t / μ t)) • ContinuousLinearMap.id ℝ E)
      (shiftedEvol Φ μ γ) := by
  have hts := hμ.isTwoSidedGrowthRate
  refine isLinearODEEvol_iff.mpr
    ⟨fun t ↦ by simp [shiftedEvol_def, div_self (hts.pos t).ne', hΦ.diag t], fun t s ↦ ?_⟩
  have hlog : HasDerivAt (fun τ ↦ (Real.log (μ τ) - Real.log (μ s)) * (-γ))
      ((deriv μ t / μ t) * (-γ)) t :=
    ((hasDerivAt_log_comp_wholeLineGrowthRate hμ.isWholeLineGrowthRate
      hμ.differentiable t).sub_const (Real.log (μ s))).mul_const (-γ)
  have hcexp : ∀ τ : ℝ, (μ τ / μ s) ^ (-γ) = Real.exp ((Real.log (μ τ) - Real.log (μ s)) * (-γ)) :=
    fun τ ↦ by rw [Real.rpow_def_of_pos (div_pos (hts.pos τ) (hts.pos s)),
      Real.log_div (hts.pos τ).ne' (hts.pos s).ne']
  have hc : HasDerivAt (fun τ ↦ (μ τ / μ s) ^ (-γ))
      ((μ t / μ s) ^ (-γ) * ((deriv μ t / μ t) * (-γ))) t := by
    rw [funext hcexp, hcexp t]; exact hlog.exp
  simp_rw [shiftedEvol_def]; refine (hc.smul (hΦ.hasDerivAt_fst t s)).congr_deriv ?_
  ext x; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rw [smul_sub, smul_smul, sub_eq_add_neg,
    show (μ t / μ s) ^ (-γ) * (deriv μ t / μ t * -γ) =
      -((μ t / μ s) ^ (-γ) * (γ * (deriv μ t / μ t))) by ring, neg_smul]

/-- Two-sided nonuniform $\mu$-dichotomy spectrum $\Sigma_{\mathrm{NU},\mu}(\Phi)$. -/
def twoSidedNonuniformSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {γ : ℝ | ¬ HasTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ}

lemma twoSidedNonuniformSpectrum_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedNonuniformSpectrum Φ μ = {γ : ℝ | ¬ HasTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ} := rfl

@[simp, grind =] lemma mem_twoSidedNonuniformSpectrum_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ : ℝ} : γ ∈ twoSidedNonuniformSpectrum Φ μ ↔
      ¬ HasTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ := Iff.rfl

/-- Two-sided nonuniform $\mu$-dichotomy resolvent set $\rho_{\mathrm{NU},\mu}(\Phi)$. -/
def twoSidedNonuniformResolvent (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {γ : ℝ | HasTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ}

lemma twoSidedNonuniformResolvent_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedNonuniformResolvent Φ μ = {γ : ℝ | HasTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ} := rfl

@[simp, grind =] lemma mem_twoSidedNonuniformResolvent_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ : ℝ} : γ ∈ twoSidedNonuniformResolvent Φ μ ↔
      HasTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ := Iff.rfl

lemma twoSidedNonuniformResolvent_eq_compl (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedNonuniformResolvent Φ μ = (twoSidedNonuniformSpectrum Φ μ)ᶜ := by ext γ; simp

lemma twoSidedNonuniformSpectrum_eq_compl (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedNonuniformSpectrum Φ μ = (twoSidedNonuniformResolvent Φ μ)ᶜ := by ext γ; simp

/-- Two-sided uniform $\mu$-dichotomy spectrum $\Sigma_{\mathrm{U},\mu}(\Phi)$. -/
def twoSidedUniformSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {γ : ℝ | ¬ HasUniformTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ}

lemma twoSidedUniformSpectrum_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedUniformSpectrum Φ μ =
      {γ : ℝ | ¬ HasUniformTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ} := rfl

@[simp, grind =] lemma mem_twoSidedUniformSpectrum_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ : ℝ} : γ ∈ twoSidedUniformSpectrum Φ μ ↔
      ¬ HasUniformTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ := Iff.rfl

/-- Two-sided uniform $\mu$-dichotomy resolvent set $\rho_{\mathrm{U},\mu}(\Phi)$. -/
def twoSidedUniformResolvent (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {γ : ℝ | HasUniformTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ}

lemma twoSidedUniformResolvent_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedUniformResolvent Φ μ =
      {γ : ℝ | HasUniformTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ} := rfl

@[simp, grind =] lemma mem_twoSidedUniformResolvent_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ : ℝ} : γ ∈ twoSidedUniformResolvent Φ μ ↔
      HasUniformTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ := Iff.rfl

lemma twoSidedUniformResolvent_eq_compl (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedUniformResolvent Φ μ = (twoSidedUniformSpectrum Φ μ)ᶜ := by ext γ; simp

lemma twoSidedUniformSpectrum_eq_compl (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    twoSidedUniformSpectrum Φ μ = (twoSidedUniformResolvent Φ μ)ᶜ := by ext γ; simp

/-- Slow two-sided $\mu$-dichotomy spectrum $\Sigma_{\mathrm{SNU},\mu}(\Phi)$. -/
def slowNonuniformSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {γ : ℝ | ¬ HasSlowTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ}

lemma slowNonuniformSpectrum_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    slowNonuniformSpectrum Φ μ = {γ : ℝ | ¬ HasSlowTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ} := rfl

@[simp, grind =] lemma mem_slowNonuniformSpectrum_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ : ℝ} : γ ∈ slowNonuniformSpectrum Φ μ ↔
      ¬ HasSlowTwoSidedMuDichotomy (shiftedEvol Φ μ γ) μ := Iff.rfl

/-- Inclusion $\Sigma_{\mathrm{SNU},\mu}(\Phi) \subseteq \Sigma_{\mathrm{NU},\mu}(\Phi)$. -/
theorem slowNonuniformSpectrum_subset_twoSidedNonuniformSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) : slowNonuniformSpectrum Φ μ ⊆ twoSidedNonuniformSpectrum Φ μ :=
  fun _ h hnu ↦ h hnu.hasSlowTwoSidedMuDichotomy

/-- Inclusion $\Sigma_{\mathrm{NU},\mu}(\Phi) \subseteq \Sigma_{\mathrm{U},\mu}(\Phi)$. -/
theorem twoSidedNonuniformSpectrum_subset_twoSidedUniformSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) : twoSidedNonuniformSpectrum Φ μ ⊆ twoSidedUniformSpectrum Φ μ :=
  fun _ h hu ↦ h hu.hasTwoSidedMuDichotomy

/-- Inclusion $\rho_{\mathrm{U},\mu}(\Phi) \subseteq \rho_{\mathrm{NU},\mu}(\Phi)$. -/
theorem twoSidedUniformResolvent_subset_twoSidedNonuniformResolvent (Φ : ℝ → ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) : twoSidedUniformResolvent Φ μ ⊆ twoSidedNonuniformResolvent Φ μ :=
  fun _ hu ↦ hu.hasTwoSidedMuDichotomy

/-- Time-rescaling invariance of `twoSidedNonuniformSpectrum`. -/
theorem twoSidedNonuniformSpectrum_eq_rescaled (Φ : ℝ → ℝ → E →L[ℝ] E) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    twoSidedNonuniformSpectrum Φ μ = twoSidedNonuniformSpectrum (rescaledWholeLineEvol Φ μ η) η :=
  Set.ext fun γ ↦ by simp only [mem_twoSidedNonuniformSpectrum_iff,
    hasTwoSidedMuDichotomy_iff_rescaled hμ hη, shiftedEvol_rescaledWholeLine Φ hμ hη γ]

/-- Time-rescaling invariance of `twoSidedNonuniformResolvent`. -/
theorem twoSidedNonuniformResolvent_eq_rescaled (Φ : ℝ → ℝ → E →L[ℝ] E) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    twoSidedNonuniformResolvent Φ μ =
      twoSidedNonuniformResolvent (rescaledWholeLineEvol Φ μ η) η := by
  rw [twoSidedNonuniformResolvent_eq_compl, twoSidedNonuniformResolvent_eq_compl,
    twoSidedNonuniformSpectrum_eq_rescaled Φ hμ hη]

/-- Time-rescaling invariance of `twoSidedUniformSpectrum`. -/
theorem twoSidedUniformSpectrum_eq_rescaled (Φ : ℝ → ℝ → E →L[ℝ] E) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    twoSidedUniformSpectrum Φ μ = twoSidedUniformSpectrum (rescaledWholeLineEvol Φ μ η) η :=
  Set.ext fun γ ↦ by simp only [mem_twoSidedUniformSpectrum_iff,
    hasUniformTwoSidedMuDichotomy_iff_rescaled hμ hη, shiftedEvol_rescaledWholeLine Φ hμ hη γ]

/-- Time-rescaling invariance of `twoSidedUniformResolvent`. -/
theorem twoSidedUniformResolvent_eq_rescaled (Φ : ℝ → ℝ → E →L[ℝ] E) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    twoSidedUniformResolvent Φ μ = twoSidedUniformResolvent (rescaledWholeLineEvol Φ μ η) η :=
  Set.ext fun γ ↦ by simp only [mem_twoSidedUniformResolvent_iff,
    hasUniformTwoSidedMuDichotomy_iff_rescaled hμ hη, shiftedEvol_rescaledWholeLine Φ hμ hη γ]

/-- Time-rescaling invariance of `slowNonuniformSpectrum`. -/
theorem slowNonuniformSpectrum_eq_rescaled (Φ : ℝ → ℝ → E →L[ℝ] E) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    slowNonuniformSpectrum Φ μ = slowNonuniformSpectrum (rescaledWholeLineEvol Φ μ η) η :=
  Set.ext fun γ ↦ by simp only [mem_slowNonuniformSpectrum_iff,
    hasSlowTwoSidedMuDichotomy_iff_rescaled hμ hη, shiftedEvol_rescaledWholeLine Φ hμ hη γ]
end Spectra

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive witness: `expContractionEvol` satisfies `HasTwoSidedMuDichotomyWith` on $E$ with
$P(t) \equiv \mathrm{Id}$ and parameters $(1, -1, 1, 0, 0)$. -/
theorem hasTwoSidedMuDichotomyWith_expContractionEvol :
    HasTwoSidedMuDichotomyWith (expContractionEvol (X := E)) (fun _ ↦ ContinuousLinearMap.id ℝ E)
      Real.exp 1 (-1) 1 0 0 := by
  refine ⟨le_rfl, by norm_num, zero_lt_one, le_rfl, le_rfl, by norm_num, by norm_num,
    fun _ ↦ ContinuousLinearMap.id_comp _,
    fun _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
    fun t s _ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_id, expContractionEvol_def, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), growthWeight_zero_exp, mul_one, one_mul,
      ← Real.exp_sub, ← Real.exp_mul, mul_neg_one]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]; positivity

/-- Positive witness: `expContractionEvol` satisfies `HasUniformTwoSidedMuDichotomy` on $E$. -/
theorem hasUniformTwoSidedMuDichotomy_expContractionEvol :
    HasUniformTwoSidedMuDichotomy (expContractionEvol (X := E)) Real.exp :=
  ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, 1, -1, 1, hasTwoSidedMuDichotomyWith_expContractionEvol⟩

/-- Positive witness: `expContractionEvol` satisfies `HasNonuniformMuGrowthWith` on $E$ with
constants $(1, 1, 0)$. -/
theorem hasNonuniformMuGrowthWith_expContractionEvol :
    HasNonuniformMuGrowthWith (expContractionEvol (X := E)) Real.exp 1 1 0 := by
  refine ⟨le_rfl, zero_le_one, le_rfl, fun t s ↦ ?_⟩
  rw [expContractionEvol_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    growthRatioPower_exp, growthWeight_zero_exp, one_mul, one_mul, mul_one]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (Real.exp_le_exp.mpr (neg_le_abs (t - s)))

/-- Positive witness: `expContractionEvol` satisfies `HasUniformMuGrowth` on $E$. -/
theorem hasUniformMuGrowth_expContractionEvol :
    HasUniformMuGrowth (expContractionEvol (X := E)) Real.exp :=
  ⟨1, 1, hasNonuniformMuGrowthWith_expContractionEvol⟩

/-- Negative witness: on any nontrivial real normed space $E$, $\Phi(t, s) = \mathrm{Id}$ fails
`HasSlowTwoSidedMuDichotomy` for every two-sided growth rate $\mu$. -/
theorem not_hasSlowTwoSidedMuDichotomy_id [Nontrivial E] {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) :
    ¬ HasSlowTwoSidedMuDichotomy (fun _ _ ↦ ContinuousLinearMap.id ℝ E) μ := by
  rintro ⟨P, K, α, β, θ, ν, -, hα, hβ, -, -, -, -, hfwd, hbwd⟩
  have hP0 : P 0 = 0 := by
    have hbd : ∀ t ≥ 0, ‖P 0‖ ≤ K * Real.exp (Real.log (μ t) * α) := fun t ht ↦ by
      have hf := hfwd t 0 ht
      rwa [ContinuousLinearMap.id_comp, hμ.apply_zero, div_one, growthWeight_at_zero hμ, mul_one,
        Real.rpow_def_of_pos (hμ.pos t)] at hf
    have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (Real.log (μ t) * α)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hα
        (Real.tendsto_log_atTop.comp hμ.tendsto_atTop))).const_mul K
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hbd))
  have hId0 : ContinuousLinearMap.id ℝ E = 0 := by
    have hbd : ∀ t ≤ 0, ‖ContinuousLinearMap.id ℝ E‖ ≤ K * Real.exp (Real.log (μ t) * β) :=
      fun t ht ↦ by
        have hb := hbwd t 0 ht
        rwa [hP0, sub_zero, ContinuousLinearMap.id_comp, hμ.apply_zero, div_one,
          growthWeight_at_zero hμ, mul_one, Real.rpow_def_of_pos (hμ.pos t)] at hb
    have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (Real.log (μ t) * β)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hβ
        (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hμ.tendsto_atBot (Eventually.of_forall hμ.pos))))).const_mul K
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim ((eventually_le_atBot 0).mono hbd))
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (by simpa using DFunLike.congr_fun hId0 v)

/-- Negative witness: on any nontrivial real normed space $E$, $\Phi(t, s) = \mathrm{Id}$ fails
`HasTwoSidedMuDichotomy` for every two-sided growth rate $\mu$. -/
theorem not_hasTwoSidedMuDichotomy_id [Nontrivial E] {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    ¬ HasTwoSidedMuDichotomy (fun _ _ ↦ ContinuousLinearMap.id ℝ E) μ :=
  fun h ↦ not_hasSlowTwoSidedMuDichotomy_id hμ h.hasSlowTwoSidedMuDichotomy

/-- Negative witness: on any nontrivial real normed space $E$, $\Phi(t, s) = \mathrm{Id}$ fails
`HasUniformTwoSidedMuDichotomy` for every two-sided growth rate $\mu$. -/
theorem not_hasUniformTwoSidedMuDichotomy_id [Nontrivial E] {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) :
    ¬ HasUniformTwoSidedMuDichotomy (fun _ _ ↦ ContinuousLinearMap.id ℝ E) μ :=
  fun h ↦ not_hasTwoSidedMuDichotomy_id hμ h.hasTwoSidedMuDichotomy

/-- On any nontrivial real normed space $E$, $0 \in \Sigma_{\mathrm{NU},\mu}(\mathrm{Id})$ for
every two-sided growth rate $\mu$. -/
theorem zero_mem_twoSidedNonuniformSpectrum_id [Nontrivial E] {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) :
    (0 : ℝ) ∈ twoSidedNonuniformSpectrum (fun _ _ ↦ ContinuousLinearMap.id ℝ E) μ := by
  have heq : shiftedEvol (fun _ _ ↦ ContinuousLinearMap.id ℝ E) μ 0 =
      fun _ _ ↦ ContinuousLinearMap.id ℝ E := by ext t s v; simp [shiftedEvol_apply]
  simpa only [mem_twoSidedNonuniformSpectrum_iff, heq] using not_hasTwoSidedMuDichotomy_id hμ

/-- Negative witness for `HasNonuniformMuGrowth`: on any nontrivial real normed space $E$, the
super-exponential family $\Phi(t, s) = e^{t^2 - s^2} \mathrm{Id}$ fails
`HasNonuniformMuGrowth · Real.exp ε` for every $\varepsilon \in \mathbb{R}$. -/
theorem not_hasNonuniformMuGrowth_expSq [Nontrivial E] (ε : ℝ) :
    ¬ HasNonuniformMuGrowth
      (fun t s ↦ Real.exp (t ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ E) Real.exp ε := by
  rintro ⟨K, a, hK, -, -, hb⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set t : ℝ := max 1 (a + 1 + Real.log K)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 ≤ t := zero_le_one.trans ht1
  have hle_op := ContinuousLinearMap.le_opNorm
    (Real.exp (t ^ 2 - (0 : ℝ) ^ 2) • ContinuousLinearMap.id ℝ E) v
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hle_op
  have h2 := (le_of_mul_le_mul_right (by simpa using hle_op) (norm_pos_iff.mpr hv)).trans (hb t 0)
  rw [growthRatioPower_exp, sub_zero, abs_of_nonneg ht_pos, growthWeight_exp, abs_zero, mul_zero,
    Real.exp_zero, mul_one, ← Real.exp_log (zero_lt_one.trans_le hK), ← Real.exp_add,
    Real.exp_le_exp] at h2
  have hmul_t : (a + 1 + Real.log K) * t ≤ t ^ 2 := by
    simpa only [sq] using mul_le_mul_of_nonneg_right (le_max_right 1 _) ht_pos
  linarith [le_mul_of_one_le_right (Real.log_nonneg hK) ht1, zero_lt_one.trans_le ht1]
end Witnesses

end Dynamics
