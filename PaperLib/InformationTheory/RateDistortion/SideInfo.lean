module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RateDistortion.BitMeasures

/-!
# Classical and Multi-Distortion Side-Information Rate-Distortion Functions

Classical base-$2$ rate-distortion function `classicalRD` for general measurable spaces, together
with finite-alphabet multi-distortion side-information joint measures `sideInfoJointPMF`,
expected distortion `sideInfoDistortion`, and the side-information rate-distortion function
`sideInfoRD` (antitonicity and convexity in the distortion threshold vector).

## Main declarations

- `InformationTheory.classicalRD`, `InformationTheory.classicalRD_def`,
  `InformationTheory.classicalRD_anti`, `InformationTheory.classicalRD_convex`.
- `InformationTheory.sideInfoJointPMF`, `InformationTheory.sideInfoJointPMF_def`,
  `InformationTheory.sideInfoJointPMF_apply`, `InformationTheory.map_fst_snd_sideInfoJointPMF`,
  `InformationTheory.map_snd_sideInfoJointPMF`.
- `InformationTheory.sideInfoDistortion`, `InformationTheory.sideInfoDistortion_def`,
  `InformationTheory.sideInfoDistortion_nonneg`,
  `InformationTheory.sideInfoDistortion_channelMix`.
- `InformationTheory.sideInfoRD`, `InformationTheory.sideInfoRD_def`,
  `InformationTheory.sideInfoRD_anti`, `InformationTheory.sideInfoRD_convex`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section RateDistortionFunctions

/-- Classical rate-distortion function $R(X, d, \delta) \in [0, \infty]$ (in bits) of a random
variable `X : Ω → α` under `P` for distortion function `d : α → β → ℝ` at threshold `δ : ℝ`. -/
def classicalRD {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (P : Measure Ω) (d : α → β → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (π : Measure (α × β)), IsProbabilityMeasure π ∧
    π.fst = P.map X ∧ Integrable (Function.uncurry d) π ∧
    (∫ p, d p.1 p.2 ∂π) ≤ δ ∧ r = bitMutualInfo π}

/-- Definitional unfolding of `classicalRD`. -/
lemma classicalRD_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (P : Measure Ω) (d : α → β → ℝ) (δ : ℝ) :
    classicalRD X P d δ =
      sInf {r : ℝ≥0∞ | ∃ (π : Measure (α × β)), IsProbabilityMeasure π ∧
        π.fst = P.map X ∧ Integrable (Function.uncurry d) π ∧
        (∫ p, d p.1 p.2 ∂π) ≤ δ ∧ r = bitMutualInfo π} := by rfl

/-- Monotonicity (antitonicity) of `classicalRD` in the distortion threshold `δ`. -/
theorem classicalRD_anti {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (P : Measure Ω) (d : α → β → ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) :
    classicalRD X P d δ₂ ≤ classicalRD X P d δ₁ := by
  refine sInf_le_sInf ?_
  rintro r ⟨π, hprob, hfst, hint, hd, rfl⟩
  exact ⟨π, hprob, hfst, hint, hd.trans hδ, rfl⟩

private lemma sInf_le_add_of_forall_mem {S S₁ S₂ : Set ℝ≥0∞} {a b : ℝ≥0} (hab : a + b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hpair : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, sInf S ≤ (a : ℝ≥0∞) * r₁ + (b : ℝ≥0∞) * r₂) :
    sInf S ≤ (a : ℝ≥0∞) * sInf S₁ + (b : ℝ≥0∞) * sInf S₂ := by
  rcases eq_or_ne (sInf S₁) ⊤ with htop₁ | hfin₁
  · rw [htop₁, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha), top_add]
    exact le_top
  rcases eq_or_ne (sInf S₂) ⊤ with htop₂ | hfin₂
  · rw [htop₂, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb), add_top]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt₁ : sInf S₁ < sInf S₁ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hfin₁ (ENNReal.coe_ne_zero.mpr hε.ne')
  have hlt₂ : sInf S₂ < sInf S₂ + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hfin₂ (ENNReal.coe_ne_zero.mpr hε.ne')
  obtain ⟨r₁, hr₁, hle₁⟩ := sInf_lt_iff.mp hlt₁
  obtain ⟨r₂, hr₂, hle₂⟩ := sInf_lt_iff.mp hlt₂
  calc sInf S ≤ (a : ℝ≥0∞) * r₁ + (b : ℝ≥0∞) * r₂ := hpair r₁ hr₁ r₂ hr₂
    _ ≤ (a : ℝ≥0∞) * (sInf S₁ + ε) + (b : ℝ≥0∞) * (sInf S₂ + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hle₁.le bot_le)
        (mul_le_mul_of_nonneg_left hle₂.le bot_le)
    _ = (a : ℝ≥0∞) * sInf S₁ + (b : ℝ≥0∞) * sInf S₂ + ((a : ℝ≥0∞) + b) * ε := by ring
    _ = (a : ℝ≥0∞) * sInf S₁ + (b : ℝ≥0∞) * sInf S₂ + ε := by
      rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- Convexity of `classicalRD` in the distortion threshold `δ`:
$R(X, d, a \delta_1 + b \delta_2) \le a R(X, d, \delta_1) + b R(X, d, \delta_2)$ for $a + b = 1$. -/
theorem classicalRD_convex {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {a b : ℝ≥0} (hab : a + b = 1) (X : Ω → α) (P : Measure Ω)
    (d : α → β → ℝ) (δ₁ δ₂ : ℝ) :
    classicalRD X P d ((a : ℝ) * δ₁ + (b : ℝ) * δ₂) ≤
      (a : ℝ≥0∞) * classicalRD X P d δ₁ + (b : ℝ≥0∞) * classicalRD X P d δ₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  rw [classicalRD_def, classicalRD_def, classicalRD_def]
  refine sInf_le_add_of_forall_mem hab ha hb ?_
  rintro _ ⟨π₁, hprob₁, hfst₁, hint₁, hd₁, rfl⟩ _ ⟨π₂, hprob₂, hfst₂, hint₂, hd₂, rfl⟩
  let π : Measure (α × β) := (a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂
  have hprob : IsProbabilityMeasure π := ⟨by
    simp only [π, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  have hfst : π.fst = P.map X := by
    have hfst₁' : π₁.map Prod.fst = P.map X := hfst₁
    have hfst₂' : π₂.map Prod.fst = P.map X := hfst₂
    change ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂).map Prod.fst = P.map X
    rw [Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, hfst₁', hfst₂', ← add_smul,
      ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]
  have hint : Integrable (Function.uncurry d) π :=
    (hint₁.smul_measure ENNReal.coe_ne_top).add_measure (hint₂.smul_measure ENNReal.coe_ne_top)
  have hd : (∫ p, d p.1 p.2 ∂π) ≤ (a : ℝ) * δ₁ + (b : ℝ) * δ₂ := by
    change (∫ p, Function.uncurry d p ∂π) ≤ _
    rw [integral_add_measure (hint₁.smul_measure ENNReal.coe_ne_top)
      (hint₂.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.coe_toReal]
    exact add_le_add (mul_le_mul_of_nonneg_left hd₁ a.val_nonneg)
        (mul_le_mul_of_nonneg_left hd₂ b.val_nonneg)
  have hmem : bitMutualInfo π ∈ {r : ℝ≥0∞ | ∃ (π' : Measure (α × β)), IsProbabilityMeasure π' ∧
      π'.fst = P.map X ∧ Integrable (Function.uncurry d) π' ∧
      (∫ p, d p.1 p.2 ∂π') ≤ (a : ℝ) * δ₁ + (b : ℝ) * δ₂ ∧ r = bitMutualInfo π'} :=
    ⟨π, hprob, hfst, hint, hd, rfl⟩
  exact (sInf_le hmem).trans (bitMutualInfo_smul_add_smul_le hab (hfst₁.trans hfst₂.symm))

/-- Joint probability mass function $p_{S, X} \ltimes W$ on `S × X × Xhat` induced by
`pSX : PMF (S × X)` and test channel `W : DiscreteChannel X Xhat`. -/
def sideInfoJointPMF {S X Xhat : Type*} (pSX : PMF (S × X))
    (W : DiscreteChannel X Xhat) : PMF (S × X × Xhat) :=
  pSX.bind fun p ↦ (W p.2).map fun xhat ↦ (p.1, p.2, xhat)

/-- Definitional unfolding of `sideInfoJointPMF`. -/
lemma sideInfoJointPMF_def {S X Xhat : Type*} (pSX : PMF (S × X))
    (W : DiscreteChannel X Xhat) :
    sideInfoJointPMF pSX W = pSX.bind fun p ↦ (W p.2).map fun xhat ↦ (p.1, p.2, xhat) := by rfl

/-- Pointwise evaluation of `sideInfoJointPMF pSX W` at `(s, x, xhat)`. -/
@[simp, grind =]
theorem sideInfoJointPMF_apply {S X Xhat : Type*} (pSX : PMF (S × X))
    (W : DiscreteChannel X Xhat) (s : S) (x : X) (xhat : Xhat) :
    sideInfoJointPMF pSX W (s, x, xhat) = pSX (s, x) * W x xhat := by
  classical
  rw [sideInfoJointPMF_def, PMF.bind_apply, tsum_eq_single (s, x)]
  · rw [PMF.map_apply, tsum_eq_single xhat]
    · simp
    · intro xhat' hxhat'; simp [hxhat'.symm]
  · rintro ⟨s', x'⟩ hne
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun xhat' ↦ ?_, mul_zero]
    split_ifs with heq
    · simp only [Prod.mk.injEq] at heq
      exact False.elim (hne (Prod.ext heq.1.symm heq.2.1.symm))
    · rfl

/-- `(S, X)`-marginal of `sideInfoJointPMF pSX W` equals `pSX`. -/
@[simp, grind =]
theorem map_fst_snd_sideInfoJointPMF {S X Xhat : Type*} (pSX : PMF (S × X))
    (W : DiscreteChannel X Xhat) :
    (sideInfoJointPMF pSX W).map (fun t ↦ (t.1, t.2.1)) = pSX := by
  rw [sideInfoJointPMF_def, PMF.map_bind]
  have hrow : (fun p : S × X ↦ ((W p.2).map fun xhat ↦ (p.1, p.2, xhat)).map
      fun t : S × X × Xhat ↦ (t.1, t.2.1)) = PMF.pure := funext fun p ↦ by
    rw [PMF.map_comp,
      show ((fun t : S × X × Xhat ↦ (t.1, t.2.1)) ∘ fun xhat ↦ (p.1, p.2, xhat)) =
        Function.const Xhat p from rfl, PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- `(X, Xhat)`-marginal of `sideInfoJointPMF pSX W` equals
`channelJointPMF (pSX.map Prod.snd) W`. -/
@[simp, grind =]
theorem map_snd_sideInfoJointPMF {S X Xhat : Type*} (pSX : PMF (S × X))
    (W : DiscreteChannel X Xhat) :
    (sideInfoJointPMF pSX W).map Prod.snd = channelJointPMF (pSX.map Prod.snd) W := by
  rw [sideInfoJointPMF_def, PMF.map_bind, channelJointPMF_def, PMF.bind_map]
  refine congrArg (pSX.bind ·) (funext fun p ↦ ?_)
  rw [PMF.map_comp]
  rfl

/-- Expected distortion $\mathbb{E}_{p_{S, X} \ltimes W}[d(S, X, \hat{X})]$ on finite alphabets. -/
def sideInfoDistortion {S X Xhat : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) (d : S → X → Xhat → ℝ) : ℝ :=
  ∑ s : S, ∑ x : X, ∑ xhat : Xhat, (pSX (s, x)).toReal * (W x xhat).toReal * d s x xhat

/-- Definitional unfolding of `sideInfoDistortion`. -/
lemma sideInfoDistortion_def {S X Xhat : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) (d : S → X → Xhat → ℝ) :
    sideInfoDistortion pSX W d =
      ∑ s : S, ∑ x : X, ∑ xhat : Xhat,
        (pSX (s, x)).toReal * (W x xhat).toReal * d s x xhat := by rfl

/-- Nonnegativity of `sideInfoDistortion` for nonnegative distortion functions `d`. -/
theorem sideInfoDistortion_nonneg {S X Xhat : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) {d : S → X → Xhat → ℝ}
    (hd : ∀ s x xhat, 0 ≤ d s x xhat) :
    0 ≤ sideInfoDistortion pSX W d := by
  rw [sideInfoDistortion_def]
  exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun xhat _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd s x xhat)

/-- Linearity of `sideInfoDistortion` under convex channel mixtures `channelMix`. -/
theorem sideInfoDistortion_channelMix {S X Xhat : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    {a b : ℝ≥0} (hab : a + b = 1) (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Xhat)
    (d : S → X → Xhat → ℝ) :
    sideInfoDistortion pSX (channelMix hab W₁ W₂) d =
      (a : ℝ) * sideInfoDistortion pSX W₁ d + (b : ℝ) * sideInfoDistortion pSX W₂ d := by
  simp only [sideInfoDistortion_def, channelMix_apply, PMF.mix_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun xhat _ ↦ ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₁ x).apply_ne_top xhat))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W₂ x).apply_ne_top xhat)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  ring

/-- Single-letter multi-distortion side-information rate-distortion function
$R_{\mathrm{SI}}(p_{S, X}, d, D) \in [0, \infty]$ (in bits) on finite alphabets. -/
def sideInfoRD {S X Xhat Λ : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (W : DiscreteChannel X Xhat),
    (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
    r = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)}

/-- Definitional unfolding of `sideInfoRD`. -/
lemma sideInfoRD_def {S X Xhat Λ : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) :
    sideInfoRD pSX d D =
      sInf {r : ℝ≥0∞ | ∃ (W : DiscreteChannel X Xhat),
        (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
        r = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)} := by rfl

/-- Monotonicity (antitonicity) of `sideInfoRD` in the distortion threshold vector `D`. -/
theorem sideInfoRD_anti {S X Xhat Λ : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) {D₁ D₂ : Λ → ℝ} (hD : ∀ l, D₁ l ≤ D₂ l) :
    sideInfoRD pSX d D₂ ≤ sideInfoRD pSX d D₁ := by
  refine sInf_le_sInf ?_
  rintro r ⟨W, hd, rfl⟩
  exact ⟨W, fun l ↦ (hd l).trans (hD l), rfl⟩

/-- Convexity of `sideInfoRD` in the distortion threshold vector `D`:
$R_{\mathrm{SI}}(p_{S, X}, d, a D_1 + b D_2) \le a R_{\mathrm{SI}}(p_{S, X}, d, D_1) +
b R_{\mathrm{SI}}(p_{S, X}, d, D_2)$
for $a + b = 1$. -/
theorem sideInfoRD_convex {S X Xhat Λ : Type*} [Fintype S] [Fintype X] [Fintype Xhat]
    {a b : ℝ≥0} (hab : a + b = 1) (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ)
    (D₁ D₂ : Λ → ℝ) :
    sideInfoRD pSX d (fun l ↦ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l) ≤
      (a : ℝ≥0∞) * sideInfoRD pSX d D₁ + (b : ℝ≥0∞) * sideInfoRD pSX d D₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  rw [sideInfoRD_def, sideInfoRD_def, sideInfoRD_def]
  refine sInf_le_add_of_forall_mem hab ha hb ?_
  rintro _ ⟨W₁, hd₁, rfl⟩ _ ⟨W₂, hd₂, rfl⟩
  let W : DiscreteChannel X Xhat := channelMix hab W₁ W₂
  have hd : ∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l := by
    intro l
    rw [sideInfoDistortion_channelMix]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd₁ l) a.val_nonneg)
      (mul_le_mul_of_nonneg_left (hd₂ l) b.val_nonneg)
  have hmi : ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W) ≤
      (a : ℝ≥0∞) * ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W₁) +
        (b : ℝ≥0∞) * ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W₂) := by
    have hle := channelMutualInfo_channelMix_le hab (pSX.map Prod.snd) W₁ W₂
    have hnn₁ : 0 ≤ channelMutualInfo (pSX.map Prod.snd) W₁ := channelMutualInfo_nonneg _ _
    have hnn₂ : 0 ≤ channelMutualInfo (pSX.map Prod.snd) W₂ := channelMutualInfo_nonneg _ _
    calc ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)
        ≤ ENNReal.ofReal ((a : ℝ) * channelMutualInfo (pSX.map Prod.snd) W₁ +
            (b : ℝ) * channelMutualInfo (pSX.map Prod.snd) W₂) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal ((a : ℝ) * channelMutualInfo (pSX.map Prod.snd) W₁) +
            ENNReal.ofReal ((b : ℝ) * channelMutualInfo (pSX.map Prod.snd) W₂) :=
          ENNReal.ofReal_add (mul_nonneg a.val_nonneg hnn₁) (mul_nonneg b.val_nonneg hnn₂)
      _ = (a : ℝ≥0∞) * ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W₁) +
            (b : ℝ≥0∞) * ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W₂) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_mul (NNReal.coe_nonneg b),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hmem : ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W) ∈
      {r : ℝ≥0∞ | ∃ (W' : DiscreteChannel X Xhat),
        (∀ l : Λ, sideInfoDistortion pSX W' (d l) ≤ (a : ℝ) * D₁ l + (b : ℝ) * D₂ l) ∧
        r = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W')} :=
    ⟨W, hd, rfl⟩
  exact (sInf_le hmem).trans hmi

end RateDistortionFunctions

end InformationTheory

end
