module

public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import PaperLib.Probability.SkorokhodSpace.TimeReversal
public import PaperLib.Probability.SkorokhodSpace.UnitInterval

/-!
# Oscillation Modulus, Jump Counts, and $J_1$ Perturbation Bounds on $\mathcal{D}[0, 1]$

This module develops the uniform oscillation modulus, jump functional and thresholded jump sets,
Borel measurability of jump counts, an additive $J_1$-perturbation inequality, and $J_1$
jump-stability matching bounds on `ProbabilityTheory.SkorokhodD01` ($\mathcal{D}[0, 1]$).

## Main declarations

- **Cylindrical measurability and uniform supremum helpers**:
  `ProbabilityTheory.SkorokhodD01.measurable_of_eval`,
  `ProbabilityTheory.SkorokhodD01.iSup_abs_sub_bddAbove`,
  `ProbabilityTheory.SkorokhodD01.abs_sub_le_iSup_abs_sub`,
  `ProbabilityTheory.SkorokhodD01.iSup_abs_sub_nonneg`.
- **Oscillation modulus on $\mathcal{D}[0, 1]$**:
  `ProbabilityTheory.SkorokhodD01.oscillation`,
  `ProbabilityTheory.SkorokhodD01.oscillation_of_nonpos`,
  `ProbabilityTheory.SkorokhodD01.oscillation_const`,
  `ProbabilityTheory.SkorokhodD01.oscillation_mono`,
  `ProbabilityTheory.SkorokhodD01.oscillation_neg`,
  `ProbabilityTheory.SkorokhodD01.oscillation_add_le`,
  `ProbabilityTheory.SkorokhodD01.oscillation_smul`,
  `ProbabilityTheory.SkorokhodD01.abs_sub_le_oscillation`,
  `ProbabilityTheory.SkorokhodD01.oscillation_le_iff`,
  `ProbabilityTheory.SkorokhodD01.oscillation_rescaled_le`,
  `ProbabilityTheory.SkorokhodD01.oscillation_comp_le`.
- **Additive $J_1$ perturbation bound**:
  `ProbabilityTheory.skorokhodJ1Dist_add_le`,
  `ProbabilityTheory.SkorokhodD01.dist_add_le`.
- **Jump functional, thresholded jump sets, and Borel measurability**:
  `ProbabilityTheory.SkorokhodD01.jump`, `ProbabilityTheory.SkorokhodD01.jumpSetGt`,
  `ProbabilityTheory.SkorokhodD01.finite_jumpSetGt`,
  `ProbabilityTheory.SkorokhodD01.jumpFinsetGt`,
  `ProbabilityTheory.SkorokhodD01.jumpCountGt`,
  `ProbabilityTheory.SkorokhodD01.measurable_jumpCountGt`.
- **$J_1$ jump stability and injective matching**:
  `ProbabilityTheory.exists_inj_jumpFinsetGt_of_skorokhodJ1Dist_le`,
  `ProbabilityTheory.jumpCountGt_le_of_skorokhodJ1Dist_le`,
  `ProbabilityTheory.jumpCountGt_sandwich_of_skorokhodJ1Dist_le`.
- **Non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.SkorokhodD01.stepHalf`,
  `ProbabilityTheory.SkorokhodD01.stepHalf_jump_half`,
  `ProbabilityTheory.SkorokhodD01.stepHalf_jumpCountGt_half`,
  `ProbabilityTheory.SkorokhodD01.stepHalf_jumpCountGt_one`,
  `ProbabilityTheory.SkorokhodD01.stepHalf_oscillation_of_pos`,
  `ProbabilityTheory.SkorokhodD01.exists_infinite_jumpSetGt_zero`.

## References

* Viktor Khamzin, Mikhail Lifshits, *Estimates of $mm$-entropy of a stable Lévy process*,
  arXiv:2605.28204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace SkorokhodD01

/-! ### Part 1: Cylindrical Measurability Criterion and Uniform Supremum Helpers -/

section CylindricalAndSup

/-- A map into `SkorokhodD01` is Borel measurable whenever every coordinate evaluation
$\omega \mapsto X(\omega)(t)$ ($t \in [0, 1]$) is measurable. -/
theorem measurable_of_eval {Ω : Type*} [MeasurableSpace Ω] {X : Ω → SkorokhodD01}
    (h : ∀ t : I, Measurable (fun ω ↦ X ω t)) : Measurable X := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    rw [show instMeasurableSpace = cylindricalMeasurableSpace from
      instMeasurableSpace_eq_cylindricalMeasurableSpace, cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact h t

/-- For any $f, g \in \mathcal{D}[0, 1]$, the set of pointwise differences $|f(t) - g(t)|$ is
bounded above. -/
lemma iSup_abs_sub_bddAbove (f g : SkorokhodD01) :
    BddAbove (Set.range fun t : I ↦ |f t - g t|) :=
  bddAbove_range_abs_sub_comp f g id

/-- Pointwise bound $|f(t) - g(t)| \le \sup_{s \in [0, 1]} |f(s) - g(s)|$. -/
lemma abs_sub_le_iSup_abs_sub (f g : SkorokhodD01) (t : I) :
    |f t - g t| ≤ ⨆ s : I, |f s - g s| :=
  le_ciSup (iSup_abs_sub_bddAbove f g) t

/-- The uniform distance $\sup_{t \in [0, 1]} |f(t) - g(t)|$ on `SkorokhodD01` is non-negative. -/
lemma iSup_abs_sub_nonneg (f g : SkorokhodD01) :
    0 ≤ ⨆ t : I, |f t - g t| :=
  (abs_nonneg _).trans (abs_sub_le_iSup_abs_sub f g 0)

end CylindricalAndSup

/-! ### Part 2: Oscillation Modulus on $\mathcal{D}[0, 1]$ -/

section Oscillation

/-- Uniform oscillation modulus of $f \in \mathcal{D}[0, 1]$ at scale $\Delta \in \mathbb{R}$,
defined as $\sup \{ |f(s) - f(t)| \mid s, t \in [0, 1],\, |s - t| \le \max(0, \Delta) \}$. -/
noncomputable def oscillation (f : SkorokhodD01) (Δ : ℝ) : ℝ :=
  sSup ((fun p : I × I ↦ |f p.1 - f p.2|) '' {p : I × I | dist p.1 p.2 ≤ max 0 Δ})

lemma oscillation_def (f : SkorokhodD01) (Δ : ℝ) :
    f.oscillation Δ =
      sSup ((fun p : I × I ↦ |f p.1 - f p.2|) '' {p : I × I | dist p.1 p.2 ≤ max 0 Δ}) := rfl

private lemma bddAbove_oscillation (f : SkorokhodD01) (Δ : ℝ) :
    BddAbove ((fun p : I × I ↦ |f p.1 - f p.2|) '' {p : I × I | dist p.1 p.2 ≤ max 0 Δ}) := by
  rcases f.isCadlag.exists_abs_le with ⟨B, hB⟩
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  linarith [abs_sub (f p.1) (f p.2), hB p.1, hB p.2]

private lemma nonempty_oscillation (f : SkorokhodD01) (Δ : ℝ) :
    ((fun p : I × I ↦ |f p.1 - f p.2|) '' {p : I × I | dist p.1 p.2 ≤ max 0 Δ}).Nonempty :=
  ⟨|f 0 - f 0|, (0, 0), by simp, rfl⟩

/-- The oscillation modulus `f.oscillation Δ` is always non-negative. -/
lemma oscillation_nonneg (f : SkorokhodD01) (Δ : ℝ) : 0 ≤ f.oscillation Δ := by
  have hmem : (0 : ℝ) ∈
      (fun p : I × I ↦ |f p.1 - f p.2|) '' {p : I × I | dist p.1 p.2 ≤ max 0 Δ} :=
    ⟨(0, 0), by simp, by simp⟩
  exact le_csSup (bddAbove_oscillation f Δ) hmem

/-- For $\Delta \le 0$, the oscillation modulus `f.oscillation Δ` vanishes. -/
@[simp, grind =]
lemma oscillation_of_nonpos (f : SkorokhodD01) {Δ : ℝ} (hΔ : Δ ≤ 0) :
    f.oscillation Δ = 0 := by
  refine le_antisymm ?_ (oscillation_nonneg f Δ)
  rw [oscillation_def]
  refine csSup_le (nonempty_oscillation f Δ) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [max_eq_left hΔ] at hp
  have heq : p.1 = p.2 := dist_le_zero.mp hp
  simp [heq]

/-- The oscillation modulus at scale $0$ vanishes. -/
lemma oscillation_zero (f : SkorokhodD01) : f.oscillation 0 = 0 :=
  f.oscillation_of_nonpos le_rfl

/-- Constant paths have zero oscillation modulus at every scale. -/
@[simp, grind =]
lemma oscillation_const (c Δ : ℝ) : (const c).oscillation Δ = 0 := by
  refine le_antisymm ?_ (oscillation_nonneg (const c) Δ)
  rw [oscillation_def]
  exact csSup_le (nonempty_oscillation (const c) Δ) (by rintro _ ⟨_, _, rfl⟩; simp)

/-- The zero path has zero oscillation modulus at every scale. -/
@[simp, grind =]
lemma zero_oscillation (Δ : ℝ) : (0 : SkorokhodD01).oscillation Δ = 0 :=
  oscillation_const 0 Δ

/-- Monotonicity of `f.oscillation Δ` in the scale parameter $\Delta$. -/
lemma oscillation_mono (f : SkorokhodD01) {Δ₁ Δ₂ : ℝ} (h : Δ₁ ≤ Δ₂) :
    f.oscillation Δ₁ ≤ f.oscillation Δ₂ := by
  refine csSup_le_csSup (bddAbove_oscillation f Δ₂) (nonempty_oscillation f Δ₁) ?_
  exact Set.image_mono fun _ hp ↦ le_trans hp (max_le_max le_rfl h)

/-- Negation invariance of the oscillation modulus. -/
@[simp]
lemma oscillation_neg (f : SkorokhodD01) (Δ : ℝ) : (-f).oscillation Δ = f.oscillation Δ := by
  simp only [oscillation_def, neg_apply]
  congr 1; ext r; simp only [mem_image, mem_ofPred_eq]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by
    rw [show -f p.1 - -f p.2 = -(f p.1 - f p.2) by ring, abs_neg]

/-- Subadditivity of the oscillation modulus under pointwise addition. -/
lemma oscillation_add_le (f g : SkorokhodD01) (Δ : ℝ) :
    (f + g).oscillation Δ ≤ f.oscillation Δ + g.oscillation Δ := by
  rw [oscillation_def]
  refine csSup_le (nonempty_oscillation (f + g) Δ) ?_
  rintro _ ⟨p, hp, rfl⟩
  have hf : |f p.1 - f p.2| ≤ f.oscillation Δ :=
    le_csSup (bddAbove_oscillation f Δ) ⟨p, hp, rfl⟩
  have hg : |g p.1 - g p.2| ≤ g.oscillation Δ :=
    le_csSup (bddAbove_oscillation g Δ) ⟨p, hp, rfl⟩
  change |(f p.1 + g p.1) - (f p.2 + g p.2)| ≤ f.oscillation Δ + g.oscillation Δ
  rw [show (f p.1 + g p.1) - (f p.2 + g p.2) = (f p.1 - f p.2) + (g p.1 - g p.2) by ring]
  linarith [abs_add_le (f p.1 - f p.2) (g p.1 - g p.2)]

/-- Subadditivity of the oscillation modulus under pointwise subtraction. -/
lemma oscillation_sub_le (f g : SkorokhodD01) (Δ : ℝ) :
    (f - g).oscillation Δ ≤ f.oscillation Δ + g.oscillation Δ := by
  simpa [sub_eq_add_neg, oscillation_neg] using oscillation_add_le f (-g) Δ

/-- Positive homogeneity of the oscillation modulus under scalar multiplication. -/
@[simp]
lemma oscillation_smul (c : ℝ) (f : SkorokhodD01) (Δ : ℝ) :
    (c • f).oscillation Δ = |c| * f.oscillation Δ := by
  refine le_antisymm ?_ ?_
  · rw [oscillation_def]
    refine csSup_le (nonempty_oscillation (c • f) Δ) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hf : |f p.1 - f p.2| ≤ f.oscillation Δ :=
      le_csSup (bddAbove_oscillation f Δ) ⟨p, hp, rfl⟩
    change |c * f p.1 - c * f p.2| ≤ |c| * f.oscillation Δ
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
    · rw [← hc0, zero_mul]; exact oscillation_nonneg _ _
    · rw [← le_div_iff₀' hc_pos, oscillation_def]
      refine csSup_le (nonempty_oscillation f Δ) ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [le_div_iff₀' hc_pos, mul_comm]
      have hcf : |(c • f) p.1 - (c • f) p.2| ≤ (c • f).oscillation Δ :=
        le_csSup (bddAbove_oscillation (c • f) Δ) ⟨p, hp, rfl⟩
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul] at hcf
      change |f p.1 - f p.2| * |c| ≤ (c • f).oscillation Δ
      rw [mul_comm]
      exact hcf

/-- Pointwise increment bound $|f(s) - f(t)| \le \mathrm{oscillation}(f, \Delta)$ whenever
$\mathrm{dist}(s, t) \le \Delta$ and $0 \le \Delta$. -/
lemma abs_sub_le_oscillation (f : SkorokhodD01) {Δ : ℝ} (hΔ : 0 ≤ Δ) {s t : I}
    (hst : dist s t ≤ Δ) : |f s - f t| ≤ f.oscillation Δ := by
  rw [oscillation_def]
  exact le_csSup (bddAbove_oscillation f Δ) ⟨(s, t), by simpa [max_eq_right hΔ] using hst, rfl⟩

/-- Characterization of upper bounds on the oscillation modulus `f.oscillation Δ`. -/
lemma oscillation_le_iff (f : SkorokhodD01) {Δ C : ℝ} (hΔ : 0 ≤ Δ) :
    f.oscillation Δ ≤ C ↔ ∀ s t : I, dist s t ≤ Δ → |f s - f t| ≤ C := by
  constructor
  · intro h s t hst
    exact (f.abs_sub_le_oscillation hΔ hst).trans h
  · intro h
    rw [oscillation_def]
    refine csSup_le (nonempty_oscillation f Δ) ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [max_eq_right hΔ] at hp
    exact h p.1 p.2 hp

/-- Oscillation bound for a rescaled path $g(t) = c \, h(\varphi(t))$ where $\varphi : [0, 1] \to
\mathbb{R}$ maps $\Delta$-close points into $\Delta'$-close points. -/
lemma oscillation_rescaled_le {g : SkorokhodD01} {h : ℝ → ℝ} {φ : I → ℝ} {c Δ Δ' C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ t : I, g t = c * h (φ t))
    (hφ : ∀ s t : I, dist s t ≤ Δ → |φ s - φ t| ≤ Δ')
    (hh : ∀ u v : ℝ, |u - v| ≤ Δ' → |h u - h v| ≤ C) :
    g.oscillation Δ ≤ |c| * C := by
  by_cases hΔ : Δ ≤ 0
  · rw [g.oscillation_of_nonpos hΔ]; exact mul_nonneg (abs_nonneg c) hC
  · have hΔ_pos : 0 ≤ Δ := le_of_not_ge hΔ
    refine (g.oscillation_le_iff hΔ_pos).mpr fun s t hst ↦ ?_
    rw [hg s, hg t, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hh (φ s) (φ t) (hφ s t hst)) (abs_nonneg c)

/-- Oscillation bound for a rescaled path $g(t) = c \, h(\varphi(t))$ with $\varphi : [0, 1] \to
[0, 1]$ and $h \in \mathcal{D}[0, 1]$. -/
lemma oscillation_comp_le {g h : SkorokhodD01} {φ : I → I} {c Δ Δ' : ℝ} (hΔ' : 0 ≤ Δ')
    (hg : ∀ t : I, g t = c * h (φ t))
    (hφ : ∀ s t : I, dist s t ≤ Δ → dist (φ s) (φ t) ≤ Δ') :
    g.oscillation Δ ≤ |c| * h.oscillation Δ' := by
  by_cases hΔ : Δ ≤ 0
  · rw [g.oscillation_of_nonpos hΔ]; exact mul_nonneg (abs_nonneg c) (h.oscillation_nonneg Δ')
  · have hΔ_pos : 0 ≤ Δ := le_of_not_ge hΔ
    refine (g.oscillation_le_iff hΔ_pos).mpr fun s t hst ↦ ?_
    rw [hg s, hg t, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.abs_sub_le_oscillation hΔ' (hφ s t hst)) (abs_nonneg c)

end Oscillation

/-! ### Part 3: Jump Functional, Thresholded Jump Sets, and Finiteness -/

section Jumps

/-- The jump $\Delta f(t) = f(t) - f(t-)$ of $f \in \mathcal{D}[0, 1]$ at $t \in [0, 1]$, equal to
$0$ at $t = 0$. -/
noncomputable def jump (f : SkorokhodD01) (t : I) : ℝ := f t - f.leftLim t

lemma jump_def (f : SkorokhodD01) (t : I) : f.jump t = f t - f.leftLim t := rfl

@[simp, grind =]
lemma jump_zero (f : SkorokhodD01) : f.jump 0 = 0 := by
  rw [jump_def, leftLim_zero, sub_self]

@[simp, grind =]
lemma jump_const (c : ℝ) (t : I) : (const c).jump t = 0 := by
  rw [jump_def, const_apply, leftLim_const, sub_self]

@[simp, grind =]
lemma zero_jump (t : I) : (0 : SkorokhodD01).jump t = 0 := jump_const 0 t

@[simp, grind =]
lemma jump_ofContinuous (g : C(I, ℝ)) (t : I) : (ofContinuous g).jump t = 0 := by
  rw [jump_def, ofContinuous_apply, leftLim_ofContinuous, sub_self]

lemma jump_add (f g : SkorokhodD01) (t : I) : (f + g).jump t = f.jump t + g.jump t := by
  rw [jump_def, jump_def, jump_def, add_apply, leftLim_add]; ring

lemma jump_neg (f : SkorokhodD01) (t : I) : (-f).jump t = -f.jump t := by
  rw [jump_def, jump_def, neg_apply, leftLim_neg]; ring

lemma jump_sub (f g : SkorokhodD01) (t : I) : (f - g).jump t = f.jump t - g.jump t := by
  rw [jump_def, jump_def, jump_def, sub_apply, leftLim_sub]; ring

lemma jump_smul (c : ℝ) (f : SkorokhodD01) (t : I) : (c • f).jump t = c * f.jump t := by
  rw [jump_def, jump_def, smul_apply, smul_eq_mul, leftLim_smul]; ring

/-- At any continuity point $t \in [0, 1]$ of $f \in \mathcal{D}[0, 1]$, the jump vanishes. -/
lemma jump_eq_zero_of_continuousAt {f : SkorokhodD01} {t : I} (hc : ContinuousAt f t) :
    f.jump t = 0 := by
  rw [jump_def, f.leftLim_eq_apply_of_continuousAt hc, sub_self]

/-- Characterization of continuity at $t \in [0, 1]$ for $f \in \mathcal{D}[0, 1]$: $f$ is
continuous at $t$ if and only if $f.\mathrm{jump}(t) = 0$. -/
lemma continuousAt_iff_jump_eq_zero (f : SkorokhodD01) (t : I) :
    ContinuousAt f t ↔ f.jump t = 0 := by
  refine ⟨jump_eq_zero_of_continuousAt, fun hjump ↦ ?_⟩
  rw [jump_def, sub_eq_zero] at hjump
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hleft : ∃ δ₁ > 0, ∀ s : I, s < t → dist s t < δ₁ → |f s - f t| < ε := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht0
    · refine ⟨1, zero_lt_one, fun s hst _ ↦ ?_⟩
      exact absurd (Subtype.coe_lt_coe.mpr (ht0 ▸ hst)) (not_lt_of_ge s.property.1)
    · have hL : Tendsto f (𝓝[<] t) (𝓝 (f t)) := hjump ▸ f.tendsto_nhdsLT_leftLim ht0
      rcases Metric.tendsto_nhdsWithin_nhds.mp hL ε hε with ⟨δ₁, hδ₁, h1⟩
      exact ⟨δ₁, hδ₁, fun s hst hds ↦ by simpa [Real.dist_eq] using h1 hst hds⟩
  have hright : ∃ δ₂ > 0, ∀ s : I, t < s → dist s t < δ₂ → |f s - f t| < ε := by
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with ht1 | ht1
    · refine ⟨1, zero_lt_one, fun s hts _ ↦ ?_⟩
      exact absurd (Subtype.coe_lt_coe.mpr (ht1 ▸ hts)) (not_lt_of_ge s.property.2)
    · rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT ht1) ε hε with
        ⟨δ₂, hδ₂, h2⟩
      exact ⟨δ₂, hδ₂, fun s hts hds ↦ by simpa [Real.dist_eq] using h2 hts hds⟩
  rcases hleft with ⟨δ₁, hδ₁, h1⟩
  rcases hright with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · simpa [Real.dist_eq] using h1 s hlt (hs.trans_le (min_le_left _ _))
  · simpa using hε
  · simpa [Real.dist_eq] using h2 s hgt (hs.trans_le (min_le_right _ _))

/-- The set of jump times of $f \in \mathcal{D}[0, 1]$ with jump magnitude strictly greater than
$c$. -/
def jumpSetGt (f : SkorokhodD01) (c : ℝ) : Set I := {t : I | c < |f.jump t|}

lemma jumpSetGt_def (f : SkorokhodD01) (c : ℝ) : f.jumpSetGt c = {t : I | c < |f.jump t|} := rfl

@[simp, grind =]
lemma mem_jumpSetGt (f : SkorokhodD01) (c : ℝ) (t : I) :
    t ∈ f.jumpSetGt c ↔ c < |f.jump t| := Iff.rfl

private lemma exists_mem_Ico_partition {k : ℕ} {s : Fin (k + 2) → I}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) {t : I} (ht1 : t < 1) :
    ∃ j : Fin (k + 1), s j.castSucc ≤ t ∧ t < s j.succ := by
  classical
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ s i ≤ t
  have h0 : (0 : Fin (k + 2)) ∈ S := by simp [S, hs0]
  let m : Fin (k + 2) := S.max' ⟨0, h0⟩
  have hm_le : s m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge
    rw [le_antisymm (Fin.le_last m) hge, hs1] at hm_le
    exact not_lt_of_ge hm_le ht1
  let j : Fin (k + 1) := ⟨m.val, hm_lt⟩
  have hcs : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hcs.symm ▸ hm_le, ?_⟩
  by_contra! hle
  exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (show m < j.succ from hcs ▸ j.castSucc_lt_succ)

/-- Every càdlàg path $f \in \mathcal{D}[0, 1]$ has only finitely many jumps of magnitude strictly
exceeding any $c > 0$. -/
theorem finite_jumpSetGt (f : SkorokhodD01) {c : ℝ} (hc : 0 < c) : (f.jumpSetGt c).Finite := by
  rcases exists_osc_partition f (half_pos hc) with ⟨k, s, hs0, hs1, _, hosc⟩
  refine (Set.finite_range s).subset fun t ht ↦ ?_
  by_contra hnot
  have ht0 : 0 < t := lt_of_le_of_ne unitInterval.nonneg' fun h ↦ hnot ⟨0, by rw [hs0, h]⟩
  have ht1 : t < 1 := lt_of_le_of_ne unitInterval.le_one' fun h ↦
    hnot ⟨Fin.last (k + 1), by rw [hs1, h]⟩
  rcases exists_mem_Ico_partition hs0 hs1 ht1 with ⟨j, hj1, hj2⟩
  have hj1_lt : s j.castSucc < t := lt_of_le_of_ne hj1 fun h ↦ hnot ⟨j.castSucc, h⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hle : |f t - f.leftLim t| ≤ c / 2 := by
    refine le_of_tendsto ((tendsto_const_nhds.sub (f.tendsto_nhdsLT_leftLim ht0)).abs) ?_
    filter_upwards [Ioo_mem_nhdsLT hj1_lt] with u hu
    exact (hosc j t u hj1 hj2 hu.1.le (hu.2.trans hj2)).le
  have hgt : c < |f.jump t| := ht
  rw [jump_def] at hgt
  linarith

/-- The finite set of jump times of $f \in \mathcal{D}[0, 1]$ with jump magnitude strictly greater
than $c$ (empty for $c \le 0$). -/
noncomputable def jumpFinsetGt (f : SkorokhodD01) (c : ℝ) : Finset I :=
  if hc : 0 < c then (f.finite_jumpSetGt hc).toFinset else ∅

lemma mem_jumpFinsetGt (f : SkorokhodD01) {c : ℝ} (hc : 0 < c) (t : I) :
    t ∈ f.jumpFinsetGt c ↔ c < |f.jump t| := by
  simp [jumpFinsetGt, hc, jumpSetGt_def]

lemma jumpFinsetGt_of_nonpos (f : SkorokhodD01) {c : ℝ} (hc : c ≤ 0) :
    f.jumpFinsetGt c = ∅ := by
  simp [jumpFinsetGt, not_lt.mpr hc]

lemma jumpFinsetGt_antitone (f : SkorokhodD01) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) :
    f.jumpFinsetGt c₂ ⊆ f.jumpFinsetGt c₁ := by
  intro t ht
  rw [mem_jumpFinsetGt f hc₁]
  exact lt_of_le_of_lt h ((mem_jumpFinsetGt f (hc₁.trans_le h) t).mp ht)

lemma zero_notMem_jumpFinsetGt (f : SkorokhodD01) {c : ℝ} (hc : 0 ≤ c) :
    (0 : I) ∉ f.jumpFinsetGt c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [jumpFinsetGt_of_nonpos f le_rfl]
  · rw [mem_jumpFinsetGt f hc_pos, jump_zero, abs_zero]
    exact hc_pos.not_gt

/-- The number of jumps of $f \in \mathcal{D}[0, 1]$ of magnitude strictly greater than $c$
($0$ for $c \le 0$). -/
noncomputable def jumpCountGt (f : SkorokhodD01) (c : ℝ) : ℕ := (f.jumpFinsetGt c).card

lemma jumpCountGt_def (f : SkorokhodD01) (c : ℝ) : f.jumpCountGt c = (f.jumpFinsetGt c).card := rfl

lemma jumpCountGt_of_nonpos (f : SkorokhodD01) {c : ℝ} (hc : c ≤ 0) :
    f.jumpCountGt c = 0 := by
  rw [jumpCountGt_def, jumpFinsetGt_of_nonpos f hc, Finset.card_empty]

lemma jumpCountGt_antitone (f : SkorokhodD01) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) :
    f.jumpCountGt c₂ ≤ f.jumpCountGt c₁ :=
  Finset.card_le_card (jumpFinsetGt_antitone f hc₁ h)

@[simp, grind =]
lemma jumpCountGt_ofContinuous (g : C(I, ℝ)) (c : ℝ) : (ofContinuous g).jumpCountGt c = 0 := by
  by_cases hc : 0 < c
  · rw [jumpCountGt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_jumpFinsetGt _ hc, jump_ofContinuous, abs_zero] at ht
    linarith
  · exact jumpCountGt_of_nonpos _ (not_lt.mp hc)

@[simp, grind =]
lemma jumpCountGt_const (a c : ℝ) : (const a).jumpCountGt c = 0 := by
  by_cases hc : 0 < c
  · rw [jumpCountGt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_jumpFinsetGt _ hc, jump_const, abs_zero] at ht
    linarith
  · exact jumpCountGt_of_nonpos _ (not_lt.mp hc)

end Jumps

/-! ### Part 4: Borel Measurability of Jump Counts -/

section MeasurableJumpCount

private noncomputable def binPt (a b : ℝ) (K l : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one (a + (l : ℝ) / (2 : ℝ) ^ K * (b - a))

private lemma binPt_coe {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a ≤ b) (K : ℕ)
    {l : ℕ} (hl : l ≤ 2 ^ K) :
    (binPt a b K l : ℝ) = a + (l : ℝ) / (2 : ℝ) ^ K * (b - a) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hdiv : (l : ℝ) / (2 : ℝ) ^ K ≤ 1 :=
    (div_le_one hpow_pos).mpr (by exact_mod_cast hl)
  have hmem : a + (l : ℝ) / (2 : ℝ) ^ K * (b - a) ∈ I :=
    ⟨add_nonneg ha0 (mul_nonneg (div_nonneg (Nat.cast_nonneg l) hpow_pos.le) (sub_nonneg.mpr hab)),
      by nlinarith [sub_nonneg.mpr hab]⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma binPt_mem_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a ≤ b) (K : ℕ)
    {l : ℕ} (hl : l ≤ 2 ^ K) :
    (binPt a b K l : ℝ) ∈ Set.Icc a b := by
  rw [binPt_coe ha0 hb1 hab K hl]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hdiv : (l : ℝ) / (2 : ℝ) ^ K ≤ 1 :=
    (div_le_one hpow_pos).mpr (by exact_mod_cast hl)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (div_nonneg (Nat.cast_nonneg l) hpow_pos.le)
    (sub_nonneg.mpr hab)), by nlinarith [sub_nonneg.mpr hab]⟩

private lemma binPt_mono {a b : ℝ} (hab : a ≤ b) (K : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    binPt a b K l₁ ≤ binPt a b K l₂ := by
  refine Set.monotone_projIcc zero_le_one ?_
  gcongr

private noncomputable def dyadicTwoStepOsc (f : SkorokhodD01) (a b : ℝ) (K : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 1 (2 ^ K)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
    fun l ↦ |f (binPt a b K l) - f (binPt a b K (l - 2))|

private def hasJumpInBin (f : SkorokhodD01) (a b c : ℝ) : Prop :=
  ∃ m N : ℕ, ∀ K ≥ N, c + 1 / ((m : ℝ) + 1) ≤ dyadicTwoStepOsc f a b K

private lemma measurableSet_hasJumpInBin (a b c : ℝ) :
    MeasurableSet {f : SkorokhodD01 | hasJumpInBin f a b c} := by
  have hle_sup : ∀ (f : SkorokhodD01) (K : ℕ) (r : ℝ),
      r ≤ dyadicTwoStepOsc f a b K ↔
        ∃ l ∈ Finset.Icc 1 (2 ^ K), r ≤ |f (binPt a b K l) - f (binPt a b K (l - 2))| := by
    intro f K r
    constructor
    · intro h
      rcases Finset.exists_mem_eq_sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
          (fun l ↦ |f (binPt a b K l) - f (binPt a b K (l - 2))|) with ⟨l, hl, hsup⟩
      exact ⟨l, hl, h.trans_eq hsup⟩
    · rintro ⟨l, hl, h⟩
      exact h.trans (Finset.le_sup' (fun j ↦ |f (binPt a b K j) - f (binPt a b K (j - 2))|) hl)
  have heq : {f : SkorokhodD01 | hasJumpInBin f a b c} =
      ⋃ m : ℕ, ⋃ N : ℕ, ⋂ K : ℕ, ⋂ (_ : N ≤ K), ⋃ l ∈ Finset.Icc 1 (2 ^ K),
        {f : SkorokhodD01 |
          c + 1 / ((m : ℝ) + 1) ≤ |f (binPt a b K l) - f (binPt a b K (l - 2))|} := by
    ext f
    simp only [hasJumpInBin, hle_sup, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun K ↦ MeasurableSet.iInter fun _ ↦
      Finset.measurableSet_biUnion (Finset.Icc 1 (2 ^ K)) fun l _ ↦ ?_
  have hm : Measurable (fun f : SkorokhodD01 ↦
      |f (binPt a b K l) - f (binPt a b K (l - 2))|) :=
    continuous_abs.measurable.comp ((measurable_eval _).sub (measurable_eval _))
  exact hm measurableSet_Ici

private lemma exists_pow_two_div_lt {A δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, A / (2 : ℝ) ^ K < δ := by
  have hlim : Tendsto (fun K : ℕ ↦ A * (1 / 2 : ℝ) ^ K) atTop (𝓝 (A * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at hlim
  rcases (hlim.eventually (Iio_mem_nhds hδ)).exists_forall_of_atTop with ⟨K₀, hK₀⟩
  refine ⟨K₀, fun K hK ↦ ?_⟩
  simpa [div_eq_mul_inv, one_div] using hK₀ K hK

private lemma eventually_lt_dyadicTwoStepOsc_of_jump_gt (f : SkorokhodD01) {a b r : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) {t : I} (hat : a < (t : ℝ)) (htb : (t : ℝ) ≤ b)
    (hr : r < |f.jump t|) :
    ∀ᶠ K in atTop, r < dyadicTwoStepOsc f a b K := by
  let ε : ℝ := (|f.jump t| - r) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have ht0 : 0 < t := Subtype.coe_lt_coe.mp (ha0.trans_lt hat)
  rcases Metric.tendsto_nhdsWithin_nhds.mp (f.tendsto_nhdsLT_leftLim ht0) ε hε with
    ⟨δ₁, hδ₁, hleft⟩
  rcases eq_or_lt_of_le htb with htb_eq | htb_lt
  · rcases exists_pow_two_div_lt (A := 2 * (b - a)) hδ₁ with ⟨K₀, hK₀⟩
    refine eventually_atTop.mpr ⟨max 1 K₀, fun K hK ↦ ?_⟩
    have hK1 : 1 ≤ K := (le_max_left 1 K₀).trans hK
    have hK0 : K₀ ≤ K := (le_max_right 1 K₀).trans hK
    have h2 : 2 ≤ 2 ^ K := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hK1
    let l : ℕ := 2 ^ K
    have hl_mem : l ∈ Finset.Icc 1 (2 ^ K) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    let x : I := binPt a b K l
    let y : I := binPt a b K (l - 2)
    have hx_eq : x = t := Subtype.ext (by
      dsimp only [x, l]
      rw [binPt_coe ha0 hb1 hab.le K le_rfl]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      push_cast; rw [div_self hpow.ne', one_mul]; linarith)
    have hy_coe : (y : ℝ) = b - 2 * (b - a) / (2 : ℝ) ^ K := by
      dsimp only [y, l]
      rw [binPt_coe ha0 hb1 hab.le K (Nat.sub_le _ _), Nat.cast_sub h2]
      push_cast
      field_simp [(by positivity : (2 : ℝ) ^ K ≠ 0)]
      ring
    have hy_lt : y < t := by
      rw [← Subtype.coe_lt_coe, hy_coe, htb_eq]
      have : 0 < 2 * (b - a) / (2 : ℝ) ^ K := by positivity
      linarith
    have hy_dist : dist y t < δ₁ := by
      change |(y : ℝ) - (t : ℝ)| < δ₁
      rw [hy_coe, htb_eq, show b - 2 * (b - a) / (2 : ℝ) ^ K - b =
        -(2 * (b - a) / (2 : ℝ) ^ K) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * (b - a) / (2 : ℝ) ^ K)]
      exact hK₀ K hK0
    have hfy : |f y - f.leftLim t| < ε := by simpa [Real.dist_eq] using hleft hy_lt hy_dist
    have hjump_eq : |f.jump t| = |f x - f.leftLim t| := by rw [hx_eq, jump_def]
    have hlt_xy : r < |f x - f y| := by
      dsimp only [ε] at hfy
      linarith [abs_sub_le (f x) (f y) (f.leftLim t)]
    exact lt_of_lt_of_le hlt_xy (Finset.le_sup' (fun j ↦ |f (binPt a b K j) -
      f (binPt a b K (j - 2))|) hl_mem)
  · have ht1 : t < 1 := Subtype.coe_lt_coe.mp (htb_lt.trans_le hb1)
    rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT ht1) ε hε with
      ⟨δ₂, hδ₂, hright⟩
    let η : ℝ := min ((t : ℝ) - a) (min (δ₁ / 2) δ₂)
    have hη : 0 < η := lt_min (sub_pos.mpr hat) (lt_min (half_pos hδ₁) hδ₂)
    rcases exists_pow_two_div_lt (A := b - a) hη with ⟨K₀, hK₀⟩
    refine eventually_atTop.mpr ⟨K₀, fun K hK ↦ ?_⟩
    let h : ℝ := (b - a) / (2 : ℝ) ^ K
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_lt : h < η := hK₀ K hK
    let m : ℕ := ⌊((t : ℝ) - a) / h⌋₊
    have hm_pos : 1 ≤ m := Nat.floor_pos.mpr
      ((one_le_div hh_pos).mpr (by linarith [hh_lt.trans_le (min_le_left _ _)]))
    have hm_lt_pow : m < 2 ^ K := by
      have h1 : (m : ℝ) ≤ ((t : ℝ) - a) / h :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hat.le) hh_pos.le)
      have h2 : ((t : ℝ) - a) / h < (b - a) / h :=
        div_lt_div_of_pos_right (sub_lt_sub_right htb_lt a) hh_pos
      have h3 : (b - a) / h = ((2 ^ K : ℕ) : ℝ) := by
        dsimp only [h]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ K ≠ 0)]
      exact_mod_cast h1.trans_lt (h2.trans_eq h3)
    let l : ℕ := m + 1
    have hl_mem : l ∈ Finset.Icc 1 (2 ^ K) := Finset.mem_Icc.mpr ⟨by omega, hm_lt_pow⟩
    let x : I := binPt a b K l
    let y : I := binPt a b K (l - 2)
    have hx_coe : (x : ℝ) = a + ((m : ℝ) + 1) * h := by
      rw [binPt_coe ha0 hb1 hab.le K hm_lt_pow]; dsimp only [x, l, h]; push_cast; ring
    have hy_coe : (y : ℝ) = a + ((m : ℝ) - 1) * h := by
      rw [binPt_coe ha0 hb1 hab.le K ((Nat.sub_le _ _).trans hm_lt_pow),
        show l - 2 = m - 1 by omega, Nat.cast_sub hm_pos]
      dsimp only [h]; push_cast; ring
    have hxt : t < x := by
      rw [← Subtype.coe_lt_coe, hx_coe]
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (((t : ℝ) - a) / h)) hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h1
      dsimp only [m]; linarith
    have hxd : dist x t < δ₂ := by
      change |(x : ℝ) - (t : ℝ)| < δ₂
      rw [abs_of_pos (sub_pos.mpr (show (t : ℝ) < (x : ℝ) from hxt)), hx_coe]
      have hm_le := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hat.le) hh_pos.le)) hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hm_le
      have hh_δ₂ : h < δ₂ := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have hyt : y < t := by
      rw [← Subtype.coe_lt_coe, hy_coe]
      have hm_le := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hat.le) hh_pos.le)) hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hm_le
      linarith
    have hyd : dist y t < δ₁ := by
      change |(y : ℝ) - (t : ℝ)| < δ₁
      rw [abs_of_neg (sub_neg.mpr (show (y : ℝ) < (t : ℝ) from hyt)), hy_coe]
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (((t : ℝ) - a) / h)) hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h1
      have hh_δ₁ : h < δ₁ / 2 := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hfx : |f x - f t| < ε := by simpa [Real.dist_eq] using hright hxt hxd
    have hfy : |f y - f.leftLim t| < ε := by simpa [Real.dist_eq] using hleft hyt hyd
    have hlt_xy : r < |f x - f y| := by
      have h1 : |f.jump t| ≤ |f t - f x| + |f x - f y| + |f y - f.leftLim t| := by
        rw [jump_def]
        linarith [abs_sub_le (f t) (f x) (f.leftLim t), abs_sub_le (f x) (f y) (f.leftLim t)]
      rw [abs_sub_comm (f t) (f x)] at h1
      dsimp only [ε] at hfx hfy; linarith
    exact lt_of_lt_of_le hlt_xy (Finset.le_sup' (fun j ↦ |f (binPt a b K j) -
      f (binPt a b K (j - 2))|) hl_mem)

private lemma tendsto_nhdsGE_of_rightContinuous (f : SkorokhodD01) {t : I} (ht : t < 1) :
    Tendsto f (𝓝[≥] t) (𝓝 (f t)) := by
  rw [show Set.Ici t = insert t (Set.Ioi t) by ext s; simp [le_iff_lt_or_eq],
    nhdsWithin_insert]
  exact tendsto_sup.mpr ⟨tendsto_pure_nhds f t, f.isCadlag.tendsto_nhdsGT ht⟩

private lemma tendsto_Ici_of_tendsto_nhds {α : Type*} {x : I}
    {s : α → I} {l : Filter α} (hlim : Tendsto s l (𝓝 x)) (hge : ∀ᶠ a in l, x ≤ s a) :
    Tendsto s l (𝓝[≥] x) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hge

private lemma tendsto_Iio_of_tendsto_nhds {α : Type*} {x : I}
    {s : α → I} {l : Filter α} (hlim : Tendsto s l (𝓝 x)) (hlt : ∀ᶠ a in l, s a < x) :
    Tendsto s l (𝓝[<] x) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hlt

private lemma not_eventually_le_dyadicTwoStepOsc_of_jump_le (f : SkorokhodD01) {a b c r : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hjump : ∀ t : I, a < (t : ℝ) → (t : ℝ) ≤ b → |f.jump t| ≤ c) (hcr : c < r) :
    ¬ (∀ᶠ K in atTop, r ≤ dyadicTwoStepOsc f a b K) := by
  intro hev
  have hb_mem : b ∈ I := ⟨ha0.trans hab.le, hb1⟩
  have hc_nonneg : 0 ≤ c := (abs_nonneg _).trans (hjump ⟨b, hb_mem⟩ hab le_rfl)
  have hr_pos : 0 < r := hc_nonneg.trans_lt hcr
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  have hex : ∀ n : ℕ, ∃ l ∈ Finset.Icc 1 (2 ^ (n + N)),
      r ≤ |f (binPt a b (n + N) l) - f (binPt a b (n + N) (l - 2))| := fun n ↦ by
    rcases Finset.exists_mem_eq_sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
        (fun l ↦ |f (binPt a b (n + N) l) - f (binPt a b (n + N) (l - 2))|) with
      ⟨l, hl, hsup⟩
    exact ⟨l, hl, (hN (n + N) (Nat.le_add_left N n)).trans_eq hsup⟩
  choose l hl_mem hl_ge using hex
  let x : ℕ → I := fun n ↦ binPt a b (n + N) (l n)
  let y : ℕ → I := fun n ↦ binPt a b (n + N) (l n - 2)
  have hx_mem : ∀ n, (x n : ℝ) ∈ Set.Icc a b := fun n ↦
    binPt_mem_Icc ha0 hb1 hab.le (n + N) (Finset.mem_Icc.mp (hl_mem n)).2
  have hy_mem : ∀ n, (y n : ℝ) ∈ Set.Icc a b := fun n ↦
    binPt_mem_Icc ha0 hb1 hab.le (n + N) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp (hl_mem n)).2)
  have hy_le_x : ∀ n, y n ≤ x n := fun n ↦ binPt_mono hab.le (n + N) (Nat.sub_le _ _)
  rcases isCompact_Icc.tendsto_subseq hx_mem with ⟨tStar, htStar, φ, hφ_mono, hφ_x⟩
  let tStarI : I := ⟨tStar, ha0.trans htStar.1, htStar.2.trans hb1⟩
  have hx_tend : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 tStarI) :=
    tendsto_subtype_rng.mpr hφ_x
  have hxy_diff : Tendsto (fun n ↦ (x n : ℝ) - (y n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ (2 * (b - a)) * (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n)
      (fun n ↦ sub_nonneg.mpr (hy_le_x n)) (fun n ↦ ?_) ?_
    · rw [binPt_coe ha0 hb1 hab.le (n + N) (Finset.mem_Icc.mp (hl_mem n)).2,
        binPt_coe ha0 hb1 hab.le (n + N) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp (hl_mem n)).2)]
      have h_le2 : ((l n : ℝ) - ((l n - 2 : ℕ) : ℝ)) ≤ 2 := by
        rcases le_or_gt 2 (l n) with h2 | h2
        · rw [Nat.cast_sub h2]; ring_nf; norm_num
        · have : l n = 1 := by have := (Finset.mem_Icc.mp (hl_mem n)).1; omega
          rw [this]; norm_num
      calc a + (l n : ℝ) / (2 : ℝ) ^ (n + N) * (b - a) -
            (a + ((l n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + N) * (b - a))
          = ((l n : ℝ) - ((l n - 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + N) * (b - a) := by ring
        _ ≤ 2 / (2 : ℝ) ^ (n + N) * (b - a) := by gcongr
        _ = (2 * (b - a)) * (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by
            simp only [one_div, inv_pow, pow_add]; ring
    · have h0 := ((tendsto_const_nhds (x := (2 * (b - a)) * (1 / 2 : ℝ) ^ N)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
      simpa using h0
  have hy_tend : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 tStarI) := by
    refine tendsto_subtype_rng.mpr ?_
    have hsub := hφ_x.sub (hxy_diff.comp hφ_mono.tendsto_atTop)
    simpa [Function.comp_def] using hsub
  rcases eq_or_lt_of_le htStar.1 with ha_eq | ha_lt
  · have htStar_lt : tStarI < 1 := Subtype.coe_lt_coe.mp (show (tStarI : ℝ) < ((1 : I) : ℝ) by
      change tStar < 1; linarith [htStar.2])
    have hfx := (tendsto_nhdsGE_of_rightContinuous f htStar_lt).comp
      (tendsto_Ici_of_tendsto_nhds hx_tend (Eventually.of_forall fun n ↦
        show tStar ≤ (x (φ n) : ℝ) from ha_eq ▸ (hx_mem (φ n)).1))
    have hfy := (tendsto_nhdsGE_of_rightContinuous f htStar_lt).comp
      (tendsto_Ici_of_tendsto_nhds hy_tend (Eventually.of_forall fun n ↦
        show tStar ≤ (y (φ n) : ℝ) from ha_eq ▸ (hy_mem (φ n)).1))
    have h0 : Tendsto (fun n ↦ |f (x (φ n)) - f (y (φ n))|) atTop (𝓝 0) := by
      simpa using (hfx.sub hfy).abs
    have hle : r ≤ 0 := ge_of_tendsto h0 (Eventually.of_forall fun n ↦ hl_ge (φ n))
    linarith
  · have htStar_pos : 0 < tStarI := Subtype.coe_lt_coe.mp (ha0.trans_lt ha_lt)
    have hjump_le : |f.jump tStarI| ≤ c := hjump tStarI ha_lt htStar.2
    have htrich : (∃ᶠ n in atTop, x (φ n) < tStarI) ∨
        (∃ᶠ n in atTop, y (φ n) < tStarI ∧ tStarI ≤ x (φ n)) ∨
        (∃ᶠ n in atTop, tStarI ≤ y (φ n)) := by
      by_contra! hnot
      obtain ⟨n, hn1, hn2, hn3⟩ := (hnot.1.and (hnot.2.1.and hnot.2.2)).exists
      exact absurd (hn2 hn3) (not_lt_of_ge hn1)
    have h_ge_tend : ∀ {s : ℕ → I} {ψ : ℕ → ℕ}, StrictMono ψ →
        Tendsto (fun k ↦ s (φ (ψ k))) atTop (𝓝 tStarI) →
        (∀ k, tStarI ≤ s (φ (ψ k))) →
        Tendsto (fun k ↦ f (s (φ (ψ k)))) atTop (𝓝 (f tStarI)) := by
      intro s ψ hψ hs_lim hs_ge
      rcases eq_or_lt_of_le (unitInterval.le_one' (t := tStarI)) with ht1 | ht1
      · have hconst : (fun k ↦ f (s (φ (ψ k)))) = fun _ ↦ f tStarI :=
          funext fun k ↦ congrArg f (le_antisymm (ht1 ▸ (s (φ (ψ k))).property.2) (hs_ge k))
        rw [hconst]
        exact tendsto_const_nhds
      · exact (tendsto_nhdsGE_of_rightContinuous f ht1).comp
          (tendsto_Ici_of_tendsto_nhds hs_lim (Eventually.of_forall hs_ge))
    rcases htrich with hfreq | hfreq | hfreq
    · rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ⟩
      have hfx := (f.tendsto_nhdsLT_leftLim htStar_pos).comp
        (tendsto_Iio_of_tendsto_nhds (hx_tend.comp hψ_mono.tendsto_atTop) (Eventually.of_forall hψ))
      have hfy := (f.tendsto_nhdsLT_leftLim htStar_pos).comp
        (tendsto_Iio_of_tendsto_nhds (hy_tend.comp hψ_mono.tendsto_atTop)
          (Eventually.of_forall fun k ↦ (hy_le_x (φ (ψ k))).trans_lt (hψ k)))
      have h0 : Tendsto (fun k ↦ |f (x (φ (ψ k))) - f (y (φ (ψ k)))|) atTop (𝓝 0) := by
        simpa using (hfx.sub hfy).abs
      exact not_lt_of_ge (ge_of_tendsto h0 (Eventually.of_forall fun k ↦ hl_ge (φ (ψ k)))) hr_pos
    · rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ⟩
      have hfx := h_ge_tend hψ_mono (hx_tend.comp hψ_mono.tendsto_atTop) fun k ↦ (hψ k).2
      have hfy := (f.tendsto_nhdsLT_leftLim htStar_pos).comp
        (tendsto_Iio_of_tendsto_nhds (hy_tend.comp hψ_mono.tendsto_atTop)
          (Eventually.of_forall fun k ↦ (hψ k).1))
      have hlim : Tendsto (fun k ↦ |f (x (φ (ψ k))) - f (y (φ (ψ k)))|) atTop
          (𝓝 |f.jump tStarI|) := by
        simpa [jump_def] using (hfx.sub hfy).abs
      have hle : r ≤ |f.jump tStarI| :=
        ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hl_ge (φ (ψ k)))
      linarith
    · rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ⟩
      have hfx := h_ge_tend hψ_mono (hx_tend.comp hψ_mono.tendsto_atTop)
        fun k ↦ (hψ k).trans (hy_le_x (φ (ψ k)))
      have hfy := h_ge_tend hψ_mono (hy_tend.comp hψ_mono.tendsto_atTop) hψ
      have h0 : Tendsto (fun k ↦ |f (x (φ (ψ k))) - f (y (φ (ψ k)))|) atTop (𝓝 0) := by
        simpa using (hfx.sub hfy).abs
      exact not_lt_of_ge (ge_of_tendsto h0 (Eventually.of_forall fun k ↦ hl_ge (φ (ψ k)))) hr_pos

private lemma hasJumpInBin_iff_exists_jump_gt (f : SkorokhodD01) {a b c : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    hasJumpInBin f a b c ↔ ∃ t : I, a < (t : ℝ) ∧ (t : ℝ) ≤ b ∧ c < |f.jump t| := by
  constructor
  · rintro ⟨m, N, hN⟩
    by_contra! hall
    exact not_eventually_le_dyadicTwoStepOsc_of_jump_le f ha0 hab hb1 hall
      (lt_add_of_pos_right c (by positivity : 0 < 1 / ((m : ℝ) + 1)))
      (eventually_atTop.mpr ⟨N, hN⟩)
  · rintro ⟨t, hat, htb, hgt⟩
    rcases exists_nat_one_div_lt (sub_pos.mpr hgt) with ⟨m, hm⟩
    have hr : c + 1 / ((m : ℝ) + 1) < |f.jump t| := by linarith
    rcases eventually_atTop.mp (eventually_lt_dyadicTwoStepOsc_of_jump_gt f ha0 hab hb1 hat htb hr)
      with ⟨N, hN⟩
    exact ⟨m, N, fun K hK ↦ (hN K hK).le⟩

private noncomputable def dyadicJumpCount (c : ℝ) (k : ℕ) (f : SkorokhodD01) : ℕ := by
  classical
  exact ∑ j ∈ Finset.range (2 ^ k),
    if hasJumpInBin f ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) c then 1 else 0

private lemma measurable_dyadicJumpCount (c : ℝ) (k : ℕ) :
    Measurable (dyadicJumpCount c k) := by
  classical
  change Measurable fun f : SkorokhodD01 ↦ ∑ j ∈ Finset.range (2 ^ k),
    if hasJumpInBin f ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) c then 1 else 0
  refine Finset.measurable_sum (Finset.range (2 ^ k)) fun j _ ↦ ?_
  exact Measurable.ite (measurableSet_hasJumpInBin _ _ c) measurable_const measurable_const

private lemma eventually_dyadicJumpCount_eq_jumpCountGt (f : SkorokhodD01) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ k in atTop, dyadicJumpCount c k f = f.jumpCountGt c := by
  classical
  let S : Finset I := f.jumpFinsetGt c
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine Eventually.of_forall fun k ↦ ?_
    have h0 : ∀ j ∈ Finset.range (2 ^ k),
        ¬ hasJumpInBin f ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) c := by
      intro j hj hbin
      have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
      have ha0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ k := by positivity
      have hab : (j : ℝ) / (2 : ℝ) ^ k < ((j : ℝ) + 1) / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_right (lt_add_one _) (by positivity)
      have hb1 : ((j : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt hj_lt)
      rcases (hasJumpInBin_iff_exists_jump_gt f ha0 hab hb1).mp hbin with ⟨t, _, _, hgt⟩
      have htS : t ∈ S := (mem_jumpFinsetGt f hc t).mpr hgt
      rw [hS] at htS
      exact (Finset.notMem_empty t htS).elim
    dsimp only [dyadicJumpCount]
    rw [jumpCountGt_def, Finset.sum_congr rfl fun j hj ↦ by
      split_ifs with h
      · exact absurd h (h0 j hj)
      · rfl, Finset.sum_const_zero]
    change 0 = S.card
    rw [hS, Finset.card_empty]
  · let T : Finset I := insert 0 S
    have h0_not : (0 : I) ∉ S := zero_notMem_jumpFinsetGt f hc.le
    rcases hS with ⟨t₀, ht₀⟩
    have hT_off : T.offDiag.Nonempty := ⟨(t₀, 0), Finset.mem_offDiag.mpr
      ⟨Finset.mem_insert_of_mem ht₀, Finset.mem_insert_self 0 S,
        fun h : t₀ = 0 ↦ h0_not (h ▸ ht₀)⟩⟩
    let δ : ℝ := T.offDiag.inf' hT_off fun p ↦ |(p.1 : ℝ) - (p.2 : ℝ)|
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hT_off).mpr fun p hp ↦
      abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Finset.mem_offDiag.mp hp).2.2))
    rcases exists_pow_two_div_lt (A := 1) hδ_pos with ⟨K₀, hK₀⟩
    refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hstep_lt : 1 / (2 : ℝ) ^ k < δ := hK₀ k hk
    let F : Finset ℕ := (Finset.range (2 ^ k)).filter fun j ↦
      hasJumpInBin f ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k) c
    have hsum_eq : dyadicJumpCount c k f = F.card := by
      dsimp only [dyadicJumpCount, F]
      rw [Finset.card_filter]
    rw [hsum_eq, jumpCountGt_def]
    let binIdx : I → ℕ := fun t ↦
      if ((t : ℝ) * (2 : ℝ) ^ k = (⌊(t : ℝ) * (2 : ℝ) ^ k⌋₊ : ℝ)) then
        ⌊(t : ℝ) * (2 : ℝ) ^ k⌋₊ - 1
      else ⌊(t : ℝ) * (2 : ℝ) ^ k⌋₊
    have hbinIdx : ∀ t ∈ S,
        ((binIdx t : ℝ) / (2 : ℝ) ^ k < (t : ℝ) ∧
          (t : ℝ) ≤ ((binIdx t : ℝ) + 1) / (2 : ℝ) ^ k) ∧ binIdx t < 2 ^ k := by
      intro t htS
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        have hne : t ≠ 0 := fun h ↦ h0_not (h ▸ htS)
        exact lt_of_le_of_ne t.property.1 (Subtype.coe_ne_coe.mpr hne).symm
      have hx_pos : 0 < (t : ℝ) * (2 : ℝ) ^ k := mul_pos ht_pos hpow_pos
      have hbounds : (binIdx t : ℝ) < (t : ℝ) * (2 : ℝ) ^ k ∧
          (t : ℝ) * (2 : ℝ) ^ k ≤ (binIdx t : ℝ) + 1 := by
        dsimp only [binIdx]
        split_ifs with heq
        · have hfl_pos : 1 ≤ ⌊(t : ℝ) * (2 : ℝ) ^ k⌋₊ := by
            by_contra! h0
            have hfl0 : ⌊(t : ℝ) * (2 : ℝ) ^ k⌋₊ = 0 := by omega
            rw [hfl0, Nat.cast_zero] at heq
            linarith
          rw [Nat.cast_sub hfl_pos, Nat.cast_one]
          exact ⟨by linarith, by linarith⟩
        · exact ⟨lt_of_le_of_ne (Nat.floor_le hx_pos.le) (Ne.symm heq),
            (Nat.lt_floor_add_one _).le⟩
      refine ⟨⟨(div_lt_iff₀ hpow_pos).mpr hbounds.1, (le_div_iff₀ hpow_pos).mpr hbounds.2⟩, ?_⟩
      have hlt_pow : (binIdx t : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
        push_cast
        exact hbounds.1.trans_le (mul_le_of_le_one_left hpow_pos.le t.property.2)
      exact_mod_cast hlt_pow
    refine (Finset.card_nbij binIdx ?_ ?_ ?_).symm
    · intro t htS
      rcases hbinIdx t htS with ⟨⟨h1, h2⟩, hlt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      have ha0 : (0 : ℝ) ≤ (binIdx t : ℝ) / (2 : ℝ) ^ k := by positivity
      have hab : (binIdx t : ℝ) / (2 : ℝ) ^ k < ((binIdx t : ℝ) + 1) / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_right (lt_add_one _) hpow_pos
      have hb1 : ((binIdx t : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 :=
        (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hlt)
      exact (hasJumpInBin_iff_exists_jump_gt f ha0 hab hb1).mpr
        ⟨t, h1, h2, (mem_jumpFinsetGt f hc t).mp htS⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      rcases hbinIdx t₁ ht₁ with ⟨⟨h11, h12⟩, _⟩
      rcases hbinIdx t₂ ht₂ with ⟨⟨h21, h22⟩, _⟩
      rw [heq] at h11 h12
      have h11' : (binIdx t₂ : ℝ) < (t₁ : ℝ) * (2 : ℝ) ^ k := (div_lt_iff₀ hpow_pos).mp h11
      have h12' : (t₁ : ℝ) * (2 : ℝ) ^ k ≤ (binIdx t₂ : ℝ) + 1 := (le_div_iff₀ hpow_pos).mp h12
      have h21' : (binIdx t₂ : ℝ) < (t₂ : ℝ) * (2 : ℝ) ^ k := (div_lt_iff₀ hpow_pos).mp h21
      have h22' : (t₂ : ℝ) * (2 : ℝ) ^ k ≤ (binIdx t₂ : ℝ) + 1 := (le_div_iff₀ hpow_pos).mp h22
      have hdiff : |(t₁ : ℝ) - (t₂ : ℝ)| < 1 / (2 : ℝ) ^ k := by
        rw [lt_div_iff₀ hpow_pos]
        rw [show |(t₁ : ℝ) - (t₂ : ℝ)| * (2 : ℝ) ^ k =
            |(t₁ : ℝ) * (2 : ℝ) ^ k - (t₂ : ℝ) * (2 : ℝ) ^ k| by
          rw [← sub_mul, abs_mul, abs_of_pos hpow_pos]]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hmem_off : (t₁, t₂) ∈ T.offDiag := Finset.mem_offDiag.mpr
        ⟨Finset.mem_insert_of_mem ht₁, Finset.mem_insert_of_mem ht₂, hne⟩
      have hδ_le : δ ≤ |(t₁ : ℝ) - (t₂ : ℝ)| :=
        Finset.inf'_le (fun p ↦ |(p.1 : ℝ) - (p.2 : ℝ)|) hmem_off
      linarith
    · intro j hjF
      rcases Finset.mem_filter.mp hjF with ⟨hj_range, hj_bin⟩
      have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj_range
      have ha0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ k := by positivity
      have hab : (j : ℝ) / (2 : ℝ) ^ k < ((j : ℝ) + 1) / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_right (lt_add_one _) hpow_pos
      have hb1 : ((j : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 :=
        (div_le_one hpow_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj_lt)
      rcases (hasJumpInBin_iff_exists_jump_gt f ha0 hab hb1).mp hj_bin with ⟨t, ht1, ht2, hgt⟩
      have htS : t ∈ S := (mem_jumpFinsetGt f hc t).mpr hgt
      rcases hbinIdx t htS with ⟨⟨hb1', hb2'⟩, _⟩
      refine ⟨t, htS, ?_⟩
      have h1 : (j : ℝ) < (binIdx t : ℝ) + 1 := by
        have := ht1.trans_le hb2'
        rwa [div_lt_div_iff_of_pos_right hpow_pos] at this
      have h2 : (binIdx t : ℝ) < (j : ℝ) + 1 := by
        have := hb1'.trans_le ht2
        rwa [div_lt_div_iff_of_pos_right hpow_pos] at this
      have h1' : j < binIdx t + 1 := by exact_mod_cast h1
      have h2' : binIdx t < j + 1 := by exact_mod_cast h2
      omega

/-- For every threshold $c > 0$, the jump counting function $f \mapsto f.\mathrm{jumpCountGt}(c)$
is Borel measurable on `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_jumpCountGt {c : ℝ} (hc : 0 < c) :
    Measurable (fun f : SkorokhodD01 ↦ f.jumpCountGt c) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  have heq : (fun f : SkorokhodD01 ↦ f.jumpCountGt c) ⁻¹' ({n} : Set ℕ) =
      ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), (dyadicJumpCount c k) ⁻¹' ({n} : Set ℕ) := by
    ext f
    simp only [mem_preimage, mem_iUnion, mem_iInter]
    change f.jumpCountGt c = n ↔ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → dyadicJumpCount c k f = n
    constructor
    · intro hfn
      rcases eventually_atTop.mp (eventually_dyadicJumpCount_eq_jumpCountGt f hc) with ⟨N, hN⟩
      exact ⟨N, fun k hk ↦ (hN k hk).trans hfn⟩
    · rintro ⟨N, hN⟩
      rcases eventually_atTop.mp (eventually_dyadicJumpCount_eq_jumpCountGt f hc) with ⟨M, hM⟩
      have hk : max N M ≥ N := le_max_left N M
      have hk' : max N M ≥ M := le_max_right N M
      exact (hM (max N M) hk').symm.trans (hN (max N M) hk)
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ (measurable_dyadicJumpCount c k) (MeasurableSet.singleton n)

end MeasurableJumpCount

/-! ### Part 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the unit step path $\mathbf{1}_{[1/2, 1]} \in \mathcal{D}[0, 1]$. -/
noncomputable def stepHalf : SkorokhodD01 :=
  ⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ t.val then 1 else 0, isCadlagOnIcc_indicator_Ici_half⟩

@[simp, grind =]
lemma stepHalf_apply (t : I) :
    stepHalf t = if (1 / 2 : ℝ) ≤ t.val then (1 : ℝ) else 0 := rfl

private lemma stepHalf_continuousAt_ne {t : I} (ht : t ≠ ⟨1 / 2, by norm_num, by norm_num⟩) :
    ContinuousAt stepHalf t := by
  have hne : (t : ℝ) ≠ 1 / 2 := fun h ↦ ht (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {s : I | (s : ℝ) < 1 / 2} :=
      isOpen_lt continuous_subtypeVal continuous_const
    exact (continuousOn_const (c := (0 : ℝ))).continuousAt
      (hopen.mem_nhds hlt) |>.congr (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun s hs ↦ by
        have hslt : (s : ℝ) < 1 / 2 := hs
        rw [stepHalf_apply]; split_ifs with h
        · exact absurd h (not_le.mpr hslt)
        · rfl)
  · have hopen : IsOpen {s : I | 1 / 2 < (s : ℝ)} :=
      isOpen_lt continuous_const continuous_subtypeVal
    exact (continuousOn_const (c := (1 : ℝ))).continuousAt
      (hopen.mem_nhds hgt) |>.congr (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun s hs ↦ by
        have hsgt : 1 / 2 < (s : ℝ) := hs
        rw [stepHalf_apply]; split_ifs with h
        · rfl
        · exact absurd (le_of_lt hsgt) h)

/-- The step path `stepHalf` has jump `1` at $t = 1/2$. -/
lemma stepHalf_jump_half :
    stepHalf.jump ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
  let t0 : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 < t0 := Subtype.coe_lt_coe.mp (by norm_num [t0])
  have hleft : stepHalf.leftLim t0 = 0 := by
    refine stepHalf.leftLim_eq_of_tendsto_nhdsLT h0 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hslt : (s : ℝ) < 1 / 2 := hs
    rw [stepHalf_apply]; split_ifs with h
    · exact absurd h (not_le.mpr hslt)
    · rfl
  rw [jump_def, hleft, stepHalf_apply]
  norm_num [t0]

/-- The step path `stepHalf` has zero jump at every $t \neq 1/2$. -/
lemma stepHalf_jump_ne_half {t : I} (ht : t ≠ ⟨1 / 2, by norm_num, by norm_num⟩) :
    stepHalf.jump t = 0 :=
  jump_eq_zero_of_continuousAt (stepHalf_continuousAt_ne ht)

/-- The step path `stepHalf` has exactly one jump exceeding $1/2$. -/
lemma stepHalf_jumpCountGt_half : stepHalf.jumpCountGt (1 / 2) = 1 := by
  let t0 : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hfin : stepHalf.jumpFinsetGt (1 / 2) = {t0} := by
    ext t
    rw [mem_jumpFinsetGt stepHalf (by norm_num : (0 : ℝ) < 1 / 2), Finset.mem_singleton]
    constructor
    · intro hgt
      by_contra hne
      rw [stepHalf_jump_ne_half hne, abs_zero] at hgt
      linarith
    · rintro rfl
      rw [stepHalf_jump_half, abs_one]
      norm_num
  rw [jumpCountGt_def, hfin, Finset.card_singleton]

/-- Strict threshold sharpness: `stepHalf` has zero jumps strictly exceeding $1$. -/
lemma stepHalf_jumpCountGt_one : stepHalf.jumpCountGt 1 = 0 := by
  rw [jumpCountGt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_jumpFinsetGt stepHalf zero_lt_one] at ht
  by_cases h : t = ⟨1 / 2, by norm_num, by norm_num⟩
  · subst h; rw [stepHalf_jump_half, abs_one] at ht; linarith
  · rw [stepHalf_jump_ne_half h, abs_zero] at ht; linarith

/-- The oscillation of `stepHalf` at scale $0$ vanishes. -/
lemma stepHalf_oscillation_zero : stepHalf.oscillation 0 = 0 :=
  stepHalf.oscillation_zero

/-- For every $\Delta > 0$, `stepHalf.oscillation Δ = 1`. -/
lemma stepHalf_oscillation_of_pos {Δ : ℝ} (hΔ : 0 < Δ) : stepHalf.oscillation Δ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (stepHalf.oscillation_le_iff hΔ.le).mpr fun s t _ ↦ ?_
    simp only [stepHalf_apply]
    split_ifs <;> norm_num
  · let δ : ℝ := min (Δ / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hΔ) (by norm_num)
    let s : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let t : I := ⟨1 / 2 - δ, by linarith [min_le_right (Δ / 2) (1 / 4 : ℝ)], by linarith⟩
    have hst : dist s t ≤ Δ := by
      change |(s : ℝ) - (t : ℝ)| ≤ Δ
      have hsub : (s : ℝ) - (t : ℝ) = δ := by simp [s, t]
      rw [hsub, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans (by linarith)
    have hval : |stepHalf s - stepHalf t| = 1 := by
      have hs_ge : (1 / 2 : ℝ) ≤ s.val := by norm_num [s]
      have ht_lt : ¬ (1 / 2 : ℝ) ≤ t.val := by change ¬ (1 / 2 : ℝ) ≤ 1 / 2 - δ; linarith
      simp only [stepHalf_apply, hs_ge, ht_lt, ↓reduceIte]
      norm_num
    calc (1 : ℝ) = |stepHalf s - stepHalf t| := hval.symm
      _ ≤ stepHalf.oscillation Δ := stepHalf.abs_sub_le_oscillation hΔ.le hst

private noncomputable def staircaseFun (t : I) : ℝ :=
  if t < 1 then 1 - 1 / (⌊1 / (1 - (t : ℝ))⌋₊ : ℝ) else 1

private lemma staircaseFun_eq_of_bounds {s : I} (hs1 : s < 1) {k : ℕ}
    (hlo : (k : ℝ) ≤ 1 / (1 - (s : ℝ))) (hhi : 1 / (1 - (s : ℝ)) < (k : ℝ) + 1) :
    staircaseFun s = 1 - 1 / (k : ℝ) := by
  have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  have hfl : ⌊1 / (1 - (s : ℝ))⌋₊ = k :=
    (Nat.floor_eq_iff (div_nonneg zero_le_one h1s.le)).mpr ⟨hlo, hhi⟩
  simp only [staircaseFun, hs1, ↓reduceIte, hfl]

private lemma isCadlagOnIcc_staircaseFun : IsCadlagOnIcc staircaseFun := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let k : ℕ := ⌊1 / (1 - (t : ℝ))⌋₊
    have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht
    have h_ub : (t : ℝ) < 1 - 1 / ((k : ℝ) + 1) := by
      have hfl : 1 / (1 - (t : ℝ)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : 1 / ((k : ℝ) + 1) < 1 - (t : ℝ) :=
        (one_div_lt (by positivity) h1t).mpr hfl
      linarith
    have hopen : IsOpen {s : I | (s : ℝ) < 1 - 1 / ((k : ℝ) + 1)} :=
      isOpen_lt continuous_subtypeVal continuous_const
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h_ub), self_mem_nhdsWithin] with s hs_lt hts
    have hs_lt' : (s : ℝ) < 1 - 1 / ((k : ℝ) + 1) := hs_lt
    have hs1 : s < 1 := Subtype.coe_lt_coe.mp (show (s : ℝ) < ((1 : I) : ℝ) by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      change (s : ℝ) < 1; linarith)
    have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
    have hks : (k : ℝ) ≤ 1 / (1 - (s : ℝ)) :=
      (Nat.floor_le (div_nonneg zero_le_one h1t.le)).trans
        (one_div_le_one_div_of_le h1s (by linarith [show (t : ℝ) < (s : ℝ) from hts]))
    have hsk : 1 / (1 - (s : ℝ)) < (k : ℝ) + 1 :=
      (one_div_lt h1s (by positivity)).mpr (by linarith)
    rw [staircaseFun_eq_of_bounds hs1 hks hsk, staircaseFun_eq_of_bounds ht
      (Nat.floor_le (div_nonneg zero_le_one h1t.le)) (Nat.lt_floor_add_one _)]
  · rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht1
    · refine ⟨1, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
      rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
      refine ⟨1 / ((n : ℝ) + 2), by positivity, fun s hs1 hds ↦ ?_⟩
      have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
      have hdist_lt : 1 - (s : ℝ) < 1 / ((n : ℝ) + 2) := by
        change |(s : ℝ) - (1 : ℝ)| < 1 / ((n : ℝ) + 2) at hds
        rwa [abs_of_neg (sub_neg.mpr (show (s : ℝ) < 1 from hs1)), neg_sub] at hds
      have hinv : ((n : ℝ) + 2) < 1 / (1 - (s : ℝ)) :=
        (lt_one_div (by positivity) h1s).mpr hdist_lt
      have hfl_ge : (n : ℝ) + 1 < (⌊1 / (1 - (s : ℝ))⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (1 / (1 - (s : ℝ)))
        linarith
      have hfl_pos : (0 : ℝ) < (⌊1 / (1 - (s : ℝ))⌋₊ : ℝ) := by linarith
      rw [Real.dist_eq, staircaseFun]
      split_ifs with h
      · have h1_inv : 1 / (⌊1 / (1 - (s : ℝ))⌋₊ : ℝ) < 1 / ((n : ℝ) + 1) :=
          (one_div_lt hfl_pos (by positivity)).mpr (by linarith)
        rw [show 1 - 1 / (⌊1 / (1 - (s : ℝ))⌋₊ : ℝ) - 1 =
          -(1 / (⌊1 / (1 - (s : ℝ))⌋₊ : ℝ)) by ring, abs_neg, abs_of_pos (one_div_pos.mpr hfl_pos)]
        exact h1_inv.trans hn
      · exact absurd hs1 h
    · have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
      have hxt : 1 < 1 / (1 - (t : ℝ)) :=
        (one_lt_div h1t).mpr (by linarith [show (0 : ℝ) < t.val from ht])
      by_cases hint : 1 / (1 - (t : ℝ)) = (⌊1 / (1 - (t : ℝ))⌋₊ : ℝ)
      · let k : ℕ := ⌊1 / (1 - (t : ℝ))⌋₊
        have hk2 : 2 ≤ k := by
          have hk_gt : (1 : ℝ) < (k : ℝ) := by rw [← hint]; exact hxt
          exact_mod_cast hk_gt
        have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have h_lb : 1 - 1 / ((k : ℝ) - 1) < (t : ℝ) := by
          have h2 : 1 / (k : ℝ) < 1 / ((k : ℝ) - 1) :=
            one_div_lt_one_div_of_lt hk_sub_pos (by linarith)
          have ht_eq : 1 - (t : ℝ) = 1 / (k : ℝ) := by
            have hne : (k : ℝ) ≠ 0 := by linarith
            have h1t' : 1 - (t : ℝ) ≠ 0 := h1t.ne'
            field_simp [hne, h1t'] at hint ⊢
            linarith
          linarith
        refine ⟨1 - 1 / ((k - 1 : ℕ) : ℝ), tendsto_const_nhds.congr' ?_⟩
        have hopen : IsOpen {s : I | 1 - 1 / ((k : ℝ) - 1) < (s : ℝ)} :=
          isOpen_lt continuous_const continuous_subtypeVal
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h_lb), self_mem_nhdsWithin] with s hs hst
        have hs' : 1 - 1 / ((k : ℝ) - 1) < (s : ℝ) := hs
        have hs1 : s < 1 := lt_trans hst ht1
        have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
        have hinv1 : ((k : ℝ) - 1) < 1 / (1 - (s : ℝ)) :=
          (lt_one_div hk_sub_pos h1s).mpr (by linarith)
        have hinv2 : 1 / (1 - (s : ℝ)) < (k : ℝ) := by
          have h1 := one_div_lt_one_div_of_lt h1t
            (show 1 - (t : ℝ) < 1 - (s : ℝ) by linarith [show (s : ℝ) < (t : ℝ) from hst])
          rwa [hint] at h1
        have hlo' : ((k - 1 : ℕ) : ℝ) ≤ 1 / (1 - (s : ℝ)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hinv1.le
        have hhi' : 1 / (1 - (s : ℝ)) < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
        exact (staircaseFun_eq_of_bounds hs1 hlo' hhi').symm
      · let k : ℕ := ⌊1 / (1 - (t : ℝ))⌋₊
        have hk_pos : 1 ≤ k := Nat.floor_pos.mpr hxt.le
        have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have h_lt : (k : ℝ) < 1 / (1 - (t : ℝ)) :=
          lt_of_le_of_ne (Nat.floor_le (div_nonneg zero_le_one h1t.le)) (Ne.symm hint)
        have h_lb : 1 - 1 / (k : ℝ) < (t : ℝ) := by
          have h1 : 1 - (t : ℝ) < 1 / (k : ℝ) := (lt_one_div hk_rpos h1t).mp h_lt
          linarith
        refine ⟨1 - 1 / (k : ℝ), tendsto_const_nhds.congr' ?_⟩
        have hopen : IsOpen {s : I | 1 - 1 / (k : ℝ) < (s : ℝ)} :=
          isOpen_lt continuous_const continuous_subtypeVal
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h_lb), self_mem_nhdsWithin] with s hs hst
        have hs' : 1 - 1 / (k : ℝ) < (s : ℝ) := hs
        have hs1 : s < 1 := lt_trans hst ht1
        have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
        have hks : (k : ℝ) ≤ 1 / (1 - (s : ℝ)) :=
          (le_one_div hk_rpos h1s).mpr (by linarith)
        have hsk : 1 / (1 - (s : ℝ)) < (k : ℝ) + 1 :=
          (one_div_lt_one_div_of_lt h1t (by linarith [show (s : ℝ) < (t : ℝ) from hst])).trans
            (Nat.lt_floor_add_one _)
        exact (staircaseFun_eq_of_bounds hs1 hks hsk).symm

/-- Sharpness of $0 < c$ in `finite_jumpSetGt`: there exists $f \in \mathcal{D}[0, 1]$ with
infinitely many positive jumps ($f.\mathrm{jumpSetGt}(0)$ is infinite). -/
theorem exists_infinite_jumpSetGt_zero : ∃ f : SkorokhodD01, ¬ (f.jumpSetGt 0).Finite := by
  let f : SkorokhodD01 := ⟨staircaseFun, isCadlagOnIcc_staircaseFun⟩
  refine ⟨f, fun hfin ↦ ?_⟩
  let seq : ℕ → I := fun k ↦ ⟨1 - 1 / ((k : ℝ) + 2),
    by have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
       linarith,
    by have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
       linarith⟩
  have hseq_inj : Function.Injective seq := fun k₁ k₂ heq ↦ by
    have h1 := congrArg Subtype.val heq
    change 1 - 1 / ((k₁ : ℝ) + 2) = 1 - 1 / ((k₂ : ℝ) + 2) at h1
    have h2 : ((k₁ : ℝ) + 2) = ((k₂ : ℝ) + 2) := by
      have hk₁ : (k₁ : ℝ) + 2 ≠ 0 := by positivity
      have hk₂ : (k₂ : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk₁, hk₂] at h1; linarith
    exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  have hseq_mem : ∀ k : ℕ, seq k ∈ f.jumpSetGt 0 := fun k ↦ by
    have hk0 : (0 : I) < seq k := by
      rw [← Subtype.coe_lt_coe]
      change (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2)
      have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
      linarith
    have hk1 : seq k < 1 := by
      rw [← Subtype.coe_lt_coe]
      change 1 - 1 / ((k : ℝ) + 2) < 1
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have h1k : 1 / (1 - (seq k : ℝ)) = ((k + 2 : ℕ) : ℝ) := by
      change 1 / (1 - (1 - 1 / ((k : ℝ) + 2))) = _; push_cast; ring_nf; simp
    have hfk : f (seq k) = 1 - 1 / ((k : ℝ) + 2) := by
      change staircaseFun (seq k) = _
      simp only [staircaseFun, hk1, ↓reduceIte, h1k, Nat.floor_natCast]
      push_cast; rfl
    have hleft_k : f.leftLim (seq k) = 1 - 1 / ((k : ℝ) + 1) := by
      refine f.leftLim_eq_of_tendsto_nhdsLT hk0 (tendsto_const_nhds.congr' ?_)
      have h_lb : 1 - 1 / ((k : ℝ) + 1) < (seq k : ℝ) := by
        change 1 - 1 / ((k : ℝ) + 1) < 1 - 1 / ((k : ℝ) + 2)
        have : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      have hopen : IsOpen {s : I | 1 - 1 / ((k : ℝ) + 1) < (s : ℝ)} :=
        isOpen_lt continuous_const continuous_subtypeVal
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h_lb), self_mem_nhdsWithin] with s hs hsk
      have hs' : 1 - 1 / ((k : ℝ) + 1) < (s : ℝ) := hs
      have hs1 : s < 1 := lt_trans hsk hk1
      have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
      have hlo : ((k + 1 : ℕ) : ℝ) ≤ 1 / (1 - (s : ℝ)) := by
        push_cast
        exact (le_one_div (by positivity) h1s).mpr (by linarith)
      have hhi : 1 / (1 - (s : ℝ)) < ((k + 1 : ℕ) : ℝ) + 1 := by
        have h1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 - (s : ℝ) := by
          rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
          have : (s : ℝ) < 1 - 1 / ((k : ℝ) + 2) := hsk
          linarith
        exact (one_div_lt h1s (by positivity)).mpr h1
      have hsym := (staircaseFun_eq_of_bounds hs1 hlo hhi).symm
      push_cast at hsym
      exact hsym
    rw [mem_jumpSetGt, jump_def, hfk, hleft_k]
    have hlt : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact (Set.infinite_range_of_injective hseq_inj).not_finite
    (hfin.subset (Set.range_subset_iff.mpr hseq_mem))

end Witnesses

end SkorokhodD01

/-! ### Part 6: $J_1$ Perturbation Bounds and Jump Matching -/

section J1PerturbationAndJumpMatching

open SkorokhodD01

/-- Additive $J_1$ perturbation inequality:
$d_{J_1}(x_1 + x_2, y_1 + y_2) \le d_{J_1}(x_1, y_1) + \|x_2 - y_2\|_\infty +
\mathrm{oscillation}(y_2, 2 d_{J_1}(x_1, y_1))$. -/
theorem skorokhodJ1Dist_add_le (x₁ x₂ y₁ y₂ : SkorokhodD01) :
    skorokhodJ1Dist (x₁ + x₂) (y₁ + y₂) ≤
      skorokhodJ1Dist x₁ y₁ + (⨆ t : I, |x₂ t - y₂ t|) +
        y₂.oscillation (2 * skorokhodJ1Dist x₁ y₁) := by
  set d₁ := skorokhodJ1Dist x₁ y₁
  set d₂ := ⨆ t : I, |x₂ t - y₂ t|
  rcases eq_or_lt_of_le (skorokhodJ1Dist_nonneg x₁ y₁) with hd0 | hd_pos
  · have hxy : x₁ = y₁ := eq_of_skorokhodJ1Dist_eq_zero hd0.symm
    have hd1 : d₁ = 0 := hd0.symm
    rw [hxy, hd1, mul_zero, y₂.oscillation_zero, zero_add, add_zero]
    refine (skorokhodJ1Dist_le_cost (y₁ + x₂) (y₁ + y₂) 1).trans ?_
    refine skorokhodJ1Cost_le (fun t ↦ ?_) (fun t ↦ ?_)
    · simpa using iSup_abs_sub_nonneg x₂ y₂
    · rw [TimeChange01.one_apply, SkorokhodD01.add_apply, SkorokhodD01.add_apply]
      have heq : y₁ t + x₂ t - (y₁ t + y₂ t) = x₂ t - y₂ t := by ring
      rw [heq]
      exact abs_sub_le_iSup_abs_sub x₂ y₂ t
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ζ : ℝ := min d₁ ε
    have hζ : 0 < ζ := lt_min hd_pos hε
    rcases exists_timeChange01_skorokhodJ1Cost_lt (lt_add_of_pos_right d₁ hζ) with ⟨lam, hlam⟩
    have hcost_bound : skorokhodJ1Cost x₁ y₁ lam ≤ d₁ + ζ := hlam.le
    have hlam_le_2d : skorokhodJ1Cost x₁ y₁ lam ≤ 2 * d₁ := by
      linarith [min_le_left d₁ ε]
    have hlam_le_eps : skorokhodJ1Cost x₁ y₁ lam ≤ d₁ + ε := by
      linarith [min_le_right d₁ ε]
    refine (skorokhodJ1Dist_le_cost (x₁ + x₂) (y₁ + y₂) lam).trans ?_
    refine skorokhodJ1Cost_le (fun t ↦ ?_) (fun t ↦ ?_)
    · have ht := (abs_timeChange_sub_le_skorokhodJ1Cost x₁ y₁ lam t).trans hlam_le_eps
      linarith [iSup_abs_sub_nonneg x₂ y₂, y₂.oscillation_nonneg (2 * d₁)]
    · rw [SkorokhodD01.add_apply, SkorokhodD01.add_apply]
      have hdecomp : (x₁ (lam t) + x₂ (lam t)) - (y₁ t + y₂ t) =
          (x₁ (lam t) - y₁ t) + (x₂ (lam t) - y₂ (lam t)) + (y₂ (lam t) - y₂ t) := by ring
      rw [hdecomp]
      have h1 : |x₁ (lam t) - y₁ t| ≤ d₁ + ε :=
        (abs_apply_sub_le_skorokhodJ1Cost x₁ y₁ lam t).trans hlam_le_eps
      have h2 : |x₂ (lam t) - y₂ (lam t)| ≤ d₂ := abs_sub_le_iSup_abs_sub x₂ y₂ (lam t)
      have hdist_lam : dist (lam t) t ≤ 2 * d₁ := by
        change |(lam t : ℝ) - (t : ℝ)| ≤ 2 * d₁
        exact (abs_timeChange_sub_le_skorokhodJ1Cost x₁ y₁ lam t).trans hlam_le_2d
      have h3 : |y₂ (lam t) - y₂ t| ≤ y₂.oscillation (2 * d₁) :=
        y₂.abs_sub_le_oscillation (by linarith) hdist_lam
      linarith [abs_add_le ((x₁ (lam t) - y₁ t) + (x₂ (lam t) - y₂ (lam t))) (y₂ (lam t) - y₂ t),
        abs_add_le (x₁ (lam t) - y₁ t) (x₂ (lam t) - y₂ (lam t))]

/-- Metric-distance form of `skorokhodJ1Dist_add_le` on `SkorokhodD01`. -/
theorem SkorokhodD01.dist_add_le (x₁ x₂ y₁ y₂ : SkorokhodD01) :
    dist (x₁ + x₂) (y₁ + y₂) ≤
      dist x₁ y₁ + (⨆ t : I, |x₂ t - y₂ t|) + y₂.oscillation (2 * dist x₁ y₁) := by
  simpa only [SkorokhodD01.dist_eq] using skorokhodJ1Dist_add_le x₁ x₂ y₁ y₂

/-- Quantitative $J_1$ jump-matching embedding: if $d_{J_1}(x, y) \le r$ and
$c_1 + 2 r \le c_2$ with $c_1 > 0$ and $r \ge 0$, then every jump of $x$ larger than $c_2$ matches
injectively to a jump of $y$ larger than $c_1$ within time distance $r$. -/
theorem exists_inj_jumpFinsetGt_of_skorokhodJ1Dist_le (x y : SkorokhodD01)
    {r c₁ c₂ : ℝ} (hr : 0 ≤ r) (hc₁ : 0 < c₁) (hc : c₁ + 2 * r ≤ c₂)
    (hdist : skorokhodJ1Dist x y ≤ r) :
    ∃ φ : x.jumpFinsetGt c₂ ↪ y.jumpFinsetGt c₁,
      ∀ t : x.jumpFinsetGt c₂, |((φ t : I) : ℝ) - ((t : I) : ℝ)| ≤ r := by
  classical
  let Sx : Finset I := x.jumpFinsetGt c₂
  let Sy : Finset I := y.jumpFinsetGt c₁
  by_cases hne : Sx.Nonempty
  · have hc₂ : 0 < c₂ := by linarith
    let d₁ : ℝ := Sx.inf' hne fun t ↦ |x.jump t| - c₂
    have hd₁ : 0 < d₁ := (Finset.lt_inf'_iff hne).mpr fun t ht ↦ by
      rw [mem_jumpFinsetGt x hc₂] at ht
      linarith
    let η₁ : ℝ := d₁ / 4
    have hη₁ : 0 < η₁ := by dsimp only [η₁]; linarith
    let P : Finset (I × I) := (Sx ×ˢ Sy).filter fun p ↦ r < |(p.2 : ℝ) - (p.1 : ℝ)|
    let η₂ : ℝ := if hP : P.Nonempty then
        (P.inf' hP fun p ↦ |(p.2 : ℝ) - (p.1 : ℝ)| - r) / 2
      else 1
    have hη₂ : 0 < η₂ := by
      dsimp only [η₂]
      split_ifs with hP
      · refine half_pos ((Finset.lt_inf'_iff hP).mpr fun p hp ↦ ?_)
        exact sub_pos.mpr (Finset.mem_filter.mp hp).2
      · exact zero_lt_one
    have hη₂_close : ∀ t ∈ Sx, ∀ s ∈ Sy, |(s : ℝ) - (t : ℝ)| < r + η₂ →
        |(s : ℝ) - (t : ℝ)| ≤ r := by
      intro t ht s hs hlt
      by_contra! hgt
      have hp : (t, s) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hs⟩, hgt⟩
      have hP : P.Nonempty := ⟨(t, s), hp⟩
      have hle : 2 * η₂ ≤ |(s : ℝ) - (t : ℝ)| - r := by
        have hinf := Finset.inf'_le (fun p : I × I ↦ |(p.2 : ℝ) - (p.1 : ℝ)| - r) hp
        have hη₂_eq : η₂ = (P.inf' hP fun p ↦ |(p.2 : ℝ) - (p.1 : ℝ)| - r) / 2 := by
          dsimp only [η₂]; split_ifs; rfl
        linarith
      linarith
    let η : ℝ := min η₁ η₂
    have hη : 0 < η := lt_min hη₁ hη₂
    rcases exists_timeChange01_skorokhodJ1Cost_lt (hdist.trans_lt (lt_add_of_pos_right r hη)) with
      ⟨lam, hlam⟩
    have hs_prop : ∀ t ∈ Sx, lam⁻¹ t ∈ Sy ∧ |((lam⁻¹ t : I) : ℝ) - (t : ℝ)| ≤ r := by
      intro t ht
      have ht0 : 0 < t := lt_of_le_of_ne unitInterval.nonneg' fun h ↦
        zero_notMem_jumpFinsetGt x hc₂.le (h ▸ ht)
      let s : I := lam⁻¹ t
      have hs0 : 0 < s := by
        simpa [s] using lam⁻¹.strictMono ht0
      have hlam_s : lam s = t := lam.apply_inv_apply t
      have hval : |x t - y s| < r + η := by
        simpa [hlam_s] using (abs_apply_sub_le_skorokhodJ1Cost x y lam s).trans_lt hlam
      have hleft_tend : Tendsto (fun u : I ↦ |x (lam u) - y u|) (𝓝[<] s)
          (𝓝 |x.leftLim t - y.leftLim s|) := by
        have hx_tend : Tendsto (fun u : I ↦ x (lam u)) (𝓝[<] s) (𝓝 (x.leftLim t)) :=
          (x.tendsto_nhdsLT_leftLim ht0).comp (hlam_s ▸ lam.tendsto_nhdsLT s)
        exact (hx_tend.sub (y.tendsto_nhdsLT_leftLim hs0)).abs
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
      have hleft_le : |x.leftLim t - y.leftLim s| ≤ skorokhodJ1Cost x y lam :=
        le_of_tendsto hleft_tend
          (Eventually.of_forall fun u ↦ abs_apply_sub_le_skorokhodJ1Cost x y lam u)
      have hleft : |x.leftLim t - y.leftLim s| < r + η := hleft_le.trans_lt hlam
      have hd₁_t : 4 * η ≤ |x.jump t| - c₂ := by
        have hinf : d₁ ≤ |x.jump t| - c₂ := Finset.inf'_le (fun u : I ↦ |x.jump u| - c₂) ht
        have hη_le : η ≤ d₁ / 4 := min_le_left η₁ η₂
        linarith
      have hjump_sub : |x.jump t| - |y.jump s| ≤ |x t - y s| + |x.leftLim t - y.leftLim s| := by
        rw [jump_def, jump_def]
        have hid : (x t - x.leftLim t) - (y s - y.leftLim s) =
            (x t - y s) - (x.leftLim t - y.leftLim s) := by ring
        linarith [abs_sub_abs_le_abs_sub (x t - x.leftLim t) (y s - y.leftLim s),
          hid ▸ abs_sub (x t - y s) (x.leftLim t - y.leftLim s)]
      have hs_mem : s ∈ Sy := by
        rw [mem_jumpFinsetGt y hc₁]
        linarith
      have hs_time : |(s : ℝ) - (t : ℝ)| < r + η := by
        have h1 := (abs_timeChange_sub_le_skorokhodJ1Cost x y lam s).trans_lt hlam
        rwa [hlam_s, abs_sub_comm] at h1
      exact ⟨hs_mem, hη₂_close t ht s hs_mem
        (hs_time.trans_le (by linarith [min_le_right η₁ η₂]))⟩
    refine ⟨⟨fun t ↦ ⟨lam⁻¹ t.val, (hs_prop t.val t.property).1⟩, fun t₁ t₂ heq ↦ ?_⟩,
      fun t ↦ (hs_prop t.val t.property).2⟩
    have hlam_eq : lam⁻¹ t₁.val = lam⁻¹ t₂.val := congrArg Subtype.val heq
    exact Subtype.ext (lam⁻¹.injective hlam_eq)
  · have h_empty : IsEmpty Sx := ⟨fun t ↦ hne ⟨t.val, t.property⟩⟩
    exact ⟨Function.Embedding.ofIsEmpty, fun t ↦ (IsEmpty.false t).elim⟩

/-- Monotonicity of jump counts under $J_1$-proximity: if $d_{J_1}(x, y) \le r$ and
$c_1 + 2 r \le c_2$ with $0 < c_1$ and $0 \le r$, then `x.jumpCountGt c₂ ≤ y.jumpCountGt c₁`. -/
theorem jumpCountGt_le_of_skorokhodJ1Dist_le (x y : SkorokhodD01)
    {r c₁ c₂ : ℝ} (hr : 0 ≤ r) (hc₁ : 0 < c₁) (hc : c₁ + 2 * r ≤ c₂)
    (hdist : skorokhodJ1Dist x y ≤ r) :
    x.jumpCountGt c₂ ≤ y.jumpCountGt c₁ := by
  rcases exists_inj_jumpFinsetGt_of_skorokhodJ1Dist_le x y hr hc₁ hc hdist with ⟨φ, _⟩
  simpa [jumpCountGt_def] using Fintype.card_le_of_injective φ φ.injective

/-- Two-sided jump-count sandwich under $J_1$-proximity: if $d_{J_1}(x, y) \le r$ ($r \ge 0$) and
$0 < c_1$, $c_1 + 2 r \le c_2$, $c_2 + 2 r \le c_3$, then
`y.jumpCountGt c₃ ≤ x.jumpCountGt c₂ ∧ x.jumpCountGt c₂ ≤ y.jumpCountGt c₁`. -/
theorem jumpCountGt_sandwich_of_skorokhodJ1Dist_le (x y : SkorokhodD01)
    {r c₁ c₂ c₃ : ℝ} (hr : 0 ≤ r) (hc₁ : 0 < c₁) (h12 : c₁ + 2 * r ≤ c₂)
    (h23 : c₂ + 2 * r ≤ c₃) (hdist : skorokhodJ1Dist x y ≤ r) :
    y.jumpCountGt c₃ ≤ x.jumpCountGt c₂ ∧ x.jumpCountGt c₂ ≤ y.jumpCountGt c₁ := by
  have hc₂ : 0 < c₂ := by linarith
  refine ⟨jumpCountGt_le_of_skorokhodJ1Dist_le y x hr hc₂ h23 ?_,
    jumpCountGt_le_of_skorokhodJ1Dist_le x y hr hc₁ h12 hdist⟩
  rwa [skorokhodJ1Dist_comm]

end J1PerturbationAndJumpMatching

end ProbabilityTheory

