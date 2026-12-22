module

public import PaperLib.Probability.SkorokhodSpace.Compactness
public import PaperLib.Probability.SkorokhodSpace.TimeReversal

/-!
# Earliest Maximizer (`argmax`) Functional on $\mathcal{D}[0, 1]$

This module develops the pointwise-modulus operation `ProbabilityTheory.SkorokhodD01.abs` and
the earliest-maximizer functional (`argmaxFunctionalI`, `argmaxFunctional`,
`argmaxAbsFunctionalI`, `argmaxAbsFunctional`) on Billingsley's Skorokhod space
`ProbabilityTheory.SkorokhodD01` ($\mathcal{D}[0, 1]$), following Ferger (2017, Lemmas A.2–A.4).

## Main declarations

- **Pointwise modulus path**: `SkorokhodD01.abs`, `SkorokhodD01.leftLim_abs`,
  `lipschitzWith_skorokhodD01_abs`, `continuous_skorokhodD01_abs`, `measurable_skorokhodD01_abs`,
  `supFunctional_abs` (in `ProbabilityTheory`).
- **Argmax set and earliest maximizer (Ferger Lemma A.2)**: `argmaxSetI`,
  `upperSemicontinuous_max_apply_leftLim`, `argmaxSetI_nonempty`, `isClosed_argmaxSetI`,
  `argmaxFunctionalI`, `argmaxFunctional`, `argmaxAbsFunctionalI`, `argmaxAbsFunctional`,
  `argmaxFunctionalI_mem_argmaxSetI`, `max_apply_leftLim_argmaxFunctionalI`,
  `argmaxFunctionalI_le_of_mem`, `argmaxFunctional_ofContinuous`,
  `argmaxAbsFunctional_ofContinuous`.
- **Borel measurability (Ferger Lemma A.3)**: `argmaxFunctionalI_le_iff`,
  `measurable_argmaxFunctionalI`, `measurable_argmaxFunctional`,
  `measurable_argmaxAbsFunctionalI`, `measurable_argmaxAbsFunctional`.
- **Continuity at unique maximizers & sharpness (Ferger Lemma A.4)**:
  `forall_abs_sub_lt_of_dist_ofContinuous_lt`, `continuousAt_argmaxFunctionalI_ofContinuous`,
  `continuousAt_argmaxFunctional_ofContinuous`, `continuousAt_argmaxAbsFunctionalI_ofContinuous`,
  `continuousAt_argmaxAbsFunctional_ofContinuous`,
  `not_continuousAt_argmaxAbsFunctional_const_one`, `not_continuousAt_argmaxFunctional_const_one`,
  `quadraticPeakPath`, `continuousAt_argmaxFunctional_quadratic_half`,
  `continuousAt_argmaxAbsFunctional_quadratic_half`.

## References

* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

/-! ### Part 1: Pointwise Modulus Path `SkorokhodD01.abs` -/

namespace SkorokhodD01

/-- Pointwise absolute value $t \mapsto |f(t)|$ of a càdlàg path $f \in \mathcal{D}[0, 1]$. -/
@[expose]
def abs (f : SkorokhodD01) : SkorokhodD01 :=
  ⟨fun t ↦ |f t|, f.isCadlag.abs⟩

lemma abs_def (f : SkorokhodD01) : f.abs = ⟨fun t ↦ |f t|, f.isCadlag.abs⟩ := rfl

@[simp, grind =]
lemma abs_apply (f : SkorokhodD01) (t : I) : f.abs t = |f t| := rfl

@[simp]
lemma abs_const (c : ℝ) : (const c).abs = const |c| := by ext t; simp

@[simp]
lemma abs_zero : (0 : SkorokhodD01).abs = 0 := by ext t; simp

@[simp]
lemma abs_neg (f : SkorokhodD01) : (-f).abs = f.abs := by ext t; simp

@[simp]
lemma abs_abs (f : SkorokhodD01) : f.abs.abs = f.abs := by ext t; simp

lemma abs_ofContinuous (g : C(I, ℝ)) :
    (ofContinuous g).abs = ofContinuous ⟨fun t ↦ |g t|, g.continuous.abs⟩ := by
  ext t; simp

/-- Compatibility of `SkorokhodD01.abs` with left limits: `f.abs.leftLim t = |f.leftLim t|`
for all $t \in [0, 1]$. -/
@[simp, grind =]
lemma leftLim_abs (f : SkorokhodD01) (t : I) : f.abs.leftLim t = |f.leftLim t| := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
  · rw [← ht, leftLim_zero, leftLim_zero, abs_apply]
  · refine f.abs.leftLim_eq_of_tendsto_nhdsLT ht ?_
    exact (continuous_abs.continuousAt.tendsto.comp (f.tendsto_nhdsLT_leftLim ht)).congr
      fun _ ↦ rfl

end SkorokhodD01

/-- The $J_1$ alignment cost does not increase under pointwise absolute value. -/
lemma skorokhodJ1Cost_abs_le (f g : SkorokhodD01) (lam : TimeChange01) :
    skorokhodJ1Cost f.abs g.abs lam ≤ skorokhodJ1Cost f g lam := by
  refine skorokhodJ1Cost_le (fun t ↦ abs_timeChange_sub_le_skorokhodJ1Cost f g lam t) fun t ↦ ?_
  rw [SkorokhodD01.abs_apply, SkorokhodD01.abs_apply]
  exact (abs_abs_sub_abs_le_abs_sub (f (lam t)) (g t)).trans
    (abs_apply_sub_le_skorokhodJ1Cost f g lam t)

/-- The Skorokhod $J_1$ distance is $1$-contractive under pointwise absolute value. -/
lemma skorokhodJ1Dist_abs_le (f g : SkorokhodD01) :
    skorokhodJ1Dist f.abs g.abs ≤ skorokhodJ1Dist f g :=
  le_ciInf fun lam ↦ (skorokhodJ1Dist_le_cost f.abs g.abs lam).trans
    (skorokhodJ1Cost_abs_le f g lam)

/-- The pointwise absolute-value map `SkorokhodD01.abs` is $1$-Lipschitz for $d_{J_1}$. -/
theorem lipschitzWith_skorokhodD01_abs : LipschitzWith 1 SkorokhodD01.abs :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    simpa [SkorokhodD01.dist_eq] using skorokhodJ1Dist_abs_le f g

/-- The pointwise absolute-value map `SkorokhodD01.abs` is continuous for $d_{J_1}$. -/
@[continuity, fun_prop]
theorem continuous_skorokhodD01_abs : Continuous SkorokhodD01.abs :=
  lipschitzWith_skorokhodD01_abs.continuous

/-- The pointwise absolute-value map `SkorokhodD01.abs` is Borel measurable on `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_skorokhodD01_abs : Measurable SkorokhodD01.abs :=
  continuous_skorokhodD01_abs.measurable

/-- Compatibility of `SkorokhodD01.abs` with supremum functionals:
`supFunctional f.abs = supAbsFunctional f`. -/
@[simp]
lemma supFunctional_abs (f : SkorokhodD01) : supFunctional f.abs = supAbsFunctional f := by
  rw [supFunctional_def, supAbsFunctional_def]; rfl

/-! ### Part 2: Attainment, Closedness, and Earliest Maximizer (Ferger Lemma A.2) -/

/-- For every $f \in \mathcal{D}[0, 1]$ and $t \in [0, 1]$, the left limit satisfies
$f(t-) \le \sup_{s \in [0, 1]} f(s)$. -/
lemma SkorokhodD01.leftLim_le_supFunctional (f : SkorokhodD01) (t : I) :
    f.leftLim t ≤ supFunctional f := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
  · rw [← ht, SkorokhodD01.leftLim_zero]; exact le_supFunctional f 0
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact le_of_tendsto (f.tendsto_nhdsLT_leftLim ht)
      (Eventually.of_forall fun s ↦ le_supFunctional f s)

/-- For every $f \in \mathcal{D}[0, 1]$ and $t \in [0, 1]$,
$\max(f(t), f(t-)) \le \sup_{s \in [0, 1]} f(s)$. -/
lemma SkorokhodD01.max_apply_leftLim_le_supFunctional (f : SkorokhodD01) (t : I) :
    max (f t) (f.leftLim t) ≤ supFunctional f :=
  max_le (le_supFunctional f t) (f.leftLim_le_supFunctional t)

private lemma upperSemicontinuousAt_right_bound (f : SkorokhodD01) (t : I) {y : ℝ}
    (hft : f t < y) (hfL : f.leftLim t < y) :
    ∃ δ₁ > 0, ∀ s : I, t ≤ s → (s : ℝ) < (t : ℝ) + δ₁ →
      max (f s) (f.leftLim s) < y := by
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht1
  · refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    rw [le_antisymm unitInterval.le_one' hs]
    exact max_lt hft hfL
  · let m : ℝ := (f t + y) / 2
    have hm_lt : m < y := by dsimp only [m]; linarith
    rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT ht1)
        ((y - f t) / 2) (by linarith) with ⟨δ₁, hδ₁, hδ₁_lt⟩
    refine ⟨δ₁, hδ₁, fun s hts hs ↦ ?_⟩
    rcases eq_or_lt_of_le hts with rfl | hts_lt
    · exact max_lt hft hfL
    · have hf_bound : ∀ u : I, t < u → (u : ℝ) < (t : ℝ) + δ₁ → f u < m := by
        intro u htu hu
        have hdu : dist u t < δ₁ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (show (t : ℝ) < u from htu))]
          linarith
        have hval := hδ₁_lt htu hdu
        rw [Real.dist_eq] at hval
        dsimp only [m]; linarith [(abs_lt.mp hval).2]
      have hfs : f s < y := (hf_bound s hts_lt hs).trans hm_lt
      have hs_pos : 0 < s := lt_of_le_of_lt unitInterval.nonneg' hts_lt
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hts_lt⟩
      have hLs : f.leftLim s ≤ m := by
        refine le_of_tendsto (f.tendsto_nhdsLT_leftLim hs_pos) ?_
        filter_upwards [Ioo_mem_nhdsLT hts_lt] with u hu
        exact (hf_bound u hu.1 ((show (u : ℝ) < (s : ℝ) from hu.2).trans hs)).le
      exact max_lt hfs (hLs.trans_lt hm_lt)

private lemma upperSemicontinuousAt_left_bound (f : SkorokhodD01) (t : I) {y : ℝ}
    (hfL : f.leftLim t < y) :
    ∃ δ₂ > 0, ∀ s : I, s < t → (t : ℝ) - δ₂ < (s : ℝ) →
      max (f s) (f.leftLim s) < y := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht0
  · refine ⟨1, zero_lt_one, fun s hst _ ↦ ?_⟩
    exact absurd (ht0 ▸ hst) (not_lt_of_ge unitInterval.nonneg')
  · let m : ℝ := (f.leftLim t + y) / 2
    have hm_lt : m < y := by dsimp only [m]; linarith
    rcases Metric.tendsto_nhdsWithin_nhds.mp (f.tendsto_nhdsLT_leftLim ht0)
        ((y - f.leftLim t) / 2) (by linarith) with ⟨δ₂, hδ₂, hδ₂_lt⟩
    refine ⟨δ₂, hδ₂, fun s hst hs ↦ ?_⟩
    have hf_bound : ∀ u : I, u < t → (t : ℝ) - δ₂ < (u : ℝ) → f u < m := by
      intro u hut hu
      have hdu : dist u t < δ₂ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (show (u : ℝ) < t from hut))]
        linarith
      have hval := hδ₂_lt hut hdu
      rw [Real.dist_eq] at hval
      dsimp only [m]; linarith [(abs_lt.mp hval).2]
    have hfs : f s < m := hf_bound s hst hs
    have hLs : f.leftLim s ≤ m := by
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with hs0 | hs0
      · rw [← hs0, SkorokhodD01.leftLim_zero]; exact (hs0 ▸ hfs).le
      · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
        have hopen : IsOpen {u : I | (t : ℝ) - δ₂ < (u : ℝ)} :=
          isOpen_lt continuous_const continuous_subtypeVal
        refine le_of_tendsto (f.tendsto_nhdsLT_leftLim hs0) ?_
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs), self_mem_nhdsWithin] with u hu1 hu2
        exact (hf_bound u (lt_trans hu2 hst) hu1).le
    exact max_lt (hfs.trans hm_lt) (hLs.trans_lt hm_lt)

/-- For every $f \in \mathcal{D}[0, 1]$, the upper envelope $t \mapsto \max(f(t), f(t-))$ is
upper semicontinuous on $[0, 1]$. -/
theorem upperSemicontinuous_max_apply_leftLim (f : SkorokhodD01) :
    UpperSemicontinuous (fun t : I ↦ max (f t) (f.leftLim t)) := by
  intro t y hy
  rcases max_lt_iff.mp hy with ⟨hft, hfL⟩
  rcases upperSemicontinuousAt_right_bound f t hft hfL with ⟨δ₁, hδ₁, hR⟩
  rcases upperSemicontinuousAt_left_bound f t hfL with ⟨δ₂, hδ₂, hL⟩
  have hopen : IsOpen {s : I | (t : ℝ) - δ₂ < (s : ℝ) ∧ (s : ℝ) < (t : ℝ) + δ₁} :=
    (isOpen_lt continuous_const continuous_subtypeVal).inter
      (isOpen_lt continuous_subtypeVal continuous_const)
  filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with s hs
  rcases le_or_gt t s with hts | hst
  · exact hR s hts hs.2
  · exact hL s hst hs.1

/-- The set of points in `[0, 1]` where $f$ or its left limit attains $\sup_{t \in [0, 1]} f(t)$:
`argmaxSetI f = {t : I | max (f t) (f.leftLim t) = supFunctional f}`. -/
@[expose]
def argmaxSetI (f : SkorokhodD01) : Set unitInterval :=
  {t : I | max (f t) (f.leftLim t) = supFunctional f}

lemma argmaxSetI_def (f : SkorokhodD01) :
    argmaxSetI f = {t : I | max (f t) (f.leftLim t) = supFunctional f} := rfl

@[simp, grind =]
lemma mem_argmaxSetI_iff (f : SkorokhodD01) (t : I) :
    t ∈ argmaxSetI f ↔ max (f t) (f.leftLim t) = supFunctional f := Iff.rfl

/-- **Supremum attainment**: for every $f \in \mathcal{D}[0, 1]$, the supremum `supFunctional f`
is attained by $\max(f(t), f(t-))$ at some $t \in [0, 1]$. -/
theorem argmaxSetI_nonempty (f : SkorokhodD01) : (argmaxSetI f).Nonempty := by
  obtain ⟨t₀, _, ht₀⟩ :=
    ((upperSemicontinuous_max_apply_leftLim f).upperSemicontinuousOn Set.univ).exists_isMaxOn
      (Set.univ_nonempty (α := I)) isCompact_univ
  refine ⟨t₀, le_antisymm (f.max_apply_leftLim_le_supFunctional t₀) (supFunctional_le fun t ↦ ?_)⟩
  exact (le_max_left (f t) (f.leftLim t)).trans (ht₀ (Set.mem_univ t))

/-- **Closedness of the attainment set**: `argmaxSetI f` is a closed subset of `[0, 1]`. -/
theorem isClosed_argmaxSetI (f : SkorokhodD01) : IsClosed (argmaxSetI f) := by
  have heq : argmaxSetI f =
      (fun t : I ↦ max (f t) (f.leftLim t)) ⁻¹' Set.Ici (supFunctional f) := by
    ext t
    simp only [mem_argmaxSetI_iff, mem_preimage, mem_Ici]
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (f.max_apply_leftLim_le_supFunctional t) h⟩
  rw [heq]
  exact (upperSemicontinuous_max_apply_leftLim f).isClosed_preimage (supFunctional f)

/-- The earliest-maximizer functional on `[0, 1]`:
`argmaxFunctionalI f = sInf (argmaxSetI f) ∈ [0, 1]`. -/
@[expose]
noncomputable def argmaxFunctionalI (f : SkorokhodD01) : unitInterval :=
  sInf (argmaxSetI f)

lemma argmaxFunctionalI_def (f : SkorokhodD01) :
    argmaxFunctionalI f = sInf (argmaxSetI f) := rfl

/-- The earliest-maximizer functional as a real number in `[0, 1]`:
`argmaxFunctional f = (argmaxFunctionalI f : ℝ)`. -/
@[expose]
noncomputable def argmaxFunctional (f : SkorokhodD01) : ℝ :=
  (argmaxFunctionalI f : ℝ)

lemma argmaxFunctional_def (f : SkorokhodD01) :
    argmaxFunctional f = (argmaxFunctionalI f : ℝ) := rfl

/-- The earliest maximizer of the pointwise modulus $|f|$ on `[0, 1]`:
`argmaxAbsFunctionalI f = argmaxFunctionalI f.abs`. -/
@[expose]
noncomputable def argmaxAbsFunctionalI (f : SkorokhodD01) : unitInterval :=
  argmaxFunctionalI f.abs

lemma argmaxAbsFunctionalI_def (f : SkorokhodD01) :
    argmaxAbsFunctionalI f = argmaxFunctionalI f.abs := rfl

/-- The earliest maximizer of the pointwise modulus $|f|$ as a real number in `[0, 1]`:
`argmaxAbsFunctional f = argmaxFunctional f.abs`. -/
@[expose]
noncomputable def argmaxAbsFunctional (f : SkorokhodD01) : ℝ :=
  argmaxFunctional f.abs

lemma argmaxAbsFunctional_def (f : SkorokhodD01) :
    argmaxAbsFunctional f = argmaxFunctional f.abs := rfl

lemma argmaxFunctional_nonneg (f : SkorokhodD01) : 0 ≤ argmaxFunctional f :=
  (argmaxFunctionalI f).property.1

lemma argmaxFunctional_le_one (f : SkorokhodD01) : argmaxFunctional f ≤ 1 :=
  (argmaxFunctionalI f).property.2

lemma argmaxAbsFunctional_nonneg (f : SkorokhodD01) : 0 ≤ argmaxAbsFunctional f :=
  argmaxFunctional_nonneg f.abs

lemma argmaxAbsFunctional_le_one (f : SkorokhodD01) : argmaxAbsFunctional f ≤ 1 :=
  argmaxFunctional_le_one f.abs

/-- **Earliest maximizer membership**: `argmaxFunctionalI f` belongs to `argmaxSetI f`. -/
theorem argmaxFunctionalI_mem_argmaxSetI (f : SkorokhodD01) :
    argmaxFunctionalI f ∈ argmaxSetI f :=
  (isClosed_argmaxSetI f).csInf_mem (argmaxSetI_nonempty f) (OrderBot.bddBelow _)

/-- At `t* = argmaxFunctionalI f`, $\max(f(t^*), f(t^*-)) = \sup_{t \in [0, 1]} f(t)$. -/
theorem max_apply_leftLim_argmaxFunctionalI (f : SkorokhodD01) :
    max (f (argmaxFunctionalI f)) (f.leftLim (argmaxFunctionalI f)) = supFunctional f :=
  argmaxFunctionalI_mem_argmaxSetI f

/-- `argmaxFunctionalI f` is the least element of `argmaxSetI f`. -/
lemma argmaxFunctionalI_le_of_mem {f : SkorokhodD01} {t : I} (ht : t ∈ argmaxSetI f) :
    argmaxFunctionalI f ≤ t :=
  csInf_le (OrderBot.bddBelow _) ht

/-- `argmaxAbsFunctionalI f` belongs to `argmaxSetI f.abs`. -/
theorem argmaxAbsFunctionalI_mem_argmaxSetI (f : SkorokhodD01) :
    argmaxAbsFunctionalI f ∈ argmaxSetI f.abs :=
  argmaxFunctionalI_mem_argmaxSetI f.abs

/-- At `t* = argmaxAbsFunctionalI f`,
$\max(|f(t^*)|, |f(t^*-)|) = \sup_{t \in [0, 1]} |f(t)|$. -/
theorem max_abs_apply_leftLim_argmaxAbsFunctionalI (f : SkorokhodD01) :
    max |f (argmaxAbsFunctionalI f)| |f.leftLim (argmaxAbsFunctionalI f)| =
      supAbsFunctional f := by
  simpa [argmaxAbsFunctionalI_def, SkorokhodD01.abs_apply, SkorokhodD01.leftLim_abs,
    supFunctional_abs] using max_apply_leftLim_argmaxFunctionalI f.abs

/-- `argmaxAbsFunctionalI f` is at most any $t \in [0, 1]$ where
$\max(|f(t)|, |f(t-)|) = \sup_{s \in [0, 1]} |f(s)|$. -/
lemma argmaxAbsFunctionalI_le_of_mem {f : SkorokhodD01} {t : I}
    (ht : max |f t| |f.leftLim t| = supAbsFunctional f) :
    argmaxAbsFunctionalI f ≤ t :=
  argmaxFunctionalI_le_of_mem (f := f.abs) (by
    simpa [mem_argmaxSetI_iff, SkorokhodD01.abs_apply, SkorokhodD01.leftLim_abs,
      supFunctional_abs] using ht)

@[simp]
lemma argmaxFunctionalI_const (c : ℝ) : argmaxFunctionalI (SkorokhodD01.const c) = 0 := by
  refine le_antisymm (argmaxFunctionalI_le_of_mem ?_) unitInterval.nonneg'
  have hsup : supFunctional (SkorokhodD01.const c) = c :=
    le_antisymm (supFunctional_le fun _ ↦ by simp [SkorokhodD01.const_apply])
      (by simpa [SkorokhodD01.const_apply] using le_supFunctional (SkorokhodD01.const c) 0)
  simp [mem_argmaxSetI_iff, SkorokhodD01.const_apply, hsup]

@[simp]
lemma argmaxFunctional_const (c : ℝ) : argmaxFunctional (SkorokhodD01.const c) = 0 := by
  simp [argmaxFunctional_def]

@[simp]
lemma argmaxFunctionalI_zero : argmaxFunctionalI 0 = 0 := argmaxFunctionalI_const 0

@[simp]
lemma argmaxFunctional_zero : argmaxFunctional 0 = 0 := argmaxFunctional_const 0

@[simp]
lemma argmaxAbsFunctionalI_const (c : ℝ) : argmaxAbsFunctionalI (SkorokhodD01.const c) = 0 := by
  simp [argmaxAbsFunctionalI_def]

@[simp]
lemma argmaxAbsFunctional_const (c : ℝ) : argmaxAbsFunctional (SkorokhodD01.const c) = 0 := by
  simp [argmaxAbsFunctional_def]

@[simp]
lemma argmaxAbsFunctionalI_zero : argmaxAbsFunctionalI 0 = 0 := argmaxAbsFunctionalI_const 0

@[simp]
lemma argmaxAbsFunctional_zero : argmaxAbsFunctional 0 = 0 := argmaxAbsFunctional_const 0

@[simp]
lemma argmaxAbsFunctionalI_neg (f : SkorokhodD01) :
    argmaxAbsFunctionalI (-f) = argmaxAbsFunctionalI f := by
  simp [argmaxAbsFunctionalI_def]

@[simp]
lemma argmaxAbsFunctional_neg (f : SkorokhodD01) :
    argmaxAbsFunctional (-f) = argmaxAbsFunctional f := by
  simp [argmaxAbsFunctional_def]

@[simp]
lemma argmaxAbsFunctionalI_abs (f : SkorokhodD01) :
    argmaxAbsFunctionalI f.abs = argmaxAbsFunctionalI f := by
  simp [argmaxAbsFunctionalI_def]

@[simp]
lemma argmaxAbsFunctional_abs (f : SkorokhodD01) :
    argmaxAbsFunctional f.abs = argmaxAbsFunctional f := by
  simp [argmaxAbsFunctional_def]

/-- Characterization of `argmaxSetI` on continuous paths `SkorokhodD01.ofContinuous g`. -/
lemma argmaxSetI_ofContinuous (g : C(I, ℝ)) :
    argmaxSetI (SkorokhodD01.ofContinuous g) = {t : I | g t = sSup (Set.range g)} := by
  ext t
  have hsup : supFunctional (SkorokhodD01.ofContinuous g) = sSup (Set.range g) := by
    rw [supFunctional_def]; rfl
  simp [mem_argmaxSetI_iff, SkorokhodD01.ofContinuous_apply, hsup]

lemma argmaxFunctionalI_ofContinuous (g : C(I, ℝ)) :
    argmaxFunctionalI (SkorokhodD01.ofContinuous g) = sInf {t : I | g t = sSup (Set.range g)} := by
  rw [argmaxFunctionalI_def, argmaxSetI_ofContinuous]

/-- Evaluation of `argmaxFunctional` on continuous paths `SkorokhodD01.ofContinuous g`. -/
theorem argmaxFunctional_ofContinuous (g : C(I, ℝ)) :
    argmaxFunctional (SkorokhodD01.ofContinuous g) =
      ((sInf {t : I | g t = sSup (Set.range g)} : I) : ℝ) := by
  rw [argmaxFunctional_def, argmaxFunctionalI_ofContinuous]

lemma argmaxAbsFunctionalI_ofContinuous (g : C(I, ℝ)) :
    argmaxAbsFunctionalI (SkorokhodD01.ofContinuous g) =
      sInf {t : I | |g t| = sSup (Set.range fun s : I ↦ |g s|)} := by
  rw [argmaxAbsFunctionalI_def, SkorokhodD01.abs_ofContinuous, argmaxFunctionalI_ofContinuous]
  rfl

/-- Evaluation of `argmaxAbsFunctional` on continuous paths `SkorokhodD01.ofContinuous g`. -/
theorem argmaxAbsFunctional_ofContinuous (g : C(I, ℝ)) :
    argmaxAbsFunctional (SkorokhodD01.ofContinuous g) =
      ((sInf {t : I | |g t| = sSup (Set.range fun s : I ↦ |g s|)} : I) : ℝ) := by
  rw [argmaxAbsFunctional_def, SkorokhodD01.abs_ofContinuous, argmaxFunctional_ofContinuous]
  rfl

/-- On a continuous path `g : C(I, ℝ)` with a unique maximizer `t₀`, `argmaxFunctionalI` equals
`t₀`. -/
lemma argmaxFunctionalI_ofContinuous_eq_of_unique {g : C(I, ℝ)} {t₀ : I}
    (ht₀ : g t₀ = sSup (Set.range g)) (huniq : ∀ t : I, g t = sSup (Set.range g) → t = t₀) :
    argmaxFunctionalI (SkorokhodD01.ofContinuous g) = t₀ := by
  rw [argmaxFunctionalI_ofContinuous]
  have heq : {t : I | g t = sSup (Set.range g)} = {t₀} := by
    ext t; exact ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₀⟩
  rw [heq, csInf_singleton]

/-! ### Part 3: Borel Measurability (Ferger Lemma A.3) -/

private lemma le_sSup_image_rat_union_of_le {f : SkorokhodD01} {c t : I} (htc : t ≤ c) :
    f t ≤ sSup (f '' (({u : I | (u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} ∩ Set.Iic c) ∪ {c})) ∧
      f.leftLim t ≤
        sSup (f '' (({u : I | (u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} ∩ Set.Iic c) ∪ {c})) := by
  let S : Set I := ({u : I | (u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} ∩ Set.Iic c) ∪ {c}
  have hbdd : BddAbove (f '' S) := f.bddAbove_range.mono (Set.image_subset_range f S)
  have hc_mem : c ∈ S := Or.inr rfl
  have hf_le : ∀ u : I, u ≤ c → f u ≤ sSup (f '' S) := by
    intro u huc
    rcases eq_or_lt_of_le huc with rfl | hu_lt
    · exact le_csSup hbdd (Set.mem_image_of_mem f hc_mem)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hu1 : u < 1 := hu_lt.trans_le unitInterval.le_one'
      rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hu1) ε hε with
        ⟨δ, hδ, hδ_lt⟩
      rcases exists_rat_btwn (lt_min (show (u : ℝ) < (c : ℝ) from hu_lt)
          (lt_add_of_pos_right (u : ℝ) hδ)) with ⟨q, hq1, hq2⟩
      have hq_mem : (q : ℝ) ∈ I :=
        ⟨u.property.1.trans hq1.le, (hq2.trans_le (min_le_left _ _)).le.trans c.property.2⟩
      let uq : I := ⟨(q : ℝ), hq_mem⟩
      have huq_gt : u < uq := hq1
      have hdu : dist uq u < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
        linarith [min_le_right (c : ℝ) ((u : ℝ) + δ)]
      have hval : |f uq - f u| < ε := by simpa [Real.dist_eq] using hδ_lt huq_gt hdu
      have huq_mem : uq ∈ S :=
        Or.inl ⟨⟨q, rfl⟩, (hq2.trans_le (min_le_left _ _)).le⟩
      have hsup : f uq ≤ sSup (f '' S) := le_csSup hbdd (Set.mem_image_of_mem f huq_mem)
      linarith [(abs_lt.mp hval).1]
  refine ⟨hf_le t htc, ?_⟩
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht0
  · rw [← ht0, SkorokhodD01.leftLim_zero]; exact hf_le 0 unitInterval.nonneg'
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases Metric.tendsto_nhdsWithin_nhds.mp (f.tendsto_nhdsLT_leftLim ht0) ε hε with
      ⟨δ, hδ, hδ_lt⟩
    rcases exists_rat_btwn
        (max_lt (show (0 : ℝ) < (t : ℝ) from ht0) (sub_lt_self (t : ℝ) hδ)) with
      ⟨q, hq1, hq2⟩
    have hq_mem : (q : ℝ) ∈ I := ⟨(le_max_left (0 : ℝ) ((t : ℝ) - δ)).trans hq1.le,
      hq2.le.trans t.property.2⟩
    let uq : I := ⟨(q : ℝ), hq_mem⟩
    have huq_lt : uq < t := hq2
    have hdu : dist uq t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
      linarith [(max_lt_iff.mp hq1).2]
    have hval : |f uq - f.leftLim t| < ε := by simpa [Real.dist_eq] using hδ_lt huq_lt hdu
    have huq_mem : uq ∈ S := Or.inl ⟨⟨q, rfl⟩, huq_lt.le.trans htc⟩
    have hsup : f uq ≤ sSup (f '' S) := le_csSup hbdd (Set.mem_image_of_mem f huq_mem)
    linarith [(abs_lt.mp hval).1]

/-- **Countable rational sublevel characterization**: for every $f \in \mathcal{D}[0, 1]$ and
$c \in [0, 1]$, `argmaxFunctionalI f ≤ c` if and only if `supFunctional f` equals the supremum of
$f$ over $(\mathbb{Q} \cap [0, c]) \cup \{c\}$. -/
theorem argmaxFunctionalI_le_iff (f : SkorokhodD01) (c : I) :
    argmaxFunctionalI f ≤ c ↔
      supFunctional f =
        sSup (f '' (({u : I | (u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} ∩ Set.Iic c) ∪ {c})) := by
  let S : Set I := ({u : I | (u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} ∩ Set.Iic c) ∪ {c}
  have hS_ne : S.Nonempty := ⟨c, Or.inr rfl⟩
  have hle_sup : sSup (f '' S) ≤ supFunctional f :=
    csSup_le (hS_ne.image f) (by rintro _ ⟨u, _, rfl⟩; exact le_supFunctional f u)
  constructor
  · intro hle
    refine le_antisymm ?_ hle_sup
    have hboth := le_sSup_image_rat_union_of_le (f := f) (c := c) hle
    rw [← max_apply_leftLim_argmaxFunctionalI f]
    exact max_le hboth.1 hboth.2
  · intro heq
    by_contra! hgt
    have hcomp : IsCompact (Set.Iic c) := isClosed_Iic.isCompact
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      ((upperSemicontinuous_max_apply_leftLim f).upperSemicontinuousOn (Set.Iic c)).exists_isMaxOn
        ⟨0, unitInterval.nonneg'⟩ hcomp
    have ht₀_not : t₀ ∉ argmaxSetI f := fun hmem ↦
      not_lt_of_ge ((argmaxFunctionalI_le_of_mem hmem).trans ht₀_mem) hgt
    have ht₀_lt : max (f t₀) (f.leftLim t₀) < supFunctional f :=
      lt_of_le_of_ne (f.max_apply_leftLim_le_supFunctional t₀) ht₀_not
    have hS_le : sSup (f '' S) ≤ max (f t₀) (f.leftLim t₀) := by
      refine csSup_le (hS_ne.image f) ?_
      rintro _ ⟨u, hu, rfl⟩
      have huc : u ∈ Set.Iic c := hu.elim (fun h ↦ h.2) (fun h ↦ h ▸ le_rfl)
      exact (le_max_left (f u) (f.leftLim u)).trans (ht₀_max huc)
    linarith

private lemma measurableSet_argmaxFunctionalI_le (c : I) :
    MeasurableSet {f : SkorokhodD01 | argmaxFunctionalI f ≤ c} := by
  let S : Set I := ({u : I | (u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} ∩ Set.Iic c) ∪ {c}
  have hS_ne : S.Nonempty := ⟨c, Or.inr rfl⟩
  have hS_cnt : S.Countable :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective |>.mono
      Set.inter_subset_left).union (Set.countable_singleton c)
  have hg_meas : Measurable (fun f : SkorokhodD01 ↦ sSup (f '' S)) := by
    refine measurable_of_Iic fun a ↦ ?_
    have heq : (fun f : SkorokhodD01 ↦ sSup (f '' S)) ⁻¹' Set.Iic a =
        ⋂ u ∈ S, {f : SkorokhodD01 | f u ≤ a} := by
      ext f
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h u hu ↦ (le_csSup (f.bddAbove_range.mono (Set.image_subset_range f S))
          (Set.mem_image_of_mem f hu)).trans h,
        fun h ↦ csSup_le (hS_ne.image f) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)⟩
    rw [heq]
    exact MeasurableSet.biInter hS_cnt fun u _ ↦
      (SkorokhodD01.measurable_eval u) measurableSet_Iic
  have hset : {f : SkorokhodD01 | argmaxFunctionalI f ≤ c} =
      (fun f : SkorokhodD01 ↦ supFunctional f - sSup (f '' S)) ⁻¹' ({0} : Set ℝ) := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
    exact argmaxFunctionalI_le_iff f c
  rw [hset]
  exact (continuous_supFunctional.measurable.sub hg_meas) (measurableSet_singleton 0)

/-- `argmaxFunctionalI : SkorokhodD01 → I` is Borel measurable. -/
@[fun_prop]
theorem measurable_argmaxFunctionalI : Measurable argmaxFunctionalI :=
  measurable_of_Iic fun c ↦ measurableSet_argmaxFunctionalI_le c

/-- `argmaxFunctional : SkorokhodD01 → ℝ` is Borel measurable. -/
@[fun_prop]
theorem measurable_argmaxFunctional : Measurable argmaxFunctional :=
  continuous_subtypeVal.measurable.comp measurable_argmaxFunctionalI

/-- `argmaxAbsFunctionalI : SkorokhodD01 → I` is Borel measurable. -/
@[fun_prop]
theorem measurable_argmaxAbsFunctionalI : Measurable argmaxAbsFunctionalI :=
  measurable_argmaxFunctionalI.comp measurable_skorokhodD01_abs

/-- `argmaxAbsFunctional : SkorokhodD01 → ℝ` is Borel measurable. -/
@[fun_prop]
theorem measurable_argmaxAbsFunctional : Measurable argmaxAbsFunctional :=
  measurable_argmaxFunctional.comp measurable_skorokhodD01_abs

/-! ### Part 4: Continuity at Unique Maximizers and Sharpness (Ferger Lemma A.4) -/

/-- **$J_1$-to-$L^\infty$ lemma at continuous paths**: for any $g \in C([0, 1], \mathbb{R})$ and
$\varepsilon > 0$, every $f \in \mathcal{D}[0, 1]$ sufficiently $J_1$-close to $g$ satisfies
$|f(t) - g(t)| < \varepsilon$ uniformly for all $t \in [0, 1]$. -/
theorem forall_abs_sub_lt_of_dist_ofContinuous_lt (g : C(I, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : SkorokhodD01, dist f (SkorokhodD01.ofContinuous g) < δ →
      ∀ t : I, |f t - g t| < ε := by
  have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  rcases Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hδ₁_lt⟩
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun f hdist s ↦ ?_⟩
  rw [SkorokhodD01.dist_eq] at hdist
  rcases exists_timeChange01_skorokhodJ1Cost_lt hdist with ⟨lam, hlam⟩
  let t : I := lam⁻¹ s
  have hval : |f s - g t| < ε / 2 := by
    have h1 := (abs_apply_sub_le_skorokhodJ1Cost f (SkorokhodD01.ofContinuous g) lam t).trans_lt
      hlam
    rw [TimeChange01.apply_inv_apply, SkorokhodD01.ofContinuous_apply] at h1
    exact h1.trans_le (min_le_right _ _)
  have htime : dist t s < δ₁ := by
    have h1 :=
      (abs_timeChange_sub_le_skorokhodJ1Cost f (SkorokhodD01.ofContinuous g) lam t).trans_lt hlam
    rw [TimeChange01.apply_inv_apply, abs_sub_comm] at h1
    have h2 : dist t s < min δ₁ (ε / 2) := by simpa [Subtype.dist_eq, Real.dist_eq] using h1
    exact h2.trans_le (min_le_left _ _)
  have hg_close : |g t - g s| < ε / 2 := by simpa [Real.dist_eq] using hδ₁_lt htime
  linarith [abs_sub_le (f s) (g t) (g s)]

private lemma abs_max_apply_leftLim_sub_le_of_forall {f : SkorokhodD01} {g : C(I, ℝ)} {η : ℝ}
    (h : ∀ s : I, |f s - g s| ≤ η) (t : I) :
    |max (f t) (f.leftLim t) - g t| ≤ η := by
  have hL : |f.leftLim t - g t| ≤ η := by
    have heq : f.leftLim t - g t = (f - SkorokhodD01.ofContinuous g).leftLim t := by
      rw [SkorokhodD01.leftLim_sub, SkorokhodD01.leftLim_ofContinuous]
    rw [heq]
    exact SkorokhodD01.abs_leftLim_le_of_forall (fun s ↦ by
      simpa [SkorokhodD01.sub_apply, SkorokhodD01.ofContinuous_apply] using h s) t
  rcases max_cases (f t) (f.leftLim t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
  · exact h t
  · exact hL

/-- **$J_1$-continuity at unique maximizers (`I`-valued)**: if $g \in C([0, 1], \mathbb{R})$
attains its global maximum at a unique point $t_0 \in [0, 1]$, then `argmaxFunctionalI` is
$J_1$-continuous at `SkorokhodD01.ofContinuous g`. -/
theorem continuousAt_argmaxFunctionalI_ofContinuous {g : C(I, ℝ)}
    (hg : ∃! t₀ : I, g t₀ = sSup (Set.range g)) :
    ContinuousAt argmaxFunctionalI (SkorokhodD01.ofContinuous g) := by
  rcases hg with ⟨t₀, ht₀, huniq⟩
  have harg : argmaxFunctionalI (SkorokhodD01.ofContinuous g) = t₀ :=
    argmaxFunctionalI_ofContinuous_eq_of_unique ht₀ huniq
  rw [Metric.continuousAt_iff]
  intro ε hε
  let U : Set I := {t : I | ε ≤ |(t : ℝ) - (t₀ : ℝ)|}
  by_cases hU : U.Nonempty
  · have hU_closed : IsClosed U :=
      isClosed_le continuous_const (continuous_subtypeVal.sub continuous_const).abs
    obtain ⟨u, hu_mem, hu_max⟩ :=
      hU_closed.isCompact.exists_isMaxOn hU g.continuous.continuousOn
    have hu_ne : u ≠ t₀ := fun h ↦ by
      have huε : ε ≤ |(u : ℝ) - (t₀ : ℝ)| := hu_mem
      rw [h, sub_self, abs_zero] at huε
      linarith
    have hu_lt : g u < g t₀ := by
      refine lt_of_le_of_ne ?_ fun h ↦ hu_ne (huniq u (h.trans ht₀))
      rw [ht₀]
      exact le_csSup (isCompact_range g.continuous).bddAbove ⟨u, rfl⟩
    let m : ℝ := g t₀ - g u
    have hm_pos : 0 < m := sub_pos.mpr hu_lt
    rcases forall_abs_sub_lt_of_dist_ofContinuous_lt g (show 0 < m / 3 by positivity) with
      ⟨δ, hδ, hδ_lt⟩
    refine ⟨δ, hδ, fun f hdist ↦ ?_⟩
    have hf_unif : ∀ t : I, |f t - g t| ≤ m / 3 := fun t ↦ (hδ_lt f hdist t).le
    have hsup_lo : g t₀ - m / 3 < supFunctional f :=
      lt_of_lt_of_le (by linarith [(abs_lt.mp (hδ_lt f hdist t₀)).1]) (le_supFunctional f t₀)
    let tStar : I := argmaxFunctionalI f
    have hstar_hi : max (f tStar) (f.leftLim tStar) ≤ g tStar + m / 3 := by
      have h1 := abs_max_apply_leftLim_sub_le_of_forall hf_unif tStar
      linarith [(abs_le.mp h1).2]
    have hg_star : g u < g tStar := by
      have hmax : max (f tStar) (f.leftLim tStar) = supFunctional f :=
        max_apply_leftLim_argmaxFunctionalI f
      dsimp only [m] at hsup_lo hstar_hi
      linarith
    have htStar_not_U : tStar ∉ U := fun hmem ↦ not_lt_of_ge (hu_max hmem) hg_star
    have hlt : |(tStar : ℝ) - (t₀ : ℝ)| < ε := lt_of_not_ge htStar_not_U
    rw [harg, Subtype.dist_eq, Real.dist_eq]
    exact hlt
  · refine ⟨1, zero_lt_one, fun f _ ↦ ?_⟩
    have hnot : ¬ ε ≤ |((argmaxFunctionalI f : I) : ℝ) - (t₀ : ℝ)| := fun hmem ↦
      hU ⟨argmaxFunctionalI f, hmem⟩
    rw [harg, Subtype.dist_eq, Real.dist_eq]
    exact lt_of_not_ge hnot

/-- **$J_1$-continuity at unique maximizers (`ℝ`-valued)**: if $g \in C([0, 1], \mathbb{R})$
attains its global maximum at a unique point $t_0 \in [0, 1]$, then `argmaxFunctional` is
$J_1$-continuous at `SkorokhodD01.ofContinuous g`. -/
theorem continuousAt_argmaxFunctional_ofContinuous {g : C(I, ℝ)}
    (hg : ∃! t₀ : I, g t₀ = sSup (Set.range g)) :
    ContinuousAt argmaxFunctional (SkorokhodD01.ofContinuous g) :=
  continuous_subtypeVal.continuousAt.comp (continuousAt_argmaxFunctionalI_ofContinuous hg)

/-- **$J_1$-continuity of modulus argmax (`I`-valued)**: if $g \in C([0, 1], \mathbb{R})$
satisfies that $|g|$ attains its global maximum at a unique point $t_0 \in [0, 1]$, then
`argmaxAbsFunctionalI` is $J_1$-continuous at `SkorokhodD01.ofContinuous g`. -/
theorem continuousAt_argmaxAbsFunctionalI_ofContinuous {g : C(I, ℝ)}
    (hg : ∃! t₀ : I, |g t₀| = sSup (Set.range fun t : I ↦ |g t|)) :
    ContinuousAt argmaxAbsFunctionalI (SkorokhodD01.ofContinuous g) := by
  let gAbs : C(I, ℝ) := ⟨fun t ↦ |g t|, g.continuous.abs⟩
  have heq : SkorokhodD01.ofContinuous gAbs = (SkorokhodD01.ofContinuous g).abs :=
    (SkorokhodD01.abs_ofContinuous g).symm
  have hc : ContinuousAt argmaxFunctionalI (SkorokhodD01.ofContinuous g).abs := by
    rw [← heq]
    exact continuousAt_argmaxFunctionalI_ofContinuous hg
  exact hc.comp continuous_skorokhodD01_abs.continuousAt

/-- **$J_1$-continuity of modulus argmax (`ℝ`-valued)**: if $g \in C([0, 1], \mathbb{R})$
satisfies that $|g|$ attains its global maximum at a unique point $t_0 \in [0, 1]$, then
`argmaxAbsFunctional` is $J_1$-continuous at `SkorokhodD01.ofContinuous g`. -/
theorem continuousAt_argmaxAbsFunctional_ofContinuous {g : C(I, ℝ)}
    (hg : ∃! t₀ : I, |g t₀| = sSup (Set.range fun t : I ↦ |g t|)) :
    ContinuousAt argmaxAbsFunctional (SkorokhodD01.ofContinuous g) :=
  continuous_subtypeVal.continuousAt.comp (continuousAt_argmaxAbsFunctionalI_ofContinuous hg)

private noncomputable def tiltedConstPath (n : ℕ) : C(I, ℝ) :=
  ⟨fun t : I ↦ 1 + (1 / ((n : ℝ) + 1)) * (t : ℝ), by fun_prop⟩

private lemma argmaxFunctional_tiltedConstPath (n : ℕ) :
    argmaxFunctional (SkorokhodD01.ofContinuous (tiltedConstPath n)) = 1 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hmax : tiltedConstPath n 1 = sSup (Set.range (tiltedConstPath n)) := by
    refine le_antisymm (le_csSup (isCompact_range (tiltedConstPath n).continuous).bddAbove ⟨1, rfl⟩)
      (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨t, rfl⟩
    change 1 + (1 / ((n : ℝ) + 1)) * (t : ℝ) ≤ 1 + (1 / ((n : ℝ) + 1)) * ((1 : I) : ℝ)
    gcongr; exact t.property.2
  have huniq : ∀ t : I, tiltedConstPath n t = sSup (Set.range (tiltedConstPath n)) → t = 1 := by
    intro t ht
    rw [← hmax] at ht
    change 1 + (1 / ((n : ℝ) + 1)) * (t : ℝ) = 1 + (1 / ((n : ℝ) + 1)) * (1 : ℝ) at ht
    exact Subtype.ext (mul_left_cancel₀ hpos.ne' (add_left_cancel ht))
  rw [argmaxFunctional_def, argmaxFunctionalI_ofContinuous_eq_of_unique hmax huniq]
  rfl

private lemma tendsto_tiltedConstPath :
    Tendsto (fun n : ℕ ↦ SkorokhodD01.ofContinuous (tiltedConstPath n))
      atTop (𝓝 (SkorokhodD01.const 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  refine (dist_le_sup_abs _ _ (C := 1 / ((n : ℝ) + 1)) (by positivity) fun t ↦ ?_).trans_lt ?_
  · rw [SkorokhodD01.ofContinuous_apply, SkorokhodD01.const_apply]
    have hval : tiltedConstPath n t = 1 + (1 / ((n : ℝ) + 1)) * (t : ℝ) := rfl
    rw [hval, add_sub_cancel_left, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)), abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right (by positivity) t.property.2
  · have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN

/-- `argmaxAbsFunctional` is not $J_1$-continuous at the constant path $\mathbf{1}$, witnessed by
the sequence `t ↦ 1 + (n + 1)⁻¹ * t` whose unique maximizer is `1` whereas
`argmaxAbsFunctional (const 1) = 0`. -/
theorem not_continuousAt_argmaxAbsFunctional_const_one :
    ¬ ContinuousAt argmaxAbsFunctional (SkorokhodD01.const 1) := by
  intro hc
  have hlim := hc.tendsto.comp tendsto_tiltedConstPath
  have hconst : (fun n : ℕ ↦ argmaxAbsFunctional (SkorokhodD01.ofContinuous (tiltedConstPath n))) =
      fun _ ↦ (1 : ℝ) := funext fun n ↦ by
    have habs : (SkorokhodD01.ofContinuous (tiltedConstPath n)).abs =
        SkorokhodD01.ofContinuous (tiltedConstPath n) := by
      ext t
      rw [SkorokhodD01.abs_apply, SkorokhodD01.ofContinuous_apply]
      exact abs_of_nonneg (by
        have hval : tiltedConstPath n t = 1 + (1 / ((n : ℝ) + 1)) * (t : ℝ) := rfl
        have : 0 ≤ (1 / ((n : ℝ) + 1)) * (t : ℝ) := mul_nonneg (by positivity) t.property.1
        linarith)
    rw [argmaxAbsFunctional_def, argmaxFunctional_def, habs]
    exact argmaxFunctional_tiltedConstPath n
  rw [Function.comp_def, hconst, argmaxAbsFunctional_const] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds).symm

/-- `argmaxFunctional` is not $J_1$-continuous at the constant path $\mathbf{1}$. -/
theorem not_continuousAt_argmaxFunctional_const_one :
    ¬ ContinuousAt argmaxFunctional (SkorokhodD01.const 1) := by
  intro hc
  have hlim := hc.tendsto.comp tendsto_tiltedConstPath
  have hconst : (fun n : ℕ ↦ argmaxFunctional (SkorokhodD01.ofContinuous (tiltedConstPath n))) =
      fun _ ↦ (1 : ℝ) := funext argmaxFunctional_tiltedConstPath
  rw [Function.comp_def, hconst, argmaxFunctional_const] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds).symm

/-- Concrete strictly positive concave quadratic path $t \mapsto 1 - (t - 1/2)^2$ on `[0, 1]`,
whose unique global maximizer is the interior point $1/2$. -/
@[expose]
noncomputable def quadraticPeakPath : C(I, ℝ) :=
  ⟨fun t : I ↦ 1 - ((t : ℝ) - 1 / 2) ^ 2, by fun_prop⟩

private lemma quadraticPeakPath_unique_max :
    let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
    quadraticPeakPath halfI = sSup (Set.range quadraticPeakPath) ∧
      ∀ t : I, quadraticPeakPath t = sSup (Set.range quadraticPeakPath) → t = halfI := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval : quadraticPeakPath halfI = 1 := by
    change 1 - ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 1; norm_num
  have hsup : quadraticPeakPath halfI = sSup (Set.range quadraticPeakPath) := by
    refine le_antisymm (le_csSup (isCompact_range quadraticPeakPath.continuous).bddAbove
        ⟨halfI, rfl⟩) (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨t, rfl⟩
    rw [hval]
    change 1 - ((t : ℝ) - 1 / 2) ^ 2 ≤ 1
    linarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  refine ⟨hsup, fun t ht ↦ ?_⟩
  rw [← hsup, hval] at ht
  change 1 - ((t : ℝ) - 1 / 2) ^ 2 = 1 at ht
  have hsq : ((t : ℝ) - 1 / 2) ^ 2 = 0 := by linarith
  exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- On the strictly positive concave quadratic path
$g(t) = 1 - (t - 1/2)^2 \in C([0, 1], \mathbb{R})$, $1/2$ is the unique interior maximizer,
so `argmaxFunctional` is continuous at `ofContinuous g` and evaluates to $1/2$. -/
theorem continuousAt_argmaxFunctional_quadratic_half :
    ContinuousAt argmaxFunctional (SkorokhodD01.ofContinuous quadraticPeakPath) ∧
      argmaxFunctional (SkorokhodD01.ofContinuous quadraticPeakPath) = 1 / 2 := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases quadraticPeakPath_unique_max with ⟨hsup, huniq⟩
  refine ⟨continuousAt_argmaxFunctional_ofContinuous ⟨halfI, hsup, huniq⟩, ?_⟩
  rw [argmaxFunctional_def, argmaxFunctionalI_ofContinuous_eq_of_unique hsup huniq]

/-- On $g(t) = 1 - (t - 1/2)^2 \in C([0, 1], \mathbb{R})$, $|g| = g$ also has unique interior
maximizer $1/2$, so `argmaxAbsFunctional` is continuous at `ofContinuous g` and evaluates to
$1/2$. -/
theorem continuousAt_argmaxAbsFunctional_quadratic_half :
    ContinuousAt argmaxAbsFunctional (SkorokhodD01.ofContinuous quadraticPeakPath) ∧
      argmaxAbsFunctional (SkorokhodD01.ofContinuous quadraticPeakPath) = 1 / 2 := by
  have habs_eq : (SkorokhodD01.ofContinuous quadraticPeakPath).abs =
      SkorokhodD01.ofContinuous quadraticPeakPath := by
    ext t
    rw [SkorokhodD01.abs_apply, SkorokhodD01.ofContinuous_apply]
    refine abs_of_nonneg ?_
    change 0 ≤ 1 - ((t : ℝ) - 1 / 2) ^ 2
    have ht_lo : -1 / 2 ≤ (t : ℝ) - 1 / 2 := by linarith [t.property.1]
    have ht_hi : (t : ℝ) - 1 / 2 ≤ 1 / 2 := by linarith [t.property.2]
    have hsq : ((t : ℝ) - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    linarith
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hnonneg : ∀ t : I, |quadraticPeakPath t| = quadraticPeakPath t := fun t ↦ by
    simpa [SkorokhodD01.abs_apply, SkorokhodD01.ofContinuous_apply] using
      DFunLike.congr_fun habs_eq t
  rcases quadraticPeakPath_unique_max with ⟨hsup, huniq⟩
  have huniq_abs : ∃! t₀ : I,
      |quadraticPeakPath t₀| = sSup (Set.range fun t : I ↦ |quadraticPeakPath t|) := by
    simp_rw [hnonneg]; exact ⟨halfI, hsup, huniq⟩
  refine ⟨continuousAt_argmaxAbsFunctional_ofContinuous huniq_abs, ?_⟩
  rw [argmaxAbsFunctional_def, argmaxFunctional_def, habs_eq]
  exact continuousAt_argmaxFunctional_quadratic_half.2

end ProbabilityTheory
