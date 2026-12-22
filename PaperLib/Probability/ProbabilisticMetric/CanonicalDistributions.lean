module

public import PaperLib.Probability.ProbabilisticMetric.DistanceDistribution

/-!
# Canonical Distance Distribution Functions and Quasi-Inverses

This module constructs and analyzes the standard families of elements in $\Delta^+$
(`ProbabilityTheory.DistanceDistributionFun`):
1. Unit step distributions $\varepsilon_r$ (`DistanceDistributionFun.step`) and their
   order-reversing complete lattice embedding $[0, \infty] \hookrightarrow \Delta^+$;
2. Interior-constant distributions $V_p$ (`DistanceDistributionFun.constInterior`) and their
   order-preserving complete lattice embedding $[0, 1] \hookrightarrow \Delta^+$;
3. Piecewise-linear ramp distributions $R_{a, p}$ (`DistanceDistributionFun.ramp`);
4. Left-continuous quasi-inverses $f^\wedge$ (`DistanceDistributionFun.quasiInv`).

## Main declarations

* `ProbabilityTheory.DistanceDistributionFun.step`,
  `ProbabilityTheory.DistanceDistributionFun.step_injective`,
  `ProbabilityTheory.DistanceDistributionFun.step_antitone`,
  `ProbabilityTheory.DistanceDistributionFun.step_le_step_iff`,
  `ProbabilityTheory.DistanceDistributionFun.step_sSup`,
  `ProbabilityTheory.DistanceDistributionFun.step_sInf`,
  `ProbabilityTheory.DistanceDistributionFun.step_iSup`,
  `ProbabilityTheory.DistanceDistributionFun.step_iInf`: unit step distributions $\varepsilon_r$
  and their order-reversing complete lattice embedding $[0, \infty] \hookrightarrow \Delta^+$.
* `ProbabilityTheory.DistanceDistributionFun.constInterior`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_injective`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_monotone`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_le_constInterior_iff`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_sSup`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_sInf`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_iSup`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_iInf`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_one_eq_step_zero`,
  `ProbabilityTheory.DistanceDistributionFun.constInterior_zero_eq_step_top`: interior-constant
  distributions $V_p$ and their order-preserving complete lattice embedding
  $[0, 1] \hookrightarrow \Delta^+$.
* `ProbabilityTheory.DistanceDistributionFun.ramp`: piecewise-linear ramp distributions
  connecting $0$ to $p$ over $[0, a]$.
* `ProbabilityTheory.DistanceDistributionFun.quasiInv`: left-continuous quasi-inverse
  $f^\wedge(y) = \sup \{t \in [0, \infty] \mid f(t) < y\}$.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal Topology unitInterval

namespace ProbabilityTheory

namespace DistanceDistributionFun

/-! ### Step distributions `ε_r` -/

/-- The unit step distance distribution function $\varepsilon_r \in \Delta^+$ jumping from `0` to
`1` strictly after `r` (with $\varepsilon_r(\infty) = 1$). -/
def step (r : ℝ≥0∞) : DistanceDistributionFun :=
  ofISupLt (fun x ↦ if r < x ∨ x = ⊤ then 1 else 0) (by simp) (by simp)
    (fun x y hxy ↦ by
      by_cases hx : r < x ∨ x = ⊤
      · rcases hx with hrx | rfl
        · simp [lt_of_lt_of_le hrx hxy, unitInterval.le_one']
        · simp [top_le_iff.mp hxy]
      · simp [hx])
    (fun x _ hxtop ↦ by
      by_cases hrx : r < x
      · simp only [hrx, true_or, ↓reduceIte]
        refine le_antisymm ?_ (iSup₂_le fun _ _ ↦ unitInterval.le_one')
        obtain ⟨t, hrt, htx⟩ := exists_between hrx
        exact le_iSup₂_of_le t htx (by simp [hrt])
      · have hnot : ¬ (r < x ∨ x = ⊤) := by
          push Not
          exact ⟨le_of_not_gt hrx, hxtop.ne⟩
        simp only [hnot, ↓reduceIte]
        refine (le_antisymm (iSup₂_le fun t ht ↦ ?_) unitInterval.nonneg').symm
        have htnot : ¬ (r < t ∨ t = ⊤) := by
          push Not
          exact ⟨ht.le.trans (le_of_not_gt hrx), (ht.trans hxtop).ne⟩
        rw [ite_eq_right htnot])

theorem step_apply (r x : ℝ≥0∞) :
    step r x = if r < x ∨ x = ⊤ then 1 else 0 := by
  rfl

@[simp]
theorem step_apply_of_le {r x : ℝ≥0∞} (h : x ≤ r) (hx : x < ⊤) :
    step r x = 0 := by
  rw [step_apply, ite_eq_right]
  push Not
  exact ⟨h, hx.ne⟩

@[simp]
theorem step_apply_of_lt {r x : ℝ≥0∞} (h : r < x) :
    step r x = 1 := by
  rw [step_apply, ite_eq_left (Or.inl h)]

theorem step_top_apply {x : ℝ≥0∞} (hx : x < ⊤) : step ⊤ x = 0 :=
  step_apply_of_le le_top hx

theorem step_zero_apply {x : ℝ≥0∞} (hx : 0 < x) : step 0 x = 1 :=
  step_apply_of_lt hx

/-- `step 0` is the top element `⊤` of `DistanceDistributionFun`. -/
theorem step_zero_eq_top : step 0 = ⊤ := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [step_zero_apply (pos_iff_ne_zero.mpr hx), top_apply_of_pos (pos_iff_ne_zero.mpr hx)]

/-- `step ⊤` is the bottom element `⊥` of `DistanceDistributionFun`. -/
theorem step_top_eq_bot : step ⊤ = ⊥ := by
  ext x
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [step_top_apply (lt_top_iff_ne_top.mpr hx), bot_apply_of_lt_top (lt_top_iff_ne_top.mpr hx)]

/-- The step-distribution map `r ↦ step r` is injective. -/
theorem step_injective : Function.Injective step := by
  intro r₁ r₂ h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hr₁x, hxr₂⟩ := exists_between hlt
    have hxtop : x < ⊤ := lt_of_lt_of_le hxr₂ le_top
    have hval := DFunLike.congr_fun h x
    rw [step_apply_of_lt hr₁x, step_apply_of_le hxr₂.le hxtop] at hval
    exact one_ne_zero hval
  · obtain ⟨x, hr₂x, hxr₁⟩ := exists_between hgt
    have hxtop : x < ⊤ := lt_of_lt_of_le hxr₁ le_top
    have hval := DFunLike.congr_fun h x
    rw [step_apply_of_le hxr₁.le hxtop, step_apply_of_lt hr₂x] at hval
    exact zero_ne_one hval

/-- The step-distribution map `r ↦ step r` is antitone. -/
theorem step_antitone : Antitone step := by
  intro r₁ r₂ hr x
  rw [step_apply, step_apply]
  by_cases h : r₂ < x ∨ x = ⊤
  · rcases h with hr₂x | rfl
    · simp [lt_of_le_of_lt hr hr₂x, unitInterval.le_one']
    · simp
  · simp [h]

/-- Order-reversing embedding characterization for unit step distributions:
`step r ≤ step s ↔ s ≤ r`. -/
@[simp, grind =]
theorem step_le_step_iff {r s : ℝ≥0∞} : step r ≤ step s ↔ s ≤ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ step_antitone h⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hrx, hxs⟩ := exists_between hlt
  have hxtop : x < ⊤ := lt_of_lt_of_le hxs le_top
  have hle := h x
  rw [step_apply_of_lt hrx, step_apply_of_le hxs.le hxtop] at hle
  exact not_le_of_gt (zero_lt_one : (0 : I) < 1) hle

/-- `step` sends arbitrary suprema in `ℝ≥0∞` to infima in `DistanceDistributionFun`. -/
theorem step_sSup (A : Set ℝ≥0∞) : step (sSup A) = sInf (step '' A) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf (a := step (sSup A)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact step_antitone (le_sSup ha)
  · intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hxtop : x = ⊤
      · simp [hxtop]
      · have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
        have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
        by_cases hlt : sSup A < x
        · rw [step_apply_of_lt hlt]
          exact unitInterval.le_one'
        · have hle : x ≤ sSup A := le_of_not_gt hlt
          rw [step_apply_of_le hle hxtop', sInf_apply_of_pos_of_lt_top _ hx0' hxtop']
          refine iSup₂_le fun t ht ↦ ?_
          obtain ⟨a, haA, hta⟩ := lt_sSup_iff.mp (lt_of_lt_of_le ht hle)
          have httop : t < ⊤ := ht.trans hxtop'
          calc
            ⨅ g ∈ step '' A, g t ≤ step a t :=
              biInf_le (fun g : DistanceDistributionFun ↦ g t) ⟨a, haA, rfl⟩
            _ = 0 := step_apply_of_le hta.le httop

/-- `step` sends arbitrary infima in `ℝ≥0∞` to suprema in `DistanceDistributionFun`. -/
theorem step_sInf (A : Set ℝ≥0∞) : step (sInf A) = sSup (step '' A) := by
  refine le_antisymm ?_ ?_
  · intro x
    by_cases hxtop : x = ⊤
    · simp [hxtop]
    · have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
      by_cases hle : x ≤ sInf A
      · rw [step_apply_of_le hle hxtop']
        exact unitInterval.nonneg'
      · have hlt : sInf A < x := lt_of_not_ge hle
        obtain ⟨a, haA, hax⟩ := sInf_lt_iff.mp hlt
        rw [step_apply_of_lt hlt, sSup_apply_of_lt_top _ hxtop']
        exact le_iSup₂_of_le (step a) ⟨a, haA, rfl⟩ (by rw [step_apply_of_lt hax])
  · refine sSup_le (a := step (sInf A)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact step_antitone (sInf_le ha)

/-- The unit step map `r ↦ step r` converts indexed suprema in `ℝ≥0∞` into infima in `Δ⁺`. -/
theorem step_iSup {ι : Sort*} (r : ι → ℝ≥0∞) : step (⨆ i, r i) = ⨅ i, step (r i) := by
  rw [iSup, step_sSup, ← Set.range_comp, ← iInf]
  rfl

/-- The unit step map `r ↦ step r` converts indexed infima in `ℝ≥0∞` into suprema in `Δ⁺`. -/
theorem step_iInf {ι : Sort*} (r : ι → ℝ≥0∞) : step (⨅ i, r i) = ⨆ i, step (r i) := by
  rw [iInf, step_sInf, ← Set.range_comp, ← iSup]
  rfl

/-! ### Interior-constant distributions `V_p` -/

/-- The interior-constant distance distribution function $V_p \in \Delta^+$ taking the constant
value `p ∈ I` on `(0, ⊤)`, `0` at `0`, and `1` at `⊤`. -/
def constInterior (p : I) : DistanceDistributionFun :=
  ofISupLt (fun x ↦ if x = 0 then 0 else if x = ⊤ then 1 else p) (by simp) (by simp)
    (fun x y hxy ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hytop : y = ⊤
        · simp [hytop, unitInterval.le_one']
        · have hy0 : y ≠ 0 := fun h ↦ hx0 (nonpos_iff_eq_zero.mp (h ▸ hxy))
          have hxtop : x ≠ ⊤ := fun h ↦ hytop (top_le_iff.mp (h ▸ hxy))
          simp [hx0, hxtop, hy0, hytop])
    (fun x hx0 hxtop ↦ by
      simp only [hx0.ne', hxtop.ne, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · obtain ⟨t, ht0, htx⟩ := exists_between hx0
        exact le_iSup₂_of_le t htx (by simp [ht0.ne', (htx.trans hxtop).ne])
      · refine iSup₂_le fun t ht ↦ ?_
        by_cases ht0 : t = 0
        · simp [ht0]
        · simp [ht0, (ht.trans hxtop).ne])

theorem constInterior_apply (p : I) (x : ℝ≥0∞) :
    constInterior p x = if x = 0 then 0 else if x = ⊤ then 1 else p := by
  rfl

@[simp]
theorem constInterior_apply_of_pos_of_lt_top (p : I) {x : ℝ≥0∞} (h0 : 0 < x) (ht : x < ⊤) :
    constInterior p x = p := by
  rw [constInterior_apply, ite_eq_right h0.ne', ite_eq_right ht.ne]

/-- `constInterior 1` coincides with `step 0` (the top element `⊤`). -/
theorem constInterior_one_eq_step_zero : constInterior 1 = step 0 := by
  ext x
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hxtop : x = ⊤
    · simp [hxtop]
    · rw [constInterior_apply_of_pos_of_lt_top 1 (pos_iff_ne_zero.mpr hx0)
        (lt_top_iff_ne_top.mpr hxtop), step_zero_apply (pos_iff_ne_zero.mpr hx0)]

/-- `constInterior 0` coincides with `step ⊤` (the bottom element `⊥`). -/
theorem constInterior_zero_eq_step_top : constInterior 0 = step ⊤ := by
  ext x
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hxtop : x = ⊤
    · simp [hxtop]
    · rw [constInterior_apply_of_pos_of_lt_top 0 (pos_iff_ne_zero.mpr hx0)
        (lt_top_iff_ne_top.mpr hxtop), step_top_apply (lt_top_iff_ne_top.mpr hxtop)]

/-- The interior-constant embedding `p ↦ constInterior p` is injective. -/
theorem constInterior_injective : Function.Injective constInterior := by
  intro p q h
  have h1 := DFunLike.congr_fun h 1
  rwa [constInterior_apply_of_pos_of_lt_top p zero_lt_one ENNReal.one_lt_top,
    constInterior_apply_of_pos_of_lt_top q zero_lt_one ENNReal.one_lt_top] at h1

/-- The interior-constant embedding `p ↦ constInterior p` is monotone. -/
theorem constInterior_monotone : Monotone constInterior := by
  intro p q hpq x
  rw [constInterior_apply, constInterior_apply]
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hxtop : x = ⊤
    · simp [hxtop]
    · simp [hx0, hxtop, hpq]

/-- Order-preserving embedding characterization for interior-constant distributions:
`constInterior p ≤ constInterior q ↔ p ≤ q`. -/
@[simp, grind =]
theorem constInterior_le_constInterior_iff {p q : I} :
    constInterior p ≤ constInterior q ↔ p ≤ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ constInterior_monotone h⟩
  have h1 := h 1
  rwa [constInterior_apply_of_pos_of_lt_top p zero_lt_one ENNReal.one_lt_top,
    constInterior_apply_of_pos_of_lt_top q zero_lt_one ENNReal.one_lt_top] at h1

/-- `constInterior` preserves arbitrary suprema. -/
theorem constInterior_sSup (B : Set I) : constInterior (sSup B) = sSup (constInterior '' B) := by
  refine le_antisymm ?_ ?_
  · intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hxtop : x = ⊤
      · simp [hxtop]
      · have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
        have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
        rw [constInterior_apply_of_pos_of_lt_top _ hx0' hxtop', sSup_apply_of_lt_top _ hxtop']
        refine sSup_le fun p hpB ↦ ?_
        exact le_iSup₂_of_le (constInterior p) ⟨p, hpB, rfl⟩
          (by rw [constInterior_apply_of_pos_of_lt_top p hx0' hxtop'])
  · refine sSup_le (a := constInterior (sSup B)) ?_
    rintro _ ⟨p, hpB, rfl⟩
    exact constInterior_monotone (le_sSup hpB)

/-- `constInterior` preserves arbitrary infima. -/
theorem constInterior_sInf (B : Set I) : constInterior (sInf B) = sInf (constInterior '' B) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf (a := constInterior (sInf B)) ?_
    rintro _ ⟨p, hpB, rfl⟩
    exact constInterior_monotone (sInf_le hpB)
  · intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hxtop : x = ⊤
      · simp [hxtop]
      · have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
        have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
        rw [constInterior_apply_of_pos_of_lt_top _ hx0' hxtop',
          sInf_apply_of_pos_of_lt_top _ hx0' hxtop']
        refine iSup₂_le fun t ht ↦ le_sInf fun p hpB ↦ ?_
        have httop : t < ⊤ := ht.trans hxtop'
        calc
          ⨅ g ∈ constInterior '' B, g t ≤ constInterior p t :=
            biInf_le (fun g : DistanceDistributionFun ↦ g t) ⟨p, hpB, rfl⟩
          _ ≤ p := by
            by_cases ht0 : t = 0
            · simp [ht0]
            · rw [constInterior_apply_of_pos_of_lt_top p (pos_iff_ne_zero.mpr ht0) httop]

/-- The interior-constant map `p ↦ constInterior p` preserves indexed suprema. -/
theorem constInterior_iSup {ι : Sort*} (p : ι → I) :
    constInterior (⨆ i, p i) = ⨆ i, constInterior (p i) := by
  rw [iSup, constInterior_sSup, ← Set.range_comp, ← iSup]
  rfl

/-- The interior-constant map `p ↦ constInterior p` preserves indexed infima. -/
theorem constInterior_iInf {ι : Sort*} (p : ι → I) :
    constInterior (⨅ i, p i) = ⨅ i, constInterior (p i) := by
  rw [iInf, constInterior_sInf, ← Set.range_comp, ← iInf]
  rfl

/-! ### Linear ramp distributions -/

private lemma ramp_val_mem_I {a : ℝ≥0∞} (ha0 : 0 < a) (hat : a < ⊤) (p : I) {x : ℝ≥0∞}
    (hx : x ≤ a) :
    (p : ℝ) * (x.toReal / a.toReal) ∈ I :=
  unitInterval.mul_mem p.property <|
    unitInterval.div_mem ENNReal.toReal_nonneg (ENNReal.toReal_pos ha0.ne' hat.ne).le
      (ENNReal.toReal_mono hat.ne hx)

private lemma ramp_aux_mem_I {a : ℝ≥0∞} (ha0 : 0 < a) (hat : a < ⊤) (p : I) (x : ℝ≥0∞) :
    (p : ℝ) * min (x.toReal / a.toReal) 1 ∈ I :=
  unitInterval.mul_mem p.property
    ⟨le_min (div_nonneg ENNReal.toReal_nonneg (ENNReal.toReal_pos ha0.ne' hat.ne).le) zero_le_one,
      min_le_right _ _⟩

/-- The piecewise-linear ramp distance distribution function rising linearly from `0` at `0` to
`p` at `a ∈ (0, ⊤)`, staying constant at `p` on `[a, ⊤)`, and equal to `1` at `⊤`. -/
def ramp (a : ℝ≥0∞) (ha0 : 0 < a) (hat : a < ⊤) (p : I) : DistanceDistributionFun where
  toFun x :=
    if x = ⊤ then 1
    else if hxa : x ≤ a then
      ⟨(p : ℝ) * (x.toReal / a.toReal), by exact ramp_val_mem_I ha0 hat p hxa⟩
    else p
  map_zero' := by
    simp only [ENNReal.zero_ne_top, ↓reduceIte, zero_le, ↓reduceDIte]
    ext
    simp
  map_top' := by simp
  monotone' x y hxy := by
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hat.ne
    by_cases hy : y = ⊤
    · simp [hy, unitInterval.le_one']
    · have hx : x ≠ ⊤ := fun h ↦ hy (top_le_iff.mp (h ▸ hxy))
      simp only [hx, hy, ↓reduceIte]
      split_ifs with hxa hya hya
      · change (p : ℝ) * (x.toReal / a.toReal) ≤ (p : ℝ) * (y.toReal / a.toReal)
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (ENNReal.toReal_mono hy hxy) ha_pos.le) p.property.1
      · change (p : ℝ) * (x.toReal / a.toReal) ≤ (p : ℝ)
        calc
          (p : ℝ) * (x.toReal / a.toReal) ≤ (p : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (ENNReal.toReal_mono hat.ne hxa) ha_pos.le) p.property.1
          _ = (p : ℝ) := mul_one _
      · exact False.elim (hxa (hxy.trans hya))
      · exact le_rfl
  leftContinuous' x _ hxtop := by
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hat.ne
    let g : ℝ≥0∞ → I := fun t ↦
      ⟨(p : ℝ) * min (t.toReal / a.toReal) 1, ramp_aux_mem_I ha0 hat p t⟩
    have hg_cont : ContinuousAt g x := by
      rw [ContinuousAt, tendsto_subtype_rng]
      exact continuousAt_const.mul
        (((ENNReal.continuousAt_toReal hxtop.ne).div_const a.toReal).min continuousAt_const)
    have hEq : (fun t ↦ if t = ⊤ then 1
        else if hta : t ≤ a then ⟨(p : ℝ) * (t.toReal / a.toReal), ramp_val_mem_I ha0 hat p hta⟩
        else p) =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds hxtop] with t ht
      have htne : t ≠ ⊤ := ht.ne
      simp only [htne, ↓reduceIte, g]
      by_cases hta : t ≤ a
      · simp only [hta, ↓reduceDIte]
        ext
        simp only [min_eq_left (div_le_one_of_le₀ (ENNReal.toReal_mono hat.ne hta) ha_pos.le)]
      · simp only [hta, ↓reduceDIte]
        have hat_le : a.toReal ≤ t.toReal := ENNReal.toReal_mono htne (le_of_not_ge hta)
        have h1le : 1 ≤ t.toReal / a.toReal := (one_le_div ha_pos).mpr hat_le
        ext
        simp [min_eq_right h1le]
    exact (hg_cont.congr hEq.symm).continuousWithinAt

/-- Real-valued formula for `ramp a ha0 hat p x` when `x ≤ a`. -/
theorem ramp_apply_of_le (a : ℝ≥0∞) (ha0 : 0 < a) (hat : a < ⊤) (p : I) {x : ℝ≥0∞}
    (hx : x ≤ a) :
    (ramp a ha0 hat p x : ℝ) = (p : ℝ) * (x.toReal / a.toReal) := by
  have hxne : x ≠ ⊤ := (lt_of_le_of_lt hx hat).ne
  change ((if x = ⊤ then 1
    else if hxa : x ≤ a then ⟨(p : ℝ) * (x.toReal / a.toReal), ramp_val_mem_I ha0 hat p hxa⟩
    else p : I) : ℝ) = (p : ℝ) * (x.toReal / a.toReal)
  simp [hxne, hx]

@[simp]
theorem ramp_apply_self (a : ℝ≥0∞) (ha0 : 0 < a) (hat : a < ⊤) (p : I) :
    ramp a ha0 hat p a = p := by
  ext
  rw [ramp_apply_of_le a ha0 hat p le_rfl,
    div_self (ENNReal.toReal_pos ha0.ne' hat.ne).ne', mul_one]

/-- `ramp a ha0 hat p` is constant equal to `p` on `(a, ⊤)`. -/
theorem ramp_apply_of_gt_of_lt_top (a : ℝ≥0∞) (ha0 : 0 < a) (hat : a < ⊤) (p : I) {x : ℝ≥0∞}
    (hax : a < x) (hx : x < ⊤) :
    ramp a ha0 hat p x = p := by
  change (if x = ⊤ then 1
    else if hxa : x ≤ a then ⟨(p : ℝ) * (x.toReal / a.toReal), ramp_val_mem_I ha0 hat p hxa⟩
    else p) = p
  simp [hx.ne, not_le.mpr hax]

/-- `ramp a ha0 hat p` is bounded above by `p` on `[0, ⊤)`. -/
theorem ramp_apply_le_of_lt_top (a : ℝ≥0∞) (ha0 : 0 < a) (hat : a < ⊤) (p : I) {x : ℝ≥0∞}
    (hx : x < ⊤) :
    ramp a ha0 hat p x ≤ p := by
  rcases le_or_gt x a with hxa | hax
  · calc
      ramp a ha0 hat p x ≤ ramp a ha0 hat p a := (ramp a ha0 hat p).monotone hxa
      _ = p := ramp_apply_self a ha0 hat p
  · rw [ramp_apply_of_gt_of_lt_top a ha0 hat p hax hx]

/-- When `0 < p` and `x < a`, `ramp a ha0 hat p x` is strictly less than `p`. -/
theorem ramp_apply_lt_of_lt (a : ℝ≥0∞) (ha0 : 0 < a) (hat : a < ⊤) {p : I} (hp : 0 < p)
    {x : ℝ≥0∞} (hxa : x < a) :
    ramp a ha0 hat p x < p := by
  rw [← Subtype.coe_lt_coe, ramp_apply_of_le a ha0 hat p hxa.le]
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hat.ne
  have hdiv : x.toReal / a.toReal < 1 :=
    (div_lt_one ha_pos).mpr (ENNReal.toReal_strict_mono hat.ne hxa)
  calc
    (p : ℝ) * (x.toReal / a.toReal) < (p : ℝ) * 1 := mul_lt_mul_of_pos_left hdiv hp
    _ = (p : ℝ) := mul_one _

/-! ### Quasi-inverse -/

/-- The left-continuous quasi-inverse of `f ∈ Δ⁺`, defined by
`f.quasiInv y = ⨆ (t : ℝ≥0∞) (_ : f t < y), t`. -/
def quasiInv (f : DistanceDistributionFun) (y : I) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0∞) (_ : f t < y), t

theorem quasiInv_def (f : DistanceDistributionFun) (y : I) :
    f.quasiInv y = ⨆ (t : ℝ≥0∞) (_ : f t < y), t := by
  rfl

/-- At `y = 1`, `f.quasiInv 1` equals `sSup {t : ℝ≥0∞ | f t < 1}`. -/
theorem quasiInv_one_eq_sSup (f : DistanceDistributionFun) :
    f.quasiInv 1 = sSup {t : ℝ≥0∞ | f t < 1} := by
  rw [quasiInv_def, sSup_eq_iSup]
  rfl

/-- If `f.quasiInv y < x`, then `y ≤ f x`. -/
theorem le_apply_of_quasiInv_lt (f : DistanceDistributionFun) {y : I} {x : ℝ≥0∞}
    (hx : f.quasiInv y < x) : y ≤ f x := by
  by_contra hlt
  have hfx : f x < y := lt_of_not_ge hlt
  have hle : x ≤ f.quasiInv y := by
    rw [quasiInv_def]
    exact le_iSup₂_of_le x hfx le_rfl
  exact not_lt_of_ge hle hx

/-- If `x < f.quasiInv y`, then `f x < y`. -/
theorem apply_lt_of_lt_quasiInv (f : DistanceDistributionFun) {y : I} {x : ℝ≥0∞}
    (hx : x < f.quasiInv y) : f x < y := by
  rw [quasiInv_def, lt_iSup_iff] at hx
  obtain ⟨t, ht⟩ := hx
  rw [lt_iSup_iff] at ht
  obtain ⟨hft, hxt⟩ := ht
  exact lt_of_le_of_lt (f.monotone hxt.le) hft

/-- If `f.quasiInv 1 < x`, then `f x = 1`. -/
theorem apply_eq_one_of_quasiInv_one_lt (f : DistanceDistributionFun) {x : ℝ≥0∞}
    (hx : f.quasiInv 1 < x) : f x = 1 :=
  le_antisymm unitInterval.le_one' (f.le_apply_of_quasiInv_lt hx)

/-- If `x < f.quasiInv 1`, then `f x < 1`. -/
theorem apply_lt_one_of_lt_quasiInv_one (f : DistanceDistributionFun) {x : ℝ≥0∞}
    (hx : x < f.quasiInv 1) : f x < 1 :=
  f.apply_lt_of_lt_quasiInv hx

end DistanceDistributionFun

end ProbabilityTheory
