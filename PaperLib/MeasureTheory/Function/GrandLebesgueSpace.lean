module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.GrandLebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Grand Lebesgue Spaces (Legacy Real-Valued `(a, b)` Interface)

This module provides the legacy real-valued `(a, b)` Grand Lebesgue space interface
`MeasureTheory.glsENorm`, `MeasureTheory.MemGLS`, and `MeasureTheory.glsNorm`, factored onto the
canonical extended Grand Lebesgue infrastructure in
`PaperLib.MeasureTheory.Function.GrandLebesgue.Basic` (`PaperLib.MeasureTheory.eGrandLpNorm`,
`PaperLib.MeasureTheory.MemGrandLp`, `PaperLib.MeasureTheory.grandLpNorm`,
`PaperLib.MeasureTheory.grandGenOn`, `PaperLib.MeasureTheory.grandInterval`) and the tail-measure
infrastructure in `PaperLib.MeasureTheory.Function.Equimeasurable` (`MeasureTheory.tailMeasure`).

For `1 ≤ a`, `glsENorm μ a b ψ f`, `MemGLS μ a b ψ f`, and `glsNorm μ a b ψ f` coincide directly
with `PaperLib.MeasureTheory.eGrandLpNorm`, `PaperLib.MeasureTheory.MemGrandLp`, and
`PaperLib.MeasureTheory.grandLpNorm` against `PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ`.
For general `0 ≤ a`, `glsENorm` supplements `eGrandLpNorm` over `[1, ∞)` with the sub-unit
exponent range `glsSupp a b ∩ Set.Iio 1`.

## Main declarations

* `MeasureTheory.glsSupp`, `MeasureTheory.glsSupp_eq_grandInterval`.
* `MeasureTheory.IsGLSGenerating`, `MeasureTheory.IsGLSGenerating.isGrandGen`.
* `MeasureTheory.glsENorm`, `MeasureTheory.MemGLS`, `MeasureTheory.glsNorm`,
  `MeasureTheory.glsENorm_eq_eGrandLpNorm`, `MeasureTheory.memGLS_iff_memGrandLp`,
  `MeasureTheory.glsNorm_eq_grandLpNorm`.
* `MeasureTheory.glsENorm_mono_tail`, `MeasureTheory.glsENorm_natural_eq_one`.

## References

* M. R. Formica, E. Ostrovsky, L. Sirota, *Tail estimations for functions belonging to Grand
  Lebesgue Spaces builded on the set with infinite measure*, arXiv:2110.02761 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section GrandLebesgue

variable {α : Type*} [MeasurableSpace α]

/-- The open exponent support interval `(a, b) ⊆ ℝ`, parameterized by a real lower endpoint `a`
and an extended-real upper endpoint `b ∈ ℝ≥0∞`. -/
@[expose] def glsSupp (a : ℝ) (b : ℝ≥0∞) : Set ℝ :=
  {p : ℝ | a < p ∧ ENNReal.ofReal p < b}

@[simp]
lemma mem_glsSupp_iff {a : ℝ} {b : ℝ≥0∞} {p : ℝ} :
    p ∈ glsSupp a b ↔ a < p ∧ ENNReal.ofReal p < b := Iff.rfl

@[simp]
lemma glsSupp_top (a : ℝ) : glsSupp a ⊤ = Ioi a := by
  ext p
  simp [glsSupp]

lemma glsSupp_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    glsSupp a (ENNReal.ofReal b) = Ioo a b := by
  ext p
  simp only [mem_glsSupp_iff, mem_Ioo, and_congr_right_iff]
  intro hap
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_trans ha hap.le)

lemma glsSupp_nonempty {a : ℝ} {b : ℝ≥0∞} (ha : 0 ≤ a) (hab : ENNReal.ofReal a < b) :
    (glsSupp a b).Nonempty := by
  rcases eq_top_or_lt_top b with rfl | hb
  · exact ⟨a + 1, by simp⟩
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (pos_of_gt hab).ne' hb.ne
    have hab_real : a < b.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ha hb.ne).mp hab
    refine ⟨(a + b.toReal) / 2, ?_⟩
    rw [mem_glsSupp_iff]
    refine ⟨by linarith, ?_⟩
    rw [← ENNReal.ofReal_toReal hb.ne, ENNReal.ofReal_lt_ofReal_iff hb_pos,
      ENNReal.toReal_ofReal hb_pos.le]
    linarith

/-- For `0 ≤ a`, `glsSupp a b` coincides with `PaperLib.MeasureTheory.grandInterval a b.toEReal`. -/
lemma glsSupp_eq_grandInterval {a : ℝ} (ha : 0 ≤ a) (b : ℝ≥0∞) :
    glsSupp a b = PaperLib.MeasureTheory.grandInterval a b.toEReal := by
  ext p
  simp only [mem_glsSupp_iff, PaperLib.MeasureTheory.mem_grandInterval_iff, and_congr_right_iff]
  intro hap
  have hp_pos : 0 ≤ p := ha.trans hap.le
  rcases eq_top_or_lt_top b with rfl | hb
  · simp [EReal.coe_ennreal_top]
  · lift b to ℝ≥0 using hb.ne
    rw [ENNReal.ofReal_lt_coe_iff hp_pos, ← EReal.coe_lt_coe_iff]
    rfl

/-- Predicate stating that `ψ : ℝ → ℝ` is a valid generating function on `(a, b)`:
`0 ≤ a`, `ENNReal.ofReal a < b`, `ψ p > 0` on `(a, b)`, and `inf_{p ∈ (a,b)} ψ p > 0`. -/
@[expose] def IsGLSGenerating (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) : Prop :=
  0 ≤ a ∧ ENNReal.ofReal a < b ∧ (∀ p ∈ glsSupp a b, 0 < ψ p) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ glsSupp a b, c ≤ ψ p

lemma isGLSGenerating_iff {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} :
    IsGLSGenerating a b ψ ↔ 0 ≤ a ∧ ENNReal.ofReal a < b ∧ (∀ p ∈ glsSupp a b, 0 < ψ p) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ p ∈ glsSupp a b, c ≤ ψ p := Iff.rfl

lemma IsGLSGenerating.pos {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (hψ : IsGLSGenerating a b ψ) {p : ℝ} (hp : p ∈ glsSupp a b) : 0 < ψ p :=
  hψ.2.2.1 p hp

lemma IsGLSGenerating.exists_pos_le {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (hψ : IsGLSGenerating a b ψ) : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ glsSupp a b, c ≤ ψ p :=
  hψ.2.2.2

/-- When `1 ≤ a`, every `IsGLSGenerating a b ψ` induces an admissible
`PaperLib.MeasureTheory.IsGrandGen` profile via `grandGenOn (glsSupp a b) ψ`. -/
lemma IsGLSGenerating.isGrandGen {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (ha : 1 ≤ a) (hψ : IsGLSGenerating a b ψ) :
    PaperLib.MeasureTheory.IsGrandGen (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) :=
  PaperLib.MeasureTheory.isGrandGen_grandGenOn
    (fun _ hp ↦ Set.mem_Ici.2 (ha.trans hp.1.le))
    (glsSupp_nonempty (zero_le_one.trans ha) hψ.2.1)
    hψ.2.2.1

/-- The extended-real Grand Lebesgue Space seminorm
`‖f‖_{Gψ[a,b]} = sup_{p ∈ (a,b)} ‖f‖_p / ψ(p)`, factored onto
`PaperLib.MeasureTheory.eGrandLpNorm` over `[1, ∞)` together with the sub-unit range
`glsSupp a b ∩ Set.Iio 1`. -/
@[expose] noncomputable def glsENorm (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (f : α → ℝ) : ℝ≥0∞ :=
  (⨆ p ∈ glsSupp a b ∩ Iio 1, eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)) ⊔
    PaperLib.MeasureTheory.eGrandLpNorm f (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ

/-- Membership of a measurable function `f` in the Grand Lebesgue Space `Gψ[a,b]`. -/
@[expose] def MemGLS (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ glsENorm μ a b ψ f < ⊤

/-- The real-valued Grand Lebesgue Space seminorm `‖f‖_{Gψ[a,b]} ∈ [0, ∞)`. -/
@[expose] noncomputable def glsNorm (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (f : α → ℝ) : ℝ :=
  (glsENorm μ a b ψ f).toReal

lemma glsENorm_def (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ f =
      ⨆ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) := by
  apply le_antisymm
  · refine sup_le (iSup₂_le fun p hp ↦ le_iSup₂
        (f := fun q _ ↦ eLpNorm f (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p hp.1) ?_
    rw [PaperLib.MeasureTheory.eGrandLpNorm_def]
    refine iSup₂_le fun p _ ↦ ?_
    by_cases hp : p ∈ glsSupp a b
    · rw [PaperLib.MeasureTheory.grandGenOn_of_mem hp]
      exact le_iSup₂
        (f := fun q _ ↦ eLpNorm f (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p hp
    · simp [PaperLib.MeasureTheory.grandGenOn_of_notMem hp]
  · refine iSup₂_le fun p hp ↦ ?_
    rcases lt_or_ge p 1 with hp1 | hp1
    · exact le_sup_of_le_left (le_iSup₂
        (f := fun q _ ↦ eLpNorm f (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p ⟨hp, hp1⟩)
    · refine le_sup_of_le_right ?_
      rw [← PaperLib.MeasureTheory.grandGenOn_of_mem hp]
      exact PaperLib.MeasureTheory.div_le_eGrandLpNorm hp1

/-- When `1 ≤ a`, `glsENorm μ a b ψ f` equals
`PaperLib.MeasureTheory.eGrandLpNorm f (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ`. -/
lemma glsENorm_eq_eGrandLpNorm {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} (ha : 1 ≤ a)
    (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ f =
      PaperLib.MeasureTheory.eGrandLpNorm f
        (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ := by
  have hsub : glsSupp a b ⊆ Ici 1 := fun _ hp ↦ Set.mem_Ici.2 (ha.trans hp.1.le)
  rw [glsENorm_def, PaperLib.MeasureTheory.eGrandLpNorm_grandGenOn hsub]

lemma memGLS_iff {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ} :
    MemGLS μ a b ψ f ↔ AEStronglyMeasurable f μ ∧ glsENorm μ a b ψ f < ⊤ := Iff.rfl

/-- When `1 ≤ a`, `MemGLS μ a b ψ f` is equivalent to
`PaperLib.MeasureTheory.MemGrandLp f (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ`. -/
lemma memGLS_iff_memGrandLp {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} (ha : 1 ≤ a)
    {ψ : ℝ → ℝ} {f : α → ℝ} :
    MemGLS μ a b ψ f ↔
      PaperLib.MeasureTheory.MemGrandLp f
        (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ := by
  simp only [memGLS_iff, PaperLib.MeasureTheory.memGrandLp_iff, glsENorm_eq_eGrandLpNorm ha]

lemma glsNorm_def (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsNorm μ a b ψ f = (glsENorm μ a b ψ f).toReal := rfl

/-- When `1 ≤ a`, `glsNorm μ a b ψ f` equals
`PaperLib.MeasureTheory.grandLpNorm f (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ`. -/
lemma glsNorm_eq_grandLpNorm {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} (ha : 1 ≤ a)
    (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsNorm μ a b ψ f =
      PaperLib.MeasureTheory.grandLpNorm f
        (PaperLib.MeasureTheory.grandGenOn (glsSupp a b) ψ) μ := by
  simp only [glsNorm_def, PaperLib.MeasureTheory.grandLpNorm_def, glsENorm_eq_eGrandLpNorm ha]

@[simp]
lemma glsNorm_nonneg (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    0 ≤ glsNorm μ a b ψ f :=
  ENNReal.toReal_nonneg

lemma ofReal_glsNorm {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    (hf : glsENorm μ a b ψ f ≠ ⊤) :
    ENNReal.ofReal (glsNorm μ a b ψ f) = glsENorm μ a b ψ f :=
  ENNReal.ofReal_toReal hf

lemma glsENorm_le_iff {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    {C : ℝ≥0∞} :
    glsENorm μ a b ψ f ≤ C ↔
      ∀ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) ≤ C := by
  simp [glsENorm_def]

lemma eLpNorm_le_glsENorm_mul {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    {p : ℝ} (hp : p ∈ glsSupp a b) (hψp : 0 < ψ p) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ glsENorm μ a b ψ f * ENNReal.ofReal (ψ p) := by
  have hpos : ENNReal.ofReal (ψ p) ≠ 0 := (ENNReal.ofReal_pos.mpr hψp).ne'
  have htop : ENNReal.ofReal (ψ p) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← ENNReal.div_le_iff hpos htop, glsENorm_def]
  exact le_iSup₂ (f := fun p _ ↦ eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)) p hp

lemma MemGLS.memLp {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    (hf : MemGLS μ a b ψ f) {p : ℝ} (hp : p ∈ glsSupp a b) (hp_pos : 0 < p) (hψp : 0 < ψ p) :
    MemLp f (ENNReal.ofReal p) μ :=
  (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)).mpr <|
    lt_of_le_of_lt (eLpNorm_le_glsENorm_mul hp hψp)
      (ENNReal.mul_lt_top (memGLS_iff.mp hf).2 ENNReal.ofReal_lt_top)

lemma lpNorm_le_glsNorm_mul {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    (hf : glsENorm μ a b ψ f ≠ ⊤) {p : ℝ} (hp : p ∈ glsSupp a b) (hψp : 0 < ψ p) :
    lpNorm f (ENNReal.ofReal p) μ ≤ glsNorm μ a b ψ f * ψ p := by
  have h1 := eLpNorm_le_glsENorm_mul (μ := μ) (f := f) hp hψp
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) h1
  rwa [toReal_eLpNorm, ENNReal.toReal_mul, ← glsNorm_def, ENNReal.toReal_ofReal hψp.le] at h2

@[simp]
lemma glsENorm_zero (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) :
    glsENorm μ a b ψ (0 : α → ℝ) = 0 := by
  simp [glsENorm, PaperLib.MeasureTheory.eGrandLpNorm_zero]

@[simp]
lemma glsENorm_neg (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ (-f) = glsENorm μ a b ψ f := by
  simp [glsENorm, PaperLib.MeasureTheory.eGrandLpNorm_neg]

lemma glsENorm_const_smul (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (c : ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ (c • f) = ENNReal.ofReal |c| * glsENorm μ a b ψ f := by
  simp only [glsENorm_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, mul_div_assoc]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [ENNReal.mul_iSup]

lemma glsNorm_const_smul (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (c : ℝ) (f : α → ℝ) :
    glsNorm μ a b ψ (c • f) = |c| * glsNorm μ a b ψ f := by
  simp [glsNorm_def, glsENorm_const_smul, ENNReal.toReal_mul]

/-- Tail domination implies Grand Lebesgue seminorm domination for measurable functions. -/
theorem glsENorm_mono_tail {β : Type*} [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞} (ha : 0 ≤ a) {ψ : ℝ → ℝ}
    {f : α → ℝ} {g : β → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g t) :
    glsENorm μ a b ψ f ≤ glsENorm ν a b ψ g := by
  refine sup_le ?_ ?_
  · refine iSup₂_le fun p hp ↦ ?_
    have hp_pos : 0 < p := lt_of_le_of_lt ha hp.1.1
    calc eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)
        ≤ eLpNorm g (ENNReal.ofReal p) ν / ENNReal.ofReal (ψ p) :=
          ENNReal.div_le_div_right (eLpNorm_le_of_tailMeasure_le hf hg htail hp_pos) _
      _ ≤ glsENorm ν a b ψ g := by
          rw [glsENorm_def]
          exact le_iSup₂
            (f := fun q _ ↦ eLpNorm g (ENNReal.ofReal q) ν / ENNReal.ofReal (ψ q)) p hp.1
  · exact (PaperLib.MeasureTheory.eGrandLpNorm_mono_tail hf hg htail _).trans le_sup_right

/-- Under the natural generating function `ψ_f(p) = ‖f‖_p`, any function with finite nonzero
`Lᵖ` norms on `(a, b)` has Grand Lebesgue seminorm equal to `1`. -/
theorem glsENorm_natural_eq_one {μ : Measure α} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) (hab : ENNReal.ofReal a < b) {f : α → ℝ}
    (hf : ∀ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ ≠ 0 ∧
      eLpNorm f (ENNReal.ofReal p) μ ≠ ∞) :
    glsENorm μ a b (fun p ↦ lpNorm f (ENNReal.ofReal p) μ) f = 1 := by
  have h_term : ∀ p ∈ glsSupp a b,
      eLpNorm f (ENNReal.ofReal p) μ /
        ENNReal.ofReal (lpNorm f (ENNReal.ofReal p) μ) = 1 := by
    intro p hp
    have h0 : eLpNorm f (ENNReal.ofReal p) μ ≠ 0 := (hf p hp).1
    have htop : eLpNorm f (ENNReal.ofReal p) μ ≠ ∞ := (hf p hp).2
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal htop]
    exact ENNReal.div_self h0 htop
  apply le_antisymm
  · rw [glsENorm_le_iff]
    intro p hp
    rw [h_term p hp]
  · obtain ⟨p₀, hp₀⟩ := glsSupp_nonempty ha hab
    calc
      (1 : ℝ≥0∞)
        = eLpNorm f (ENNReal.ofReal p₀) μ /
            ENNReal.ofReal (lpNorm f (ENNReal.ofReal p₀) μ) := (h_term p₀ hp₀).symm
      _ ≤ glsENorm μ a b (fun p ↦ lpNorm f (ENNReal.ofReal p) μ) f := by
          rw [glsENorm_def]
          exact le_iSup₂ (f := fun p _ ↦
            eLpNorm f (ENNReal.ofReal p) μ /
              ENNReal.ofReal (lpNorm f (ENNReal.ofReal p) μ)) p₀ hp₀

end GrandLebesgue

end MeasureTheory
