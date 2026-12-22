module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

-- Proof-only: two-function layer-cake representation on arbitrary measure spaces.
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Equimeasurability, Tail Measures, and the Hardy–Littlewood Rearrangement Inequality

Two nonnegative extended-real functions `f : α → ℝ≥0∞` and `g : β → ℝ≥0∞` on arbitrary measure
spaces `(α, μ)` and `(β, ν)` are *equimeasurable* (`MeasureTheory.Equimeasurable f μ g ν`) when all
their strict superlevel sets carry equal measure: `μ {x | c < f x} = ν {y | c < g y}` for every
threshold `c : ℝ≥0∞`. More generally, mappings `f : α → E₁` and `g : β → E₂` into types equipped
with extended norms (`ENorm`) are *norm-equimeasurable*
(`MeasureTheory.EquimeasurableENorm f μ g ν`) when `x ↦ ‖f x‖ₑ` and `y ↦ ‖g y‖ₑ` are
equimeasurable. For real-valued functions `f : α → ℝ`, the extended-real tail measure function
`MeasureTheory.tailMeasure μ f t = μ {x | t < |f x|}` captures the superlevel distribution.

This module develops the structural, rearrangement, and integral theory of equimeasurability on
arbitrary measure spaces (with no finiteness or σ-finiteness assumptions), culminating in the
general Hardy–Littlewood rearrangement inequality:

1. **Equimeasurability and pullbacks** (`MeasureTheory.Equimeasurable`,
   `MeasureTheory.EquimeasurableENorm`): equivalence relation structure (`refl`, `symm`, `trans`),
   almost-everywhere congruence (`of_ae_eq`, `congr_ae`), measure-preserving pullbacks
   (`MeasurePreserving.equimeasurable_comp`), equimeasurability of the decreasing rearrangement
   `μ.decreasingRearrangement f` on `(0, ∞)` with `f`
   (`MeasureTheory.equimeasurable_decreasingRearrangement`), and stability under scalar
   multiplication, constant truncation, and positive real powers (`const_mul`, `sub_const`, `rpow`).
2. **Rearrangement characterization and integral / `Lᵖ` invariance**: two functions are
   equimeasurable if and only if their decreasing rearrangements agree on `ℝ`, or equivalently on
   `Set.Ioi 0` (`MeasureTheory.equimeasurable_iff_decreasingRearrangement_eq`,
   `MeasureTheory.equimeasurable_iff_decreasingRearrangement_eqOn_Ioi`). Consequently,
   equimeasurable functions share identical essential suprema, `p`-th power lower integrals for all
   `0 < p`, lower integrals, `Lᵖ` seminorms (`eLpNorm`), and `Lᵖ` membership (`MemLp`) for all
   `p ∈ [0, ∞]`.
3. **Tail measure and layer-cake moments** (`MeasureTheory.tailMeasure`,
   `MeasureTheory.mul_rpow_tailMeasure_le_eLpNorm_rpow`,
   `MeasureTheory.eLpNorm_rpow_eq_lintegral_tailMeasure`,
   `MeasureTheory.eLpNorm_le_of_tailMeasure_le`): monotonicity, right-continuity, Chebyshev–Markov
   bound, layer-cake moment identity, and tail-domination monotonicity of `eLpNorm`.
4. **General Hardy–Littlewood rearrangement inequality**
   (`MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul`,
   `MeasureTheory.lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul`): for any measure
   `μ` and any `μ`-almost everywhere measurable `f, g : α → ℝ≥0∞`,
   `∫⁻ x, f x * g x ∂μ ≤ ∫⁻ s in Set.Ioi 0, f* s * g* s`, proved via the two-function layer-cake
   identity and `MeasureTheory.volume_restrict_inter_setOf_lt_decreasingRearrangement`.
5. **Authentic sharpness and non-vacuity witnesses on `Fin 2` with counting measure**: disjoint
   singleton indicators `({0}).indicator 1` and `({1}).indicator 1` on `Fin 2` are distinct yet
   equimeasurable (`MeasureTheory.exists_ne_and_equimeasurable`) and exhibit strict inequality
   `0 < 1` in the Hardy–Littlewood rearrangement inequality
   (`MeasureTheory.exists_lintegral_mul_lt_lintegral_decreasingRearrangement_mul`), whereas
   co-monotone indicators achieve equality and `0` vs `1` witness non-equimeasurability.

## Main declarations

* `MeasureTheory.Equimeasurable`, `MeasureTheory.EquimeasurableENorm`,
  `MeasureTheory.equimeasurable_iff`, `MeasureTheory.equimeasurableENorm_iff`,
  `MeasureTheory.EquimeasurableENorm.equimeasurable_enorm`.
* `MeasureTheory.Equimeasurable.refl`, `MeasureTheory.Equimeasurable.symm`,
  `MeasureTheory.Equimeasurable.trans`, `MeasureTheory.Equimeasurable.of_ae_eq`,
  `MeasureTheory.Equimeasurable.congr_ae`, `MeasureTheory.MeasurePreserving.equimeasurable_comp`,
  `MeasureTheory.equimeasurable_decreasingRearrangement`,
  `MeasureTheory.Equimeasurable.const_mul`, `MeasureTheory.Equimeasurable.sub_const`,
  `MeasureTheory.Equimeasurable.rpow`, `MeasureTheory.Measure.decreasingRearrangement_rpow`.
* `MeasureTheory.equimeasurable_iff_decreasingRearrangement_eq`,
  `MeasureTheory.equimeasurable_iff_decreasingRearrangement_eqOn_Ioi`,
  `MeasureTheory.Equimeasurable.decreasingRearrangement_eq`,
  `MeasureTheory.Equimeasurable.essSup_eq`, `MeasureTheory.Equimeasurable.lintegral_rpow_eq`,
  `MeasureTheory.Equimeasurable.lintegral_eq`, `MeasureTheory.Equimeasurable.eLpNorm_eq`,
  `MeasureTheory.Equimeasurable.memLp_iff`.
* `MeasureTheory.EquimeasurableENorm.decreasingRearrangement_enorm_eq`,
  `MeasureTheory.EquimeasurableENorm.eLpNormEssSup_eq`,
  `MeasureTheory.EquimeasurableENorm.eLpNorm_eq`,
  `MeasureTheory.EquimeasurableENorm.memLp_iff`.
* `MeasureTheory.tailMeasure`, `MeasureTheory.tailMeasure_antitone`,
  `MeasureTheory.tendsto_tailMeasure_nhdsGT`, `MeasureTheory.mul_rpow_tailMeasure_le_eLpNorm_rpow`,
  `MeasureTheory.eLpNorm_rpow_eq_lintegral_tailMeasure`,
  `MeasureTheory.eLpNorm_le_of_tailMeasure_le`.
* `MeasureTheory.volume_restrict_inter_setOf_lt_decreasingRearrangement`,
  `MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul`,
  `MeasureTheory.lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul`.
* `MeasureTheory.exists_ne_and_equimeasurable`,
  `MeasureTheory.exists_not_equimeasurable`,
  `MeasureTheory.exists_not_equimeasurableENorm`,
  `MeasureTheory.exists_lintegral_mul_lt_lintegral_decreasingRearrangement_mul`,
  `MeasureTheory.exists_pos_lintegral_mul_eq_lintegral_decreasingRearrangement_mul`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Definition of Equimeasurability and Norm-Equimeasurability -/

section Defs

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {κ : Measure γ}

/-- Two functions `f : α → ℝ≥0∞` and `g : β → ℝ≥0∞` on measure spaces `(α, μ)` and `(β, ν)` are
**equimeasurable** if for every threshold `c : ℝ≥0∞`, their strict superlevel sets have equal
measure: `μ {x | c < f x} = ν {y | c < g y}`. -/
def Equimeasurable (f : α → ℝ≥0∞) (μ : Measure α) (g : β → ℝ≥0∞) (ν : Measure β) : Prop :=
  ∀ c : ℝ≥0∞, μ {x | c < f x} = ν {y | c < g y}

/-- Two mappings `f : α → E₁` and `g : β → E₂` into types equipped with extended norms (`ENorm`)
are **norm-equimeasurable** with respect to `(μ, ν)` if `x ↦ ‖f x‖ₑ` and `y ↦ ‖g y‖ₑ` are
equimeasurable. -/
def EquimeasurableENorm {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    (f : α → E₁) (μ : Measure α) (g : β → E₂) (ν : Measure β) : Prop :=
  Equimeasurable (‖f ·‖ₑ) μ (‖g ·‖ₑ) ν

/-- Equivalence unfolding of `MeasureTheory.Equimeasurable`. -/
@[simp, grind =]
theorem equimeasurable_iff {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} :
    Equimeasurable f μ g ν ↔ ∀ c : ℝ≥0∞, μ {x | c < f x} = ν {y | c < g y} :=
  Iff.rfl

/-- Equivalence unfolding of `MeasureTheory.EquimeasurableENorm`. -/
@[simp, grind =]
theorem equimeasurableENorm_iff {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {g : β → E₂} :
    EquimeasurableENorm f μ g ν ↔ ∀ c : ℝ≥0∞, μ {x | c < ‖f x‖ₑ} = ν {y | c < ‖g y‖ₑ} :=
  Iff.rfl

/-- Applying an `Equimeasurable` hypothesis at threshold `c : ℝ≥0∞` yields equality of strict
superlevel measures. -/
theorem Equimeasurable.measure_setOf_lt_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (c : ℝ≥0∞) :
    μ {x | c < f x} = ν {y | c < g y} :=
  h c

/-- Applying an `EquimeasurableENorm` hypothesis at threshold `c : ℝ≥0∞` yields equality of strict
extended-norm superlevel measures. -/
theorem EquimeasurableENorm.measure_setOf_lt_enorm_eq {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {g : β → E₂} (h : EquimeasurableENorm f μ g ν) (c : ℝ≥0∞) :
    μ {x | c < ‖f x‖ₑ} = ν {y | c < ‖g y‖ₑ} :=
  h c

/-- An `EquimeasurableENorm` hypothesis viewed directly as `Equimeasurable` of the extended
norms. -/
theorem EquimeasurableENorm.equimeasurable_enorm {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {g : β → E₂} (h : EquimeasurableENorm f μ g ν) :
    Equimeasurable (‖f ·‖ₑ) μ (‖g ·‖ₑ) ν :=
  h

/-- For `ℝ≥0∞`-valued functions, `EquimeasurableENorm` coincides with `Equimeasurable`. -/
theorem equimeasurableENorm_ennreal_iff {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} :
    EquimeasurableENorm f μ g ν ↔ Equimeasurable f μ g ν := by
  simp only [equimeasurableENorm_iff, equimeasurable_iff, eNorm_eq_self]

/-! ### Equivalence Structure, Almost-Everywhere Congruence, and Pullbacks -/

/-- Equimeasurability is reflexive. -/
theorem Equimeasurable.refl (f : α → ℝ≥0∞) (μ : Measure α) :
    Equimeasurable f μ f μ :=
  fun _ ↦ rfl

/-- Equimeasurability is symmetric. -/
@[symm]
theorem Equimeasurable.symm {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) : Equimeasurable g ν f μ :=
  fun c ↦ (h c).symm

/-- Equimeasurability is transitive across arbitrary measure spaces. -/
@[trans]
theorem Equimeasurable.trans {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {k : γ → ℝ≥0∞}
    (hfg : Equimeasurable f μ g ν) (hgk : Equimeasurable g ν k κ) :
    Equimeasurable f μ k κ :=
  fun c ↦ (hfg c).trans (hgk c)

/-- Two functions that agree `μ`-almost everywhere are equimeasurable with respect to `(μ, μ)`. -/
theorem Equimeasurable.of_ae_eq {f₁ f₂ : α → ℝ≥0∞} (h : f₁ =ᵐ[μ] f₂) :
    Equimeasurable f₁ μ f₂ μ := fun c ↦
  measure_congr (h.mono fun _ hx ↦ by simp [hx])

/-- Equimeasurability is invariant under replacing both functions by almost-everywhere equal
representatives. -/
theorem Equimeasurable.congr_ae {f₁ f₂ : α → ℝ≥0∞} {g₁ g₂ : β → ℝ≥0∞}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[ν] g₂) (h : Equimeasurable f₁ μ g₁ ν) :
    Equimeasurable f₂ μ g₂ ν :=
  (Equimeasurable.of_ae_eq hf.symm).trans (h.trans (Equimeasurable.of_ae_eq hg))

/-- Equimeasurability is invariant under almost-everywhere congruence on the left. -/
theorem Equimeasurable.congr_left_ae {f₁ f₂ : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hf : f₁ =ᵐ[μ] f₂) (h : Equimeasurable f₁ μ g ν) :
    Equimeasurable f₂ μ g ν :=
  h.congr_ae hf EventuallyEq.rfl

/-- Equimeasurability is invariant under almost-everywhere congruence on the right. -/
theorem Equimeasurable.congr_right_ae {f : α → ℝ≥0∞} {g₁ g₂ : β → ℝ≥0∞}
    (hg : g₁ =ᵐ[ν] g₂) (h : Equimeasurable f μ g₁ ν) :
    Equimeasurable f μ g₂ ν :=
  h.congr_ae EventuallyEq.rfl hg

/-- Pulling back a `ν`-almost everywhere measurable function `g : β → ℝ≥0∞` along a
measure-preserving map `φ : α → β` produces a function `g ∘ φ` equimeasurable with `g`. -/
theorem MeasurePreserving.equimeasurable_comp {φ : α → β} {g : β → ℝ≥0∞}
    (hφ : MeasurePreserving φ μ ν) (hg : AEMeasurable g ν) :
    Equimeasurable (g ∘ φ) μ g ν :=
  fun _ ↦ hφ.measure_preimage (hg.nullMeasurable measurableSet_Ioi)

/-- The decreasing rearrangement `μ.decreasingRearrangement f` on `(0, ∞)` (equipped with
restricted Lebesgue measure) is equimeasurable with `f` on `(α, μ)`. No measurability or
finiteness assumption on `f` or `μ` is required. -/
theorem equimeasurable_decreasingRearrangement (f : α → ℝ≥0∞) (μ : Measure α) :
    Equimeasurable (μ.decreasingRearrangement f) (volume.restrict (Ioi 0)) f μ :=
  μ.volume_restrict_setOf_lt_decreasingRearrangement f

/-- Norm-equimeasurability is reflexive. -/
theorem EquimeasurableENorm.refl {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    EquimeasurableENorm f μ f μ :=
  Equimeasurable.refl (‖f ·‖ₑ) μ

/-- Norm-equimeasurability is symmetric. -/
@[symm]
theorem EquimeasurableENorm.symm {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {g : β → E₂} (h : EquimeasurableENorm f μ g ν) :
    EquimeasurableENorm g ν f μ :=
  Equimeasurable.symm h

/-- Norm-equimeasurability is transitive across arbitrary measure spaces and normed target types. -/
@[trans]
theorem EquimeasurableENorm.trans {E₁ E₂ E₃ : Type*} [ENorm E₁] [ENorm E₂] [ENorm E₃]
    {f : α → E₁} {g : β → E₂} {k : γ → E₃}
    (hfg : EquimeasurableENorm f μ g ν) (hgk : EquimeasurableENorm g ν k κ) :
    EquimeasurableENorm f μ k κ :=
  Equimeasurable.trans hfg hgk

/-- Two mappings whose extended norms agree `μ`-almost everywhere are norm-equimeasurable. -/
theorem EquimeasurableENorm.of_ae_eq_enorm {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f₁ : α → E₁} {f₂ : α → E₂} (h : (‖f₁ ·‖ₑ) =ᵐ[μ] (‖f₂ ·‖ₑ)) :
    EquimeasurableENorm f₁ μ f₂ μ :=
  Equimeasurable.of_ae_eq h

/-- Two mappings that agree `μ`-almost everywhere are norm-equimeasurable. -/
theorem EquimeasurableENorm.of_ae_eq {E : Type*} [ENorm E]
    {f₁ f₂ : α → E} (h : f₁ =ᵐ[μ] f₂) :
    EquimeasurableENorm f₁ μ f₂ μ :=
  EquimeasurableENorm.of_ae_eq_enorm (h.mono fun _ hx ↦ congr_arg eNorm hx)

/-- Norm-equimeasurability is invariant under almost-everywhere congruence of the extended norms. -/
theorem EquimeasurableENorm.congr_ae_enorm {E₁ E₂ E₁' E₂' : Type*}
    [ENorm E₁] [ENorm E₂] [ENorm E₁'] [ENorm E₂']
    {f₁ : α → E₁} {f₂ : α → E₁'} {g₁ : β → E₂} {g₂ : β → E₂'}
    (hf : (‖f₁ ·‖ₑ) =ᵐ[μ] (‖f₂ ·‖ₑ)) (hg : (‖g₁ ·‖ₑ) =ᵐ[ν] (‖g₂ ·‖ₑ))
    (h : EquimeasurableENorm f₁ μ g₁ ν) :
    EquimeasurableENorm f₂ μ g₂ ν :=
  Equimeasurable.congr_ae hf hg h

/-- Norm-equimeasurability is invariant under almost-everywhere congruence of the mappings. -/
theorem EquimeasurableENorm.congr_ae {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f₁ f₂ : α → E₁} {g₁ g₂ : β → E₂}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[ν] g₂) (h : EquimeasurableENorm f₁ μ g₁ ν) :
    EquimeasurableENorm f₂ μ g₂ ν :=
  h.congr_ae_enorm (hf.mono fun _ hx ↦ congr_arg eNorm hx) (hg.mono fun _ hy ↦ congr_arg eNorm hy)

/-- Pulling back a mapping `g : β → E` whose extended norm is `ν`-almost everywhere measurable
along a measure-preserving map `φ : α → β` yields a mapping `g ∘ φ` norm-equimeasurable with `g`. -/
theorem MeasurePreserving.equimeasurableENorm_comp_of_aemeasurable {E : Type*} [ENorm E]
    {φ : α → β} {g : β → E} (hφ : MeasurePreserving φ μ ν) (hg : AEMeasurable (‖g ·‖ₑ) ν) :
    EquimeasurableENorm (g ∘ φ) μ g ν :=
  hφ.equimeasurable_comp hg

/-- Pulling back a `ν`-almost everywhere strongly measurable mapping `g : β → E` into a
topological space with continuous extended norm along a measure-preserving map `φ : α → β`
produces a mapping `g ∘ φ` norm-equimeasurable with `g`. -/
theorem MeasurePreserving.equimeasurableENorm_comp {E : Type*}
    [TopologicalSpace E] [ContinuousENorm E] {φ : α → β} {g : β → E}
    (hφ : MeasurePreserving φ μ ν) (hg : AEStronglyMeasurable g ν) :
    EquimeasurableENorm (g ∘ φ) μ g ν :=
  hφ.equimeasurable_comp hg.eNorm

/-- The decreasing rearrangement of `x ↦ ‖f x‖ₑ` on `(0, ∞)` is norm-equimeasurable with `f`. -/
theorem equimeasurableENorm_decreasingRearrangement {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) :
    EquimeasurableENorm (μ.decreasingRearrangement (‖f ·‖ₑ)) (volume.restrict (Ioi 0)) f μ := by
  intro c
  simpa only [eNorm_eq_self] using μ.volume_restrict_setOf_lt_decreasingRearrangement (‖f ·‖ₑ) c

/-! ### Rearrangement Characterization and Algebraic Operations -/

/-- If `f` on `(α, μ)` and `g` on `(β, ν)` are equimeasurable, their decreasing rearrangements on
`ℝ` are identical. -/
theorem Equimeasurable.decreasingRearrangement_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) :
    μ.decreasingRearrangement f = ν.decreasingRearrangement g := by
  ext s
  simp only [Measure.decreasingRearrangement_def, h _]

/-- Two functions `f` on `(α, μ)` and `g` on `(β, ν)` are equimeasurable if and only if their
decreasing rearrangements agree on `Set.Ioi 0`. -/
theorem equimeasurable_iff_decreasingRearrangement_eqOn_Ioi {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} :
    Equimeasurable f μ g ν ↔
      EqOn (μ.decreasingRearrangement f) (ν.decreasingRearrangement g) (Ioi 0) := by
  refine ⟨fun h s _ ↦ congr_fun h.decreasingRearrangement_eq s, fun h c ↦ ?_⟩
  rw [← μ.volume_restrict_setOf_lt_decreasingRearrangement f c,
    ← ν.volume_restrict_setOf_lt_decreasingRearrangement g c]
  refine measure_congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
  simp only [mem_ofPred_eq, h hs]

/-- Two functions `f` on `(α, μ)` and `g` on `(β, ν)` are equimeasurable if and only if their
decreasing rearrangements `μ.decreasingRearrangement f` and `ν.decreasingRearrangement g` are
equal on `ℝ`. -/
theorem equimeasurable_iff_decreasingRearrangement_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} :
    Equimeasurable f μ g ν ↔
      μ.decreasingRearrangement f = ν.decreasingRearrangement g :=
  ⟨Equimeasurable.decreasingRearrangement_eq, fun h ↦
    equimeasurable_iff_decreasingRearrangement_eqOn_Ioi.2 (h ▸ eqOn_refl _ _)⟩

/-- Equimeasurability is preserved under multiplication by a constant `a : ℝ≥0∞`. -/
theorem Equimeasurable.const_mul {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (a : ℝ≥0∞) :
    Equimeasurable (fun x ↦ a * f x) μ (fun y ↦ a * g y) ν := by
  rw [equimeasurable_iff_decreasingRearrangement_eq]
  ext s
  rw [μ.decreasingRearrangement_const_mul, ν.decreasingRearrangement_const_mul,
    h.decreasingRearrangement_eq]

/-- Equimeasurability is preserved under truncated subtraction of a constant `c : ℝ≥0∞`. -/
theorem Equimeasurable.sub_const {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (c : ℝ≥0∞) :
    Equimeasurable (fun x ↦ f x - c) μ (fun y ↦ g y - c) ν := by
  rw [equimeasurable_iff_decreasingRearrangement_eq]
  ext s
  rw [μ.decreasingRearrangement_sub_const, ν.decreasingRearrangement_sub_const,
    h.decreasingRearrangement_eq]

/-- Equimeasurability is preserved under raising to any positive real power `p > 0`. -/
theorem Equimeasurable.rpow {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) {p : ℝ} (hp : 0 < p) :
    Equimeasurable (fun x ↦ f x ^ p) μ (fun y ↦ g y ^ p) ν := by
  rw [equimeasurable_iff_decreasingRearrangement_eq]
  ext s
  rw [μ.decreasingRearrangement_rpow f hp, ν.decreasingRearrangement_rpow g hp,
    h.decreasingRearrangement_eq]

/-! ### Preservation of Essential Suprema, Moments, and Lebesgue Norms -/

/-- Equimeasurable functions have equal essential suprema. -/
theorem Equimeasurable.essSup_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) :
    essSup f μ = essSup g ν := by
  rw [← μ.decreasingRearrangement_zero f, ← ν.decreasingRearrangement_zero g,
    h.decreasingRearrangement_eq]

/-- Equimeasurable almost-everywhere measurable functions have equal `p`-th power lower integrals
for every real `p > 0`. -/
theorem Equimeasurable.lintegral_rpow_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, f x ^ p ∂μ = ∫⁻ y, g y ^ p ∂ν := by
  rw [← μ.lintegral_rpow_decreasingRearrangement hf hp,
    ← ν.lintegral_rpow_decreasingRearrangement hg hp, h.decreasingRearrangement_eq]

/-- Equimeasurable almost-everywhere measurable functions have equal lower integrals. -/
theorem Equimeasurable.lintegral_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    ∫⁻ x, f x ∂μ = ∫⁻ y, g y ∂ν := by
  simpa using h.lintegral_rpow_eq hf hg one_pos

/-- Equimeasurable almost-everywhere measurable functions have equal `Lᵖ` seminorms (`eLpNorm`)
for every exponent `p ∈ [0, ∞]`. -/
theorem Equimeasurable.eLpNorm_eq {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm g p ν := by
  rw [← μ.eLpNorm_decreasingRearrangement hf p, ← ν.eLpNorm_decreasingRearrangement hg p,
    h.decreasingRearrangement_eq]

/-- Equimeasurable almost-everywhere measurable functions satisfy `MemLp f p μ ↔ MemLp g p ν`
for every exponent `p ∈ [0, ∞]`. -/
theorem Equimeasurable.memLp_iff {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (h : Equimeasurable f μ g ν) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {p : ℝ≥0∞} :
    MemLp f p μ ↔ MemLp g p ν := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [memLp_zero_iff, hf.aestronglyMeasurable, hg.aestronglyMeasurable, true_and]
    have h0 : μ (Function.support fun x ↦ ‖f x‖ₑ) = ν (Function.support fun y ↦ ‖g y‖ₑ) := by
      simpa only [Function.support, eNorm_eq_self, ← pos_iff_ne_zero] using h 0
    rw [h0]
  · rw [← μ.memLp_decreasingRearrangement_iff hf hp, ← ν.memLp_decreasingRearrangement_iff hg hp,
      h.decreasingRearrangement_eq]

/-- Norm-equimeasurable mappings have identical decreasing rearrangements of their extended
norms. -/
theorem EquimeasurableENorm.decreasingRearrangement_enorm_eq
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : β → E₂}
    (h : EquimeasurableENorm f μ g ν) :
    μ.decreasingRearrangement (‖f ·‖ₑ) = ν.decreasingRearrangement (‖g ·‖ₑ) :=
  Equimeasurable.decreasingRearrangement_eq h

/-- Two mappings are norm-equimeasurable if and only if the decreasing rearrangements of their
extended norms agree on `ℝ`. -/
theorem equimeasurableENorm_iff_decreasingRearrangement_enorm_eq
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : β → E₂} :
    EquimeasurableENorm f μ g ν ↔
      μ.decreasingRearrangement (‖f ·‖ₑ) = ν.decreasingRearrangement (‖g ·‖ₑ) :=
  equimeasurable_iff_decreasingRearrangement_eq

/-- Two mappings are norm-equimeasurable if and only if the decreasing rearrangements of their
extended norms agree on `Set.Ioi 0`. -/
theorem equimeasurableENorm_iff_decreasingRearrangement_enorm_eqOn_Ioi
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : β → E₂} :
    EquimeasurableENorm f μ g ν ↔
      EqOn (μ.decreasingRearrangement (‖f ·‖ₑ)) (ν.decreasingRearrangement (‖g ·‖ₑ)) (Ioi 0) :=
  equimeasurable_iff_decreasingRearrangement_eqOn_Ioi

/-- Norm-equimeasurable mappings have equal `L∞` essential-supremum seminorms (`eLpNormEssSup`). -/
theorem EquimeasurableENorm.eLpNormEssSup_eq
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : β → E₂}
    (h : EquimeasurableENorm f μ g ν) :
    eLpNormEssSup f μ = eLpNormEssSup g ν := by
  simpa only [eLpNormEssSup_eq_essSup_eNorm] using Equimeasurable.essSup_eq h

/-- Norm-equimeasurable mappings whose extended norms are almost everywhere measurable have equal
`p`-th power lower integrals of their extended norms for every `p > 0`. -/
theorem EquimeasurableENorm.lintegral_rpow_enorm_eq
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : β → E₂}
    (h : EquimeasurableENorm f μ g ν) (hf : AEMeasurable (‖f ·‖ₑ) μ) (hg : AEMeasurable (‖g ·‖ₑ) ν)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ y, ‖g y‖ₑ ^ p ∂ν :=
  Equimeasurable.lintegral_rpow_eq h hf hg hp

/-- Norm-equimeasurable mappings whose extended norms are almost everywhere measurable have equal
lower integrals of their extended norms. -/
theorem EquimeasurableENorm.lintegral_enorm_eq
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : β → E₂}
    (h : EquimeasurableENorm f μ g ν) (hf : AEMeasurable (‖f ·‖ₑ) μ)
    (hg : AEMeasurable (‖g ·‖ₑ) ν) :
    ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ y, ‖g y‖ₑ ∂ν :=
  Equimeasurable.lintegral_eq h hf hg

/-- Norm-equimeasurable almost-everywhere strongly measurable mappings into topological spaces
equipped with continuous extended norms have equal `Lᵖ` seminorms (`eLpNorm`) for every
`p ∈ [0, ∞]`. -/
theorem EquimeasurableENorm.eLpNorm_eq
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [ContinuousENorm E₁]
    [TopologicalSpace E₂] [ContinuousENorm E₂] {f : α → E₁} {g : β → E₂}
    (h : EquimeasurableENorm f μ g ν)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm g p ν := by
  rw [← eLpNorm_eNorm f hf, ← eLpNorm_eNorm g hg]
  exact Equimeasurable.eLpNorm_eq h hf.eNorm hg.eNorm p

/-- Norm-equimeasurable almost-everywhere strongly measurable mappings into topological spaces
equipped with continuous extended norms satisfy `MemLp f p μ ↔ MemLp g p ν` for every
`p ∈ [0, ∞]`. -/
theorem EquimeasurableENorm.memLp_iff
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [ContinuousENorm E₁]
    [TopologicalSpace E₂] [ContinuousENorm E₂] {f : α → E₁} {g : β → E₂}
    (h : EquimeasurableENorm f μ g ν)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) {p : ℝ≥0∞} :
    MemLp f p μ ↔ MemLp g p ν := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [memLp_zero_iff, hf, hg, true_and]
    have h0 : μ (Function.support fun x ↦ ‖f x‖ₑ) = ν (Function.support fun y ↦ ‖g y‖ₑ) := by
      simpa only [Function.support, ← pos_iff_ne_zero] using h 0
    rw [h0]
  · rw [memLp_iff_eLpNorm_of_ne_zero hp, memLp_iff_eLpNorm_of_ne_zero hp, h.eLpNorm_eq hf hg p]

/-! ### The Hardy–Littlewood Rearrangement Inequality on Arbitrary Measure Spaces -/

/-- On `(0, ∞)`, the strict superlevel sets of `μ.decreasingRearrangement f` and
`μ.decreasingRearrangement g` are nested initial intervals `(0, μ {a < f})` and `(0, μ {b < g})`,
so the restricted Lebesgue measure of their intersection equals
`min (μ {x | a < f x}) (μ {x | b < g x})`. No measurability or finiteness hypothesis is required. -/
theorem volume_restrict_inter_setOf_lt_decreasingRearrangement
    (μ : Measure α) (f g : α → ℝ≥0∞) (a b : ℝ≥0∞) :
    volume.restrict (Ioi 0)
        ({s | a < μ.decreasingRearrangement f s} ∩ {s | b < μ.decreasingRearrangement g s}) =
      min (μ {x | a < f x}) (μ {x | b < g x}) := by
  have hsub {u v : α → ℝ≥0∞} {c d : ℝ≥0∞} (hle : μ {x | c < u x} ≤ μ {x | d < v x}) :
      {s | c < μ.decreasingRearrangement u s} ⊆ {s | d < μ.decreasingRearrangement v s} := by
    intro s hs
    rw [mem_ofPred_eq, Measure.lt_decreasingRearrangement_iff] at hs ⊢
    exact hs.trans_le hle
  rcases le_total (μ {x | a < f x}) (μ {x | b < g x}) with h | h
  · rw [inter_eq_left.2 (hsub h), μ.volume_restrict_setOf_lt_decreasingRearrangement,
      min_eq_left h]
  · rw [inter_eq_right.2 (hsub h), μ.volume_restrict_setOf_lt_decreasingRearrangement,
      min_eq_right h]

/-- **Hardy–Littlewood rearrangement inequality on arbitrary measure spaces.** For any measure `μ`
on `α` (without finiteness or σ-finiteness hypotheses) and any `μ`-almost everywhere measurable
functions `f, g : α → ℝ≥0∞`, the lower integral of their product is bounded above by the lower
integral over `(0, ∞)` of the product of their decreasing rearrangements. -/
theorem lintegral_mul_le_lintegral_decreasingRearrangement_mul
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤
      ∫⁻ s in Ioi 0, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s := by
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf hg,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter (volume.restrict (Ioi 0))
      (μ.measurable_decreasingRearrangement f).aemeasurable
      (μ.measurable_decreasingRearrangement g).aemeasurable]
  refine lintegral_mono fun s ↦ lintegral_mono fun t ↦ ?_
  rw [volume_restrict_inter_setOf_lt_decreasingRearrangement]
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

/-- **Hardy–Littlewood rearrangement inequality for extended norms.** For any measure `μ` on `α`
and any mappings `F : α → E₁` and `G : α → E₂` whose extended norms `x ↦ ‖F x‖ₑ` and `x ↦ ‖G x‖ₑ`
are `μ`-almost everywhere measurable,
`∫⁻ x, ‖F x‖ₑ * ‖G x‖ₑ ∂μ ≤ ∫⁻ s in Ioi 0, (‖F ·‖ₑ)* s * (‖G ·‖ₑ)* s`. -/
theorem lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul_of_aemeasurable
    {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {F : α → E₁} {G : α → E₂}
    (hf : AEMeasurable (‖F ·‖ₑ) μ) (hg : AEMeasurable (‖G ·‖ₑ) μ) :
    ∫⁻ x, ‖F x‖ₑ * ‖G x‖ₑ ∂μ ≤
      ∫⁻ s in Ioi 0,
        μ.decreasingRearrangement (‖F ·‖ₑ) s * μ.decreasingRearrangement (‖G ·‖ₑ) s :=
  lintegral_mul_le_lintegral_decreasingRearrangement_mul hf hg

/-- **Hardy–Littlewood rearrangement inequality for strongly measurable mappings.** For any measure
`μ` on `α` and any `μ`-almost everywhere strongly measurable mappings `F : α → E₁` and `G : α → E₂`
into topological spaces equipped with continuous extended norms,
`∫⁻ x, ‖F x‖ₑ * ‖G x‖ₑ ∂μ ≤ ∫⁻ s in Ioi 0, (‖F ·‖ₑ)* s * (‖G ·‖ₑ)* s`. -/
theorem lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [ContinuousENorm E₁]
    [TopologicalSpace E₂] [ContinuousENorm E₂]
    {F : α → E₁} {G : α → E₂} (hf : AEStronglyMeasurable F μ) (hg : AEStronglyMeasurable G μ) :
    ∫⁻ x, ‖F x‖ₑ * ‖G x‖ₑ ∂μ ≤
      ∫⁻ s in Ioi 0,
        μ.decreasingRearrangement (‖F ·‖ₑ) s * μ.decreasingRearrangement (‖G ·‖ₑ) s :=
  lintegral_mul_le_lintegral_decreasingRearrangement_mul hf.eNorm hg.eNorm

end Defs

/-! ### Tail Measure and Layer-Cake Moment Identity -/

section TailMeasure

variable {α : Type*} [MeasurableSpace α]

/-- The tail measure function `T[f](t) = μ {x | |f x| > t}` taking values in `ℝ≥0∞`. -/
@[expose] def tailMeasure (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ {x | t < |f x|}

/-- Definitional unfolding of `MeasureTheory.tailMeasure`. -/
lemma tailMeasure_def (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ f t = μ {x | t < |f x|} := rfl

@[simp]
lemma tailMeasure_zero (μ : Measure α) {t : ℝ} (ht : 0 ≤ t) :
    tailMeasure μ (0 : α → ℝ) t = 0 := by
  have hset : {x : α | t < |(0 : α → ℝ) x|} = ∅ := by
    ext x
    simp [not_lt.mpr ht]
  rw [tailMeasure_def, hset, measure_empty]

@[simp]
lemma tailMeasure_neg (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ (-f) t = tailMeasure μ f t := by
  simp [tailMeasure_def]

@[simp]
lemma tailMeasure_abs (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ (fun x ↦ |f x|) t = tailMeasure μ f t := by
  simp [tailMeasure_def]

lemma tailMeasure_antitone (μ : Measure α) (f : α → ℝ) :
    Antitone (tailMeasure μ f) := by
  intro s t hst
  exact measure_mono fun x hx ↦ lt_of_le_of_lt hst hx

lemma tailMeasure_le_univ (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ f t ≤ μ univ :=
  measure_mono (subset_univ _)

lemma tailMeasure_const_smul (μ : Measure α) {c : ℝ} (hc : c ≠ 0) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ (c • f) t = tailMeasure μ f (t / |c|) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  simp only [tailMeasure_def, Pi.smul_apply, smul_eq_mul, abs_mul]
  congr 1
  ext x
  simp only [mem_ofPred_eq, div_lt_iff₀ hc_pos, mul_comm]

lemma meas_le_ae_eq_tailMeasure (μ : Measure α) (f : α → ℝ) :
    (fun t : ℝ ↦ μ {x | t ≤ |f x|}) =ᵐ[volume.restrict (Ioi 0)] tailMeasure μ f :=
  meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) (fun x ↦ |f x|)

/-- Right-continuity of the tail measure function at every real threshold `t`. -/
theorem tendsto_tailMeasure_nhdsGT (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    Tendsto (tailMeasure μ f) (𝓝[>] t) (𝓝 (tailMeasure μ f t)) := by
  have h_seq : Tendsto (fun n : ℕ ↦ tailMeasure μ f (t + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (tailMeasure μ f t)) := by
    have hunion :
        (⋃ n : ℕ, {x : α | t + 1 / ((n : ℝ) + 1) < |f x|}) = {x | t < |f x|} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        refine ⟨n, ?_⟩
        linarith
    have hmono : Monotone (fun n : ℕ ↦ {x : α | t + 1 / ((n : ℝ) + 1) < |f x|}) := by
      intro m n hmn x hx
      simp only [mem_ofPred_eq] at hx ⊢
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith
    rw [tailMeasure_def, ← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨N, hN⟩ := ((tendsto_order.1 h_seq).1 a ha).exists
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hpos)] with s hs
    exact lt_of_lt_of_le hN (tailMeasure_antitone μ f hs.2.le)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_of_le_of_lt (tailMeasure_antitone μ f (le_of_lt hs)) ha

/-- Continuity from below as `t → 0⁺`: `T[f](t) → μ {x | |f x| > 0}`. -/
theorem tendsto_tailMeasure_zero_nhdsGT (μ : Measure α) (f : α → ℝ) :
    Tendsto (tailMeasure μ f) (𝓝[>] 0) (𝓝 (μ {x | 0 < |f x|})) := by
  simpa [tailMeasure_def] using tendsto_tailMeasure_nhdsGT μ f 0

/-- Chebyshev–Markov inequality in terms of `eLpNorm`:
`t ^ p * T[f](t) ≤ ‖f‖_p ^ p` for `t ∈ ℝ` and `p > 0`. -/
theorem mul_rpow_tailMeasure_le_eLpNorm_rpow (μ : Measure α) {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ENNReal.ofReal t ^ p * tailMeasure μ f t ≤ eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  calc
    ENNReal.ofReal t ^ p * tailMeasure μ f t
      ≤ ENNReal.ofReal t ^ (ENNReal.ofReal p).toReal *
          μ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
        rw [htoReal, tailMeasure_def]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact fun h ↦ ENNReal.ofReal_le_ofReal (le_of_lt h)
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ ^ (ENNReal.ofReal p).toReal :=
        mul_meas_ge_le_pow_eLpNorm' μ hp0 hptop (ENNReal.ofReal t)
    _ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by rw [htoReal]

/-- Layer-cake moment formula: for `AEMeasurable f μ` and `p > 0`,
`‖f‖_p ^ p = p * ∫⁻ t in Ioi 0, T[f](t) * t ^ (p - 1)`. -/
theorem eLpNorm_rpow_eq_lintegral_tailMeasure (μ : Measure α) {f : α → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, tailMeasure μ f t * ENNReal.ofReal (t ^ (p - 1)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable, htoReal,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = (fun x ↦ ENNReal.ofReal (|f x| ^ p)) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [heq]
  exact lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hf.norm hp

/-- Tail domination implies `Lᵖ` seminorm domination for every `p > 0`. -/
theorem eLpNorm_le_of_tailMeasure_le {β : Type*} [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g t) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm g (ENNReal.ofReal p) ν := by
  have h_rpow : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤ eLpNorm g (ENNReal.ofReal p) ν ^ p := by
    rw [eLpNorm_rpow_eq_lintegral_tailMeasure μ hf hp,
      eLpNorm_rpow_eq_lintegral_tailMeasure ν hg hp]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
    exact mul_le_mul_left (htail t ht) _
  have h1 := ENNReal.rpow_le_rpow h_rpow (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1

end TailMeasure

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- The indicator function `1_{0} : Fin 2 → ℝ≥0∞` on the two-point space `Fin 2`. -/
def finTwoIndicatorZero : Fin 2 → ℝ≥0∞ :=
  ({0} : Set (Fin 2)).indicator 1

/-- The indicator function `1_{1} : Fin 2 → ℝ≥0∞` on the two-point space `Fin 2`. -/
def finTwoIndicatorOne : Fin 2 → ℝ≥0∞ :=
  ({1} : Set (Fin 2)).indicator 1

/-- Definitional unfolding of `MeasureTheory.finTwoIndicatorZero`. -/
theorem finTwoIndicatorZero_def :
    finTwoIndicatorZero = ({0} : Set (Fin 2)).indicator 1 :=
  (rfl)

/-- Definitional unfolding of `MeasureTheory.finTwoIndicatorOne`. -/
theorem finTwoIndicatorOne_def :
    finTwoIndicatorOne = ({1} : Set (Fin 2)).indicator 1 :=
  (rfl)

/-- Evaluation of `finTwoIndicatorZero` at `0 : Fin 2`. -/
@[simp, grind =]
theorem finTwoIndicatorZero_apply_zero : finTwoIndicatorZero 0 = 1 := by
  simp [finTwoIndicatorZero]

/-- Evaluation of `finTwoIndicatorZero` at `1 : Fin 2`. -/
@[simp, grind =]
theorem finTwoIndicatorZero_apply_one : finTwoIndicatorZero 1 = 0 := by
  simp [finTwoIndicatorZero]

/-- Evaluation of `finTwoIndicatorOne` at `0 : Fin 2`. -/
@[simp, grind =]
theorem finTwoIndicatorOne_apply_zero : finTwoIndicatorOne 0 = 0 := by
  simp [finTwoIndicatorOne]

/-- Evaluation of `finTwoIndicatorOne` at `1 : Fin 2`. -/
@[simp, grind =]
theorem finTwoIndicatorOne_apply_one : finTwoIndicatorOne 1 = 1 := by
  simp [finTwoIndicatorOne]

/-- The singleton indicators `1_{0}` and `1_{1}` on `Fin 2` are distinct functions. -/
theorem finTwoIndicatorZero_ne_finTwoIndicatorOne :
    finTwoIndicatorZero ≠ finTwoIndicatorOne := by
  intro h
  have h0 : finTwoIndicatorZero 0 = finTwoIndicatorOne 0 := congr_fun h 0
  simp at h0

/-- The distinct singleton indicators `1_{0}` and `1_{1}` on `Fin 2` are equimeasurable with
respect to counting measure `Measure.count`. -/
theorem equimeasurable_finTwoIndicatorZero_finTwoIndicatorOne :
    Equimeasurable finTwoIndicatorZero Measure.count finTwoIndicatorOne Measure.count := by
  intro c
  by_cases hc : c < 1
  · have h0 : {x : Fin 2 | c < finTwoIndicatorZero x} = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [finTwoIndicatorZero, hx, hc]
    have h1 : {x : Fin 2 | c < finTwoIndicatorOne x} = {1} := by
      ext x
      by_cases hx : x = 1 <;> simp [finTwoIndicatorOne, hx, hc]
    rw [h0, h1, Measure.count_singleton, Measure.count_singleton]
  · have h0 : {x : Fin 2 | c < finTwoIndicatorZero x} = ∅ := by
      ext x
      by_cases hx : x = 0 <;> simp [finTwoIndicatorZero, hx, hc]
    have h1 : {x : Fin 2 | c < finTwoIndicatorOne x} = ∅ := by
      ext x
      by_cases hx : x = 1 <;> simp [finTwoIndicatorOne, hx, hc]
    rw [h0, h1]

/-- **Non-vacuity of `Equimeasurable`.** On the nontrivial space `Fin 2` equipped with counting
measure, there exist distinct functions `f ≠ g` that are equimeasurable. -/
theorem exists_ne_and_equimeasurable :
    ∃ f g : Fin 2 → ℝ≥0∞,
      f ≠ g ∧ Equimeasurable f Measure.count g Measure.count :=
  ⟨finTwoIndicatorZero, finTwoIndicatorOne,
    finTwoIndicatorZero_ne_finTwoIndicatorOne,
    equimeasurable_finTwoIndicatorZero_finTwoIndicatorOne⟩

/-- The constant functions `0` and `1` on `Fin 2` are not equimeasurable with respect to
counting measure. -/
theorem not_equimeasurable_zero_one_finTwo :
    ¬ Equimeasurable (0 : Fin 2 → ℝ≥0∞) Measure.count (1 : Fin 2 → ℝ≥0∞) Measure.count := by
  intro h
  have h0 := h 0
  simp at h0

/-- **Non-tautology of `Equimeasurable`.** On `Fin 2` equipped with counting measure, there exist
functions `f, g : Fin 2 → ℝ≥0∞` that are not equimeasurable. -/
theorem exists_not_equimeasurable :
    ∃ f g : Fin 2 → ℝ≥0∞, ¬ Equimeasurable f Measure.count g Measure.count :=
  ⟨0, 1, not_equimeasurable_zero_one_finTwo⟩

/-- The constant real-valued functions `0` and `1` on `Fin 2` are not norm-equimeasurable with
respect to counting measure. -/
theorem not_equimeasurableENorm_zero_one_finTwo :
    ¬ EquimeasurableENorm (0 : Fin 2 → ℝ) Measure.count (1 : Fin 2 → ℝ) Measure.count := by
  intro h
  have h0 := h 0
  simp at h0

/-- **Non-tautology of `EquimeasurableENorm`.** On `Fin 2` equipped with counting measure, there
exist real-valued functions `f, g : Fin 2 → ℝ` that are not norm-equimeasurable. -/
theorem exists_not_equimeasurableENorm :
    ∃ f g : Fin 2 → ℝ, ¬ EquimeasurableENorm f Measure.count g Measure.count :=
  ⟨0, 1, not_equimeasurableENorm_zero_one_finTwo⟩

/-- Under counting measure on `Fin 2`, the decreasing rearrangement of `1_{0}` is the indicator of
`(-∞, 1)`. -/
theorem decreasingRearrangement_finTwoIndicatorZero (s : ℝ) :
    (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s =
      if ENNReal.ofReal s < 1 then 1 else 0 := by
  simpa [finTwoIndicatorZero, Pi.one_def] using
    (Measure.count : Measure (Fin 2)).decreasingRearrangement_indicator {0} 1 s

/-- Under counting measure on `Fin 2`, the decreasing rearrangement of `1_{1}` is the indicator of
`(-∞, 1)`. -/
theorem decreasingRearrangement_finTwoIndicatorOne (s : ℝ) :
    (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorOne s =
      if ENNReal.ofReal s < 1 then 1 else 0 := by
  simpa [finTwoIndicatorOne, Pi.one_def] using
    (Measure.count : Measure (Fin 2)).decreasingRearrangement_indicator {1} 1 s

/-- Because `1_{0}` and `1_{1}` have disjoint supports on `Fin 2`, the integral of their product
against counting measure vanishes. -/
@[simp]
theorem lintegral_finTwoIndicatorZero_mul_finTwoIndicatorOne :
    (∫⁻ x : Fin 2, finTwoIndicatorZero x * finTwoIndicatorOne x ∂Measure.count) = 0 := by
  have hzero : ∀ x : Fin 2, finTwoIndicatorZero x * finTwoIndicatorOne x = 0 := by
    intro x
    fin_cases x <;> simp
  simp [hzero]

/-- The lower integral of the singleton indicator `1_{0}` against counting measure on `Fin 2`
equals `1`. -/
@[simp]
theorem lintegral_finTwoIndicatorZero :
    (∫⁻ x : Fin 2, finTwoIndicatorZero x ∂Measure.count) = 1 := by
  rw [finTwoIndicatorZero_def, lintegral_indicator_one (measurableSet_singleton 0),
    Measure.count_singleton]

/-- On `(0, ∞)`, the decreasing rearrangements of `1_{0}` and `1_{1}` both equal `1_{(0, 1)}`, so
the integral of their product equals `1`. -/
@[simp]
theorem lintegral_decreasingRearrangement_finTwoIndicatorZero_mul_finTwoIndicatorOne :
    (∫⁻ s in Ioi (0 : ℝ),
      (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s *
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorOne s) = 1 := by
  have h1 :
      (∫⁻ s in Ioi (0 : ℝ),
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s *
          (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorOne s) =
      ∫⁻ s in Ioi (0 : ℝ),
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [decreasingRearrangement_finTwoIndicatorZero, decreasingRearrangement_finTwoIndicatorOne]
    split_ifs <;> simp
  rw [h1, (Measure.count : Measure (Fin 2)).lintegral_decreasingRearrangement
    Measurable.of_discrete.aemeasurable, lintegral_finTwoIndicatorZero]

/-- **Strictness witness for the Hardy–Littlewood rearrangement inequality.** On `Fin 2` with
counting measure, the disjoint indicators `f = 1_{0}` and `g = 1_{1}` satisfy
`∫⁻ f * g ∂count = 0 < 1 = ∫⁻ s in Ioi 0, f* s * g* s`. -/
theorem exists_lintegral_mul_lt_lintegral_decreasingRearrangement_mul :
    ∃ f g : Fin 2 → ℝ≥0∞,
      (∫⁻ x : Fin 2, f x * g x ∂Measure.count) = 0 ∧
        (∫⁻ s in Ioi (0 : ℝ),
          (Measure.count : Measure (Fin 2)).decreasingRearrangement f s *
            (Measure.count : Measure (Fin 2)).decreasingRearrangement g s) = 1 ∧
        (∫⁻ x : Fin 2, f x * g x ∂Measure.count) <
          ∫⁻ s in Ioi (0 : ℝ),
            (Measure.count : Measure (Fin 2)).decreasingRearrangement f s *
              (Measure.count : Measure (Fin 2)).decreasingRearrangement g s := by
  refine ⟨finTwoIndicatorZero, finTwoIndicatorOne,
    lintegral_finTwoIndicatorZero_mul_finTwoIndicatorOne,
    lintegral_decreasingRearrangement_finTwoIndicatorZero_mul_finTwoIndicatorOne, ?_⟩
  rw [lintegral_finTwoIndicatorZero_mul_finTwoIndicatorOne,
    lintegral_decreasingRearrangement_finTwoIndicatorZero_mul_finTwoIndicatorOne]
  exact zero_lt_one

/-- **Co-monotone equality witness for the Hardy–Littlewood rearrangement inequality.** For
`f = g = 1_{0}` on `Fin 2` with counting measure, both `∫⁻ f * g ∂count` and
`∫⁻ s in Ioi 0, f* s * g* s` equal `1`. -/
theorem lintegral_finTwoIndicatorZero_mul_self_eq_lintegral_decreasingRearrangement :
    (∫⁻ x : Fin 2, finTwoIndicatorZero x * finTwoIndicatorZero x ∂Measure.count) =
      ∫⁻ s in Ioi (0 : ℝ),
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s *
          (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s := by
  have hmul : (fun x : Fin 2 ↦ finTwoIndicatorZero x * finTwoIndicatorZero x) =
      finTwoIndicatorZero := by
    ext x
    fin_cases x <;> simp
  have hmul_rearr :
      (fun s : ℝ ↦
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s *
          (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero s) =
        (Measure.count : Measure (Fin 2)).decreasingRearrangement finTwoIndicatorZero := by
    ext s
    rw [decreasingRearrangement_finTwoIndicatorZero]
    split_ifs <;> simp
  rw [hmul, hmul_rearr,
    (Measure.count : Measure (Fin 2)).lintegral_decreasingRearrangement
      Measurable.of_discrete.aemeasurable]

/-- There exists a nonzero function on `Fin 2` with positive integral attaining equality in the
Hardy–Littlewood rearrangement inequality. -/
theorem exists_pos_lintegral_mul_eq_lintegral_decreasingRearrangement_mul :
    ∃ f : Fin 2 → ℝ≥0∞,
      0 < (∫⁻ x : Fin 2, f x * f x ∂Measure.count) ∧
        (∫⁻ x : Fin 2, f x * f x ∂Measure.count) =
          ∫⁻ s in Ioi (0 : ℝ),
            (Measure.count : Measure (Fin 2)).decreasingRearrangement f s *
              (Measure.count : Measure (Fin 2)).decreasingRearrangement f s := by
  refine ⟨finTwoIndicatorZero, ?_,
    lintegral_finTwoIndicatorZero_mul_self_eq_lintegral_decreasingRearrangement⟩
  have hmul : (fun x : Fin 2 ↦ finTwoIndicatorZero x * finTwoIndicatorZero x) =
      finTwoIndicatorZero := by
    ext x
    fin_cases x <;> simp
  rw [hmul, lintegral_finTwoIndicatorZero]
  exact zero_lt_one

end Witnesses

end MeasureTheory
