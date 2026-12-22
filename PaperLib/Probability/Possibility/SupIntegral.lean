module

public import PaperLib.Probability.Possibility.Distribution
public import Mathlib.Algebra.Notation.Indicator
import Mathlib.Basic.ENNReal.Inv

/-!
# Shilkret–Maslov Supremum Integration

This module develops maxitive supremum integration for extended-nonnegative-real (`ℝ≥0∞`) and
bounded nonnegative real (`ℝ`) possibility profiles:

1. **Extended supremum integral** (`ProbabilityTheory.supIntegral`): zero/unit evaluation,
   monotonicity, scalar homogeneity, binary `max`-linearity, complete `iSup`-linearity, and
   indicator evaluation recovering `ProbabilityTheory.possSet`.
2. **Real supremum integral** (`ProbabilityTheory.supIntegralReal`): nonnegativity, `ENNReal.ofReal`
   bridge (`ProbabilityTheory.ennreal_ofReal_supIntegralReal`), monotonicity, nonnegative scalar
   homogeneity, binary `max`-linearity, complete `iSup`-linearity over uniformly bounded-above
   families, and indicator evaluation recovering `ProbabilityTheory.possSetReal`.

## Main declarations

* `ProbabilityTheory.supIntegral`, `ProbabilityTheory.supIntegral_const_mul`,
  `ProbabilityTheory.supIntegral_max`, `ProbabilityTheory.supIntegral_iSup`,
  `ProbabilityTheory.supIntegral_indicator_one`: extended-nonnegative-real Shilkret–Maslov supremum
  integral and complete max-linearity.
* `ProbabilityTheory.supIntegralReal`, `ProbabilityTheory.ennreal_ofReal_supIntegralReal`,
  `ProbabilityTheory.supIntegralReal_mono`, `ProbabilityTheory.supIntegralReal_const_mul`,
  `ProbabilityTheory.supIntegralReal_max`, `ProbabilityTheory.supIntegralReal_iSup`,
  `ProbabilityTheory.supIntegralReal_indicator_one`: real-valued Shilkret–Maslov supremum integral
  and complete max-linearity.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma eq_of_ofReal_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ENNReal.ofReal u = ENNReal.ofReal v) : u = v := by
  simpa [ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv] using congrArg ENNReal.toReal h

section SupIntegral
variable {X : Type*}

/-- The **Shilkret–Maslov supremum integral** `sup_{x : X} f(x) * L(x)` in `ℝ≥0∞`. -/
noncomputable def supIntegral (L f : X → ℝ≥0∞) : ℝ≥0∞ :=
  sSup (Set.range fun x ↦ f x * L x)

/-- Definitional unfolding of `supIntegral L f`. -/
theorem supIntegral_def (L f : X → ℝ≥0∞) :
    supIntegral L f = sSup (Set.range fun x ↦ f x * L x) := rfl

/-- Pointwise lower bound `f x * L x ≤ supIntegral L f`. -/
theorem le_supIntegral (L f : X → ℝ≥0∞) (x : X) : f x * L x ≤ supIntegral L f :=
  le_sSup (Set.mem_range_self x)

/-- Upper-bound characterization `supIntegral L f ≤ c ↔ ∀ x, f x * L x ≤ c`. -/
@[simp] theorem supIntegral_le_iff {L f : X → ℝ≥0∞} {c : ℝ≥0∞} :
    supIntegral L f ≤ c ↔ ∀ x, f x * L x ≤ c := by
  rw [supIntegral_def, sSup_le_iff, Set.forall_mem_range]

/-- Supremum integral of the zero integrand vanishes. -/
@[simp, grind =] theorem supIntegral_zero (L : X → ℝ≥0∞) : supIntegral L 0 = 0 :=
  le_antisymm (supIntegral_le_iff.mpr fun x ↦ by simp) zero_le

/-- Supremum integral of the unit integrand `1` equals `possSet L Set.univ`. -/
theorem supIntegral_one (L : X → ℝ≥0∞) : supIntegral L 1 = possSet L Set.univ := by
  rw [supIntegral_def, possSet_univ]; congr 1; ext y; simp

/-- Monotonicity of `supIntegral L` in the integrand. -/
theorem supIntegral_mono (L : X → ℝ≥0∞) {f g : X → ℝ≥0∞} (h : f ≤ g) :
    supIntegral L f ≤ supIntegral L g :=
  supIntegral_le_iff.mpr fun x ↦
    (mul_le_mul_of_nonneg_right (h x) zero_le).trans (le_supIntegral L g x)

/-- Scalar homogeneity `supIntegral L (fun x ↦ c * f x) = c * supIntegral L f` in `ℝ≥0∞`. -/
theorem supIntegral_const_mul (L : X → ℝ≥0∞) (c : ℝ≥0∞) (f : X → ℝ≥0∞) :
    supIntegral L (fun x ↦ c * f x) = c * supIntegral L f := by
  rw [supIntegral_def, supIntegral_def, sSup_range, sSup_range, ENNReal.mul_iSup]
  congr 1 with x; exact mul_assoc c (f x) (L x)

/-- Binary max-linearity of `supIntegral L`. -/
theorem supIntegral_max (L f g : X → ℝ≥0∞) :
    supIntegral L (fun x ↦ max (f x) (g x)) = max (supIntegral L f) (supIntegral L g) := by
  apply le_antisymm
  · refine supIntegral_le_iff.mpr fun x ↦ ?_
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h]; exact (le_supIntegral L g x).trans (le_max_right _ _)
    · rw [max_eq_left h]; exact (le_supIntegral L f x).trans (le_max_left _ _)
  · exact max_le (supIntegral_mono L fun x ↦ le_max_left _ _)
      (supIntegral_mono L fun x ↦ le_max_right _ _)

/-- Complete `iSup`-linearity of `supIntegral L` over arbitrary index types. -/
theorem supIntegral_iSup {ι : Type*} (L : X → ℝ≥0∞) (f : ι → X → ℝ≥0∞) :
    supIntegral L (fun x ↦ ⨆ i, f i x) = ⨆ i, supIntegral L (f i) := by
  apply le_antisymm
  · refine supIntegral_le_iff.mpr fun x ↦ ?_
    rw [ENNReal.iSup_mul]
    exact iSup_le fun i ↦ (le_supIntegral L (f i) x).trans (le_iSup (fun j ↦ supIntegral L (f j)) i)
  · exact iSup_le fun i ↦ supIntegral_mono L fun x ↦ le_iSup (fun j ↦ f j x) i

/-- Evaluating `supIntegral L` on an indicator `A.indicator 1` recovers `possSet L A`. -/
@[simp, grind =] theorem supIntegral_indicator_one (L : X → ℝ≥0∞) (A : Set X) :
    supIntegral L (A.indicator 1) = possSet L A := by
  apply le_antisymm
  · refine supIntegral_le_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ A
    · simpa [hx] using le_possSet L hx
    · simp [hx]
  · exact possSet_le_iff.mpr fun x hx ↦ by simpa [hx] using le_supIntegral L (A.indicator 1) x

/-- Real-valued Shilkret–Maslov supremum integral `sSup (Set.range fun x ↦ f x * L x)`. -/
noncomputable def supIntegralReal (L f : X → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ f x * L x)

/-- Definitional unfolding of `supIntegralReal L f`. -/
theorem supIntegralReal_def (L f : X → ℝ) :
    supIntegralReal L f = sSup (Set.range fun x ↦ f x * L x) := rfl

private lemma bddAbove_range_mul_of_nonneg {L f : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L)) (hfb : BddAbove (Set.range f)) :
    BddAbove (Set.range fun x ↦ f x * L x) := by
  obtain ⟨ML, hML⟩ := hLb; obtain ⟨Mf, hMf⟩ := hfb
  refine ⟨max Mf 0 * max ML 0, ?_⟩
  rintro y ⟨x, rfl⟩
  exact mul_le_mul ((hMf ⟨x, rfl⟩).trans (le_max_left Mf 0))
    ((hML ⟨x, rfl⟩).trans (le_max_left ML 0)) (hL0 x) (le_max_right Mf 0)

/-- Nonnegativity of `supIntegralReal L f` for bounded-above nonnegative `L` and `f`. -/
theorem supIntegralReal_nonneg {L f : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ x, 0 ≤ f x) (hfb : BddAbove (Set.range f)) :
    0 ≤ supIntegralReal L f := by
  rw [supIntegralReal_def, ← possSetReal_univ]
  exact possSetReal_nonneg (fun x ↦ mul_nonneg (hf0 x) (hL0 x))
    (bddAbove_range_mul_of_nonneg hL0 hLb hfb) Set.univ

/-- `supIntegralReal L 0 = 0` for any `L : X → ℝ`. -/
@[simp, grind =] theorem supIntegralReal_zero (L : X → ℝ) : supIntegralReal L 0 = 0 := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · simp [supIntegralReal_def, Set.range_eq_empty]
  · simp [supIntegralReal_def]

/-- `supIntegralReal L 1 = possSetReal L Set.univ` for any `L : X → ℝ`. -/
theorem supIntegralReal_one (L : X → ℝ) : supIntegralReal L 1 = possSetReal L Set.univ := by
  rw [supIntegralReal_def, possSetReal_univ]; congr 1; ext y; simp

/-- Bridge between `supIntegralReal` and `supIntegral` under `ENNReal.ofReal` for bounded
nonnegative `L, f : X → ℝ`. -/
theorem ennreal_ofReal_supIntegralReal {L f : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ x, 0 ≤ f x) (hfb : BddAbove (Set.range f)) :
    ENNReal.ofReal (supIntegralReal L f) =
      supIntegral (fun x ↦ ENNReal.ofReal (L x)) (fun x ↦ ENNReal.ofReal (f x)) := by
  have hfun : (fun x ↦ ENNReal.ofReal (f x * L x)) =
      fun x ↦ ENNReal.ofReal (f x) * ENNReal.ofReal (L x) :=
    funext fun x ↦ ENNReal.ofReal_mul (hf0 x)
  rw [supIntegralReal_def, ← possSetReal_univ,
    ennreal_ofReal_possSetReal (bddAbove_range_mul_of_nonneg hL0 hLb hfb),
    possSet_univ, supIntegral_def, hfun]

/-- Monotonicity of `supIntegralReal L` for bounded nonnegative profiles and integrands. -/
theorem supIntegralReal_mono {L f g : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ x, 0 ≤ f x) (hfb : BddAbove (Set.range f))
    (hg0 : ∀ x, 0 ≤ g x) (hgb : BddAbove (Set.range g)) (hfg : f ≤ g) :
    supIntegralReal L f ≤ supIntegralReal L g := by
  have hle : ENNReal.ofReal (supIntegralReal L f) ≤ ENNReal.ofReal (supIntegralReal L g) := by
    rw [ennreal_ofReal_supIntegralReal hL0 hLb hf0 hfb,
      ennreal_ofReal_supIntegralReal hL0 hLb hg0 hgb]
    exact supIntegral_mono _ fun x ↦ ENNReal.ofReal_le_ofReal (hfg x)
  simpa [ENNReal.toReal_ofReal (supIntegralReal_nonneg hL0 hLb hf0 hfb),
    ENNReal.toReal_ofReal (supIntegralReal_nonneg hL0 hLb hg0 hgb)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Nonnegative scalar homogeneity of `supIntegralReal`. -/
theorem supIntegralReal_const_mul {L f : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ x, 0 ≤ f x) (hfb : BddAbove (Set.range f)) {c : ℝ} (hc : 0 ≤ c) :
    supIntegralReal L (fun x ↦ c * f x) = c * supIntegralReal L f := by
  have hcf0 : ∀ x, 0 ≤ c * f x := fun x ↦ mul_nonneg hc (hf0 x)
  have hcfb : BddAbove (Set.range fun x ↦ c * f x) := by
    obtain ⟨Mf, hMf⟩ := hfb
    refine ⟨c * max Mf (0 : ℝ), ?_⟩
    rintro y ⟨x, rfl⟩
    exact mul_le_mul_of_nonneg_left ((hMf ⟨x, rfl⟩).trans (le_max_left Mf (0 : ℝ))) hc
  apply eq_of_ofReal_eq (supIntegralReal_nonneg hL0 hLb hcf0 hcfb)
    (mul_nonneg hc (supIntegralReal_nonneg hL0 hLb hf0 hfb))
  rw [ennreal_ofReal_supIntegralReal hL0 hLb hcf0 hcfb, ENNReal.ofReal_mul hc,
    ennreal_ofReal_supIntegralReal hL0 hLb hf0 hfb, ← supIntegral_const_mul]
  congr 1; ext x; exact ENNReal.ofReal_mul hc

/-- Binary max-linearity of `supIntegralReal` for bounded nonnegative profiles and integrands. -/
theorem supIntegralReal_max {L f g : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ x, 0 ≤ f x) (hfb : BddAbove (Set.range f))
    (hg0 : ∀ x, 0 ≤ g x) (hgb : BddAbove (Set.range g)) :
    supIntegralReal L (fun x ↦ max (f x) (g x)) =
      max (supIntegralReal L f) (supIntegralReal L g) := by
  have hfg0 : ∀ x, 0 ≤ max (f x) (g x) := fun x ↦ le_max_of_le_left (hf0 x)
  have hfgb : BddAbove (Set.range fun x ↦ max (f x) (g x)) := by
    obtain ⟨Mf, hMf⟩ := hfb; obtain ⟨Mg, hMg⟩ := hgb
    exact ⟨max Mf Mg, by rintro _ ⟨x, rfl⟩; exact max_le_max (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩)⟩
  apply eq_of_ofReal_eq (supIntegralReal_nonneg hL0 hLb hfg0 hfgb)
    (le_max_of_le_left (supIntegralReal_nonneg hL0 hLb hf0 hfb))
  have hmax_ofReal : ∀ a b : ℝ, ENNReal.ofReal (max a b) =
      max (ENNReal.ofReal a) (ENNReal.ofReal b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
    · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
  rw [ennreal_ofReal_supIntegralReal hL0 hLb hfg0 hfgb, hmax_ofReal,
    ennreal_ofReal_supIntegralReal hL0 hLb hf0 hfb,
    ennreal_ofReal_supIntegralReal hL0 hLb hg0 hgb, ← supIntegral_max]
  congr 1; ext x; exact hmax_ofReal (f x) (g x)

/-- Complete `iSup`-linearity of `supIntegralReal` over nonempty uniformly bounded-above
nonnegative integrand families. -/
theorem supIntegralReal_iSup {ι : Type*} [Nonempty ι] {L : X → ℝ} {f : ι → X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hf0 : ∀ i x, 0 ≤ f i x) (hfb : BddAbove (Set.range fun p : ι × X ↦ f p.1 p.2)) :
    supIntegralReal L (fun x ↦ ⨆ i, f i x) = ⨆ i, supIntegralReal L (f i) := by
  obtain ⟨Mf, hMf⟩ := hfb
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hfb_i : ∀ i, BddAbove (Set.range (f i)) := fun i ↦
    ⟨Mf, by rintro _ ⟨x, rfl⟩; exact hMf ⟨(i, x), rfl⟩⟩
  have hfb_x : ∀ x, BddAbove (Set.range fun i ↦ f i x) := fun x ↦
    ⟨Mf, by rintro _ ⟨i, rfl⟩; exact hMf ⟨(i, x), rfl⟩⟩
  have hsup0 : ∀ x, 0 ≤ ⨆ i, f i x := fun x ↦ (hf0 i₀ x).trans (le_ciSup (hfb_x x) i₀)
  have hsupb : BddAbove (Set.range fun x ↦ ⨆ i, f i x) :=
    ⟨max Mf 0, by
      rintro _ ⟨x, rfl⟩
      exact ciSup_le fun i ↦ (hMf ⟨(i, x), rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨ML, hML⟩ := hLb
  have hLb' : BddAbove (Set.range L) := ⟨ML, hML⟩
  have hfam : BddAbove (Set.range fun i ↦ supIntegralReal L (f i)) := by
    refine ⟨max Mf 0 * max ML 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [supIntegralReal_def, ← possSetReal_univ]
    exact (possSetReal_le_iff (bddAbove_range_mul_of_nonneg hL0 hLb' (hfb_i i))
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))).mpr fun x _ ↦
      mul_le_mul ((hMf ⟨(i, x), rfl⟩).trans (le_max_left _ _))
        ((hML ⟨x, rfl⟩).trans (le_max_left _ _)) (hL0 x) (le_max_right _ _)
  have hrhs0 : 0 ≤ ⨆ i, supIntegralReal L (f i) :=
    (supIntegralReal_nonneg hL0 hLb' (hf0 i₀) (hfb_i i₀)).trans (le_ciSup hfam i₀)
  apply eq_of_ofReal_eq (supIntegralReal_nonneg hL0 hLb' hsup0 hsupb) hrhs0
  have h_ofReal_iSup : ∀ (g : ι → ℝ), BddAbove (Set.range g) →
      ENNReal.ofReal (⨆ i, g i) = ⨆ i, ENNReal.ofReal (g i) := fun g hgb ↦ by
    rw [iSup, ← possSetReal_univ, ennreal_ofReal_possSetReal hgb, possSet_univ, iSup]
  rw [ennreal_ofReal_supIntegralReal hL0 hLb' hsup0 hsupb,
    h_ofReal_iSup (fun i ↦ supIntegralReal L (f i)) hfam]
  simp_rw [ennreal_ofReal_supIntegralReal hL0 hLb' (hf0 _) (hfb_i _), ← supIntegral_iSup]
  congr 1; ext x; exact h_ofReal_iSup (fun i ↦ f i x) (hfb_x x)

private lemma indicator_one_nonneg {α : Type*} (A : Set α) (x : α) :
    0 ≤ (A.indicator (1 : α → ℝ)) x := by by_cases hx : x ∈ A <;> simp [hx]

private lemma bddAbove_range_indicator_one {α : Type*} (A : Set α) :
    BddAbove (Set.range (A.indicator (1 : α → ℝ))) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ A <;> simp [hx]⟩

private lemma ofReal_indicator_one {α : Type*} (A : Set α) :
    (fun x ↦ ENNReal.ofReal (A.indicator (1 : α → ℝ) x)) = A.indicator 1 := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]

/-- Evaluating `supIntegralReal L` on `A.indicator 1` recovers `possSetReal L A`. -/
theorem supIntegralReal_indicator_one {L : X → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L)) (A : Set X) :
    supIntegralReal L (A.indicator 1) = possSetReal L A := by
  apply eq_of_ofReal_eq
    (supIntegralReal_nonneg hL0 hLb (indicator_one_nonneg A) (bddAbove_range_indicator_one A))
    (possSetReal_nonneg hL0 hLb A)
  rw [ennreal_ofReal_supIntegralReal hL0 hLb (indicator_one_nonneg A)
    (bddAbove_range_indicator_one A), ofReal_indicator_one, supIntegral_indicator_one,
    ennreal_ofReal_possSetReal hLb]

end SupIntegral

end ProbabilityTheory
