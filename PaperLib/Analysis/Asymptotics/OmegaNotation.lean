module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Hardy–Littlewood Oscillation Notations and Vinogradov Big-Omega

This module defines the classical Hardy–Littlewood oscillation symbols $\Omega_+$, $\Omega_-$,
and $\Omega_\pm$ for real-valued functions, together with the Vinogradov lower-bound relations
$\gg$ (`IsBigOmega`) and $\ggg$ (`IsSuperLittleO`), along an arbitrary filter `l : Filter α`.

## Main definitions

- `Asymptotics.IsOmegaPlus`: `f =Ω+[l] g` means `∃ c > 0, ∃ᶠ x in l, c * ‖g x‖ < f x`.
- `Asymptotics.IsOmegaMinus`: `f =Ω-[l] g` means `∃ c > 0, ∃ᶠ x in l, f x < -(c * ‖g x‖)`.
- `Asymptotics.IsOmegaPlusMinus`: `f =Ω±[l] g` means `f =Ω+[l] g ∧ f =Ω-[l] g`.
- `Asymptotics.IsBigOmega`: `f ≫[l] g` means `g =O[l] f`.
- `Asymptotics.IsSuperLittleO`: `f ⋙[l] g` means `g =o[l] f`.

## Main results

- Definitional and equivalence APIs: `Asymptotics.isOmegaPlus_def`, `Asymptotics.isOmegaPlus_iff`,
  `Asymptotics.isOmegaMinus_def`, `Asymptotics.isOmegaMinus_iff`,
  `Asymptotics.isOmegaPlusMinus_def`, `Asymptotics.isOmegaPlusMinus_iff`,
  `Asymptotics.isBigOmega_def`, `Asymptotics.isBigOmega_iff`, `Asymptotics.isSuperLittleO_def`,
  and `Asymptotics.isSuperLittleO_iff`.
- Negation symmetries `Asymptotics.isOmegaMinus_iff_isOmegaPlus_neg`,
  `Asymptotics.isOmegaPlus_neg_iff`, `Asymptotics.isOmegaMinus_neg_iff`, and
  `Asymptotics.isOmegaPlusMinus_neg_iff`.
- Incompatibility with little-o: `Asymptotics.IsOmegaPlus.not_isLittleO`,
  `Asymptotics.IsOmegaMinus.not_isLittleO`, and `Asymptotics.IsOmegaPlusMinus.not_isLittleO`.
- Sign-change criteria: `Asymptotics.IsOmegaPlus.frequently_pos`,
  `Asymptotics.IsOmegaMinus.frequently_neg`, and
  `Asymptotics.IsOmegaPlusMinus.frequently_pos_and_neg`.
- Congruence, monotonicity, and big-O transitivity for `IsOmegaPlus`, `IsOmegaMinus`,
  `IsOmegaPlusMinus`, `IsBigOmega`, and `IsSuperLittleO`.
- Characterization of `IsTheta` via `IsBigO` and `IsBigOmega`:
  `Asymptotics.isTheta_iff_isBigO_and_isBigOmega`.
- Limit-superior and limit-inferior characterizations:
  `Asymptotics.isOmegaPlus_iff_limsup_pos`, `Asymptotics.isOmegaMinus_iff_liminf_neg`, and
  `Asymptotics.isOmegaPlusMinus_iff_limsup_pos_and_liminf_neg`.
- Concrete examples: `Asymptotics.sin_isOmegaPlusMinus_one`, `Asymptotics.id_isOmegaPlus_one`,
  and `Asymptotics.id_not_isOmegaMinus_one`.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter

namespace Asymptotics

section Defs

variable {α E F : Type*} [Norm E] [Norm F]

/-- Hardy–Littlewood positive oscillation: `IsOmegaPlus l f g` (notation `f =Ω+[l] g`) means that
there exists `c > 0` such that `f x > c * ‖g x‖` holds frequently along the filter `l`. -/
def IsOmegaPlus (l : Filter α) (f : α → ℝ) (g : α → E) : Prop :=
  ∃ c > 0, ∃ᶠ x in l, c * ‖g x‖ < f x

/-- Hardy–Littlewood negative oscillation: `IsOmegaMinus l f g` (notation `f =Ω-[l] g`) means that
there exists `c > 0` such that `f x < -(c * ‖g x‖)` holds frequently along the filter `l`. -/
def IsOmegaMinus (l : Filter α) (f : α → ℝ) (g : α → E) : Prop :=
  ∃ c > 0, ∃ᶠ x in l, f x < -(c * ‖g x‖)

/-- Hardy–Littlewood two-sided oscillation: `IsOmegaPlusMinus l f g` (notation `f =Ω±[l] g`) means
that both `f =Ω+[l] g` and `f =Ω-[l] g` hold along `l`. -/
def IsOmegaPlusMinus (l : Filter α) (f : α → ℝ) (g : α → E) : Prop :=
  IsOmegaPlus l f g ∧ IsOmegaMinus l f g

/-- Vinogradov lower-bound relation: `IsBigOmega l f g` (notation `f ≫[l] g`) means `g =O[l] f`. -/
def IsBigOmega (l : Filter α) (f : α → E) (g : α → F) : Prop :=
  IsBigO l g f

/-- Strict Vinogradov dominance: `IsSuperLittleO l f g` (notation `f ⋙[l] g`) means `g =o[l] f`. -/
def IsSuperLittleO (l : Filter α) (f : α → E) (g : α → F) : Prop :=
  IsLittleO l g f

/-- Scoped notation for Hardy–Littlewood positive oscillation. -/
scoped[Asymptotics] notation:100 f " =Ω+[" l "] " g:100 => IsOmegaPlus l f g

/-- Scoped notation for Hardy–Littlewood negative oscillation. -/
scoped[Asymptotics] notation:100 f " =Ω-[" l "] " g:100 => IsOmegaMinus l f g

/-- Scoped notation for Hardy–Littlewood two-sided oscillation. -/
scoped[Asymptotics] notation:100 f " =Ω±[" l "] " g:100 => IsOmegaPlusMinus l f g

/-- Scoped notation for Vinogradov big-Omega dominance (`g =O[l] f`). -/
scoped[Asymptotics] notation:100 f " ≫[" l "] " g:100 => IsBigOmega l f g

/-- Scoped notation for strict Vinogradov dominance (`g =o[l] f`). -/
scoped[Asymptotics] notation:100 f " ⋙[" l "] " g:100 => IsSuperLittleO l f g

/-- Definitional equality for `IsOmegaPlus`. -/
theorem isOmegaPlus_def (l : Filter α) (f : α → ℝ) (g : α → E) :
    IsOmegaPlus l f g = (∃ c > 0, ∃ᶠ x in l, c * ‖g x‖ < f x) := by rfl

/-- Characterization of `IsOmegaPlus` in terms of frequent lower bounds. -/
theorem isOmegaPlus_iff {l : Filter α} {f : α → ℝ} {g : α → E} :
    f =Ω+[l] g ↔ ∃ c > 0, ∃ᶠ x in l, c * ‖g x‖ < f x :=
  Iff.of_eq (isOmegaPlus_def l f g)

/-- Definitional equality for `IsOmegaMinus`. -/
theorem isOmegaMinus_def (l : Filter α) (f : α → ℝ) (g : α → E) :
    IsOmegaMinus l f g = (∃ c > 0, ∃ᶠ x in l, f x < -(c * ‖g x‖)) := by rfl

/-- Characterization of `IsOmegaMinus` in terms of frequent upper bounds. -/
theorem isOmegaMinus_iff {l : Filter α} {f : α → ℝ} {g : α → E} :
    f =Ω-[l] g ↔ ∃ c > 0, ∃ᶠ x in l, f x < -(c * ‖g x‖) :=
  Iff.of_eq (isOmegaMinus_def l f g)

/-- Definitional equality for `IsOmegaPlusMinus`. -/
theorem isOmegaPlusMinus_def (l : Filter α) (f : α → ℝ) (g : α → E) :
    IsOmegaPlusMinus l f g = (IsOmegaPlus l f g ∧ IsOmegaMinus l f g) := by rfl

/-- Characterization of `IsOmegaPlusMinus` as the conjunction of `IsOmegaPlus` and
`IsOmegaMinus`. -/
theorem isOmegaPlusMinus_iff {l : Filter α} {f : α → ℝ} {g : α → E} :
    f =Ω±[l] g ↔ f =Ω+[l] g ∧ f =Ω-[l] g :=
  Iff.of_eq (isOmegaPlusMinus_def l f g)

/-- Definitional equality for `IsBigOmega`. -/
theorem isBigOmega_def (l : Filter α) (f : α → E) (g : α → F) :
    IsBigOmega l f g = IsBigO l g f := by rfl

/-- Characterization of `IsBigOmega` in terms of `IsBigO`. -/
theorem isBigOmega_iff {l : Filter α} {f : α → E} {g : α → F} :
    f ≫[l] g ↔ g =O[l] f :=
  Iff.of_eq (isBigOmega_def l f g)

/-- Definitional equality for `IsSuperLittleO`. -/
theorem isSuperLittleO_def (l : Filter α) (f : α → E) (g : α → F) :
    IsSuperLittleO l f g = IsLittleO l g f := by rfl

/-- Characterization of `IsSuperLittleO` in terms of `IsLittleO`. -/
theorem isSuperLittleO_iff {l : Filter α} {f : α → E} {g : α → F} :
    f ⋙[l] g ↔ g =o[l] f :=
  Iff.of_eq (isSuperLittleO_def l f g)

/-- Project `IsOmegaPlusMinus` onto `IsOmegaPlus`. -/
theorem IsOmegaPlusMinus.isOmegaPlus {l : Filter α} {f : α → ℝ} {g : α → E}
    (h : f =Ω±[l] g) : f =Ω+[l] g := h.1

/-- Project `IsOmegaPlusMinus` onto `IsOmegaMinus`. -/
theorem IsOmegaPlusMinus.isOmegaMinus {l : Filter α} {f : α → ℝ} {g : α → E}
    (h : f =Ω±[l] g) : f =Ω-[l] g := h.2

/-- Convert `IsBigOmega` to `IsBigO` in the reverse direction. -/
theorem IsBigOmega.isBigO_symm {l : Filter α} {f : α → E} {g : α → F}
    (h : f ≫[l] g) : g =O[l] f := h

/-- Convert `IsBigO` to `IsBigOmega` in the reverse direction. -/
theorem IsBigO.isBigOmega {l : Filter α} {f : α → E} {g : α → F}
    (h : g =O[l] f) : f ≫[l] g := h

/-- Convert `IsSuperLittleO` to `IsLittleO` in the reverse direction. -/
theorem IsSuperLittleO.isLittleO_symm {l : Filter α} {f : α → E} {g : α → F}
    (h : f ⋙[l] g) : g =o[l] f := h

/-- Convert `IsLittleO` to `IsSuperLittleO` in the reverse direction. -/
theorem IsLittleO.isSuperLittleO {l : Filter α} {f : α → E} {g : α → F}
    (h : g =o[l] f) : f ⋙[l] g := h

end Defs

section BasicOmega

variable {α E F : Type*} [Norm E] [Norm F] {l l' : Filter α} {f f' : α → ℝ} {g g' : α → E}

/-- Along the bottom filter, `IsOmegaPlus` never holds. -/
@[simp]
theorem not_isOmegaPlus_bot (f : α → ℝ) (g : α → E) : ¬ (f =Ω+[⊥] g) := by
  rintro ⟨_, _, h⟩
  exact h Filter.eventually_bot

/-- Along the bottom filter, `IsOmegaMinus` never holds. -/
@[simp]
theorem not_isOmegaMinus_bot (f : α → ℝ) (g : α → E) : ¬ (f =Ω-[⊥] g) := by
  rintro ⟨_, _, h⟩
  exact h Filter.eventually_bot

/-- Along the bottom filter, `IsOmegaPlusMinus` never holds. -/
@[simp]
theorem not_isOmegaPlusMinus_bot (f : α → ℝ) (g : α → E) : ¬ (f =Ω±[⊥] g) :=
  fun h ↦ not_isOmegaPlus_bot f g h.1

/-- `f =Ω-[l] g` holds if and only if `(-f) =Ω+[l] g`. -/
theorem isOmegaMinus_iff_isOmegaPlus_neg : f =Ω-[l] g ↔ (-f) =Ω+[l] g := by
  simp only [isOmegaMinus_iff, isOmegaPlus_iff, Pi.neg_apply, lt_neg]

/-- `(-f) =Ω+[l] g` holds if and only if `f =Ω-[l] g`. -/
@[simp]
theorem isOmegaPlus_neg_iff : (-f) =Ω+[l] g ↔ f =Ω-[l] g :=
  isOmegaMinus_iff_isOmegaPlus_neg.symm

/-- `(-f) =Ω-[l] g` holds if and only if `f =Ω+[l] g`. -/
@[simp]
theorem isOmegaMinus_neg_iff : (-f) =Ω-[l] g ↔ f =Ω+[l] g := by
  rw [isOmegaMinus_iff_isOmegaPlus_neg, neg_neg]

/-- Two-sided oscillation is invariant under negation of the left argument. -/
@[simp]
theorem isOmegaPlusMinus_neg_iff : (-f) =Ω±[l] g ↔ f =Ω±[l] g := by
  simp only [isOmegaPlusMinus_iff, isOmegaPlus_neg_iff, isOmegaMinus_neg_iff, and_comm]

/-- Positive oscillation rules out `f =o[l] g`. -/
theorem IsOmegaPlus.not_isLittleO (h : f =Ω+[l] g) : ¬ (f =o[l] g) := by
  intro ho
  obtain ⟨c, hc, hfreq⟩ := h
  have hev : ∀ᶠ x in l, ‖f x‖ ≤ c * ‖g x‖ := isLittleO_iff.mp ho hc
  obtain ⟨x, hxlt, hxle⟩ := (hfreq.and_eventually hev).exists
  have hle : f x ≤ ‖f x‖ := le_abs_self (f x)
  linarith

/-- Negative oscillation rules out `f =o[l] g`. -/
theorem IsOmegaMinus.not_isLittleO (h : f =Ω-[l] g) : ¬ (f =o[l] g) := by
  intro ho
  exact (isOmegaMinus_iff_isOmegaPlus_neg.mp h).not_isLittleO ho.neg_left

/-- Two-sided oscillation rules out `f =o[l] g`. -/
theorem IsOmegaPlusMinus.not_isLittleO (h : f =Ω±[l] g) : ¬ (f =o[l] g) :=
  h.1.not_isLittleO

/-- Positive oscillation is preserved under eventual equality of the left function. -/
theorem IsOmegaPlus.congr_left (h : f =Ω+[l] g) (hfg : f =ᶠ[l] f') : f' =Ω+[l] g := by
  obtain ⟨c, hc, hfreq⟩ := h
  refine ⟨c, hc, (hfreq.and_eventually hfg).mono fun x ⟨hx, heq⟩ ↦ ?_⟩
  rwa [← heq]

/-- Positive oscillation is preserved under eventual equality of the right function. -/
theorem IsOmegaPlus.congr_right (h : f =Ω+[l] g) (hgg' : g =ᶠ[l] g') : f =Ω+[l] g' := by
  obtain ⟨c, hc, hfreq⟩ := h
  refine ⟨c, hc, (hfreq.and_eventually hgg').mono fun x ⟨hx, heq⟩ ↦ ?_⟩
  rwa [← heq]

/-- Negative oscillation is preserved under eventual equality of the left function. -/
theorem IsOmegaMinus.congr_left (h : f =Ω-[l] g) (hff' : f =ᶠ[l] f') : f' =Ω-[l] g := by
  rw [isOmegaMinus_iff_isOmegaPlus_neg] at h ⊢
  exact h.congr_left (hff'.mono fun x hx ↦ congrArg Neg.neg hx)

/-- Negative oscillation is preserved under eventual equality of the right function. -/
theorem IsOmegaMinus.congr_right (h : f =Ω-[l] g) (hgg' : g =ᶠ[l] g') : f =Ω-[l] g' := by
  rw [isOmegaMinus_iff_isOmegaPlus_neg] at h ⊢
  exact h.congr_right hgg'

/-- Two-sided oscillation is preserved under eventual equality of the left function. -/
theorem IsOmegaPlusMinus.congr_left (h : f =Ω±[l] g) (hff' : f =ᶠ[l] f') : f' =Ω±[l] g :=
  ⟨h.1.congr_left hff', h.2.congr_left hff'⟩

/-- Two-sided oscillation is preserved under eventual equality of the right function. -/
theorem IsOmegaPlusMinus.congr_right (h : f =Ω±[l] g) (hgg' : g =ᶠ[l] g') : f =Ω±[l] g' :=
  ⟨h.1.congr_right hgg', h.2.congr_right hgg'⟩

/-- Monotonicity of `IsOmegaPlus` in the left argument. -/
theorem IsOmegaPlus.mono_left (h : f =Ω+[l] g) (hle : f ≤ᶠ[l] f') : f' =Ω+[l] g := by
  obtain ⟨c, hc, hfreq⟩ := h
  exact ⟨c, hc, (hfreq.and_eventually hle).mono fun _ ⟨h1, h2⟩ ↦ lt_of_lt_of_le h1 h2⟩

/-- Antitonicity of `IsOmegaMinus` in the left argument. -/
theorem IsOmegaMinus.anti_left (h : f =Ω-[l] g) (hle : f' ≤ᶠ[l] f) : f' =Ω-[l] g := by
  obtain ⟨c, hc, hfreq⟩ := h
  exact ⟨c, hc, (hfreq.and_eventually hle).mono fun _ ⟨h1, h2⟩ ↦ lt_of_le_of_lt h2 h1⟩

/-- `IsOmegaPlus` is monotone with respect to enlarging the filter. -/
theorem IsOmegaPlus.mono_filter (hle : l ≤ l') (h : f =Ω+[l] g) : f =Ω+[l'] g := by
  obtain ⟨c, hc, hfreq⟩ := h
  exact ⟨c, hc, hfreq.filter_mono hle⟩

/-- `IsOmegaMinus` is monotone with respect to enlarging the filter. -/
theorem IsOmegaMinus.mono_filter (hle : l ≤ l') (h : f =Ω-[l] g) : f =Ω-[l'] g := by
  obtain ⟨c, hc, hfreq⟩ := h
  exact ⟨c, hc, hfreq.filter_mono hle⟩

/-- `IsOmegaPlusMinus` is monotone with respect to enlarging the filter. -/
theorem IsOmegaPlusMinus.mono_filter (hle : l ≤ l') (h : f =Ω±[l] g) : f =Ω±[l'] g :=
  ⟨h.1.mono_filter hle, h.2.mono_filter hle⟩

/-- Positive scaling of the left function preserves `IsOmegaPlus`. -/
theorem isOmegaPlus_const_mul_left_iff {a : ℝ} (ha : 0 < a) :
    (fun x ↦ a * f x) =Ω+[l] g ↔ f =Ω+[l] g := by
  constructor
  · rintro ⟨c, hc, hfreq⟩
    refine ⟨c / a, div_pos hc ha, hfreq.mono fun x hx ↦ ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ ha, mul_comm (f x) a]
    exact hx
  · rintro ⟨c, hc, hfreq⟩
    refine ⟨a * c, mul_pos ha hc, hfreq.mono fun x hx ↦ ?_⟩
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hx ha

/-- Positive scaling of the left function preserves `IsOmegaMinus`. -/
theorem isOmegaMinus_const_mul_left_iff {a : ℝ} (ha : 0 < a) :
    (fun x ↦ a * f x) =Ω-[l] g ↔ f =Ω-[l] g := by
  rw [isOmegaMinus_iff_isOmegaPlus_neg, isOmegaMinus_iff_isOmegaPlus_neg]
  have heq : (-(fun x ↦ a * f x)) = (fun x ↦ a * (-f) x) := by
    ext x
    simp [mul_neg]
  rw [heq, isOmegaPlus_const_mul_left_iff ha]

/-- Positive scaling of the left function preserves `IsOmegaPlusMinus`. -/
theorem isOmegaPlusMinus_const_mul_left_iff {a : ℝ} (ha : 0 < a) :
    (fun x ↦ a * f x) =Ω±[l] g ↔ f =Ω±[l] g := by
  simp only [isOmegaPlusMinus_iff, isOmegaPlus_const_mul_left_iff ha,
    isOmegaMinus_const_mul_left_iff ha]

end BasicOmega

section SeminormedOmega

variable {α E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
  {l : Filter α} {f : α → ℝ} {g : α → E} {h : α → F}

/-- Positive oscillation implies that `f` is frequently strictly positive. -/
theorem IsOmegaPlus.frequently_pos (hf : f =Ω+[l] g) : ∃ᶠ x in l, 0 < f x := by
  obtain ⟨c, hc, hfreq⟩ := hf
  exact hfreq.mono fun x hx ↦ lt_of_le_of_lt (mul_nonneg hc.le (norm_nonneg (g x))) hx

/-- Negative oscillation implies that `f` is frequently strictly negative. -/
theorem IsOmegaMinus.frequently_neg (hf : f =Ω-[l] g) : ∃ᶠ x in l, f x < 0 := by
  obtain ⟨c, hc, hfreq⟩ := hf
  exact hfreq.mono fun x hx ↦
    lt_of_lt_of_le hx (neg_nonpos.mpr (mul_nonneg hc.le (norm_nonneg (g x))))

/-- Two-sided oscillation implies infinitely many sign changes (both positive and negative values
occur frequently along `l`). -/
theorem IsOmegaPlusMinus.frequently_pos_and_neg (hf : f =Ω±[l] g) :
    (∃ᶠ x in l, 0 < f x) ∧ (∃ᶠ x in l, f x < 0) :=
  ⟨hf.1.frequently_pos, hf.2.frequently_neg⟩

/-- Transitivity of `IsOmegaPlus` with `IsBigO`: if `f =Ω+[l] h` and `g =O[l] h`, then
`f =Ω+[l] g`. -/
theorem IsOmegaPlus.of_isBigO (hf : f =Ω+[l] h) (hgh : g =O[l] h) : f =Ω+[l] g := by
  obtain ⟨c, hc, hfreq⟩ := hf
  obtain ⟨C, hC, hev⟩ := isBigO_iff'.mp hgh
  refine ⟨c / C, div_pos hc hC, (hfreq.and_eventually hev).mono fun x ⟨h1, h2⟩ ↦ ?_⟩
  have hmul : (c / C) * ‖g x‖ ≤ (c / C) * (C * ‖h x‖) :=
    mul_le_mul_of_nonneg_left h2 (div_nonneg hc.le hC.le)
  have hcancel : (c / C) * (C * ‖h x‖) = c * ‖h x‖ := by
    field_simp [hC.ne']
  exact lt_of_le_of_lt (hcancel ▸ hmul) h1

/-- Transitivity of `IsOmegaMinus` with `IsBigO`: if `f =Ω-[l] h` and `g =O[l] h`, then
`f =Ω-[l] g`. -/
theorem IsOmegaMinus.of_isBigO (hf : f =Ω-[l] h) (hgh : g =O[l] h) : f =Ω-[l] g :=
  isOmegaMinus_iff_isOmegaPlus_neg.mpr
    ((isOmegaMinus_iff_isOmegaPlus_neg.mp hf).of_isBigO hgh)

/-- Transitivity of `IsOmegaPlusMinus` with `IsBigO`: if `f =Ω±[l] h` and `g =O[l] h`, then
`f =Ω±[l] g`. -/
theorem IsOmegaPlusMinus.of_isBigO (hf : f =Ω±[l] h) (hgh : g =O[l] h) : f =Ω±[l] g :=
  ⟨hf.1.of_isBigO hgh, hf.2.of_isBigO hgh⟩

/-- Replacing `g` by `‖g ·‖` does not affect `IsOmegaPlus`. -/
@[simp]
theorem isOmegaPlus_norm_right_iff : (f =Ω+[l] fun x ↦ ‖g x‖) ↔ f =Ω+[l] g := by
  simp only [isOmegaPlus_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Replacing `g` by `‖g ·‖` does not affect `IsOmegaMinus`. -/
@[simp]
theorem isOmegaMinus_norm_right_iff : (f =Ω-[l] fun x ↦ ‖g x‖) ↔ f =Ω-[l] g := by
  simp only [isOmegaMinus_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Replacing `g` by `‖g ·‖` does not affect `IsOmegaPlusMinus`. -/
@[simp]
theorem isOmegaPlusMinus_norm_right_iff : (f =Ω±[l] fun x ↦ ‖g x‖) ↔ f =Ω±[l] g := by
  simp only [isOmegaPlusMinus_iff, isOmegaPlus_norm_right_iff, isOmegaMinus_norm_right_iff]

end SeminormedOmega

section Vinogradov

variable {α E F G : Type*} {l l' : Filter α}

/-- `IsBigOmega` is reflexive. -/
@[simp]
theorem isBigOmega_refl [Norm E] (l : Filter α) (f : α → E) : f ≫[l] f :=
  isBigO_refl f l

/-- `IsBigOmega` is transitive. -/
theorem IsBigOmega.trans [Norm E] [SeminormedAddGroup F] [Norm G]
    {f : α → E} {g : α → F} {h : α → G}
    (h₁ : f ≫[l] g) (h₂ : g ≫[l] h) : f ≫[l] h := by
  obtain ⟨c, hc, hb⟩ := isBigO_iff'.mp h₂.isBigO_symm
  obtain ⟨d, hd⟩ := isBigO_iff.mp h₁.isBigO_symm
  exact ((IsBigOWith.of_bound hb : IsBigOWith c l h g).trans
    (IsBigOWith.of_bound hd : IsBigOWith d l g f) hc.le).isBigO.isBigOmega

/-- `IsSuperLittleO` implies `IsBigOmega`. -/
theorem IsSuperLittleO.isBigOmega [Norm E] [Norm F] {f : α → E} {g : α → F}
    (h : f ⋙[l] g) : f ≫[l] g :=
  h.isLittleO_symm.isBigO.isBigOmega

/-- `IsSuperLittleO` is transitive. -/
theorem IsSuperLittleO.trans [Norm E] [Norm F] [Norm G] {f : α → E} {g : α → F} {h : α → G}
    (h₁ : f ⋙[l] g) (h₂ : g ⋙[l] h) : f ⋙[l] h :=
  (h₂.isLittleO_symm.trans h₁.isLittleO_symm).isSuperLittleO

/-- Transitivity of `IsBigOmega` and `IsSuperLittleO`. -/
theorem IsBigOmega.trans_isSuperLittleO [SeminormedAddGroup E] [Norm F] [Norm G]
    {f : α → E} {g : α → F} {h : α → G}
    (h₁ : f ≫[l] g) (h₂ : g ⋙[l] h) : f ⋙[l] h := by
  rw [isSuperLittleO_iff, isLittleO_iff]
  obtain ⟨C, hC, h₁'⟩ := isBigO_iff'.mp h₁.isBigO_symm
  intro c hc
  filter_upwards [isLittleO_iff.mp h₂.isLittleO_symm (div_pos hc hC), h₁'] with x hx₂ hx₁
  calc
    ‖h x‖ ≤ (c / C) * ‖g x‖ := hx₂
    _ ≤ (c / C) * (C * ‖f x‖) := mul_le_mul_of_nonneg_left hx₁ (div_nonneg hc.le hC.le)
    _ = c * ‖f x‖ := by field_simp [hC.ne']

/-- Transitivity of `IsSuperLittleO` and `IsBigOmega`. -/
theorem IsSuperLittleO.trans_isBigOmega [Norm E] [SeminormedAddGroup F] [Norm G]
    {f : α → E} {g : α → F} {h : α → G}
    (h₁ : f ⋙[l] g) (h₂ : g ≫[l] h) : f ⋙[l] h := by
  rw [isSuperLittleO_iff, isLittleO_iff]
  obtain ⟨C, hC, h₂'⟩ := isBigO_iff'.mp h₂.isBigO_symm
  intro c hc
  filter_upwards [h₂', isLittleO_iff.mp h₁.isLittleO_symm (div_pos hc hC)] with x hx₂ hx₁
  calc
    ‖h x‖ ≤ C * ‖g x‖ := hx₂
    _ ≤ C * ((c / C) * ‖f x‖) := mul_le_mul_of_nonneg_left hx₁ hC.le
    _ = c * ‖f x‖ := by field_simp [hC.ne']

/-- `IsBigOmega` is antitone in the filter. -/
theorem IsBigOmega.mono_filter [Norm E] [Norm F] {f : α → E} {g : α → F}
    (hle : l' ≤ l) (h : f ≫[l] g) : f ≫[l'] g :=
  (h.isBigO_symm.mono hle).isBigOmega

/-- `IsSuperLittleO` is antitone in the filter. -/
theorem IsSuperLittleO.mono_filter [Norm E] [Norm F] {f : α → E} {g : α → F}
    (hle : l' ≤ l) (h : f ⋙[l] g) : f ⋙[l'] g :=
  (h.isLittleO_symm.mono hle).isSuperLittleO

/-- Congruence on the left for `IsBigOmega`. -/
theorem IsBigOmega.congr_left [Norm E] [Norm F] {f f' : α → E} {g : α → F}
    (h : f ≫[l] g) (hff' : f =ᶠ[l] f') : f' ≫[l] g :=
  (h.isBigO_symm.congr' EventuallyEq.rfl hff').isBigOmega

/-- Congruence on the right for `IsBigOmega`. -/
theorem IsBigOmega.congr_right [Norm E] [Norm F] {f : α → E} {g g' : α → F}
    (h : f ≫[l] g) (hgg' : g =ᶠ[l] g') : f ≫[l] g' :=
  (h.isBigO_symm.congr' hgg' EventuallyEq.rfl).isBigOmega

/-- Congruence on the left for `IsSuperLittleO`. -/
theorem IsSuperLittleO.congr_left [Norm E] [Norm F] {f f' : α → E} {g : α → F}
    (h : f ⋙[l] g) (hff' : f =ᶠ[l] f') : f' ⋙[l] g :=
  (h.isLittleO_symm.congr' EventuallyEq.rfl hff').isSuperLittleO

/-- Congruence on the right for `IsSuperLittleO`. -/
theorem IsSuperLittleO.congr_right [Norm E] [Norm F] {f : α → E} {g g' : α → F}
    (h : f ⋙[l] g) (hgg' : g =ᶠ[l] g') : f ⋙[l] g' :=
  (h.isLittleO_symm.congr' hgg' EventuallyEq.rfl).isSuperLittleO

/-- Characterization of `f ≫[l] g` as an eventual lower bound `c * ‖g x‖ ≤ ‖f x‖` with `c > 0`. -/
theorem isBigOmega_iff_exists_pos [SeminormedAddGroup E] [Norm F] {f : α → E} {g : α → F} :
    f ≫[l] g ↔ ∃ c > 0, ∀ᶠ x in l, c * ‖g x‖ ≤ ‖f x‖ := by
  rw [isBigOmega_iff, isBigO_iff'']

/-- Characterization of `IsTheta` as the conjunction of `IsBigO` and `IsBigOmega`. -/
theorem isTheta_iff_isBigO_and_isBigOmega [Norm E] [Norm F] {f : α → E} {g : α → F} :
    f =Θ[l] g ↔ f =O[l] g ∧ f ≫[l] g := by
  rw [isBigOmega_iff]
  exact Iff.rfl

end Vinogradov

section LimsupLiminf

variable {α E : Type*} [NormedAddGroup E] {l : Filter α} {f : α → ℝ} {g : α → E}

/-- When `g` is eventually nonzero along `l`, `f =Ω+[l] g` holds if and only if the limit superior
of `f x / ‖g x‖` in `EReal` is strictly positive. -/
theorem isOmegaPlus_iff_limsup_pos (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =Ω+[l] g ↔ 0 < Filter.limsup (fun x ↦ ((f x / ‖g x‖ : ℝ) : EReal)) l := by
  constructor
  · rintro ⟨c, hc, hfreq⟩
    have hfreq' : ∃ᶠ x in l, (c : EReal) ≤ ((f x / ‖g x‖ : ℝ) : EReal) := by
      refine (hfreq.and_eventually hg).mono fun x ⟨h1, h2⟩ ↦ ?_
      have hpos : 0 < ‖g x‖ := norm_pos_iff.mpr h2
      exact_mod_cast ((lt_div_iff₀ hpos).mpr h1).le
    have hle : (c : EReal) ≤ Filter.limsup (fun x ↦ ((f x / ‖g x‖ : ℝ) : EReal)) l :=
      Filter.le_limsup_of_frequently_le hfreq'
    exact lt_of_lt_of_le (by exact_mod_cast hc) hle
  · intro hpos
    obtain ⟨c, hc0, hclt⟩ := EReal.exists_between_coe_real hpos
    have hc : 0 < c := by exact_mod_cast hc0
    have hfreq := Filter.frequently_lt_of_lt_limsup (f := l) (by isBoundedDefault) hclt
    refine ⟨c, hc, (hfreq.and_eventually hg).mono fun x ⟨h1, h2⟩ ↦ ?_⟩
    have hpos_g : 0 < ‖g x‖ := norm_pos_iff.mpr h2
    have h1' : c < f x / ‖g x‖ := by exact_mod_cast h1
    exact (lt_div_iff₀ hpos_g).mp h1'

/-- When `g` is eventually nonzero along `l`, `f =Ω-[l] g` holds if and only if the limit inferior
of `f x / ‖g x‖` in `EReal` is strictly negative. -/
theorem isOmegaMinus_iff_liminf_neg (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =Ω-[l] g ↔ Filter.liminf (fun x ↦ ((f x / ‖g x‖ : ℝ) : EReal)) l < 0 := by
  rw [isOmegaMinus_iff_isOmegaPlus_neg, isOmegaPlus_iff_limsup_pos hg]
  have heq : (fun x ↦ (((-f) x / ‖g x‖ : ℝ) : EReal)) =
      -(fun x ↦ ((f x / ‖g x‖ : ℝ) : EReal)) := by
    ext x
    simp [neg_div, EReal.coe_neg]
  rw [heq, EReal.limsup_neg, EReal.neg_pos]

/-- When `g` is eventually nonzero along `l`, `f =Ω±[l] g` holds if and only if the limit superior
of `f x / ‖g x‖` is strictly positive and its limit inferior is strictly negative. -/
theorem isOmegaPlusMinus_iff_limsup_pos_and_liminf_neg (hg : ∀ᶠ x in l, g x ≠ 0) :
    f =Ω±[l] g ↔
      0 < Filter.limsup (fun x ↦ ((f x / ‖g x‖ : ℝ) : EReal)) l ∧
        Filter.liminf (fun x ↦ ((f x / ‖g x‖ : ℝ) : EReal)) l < 0 := by
  rw [isOmegaPlusMinus_iff, isOmegaPlus_iff_limsup_pos hg, isOmegaMinus_iff_liminf_neg hg]

end LimsupLiminf

section Examples

/-- The sine function satisfies `Real.sin =Ω±[atTop] 1`. -/
theorem sin_isOmegaPlusMinus_one : Real.sin =Ω±[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  constructor
  · refine ⟨1 / 2, by norm_num, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (2 * Real.pi))
    refine ⟨Real.pi / 2 + 2 * Real.pi * (n : ℝ), ?_, ?_⟩
    · have hpi : 0 < 2 * Real.pi := by positivity
      have h1 : M < 2 * Real.pi * (n : ℝ) := by
        rwa [div_lt_iff₀ hpi, mul_comm] at hn
      linarith [Real.pi_pos]
    · have hsin : Real.sin (Real.pi / 2 + 2 * Real.pi * (n : ℝ)) = 1 := by
        rw [show Real.pi / 2 + 2 * Real.pi * (n : ℝ) =
            Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      rw [hsin]
      norm_num
  · refine ⟨1 / 2, by norm_num, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + Real.pi / 2) / (2 * Real.pi))
    refine ⟨-(Real.pi / 2) + 2 * Real.pi * (n : ℝ), ?_, ?_⟩
    · have hpi : 0 < 2 * Real.pi := by positivity
      have h1 : M + Real.pi / 2 < 2 * Real.pi * (n : ℝ) := by
        rwa [div_lt_iff₀ hpi, mul_comm] at hn
      linarith
    · have hsin : Real.sin (-(Real.pi / 2) + 2 * Real.pi * (n : ℝ)) = -1 := by
        rw [show -(Real.pi / 2) + 2 * Real.pi * (n : ℝ) =
            -(Real.pi / 2) + (n : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      rw [hsin]
      norm_num

/-- The identity function on `ℝ` satisfies `id =Ω+[atTop] 1`. -/
theorem id_isOmegaPlus_one : (id : ℝ → ℝ) =Ω+[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨1, zero_lt_one, Filter.frequently_atTop.mpr fun M ↦ ⟨max M 2, le_max_left M 2, ?_⟩⟩
  simp only [norm_one, mul_one, id_eq]
  linarith [le_max_right M 2]

/-- The identity function on `ℝ` does not satisfy `id =Ω-[atTop] 1`. -/
theorem id_not_isOmegaMinus_one : ¬ ((id : ℝ → ℝ) =Ω-[atTop] (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro h
  have hfreq : ∃ᶠ x : ℝ in atTop, x < 0 := h.frequently_neg
  have hev : ∀ᶠ x : ℝ in atTop, (0 : ℝ) ≤ x := Filter.eventually_ge_atTop 0
  obtain ⟨x, hxlt, hxge⟩ := (hfreq.and_eventually hev).exists
  linarith

end Examples

end Asymptotics
