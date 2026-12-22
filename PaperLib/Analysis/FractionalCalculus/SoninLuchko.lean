module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Sonin–Luchko General Fractional Calculus on Finite Intervals

Develops Luchko's general fractional calculus with Sonin kernel pairs on finite intervals $[a, b]$
for vector-valued functions in a real normed (or Banach) space $E$ (Sonin 1884; Luchko 2021;
Al-Refai and Luchko 2023):

1. Luchko weighted spaces $C_{-1}(a, b]$, $C_{-1}[a, b)$, $C_{-1}(0, \infty)$, $C^1_{-1}(a, b]$,
   and $C^1_{-1}[a, b)$, together with bridges to `MeasureTheory.MemWeightedContinuousOn`,
   time-reversal equivalences, integrability, and the fundamental theorem of calculus on
   $C^1_{-1}$.
2. Laplace convolution $(M_1 * M_2)(t) = \int_0^t M_1(t - \tau) M_2(\tau)\,\mathrm{d}\tau$,
   commutativity, closure of $C_{-1}(0, L]$ under convolution, Sonin and Luchko kernel pairs
   (`IsSoninPairOn`, `IsLuchkoPairOn`, `IsLuchkoPair`), the canonical Riemann–Liouville power-law
   Sonin kernel pair `soninPowerKernel`, and scaled swap symmetry.
3. Left- and right-sided general fractional integrals (`leftGFI`, `rightGFI`), Riemann–Liouville
   general fractional derivatives (`leftGFDRL`, `rightGFDRL`), and Caputo general fractional
   derivatives (`leftGFDCaputo`, `rightGFDCaputo`), with exact time-reversal reductions between
   left- and right-sided operators.
4. Core theorems of finite-interval general fractional calculus (Al-Refai and Luchko 2023):
   semigroup law, Riemann–Liouville to Caputo relation, first fundamental theorems (RL and Caputo),
   and second fundamental theorems (RL and Caputo), all proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.MemLuchkoLeft`, `MeasureTheory.MemLuchkoRight`, `MeasureTheory.MemLuchkoPos`,
  `MeasureTheory.MemLuchkoC1Left`, `MeasureTheory.MemLuchkoC1Right`.
- `MeasureTheory.laplaceConv`, `MeasureTheory.IsSoninPairOn`, `MeasureTheory.IsLuchkoPairOn`,
  `MeasureTheory.IsLuchkoPair`, `MeasureTheory.soninPowerKernel`,
  `MeasureTheory.isLuchkoPair_soninPowerKernel`, `MeasureTheory.IsLuchkoPair.swap_scale`.
- `MeasureTheory.leftGFI`, `MeasureTheory.rightGFI`, `MeasureTheory.leftGFDRL`,
  `MeasureTheory.rightGFDRL`, `MeasureTheory.leftGFDCaputo`, `MeasureTheory.rightGFDCaputo`.
- `MeasureTheory.leftGFI_leftGFI`, `MeasureTheory.rightGFI_rightGFI`,
  `MeasureTheory.leftGFDRL_eq_leftGFDCaputo_add`,
  `MeasureTheory.rightGFDRL_eq_rightGFDCaputo_add`,
  `MeasureTheory.leftGFDRL_leftGFI`, `MeasureTheory.rightGFDRL_rightGFI`,
  `MeasureTheory.leftGFDCaputo_leftGFI`, `MeasureTheory.rightGFDCaputo_rightGFI`,
  `MeasureTheory.leftGFI_leftGFDCaputo`, `MeasureTheory.rightGFI_rightGFDCaputo`,
  `MeasureTheory.leftGFI_leftGFDRL`, `MeasureTheory.rightGFI_rightGFDRL`.

## References

* Vasily E. Tarasov, *Parametric General Fractional Calculus: Nonlocal Operators Acting on
  Function with Respect to Another Function*, arXiv:2509.12218 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace MeasureTheory

/-! ### Luchko Weighted Spaces on Finite Intervals -/

section LuchkoSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-endpoint Luchko weighted space $C_{-1}(a, b]$: there exist $p > -1$ and a function
$m \in C([a, b]; E)$ such that $f(x) = (x - a)^p \bullet m(x)$ for all $x \in (a, b]$. -/
def MemLuchkoLeft (a b : ℝ) (f : ℝ → E) : Prop :=
  ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → E, ContinuousOn m (Icc a b) ∧
    ∀ x ∈ Ioc a b, f x = (x - a) ^ p • m x

lemma memLuchkoLeft_def (a b : ℝ) (f : ℝ → E) :
    MemLuchkoLeft a b f =
      (∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → E, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ioc a b, f x = (x - a) ^ p • m x) := by
  rw [MemLuchkoLeft]

theorem memLuchkoLeft_iff {a b : ℝ} {f : ℝ → E} :
    MemLuchkoLeft a b f ↔
      ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → E, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ioc a b, f x = (x - a) ^ p • m x := by
  rw [MemLuchkoLeft]

/-- Right-endpoint Luchko weighted space $C_{-1}[a, b)$: there exist $q > -1$ and a function
$m \in C([a, b]; E)$ such that $f(x) = (b - x)^q \bullet m(x)$ for all $x \in [a, b)$. -/
def MemLuchkoRight (a b : ℝ) (f : ℝ → E) : Prop :=
  ∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → E, ContinuousOn m (Icc a b) ∧
    ∀ x ∈ Ico a b, f x = (b - x) ^ q • m x

lemma memLuchkoRight_def (a b : ℝ) (f : ℝ → E) :
    MemLuchkoRight a b f =
      (∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → E, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ico a b, f x = (b - x) ^ q • m x) := by
  rw [MemLuchkoRight]

theorem memLuchkoRight_iff {a b : ℝ} {f : ℝ → E} :
    MemLuchkoRight a b f ↔
      ∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → E, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ico a b, f x = (b - x) ^ q • m x := by
  rw [MemLuchkoRight]

/-- Positive half-line Luchko weighted space $C_{-1}(0, \infty)$: there exist $p > -1$ and a
continuous function $m \in C([0, \infty); E)$ such that $f(x) = x^p \bullet m(x)$ for $x > 0$. -/
def MemLuchkoPos (f : ℝ → E) : Prop :=
  ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → E, ContinuousOn m (Ici 0) ∧
    ∀ x : ℝ, 0 < x → f x = x ^ p • m x

lemma memLuchkoPos_def (f : ℝ → E) :
    MemLuchkoPos f =
      (∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → E, ContinuousOn m (Ici 0) ∧
        ∀ x : ℝ, 0 < x → f x = x ^ p • m x) := by
  rw [MemLuchkoPos]

theorem memLuchkoPos_iff {f : ℝ → E} :
    MemLuchkoPos f ↔
      ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → E, ContinuousOn m (Ici 0) ∧
        ∀ x : ℝ, 0 < x → f x = x ^ p • m x := by
  rw [MemLuchkoPos]

/-- Left-endpoint Luchko differentiable space $C^1_{-1}(a, b]$: $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and there exist $p > -1$ and $v \in C([a, b]; E)$ such that
$f'(x) = (x - a)^p \bullet v(x)$ for all $x \in (a, b)$. -/
def MemLuchkoC1Left (a b : ℝ) (f : ℝ → E) : Prop :=
  ContinuousOn f (Icc a b) ∧
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
    ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Ioo a b, deriv f x = (x - a) ^ p • v x

lemma memLuchkoC1Left_def (a b : ℝ) (f : ℝ → E) :
    MemLuchkoC1Left a b f =
      (ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (x - a) ^ p • v x) := by
  rw [MemLuchkoC1Left]

theorem memLuchkoC1Left_iff {a b : ℝ} {f : ℝ → E} :
    MemLuchkoC1Left a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (x - a) ^ p • v x := by
  rw [MemLuchkoC1Left]

/-- Right-endpoint Luchko differentiable space $C^1_{-1}[a, b)$: $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and there exist $q > -1$ and $v \in C([a, b]; E)$ such that
$f'(x) = (b - x)^q \bullet v(x)$ for all $x \in (a, b)$. -/
def MemLuchkoC1Right (a b : ℝ) (f : ℝ → E) : Prop :=
  ContinuousOn f (Icc a b) ∧
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
    ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Ioo a b, deriv f x = (b - x) ^ q • v x

lemma memLuchkoC1Right_def (a b : ℝ) (f : ℝ → E) :
    MemLuchkoC1Right a b f =
      (ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (b - x) ^ q • v x) := by
  rw [MemLuchkoC1Right]

theorem memLuchkoC1Right_iff {a b : ℝ} {f : ℝ → E} :
    MemLuchkoC1Right a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (b - x) ^ q • v x := by
  rw [MemLuchkoC1Right]

/-- Characterization of `MemLuchkoLeft` via `MemWeightedContinuousOn`. -/
theorem memLuchkoLeft_iff_exists_memWeightedContinuousOn {a b : ℝ} {f : ℝ → E} :
    MemLuchkoLeft a b f ↔ ∃ μ : ℝ, μ < 1 ∧ MemWeightedContinuousOn μ a b f := by
  constructor
  · rintro ⟨p, hp, m, hm, hfm⟩
    refine ⟨-p, by linarith, m, hm, fun x hx ↦ ?_⟩
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    rw [hfm x hx, smul_smul, ← Real.rpow_add hxa, neg_add_cancel, Real.rpow_zero, one_smul]
  · rintro ⟨μ, hμ, m, hm, hfm⟩
    refine ⟨-μ, by linarith, m, hm, fun x hx ↦ ?_⟩
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    rw [hfm x hx, smul_smul, ← Real.rpow_add hxa, neg_add_cancel, Real.rpow_zero, one_smul]

/-- Restriction of `MemLuchkoPos` to any finite interval $(0, L]$. -/
theorem MemLuchkoPos.to_memLuchkoLeft {f : ℝ → E} (hf : MemLuchkoPos f) (L : ℝ) :
    MemLuchkoLeft 0 L f := by
  obtain ⟨p, hp, m, hm, hfm⟩ := hf
  refine ⟨p, hp, m, hm.mono fun x hx ↦ hx.1, fun x hx ↦ ?_⟩
  simpa using hfm x hx.1

/-- `MemLuchkoLeft` depends only on the values on $(a, b]$. -/
theorem MemLuchkoLeft.congr {a b : ℝ} {f₁ f₂ : ℝ → E}
    (hf : MemLuchkoLeft a b f₁) (h : EqOn f₁ f₂ (Ioc a b)) : MemLuchkoLeft a b f₂ := by
  obtain ⟨p, hp, m, hm, hfm⟩ := hf
  exact ⟨p, hp, m, hm, fun x hx ↦ (h hx).symm.trans (hfm x hx)⟩

/-- Continuous functions on $[a, b]$ belong to $C_{-1}(a, b]$. -/
theorem MemLuchkoLeft.of_continuousOn {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLuchkoLeft a b f :=
  ⟨0, by norm_num, f, hf, fun _ _ ↦ by simp⟩

/-- Constant functions belong to $C_{-1}(a, b]$. -/
theorem MemLuchkoLeft.const (a b : ℝ) (c : E) : MemLuchkoLeft a b (fun _ ↦ c) :=
  MemLuchkoLeft.of_continuousOn continuousOn_const

/-- `MemLuchkoLeft` is closed under scalar multiplication. -/
theorem MemLuchkoLeft.smul {a b : ℝ} {f : ℝ → E} (hf : MemLuchkoLeft a b f) (c : ℝ) :
    MemLuchkoLeft a b (fun x ↦ c • f x) := by
  obtain ⟨p, hp, m, hm, hfm⟩ := hf
  refine ⟨p, hp, fun x ↦ c • m x, hm.const_smul c, fun x hx ↦ ?_⟩
  dsimp only; rw [hfm x hx, smul_comm]

/-- `MemLuchkoLeft` is closed under addition. -/
theorem MemLuchkoLeft.add {a b : ℝ} {f₁ f₂ : ℝ → E}
    (h1 : MemLuchkoLeft a b f₁) (h2 : MemLuchkoLeft a b f₂) :
    MemLuchkoLeft a b (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨μ₁, hμ₁, hw₁⟩ := memLuchkoLeft_iff_exists_memWeightedContinuousOn.mp h1
  obtain ⟨μ₂, hμ₂, hw₂⟩ := memLuchkoLeft_iff_exists_memWeightedContinuousOn.mp h2
  exact memLuchkoLeft_iff_exists_memWeightedContinuousOn.mpr
    ⟨max μ₁ μ₂, max_lt hμ₁ hμ₂,
      (hw₁.mono_weight (le_max_left _ _)).add (hw₂.mono_weight (le_max_right _ _))⟩

/-- Every $f \in C_{-1}(a, b]$ is continuous on $(a, b]$. -/
theorem MemLuchkoLeft.continuousOn_Ioc {a b : ℝ} {f : ℝ → E} (hf : MemLuchkoLeft a b f) :
    ContinuousOn f (Ioc a b) := by
  obtain ⟨μ, _, hw⟩ := memLuchkoLeft_iff_exists_memWeightedContinuousOn.mp hf
  exact hw.continuousOn_Ioc

/-- Every $f \in C_{-1}(a, b]$ is interval integrable on $[a, x]$ for $x \in [a, b]$. -/
theorem MemLuchkoLeft.intervalIntegrable {a b x : ℝ} {f : ℝ → E}
    (hf : MemLuchkoLeft a b f) (hx : x ∈ Icc a b) :
    IntervalIntegrable f volume a x := by
  obtain ⟨μ, hμ, hw⟩ := memLuchkoLeft_iff_exists_memWeightedContinuousOn.mp hf
  exact hw.intervalIntegrable hμ hx

private lemma memLuchkoLeft_shift_smul {K : ℝ → ℝ} {a b : ℝ} (c : E)
    (hK : MemLuchkoLeft 0 (b - a) K) :
    MemLuchkoLeft a b (fun t ↦ K (t - a) • c) := by
  obtain ⟨pK, hpK, gK, hgK, hKg⟩ := hK
  refine ⟨pK, hpK, fun t ↦ gK (t - a) • c,
    (hgK.comp (continuousOn_id.sub continuousOn_const) fun t (ht : t ∈ Icc a b) ↦
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩).smul continuousOn_const, fun t ht ↦ ?_⟩
  dsimp only
  rw [hKg (t - a) ⟨sub_pos.mpr ht.1, sub_le_sub_right ht.2 a⟩, sub_zero, smul_eq_mul, smul_smul]

/-- Every $f \in C^1_{-1}(a, b]$ belongs to $C_{-1}(a, b]$. -/
theorem MemLuchkoC1Left.to_memLuchkoLeft {a b : ℝ} {f : ℝ → E} (hf : MemLuchkoC1Left a b f) :
    MemLuchkoLeft a b f :=
  MemLuchkoLeft.of_continuousOn hf.1

/-- Time-reversal equivalence between $C_{-1}[a, b)$ and $C_{-1}(a, b]$. -/
theorem memLuchkoRight_iff_rev {a b : ℝ} {f : ℝ → E} :
    MemLuchkoRight a b f ↔ MemLuchkoLeft a b (fun t ↦ f (a + b - t)) := by
  have hrev_cont : Continuous (fun t : ℝ ↦ a + b - t) := continuous_const.sub continuous_id
  have hrev_maps : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  constructor
  · rintro ⟨q, hq, m, hm, hfm⟩
    refine ⟨q, hq, fun t ↦ m (a + b - t), hm.comp hrev_cont.continuousOn hrev_maps, fun t ht ↦ ?_⟩
    have ht' : a + b - t ∈ Ico a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [show b - (a + b - t) = t - a by ring] using hfm _ ht'
  · rintro ⟨p, hp, m, hm, hfm⟩
    refine ⟨p, hp, fun x ↦ m (a + b - x), hm.comp hrev_cont.continuousOn hrev_maps, fun x hx ↦ ?_⟩
    have hx' : a + b - x ∈ Ioc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := hfm _ hx'
    simpa [show a + b - (a + b - x) = x by ring, show a + b - x - a = b - x by ring] using h

/-- Time-reversal equivalence between $C^1_{-1}[a, b)$ and $C^1_{-1}(a, b]$. -/
theorem memLuchkoC1Right_iff_rev {a b : ℝ} {f : ℝ → E} :
    MemLuchkoC1Right a b f ↔ MemLuchkoC1Left a b (fun t ↦ f (a + b - t)) := by
  have hrev_cont : Continuous (fun t : ℝ ↦ a + b - t) := continuous_const.sub continuous_id
  have hrev_maps : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv_rev : ∀ (g : ℝ → E) (t : ℝ), DifferentiableAt ℝ g (a + b - t) →
      HasDerivAt (fun s ↦ g (a + b - s)) (-deriv g (a + b - t)) t := fun g t hg ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t :=
      (hasDerivAt_id t).const_sub (a + b)
    simpa [neg_one_smul, Function.comp_def] using hg.hasDerivAt.scomp t hlin
  constructor
  · rintro ⟨hcont, hdiff, q, hq, v, hv, hfv⟩
    refine ⟨hcont.comp hrev_cont.continuousOn hrev_maps, fun t ht ↦ ?_,
      q, hq, fun t ↦ -v (a + b - t), (hv.comp hrev_cont.continuousOn hrev_maps).neg, fun t ht ↦ ?_⟩
    · have ht' : a + b - t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (hderiv_rev f t (hdiff _ ht')).differentiableAt
    · have ht' : a + b - t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [(hderiv_rev f t (hdiff _ ht')).deriv, hfv _ ht', smul_neg,
        show b - (a + b - t) = t - a by ring]
  · rintro ⟨hcont, hdiff, p, hp, v, hv, hfv⟩
    have hf_eq : f = fun x ↦ (fun t ↦ f (a + b - t)) (a + b - x) := by
      ext x; simp [show a + b - (a + b - x) = x by ring]
    refine ⟨by rw [hf_eq]; exact hcont.comp hrev_cont.continuousOn hrev_maps, fun x hx ↦ ?_,
      p, hp, fun x ↦ -v (a + b - x), (hv.comp hrev_cont.continuousOn hrev_maps).neg, fun x hx ↦ ?_⟩
    · have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hf_eq]; exact (hderiv_rev _ x (hdiff _ hx')).differentiableAt
    · have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hf_eq, (hderiv_rev _ x (hdiff _ hx')).deriv, hfv _ hx', smul_neg,
        show a + b - x - a = b - x by ring]

/-- Every $f \in C^1_{-1}[a, b)$ belongs to $C_{-1}[a, b)$. -/
theorem MemLuchkoC1Right.to_memLuchkoRight {a b : ℝ} {f : ℝ → E} (hf : MemLuchkoC1Right a b f) :
    MemLuchkoRight a b f :=
  memLuchkoRight_iff_rev.mpr (memLuchkoC1Right_iff_rev.mp hf).to_memLuchkoLeft

/-- Fundamental theorem of calculus for $f \in C^1_{-1}(a, b]$: for all $x \in [a, b]$,
$\int_a^x f'(u)\,\mathrm{d}u = f(x) - f(a)$. -/
theorem MemLuchkoC1Left.integral_deriv_eq_sub [CompleteSpace E] {a b x : ℝ} {f : ℝ → E}
    (hf : MemLuchkoC1Left a b f) (hx : x ∈ Icc a b) :
    ∫ u in a..x, deriv f u = f x - f a := by
  obtain ⟨hcont, hdiff, p, hp, v, hv, hfv⟩ := hf
  have hint_v : IntervalIntegrable (fun u ↦ (u - a) ^ p • v u) volume a x :=
    (show MemLuchkoLeft a b (fun u ↦ (u - a) ^ p • v u) from
      ⟨p, hp, v, hv, fun _ _ ↦ rfl⟩).intervalIntegrable hx
  have hint : IntervalIntegrable (deriv f) volume a x := by
    refine hint_v.congr_ae ?_
    change ∀ᵐ u ∂volume.restrict (uIoc a x), (u - a) ^ p • v u = deriv f u
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ u ∂volume, u ≠ x := by simp [ae_iff]
    filter_upwards [hne] with u hux hu
    rw [uIoc_of_le hx.1] at hu
    exact (hfv u ⟨hu.1, (lt_of_le_of_ne hu.2 hux).trans_le hx.2⟩).symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hcont.mono (Icc_subset_Icc_right hx.2))
    (fun u hu ↦ (hdiff u ⟨hu.1, hu.2.trans_le hx.2⟩).hasDerivAt) hint

end LuchkoSpaces

/-! ### Laplace Convolution, Sonin Condition, and Luchko Kernel Pairs -/

section Kernels

/-- Laplace convolution $(M_1 * M_2)(t) = \int_0^t M_1(t - \tau)\,M_2(\tau)\,\mathrm{d}\tau$. -/
noncomputable def laplaceConv (M₁ M₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, M₁ (t - τ) * M₂ τ

lemma laplaceConv_def (M₁ M₂ : ℝ → ℝ) :
    laplaceConv M₁ M₂ = fun t ↦ ∫ τ in (0 : ℝ)..t, M₁ (t - τ) * M₂ τ := by
  ext t; rw [laplaceConv]

@[simp, grind =] theorem laplaceConv_apply (M₁ M₂ : ℝ → ℝ) (t : ℝ) :
    laplaceConv M₁ M₂ t = ∫ τ in (0 : ℝ)..t, M₁ (t - τ) * M₂ τ := by
  rw [laplaceConv]

/-- Commutativity of Laplace convolution: $(M_1 * M_2)(t) = (M_2 * M_1)(t)$. -/
theorem laplaceConv_comm (M₁ M₂ : ℝ → ℝ) (t : ℝ) :
    laplaceConv M₁ M₂ t = laplaceConv M₂ M₁ t := by
  rw [laplaceConv_apply, laplaceConv_apply]
  have h := intervalIntegral.integral_comp_sub_left (fun s ↦ M₁ (t - s) * M₂ s) t (a := 0) (b := t)
  simpa [sub_zero, sub_self, mul_comm] using h.symm

/-- Sonin condition on $(0, L]$: $(M * K)(x) = 1$ for all $x \in (0, L]$. -/
def IsSoninPairOn (L : ℝ) (M K : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioc 0 L, laplaceConv M K x = 1

lemma isSoninPairOn_def (L : ℝ) (M K : ℝ → ℝ) :
    IsSoninPairOn L M K = (∀ x ∈ Ioc 0 L, laplaceConv M K x = 1) := by
  rw [IsSoninPairOn]

theorem isSoninPairOn_iff {L : ℝ} {M K : ℝ → ℝ} :
    IsSoninPairOn L M K ↔ ∀ x ∈ Ioc 0 L, laplaceConv M K x = 1 := by
  rw [IsSoninPairOn]

/-- Symmetry of the Sonin condition on $(0, L]$. -/
theorem IsSoninPairOn.symm {L : ℝ} {M K : ℝ → ℝ} (h : IsSoninPairOn L M K) :
    IsSoninPairOn L K M := fun x hx ↦ by
  rw [laplaceConv_comm]; exact h x hx

/-- Finite-interval Luchko kernel pair on $(0, L]$: $M, K \in C_{-1}(0, L]$ satisfy the Sonin
condition on $(0, L]$. -/
def IsLuchkoPairOn (L : ℝ) (M K : ℝ → ℝ) : Prop :=
  MemLuchkoLeft 0 L M ∧ MemLuchkoLeft 0 L K ∧ IsSoninPairOn L M K

lemma isLuchkoPairOn_def (L : ℝ) (M K : ℝ → ℝ) :
    IsLuchkoPairOn L M K = (MemLuchkoLeft 0 L M ∧ MemLuchkoLeft 0 L K ∧ IsSoninPairOn L M K) := by
  rw [IsLuchkoPairOn]

theorem isLuchkoPairOn_iff {L : ℝ} {M K : ℝ → ℝ} :
    IsLuchkoPairOn L M K ↔ MemLuchkoLeft 0 L M ∧ MemLuchkoLeft 0 L K ∧ IsSoninPairOn L M K := by
  rw [IsLuchkoPairOn]

/-- Symmetry of `IsLuchkoPairOn`. -/
theorem IsLuchkoPairOn.symm {L : ℝ} {M K : ℝ → ℝ} (h : IsLuchkoPairOn L M K) :
    IsLuchkoPairOn L K M :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Positive half-line Luchko set $\mathcal{L}_1(\mathbb{R}_+)$ of Sonin kernel pairs:
$M, K \in C_{-1}(0, \infty)$ satisfy $(M * K)(x) = 1$ for all $x > 0$. -/
def IsLuchkoPair (M K : ℝ → ℝ) : Prop :=
  MemLuchkoPos M ∧ MemLuchkoPos K ∧ ∀ x : ℝ, 0 < x → laplaceConv M K x = 1

lemma isLuchkoPair_def (M K : ℝ → ℝ) :
    IsLuchkoPair M K =
      (MemLuchkoPos M ∧ MemLuchkoPos K ∧ ∀ x : ℝ, 0 < x → laplaceConv M K x = 1) := by
  rw [IsLuchkoPair]

theorem isLuchkoPair_iff {M K : ℝ → ℝ} :
    IsLuchkoPair M K ↔
      MemLuchkoPos M ∧ MemLuchkoPos K ∧ ∀ x : ℝ, 0 < x → laplaceConv M K x = 1 := by
  rw [IsLuchkoPair]

/-- Restriction of a half-line Luchko pair to any finite interval $(0, L]$. -/
theorem IsLuchkoPair.on {M K : ℝ → ℝ} (h : IsLuchkoPair M K) (L : ℝ) :
    IsLuchkoPairOn L M K :=
  ⟨h.1.to_memLuchkoLeft L, h.2.1.to_memLuchkoLeft L, fun x hx ↦ h.2.2 x hx.1⟩

/-- Scaled swap symmetry of $\mathcal{L}_1(\mathbb{R}_+)$: if
$(M, K) \in \mathcal{L}_1(\mathbb{R}_+)$ and $\lambda > 0$, then
$(\lambda^{-1} K, \lambda M) \in \mathcal{L}_1(\mathbb{R}_+)$. -/
theorem IsLuchkoPair.swap_scale {M K : ℝ → ℝ} (h : IsLuchkoPair M K)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLuchkoPair (fun x ↦ lam⁻¹ * K x) (fun x ↦ lam * M x) := by
  obtain ⟨⟨pM, hpM, mM, hmM, hM⟩, ⟨pK, hpK, mK, hmK, hK⟩, hsonin⟩ := h
  refine ⟨⟨pK, hpK, fun x ↦ lam⁻¹ * mK x, hmK.const_smul lam⁻¹, fun x hx ↦ ?_⟩,
    ⟨pM, hpM, fun x ↦ lam * mM x, hmM.const_smul lam, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · simp [hK x hx]; ring
  · simp [hM x hx]; ring
  · rw [laplaceConv_apply]
    have hsimp : (fun τ ↦ lam⁻¹ * K (x - τ) * (lam * M τ)) = fun τ ↦ K (x - τ) * M τ := by
      ext τ; field_simp [hlam.ne']
    rw [hsimp, ← laplaceConv_apply, laplaceConv_comm, hsonin x hx]

/-- Scaled Riemann–Liouville power-law Sonin kernel
$h_\alpha(\lambda x) = (\lambda x)^{\alpha - 1} / \Gamma(\alpha)$. -/
noncomputable def soninPowerKernel (α lam x : ℝ) : ℝ :=
  (lam * x) ^ (α - 1) / Real.Gamma α

lemma soninPowerKernel_def (α lam : ℝ) :
    soninPowerKernel α lam = fun x ↦ (lam * x) ^ (α - 1) / Real.Gamma α := by
  ext x; rw [soninPowerKernel]

@[simp, grind =] theorem soninPowerKernel_apply (α lam x : ℝ) :
    soninPowerKernel α lam x = (lam * x) ^ (α - 1) / Real.Gamma α := by
  rw [soninPowerKernel]

/-- The canonical power-law kernel pair $(h_\alpha(\lambda x), \lambda h_{1-\alpha}(\lambda x))$
belongs to the Luchko set $\mathcal{L}_1(\mathbb{R}_+)$ for $0 < \alpha < 1$ and $\lambda > 0$. -/
theorem isLuchkoPair_soninPowerKernel {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    IsLuchkoPair (soninPowerKernel α lam) (fun x ↦ lam * soninPowerKernel (1 - α) lam x) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨⟨α - 1, by linarith, fun _ ↦ lam ^ (α - 1) / Real.Gamma α, continuousOn_const,
      fun x hx ↦ ?_⟩,
    ⟨-α, by linarith, fun _ ↦ lam * (lam ^ (-α) / Real.Gamma (1 - α)), continuousOn_const,
      fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · simp only [soninPowerKernel_apply, smul_eq_mul]
    rw [Real.mul_rpow hlam.le hx.le]; ring
  · simp only [soninPowerKernel_apply, smul_eq_mul, show 1 - α - 1 = -α by ring]
    rw [Real.mul_rpow hlam.le hx.le]; ring
  · rw [laplaceConv_apply]
    have hcongr : EqOn (fun τ ↦ soninPowerKernel α lam (x - τ) *
          (lam * soninPowerKernel (1 - α) lam τ))
        (fun τ ↦ (Real.Gamma α * Real.Gamma (1 - α))⁻¹ * ((x - τ) ^ (α - 1) * τ ^ (-α)))
        (Ioo 0 x) := fun τ hτ ↦ by
      have hτ0 : 0 < τ := hτ.1
      have hxτ : 0 < x - τ := sub_pos.mpr hτ.2
      simp only [soninPowerKernel_apply, show 1 - α - 1 = -α by ring]
      rw [Real.mul_rpow hlam.le hxτ.le, Real.mul_rpow hlam.le hτ0.le]
      have hlam_pow : lam ^ (α - 1) * (lam * lam ^ (-α)) = 1 := by
        calc lam ^ (α - 1) * (lam * lam ^ (-α))
            = lam ^ (α - 1) * lam ^ (1 : ℝ) * lam ^ (-α) := by rw [Real.rpow_one]; ring
          _ = lam ^ (α - 1 + 1 + -α) := by
              rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
          _ = 1 := by simp
      calc lam ^ (α - 1) * (x - τ) ^ (α - 1) / Real.Gamma α *
            (lam * (lam ^ (-α) * τ ^ (-α) / Real.Gamma (1 - α)))
          = (lam ^ (α - 1) * (lam * lam ^ (-α))) *
              ((Real.Gamma α * Real.Gamma (1 - α))⁻¹ * ((x - τ) ^ (α - 1) * τ ^ (-α))) := by
            ring
        _ = (Real.Gamma α * Real.Gamma (1 - α))⁻¹ * ((x - τ) ^ (α - 1) * τ ^ (-α)) := by
            rw [hlam_pow, one_mul]
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t ↦ (x - t) ^ (α - 1) * t ^ (-α)) hx.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hscale : ∫ t in (0 : ℝ)..1, (x - x * t) ^ (α - 1) * (x * t) ^ (-α) =
        x⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (α - 1) * t ^ (-α) := by
      have hcongr2 : EqOn (fun t ↦ (x - x * t) ^ (α - 1) * (x * t) ^ (-α))
          (fun t ↦ x⁻¹ * ((1 - t) ^ (α - 1) * t ^ (-α))) (Ioo 0 1) := fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        dsimp only
        rw [show x - x * t = x * (1 - t) by ring, Real.mul_rpow hx.le h1t.le,
          Real.mul_rpow hx.le ht0.le]
        have hxp : x ^ (α - 1) * x ^ (-α) = x⁻¹ := by
          rw [← Real.rpow_add hx, show α - 1 + -α = (-1 : ℝ) by ring, Real.rpow_neg_one]
        calc x ^ (α - 1) * (1 - t) ^ (α - 1) * (x ^ (-α) * t ^ (-α))
            = (x ^ (α - 1) * x ^ (-α)) * ((1 - t) ^ (α - 1) * t ^ (-α)) := by ring
          _ = x⁻¹ * ((1 - t) ^ (α - 1) * t ^ (-α)) := by rw [hxp]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hcongr2, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hbeta : ∫ t in (0 : ℝ)..1, (1 - t) ^ (α - 1) * t ^ (-α) =
        Real.Gamma α * Real.Gamma (1 - α) := by
      have hb := TauCeti.integral_rpow_mul_one_sub_rpow h1α hα0
      rw [ProbabilityTheory.beta, show (1 - α) + α = 1 by ring, Real.Gamma_one, div_one] at hb
      have hcomm : (fun t : ℝ ↦ (1 - t) ^ (α - 1) * t ^ (-α)) =
          fun t ↦ t ^ (1 - α - 1) * (1 - t) ^ (α - 1) := by
        ext t; rw [show 1 - α - 1 = -α by ring]; ring
      rw [hcomm, hb, mul_comm]
    have hEq : ∫ τ in (0 : ℝ)..x, (x - τ) ^ (α - 1) * τ ^ (-α) =
        Real.Gamma α * Real.Gamma (1 - α) := by
      have := congrArg (x * ·) hsub
      rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at this
      rw [← this, hscale, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, hbeta]
    rw [hEq, inv_mul_cancel₀ (mul_ne_zero (Real.Gamma_pos_of_pos hα0).ne'
      (Real.Gamma_pos_of_pos h1α).ne')]

end Kernels

/-! ### Finite-Interval General Fractional Operators -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided general fractional integral on $(a, b)$:
$(I_{a+}^{(M)} f)(x) = \int_a^x M(x - u) \bullet f(u)\,\mathrm{d}u$. -/
noncomputable def leftGFI (M : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ u in a..x, M (x - u) • f u

lemma leftGFI_def (M : ℝ → ℝ) (a : ℝ) (f : ℝ → E) :
    leftGFI M a f = fun x ↦ ∫ u in a..x, M (x - u) • f u := by
  ext x; rw [leftGFI]

@[simp, grind =] theorem leftGFI_apply (M : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    leftGFI M a f x = ∫ u in a..x, M (x - u) • f u := by
  rw [leftGFI]

@[grind =] theorem leftGFI_same (M : ℝ → ℝ) (a : ℝ) (f : ℝ → E) :
    leftGFI M a f a = 0 := by simp

/-- Right-sided general fractional integral on $(a, b)$:
$(I_{b-}^{(M)} f)(x) = \int_x^b M(u - x) \bullet f(u)\,\mathrm{d}u$. -/
noncomputable def rightGFI (M : ℝ → ℝ) (b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ u in x..b, M (u - x) • f u

lemma rightGFI_def (M : ℝ → ℝ) (b : ℝ) (f : ℝ → E) :
    rightGFI M b f = fun x ↦ ∫ u in x..b, M (u - x) • f u := by
  ext x; rw [rightGFI]

@[simp, grind =] theorem rightGFI_apply (M : ℝ → ℝ) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightGFI M b f x = ∫ u in x..b, M (u - x) • f u := by
  rw [rightGFI]

@[grind =] theorem rightGFI_same (M : ℝ → ℝ) (b : ℝ) (f : ℝ → E) :
    rightGFI M b f b = 0 := by simp

/-- Left-sided Riemann–Liouville general fractional derivative:
$(D_{a+}^{(K)} f)(x) = \frac{\mathrm{d}}{\mathrm{d}x} (I_{a+}^{(K)} f)(x)$. -/
noncomputable def leftGFDRL (K : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  deriv (leftGFI K a f) x

lemma leftGFDRL_def (K : ℝ → ℝ) (a : ℝ) (f : ℝ → E) :
    leftGFDRL K a f = deriv (leftGFI K a f) := by
  ext x; rw [leftGFDRL]

@[simp, grind =] theorem leftGFDRL_apply (K : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    leftGFDRL K a f x = deriv (leftGFI K a f) x := by
  rw [leftGFDRL]

/-- Right-sided Riemann–Liouville general fractional derivative:
$(D_{b-}^{(K)} f)(x) = -\frac{\mathrm{d}}{\mathrm{d}x} (I_{b-}^{(K)} f)(x)$. -/
noncomputable def rightGFDRL (K : ℝ → ℝ) (b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  -deriv (rightGFI K b f) x

lemma rightGFDRL_def (K : ℝ → ℝ) (b : ℝ) (f : ℝ → E) :
    rightGFDRL K b f = fun x ↦ -deriv (rightGFI K b f) x := by
  ext x; rw [rightGFDRL]

@[simp, grind =] theorem rightGFDRL_apply (K : ℝ → ℝ) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightGFDRL K b f x = -deriv (rightGFI K b f) x := by
  rw [rightGFDRL]

/-- Left-sided Caputo general fractional derivative:
$(D_{a+}^{(K),*} f)(x) = \int_a^x K(x - u) \bullet f'(u)\,\mathrm{d}u$. -/
noncomputable def leftGFDCaputo (K : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ u in a..x, K (x - u) • deriv f u

lemma leftGFDCaputo_def (K : ℝ → ℝ) (a : ℝ) (f : ℝ → E) :
    leftGFDCaputo K a f = fun x ↦ ∫ u in a..x, K (x - u) • deriv f u := by
  ext x; rw [leftGFDCaputo]

@[simp, grind =] theorem leftGFDCaputo_apply (K : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    leftGFDCaputo K a f x = ∫ u in a..x, K (x - u) • deriv f u := by
  rw [leftGFDCaputo]

/-- Right-sided Caputo general fractional derivative:
$(D_{b-}^{(K),*} f)(x) = -\int_x^b K(u - x) \bullet f'(u)\,\mathrm{d}u$. -/
noncomputable def rightGFDCaputo (K : ℝ → ℝ) (b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  -∫ u in x..b, K (u - x) • deriv f u

lemma rightGFDCaputo_def (K : ℝ → ℝ) (b : ℝ) (f : ℝ → E) :
    rightGFDCaputo K b f = fun x ↦ -∫ u in x..b, K (u - x) • deriv f u := by
  ext x; rw [rightGFDCaputo]

@[simp, grind =] theorem rightGFDCaputo_apply (K : ℝ → ℝ) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightGFDCaputo K b f x = -∫ u in x..b, K (u - x) • deriv f u := by
  rw [rightGFDCaputo]

/-- `leftGFI` with constant kernel $1$ is ordinary integration $\int_a^x f(u)\,\mathrm{d}u$. -/
theorem leftGFI_one (a : ℝ) (f : ℝ → E) (x : ℝ) :
    leftGFI (fun _ ↦ (1 : ℝ)) a f x = ∫ u in a..x, f u := by
  simp [leftGFI_apply]

/-- `leftGFI` depends only on the values of $f$ on $(a, x)$ (for $a \le x$). -/
theorem leftGFI_congr {M : ℝ → ℝ} {a x : ℝ} {f₁ f₂ : ℝ → E}
    (hax : a ≤ x) (h : EqOn f₁ f₂ (Ioo a x)) :
    leftGFI M a f₁ x = leftGFI M a f₂ x := by
  rw [leftGFI_apply, leftGFI_apply, intervalIntegral.integral_of_le hax,
    intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [h hu]

/-- Time-reversal identity relating `rightGFI` to `leftGFI`. -/
theorem rightGFI_eq_leftGFI_rev (M : ℝ → ℝ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightGFI M b f x = leftGFI M a (fun t ↦ f (a + b - t)) (a + b - x) := by
  rw [rightGFI_apply, leftGFI_apply]
  have h := intervalIntegral.integral_comp_sub_left
    (fun u ↦ M (u - x) • f u) (a + b) (a := a) (b := a + b - x)
  rw [show a + b - (a + b - x) = x by ring, show a + b - a = b by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show a + b - t - x = a + b - x - t by ring]

/-- Time-reversal identity relating `rightGFDRL` to `leftGFDRL`. -/
theorem rightGFDRL_eq_leftGFDRL_rev (K : ℝ → ℝ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightGFDRL K b f x = leftGFDRL K a (fun t ↦ f (a + b - t)) (a + b - x) := by
  rw [rightGFDRL_apply, leftGFDRL_apply]
  have heq : rightGFI K b f = fun y ↦ leftGFI K a (fun t ↦ f (a + b - t)) (a + b - y) :=
    funext fun y ↦ rightGFI_eq_leftGFI_rev K a b f y
  rw [heq, deriv_comp_const_sub (f := leftGFI K a (fun t ↦ f (a + b - t))) (a + b) x, neg_neg]

/-- Time-reversal identity relating `rightGFDCaputo` to `leftGFDCaputo`. -/
theorem rightGFDCaputo_eq_leftGFDCaputo_rev {K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hxb : x ≤ b) (hdiff : ∀ u ∈ Ioo x b, DifferentiableAt ℝ f u) :
    rightGFDCaputo K b f x = leftGFDCaputo K a (fun t ↦ f (a + b - t)) (a + b - x) := by
  rw [rightGFDCaputo_apply, leftGFDCaputo_apply]
  have h := intervalIntegral.integral_comp_sub_left
    (fun u ↦ K (u - x) • deriv f u) (a + b) (a := a) (b := a + b - x)
  rw [show a + b - (a + b - x) = x by ring, show a + b - a = b by ring] at h
  rw [← h, ← intervalIntegral.integral_neg]
  have hle : a ≤ a + b - x := by linarith
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht' : a + b - t ∈ Ioo x b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t :=
    (hasDerivAt_id t).const_sub (a + b)
  have hd : deriv (fun s ↦ f (a + b - s)) t = -deriv f (a + b - t) := by
    simpa [neg_one_smul, Function.comp_def] using ((hdiff _ ht').hasDerivAt.scomp t hlin).deriv
  rw [hd, smul_neg, show a + b - t - x = a + b - x - t by ring]

end Operators

/-! ### Integrability, Closure, Semigroup Law, and Fundamental Theorems -/

section FundamentalTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability of the convolution integrand $u \mapsto M(x - u) \bullet f(u)$ on $[a, x]$
for $M \in C_{-1}(0, b - a]$ and $f \in C_{-1}(a, b]$. -/
theorem intervalIntegrable_leftGFI {M : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hM : MemLuchkoLeft 0 (b - a) M) (hf : MemLuchkoLeft a b f) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun u ↦ M (x - u) • f u) volume a x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact IntervalIntegrable.refl
  · have hM_cont := hM.continuousOn_Ioc
    have hf_cont := hf.continuousOn_Ioc
    obtain ⟨p, hp, gM, hgM, hMg⟩ := hM
    obtain ⟨q, hq, mf, hmf, hfm⟩ := hf
    obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgM
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hmf
    have hCM0 : 0 ≤ CM := (norm_nonneg (gM 0)).trans (hCM 0 ⟨le_rfl, by linarith [hx.2]⟩)
    have hCf0 : 0 ≤ Cf := (norm_nonneg (mf a)).trans (hCf a ⟨le_rfl, hax.le.trans hx.2⟩)
    have hdom : IntegrableOn (fun u : ℝ ↦ (CM * Cf) * ((u - a) ^ ((q + 1) - 1) *
        (x - u) ^ ((p + 1) - 1))) (Ioo a x) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp
        (intervalIntegrable_sub_rpow_mul_sub_rpow (by linarith) (by linarith) hax.le)).const_mul _
    have hcont : ContinuousOn (fun u ↦ M (x - u) • f u) (Ioo a x) := by
      have hsub_c : ContinuousOn (fun u : ℝ ↦ x - u) (Ioo a x) :=
        continuousOn_const.sub continuousOn_id
      refine (hM_cont.comp hsub_c fun u (hu : u ∈ Ioo a x) ↦
        ⟨sub_pos.mpr hu.2, by linarith [hu.1, hx.2]⟩).smul
        (hf_cont.mono fun u hu ↦ ⟨hu.1, hu.2.le.trans hx.2⟩)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr
      (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hxu : 0 < x - u := sub_pos.mpr hu.2
    have hua : 0 < u - a := sub_pos.mpr hu.1
    rw [hMg (x - u) ⟨hxu, by linarith [hu.1, hx.2]⟩,
      hfm u ⟨hu.1, hu.2.le.trans hx.2⟩, sub_zero, smul_eq_mul, smul_smul, norm_smul, norm_mul,
      norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hxu.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hua.le _), Real.norm_eq_abs,
      show q + 1 - 1 = q by ring, show p + 1 - 1 = p by ring]
    have hb1' : |gM (x - u)| ≤ CM := by
      simpa [Real.norm_eq_abs] using hCM (x - u) ⟨hxu.le, by linarith [hu.1, hx.2]⟩
    have hb2 : ‖mf u‖ ≤ Cf := hCf u ⟨hu.1.le, hu.2.le.trans hx.2⟩
    calc (x - u) ^ p * |gM (x - u)| * (u - a) ^ q * ‖mf u‖
        ≤ (x - u) ^ p * CM * (u - a) ^ q * Cf := by gcongr
      _ = CM * Cf * ((u - a) ^ q * (x - u) ^ p) := by ring

/-- Closure of $C_{-1}(a, b]$ under `leftGFI`: if $M \in C_{-1}(0, b - a]$ and $f \in C_{-1}(a, b]$,
then $I_{a+}^{(M)} f \in C_{-1}(a, b]$. -/
theorem memLuchkoLeft_leftGFI {M : ℝ → ℝ} {a b : ℝ} {f : ℝ → E}
    (hM : MemLuchkoLeft 0 (b - a) M) (hf : MemLuchkoLeft a b f) :
    MemLuchkoLeft a b (leftGFI M a f) := by
  obtain ⟨p, hp, gM, hgM, hMg⟩ := hM
  obtain ⟨q, hq, mf, hmf, hfm⟩ := hf
  rcases le_or_gt b a with hba | hab
  · refine ⟨0, by norm_num, 0, continuousOn_const, fun x hx ↦ ?_⟩
    linarith [hx.1, hx.2]
  · let H : ℝ → E := fun x ↦
      ∫ t in Ioo (0 : ℝ) 1, ((1 - t) ^ p * t ^ q * gM ((x - a) * (1 - t))) •
        mf (a + (x - a) * t)
    have hH_cont : ContinuousOn H (Icc a b) := by
      obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgM
      obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hmf
      have hCM0 : 0 ≤ CM := (norm_nonneg (gM 0)).trans (hCM 0 ⟨le_rfl, by linarith⟩)
      have hCf0 : 0 ≤ Cf := (norm_nonneg (mf a)).trans (hCf a ⟨le_rfl, hab.le⟩)
      let bound : ℝ → ℝ := fun t ↦ (CM * Cf) * ((t - 0) ^ ((q + 1) - 1) * (1 - t) ^ ((p + 1) - 1))
      have hbound_int : IntegrableOn bound (Ioo 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegrable_sub_rpow_mul_sub_rpow (by linarith) (by linarith)
            zero_le_one)).const_mul _
      refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · intro x hx
        have h1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ p) (Ioo 0 1) :=
          (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
            Or.inl (sub_pos.mpr ht.2).ne'
        have h2 : ContinuousOn (fun t : ℝ ↦ t ^ q) (Ioo 0 1) :=
          continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'
        have hm3 : ContinuousOn (fun t : ℝ ↦ (x - a) * (1 - t)) (Ioo 0 1) :=
          continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
        have h3 : ContinuousOn (fun t : ℝ ↦ gM ((x - a) * (1 - t))) (Ioo 0 1) :=
          hgM.comp hm3 fun t (ht : t ∈ Ioo 0 1) ↦
            ⟨by nlinarith [hx.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
        have hm4 : ContinuousOn (fun t : ℝ ↦ a + (x - a) * t) (Ioo 0 1) :=
          continuousOn_const.add (continuousOn_const.mul continuousOn_id)
        have h4 : ContinuousOn (fun t : ℝ ↦ mf (a + (x - a) * t)) (Ioo 0 1) :=
          hmf.comp hm4 fun t (ht : t ∈ Ioo 0 1) ↦
            ⟨by nlinarith [hx.1, ht.1], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
        exact (((h1.mul h2).mul h3).smul h4).aestronglyMeasurable measurableSet_Ioo
      · intro x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have ht0 : 0 < t := ht.1
        have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
        have hb1' : |gM ((x - a) * (1 - t))| ≤ CM := by
          simpa [Real.norm_eq_abs] using hCM _ ⟨by nlinarith, by nlinarith [hx.2, ht.1]⟩
        have hb2 : ‖mf (a + (x - a) * t)‖ ≤ Cf :=
          hCf _ ⟨by nlinarith, by nlinarith [hx.2, ht.2]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg h1t.le _), abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        dsimp only [bound]
        rw [sub_zero, show q + 1 - 1 = q by ring, show p + 1 - 1 = p by ring]
        calc (1 - t) ^ p * t ^ q * |gM ((x - a) * (1 - t))| * ‖mf (a + (x - a) * t)‖
            ≤ (1 - t) ^ p * t ^ q * CM * Cf := by gcongr
          _ = CM * Cf * (t ^ q * (1 - t) ^ p) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hm1 : ContinuousOn (fun x : ℝ ↦ (x - a) * (1 - t)) (Icc a b) :=
          (continuousOn_id.sub continuousOn_const).mul continuousOn_const
        have h1 : ContinuousOn (fun x : ℝ ↦ (1 - t) ^ p * t ^ q * gM ((x - a) * (1 - t)))
            (Icc a b) :=
          continuousOn_const.mul (hgM.comp hm1 fun x (hx : x ∈ Icc a b) ↦
            ⟨by nlinarith [hx.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩)
        have hm2 : ContinuousOn (fun x : ℝ ↦ a + (x - a) * t) (Icc a b) :=
          continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
        have h2 : ContinuousOn (fun x : ℝ ↦ mf (a + (x - a) * t)) (Icc a b) :=
          hmf.comp hm2 fun x (hx : x ∈ Icc a b) ↦
            ⟨by nlinarith [hx.1, ht.1], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
        exact h1.smul h2
    refine ⟨p + q + 1, by linarith, H, hH_cont, fun x hx ↦ ?_⟩
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    rw [leftGFI_apply]
    have hsub := intervalIntegral.integral_comp_mul_add (f := fun u ↦ M (x - u) • f u)
      (a := (0 : ℝ)) (b := 1) (c := x - a) (d := a) hxa.ne'
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
    have hEq := congrArg ((x - a) • ·) hsub
    rw [smul_smul, mul_inv_cancel₀ hxa.ne', one_smul] at hEq
    rw [← hEq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    dsimp only [H]
    rw [← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht0 : 0 < t := ht.1
    have harg1 : x - ((x - a) * t + a) = (x - a) * (1 - t) := by ring
    have harg2 : (x - a) * t + a - a = (x - a) * t := by ring
    have harg3 : (x - a) * t + a = a + (x - a) * t := by ring
    have hmem1 : x - ((x - a) * t + a) ∈ Ioc 0 (b - a) :=
      ⟨by rw [harg1]; positivity, by rw [harg1]; nlinarith [hx.2]⟩
    have hmem2 : (x - a) * t + a ∈ Ioc a b :=
      ⟨by nlinarith, by nlinarith [hx.2]⟩
    rw [hMg _ hmem1, hfm _ hmem2, sub_zero, harg1, harg2, harg3, smul_eq_mul,
      Real.mul_rpow hxa.le h1t.le, Real.mul_rpow hxa.le ht0.le,
      smul_smul, smul_smul, smul_smul]
    congr 1
    have hrpow : (x - a) ^ (p + q + 1) = (x - a) * ((x - a) ^ p * (x - a) ^ q) := by
      rw [Real.rpow_add hxa, Real.rpow_add hxa, Real.rpow_one]; ring
    rw [hrpow]; ring

/-- Closure of $C_{-1}(0, L]$ under Laplace convolution. -/
theorem memLuchkoLeft_laplaceConv {L : ℝ} {M₁ M₂ : ℝ → ℝ}
    (h1 : MemLuchkoLeft 0 L M₁) (h2 : MemLuchkoLeft 0 L M₂) :
    MemLuchkoLeft 0 L (laplaceConv M₁ M₂) := by
  have h1' : MemLuchkoLeft 0 (L - 0) M₁ := by simpa only [sub_zero] using h1
  have h := memLuchkoLeft_leftGFI h1' h2
  exact h.congr fun x _ ↦ by simp [leftGFI_apply, laplaceConv_apply]

/-- For $M \in C_{-1}(0, b - a]$ and continuous $f \in C([a, b]; E)$, $I_{a+}^{(M)} f$ is
continuous on $[a, b]$ (and vanishes at $a$). -/
theorem continuousOn_leftGFI_of_continuousOn {M : ℝ → ℝ} {a b : ℝ} {f : ℝ → E}
    (hM : MemLuchkoLeft 0 (b - a) M) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (leftGFI M a f) (Icc a b) := by
  obtain ⟨p, hp, gM, hgM, hMg⟩ := hM
  rcases le_or_gt b a with hba | hab
  · rcases hba.eq_or_lt with rfl | hlt
    · simp [Icc_self]
    · rw [Icc_eq_empty_of_lt hlt]; exact continuousOn_empty _
  · obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgM
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hCM0 : 0 ≤ CM := (norm_nonneg (gM 0)).trans (hCM 0 ⟨le_rfl, by linarith⟩)
    have hCf0 : 0 ≤ Cf := (norm_nonneg (f a)).trans (hCf a ⟨le_rfl, hab.le⟩)
    let H : ℝ → E := fun x ↦
      ∫ t in Ioo (0 : ℝ) 1, ((1 - t) ^ p * gM ((x - a) * (1 - t))) • f (a + (x - a) * t)
    have hH_cont : ContinuousOn H (Icc a b) := by
      let bound : ℝ → ℝ := fun t ↦ (CM * Cf) * ((t - 0) ^ ((1 : ℝ) - 1) * (1 - t) ^ ((p + 1) - 1))
      have hbound_int : IntegrableOn bound (Ioo 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegrable_sub_rpow_mul_sub_rpow zero_lt_one (by linarith)
            zero_le_one)).const_mul _
      refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · intro x hx
        have h1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ p) (Ioo 0 1) :=
          (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
            Or.inl (sub_pos.mpr ht.2).ne'
        have hm2 : ContinuousOn (fun t : ℝ ↦ (x - a) * (1 - t)) (Ioo 0 1) :=
          continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
        have h2 : ContinuousOn (fun t : ℝ ↦ gM ((x - a) * (1 - t))) (Ioo 0 1) :=
          hgM.comp hm2 fun t (ht : t ∈ Ioo 0 1) ↦
            ⟨by nlinarith [hx.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
        have hm3 : ContinuousOn (fun t : ℝ ↦ a + (x - a) * t) (Ioo 0 1) :=
          continuousOn_const.add (continuousOn_const.mul continuousOn_id)
        have h3 : ContinuousOn (fun t : ℝ ↦ f (a + (x - a) * t)) (Ioo 0 1) :=
          hf.comp hm3 fun t (ht : t ∈ Ioo 0 1) ↦
            ⟨by nlinarith [hx.1, ht.1], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
        exact ((h1.mul h2).smul h3).aestronglyMeasurable measurableSet_Ioo
      · intro x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
        have hb1 : |gM ((x - a) * (1 - t))| ≤ CM := by
          simpa [Real.norm_eq_abs] using hCM _ ⟨by nlinarith, by nlinarith [hx.2, ht.1]⟩
        have hb2 : ‖f (a + (x - a) * t)‖ ≤ Cf :=
          hCf _ ⟨by nlinarith [ht.1], by nlinarith [hx.2, ht.2]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1t.le _)]
        dsimp only [bound]
        rw [sub_zero, sub_self, Real.rpow_zero, one_mul, show p + 1 - 1 = p by ring]
        calc (1 - t) ^ p * |gM ((x - a) * (1 - t))| * ‖f (a + (x - a) * t)‖
            ≤ (1 - t) ^ p * CM * Cf := by gcongr
          _ = CM * Cf * (1 - t) ^ p := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hm1 : ContinuousOn (fun x : ℝ ↦ (x - a) * (1 - t)) (Icc a b) :=
          (continuousOn_id.sub continuousOn_const).mul continuousOn_const
        have h1 : ContinuousOn (fun x : ℝ ↦ (1 - t) ^ p * gM ((x - a) * (1 - t))) (Icc a b) :=
          continuousOn_const.mul (hgM.comp hm1 fun x (hx : x ∈ Icc a b) ↦
            ⟨by nlinarith [hx.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩)
        have hm2 : ContinuousOn (fun x : ℝ ↦ a + (x - a) * t) (Icc a b) :=
          continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
        have h2 : ContinuousOn (fun x : ℝ ↦ f (a + (x - a) * t)) (Icc a b) :=
          hf.comp hm2 fun x (hx : x ∈ Icc a b) ↦
            ⟨by nlinarith [hx.1, ht.1], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
        exact h1.smul h2
    have hprod_cont : ContinuousOn (fun x : ℝ ↦ (x - a) ^ (p + 1) • H x) (Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by linarith)).smul
        hH_cont
    refine hprod_cont.congr fun x hx ↦ ?_
    rcases hx.1.eq_or_lt with rfl | hxa_lt
    · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · have hxa : 0 < x - a := sub_pos.mpr hxa_lt
      rw [leftGFI_apply]
      have hsub := intervalIntegral.integral_comp_mul_add (f := fun u ↦ M (x - u) • f u)
        (a := (0 : ℝ)) (b := 1) (c := x - a) (d := a) hxa.ne'
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
      have hEq := congrArg ((x - a) • ·) hsub
      rw [smul_smul, mul_inv_cancel₀ hxa.ne', one_smul] at hEq
      rw [← hEq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      dsimp only [H]
      rw [← integral_smul, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have harg1 : x - ((x - a) * t + a) = (x - a) * (1 - t) := by ring
      have harg3 : (x - a) * t + a = a + (x - a) * t := by ring
      have hmem1 : x - ((x - a) * t + a) ∈ Ioc 0 (b - a) :=
        ⟨by rw [harg1]; positivity, by rw [harg1]; nlinarith [hx.2, ht.1]⟩
      rw [hMg _ hmem1, sub_zero, harg1, harg3, smul_eq_mul, Real.mul_rpow hxa.le h1t.le,
        smul_smul, smul_smul]
      congr 1
      rw [Real.rpow_add hxa, Real.rpow_one]; ring

/-- **Semigroup property of left-sided general fractional integrals** (Al-Refai and Luchko 2023):
for $M_1, M_2 \in C_{-1}(0, b - a]$ and $f \in C_{-1}(a, b]$,
$(I_{a+}^{(M_1)} I_{a+}^{(M_2)} f)(x) = (I_{a+}^{(M_1 * M_2)} f)(x)$ for all $x \in [a, b]$. -/
theorem leftGFI_leftGFI [CompleteSpace E] {M₁ M₂ : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hM₁ : MemLuchkoLeft 0 (b - a) M₁) (hM₂ : MemLuchkoLeft 0 (b - a) M₂)
    (hf : MemLuchkoLeft a b f) (hx : x ∈ Icc a b) :
    leftGFI M₁ a (leftGFI M₂ a f) x = leftGFI (laplaceConv M₁ M₂) a f x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · have hM₁_cont := hM₁.continuousOn_Ioc
    have hM₂_cont := hM₂.continuousOn_Ioc
    have hf_cont := hf.continuousOn_Ioc
    have ⟨p₁, hp₁, g₁, hg₁, hM₁g⟩ := hM₁
    have ⟨p₂, hp₂, g₂, hg₂, hM₂g⟩ := hM₂
    have ⟨q, hq, mf, hmf, hfm⟩ := hf
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hmf
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg (g₁ 0)).trans (hC₁ 0 ⟨le_rfl, by linarith [hx.2]⟩)
    have hC₂0 : 0 ≤ C₂ := (norm_nonneg (g₂ 0)).trans (hC₂ 0 ⟨le_rfl, by linarith [hx.2]⟩)
    have hCf0 : 0 ≤ Cf := (norm_nonneg (mf a)).trans (hCf a ⟨le_rfl, hax.le.trans hx.2⟩)
    let μ : Measure ℝ := volume.restrict (Ioo a x)
    let T : Set (ℝ × ℝ) := {p | p.2 < p.1}
    let F : ℝ → ℝ → E := fun s u ↦
      if u < s then (M₁ (x - s) * M₂ (s - u)) • f u else 0
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
      let S : Set (ℝ × ℝ) := (Ioo a x ×ˢ Ioo a x) ∩ T
      have hS_open : IsOpen S :=
        (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst)
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (M₁ (x - p.1) * M₂ (p.1 - p.2)) • f p.2) S := by
        have hm1 : ContinuousOn (fun p : ℝ × ℝ ↦ x - p.1) S :=
          continuousOn_const.sub continuousOn_fst
        have hm2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 - p.2) S :=
          continuousOn_fst.sub continuousOn_snd
        refine ((hM₁_cont.comp hm1 fun p (hp : p ∈ S) ↦
          ⟨sub_pos.mpr hp.1.1.2, by linarith [hp.1.1.1, hx.2]⟩).mul
          (hM₂_cont.comp hm2 fun p (hp : p ∈ S) ↦
            ⟨sub_pos.mpr hp.2, by linarith [hp.1.1.2, hp.1.2.1, hx.2]⟩)).smul
          (hf_cont.comp continuousOn_snd fun p (hp : p ∈ S) ↦
            ⟨hp.1.2.1, hp.1.2.2.le.trans hx.2⟩)
      have hind_meas : AEStronglyMeasurable
          (S.indicator fun p : ℝ × ℝ ↦ (M₁ (x - p.1) * M₂ (p.1 - p.2)) • f p.2) (μ.prod μ) := by
        have h1 : AEStronglyMeasurable
            (fun p : ℝ × ℝ ↦ (M₁ (x - p.1) * M₂ (p.1 - p.2)) • f p.2)
            ((μ.prod μ).restrict S) :=
          hcont.aestronglyMeasurable hS_open.measurableSet
        exact (aestronglyMeasurable_indicator_iff hS_open.measurableSet).mpr h1
      have hae : (S.indicator fun p : ℝ × ℝ ↦ (M₁ (x - p.1) * M₂ (p.1 - p.2)) • f p.2) =ᵐ[μ.prod μ]
          Function.uncurry F := by
        have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Ioo a x ×ˢ Ioo a x := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        filter_upwards [hmem] with p hp
        by_cases hpt : p.2 < p.1
        · have hpS : p ∈ S := ⟨hp, hpt⟩
          simp [Function.uncurry, F, Set.indicator_of_mem hpS, hpt]
        · have hpS : p ∉ S := fun h ↦ hpt h.2
          simp [Function.uncurry, F, Set.indicator_of_notMem hpS, hpt]
      exact hind_meas.congr hae
    have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
      rw [integrable_prod_iff hF_meas]
      have hinner_bound : ∀ s ∈ Ioo a x,
          Integrable (fun u ↦ F s u) μ ∧
          ∫ u, ‖F s u‖ ∂μ ≤
            (C₁ * C₂ * Cf * (Real.Gamma (p₂ + 1) * Real.Gamma (q + 1) /
              Real.Gamma (p₂ + q + 2))) *
            ((s - a) ^ (p₂ + q + 1) * (x - s) ^ p₁) := fun s hs ↦ by
        have hsa : 0 < s - a := sub_pos.mpr hs.1
        have hxs : 0 < x - s := sub_pos.mpr hs.2
        have hslice_eq : (fun u ↦ F s u) =
            (Iio s).indicator (fun u ↦ (M₁ (x - s) * M₂ (s - u)) • f u) := by
          ext u; by_cases h : u < s <;> simp [F, Set.indicator, h]
        have hsub : Ioo a x ∩ Iio s = Ioo a s := by
          ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩
        have hsub_int : IntegrableOn (fun u ↦ (M₁ (x - s) * M₂ (s - u)) • f u) (Ioo a s) := by
          have hi := intervalIntegrable_leftGFI (M := M₂) (a := a) (b := b) (x := s) hM₂ hf
            ⟨hs.1.le, hs.2.le.trans hx.2⟩
          have hi' : IntegrableOn (fun u ↦ M₁ (x - s) • (M₂ (s - u) • f u)) (Ioo a s) :=
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp hi).smul (M₁ (x - s))
          exact hi'.congr_fun (fun u _ ↦ by dsimp only; rw [smul_smul]) measurableSet_Ioo
        have hint_s : Integrable (fun u ↦ F s u) μ := by
          rw [hslice_eq, integrable_indicator_iff measurableSet_Iio]
          change Integrable _ ((volume.restrict (Ioo a x)).restrict (Iio s))
          rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, hsub]
          exact hsub_int
        refine ⟨hint_s, ?_⟩
        have hnorm_eq : ∫ u, ‖F s u‖ ∂μ =
            ∫ u in Ioo a s, ‖(M₁ (x - s) * M₂ (s - u)) • f u‖ := by
          have hnorm_slice : (fun u ↦ ‖F s u‖) =
              (Iio s).indicator (fun u ↦ ‖(M₁ (x - s) * M₂ (s - u)) • f u‖) := by
            ext u; rw [congrFun hslice_eq u, norm_indicator_eq_indicator_norm]
          rw [hnorm_slice, integral_indicator measurableSet_Iio]
          change ∫ u, _ ∂((volume.restrict (Ioo a x)).restrict (Iio s)) = _
          rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, hsub]
        rw [hnorm_eq]
        have hbeta_val : ∫ u in Ioo a s, (u - a) ^ q * (s - u) ^ p₂ =
            (Real.Gamma (p₂ + 1) * Real.Gamma (q + 1) / Real.Gamma (p₂ + q + 2)) *
              (s - a) ^ (p₂ + q + 1) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
          have hch := intervalIntegral.integral_comp_mul_add
            (f := fun u : ℝ ↦ (u - a) ^ q * (s - u) ^ p₂) (a := 0) (b := 1)
            (c := s - a) (d := a) hsa.ne'
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hch
          have hEq := congrArg ((s - a) * ·) hch
          rw [← mul_assoc, mul_inv_cancel₀ hsa.ne', one_mul] at hEq
          rw [← hEq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          have hcongr : EqOn (fun t : ℝ ↦ ((s - a) * t + a - a) ^ q * (s - ((s - a) * t + a)) ^ p₂)
              (fun t : ℝ ↦ (s - a) ^ (p₂ + q) * (t ^ q * (1 - t) ^ p₂)) (Ioo 0 1) := fun t ht ↦ by
            dsimp only
            rw [show (s - a) * t + a - a = (s - a) * t by ring,
              show s - ((s - a) * t + a) = (s - a) * (1 - t) by ring,
              Real.mul_rpow hsa.le ht.1.le, Real.mul_rpow hsa.le (sub_pos.mpr ht.2).le,
              Real.rpow_add hsa]; ring
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
          have hb := TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < q + 1)
            (by linarith : 0 < p₂ + 1)
          rw [ProbabilityTheory.beta] at hb
          simp only [add_sub_cancel_right] at hb
          rw [hb, show q + 1 + (p₂ + 1) = p₂ + q + 2 by ring,
            show (s - a) * ((s - a) ^ (p₂ + q) * (Real.Gamma (q + 1) * Real.Gamma (p₂ + 1) /
              Real.Gamma (p₂ + q + 2))) =
              (Real.Gamma (p₂ + 1) * Real.Gamma (q + 1) / Real.Gamma (p₂ + q + 2)) *
                ((s - a) ^ (p₂ + q) * (s - a) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hsa]
        have hdom_s : IntegrableOn (fun u : ℝ ↦ (C₁ * C₂ * Cf * (x - s) ^ p₁) *
            ((u - a) ^ q * (s - u) ^ p₂)) (Ioo a s) := by
          have hi : IntegrableOn (fun u : ℝ ↦ (C₁ * C₂ * Cf * (x - s) ^ p₁) *
              ((u - a) ^ (q + 1 - 1) * (s - u) ^ (p₂ + 1 - 1))) (Ioo a s) :=
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp
              (intervalIntegrable_sub_rpow_mul_sub_rpow (a := a) (x := s) (by linarith : 0 < q + 1)
                (by linarith : 0 < p₂ + 1) hs.1.le)).const_mul _
          exact hi.congr_fun (fun u _ ↦ by simp only [add_sub_cancel_right]) measurableSet_Ioo
        have hle : ∫ u in Ioo a s, ‖(M₁ (x - s) * M₂ (s - u)) • f u‖ ≤
            ∫ u in Ioo a s, (C₁ * C₂ * Cf * (x - s) ^ p₁) * ((u - a) ^ q * (s - u) ^ p₂) := by
          refine setIntegral_mono_on hsub_int.norm hdom_s measurableSet_Ioo fun u hu ↦ ?_
          have hsu : 0 < s - u := sub_pos.mpr hu.2
          have hua : 0 < u - a := sub_pos.mpr hu.1
          rw [hM₁g (x - s) ⟨hxs, by linarith [hs.1, hx.2]⟩,
            hM₂g (s - u) ⟨hsu, by linarith [hu.1, hs.2, hx.2]⟩,
            hfm u ⟨hu.1, (hu.2.trans hs.2).le.trans hx.2⟩, sub_zero, sub_zero, smul_eq_mul,
            smul_eq_mul, smul_smul, norm_smul, norm_mul, norm_mul, norm_mul, norm_mul,
            Real.norm_of_nonneg (Real.rpow_nonneg hxs.le _),
            Real.norm_of_nonneg (Real.rpow_nonneg hsu.le _),
            Real.norm_of_nonneg (Real.rpow_nonneg hua.le _), Real.norm_eq_abs, Real.norm_eq_abs]
          have hb1 : |g₁ (x - s)| ≤ C₁ := by
            simpa [Real.norm_eq_abs] using hC₁ _ ⟨hxs.le, by linarith [hs.1, hx.2]⟩
          have hb2 : |g₂ (s - u)| ≤ C₂ := by
            simpa [Real.norm_eq_abs] using hC₂ _ ⟨hsu.le, by linarith [hu.1, hs.2, hx.2]⟩
          have hb3 : ‖mf u‖ ≤ Cf := hCf _ ⟨hu.1.le, (hu.2.trans hs.2).le.trans hx.2⟩
          calc (x - s) ^ p₁ * |g₁ (x - s)| * ((s - u) ^ p₂ * |g₂ (s - u)|) *
                (u - a) ^ q * ‖mf u‖
              ≤ (x - s) ^ p₁ * C₁ * ((s - u) ^ p₂ * C₂) * (u - a) ^ q * Cf := by gcongr
            _ = C₁ * C₂ * Cf * (x - s) ^ p₁ * ((u - a) ^ q * (s - u) ^ p₂) := by ring
        calc ∫ u in Ioo a s, ‖(M₁ (x - s) * M₂ (s - u)) • f u‖
            ≤ ∫ u in Ioo a s, (C₁ * C₂ * Cf * (x - s) ^ p₁) * ((u - a) ^ q * (s - u) ^ p₂) := hle
          _ = (C₁ * C₂ * Cf * (x - s) ^ p₁) * ∫ u in Ioo a s, (u - a) ^ q * (s - u) ^ p₂ :=
              integral_const_mul _ _
          _ = (C₁ * C₂ * Cf * (Real.Gamma (p₂ + 1) * Real.Gamma (q + 1) /
                Real.Gamma (p₂ + q + 2))) * ((s - a) ^ (p₂ + q + 1) * (x - s) ^ p₁) := by
              rw [hbeta_val]; ring
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hinner_bound s hs).1
      · have houter_dom : Integrable
            (fun s : ℝ ↦ (C₁ * C₂ * Cf * (Real.Gamma (p₂ + 1) * Real.Gamma (q + 1) /
              Real.Gamma (p₂ + q + 2))) * ((s - a) ^ (p₂ + q + 1) * (x - s) ^ p₁)) μ := by
          have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp
            (intervalIntegrable_sub_rpow_mul_sub_rpow (a := a) (x := x)
              (by linarith : 0 < p₂ + q + 2) (by linarith : 0 < p₁ + 1) hax.le)
          simpa only [show p₂ + q + 2 - 1 = p₂ + q + 1 by ring, add_sub_cancel_right] using
            hi.const_mul _
        refine houter_dom.mono' hF_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (hinner_bound s hs).2
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have hlhs : ∫ s, ∫ u, F s u ∂μ ∂μ = leftGFI M₁ a (leftGFI M₂ a f) x := by
      rw [leftGFI_apply, intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo a x ∩ Iio s = Ioo a s := by
        ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩
      have hslice : (fun u ↦ F s u) =
          (Iio s).indicator (fun u ↦ (M₁ (x - s) * M₂ (s - u)) • f u) := by
        ext u; by_cases h : u < s <;> simp [F, Set.indicator, h]
      rw [hslice, integral_indicator measurableSet_Iio]
      change ∫ u, _ ∂((volume.restrict (Ioo a x)).restrict (Iio s)) = _
      rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, hsub]
      simp_rw [mul_smul]
      rw [integral_smul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le,
        leftGFI_apply]
    have hrhs : ∫ u, ∫ s, F s u ∂μ ∂μ = leftGFI (laplaceConv M₁ M₂) a f x := by
      rw [leftGFI_apply, intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hsub : Ioo a x ∩ Ioi u = Ioo u x := by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩
      have hslice : (fun s ↦ F s u) =
          (Ioi u).indicator (fun s ↦ (M₁ (x - s) * M₂ (s - u)) • f u) := by
        ext s; by_cases h : u < s <;> simp [F, Set.indicator, h]
      rw [hslice, integral_indicator measurableSet_Ioi]
      change ∫ s, _ ∂((volume.restrict (Ioo a x)).restrict (Ioi u)) = _
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, hsub,
        integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.2.le]
      congr 1
      rw [laplaceConv_apply]
      have hsh := intervalIntegral.integral_comp_sub_right
        (fun τ ↦ M₁ ((x - u) - τ) * M₂ τ) u (a := u) (b := x)
      simpa [sub_self, show ∀ s : ℝ, x - u - (s - u) = x - s by intro s; ring] using hsh
    rw [← hlhs, hswap, hrhs]

/-- **Semigroup property of right-sided general fractional integrals**:
$(I_{b-}^{(M_1)} I_{b-}^{(M_2)} f)(x) = (I_{b-}^{(M_1 * M_2)} f)(x)$ for $x \in [a, b]$. -/
theorem rightGFI_rightGFI [CompleteSpace E] {M₁ M₂ : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hM₁ : MemLuchkoLeft 0 (b - a) M₁) (hM₂ : MemLuchkoLeft 0 (b - a) M₂)
    (hf : MemLuchkoRight a b f) (hx : x ∈ Icc a b) :
    rightGFI M₁ b (rightGFI M₂ b f) x = rightGFI (laplaceConv M₁ M₂) b f x := by
  have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rightGFI_eq_leftGFI_rev M₁ a b, rightGFI_eq_leftGFI_rev (laplaceConv M₁ M₂) a b]
  have hinner : (fun t ↦ rightGFI M₂ b f (a + b - t)) =
      leftGFI M₂ a (fun t ↦ f (a + b - t)) := by
    ext t
    rw [rightGFI_eq_leftGFI_rev M₂ a b, show a + b - (a + b - t) = t by ring]
  rw [hinner]
  exact leftGFI_leftGFI hM₁ hM₂ (memLuchkoRight_iff_rev.mp hf) hx'

/-- Integral representation of $I_{a+}^{(K)} f$ for $f \in C^1_{-1}(a, b]$:
$(I_{a+}^{(K)} f)(x) = \int_a^x \bigl((D_{a+}^{(K),*} f)(t) + K(t - a) \bullet f(a)\bigr)
\,\mathrm{d}t$. -/
theorem leftGFI_eq_integral_leftGFDCaputo_add [CompleteSpace E] {K : ℝ → ℝ} {a b x : ℝ}
    {f : ℝ → E} (hK : MemLuchkoLeft 0 (b - a) K) (hf : MemLuchkoC1Left a b f) (hx : x ∈ Icc a b) :
    leftGFI K a f x = ∫ t in a..x, (leftGFDCaputo K a f t + K (t - a) • f a) := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · have ⟨_, _, p, hp, v, hv, hfv⟩ := hf
    let g : ℝ → E := fun u ↦ (u - a) ^ p • v u
    have hg_mem : MemLuchkoLeft a b g := ⟨p, hp, v, hv, fun _ _ ↦ rfl⟩
    have hf_eq : EqOn f (fun u ↦ f a + leftGFI (fun _ ↦ (1 : ℝ)) a g u) (Ioo a x) := fun u hu ↦ by
      have hu' : u ∈ Icc a b := ⟨hu.1.le, hu.2.le.trans hx.2⟩
      have hftc := hf.integral_deriv_eq_sub hu'
      have hcongr : ∫ s in a..u, deriv f s = ∫ s in a..u, g s := by
        rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          hfv s ⟨hs.1, (hs.2.trans hu.2).trans_le hx.2⟩
      dsimp only
      rw [leftGFI_one, ← hcongr, hftc, add_sub_cancel]
    rw [leftGFI_congr hax.le hf_eq, leftGFI_apply]
    have h1_mem : MemLuchkoLeft 0 (b - a) (fun _ : ℝ ↦ (1 : ℝ)) := MemLuchkoLeft.const 0 (b - a) 1
    have hint1 : IntervalIntegrable (fun u ↦ K (x - u) • f a) volume a x :=
      intervalIntegrable_leftGFI hK (MemLuchkoLeft.const a b (f a)) hx
    have hint2 : IntervalIntegrable (fun u ↦ K (x - u) • leftGFI (fun _ ↦ 1) a g u) volume a x :=
      intervalIntegrable_leftGFI hK (memLuchkoLeft_leftGFI h1_mem hg_mem) hx
    have hadd : (fun u ↦ K (x - u) • (f a + leftGFI (fun _ ↦ (1 : ℝ)) a g u)) =
        fun u ↦ K (x - u) • f a + K (x - u) • leftGFI (fun _ ↦ (1 : ℝ)) a g u := by
      ext u; exact smul_add _ _ _
    rw [hadd, intervalIntegral.integral_add hint1 hint2]
    have hterm1 : ∫ u in a..x, K (x - u) • f a = ∫ t in a..x, K (t - a) • f a := by
      have hrev := intervalIntegral.integral_comp_sub_left (fun u ↦ K (x - u) • f a) (a + x)
        (a := a) (b := x)
      rw [show a + x - x = a by ring, show a + x - a = x by ring] at hrev
      rw [← hrev]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show x - (a + x - t) = t - a by ring]
    have hterm2 : ∫ u in a..x, K (x - u) • leftGFI (fun _ ↦ (1 : ℝ)) a g u =
        ∫ t in a..x, leftGFDCaputo K a f t := by
      rw [← leftGFI_apply, leftGFI_leftGFI hK h1_mem hg_mem hx]
      have hcomm : leftGFI (laplaceConv K (fun _ ↦ 1)) a g x =
          leftGFI (laplaceConv (fun _ ↦ 1) K) a g x := by
        simp_rw [leftGFI_apply, laplaceConv_comm K (fun _ ↦ 1)]
      rw [hcomm, ← leftGFI_leftGFI h1_mem hK hg_mem hx, leftGFI_one]
      rw [intervalIntegral.integral_of_le hax.le, intervalIntegral.integral_of_le hax.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [leftGFI_apply, leftGFDCaputo_apply, intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hfv u ⟨hu.1, (hu.2.trans ht.2).trans_le hx.2⟩]
    have hKg_mem : MemLuchkoLeft a b (leftGFI K a g) := memLuchkoLeft_leftGFI hK hg_mem
    have hKa_mem : MemLuchkoLeft a b (fun t ↦ K (t - a) • f a) := memLuchkoLeft_shift_smul (f a) hK
    have hint_cap : IntervalIntegrable (leftGFDCaputo K a f) volume a x := by
      refine (hKg_mem.intervalIntegrable hx).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (uIoc a x), leftGFI K a g t = leftGFDCaputo K a f t
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ t ∂volume, t ≠ x := by simp [ae_iff]
      filter_upwards [hne] with t htx ht
      rw [uIoc_of_le hax.le] at ht
      have ht_lt : t < x := lt_of_le_of_ne ht.2 htx
      rw [leftGFI_apply, leftGFDCaputo_apply, intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hfv u ⟨hu.1, (hu.2.trans ht_lt).trans_le hx.2⟩]
    rw [hterm1, hterm2, add_comm, ← intervalIntegral.integral_add hint_cap
      (hKa_mem.intervalIntegrable hx)]

/-- **Relation between left-sided RL and Caputo GFDs** (Al-Refai and Luchko 2023, Prop. 4):
for $K \in C_{-1}(0, b - a]$, $f \in C^1_{-1}(a, b]$, and $x \in (a, b)$,
$(D_{a+}^{(K)} f)(x) = (D_{a+}^{(K),*} f)(x) + K(x - a) \bullet f(a)$. -/
theorem leftGFDRL_eq_leftGFDCaputo_add [CompleteSpace E] {K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hK : MemLuchkoLeft 0 (b - a) K) (hf : MemLuchkoC1Left a b f) (hx : x ∈ Ioo a b) :
    leftGFDRL K a f x = leftGFDCaputo K a f x + K (x - a) • f a := by
  have ⟨_, _, p, hp, v, hv, hfv⟩ := hf
  let g : ℝ → E := fun u ↦ (u - a) ^ p • v u
  have hg_mem : MemLuchkoLeft a b g := ⟨p, hp, v, hv, fun _ _ ↦ rfl⟩
  let G : ℝ → E := fun t ↦ leftGFI K a g t + K (t - a) • f a
  have hG_mem : MemLuchkoLeft a b G :=
    (memLuchkoLeft_leftGFI hK hg_mem).add (memLuchkoLeft_shift_smul (f a) hK)
  have hG_cont : ContinuousAt G x :=
    hG_mem.continuousOn_Ioc.continuousAt (Ioc_mem_nhds hx.1 hx.2)
  have hG_int : IntervalIntegrable G volume a x :=
    hG_mem.intervalIntegrable (Ioo_subset_Icc_self hx)
  have hG_nhds : (leftGFI K a f) =ᶠ[𝓝 x] (fun y ↦ ∫ t in a..y, G t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [leftGFI_eq_integral_leftGFDCaputo_add hK hf (Ioo_subset_Icc_self hy),
      intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [G]
    congr 1
    rw [leftGFDCaputo_apply, leftGFI_apply, intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [hfv u ⟨hu.1, (hu.2.trans ht.2).trans hy.2⟩]
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, G t) (G x) x :=
    intervalIntegral.integral_hasDerivAt_right hG_int
      ((hG_mem.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter
        isOpen_Ioo x hx) hG_cont
  rw [leftGFDRL_apply, hG_nhds.deriv_eq, hderiv.deriv]
  dsimp only [G]
  congr 1
  rw [leftGFI_apply, leftGFDCaputo_apply, intervalIntegral.integral_of_le hx.1.le,
    intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [hfv u ⟨hu.1, hu.2.trans hx.2⟩]

/-- **Relation between right-sided RL and Caputo GFDs**:
for $K \in C_{-1}(0, b - a]$, $f \in C^1_{-1}[a, b)$, and $x \in (a, b)$,
$(D_{b-}^{(K)} f)(x) = (D_{b-}^{(K),*} f)(x) + K(b - x) \bullet f(b)$. -/
theorem rightGFDRL_eq_rightGFDCaputo_add [CompleteSpace E] {K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hK : MemLuchkoLeft 0 (b - a) K) (hf : MemLuchkoC1Right a b f) (hx : x ∈ Ioo a b) :
    rightGFDRL K b f x = rightGFDCaputo K b f x + K (b - x) • f b := by
  have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rightGFDRL_eq_leftGFDRL_rev K a b,
    leftGFDRL_eq_leftGFDCaputo_add hK (memLuchkoC1Right_iff_rev.mp hf) hx',
    ← rightGFDCaputo_eq_leftGFDCaputo_rev hx.2.le (fun u hu ↦ hf.2.1 u ⟨hx.1.trans hu.1, hu.2⟩),
    show a + b - x - a = b - x by ring, show a + b - a = b by ring]

/-- Regularity: if $M \in C_{-1}(0, b - a]$ and $f \in C^1_{-1}(a, b]$, then
$I_{a+}^{(M)} f \in C^1_{-1}(a, b]$. -/
theorem memLuchkoC1Left_leftGFI [CompleteSpace E] {M : ℝ → ℝ} {a b : ℝ} {f : ℝ → E}
    (hM : MemLuchkoLeft 0 (b - a) M) (hf : MemLuchkoC1Left a b f) :
    MemLuchkoC1Left a b (leftGFI M a f) := by
  have ⟨hcont, _, p, hp, v, hv, hfv⟩ := hf
  let g : ℝ → E := fun u ↦ (u - a) ^ p • v u
  have hg_mem : MemLuchkoLeft a b g := ⟨p, hp, v, hv, fun _ _ ↦ rfl⟩
  let G : ℝ → E := fun t ↦ leftGFI M a g t + M (t - a) • f a
  have hG_mem : MemLuchkoLeft a b G :=
    (memLuchkoLeft_leftGFI hM hg_mem).add (memLuchkoLeft_shift_smul (f a) hM)
  have hhasDeriv : ∀ x ∈ Ioo a b, HasDerivAt (leftGFI M a f) (G x) x := fun x hx ↦ by
    have hG_cont : ContinuousAt G x :=
      hG_mem.continuousOn_Ioc.continuousAt (Ioc_mem_nhds hx.1 hx.2)
    have hG_nhds : (leftGFI M a f) =ᶠ[𝓝 x] (fun y ↦ ∫ t in a..y, G t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [leftGFI_eq_integral_leftGFDCaputo_add hM hf (Ioo_subset_Icc_self hy),
        intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [G]
      congr 1
      rw [leftGFDCaputo_apply, leftGFI_apply, intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hfv u ⟨hu.1, (hu.2.trans ht.2).trans hy.2⟩]
    have hd : HasDerivAt (fun y ↦ ∫ t in a..y, G t) (G x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hG_mem.intervalIntegrable (Ioo_subset_Icc_self hx))
        ((hG_mem.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter
          isOpen_Ioo x hx) hG_cont
    exact hd.congr_of_eventuallyEq hG_nhds
  obtain ⟨r, hr, mG, hmG, hGm⟩ := hG_mem
  refine ⟨continuousOn_leftGFI_of_continuousOn hM hcont,
    fun x hx ↦ (hhasDeriv x hx).differentiableAt,
    r, hr, mG, hmG, fun x hx ↦ by rw [(hhasDeriv x hx).deriv, hGm x (Ioo_subset_Ioc_self hx)]⟩

/-- **First Fundamental Theorem of GFC (Riemann–Liouville, left-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C_{-1}(a, b]$, and $x \in (a, b)$,
$(D_{a+}^{(K)} I_{a+}^{(M)} f)(x) = f(x)$. -/
theorem leftGFDRL_leftGFI [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoLeft a b f) (hx : x ∈ Ioo a b) :
    leftGFDRL K a (leftGFI M a f) x = f x := by
  have heq : (leftGFI K a (leftGFI M a f)) =ᶠ[𝓝 x] (fun y ↦ ∫ u in a..y, f u) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [leftGFI_leftGFI hMK.2.1 hMK.1 hf (Ioo_subset_Icc_self hy), leftGFI_apply,
      intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hMK.2.2.symm (y - u) ⟨sub_pos.mpr hu.2, by linarith [hu.1, hy.2]⟩, one_smul]
  have hd : HasDerivAt (fun y ↦ ∫ u in a..y, f u) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (Ioo_subset_Icc_self hx))
      ((hf.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousOn_Ioc.continuousAt (Ioc_mem_nhds hx.1 hx.2))
  rw [leftGFDRL_apply, heq.deriv_eq, hd.deriv]

/-- **First Fundamental Theorem of GFC (Riemann–Liouville, right-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C_{-1}[a, b)$, and $x \in (a, b)$,
$(D_{b-}^{(K)} I_{b-}^{(M)} f)(x) = f(x)$. -/
theorem rightGFDRL_rightGFI [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoRight a b f) (hx : x ∈ Ioo a b) :
    rightGFDRL K b (rightGFI M b f) x = f x := by
  have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rightGFDRL_eq_leftGFDRL_rev K a b]
  have hinner : (fun t ↦ rightGFI M b f (a + b - t)) =
      leftGFI M a (fun t ↦ f (a + b - t)) := by
    ext t; rw [rightGFI_eq_leftGFI_rev M a b, show a + b - (a + b - t) = t by ring]
  rw [hinner, leftGFDRL_leftGFI hMK (memLuchkoRight_iff_rev.mp hf) hx',
    show a + b - (a + b - x) = x by ring]

/-- **First Fundamental Theorem of GFC (Caputo, left-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C^1_{-1}(a, b]$, and $x \in (a, b)$,
$(D_{a+}^{(K),*} I_{a+}^{(M)} f)(x) = f(x)$. -/
theorem leftGFDCaputo_leftGFI [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoC1Left a b f) (hx : x ∈ Ioo a b) :
    leftGFDCaputo K a (leftGFI M a f) x = f x := by
  have hrel := leftGFDRL_eq_leftGFDCaputo_add hMK.2.1 (memLuchkoC1Left_leftGFI hMK.1 hf) hx
  rw [leftGFI_same, smul_zero, add_zero] at hrel
  rw [← hrel, leftGFDRL_leftGFI hMK hf.to_memLuchkoLeft hx]

/-- **First Fundamental Theorem of GFC (Caputo, right-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C^1_{-1}[a, b)$, and $x \in (a, b)$,
$(D_{b-}^{(K),*} I_{b-}^{(M)} f)(x) = f(x)$. -/
theorem rightGFDCaputo_rightGFI [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoC1Right a b f) (hx : x ∈ Ioo a b) :
    rightGFDCaputo K b (rightGFI M b f) x = f x := by
  have hrel := rightGFDRL_eq_rightGFDCaputo_add hMK.2.1
    (memLuchkoC1Right_iff_rev.mpr <| by
      have hinner : (fun t ↦ rightGFI M b f (a + b - t)) =
          leftGFI M a (fun t ↦ f (a + b - t)) := by
        ext t; rw [rightGFI_eq_leftGFI_rev M a b, show a + b - (a + b - t) = t by ring]
      rw [hinner]
      exact memLuchkoC1Left_leftGFI hMK.1 (memLuchkoC1Right_iff_rev.mp hf)) hx
  rw [rightGFI_same, smul_zero, add_zero] at hrel
  rw [← hrel, rightGFDRL_rightGFI hMK hf.to_memLuchkoRight hx]

/-- **Second Fundamental Theorem of GFC (Caputo, left-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C^1_{-1}(a, b]$, and $x \in [a, b]$,
$(I_{a+}^{(M)} D_{a+}^{(K),*} f)(x) = f(x) - f(a)$. -/
theorem leftGFI_leftGFDCaputo [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoC1Left a b f) (hx : x ∈ Icc a b) :
    leftGFI M a (leftGFDCaputo K a f) x = f x - f a := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · have ⟨_, _, p, hp, v, hv, hfv⟩ := hf
    let g : ℝ → E := fun u ↦ (u - a) ^ p • v u
    have hg_mem : MemLuchkoLeft a b g := ⟨p, hp, v, hv, fun _ _ ↦ rfl⟩
    have hcongr_cap : EqOn (leftGFDCaputo K a f) (leftGFI K a g) (Ioo a x) := fun t ht ↦ by
      rw [leftGFDCaputo_apply, leftGFI_apply, intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hfv u ⟨hu.1, (hu.2.trans ht.2).trans_le hx.2⟩]
    rw [leftGFI_congr hax.le hcongr_cap, leftGFI_leftGFI hMK.1 hMK.2.1 hg_mem hx, leftGFI_apply,
      intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
    have hsonin : EqOn (fun u ↦ laplaceConv M K (x - u) • g u) (deriv f) (Ioo a x) := fun u hu ↦ by
      dsimp only
      rw [hMK.2.2 (x - u) ⟨sub_pos.mpr hu.2, by linarith [hu.1, hx.2]⟩, one_smul,
        hfv u ⟨hu.1, hu.2.trans_le hx.2⟩]
    rw [setIntegral_congr_fun measurableSet_Ioo hsonin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hax.le]
    exact hf.integral_deriv_eq_sub hx

/-- **Second Fundamental Theorem of GFC (Caputo, right-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C^1_{-1}[a, b)$, and $x \in [a, b]$,
$(I_{b-}^{(M)} D_{b-}^{(K),*} f)(x) = f(x) - f(b)$. -/
theorem rightGFI_rightGFDCaputo [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoC1Right a b f) (hx : x ∈ Icc a b) :
    rightGFI M b (rightGFDCaputo K b f) x = f x - f b := by
  have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rightGFI_eq_leftGFI_rev M a b]
  have hcongr : EqOn (fun t ↦ rightGFDCaputo K b f (a + b - t))
      (leftGFDCaputo K a (fun t ↦ f (a + b - t))) (Ioo a (a + b - x)) := fun t ht ↦ by
    have ht' : a + b - t ∈ Ioo x b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    dsimp only
    rw [rightGFDCaputo_eq_leftGFDCaputo_rev ht'.2.le
      (fun u hu ↦ hf.2.1 u ⟨(hx.1.trans_lt ht'.1).trans hu.1, hu.2⟩),
      show a + b - (a + b - t) = t by ring]
  rw [leftGFI_congr hx'.1 hcongr,
    leftGFI_leftGFDCaputo hMK (memLuchkoC1Right_iff_rev.mp hf) hx',
    show a + b - (a + b - x) = x by ring, show a + b - a = b by ring]

/-- **Second Fundamental Theorem of GFC (Riemann–Liouville, left-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C^1_{-1}(a, b]$, and $x \in (a, b]$,
$(I_{a+}^{(M)} D_{a+}^{(K)} f)(x) = f(x)$. -/
theorem leftGFI_leftGFDRL [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoC1Left a b f) (hx : x ∈ Ioc a b) :
    leftGFI M a (leftGFDRL K a f) x = f x := by
  have hcongr : EqOn (leftGFDRL K a f) (fun u ↦ leftGFDCaputo K a f u + K (u - a) • f a)
      (Ioo a x) := fun u hu ↦
    leftGFDRL_eq_leftGFDCaputo_add hMK.2.1 hf ⟨hu.1, hu.2.trans_le hx.2⟩
  rw [leftGFI_congr hx.1.le hcongr, leftGFI_apply]
  have ⟨_, _, p, hp, v, hv, hfv⟩ := hf
  let g : ℝ → E := fun u ↦ (u - a) ^ p • v u
  have hg_mem : MemLuchkoLeft a b g := ⟨p, hp, v, hv, fun _ _ ↦ rfl⟩
  have hKg_mem : MemLuchkoLeft a b (leftGFI K a g) := memLuchkoLeft_leftGFI hMK.2.1 hg_mem
  have hcap_int : IntervalIntegrable (fun u ↦ M (x - u) • leftGFDCaputo K a f u) volume a x := by
    have hi := intervalIntegrable_leftGFI hMK.1 hKg_mem (Ioc_subset_Icc_self hx)
    refine hi.congr_ae ?_
    change ∀ᵐ u ∂volume.restrict (uIoc a x),
      M (x - u) • leftGFI K a g u = M (x - u) • leftGFDCaputo K a f u
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ u ∂volume, u ≠ x := by simp [ae_iff]
    filter_upwards [hne] with u hux hu
    rw [uIoc_of_le hx.1.le] at hu
    have hu_lt : u < x := lt_of_le_of_ne hu.2 hux
    congr 1
    rw [leftGFI_apply, leftGFDCaputo_apply, intervalIntegral.integral_of_le hu.1.le,
      intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [hfv s ⟨hs.1, (hs.2.trans hu_lt).trans_le hx.2⟩]
  have hKa_int : IntervalIntegrable (fun u ↦ M (x - u) • (K (u - a) • f a)) volume a x :=
    intervalIntegrable_leftGFI hMK.1 (memLuchkoLeft_shift_smul (f a) hMK.2.1)
      (Ioc_subset_Icc_self hx)
  have hadd : (fun u ↦ M (x - u) • (leftGFDCaputo K a f u + K (u - a) • f a)) =
      fun u ↦ M (x - u) • leftGFDCaputo K a f u + M (x - u) • (K (u - a) • f a) := by
    ext u; exact smul_add _ _ _
  rw [hadd, intervalIntegral.integral_add hcap_int hKa_int, ← leftGFI_apply,
    leftGFI_leftGFDCaputo hMK hf (Ioc_subset_Icc_self hx)]
  have hterm2 : ∫ u in a..x, M (x - u) • (K (u - a) • f a) = f a := by
    simp_rw [smul_smul]
    rw [intervalIntegral.integral_smul_const]
    have hsh := intervalIntegral.integral_comp_sub_right
      (fun τ ↦ M ((x - a) - τ) * K τ) a (a := a) (b := x)
    simp only [sub_self, show ∀ u : ℝ, x - a - (u - a) = x - u by intro u; ring] at hsh
    rw [hsh, ← laplaceConv_apply, hMK.2.2 (x - a) ⟨sub_pos.mpr hx.1, sub_le_sub_right hx.2 a⟩,
      one_smul]
  rw [hterm2, sub_add_cancel]

/-- **Second Fundamental Theorem of GFC (Riemann–Liouville, right-sided)**:
for $(M, K) \in \mathcal{L}_1(0, b - a]$, $f \in C^1_{-1}[a, b)$, and $x \in [a, b)$,
$(I_{b-}^{(M)} D_{b-}^{(K)} f)(x) = f(x)$. -/
theorem rightGFI_rightGFDRL [CompleteSpace E] {M K : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hMK : IsLuchkoPairOn (b - a) M K) (hf : MemLuchkoC1Right a b f) (hx : x ∈ Ico a b) :
    rightGFI M b (rightGFDRL K b f) x = f x := by
  have hx' : a + b - x ∈ Ioc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rightGFI_eq_leftGFI_rev M a b]
  have hinner : (fun t ↦ rightGFDRL K b f (a + b - t)) =
      leftGFDRL K a (fun t ↦ f (a + b - t)) := by
    ext t; rw [rightGFDRL_eq_leftGFDRL_rev K a b, show a + b - (a + b - t) = t by ring]
  rw [hinner, leftGFI_leftGFDRL hMK (memLuchkoC1Right_iff_rev.mp hf) hx',
    show a + b - (a + b - x) = x by ring]

end FundamentalTheorems

end MeasureTheory
