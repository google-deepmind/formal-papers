module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Analysis.FunctionalSpaces.NormedZygmund

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zygmund Classes on the Real Line

This module develops the theory of the Zygmund class $\Lambda_*(\mathbb{R})$, the little Zygmund
class $\lambda_*(\mathbb{R})$, and the strongly little Zygmund class $\lambda_*^S(\mathbb{R})$
for real-valued functions on $\mathbb{R}$, specializing the normed-space Zygmund carriers from
`PaperLib.Analysis.FunctionalSpaces.NormedZygmund`, together with chord-deviation estimates,
dyadic slope and first-difference bounds, and smooth compactly supported multipliers.

## Main declarations

* `Real.secondDiff`, `Real.zygmundModulus`, `Real.zygmundSeminorm`: symmetric second difference
  $\Delta_h^2 f(x) = f(x + h) + f(x - h) - 2 f(x)$, local Zygmund modulus $\omega_f(r)$, and
  global Zygmund seminorm $\|f\|_{\Lambda_*}$ valued in $\mathbb{R}_{\ge 0}^\infty$.
* `Real.IsZygmundWith`, `Real.IsZygmund`, `Real.IsLittleZygmund`: quantitative and qualitative
  Zygmund and little Zygmund classes.
* `Real.asymSecondDiff`, `Real.IsStronglyLittleZygmund`: asymmetric second difference
  $E_f^{\lambda,\mu}(x, h)$ and the strongly little Zygmund class $\lambda_*^S(\mathbb{R})$.
* `Real.abs_sub_affine_le_of_secondDiff_le`, `Real.abs_sub_affine_le_zygmundModulus`,
  `Real.abs_asymSecondDiff_le_of_secondDiff_le`, `Real.abs_asymSecondDiff_le_zygmundModulus`,
  `Real.isLittleZygmund_iff_isStronglyLittleZygmund`: dyadic chord-deviation bound and the
  equivalence $\lambda_*(\mathbb{R}) = \lambda_*^S(\mathbb{R})$.
* `Real.abs_slope_dyadic_sub_le`, `Real.abs_sub_le_of_isZygmundWith_of_bounded`,
  `Real.abs_slope_sub_le_of_isZygmundWith`: dyadic slope comparison, $O(|h|\log(1/|h|))$
  first-difference bound for bounded Zygmund functions, and logarithmic slope comparison.
* `Real.isLittleZygmund_of_contDiff_two_bounded`,
  `Real.exists_zygmundSeminorm_mul_le_of_contDiff`: $C^2$ inclusion into $\lambda_*(\mathbb{R})$
  and boundedness of multiplication by compactly supported $C^2$ cutoffs on bounded Zygmund
  functions.
* `Real.isLittleZygmund_id`, `Real.isLittleZygmund_sin`, `Real.isZygmund_abs`,
  `Real.not_isLittleZygmund_abs`, `Real.not_isZygmund_sq`: nontrivial positive and negative
  witnesses separating $\lambda_*(\mathbb{R}) \subsetneq \Lambda_*(\mathbb{R}) \subsetneq
  C(\mathbb{R})$.
* `TauCeti.secondDiff_real_eq`, `TauCeti.eZygmundSeminorm_real_eq`,
  `TauCeti.isHomZygmund_real_iff`: compatibility bridges between `TauCeti` and `Real`.
-/

public section

namespace Real

open Filter Set
open scoped ENNReal Topology

/-! ### Symmetric second difference -/

/-- The symmetric second difference $\Delta_h^2 f(x) = f(x + h) + f(x - h) - 2 f(x)$. -/
def secondDiff (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  TauCeti.secondDiff f x h

/-- Definitional unfolding of `Real.secondDiff` as a function. -/
theorem secondDiff_def (f : ℝ → ℝ) :
    secondDiff f = fun x h ↦ f (x + h) + f (x - h) - 2 * f x := by rfl

/-- Pointwise evaluation formula for `Real.secondDiff`. -/
theorem secondDiff_apply (f : ℝ → ℝ) (x h : ℝ) :
    secondDiff f x h = f (x + h) + f (x - h) - 2 * f x := by rfl

@[simp, grind =]
theorem secondDiff_zero (f : ℝ → ℝ) (x : ℝ) : secondDiff f x 0 = 0 :=
  TauCeti.secondDiff_zero f x

@[simp, grind =]
theorem secondDiff_neg (f : ℝ → ℝ) (x h : ℝ) : secondDiff f x (-h) = secondDiff f x h :=
  TauCeti.secondDiff_neg f x h

@[simp]
theorem secondDiff_const (c x h : ℝ) : secondDiff (fun _ ↦ c) x h = 0 :=
  TauCeti.secondDiff_const c x h

theorem secondDiff_add (f g : ℝ → ℝ) (x h : ℝ) :
    secondDiff (fun t ↦ f t + g t) x h = secondDiff f x h + secondDiff g x h :=
  TauCeti.secondDiff_add f g x h

theorem secondDiff_sub (f g : ℝ → ℝ) (x h : ℝ) :
    secondDiff (fun t ↦ f t - g t) x h = secondDiff f x h - secondDiff g x h :=
  TauCeti.secondDiff_sub f g x h

theorem secondDiff_smul (c : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    secondDiff (fun t ↦ c * f t) x h = c * secondDiff f x h :=
  TauCeti.secondDiff_smul c f x h

@[simp]
theorem secondDiff_affine (a b x h : ℝ) : secondDiff (fun t ↦ a * t + b) x h = 0 := by
  simpa [secondDiff] using TauCeti.secondDiff_affineMap
    ⟨fun t : ℝ ↦ a * t + b, a • LinearMap.id, fun p v ↦ by simp; ring⟩ x h

theorem secondDiff_comp_affine (f : ℝ → ℝ) (a b x h : ℝ) :
    secondDiff (fun t ↦ f (a * t + b)) x h = secondDiff f (a * x + b) (a * h) := by
  simp only [secondDiff_apply]
  rw [show a * (x + h) + b = a * x + b + a * h by ring,
    show a * (x - h) + b = a * x + b - a * h by ring]

/-- Product rule for the symmetric second difference `Real.secondDiff`. -/
theorem secondDiff_mul (φ u : ℝ → ℝ) (x h : ℝ) :
    secondDiff (fun t ↦ φ t * u t) x h =
      φ x * secondDiff u x h + (φ (x + h) - φ x) * (u (x + h) - u x) +
        (φ (x - h) - φ x) * (u (x - h) - u x) + u x * secondDiff φ x h := by
  simp only [secondDiff_apply]; ring

private lemma abs_secondDiff_le_four_mul {f : ℝ → ℝ} {B : ℝ} (hB : ∀ y, |f y| ≤ B) (x h : ℝ) :
    |secondDiff f x h| ≤ 4 * B := by
  rw [secondDiff_apply]
  have h1 := abs_sub (f (x + h) + f (x - h)) (2 * f x)
  have h2 := abs_add_le (f (x + h)) (f (x - h))
  have h3 : |2 * f x| = 2 * |f x| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [hB (x + h), hB (x - h), hB x]

/-! ### Zygmund modulus and seminorm -/

/-- The local Zygmund modulus
$\omega_f(r) = \sup_{x \in \mathbb{R},\, 0 < h \le r} |\Delta_h^2 f(x)| / h$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def zygmundModulus (f : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (h : ℝ) (_ : 0 < h ∧ h ≤ r), ENNReal.ofReal (|secondDiff f x h| / h)

/-- Definitional unfolding of `Real.zygmundModulus`. -/
theorem zygmundModulus_def (f : ℝ → ℝ) (r : ℝ) :
    zygmundModulus f r =
      ⨆ (x : ℝ) (h : ℝ) (_ : 0 < h ∧ h ≤ r), ENNReal.ofReal (|secondDiff f x h| / h) := by rfl

private lemma ofReal_le_zygmundModulus {f : ℝ → ℝ} {r x h : ℝ} (hh : 0 < h) (hhr : h ≤ r) :
    ENNReal.ofReal (|secondDiff f x h| / h) ≤ zygmundModulus f r := by
  rw [zygmundModulus_def]
  exact le_iSup_of_le x <| le_iSup_of_le h <|
    le_iSup (fun _ : 0 < h ∧ h ≤ r ↦ ENNReal.ofReal (|secondDiff f x h| / h)) ⟨hh, hhr⟩

theorem zygmundModulus_le_iff {f : ℝ → ℝ} {r : ℝ} {c : ℝ≥0∞} :
    zygmundModulus f r ≤ c ↔
      ∀ x h : ℝ, 0 < h → h ≤ r → ENNReal.ofReal (|secondDiff f x h| / h) ≤ c := by
  simp only [zygmundModulus_def, iSup_le_iff, and_imp]

/-- Characterization of `zygmundModulus f r ≤ ENNReal.ofReal M` for `0 ≤ M`. -/
theorem zygmundModulus_le_ofReal_iff {f : ℝ → ℝ} {r M : ℝ} (hM : 0 ≤ M) :
    zygmundModulus f r ≤ ENNReal.ofReal M ↔
      ∀ x h : ℝ, 0 < h → h ≤ r → |secondDiff f x h| ≤ M * h := by
  rw [zygmundModulus_le_iff]
  exact ⟨fun H x h hh hr ↦ (div_le_iff₀ hh).mp ((ENNReal.ofReal_le_ofReal_iff hM).mp (H x h hh hr)),
    fun H x h hh hr ↦ ENNReal.ofReal_le_ofReal ((div_le_iff₀ hh).mpr (H x h hh hr))⟩

/-- The local Zygmund modulus `Real.zygmundModulus f` is monotone in the scale parameter `r`. -/
theorem zygmundModulus_mono (f : ℝ → ℝ) : Monotone (zygmundModulus f) := fun _ _ hr ↦
  zygmundModulus_le_iff.mpr fun _ _ hh h1 ↦ ofReal_le_zygmundModulus hh (h1.trans hr)

@[simp]
theorem zygmundModulus_of_nonpos (f : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) : zygmundModulus f r = 0 :=
  nonpos_iff_eq_zero.mp <| zygmundModulus_le_iff.mpr fun _ _ hh hhr ↦ by linarith

@[simp]
theorem zygmundModulus_const (c r : ℝ) : zygmundModulus (fun _ ↦ c) r = 0 :=
  nonpos_iff_eq_zero.mp <| zygmundModulus_le_iff.mpr fun _ _ _ _ ↦ by simp

private lemma ofReal_secondDiff_add_le (f g : ℝ → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (|secondDiff (fun t ↦ f t + g t) x h| / h) ≤
      ENNReal.ofReal (|secondDiff f x h| / h) + ENNReal.ofReal (|secondDiff g x h| / h) := by
  rw [← ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hh.le) (div_nonneg (abs_nonneg _) hh.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [secondDiff_add, ← add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) hh.le

theorem zygmundModulus_add_le (f g : ℝ → ℝ) (r : ℝ) :
    zygmundModulus (fun x ↦ f x + g x) r ≤ zygmundModulus f r + zygmundModulus g r :=
  zygmundModulus_le_iff.mpr fun x _ hh hhr ↦ (ofReal_secondDiff_add_le f g x hh).trans
    (add_le_add (ofReal_le_zygmundModulus hh hhr) (ofReal_le_zygmundModulus hh hhr))

theorem zygmundModulus_smul (c : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    zygmundModulus (fun x ↦ c * f x) r = ENNReal.ofReal |c| * zygmundModulus f r := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hca : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
    apply le_antisymm
    · refine zygmundModulus_le_iff.mpr fun x h hh hhr ↦ ?_
      rw [secondDiff_smul, abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c)]
      exact mul_le_mul_right (ofReal_le_zygmundModulus hh hhr) _
    · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hca) (Or.inl ENNReal.ofReal_ne_top)]
      refine zygmundModulus_le_iff.mpr fun x h hh hhr ↦ ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hca) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
        ← ENNReal.ofReal_mul (abs_nonneg c), ← mul_div_assoc, ← abs_mul, ← secondDiff_smul]
      exact ofReal_le_zygmundModulus hh hhr

/-- The global Zygmund seminorm
$\|f\|_{\Lambda_*} = \sup_{x \in \mathbb{R},\, h > 0} |\Delta_h^2 f(x)| / h$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def zygmundSeminorm (f : ℝ → ℝ) : ℝ≥0∞ :=
  TauCeti.eZygmundSeminorm f

/-- Definitional unfolding of `Real.zygmundSeminorm`. -/
theorem zygmundSeminorm_def (f : ℝ → ℝ) :
    zygmundSeminorm f =
      ⨆ (x : ℝ) (h : ℝ) (_ : 0 < h), ENNReal.ofReal (|secondDiff f x h| / h) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.eZygmundSeminorm_le_iff.mpr fun x h hh ↦ ?_
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · rw [← TauCeti.secondDiff_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hlt]
      exact le_iSup_of_le x <| le_iSup_of_le (-h) <|
        le_iSup (fun _ : 0 < -h ↦ ENNReal.ofReal (|secondDiff f x (-h)| / (-h)))
          (neg_pos.mpr hlt)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgt]
      exact le_iSup_of_le x <| le_iSup_of_le h <|
        le_iSup (fun _ : 0 < h ↦ ENNReal.ofReal (|secondDiff f x h| / h)) hgt
  · refine iSup₂_le fun x h ↦ iSup_le fun hh ↦ ?_
    have h1 := TauCeti.eZygmundSeminorm_le_iff.mp (le_refl (TauCeti.eZygmundSeminorm f))
      x h hh.ne'
    simpa only [secondDiff, zygmundSeminorm, Real.norm_eq_abs, abs_of_pos hh] using h1

theorem zygmundSeminorm_le_iff {f : ℝ → ℝ} {c : ℝ≥0∞} :
    zygmundSeminorm f ≤ c ↔ ∀ x h : ℝ, 0 < h → ENNReal.ofReal (|secondDiff f x h| / h) ≤ c := by
  simp only [zygmundSeminorm_def, iSup_le_iff]

/-- Characterization of `zygmundSeminorm f ≤ ENNReal.ofReal M` for `0 ≤ M`. -/
theorem zygmundSeminorm_le_ofReal_iff {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    zygmundSeminorm f ≤ ENNReal.ofReal M ↔ ∀ x h : ℝ, 0 < h → |secondDiff f x h| ≤ M * h := by
  rw [zygmundSeminorm, TauCeti.eZygmundSeminorm_le_ofReal_iff hM]
  refine ⟨fun H x h hh ↦ ?_, fun H x h ↦ ?_⟩
  · simpa only [secondDiff, Real.norm_eq_abs, abs_of_pos hh] using H x h
  · rcases lt_trichotomy h 0 with hlt | rfl | hgt
    · rw [← TauCeti.secondDiff_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hlt]
      exact H x (-h) (neg_pos.mpr hlt)
    · simp
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgt]
      exact H x h hgt

/-- The local Zygmund modulus at every scale is bounded by the global Zygmund seminorm. -/
theorem zygmundModulus_le_zygmundSeminorm (f : ℝ → ℝ) (r : ℝ) :
    zygmundModulus f r ≤ zygmundSeminorm f := by
  refine zygmundModulus_le_iff.mpr fun x h hh _ ↦ ?_
  have h1 := TauCeti.eZygmundSeminorm_le_iff.mp (le_refl (TauCeti.eZygmundSeminorm f))
    x h hh.ne'
  simpa only [secondDiff, zygmundSeminorm, Real.norm_eq_abs, abs_of_pos hh] using h1

@[simp]
theorem zygmundSeminorm_const (c : ℝ) : zygmundSeminorm (fun _ ↦ c) = 0 :=
  TauCeti.eZygmundSeminorm_const c

@[simp]
theorem zygmundSeminorm_affine (a b : ℝ) : zygmundSeminorm (fun x ↦ a * x + b) = 0 := by
  simpa [zygmundSeminorm] using TauCeti.eZygmundSeminorm_affineMap (E := ℝ) (F := ℝ)
    ⟨fun x : ℝ ↦ a * x + b, a • LinearMap.id, fun p v ↦ by simp; ring⟩

theorem zygmundSeminorm_add_le (f g : ℝ → ℝ) :
    zygmundSeminorm (fun x ↦ f x + g x) ≤ zygmundSeminorm f + zygmundSeminorm g :=
  TauCeti.eZygmundSeminorm_add_le f g

theorem zygmundSeminorm_smul (c : ℝ) (f : ℝ → ℝ) :
    zygmundSeminorm (fun x ↦ c * f x) = ENNReal.ofReal |c| * zygmundSeminorm f :=
  TauCeti.eZygmundSeminorm_smul c f

/-- Affine scaling law for the Zygmund seminorm: precomposing with `x ↦ a * x + b` (`a ≠ 0`)
multiplies the seminorm by `|a|`. -/
theorem zygmundSeminorm_comp_affine (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    zygmundSeminorm (fun x ↦ f (a * x + b)) = ENNReal.ofReal |a| * zygmundSeminorm f := by
  have hpt : ∀ (g : ℝ → ℝ) {y t : ℝ}, 0 < t →
      ENNReal.ofReal (|secondDiff g y t| / t) ≤ zygmundSeminorm g := fun g {y t} ht ↦ by
    rw [zygmundSeminorm_def]
    exact le_iSup_of_le y <| le_iSup_of_le t <|
      le_iSup (fun _ : 0 < t ↦ ENNReal.ofReal (|secondDiff g y t| / t)) ht
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hsd : ∀ y t : ℝ, |secondDiff f y (a * t)| = |secondDiff f y (|a| * t)| := fun y t ↦ by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [abs_of_neg hlt, neg_mul, secondDiff_neg]
    · rw [abs_of_pos hgt]
  have hca : ENNReal.ofReal |a| ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
  apply le_antisymm
  · refine zygmundSeminorm_le_iff.mpr fun x h hh ↦ ?_
    have h1 : |secondDiff (fun t ↦ f (a * t + b)) x h| / h =
        |a| * (|secondDiff f (a * x + b) (|a| * h)| / (|a| * h)) := by
      rw [secondDiff_comp_affine, hsd]; field_simp [ha_pos.ne', hh.ne']
    rw [h1, ENNReal.ofReal_mul ha_pos.le]
    exact mul_le_mul_right (hpt f (mul_pos ha_pos hh)) _
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hca) (Or.inl ENNReal.ofReal_ne_top)]
    refine zygmundSeminorm_le_iff.mpr fun y t ht ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hca) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ← ENNReal.ofReal_mul ha_pos.le]
    have heq : |a| * (|secondDiff f y t| / t) =
        |secondDiff (fun s ↦ f (a * s + b)) ((y - b) / a) (t / |a|)| / (t / |a|) := by
      rw [secondDiff_comp_affine, show a * ((y - b) / a) + b = y by field_simp [ha]; ring,
        hsd, mul_div_cancel₀ t ha_pos.ne']
      field_simp [ha_pos.ne', ht.ne']
    rw [heq]
    exact hpt (fun s ↦ f (a * s + b)) (div_pos ht ha_pos)

/-! ### Zygmund, little Zygmund, and strongly little Zygmund predicates -/

/-- A continuous function `f : ℝ → ℝ` belongs to the Zygmund class with constant `M ≥ 0` if
`|\Delta_h^2 f(x)| ≤ M * h` for all `x ∈ ℝ` and `h > 0`. -/
def IsZygmundWith (M : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ M ∧ TauCeti.IsZygmundWith (Real.toNNReal M) f

/-- Definitional characterization of `Real.IsZygmundWith`. -/
theorem isZygmundWith_iff {M : ℝ} {f : ℝ → ℝ} :
    IsZygmundWith M f ↔ Continuous f ∧ 0 ≤ M ∧ ∀ x h : ℝ, 0 < h → |secondDiff f x h| ≤ M * h := by
  rw [IsZygmundWith, TauCeti.isZygmundWith_iff]
  constructor
  · rintro ⟨hM, hc, hd⟩
    refine ⟨hc, hM, fun x h hh ↦ ?_⟩
    simpa only [secondDiff, Real.coe_toNNReal M hM, Real.norm_eq_abs, abs_of_pos hh] using hd x h
  · rintro ⟨hc, hM, hd⟩
    refine ⟨hM, hc, fun x h ↦ ?_⟩
    rw [Real.coe_toNNReal M hM]
    rcases lt_trichotomy h 0 with hlt | rfl | hgt
    · rw [← TauCeti.secondDiff_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hlt]
      exact hd x (-h) (neg_pos.mpr hlt)
    · simp
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgt]
      exact hd x h hgt

/-- Signed second-difference bound for `Real.IsZygmundWith`, valid for every `h : ℝ`. -/
theorem IsZygmundWith.abs_secondDiff_le {M : ℝ} {f : ℝ → ℝ} (hf : IsZygmundWith M f) (x h : ℝ) :
    |secondDiff f x h| ≤ M * |h| := by
  simpa only [secondDiff, Real.coe_toNNReal M hf.1, Real.norm_eq_abs] using
    hf.2.norm_secondDiff_le x h

/-- `Real.IsZygmundWith M f` implies `zygmundSeminorm f ≤ ENNReal.ofReal M`. -/
theorem IsZygmundWith.zygmundSeminorm_le {M : ℝ} {f : ℝ → ℝ} (hf : IsZygmundWith M f) :
    zygmundSeminorm f ≤ ENNReal.ofReal M := by
  simpa only [zygmundSeminorm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal M hf.1] using
    hf.2.eZygmundSeminorm_le

/-- A function `f : ℝ → ℝ` belongs to the Zygmund class $\Lambda_*(\mathbb{R})$ if it is
continuous and has finite Zygmund seminorm. -/
def IsZygmund (f : ℝ → ℝ) : Prop :=
  TauCeti.IsHomZygmund f

/-- Definitional characterization of `Real.IsZygmund`. -/
theorem isZygmund_iff {f : ℝ → ℝ} : IsZygmund f ↔ Continuous f ∧ zygmundSeminorm f < ∞ :=
  TauCeti.isHomZygmund_iff

theorem IsZygmundWith.isZygmund {M : ℝ} {f : ℝ → ℝ} (hf : IsZygmundWith M f) : IsZygmund f :=
  hf.2.isHomZygmund

/-- Every Zygmund function satisfies `IsZygmundWith (zygmundSeminorm f).toReal f`. -/
theorem IsZygmund.isZygmundWith_toReal {f : ℝ → ℝ} (hf : IsZygmund f) :
    IsZygmundWith (zygmundSeminorm f).toReal f := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hnn : Real.toNNReal (zygmundSeminorm f).toReal = TauCeti.nnZygmundSeminorm f := by
    ext
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg, zygmundSeminorm,
      ← hf.coe_nnZygmundSeminorm_eq_eZygmundSeminorm, ENNReal.coe_toReal]
  rw [hnn]
  exact hf.isZygmundWith_nnZygmundSeminorm

/-- `IsZygmund f` holds if and only if `IsZygmundWith M f` holds for some `M : ℝ`. -/
theorem isZygmund_iff_exists_isZygmundWith {f : ℝ → ℝ} :
    IsZygmund f ↔ ∃ M : ℝ, IsZygmundWith M f :=
  ⟨fun hf ↦ ⟨(zygmundSeminorm f).toReal, hf.isZygmundWith_toReal⟩, fun ⟨_, hM⟩ ↦ hM.isZygmund⟩

/-- A function `f : ℝ → ℝ` belongs to the little Zygmund class $\lambda_*(\mathbb{R})$ if it
belongs to $\Lambda_*(\mathbb{R})$ and $\omega_f(r) \to 0$ as $r \to 0^+$. -/
def IsLittleZygmund (f : ℝ → ℝ) : Prop :=
  IsZygmund f ∧ Tendsto (zygmundModulus f) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `Real.IsLittleZygmund`. -/
theorem isLittleZygmund_def {f : ℝ → ℝ} :
    IsLittleZygmund f ↔ IsZygmund f ∧ Tendsto (zygmundModulus f) (𝓝[>] 0) (𝓝 0) := by rfl

/-- The $\varepsilon$--$\delta$ characterization of the little Zygmund class
$\lambda_*(\mathbb{R})$. -/
theorem isLittleZygmund_iff {f : ℝ → ℝ} :
    IsLittleZygmund f ↔
      IsZygmund f ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x h : ℝ, 0 < |h| → |h| < δ → |secondDiff f x h| ≤ ε * |h| := by
  constructor
  · rintro ⟨hf, ht⟩
    refine ⟨hf, fun ε hε ↦ ?_⟩
    have hmem := ENNReal.tendsto_nhds_zero.mp ht (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
    obtain ⟨δ, hδ, hδ_spec⟩ := hmem
    refine ⟨δ, hδ, fun x h hh0 hhδ ↦ ?_⟩
    have hmod : zygmundModulus f |h| ≤ ENNReal.ofReal ε :=
      hδ_spec (by simpa [Real.dist_eq] using hhδ) hh0
    have hbound := (zygmundModulus_le_ofReal_iff hε.le).mp hmod x |h| hh0 le_rfl
    rcases lt_or_gt_of_ne (abs_pos.mp hh0) with hlt | hgt
    · rw [abs_of_neg hlt] at hbound ⊢
      simpa only [secondDiff_neg] using hbound
    · rw [abs_of_pos hgt] at hbound ⊢
      exact hbound
  · rintro ⟨hf, hεδ⟩
    refine ⟨hf, ENNReal.tendsto_nhds_zero.mpr fun c hc ↦ ?_⟩
    let η : ℝ := (min c 1).toReal
    have hmin_lt : min c 1 < ⊤ := lt_of_le_of_lt (min_le_right c 1) ENNReal.one_lt_top
    have hη_pos : 0 < η := ENNReal.toReal_pos (lt_min hc zero_lt_one).ne' hmin_lt.ne
    have hη_le : ENNReal.ofReal η ≤ c := by
      dsimp [η]
      rw [ENNReal.ofReal_toReal hmin_lt.ne]
      exact min_le_left c 1
    obtain ⟨δ, hδ, hδ_spec⟩ := hεδ η hη_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun r hr hpos ↦ le_trans ?_ hη_le⟩
    have hr_lt : r < δ := by
      have : |r| < δ := by simpa [Real.dist_eq] using hr
      rwa [abs_of_pos hpos] at this
    rw [zygmundModulus_le_ofReal_iff hη_pos.le]
    intro x h hh hhr
    have h1 := hδ_spec x h (by rwa [abs_of_pos hh])
      (by rw [abs_of_pos hh]; exact lt_of_le_of_lt hhr hr_lt)
    rwa [abs_of_pos hh] at h1

/-- The asymmetric second difference
$E_f^{\lambda,\mu}(x, h) = \mu (f(x + \lambda h) - f(x)) - \lambda (f(x) - f(x - \mu h))$. -/
def asymSecondDiff (f : ℝ → ℝ) (l m x h : ℝ) : ℝ :=
  m * (f (x + l * h) - f x) - l * (f x - f (x - m * h))

/-- Definitional unfolding of `Real.asymSecondDiff` as a function. -/
theorem asymSecondDiff_def (f : ℝ → ℝ) :
    asymSecondDiff f = fun l m x h ↦ m * (f (x + l * h) - f x) - l * (f x - f (x - m * h)) := by
  rfl

/-- Pointwise evaluation formula for `Real.asymSecondDiff`. -/
theorem asymSecondDiff_apply (f : ℝ → ℝ) (l m x h : ℝ) :
    asymSecondDiff f l m x h = m * (f (x + l * h) - f x) - l * (f x - f (x - m * h)) := by rfl

@[simp, grind =]
theorem asymSecondDiff_one_one (f : ℝ → ℝ) (x h : ℝ) :
    asymSecondDiff f 1 1 x h = secondDiff f x h := by
  simp only [asymSecondDiff_apply, secondDiff_apply, one_mul]
  ring

/-- Negating the step `h` in `Real.asymSecondDiff` swaps the weights `l` and `m`. -/
theorem asymSecondDiff_neg (f : ℝ → ℝ) (l m x h : ℝ) :
    asymSecondDiff f l m x (-h) = asymSecondDiff f m l x h := by
  simp only [asymSecondDiff_apply]
  have h1 : x + l * -h = x - l * h := by ring
  have h2 : x - m * -h = x + m * h := by ring
  rw [h1, h2]
  ring

/-- A function `f : ℝ → ℝ` belongs to the strongly little Zygmund class
$\lambda_*^S(\mathbb{R})$ if it belongs to $\Lambda_*(\mathbb{R})$ and
$|E_f^{\lambda,\mu}(x, h)| / |h| \to 0$ as $h \to 0$, uniformly in $x \in \mathbb{R}$ and
$\lambda, \mu > 0$ with $\lambda + \mu = 2$. -/
def IsStronglyLittleZygmund (f : ℝ → ℝ) : Prop :=
  IsZygmund f ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x h l m : ℝ,
      0 < |h| → |h| < δ → 0 < l → 0 < m → l + m = 2 → |asymSecondDiff f l m x h| ≤ ε * |h|

/-- Definitional characterization of `Real.IsStronglyLittleZygmund`. -/
theorem isStronglyLittleZygmund_iff {f : ℝ → ℝ} :
    IsStronglyLittleZygmund f ↔
      IsZygmund f ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x h l m : ℝ,
          0 < |h| → |h| < δ → 0 < l → 0 < m → l + m = 2 →
            |asymSecondDiff f l m x h| ≤ ε * |h| := by rfl

/-! ### Chord-deviation bound and equivalence of little Zygmund classes -/

/-- Chord-deviation estimate: if `g` is continuous on `[p, q]` (`p < q`) and its second
differences inside `[p, q]` at scales `h ≤ (q - p) / 2` are bounded by `M * h`, then `g`
deviates from its chord `L` on `[p, q]` by at most `(q - p) / 2 * M`. -/
theorem abs_sub_affine_le_of_secondDiff_le {g : ℝ → ℝ} {p q M : ℝ} (hpq : p < q) (hM : 0 ≤ M)
    (hcont : ContinuousOn g (Icc p q))
    (hdiff : ∀ x h : ℝ, 0 < h → h ≤ (q - p) / 2 → x - h ∈ Icc p q → x + h ∈ Icc p q →
      |secondDiff g x h| ≤ M * h)
    {t : ℝ} (ht : t ∈ Icc p q) :
    |g t - (g p + (g q - g p) / (q - p) * (t - p))| ≤ (q - p) / 2 * M :=
  TauCeti.abs_sub_affine_le_of_secondDiff_le hpq hM hcont hdiff ht

/-- Chord-deviation estimate in terms of the local Zygmund modulus `Real.zygmundModulus`. -/
theorem abs_sub_affine_le_zygmundModulus {g : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hcont : ContinuousOn g (Icc p q)) (hfin : zygmundModulus g ((q - p) / 2) < ∞)
    {t : ℝ} (ht : t ∈ Icc p q) :
    |g t - (g p + (g q - g p) / (q - p) * (t - p))| ≤
      (q - p) / 2 * (zygmundModulus g ((q - p) / 2)).toReal := by
  refine abs_sub_affine_le_of_secondDiff_le hpq ENNReal.toReal_nonneg hcont ?_ ht
  intro x h hh0 hhle _ _
  have hle : zygmundModulus g ((q - p) / 2) ≤
      ENNReal.ofReal (zygmundModulus g ((q - p) / 2)).toReal := by
    rw [ENNReal.ofReal_toReal hfin.ne]
  exact (zygmundModulus_le_ofReal_iff ENNReal.toReal_nonneg).mp hle x h hh0 hhle

/-- Bound on the asymmetric second difference `Real.asymSecondDiff` from a symmetric second
difference bound at scale `|h|`. -/
theorem abs_asymSecondDiff_le_of_secondDiff_le {g : ℝ → ℝ} {M l m x h : ℝ}
    (hcont : Continuous g) (hM : 0 ≤ M) (hl : 0 < l) (hm : 0 < m) (hlm : l + m = 2)
    (hdiff : ∀ y s : ℝ, 0 < s → s ≤ |h| → |secondDiff g y s| ≤ M * s) :
    |asymSecondDiff g l m x h| ≤ 2 * M * |h| := by
  have hpos : ∀ {a b r : ℝ}, 0 < a → 0 < b → a + b = 2 → 0 < r →
      (∀ y s : ℝ, 0 < s → s ≤ r → |secondDiff g y s| ≤ M * s) →
      |asymSecondDiff g a b x r| ≤ 2 * M * r := by
    intro a b r ha hb hab hr hdiff'
    let p := x - b * r
    let q := x + a * r
    have hqp : q - p = 2 * r := by dsimp [p, q]; nlinarith
    have hbd := abs_sub_affine_le_of_secondDiff_le (by dsimp [p, q]; nlinarith : p < q) hM
      hcont.continuousOn (fun y s hs0 hsle _ _ ↦ hdiff' y s hs0 (by linarith))
      (t := x) ⟨by dsimp [p]; nlinarith, by dsimp [q]; nlinarith⟩
    rw [hqp] at hbd
    have halg : asymSecondDiff g a b x r =
        2 * ((g p + (g q - g p) / (2 * r) * (x - p)) - g x) := by
      rw [asymSecondDiff_apply, show x - p = b * r by dsimp [p]; ring]
      have ha_eq : a = 2 - b := by linarith
      change b * (g q - g x) - a * (g x - g p) =
        2 * (g p + (g q - g p) / (2 * r) * (b * r) - g x)
      rw [ha_eq]
      field_simp [hr.ne']
      ring
    rw [halg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm]
    linarith
  rcases lt_trichotomy h 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt]
    simpa only [asymSecondDiff_neg, neg_neg] using hpos hm hl (by linarith) (neg_pos.mpr hlt)
      (fun y s hs0 hsle ↦ hdiff y s hs0 (by rwa [abs_of_neg hlt]))
  · simp [asymSecondDiff_apply]
  · rw [abs_of_pos hgt]
    exact hpos hl hm hlm hgt (fun y s hs0 hsle ↦ hdiff y s hs0 (by rwa [abs_of_pos hgt]))

/-- Bound on the asymmetric second difference `Real.asymSecondDiff` in terms of
`Real.zygmundModulus`. -/
theorem abs_asymSecondDiff_le_zygmundModulus {g : ℝ → ℝ} {l m x h : ℝ}
    (hcont : Continuous g) (hl : 0 < l) (hm : 0 < m) (hlm : l + m = 2)
    (hfin : zygmundModulus g |h| < ∞) :
    |asymSecondDiff g l m x h| ≤ 2 * |h| * (zygmundModulus g |h|).toReal := by
  have hbd := abs_asymSecondDiff_le_of_secondDiff_le hcont ENNReal.toReal_nonneg hl hm hlm
    (h := h) (x := x) (fun y s hs0 hsle ↦ by
      have hle : zygmundModulus g |h| ≤ ENNReal.ofReal (zygmundModulus g |h|).toReal := by
        rw [ENNReal.ofReal_toReal hfin.ne]
      exact (zygmundModulus_le_ofReal_iff ENNReal.toReal_nonneg).mp hle y s hs0 hsle)
  linarith

/-- Equivalence of the little Zygmund class $\lambda_*(\mathbb{R})$ and the strongly little
Zygmund class $\lambda_*^S(\mathbb{R})$. -/
theorem isLittleZygmund_iff_isStronglyLittleZygmund {f : ℝ → ℝ} :
    IsLittleZygmund f ↔ IsStronglyLittleZygmund f := by
  rw [isLittleZygmund_iff, isStronglyLittleZygmund_iff]
  constructor
  · rintro ⟨hf, hεδ⟩
    refine ⟨hf, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_spec⟩ := hεδ (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x h l m _ hhδ hl hm hlm ↦ ?_⟩
    have hbd := abs_asymSecondDiff_le_of_secondDiff_le hf.1 (half_pos hε).le hl hm hlm
      (x := x) (h := h) (fun y s hs0 hsle ↦ by
        have h1 := hδ_spec y s (by rwa [abs_of_pos hs0])
          (by rw [abs_of_pos hs0]; exact lt_of_le_of_lt hsle hhδ)
        rwa [abs_of_pos hs0] at h1)
    linarith
  · rintro ⟨hf, hεδ⟩
    refine ⟨hf, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_spec⟩ := hεδ ε hε
    exact ⟨δ, hδ, fun x h hh0 hhδ ↦ by
      simpa only [asymSecondDiff_one_one] using
        hδ_spec x h 1 1 hh0 hhδ one_pos one_pos (by norm_num)⟩

/-! ### Dyadic slope and first-difference estimates -/

private lemma exists_dyadic_bounds {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.log r / Real.log 2 ∧ (2 : ℝ) ^ n ≤ r ∧ r < (2 : ℝ) ^ (n + 1) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n : ℕ := ⌊Real.log r / Real.log 2⌋₊
  have hn_le : (n : ℝ) ≤ Real.log r / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hr) hlog2.le)
  have hn_gt : Real.log r / Real.log 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨n, hn_le, ?_, ?_⟩
  · have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hn_le)
    rwa [exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hr0] at h1
  · have h1 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hn_gt)
    rwa [Real.exp_log hr0, ← Nat.cast_succ, exp_natCast_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1

/-- Dyadic slope comparison: for a Zygmund function with constant `M`, doubling the step `n`
times changes the difference quotient by at most `n * M / 2`. -/
theorem abs_slope_dyadic_sub_le {M : ℝ} {f : ℝ → ℝ} (hf : IsZygmundWith M f)
    (x : ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    |(f (x + (2 : ℝ) ^ n * h) - f x) / ((2 : ℝ) ^ n * h) - (f (x + h) - f x) / h| ≤
      (n : ℝ) * M / 2 := by
  have hh0 : 0 < |h| := abs_pos.mpr hh
  have hnorm := TauCeti.norm_dyadic_slope_sub_le (E := ℝ) (F := ℝ)
    (fun y s ↦ by simpa only [secondDiff, Real.norm_eq_abs] using hf.abs_secondDiff_le y s)
    x h n
  have heq : (f (x + (2 : ℝ) ^ n * h) - f x) / ((2 : ℝ) ^ n * h) - (f (x + h) - f x) / h =
      (((2 : ℝ) ^ n)⁻¹ • (f (x + (2 : ℝ) ^ n • h) - f x) - (f (x + h) - f x)) / h := by
    simp only [smul_eq_mul]; field_simp [hh, pow_ne_zero n (two_ne_zero' ℝ)]
  rw [heq, abs_div, div_le_iff₀ hh0]
  simpa only [Real.norm_eq_abs] using hnorm

/-- First-difference modulus of continuity for bounded Zygmund functions: for `0 < |h| ≤ 1 / 2`,
`|f (x + h) - f x| ≤ 4 * |h| * (1 + Real.log (1 / |h|)) * (B + M)`. -/
theorem abs_sub_le_of_isZygmundWith_of_bounded {M B : ℝ} {f : ℝ → ℝ}
    (hf : IsZygmundWith M f) (hB : 0 ≤ B) (hbd : ∀ x, |f x| ≤ B)
    (x : ℝ) {h : ℝ} (hh0 : 0 < |h|) (hh1 : |h| ≤ 1 / 2) :
    |f (x + h) - f x| ≤ 4 * |h| * (1 + Real.log (1 / |h|)) * (B + M) := by
  have hM : 0 ≤ M := hf.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_ge : 2 ≤ 1 / |h| := (le_div_iff₀ hh0).mpr (by linarith)
  have hlog_nonneg : 0 ≤ Real.log (1 / |h|) := Real.log_nonneg (by linarith)
  obtain ⟨m, hm_le, _, h2m_gt⟩ := exists_dyadic_bounds (by linarith : 1 ≤ 1 / |h|)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_mul : 1 / 2 < (2 : ℝ) ^ m * |h| := by
    rw [pow_succ'] at h2m_gt; linarith [(div_lt_iff₀ hh0).mp h2m_gt]
  have hslope := abs_slope_dyadic_sub_le hf x (abs_pos.mp hh0) m
  have htri : |(f (x + h) - f x) / h| ≤
      |(f (x + (2 : ℝ) ^ m * h) - f x) / ((2 : ℝ) ^ m * h)| + (m : ℝ) * M / 2 := by
    have h1 := abs_sub_abs_le_abs_sub
      ((f (x + h) - f x) / h) ((f (x + (2 : ℝ) ^ m * h) - f x) / ((2 : ℝ) ^ m * h))
    rw [abs_sub_comm] at h1; linarith
  have hfirst : |(f (x + (2 : ℝ) ^ m * h) - f x) / ((2 : ℝ) ^ m * h)| ≤ 4 * B := by
    rw [abs_div, abs_mul, abs_of_pos h2m_pos, div_le_iff₀ (mul_pos h2m_pos hh0)]
    nlinarith [abs_sub (f (x + (2 : ℝ) ^ m * h)) (f x), hbd (x + (2 : ℝ) ^ m * h), hbd x]
  have hm_bd : (m : ℝ) * M / 2 ≤ Real.log (1 / |h|) * M := by
    have hdiv_le : Real.log (1 / |h|) / Real.log 2 ≤ 2 * Real.log (1 / |h|) :=
      (div_le_iff₀ hlog2).mpr (by nlinarith [Real.log_two_gt_d9])
    linarith [mul_le_mul_of_nonneg_right (show (m : ℝ) / 2 ≤ Real.log (1 / |h|) by linarith) hM]
  have hdiv : |f (x + h) - f x| / |h| ≤ 4 * (1 + Real.log (1 / |h|)) * (B + M) := by
    rw [← abs_div]; nlinarith [hM]
  linarith [(div_le_iff₀ hh0).mp hdiv]

/-- General logarithmic slope comparison for Zygmund functions: for `0 < t ≤ s`, the difference
between slopes at scales `s` and `t` is bounded by `M * (2 + log (s / t) / log 2)`. -/
theorem abs_slope_sub_le_of_isZygmundWith {M : ℝ} {f : ℝ → ℝ} (hf : IsZygmundWith M f)
    (x : ℝ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    |(f (x + s) - f x) / s - (f (x + t) - f x) / t| ≤
      M * (2 + Real.log (s / t) / Real.log 2) := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  obtain ⟨hf_cont, hM, hf_diff⟩ := isZygmundWith_iff.mp hf
  obtain ⟨n, hn_le, hpow_le, hpow_gt⟩ := exists_dyadic_bounds ((one_le_div ht).mpr hts)
  let u : ℝ := (2 : ℝ) ^ n * t
  have hu_pos : 0 < u := mul_pos (by positivity) ht
  have hu_le : u ≤ s := (le_div_iff₀ ht).mp hpow_le
  have hs_lt : s < 2 * u := by
    have h1 := (div_lt_iff₀ ht).mp hpow_gt
    dsimp [u]; rw [pow_succ'] at h1; linarith
  have hdy : |(f (x + u) - f x) / u - (f (x + t) - f x) / t| ≤ (n : ℝ) * M / 2 :=
    abs_slope_dyadic_sub_le hf x ht.ne' n
  have hchord : |(f (x + s) - f x) / s - (f (x + u) - f x) / u| ≤ M := by
    have hbd := abs_sub_affine_le_of_secondDiff_le (lt_add_of_pos_right x hs) hM
      hf_cont.continuousOn (fun y r hr0 _ _ _ ↦ hf_diff y r hr0)
      (t := x + u) ⟨by linarith, by linarith⟩
    have halg : f (x + u) - (f x + (f (x + s) - f x) / (x + s - x) * (x + u - x)) =
        u * ((f (x + u) - f x) / u - (f (x + s) - f x) / s) := by
      rw [show x + s - x = s by ring, show x + u - x = u by ring]
      field_simp [hu_pos.ne', hs.ne']; ring
    rw [halg, abs_mul, abs_of_pos hu_pos, abs_sub_comm, show x + s - x = s by ring] at hbd
    nlinarith
  have htri := abs_add_le
    ((f (x + s) - f x) / s - (f (x + u) - f x) / u)
    ((f (x + u) - f x) / u - (f (x + t) - f x) / t)
  rw [sub_add_sub_cancel] at htri
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Algebraic closure and smooth compactly supported multipliers -/

/-- The Zygmund class $\Lambda_*(\mathbb{R})$ is closed under pointwise addition. -/
theorem IsZygmund.add {f g : ℝ → ℝ} (hf : IsZygmund f) (hg : IsZygmund g) :
    IsZygmund (fun x ↦ f x + g x) :=
  TauCeti.IsHomZygmund.add hf hg

/-- The Zygmund class $\Lambda_*(\mathbb{R})$ is closed under scalar multiplication. -/
theorem IsZygmund.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsZygmund f) :
    IsZygmund (fun x ↦ c * f x) :=
  TauCeti.IsHomZygmund.smul c hf

/-- The Zygmund class $\Lambda_*(\mathbb{R})$ is closed under affine precomposition. -/
theorem IsZygmund.comp_affine {f : ℝ → ℝ} (hf : IsZygmund f) (a b : ℝ) :
    IsZygmund (fun x ↦ f (a * x + b)) := by
  refine ⟨hf.1.comp ((continuous_const.mul continuous_id).add continuous_const), ?_⟩
  by_cases ha : a = 0
  · subst ha; simp
  · change zygmundSeminorm (fun x ↦ f (a * x + b)) < ∞
    rw [zygmundSeminorm_comp_affine f ha b]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

/-- The little Zygmund class $\lambda_*(\mathbb{R})$ is closed under pointwise addition. -/
theorem IsLittleZygmund.add {f g : ℝ → ℝ} (hf : IsLittleZygmund f) (hg : IsLittleZygmund g) :
    IsLittleZygmund (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hf.2.add hg.2) (fun _ ↦ bot_le) (zygmundModulus_add_le f g)⟩

/-- The little Zygmund class $\lambda_*(\mathbb{R})$ is closed under scalar multiplication. -/
theorem IsLittleZygmund.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsLittleZygmund f) :
    IsLittleZygmund (fun x ↦ c * f x) := by
  refine ⟨hf.1.smul c, ?_⟩
  have hfun : zygmundModulus (fun x ↦ c * f x) =
      fun r ↦ ENNReal.ofReal |c| * zygmundModulus f r := funext (zygmundModulus_smul c f)
  rw [hfun]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf.2 (Or.inr ENNReal.ofReal_ne_top)

/-- The little Zygmund class $\lambda_*(\mathbb{R})$ is closed under affine precomposition. -/
theorem IsLittleZygmund.comp_affine {f : ℝ → ℝ} (hf : IsLittleZygmund f) (a b : ℝ) :
    IsLittleZygmund (fun x ↦ f (a * x + b)) := by
  rw [isLittleZygmund_iff] at hf ⊢
  refine ⟨hf.1.comp_affine a b, fun ε hε ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha
    refine ⟨1, one_pos, fun x h _ _ ↦ ?_⟩
    simp only [zero_mul, zero_add, secondDiff_const, abs_zero]
    positivity
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    obtain ⟨δ, hδ, hδ_spec⟩ := hf.2 (ε / |a|) (div_pos hε ha_pos)
    refine ⟨δ / |a|, div_pos hδ ha_pos, fun x h hh0 hhδ ↦ ?_⟩
    rw [secondDiff_comp_affine]
    have h1 := hδ_spec (a * x + b) (a * h)
      (by rw [abs_mul]; exact mul_pos ha_pos hh0)
      (by rw [abs_mul]; exact (lt_div_iff₀' ha_pos).mp hhδ)
    rw [abs_mul] at h1
    have h2 : ε / |a| * (|a| * |h|) = ε * |h| := by field_simp [ha_pos.ne']
    linarith

/-- Second-difference bound for a $C^2$ function with bounded second derivative:
`|\Delta_h^2 \varphi(x)| \le K h^2` for all `x, h \in \mathbb{R}`. -/
theorem abs_secondDiff_le_of_contDiff_two {φ : ℝ → ℝ} {K : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ x, |deriv (deriv φ) x| ≤ K) (x h : ℝ) :
    |secondDiff φ x h| ≤ K * h ^ 2 := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) φ from hφ)).2.2
  have hφ2 : Differentiable ℝ (deriv φ) := hd1.differentiable (by norm_num)
  have hderiv_lip : ∀ a b : ℝ, |deriv φ b - deriv φ a| ≤ K * |b - a| := fun a b ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (f := deriv φ) (fun _ _ ↦ hφ2.differentiableAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hK y) convex_univ (mem_univ a) (mem_univ b)
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t) - φ (x + t - h)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (deriv φ (x + t) - deriv φ (x + t - h)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := (hasDerivAt_id t).const_add x
    have hd_a : HasDerivAt (fun s : ℝ ↦ φ (x + s)) (deriv φ (x + t)) t := by
      simpa [Function.comp_def] using hφ1.differentiableAt.hasDerivAt.comp t h1
    have hd_b : HasDerivAt (fun s : ℝ ↦ φ (x + s - h)) (deriv φ (x + t - h)) t := by
      simpa [Function.comp_def] using hφ1.differentiableAt.hasDerivAt.comp t (h1.sub_const h)
    exact hd_a.sub hd_b
  have hψ_mv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := ψ)
    (fun t _ ↦ (hψ_deriv t).differentiableAt)
    (fun t _ ↦ by
      rw [(hψ_deriv t).deriv, Real.norm_eq_abs]
      simpa [show x + t - (x + t - h) = h by ring] using hderiv_lip (x + t - h) (x + t))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ h)
  have hψ_eq : ψ h - ψ 0 = secondDiff φ x h := by
    dsimp [ψ]; rw [secondDiff_apply, show x + h - h = x by ring, show x + 0 = x by ring]; ring
  rw [hψ_eq, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] at hψ_mv
  exact hψ_mv

/-- Every bounded $C^2$ function on $\mathbb{R}$ with bounded second derivative belongs to the
little Zygmund class $\lambda_*(\mathbb{R})$. -/
theorem isLittleZygmund_of_contDiff_two_bounded {φ : ℝ → ℝ} {K B : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ x, |deriv (deriv φ) x| ≤ K) (hB : ∀ x, |φ x| ≤ B) :
    IsLittleZygmund φ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hzyg : IsZygmund φ := by
    refine IsZygmundWith.isZygmund (M := K + 4 * B)
      (isZygmundWith_iff.mpr ⟨hφ.continuous, by positivity, fun x h hh ↦ ?_⟩)
    by_cases h1 : h ≤ 1
    · nlinarith [abs_secondDiff_le_of_contDiff_two hφ hK x h, show h ^ 2 ≤ h by nlinarith]
    · push Not at h1
      nlinarith [abs_secondDiff_le_four_mul hB x h]
  rw [isLittleZygmund_iff]
  refine ⟨hzyg, fun ε hε ↦ ⟨ε / (K + 1), div_pos hε (by positivity), fun x h hh0 hhδ ↦ ?_⟩⟩
  have hbd := abs_secondDiff_le_of_contDiff_two hφ hK x h
  rw [← sq_abs, show K * |h| ^ 2 = (K * |h|) * |h| by ring] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [(lt_div_iff₀ (by positivity)).mp hhδ]) hh0.le)

/-- Smooth compactly supported multipliers preserve bounded Zygmund functions with a uniform
linear bound in $\|u\|_\infty + \|u\|_{\Lambda_*}$. -/
theorem exists_zygmundSeminorm_mul_le_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) :
    ∃ C ≥ 0, ∀ (u : ℝ → ℝ) (B M : ℝ), 0 ≤ B → IsZygmundWith M u → (∀ x, |u x| ≤ B) →
      IsZygmundWith (C * (B + M)) (fun x ↦ φ x * u x) ∧
        zygmundSeminorm (fun x ↦ φ x * u x) ≤ ENNReal.ofReal (C * (B + M)) := by
  have hd1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) φ from hφ)).2.2
  have hbd_of : ∀ {g : ℝ → ℝ}, Continuous g → HasCompactSupport g →
      ∃ C ≥ 0, ∀ x, |g x| ≤ C := fun hc hs ↦ by
    obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuous hc
    exact ⟨max C' 0, le_max_right _ _, fun x ↦ by
      have hx := hC' x; rw [Real.norm_eq_abs] at hx; exact hx.trans (le_max_left _ _)⟩
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hbd_of hφ.continuous hsupp
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := hbd_of hd1.continuous hsupp.deriv
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hbd_of (hd1.continuous_deriv le_rfl) hsupp.deriv.deriv
  have hφ_lip : ∀ a b : ℝ, |φ b - φ a| ≤ C₁ * |b - a| := fun a b ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := φ)
      (fun _ _ ↦ (hφ.differentiable (by norm_num)).differentiableAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hC₁ y) convex_univ (mem_univ a) (mem_univ b)
  refine ⟨8 * C₀ + 8 * C₁ + C₂, by positivity, fun u B M hB hu huB ↦ ?_⟩
  obtain ⟨hu_cont, hM, hu_diff⟩ := isZygmundWith_iff.mp hu
  have hwith : IsZygmundWith ((8 * C₀ + 8 * C₁ + C₂) * (B + M)) (fun x ↦ φ x * u x) := by
    refine isZygmundWith_iff.mpr ⟨hφ.continuous.mul hu_cont, by positivity, fun x h hh ↦ ?_⟩
    by_cases h1 : h ≤ 1 / 2
    · have hlog_bd : h * (1 + Real.log (1 / h)) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left
          (show 1 + Real.log (1 / h) ≤ 1 / h by
            linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hh)]) hh.le
        rwa [mul_one_div_cancel hh.ne'] at hmul
      have hup : |u (x + h) - u x| ≤ 4 * (B + M) := by
        have hbd := abs_sub_le_of_isZygmundWith_of_bounded hu hB huB x
          (by rwa [abs_of_pos hh]) (by rwa [abs_of_pos hh])
        rw [abs_of_pos hh] at hbd; nlinarith
      have hum : |u (x - h) - u x| ≤ 4 * (B + M) := by
        have hbd := abs_sub_le_of_isZygmundWith_of_bounded hu hB huB x (h := -h)
          (by rw [abs_neg, abs_of_pos hh]; exact hh) (by rw [abs_neg, abs_of_pos hh]; exact h1)
        rw [abs_neg, abs_of_pos hh, ← sub_eq_add_neg] at hbd; nlinarith
      have ht1 : |φ x * secondDiff u x h| ≤ C₀ * M * h := by
        rw [abs_mul, mul_assoc]; exact mul_le_mul (hC₀ x) (hu_diff x h hh) (abs_nonneg _) hC₀_nn
      have ht2 : |(φ (x + h) - φ x) * (u (x + h) - u x)| ≤ 4 * C₁ * (B + M) * h := by
        rw [abs_mul]
        have hφp : |φ (x + h) - φ x| ≤ C₁ * h := by simpa [abs_of_pos hh] using hφ_lip x (x + h)
        linarith [mul_le_mul hφp hup (abs_nonneg _) (mul_nonneg hC₁_nn hh.le)]
      have ht3 : |(φ (x - h) - φ x) * (u (x - h) - u x)| ≤ 4 * C₁ * (B + M) * h := by
        rw [abs_mul]
        have hφm : |φ (x - h) - φ x| ≤ C₁ * h := by simpa [abs_of_pos hh] using hφ_lip x (x - h)
        linarith [mul_le_mul hφm hum (abs_nonneg _) (mul_nonneg hC₁_nn hh.le)]
      have ht4 : |u x * secondDiff φ x h| ≤ C₂ * B * h := by
        rw [abs_mul]
        have hφ2 := (abs_secondDiff_le_of_contDiff_two hφ hC₂ x h).trans
          (mul_le_mul_of_nonneg_left (show h ^ 2 ≤ h by nlinarith) hC₂_nn)
        linarith [mul_le_mul (huB x) hφ2 (abs_nonneg _) hB]
      rw [secondDiff_mul]
      have hC0_le := mul_le_mul_of_nonneg_right (show C₀ * M ≤ 8 * C₀ * (B + M) by nlinarith) hh.le
      have hC2_le := mul_le_mul_of_nonneg_right (show C₂ * B ≤ C₂ * (B + M) by nlinarith) hh.le
      linarith [abs_add_le
          (φ x * secondDiff u x h + (φ (x + h) - φ x) * (u (x + h) - u x) +
            (φ (x - h) - φ x) * (u (x - h) - u x)) (u x * secondDiff φ x h),
        abs_add_le (φ x * secondDiff u x h + (φ (x + h) - φ x) * (u (x + h) - u x))
          ((φ (x - h) - φ x) * (u (x - h) - u x)),
        abs_add_le (φ x * secondDiff u x h) ((φ (x + h) - φ x) * (u (x + h) - u x))]
    · push Not at h1
      have hsd := abs_secondDiff_le_four_mul (f := fun y ↦ φ y * u y) (B := C₀ * B)
        (fun y ↦ by rw [abs_mul]; exact mul_le_mul (hC₀ y) (huB y) (abs_nonneg _) hC₀_nn) x h
      have h4_le : 4 * (C₀ * B) ≤ 8 * C₀ * B * h := by nlinarith [mul_nonneg hC₀_nn hB]
      have h8_le := mul_le_mul_of_nonneg_right
        (show 8 * C₀ * B ≤ (8 * C₀ + 8 * C₁ + C₂) * (B + M) by nlinarith) hh.le
      linarith
  exact ⟨hwith, hwith.zygmundSeminorm_le⟩

/-! ### Nontrivial positive and negative witnesses -/

/-- The identity function on $\mathbb{R}$ belongs to the little Zygmund class
$\lambda_*(\mathbb{R})$. -/
theorem isLittleZygmund_id : IsLittleZygmund (id : ℝ → ℝ) := by
  have hsd : ∀ x h : ℝ, secondDiff (id : ℝ → ℝ) x h = 0 := fun x h ↦ by
    simp only [secondDiff_apply, id_eq]; ring
  rw [isLittleZygmund_iff]
  exact ⟨IsZygmundWith.isZygmund (M := 0)
    (isZygmundWith_iff.mpr ⟨continuous_id, le_rfl, fun x h _ ↦ by
      rw [hsd, abs_zero, zero_mul]⟩),
    fun ε hε ↦ ⟨1, one_pos, fun x h hh0 _ ↦ by rw [hsd, abs_zero]; positivity⟩⟩

/-- The sine function belongs to the little Zygmund class $\lambda_*(\mathbb{R})$. -/
theorem isLittleZygmund_sin : IsLittleZygmund Real.sin := by
  refine isLittleZygmund_of_contDiff_two_bounded (K := 1) (B := 1) Real.contDiff_sin (fun x ↦ ?_)
    Real.abs_sin_le_one
  have h1 : deriv Real.sin = Real.cos := funext fun t ↦ (Real.hasDerivAt_sin t).deriv
  rw [h1, (Real.hasDerivAt_cos x).deriv, abs_neg]
  exact Real.abs_sin_le_one x

/-- The absolute value function belongs to the Zygmund class $\Lambda_*(\mathbb{R})$. -/
theorem isZygmund_abs : IsZygmund (abs : ℝ → ℝ) := by
  refine IsZygmundWith.isZygmund (M := 2)
    (isZygmundWith_iff.mpr ⟨continuous_abs, by norm_num, fun x h hh ↦ ?_⟩)
  rw [secondDiff_apply, abs_le]
  have hlo : 2 * |x| ≤ |x + h| + |x - h| := by
    have h2 : 2 * |x| = |(x + h) + (x - h)| := by
      rw [show (x + h) + (x - h) = 2 * x by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [h2, abs_add_le (x + h) (x - h)]
  constructor <;> linarith [show |x + h| ≤ |x| + h by simpa [abs_of_pos hh] using abs_add_le x h,
    show |x - h| ≤ |x| + h by simpa [abs_of_pos hh] using abs_sub x h]

/-- The absolute value function does not belong to the little Zygmund class
$\lambda_*(\mathbb{R})$, separating $\lambda_*(\mathbb{R})$ from $\Lambda_*(\mathbb{R})$. -/
theorem not_isLittleZygmund_abs : ¬ IsLittleZygmund (abs : ℝ → ℝ) := by
  rw [isLittleZygmund_iff]
  rintro ⟨_, hεδ⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := hεδ 1 one_pos
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hbd := hδ_spec 0 (δ / 2) (by rw [abs_of_pos hhalf]; exact hhalf)
    (by rw [abs_of_pos hhalf]; linarith)
  rw [secondDiff_apply, zero_add, zero_sub, abs_neg, abs_zero, abs_of_pos hhalf,
    show δ / 2 + δ / 2 - 2 * 0 = δ by ring, abs_of_pos hδ] at hbd
  linarith

/-- The quadratic function `x ↦ x ^ 2` does not belong to the Zygmund class
$\Lambda_*(\mathbb{R})$. -/
theorem not_isZygmund_sq : ¬ IsZygmund (fun x : ℝ ↦ x ^ 2) := by
  rw [isZygmund_iff_exists_isZygmundWith]
  rintro ⟨M, hM⟩
  obtain ⟨_, hM0, hM_diff⟩ := isZygmundWith_iff.mp hM
  have hbd := hM_diff 0 (M + 1) (by linarith)
  rw [show secondDiff (fun x : ℝ ↦ x ^ 2) 0 (M + 1) = 2 * (M + 1) ^ 2 by
    simp only [secondDiff_apply]; ring, abs_of_nonneg (by positivity)] at hbd
  nlinarith

end Real

namespace TauCeti

/-- Compatibility of `TauCeti.secondDiff` with `Real.secondDiff` on `ℝ → ℝ`. -/
@[simp] theorem secondDiff_real_eq (f : ℝ → ℝ) (x h : ℝ) :
    secondDiff f x h = Real.secondDiff f x h := by rfl

/-- Compatibility of `TauCeti.eZygmundSeminorm` with `Real.zygmundSeminorm` for `f : ℝ → ℝ`. -/
theorem eZygmundSeminorm_real_eq (f : ℝ → ℝ) : eZygmundSeminorm f = Real.zygmundSeminorm f := by
  rfl

/-- Compatibility of `TauCeti.IsHomZygmund` with `Real.IsZygmund` for `f : ℝ → ℝ`. -/
theorem isHomZygmund_real_iff (f : ℝ → ℝ) : IsHomZygmund f ↔ Real.IsZygmund f := by rfl

end TauCeti
