module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Improper Cauchy Principal Values and Shifted Trigonometric Integrals

This module develops improper tail integrals on `[a, ∞)` and improper Cauchy principal values on
`[0, ∞)` around an interior simple pole `K > 0`, establishes an odd-kernel partial-fraction shift
reduction converting the interior singularity at `k = K` into a removable cancellation at `k = 0`,
and evaluates the signed Dirichlet integral and the shifted sine and cosine Cauchy principal-value
integrals in closed form.

## Main declarations

* `MeasureTheory.HasImproperTailIntegral`, `MeasureTheory.improperTailIntegral`,
  `MeasureTheory.HasImproperTailIntegral.unique`, `MeasureTheory.hasImproperTailIntegral_iff_of_le`,
  `MeasureTheory.hasImproperTailIntegral_comp_add_right_iff`,
  `MeasureTheory.IntegrableOn.hasImproperTailIntegral`: improper tail integrals
  `lim_{R → +∞} ∫ x in a..R, f x` on `[a, ∞)`, uniqueness, linearity, finite-prefix splitting,
  right-translation invariance, and agreement with Bochner integrals on `Ici a`.
* `MeasureTheory.HasImproperCauchyPV`, `MeasureTheory.improperCauchyPV`,
  `MeasureTheory.HasImproperCauchyPV.unique`, `MeasureTheory.HasImproperCauchyPV.congr`,
  `MeasureTheory.HasImproperTailIntegral.hasImproperCauchyPV`,
  `MeasureTheory.not_exists_hasImproperCauchyPV_sub_one_sq_inv`: improper Cauchy principal values on
  `[0, ∞)` around `K > 0`, uniqueness, congruence off `{K}`, linearity, consistency with nonsingular
  improper integrals, and divergence for `(k - 1)⁻¹ ^ 2`.
* `MeasureTheory.hasImproperCauchyPV_div_sq_sub_sq_of_odd`,
  `MeasureTheory.improperCauchyPV_div_sq_sub_sq_of_odd`,
  `MeasureTheory.not_intervalIntegrable_div_self_of_continuousAt_ne_zero`,
  `MeasureTheory.not_intervalIntegrable_shift_div_self`: odd-kernel principal-value shift reduction
  for `k ↦ k / (k ^ 2 - K ^ 2) * g k` and non-integrability of individual branches when `g K ≠ 0`.
* `Real.hasImproperTailIntegral_sin_mul_div`, `Real.improperTailIntegral_sin_mul_div`,
  `Real.hasImproperCauchyPV_mul_div_sq_sub_sq_sin`, `Real.two_div_pi_mul_improperCauchyPV_sin`,
  `Real.hasImproperCauchyPV_cos_div_sq_sub_sq`, `Real.improperCauchyPV_cos_div_sq_sub_sq`:
  closed-form signed Dirichlet and shifted sine and cosine Cauchy principal-value integrals.

## References

* Ken Yamamoto, *Exact solution of the propagation of ON-OFF signals by dispersive waves*,
  arXiv:2405.00271 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace MeasureTheory

/-! ### Improper Tail Integrals on `[a, ∞)` -/

/-- A function `f : ℝ → ℝ` has improper tail integral `I` on `[a, ∞)` if `f` is locally interval
integrable on `[a, R]` for every `R ≥ a` and `∫ x in a..R, f x → I` as `R → +∞`. -/
def HasImproperTailIntegral (f : ℝ → ℝ) (a I : ℝ) : Prop :=
  (∀ R : ℝ, a ≤ R → IntervalIntegrable f volume a R) ∧
    Tendsto (fun R : ℝ ↦ ∫ x in a..R, f x) atTop (𝓝 I)

/-- The improper tail integral `lim_{R → +∞} ∫ x in a..R, f x` of `f : ℝ → ℝ` on `[a, ∞)`, or `0`
if no finite improper tail integral exists. -/
def improperTailIntegral (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  by classical exact if h : ∃ I : ℝ, HasImproperTailIntegral f a I then h.choose else 0

/-- Defining equivalence for `MeasureTheory.HasImproperTailIntegral`. -/
theorem hasImproperTailIntegral_def (f : ℝ → ℝ) (a I : ℝ) :
    HasImproperTailIntegral f a I ↔
      (∀ R : ℝ, a ≤ R → IntervalIntegrable f volume a R) ∧
        Tendsto (fun R : ℝ ↦ ∫ x in a..R, f x) atTop (𝓝 I) := by rfl

/-- Defining formula for `MeasureTheory.improperTailIntegral`. -/
theorem improperTailIntegral_def (f : ℝ → ℝ) (a : ℝ) :
    improperTailIntegral f a =
      @dite ℝ (∃ I : ℝ, HasImproperTailIntegral f a I) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Local interval integrability on `[a, R]` (`R ≥ a`) extracted from `HasImproperTailIntegral`. -/
theorem HasImproperTailIntegral.intervalIntegrable {f : ℝ → ℝ} {a I R : ℝ}
    (hf : HasImproperTailIntegral f a I) (hR : a ≤ R) : IntervalIntegrable f volume a R :=
  hf.1 R hR

/-- Improper upper-limit convergence extracted from `HasImproperTailIntegral`. -/
theorem HasImproperTailIntegral.tendsto {f : ℝ → ℝ} {a I : ℝ}
    (hf : HasImproperTailIntegral f a I) : Tendsto (fun R : ℝ ↦ ∫ x in a..R, f x) atTop (𝓝 I) :=
  hf.2

/-- Uniqueness of improper tail integrals on `[a, ∞)`. -/
theorem HasImproperTailIntegral.unique {f : ℝ → ℝ} {a I J : ℝ}
    (hI : HasImproperTailIntegral f a I) (hJ : HasImproperTailIntegral f a J) : I = J :=
  tendsto_nhds_unique hI.2 hJ.2

/-- Evaluation of `improperTailIntegral f a` when `HasImproperTailIntegral f a I` holds. -/
theorem HasImproperTailIntegral.improperTailIntegral_eq {f : ℝ → ℝ} {a I : ℝ}
    (hf : HasImproperTailIntegral f a I) : improperTailIntegral f a = I := by
  have hex : ∃ J : ℝ, HasImproperTailIntegral f a J := ⟨I, hf⟩
  simp only [improperTailIntegral, hex, ↓reduceDIte]
  exact hex.choose_spec.unique hf

/-- Fallback `improperTailIntegral f a = 0` when no convergent improper tail integral exists. -/
theorem improperTailIntegral_of_not_exists {f : ℝ → ℝ} {a : ℝ}
    (h : ¬ ∃ I : ℝ, HasImproperTailIntegral f a I) : improperTailIntegral f a = 0 := by
  simp only [improperTailIntegral, h, ↓reduceDIte]

/-- The zero function has improper tail integral `0` on `[a, ∞)`. -/
@[simp]
theorem hasImproperTailIntegral_zero (a : ℝ) :
    HasImproperTailIntegral (fun _ : ℝ ↦ (0 : ℝ)) a 0 :=
  ⟨fun _ _ ↦ intervalIntegrable_const, by simp⟩

/-- The improper tail integral of the zero function on `[a, ∞)` is `0`. -/
@[simp, grind =]
theorem improperTailIntegral_zero (a : ℝ) : improperTailIntegral (fun _ : ℝ ↦ (0 : ℝ)) a = 0 :=
  (hasImproperTailIntegral_zero a).improperTailIntegral_eq

/-- Pointwise congruence of `HasImproperTailIntegral` on `[a, ∞)`. -/
theorem HasImproperTailIntegral.congr {f g : ℝ → ℝ} {a I : ℝ}
    (hf : HasImproperTailIntegral f a I) (hfg : EqOn f g (Ici a)) :
    HasImproperTailIntegral g a I := by
  refine ⟨fun R hR ↦ (hf.1 R hR).congr ?_, hf.2.congr' ?_⟩
  · rw [uIoc_of_le hR]; exact hfg.mono fun _ hx ↦ hx.1.le
  · filter_upwards [eventually_ge_atTop a] with R hR
    exact intervalIntegral.integral_congr fun x hx ↦ hfg ((uIcc_of_le hR ▸ hx).1)

/-- Pointwise congruence of `improperTailIntegral` on `[a, ∞)`. -/
theorem improperTailIntegral_congr {f g : ℝ → ℝ} {a : ℝ} (hfg : EqOn f g (Ici a)) :
    improperTailIntegral f a = improperTailIntegral g a := by
  by_cases hex : ∃ I : ℝ, HasImproperTailIntegral f a I
  · rcases hex with ⟨I, hI⟩
    rw [hI.improperTailIntegral_eq, (hI.congr hfg).improperTailIntegral_eq]
  · rw [improperTailIntegral_of_not_exists hex, improperTailIntegral_of_not_exists]
    exact fun ⟨I, hI⟩ ↦ hex ⟨I, hI.congr hfg.symm⟩

/-- Scalar multiplication of improper tail integrals on `[a, ∞)`. -/
theorem HasImproperTailIntegral.const_mul {f : ℝ → ℝ} {a I : ℝ}
    (hf : HasImproperTailIntegral f a I) (c : ℝ) :
    HasImproperTailIntegral (fun x : ℝ ↦ c * f x) a (c * I) :=
  ⟨fun R hR ↦ (hf.1 R hR).const_mul c,
    by simpa only [intervalIntegral.integral_const_mul] using hf.2.const_mul c⟩

/-- Negation of improper tail integrals on `[a, ∞)`. -/
theorem HasImproperTailIntegral.neg {f : ℝ → ℝ} {a I : ℝ} (hf : HasImproperTailIntegral f a I) :
    HasImproperTailIntegral (fun x : ℝ ↦ -f x) a (-I) :=
  ⟨fun R hR ↦ (hf.1 R hR).neg, by simpa only [intervalIntegral.integral_neg] using hf.2.neg⟩

/-- Addition of improper tail integrals on `[a, ∞)`. -/
theorem HasImproperTailIntegral.add {f g : ℝ → ℝ} {a I J : ℝ}
    (hf : HasImproperTailIntegral f a I) (hg : HasImproperTailIntegral g a J) :
    HasImproperTailIntegral (fun x : ℝ ↦ f x + g x) a (I + J) := by
  refine ⟨fun R hR ↦ (hf.1 R hR).add (hg.1 R hR), (hf.2.add hg.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with R hR
  exact (intervalIntegral.integral_add (hf.1 R hR) (hg.1 R hR)).symm

/-- Subtraction of improper tail integrals on `[a, ∞)`. -/
theorem HasImproperTailIntegral.sub {f g : ℝ → ℝ} {a I J : ℝ}
    (hf : HasImproperTailIntegral f a I) (hg : HasImproperTailIntegral g a J) :
    HasImproperTailIntegral (fun x : ℝ ↦ f x - g x) a (I - J) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication for `improperTailIntegral` on `[a, ∞)`. -/
theorem improperTailIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    improperTailIntegral (fun x : ℝ ↦ c * f x) a = c * improperTailIntegral f a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hex : ∃ I : ℝ, HasImproperTailIntegral f a I
    · rcases hex with ⟨I, hI⟩
      rw [hI.improperTailIntegral_eq, (hI.const_mul c).improperTailIntegral_eq]
    · rw [improperTailIntegral_of_not_exists hex, mul_zero, improperTailIntegral_of_not_exists]
      exact fun ⟨J, hJ⟩ ↦ hex ⟨c⁻¹ * J, (hJ.const_mul c⁻¹).congr fun x _ ↦
        inv_mul_cancel_left₀ hc (f x)⟩

/-- Negation for `improperTailIntegral` on `[a, ∞)`. -/
theorem improperTailIntegral_neg (f : ℝ → ℝ) (a : ℝ) :
    improperTailIntegral (fun x : ℝ ↦ -f x) a = -improperTailIntegral f a := by
  simpa only [neg_one_mul] using improperTailIntegral_const_mul (-1) f a

/-- Addition for `improperTailIntegral` of convergent improper tail integrals on `[a, ∞)`. -/
theorem improperTailIntegral_add {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∃ I : ℝ, HasImproperTailIntegral f a I) (hg : ∃ J : ℝ, HasImproperTailIntegral g a J) :
    improperTailIntegral (fun x : ℝ ↦ f x + g x) a =
      improperTailIntegral f a + improperTailIntegral g a := by
  rcases hf, hg with ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
  rw [hI.improperTailIntegral_eq, hJ.improperTailIntegral_eq, (hI.add hJ).improperTailIntegral_eq]

/-- Subtraction for `improperTailIntegral` of convergent improper tail integrals on `[a, ∞)`. -/
theorem improperTailIntegral_sub {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∃ I : ℝ, HasImproperTailIntegral f a I) (hg : ∃ J : ℝ, HasImproperTailIntegral g a J) :
    improperTailIntegral (fun x : ℝ ↦ f x - g x) a =
      improperTailIntegral f a - improperTailIntegral g a := by
  rcases hf, hg with ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
  rw [hI.improperTailIntegral_eq, hJ.improperTailIntegral_eq, (hI.sub hJ).improperTailIntegral_eq]

/-- Finite-prefix splitting for improper tail integrals: when `a ≤ b` and `f` is interval integrable
on `[a, b]`, `f` has improper tail integral `I` on `[a, ∞)` if and only if `f` has improper tail
integral `I - ∫ x in a..b, f x` on `[b, ∞)`. -/
theorem hasImproperTailIntegral_iff_of_le {f : ℝ → ℝ} {a b I : ℝ}
    (hab : a ≤ b) (hint : IntervalIntegrable f volume a b) :
    HasImproperTailIntegral f a I ↔ HasImproperTailIntegral f b (I - ∫ x in a..b, f x) := by
  constructor
  · intro hf
    have hsub : ∀ R : ℝ, b ≤ R → IntervalIntegrable f volume b R := fun R hR ↦
      (hf.1 R (hab.trans hR)).mono_set <| by
        rw [uIcc_of_le hR, uIcc_of_le (hab.trans hR)]; exact Icc_subset_Icc_left hab
    refine ⟨hsub, (hf.2.sub_const (∫ x in a..b, f x)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop b] with R hR
    linarith [intervalIntegral.integral_add_adjacent_intervals hint (hsub R hR)]
  · intro hb
    refine ⟨fun R hR ↦ ?_, ?_⟩
    · rcases le_total R b with hRb | hbR
      · refine hint.mono_set ?_; rw [uIcc_of_le hR, uIcc_of_le hab]; exact Icc_subset_Icc_right hRb
      · exact hint.trans (hb.1 R hbR)
    · have hlim : Tendsto (fun R : ℝ ↦ (∫ x in a..b, f x) + ∫ x in b..R, f x) atTop (𝓝 I) := by
        simpa only [add_sub_cancel] using hb.2.const_add (∫ x in a..b, f x)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop b] with R hR
      exact intervalIntegral.integral_add_adjacent_intervals hint (hb.1 R hR)

private lemma hasImproperTailIntegral_comp_add_right_of {f : ℝ → ℝ} {a c I : ℝ}
    (hf : HasImproperTailIntegral f (a + c) I) :
    HasImproperTailIntegral (fun x : ℝ ↦ f (x + c)) a I :=
  ⟨fun R hR ↦ (IntervalIntegrable.comp_add_right_iff (c := c)).mpr (hf.1 (R + c) (by linarith)),
    (hf.2.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).congr fun _ ↦
      (intervalIntegral.integral_comp_add_right f c).symm⟩

/-- Right-translation invariance of improper tail integrals: `x ↦ f (x + c)` has improper tail
integral `I` on `[a, ∞)` if and only if `f` has improper tail integral `I` on `[a + c, ∞)`. -/
theorem hasImproperTailIntegral_comp_add_right_iff (f : ℝ → ℝ) (a c I : ℝ) :
    HasImproperTailIntegral (fun x : ℝ ↦ f (x + c)) a I ↔ HasImproperTailIntegral f (a + c) I := by
  refine ⟨fun h ↦ ?_, hasImproperTailIntegral_comp_add_right_of⟩
  simpa only [neg_add_cancel_right] using
    hasImproperTailIntegral_comp_add_right_of (f := fun x ↦ f (x + c)) (a := a + c) (c := -c)
      (by simpa only [add_neg_cancel_right] using h)

/-- Any function Lebesgue integrable on `[a, ∞)` has improper tail integral equal to its Bochner
integral `∫ x in Ici a, f x`. -/
theorem IntegrableOn.hasImproperTailIntegral {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Ici a) volume) : HasImproperTailIntegral f a (∫ x in Ici a, f x) := by
  refine ⟨fun R hR ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
    (hf.mono_set fun _ hx ↦ hx.1.le), ?_⟩
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
  exact intervalIntegral_tendsto_integral_Ioi a (hf.mono_set Ioi_subset_Ici_self) tendsto_id

/-! ### Improper Cauchy Principal Values on `[0, ∞)` Around an Interior Pole -/

/-- A function `f : ℝ → ℝ` has improper Cauchy principal value `v` on `[0, ∞)` around `K` if
`0 < K`, for all sufficiently small `ε > 0` the finite integral on `[0, K - ε]` is interval
integrable and the improper tail integral on `[K + ε, ∞)` converges, and the symmetrically excised
sum `(∫ k in 0..(K - ε), f k) + improperTailIntegral f (K + ε)` tends to `v` as `ε → 0⁺`. -/
def HasImproperCauchyPV (f : ℝ → ℝ) (K v : ℝ) : Prop :=
  0 < K ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume 0 (K - ε) ∧ ∃ I : ℝ, HasImproperTailIntegral f (K + ε) I) ∧
    Tendsto (fun ε : ℝ ↦ (∫ k in (0 : ℝ)..(K - ε), f k) + improperTailIntegral f (K + ε))
      (𝓝[>] 0) (𝓝 v)

/-- The improper Cauchy principal value of `f : ℝ → ℝ` on `[0, ∞)` around `K`, or `0` if no such
principal value exists (in particular when `K ≤ 0`). -/
def improperCauchyPV (f : ℝ → ℝ) (K : ℝ) : ℝ :=
  by classical exact if h : ∃ v : ℝ, HasImproperCauchyPV f K v then h.choose else 0

/-- Defining equivalence for `MeasureTheory.HasImproperCauchyPV`. -/
theorem hasImproperCauchyPV_def (f : ℝ → ℝ) (K v : ℝ) :
    HasImproperCauchyPV f K v ↔
      0 < K ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          IntervalIntegrable f volume 0 (K - ε) ∧ ∃ I : ℝ, HasImproperTailIntegral f (K + ε) I) ∧
        Tendsto (fun ε : ℝ ↦ (∫ k in (0 : ℝ)..(K - ε), f k) + improperTailIntegral f (K + ε))
          (𝓝[>] 0) (𝓝 v) := by rfl

/-- Defining formula for `MeasureTheory.improperCauchyPV`. -/
theorem improperCauchyPV_def (f : ℝ → ℝ) (K : ℝ) :
    improperCauchyPV f K =
      @dite ℝ (∃ v : ℝ, HasImproperCauchyPV f K v) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Strict positivity `0 < K` of the interior pole in `HasImproperCauchyPV f K v`. -/
theorem HasImproperCauchyPV.pos {f : ℝ → ℝ} {K v : ℝ} (h : HasImproperCauchyPV f K v) : 0 < K := h.1

/-- Uniqueness of improper Cauchy principal values on `[0, ∞)` around `K`. -/
theorem HasImproperCauchyPV.unique {f : ℝ → ℝ} {K v w : ℝ}
    (hv : HasImproperCauchyPV f K v) (hw : HasImproperCauchyPV f K w) : v = w :=
  tendsto_nhds_unique hv.2.2 hw.2.2

/-- Evaluation of `improperCauchyPV f K` when `HasImproperCauchyPV f K v` holds. -/
theorem HasImproperCauchyPV.improperCauchyPV_eq {f : ℝ → ℝ} {K v : ℝ}
    (hv : HasImproperCauchyPV f K v) : improperCauchyPV f K = v := by
  have hex : ∃ w : ℝ, HasImproperCauchyPV f K w := ⟨v, hv⟩
  simp only [improperCauchyPV, hex, ↓reduceDIte]
  exact hex.choose_spec.unique hv

/-- Fallback value `improperCauchyPV f K = 0` when no improper Cauchy principal value exists. -/
theorem improperCauchyPV_of_not_exists {f : ℝ → ℝ} {K : ℝ}
    (h : ¬ ∃ v : ℝ, HasImproperCauchyPV f K v) : improperCauchyPV f K = 0 := by
  simp only [improperCauchyPV, h, ↓reduceDIte]

/-- Whenever `K ≤ 0`, `improperCauchyPV f K = 0`. -/
theorem improperCauchyPV_of_nonpos (f : ℝ → ℝ) {K : ℝ} (hK : K ≤ 0) : improperCauchyPV f K = 0 :=
  improperCauchyPV_of_not_exists fun ⟨_, hv⟩ ↦ not_lt_of_ge hK hv.pos

/-- For `0 < K`, the zero function has improper Cauchy principal value `0` around `K`. -/
@[simp]
theorem hasImproperCauchyPV_zero {K : ℝ} (hK : 0 < K) :
    HasImproperCauchyPV (fun _ : ℝ ↦ (0 : ℝ)) K 0 :=
  ⟨hK, Eventually.of_forall fun _ ↦ ⟨intervalIntegrable_const, 0, hasImproperTailIntegral_zero _⟩,
    by simp⟩

/-- The improper Cauchy principal value of the zero function on `[0, ∞)` around `K` is `0`. -/
@[simp, grind =]
theorem improperCauchyPV_zero (K : ℝ) : improperCauchyPV (fun _ : ℝ ↦ (0 : ℝ)) K = 0 := by
  rcases le_or_gt K 0 with hK | hK
  · exact improperCauchyPV_of_nonpos _ hK
  · exact (hasImproperCauchyPV_zero hK).improperCauchyPV_eq

/-- Pointwise congruence of `HasImproperCauchyPV` on `[0, ∞) \ {K}`. -/
theorem HasImproperCauchyPV.congr {f g : ℝ → ℝ} {K v : ℝ}
    (hf : HasImproperCauchyPV f K v) (hfg : EqOn f g (Ici 0 \ {K})) :
    HasImproperCauchyPV g K v := by
  have hright : ∀ (ε : ℝ), ε ∈ Ioo 0 K → EqOn f g (Ici (K + ε)) := fun ε hεK k hk ↦ by
    have hk_ge : K + ε ≤ k := hk
    exact hfg ⟨by change 0 ≤ k; linarith [hf.1, hεK.1], fun h : k = K ↦ by linarith [hεK.1]⟩
  refine ⟨hf.1, ?_, hf.2.2.congr' ?_⟩
  · filter_upwards [hf.2.1, Ioo_mem_nhdsGT hf.1] with ε ⟨hint, I, hI⟩ hεK
    refine ⟨hint.congr ?_, I, hI.congr (hright ε hεK)⟩
    rw [uIoc_of_le (by linarith [hεK.2])]
    exact fun k hk ↦ hfg ⟨hk.1.le, fun h : k = K ↦ by linarith [hk.2, hεK.1]⟩
  · filter_upwards [Ioo_mem_nhdsGT hf.1] with ε hεK
    have hint_eq : ∫ k in (0 : ℝ)..(K - ε), f k = ∫ k in (0 : ℝ)..(K - ε), g k := by
      refine intervalIntegral.integral_congr fun k hk ↦ ?_
      rw [uIcc_of_le (by linarith [hεK.2])] at hk
      exact hfg ⟨hk.1, fun h : k = K ↦ by linarith [hk.2, hεK.1]⟩
    rw [hint_eq, improperTailIntegral_congr (hright ε hεK)]

/-- Pointwise congruence of `improperCauchyPV` on `[0, ∞) \ {K}`. -/
theorem improperCauchyPV_congr {f g : ℝ → ℝ} {K : ℝ} (hfg : EqOn f g (Ici 0 \ {K})) :
    improperCauchyPV f K = improperCauchyPV g K := by
  by_cases hex : ∃ v : ℝ, HasImproperCauchyPV f K v
  · rcases hex with ⟨v, hv⟩
    rw [hv.improperCauchyPV_eq, (hv.congr hfg).improperCauchyPV_eq]
  · rw [improperCauchyPV_of_not_exists hex, improperCauchyPV_of_not_exists]
    exact fun ⟨v, hv⟩ ↦ hex ⟨v, hv.congr hfg.symm⟩

/-- Scalar multiplication of improper Cauchy principal values on `[0, ∞)` around `K`. -/
theorem HasImproperCauchyPV.const_mul {f : ℝ → ℝ} {K v : ℝ}
    (hf : HasImproperCauchyPV f K v) (c : ℝ) :
    HasImproperCauchyPV (fun k : ℝ ↦ c * f k) K (c * v) :=
  ⟨hf.1, hf.2.1.mono fun _ ⟨hint, I, hI⟩ ↦ ⟨hint.const_mul c, c * I, hI.const_mul c⟩,
    (hf.2.2.const_mul c).congr fun _ ↦ by
      rw [intervalIntegral.integral_const_mul, improperTailIntegral_const_mul, mul_add]⟩

/-- Negation of improper Cauchy principal values on `[0, ∞)` around `K`. -/
theorem HasImproperCauchyPV.neg {f : ℝ → ℝ} {K v : ℝ} (hf : HasImproperCauchyPV f K v) :
    HasImproperCauchyPV (fun k : ℝ ↦ -f k) K (-v) :=
  ⟨hf.1, hf.2.1.mono fun _ ⟨hint, I, hI⟩ ↦ ⟨hint.neg, -I, hI.neg⟩,
    hf.2.2.neg.congr fun _ ↦ by
      rw [intervalIntegral.integral_neg, improperTailIntegral_neg, neg_add]⟩

/-- Addition of improper Cauchy principal values on `[0, ∞)` around `K`. -/
theorem HasImproperCauchyPV.add {f g : ℝ → ℝ} {K v w : ℝ}
    (hf : HasImproperCauchyPV f K v) (hg : HasImproperCauchyPV g K w) :
    HasImproperCauchyPV (fun k : ℝ ↦ f k + g k) K (v + w) := by
  refine ⟨hf.1, (hf.2.1.and hg.2.1).mono fun _ ⟨⟨hf1, I, hI⟩, ⟨hg1, J, hJ⟩⟩ ↦
    ⟨hf1.add hg1, I + J, hI.add hJ⟩, (hf.2.2.add hg.2.2).congr' ?_⟩
  filter_upwards [hf.2.1, hg.2.1] with ε ⟨hintf, htailf⟩ ⟨hintg, htailg⟩
  rw [intervalIntegral.integral_add hintf hintg, improperTailIntegral_add htailf htailg]; ring

/-- Subtraction of improper Cauchy principal values on `[0, ∞)` around `K`. -/
theorem HasImproperCauchyPV.sub {f g : ℝ → ℝ} {K v w : ℝ}
    (hf : HasImproperCauchyPV f K v) (hg : HasImproperCauchyPV g K w) :
    HasImproperCauchyPV (fun k : ℝ ↦ f k - g k) K (v - w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication for `improperCauchyPV` on `[0, ∞)` around `K`. -/
theorem improperCauchyPV_const_mul (c : ℝ) (f : ℝ → ℝ) (K : ℝ) :
    improperCauchyPV (fun k : ℝ ↦ c * f k) K = c * improperCauchyPV f K := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hex : ∃ v : ℝ, HasImproperCauchyPV f K v
    · rcases hex with ⟨v, hv⟩
      rw [hv.improperCauchyPV_eq, (hv.const_mul c).improperCauchyPV_eq]
    · rw [improperCauchyPV_of_not_exists hex, mul_zero, improperCauchyPV_of_not_exists]
      exact fun ⟨w, hw⟩ ↦ hex ⟨c⁻¹ * w, (hw.const_mul c⁻¹).congr fun k _ ↦
        inv_mul_cancel_left₀ hc (f k)⟩

/-- Negation for `improperCauchyPV` on `[0, ∞)` around `K`. -/
theorem improperCauchyPV_neg (f : ℝ → ℝ) (K : ℝ) :
    improperCauchyPV (fun k : ℝ ↦ -f k) K = -improperCauchyPV f K := by
  simpa only [neg_one_mul] using improperCauchyPV_const_mul (-1) f K

/-- Addition for `improperCauchyPV` of convergent improper Cauchy principal values around `K`. -/
theorem improperCauchyPV_add {f g : ℝ → ℝ} {K : ℝ}
    (hf : ∃ v : ℝ, HasImproperCauchyPV f K v) (hg : ∃ w : ℝ, HasImproperCauchyPV g K w) :
    improperCauchyPV (fun k : ℝ ↦ f k + g k) K =
      improperCauchyPV f K + improperCauchyPV g K := by
  rcases hf, hg with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  rw [hv.improperCauchyPV_eq, hw.improperCauchyPV_eq, (hv.add hw).improperCauchyPV_eq]

/-- Subtraction for `improperCauchyPV` of convergent improper Cauchy principal values around `K`. -/
theorem improperCauchyPV_sub {f g : ℝ → ℝ} {K : ℝ}
    (hf : ∃ v : ℝ, HasImproperCauchyPV f K v) (hg : ∃ w : ℝ, HasImproperCauchyPV g K w) :
    improperCauchyPV (fun k : ℝ ↦ f k - g k) K =
      improperCauchyPV f K - improperCauchyPV g K := by
  rcases hf, hg with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  rw [hv.improperCauchyPV_eq, hw.improperCauchyPV_eq, (hv.sub hw).improperCauchyPV_eq]

private lemma tendsto_integral_sub_add_nhdsGT_zero {f : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (Icc (c - r) (c + r))) :
    Tendsto (fun ε : ℝ ↦ ∫ u in (c - ε)..(c + ε), f u) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C : ℝ := max M 0
  have h0_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  refine squeeze_zero_norm' ?_ (by simpa using (h0_id.const_mul (2 : ℝ)).const_mul C)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hbound : ∀ u ∈ uIoc (c - ε) (c + ε), ‖f u‖ ≤ C := fun u hu ↦ by
    rw [uIoc_of_le (by linarith [hε.1])] at hu
    exact (hM u ⟨by linarith [hu.1, hε.2], by linarith [hu.2, hε.2]⟩).trans (le_max_left M 0)
  calc ‖∫ u in (c - ε)..(c + ε), f u‖ ≤ C * |(c + ε) - (c - ε)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C * (2 * ε) := by
      rw [show (c + ε) - (c - ε) = 2 * ε by ring, abs_of_pos (by linarith [hε.1])]

/-- Consistency with nonsingular improper integrals: if `f` has improper tail integral `I` on
`[0, ∞)` and is continuous on `[0, 2 * K]` for `0 < K`, then `f` has improper Cauchy principal
value `I` on `[0, ∞)` around `K`. -/
theorem HasImproperTailIntegral.hasImproperCauchyPV {f : ℝ → ℝ} {K I : ℝ}
    (hf : HasImproperTailIntegral f 0 I) (hK : 0 < K) (hcont : ContinuousOn f (Icc 0 (2 * K))) :
    HasImproperCauchyPV f K I := by
  have htail_eps : ∀ ε ∈ Ioo 0 K, IntervalIntegrable f volume 0 (K - ε) ∧
      HasImproperTailIntegral f (K + ε) (I - ∫ k in (0 : ℝ)..(K + ε), f k) := fun ε hε ↦
    ⟨hf.intervalIntegrable (by linarith [hε.2]),
      (hasImproperTailIntegral_iff_of_le (by linarith [hK, hε.1])
        (hf.intervalIntegrable (by linarith [hK, hε.1]))).mp hf⟩
  refine ⟨hK, by filter_upwards [Ioo_mem_nhdsGT hK] with ε hε using
      ⟨(htail_eps ε hε).1, _, (htail_eps ε hε).2⟩, ?_⟩
  have hrem : Tendsto (fun ε : ℝ ↦ ∫ k in (K - ε)..(K + ε), f k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_sub_add_nhdsGT_zero hK (by rwa [sub_self, show K + K = 2 * K by ring])
  have hlim : Tendsto (fun ε : ℝ ↦ I - ∫ k in (K - ε)..(K + ε), f k) (𝓝[>] 0) (𝓝 I) := by
    simpa only [sub_zero] using hrem.const_sub I
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hK] with ε hε
  have hint_mid : IntervalIntegrable f volume (K - ε) (K + ε) :=
    (hcont.mono <| by
      rw [uIcc_of_le (by linarith [hε.1])]
      exact fun k hk ↦ ⟨by linarith [hk.1, hε.2], by linarith [hk.2, hε.2]⟩).intervalIntegrable
  rw [((htail_eps ε hε).2).improperTailIntegral_eq]
  linarith [intervalIntegral.integral_add_adjacent_intervals (htail_eps ε hε).1 hint_mid]

private lemma intervalIntegral_sub_one_sq_inv {a b : ℝ} (hab : a ≤ b)
    (hne : ∀ k ∈ Icc a b, k - 1 ≠ 0) :
    ∫ k in a..b, (k - 1)⁻¹ ^ 2 = -(b - 1)⁻¹ - -(a - 1)⁻¹ := by
  have hd : ∀ k ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -(t - 1)⁻¹) ((k - 1)⁻¹ ^ 2) k := fun k hk ↦ by
    have hk_ne : k - 1 ≠ 0 := hne k (uIcc_of_le hab ▸ hk)
    exact ((((hasDerivAt_id' k).sub_const 1).inv hk_ne).neg).congr_deriv (by field_simp [hk_ne])
  have hcont : ContinuousOn (fun k : ℝ ↦ (k - 1)⁻¹ ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) hne) 2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- Even-order pole non-existence: `k ↦ (k - 1)⁻¹ ^ 2` has no improper Cauchy principal value on
`[0, ∞)` around `1`. -/
theorem not_exists_hasImproperCauchyPV_sub_one_sq_inv :
    ¬ ∃ v : ℝ, HasImproperCauchyPV (fun k : ℝ ↦ (k - 1)⁻¹ ^ 2) 1 v := by
  rintro ⟨v, hv⟩
  have hexcised : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∫ k in (0 : ℝ)..(1 - ε), (k - 1)⁻¹ ^ 2) +
        improperTailIntegral (fun k : ℝ ↦ (k - 1)⁻¹ ^ 2) (1 + ε) = 2 * ε⁻¹ - 1 := by
    intro ε hε
    have hleft : ∫ k in (0 : ℝ)..(1 - ε), (k - 1)⁻¹ ^ 2 = ε⁻¹ - 1 := by
      rw [intervalIntegral_sub_one_sq_inv (by linarith [hε.2])
        (fun _ hk ↦ by linarith [hk.2, hε.1])]
      ring
    have htail : HasImproperTailIntegral (fun k : ℝ ↦ (k - 1)⁻¹ ^ 2) (1 + ε) ε⁻¹ := by
      refine ⟨fun R hR ↦ ?_, ?_⟩
      · refine (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) ?_) 2).intervalIntegrable
        rw [uIcc_of_le hR]; exact fun _ hk ↦ by linarith [hk.1, hε.1]
      · have hinv_sub : Tendsto (fun R : ℝ ↦ (R + -1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
        have hinv0 : Tendsto (fun R : ℝ ↦ ε⁻¹ - (R + -1)⁻¹) atTop (𝓝 ε⁻¹) := by
          simpa only [sub_zero] using hinv_sub.const_sub ε⁻¹
        refine hinv0.congr' ?_
        filter_upwards [eventually_ge_atTop (1 + ε)] with R hR
        rw [intervalIntegral_sub_one_sq_inv hR (fun _ hk ↦ by linarith [hk.1, hε.1])]; ring
    rw [hleft, htail.improperTailIntegral_eq]; ring
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * ε⁻¹ - 1) (𝓝[>] 0) (𝓝 v) :=
    hv.2.2.congr' (by filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε; exact hexcised ε hε)
  have hclose : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |2 * ε⁻¹ - 1 - v| < 1 :=
    hlim.eventually (Metric.ball_mem_nhds v one_pos)
  have hη_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (1 / (|v| + 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (|v| + 2))] with ε hε using hε
  obtain ⟨ε, hε_mem, hε_lt⟩ := (hη_ev.and hclose).exists
  have hε_inv : |v| + 2 < ε⁻¹ := by
    have hlt := (lt_div_iff₀ (by positivity)).mp hε_mem.2
    rw [inv_eq_one_div, lt_div_iff₀ hε_mem.1]; linarith
  linarith [(abs_lt.mp hε_lt).1, (abs_lt.mp hε_lt).2, le_abs_self v, abs_nonneg v]

/-! ### Odd-Kernel Principal-Value Shift Reduction -/

private lemma intervalIntegrable_add_div_of_notMem {g : ℝ → ℝ} (hcont : Continuous g)
    (c : ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun u : ℝ ↦ g (u + c) / u) volume a b :=
  (ContinuousOn.div (by fun_prop) continuousOn_id fun _ hu h ↦ h0 (h ▸ hu)).intervalIntegrable

private lemma intervalIntegrable_sub_div_of_notMem {g : ℝ → ℝ} (hcont : Continuous g)
    (c : ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun u : ℝ ↦ g (u - c) / u) volume a b :=
  (ContinuousOn.div (by fun_prop) continuousOn_id fun _ hu h ↦ h0 (h ▸ hu)).intervalIntegrable

private lemma intervalIntegrable_div_sub_of_notMem {g : ℝ → ℝ} (hcont : Continuous g)
    (c : ℝ) {a b : ℝ} (hc : c ∉ uIcc a b) :
    IntervalIntegrable (fun k : ℝ ↦ g k / (k - c)) volume a b :=
  (ContinuousOn.div hcont.continuousOn (by fun_prop) fun k hk h ↦ by
    have hkc : k = c := sub_eq_zero.mp h
    exact hc (hkc ▸ hk)).intervalIntegrable

private lemma intervalIntegrable_div_add_of_notMem {g : ℝ → ℝ} (hcont : Continuous g)
    (c : ℝ) {a b : ℝ} (hc : -c ∉ uIcc a b) :
    IntervalIntegrable (fun k : ℝ ↦ g k / (k + c)) volume a b :=
  (ContinuousOn.div hcont.continuousOn (by fun_prop) fun k hk h ↦ by
    have hkc : k = -c := eq_neg_of_add_eq_zero_left h
    exact hc (hkc ▸ hk)).intervalIntegrable

private lemma tendsto_window_integral_shift_div_zero {g : ℝ → ℝ}
    (htend : Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0)) (c a b : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ u in (R + a)..(R + b), g (u + c) / u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ : ℝ := η / ((|b - a| + 1) * (1 + |c|))
  have hδ_pos : 0 < δ := by positivity
  have htn : Tendsto (fun k : ℝ ↦ ‖g k / k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using htend.norm
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htn.eventually (gt_mem_nhds hδ_pos))
  filter_upwards [eventually_ge_atTop (max (M - min a b - c) (|c| + 1 - min a b))] with R hR
  have hbound : ∀ u ∈ uIoc (R + a) (R + b), ‖g (u + c) / u‖ ≤ δ * (1 + |c|) := by
    intro u hu
    have hu_min : R + min a b ≤ u := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]; rw [uIoc_of_le (by linarith)] at hu; exact hu.1.le
      · rw [min_eq_right hab]; rw [uIoc_of_ge (by linarith)] at hu; exact hu.1.le
    have hu_ge : |c| + 1 ≤ u := by linarith [le_max_right (M - min a b - c) (|c| + 1 - min a b)]
    have hu_pos : 0 < u := by linarith [abs_nonneg c]
    have huc_ge : M ≤ u + c := by linarith [le_max_left (M - min a b - c) (|c| + 1 - min a b)]
    have huc_pos : 0 < u + c := by linarith [neg_abs_le c]
    have hquot : ‖g (u + c) / (u + c)‖ ≤ δ := (hM (u + c) huc_ge).le
    have hfactor : g (u + c) / u = (g (u + c) / (u + c)) * (1 + c / u) := by
      field_simp [hu_pos.ne', huc_pos.ne']
    have h1c : ‖1 + c / u‖ ≤ 1 + |c| := by
      calc ‖1 + c / u‖ ≤ ‖(1 : ℝ)‖ + ‖c / u‖ := norm_add_le _ _
        _ = 1 + |c| / u := by rw [norm_one, Real.norm_eq_abs, abs_div, abs_of_pos hu_pos]
        _ ≤ 1 + |c| / 1 := by gcongr; linarith [abs_nonneg c]
        _ = 1 + |c| := by ring
    rw [hfactor, norm_mul]
    exact mul_le_mul hquot h1c (norm_nonneg _) hδ_pos.le
  rw [Real.dist_eq, sub_zero]
  calc ‖∫ u in (R + a)..(R + b), g (u + c) / u‖
      ≤ δ * (1 + |c|) * |(R + b) - (R + a)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = δ * (1 + |c|) * |b - a| := by rw [show (R + b) - (R + a) = b - a by ring]
    _ < δ * (1 + |c|) * (|b - a| + 1) := by gcongr; linarith
    _ = η := by dsimp only [δ]; field_simp [show (|b - a| + 1) * (1 + |c|) ≠ 0 by positivity]

private lemma tendsto_integral_zero_shift_div {K s : ℝ} {g : ℝ → ℝ}
    (hs : s ^ 2 = 1) (hsym : ∀ k : ℝ, g (-k) = -s * g k) (hdiff : DifferentiableAt ℝ g K) :
    Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, (g (u + K) + s * g (u - K)) / u) (𝓝[>] 0) (𝓝 0) := by
  set H : ℝ → ℝ := fun u ↦ (g (u + K) + s * g (u - K)) / u
  set h : ℝ → ℝ := fun u ↦ g (u + K) + s * g (u - K)
  set L : ℝ := 2 * deriv g K
  have hh_eq : h = fun u : ℝ ↦ g (u + K) - g (K - u) := by
    funext u; dsimp only [h]
    rw [show u - K = -(K - u) by ring, hsym (K - u)]
    linear_combination -g (K - u) * hs
  have hh0 : h 0 = 0 := by simp [hh_eq]
  have hd_h : HasDerivAt h L 0 := by
    rw [hh_eq]
    have hd1 : HasDerivAt (fun u : ℝ ↦ g (u + K)) (deriv g K * 1) 0 :=
      (by simpa only [zero_add] using hdiff.hasDerivAt : HasDerivAt g _ ((0 : ℝ) + K)).comp
        0 ((hasDerivAt_id' (0 : ℝ)).add_const K)
    have hd2 : HasDerivAt (fun u : ℝ ↦ g (K - u)) (deriv g K * (0 - 1)) 0 :=
      (by simpa only [sub_zero] using hdiff.hasDerivAt : HasDerivAt g _ (K - (0 : ℝ))).comp
        0 ((hasDerivAt_const (0 : ℝ) K).sub (hasDerivAt_id' (0 : ℝ)))
    exact (hd1.sub hd2).congr_deriv (by dsimp only [L]; ring)
  have hslope : Tendsto H (𝓝[≠] 0) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd_h).congr fun u ↦ by
      simp only [zero_add, hh0, sub_zero, smul_eq_mul, inv_mul_eq_div]; rfl
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hslope (Metric.ball_mem_nhds L one_pos))
  have h0_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  refine squeeze_zero_norm' ?_ (by simpa using h0_id.const_mul (|L| + 1))
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  have hbound : ∀ u ∈ uIoc 0 ε, ‖H u‖ ≤ |L| + 1 := by
    intro u hu
    rw [uIoc_of_le hε.1.le] at hu
    have hHu_ball : H u ∈ Metric.ball L 1 := hδ_sub
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_lt hε.2,
        hu.1.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq] at hHu_ball
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (H u) L]
  calc ‖∫ u in (0 : ℝ)..ε, H u‖ ≤ (|L| + 1) * |ε - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (|L| + 1) * ε := by rw [sub_zero, abs_of_pos hε.1]

private lemma zero_notMem_uIcc_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (0 : ℝ) ∉ uIcc a b :=
  fun hmem ↦ by rcases mem_uIcc.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma hasImproperTailIntegral_partial_fraction {K s I ε : ℝ} {g : ℝ → ℝ}
    (hK : 0 < K) (hε : ε ∈ Ioo 0 K) (hcont : Continuous g)
    (htend : Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0))
    (htail : HasImproperTailIntegral (fun k : ℝ ↦ (g (k + K) + s * g (k - K)) / k) 0 I) :
    HasImproperTailIntegral (fun k : ℝ ↦ g k / (k - K) + s * (g k / (k + K))) (K + ε)
      (I - (∫ u in (0 : ℝ)..ε, (g (u + K) + s * g (u - K)) / u) -
        s * ∫ u in ε..(2 * K + ε), g (u - K) / u) := by
  set φ : ℝ → ℝ := fun k ↦ g k / (k - K) + s * (g k / (k + K))
  set H : ℝ → ℝ := fun u ↦ (g (u + K) + s * g (u - K)) / u
  have h2K_pos : 0 < 2 * K + ε := by linarith [hε.1]
  have hint1 : ∀ R : ℝ, K + ε ≤ R →
      IntervalIntegrable (fun k : ℝ ↦ g k / (k - K)) volume (K + ε) R := fun R hR ↦
    intervalIntegrable_div_sub_of_notMem hcont K <| by
      rw [uIcc_of_le hR]; exact fun hk ↦ by linarith [hk.1, hε.1]
  have hint2 : ∀ R : ℝ, K + ε ≤ R →
      IntervalIntegrable (fun k : ℝ ↦ g k / (k + K)) volume (K + ε) R := fun R hR ↦
    intervalIntegrable_div_add_of_notMem hcont K <| by
      rw [uIcc_of_le hR]; intro hk; have hneg : -K ≥ K + ε := hk.1; linarith [hε.1]
  have hH_eps : HasImproperTailIntegral H ε (I - ∫ u in (0 : ℝ)..ε, H u) :=
    (hasImproperTailIntegral_iff_of_le hε.1.le (htail.intervalIntegrable hε.1.le)).mp htail
  have hwin1 : Tendsto (fun R : ℝ ↦ ∫ u in (R - K)..R, g (u + K) / u) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using tendsto_window_integral_shift_div_zero htend K (-K) 0
  have hwin2 : Tendsto (fun R : ℝ ↦ ∫ u in R..(R + K), g (u - K) / u) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using tendsto_window_integral_shift_div_zero htend (-K) 0 K
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      (∫ u in ε..R, H u) - s * (∫ u in ε..(2 * K + ε), g (u - K) / u) -
        (∫ u in (R - K)..R, g (u + K) / u) + s * (∫ u in R..(R + K), g (u - K) / u))
      atTop (𝓝 (I - (∫ u in (0 : ℝ)..ε, H u) - s * ∫ u in ε..(2 * K + ε), g (u - K) / u)) := by
    simpa using ((hH_eps.tendsto.sub_const _).sub hwin1).add (hwin2.const_mul s)
  refine ⟨fun R hR ↦ (hint1 R hR).add ((hint2 R hR).const_mul s), hlim_rhs.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 * K + ε)] with R hR
  have hR_pos : 0 < R := by linarith
  have hRK_pos : 0 < R - K := by linarith [hε.1]
  have hRpK_pos : 0 < R + K := by linarith
  have hsub1 : ∫ k in (K + ε)..R, g k / (k - K) = ∫ u in ε..(R - K), g (u + K) / u := by
    have hc := intervalIntegral.integral_comp_add_right (fun k ↦ g k / (k - K)) K
      (a := ε) (b := R - K)
    rw [show ε + K = K + ε by ring, sub_add_cancel] at hc
    exact hc.symm.trans
      (intervalIntegral.integral_congr fun _ _ ↦ by simp only [add_sub_cancel_right])
  have hsub2 : ∫ k in (K + ε)..R, g k / (k + K) = ∫ u in (2 * K + ε)..(R + K), g (u - K) / u := by
    have hc := intervalIntegral.integral_comp_add_right (fun u ↦ g (u - K) / u) K
      (a := K + ε) (b := R)
    rw [show K + ε + K = 2 * K + ε by ring] at hc
    exact (intervalIntegral.integral_congr fun _ _ ↦ by simp only [add_sub_cancel_right]).trans hc
  have hadj_plus := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_add_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hε.1 hRK_pos))
    (intervalIntegrable_add_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hRK_pos hR_pos))
  have hadj_minus1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hε.1 h2K_pos))
    (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos h2K_pos hR_pos))
  have hadj_minus2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos h2K_pos hR_pos))
    (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hR_pos hRpK_pos))
  have hH_split : ∫ u in ε..R, H u =
      (∫ u in ε..R, g (u + K) / u) + s * ∫ u in ε..R, g (u - K) / u := by
    have hpt : ∀ u : ℝ, H u = g (u + K) / u + s * (g (u - K) / u) := fun u ↦ by dsimp [H]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
        (intervalIntegrable_add_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hε.1 hR_pos))
        ((intervalIntegrable_sub_div_of_notMem hcont K
          (zero_notMem_uIcc_of_pos hε.1 hR_pos)).const_mul s),
      intervalIntegral.integral_const_mul]
  have hφ_split : ∫ k in (K + ε)..R, φ k =
      (∫ k in (K + ε)..R, g k / (k - K)) + s * ∫ k in (K + ε)..R, g k / (k + K) := by
    dsimp only [φ]
    rw [intervalIntegral.integral_add (hint1 R (by linarith)) ((hint2 R (by linarith)).const_mul s),
      intervalIntegral.integral_const_mul]
  rw [hφ_split, hsub1, hsub2, hH_split]
  linear_combination -hadj_plus + s * (-hadj_minus1 + hadj_minus2)

private lemma hasImproperCauchyPV_partial_fraction {K s I : ℝ} {g : ℝ → ℝ}
    (hK : 0 < K) (hs : s ^ 2 = 1) (hsym : ∀ k : ℝ, g (-k) = -s * g k)
    (hcont : Continuous g) (hdiff : DifferentiableAt ℝ g K)
    (htend : Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0))
    (htail : HasImproperTailIntegral (fun k : ℝ ↦ (g (k + K) + s * g (k - K)) / k) 0 I) :
    HasImproperCauchyPV (fun k : ℝ ↦ g k / (k - K) + s * (g k / (k + K))) K I := by
  set φ : ℝ → ℝ := fun k ↦ g k / (k - K) + s * (g k / (k + K))
  set H : ℝ → ℝ := fun u ↦ (g (u + K) + s * g (u - K)) / u
  have hleft_piece : ∀ ε ∈ Ioo 0 K, IntervalIntegrable φ volume 0 (K - ε) ∧
      ∫ k in (0 : ℝ)..(K - ε), φ k = s * ∫ u in ε..(2 * K - ε), g (u - K) / u := by
    intro ε hε
    have hle : (0 : ℝ) ≤ K - ε := by linarith [hε.2]
    have h2Km_pos : 0 < 2 * K - ε := by linarith [hε.2]
    have hint1 : IntervalIntegrable (fun k : ℝ ↦ g k / (k - K)) volume 0 (K - ε) :=
      intervalIntegrable_div_sub_of_notMem hcont K <| by
        rw [uIcc_of_le hle]; exact fun hk ↦ by linarith [hk.2, hε.1]
    have hint2 : IntervalIntegrable (fun k : ℝ ↦ g k / (k + K)) volume 0 (K - ε) :=
      intervalIntegrable_div_add_of_notMem hcont K <| by
        rw [uIcc_of_le hle]; intro hk; have hneg : -K ≥ 0 := hk.1; linarith
    refine ⟨hint1.add (hint2.const_mul s), ?_⟩
    have hrefl : ∫ k in (0 : ℝ)..(K - ε), g k / (k - K) = s * ∫ u in ε..K, g (u - K) / u := by
      have hc := intervalIntegral.integral_comp_sub_left (fun k ↦ g k / (k - K)) K (a := ε) (b := K)
      rw [sub_self] at hc; rw [← hc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change g (K - u) / (K - u - K) = s * (g (u - K) / u)
      rw [show K - u = -(u - K) by ring, hsym (u - K), show -(u - K) - K = -u by ring]; ring
    have hshift : ∫ k in (0 : ℝ)..(K - ε), g k / (k + K) =
        ∫ u in K..(2 * K - ε), g (u - K) / u := by
      have hc := intervalIntegral.integral_comp_add_right (fun u ↦ g (u - K) / u) K
        (a := 0) (b := K - ε)
      rw [zero_add, show K - ε + K = 2 * K - ε by ring] at hc
      exact (intervalIntegral.integral_congr fun _ _ ↦ by simp only [add_sub_cancel_right]).trans hc
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hε.1 hK))
      (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hK h2Km_pos))
    dsimp only [φ]
    rw [intervalIntegral.integral_add hint1 (hint2.const_mul s),
      intervalIntegral.integral_const_mul, hrefl, hshift, ← mul_add, hadj]
  refine ⟨hK, by filter_upwards [Ioo_mem_nhdsGT hK] with ε hε using
      ⟨(hleft_piece ε hε).1, _, hasImproperTailIntegral_partial_fraction hK hε hcont htend htail⟩,
    ?_⟩
  have hrem1 : Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, H u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_zero_shift_div hs hsym hdiff
  have hrem2 : Tendsto (fun ε : ℝ ↦ ∫ u in (2 * K - ε)..(2 * K + ε), g (u - K) / u)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_sub_add_nhdsGT_zero hK
      (ContinuousOn.div (by fun_prop) continuousOn_id fun _ hu _ ↦ by linarith [hu.1])
  have hlim_sum : Tendsto (fun ε : ℝ ↦
      I - (∫ u in (0 : ℝ)..ε, H u) - s * ∫ u in (2 * K - ε)..(2 * K + ε), g (u - K) / u)
      (𝓝[>] 0) (𝓝 I) := by
    simpa using (hrem1.const_sub I).sub (hrem2.const_mul s)
  refine hlim_sum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hK] with ε hε
  have h2Km_pos : 0 < 2 * K - ε := by linarith [hε.2]
  have h2Kp_pos : 0 < 2 * K + ε := by linarith [hε.1]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos hε.1 h2Km_pos))
    (intervalIntegrable_sub_div_of_notMem hcont K (zero_notMem_uIcc_of_pos h2Km_pos h2Kp_pos))
  rw [(hleft_piece ε hε).2,
    (hasImproperTailIntegral_partial_fraction hK hε hcont htend htail).improperTailIntegral_eq]
  linear_combination -s * hadj

/-- **Odd-kernel principal-value shift reduction**: if `0 < K`, `g : ℝ → ℝ` is odd, continuous on
`ℝ`, and differentiable at `K`, with `g k / k → 0` as `k → +∞`, and the combined shifted kernel
`k ↦ (g (k + K) + g (k - K)) / k` has improper tail integral `I` on `[0, ∞)`, then
`k ↦ k / (k ^ 2 - K ^ 2) * g k` has improper Cauchy principal value `I / 2` on `[0, ∞)` around `K`.
-/
theorem hasImproperCauchyPV_div_sq_sub_sq_of_odd {K I : ℝ} {g : ℝ → ℝ} (hK : 0 < K)
    (hodd : ∀ k : ℝ, g (-k) = -g k) (hcont : Continuous g) (hdiff : DifferentiableAt ℝ g K)
    (htend : Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0))
    (htail : HasImproperTailIntegral (fun k : ℝ ↦ (g (k + K) + g (k - K)) / k) 0 I) :
    HasImproperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * g k) K (I / 2) := by
  have hpv := hasImproperCauchyPV_partial_fraction (g := g) (s := 1) hK (by norm_num)
    (fun k ↦ by simp [hodd k]) hcont hdiff htend (by simpa only [one_mul] using htail)
  have hmul : HasImproperCauchyPV
      (fun k : ℝ ↦ (1 / 2 : ℝ) * (g k / (k - K) + 1 * (g k / (k + K)))) K (I / 2) := by
    simpa only [one_div, inv_mul_eq_div] using hpv.const_mul (1 / 2 : ℝ)
  refine hmul.congr fun k hk ↦ ?_
  have hk_ne_K : k - K ≠ 0 := sub_ne_zero.mpr hk.2
  have hk_ne_negK : k + K ≠ 0 := by have hk0 : 0 ≤ k := hk.1; linarith
  have hsq_ne : k ^ 2 - K ^ 2 ≠ 0 := sq_sub_sq k K ▸ mul_ne_zero hk_ne_negK hk_ne_K
  change (1 / 2 : ℝ) * (g k / (k - K) + 1 * (g k / (k + K))) = k / (k ^ 2 - K ^ 2) * g k
  field_simp [hk_ne_K, hk_ne_negK, hsq_ne]; ring

/-- Value form of the odd-kernel principal-value shift reduction for `improperCauchyPV`. -/
theorem improperCauchyPV_div_sq_sub_sq_of_odd {K I : ℝ} {g : ℝ → ℝ} (hK : 0 < K)
    (hodd : ∀ k : ℝ, g (-k) = -g k) (hcont : Continuous g) (hdiff : DifferentiableAt ℝ g K)
    (htend : Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0))
    (htail : HasImproperTailIntegral (fun k : ℝ ↦ (g (k + K) + g (k - K)) / k) 0 I) :
    improperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * g k) K = I / 2 :=
  (hasImproperCauchyPV_div_sq_sub_sq_of_odd hK hodd hcont hdiff htend htail).improperCauchyPV_eq

/-- Non-integrability of a simple pole at the origin: if `h` is continuous at `0` with `h 0 ≠ 0`,
then `k ↦ h k / k` is not interval integrable on `[0, 1]`. -/
theorem not_intervalIntegrable_div_self_of_continuousAt_ne_zero {h : ℝ → ℝ}
    (hcont : ContinuousAt h 0) (hne : h 0 ≠ 0) :
    ¬ IntervalIntegrable (fun k : ℝ ↦ h k / k) volume 0 1 := by
  intro hint
  have hc_pos : 0 < |h 0| / 2 := by positivity [abs_pos.mpr hne]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    Metric.mem_nhds_iff.mp (hcont.eventually (Metric.ball_mem_nhds (h 0) hc_pos))
  set δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := by positivity
  have hint_norm : IntegrableOn (fun k : ℝ ↦ ‖h k / k‖) (Ioc 0 δ) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint.norm).mono_set
      (Ioc_subset_Ioc_right ((min_le_left _ _).trans (by norm_num)))
  set M : ℝ := ∫ k in Ioc 0 δ, ‖h k / k‖
  set C : ℝ := max M 0 / (|h 0| / 2) + 1
  set ε : ℝ := δ * Real.exp (-C)
  have hε_pos : 0 < ε := mul_pos hδ_pos (Real.exp_pos _)
  have hε_lt_δ : ε < δ :=
    mul_lt_of_lt_one_right hδ_pos (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hint_εδ : IntervalIntegrable (fun k : ℝ ↦ ‖h k / k‖) volume ε δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε_lt_δ.le).mpr
      (hint_norm.mono_set (Ioc_subset_Ioc_left (le_of_lt hε_pos)))
  have hupper : ∫ k in ε..δ, ‖h k / k‖ ≤ M := by
    rw [intervalIntegral.integral_of_le hε_lt_δ.le]
    exact setIntegral_mono_set hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_left (le_of_lt hε_pos)))
  have hc_inv : ContinuousOn (fun k : ℝ ↦ k⁻¹) (uIcc ε δ) := by
    rw [uIcc_of_le hε_lt_δ.le]
    exact ContinuousOn.inv₀ continuousOn_id fun _ hk ↦ (hε_pos.trans_le hk.1).ne'
  have hlog : ∫ k in ε..δ, (|h 0| / 2) * k⁻¹ = (|h 0| / 2) * C := by
    have hd : ∀ k ∈ uIcc ε δ, HasDerivAt Real.log k⁻¹ k := fun k hk ↦
      Real.hasDerivAt_log (hε_pos.trans_le ((uIcc_of_le hε_lt_δ.le ▸ hk).1)).ne'
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable,
      Real.log_mul hδ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlower : (|h 0| / 2) * C ≤ ∫ k in ε..δ, ‖h k / k‖ := by
    rw [← hlog]
    refine intervalIntegral.integral_mono_on hε_lt_δ.le
      (continuousOn_const.mul hc_inv).intervalIntegrable hint_εδ fun k hk ↦ ?_
    have hk_pos : 0 < k := hε_pos.trans_le hk.1
    have hdist : |h k - h 0| < |h 0| / 2 := hδ₀_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hk_pos]
      linarith [hk.2, min_le_right (1 / 2) (δ₀ / 2)]
    have hhk_ge : |h 0| / 2 ≤ |h k| := by
      linarith [abs_sub_comm (h k) (h 0) ▸ abs_sub_abs_le_abs_sub (h 0) (h k)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk_pos, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hhk_ge hk_pos.le
  have hprod : (|h 0| / 2) * C = max M 0 + |h 0| / 2 := by dsimp only [C]; field_simp [hc_pos.ne']
  linarith [le_max_left M 0]

/-- Necessity of combining the two shifted branches in `hasImproperCauchyPV_div_sq_sub_sq_of_odd`:
if `g` is continuous and `g K ≠ 0`, `k ↦ g (k + K) / k` is not interval integrable on `[0, 1]`. -/
theorem not_intervalIntegrable_shift_div_self {g : ℝ → ℝ} {K : ℝ}
    (hcont : Continuous g) (hne : g K ≠ 0) :
    ¬ IntervalIntegrable (fun k : ℝ ↦ g (k + K) / k) volume 0 1 :=
  not_intervalIntegrable_div_self_of_continuousAt_ne_zero
    ((hcont.comp (continuous_id.add continuous_const)).continuousAt) (by simpa using hne)

end MeasureTheory

namespace Real

/-! ### Signed Dirichlet Integral and Trigonometric Principal-Value Formulas -/

private lemma intervalIntegrable_sin_mul_div_right (x a b : ℝ) :
    IntervalIntegrable (fun k : ℝ ↦ sin (k * x) / k) volume a b := by
  refine (intervalIntegrable_const (c := |x|)).mono_fun
    (by fun_prop : Measurable fun k : ℝ ↦ sin (k * x) / k).aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  simp only [Real.norm_eq_abs, abs_abs]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hk)]
    exact abs_sin_le_abs.trans_eq (by rw [abs_mul, mul_comm])

/-- **Signed Dirichlet integral**: for every `x : ℝ`, `k ↦ sin (k * x) / k` has improper tail
integral `π / 2 * sign x` on `[0, ∞)`. -/
theorem hasImproperTailIntegral_sin_mul_div (x : ℝ) :
    HasImproperTailIntegral (fun k : ℝ ↦ sin (k * x) / k) 0 (π / 2 * Real.sign x) := by
  refine ⟨fun R _ ↦ intervalIntegrable_sin_mul_div_right x 0 R, ?_⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, mul_neg_one]
    have hpos := TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (neg_pos.mpr hx)
    refine hpos.neg.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    change -(sin (-x * k) / k) = sin (k * x) / k
    rw [show -x * k = -(k * x) by ring, sin_neg, neg_div, neg_neg]
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hx, mul_one]
    exact (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hx).congr fun _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ by simp only [mul_comm]

/-- Value of the improper tail integral of `k ↦ sin (k * x) / k` on `[0, ∞)`. -/
@[simp]
theorem improperTailIntegral_sin_mul_div (x : ℝ) :
    improperTailIntegral (fun k : ℝ ↦ sin (k * x) / k) 0 = π / 2 * Real.sign x :=
  (hasImproperTailIntegral_sin_mul_div x).improperTailIntegral_eq

private lemma tendsto_abs_le_one_div_atTop {g : ℝ → ℝ} (hb : ∀ k : ℝ, |g k| ≤ 1) :
    Tendsto (fun k : ℝ ↦ g k / k) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hk, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (hb k) hk.le

/-- **Sine Cauchy principal-value integral**: for every `0 < K` and `x : ℝ`,
`k ↦ k / (k ^ 2 - K ^ 2) * sin (k * x)` has improper Cauchy principal value
`π / 2 * cos (K * x) * sign x` on `[0, ∞)` around `K`. -/
theorem hasImproperCauchyPV_mul_div_sq_sub_sq_sin {K : ℝ} (hK : 0 < K) (x : ℝ) :
    HasImproperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * sin (k * x)) K
      (π / 2 * cos (K * x) * Real.sign x) := by
  have htail : HasImproperTailIntegral (fun k : ℝ ↦ (sin ((k + K) * x) + sin ((k - K) * x)) / k) 0
      (π * cos (K * x) * Real.sign x) := by
    have hsum : (fun k : ℝ ↦ (sin ((k + K) * x) + sin ((k - K) * x)) / k) =
        fun k : ℝ ↦ (2 * cos (K * x)) * (sin (k * x) / k) := by
      funext k; rw [show sin ((k + K) * x) + sin ((k - K) * x) = 2 * cos (K * x) * sin (k * x) by
        rw [add_mul, sub_mul, sin_add, sin_sub]; ring, mul_div_assoc]
    rw [hsum, show π * cos (K * x) * Real.sign x =
      (2 * cos (K * x)) * (π / 2 * Real.sign x) by ring]
    exact (hasImproperTailIntegral_sin_mul_div x).const_mul (2 * cos (K * x))
  have hpv := MeasureTheory.hasImproperCauchyPV_div_sq_sub_sq_of_odd (g := fun k ↦ sin (k * x))
    hK (fun k ↦ by rw [neg_mul, sin_neg]) (continuous_sin.comp (continuous_id.mul continuous_const))
    ((hasDerivAt_id' K).mul_const x).sin.differentiableAt
    (tendsto_abs_le_one_div_atTop fun _ ↦ abs_sin_le_one _) htail
  rwa [show π * cos (K * x) * Real.sign x / 2 = π / 2 * cos (K * x) * Real.sign x by ring] at hpv

/-- Evaluation of `improperCauchyPV` for `k ↦ k / (k ^ 2 - K ^ 2) * sin (k * x)`. -/
theorem improperCauchyPV_mul_div_sq_sub_sq_sin {K : ℝ} (hK : 0 < K) (x : ℝ) :
    improperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * sin (k * x)) K =
      π / 2 * cos (K * x) * Real.sign x :=
  (hasImproperCauchyPV_mul_div_sq_sub_sq_sin hK x).improperCauchyPV_eq

/-- Normalized sine Cauchy principal-value identity: for `0 < K` and `x : ℝ`,
`2 / π * improperCauchyPV (fun k ↦ k / (k ^ 2 - K ^ 2) * sin (k * x)) K = cos (K * x) * sign x`. -/
theorem two_div_pi_mul_improperCauchyPV_sin {K : ℝ} (hK : 0 < K) (x : ℝ) :
    2 / π * improperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * sin (k * x)) K =
      cos (K * x) * Real.sign x := by
  rw [improperCauchyPV_mul_div_sq_sub_sq_sin hK x]; field_simp [pi_ne_zero]

/-- **Cosine Cauchy principal-value integral**: for every `0 < K` and `α : ℝ`,
`k ↦ cos (α * k) / (k ^ 2 - K ^ 2)` has improper Cauchy principal value
`-(π * sin (α * K)) / (2 * K) * sign α` on `[0, ∞)` around `K`. -/
theorem hasImproperCauchyPV_cos_div_sq_sub_sq {K : ℝ} (hK : 0 < K) (α : ℝ) :
    HasImproperCauchyPV (fun k : ℝ ↦ cos (α * k) / (k ^ 2 - K ^ 2)) K
      (-(π * sin (α * K)) / (2 * K) * Real.sign α) := by
  have htail : HasImproperTailIntegral
      (fun k : ℝ ↦ (cos (α * (k + K)) + -1 * cos (α * (k - K))) / k) 0
      (-(π * sin (α * K)) * Real.sign α) := by
    have hdiff_id : (fun k : ℝ ↦ (cos (α * (k + K)) + -1 * cos (α * (k - K))) / k) =
        fun k : ℝ ↦ (-2 * sin (α * K)) * (sin (k * α) / k) := by
      funext k
      have htrig : cos (α * (k + K)) + -1 * cos (α * (k - K)) = -2 * sin (α * K) * sin (k * α) := by
        rw [mul_add, mul_sub, cos_add, cos_sub, mul_comm k α]; ring
      rw [htrig, mul_div_assoc]
    rw [hdiff_id, show -(π * sin (α * K)) * Real.sign α =
      (-2 * sin (α * K)) * (π / 2 * Real.sign α) by ring]
    exact (hasImproperTailIntegral_sin_mul_div α).const_mul (-2 * sin (α * K))
  have hpv := MeasureTheory.hasImproperCauchyPV_partial_fraction
    (g := fun k ↦ cos (α * k)) (s := -1) hK (by norm_num) (fun k ↦ by rw [mul_neg, cos_neg]; ring)
    (continuous_cos.comp (continuous_const.mul continuous_id))
    ((hasDerivAt_id' K).const_mul α).cos.differentiableAt
    (tendsto_abs_le_one_div_atTop fun _ ↦ abs_cos_le_one _) htail
  have hmul : HasImproperCauchyPV
      (fun k : ℝ ↦ (1 / (2 * K)) * (cos (α * k) / (k - K) + -1 * (cos (α * k) / (k + K)))) K
      (-(π * sin (α * K)) / (2 * K) * Real.sign α) := by
    simpa only [show (1 / (2 * K)) * (-(π * sin (α * K)) * Real.sign α) =
      -(π * sin (α * K)) / (2 * K) * Real.sign α by ring] using hpv.const_mul (1 / (2 * K))
  refine hmul.congr fun k hk ↦ ?_
  have hk_ne_K : k - K ≠ 0 := sub_ne_zero.mpr hk.2
  have hk_ne_negK : k + K ≠ 0 := by have hk0 : 0 ≤ k := hk.1; linarith
  have hsq_ne : k ^ 2 - K ^ 2 ≠ 0 := sq_sub_sq k K ▸ mul_ne_zero hk_ne_negK hk_ne_K
  change (1 / (2 * K)) * (cos (α * k) / (k - K) + -1 * (cos (α * k) / (k + K))) =
    cos (α * k) / (k ^ 2 - K ^ 2)
  field_simp [hK.ne', hk_ne_K, hk_ne_negK, hsq_ne]; ring

/-- Evaluation of `improperCauchyPV` for the cosine kernel `k ↦ cos (α * k) / (k ^ 2 - K ^ 2)`. -/
theorem improperCauchyPV_cos_div_sq_sub_sq {K : ℝ} (hK : 0 < K) (α : ℝ) :
    improperCauchyPV (fun k : ℝ ↦ cos (α * k) / (k ^ 2 - K ^ 2)) K =
      -(π * sin (α * K)) / (2 * K) * Real.sign α :=
  (hasImproperCauchyPV_cos_div_sq_sub_sq hK α).improperCauchyPV_eq

end Real
end
end
