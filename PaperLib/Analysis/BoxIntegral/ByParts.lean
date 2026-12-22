module

public import PaperLib.Analysis.BoxIntegral.Variation

/-!
# Indefinite Henstock Primitives, Integration by Parts, and the Multiplier Theorem

This module develops the one-dimensional calculus of oriented Henstock–Kurzweil interval integrals:
the totalized indefinite primitive `henstockPrimitive f a t`, Chasles increment laws, Hake–Saks–
Henstock continuity without absolute integrability, continuity-point differentiability (Fundamental
Theorem of Calculus Part I), symmetric bilinear integration by parts with countable exceptional
sets, and the Sargent–Gordon–Henstock multiplier theorem without primitive differentiability.

## Main declarations

* `TauCeti.BoxIntegral.henstockPrimitive`: indefinite oriented Henstock–Kurzweil primitive `∫_a^t f`
  (returning `0` when `f` is not Henstock–Kurzweil integrable from `a` to `t`).
* `HenstockIntervalIntegrable.hasHenstockIntervalIntegral_sub_henstockPrimitive`,
  `TauCeti.BoxIntegral.HenstockIntervalIntegrable.henstockPrimitive_sub_henstockPrimitive`: Chasles
  increment formulas across arbitrary `s, t ∈ uIcc a b`.
* `TauCeti.BoxIntegral.HenstockIntervalIntegrable.continuousOn_henstockPrimitive`:
  Hake–Saks–Henstock
  continuity of `henstockPrimitive f a` on `uIcc a b`.
* `TauCeti.BoxIntegral.HenstockIntervalIntegrable.hasDerivWithinAt_henstockPrimitive`,
  `TauCeti.BoxIntegral.HenstockIntervalIntegrable.hasDerivAt_henstockPrimitive`: Fundamental Theorem
  of Calculus Part I at continuity points of `f`.
* `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_bilinear_add_deriv`,
  `TauCeti.BoxIntegral.henstockIntervalIntegrable_bilinear_iff`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_bilinear_by_parts_left`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_bilinear_by_parts_right`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_bilinear_of_intervalIntegrable_left`: bilinear
  integration by parts with countable exceptional sets.
* `TauCeti.BoxIntegral.intervalIntegrable_bilinear_henstockPrimitive`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_bilinear_multiplier`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_smul_multiplier`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_mul_multiplier`: Sargent–Gordon–Henstock
  multiplier theorem for Lipschitz multipliers with Bochner-integrable derivatives.
* `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_one_add_mul_deriv_oscillatoryPrimitive`,
  `TauCeti.BoxIntegral.not_intervalIntegrable_one_add_mul_deriv_oscillatoryPrimitive`: explicit
  non-Lebesgue Henstock–Kurzweil integrable product `(1 + t) w'(t)` on `[0, 1]`.

## References

* Wei Liu, Muhammad Aamir Ali, Yanrong An, *New Interval Calculus with Application to Interval
  Differential Equations*, arXiv:2511.21696 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter Metric MeasureTheory BoxIntegral
open scoped NNReal ENNReal Topology BoxIntegral

namespace TauCeti.BoxIntegral

/-! ### Indefinite oriented Henstock–Kurzweil primitive -/

section Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {a b s t : ℝ} {y : E}

/-- The indefinite oriented Henstock–Kurzweil primitive `∫_a^t f`: the unique vector `y : E`
satisfying `HasHenstockIntervalIntegral f a t y` when `HenstockIntervalIntegrable f a t` holds, and
`0` otherwise. -/
def henstockPrimitive (f : ℝ → E) (a t : ℝ) : E :=
  @dite E (HenstockIntervalIntegrable f a t) (Classical.propDecidable _)
    (fun h ↦ (henstockIntervalIntegrable_iff.1 h).choose) (fun _ ↦ 0)

/-- Explicit `if`-`then`-`else` unfolding formula for `henstockPrimitive`. -/
theorem henstockPrimitive_def (f : ℝ → E) (a t : ℝ)
    [Decidable (HenstockIntervalIntegrable f a t)] :
    henstockPrimitive f a t =
      if h : HenstockIntervalIntegrable f a t
        then (henstockIntervalIntegrable_iff.1 h).choose else 0 := by
  rw [henstockPrimitive]; congr

/-- When `f` is oriented Henstock–Kurzweil integrable from `a` to `t`, `henstockPrimitive f a t` is
its oriented Henstock–Kurzweil integral. -/
theorem HenstockIntervalIntegrable.hasHenstockIntervalIntegral_henstockPrimitive
    (h : HenstockIntervalIntegrable f a t) :
    HasHenstockIntervalIntegral f a t (henstockPrimitive f a t) := by
  classical
  rw [henstockPrimitive_def, dite_eq_left h]
  exact (henstockIntervalIntegrable_iff.1 h).choose_spec

/-- Any oriented Henstock–Kurzweil integral value of `f` from `a` to `t` equals
`henstockPrimitive f a t`. -/
theorem HasHenstockIntervalIntegral.henstockPrimitive_eq
    (h : HasHenstockIntervalIntegral f a t y) : henstockPrimitive f a t = y :=
  h.henstockIntervalIntegrable.hasHenstockIntervalIntegral_henstockPrimitive.unique h

/-- When `f` is not oriented Henstock–Kurzweil integrable from `a` to `t`,
`henstockPrimitive f a t = 0`. -/
theorem henstockPrimitive_of_not_integrable (h : ¬HenstockIntervalIntegrable f a t) :
    henstockPrimitive f a t = 0 := by
  classical
  rw [henstockPrimitive_def, dite_eq_right h]

/-- On a degenerate interval `[a, a]`, `henstockPrimitive f a a = 0`. -/
@[simp, grind =] theorem henstockPrimitive_same (f : ℝ → E) (a : ℝ) : henstockPrimitive f a a = 0 :=
  (hasHenstockIntervalIntegral_refl f a).henstockPrimitive_eq

/-- For the zero integrand, `henstockPrimitive 0 a t = 0`. -/
@[simp, grind =] theorem henstockPrimitive_zero (a t : ℝ) :
    henstockPrimitive (0 : ℝ → E) a t = 0 :=
  (hasHenstockIntervalIntegral_zero a t).henstockPrimitive_eq

/-- For a constant integrand `v`, `henstockPrimitive (fun _ ↦ v) a t = (t - a) • v`. -/
@[simp] theorem henstockPrimitive_const (v : E) (a t : ℝ) :
    henstockPrimitive (fun _ ↦ v) a t = (t - a) • v :=
  (hasHenstockIntervalIntegral_const v a t).henstockPrimitive_eq

/-- Addition of oriented Henstock–Kurzweil integrable functions adds their primitives. -/
theorem henstockPrimitive_add (hf : HenstockIntervalIntegrable f a t)
    (hg : HenstockIntervalIntegrable g a t) :
    henstockPrimitive (fun x ↦ f x + g x) a t =
      henstockPrimitive f a t + henstockPrimitive g a t :=
  (hf.hasHenstockIntervalIntegral_henstockPrimitive.add
    hg.hasHenstockIntervalIntegral_henstockPrimitive).henstockPrimitive_eq

/-- Negating the integrand negates `henstockPrimitive` unconditionally. -/
@[simp] theorem henstockPrimitive_neg (f : ℝ → E) (a t : ℝ) :
    henstockPrimitive (fun x ↦ -f x) a t = -henstockPrimitive f a t := by
  by_cases h : HenstockIntervalIntegrable f a t
  · exact h.hasHenstockIntervalIntegral_henstockPrimitive.neg.henstockPrimitive_eq
  · have hn : ¬HenstockIntervalIntegrable (fun x ↦ -f x) a t :=
      fun h' ↦ h (by simpa only [neg_neg] using h'.neg)
    rw [henstockPrimitive_of_not_integrable h, henstockPrimitive_of_not_integrable hn, neg_zero]

/-- Scalar multiplication commutes with `henstockPrimitive` unconditionally. -/
@[simp] theorem henstockPrimitive_smul (r : ℝ) (f : ℝ → E) (a t : ℝ) :
    henstockPrimitive (fun x ↦ r • f x) a t = r • henstockPrimitive f a t := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa only [zero_smul, ← Pi.zero_def] using henstockPrimitive_zero (E := E) a t
  · by_cases h : HenstockIntervalIntegrable f a t
    · exact (h.hasHenstockIntervalIntegral_henstockPrimitive.smul r).henstockPrimitive_eq
    · have hn : ¬HenstockIntervalIntegrable (fun x ↦ r • f x) a t :=
        fun h' ↦ h (by simpa only [inv_smul_smul₀ hr] using h'.smul r⁻¹)
      rw [henstockPrimitive_of_not_integrable h, henstockPrimitive_of_not_integrable hn, smul_zero]

/-- Subtraction of oriented Henstock–Kurzweil integrable functions subtracts their primitives. -/
theorem henstockPrimitive_sub (hf : HenstockIntervalIntegrable f a t)
    (hg : HenstockIntervalIntegrable g a t) :
    henstockPrimitive (fun x ↦ f x - g x) a t =
      henstockPrimitive f a t - henstockPrimitive g a t :=
  (hf.hasHenstockIntervalIntegral_henstockPrimitive.sub
    hg.hasHenstockIntervalIntegral_henstockPrimitive).henstockPrimitive_eq

/-- Reversing endpoints negates `henstockPrimitive` unconditionally. -/
theorem henstockPrimitive_symm (f : ℝ → E) (a b : ℝ) :
    henstockPrimitive f b a = -henstockPrimitive f a b := by
  by_cases h : HenstockIntervalIntegrable f a b
  · exact h.hasHenstockIntervalIntegral_henstockPrimitive.symm.henstockPrimitive_eq
  · have hn : ¬HenstockIntervalIntegrable f b a := fun h' ↦ h h'.symm
    rw [henstockPrimitive_of_not_integrable h, henstockPrimitive_of_not_integrable hn, neg_zero]

/-- Under Bochner interval integrability into a Banach space, `henstockPrimitive` agrees with
`intervalIntegral`. -/
theorem _root_.IntervalIntegrable.henstockPrimitive_eq_intervalIntegral [CompleteSpace E]
    (hf : IntervalIntegrable f volume a t) :
    henstockPrimitive f a t = ∫ s in a..t, f s :=
  hf.hasHenstockIntervalIntegral.henstockPrimitive_eq

/-! ### Chasles increment law, Hake–Saks–Henstock continuity, and FTC Part I -/

variable [CompleteSpace E]

/-- **Chasles increment law**: if `f` is oriented Henstock–Kurzweil integrable from `a` to `b`,
then for all `s, t ∈ uIcc a b`, `f` has oriented Henstock–Kurzweil integral
`henstockPrimitive f a t - henstockPrimitive f a s` from `s` to `t`. -/
theorem HenstockIntervalIntegrable.hasHenstockIntervalIntegral_sub_henstockPrimitive
    (hf : HenstockIntervalIntegrable f a b) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    HasHenstockIntervalIntegral f s t (henstockPrimitive f a t - henstockPrimitive f a s) := by
  have has : HenstockIntervalIntegrable f a s := hf.mono_set (uIcc_subset_uIcc_left hs)
  have hat : HenstockIntervalIntegrable f a t := hf.mono_set (uIcc_subset_uIcc_left ht)
  simpa only [sub_eq_add_neg, add_comm] using
    has.hasHenstockIntervalIntegral_henstockPrimitive.symm.trans
      hat.hasHenstockIntervalIntegral_henstockPrimitive

/-- For all `s, t ∈ uIcc a b`, `henstockPrimitive f s t` equals
`henstockPrimitive f a t - henstockPrimitive f a s`. -/
theorem HenstockIntervalIntegrable.henstockPrimitive_sub_henstockPrimitive
    (hf : HenstockIntervalIntegrable f a b) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    henstockPrimitive f s t = henstockPrimitive f a t - henstockPrimitive f a s :=
  (hf.hasHenstockIntervalIntegral_sub_henstockPrimitive hs ht).henstockPrimitive_eq

private lemma norm_henstockPrimitive_sub_le_of_lt {a b c d t₀ ε : ℝ} (hab : a < b) (hcd : c < d)
    (hf : HenstockIntervalIntegrable f a b)
    (hbox : BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Henstock
      (fun x ↦ f (x 0)) BoxAdditiveMap.volume)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (ht₀ : t₀ ∈ Icc c d) (hε : 0 < ε)
    (hr : d - c ≤ (hbox.convergenceR ε 0 (fun _ ↦ t₀)).val) :
    ‖henstockPrimitive f a d - henstockPrimitive f a c‖ ≤ (d - c) * ‖f t₀‖ + ε := by
  let I := intervalBox a b hab
  let J := intervalBox c d hcd
  have hJI : J ≤ I := (intervalBox_le_intervalBox_iff hab hcd).2 ⟨hc.1, hd.2⟩
  let x₀ : Fin 1 → ℝ := fun _ ↦ t₀
  have hx₀J : x₀ ∈ Box.Icc J := mem_Icc_intervalBox.2 ht₀
  have hx₀I : x₀ ∈ Box.Icc I := Box.le_iff_Icc.1 hJI hx₀J
  let π := TaggedPrepartition.single I J hJI x₀ hx₀I
  have hsub : π.IsSubordinate (hbox.convergenceR ε 0) := by
    rw [TaggedPrepartition.isSubordinate_single]
    intro x hx
    have hx' : x 0 ∈ Icc c d := mem_Icc_intervalBox.1 hx
    rw [Metric.mem_closedBall, dist_pi_le_iff (hbox.convergenceR ε 0 x₀).property.le]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [x₀, Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hx'.1, ht₀.2], by linarith [hx'.2, ht₀.1]⟩).trans hr
  have hmem : IntegrationParams.Henstock.MemBaseSet I 0 (hbox.convergenceR ε 0) π :=
    ⟨hsub, fun _ ↦ (TaggedPrepartition.isHenstock_single_iff hJI hx₀I).2 hx₀J,
      fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
  have hSH := hbox.dist_integralSum_sum_integral_le_of_memBaseSet hε hmem
  have hboxes : π.boxes = {J} := rfl
  have hcd_int : HasIntegral J IntegrationParams.Henstock (fun x ↦ f (x 0))
      BoxAdditiveMap.volume (henstockPrimitive f a d - henstockPrimitive f a c) :=
    (hasHenstockIntervalIntegral_iff_of_lt hcd).1
      (hf.hasHenstockIntervalIntegral_sub_henstockPrimitive
        (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))
  have hsum_int :
      ∑ K ∈ π.boxes, BoxIntegral.integral K IntegrationParams.Henstock (fun x ↦ f (x 0))
        BoxAdditiveMap.volume = henstockPrimitive f a d - henstockPrimitive f a c := by
    rw [hboxes, Finset.sum_singleton, hcd_int.integral_eq]
  have hsum_val :
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π = (d - c) • f t₀ := by
    rw [integralSum, hboxes, Finset.sum_singleton]
    simp [π, J, BoxAdditiveMap.volume_apply, x₀]
  rw [hsum_val, hsum_int, dist_eq_norm] at hSH
  have htri : ‖henstockPrimitive f a d - henstockPrimitive f a c‖ ≤
      ‖(d - c) • f t₀‖ + ‖(d - c) • f t₀ - (henstockPrimitive f a d - henstockPrimitive f a c)‖ :=
    by simpa only [sub_sub_cancel] using
      norm_sub_le ((d - c) • f t₀)
        ((d - c) • f t₀ - (henstockPrimitive f a d - henstockPrimitive f a c))
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hcd.le)] at htri
  exact htri.trans (add_le_add le_rfl hSH)

private lemma continuousOn_henstockPrimitive_of_lt (hab : a < b)
    (hf : HenstockIntervalIntegrable f a b) : ContinuousOn (henstockPrimitive f a) (Icc a b) := by
  have hbox := (henstockIntervalIntegrable_iff_of_lt hab).1 hf
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hε3 : 0 < ε / 3 := by linarith
  let δ₀ : ℝ := (hbox.convergenceR (ε / 3) 0 (fun _ ↦ t₀)).val
  have hδ₀ : 0 < δ₀ := (hbox.convergenceR (ε / 3) 0 (fun _ ↦ t₀)).property
  let δ : ℝ := min δ₀ ((ε / 3) / (‖f t₀‖ + 1))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hε3 (by positivity))
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hmul : |t - t₀| * ‖f t₀‖ ≤ ε / 3 := by
    have h1 : |t - t₀| ≤ (ε / 3) / (‖f t₀‖ + 1) := hdist.le.trans (min_le_right _ _)
    calc
      |t - t₀| * ‖f t₀‖ ≤ ((ε / 3) / (‖f t₀‖ + 1)) * (‖f t₀‖ + 1) := by
        gcongr; linarith [norm_nonneg (f t₀)]
      _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · have hle : t - t₀ ≤ δ₀ := (le_abs_self _).trans (hdist.le.trans (min_le_left _ _))
    have hbnd := norm_henstockPrimitive_sub_le_of_lt hab hlt hf hbox ht₀ ht ⟨le_rfl, hlt.le⟩ hε3
      hle
    have habs : t - t₀ = |t - t₀| := (abs_of_pos (sub_pos.2 hlt)).symm
    rw [habs] at hbnd
    rw [dist_eq_norm]
    linarith
  · simp [hε]
  · have habs : t₀ - t = |t - t₀| := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hgt)]
    have hle : t₀ - t ≤ δ₀ := habs.trans_le (hdist.le.trans (min_le_left _ _))
    have hbnd := norm_henstockPrimitive_sub_le_of_lt hab hgt hf hbox ht ht₀ ⟨hgt.le, le_rfl⟩ hε3
      hle
    rw [habs] at hbnd
    rw [dist_comm, dist_eq_norm]
    linarith

/-- **Hake–Saks–Henstock continuity**: if `f : ℝ → E` is oriented Henstock–Kurzweil integrable from
`a` to `b` into a Banach space `E`, then `henstockPrimitive f a` is continuous on `uIcc a b`
without any absolute integrability assumption. -/
theorem HenstockIntervalIntegrable.continuousOn_henstockPrimitive
    (hf : HenstockIntervalIntegrable f a b) :
    ContinuousOn (henstockPrimitive f a) (uIcc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simpa only [uIcc_of_le hab.le] using continuousOn_henstockPrimitive_of_lt hab hf
  · simp [continuousOn_singleton]
  · have hcont_b : ContinuousOn (fun t ↦ henstockPrimitive f a b + henstockPrimitive f b t)
        (Icc b a) := continuousOn_const.add (continuousOn_henstockPrimitive_of_lt hba hf.symm)
    rw [uIcc_of_ge hba.le]
    refine hcont_b.congr fun t ht ↦ ?_
    have hsub := hf.henstockPrimitive_sub_henstockPrimitive right_mem_uIcc
      (by rwa [uIcc_of_ge hba.le])
    dsimp only
    rw [hsub, add_sub_cancel]

private lemma norm_henstockPrimitive_increment_sub_smul_le {a b c d t₀ ε : ℝ} (hab : a < b)
    (hcd : c < d) (hf : HenstockIntervalIntegrable f a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hosc : ∀ x ∈ Icc c d, ‖f x - f t₀‖ ≤ ε) :
    ‖henstockPrimitive f a d - henstockPrimitive f a c - (d - c) • f t₀‖ ≤ ε * (d - c) := by
  let J := intervalBox c d hcd
  have hf_J : HasIntegral J IntegrationParams.Henstock (fun x ↦ f (x 0)) BoxAdditiveMap.volume
      (henstockPrimitive f a d - henstockPrimitive f a c) :=
    (hasHenstockIntervalIntegral_iff_of_lt hcd).1
      (hf.hasHenstockIntervalIntegral_sub_henstockPrimitive
        (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))
  have hc_J : HasIntegral J IntegrationParams.Henstock (fun _ ↦ f t₀) BoxAdditiveMap.volume
      ((d - c) • f t₀) := by
    simpa [J, BoxAdditiveMap.volume_apply] using
      (hasIntegral_const (I := J) (l := IntegrationParams.Henstock)
        (vol := BoxAdditiveMap.volume) (f t₀))
  have hsub_eq : BoxIntegral.integral J IntegrationParams.Henstock (fun x ↦ f (x 0) - f t₀)
      (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul =
      henstockPrimitive f a d - henstockPrimitive f a c - (d - c) • f t₀ :=
    (hf_J.sub hc_J).integral_eq
  have hbnd := norm_integral_le_of_le_const (I := J) (l := IntegrationParams.Henstock)
    (f := fun x : Fin 1 → ℝ ↦ f (x 0) - f t₀)
    (fun x hx ↦ hosc (x 0) (mem_Icc_intervalBox.1 hx)) volume
  rw [hsub_eq, measureReal_def, Box.volume_apply'] at hbnd
  simpa [J, mul_comm] using hbnd

/-- **Fundamental Theorem of Calculus Part I (within `[a, b]`)**: if `a < b`, `f` is oriented
Henstock–Kurzweil integrable from `a` to `b`, `t₀ ∈ Icc a b`, and `f` is continuous within
`Icc a b` at `t₀`, then `henstockPrimitive f a` has derivative `f t₀` within `Icc a b` at `t₀`. -/
theorem HenstockIntervalIntegrable.hasDerivWithinAt_henstockPrimitive (hab : a < b)
    (hf : HenstockIntervalIntegrable f a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hc : ContinuousWithinAt f (Icc a b) t₀) :
    HasDerivWithinAt (henstockPrimitive f a) (f t₀) (Icc a b) t₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ))]
    with t ⟨ht, hdist⟩
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · have hbnd := norm_henstockPrimitive_increment_sub_smul_le hab hlt hf ht₀ ht fun x hx ↦ by
      have hxt₀ : dist x t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
        exact (sub_le_sub_right hx.2 t₀).trans_lt (by rwa [abs_of_pos (sub_pos.2 hlt)] at hdist)
      exact dist_eq_norm (f x) (f t₀) ▸ (hosc ⟨ht₀.1.trans hx.1, hx.2.trans ht.2⟩ hxt₀).le
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlt)] using hbnd
  · simp only [sub_self, zero_smul, norm_zero, mul_zero]; exact le_rfl
  · have hbnd := norm_henstockPrimitive_increment_sub_smul_le hab hgt hf ht ht₀ fun x hx ↦ by
      have hxt₀ : dist x t₀ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
        have : t₀ - t < δ := by rwa [abs_sub_comm, abs_of_pos (sub_pos.2 hgt)] at hdist
        exact (sub_le_sub_left hx.1 t₀).trans_lt this
      exact dist_eq_norm (f x) (f t₀) ▸ (hosc ⟨ht.1.trans hx.1, hx.2.trans ht₀.2⟩ hxt₀).le
    have hnorm :
        ‖henstockPrimitive f a t - henstockPrimitive f a t₀ - (t - t₀) • f t₀‖ =
          ‖henstockPrimitive f a t₀ - henstockPrimitive f a t - (t₀ - t) • f t₀‖ := by
      rw [← norm_neg]
      congr 1
      have hsm : (t₀ - t) • f t₀ = -((t - t₀) • f t₀) := by rw [← neg_smul, neg_sub]
      rw [hsm]
      abel
    have habs : ‖t - t₀‖ = t₀ - t := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hgt)]
    rw [hnorm, habs]
    exact hbnd

/-- **Fundamental Theorem of Calculus Part I (interior two-sided derivative)**: for any `a, b : ℝ`
(with either orientation), if `f` is oriented Henstock–Kurzweil integrable from `a` to `b`,
`t₀ ∈ uIoo a b`, and `f` is continuous at `t₀`, then `henstockPrimitive f a` has derivative `f t₀`
at `t₀`. -/
theorem HenstockIntervalIntegrable.hasDerivAt_henstockPrimitive
    (hf : HenstockIntervalIntegrable f a b) {t₀ : ℝ} (ht₀ : t₀ ∈ uIoo a b)
    (hc : ContinuousAt f t₀) : HasDerivAt (henstockPrimitive f a) (f t₀) t₀ := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [uIoo_of_le hab.le] at ht₀
    exact (hf.hasDerivWithinAt_henstockPrimitive hab (Ioo_subset_Icc_self ht₀)
      hc.continuousWithinAt).hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2)
  · simp at ht₀
  · rw [uIoo_of_ge hba.le] at ht₀
    have hd_b : HasDerivAt (henstockPrimitive f b) (f t₀) t₀ :=
      (hf.symm.hasDerivWithinAt_henstockPrimitive hba (Ioo_subset_Icc_self ht₀)
        hc.continuousWithinAt).hasDerivAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have hd_shift := hd_b.const_add (henstockPrimitive f a b)
    refine hd_shift.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht
    rw [hf.henstockPrimitive_sub_henstockPrimitive right_mem_uIcc (by rwa [uIcc_of_ge hba.le]),
      add_sub_cancel]

end Primitive

/-! ### Bilinear integration by parts with countable exceptional sets -/

section BilinearByParts

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `u'` is Bochner interval integrable between `a` and `b` and `v` is continuous on `uIcc a b`,
then `t ↦ B (u' t) (v t)` is Bochner interval integrable between `a` and `b`. -/
theorem intervalIntegrable_bilinear_of_left (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ} {u' : ℝ → E₁}
    {v : ℝ → E₂} (hu' : IntervalIntegrable u' volume a b) (hv : ContinuousOn v (uIcc a b)) :
    IntervalIntegrable (fun t ↦ B (u' t) (v t)) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.image_of_continuousOn hv).isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (v a) (mem_image_of_mem v left_mem_uIcc))
  have hv_int : IntervalIntegrable v volume a b := hv.intervalIntegrable
  have hpiece {α β : ℝ} (hsub : Ioc α β ⊆ uIcc a b) (hu_on : IntegrableOn u' (Ioc α β) volume)
      (hv_on : IntegrableOn v (Ioc α β) volume) :
      IntegrableOn (fun t ↦ B (u' t) (v t)) (Ioc α β) volume := by
    refine MeasureTheory.Integrable.mono' (hu_on.norm.const_mul (‖B‖ * C)) ?_ ?_
    · exact B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hu_on.aestronglyMeasurable.prodMk hv_on.aestronglyMeasurable)
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      have hvt : ‖v t‖ ≤ C := hC (v t) (mem_image_of_mem v (hsub ht))
      calc
        ‖B (u' t) (v t)‖ ≤ ‖B‖ * ‖u' t‖ * ‖v t‖ := B.le_opNorm₂ (u' t) (v t)
        _ ≤ ‖B‖ * ‖u' t‖ * C := by gcongr
        _ = (‖B‖ * C) * ‖u' t‖ := by ring
  exact ⟨hpiece (Ioc_subset_Icc_self.trans Icc_subset_uIcc) hu'.1 hv_int.1,
    hpiece (Ioc_subset_Icc_self.trans Icc_subset_uIcc') hu'.2 hv_int.2⟩

/-- If `u` is continuous on `uIcc a b` and `v'` is Bochner interval integrable between `a` and `b`,
then `t ↦ B (u t) (v' t)` is Bochner interval integrable between `a` and `b`. -/
theorem intervalIntegrable_bilinear_of_right (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ} {u : ℝ → E₁}
    {v' : ℝ → E₂} (hu : ContinuousOn u (uIcc a b)) (hv' : IntervalIntegrable v' volume a b) :
    IntervalIntegrable (fun t ↦ B (u t) (v' t)) volume a b :=
  intervalIntegrable_bilinear_of_left B.flip hv' hu

/-- **Bilinear Leibniz Fundamental Theorem of Calculus**: for `u, v` continuous on `uIcc a b` and
differentiable off a countable set `s ⊆ ℝ` in `uIoo a b`, `t ↦ B (u' t) (v t) + B (u t) (v' t)` has
oriented Henstock–Kurzweil integral `B (u b) (v b) - B (u a) (v a)` from `a` to `b`. -/
theorem hasHenstockIntervalIntegral_bilinear_add_deriv (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ}
    {s : Set ℝ} {u u' : ℝ → E₁} {v v' : ℝ → E₂} (hs : s.Countable)
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t) :
    HasHenstockIntervalIntegral (fun t ↦ B (u' t) (v t) + B (u t) (v' t)) a b
      (B (u b) (v b) - B (u a) (v a)) := by
  have hcont : ContinuousOn (fun t ↦ B (u t) (v t)) (uIcc a b) :=
    B.isBoundedBilinearMap.continuous.comp_continuousOn (hu.prodMk hv)
  refine hasHenstockIntervalIntegral_of_hasDerivAt_off_countable (f := fun t ↦ B (u t) (v t))
    hs hcont fun t ht ↦ ?_
  exact (B.hasFDerivAt.comp_hasDerivAt t (hdu t ht)).clm_apply (hdv t ht)

/-- **Bilinear integration by parts (left form)**: if `t ↦ B (u t) (v' t)` has oriented
Henstock–Kurzweil integral `y₂` from `a` to `b`, then `t ↦ B (u' t) (v t)` has oriented
Henstock–Kurzweil integral `B (u b) (v b) - B (u a) (v a) - y₂`. -/
theorem hasHenstockIntervalIntegral_bilinear_by_parts_left (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ}
    {s : Set ℝ} {u u' : ℝ → E₁} {v v' : ℝ → E₂} {y₂ : F} (hs : s.Countable)
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t)
    (h₂ : HasHenstockIntervalIntegral (fun t ↦ B (u t) (v' t)) a b y₂) :
    HasHenstockIntervalIntegral (fun t ↦ B (u' t) (v t)) a b
      (B (u b) (v b) - B (u a) (v a) - y₂) := by
  simpa only [add_sub_cancel_right] using
    (hasHenstockIntervalIntegral_bilinear_add_deriv B hs hu hv hdu hdv).sub h₂

/-- **Bilinear integration by parts (right form)**: if `t ↦ B (u' t) (v t)` has oriented
Henstock–Kurzweil integral `y₁` from `a` to `b`, then `t ↦ B (u t) (v' t)` has oriented
Henstock–Kurzweil integral `B (u b) (v b) - B (u a) (v a) - y₁`. -/
theorem hasHenstockIntervalIntegral_bilinear_by_parts_right (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ}
    {s : Set ℝ} {u u' : ℝ → E₁} {v v' : ℝ → E₂} {y₁ : F} (hs : s.Countable)
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t)
    (h₁ : HasHenstockIntervalIntegral (fun t ↦ B (u' t) (v t)) a b y₁) :
    HasHenstockIntervalIntegral (fun t ↦ B (u t) (v' t)) a b
      (B (u b) (v b) - B (u a) (v a) - y₁) := by
  simpa only [add_sub_cancel_left] using
    (hasHenstockIntervalIntegral_bilinear_add_deriv B hs hu hv hdu hdv).sub h₁

/-- Equivalence of oriented Henstock–Kurzweil integrability of `t ↦ B (u' t) (v t)` and
`t ↦ B (u t) (v' t)` under countable exceptional sets. -/
theorem henstockIntervalIntegrable_bilinear_iff (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ}
    {s : Set ℝ} {u u' : ℝ → E₁} {v v' : ℝ → E₂} (hs : s.Countable)
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t) :
    HenstockIntervalIntegrable (fun t ↦ B (u' t) (v t)) a b ↔
      HenstockIntervalIntegrable (fun t ↦ B (u t) (v' t)) a b :=
  ⟨fun h ↦ let ⟨_, hy₁⟩ := henstockIntervalIntegrable_iff.1 h
      (hasHenstockIntervalIntegral_bilinear_by_parts_right B hs hu hv hdu hdv
        hy₁).henstockIntervalIntegrable,
    fun h ↦ let ⟨_, hy₂⟩ := henstockIntervalIntegrable_iff.1 h
      (hasHenstockIntervalIntegral_bilinear_by_parts_left B hs hu hv hdu hdv
        hy₂).henstockIntervalIntegrable⟩

variable [CompleteSpace F]

/-- **Half-Bochner bilinear integration by parts (left derivative Bochner integrable)**: if `u'` is
Bochner interval integrable between `a` and `b` (with no integrability assumption on `v'`), then
`t ↦ B (u t) (v' t)` has oriented Henstock–Kurzweil integral
`B (u b) (v b) - B (u a) (v a) - ∫ t in a..b, B (u' t) (v t)`. -/
theorem hasHenstockIntervalIntegral_bilinear_of_intervalIntegrable_left (B : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {a b : ℝ} {s : Set ℝ} {u u' : ℝ → E₁} {v v' : ℝ → E₂} (hs : s.Countable)
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t)
    (hu' : IntervalIntegrable u' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ B (u t) (v' t)) a b
      (B (u b) (v b) - B (u a) (v a) - ∫ t in a..b, B (u' t) (v t)) :=
  hasHenstockIntervalIntegral_bilinear_by_parts_right B hs hu hv hdu hdv
    (intervalIntegrable_bilinear_of_left B hu' hv).hasHenstockIntervalIntegral

/-- **Half-Bochner bilinear integration by parts (right derivative Bochner integrable)**: if `v'` is
Bochner interval integrable between `a` and `b` (with no integrability assumption on `u'`), then
`t ↦ B (u' t) (v t)` has oriented Henstock–Kurzweil integral
`B (u b) (v b) - B (u a) (v a) - ∫ t in a..b, B (u t) (v' t)`. -/
theorem hasHenstockIntervalIntegral_bilinear_of_intervalIntegrable_right (B : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {a b : ℝ} {s : Set ℝ} {u u' : ℝ → E₁} {v v' : ℝ → E₂} (hs : s.Countable)
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t)
    (hv' : IntervalIntegrable v' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ B (u' t) (v t)) a b
      (B (u b) (v b) - B (u a) (v a) - ∫ t in a..b, B (u t) (v' t)) :=
  hasHenstockIntervalIntegral_bilinear_by_parts_left B hs hu hv hdu hdv
    (intervalIntegrable_bilinear_of_right B hu hv').hasHenstockIntervalIntegral

/-- Scalar integration by parts when `u'` is Bochner interval integrable and `v'` is arbitrary off a
countable set `s`. -/
theorem hasHenstockIntervalIntegral_mul_of_intervalIntegrable_left {a b : ℝ} {s : Set ℝ}
    {u u' v v' : ℝ → ℝ} (hs : s.Countable) (hu : ContinuousOn u (uIcc a b))
    (hv : ContinuousOn v (uIcc a b)) (hdu : ∀ t ∈ uIoo a b \ s, HasDerivAt u (u' t) t)
    (hdv : ∀ t ∈ uIoo a b \ s, HasDerivAt v (v' t) t)
    (hu' : IntervalIntegrable u' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ u t * v' t) a b
      (u b * v b - u a * v a - ∫ t in a..b, u' t * v t) :=
  hasHenstockIntervalIntegral_bilinear_of_intervalIntegrable_left (ContinuousLinearMap.mul ℝ ℝ)
    hs hu hv hdu hdv hu'

end BilinearByParts

/-! ### Sargent–Gordon–Henstock multiplier theorem and non-Lebesgue product witness -/

section MultiplierTheorem

variable {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f : ℝ → ℝ` is oriented Henstock–Kurzweil integrable from `a` to `b` and `g' : ℝ → E₁` is
Bochner interval integrable between `a` and `b`, then `t ↦ B (g' t) (henstockPrimitive f a t)` is
Bochner interval integrable between `a` and `b`. -/
theorem intervalIntegrable_bilinear_henstockPrimitive (B : E₁ →L[ℝ] ℝ →L[ℝ] F) {a b : ℝ}
    {f : ℝ → ℝ} {g' : ℝ → E₁} (hf : HenstockIntervalIntegrable f a b)
    (hg'Int : IntervalIntegrable g' volume a b) :
    IntervalIntegrable (fun t ↦ B (g' t) (henstockPrimitive f a t)) volume a b :=
  intervalIntegrable_bilinear_of_left B hg'Int hf.continuousOn_henstockPrimitive

private lemma sum_partition_upper_sub_lower {G : Type*} [AddCommGroup G] (H : ℝ → G)
    {I : Box (Fin 1)} {π : Prepartition I} (hπ : π.IsPartition) :
    ∑ J ∈ π.boxes, (H (J.upper 0) - H (J.lower 0)) = H (I.upper 0) - H (I.lower 0) := by
  let Φ : Fin 1 →ᵇᵃ G :=
    BoxAdditiveMap.ofMapSplitAdd (fun J ↦ H (J.upper 0) - H (J.lower 0)) ⊤
      fun J _ {i x} hx ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [Box.splitLower_def hx, Box.splitUpper_def hx, ← WithBot.optionSome_eq_some,
          Option.elim', Function.update_self]
        abel
  exact Φ.sum_partition_boxes le_top hπ

private lemma sum_partition_intervalIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a < b) {h : ℝ → G} (hh : IntervalIntegrable h volume a b)
    {π : Prepartition (intervalBox a b hab)} (hπ : π.IsPartition) :
    ∑ J ∈ π.boxes, (∫ t in J.lower 0..J.upper 0, h t) = ∫ t in a..b, h t := by
  let H (t : ℝ) : G := ∫ s in a..t, h s
  have htel := sum_partition_upper_sub_lower H hπ
  simp only [intervalBox_upper, intervalBox_lower, H, intervalIntegral.integral_same, sub_zero]
    at htel
  rw [← htel]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJI := π.le_of_mem hJ
  have hlo : a ≤ J.lower 0 := by simpa using Box.antitone_lower hJI 0
  have hup : J.upper 0 ≤ b := by simpa using Box.monotone_upper hJI 0
  have hlt : J.lower 0 ≤ J.upper 0 := (J.lower_lt_upper 0).le
  have h1 : IntervalIntegrable h volume a (J.lower 0) :=
    hh.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab.le]; exact ⟨hlo, hlt.trans hup⟩))
  have h2 : IntervalIntegrable h volume (J.lower 0) (J.upper 0) :=
    hh.mono_set (by rw [uIcc_of_le hlt, uIcc_of_le hab.le]; exact Icc_subset_Icc hlo hup)
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)

variable [CompleteSpace F]

private lemma clm_ftc_of_lipschitzOnWith (L : E₁ →L[ℝ] F) {a b : ℝ} {K : ℝ≥0} {s : Set ℝ}
    {g g' : ℝ → E₁} (hg_lip : LipschitzOnWith K g (uIcc a b)) (hs : s.Countable)
    (hdg : ∀ t ∈ uIoo a b \ s, HasDerivAt g (g' t) t)
    (hg'Int : IntervalIntegrable g' volume a b) {c d : ℝ} (hc : c ∈ uIcc a b)
    (hd : d ∈ uIcc a b) : L (g d) - L (g c) = ∫ t in c..d, L (g' t) := by
  have hsub_cc : uIcc c d ⊆ uIcc a b := uIcc_subset_uIcc hc hd
  have hsub_oo : uIoo c d ⊆ uIoo a b := by
    intro t ht
    rcases le_total a b with hab | hba <;>
      [rw [uIcc_of_le hab] at hc hd; rw [uIcc_of_ge hba] at hc hd] <;>
      [rw [uIoo_of_le hab]; rw [uIoo_of_ge hba]] <;>
      (rcases le_total c d with hcd | hdc <;>
        [rw [uIoo_of_le hcd] at ht; rw [uIoo_of_ge hdc] at ht] <;>
        exact ⟨by linarith [hc.1, hd.1, ht.1], by linarith [hc.2, hd.2, ht.2]⟩)
  have hLg_cont : ContinuousOn (fun t ↦ L (g t)) (uIcc c d) :=
    (L.continuous.comp_continuousOn hg_lip.continuousOn).mono hsub_cc
  have hLg_ab : IntervalIntegrable (fun t ↦ L (g' t)) volume a b :=
    ⟨L.integrable_comp hg'Int.1, L.integrable_comp hg'Int.2⟩
  have hHK : HasHenstockIntervalIntegral (fun t ↦ L (g' t)) c d (L (g d) - L (g c)) :=
    hasHenstockIntervalIntegral_of_hasDerivAt_off_countable (f := fun t ↦ L (g t)) hs hLg_cont
      fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hdg t ⟨hsub_oo ht.1, ht.2⟩)
  exact hHK.eq_intervalIntegral (hLg_ab.mono_set hsub_cc)

private lemma hasHenstockIntervalIntegral_bilinear_multiplier_of_lt (B : E₁ →L[ℝ] ℝ →L[ℝ] F)
    {a b : ℝ} (hab : a < b) {K : ℝ≥0} {s : Set ℝ} {f : ℝ → ℝ} {Y : ℝ} {g g' : ℝ → E₁}
    (hf : HasHenstockIntervalIntegral f a b Y) (hg_lip : LipschitzOnWith K g (uIcc a b))
    (hs : s.Countable) (hdg : ∀ t ∈ uIoo a b \ s, HasDerivAt g (g' t) t)
    (hg'Int : IntervalIntegrable g' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ B (g t) (f t)) a b
      (B (g b) Y - ∫ t in a..b, B (g' t) (henstockPrimitive f a t)) := by
  let I := intervalBox a b hab
  let F_a := henstockPrimitive f a
  let L : E₁ →L[ℝ] F := B.flip 1
  have hBL (u : E₁) (r : ℝ) : B u r = r • L u := by
    calc
      B u r = B u (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = r • L u := (B u).map_smul r 1
  have hFa : F_a a = 0 := henstockPrimitive_same f a
  have hFb : F_a b = Y := hf.henstockPrimitive_eq
  have hF_uc : UniformContinuousOn F_a (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (by simpa only [uIcc_of_le hab.le] using
        hf.henstockIntervalIntegrable.continuousOn_henstockPrimitive)
  have hg_lip_Icc : LipschitzOnWith K g (Icc a b) := by rwa [uIcc_of_le hab.le] at hg_lip
  let Mg : ℝ := ‖g a‖ + K * (b - a)
  have hg_bnd {t : ℝ} (ht : t ∈ Icc a b) : ‖g t‖ ≤ Mg := by
    have hd : dist (g t) (g a) ≤ K * dist t a :=
      hg_lip_Icc.dist_le_mul t ht a ⟨le_rfl, hab.le⟩
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)] at hd
    have htri : ‖g t‖ ≤ ‖g a‖ + ‖g t - g a‖ := by
      simpa only [add_sub_cancel] using norm_add_le (g a) (g t - g a)
    dsimp only [Mg]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (NNReal.coe_nonneg K)]
  have hLg'_int : IntervalIntegrable (fun t ↦ L (g' t)) volume a b :=
    ⟨L.integrable_comp hg'Int.1, L.integrable_comp hg'Int.2⟩
  have hBF_int : IntervalIntegrable (fun t ↦ B (g' t) (F_a t)) volume a b :=
    intervalIntegrable_bilinear_henstockPrimitive B hf.henstockIntervalIntegrable hg'Int
  have hbox : BoxIntegral.Integrable I IntegrationParams.Henstock (fun x ↦ f (x 0))
      BoxAdditiveMap.volume := ((hasHenstockIntervalIntegral_iff_of_lt hab).1 hf).integrable
  rw [hasHenstockIntervalIntegral_iff_of_lt hab]
  refine HasIntegral.of_mul
    (2 * ‖B‖ * Mg + 2 * ‖B‖ * K * (b - a) + ∫ t in a..b, ‖L (g' t)‖) fun ε hε ↦ ?_
  obtain ⟨δ_F, hδ_F, huc⟩ := Metric.uniformContinuousOn_iff_le.1 hF_uc ε hε
  let r (c : ℝ≥0) (x : Fin 1 → ℝ) : Ioi (0 : ℝ) :=
    ⟨min (hbox.convergenceR ε c x).val (δ_F / 2),
      lt_min (hbox.convergenceR ε c x).property (half_pos hδ_F)⟩
  refine ⟨r, fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl, fun c π hπ hπp ↦ ?_⟩
  have hπ_f : IntegrationParams.Henstock.MemBaseSet I c (hbox.convergenceR ε c) π :=
    hπ.mono I le_rfl le_rfl fun x _ ↦ min_le_left (hbox.convergenceR ε c x : ℝ) (δ_F / 2)
  have hJ_props {J : Box (Fin 1)} (hJ : J ∈ π.boxes) :
      J.lower 0 ∈ Icc a b ∧ J.upper 0 ∈ Icc a b ∧ π.tag J 0 ∈ Icc (J.lower 0) (J.upper 0) ∧
        J.upper 0 - J.lower 0 ≤ δ_F := by
    have hJI := π.le_of_mem hJ
    have hlo : a ≤ J.lower 0 := by simpa using Box.antitone_lower hJI 0
    have hup : J.upper 0 ≤ b := by simpa using Box.monotone_upper hJI 0
    have hlt : J.lower 0 < J.upper 0 := J.lower_lt_upper 0
    have htagJ : π.tag J 0 ∈ Icc (J.lower 0) (J.upper 0) :=
      ⟨(hπ.isHenstock rfl J hJ).1 0, (hπ.isHenstock rfl J hJ).2 0⟩
    have hsub_pt {y : ℝ} (hy : y ∈ Icc (J.lower 0) (J.upper 0)) :
        |y - π.tag J 0| ≤ δ_F / 2 := by
      have hyJ : (fun _ : Fin 1 ↦ y) ∈ Box.Icc J :=
        ⟨fun i ↦ Subsingleton.elim i 0 ▸ hy.1, fun i ↦ Subsingleton.elim i 0 ▸ hy.2⟩
      have hcb := hπ.isSubordinate J hJ hyJ
      rw [Metric.mem_closedBall, dist_pi_le_iff (r c (π.tag J)).property.le] at hcb
      exact (Real.dist_eq _ _ ▸ hcb 0).trans (min_le_right _ _)
    have h1 := hsub_pt ⟨hlt.le, le_rfl⟩
    have h2 := hsub_pt ⟨le_rfl, hlt.le⟩
    rw [abs_of_nonneg (sub_nonneg.2 htagJ.2)] at h1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htagJ.1)] at h2
    exact ⟨⟨hlo, hlt.le.trans hup⟩, ⟨hlo.trans hlt.le, hup⟩, htagJ, by linarith⟩
  have hBy : B (g b) Y =
      ∑ J ∈ π.boxes, (B (g (J.upper 0)) (F_a (J.upper 0)) -
        B (g (J.lower 0)) (F_a (J.lower 0))) := by
    simpa [I, hFa, hFb] using (sum_partition_upper_sub_lower (fun t ↦ B (g t) (F_a t)) hπp).symm
  have hint_split : (∫ t in a..b, B (g' t) (F_a t)) =
      ∑ J ∈ π.boxes, ∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t) :=
    (sum_partition_intervalIntegral hab hBF_int hπp).symm
  have hlen_sum : ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) = b - a := by
    simpa [I] using sum_partition_upper_sub_lower id hπp
  have hnorm_sum : ∑ J ∈ π.boxes, (∫ t in J.lower 0..J.upper 0, ‖L (g' t)‖) =
      ∫ t in a..b, ‖L (g' t)‖ :=
    sum_partition_intervalIntegral hab hLg'_int.norm hπp
  have hident :
      integralSum (fun x ↦ B (g (x 0)) (f (x 0))) BoxAdditiveMap.volume π -
          (B (g b) Y - ∫ t in a..b, B (g' t) (F_a t)) =
        (∑ J ∈ π.boxes, B (g (π.tag J 0))
            ((J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0)))) -
          (∑ J ∈ π.boxes, B (g (J.upper 0) - g (π.tag J 0))
            (F_a (J.upper 0) - F_a (π.tag J 0))) +
          (∑ J ∈ π.boxes, B (g (J.lower 0) - g (π.tag J 0))
            (F_a (J.lower 0) - F_a (π.tag J 0))) -
          (∑ J ∈ π.boxes, (B (g (J.upper 0) - g (J.lower 0)) (F_a (π.tag J 0)) -
            ∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t))) := by
    rw [integralSum, hBy, hint_split, ← sub_add, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hvol : BoxAdditiveMap.volume J (B (g (π.tag J 0)) (f (π.tag J 0))) =
        B (g (π.tag J 0)) ((J.upper 0 - J.lower 0) * f (π.tag J 0)) := by
      rw [BoxAdditiveMap.volume_apply, Fin.prod_univ_one, hBL, hBL, mul_smul]
    rw [hvol]
    simp only [hBL]
    simp only [map_sub, sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hident]
  have hT1 :
      ‖∑ J ∈ π.boxes, B (g (π.tag J 0))
          ((J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0)))‖ ≤
        (2 * ‖B‖ * Mg) * ε := by
    have hSH_abs := hbox.sum_abs_sub_integral_le_of_memBaseSet hε hπ_f
    have hterm_eq : ∀ J ∈ π.boxes,
        |(J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0))| =
          |BoxAdditiveMap.volume J (f (π.tag J 0)) -
            BoxIntegral.integral J IntegrationParams.Henstock (fun x ↦ f (x 0))
              BoxAdditiveMap.volume| := by
      intro J hJ
      obtain ⟨hlo, hup, -, -⟩ := hJ_props hJ
      have hJ_eq : J = intervalBox (J.lower 0) (J.upper 0) (J.lower_lt_upper 0) := by
        ext x; simp [Box.mem_def, Fin.forall_fin_one]
      have hintJ : BoxIntegral.integral J IntegrationParams.Henstock (fun x ↦ f (x 0))
          BoxAdditiveMap.volume = F_a (J.upper 0) - F_a (J.lower 0) := by
        conv_lhs => rw [hJ_eq]
        exact ((hasHenstockIntervalIntegral_iff_of_lt (J.lower_lt_upper 0)).1
          (hf.henstockIntervalIntegrable.hasHenstockIntervalIntegral_sub_henstockPrimitive
            (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))).integral_eq
      rw [hintJ, BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul]
    calc
      ‖∑ J ∈ π.boxes, B (g (π.tag J 0))
          ((J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0)))‖
        ≤ ∑ J ∈ π.boxes, ‖B‖ * Mg *
            |(J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0))| := by
          refine norm_sum_le_of_le _ fun J hJ ↦ ?_
          obtain ⟨hlo, hup, htag, -⟩ := hJ_props hJ
          have htag_ab : π.tag J 0 ∈ Icc a b := ⟨hlo.1.trans htag.1, htag.2.trans hup.2⟩
          calc
            ‖B (g (π.tag J 0)) _‖ ≤ ‖B‖ * ‖g (π.tag J 0)‖ * ‖_‖ := B.le_opNorm₂ _ _
            _ ≤ ‖B‖ * Mg * |_| := by
              rw [Real.norm_eq_abs]; gcongr; exact hg_bnd htag_ab
      _ = ‖B‖ * Mg * ∑ J ∈ π.boxes, |BoxAdditiveMap.volume J (f (π.tag J 0)) -
            BoxIntegral.integral J IntegrationParams.Henstock (fun x ↦ f (x 0))
              BoxAdditiveMap.volume| := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl hterm_eq
      _ ≤ ‖B‖ * Mg * (2 * ε) := by gcongr
      _ = (2 * ‖B‖ * Mg) * ε := by ring
  have hT_end (endpt : Box (Fin 1) → ℝ)
      (hend : ∀ J ∈ π.boxes, endpt J ∈ Icc (J.lower 0) (J.upper 0)) :
      ‖∑ J ∈ π.boxes, B (g (endpt J) - g (π.tag J 0)) (F_a (endpt J) - F_a (π.tag J 0))‖ ≤
        (‖B‖ * K * (b - a)) * ε := by
    calc
      ‖∑ J ∈ π.boxes, B (g (endpt J) - g (π.tag J 0)) (F_a (endpt J) - F_a (π.tag J 0))‖
        ≤ ∑ J ∈ π.boxes, (‖B‖ * K * ε) * (J.upper 0 - J.lower 0) := by
          refine norm_sum_le_of_le _ fun J hJ ↦ ?_
          obtain ⟨hlo, hup, htag, hdiam⟩ := hJ_props hJ
          have heJ := hend J hJ
          have he_ab : endpt J ∈ Icc a b := ⟨hlo.1.trans heJ.1, heJ.2.trans hup.2⟩
          have ht_ab : π.tag J 0 ∈ Icc a b := ⟨hlo.1.trans htag.1, htag.2.trans hup.2⟩
          have hd_le : dist (endpt J) (π.tag J 0) ≤ J.upper 0 - J.lower 0 := by
            rw [Real.dist_eq]
            exact abs_le.2 ⟨by linarith [heJ.1, htag.2], by linarith [heJ.2, htag.1]⟩
          have hglip : ‖g (endpt J) - g (π.tag J 0)‖ ≤ K * (J.upper 0 - J.lower 0) := by
            rw [← dist_eq_norm]
            exact (hg_lip_Icc.dist_le_mul _ he_ab _ ht_ab).trans
              (mul_le_mul_of_nonneg_left hd_le K.val_nonneg)
          have hFosc : ‖F_a (endpt J) - F_a (π.tag J 0)‖ ≤ ε := by
            rw [← dist_eq_norm]
            exact huc _ he_ab _ ht_ab (hd_le.trans hdiam)
          calc
            ‖B (g (endpt J) - g (π.tag J 0)) (F_a (endpt J) - F_a (π.tag J 0))‖
              ≤ ‖B‖ * ‖g (endpt J) - g (π.tag J 0)‖ * ‖F_a (endpt J) - F_a (π.tag J 0)‖ :=
                B.le_opNorm₂ _ _
            _ ≤ ‖B‖ * (K * (J.upper 0 - J.lower 0)) * ε := by
                have hlen_nn : 0 ≤ J.upper 0 - J.lower 0 := sub_nonneg.2 (J.lower_lt_upper 0).le
                gcongr
            _ = (‖B‖ * K * ε) * (J.upper 0 - J.lower 0) := by ring
      _ = (‖B‖ * K * ε) * ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) := (Finset.mul_sum _ _ _).symm
      _ = (‖B‖ * K * (b - a)) * ε := by rw [hlen_sum]; ring
  have hT2 := hT_end (fun J ↦ J.upper 0) fun J _ ↦ ⟨(J.lower_lt_upper 0).le, le_rfl⟩
  have hT3 := hT_end (fun J ↦ J.lower 0) fun J _ ↦ ⟨le_rfl, (J.lower_lt_upper 0).le⟩
  have hT4 :
      ‖∑ J ∈ π.boxes, (B (g (J.upper 0) - g (J.lower 0)) (F_a (π.tag J 0)) -
          ∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t))‖ ≤
        (∫ t in a..b, ‖L (g' t)‖) * ε := by
    calc
      ‖∑ J ∈ π.boxes, (B (g (J.upper 0) - g (J.lower 0)) (F_a (π.tag J 0)) -
          ∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t))‖
        ≤ ∑ J ∈ π.boxes, ε * ∫ t in J.lower 0..J.upper 0, ‖L (g' t)‖ := by
          refine norm_sum_le_of_le _ fun J hJ ↦ ?_
          obtain ⟨hlo, hup, htag, hdiam⟩ := hJ_props hJ
          have hlo_u : J.lower 0 ∈ uIcc a b := by rwa [uIcc_of_le hab.le]
          have hup_u : J.upper 0 ∈ uIcc a b := by rwa [uIcc_of_le hab.le]
          have hlt : J.lower 0 ≤ J.upper 0 := (J.lower_lt_upper 0).le
          have hsub_u : uIcc (J.lower 0) (J.upper 0) ⊆ uIcc a b := uIcc_subset_uIcc hlo_u hup_u
          have hftc := clm_ftc_of_lipschitzOnWith L hg_lip hs hdg hg'Int hlo_u hup_u
          have heq_int :
              B (g (J.upper 0) - g (J.lower 0)) (F_a (π.tag J 0)) -
                (∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t)) =
              ∫ t in J.lower 0..J.upper 0, (F_a (π.tag J 0) - F_a t) • L (g' t) := by
            rw [hBL, map_sub, hftc, ← intervalIntegral.integral_smul]
            simp_rw [hBL, sub_smul]
            exact (intervalIntegral.integral_sub
              ((hLg'_int.mono_set hsub_u).smul (F_a (π.tag J 0)))
              (by simpa only [hBL] using hBF_int.mono_set hsub_u)).symm
          rw [heq_int, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.norm_integral_le_of_norm_le hlt
            (.of_forall fun t ht ↦ ?_) ((hLg'_int.norm.mono_set hsub_u).const_mul ε)
          have ht_J : t ∈ Icc (J.lower 0) (J.upper 0) := Ioc_subset_Icc_self ht
          have ht_ab : t ∈ Icc a b := ⟨hlo.1.trans ht_J.1, ht_J.2.trans hup.2⟩
          have htag_ab : π.tag J 0 ∈ Icc a b := ⟨hlo.1.trans htag.1, htag.2.trans hup.2⟩
          have hd_le : dist (π.tag J 0) t ≤ δ_F := by
            rw [Real.dist_eq]
            exact (abs_le.2
              ⟨by linarith [htag.1, ht_J.2], by linarith [htag.2, ht_J.1]⟩).trans hdiam
          rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
          gcongr
          exact huc _ htag_ab _ ht_ab hd_le
      _ = ε * ∑ J ∈ π.boxes, ∫ t in J.lower 0..J.upper 0, ‖L (g' t)‖ := (Finset.mul_sum _ _ _).symm
      _ = (∫ t in a..b, ‖L (g' t)‖) * ε := by rw [hnorm_sum, mul_comm]
  calc
    ‖(∑ J ∈ π.boxes, B (g (π.tag J 0))
          ((J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0)))) -
        (∑ J ∈ π.boxes, B (g (J.upper 0) - g (π.tag J 0)) (F_a (J.upper 0) - F_a (π.tag J 0))) +
        (∑ J ∈ π.boxes, B (g (J.lower 0) - g (π.tag J 0)) (F_a (J.lower 0) - F_a (π.tag J 0))) -
        (∑ J ∈ π.boxes, (B (g (J.upper 0) - g (J.lower 0)) (F_a (π.tag J 0)) -
          ∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t)))‖
      ≤ ‖∑ J ∈ π.boxes, B (g (π.tag J 0))
            ((J.upper 0 - J.lower 0) * f (π.tag J 0) - (F_a (J.upper 0) - F_a (J.lower 0)))‖ +
          ‖∑ J ∈ π.boxes, B (g (J.upper 0) - g (π.tag J 0)) (F_a (J.upper 0) - F_a (π.tag J 0))‖ +
          ‖∑ J ∈ π.boxes, B (g (J.lower 0) - g (π.tag J 0)) (F_a (J.lower 0) - F_a (π.tag J 0))‖ +
          ‖∑ J ∈ π.boxes, (B (g (J.upper 0) - g (J.lower 0)) (F_a (π.tag J 0)) -
            ∫ t in J.lower 0..J.upper 0, B (g' t) (F_a t))‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_sub_le _ _
    _ ≤ (2 * ‖B‖ * Mg + 2 * ‖B‖ * K * (b - a) + ∫ t in a..b, ‖L (g' t)‖) * ε := by
        linarith [hT1, hT2, hT3, hT4]

/-- **Sargent–Gordon–Henstock multiplier theorem**: if `f : ℝ → ℝ` has oriented Henstock–Kurzweil
integral `Y` from `a` to `b` (with no differentiability assumption on `henstockPrimitive f a`), and
`g : ℝ → E₁` is `K`-Lipschitz on `uIcc a b`, has derivative `g' t` off a countable set `s` in
`uIoo a b`, and has `g'` Bochner interval integrable between `a` and `b`, then
`t ↦ B (g t) (f t)` has oriented Henstock–Kurzweil integral
`B (g b) Y - ∫ t in a..b, B (g' t) (henstockPrimitive f a t)` from `a` to `b`. -/
theorem hasHenstockIntervalIntegral_bilinear_multiplier (B : E₁ →L[ℝ] ℝ →L[ℝ] F) {a b : ℝ}
    {K : ℝ≥0} {s : Set ℝ} {f : ℝ → ℝ} {Y : ℝ} {g g' : ℝ → E₁}
    (hf : HasHenstockIntervalIntegral f a b Y) (hg_lip : LipschitzOnWith K g (uIcc a b))
    (hs : s.Countable) (hdg : ∀ t ∈ uIoo a b \ s, HasDerivAt g (g' t) t)
    (hg'Int : IntervalIntegrable g' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ B (g t) (f t)) a b
      (B (g b) Y - ∫ t in a..b, B (g' t) (henstockPrimitive f a t)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hasHenstockIntervalIntegral_bilinear_multiplier_of_lt B hab hf hg_lip hs hdg hg'Int
  · obtain rfl : Y = 0 := hasHenstockIntervalIntegral_same.1 hf; simp
  · let L : E₁ →L[ℝ] F := B.flip 1
    have hBL (u : E₁) (r : ℝ) : B u r = r • L u := by
      calc
        B u r = B u (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
        _ = r • L u := (B u).map_smul r 1
    have hpos := hasHenstockIntervalIntegral_bilinear_multiplier_of_lt B hba hf.symm
      (by rwa [uIcc_comm]) hs (by rwa [uIoo_comm]) hg'Int.symm
    rw [hasHenstockIntervalIntegral_iff_of_gt hba]
    rw [hasHenstockIntervalIntegral_iff_of_lt hba] at hpos
    have hBF_ba : IntervalIntegrable (fun t ↦ B (g' t) (henstockPrimitive f a t)) volume b a :=
      (intervalIntegrable_bilinear_henstockPrimitive B hf.henstockIntervalIntegrable hg'Int).symm
    have hBY_ba : IntervalIntegrable (fun t ↦ B (g' t) Y) volume b a :=
      intervalIntegrable_bilinear_of_left B hg'Int.symm continuousOn_const
    have hprim_eq : EqOn (fun t ↦ B (g' t) (henstockPrimitive f b t))
        (fun t ↦ B (g' t) (henstockPrimitive f a t) - B (g' t) Y) (uIoc b a) := by
      intro t ht; dsimp only
      have ht_cc : t ∈ uIcc a b := uIcc_comm a b ▸ uIoc_subset_uIcc ht
      rw [hf.henstockIntervalIntegrable.henstockPrimitive_sub_henstockPrimitive right_mem_uIcc
        ht_cc, hf.henstockPrimitive_eq, map_sub]
    have hint_sub :
        (∫ t in b..a, B (g' t) (henstockPrimitive f b t)) =
          (∫ t in b..a, B (g' t) (henstockPrimitive f a t)) - ∫ t in b..a, B (g' t) Y := by
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ hprim_eq ht)]
      exact intervalIntegral.integral_sub hBF_ba hBY_ba
    have hint_BY : (∫ t in b..a, B (g' t) Y) = B (g a) Y - B (g b) Y := by
      have hftc := clm_ftc_of_lipschitzOnWith L hg_lip hs hdg hg'Int right_mem_uIcc left_mem_uIcc
      simp_rw [hBL _ Y]
      rw [intervalIntegral.integral_smul, ← hftc, smul_sub]
    have hval_eq :
        B (g a) (-Y) - (∫ t in b..a, B (g' t) (henstockPrimitive f b t)) =
          -(B (g b) Y - ∫ t in a..b, B (g' t) (henstockPrimitive f a t)) := by
      rw [map_neg, hint_sub, hint_BY, intervalIntegral.integral_symm a b]
      abel
    rwa [hval_eq] at hpos

/-- Banach-valued scalar-action corollary of the Sargent–Gordon–Henstock multiplier theorem for
`t ↦ f t • g t`. -/
theorem hasHenstockIntervalIntegral_smul_multiplier {a b : ℝ} {K : ℝ≥0} {s : Set ℝ} {f : ℝ → ℝ}
    {Y : ℝ} {g g' : ℝ → F} (hf : HasHenstockIntervalIntegral f a b Y)
    (hg_lip : LipschitzOnWith K g (uIcc a b)) (hs : s.Countable)
    (hdg : ∀ t ∈ uIoo a b \ s, HasDerivAt g (g' t) t)
    (hg'Int : IntervalIntegrable g' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ f t • g t) a b
      (Y • g b - ∫ t in a..b, henstockPrimitive f a t • g' t) :=
  hasHenstockIntervalIntegral_bilinear_multiplier
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip) hf hg_lip hs hdg hg'Int

/-- Real scalar product specialization of the Sargent–Gordon–Henstock multiplier theorem for
`t ↦ g t * f t`. -/
theorem hasHenstockIntervalIntegral_mul_multiplier {a b : ℝ} {K : ℝ≥0} {s : Set ℝ}
    {f g g' : ℝ → ℝ} {Y : ℝ} (hf : HasHenstockIntervalIntegral f a b Y)
    (hg_lip : LipschitzOnWith K g (uIcc a b)) (hs : s.Countable)
    (hdg : ∀ t ∈ uIoo a b \ s, HasDerivAt g (g' t) t)
    (hg'Int : IntervalIntegrable g' volume a b) :
    HasHenstockIntervalIntegral (fun t ↦ g t * f t) a b
      (g b * Y - ∫ t in a..b, g' t * henstockPrimitive f a t) :=
  hasHenstockIntervalIntegral_bilinear_multiplier (ContinuousLinearMap.mul ℝ ℝ) hf hg_lip hs hdg
    hg'Int

/-- On all of `ℝ`, the indefinite Henstock–Kurzweil primitive based at `0` of
`deriv oscillatoryPrimitive` equals `oscillatoryPrimitive`. -/
@[simp] theorem henstockPrimitive_deriv_oscillatoryPrimitive (t : ℝ) :
    henstockPrimitive (deriv Examples.oscillatoryPrimitive) 0 t =
      Examples.oscillatoryPrimitive t := by
  have hd (x : ℝ) : HasDerivAt Examples.oscillatoryPrimitive
      (deriv Examples.oscillatoryPrimitive x) x :=
    (Examples.hasDerivAt_oscillatoryPrimitive x).differentiableAt.hasDerivAt
  have hc : Continuous Examples.oscillatoryPrimitive :=
    continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hHK := hasHenstockIntervalIntegral_of_hasDerivAt_off_countable (a := 0) (b := t) (s := ∅)
    countable_empty hc.continuousOn fun x _ ↦ hd x
  simpa only [Examples.oscillatoryPrimitive_zero, sub_zero] using hHK.henstockPrimitive_eq

/-- On `[0, 1]`, `t ↦ (1 + t) * deriv oscillatoryPrimitive t` has oriented Henstock–Kurzweil
integral `2 * sin 1 - ∫ t in 0..1, oscillatoryPrimitive t`. -/
theorem hasHenstockIntervalIntegral_one_add_mul_deriv_oscillatoryPrimitive :
    HasHenstockIntervalIntegral
      (fun t ↦ (1 + t) * deriv Examples.oscillatoryPrimitive t) 0 1
      (2 * Real.sin 1 - ∫ t in (0 : ℝ)..1, Examples.oscillatoryPrimitive t) := by
  have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ 1 + t) (uIcc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by simp
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hmul := hasHenstockIntervalIntegral_mul_multiplier
    Examples.hasHenstockIntervalIntegral_deriv_oscillatoryPrimitive hlip countable_empty
    (fun t _ ↦ hd t) intervalIntegrable_const
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num, one_mul,
    henstockPrimitive_deriv_oscillatoryPrimitive] using hmul

/-- Although `t ↦ (1 + t) * deriv oscillatoryPrimitive t` is Henstock–Kurzweil integrable on
`[0, 1]`, it is not Bochner (Lebesgue) integrable on `[0, 1]`. -/
theorem not_intervalIntegrable_one_add_mul_deriv_oscillatoryPrimitive :
    ¬IntervalIntegrable (fun t ↦ (1 + t) * deriv Examples.oscillatoryPrimitive t) volume 0 1 := by
  intro hi
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    linarith [ht.1]
  have hprod := hi.continuousOn_mul hinv_cont
  have hderiv : IntervalIntegrable (deriv Examples.oscillatoryPrimitive) volume 0 1 := by
    refine hprod.congr fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact inv_mul_cancel_left₀ (by linarith [ht.1]) _
  exact Examples.not_intervalIntegrable_deriv_oscillatoryPrimitive hderiv

end MultiplierTheorem

end TauCeti.BoxIntegral
