module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Kiselman's Partial Legendre Transform and Concave Supremum Envelopes

Develops the extended-real calculus, Fenchel–Moreau biconjugation, slope-bounded support, and
shrinking-interval right-continuity of `Real.convexLegendre` and `Complex.kiselmanLegendre`,
together with Witt Nyström's topological upper semicontinuity theorem for compact-interval
supremum envelopes of concave families and explicit positive and sharpness witnesses.

## Main declarations

* `Real.convexLegendre`, `Real.convexLegendre_def`, `Real.convexLegendre_eq_neg_fenchelConjugate`,
  `Real.convexLegendre_mono`, `Real.convexLegendre_add_const`, `Real.convexLegendre_add_linear`,
  `Real.convexLegendre_translate`, `Real.convexLegendre_add_mul_le`,
  `Real.upperSemicontinuous_convexLegendre`, `Real.convexLegendre_combo_ge`,
  `Real.concaveOn_toReal_convexLegendre`, `Real.convexLegendre_biconjugate`,
  `Real.convexLegendre_biconjugate_of_convexOn`, `Real.convexLegendre_eq_bot_of_lt`,
  `Real.convexLegendre_eq_bot_of_gt`, `Real.iSup_Icc_convexLegendre_eq`.
* `Complex.kiselmanLegendre`, `Complex.kiselmanLegendre_def`, `Complex.kiselmanLegendre_mono`,
  `Complex.kiselmanLegendre_add_const`, `Complex.kiselmanLegendre_add_mul_log_normSq`,
  `Complex.kiselmanLegendre_scale_tau`, `Complex.kiselmanLegendre_eq_convexLegendre`,
  `Complex.kiselmanLegendre_add_mul_log_le`, `Complex.kiselmanLegendre_combo_ge`,
  `Complex.concaveOn_toReal_kiselmanLegendre`, `Complex.upperSemicontinuous_kiselmanLegendre_param`,
  `Complex.upperSemicontinuous_kiselmanLegendre_space`,
  `Complex.kiselmanLegendre_biconjugate_of_radial_convex`,
  `tendsto_iSup_Icc_right_of_upperSemicontinuousWithinAt`,
  `eventually_bddAbove_Icc_of_upperSemicontinuousWithinAt`,
  `tendsto_ciSup_Icc_right_of_upperSemicontinuousWithinAt`,
  `Complex.tendsto_iSup_Icc_kiselmanLegendre_right`.
* `exists_nhds_le_of_concaveOn_locallyBounded`, `bddAbove_range_Icc_of_concaveOn_locallyBounded`,
  `upperSemicontinuous_iSup_Icc_of_concaveOn_locallyBounded`,
  `upperSemicontinuous_ereal_iSup_Icc_of_concaveOn_locallyBounded`.
* `Complex.kiselmanMaxLogWitness`, `Complex.kiselmanLegendre_kiselmanMaxLogWitness_eq_ite`,
  `concaveEnvelopeSharpnessWitness`,
  `not_upperSemicontinuousAt_iSup_Icc_concaveEnvelopeSharpnessWitness`,
  `not_upperSemicontinuous_iSup_Icc_concaveEnvelopeSharpnessWitness`.

## References

* David Witt Nyström, *Deformations of K\"ahler manifolds to normal bundles and restricted
  volumes of big classes*, arXiv:2103.03660 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

private lemma ereal_add_coe_sub_coe (x : EReal) (a b : ℝ) :
    x + (a : EReal) - (b : EReal) = x - ((b - a : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | coe r => norm_cast; ring
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_sub_coe]

private lemma ereal_sub_coe_sub_eq_sub_add (x : EReal) (a b : ℝ) :
    x - ((a - b : ℝ) : EReal) = x - (a : EReal) + (b : EReal) := by
  rw [← ereal_add_coe_sub_coe, EReal.sub_coe_add_eq_add_sub]

private lemma continuous_ereal_sub_coe {X : Type*} [TopologicalSpace X] (x : EReal) {g : X → ℝ}
    (hg : Continuous g) : Continuous fun y ↦ x - (g y : EReal) := by
  induction x with
  | bot => simpa using continuous_const
  | coe r => exact continuous_coe_real_ereal.comp (continuous_const.sub hg)
  | top =>
    rw [show (fun y : X ↦ (⊤ : EReal) - (g y : EReal)) = fun _ ↦ ⊤ from
      funext fun y ↦ EReal.top_sub_coe (g y)]
    exact continuous_const

private lemma ereal_combo_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (x : EReal) (r₁ r₂ : ℝ) :
    (a : EReal) * (x - (r₁ : EReal)) + (b : EReal) * (x - (r₂ : EReal)) ≤
      x - ((a * r₁ + b * r₂ : ℝ) : EReal) := by
  induction x with
  | bot => simp [EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_bot_of_pos hb]
  | coe s => norm_cast; exact le_of_eq (by linear_combination s * hab)
  | top => rw [EReal.top_sub_coe]; exact le_top

private lemma concaveOn_toReal_of_combo_ge {φ : ℝ → EReal} {S : Set ℝ} (hS : Convex ℝ S)
    (hcombo : ∀ l₁ l₂ : ℝ, ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 →
      ((1 - θ : ℝ) : EReal) * φ l₁ + (θ : EReal) * φ l₂ ≤ φ ((1 - θ) * l₁ + θ * l₂))
    (hfin : ∀ l ∈ S, φ l ≠ ⊥ ∧ φ l ≠ ⊤) : ConcaveOn ℝ S (fun l ↦ (φ l).toReal) := by
  refine ⟨hS, fun l₁ hl₁ l₂ hl₂ a b ha hb hab ↦ ?_⟩
  have hl₁₂ : a • l₁ + b • l₂ ∈ S := hS hl₁ hl₂ ha hb hab
  have hineq := hcombo l₁ l₂ (θ := b) ⟨hb, by linarith⟩
  rw [← show a = 1 - b by linarith, ← EReal.coe_toReal (hfin l₁ hl₁).2 (hfin l₁ hl₁).1,
    ← EReal.coe_toReal (hfin l₂ hl₂).2 (hfin l₂ hl₂).1, ← smul_eq_mul a l₁, ← smul_eq_mul b l₂,
    ← EReal.coe_toReal (hfin _ hl₁₂).2 (hfin _ hl₁₂).1] at hineq
  simp only [smul_eq_mul]; exact_mod_cast hineq

/-! ### Part 1: One-dimensional concave Legendre–Fenchel transform -/

namespace Real

/-- The one-dimensional **concave Legendre–Fenchel transform** (in Kiselman's infimum sign
convention) of `f : ℝ → EReal`, mapping `l : ℝ` to `⨅ t : ℝ, f t - ((l * t : ℝ) : EReal)`. -/
noncomputable def convexLegendre (f : ℝ → EReal) (l : ℝ) : EReal :=
  ⨅ t : ℝ, f t - ((l * t : ℝ) : EReal)

/-- Explicit unfolding of `Real.convexLegendre`. -/
theorem convexLegendre_def (f : ℝ → EReal) (l : ℝ) :
    convexLegendre f l = ⨅ t : ℝ, f t - ((l * t : ℝ) : EReal) := rfl

@[simp, grind =]
theorem convexLegendre_top (l : ℝ) : convexLegendre (fun _ ↦ (⊤ : EReal)) l = ⊤ := by
  simp only [convexLegendre_def, EReal.top_sub_coe, iInf_top]

@[simp, grind =]
theorem convexLegendre_bot (l : ℝ) : convexLegendre (fun _ ↦ (⊥ : EReal)) l = ⊥ := by
  simp [convexLegendre_def]

@[simp, grind =]
theorem convexLegendre_zero (f : ℝ → EReal) : convexLegendre f 0 = ⨅ t : ℝ, f t := by
  simp [convexLegendre_def]

/-- `Real.convexLegendre f` is the pointwise negation of `TauCeti.fenchelConjugate` for scalar
multiplication on `ℝ`. -/
theorem convexLegendre_eq_neg_fenchelConjugate (f : ℝ → EReal) (l : ℝ) :
    convexLegendre f l = -TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f l := by
  rw [convexLegendre_def, TauCeti.fenchelConjugate_apply, EReal.neg_iSup]
  exact iInf_congr fun t ↦ by rw [LinearMap.mul_apply', mul_comm t l, EReal.neg_coe_sub]

/-- `Real.convexLegendre` is monotone with respect to the pointwise order on `ℝ → EReal`. -/
theorem convexLegendre_mono {f g : ℝ → EReal} (h : f ≤ g) :
    convexLegendre f ≤ convexLegendre g := fun _ ↦
  iInf_mono fun t ↦ EReal.sub_le_sub (h t) le_rfl

/-- Adding a finite real constant `c` commutes with `Real.convexLegendre`. -/
@[simp]
theorem convexLegendre_add_const (f : ℝ → EReal) (c l : ℝ) :
    convexLegendre (fun t ↦ f t + (c : EReal)) l = convexLegendre f l + (c : EReal) := by
  simp only [convexLegendre_def, ← EReal.sub_coe_add_eq_add_sub, ← EReal.iInf_add_coe]

/-- Adding a linear term `t ↦ c * t` shifts the slope parameter by `l ↦ l - c`. -/
theorem convexLegendre_add_linear (f : ℝ → EReal) (c l : ℝ) :
    convexLegendre (fun t ↦ f t + ((c * t : ℝ) : EReal)) l = convexLegendre f (l - c) :=
  iInf_congr fun t ↦ by rw [ereal_add_coe_sub_coe, sub_mul]

/-- Translating the primal argument by `s` adds `(l * s : EReal)` to `Real.convexLegendre`. -/
theorem convexLegendre_translate (f : ℝ → EReal) (s l : ℝ) :
    convexLegendre (fun t ↦ f (t + s)) l = convexLegendre f l + ((l * s : ℝ) : EReal) := by
  rw [convexLegendre_def, convexLegendre_def, EReal.iInf_add_coe]
  refine le_antisymm (le_iInf fun u ↦ ?_) (le_iInf fun t ↦ ?_)
  · have h := iInf_le (fun t : ℝ ↦ f (t + s) - ((l * t : ℝ) : EReal)) (u - s)
    rwa [sub_add_cancel, mul_sub, ereal_sub_coe_sub_eq_sub_add] at h
  · have h := iInf_le (fun u : ℝ ↦ f u - ((l * u : ℝ) : EReal) + ((l * s : ℝ) : EReal)) (t + s)
    rwa [← ereal_sub_coe_sub_eq_sub_add, ← mul_sub, add_sub_cancel_right] at h

/-- **Fenchel–Young inequality** for `Real.convexLegendre`, valid unconditionally on `EReal`. -/
theorem convexLegendre_add_mul_le (f : ℝ → EReal) (l t : ℝ) :
    convexLegendre f l + ((l * t : ℝ) : EReal) ≤ f t :=
  (add_le_add_left (iInf_le (fun s : ℝ ↦ f s - ((l * s : ℝ) : EReal)) t) _).trans_eq
    EReal.sub_add_cancel

/-- For every `f : ℝ → EReal`, `Real.convexLegendre f` is upper semicontinuous on `ℝ`. -/
theorem upperSemicontinuous_convexLegendre (f : ℝ → EReal) :
    UpperSemicontinuous (convexLegendre f) :=
  upperSemicontinuous_iInf fun t ↦
    (continuous_ereal_sub_coe (f t) (continuous_id.mul continuous_const)).upperSemicontinuous

/-- Extended-real concavity of `Real.convexLegendre f` for `θ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem convexLegendre_combo_ge (f : ℝ → EReal) (l₁ l₂ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((1 - θ : ℝ) : EReal) * convexLegendre f l₁ + (θ : EReal) * convexLegendre f l₂ ≤
      convexLegendre f ((1 - θ) * l₁ + θ * l₂) := by
  rcases (sub_nonneg.2 hθ.2).eq_or_lt with h1 | ha_pos
  · obtain rfl : θ = 1 := by linarith
    simp
  rcases hθ.1.eq_or_lt with rfl | hb_pos
  · simp
  refine le_iInf fun t ↦ (add_le_add
    (mul_le_mul_of_nonneg_left (iInf_le _ t) (by positivity))
    (mul_le_mul_of_nonneg_left (iInf_le _ t) (by positivity))).trans ?_
  refine (ereal_combo_sub_le ha_pos hb_pos (sub_add_cancel 1 θ) (f t) (l₁ * t) (l₂ * t)).trans_eq ?_
  congr 2; ring

/-- On any convex subset `S ⊆ ℝ` where `Real.convexLegendre f` is finite, its real projection
`l ↦ (convexLegendre f l).toReal` is concave on `S`. -/
theorem concaveOn_toReal_convexLegendre {f : ℝ → EReal} {S : Set ℝ} (hS : Convex ℝ S)
    (hfin : ∀ l ∈ S, convexLegendre f l ≠ ⊥ ∧ convexLegendre f l ≠ ⊤) :
    ConcaveOn ℝ S (fun l ↦ (convexLegendre f l).toReal) :=
  concaveOn_toReal_of_combo_ge hS (convexLegendre_combo_ge f) hfin

/-- **One-dimensional Fenchel–Moreau biconjugation** in `EReal` for lower semicontinuous functions
with convex epigraph that never take `⊥`. -/
theorem convexLegendre_biconjugate {f : ℝ → EReal}
    (hf : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ s : ℝ, f s ≠ ⊥) (t : ℝ) :
    (⨆ l : ℝ, (convexLegendre f l + ((l * t : ℝ) : EReal))) = f t := by
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, LinearMap.mul ℝ ℝ x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by rw [LinearMap.mul_apply', ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]⟩
  have hfm := congr_fun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hf hlsc hbot) t
  rw [TauCeti.fenchelConjugate_apply] at hfm; rw [← hfm]
  exact iSup_congr fun l ↦ by
    rw [convexLegendre_eq_neg_fenchelConjugate, LinearMap.flip_apply, LinearMap.mul_apply',
      mul_comm t l, sub_eq_add_neg, add_comm]

/-- **One-dimensional Fenchel–Moreau biconjugation** for `f : ℝ → ℝ` with `ConvexOn ℝ Set.univ f`.
-/
theorem convexLegendre_biconjugate_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (t : ℝ) :
    (⨆ l : ℝ, (convexLegendre (fun s ↦ (f s : EReal)) l + ((l * t : ℝ) : EReal))) =
      (f t : EReal) := by
  have hset : {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | p.1 ∈ univ ∧ f p.1 ≤ p.2} := by ext p; simp
  exact convexLegendre_biconjugate (hset ▸ hf.convex_epigraph)
    (continuous_coe_real_ereal.comp hf.locallyLipschitz.continuous).lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _) t

/-- If `f : ℝ → ℝ` has secant slopes bounded below by `a`, then `Real.convexLegendre` of `f` equals
`⊥` at every slope `l < a`. -/
theorem convexLegendre_eq_bot_of_lt {f : ℝ → ℝ} {a l : ℝ}
    (ha : ∀ s t : ℝ, s ≤ t → a * (t - s) ≤ f t - f s) (hl : l < a) :
    convexLegendre (fun s ↦ (f s : EReal)) l = ⊥ := by
  refine eq_bot_iff.2 (EReal.le_of_forall_lt_iff_le.1 fun z _ ↦ ?_)
  have hpos : 0 < a - l := sub_pos.2 hl
  let t : ℝ := min 0 ((z - f 0) / (a - l))
  have ht_mul : t * (a - l) ≤ z - f 0 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
  have hsec : a * (0 - t) ≤ f 0 - f t := ha t 0 (min_le_left _ _)
  exact ((iInf_le (fun s : ℝ ↦ (f s : EReal) - ((l * s : ℝ) : EReal)) t).trans_eq
    (by rw [EReal.coe_sub])).trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- If `f : ℝ → ℝ` has secant slopes bounded above by `b`, then `Real.convexLegendre` of `f` equals
`⊥` at every slope `l > b`. -/
theorem convexLegendre_eq_bot_of_gt {f : ℝ → ℝ} {b l : ℝ}
    (hb : ∀ s t : ℝ, s ≤ t → f t - f s ≤ b * (t - s)) (hl : b < l) :
    convexLegendre (fun s ↦ (f s : EReal)) l = ⊥ := by
  refine eq_bot_iff.2 (EReal.le_of_forall_lt_iff_le.1 fun z _ ↦ ?_)
  have hpos : 0 < l - b := sub_pos.2 hl
  let t : ℝ := max 0 ((f 0 - z) / (l - b))
  have ht_mul : f 0 - z ≤ t * (l - b) :=
    (div_mul_cancel₀ (f 0 - z) hpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
  have hsec : f t - f 0 ≤ b * (t - 0) := hb 0 t (le_max_left _ _)
  exact ((iInf_le (fun s : ℝ ↦ (f s : EReal) - ((l * s : ℝ) : EReal)) t).trans_eq
    (by rw [EReal.coe_sub])).trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- **Slope-bounded compact-interval Fenchel–Moreau biconjugation**: if `f : ℝ → ℝ` is convex on
`ℝ` and its secant slopes lie in `[a, b]`, then the biconjugate supremum restricts to `Icc a b`. -/
theorem iSup_Icc_convexLegendre_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {a b : ℝ}
    (hslope : ∀ s t : ℝ, s ≤ t → a * (t - s) ≤ f t - f s ∧ f t - f s ≤ b * (t - s)) (t : ℝ) :
    (⨆ l : Icc a b,
      convexLegendre (fun s ↦ (f s : EReal)) l.val + ((l.val * t : ℝ) : EReal)) =
        (f t : EReal) := by
  rw [← convexLegendre_biconjugate_of_convexOn hf t]
  refine le_antisymm (iSup_le fun l ↦ le_iSup
    (fun r : ℝ ↦ convexLegendre (fun s ↦ (f s : EReal)) r + ((r * t : ℝ) : EReal)) l.val)
    (iSup_le fun l ↦ ?_)
  rcases lt_or_ge l a with hla | hal
  · rw [convexLegendre_eq_bot_of_lt (fun s u hsu ↦ (hslope s u hsu).1) hla, EReal.bot_add]
    exact bot_le
  · rcases le_or_gt l b with hlb | hbl
    · exact le_iSup
        (fun r : Icc a b ↦ convexLegendre (fun s ↦ (f s : EReal)) r.val + ((r.val * t : ℝ) : EReal))
        ⟨l, hal, hlb⟩
    · rw [convexLegendre_eq_bot_of_gt (fun s u hsu ↦ (hslope s u hsu).2) hbl, EReal.bot_add]
      exact bot_le

end Real

/-! ### Shrinking-interval right-continuity of suprema -/

private lemma eventually_Icc_forall_lt_of_upperSemicontinuousWithinAt {β : Type*} [Preorder β]
    {g : ℝ → β} {a : ℝ} (hg : UpperSemicontinuousWithinAt g (Ici a) a) {c : β} (hc : g a < c) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ l ∈ Icc a (a + δ), g l < c := by
  have hev : ∀ᶠ l in 𝓝[Ici a] a, g l < c := hg c hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hlt⟩ := hev
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε))]
    with δ hδ l hl
  have hdist : dist l a < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hl.1)]; linarith [hl.2, mem_Iio.1 hδ.2]
  exact hlt hdist hl.1

/-- If `g : ℝ → β` into a densely ordered complete linear order with the order topology (such as
`EReal`) is upper semicontinuous within `Set.Ici a` at `a`, then `⨆ l : Set.Icc a (a + δ), g l.1`
converges to `g a` as `δ → 0⁺`. -/
theorem tendsto_iSup_Icc_right_of_upperSemicontinuousWithinAt {β : Type*}
    [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] [DenselyOrdered β]
    {g : ℝ → β} {a : ℝ} (hg : UpperSemicontinuousWithinAt g (Ici a) a) :
    Tendsto (fun δ : ℝ ↦ ⨆ l : Icc a (a + δ), g l.val) (𝓝[>] 0) (𝓝 (g a)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact hy.trans_le (le_iSup (fun l : Icc a (a + δ) ↦ g l.val) ⟨a, le_rfl, by linarith⟩)
  · obtain ⟨c, hac, hcy⟩ := exists_between hy
    filter_upwards [eventually_Icc_forall_lt_of_upperSemicontinuousWithinAt hg hac] with δ hδ
    exact (iSup_le fun (l : Icc a (a + δ)) ↦ (hδ l.val l.property).le).trans_lt hcy

/-- If `g : ℝ → ℝ` is upper semicontinuous within `Set.Ici a` at `a`, then `g` is bounded above on
`Set.Icc a (a + δ)` for all sufficiently small `δ > 0`. -/
theorem eventually_bddAbove_Icc_of_upperSemicontinuousWithinAt {g : ℝ → ℝ} {a : ℝ}
    (hg : UpperSemicontinuousWithinAt g (Ici a) a) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, BddAbove (range fun l : Icc a (a + δ) ↦ g l.val) := by
  filter_upwards [eventually_Icc_forall_lt_of_upperSemicontinuousWithinAt hg (lt_add_one (g a))]
    with δ hδ
  exact ⟨g a + 1, by rintro _ ⟨l, rfl⟩; exact (hδ l.val l.property).le⟩

/-- Real-valued shrinking-interval right-continuity: if `g : ℝ → ℝ` is upper semicontinuous within
`Set.Ici a` at `a`, then `⨆ l : Set.Icc a (a + δ), g l.1` converges to `g a` as `δ → 0⁺`. -/
theorem tendsto_ciSup_Icc_right_of_upperSemicontinuousWithinAt {g : ℝ → ℝ} {a : ℝ}
    (hg : UpperSemicontinuousWithinAt g (Ici a) a) :
    Tendsto (fun δ : ℝ ↦ ⨆ l : Icc a (a + δ), g l.val) (𝓝[>] 0) (𝓝 (g a)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      eventually_bddAbove_Icc_of_upperSemicontinuousWithinAt hg] with δ (hδ : 0 < δ) hbdd
    exact hy.trans_le (le_ciSup hbdd ⟨a, le_rfl, by linarith⟩)
  · obtain ⟨c, hac, hcy⟩ := exists_between hy
    filter_upwards [self_mem_nhdsWithin,
      eventually_Icc_forall_lt_of_upperSemicontinuousWithinAt hg hac] with δ (hδ : 0 < δ) hlt
    have hne : Nonempty (Icc a (a + δ)) := ⟨⟨a, le_rfl, by linarith⟩⟩
    exact (ciSup_le fun (l : Icc a (a + δ)) ↦ (hlt l.val l.property).le).trans_lt hcy

/-! ### Part 2: Kiselman's partial Legendre transform -/

namespace Complex

/-- **Kiselman's partial Legendre transform** of `u : X → ℂ → EReal` at slope parameter `l : ℝ`
and base point `z : X`, defined along `τ ≠ 0` by
`⨅ (τ : ℂ) (_ : τ ≠ 0), u z τ - ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal)`. -/
noncomputable def kiselmanLegendre {X : Type*} (u : X → ℂ → EReal) (l : ℝ) (z : X) : EReal :=
  ⨅ (τ : ℂ) (_ : τ ≠ 0), u z τ - ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal)

/-- Explicit unfolding of `Complex.kiselmanLegendre`. -/
theorem kiselmanLegendre_def {X : Type*} (u : X → ℂ → EReal) (l : ℝ) (z : X) :
    kiselmanLegendre u l z =
      ⨅ (τ : ℂ) (_ : τ ≠ 0), u z τ - ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal) := rfl

private lemma kiselmanLegendre_le_apply {X : Type*} (u : X → ℂ → EReal) (l : ℝ) (z : X)
    {τ : ℂ} (hτ : τ ≠ 0) :
    kiselmanLegendre u l z ≤ u z τ - ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal) :=
  (iInf_le _ τ).trans (iInf_le _ hτ)

@[simp, grind =]
theorem kiselmanLegendre_top {X : Type*} (l : ℝ) (z : X) :
    kiselmanLegendre (fun _ _ ↦ (⊤ : EReal)) l z = ⊤ := by
  simp only [kiselmanLegendre_def, EReal.top_sub_coe, iInf_top]

@[simp, grind =]
theorem kiselmanLegendre_bot {X : Type*} (l : ℝ) (z : X) :
    kiselmanLegendre (fun _ _ ↦ (⊥ : EReal)) l z = ⊥ :=
  eq_bot_iff.2 ((kiselmanLegendre_le_apply _ l z one_ne_zero).trans_eq (by simp))

@[simp, grind =]
theorem kiselmanLegendre_zero {X : Type*} (u : X → ℂ → EReal) (z : X) :
    kiselmanLegendre u 0 z = ⨅ (τ : ℂ) (_ : τ ≠ 0), u z τ := by
  simp [kiselmanLegendre_def]

/-- Pointwise monotonicity of `Complex.kiselmanLegendre` with respect to `u₁ ≤ u₂`. -/
theorem kiselmanLegendre_mono {X : Type*} {u₁ u₂ : X → ℂ → EReal} (h : u₁ ≤ u₂) (l : ℝ) :
    kiselmanLegendre u₁ l ≤ kiselmanLegendre u₂ l := fun z ↦
  iInf₂_mono fun τ _ ↦ EReal.sub_le_sub (h z τ) le_rfl

/-- Adding a finite real constant `c` commutes with `Complex.kiselmanLegendre`. -/
@[simp]
theorem kiselmanLegendre_add_const {X : Type*} (u : X → ℂ → EReal) (c l : ℝ) (z : X) :
    kiselmanLegendre (fun w τ ↦ u w τ + (c : EReal)) l z =
      kiselmanLegendre u l z + (c : EReal) := by
  simp only [kiselmanLegendre_def, ← EReal.sub_coe_add_eq_add_sub, ← EReal.iInf_add_coe]

/-- Adding `c * Real.log (‖τ‖ ^ 2)` shifts the slope parameter from `l` to `l - c`. -/
theorem kiselmanLegendre_add_mul_log_normSq {X : Type*} (u : X → ℂ → EReal) (c l : ℝ) (z : X) :
    kiselmanLegendre (fun w τ ↦ u w τ + ((c * Real.log (‖τ‖ ^ 2) : ℝ) : EReal)) l z =
      kiselmanLegendre u (l - c) z :=
  iInf_congr fun τ ↦ iInf_congr fun _ ↦ by rw [ereal_add_coe_sub_coe, sub_mul]

/-- Scaling `τ ↦ (r : ℂ) * τ` for `0 < r` shifts `Complex.kiselmanLegendre` by
`(l * Real.log (r ^ 2) : EReal)`. -/
theorem kiselmanLegendre_scale_tau {X : Type*} (u : X → ℂ → EReal) {r : ℝ} (hr : 0 < r)
    (l : ℝ) (z : X) :
    kiselmanLegendre (fun w τ ↦ u w ((r : ℂ) * τ)) l z =
      kiselmanLegendre u l z + ((l * Real.log (r ^ 2) : ℝ) : EReal) := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hr_sq : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [kiselmanLegendre_def, kiselmanLegendre_def, EReal.iInf_add_coe]
  simp_rw [EReal.iInf_add_coe]
  refine le_antisymm (le_iInf₂ fun σ hσ ↦ ?_) (le_iInf₂ fun τ hτ ↦ ?_)
  · have h := (iInf_le (fun τ : ℂ ↦ ⨅ (_ : τ ≠ 0),
      u z ((r : ℂ) * τ) - ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal)) ((r : ℂ)⁻¹ * σ)).trans
      (iInf_le _ (mul_ne_zero (inv_ne_zero hrC) hσ))
    have hnorm : ‖(r : ℂ)⁻¹ * σ‖ ^ 2 = ‖σ‖ ^ 2 / r ^ 2 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_pow]
    rwa [mul_inv_cancel_left₀ hrC, hnorm,
      Real.log_div (sq_pos_of_pos (norm_pos_iff.2 hσ)).ne' hr_sq.ne', mul_sub,
      ereal_sub_coe_sub_eq_sub_add] at h
  · have h := (iInf_le (fun σ : ℂ ↦ ⨅ (_ : σ ≠ 0),
      u z σ - ((l * Real.log (‖σ‖ ^ 2) : ℝ) : EReal) + ((l * Real.log (r ^ 2) : ℝ) : EReal))
      ((r : ℂ) * τ)).trans (iInf_le _ (mul_ne_zero hrC hτ))
    have hnorm : ‖(r : ℂ) * τ‖ ^ 2 = r ^ 2 * ‖τ‖ ^ 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_pow]
    rwa [hnorm, Real.log_mul hr_sq.ne' (sq_pos_of_pos (norm_pos_iff.2 hτ)).ne', mul_add,
      ← ereal_sub_coe_sub_eq_sub_add, add_sub_cancel_left] at h

private lemma log_norm_sq_exp_div_two (t : ℝ) :
    Real.log (‖((Real.exp (t / 2) : ℝ) : ℂ)‖ ^ 2) = t := by
  rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul,
    show ((2 : ℕ) : ℝ) * (t / 2) = t by ring, Real.log_exp]

private lemma radial_eq_of_circle_invariant {Y : Type*} {φ : ℂ → Y}
    (hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ τ : ℂ, φ (ζ * τ) = φ τ) {τ : ℂ} (hτ : τ ≠ 0) :
    φ τ = φ ((‖τ‖ : ℝ) : ℂ) := by
  have hpos : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hζ : ‖τ / (‖τ‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  exact (congrArg φ (div_mul_cancel₀ τ (ofReal_ne_zero.2 hpos.ne')).symm).trans
    (hinv (τ / (‖τ‖ : ℂ)) hζ _)

/-- **Circular fiber reduction**: when `u z` is `S¹`-invariant on `ℂ`, Kiselman's partial Legendre
transform equals `Real.convexLegendre (fun t ↦ u z (Real.exp (t / 2) : ℂ)) l`. -/
theorem kiselmanLegendre_eq_convexLegendre {X : Type*} {u : X → ℂ → EReal} {z : X}
    (hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ τ : ℂ, u z (ζ * τ) = u z τ) (l : ℝ) :
    kiselmanLegendre u l z = Real.convexLegendre (fun t ↦ u z (Real.exp (t / 2) : ℂ)) l := by
  refine le_antisymm (le_iInf fun t ↦ ?_) (le_iInf₂ fun τ hτ ↦ ?_)
  · exact (kiselmanLegendre_le_apply u l z (ofReal_ne_zero.2 (Real.exp_pos (t / 2)).ne')).trans_eq
      (by rw [log_norm_sq_exp_div_two])
  · let t : ℝ := Real.log (‖τ‖ ^ 2)
    have hexp : Real.exp (t / 2) = ‖τ‖ := by
      rw [show t / 2 = Real.log ‖τ‖ by simp only [t, Real.log_pow, Nat.cast_ofNat]; ring,
        Real.exp_log (norm_pos_iff.2 hτ)]
    exact (iInf_le (fun s : ℝ ↦ u z (Real.exp (s / 2) : ℂ) - ((l * s : ℝ) : EReal)) t).trans_eq
      (by rw [hexp, ← radial_eq_of_circle_invariant hinv hτ])

/-- **Fenchel–Young inequality** for `Complex.kiselmanLegendre` along `τ ≠ 0`. -/
theorem kiselmanLegendre_add_mul_log_le {X : Type*} (u : X → ℂ → EReal) (l : ℝ) (z : X)
    {τ : ℂ} (hτ : τ ≠ 0) :
    kiselmanLegendre u l z + ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal) ≤ u z τ :=
  (add_le_add_left (kiselmanLegendre_le_apply u l z hτ) _).trans_eq EReal.sub_add_cancel

/-- Extended-real concavity of `l ↦ Complex.kiselmanLegendre u l z` for `θ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem kiselmanLegendre_combo_ge {X : Type*} (u : X → ℂ → EReal) (z : X) (l₁ l₂ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((1 - θ : ℝ) : EReal) * kiselmanLegendre u l₁ z + (θ : EReal) * kiselmanLegendre u l₂ z ≤
      kiselmanLegendre u ((1 - θ) * l₁ + θ * l₂) z := by
  rcases (sub_nonneg.2 hθ.2).eq_or_lt with h1 | ha_pos
  · obtain rfl : θ = 1 := by linarith
    simp
  rcases hθ.1.eq_or_lt with rfl | hb_pos
  · simp
  refine le_iInf₂ fun τ hτ ↦ (add_le_add
    (mul_le_mul_of_nonneg_left (kiselmanLegendre_le_apply u l₁ z hτ) (by positivity))
    (mul_le_mul_of_nonneg_left (kiselmanLegendre_le_apply u l₂ z hτ) (by positivity))).trans ?_
  refine (ereal_combo_sub_le ha_pos hb_pos (sub_add_cancel 1 θ) (u z τ) _ _).trans_eq ?_
  congr 2; ring

/-- Real concavity of `l ↦ (Complex.kiselmanLegendre u l z).toReal` on any convex set `S ⊆ ℝ`
where `Complex.kiselmanLegendre u · z` takes finite real values. -/
theorem concaveOn_toReal_kiselmanLegendre {X : Type*} {u : X → ℂ → EReal} {z : X} {S : Set ℝ}
    (hS : Convex ℝ S) (hfin : ∀ l ∈ S, kiselmanLegendre u l z ≠ ⊥ ∧ kiselmanLegendre u l z ≠ ⊤) :
    ConcaveOn ℝ S (fun l ↦ (kiselmanLegendre u l z).toReal) :=
  concaveOn_toReal_of_combo_ge hS (kiselmanLegendre_combo_ge u z) hfin

/-- Upper semicontinuity of `l ↦ Complex.kiselmanLegendre u l z` in the slope parameter `l`. -/
theorem upperSemicontinuous_kiselmanLegendre_param {X : Type*} (u : X → ℂ → EReal) (z : X) :
    UpperSemicontinuous (fun l ↦ kiselmanLegendre u l z) :=
  upperSemicontinuous_biInf fun τ _ ↦
    (continuous_ereal_sub_coe (u z τ) (continuous_id.mul continuous_const)).upperSemicontinuous

/-- Spatial upper semicontinuity: if `z ↦ u z τ` is upper semicontinuous on `X` for every `τ ≠ 0`,
then `Complex.kiselmanLegendre u l` is upper semicontinuous on `X`. -/
theorem upperSemicontinuous_kiselmanLegendre_space {X : Type*} [TopologicalSpace X]
    {u : X → ℂ → EReal} (hu : ∀ τ : ℂ, τ ≠ 0 → UpperSemicontinuous (fun z ↦ u z τ)) (l : ℝ) :
    UpperSemicontinuous (kiselmanLegendre u l) := by
  refine upperSemicontinuous_biInf fun τ hτ x y hy ↦ ?_
  let c : ℝ := l * Real.log (‖τ‖ ^ 2)
  have hy' : u x τ < y + (c : EReal) :=
    EReal.sub_add_cancel.symm.trans_lt ((EReal.add_lt_add_iff_coe_right c).2 hy)
  filter_upwards [hu τ hτ x _ hy'] with x' hx'
  exact (EReal.add_lt_add_iff_coe_right c).1 (EReal.sub_add_cancel.trans_lt hx')

/-- **Fiberwise Fenchel–Moreau inversion** for `Complex.kiselmanLegendre` when `u z` is
`S¹`-invariant and its radial profile `t ↦ u z (Real.exp (t / 2) : ℂ)` is finite and convex. -/
theorem kiselmanLegendre_biconjugate_of_radial_convex {X : Type*} {u : X → ℂ → EReal} {z : X}
    (hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ τ : ℂ, u z (ζ * τ) = u z τ)
    (hfin : ∀ t : ℝ, u z (Real.exp (t / 2) : ℂ) ≠ ⊥ ∧ u z (Real.exp (t / 2) : ℂ) ≠ ⊤)
    (hconv : ConvexOn ℝ univ (fun t ↦ (u z (Real.exp (t / 2) : ℂ)).toReal))
    {τ : ℂ} (hτ : τ ≠ 0) :
    (⨆ l : ℝ, (kiselmanLegendre u l z + ((l * Real.log (‖τ‖ ^ 2) : ℝ) : EReal))) = u z τ := by
  have hcoe : (fun t : ℝ ↦ u z (Real.exp (t / 2) : ℂ)) =
      fun t : ℝ ↦ ((u z (Real.exp (t / 2) : ℂ)).toReal : EReal) :=
    funext fun t ↦ (EReal.coe_toReal (hfin t).2 (hfin t).1).symm
  have hexp : Real.exp (Real.log (‖τ‖ ^ 2) / 2) = ‖τ‖ := by
    rw [show Real.log (‖τ‖ ^ 2) / 2 = Real.log ‖τ‖ by rw [Real.log_pow, Nat.cast_ofNat]; ring,
      Real.exp_log (norm_pos_iff.2 hτ)]
  simp_rw [kiselmanLegendre_eq_convexLegendre hinv, hcoe]
  rw [Real.convexLegendre_biconjugate_of_convexOn hconv (Real.log (‖τ‖ ^ 2)), ← congr_fun hcoe,
    hexp, ← radial_eq_of_circle_invariant hinv hτ]

/-- **Right-continuity of shrinking-interval Kiselman suprema** as `δ → 0⁺`. -/
theorem tendsto_iSup_Icc_kiselmanLegendre_right {X : Type*} (u : X → ℂ → EReal) (a : ℝ) (z : X) :
    Tendsto (fun δ : ℝ ↦ ⨆ l : Icc a (a + δ), kiselmanLegendre u l.val z)
      (𝓝[>] 0) (𝓝 (kiselmanLegendre u a z)) :=
  tendsto_iSup_Icc_right_of_upperSemicontinuousWithinAt
    ((upperSemicontinuous_kiselmanLegendre_param u z).upperSemicontinuousWithinAt (Ici a) a)

end Complex

/-! ### Part 3: Topological upper semicontinuity of concave supremum envelopes -/

private lemma concaveOn_sub_le_right_of_mid {a b a' b' C : ℝ} (ha : a ≤ a') (hab' : a' < b')
    (hb : b' ≤ b) {g : ℝ → ℝ} (hconc : ConcaveOn ℝ (Icc a b) g)
    (ha' : |g a'| ≤ C) (hm : |g ((a' + b') / 2)| ≤ C) {s t : ℝ}
    (hms : (a' + b') / 2 ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    g t ≤ g s + (4 * C / (b' - a')) * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp
  let m : ℝ := (a' + b') / 2
  have ha'm : a' < m := by dsimp [m]; linarith
  have ha'_mem : a' ∈ Icc a b := ⟨ha, hab'.le.trans hb⟩
  have ht_mem : t ∈ Icc a b := ⟨(ha.trans ha'm.le).trans (hms.trans hst_lt.le), htb⟩
  have hslope_le : (g t - g s) / (t - s) ≤ (g m - g a') / (m - a') := by
    rcases hms.eq_or_lt with rfl | hms_lt
    · exact hconc.slope_anti_adjacent ha'_mem ht_mem ha'm hst_lt
    · exact (hconc.slope_anti_adjacent ⟨ha.trans ha'm.le, (hms_lt.trans hst_lt).le.trans htb⟩
        ht_mem hms_lt hst_lt).trans (hconc.slope_anti_adjacent ha'_mem
        ⟨(ha.trans ha'm.le).trans hms_lt.le, hst_lt.le.trans htb⟩ ha'm hms_lt)
  have hnum : g m - g a' ≤ 2 * C := by
    linarith [(le_abs_self (g m)).trans hm, neg_le_of_abs_le ha']
  have hba_pos : 0 < b' - a' := sub_pos.2 hab'
  have hL : (g m - g a') / (m - a') ≤ 4 * C / (b' - a') := by
    rw [show m - a' = (b' - a') / 2 by dsimp [m]; ring]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
      (by rw [div_div_eq_mul_div]; ring)
  linarith [(div_le_iff₀ (sub_pos.2 hst_lt)).1 (hslope_le.trans hL)]

private lemma concaveOn_sub_le_left_of_mid {a b a' b' C : ℝ} (ha : a ≤ a') (hab' : a' < b')
    (hb : b' ≤ b) {g : ℝ → ℝ} (hconc : ConcaveOn ℝ (Icc a b) g)
    (hm : |g ((a' + b') / 2)| ≤ C) (hb' : |g b'| ≤ C) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htm : t ≤ (a' + b') / 2) :
    g s ≤ g t + (4 * C / (b' - a')) * (t - s) := by
  let g' : ℝ → ℝ := fun u ↦ g (a + b - u)
  have hconc' : ConcaveOn ℝ (Icc a b) g' := by
    refine ⟨convex_Icc a b, fun u₁ hu₁ u₂ hu₂ α β hα hβ hαβ ↦ ?_⟩
    have hx₁ : a + b - u₁ ∈ Icc a b := ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
    have hx₂ : a + b - u₂ ∈ Icc a b := ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
    have hlin : a + b - (α * u₁ + β * u₂) = α * (a + b - u₁) + β * (a + b - u₂) := by
      linear_combination (a + b) * hαβ.symm
    simpa only [g', smul_eq_mul, hlin] using hconc.2 hx₁ hx₂ hα hβ hαβ
  have hm' : |g' (((a + b - b') + (a + b - a')) / 2)| ≤ C := by
    dsimp [g']; rwa [show ((a + b - b') + (a + b - a')) / 2 = a + b - (a' + b') / 2 by ring,
      sub_sub_cancel]
  have ha'' : |g' (a + b - b')| ≤ C := by dsimp [g']; rwa [sub_sub_cancel]
  have hres := concaveOn_sub_le_right_of_mid (a := a) (b := b) (a' := a + b - b')
    (b' := a + b - a') (by linarith) (by linarith) (by linarith) hconc' ha'' hm'
    (s := a + b - t) (t := a + b - s) (by linarith) (by linarith) (by linarith)
  dsimp [g'] at hres
  rwa [sub_sub_cancel, sub_sub_cancel, show (a + b - s) - (a + b - t) = t - s by ring,
    show (a + b - a') - (a + b - b') = b' - a' by ring] at hres

private lemma exists_nhds_concave_lipschitz {X : Type*} [TopologicalSpace X]
    {a b a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b) {v : ℝ → X → ℝ}
    (hconc : ∀ x : X, ConcaveOn ℝ (Icc a b) (fun l ↦ v l x))
    (hbdd : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, ∀ l ∈ Icc a' b', ∀ x ∈ U, |v l x| ≤ C) (x₀ : X) :
    ∃ U ∈ 𝓝 x₀, ∃ C ≥ 0, ∃ L ≥ 0, ∀ x ∈ U, v ((a' + b') / 2) x ≤ C ∧
      (∀ s t, a ≤ s → s ≤ t → t ≤ (a' + b') / 2 → v s x ≤ v t x + L * (t - s)) ∧
      (∀ s t, (a' + b') / 2 ≤ s → s ≤ t → t ≤ b → v t x ≤ v s x + L * (t - s)) := by
  obtain ⟨U, hU, C₀, hC₀⟩ := hbdd x₀
  let C : ℝ := max C₀ 0
  let m : ℝ := (a' + b') / 2
  refine ⟨U, hU, C, le_max_right _ _, 4 * C / (b' - a'),
    div_nonneg (by positivity) (sub_pos.2 hab').le, fun x hx ↦ ?_⟩
  have ha'x : |v a' x| ≤ C := (hC₀ a' ⟨le_rfl, hab'.le⟩ x hx).trans (le_max_left _ _)
  have hmx : |v m x| ≤ C :=
    (hC₀ m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩ x hx).trans (le_max_left _ _)
  have hb'x : |v b' x| ≤ C := (hC₀ b' ⟨hab'.le, le_rfl⟩ x hx).trans (le_max_left _ _)
  exact ⟨(le_abs_self _).trans hmx,
    fun s t has hst htm ↦ concaveOn_sub_le_left_of_mid ha hab' hb (hconc x) hmx hb'x has hst htm,
    fun s t hms hst htb ↦ concaveOn_sub_le_right_of_mid ha hab' hb (hconc x) ha'x hmx hms hst htb⟩

private lemma exists_grid_right {a m δ : ℝ} (ham : a ≤ m) (hδ : 0 < δ) :
    ∃ F : Finset ℝ, (∀ q ∈ F, q ∈ Icc a m) ∧ ∀ l ∈ Icc a m, ∃ q ∈ F, l ≤ q ∧ q - l ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((m - a) / δ)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let step : ℝ := (m - a) / (N : ℝ)
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.2 ham) hN_pos.le
  have hN_gt : (m - a) / δ < (N : ℝ) := hn.trans (by dsimp [N]; norm_cast; exact Nat.lt_succ_self n)
  have hstep_le : step ≤ δ := by
    dsimp [step]; rw [div_le_iff₀ hN_pos, mul_comm]; exact ((div_lt_iff₀ hδ).1 hN_gt).le
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
  refine ⟨(Finset.range (N + 1)).image pt, fun q hq ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep_nonneg),
      (add_le_add_right (mul_le_mul_of_nonneg_right hkN hstep_nonneg) a).trans_eq
        (by dsimp [step]; rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel])⟩
  · let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ l ≤ pt k)
    have hSne : S.Nonempty := ⟨N, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self N),
      by dsimp [pt, step]; rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]; exact hl.2⟩⟩
    set k : ℕ := S.min' hSne with hk_def
    have hk_mem : k ∈ S := S.min'_mem hSne
    obtain ⟨hk_range, hlk⟩ := Finset.mem_filter.1 hk_mem
    refine ⟨pt k, Finset.mem_image_of_mem pt hk_range, hlk, ?_⟩
    rcases hk : k with _ | j
    · simp only [pt, Nat.cast_zero, zero_mul, add_zero]; linarith [hl.1, hδ]
    · have hj_notMem : j ∉ S := fun hj ↦ by
        have hle : j + 1 ≤ j := hk ▸ S.min'_le j hj
        omega
      have hj_range : j ∈ Finset.range (N + 1) :=
        Finset.mem_range.2 (by have := Finset.mem_range.1 hk_range; omega)
      have hgt : pt j < l := not_le.1 fun hle ↦ hj_notMem (Finset.mem_filter.2 ⟨hj_range, hle⟩)
      have hsucc : pt (j + 1) = pt j + step := by dsimp [pt]; push_cast; ring
      have hlk' : l ≤ pt (j + 1) := hk ▸ hlk
      linarith

private lemma exists_grid_left {m b δ : ℝ} (hmb : m ≤ b) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, (∀ p ∈ G, p ∈ Icc m b) ∧ ∀ l ∈ Icc m b, ∃ p ∈ G, p ≤ l ∧ l - p ≤ δ := by
  obtain ⟨F, hF_mem, hF_approx⟩ := exists_grid_right (a := -b) (m := -m) (by linarith) hδ
  refine ⟨F.image Neg.neg, fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨by linarith [(hF_mem q hq).2], by linarith [(hF_mem q hq).1]⟩
  · obtain ⟨q, hqF, hlq, hq_sub⟩ := hF_approx (-l) ⟨by linarith [hl.2], by linarith [hl.1]⟩
    exact ⟨-q, Finset.mem_image_of_mem _ hqF, by linarith, by linarith⟩

/-- **Uniform local upper bound on `[a, b]`** for concave families locally bounded in absolute
value on a nondegenerate interior subinterval `[a', b'] ⊆ [a, b]`. -/
theorem exists_nhds_le_of_concaveOn_locallyBounded {X : Type*} [TopologicalSpace X]
    {a b a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b) {v : ℝ → X → ℝ}
    (hconc : ∀ x : X, ConcaveOn ℝ (Icc a b) (fun l ↦ v l x))
    (hbdd : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, ∀ l ∈ Icc a' b', ∀ x ∈ U, |v l x| ≤ C) (x₀ : X) :
    ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ l ∈ Icc a b, ∀ x ∈ U, v l x ≤ M := by
  obtain ⟨U, hU, C, _, L, hL, hlip⟩ :=
    exists_nhds_concave_lipschitz ha hab' hb hconc hbdd x₀
  let m : ℝ := (a' + b') / 2
  refine ⟨U, hU, C + L * (b - a), fun l hl x hx ↦ ?_⟩
  obtain ⟨hvm, hleft, hright⟩ := hlip x hx
  rcases le_total l m with hlm | hml
  · exact (hleft l m hl.1 hlm le_rfl).trans
      (add_le_add hvm (mul_le_mul_of_nonneg_left (by dsimp [m]; linarith [hl.1]) hL))
  · exact (hright m l le_rfl hml hl.2).trans
      (add_le_add hvm (mul_le_mul_of_nonneg_left (by dsimp [m]; linarith [hl.2]) hL))

/-- Pointwise upper-boundedness guard on `Set.Icc a b` for concave families locally bounded on
`[a', b'] ⊆ [a, b]`. -/
theorem bddAbove_range_Icc_of_concaveOn_locallyBounded {X : Type*} [TopologicalSpace X]
    {a b a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b) {v : ℝ → X → ℝ}
    (hconc : ∀ x : X, ConcaveOn ℝ (Icc a b) (fun l ↦ v l x))
    (hbdd : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, ∀ l ∈ Icc a' b', ∀ x ∈ U, |v l x| ≤ C) (x : X) :
    BddAbove (range fun l : Icc a b ↦ v l.val x) := by
  obtain ⟨U, hU, M, hM⟩ := exists_nhds_le_of_concaveOn_locallyBounded ha hab' hb hconc hbdd x
  exact ⟨M, by rintro _ ⟨l, rfl⟩; exact hM l.val l.property x (mem_of_mem_nhds hU)⟩

/-- **Topological upper semicontinuity of concave supremum envelopes** (Witt Nyström): if
`a ≤ a' < b' ≤ b`, each `v l` (`l ∈ [a, b]`) is upper semicontinuous on `X`, each `l ↦ v l x` is
concave on `[a, b]`, and `v` is locally uniformly bounded in absolute value on `[a', b']`, then
`x ↦ ⨆ l : Set.Icc a b, v l.1 x` is upper semicontinuous on `X`. -/
theorem upperSemicontinuous_iSup_Icc_of_concaveOn_locallyBounded {X : Type*}
    [TopologicalSpace X] {a b a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    {v : ℝ → X → ℝ} (husc : ∀ l ∈ Icc a b, UpperSemicontinuous (v l))
    (hconc : ∀ x : X, ConcaveOn ℝ (Icc a b) (fun l ↦ v l x))
    (hbdd : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, ∀ l ∈ Icc a' b', ∀ x ∈ U, |v l x| ≤ C) :
    UpperSemicontinuous (fun x ↦ ⨆ l : Icc a b, v l.val x) := by
  intro x₀ y hy
  let S : X → ℝ := fun x ↦ ⨆ l : Icc a b, v l.val x
  change S x₀ < y at hy
  let ε : ℝ := (y - S x₀) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨U, hU, _, _, L, hL, hlip⟩ :=
    exists_nhds_concave_lipschitz ha hab' hb hconc hbdd x₀
  let m : ℝ := (a' + b') / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  let δ : ℝ := ε / (L + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hLδ : L * δ ≤ ε := by
    dsimp [δ]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨F, hF_mem, hF_approx⟩ := exists_grid_right ham hδ
  obtain ⟨G, hG_mem, hG_approx⟩ := exists_grid_left hmb hδ
  classical
  let P : Finset ℝ := F ∪ G
  have hP_mem : ∀ p ∈ P, p ∈ Icc a b := fun p hp ↦
    (Finset.mem_union.1 hp).elim (fun h ↦ ⟨(hF_mem p h).1, (hF_mem p h).2.trans hmb⟩)
      (fun h ↦ ⟨ham.trans (hG_mem p h).1, (hG_mem p h).2⟩)
  have hbdd_x₀ := bddAbove_range_Icc_of_concaveOn_locallyBounded ha hab' hb hconc hbdd x₀
  have hP_nhds : (⋂ p ∈ (P : Set ℝ), {x : X | v p x < S x₀ + ε}) ∈ 𝓝 x₀ := by
    refine (Filter.biInter_mem P.finite_toSet).2 fun p hp ↦ ?_
    have hp' : p ∈ P := Finset.mem_coe.1 hp
    exact husc p (hP_mem p hp') x₀ (S x₀ + ε)
      (by linarith [le_ciSup hbdd_x₀ ⟨p, hP_mem p hp'⟩])
  have hne : Nonempty (Icc a b) := ⟨⟨a, le_rfl, (ha.trans hab'.le).trans hb⟩⟩
  filter_upwards [inter_mem hU hP_nhds] with x ⟨hxU, hxP⟩
  have hxP' : ∀ p ∈ P, v p x < S x₀ + ε := fun p hp ↦ mem_iInter₂.1 hxP p (Finset.mem_coe.2 hp)
  obtain ⟨_, hleft, hright⟩ := hlip x hxU
  refine (ciSup_le fun l ↦ ?_).trans_lt (by dsimp [ε]; linarith : S x₀ + 2 * ε < y)
  rcases le_total l.val m with hlm | hml
  · obtain ⟨q, hqF, hlq, hql_sub⟩ := hF_approx l.val ⟨l.property.1, hlm⟩
    linarith [hleft l.val q l.property.1 hlq (hF_mem q hqF).2,
      (mul_le_mul_of_nonneg_left hql_sub hL).trans hLδ, hxP' q (Finset.mem_union_left G hqF)]
  · obtain ⟨p, hpG, hpl, hlp_sub⟩ := hG_approx l.val ⟨hml, l.property.2⟩
    linarith [hright p l.val (hG_mem p hpG).1 hpl l.property.2,
      (mul_le_mul_of_nonneg_left hlp_sub hL).trans hLδ, hxP' p (Finset.mem_union_right F hpG)]

/-- Extended-real version of `upperSemicontinuous_iSup_Icc_of_concaveOn_locallyBounded`. -/
theorem upperSemicontinuous_ereal_iSup_Icc_of_concaveOn_locallyBounded {X : Type*}
    [TopologicalSpace X] {a b a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    {v : ℝ → X → ℝ} (husc : ∀ l ∈ Icc a b, UpperSemicontinuous (v l))
    (hconc : ∀ x : X, ConcaveOn ℝ (Icc a b) (fun l ↦ v l x))
    (hbdd : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ C : ℝ, ∀ l ∈ Icc a' b', ∀ x ∈ U, |v l x| ≤ C) :
    UpperSemicontinuous (fun x ↦ ⨆ l : Icc a b, (v l.val x : EReal)) := by
  have husc_real :=
    upperSemicontinuous_iSup_Icc_of_concaveOn_locallyBounded ha hab' hb husc hconc hbdd
  have hne : Nonempty (Icc a b) := ⟨⟨a, le_rfl, (ha.trans hab'.le).trans hb⟩⟩
  have heq : (fun x : X ↦ ⨆ l : Icc a b, (v l.val x : EReal)) =
      fun x : X ↦ ((⨆ l : Icc a b, v l.val x : ℝ) : EReal) := by
    ext x
    obtain ⟨M, hM⟩ := bddAbove_range_Icc_of_concaveOn_locallyBounded ha hab' hb hconc hbdd x
    refine le_antisymm ?_ (iSup_le fun l ↦ EReal.coe_le_coe_iff.2 (le_ciSup ⟨M, hM⟩ l)) |> Eq.symm
    have htop : (⨆ l : Icc a b, (v l.val x : EReal)) ≠ ⊤ :=
      ne_of_lt ((iSup_le fun l ↦ EReal.coe_le_coe_iff.2 (hM ⟨l, rfl⟩)).trans_lt
        (EReal.coe_lt_top M))
    have hbot : (⨆ l : Icc a b, (v l.val x : EReal)) ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe (v a x)).trans_le
        (le_iSup (fun l : Icc a b ↦ (v l.val x : EReal)) ⟨a, le_rfl, (ha.trans hab'.le).trans hb⟩))
    lift (⨆ l : Icc a b, (v l.val x : EReal)) to ℝ using ⟨htop, hbot⟩ with r hr
    refine EReal.coe_le_coe_iff.2 (ciSup_le fun l ↦ EReal.coe_le_coe_iff.1 ?_)
    rw [hr]; exact le_iSup (fun l : Icc a b ↦ (v l.val x : EReal)) l
  rw [heq]
  exact continuous_coe_real_ereal.comp_upperSemicontinuous husc_real EReal.coe_strictMono.monotone

/-! ### Part 4: `[Nontrivial]` witnesses and sharpness counterexamples -/

namespace Complex

/-- Explicit circular potential `u(z, τ) = max (log (‖τ‖ ^ 2)) 0` on `ℂ × ℂ`. -/
noncomputable def kiselmanMaxLogWitness : ℂ → ℂ → EReal :=
  fun _ τ ↦ ((max (Real.log (‖τ‖ ^ 2)) 0 : ℝ) : EReal)

/-- Explicit unfolding of `Complex.kiselmanMaxLogWitness`. -/
theorem kiselmanMaxLogWitness_def :
    kiselmanMaxLogWitness = fun _ τ ↦ ((max (Real.log (‖τ‖ ^ 2)) 0 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem kiselmanMaxLogWitness_apply (z τ : ℂ) :
    kiselmanMaxLogWitness z τ = ((max (Real.log (‖τ‖ ^ 2)) 0 : ℝ) : EReal) := rfl

private lemma kiselmanLegendre_kiselmanMaxLogWitness_eq_convexLegendre (l : ℝ) (z : ℂ) :
    kiselmanLegendre kiselmanMaxLogWitness l z =
      Real.convexLegendre (fun t : ℝ ↦ ((max t 0 : ℝ) : EReal)) l := by
  have hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ τ : ℂ,
      kiselmanMaxLogWitness z (ζ * τ) = kiselmanMaxLogWitness z τ := fun ζ hζ τ ↦ by
    simp only [kiselmanMaxLogWitness_apply, norm_mul, hζ, one_mul]
  rw [kiselmanLegendre_eq_convexLegendre hinv]
  congr 1; ext t; rw [kiselmanMaxLogWitness_apply, log_norm_sq_exp_div_two]

/-- For `l ∈ Set.Icc (0 : ℝ) 1`, Kiselman's partial Legendre transform of
`Complex.kiselmanMaxLogWitness` equals `0` on `ℂ`. -/
theorem kiselmanLegendre_kiselmanMaxLogWitness_of_mem_Icc {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (z : ℂ) : kiselmanLegendre kiselmanMaxLogWitness l z = 0 := by
  rw [kiselmanLegendre_kiselmanMaxLogWitness_eq_convexLegendre]
  refine le_antisymm
    ((iInf_le (fun t : ℝ ↦ ((max t 0 : ℝ) : EReal) - ((l * t : ℝ) : EReal)) 0).trans_eq (by simp))
    (le_iInf fun t ↦ ?_)
  rw [← EReal.coe_sub, EReal.coe_nonneg]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht]; nlinarith [hl.1]
  · rw [max_eq_left ht]; nlinarith [hl.2]

/-- Outside `Set.Icc (0 : ℝ) 1`, Kiselman's partial Legendre transform of
`Complex.kiselmanMaxLogWitness` equals `⊥` on `ℂ`. -/
theorem kiselmanLegendre_kiselmanMaxLogWitness_of_notMem_Icc {l : ℝ} (hl : l ∉ Icc (0 : ℝ) 1)
    (z : ℂ) : kiselmanLegendre kiselmanMaxLogWitness l z = ⊥ := by
  rw [kiselmanLegendre_kiselmanMaxLogWitness_eq_convexLegendre]
  rcases lt_or_ge l 0 with hl0 | hl0
  · refine Real.convexLegendre_eq_bot_of_lt (fun s t hst ↦ ?_) hl0
    simpa only [zero_mul, sub_nonneg] using max_le_max_right 0 hst
  · refine Real.convexLegendre_eq_bot_of_gt (fun s t hst ↦ ?_)
      (lt_of_not_ge fun hle ↦ hl ⟨hl0, hle⟩)
    rw [one_mul]
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_right (hst.trans ht)]; linarith
    · rw [max_eq_left ht]; linarith [le_max_left s 0]

/-- Complete piecewise evaluation of `Complex.kiselmanLegendre Complex.kiselmanMaxLogWitness`. -/
theorem kiselmanLegendre_kiselmanMaxLogWitness_eq_ite [DecidablePred (· ∈ Icc (0 : ℝ) 1)]
    (l : ℝ) (z : ℂ) :
    kiselmanLegendre kiselmanMaxLogWitness l z = if l ∈ Icc (0 : ℝ) 1 then 0 else ⊥ := by
  split_ifs with hl
  · exact kiselmanLegendre_kiselmanMaxLogWitness_of_mem_Icc hl z
  · exact kiselmanLegendre_kiselmanMaxLogWitness_of_notMem_Icc hl z

end Complex

/-- Sharpness counterexample `v(l, x)` for
`upperSemicontinuous_iSup_Icc_of_concaveOn_locallyBounded` on `l ∈ [0, 1]` and `x ∈ ℝ`: `0` at
`x = 0` and `1 - (l / x - 1) ^ 2` for `x ≠ 0`. -/
noncomputable def concaveEnvelopeSharpnessWitness (l x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 - (l / x - 1) ^ 2

/-- Explicit unfolding of `concaveEnvelopeSharpnessWitness`. -/
theorem concaveEnvelopeSharpnessWitness_def (l x : ℝ) :
    concaveEnvelopeSharpnessWitness l x = if x = 0 then 0 else 1 - (l / x - 1) ^ 2 := rfl

@[simp, grind =]
theorem concaveEnvelopeSharpnessWitness_zero_right (l : ℝ) :
    concaveEnvelopeSharpnessWitness l 0 = 0 := by simp [concaveEnvelopeSharpnessWitness_def]

@[simp, grind =]
theorem concaveEnvelopeSharpnessWitness_zero_left (x : ℝ) :
    concaveEnvelopeSharpnessWitness 0 x = 0 := by
  by_cases hx : x = 0 <;> simp [concaveEnvelopeSharpnessWitness_def, hx]

/-- For `x ≠ 0`, `concaveEnvelopeSharpnessWitness l x` equals `1 - (l / x - 1) ^ 2`. -/
theorem concaveEnvelopeSharpnessWitness_of_ne_zero (l : ℝ) {x : ℝ} (hx : x ≠ 0) :
    concaveEnvelopeSharpnessWitness l x = 1 - (l / x - 1) ^ 2 := by
  simp [concaveEnvelopeSharpnessWitness_def, hx]

/-- `concaveEnvelopeSharpnessWitness` is globally bounded above by `1` on `ℝ × ℝ`. -/
theorem concaveEnvelopeSharpnessWitness_le_one (l x : ℝ) :
    concaveEnvelopeSharpnessWitness l x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [concaveEnvelopeSharpnessWitness_of_ne_zero l hx]; nlinarith [sq_nonneg (l / x - 1)]

/-- For every `l ∈ Set.Icc (0 : ℝ) 1`, `concaveEnvelopeSharpnessWitness l` is upper
semicontinuous on `ℝ`. -/
theorem upperSemicontinuous_concaveEnvelopeSharpnessWitness {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    UpperSemicontinuous (concaveEnvelopeSharpnessWitness l) := by
  rcases hl.1.eq_or_lt with rfl | hl_pos
  · rw [show concaveEnvelopeSharpnessWitness 0 = fun _ ↦ (0 : ℝ) from
      funext concaveEnvelopeSharpnessWitness_zero_left]
    exact continuous_const.upperSemicontinuous
  · intro x₀ y hy
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      rw [concaveEnvelopeSharpnessWitness_zero_right] at hy
      let R : ℝ := max (2 - y) 2
      have hR_ge2 : 2 ≤ R := le_max_right _ _
      have hR_pos : 0 < R := by linarith
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hl_pos hR_pos)] with x hx
      by_cases hx0 : x = 0
      · simpa [hx0] using hy
      · rw [concaveEnvelopeSharpnessWitness_of_ne_zero l hx0]
        have habs_lt : |x| < l / R := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have hquot_gt : R < |l / x| := by
          rw [abs_div, abs_of_pos hl_pos, lt_div_iff₀ (abs_pos.2 hx0)]
          linarith [(lt_div_iff₀ hR_pos).1 habs_lt]
        have hsub_gt : R - 1 < |l / x - 1| := by
          linarith [show |l / x| - 1 ≤ |l / x - 1| by simpa using abs_sub_abs_le_abs_sub (l / x) 1]
        have hsq_gt : (R - 1) ^ 2 < (l / x - 1) ^ 2 :=
          sq_lt_sq.2 (by rwa [abs_of_pos (by linarith)])
        linarith [show 1 - y ≤ (R - 1) ^ 2 by nlinarith [le_max_left (2 - y) 2]]
    · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - (l / x - 1) ^ 2) x₀ :=
        continuousAt_const.sub (((continuousAt_const.div continuousAt_id hx₀).sub
          continuousAt_const).pow 2)
      have hev : concaveEnvelopeSharpnessWitness l =ᶠ[𝓝 x₀] fun x : ℝ ↦ 1 - (l / x - 1) ^ 2 := by
        filter_upwards [eventually_ne_nhds hx₀] with x hx
        exact concaveEnvelopeSharpnessWitness_of_ne_zero l hx
      rw [concaveEnvelopeSharpnessWitness_of_ne_zero l hx₀] at hy
      filter_upwards [hev, hcont.upperSemicontinuousAt y hy] with x hx_eq hx_lt
      rwa [hx_eq]

/-- For every `x : ℝ`, `l ↦ concaveEnvelopeSharpnessWitness l x` is concave on `Set.Icc 0 1`. -/
theorem concaveOn_concaveEnvelopeSharpnessWitness (x : ℝ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun l ↦ concaveEnvelopeSharpnessWitness l x) := by
  by_cases hx : x = 0
  · subst hx; simpa using concaveOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
  · refine ⟨convex_Icc (0 : ℝ) 1, fun l₁ _ l₂ _ a b ha hb hab ↦ ?_⟩
    simp only [concaveEnvelopeSharpnessWitness_of_ne_zero _ hx, smul_eq_mul]
    have hident :
        (1 - ((a * l₁ + b * l₂) / x - 1) ^ 2) -
          (a * (1 - (l₁ / x - 1) ^ 2) + b * (1 - (l₂ / x - 1) ^ 2)) =
          a * b * ((l₁ - l₂) / x) ^ 2 := by
      obtain rfl : b = 1 - a := by linarith
      ring
    linarith [show 0 ≤ a * b * ((l₁ - l₂) / x) ^ 2 by positivity]

/-- At `x = 0`, the supremum envelope of `concaveEnvelopeSharpnessWitness` over `Set.Icc 0 1`
equals `0`. -/
theorem iSup_Icc_concaveEnvelopeSharpnessWitness_zero :
    (⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val 0) = 0 := by
  have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  simp

/-- For every `x ∈ Set.Ioc (0 : ℝ) 1`, the supremum envelope of `concaveEnvelopeSharpnessWitness`
over `Set.Icc 0 1` equals `1`. -/
theorem iSup_Icc_concaveEnvelopeSharpnessWitness_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val x) = 1 := by
  have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hbdd : BddAbove (range fun l : Icc (0 : ℝ) 1 ↦ concaveEnvelopeSharpnessWitness l.val x) :=
    ⟨1, by rintro _ ⟨l, rfl⟩; exact concaveEnvelopeSharpnessWitness_le_one l.val x⟩
  refine le_antisymm (ciSup_le fun l ↦ concaveEnvelopeSharpnessWitness_le_one l.val x) ?_
  have hval : concaveEnvelopeSharpnessWitness x x = 1 := by
    rw [concaveEnvelopeSharpnessWitness_of_ne_zero x hx.1.ne', div_self hx.1.ne']; norm_num
  exact hval.symm.trans_le (le_ciSup hbdd ⟨x, hx.1.le, hx.2⟩)

/-- **Sharpness of local two-sided boundedness**: the compact-interval supremum envelope of
`concaveEnvelopeSharpnessWitness` fails to be upper semicontinuous at `0`. -/
theorem not_upperSemicontinuousAt_iSup_Icc_concaveEnvelopeSharpnessWitness :
    ¬ UpperSemicontinuousAt
      (fun x : ℝ ↦ ⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val x) 0 := by
  intro husc
  have h0 : (⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val 0) < 1 / 2 := by
    rw [iSup_Icc_concaveEnvelopeSharpnessWitness_zero]; norm_num
  have hev : ∀ᶠ x : ℝ in 𝓝 0,
      (⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val x) < 1 / 2 := husc (1 / 2) h0
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hlt⟩ := hev
  let x₁ : ℝ := min (δ / 2) 1
  have hx₁_pos : 0 < x₁ := lt_min (half_pos hδ) zero_lt_one
  have hdist : dist x₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hval : (⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val x₁) < 1 / 2 := hlt hdist
  rw [iSup_Icc_concaveEnvelopeSharpnessWitness_of_mem_Ioc ⟨hx₁_pos, min_le_right _ _⟩] at hval
  norm_num at hval

/-- Global negation of upper semicontinuity for the supremum envelope of
`concaveEnvelopeSharpnessWitness`. -/
theorem not_upperSemicontinuous_iSup_Icc_concaveEnvelopeSharpnessWitness :
    ¬ UpperSemicontinuous
      (fun x : ℝ ↦ ⨆ l : Icc (0 : ℝ) 1, concaveEnvelopeSharpnessWitness l.val x) :=
  fun h ↦ not_upperSemicontinuousAt_iSup_Icc_concaveEnvelopeSharpnessWitness
    (h.upperSemicontinuousAt 0)
