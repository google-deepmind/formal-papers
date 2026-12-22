/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.LumerGiles
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.Real.DiniDeriv

/-!
# Compatible Weak Pairings and Curve Norm Differentiation

Develops compatible weak pairings `ODE.IsCompatibleWeakPairing` on arbitrary real normed spaces
(Bullo, *Contraction Theory for Dynamical Systems*, Chapter 2), the canonical superior weak
pairing `ODE.superiorWeakPairing`, compatibility of Lumer--Giles semi-inner products and Hilbert
inner products, and the curve norm derivative formula relating `‖z(t)‖ * (d/dt) ‖z(t)‖` to
`wp (z'(t)) (z(t))`.

## Main declarations

* `ODE.IsCompatibleWeakPairing`, `ODE.isCompatibleWeakPairing_def`,
  `ODE.isCompatibleWeakPairing_iff`: predicate for a compatible weak pairing on a real normed
  space `E`, with dot-notation accessors `add_left`, `smul_nonneg`, `neg_neg`,
  `self_eq_norm_sq`, `abs_le_norm_mul_norm`, `le_norm_mul_norm`, `le_norm_mul_normTangentPos`,
  `norm_mul_normTangentNeg_le`, `sub_le_add_norm_mul_norm`, and `apply_le_logNorm_mul_norm_sq`.
* `ODE.superiorWeakPairing`, `ODE.superiorWeakPairing_def`, `ODE.superiorWeakPairing_apply`,
  `ODE.isCompatibleWeakPairing_superiorWeakPairing`: the canonical superior weak pairing
  `⟦u ; v⟧₊ = ‖v‖ * τ₊(v, u)`.
* `ODE.isCompatibleWeakPairing_of_isSemiInnerProduct`, `ODE.isCompatibleWeakPairing_inner`:
  compatibility of real Lumer--Giles semi-inner products and inner products.
* `ODE.norm_mul_upperRightDini_norm_le_superiorWeakPairing`,
  `ODE.norm_mul_deriv_norm_eq_weakPairing`: Dini and classical curve norm differentiation formulas.
* `ODE.not_isCompatibleWeakPairing_zero`: sharpness witness showing the zero pairing fails
  compatibility on any nontrivial normed space.

## References

* Emiliano Dall'Anese, *Local Safety Filters for Networked Systems via Two-Time-Scale Design*,
  arXiv:2603.03632 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped InnerProductSpace Topology

namespace ODE

section WeakPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **compatible weak pairing** `wp : E → E → ℝ` on a real normed space `E` satisfies:
subadditivity in its first argument, nonnegative homogeneity in both arguments and joint sign
invariance, diagonal norm compatibility `wp v v = ‖v‖ ^ 2`, Cauchy--Schwarz boundedness
`|wp u v| ≤ ‖u‖ * ‖v‖`, and enclosure between the lower and upper directional norm tangents
`‖v‖ * τ₋(v, u) ≤ wp u v ≤ ‖v‖ * τ₊(v, u)`. -/
def IsCompatibleWeakPairing (wp : E → E → ℝ) : Prop :=
  (∀ u₁ u₂ v : E, wp (u₁ + u₂) v ≤ wp u₁ v + wp u₂ v) ∧
  ((∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ u v : E, wp (a • u) (b • v) = a * b * wp u v) ∧
   (∀ u v : E, wp (-u) (-v) = wp u v)) ∧
  (∀ v : E, wp v v = ‖v‖ ^ 2) ∧
  (∀ u v : E, |wp u v| ≤ ‖u‖ * ‖v‖) ∧
  (∀ u v : E, ‖v‖ * NormedSpace.normTangentNeg v u ≤ wp u v ∧
    wp u v ≤ ‖v‖ * NormedSpace.normTangentPos v u)

/-- Definitional expansion of `ODE.IsCompatibleWeakPairing`. -/
theorem isCompatibleWeakPairing_def (wp : E → E → ℝ) :
    IsCompatibleWeakPairing wp =
      ((∀ u₁ u₂ v : E, wp (u₁ + u₂) v ≤ wp u₁ v + wp u₂ v) ∧
      ((∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ u v : E, wp (a • u) (b • v) = a * b * wp u v) ∧
       (∀ u v : E, wp (-u) (-v) = wp u v)) ∧
      (∀ v : E, wp v v = ‖v‖ ^ 2) ∧
      (∀ u v : E, |wp u v| ≤ ‖u‖ * ‖v‖) ∧
      (∀ u v : E, ‖v‖ * NormedSpace.normTangentNeg v u ≤ wp u v ∧
        wp u v ≤ ‖v‖ * NormedSpace.normTangentPos v u)) :=
  rfl

/-- Unfolding characterization of `ODE.IsCompatibleWeakPairing`. -/
@[simp, grind =]
theorem isCompatibleWeakPairing_iff {wp : E → E → ℝ} :
    IsCompatibleWeakPairing wp ↔
      (∀ u₁ u₂ v : E, wp (u₁ + u₂) v ≤ wp u₁ v + wp u₂ v) ∧
      ((∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ u v : E, wp (a • u) (b • v) = a * b * wp u v) ∧
       (∀ u v : E, wp (-u) (-v) = wp u v)) ∧
      (∀ v : E, wp v v = ‖v‖ ^ 2) ∧
      (∀ u v : E, |wp u v| ≤ ‖u‖ * ‖v‖) ∧
      (∀ u v : E, ‖v‖ * NormedSpace.normTangentNeg v u ≤ wp u v ∧
        wp u v ≤ ‖v‖ * NormedSpace.normTangentPos v u) :=
  Iff.rfl

namespace IsCompatibleWeakPairing

variable {wp : E → E → ℝ}

/-- Subadditivity of a compatible weak pairing in its first argument. -/
theorem add_left (h : IsCompatibleWeakPairing wp) (u₁ u₂ v : E) :
    wp (u₁ + u₂) v ≤ wp u₁ v + wp u₂ v := h.1 u₁ u₂ v

/-- Nonnegative homogeneity of a compatible weak pairing in both arguments. -/
theorem smul_nonneg (h : IsCompatibleWeakPairing wp) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v : E) : wp (a • u) (b • v) = a * b * wp u v := h.2.1.1 a b ha hb u v

/-- Joint sign invariance of a compatible weak pairing. -/
theorem neg_neg (h : IsCompatibleWeakPairing wp) (u v : E) :
    wp (-u) (-v) = wp u v := h.2.1.2 u v

/-- Diagonal norm identity `wp v v = ‖v‖ ^ 2`. -/
theorem self_eq_norm_sq (h : IsCompatibleWeakPairing wp) (v : E) :
    wp v v = ‖v‖ ^ 2 := h.2.2.1 v

/-- Absolute Cauchy--Schwarz inequality `|wp u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_le_norm_mul_norm (h : IsCompatibleWeakPairing wp) (u v : E) :
    |wp u v| ≤ ‖u‖ * ‖v‖ := h.2.2.2.1 u v

/-- Signed Cauchy--Schwarz inequality `wp u v ≤ ‖u‖ * ‖v‖`. -/
theorem le_norm_mul_norm (h : IsCompatibleWeakPairing wp) (u v : E) :
    wp u v ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans (h.abs_le_norm_mul_norm u v)

/-- Upper directional-tangent bound `wp u v ≤ ‖v‖ * τ₊(v, u)`. -/
theorem le_norm_mul_normTangentPos (h : IsCompatibleWeakPairing wp) (u v : E) :
    wp u v ≤ ‖v‖ * NormedSpace.normTangentPos v u := (h.2.2.2.2 u v).2

/-- Lower directional-tangent bound `‖v‖ * τ₋(v, u) ≤ wp u v`. -/
theorem norm_mul_normTangentNeg_le (h : IsCompatibleWeakPairing wp) (u v : E) :
    ‖v‖ * NormedSpace.normTangentNeg v u ≤ wp u v := (h.2.2.2.2 u v).1

/-- Triangle-type subtraction bound `wp (u - v) w ≤ wp u w + ‖v‖ * ‖w‖`. -/
theorem sub_le_add_norm_mul_norm (h : IsCompatibleWeakPairing wp) (u v w : E) :
    wp (u - v) w ≤ wp u w + ‖v‖ * ‖w‖ := by
  rw [sub_eq_add_neg]
  refine (h.add_left u (-v) w).trans ?_
  gcongr
  simpa only [norm_neg] using h.le_norm_mul_norm (-v) w

/-- Linear contraction bound `wp (T v) v ≤ T.logNorm * ‖v‖ ^ 2` for any bounded operator `T`. -/
theorem apply_le_logNorm_mul_norm_sq (h : IsCompatibleWeakPairing wp)
    (T : E →L[ℝ] E) (v : E) : wp (T v) v ≤ T.logNorm * ‖v‖ ^ 2 := by
  calc wp (T v) v
    _ ≤ ‖v‖ * NormedSpace.normTangentPos v (T v) := h.le_norm_mul_normTangentPos (T v) v
    _ ≤ ‖v‖ * (T.logNorm * ‖v‖) :=
        mul_le_mul_of_nonneg_left (T.normTangentPos_apply_le_logNorm_mul_norm v) (norm_nonneg v)
    _ = T.logNorm * ‖v‖ ^ 2 := by ring

end IsCompatibleWeakPairing

/-- The canonical **superior compatible weak pairing** `⟦u ; v⟧₊ := ‖v‖ * τ₊(v, u)` on any real
normed space `E`. -/
noncomputable def superiorWeakPairing (u v : E) : ℝ :=
  ‖v‖ * NormedSpace.normTangentPos v u

/-- Definitional expansion of `ODE.superiorWeakPairing`. -/
theorem superiorWeakPairing_def (u v : E) :
    superiorWeakPairing u v = ‖v‖ * NormedSpace.normTangentPos v u := rfl

/-- Evaluation formula for `ODE.superiorWeakPairing`. -/
@[simp, grind =]
theorem superiorWeakPairing_apply (u v : E) :
    superiorWeakPairing u v = ‖v‖ * NormedSpace.normTangentPos v u := rfl

private lemma normTangentPos_neg_neg (v u : E) :
    NormedSpace.normTangentPos (-v) (-u) = NormedSpace.normTangentPos v u := by
  simp only [NormedSpace.normTangentPos_def, norm_neg]
  congr 1
  ext r
  simp only [mem_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [smul_neg, ← neg_add, norm_neg]

private lemma normTangentPos_self_eq (v : E) :
    NormedSpace.normTangentPos v v = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [NormedSpace.normTangentPos_zero_right]
  · have hev : (fun t : ℝ ↦ (‖v + t • v‖ - ‖v‖) / t) =ᶠ[𝓝[>] 0] fun _ ↦ ‖v‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 : v + t • v = (1 + t) • v := by rw [add_smul, one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [ht.ne']
      ring
    exact tendsto_nhds_unique (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero v v)
      ((tendsto_const_nhds (x := ‖v‖)).congr' hev.symm)

/-- `ODE.superiorWeakPairing` is a compatible weak pairing on every real normed space `E`. -/
theorem isCompatibleWeakPairing_superiorWeakPairing :
    IsCompatibleWeakPairing (superiorWeakPairing : E → E → ℝ) := by
  refine ⟨fun u₁ u₂ v ↦ ?_, ⟨fun a b ha hb u v ↦ ?_, fun u v ↦ ?_⟩, fun v ↦ ?_,
    fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simpa only [superiorWeakPairing_apply, mul_add] using
      mul_le_mul_of_nonneg_left (NormedSpace.normTangentPos_add_le v u₁ u₂) (norm_nonneg v)
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · simp only [superiorWeakPairing_apply, norm_smul, Real.norm_of_nonneg hb]
      rw [NormedSpace.normTangentPos_smul_left_of_pos v (a • u) hb_pos,
        NormedSpace.normTangentPos_smul_right_of_nonneg v u ha]
      ring
  · simp only [superiorWeakPairing_apply, norm_neg, normTangentPos_neg_neg]
  · simp only [superiorWeakPairing_apply, normTangentPos_self_eq, sq]
  · simp only [superiorWeakPairing_apply, abs_mul, abs_norm]
    rw [mul_comm ‖u‖ ‖v‖]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, NormedSpace.normTangentPos_le_norm v u⟩)
      (norm_nonneg v)
    exact (NormedSpace.neg_norm_le_normTangentNeg v u).trans
      (NormedSpace.normTangentNeg_le_normTangentPos v u)
  · simp only [superiorWeakPairing_apply]
    exact ⟨mul_le_mul_of_nonneg_left (NormedSpace.normTangentNeg_le_normTangentPos v u)
      (norm_nonneg v), le_rfl⟩

/-- Every real Lumer--Giles semi-inner product (`NormedSpace.IsSemiInnerProduct ℝ`) is a
compatible weak pairing. -/
theorem isCompatibleWeakPairing_of_isSemiInnerProduct {s : E → E → ℝ}
    (hs : NormedSpace.IsSemiInnerProduct ℝ s) : IsCompatibleWeakPairing s := by
  have hup : ∀ u v : E, s u v ≤ ‖v‖ * NormedSpace.normTangentPos v u := by
    intro u v
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hs.zero_right]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [NormedSpace.normTangentPos_def, mul_comm, ← div_le_iff₀ hv_pos]
      refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
      rintro _ ⟨t, ht : 0 < t, rfl⟩
      have h1 : ‖v‖ ^ 2 + t * s u v = s (v + t • u) v := by
        rw [hs.add_left, hs.smul_left, hs.apply_self]
        simp
      have h2 : s (v + t • u) v ≤ ‖v + t • u‖ * ‖v‖ := hs.re_le_norm_mul_norm _ _
      rw [le_div_iff₀ ht, div_mul_eq_mul_div, div_le_iff₀ hv_pos]
      nlinarith
  refine ⟨fun u₁ u₂ v ↦ (hs.add_left u₁ u₂ v).le, ⟨fun a b _ _ u v ↦ ?_, fun u v ↦ ?_⟩,
    fun v ↦ hs.re_apply_self v, fun u v ↦ hs.abs_re_le_norm_mul_norm u v, fun u v ↦ ⟨?_, hup u v⟩⟩
  · rw [hs.smul_real_left, hs.smul_real_right]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  · rw [hs.neg_left, hs.neg_right, neg_neg]
  · have hneg := hup (-u) v
    rw [hs.neg_left] at hneg
    rw [NormedSpace.normTangentNeg_eq_neg_normTangentPos_neg]
    linarith

/-- On any real inner product space, the inner product `(u, v) ↦ ⟪u, v⟫_ℝ` is a compatible weak
pairing. -/
theorem isCompatibleWeakPairing_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsCompatibleWeakPairing (fun u v : H ↦ ⟪u, v⟫_ℝ) := by
  have heq : (fun u v : H ↦ ⟪v, u⟫_ℝ) = (fun u v : H ↦ ⟪u, v⟫_ℝ) := by
    ext u v
    exact real_inner_comm u v
  exact heq ▸ isCompatibleWeakPairing_of_isSemiInnerProduct
    (NormedSpace.isSemiInnerProduct_inner (𝕜 := ℝ) (E := H))

private lemma upperRightDini_eq_coe_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Ici t) t) :
    Real.upperRightDini f t = (d : EReal) := by
  have hIoi : HasDerivWithinAt f d (Ioi t) t := hf.mono Ioi_subset_Ici_self
  have htend : Tendsto (fun s : ℝ ↦ ((slope f t s : ℝ) : EReal)) (𝓝[>] t) (𝓝 (d : EReal)) :=
    EReal.tendsto_coe.mpr ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hIoi)
  exact htend.limsup_eq

/-- Along any curve `z : ℝ → E` right-differentiable at `t` with derivative `v`,
`‖z t‖ * D⁺ ‖z ·‖(t) ≤ superiorWeakPairing v (z t)`. -/
theorem norm_mul_upperRightDini_norm_le_superiorWeakPairing {z : ℝ → E} {v : E} {t : ℝ}
    (hz : HasDerivWithinAt z v (Ici t) t) :
    (‖z t‖ : EReal) * Real.upperRightDini (fun s ↦ ‖z s‖) t ≤
      (superiorWeakPairing v (z t) : EReal) := by
  rw [upperRightDini_eq_coe_of_hasDerivWithinAt_Ici (ODE.hasDerivWithinAt_norm_Ici hz),
    ← EReal.coe_mul, superiorWeakPairing_apply]

/-- At any time `t` where both `z : ℝ → E` and `s ↦ ‖z s‖` are differentiable, every compatible
weak pairing `wp` satisfies `‖z t‖ * deriv (fun s ↦ ‖z s‖) t = wp v (z t)`. -/
theorem norm_mul_deriv_norm_eq_weakPairing {wp : E → E → ℝ} (hwp : IsCompatibleWeakPairing wp)
    {z : ℝ → E} {v : E} {t : ℝ} (hz : HasDerivAt z v t)
    (hn : DifferentiableAt ℝ (fun s ↦ ‖z s‖) t) :
    ‖z t‖ * deriv (fun s ↦ ‖z s‖) t = wp v (z t) := by
  have hrem : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (z (t + h) - z t) - v‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa using (hasDerivAt_iff_tendsto_slope_zero.mp hz).sub (tendsto_const_nhds (x := v)))
  have hslope_n : Tendsto (fun h : ℝ ↦ (‖z (t + h)‖ - ‖z t‖) / h) (𝓝[≠] 0)
      (𝓝 (deriv (fun s ↦ ‖z s‖) t)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hn.hasDerivAt
  have hdiff_ne : Tendsto (fun h : ℝ ↦
      (‖z (t + h)‖ - ‖z t‖) / h - (‖z t + h • v‖ - ‖z t‖) / h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) ↦ by
          have hsm : h • (h⁻¹ • (z (t + h) - z t) - v) = z (t + h) - (z t + h • v) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hh, one_smul]; abel
          rw [show (‖z (t + h)‖ - ‖z t‖) / h - (‖z t + h • v‖ - ‖z t‖) / h =
            (‖z (t + h)‖ - ‖z t + h • v‖) / h by ring, Real.norm_eq_abs, abs_div,
            div_le_iff₀ (abs_pos.mpr hh)]
          calc |‖z (t + h)‖ - ‖z t + h • v‖|
            _ ≤ ‖z (t + h) - (z t + h • v)‖ := abs_norm_sub_norm_le _ _
            _ = ‖h • (h⁻¹ • (z (t + h) - z t) - v)‖ := by rw [← hsm]
            _ = ‖h⁻¹ • (z (t + h) - z t) - v‖ * |h| := by
                rw [norm_smul, Real.norm_eq_abs, mul_comm]) hrem
  have hlim := fun {s : Set ℝ} (hs : s ⊆ {0}ᶜ) ↦ hdiff_ne.mono_left (nhdsWithin_mono 0 hs)
  have hgt := (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (z t) v).add (hlim fun _ ↦ ne_of_gt)
  have hlt := (NormedSpace.tendsto_norm_sub_div_nhdsLT_zero (z t) v).add (hlim fun _ ↦ ne_of_lt)
  simp only [add_zero] at hgt hlt
  have hneg : NormedSpace.normTangentNeg (z t) v = deriv (fun s ↦ ‖z s‖) t :=
    (tendsto_nhds_unique (hslope_n.mono_left (nhdsWithin_mono 0 fun _ ↦ ne_of_lt))
      (hlt.congr fun _ ↦ by ring)).symm
  have hpos : NormedSpace.normTangentPos (z t) v = deriv (fun s ↦ ‖z s‖) t :=
    (tendsto_nhds_unique (hslope_n.mono_left (nhdsWithin_mono 0 fun _ ↦ ne_of_gt))
      (hgt.congr fun _ ↦ by ring)).symm
  have h1 := hwp.norm_mul_normTangentNeg_le v (z t)
  have h2 := hwp.le_norm_mul_normTangentPos v (z t)
  rw [hneg] at h1
  rw [hpos] at h2
  exact le_antisymm h1 h2

/-- Sharpness witness: the identically zero pairing is not a compatible weak pairing on any
nontrivial real normed space. -/
theorem not_isCompatibleWeakPairing_zero [Nontrivial E] :
    ¬ IsCompatibleWeakPairing (fun _ _ : E ↦ (0 : ℝ)) := by
  intro hwp
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hself := hwp.self_eq_norm_sq v
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  linarith

end WeakPairing

end ODE
