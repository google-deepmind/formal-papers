module

public import PaperLib.Analysis.Gabor.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import PaperLib.Analysis.Gabor.RonShen

/-!
# Gabor Analysis: Non-Lattice Systems, Symmetries, and Uniform Local Finiteness

Non-lattice Gabor systems $\mathcal{G}(g, \Lambda \times \Gamma)$ indexed by arbitrary subsets
$\Lambda, \Gamma \subseteq \mathbb{R}$, specialization to lattice Gabor frames and canonical
symmetries (nonzero scalar multiplication, dilation normalization, spatial reflection, and Fourier
duality), finite-union Bessel families, uniform local finiteness forced by upper Bessel bounds at
unit modulation step $\Gamma = \mathbb{Z}$, and concrete continuous/discontinuous witnesses.

## Main declarations

- General Gabor systems, symmetries & finite-union Bessel (`Gabor`): `generalGaborSystemLp`,
  `IsGeneralGaborFrameLp`, `IsGeneralGaborFrame`, `isGeneralGaborFrame_scaledIntSet_iff`,
  `isGeneralGaborFrame_int_int_iff`, `isGeneralGaborFrame_range_int_iff`,
  `isGeneralGaborFrame_const_mul_iff`, `isGeneralGaborFrame_comp_mul_iff`,
  `isGeneralGaborFrame_comp_neg_iff`, `isGeneralGaborFrame_comp_neg_int_iff`,
  `isGeneralGaborFrame_comp_div_iff`, `isGeneralGaborFrame_fourier_iff`,
  `isGeneralBesselFamily_union_finset_int`, `isGeneralGaborFrame_of_finite_union_bessel`.
- Uniform local finiteness (`Gabor`): `IsUniformlyLocallyFinite`,
  `IsUniformlyLocallyFinite.exists_embedding_int_prod_fin`,
  `isUniformlyLocallyFinite_of_isBesselFamily`, `IsGeneralGaborFrame.isUniformlyLocallyFinite`.
- Active positive & negative witnesses (`Gabor`): `isGeneralGaborFrame_indicator_Ico_int`,
  `shiftedTentWindow`, `continuous_shiftedTentWindow`, `memWienerShiftSpace_shiftedTentWindow`,
  `isGaborFrame_shiftedTentWindow_quarter_one`,
  `isGeneralGaborFrame_shiftedTentWindow_quarter_int`,
  `not_isGeneralGaborFrame_zero`, `not_isGeneralGaborFrame_indicator_Ico_two_one`,
  `not_isUniformlyLocallyFinite_range_inv`, `not_isGeneralGaborFrame_range_inv`.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Exponential and Wiener shift helpers -/

private lemma norm_exp_mod_gf (b x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ) =
    ((2 * Real.pi * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memWienerShiftSpace_translate_sub {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (s : ℝ) :
    MemWienerShiftSpace (fun x ↦ g (x - s)) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  refine memWienerShiftSpace_iff.mpr ⟨hmeas.comp_quasiMeasurePreserving
    (measurePreserving_sub_right volume s).quasiMeasurePreserving,
    fun k ↦ w (k - ⌊s⌋ - 1) + w (k - ⌊s⌋), fun k ↦ add_nonneg (hw0 _) (hw0 _),
    (((Equiv.subRight (⌊s⌋ + 1)).summable_iff.mpr hwsum).congr fun k ↦
      congrArg w (by simp only [Equiv.subRight_apply]; ring)).add
      ((Equiv.subRight ⌊s⌋).summable_iff.mpr hwsum), fun k x hx ↦ ?_⟩
  dsimp only; let n : ℤ := ⌊x + (k : ℝ) - s⌋
  have hgn : ‖g (x + (k : ℝ) - s)‖ ≤ w n := by
    simpa only [show (x + (k : ℝ) - s - (n : ℝ)) + (n : ℝ) = x + (k : ℝ) - s by ring] using
      hbound n (x + (k : ℝ) - s - n)
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hlo : k - ⌊s⌋ - 2 < n := by
    exact_mod_cast (show ((k - ⌊s⌋ - 2 : ℤ) : ℝ) < (n : ℝ) by
      push_cast; linarith [hx.1, Int.lt_floor_add_one s, Int.lt_floor_add_one (x + (k : ℝ) - s)])
  have hhi : n < k - ⌊s⌋ + 1 := by
    exact_mod_cast (show (n : ℝ) < ((k - ⌊s⌋ + 1 : ℤ) : ℝ) by
      push_cast; linarith [hx.2, Int.floor_le s, Int.floor_le (x + (k : ℝ) - s)])
  rcases (show n = k - ⌊s⌋ - 1 ∨ n = k - ⌊s⌋ by omega) with h | h <;> rw [h] at hgn
  · exact hgn.trans (le_add_of_nonneg_right (hw0 _))
  · exact hgn.trans (le_add_of_nonneg_left (hw0 _))

/-! ### 1. General Gabor systems, frames, lattice specialization, and symmetries -/

/-- The general Gabor system `{ M_γ T_lam g : (lam, γ) ∈ Λ × Γ }` in `L²(ℝ, ℂ)`. -/
def generalGaborSystemLp (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ Γ : Set ℝ) :
    ↥Λ × ↥Γ → Lp ℂ 2 (volume : Measure ℝ) :=
  fun p ↦ timeFreqShiftLp p.1.val p.2.val g

/-- Definitional equation for `Gabor.generalGaborSystemLp`. -/
theorem generalGaborSystemLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ Γ : Set ℝ) :
    generalGaborSystemLp g Λ Γ = fun p ↦ timeFreqShiftLp p.1.val p.2.val g := by rfl

/-- Evaluation formula for `Gabor.generalGaborSystemLp`. -/
@[simp, grind =]
theorem generalGaborSystemLp_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ Γ : Set ℝ)
    (p : ↥Λ × ↥Γ) :
    generalGaborSystemLp g Λ Γ p = timeFreqShiftLp p.1.val p.2.val g := by rfl

/-- Predicate that `generalGaborSystemLp g Λ Γ` forms a Hilbert frame of `L²(ℝ, ℂ)`. -/
def IsGeneralGaborFrameLp (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ Γ : Set ℝ) : Prop :=
  ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (generalGaborSystemLp g Λ Γ) A B

/-- Definitional equation for `Gabor.IsGeneralGaborFrameLp`. -/
theorem isGeneralGaborFrameLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrameLp g Λ Γ =
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (generalGaborSystemLp g Λ Γ) A B) := by rfl

/-- Characterization of `Gabor.IsGeneralGaborFrameLp`. -/
@[simp, grind =]
theorem isGeneralGaborFrameLp_iff {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ Γ : Set ℝ} :
    IsGeneralGaborFrameLp g Λ Γ ↔
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (generalGaborSystemLp g Λ Γ) A B := by rfl

private def unitIntervalIndicatorLp : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

/-- The zero `L²` function never generates a general Gabor frame. -/
theorem IsGeneralGaborFrameLp.ne_zero {g : Lp ℂ 2 (volume : Measure ℝ)} {Λ Γ : Set ℝ}
    (hf : IsGeneralGaborFrameLp g Λ Γ) : g ≠ 0 := by
  rintro rfl; obtain ⟨_, _, hframe⟩ := hf
  have hf0 : unitIntervalIndicatorLp = 0 :=
    hframe.eq_zero_of_forall_inner_eq_zero fun p ↦ by simp [generalGaborSystemLp_apply]
  have h1 : ‖unitIntervalIndicatorLp‖ = 1 := by
    rw [unitIntervalIndicatorLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ico]
  rw [hf0, norm_zero] at h1; exact zero_ne_one h1

/-- Predicate that `g : ℝ → ℂ` lies in `L²(ℝ, ℂ)` and generates a general Gabor frame over
`Λ × Γ`. -/
def IsGeneralGaborFrame (g : ℝ → ℂ) (Λ Γ : Set ℝ) : Prop :=
  ∃ hg : MemLp g 2 volume, IsGeneralGaborFrameLp (hg.toLp g) Λ Γ

/-- Definitional equation for `Gabor.IsGeneralGaborFrame`. -/
theorem isGeneralGaborFrame_def (g : ℝ → ℂ) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrame g Λ Γ =
      (∃ hg : MemLp g 2 volume, IsGeneralGaborFrameLp (hg.toLp g) Λ Γ) := by rfl

/-- Characterization of `Gabor.IsGeneralGaborFrame`. -/
@[simp, grind =]
theorem isGeneralGaborFrame_iff {g : ℝ → ℂ} {Λ Γ : Set ℝ} :
    IsGeneralGaborFrame g Λ Γ ↔
      ∃ hg : MemLp g 2 volume, IsGeneralGaborFrameLp (hg.toLp g) Λ Γ := by rfl

/-- Every general Gabor frame window lies in `L²(ℝ, ℂ)`. -/
theorem IsGeneralGaborFrame.memLp_two {g : ℝ → ℂ} {Λ Γ : Set ℝ}
    (hf : IsGeneralGaborFrame g Λ Γ) : MemLp g 2 volume := hf.1

/-- The zero function on `ℝ` never generates a general Gabor frame. -/
theorem IsGeneralGaborFrame.ne_zero {g : ℝ → ℂ} {Λ Γ : Set ℝ}
    (hf : IsGeneralGaborFrame g Λ Γ) : g ≠ 0 := by
  rintro rfl; obtain ⟨_, hframe⟩ := hf; exact hframe.ne_zero (by simp)

/-- Almost-everywhere equal windows have identical general Gabor frame properties. -/
theorem isGeneralGaborFrame_congr_ae {g₁ g₂ : ℝ → ℂ} (h : g₁ =ᵐ[volume] g₂) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrame g₁ Λ Γ ↔ IsGeneralGaborFrame g₂ Λ Γ :=
  ⟨fun ⟨hg₁, hf⟩ ↦ ⟨hg₁.ae_eq h, by rwa [← MemLp.toLp_congr hg₁ (hg₁.ae_eq h) h]⟩,
    fun ⟨hg₂, hf⟩ ↦ ⟨hg₂.ae_eq h.symm, by rwa [MemLp.toLp_congr (hg₂.ae_eq h.symm) hg₂ h]⟩⟩

private def scaledIntEquiv {c : ℝ} (hc : c ≠ 0) :
    ℤ ≃ ↥(Set.range fun k : ℤ ↦ c * (k : ℝ)) where
  toFun k := ⟨c * (k : ℝ), k, rfl⟩
  invFun y := Classical.choose y.property
  left_inv k := Int.cast_injective (mul_left_cancel₀ hc
    (Classical.choose_spec (⟨k, rfl⟩ : c * (k : ℝ) ∈ Set.range fun j : ℤ ↦ c * (j : ℝ))))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

/-- Specialization of general `L²` Gabor frames to scaled rectangular lattices `αℤ × βℤ`. -/
theorem isGeneralGaborFrameLp_scaledIntSet_iff {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsGeneralGaborFrameLp g (Set.range fun k : ℤ ↦ α * (k : ℝ))
        (Set.range fun m : ℤ ↦ β * (m : ℝ)) ↔ IsGaborFrameLp g α β := by
  let σ : ℤ × ℤ ≃
      ↥(Set.range fun k : ℤ ↦ α * (k : ℝ)) × ↥(Set.range fun m : ℤ ↦ β * (m : ℝ)) :=
    Equiv.prodCongr (scaledIntEquiv hα) (scaledIntEquiv hβ)
  have hcomp : gaborSystemLp g α β =
      generalGaborSystemLp g (Set.range fun k : ℤ ↦ α * (k : ℝ))
        (Set.range fun m : ℤ ↦ β * (m : ℝ)) ∘ σ := funext fun ⟨k, m⟩ ↦ by
    simp [σ, scaledIntEquiv, gaborSystemLp_apply, generalGaborSystemLp_apply, timeFreqShiftLp_apply]
  rw [isGeneralGaborFrameLp_iff, isGaborFrameLp_iff, hcomp]
  exact exists₂_congr fun _ _ ↦ (InnerProductSpace.isHilbertFrame_comp_equiv_iff σ).symm

/-- Specialization of general Gabor frames to scaled rectangular lattices `αℤ × βℤ`. -/
theorem isGeneralGaborFrame_scaledIntSet_iff {g : ℝ → ℂ} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsGeneralGaborFrame g (Set.range fun k : ℤ ↦ α * (k : ℝ))
        (Set.range fun m : ℤ ↦ β * (m : ℝ)) ↔ IsGaborFrame g α β := by
  rw [isGeneralGaborFrame_iff, isGaborFrame_iff]
  exact exists_congr fun hg ↦ isGeneralGaborFrameLp_scaledIntSet_iff (g := hg.toLp g) hα hβ

/-- Specialization of general Gabor frames to the unit integer lattice `ℤ × ℤ`. -/
theorem isGeneralGaborFrame_int_int_iff (g : ℝ → ℂ) :
    IsGeneralGaborFrame g (Set.range ((↑) : ℤ → ℝ)) (Set.range ((↑) : ℤ → ℝ)) ↔
      IsGaborFrame g 1 1 := by
  simpa only [one_mul] using isGeneralGaborFrame_scaledIntSet_iff (g := g) one_ne_zero one_ne_zero

/-- Specialization of general Gabor frames to the semi-regular lattice `αℤ × ℤ`. -/
theorem isGeneralGaborFrame_range_int_iff {g : ℝ → ℂ} {α : ℝ} (hα : α ≠ 0) :
    IsGeneralGaborFrame g (Set.range fun k : ℤ ↦ α * (k : ℝ)) (Set.range ((↑) : ℤ → ℝ)) ↔
      IsGaborFrame g α 1 := by
  simpa only [one_mul] using isGeneralGaborFrame_scaledIntSet_iff (g := g) hα one_ne_zero

private lemma isHilbertFrame_unit_smul_iff_gf {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪u i • v i, x⟫_ℂ‖ ^ 2 = ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

private lemma isHilbertFrame_const_smul_iff_gf {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {c : ℂ} (hc : c ≠ 0) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ c • v i) (‖c‖ ^ 2 * A) (‖c‖ ^ 2 * B) ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  have hc2 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪c • v i, x⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow],
    summable_mul_left_iff hc2.ne', tsum_mul_left, mul_assoc,
    mul_pos_iff_of_pos_left hc2, mul_le_mul_iff_right₀ hc2]

/-- Scaling an `L²` window by a nonzero complex constant preserves `IsGeneralGaborFrameLp`. -/
theorem isGeneralGaborFrameLp_smul_iff {c : ℂ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ))
    (Λ Γ : Set ℝ) : IsGeneralGaborFrameLp (c • g) Λ Γ ↔ IsGeneralGaborFrameLp g Λ Γ := by
  have hc2 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  rw [isGeneralGaborFrameLp_iff, isGeneralGaborFrameLp_iff,
    show generalGaborSystemLp (c • g) Λ Γ = fun p ↦ c • generalGaborSystemLp g Λ Γ p from
      funext fun p ↦ by simp only [generalGaborSystemLp_apply, map_smul]]
  exact ⟨fun ⟨A, B, h⟩ ↦ ⟨A / ‖c‖ ^ 2, B / ‖c‖ ^ 2,
      (isHilbertFrame_const_smul_iff_gf hc).mp (by simpa only [mul_div_cancel₀ _ hc2.ne'] using h)⟩,
    fun ⟨A, B, h⟩ ↦ ⟨‖c‖ ^ 2 * A, ‖c‖ ^ 2 * B, (isHilbertFrame_const_smul_iff_gf hc).mpr h⟩⟩

/-- Scaling a window `g : ℝ → ℂ` by a nonzero complex constant preserves general Gabor frames. -/
theorem isGeneralGaborFrame_const_mul_iff {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrame (fun x ↦ c * g x) Λ Γ ↔ IsGeneralGaborFrame g Λ Γ := by
  have htoLp : ∀ (hg : MemLp g 2 volume) (hcg : MemLp (fun x ↦ c * g x) 2 volume),
      hcg.toLp (fun x ↦ c * g x) = c • hg.toLp g := fun hg hcg ↦ Lp.ext (by
    filter_upwards [hcg.coeFn_toLp, Lp.coeFn_smul c (hg.toLp g), hg.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2; rw [h1, h2, h3])
  refine ⟨fun ⟨hcg, hf⟩ ↦ ?_, fun ⟨hg, hf⟩ ↦ ⟨hg.const_smul c, by
    rwa [htoLp hg (hg.const_smul c), isGeneralGaborFrameLp_smul_iff hc]⟩⟩
  have hg : MemLp g 2 volume :=
    (hcg.const_smul c⁻¹).ae_eq (.of_forall fun x ↦ by simp [inv_mul_cancel_left₀ hc])
  exact ⟨hg, by rwa [htoLp hg hcg, isGeneralGaborFrameLp_smul_iff hc] at hf⟩

private def mulImageEquiv (c : ℝ) (hc : c ≠ 0) (Λ : Set ℝ) :
    ↥Λ ≃ ↥((fun x : ℝ ↦ c * x) '' Λ) where
  toFun x := ⟨c * x.val, x.val, x.property, rfl⟩
  invFun y := ⟨c⁻¹ * y.val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    simpa [← hxy, inv_mul_cancel_left₀ hc]⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ hc x.val)
  right_inv y := Subtype.ext (mul_inv_cancel_left₀ hc y.val)

private def divImageEquiv (c : ℝ) (hc : c ≠ 0) (Γ : Set ℝ) :
    ↥Γ ≃ ↥((fun y : ℝ ↦ y / c) '' Γ) where
  toFun y := ⟨y.val / c, y.val, y.property, rfl⟩
  invFun z := ⟨c * z.val, by obtain ⟨y, hy, hyz⟩ := z.property; simpa [← hyz, mul_div_cancel₀ _ hc]⟩
  left_inv y := Subtype.ext (mul_div_cancel₀ y.val hc)
  right_inv z := Subtype.ext (mul_div_cancel_left₀ z.val hc)

/-- Unitary dilation invariance for general Gabor `L²` frames:
`IsGeneralGaborFrameLp (D_c g) Λ Γ ↔ IsGeneralGaborFrameLp g ((c * ·) '' Λ) ((· / c) '' Γ)`. -/
theorem isGeneralGaborFrameLp_dilate_iff {c : ℝ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ))
    (Λ Γ : Set ℝ) :
    IsGeneralGaborFrameLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) Λ Γ ↔
      IsGeneralGaborFrameLp g ((fun x ↦ c * x) '' Λ) ((fun y ↦ y / c) '' Γ) := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  let σ : ↥Λ × ↥Γ ≃ ↥((fun x ↦ c * x) '' Λ) × ↥((fun y ↦ y / c) '' Γ) :=
    Equiv.prodCongr (mulImageEquiv c hc Λ) (divImageEquiv c hc Γ)
  have hmap : generalGaborSystemLp (D g) Λ Γ =
      fun p ↦ D ((generalGaborSystemLp g ((fun x ↦ c * x) '' Λ) ((fun y ↦ y / c) '' Γ) ∘ σ) p) :=
    funext fun ⟨lam, γ⟩ ↦ by
      simp only [Function.comp_apply, generalGaborSystemLp_apply, σ, Equiv.prodCongr_apply,
        Prod.map_apply, mulImageEquiv, divImageEquiv, Equiv.coe_fn_mk, D,
        dilateLinearIsometryEquiv_timeFreqShiftLp hc]
      rw [mul_div_cancel_left₀ lam.val hc, mul_div_cancel₀ γ.val hc]
  rw [isGeneralGaborFrameLp_iff, isGeneralGaborFrameLp_iff, hmap]
  refine exists₂_congr fun _ _ ↦ ?_
  rw [InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff D,
    InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Dilation invariance for general Gabor frames:
`IsGeneralGaborFrame (fun x ↦ g (c * x)) Λ Γ ↔
  IsGeneralGaborFrame g ((c * ·) '' Λ) ((· / c) '' Γ)`. -/
theorem isGeneralGaborFrame_comp_mul_iff {c : ℝ} (hc : c ≠ 0) (g : ℝ → ℂ) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrame (fun x ↦ g (c * x)) Λ Γ ↔
      IsGeneralGaborFrame g ((fun x ↦ c * x) '' Λ) ((fun y ↦ y / c) '' Γ) := by
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  let s : ℂ := ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [← isGeneralGaborFrame_const_mul_iff hs]
  have htoLp : ∀ (hg : MemLp g 2 volume) (hgc : MemLp (fun x ↦ s * g (c * x)) 2 volume),
      hgc.toLp (fun x ↦ s * g (c * x)) = Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (hg.toLp g) :=
    fun hg hgc ↦ Lp.ext (by
      filter_upwards [hgc.coeFn_toLp, Lp.coeFn_dilateLinearIsometryEquiv c hc (hg.toLp g),
        (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp hg.coeFn_toLp] with x h1 h2 h3
      simp only [Function.comp_apply, smul_eq_mul, Complex.real_smul, hfin, s] at h1 h2 h3 ⊢
      rw [h1, h2, h3])
  refine ⟨fun ⟨hgc, hf⟩ ↦ ?_, fun ⟨hg, hf⟩ ↦ ?_⟩
  · have hg : MemLp g 2 volume :=
      (hgc.unitaryDilate (inv_ne_zero hc)).ae_eq (.of_forall fun x ↦ by
        simp only [hfin, smul_eq_mul, Complex.real_smul, s]
        rw [← mul_assoc, ← Complex.ofReal_mul, abs_inv, Real.inv_rpow (abs_nonneg c),
          inv_mul_cancel₀ (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne', Complex.ofReal_one,
          one_mul, mul_inv_cancel_left₀ hc])
    exact ⟨hg, by rwa [htoLp hg hgc, isGeneralGaborFrameLp_dilate_iff hc] at hf⟩
  · have hgc : MemLp (fun x ↦ s * g (c * x)) 2 volume := by
      simpa only [hfin, smul_eq_mul, Complex.real_smul, s] using hg.unitaryDilate hc
    exact ⟨hgc, by rwa [htoLp hg hgc, isGeneralGaborFrameLp_dilate_iff hc]⟩

/-- Spatial reflection invariance for general Gabor frames:
`IsGeneralGaborFrame (fun x ↦ g (-x)) Λ Γ ↔ IsGeneralGaborFrame g (-Λ) (-Γ)`. -/
theorem isGeneralGaborFrame_comp_neg_iff (g : ℝ → ℂ) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrame (fun x ↦ g (-x)) Λ Γ ↔
      IsGeneralGaborFrame g (Neg.neg '' Λ) (Neg.neg '' Γ) := by
  simpa only [neg_one_mul, div_neg, div_one] using
    isGeneralGaborFrame_comp_mul_iff (c := (-1 : ℝ)) (by norm_num) g Λ Γ

/-- Reflection invariance at unit frequency step `Γ = ℤ`. -/
theorem isGeneralGaborFrame_comp_neg_int_iff (g : ℝ → ℂ) (Λ : Set ℝ) :
    IsGeneralGaborFrame (fun x ↦ g (-x)) Λ (Set.range ((↑) : ℤ → ℝ)) ↔
      IsGeneralGaborFrame g (Neg.neg '' Λ) (Set.range ((↑) : ℤ → ℝ)) := by
  rw [isGeneralGaborFrame_comp_neg_iff,
    show Neg.neg '' Set.range ((↑) : ℤ → ℝ) = Set.range ((↑) : ℤ → ℝ) by
      ext y; constructor
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨-m, by simp⟩
      · rintro ⟨m, rfl⟩; exact ⟨((-m : ℤ) : ℝ), ⟨-m, rfl⟩, by simp⟩]

/-- Dilation normalization to unit frequency step for `β > 0`:
`IsGeneralGaborFrame g Λ (βℤ) ↔ IsGeneralGaborFrame (fun x ↦ g (x / β)) ((β * ·) '' Λ) ℤ`. -/
theorem isGeneralGaborFrame_comp_div_iff {β : ℝ} (hβ : 0 < β) (g : ℝ → ℂ) (Λ : Set ℝ) :
    IsGeneralGaborFrame g Λ (Set.range fun m : ℤ ↦ β * (m : ℝ)) ↔
      IsGeneralGaborFrame (fun x ↦ g (x / β)) ((fun x ↦ β * x) '' Λ)
        (Set.range ((↑) : ℤ → ℝ)) := by
  have h := isGeneralGaborFrame_comp_mul_iff (inv_ne_zero hβ.ne') g
    ((fun x ↦ β * x) '' Λ) (Set.range ((↑) : ℤ → ℝ))
  have h1 : (fun x : ℝ ↦ β⁻¹ * x) '' ((fun x ↦ β * x) '' Λ) = Λ := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa only [inv_mul_cancel_left₀ hβ.ne'] using hy
    · intro hx; exact ⟨β * x, ⟨x, hx, rfl⟩, inv_mul_cancel_left₀ hβ.ne' x⟩
  have h2 : (fun y : ℝ ↦ y / β⁻¹) '' Set.range ((↑) : ℤ → ℝ) =
      Set.range fun m : ℤ ↦ β * (m : ℝ) := by
    ext y; constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, by dsimp only; rw [div_inv_eq_mul, mul_comm]⟩
    · rintro ⟨m, rfl⟩; exact ⟨(m : ℝ), ⟨m, rfl⟩, by dsimp only; rw [div_inv_eq_mul, mul_comm]⟩
  rw [h1, h2] at h; simpa only [inv_mul_eq_div] using h.symm

/-- Fourier duality for general Gabor `L²` frames:
`IsGeneralGaborFrameLp g Λ Γ ↔ IsGeneralGaborFrameLp (𝓕 g) Γ (-Λ)`. -/
theorem isGeneralGaborFrameLp_fourier_iff (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrameLp g Λ Γ ↔
      IsGeneralGaborFrameLp (Lp.fourierTransformₗᵢ ℝ ℂ g) Γ (Neg.neg '' Λ) := by
  let eNeg : ↥Λ ≃ ↥(Neg.neg '' Λ) :=
    { toFun := fun lam ↦ ⟨-lam.val, lam.val, lam.property, rfl⟩
      invFun := fun y ↦ ⟨-y.val, by obtain ⟨x, hx, hxy⟩ := y.property; simpa [← hxy] using hx⟩
      left_inv := fun lam ↦ Subtype.ext (neg_neg lam.val)
      right_inv := fun y ↦ Subtype.ext (neg_neg y.val) }
  let σ : ↥Λ × ↥Γ ≃ ↥Γ × ↥(Neg.neg '' Λ) :=
    (Equiv.prodComm ↥Λ ↥Γ).trans (Equiv.prodCongr (Equiv.refl ↥Γ) eNeg)
  let u : ↥Λ × ↥Γ → ℂ := fun p ↦ Complex.exp (2 * Real.pi * Complex.I * p.1.val * p.2.val)
  have hmap : (fun p ↦ Lp.fourierTransformₗᵢ ℝ ℂ (generalGaborSystemLp g Λ Γ p)) =
      fun p ↦ u p • (generalGaborSystemLp (Lp.fourierTransformₗᵢ ℝ ℂ g) Γ (Neg.neg '' Λ) ∘ σ) p :=
    funext fun ⟨lam, γ⟩ ↦ by
      simp only [generalGaborSystemLp_apply, Function.comp_apply, σ, Equiv.trans_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, eNeg, Equiv.coe_fn_mk, fourierTransform_timeFreqShiftLp, u]
  rw [isGeneralGaborFrameLp_iff, isGeneralGaborFrameLp_iff]
  refine exists₂_congr fun _ _ ↦ ?_
  rw [← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (Lp.fourierTransformₗᵢ ℝ ℂ),
    hmap, isHilbertFrame_unit_smul_iff_gf (u := u)
      (v := generalGaborSystemLp (Lp.fourierTransformₗᵢ ℝ ℂ g) Γ (Neg.neg '' Λ) ∘ σ)
      (fun p ↦ norm_exp_mod_gf p.1.val p.2.val),
    InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Fourier duality for general Gabor frames with windows in `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
`IsGeneralGaborFrame g Λ Γ ↔ IsGeneralGaborFrame (𝓕 g) Γ (-Λ)`. -/
theorem isGeneralGaborFrame_fourier_iff {g : ℝ → ℂ} (hg₁ : Integrable g volume)
    (hg₂ : MemLp g 2 volume) (Λ Γ : Set ℝ) :
    IsGeneralGaborFrame g Λ Γ ↔ IsGeneralGaborFrame (𝓕 g) Γ (Neg.neg '' Λ) := by
  have hFg₂ : MemLp (𝓕 g) 2 volume := hg₁.memLp_fourier_two hg₂
  have htoLp : Lp.fourierTransformₗᵢ ℝ ℂ (hg₂.toLp g) = hFg₂.toLp (𝓕 g) :=
    Lp.ext ((hg₁.coeFn_fourier_toLp hg₂).trans hFg₂.coeFn_toLp.symm)
  refine ⟨fun ⟨hg₂', hf⟩ ↦ ⟨hFg₂, ?_⟩, fun ⟨hFg₂', hf⟩ ↦ ⟨hg₂, ?_⟩⟩
  · rwa [MemLp.toLp_congr hg₂' hg₂ .rfl, isGeneralGaborFrameLp_fourier_iff, htoLp] at hf
  · rwa [MemLp.toLp_congr hFg₂' hFg₂ .rfl, ← htoLp, ← isGeneralGaborFrameLp_fourier_iff] at hf

/-- A window `g ∈ W(L∞, ℓ¹)` over a subset `Λ` of finitely many integer-lattice translates
`⋃ s ∈ S, (s + ℤ)` generates a Bessel family at unit modulation step `Γ = ℤ`. -/
theorem isGeneralBesselFamily_union_finset_int {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (S : Finset ℝ) {Λ : Set ℝ} (hΛ : Λ ⊆ ⋃ s ∈ S, Set.range (fun k : ℤ ↦ s + (k : ℝ))) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ
      (generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ))) B := by
  classical
  let g_s : ℝ → ℝ → ℂ := fun s x ↦ g (x - s)
  have hg_s : ∀ s : ℝ, MemWienerShiftSpace (g_s s) := memWienerShiftSpace_translate_sub hg
  choose Bs hBs using fun s : ℝ ↦ (hg_s s).isBesselFamily_gaborSystemLp zero_lt_one zero_lt_one
  have htoLp_tr : ∀ s : ℝ,
      translateLp s (hg.memLp_two.toLp g) = (hg_s s).memLp_two.toLp (g_s s) := fun s ↦ Lp.ext (by
    filter_upwards [coeFn_translateLp_toLp s hg.memLp_two, (hg_s s).memLp_two.coeFn_toLp] with
      x h1 h2
    rw [h1, h2, translateFun_apply])
  have hdecom : ∀ lam : ↥Λ, ∃ s ∈ S, ∃ k : ℤ, s + (k : ℝ) = lam.val := fun lam ↦ by
    have hmem := hΛ lam.property
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hmem
    exact hmem
  choose s_of hs_mem hk_ex using hdecom
  choose k_of hk_eq using hk_ex
  choose m_of hm_eq using fun γ : ↥(Set.range ((↑) : ℤ → ℝ)) ↦ γ.property
  have hshift_eq : ∀ p : ↥Λ × ↥(Set.range ((↑) : ℤ → ℝ)),
      generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ)) p =
        gaborSystemLp ((hg_s (s_of p.1)).memLp_two.toLp (g_s (s_of p.1))) 1 1
          (k_of p.1, m_of p.2) := fun ⟨lam, γ⟩ ↦ by
    rw [generalGaborSystemLp_apply, gaborSystemLp_apply, one_mul, one_mul,
      timeFreqShiftLp_apply, timeFreqShiftLp_apply, ← htoLp_tr (s_of lam),
      ← translateLp_add (k_of lam) (s_of lam), add_comm (k_of lam : ℝ) (s_of lam), hk_eq lam,
      hm_eq γ]
  refine ⟨∑ s ∈ S, Bs s, InnerProductSpace.isBesselFamily_iff.mpr
    ⟨Finset.sum_nonneg fun s _ ↦ (hBs s).nonneg, fun f ↦ ?_⟩⟩
  have hfin_bound : ∀ F : Finset (↥Λ × ↥(Set.range ((↑) : ℤ → ℝ))),
      ∑ p ∈ F, ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ)) p,
        f⟫_ℂ‖ ^ 2 ≤ (∑ s ∈ S, Bs s) * ‖f‖ ^ 2 := fun F ↦ by
    let F_s : ℝ → Finset (↥Λ × ↥(Set.range ((↑) : ℤ → ℝ))) := fun s ↦
      F.filter (fun p ↦ s_of p.1 = s)
    have hpart : ∑ p ∈ F, ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ
          (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2 =
        ∑ s ∈ S, ∑ p ∈ F_s s, ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ
          (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2 := by
      rw [← Finset.sum_biUnion (fun _ _ _ _ h12 ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [F_s, Finset.mem_filter] at hp1 hp2; exact h12 (hp1.2.symm.trans hp2.2))]
      congr 1; ext p; simp only [Finset.mem_biUnion, F_s, Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨s_of p.1, hs_mem p.1, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    rw [hpart, Finset.sum_mul]; refine Finset.sum_le_sum fun s _ ↦ ?_
    have hinj : ∀ p₁ ∈ F_s s, ∀ p₂ ∈ F_s s,
        (k_of p₁.1, m_of p₁.2) = (k_of p₂.1, m_of p₂.2) → p₁ = p₂ := fun p₁ hp1 p₂ hp2 hkm ↦ by
      simp only [F_s, Finset.mem_filter] at hp1 hp2
      have hk12 : k_of p₁.1 = k_of p₂.1 := congrArg Prod.fst hkm
      have hm12 : m_of p₁.2 = m_of p₂.2 := congrArg Prod.snd hkm
      ext
      · rw [← hk_eq p₁.1, ← hk_eq p₂.1, hp1.2, hp2.2, hk12]
      · rw [← hm_eq p₁.2, ← hm_eq p₂.2, hm12]
    have heq_s : ∑ p ∈ F_s s, ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ
          (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2 =
        ∑ p ∈ F_s s, ‖⟪gaborSystemLp ((hg_s s).memLp_two.toLp (g_s s)) 1 1
          (k_of p.1, m_of p.2), f⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun p hp ↦ by
      simp only [F_s, Finset.mem_filter] at hp; rw [hshift_eq p, hp.2]
    rw [heq_s, ← Finset.sum_image (f := fun km : ℤ × ℤ ↦
      ‖⟪gaborSystemLp ((hg_s s).memLp_two.toLp (g_s s)) 1 1 km, f⟫_ℂ‖ ^ 2) hinj]
    exact (((hBs s).summable f).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans ((hBs s).tsum_le f)
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

/-- A lower frame bound over a subset `Λ` of finitely many integer-lattice translates
`⋃ s ∈ S, (s + ℤ)` for `g ∈ W(L∞, ℓ¹)` yields a general Gabor frame. -/
theorem isGeneralGaborFrame_of_finite_union_bessel {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (S : Finset ℝ) {Λ : Set ℝ} (hΛ : Λ ⊆ ⋃ s ∈ S, Set.range (fun k : ℤ ↦ s + (k : ℝ)))
    {A : ℝ} (hA : 0 < A)
    (hlow : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      A * ‖f‖ ^ 2 ≤ ∑' p : ↥Λ × ↥(Set.range ((↑) : ℤ → ℝ)),
        ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2) :
    IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨B, hB⟩ := isGeneralBesselFamily_union_finset_int hg S hΛ
  exact ⟨hg.memLp_two, A, max A B, InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨hA, le_max_left A B, fun f ↦ ⟨hB.summable f, hlow f,
      (hB.tsum_le f).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _))⟩⟩⟩

/-! ### 2. Uniform local finiteness from Bessel bounds -/

/-- A subset `Λ ⊆ ℝ` is uniformly locally finite if there exists `N : ℕ` bounding the
cardinality of `Λ ∩ [y, y + 1]` uniformly across all `y : ℝ`. -/
def IsUniformlyLocallyFinite (Λ : Set ℝ) : Prop :=
  ∃ N : ℕ, ∀ y : ℝ, ∃ F : Finset ℝ, (F : Set ℝ) = Λ ∩ Set.Icc y (y + 1) ∧ F.card ≤ N

/-- Definitional equation for `Gabor.IsUniformlyLocallyFinite`. -/
theorem isUniformlyLocallyFinite_def (Λ : Set ℝ) :
    IsUniformlyLocallyFinite Λ =
      (∃ N : ℕ, ∀ y : ℝ, ∃ F : Finset ℝ, (F : Set ℝ) = Λ ∩ Set.Icc y (y + 1) ∧ F.card ≤ N) := by
  rfl

/-- Characterization of `Gabor.IsUniformlyLocallyFinite`. -/
@[simp, grind =]
theorem isUniformlyLocallyFinite_iff {Λ : Set ℝ} :
    IsUniformlyLocallyFinite Λ ↔
      ∃ N : ℕ, ∀ y : ℝ, ∃ F : Finset ℝ, (F : Set ℝ) = Λ ∩ Set.Icc y (y + 1) ∧ F.card ≤ N := by
  rfl

/-- Subsets of uniformly locally finite sets are uniformly locally finite. -/
theorem IsUniformlyLocallyFinite.subset {Λ₁ Λ₂ : Set ℝ} (hsub : Λ₁ ⊆ Λ₂)
    (hΛ₂ : IsUniformlyLocallyFinite Λ₂) : IsUniformlyLocallyFinite Λ₁ := by
  classical
  obtain ⟨N, hN⟩ := isUniformlyLocallyFinite_iff.mp hΛ₂
  refine isUniformlyLocallyFinite_iff.mpr ⟨N, fun y ↦ ?_⟩
  obtain ⟨F, hF_eq, hF_card⟩ := hN y
  refine ⟨F.filter (· ∈ Λ₁), ?_, (Finset.card_filter_le F (· ∈ Λ₁)).trans hF_card⟩
  ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  rw [show x ∈ F ↔ x ∈ (F : Set ℝ) from Iff.rfl, hF_eq]
  exact ⟨fun ⟨⟨_, hx2⟩, hx1⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨hsub hx1, hx2⟩, hx1⟩⟩

private lemma sigma_fin_val_eq_of_heq {α : Type*} {F : ℤ → Finset α} {N : ℕ}
    (emb : ∀ m : ℤ, ↥(F m) ↪ Fin N) {m₁ m₂ : ℤ} {a₁ a₂ : α} (h₁ : a₁ ∈ F m₁) (h₂ : a₂ ∈ F m₂)
    (hm : m₁ = m₂) (he : HEq (emb m₁ ⟨a₁, h₁⟩) (emb m₂ ⟨a₂, h₂⟩)) : a₁ = a₂ := by
  subst hm; exact congrArg Subtype.val ((emb m₁).injective (eq_of_heq he))

/-- Every uniformly locally finite set `Λ ⊆ ℝ` admits `N : ℕ` and an embedding
`ι : ↥Λ ↪ ℤ × Fin N` satisfying `(ι lam).1 = ⌊lam.1⌋` for all `lam : ↥Λ`. -/
theorem IsUniformlyLocallyFinite.exists_embedding_int_prod_fin {Λ : Set ℝ}
    (hΛ : IsUniformlyLocallyFinite Λ) :
    ∃ N : ℕ, ∃ ι : ↥Λ ↪ ℤ × Fin N, ∀ lam : ↥Λ, (ι lam).1 = ⌊lam.val⌋ := by
  obtain ⟨N, hN⟩ := isUniformlyLocallyFinite_iff.mp hΛ
  choose F hF_eq hF_card using fun m : ℤ ↦ hN (m : ℝ)
  let emb_m : ∀ m : ℤ, ↥(F m) ↪ Fin N := fun m ↦
    (F m).equivFin.toEmbedding.trans (Fin.castLEEmb (hF_card m))
  have hmem_F : ∀ lam : ↥Λ, lam.val ∈ F ⌊lam.val⌋ := fun lam ↦ by
    change lam.val ∈ (F ⌊lam.val⌋ : Set ℝ); rw [hF_eq ⌊lam.val⌋]
    exact ⟨lam.property, Int.floor_le lam.val, (Int.lt_floor_add_one lam.val).le⟩
  refine ⟨N, ⟨fun lam ↦ (⌊lam.val⌋, emb_m ⌊lam.val⌋ ⟨lam.val, hmem_F lam⟩), fun l1 l2 heq ↦ ?_⟩,
    fun _ ↦ rfl⟩
  exact Subtype.ext (sigma_fin_val_eq_of_heq emb_m (hmem_F l1) (hmem_F l2)
    (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq)))

/-- **Uniform local finiteness**: if `g : ℝ → ℂ` is continuous, nonzero, and in `L²(ℝ, ℂ)` and
`G(g, Λ × ℤ)` satisfies an upper Bessel bound `B`, then `Λ` is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_of_isBesselFamily {g : ℝ → ℂ} (hcont : Continuous g)
    (hne : g ≠ 0) (hg2 : MemLp g 2 volume) (Λ : Set ℝ) {B : ℝ}
    (hbessel : InnerProductSpace.IsBesselFamily ℂ
      (generalGaborSystemLp (hg2.toLp g) Λ (Set.range ((↑) : ℤ → ℝ))) B) :
    IsUniformlyLocallyFinite Λ := by
  classical
  have hB0 : 0 ≤ B := hbessel.nonneg
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, g y₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hval0 : 0 < ‖g y₀‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hy₀)
  have hat : (star (g y₀) * g y₀).re = ‖g y₀‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  let hfun : ℝ → ℝ := fun u ↦ (star (g u) * g y₀).re
  have hcont_re : Continuous hfun := by dsimp [hfun]; fun_prop
  have hlt_at : ‖g y₀‖ ^ 2 / 2 < hfun y₀ := by
    change _ < (star (g y₀) * g y₀).re; rw [hat]; linarith
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_re.continuousAt.eventually (lt_mem_nhds hlt_at))
  let δ : ℝ := min (1 / 2) (r / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_ball : ∀ u : ℝ, |u - y₀| ≤ 2 * δ → ‖g y₀‖ ^ 2 / 2 ≤ (star (g u) * g y₀).re :=
    fun u hu ↦ (hr_ball (by
      rw [Real.dist_eq]; linarith [min_le_right (1 / 2 : ℝ) (r / 4)])).le
  let M : ℕ := ⌈2 * B / (δ * ‖g y₀‖ ^ 2)⌉₊
  have hcenter : ∀ c : ℝ, ∃ Fc : Finset ℝ,
      (Fc : Set ℝ) = Λ ∩ Set.Icc (c - δ) (c + δ) ∧ Fc.card ≤ M := fun c ↦ by
    let x : ℝ := c + y₀; let I : Set ℝ := Set.Icc (x - δ) (x + δ)
    have hvol : volume I = ENNReal.ofReal (2 * δ) := by
      rw [show I = Set.Icc (x - δ) (x + δ) from rfl, Real.volume_Icc]; congr 1; ring
    let f : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 measurableSet_Icc (hvol ▸ ENNReal.ofReal_ne_top) (1 : ℂ)
    have hf_norm_sq : ‖f‖ ^ 2 = 2 * δ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
        Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
      norm_num; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hfinset_le : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Λ ∩ Set.Icc (c - δ) (c + δ) →
        S.card ≤ M := fun S hS ↦ by
      have hterm : ∀ lam ∈ S,
          δ ^ 2 * ‖g y₀‖ ^ 2 ≤ ‖⟪timeFreqShiftLp lam (0 : ℝ) (hg2.toLp g), f⟫_ℂ‖ ^ 2 :=
        fun lam hlam ↦ by
          have hlamI : lam ∈ Set.Icc (c - δ) (c + δ) := (hS hlam).2
          have hint_eq : ⟪timeFreqShiftLp lam (0 : ℝ) (hg2.toLp g), f⟫_ℂ =
              ∫ t in I, star (g (t - lam)) ∂volume := by
            rw [L2.inner_def, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae ?_
            filter_upwards [coeFn_timeFreqShiftLp_toLp lam (0 : ℝ) hg2,
              indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc (a := x - δ) (b := x + δ))
                (hμs := hvol ▸ ENNReal.ofReal_ne_top) (c := (1 : ℂ))] with t ht hf_t
            change _ = I.indicator (fun t ↦ star (g (t - lam))) t
            rw [RCLike.inner_apply, ht, show (f : ℝ → ℂ) t = I.indicator (fun _ ↦ (1 : ℂ)) t from
              hf_t, timeFreqShiftFun_apply, Complex.ofReal_zero, mul_zero, zero_mul,
              Complex.exp_zero, one_mul]
            by_cases htI : t ∈ I <;> simp [htI]
          have hint_g : IntegrableOn (fun t : ℝ ↦ star (g (t - lam)) * g y₀) I volume :=
            ((by fun_prop : Continuous fun t : ℝ ↦
              star (g (t - lam)) * g y₀).continuousOn).integrableOn_Icc
          have hre_ge : δ * ‖g y₀‖ ^ 2 ≤
              (g y₀ * ⟪timeFreqShiftLp lam (0 : ℝ) (hg2.toLp g), f⟫_ℂ).re := by
            rw [hint_eq, mul_comm (g y₀), ← integral_mul_const,
              show ((∫ t in I, star (g (t - lam)) * g y₀ ∂volume).re) =
                ∫ t in I, (star (g (t - lam)) * g y₀).re ∂volume from
                (Complex.reCLM.integral_comp_comm hint_g).symm]
            have hpt : ∀ t ∈ I, ‖g y₀‖ ^ 2 / 2 ≤ (star (g (t - lam)) * g y₀).re := fun t ht ↦ by
              refine hδ_ball (t - lam) ?_
              rw [show t - lam - y₀ = (t - x) + (c - lam) by dsimp [x]; ring]
              have htx : |t - x| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hclam : |c - lam| ≤ δ :=
                abs_le.mpr ⟨by linarith [hlamI.2], by linarith [hlamI.1]⟩
              exact (abs_add_le _ _).trans (by linarith)
            refine le_trans ?_ (setIntegral_mono_on
              (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)) hint_g.re
              measurableSet_Icc hpt)
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol,
              ENNReal.toReal_ofReal (by positivity)]; linarith
          have hsq : (δ * ‖g y₀‖ ^ 2) ^ 2 ≤
              (‖g y₀‖ * ‖⟪timeFreqShiftLp lam (0 : ℝ) (hg2.toLp g), f⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (hre_ge.trans ((Complex.re_le_norm _).trans_eq (norm_mul _ _))) 2
          rw [mul_pow, mul_pow] at hsq; nlinarith
      let emb : S ↪ ↥Λ × ↥(Set.range ((↑) : ℤ → ℝ)) :=
        ⟨fun lam ↦ (⟨lam.val, (hS lam.property).1⟩, ⟨(0 : ℝ), (0 : ℤ), Int.cast_zero⟩),
          fun _ _ h ↦ Subtype.ext (congrArg (fun p ↦ p.1.val) h)⟩
      have hsum_S : (S.card : ℝ) * (δ ^ 2 * ‖g y₀‖ ^ 2) ≤ 2 * δ * B := calc
        (S.card : ℝ) * (δ ^ 2 * ‖g y₀‖ ^ 2)
            = ∑ _ ∈ S, (δ ^ 2 * ‖g y₀‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ lam ∈ S, ‖⟪timeFreqShiftLp lam (0 : ℝ) (hg2.toLp g), f⟫_ℂ‖ ^ 2 :=
              Finset.sum_le_sum hterm
          _ = ∑ p ∈ S.attach.map emb, ‖⟪generalGaborSystemLp (hg2.toLp g) Λ
                (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2 := by
              rw [Finset.sum_map, ← Finset.sum_attach S]; rfl
          _ ≤ ∑' p, ‖⟪generalGaborSystemLp (hg2.toLp g) Λ
                (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2 :=
              (hbessel.summable f).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
          _ ≤ B * ‖f‖ ^ 2 := hbessel.tsum_le f
          _ = 2 * δ * B := by rw [hf_norm_sq]; ring
      have hcard_r : (S.card : ℝ) ≤ 2 * B / (δ * ‖g y₀‖ ^ 2) := by
        rw [le_div_iff₀ (mul_pos hδ hval0)]
        calc (S.card : ℝ) * (δ * ‖g y₀‖ ^ 2)
              = (S.card : ℝ) * (δ ^ 2 * ‖g y₀‖ ^ 2) * δ⁻¹ := by field_simp [hδ.ne']
          _ ≤ (2 * δ * B) * δ⁻¹ := mul_le_mul_of_nonneg_right hsum_S (inv_nonneg.mpr hδ.le)
          _ = 2 * B := by field_simp [hδ.ne']
      exact_mod_cast (hcard_r.trans (Nat.le_ceil _))
    have hfin : (Λ ∩ Set.Icc (c - δ) (c + δ)).Finite := by
      by_contra hinf
      obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
      have hle := hfinset_le S hS_sub; omega
    exact ⟨hfin.toFinset, hfin.coe_toFinset, hfinset_le _ (by rw [hfin.coe_toFinset])⟩
  let K : ℕ := ⌊1 / δ⌋₊ + 1
  refine isUniformlyLocallyFinite_iff.mpr ⟨K * M, fun y ↦ ?_⟩
  choose Fc hFc_eq hFc_card using fun k : Fin K ↦ hcenter (y + (k : ℝ) * δ)
  have hcov : Λ ∩ Set.Icc y (y + 1) ⊆ ⋃ k : Fin K, (Fc k : Set ℝ) := by
    intro t ⟨htΛ, hty1, hty2⟩
    let k : ℕ := ⌊(t - y) / δ⌋₊
    have hk_lt : k < K := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith) hδ.le))
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩; rw [hFc_eq ⟨k, hk_lt⟩]
    refine ⟨htΛ, ?_, ?_⟩
    · have hk1 : (k : ℝ) * δ ≤ t - y :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hty1) hδ.le))
      dsimp only; linarith
    · have hk2 : t - y < ((k : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((t - y) / δ))
      dsimp only; linarith
  have hfin_y : (Λ ∩ Set.Icc y (y + 1)).Finite :=
    (Set.finite_iUnion fun k : Fin K ↦ (Fc k).finite_toSet).subset hcov
  refine ⟨hfin_y.toFinset, hfin_y.coe_toFinset, ?_⟩
  have hsub_Finset : hfin_y.toFinset ⊆ Finset.univ.biUnion Fc := fun t ht ↦ by
    rw [hfin_y.mem_toFinset] at ht; obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ht)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩
  calc hfin_y.toFinset.card ≤ (Finset.univ.biUnion Fc).card := Finset.card_le_card hsub_Finset
    _ ≤ ∑ k : Fin K, (Fc k).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin K, M := Finset.sum_le_sum fun k _ ↦ hFc_card k
    _ = K * M := by simp [Finset.sum_const]

/-- Every continuous `L²` window generating a general Gabor frame `G(g, Λ × ℤ)` has a
uniformly locally finite time set `Λ`. -/
theorem IsGeneralGaborFrame.isUniformlyLocallyFinite {g : ℝ → ℂ} (hcont : Continuous g)
    {Λ : Set ℝ} (hframe : IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ))) :
    IsUniformlyLocallyFinite Λ := by
  have hne : g ≠ 0 := hframe.ne_zero
  obtain ⟨hg2, A, B, hf⟩ := hframe
  exact isUniformlyLocallyFinite_of_isBesselFamily hcont hne hg2 Λ hf.isBesselFamily

/-! ### 3. Active positive and negative witnesses -/

/-- Positive witness: `1_{[0, 1)}` generates a general Gabor frame over `ℤ × ℤ`. -/
theorem isGeneralGaborFrame_indicator_Ico_int :
    IsGeneralGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
      (Set.range ((↑) : ℤ → ℝ)) (Set.range ((↑) : ℤ → ℝ)) :=
  (isGeneralGaborFrame_int_int_iff _).mpr isGaborFrame_indicator_Ico_one_one

/-- Continuous compactly supported tent window `x ↦ max 0 (1 - 4 * |x - 1 / 8|)` on `ℝ`. -/
def shiftedTentWindow (x : ℝ) : ℂ := ((max (0 : ℝ) (1 - 4 * |x - 1 / 8|) : ℝ) : ℂ)

/-- Definitional equation for `Gabor.shiftedTentWindow`. -/
theorem shiftedTentWindow_def (x : ℝ) :
    shiftedTentWindow x = ((max (0 : ℝ) (1 - 4 * |x - 1 / 8|) : ℝ) : ℂ) := by rfl

/-- Evaluation formula for `Gabor.shiftedTentWindow`. -/
@[simp, grind =]
theorem shiftedTentWindow_apply (x : ℝ) :
    shiftedTentWindow x = ((max (0 : ℝ) (1 - 4 * |x - 1 / 8|) : ℝ) : ℂ) := by rfl

/-- `shiftedTentWindow` is continuous on `ℝ`. -/
theorem continuous_shiftedTentWindow : Continuous shiftedTentWindow := by
  rw [show shiftedTentWindow = fun x ↦ ((max (0 : ℝ) (1 - 4 * |x - 1 / 8|) : ℝ) : ℂ) from
    funext shiftedTentWindow_def]
  fun_prop

/-- `shiftedTentWindow` belongs to the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_shiftedTentWindow : MemWienerShiftSpace shiftedTentWindow := by
  refine memWienerShiftSpace_iff.mpr ⟨continuous_shiftedTentWindow.aestronglyMeasurable,
    fun k ↦ if k = -1 ∨ k = 0 then 1 else 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    summable_of_ne_finset_zero (s := {-1, 0}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2],
    fun k x hx ↦ ?_⟩
  rw [shiftedTentWindow_apply, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  by_cases hk : k = -1 ∨ k = 0
  · simp only [hk, ↓reduceIte, max_le_iff, zero_le_one, true_and]
    linarith [abs_nonneg (x + (k : ℝ) - 1 / 8)]
  · have hzero : 1 - 4 * |x + (k : ℝ) - 1 / 8| ≤ 0 := by
      rcases (show k ≤ -2 ∨ 1 ≤ k by omega) with hk_lo | hk_hi
      · have hkr : (k : ℝ) ≤ -2 := by exact_mod_cast hk_lo
        have habs : 9 / 8 < |x + (k : ℝ) - 1 / 8| := by
          rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
        linarith
      · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_hi
        have habs : 7 / 8 ≤ |x + (k : ℝ) - 1 / 8| := by
          rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
        linarith
    simp [hk]; linarith

/-- Positive continuous `W₀` witness: `shiftedTentWindow` generates a Gabor frame at `(1 / 4, 1)`.
-/
theorem isGaborFrame_shiftedTentWindow_quarter_one :
    IsGaborFrame shiftedTentWindow (1 / 4) 1 := by
  refine ronShen_lowerBound_of_rowSelection_diagDominant memWienerShiftSpace_shiftedTentWindow
    (by norm_num : (0 : ℝ) < 1 / 4) le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    fun ξ ↦ ?_
  let r : ℝ := ξ - (⌊4 * ξ⌋ : ℝ) / 4
  have hr1 : 0 ≤ r := by dsimp [r]; linarith [Int.floor_le (4 * ξ)]
  have hr2 : r < 1 / 4 := by dsimp [r]; linarith [Int.lt_floor_add_one (4 * ξ)]
  have hoff : ∀ k l : ℤ, l ≠ k →
      ‖shiftedTentWindow (ξ + (1 / 4 : ℝ) * ((4 * k - ⌊4 * ξ⌋ : ℤ) : ℝ) - l)‖ = 0 :=
    fun k l hlk ↦ by
      have hu : ξ + (1 / 4 : ℝ) * ((4 * k - ⌊4 * ξ⌋ : ℤ) : ℝ) - (l : ℝ) =
          r + ((k - l : ℤ) : ℝ) := by dsimp [r]; push_cast; ring
      rw [hu, shiftedTentWindow_apply, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      have hle : 1 - 4 * |r + ((k - l : ℤ) : ℝ) - 1 / 8| ≤ 0 := by
        rcases (show k - l ≤ -1 ∨ 1 ≤ k - l by omega) with hneg | hpos
        · have hkl : ((k - l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hneg
          rw [abs_of_neg (by linarith)]; linarith
        · have hkl : (1 : ℝ) ≤ ((k - l : ℤ) : ℝ) := by exact_mod_cast hpos
          rw [abs_of_nonneg (by linarith)]; linarith
      exact max_eq_left hle
  refine ⟨fun k ↦ 4 * k - ⌊4 * ξ⌋, fun _ _ h ↦ by dsimp only at h; omega, fun k ↦ ?_,
    fun k ↦ by
      simp_rw [fun l ↦ show (if l = k then (0 : ℝ) else
        ‖shiftedTentWindow (ξ + (1 / 4 : ℝ) * ((4 * k - ⌊4 * ξ⌋ : ℤ) : ℝ) - l)‖) = 0 from by
          split_ifs with hlk <;> [rfl; exact hoff k l hlk], tsum_zero]
      exact le_rfl,
    fun l ↦ by
      simp_rw [fun k ↦ show (if l = k then (0 : ℝ) else
        ‖shiftedTentWindow (ξ + (1 / 4 : ℝ) * ((4 * k - ⌊4 * ξ⌋ : ℤ) : ℝ) - l)‖) = 0 from by
          split_ifs with hlk <;> [rfl; exact hoff k l hlk], tsum_zero]
      exact le_rfl⟩
  have hu : ξ + (1 / 4 : ℝ) * ((4 * k - ⌊4 * ξ⌋ : ℤ) : ℝ) - (k : ℝ) = r := by
    dsimp [r]; push_cast; ring
  rw [hu, shiftedTentWindow_apply, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  refine le_max_of_le_right ?_
  have habs : |r - 1 / 8| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Positive continuous `W₀` general frame witness: `shiftedTentWindow` generates a general Gabor
frame over `(1 / 4)ℤ × ℤ`. -/
theorem isGeneralGaborFrame_shiftedTentWindow_quarter_int :
    IsGeneralGaborFrame shiftedTentWindow (Set.range fun k : ℤ ↦ (1 / 4 : ℝ) * (k : ℝ))
      (Set.range ((↑) : ℤ → ℝ)) :=
  (isGeneralGaborFrame_range_int_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)).mpr
    isGaborFrame_shiftedTentWindow_quarter_one

/-- Negative witness: `0 : ℝ → ℂ` never generates a general Gabor frame. -/
theorem not_isGeneralGaborFrame_zero (Λ Γ : Set ℝ) :
    ¬ IsGeneralGaborFrame (0 : ℝ → ℂ) Λ Γ := fun h ↦ h.ne_zero rfl

/-- Negative witness: `1_{[0, 1)}` does not generate a general Gabor frame over `2ℤ × ℤ`. -/
theorem not_isGeneralGaborFrame_indicator_Ico_two_one :
    ¬ IsGeneralGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
      (Set.range fun k : ℤ ↦ (2 : ℝ) * (k : ℝ)) (Set.range ((↑) : ℤ → ℝ)) := by
  rw [isGeneralGaborFrame_range_int_iff (by norm_num : (2 : ℝ) ≠ 0)]
  exact not_isGaborFrame_indicator_Ico_two_one

/-- Negative witness: `{ 1 / (n + 1) : n ∈ ℕ }` accumulates at `0`, hence is not uniformly
locally finite. -/
theorem not_isUniformlyLocallyFinite_range_inv :
    ¬ IsUniformlyLocallyFinite (Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  rw [isUniformlyLocallyFinite_iff]; rintro ⟨N, hN⟩; obtain ⟨F, hF_eq, hF_card⟩ := hN 0
  let f : Fin (N + 1) → ℝ := fun k ↦ (1 : ℝ) / ((k.val : ℝ) + 1)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    dsimp [f] at h
    have heq : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
      have hmul := congrArg (fun t ↦ ((k₁.val : ℝ) + 1) * ((k₂.val : ℝ) + 1) * t) h
      field_simp at hmul; linarith
    exact Fin.ext (by exact_mod_cast (by linarith : (k₁.val : ℝ) = (k₂.val : ℝ)))
  have hf_mem : ∀ k : Fin (N + 1), f k ∈ F := fun k ↦ by
    change f k ∈ (F : Set ℝ); rw [hF_eq, zero_add]
    exact ⟨⟨k.val, rfl⟩, by dsimp [f]; positivity,
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _]) (by positivity)⟩
  have hle : N + 1 ≤ F.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective (fun k : Fin (N + 1) ↦ (⟨f k, hf_mem k⟩ : ↥F))
        (fun _ _ h ↦ hf_inj (congrArg Subtype.val h))
  omega

/-- Negative witness: no continuous window generates a general Gabor frame over
`{ 1 / (n + 1) : n ∈ ℕ } × ℤ`. -/
theorem not_isGeneralGaborFrame_range_inv {g : ℝ → ℂ} (hcont : Continuous g) :
    ¬ IsGeneralGaborFrame g (Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
      (Set.range ((↑) : ℤ → ℝ)) := fun hframe ↦
  not_isUniformlyLocallyFinite_range_inv (hframe.isUniformlyLocallyFinite hcont)

end Gabor
