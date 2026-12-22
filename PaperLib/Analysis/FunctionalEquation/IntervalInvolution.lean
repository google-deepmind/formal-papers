module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Involutions of Real Intervals

Foundational real-analytic and order-topological theory of **Babbage's involutive functional
equation**
$$\varphi(\varphi(x)) = x \qquad (x \in I)$$
on subsets and intervals (order-connected subsets) of the real line `ℝ`, following Aczél (1966)
and Zampieri's rotated-graph construction. We develop the set-theoretic API of involutions on
subsets of `ℝ`, monotonicity of continuous injective maps and pasting of continuous functions on
overlapping order-connected sets (together with sharpness of nonemptiness of the overlap), the
Aczél–Zampieri dichotomy (`φ = id` or `StrictAntiOn φ I`) and continuity-sharpness witnesses,
existence and uniqueness of the fixed point of a continuous strictly decreasing interval
involution together with its strict sign partition, and Zampieri's rotated-graph parametrization
`x ↦ x - 2 * g⁻¹(x)` for `g(u) = u + ψ(u)` with `ψ` even and `|ψ'| < 1`, establishing continuity,
strict antitonicity, differentiability, and real-analyticity on the open interior.

## Main declarations

- `Real.IsInvolutionOn`, `Real.isInvolutionOn_def`, `Real.isInvolutionOn_iff`,
  `Real.IsInvolutionOn.mapsTo`, `Real.IsInvolutionOn.apply_mem`,
  `Real.IsInvolutionOn.apply_apply`, `Real.IsInvolutionOn.injOn`,
  `Real.IsInvolutionOn.surjOn`, `Real.IsInvolutionOn.image_eq`,
  `Real.IsInvolutionOn.bijOn`, `Real.isInvolutionOn_congr`, `Real.IsInvolutionOn.union`:
  definition and set-theoretic API for involutions on subsets of `ℝ`.
- `Real.ordConnected_image_of_continuousOn`,
  `Real.strictMonoOn_or_strictAntiOn_of_continuousOn_injOn`,
  `Real.ordConnected_union_of_inter_nonempty`,
  `Real.continuousOn_union_of_ordConnected_inter_nonempty`,
  `Real.exists_ordConnected_union_continuousOn_not_continuousOn_union`:
  order-connectedness of continuous images, strict monotonicity/antitonicity of continuous
  injective maps on intervals, overlapping interval pasting, and sharpness of `I ∩ J ≠ ∅`.
- `Real.IsInvolutionOn.eq_id_or_strictAntiOn`, `Real.isInvolutionOn_id`,
  `Real.isInvolutionOn_const_sub`, `Real.isInvolutionOn_inv_Ioi`,
  `Real.not_isInvolutionOn_mul_two_univ`,
  `Real.exists_isInvolutionOn_univ_not_eq_id_not_strictAntiOn`:
  Aczél–Zampieri dichotomy for continuous interval involutions together with positive, negative,
  and discontinuous counterexample witnesses.
- `Real.IsInvolutionOn.existsUnique_fixed_of_strictAntiOn`,
  `Real.IsInvolutionOn.lt_apply_of_lt_fixed`,
  `Real.IsInvolutionOn.apply_lt_of_fixed_lt`:
  unique fixed point and strict sign partition for decreasing interval involutions.
- `Real.zampieriInvolution`, `Real.zampieriInvolution_def`, `Real.image_id_add_eq_Icc`,
  `Real.zampieriInvolution_apply_add`, `Real.zampieriInvolution_fixed`,
  `Real.isInvolutionOn_zampieriInvolution`, `Real.strictAntiOn_zampieriInvolution`,
  `Real.continuousOn_zampieriInvolution`, `Real.strictMonoOn_id_add_of_abs_deriv_lt_one`,
  `Real.differentiableOn_zampieriInvolution`, `Real.analyticAt_zampieriInvolution`,
  `Real.isInvolutionOn_zampieriInvolution_quarter_sq`,
  `Real.analyticAt_zampieriInvolution_quarter_sq`:
  Zampieri's rotated-graph construction of continuous, differentiable, and real-analytic strictly
  decreasing interval involutions, together with an explicit nonlinear quadratic witness.

## References

* Krzysztof Burdzy, Adam J. Ostaszewski, *Freezing in Space-time: A functional equation linked
  with a PDE system*, arXiv:2205.03141 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

section Basic

/-- A function `φ : ℝ → ℝ` is an **involution** on a subset `S : Set ℝ` if `φ` maps `S` into `S`
and satisfies Babbage's functional equation `φ (φ x) = x` for every `x ∈ S`. -/
def IsInvolutionOn (φ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Set.MapsTo φ S S ∧ ∀ x ∈ S, φ (φ x) = x

/-- Definitional equality for `Real.IsInvolutionOn`. -/
theorem isInvolutionOn_def (φ : ℝ → ℝ) (S : Set ℝ) :
    IsInvolutionOn φ S = (Set.MapsTo φ S S ∧ ∀ x ∈ S, φ (φ x) = x) :=
  rfl

/-- Characterization of `Real.IsInvolutionOn` by forward invariance and `φ (φ x) = x` on `S`. -/
@[simp, grind =]
theorem isInvolutionOn_iff {φ : ℝ → ℝ} {S : Set ℝ} :
    IsInvolutionOn φ S ↔ Set.MapsTo φ S S ∧ ∀ x ∈ S, φ (φ x) = x :=
  Iff.rfl

/-- An involution `φ` on `S` maps `S` into `S`. -/
theorem IsInvolutionOn.mapsTo {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S) :
    Set.MapsTo φ S S :=
  h.1

/-- If `φ` is an involution on `S` and `x ∈ S`, then `φ x ∈ S`. -/
theorem IsInvolutionOn.apply_mem {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S)
    {x : ℝ} (hx : x ∈ S) : φ x ∈ S :=
  h.1 hx

/-- If `φ` is an involution on `S` and `x ∈ S`, then `φ (φ x) = x`. -/
theorem IsInvolutionOn.apply_apply {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S)
    {x : ℝ} (hx : x ∈ S) : φ (φ x) = x :=
  h.2 x hx

/-- Every involution on `S` is injective on `S`. -/
theorem IsInvolutionOn.injOn {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S) :
    Set.InjOn φ S := by
  intro x hx y hy hxy
  rw [← h.apply_apply hx, hxy, h.apply_apply hy]

/-- Every involution on `S` maps `S` surjectively onto `S`. -/
theorem IsInvolutionOn.surjOn {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S) :
    Set.SurjOn φ S S :=
  fun x hx ↦ ⟨φ x, h.apply_mem hx, h.apply_apply hx⟩

/-- Every involution on `S` restricts to a bijection of `S` onto `S`. -/
theorem IsInvolutionOn.bijOn {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S) :
    Set.BijOn φ S S :=
  ⟨h.mapsTo, h.injOn, h.surjOn⟩

/-- For any involution `φ` on `S`, the image `φ '' S` equals `S`. -/
theorem IsInvolutionOn.image_eq {φ : ℝ → ℝ} {S : Set ℝ} (h : IsInvolutionOn φ S) :
    φ '' S = S :=
  h.bijOn.image_eq

/-- Congruence for `Real.IsInvolutionOn` under pointwise equality on `S`. -/
theorem isInvolutionOn_congr {φ₁ φ₂ : ℝ → ℝ} {S : Set ℝ} (h : Set.EqOn φ₁ φ₂ S) :
    IsInvolutionOn φ₁ S ↔ IsInvolutionOn φ₂ S := by
  refine ⟨fun h₁ ↦ ⟨fun x hx ↦ h hx ▸ h₁.apply_mem hx, fun x hx ↦ ?_⟩,
    fun h₂ ↦ ⟨fun x hx ↦ (h hx).symm ▸ h₂.apply_mem hx, fun x hx ↦ ?_⟩⟩
  · rw [← h hx, ← h (h₁.apply_mem hx), h₁.apply_apply hx]
  · rw [h hx, h (h₂.apply_mem hx), h₂.apply_apply hx]

/-- If `φ` is an involution on `S` and on `T`, then `φ` is an involution on `S ∪ T`. -/
theorem IsInvolutionOn.union {φ : ℝ → ℝ} {S T : Set ℝ}
    (hS : IsInvolutionOn φ S) (hT : IsInvolutionOn φ T) :
    IsInvolutionOn φ (S ∪ T) :=
  ⟨hS.mapsTo.union_union hT.mapsTo,
    fun _ hx ↦ hx.elim (fun hxS ↦ hS.apply_apply hxS) (fun hxT ↦ hT.apply_apply hxT)⟩

end Basic

section OrdConnected

/-- The image of an order-connected subset `I : Set ℝ` under a map continuous on `I` is
order-connected. -/
theorem ordConnected_image_of_continuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : ContinuousOn f I) : (f '' I).OrdConnected :=
  isPreconnected_iff_ordConnected.mp ((isPreconnected_iff_ordConnected.mpr hI).image f hf)

/-- Every continuous injective map `f : ℝ → ℝ` on an order-connected subset `I : Set ℝ` is either
strictly increasing on `I` or strictly decreasing on `I`. -/
theorem strictMonoOn_or_strictAntiOn_of_continuousOn_injOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : ContinuousOn f I) (hinj : Set.InjOn f I) :
    StrictMonoOn f I ∨ StrictAntiOn f I := by
  rcases I.subsingleton_or_nontrivial with hsub | ⟨x₀, hx₀, y₀, hy₀, hne⟩
  · exact Or.inl fun x hx y hy hxy ↦ (hxy.ne (hsub hx hy)).elim
  · obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ I, ∃ b ∈ I, a < b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x₀, hx₀, y₀, hy₀, hlt⟩
      · exact ⟨y₀, hy₀, x₀, hx₀, hgt⟩
    have hab_sub : Set.Icc a b ⊆ I := hI.out ha hb
    rcases (hf.mono hab_sub).strictMonoOn_of_injOn_Icc' hab.le (hinj.mono hab_sub) with
        hmono_ab | hanti_ab
    · refine Or.inl fun x hx y hy hxy ↦ ?_
      have hs : min a x ∈ I := (min_choice a x).elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ hx)
      have ht : max b y ∈ I := (max_choice b y).elim (fun h ↦ h.symm ▸ hb) (fun h ↦ h.symm ▸ hy)
      have hst_sub : Set.Icc (min a x) (max b y) ⊆ I := hI.out hs ht
      have hst_lt : min a x < max b y :=
        (min_le_left a x).trans_lt (hab.trans_le (le_max_left b y))
      rcases (hf.mono hst_sub).strictMonoOn_of_injOn_Icc' hst_lt.le (hinj.mono hst_sub) with
          hmono_st | hanti_st
      · exact hmono_st ⟨min_le_right a x, hxy.le.trans (le_max_right b y)⟩
          ⟨(min_le_right a x).trans hxy.le, le_max_right b y⟩ hxy
      · exfalso
        have hfab : f a < f b :=
          hmono_ab ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
        have hfba : f b < f a :=
          hanti_st ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
            ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩ hab
        exact lt_asymm hfab hfba
    · refine Or.inr fun x hx y hy hxy ↦ ?_
      have hs : min a x ∈ I := (min_choice a x).elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ hx)
      have ht : max b y ∈ I := (max_choice b y).elim (fun h ↦ h.symm ▸ hb) (fun h ↦ h.symm ▸ hy)
      have hst_sub : Set.Icc (min a x) (max b y) ⊆ I := hI.out hs ht
      have hst_lt : min a x < max b y :=
        (min_le_left a x).trans_lt (hab.trans_le (le_max_left b y))
      rcases (hf.mono hst_sub).strictMonoOn_of_injOn_Icc' hst_lt.le (hinj.mono hst_sub) with
          hmono_st | hanti_st
      · exfalso
        have hfba : f b < f a :=
          hanti_ab ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
        have hfab : f a < f b :=
          hmono_st ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
            ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩ hab
        exact lt_asymm hfab hfba
      · exact hanti_st ⟨min_le_right a x, hxy.le.trans (le_max_right b y)⟩
          ⟨(min_le_right a x).trans hxy.le, le_max_right b y⟩ hxy

/-- The union of two order-connected subsets `I, J : Set ℝ` with nonempty intersection is
order-connected. -/
theorem ordConnected_union_of_inter_nonempty {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIJ : (I ∩ J).Nonempty) :
    (I ∪ J).OrdConnected := by
  obtain ⟨c, hcI, hcJ⟩ := hIJ
  refine ⟨fun x hx z hz y hy ↦ ?_⟩
  rcases hx with hxI | hxJ <;> rcases hz with hzI | hzJ
  · exact Or.inl (hI.out hxI hzI hy)
  · rcases le_total y c with hyc | hcy
    · exact Or.inl (hI.out hxI hcI ⟨hy.1, hyc⟩)
    · exact Or.inr (hJ.out hcJ hzJ ⟨hcy, hy.2⟩)
  · rcases le_total y c with hyc | hcy
    · exact Or.inr (hJ.out hxJ hcJ ⟨hy.1, hyc⟩)
    · exact Or.inl (hI.out hcI hzI ⟨hcy, hy.2⟩)
  · exact Or.inr (hJ.out hxJ hzJ hy)

/-- Helper for `continuousOn_union_of_ordConnected_inter_nonempty`: continuity within `I ∪ J` at a
point `x ∈ I`. -/
private theorem continuousWithinAt_union_of_mem_left {f : ℝ → ℝ} {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) {c : ℝ} (hcI : c ∈ I) (hcJ : c ∈ J)
    (hfI : ContinuousOn f I) (hfJ : ContinuousOn f J) {x : ℝ} (hxI : x ∈ I) :
    ContinuousWithinAt f (I ∪ J) x := by
  by_cases hxJ : x ∈ J
  · exact (hfI x hxI).union (hfJ x hxJ)
  · have hxc_ne : x ≠ c := fun h ↦ hxJ (h ▸ hcJ)
    rcases lt_or_gt_of_ne hxc_ne with hxc | hcx
    · have h_inter : (I ∪ J) ∩ Set.Iio c = I ∩ Set.Iio c := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iio]
        refine ⟨fun ⟨hyIJ, hyc⟩ ↦ ⟨?_, hyc⟩, fun ⟨hyI, hyc⟩ ↦ ⟨Or.inl hyI, hyc⟩⟩
        rcases hyIJ with hyI | hyJ
        · exact hyI
        · rcases le_or_gt y x with hyx | hxy
          · exact (hxJ (hJ.out hyJ hcJ ⟨hyx, hxc.le⟩)).elim
          · exact hI.out hxI hcI ⟨hxy.le, hyc.le⟩
      rw [← continuousWithinAt_inter (Iio_mem_nhds hxc), h_inter]
      exact (hfI x hxI).mono Set.inter_subset_left
    · have h_inter : (I ∪ J) ∩ Set.Ioi c = I ∩ Set.Ioi c := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioi]
        refine ⟨fun ⟨hyIJ, hcy⟩ ↦ ⟨?_, hcy⟩, fun ⟨hyI, hcy⟩ ↦ ⟨Or.inl hyI, hcy⟩⟩
        rcases hyIJ with hyI | hyJ
        · exact hyI
        · rcases le_or_gt x y with hxy | hyx
          · exact (hxJ (hJ.out hcJ hyJ ⟨hcx.le, hxy⟩)).elim
          · exact hI.out hcI hxI ⟨hcy.le, hyx.le⟩
      rw [← continuousWithinAt_inter (Ioi_mem_nhds hcx), h_inter]
      exact (hfI x hxI).mono Set.inter_subset_left

/-- Pasting of continuous maps on overlapping intervals: if `I, J : Set ℝ` are order-connected with
`(I ∩ J).Nonempty`, and `f : ℝ → ℝ` is continuous on `I` and continuous on `J`, then `f` is
continuous on `I ∪ J`. -/
theorem continuousOn_union_of_ordConnected_inter_nonempty {f : ℝ → ℝ} {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIJ : (I ∩ J).Nonempty)
    (hfI : ContinuousOn f I) (hfJ : ContinuousOn f J) :
    ContinuousOn f (I ∪ J) := by
  obtain ⟨c, hcI, hcJ⟩ := hIJ
  intro x hx
  rcases hx with hxI | hxJ
  · exact continuousWithinAt_union_of_mem_left hI hJ hcI hcJ hfI hfJ hxI
  · rw [Set.union_comm]
    exact continuousWithinAt_union_of_mem_left hJ hI hcJ hcI hfJ hfI hxJ

/-- Sharpness of `(I ∩ J).Nonempty` in `continuousOn_union_of_ordConnected_inter_nonempty`: even
when `I`, `J`, and `I ∪ J` are all order-connected and `f` is continuous on `I` and on `J`,
disjointness `I ∩ J = ∅` allows `f` to fail to be continuous on `I ∪ J` (witnessed by
`I = (0, 1]`, `J = (1, 2]`, and `f = Set.indicator (1, 2] 1`). -/
theorem exists_ordConnected_union_continuousOn_not_continuousOn_union :
    ∃ (I J : Set ℝ) (f : ℝ → ℝ),
      I.OrdConnected ∧ J.OrdConnected ∧ (I ∪ J).OrdConnected ∧
        ContinuousOn f I ∧ ContinuousOn f J ∧ I ∩ J = ∅ ∧ ¬ ContinuousOn f (I ∪ J) := by
  classical
  refine ⟨Set.Ioc 0 1, Set.Ioc 1 2, Set.indicator (Set.Ioc 1 2) 1,
    Set.ordConnected_Ioc, Set.ordConnected_Ioc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
    exact Set.ordConnected_Ioc
  · refine continuousOn_const.congr fun x hx ↦ Set.indicator_of_notMem ?_ _
    intro hxJ
    linarith [hx.2, hxJ.1]
  · exact (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ Set.indicator_of_mem hx _
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hx1⟩, ⟨h1x, _⟩⟩
    linarith
  · rw [Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
    intro hcont
    have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hwithin : ContinuousWithinAt (Set.indicator (Set.Ioc (1 : ℝ) 2) (1 : ℝ → ℝ))
        (Set.Ioo (1 : ℝ) 2) 1 :=
      (hcont 1 h1_mem).mono fun y hy ↦ ⟨by linarith [hy.1], hy.2.le⟩
    have hf1 : Set.indicator (Set.Ioc (1 : ℝ) 2) (1 : ℝ → ℝ) 1 = 0 :=
      Set.indicator_of_notMem (fun (h : (1 : ℝ) ∈ Set.Ioc 1 2) ↦ lt_irrefl (1 : ℝ) h.1) _
    have htend0 : Filter.Tendsto (Set.indicator (Set.Ioc (1 : ℝ) 2) (1 : ℝ → ℝ))
        (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 0) := by
      simpa only [hf1] using hwithin.tendsto
    have htend1 : Filter.Tendsto (Set.indicator (Set.Ioc (1 : ℝ) 2) (1 : ℝ → ℝ))
        (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_mem : y ∈ Set.Ioc (1 : ℝ) 2 := ⟨hy.1, hy.2.le⟩
      exact (Set.indicator_of_mem hy_mem (1 : ℝ → ℝ)).symm
    have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 1 2)).NeBot :=
      left_nhdsWithin_Ioo_neBot (by norm_num)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend0 htend1
    norm_num at h01

end OrdConnected

section Dichotomy

/-- **Aczél–Zampieri dichotomy for continuous interval involutions**: every continuous involution
`φ` on an order-connected subset `I : Set ℝ` is either the identity on `I` or strictly decreasing
on `I`. -/
theorem IsInvolutionOn.eq_id_or_strictAntiOn {φ : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hcont : ContinuousOn φ I) (hφ : IsInvolutionOn φ I) :
    (∀ x ∈ I, φ x = x) ∨ StrictAntiOn φ I := by
  rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn hI hcont hφ.injOn with hmono | hanti
  · refine Or.inl fun x hx ↦ ?_
    have hφx : φ x ∈ I := hφ.apply_mem hx
    rcases lt_trichotomy (φ x) x with hlt | heq | hgt
    · have hlt' : φ (φ x) < φ x := hmono hφx hx hlt
      rw [hφ.apply_apply hx] at hlt'
      exact (lt_asymm hlt hlt').elim
    · exact heq
    · have hgt' : φ x < φ (φ x) := hmono hx hφx hgt
      rw [hφ.apply_apply hx] at hgt'
      exact (lt_asymm hgt hgt').elim
  · exact Or.inr hanti

/-- The identity map `id : ℝ → ℝ` is an involution on every subset `S : Set ℝ`. -/
theorem isInvolutionOn_id (S : Set ℝ) : IsInvolutionOn id S :=
  ⟨Set.mapsTo_id S, fun _ _ ↦ rfl⟩

/-- For every `c : ℝ`, the affine reflection `x ↦ c - x` is an involution on `Set.univ`. -/
theorem isInvolutionOn_const_sub (c : ℝ) : IsInvolutionOn (fun x ↦ c - x) Set.univ :=
  ⟨Set.mapsTo_univ _ _, fun x _ ↦ by ring⟩

/-- Multiplicative inversion `x ↦ x⁻¹` is an involution on the open half-line `Set.Ioi 0`. -/
theorem isInvolutionOn_inv_Ioi : IsInvolutionOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) :=
  ⟨fun _ hx ↦ inv_pos.mpr hx, fun x _ ↦ inv_inv x⟩

/-- Linear scaling `x ↦ 2 * x` is not an involution on `Set.univ`. -/
theorem not_isInvolutionOn_mul_two_univ : ¬ IsInvolutionOn (fun x : ℝ ↦ 2 * x) Set.univ := by
  intro h
  have h1 := h.apply_apply (Set.mem_univ (1 : ℝ))
  norm_num at h1

/-- Continuity cannot be omitted in `Real.IsInvolutionOn.eq_id_or_strictAntiOn`: the discontinuous
transposition swapping `0` and `1` and fixing all other real numbers is an involution on the
order-connected set `Set.univ` that is neither the identity on `Set.univ` nor strictly decreasing
on `Set.univ`. -/
theorem exists_isInvolutionOn_univ_not_eq_id_not_strictAntiOn :
    ∃ φ : ℝ → ℝ, IsInvolutionOn φ Set.univ ∧ ¬ ContinuousOn φ Set.univ ∧
      ¬ (∀ x ∈ (Set.univ : Set ℝ), φ x = x) ∧ ¬ StrictAntiOn φ Set.univ := by
  classical
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else x
  refine ⟨φ, ⟨Set.mapsTo_univ _ _, fun x _ ↦ ?_⟩, ?_, ?_, ?_⟩
  · by_cases hx0 : x = 0
    · simp [φ, hx0]
    · by_cases hx1 : x = 1
      · simp [φ, hx1]
      · simp [φ, hx0, hx1]
  · intro hcont
    have hc0 : ContinuousWithinAt φ (Set.Ioo 0 1) 0 :=
      (hcont 0 (Set.mem_univ 0)).mono (Set.subset_univ _)
    have hφ0 : φ 0 = 1 := by simp [φ]
    have htend1 : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 1) := by
      simpa only [hφ0] using hc0.tendsto
    have htend0 : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
      have hid_tend : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine hid_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      have hx1 : x ≠ 1 := ne_of_lt hx.2
      simp [φ, hx0, hx1]
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
      left_nhdsWithin_Ioo_neBot zero_lt_one
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 htend0
    norm_num at h10
  · intro hid
    have h0 := hid 0 (Set.mem_univ 0)
    simp [φ] at h0
  · intro hanti
    have hlt := hanti (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num)
    norm_num [φ] at hlt

/-- Every continuous strictly decreasing involution `φ` on a nonempty order-connected subset
`I : Set ℝ` admits a unique fixed point `x₀ ∈ I`. -/
theorem IsInvolutionOn.existsUnique_fixed_of_strictAntiOn {φ : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nonempty) (hcont : ContinuousOn φ I)
    (hanti : StrictAntiOn φ I) (hφ : IsInvolutionOn φ I) :
    ∃! x₀, x₀ ∈ I ∧ φ x₀ = x₀ := by
  obtain ⟨a, ha⟩ := hne
  have hba : φ a ∈ I := hφ.apply_mem ha
  have huIcc_sub : Set.uIcc a (φ a) ⊆ I := hI.uIcc_subset ha hba
  let h : ℝ → ℝ := fun t ↦ φ t - t
  have hh_cont : ContinuousOn h (Set.uIcc a (φ a)) :=
    (hcont.mono huIcc_sub).sub continuousOn_id
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (h a) (h (φ a)) := by
    have hsymm : h (φ a) = -h a := by
      simp only [h, hφ.apply_apply ha]
      ring
    rw [hsymm, Set.mem_uIcc]
    rcases le_total (h a) 0 with hle | hge
    · exact Or.inl ⟨hle, neg_nonneg.mpr hle⟩
    · exact Or.inr ⟨neg_nonpos.mpr hge, hge⟩
  obtain ⟨x₀, hx₀_uIcc, hx₀_zero⟩ := intermediate_value_uIcc hh_cont h0_mem
  refine ⟨x₀, ⟨huIcc_sub hx₀_uIcc, sub_eq_zero.mp hx₀_zero⟩, ?_⟩
  rintro y ⟨hyI, hy_fix⟩
  have hx₀I : x₀ ∈ I := huIcc_sub hx₀_uIcc
  have hx₀_fix : φ x₀ = x₀ := sub_eq_zero.mp hx₀_zero
  rcases lt_trichotomy y x₀ with hlt | heq | hgt
  · have hlt' : x₀ < y := hy_fix ▸ hx₀_fix ▸ hanti hyI hx₀I hlt
    exact (lt_asymm hlt hlt').elim
  · exact heq
  · have hgt' : y < x₀ := hx₀_fix ▸ hy_fix ▸ hanti hx₀I hyI hgt
    exact (lt_asymm hgt hgt').elim

/-- If `φ` is strictly decreasing on `I` and fixes `x₀ ∈ I`, then `x < φ x` for every `x ∈ I`
with `x < x₀`. -/
theorem IsInvolutionOn.lt_apply_of_lt_fixed {φ : ℝ → ℝ} {I : Set ℝ} {x₀ x : ℝ}
    (hanti : StrictAntiOn φ I) (hx₀ : x₀ ∈ I) (hfix : φ x₀ = x₀) (hx : x ∈ I)
    (hlt : x < x₀) : x < φ x :=
  hlt.trans (hfix ▸ hanti hx hx₀ hlt)

/-- If `φ` is strictly decreasing on `I` and fixes `x₀ ∈ I`, then `φ x < x` for every `x ∈ I`
with `x₀ < x`. -/
theorem IsInvolutionOn.apply_lt_of_fixed_lt {φ : ℝ → ℝ} {I : Set ℝ} {x₀ x : ℝ}
    (hanti : StrictAntiOn φ I) (hx₀ : x₀ ∈ I) (hfix : φ x₀ = x₀) (hx : x ∈ I)
    (hlt : x₀ < x) : φ x < x :=
  (hfix ▸ hanti hx₀ hx hlt).trans hlt

end Dichotomy

section Zampieri

/-- **Zampieri's rotated-graph involution** associated with half-width `a : ℝ` and profile
`ψ : ℝ → ℝ`, defined by `x ↦ x - 2 * g⁻¹(x)` where `g(u) = u + ψ(u)` is inverted on `[-a, a]`
via `Function.invFunOn`. -/
noncomputable def zampieriInvolution (a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - 2 * Function.invFunOn (fun u ↦ u + ψ u) (Set.Icc (-a) a) x

/-- Definitional equality for `Real.zampieriInvolution`. -/
theorem zampieriInvolution_def (a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    zampieriInvolution a ψ x =
      x - 2 * Function.invFunOn (fun u ↦ u + ψ u) (Set.Icc (-a) a) x :=
  rfl

/-- For `a ≥ 0` and a continuous even profile `ψ` on `[-a, a]` such that `u ↦ u + ψ u` is strictly
increasing on `[-a, a]`, the image of `[-a, a]` under `u ↦ u + ψ u` is `[-a + ψ a, a + ψ a]`. -/
theorem image_id_add_eq_Icc {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)) :
    (fun u ↦ u + ψ u) '' Set.Icc (-a) a = Set.Icc (-a + ψ a) (a + ψ a) := by
  have hneg_le : -a ≤ a := by linarith
  have hg_cont : ContinuousOn (fun u ↦ u + ψ u) (Set.Icc (-a) a) :=
    continuousOn_id.add hCont
  rw [hg_cont.image_Icc_of_monotoneOn hneg_le hMono.monotoneOn, hEven a ⟨hneg_le, le_rfl⟩]

/-- Evaluation of `Real.zampieriInvolution` along the rotated-graph parametrization `u ↦ u + ψ u`
for `u ∈ [-a, a]`. -/
theorem zampieriInvolution_apply_add {a : ℝ} {ψ : ℝ → ℝ}
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a))
    {u : ℝ} (hu : u ∈ Set.Icc (-a) a) :
    zampieriInvolution a ψ (u + ψ u) = -u + ψ u := by
  rw [zampieriInvolution_def, hMono.injOn.leftInvOn_invFunOn hu]
  ring

/-- For `a ≥ 0` with `u ↦ u + ψ u` strictly increasing on `[-a, a]`, `ψ 0` is a fixed point of
`Real.zampieriInvolution a ψ`. -/
theorem zampieriInvolution_fixed {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 ≤ a)
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)) :
    zampieriInvolution a ψ (ψ 0) = ψ 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, ha⟩
  simpa only [zero_add, neg_zero] using zampieriInvolution_apply_add hMono h0

/-- For `a ≥ 0` and a continuous even profile `ψ` on `[-a, a]` with `u ↦ u + ψ u` strictly
increasing on `[-a, a]`, `Real.zampieriInvolution a ψ` is an involution on
`[-a + ψ a, a + ψ a]`. -/
theorem isInvolutionOn_zampieriInvolution {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)) :
    IsInvolutionOn (zampieriInvolution a ψ) (Set.Icc (-a + ψ a) (a + ψ a)) := by
  have himg := image_id_add_eq_Icc ha hEven hCont hMono
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← himg] at hx ⊢
    rcases hx with ⟨u, hu, rfl⟩
    have hnu : -u ∈ Set.Icc (-a) a := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨-u, hnu, ?_⟩
    dsimp only
    rw [zampieriInvolution_apply_add hMono hu, hEven u hu]
  · rw [← himg] at hx
    rcases hx with ⟨u, hu, rfl⟩
    have hnu : -u ∈ Set.Icc (-a) a := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 : zampieriInvolution a ψ (u + ψ u) = -u + ψ (-u) := by
      rw [zampieriInvolution_apply_add hMono hu, hEven u hu]
    rw [h1, zampieriInvolution_apply_add hMono hnu, neg_neg, hEven u hu]

/-- For `a ≥ 0` and a continuous even profile `ψ` on `[-a, a]` with `u ↦ u + ψ u` strictly
increasing on `[-a, a]`, `Real.zampieriInvolution a ψ` is strictly decreasing on
`[-a + ψ a, a + ψ a]`. -/
theorem strictAntiOn_zampieriInvolution {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)) :
    StrictAntiOn (zampieriInvolution a ψ) (Set.Icc (-a + ψ a) (a + ψ a)) := by
  have himg := image_id_add_eq_Icc ha hEven hCont hMono
  intro x hx y hy hxy
  rw [← himg] at hx hy
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  have huv : u < v := by
    by_contra hnot
    exact not_le_of_gt hxy (hMono.monotoneOn hv hu (le_of_not_gt hnot))
  have hnu : -u ∈ Set.Icc (-a) a := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hnv : -v ∈ Set.Icc (-a) a := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [zampieriInvolution_apply_add hMono hu, zampieriInvolution_apply_add hMono hv,
    ← hEven u hu, ← hEven v hv]
  exact hMono hnv hnu (neg_lt_neg huv)

/-- Continuity of `Function.invFunOn g S` on `K = g '' S` when `S : Set ℝ` is compact and `g` is
continuous and injective on `S`. -/
private theorem continuousOn_invFunOn_of_isCompact {g : ℝ → ℝ} {S K : Set ℝ}
    (hS : IsCompact S) (hg : ContinuousOn g S) (hinj : Set.InjOn g S) (hK : g '' S = K) :
    ContinuousOn (Function.invFunOn g S) K := by
  refine continuousOn_iff_isClosed.mpr fun F hF ↦ ?_
  refine ⟨g '' (S ∩ F),
    ((hS.inter_right hF).image_of_continuousOn (hg.mono Set.inter_subset_left)).isClosed, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨hxF, hxK⟩ ↦ ⟨?_, hxK⟩, fun ⟨⟨y, ⟨hyS, hyF⟩, hyx⟩, hxK⟩ ↦ ⟨?_, hxK⟩⟩
  · have hx_img : ∃ y ∈ S, g y = x := (Set.mem_image g S x).mp (hK ▸ hxK)
    obtain ⟨hyS, hy_eq⟩ := Function.invFunOn_pos hx_img
    exact ⟨Function.invFunOn g S x, ⟨hyS, hxF⟩, hy_eq⟩
  · subst hyx
    rwa [hinj.leftInvOn_invFunOn hyS]

/-- For `a ≥ 0` and a continuous even profile `ψ` on `[-a, a]` with `u ↦ u + ψ u` strictly
increasing on `[-a, a]`, `Real.zampieriInvolution a ψ` is continuous on `[-a + ψ a, a + ψ a]`. -/
theorem continuousOn_zampieriInvolution {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 ≤ a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)) :
    ContinuousOn (zampieriInvolution a ψ) (Set.Icc (-a + ψ a) (a + ψ a)) := by
  have himg := image_id_add_eq_Icc ha hEven hCont hMono
  have hinv : ContinuousOn (Function.invFunOn (fun u ↦ u + ψ u) (Set.Icc (-a) a))
      (Set.Icc (-a + ψ a) (a + ψ a)) :=
    continuousOn_invFunOn_of_isCompact isCompact_Icc (continuousOn_id.add hCont) hMono.injOn himg
  exact continuousOn_id.sub (continuousOn_const.mul hinv)

/-- Sufficient derivative criterion for strict monotonicity of `u ↦ u + ψ u`: if `ψ` is continuous
on `[-a, a]` and differentiable on `(-a, a)` with `|deriv ψ u| < 1` for all `u ∈ (-a, a)`, then
`u ↦ u + ψ u` is strictly increasing on `[-a, a]`. -/
theorem strictMonoOn_id_add_of_abs_deriv_lt_one {a : ℝ} {ψ : ℝ → ℝ}
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hDiff : DifferentiableOn ℝ ψ (Set.Ioo (-a) a))
    (hDeriv : ∀ u ∈ Set.Ioo (-a) a, |deriv ψ u| < 1) :
    StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-a) a) (continuousOn_id.add hCont) ?_
  rw [interior_Icc]
  intro u hu
  have hψu : DifferentiableAt ℝ ψ u := (hDiff u hu).differentiableAt (isOpen_Ioo.mem_nhds hu)
  have hgu : HasDerivAt (fun v ↦ v + ψ v) (1 + deriv ψ u) u :=
    (hasDerivAt_id u).add hψu.hasDerivAt
  rw [hgu.deriv]
  linarith [(abs_lt.mp (hDeriv u hu)).1]

/-- Interior inverse lookup helper for `zampieriInvolution` on `(-a + ψ a, a + ψ a)`. -/
private theorem invFunOn_interior_spec {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 < a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hMono : StrictMonoOn (fun u ↦ u + ψ u) (Set.Icc (-a) a))
    {x : ℝ} (hx : x ∈ Set.Ioo (-a + ψ a) (a + ψ a)) :
    let h := Function.invFunOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)
    h x ∈ Set.Ioo (-a) a ∧ h x + ψ (h x) = x ∧ ContinuousAt h x ∧
      (∀ᶠ y in nhds x, h y + ψ (h y) = y) := by
  intro h
  have hneg_le : -a ≤ a := by linarith
  have hg_cont : ContinuousOn (fun u ↦ u + ψ u) (Set.Icc (-a) a) :=
    continuousOn_id.add hCont
  have himg_cc := image_id_add_eq_Icc ha.le hEven hCont hMono
  have himg_oo : (fun u ↦ u + ψ u) '' Set.Ioo (-a) a = Set.Ioo (-a + ψ a) (a + ψ a) := by
    rw [hg_cont.image_Ioo_of_strictMonoOn hneg_le hMono, hEven a ⟨hneg_le, le_rfl⟩]
  have hx_oo : x ∈ (fun u ↦ u + ψ u) '' Set.Ioo (-a) a := himg_oo.symm ▸ hx
  rcases hx_oo with ⟨u, hu, hux⟩
  have hu_eq : h x = u := by
    rw [← hux]
    exact hMono.injOn.leftInvOn_invFunOn (Set.Ioo_subset_Icc_self hu)
  have h_cont_on : ContinuousOn h (Set.Icc (-a + ψ a) (a + ψ a)) :=
    continuousOn_invFunOn_of_isCompact isCompact_Icc (continuousOn_id.add hCont)
      hMono.injOn himg_cc
  have hK_nhds : Set.Icc (-a + ψ a) (a + ψ a) ∈ nhds x :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self
  refine ⟨hu_eq ▸ hu, hu_eq ▸ hux,
    (h_cont_on x (Set.Ioo_subset_Icc_self hx)).continuousAt hK_nhds, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have hy_cc : ∃ v ∈ Set.Icc (-a) a, v + ψ v = y := by
    rw [← Set.mem_image, himg_cc]
    exact Set.Ioo_subset_Icc_self hy
  exact Function.invFunOn_eq hy_cc

/-- Differentiability of `Real.zampieriInvolution` on the open interval `(-a + ψ a, a + ψ a)` when
`a > 0` and `ψ` is continuous and even on `[-a, a]` and differentiable on `(-a, a)` with
`|deriv ψ u| < 1` on `(-a, a)`. -/
theorem differentiableOn_zampieriInvolution {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 < a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hDiff : DifferentiableOn ℝ ψ (Set.Ioo (-a) a))
    (hDeriv : ∀ u ∈ Set.Ioo (-a) a, |deriv ψ u| < 1) :
    DifferentiableOn ℝ (zampieriInvolution a ψ) (Set.Ioo (-a + ψ a) (a + ψ a)) := by
  have hMono := strictMonoOn_id_add_of_abs_deriv_lt_one hCont hDiff hDeriv
  intro x hx
  obtain ⟨hu_oo, _, h_cont_at, h_ev⟩ := invFunOn_interior_spec ha hEven hCont hMono hx
  set h := Function.invFunOn (fun u ↦ u + ψ u) (Set.Icc (-a) a)
  have hψ_diff : DifferentiableAt ℝ ψ (h x) :=
    (hDiff (h x) hu_oo).differentiableAt (isOpen_Ioo.mem_nhds hu_oo)
  have hg_deriv : HasDerivAt (fun u ↦ u + ψ u) (1 + deriv ψ (h x)) (h x) :=
    (hasDerivAt_id (h x)).add hψ_diff.hasDerivAt
  have hderiv_ne : 1 + deriv ψ (h x) ≠ 0 := by
    linarith [(abs_lt.mp (hDeriv (h x) hu_oo)).1]
  have hh_deriv : HasDerivAt h (1 + deriv ψ (h x))⁻¹ x :=
    hg_deriv.of_local_left_inverse h_cont_at hderiv_ne h_ev
  exact (differentiableAt_id.sub ((differentiableAt_const 2).mul
    hh_deriv.differentiableAt)).differentiableWithinAt

/-- Real-analyticity of `Real.zampieriInvolution` at every point of `(-a + ψ a, a + ψ a)` when
`a > 0` and `ψ` is continuous and even on `[-a, a]` and real-analytic on `(-a, a)` with
`|deriv ψ u| < 1` on `(-a, a)`. -/
theorem analyticAt_zampieriInvolution {a : ℝ} {ψ : ℝ → ℝ} (ha : 0 < a)
    (hEven : ∀ u ∈ Set.Icc (-a) a, ψ (-u) = ψ u)
    (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hAnalytic : ∀ u ∈ Set.Ioo (-a) a, AnalyticAt ℝ ψ u)
    (hDeriv : ∀ u ∈ Set.Ioo (-a) a, |deriv ψ u| < 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (-a + ψ a) (a + ψ a)) :
    AnalyticAt ℝ (zampieriInvolution a ψ) x := by
  have hDiff : DifferentiableOn ℝ ψ (Set.Ioo (-a) a) :=
    fun u hu ↦ (hAnalytic u hu).differentiableAt.differentiableWithinAt
  have hMono := strictMonoOn_id_add_of_abs_deriv_lt_one hCont hDiff hDeriv
  obtain ⟨hu_oo, hg_eq, h_cont_at, h_ev⟩ := invFunOn_interior_spec ha hEven hCont hMono hx
  set g : ℝ → ℝ := fun u ↦ u + ψ u
  set h := Function.invFunOn g (Set.Icc (-a) a)
  have hg_ana : AnalyticAt ℝ g (h x) := analyticAt_id.add (hAnalytic (h x) hu_oo)
  have hg_hasDeriv : HasDerivAt g (1 + deriv ψ (h x)) (h x) :=
    (hasDerivAt_id (h x)).add (hAnalytic (h x) hu_oo).differentiableAt.hasDerivAt
  have hg_deriv_ne : deriv g (h x) ≠ 0 := by
    rw [hg_hasDeriv.deriv]
    linarith [(abs_lt.mp (hDeriv (h x) hu_oo)).1]
  let r := hg_ana.hasStrictDerivAt.localInverse g (deriv g (h x)) (h x) hg_deriv_ne
  have hr_ana : AnalyticAt ℝ r x := by
    simpa only [g, hg_eq] using hg_ana.analyticAt_localInverse hg_deriv_ne
  have hr_left : ∀ᶠ z in nhds (h x), r (g z) = z :=
    HasStrictDerivAt.eventually_left_inverse hg_ana.hasStrictDerivAt hg_deriv_ne
  have hr_comp : ∀ᶠ y in nhds x, r (g (h y)) = h y := h_cont_at.eventually hr_left
  have hh_ana : AnalyticAt ℝ h x := by
    refine hr_ana.congr ?_
    filter_upwards [hr_comp, h_ev] with y hy_comp hy_ev
    rwa [show g (h y) = y from hy_ev] at hy_comp
  exact analyticAt_id.sub (analyticAt_const.mul hh_ana)

/-- Explicit nonlinear benchmark witness: for `a = 1` and the even quadratic profile
`ψ(u) = (1 / 4) * u ^ 2`, Zampieri's rotated-graph construction produces a continuous strictly
decreasing involution on `[-3 / 4, 5 / 4]`. -/
theorem isInvolutionOn_zampieriInvolution_quarter_sq :
    IsInvolutionOn (zampieriInvolution 1 (fun u ↦ (1 / 4 : ℝ) * u ^ 2))
      (Set.Icc (-3 / 4) (5 / 4)) ∧
    StrictAntiOn (zampieriInvolution 1 (fun u ↦ (1 / 4 : ℝ) * u ^ 2))
      (Set.Icc (-3 / 4) (5 / 4)) ∧
    ContinuousOn (zampieriInvolution 1 (fun u ↦ (1 / 4 : ℝ) * u ^ 2))
      (Set.Icc (-3 / 4) (5 / 4)) := by
  let ψ : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * u ^ 2
  have hEven : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ψ (-u) = ψ u := fun u _ ↦ by simp [ψ]
  have hCont : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) := by fun_prop
  have hDiff : DifferentiableOn ℝ ψ (Set.Ioo (-1 : ℝ) 1) := by fun_prop
  have hDeriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, |deriv ψ u| < 1 := by
    intro u hu
    have hd : HasDerivAt ψ ((1 / 2 : ℝ) * u) u := by
      simpa [ψ] using ((hasDerivAt_pow 2 u).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    rw [hd.deriv, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hMono := strictMonoOn_id_add_of_abs_deriv_lt_one hCont hDiff hDeriv
  have hK : Set.Icc (-(1 : ℝ) + ψ 1) (1 + ψ 1) = Set.Icc (-3 / 4) (5 / 4) := by
    norm_num [ψ]
  rw [← hK]
  exact ⟨isInvolutionOn_zampieriInvolution zero_le_one hEven hCont hMono,
    strictAntiOn_zampieriInvolution zero_le_one hEven hCont hMono,
    continuousOn_zampieriInvolution zero_le_one hEven hCont hMono⟩

/-- Joint intended-domain non-vacuity witness for `Real.analyticAt_zampieriInvolution`: for `a = 1`
and `ψ(u) = (1 / 4) * u ^ 2`, Zampieri's involution is real-analytic at every point of
`(-3 / 4, 5 / 4)`. -/
theorem analyticAt_zampieriInvolution_quarter_sq {x : ℝ}
    (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (5 / 4)) :
    AnalyticAt ℝ (zampieriInvolution 1 (fun u ↦ (1 / 4 : ℝ) * u ^ 2)) x := by
  let ψ : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * u ^ 2
  have hEven : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ψ (-u) = ψ u := fun u _ ↦ by simp [ψ]
  have hCont : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) := by fun_prop
  have hAna : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, AnalyticAt ℝ ψ u :=
    fun u _ ↦ analyticAt_const.mul (analyticAt_id.pow 2)
  have hDeriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, |deriv ψ u| < 1 := by
    intro u hu
    have hd : HasDerivAt ψ ((1 / 2 : ℝ) * u) u := by
      simpa [ψ] using ((hasDerivAt_pow 2 u).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    rw [hd.deriv, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hx' : x ∈ Set.Ioo (-(1 : ℝ) + ψ 1) (1 + ψ 1) := by
    convert hx using 2 <;> norm_num [ψ]
  exact analyticAt_zampieriInvolution zero_lt_one hEven hCont hAna hDeriv hx'

end Zampieri

end Real
