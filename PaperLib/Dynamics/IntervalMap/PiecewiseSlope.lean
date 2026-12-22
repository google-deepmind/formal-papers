module

public import PaperLib.Dynamics.IntervalMap.CorrelationDecay
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Piecewise Constant-Slope Maps and Unique ACIPs

Piecewise affine expanding interval maps of constant slope $\gamma > 1$ on $[0, 1)$, closure under
composition, nonsingularity under pushforward of Lebesgue-absolutely continuous measures, and
existence and uniqueness of the absolutely continuous invariant Borel probability measure (ACIP) for
topologically exact piecewise constant-slope maps via the Ruelle–Perron–Frobenius spectral gap.

## Main declarations

- `Dynamics.IsPiecewiseSlopeWith`, `Dynamics.isPiecewiseSlopeWith_def`,
  `Dynamics.isPiecewiseSlopeWith_iff`.
- `Dynamics.IsPiecewiseSlopeWith.isPiecewiseMonotoneWith`,
  `Dynamics.IsPiecewiseSlopeWith.isUniformlyExpandingWith`,
  `Dynamics.isPiecewiseSlopeWith_betaMap`, `Dynamics.IsPiecewiseSlopeWith.comp`.
- `Dynamics.IsPiecewiseSlopeWith.absolutelyContinuous_map`,
  `Dynamics.IsPiecewiseSlopeWith.existsUnique_acip`.

## References

* Karma Dajani, Niels Langeveld, *Coincidence of invariant measure for the alternate base
  transformations*, arXiv:2603.12877 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

section PiecewiseSlopeAndACIP

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- Predicate asserting that $T : \mathbb{R} \to \mathbb{R}$ maps $[0, 1)$ into $[0, 1)$ and is
piecewise affine of constant expanding slope $\gamma > 1$ with respect to breakpoints
$0 = b_0 < \dots < b_N = 1$ ($N \ge 1$). -/
def IsPiecewiseSlopeWith (T : ℝ → ℝ) (γ : ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) : Prop :=
  0 < N ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ StrictMono b ∧ 1 < γ ∧
    Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
    ∀ i : Fin N, ∃ c : ℝ, ∀ x ∈ branchAtom b i, T x = γ * x - c

lemma isPiecewiseSlopeWith_def (T : ℝ → ℝ) (γ : ℝ) {N : ℕ} (b : Fin (N + 1) → ℝ) :
    IsPiecewiseSlopeWith T γ b =
      (0 < N ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ StrictMono b ∧ 1 < γ ∧
        Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
        ∀ i : Fin N, ∃ c : ℝ, ∀ x ∈ branchAtom b i, T x = γ * x - c) := rfl

@[simp, grind =]
lemma isPiecewiseSlopeWith_iff {T : ℝ → ℝ} {γ : ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} :
    IsPiecewiseSlopeWith T γ b ↔
      0 < N ∧ b 0 = 0 ∧ b (Fin.last N) = 1 ∧ StrictMono b ∧ 1 < γ ∧
        Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico 0 1) ∧
        ∀ i : Fin N, ∃ c : ℝ, ∀ x ∈ branchAtom b i, T x = γ * x - c := Iff.rfl

namespace IsPiecewiseSlopeWith

variable {T : ℝ → ℝ} {γ : ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}

lemma numBranches_pos (hs : IsPiecewiseSlopeWith T γ b) : 0 < N := hs.1

lemma breakpoint_zero (hs : IsPiecewiseSlopeWith T γ b) : b 0 = 0 := hs.2.1

lemma breakpoint_last (hs : IsPiecewiseSlopeWith T γ b) : b (Fin.last N) = 1 := hs.2.2.1

lemma strictMono_breakpoint (hs : IsPiecewiseSlopeWith T γ b) : StrictMono b := hs.2.2.2.1

lemma one_lt_slope (hs : IsPiecewiseSlopeWith T γ b) : 1 < γ := hs.2.2.2.2.1

lemma slope_pos (hs : IsPiecewiseSlopeWith T γ b) : 0 < γ := zero_lt_one.trans hs.one_lt_slope

lemma mapsTo_Ico (hs : IsPiecewiseSlopeWith T γ b) : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) :=
  hs.2.2.2.2.2.1

lemma exists_affine_on_branchAtom (hs : IsPiecewiseSlopeWith T γ b) (i : Fin N) :
    ∃ c : ℝ, ∀ x ∈ branchAtom b i, T x = γ * x - c := hs.2.2.2.2.2.2 i

/-- Every piecewise constant-slope expanding map is piecewise strictly monotone on $[0, 1)$. -/
theorem isPiecewiseMonotoneWith (hs : IsPiecewiseSlopeWith T γ b) :
    IsPiecewiseMonotoneWith T b := by
  refine isPiecewiseMonotoneWith_iff.mpr
    ⟨hs.numBranches_pos, hs.breakpoint_zero, hs.breakpoint_last, hs.strictMono_breakpoint,
      hs.mapsTo_Ico, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hs.exists_affine_on_branchAtom i
    exact (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦
      hc x (openBranch_subset_branchAtom b i hx)
  · obtain ⟨c, hc⟩ := hs.exists_affine_on_branchAtom i
    refine Or.inl fun x hx y hy hxy ↦ ?_
    rw [hc x (openBranch_subset_branchAtom b i hx),
      hc y (openBranch_subset_branchAtom b i hy)]
    linarith [mul_lt_mul_of_pos_left hxy hs.slope_pos]

/-- Every piecewise constant-slope expanding map is uniformly expanding on $[0, 1)$ at rate
$\gamma > 1$. -/
theorem isUniformlyExpandingWith (hs : IsPiecewiseSlopeWith T γ b) :
    IsUniformlyExpandingWith T b γ := by
  refine isUniformlyExpandingWith_iff.mpr ⟨hs.isPiecewiseMonotoneWith, hs.one_lt_slope,
    fun i x hx y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := hs.exists_affine_on_branchAtom i
  rw [hc x (openBranch_subset_branchAtom b i hx), hc y (openBranch_subset_branchAtom b i hy),
    show γ * x - c - (γ * y - c) = γ * (x - y) by ring, abs_mul, abs_of_pos hs.slope_pos]

end IsPiecewiseSlopeWith

/-- For every $\beta > 1$, `betaMap β` is piecewise affine of constant slope $\beta$ on $[0, 1)$
with respect to `betaBreakpoint β`. -/
theorem isPiecewiseSlopeWith_betaMap {β : ℝ} (hβ : 1 < β) :
    IsPiecewiseSlopeWith (betaMap β) β (betaBreakpoint β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hpm := isPiecewiseMonotoneWith_betaMap hβ0
  refine isPiecewiseSlopeWith_iff.mpr
    ⟨hpm.numBranches_pos, hpm.breakpoint_zero, hpm.breakpoint_last, hpm.strictMono_breakpoint,
      hβ, mapsTo_betaMap_Ico β, fun i ↦ ⟨(i.val : ℝ), fun x hx ↦ ?_⟩⟩
  exact betaMap_eq_on_betaBranch β i.val ((branchAtom_betaBreakpoint hβ0 i).subset hx)

/-- Composition of two piecewise constant-slope expanding maps is again piecewise constant-slope
expanding with the product slope $\gamma_1 \gamma_2$. -/
theorem IsPiecewiseSlopeWith.comp {T₁ T₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ} {N₁ N₂ : ℕ}
    {b₁ : Fin (N₁ + 1) → ℝ} {b₂ : Fin (N₂ + 1) → ℝ}
    (hs₁ : IsPiecewiseSlopeWith T₁ γ₁ b₁) (hs₂ : IsPiecewiseSlopeWith T₂ γ₂ b₂) :
    ∃ (M : ℕ) (b : Fin (M + 1) → ℝ), IsPiecewiseSlopeWith (T₁ ∘ T₂) (γ₁ * γ₂) b := by
  classical
  choose c₂ hc₂ using hs₂.exists_affine_on_branchAtom
  let F : Finset ℝ :=
    (Finset.univ.image b₂) ∪
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin N₂ × Fin (N₁ + 1))).image
        fun p ↦ (b₁ p.2 + c₂ p.1) / γ₂).filter (· ∈ Icc (0 : ℝ) 1)
  have h0F : (0 : ℝ) ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hs₂.breakpoint_zero⟩)
  have h1F : (1 : ℝ) ∈ F := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last N₂, Finset.mem_univ _, hs₂.breakpoint_last⟩)
  have hcard : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨0, h0F, 1, h1F, by norm_num⟩
  let M : ℕ := F.card - 1
  let e : Fin (M + 1) ≃o F := F.orderIsoOfFin (by omega)
  let b : Fin (M + 1) → ℝ := fun k ↦ (e k : ℝ)
  have hF_mem : ∀ x ∈ F, x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hL | hR
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hL
      exact hs₂.isPiecewiseMonotoneWith.breakpoint_mem_Icc j
    · exact (Finset.mem_filter.mp hR).2
  have hb0 : b 0 = 0 := le_antisymm
    ((Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le (e.symm ⟨0, h0F⟩)))).trans_eq (by simp))
    (hF_mem _ (e 0).property).1
  have hbM : b (Fin.last M) = 1 := le_antisymm (hF_mem _ (e (Fin.last M)).property).2
    ((by simp : (1 : ℝ) = e (e.symm ⟨1, h1F⟩)).trans_le
      (Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last _))))
  have hb_mono : StrictMono b := fun _ _ h ↦ Subtype.coe_lt_coe.mpr (e.strictMono h)
  have hb_Ico : ∀ k : Fin M, b k.castSucc ∈ Ico (0 : ℝ) 1 := fun k ↦
    ⟨(hF_mem _ (e k.castSucc).property).1, hbM ▸ hb_mono (Fin.castSucc_lt_last k)⟩
  have hprod_gt : 1 < γ₁ * γ₂ :=
    one_lt_mul_of_le_of_lt hs₁.one_lt_slope.le hs₂.one_lt_slope
  refine ⟨M, b, by omega, hb0, hbM, hb_mono, hprod_gt,
    hs₁.mapsTo_Ico.comp hs₂.mapsTo_Ico, fun k ↦ ?_⟩
  obtain ⟨i, hi_mem⟩ := mem_iUnion.mp
    (hs₂.isPiecewiseMonotoneWith.iUnion_branchAtom.symm ▸ hb_Ico k)
  have hsub₂ : branchAtom b k ⊆ branchAtom b₂ i := by
    refine Ico_subset_Ico (mem_branchAtom_iff.mp hi_mem).1 ?_
    by_contra hgt
    push Not at hgt
    have hi_F : b₂ i.succ ∈ F := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
    let r : Fin (M + 1) := e.symm ⟨b₂ i.succ, hi_F⟩
    have hbr : b r = b₂ i.succ := by simp [b, r]
    have hk_lt_r : k.castSucc < r :=
      hb_mono.lt_iff_lt.mp (hbr ▸ (mem_branchAtom_iff.mp hi_mem).2)
    have hr_lt_succ : r < k.succ := hb_mono.lt_iff_lt.mp (hbr ▸ hgt)
    have h1 : k.val < r.val := hk_lt_r
    have h2 : r.val < k.val + 1 := hr_lt_succ
    omega
  have hT₂_lo : 0 ≤ γ₂ * b k.castSucc - c₂ i :=
    (hs₂.mapsTo_Ico (hb_Ico k)).1.trans_eq (hc₂ i (b k.castSucc) hi_mem)
  have hT₂_hi : γ₂ * b k.succ - c₂ i ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlo_lt : γ₂ * b k.castSucc - c₂ i < 1 := by
      rw [← hc₂ i (b k.castSucc) hi_mem]; exact (hs₂.mapsTo_Ico (hb_Ico k)).2
    have hy_mem : (1 + c₂ i) / γ₂ ∈ Ioo (b k.castSucc) (b k.succ) :=
      ⟨(lt_div_iff₀' hs₂.slope_pos).mpr (by linarith),
        (div_lt_iff₀' hs₂.slope_pos).mpr (by linarith)⟩
    have hy_Icc : (1 + c₂ i) / γ₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨(hb_Ico k).1.trans hy_mem.1.le, hy_mem.2.le.trans (hF_mem _ (e k.succ).property).2⟩
    have hy_F : (1 + c₂ i) / γ₂ ∈ F := Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i, Fin.last N₁), Finset.mem_univ _,
        by simp [hs₁.breakpoint_last]⟩, hy_Icc⟩)
    let r : Fin (M + 1) := e.symm ⟨(1 + c₂ i) / γ₂, hy_F⟩
    have hbr : b r = (1 + c₂ i) / γ₂ := by simp [b, r]
    have hk_lt_r : k.castSucc < r := hb_mono.lt_iff_lt.mp (hbr ▸ hy_mem.1)
    have hr_lt_succ : r < k.succ := hb_mono.lt_iff_lt.mp (hbr ▸ hy_mem.2)
    have h1 : k.val < r.val := hk_lt_r
    have h2 : r.val < k.val + 1 := hr_lt_succ
    omega
  have hT₂_atom : γ₂ * b k.castSucc - c₂ i ∈ Ico (0 : ℝ) 1 :=
    (hc₂ i (b k.castSucc) hi_mem) ▸ hs₂.mapsTo_Ico (hb_Ico k)
  obtain ⟨j, hj_mem⟩ := mem_iUnion.mp
    (hs₁.isPiecewiseMonotoneWith.iUnion_branchAtom.symm ▸ hT₂_atom)
  have hsub₁ : MapsTo T₂ (branchAtom b k) (branchAtom b₁ j) := fun x hx ↦ by
    have hx_sub := hsub₂ hx
    have hx' := mem_branchAtom_iff.mp hx
    have hj_lo : b₁ j.castSucc ≤ T₂ x := by
      rw [hc₂ i x hx_sub]
      exact (mem_branchAtom_iff.mp hj_mem).1.trans (by
        linarith [mul_le_mul_of_nonneg_left hx'.1 hs₂.slope_pos.le])
    have hj_hi : T₂ x < b₁ j.succ := by
      rw [hc₂ i x hx_sub]
      by_contra hge
      push Not at hge
      have h_eq_lt : γ₂ * x - c₂ i < γ₂ * b k.succ - c₂ i :=
        by linarith [mul_lt_mul_of_pos_left hx'.2 hs₂.slope_pos]
      have hy_mem : (b₁ j.succ + c₂ i) / γ₂ ∈ Ioo (b k.castSucc) (b k.succ) :=
        ⟨(lt_div_iff₀' hs₂.slope_pos).mpr
            (by linarith [(mem_branchAtom_iff.mp hj_mem).2]),
          (div_lt_iff₀' hs₂.slope_pos).mpr (by linarith)⟩
      have hy_Icc : (b₁ j.succ + c₂ i) / γ₂ ∈ Icc (0 : ℝ) 1 :=
        ⟨(hb_Ico k).1.trans hy_mem.1.le, hy_mem.2.le.trans (hF_mem _ (e k.succ).property).2⟩
      have hy_F : (b₁ j.succ + c₂ i) / γ₂ ∈ F := Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, j.succ), Finset.mem_univ _, rfl⟩, hy_Icc⟩)
      let r : Fin (M + 1) := e.symm ⟨(b₁ j.succ + c₂ i) / γ₂, hy_F⟩
      have hbr : b r = (b₁ j.succ + c₂ i) / γ₂ := by simp [b, r]
      have hk_lt_r : k.castSucc < r := hb_mono.lt_iff_lt.mp (hbr ▸ hy_mem.1)
      have hr_lt_succ : r < k.succ := hb_mono.lt_iff_lt.mp (hbr ▸ hy_mem.2)
      have h1 : k.val < r.val := hk_lt_r
      have h2 : r.val < k.val + 1 := hr_lt_succ
      omega
    exact mem_branchAtom_iff.mpr ⟨hj_lo, hj_hi⟩
  obtain ⟨c₁, hc₁⟩ := hs₁.exists_affine_on_branchAtom j
  refine ⟨γ₁ * c₂ i + c₁, fun x hx ↦ ?_⟩
  rw [Function.comp_apply, hc₁ (T₂ x) (hsub₁ hx), hc₂ i x (hsub₂ hx)]
  ring

/-- Every piecewise constant-slope expanding map preserves absolute continuity under pushforward of
measures supported on $[0, 1)$. -/
theorem IsPiecewiseSlopeWith.absolutelyContinuous_map {T : ℝ → ℝ} {γ : ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hs : IsPiecewiseSlopeWith T γ b) {μ : Measure ℝ}
    (hμ : μ ≪ volume) (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0) :
    μ.map T ≪ volume := by
  let T₀ : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator T
  have hT₀_meas : Measurable T₀ := hs.isPiecewiseMonotoneWith.measurable_indicator_Ico
  have hT_ae : T =ᵐ[μ] T₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hsupp
    intro hxI
    exact hx (indicator_of_mem hxI T).symm
  rw [Measure.map_congr hT_ae]
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
  rw [Measure.map_apply hT₀_meas hA]
  have hpre_eq : T₀ ⁻¹' A = ((T₀ ⁻¹' A) ∩ Ico 0 1) ∪ ((T₀ ⁻¹' A) ∩ (Ico (0 : ℝ) 1)ᶜ) := by
    ext x; by_cases hx : x ∈ Ico (0 : ℝ) 1 <;> simp
  rw [hpre_eq]
  refine measure_union_null ?_ (measure_mono_null inter_subset_right hsupp)
  have hcover : (T₀ ⁻¹' A) ∩ Ico (0 : ℝ) 1 ⊆
      ⋃ i : Fin N, (T₀ ⁻¹' A) ∩ branchAtom b i := fun x ⟨hxA, hxI⟩ ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hs.isPiecewiseMonotoneWith.iUnion_branchAtom.symm ▸ hxI)
    exact mem_iUnion.mpr ⟨i, hxA, hxi⟩
  refine measure_mono_null hcover (measure_iUnion_null fun i ↦ ?_)
  obtain ⟨c, hc⟩ := hs.exists_affine_on_branchAtom i
  have hsub : (T₀ ⁻¹' A) ∩ branchAtom b i ⊆ (fun x : ℝ ↦ γ * x - c) ⁻¹' A := fun x ⟨hxA, hxi⟩ ↦ by
    have hxI : x ∈ Ico (0 : ℝ) 1 := hs.isPiecewiseMonotoneWith.branchAtom_subset_Ico i hxi
    change (Ico (0 : ℝ) 1).indicator T x ∈ A at hxA
    rwa [indicator_of_mem hxI, hc x hxi] at hxA
  refine measure_mono_null hsub (hμ ?_)
  have hpre_aff : (fun x : ℝ ↦ γ * x - c) ⁻¹' A =
      (fun x : ℝ ↦ γ * x) ⁻¹' ((fun y : ℝ ↦ y - c) ⁻¹' A) := by
    ext x; rfl
  rw [hpre_aff, Real.volume_preimage_mul_left hs.slope_pos.ne']
  have hshift : volume ((fun y : ℝ ↦ y - c) ⁻¹' A) = volume A := by
    simp [sub_eq_add_neg]
  rw [hshift, hvol, mul_zero]

private lemma measure_eq_of_forall_bv_integral_eq_ico {μ₁ μ₂ : Measure Ico01}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : BV01, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ := by
  have hlift : liftIcoMeasure μ₁ = liftIcoMeasure μ₂ := by
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₁)
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₂)
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    let χ : Ico01 → ℝ := (Subtype.val ⁻¹' Iic t).indicator 1
    have hanti : Antitone χ := fun x y hxy ↦ by
      dsimp only [χ]; by_cases hy : y ∈ Subtype.val ⁻¹' Iic t
      · simp [hy, show x ∈ Subtype.val ⁻¹' Iic t from le_trans (Subtype.coe_le_coe.mpr hxy) hy]
      · rw [indicator_of_notMem hy]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [χ]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hbv : BoundedVariationOn χ univ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
      have hstep : ∀ i ∈ Finset.range n,
          edist (χ (u (i + 1))) (χ (u i)) = ENNReal.ofReal (χ (u i) - χ (u (i + 1))) :=
        fun i _ ↦ by
          rw [edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hanti (hu (Nat.le_succ i))))]
      rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hanti (hu (Nat.le_succ i))), Finset.sum_range_sub' (fun i ↦ χ (u i)),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hχ_mem (u 0)).2, (hχ_mem (u n)).1])
    have heq := h ⟨χ, hbv⟩
    change ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₁ =
      ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₂ at heq
    rw [integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      Measure.real, Measure.real] at heq
    rw [liftIcoMeasure_apply _ measurableSet_Iic, liftIcoMeasure_apply _ measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp heq
  rw [← restrictIcoMeasure_liftIcoMeasure μ₁, ← restrictIcoMeasure_liftIcoMeasure μ₂, hlift]

private lemma ergodic_of_bv_decay {T : ℝ → ℝ} {m : Measure Ico01} [IsProbabilityMeasure m]
    (hm_mp : MeasurePreserving (restrictIcoMap T) m m)
    {C : ℝ} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hdec : ∀ (u : BV01) (g : Ico01 → ℝ), Integrable g m → ∀ n : ℕ,
      |∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g x ∂m)| ≤
        C * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂m) :
    Ergodic (restrictIcoMap T) m := by
  refine Ergodic.of_preimage_eq hm_mp fun s hs_meas hs_inv ↦ ?_
  have hint_eq : ∀ u : BV01, ∫ x, u x * s.indicator 1 x ∂m =
      (∫ x, u x ∂m) * ∫ x, s.indicator 1 x ∂m := fun u ↦ by
    have hcomp : ∀ n x, s.indicator (1 : Ico01 → ℝ) (((restrictIcoMap T)^[n]) x) =
        s.indicator 1 x := fun n x ↦ by
      have hpre : (restrictIcoMap T)^[n] ⁻¹' s = s := by
        induction n with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ', preimage_comp, hs_inv, ih]
      by_cases hx : x ∈ s
      · have hxn : (restrictIcoMap T)^[n] x ∈ s := by rwa [← mem_preimage, hpre]
        simp [hx, hxn]
      · have hxn : (restrictIcoMap T)^[n] x ∉ s := by rwa [← mem_preimage, hpre]
        simp [hx, hxn]
    have hbound : ∀ n : ℕ, |∫ x, u x * s.indicator 1 x ∂m -
        (∫ x, u x ∂m) * ∫ x, s.indicator 1 x ∂m| ≤
        C * ρ ^ n * ‖u‖ * ∫ x, |s.indicator (1 : Ico01 → ℝ) x| ∂m := fun n ↦ by
      have hn := hdec u (s.indicator 1) ((integrable_const (1 : ℝ)).indicator hs_meas) n
      simpa only [hcomp n] using hn
    have htend : Tendsto (fun n : ℕ ↦ C * ρ ^ n * ‖u‖ *
        ∫ x, |s.indicator (1 : Ico01 → ℝ) x| ∂m) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (((tendsto_const_nhds (x := C)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2)).mul_const ‖u‖).mul_const _
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound)))
  have hms : m.restrict s = m s • m := by
    let c : ℝ := m.real s
    by_cases hc : c = 0
    · have hms0 : m s = 0 := by
        simpa [c, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top m s] using hc
      simp [hms0, Measure.restrict_eq_zero.mpr hms0]
    · have hc_pos : 0 < c := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc)
      let m₁ : Measure Ico01 := (ENNReal.ofReal c)⁻¹ • m.restrict s
      have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
        rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
          ← ENNReal.ofReal_toReal (measure_ne_top m s), show (m s).toReal = c from rfl]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top⟩
      have hm₁_eq : m₁ = m := measure_eq_of_forall_bv_integral_eq_ico fun u ↦ by
        have h1 := hint_eq u
        rw [integral_indicator_one hs_meas, ← show c = m.real s from rfl,
          show ∫ x, u x * s.indicator 1 x ∂m = ∫ x in s, u x ∂m from by
            rw [← integral_indicator hs_meas]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ s <;> simp [hx])] at h1
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hc_pos.le, h1, mul_comm, mul_inv_cancel_right₀ hc]
      have hsm_eq : m s = ENNReal.ofReal c := (ENNReal.ofReal_toReal (measure_ne_top m s)).symm
      rw [hsm_eq]
      calc m.restrict s
          = ENNReal.ofReal c • m₁ := by
              dsimp only [m₁]
              rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne'
                ENNReal.ofReal_ne_top, one_smul]
        _ = ENNReal.ofReal c • m := by rw [hm₁_eq]
  have hprod : m s * m sᶜ = 0 := by
    have h0 : (m.restrict s) sᶜ = 0 := by simp [Measure.restrict_apply hs_meas.compl]
    have h1 := congr_arg (fun ν : Measure Ico01 ↦ ν sᶜ) hms
    simpa [h0] using h1
  rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp hprod with hs0 | hsc0
  · exact Or.inl (ae_eq_empty.mpr hs0)
  · exact Or.inr (ae_eq_univ.mpr hsc0)

private lemma liftIcoMeasure_restrictIcoMeasure_volume' :
    liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) =
      (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]

private lemma setIntegral_branchAtom_constSlope {T : ℝ → ℝ} {γ : ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hs : IsPiecewiseSlopeWith T γ b) (i : Fin N) (w : ℝ → ℝ) :
    ∫ z in T '' branchAtom b i, γ⁻¹ * w ((z + (hs.exists_affine_on_branchAtom i).choose) / γ) =
      ∫ y in branchAtom b i, w y := by
  let c : ℝ := (hs.exists_affine_on_branchAtom i).choose
  have hc : ∀ x ∈ branchAtom b i, T x = γ * x - c :=
    (hs.exists_affine_on_branchAtom i).choose_spec
  have hγ : 0 < γ := hs.slope_pos
  have himg : T '' branchAtom b i =
      Ico (γ * b i.castSucc - c) (γ * b i.succ - c) := by
    ext z; refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rw [← hxz, hc x hx]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (mem_branchAtom_iff.mp hx).1 hγ.le],
        by linarith [mul_lt_mul_of_pos_left (mem_branchAtom_iff.mp hx).2 hγ]⟩
    · refine ⟨(z + c) / γ, ⟨(le_div_iff₀' hγ).mpr (by linarith [hz.1]),
        (div_lt_iff₀' hγ).mpr (by linarith [hz.2])⟩, ?_⟩
      rw [hc _ ⟨(le_div_iff₀' hγ).mpr (by linarith [hz.1]),
        (div_lt_iff₀' hγ).mpr (by linarith [hz.2])⟩, mul_div_cancel₀ _ hγ.ne', add_sub_cancel_right]
  let g : ℝ → ℝ := (branchAtom b i).indicator w
  have hcongr : EqOn (fun z ↦ γ⁻¹ * w ((z + c) / γ)) (fun z ↦ γ⁻¹ * g ((z + c) / γ))
      (T '' branchAtom b i) := fun z hz ↦ by
    rw [himg] at hz
    have hm : (z + c) / γ ∈ branchAtom b i :=
      ⟨(le_div_iff₀' hγ).mpr (by linarith [hz.1]), (div_lt_iff₀' hγ).mpr (by linarith [hz.2])⟩
    simp [g, hm]
  have hcompl : ∀ z ∉ T '' branchAtom b i, γ⁻¹ * g ((z + c) / γ) = 0 := fun z hz ↦ by
    rw [himg] at hz
    have hn : (z + c) / γ ∉ branchAtom b i := fun hm ↦
      hz ⟨by linarith [(le_div_iff₀' hγ).mp hm.1], by linarith [(div_lt_iff₀' hγ).mp hm.2]⟩
    simp [g, hn]
  rw [setIntegral_congr_fun (himg.symm ▸ measurableSet_Ico) hcongr,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_const_mul,
    integral_add_right_eq_self (fun u ↦ g (u / γ)) c,
    Measure.integral_comp_div g γ, abs_of_pos hγ, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hγ.ne', one_mul]
  change ∫ y : ℝ, (branchAtom b i).indicator w y = _
  rw [integral_indicator (by rw [branchAtom_def]; exact measurableSet_Ico)]

private lemma intervalTransferOp_constSlope_eq {T : ℝ → ℝ} {γ : ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hs : IsPiecewiseSlopeWith T γ b) (w : ℝ → ℝ) (x : ℝ) :
    intervalTransferOp T (fun _ ↦ -Real.log γ) w x =
      ∑ i : Fin N, (T '' branchAtom b i).indicator
        (fun z ↦ γ⁻¹ * w ((z + (hs.exists_affine_on_branchAtom i).choose) / γ)) x := by
  classical
  have hγ : 0 < γ := hs.slope_pos
  have hpm := hs.isPiecewiseMonotoneWith
  let g : Fin N → ℝ := fun i ↦ (x + (hs.exists_affine_on_branchAtom i).choose) / γ
  let A : Finset (Fin N) := Finset.univ.filter fun i ↦ x ∈ T '' branchAtom b i
  have hset : (hpm.finite_preimage_Ico x).toFinset = A.image g := by
    ext y
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, A]
    refine ⟨fun ⟨hyI, hyx⟩ ↦ ?_, fun ⟨i, hxi, hy⟩ ↦ ?_⟩
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp (hpm.iUnion_branchAtom.symm ▸ hyI)
      have hc := (hs.exists_affine_on_branchAtom i).choose_spec y hyi
      refine ⟨i, ⟨y, hyi, hyx⟩, ?_⟩
      dsimp only [g]; rw [← hyx, hc]; field_simp [hγ.ne']; ring
    · subst hy
      obtain ⟨y', hy', hy'x⟩ := hxi
      have hc := (hs.exists_affine_on_branchAtom i).choose_spec y' hy'
      have hy'eq : y' = g i := by dsimp only [g]; rw [← hy'x, hc]; field_simp [hγ.ne']; ring
      exact ⟨hpm.branchAtom_subset_Ico i (hy'eq ▸ hy'), hy'eq ▸ hy'x⟩
  have hinj : Set.InjOn g (A : Set (Fin N)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    obtain ⟨y₁, hy₁, hy₁x⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨y₂, hy₂, hy₂x⟩ := (Finset.mem_filter.mp hi₂).2
    have h1 : y₁ = g i₁ := by
      dsimp only [g]; rw [← hy₁x, (hs.exists_affine_on_branchAtom i₁).choose_spec y₁ hy₁]
      field_simp [hγ.ne']; ring
    have h2 : y₂ = g i₂ := by
      dsimp only [g]; rw [← hy₂x, (hs.exists_affine_on_branchAtom i₂).choose_spec y₂ hy₂]
      field_simp [hγ.ne']; ring
    have hmem : g i₁ ∈ branchAtom b i₁ ∩ branchAtom b i₂ := ⟨h1 ▸ hy₁, heq ▸ h2 ▸ hy₂⟩
    by_contra hne
    exact disjoint_left.mp (hpm.pairwise_disjoint_branchAtom hne) hmem.1 hmem.2
  rw [intervalTransferOp_def, finsum_mem_eq_finite_toFinset_sum _ (hpm.finite_preimage_Ico x),
    hset, Finset.sum_image hinj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ T '' branchAtom b i
  · simp [hx, Real.exp_neg, Real.exp_log hγ, g]
  · simp [hx]

/-- **Unique ACIP Existence for Topologically Exact Piecewise Constant-Slope Maps**: any map
$T : \mathbb{R} \to \mathbb{R}$ satisfying `IsPiecewiseSlopeWith T γ b`, topological exactness on
$[0, 1)$, Borel measurability, and $T(\mathbb{R}) \subseteq [0, 1)$ admits a unique Borel
probability measure $\mu$ on $\mathbb{R}$ that is $T$-invariant and absolutely continuous with
respect to Lebesgue measure. -/
theorem IsPiecewiseSlopeWith.existsUnique_acip {T : ℝ → ℝ} {γ : ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hs : IsPiecewiseSlopeWith T γ b)
    (hex : IsTopologicallyExactOn T (Set.Ico 0 1)) (hT_meas : Measurable T)
    (hT_range : ∀ x : ℝ, T x ∈ Set.Ico 0 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ μ ≪ volume := by
  have hγ : 0 < γ := hs.slope_pos
  have hpm := hs.isPiecewiseMonotoneWith
  let φ : ℝ → ℝ := fun _ ↦ -Real.log γ
  have hφ_cont : ContinuousOn φ (Ico (0 : ℝ) 1) := continuousOn_const
  have hφ_bv : BoundedVariationOn φ (Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, eVariationOn.constant_on (subsingleton_of_forall_eq (-Real.log γ)
      (by rintro _ ⟨_, _, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  let leb : Measure Ico01 := restrictIcoMeasure (volume : Measure ℝ)
  have _ : IsProbabilityMeasure leb := isProbabilityMeasure_restrictIcoMeasure_volume
  have hleb_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp T φ w x.val ∂leb = 1 * ∫ x : Ico01, w x.val ∂leb := by
    rintro w hw ⟨C, hC⟩
    have hL_meas : Measurable (intervalTransferOp T φ w) :=
      hpm.measurable_intervalTransferOp measurable_const hw
    have hL_eq : ∫ x : Ico01, intervalTransferOp T φ w x.val ∂leb =
        ∫ x in Ico (0 : ℝ) 1, intervalTransferOp T φ w x := by
      rw [← integral_liftIcoMeasure (hL_meas.indicator measurableSet_Ico),
        liftIcoMeasure_restrictIcoMeasure_volume']
    have hR_eq : ∫ x : Ico01, w x.val ∂leb = ∫ x in Ico (0 : ℝ) 1, w x := by
      rw [← integral_liftIcoMeasure (hw.indicator measurableSet_Ico),
        liftIcoMeasure_restrictIcoMeasure_volume']
    rw [one_mul, hL_eq, hR_eq]
    have hw_int : IntegrableOn w (Ico (0 : ℝ) 1) volume :=
      Integrable.of_bound hw.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hC x hx))
    have hcongr : EqOn (intervalTransferOp T φ w) (fun x ↦ ∑ i : Fin N,
        (T '' branchAtom b i).indicator
          (fun z ↦ γ⁻¹ * w ((z + (hs.exists_affine_on_branchAtom i).choose) / γ)) x)
        (Ico (0 : ℝ) 1) := fun x _ ↦ intervalTransferOp_constSlope_eq hs w x
    have himg_meas : ∀ i : Fin N, MeasurableSet (T '' branchAtom b i) := fun i ↦ by
      let c := (hs.exists_affine_on_branchAtom i).choose
      have himg : T '' branchAtom b i = Ico (γ * b i.castSucc - c) (γ * b i.succ - c) := by
        ext z; refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ?_⟩
        · rw [← hyz, (hs.exists_affine_on_branchAtom i).choose_spec y hy]
          exact ⟨by linarith [mul_le_mul_of_nonneg_left (mem_branchAtom_iff.mp hy).1 hγ.le],
            by linarith [mul_lt_mul_of_pos_left (mem_branchAtom_iff.mp hy).2 hγ]⟩
        · refine ⟨(z + c) / γ, ⟨(le_div_iff₀' hγ).mpr (by linarith [hz.1]),
            (div_lt_iff₀' hγ).mpr (by linarith [hz.2])⟩, ?_⟩
          rw [(hs.exists_affine_on_branchAtom i).choose_spec _
            ⟨(le_div_iff₀' hγ).mpr (by linarith [hz.1]),
              (div_lt_iff₀' hγ).mpr (by linarith [hz.2])⟩, mul_div_cancel₀ _ hγ.ne',
            add_sub_cancel_right]
      exact himg ▸ measurableSet_Ico
    have himg_sub : ∀ i : Fin N, T '' branchAtom b i ⊆ Ico (0 : ℝ) 1 := fun i _ ⟨y, hy, hyz⟩ ↦
      hyz ▸ hs.mapsTo_Ico (hpm.branchAtom_subset_Ico i hy)
    have hint_term : ∀ i : Fin N, IntegrableOn ((T '' branchAtom b i).indicator
        (fun z ↦ γ⁻¹ * w ((z + (hs.exists_affine_on_branchAtom i).choose) / γ)))
        (Ico (0 : ℝ) 1) volume := fun i ↦ by
      let c := (hs.exists_affine_on_branchAtom i).choose
      have hsub : T '' branchAtom b i ⊆ Ico (0 : ℝ) 1 := himg_sub i
      have hmeas_term : Measurable ((T '' branchAtom b i).indicator
          (fun z ↦ γ⁻¹ * w ((z + c) / γ))) :=
        (measurable_const.mul (hw.comp ((measurable_id.add measurable_const).div_const γ))
          ).indicator (himg_meas i)
      refine Integrable.of_bound hmeas_term.aestronglyMeasurable (γ⁻¹ * C)
        ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun z _ ↦ ?_))
      by_cases hz : z ∈ T '' branchAtom b i
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
        obtain ⟨y, hy, hyz⟩ := hz
        have hc := (hs.exists_affine_on_branchAtom i).choose_spec y hy
        have hy_eq : (z + c) / γ = y := by rw [← hyz, hc]; field_simp [hγ.ne']; ring
        exact mul_le_mul_of_nonneg_left
          (hy_eq ▸ hC y (hpm.branchAtom_subset_Ico i hy)) (inv_nonneg.mpr hγ.le)
      · rw [indicator_of_notMem hz, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hγ.le)
          ((abs_nonneg (w 0)).trans (hC 0 ⟨le_rfl, zero_lt_one⟩))
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    have hsum_eq : ∑ i : Fin N, ∫ x in Ico (0 : ℝ) 1, (T '' branchAtom b i).indicator
        (fun z ↦ γ⁻¹ * w ((z + (hs.exists_affine_on_branchAtom i).choose) / γ)) x =
        ∑ i : Fin N, ∫ y in branchAtom b i, w y := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_indicator (himg_meas i), inter_eq_right.mpr (himg_sub i),
        setIntegral_branchAtom_constSlope hs i w]
    rw [hsum_eq, ← integral_biUnion_finset Finset.univ
      (fun i _ ↦ (branchAtom_def b i).symm ▸ measurableSet_Ico)
      (fun i _ j _ hij ↦ hpm.pairwise_disjoint_branchAtom hij)
      (fun i _ ↦ hw_int.mono_set (hpm.branchAtom_subset_Ico i)),
      show (⋃ i ∈ (Finset.univ : Finset (Fin N)), branchAtom b i) = Ico (0 : ℝ) 1 from by
        simpa using hpm.iUnion_branchAtom]
  have htop_rate : potentialTopRate T φ = γ⁻¹ := by
    have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hgrow : ∀ n : ℕ, potentialTopGrowth T φ n = γ⁻¹ ^ n := fun n ↦ by
      rw [potentialTopGrowth_def]
      have himg : (fun x ↦ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) x))) '' Ico (0 : ℝ) 1 =
          {γ⁻¹ ^ n} := by
        ext y; simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy ▸ by
          simp [φ, Finset.sum_const, nsmul_eq_mul, Real.exp_natCast_mul, Real.exp_neg,
            Real.exp_log hγ, inv_pow],
          fun hy ↦ ⟨0, h0_mem, hy ▸ by
            simp [φ, Finset.sum_const, nsmul_eq_mul, Real.exp_natCast_mul, Real.exp_neg,
              Real.exp_log hγ, inv_pow]⟩⟩
      rw [himg, csSup_singleton]
    rw [potentialTopRate_def]
    refine (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)).limsup_eq
    rw [hgrow n, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hγ.le),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hvol_rate : transferVolRate T φ = 1 := by
    have hvol_grow : ∀ n : ℕ, transferVolGrowth T φ n = 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [transferVolGrowth_def, Function.iterate_succ_apply']
        have hw_meas : Measurable ((intervalTransferOp T φ)^[k] 1) :=
          hpm.measurable_iterate_intervalTransferOp measurable_const measurable_const k
        have hw_bdd : ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |((intervalTransferOp T φ)^[k] 1) x| ≤ C :=
          ⟨((2 * N : ℝ) * Real.exp (-Real.log γ)) ^ k, fun x hx ↦ by
            have hnn : 0 ≤ (intervalTransferOp T φ)^[k] 1 x :=
              hpm.iterate_intervalTransferOp_nonneg φ (fun _ _ ↦ zero_le_one) k hx
            rw [abs_of_nonneg hnn]
            exact hpm.iterate_intervalTransferOp_one_le (φ := φ) (fun _ _ ↦ le_rfl) k hx⟩
        have hconf := hleb_conf ((intervalTransferOp T φ)^[k] 1) hw_meas hw_bdd
        have hL_meas : Measurable (intervalTransferOp T φ ((intervalTransferOp T φ)^[k] 1)) :=
          hpm.measurable_intervalTransferOp measurable_const hw_meas
        rw [← integral_liftIcoMeasure (hL_meas.indicator measurableSet_Ico),
          liftIcoMeasure_restrictIcoMeasure_volume'] at hconf
        rw [← integral_liftIcoMeasure (hw_meas.indicator measurableSet_Ico),
          liftIcoMeasure_restrictIcoMeasure_volume', one_mul] at hconf
        exact hconf.trans ih
    rw [transferVolRate_def]
    exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by
      simp [hvol_grow n]⟩)).limsup_eq
  have hgap : potentialTopRate T φ < transferVolRate T φ := by
    rw [htop_rate, hvol_rate]; exact inv_lt_one_of_one_lt₀ hs.one_lt_slope
  obtain ⟨_, ν, h, hν_prob, _, _, hν_conf, hCLM_h, hpt_h, hνh,
    ⟨a, ha_pos, ha_le⟩, _, ⟨C, hC_pos, ρ, hρ_mem, hspec⟩, _⟩ :=
    hpm.exists_ruellePerronFrobenius_bv hex hφ_cont hφ_bv hgap
  rw [hvol_rate, inv_one, one_smul] at hspec
  rw [hvol_rate] at hCLM_h hpt_h hν_conf
  have hν_eq : ν = leb := by
    have hleb_cons : ∀ (n : ℕ) (w : BV01),
        ∫ x, ((intervalTransferCLM hpm hφ_bv ^ n) w) x ∂leb = ∫ x, w x ∂leb := fun n w ↦ by
      induction n generalizing w with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        set u : BV01 := (intervalTransferCLM hpm hφ_bv ^ k) w
        have hconf := hleb_conf (extendIco u)
          (measurable_extendIco (measurable_boundedVariationFun u))
          ⟨u.supNorm, fun x hx ↦ by
            rw [extendIco_of_mem _ hx]
            simpa [Real.norm_eq_abs] using u.norm_apply_le_supNorm ⟨x, hx⟩⟩
        rw [integral_congr_ae (Eventually.of_forall fun x ↦
          extendIco_coe (u : Ico01 → ℝ) x)] at hconf
        calc ∫ x, (intervalTransferCLM hpm hφ_bv) u x ∂leb
            = ∫ x, intervalTransferOp T φ (extendIco u) x.val ∂leb :=
                integral_congr_ae (Eventually.of_forall fun x ↦
                  intervalTransferCLM_apply_eq_of_eqOn hpm hφ_bv u (extendIco_coe u) x)
          _ = ∫ x, u x ∂leb := by simpa only [one_mul] using hconf
          _ = ∫ x, w x ∂leb := ih w
    have hint_eq : ∀ w : BV01, ∫ x, w x ∂leb = (∫ y, w y ∂ν) * ∫ x, h x ∂leb := fun w ↦ by
      have hbound : ∀ n : ℕ, |∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb| ≤
          C * ρ ^ n * ‖w‖ := fun n ↦ by
        have hdiff : ∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb =
            ∫ x, ((intervalTransferCLM hpm hφ_bv ^ n) w - (∫ y, w y ∂ν) • h) x ∂leb := by
          rw [← hleb_cons n w, ← integral_const_mul, ← integral_sub
            (integrable_boundedVariationFun ((intervalTransferCLM hpm hφ_bv ^ n) w))
            ((integrable_boundedVariationFun h).const_mul _)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            simp only [BoundedVariationFun.sub_apply, BoundedVariationFun.smul_apply, smul_eq_mul])
        rw [hdiff]
        calc |∫ x, ((intervalTransferCLM hpm hφ_bv ^ n) w - (∫ y, w y ∂ν) • h) x ∂leb|
            ≤ ∫ x, |((intervalTransferCLM hpm hφ_bv ^ n) w -
                (∫ y, w y ∂ν) • h) x| ∂leb := abs_integral_le_integral_abs
          _ ≤ ∫ _, ‖(intervalTransferCLM hpm hφ_bv ^ n) w -
                (∫ y, w y ∂ν) • h‖ ∂leb :=
              integral_mono
                (integrable_boundedVariationFun ((intervalTransferCLM hpm hφ_bv ^ n) w -
                  (∫ y, w y ∂ν) • h)).abs (integrable_const _) fun x ↦ by
                simpa only [Real.norm_eq_abs] using
                  ((intervalTransferCLM hpm hφ_bv ^ n) w -
                    (∫ y, w y ∂ν) • h).norm_apply_le_norm x
          _ = ‖(intervalTransferCLM hpm hφ_bv ^ n) w - (∫ y, w y ∂ν) • h‖ := by
              rw [integral_const, probReal_univ, one_smul]
          _ ≤ C * ρ ^ n * ‖w‖ := hspec w n
      have htend : Tendsto (fun n : ℕ ↦ C * ρ ^ n * ‖w‖) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((tendsto_const_nhds (x := C)).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2)).mul_const ‖w‖
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound)))
    have hleb_h : ∫ x, h x ∂leb = 1 := by
      have h1 := hint_eq (BoundedVariationFun.const 1)
      have h_one_leb : ∫ x : Ico01, (BoundedVariationFun.const 1 : BV01) x ∂leb = 1 := by
        simp [integral_const, probReal_univ]
      have h_one_ν : ∫ x : Ico01, (BoundedVariationFun.const 1 : BV01) x ∂ν = 1 := by
        simp [integral_const, probReal_univ]
      rw [h_one_leb, h_one_ν, one_mul] at h1
      exact h1.symm
    exact (measure_eq_of_forall_bv_integral_eq_ico fun w ↦ by
      have hw := hint_eq w; rw [hleb_h, mul_one] at hw; exact hw).symm
  rw [hν_eq] at hν_conf hνh hspec
  obtain ⟨hC'_pos, hm_mp, hdec⟩ := hpm.bv_l1_correlation_decay_of_eigenpair hφ_bv zero_lt_one
    (by simpa only [one_mul] using hν_conf) ha_pos ha_le hνh
    (by simpa only [one_mul] using hpt_h) hC_pos hρ_mem
    (by simpa only [inv_one, one_smul] using hspec)
  set m₀ : Measure Ico01 := leb.withDensity fun x ↦ ENNReal.ofReal (h x)
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (ha_pos.trans_le (ha_le x)).le
  have hm₀_prob : IsProbabilityMeasure m₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_boundedVariationFun h)
        (Eventually.of_forall hh_nn),
      hνh, ENNReal.ofReal_one]⟩
  have hm₀_erg : Ergodic (restrictIcoMap T) m₀ := ergodic_of_bv_decay hm_mp hρ_mem hdec
  have hleb_ac_m₀ : leb ≪ m₀ := withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp (measurable_boundedVariationFun h)).aemeasurable
    (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (ha_pos.trans_le (ha_le x))).ne')
  set μ₀ : Measure ℝ := liftIcoMeasure m₀
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_liftIcoMeasure_iff.mpr hm₀_prob
  have hμ₀_mp : MeasurePreserving T μ₀ μ₀ :=
    (measurePreserving_liftIcoMeasure_iff hT_meas hs.mapsTo_Ico).mpr hm_mp
  have hμ₀_ac : μ₀ ≪ volume := by
    have hm₀_ac_leb : m₀ ≪ leb := withDensity_absolutelyContinuous _ _
    refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
    rw [liftIcoMeasure_apply _ hA]
    refine hm₀_ac_leb ?_
    rw [restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
      Subtype.image_preimage_coe]
    exact measure_mono_null inter_subset_right hvol
  refine ⟨μ₀, ⟨hμ₀_prob, hμ₀_mp, hμ₀_ac⟩, fun μ ⟨hμ_prob, hμ_mp, hμ_ac⟩ ↦ ?_⟩
  have hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0 :=
    compl_Ico_measure_eq_zero_of_measurePreserving hT_meas hT_range hμ_mp
  set m : Measure Ico01 := restrictIcoMeasure μ
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_restrictIcoMeasure hsupp
  have hm_mp' : MeasurePreserving (restrictIcoMap T) m m :=
    measurePreserving_restrictIcoMeasure hT_meas hs.mapsTo_Ico hsupp hμ_mp
  have hm_ac_leb : m ≪ leb := Measure.AbsolutelyContinuous.mk fun B hB hleb ↦ by
    rw [restrictIcoMeasure_apply _ hB]
    refine hμ_ac ?_
    rwa [restrictIcoMeasure_apply _ hB] at hleb
  have hm_eq : m = m₀ := hm₀_erg.eq_of_absolutelyContinuous hm_mp' (hm_ac_leb.trans hleb_ac_m₀)
  exact (liftIcoMeasure_restrictIcoMeasure hsupp).symm.trans (congrArg liftIcoMeasure hm_eq)

end PiecewiseSlopeAndACIP

end Dynamics
