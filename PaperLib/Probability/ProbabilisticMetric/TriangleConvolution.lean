module

public import PaperLib.Probability.ProbabilisticMetric.TriangleFunction

/-!
# Sufficiency and Continuity Criteria for Supremum Convolutions

This module establishes the classical sufficiency and continuity theorems for Schweizer–Sklar
supremum convolutions `tauOp T L` on `Δ⁺` (`ProbabilityTheory.DistanceDistributionFun`):
1. Strict-sublevel supremum representation `tauOp_eq_iSup_lt` whenever `tauOp T L` maps into `Δ⁺`;
2. Left-continuity of `T` and `(LCS)` of a continuous t-conorm `L` imply that `tauOp T L` maps
   `Δ⁺ × Δ⁺` into `Δ⁺` and defines a triangle function (`tauTriangleFun`,
   `isTriangleFunction_tauTriangleFun`, `isRawTriangleFunction_tauOp`);
3. Joint continuity of `T` and `(LCS)` of a continuous t-conorm `L` imply uniform continuity of
   `tauOp T L` on `(Δ⁺, d_L) × (Δ⁺, d_L)` (`uniformContinuous_of_eq_tauOp`,
   `uniformContinuous_tauTriangleFun`, `isContinuousRawTriangleFunction_tauOp`);
4. Conversely, joint continuity of any realization of `tauOp T L` on `(Δ⁺, d_L)` forces joint
   continuity of `T` on `[0, 1]^2` (`continuous_of_continuous_tauOp`).

## Main declarations

* `ProbabilityTheory.tauOp_eq_iSup_lt_of_mapsInto`,
  `ProbabilityTheory.tauOp_eq_iSup_lt_of_isRawTriangleFunction`,
  `ProbabilityTheory.tauOp_eq_iSup_lt`: strict-sublevel supremum formula on `(0, ⊤)`.
* `ProbabilityTheory.mapsIntoDistanceDistribution_tauOp`, `ProbabilityTheory.tauTriangleFun`,
  `ProbabilityTheory.isTriangleFunction_tauTriangleFun`,
  `ProbabilityTheory.isRawTriangleFunction_tauOp`: triangle-function structure from
  left-continuity of `T` and `(LCS)` of continuous `L`.
* `ProbabilityTheory.uniformContinuous_of_eq_tauOp`,
  `ProbabilityTheory.uniformContinuous_tauTriangleFun`,
  `ProbabilityTheory.continuous_tauTriangleFun`,
  `ProbabilityTheory.isContinuousRawTriangleFunction_tauOp`,
  `ProbabilityTheory.continuous_of_continuous_tauOp`: uniform continuity and necessity of
  continuity of `T`.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

open DistanceDistributionFun

/-! ### 1. Triangle Functions from Left-Continuous `T` and Continuous `(LCS)` `L` -/

/-- Whenever `tauOp T L` maps into `Δ⁺`, its interior values coincide with the strict-sublevel
supremum `⨆ (u v) (_ : L u v < x), T (f u) (g v)`. -/
public theorem tauOp_eq_iSup_lt_of_mapsInto {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hMaps : MapsIntoDistanceDistribution (tauOp T L)) (f g : DistanceDistributionFun)
    {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ⊤) :
    tauOp T L f g x = ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v < x), T (f u) (g v) := by
  let h : DistanceDistributionFun := toTriangleOp (tauOp T L) hMaps f g
  have hh : h x = ⨆ (z : ℝ≥0∞) (_ : z < x), h z := h.apply_eq_iSup_lt hx0 hxtop
  simp only [h, toTriangleOp_apply] at hh
  rw [hh]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ tauOp_le fun u v huv ↦ ?_
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le (huv.symm ▸ hz) le_rfl))
  · exact iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦
      le_iSup₂_of_le (L u v) huv (le_tauOp rfl)

/-- Corollary for raw triangle functions: if `IsRawTriangleFunction (tauOp T L)`, then
`tauOp T L f g x = ⨆ (u v) (_ : L u v < x), T (f u) (g v)` on `(0, ⊤)`. -/
public theorem tauOp_eq_iSup_lt_of_isRawTriangleFunction {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hRaw : IsRawTriangleFunction (tauOp T L)) (f g : DistanceDistributionFun)
    {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ⊤) :
    tauOp T L f g x = ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v < x), T (f u) (g v) :=
  tauOp_eq_iSup_lt_of_mapsInto hRaw.mapsIntoDistanceDistribution f g hx0 hxtop

/-- If `T ∈ 𝒯` is left-continuous and `L` is a continuous t-conorm satisfying `(LCS)`, then
`tauOp T L` maps `Δ⁺ × Δ⁺` into `Δ⁺`. -/
public theorem mapsIntoDistanceDistribution_tauOp {T : I → I → I} (hT : IsTNormPreOp T)
    (hlc : IsLeftContinuousOp T) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L) :
    MapsIntoDistanceDistribution (tauOp T L) := by
  intro f g
  have hL_pre : IsTConormPreOp L := hL.isTConormPreOp_of_continuous hcL
  have hmono : Monotone (tauOp T L f g) := tauOp_monotone hT hL_pre f g
  refine ⟨tauOp_zero_of_isTConorm hT hL f g, tauOp_top hT hL_pre f g, hmono, fun x hx0 hxtop ↦ ?_⟩
  rw [continuousWithinAt_Iio_iff_eq_iSup_lt hmono hx0 hxtop]
  refine le_antisymm ?_ (iSup₂_le fun z hz ↦ hmono hz.le)
  refine tauOp_le fun u v huv ↦ ?_
  by_cases hfu : f u = 0
  · rw [hfu, hT.zero_mul]; exact unitInterval.nonneg'
  by_cases hgv : g v = 0
  · rw [hgv, hT.mul_zero]; exact unitInterval.nonneg'
  have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hfu (by rw [h0, f.map_zero])
  have hv0 : 0 < v := pos_iff_ne_zero.mpr fun h0 ↦ hgv (by rw [h0, g.map_zero])
  have hutop : u < ⊤ := (hL.le_left u v).trans_lt (huv.symm ▸ hxtop)
  have hvtop : v < ⊤ := (hL.le_right u v).trans_lt (huv.symm ▸ hxtop)
  rw [isLeftContinuousOp_iff.mp hlc (f u) (g v)
    (unitInterval.pos_iff_ne_zero.mpr hfu) (unitInterval.pos_iff_ne_zero.mpr hgv)]
  refine iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ ?_
  rw [f.apply_eq_iSup_lt hu0 hutop] at ha
  rw [g.apply_eq_iSup_lt hv0 hvtop] at hb
  obtain ⟨u', hu'_lt⟩ := lt_iSup_iff.mp ha
  obtain ⟨hu'u, hau'⟩ := lt_iSup_iff.mp hu'_lt
  obtain ⟨v', hv'_lt⟩ := lt_iSup_iff.mp hb
  obtain ⟨hv'v, hbv'⟩ := lt_iSup_iff.mp hv'_lt
  have hL_lt : L u' v' < x := huv ▸ satisfiesLCS_iff.mp hLCS hu'u hv'v (huv.symm ▸ hxtop)
  exact (hT.mono hau'.le hbv'.le).trans (le_iSup₂_of_le (L u' v') hL_lt (le_tauOp rfl))

/-- The bundled triangle function `τ_{T, L} : Δ⁺ → Δ⁺ → Δ⁺` associated with a left-continuous
t-norm `T` and a continuous t-conorm `L` satisfying `(LCS)`. -/
@[expose] public def tauTriangleFun (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (hT : IsTNorm T)
    (hlc : IsLeftContinuousOp T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLCS : SatisfiesLCS L) :
    DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun :=
  toTriangleOp (tauOp T L)
    (mapsIntoDistanceDistribution_tauOp hT.toIsTNormPreOp hlc hL hcL hLCS)

@[simp, grind =]
public theorem tauTriangleFun_apply (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (hT : IsTNorm T)
    (hlc : IsLeftContinuousOp T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLCS : SatisfiesLCS L) (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauTriangleFun T L hT hlc hL hcL hLCS f g x = tauOp T L f g x :=
  rfl

/-- `tauTriangleFun T L ...` satisfies all triangle-function axioms when `T` is a left-continuous
t-norm and `L` is a continuous t-conorm satisfying `(LCS)`. -/
public theorem isTriangleFunction_tauTriangleFun {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNorm T) (hlc : IsLeftContinuousOp T) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L) :
    IsTriangleFunction (tauTriangleFun T L hT hlc hL hcL hLCS) := by
  have hT_pre := hT.toIsTNormPreOp
  refine ⟨fun f g ↦ ?_, fun f g k ↦ ?_, fun f₁ f₂ g₁ g₂ hf hg x ↦ ?_, fun f ↦ ?_⟩
  · apply DistanceDistributionFun.ext; intro x
    refine le_antisymm ?_ ?_ <;> refine tauOp_le fun u v huv ↦ ?_ <;>
      · rw [hT.comm]; exact le_tauOp ((hL.comm v u).trans huv)
  · apply DistanceDistributionFun.ext; intro x
    simp only [tauTriangleFun_apply, tauOp_def]
    have hL_eq : (⨆ u, ⨆ w, ⨆ (_ : L u w = x),
          T (⨆ r, ⨆ s, ⨆ (_ : L r s = u), T (f r) (g s)) (k w)) =
        ⨆ (r : ℝ≥0∞) (s : ℝ≥0∞) (w : ℝ≥0∞) (_ : L (L r s) w = x), T (T (f r) (g s)) (k w) := by
      simp_rw [hT_pre.iSup_left_of_isLeftContinuousOp hlc]
      refine le_antisymm ?_ ?_
      · exact iSup_le fun u ↦ iSup_le fun w ↦ iSup_le fun huw ↦ iSup_le fun r ↦ iSup_le fun s ↦
          iSup_le fun hrs ↦ le_iSup_of_le r (le_iSup_of_le s (le_iSup_of_le w
            (le_iSup_of_le (hrs.symm ▸ huw) le_rfl)))
      · exact iSup_le fun r ↦ iSup_le fun s ↦ iSup_le fun w ↦ iSup_le fun hL_eq ↦
          le_iSup_of_le (L r s) (le_iSup_of_le w (le_iSup_of_le hL_eq
            (le_iSup_of_le r (le_iSup_of_le s (le_iSup_of_le rfl le_rfl)))))
    have hR_eq : (⨆ r, ⨆ v, ⨆ (_ : L r v = x),
          T (f r) (⨆ s, ⨆ w, ⨆ (_ : L s w = v), T (g s) (k w))) =
        ⨆ (r : ℝ≥0∞) (s : ℝ≥0∞) (w : ℝ≥0∞) (_ : L r (L s w) = x), T (f r) (T (g s) (k w)) := by
      simp_rw [hT_pre.iSup_right_of_isLeftContinuousOp hlc]
      refine le_antisymm ?_ ?_
      · exact iSup_le fun r ↦ iSup_le fun v ↦ iSup_le fun hrv ↦ iSup_le fun s ↦ iSup_le fun w ↦
          iSup_le fun hsw ↦ le_iSup_of_le r (le_iSup_of_le s (le_iSup_of_le w
            (le_iSup_of_le (hsw.symm ▸ hrv) le_rfl)))
      · exact iSup_le fun r ↦ iSup_le fun s ↦ iSup_le fun w ↦ iSup_le fun hR_eq ↦
          le_iSup_of_le r (le_iSup_of_le (L s w) (le_iSup_of_le hR_eq
            (le_iSup_of_le s (le_iSup_of_le w (le_iSup_of_le rfl le_rfl)))))
    rw [hL_eq, hR_eq]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun r ↦ iSup_le fun s ↦ iSup_le fun w ↦ iSup_le fun hEq ↦ ?_
      have hstep : T (T (f r) (g s)) (k w) = T (f r) (T (g s) (k w)) := hT.assoc _ _ _
      rw [hstep]
      exact le_iSup_of_le r (le_iSup_of_le s (le_iSup_of_le w
        (le_iSup_of_le ((hL.assoc r s w).symm.trans hEq) le_rfl)))
    · refine iSup_le fun r ↦ iSup_le fun s ↦ iSup_le fun w ↦ iSup_le fun hEq ↦ ?_
      have hstep : T (f r) (T (g s) (k w)) = T (T (f r) (g s)) (k w) := (hT.assoc _ _ _).symm
      rw [hstep]
      exact le_iSup_of_le r (le_iSup_of_le s (le_iSup_of_le w
        (le_iSup_of_le ((hL.assoc r s w).trans hEq) le_rfl)))
  · exact tauOp_mono_args hT_pre L hf hg x
  · apply DistanceDistributionFun.ext; intro x
    simp only [tauTriangleFun_apply]
    exact tauOp_step_zero_right hT_pre hL hcL f x

/-- Under left-continuity of a t-norm `T` and `(LCS)` of a continuous t-conorm `L`, `tauOp T L` is
a raw triangle function on `Δ⁺`. -/
public theorem isRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNorm T) (hlc : IsLeftContinuousOp T) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L) :
    IsRawTriangleFunction (tauOp T L) :=
  ⟨tauTriangleFun T L hT hlc hL hcL hLCS,
    isTriangleFunction_tauTriangleFun hT hlc hL hcL hLCS, fun _ _ _ ↦ rfl⟩

/-- Strict-sublevel supremum formula for `tauOp T L` when `T` is a left-continuous t-norm and `L`
is a continuous t-conorm satisfying `(LCS)`. -/
public theorem tauOp_eq_iSup_lt {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNorm T)
    (hlc : IsLeftContinuousOp T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLCS : SatisfiesLCS L) (f g : DistanceDistributionFun) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hxtop : x < ⊤) :
    tauOp T L f g x = ⨆ (u : ℝ≥0∞) (v : ℝ≥0∞) (_ : L u v < x), T (f u) (g v) :=
  tauOp_eq_iSup_lt_of_mapsInto
    (mapsIntoDistanceDistribution_tauOp hT.toIsTNormPreOp hlc hL hcL hLCS) f g hx0 hxtop

/-! ### 2. Uniform Continuity and Converse Continuity on `(Δ⁺, d_L)` -/

private lemma abs_min_add_sub_lt (y : I) {δ δ₁ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < δ₁) :
    |(⟨min ((y : ℝ) + δ) 1, le_min (add_nonneg (unitInterval.nonneg y) hδ_pos.le) zero_le_one,
      min_le_right _ _⟩ : I) - (y : ℝ)| < δ₁ := by
  have h1 : (y : ℝ) ≤ min ((y : ℝ) + δ) 1 :=
    le_min (le_add_of_nonneg_right hδ_pos.le) (unitInterval.le_one y)
  have h2 : min ((y : ℝ) + δ) 1 ≤ (y : ℝ) + δ := min_le_left _ _
  change |min ((y : ℝ) + δ) 1 - (y : ℝ)| < δ₁
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private lemma sibley_half_bound_tauOp {T : I → I → I} (hT : IsTNormPreOp T)
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    {η δ₁ δ₂ δ : ℝ} (hη_pos : 0 < η) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1) (hδ_lt1 : δ < δ₁)
    (hδ_le2 : δ ≤ δ₂) (hδ_le_eta : δ ≤ η)
    (hL_est : ∀ u v : ℝ≥0, (u : ℝ) ≤ 1 / η → (v : ℝ) ≤ 1 / η →
      L (u : ℝ≥0∞) (v : ℝ≥0∞) ≤ ENNReal.ofReal (1 / η) →
      L ((u : ℝ≥0∞) + ENNReal.ofReal δ₂) ((v : ℝ≥0∞) + ENNReal.ofReal δ₂) ≤
        L (u : ℝ≥0∞) (v : ℝ≥0∞) + ENNReal.ofReal η)
    (hT_unif : ∀ a₁ a₂ b₁ b₂ : I,
      |(a₁ : ℝ) - (a₂ : ℝ)| < δ₁ → |(b₁ : ℝ) - (b₂ : ℝ)| < δ₁ →
      |(T a₁ b₁ : ℝ) - (T a₂ b₂ : ℝ)| < η)
    {f₁ f₂ g₁ g₂ : DistanceDistributionFun} (hf : dist f₁ f₂ < δ) (hg : dist g₁ g₂ < δ)
    {x : ℝ≥0} (hx : (x : ℝ) < 1 / η) :
    (tauOp T L f₁ g₁ (x : ℝ≥0∞) : ℝ) ≤
      (tauOp T L f₂ g₂ ((x : ℝ≥0∞) + ENNReal.ofReal η) : ℝ) + η := by
  let c : ℝ := (tauOp T L f₂ g₂ ((x : ℝ≥0∞) + ENNReal.ofReal η) : ℝ) + η
  by_cases hc1 : 1 ≤ c
  · exact (unitInterval.le_one (tauOp T L f₁ g₁ (x : ℝ≥0∞))).trans hc1
  · let cI : I := ⟨c, add_nonneg unitInterval.nonneg' hη_pos.le, (lt_of_not_ge hc1).le⟩
    change (tauOp T L f₁ g₁ (x : ℝ≥0∞) : ℝ) ≤ (cI : ℝ)
    rw [Subtype.coe_le_coe]
    refine tauOp_le fun u v huv ↦ ?_
    lift u to ℝ≥0 using ((hL.le_left u v).trans_lt (huv.symm ▸ ENNReal.coe_lt_top)).ne
    lift v to ℝ≥0 using ((hL.le_right u v).trans_lt (huv.symm ▸ ENNReal.coe_lt_top)).ne
    have hux : (u : ℝ) ≤ (x : ℝ) :=
      NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp ((hL.le_left _ _).trans_eq huv))
    have hvx : (v : ℝ) ≤ (x : ℝ) :=
      NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp ((hL.le_right _ _).trans_eq huv))
    have hinv_le : 1 / η ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos hδ_le_eta
    have hu_inv : (u : ℝ) < 1 / δ := hux.trans_lt (hx.trans_le hinv_le)
    have hv_inv : (v : ℝ) < 1 / δ := hvx.trans_lt (hx.trans_le hinv_le)
    let a' : I := ⟨min ((f₂ ((u : ℝ≥0∞) + ENNReal.ofReal δ) : ℝ) + δ) 1,
      le_min (add_nonneg unitInterval.nonneg' hδ_pos.le) zero_le_one, min_le_right _ _⟩
    let b' : I := ⟨min ((g₂ ((v : ℝ≥0∞) + ENNReal.ofReal δ) : ℝ) + δ) 1,
      le_min (add_nonneg unitInterval.nonneg' hδ_pos.le) zero_le_one, min_le_right _ _⟩
    have hT_close := hT_unif a' (f₂ ((u : ℝ≥0∞) + ENNReal.ofReal δ))
      b' (g₂ ((v : ℝ≥0∞) + ENNReal.ofReal δ))
      (abs_min_add_sub_lt _ hδ_pos hδ_lt1) (abs_min_add_sub_lt _ hδ_pos hδ_lt1)
    have hT_mono : (T (f₁ (u : ℝ≥0∞)) (g₁ (v : ℝ≥0∞)) : ℝ) ≤ (T a' b' : ℝ) :=
      Subtype.coe_le_coe.mpr (hT.mono
        (Subtype.coe_le_coe.mp (le_min (apply_le_of_sibleyDist_lt hf hδ1 hu_inv)
          unitInterval.le_one'))
        (Subtype.coe_le_coe.mp (le_min (apply_le_of_sibleyDist_lt hg hδ1 hv_inv)
          unitInterval.le_one')))
    have hL_le : L (u : ℝ≥0∞) (v : ℝ≥0∞) ≤ ENNReal.ofReal (1 / η) := by
      rw [huv, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hx.le
    have hL_shift : L ((u : ℝ≥0∞) + ENNReal.ofReal δ) ((v : ℝ≥0∞) + ENNReal.ofReal δ) ≤
        (x : ℝ≥0∞) + ENNReal.ofReal η :=
      (hL.mono (add_le_add_right (ENNReal.ofReal_le_ofReal hδ_le2) _)
        (add_le_add_right (ENNReal.ofReal_le_ofReal hδ_le2) _)).trans
        ((hL_est u v (hux.trans hx.le) (hvx.trans hx.le) hL_le).trans_eq (by rw [huv]))
    have htau_mono_r :
        (T (f₂ ((u : ℝ≥0∞) + ENNReal.ofReal δ)) (g₂ ((v : ℝ≥0∞) + ENNReal.ofReal δ)) : ℝ) ≤
          (tauOp T L f₂ g₂ ((x : ℝ≥0∞) + ENNReal.ofReal η) : ℝ) :=
      Subtype.coe_le_coe.mpr ((le_tauOp rfl).trans
        (tauOp_monotone hT (hL.isTConormPreOp_of_continuous hcL) f₂ g₂ hL_shift))
    change (T (f₁ (u : ℝ≥0∞)) (g₁ (v : ℝ≥0∞)) : ℝ) ≤ c
    linarith [(abs_lt.mp hT_close).2]

private lemma exists_uniform_L_shift {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) {η : ℝ} (hη_pos : 0 < η) :
    ∃ δ₂ > 0, ∀ u v : ℝ≥0, (u : ℝ) ≤ 1 / η → (v : ℝ) ≤ 1 / η →
      L (u : ℝ≥0∞) (v : ℝ≥0∞) ≤ ENNReal.ofReal (1 / η) →
      L ((u : ℝ≥0∞) + ENNReal.ofReal δ₂) ((v : ℝ≥0∞) + ENNReal.ofReal δ₂) ≤
        L (u : ℝ≥0∞) (v : ℝ≥0∞) + ENNReal.ofReal η := by
  let M : ℝ := 1 / η
  let M_enn : ℝ≥0∞ := ENNReal.ofReal M
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ L (ENNReal.ofReal p.1) (ENNReal.ofReal p.2)
  have hFc : Continuous F := hcL.comp (ENNReal.continuous_ofReal.prodMap ENNReal.continuous_ofReal)
  let K : Set (ℝ × ℝ) := (Icc 0 M ×ˢ Icc 0 M) ∩ {p | F p ≤ M_enn}
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_Iic.preimage hFc)) inter_subset_left
  have hcover : ∀ p₀ : ℝ × ℝ, p₀ ∈ K → ∃ r > 0,
      ∀ q ∈ Metric.ball p₀ (2 * r),
        F q ∈ Icc (F p₀ - ENNReal.ofReal (η / 3)) (F p₀ + ENNReal.ofReal (η / 3)) := by
    intro p₀ hp₀
    have hp₀_fin : F p₀ ≠ ⊤ := (hp₀.2.trans_lt ENNReal.ofReal_lt_top).ne
    have hnhds : Icc (F p₀ - ENNReal.ofReal (η / 3)) (F p₀ + ENNReal.ofReal (η / 3)) ∈
        𝓝 (F p₀) :=
      ENNReal.Icc_mem_nhds hp₀_fin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.mem_nhds_iff.mp (hFc.continuousAt (x := p₀) |>.preimage_mem_nhds hnhds)
    have hsub : ∀ q ∈ Metric.ball p₀ ρ,
        F q ∈ Icc (F p₀ - ENNReal.ofReal (η / 3)) (F p₀ + ENNReal.ofReal (η / 3)) := hρ_sub
    exact ⟨ρ / 2, half_pos hρ_pos, fun q hq ↦
      hsub q (by rwa [show 2 * (ρ / 2) = ρ by ring] at hq)⟩
  choose r hr_pos hr_ball using fun p : {p // p ∈ K} ↦ hcover p.val p.property
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover
    (fun p : {p // p ∈ K} ↦ Metric.ball p.val (r p)) (fun _ ↦ Metric.isOpen_ball)
    fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos ⟨p, hp⟩)⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ K :=
    ⟨⟨⟨le_rfl, (one_div_pos.mpr hη_pos).le⟩, ⟨le_rfl, (one_div_pos.mpr hη_pos).le⟩⟩,
      by change L (ENNReal.ofReal 0) (ENNReal.ofReal 0) ≤ M_enn; simp [hL.zero_left]⟩
  have ht_ne : t.Nonempty := by obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht h00); exact ⟨p, hp⟩
  let δ₂ : ℝ := t.inf' ht_ne r
  have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hr_pos p
  refine ⟨δ₂, hδ₂_pos, fun u v hu hv huv ↦ ?_⟩
  have huv_K : ((u : ℝ), (v : ℝ)) ∈ K := ⟨⟨⟨u.coe_nonneg, hu⟩, ⟨v.coe_nonneg, hv⟩⟩, by
    change L (ENNReal.ofReal (u : ℝ)) (ENNReal.ofReal (v : ℝ)) ≤ ENNReal.ofReal (1 / η)
    simpa [ENNReal.ofReal_coe_nnreal] using huv⟩
  obtain ⟨p₀, hp₀t, hp₀_ball⟩ := Set.mem_iUnion₂.mp (ht huv_K)
  have hδ₂_le : δ₂ ≤ r p₀ := Finset.inf'_le r hp₀t
  have hdist_uv : dist ((u : ℝ), (v : ℝ)) p₀.val < r p₀ := Metric.mem_ball.mp hp₀_ball
  have h1 := hr_ball p₀ ((u : ℝ), (v : ℝ)) (lt_of_lt_of_le hdist_uv (by linarith [hr_pos p₀]))
  have hshift_dist : dist ((u : ℝ) + δ₂, (v : ℝ) + δ₂) p₀.val < 2 * r p₀ := by
    have hstep : dist ((u : ℝ) + δ₂, (v : ℝ) + δ₂) ((u : ℝ), (v : ℝ)) ≤ δ₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [abs_of_nonneg hδ₂_pos.le]
    have htri := dist_triangle ((u : ℝ) + δ₂, (v : ℝ) + δ₂) ((u : ℝ), (v : ℝ)) p₀.val
    linarith
  have h2 := hr_ball p₀ ((u : ℝ) + δ₂, (v : ℝ) + δ₂) hshift_dist
  have hF_comb : F ((u : ℝ) + δ₂, (v : ℝ) + δ₂) ≤ F ((u : ℝ), (v : ℝ)) + ENNReal.ofReal η := by
    have hadd := add_le_add (tsub_le_iff_right.mp h1.1) (le_rfl : ENNReal.ofReal (η / 3) ≤ _)
    have hsum : F ((u : ℝ), (v : ℝ)) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) =
        F ((u : ℝ), (v : ℝ)) + ENNReal.ofReal (η / 3 + η / 3) := by
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact h2.2.trans (hadd.trans (hsum.le.trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))))
  simpa [F, ENNReal.ofReal_add u.coe_nonneg hδ₂_pos.le,
    ENNReal.ofReal_add v.coe_nonneg hδ₂_pos.le, ENNReal.ofReal_coe_nnreal] using hF_comb

/-- Any operation `τ` on `Δ⁺` realizing `tauOp T L` for a jointly continuous `T ∈ 𝒯` and a
continuous t-conorm `L` is uniformly continuous on `(Δ⁺, d_L) × (Δ⁺, d_L)`. -/
public theorem uniformContinuous_of_eq_tauOp {T : I → I → I} (hT : IsTNormPreOp T)
    (hcT : Continuous (Function.uncurry T)) {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L))
    {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}
    (hτ : ∀ f g x, τ f g x = tauOp T L f g x) :
    UniformContinuous (Function.uncurry τ) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let η : ℝ := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hε) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨δ₂, hδ₂_pos, hL_est⟩ := exists_uniform_L_shift hL hcL hη_pos
  have hT_uc : UniformContinuous (Function.uncurry T) :=
    CompactSpace.uniformContinuous_of_continuous hcT
  obtain ⟨δ₁, hδ₁_pos, hT_unif_raw⟩ := Metric.uniformContinuous_iff.mp hT_uc η hη_pos
  have hT_unif : ∀ a₁ a₂ b₁ b₂ : I,
      |(a₁ : ℝ) - (a₂ : ℝ)| < δ₁ → |(b₁ : ℝ) - (b₂ : ℝ)| < δ₁ →
      |(T a₁ b₁ : ℝ) - (T a₂ b₂ : ℝ)| < η := fun a₁ a₂ b₁ b₂ ha hb ↦ by
    have hpair : dist (a₁, b₁) (a₂, b₂) < δ₁ := by rw [Prod.dist_eq]; exact max_lt ha hb
    simpa [Function.uncurry, Subtype.dist_eq, Real.dist_eq] using hT_unif_raw hpair
  let δ : ℝ := min (min (δ₁ / 2) δ₂) η
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) hδ₂_pos) hη_pos
  have hδ_lt1 : δ < δ₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hδ_le2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_eta : δ ≤ η := min_le_right _ _
  have hδ1 : δ ≤ 1 := hδ_le_eta.trans hη1
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ hfg
  rw [Prod.dist_eq] at hfg
  have hf : dist f₁ f₂ < δ := (le_max_left _ _).trans_lt hfg
  have hg : dist g₁ g₂ < δ := (le_max_right _ _).trans_lt hfg
  have hf' : dist f₂ f₁ < δ := by rwa [dist_comm]
  have hg' : dist g₂ g₁ < δ := by rwa [dist_comm]
  refine lt_of_le_of_lt (sibleyDist_le_of_forall hη_pos hη1 fun x hx ↦ ?_) hηε
  have h12 := sibley_half_bound_tauOp hT hL hcL hη_pos hδ_pos hδ1 hδ_lt1 hδ_le2 hδ_le_eta
    hL_est hT_unif hf hg hx
  have h21 := sibley_half_bound_tauOp hT hL hcL hη_pos hδ_pos hδ1 hδ_lt1 hδ_le2 hδ_le_eta
    hL_est hT_unif hf' hg' hx
  simp only [Function.uncurry, hτ]
  exact ⟨h12, h21⟩

/-- Uniform continuity of `tauTriangleFun T L ...` when `T` is a continuous t-norm and `L` is a
continuous t-conorm satisfying `(LCS)`. -/
public theorem uniformContinuous_tauTriangleFun {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNorm T) (hcT : Continuous (Function.uncurry T)) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L) :
    UniformContinuous (Function.uncurry
      (tauTriangleFun T L hT
        (hT.toIsTNormPreOp.isLeftContinuousOp_of_continuous hcT) hL hcL hLCS)) :=
  uniformContinuous_of_eq_tauOp hT.toIsTNormPreOp hcT hL hcL (fun _ _ _ ↦ rfl)

/-- Joint continuity of `tauTriangleFun T L ...` when `T` is a continuous t-norm and `L` is a
continuous t-conorm satisfying `(LCS)`. -/
@[continuity, fun_prop]
public theorem continuous_tauTriangleFun {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNorm T) (hcT : Continuous (Function.uncurry T)) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L) :
    Continuous (Function.uncurry
      (tauTriangleFun T L hT
        (hT.toIsTNormPreOp.isLeftContinuousOp_of_continuous hcT) hL hcL hLCS)) :=
  (uniformContinuous_tauTriangleFun hT hcT hL hcL hLCS).continuous

/-- For a continuous t-norm `T` and a continuous `(LCS)` t-conorm `L`, `tauOp T L` is a continuous
raw triangle function on `(Δ⁺, d_L)`. -/
public theorem isContinuousRawTriangleFunction_tauOp {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNorm T) (hcT : Continuous (Function.uncurry T)) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L) :
    IsContinuousRawTriangleFunction (tauOp T L) :=
  have hlc := hT.toIsTNormPreOp.isLeftContinuousOp_of_continuous hcT
  ⟨tauTriangleFun T L hT hlc hL hcL hLCS,
    isTriangleFunction_tauTriangleFun hT hlc hL hcL hLCS,
    continuous_tauTriangleFun hT hcT hL hcL hLCS, fun _ _ _ ↦ rfl⟩

/-- Necessity of continuity of `T`: if `T ∈ 𝒯`, `L` is a continuous t-conorm, and `tauOp T L`
is realized by a jointly continuous operation `τ` on `(Δ⁺, d_L)`, then `T` is jointly continuous
on `[0, 1]^2`. -/
public theorem continuous_of_continuous_tauOp {T : I → I → I} (hT : IsTNormPreOp T)
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}
    (hcτ : Continuous (Function.uncurry τ)) (hτ : ∀ f g x, τ f g x = tauOp T L f g x) :
    Continuous (Function.uncurry T) := by
  have hcomp : constInterior ∘ Function.uncurry T =
      Function.uncurry τ ∘ Prod.map constInterior constInterior := by
    ext ⟨p, q⟩ x
    simp only [Function.comp_apply, Function.uncurry_apply_pair, Prod.map_apply]
    rw [hτ, tauOp_constInterior hT hL hcL]
  refine isometry_constInterior.isEmbedding.continuous_iff.mpr ?_
  rw [hcomp]
  exact hcτ.comp
    (isometry_constInterior.continuous.prodMap isometry_constInterior.continuous)

end ProbabilityTheory
