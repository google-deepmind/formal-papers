module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicSparseA2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Grand Maximal Truncated Operator and Local Pointwise Calderón–Zygmund Bound

This module implements the `L²` truncation API and the grand maximal truncated operator needed for
Lerner's (2016) proof of Hytönen's sharp $A_2$ theorem on `ι → ℝ`:

1. `MeasureTheory.lpIndicator`: `L²` restriction of a function to a measurable set `S`, with
   exact `a.e.` representative, complement splitting, intersection, and `L¹` norm identities.
2. `MeasureTheory.grandMaximalOp`: the countable shifted-dyadic grand maximal truncated operator
   `M_T^ω h(x) = ⨆ k : ℤ, essSup_{ξ ∈ Q^ω(k, m_k(x))} ‖T' (h · 1_{(5 Q)^c}) ξ‖ₑ`.
   For a Calderón–Zygmund operator `T'` on `L²(ι → ℝ)` of weak type `(1, 1)` with standard
   kernel `K'`, we prove:
   - kernel oscillation on dyadic annuli,
   - pointwise domination `M_T^ω h ≤ C_hl * M h + 9 * (M^ω (‖T' h‖ₑ ^ (1/2)))²`,
   - weak-`(1, 1)` inequality `mul_volume_lt_grandMaximalOp_le`,
   - local pointwise bound `ae_enorm_le_grandMaximalOp_add_maximalFunction`.

## Main declarations

* `MeasureTheory.lpIndicator`: indicator truncation in `Lp H 2 μ`.
* `MeasureTheory.grandMaximalOp`: shifted-dyadic grand maximal truncated operator.
* `MeasureTheory.mul_volume_lt_grandMaximalOp_le`: weak-`(1, 1)` inequality for `grandMaximalOp`.
* `MeasureTheory.ae_enorm_le_grandMaximalOp_add_maximalFunction`: local pointwise bound for `T'`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. `L²` Indicator Truncation and Ball-Volume Helpers -/

section LpIndicator

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] {μ : Measure X}

/-- Truncation of an `L²` function `f` to a measurable set `S`. -/
noncomputable def lpIndicator (S : Set X) (hS : MeasurableSet S) (f : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)

/-- Definitional unfolding of `MeasureTheory.lpIndicator`. -/
theorem lpIndicator_def (S : Set X) (hS : MeasurableSet S) (f : Lp H 2 μ) :
    lpIndicator S hS f = ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f) :=
  rfl

/-- Almost-everywhere representative of `lpIndicator S hS f`. -/
theorem coeFn_lpIndicator (S : Set X) (hS : MeasurableSet S) (f : Lp H 2 μ) :
    (lpIndicator S hS f : X → H) =ᵐ[μ] S.indicator f :=
  MemLp.coeFn_toLp _

/-- Truncation to `univ` leaves `f` unchanged. -/
@[simp]
theorem lpIndicator_univ (f : Lp H 2 μ) : lpIndicator univ MeasurableSet.univ f = f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_lpIndicator univ MeasurableSet.univ f] with x hx
  simpa using hx

/-- Truncating `0` gives `0`. -/
@[simp]
theorem lpIndicator_zero (S : Set X) (hS : MeasurableSet S) :
    lpIndicator S hS (0 : Lp H 2 μ) = 0 := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_lpIndicator S hS (0 : Lp H 2 μ), Lp.coeFn_zero H 2 μ] with x h1 h0
  by_cases hx : x ∈ S
  · rw [h1, indicator_of_mem hx]
  · rw [h1, indicator_of_notMem hx, h0, Pi.zero_apply]

/-- Complement splitting in `L²`: `f · 1_S + f · 1_{Sᶜ} = f`. -/
theorem lpIndicator_add_compl (S : Set X) (hS : MeasurableSet S) (f : Lp H 2 μ) :
    lpIndicator S hS f + lpIndicator Sᶜ hS.compl f = f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [Lp.coeFn_add (lpIndicator S hS f) (lpIndicator Sᶜ hS.compl f),
    coeFn_lpIndicator S hS f, coeFn_lpIndicator Sᶜ hS.compl f] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Nested truncations intersect their supports. -/
theorem lpIndicator_inter (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (f : Lp H 2 μ) :
    lpIndicator S hS (lpIndicator T hT f) = lpIndicator (S ∩ T) (hS.inter hT) f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_lpIndicator S hS (lpIndicator T hT f), coeFn_lpIndicator T hT f,
    coeFn_lpIndicator (S ∩ T) (hS.inter hT) f] with x h1 h2 h3
  rw [h1, h3]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT, h2]

/-- Truncating to a subset `S ⊆ T` absorbs the outer truncation to `T`. -/
theorem lpIndicator_of_subset {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (f : Lp H 2 μ) :
    lpIndicator S hS (lpIndicator T hT f) = lpIndicator S hS f := by
  rw [lpIndicator_inter S T hS hT f]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_lpIndicator (S ∩ T) (hS.inter hT) f, coeFn_lpIndicator S hS f]
    with x h1 h2
  rw [h1, h2, inter_eq_left.mpr hST]

/-- `L¹` seminorm of `lpIndicator S hS f`. -/
theorem lintegral_enorm_lpIndicator (S : Set X) (hS : MeasurableSet S) (f : Lp H 2 μ) :
    ∫⁻ x, ‖lpIndicator S hS f x‖ₑ ∂μ = ∫⁻ x in S, ‖f x‖ₑ ∂μ := by
  calc ∫⁻ x, ‖lpIndicator S hS f x‖ₑ ∂μ
      = ∫⁻ x, S.indicator (fun y => ‖f y‖ₑ) x ∂μ :=
        lintegral_congr_ae ((coeFn_lpIndicator S hS f).mono fun x hx => by
          by_cases h : x ∈ S <;> simp [hx, h])
    _ = ∫⁻ x in S, ‖f x‖ₑ ∂μ := lintegral_indicator hS _

/-- `lpIndicator S hS f` vanishes almost everywhere outside `S`. -/
theorem ae_eq_zero_of_notMem_lpIndicator (S : Set X) (hS : MeasurableSet S) (f : Lp H 2 μ) :
    ∀ᵐ x ∂μ, x ∉ S → lpIndicator S hS f x = 0 :=
  (coeFn_lpIndicator S hS f).mono fun _ hx hnot => by rw [hx, indicator_of_notMem hnot]

/-- An `L²` function with zero `L¹` seminorm is `0` in `L²`. -/
theorem lp_eq_zero_of_lintegral_enorm_eq_zero {f : Lp H 2 μ}
    (hf : ∫⁻ x, ‖f x‖ₑ ∂μ = 0) : f = 0 := by
  have hae : (fun x => ‖f x‖ₑ) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' (Lp.aestronglyMeasurable f).eNorm).mp hf
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hae, Lp.coeFn_zero H 2 μ] with x hx h0
  rw [h0]
  exact eNorm_eq_zero.mp hx

end LpIndicator

section BallVolumeHelpers

variable {ι : Type*} [Fintype ι]

private lemma measurable_tsum_ennreal_aux {α β : Type*} [MeasurableSpace α] [Countable β]
    {f : β → α → ℝ≥0∞} (hf : ∀ b, Measurable (f b)) :
    Measurable fun x => ∑' b, f b x := by
  have hfun : (fun x => ∑' b, f b x) = fun x => ⨆ s : Finset β, ∑ b ∈ s, f b x :=
    funext fun x => tsum_eq_iSup_sum
  rw [hfun]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun b _ => hf b

/-- Exact Lebesgue volume of an open sup-metric ball on `ι → ℝ`. -/
private lemma volume_ball_pi (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (2 * r) ^ Fintype.card ι := by
  rw [ball_pi x hr, volume_pi, Measure.pi_pi]
  simp only [Real.ball_eq_Ioo, Real.volume_Ioo,
    show ∀ a : ℝ, a + r - (a - r) = 2 * r by intro a; ring, Finset.prod_const, Finset.card_univ]

/-- The `5`-dilate of a shifted dyadic cube containing `x` lies inside `ball x (4 * 2^k)`. -/
private lemma fiveCube_subset_ball_four {ω : ι → Fin 3} {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ shiftedDyadicCube ω k m) :
    fiveCube ω k m ⊆ ball x (4 * (2 : ℝ) ^ k) := by
  intro y hy
  rw [fiveCube_def, mem_closedBall] at hy
  have hxc : dist x (shiftedCenter ω k m) ≤ (2 : ℝ) ^ k / 2 :=
    mem_closedBall.mp (shiftedDyadicCube_subset_closedBall ω k m hx)
  rw [mem_ball]
  have htri : dist y x ≤ dist y (shiftedCenter ω k m) + dist x (shiftedCenter ω k m) :=
    dist_triangle_right y x (shiftedCenter ω k m)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  linarith

/-- Volume of `ball x (4 * 2^k)` equals `8^d * volume (shiftedDyadicCube ω k m)`. -/
private lemma volume_ball_four_eq (ω : ι → Fin 3) (k : ℤ) (m : ι → ℤ) (x : ι → ℝ) :
    volume (ball x (4 * (2 : ℝ) ^ k)) =
      (8 : ℝ≥0∞) ^ Fintype.card ι * volume (shiftedDyadicCube ω k m) := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [volume_ball_pi x (by positivity), volume_shiftedDyadicCube ω k m,
    show (2 : ℝ) * (4 * (2 : ℝ) ^ k) = 8 * (2 : ℝ) ^ k by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow, ENNReal.ofReal_pow hk.le]

/-- `L¹` norm of `h` on `fiveCube ω k m` is bounded by `8^d * |Q| * M h x`. -/
private lemma setLIntegral_fiveCube_le {H : Type*} [NormedAddCommGroup H]
    {ω : ι → Fin 3} {k : ℤ} {m : ι → ℤ} {x : ι → ℝ} (hx : x ∈ shiftedDyadicCube ω k m)
    (h : (ι → ℝ) → H) :
    ∫⁻ y in fiveCube ω k m, ‖h y‖ₑ ≤
      (8 : ℝ≥0∞) ^ Fintype.card ι * volume (shiftedDyadicCube ω k m) *
        TauCeti.maximalFunction volume h x := by
  calc ∫⁻ y in fiveCube ω k m, ‖h y‖ₑ
      ≤ ∫⁻ y in ball x (4 * (2 : ℝ) ^ k), ‖h y‖ₑ :=
        lintegral_mono_set (fiveCube_subset_ball_four hx)
    _ ≤ volume (ball x (4 * (2 : ℝ) ^ k)) * TauCeti.maximalFunction volume h x :=
        TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
    _ = (8 : ℝ≥0∞) ^ Fintype.card ι * volume (shiftedDyadicCube ω k m) *
          TauCeti.maximalFunction volume h x := by rw [volume_ball_four_eq ω k m x]

/-- Cauchy–Schwarz finiteness: every `L²` function has finite `L¹` integral on a finite-measure
set. -/
theorem setLIntegral_enorm_lt_top_of_memLp {H : Type*} [NormedAddCommGroup H]
    (f : Lp H 2 (volume : Measure (ι → ℝ))) {S : Set (ι → ℝ)} (hS : volume S < ∞) :
    ∫⁻ x in S, ‖f x‖ₑ < ∞ := by
  have hf2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) < ∞ := by
    have hlt := Lp.eLpNorm_lt_top f
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ∞ hlt
  have h1 : ∀ x, ‖f x‖ₑ = ‖f x‖ₑ * (1 : ℝ≥0∞) := fun x => (mul_one _).symm
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two
    (Lp.aestronglyMeasurable f).eNorm.restrict (aemeasurable_const (b := (1 : ℝ≥0∞)))
  calc ∫⁻ x in S, ‖f x‖ₑ
      = ∫⁻ x in S, ‖f x‖ₑ * 1 := lintegral_congr h1
    _ ≤ (∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∫⁻ _ in S, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hcs
    _ < ∞ := by
        refine ENNReal.mul_lt_top ?_ ?_
        · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
            ((setLIntegral_le_lintegral S _).trans_lt hf2).ne
        · simp only [ENNReal.one_rpow, setLIntegral_one]
          exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hS.ne

end BallVolumeHelpers

/-! ### 2. Grand Maximal Truncated Operator and Weak-`(1, 1)` Bound -/

section GrandMaximal

variable {ι H G : Type*} [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The countable shifted-dyadic **grand maximal truncated operator** of `T'` along grid `ω`:
at `x`, it takes the supremum over all scales `k : ℤ` of the essential supremum on
`Q^ω(k, m_k(x))` of `‖T' (h · 1_{(5 Q)^c})‖ₑ`. -/
noncomputable def grandMaximalOp
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    (ω : ι → Fin 3) (h : Lp H 2 (volume : Measure (ι → ℝ))) (x : ι → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, essSup
    (fun ξ => ‖T' (lpIndicator (fiveCube ω k (shiftedDyadicIndex ω k x))ᶜ
      (measurableSet_fiveCube ω k (shiftedDyadicIndex ω k x)).compl h) ξ‖ₑ)
    (volume.restrict (shiftedDyadicCube ω k (shiftedDyadicIndex ω k x)))

/-- Definitional unfolding of `MeasureTheory.grandMaximalOp`. -/
theorem grandMaximalOp_def
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    (ω : ι → Fin 3) (h : Lp H 2 (volume : Measure (ι → ℝ))) (x : ι → ℝ) :
    grandMaximalOp T' ω h x = ⨆ k : ℤ, essSup
      (fun ξ => ‖T' (lpIndicator (fiveCube ω k (shiftedDyadicIndex ω k x))ᶜ
        (measurableSet_fiveCube ω k (shiftedDyadicIndex ω k x)).compl h) ξ‖ₑ)
      (volume.restrict (shiftedDyadicCube ω k (shiftedDyadicIndex ω k x))) :=
  rfl

/-- Each cube `Q^ω(k, m)` containing `x` contributes to `grandMaximalOp T' ω h x`. -/
theorem essSup_le_grandMaximalOp
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    (ω : ι → Fin 3) (h : Lp H 2 (volume : Measure (ι → ℝ))) {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ shiftedDyadicCube ω k m) :
    essSup (fun ξ => ‖T' (lpIndicator (fiveCube ω k m)ᶜ
        (measurableSet_fiveCube ω k m).compl h) ξ‖ₑ)
      (volume.restrict (shiftedDyadicCube ω k m)) ≤ grandMaximalOp T' ω h x := by
  rw [grandMaximalOp_def, ← mem_shiftedDyadicCube.mp hx]
  exact le_iSup (fun j : ℤ => essSup
    (fun ξ => ‖T' (lpIndicator (fiveCube ω j (shiftedDyadicIndex ω j x))ᶜ
      (measurableSet_fiveCube ω j (shiftedDyadicIndex ω j x)).compl h) ξ‖ₑ)
    (volume.restrict (shiftedDyadicCube ω j (shiftedDyadicIndex ω j x)))) k

/-- `grandMaximalOp` of the zero function vanishes identically. -/
theorem grandMaximalOp_zero
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    (ω : ι → Fin 3) (x : ι → ℝ) :
    grandMaximalOp T' ω 0 x = 0 := by
  rw [grandMaximalOp_def]
  refine le_antisymm (iSup_le fun k => ?_) zero_le
  rw [lpIndicator_zero, map_zero]
  refine essSup_le_of_ae_le 0 ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero G 2 (volume : Measure (ι → ℝ)))] with ξ hξ
  rw [hξ, Pi.zero_apply, eNorm_zero]

/-- `grandMaximalOp T' ω h` is Borel measurable. -/
theorem measurable_grandMaximalOp
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    (ω : ι → Fin 3) (h : Lp H 2 (volume : Measure (ι → ℝ))) :
    Measurable (grandMaximalOp T' ω h) := by
  have hfun : grandMaximalOp T' ω h = fun x => ⨆ k : ℤ, ∑' m : ι → ℤ,
      (shiftedDyadicCube ω k m).indicator (fun _ => essSup
        (fun ξ => ‖T' (lpIndicator (fiveCube ω k m)ᶜ
          (measurableSet_fiveCube ω k m).compl h) ξ‖ₑ)
        (volume.restrict (shiftedDyadicCube ω k m))) x := by
    ext x
    rw [grandMaximalOp_def]
    refine iSup_congr fun k => ?_
    symm
    refine (tsum_eq_single (shiftedDyadicIndex ω k x) fun m hm =>
      indicator_of_notMem (fun hx => hm (mem_shiftedDyadicCube.mp hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_index ω k x) _
  rw [hfun]
  exact Measurable.iSup fun k => measurable_tsum_ennreal_aux fun m =>
    measurable_const.indicator (measurableSet_shiftedDyadicCube ω k m)

/-- **Kernel oscillation on dyadic annuli**: for compactly supported `h ∈ L²`, on any cube
`R = Q^ω(k, m)` containing `x`, the truncated operator `T'(h · 1_{(5R)^c})` varies by at most
`C_osc * M h x` between almost every pair `ξ, ξ' ∈ R`. -/
private lemma ae_oscillation_fiveCube_compl
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ : ℝ≥0} {δ : ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-((Fintype.card ι : ℝ) + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (ω : ι → Fin 3) {h : Lp H 2 (volume : Measure (ι → ℝ))} {K₀ : Set (ι → ℝ)}
    (hK₀ : IsCompact K₀) (hh_supp : ∀ᵐ y, y ∉ K₀ → h y = 0)
    {k : ℤ} {m : ι → ℤ} {x : ι → ℝ} (hx : x ∈ shiftedDyadicCube ω k m) :
    let h_out := lpIndicator (fiveCube ω k m)ᶜ (measurableSet_fiveCube ω k m).compl h
    ∀ᵐ ξ ∂volume.restrict (shiftedDyadicCube ω k m),
      ∀ᵐ ξ' ∂volume.restrict (shiftedDyadicCube ω k m),
        ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤
          ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) / (1 - (2 : ℝ) ^ (-δ))) *
            TauCeti.maximalFunction volume h x := by
  intro h_out
  set R := shiftedDyadicCube ω k m
  set F5 := fiveCube ω k m
  set c := shiftedCenter ω k m
  have hR_meas : MeasurableSet R := measurableSet_shiftedDyadicCube ω k m
  have hF5_meas : MeasurableSet F5 := measurableSet_fiveCube ω k m
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- Compact support `s = K₀ ∩ (ball c (5 * 2^k / 2))ᶜ` disjoint from `R`
  set s : Set (ι → ℝ) := K₀ ∩ (ball c (5 * (2 : ℝ) ^ k / 2))ᶜ
  have hs_comp : IsCompact s := hK₀.inter_right isOpen_ball.isClosed_compl
  have hh_out_supp : ∀ᵐ y, y ∉ s → h_out y = 0 := by
    filter_upwards [coeFn_lpIndicator F5ᶜ hF5_meas.compl h, hh_supp] with y hy_ind hyK hnot
    rw [hy_ind]
    by_cases hyF : y ∈ F5ᶜ
    · have hyK' : y ∉ K₀ := fun hmem => hnot ⟨hmem, fun hball =>
        hyF (by change y ∈ fiveCube ω k m; rw [fiveCube_def]; exact ball_subset_closedBall hball)⟩
      rw [indicator_of_mem hyF, hyK hyK']
    · exact indicator_of_notMem hyF _
  have hR_not_s : ∀ ξ ∈ R, ξ ∉ s := fun ξ hξ hmem => by
    have hξc : dist ξ c ≤ (2 : ℝ) ^ k / 2 :=
      mem_closedBall.mp (shiftedDyadicCube_subset_closedBall ω k m hξ)
    have hlt : dist ξ c < 5 * (2 : ℝ) ^ k / 2 := by linarith
    exact hmem.2 (mem_ball.mpr hlt)
  -- `h_out` is integrable because it vanishes outside compact `K₀`
  have hh_out_L1 : ∫⁻ y, ‖h_out y‖ₑ < ∞ := by
    have hle : ∫⁻ y, ‖h_out y‖ₑ ≤ ∫⁻ y in K₀, ‖h y‖ₑ := by
      rw [← lintegral_indicator hK₀.measurableSet]
      refine lintegral_mono_ae ?_
      filter_upwards [coeFn_lpIndicator F5ᶜ hF5_meas.compl h, hh_supp] with y hy hyK
      rw [hy]
      by_cases hyK0 : y ∈ K₀
      · rw [indicator_of_mem hyK0]
        by_cases hyF : y ∈ F5ᶜ <;> simp [hyF]
      · rw [indicator_of_notMem hyK0]
        by_cases hyF : y ∈ F5ᶜ <;> simp [hyF, hyK hyK0]
    exact hle.trans_lt (setLIntegral_enorm_lt_top_of_memLp h hK₀.measure_lt_top)
  -- For every `ξ ∈ R`, `y ↦ K' ξ y (h_out y)` is integrable
  have hint : ∀ ξ ∈ R, Integrable (fun y => K' ξ y (h_out y)) volume := by
    intro ξ hξ
    refine ⟨(ContinuousLinearMap.apply ℝ G).aestronglyMeasurable_comp₂
      (Lp.aestronglyMeasurable h_out)
      (hK'_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    set B : ℝ := (C₀ : ℝ) * (2 * (2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ))
    have hB_nn : 0 ≤ B := by positivity
    have hae : ∀ᵐ y, ‖K' ξ y (h_out y)‖ₑ ≤ ENNReal.ofReal B * ‖h_out y‖ₑ := by
      filter_upwards [ae_eq_zero_of_notMem_lpIndicator F5ᶜ hF5_meas.compl h] with y hy
      by_cases hyF : y ∈ F5ᶜ
      · have hdist : 2 * (2 : ℝ) ^ k < dist ξ y :=
          two_mul_zpow_lt_dist_of_notMem_fiveCube hξ hyF
        have hne : ξ ≠ y := fun heq => by subst heq; linarith [dist_self ξ]
        have hKbd : ‖K' ξ y‖ ≤ B := (hsize ξ y hne).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hdist.le
              (neg_nonpos.mpr (Nat.cast_nonneg _)))
            C₀.coe_nonneg)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB_nn]
        exact ENNReal.ofReal_le_ofReal
          ((ContinuousLinearMap.le_opNorm (K' ξ y) (h_out y)).trans
            (mul_le_mul_of_nonneg_right hKbd (norm_nonneg _)))
      · rw [hy hyF, map_zero, eNorm_zero]; exact zero_le
    exact (lintegral_mono_ae hae).trans_lt <| by
      rw [lintegral_const_mul'' _ (Lp.aestronglyMeasurable h_out).eNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_out_L1
  -- Representation a.e. on `R`
  have hrep_R : ∀ᵐ ξ ∂volume.restrict R, ξ ∈ R ∧ T' h_out ξ = ∫ y, K' ξ y (h_out y) := by
    filter_upwards [ae_restrict_mem hR_meas, ae_restrict_of_ae (hrep h_out s hs_comp hh_out_supp)]
      with ξ hξ hTξ
    exact ⟨hξ, hTξ (hR_not_s ξ hξ)⟩
  filter_upwards [hrep_R] with ξ ⟨hξR, hTξ⟩
  filter_upwards [hrep_R] with ξ' ⟨hξ'R, hTξ'⟩
  -- Subtract the two Bochner integrals
  have hsub : T' h_out ξ - T' h_out ξ' = ∫ y, (K' ξ y - K' ξ' y) (h_out y) := by
    rw [hTξ, hTξ', ← integral_sub (hint ξ hξR) (hint ξ' hξ'R)]
    exact integral_congr_ae (.of_forall fun y => by simp)
  -- Dyadic annuli decomposition of `{y | 2 * 2^k < dist x y}`
  let A : ℕ → Set (ι → ℝ) := fun j =>
    {y | (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k < dist x y ∧
      dist x y ≤ (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ k}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j =>
    (measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
  have hcov : F5ᶜ ⊆ ⋃ j : ℕ, A j := by
    intro y hy
    have hgt : 2 * (2 : ℝ) ^ k < dist x y := two_mul_zpow_lt_dist_of_notMem_fiveCube hx hy
    have hex : ∃ n : ℕ, dist x y ≤ (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ k := by
      obtain ⟨N, hN⟩ := exists_nat_gt (dist x y / (2 : ℝ) ^ k)
      refine ⟨N, ?_⟩
      have hpow : (N : ℝ) ≤ (2 : ℝ) ^ (N + 2) := by
        have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N 2)
        exact h1.trans h2
      have hdiv := (div_lt_iff₀ hk_pos).mp hN
      nlinarith
    classical
    refine mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases h0 : Nat.find hex with
    | zero => simpa [h0] using hgt
    | succ j' =>
      have hnot := Nat.find_min hex (show j' < Nat.find hex by omega)
      push Not at hnot
      simpa [Nat.succ_eq_add_one] using hnot
  have hd_nn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (-δ) := by positivity
  have h2d_lt1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
  -- Pointwise bound on each annulus `A j`
  have hAnn_pt : ∀ (j : ℕ) (y : ι → ℝ), y ∈ F5ᶜ → y ∈ A j →
      ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ ≤
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) *
          (2 : ℝ) ^ (-(j : ℝ) * δ) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ))) * ‖h_out y‖ₑ := by
    intro j y hyF hyA
    have hξξ' : dist ξ ξ' < (2 : ℝ) ^ k := dist_lt_of_mem_shiftedDyadicCube hξR hξ'R
    have hxξ' : dist x ξ' < (2 : ℝ) ^ k := dist_lt_of_mem_shiftedDyadicCube hx hξ'R
    have hξ'y : 2 * (2 : ℝ) ^ k < dist ξ' y := two_mul_zpow_lt_dist_of_notMem_fiveCube hξ'R hyF
    have hxy : 2 * (2 : ℝ) ^ k < dist x y := two_mul_zpow_lt_dist_of_notMem_fiveCube hx hyF
    have hcond : 2 * dist ξ ξ' < dist ξ' y := by linarith
    have hhalf : dist x y / 2 ≤ dist ξ' y := by linarith [dist_triangle x ξ' y]
    have hxy_pos : 0 < dist x y := by linarith
    have hlo : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k < dist x y := hyA.1
    have hlo_pos : 0 < (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k := by positivity
    have hK_bd : ‖K' ξ y - K' ξ' y‖ ≤
        (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) *
          (2 : ℝ) ^ (-(j : ℝ) * δ) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) := by
      have h1 := hsmooth₁ ξ ξ' y hcond
      have h2 : dist ξ ξ' ^ δ ≤ ((2 : ℝ) ^ k) ^ δ :=
        Real.rpow_le_rpow dist_nonneg hξξ'.le hδ.le
      have h3 : dist ξ' y ^ (-((Fintype.card ι : ℝ) + δ)) ≤
          (dist x y / 2) ^ (-((Fintype.card ι : ℝ) + δ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      have h4 : (dist x y / 2) ^ (-((Fintype.card ι : ℝ) + δ)) =
          (2 : ℝ) ^ ((Fintype.card ι : ℝ) + δ) * dist x y ^ (-((Fintype.card ι : ℝ) + δ)) := by
        rw [Real.div_rpow hxy_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          neg_neg, mul_comm]
      have h5 : dist x y ^ (-((Fintype.card ι : ℝ) + δ)) ≤
          ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k) ^ (-((Fintype.card ι : ℝ) + δ)) :=
        Real.rpow_le_rpow_of_nonpos hlo_pos hlo.le (by linarith)
      have h6 : ((2 : ℝ) ^ k) ^ δ *
            ((2 : ℝ) ^ ((Fintype.card ι : ℝ) + δ) *
              ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k) ^ (-((Fintype.card ι : ℝ) + δ))) =
          (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * δ) *
            ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hk_pos.le,
          ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul zero_le_two]
        have he1 : ((2 : ℝ) ^ k) ^ δ * ((2 : ℝ) ^ k) ^ (-((Fintype.card ι : ℝ) + δ)) =
            ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        have he2 : (2 : ℝ) ^ ((Fintype.card ι : ℝ) + δ) *
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * -((Fintype.card ι : ℝ) + δ)) =
            (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * δ) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        calc ((2 : ℝ) ^ k) ^ δ * ((2 : ℝ) ^ ((Fintype.card ι : ℝ) + δ) *
              ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * -((Fintype.card ι : ℝ) + δ)) *
                ((2 : ℝ) ^ k) ^ (-((Fintype.card ι : ℝ) + δ))))
            = ((2 : ℝ) ^ ((Fintype.card ι : ℝ) + δ) *
                (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * -((Fintype.card ι : ℝ) + δ))) *
              (((2 : ℝ) ^ k) ^ δ * ((2 : ℝ) ^ k) ^ (-((Fintype.card ι : ℝ) + δ))) := by ring
          _ = _ := by rw [he1, he2]
      calc ‖K' ξ y - K' ξ' y‖
          ≤ (C₁ : ℝ) * (dist ξ ξ' ^ δ * dist ξ' y ^ (-((Fintype.card ι : ℝ) + δ))) := h1
        _ ≤ (C₁ : ℝ) * (((2 : ℝ) ^ k) ^ δ *
              ((2 : ℝ) ^ ((Fintype.card ι : ℝ) + δ) *
                ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ k) ^ (-((Fintype.card ι : ℝ) + δ)))) := by
            gcongr
            exact h3.trans (h4.le.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
        _ = _ := by rw [h6]; ring
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((ContinuousLinearMap.le_opNorm (K' ξ y - K' ξ' y) (h_out y)).trans
        (mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)))
  -- Sum over annuli `A j`
  have hAnn_sum : ∀ j : ℕ,
      ∫⁻ y in A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ ≤
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-δ))) ^ j * TauCeti.maximalFunction volume h x := by
    intro j
    set coef : ℝ := (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) *
      (2 : ℝ) ^ (-(j : ℝ) * δ) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ))
    have hcoef_nn : 0 ≤ coef := by positivity
    have hae_j : ∀ᵐ y ∂volume.restrict (A j),
        ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ ≤ ENNReal.ofReal coef * ‖h y‖ₑ := by
      filter_upwards [ae_restrict_mem (hA_meas j),
        ae_restrict_of_ae (coeFn_lpIndicator F5ᶜ hF5_meas.compl h)] with y hyA hy_ind
      by_cases hyF : y ∈ F5ᶜ
      · refine (hAnn_pt j y hyF hyA).trans ?_
        rw [hy_ind, indicator_of_mem hyF]
      · rw [hy_ind, indicator_of_notMem hyF, map_zero, eNorm_zero]; exact zero_le
    have hsub_ball : A j ⊆ ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k) := by
      intro y hy
      rw [mem_ball, dist_comm]
      have h1 : (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ k < (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k := by
        have hlt : (2 : ℝ) ^ (j + 2) < (2 : ℝ) ^ (j + 3) :=
          pow_lt_pow_right₀ one_lt_two (by omega)
        exact mul_lt_mul_of_pos_right hlt hk_pos
      exact hy.2.trans_lt h1
    have hvol : volume (ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k)) =
        ENNReal.ofReal ((2 : ℝ) ^ (4 * Fintype.card ι) *
          (2 : ℝ) ^ ((j : ℝ) * (Fintype.card ι : ℝ)) *
          ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ)) := by
      rw [volume_ball_pi x (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [mul_pow, mul_pow, ← pow_mul, ← mul_assoc,
        ← Real.rpow_natCast ((2 : ℝ) ^ k),
        ← Real.rpow_natCast (2 : ℝ) ((j + 3) * Fintype.card ι),
        ← Real.rpow_natCast (2 : ℝ) (Fintype.card ι),
        ← Real.rpow_natCast (2 : ℝ) (4 * Fintype.card ι),
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    have hprod : ENNReal.ofReal coef * volume (ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k)) =
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-δ))) ^ j := by
      rw [hvol, ← ENNReal.ofReal_mul hcoef_nn, ← ENNReal.ofReal_pow h2d_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) *
          (2 : ℝ) ^ ((j : ℝ) * (Fintype.card ι : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      have h2 : ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) *
          ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ) = 1 := by
        rw [← Real.rpow_add hk_pos]; simp
      have h3 : (2 : ℝ) ^ (-(j : ℝ) * δ) = ((2 : ℝ) ^ (-δ)) ^ j := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      dsimp only [coef]
      calc (C₁ : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) *
            (2 : ℝ) ^ (-(j : ℝ) * δ) * ((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) *
            ((2 : ℝ) ^ (4 * Fintype.card ι) * (2 : ℝ) ^ ((j : ℝ) * (Fintype.card ι : ℝ)) *
              ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ))
          = (C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) * (2 : ℝ) ^ (-(j : ℝ) * δ) *
            ((2 : ℝ) ^ (-(j : ℝ) * (Fintype.card ι : ℝ)) *
              (2 : ℝ) ^ ((j : ℝ) * (Fintype.card ι : ℝ))) *
            (((2 : ℝ) ^ k) ^ (-(Fintype.card ι : ℝ)) *
              ((2 : ℝ) ^ k) ^ (Fintype.card ι : ℝ)) := by ring
        _ = (C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) * ((2 : ℝ) ^ (-δ)) ^ j := by
            rw [h1, h2, h3, mul_one, mul_one]
    calc ∫⁻ y in A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ
        ≤ ∫⁻ y in A j, ENNReal.ofReal coef * ‖h y‖ₑ := lintegral_mono_ae hae_j
      _ = ENNReal.ofReal coef * ∫⁻ y in A j, ‖h y‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal coef * ∫⁻ y in ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k), ‖h y‖ₑ :=
          mul_le_mul_right (lintegral_mono_set hsub_ball) _
      _ ≤ ENNReal.ofReal coef *
            (volume (ball x ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ k)) *
              TauCeti.maximalFunction volume h x) :=
          mul_le_mul_right
            (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne) _
      _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-δ))) ^ j * TauCeti.maximalFunction volume h x := by
          rw [← mul_assoc, hprod]
  -- Combine Bochner norm bound with the geometric series
  calc ‖T' h_out ξ - T' h_out ξ'‖ₑ
      = ‖∫ y, (K' ξ y - K' ξ' y) (h_out y)‖ₑ := by rw [hsub]
    _ ≤ ∫⁻ y, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y in F5ᶜ, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := by
        rw [← lintegral_indicator hF5_meas.compl]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_eq_zero_of_notMem_lpIndicator F5ᶜ hF5_meas.compl h] with y hy
        by_cases hyF : y ∈ F5ᶜ
        · rw [indicator_of_mem hyF]
        · rw [indicator_of_notMem hyF, hy hyF, map_zero, eNorm_zero]
    _ ≤ ∫⁻ y in ⋃ j : ℕ, A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := lintegral_mono_set hcov
    _ ≤ ∑' j : ℕ, ∫⁻ y in A j, ‖(K' ξ y - K' ξ' y) (h_out y)‖ₑ := lintegral_iUnion_le A _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-δ))) ^ j * TauCeti.maximalFunction volume h x :=
        tsum_le_tsum hAnn_sum
    _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι)) *
          (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-δ))) ^ j) *
          TauCeti.maximalFunction volume h x := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) / (1 - (2 : ℝ) ^ (-δ))) *
          TauCeti.maximalFunction volume h x := by
        congr 1
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h2d_pos.le,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr h2d_lt1),
          ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

/-- **Pointwise domination of `grandMaximalOp`** by the Hardy–Littlewood maximal function and
the square of the shifted dyadic maximal function of `‖T' h‖ₑ ^ (1/2)`. -/
private lemma grandMaximalOp_le_maximalFunction_add
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {δ : ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-((Fintype.card ι : ℝ) + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (ω : ι → Fin 3) {h : Lp H 2 (volume : Measure (ι → ℝ))} {K₀ : Set (ι → ℝ)}
    (hK₀ : IsCompact K₀) (hh_supp : ∀ᵐ y, y ∉ K₀ → h y = 0) (x : ι → ℝ) :
    grandMaximalOp T' ω h x ≤
      (ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) / (1 - (2 : ℝ) ^ (-δ))) +
        3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι) *
          TauCeti.maximalFunction volume h x +
        9 * (shiftedDyadicMaximal ω volume (fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)) x) ^ (2 : ℝ) := by
  set C_osc : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) / (1 - (2 : ℝ) ^ (-δ)))
  set C_wk : ℝ≥0∞ := 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι
  set M₁ : ℝ≥0∞ := TauCeti.maximalFunction volume h x
  set M₂ : ℝ≥0∞ := shiftedDyadicMaximal ω volume (fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)) x
  have hCwk_pos : C_wk ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (by simp)) (pow_ne_zero _ (by norm_num))
  rcases eq_or_ne M₁ ∞ with hM₁ | hM₁
  · rw [hM₁, ENNReal.mul_top (by simp [hCwk_pos]), top_add]; exact le_top
  rcases eq_or_ne M₂ ∞ with hM₂ | hM₂
  · rw [hM₂, ENNReal.top_rpow_of_pos two_pos, ENNReal.mul_top (by norm_num), add_top]; exact le_top
  rw [grandMaximalOp_def]
  refine iSup_le fun k => ?_
  set m := shiftedDyadicIndex ω k x
  set R := shiftedDyadicCube ω k m
  set F5 := fiveCube ω k m
  have hxR : x ∈ R := mem_shiftedDyadicCube_index ω k x
  have hR_meas : MeasurableSet R := measurableSet_shiftedDyadicCube ω k m
  have hR_pos : 0 < volume R := volume_shiftedDyadicCube_pos ω k m
  have hR_fin : volume R ≠ ∞ := volume_shiftedDyadicCube_ne_top ω k m
  set h_in := lpIndicator F5 (measurableSet_fiveCube ω k m) h
  set h_out := lpIndicator F5ᶜ (measurableSet_fiveCube ω k m).compl h
  set t₁ : ℝ≥0∞ := C_wk * M₁
  set t₂ : ℝ≥0∞ := 9 * M₂ ^ (2 : ℝ)
  have ht₁_fin : t₁ ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ hM₁
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp))
      (ENNReal.pow_ne_top (by norm_num))
  -- Split `T' h = T' h_in + T' h_out`
  have hsplit : ∀ᵐ ξ' ∂volume.restrict R, T' h_out ξ' = T' h ξ' - T' h_in ξ' := by
    have hsum : T' h_in + T' h_out = T' h := by
      rw [← map_add, lpIndicator_add_compl F5 (measurableSet_fiveCube ω k m) h]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (T' h_in) (T' h_out))] with ξ' hξ'
    have heq : (T' h_in + T' h_out) ξ' = T' h ξ' := by rw [hsum]
    rw [← heq, hξ', Pi.add_apply, add_sub_cancel_left]
  -- Bad set `B₁ = {ξ' ∈ R | t₁ < ‖T' h_in ξ'‖ₑ}` has measure `≤ volume R / 3`
  set B₁ : Set (ι → ℝ) := R ∩ {ξ' | t₁ < ‖T' h_in ξ'‖ₑ}
  have hB₁ : volume B₁ ≤ volume R / 3 := by
    have hin_L1 : ∫⁻ y, ‖h_in y‖ₑ ≤ (8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁ := by
      rw [lintegral_enorm_lpIndicator]
      exact setLIntegral_fiveCube_le hxR h
    rcases eq_or_ne M₁ 0 with hM₁0 | hM₁0
    · rw [hM₁0, mul_zero, nonpos_iff_eq_zero] at hin_L1
      have h0 : h_in = 0 := lp_eq_zero_of_lintegral_enorm_eq_zero hin_L1
      have hT0 : ∀ᵐ ξ', ‖T' h_in ξ'‖ₑ = 0 := by
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero G 2 (volume : Measure (ι → ℝ))] with ξ' hξ'
        rw [hξ', Pi.zero_apply, eNorm_zero]
      have hnull : volume B₁ = 0 := by
        refine measure_mono_null (t := {ξ' | ‖T' h_in ξ'‖ₑ ≠ 0}) ?_ ?_
        · intro ξ' hξ'
          simp only [mem_ofPred_eq]
          intro hzero
          have hlt : t₁ < ‖T' h_in ξ'‖ₑ := hξ'.2
          rw [hzero] at hlt
          exact not_lt_zero hlt
        · rw [ae_iff] at hT0; exact hT0
      rw [hnull]; exact zero_le
    · have ht₁_pos : t₁ ≠ 0 := mul_ne_zero hCwk_pos hM₁0
      have hwk := hweak h_in t₁
      have hle : t₁ * volume B₁ ≤ t₁ * (volume R / 3) := by
        calc t₁ * volume B₁
            ≤ t₁ * volume {ξ' | t₁ < ‖T' h_in ξ'‖ₑ} :=
              mul_le_mul_right (measure_mono inter_subset_right) t₁
          _ ≤ (A_T : ℝ≥0∞) * ∫⁻ y, ‖h_in y‖ₑ := hwk
          _ ≤ ((A_T : ℝ≥0∞) + 1) * ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁) :=
              mul_le_mul' le_self_add hin_L1
          _ = t₁ * (volume R / 3) := by
              dsimp only [t₁, C_wk]
              rw [ENNReal.div_eq_inv_mul]
              have h3 : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
              calc ((A_T : ℝ≥0∞) + 1) * ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁)
                  = (3 * (3 : ℝ≥0∞)⁻¹) * ((A_T : ℝ≥0∞) + 1) *
                      ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * M₁) := by rw [h3, one_mul]
                _ = 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι * M₁ *
                      ((3 : ℝ≥0∞)⁻¹ * volume R) := by ring
      exact (ENNReal.mul_le_mul_iff_right ht₁_pos ht₁_fin).mp hle
  -- Bad set `B₂ = {ξ' ∈ R | t₂ < ‖T' h ξ'‖ₑ}` has measure `≤ volume R / 3`
  set B₂ : Set (ι → ℝ) := R ∩ {ξ' | t₂ < ‖T' h ξ'‖ₑ}
  have hB₂ : volume B₂ ≤ volume R / 3 := by
    have havg : ∫⁻ y in R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) ≤ volume R * M₂ := by
      rw [← measure_mul_setLAverage _ hR_fin]
      exact mul_le_mul_right (setLAverage_le_shiftedDyadicMaximal ω volume _ hxR) _
    rcases eq_or_ne M₂ 0 with hM₂0 | hM₂0
    · rw [hM₂0, mul_zero, nonpos_iff_eq_zero] at havg
      have hae0 : ∀ᵐ y ∂volume.restrict R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) = 0 :=
        (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable (T' h)).eNorm.pow_const _).restrict).mp
          havg
      have hnull : volume B₂ = 0 := by
        rw [show volume B₂ = (volume.restrict R) {ξ' | t₂ < ‖T' h ξ'‖ₑ} by
          rw [Measure.restrict_apply' hR_meas, inter_comm]]
        refine measure_mono_null (t := {ξ' | ‖T' h ξ'‖ₑ ^ ((1 : ℝ) / 2) ≠ 0}) ?_ ?_
        · intro ξ' hξ'
          simp only [mem_ofPred_eq]
          intro hzero
          have h0 : ‖T' h ξ'‖ₑ = 0 := by
            have := (ENNReal.rpow_eq_zero_iff.mp hzero).resolve_right (by norm_num)
            exact this.1
          have hlt : t₂ < ‖T' h ξ'‖ₑ := hξ'
          rw [h0] at hlt
          exact not_lt_zero hlt
        · rw [ae_iff] at hae0; exact hae0
      rw [hnull]; exact zero_le
    · have h3M_pos : 3 * M₂ ≠ 0 := mul_ne_zero (by norm_num) hM₂0
      have h3M_fin : 3 * M₂ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hM₂
      have hsub : B₂ ⊆ {ξ' ∈ R | 3 * M₂ ≤ ‖T' h ξ'‖ₑ ^ ((1 : ℝ) / 2)} := by
        intro ξ' ⟨hξ'R, hlt⟩
        refine ⟨hξ'R, ?_⟩
        have hsq : (3 * M₂) ^ (2 : ℝ) = t₂ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
          norm_num [t₂]
        have hlt2 : (3 * M₂) ^ (2 : ℝ) < ‖T' h ξ'‖ₑ := by rwa [hsq]
        have hr := ENNReal.rpow_le_rpow hlt2.le (show (0 : ℝ) ≤ 1 / 2 by positivity)
        rw [← ENNReal.rpow_mul] at hr
        simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hr
      have hmarkov : (3 * M₂) * volume B₂ ≤ ∫⁻ y in R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) := by
        calc (3 * M₂) * volume B₂
            ≤ (3 * M₂) * (volume.restrict R) {ξ' | 3 * M₂ ≤ ‖T' h ξ'‖ₑ ^ ((1 : ℝ) / 2)} := by
              rw [Measure.restrict_apply' hR_meas, inter_comm]
              exact mul_le_mul_right (measure_mono hsub) _
          _ ≤ ∫⁻ y in R, ‖T' h y‖ₑ ^ ((1 : ℝ) / 2) :=
              mul_meas_ge_le_lintegral₀
                ((Lp.aestronglyMeasurable (T' h)).eNorm.pow_const _).restrict (3 * M₂)
      have hle : (3 * M₂) * volume B₂ ≤ (3 * M₂) * (volume R / 3) := by
        refine hmarkov.trans (havg.trans_eq ?_)
        rw [ENNReal.div_eq_inv_mul]
        have h3 : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        calc volume R * M₂ = (3 * (3 : ℝ≥0∞)⁻¹) * volume R * M₂ := by rw [h3, one_mul]
          _ = 3 * M₂ * ((3 : ℝ≥0∞)⁻¹ * volume R) := by ring
      exact (ENNReal.mul_le_mul_iff_right h3M_pos h3M_fin).mp hle
  -- Bound `essSup` via `essSup_le_of_ae_le` using a good point `ξ' ∈ R \ (B₁ ∪ B₂)`
  have hosc := ae_oscillation_fiveCube_compl T' hK'_meas hδ hsize hsmooth₁ hrep ω hK₀ hh_supp hxR
  refine (essSup_le_of_ae_le (C_osc * M₁ + t₁ + t₂) ?_).trans_eq (by ring)
  filter_upwards [hosc] with ξ hξ_osc
  -- Show there exists `ξ' ∈ R \ (B₁ ∪ B₂)` satisfying both `hξ_osc` and `hsplit`
  have hgood_ae : ∀ᵐ ξ' ∂volume.restrict R,
      ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤ C_osc * M₁ ∧ T' h_out ξ' = T' h ξ' - T' h_in ξ' :=
    hξ_osc.and hsplit
  set Good : Set (ι → ℝ) :=
    R ∩ {ξ' | ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤ C_osc * M₁ ∧ T' h_out ξ' = T' h ξ' - T' h_in ξ'}
  have hGood_eq : volume Good = volume R := by
    have h1 : (volume.restrict R) {ξ' | ‖T' h_out ξ - T' h_out ξ'‖ₑ ≤ C_osc * M₁ ∧
        T' h_out ξ' = T' h ξ' - T' h_in ξ'} = (volume.restrict R) univ :=
      measure_congr (ae_eq_univ.mpr hgood_ae)
    rwa [Measure.restrict_apply' hR_meas, inter_comm, Measure.restrict_apply_univ] at h1
  have hne : (Good \ (B₁ ∪ B₂)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hle : volume R ≤ volume R / 3 + volume R / 3 := by
      calc volume R = volume Good := hGood_eq.symm
        _ ≤ volume (B₁ ∪ B₂) := measure_mono hemp
        _ ≤ volume B₁ + volume B₂ := measure_union_le B₁ B₂
        _ ≤ volume R / 3 + volume R / 3 := add_le_add hB₁ hB₂
    have h3 : volume R / 3 + volume R / 3 = (2 / 3 : ℝ≥0∞) * volume R := by
      rw [ENNReal.div_eq_inv_mul, ← add_mul, ENNReal.div_eq_inv_mul]
      have h2 : (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ * 2 := by ring
      rw [h2]
    rw [h3] at hle
    have hlt : (2 / 3 : ℝ≥0∞) * volume R < 1 * volume R :=
      ENNReal.mul_lt_mul_left hR_pos.ne' hR_fin
        (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
    rw [one_mul] at hlt
    exact not_lt_of_ge hle hlt
  obtain ⟨ξ', ⟨hξ'R, hosc_pt, hsp_pt⟩, hnotB⟩ := hne
  have hnotB₁ : ‖T' h_in ξ'‖ₑ ≤ t₁ := not_lt.mp fun hlt => hnotB (Or.inl ⟨hξ'R, hlt⟩)
  have hnotB₂ : ‖T' h ξ'‖ₑ ≤ t₂ := not_lt.mp fun hlt => hnotB (Or.inr ⟨hξ'R, hlt⟩)
  calc ‖T' h_out ξ‖ₑ
      = ‖(T' h_out ξ - T' h_out ξ') + T' h_out ξ'‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖T' h_out ξ - T' h_out ξ'‖ₑ + ‖T' h_out ξ'‖ₑ := eNorm_add_le _ _
    _ ≤ C_osc * M₁ + ‖T' h ξ' - T' h_in ξ'‖ₑ :=
        (add_le_add_left hosc_pt _).trans_eq (by rw [hsp_pt])
    _ ≤ C_osc * M₁ + (‖T' h ξ'‖ₑ + ‖T' h_in ξ'‖ₑ) := add_le_add_right (eNorm_sub_le) _
    _ ≤ C_osc * M₁ + (t₂ + t₁) := add_le_add_right (add_le_add hnotB₂ hnotB₁) _
    _ = C_osc * M₁ + t₁ + t₂ := by ring

/-- **Weak-`(1, 1)` inequality for `grandMaximalOp`** on compactly supported `h ∈ L²(ι → ℝ)`. -/
theorem mul_volume_lt_grandMaximalOp_le
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {K' : (ι → ℝ) → (ι → ℝ) → H →L[ℝ] G} {C₀ C₁ A_T : ℝ≥0} {δ : ℝ}
    (hK'_meas : StronglyMeasurable (Function.uncurry K')) (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖K' x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hsmooth₁ : ∀ x x' y, 2 * dist x x' < dist x' y →
      ‖K' x y - K' x' y‖ ≤
        C₁ * (dist x x' ^ δ * dist x' y ^ (-((Fintype.card ι : ℝ) + δ))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (s : Set (ι → ℝ)), IsCompact s →
      (∀ᵐ y, y ∉ s → f y = 0) → ∀ᵐ ξ, ξ ∉ s → T' f ξ = ∫ y, K' ξ y (f y))
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (ω : ι → Fin 3) {h : Lp H 2 (volume : Measure (ι → ℝ))} {K₀ : Set (ι → ℝ)}
    (hK₀ : IsCompact K₀) (hh_supp : ∀ᵐ y, y ∉ K₀ → h y = 0) (t : ℝ≥0∞) :
    t * volume {x | t < grandMaximalOp T' ω h x} ≤
      (2 * (ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) / (1 - (2 : ℝ) ^ (-δ))) +
          3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι) *
          (4 : ℝ≥0∞) ^ Fintype.card ι + 72 * (A_T : ℝ≥0∞)) *
        ∫⁻ x, ‖h x‖ₑ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  set C_hl : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ (4 * Fintype.card ι) / (1 - (2 : ℝ) ^ (-δ))) +
      3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι
  have hChl_pos : C_hl ≠ 0 := by
    have h2 : 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by simp))
        (pow_ne_zero _ (by norm_num))
    simp [C_hl, h2]
  have hChl_fin : C_hl ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp))
      (ENNReal.pow_ne_top (by norm_num))⟩
  set u : (ι → ℝ) → ℝ≥0∞ := fun y => ‖T' h y‖ₑ ^ ((1 : ℝ) / 2)
  set S₁ : Set (ι → ℝ) := {x | t / 2 < C_hl * TauCeti.maximalFunction volume h x}
  set S₂ : Set (ι → ℝ) := {x | t / 2 < 9 * shiftedDyadicMaximal ω volume u x ^ (2 : ℝ)}
  have hsub : {x | t < grandMaximalOp T' ω h x} ⊆ S₁ ∪ S₂ := by
    intro x hx
    have hpt := grandMaximalOp_le_maximalFunction_add T' hK'_meas hδ hsize hsmooth₁ hrep hweak ω
      hK₀ hh_supp x
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, S₁, S₂] at hnot
    have hsum : C_hl * TauCeti.maximalFunction volume h x +
        9 * shiftedDyadicMaximal ω volume u x ^ (2 : ℝ) ≤ t := by
      calc C_hl * TauCeti.maximalFunction volume h x +
              9 * shiftedDyadicMaximal ω volume u x ^ (2 : ℝ)
          ≤ t / 2 + t / 2 := add_le_add hnot.1 hnot.2
        _ = t := ENNReal.add_halves t
    exact not_lt_of_ge (hpt.trans hsum) hx
  -- Bound on `t * volume S₁`
  have hS₁ : t * volume S₁ ≤ 2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x, ‖h x‖ₑ := by
    have h2C_pos : 2 * C_hl ≠ 0 := mul_ne_zero (by norm_num) hChl_pos
    have h2C_fin : 2 * C_hl ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hChl_fin
    have heqS₁ : S₁ = {x | t / (2 * C_hl) < TauCeti.maximalFunction volume h x} := by
      ext x
      simp only [S₁, mem_ofPred_eq]
      rw [ENNReal.div_lt_iff (Or.inl h2C_pos) (Or.inl h2C_fin),
        ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        show C_hl * TauCeti.maximalFunction volume h x * 2 =
          TauCeti.maximalFunction volume h x * (2 * C_hl) by ring]
    have hM := TauCeti.mul_measure_lt_maximalFunction_le volume h (t / (2 * C_hl))
    rw [Module.finrank_fintype_fun_eq_card, ← heqS₁] at hM
    calc t * volume S₁
        = (2 * C_hl) * (t / (2 * C_hl) * volume S₁) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel h2C_pos h2C_fin]
      _ ≤ (2 * C_hl) * ((4 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x, ‖h x‖ₑ) := mul_le_mul_right hM _
      _ = 2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι * ∫⁻ x, ‖h x‖ₑ := by ring
  -- Bound on `t * volume S₂` via Kolmogorov / weak-(1,1) layer-cake
  have hS₂ : t * volume S₂ ≤ 72 * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
    set t₀ : ℝ := t.toReal
    have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos ht0 ht_top
    have ht_eq : t = ENNReal.ofReal t₀ := (ENNReal.ofReal_toReal ht_top).symm
    set s : ℝ := Real.sqrt (t₀ / 18)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : 9 * s ^ 2 = t₀ / 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have heqS₂ : S₂ = {x | ENNReal.ofReal s < shiftedDyadicMaximal ω volume u x} := by
      ext x
      simp only [S₂, mem_ofPred_eq]
      have h9s : 9 * ENNReal.ofReal s ^ (2 : ℝ) = t / 2 := by
        rw [ENNReal.ofReal_rpow_of_nonneg hs_pos.le zero_le_two, Real.rpow_two,
          ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num), hs_sq, ht_eq,
          ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [← h9s, ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)]
      exact ENNReal.rpow_lt_rpow_iff two_pos
    let E : ℕ → Set (ι → ℝ) :=
      fun N => {x | ENNReal.ofReal s < shiftedDyadicMaximalTrunc ω volume (N : ℤ) u x}
    have hE_mono : Monotone E := fun m n hmn x hx =>
      lt_of_lt_of_le hx (shiftedDyadicMaximalTrunc_mono_level ω volume u (by omega) x)
    have hS₂_union : S₂ = ⋃ N : ℕ, E N := by
      rw [heqS₂]
      ext x
      simp only [E, mem_iUnion, mem_ofPred_eq, ← iSup_nat_shiftedDyadicMaximalTrunc ω volume u x,
        lt_iSup_iff]
    rw [hS₂_union, hE_mono.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => ?_
    -- Finiteness of `volume (E N)` via `p = 4` strong bound on `shiftedDyadicMaximal`
    have hEN_lt_top : volume (E N) < ∞ := by
      have hu4 : ∫⁻ x, u x ^ (4 : ℝ) < ∞ := by
        have h4 : ∀ x, u x ^ (4 : ℝ) = ‖T' h x‖ₑ ^ (2 : ℝ) := fun x => by
          dsimp only [u]; rw [← ENNReal.rpow_mul]; norm_num
        simp_rw [h4]
        have hlt := Lp.eLpNorm_lt_top (T' h)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable (T' h)), ENNReal.toReal_ofNat] at hlt
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
        exact lt_irrefl ∞ hlt
      have hM4 : ∫⁻ x, shiftedDyadicMaximal ω volume u x ^ (4 : ℝ) < ∞ :=
        (lintegral_rpow_shiftedDyadicMaximal_le ω volume
          ((Lp.aestronglyMeasurable (T' h)).eNorm.pow_const _) (by norm_num : (1 : ℝ) < 4)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu4)
      have hs4_pos : ENNReal.ofReal s ^ (4 : ℝ) ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hs_pos) ENNReal.ofReal_ne_top).ne'
      have hEN_sub : E N ⊆ {x | ENNReal.ofReal s ^ (4 : ℝ) ≤
          shiftedDyadicMaximal ω volume u x ^ (4 : ℝ)} := fun x hx =>
        ENNReal.rpow_le_rpow
          (hx.le.trans (shiftedDyadicMaximalTrunc_le_shiftedDyadicMaximal ω volume N u x))
          (by norm_num)
      have hmk := mul_meas_ge_le_lintegral₀ (μ := volume)
        ((measurable_shiftedDyadicMaximal ω volume u).pow_const (4 : ℝ)).aemeasurable
        (ENNReal.ofReal s ^ (4 : ℝ))
      have hfin_mul : ENNReal.ofReal s ^ (4 : ℝ) * volume (E N) < ∞ :=
        (mul_le_mul_right (measure_mono hEN_sub) _).trans_lt (hmk.trans_lt hM4)
      exact lt_top_iff_ne_top.mpr fun htop =>
        hfin_mul.ne (by rw [htop, ENNReal.mul_top hs4_pos])
    -- Weak `(1,1)` of `shiftedDyadicMaximalTrunc` + layer-cake splitting at `R = s^2 / 4`
    have hwkN := mul_measure_lt_shiftedDyadicMaximalTrunc_le ω volume N u (ENNReal.ofReal s)
    have hlayer : ∫⁻ x in E N, u x = ENNReal.ofReal (1 / 2) *
        ∫⁻ r in Ioi (0 : ℝ), (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
          ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) :=
      TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (volume.restrict (E N))
        (Lp.aestronglyMeasurable (T' h)).eNorm.restrict (by norm_num)
    set R : ℝ := s ^ 2 / 4
    have hR_pos : 0 < R := by positivity
    have hIoi_sub : Ioi (0 : ℝ) ⊆ Ioo 0 R ∪ Ici R := fun r hr => by
      rcases lt_or_ge r R with hlt | hge
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr hge
    have hpart1 : ∫⁻ r in Ioo (0 : ℝ) R,
        (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
          ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) ≤ volume (E N) * ENNReal.ofReal s := by
      calc ∫⁻ r in Ioo (0 : ℝ) R,
            (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
              ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1))
          ≤ ∫⁻ r in Ioo (0 : ℝ) R, volume (E N) * ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) := by
            refine lintegral_mono fun r => mul_le_mul_left ?_ _
            exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)
        _ = volume (E N) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) :=
            lintegral_const_mul'' _ (by fun_prop)
        _ = volume (E N) * ENNReal.ofReal s := by
            rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) hR_pos.le]
            congr 2
            rw [show (1 : ℝ) / 2 - 1 + 1 = 1 / 2 by norm_num,
              Real.div_rpow (sq_nonneg s) (by norm_num : (0 : ℝ) ≤ 4),
              show (s ^ 2) ^ ((1 : ℝ) / 2) = s by
                rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; norm_num,
              show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
                  ← Real.rpow_mul zero_le_two]; norm_num]
            ring
    have hpart2 : ∫⁻ r in Ici R,
        (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
          ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) ≤
        (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s) := by
      rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
      calc ∫⁻ r in Ioi R,
            (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
              ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1))
          ≤ ∫⁻ r in Ioi R,
              (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (r ^ (-(3 : ℝ) / 2)) := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r hr => ?_)
            have hr_pos : 0 < r := hR_pos.trans hr
            have hwk_r : (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} ≤
                (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) / ENNReal.ofReal r := by
              refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr_pos).ne')
                (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
              rw [mul_comm]
              exact (mul_le_mul_right (Measure.restrict_le_self _) _).trans
                (hweak h (ENNReal.ofReal r))
            refine (mul_le_mul_left hwk_r _).trans_eq ?_
            rw [ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal r)⁻¹, mul_assoc,
              ← ENNReal.ofReal_inv_of_pos hr_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le)]
            congr 2
            rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
            congr 1; norm_num
        _ = (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) *
              ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-(3 : ℝ) / 2)) :=
            lintegral_const_mul'' _ (by fun_prop)
        _ = (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s) := by
            rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hR_pos]
            congr 2
            rw [show -(3 : ℝ) / 2 + 1 = -(1 / 2) by norm_num, Real.rpow_neg hR_pos.le,
              Real.div_rpow (sq_nonneg s) (by norm_num : (0 : ℝ) ≤ 4),
              show (s ^ 2) ^ ((1 : ℝ) / 2) = s by
                rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; norm_num,
              show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
                  ← Real.rpow_mul zero_le_two]; norm_num]
            field_simp [hs_pos.ne']; norm_num
    have hsplit_E : ENNReal.ofReal s * volume (E N) ≤
        ENNReal.ofReal (s / 2) * volume (E N) +
          ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
      calc ENNReal.ofReal s * volume (E N)
          ≤ ∫⁻ x in E N, u x := hwkN
        _ = ENNReal.ofReal (1 / 2) * ∫⁻ r in Ioi (0 : ℝ),
              (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
                ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)) := hlayer
        _ ≤ ENNReal.ofReal (1 / 2) *
              ((∫⁻ r in Ioo (0 : ℝ) R,
                  (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
                    ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1))) +
                (∫⁻ r in Ici R,
                  (volume.restrict (E N)) {x | ENNReal.ofReal r < ‖T' h x‖ₑ} *
                    ENNReal.ofReal (r ^ ((1 : ℝ) / 2 - 1)))) :=
            mul_le_mul_right ((lintegral_mono_set hIoi_sub).trans (lintegral_union_le _ _ _)) _
        _ ≤ ENNReal.ofReal (1 / 2) *
              (volume (E N) * ENNReal.ofReal s +
                (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s)) :=
            mul_le_mul_right (add_le_add hpart1 hpart2) _
        _ = ENNReal.ofReal (s / 2) * volume (E N) +
              ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
            rw [mul_add]
            congr 1
            · rw [mul_comm (volume (E N)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
            · rw [show ENNReal.ofReal (1 / 2) *
                    ((A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) * ENNReal.ofReal (4 / s)) =
                  (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 / s)) * (A_T : ℝ≥0∞) *
                    ∫⁻ x, ‖h x‖ₑ by ring,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 3; ring
    have hhalf : ENNReal.ofReal (s / 2) * volume (E N) ≤
        ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
      have hsum_s : ENNReal.ofReal s * volume (E N) =
          ENNReal.ofReal (s / 2) * volume (E N) + ENNReal.ofReal (s / 2) * volume (E N) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      rw [hsum_s] at hsplit_E
      exact (ENNReal.add_le_add_iff_left
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEN_lt_top.ne)).mp hsplit_E
    calc t * volume (E N)
        = ENNReal.ofReal (36 * s) * (ENNReal.ofReal (s / 2) * volume (E N)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ht_eq]
          congr 2; linarith
      _ ≤ ENNReal.ofReal (36 * s) * (ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ) :=
          mul_le_mul_right hhalf _
      _ = 72 * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ := by
          rw [show ENNReal.ofReal (36 * s) *
                (ENNReal.ofReal (2 / s) * (A_T : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ) =
              (ENNReal.ofReal (36 * s) * ENNReal.ofReal (2 / s)) * (A_T : ℝ≥0∞) *
                ∫⁻ x, ‖h x‖ₑ by ring,
            ← ENNReal.ofReal_mul (by positivity)]
          have h72 : 36 * s * (2 / s) = 72 := by field_simp [hs_pos.ne']; ring
          rw [h72, ENNReal.ofReal_ofNat]
  calc t * volume {x | t < grandMaximalOp T' ω h x}
      ≤ t * volume (S₁ ∪ S₂) := mul_le_mul_right (measure_mono hsub) t
    _ ≤ t * (volume S₁ + volume S₂) := mul_le_mul_right (measure_union_le S₁ S₂) t
    _ = t * volume S₁ + t * volume S₂ := mul_add t _ _
    _ ≤ 2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι * (∫⁻ x, ‖h x‖ₑ) +
          72 * (A_T : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ) := add_le_add hS₁ hS₂
    _ = (2 * C_hl * (4 : ℝ≥0∞) ^ Fintype.card ι + 72 * (A_T : ℝ≥0∞)) * ∫⁻ x, ‖h x‖ₑ := by ring

/-- **Local pointwise bound**: almost everywhere, `‖T' h x‖ₑ` is bounded by
`grandMaximalOp T' ω h x + 3 * (A_T + 1) * 8^d * M h x`. -/
theorem ae_enorm_le_grandMaximalOp_add_maximalFunction
    (T' : Lp H 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp G 2 (volume : Measure (ι → ℝ)))
    {A_T : ℝ≥0}
    (hweak : ∀ (f : Lp H 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖T' f x‖ₑ} ≤ A_T * ∫⁻ x, ‖f x‖ₑ)
    (ω : ι → Fin 3) (h : Lp H 2 (volume : Measure (ι → ℝ))) :
    ∀ᵐ x, ‖T' h x‖ₑ ≤ grandMaximalOp T' ω h x +
      3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι *
        TauCeti.maximalFunction volume h x := by
  set C_loc : ℝ≥0∞ := 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι
  have hCloc_pos : C_loc ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by simp))
    (pow_ne_zero _ (by norm_num))
  have hCloc_fin : C_loc ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (by simp)) (ENNReal.pow_ne_top (by norm_num))
  set g := (Lp.aestronglyMeasurable (T' h)).mk (T' h)
  have hg_ae : (T' h : (ι → ℝ) → G) =ᵐ[volume] g := (Lp.aestronglyMeasurable (T' h)).ae_eq_mk
  have hg_meas : StronglyMeasurable g := (Lp.aestronglyMeasurable (T' h)).stronglyMeasurable_mk
  -- For every positive rational `q`, `S q = {x | q < ‖g x‖ₑ}` has finite measure
  let S : ℚ → Set (ι → ℝ) := fun q => {x | ENNReal.ofReal (q : ℝ) < ‖g x‖ₑ}
  have hS_meas : ∀ q : ℚ, MeasurableSet (S q) := fun q =>
    measurableSet_lt measurable_const hg_meas.eNorm
  have hS_fin : ∀ q : ℚ, 0 < q → volume (S q) < ∞ := by
    intro q hq
    have hq_pos : (0 : ℝ) < q := Rat.cast_pos.mpr hq
    have h2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) < ∞ := by
      have heq : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖T' h x‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hg_ae.symm.mono fun x hx => by dsimp only; rw [hx])
      rw [heq]
      have hlt := Lp.eLpNorm_lt_top (T' h)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (T' h)), ENNReal.toReal_ofNat] at hlt
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ∞ hlt
    have hq2_pos : ENNReal.ofReal (q : ℝ) ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hq_pos) ENNReal.ofReal_ne_top).ne'
    have hsub : S q ⊆ {x | ENNReal.ofReal (q : ℝ) ^ (2 : ℝ) ≤ ‖g x‖ₑ ^ (2 : ℝ)} := fun x hx =>
      ENNReal.rpow_le_rpow (le_of_lt hx) zero_le_two
    have hmk := mul_meas_ge_le_lintegral₀ (μ := volume)
      (hg_meas.eNorm.pow_const (2 : ℝ)).aemeasurable
      (ENNReal.ofReal (q : ℝ) ^ (2 : ℝ))
    have hfin := (mul_le_mul_right (measure_mono hsub) _).trans_lt (hmk.trans_lt h2)
    exact lt_top_iff_ne_top.mpr fun htop => hfin.ne (by rw [htop, ENNReal.mul_top hq2_pos])
  -- Lebesgue differentiation for `1_{S q}` simultaneously for all positive `q : ℚ`
  have hdiff : ∀ q : {q : ℚ // 0 < q}, ∀ᵐ x,
      Tendsto (fun k => ⨍⁻ y in shiftedDyadicCube ω k (shiftedDyadicIndex ω k x),
        (S q.val).indicator (1 : (ι → ℝ) → ℝ≥0∞) y ∂volume)
        atBot (𝓝 ((S q.val).indicator (1 : (ι → ℝ) → ℝ≥0∞) x)) := fun q => by
    refine ae_tendsto_setLAverage_shiftedDyadicCube ω
      (aemeasurable_const.indicator (hS_meas q.val)) ?_
    rw [lintegral_indicator_one (hS_meas q.val)]
    exact (hS_fin q.val q.property).ne
  filter_upwards [hg_ae, ae_all_iff.mpr hdiff] with x hx_eq hx_diff
  rw [hx_eq]
  by_contra hnot
  push Not at hnot
  set A : ℝ≥0∞ := grandMaximalOp T' ω h x + C_loc * TauCeti.maximalFunction volume h x
  have hA_fin : A ≠ ∞ := ne_top_of_lt hnot
  have hM0_fin : grandMaximalOp T' ω h x ≠ ∞ := ne_top_of_le_ne_top hA_fin le_self_add
  have hM1_fin : TauCeti.maximalFunction volume h x ≠ ∞ := by
    have hle : C_loc * TauCeti.maximalFunction volume h x ≠ ∞ :=
      ne_top_of_le_ne_top hA_fin le_add_self
    intro htop
    rw [htop, ENNReal.mul_top hCloc_pos] at hle
    exact hle rfl
  -- Choose a positive rational `q` strictly between `A` and `‖g x‖ₑ`
  have hlt_min : A.toReal < (min ‖g x‖ₑ (A + 1)).toReal :=
    (ENNReal.toReal_lt_toReal hA_fin
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA_fin, ENNReal.one_ne_top⟩)
        (min_le_right _ _))).mpr
      (lt_min hnot (ENNReal.lt_add_right hA_fin one_ne_zero))
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt_min
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < q := lt_of_le_of_lt ENNReal.toReal_nonneg hq_gt
    exact Rat.cast_pos.mp this
  have hAq : A < ENNReal.ofReal (q : ℝ) := by
    rwa [← ENNReal.ofReal_toReal hA_fin, ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr hq_pos)]
  have hqg : ENNReal.ofReal (q : ℝ) < ‖g x‖ₑ := by
    refine lt_of_lt_of_le ?_ (min_le_left ‖g x‖ₑ (A + 1))
    have hmin_fin : min ‖g x‖ₑ (A + 1) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA_fin, ENNReal.one_ne_top⟩) (min_le_right _ _)
    rwa [← ENNReal.ofReal_toReal hmin_fin,
      ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
        (lt_of_le_of_lt zero_le (lt_min hnot (ENNReal.lt_add_right hA_fin one_ne_zero))).ne'
        hmin_fin)]
  -- Since `x ∈ S q`, Lebesgue density gives a scale `k` with `volume (S q ∩ R) > volume R / 2`
  have hxSq : x ∈ S q := hqg
  have htend := hx_diff ⟨q, hq_pos⟩
  rw [indicator_of_mem hxSq, Pi.one_apply] at htend
  have hev := htend.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num))
  obtain ⟨k, hk_gt⟩ := hev.exists
  set m := shiftedDyadicIndex ω k x
  set R := shiftedDyadicCube ω k m
  have hxR : x ∈ R := mem_shiftedDyadicCube_index ω k x
  have hR_meas : MeasurableSet R := measurableSet_shiftedDyadicCube ω k m
  have hR_pos : 0 < volume R := volume_shiftedDyadicCube_pos ω k m
  have hR_fin : volume R ≠ ∞ := volume_shiftedDyadicCube_ne_top ω k m
  have hdens : volume R / 2 < volume (S q ∩ R) := by
    dsimp only at hk_gt
    rw [setLAverage_eq, lintegral_indicator_one (hS_meas q),
      Measure.restrict_apply (hS_meas q), ENNReal.div_lt_iff (Or.inl (by norm_num))
        (Or.inl (by norm_num))] at hk_gt
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : (1 : ℝ≥0∞) < 2 * (volume (S q ∩ R) / volume R) := by
      simpa [mul_comm] using hk_gt
    have h2' := ENNReal.mul_lt_mul_left hR_pos.ne' hR_fin h2
    rw [one_mul, mul_comm (2 : ℝ≥0∞) (volume (S q ∩ R) / volume R),
      mul_assoc, mul_comm (2 : ℝ≥0∞) (volume R), ← mul_assoc,
      ENNReal.div_mul_cancel hR_pos.ne' hR_fin] at h2'
    exact h2'
  -- On `S q ∩ R`, `T' h_in` exceeds `t₁ = C_loc * M h x` a.e.
  set h_in := lpIndicator (fiveCube ω k m) (measurableSet_fiveCube ω k m) h
  set h_out := lpIndicator (fiveCube ω k m)ᶜ (measurableSet_fiveCube ω k m).compl h
  set t₁ : ℝ≥0∞ := C_loc * TauCeti.maximalFunction volume h x
  have hae_out : ∀ᵐ ξ ∂volume.restrict R, ‖T' h_out ξ‖ₑ ≤ grandMaximalOp T' ω h x :=
    (ae_le_essSup (μ := volume.restrict R)).mono fun _ hξ =>
      hξ.trans (essSup_le_grandMaximalOp T' ω h hxR)
  have hsum : T' h_in + T' h_out = T' h := by
    rw [← map_add, lpIndicator_add_compl (fiveCube ω k m) (measurableSet_fiveCube ω k m) h]
  have hae_gt : ∀ᵐ ξ ∂volume.restrict (S q ∩ R), t₁ < ‖T' h_in ξ‖ₑ := by
    have hres : volume.restrict (S q ∩ R) ≤ volume.restrict R :=
      Measure.restrict_mono inter_subset_right le_rfl
    filter_upwards [ae_restrict_mem ((hS_meas q).inter hR_meas),
      Measure.ae_le_iff_absolutelyContinuous.mpr hres.absolutelyContinuous hae_out,
      ae_restrict_of_ae hg_ae,
      ae_restrict_of_ae (Lp.coeFn_add (T' h_in) (T' h_out))] with ξ ⟨hξSq, _⟩ hξout hξg hξadd
    have htri : ‖g ξ‖ₑ ≤ ‖T' h_in ξ‖ₑ + ‖T' h_out ξ‖ₑ := by
      have heq : T' h_in ξ + T' h_out ξ = g ξ := by
        rw [← Pi.add_apply, ← hξadd, hsum, hξg]
      rw [← heq]
      exact eNorm_add_le _ _
    have hlt_sum : grandMaximalOp T' ω h x + t₁ < ‖T' h_in ξ‖ₑ + grandMaximalOp T' ω h x :=
      hAq.trans (hξSq.trans_le (htri.trans (add_le_add_right hξout _)))
    rw [add_comm (grandMaximalOp T' ω h x) t₁] at hlt_sum
    exact (ENNReal.add_lt_add_iff_right hM0_fin).mp hlt_sum
  have hmeas_le : volume (S q ∩ R) ≤ volume {ξ | t₁ < ‖T' h_in ξ‖ₑ} := by
    have h1 : (volume.restrict (S q ∩ R)) {ξ | t₁ < ‖T' h_in ξ‖ₑ} = volume (S q ∩ R) := by
      rw [measure_congr (ae_eq_univ.mpr hae_gt), Measure.restrict_apply_univ]
    rw [← h1]
    exact Measure.restrict_le_self _
  -- Weak `(1, 1)` on `h_in` gives `volume (S q ∩ R) ≤ volume R / 3`, contradicting `> volume R / 2`
  have hin_L1 : ∫⁻ y, ‖h_in y‖ₑ ≤
      (8 : ℝ≥0∞) ^ Fintype.card ι * volume R * TauCeti.maximalFunction volume h x := by
    rw [lintegral_enorm_lpIndicator]
    exact setLIntegral_fiveCube_le hxR h
  have hle_third : volume (S q ∩ R) ≤ volume R / 3 := by
    rcases eq_or_ne (TauCeti.maximalFunction volume h x) 0 with hM0 | hM0
    · rw [hM0, mul_zero, nonpos_iff_eq_zero] at hin_L1
      have h0 : h_in = 0 := lp_eq_zero_of_lintegral_enorm_eq_zero hin_L1
      have hT0 : ∀ᵐ ξ, ‖T' h_in ξ‖ₑ = 0 := by
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero G 2 (volume : Measure (ι → ℝ))] with ξ hξ
        rw [hξ, Pi.zero_apply, eNorm_zero]
      have hnull : volume {ξ | t₁ < ‖T' h_in ξ‖ₑ} = 0 := by
        refine measure_mono_null (t := {ξ | ‖T' h_in ξ‖ₑ ≠ 0}) ?_ ?_
        · intro ξ hξ h0'; simp only [mem_ofPred_eq] at hξ; rw [h0'] at hξ; exact not_lt_zero hξ
        · rw [ae_iff] at hT0; exact hT0
      exact hmeas_le.trans (hnull.le.trans zero_le)
    · have ht₁_pos : t₁ ≠ 0 := mul_ne_zero hCloc_pos hM0
      have ht₁_fin : t₁ ≠ ∞ := ENNReal.mul_ne_top hCloc_fin hM1_fin
      have hle : t₁ * volume (S q ∩ R) ≤ t₁ * (volume R / 3) := by
        calc t₁ * volume (S q ∩ R)
            ≤ t₁ * volume {ξ | t₁ < ‖T' h_in ξ‖ₑ} := mul_le_mul_right hmeas_le t₁
          _ ≤ (A_T : ℝ≥0∞) * ∫⁻ y, ‖h_in y‖ₑ := hweak h_in t₁
          _ ≤ ((A_T : ℝ≥0∞) + 1) *
                ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * TauCeti.maximalFunction volume h x) :=
              mul_le_mul' le_self_add hin_L1
          _ = t₁ * (volume R / 3) := by
              dsimp only [t₁, C_loc]
              rw [ENNReal.div_eq_inv_mul]
              have h3 : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
              calc ((A_T : ℝ≥0∞) + 1) *
                    ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R * TauCeti.maximalFunction volume h x)
                  = (3 * (3 : ℝ≥0∞)⁻¹) * ((A_T : ℝ≥0∞) + 1) *
                      ((8 : ℝ≥0∞) ^ Fintype.card ι * volume R *
                        TauCeti.maximalFunction volume h x) := by rw [h3, one_mul]
                _ = 3 * ((A_T : ℝ≥0∞) + 1) * (8 : ℝ≥0∞) ^ Fintype.card ι *
                      TauCeti.maximalFunction volume h x * ((3 : ℝ≥0∞)⁻¹ * volume R) := by ring
      exact (ENNReal.mul_le_mul_iff_right ht₁_pos ht₁_fin).mp hle
  have hcontra : volume R / 2 < volume R / 3 := hdens.trans_le hle_third
  have hge : volume R / 3 ≤ volume R / 2 := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (by norm_num)) _
  exact not_lt_of_ge hge hcontra

end GrandMaximal

end MeasureTheory
