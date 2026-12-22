module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Whole-Line Distributional Variation, Approximate Oscillation, Sparse Selection, and Decay Bounds

This module extends the open-interval distributional and essential variation theory of
`PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional` to unbounded open
intervals (`ℝ`, `(a, ∞)`, `(-∞, b)`), proves the `C¹_c` test-function representation and the 1D
weak-derivative total-variation identity, splits whole-line variation across `0` for functions
continuous away from `0`, establishes weak-derivative `L¹_loc` lower semicontinuity, develops
extended and real approximate oscillation (`q = ∞` variation), proves the compact sparse-selection
lemma on nonempty compact subsets of `ℝ` (with empty-set sharpness witness), and establishes
exponential and log-polynomial Grönwall lower bounds for absolutely continuous and weakly
differentiable functions.

## Main declarations

* **Whole-line & open-ray distributional variation (`namespace TauCeti`)**:
  `totalVariationOn_top_eq_iSup_Ioo`, `totalVariationOn_Ioi_eq_iSup_Ioo`,
  `totalVariationOn_Iio_eq_iSup_Ioo`, `totalVariationOn_top_eq_eVariationOn_approxContSet`,
  `totalVariationOn_Ioi_eq_eVariationOn_approxContSet`,
  `totalVariationOn_Iio_eq_eVariationOn_approxContSet`,
  `totalVariationOn_Ioo_eq_eVariationOn_of_continuousOn`,
  `totalVariationOn_Ioi_eq_eVariationOn_of_continuousOn`,
  `totalVariationOn_Iio_eq_eVariationOn_of_continuousOn`,
  `totalVariationOn_top_eq_eVariationOn_of_continuous`,
  `totalVariationOn_top_eq_ePVariationOn_one_approxContSet`,
  `totalVariationOn_eq_iSup_contDiff_one`,
  `HasWeakLineDerivOn.totalVariationOn_eq_setLIntegral_enorm`,
  `totalVariationOn_top_eq_eVariationOn_compl_zero`, `tendsto_totalVariationOn_split_zero`,
  `totalVariationOn_top_eq_iSup_split_zero`, `totalVariationOn_top_eq_split_zero`,
  `totalVariationOn_weakDeriv_le_liminf`,
  `totalVariationOn_weakDeriv_le_liminf_of_tendstoLocallyUniformlyOn`.
* **Extended and real approximate oscillation (`q = ∞` variation)**:
  `eApproxOscOn`, `eApproxOscOn_def`, `approxOscOn`, `approxOscOn_def`, `eApproxOscOn_empty`,
  `approxOscOn_empty`, `eApproxOscOn_const`, `approxOscOn_const`, `eApproxOscOn_zero`,
  `approxOscOn_zero`, `approxOscOn_nonneg`, `ofReal_approxOscOn`, `eApproxOscOn_mono`,
  `eApproxOscOn_le_iff`, `eApproxOscOn_congr_ae`, `eApproxOscOn_le_eVariationOn_approxContSet`,
  `eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf`,
  `MemLp.eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf`, `eApproxOscOn_id_Ioo`,
  `eApproxOscOn_id_Ioo_zero_one`.
* **Compact sparse selection**:
  `IsCompact.exists_strictMono_sparse_selection`, `not_exists_sparse_selection_empty`.
* **Grönwall exponential & log-polynomial decay**:
  `mul_exp_neg_mul_le_of_absolutelyContinuousOnInterval`,
  `mul_exp_neg_mul_le_of_hasWeakLineDerivOn`,
  `rpow_div_max_mul_le_of_absolutelyContinuousOnInterval`,
  `rpow_div_max_mul_le_of_hasWeakLineDerivOn`.
-/

public section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Distributions ContDiff

/-! ### Part 1: Whole-line & open-interval distributional variation -/

section VariationHelpers

private lemma eVariationOn_iUnion_of_monotone {E : Type*} [PseudoEMetricSpace E]
    (u : ℝ → E) {s : ℕ → Set ℝ} (hs : Monotone s) :
    eVariationOn u (⋃ n, s n) = ⨆ n, eVariationOn u (s n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ eVariationOn.mono u (subset_iUnion s n))
  rw [← ePVariationOn_one, ePVariationOn_le_iff]
  intro m p hp hpm
  choose k hk using fun i : Fin (m + 1) ↦ mem_iUnion.mp (hpm i (Nat.lt_succ_iff.mp i.isLt))
  let N : ℕ := Finset.univ.sup k
  refine le_iSup_of_le N ?_
  simpa only [ENNReal.rpow_one, ePVariationOn_one] using
    ePVariationOn.sum_le_of_monotoneOn_Iic (p := 1) (f := u) (s := s N) hp fun i hi ↦
      hs (Finset.le_sup (f := k) (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1))))
        (hk ⟨i, Nat.lt_succ_of_le hi⟩)

private lemma approxContSet_iUnion {E : Type*} [TopologicalSpace E]
    (u : ℝ → E) (s : ℕ → Set ℝ) :
    approxContSet u (⋃ n, s n) = ⋃ n, approxContSet u (s n) := by
  ext x; simp only [mem_approxContSet, mem_iUnion]
  exact ⟨fun ⟨⟨n, hxn⟩, hac⟩ ↦ ⟨n, hxn, hac⟩, fun ⟨n, hxn, hac⟩ ↦ ⟨⟨n, hxn⟩, hac⟩⟩

private lemma approxContSet_eq_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    {u : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hu : ContinuousOn u U) :
    approxContSet u U = U :=
  Subset.antisymm (approxContSet_subset u U) fun _ hx ↦
    mem_approxContSet.mpr ⟨hx, isApproxContinuousAt_of_continuousAt
      (hu.continuousAt (hU.mem_nhds hx))⟩

private lemma iUnion_Ioo_neg_nat : (⋃ n : ℕ, Set.Ioo (-(n : ℝ)) (n : ℝ)) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, neg_lt_of_abs_lt hn, lt_of_abs_lt hn⟩

private lemma iUnion_Ioo_left_nat (a : ℝ) : (⋃ n : ℕ, Set.Ioo a (n : ℝ)) = Set.Ioi a := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨_, hax, _⟩ ↦ hax, fun hax ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hax, hn⟩⟩

private lemma iUnion_Ioo_right_nat (b : ℝ) : (⋃ n : ℕ, Set.Ioo (-(n : ℝ)) b) = Set.Iio b := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_Iio]
  exact ⟨fun ⟨_, _, hxb⟩ ↦ hxb, fun hxb ↦ let ⟨n, hn⟩ := exists_nat_gt (-x); ⟨n, by linarith, hxb⟩⟩

private lemma iUnion_Ioo_inv_nat :
    (⋃ n : ℕ, Set.Ioo (1 / (n : ℝ)) (n : ℝ)) = Set.Ioi 0 := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]
  refine ⟨fun ⟨n, h1, h2⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp at h1 h2; linarith
    · have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (by positivity : (0 : ℝ) < 1 / (n : ℝ)).trans h1
  · obtain ⟨n, hn⟩ := exists_nat_gt (max x x⁻¹)
    have hnpos : (0 : ℝ) < n := hx.trans_le (le_max_left _ _) |>.trans hn
    have hinv : 1 / (n : ℝ) < x := by
      rw [one_div, inv_lt_comm₀ hnpos hx]; exact lt_of_le_of_lt (le_max_right _ _) hn
    exact ⟨n, hinv, lt_of_le_of_lt (le_max_left _ _) hn⟩

private lemma iUnion_Ioo_neg_inv_nat :
    (⋃ n : ℕ, Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ)))) = Set.Iio 0 := by
  ext x
  have h := Set.ext_iff.mp iUnion_Ioo_inv_nat (-x)
  simp only [mem_iUnion, mem_Ioo, mem_Ioi, mem_Iio] at h ⊢
  simpa only [neg_lt_neg_iff, neg_lt, lt_neg, and_comm, neg_pos] using h

private lemma eVariationOn_le_of_mapClusterPt {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : ∀ x ∈ t, MapClusterPt (f x) (𝓝[s] x) f) :
    eVariationOn f t ≤ eVariationOn f s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ le_of_forall_lt fun c hc ↦ ?_
  have hcont : Continuous (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, edist (v (i + 1)) (v i)) := by
    fun_prop
  have hopen_val : ∀ᶠ b : ℕ → ℝ in 𝓝 (fun i ↦ f (u i)),
      c < ∑ i ∈ Finset.range n, edist (b (i + 1)) (b i) :=
    (tendsto_order.1 (hcont.continuousAt (x := fun i ↦ f (u i))).tendsto).1 c hc
  rw [nhds_pi] at hopen_val; obtain ⟨I, _, V, V_mem, hV⟩ := mem_pi.1 hopen_val
  have hopen_ord : ∀ᶠ b : ℕ → ℝ in 𝓝 u,
      ∀ p ∈ ((Finset.Iic n) ×ˢ (Finset.Iic n)).filter (fun p ↦ p.1 < p.2), b p.1 < b p.2 := by
    rw [Filter.eventually_all_finset]
    exact fun p hp ↦ IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop))
      (by grind [StrictMonoOn])
  rw [nhds_pi] at hopen_ord; obtain ⟨J, _, U, U_mem, hU⟩ := mem_pi.1 hopen_ord
  choose! v hv hvs using fun i (hi : i ∈ Set.Iic n) ↦
    ((((mapClusterPt_iff_frequently.1 (hf (u i) (u_mem i hi)) (V i) (V_mem i))).and_eventually
      (mem_nhdsWithin_of_mem_nhds (U_mem i))).and_eventually self_mem_nhdsWithin).exists
  have hc_lt : c < ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) := by
    let f' : ℕ → ℝ := fun i ↦ if i ∈ Set.Iic n then f (v i) else f (u i)
    rw [Finset.sum_congr rfl fun i hi ↦ show edist (f (v (i + 1))) (f (v i)) =
      edist (f' (i + 1)) (f' i) by grind]
    refine hV fun i _ ↦ ?_
    have := mem_of_mem_nhds (V_mem i); grind
  refine hc_lt.trans_le (eVariationOn.sum_le_of_monotoneOn_Iic (StrictMonoOn.monotoneOn ?_) hvs)
  let w : ℕ → ℝ := fun i ↦ if i ∈ Set.Iic n then v i else u i
  have hw_ord := hU (show w ∈ J.pi U from fun i _ ↦ by
    dsimp only [w]; split_ifs with hi
    · exact (hv i hi).2
    · exact mem_of_mem_nhds (U_mem i))
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_imp, Prod.forall] at hw_ord
  grind [StrictMonoOn]

private lemma exists_mem_inter_pos_measure_of_hasApproxTendstoAt {E : Type*} [TopologicalSpace E]
    {u : ℝ → E} {x : ℝ} {y : E} (h : HasApproxTendstoAt u x y)
    {V : Set E} (hV : V ∈ 𝓝 y) {r : ℝ} (hr : 0 < r) {N : Set ℝ} (hN : volume N = 0) :
    ∃ z ∈ Metric.ball x r, z ∉ N ∧ u z ∈ V := by
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      volume ({z : ℝ | u z ∉ V} ∩ Metric.closedBall x δ) / volume (Metric.closedBall x δ) < 1 :=
    (hasApproxTendstoAt_iff.mp h V hV).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hratio, hδ_pos, hδ_lt⟩ := (hlt.and (Ioo_mem_nhdsGT hr)).exists
  have hvol_pos : 0 < volume (Metric.closedBall x δ) :=
    Metric.measure_closedBall_pos volume x hδ_pos
  have hvol_ne_top : volume (Metric.closedBall x δ) ≠ ⊤ := by
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.div_lt_iff (Or.inl hvol_pos.ne') (Or.inl hvol_ne_top), one_mul] at hratio
  by_contra hnone; push Not at hnone
  have hcov : Metric.closedBall x δ ⊆ ({z : ℝ | u z ∉ V} ∩ Metric.closedBall x δ) ∪ N := by
    intro z hz; by_cases hzN : z ∈ N
    · exact Or.inr hzN
    · exact Or.inl ⟨hnone z (Metric.closedBall_subset_ball hδ_lt hz) hzN, hz⟩
  exact hratio.not_ge ((measure_mono hcov).trans <|
    (measure_union_le _ _).trans_eq (by rw [hN, add_zero]))

private lemma eVariationOn_Icc_eq_Ioo_of_continuousOn {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ContinuousOn u (Set.Icc a b)) :
    eVariationOn u (Set.Icc a b) = eVariationOn u (Set.Ioo a b) := by
  refine le_antisymm (eVariationOn_le_of_mapClusterPt fun x hx ↦ ?_)
    (eVariationOn.mono u Ioo_subset_Icc_self)
  have : (𝓝[Set.Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact hx)
  exact ((hu x hx).mono Ioo_subset_Icc_self).mapClusterPt

end VariationHelpers

namespace TauCeti

/-- The whole-line distributional total variation equals the supremum over bounded symmetric
open intervals `(-n, n)`. -/
theorem totalVariationOn_top_eq_iSup_Ioo (u : ℝ → ℝ) :
    totalVariationOn volume ⊤ u =
      ⨆ n : ℕ, totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) (n : ℝ), isOpen_Ioo⟩ u := by
  let Ω : ℕ → Opens ℝ := fun n ↦ ⟨Set.Ioo (-(n : ℝ)) (n : ℝ), isOpen_Ioo⟩
  have hdir : Directed (· ≤ ·) Ω := Monotone.directed_le fun _ _ hmn ↦
    Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  rw [← show (⨆ n : ℕ, Ω n) = ⊤ from Opens.ext (by simp [Ω, iUnion_Ioo_neg_nat]),
    totalVariationOn_iSup hdir]

/-- The distributional total variation on `(a, ∞)` equals the supremum over `(a, n)`. -/
theorem totalVariationOn_Ioi_eq_iSup_Ioo (a : ℝ) (u : ℝ → ℝ) :
    totalVariationOn volume ⟨Set.Ioi a, isOpen_Ioi⟩ u =
      ⨆ n : ℕ, totalVariationOn volume ⟨Set.Ioo a (n : ℝ), isOpen_Ioo⟩ u := by
  let Ω : ℕ → Opens ℝ := fun n ↦ ⟨Set.Ioo a (n : ℝ), isOpen_Ioo⟩
  have hdir : Directed (· ≤ ·) Ω := Monotone.directed_le fun _ _ hmn ↦
    Ioo_subset_Ioo_right (Nat.cast_le.mpr hmn)
  rw [← show (⨆ n : ℕ, Ω n) = ⟨Set.Ioi a, isOpen_Ioi⟩ from
    Opens.ext (by simp [Ω, iUnion_Ioo_left_nat]), totalVariationOn_iSup hdir]

/-- The distributional total variation on `(-∞, b)` equals the supremum over `(-n, b)`. -/
theorem totalVariationOn_Iio_eq_iSup_Ioo (b : ℝ) (u : ℝ → ℝ) :
    totalVariationOn volume ⟨Set.Iio b, isOpen_Iio⟩ u =
      ⨆ n : ℕ, totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) b, isOpen_Ioo⟩ u := by
  let Ω : ℕ → Opens ℝ := fun n ↦ ⟨Set.Ioo (-(n : ℝ)) b, isOpen_Ioo⟩
  have hdir : Directed (· ≤ ·) Ω := Monotone.directed_le fun _ _ hmn ↦
    Ioo_subset_Ioo_left (neg_le_neg (Nat.cast_le.mpr hmn))
  rw [← show (⨆ n : ℕ, Ω n) = ⟨Set.Iio b, isOpen_Iio⟩ from
    Opens.ext (by simp [Ω, iUnion_Ioo_right_nat]), totalVariationOn_iSup hdir]

private lemma totalVariationOn_eq_eVariationOn_approxContSet_of_iSup_Ioo
    {Ω : Opens ℝ} {a b : ℕ → ℝ} {u : ℝ → ℝ}
    (hmono : Monotone fun n ↦ Set.Ioo (a n) (b n))
    (hU : (⋃ n, Set.Ioo (a n) (b n)) = (Ω : Set ℝ))
    (htv : totalVariationOn volume Ω u =
      ⨆ n, totalVariationOn volume ⟨Set.Ioo (a n) (b n), isOpen_Ioo⟩ u)
    (hu : LocallyIntegrableOn u Ω volume) :
    totalVariationOn volume Ω u = eVariationOn u (approxContSet u Ω) := by
  rw [htv, iSup_congr fun n ↦ totalVariationOn_Ioo_eq_eVariationOn_approxContSet
      (hu.mono_set (hU ▸ subset_iUnion (fun n ↦ Set.Ioo (a n) (b n)) n)),
    ← eVariationOn_iUnion_of_monotone u (fun _ _ hmn ↦ approxContSet_mono u (hmono hmn)),
    ← approxContSet_iUnion, hU]

/-- For every locally integrable function `u : ℝ → ℝ`, its whole-line distributional total
variation equals the pointwise variation along `approxContSet u Set.univ`. -/
theorem totalVariationOn_top_eq_eVariationOn_approxContSet {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) :
    totalVariationOn volume ⊤ u = eVariationOn u (approxContSet u Set.univ) :=
  totalVariationOn_eq_eVariationOn_approxContSet_of_iSup_Ioo (Ω := ⊤)
    (fun _ _ hmn ↦ Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
    iUnion_Ioo_neg_nat (totalVariationOn_top_eq_iSup_Ioo u) (hu.locallyIntegrableOn _)

/-- For every locally integrable function `u` on `(a, ∞)`, its distributional total variation on
`(a, ∞)` equals the pointwise variation along `approxContSet u (Set.Ioi a)`. -/
theorem totalVariationOn_Ioi_eq_eVariationOn_approxContSet {a : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Ioi a) volume) :
    totalVariationOn volume ⟨Set.Ioi a, isOpen_Ioi⟩ u =
      eVariationOn u (approxContSet u (Set.Ioi a)) :=
  totalVariationOn_eq_eVariationOn_approxContSet_of_iSup_Ioo (Ω := ⟨Set.Ioi a, isOpen_Ioi⟩)
    (fun _ _ hmn ↦ Ioo_subset_Ioo_right (Nat.cast_le.mpr hmn))
    (iUnion_Ioo_left_nat a) (totalVariationOn_Ioi_eq_iSup_Ioo a u) hu

/-- For every locally integrable function `u` on `(-∞, b)`, its distributional total variation on
`(-∞, b)` equals the pointwise variation along `approxContSet u (Set.Iio b)`. -/
theorem totalVariationOn_Iio_eq_eVariationOn_approxContSet {b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Iio b) volume) :
    totalVariationOn volume ⟨Set.Iio b, isOpen_Iio⟩ u =
      eVariationOn u (approxContSet u (Set.Iio b)) :=
  totalVariationOn_eq_eVariationOn_approxContSet_of_iSup_Ioo (Ω := ⟨Set.Iio b, isOpen_Iio⟩)
    (fun _ _ hmn ↦ Ioo_subset_Ioo_left (neg_le_neg (Nat.cast_le.mpr hmn)))
    (iUnion_Ioo_right_nat b) (totalVariationOn_Iio_eq_iSup_Ioo b u) hu

/-- For a continuous function on `(a, b)`, distributional total variation equals classical pointwise
variation on `(a, b)`. -/
theorem totalVariationOn_Ioo_eq_eVariationOn_of_continuousOn {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Ioo a b)) :
    totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u = eVariationOn u (Set.Ioo a b) := by
  rw [totalVariationOn_Ioo_eq_eVariationOn_approxContSet (hu.locallyIntegrableOn measurableSet_Ioo),
    approxContSet_eq_of_isOpen_continuousOn isOpen_Ioo hu]

/-- For a continuous function on `(a, ∞)`, distributional total variation equals classical pointwise
variation on `(a, ∞)`. -/
theorem totalVariationOn_Ioi_eq_eVariationOn_of_continuousOn {a : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Ioi a)) :
    totalVariationOn volume ⟨Set.Ioi a, isOpen_Ioi⟩ u = eVariationOn u (Set.Ioi a) := by
  rw [totalVariationOn_Ioi_eq_eVariationOn_approxContSet (hu.locallyIntegrableOn measurableSet_Ioi),
    approxContSet_eq_of_isOpen_continuousOn isOpen_Ioi hu]

/-- For a continuous function on `(-∞, b)`, distributional total variation equals classical
pointwise variation on `(-∞, b)`. -/
theorem totalVariationOn_Iio_eq_eVariationOn_of_continuousOn {b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Iio b)) :
    totalVariationOn volume ⟨Set.Iio b, isOpen_Iio⟩ u = eVariationOn u (Set.Iio b) := by
  rw [totalVariationOn_Iio_eq_eVariationOn_approxContSet (hu.locallyIntegrableOn measurableSet_Iio),
    approxContSet_eq_of_isOpen_continuousOn isOpen_Iio hu]

/-- For a globally continuous function `u : ℝ → ℝ`, whole-line distributional total variation equals
classical pointwise variation `eVariationOn u Set.univ`. -/
theorem totalVariationOn_top_eq_eVariationOn_of_continuous {u : ℝ → ℝ} (hu : Continuous u) :
    totalVariationOn volume ⊤ u = eVariationOn u Set.univ := by
  rw [totalVariationOn_top_eq_eVariationOn_approxContSet hu.locallyIntegrable,
    approxContSet_eq_of_isOpen_continuousOn isOpen_univ hu.continuousOn]

/-- Bridge between whole-line distributional total variation and Wiener's `1`-variation
`ePVariationOn 1` along `approxContSet u Set.univ`. -/
theorem totalVariationOn_top_eq_ePVariationOn_one_approxContSet {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) :
    totalVariationOn volume ⊤ u = ePVariationOn 1 u (approxContSet u Set.univ) := by
  rw [ePVariationOn_one, totalVariationOn_top_eq_eVariationOn_approxContSet hu]

/-- **Characterization of distributional variation via `C¹_c` test functions**: for every open
`Ω ⊆ ℝ` and locally integrable `u` on `Ω`, `totalVariationOn volume Ω u` equals the supremum of
`-∫ u * deriv φ` over compactly supported `C¹` functions `φ` supported in `Ω` with `|φ| ≤ 1`. -/
theorem totalVariationOn_eq_iSup_contDiff_one {Ω : Opens ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    totalVariationOn volume Ω u =
      ⨆ (φ : ℝ → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
        (_ : ∀ x, |φ x| ≤ 1), ENNReal.ofReal (-∫ x, u x * deriv φ x) := by
  refine le_antisymm ?_ ?_
  · refine totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
    refine le_iSup_of_le (fun x ↦ -φ x) (le_iSup_of_le (φ.contDiff.of_le (by simp)).neg
      (le_iSup_of_le φ.hasCompactSupport.neg (le_iSup_of_le
        ((tsupport_neg (φ : ℝ → ℝ)) ▸ φ.tsupport_subset)
        (le_iSup_of_le (fun x ↦ by simpa [Real.norm_eq_abs] using hφ x) ?_))))
    rw [show -∫ x, u x * deriv (fun t ↦ -φ t) x = ∫ x, TestFunction.divergenceCLM φ x * u x by
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [TestFunction.divergenceCLM_apply_eq_deriv, deriv.fun_neg]; ring]
  · refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hcs ↦ iSup_le fun hsub ↦
      iSup_le fun hbd ↦ ?_
    by_cases htop : totalVariationOn volume Ω u = ⊤
    · rw [htop]; exact le_top
    obtain ⟨δ, hδ, hδΩ⟩ := hcs.isCompact.exists_cthickening_subset_open Ω.isOpen hsub
    set K : Set ℝ := Metric.cthickening δ (tsupport φ)
    have hK_comp : IsCompact K := hcs.isCompact.cthickening
    have hφK : tsupport φ ⊆ K := Metric.self_subset_cthickening _
    have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hδΩ hK_comp
    set M : ℝ := ∫ x in K, ‖u x‖
    set V : ℝ := (totalVariationOn volume Ω u).toReal
    have hV_eq : ENNReal.ofReal V = totalVariationOn volume Ω u := ENNReal.ofReal_toReal htop
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    rw [← hV_eq]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    set η : ℝ := ε / (V + M + 1)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨ψ, hψK, hψ⟩ :=
      hφ.exists_testFunction_dist_le_and_dist_fderiv_le hcs.isCompact subset_rfl hδ hδΩ hη_pos
    have hφ'_int : Integrable (fun x ↦ u x * deriv φ x) volume := by
      have hc_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
      obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hc_cont.continuousOn
      have hintK : IntegrableOn (fun x ↦ u x * deriv φ x) K volume :=
        huK.mul_bdd hc_cont.aestronglyMeasurable.restrict
          (by filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with x hx
              exact hC x hx)
      refine (integrableOn_iff_integrable_of_support_subset ?_).mp hintK
      exact fun x hx ↦ hφK (tsupport_deriv_subset (subset_tsupport (deriv φ)
        fun h0 ↦ hx (by simp [h0])))
    have hψ'_int : Integrable (fun x ↦ u x * deriv (ψ : ℝ → ℝ) x) volume :=
      (TestFunction.integrable_smul (TestFunction.divergenceCLM ψ) hu).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [smul_eq_mul, TestFunction.divergenceCLM_apply_eq_deriv, mul_comm])
    have hdiff_bound : |(∫ x, u x * deriv φ x) - ∫ x, u x * deriv (ψ : ℝ → ℝ) x| ≤ η * M := by
      rw [← integral_sub hφ'_int hψ'_int,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h1 : deriv φ x = 0 := image_eq_zero_of_notMem_tsupport
            fun hm ↦ hx (hφK (tsupport_deriv_subset hm))
          have h2 : deriv (ψ : ℝ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
            fun hm ↦ hx (hψK (tsupport_deriv_subset hm))
          simp [h1, h2],
        setIntegral_congr_fun hK_comp.isClosed.measurableSet fun x _ ↦ (mul_sub _ _ _).symm]
      calc |∫ x in K, u x * (deriv φ x - deriv (ψ : ℝ → ℝ) x)|
          = ‖∫ x in K, u x * (deriv φ x - deriv (ψ : ℝ → ℝ) x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in K, ‖u x * (deriv φ x - deriv (ψ : ℝ → ℝ) x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in K, η * ‖u x‖ := by
            refine setIntegral_mono_on (((hφ'_int.sub hψ'_int).integrableOn (s := K)).congr_fun
              (fun x _ ↦ (mul_sub _ _ _).symm) hK_comp.isClosed.measurableSet).norm
              (huK.norm.const_mul η) hK_comp.isClosed.measurableSet fun x _ ↦ ?_
            rw [norm_mul, mul_comm ‖u x‖]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc ‖deriv φ x - deriv (ψ : ℝ → ℝ) x‖
                = ‖(fderiv ℝ (ψ : ℝ → ℝ) x - fderiv ℝ φ x) 1‖ := by
                  rw [norm_sub_rev, sub_apply, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
              _ ≤ ‖fderiv ℝ (ψ : ℝ → ℝ) x - fderiv ℝ φ x‖ * ‖(1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ η := by simpa [dist_eq_norm] using (hψ x).2
        _ = η * M := integral_const_mul η _
    have hψ_norm : ∀ x, ‖(ψ : ℝ → ℝ) x‖ ≤ 1 + η := fun x ↦ by
      have h1 : ‖(ψ : ℝ → ℝ) x‖ ≤ ‖φ x‖ + dist (ψ x) (φ x) := by
        simpa [dist_eq_norm] using norm_le_insert' (ψ x) (φ x)
      linarith [(hψ x).1, show ‖φ x‖ ≤ 1 by simpa [Real.norm_eq_abs] using hbd x]
    have hψ_var : |∫ x, u x * deriv (ψ : ℝ → ℝ) x| ≤ (1 + η) * V := by
      have htv := ofReal_abs_integral_le_ofReal_mul_totalVariationOn (μ := volume) (u := u) ψ
        hψ_norm
      rw [show ENNReal.ofReal (1 + η) * totalVariationOn volume Ω u =
          ENNReal.ofReal ((1 + η) * V) by rw [← hV_eq, ENNReal.ofReal_mul (by linarith)],
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at htv
      exact (le_of_eq (by
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [TestFunction.divergenceCLM_apply_eq_deriv, mul_comm]))).trans htv
    have hη_mul : η * (V + M) ≤ ε := by
      dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [(abs_le.mp hdiff_bound).1, (abs_le.mp hdiff_bound).2,
      (abs_le.mp hψ_var).1, (abs_le.mp hψ_var).2]

/-- For a 1D function with weak derivative `u'` on `Ω` against an additive Haar measure `μ`,
the distributional total variation `totalVariationOn μ Ω u` equals `∫⁻ x in Ω, ‖u' x‖ₑ ∂μ`. -/
theorem HasWeakLineDerivOn.totalVariationOn_eq_setLIntegral_enorm
    {μ : Measure ℝ} [μ.IsAddHaarMeasure] {Ω : Opens ℝ} {u u' : ℝ → ℝ}
    (h : HasWeakLineDerivOn μ Ω u u' 1) :
    totalVariationOn μ Ω u = ∫⁻ x in (Ω : Set ℝ), ‖u' x‖ₑ ∂μ := by
  let U : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ u' x • ContinuousLinearMap.id ℝ ℝ
  have hU : HasWeakFDerivOn μ Ω u U := hasWeakFDerivOn_iff.mpr fun v ↦ by
    have hv := h.smul_direction v
    rw [show v • (1 : ℝ) = v by simp] at hv
    exact hv.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [U, mul_comm])
  rw [hU.totalVariationOn_eq_setLIntegral_enorm]
  refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]; congr 1; ext; simp [U, norm_smul]

/-- If `u` is locally integrable on `ℝ` and continuous on `{0}ᶜ`, then its whole-line
distributional total variation equals the pointwise variation `eVariationOn u ({0}ᶜ)`. -/
theorem totalVariationOn_top_eq_eVariationOn_compl_zero {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) (hcont : ContinuousOn u ({0}ᶜ : Set ℝ)) :
    totalVariationOn volume ⊤ u = eVariationOn u ({0}ᶜ : Set ℝ) := by
  rw [totalVariationOn_top_eq_eVariationOn_approxContSet hu]
  have hsub : ({0}ᶜ : Set ℝ) ⊆ approxContSet u Set.univ := fun x hx ↦
    mem_approxContSet.mpr ⟨mem_univ x, isApproxContinuousAt_of_continuousAt
      (hcont.continuousAt (isOpen_compl_singleton.mem_nhds hx))⟩
  refine le_antisymm (eVariationOn_le_of_mapClusterPt fun x hx ↦ ?_) (eVariationOn.mono u hsub)
  by_cases hx0 : x = 0
  · subst hx0; rw [mapClusterPt_iff_frequently]
    intro V hV; rw [Filter.frequently_iff]; intro U hU
    obtain ⟨W, hW_open, h0W, hWU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    obtain ⟨z, hz_ball, hz_ne, hzV⟩ := exists_mem_inter_pos_measure_of_hasApproxTendstoAt
      (isApproxContinuousAt_iff.mp (mem_approxContSet.mp hx).2) hV hr (measure_singleton (0 : ℝ))
    exact ⟨z, hWU ⟨hball hz_ball, hz_ne⟩, hzV⟩
  · exact ClusterPt.mono (ClusterPt.of_le_nhds (pure_le_nhds (u x)))
      (by simpa using Filter.map_mono (pure_le_nhdsWithin (s := ({0}ᶜ : Set ℝ)) hx0))

private lemma split_zero_term_eq {u : ℝ → ℝ} (hcont : ContinuousOn u ({0}ᶜ : Set ℝ))
    {n : ℕ} (hn : 2 ≤ n) :
    totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))), isOpen_Ioo⟩ u +
      edist (u (-(1 / (n : ℝ)))) (u (1 / (n : ℝ))) +
      totalVariationOn volume ⟨Set.Ioo (1 / (n : ℝ)) (n : ℝ), isOpen_Ioo⟩ u =
      eVariationOn u (Set.Icc (-(n : ℝ)) (-(1 / (n : ℝ))) ∪ Set.Icc (1 / (n : ℝ)) (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hinv_lt : (1 : ℝ) / n < n := by
    rw [div_lt_iff₀ hn_pos]; nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hL_cont : ContinuousOn u (Set.Icc (-(n : ℝ)) (-(1 / (n : ℝ)))) :=
    hcont.mono fun _ hx ↦ ne_of_lt (hx.2.trans_lt (neg_lt_zero.mpr (by positivity)))
  have hR_cont : ContinuousOn u (Set.Icc (1 / (n : ℝ)) (n : ℝ)) :=
    hcont.mono fun _ hx ↦ ne_of_gt ((div_pos one_pos hn_pos).trans_le hx.1)
  rw [totalVariationOn_Ioo_eq_eVariationOn_of_continuousOn (hL_cont.mono Ioo_subset_Icc_self),
    totalVariationOn_Ioo_eq_eVariationOn_of_continuousOn (hR_cont.mono Ioo_subset_Icc_self),
    ← eVariationOn_Icc_eq_Ioo_of_continuousOn (by linarith) hL_cont,
    ← eVariationOn_Icc_eq_Ioo_of_continuousOn hinv_lt hR_cont,
    eVariationOn.union' u (isGreatest_Icc (by linarith)) (isLeast_Icc hinv_lt.le)
      (by linarith [div_pos one_pos hn_pos])]

private lemma split_zero_term_le {u : ℝ → ℝ} (hu : LocallyIntegrable u volume)
    (hcont : ContinuousOn u ({0}ᶜ : Set ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))), isOpen_Ioo⟩ u +
      edist (u (-(1 / (n : ℝ)))) (u (1 / (n : ℝ))) +
      totalVariationOn volume ⟨Set.Ioo (1 / (n : ℝ)) (n : ℝ), isOpen_Ioo⟩ u ≤
      totalVariationOn volume ⊤ u := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [split_zero_term_eq hcont hn, totalVariationOn_top_eq_eVariationOn_compl_zero hu hcont]
  exact eVariationOn.mono u (union_subset
    (fun _ hx ↦ ne_of_lt (hx.2.trans_lt (neg_lt_zero.mpr (by positivity))))
    (fun _ hx ↦ ne_of_gt ((div_pos one_pos hn_pos).trans_le hx.1)))

/-- **Exhaustion across `0` for functions continuous on `{0}ᶜ`**: as `n → ∞`, the sum
`totalVariationOn (-n, -1/n) u + edist (u (-1/n)) (u (1/n)) + totalVariationOn (1/n, n) u`
converges to `totalVariationOn volume ⊤ u`. -/
theorem tendsto_totalVariationOn_split_zero {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) (hcont : ContinuousOn u ({0}ᶜ : Set ℝ)) :
    Tendsto (fun n : ℕ ↦
      totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))), isOpen_Ioo⟩ u +
        edist (u (-(1 / (n : ℝ)))) (u (1 / (n : ℝ))) +
        totalVariationOn volume ⟨Set.Ioo (1 / (n : ℝ)) (n : ℝ), isOpen_Ioo⟩ u)
      atTop (𝓝 (totalVariationOn volume ⊤ u)) := by
  let K : ℕ → Set ℝ := fun n ↦
    if n < 2 then ∅ else Set.Icc (-(n : ℝ)) (-(1 / (n : ℝ))) ∪ Set.Icc (1 / (n : ℝ)) (n : ℝ)
  have hK_mono : Monotone K := fun m n hmn ↦ by
    dsimp only [K]; split_ifs with hm hn hn
    · exact Subset.rfl
    · exact empty_subset _
    · omega
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hmnR : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      have hinv : 1 / (n : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hmnR
      exact union_subset_union (Icc_subset_Icc (neg_le_neg hmnR) (neg_le_neg hinv))
        (Icc_subset_Icc hinv hmnR)
  have hK_union : (⋃ n : ℕ, K n) = ({0}ᶜ : Set ℝ) := by
    refine Subset.antisymm (iUnion_subset fun n ↦ ?_) ?_
    · dsimp only [K]; split_ifs with hn
      · exact empty_subset _
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        exact union_subset (fun _ hx ↦ ne_of_lt (hx.2.trans_lt (neg_lt_zero.mpr (by positivity))))
          (fun _ hx ↦ ne_of_gt ((div_pos one_pos hn_pos).trans_le hx.1))
    · have hS : (⋃ n : ℕ, Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))) ∪ Set.Ioo (1 / (n : ℝ)) (n : ℝ)) =
          ({0}ᶜ : Set ℝ) := by
        rw [iUnion_union_distrib, iUnion_Ioo_neg_inv_nat, iUnion_Ioo_inv_nat]
        ext x
        simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff, ne_iff_lt_or_gt]
      rw [← hS]
      refine iUnion_mono fun n ↦ ?_
      by_cases hn : n < 2
      · interval_cases n <;> simp [K]
      · simp only [K, hn, ↓reduceIte]
        exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hlim : Tendsto (fun n : ℕ ↦ eVariationOn u (K n)) atTop
      (𝓝 (totalVariationOn volume ⊤ u)) := by
    rw [totalVariationOn_top_eq_eVariationOn_compl_zero hu hcont, ← hK_union,
      eVariationOn_iUnion_of_monotone u hK_mono]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ eVariationOn.mono u (hK_mono hmn)
  refine hlim.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  simp only [K, Nat.not_lt.mpr hn, ↓reduceIte]
  exact (split_zero_term_eq hcont hn).symm

/-- **Supremum splitting across `0` for functions continuous on `{0}ᶜ`**: `totalVariationOn ⊤ u`
equals the supremum over `n ≥ 2` of
`totalVariationOn (-n, -1/n) u + edist (u (-1/n)) (u (1/n)) + totalVariationOn (1/n, n) u`. -/
theorem totalVariationOn_top_eq_iSup_split_zero {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) (hcont : ContinuousOn u ({0}ᶜ : Set ℝ)) :
    totalVariationOn volume ⊤ u =
      ⨆ (n : ℕ) (_ : 2 ≤ n),
        totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))), isOpen_Ioo⟩ u +
          edist (u (-(1 / (n : ℝ)))) (u (1 / (n : ℝ))) +
          totalVariationOn volume ⟨Set.Ioo (1 / (n : ℝ)) (n : ℝ), isOpen_Ioo⟩ u := by
  have ht := tendsto_totalVariationOn_split_zero hu hcont
  refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_)
    (iSup₂_le fun n hn ↦ split_zero_term_le hu hcont hn)
  obtain ⟨n, hlt, hn⟩ := (((tendsto_order.mp ht).1 c hc).and (eventually_ge_atTop 2)).exists
  exact hlt.trans_le (le_iSup₂ (f := fun (n : ℕ) (_ : 2 ≤ n) ↦
    totalVariationOn volume ⟨Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))), isOpen_Ioo⟩ u +
      edist (u (-(1 / (n : ℝ)))) (u (1 / (n : ℝ))) +
      totalVariationOn volume ⟨Set.Ioo (1 / (n : ℝ)) (n : ℝ), isOpen_Ioo⟩ u) n hn)

/-- **Splitting distributional total variation at `0`**: if `u` is locally integrable on `ℝ`,
continuous on `(-∞, 0)` and `(0, ∞)`, and has finite one-sided limits `lL` and `lR` at `0`, then
`totalVariationOn volume ⊤ u = totalVariationOn (-∞, 0) u + |lR - lL| + totalVariationOn (0, ∞) u`.
-/
theorem totalVariationOn_top_eq_split_zero {u : ℝ → ℝ} {lL lR : ℝ}
    (hu : LocallyIntegrable u volume)
    (hneg : ContinuousOn u (Set.Iio 0)) (hpos : ContinuousOn u (Set.Ioi 0))
    (hlL : Tendsto u (𝓝[<] 0) (𝓝 lL)) (hlR : Tendsto u (𝓝[>] 0) (𝓝 lR)) :
    totalVariationOn volume ⊤ u =
      totalVariationOn volume ⟨Set.Iio 0, isOpen_Iio⟩ u + ENNReal.ofReal |lR - lL| +
        totalVariationOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ u := by
  have hcont : ContinuousOn u ({0}ᶜ : Set ℝ) := by
    rw [show ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi,
        ne_iff_lt_or_gt]]
    exact hneg.union_of_isOpen hpos isOpen_Iio isOpen_Ioi
  let ΩL : ℕ → Opens ℝ := fun n ↦ ⟨Set.Ioo (-(n : ℝ)) (-(1 / (n : ℝ))), isOpen_Ioo⟩
  let ΩR : ℕ → Opens ℝ := fun n ↦ ⟨Set.Ioo (1 / (n : ℝ)) (n : ℝ), isOpen_Ioo⟩
  have hL_mono : Monotone ΩL := fun m n hmn ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [ΩL]
    · have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      exact Ioo_subset_Ioo (neg_le_neg (Nat.cast_le.mpr hmn))
        (neg_le_neg (one_div_le_one_div_of_le this (Nat.cast_le.mpr hmn)))
  have hR_mono : Monotone ΩR := fun m n hmn ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [ΩR]
    · have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      exact Ioo_subset_Ioo (one_div_le_one_div_of_le this (Nat.cast_le.mpr hmn))
        (Nat.cast_le.mpr hmn)
  have hL_lim : Tendsto (fun n : ℕ ↦ totalVariationOn volume (ΩL n) u) atTop
      (𝓝 (totalVariationOn volume ⟨Set.Iio 0, isOpen_Iio⟩ u)) := by
    have hsup : (⨆ n, ΩL n) = ⟨Set.Iio 0, isOpen_Iio⟩ :=
      Opens.ext (by rw [Opens.coe_iSup]; exact iUnion_Ioo_neg_inv_nat)
    rw [← hsup, totalVariationOn_iSup hL_mono.directed_le]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ totalVariationOn_mono (hL_mono hmn)
  have hR_lim : Tendsto (fun n : ℕ ↦ totalVariationOn volume (ΩR n) u) atTop
      (𝓝 (totalVariationOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ u)) := by
    have hsup : (⨆ n, ΩR n) = ⟨Set.Ioi 0, isOpen_Ioi⟩ :=
      Opens.ext (by rw [Opens.coe_iSup]; exact iUnion_Ioo_inv_nat)
    rw [← hsup, totalVariationOn_iSup hR_mono.directed_le]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ totalVariationOn_mono (hR_mono hmn)
  have hpos_seq : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_atTop_nhds_zero_nat
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact div_pos one_pos (by positivity))
  have hneg_seq : Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ))) atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact neg_lt_zero.mpr (div_pos one_pos (by positivity)))
  have hj_lim : Tendsto (fun n : ℕ ↦ edist (u (-(1 / (n : ℝ)))) (u (1 / (n : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal |lR - lL|)) := by
    rw [show ENNReal.ofReal |lR - lL| = edist lL lR by rw [edist_comm, edist_dist, Real.dist_eq]]
    exact (hlL.comp hneg_seq).edist (hlR.comp hpos_seq)
  exact tendsto_nhds_unique (tendsto_totalVariationOn_split_zero hu hcont)
    ((hL_lim.add hj_lim).add hR_lim)

/-- **Weak-derivative `L¹_loc` lower semicontinuity**: if `fₙ → f` in `L¹_loc(Ω)`, `f` has weak
derivative `f'` on `Ω`, and eventually `fₙ i` has weak derivative `fₙ' i` on `Ω`, then
`totalVariationOn μ Ω f' ≤ liminf (totalVariationOn μ Ω (fₙ' i)) l`. -/
theorem totalVariationOn_weakDeriv_le_liminf {ι : Type*} {l : Filter ι} {μ : Measure ℝ}
    {Ω : Opens ℝ} {f f' : ℝ → ℝ} {fₙ fₙ' : ι → ℝ → ℝ}
    (hf : HasWeakLineDerivOn μ Ω f f' 1)
    (hfₙ : ∀ᶠ i in l, HasWeakLineDerivOn μ Ω (fₙ i) (fₙ' i) 1)
    (hconv : ∀ K : Set ℝ, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖fₙ i x - f x‖ₑ ∂μ) l (𝓝 0)) :
    totalVariationOn μ Ω f' ≤ liminf (fun i ↦ totalVariationOn μ Ω (fₙ' i)) l := by
  refine totalVariationOn_le_liminf_of_tendsto_integral fun ψ ↦ ?_
  let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  have hdψ_coe : ∀ x, (dψ : ℝ → ℝ) x = lineDeriv ℝ (ψ : ℝ → ℝ) x 1 := fun _ ↦
    TestFunction.lineDerivCLM_apply_of_le le_top
  have hbound : ∀ w : ℝ → ℝ, ‖∫ x, (dψ : ℝ → ℝ) x * w x ∂μ‖ₑ ≤
      ‖dψ.toBoundedContinuousFunction‖ₑ * ∫⁻ x in tsupport dψ, ‖w x‖ₑ ∂μ := fun w ↦ by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top,
      ← lintegral_indicator (isClosed_tsupport _).measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ tsupport dψ
    · rw [Set.indicator_of_mem hx, eNorm_mul]; gcongr
      exact eNorm_le_iff_norm_le.mpr <| by
        simpa [dψ.coe_toBoundedContinuousFunction] using
          dψ.toBoundedContinuousFunction.norm_coe_le_norm x
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hlim_dψ : Tendsto (fun i ↦ ∫ x, (dψ : ℝ → ℝ) x * fₙ i x ∂μ) l
      (𝓝 (∫ x, (dψ : ℝ → ℝ) x * f x ∂μ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hlim := ENNReal.Tendsto.const_mul (a := ‖dψ.toBoundedContinuousFunction‖ₑ)
      (hconv _ dψ.hasCompactSupport.isCompact dψ.tsupport_subset) (Or.inr eNorm_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) (hfₙ.mono fun i hi ↦ ?_)
    rw [eDist_eq_eNorm_sub,
      ← integral_sub (by simpa using dψ.integrable_smul hi.locallyIntegrableOn)
        (by simpa using dψ.integrable_smul hf.locallyIntegrableOn)]
    simpa only [mul_sub] using hbound fun x ↦ fₙ i x - f x
  have hneg_lim := hlim_dψ.neg
  have htarget : -(∫ x, (dψ : ℝ → ℝ) x * f x ∂μ) = ∫ x, (ψ : ℝ → ℝ) x * f' x ∂μ := by
    have h1 := hf.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    simp only [smul_eq_mul, ← hdψ_coe] at h1; linarith
  rw [htarget] at hneg_lim
  refine hneg_lim.congr' (hfₙ.mono fun i hi ↦ ?_)
  have h1 := hi.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  simp only [smul_eq_mul, ← hdψ_coe] at h1; linarith

/-- **Weak-derivative lower semicontinuity under locally uniform convergence**: specialization of
`totalVariationOn_weakDeriv_le_liminf` when `fₙ → f` locally uniformly on `Ω`. -/
theorem totalVariationOn_weakDeriv_le_liminf_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} {Ω : Opens ℝ} {f f' : ℝ → ℝ} {fₙ fₙ' : ι → ℝ → ℝ}
    (hf : HasWeakLineDerivOn volume Ω f f' 1)
    (hfₙ : ∀ᶠ i in l, HasWeakLineDerivOn volume Ω (fₙ i) (fₙ' i) 1)
    (hconv : TendstoLocallyUniformlyOn fₙ f l (Ω : Set ℝ)) :
    totalVariationOn volume Ω f' ≤ liminf (fun i ↦ totalVariationOn volume Ω (fₙ' i)) l := by
  refine totalVariationOn_weakDeriv_le_liminf hf hfₙ fun K hK hKΩ ↦ ?_
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact Ω.isOpen).mp hconv K hKΩ hK
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne (volume K) 0 with hK0 | hKpos
  · exact Eventually.of_forall fun _ ↦ by simp [Measure.restrict_eq_zero.mpr hK0]
  · have hvol_lt : volume K < ⊤ := hK.measure_lt_top
    have hvol_pos : 0 < (volume K).toReal := ENNReal.toReal_pos hKpos hvol_lt.ne
    let δ : ℝ := if ε = ⊤ then 1 else ε.toReal / (volume K).toReal
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with htop
      · exact zero_lt_one
      · exact div_pos (ENNReal.toReal_pos hε.ne' htop) hvol_pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni δ hδ_pos] with i hi
    calc ∫⁻ x in K, ‖fₙ i x - f x‖ₑ
        ≤ ∫⁻ _ in K, ENNReal.ofReal δ := setLIntegral_mono' hK.isClosed.measurableSet fun x hx ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            have hdist := hi x hx; rw [Real.dist_eq, abs_sub_comm] at hdist
            exact ENNReal.ofReal_le_ofReal hdist.le
      _ = ENNReal.ofReal δ * volume K := setLIntegral_const K (ENNReal.ofReal δ)
      _ ≤ ε := by
            dsimp only [δ]; split_ifs with htop
            · subst htop; exact le_top
            · exact le_of_eq <| by
                nth_rw 2 [← ENNReal.ofReal_toReal hvol_lt.ne]
                rw [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hvol_pos.le),
                  div_mul_cancel₀ _ hvol_pos.ne', ENNReal.ofReal_toReal htop]

end TauCeti

/-! ### Part 2: Extended and real approximate oscillation (`q = ∞` variation) -/

section ApproxOscDefs

variable {E : Type*} [PseudoEMetricSpace E]

/-- Extended **approximate oscillation** (`q = ∞` variation) of `u : ℝ → E` on `s ⊆ ℝ`, defined
as the supremum of `edist (u x) (u y)` over pairs `x, y ∈ approxContSet u s`. -/
noncomputable def eApproxOscOn (u : ℝ → E) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ (x ∈ approxContSet u s) (y ∈ approxContSet u s), edist (u x) (u y)

/-- Real-valued **approximate oscillation** of `u : ℝ → E` on `s ⊆ ℝ`, defined as
`(eApproxOscOn u s).toReal`. -/
noncomputable def approxOscOn (u : ℝ → E) (s : Set ℝ) : ℝ :=
  (eApproxOscOn u s).toReal

/-- Defining supremum formula for `eApproxOscOn`. -/
theorem eApproxOscOn_def (u : ℝ → E) (s : Set ℝ) :
    eApproxOscOn u s =
      ⨆ (x ∈ approxContSet u s) (y ∈ approxContSet u s), edist (u x) (u y) := by rfl

/-- Defining `ENNReal.toReal` formula for `approxOscOn`. -/
theorem approxOscOn_def (u : ℝ → E) (s : Set ℝ) :
    approxOscOn u s = (eApproxOscOn u s).toReal := by rfl

/-- The real-valued approximate oscillation is nonnegative. -/
theorem approxOscOn_nonneg (u : ℝ → E) (s : Set ℝ) : 0 ≤ approxOscOn u s :=
  ENNReal.toReal_nonneg

/-- Coercing `approxOscOn u s` back to `ℝ≥0∞` recovers `eApproxOscOn u s` when finite. -/
@[simp, grind =] theorem ofReal_approxOscOn {u : ℝ → E} {s : Set ℝ}
    (hu : eApproxOscOn u s ≠ ⊤) :
    ENNReal.ofReal (approxOscOn u s) = eApproxOscOn u s := ENNReal.ofReal_toReal hu

/-- Upper-bound characterization of `eApproxOscOn`. -/
theorem eApproxOscOn_le_iff {u : ℝ → E} {s : Set ℝ} {c : ℝ≥0∞} :
    eApproxOscOn u s ≤ c ↔
      ∀ x ∈ approxContSet u s, ∀ y ∈ approxContSet u s, edist (u x) (u y) ≤ c := by
  simp only [eApproxOscOn_def, iSup_le_iff]

@[simp, grind =] theorem eApproxOscOn_empty (u : ℝ → E) : eApproxOscOn u ∅ = 0 := by
  simp [eApproxOscOn_def]

@[simp, grind =] theorem approxOscOn_empty (u : ℝ → E) : approxOscOn u ∅ = 0 := by
  simp [approxOscOn_def]

@[simp] theorem eApproxOscOn_const (c : E) (s : Set ℝ) :
    eApproxOscOn (fun _ ↦ c) s = 0 := by
  rw [← nonpos_iff_eq_zero, eApproxOscOn_le_iff]; intro _ _ _ _; simp

@[simp] theorem approxOscOn_const (c : E) (s : Set ℝ) :
    approxOscOn (fun _ ↦ c) s = 0 := by
  simp [approxOscOn_def]

/-- Domain monotonicity of `eApproxOscOn`. -/
theorem eApproxOscOn_mono (u : ℝ → E) {s t : Set ℝ} (hst : s ⊆ t) :
    eApproxOscOn u s ≤ eApproxOscOn u t :=
  eApproxOscOn_le_iff.mpr fun x hx y hy ↦
    le_iSup₂_of_le x (approxContSet_mono u hst hx)
      (le_iSup₂_of_le y (approxContSet_mono u hst hy) le_rfl)

/-- Extended approximate oscillation is bounded above by pointwise variation along
`approxContSet u s`. -/
theorem eApproxOscOn_le_eVariationOn_approxContSet (u : ℝ → E) (s : Set ℝ) :
    eApproxOscOn u s ≤ eVariationOn u (approxContSet u s) :=
  eApproxOscOn_le_iff.mpr fun _ hx _ hy ↦ eVariationOn.edist_le u hx hy

end ApproxOscDefs

section ApproxOscProperties

@[simp, grind =] theorem eApproxOscOn_zero {E : Type*} [SeminormedAddCommGroup E] (s : Set ℝ) :
    eApproxOscOn (0 : ℝ → E) s = 0 := eApproxOscOn_const 0 s

@[simp, grind =] theorem approxOscOn_zero {E : Type*} [SeminormedAddCommGroup E] (s : Set ℝ) :
    approxOscOn (0 : ℝ → E) s = 0 := approxOscOn_const 0 s

private lemma eApproxOscOn_le_of_ae_eq_open {E : Type*} [PseudoEMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {u v : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hv : AEMeasurable v (volume.restrict U))
    (huv : u =ᵐ[volume.restrict U] v) :
    eApproxOscOn u U ≤ eApproxOscOn v U := by
  have hnull : volume (U \ approxContSet v U) = 0 := hv.measure_diff_approxContSet_of_isOpen hU
  refine eApproxOscOn_le_iff.mpr fun x hx y hy ↦ ?_
  obtain ⟨δx, hδx, hbx⟩ := Metric.isOpen_iff.mp hU x (mem_approxContSet.mp hx).1
  obtain ⟨δy, hδy, hby⟩ := Metric.isOpen_iff.mp hU y (mem_approxContSet.mp hy).1
  have hvx : HasApproxTendstoAt v x (u x) :=
    (isApproxContinuousAt_iff.mp (mem_approxContSet.mp hx).2).congr_ae_ball hδx
      (ae_mono (Measure.restrict_mono hbx le_rfl) huv)
  have hvy : HasApproxTendstoAt v y (u y) :=
    (isApproxContinuousAt_iff.mp (mem_approxContSet.mp hy).2).congr_ae_ball hδy
      (ae_mono (Measure.restrict_mono hby le_rfl) huv)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)
  obtain ⟨x', hx'_ball, hx'_not, hx'_val⟩ := exists_mem_inter_pos_measure_of_hasApproxTendstoAt
    hvx (Metric.eball_mem_nhds (u x) hε2) hδx hnull
  obtain ⟨y', hy'_ball, hy'_not, hy'_val⟩ := exists_mem_inter_pos_measure_of_hasApproxTendstoAt
    hvy (Metric.eball_mem_nhds (u y) hε2) hδy hnull
  have hx'_mem : x' ∈ approxContSet v U := by_contra fun hn ↦ hx'_not ⟨hbx hx'_ball, hn⟩
  have hy'_mem : y' ∈ approxContSet v U := by_contra fun hn ↦ hy'_not ⟨hby hy'_ball, hn⟩
  have hle_osc : edist (v x') (v y') ≤ eApproxOscOn v U :=
    le_iSup₂_of_le x' hx'_mem (le_iSup₂_of_le y' hy'_mem le_rfl)
  have hdx : edist (u x) (v x') ≤ (ε : ℝ≥0∞) / 2 := by
    rw [edist_comm]; exact (Metric.mem_eball.mp hx'_val).le
  have hdy : edist (v y') (u y) ≤ (ε : ℝ≥0∞) / 2 := (Metric.mem_eball.mp hy'_val).le
  calc edist (u x) (u y)
      ≤ edist (u x) (v x') + edist (v x') (u y) := edist_triangle _ _ _
    _ ≤ edist (u x) (v x') + (edist (v x') (v y') + edist (v y') (u y)) := by
        gcongr; exact edist_triangle _ _ _
    _ ≤ (ε : ℝ≥0∞) / 2 + (eApproxOscOn v U + (ε : ℝ≥0∞) / 2) := by gcongr
    _ = eApproxOscOn v U + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = eApproxOscOn v U + ε := by rw [ENNReal.add_halves]

/-- Almost-everywhere congruence of `eApproxOscOn` on an open set `U ⊆ ℝ` for almost-everywhere
measurable functions into a second-countable space. -/
theorem eApproxOscOn_congr_ae {E : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {u v : ℝ → E} {U : Set ℝ} (hU : IsOpen U)
    (hu : AEMeasurable u (volume.restrict U)) (huv : u =ᵐ[volume.restrict U] v) :
    eApproxOscOn u U = eApproxOscOn v U :=
  le_antisymm (eApproxOscOn_le_of_ae_eq_open hU (hu.congr huv) huv)
    (eApproxOscOn_le_of_ae_eq_open hU hu huv.symm)

/-- On `Set.univ`, for an almost-everywhere measurable real function that is essentially bounded
above and below, `eApproxOscOn u Set.univ = ENNReal.ofReal (essSup u volume - essInf u volume)`.
-/
theorem eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf {u : ℝ → ℝ}
    (hu : AEMeasurable u volume)
    (hb_up : IsBoundedUnder (· ≤ ·) (ae volume) u)
    (hb_lo : IsBoundedUnder (· ≥ ·) (ae volume) u) :
    eApproxOscOn u Set.univ = ENNReal.ofReal (essSup u volume - essInf u volume) := by
  let S := essSup u volume; let I := essInf u volume
  have hae_le : ∀ᵐ z ∂volume, u z ≤ S := ae_le_essSup hb_up
  have hae_ge : ∀ᵐ z ∂volume, I ≤ u z := ae_essInf_le hb_lo
  have hmem_bd : ∀ x ∈ approxContSet u Set.univ, I ≤ u x ∧ u x ≤ S := fun x hx ↦ by
    have hac := isApproxContinuousAt_iff.mp (mem_approxContSet.mp hx).2
    refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
    · obtain ⟨_, _, hz_not, hz_lt⟩ := exists_mem_inter_pos_measure_of_hasApproxTendstoAt hac
        (Iio_mem_nhds (not_le.mp hlt)) zero_lt_one
        (measure_mono_null (s := {z : ℝ | u z < I}) (fun _ hz ↦ not_le.mpr hz) (ae_iff.mp hae_ge))
      exact hz_not hz_lt
    · obtain ⟨_, _, hz_not, hz_gt⟩ := exists_mem_inter_pos_measure_of_hasApproxTendstoAt hac
        (Ioi_mem_nhds (not_le.mp hgt)) zero_lt_one
        (measure_mono_null (s := {z : ℝ | S < u z}) (fun _ hz ↦ not_le.mpr hz) (ae_iff.mp hae_le))
      exact hz_not hz_gt
  have hle : eApproxOscOn u Set.univ ≤ ENNReal.ofReal (S - I) :=
    eApproxOscOn_le_iff.mpr fun x hx y hy ↦ by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
        ⟨by linarith [(hmem_bd x hx).2, (hmem_bd y hy).1],
         by linarith [(hmem_bd y hy).2, (hmem_bd x hx).1]⟩)
  refine le_antisymm hle ?_
  have hfin : eApproxOscOn u Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  suffices S - I - δ / 2 ≤ (eApproxOscOn u Set.univ).toReal by linarith
  by_cases hpos : S - I - δ / 2 ≤ 0
  · exact hpos.trans ENNReal.toReal_nonneg
  have hnull : volume (Set.univ \ approxContSet u Set.univ) = 0 :=
    hu.measure_diff_approxContSet_eq_zero Set.univ
  have hA₁ : volume {z : ℝ | S - δ / 4 < u z} ≠ 0 := fun h0 ↦ by
    have hae1 : u ≤ᵐ[volume] fun _ ↦ S - δ / 4 := by
      rw [Filter.EventuallyLE, ae_iff]; simpa only [not_le] using h0
    linarith [essSup_le_of_ae_le (S - δ / 4) hae1 hb_lo.isCobounded_le]
  have hA₂ : volume {z : ℝ | u z < I + δ / 4} ≠ 0 := fun h0 ↦ by
    have hae2 : (fun _ ↦ I + δ / 4) ≤ᵐ[volume] u := by
      rw [Filter.EventuallyLE, ae_iff]; simpa only [not_le] using h0
    linarith [le_essInf_of_ae_le (I + δ / 4) hae2 hb_up.isCobounded_ge]
  have hex₁ : ∃ x ∈ approxContSet u Set.univ, S - δ / 4 < u x := by
    by_contra hnone; push Not at hnone
    exact hA₁ (measure_mono_null (t := Set.univ \ approxContSet u Set.univ)
      (fun z hz ↦ ⟨mem_univ z, fun hac ↦ (hnone z hac).not_gt hz⟩) hnull)
  have hex₂ : ∃ y ∈ approxContSet u Set.univ, u y < I + δ / 4 := by
    by_contra hnone; push Not at hnone
    exact hA₂ (measure_mono_null (t := Set.univ \ approxContSet u Set.univ)
      (fun z hz ↦ ⟨mem_univ z, fun hac ↦ (hnone z hac).not_gt hz⟩) hnull)
  obtain ⟨x, hx, hux⟩ := hex₁; obtain ⟨y, hy, huy⟩ := hex₂
  have hxy : edist (u x) (u y) ≤ eApproxOscOn u Set.univ :=
    le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal hfin] at hxy
  linarith [le_abs_self (u x - u y)]

/-- For `u ∈ L^∞(ℝ)`,
`eApproxOscOn u Set.univ = ENNReal.ofReal (essSup u volume - essInf u volume)`. -/
theorem MemLp.eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf {u : ℝ → ℝ}
    (hu : MemLp u ⊤ volume) :
    eApproxOscOn u Set.univ = ENNReal.ofReal (essSup u volume - essInf u volume) := by
  have htop : eLpNormEssSup u volume < ⊤ := by
    simpa only [eLpNorm_exponent_top hu.aestronglyMeasurable] using hu.eLpNorm_lt_top
  let C : ℝ := (eLpNormEssSup u volume).toReal
  have hae_abs : ∀ᵐ x ∂volume, |u x| ≤ C :=
    (ae_le_eLpNormEssSup (f := u) (μ := volume)).mono fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal htop.ne] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  exact _root_.eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf hu.aestronglyMeasurable.aemeasurable
    ⟨C, Filter.eventually_map.mpr (hae_abs.mono fun _ hx ↦ (abs_le.mp hx).2)⟩
    ⟨-C, Filter.eventually_map.mpr (hae_abs.mono fun _ hx ↦ (abs_le.mp hx).1)⟩

/-- Nontrivial witness: the extended approximate oscillation of `id` on `(a, b)` (`a ≤ b`) is
`ENNReal.ofReal (b - a)`. -/
theorem eApproxOscOn_id_Ioo {a b : ℝ} (hab : a ≤ b) :
    eApproxOscOn (id : ℝ → ℝ) (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  have hac : approxContSet (id : ℝ → ℝ) (Set.Ioo a b) = Set.Ioo a b :=
    approxContSet_eq_of_isOpen_continuousOn isOpen_Ioo continuous_id.continuousOn
  refine le_antisymm (eApproxOscOn_le_iff.mpr fun x hx y hy ↦ ?_) ?_
  · rw [hac] at hx hy; rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
      ⟨by dsimp only [id]; linarith [hx.2, hy.1], by dsimp only [id]; linarith [hy.2, hx.1]⟩)
  · rcases hab.eq_or_lt with rfl | hlt
    · simp
    · refine le_of_forall_lt fun c hc ↦ ?_
      have hfin : c ≠ ⊤ := hc.ne_top
      have hcr : c.toReal < b - a :=
        (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hlt)).mp (by rwa [ENNReal.ofReal_toReal hfin])
      have hcnn : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      let ε : ℝ := (b - a - c.toReal) / 4
      have hε : ε = (b - a - c.toReal) / 4 := rfl
      have hx : a + ε ∈ approxContSet (id : ℝ → ℝ) (Set.Ioo a b) := by
        rw [hac]; exact ⟨by linarith, by linarith⟩
      have hy : b - ε ∈ approxContSet (id : ℝ → ℝ) (Set.Ioo a b) := by
        rw [hac]; exact ⟨by linarith, by linarith⟩
      have hlt_ed : c < edist (id (b - ε)) (id (a + ε)) := by
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hfin]
        dsimp only [id]
        exact (ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr (by linarith))).mpr
          (by rw [abs_of_nonneg (by linarith)]; linarith)
      exact hlt_ed.trans_le (le_iSup₂_of_le (b - ε) hy (le_iSup₂_of_le (a + ε) hx le_rfl))

/-- Positive `[Nontrivial]` witness: `eApproxOscOn id (Set.Ioo 0 1) = 1`. -/
theorem eApproxOscOn_id_Ioo_zero_one : eApproxOscOn (id : ℝ → ℝ) (Set.Ioo 0 1) = 1 := by
  simp [eApproxOscOn_id_Ioo zero_le_one]

end ApproxOscProperties

/-! ### Part 3: Compact sparse selection -/

section SparseSelection

private def IsSparseTuple (Z : Set ℝ) (x : ℝ) {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) : Prop :=
  StrictMono u ∧ (∀ k, u k ∈ Z) ∧ u ⟨0, hN⟩ = x ∧
    u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = sSup Z ∧
    (∀ k (hk : k + 2 < N), u ⟨k, by omega⟩ + 1 < u ⟨k + 2, hk⟩) ∧
    (∀ k (hk : k + 1 < N), u ⟨k + 1, hk⟩ < u ⟨k, by omega⟩ + 3 ∨
      Disjoint (Set.Ioo (u ⟨k, by omega⟩) (u ⟨k + 1, hk⟩)) Z)

private lemma isSparseTuple_cons {Z : Set ℝ} {x y : ℝ} {N : ℕ} {hN : 0 < N} {u : Fin N → ℝ}
    (hx : x ∈ Z) (hu : IsSparseTuple Z y hN u) (hxy : x < y)
    (hskip : ∀ h1 : 1 < N, x + 1 < u ⟨1, h1⟩)
    (hadj : y < x + 3 ∨ Disjoint (Set.Ioo x y) Z) :
    IsSparseTuple Z x (Nat.succ_pos N) (Fin.cons x u) := by
  obtain ⟨hu_mono, hu_Z, hu0, hu_last, hu_skip, hu_adj⟩ := hu
  refine ⟨?_, fun k ↦ Fin.cases hx hu_Z k, rfl, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact hxy.trans_le (hu0 ▸ hu_mono.monotone (show (⟨0, hN⟩ : Fin N) ≤ j' from Nat.zero_le _))
    · exact absurd hij (not_lt.mpr (Fin.zero_le _))
    · simp only [Fin.cons_succ]; exact hu_mono (Fin.succ_lt_succ_iff.mp hij)
  · rw [show (⟨N + 1 - 1, Nat.sub_lt (Nat.succ_pos N) zero_lt_one⟩ : Fin (N + 1)) =
      Fin.succ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ by ext; dsimp; omega, Fin.cons_succ, hu_last]
  · rintro (_ | k) hk
    · rw [show (⟨0, _⟩ : Fin (N + 1)) = 0 from rfl,
        show (⟨2, hk⟩ : Fin (N + 1)) = Fin.succ ⟨1, by omega⟩ from rfl,
        Fin.cons_zero, Fin.cons_succ]
      exact hskip (by omega)
    · rw [show (⟨k + 1, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨k, by omega⟩ from rfl,
        show (⟨k + 1 + 2, hk⟩ : Fin (N + 1)) = Fin.succ ⟨k + 2, by omega⟩ from rfl,
        Fin.cons_succ, Fin.cons_succ]
      exact hu_skip k (by omega)
  · rintro (_ | k) hk
    · rw [show (⟨0, _⟩ : Fin (N + 1)) = 0 from rfl,
        show (⟨0 + 1, hk⟩ : Fin (N + 1)) = Fin.succ ⟨0, hN⟩ from rfl,
        Fin.cons_zero, Fin.cons_succ, hu0]
      exact hadj
    · rw [show (⟨k + 1, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨k, by omega⟩ from rfl,
        show (⟨k + 1 + 1, hk⟩ : Fin (N + 1)) = Fin.succ ⟨k + 1, by omega⟩ from rfl,
        Fin.cons_succ, Fin.cons_succ]
      exact hu_adj k (by omega)

private lemma exists_sparse_from {Z : Set ℝ} (hZ : IsCompact Z) (hZ_ne : Z.Nonempty) :
    ∀ (n : ℕ) (x : ℝ), x ∈ Z → sSup Z - x ≤ (n : ℝ) →
      ∃ (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ), IsSparseTuple Z x hN u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hxn
    let b : ℝ := sSup Z
    have hb_mem : b ∈ Z := hZ.sSup_mem hZ_ne
    have hxb : x ≤ b := le_csSup hZ.isBounded.bddAbove hx
    rcases hxb.eq_or_lt with hxb_eq | hlt
    · exact ⟨1, zero_lt_one, fun _ ↦ x, fun i j hij ↦ by omega, fun _ ↦ hx, rfl, hxb_eq,
        fun _ hk ↦ by omega, fun _ hk ↦ by omega⟩
    · by_cases hclose : b ≤ x + 1
      · refine ⟨2, by omega, ![x, b], ?_, ?_, rfl, rfl, fun _ hk ↦ by omega, fun k hk ↦ ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        · intro k; fin_cases k <;> simpa using ‹_›
        · have hk0 : k = 0 := by omega
          subst hk0; left; simpa using (by linarith : b < x + 3)
      · push Not at hclose
        have hn_pos : 0 < n := by
          by_contra h0; push Not at h0
          have : n = 0 := Nat.eq_zero_of_le_zero h0
          subst this; simp only [Nat.cast_zero] at hxn; linarith
        by_cases hmid : (Z ∩ Set.Ioo (x + 1) (x + 3)).Nonempty
        · obtain ⟨y, hyZ, hy_gt, hy_lt⟩ := hmid
          have hyn : sSup Z - y ≤ ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith
          obtain ⟨N, hN, u, hu⟩ := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) y hyZ hyn
          refine ⟨N + 1, Nat.succ_pos N, Fin.cons x u,
            isSparseTuple_cons hx hu (by linarith) (fun h1 ↦ ?_) (Or.inl hy_lt)⟩
          have := hu.1 (show (⟨0, hN⟩ : Fin N) < ⟨1, h1⟩ by simp [Fin.lt_def])
          linarith [hu.2.2.1]
        · rw [Set.not_nonempty_iff_eq_empty] at hmid
          have hb_ge3 : x + 3 ≤ b := by_contra fun hb_lt ↦ by
            have : b ∈ Z ∩ Set.Ioo (x + 1) (x + 3) := ⟨hb_mem, hclose, not_le.mp hb_lt⟩
            rw [hmid] at this; exact this
          let Sl : Set ℝ := Z ∩ Set.Icc x (x + 1)
          have hSl_comp : IsCompact Sl := hZ.inter_right isClosed_Icc
          let M : ℝ := sSup Sl
          have hM_mem : M ∈ Sl := hSl_comp.sSup_mem ⟨x, hx, le_rfl, by linarith⟩
          have hM_ge : x ≤ M := hM_mem.2.1
          have hM_le : M ≤ x + 1 := hM_mem.2.2
          let Sr : Set ℝ := Z ∩ Set.Ici (x + 3)
          have hSr_comp : IsCompact Sr := hZ.inter_right isClosed_Ici
          let R : ℝ := sInf Sr
          have hR_mem : R ∈ Sr := hSr_comp.sInf_mem ⟨b, hb_mem, hb_ge3⟩
          have hR_ge : x + 3 ≤ R := hR_mem.2
          have hdisj : Disjoint (Set.Ioo M R) Z := Set.disjoint_left.mpr fun z hz hzZ ↦ by
            rcases le_or_gt z (x + 1) with hz1 | hz1
            · exact hz.1.not_ge (le_csSup hSl_comp.isBounded.bddAbove
                ⟨hzZ, hM_ge.trans hz.1.le, hz1⟩)
            · rcases lt_or_ge z (x + 3) with hz3 | hz3
              · have : z ∈ Z ∩ Set.Ioo (x + 1) (x + 3) := ⟨hzZ, hz1, hz3⟩
                rw [hmid] at this; exact this
              · exact hz.2.not_ge (csInf_le hSr_comp.isBounded.bddBelow ⟨hzZ, hz3⟩)
          have hRn : sSup Z - R ≤ ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith
          obtain ⟨N, hN, u, hu⟩ := ih (n - 1) (Nat.sub_lt hn_pos zero_lt_one) R hR_mem.1 hRn
          rcases hM_ge.eq_or_lt with hMx | hxM_lt
          · refine ⟨N + 1, Nat.succ_pos N, Fin.cons x u,
              isSparseTuple_cons hx hu (by linarith) (fun h1 ↦ ?_) (Or.inr (hMx ▸ hdisj))⟩
            have := hu.1 (show (⟨0, hN⟩ : Fin N) < ⟨1, h1⟩ by simp [Fin.lt_def])
            linarith [hu.2.2.1]
          · have hv : IsSparseTuple Z M (Nat.succ_pos N) (Fin.cons M u) :=
              isSparseTuple_cons hM_mem.1 hu (by linarith) (fun h1 ↦ by
                have := hu.1 (show (⟨0, hN⟩ : Fin N) < ⟨1, h1⟩ by simp [Fin.lt_def])
                linarith [hu.2.2.1]) (Or.inr hdisj)
            refine ⟨N + 2, by omega, Fin.cons x (Fin.cons M u),
              isSparseTuple_cons hx hv hxM_lt (fun _ ↦ ?_) (Or.inl (by linarith))⟩
            rw [show (⟨1, _⟩ : Fin (N + 1)) = Fin.succ ⟨0, hN⟩ from rfl, Fin.cons_succ, hu.2.2.1]
            linarith

/-- **Compact sparse selection**: for every nonempty compact set `Z ⊆ ℝ`, there exist `N > 0`
and a strictly increasing tuple `u : Fin N → ℝ` in `Z` with `u 0 = sInf Z`, `u (N - 1) = sSup Z`,
skip-one spacing `u k + 1 < u (k + 2)`, and for every adjacent pair either `u (k + 1) < u k + 3`
or `(u k, u (k + 1))` is disjoint from `Z`. -/
theorem IsCompact.exists_strictMono_sparse_selection {Z : Set ℝ}
    (hZ : IsCompact Z) (hZ_ne : Z.Nonempty) :
    ∃ (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ),
      StrictMono u ∧ (∀ k, u k ∈ Z) ∧ u ⟨0, hN⟩ = sInf Z ∧
      u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = sSup Z ∧
      (∀ k (hk : k + 2 < N), u ⟨k, by omega⟩ + 1 < u ⟨k + 2, hk⟩) ∧
      (∀ k (hk : k + 1 < N), u ⟨k + 1, hk⟩ < u ⟨k, by omega⟩ + 3 ∨
        Disjoint (Set.Ioo (u ⟨k, by omega⟩) (u ⟨k + 1, hk⟩)) Z) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (sSup Z - sInf Z)
  exact exists_sparse_from hZ hZ_ne n (sInf Z) (hZ.sInf_mem hZ_ne) hn

/-- Sharpness witness for `IsCompact.exists_strictMono_sparse_selection`: the empty set `∅ ⊆ ℝ`
is compact, yet admits no nonempty tuple `u : Fin N → ℝ` (`0 < N`) taking values in `∅`. -/
theorem not_exists_sparse_selection_empty :
    ¬ ∃ (N : ℕ), 0 < N ∧ ∃ (u : Fin N → ℝ), ∀ k : Fin N, u k ∈ (∅ : Set ℝ) := by
  rintro ⟨N, hN, u, hu⟩; exact hu ⟨0, hN⟩

end SparseSelection

/-! ### Part 4: Weak-derivative / AC Grönwall & log-polynomial decay -/

section GronwallDecay

private lemma ae_differentiableAt_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a b), DifferentiableAt ℝ f x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_differentiableAt] with x hx_d hx_mem
  rw [Set.uIcc_of_le hab] at hx_d; exact hx_d (Ioo_subset_Icc_self hx_mem)

/-- **Exponential Grönwall lower bound** for absolutely continuous functions on `[u₀, u₁]`
(`u₀ ≤ u₁`): if `b u₁ - b u₀ ≤ D * (u₁ - u₀)`, `0 < g u` on `(u₀, u₁)`, and
`-deriv b u * g u ≤ deriv g u` almost everywhere on `(u₀, u₁)`, then
`Real.exp (-D * (u₁ - u₀)) * g u₀ ≤ g u₁`. -/
theorem mul_exp_neg_mul_le_of_absolutelyContinuousOnInterval
    {D u₀ u₁ : ℝ} {b g : ℝ → ℝ} (hu : u₀ ≤ u₁)
    (hb : AbsolutelyContinuousOnInterval b u₀ u₁)
    (hg : AbsolutelyContinuousOnInterval g u₀ u₁)
    (hb_diff : b u₁ - b u₀ ≤ D * (u₁ - u₀))
    (hg_pos : ∀ u ∈ Set.Ioo u₀ u₁, 0 < g u)
    (hderiv : ∀ᵐ u ∂volume.restrict (Set.Ioo u₀ u₁), -deriv b u * g u ≤ deriv g u) :
    Real.exp (-D * (u₁ - u₀)) * g u₀ ≤ g u₁ := by
  rcases hu.eq_or_lt with rfl | hlt
  · simp
  have hg_cont : ContinuousOn g (Set.Icc u₀ u₁) := by
    simpa only [Set.uIcc_of_le hu] using hg.continuousOn
  have hb_cont : ContinuousOn b (Set.Icc u₀ u₁) := by
    simpa only [Set.uIcc_of_le hu] using hb.continuousOn
  have : (𝓝[Set.Ioo u₀ u₁] u₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo hlt.ne, hlt.le])
  have : (𝓝[Set.Ioo u₀ u₁] u₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo hlt.ne, hlt.le])
  have hg_u₀_nonneg : 0 ≤ g u₀ :=
    ge_of_tendsto ((hg_cont u₀ ⟨le_rfl, hlt.le⟩).mono Ioo_subset_Icc_self)
      (by filter_upwards [self_mem_nhdsWithin] with u hm using (hg_pos u hm).le)
  have hg_u₁_nonneg : 0 ≤ g u₁ :=
    ge_of_tendsto ((hg_cont u₁ ⟨hlt.le, le_rfl⟩).mono Ioo_subset_Icc_self)
      (by filter_upwards [self_mem_nhdsWithin] with u hm using (hg_pos u hm).le)
  rcases hg_u₀_nonneg.eq_or_lt with hg₀_zero | hg₀_pos
  · rw [← hg₀_zero, mul_zero]; exact hg_u₁_nonneg
  · have hv_bound : ∀ v ∈ Set.Ioo u₀ u₁, Real.exp (b u₀ - b v) * g u₀ ≤ g v := fun v hv ↦ by
      have hsub : Set.uIcc u₀ v ⊆ Set.uIcc u₀ u₁ := by
        rw [Set.uIcc_of_le hv.1.le, Set.uIcc_of_le hu]; exact Icc_subset_Icc_right hv.2.le
      have hne_g : ∀ u ∈ Set.uIcc u₀ v, g u ≠ 0 := fun u hu_mem ↦ by
        rw [Set.uIcc_of_le hv.1.le] at hu_mem
        rcases hu_mem.1.eq_or_lt with rfl | hu_gt
        · exact hg₀_pos.ne'
        · exact (hg_pos u ⟨hu_gt, hu_mem.2.trans_lt hv.2⟩).ne'
      have hsum_ac : AbsolutelyContinuousOnInterval (fun u ↦ Real.log (g u) + b u) u₀ v :=
        ((hg.mono hsub).log hne_g).add (hb.mono hsub)
      have hae_nonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Icc u₀ v)]
          fun u ↦ deriv (fun t ↦ Real.log (g t) + b t) u := by
        rw [Filter.EventuallyLE, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
        filter_upwards [ae_differentiableAt_Ioo hv.1.le (hg.mono hsub),
          ae_differentiableAt_Ioo hv.1.le (hb.mono hsub),
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hv.2.le) hderiv,
          ae_restrict_mem measurableSet_Ioo] with u hg_d hb_d hode hu_mem
        have hgu_pos : 0 < g u := hg_pos u ⟨hu_mem.1, hu_mem.2.trans hv.2⟩
        have hd_sum : HasDerivAt (fun t ↦ Real.log (g t) + b t)
            (deriv g u / g u + deriv b u) u :=
          (hg_d.hasDerivAt.log hgu_pos.ne').add hb_d.hasDerivAt
        rw [Pi.zero_apply, hd_sum.deriv]; linarith [(le_div_iff₀ hgu_pos).mpr hode]
      have hint := intervalIntegral.integral_nonneg_of_ae_restrict hv.1.le hae_nonneg
      rw [hsum_ac.integral_deriv_eq_sub] at hint
      exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hg₀_pos) (hg_pos v hv)).mp <| by
        rw [Real.log_mul (Real.exp_pos _).ne' hg₀_pos.ne', Real.log_exp]; linarith
    have htend : Tendsto (fun v ↦ Real.exp (b u₀ - b v) * g u₀)
        (𝓝[Set.Ioo u₀ u₁] u₁) (𝓝 (Real.exp (b u₀ - b u₁) * g u₀)) :=
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub
        ((hb_cont u₁ ⟨hlt.le, le_rfl⟩).mono Ioo_subset_Icc_self))).mul_const _
    have hlim : Real.exp (b u₀ - b u₁) * g u₀ ≤ g u₁ :=
      le_of_tendsto_of_tendsto htend ((hg_cont u₁ ⟨hlt.le, le_rfl⟩).mono Ioo_subset_Icc_self)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hv_bound))
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hg₀_pos.le).trans hlim

/-- **Weak-derivative variant of the exponential Grönwall lower bound**: for continuous
representatives `b, g` on `[u₀, u₁]` with integrable weak derivatives `b', g'` on `(u₀, u₁)`. -/
theorem mul_exp_neg_mul_le_of_hasWeakLineDerivOn
    {D u₀ u₁ : ℝ} {b b' g g' : ℝ → ℝ} (hu : u₀ ≤ u₁)
    (hb : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo u₀ u₁, isOpen_Ioo⟩ b b' 1)
    (hb' : IntegrableOn b' (Set.Ioo u₀ u₁) volume) (hb_cont : ContinuousOn b (Set.Icc u₀ u₁))
    (hg : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo u₀ u₁, isOpen_Ioo⟩ g g' 1)
    (hg' : IntegrableOn g' (Set.Ioo u₀ u₁) volume) (hg_cont : ContinuousOn g (Set.Icc u₀ u₁))
    (hb_diff : b u₁ - b u₀ ≤ D * (u₁ - u₀)) (hg_pos : ∀ u ∈ Set.Ioo u₀ u₁, 0 < g u)
    (hderiv : ∀ᵐ u ∂volume.restrict (Set.Ioo u₀ u₁), -b' u * g u ≤ g' u) :
    Real.exp (-D * (u₁ - u₀)) * g u₀ ≤ g u₁ := by
  refine mul_exp_neg_mul_le_of_absolutelyContinuousOnInterval hu
    (hb.absolutelyContinuousOnInterval hb' hb_cont EventuallyEq.rfl hu)
    (hg.absolutelyContinuousOnInterval hg' hg_cont EventuallyEq.rfl hu) hb_diff hg_pos ?_
  filter_upwards [ae_restrict_of_ae (hb.ae_hasDerivAt (hb_cont.mono Ioo_subset_Icc_self)
      EventuallyEq.rfl hu),
    ae_restrict_of_ae (hg.ae_hasDerivAt (hg_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hu),
    hderiv, ae_restrict_mem measurableSet_Ioo] with u hbu hgu hode hu_mem
  have hmem : u ∈ Set.uIoc u₀ u₁ := by rw [Set.uIoc_of_le hu]; exact ⟨hu_mem.1, hu_mem.2.le⟩
  rw [(hbu hmem).deriv, (hgu hmem).deriv]; exact hode

private lemma max_one_mul_log_sub_le {K D x₀ x₁ : ℝ} {h : ℝ → ℝ}
    (hK : 0 < K) (hD : 0 < D) (hx₀ : 0 < x₀) (hlt : x₀ < x₁)
    (hh₀ : 0 ≤ h x₀) (hh₁ : 0 ≤ h x₁) (hh_diff : h x₁ - h x₀ ≤ D * (x₁ - x₀)) :
    max 1 K * Real.log (K * x₁ + h x₁) - max 1 K * Real.log (K * x₀ + h x₀) ≤
      max (1 + D / K) (K + D) * (Real.log x₁ - Real.log x₀) := by
  have hx₁ : 0 < x₁ := hx₀.trans hlt
  have hq₀ : 0 < K * x₀ + h x₀ := by linarith [mul_pos hK hx₀]
  have hq₁ : 0 < K * x₁ + h x₁ := by linarith [mul_pos hK hx₁]
  have hM_pos : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
  have hα_eq : max 1 K * (1 + D / K) = max (1 + D / K) (K + D) := by
    have heq : K * (1 + D / K) = K + D := by field_simp [hK.ne']
    rcases le_total 1 K with h1K | hK1
    · rw [max_eq_right h1K, max_eq_right
        ((le_mul_of_one_le_left (by positivity) h1K).trans_eq heq), heq]
    · rw [max_eq_left hK1, max_eq_left
        (heq ▸ (mul_le_mul_of_nonneg_right hK1 (by positivity)).trans_eq (one_mul _)), one_mul]
  have hquot : (K * x₁ + h x₁) / (K * x₀ + h x₀) ≤ (x₁ / x₀) * (1 + (D / K) * (1 - x₀ / x₁)) := by
    calc (K * x₁ + h x₁) / (K * x₀ + h x₀)
        ≤ ((K * x₀ + h x₀) + (K + D) * (x₁ - x₀)) / (K * x₀ + h x₀) :=
          div_le_div_of_nonneg_right (by linarith) hq₀.le
      _ = 1 + (K + D) * (x₁ - x₀) / (K * x₀ + h x₀) := by field_simp [hq₀.ne']
      _ ≤ 1 + (K + D) * (x₁ - x₀) / (K * x₀) := by
          linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ (K + D) * (x₁ - x₀))
            (mul_pos hK hx₀) (by linarith : K * x₀ ≤ K * x₀ + h x₀)]
      _ = (x₁ / x₀) * (1 + (D / K) * (1 - x₀ / x₁)) := by
          field_simp [hK.ne', hx₀.ne', hx₁.ne']; ring
  have hinner_pos : 0 < 1 + (D / K) * (1 - x₀ / x₁) := by
    linarith [mul_pos (div_pos hD hK) (sub_pos.mpr ((div_lt_one hx₁).mpr hlt))]
  have hone_sub_le : 1 - x₀ / x₁ ≤ Real.log x₁ - Real.log x₀ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx₀ hx₁)
    rw [Real.log_div hx₀.ne' hx₁.ne'] at h1; linarith
  have hDK_mul := mul_le_mul_of_nonneg_left hone_sub_le (div_nonneg hD.le hK.le)
  have hlog_step : Real.log (K * x₁ + h x₁) - Real.log (K * x₀ + h x₀) ≤
      (1 + D / K) * (Real.log x₁ - Real.log x₀) := by
    calc Real.log (K * x₁ + h x₁) - Real.log (K * x₀ + h x₀)
        = Real.log ((K * x₁ + h x₁) / (K * x₀ + h x₀)) := (Real.log_div hq₁.ne' hq₀.ne').symm
      _ ≤ Real.log ((x₁ / x₀) * (1 + (D / K) * (1 - x₀ / x₁))) :=
          Real.log_le_log (div_pos hq₁ hq₀) hquot
      _ = Real.log x₁ - Real.log x₀ + Real.log (1 + (D / K) * (1 - x₀ / x₁)) := by
          rw [Real.log_mul (div_pos hx₁ hx₀).ne' hinner_pos.ne', Real.log_div hx₁.ne' hx₀.ne']
      _ ≤ (1 + D / K) * (Real.log x₁ - Real.log x₀) := by
          linarith [Real.log_le_sub_one_of_pos hinner_pos]
  rw [← mul_sub, ← hα_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlog_step hM_pos.le

/-- **Log-polynomial decay bound** for nonnegative absolutely continuous functions `m, h` on
`[x₀, x₁]` (`0 < x₀ ≤ x₁`): if `h` is monotone on `[x₀, x₁]`, `h x₁ - h x₀ ≤ D * (x₁ - x₀)`,
and `-(K + deriv h x) / (x + h x) * m x ≤ deriv m x` almost everywhere on `(x₀, x₁)`, then
`(x₀ / x₁) ^ max (1 + D / K) (K + D) * m x₀ ≤ m x₁`. -/
theorem rpow_div_max_mul_le_of_absolutelyContinuousOnInterval
    {K D x₀ x₁ : ℝ} {m h : ℝ → ℝ}
    (hK : 0 < K) (hD : 0 < D) (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁)
    (hm : AbsolutelyContinuousOnInterval m x₀ x₁)
    (hh : AbsolutelyContinuousOnInterval h x₀ x₁)
    (hm_nonneg : ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ m x) (hh_nonneg : ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ h x)
    (hh_mono : MonotoneOn h (Set.Icc x₀ x₁)) (hh_diff : h x₁ - h x₀ ≤ D * (x₁ - x₀))
    (hderiv : ∀ᵐ x ∂volume.restrict (Set.Ioo x₀ x₁),
      -(K + deriv h x) / (x + h x) * m x ≤ deriv m x) :
    (x₀ / x₁) ^ max (1 + D / K) (K + D) * m x₀ ≤ m x₁ := by
  have hx₁ : 0 < x₁ := hx₀.trans_le hx
  rcases hx.eq_or_lt with rfl | hlt
  · rw [div_self hx₀.ne', Real.one_rpow, one_mul]
  let M : ℝ := max 1 K
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
  let q : ℝ → ℝ := fun x ↦ K * x + h x
  let b : ℝ → ℝ := fun x ↦ M * Real.log (q x)
  have hq_ac : AbsolutelyContinuousOnInterval q x₀ x₁ :=
    (((contDiff_const.mul contDiff_id).contDiffOn).absolutelyContinuousOnInterval).add hh
  have hq_ne : ∀ x ∈ Set.uIcc x₀ x₁, q x ≠ 0 := fun x hx_mem ↦ by
    rw [Set.uIcc_of_le hlt.le] at hx_mem
    exact (by linarith [mul_pos hK (hx₀.trans_le hx_mem.1), hh_nonneg x hx_mem] :
      0 < K * x + h x).ne'
  have hb_ac : AbsolutelyContinuousOnInterval b x₀ x₁ := (hq_ac.log hq_ne).const_mul M
  let D' : ℝ := (b x₁ - b x₀) / (x₁ - x₀)
  have hb_diff_eq : b x₁ - b x₀ ≤ D' * (x₁ - x₀) := by
    dsimp only [D']; rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
  have hfor_eps : ∀ ε > 0, Real.exp (b x₀ - b x₁) * (m x₀ + ε) ≤ m x₁ + ε := fun ε hε ↦ by
    let gε : ℝ → ℝ := fun x ↦ m x + ε
    have hgε_ac : AbsolutelyContinuousOnInterval gε x₀ x₁ :=
      hm.add contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    have hae_deriv_gε : ∀ᵐ x ∂volume.restrict (Set.Ioo x₀ x₁), -deriv b x * gε x ≤ deriv gε x := by
      filter_upwards [ae_differentiableAt_Ioo hlt.le hh, hderiv,
        ae_restrict_mem measurableSet_Ioo] with x hh_d hode hx_mem
      have hx_Icc : x ∈ Set.Icc x₀ x₁ := Ioo_subset_Icc_self hx_mem
      have hx_pos : 0 < x := hx₀.trans hx_mem.1
      have hhx_nn : 0 ≤ h x := hh_nonneg x hx_Icc
      have hmx_nn : 0 ≤ m x := hm_nonneg x hx_Icc
      have hh'_nn : 0 ≤ deriv h x := by
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx_mem.1 hx_mem.2)]
        exact hh_mono.derivWithin_nonneg
      have hqx_pos : 0 < K * x + h x := by positivity
      have hd_q : HasDerivAt q (K + deriv h x) x :=
        ((hasDerivAt_id x).const_mul K).congr_deriv (mul_one K) |>.add hh_d.hasDerivAt
      rw [((hd_q.log hqx_pos.ne').const_mul M).deriv,
        show deriv gε x = deriv m x from deriv_add_const ε]
      have hden_le : K * x + h x ≤ M * (x + h x) := by nlinarith [le_max_left 1 K, le_max_right 1 K]
      have hfrac_le : (K + deriv h x) / (x + h x) ≤ M * ((K + deriv h x) / (K * x + h x)) := by
        rw [show M * ((K + deriv h x) / (K * x + h x)) =
          (K + deriv h x) / ((K * x + h x) / M) by field_simp [hM_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (div_pos hqx_pos hM_pos)
          ((div_le_iff₀ hM_pos).mpr (by linarith))
      have hb'_nn : 0 ≤ M * ((K + deriv h x) / (K * x + h x)) := by positivity
      rw [neg_div] at hode; dsimp only [gε]; nlinarith
    have hres := mul_exp_neg_mul_le_of_absolutelyContinuousOnInterval hlt.le hb_ac hgε_ac
      hb_diff_eq (fun x hx_mem ↦ by linarith [hm_nonneg x (Ioo_subset_Icc_self hx_mem)])
      hae_deriv_gε
    rwa [show -D' * (x₁ - x₀) = b x₀ - b x₁ by
      dsimp only [D']; field_simp [(sub_pos.mpr hlt).ne']; ring] at hres
  let α : ℝ := max (1 + D / K) (K + D)
  have hb_log : b x₁ - b x₀ ≤ α * (Real.log x₁ - Real.log x₀) :=
    max_one_mul_log_sub_le hK hD hx₀ hlt (hh_nonneg x₀ ⟨le_rfl, hlt.le⟩)
      (hh_nonneg x₁ ⟨hlt.le, le_rfl⟩) hh_diff
  have hexp_rpow : Real.exp (-α * (Real.log x₁ - Real.log x₀)) = (x₀ / x₁) ^ α := by
    rw [Real.rpow_def_of_pos (div_pos hx₀ hx₁), Real.log_div hx₀.ne' hx₁.ne']; congr 1; ring
  have hbound_eps : ∀ ε > 0, (x₀ / x₁) ^ α * (m x₀ + ε) ≤ m x₁ + ε := fun ε hε ↦ by
    rw [← hexp_rpow]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (by linarith [hm_nonneg x₀ ⟨le_rfl, hlt.le⟩])).trans (hfor_eps ε hε)
  by_contra hlt_m; push Not at hlt_m
  let δ := (x₀ / x₁) ^ α * m x₀ - m x₁
  have hδ : 0 < δ := sub_pos.mpr hlt_m
  have htest := hbound_eps (δ / 2) (half_pos hδ)
  linarith [mul_nonneg (Real.rpow_nonneg (div_nonneg hx₀.le hx₁.le) α) (half_pos hδ).le]

/-- **Weak-derivative variant of the log-polynomial decay bound**: for continuous nonnegative
representatives `m, h` on `[x₀, x₁]` with integrable weak derivatives `m', h'` on `(x₀, x₁)`. -/
theorem rpow_div_max_mul_le_of_hasWeakLineDerivOn
    {K D x₀ x₁ : ℝ} {m m' h h' : ℝ → ℝ}
    (hK : 0 < K) (hD : 0 < D) (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁)
    (hm : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩ m m' 1)
    (hm' : IntegrableOn m' (Set.Ioo x₀ x₁) volume) (hm_cont : ContinuousOn m (Set.Icc x₀ x₁))
    (hh : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩ h h' 1)
    (hh' : IntegrableOn h' (Set.Ioo x₀ x₁) volume) (hh_cont : ContinuousOn h (Set.Icc x₀ x₁))
    (hm_nonneg : ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ m x) (hh_nonneg : ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ h x)
    (hh_mono : MonotoneOn h (Set.Icc x₀ x₁)) (hh_diff : h x₁ - h x₀ ≤ D * (x₁ - x₀))
    (hderiv : ∀ᵐ x ∂volume.restrict (Set.Ioo x₀ x₁), -(K + h' x) / (x + h x) * m x ≤ m' x) :
    (x₀ / x₁) ^ max (1 + D / K) (K + D) * m x₀ ≤ m x₁ := by
  refine rpow_div_max_mul_le_of_absolutelyContinuousOnInterval hK hD hx₀ hx
    (hm.absolutelyContinuousOnInterval hm' hm_cont EventuallyEq.rfl hx)
    (hh.absolutelyContinuousOnInterval hh' hh_cont EventuallyEq.rfl hx)
    hm_nonneg hh_nonneg hh_mono hh_diff ?_
  filter_upwards [ae_restrict_of_ae (hm.ae_hasDerivAt (hm_cont.mono Ioo_subset_Icc_self)
      EventuallyEq.rfl hx),
    ae_restrict_of_ae (hh.ae_hasDerivAt (hh_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hx),
    hderiv, ae_restrict_mem measurableSet_Ioo] with x hmx hhx hode hx_mem
  have hmem : x ∈ Set.uIoc x₀ x₁ := by rw [Set.uIoc_of_le hx]; exact ⟨hx_mem.1, hx_mem.2.le⟩
  rw [(hmx hmem).deriv, (hhx hmem).deriv]; exact hode

end GronwallDecay

end
