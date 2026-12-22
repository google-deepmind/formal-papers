module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearMuckenhoupt.SparseForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# F. Riesz's Rising Sun Lemma on `ℝ`

This module formalizes F. Riesz's 1932 Rising Sun Lemma on `ℝ` in both its continuous primitive form
and its $L^1$ stopping-interval forms on bounded intervals (`MeasureTheory.IsBoundedInterval`):

1. **Continuous rising-sun shadow set and equal-endpoint component decomposition**: for
   $G : \mathbb{R} \to \mathbb{R}$ continuous on $[u_0, v_0]$, we define the classical open shadow
   set `MeasureTheory.rieszShadowSet` on $(u_0, v_0)$, prove right-monotonicity outside the shadow
   (`MeasureTheory.le_of_notMem_rieszShadowSet`), characterize every connected component
   (`MeasureTheory.rieszShadowSet_connectedComponentIn`), and under $G(v_0) \le G(u_0)$ cut at the
   last-return point `MeasureTheory.rieszLastReturn` to obtain the exact equal-endpoint component
   decomposition of `MeasureTheory.rieszSplitShadowSet`
   (`MeasureTheory.rieszSplitShadowSet_decomposition`,
   `MeasureTheory.exists_risingSun_open_intervals_of_continuousOn`).
2. **$L^1$ Riesz Rising Sun Lemma, stopping-length bound, and unconditional corollary**: applying
   the continuous decompositions to $\Phi(x) = \int_{u_0}^x (g(t) - a)\,dt$ together with the
   almost-everywhere Lebesgue differentiation theorem yields the exact-average stopping-interval
   decompositions (`MeasureTheory.exists_risingSun_subintervals`,
   `MeasureTheory.exists_risingSun_indexed`), the Chebyshev stopping-length bound
   (`MeasureTheory.summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage`), the general
   measurable-partition converse (`MeasureTheory.setAverage_le_of_disjoint_setIntegral_le`), and the
   unconditional super-threshold decomposition (`MeasureTheory.exists_risingSun_unconditional`).
3. **Concrete benchmark and hypothesis sharpness**: we exhibit a nontrivial step-function witness on
   $(0, 1)$ (`MeasureTheory.exists_nonempty_risingSun_subintervals_Ioo_zero_one`) and deduce
   sharpness of the mean threshold $\fint_I g \le a$
   (`MeasureTheory.not_exists_risingSun_of_lt_setAverage`).

## Main declarations

* `MeasureTheory.rieszShadowSet`, `MeasureTheory.le_of_notMem_rieszShadowSet`,
  `MeasureTheory.isOpen_rieszShadowSet`, `MeasureTheory.rieszShadowSet_connectedComponentIn`:
  classical rising-sun shadow set on $(u_0, v_0)$, openness, complement monotonicity, and connected
  component structure.
* `MeasureTheory.rieszLastReturn`, `MeasureTheory.rieszSplitShadowSet`,
  `MeasureTheory.rieszSplitShadowSet_decomposition`,
  `MeasureTheory.exists_risingSun_open_intervals_of_continuousOn`: last-return point, split shadow
  open set, and exact equal-endpoint component decomposition under $G(v_0) \le G(u_0)$.
* `MeasureTheory.exists_risingSun_subintervals`, `MeasureTheory.exists_risingSun_indexed`,
  `MeasureTheory.summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage`,
  `MeasureTheory.setAverage_le_of_disjoint_setIntegral_le`,
  `MeasureTheory.exists_risingSun_unconditional`: F. Riesz's $L^1$ Rising Sun Lemma, stopping-length
  bound, measurable-partition converse, and unconditional super-threshold decomposition.
* `MeasureTheory.exists_nonempty_risingSun_subintervals_Ioo_zero_one`,
  `MeasureTheory.not_exists_risingSun_of_lt_setAverage`: concrete nontrivial witness on $(0, 1)$ and
  impossibility of exact-average decompositions when $\fint_I g > a$.

## References

* Chao Zhang, *Sharp constants in the one-sided John-Nirenberg inequality for functions of
  bounded lower oscillation*, arXiv:2608.10892 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Continuous Rising-Sun Shadow Set and Equal-Endpoint Decomposition -/

section ContinuousShadow

/-- The rising-sun shadow set of `G : ℝ → ℝ` on `(u₀, v₀)`, consisting of all `x ∈ (u₀, v₀)` for
which `G x < G y` at some point `y ∈ (x, v₀]` to the right. -/
def rieszShadowSet (G : ℝ → ℝ) (u₀ v₀ : ℝ) : Set ℝ :=
  {x ∈ Ioo u₀ v₀ | ∃ y ∈ Ioc x v₀, G x < G y}

/-- Definitional unfolding of `MeasureTheory.rieszShadowSet`. -/
theorem rieszShadowSet_def (G : ℝ → ℝ) (u₀ v₀ : ℝ) :
    rieszShadowSet G u₀ v₀ = {x ∈ Ioo u₀ v₀ | ∃ y ∈ Ioc x v₀, G x < G y} := rfl

/-- Membership characterization for `MeasureTheory.rieszShadowSet`. -/
@[simp, grind =]
theorem mem_rieszShadowSet_iff {G : ℝ → ℝ} {u₀ v₀ x : ℝ} :
    x ∈ rieszShadowSet G u₀ v₀ ↔ x ∈ Ioo u₀ v₀ ∧ ∃ y ∈ Ioc x v₀, G x < G y := Iff.rfl

/-- The rising-sun shadow set of a constant function is empty. -/
@[simp]
theorem rieszShadowSet_const (c u₀ v₀ : ℝ) :
    rieszShadowSet (fun _ ↦ c) u₀ v₀ = ∅ := by
  ext x
  simp

/-- The rising-sun shadow set of the identity map on `(u₀, v₀)` is all of `(u₀, v₀)`. -/
@[simp]
theorem rieszShadowSet_id (u₀ v₀ : ℝ) :
    rieszShadowSet id u₀ v₀ = Ioo u₀ v₀ := by
  ext x
  simp only [mem_rieszShadowSet_iff, id_eq, and_iff_left_iff_imp]
  intro hx
  exact ⟨v₀, ⟨hx.2, le_rfl⟩, hx.2⟩

/-- If `G` is antitone on `[u₀, v₀]`, then its rising-sun shadow set on `(u₀, v₀)` is empty. -/
theorem rieszShadowSet_eq_empty_of_antitoneOn {G : ℝ → ℝ} {u₀ v₀ : ℝ}
    (hG : AntitoneOn G (Icc u₀ v₀)) :
    rieszShadowSet G u₀ v₀ = ∅ := by
  ext x
  simp only [mem_rieszShadowSet_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
  rintro hx y hy hlt
  have hle : G y ≤ G x :=
    hG ⟨hx.1.le, hx.2.le⟩ ⟨(hx.1.trans hy.1).le, hy.2⟩ hy.1.le
  linarith

/-- Outside `rieszShadowSet G u₀ v₀`, every point `x ∈ (u₀, v₀)` dominates `G` on `[x, v₀]`. -/
theorem le_of_notMem_rieszShadowSet {G : ℝ → ℝ} {u₀ v₀ x y : ℝ}
    (hx : x ∈ Ioo u₀ v₀) (hnot : x ∉ rieszShadowSet G u₀ v₀) (hy : y ∈ Icc x v₀) :
    G y ≤ G x := by
  rcases eq_or_lt_of_le hy.1 with rfl | hxy
  · exact le_rfl
  · by_contra hlt
    exact hnot (mem_rieszShadowSet_iff.mpr ⟨hx, y, ⟨hxy, hy.2⟩, lt_of_not_ge hlt⟩)

/-- If `G : ℝ → ℝ` is continuous on `[u₀, v₀]`, then `rieszShadowSet G u₀ v₀` is open. -/
theorem isOpen_rieszShadowSet {G : ℝ → ℝ} {u₀ v₀ : ℝ}
    (hG : ContinuousOn G (Icc u₀ v₀)) :
    IsOpen (rieszShadowSet G u₀ v₀) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨hxI, y, hy, hlt⟩ := mem_rieszShadowSet_iff.mp hx
  have hcont : ContinuousAt G x :=
    (hG x (Ioo_subset_Icc_self hxI)).continuousAt (Icc_mem_nhds hxI.1 hxI.2)
  have hnhds_lt : {z : ℝ | G z < G y} ∈ 𝓝 x := hcont.preimage_mem_nhds (Iio_mem_nhds hlt)
  filter_upwards [Ioo_mem_nhds hxI.1 hy.1, hnhds_lt] with z hzI hGz
  exact mem_rieszShadowSet_iff.mpr
    ⟨⟨hzI.1, hzI.2.trans_le hy.2⟩, y, ⟨hzI.2, hy.2⟩, hGz⟩

private lemma eq_Ioo_sInf_sSup_of_isOpen_isConnected {C : Set ℝ} {c v₀ : ℝ}
    (hC_sub : C ⊆ Ioo c v₀) (hC_ne : C.Nonempty) (hC_open : IsOpen C) (hC_conn : IsConnected C) :
    c ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ v₀ ∧ C = Ioo (sInf C) (sSup C) := by
  have hbdd_lo : BddBelow C := ⟨c, fun z hz ↦ (hC_sub hz).1.le⟩
  have hbdd_hi : BddAbove C := ⟨v₀, fun z hz ↦ (hC_sub hz).2.le⟩
  have hα_notMem : sInf C ∉ C := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open (sInf C) hmem
    have hlt_mem : sInf C - ε / 2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show sInf C - ε / 2 - sInf C = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith)
    linarith [csInf_le hbdd_lo hlt_mem]
  have hβ_notMem : sSup C ∉ C := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open (sSup C) hmem
    have hgt_mem : sSup C + ε / 2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show sSup C + ε / 2 - sSup C = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith)
    linarith [le_csSup hbdd_hi hgt_mem]
  have ⟨x₀, hx₀⟩ := hC_ne
  have hαx₀ : sInf C < x₀ := lt_of_le_of_ne (csInf_le hbdd_lo hx₀) fun h ↦ hα_notMem (h ▸ hx₀)
  have hx₀β : x₀ < sSup C := lt_of_le_of_ne (le_csSup hbdd_hi hx₀) fun h ↦ hβ_notMem (h ▸ hx₀)
  refine ⟨le_csInf hC_ne fun z hz ↦ (hC_sub hz).1.le, hαx₀.trans hx₀β,
    csSup_le hC_ne fun z hz ↦ (hC_sub hz).2.le, Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · exact ⟨lt_of_le_of_ne (csInf_le hbdd_lo hz) fun h ↦ hα_notMem (h ▸ hz),
      lt_of_le_of_ne (le_csSup hbdd_hi hz) fun h ↦ hβ_notMem (h ▸ hz)⟩
  · obtain ⟨a, haC, haz⟩ := (csInf_lt_iff hbdd_lo hC_ne).mp hz.1
    obtain ⟨b, hbC, hzb⟩ := (lt_csSup_iff hbdd_hi hC_ne).mp hz.2
    exact hC_conn.isPreconnected.ordConnected.out haC hbC ⟨haz.le, hzb.le⟩

private lemma endpoints_notMem_of_connectedComponentIn_isOpen {U : Set ℝ} {x α β : ℝ}
    (hU_open : IsOpen U) (hαβ : α < β)
    (hcomp : connectedComponentIn U x = Ioo α β) :
    α ∉ U ∧ β ∉ U := by
  constructor
  · intro hαU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open α hαU
    let z : ℝ := min ((α + β) / 2) (α + ε / 2)
    have hαz : α < z := lt_min (by linarith) (by linarith)
    have hzβ : z < β := (min_le_left _ _).trans_lt (by linarith)
    have hz_comp : z ∈ connectedComponentIn U x := hcomp ▸ ⟨hαz, hzβ⟩
    have hIcc_sub : Icc α z ⊆ U := fun w hw ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]
      have hwz : w ≤ α + ε / 2 := hw.2.trans (min_le_right _ _)
      linarith)
    have hz_comp_α : z ∈ connectedComponentIn U α :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, hαz.le⟩ hIcc_sub ⟨hαz.le, le_rfl⟩
    have hα_in : α ∈ Ioo α β := by
      rw [← hcomp, connectedComponentIn_eq hz_comp, ← connectedComponentIn_eq hz_comp_α]
      exact mem_connectedComponentIn hαU
    exact hα_in.1.false
  · intro hβU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open β hβU
    let z : ℝ := max ((α + β) / 2) (β - ε / 2)
    have hαz : α < z := (by linarith : α < (α + β) / 2).trans_le (le_max_left _ _)
    have hzβ : z < β := max_lt (by linarith) (by linarith)
    have hz_comp : z ∈ connectedComponentIn U x := hcomp ▸ ⟨hαz, hzβ⟩
    have hIcc_sub : Icc z β ⊆ U := fun w hw ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hw.2)]
      have hzw : β - ε / 2 ≤ w := (le_max_right _ _).trans hw.1
      linarith)
    have hz_comp_β : z ∈ connectedComponentIn U β :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨hzβ.le, le_rfl⟩ hIcc_sub ⟨le_rfl, hzβ.le⟩
    have hβ_in : β ∈ Ioo α β := by
      rw [← hcomp, connectedComponentIn_eq hz_comp, ← connectedComponentIn_eq hz_comp_β]
      exact mem_connectedComponentIn hβU
    exact hβ_in.2.false

private lemma connectedComponents_countable_pairwiseDisjoint {U : Set ℝ} (hU : IsOpen U) :
    let S : Set (Set ℝ) := (fun x ↦ connectedComponentIn U x) '' U
    S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = U := by
  let S : Set (Set ℝ) := (fun x ↦ connectedComponentIn U x) '' U
  have hdisj : S.PairwiseDisjoint id := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    dsimp only [id] at hz₁ hz₂ ⊢
    rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq hz₂]
  have hcount : S.Countable := by
    refine hdisj.countable_of_isOpen (fun C hC ↦ ?_) (fun C hC ↦ ?_)
    · obtain ⟨x, _, rfl⟩ := hC
      exact hU.connectedComponentIn
    · obtain ⟨x, hx, rfl⟩ := hC
      exact ⟨x, mem_connectedComponentIn hx⟩
  have hsUnion : ⋃₀ S = U := by
    ext z
    simp only [mem_sUnion, S, mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, _, hz⟩ ↦ connectedComponentIn_subset U x hz,
      fun hz ↦ ⟨z, hz, mem_connectedComponentIn hz⟩⟩
  exact ⟨hcount, hdisj, hsUnion⟩

private lemma connectedComponentIn_union_of_mem_left {u v : Set ℝ} {x : ℝ}
    (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v) (hx : x ∈ u) :
    connectedComponentIn (u ∪ v) x = connectedComponentIn u x := by
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_union_left v hx)) ?_)
    (connectedComponentIn_mono x subset_union_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
    (connectedComponentIn_subset (u ∪ v) x)
    ⟨x, mem_connectedComponentIn (mem_union_left v hx), hx⟩

/-- Structure of a connected component `J = connectedComponentIn (rieszShadowSet G u₀ v₀) x₀` for
`G` continuous on `[u₀, v₀]`: `J` is a nondegenerate open interval `(c, d) ⊆ (u₀, v₀)` whose
endpoints lie outside the shadow set, satisfies `G x ≤ G d` on `[c, d]`, and achieves endpoint
balance `G c = G d` whenever `u₀ < c` (or when `c = u₀` and `G ≤ G u₀` on `[u₀, v₀]`). -/
theorem rieszShadowSet_connectedComponentIn {G : ℝ → ℝ} {u₀ v₀ x₀ : ℝ}
    (hG : ContinuousOn G (Icc u₀ v₀)) (hx₀ : x₀ ∈ rieszShadowSet G u₀ v₀) :
    let J := connectedComponentIn (rieszShadowSet G u₀ v₀) x₀
    u₀ ≤ sInf J ∧ sInf J < sSup J ∧ sSup J ≤ v₀ ∧
      J = Ioo (sInf J) (sSup J) ∧
      sInf J ∉ rieszShadowSet G u₀ v₀ ∧
      sSup J ∉ rieszShadowSet G u₀ v₀ ∧
      (∀ x ∈ Icc (sInf J) (sSup J), G x ≤ G (sSup J)) ∧
      (u₀ < sInf J → G (sInf J) = G (sSup J)) ∧
      ((sInf J = u₀ ∧ ∀ y ∈ Icc u₀ v₀, G y ≤ G u₀) → G u₀ = G (sSup J)) := by
  let E := rieszShadowSet G u₀ v₀
  let J := connectedComponentIn E x₀
  let c := sInf J
  let d := sSup J
  have hE_open : IsOpen E := isOpen_rieszShadowSet hG
  have hJ_sub_E : J ⊆ E := connectedComponentIn_subset E x₀
  have hJ_sub_Ioo : J ⊆ Ioo u₀ v₀ := fun z hz ↦ (mem_rieszShadowSet_iff.mp (hJ_sub_E hz)).1
  obtain ⟨hu₀c, hcd, hdv₀, hJ_eq⟩ := eq_Ioo_sInf_sSup_of_isOpen_isConnected hJ_sub_Ioo
    ⟨x₀, mem_connectedComponentIn hx₀⟩ hE_open.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx₀)
  obtain ⟨hc_notMem, hd_notMem⟩ := endpoints_notMem_of_connectedComponentIn_isOpen hE_open hcd hJ_eq
  have hle_on_Ioo : ∀ z ∈ Ioo c d, G z ≤ G d := by
    intro z hz
    have hIcc_sub : Icc z d ⊆ Icc u₀ v₀ := Icc_subset_Icc (hu₀c.trans hz.1.le) hdv₀
    obtain ⟨m, hmIcc, hm_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.2.le) (hG.mono hIcc_sub)
    rcases eq_or_lt_of_le hmIcc.2 with rfl | hmd
    · exact hm_max ⟨le_rfl, hz.2.le⟩
    · have hmE : m ∈ E := hJ_sub_E (hJ_eq ▸ ⟨hz.1.trans_le hmIcc.1, hmd⟩)
      obtain ⟨_, y, hy, hGmy⟩ := mem_rieszShadowSet_iff.mp hmE
      have hdy : d < y := by
        by_contra hnot
        have hy_le : G y ≤ G m := hm_max ⟨hmIcc.1.trans hy.1.le, le_of_not_gt hnot⟩
        linarith
      have hGdm : G d ≤ G m := hm_max ⟨hz.2.le, le_rfl⟩
      have hdE : d ∈ E := mem_rieszShadowSet_iff.mpr
        ⟨⟨hu₀c.trans_lt hcd, hdy.trans_le hy.2⟩, y, ⟨hdy, hy.2⟩, hGdm.trans_lt hGmy⟩
      exact (hd_notMem hdE).elim
  have hGc_le_Gd : G c ≤ G d := by
    have hc_Icc : c ∈ Icc u₀ v₀ := ⟨hu₀c, hcd.le.trans hdv₀⟩
    have hIoo_sub : Ioo c d ⊆ Icc u₀ v₀ := fun z hz ↦ ⟨hu₀c.trans hz.1.le, hz.2.le.trans hdv₀⟩
    have htend : Tendsto G (𝓝[>] c) (𝓝 (G c)) :=
      (hG c hc_Icc).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hcd) hIoo_sub)
    exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hcd) hle_on_Ioo)
  have hle_on_Icc : ∀ x ∈ Icc c d, G x ≤ G d := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · exact hGc_le_Gd
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact le_rfl
      · exact hle_on_Ioo x ⟨hcx, hxd⟩
  refine ⟨hu₀c, hcd, hdv₀, hJ_eq, hc_notMem, hd_notMem, hle_on_Icc, fun hu₀_lt_c ↦ ?_,
    fun ⟨hc_eq, hmax⟩ ↦ ?_⟩
  · exact le_antisymm hGc_le_Gd
      (le_of_notMem_rieszShadowSet ⟨hu₀_lt_c, hcd.trans_le hdv₀⟩ hc_notMem ⟨hcd.le, hdv₀⟩)
  · exact le_antisymm ((congrArg G hc_eq).symm.le.trans hGc_le_Gd)
      (hmax d ⟨hu₀c.trans hcd.le, hdv₀⟩)

/-- The last-return point `x_* = sSup {x ∈ [u₀, v₀] | G u₀ ≤ G x}` at which `G` attains at least its
left-endpoint altitude `G u₀` on `[u₀, v₀]`. -/
noncomputable def rieszLastReturn (G : ℝ → ℝ) (u₀ v₀ : ℝ) : ℝ :=
  sSup {x ∈ Icc u₀ v₀ | G u₀ ≤ G x}

/-- Definitional unfolding of `MeasureTheory.rieszLastReturn`. -/
theorem rieszLastReturn_def (G : ℝ → ℝ) (u₀ v₀ : ℝ) :
    rieszLastReturn G u₀ v₀ = sSup {x ∈ Icc u₀ v₀ | G u₀ ≤ G x} := rfl

/-- The split rising-sun shadow open set `(u₀, x_*) ∪ rieszShadowSet G x_* v₀` cut at
`x_* = rieszLastReturn G u₀ v₀`. -/
noncomputable def rieszSplitShadowSet (G : ℝ → ℝ) (u₀ v₀ : ℝ) : Set ℝ :=
  Ioo u₀ (rieszLastReturn G u₀ v₀) ∪ rieszShadowSet G (rieszLastReturn G u₀ v₀) v₀

/-- Definitional unfolding of `MeasureTheory.rieszSplitShadowSet`. -/
theorem rieszSplitShadowSet_def (G : ℝ → ℝ) (u₀ v₀ : ℝ) :
    rieszSplitShadowSet G u₀ v₀ =
      Ioo u₀ (rieszLastReturn G u₀ v₀) ∪ rieszShadowSet G (rieszLastReturn G u₀ v₀) v₀ := rfl

/-- Membership characterization for `MeasureTheory.rieszSplitShadowSet`. -/
@[simp, grind =]
theorem mem_rieszSplitShadowSet_iff {G : ℝ → ℝ} {u₀ v₀ x : ℝ} :
    x ∈ rieszSplitShadowSet G u₀ v₀ ↔
      x ∈ Ioo u₀ (rieszLastReturn G u₀ v₀) ∨
        x ∈ rieszShadowSet G (rieszLastReturn G u₀ v₀) v₀ := Iff.rfl

/-- **Exact Equal-Endpoint Split-Shadow Decomposition**: for `u₀ ≤ v₀` and `G` continuous on
`[u₀, v₀]` with `G v₀ ≤ G u₀`, the last-return point `x_* = rieszLastReturn G u₀ v₀` lies in
`[u₀, v₀]` with `G x_* = G u₀` and `G x < G x_*` on `(x_*, v₀]`, while `rieszSplitShadowSet G u₀ v₀`
is an open subset of `(u₀, v₀)` whose connected components form a countable pairwise disjoint family
of open intervals `(c, d) ⊆ (u₀, v₀)` satisfying exact balance `G c = G d`, with `G y ≤ G x` for all
`x ∈ (u₀, v₀) \ (rieszSplitShadowSet G u₀ v₀ ∪ {x_*})` and `y ∈ [x, v₀]`. -/
theorem rieszSplitShadowSet_decomposition {G : ℝ → ℝ} {u₀ v₀ : ℝ}
    (hu : u₀ ≤ v₀) (hG : ContinuousOn G (Icc u₀ v₀)) (hend : G v₀ ≤ G u₀) :
    rieszLastReturn G u₀ v₀ ∈ Icc u₀ v₀ ∧
      G (rieszLastReturn G u₀ v₀) = G u₀ ∧
      (∀ x ∈ Ioc (rieszLastReturn G u₀ v₀) v₀, G x < G (rieszLastReturn G u₀ v₀)) ∧
      IsOpen (rieszSplitShadowSet G u₀ v₀) ∧
      rieszSplitShadowSet G u₀ v₀ ⊆ Ioo u₀ v₀ ∧
      ∃ S : Set (Set ℝ),
        S.Countable ∧
        S.PairwiseDisjoint id ∧
        ⋃₀ S = rieszSplitShadowSet G u₀ v₀ ∧
        (∀ J ∈ S, ∃ c d : ℝ, u₀ ≤ c ∧ c < d ∧ d ≤ v₀ ∧ J = Ioo c d ∧
          (∀ x ∈ J, connectedComponentIn (rieszSplitShadowSet G u₀ v₀) x = J) ∧ G c = G d) ∧
        (∀ x ∈ Ioo u₀ v₀ \ (rieszSplitShadowSet G u₀ v₀ ∪ {rieszLastReturn G u₀ v₀}),
          ∀ y ∈ Icc x v₀, G y ≤ G x) := by
  let S₀ : Set ℝ := {x ∈ Icc u₀ v₀ | G u₀ ≤ G x}
  have hS₀_closed : IsClosed S₀ := hG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS₀_ne : S₀.Nonempty := ⟨u₀, ⟨le_rfl, hu⟩, le_rfl⟩
  have hS₀_bdd : BddAbove S₀ := ⟨v₀, fun t ht ↦ ht.1.2⟩
  let xstar : ℝ := rieszLastReturn G u₀ v₀
  have hx_mem : xstar ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
  have hx_Icc : xstar ∈ Icc u₀ v₀ := hx_mem.1
  have hlt_Gu : ∀ x ∈ Ioc xstar v₀, G x < G u₀ := by
    intro x hx
    by_contra hnot
    have hxS₀ : x ∈ S₀ := ⟨⟨hx_Icc.1.trans hx.1.le, hx.2⟩, le_of_not_gt hnot⟩
    have hle_xstar : x ≤ xstar := le_csSup hS₀_bdd hxS₀
    linarith [hle_xstar, hx.1]
  have hGx_eq : G xstar = G u₀ := by
    rcases eq_or_lt_of_le hx_Icc.2 with h_eq | h_lt
    · exact le_antisymm (h_eq ▸ hend) hx_mem.2
    · have hIoo_sub : Ioo xstar v₀ ⊆ Icc u₀ v₀ :=
        fun z hz ↦ ⟨hx_Icc.1.trans hz.1.le, hz.2.le⟩
      have htend : Tendsto G (𝓝[>] xstar) (𝓝 (G xstar)) :=
        (hG xstar hx_Icc).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT h_lt) hIoo_sub)
      have hle : G xstar ≤ G u₀ := le_of_tendsto htend
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT h_lt) fun t ht ↦ (hlt_Gu t ⟨ht.1, ht.2.le⟩).le)
      exact le_antisymm hle hx_mem.2
  have hlt_Gx : ∀ x ∈ Ioc xstar v₀, G x < G xstar := fun x hx ↦ hGx_eq ▸ hlt_Gu x hx
  let E₁ : Set ℝ := rieszShadowSet G xstar v₀
  let U : Set ℝ := rieszSplitShadowSet G u₀ v₀
  have hG_xv : ContinuousOn G (Icc xstar v₀) := hG.mono (Icc_subset_Icc_left hx_Icc.1)
  have hE₁_open : IsOpen E₁ := isOpen_rieszShadowSet hG_xv
  have hU_open : IsOpen U := isOpen_Ioo.union hE₁_open
  have hU_sub : U ⊆ Ioo u₀ v₀ := union_subset (Ioo_subset_Ioo_right hx_Icc.2)
    (fun z hz ↦ ⟨hx_Icc.1.trans_lt (mem_rieszShadowSet_iff.mp hz).1.1,
      (mem_rieszShadowSet_iff.mp hz).1.2⟩)
  have hdisj_parts : Disjoint (Ioo u₀ xstar) E₁ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    linarith [hz₁.2, (mem_rieszShadowSet_iff.mp hz₂).1.1]
  obtain ⟨hS_count, hS_disj, hS_sUnion⟩ := connectedComponents_countable_pairwiseDisjoint hU_open
  refine ⟨hx_Icc, hGx_eq, hlt_Gx, hU_open, hU_sub, (fun x ↦ connectedComponentIn U x) '' U,
    hS_count, hS_disj, hS_sUnion, ?_, ?_⟩
  · rintro _ ⟨x₀, hx₀, rfl⟩
    have hcomp_self : ∀ x ∈ connectedComponentIn U x₀,
        connectedComponentIn U x = connectedComponentIn U x₀ :=
      fun x hx ↦ (connectedComponentIn_eq hx).symm
    rcases mem_rieszSplitShadowSet_iff.mp hx₀ with hx₀_left | hx₀_right
    · have hcomp_eq : connectedComponentIn U x₀ = Ioo u₀ xstar := by
        dsimp only [U, xstar]
        rw [rieszSplitShadowSet_def,
          connectedComponentIn_union_of_mem_left isOpen_Ioo hE₁_open hdisj_parts hx₀_left]
        exact isPreconnected_Ioo.connectedComponentIn hx₀_left
      exact ⟨u₀, xstar, le_rfl, hx₀_left.1.trans hx₀_left.2, hx_Icc.2, hcomp_eq,
        fun x hx ↦ hcomp_self x hx, hGx_eq.symm⟩
    · have hcomp_eq : connectedComponentIn U x₀ = connectedComponentIn E₁ x₀ := by
        dsimp only [U, E₁, xstar]
        rw [rieszSplitShadowSet_def, union_comm]
        exact connectedComponentIn_union_of_mem_left hE₁_open isOpen_Ioo hdisj_parts.symm hx₀_right
      obtain ⟨hx_c, hcd, hdv, hJ_eq, _, _, _, hgt_eq, heq_eq⟩ :=
        rieszShadowSet_connectedComponentIn hG_xv hx₀_right
      have hmax_xv : ∀ y ∈ Icc xstar v₀, G y ≤ G xstar := by
        intro y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hlt_y
        · exact le_rfl
        · exact (hlt_Gx y ⟨hlt_y, hy.2⟩).le
      have hGcd : G (sInf (connectedComponentIn E₁ x₀)) =
          G (sSup (connectedComponentIn E₁ x₀)) := by
        rcases eq_or_lt_of_le hx_c with h_eq | h_lt
        · rw [← h_eq]
          exact heq_eq ⟨h_eq.symm, hmax_xv⟩
        · exact hgt_eq h_lt
      exact ⟨sInf (connectedComponentIn E₁ x₀), sSup (connectedComponentIn E₁ x₀),
        hx_Icc.1.trans hx_c, hcd, hdv, hcomp_eq.trans hJ_eq,
        fun x hx ↦ hcomp_self x hx, hGcd⟩
  · intro x hx y hy
    have hx_gt : xstar < x := by
      rcases lt_trichotomy x xstar with hlt | rfl | hgt
      · exact (hx.2 (Or.inl (Or.inl ⟨hx.1.1, hlt⟩))).elim
      · exact (hx.2 (Or.inr rfl)).elim
      · exact hgt
    have hx_notE₁ : x ∉ E₁ := fun h ↦ hx.2 (Or.inl (Or.inr h))
    exact le_of_notMem_rieszShadowSet ⟨hx_gt, hx.1.2⟩ hx_notE₁ hy

/-- **Continuous Rising Sun Decomposition**: if `G : ℝ → ℝ` is continuous on `[u₀, v₀]` (`u₀ < v₀`)
and satisfies `G v₀ ≤ G u₀`, then `(u₀, v₀)` admits a countable pairwise disjoint family `S` of
open subintervals `J = (α, β)` with `G α = G β` such that, away from `⋃₀ S` and a finite
exceptional set `E`, every `x ∈ (u₀, v₀)` has a local right neighborhood `(x, x + δ)` on which
`G y ≤ G x`. -/
theorem exists_risingSun_open_intervals_of_continuousOn {G : ℝ → ℝ} {u₀ v₀ : ℝ}
    (huv : u₀ < v₀) (hG : ContinuousOn G (Icc u₀ v₀)) (hend : G v₀ ≤ G u₀) :
    ∃ S : Set (Set ℝ),
      S.Countable ∧
      S.PairwiseDisjoint id ∧
      (∀ J ∈ S, ∃ α β : ℝ, u₀ ≤ α ∧ α < β ∧ β ≤ v₀ ∧ J = Ioo α β ∧ G α = G β) ∧
      ∃ E : Set ℝ, E.Finite ∧
        ∀ x ∈ Ioo u₀ v₀ \ (⋃₀ S ∪ E), ∃ δ > 0, ∀ y ∈ Ioo x (x + δ), G y ≤ G x := by
  obtain ⟨_, _, _, _, _, S, hS_count, hS_disj, hS_sUnion, hS_int, hS_compl⟩ :=
    rieszSplitShadowSet_decomposition huv.le hG hend
  refine ⟨S, hS_count, hS_disj, ?_, {rieszLastReturn G u₀ v₀}, finite_singleton _, ?_⟩
  · intro J hJ
    obtain ⟨c, d, huc, hcd, hdv, hJ_eq, _, hGcd⟩ := hS_int J hJ
    exact ⟨c, d, huc, hcd, hdv, hJ_eq, hGcd⟩
  · intro x hx
    rw [hS_sUnion] at hx
    exact ⟨v₀ - x, sub_pos.mpr hx.1.2,
      fun y hy ↦ hS_compl x hx y ⟨hy.1.le, by linarith [hy.2]⟩⟩

end ContinuousShadow

/-! ### 2. $L^1$ Riesz Rising Sun Lemma and Stopping-Length Bound -/

section L1RisingSun

private lemma finite_diff_Ioo_of_subset_Icc {I : Set ℝ} {u₀ v₀ : ℝ} (hhi : I ⊆ Icc u₀ v₀) :
    (I \ Ioo u₀ v₀).Finite := by
  refine ((finite_singleton v₀).insert u₀).subset fun x hx ↦ ?_
  have hxIcc : x ∈ Icc u₀ v₀ := hhi hx.1
  rcases eq_or_lt_of_le hxIcc.1 with hx1 | hlt1
  · exact hx1 ▸ mem_insert u₀ {v₀}
  · rcases eq_or_lt_of_le hxIcc.2 with hx2 | hlt2
    · exact hx2.symm ▸ mem_insert_of_mem u₀ (mem_singleton v₀)
    · exact (hx.2 ⟨hlt1, hlt2⟩).elim

private lemma ae_eq_Ioo_of_subset {I : Set ℝ} {u₀ v₀ : ℝ}
    (hlo : Ioo u₀ v₀ ⊆ I) (hhi : I ⊆ Icc u₀ v₀) :
    I =ᵐ[volume] Ioo u₀ v₀ :=
  ae_eq_set.mpr
    ⟨(finite_diff_Ioo_of_subset_Icc hhi).measure_zero volume,
      by rw [sdiff_eq_empty.mpr hlo]; exact measure_empty⟩

private lemma sInf_lt_sSup_and_Ioo_subset_Icc {I : Set ℝ} (hI : IsBoundedInterval I) :
    sInf I < sSup I ∧ Ioo (sInf I) (sSup I) ⊆ I ∧ I ⊆ Icc (sInf I) (sSup I) := by
  obtain ⟨a, b, hab, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  have hne : I.Nonempty := ⟨(a + b) / 2, hlo ⟨by linarith, by linarith⟩⟩
  have hbdd_lo : BddBelow I := ⟨a, fun x hx ↦ (hhi hx).1⟩
  have hbdd_hi : BddAbove I := ⟨b, fun x hx ↦ (hhi hx).2⟩
  have ha : sInf I = a := le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦
      (csInf_le hbdd_lo (hlo ⟨lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith)⟩)).trans (min_le_right ((a + b) / 2) (a + ε)))
    (le_csInf hne fun x hx ↦ (hhi hx).1)
  have hb : sSup I = b := le_antisymm (csSup_le hne fun x hx ↦ (hhi hx).2)
    (le_of_forall_pos_lt_add fun ε hε ↦ by
      have hle := le_csSup hbdd_hi (hlo ⟨lt_of_lt_of_le (by linarith)
        (le_max_left ((a + b) / 2) (b - ε / 2)), max_lt (by linarith) (by linarith)⟩)
      linarith [le_max_right ((a + b) / 2) (b - ε / 2)])
  rw [ha, hb]
  exact ⟨hab, hlo, hhi⟩

private lemma measurableSet_of_isBoundedInterval {I : Set ℝ} (hI : IsBoundedInterval I) :
    MeasurableSet I := by
  obtain ⟨u₀, v₀, _, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  rw [← union_sdiff_cancel hlo]
  exact measurableSet_Ioo.union (finite_diff_Ioo_of_subset_Icc hhi).measurableSet

private lemma volumeReal_pos_of_isBoundedInterval {I : Set ℝ} (hI : IsBoundedInterval I) :
    0 < volume.real I := by
  obtain ⟨_, _, _, _, _, _, hpos, hlt⟩ := hI.exists_ball_ae_eq
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma volumeReal_iUnion_eq_tsum {ι : Type*} [Countable ι] {J : ι → Set ℝ}
    (hmeas : ∀ j : ι, MeasurableSet (J j)) (hdisj : Pairwise (Disjoint on J))
    (hlt : volume (⋃ j : ι, J j) < ∞) :
    volume.real (⋃ j : ι, J j) = ∑' j : ι, volume.real (J j) := by
  have h1 : ∀ s : Set ℝ, ∫ _ : ℝ in s, (1 : ℝ) = volume.real s := fun s ↦ by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← h1, integral_iUnion hmeas hdisj (integrableOn_const hlt.ne)]
  simp_rw [h1]

private lemma setIntegral_eq_volumeReal_mul_setAverage {I : Set ℝ} (hI : IsBoundedInterval I)
    (g : ℝ → ℝ) :
    ∫ x in I, g x = volume.real I * ⨍ x in I, g x := by
  have hpos : 0 < volume.real I := volumeReal_pos_of_isBoundedInterval hI
  rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma intervalIntegral_sub_const_eq_mul_setAverage_sub {g : ℝ → ℝ} {u₀ v₀ α β a : ℝ}
    (huα : u₀ ≤ α) (hαβ : α < β) (hβv : β ≤ v₀) (hg : IntegrableOn g (Ioc u₀ v₀) volume) :
    (∫ t in u₀..β, (g t - a)) - (∫ t in u₀..α, (g t - a)) =
      (β - α) * ((⨍ t in Ioo α β, g t) - a) := by
  have huv : u₀ ≤ v₀ := huα.trans (hαβ.le.trans hβv)
  have hf_int : IntervalIntegrable (fun t ↦ g t - a) volume u₀ v₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hg).sub intervalIntegrable_const
  have hf_uα : IntervalIntegrable (fun t ↦ g t - a) volume u₀ α :=
    hf_int.mono_set (by
      rw [uIcc_of_le huα, uIcc_of_le huv]
      exact Icc_subset_Icc_right (hαβ.le.trans hβv))
  have hf_αβ : IntervalIntegrable (fun t ↦ g t - a) volume α β :=
    hf_int.mono_set (by rw [uIcc_of_le hαβ.le, uIcc_of_le huv]; exact Icc_subset_Icc huα hβv)
  have hsub : (∫ t in u₀..β, (g t - a)) - (∫ t in u₀..α, (g t - a)) = ∫ t in α..β, (g t - a) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hf_uα hf_αβ]
  have hg_Ioo : IntegrableOn g (Ioo α β) volume :=
    hg.mono_set ((Ioo_subset_Ioc_self).trans (Ioc_subset_Ioc huα hβv))
  have ha_Ioo : IntegrableOn (fun _ : ℝ ↦ a) (Ioo α β) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hvol_Ioo : volume.real (Ioo α β) = β - α := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ.le)]
  rw [hsub, intervalIntegral.integral_of_le hαβ.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, integral_sub hg_Ioo ha_Ioo,
    setIntegral_const, smul_eq_mul,
    setIntegral_eq_volumeReal_mul_setAverage (isBoundedInterval_Ioo hαβ) g, hvol_Ioo]
  ring

private lemma deriv_nonpos_of_eventually_right_le {G : ℝ → ℝ} {x d δ : ℝ}
    (hd : HasDerivAt G d x) (hδ : 0 < δ) (hle : ∀ y ∈ Ioo x (x + δ), G y ≤ G x) :
    d ≤ 0 := by
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hle (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩))

/-- **F. Riesz's Rising Sun Lemma ($L^1$ Set-Family Form)**: if `I` is a nondegenerate bounded
interval on `ℝ`, `g : ℝ → ℝ` is integrable on `I`, and `⨍ x in I, g x ≤ a`, then there exists a
countable pairwise disjoint family `S` of open bounded subintervals `J ⊆ I` such that
`⨍ x in J, g x = a` for every `J ∈ S`, `g x ≤ a` almost everywhere on `I \ ⋃₀ S`, and
`{x ∈ I | a < g x}` is almost everywhere contained in `⋃₀ S`. -/
theorem exists_risingSun_subintervals {I : Set ℝ} (hI : IsBoundedInterval I)
    {g : ℝ → ℝ} (hg : IntegrableOn g I volume) {a : ℝ} (ha : ⨍ x in I, g x ≤ a) :
    ∃ S : Set (Set ℝ),
      S.Countable ∧
      S.PairwiseDisjoint id ∧
      (∀ J ∈ S, IsBoundedInterval J ∧ J ⊆ I ∧ IsOpen J ∧ ⨍ x in J, g x = a) ∧
      (∀ᵐ x ∂volume.restrict (I \ ⋃₀ S), g x ≤ a) ∧
      {x ∈ I | a < g x} ≤ᵐ[volume] ⋃₀ S := by
  obtain ⟨u₀, v₀, huv, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  have hae_I : I =ᵐ[volume] Ioo u₀ v₀ := ae_eq_Ioo_of_subset hlo hhi
  have hg_Ioc : IntegrableOn g (Ioc u₀ v₀) volume :=
    hg.congr_set_ae (hae_I.trans Ioo_ae_eq_Ioc).symm
  have hf_int : IntervalIntegrable (fun t ↦ g t - a) volume u₀ v₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mpr hg_Ioc).sub
      intervalIntegrable_const
  let G : ℝ → ℝ := fun x ↦ ∫ t in u₀..x, (g t - a)
  have hG_cont : ContinuousOn G (Icc u₀ v₀) :=
    uIcc_of_le huv.le ▸ intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  have havg_Ioo : ⨍ x in Ioo u₀ v₀, g x = ⨍ x in I, g x := by
    rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
      measure_congr hae_I, setIntegral_congr_set hae_I]
  have hend : G v₀ ≤ G u₀ := by
    have hdiff := intervalIntegral_sub_const_eq_mul_setAverage_sub le_rfl huv le_rfl hg_Ioc (a := a)
    rw [havg_Ioo] at hdiff
    have hnonpos : (v₀ - u₀) * ((⨍ t in I, g t) - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv.le) (sub_nonpos.mpr ha)
    linarith
  obtain ⟨S, hS_count, hS_disj, hS_int, E, hE_fin, hS_outside⟩ :=
    exists_risingSun_open_intervals_of_continuousOn huv hG_cont hend
  have hS_props : ∀ J ∈ S, IsBoundedInterval J ∧ J ⊆ I ∧ IsOpen J ∧ ⨍ x in J, g x = a := by
    intro J hJ
    obtain ⟨α, β, huα, hαβ, hβv, rfl, hGαβ⟩ := hS_int J hJ
    refine ⟨isBoundedInterval_Ioo hαβ, (Ioo_subset_Ioo huα hβv).trans hlo, isOpen_Ioo, ?_⟩
    have hdiff := intervalIntegral_sub_const_eq_mul_setAverage_sub huα hαβ hβv hg_Ioc (a := a)
    have hzero : (β - α) * ((⨍ t in Ioo α β, g t) - a) = 0 := by linarith [hGαβ, hdiff]
    rcases mul_eq_zero.mp hzero with hβα | havg
    · exfalso; linarith
    · linarith
  have hS_open_union : IsOpen (⋃₀ S) := isOpen_sUnion fun J hJ ↦ (hS_props J hJ).2.2.1
  have hI_meas : MeasurableSet I := measurableSet_of_isBoundedInterval hI
  have hae_deriv : ∀ᵐ x ∂volume, x ∈ Icc u₀ v₀ → HasDerivAt G (g x - a) x := by
    filter_upwards [hf_int.ae_hasDerivAt_integral] with x hx hxIcc
    rw [uIcc_of_le huv.le] at hx
    exact hx hxIcc u₀ ⟨le_rfl, huv.le⟩
  have hae_exc : ∀ᵐ x ∂volume, x ∉ (I \ Ioo u₀ v₀) ∪ E :=
    compl_mem_ae_iff.mpr (((finite_diff_Ioo_of_subset_Icc hhi).union hE_fin).measure_zero volume)
  have hae_le : ∀ᵐ x ∂volume, x ∈ I \ ⋃₀ S → g x ≤ a := by
    filter_upwards [hae_deriv, hae_exc] with x hderiv hnot_exc hx_diff
    have hxIoo : x ∈ Ioo u₀ v₀ := by
      by_contra hnot
      exact hnot_exc (Or.inl ⟨hx_diff.1, hnot⟩)
    have hxE : x ∉ E := fun hE ↦ hnot_exc (Or.inr hE)
    obtain ⟨δ, hδ, hle_right⟩ := hS_outside x ⟨hxIoo, fun h ↦ h.elim hx_diff.2 hxE⟩
    have hd_nonpos : g x - a ≤ 0 :=
      deriv_nonpos_of_eventually_right_le (hderiv (Ioo_subset_Icc_self hxIoo)) hδ hle_right
    linarith
  refine ⟨S, hS_count, hS_disj, hS_props,
    (ae_restrict_iff' (hI_meas.diff hS_open_union.measurableSet)).mpr hae_le, ?_⟩
  filter_upwards [hae_le] with x hx_le hx_gt
  by_contra hx_notMem
  linarith [hx_le ⟨hx_gt.1, hx_notMem⟩, hx_gt.2]

/-- **F. Riesz's Rising Sun Lemma ($L^1$ Countable-Indexed Form)**: if `I` is a nondegenerate
bounded interval on `ℝ`, `g : ℝ → ℝ` is integrable on `I`, and `⨍ x in I, g x ≤ a`, then there
exist a countable index type `ι : Type` and pairwise disjoint open bounded subintervals
`J : ι → Set ℝ` of `I` with `⨍ x in J j, g x = a` for all `j : ι`, `g x ≤ a` almost everywhere on
`I \ ⋃ j, J j`, and `{x ∈ I | a < g x} ≤ᵐ[volume] ⋃ j, J j`. -/
theorem exists_risingSun_indexed {I : Set ℝ} (hI : IsBoundedInterval I)
    {g : ℝ → ℝ} (hg : IntegrableOn g I volume) {a : ℝ} (ha : ⨍ x in I, g x ≤ a) :
    ∃ (ι : Type) (_ : Countable ι) (J : ι → Set ℝ),
      Pairwise (Disjoint on J) ∧
      (∀ j : ι, IsBoundedInterval (J j) ∧ J j ⊆ I ∧ IsOpen (J j) ∧ ⨍ x in J j, g x = a) ∧
      (∀ᵐ x ∂volume.restrict (I \ ⋃ j : ι, J j), g x ≤ a) ∧
      {x ∈ I | a < g x} ≤ᵐ[volume] ⋃ j : ι, J j := by
  obtain ⟨S, hS_count, hS_disj, hS_props, hae_comp, hae_cov⟩ :=
    exists_risingSun_subintervals hI hg ha
  refine ⟨↥S, hS_count.to_subtype, Subtype.val, ?_, fun j ↦ hS_props j.val j.property, ?_, ?_⟩
  · intro j₁ j₂ hne
    exact hS_disj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)
  · rwa [← sUnion_eq_iUnion]
  · rwa [← sUnion_eq_iUnion]

/-- **Stopping-Length Chebyshev Bound**: for any countable pairwise disjoint family `J : ι → Set ℝ`
of bounded subintervals of `I` with `⨍ x in J j, g x = a` (`0 < a`), if `g` is integrable and
almost everywhere nonnegative on `I`, then `fun j ↦ volume.real (J j)` is summable and
`a * ∑' j, volume.real (J j) ≤ ∫ x in I, g x`. -/
theorem summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage
    {I : Set ℝ} (hI : IsBoundedInterval I) {g : ℝ → ℝ} (hg : IntegrableOn g I volume)
    (hnonneg : 0 ≤ᵐ[volume.restrict I] g) {a : ℝ} (ha : 0 < a)
    {ι : Type*} [Countable ι] {J : ι → Set ℝ} (hdisj : Pairwise (Disjoint on J))
    (hJ : ∀ j : ι, IsBoundedInterval (J j) ∧ J j ⊆ I ∧ ⨍ x in J j, g x = a) :
    Summable (fun j : ι ↦ volume.real (J j)) ∧
      a * ∑' j : ι, volume.real (J j) ≤ ∫ x in I, g x := by
  let U : Set ℝ := ⋃ j : ι, J j
  have hJ_meas : ∀ j : ι, MeasurableSet (J j) :=
    fun j ↦ measurableSet_of_isBoundedInterval (hJ j).1
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hJ_meas
  have hI_meas : MeasurableSet I := measurableSet_of_isBoundedInterval hI
  have hU_sub : U ⊆ I := iUnion_subset fun j ↦ (hJ j).2.1
  have hhasSum_int : HasSum (fun j : ι ↦ ∫ x in J j, g x) (∫ x in U, g x) :=
    hasSum_integral_iUnion hJ_meas hdisj (hg.mono_set hU_sub)
  have hterm : (fun j : ι ↦ ∫ x in J j, g x) = fun j : ι ↦ a * volume.real (J j) := by
    ext j
    rw [setIntegral_eq_volumeReal_mul_setAverage (hJ j).1 g, (hJ j).2.2, mul_comm]
  rw [hterm] at hhasSum_int
  have hhasSum_vol : HasSum (fun j : ι ↦ volume.real (J j)) (a⁻¹ * ∫ x in U, g x) := by
    have hmul := hhasSum_int.mul_left a⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ ha.ne'] using hmul
  refine ⟨hhasSum_vol.summable, ?_⟩
  rw [hhasSum_vol.tsum_eq, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hnonneg_diff : 0 ≤ ∫ x in I \ U, g x :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset sdiff_subset hnonneg)
  have hsplit : ∫ x in I, g x = (∫ x in U, g x) + ∫ x in I \ U, g x := by
    conv_lhs => rw [← union_sdiff_cancel hU_sub]
    exact setIntegral_union disjoint_sdiff_self_right (hI_meas.diff hU_meas)
      (hg.mono_set hU_sub) (hg.mono_set sdiff_subset)
  linarith

/-- **Measurable-Partition Converse for Set Averages**: if `I` is a nondegenerate bounded interval,
`g` is integrable on `I`, `S` is a countable pairwise disjoint family of measurable subsets `J ⊆ I`
satisfying `∫ x in J, g x ≤ a * volume.real J`, and `g x ≤ a` almost everywhere on `I \ ⋃₀ S`, then
`⨍ x in I, g x ≤ a`. -/
theorem setAverage_le_of_disjoint_setIntegral_le {I : Set ℝ} (hI : IsBoundedInterval I)
    {g : ℝ → ℝ} (hg : IntegrableOn g I volume) {a : ℝ} {S : Set (Set ℝ)}
    (hcount : S.Countable) (hdisj : S.PairwiseDisjoint id)
    (hS : ∀ J ∈ S, MeasurableSet J ∧ J ⊆ I ∧ ∫ x in J, g x ≤ a * volume.real J)
    (hcompl : ∀ᵐ x ∂volume.restrict (I \ ⋃₀ S), g x ≤ a) :
    ⨍ x in I, g x ≤ a := by
  have : Countable ↥S := hcount.to_subtype
  have hI_meas : MeasurableSet I := measurableSet_of_isBoundedInterval hI
  obtain ⟨_, _, _, _, _, _, _, hI_lt_top⟩ := hI.exists_ball_ae_eq
  let h : ℝ → ℝ := fun x ↦ g x - a
  have hh_int : IntegrableOn h I volume := hg.sub (integrableOn_const hI_lt_top.ne)
  have hJ_meas : ∀ j : ↥S, MeasurableSet j.val := fun j ↦ (hS j.val j.property).1
  have hdisj_sub : Pairwise (Disjoint on (Subtype.val : ↥S → Set ℝ)) :=
    fun j₁ j₂ hne ↦ hdisj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)
  have hU_meas : MeasurableSet (⋃₀ S) := by
    rw [sUnion_eq_iUnion]
    exact MeasurableSet.iUnion hJ_meas
  have hU_sub : ⋃₀ S ⊆ I := sUnion_subset fun J hJ ↦ (hS J hJ).2.1
  have hhasSum : HasSum (fun j : ↥S ↦ ∫ x in j.val, h x) (∫ x in ⋃₀ S, h x) := by
    rw [sUnion_eq_iUnion]
    exact hasSum_integral_iUnion hJ_meas hdisj_sub (hh_int.mono_set (sUnion_eq_iUnion ▸ hU_sub))
  have hterm_nonpos : ∀ j : ↥S, ∫ x in j.val, h x ≤ 0 := by
    intro j
    have hj_lt_top : volume j.val < ∞ := (measure_mono (hS j.val j.property).2.1).trans_lt hI_lt_top
    rw [integral_sub (hg.mono_set (hS j.val j.property).2.1) (integrableOn_const hj_lt_top.ne),
      setIntegral_const, smul_eq_mul]
    linarith [(hS j.val j.property).2.2]
  have hint_U_nonpos : ∫ x in ⋃₀ S, h x ≤ 0 :=
    hasSum_le hterm_nonpos hhasSum hasSum_zero
  have hint_diff_nonpos : ∫ x in I \ ⋃₀ S, h x ≤ 0 := by
    have hle := integral_mono_ae (hh_int.mono_set sdiff_subset) (integrableOn_zero)
      (hcompl.mono fun x hx ↦ sub_nonpos.mpr hx)
    simpa using hle
  have hint_split : ∫ x in I, h x = (∫ x in ⋃₀ S, h x) + ∫ x in I \ ⋃₀ S, h x := by
    conv_lhs => rw [← union_sdiff_cancel hU_sub]
    exact setIntegral_union disjoint_sdiff_self_right (hI_meas.diff hU_meas)
      (hh_int.mono_set hU_sub) (hh_int.mono_set sdiff_subset)
  have hint_I : ∫ x in I, h x = volume.real I * ((⨍ x in I, g x) - a) := by
    rw [integral_sub hg (integrableOn_const hI_lt_top.ne), setIntegral_const, smul_eq_mul,
      setIntegral_eq_volumeReal_mul_setAverage hI g]
    ring
  have hmul_nonpos : volume.real I * ((⨍ x in I, g x) - a) ≤ 0 := by
    linarith [hint_I, hint_split, hint_U_nonpos, hint_diff_nonpos]
  have hpos : 0 < volume.real I := volumeReal_pos_of_isBoundedInterval hI
  nlinarith

/-- **Unconditional One-Dimensional $L^1$ Rising Sun Decomposition and Maximal Inequality**: for any
nondegenerate bounded interval `I` with endpoints `u₀ = sInf I < v₀ = sSup I`, any `g` integrable on
`I`, and any threshold `a : ℝ`, the classical shadow open set `E = rieszShadowSet Φ u₀ v₀` of
`Φ(x) = ∫ t in u₀..x, (g t - a)` decomposes into countably many pairwise disjoint open subintervals
`J = (c, d) ⊆ I` satisfying `a ≤ ⨍ x in J, g x` (with `⨍ x in J, g x = a` whenever `u₀ < c`), obeys
`g x ≤ a` almost everywhere on `I \ E`, and satisfies `volume.real E ≤ a⁻¹ * ∫ x in I, g x` whenever
`0 ≤ᵐ[volume.restrict I] g` and `0 < a`. -/
theorem exists_risingSun_unconditional {I : Set ℝ} (hI : IsBoundedInterval I)
    {g : ℝ → ℝ} (hg : IntegrableOn g I volume) (a : ℝ) :
    let u₀ := sInf I
    let v₀ := sSup I
    let Φ := fun x ↦ ∫ t in u₀..x, (g t - a)
    let E := rieszShadowSet Φ u₀ v₀
    IsOpen E ∧ E ⊆ Ioo u₀ v₀ ∧
      (∃ S : Set (Set ℝ), S.Countable ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = E ∧
        ∀ J ∈ S, ∃ c d : ℝ, u₀ ≤ c ∧ c < d ∧ d ≤ v₀ ∧ J = Ioo c d ∧
          IsBoundedInterval J ∧ J ⊆ I ∧ a ≤ ⨍ x in J, g x ∧
          (u₀ < c → ⨍ x in J, g x = a)) ∧
      (∀ᵐ x ∂volume.restrict (I \ E), g x ≤ a) ∧
      (0 ≤ᵐ[volume.restrict I] g → 0 < a → volume.real E ≤ a⁻¹ * ∫ x in I, g x) := by
  let u₀ : ℝ := sInf I
  let v₀ : ℝ := sSup I
  obtain ⟨huv, hlo, hhi⟩ := sInf_lt_sSup_and_Ioo_subset_Icc hI
  have hae_I : I =ᵐ[volume] Ioo u₀ v₀ := ae_eq_Ioo_of_subset hlo hhi
  have hg_Ioc : IntegrableOn g (Ioc u₀ v₀) volume :=
    hg.congr_set_ae (hae_I.trans Ioo_ae_eq_Ioc).symm
  have hf_int : IntervalIntegrable (fun t ↦ g t - a) volume u₀ v₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mpr hg_Ioc).sub
      intervalIntegrable_const
  let Φ : ℝ → ℝ := fun x ↦ ∫ t in u₀..x, (g t - a)
  have hΦ_cont : ContinuousOn Φ (Icc u₀ v₀) :=
    uIcc_of_le huv.le ▸ intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  let E : Set ℝ := rieszShadowSet Φ u₀ v₀
  have hE_open : IsOpen E := isOpen_rieszShadowSet hΦ_cont
  have hE_sub_Ioo : E ⊆ Ioo u₀ v₀ := fun x hx ↦ (mem_rieszShadowSet_iff.mp hx).1
  let S : Set (Set ℝ) := (fun x ↦ connectedComponentIn E x) '' E
  obtain ⟨hS_count, hS_disj, hS_sUnion⟩ := connectedComponents_countable_pairwiseDisjoint hE_open
  have hS_int : ∀ J ∈ S, ∃ c d : ℝ, u₀ ≤ c ∧ c < d ∧ d ≤ v₀ ∧ J = Ioo c d ∧
      IsBoundedInterval J ∧ J ⊆ I ∧ a ≤ ⨍ x in J, g x ∧ (u₀ < c → ⨍ x in J, g x = a) := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    dsimp only
    set J := connectedComponentIn E x₀
    obtain ⟨huc, hcd, hdv, hJ_eq, _, _, hle_Icc, heq_gt, _⟩ :=
      rieszShadowSet_connectedComponentIn hΦ_cont hx₀
    change u₀ ≤ sInf J at huc
    change sInf J < sSup J at hcd
    change sSup J ≤ v₀ at hdv
    change J = Ioo (sInf J) (sSup J) at hJ_eq
    have hΦcd_le : Φ (sInf J) ≤ Φ (sSup J) := hle_Icc (sInf J) ⟨le_rfl, hcd.le⟩
    have hdiff := intervalIntegral_sub_const_eq_mul_setAverage_sub huc hcd hdv hg_Ioc (a := a)
    have havg_ge : a ≤ ⨍ x in J, g x := by
      rw [hJ_eq]
      have hmul_nn : 0 ≤ (sSup J - sInf J) * ((⨍ t in Ioo (sInf J) (sSup J), g t) - a) := by
        linarith [hΦcd_le, hdiff]
      have hpos : 0 < sSup J - sInf J := sub_pos.mpr hcd
      nlinarith
    refine ⟨sInf J, sSup J, huc, hcd, hdv, hJ_eq, hJ_eq ▸ isBoundedInterval_Ioo hcd,
      hJ_eq ▸ (Ioo_subset_Ioo huc hdv).trans hlo, havg_ge, fun hu_lt_c ↦ ?_⟩
    rw [hJ_eq]
    have hzero : (sSup J - sInf J) * ((⨍ t in Ioo (sInf J) (sSup J), g t) - a) = 0 := by
      linarith [heq_gt hu_lt_c, hdiff]
    rcases mul_eq_zero.mp hzero with hlen | havg
    · exfalso; linarith
    · linarith
  have hI_meas : MeasurableSet I := measurableSet_of_isBoundedInterval hI
  have hae_deriv : ∀ᵐ x ∂volume, x ∈ Icc u₀ v₀ → HasDerivAt Φ (g x - a) x := by
    filter_upwards [hf_int.ae_hasDerivAt_integral] with x hx hxIcc
    rw [uIcc_of_le huv.le] at hx
    exact hx hxIcc u₀ ⟨le_rfl, huv.le⟩
  have hae_exc : ∀ᵐ x ∂volume, x ∉ I \ Ioo u₀ v₀ :=
    compl_mem_ae_iff.mpr ((finite_diff_Ioo_of_subset_Icc hhi).measure_zero volume)
  have hae_le : ∀ᵐ x ∂volume, x ∈ I \ E → g x ≤ a := by
    filter_upwards [hae_deriv, hae_exc] with x hderiv hnot_exc hx_diff
    have hxIoo : x ∈ Ioo u₀ v₀ := by
      by_contra hnot
      exact hnot_exc ⟨hx_diff.1, hnot⟩
    have hd_nonpos : g x - a ≤ 0 := deriv_nonpos_of_eventually_right_le
      (hderiv (Ioo_subset_Icc_self hxIoo)) (sub_pos.mpr hxIoo.2)
      (fun y hy ↦ le_of_notMem_rieszShadowSet hxIoo hx_diff.2 ⟨hy.1.le, by linarith [hy.2]⟩)
    linarith
  refine ⟨hE_open, hE_sub_Ioo, ⟨S, hS_count, hS_disj, hS_sUnion, hS_int⟩,
    (ae_restrict_iff' (hI_meas.diff hE_open.measurableSet)).mpr hae_le,
    fun hnonneg ha_pos ↦ ?_⟩
  have : Countable ↥S := hS_count.to_subtype
  have hdisj_sub : Pairwise (Disjoint on (Subtype.val : ↥S → Set ℝ)) :=
    fun j₁ j₂ hne ↦ hS_disj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)
  have hJ_meas : ∀ j : ↥S, MeasurableSet j.val := fun j ↦ by
    obtain ⟨_, _, _, _, _, _, hJI, _, _, _⟩ := hS_int j.val j.property
    exact measurableSet_of_isBoundedInterval hJI
  have hE_sub_I : E ⊆ I := hE_sub_Ioo.trans hlo
  obtain ⟨_, _, _, _, _, _, _, hI_lt_top⟩ := hI.exists_ball_ae_eq
  have hE_lt_top : volume E < ∞ := (measure_mono hE_sub_I).trans_lt hI_lt_top
  have hvol_E : volume.real E = ∑' j : ↥S, volume.real j.val := by
    rw [← hS_sUnion, sUnion_eq_iUnion]
    exact volumeReal_iUnion_eq_tsum hJ_meas hdisj_sub
      (sUnion_eq_iUnion ▸ hS_sUnion.symm ▸ hE_lt_top)
  have hhasSum_int : HasSum (fun j : ↥S ↦ ∫ x in j.val, g x) (∫ x in E, g x) := by
    rw [← hS_sUnion, sUnion_eq_iUnion]
    exact hasSum_integral_iUnion hJ_meas hdisj_sub
      (hg.mono_set (sUnion_eq_iUnion ▸ hS_sUnion.symm ▸ hE_sub_I))
  have hhasSum_one : HasSum (fun j : ↥S ↦ a * volume.real j.val) (a * volume.real E) := by
    have h1 : ∀ s : Set ℝ, ∫ _ : ℝ in s, (1 : ℝ) = volume.real s := fun s ↦ by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    have hsum1 : HasSum (fun j : ↥S ↦ volume.real j.val) (volume.real E) := by
      simp_rw [← h1]
      rw [← hS_sUnion, sUnion_eq_iUnion]
      exact hasSum_integral_iUnion hJ_meas hdisj_sub
        (integrableOn_const (sUnion_eq_iUnion ▸ hS_sUnion.symm ▸ hE_lt_top).ne)
    exact hsum1.mul_left a
  have haE_le_intE : a * volume.real E ≤ ∫ x in E, g x := by
    refine hasSum_le (fun j ↦ ?_) hhasSum_one hhasSum_int
    obtain ⟨_, _, _, _, _, _, hJI, _, havg_ge, _⟩ := hS_int j.val j.property
    rw [setIntegral_eq_volumeReal_mul_setAverage hJI g, mul_comm]
    exact mul_le_mul_of_nonneg_left havg_ge measureReal_nonneg
  have hnonneg_diff : 0 ≤ ∫ x in I \ E, g x :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset sdiff_subset hnonneg)
  have hsplit : ∫ x in I, g x = (∫ x in E, g x) + ∫ x in I \ E, g x := by
    conv_lhs => rw [← union_sdiff_cancel hE_sub_I]
    exact setIntegral_union disjoint_sdiff_self_right (hI_meas.diff hE_open.measurableSet)
      (hg.mono_set hE_sub_I) (hg.mono_set sdiff_subset)
  have haE_le_intI : a * volume.real E ≤ ∫ x in I, g x := by
    linarith [haE_le_intE, hnonneg_diff, hsplit, hvol_E]
  exact (le_inv_mul_iff₀ ha_pos).mpr haE_le_intI

end L1RisingSun

/-! ### 3. Concrete Benchmark and Hypothesis-Sharpness Counterexample -/

section Witnesses

/-- Concrete nontrivial witness on `(0, 1)`: the step function
`g = (Ioo 0 (1 / 4)).indicator (fun _ ↦ 2)` satisfies `⨍ x in Ioo 0 1, g x = 1 / 2 ≤ 1`, and its
rising-sun stopping family at threshold `1` is nonempty, omits the full interval `Ioo 0 1`, and has
total measure at most `1 / 2`. -/
theorem exists_nonempty_risingSun_subintervals_Ioo_zero_one :
    let g : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (2 : ℝ))
    IntegrableOn g (Ioo 0 1) volume ∧
      ⨍ x in Ioo (0 : ℝ) 1, g x = 1 / 2 ∧
      ∃ S : Set (Set ℝ),
        S.Nonempty ∧
        Ioo (0 : ℝ) 1 ∉ S ∧
        S.Countable ∧
        S.PairwiseDisjoint id ∧
        (∀ J ∈ S, IsBoundedInterval J ∧ J ⊆ Ioo 0 1 ∧ IsOpen J ∧ ⨍ x in J, g x = 1) ∧
        (∀ᵐ x ∂volume.restrict (Ioo 0 1 \ ⋃₀ S), g x ≤ 1) ∧
        volume.real (⋃₀ S) ≤ 1 / 2 := by
  let g : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (2 : ℝ))
  have hI : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hg_int : IntegrableOn g (Ioo 0 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Ioo
  have hsub_quarter : Ioo (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 :=
    Ioo_subset_Ioo le_rfl (by norm_num)
  have hint_g : ∫ x in Ioo (0 : ℝ) 1, g x = 1 / 2 := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_quarter,
      setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hvol_unit : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have havg_g : ⨍ x in Ioo (0 : ℝ) 1, g x = 1 / 2 := by
    rw [setAverage_eq, hvol_unit, inv_one, one_smul, hint_g]
  obtain ⟨S, hS_count, hS_disj, hS_props, hae_comp, hae_cov⟩ :=
    exists_risingSun_subintervals hI hg_int (a := 1) (by linarith)
  have hS_ne : S.Nonempty := by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty] at hnot
    subst hnot
    have hcov_null : volume {x ∈ Ioo (0 : ℝ) 1 | 1 < g x} = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono_ae hae_cov).trans_eq (by simp))
    have hquarter_sub : Ioo (0 : ℝ) (1 / 4) ⊆ {x ∈ Ioo (0 : ℝ) 1 | 1 < g x} := by
      intro x hx
      refine ⟨hsub_quarter hx, ?_⟩
      dsimp only [g]
      rw [Set.indicator_of_mem hx]
      norm_num
    have hpos : 0 < volume (Ioo (0 : ℝ) (1 / 4)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact (hpos.trans_le ((measure_mono hquarter_sub).trans_eq hcov_null)).false
  have hS_not_full : Ioo (0 : ℝ) 1 ∉ S := by
    intro hmem
    have havg1 : ⨍ x in Ioo (0 : ℝ) 1, g x = 1 := (hS_props _ hmem).2.2.2
    linarith
  have hvol_le : volume.real (⋃₀ S) ≤ 1 / 2 := by
    have : Countable ↥S := hS_count.to_subtype
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g :=
      ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ by norm_num) x
    have hdisj_sub : Pairwise (Disjoint on (Subtype.val : ↥S → Set ℝ)) :=
      fun j₁ j₂ hne ↦ hS_disj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨_, hbound⟩ := summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage
      hI hg_int hnonneg zero_lt_one hdisj_sub
      (fun j ↦ ⟨(hS_props j.val j.property).1, (hS_props j.val j.property).2.1,
          (hS_props j.val j.property).2.2.2⟩)
    have hU_lt : volume (⋃ j : ↥S, j.val) < ∞ := by
      refine (measure_mono (iUnion_subset fun (j : ↥S) ↦
          (hS_props j.val j.property).2.1)).trans_lt ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hvol_sUnion : volume.real (⋃₀ S) = ∑' j : ↥S, volume.real j.val := by
      rw [sUnion_eq_iUnion]
      exact volumeReal_iUnion_eq_tsum (fun (j : ↥S) ↦
          (hS_props j.val j.property).2.2.1.measurableSet)
        hdisj_sub hU_lt
    linarith [hint_g, hvol_sUnion, hbound]
  exact ⟨hg_int, havg_g, S, hS_ne, hS_not_full, hS_count, hS_disj, hS_props, hae_comp, hvol_le⟩

/-- **Hypothesis Sharpness of the Rising Sun Lemma**: if `I` is a nondegenerate bounded interval,
`g : ℝ → ℝ` is integrable on `I`, and `a < ⨍ x in I, g x`, then no countable pairwise disjoint
family `S` of bounded subintervals `J ⊆ I` can satisfy both `⨍ x in J, g x = a` for all `J ∈ S`
and `g x ≤ a` almost everywhere on `I \ ⋃₀ S`. -/
theorem not_exists_risingSun_of_lt_setAverage {I : Set ℝ} (hI : IsBoundedInterval I)
    {g : ℝ → ℝ} (hg : IntegrableOn g I volume) {a : ℝ} (ha : a < ⨍ x in I, g x) :
    ¬ ∃ S : Set (Set ℝ),
      S.Countable ∧
      S.PairwiseDisjoint id ∧
      (∀ J ∈ S, IsBoundedInterval J ∧ J ⊆ I ∧ ⨍ x in J, g x = a) ∧
      (∀ᵐ x ∂volume.restrict (I \ ⋃₀ S), g x ≤ a) := by
  rintro ⟨S, hS_count, hS_disj, hS_props, hae_comp⟩
  have hle : ⨍ x in I, g x ≤ a :=
    setAverage_le_of_disjoint_setIntegral_le hI hg hS_count hS_disj
      (fun J hJ ↦ ⟨measurableSet_of_isBoundedInterval (hS_props J hJ).1, (hS_props J hJ).2.1, by
        rw [setIntegral_eq_volumeReal_mul_setAverage (hS_props J hJ).1 g, (hS_props J hJ).2.2,
          mul_comm]⟩)
      hae_comp
  linarith

end Witnesses

end MeasureTheory
