module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Dominated Tail Variation, Cutoff Characterization, and Long-Tail Auxiliary Functions

Dominated tail variation (`IsDominatedVarying`) for cumulative distribution functions with infinite
right endpoints, its implication from regular variation, the Tang / Zhou–Wang–Wang cutoff
characterization against strictly lighter-tailed distributions, and the Cline–Samorodnitsky /
Asmussen–Foss–Korshunov auxiliary function class for long-tailed and subexponential distributions.

## Main declarations

* `ProbabilityTheory.IsDominatedVarying`, `ProbabilityTheory.isDominatedVarying_iff`,
  `ProbabilityTheory.isDominatedVarying_def`, `ProbabilityTheory.IsDominatedVarying.isCdf`,
  `ProbabilityTheory.IsDominatedVarying.hasInfiniteRightEndpoint`,
  `ProbabilityTheory.IsDominatedVarying.eventually_one_sub_div_le`,
  `Asymptotics.IsRegularlyVarying.isDominatedVarying`: dominated tail variation predicate,
  projections, and derivation from regular variation.
* `ProbabilityTheory.isDominatedVarying_cdf_paretoMeasure`,
  `ProbabilityTheory.exists_isDominatedVarying`,
  `ProbabilityTheory.not_isDominatedVarying_cdf_expMeasure`,
  `ProbabilityTheory.not_isDominatedVarying_expMeasure`,
  `ProbabilityTheory.exists_not_isDominatedVarying`: Pareto and exponential witnesses.
* `ProbabilityTheory.IsDominatedVarying.exists_cutoff`,
  `ProbabilityTheory.isDominatedVarying_of_forall_exists_cutoff`,
  `ProbabilityTheory.isDominatedVarying_iff_forall_exists_cutoff`: Tang and Zhou–Wang–Wang
  cutoff characterization of dominated tail variation.
* `ProbabilityTheory.IsLongTailAuxFun`, `ProbabilityTheory.isLongTailAuxFun_iff`,
  `ProbabilityTheory.isLongTailAuxFun_def`,
  `ProbabilityTheory.isLongTailed_iff_exists_isLongTailAuxFun`,
  `ProbabilityTheory.exists_isLongTailAuxFun`,
  `ProbabilityTheory.exists_not_isLongTailAuxFun`,
  `ProbabilityTheory.isSubexponentialMeasure_iff_forall_isLongTailAuxFun`: auxiliary class
  characterizing long-tailed distributions and splitting the convolution tail of subexponential
  probability measures on `(0, ∞)`.

## References

* Zhaolei Cui, Yuebao Wang, *A Breiman's theorem for conditional dependent random vector and its
  applications to risk theory*, arXiv:2404.17404 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Dominated Tail Variation and Witnesses -/

section DominatedVariation

/-- A function `V : ℝ → ℝ` has *dominated tail variation* (`V ∈ 𝒟`) if it is a cumulative
distribution function with an infinite right endpoint such that
`limsup_{x → +∞} (1 - V (t * x)) / (1 - V x) < ∞` for every `t ∈ (0, 1)`. -/
def IsDominatedVarying (V : ℝ → ℝ) : Prop :=
  IsCdf V ∧ HasInfiniteRightEndpoint V ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ x in atTop, (1 - V (t * x)) / (1 - V x) ≤ C

/-- Characterization of `ProbabilityTheory.IsDominatedVarying`. -/
@[simp, grind =]
theorem isDominatedVarying_iff {V : ℝ → ℝ} :
    IsDominatedVarying V ↔
      IsCdf V ∧ HasInfiniteRightEndpoint V ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ x in atTop, (1 - V (t * x)) / (1 - V x) ≤ C :=
  Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.IsDominatedVarying`. -/
theorem isDominatedVarying_def (V : ℝ → ℝ) :
    IsDominatedVarying V =
      (IsCdf V ∧ HasInfiniteRightEndpoint V ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ x in atTop, (1 - V (t * x)) / (1 - V x) ≤ C) :=
  rfl

/-- Any function with dominated tail variation is a cumulative distribution function. -/
theorem IsDominatedVarying.isCdf {V : ℝ → ℝ} (hV : IsDominatedVarying V) : IsCdf V := hV.1

/-- Any function with dominated tail variation has an infinite right endpoint. -/
theorem IsDominatedVarying.hasInfiniteRightEndpoint {V : ℝ → ℝ} (hV : IsDominatedVarying V) :
    HasInfiniteRightEndpoint V := hV.2.1

/-- Eventual upper bound on the tail ratio `(1 - V (t * x)) / (1 - V x)` for `t ∈ (0, 1)`. -/
theorem IsDominatedVarying.eventually_one_sub_div_le {V : ℝ → ℝ} (hV : IsDominatedVarying V)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ᶠ x in atTop, (1 - V (t * x)) / (1 - V x) ≤ C :=
  hV.2.2 t ht

/-- Any cumulative distribution function with infinite right endpoint whose survival function is
regularly varying of index `-α` has dominated tail variation. -/
theorem _root_.Asymptotics.IsRegularlyVarying.isDominatedVarying {V : ℝ → ℝ} {α : ℝ}
    (hV : IsCdf V) (hinf : HasInfiniteRightEndpoint V)
    (hrv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - V x) (-α)) :
    IsDominatedVarying V := by
  refine isDominatedVarying_iff.mpr ⟨hV, hinf, fun t ht ↦ ⟨t ^ (-α) + 1, ?_⟩⟩
  exact ((hrv.tendsto_div ht.1).eventually (Iio_mem_nhds (lt_add_one (t ^ (-α))))).mono
    fun _ hx ↦ hx.le

/-- Every valid Pareto law `paretoMeasure x₀ α` (`x₀ > 0`, `α > 0`) has dominated tail
variation. -/
theorem isDominatedVarying_cdf_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    IsDominatedVarying (cdf (paretoMeasure x₀ α)) := by
  have hinf : HasInfiniteRightEndpoint (cdf (paretoMeasure x₀ α)) :=
    hasInfiniteRightEndpoint_cdf_paretoMeasure hx₀ hα
  have hrv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (paretoMeasure x₀ α) x) (-α) := by
    refine Asymptotics.isRegularlyVarying_iff.mpr
      ⟨Eventually.of_forall hinf.one_sub_pos, fun c hc ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max x₀ (x₀ / c))] with x hx
    have hxx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hcxx₀ : x₀ ≤ c * x := mul_comm x c ▸ (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
    have hx_pos : 0 < x := hx₀.trans_le hxx₀
    have hcx_pos : 0 < c * x := mul_pos hc hx_pos
    rw [cdf_paretoMeasure_eq hx₀ hα (c * x), cdf_paretoMeasure_eq hx₀ hα x,
      ite_eq_right (not_lt.mpr hcxx₀), ite_eq_right (not_lt.mpr hxx₀),
      sub_sub_cancel, sub_sub_cancel, div_rpow hx₀.le hcx_pos.le, div_rpow hx₀.le hx_pos.le,
      mul_rpow hc.le hx_pos.le, rpow_neg hc.le]
    field_simp [(rpow_pos_of_pos hx₀ α).ne', (rpow_pos_of_pos hc α).ne',
      (rpow_pos_of_pos hx_pos α).ne']
  exact hrv.isDominatedVarying (isCdf_cdf _) hinf

/-- Non-vacuity witness for `ProbabilityTheory.IsDominatedVarying`, realized by
`paretoMeasure 1 1`. -/
theorem exists_isDominatedVarying : ∃ V : ℝ → ℝ, IsDominatedVarying V :=
  ⟨cdf (paretoMeasure 1 1), isDominatedVarying_cdf_paretoMeasure one_pos one_pos⟩

/-- No positive-rate exponential law `expMeasure r` (`r > 0`) has dominated tail variation. -/
theorem not_isDominatedVarying_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsDominatedVarying (cdf (expMeasure r)) := fun hV ↦ by
  obtain ⟨C, hC⟩ := hV.eventually_one_sub_div_le
    (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
  have htop : Tendsto (fun x : ℝ ↦
      (1 - cdf (expMeasure r) ((1 / 2 : ℝ) * x)) / (1 - cdf (expMeasure r) x)) atTop atTop := by
    refine (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hr))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq]
    rw [cdf_expMeasure_eq hr ((1 / 2 : ℝ) * x), cdf_expMeasure_eq hr x,
      ite_eq_left (mul_nonneg (by norm_num) hx), ite_eq_left hx,
      sub_sub_cancel, sub_sub_cancel, ← exp_sub]
    congr 1; ring
  obtain ⟨x, hxC, hx_gt⟩ := (hC.and (htop.eventually (eventually_gt_atTop C))).exists
  exact lt_irrefl C (hx_gt.trans_le hxC)

/-- Negative witness for `ProbabilityTheory.IsDominatedVarying`, realized by `expMeasure 1`. -/
theorem not_isDominatedVarying_expMeasure : ¬ IsDominatedVarying (cdf (expMeasure 1)) :=
  not_isDominatedVarying_cdf_expMeasure one_pos

/-- Non-tautology witness for `ProbabilityTheory.IsDominatedVarying`. -/
theorem exists_not_isDominatedVarying : ∃ V : ℝ → ℝ, ¬ IsDominatedVarying V :=
  ⟨cdf (expMeasure 1), not_isDominatedVarying_expMeasure⟩

end DominatedVariation

/-! ### 2. Interval-Partition Helpers -/

section PartitionHelpers

private noncomputable def seqIdx (x : ℕ → ℝ) (z : ℝ) : ℕ :=
  sInf {m : ℕ | z < x (m + 1)}

private lemma seqIdx_nonempty {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop) (z : ℝ) :
    {m : ℕ | z < x (m + 1)}.Nonempty := by
  obtain ⟨m, hm⟩ := (hx_top.eventually (eventually_gt_atTop z)).exists
  rcases m with _ | m
  · obtain ⟨k, hk1, hkz⟩ := ((eventually_ge_atTop 1).and
      (hx_top.eventually (eventually_gt_atTop z))).exists
    exact ⟨k - 1, by simpa [Nat.sub_add_cancel hk1] using hkz⟩
  · exact ⟨m, hm⟩

private lemma lt_apply_seqIdx_add_one {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop) (z : ℝ) :
    z < x (seqIdx x z + 1) :=
  Nat.sInf_mem (seqIdx_nonempty hx_top z)

private lemma apply_seqIdx_le_of_pos {x : ℕ → ℝ} {z : ℝ} (hpos : 0 < seqIdx x z) :
    x (seqIdx x z) ≤ z := by
  by_contra! hlt
  have hmem : seqIdx x z - 1 ∈ {m : ℕ | z < x (m + 1)} := by
    simpa [Nat.sub_add_cancel hpos] using hlt
  have hle : seqIdx x z ≤ seqIdx x z - 1 := Nat.sInf_le hmem
  omega

private lemma apply_seqIdx_le {x : ℕ → ℝ} (hx0 : x 0 = 0) {z : ℝ} (hz : 0 ≤ z) :
    x (seqIdx x z) ≤ z := by
  rcases Nat.eq_zero_or_pos (seqIdx x z) with h0 | hpos
  · rw [h0, hx0]; exact hz
  · exact apply_seqIdx_le_of_pos hpos

private lemma seqIdx_eq_zero_of_lt {x : ℕ → ℝ} {z : ℝ} (hz : z < x 1) : seqIdx x z = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le hz)

private lemma seqIdx_eq_iff {x : ℕ → ℝ} (hx_mono : Monotone x)
    (hx_top : Tendsto x atTop atTop) {z : ℝ} {k : ℕ} :
    seqIdx x z = k ↔ (k = 0 ∨ x k ≤ z) ∧ z < x (k + 1) := by
  constructor
  · rintro rfl
    refine ⟨?_, lt_apply_seqIdx_add_one hx_top z⟩
    rcases Nat.eq_zero_or_pos (seqIdx x z) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (apply_seqIdx_le_of_pos hpos)
  · rintro ⟨hk0, hlt⟩
    refine le_antisymm (Nat.sInf_le hlt) ?_
    by_contra! hlt_idx
    have hle : seqIdx x z + 1 ≤ k := hlt_idx
    rcases hk0 with rfl | hxk
    · omega
    · exact (lt_apply_seqIdx_add_one hx_top z).not_ge ((hx_mono hle).trans hxk)

private lemma le_seqIdx_of_le {x : ℕ → ℝ} (hx_mono : Monotone x)
    (hx_top : Tendsto x atTop atTop) {z : ℝ} {k : ℕ} (hk : x k ≤ z) : k ≤ seqIdx x z := by
  by_contra! hlt
  exact (lt_apply_seqIdx_add_one hx_top z).not_ge ((hx_mono hlt).trans hk)

private lemma seqIdx_mono {x : ℕ → ℝ} (hx_top : Tendsto x atTop atTop) : Monotone (seqIdx x) :=
  fun _ b hab ↦ Nat.sInf_le (hab.trans_lt (lt_apply_seqIdx_add_one hx_top b))

private lemma monotoneOn_Ici_of_Icc {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx_mono : Monotone x)
    (hx_top : Tendsto x atTop atTop) {f : ℝ → ℝ}
    (hstep : ∀ k : ℕ, MonotoneOn f (Icc (x k) (x (k + 1)))) :
    MonotoneOn f (Ici (0 : ℝ)) := by
  have hIcc : ∀ N : ℕ, MonotoneOn f (Icc (x 0) (x N)) := fun N ↦ by
    induction N with
    | zero =>
      intro a ha b hb _
      have ha' : a = x 0 := le_antisymm ha.2 ha.1
      have hb' : b = x 0 := le_antisymm hb.2 hb.1
      rw [ha', hb']
    | succ N ih =>
      intro a ha b hb hab
      rcases le_or_gt b (x N) with hbN | hNb
      · exact ih ⟨ha.1, hab.trans hbN⟩ ⟨hb.1, hbN⟩ hab
      · rcases le_or_gt (x N) a with hNa | haN
        · exact hstep N ⟨hNa, ha.2⟩ ⟨hNa.trans hab, hb.2⟩ hab
        · exact (ih ⟨ha.1, haN.le⟩ ⟨hx_mono (Nat.zero_le N), le_rfl⟩ haN.le).trans
            (hstep N ⟨le_rfl, hx_mono (Nat.le_succ N)⟩ ⟨hNb.le, hb.2⟩ hNb.le)
  intro a ha b hb hab
  obtain ⟨N, hN⟩ := (hx_top.eventually (eventually_ge_atTop b)).exists
  exact hIcc N ⟨hx0 ▸ ha, hab.trans hN⟩ ⟨hx0 ▸ hb, hN⟩ hab

private lemma antitoneOn_Ici_of_Icc {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx_mono : Monotone x)
    (hx_top : Tendsto x atTop atTop) {f : ℝ → ℝ}
    (hstep : ∀ k : ℕ, AntitoneOn f (Icc (x k) (x (k + 1)))) :
    AntitoneOn f (Ici (0 : ℝ)) := by
  have hIcc : ∀ N : ℕ, AntitoneOn f (Icc (x 0) (x N)) := fun N ↦ by
    induction N with
    | zero =>
      intro a ha b hb _
      have ha' : a = x 0 := le_antisymm ha.2 ha.1
      have hb' : b = x 0 := le_antisymm hb.2 hb.1
      rw [ha', hb']
    | succ N ih =>
      intro a ha b hb hab
      rcases le_or_gt b (x N) with hbN | hNb
      · exact ih ⟨ha.1, hab.trans hbN⟩ ⟨hb.1, hbN⟩ hab
      · rcases le_or_gt (x N) a with hNa | haN
        · exact hstep N ⟨hNa, ha.2⟩ ⟨hNa.trans hab, hb.2⟩ hab
        · exact (hstep N ⟨le_rfl, hx_mono (Nat.le_succ N)⟩ ⟨hNb.le, hb.2⟩ hNb.le).trans
            (ih ⟨ha.1, haN.le⟩ ⟨hx_mono (Nat.zero_le N), le_rfl⟩ haN.le)
  intro a ha b hb hab
  obtain ⟨N, hN⟩ := (hx_top.eventually (eventually_ge_atTop b)).exists
  exact hIcc N ⟨hx0 ▸ ha, hab.trans hN⟩ ⟨hx0 ▸ hb, hN⟩ hab

private lemma antitoneOn_Ioi_of_Ioc_Icc {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx_strict : StrictMono x)
    (hx_top : Tendsto x atTop atTop) {f : ℝ → ℝ}
    (h0 : AntitoneOn f (Ioc (x 0) (x 1)))
    (hstep : ∀ k : ℕ, 1 ≤ k → AntitoneOn f (Icc (x k) (x (k + 1)))) :
    AntitoneOn f (Ioi (0 : ℝ)) := by
  have hIoc : ∀ N : ℕ, 1 ≤ N → AntitoneOn f (Ioc (x 0) (x N)) := fun N hN ↦ by
    induction N, hN using Nat.le_induction with
    | base => exact h0
    | succ N hN1 ih =>
      intro a ha b hb hab
      rcases le_or_gt b (x N) with hbN | hNb
      · exact ih ⟨ha.1, hab.trans hbN⟩ ⟨hb.1, hbN⟩ hab
      · rcases le_or_gt (x N) a with hNa | haN
        · exact hstep N hN1 ⟨hNa, ha.2⟩ ⟨hNa.trans hab, hb.2⟩ hab
        · have hx0N : x 0 < x N := hx_strict (Nat.pos_of_ne_zero (by omega))
          exact (hstep N hN1 ⟨le_rfl, hx_strict.monotone (Nat.le_succ N)⟩
            ⟨hNb.le, hb.2⟩ hNb.le).trans (ih ⟨ha.1, haN.le⟩ ⟨hx0N, le_rfl⟩ haN.le)
  intro a ha b hb hab
  obtain ⟨N, hN1, hNb⟩ :=
    ((eventually_ge_atTop 1).and (hx_top.eventually (eventually_ge_atTop b))).exists
  exact hIoc N hN1 ⟨hx0 ▸ ha, hab.trans hNb⟩ ⟨hx0 ▸ hb, hNb⟩ hab

end PartitionHelpers

/-! ### 3. Tang and Zhou–Wang–Wang Cutoff Characterization -/

section CutoffCharacterization

/-- **Tang / Zhou–Wang–Wang cutoff existence**: if `V` has dominated tail variation and `U` is a
CDF with a strictly lighter tail than `V`, there exists a positive antitone cutoff function
`g : ℝ → ℝ` with `g x → 0`, `x * g x` nondecreasing and diverging to `+∞`, and
`(1 - U (x * g x)) / (1 - V x) → 0`. -/
theorem IsDominatedVarying.exists_cutoff {V U : ℝ → ℝ} (hV : IsDominatedVarying V)
    (hU : IsCdf U) (hUV : HasLighterTail U V) :
    ∃ g : ℝ → ℝ, (∀ x ≥ (0 : ℝ), 0 < g x) ∧ AntitoneOn g (Set.Ici (0 : ℝ)) ∧
      Tendsto g atTop (𝓝 0) ∧ MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) ∧
      Tendsto (fun x ↦ x * g x) atTop atTop ∧
      Tendsto (fun x ↦ (1 - U (x * g x)) / (1 - V x)) atTop (𝓝 0) := by
  classical
  let m : ℕ → ℝ := fun k ↦ max (k : ℝ) 1 + 1
  have hm_ge2 (k : ℕ) : (2 : ℝ) ≤ m k := by
    have hk1 : (1 : ℝ) ≤ max (k : ℝ) 1 := le_max_right _ _
    dsimp only [m]; linarith
  have hm_mem (k : ℕ) : 1 / m k ∈ Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr (by linarith [hm_ge2 k]), (div_lt_one (by linarith [hm_ge2 k])).mpr
      (by linarith [hm_ge2 k])⟩
  have hCY : ∀ k : ℕ, ∃ C Y : ℝ, 1 ≤ C ∧
      ∀ z ≥ Y, (1 - V (z / m k)) / (1 - V z) ≤ C := fun k ↦ by
    obtain ⟨C, hC⟩ := hV.eventually_one_sub_div_le (hm_mem k)
    obtain ⟨Y, hY⟩ := eventually_atTop.mp hC
    refine ⟨C, Y, ?_, fun z hz ↦ ?_⟩
    · have hz0 : 0 ≤ max Y 0 := le_max_right Y 0
      have hdiv_le : 1 / m k * max Y 0 ≤ max Y 0 := by
        rw [one_div_mul_eq_div]
        exact div_le_self hz0 (by linarith [hm_ge2 k])
      have h1V_pos : 0 < 1 - V (max Y 0) := hV.hasInfiniteRightEndpoint.one_sub_pos _
      have hge1 : 1 ≤ (1 - V (1 / m k * max Y 0)) / (1 - V (max Y 0)) :=
        (one_le_div h1V_pos).mpr (by linarith [hV.isCdf.monotone hdiv_le])
      exact hge1.trans (hY (max Y 0) (le_max_left Y 0))
    · simpa [one_div, div_eq_inv_mul] using hY z hz
  choose C Y hC_ge1 hY_bound using hCY
  have hX_ex : ∀ k : ℕ, ∃ X : ℝ,
      ∀ y ≥ X, (1 - U y) / (1 - V y) ≤ 1 / (max (k : ℝ) 1 * C k) := fun k ↦ by
    have hk1 : (0 : ℝ) < max (k : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hpos : 0 < 1 / (max (k : ℝ) 1 * C k) := by positivity [hC_ge1 k]
    exact eventually_atTop.mp ((hasLighterTail_iff.mp hUV).2.eventually (Iio_mem_nhds hpos)) |>.imp
      fun X hX y hy ↦ (hX y hy).le
  choose X hX_bound using hX_ex
  let M : ℕ → ℝ := fun k ↦ max 0 (max (X k) (Y k))
  let x : ℕ → ℝ := Nat.rec 0 fun k xk ↦
    max (2 * xk) (max (max 1 (((k : ℝ) + 1) ^ 2)) (m (k + 1) * M (k + 1)))
  have hx0 : x 0 = 0 := rfl
  have hx_succ (k : ℕ) : x (k + 1) =
      max (2 * x k) (max (max 1 (((k : ℝ) + 1) ^ 2)) (m (k + 1) * M (k + 1))) := rfl
  have hx_ge1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ x k := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ j =>
      exact (le_max_left 1 _).trans ((le_max_left _ _).trans ((hx_succ j) ▸ le_max_right _ _))
  have hx_nonneg : ∀ k : ℕ, 0 ≤ x k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ j => exact zero_le_one.trans (hx_ge1 (j + 1) (Nat.succ_pos j))
  have hx_dbl (k : ℕ) : 2 * x k ≤ x (k + 1) := (hx_succ k) ▸ le_max_left _ _
  have hx_sq (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ x (k + 1) :=
    (le_max_right 1 _).trans ((le_max_left _ _).trans ((hx_succ k) ▸ le_max_right _ _))
  have hx_M (k : ℕ) : m (k + 1) * M (k + 1) ≤ x (k + 1) :=
    (le_max_right _ _).trans ((hx_succ k) ▸ le_max_right _ _)
  have hx_strict : StrictMono x := strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => exact hx0 ▸ zero_lt_one.trans_le (hx_ge1 1 le_rfl)
    | succ j =>
      have hpos : 0 < x (j + 1) := zero_lt_one.trans_le (hx_ge1 (j + 1) (Nat.succ_pos j))
      linarith [hx_dbl (j + 1)]
  have hx_top : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      cases k with
      | zero => simp [hx0]
      | succ j =>
        have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hsq : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
        push_cast; exact hsq.trans (hx_sq j)) tendsto_natCast_atTop_atTop
  let g : ℝ → ℝ := fun z ↦
    if seqIdx x z = 0 then 1
    else max (1 / ((seqIdx x z : ℝ) + 1)) (x (seqIdx x z) / ((seqIdx x z : ℝ) * z))
  have hg_zero : ∀ z ∈ Icc (x 0) (x 1), g z = 1 := fun z hz ↦ by
    dsimp only [g]
    rcases lt_or_eq_of_le hz.2 with hlt | rfl
    · exact ite_eq_left (seqIdx_eq_zero_of_lt hlt)
    · have h1 : seqIdx x (x 1) = 1 :=
        (seqIdx_eq_iff hx_strict.monotone hx_top).mpr ⟨Or.inr le_rfl, hx_strict Nat.one_lt_two⟩
      rw [h1]; norm_num
      have hx1_pos : 0 < x 1 := zero_lt_one.trans_le (hx_ge1 1 le_rfl)
      rw [div_self hx1_pos.ne']; norm_num
  have hg_step : ∀ k : ℕ, 1 ≤ k → ∀ z ∈ Icc (x k) (x (k + 1)),
      g z = max (1 / ((k : ℝ) + 1)) (x k / ((k : ℝ) * z)) := fun k hk z hz ↦ by
    dsimp only [g]
    rcases lt_or_eq_of_le hz.2 with hlt | rfl
    · have hid : seqIdx x z = k := (seqIdx_eq_iff hx_strict.monotone hx_top).mpr ⟨Or.inr hz.1, hlt⟩
      rw [ite_eq_right (hid ▸ (by omega)), hid]
    · have hid : seqIdx x (x (k + 1)) = k + 1 :=
        (seqIdx_eq_iff hx_strict.monotone hx_top).mpr
          ⟨Or.inr le_rfl, hx_strict (Nat.lt_succ_self (k + 1))⟩
      have hx_pos : 0 < x (k + 1) := zero_lt_one.trans_le (hx_ge1 (k + 1) (Nat.succ_pos k))
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv_self : x (k + 1) / (((k + 1 : ℕ) : ℝ) * x (k + 1)) = 1 / ((k : ℝ) + 1) := by
        push_cast; field_simp [hk1_pos.ne', hx_pos.ne']
      have h_lhs : max (1 / (((k + 1 : ℕ) : ℝ) + 1))
          (x (k + 1) / (((k + 1 : ℕ) : ℝ) * x (k + 1))) = 1 / ((k : ℝ) + 1) := by
        rw [hdiv_self, max_eq_right]
        push_cast; exact one_div_le_one_div_of_le hk1_pos (by linarith)
      have h_rhs_le : x k / ((k : ℝ) * x (k + 1)) ≤ 1 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (mul_pos hk_pos hx_pos) hk1_pos, one_mul]
        have hk2 : (k : ℝ) + 1 ≤ 2 * k := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        calc x k * ((k : ℝ) + 1) ≤ x k * (2 * k) :=
              mul_le_mul_of_nonneg_left hk2 (hx_nonneg k)
          _ = k * (2 * x k) := by ring
          _ ≤ k * x (k + 1) := mul_le_mul_of_nonneg_left (hx_dbl k) hk_pos.le
      have hne : seqIdx x (x (k + 1)) ≠ 0 := by rw [hid]; exact Nat.succ_ne_zero k
      rw [ite_eq_right hne, hid, h_lhs]
      exact (max_eq_left h_rhs_le).symm
  have hg_antitone : AntitoneOn g (Ici (0 : ℝ)) :=
    antitoneOn_Ici_of_Icc hx0 hx_strict.monotone hx_top fun k a ha b hb hab ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hg_zero a ha, hg_zero b hb]
      · rw [hg_step k hk a ha, hg_step k hk b hb]
        have ha_pos : 0 < a := (zero_lt_one.trans_le (hx_ge1 k hk)).trans_le ha.1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        exact max_le_max le_rfl (div_le_div_of_nonneg_left (hx_nonneg k) (mul_pos hk_pos ha_pos)
          (mul_le_mul_of_nonneg_left hab hk_pos.le))
  have hmul_monotone : MonotoneOn (fun z ↦ z * g z) (Ici (0 : ℝ)) :=
    monotoneOn_Ici_of_Icc hx0 hx_strict.monotone hx_top fun k a ha b hb hab ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hg_zero a ha, hg_zero b hb, mul_one, mul_one]; exact hab
      · rw [hg_step k hk a ha, hg_step k hk b hb]
        have ha_pos : 0 < a := (zero_lt_one.trans_le (hx_ge1 k hk)).trans_le ha.1
        have hb_pos : 0 < b := ha_pos.trans_le hab
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have h_eq (z : ℝ) (hz : 0 < z) :
            z * max (1 / ((k : ℝ) + 1)) (x k / ((k : ℝ) * z)) =
              max (z / ((k : ℝ) + 1)) (x k / (k : ℝ)) := by
          rw [mul_max_of_nonneg _ _ hz.le, mul_one_div,
            show z * (x k / ((k : ℝ) * z)) = x k / (k : ℝ) by field_simp [hk_pos.ne', hz.ne']]
        rw [h_eq a ha_pos, h_eq b hb_pos]
        exact max_le_max (div_le_div_of_nonneg_right hab (by positivity)) le_rfl
  have hg_pos : ∀ z ≥ (0 : ℝ), 0 < g z := fun z _ ↦ by
    dsimp only [g]
    split_ifs with h0
    · exact zero_lt_one
    · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hg_at_x : ∀ k : ℕ, 1 ≤ k → g (x k) = 1 / (k : ℝ) := fun k hk ↦ by
    rw [hg_step k hk (x k) ⟨le_rfl, (hx_strict (Nat.lt_succ_self k)).le⟩]
    have hx_pos : 0 < x k := zero_lt_one.trans_le (hx_ge1 k hk)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [show x k / ((k : ℝ) * x k) = 1 / (k : ℝ) by field_simp [hk_pos.ne', hx_pos.ne']]
    exact max_eq_right (one_div_le_one_div_of_le hk_pos (by linarith))
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk1, hk_eps⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / (k : ℝ) < ε := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N + 1, Nat.le_add_left 1 N, by simpa using hN⟩
    refine eventually_atTop.mpr ⟨x k, fun z hz ↦ ?_⟩
    have hz0 : 0 ≤ z := (hx_nonneg k).trans hz
    have hle := hg_antitone (hx_nonneg k) hz0 hz
    rw [hg_at_x k hk1] at hle
    rw [Real.dist_eq, sub_zero, abs_of_pos (hg_pos z hz0)]
    exact hle.trans_lt hk_eps
  have hmul_lim : Tendsto (fun z ↦ z * g z) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    let k : ℕ := max 1 ⌈B⌉₊
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hB : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
    refine eventually_atTop.mpr ⟨x k, fun z hz ↦ ?_⟩
    have hmono := hmul_monotone (hx_nonneg k) ((hx_nonneg k).trans hz) hz
    have hxk_ge : (k : ℝ) ≤ x k * g (x k) := by
      rw [hg_at_x k hk1, mul_one_div]
      rcases k with _ | j
      · omega
      · have hsq : ((j : ℝ) + 1) ^ 2 ≤ x (j + 1) := hx_sq j
        rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity)]
        linarith
    exact hB.trans (hxk_ge.trans hmono)
  have hratio_lim : Tendsto (fun z ↦ (1 - U (z * g z)) / (1 - V z)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let k₀ : ℕ := N + 1
    have hk₀_eps : 1 / (k₀ : ℝ) < ε := by simpa [k₀] using hN
    refine eventually_atTop.mpr ⟨x k₀, fun z hz ↦ ?_⟩
    have hk₀_le : k₀ ≤ seqIdx x z := le_seqIdx_of_le hx_strict.monotone hx_top hz
    set k : ℕ := seqIdx x z
    have hk1 : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le N)).trans hk₀_le
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hxk_le : x k ≤ z := apply_seqIdx_le hx0 ((hx_nonneg k₀).trans hz)
    have hzx_lt : z < x (k + 1) := lt_apply_seqIdx_add_one hx_top z
    have hg_eq := hg_step k hk1 z ⟨hxk_le, hzx_lt.le⟩
    have hz_pos : 0 < z := (zero_lt_one.trans_le (hx_ge1 k hk1)).trans_le hxk_le
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hm_eq : m k = (k : ℝ) + 1 := by dsimp only [m]; rw [max_eq_left hk1R]
    have hzg_ge : z / m k ≤ z * g z := by
      rw [hm_eq, hg_eq, mul_max_of_nonneg _ _ hz_pos.le, mul_one_div]
      exact le_max_left _ _
    have hxk_M : m k * M k ≤ x k := by
      rcases k with _ | j
      · omega
      · exact hx_M j
    have hX_le : X k ≤ z / m k := by
      have hm_pos : 0 < m k := by linarith [hm_ge2 k]
      have hMX : M k ≤ z / m k := (le_div_iff₀ hm_pos).mpr (by
        linarith [hxk_M.trans hxk_le, mul_comm (m k) (M k)])
      exact ((le_max_left (X k) (Y k)).trans (le_max_right 0 _)).trans hMX
    have hY_le : Y k ≤ z := by
      have hM_nn : 0 ≤ M k := le_max_left 0 _
      have h1_le : M k ≤ m k * M k := le_mul_of_one_le_left hM_nn (by linarith [hm_ge2 k])
      exact ((le_max_right (X k) (Y k)).trans (le_max_right 0 _)).trans
        ((h1_le.trans hxk_M).trans hxk_le)
    have h1V_z : 0 < 1 - V z := hV.hasInfiniteRightEndpoint.one_sub_pos z
    have h1V_zm : 0 < 1 - V (z / m k) := hV.hasInfiniteRightEndpoint.one_sub_pos (z / m k)
    have h1U_nn : 0 ≤ 1 - U (z * g z) := sub_nonneg.mpr (hU.le_one _)
    have h1U_le : 1 - U (z * g z) ≤ 1 - U (z / m k) := sub_le_sub_left (hU.monotone hzg_ge) 1
    have hU_rat : (1 - U (z / m k)) / (1 - V (z / m k)) ≤ 1 / ((k : ℝ) * C k) := by
      simpa only [max_eq_left hk1R] using hX_bound k (z / m k) hX_le
    have hV_rat : (1 - V (z / m k)) / (1 - V z) ≤ C k := hY_bound k z hY_le
    have hprod : (1 - U (z * g z)) / (1 - V z) ≤ 1 / (k : ℝ) := calc
      (1 - U (z * g z)) / (1 - V z)
          ≤ (1 - U (z / m k)) / (1 - V z) := div_le_div_of_nonneg_right h1U_le h1V_z.le
      _ = ((1 - U (z / m k)) / (1 - V (z / m k))) * ((1 - V (z / m k)) / (1 - V z)) := by
          field_simp [h1V_zm.ne', h1V_z.ne']
      _ ≤ (1 / ((k : ℝ) * C k)) * C k :=
          mul_le_mul hU_rat hV_rat (div_nonneg h1V_zm.le h1V_z.le) (by positivity [hC_ge1 k])
      _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne', (zero_lt_one.trans_le (hC_ge1 k)).ne']
    have hk_le_k₀ : 1 / (k : ℝ) ≤ 1 / (k₀ : ℝ) :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k₀) (by exact_mod_cast hk₀_le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h1U_nn h1V_z.le)]
    exact (hprod.trans hk_le_k₀).trans_lt hk₀_eps
  exact ⟨g, hg_pos, hg_antitone, hg_lim, hmul_monotone, hmul_lim, hratio_lim⟩

/-- **Tang / Zhou–Wang–Wang cutoff sufficiency**: if a CDF `V` with infinite right endpoint
admits a vanishing cutoff `g` for every strictly lighter-tailed CDF `U`, then `V` has dominated
tail variation. -/
theorem isDominatedVarying_of_forall_exists_cutoff {V : ℝ → ℝ} (hV : IsCdf V)
    (hinf : HasInfiniteRightEndpoint V)
    (hcut : ∀ U : ℝ → ℝ, IsCdf U → HasLighterTail U V →
      ∃ g : ℝ → ℝ, (∀ x ≥ (0 : ℝ), 0 < g x) ∧ AntitoneOn g (Set.Ici (0 : ℝ)) ∧
        Tendsto g atTop (𝓝 0) ∧ MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) ∧
        Tendsto (fun x ↦ x * g x) atTop atTop ∧
        Tendsto (fun x ↦ (1 - U (x * g x)) / (1 - V x)) atTop (𝓝 0)) :
    IsDominatedVarying V := by
  by_contra hnot
  have hnot' : ¬ ∀ t ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ x in atTop, (1 - V (t * x)) / (1 - V x) ≤ C :=
    fun h ↦ hnot (isDominatedVarying_iff.mpr ⟨hV, hinf, h⟩)
  push Not at hnot'
  obtain ⟨t, ht, hbad⟩ := hnot'
  have ht_pos : 0 < t := ht.1
  have ht_lt1 : t < 1 := ht.2
  have hex : ∀ (n : ℕ) (M : ℝ), ∃ z : ℝ, M ≤ z ∧
      ((n : ℝ) + 1) ^ 2 < (1 - V (t * z)) / (1 - V z) := fun n M ↦
    ((hbad (((n : ℝ) + 1) ^ 2)).and_eventually (eventually_ge_atTop M)).exists.imp
      fun _ ⟨hz_gt, hz_ge⟩ ↦ ⟨hz_ge, hz_gt⟩
  let y : ℕ → ℝ := Nat.rec (Classical.choose (hex 0 1)) fun n yn ↦
    Classical.choose (hex (n + 1) (max (yn / t + 1) ((n : ℝ) + 2)))
  have hy0 : y 0 = Classical.choose (hex 0 1) := rfl
  have hy_succ (j : ℕ) :
      y (j + 1) = Classical.choose (hex (j + 1) (max (y j / t + 1) ((j : ℝ) + 2))) := rfl
  have hy_spec : ∀ n : ℕ, 1 ≤ y n ∧ ((n : ℝ) + 1) ^ 2 < (1 - V (t * y n)) / (1 - V (y n)) := by
    intro n; cases n with
    | zero =>
      have hs := Classical.choose_spec (hex 0 1)
      rw [← hy0] at hs
      simpa using hs
    | succ j =>
      have hs := Classical.choose_spec (hex (j + 1) (max (y j / t + 1) ((j : ℝ) + 2)))
      rw [← hy_succ j] at hs
      refine ⟨(by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ (j : ℝ) + 2).trans
        ((le_max_right _ _).trans hs.1), ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using hs.2
  have hy_step (n : ℕ) : y n / t + 1 ≤ y (n + 1) := by
    have hs := Classical.choose_spec (hex (n + 1) (max (y n / t + 1) ((n : ℝ) + 2)))
    rw [← hy_succ n] at hs
    exact (le_max_left _ _).trans hs.1
  have hy_top : Tendsto y atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    cases n with
    | zero => exact (Nat.cast_zero (R := ℝ)).symm ▸ zero_le_one.trans (hy_spec 0).1
    | succ j =>
      have hs := Classical.choose_spec (hex (j + 1) (max (y j / t + 1) ((j : ℝ) + 2)))
      rw [← hy_succ j] at hs
      exact (by push_cast; linarith : ((j + 1 : ℕ) : ℝ) ≤ (j : ℝ) + 2).trans
        ((le_max_right _ _).trans hs.1)
  let a : ℕ → ℝ := fun n ↦ t * y n
  have ha_lt (n : ℕ) : y n < a (n + 1) := by
    have h1 := (div_le_iff₀ ht_pos).mp (by linarith [hy_step n] : y n / t ≤ y (n + 1) - 1)
    dsimp only [a]; linarith
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ by
    have h0 : 0 < y n := zero_lt_one.trans_le (hy_spec n).1
    calc a n = t * y n := rfl
      _ < 1 * y n := mul_lt_mul_of_pos_right ht_lt1 h0
      _ = y n := one_mul _
      _ < a (n + 1) := ha_lt n
  have ha_top : Tendsto a atTop atTop := hy_top.const_mul_atTop ht_pos
  let S : ℝ → ℝ := fun x ↦
    if seqIdx a x = 0 then 1 else (1 / ((seqIdx a x : ℝ) + 1)) * (1 - V x)
  let U : ℝ → ℝ := fun x ↦ 1 - S x
  have hS_anti : Antitone S := fun x₁ x₂ hx₁₂ ↦ by
    have hidx : seqIdx a x₁ ≤ seqIdx a x₂ := seqIdx_mono ha_top hx₁₂
    dsimp only [S]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · omega
    · have hfrac : 1 / ((seqIdx a x₂ : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      exact (mul_le_of_le_one_left (sub_nonneg.mpr (hV.le_one _)) hfrac).trans
        (by linarith [hV.nonneg x₂])
    · refine mul_le_mul ?_ (sub_le_sub_left (hV.monotone hx₁₂) 1)
        (sub_nonneg.mpr (hV.le_one _)) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hidx)
  have hU_mono : Monotone U := fun _ _ h ↦ sub_le_sub_left (hS_anti h) 1
  have hU_rcont : ∀ x : ℝ, ContinuousWithinAt U (Ici x) x := fun x ↦ by
    set k : ℕ := seqIdx a x
    have hxk_lt : x < a (k + 1) := lt_apply_seqIdx_add_one ha_top x
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxk_lt)] with z hz
        dsimp only [U, S]; rw [hk0] at hz; rw [ite_eq_left (seqIdx_eq_zero_of_lt hz), sub_self]
      · dsimp only [U, S]; rw [ite_eq_left hk0, sub_self]
    · have hax_le : a k ≤ x := apply_seqIdx_le_of_pos hk_pos
      have hrc : ContinuousWithinAt (fun z ↦ 1 - (1 / ((k : ℝ) + 1)) * (1 - V z)) (Ici x) x :=
        continuousWithinAt_const.sub (continuousWithinAt_const.mul
          (continuousWithinAt_const.sub (hV.continuousWithinAt_Ici x)))
      refine hrc.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxk_lt))] with z ⟨hz_ge, hz_lt⟩
        have hid : seqIdx a z = k :=
          (seqIdx_eq_iff ha_strict.monotone ha_top).mpr ⟨Or.inr (hax_le.trans hz_ge), hz_lt⟩
        dsimp only [U, S]; rw [ite_eq_right (hid ▸ hk_pos.ne'), hid]
      · dsimp only [U, S]; rw [ite_eq_right hk_pos.ne']
  have hU_bot : Tendsto U atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (a 1)).mono fun z hz ↦ by
      dsimp only [U, S]; rw [ite_eq_left (seqIdx_eq_zero_of_lt hz), sub_self])
  have hS_top : Tendsto S atTop (𝓝 0) := by
    have hV1 : Tendsto (fun x ↦ 1 - V x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hV.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV1
      (Eventually.of_forall fun z ↦ by
        dsimp only [S]; split_ifs
        · exact zero_le_one
        · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hV.le_one _)))
      ((eventually_ge_atTop (a 1)).mono fun z hz ↦ by
        have hk1 : 1 ≤ seqIdx a z := le_seqIdx_of_le ha_strict.monotone ha_top hz
        dsimp only [S]; rw [ite_eq_right (by omega)]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (hV.le_one _))
          (div_le_one_of_le₀ (by linarith) (by positivity)))
  have hU_top : Tendsto U atTop (𝓝 1) := by
    simpa [U] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS_top
  have hU_cdf : IsCdf U := isCdf_iff.mpr ⟨hU_mono, hU_rcont, hU_bot, hU_top⟩
  have hU_lighter : HasLighterTail U V := by
    refine hasLighterTail_iff.mpr ⟨Eventually.of_forall hinf.one_sub_pos,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨a (N + 1), fun z hz ↦ ?_⟩
    have hkN : N + 1 ≤ seqIdx a z := le_seqIdx_of_le ha_strict.monotone ha_top hz
    have h1V_pos : 0 < 1 - V z := hinf.one_sub_pos z
    have hU_eq : 1 - U z = (1 / ((seqIdx a z : ℝ) + 1)) * (1 - V z) := by
      dsimp only [U, S]; rw [sub_sub_cancel, ite_eq_right (by omega)]
    rw [hU_eq, mul_div_cancel_right₀ _ h1V_pos.ne', Real.dist_eq, sub_zero,
      abs_of_pos (by positivity)]
    have h_den : (N : ℝ) + 1 ≤ (seqIdx a z : ℝ) + 1 := by
      exact_mod_cast Nat.le_succ_of_le hkN
    have hle : 1 / ((seqIdx a z : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h_den
    exact hle.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hN)
  obtain ⟨g, _, _, hg_lim, _, _, hUg_lim⟩ := hcut U hU_cdf hU_lighter
  obtain ⟨n, hn1, hgn, hUg_lt⟩ := ((eventually_ge_atTop 1).and
    (((hg_lim.comp hy_top).eventually (Iic_mem_nhds ht_pos)).and
      ((hUg_lim.comp hy_top).eventually (Iio_mem_nhds zero_lt_one)))).exists
  have hyn_pos : 0 < y n := zero_lt_one.trans_le (hy_spec n).1
  dsimp only [Function.comp_apply] at hgn hUg_lt
  have harg_le : y n * g (y n) ≤ a n :=
    (mul_le_mul_of_nonneg_left hgn hyn_pos.le).trans_eq (mul_comm (y n) t)
  have h1U_ge : S (a n) ≤ 1 - U (y n * g (y n)) := by
    have := hU_mono harg_le; dsimp only [U] at this ⊢; linarith
  have han_idx : seqIdx a (a n) = n :=
    (seqIdx_eq_iff ha_strict.monotone ha_top).mpr ⟨Or.inr le_rfl, ha_strict (Nat.lt_succ_self n)⟩
  have hne_an : seqIdx a (a n) ≠ 0 := by rw [han_idx]; omega
  have hS_an : S (a n) = (1 / ((n : ℝ) + 1)) * (1 - V (t * y n)) := by
    dsimp only [S]; rw [ite_eq_right hne_an, han_idx]
  have h1V_yn : 0 < 1 - V (y n) := hinf.one_sub_pos (y n)
  have hbig : (1 : ℝ) < (1 - U (y n * g (y n))) / (1 - V (y n)) := calc
    (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    _ = (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']
    _ < (1 / ((n : ℝ) + 1)) * ((1 - V (t * y n)) / (1 - V (y n))) :=
        mul_lt_mul_of_pos_left (hy_spec n).2 (by positivity)
    _ = S (a n) / (1 - V (y n)) := by rw [hS_an, mul_div_assoc]
    _ ≤ (1 - U (y n * g (y n))) / (1 - V (y n)) := div_le_div_of_nonneg_right h1U_ge h1V_yn.le
  exact lt_irrefl 1 (hbig.trans hUg_lt)

/-- **Tang / Zhou–Wang–Wang cutoff equivalence**: a CDF `V` with infinite right endpoint has
dominated tail variation if and only if every strictly lighter-tailed CDF `U` admits a vanishing
cutoff function `g`. -/
theorem isDominatedVarying_iff_forall_exists_cutoff {V : ℝ → ℝ} (hV : IsCdf V)
    (hinf : HasInfiniteRightEndpoint V) :
    IsDominatedVarying V ↔
      ∀ U : ℝ → ℝ, IsCdf U → HasLighterTail U V →
        ∃ g : ℝ → ℝ, (∀ x ≥ (0 : ℝ), 0 < g x) ∧ AntitoneOn g (Set.Ici (0 : ℝ)) ∧
          Tendsto g atTop (𝓝 0) ∧ MonotoneOn (fun x ↦ x * g x) (Set.Ici (0 : ℝ)) ∧
          Tendsto (fun x ↦ x * g x) atTop atTop ∧
          Tendsto (fun x ↦ (1 - U (x * g x)) / (1 - V x)) atTop (𝓝 0) :=
  ⟨fun hV' _ hU hUV ↦ hV'.exists_cutoff hU hUV, isDominatedVarying_of_forall_exists_cutoff hV hinf⟩

end CutoffCharacterization

/-! ### 4. Long-Tail Auxiliary Class and Subexponential Convolution Splitting -/

section LongTailAuxiliaryClass

/-- The Cline–Samorodnitsky / Asmussen–Foss–Korshunov auxiliary function class `ℋ_V`: `h : ℝ → ℝ`
is positive and nondecreasing on `[0, ∞)`, diverges to `+∞`, satisfies `h x / x` nonincreasing
on `(0, ∞)` and vanishing at `+∞`, and ensures `(1 - V (x - t)) / (1 - V x) → 1` uniformly over
`|t| ≤ h x` as `x → +∞`. -/
def IsLongTailAuxFun (V h : ℝ → ℝ) : Prop :=
  (∀ x ≥ (0 : ℝ), 0 < h x) ∧
    MonotoneOn h (Set.Ici (0 : ℝ)) ∧
    Tendsto h atTop atTop ∧
    AntitoneOn (fun x ↦ h x / x) (Set.Ioi (0 : ℝ)) ∧
    Tendsto (fun x ↦ h x / x) atTop (𝓝 0) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, ∀ t : ℝ, |t| ≤ h x →
      |(1 - V (x - t)) / (1 - V x) - 1| < ε

/-- Characterization of `ProbabilityTheory.IsLongTailAuxFun`. -/
@[simp, grind =]
theorem isLongTailAuxFun_iff {V h : ℝ → ℝ} :
    IsLongTailAuxFun V h ↔
      (∀ x ≥ (0 : ℝ), 0 < h x) ∧
        MonotoneOn h (Set.Ici (0 : ℝ)) ∧
        Tendsto h atTop atTop ∧
        AntitoneOn (fun x ↦ h x / x) (Set.Ioi (0 : ℝ)) ∧
        Tendsto (fun x ↦ h x / x) atTop (𝓝 0) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, ∀ t : ℝ, |t| ≤ h x →
          |(1 - V (x - t)) / (1 - V x) - 1| < ε :=
  Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.IsLongTailAuxFun`. -/
theorem isLongTailAuxFun_def (V h : ℝ → ℝ) :
    IsLongTailAuxFun V h =
      ((∀ x ≥ (0 : ℝ), 0 < h x) ∧
        MonotoneOn h (Set.Ici (0 : ℝ)) ∧
        Tendsto h atTop atTop ∧
        AntitoneOn (fun x ↦ h x / x) (Set.Ioi (0 : ℝ)) ∧
        Tendsto (fun x ↦ h x / x) atTop (𝓝 0) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, ∀ t : ℝ, |t| ≤ h x →
          |(1 - V (x - t)) / (1 - V x) - 1| < ε) :=
  rfl

/-- **Cline–Samorodnitsky / Asmussen–Foss–Korshunov auxiliary-function characterization**: a CDF
`V : ℝ → ℝ` is long-tailed if and only if the auxiliary class `ℋ_V` is nonempty. -/
theorem isLongTailed_iff_exists_isLongTailAuxFun {V : ℝ → ℝ} (hV : IsCdf V) :
    IsLongTailed V ↔ ∃ h : ℝ → ℝ, IsLongTailAuxFun V h := by
  constructor
  · intro hlong
    obtain ⟨_, hinf, hlong_lim⟩ := isLongTailed_iff.mp hlong
    have hlong_add : ∀ y : ℝ, Tendsto (fun x ↦ (1 - V (x + y)) / (1 - V x)) atTop (𝓝 1) :=
      (isLongTailed_iff_add.mp hlong).2.2
    have hT_ex : ∀ n : ℕ, ∃ T : ℝ, ∀ x ≥ T,
        1 - 1 / ((n : ℝ) + 2) < (1 - V (x + ((n : ℝ) + 1))) / (1 - V x) ∧
          (1 - V (x - ((n : ℝ) + 1))) / (1 - V x) < 1 + 1 / ((n : ℝ) + 2) := fun n ↦ by
      have hdel : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hadd := (hlong_add ((n : ℝ) + 1)).eventually (Ioi_mem_nhds (sub_lt_self 1 hdel))
      have hsub := (hlong_lim ((n : ℝ) + 1)).eventually
        (Iio_mem_nhds (lt_add_of_pos_right 1 hdel))
      exact eventually_atTop.mp (hadd.and hsub)
    choose T hT_bound using hT_ex
    let a : ℕ → ℝ := Nat.rec 0 fun n an ↦
      max (2 * an) (max (max 2 (((n : ℝ) + 1) ^ 2)) (T (n + 1)))
    have ha0 : a 0 = 0 := rfl
    have ha_succ (n : ℕ) :
        a (n + 1) = max (2 * a n) (max (max 2 (((n : ℝ) + 1) ^ 2)) (T (n + 1))) := rfl
    have ha_dbl (n : ℕ) : 2 * a n ≤ a (n + 1) := (ha_succ n) ▸ le_max_left _ _
    have ha_ge2 : ∀ n : ℕ, 1 ≤ n → 2 ≤ a n := fun n hn ↦ by
      cases n with
      | zero => omega
      | succ j =>
        exact (le_max_left 2 _).trans ((le_max_left _ _).trans ((ha_succ j) ▸ le_max_right _ _))
    have ha_sq : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ a n := fun n hn ↦ by
      cases n with
      | zero => omega
      | succ j =>
        push_cast
        exact (le_max_right 2 _).trans ((le_max_left _ _).trans ((ha_succ j) ▸ le_max_right _ _))
    have ha_T : ∀ n : ℕ, 1 ≤ n → T n ≤ a n := fun n hn ↦ by
      cases n with
      | zero => omega
      | succ j => exact (le_max_right _ _).trans ((ha_succ j) ▸ le_max_right _ _)
    have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ by
      cases n with
      | zero => exact ha0 ▸ (by norm_num : (0 : ℝ) < 2).trans_le (ha_ge2 1 le_rfl)
      | succ j =>
        have hpos : 0 < a (j + 1) :=
          (by norm_num : (0 : ℝ) < 2).trans_le (ha_ge2 (j + 1) (Nat.succ_pos j))
        linarith [ha_dbl (j + 1)]
    have ha_top : Tendsto a atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by
        cases n with
        | zero => simp [ha0]
        | succ j =>
          have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have hsq : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
          exact hsq.trans (ha_sq (j + 1) (Nat.succ_pos j)))
        tendsto_natCast_atTop_atTop
    let h : ℝ → ℝ := fun x ↦
      if seqIdx a x = 0 then 1
      else (seqIdx a x : ℝ) + (x - a (seqIdx a x)) / (a (seqIdx a x + 1) - a (seqIdx a x))
    have hh_zero : ∀ x ∈ Icc (a 0) (a 1), h x = 1 := fun x hx ↦ by
      dsimp only [h]
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · exact ite_eq_left (seqIdx_eq_zero_of_lt hlt)
      · have hid : seqIdx a (a 1) = 1 :=
          (seqIdx_eq_iff ha_strict.monotone ha_top).mpr ⟨Or.inr le_rfl, ha_strict Nat.one_lt_two⟩
        have hne : seqIdx a (a 1) ≠ 0 := by rw [hid]; exact one_ne_zero
        rw [ite_eq_right hne, hid]; norm_num
    have hh_step : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Icc (a k) (a (k + 1)),
        h x = (k : ℝ) + (x - a k) / (a (k + 1) - a k) := fun k hk x hx ↦ by
      dsimp only [h]
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · have hid : seqIdx a x = k :=
          (seqIdx_eq_iff ha_strict.monotone ha_top).mpr ⟨Or.inr hx.1, hlt⟩
        rw [ite_eq_right (hid ▸ (by omega)), hid]
      · have hid : seqIdx a (a (k + 1)) = k + 1 :=
          (seqIdx_eq_iff ha_strict.monotone ha_top).mpr
            ⟨Or.inr le_rfl, ha_strict (Nat.lt_succ_self (k + 1))⟩
        have hd_pos : 0 < a (k + 1) - a k := sub_pos.mpr (ha_strict (Nat.lt_succ_self k))
        have hne : seqIdx a (a (k + 1)) ≠ 0 := by rw [hid]; exact Nat.succ_ne_zero k
        rw [ite_eq_right hne, hid, sub_self, zero_div, add_zero,
          div_self hd_pos.ne', Nat.cast_add, Nat.cast_one]
    have hh_mono : MonotoneOn h (Ici (0 : ℝ)) :=
      monotoneOn_Ici_of_Icc ha0 ha_strict.monotone ha_top fun k x hx y hy hxy ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [hh_zero x hx, hh_zero y hy]
        · rw [hh_step k hk x hx, hh_step k hk y hy]
          have hd : 0 < a (k + 1) - a k := sub_pos.mpr (ha_strict (Nat.lt_succ_self k))
          exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hd.le)
    have hh_pos : ∀ x ≥ (0 : ℝ), 0 < h x := fun x hx ↦
      zero_lt_one.trans_le ((hh_zero 0 ⟨ha0.le, ha0 ▸ (by norm_num : (0 : ℝ) < 2).trans_le
        (ha_ge2 1 le_rfl) |>.le⟩) ▸ hh_mono le_rfl hx hx)
    have hh_at_a : ∀ k : ℕ, 1 ≤ k → h (a k) = k := fun k hk ↦ by
      rw [hh_step k hk (a k) ⟨le_rfl, (ha_strict (Nat.lt_succ_self k)).le⟩, sub_self, zero_div,
        add_zero]
    have hh_top : Tendsto h atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      let k : ℕ := max 1 ⌈B⌉₊
      have hk1 : 1 ≤ k := le_max_left _ _
      have hB : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
      refine eventually_atTop.mpr ⟨a k, fun x hx ↦ ?_⟩
      have ha_nn : 0 ≤ a k := (by norm_num : (0 : ℝ) ≤ 2).trans (ha_ge2 k hk1)
      exact hB.trans ((hh_at_a k hk1) ▸ hh_mono ha_nn (ha_nn.trans hx) hx)
    have hdiv_anti : AntitoneOn (fun x ↦ h x / x) (Ioi (0 : ℝ)) := by
      refine antitoneOn_Ioi_of_Ioc_Icc ha0 ha_strict ha_top ?_ fun k hk x hx y hy hxy ↦ ?_
      · intro x hx y hy hxy
        have hx_pos : 0 < x := ha0 ▸ hx.1
        dsimp only
        rw [hh_zero x ⟨hx.1.le, hx.2⟩, hh_zero y ⟨hy.1.le, hy.2⟩]
        exact one_div_le_one_div_of_le hx_pos hxy
      · rw [hh_step k hk x hx, hh_step k hk y hy]
        set d : ℝ := a (k + 1) - a k
        have ha_nn : 0 ≤ a k := (by norm_num : (0 : ℝ) ≤ 2).trans (ha_ge2 k hk)
        have hd_pos : 0 < d := sub_pos.mpr (ha_strict (Nat.lt_succ_self k))
        have hd_ge_a : a k ≤ d := by dsimp only [d]; linarith [ha_dbl k]
        have hc_nn : 0 ≤ (k : ℝ) - a k / d := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith [(div_le_one hd_pos).mpr hd_ge_a]
        have hx_pos : 0 < x := ((by norm_num : (0 : ℝ) < 2).trans_le (ha_ge2 k hk)).trans_le hx.1
        have hy_pos : 0 < y := hx_pos.trans_le hxy
        have h_eq (z : ℝ) (hz : 0 < z) :
            ((k : ℝ) + (z - a k) / d) / z = 1 / d + ((k : ℝ) - a k / d) / z := by
          field_simp [hd_pos.ne', hz.ne']; ring
        rw [h_eq x hx_pos, h_eq y hy_pos]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hc_nn hx_pos hxy)
    have hdiv_lim : Tendsto (fun x ↦ h x / x) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      let k₀ : ℕ := N + 1
      have hk₀_eps : 2 / (k₀ : ℝ) < ε := calc
        2 / (k₀ : ℝ) = 2 * (1 / (k₀ : ℝ)) := by ring
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (by simpa [k₀] using hN) two_pos
        _ = ε := by ring
      refine eventually_atTop.mpr ⟨a k₀, fun x hx ↦ ?_⟩
      have hk₀_le : k₀ ≤ seqIdx a x := le_seqIdx_of_le ha_strict.monotone ha_top hx
      set k : ℕ := seqIdx a x
      have hk1 : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le N)).trans hk₀_le
      have hx_nn : 0 ≤ x :=
        ((by norm_num : (0 : ℝ) ≤ 2).trans (ha_ge2 k₀ (Nat.succ_pos N))).trans hx
      have hak_le : a k ≤ x := apply_seqIdx_le ha0 hx_nn
      have hx_lt : x < a (k + 1) := lt_apply_seqIdx_add_one ha_top x
      have hh_eq := hh_step k hk1 x ⟨hak_le, hx_lt.le⟩
      have hh_le : h x ≤ (k : ℝ) + 1 := by
        rw [hh_eq]
        have hd : 0 < a (k + 1) - a k := sub_pos.mpr (ha_strict (Nat.lt_succ_self k))
        linarith [(div_le_one hd).mpr (by linarith : x - a k ≤ a (k + 1) - a k)]
      have hx_pos : 0 < x := ((by norm_num : (0 : ℝ) < 2).trans_le (ha_ge2 k hk1)).trans_le hak_le
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hsq_le : (k : ℝ) ^ 2 ≤ x := (ha_sq k hk1).trans hak_le
      have hrat_le : h x / x ≤ 2 / (k : ℝ) := calc
        h x / x ≤ ((k : ℝ) + 1) / (k : ℝ) ^ 2 :=
            div_le_div₀ (by linarith [hh_pos x hx_nn]) hh_le (sq_pos_of_pos hk_pos) hsq_le
        _ ≤ (2 * (k : ℝ)) / (k : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = 2 / (k : ℝ) := by field_simp [hk_pos.ne']
      have hk_le_k₀ : 2 / (k : ℝ) ≤ 2 / (k₀ : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by exact_mod_cast hk₀_le)
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (hh_pos x hx_nn) hx_pos)]
      exact (hrat_le.trans hk_le_k₀).trans_lt hk₀_eps
    have hunif : ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, ∀ t : ℝ, |t| ≤ h x →
        |(1 - V (x - t)) / (1 - V x) - 1| < ε := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let k₀ : ℕ := N + 1
      have hk₀_eps : 1 / ((k₀ : ℝ) + 2) < ε := by
        have h1 : 1 / ((k₀ : ℝ) + 2) ≤ 1 / (k₀ : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h1.trans_lt (by simpa [k₀] using hN)
      refine eventually_atTop.mpr ⟨a k₀, fun x hx t ht ↦ ?_⟩
      have hk₀_le : k₀ ≤ seqIdx a x := le_seqIdx_of_le ha_strict.monotone ha_top hx
      set k : ℕ := seqIdx a x
      have hk1 : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le N)).trans hk₀_le
      have hx_nn : 0 ≤ x :=
        ((by norm_num : (0 : ℝ) ≤ 2).trans (ha_ge2 k₀ (Nat.succ_pos N))).trans hx
      have hak_le : a k ≤ x := apply_seqIdx_le ha0 hx_nn
      have hx_lt : x < a (k + 1) := lt_apply_seqIdx_add_one ha_top x
      have hh_le : h x ≤ (k : ℝ) + 1 := by
        rw [hh_step k hk1 x ⟨hak_le, hx_lt.le⟩]
        have hd : 0 < a (k + 1) - a k := sub_pos.mpr (ha_strict (Nat.lt_succ_self k))
        linarith [(div_le_one hd).mpr (by linarith : x - a k ≤ a (k + 1) - a k)]
      have ht_bd : |t| ≤ (k : ℝ) + 1 := ht.trans hh_le
      have h_sand : x - ((k : ℝ) + 1) ≤ x - t ∧ x - t ≤ x + ((k : ℝ) + 1) := by
        have hab := abs_le.mp ht_bd; exact ⟨by linarith, by linarith⟩
      have h1V_pos : 0 < 1 - V x := hinf.one_sub_pos x
      have hxT : T k ≤ x := (ha_T k hk1).trans hak_le
      obtain ⟨hlo, hhi⟩ := hT_bound k x hxT
      have hrat_lo : 1 - 1 / ((k : ℝ) + 2) < (1 - V (x - t)) / (1 - V x) :=
        hlo.trans_le
          (div_le_div_of_nonneg_right (sub_le_sub_left (hV.monotone h_sand.2) 1) h1V_pos.le)
      have hrat_hi : (1 - V (x - t)) / (1 - V x) < 1 + 1 / ((k : ℝ) + 2) :=
        (div_le_div_of_nonneg_right (sub_le_sub_left (hV.monotone h_sand.1) 1) h1V_pos.le).trans_lt
          hhi
      have hk_le_k₀ : 1 / ((k : ℝ) + 2) ≤ 1 / ((k₀ : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk₀_le 2)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨h, hh_pos, hh_mono, hh_top, hdiv_anti, hdiv_lim, hunif⟩
  · rintro ⟨h, hh⟩
    have h1V_ne : ∀ᶠ x in atTop, 1 - V x ≠ 0 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), hh.2.2.2.2.2 (1 / 2) (by norm_num)] with
        x hx0 hball
      intro hzero
      have h0 : |(1 - V (x - 0)) / (1 - V x) - 1| < 1 / 2 :=
        hball 0 (by rw [abs_zero]; exact (hh.1 x hx0).le)
      rw [hzero, div_zero, zero_sub, abs_neg, abs_one] at h0
      norm_num at h0
    have hinf : HasInfiniteRightEndpoint V := hasInfiniteRightEndpoint_iff.mpr fun y ↦ by
      obtain ⟨x, hyx, hxne⟩ := ((eventually_ge_atTop y).and h1V_ne).exists
      have hlt : V x < 1 := lt_of_le_of_ne (hV.le_one x) fun h1 ↦ hxne (by rw [h1, sub_self])
      exact (hV.monotone hyx).trans_lt hlt
    refine isLongTailed_iff.mpr ⟨hV, hinf, fun y ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    filter_upwards [hh.2.2.1.eventually (eventually_ge_atTop |y|),
      hh.2.2.2.2.2 ε hε] with x hyx hball
    exact hball y hyx

/-- Non-vacuity witness for `ProbabilityTheory.IsLongTailAuxFun`, realized by `paretoMeasure 1 1`.
-/
theorem exists_isLongTailAuxFun : ∃ V h : ℝ → ℝ, IsLongTailAuxFun V h :=
  ⟨cdf (paretoMeasure 1 1),
    (isLongTailed_iff_exists_isLongTailAuxFun (isCdf_cdf _)).mp
      (isLongTailed_cdf_paretoMeasure one_pos one_pos)⟩

/-- Negative witness for `ProbabilityTheory.IsLongTailAuxFun`: `expMeasure 1` admits no auxiliary
function in `ℋ_V`. -/
theorem exists_not_isLongTailAuxFun : ∃ V : ℝ → ℝ, ∀ h : ℝ → ℝ, ¬ IsLongTailAuxFun V h :=
  ⟨cdf (expMeasure 1), fun h hh ↦ not_isLongTailed_cdf_expMeasure one_pos
    ((isLongTailed_iff_exists_isLongTailAuxFun (isCdf_cdf _)).mpr ⟨h, hh⟩)⟩

private lemma integrable_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (fun t ↦ cdf μ (x - t)) μ :=
  Integrable.of_bound
    (((monotone_cdf μ).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ _)]; exact cdf_le_one μ _)

private lemma integrable_one_sub_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (fun t ↦ 1 - cdf μ (x - t)) μ :=
  (integrable_const (1 : ℝ)).sub (integrable_cdf_sub μ x)

private lemma one_sub_cdf_conv_self_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic (0 : ℝ)) = 0) {x : ℝ} (hx : 0 < x) :
    1 - cdf (μ ∗ μ) x = (1 - cdf μ x) + ∫ t in Set.Ioc 0 x, (1 - cdf μ (x - t)) ∂μ := by
  have hint := integrable_one_sub_cdf_sub μ x
  have hcdf0 : cdf μ 0 = 0 := by rw [cdf_eq_real, Measure.real, hμ0, ENNReal.toReal_zero]
  have htotal : 1 - cdf (μ ∗ μ) x = ∫ t, (1 - cdf μ (x - t)) ∂μ := by
    rw [Measure.cdf_conv μ μ x, integral_sub (integrable_const 1) (integrable_cdf_sub μ x),
      integral_const, probReal_univ, one_smul]
  have hIoi0 : ∫ t, (1 - cdf μ (x - t)) ∂μ = ∫ t in Ioi (0 : ℝ), (1 - cdf μ (x - t)) ∂μ := by
    rw [← setIntegral_univ]
    refine setIntegral_congr_set (Filter.eventuallyEqSet_univ.mpr (ae_iff.mpr ?_)).symm
    have hcompl : {a : ℝ | ¬ (0 : ℝ) < a} = Iic 0 := by ext a; simp
    simpa only [mem_Ioi, hcompl] using hμ0
  have hsplit : ∫ t in Ioi (0 : ℝ), (1 - cdf μ (x - t)) ∂μ =
      (∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ) + (∫ t in Ioi x, (1 - cdf μ (x - t)) ∂μ) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have htail : ∫ t in Ioi x, (1 - cdf μ (x - t)) ∂μ = 1 - cdf μ x := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
        have hle0 : cdf μ (x - t) = 0 :=
          le_antisymm (hcdf0 ▸ monotone_cdf μ (by linarith [mem_Ioi.mp ht])) (cdf_nonneg μ _)
        rw [hle0, sub_zero],
      setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith

private lemma tendsto_integral_Ioc_zero_aux_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic (0 : ℝ)) = 0) (hinf : HasInfiniteRightEndpoint (cdf μ)) {h : ℝ → ℝ}
    (hh : IsLongTailAuxFun (cdf μ) h) :
    Tendsto (fun x ↦ (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x))
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by norm_num))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 3 := min_le_right _ _
  have hcdf0 : cdf μ 0 = 0 := by rw [cdf_eq_real, Measure.real, hμ0, ENNReal.toReal_zero]
  have hcdf_h : Tendsto (fun x ↦ cdf μ (h x)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop μ).comp hh.2.2.1
  filter_upwards [eventually_ge_atTop (0 : ℝ), hh.2.2.2.2.2 δ hδ_pos,
    hcdf_h.eventually (Ioi_mem_nhds (sub_lt_self 1 hδ_pos))] with x hx0 hball hcdf_lo
  have hhx_pos : 0 < h x := hh.1 x hx0
  have hp_pos : 0 < 1 - cdf μ x := hinf.one_sub_pos x
  have hint := (integrable_one_sub_cdf_sub μ x).integrableOn (s := Set.Ioc 0 (h x))
  have h_lo_fun : ∀ y ∈ Set.Ioc 0 (h x), (1 - δ) * (1 - cdf μ x) ≤ 1 - cdf μ (x - y) := by
    intro y hy
    have hbd := hball y (by rw [abs_of_pos hy.1]; exact hy.2)
    have := (abs_lt.mp hbd).1
    rw [lt_sub_iff_add_lt] at this
    exact (le_div_iff₀ hp_pos).mp (by linarith)
  have h_hi_fun : ∀ y ∈ Set.Ioc 0 (h x), 1 - cdf μ (x - y) ≤ (1 + δ) * (1 - cdf μ x) := by
    intro y hy
    have hbd := hball y (by rw [abs_of_pos hy.1]; exact hy.2)
    have := (abs_lt.mp hbd).2
    rw [sub_lt_iff_lt_add] at this
    exact (div_le_iff₀ hp_pos).mp (by linarith)
  have hμ_Ioc : μ.real (Set.Ioc 0 (h x)) = cdf μ (h x) := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ hhx_pos.le, hcdf0, sub_zero]
  have hI_lo : cdf μ (h x) * ((1 - δ) * (1 - cdf μ x)) ≤
      ∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ := by
    have hconst : ∫ _ in Set.Ioc 0 (h x), (1 - δ) * (1 - cdf μ x) ∂μ =
        cdf μ (h x) * ((1 - δ) * (1 - cdf μ x)) := by
      rw [setIntegral_const, smul_eq_mul, hμ_Ioc]
    exact hconst ▸ setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint
      measurableSet_Ioc h_lo_fun
  have hI_hi : ∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ ≤
      cdf μ (h x) * ((1 + δ) * (1 - cdf μ x)) := by
    have hconst : ∫ _ in Set.Ioc 0 (h x), (1 + δ) * (1 - cdf μ x) ∂μ =
        cdf μ (h x) * ((1 + δ) * (1 - cdf μ x)) := by
      rw [setIntegral_const, smul_eq_mul, hμ_Ioc]
    exact hconst ▸ setIntegral_mono_on hint (integrableOn_const (measure_ne_top μ _))
      measurableSet_Ioc h_hi_fun
  have hdiv_lo : cdf μ (h x) * (1 - δ) ≤
      (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) := by
    rw [le_div_iff₀ hp_pos]; linarith
  have hdiv_hi : (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) ≤
      cdf μ (h x) * (1 + δ) := by
    rw [div_le_iff₀ hp_pos]; linarith
  have h_all_hi : (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) < 1 + ε := by
    have hle1 : cdf μ (h x) ≤ 1 := cdf_le_one μ _
    nlinarith
  have h_all_lo : 1 - ε < (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) := by
    have : (1 - δ) * (1 - δ) ≤ cdf μ (h x) * (1 - δ) :=
      mul_le_mul_of_nonneg_right hcdf_lo.le (by linarith)
    nlinarith [sq_nonneg δ]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_integral_Ioc_sub_aux_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hinf : HasInfiniteRightEndpoint (cdf μ)) {h : ℝ → ℝ} (hh : IsLongTailAuxFun (cdf μ) h) :
    Tendsto (fun x ↦ (∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hh.2.2.2.2.2 ε hε] with x hx0 hball
  have hhx_pos : 0 < h x := hh.1 x hx0.le
  have hp_pos : 0 < 1 - cdf μ x := hinf.one_sub_pos x
  have hI_nn : 0 ≤ ∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sub_nonneg.mpr (cdf_le_one μ _)
  have hI_le : ∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ ≤
      (1 - cdf μ (x - h x)) - (1 - cdf μ x) := by
    have hconst : ∫ _ in Set.Ioc (x - h x) x, (1 : ℝ) ∂μ =
        (1 - cdf μ (x - h x)) - (1 - cdf μ x) := by
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith : x - h x ≤ x)]
      ring
    exact hconst ▸ setIntegral_mono_on (integrable_one_sub_cdf_sub μ x).integrableOn
      (integrableOn_const (measure_ne_top μ _)) measurableSet_Ioc fun y _ ↦ by
        linarith [cdf_nonneg μ (x - y)]
  have hdiv_le : (∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) ≤
      (1 - cdf μ (x - h x)) / (1 - cdf μ x) - 1 := by
    have h1 := div_le_div_of_nonneg_right hI_le hp_pos.le
    rwa [sub_div, div_self hp_pos.ne'] at h1
  have h_eps : (1 - cdf μ (x - h x)) / (1 - cdf μ x) - 1 < ε :=
    (abs_lt.mp (hball (h x) (by rw [abs_of_pos hhx_pos]))).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hI_nn hp_pos.le)]
  exact hdiv_le.trans_lt h_eps

/-- **Asmussen–Foss–Korshunov / Cline–Samorodnitsky subexponentiality criterion**: a Borel
probability measure `μ` concentrated on `(0, ∞)` (`μ (Iic 0) = 0`) is subexponential if and only
if `cdf μ` is long-tailed and the middle convolution integral over `(h x, x - h x]` vanishes
relative to `1 - cdf μ x` for every auxiliary function `h ∈ ℋ_{cdf μ}`. -/
theorem isSubexponentialMeasure_iff_forall_isLongTailAuxFun {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iic (0 : ℝ)) = 0) :
    IsSubexponentialMeasure μ ↔
      IsLongTailed (cdf μ) ∧
        ∀ h : ℝ → ℝ, IsLongTailAuxFun (cdf μ) h →
          Tendsto (fun x ↦ (∫ y in Set.Ioc (h x) (x - h x), (1 - cdf μ (x - y)) ∂μ) /
            (1 - cdf μ x)) atTop (𝓝 0) := by
  have hconv2 : μ.convolutionPower 2 = μ ∗ μ := by
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_one]
  have hsplit_eq : ∀ {h : ℝ → ℝ}, HasInfiniteRightEndpoint (cdf μ) →
      IsLongTailAuxFun (cdf μ) h →
      (fun x ↦ (1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x)) =ᶠ[atTop]
        fun x ↦ 1 +
          (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) +
          (∫ y in Set.Ioc (h x) (x - h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) +
          (∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) := by
    intro h hinf hh
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hh.2.2.2.2.1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx0 hhalf
    have hhx_pos : 0 < h x := hh.1 x hx0.le
    have h_mid : h x ≤ x - h x := by linarith [(div_lt_iff₀ hx0).mp hhalf]
    have h_hi : x - h x ≤ x := by linarith
    have hint := integrable_one_sub_cdf_sub μ x
    have hsp := one_sub_cdf_conv_self_eq hμ0 hx0
    have hI_split : ∫ y in Set.Ioc 0 x, (1 - cdf μ (x - y)) ∂μ =
        (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) +
        (∫ y in Set.Ioc (h x) (x - h x), (1 - cdf μ (x - y)) ∂μ) +
        (∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ) := by
      have h12 : Set.Ioc 0 (h x) ∪ Set.Ioc (h x) (x - h x) = Set.Ioc 0 (x - h x) :=
        Ioc_union_Ioc_eq_Ioc hhx_pos.le h_mid
      have h123 : Set.Ioc 0 (x - h x) ∪ Set.Ioc (x - h x) x = Set.Ioc 0 x :=
        Ioc_union_Ioc_eq_Ioc (hhx_pos.le.trans h_mid) h_hi
      rw [← h123, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        ← h12, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn]
    rw [hconv2, hsp, hI_split]
    field_simp [(hinf.one_sub_pos x).ne']
    ring
  constructor
  · intro hsub
    have hlong : IsLongTailed (cdf μ) := hsub.isLongTailed
    obtain ⟨_, _, hinf, hsub_lim⟩ := isSubexponentialMeasure_iff.mp hsub
    refine ⟨hlong, fun h hh ↦ ?_⟩
    have hI1 := tendsto_integral_Ioc_zero_aux_div hμ0 hinf hh
    have hI3 := tendsto_integral_Ioc_sub_aux_div hinf hh
    have hdiff : Tendsto (fun x ↦
        (1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x) - 1 -
          (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) -
          (∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x))
        atTop (𝓝 (2 - 1 - 1 - 0)) :=
      ((hsub_lim.sub_const 1).sub hI1).sub hI3
    rw [show (2 : ℝ) - 1 - 1 - 0 = 0 by norm_num] at hdiff
    exact hdiff.congr' ((hsplit_eq hinf hh).mono fun x hx ↦ by dsimp only; linarith)
  · rintro ⟨hlong, hmid⟩
    obtain ⟨_, hinf, _⟩ := isLongTailed_iff.mp hlong
    obtain ⟨h, hh⟩ := (isLongTailed_iff_exists_isLongTailAuxFun (isCdf_cdf μ)).mp hlong
    have hI1 := tendsto_integral_Ioc_zero_aux_div hμ0 hinf hh
    have hI2 := hmid h hh
    have hI3 := tendsto_integral_Ioc_sub_aux_div hinf hh
    have hsum : Tendsto (fun x ↦ 1 +
        (∫ y in Set.Ioc 0 (h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) +
        (∫ y in Set.Ioc (h x) (x - h x), (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x) +
        (∫ y in Set.Ioc (x - h x) x, (1 - cdf μ (x - y)) ∂μ) / (1 - cdf μ x))
        atTop (𝓝 (1 + 1 + 0 + 0)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add hI1).add hI2).add hI3
    rw [show (1 : ℝ) + 1 + 0 + 0 = 2 by norm_num] at hsum
    exact isSubexponentialMeasure_iff.mpr
      ⟨inferInstance, hμ0, hinf, hsum.congr' (hsplit_eq hinf hh).symm⟩

end LongTailAuxiliaryClass

end ProbabilityTheory
