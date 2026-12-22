module

public import PaperLib.Geometry.Horofunction.Pointwise
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Metric Functionals on Real Sequence Spaces `ℓᵖ(ℕ)`

This module characterizes the pointwise metric functional spaces and bounded-subset metric
functional closures of the real sequence spaces `lp (fun _ : ℕ ↦ ℝ) p` based at $o = 0$:

1. **The `ℓ¹(ℕ)` classification and zero-free property**:
   - `lp.l1MetricFunctional I ε z`: the mixed linear-and-shifted-absolute-value functional
     $x \mapsto \sum_{i \in I} \varepsilon_i x_i + \sum_{i \notin I} (|x_i - z_i| - |z_i|)$,
     together with summability of both series for $\varepsilon \in \{-1, 1\}^I$ and $x \in \ell^1$.
   - `lp.mem_metricFunctionalSpace_one_iff`: complete classification of
     `Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1)`.
   - `lp.exists_eq_metricFunctional_of_mem_subsetMetricFunctionalSpace_one`: for any bounded
     subset $X \subseteq \ell^1(\mathbb{N})$, every element of
     `Metric.subsetMetricFunctionalSpace 0 X` is an internal metric functional
     `Metric.metricFunctional 0 w` for some $w \in \ell^1(\mathbb{N})$.
   - `lp.hasZeroFreeProperty_one`: `Metric.HasZeroFreeProperty (lp (fun _ : ℕ ↦ ℝ) 1)`.
2. **The `ℓᵖ(ℕ)` ($1 < p < \infty$) classification and subinvariance**:
   - `lp.lpRadialMetricFunctional p z c`: the radial metric functional
     $x \mapsto (\|x - z\|_p^p + c^p - \|z\|_p^p)^{1/p} - c$.
   - `lp.isSubinvariant_lpRadialMetricFunctional_iff`: for $1 < p < \infty$ and $\|z\|_p \le c$,
     subinvariance for $T$ is equivalent to $\forall x,\ \|T x - z\|_p \le \|x - z\|_p$.
   - `lp.mem_metricFunctionalSpace_of_one_lt`: every element of
     `Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) p)` ($1 < p < \infty$) is either a
     continuous linear functional of norm at most $1$ or of the radial form
     `lp.lpRadialMetricFunctional p z c` with $\|z\|_p \le c$.
   - `lp.mem_subsetMetricFunctionalSpace_of_isBounded`: for any bounded subset
     $X \subseteq \ell^p(\mathbb{N})$ ($1 < p < \infty$), every element of
     `Metric.subsetMetricFunctionalSpace 0 X` is of the radial form
     `lp.lpRadialMetricFunctional p z c` with $\|z\|_p \le c$.

## Main declarations

- `lp.l1MetricFunctional`, `lp.l1MetricFunctional_def`, `lp.l1MetricFunctional_apply`,
  `lp.summable_l1MetricFunctional_fst`, `lp.summable_l1MetricFunctional_snd`.
- `lp.mem_metricFunctionalSpace_one_iff`,
  `lp.exists_eq_metricFunctional_of_mem_subsetMetricFunctionalSpace_one`,
  `lp.hasZeroFreeProperty_one`.
- `lp.lpRadialMetricFunctional`, `lp.lpRadialMetricFunctional_def`,
  `lp.lpRadialMetricFunctional_apply`, `lp.lpRadialMetricFunctional_apply_zero`,
  `lp.continuous_lpRadialMetricFunctional`, `lp.isSubinvariant_lpRadialMetricFunctional_iff`.
- `lp.mem_metricFunctionalSpace_of_one_lt`, `lp.mem_subsetMetricFunctionalSpace_of_isBounded`.

## References

* Armando W. Gutiérrez, Olavi Nevanlinna, *Subinvariant metric functionals for nonexpansive
  mappings*, arXiv:2407.04234 (2024) (source licensed under CC BY 4.0).
-/

open Bornology Filter Metric Set Topology
open scoped ENNReal

namespace lp

/-! ### Separable sequence extraction and series convergence helpers -/

section Helpers

private lemma metricFunctionalSpace_eq_subsetMetricFunctionalSpace_univ {X : Type*}
    [PseudoMetricSpace X] (o : X) :
    Metric.MetricFunctionalSpace o = Metric.subsetMetricFunctionalSpace o Set.univ := by
  rw [Metric.metricFunctionalSpace_def, Metric.subsetMetricFunctionalSpace_def, Set.image_univ]

private lemma exists_seq_tendsto_of_mem_subsetMetricFunctionalSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {S : Set (lp (fun _ : ℕ ↦ ℝ) p)}
    {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ} (hh : h ∈ Metric.subsetMetricFunctionalSpace 0 S) :
    ∃ w : ℕ → lp (fun _ : ℕ ↦ ℝ) p, (∀ n, w n ∈ S) ∧
      ∀ x, Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) x) atTop (𝓝 (h x)) := by
  classical
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) p) :=
    lp.separableSpace hp_top
  let D : ℕ → lp (fun _ : ℕ ↦ ℝ) p := TopologicalSpace.denseSeq (lp (fun _ : ℕ ↦ ℝ) p)
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq (lp (fun _ : ℕ ↦ ℝ) p)
  have h_ex : ∀ n : ℕ, ∃ w ∈ S,
      ∀ k ∈ Finset.range (n + 1),
        |Metric.metricFunctional 0 w (D k) - h (D k)| < 1 / (n + 1 : ℝ) := by
    intro n
    let U : Set (lp (fun _ : ℕ ↦ ℝ) p → ℝ) :=
      ⋂ k ∈ Finset.range (n + 1),
        (fun f : lp (fun _ : ℕ ↦ ℝ) p → ℝ ↦ |f (D k) - h (D k)|) ⁻¹'
          Set.Iio (1 / (n + 1 : ℝ))
    have hU_open : IsOpen U :=
      (Finset.finite_toSet (Finset.range (n + 1))).isOpen_biInter fun k _ ↦
        isOpen_Iio.preimage ((continuous_apply (D k)).sub continuous_const).abs
    have hhU : h ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, sub_self, abs_zero]
      intro k _
      positivity
    obtain ⟨_, hwU, ⟨w, hwS, rfl⟩⟩ :=
      _root_.mem_closure_iff.mp (Metric.mem_subsetMetricFunctionalSpace_iff.mp hh) U hU_open hhU
    refine ⟨w, hwS, fun k hk ↦ ?_⟩
    simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio] at hwU
    exact hwU k hk
  choose w hwS hw_bound using h_ex
  refine ⟨w, hwS, fun x ↦ ?_⟩
  have hLip_h : LipschitzWith 1 h :=
    Metric.lipschitzWith_one_of_mem_metricFunctionalSpace
      (Metric.subsetMetricFunctionalSpace_subset 0 S hh)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hD x (ε / 3) (by positivity)
  rw [dist_comm] at hk
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 / ε : ℝ)
  refine ⟨max k N₀, fun n hn ↦ ?_⟩
  have hk_mem : k ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left k N₀).trans hn))
  have h1 :
      |Metric.metricFunctional 0 (w n) x - Metric.metricFunctional 0 (w n) (D k)| < ε / 3 := by
    have hle := (Metric.lipschitzWith_one_metricFunctional 0 (w n)).dist_le_mul x (D k)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hle hk ⊢
    rw [dist_comm] at hk
    exact hle.trans_lt hk
  have h2 : |Metric.metricFunctional 0 (w n) (D k) - h (D k)| < ε / 3 := by
    refine (hw_bound n k hk_mem).trans ?_
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hlt : 3 / ε < n + 1 := by
      have hN : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right k N₀).trans hn)
      linarith
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_div_iff₀ hn_pos (by positivity)]
    linarith
  have h3 : |h (D k) - h x| < ε / 3 := by
    have hle := hLip_h.dist_le_mul (D k) x
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hle hk ⊢
    exact hle.trans_lt hk
  rw [Real.dist_eq]
  have htri : |Metric.metricFunctional 0 (w n) x - h x| ≤
      |Metric.metricFunctional 0 (w n) x - Metric.metricFunctional 0 (w n) (D k)| +
      |Metric.metricFunctional 0 (w n) (D k) - h (D k)| + |h (D k) - h x| := by
    calc |Metric.metricFunctional 0 (w n) x - h x|
        = |(Metric.metricFunctional 0 (w n) x - Metric.metricFunctional 0 (w n) (D k)) +
            ((Metric.metricFunctional 0 (w n) (D k) - h (D k)) + (h (D k) - h x))| := by
          ring_nf
      _ ≤ |Metric.metricFunctional 0 (w n) x - Metric.metricFunctional 0 (w n) (D k)| +
            |(Metric.metricFunctional 0 (w n) (D k) - h (D k)) + (h (D k) - h x)| :=
          abs_add_le _ _
      _ ≤ |Metric.metricFunctional 0 (w n) x - Metric.metricFunctional 0 (w n) (D k)| +
            (|Metric.metricFunctional 0 (w n) (D k) - h (D k)| + |h (D k) - h x|) := by
          gcongr; exact abs_add_le _ _
      _ = _ := by ring
  linarith

private lemma tendsto_tsum_of_dominated {ι : Type*} {F : ℕ → ι → ℝ} {g u : ι → ℝ}
    (hu : Summable u) (hbound : ∀ n i, |F n i| ≤ u i)
    (hlim : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑' i : ι, F n i) atTop (𝓝 (∑' i : ι, g i)) := by
  have hg_bound : ∀ i, |g i| ≤ u i := fun i ↦
    le_of_tendsto (hlim i).abs (Eventually.of_forall fun n ↦ hbound n i)
  have hg_sum : Summable g := Summable.of_norm_bounded hu hg_bound
  have hF_sum : ∀ n, Summable (F n) := fun n ↦ Summable.of_norm_bounded hu (hbound n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ :=
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero u)).2 (ε / 3) (by positivity)).exists
  have hfin : Tendsto (fun n ↦ ∑ i ∈ s, F n i) atTop (𝓝 (∑ i ∈ s, g i)) :=
    tendsto_finsetSum s fun i _ ↦ hlim i
  rw [Metric.tendsto_atTop] at hfin
  obtain ⟨N, hN⟩ := hfin (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← (hF_sum n).sum_add_tsum_subtype_compl s, ← hg_sum.sum_add_tsum_subtype_compl s,
    Real.dist_eq]
  have h1 : |∑ i ∈ s, F n i - ∑ i ∈ s, g i| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have h2 : |∑' i : {x : ι // x ∉ s}, F n i.val| ≤ ∑' i : {x : ι // x ∉ s}, u i.val := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      tsum_of_norm_bounded (f := fun i : {x : ι // x ∉ s} ↦ F n i.val)
        (hu.comp_injective Subtype.coe_injective).hasSum
        fun i ↦ by dsimp only [Function.comp_def]; exact hbound n i.val
  have h3 : |∑' i : {x : ι // x ∉ s}, g i.val| ≤ ∑' i : {x : ι // x ∉ s}, u i.val := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      tsum_of_norm_bounded (f := fun i : {x : ι // x ∉ s} ↦ g i.val)
        (hu.comp_injective Subtype.coe_injective).hasSum
        fun i ↦ by dsimp only [Function.comp_def]; exact hg_bound i.val
  have hdiff :
      (∑ i ∈ s, F n i + ∑' i : {x : ι // x ∉ s}, F n i.val) -
        (∑ i ∈ s, g i + ∑' i : {x : ι // x ∉ s}, g i.val) =
      (∑ i ∈ s, F n i - ∑ i ∈ s, g i) +
        (∑' i : {x : ι // x ∉ s}, F n i.val - ∑' i : {x : ι // x ∉ s}, g i.val) := by
    ring
  rw [hdiff]
  have htri1 := abs_add_le (∑ i ∈ s, F n i - ∑ i ∈ s, g i)
    (∑' i : {x : ι // x ∉ s}, F n i.val - ∑' i : {x : ι // x ∉ s}, g i.val)
  have htri2 := abs_sub (∑' i : {x : ι // x ∉ s}, F n i.val) (∑' i : {x : ι // x ∉ s}, g i.val)
  linarith

private lemma exists_strictMono_of_step (P : ℕ → ℕ → Prop)
    (hstep : ∀ N k : ℕ, ∃ n : ℕ, N < n ∧ P k n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, P k (ψ k) := by
  choose next hnext_gt hnext_P using hstep
  let ψ : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next prev (k + 1)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k) (k + 1), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_P 0 0
  | succ k => exact hnext_P (ψ k) (k + 1)

private lemma tendsto_subseq_of_abs_le {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n : ℕ, |a n| ≤ M) :
    ∃ z : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 z) := by
  obtain ⟨z, _, φ, hφ, hz⟩ := isCompact_Icc.tendsto_subseq (fun n ↦ abs_le.mp (hM n))
  exact ⟨z, φ, hφ, hz⟩

end Helpers

/-! ### Metric functionals on `ℓ¹(ℕ)` -/

section LOne

/-- The mixed linear-and-shifted-absolute-value metric functional on `lp (fun _ : ℕ ↦ ℝ) 1`
determined by a subset $I \subseteq \mathbb{N}$, signs $\varepsilon : I \to \mathbb{R}$, and
coordinates $z : I^c \to \mathbb{R}$. -/
@[expose] public noncomputable def l1MetricFunctional (I : Set ℕ) (ε : I → ℝ) (z : ↥Iᶜ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ :=
  (∑' i : I, ε i * x i) + ∑' i : ↥Iᶜ, (|x i - z i| - |z i|)

/-- Definitional unfolding of `lp.l1MetricFunctional`. -/
public theorem l1MetricFunctional_def (I : Set ℕ) (ε : I → ℝ) (z : ↥Iᶜ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    l1MetricFunctional I ε z x =
      (∑' i : I, ε i * x i) + ∑' i : ↥Iᶜ, (|x i - z i| - |z i|) := rfl

/-- Evaluation formula for `lp.l1MetricFunctional`. -/
@[simp, grind =] public theorem l1MetricFunctional_apply (I : Set ℕ) (ε : I → ℝ) (z : ↥Iᶜ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    l1MetricFunctional I ε z x =
      (∑' i : I, ε i * x i) + ∑' i : ↥Iᶜ, (|x i - z i| - |z i|) := rfl

private lemma summable_abs_lp_one (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun i : ℕ ↦ |x i|) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    (lp.hasSum_norm zero_lt_one x).summable

private lemma hasSum_abs_lp_one (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    HasSum (fun i : ℕ ↦ |x i|) ‖x‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    lp.hasSum_norm zero_lt_one x

/-- Summability of the linear part $\sum_{i \in I} \varepsilon_i x_i$ in `lp.l1MetricFunctional`
when $\varepsilon_i \in \{-1, 1\}$ for all $i \in I$. -/
public theorem summable_l1MetricFunctional_fst {I : Set ℕ} {ε : I → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun i : I ↦ ε i * x i) := by
  refine Summable.of_norm_bounded ((summable_abs_lp_one x).comp_injective Subtype.coe_injective)
    fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  rcases hε i with h1 | h1
  · simp [h1]
  · simp [h1]

/-- Summability of the shifted absolute-value part $\sum_{i \notin I} (|x_i - z_i| - |z_i|)$ in
`lp.l1MetricFunctional` for any $z : I^c \to \mathbb{R}$ and $x \in \ell^1(\mathbb{N})$. -/
public theorem summable_l1MetricFunctional_snd (I : Set ℕ) (z : ↥Iᶜ → ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun i : ↥Iᶜ ↦ |x i - z i| - |z i|) := by
  refine Summable.of_norm_bounded ((summable_abs_lp_one x).comp_injective Subtype.coe_injective)
    fun i ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs]
  simpa only [abs_neg, sub_neg_eq_add, sub_add_cancel] using
    abs_abs_sub_abs_le_abs_sub (x i.val - z i) (-z i)

private lemma summable_abs_sub_abs_lp_one (y w : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun i : ℕ ↦ |y i - w i| - |w i|) := by
  simpa only [FunLike.coe_sub, Pi.sub_apply] using
    (summable_abs_lp_one (y - w)).sub (summable_abs_lp_one w)

private lemma metricFunctional_zero_lp_one_eq_tsum (w x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Metric.metricFunctional 0 w x = ∑' i : ℕ, (|x i - w i| - |w i|) := by
  rw [Metric.metricFunctional_apply, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]
  have h1 : HasSum (fun i : ℕ ↦ |x i - w i|) ‖x - w‖ := by
    simpa only [FunLike.coe_sub, Pi.sub_apply] using hasSum_abs_lp_one (x - w)
  rw [← h1.tsum_eq, ← (hasSum_abs_lp_one w).tsum_eq,
    ← h1.summable.tsum_sub (hasSum_abs_lp_one w).summable]

private lemma metricFunctional_zero_lp_one_single (w : lp (fun _ : ℕ ↦ ℝ) 1) (i : ℕ) (t : ℝ) :
    Metric.metricFunctional 0 w (lp.single 1 i t) = |t - w i| - |w i| := by
  rw [metricFunctional_zero_lp_one_eq_tsum, tsum_eq_single i]
  · simp only [lp.single_apply_self]
  · intro j hj
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 i t hj, zero_sub, abs_neg, sub_self]

private lemma metricFunctional_zero_lp_one_sum_single (w x : lp (fun _ : ℕ ↦ ℝ) 1)
    (s : Finset ℕ) :
    Metric.metricFunctional 0 w (∑ i ∈ s, lp.single 1 i (x i)) =
      ∑ i ∈ s, Metric.metricFunctional 0 w (lp.single 1 i (x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]
    set y : lp (fun _ : ℕ ↦ ℝ) 1 := ∑ i ∈ s, lp.single 1 i (x i)
    have hy_a : y a = 0 := by
      simp only [y, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 i (x i) (ne_of_mem_of_not_mem hi has).symm
    rw [metricFunctional_zero_lp_one_eq_tsum, metricFunctional_zero_lp_one_eq_tsum,
      metricFunctional_zero_lp_one_eq_tsum]
    have hsum2 := summable_abs_sub_abs_lp_one (lp.single 1 a (x a)) w
    have hsum3 := summable_abs_sub_abs_lp_one y w
    rw [← hsum2.tsum_add hsum3]
    refine tsum_congr fun i ↦ ?_
    rw [FunLike.coe_add, Pi.add_apply]
    by_cases hia : i = a
    · subst hia
      rw [hy_a, add_zero, zero_sub, abs_neg, sub_self, add_zero]
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 a (x a) hia,
        zero_add, zero_sub, abs_neg, sub_self, zero_add]

private lemma eq_of_forall_abs_sub_eq {z₁ z₂ : ℝ}
    (h : ∀ t : ℝ, |t - z₁| - |z₁| = |t - z₂| - |z₂|) : z₁ = z₂ := by
  have h1 := h z₁
  have h2 := h z₂
  rw [sub_self, abs_zero, zero_sub] at h1 h2
  rw [abs_sub_comm z₂ z₁] at h2
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (z₁ - z₂)]))

private lemma exists_limit_single_of_seq {w : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    {h : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ}
    (hw : ∀ x, Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) x) atTop (𝓝 (h x)))
    (i : ℕ) :
    (∀ t : ℝ, h (lp.single 1 i t) = t) ∨
      (∀ t : ℝ, h (lp.single 1 i t) = -t) ∨
      (∃ z : ℝ, ∀ t : ℝ, h (lp.single 1 i t) = |t - z| - |z|) := by
  classical
  let a : ℕ → ℝ := fun n ↦ w n i
  have ha_lim :
      ∀ t : ℝ, Tendsto (fun n ↦ |t - a n| - |a n|) atTop (𝓝 (h (lp.single 1 i t))) := by
    intro t
    simpa only [metricFunctional_zero_lp_one_single] using hw (lp.single 1 i t)
  by_cases hbdd : Bornology.IsBounded (Set.range a)
  · right; right
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have ha_le : ∀ n : ℕ, |a n| ≤ max M 0 := fun n ↦
      (by simpa only [Real.norm_eq_abs] using hM (a n) (Set.mem_range_self n) : |a n| ≤ M).trans
        (le_max_left M 0)
    obtain ⟨z, φ, hφ, hz⟩ := tendsto_subseq_of_abs_le ha_le
    refine ⟨z, fun t ↦ ?_⟩
    have hsub1 : Tendsto (fun k ↦ |t - a (φ k)| - |a (φ k)|) atTop (𝓝 (h (lp.single 1 i t))) :=
      (ha_lim t).comp hφ.tendsto_atTop
    have hsub2 : Tendsto (fun k ↦ |t - a (φ k)| - |a (φ k)|) atTop (𝓝 (|t - z| - |z|)) :=
      (continuous_const.sub continuous_id).abs.sub continuous_id.abs
        |>.continuousAt.tendsto.comp hz
    exact tendsto_nhds_unique hsub1 hsub2
  · rw [isBounded_iff_forall_norm_le] at hbdd
    push Not at hbdd
    by_cases habove : BddAbove (Set.range a)
    · left
      obtain ⟨M, hM⟩ := habove
      have hbot : ∀ B : ℝ, ∃ n : ℕ, a n ≤ B := by
        intro B
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hbdd (max M (-B))
        rw [Real.norm_eq_abs] at hn
        have han : a n ≤ M := hM (Set.mem_range_self n)
        have hleM : M ≤ max M (-B) := le_max_left M (-B)
        rcases abs_cases (a n) with ⟨_, _⟩ | ⟨_, _⟩
        · linarith
        · refine ⟨n, ?_⟩
          have hB : -B ≤ max M (-B) := le_max_right M (-B)
          linarith
      intro t
      have h_sub_ex : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ a n ≤ min t 0 - k := by
        intro k
        by_contra hnone
        push Not at hnone
        have hbdd' : BddBelow (Set.range a) := by
          let S : Finset ℝ := (Finset.range k).image a
          refine ⟨min (min t 0 - k) (if hS : S.Nonempty then S.min' hS else 0), ?_⟩
          rintro _ ⟨n, rfl⟩
          by_cases hnk : n < k
          · have hmem : a n ∈ S := Finset.mem_image_of_mem a (Finset.mem_range.mpr hnk)
            have hne : S.Nonempty := ⟨a n, hmem⟩
            refine (min_le_right _ _).trans ?_
            rw [dite_eq_left hne]
            exact Finset.min'_le S (a n) hmem
          · exact (min_le_left _ _).trans (hnone n (not_lt.mp hnk)).le
        obtain ⟨m, hm⟩ := hbdd'
        obtain ⟨n, hn⟩ := hbot (m - 1)
        linarith [hm (Set.mem_range_self n)]
      obtain ⟨ψ, hψ_mono, hψ_le⟩ :=
        exists_strictMono_of_step (fun k n ↦ a n ≤ min t 0 - k) fun N k ↦ by
          obtain ⟨n, hn1, hn2⟩ := h_sub_ex (max (N + 1) k)
          have hn_gt : N < n :=
            lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left (N + 1) k).trans hn1)
          refine ⟨n, hn_gt, ?_⟩
          have hk : (k : ℝ) ≤ max (N + 1) k := Nat.cast_le.mpr (le_max_right _ _)
          linarith
      have h1 : Tendsto (fun k ↦ |t - a (ψ k)| - |a (ψ k)|) atTop (𝓝 (h (lp.single 1 i t))) :=
        (ha_lim t).comp hψ_mono.tendsto_atTop
      have h2 : Tendsto (fun k ↦ |t - a (ψ k)| - |a (ψ k)|) atTop (𝓝 t) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩)
        dsimp only
        have hle1 : a (ψ k) ≤ min t 0 := (hψ_le k).trans (sub_le_self _ (Nat.cast_nonneg k))
        rw [abs_of_nonneg (sub_nonneg.mpr (hle1.trans (min_le_left t 0))),
          abs_of_nonpos (hle1.trans (min_le_right t 0))]
        ring
      exact tendsto_nhds_unique h1 h2
    · right; left
      rw [not_bddAbove_iff] at habove
      obtain ⟨ψ, hψ_mono, hψ_ge⟩ :=
        exists_strictMono_of_step (fun k n ↦ (k : ℝ) ≤ a n) fun N k ↦ by
          let S : Finset ℝ := (Finset.range (N + 1)).image a
          let M : ℝ := max (k : ℝ) (if hS : S.Nonempty then S.max' hS else 0)
          obtain ⟨_, ⟨n, rfl⟩, hn⟩ := habove M
          refine ⟨n, ?_, (le_max_left _ _).trans hn.le⟩
          by_contra hle
          have hmem : a n ∈ S :=
            Finset.mem_image_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
          have hne : S.Nonempty := ⟨a n, hmem⟩
          have hleM : a n ≤ M := by
            dsimp only [M]
            refine le_trans (by rw [dite_eq_left hne]; exact Finset.le_max' S (a n) hmem)
              (le_max_right _ _)
          linarith
      intro t
      have h1 : Tendsto (fun k ↦ |t - a (ψ k)| - |a (ψ k)|) atTop (𝓝 (h (lp.single 1 i t))) :=
        (ha_lim t).comp hψ_mono.tendsto_atTop
      obtain ⟨K, hK⟩ := exists_nat_ge (max t 0)
      have h2 : Tendsto (fun k ↦ |t - a (ψ k)| - |a (ψ k)|) atTop (𝓝 (-t)) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
        dsimp only
        have hge : max t 0 ≤ a (ψ k) :=
          hK.trans ((Nat.cast_le.mpr hk).trans (hψ_ge k))
        rw [abs_of_nonpos (sub_nonpos.mpr ((le_max_left t 0).trans hge)),
          abs_of_nonneg ((le_max_right t 0).trans hge)]
        ring
      exact tendsto_nhds_unique h1 h2

private lemma l1MetricFunctional_mem_metricFunctionalSpace (I : Set ℕ) (ε : I → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : ↥Iᶜ → ℝ) :
    l1MetricFunctional I ε z ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1) := by
  classical
  let w_fn : ℕ → ℕ → ℝ := fun N i ↦
    if _ : i < N then
      if hI : i ∈ I then -(N : ℝ) * ε ⟨i, hI⟩ else z ⟨i, hI⟩
    else 0
  have hw_mem : ∀ N : ℕ, Memℓp (w_fn N) 1 := by
    intro N
    refine memℓp_gen' (C := ∑ i ∈ Finset.range N, |w_fn N i|) fun s ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    calc ∑ i ∈ s, |w_fn N i|
        = ∑ i ∈ s.filter (fun i ↦ |w_fn N i| ≠ 0), |w_fn N i| :=
          (Finset.sum_filter_of_ne (f := fun i ↦ |w_fn N i|) fun _ _ h ↦ h).symm
      _ ≤ ∑ i ∈ Finset.range N, |w_fn N i| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          by_contra hlt
          have h0 : w_fn N i = 0 := dite_eq_right hlt
          exact hi.2 (by rw [h0, abs_zero])
  let w : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun N ↦ ⟨w_fn N, hw_mem N⟩
  have hlim : Tendsto (fun N ↦ Metric.metricFunctional 0 (w N)) atTop
      (𝓝 (l1MetricFunctional I ε z)) := by
    rw [tendsto_pi_nhds]
    intro x
    have hsplit : ∀ N : ℕ, Metric.metricFunctional 0 (w N) x =
        (∑' i : I, (|x i - w N i| - |w N i|)) +
          ∑' i : ↥Iᶜ, (|x i - w N i| - |w N i|) := by
      intro N
      rw [metricFunctional_zero_lp_one_eq_tsum]
      exact ((summable_abs_sub_abs_lp_one x (w N)).tsum_subtype_add_tsum_subtype_compl I).symm
    simp_rw [hsplit]
    rw [l1MetricFunctional_apply]
    have hx_sum : Summable (fun i : ℕ ↦ |x i|) := summable_abs_lp_one x
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑' i : I, (|x i - w N i| - |w N i|)) atTop
        (𝓝 (∑' i : I, ε i * x i)) := by
      refine tendsto_tsum_of_dominated (hx_sum.comp_injective Subtype.coe_injective) ?_ ?_
      · intro N i
        dsimp only [Function.comp_def]
        simpa only [abs_neg, sub_neg_eq_add, sub_add_cancel] using
          abs_abs_sub_abs_le_abs_sub (x i.val - w N i.val) (-w N i.val)
      · intro i
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x i|
        refine tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨max (i.val + 1) N₀, fun N hN ↦ ?_⟩)
        have hiN : i.val < N :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) ((le_max_left _ _).trans hN)
        have hxN : |x i| ≤ N :=
          hN₀.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
        have hwi : (w N : ℕ → ℝ) i.val = -(N : ℝ) * ε i := by
          dsimp only [w, lp.coe_mk, w_fn]
          rw [dite_eq_left hiN, dite_eq_left i.property]
        dsimp only
        rw [hwi]
        rcases hε i with h1 | h1
        · rw [h1, one_mul, mul_one, sub_neg_eq_add, abs_neg,
            abs_of_nonneg (by linarith [neg_le_abs (x i.val)]),
            abs_of_nonneg (Nat.cast_nonneg N)]
          ring
        · rw [h1, neg_one_mul, mul_neg_one, neg_neg, sub_eq_add_neg,
            abs_of_nonpos (by linarith [le_abs_self (x i.val)]),
            abs_of_nonneg (Nat.cast_nonneg N)]
          ring
    have hlim2 : Tendsto (fun N : ℕ ↦ ∑' i : ↥Iᶜ, (|x i - w N i| - |w N i|)) atTop
        (𝓝 (∑' i : ↥Iᶜ, (|x i - z i| - |z i|))) := by
      refine tendsto_tsum_of_dominated (hx_sum.comp_injective Subtype.coe_injective) ?_ ?_
      · intro N i
        dsimp only [Function.comp_def]
        simpa only [abs_neg, sub_neg_eq_add, sub_add_cancel] using
          abs_abs_sub_abs_le_abs_sub (x i.val - w N i.val) (-w N i.val)
      · intro i
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i.val + 1, fun N hN ↦ ?_⟩)
        have hiN : i.val < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) hN
        have hwi : (w N : ℕ → ℝ) i.val = z i := by
          dsimp only [w, lp.coe_mk, w_fn]
          rw [dite_eq_left hiN, dite_eq_right i.property]
        dsimp only
        rw [hwi]
    exact hlim1.add hlim2
  exact Metric.mem_metricFunctionalSpace_iff.mpr
    (mem_closure_of_tendsto hlim (Eventually.of_forall fun N ↦ ⟨w N, rfl⟩))

/-- **Classification of metric functionals on `ℓ¹(ℕ)`**: a functional
$h : \ell^1(\mathbb{N}) \to \mathbb{R}$ belongs to
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1)` if and only if there exist
$I \subseteq \mathbb{N}$, signs $\varepsilon : I \to \{-1, 1\}$, and $z : I^c \to \mathbb{R}$
such that $h = \mathrm{lp.l1MetricFunctional}\ I\ \varepsilon\ z$. -/
public theorem mem_metricFunctionalSpace_one_iff {h : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ} :
    h ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) 1) ↔
      ∃ (I : Set ℕ) (ε : I → ℝ) (z : ↥Iᶜ → ℝ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ h = l1MetricFunctional I ε z := by
  classical
  constructor
  · intro hh
    have hh_sub : h ∈ Metric.subsetMetricFunctionalSpace 0 Set.univ := by
      rw [← metricFunctionalSpace_eq_subsetMetricFunctionalSpace_univ]
      exact hh
    obtain ⟨w, -, hw⟩ :=
      exists_seq_tendsto_of_mem_subsetMetricFunctionalSpace ENNReal.one_ne_top hh_sub
    have hcoord := fun i ↦ exists_limit_single_of_seq hw i
    let I : Set ℕ := {i : ℕ |
      (∀ t : ℝ, h (lp.single 1 i t) = t) ∨ (∀ t : ℝ, h (lp.single 1 i t) = -t)}
    let ε : I → ℝ := fun i ↦ if ∀ t : ℝ, h (lp.single 1 i.val t) = t then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by
      dsimp only [ε]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hε_eq : ∀ (i : I) (t : ℝ), h (lp.single 1 i.val t) = ε i * t := by
      intro i t
      dsimp only [ε]
      split_ifs with hp
      · rw [one_mul, hp t]
      · rcases i.property with hp' | hn
        · exact absurd hp' hp
        · rw [neg_one_mul, hn t]
    have hz_ex : ∀ i : ↥Iᶜ, ∃ z_i : ℝ, ∀ t : ℝ, h (lp.single 1 i.val t) = |t - z_i| - |z_i| := by
      intro i
      rcases hcoord i.val with hp | hn | hz
      · exact absurd (Or.inl hp) i.property
      · exact absurd (Or.inr hn) i.property
      · exact hz
    choose z hz_eq using hz_ex
    refine ⟨I, ε, z, hε, funext fun x ↦ ?_⟩
    have hfin : ∀ s : Finset ℕ,
        h (∑ i ∈ s, lp.single 1 i (x i)) = ∑ i ∈ s, h (lp.single 1 i (x i)) := by
      intro s
      have h1 : Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) (∑ i ∈ s, lp.single 1 i (x i)))
          atTop (𝓝 (h (∑ i ∈ s, lp.single 1 i (x i)))) := hw _
      have h2 : Tendsto (fun n ↦ ∑ i ∈ s, Metric.metricFunctional 0 (w n) (lp.single 1 i (x i)))
          atTop (𝓝 (∑ i ∈ s, h (lp.single 1 i (x i)))) :=
        tendsto_finsetSum s fun i _ ↦ hw (lp.single 1 i (x i))
      simp_rw [metricFunctional_zero_lp_one_sum_single] at h1
      exact tendsto_nhds_unique h1 h2
    have hLip : LipschitzWith 1 h :=
      Metric.lipschitzWith_one_of_mem_metricFunctionalSpace hh
    have hx_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single 1 i (x i)) atTop (𝓝 x) :=
      (lp.hasSum_single ENNReal.one_ne_top x).tendsto_sum_nat
    have h_lhs : Tendsto (fun N : ℕ ↦ h (∑ i ∈ Finset.range N, lp.single 1 i (x i)))
        atTop (𝓝 (h x)) := hLip.continuous.continuousAt.tendsto.comp hx_tend
    let f : ℕ → ℝ := fun i ↦ h (lp.single 1 i (x i))
    have hf_sum : Summable f := by
      refine Summable.of_norm_bounded (summable_abs_lp_one x) fun i ↦ ?_
      dsimp only [f]
      rw [Real.norm_eq_abs]
      by_cases hi : i ∈ I
      · rw [hε_eq ⟨i, hi⟩ (x i), abs_mul]
        rcases hε ⟨i, hi⟩ with h1 | h1
        · simp [h1]
        · simp [h1]
      · rw [hz_eq ⟨i, hi⟩ (x i)]
        simpa only [abs_neg, sub_neg_eq_add, sub_add_cancel] using
          abs_abs_sub_abs_le_abs_sub (x i - z ⟨i, hi⟩) (-z ⟨i, hi⟩)
    have h_rhs : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f i) atTop (𝓝 (∑' i : ℕ, f i)) :=
      hf_sum.hasSum.tendsto_sum_nat
    have h_lhs' : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f i) atTop (𝓝 (h x)) := by
      simpa only [f, hfin] using h_lhs
    rw [tendsto_nhds_unique h_lhs' h_rhs, ← hf_sum.tsum_subtype_add_tsum_subtype_compl I,
      l1MetricFunctional_apply]
    congr 1
    · exact tsum_congr fun i ↦ hε_eq i (x i.val)
    · exact tsum_congr fun i ↦ hz_eq i (x i.val)
  · rintro ⟨I, ε, z, hε, rfl⟩
    exact l1MetricFunctional_mem_metricFunctionalSpace I ε hε z

/-- **Bounded-subset metric functionals on `ℓ¹(ℕ)`**: for any bounded subset
$X \subseteq \ell^1(\mathbb{N})$, every functional in `Metric.subsetMetricFunctionalSpace 0 X`
is an internal metric functional `Metric.metricFunctional 0 w`
for some $w \in \ell^1(\mathbb{N})$. -/
public theorem exists_eq_metricFunctional_of_mem_subsetMetricFunctionalSpace_one
    {X : Set (lp (fun _ : ℕ ↦ ℝ) 1)} (hX : Bornology.IsBounded X)
    {h : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ} (hh : h ∈ Metric.subsetMetricFunctionalSpace 0 X) :
    ∃ w : lp (fun _ : ℕ ↦ ℝ) 1, h = Metric.metricFunctional 0 w := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hX
  obtain ⟨w_seq, hwX, hw⟩ :=
    exists_seq_tendsto_of_mem_subsetMetricFunctionalSpace ENNReal.one_ne_top hh
  have hw_bound : ∀ n, ‖w_seq n‖ ≤ M := fun n ↦ hM (w_seq n) (hwX n)
  have hcoord : ∀ i : ℕ, ∃ z_i : ℝ, ∀ t : ℝ, h (lp.single 1 i t) = |t - z_i| - |z_i| := by
    intro i
    have hwi_le : ∀ n : ℕ, |w_seq n i| ≤ max M 0 := fun n ↦
      (by simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm one_ne_zero (w_seq n) i : |w_seq n i| ≤ ‖w_seq n‖).trans
        ((hw_bound n).trans (le_max_left M 0))
    obtain ⟨z_i, φ, hφ, hz⟩ := tendsto_subseq_of_abs_le hwi_le
    refine ⟨z_i, fun t ↦ ?_⟩
    have h1 : Tendsto (fun k ↦ |t - w_seq (φ k) i| - |w_seq (φ k) i|) atTop
        (𝓝 (h (lp.single 1 i t))) := by
      simpa only [Function.comp_def, metricFunctional_zero_lp_one_single] using
        (hw (lp.single 1 i t)).comp hφ.tendsto_atTop
    have h2 : Tendsto (fun k ↦ |t - w_seq (φ k) i| - |w_seq (φ k) i|) atTop
        (𝓝 (|t - z_i| - |z_i|)) :=
      (continuous_const.sub continuous_id).abs.sub continuous_id.abs
        |>.continuousAt.tendsto.comp hz
    exact tendsto_nhds_unique h1 h2
  choose z hz using hcoord
  have hcoord_lim : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ w_seq n i) atTop (𝓝 (z i)) := by
    intro i
    refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
    have hwi_le : ∀ k : ℕ, |w_seq (ψ k) i| ≤ max M 0 := fun k ↦
      (by simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm one_ne_zero (w_seq (ψ k)) i :
          |w_seq (ψ k) i| ≤ ‖w_seq (ψ k)‖).trans
        ((hw_bound (ψ k)).trans (le_max_left M 0))
    obtain ⟨z', χ, hχ, hz'⟩ := tendsto_subseq_of_abs_le hwi_le
    have h_eq : z' = z i := by
      refine eq_of_forall_abs_sub_eq fun t ↦ ?_
      have h1 : Tendsto (fun m ↦ |t - w_seq (ψ (χ m)) i| - |w_seq (ψ (χ m)) i|) atTop
          (𝓝 (|t - z'| - |z'|)) :=
        (continuous_const.sub continuous_id).abs.sub continuous_id.abs
          |>.continuousAt.tendsto.comp hz'
      have h2 : Tendsto (fun m ↦ |t - w_seq (ψ (χ m)) i| - |w_seq (ψ (χ m)) i|) atTop
          (𝓝 (h (lp.single 1 i t))) := by
        simpa only [Function.comp_def, metricFunctional_zero_lp_one_single] using
          (hw (lp.single 1 i t)).comp (hψ.comp hχ.tendsto_atTop)
      exact (tendsto_nhds_unique h1 h2).trans (hz i t)
    exact ⟨χ, h_eq ▸ hz'⟩
  have hz_mem : Memℓp z 1 := by
    refine memℓp_gen' (C := M) fun s ↦ ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    have hlim_s : Tendsto (fun n : ℕ ↦ ∑ i ∈ s, |w_seq n i|) atTop (𝓝 (∑ i ∈ s, |z i|)) :=
      tendsto_finsetSum s fun i _ ↦ (hcoord_lim i).abs
    refine le_of_tendsto hlim_s (Eventually.of_forall fun n ↦ ?_)
    have hsum_w := hasSum_abs_lp_one (w_seq n)
    exact (hsum_w.summable.sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans
      (hsum_w.tsum_eq.symm ▸ hw_bound n)
  let w : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨z, hz_mem⟩
  refine ⟨w, funext fun x ↦ ?_⟩
  have hLip : LipschitzWith 1 h :=
    Metric.lipschitzWith_one_of_mem_metricFunctionalSpace
      (Metric.subsetMetricFunctionalSpace_subset 0 X hh)
  have hx_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single 1 i (x i)) atTop (𝓝 x) :=
    (lp.hasSum_single ENNReal.one_ne_top x).tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ ↦ h (∑ i ∈ Finset.range N, lp.single 1 i (x i))) atTop (𝓝 (h x)) :=
    hLip.continuous.continuousAt.tendsto.comp hx_tend
  have h2 :
      Tendsto (fun N : ℕ ↦ Metric.metricFunctional 0 w (∑ i ∈ Finset.range N, lp.single 1 i (x i)))
        atTop (𝓝 (Metric.metricFunctional 0 w x)) :=
    (Metric.lipschitzWith_one_metricFunctional 0 w).continuous.continuousAt.tendsto.comp hx_tend
  have hfin : ∀ s : Finset ℕ,
      h (∑ i ∈ s, lp.single 1 i (x i)) =
        Metric.metricFunctional 0 w (∑ i ∈ s, lp.single 1 i (x i)) := by
    intro s
    rw [metricFunctional_zero_lp_one_sum_single]
    have ha : Tendsto (fun n ↦ Metric.metricFunctional 0 (w_seq n) (∑ i ∈ s, lp.single 1 i (x i)))
        atTop (𝓝 (h (∑ i ∈ s, lp.single 1 i (x i)))) := hw _
    have hb : Tendsto (fun n ↦ ∑ i ∈ s, Metric.metricFunctional 0 (w_seq n) (lp.single 1 i (x i)))
        atTop (𝓝 (∑ i ∈ s, Metric.metricFunctional 0 w (lp.single 1 i (x i)))) := by
      refine tendsto_finsetSum s fun i _ ↦ ?_
      simpa only [metricFunctional_zero_lp_one_single, hz i (x i), w, lp.coe_mk] using
        hw (lp.single 1 i (x i))
    simp_rw [metricFunctional_zero_lp_one_sum_single] at ha
    exact tendsto_nhds_unique ha hb
  simp_rw [hfin] at h1
  exact tendsto_nhds_unique h1 h2

/-- The real sequence space `ℓ¹(ℕ)` has the zero-free property (`Metric.HasZeroFreeProperty`). -/
public theorem hasZeroFreeProperty_one : Metric.HasZeroFreeProperty (lp (fun _ : ℕ ↦ ℝ) 1) := by
  rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
  refine ⟨0, fun h hh ↦ ?_⟩
  obtain ⟨I, ε, z, hε, rfl⟩ := mem_metricFunctionalSpace_one_iff.mp hh
  by_cases h0 : (0 : ℕ) ∈ I
  · let x : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
    refine ⟨x, ?_⟩
    rw [l1MetricFunctional_apply]
    have hfst : ∑' i : I, ε i * x i.val = ε ⟨0, h0⟩ := by
      rw [tsum_eq_single (⟨0, h0⟩ : I)]
      · simp only [x, lp.single_apply_self, mul_one]
      · intro i hi
        have hi0 : i.val ≠ 0 := fun heq ↦ hi (Subtype.ext heq)
        simp only [x, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 0 1 hi0, mul_zero]
    have hsnd : ∑' i : ↥Iᶜ, (|x i.val - z i| - |z i|) = 0 := by
      have hzero : ∀ i : ↥Iᶜ, |x i.val - z i| - |z i| = 0 := fun i ↦ by
        have hi0 : i.val ≠ 0 := fun heq ↦ i.property (heq ▸ h0)
        simp only [x, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 0 1 hi0,
          zero_sub, abs_neg, sub_self]
      simp_rw [hzero]
      exact tsum_zero
    rw [hfst, hsnd, add_zero]
    rcases hε ⟨0, h0⟩ with h1 | h1 <;> simp [h1]
  · let t : ℝ := if 0 ≤ z ⟨0, h0⟩ then -1 else 1
    let x : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 t
    refine ⟨x, ?_⟩
    rw [l1MetricFunctional_apply]
    have hfst : ∑' i : I, ε i * x i.val = 0 := by
      have hzero : ∀ i : I, ε i * x i.val = 0 := fun i ↦ by
        have hi0 : i.val ≠ 0 := fun heq ↦ h0 (heq ▸ i.property)
        simp only [x, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 0 t hi0, mul_zero]
      simp_rw [hzero]
      exact tsum_zero
    have hsnd : ∑' i : ↥Iᶜ, (|x i.val - z i| - |z i|) = 1 := by
      rw [tsum_eq_single (⟨0, h0⟩ : ↥Iᶜ)]
      · simp only [x, lp.single_apply_self]
        dsimp only [t]
        split_ifs with hz0
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg hz0]
          ring
        · push Not at hz0
          rw [abs_of_nonneg (by linarith), abs_of_neg hz0]
          ring
      · intro i hi
        have hi0 : i.val ≠ 0 := fun heq ↦ hi (Subtype.ext heq)
        simp only [x, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 0 t hi0,
          zero_sub, abs_neg, sub_self]
    rw [hfst, hsnd, zero_add]
    exact one_ne_zero

end LOne

end lp

@[expose] public section

namespace lp

/-! ### Metric functionals on `ℓᵖ(ℕ)` for `1 < p < ∞` -/

section LpOneLt

/-- The radial metric functional on `lp (fun _ : ℕ ↦ ℝ) p` associated to center
$z \in \ell^p(\mathbb{N})$ and radius parameter $c \in \mathbb{R}$, given by
$x \mapsto (\|x - z\|_p^p + c^p - \|z\|_p^p)^{1/p} - c$. -/
noncomputable def lpRadialMetricFunctional (p : ℝ≥0∞) (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) p) : ℝ :=
  (‖x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal) ^ (1 / p.toReal) - c

/-- Definitional unfolding of `lp.lpRadialMetricFunctional`. -/
theorem lpRadialMetricFunctional_def (p : ℝ≥0∞) (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) p) :
    lpRadialMetricFunctional p z c x =
      (‖x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal) ^ (1 / p.toReal) - c := rfl

/-- Evaluation formula for `lp.lpRadialMetricFunctional`. -/
@[simp, grind =] theorem lpRadialMetricFunctional_apply (p : ℝ≥0∞) (z : lp (fun _ : ℕ ↦ ℝ) p)
    (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) p) :
    lpRadialMetricFunctional p z c x =
      (‖x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal) ^ (1 / p.toReal) - c := rfl

/-- Evaluation of `lp.lpRadialMetricFunctional p z c` at $0$ when $1 < p < \infty$ and
$c \ge 0$. -/
theorem lpRadialMetricFunctional_apply_zero {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (z : lp (fun _ : ℕ ↦ ℝ) p) {c : ℝ} (hc : 0 ≤ c) :
    lpRadialMetricFunctional p z c 0 = 0 := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  rw [lpRadialMetricFunctional_apply, zero_sub, lp.norm_neg, add_sub_cancel_left, one_div,
    Real.rpow_rpow_inv hc hq.ne', sub_self]

/-- Continuity of `lp.lpRadialMetricFunctional p z c` on `lp (fun _ : ℕ ↦ ℝ) p` for
$1 < p < \infty$. -/
@[continuity, fun_prop] theorem continuous_lpRadialMetricFunctional {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ) :
    Continuous (lpRadialMetricFunctional p z c) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have h1 : Continuous fun x : lp (fun _ : ℕ ↦ ℝ) p ↦
      ‖x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal :=
    ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hq.le).add
      continuous_const |>.sub continuous_const
  exact (h1.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hq.le)).sub continuous_const

/-- For $1 < p < \infty$ and $\|z\|_p \le c$, a map $T : \ell^p(\mathbb{N}) \to \ell^p(\mathbb{N})$
is subinvariant with respect to `lp.lpRadialMetricFunctional p z c` if and only if
$\|T x - z\|_p \le \|x - z\|_p$ for all $x \in \ell^p(\mathbb{N})$. -/
theorem isSubinvariant_lpRadialMetricFunctional_iff {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {z : lp (fun _ : ℕ ↦ ℝ) p} {c : ℝ} (hzc : ‖z‖ ≤ c)
    (T : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p) :
    Metric.IsSubinvariant T (lpRadialMetricFunctional p z c) ↔ ∀ x, ‖T x - z‖ ≤ ‖x - z‖ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hcz : 0 ≤ c ^ p.toReal - ‖z‖ ^ p.toReal :=
    sub_nonneg.mpr (Real.rpow_le_rpow (lp.norm_nonneg' z) hzc hq.le)
  rw [Metric.isSubinvariant_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [lpRadialMetricFunctional_apply, sub_le_sub_iff_right]
  have hA1 : 0 ≤ ‖T x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal := by
    linarith [Real.rpow_nonneg (lp.norm_nonneg' (T x - z)) p.toReal]
  have hA2 : 0 ≤ ‖x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal := by
    linarith [Real.rpow_nonneg (lp.norm_nonneg' (x - z)) p.toReal]
  rw [Real.rpow_le_rpow_iff hA1 hA2 (one_div_pos.mpr hq)]
  have hle : ‖T x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal ≤
      ‖x - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal ↔
      ‖T x - z‖ ^ p.toReal ≤ ‖x - z‖ ^ p.toReal := by
    constructor <;> intro h <;> linarith
  rw [hle, Real.rpow_le_rpow_iff (lp.norm_nonneg' (T x - z)) (lp.norm_nonneg' (x - z)) hq]

private lemma norm_sub_rpow_eq_of_support_subset {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {y w : lp (fun _ : ℕ ↦ ℝ) p} {s : Finset ℕ} (hy : ∀ i ∉ s, y i = 0) :
    ‖y - w‖ ^ p.toReal =
      ‖w‖ ^ p.toReal + ∑ i ∈ s, (|y i - w i| ^ p.toReal - |w i| ^ p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hsum_yw : Summable (fun i : ℕ ↦ |y i - w i| ^ p.toReal) := by
    simpa only [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] using
      (lp.hasSum_norm hq (y - w)).summable
  have hsum_w : Summable (fun i : ℕ ↦ |w i| ^ p.toReal) := by
    simpa only [Real.norm_eq_abs] using (lp.hasSum_norm hq w).summable
  have hnorm_yw : ‖y - w‖ ^ p.toReal =
      (∑ i ∈ s, |y i - w i| ^ p.toReal) + ∑' i : ↥(s : Set ℕ)ᶜ, |y i - w i| ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hq (y - w)]
    simpa only [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] using
      (hsum_yw.sum_add_tsum_compl (s := s)).symm
  have hnorm_w : ‖w‖ ^ p.toReal =
      (∑ i ∈ s, |w i| ^ p.toReal) + ∑' i : ↥(s : Set ℕ)ᶜ, |w i| ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hq w]
    simpa only [Real.norm_eq_abs] using (hsum_w.sum_add_tsum_compl (s := s)).symm
  have htail : ∑' i : ↥(s : Set ℕ)ᶜ, |y i - w i| ^ p.toReal =
      ∑' i : ↥(s : Set ℕ)ᶜ, |w i| ^ p.toReal := by
    refine tsum_congr fun i ↦ ?_
    rw [hy i.val i.property, zero_sub, abs_neg]
  rw [hnorm_yw, htail, hnorm_w, Finset.sum_sub_distrib]
  ring

private noncomputable def oddRpow (r t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ r else -((-t) ^ r)

private lemma oddRpow_zero {r : ℝ} (hr : 0 < r) : oddRpow r 0 = 0 := by
  simp [oddRpow, Real.zero_rpow hr.ne']

private lemma abs_oddRpow (r t : ℝ) : |oddRpow r t| = |t| ^ r := by
  dsimp only [oddRpow]
  split_ifs with ht
  · rw [abs_of_nonneg (Real.rpow_nonneg ht r), abs_of_nonneg ht]
  · push Not at ht
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr ht).le r), abs_of_neg ht]

private lemma continuous_oddRpow {r : ℝ} (hr : 0 < r) : Continuous (oddRpow r) := by
  rw [← continuousOn_univ, ← @Set.Ici_union_Iic ℝ _ 0]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Ici isClosed_Iic
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Ici 0) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hr.le).continuousOn
    refine hcont.congr fun t ht ↦ ?_
    exact ite_eq_left ht
  · have hcont : ContinuousOn (fun t : ℝ ↦ -((-t) ^ r)) (Set.Iic 0) :=
      (continuous_id.neg.rpow_const fun _ ↦ Or.inr hr.le).neg.continuousOn
    refine hcont.congr fun t ht ↦ ?_
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact ite_eq_right (not_le.mpr hlt)
    · simp [oddRpow, Real.zero_rpow hr.ne']

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * oddRpow (q - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] (fun s : ℝ ↦ (-s) ^ q) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-t) ^ (q - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)
    have hval : q * (-t) ^ (q - 1) * (-1) = q * oddRpow (q - 1) t := by
      simp only [oddRpow, ite_eq_right (not_le.mpr ht)]
      ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  · rw [oddRpow_zero (sub_pos.mpr hq), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (|0 + h| ^ q - |0| ^ q)‖) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun h : ℝ ↦ |h| ^ (q - 1)) 0 :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hq).le).continuousAt
      have h0 : |0| ^ (q - 1) = (0 : ℝ) := by
        rw [abs_zero, Real.zero_rpow (sub_pos.mpr hq).ne']
      refine (h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [zero_add, abs_zero, Real.zero_rpow (zero_lt_one.trans hq).ne', sub_zero,
        smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) q),
        ← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hh), neg_add_eq_sub]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] (fun s : ℝ ↦ s ^ q) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hval : q * t ^ (q - 1) = q * oddRpow (q - 1) t := by
      simp only [oddRpow, ite_eq_left ht.le]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev

private lemma exists_hasDerivAt_eq_slope_of_lt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ ξ ∈ Set.Ioo a b, f b - f a = f' ξ * (b - a) := by
  let g : ℝ → ℝ := fun s ↦ f s * (b - a) - s * (f b - f a)
  have hgc : ContinuousOn g (Set.Icc a b) :=
    (hfc.mul continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  have hga : g a = g b := by
    dsimp only [g]
    ring
  have hgg' : ∀ x ∈ Set.Ioo a b, HasDerivAt g (f' x * (b - a) - (f b - f a)) x := by
    intro x hx
    have h1 := (hff' x hx).mul_const (b - a)
    have h2 := (hasDerivAt_id x).mul_const (f b - f a)
    convert h1.fun_sub h2 using 1
    · rfl
    · rw [one_mul]
  obtain ⟨ξ, hξ, hzero⟩ := exists_hasDerivAt_eq_zero hab hgc hga hgg'
  exact ⟨ξ, hξ, by linarith⟩

private lemma exists_abs_rpow_sub_eq {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    ∃ ξ : ℝ, |ξ - a| ≤ |b - a| ∧ |b| ^ q - |a| ^ q = q * oddRpow (q - 1) ξ * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope_of_lt hab
      (fun s _ ↦ (hasDerivAt_abs_rpow hq s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_abs_rpow hq s)
    refine ⟨ξ, ?_, hslope⟩
    rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hab)]
    linarith [hξ.2]
  · exact ⟨a, by simp⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope_of_lt hba
      (fun s _ ↦ (hasDerivAt_abs_rpow hq s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_abs_rpow hq s)
    refine ⟨ξ, ?_, by linarith⟩
    rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hba)]
    linarith [hξ.1]

private lemma oddRpow_div_pos {r : ℝ} {R : ℝ} (hR : 0 < R) (t : ℝ) :
    oddRpow r (t / R) = oddRpow r t / R ^ r := by
  dsimp only [oddRpow]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left (div_nonneg ht hR.le), ite_eq_left ht, Real.div_rpow ht hR.le]
  · have hnt : ¬(0 ≤ t / R) := fun h ↦ ht (by
      have hmul := mul_nonneg h hR.le
      rwa [div_mul_cancel₀ _ hR.ne'] at hmul)
    rw [ite_eq_right hnt, ite_eq_right ht, ← neg_div,
      Real.div_rpow (neg_nonneg.mpr (not_le.mp ht).le) hR.le, neg_div]

private lemma eq_lpRadialMetricFunctional_of_weak_and_norm_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ}
    (hh_cont : Continuous h) {w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    (hw : ∀ x, Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) x) atTop (𝓝 (h x)))
    {z : lp (fun _ : ℕ ↦ ℝ) p} {c : ℝ}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) (w n))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) z)))
    (hnorm : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 c)) :
    ‖z‖ ≤ c ∧ h = lpRadialMetricFunctional p z c := by
  have hzc : ‖z‖ ≤ c := by
    by_cases hz0 : z = 0
    · rw [hz0, lp.norm_zero]
      exact ge_of_tendsto hnorm (Eventually.of_forall fun n ↦ lp.norm_nonneg' (w n))
    · obtain ⟨f, hf_norm, hf_apply⟩ :=
        exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hz0)
      have hf_lim : Tendsto (fun n ↦ f (w n)) atTop (𝓝 (f z)) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak f
      rw [hf_apply] at hf_lim
      refine le_of_tendsto_of_tendsto' hf_lim hnorm fun n ↦ ?_
      calc f (w n) ≤ |f (w n)| := le_abs_self _
        _ ≤ ‖f‖ * ‖w n‖ := f.le_opNorm (w n)
        _ = ‖w n‖ := by rw [hf_norm, one_mul]
  refine ⟨hzc, funext fun x ↦ ?_⟩
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hcoord : ∀ i : ℕ, Tendsto (fun n ↦ w n i) atTop (𝓝 (z i)) := fun i ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p i)
  have hfin : ∀ s : Finset ℕ,
      h (∑ i ∈ s, lp.single p i (x i)) =
        lpRadialMetricFunctional p z c (∑ i ∈ s, lp.single p i (x i)) := by
    intro s
    set y : lp (fun _ : ℕ ↦ ℝ) p := ∑ i ∈ s, lp.single p i (x i)
    have hy_supp : ∀ i ∉ s, y i = 0 := by
      intro i hi
      simp only [y, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj ↦
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p j (x j) (ne_of_mem_of_not_mem hj hi).symm
    have hsum_lim : Tendsto
        (fun n ↦ ‖w n‖ ^ p.toReal + ∑ i ∈ s, (|y i - w n i| ^ p.toReal - |w n i| ^ p.toReal))
        atTop
        (𝓝 (c ^ p.toReal + ∑ i ∈ s, (|y i - z i| ^ p.toReal - |z i| ^ p.toReal))) := by
      refine (hnorm.rpow_const (Or.inr hq.le)).add (tendsto_finsetSum s fun i _ ↦ ?_)
      have ht1 : Tendsto (fun n ↦ |y i - w n i| ^ p.toReal) atTop (𝓝 (|y i - z i| ^ p.toReal)) :=
        (((continuous_const (X := ℝ)).sub (continuous_id (X := ℝ))).abs.rpow_const
          (fun _ ↦ Or.inr hq.le)).continuousAt.tendsto.comp (hcoord i)
      have ht2 : Tendsto (fun n ↦ |w n i| ^ p.toReal) atTop (𝓝 (|z i| ^ p.toReal)) :=
        ((continuous_id (X := ℝ)).abs.rpow_const
          (fun _ ↦ Or.inr hq.le)).continuousAt.tendsto.comp (hcoord i)
      exact ht1.sub ht2
    have hpow_lim : Tendsto (fun n ↦ ‖y - w n‖ ^ p.toReal) atTop
        (𝓝 (‖y - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal)) := by
      have heq_y : ‖y - z‖ ^ p.toReal + c ^ p.toReal - ‖z‖ ^ p.toReal =
          c ^ p.toReal + ∑ i ∈ s, (|y i - z i| ^ p.toReal - |z i| ^ p.toReal) := by
        rw [norm_sub_rpow_eq_of_support_subset hp1 hp_top hy_supp]
        ring
      rw [heq_y]
      refine hsum_lim.congr fun n ↦ ?_
      exact (norm_sub_rpow_eq_of_support_subset hp1 hp_top hy_supp (w := w n)).symm
    have hmf_lim : Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) y) atTop
        (𝓝 (lpRadialMetricFunctional p z c y)) := by
      have h1 := (hpow_lim.rpow_const (Or.inr (one_div_nonneg.mpr hq.le))).sub hnorm
      refine h1.congr fun n ↦ ?_
      rw [Metric.metricFunctional_apply, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg, one_div,
        Real.rpow_rpow_inv (lp.norm_nonneg' (y - w n)) hq.ne']
    exact tendsto_nhds_unique (hw y) hmf_lim
  have hx_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single p i (x i)) atTop (𝓝 x) :=
    (lp.hasSum_single hp_top x).tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ ↦ h (∑ i ∈ Finset.range N, lp.single p i (x i))) atTop (𝓝 (h x)) :=
    hh_cont.continuousAt.tendsto.comp hx_tend
  have h2 : Tendsto
      (fun N : ℕ ↦ lpRadialMetricFunctional p z c (∑ i ∈ Finset.range N, lp.single p i (x i)))
      atTop (𝓝 (lpRadialMetricFunctional p z c x)) :=
    (continuous_lpRadialMetricFunctional hp1 hp_top z c).continuousAt.tendsto.comp hx_tend
  simp_rw [hfin] at h1
  exact tendsto_nhds_unique h1 h2

private lemma tendsto_slope_one_add_rpow (q : ℝ) :
    Tendsto (fun t : ℝ ↦ if t = 0 then 1 / q else ((1 + t) ^ (1 / q) - 1) / t)
      (𝓝 0) (𝓝 (1 / q)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (1 / q)) (1 / q) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := 1 / q) (Or.inl (by norm_num))
    simpa only [id_eq, add_zero, Real.one_rpow, mul_one, one_mul] using h1
  have h_punc : Tendsto (fun t : ℝ ↦ if t = 0 then 1 / q else ((1 + t) ^ (1 / q) - 1) / t)
      (𝓝[≠] 0) (𝓝 (1 / q)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [ite_eq_right ht', zero_add, add_zero, Real.one_rpow, smul_eq_mul, inv_mul_eq_div]
  rw [Metric.tendsto_nhdsWithin_nhds] at h_punc
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := h_punc ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · simp [ht0, hε]
  · exact hδ_lim ht0 ht

private lemma rpow_sub_one_div_rpow_conj {q q' R t : ℝ} (hR : 0 < R)
    (hconj : (q - 1) * q' = q) :
    |-oddRpow (q - 1) (t / R)| ^ q' = (R ^ q)⁻¹ * |t| ^ q := by
  rw [abs_neg, abs_oddRpow, abs_div, abs_of_pos hR,
    Real.div_rpow (abs_nonneg t) hR.le,
    Real.div_rpow (Real.rpow_nonneg (abs_nonneg t) _) (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_mul hR.le, hconj, div_eq_inv_mul]

private lemma eq_dual_of_norm_tendsto_atTop {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ}
    (hh_cont : Continuous h) {w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    (hw : ∀ x, Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) x) atTop (𝓝 (h x)))
    (hnorm : Tendsto (fun n ↦ ‖w n‖) atTop atTop) :
    ∃ u : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p), ‖u‖ ≤ 1 ∧ h = u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hp' : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hp'_top : p.conjExponent ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp1).ne
  have hconj : p.toReal.HolderConjugate p.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'_top
  have hq' : 0 < p.conjExponent.toReal := hconj.symm.pos
  have hv_mem : ∀ n : ℕ,
      Memℓp (fun i : ℕ ↦ if ‖w n‖ = 0 then 0 else -oddRpow (p.toReal - 1) (w n i / ‖w n‖))
        p.conjExponent := by
    intro n
    by_cases hn0 : ‖w n‖ = 0
    · simp only [hn0, ↓reduceIte]
      exact zero_memℓp
    · simp only [hn0, ↓reduceIte]
      have hn_pos : 0 < ‖w n‖ := lt_of_le_of_ne (lp.norm_nonneg' (w n)) (Ne.symm hn0)
      have hsum_w : HasSum (fun i : ℕ ↦ ‖w n i‖ ^ p.toReal) (‖w n‖ ^ p.toReal) :=
        lp.hasSum_norm hq0 (w n)
      have hsum_v : HasSum (fun i : ℕ ↦
          ‖-oddRpow (p.toReal - 1) (w n i / ‖w n‖)‖ ^ p.conjExponent.toReal) 1 := by
        have h1 : (fun i : ℕ ↦
            ‖-oddRpow (p.toReal - 1) (w n i / ‖w n‖)‖ ^ p.conjExponent.toReal) =
            fun i : ℕ ↦ (‖w n‖ ^ p.toReal)⁻¹ * ‖w n i‖ ^ p.toReal := by
          ext i
          simp only [Real.norm_eq_abs]
          exact rpow_sub_one_div_rpow_conj hn_pos hconj.sub_one_mul_conj
        rw [h1]
        simpa only [inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos p.toReal).ne'] using
          hsum_w.mul_left (‖w n‖ ^ p.toReal)⁻¹
      exact (_root_.memℓp_gen_iff hq').2 hsum_v.summable
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) p.conjExponent := fun n ↦ ⟨_, hv_mem n⟩
  let u_seq : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p) := fun n ↦
    lp.dualEquiv ℝ ℕ p.conjExponent p hp_top (v n)
  have hu_norm : ∀ n : ℕ, ‖u_seq n‖ ≤ 1 := by
    intro n
    rw [(lp.dualEquiv ℝ ℕ p.conjExponent p hp_top).norm_map]
    by_cases hn0 : ‖w n‖ = 0
    · have hv0 : v n = 0 := lp.ext (funext fun i ↦ ite_eq_left hn0)
      rw [hv0, lp.norm_zero]
      exact zero_le_one
    · have hn_pos : 0 < ‖w n‖ := lt_of_le_of_ne (lp.norm_nonneg' (w n)) (Ne.symm hn0)
      have hsum_w : HasSum (fun i : ℕ ↦ ‖w n i‖ ^ p.toReal) (‖w n‖ ^ p.toReal) :=
        lp.hasSum_norm hq0 (w n)
      have hv_norm : ‖v n‖ ^ p.conjExponent.toReal = 1 := by
        rw [lp.norm_rpow_eq_tsum hq' (v n)]
        have h1 : (fun i : ℕ ↦ ‖v n i‖ ^ p.conjExponent.toReal) =
            fun i : ℕ ↦ (‖w n‖ ^ p.toReal)⁻¹ * ‖w n i‖ ^ p.toReal := by
          ext i
          have hvi : v n i = -oddRpow (p.toReal - 1) (w n i / ‖w n‖) := ite_eq_right hn0
          rw [hvi, Real.norm_eq_abs, Real.norm_eq_abs]
          exact rpow_sub_one_div_rpow_conj hn_pos hconj.sub_one_mul_conj
        rw [h1, (hsum_w.mul_left (‖w n‖ ^ p.toReal)⁻¹).tsum_eq,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos p.toReal).ne']
      rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' (v n)) zero_le_one hq', hv_norm, Real.one_rpow]
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) p) :=
    lp.separableSpace hp_top
  obtain ⟨φ, hφ_ball, ψ, hψ_mono, hψ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (lp (fun _ : ℕ ↦ ℝ) p) 0 1)
      (fun n ↦ by
        change StrongDual.toWeakDual (u_seq n) ∈
          WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p)) 1
        rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
        exact hu_norm n)
  let u : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p) := WeakDual.toStrongDual φ
  have hu_le : ‖u‖ ≤ 1 := by
    simpa only [u, Set.mem_preimage, mem_closedBall_zero_iff] using hφ_ball
  refine ⟨u, hu_le, funext fun x ↦ ?_⟩
  have hu_eval : ∀ y : lp (fun _ : ℕ ↦ ℝ) p,
      Tendsto (fun m ↦ u_seq (ψ m) y) atTop (𝓝 (u y)) := fun y ↦
    (WeakDual.continuous_eval continuous_id y).continuousAt.tendsto.comp hψ_lim
  have hfin : ∀ s : Finset ℕ,
      h (∑ i ∈ s, lp.single p i (x i)) = u (∑ i ∈ s, lp.single p i (x i)) := by
    intro s
    set y : lp (fun _ : ℕ ↦ ℝ) p := ∑ i ∈ s, lp.single p i (x i)
    have hy_supp : ∀ i ∉ s, y i = 0 := by
      intro i hi
      simp only [y, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj ↦
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p j (x j) (ne_of_mem_of_not_mem hj hi).symm
    let w' : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun m ↦ w (ψ m)
    have hw'_norm : Tendsto (fun m ↦ ‖w' m‖) atTop atTop := hnorm.comp hψ_mono.tendsto_atTop
    have hnum_lim : Tendsto
        (fun m ↦ (∑ i ∈ s, (|y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal)) /
          ‖w' m‖ ^ (p.toReal - 1))
        atTop (𝓝 (p.toReal * u y)) := by
      have hterm_lim : ∀ i ∈ s, Tendsto
          (fun m ↦ (|y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal) /
            ‖w' m‖ ^ (p.toReal - 1) -
            p.toReal * (-oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) * y i))
          atTop (𝓝 0) := by
        intro i _
        have h_ex : ∀ m : ℕ, ∃ ξ : ℝ,
            |ξ - w' m i| ≤ |y i| ∧
            |y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal =
              p.toReal * oddRpow (p.toReal - 1) ξ * (-y i) := by
          intro m
          obtain ⟨ξ, hξ1, hξ2⟩ := exists_abs_rpow_sub_eq hq (w' m i) (w' m i - y i)
          refine ⟨ξ, ?_, ?_⟩
          · simpa only [sub_sub_cancel_left, abs_neg] using hξ1
          · rw [abs_sub_comm (w' m i) (y i)] at hξ2
            convert hξ2 using 2
            ring
        choose ξ hξ_dist hξ_eq using h_ex
        have hunif : UniformContinuousOn (oddRpow (p.toReal - 1)) (Set.Icc (-2 : ℝ) 2) :=
          isCompact_Icc.uniformContinuousOn_of_continuous
            (continuous_oddRpow (sub_pos.mpr hq)).continuousOn
        rw [Metric.uniformContinuousOn_iff] at hunif
        rw [Metric.tendsto_atTop]
        intro ε hε
        by_cases hyi0 : y i = 0
        · refine ⟨0, fun m _ ↦ ?_⟩
          simp [hyi0, hε]
        · obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / (p.toReal * |y i|)) (by positivity)
          obtain ⟨M₁, hM₁⟩ :=
            eventually_atTop.mp (hw'_norm.eventually_ge_atTop (max 1 (2 * |y i| / min δ 1)))
          refine ⟨M₁, fun m hm ↦ ?_⟩
          have hm1 : 1 ≤ ‖w' m‖ := (le_max_left _ _).trans (hM₁ m hm)
          have hm_pos : 0 < ‖w' m‖ := zero_lt_one.trans_le hm1
          have hτ_abs : |w' m i / ‖w' m‖| ≤ 1 := by
            rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
            exact lp.norm_apply_le_norm hp0 (w' m) i
          have hτ_mem : w' m i / ‖w' m‖ ∈ Set.Icc (-2 : ℝ) 2 := by
            rw [Set.mem_Icc, ← abs_le]
            linarith
          have h_diff_lt : |ξ m / ‖w' m‖ - w' m i / ‖w' m‖| < min δ 1 := by
            rw [← sub_div, abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
            have hle_m : 2 * |y i| / min δ 1 ≤ ‖w' m‖ := (le_max_right _ _).trans (hM₁ m hm)
            have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
            rw [div_le_iff₀ hmin_pos] at hle_m
            have hyi_pos : 0 < |y i| := abs_pos.mpr hyi0
            linarith [hξ_dist m]
          have hξ_mem : ξ m / ‖w' m‖ ∈ Set.Icc (-2 : ℝ) 2 := by
            rw [Set.mem_Icc, ← abs_le]
            have h1 : |ξ m / ‖w' m‖| ≤ |ξ m / ‖w' m‖ - w' m i / ‖w' m‖| + |w' m i / ‖w' m‖| := by
              simpa only [sub_add_cancel] using
                abs_add_le (ξ m / ‖w' m‖ - w' m i / ‖w' m‖) (w' m i / ‖w' m‖)
            have h2 : min δ 1 ≤ 1 := min_le_right δ 1
            linarith
          have h_unif_m :
              |oddRpow (p.toReal - 1) (ξ m / ‖w' m‖) -
                oddRpow (p.toReal - 1) (w' m i / ‖w' m‖)| < ε / (p.toReal * |y i|) := by
            simpa only [Real.dist_eq] using
              hδ_unif (ξ m / ‖w' m‖) hξ_mem (w' m i / ‖w' m‖) hτ_mem
                (by simpa only [Real.dist_eq] using h_diff_lt.trans_le (min_le_left δ 1))
          have hterm_eq :
              (|y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal) / ‖w' m‖ ^ (p.toReal - 1) -
                p.toReal * (-oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) * y i) =
              p.toReal * (-y i) *
                (oddRpow (p.toReal - 1) (ξ m / ‖w' m‖) -
                  oddRpow (p.toReal - 1) (w' m i / ‖w' m‖)) := by
            rw [hξ_eq m, oddRpow_div_pos hm_pos (ξ m)]
            have hpow_ne : ‖w' m‖ ^ (p.toReal - 1) ≠ 0 :=
              (Real.rpow_pos_of_pos hm_pos (p.toReal - 1)).ne'
            field_simp [hpow_ne]
            ring
          rw [Real.dist_eq, sub_zero, hterm_eq, abs_mul, abs_mul, abs_neg,
            abs_of_pos hq0]
          calc p.toReal * |y i| *
                |oddRpow (p.toReal - 1) (ξ m / ‖w' m‖) -
                  oddRpow (p.toReal - 1) (w' m i / ‖w' m‖)|
              < (p.toReal * |y i|) * (ε / (p.toReal * |y i|)) := by
                gcongr
            _ = ε := mul_div_cancel₀ ε (by positivity)
      have hsum_diff : Tendsto
          (fun m ↦ (∑ i ∈ s, (|y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal)) /
            ‖w' m‖ ^ (p.toReal - 1) -
            p.toReal * ∑ i ∈ s, (-oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) * y i))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ ∑ i ∈ s,
            ((|y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal) / ‖w' m‖ ^ (p.toReal - 1) -
              p.toReal * (-oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) * y i)))
            atTop (𝓝 0) := by
          simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hterm_lim
        refine h1.congr fun m ↦ ?_
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      have hu_ev : ∀ᶠ m : ℕ in atTop,
          p.toReal * ∑ i ∈ s, (-oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) * y i) =
            p.toReal * u_seq (ψ m) y := by
        filter_upwards [(tendsto_atTop.mp hw'_norm) 1] with m hm1
        congr 1
        rw [lp.dualEquiv_apply]
        have htsum : ∑' i : ℕ, v (ψ m) i * y i = ∑ i ∈ s, v (ψ m) i * y i :=
          tsum_eq_sum fun i hi ↦ by rw [hy_supp i hi, mul_zero]
        rw [htsum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm0 : ‖w' m‖ ≠ 0 := (zero_lt_one.trans_le hm1).ne'
        have hvn : v (ψ m) i = -oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) := ite_eq_right hm0
        rw [hvn]
      have hpu_lim : Tendsto
          (fun m ↦ p.toReal * ∑ i ∈ s, (-oddRpow (p.toReal - 1) (w' m i / ‖w' m‖) * y i))
          atTop (𝓝 (p.toReal * u y)) :=
        ((hu_eval y).const_mul p.toReal).congr' (hu_ev.mono fun _ h ↦ h.symm)
      simpa only [zero_add] using (hsum_diff.add hpu_lim).congr fun m ↦ sub_add_cancel _ _
    let num : ℕ → ℝ := fun m ↦ ∑ i ∈ s, (|y i - w' m i| ^ p.toReal - |w' m i| ^ p.toReal)
    let δ : ℕ → ℝ := fun m ↦ num m / ‖w' m‖ ^ p.toReal
    have hRδ_lim : Tendsto (fun m ↦ ‖w' m‖ * δ m) atTop (𝓝 (p.toReal * u y)) := by
      refine hnum_lim.congr' ?_
      filter_upwards [(tendsto_atTop.mp hw'_norm) 1] with m hm1
      have hm_pos : 0 < ‖w' m‖ := zero_lt_one.trans_le hm1
      have hpow : ‖w' m‖ ^ p.toReal = ‖w' m‖ ^ (p.toReal - 1) * ‖w' m‖ := by
        rw [← Real.rpow_add_one hm_pos.ne', sub_add_cancel]
      dsimp only [δ, num]
      rw [hpow]
      field_simp [hm_pos.ne']
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      have hinv : Tendsto (fun m ↦ ‖w' m‖⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hw'_norm
      have hmul : Tendsto (fun m ↦ (‖w' m‖ * δ m) * ‖w' m‖⁻¹) atTop (𝓝 ((p.toReal * u y) * 0)) :=
        hRδ_lim.mul hinv
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [(tendsto_atTop.mp hw'_norm) 1] with m hm1
      have hm_ne : ‖w' m‖ ≠ 0 := (zero_lt_one.trans_le hm1).ne'
      rw [mul_comm ‖w' m‖ (δ m), mul_inv_cancel_right₀ hm_ne]
    let slope : ℝ → ℝ := fun t ↦ if t = 0 then 1 / p.toReal else ((1 + t) ^ (1 / p.toReal) - 1) / t
    have hslope_lim : Tendsto (fun m ↦ slope (δ m)) atTop (𝓝 (1 / p.toReal)) :=
      (tendsto_slope_one_add_rpow p.toReal).comp hδ_lim
    have hmf_lim : Tendsto (fun m ↦ ‖y - w' m‖ - ‖w' m‖) atTop (𝓝 (u y)) := by
      have hprod : Tendsto (fun m ↦ (‖w' m‖ * δ m) * slope (δ m)) atTop
          (𝓝 ((p.toReal * u y) * (1 / p.toReal))) :=
        hRδ_lim.mul hslope_lim
      have hval : (p.toReal * u y) * (1 / p.toReal) = u y := by
        field_simp [hq0.ne']
      rw [hval] at hprod
      refine hprod.congr' ?_
      have hev_δ : ∀ᶠ m : ℕ in atTop, -1 ≤ δ m := by
        have hmem : Set.Ici (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ici_mem_nhds (by norm_num)
        exact hδ_lim.eventually hmem
      filter_upwards [(tendsto_atTop.mp hw'_norm) 1, hev_δ] with m hm1 hmδ
      have hm_pos : 0 < ‖w' m‖ := zero_lt_one.trans_le hm1
      have h1δ : 0 ≤ 1 + δ m := by linarith
      have hnorm_eq : ‖y - w' m‖ ^ p.toReal = ‖w' m‖ ^ p.toReal * (1 + δ m) := by
        rw [norm_sub_rpow_eq_of_support_subset hp1 hp_top hy_supp]
        change ‖w' m‖ ^ p.toReal + num m = ‖w' m‖ ^ p.toReal * (1 + num m / ‖w' m‖ ^ p.toReal)
        have hpow_ne : ‖w' m‖ ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hm_pos p.toReal).ne'
        field_simp [hpow_ne]
      have hnorm_yw : ‖y - w' m‖ = ‖w' m‖ * (1 + δ m) ^ (1 / p.toReal) := by
        calc ‖y - w' m‖ = (‖y - w' m‖ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [one_div, Real.rpow_rpow_inv (lp.norm_nonneg' (y - w' m)) hq0.ne']
          _ = (‖w' m‖ ^ p.toReal * (1 + δ m)) ^ (1 / p.toReal) := by rw [hnorm_eq]
          _ = (‖w' m‖ ^ p.toReal) ^ (1 / p.toReal) * (1 + δ m) ^ (1 / p.toReal) :=
              Real.mul_rpow (Real.rpow_nonneg hm_pos.le p.toReal) h1δ
          _ = ‖w' m‖ * (1 + δ m) ^ (1 / p.toReal) := by
              rw [one_div, Real.rpow_rpow_inv hm_pos.le hq0.ne']
      have hslope_eq : (1 + δ m) ^ (1 / p.toReal) - 1 = δ m * slope (δ m) := by
        dsimp only [slope]
        split_ifs with h0
        · simp [h0]
        · rw [mul_div_cancel₀ _ h0]
      symm
      calc ‖y - w' m‖ - ‖w' m‖
          = ‖w' m‖ * (1 + δ m) ^ (1 / p.toReal) - ‖w' m‖ := by rw [hnorm_yw]
        _ = ‖w' m‖ * ((1 + δ m) ^ (1 / p.toReal) - 1) := by ring
        _ = ‖w' m‖ * (δ m * slope (δ m)) := by rw [hslope_eq]
        _ = (‖w' m‖ * δ m) * slope (δ m) := by ring
    have hmf_eq : ∀ m : ℕ, Metric.metricFunctional 0 (w (ψ m)) y = ‖y - w' m‖ - ‖w' m‖ := by
      intro m
      rw [Metric.metricFunctional_apply, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]
    have h_hy : Tendsto (fun m ↦ ‖y - w' m‖ - ‖w' m‖) atTop (𝓝 (h y)) :=
      ((hw y).comp hψ_mono.tendsto_atTop).congr fun m ↦ hmf_eq m
    exact tendsto_nhds_unique h_hy hmf_lim
  have hx_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single p i (x i)) atTop (𝓝 x) :=
    (lp.hasSum_single hp_top x).tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ ↦ h (∑ i ∈ Finset.range N, lp.single p i (x i))) atTop (𝓝 (h x)) :=
    hh_cont.continuousAt.tendsto.comp hx_tend
  have h2 : Tendsto (fun N : ℕ ↦ u (∑ i ∈ Finset.range N, lp.single p i (x i))) atTop (𝓝 (u x)) :=
    u.continuous.continuousAt.tendsto.comp hx_tend
  simp_rw [hfin] at h1
  exact tendsto_nhds_unique h1 h2

private lemma radial_of_bounded_seq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ} (hh_cont : Continuous h)
    {w : ℕ → lp (fun _ : ℕ ↦ ℝ) p} (hw_bdd : Bornology.IsBounded (Set.range w))
    (hw : ∀ x, Tendsto (fun n ↦ Metric.metricFunctional 0 (w n) x) atTop (𝓝 (h x))) :
    ∃ (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ),
      ‖z‖ ≤ c ∧ h = lpRadialMetricFunctional p z c := by
  have hcomp : IsCompact (closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) '' Set.range w)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (lp.surjective_inclusionInDoubleDual hp1 hp_top) hw_bdd
  obtain ⟨z, φ, hφ_mono, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (fun n ↦ Set.mem_range_self n)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw_bdd
  obtain ⟨c, ψ, hψ_mono, hnorm⟩ := tendsto_subseq_of_abs_le (a := fun k : ℕ ↦ ‖w (φ k)‖)
    (M := max M 0) fun k ↦ by
      rw [abs_of_nonneg (lp.norm_nonneg' _)]
      exact (hM (w (φ k)) (Set.mem_range_self (φ k))).trans (le_max_left M 0)
  have hweak' : Tendsto (fun m ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) (w (φ (ψ m))))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) z)) :=
    hweak.comp hψ_mono.tendsto_atTop
  have hw' : ∀ x, Tendsto (fun m ↦ Metric.metricFunctional 0 (w (φ (ψ m))) x) atTop (𝓝 (h x)) :=
    fun x ↦ (hw x).comp (hφ_mono.comp hψ_mono).tendsto_atTop
  obtain ⟨hzc, heq⟩ := eq_lpRadialMetricFunctional_of_weak_and_norm_tendsto
    hp1 hp_top hh_cont hw' hweak' hnorm
  exact ⟨z, c, hzc, heq⟩

/-- **Classification of metric functionals on `ℓᵖ(ℕ)` ($1 < p < \infty$)**: every element $h$ of
`Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) p)` is either a continuous linear
functional $u$ with $\|u\| \le 1$ or a radial metric functional
`lp.lpRadialMetricFunctional p z c` with $\|z\|_p \le c$. -/
theorem mem_metricFunctionalSpace_of_one_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ}
    (hh : h ∈ Metric.MetricFunctionalSpace (0 : lp (fun _ : ℕ ↦ ℝ) p)) :
    (∃ u : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) p), ‖u‖ ≤ 1 ∧ h = u) ∨
      (∃ (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ),
        ‖z‖ ≤ c ∧ h = lpRadialMetricFunctional p z c) := by
  have hh_cont : Continuous h :=
    (Metric.lipschitzWith_one_of_mem_metricFunctionalSpace hh).continuous
  rw [metricFunctionalSpace_eq_subsetMetricFunctionalSpace_univ] at hh
  obtain ⟨w, -, hw⟩ := exists_seq_tendsto_of_mem_subsetMetricFunctionalSpace hp_top hh
  by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)
  · right
    obtain ⟨M, hM⟩ := hbdd
    have hw_bdd : Bornology.IsBounded (Set.range w) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨M, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hM (Set.mem_range_self n)
    exact radial_of_bounded_seq hp1 hp_top hh_cont hw_bdd hw
  · left
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨φ, hφ_mono, hφ_ge⟩ :=
      exists_strictMono_of_step (fun k n ↦ (k : ℝ) ≤ ‖w n‖) fun N k ↦ by
        let S : Finset ℝ := (Finset.range (N + 1)).image (fun n ↦ ‖w n‖)
        let M : ℝ := max (k : ℝ) (if hS : S.Nonempty then S.max' hS else 0)
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hbdd M
        refine ⟨n, ?_, (le_max_left _ _).trans hn.le⟩
        by_contra hle
        have hmem : ‖w n‖ ∈ S := Finset.mem_image_of_mem (fun m ↦ ‖w m‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
        have hne : S.Nonempty := ⟨‖w n‖, hmem⟩
        have hleM : ‖w n‖ ≤ M := by
          dsimp only [M]
          refine le_trans (by rw [dite_eq_left hne]; exact Finset.le_max' S (‖w n‖) hmem)
            (le_max_right _ _)
        linarith
    have hnorm : Tendsto (fun k : ℕ ↦ ‖w (φ k)‖) atTop atTop :=
      tendsto_atTop_mono hφ_ge tendsto_natCast_atTop_atTop
    have hw' : ∀ x, Tendsto (fun k ↦ Metric.metricFunctional 0 (w (φ k)) x) atTop (𝓝 (h x)) :=
      fun x ↦ (hw x).comp hφ_mono.tendsto_atTop
    exact eq_dual_of_norm_tendsto_atTop hp1 hp_top hh_cont hw' hnorm

/-- **Bounded-subset metric functionals on `ℓᵖ(ℕ)` ($1 < p < \infty$)**: for any bounded subset
$X \subseteq \ell^p(\mathbb{N})$, every functional in `Metric.subsetMetricFunctionalSpace 0 X`
is of the radial form `lp.lpRadialMetricFunctional p z c` with $\|z\|_p \le c$. -/
theorem mem_subsetMetricFunctionalSpace_of_isBounded {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {X : Set (lp (fun _ : ℕ ↦ ℝ) p)}
    (hX : Bornology.IsBounded X) {h : lp (fun _ : ℕ ↦ ℝ) p → ℝ}
    (hh : h ∈ Metric.subsetMetricFunctionalSpace 0 X) :
    ∃ (z : lp (fun _ : ℕ ↦ ℝ) p) (c : ℝ),
      ‖z‖ ≤ c ∧ h = lpRadialMetricFunctional p z c := by
  have hh_cont : Continuous h :=
    (Metric.lipschitzWith_one_of_mem_metricFunctionalSpace
      (Metric.subsetMetricFunctionalSpace_subset 0 X hh)).continuous
  obtain ⟨w, hwX, hw⟩ := exists_seq_tendsto_of_mem_subsetMetricFunctionalSpace hp_top hh
  exact radial_of_bounded_seq hp1 hp_top hh_cont (hX.subset (Set.range_subset_iff.mpr hwX)) hw

end LpOneLt

end lp
