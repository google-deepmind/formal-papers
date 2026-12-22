module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Order.Filter.ENNReal
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Saint Raymond–Tricot Centered Hausdorff Pre-Measure and Measure

This module develops Saint Raymond and Tricot's (1988) $s$-dimensional centered Hausdorff
pre-measure $C_0^s$, step-2 centered Hausdorff outer measure, and Borel measure $C^s$.

Given a subset $S$ of a pseudometric space $X$ and a scale $\delta \in \mathbb{R}$, a countable
centered $\delta$-cover (`PaperLib.Metric.IsCenteredClosedBallCover`) covers $S$ by closed balls
$\overline{B}(x_n, r_n)$ with centers $x_n \in S$ and positive radii satisfying $2 r_n \le \delta$.
Taking the infimum of $\sum_n (2 r_n)^s$ yields the $\delta$-scale centered pre-measure
$C_\delta^s(S)$ (`PaperLib.MeasureTheory.centeredHausdorffPreMeasureAux`), and passing to the
small-scale limit $\sup_{\delta > 0} C_\delta^s(S)$ defines the centered Hausdorff pre-measure
$C_0^s(S)$ (`PaperLib.MeasureTheory.centeredHausdorffPreMeasure`).

Because centers must lie in the covered set, $C_0^s$ is countably subadditive and satisfies the
closure inequality $C_0^s(E) \le C_0^s(\overline{E})$ for $s \ge 0$, yet need not be monotone with
respect to set inclusion. Regularizing via subsets $C^s(A) := \sup_{E \subseteq A} C_0^s(E)$
produces a metric outer measure (`PaperLib.MeasureTheory.centeredHausdorffOuterMeasure`) and an
induced Borel measure (`PaperLib.MeasureTheory.centeredHausdorffMeasure`) satisfying the
closed-subset supremum formula
$C^s(A) = \sup\{C_0^s(F) : F \subseteq A,\; F \text{ closed}\}$ for closed sets and for Borel sets
of finite measure, sharp centered Vitali upper-density domination without covering-constant loss,
the two-sided Hausdorff sandwich $\mu_{\mathrm{H}}^s \le C^s \le 2^s \mu_{\mathrm{H}}^s$, global
Lipschitz and bijective similarity scaling, and exact evaluation $C_0^1([0, 1]) = C^1([0, 1]) = 1$
on $\mathbb{R}$.

## Main declarations

- `PaperLib.Metric.IsCenteredClosedBallCover`, `PaperLib.Metric.isCenteredClosedBallCover_def`,
  `PaperLib.Metric.isCenteredClosedBallCover_iff`,
  `PaperLib.Metric.IsCenteredClosedBallCover.mono_scale`,
  `PaperLib.Metric.isCenteredClosedBallCover_empty`
- `PaperLib.MeasureTheory.centeredHausdorffPreMeasureAux`,
  `PaperLib.MeasureTheory.centeredHausdorffPreMeasure`,
  `PaperLib.MeasureTheory.centeredHausdorffPreMeasureAux_eq_iInf_seq`,
  `PaperLib.MeasureTheory.tendsto_centeredHausdorffPreMeasureAux`,
  `PaperLib.MeasureTheory.centeredHausdorffPreMeasure_iUnion_nat_le`,
  `PaperLib.MeasureTheory.centeredHausdorffPreMeasure_le_closure`
- `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure`,
  `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure_isMetric`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure_apply_measurable`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure_eq_iSup_isClosed_of_isClosed`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure_eq_iSup_isClosed_of_ne_top`
- `PaperLib.MeasureTheory.Measure.mul_centeredHausdorffPreMeasure_le_measure_of_isOpen`,
  `PaperLib.MeasureTheory.Measure.mul_centeredHausdorffPreMeasure_le_measure`
- `PaperLib.MeasureTheory.hausdorffMeasure_le_centeredHausdorffPreMeasure`,
  `PaperLib.MeasureTheory.hausdorffMeasure_le_centeredHausdorffMeasure`,
  `PaperLib.MeasureTheory.centeredHausdorffPreMeasure_le_two_rpow_mul_hausdorffMeasure`,
  `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure_le_two_rpow_mul_hausdorffMeasure`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure`
- `PaperLib.LipschitzWith.centeredHausdorffPreMeasure_image_le`,
  `PaperLib.LipschitzWith.centeredHausdorffOuterMeasure_image_le`,
  `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure_image_similarity_bijective`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure_image_similarity_bijective`
- `PaperLib.MeasureTheory.centeredHausdorffPreMeasure_one_Icc_zero_one`,
  `PaperLib.MeasureTheory.centeredHausdorffMeasure_one_Icc_zero_one`

## References

- X. Saint Raymond and C. Tricot, *Packing regularity of sets in $n$-space*, Math. Proc. Cambridge
  Philos. Soc. **103** (1988), 133–145, `doi:10.1017/s0305004100064690`.
- B. Franchi, R. Serapioni, and F. Serra Cassano, *Area formula for centered Hausdorff measures in
  metric spaces*, Nonlinear Anal. **126** (2015), 218–233, `doi:10.1016/j.na.2015.02.008`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  `doi:10.1017/cbo9780511623813`, ISBN 0-521-46576-1.
* Marta Llorente, María Eugenia Mera, Manuel Morán, *On the Centred Hausdorff Measure of the
  Sierpinski Gasket*, arXiv:2301.08298 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib

/-! ### Centered Closed-Ball Covers -/

namespace Metric

section CenteredClosedBallCover

variable {X : Type*} [PseudoMetricSpace X]

/-- A countable centered $\delta$-closed-ball cover of $S \subseteq X$, represented by
`c : ℕ → Option (X × ℝ)` where each active entry `some (x, r)` has center $x \in S$ and positive
radius $r > 0$ satisfying $2 r \le \delta$, and `none` contributes the empty set. -/
def IsCenteredClosedBallCover (δ : ℝ) (S : Set X) (c : ℕ → Option (X × ℝ)) : Prop :=
  (∀ n x r, c n = some (x, r) → x ∈ S ∧ 0 < r ∧ 2 * r ≤ δ) ∧
    S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2

/-- Definitional unfolding of `PaperLib.Metric.IsCenteredClosedBallCover`. -/
theorem isCenteredClosedBallCover_def (δ : ℝ) (S : Set X) (c : ℕ → Option (X × ℝ)) :
    IsCenteredClosedBallCover δ S c =
      ((∀ n x r, c n = some (x, r) → x ∈ S ∧ 0 < r ∧ 2 * r ≤ δ) ∧
        S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2) := by rfl

/-- Characterization of `PaperLib.Metric.IsCenteredClosedBallCover`. -/
@[grind =]
theorem isCenteredClosedBallCover_iff {δ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)} :
    IsCenteredClosedBallCover δ S c ↔
      (∀ n x r, c n = some (x, r) → x ∈ S ∧ 0 < r ∧ 2 * r ≤ δ) ∧
        S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2 := Iff.rfl

/-- Monotonicity of `PaperLib.Metric.IsCenteredClosedBallCover` in the scale bound
$\delta_1 \le \delta_2$. -/
theorem IsCenteredClosedBallCover.mono_scale {δ₁ δ₂ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsCenteredClosedBallCover δ₁ S c) (hδ : δ₁ ≤ δ₂) :
    IsCenteredClosedBallCover δ₂ S c :=
  ⟨fun n x r hcn ↦
    let ⟨hx, hr0, hrδ⟩ := hc.1 n x r hcn
    ⟨hx, hr0, hrδ.trans hδ⟩, hc.2⟩

/-- The empty family `fun _ ↦ none` is a centered $\delta$-closed-ball cover of $\emptyset$. -/
theorem isCenteredClosedBallCover_empty (δ : ℝ) :
    IsCenteredClosedBallCover δ (∅ : Set X) (fun _ ↦ none) :=
  ⟨fun _ _ _ h ↦ by simp at h, Set.empty_subset _⟩

end CenteredClosedBallCover

end Metric

/-! ### Centered Hausdorff Pre-Measure -/

namespace MeasureTheory

open _root_.MeasureTheory

section CenteredHausdorffPreMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\delta$-scale $s$-dimensional centered Hausdorff pre-measure $C_\delta^s(S)$ of a subset
$S \subseteq X$, taking the infimum of $\sum_n (2 r_n)^s$ over all centered $\delta$-closed-ball
covers of $S$. -/
noncomputable def centeredHausdorffPreMeasureAux (s δ : ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (X × ℝ)) (_ : Metric.IsCenteredClosedBallCover δ S c),
    ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s

/-- Definitional unfolding of `PaperLib.MeasureTheory.centeredHausdorffPreMeasureAux`. -/
theorem centeredHausdorffPreMeasureAux_def (s δ : ℝ) (S : Set X) :
    centeredHausdorffPreMeasureAux s δ S =
      ⨅ (c : ℕ → Option (X × ℝ)) (_ : Metric.IsCenteredClosedBallCover δ S c),
        ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by rfl

@[simp]
theorem centeredHausdorffPreMeasureAux_empty (s δ : ℝ) :
    centeredHausdorffPreMeasureAux s δ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [centeredHausdorffPreMeasureAux_def]
  exact (iInf₂_le (fun _ ↦ none) (Metric.isCenteredClosedBallCover_empty δ)).trans_eq (by simp)

/-- Antitonicity of `PaperLib.MeasureTheory.centeredHausdorffPreMeasureAux` with respect to the
scale bound: $\delta_1 \le \delta_2$ implies $C_{\delta_2}^s(S) \le C_{\delta_1}^s(S)$. -/
theorem centeredHausdorffPreMeasureAux_anti_scale {s δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (S : Set X) :
    centeredHausdorffPreMeasureAux s δ₂ S ≤ centeredHausdorffPreMeasureAux s δ₁ S := by
  rw [centeredHausdorffPreMeasureAux_def, centeredHausdorffPreMeasureAux_def]
  exact le_iInf₂ fun c hc ↦ iInf₂_le c (hc.mono_scale hδ)

/-- Countable subadditivity of `PaperLib.MeasureTheory.centeredHausdorffPreMeasureAux` at any
fixed scale $\delta \in \mathbb{R}$. -/
theorem centeredHausdorffPreMeasureAux_iUnion_nat_le (s δ : ℝ) (S : ℕ → Set X) :
    centeredHausdorffPreMeasureAux s δ (⋃ k, S k) ≤
      ∑' k, centeredHausdorffPreMeasureAux s δ (S k) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη hsum_ne ↦ ?_
  obtain ⟨η', hη'_pos, hη'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hη.ne') ℕ
  have hcover : ∀ k, ∃ c : ℕ → Option (X × ℝ),
      Metric.IsCenteredClosedBallCover δ (S k) c ∧
        (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
          centeredHausdorffPreMeasureAux s δ (S k) + η' k := fun k ↦ by
    have hk_ne : centeredHausdorffPreMeasureAux s δ (S k) ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_ne.ne
        (le_tsum (fun m ↦ centeredHausdorffPreMeasureAux s δ (S m)) k)
    have hlt := ENNReal.lt_add_right hk_ne (ENNReal.coe_ne_zero.mpr (hη'_pos k).ne')
    rw [centeredHausdorffPreMeasureAux_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c, hc, hcsum⟩ := hlt
    exact ⟨c, hc, hcsum.le⟩
  choose c hc_cov hc_sum using hcover
  let e := Nat.pairEquiv
  let c' : ℕ → Option (X × ℝ) := fun m ↦ c (e.symm m).1 (e.symm m).2
  have hc'_cov : Metric.IsCenteredClosedBallCover δ (⋃ k, S k) c' := by
    refine ⟨fun m x r hm ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hxS, hr0, hrδ⟩ := (hc_cov (e.symm m).1).1 (e.symm m).2 x r hm
      exact ⟨subset_iUnion S (e.symm m).1 hxS, hr0, hrδ⟩
    · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
      obtain ⟨n, hxn⟩ := mem_iUnion.mp ((hc_cov k).2 hxk)
      exact mem_iUnion.mpr ⟨e (k, n), by simpa [c', Equiv.symm_apply_apply] using hxn⟩
  have hsum_c' :
      (∑' m, Option.elim (c' m) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) =
        ∑' k, ∑' n, Option.elim (c k n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
    dsimp only [c']
    rw [e.symm.tsum_eq (fun p : ℕ × ℕ ↦
      Option.elim (c p.1 p.2) 0 fun q ↦ ENNReal.ofReal (2 * q.2) ^ s)]
    exact tsum_prod'
  calc centeredHausdorffPreMeasureAux s δ (⋃ k, S k)
      ≤ ∑' m, Option.elim (c' m) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
          rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le c' hc'_cov
    _ = ∑' k, ∑' n, Option.elim (c k n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := hsum_c'
    _ ≤ ∑' k, (centeredHausdorffPreMeasureAux s δ (S k) + η' k) := tsum_le_tsum hc_sum
    _ = (∑' k, centeredHausdorffPreMeasureAux s δ (S k)) + ∑' k, (η' k : ℝ≥0∞) := tsum_add
    _ ≤ (∑' k, centeredHausdorffPreMeasureAux s δ (S k)) + η := by gcongr

/-- For a nonempty set $S \subseteq X$ and exponent $s > 0$, $C_\delta^s(S)$ coincides with the
infimum of $\sum_i (2 r_i)^s$ over infinite sequences of centers $x : \mathbb{N} \to X$ in $S$ and
radii $r : \mathbb{N} \to \mathbb{R}$ satisfying $0 < r_i$, $2 r_i \le \delta$, and
$S \subseteq \bigcup_i \overline{B}(x_i, r_i)$. -/
theorem centeredHausdorffPreMeasureAux_eq_iInf_seq {s : ℝ} (hs : 0 < s) (δ : ℝ) {S : Set X}
    (hS : S.Nonempty) :
    centeredHausdorffPreMeasureAux s δ S =
      ⨅ (x : ℕ → X) (r : ℕ → ℝ) (_ : ∀ i, x i ∈ S ∧ 0 < r i ∧ 2 * r i ≤ δ)
        (_ : S ⊆ ⋃ i, Metric.closedBall (x i) (r i)),
        ∑' i, ENNReal.ofReal (2 * r i) ^ s := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x r ↦ le_iInf₂ fun hxr hcov ↦ ?_
    rw [centeredHausdorffPreMeasureAux_def]
    refine (iInf₂_le (fun i ↦ some (x i, r i)) ⟨fun i y ρ h ↦ ?_, ?_⟩).trans_eq (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hxr i
    · simpa using hcov
  · rw [centeredHausdorffPreMeasureAux_def]
    refine le_iInf₂ fun c hc ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hc.2 hx₀)
    have hδ : 0 < δ := by
      cases hcn₀ : c n₀ with
      | none => simp [hcn₀] at hn₀
      | some p =>
        obtain ⟨_, hr0, hrδ⟩ := hc.1 n₀ p.1 p.2 hcn₀
        linarith
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    obtain ⟨η', hη'_pos, hη'_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hη.ne') ℕ
    have htend : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (2 * ρ) ^ s) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun ρ : ℝ ↦ ENNReal.ofReal (2 * ρ) ^ s :=
        ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
          (continuous_const.mul continuous_id))
      simpa [ENNReal.zero_rpow_of_pos hs] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hex : ∀ i : ℕ, ∃ (xi : X) (ri : ℝ),
        (xi ∈ S ∧ 0 < ri ∧ 2 * ri ≤ δ) ∧
        (Option.elim (c i) ∅ fun p ↦ Metric.closedBall p.1 p.2) ⊆ Metric.closedBall xi ri ∧
        ENNReal.ofReal (2 * ri) ^ s ≤
          (Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η' i := fun i ↦ by
      cases hci : c i with
      | none =>
        have hmem := (htend.eventually (gt_mem_nhds
          (ENNReal.coe_pos.mpr (hη'_pos i)))).and (Ioc_mem_nhdsGT (half_pos hδ))
        obtain ⟨ρ, hρ_wt, hρ0, hρδ⟩ := hmem.exists
        exact ⟨x₀, ρ, ⟨hx₀, hρ0, by linarith⟩, Set.empty_subset _, by simpa using hρ_wt.le⟩
      | some p =>
        exact ⟨p.1, p.2, hc.1 i p.1 p.2 hci, Subset.rfl, le_self_add⟩
    choose x r hxr hsub hwt using hex
    have hcov : S ⊆ ⋃ i, Metric.closedBall (x i) (r i) := hc.2.trans (iUnion_mono hsub)
    calc (⨅ (x' : ℕ → X) (r' : ℕ → ℝ) (_ : ∀ i, x' i ∈ S ∧ 0 < r' i ∧ 2 * r' i ≤ δ)
            (_ : S ⊆ ⋃ i, Metric.closedBall (x' i) (r' i)),
            ∑' i, ENNReal.ofReal (2 * r' i) ^ s)
        ≤ ∑' i, ENNReal.ofReal (2 * r i) ^ s := iInf₂_le_of_le x r (iInf₂_le hxr hcov)
      _ ≤ ∑' i, ((Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η' i) :=
          tsum_le_tsum hwt
      _ = (∑' i, Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
            ∑' i, (η' i : ℝ≥0∞) := tsum_add
      _ ≤ (∑' i, Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η := by gcongr

/-- The $s$-dimensional Saint Raymond–Tricot centered Hausdorff pre-measure
$C_0^s(S) := \sup_{\delta > 0} C_\delta^s(S)$ on a pseudometric space $X$. -/
noncomputable def centeredHausdorffPreMeasure (s : ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), centeredHausdorffPreMeasureAux s δ S

/-- Definitional unfolding of `PaperLib.MeasureTheory.centeredHausdorffPreMeasure`. -/
theorem centeredHausdorffPreMeasure_def (s : ℝ) (S : Set X) :
    centeredHausdorffPreMeasure s S =
      ⨆ (δ : ℝ) (_ : 0 < δ), centeredHausdorffPreMeasureAux s δ S := by rfl

/-- Small-scale limit characterization: $C_\delta^s(S) \to C_0^s(S)$ as $\delta \to 0^+$. -/
theorem tendsto_centeredHausdorffPreMeasureAux (s : ℝ) (S : Set X) :
    Tendsto (fun δ : ℝ ↦ centeredHausdorffPreMeasureAux s δ S) (𝓝[>] 0)
      (𝓝 (centeredHausdorffPreMeasure s S)) := by
  rw [centeredHausdorffPreMeasure_def]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [lt_iSup_iff] at ha
    obtain ⟨δ₀, hδ₀, haδ⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact haδ.trans_le (centeredHausdorffPreMeasureAux_anti_scale hδ.2.le S)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (le_iSup₂ (f := fun r (_ : 0 < r) ↦ centeredHausdorffPreMeasureAux s r S) δ hδ).trans_lt
      hb

@[simp]
theorem centeredHausdorffPreMeasure_empty (s : ℝ) :
    centeredHausdorffPreMeasure s (∅ : Set X) = 0 := by
  simp [centeredHausdorffPreMeasure_def]

/-- Countable subadditivity of `MeasureTheory.centeredHausdorffPreMeasure`:
$C_0^s\bigl(\bigcup_k S_k\bigr) \le \sum_k C_0^s(S_k)$. -/
theorem centeredHausdorffPreMeasure_iUnion_nat_le (s : ℝ) (S : ℕ → Set X) :
    centeredHausdorffPreMeasure s (⋃ k, S k) ≤ ∑' k, centeredHausdorffPreMeasure s (S k) := by
  refine iSup₂_le fun δ hδ ↦ (centeredHausdorffPreMeasureAux_iUnion_nat_le s δ S).trans ?_
  exact tsum_le_tsum fun k ↦
    le_iSup₂ (f := fun r (_ : 0 < r) ↦ centeredHausdorffPreMeasureAux s r (S k)) δ hδ

/-- Binary subadditivity of `MeasureTheory.centeredHausdorffPreMeasure`:
$C_0^s(A \cup B) \le C_0^s(A) + C_0^s(B)$. -/
theorem centeredHausdorffPreMeasure_union_le (s : ℝ) (A B : Set X) :
    centeredHausdorffPreMeasure s (A ∪ B) ≤
      centeredHausdorffPreMeasure s A + centeredHausdorffPreMeasure s B := by
  let S : ℕ → Set X := fun k ↦ match k with
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hunion : A ∪ B = ⋃ k, S k := by
    ext x
    simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩),
      fun ⟨k, hx⟩ ↦ match k with
        | 0 => Or.inl hx
        | 1 => Or.inr hx
        | _ + 2 => False.elim hx⟩
  rw [hunion]
  refine (centeredHausdorffPreMeasure_iUnion_nat_le s S).trans_eq ?_
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, S]
  · intro n hn
    match n with
    | 0 | 1 => simp at hn
    | _ + 2 => simp [S]

private lemma exists_radius_enlargement {s : ℝ} (hs : 0 ≤ s) {δ r : ℝ} (hr0 : 0 < r)
    (hrδ : 2 * r ≤ δ / 2) {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * (r + ε) ≤ δ ∧
      ENNReal.ofReal (2 * (r + ε)) ^ s ≤ ENNReal.ofReal (2 * r) ^ s + η := by
  have hcont : Continuous fun ε : ℝ ↦ (2 * (r + ε)) ^ s :=
    (Real.continuous_rpow_const hs).comp (continuous_const.mul (continuous_const.add continuous_id))
  have htend : Tendsto (fun ε : ℝ ↦ (2 * (r + ε)) ^ s) (𝓝[>] 0) (𝓝 ((2 * r) ^ s)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlt : (2 * r) ^ s < (2 * r) ^ s + (η : ℝ) := lt_add_of_pos_right _ (NNReal.coe_pos.mpr hη)
  obtain ⟨ε, hε_wt, hε0, hεr⟩ :=
    ((htend.eventually (gt_mem_nhds hlt)).and (Ioc_mem_nhdsGT hr0)).exists
  refine ⟨ε, hε0, by linarith, ?_⟩
  have hpos1 : 0 < 2 * (r + ε) := by positivity
  have hpos0 : 0 < 2 * r := by positivity
  rw [ENNReal.ofReal_rpow_of_pos hpos1, ENNReal.ofReal_rpow_of_pos hpos0,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (Real.rpow_nonneg hpos0.le s) η.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hε_wt.le

/-- Closure inequality for the centered Hausdorff pre-measure: for $s \ge 0$ and any
$E \subseteq X$, $C_0^s(E) \le C_0^s(\overline{E})$. -/
theorem centeredHausdorffPreMeasure_le_closure {s : ℝ} (hs : 0 ≤ s) (E : Set X) :
    centeredHausdorffPreMeasure s E ≤ centeredHausdorffPreMeasure s (closure E) := by
  rw [centeredHausdorffPreMeasure_def]
  refine iSup₂_le fun δ hδ ↦ ?_
  refine le_trans ?_
    (le_iSup₂ (f := fun r (_ : 0 < r) ↦ centeredHausdorffPreMeasureAux s r (closure E))
      (δ / 2) (half_pos hδ))
  rw [centeredHausdorffPreMeasureAux_def s (δ / 2) (closure E)]
  refine le_iInf₂ fun c hc ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨η', hη'_pos, hη'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hη.ne') ℕ
  have hex : ∀ n : ℕ, ∃ opt : Option (X × ℝ),
      (∀ y ρ, opt = some (y, ρ) → y ∈ E ∧ 0 < ρ ∧ 2 * ρ ≤ δ) ∧
      (Option.elim (c n) ∅ fun p ↦ Metric.closedBall p.1 p.2) ⊆
        (Option.elim opt ∅ fun p ↦ Metric.closedBall p.1 p.2) ∧
      (Option.elim opt 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
        (Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η' n := fun n ↦ by
    cases hcn : c n with
    | none => exact ⟨none, fun _ _ h ↦ by simp at h, Subset.rfl, by simp⟩
    | some p =>
      obtain ⟨hx_cl, hr0, hrδ⟩ := hc.1 n p.1 p.2 hcn
      obtain ⟨ε, hε0, hrε_le, hwt⟩ := exists_radius_enlargement hs hr0 hrδ (hη'_pos n)
      obtain ⟨y, hyE, hxy⟩ := Metric.mem_closure_iff.mp hx_cl ε hε0
      refine ⟨some (y, p.2 + ε), fun z ρ h ↦ ?_, fun z hz ↦ ?_, hwt⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hyE, by positivity, hrε_le⟩
      · simp only [Option.elim_some, Metric.mem_closedBall] at hz ⊢
        linarith [dist_triangle z p.1 y]
  choose c' hc'_mem hc'_sub hc'_wt using hex
  have hc'_cov : Metric.IsCenteredClosedBallCover δ E c' :=
    ⟨hc'_mem, subset_closure.trans (hc.2.trans (iUnion_mono hc'_sub))⟩
  calc centeredHausdorffPreMeasureAux s δ E
      ≤ ∑' n, Option.elim (c' n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
          rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le c' hc'_cov
    _ ≤ ∑' n, ((Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η' n) :=
          tsum_le_tsum hc'_wt
    _ = (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
          ∑' n, (η' n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η := by gcongr

private lemma isCenteredClosedBallCover_filter_of_sep {A B : Set X} [DecidablePred (· ∈ A)]
    {r : ℝ≥0∞} (hr_top : r ≠ ⊤) (hr_pos : 0 < r.toReal) (hr : ∀ a ∈ A, ∀ b ∈ B, r ≤ edist a b)
    {δ : ℝ} (hδr : δ ≤ r.toReal / 2) {c : ℕ → Option (X × ℝ)}
    (hc : Metric.IsCenteredClosedBallCover δ (A ∪ B) c) :
    Metric.IsCenteredClosedBallCover δ A (fun n ↦
      match c n with | none => none | some p => if p.1 ∈ A then some p else none) := by
  refine ⟨fun n x ρ hn ↦ ?_, fun a ha ↦ ?_⟩
  · cases hcn : c n with
    | none => simp [hcn] at hn
    | some q =>
      simp only [hcn] at hn
      split_ifs at hn with hqA
      simp only [Option.some.injEq] at hn; rcases hn with rfl
      obtain ⟨_, hρ0, hρδ⟩ := hc.1 n x ρ hcn
      exact ⟨hqA, hρ0, hρδ⟩
  · obtain ⟨n, hna⟩ := mem_iUnion.mp (hc.2 (Or.inl ha))
    cases hcn : c n with
    | none => simp [hcn] at hna
    | some q =>
      simp only [hcn, Option.elim_some] at hna
      obtain ⟨hqAB, _, hqδ⟩ := hc.1 n q.1 q.2 hcn
      have hqA : q.1 ∈ A := hqAB.resolve_right fun hqB ↦ by
        rw [Metric.mem_closedBall] at hna
        have hed : edist a q.1 < r := by
          rw [edist_dist, ← ENNReal.ofReal_toReal hr_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
        exact (hr a ha q.1 hqB).not_gt hed
      exact mem_iUnion.mpr ⟨n, by simpa [hcn, hqA] using hna⟩

private lemma centeredHausdorffPreMeasure_union_of_areSeparated (s : ℝ) {E F : Set X}
    (hEF : Metric.AreSeparated E F) :
    centeredHausdorffPreMeasure s (E ∪ F) =
      centeredHausdorffPreMeasure s E + centeredHausdorffPreMeasure s F := by
  classical
  obtain ⟨r, hr0, hr⟩ := hEF
  refine le_antisymm (centeredHausdorffPreMeasure_union_le s E F) ?_
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · have hbot : E = ∅ ∨ F = ∅ := by
      by_contra hne; push Not at hne
      obtain ⟨a, ha⟩ := hne.1; obtain ⟨b, hb⟩ := hne.2
      exact edist_ne_top a b (top_le_iff.mp (hr a ha b hb))
    rcases hbot with rfl | rfl <;> simp
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hle_pre : ∀ δ : ℝ, 0 < δ → δ ≤ r.toReal / 2 →
      centeredHausdorffPreMeasureAux s δ E + centeredHausdorffPreMeasureAux s δ F ≤
        centeredHausdorffPreMeasureAux s δ (E ∪ F) := fun δ _ hδr ↦ by
    rw [centeredHausdorffPreMeasureAux_def s δ (E ∪ F)]
    refine le_iInf₂ fun c hc ↦ ?_
    let cE : ℕ → Option (X × ℝ) := fun n ↦
      match c n with | none => none | some p => if p.1 ∈ E then some p else none
    let cF : ℕ → Option (X × ℝ) := fun n ↦
      match c n with | none => none | some p => if p.1 ∈ F then some p else none
    have hcE := isCenteredClosedBallCover_filter_of_sep hr_top hr_pos hr hδr hc
    have hcF := isCenteredClosedBallCover_filter_of_sep hr_top hr_pos
      (fun b hb a ha ↦ edist_comm a b ▸ hr a ha b hb) hδr (Set.union_comm E F ▸ hc)
    have hdisj : ∀ n,
        (Option.elim (cE n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
          (Option.elim (cF n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
          Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := fun n ↦ by
      cases hcn : c n with
      | none => simp [cE, cF, hcn]
      | some q =>
        by_cases hE : q.1 ∈ E <;> by_cases hF : q.1 ∈ F
        · exact (hr0 (le_antisymm (by simpa using hr q.1 hE q.1 hF) zero_le)).elim
        · simp [cE, cF, hcn, hE, hF]
        · simp [cE, cF, hcn, hE, hF]
        · simp [cE, cF, hcn, hE, hF]
    have hE_le : centeredHausdorffPreMeasureAux s δ E ≤
        ∑' n, Option.elim (cE n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
      rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le cE hcE
    have hF_le : centeredHausdorffPreMeasureAux s δ F ≤
        ∑' n, Option.elim (cF n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
      rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le cF hcF
    calc centeredHausdorffPreMeasureAux s δ E + centeredHausdorffPreMeasureAux s δ F
        ≤ (∑' n, Option.elim (cE n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
            ∑' n, Option.elim (cF n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s :=
          add_le_add hE_le hF_le
      _ = ∑' n, ((Option.elim (cE n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
            Option.elim (cF n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) := tsum_add.symm
      _ ≤ ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := tsum_le_tsum hdisj
  have htend : Tendsto (fun δ : ℝ ↦
      centeredHausdorffPreMeasureAux s δ E + centeredHausdorffPreMeasureAux s δ F) (𝓝[>] 0)
      (𝓝 (centeredHausdorffPreMeasure s E + centeredHausdorffPreMeasure s F)) :=
    (tendsto_centeredHausdorffPreMeasureAux s E).add (tendsto_centeredHausdorffPreMeasureAux s F)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hr_pos)] with δ hδ
  exact (hle_pre δ hδ.1 hδ.2).trans
    (le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ centeredHausdorffPreMeasureAux s ρ (E ∪ F)) δ hδ.1)

end CenteredHausdorffPreMeasure

/-! ### Step-2 Centered Hausdorff Outer Measure and Borel Measure -/

section CenteredHausdorffOuterMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The step-2 $s$-dimensional centered Hausdorff outer measure
$C^s(A) := \sup_{E \subseteq A} C_0^s(E)$ on a pseudometric space $X$. -/
noncomputable def centeredHausdorffOuterMeasure (s : ℝ) : OuterMeasure X where
  measureOf A := ⨆ (E : Set X) (_ : E ⊆ A), centeredHausdorffPreMeasure s E
  empty := by simp [Set.subset_empty_iff]
  mono hAB := iSup₂_mono' fun E hEA ↦ ⟨E, hEA.trans hAB, le_rfl⟩
  iUnion_nat S _ := by
    refine iSup₂_le fun E hE ↦ ?_
    have hcov : E = ⋃ k, E ∩ S k := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hx ↦ let ⟨k, hk⟩ := mem_iUnion.mp (hE hx); ⟨k, hx, hk⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hcov]
    refine (centeredHausdorffPreMeasure_iUnion_nat_le s (fun k ↦ E ∩ S k)).trans ?_
    exact tsum_le_tsum fun k ↦
      le_iSup₂ (f := fun F (_ : F ⊆ S k) ↦ centeredHausdorffPreMeasure s F)
        (E ∩ S k) inter_subset_right

/-- Definitional unfolding of `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure`. -/
theorem centeredHausdorffOuterMeasure_def (s : ℝ) (A : Set X) :
    centeredHausdorffOuterMeasure s A =
      ⨆ (E : Set X) (_ : E ⊆ A), centeredHausdorffPreMeasure s E := by rfl

/-- The centered Hausdorff pre-measure never exceeds the step-2 centered Hausdorff outer measure:
$C_0^s(A) \le C^s(A)$. -/
theorem centeredHausdorffPreMeasure_le_centeredHausdorffOuterMeasure (s : ℝ) (A : Set X) :
    centeredHausdorffPreMeasure s A ≤ centeredHausdorffOuterMeasure s A := by
  rw [centeredHausdorffOuterMeasure_def]
  exact le_iSup₂ (f := fun E (_ : E ⊆ A) ↦ centeredHausdorffPreMeasure s E) A Subset.rfl

/-- Additivity of `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure` on metrically separated
sets: if $A$ and $B$ are metrically separated, then $C^s(A \cup B) = C^s(A) + C^s(B)$. -/
theorem centeredHausdorffOuterMeasure_union_of_areSeparated (s : ℝ) {A B : Set X}
    (hAB : Metric.AreSeparated A B) :
    centeredHausdorffOuterMeasure s (A ∪ B) =
      centeredHausdorffOuterMeasure s A + centeredHausdorffOuterMeasure s B := by
  refine le_antisymm (measure_union_le A B) ?_
  have : Nonempty {E : Set X // E ⊆ A} := ⟨⟨∅, Set.empty_subset A⟩⟩
  have : Nonempty {F : Set X // F ⊆ B} := ⟨⟨∅, Set.empty_subset B⟩⟩
  rw [centeredHausdorffOuterMeasure_def s A, centeredHausdorffOuterMeasure_def s B,
    iSup_subtype', iSup_subtype', ENNReal.iSup_add]
  refine iSup_le fun ⟨E, hEA⟩ ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun ⟨F, hFB⟩ ↦ ?_
  dsimp only
  rw [← centeredHausdorffPreMeasure_union_of_areSeparated s (hAB.mono hEA hFB),
    centeredHausdorffOuterMeasure_def]
  exact le_iSup₂ (f := fun G (_ : G ⊆ A ∪ B) ↦ centeredHausdorffPreMeasure s G)
    (E ∪ F) (union_subset_union hEA hFB)

end CenteredHausdorffOuterMeasure

section CenteredHausdorffMeasure

/-- On any metric space $Y$, `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure` is a metric
outer measure. -/
theorem centeredHausdorffOuterMeasure_isMetric {Y : Type*} [MetricSpace Y] (s : ℝ) :
    (centeredHausdorffOuterMeasure s : OuterMeasure Y).IsMetric :=
  fun _ _ ↦ centeredHausdorffOuterMeasure_union_of_areSeparated s

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The $s$-dimensional Saint Raymond–Tricot centered Hausdorff Borel measure $C^s$ on a Borel
metric space $Y$. -/
noncomputable def centeredHausdorffMeasure (s : ℝ) : Measure Y :=
  (centeredHausdorffOuterMeasure s).toMeasure
    (centeredHausdorffOuterMeasure_isMetric s).le_caratheodory

/-- Definitional unfolding of `PaperLib.MeasureTheory.centeredHausdorffMeasure`. -/
theorem centeredHausdorffMeasure_def (s : ℝ) :
    (centeredHausdorffMeasure s : Measure Y) =
      (centeredHausdorffOuterMeasure s).toMeasure
        (centeredHausdorffOuterMeasure_isMetric s).le_caratheodory := by rfl

/-- On every Borel set $S \subseteq Y$, `PaperLib.MeasureTheory.centeredHausdorffMeasure` coincides
with `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure`. -/
@[simp]
theorem centeredHausdorffMeasure_apply_measurable {s : ℝ} {S : Set Y} (hS : MeasurableSet S) :
    centeredHausdorffMeasure s S = centeredHausdorffOuterMeasure s S :=
  toMeasure_apply _ _ hS

/-- Closed-subset supremum formula for closed sets: for $s \ge 0$ and any closed set
$A \subseteq Y$, $C^s(A) = \sup\{C_0^s(F) : F \subseteq A,\; F \text{ closed}\}$. -/
theorem centeredHausdorffMeasure_eq_iSup_isClosed_of_isClosed {s : ℝ} (hs : 0 ≤ s) {A : Set Y}
    (hA : IsClosed A) :
    centeredHausdorffMeasure s A =
      ⨆ (F : Set Y) (_ : F ⊆ A) (_ : IsClosed F), centeredHausdorffPreMeasure s F := by
  rw [centeredHausdorffMeasure_apply_measurable hA.measurableSet, centeredHausdorffOuterMeasure_def]
  refine le_antisymm (iSup₂_le fun E hEA ↦ ?_)
    (iSup₂_le fun F hFA ↦ iSup_le fun _ ↦
      le_iSup₂ (f := fun E (_ : E ⊆ A) ↦ centeredHausdorffPreMeasure s E) F hFA)
  exact (centeredHausdorffPreMeasure_le_closure hs E).trans
    (le_iSup₂_of_le (closure E) (hA.closure_subset_iff.mpr hEA)
      (le_iSup_of_le isClosed_closure le_rfl))

/-- Closed-subset supremum formula for Borel sets of finite centered Hausdorff measure: for
$s \ge 0$ and any measurable set $A \subseteq Y$ with $C^s(A) < \infty$,
$C^s(A) = \sup\{C_0^s(F) : F \subseteq A,\; F \text{ closed}\}$. -/
theorem centeredHausdorffMeasure_eq_iSup_isClosed_of_ne_top {s : ℝ} (hs : 0 ≤ s) {A : Set Y}
    (hA : MeasurableSet A) (hfin : centeredHausdorffMeasure s A ≠ ⊤) :
    centeredHausdorffMeasure s A =
      ⨆ (F : Set Y) (_ : F ⊆ A) (_ : IsClosed F), centeredHausdorffPreMeasure s F := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (iSup₂_le fun F hFA ↦ iSup_le fun hF ↦ ?_)
  · let μA : Measure Y := (centeredHausdorffMeasure s).restrict A
    have hfinA : IsFiniteMeasure μA := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    obtain ⟨K, hKA, hK, hAK⟩ := hA.exists_isClosed_sdiff_lt (μ := μA)
      (by rwa [Measure.restrict_apply_self]) (ENNReal.coe_ne_zero.mpr hε.ne')
    rw [Measure.restrict_apply (hA.diff hK.measurableSet), inter_eq_left.mpr sdiff_subset] at hAK
    have hK_le : centeredHausdorffMeasure s K ≤
        ⨆ (F : Set Y) (_ : F ⊆ A) (_ : IsClosed F), centeredHausdorffPreMeasure s F := by
      rw [centeredHausdorffMeasure_eq_iSup_isClosed_of_isClosed hs hK]
      exact iSup₂_mono' fun F hFK ↦ ⟨F, hFK.trans hKA, le_rfl⟩
    calc centeredHausdorffMeasure s A
        ≤ centeredHausdorffMeasure s (K ∪ (A \ K)) :=
          measure_mono (by rw [union_sdiff_cancel hKA])
      _ ≤ centeredHausdorffMeasure s K + centeredHausdorffMeasure s (A \ K) :=
          measure_union_le K (A \ K)
      _ ≤ (⨆ (F : Set Y) (_ : F ⊆ A) (_ : IsClosed F), centeredHausdorffPreMeasure s F) + ε :=
          add_le_add hK_le hAK.le
  · calc centeredHausdorffPreMeasure s F
        ≤ centeredHausdorffOuterMeasure s F :=
          centeredHausdorffPreMeasure_le_centeredHausdorffOuterMeasure s F
      _ = centeredHausdorffMeasure s F :=
          (centeredHausdorffMeasure_apply_measurable hF.measurableSet).symm
      _ ≤ centeredHausdorffMeasure s A := measure_mono hFA

end CenteredHausdorffMeasure

/-! ### Centered Vitali Upper-Density Domination -/

section VitaliDensity

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma countable_and_tsum_le_of_pairwiseDisjoint (μ : Measure Y) {s : ℝ}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) {U : Set Y} (hUtop : μ U ≠ ⊤) {u : Set (Y × ℝ)}
    (hud : u.PairwiseDisjoint fun p ↦ Metric.closedBall p.1 p.2)
    (hu : ∀ p ∈ u, 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ U ∧
      c * ENNReal.ofReal (2 * p.2) ^ s ≤ μ (Metric.closedBall p.1 p.2)) :
    u.Countable ∧ ∑' p : u, ENNReal.ofReal (2 * p.val.2) ^ s ≤ μ U / c := by
  have hcount : u.Countable := by
    have hpos := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (As := fun p : u ↦ Metric.closedBall p.val.1 p.val.2) (fun _ ↦ measurableSet_closedBall)
      (fun p q hpq ↦ hud p.property q.property (Subtype.coe_ne_coe.mpr hpq))
      (ne_top_of_le_ne_top hUtop (measure_mono (iUnion_subset fun p ↦ (hu _ p.property).2.1)))
    have hall : {p : u | 0 < μ (Metric.closedBall p.val.1 p.val.2)} = univ :=
      eq_univ_of_forall fun p ↦ (ENNReal.mul_pos hc0 (ENNReal.rpow_pos
        (ENNReal.ofReal_pos.mpr (by linarith
          [(hu _ p.property).1])) ENNReal.ofReal_ne_top).ne').trans_le
          (hu _ p.property).2.2
    rw [hall] at hpos
    exact Set.countable_coe_iff.mp (countable_univ_iff.mp hpos)
  refine ⟨hcount, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inr hUtop), ← ENNReal.tsum_mul_right]
  calc ∑' p : u, ENNReal.ofReal (2 * p.val.2) ^ s * c
      ≤ ∑' p : u, μ (Metric.closedBall p.val.1 p.val.2) :=
        tsum_le_tsum fun p ↦ by rw [mul_comm]; exact (hu _ p.property).2.2
    _ = μ (⋃ p ∈ u, Metric.closedBall p.1 p.2) :=
        (measure_biUnion hcount hud fun _ _ ↦ measurableSet_closedBall).symm
    _ ≤ μ U := measure_mono (iUnion₂_subset fun p hp ↦ (hu p hp).2.1)

private lemma tsum_ofReal_two_mul_ite_le {ι : Type*} [DecidableEq ι] (F : Finset ι) (ρ : ι → ℝ)
    (s : ℝ) :
    ∑' i, ENNReal.ofReal (2 * if i ∈ F then ρ i else 3 * ρ i) ^ s ≤
      ∑' i, ENNReal.ofReal (2 * ρ i) ^ s +
        3 ^ s * ∑' i : {i // i ∉ F}, ENNReal.ofReal (2 * ρ i) ^ s := by
  have h3 (i : ι) : ENNReal.ofReal (2 * (3 * ρ i)) ^ s =
      3 ^ s * ENNReal.ofReal (2 * ρ i) ^ s := by
    rw [mul_left_comm, ENNReal.ofReal_mul_rpow zero_le_three, ENNReal.ofReal_ofNat]
  calc ∑' i, ENNReal.ofReal (2 * if i ∈ F then ρ i else 3 * ρ i) ^ s
      ≤ ∑' i, (ENNReal.ofReal (2 * ρ i) ^ s +
          {i | i ∉ F}.indicator (fun i ↦ 3 ^ s * ENNReal.ofReal (2 * ρ i) ^ s) i) :=
        tsum_le_tsum fun i ↦ by
          by_cases hi : i ∈ F
          · simp [hi]
          · rw [ite_eq_right hi, h3, indicator_of_mem (by exact hi)]
            exact le_add_self
    _ = ∑' i, ENNReal.ofReal (2 * ρ i) ^ s +
          3 ^ s * ∑' i : {i // i ∉ F}, ENNReal.ofReal (2 * ρ i) ^ s := by
        rw [tsum_add, ← tsum_subtype, ENNReal.tsum_mul_left]
        rfl

namespace Measure

/-- **Centered Vitali upper-density domination**, open-set form. If $s \ge 0$, $U \supseteq A$ is
open, and at every point $x \in A$ arbitrarily small closed balls satisfy
$c (2 r)^s \le \mu(\overline{B}(x, r))$, then $c \, C_0^s(A) \le \mu(U)$ with no covering-constant
loss. -/
theorem mul_centeredHausdorffPreMeasure_le_measure_of_isOpen (μ : Measure Y) {s : ℝ} (hs : 0 ≤ s)
    {c : ℝ≥0∞} {A U : Set Y} (hU : IsOpen U) (hAU : A ⊆ U)
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (Metric.closedBall x r)) :
    c * centeredHausdorffPreMeasure s A ≤ μ U := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne (μ U) ⊤ with hUtop | hUtop
  · simp [hUtop]
  refine le_trans ?_ (ENNReal.mul_div_le (a := c) (b := μ U))
  gcongr
  rw [centeredHausdorffPreMeasure_def]
  refine iSup₂_le fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set T : Set (Y × ℝ) := {p | p.1 ∈ A ∧ 0 < p.2 ∧ p.2 ≤ δ / 6 ∧
    Metric.closedBall p.1 p.2 ⊆ U ∧
    c * ENNReal.ofReal (2 * p.2) ^ s ≤ μ (Metric.closedBall p.1 p.2)}
  have fine : ∀ x ∈ A, ∀ V ∈ 𝓝 x, ∃ r, (x, r) ∈ T ∧ Metric.closedBall x r ⊆ V := by
    intro x hx V hV
    obtain ⟨r, hr, hrV, hrδ⟩ := ((h x hx).and_eventually
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_closedBall_subset
        (inter_mem hV (hU.mem_nhds (hAU hx))))).and
          (Ioo_mem_nhdsGT (by positivity : 0 < δ / 6)))).exists
    exact ⟨r, ⟨hx, hrδ.1, hrδ.2.le, hrV.trans inter_subset_right, hr⟩,
      hrV.trans inter_subset_left⟩
  obtain ⟨u, huT, hud, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : Y × ℝ ↦ Metric.closedBall p.1 p.2) T (fun p ↦ p.2) 2 one_lt_two
    (fun p hp ↦ hp.2.1.le) (δ / 6) (fun p hp ↦ hp.2.2.1)
    (fun p hp ↦ nonempty_closedBall.mpr hp.2.1.le)
  obtain ⟨hu, hsum⟩ := countable_and_tsum_le_of_pairwiseDisjoint μ hc0 hUtop hud
    fun p hp ↦ ⟨(huT hp).2.1, (huT hp).2.2.2.1, (huT hp).2.2.2.2⟩
  have : Countable u := hu.to_subtype
  have h3 : (3 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs (by simp)
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_nhds_zero.mp (ENNReal.tendsto_tsum_compl_atTop_zero
    (ne_top_of_le_ne_top (ENNReal.div_lt_top hUtop hc0).ne hsum)) _
    (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') h3)).exists)
  classical
  let ρ : u → ℝ := fun p ↦ if p ∈ F then p.val.2 else 3 * p.val.2
  have hρ_valid : ∀ p : u, p.val.1 ∈ A ∧ 0 < ρ p ∧ 2 * ρ p ≤ δ := fun p ↦ by
    obtain ⟨hxA, hr0, hrδ, _, _⟩ := huT p.property
    refine ⟨hxA, ?_, ?_⟩ <;> dsimp only [ρ] <;> split_ifs <;> linarith
  have hcov_u : A ⊆ ⋃ p : u, Metric.closedBall p.val.1 (ρ p) := fun x hx ↦ by
    by_cases hxF : x ∈ ⋃ p ∈ F, Metric.closedBall p.val.1 p.val.2
    · obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp hxF
      exact mem_iUnion.mpr ⟨p, by simpa [ρ, hpF] using hxp⟩
    obtain ⟨r, hrT, hrF⟩ := fine x hx _ ((isClosed_biUnion_finset fun p _ ↦
      isClosed_closedBall).isOpen_compl.mem_nhds hxF)
    obtain ⟨b, hbu, ⟨y, hyx, hyb⟩, hrb⟩ := hucov (x, r) hrT
    have hbF : (⟨b, hbu⟩ : u) ∉ F := fun hbF ↦ hrF hyx (mem_iUnion₂.mpr ⟨_, hbF, hyb⟩)
    refine mem_iUnion.mpr ⟨⟨b, hbu⟩, ?_⟩
    simp only [ρ, hbF, ↓reduceIte, Metric.mem_closedBall]
    linarith [dist_triangle x y b.1, Metric.mem_closedBall'.mp hyx, Metric.mem_closedBall.mp hyb]
  obtain ⟨f, hf⟩ := exists_injective_nat u
  let cover : ℕ → Option (Y × ℝ) := fun n ↦
    if hn : ∃ p : u, f p = n then some (hn.choose.val.1, ρ hn.choose) else none
  have hcover_f : ∀ p : u, cover (f p) = some (p.val.1, ρ p) := fun p ↦ by
    dsimp only [cover]
    split_ifs with hex
    · rw [hf hex.choose_spec]
    · exact (hex ⟨p, rfl⟩).elim
  have hcover : Metric.IsCenteredClosedBallCover δ A cover := by
    refine ⟨fun n x r hn ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [cover] at hn
      split_ifs at hn with hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact hρ_valid hex.choose
    · obtain ⟨p, hxp⟩ := mem_iUnion.mp (hcov_u hx)
      exact mem_iUnion.mpr ⟨f p, by simpa [hcover_f p] using hxp⟩
  let g : ℕ → ℝ≥0∞ := fun n ↦ Option.elim (cover n) 0 fun q ↦ ENNReal.ofReal (2 * q.2) ^ s
  have htsum_cover : (∑' n, g n) = ∑' p : u, ENNReal.ofReal (2 * ρ p) ^ s := by
    rw [← hf.tsum_eq]
    · refine tsum_congr fun p ↦ ?_
      simp [g, hcover_f p]
    · intro n hn
      by_contra hnr
      apply Function.mem_support.mp hn
      change (if hex : ∃ p : u, f p = n then _ else none).elim 0 _ = 0
      split_ifs with hex
      · exact (hnr hex).elim
      · rfl
  calc centeredHausdorffPreMeasureAux s δ A
      ≤ ∑' n, g n := by
          rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le cover hcover
    _ = ∑' p : u, ENNReal.ofReal (2 * ρ p) ^ s := htsum_cover
    _ ≤ μ U / c + 3 ^ s * ((ε : ℝ≥0∞) / 3 ^ s) := by
          refine (tsum_ofReal_two_mul_ite_le F (fun p : u ↦ p.val.2) s).trans ?_
          gcongr
    _ ≤ μ U / c + ε := by
          gcongr
          exact ENNReal.mul_div_le

/-- **Centered Vitali upper-density domination**, outer-regular form. If $\mu$ is outer regular,
$s \ge 0$, and at every point $x \in A$ arbitrarily small closed balls satisfy
$c (2 r)^s \le \mu(\overline{B}(x, r))$, then $c \, C_0^s(A) \le \mu(A)$. -/
theorem mul_centeredHausdorffPreMeasure_le_measure (μ : Measure Y) [μ.OuterRegular] {s : ℝ}
    (hs : 0 ≤ s) {c : ℝ≥0∞} {A : Set Y}
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (Metric.closedBall x r)) :
    c * centeredHausdorffPreMeasure s A ≤ μ A := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨U, hAU, hU, hUb⟩ := A.exists_isOpen_lt_of_lt b hb
  exact (mul_centeredHausdorffPreMeasure_le_measure_of_isOpen μ hs hU hAU h).trans_lt hUb

/-- **Centered Vitali upper-density domination** for `centeredHausdorffOuterMeasure` inside an open
set $U \supseteq A$. -/
theorem mul_centeredHausdorffOuterMeasure_le_measure_of_isOpen (μ : Measure Y) {s : ℝ} (hs : 0 ≤ s)
    {c : ℝ≥0∞} {A U : Set Y} (hU : IsOpen U) (hAU : A ⊆ U)
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (Metric.closedBall x r)) :
    c * centeredHausdorffOuterMeasure s A ≤ μ U := by
  rw [centeredHausdorffOuterMeasure_def, ENNReal.mul_iSup]
  refine iSup_le fun E ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun hEA ↦ mul_centeredHausdorffPreMeasure_le_measure_of_isOpen μ hs hU
    (hEA.trans hAU) fun x hx ↦ h x (hEA hx)

/-- **Centered Vitali upper-density domination** for `centeredHausdorffOuterMeasure` under outer
regularity of $\mu$. -/
theorem mul_centeredHausdorffOuterMeasure_le_measure (μ : Measure Y) [μ.OuterRegular] {s : ℝ}
    (hs : 0 ≤ s) {c : ℝ≥0∞} {A : Set Y}
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (Metric.closedBall x r)) :
    c * centeredHausdorffOuterMeasure s A ≤ μ A := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨U, hAU, hU, hUb⟩ := A.exists_isOpen_lt_of_lt b hb
  exact (mul_centeredHausdorffOuterMeasure_le_measure_of_isOpen μ hs hU hAU h).trans_lt hUb

end Measure

end VitaliDensity

/-! ### Comparisons with Hausdorff Measure -/

section HausdorffComparisons

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Lower Hausdorff bound for the centered Hausdorff pre-measure: for $s \ge 0$ and any
$S \subseteq Y$, $\mu_{\mathrm{H}}^s(S) \le C_0^s(S)$. -/
theorem hausdorffMeasure_le_centeredHausdorffPreMeasure {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    μH[s] S ≤ centeredHausdorffPreMeasure s S := by
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ?_
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ r := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' hr_top, (ENNReal.ofReal_toReal hr_top).le⟩
  refine le_trans ?_
    (le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ centeredHausdorffPreMeasureAux s ρ S) δ hδ)
  rw [centeredHausdorffPreMeasureAux_def]
  refine le_iInf₂ fun c hc ↦ ?_
  let t : ℕ → Set Y := fun n ↦ Option.elim (c n) ∅ fun p ↦ Metric.closedBall p.1 p.2
  have hdiam : ∀ n, Metric.ediam (t n) ≤ r := fun n ↦ by
    cases hcn : c n with
    | none => simp [t, hcn]
    | some p =>
      simp only [t, hcn, Option.elim_some]
      obtain ⟨_, _, hpδ⟩ := hc.1 n p.1 p.2 hcn
      exact (Metric.ediam_closedBall_le.trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp)).trans
        ((ENNReal.ofReal_le_ofReal hpδ).trans hδr)
  refine (iInf₂_le_of_le t hc.2 (iInf_le _ hdiam)).trans (tsum_le_tsum fun n ↦ ?_)
  cases hcn : c n with
  | none => simp [t, hcn]
  | some p =>
    simp only [t, hcn, Option.elim_some]
    exact iSup_le fun _ ↦ ENNReal.rpow_le_rpow (Metric.ediam_closedBall_le.trans_eq
      (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp)) hs

/-- Lower Hausdorff bound for the centered Hausdorff outer measure: for $s \ge 0$ and any
$S \subseteq Y$, $\mu_{\mathrm{H}}^s(S) \le C^s(S)$. -/
theorem hausdorffMeasure_le_centeredHausdorffOuterMeasure {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    μH[s] S ≤ centeredHausdorffOuterMeasure s S :=
  (hausdorffMeasure_le_centeredHausdorffPreMeasure hs S).trans
    (centeredHausdorffPreMeasure_le_centeredHausdorffOuterMeasure s S)

/-- Lower Hausdorff bound for the centered Hausdorff Borel measure: for $s \ge 0$ and any
$S \subseteq Y$, $\mu_{\mathrm{H}}^s(S) \le C^s(S)$. -/
theorem hausdorffMeasure_le_centeredHausdorffMeasure {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    μH[s] S ≤ centeredHausdorffMeasure s S := by
  have hle : (μH[s] : Measure Y) ≤ centeredHausdorffMeasure s :=
    Measure.le_iff.mpr fun B hB ↦ by
      rw [centeredHausdorffMeasure_apply_measurable hB]
      exact hausdorffMeasure_le_centeredHausdorffOuterMeasure hs B
  exact Measure.le_iff'.mp hle S

/-- Upper Hausdorff bound for the centered Hausdorff pre-measure: for $s \ge 0$ and any
$S \subseteq Y$, $C_0^s(S) \le 2^s \mu_{\mathrm{H}}^s(S)$. -/
theorem centeredHausdorffPreMeasure_le_two_rpow_mul_hausdorffMeasure {s : ℝ} (hs : 0 ≤ s)
    (S : Set Y) :
    centeredHausdorffPreMeasure s S ≤ (2 : ℝ≥0∞) ^ s * μH[s] S := by
  have h2_ne_zero : (2 : ℝ≥0∞) ^ s ≠ 0 :=
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2_ne_top : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofNat_ne_top
  rw [centeredHausdorffPreMeasure_def]
  refine iSup₂_le fun δ hδ ↦ ?_
  have hr₀_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 3) := ENNReal.ofReal_pos.mpr (by positivity)
  have hH_ge :
      (⨅ (t : ℕ → Set Y) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (δ / 3)),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) ≤ μH[s] S := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le (ENNReal.ofReal (δ / 3)) hr₀_pos le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hH_ge zero_le)
  rw [ENNReal.mul_iInf_of_ne h2_ne_zero h2_ne_top]
  refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h2_ne_zero h2_ne_top]
  refine le_iInf fun htcov ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h2_ne_zero h2_ne_top]
  refine le_iInf fun htdiam ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨η', hη'_pos, hη'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hη.ne') ℕ
  classical
  have hex : ∀ n : ℕ, ∃ opt : Option (Y × ℝ),
      (∀ x ρ, opt = some (x, ρ) → x ∈ S ∧ 0 < ρ ∧ 2 * ρ ≤ δ) ∧
      t n ∩ S ⊆ (Option.elim opt ∅ fun p ↦ Metric.closedBall p.1 p.2) ∧
      (Option.elim opt 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
        (2 : ℝ≥0∞) ^ s * (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + η' n := fun n ↦ by
    rcases (t n ∩ S).eq_empty_or_nonempty with he | ⟨x, hxt, hxS⟩
    · exact ⟨none, fun _ _ h ↦ by simp at h, by simp [he], by simp⟩
    · have hd_top : Metric.ediam (t n) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htdiam n)
      have hd_lt : Metric.ediam (t n) < ENNReal.ofReal (δ / 2) :=
        (htdiam n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      have hε_ne : (η' n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr (hη'_pos n).ne', h2_ne_top⟩
      obtain ⟨ξ, hξ0, hξ_le, hξ_pow⟩ :=
        ENNReal.exists_pos_forall_mem_Icc_rpow_le_add hd_lt hε_ne s
      let d : ℝ := (Metric.ediam (t n)).toReal
      let ρ : ℝ := d + (ξ : ℝ)
      have hρ0 : 0 < ρ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hξ0)
      have hofReal_ρ : ENNReal.ofReal ρ = Metric.ediam (t n) + ξ := by
        dsimp only [ρ, d]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ξ.coe_nonneg,
          ENNReal.ofReal_toReal hd_top, ENNReal.ofReal_coe_nnreal]
      have hρ_le : 2 * ρ ≤ δ := by
        have hle' : ρ ≤ δ / 2 :=
          (ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le).mp (hofReal_ρ ▸ hξ_le)
        linarith
      have hne_tn : (t n).Nonempty := ⟨x, hxt⟩
      refine ⟨some (x, ρ), fun z r' h ↦ ?_, fun y hy ↦ ?_, ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hxS, hρ0, hρ_le⟩
      · simp only [Option.elim_some, Metric.mem_closedBall, dist_edist]
        have hyd : (edist y x).toReal ≤ d :=
          ENNReal.toReal_mono hd_top (Metric.edist_le_ediam_of_mem hy.1 hxt)
        have hξ_nn : (0 : ℝ) ≤ ξ := ξ.coe_nonneg
        linarith
      · simp only [Option.elim_some, iSup_pos hne_tn]
        have hwt_eq : ENNReal.ofReal (2 * ρ) ^ s =
            (2 : ℝ≥0∞) ^ s * (Metric.ediam (t n) + ξ) ^ s := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.mul_rpow_of_nonneg _ _ hs, hofReal_ρ]
        rw [hwt_eq]
        calc (2 : ℝ≥0∞) ^ s * (Metric.ediam (t n) + ξ) ^ s
            ≤ (2 : ℝ≥0∞) ^ s *
                (Metric.ediam (t n) ^ s + (η' n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s) :=
              by gcongr; exact hξ_pow _ ⟨le_self_add, le_rfl⟩
          _ = (2 : ℝ≥0∞) ^ s * Metric.ediam (t n) ^ s +
                (2 : ℝ≥0∞) ^ s * ((η' n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s) := mul_add _ _ _
          _ ≤ (2 : ℝ≥0∞) ^ s * Metric.ediam (t n) ^ s + η' n := by
              gcongr; exact ENNReal.mul_div_le
  choose c hc_mem hc_sub hc_wt using hex
  have hc_cov : Metric.IsCenteredClosedBallCover δ S c :=
    ⟨hc_mem, fun y hy ↦ let ⟨n, hyn⟩ := mem_iUnion.mp (htcov hy);
      mem_iUnion.mpr ⟨n, hc_sub n ⟨hyn, hy⟩⟩⟩
  calc centeredHausdorffPreMeasureAux s δ S
      ≤ ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
          rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le c hc_cov
    _ ≤ ∑' n, ((2 : ℝ≥0∞) ^ s * (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + η' n) :=
          tsum_le_tsum hc_wt
    _ = ((2 : ℝ≥0∞) ^ s * ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) +
          ∑' n, (η' n : ℝ≥0∞) := by rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ((2 : ℝ≥0∞) ^ s * ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) + η := by gcongr

/-- Upper Hausdorff bound for the centered Hausdorff outer measure: for $s \ge 0$ and any
$S \subseteq Y$, $C^s(S) \le 2^s \mu_{\mathrm{H}}^s(S)$. -/
theorem centeredHausdorffOuterMeasure_le_two_rpow_mul_hausdorffMeasure {s : ℝ} (hs : 0 ≤ s)
    (S : Set Y) :
    centeredHausdorffOuterMeasure s S ≤ (2 : ℝ≥0∞) ^ s * μH[s] S := by
  rw [centeredHausdorffOuterMeasure_def]
  exact iSup₂_le fun E hES ↦
    (centeredHausdorffPreMeasure_le_two_rpow_mul_hausdorffMeasure hs E).trans (by gcongr)

/-- Upper Hausdorff bound for the centered Hausdorff Borel measure: for $s \ge 0$ and every subset
$S \subseteq Y$, $C^s(S) \le 2^s \mu_{\mathrm{H}}^s(S)$. -/
theorem centeredHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure {s : ℝ} (hs : 0 ≤ s)
    (S : Set Y) :
    centeredHausdorffMeasure s S ≤ (2 : ℝ≥0∞) ^ s * μH[s] S := by
  have hle : (centeredHausdorffMeasure s : Measure Y) ≤ ((2 : ℝ≥0∞) ^ s) • μH[s] :=
    Measure.le_iff.mpr fun B hB ↦ by
      rw [centeredHausdorffMeasure_apply_measurable hB, smul_apply, smul_eq_mul]
      exact centeredHausdorffOuterMeasure_le_two_rpow_mul_hausdorffMeasure hs B
  simpa [smul_apply, smul_eq_mul] using Measure.le_iff'.mp hle S

end HausdorffComparisons

/-! ### Lipschitz Distortion and Similarity Scaling -/

private lemma centeredHausdorffPreMeasureAux_image_le_of_dist_le
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {h : X → Y} {r : ℝ} (hr : 0 < r) (hdist : ∀ x y, dist (h x) (h y) ≤ r * dist x y)
    (s δ : ℝ) (E : Set X) :
    centeredHausdorffPreMeasureAux s (r * δ) (h '' E) ≤
      ENNReal.ofReal r ^ s * centeredHausdorffPreMeasureAux s δ E := by
  have hr_ne_zero : ENNReal.ofReal r ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
  have hr_ne_top : ENNReal.ofReal r ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [centeredHausdorffPreMeasureAux_def s δ E, ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
  refine le_iInf fun c ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
  refine le_iInf fun hc ↦ ?_
  let c' : ℕ → Option (Y × ℝ) := fun n ↦ Option.map (fun p ↦ (h p.1, r * p.2)) (c n)
  have hc' : Metric.IsCenteredClosedBallCover (r * δ) (h '' E) c' := by
    refine ⟨fun n y ρ hn ↦ ?_, ?_⟩
    · cases hcn : c n with
      | none => simp [c', hcn] at hn
      | some p =>
        simp only [c', hcn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨rfl, rfl⟩
        obtain ⟨hxE, hρ0, hρδ⟩ := hc.1 n p.1 p.2 hcn
        exact ⟨mem_image_of_mem h hxE, mul_pos hr hρ0, by nlinarith⟩
    · rintro _ ⟨x, hxE, rfl⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hc.2 hxE)
      cases hcn : c n with
      | none => simp [hcn] at hxn
      | some p =>
        simp only [hcn, Option.elim_some, Metric.mem_closedBall] at hxn
        refine mem_iUnion.mpr ⟨n, ?_⟩
        simp only [c', hcn, Option.map_some, Option.elim_some, Metric.mem_closedBall]
        exact (hdist x p.1).trans (mul_le_mul_of_nonneg_left hxn hr.le)
  calc centeredHausdorffPreMeasureAux s (r * δ) (h '' E)
      ≤ ∑' n, Option.elim (c' n) 0 fun q ↦ ENNReal.ofReal (2 * q.2) ^ s := by
          rw [centeredHausdorffPreMeasureAux_def]; exact iInf₂_le c' hc'
    _ = ENNReal.ofReal r ^ s *
          ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          cases hcn : c n with
          | none => simp [c', hcn]
          | some p =>
            simp only [c', hcn, Option.map_some, Option.elim_some]
            rw [show 2 * (r * p.2) = r * (2 * p.2) by ring, ENNReal.ofReal_mul_rpow hr.le]

end MeasureTheory

namespace LipschitzWith

section Lipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Global $K$-Lipschitz distortion bound for `PaperLib.MeasureTheory.centeredHausdorffPreMeasure`:
for $s \ge 0$ and any $S \subseteq X$, $C_0^s(f(S)) \le K^s C_0^s(S)$. -/
theorem centeredHausdorffPreMeasure_image_le {K : ℝ≥0} {f : X → Y} (hf : _root_.LipschitzWith K f)
    {s : ℝ} (hs : 0 ≤ s) (S : Set X) :
    MeasureTheory.centeredHausdorffPreMeasure s (f '' S) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.centeredHausdorffPreMeasure s S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rcases eq_or_ne K 0 with rfl | hK0
  · have hf_dist : ∀ x ∈ S, dist (f x) (f x₀) = 0 := fun x _ ↦
      le_antisymm (by simpa using hf.dist_le_mul x x₀) dist_nonneg
    have hcov_ball : ∀ δ r : ℝ, 0 < r → 2 * r ≤ δ →
        MeasureTheory.centeredHausdorffPreMeasureAux s δ (f '' S) ≤
          ENNReal.ofReal (2 * r) ^ s := fun δ r hr0 hrδ ↦ by
      let c : ℕ → Option (Y × ℝ) := fun n ↦ if n = 0 then some (f x₀, r) else none
      have hc : Metric.IsCenteredClosedBallCover δ (f '' S) c := by
        refine ⟨fun n y ρ hn ↦ ?_, fun _ ⟨x, hxS, hfx⟩ ↦ ?_⟩
        · dsimp only [c] at hn; split_ifs at hn
          simp only [Option.some.injEq, Prod.mk.injEq] at hn
          rcases hn with ⟨rfl, rfl⟩
          exact ⟨mem_image_of_mem f hx₀, hr0, hrδ⟩
        · exact mem_iUnion.mpr
            ⟨0, by simp [c, ← hfx, _root_.Metric.mem_closedBall, hf_dist x hxS, hr0.le]⟩
      rw [MeasureTheory.centeredHausdorffPreMeasureAux_def]
      refine (iInf₂_le c hc).trans_eq ?_
      rw [tsum_eq_single 0]
      · simp [c]
      · intro n hn; simp [c, hn]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [ENNReal.rpow_zero, one_mul]
      have hle1 : MeasureTheory.centeredHausdorffPreMeasure 0 (f '' S) ≤ 1 := by
        rw [MeasureTheory.centeredHausdorffPreMeasure_def]
        exact iSup₂_le fun δ hδ ↦
          (hcov_ball δ (δ / 2) (half_pos hδ) (by linarith)).trans_eq (by simp)
      have hge1 : 1 ≤ MeasureTheory.centeredHausdorffPreMeasure 0 S := by
        refine le_trans ?_
          (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
            MeasureTheory.centeredHausdorffPreMeasureAux 0 δ S) 1 zero_lt_one)
        rw [MeasureTheory.centeredHausdorffPreMeasureAux_def]
        refine le_iInf₂ fun c hc ↦ ?_
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hc.2 hx₀)
        cases hcn₀ : c n₀ with
        | none => simp [hcn₀] at hn₀
        | some p =>
          exact le_trans (by simp [hcn₀])
            (le_tsum (fun n ↦ Option.elim (c n) 0 fun q ↦ ENNReal.ofReal (2 * q.2) ^ (0 : ℝ)) n₀)
      exact hle1.trans hge1
    · rw [ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hs_pos, zero_mul,
        MeasureTheory.centeredHausdorffPreMeasure_def]
      refine iSup₂_le fun δ hδ ↦ ?_
      have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous fun r : ℝ ↦ ENNReal.ofReal (2 * r) ^ s :=
          ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
            (continuous_const.mul continuous_id))
        simpa [ENNReal.zero_rpow_of_pos hs_pos] using
          (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Eventually.mono (Ioc_mem_nhdsGT (half_pos hδ)) fun r hr ↦
          hcov_ball δ r hr.1 (by linarith [hr.2]))
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    rw [MeasureTheory.centeredHausdorffPreMeasure_def]
    refine iSup₂_le fun δ hδ ↦ ?_
    have hδ' : δ = (K : ℝ) * (δ / K) := (mul_div_cancel₀ δ hK_pos.ne').symm
    rw [hδ', ← ENNReal.ofReal_coe_nnreal]
    refine (MeasureTheory.centeredHausdorffPreMeasureAux_image_le_of_dist_le hK_pos
      hf.dist_le_mul s (δ / K) S).trans ?_
    gcongr
    rw [MeasureTheory.centeredHausdorffPreMeasure_def]
    exact le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ MeasureTheory.centeredHausdorffPreMeasureAux s ρ S)
      (δ / K) (div_pos hδ hK_pos)

/-- Global $K$-Lipschitz distortion bound for
`PaperLib.MeasureTheory.centeredHausdorffOuterMeasure`: for $s \ge 0$ and any $A \subseteq X$,
$C^s(f(A)) \le K^s C^s(A)$. -/
theorem centeredHausdorffOuterMeasure_image_le {K : ℝ≥0} {f : X → Y}
    (hf : _root_.LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) (A : Set X) :
    MeasureTheory.centeredHausdorffOuterMeasure s (f '' A) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.centeredHausdorffOuterMeasure s A := by
  rw [MeasureTheory.centeredHausdorffOuterMeasure_def]
  refine iSup₂_le fun F hFA ↦ ?_
  let E : Set X := A ∩ f ⁻¹' F
  have himg : f '' E = F :=
    Subset.antisymm (by rintro _ ⟨x, ⟨_, hxF⟩, rfl⟩; exact hxF) fun y hy ↦
      let ⟨x, hxA, hfx⟩ := hFA hy; ⟨x, ⟨hxA, by simp [mem_preimage, hfx, hy]⟩, hfx⟩
  have hEA : MeasureTheory.centeredHausdorffPreMeasure s E ≤
      MeasureTheory.centeredHausdorffOuterMeasure s A := by
    rw [MeasureTheory.centeredHausdorffOuterMeasure_def]
    exact le_iSup₂ (f := fun G (_ : G ⊆ A) ↦ MeasureTheory.centeredHausdorffPreMeasure s G)
      E inter_subset_left
  rw [← himg]
  exact (centeredHausdorffPreMeasure_image_le hf hs E).trans (by gcongr)

end Lipschitz

end LipschitzWith

namespace MeasureTheory

open _root_.MeasureTheory

section Similarity

/-- Exact scaling of `PaperLib.MeasureTheory.centeredHausdorffPreMeasure` under a bijective
similarity of ratio $r > 0$: $C_0^s(h(E)) = r^s C_0^s(E)$. -/
theorem centeredHausdorffPreMeasure_image_similarity_bijective
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {h : X → Y} (hh : Bijective h) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) (s : ℝ) (E : Set X) :
    centeredHausdorffPreMeasure s (h '' E) =
      ENNReal.ofReal r ^ s * centeredHausdorffPreMeasure s E := by
  let e : X ≃ Y := Equiv.ofBijective h hh
  have hsymm_dist : ∀ u v : Y, dist (e.symm u) (e.symm v) ≤ r⁻¹ * dist u v := fun u v ↦ by
    have heq : dist u v = r * dist (e.symm u) (e.symm v) := by
      calc dist u v = dist (e (e.symm u)) (e (e.symm v)) := by simp
        _ = r * dist (e.symm u) (e.symm v) := hdist (e.symm u) (e.symm v)
    rw [heq, inv_mul_cancel_left₀ hr.ne']
  have hsymm_img : e.symm '' (h '' E) = E := by
    change e.symm '' (e '' E) = E
    exact e.symm_image_image E
  refine le_antisymm ?_ ?_
  · rw [centeredHausdorffPreMeasure_def]
    refine iSup₂_le fun δ hδ ↦ ?_
    have hδ' : δ = r * (r⁻¹ * δ) := by rw [mul_inv_cancel_left₀ hr.ne']
    rw [hδ']
    refine (centeredHausdorffPreMeasureAux_image_le_of_dist_le hr
      (fun x y ↦ (hdist x y).le) s (r⁻¹ * δ) E).trans ?_
    gcongr
    rw [centeredHausdorffPreMeasure_def]
    exact le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦ centeredHausdorffPreMeasureAux s ρ E)
      (r⁻¹ * δ) (mul_pos (inv_pos.mpr hr) hδ)
  · rw [centeredHausdorffPreMeasure_def s E, ENNReal.mul_iSup]
    refine iSup_le fun δ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hδ ↦ ?_
    have hinv := centeredHausdorffPreMeasureAux_image_le_of_dist_le (inv_pos.mpr hr)
      hsymm_dist s (r * δ) (h '' E)
    rw [hsymm_img, inv_mul_cancel_left₀ hr.ne'] at hinv
    have hmul : ENNReal.ofReal r ^ s * ENNReal.ofReal r⁻¹ ^ s = 1 := by
      rw [← ENNReal.ofReal_mul_rpow hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one,
        ENNReal.one_rpow]
    calc ENNReal.ofReal r ^ s * centeredHausdorffPreMeasureAux s δ E
        ≤ ENNReal.ofReal r ^ s *
            (ENNReal.ofReal r⁻¹ ^ s * centeredHausdorffPreMeasureAux s (r * δ) (h '' E)) := by
          gcongr
      _ = centeredHausdorffPreMeasureAux s (r * δ) (h '' E) := by
          rw [← mul_assoc, hmul, one_mul]
      _ ≤ centeredHausdorffPreMeasure s (h '' E) := by
          rw [centeredHausdorffPreMeasure_def]
          exact le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦
            centeredHausdorffPreMeasureAux s ρ (h '' E)) (r * δ) (mul_pos hr hδ)

/-- Exact scaling of `PaperLib.MeasureTheory.centeredHausdorffOuterMeasure` under a bijective
similarity of ratio $r > 0$: $C^s(h(S)) = r^s C^s(S)$. -/
theorem centeredHausdorffOuterMeasure_image_similarity_bijective
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {h : X → Y} (hh : Bijective h) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) (s : ℝ) (S : Set X) :
    centeredHausdorffOuterMeasure s (h '' S) =
      ENNReal.ofReal r ^ s * centeredHausdorffOuterMeasure s S := by
  refine le_antisymm ?_ ?_
  · rw [centeredHausdorffOuterMeasure_def]
    refine iSup₂_le fun F hFS ↦ ?_
    let E : Set X := S ∩ h ⁻¹' F
    have himg : h '' E = F :=
      Subset.antisymm (by rintro _ ⟨x, ⟨_, hxF⟩, rfl⟩; exact hxF) fun y hy ↦
        let ⟨x, hxS, hfx⟩ := hFS hy; ⟨x, ⟨hxS, by simp [mem_preimage, hfx, hy]⟩, hfx⟩
    rw [← himg, centeredHausdorffPreMeasure_image_similarity_bijective hh hr hdist s E]
    gcongr
    rw [centeredHausdorffOuterMeasure_def]
    exact le_iSup₂ (f := fun G (_ : G ⊆ S) ↦ centeredHausdorffPreMeasure s G) E inter_subset_left
  · rw [centeredHausdorffOuterMeasure_def s S, ENNReal.mul_iSup]
    refine iSup_le fun E ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hES ↦ ?_
    rw [← centeredHausdorffPreMeasure_image_similarity_bijective hh hr hdist s E,
      centeredHausdorffOuterMeasure_def]
    exact le_iSup₂ (f := fun F (_ : F ⊆ h '' S) ↦ centeredHausdorffPreMeasure s F)
      (h '' E) (image_mono hES)

/-- Exact scaling of `PaperLib.MeasureTheory.centeredHausdorffMeasure` under a bijective
similarity of ratio $r > 0$: $C^s(h(S)) = r^s C^s(S)$ for every subset $S \subseteq X$. -/
theorem centeredHausdorffMeasure_image_similarity_bijective
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {h : X → Y} (hh : Bijective h) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) (s : ℝ) (S : Set X) :
    centeredHausdorffMeasure s (h '' S) =
      ENNReal.ofReal r ^ s * centeredHausdorffMeasure s S := by
  let e : X ≃ Y := Equiv.ofBijective h hh
  have hcont_e : Continuous e :=
    (LipschitzWith.of_dist_le' (K := r) fun x y ↦ (hdist x y).le).continuous
  have hcont_symm : Continuous e.symm := by
    refine (LipschitzWith.of_dist_le' (K := r⁻¹) fun u v ↦ ?_).continuous
    have heq : dist u v = r * dist (e.symm u) (e.symm v) := by
      calc dist u v = dist (e (e.symm u)) (e (e.symm v)) := by simp
        _ = r * dist (e.symm u) (e.symm v) := hdist (e.symm u) (e.symm v)
    rw [heq, inv_mul_cancel_left₀ hr.ne']
  let he : X ≃ₜ Y :=
    { toEquiv := e
      continuous_toFun := hcont_e
      continuous_invFun := hcont_symm }
  have hhe : (he : X → Y) = h := rfl
  have hr_ne_zero : ENNReal.ofReal r ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
  have hr_ne_top : ENNReal.ofReal r ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [centeredHausdorffMeasure_def, centeredHausdorffMeasure_def,
    ← Measure.coe_toOuterMeasure, ← Measure.coe_toOuterMeasure,
    toMeasure_toOuterMeasure, toMeasure_toOuterMeasure,
    OuterMeasure.trim_eq_iInf, OuterMeasure.trim_eq_iInf,
    ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun B ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
    refine le_iInf fun hSB ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
    refine le_iInf fun hB ↦ ?_
    have hB' : MeasurableSet (h '' B) := by
      rw [← hhe]; exact he.toMeasurableEquiv.measurableSet_image.mpr hB
    exact (iInf₂_le_of_le (h '' B) (image_mono hSB) (iInf_le _ hB')).trans_eq
      (centeredHausdorffOuterMeasure_image_similarity_bijective hh hr hdist s B)
  · refine le_iInf₂ fun B' hSB' ↦ le_iInf fun hB' ↦ ?_
    let B : Set X := he.symm '' B'
    have hSB : S ⊆ B := fun x hx ↦ ⟨h x, hSB' (mem_image_of_mem h hx), he.symm_apply_apply x⟩
    have hB : MeasurableSet B := he.symm.toMeasurableEquiv.measurableSet_image.mpr hB'
    have himgB : h '' B = B' := by rw [← hhe]; exact he.image_symm_image B'
    have hle_B :
        (⨅ B₀, ENNReal.ofReal r ^ s *
          ⨅ (_ : S ⊆ B₀) (_ : MeasurableSet B₀), centeredHausdorffOuterMeasure s B₀) ≤
          ENNReal.ofReal r ^ s * centeredHausdorffOuterMeasure s B := by
      refine iInf_le_of_le B ?_
      rw [ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
      refine iInf_le_of_le hSB ?_
      rw [ENNReal.mul_iInf_of_ne hr_ne_zero hr_ne_top]
      exact iInf_le _ hB
    exact hle_B.trans_eq
      (by rw [← centeredHausdorffOuterMeasure_image_similarity_bijective hh hr hdist s B, himgB])

end Similarity

/-! ### Unit-Interval Witnesses on `ℝ` -/

section RealWitnesses

private lemma centeredHausdorffPreMeasure_one_le_volume (E : Set ℝ) :
    centeredHausdorffPreMeasure 1 E ≤ volume E := by
  have hdom := Measure.mul_centeredHausdorffPreMeasure_le_measure (μ := (volume : Measure ℝ))
    (s := 1) zero_le_one (c := 1) (A := E) fun x _ ↦
      (eventually_of_mem self_mem_nhdsWithin fun r (_ : 0 < r) ↦
        by simp [Real.volume_closedBall]).frequently
  simpa using hdom

/-- On $\mathbb{R}$, the $1$-dimensional centered Hausdorff Borel measure coincides identically with
Lebesgue measure. -/
theorem centeredHausdorffMeasure_one_real :
    (centeredHausdorffMeasure 1 : Measure ℝ) = volume := by
  refine le_antisymm ?_ ?_
  · refine Measure.le_iff.mpr fun B hB ↦ ?_
    rw [centeredHausdorffMeasure_apply_measurable hB, centeredHausdorffOuterMeasure_def]
    exact iSup₂_le fun E hEB ↦
      (centeredHausdorffPreMeasure_one_le_volume E).trans (measure_mono hEB)
  · rw [← hausdorffMeasure_real]
    exact Measure.le_iff.mpr fun B _ ↦ hausdorffMeasure_le_centeredHausdorffMeasure zero_le_one B

/-- Exact evaluation on $\mathbb{R}$: $C_0^1([0, 1]) = 1$. -/
theorem centeredHausdorffPreMeasure_one_Icc_zero_one :
    centeredHausdorffPreMeasure 1 (Set.Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (centeredHausdorffPreMeasure_one_le_volume (Set.Icc (0 : ℝ) 1)).trans_eq
      (by simp [Real.volume_Icc])
  · calc (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ = μH[1] (Set.Icc (0 : ℝ) 1) := by rw [hausdorffMeasure_real]
      _ ≤ centeredHausdorffPreMeasure 1 (Set.Icc (0 : ℝ) 1) :=
          hausdorffMeasure_le_centeredHausdorffPreMeasure zero_le_one _

/-- Exact evaluation on $\mathbb{R}$: $C^1([0, 1]) = 1$. -/
theorem centeredHausdorffMeasure_one_Icc_zero_one :
    centeredHausdorffMeasure 1 (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [centeredHausdorffMeasure_one_real, Real.volume_Icc]
  norm_num

end RealWitnesses

end MeasureTheory

end PaperLib
