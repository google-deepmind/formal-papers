/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.MeasureTheory.Covering.Besicovitch

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Packing-Measure Density Comparisons

Under standard Lean axioms, this module establishes the upper and lower closed-ball density
comparison theorems for the Tricot–Sullivan packing pre-measure $P^s_0$ and Borel packing measure
$\mathcal{P}^s$, dual to the Hausdorff-measure density comparisons.

On any Borel pseudometric space $X$, if a measure $\mu$ satisfies the uniform local closed-ball
lower bound $c (2r)^s \le \mu(\overline{B}(x, r))$ for $x \in A$ and $0 < r \le \delta$ with
$\overline{B}(x, \delta) \subseteq U$, then $c P^s_0(A) \le \mu(U)$; passing to countable unions
over $\delta = (m + 1)^{-1}$ and using outer regularity yields $c \mathcal{P}^s(A) \le \mu(A)$
from the pointwise eventual condition $c (2r)^s \le \mu(\overline{B}(x, r))$ as $r \to 0^+$.
Conversely, on any Borel metric space with the Besicovitch covering property and any $s$-finite
measure $\mu$, if at every $x \in A$ there exist arbitrarily small radii $r > 0$ with
$\mu(\overline{B}(x, r)) \le c (2r)^s$ ($c < \infty$), then $\mu(A) \le c P^s_0(A)$ and
$\mu(A) \le c \mathcal{P}^s(A)$. Unlike Hausdorff measure comparisons, no metric covering factor
$2^s$ is lost.

## Main results

- `MeasureTheory.Measure.mul_packingPreMeasure_le_measure_of_closedBall_subset`: uniform-scale
  lower density comparison $c P^s_0(A) \le \mu(U)$.
- `MeasureTheory.Measure.mul_packingMeasure_le_measure_of_isOpen`,
  `MeasureTheory.Measure.mul_packingMeasure_le_measure`: open-set and outer-regular lower density
  comparisons $c \mathcal{P}^s(A) \le \mu(U)$ and $c \mathcal{P}^s(A) \le \mu(A)$.
- `MeasureTheory.Measure.measure_le_mul_packingPreMeasure`,
  `MeasureTheory.Measure.measure_le_mul_packingMeasure`: Besicovitch upper density comparisons
  $\mu(E) \le c P^s_0(E)$ and $\mu(A) \le c \mathcal{P}^s(A)$ for $c < \infty$.
- `MeasureTheory.Measure.packingMeasure_one_Icc_zero_one`: exact evaluation
  $\mathcal{P}^1([0, 1]) = 1$ on $\mathbb{R}$.
- `MeasureTheory.Measure.packingMeasure_one_singleton_lt_dirac`: sharpness witness with
  $\delta_0$ on $\mathbb{R}$ when the closed-ball upper density condition fails at $0$.

## References

- S. J. Taylor and C. Tricot, *Packing measure, and its evaluation for a Brownian path*,
  Trans. Amer. Math. Soc. **288** (1985), 679–699, `doi:10.1090/s0002-9947-1985-0776398-8`.
- C. D. Cutler, *The density theorem and Hausdorff inequality for packing measure in general
  metric spaces*, Illinois J. Math. **39** (1995), 676–694, `doi:10.1215/ijm/1255986272`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Stud. Adv. Math. 44,
  Cambridge Univ. Press, 1995, `doi:10.1017/CBO9780511623813`, ISBN 0-521-46576-1.
- K. J. Falconer, *Techniques in Fractal Geometry*, John Wiley & Sons, 1997; *Fractal
  Geometry*, John Wiley & Sons, 2003, `doi:10.1002/0470013850`.
* Daniel Ingebretson, *The Hausdorff and packing measure of some digital expansions*,
  arXiv:2204.04725 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory.Measure

section LowerDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lower density comparison for packing pre-measure.** If $0 < \delta$ and for every $x \in A$
the ball $\overline{B}(x, \delta)$ lies in $U$ and $c (2r)^s \le \mu(\overline{B}(x, r))$ for all
$r \in (0, \delta]$, then $c P^s_0(A) \le \mu(U)$. -/
theorem mul_packingPreMeasure_le_measure_of_closedBall_subset (μ : Measure X) {s : ℝ}
    {c : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) {A U : Set X}
    (hball : ∀ x ∈ A, closedBall x δ ⊆ U ∧
      ∀ r ∈ Ioc (0 : ℝ) δ, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (closedBall x r)) :
    c * packingPreMeasure s A ≤ μ U := by
  refine (mul_right_mono (packingPreMeasure_le_packingPreMeasureAux hδ A)).trans ?_
  dsimp only
  rw [packingPreMeasureAux_def, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun r ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hp ↦ ?_
  calc
    c * ∑ i : Fin n, ENNReal.ofReal (2 * r i) ^ s
      = ∑ i : Fin n, c * ENNReal.ofReal (2 * r i) ^ s := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, μ (closedBall (x i) (r i)) := Finset.sum_le_sum fun i _ ↦
        (hball (x i) (hp.center_mem i)).2 (r i) ⟨hp.radius_pos i, hp.radius_le i⟩
    _ = μ (⋃ i : Fin n, closedBall (x i) (r i)) := by
        rw [measure_iUnion hp.pairwise_disjoint (fun _ ↦ measurableSet_closedBall), tsum_fintype]
    _ ≤ μ U := measure_mono <| iUnion_subset fun i ↦
        (closedBall_subset_closedBall (hp.radius_le i)).trans (hball (x i) (hp.center_mem i)).1

/-- **Lower density comparison for packing measure**, open-set form. If $U \supseteq A$ is open and
at every $x \in A$ eventually $c (2r)^s \le \mu(\overline{B}(x, r))$ as $r \to 0^+$, then
$c \mathcal{P}^s(A) \le \mu(U)$. -/
theorem mul_packingMeasure_le_measure_of_isOpen (μ : Measure X) {s : ℝ} {c : ℝ≥0∞}
    {A U : Set X} (hU : IsOpen U) (hAU : A ⊆ U)
    (h : ∀ x ∈ A, ∀ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (closedBall x r)) :
    c * packingMeasure s A ≤ μ U := by
  let B : ℕ → Set X := fun m ↦ {x ∈ A | closedBall x (1 / ((m : ℝ) + 1)) ⊆ U ∧
    ∀ r ∈ Ioc (0 : ℝ) (1 / ((m : ℝ) + 1)), c * ENNReal.ofReal (2 * r) ^ s ≤ μ (closedBall x r)}
  have hB_mono : Monotone B := fun m n hmn x hx ↦ by
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact ⟨hx.1, (closedBall_subset_closedBall hle).trans hx.2.1,
      fun r hr ↦ hx.2.2 r ⟨hr.1, hr.2.trans hle⟩⟩
  have hB_iUnion : ⋃ m, B m = A := by
    refine Subset.antisymm (iUnion_subset fun _ _ hx ↦ hx.1) fun x hx ↦ ?_
    obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU x (hAU hx)
    obtain ⟨ε₂, hε₂, hε₂_le⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).mp (h x hx)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (half_pos hε₁) (half_pos hε₂))
    refine mem_iUnion.mpr ⟨m, hx, ?_, fun r hr ↦ ?_⟩
    · refine (closedBall_subset_ball ?_).trans hballU
      exact hm.trans ((min_le_left _ _).trans_lt (half_lt_self hε₁))
    · refine hε₂_le ⟨hr.1, ?_⟩
      exact hr.2.trans_lt (hm.trans ((min_le_right _ _).trans_lt (half_lt_self hε₂)))
  rw [← hB_iUnion, hB_mono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun m ↦ ?_
  refine (mul_right_mono (packingMeasure_le_packingPreMeasure s (B m))).trans ?_
  exact mul_packingPreMeasure_le_measure_of_closedBall_subset μ
    (by positivity : 0 < (1 : ℝ) / ((m : ℝ) + 1)) fun x hx ↦ hx.2

/-- **Lower density comparison for packing measure**, outer-regular form. If $\mu$ is outer regular
and at every $x \in A$ eventually $c (2r)^s \le \mu(\overline{B}(x, r))$ as $r \to 0^+$, then
$c \mathcal{P}^s(A) \le \mu(A)$. -/
theorem mul_packingMeasure_le_measure (μ : Measure X) [μ.OuterRegular] {s : ℝ} {c : ℝ≥0∞}
    {A : Set X}
    (h : ∀ x ∈ A, ∀ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ s ≤ μ (closedBall x r)) :
    c * packingMeasure s A ≤ μ A := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨U, hAU, hU, hUb⟩ := A.exists_isOpen_lt_of_lt b hb
  exact (mul_packingMeasure_le_measure_of_isOpen μ hU hAU h).trans_lt hUb

end LowerDensity

section UpperDensity

private lemma exists_monochromatic_subfinset_aux {α : Type*}
    {M : ℕ} (N : ℕ) : ∀ (k : Fin M → ℕ), ∑ m : Fin M, k m ≤ N →
      ∃ R : ℕ, ∀ (V : Finset α) (c : α → α → Fin M), (∀ u v, c u v = c v u) → R ≤ V.card →
        ∃ (m : Fin M) (S : Finset α), S ⊆ V ∧ S.card = k m ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = m := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · intro _ _
    refine ⟨1, fun V c _ hV ↦ ?_⟩
    obtain ⟨u, -⟩ := Finset.card_pos.mp hV
    exact (c u u).elim0
  induction N with
  | zero =>
    intro k hk
    refine ⟨0, fun V _ _ _ ↦ ⟨⟨0, hM⟩, ∅, Finset.empty_subset V, ?_, by simp⟩⟩
    have hk0 : k ⟨0, hM⟩ = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨0, hM⟩)).trans hk)
    simp [hk0]
  | succ N ih =>
    intro k hk
    -- Step 1: Discharge degenerate color targets `k m = 0` or `k m = 1`.
    by_cases hk0 : ∃ m : Fin M, k m = 0
    · obtain ⟨m, hm⟩ := hk0
      exact ⟨0, fun V _ _ _ ↦ ⟨m, ∅, Finset.empty_subset V, by simp [hm], by simp⟩⟩
    by_cases hk1 : ∃ m : Fin M, k m = 1
    · obtain ⟨m, hm⟩ := hk1
      refine ⟨1, fun V _ _ hV ↦ ?_⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hV
      exact ⟨m, {v}, Finset.singleton_subset_iff.mpr hv, by simp [hm], by simp⟩
    push Not at hk0 hk1
    have hk2 : ∀ m : Fin M, 2 ≤ k m := fun m ↦ by
      have h0 := hk0 m; have h1 := hk1 m; omega
    -- Step 2: Obtain inductive Ramsey thresholds for decremented targets `k m - 1`.
    have hprev : ∀ m : Fin M, ∃ R : ℕ, ∀ (V : Finset α) (c : α → α → Fin M),
        (∀ u v, c u v = c v u) → R ≤ V.card →
        ∃ (m' : Fin M) (S : Finset α), S ⊆ V ∧ S.card = Function.update k m (k m - 1) m' ∧
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = m' := by
      intro m
      refine ih (Function.update k m (k m - 1)) ?_
      have hsum : ∑ j : Fin M, Function.update k m (k m - 1) j + 1 = ∑ j : Fin M, k j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ k (Finset.mem_univ m)]
        have heq : ∑ j ∈ Finset.univ.erase m, Function.update k m (k m - 1) j =
            ∑ j ∈ Finset.univ.erase m, k j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) _ k
        have hkm : 1 ≤ k m := Nat.le_trans (by decide) (hk2 m)
        simp only [Function.update_self, heq]; omega
      omega
    choose R hR using hprev
    -- Step 3: Pigeonhole on the color classes from a pivot vertex `v₀ ∈ V`.
    refine ⟨1 + ∑ m : Fin M, R m, fun V c hc hV ↦ ?_⟩
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    let V' : Finset α := V.erase v₀
    have hV'_eq : V'.card = V.card - 1 := Finset.card_erase_of_mem hv₀
    have hV'_card : ∑ m : Fin M, R m ≤ V'.card := by omega
    let B : Fin M → Finset α := fun m ↦ V'.filter (fun u ↦ c v₀ u = m)
    have hV'_cov : V' ⊆ Finset.univ.biUnion B := fun u hu ↦
      Finset.mem_biUnion.mpr ⟨c v₀ u, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    have hsum_B : ∑ m : Fin M, R m ≤ ∑ m : Fin M, (B m).card :=
      hV'_card.trans ((Finset.card_le_card hV'_cov).trans Finset.card_biUnion_le)
    have hex_m : ∃ m : Fin M, R m ≤ (B m).card := by
      by_contra! hlt
      have : ∑ m : Fin M, (B m).card < ∑ m : Fin M, R m :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m _ ↦ hlt m
      omega
    obtain ⟨m, hm⟩ := hex_m
    obtain ⟨m', S, hSB, hS_card, hS_col⟩ := hR m (B m) c hc hm
    rcases eq_or_ne m' m with rfl | hm'm
    · have hv₀S : v₀ ∉ S := fun h ↦
        (Finset.notMem_erase v₀ V) (Finset.mem_filter.mp (hSB h)).1
      refine ⟨m', insert v₀ S, Finset.insert_subset_iff.mpr ⟨hv₀,
        hSB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv₀S, hS_card, Function.update_self]
        have := hk2 m'; omega
      · intro u hu v hv huv
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact (huv rfl).elim
        · exact (Finset.mem_filter.mp (hSB hv)).2
        · exact (hc u v).trans (Finset.mem_filter.mp (hSB hu)).2
        · exact hS_col u hu v hv huv
    · refine ⟨m', S, hSB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
        ?_, hS_col⟩
      rwa [Function.update_of_ne hm'm] at hS_card

private lemma separated_finset_card_lt_of_hasBesicovitchCovering {X : Type*} [MetricSpace X]
    [HasBesicovitchCovering X] (x₀ : X) {R ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ V : Finset X, (V : Set X) ⊆ closedBall x₀ R →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ε ≤ dist u v) → V.card < B := by
  classical
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  -- Step 1: Partition `(0, 2R]` into `M` geometric shells of ratio `q = min τ 2`.
  let q : ℝ := min τ 2
  have hq1 : 1 < q := lt_min hτ one_lt_two
  have hq2 : q ≤ 2 := min_le_right τ 2
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (2 * R / ε) hq1
  let M : ℕ := M₀ + 1
  have hM_bound : 2 * R < ε * q ^ M :=
    (div_lt_iff₀' hε).mp (hM₀.trans (pow_lt_pow_right₀ hq1 (Nat.lt_succ_self M₀)))
  obtain ⟨B, hB⟩ := exists_monochromatic_subfinset_aux (α := X) ((M : ℕ) * (N + 1))
    (fun _ : Fin M ↦ N + 1) (by simp)
  refine ⟨B + 1, fun V hVR hVsep ↦ ?_⟩
  by_contra! hle
  have hBV : B ≤ V.card := by omega
  -- Step 2: Color pairs of `V` by shell index and extract a monochromatic `(N + 1)`-subset.
  let c : X → X → Fin M := fun u v ↦
    if h : ∃ m : ℕ, m < M ∧ dist u v ≤ ε * q ^ (m + 1) then
      ⟨Nat.find h, (Nat.find_spec h).1⟩
    else ⟨0, Nat.succ_pos M₀⟩
  have hc_symm : ∀ u v, c u v = c v u := fun u v ↦ by
    dsimp [c]
    simp_rw [dist_comm u v]
  obtain ⟨m, S, hSV, hS_card, hS_col⟩ := hB V c hc_symm hBV
  let e : Fin (N + 1) ≃ S := (Equiv.cast (congrArg Fin hS_card.symm)).trans
    (Finset.equivFin S).symm
  let r₀ : ℝ := ε * q ^ (m : ℕ)
  have hr₀_pos : 0 < r₀ := mul_pos hε (pow_pos hq_pos _)
  have hpair : ∀ i j : Fin (N + 1), i ≠ j →
      r₀ ≤ dist (e i).val (e j).val ∧ dist (e i).val (e j).val ≤ q * r₀ := by
    intro i j hij
    have huS : (e i).val ∈ S := (e i).property
    have hvS : (e j).val ∈ S := (e j).property
    have huv_ne : (e i).val ≠ (e j).val := Subtype.val_injective.ne (e.injective.ne hij)
    have huv_sep : ε ≤ dist (e i).val (e j).val := hVsep _ (hSV huS) _ (hSV hvS) huv_ne
    have huv_diam : dist (e i).val (e j).val ≤ 2 * R := by
      have hiR := mem_closedBall.mp (hVR (hSV huS))
      have hjR := mem_closedBall.mp (hVR (hSV hvS))
      linarith [dist_triangle (e i).val x₀ (e j).val, dist_comm x₀ (e j).val]
    have hex_m : ∃ k : ℕ, k < M ∧ dist (e i).val (e j).val ≤ ε * q ^ (k + 1) :=
      ⟨M₀, Nat.lt_succ_self M₀, huv_diam.trans hM_bound.le⟩
    have hcol := hS_col _ huS _ hvS huv_ne
    have hcol' : (⟨Nat.find hex_m, (Nat.find_spec hex_m).1⟩ : Fin M) = m := by
      simpa [c, hex_m] using hcol
    have hfind_eq : Nat.find hex_m = (m : ℕ) := Fin.ext_iff.mp hcol'
    have hle_top : dist (e i).val (e j).val ≤ q * r₀ := by
      have hspec := (Nat.find_spec hex_m).2
      rw [hfind_eq] at hspec
      refine hspec.trans_eq ?_
      dsimp [r₀]; rw [pow_succ']; ring
    refine ⟨?_, hle_top⟩
    rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm_pos
    · dsimp [r₀]; rw [hm0, pow_zero, mul_one]; exact huv_sep
    · have hprev_lt : Nat.find hex_m - 1 < Nat.find hex_m := by rw [hfind_eq]; omega
      have hnot := Nat.find_min hex_m hprev_lt
      push Not at hnot
      have hlt_sub : Nat.find hex_m - 1 < M := by
        rw [hfind_eq]; exact (Nat.sub_lt hm_pos Nat.zero_lt_one).trans m.isLt
      have hlt_r₀ := hnot hlt_sub
      rw [hfind_eq, Nat.sub_add_cancel hm_pos] at hlt_r₀
      exact hlt_r₀.le
  -- Step 3: Build a common-radius `SatelliteConfig`, contradicting `HasBesicovitchCovering`.
  let sc : Besicovitch.SatelliteConfig X N τ :=
    { c := fun i ↦ (e i).val
      r := fun _ ↦ r₀
      rpos := fun _ ↦ hr₀_pos
      h := fun i j hij ↦ Or.inl ⟨(hpair i j hij).1, le_mul_of_one_le_left hr₀_pos.le hτ.le⟩
      hlast := fun i hi ↦
        ⟨(hpair i (Fin.last N) hi.ne).1, le_mul_of_one_le_left hr₀_pos.le hτ.le⟩
      inter := fun i hi ↦ (hpair i (Fin.last N) hi.ne).2.trans
        ((mul_le_mul_of_nonneg_right hq2 hr₀_pos.le).trans_eq (two_mul r₀)) }
  exact hN.false sc

private lemma secondCountableTopology_of_hasBesicovitchCovering (X : Type*) [MetricSpace X]
    [HasBesicovitchCovering X] : SecondCountableTopology X := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact inferInstance
  -- Step 1: Extract finite `1 / (n + 1)`-nets in `closedBall x₀ (m + 1)` via maximal separation.
  have hnet : ∀ m n : ℕ, ∃ V : Finset X, (V : Set X) ⊆ closedBall x₀ ((m : ℝ) + 1) ∧
      ∀ x ∈ closedBall x₀ ((m : ℝ) + 1), ∃ y ∈ V, dist x y < 1 / ((n : ℝ) + 1) := by
    intro m n
    let R : ℝ := (m : ℝ) + 1
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    obtain ⟨B, hB⟩ := separated_finset_card_lt_of_hasBesicovitchCovering x₀
      (R := R) (by positivity : 0 < ε)
    let P : ℕ → Prop := fun k ↦ ∃ V : Finset X, V.card = k ∧ (V : Set X) ⊆ closedBall x₀ R ∧
      ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ε ≤ dist u v
    classical
    let S_k : Finset ℕ := (Finset.range (B + 1)).filter P
    have h0S : 0 ∈ S_k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ B), ⟨∅, rfl, by simp, by simp⟩⟩
    let k₀ : ℕ := S_k.max' ⟨0, h0S⟩
    have hk₀_mem : k₀ ∈ S_k := Finset.max'_mem S_k ⟨0, h0S⟩
    obtain ⟨V, hV_card, hV_sub, hV_sep⟩ := (Finset.mem_filter.mp hk₀_mem).2
    refine ⟨V, hV_sub, fun x hx ↦ ?_⟩
    by_contra! hfar
    have hxV : x ∉ V := fun hxV ↦ by
      have hxx := hfar x hxV
      rw [dist_self] at hxx
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hV'_sep : ∀ u ∈ insert x V, ∀ v ∈ insert x V, u ≠ v → ε ≤ dist u v := by
      intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · exact hfar v hv
      · rw [dist_comm]; exact hfar u hu
      · exact hV_sep u hu v hv huv
    have hV'_sub : (↑(insert x V) : Set X) ⊆ closedBall x₀ R := by
      rw [Finset.coe_insert]
      exact insert_subset hx hV_sub
    have hk1_lt : k₀ + 1 < B := by
      rw [← hV_card, ← Finset.card_insert_of_notMem hxV]
      exact hB (insert x V) hV'_sub hV'_sep
    have hk1_mem : k₀ + 1 ∈ S_k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hk1_lt.trans (Nat.lt_succ_self B)),
        ⟨insert x V, by rw [Finset.card_insert_of_notMem hxV, hV_card], hV'_sub, hV'_sep⟩⟩
    exact (Nat.lt_succ_self k₀).not_ge (Finset.le_max' S_k (k₀ + 1) hk1_mem)
  -- Step 2: Take the countable union of these finite nets to witness separability.
  choose V _ hV_cov using hnet
  let D : Set X := ⋃ (m : ℕ) (n : ℕ), (V m n : Set X)
  have hD_cnt : D.Countable := countable_iUnion fun m ↦ countable_iUnion fun n ↦
    (V m n).countable_toSet
  have hD_dense : Dense D := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x x₀)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    obtain ⟨y, hyV, hxy⟩ := hV_cov m n x (mem_closedBall.mpr (by linarith))
    refine ⟨y, ?_, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨n, hyV⟩⟩⟩
    rw [mem_ball, dist_comm]
    exact hxy.trans hn
  have : TopologicalSpace.SeparableSpace X := ⟨⟨D, hD_cnt, hD_dense⟩⟩
  exact UniformSpace.secondCountable_of_separable X

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasBesicovitchCovering X]

/-- **Upper density comparison for packing pre-measure.** In a Borel metric space with the
Besicovitch covering property, if $\mu$ is $s$-finite, $c < \infty$, and at every $x \in E$ there
exist arbitrarily small radii $r > 0$ with $\mu(\overline{B}(x, r)) \le c (2r)^s$, then
$\mu(E) \le c P^s_0(E)$. -/
theorem measure_le_mul_packingPreMeasure (μ : Measure X) [SFinite μ] {s : ℝ} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) {E : Set X}
    (h : ∀ x ∈ E, ∃ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≤ c * ENNReal.ofReal (2 * r) ^ s) :
    μ E ≤ c * packingPreMeasure s E := by
  have : SecondCountableTopology X := secondCountableTopology_of_hasBesicovitchCovering X
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  rw [packingPreMeasure_def, iInf_subtype', ENNReal.mul_iInf (fun htop ↦ absurd htop hc)]
  refine le_iInf fun ⟨δ, hδ⟩ ↦ ?_
  let f : X → Set ℝ := fun x ↦ {r : ℝ | 0 < r ∧ μ (closedBall x r) ≤ c * ENNReal.ofReal (2 * r) ^ s}
  have hf : ∀ x ∈ E, ∀ δ' > 0, (f x ∩ Ioo 0 δ').Nonempty := fun x hx δ' hδ' ↦ by
    obtain ⟨r, hr_le, hr_mem⟩ := ((h x hx).and_eventually (Ioo_mem_nhdsGT hδ')).exists
    exact ⟨r, ⟨hr_mem.1, hr_le⟩, hr_mem⟩
  obtain ⟨t, r, ht_cnt, htE, hrt, hnull, ht_disj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f E hf (fun _ ↦ δ) (fun _ _ ↦ hδ)
  have hE_sub : E ⊆ (⋃ x ∈ t, closedBall x (r x)) ∪ (E \ ⋃ x ∈ t, closedBall x (r x)) := by
    intro x hx
    by_cases hmem : x ∈ ⋃ y ∈ t, closedBall y (r y)
    · exact Or.inl hmem
    · exact Or.inr ⟨hx, hmem⟩
  have htsum_le : (∑' x : t, ENNReal.ofReal (2 * r x.val) ^ s) ≤ packingPreMeasureAux s δ E := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun S ↦ ?_
    let e : Fin S.card ≃ S := (Finset.equivFin S).symm
    have hp : Metric.IsClosedBallPacking δ E (fun i ↦ (e i).val.val) (fun i ↦ r (e i).val.val) :=
      ⟨fun i ↦ htE (e i).val.property, fun i ↦ ⟨(hrt _ (e i).val.property).1.1, (hrt _
          (e i).val.property).2.2.le⟩,
        fun i j hij ↦ ht_disj (e i).val.property (e j).val.property
          (Subtype.val_injective.ne (Subtype.val_injective.ne (e.injective.ne hij)))⟩
    have hsum_eq : (∑ x ∈ S, ENNReal.ofReal (2 * r x.val) ^ s) =
        ∑ i : Fin S.card, ENNReal.ofReal (2 * r (e i).val.val) ^ s := by
      rw [← Finset.sum_coe_sort S]
      exact (e.sum_comp fun x : S ↦ ENNReal.ofReal (2 * r x.val) ^ s).symm
    exact hsum_eq ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp
  calc
    μ E ≤ μ ((⋃ x ∈ t, closedBall x (r x)) ∪ (E \ ⋃ x ∈ t, closedBall x (r x))) :=
        measure_mono hE_sub
    _ ≤ μ (⋃ x ∈ t, closedBall x (r x)) + μ (E \ ⋃ x ∈ t, closedBall x (r x)) :=
        measure_union_le _ _
    _ = μ (⋃ x ∈ t, closedBall x (r x)) := by rw [hnull, add_zero]
    _ = ∑' x : t, μ (closedBall x.val (r x.val)) :=
        measure_biUnion ht_cnt ht_disj fun _ _ ↦ measurableSet_closedBall
    _ ≤ ∑' x : t, c * ENNReal.ofReal (2 * r x.val) ^ s :=
        tsum_le_tsum fun x ↦ (hrt x.val x.property).1.2
    _ = c * ∑' x : t, ENNReal.ofReal (2 * r x.val) ^ s := ENNReal.tsum_mul_left
    _ ≤ c * packingPreMeasureAux s δ E := mul_right_mono htsum_le

/-- **Upper density comparison for packing measure.** In a Borel metric space with the Besicovitch
covering property, if $\mu$ is $s$-finite, $c < \infty$, and at every $x \in A$ there exist
arbitrarily small radii $r > 0$ with $\mu(\overline{B}(x, r)) \le c (2r)^s$, then
$\mu(A) \le c \mathcal{P}^s(A)$. -/
theorem measure_le_mul_packingMeasure (μ : Measure X) [SFinite μ] {s : ℝ} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) {A : Set X}
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≤ c * ENNReal.ofReal (2 * r) ^ s) :
    μ A ≤ c * packingMeasure s A := by
  have : Nonempty {t : ℕ → Set X // A ⊆ ⋃ n, t n} :=
    ⟨⟨fun _ ↦ A, subset_iUnion (fun _ ↦ A) 0⟩⟩
  rw [packingMeasure_apply, packingOuterMeasure_apply, iInf_subtype',
    ENNReal.mul_iInf (fun htop ↦ absurd htop hc)]
  refine le_iInf fun ⟨t, ht⟩ ↦ ?_
  have hcov : A ⊆ ⋃ n, A ∩ t n := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (ht hx); mem_iUnion.mpr ⟨n, hx, hn⟩
  calc
    μ A ≤ μ (⋃ n, A ∩ t n) := measure_mono hcov
    _ ≤ ∑' n, μ (A ∩ t n) := measure_iUnion_le _
    _ ≤ ∑' n, c * packingPreMeasure s (A ∩ t n) :=
        tsum_le_tsum fun n ↦ measure_le_mul_packingPreMeasure μ hc fun x hx ↦ h x hx.1
    _ ≤ ∑' n, c * packingPreMeasure s (t n) :=
        tsum_le_tsum fun n ↦ mul_right_mono (packingPreMeasure_mono inter_subset_right)
    _ = c * ∑' n, packingPreMeasure s (t n) := ENNReal.tsum_mul_left

end UpperDensity

section Witnesses

/-- Non-vacuity witness: on $\mathbb{R}$, the $1$-dimensional Borel packing measure of $[0, 1]$
equals $1$. -/
theorem packingMeasure_one_Icc_zero_one :
    packingMeasure 1 (Icc (0 : ℝ) 1) = 1 := by
  have hball : ∀ x : ℝ, ∀ r ∈ Ioi (0 : ℝ),
      (volume : Measure ℝ) (closedBall x r) = 1 * ENNReal.ofReal (2 * r) ^ (1 : ℝ) := by
    intro x r _
    rw [Real.closedBall_eq_Icc, Real.volume_Icc, one_mul, ENNReal.rpow_one]
    congr 1; ring
  have hup : packingMeasure 1 (Icc (0 : ℝ) 1) ≤ 1 := by
    have hle := mul_packingMeasure_le_measure (volume : Measure ℝ) (s := 1) (c := 1)
      (A := Icc (0 : ℝ) 1) fun x _ ↦
        eventually_nhdsWithin_of_forall fun r hr ↦ (hball x r hr).ge
    simpa [Real.volume_Icc] using hle
  have hlow : 1 ≤ packingMeasure 1 (Icc (0 : ℝ) 1) := by
    have hge := measure_le_mul_packingMeasure (volume : Measure ℝ) (s := 1) (c := 1)
      ENNReal.one_ne_top (A := Icc (0 : ℝ) 1) fun x _ ↦
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hball x r hr).le).frequently
    simpa [Real.volume_Icc] using hge
  exact le_antisymm hup hlow

/-- Sharpness witness with the Dirac point mass $\delta_0$ on $\mathbb{R}$: for every finite
constant $c < \infty$, the closed-ball upper density hypothesis fails at $0$, and
$c \mathcal{P}^1(\{0\}) = 0 < 1 = \delta_0(\{0\})$. -/
theorem packingMeasure_one_singleton_lt_dirac {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    (¬ ∃ᶠ r in 𝓝[>] 0,
      Measure.dirac (0 : ℝ) (closedBall (0 : ℝ) r) ≤
        c * ENNReal.ofReal (2 * r) ^ (1 : ℝ)) ∧
    packingMeasure 1 ({(0 : ℝ)} : Set ℝ) = 0 ∧
    Measure.dirac (0 : ℝ) ({(0 : ℝ)} : Set ℝ) = 1 ∧
    c * packingMeasure 1 ({(0 : ℝ)} : Set ℝ) < Measure.dirac (0 : ℝ) ({(0 : ℝ)} : Set ℝ) := by
  have hP0 : packingMeasure 1 ({(0 : ℝ)} : Set ℝ) = 0 :=
    packingMeasure_singleton zero_lt_one (0 : ℝ)
  have hD0 : Measure.dirac (0 : ℝ) ({(0 : ℝ)} : Set ℝ) = 1 := by
    rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton (0 : ℝ)), indicator_of_mem rfl]
    simp
  refine ⟨fun hfreq ↦ ?_, hP0, hD0, ?_⟩
  · have htend : Tendsto (fun r : ℝ ↦ c * ENNReal.ofReal (2 * r) ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (2 * r)) (𝓝[>] 0) (𝓝 0) := by
        have hlin : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hlin
      have hc_tend : Tendsto (fun x : ℝ≥0∞ ↦ c * x) (𝓝 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_const_mul hc).tendsto 0
      simpa only [Function.comp_def, ENNReal.rpow_one] using hc_tend.comp h2
    have hev_lt : ∀ᶠ r in 𝓝[>] 0, c * ENNReal.ofReal (2 * r) ^ (1 : ℝ) < 1 :=
      htend.eventually (Iio_mem_nhds zero_lt_one)
    have hev_dirac : ∀ᶠ r in 𝓝[>] 0,
        Measure.dirac (0 : ℝ) (closedBall (0 : ℝ) r) = 1 :=
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
        rw [Measure.dirac_apply' (0 : ℝ) measurableSet_closedBall,
          indicator_of_mem (mem_closedBall_self hr.le)]
        simp
    obtain ⟨r, hle, hlt, hdir⟩ := (hfreq.and_eventually (hev_lt.and hev_dirac)).exists
    rw [hdir] at hle
    exact (hle.trans_lt hlt).false
  · rw [hP0, hD0, mul_zero]
    exact zero_lt_one

end Witnesses

end MeasureTheory.Measure

end
