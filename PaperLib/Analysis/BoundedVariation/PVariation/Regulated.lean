module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus

/-!
# Wiener $p$-Variation: Regulatedness, Bochner Integrability, and Strict Scale Separation

Oscillation finiteness, countability of discontinuities, Bochner integrability on sets with
countable frontier (including compact and half-open intervals) into arbitrary normed additive
commutative groups without separability hypotheses, and continuous strict scale separation across
`1 ≤ p < q`.

## Main declarations

- `HasFinitePVariationOn.finite_oscillation_ge`: for `0 < p` and `0 < η`, only finitely many
  points of `s ⊆ ℝ` have local oscillation at least `η`.
- `HasFinitePVariationOn.countable_not_continuousWithinAt`,
  `HasFinitePVariationOn.countable_not_continuousAt`: at most countably many relative and global
  discontinuities.
- `HasFinitePVariationOn.integrableOn_of_countable_frontier`,
  `HasFinitePVariationOn.integrableOn_Icc`, `HasFinitePVariationOn.integrableOn_Ico`: Bochner
  integrability into arbitrary normed additive commutative groups without separability assumptions.
- `exists_continuous_hasFinitePVariationOn_and_not_hasFinitePVariationOn`,
  `exists_continuousOn_hasFinitePVariationOn_and_not_hasFinitePVariationOn`: continuous strict
  scale separation across `1 ≤ p < q`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Regulatedness, Bochner integrability, and strict scale separation -/

section Regulated
/-- For `0 < p` and `0 < η`, a function `f : ℝ → E` into a pseudometric space `E` of finite
$p$-variation on `s ⊆ ℝ` has only finitely many points in `s` of local oscillation at least `η`. -/
theorem HasFinitePVariationOn.finite_oscillation_ge {E : Type*} [PseudoMetricSpace E] {p : ℝ}
    {f : ℝ → E} {s : Set ℝ} (hf : HasFinitePVariationOn p f s) (hp : 0 < p) {η : ℝ} (hη : 0 < η) :
    {x : ℝ | x ∈ s ∧ ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ s, η ≤ dist (f y) (f x)}.Finite := by
  let D := {x : ℝ | x ∈ s ∧ ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ s, η ≤ dist (f y) (f x)}
  by_contra hinf
  have hD_inf : D.Infinite := hinf
  have hηp : 0 < η ^ p := Real.rpow_pos_of_pos hη p
  let M : ℕ := Nat.floor ((ePVariationOn p f s).toReal / η ^ p) + 1
  have hM_gt : (ePVariationOn p f s).toReal / η ^ p < (M : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one ((ePVariationOn p f s).toReal / η ^ p)
  have hM_mul : (ePVariationOn p f s).toReal < (M : ℝ) * η ^ p := (div_lt_iff₀ hηp).mp hM_gt
  have hM_pos : 0 < M := Nat.succ_pos _
  obtain ⟨F, hFD, hF_card⟩ := hD_inf.exists_subset_card_eq M
  let x : Fin M ↪o ℝ := F.orderEmbOfFin hF_card
  have hxD : ∀ i : Fin M, x i ∈ D := fun i ↦ hFD (F.orderEmbOfFin_mem hF_card i)
  have hgap : ∃ δ > 0, ∀ i j : Fin M, i < j → x i + δ ≤ x j - δ := by
    by_cases hM2 : 2 ≤ M
    · let S := (Finset.univ.filter fun q : Fin M × Fin M ↦ q.1 < q.2).image fun q ↦ x q.2 - x q.1
      have hS_ne : S.Nonempty := Finset.Nonempty.image ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr zero_lt_one⟩⟩ _
      obtain ⟨q, hq_mem, hq_eq⟩ := Finset.mem_image.mp (S.min'_mem hS_ne)
      have hgmin : 0 < S.min' hS_ne := by
        linarith [x.strictMono (Finset.mem_filter.mp hq_mem).2, hq_eq]
      refine ⟨S.min' hS_ne / 3, by positivity, fun i j hij ↦ ?_⟩
      linarith [S.min'_le _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)]
    · exact ⟨1, zero_lt_one, fun _ _ _ ↦ by omega⟩
  obtain ⟨δ, hδ, hδ_sep⟩ := hgap
  choose y hy_mem hy_dist using fun i : Fin M ↦ (hxD i).2 δ hδ
  let u : ℕ → ℝ := fun k ↦
    if hk : k / 2 < M then
      if k % 2 = 0 then min (x ⟨k / 2, hk⟩) (y ⟨k / 2, hk⟩) else max (x ⟨k / 2, hk⟩) (y ⟨k / 2, hk⟩)
    else x ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ + δ
  have hu_mem : ∀ i : Fin M, min (x i) (y i) ∈ Metric.ball (x i) δ ∩ s ∧
      max (x i) (y i) ∈ Metric.ball (x i) δ ∩ s := fun i ↦ by
    have hxi : x i ∈ Metric.ball (x i) δ ∩ s := ⟨Metric.mem_ball_self hδ, (hxD i).1⟩
    rcases le_total (x i) (y i) with hle | hle
    · simp [min_eq_left hle, max_eq_right hle, hxi, hy_mem i]
    · simp [min_eq_right hle, max_eq_left hle, hxi, hy_mem i]
  have hball : ∀ {z w : ℝ}, z ∈ Metric.ball w δ → w - δ < z ∧ z < w + δ := fun hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz; exact ⟨by linarith, by linarith⟩
  have hu_mono : MonotoneOn u (Iic (2 * M - 1)) := fun a ha b hb hab ↦ by
    rw [mem_Iic] at ha hb
    have haM : a / 2 < M := by omega
    have hbM : b / 2 < M := by omega
    simp only [u, haM, hbM, ↓reduceDIte]
    rcases lt_or_eq_of_le (Nat.div_le_div_right hab) with hdiv | hdiv
    · have hsep := hδ_sep ⟨a / 2, haM⟩ ⟨b / 2, hbM⟩ hdiv
      have ha_hi : (if a % 2 = 0 then min (x ⟨a / 2, haM⟩) (y ⟨a / 2, haM⟩)
          else max (x ⟨a / 2, haM⟩) (y ⟨a / 2, haM⟩)) < x ⟨a / 2, haM⟩ + δ := by
        split_ifs <;> [exact (hball (hu_mem _).1.1).2; exact (hball (hu_mem _).2.1).2]
      have hb_lo : x ⟨b / 2, hbM⟩ - δ < (if b % 2 = 0 then min (x ⟨b / 2, hbM⟩) (y ⟨b / 2, hbM⟩)
          else max (x ⟨b / 2, hbM⟩) (y ⟨b / 2, hbM⟩)) := by
        split_ifs <;> [exact (hball (hu_mem _).1.1).1; exact (hball (hu_mem _).2.1).1]
      linarith
    · rw [show (⟨a / 2, haM⟩ : Fin M) = ⟨b / 2, hbM⟩ from Fin.ext hdiv]
      by_cases hmod : a % 2 = 0
      · simp only [hmod, ↓reduceIte]; split_ifs <;> [exact le_rfl; exact min_le_max]
      · simp [hmod, show b % 2 ≠ 0 by omega]
  have hu_s : ∀ k ≤ 2 * M - 1, u k ∈ s := fun k hk ↦ by
    have hkM : k / 2 < M := by omega
    simp only [u, hkM, ↓reduceDIte]
    split_ifs <;> [exact (hu_mem _).1.2; exact (hu_mem _).2.2]
  let emb : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i, fun _ _ hij ↦ by dsimp at hij; omega⟩
  have hsub : (Finset.range M).map emb ⊆ Finset.range (2 * M - 1) := fun k hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    rw [Finset.mem_range] at hi ⊢; change 2 * i < 2 * M - 1; omega
  have hterm : ∀ i ∈ Finset.range M,
      ENNReal.ofReal (η ^ p) ≤ edist (f (u (2 * i + 1))) (f (u (2 * i))) ^ p := fun i hi ↦ by
    have hiM : i < M := Finset.mem_range.mp hi
    have hu1 : u (2 * i + 1) = max (x ⟨i, hiM⟩) (y ⟨i, hiM⟩) := by
      simp only [u, show (2 * i + 1) / 2 < M by omega, ↓reduceDIte,
        show (2 * i + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      congr 2 <;> exact Fin.ext (by dsimp; omega)
    have hu0 : u (2 * i) = min (x ⟨i, hiM⟩) (y ⟨i, hiM⟩) := by
      simp only [u, show (2 * i) / 2 < M by omega, ↓reduceDIte, show (2 * i) % 2 = 0 by omega,
        ↓reduceIte]
      congr 2 <;> exact Fin.ext (by dsimp; omega)
    have hd : dist (f (max (x ⟨i, hiM⟩) (y ⟨i, hiM⟩))) (f (min (x ⟨i, hiM⟩) (y ⟨i, hiM⟩))) =
        dist (f (y ⟨i, hiM⟩)) (f (x ⟨i, hiM⟩)) := by
      rcases le_total (x ⟨i, hiM⟩) (y ⟨i, hiM⟩) with hle | hle
      · simp [max_eq_right hle, min_eq_left hle]
      · simp [max_eq_left hle, min_eq_right hle, dist_comm]
    rw [hu1, hu0, edist_dist, hd, ← ENNReal.ofReal_rpow_of_pos hη]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hy_dist ⟨i, hiM⟩)) hp.le
  have hlow : ENNReal.ofReal ((M : ℝ) * η ^ p) ≤ ePVariationOn p f s := calc
    ENNReal.ofReal ((M : ℝ) * η ^ p) = ∑ _i ∈ Finset.range M, ENNReal.ofReal (η ^ p) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    _ ≤ ∑ i ∈ Finset.range M, edist (f (u (2 * i + 1))) (f (u (2 * i))) ^ p :=
      Finset.sum_le_sum hterm
    _ = ∑ k ∈ (Finset.range M).map emb, edist (f (u (k + 1))) (f (u k)) ^ p := by
      rw [Finset.sum_map]; rfl
    _ ≤ ePVariationOn p f s := (Finset.sum_le_sum_of_subset hsub).trans
      (ePVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_s)
  linarith [(ENNReal.ofReal_le_iff_le_toReal (hasFinitePVariationOn_iff.mp hf)).mp hlow]

/-- For `0 < p`, a function `f : ℝ → E` into a pseudometric space `E` of finite $p$-variation on
`s ⊆ ℝ` has at most countably many relative discontinuities on `s`. -/
theorem HasFinitePVariationOn.countable_not_continuousWithinAt {E : Type*} [PseudoMetricSpace E]
    {p : ℝ} {f : ℝ → E} {s : Set ℝ} (hf : HasFinitePVariationOn p f s) (hp : 0 < p) :
    {x : ℝ | x ∈ s ∧ ¬ ContinuousWithinAt f s x}.Countable := by
  let D : ℕ → Set ℝ := fun k ↦
    {x : ℝ | x ∈ s ∧ ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ s, ((k : ℝ) + 1)⁻¹ ≤ dist (f y) (f x)}
  have hsub : {x : ℝ | x ∈ s ∧ ¬ ContinuousWithinAt f s x} ⊆ ⋃ k : ℕ, D k := fun x ⟨hxs, hnc⟩ ↦ by
    rw [Metric.continuousWithinAt_iff] at hnc; push Not at hnc
    obtain ⟨ε, hε, hε_bad⟩ := hnc
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ ε := by rw [inv_le_comm₀ (by positivity) hε]; linarith
    refine mem_iUnion.mpr ⟨k, hxs, fun r hr ↦ ?_⟩
    obtain ⟨y, hys, hyr, hyd⟩ := hε_bad r hr
    exact ⟨y, ⟨hyr, hys⟩, hinv_le.trans hyd⟩
  exact (countable_iUnion fun k : ℕ ↦
    (hf.finite_oscillation_ge hp (inv_pos.mpr (Nat.cast_add_one_pos k))).countable).mono hsub

/-- For `0 < p`, a function `f : ℝ → E` of finite global $p$-variation on `Set.univ` has at most
countably many points of discontinuity. -/
theorem HasFinitePVariationOn.countable_not_continuousAt {E : Type*} [PseudoMetricSpace E] {p : ℝ}
    {f : ℝ → E} (hf : HasFinitePVariationOn p f univ) (hp : 0 < p) :
    {x : ℝ | ¬ ContinuousAt f x}.Countable := by
  simpa only [mem_univ, true_and, continuousWithinAt_univ] using
    hf.countable_not_continuousWithinAt hp

/-- For any normed additive commutative group `E` (without separability assumptions), `0 < p`, and
any measurable `s ⊆ ℝ` with `μ s ≠ ⊤` and countable frontier, `HasFinitePVariationOn p f s` implies
`IntegrableOn f s μ`. -/
theorem HasFinitePVariationOn.integrableOn_of_countable_frontier {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} {f : ℝ → E} {s : Set ℝ} {μ : Measure ℝ} (hf : HasFinitePVariationOn p f s) (hp : 0 < p)
    (hs_meas : MeasurableSet s) (hs_fin : μ s ≠ ⊤) (hs_front : (frontier s).Countable) :
    IntegrableOn f s μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let g : ℝ → E := fun x ↦ if x ∈ s then f x else 0
  have hg_disc : {x : ℝ | ¬ ContinuousAt g x}.Countable := by
    refine ((hf.countable_not_continuousWithinAt hp).union hs_front).mono fun x hx ↦ ?_
    by_cases hfr : x ∈ frontier s
    · exact Or.inr hfr
    by_cases hcl : x ∈ closure s
    · have hint : x ∈ interior s := by rw [frontier, Set.mem_sdiff] at hfr; tauto
      have hs_nhds : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hint
      refine Or.inl ⟨interior_subset hint, fun hc ↦ hx ((continuousWithinAt_iff_continuousAt
        hs_nhds |>.mp hc).congr ?_)⟩
      filter_upwards [hs_nhds] with y hy; simp [g, hy]
    · exfalso; apply hx
      refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
      simp [g, show y ∉ s from fun hys ↦ hy (subset_closure hys)]
  have hgf_ae : g =ᵐ[μ.restrict s] f := by
    filter_upwards [ae_restrict_mem hs_meas] with x hx; simp [g, hx]
  refine (Measure.integrableOn_of_bounded hs_fin
    (StronglyMeasurable.of_countable_not_continuousAt hg_disc).aestronglyMeasurable
    (M := ‖f x₀‖ + pVariationSeminorm p f s) ?_).congr_fun_ae hgf_ae
  filter_upwards [ae_restrict_mem hs_meas] with x hx
  simp only [g, hx, ↓reduceIte]
  calc ‖f x‖ = ‖f x₀ + (f x - f x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := norm_add_le _ _
    _ ≤ ‖f x₀‖ + pVariationSeminorm p f s := by
      rw [← dist_eq_norm]; gcongr; exact hf.dist_le_pVariationSeminorm hp hx hx₀

private lemma countable_frontier_of_Ioo_subset {s : Set ℝ} {a b : ℝ} (h1 : Ioo a b ⊆ s)
    (h2 : s ⊆ Icc a b) : (frontier s).Countable := by
  have hsub : frontier s ⊆ {a, b} := fun x hx ↦ by
    have hxicc : x ∈ Icc a b := isClosed_Icc.closure_subset_iff.mpr h2 hx.1
    by_contra hne
    rw [mem_insert_iff, mem_singleton_iff] at hne; push Not at hne
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Ioo_mem_nhds (lt_of_le_of_ne hxicc.1 hne.1.symm) (lt_of_le_of_ne hxicc.2 hne.2)) h1))
  exact ((countable_singleton b).insert a).mono hsub

/-- Bochner integrability on compact intervals: for any normed additive commutative group `E`
(without separability hypotheses on `E`), `0 < p`, locally finite `μ`, and `Icc a b ⊆ s`,
`HasFinitePVariationOn p f s` implies `IntegrableOn f (Icc a b) μ`. -/
theorem HasFinitePVariationOn.integrableOn_Icc {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    {f : ℝ → E} {s : Set ℝ} {a b : ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hf : HasFinitePVariationOn p f s) (hp : 0 < p) (hs : Icc a b ⊆ s) :
    IntegrableOn f (Icc a b) μ :=
  (hf.mono hs).integrableOn_of_countable_frontier hp measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne
    (countable_frontier_of_Ioo_subset Ioo_subset_Icc_self Subset.rfl)

/-- Bochner integrability on `Ico a b` for any normed additive commutative group `E`, `0 < p`,
locally finite `μ`, and `Ico a b ⊆ s`. -/
theorem HasFinitePVariationOn.integrableOn_Ico {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    {f : ℝ → E} {s : Set ℝ} {a b : ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hf : HasFinitePVariationOn p f s) (hp : 0 < p) (hs : Ico a b ⊆ s) :
    IntegrableOn f (Ico a b) μ :=
  (hf.mono hs).integrableOn_of_countable_frontier hp measurableSet_Ico measure_Ico_lt_top.ne
    (countable_frontier_of_Ioo_subset Ioo_subset_Ico_self Ico_subset_Icc_self)

/-! #### Strict scale separation witness -/

private noncomputable def tentFn (r : ℝ≥0) (a b x : ℝ) : ℝ :=
  (max (min (x - a) (b - x)) 0) ^ (r : ℝ)

private lemma tentFn_nonneg (r : ℝ≥0) (a b x : ℝ) : 0 ≤ tentFn r a b x :=
  Real.rpow_nonneg (le_max_right _ _) _

private lemma tentFn_eq_zero_of_notMem_Ioo {r : ℝ≥0} (hr : 0 < r) {a b x : ℝ}
    (hx : x ∉ Ioo a b) : tentFn r a b x = 0 := by
  have hmin : min (x - a) (b - x) ≤ 0 := by
    by_cases hax : a < x
    · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_gt fun hxb ↦ hx ⟨hax, hxb⟩))
    · exact (min_le_left _ _).trans (sub_nonpos.mpr (not_lt.mp hax))
  rw [tentFn, max_eq_right hmin, Real.zero_rpow (NNReal.coe_ne_zero.mpr hr.ne')]

private lemma tentFn_midpoint (r : ℝ≥0) {a b : ℝ} (hab : a ≤ b) :
    tentFn r a b ((a + b) / 2) = ((b - a) / 2) ^ (r : ℝ) := by
  rw [tentFn, show (a + b) / 2 - a = (b - a) / 2 by ring,
    show b - (a + b) / 2 = (b - a) / 2 by ring, min_self,
    max_eq_left (div_nonneg (sub_nonneg.mpr hab) zero_le_two)]

private lemma abs_nnreal_rpow_sub_le {r : ℝ≥0} (hr : r ≤ 1) (u v : ℝ≥0) :
    |(u : ℝ) ^ (r : ℝ) - (v : ℝ) ^ (r : ℝ)| ≤ |(u : ℝ) - (v : ℝ)| ^ (r : ℝ) := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm (u : ℝ)]; exact this v u (le_of_not_ge hvu)
  have h1 : u ^ (r : ℝ) ≤ v ^ (r : ℝ) + (u - v) ^ (r : ℝ) := by
    simpa only [add_tsub_cancel_of_le hvu] using
      NNReal.rpow_add_le_add_rpow v (u - v) r.coe_nonneg (NNReal.coe_le_coe.mpr hr)
  have hge : (v : ℝ) ^ (r : ℝ) ≤ (u : ℝ) ^ (r : ℝ) :=
    Real.rpow_le_rpow v.coe_nonneg (NNReal.coe_le_coe.mpr hvu) r.coe_nonneg
  have hle : (u : ℝ) ^ (r : ℝ) ≤ (v : ℝ) ^ (r : ℝ) + ((u - v : ℝ≥0) : ℝ) ^ (r : ℝ) := by
    exact_mod_cast h1
  rw [abs_of_nonneg (sub_nonneg.mpr hge),
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hvu)), ← NNReal.coe_sub hvu]
  linarith

private lemma abs_tentFn_sub_le {r : ℝ≥0} (hr : r ≤ 1) (a b x y : ℝ) :
    |tentFn r a b x - tentFn r a b y| ≤ |x - y| ^ (r : ℝ) := by
  let u : ℝ≥0 := ⟨max (min (x - a) (b - x)) 0, le_max_right _ _⟩
  let v : ℝ≥0 := ⟨max (min (y - a) (b - y)) 0, le_max_right _ _⟩
  have huv_dist : |(u : ℝ) - (v : ℝ)| ≤ |x - y| := by
    change |max (min (x - a) (b - x)) 0 - max (min (y - a) (b - y)) 0| ≤ |x - y|
    rw [abs_le]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; constructor <;> grind
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; constructor <;> grind
  exact (abs_nnreal_rpow_sub_le hr u v).trans
    (Real.rpow_le_rpow (abs_nonneg _) huv_dist r.coe_nonneg)

private lemma holderWith_of_disjoint_tents {ι : Type*} {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {a b : ι → ℝ} {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfon : ∀ i, ∀ x ∈ Ioo (a i) (b i), f x = tentFn r (a i) (b i) x)
    (hfout : ∀ x, (∀ i, x ∉ Ioo (a i) (b i)) → f x = 0) : HolderWith 1 r f := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq]
  by_cases hsame : ∃ i, x ∈ Ioo (a i) (b i) ∧ y ∈ Ioo (a i) (b i)
  · obtain ⟨i, hxi, hyi⟩ := hsame
    rw [hfon i x hxi, hfon i y hyi]; exact abs_tentFn_sub_le hr1 (a i) (b i) x y
  · have hfx : f x ≤ |x - y| ^ (r : ℝ) := by
      by_cases hx : ∃ i, x ∈ Ioo (a i) (b i)
      · obtain ⟨i, hxi⟩ := hx
        have hbi : b i ≤ y := le_of_not_gt fun hyb ↦ hsame ⟨i, hxi, ⟨hxi.1.trans_le hxy, hyb⟩⟩
        have hb0 : tentFn r (a i) (b i) (b i) = 0 := tentFn_eq_zero_of_notMem_Ioo hr0 (by simp)
        have hval : tentFn r (a i) (b i) x =
            |tentFn r (a i) (b i) x - tentFn r (a i) (b i) (b i)| := by
          rw [hb0, sub_zero, abs_of_nonneg (tentFn_nonneg r (a i) (b i) x)]
        rw [hfon i x hxi, hval]
        refine (abs_tentFn_sub_le hr1 (a i) (b i) x (b i)).trans
          (Real.rpow_le_rpow (abs_nonneg _) ?_ r.coe_nonneg)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxi.2.le),
          abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
      · push Not at hx; rw [hfout x hx]; exact Real.rpow_nonneg (abs_nonneg _) _
    have hfy : f y ≤ |x - y| ^ (r : ℝ) := by
      by_cases hy : ∃ j, y ∈ Ioo (a j) (b j)
      · obtain ⟨j, hyj⟩ := hy
        have haj : x ≤ a j := le_of_not_gt fun hax ↦ hsame ⟨j, ⟨hax, hxy.trans_lt hyj.2⟩, hyj⟩
        have ha0 : tentFn r (a j) (b j) (a j) = 0 := tentFn_eq_zero_of_notMem_Ioo hr0 (by simp)
        have hval : tentFn r (a j) (b j) y =
            |tentFn r (a j) (b j) y - tentFn r (a j) (b j) (a j)| := by
          rw [ha0, sub_zero, abs_of_nonneg (tentFn_nonneg r (a j) (b j) y)]
        rw [hfon j y hyj, hval]
        refine (abs_tentFn_sub_le hr1 (a j) (b j) y (a j)).trans
          (Real.rpow_le_rpow (abs_nonneg _) ?_ r.coe_nonneg)
        rw [abs_of_nonneg (sub_nonneg.mpr hyj.1.le), abs_sub_comm x y,
          abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
      · push Not at hy; rw [hfout y hy]; exact Real.rpow_nonneg (abs_nonneg _) _
    exact abs_le.mpr ⟨by linarith [hf0 x, hfy], by linarith [hf0 y, hfx]⟩

private lemma dyadicTent_block_lower {p q : ℝ} (hp_pos : 0 < p) {r : ℝ≥0} (hr_eq : (r : ℝ) = 1 / q)
    {M : ℕ → ℕ} (hM1 : ∀ k, 1 ≤ M k) {f : ℝ → ℝ}
    (hfon : ∀ (k : ℕ) (j : Fin (M k)), ∀ x ∈ Ioo
      ((2 : ℝ)⁻¹ ^ (k + 1) + (j.val : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ)))
      ((2 : ℝ)⁻¹ ^ (k + 1) + ((j.val : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ))),
      f x = tentFn r
        ((2 : ℝ)⁻¹ ^ (k + 1) + (j.val : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ)))
        ((2 : ℝ)⁻¹ ^ (k + 1) + ((j.val : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ))) x)
    (hfout : ∀ x, (∀ (k : ℕ) (j : Fin (M k)), x ∉ Ioo
      ((2 : ℝ)⁻¹ ^ (k + 1) + (j.val : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ)))
      ((2 : ℝ)⁻¹ ^ (k + 1) + ((j.val : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ)))) → f x = 0)
    (hsub_block : ∀ (k : ℕ) (j : Fin (M k)), Ioo
      ((2 : ℝ)⁻¹ ^ (k + 1) + (j.val : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ)))
      ((2 : ℝ)⁻¹ ^ (k + 1) + ((j.val : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ))) ⊆
      Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k))
    (hfp : HasFinitePVariationOn p f (Icc 0 1)) (k : ℕ) :
    ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (p / q) * (M k : ℝ) ^ (1 - p / q) ≤
      pVariationSeminorm p f (Icc 0 1) ^ p := by
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) / (M n : ℝ)
  have hMp : 0 < (M k : ℝ) := Nat.cast_pos.mpr (hM1 k)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by
    have : 0 < (M n : ℝ) := Nat.cast_pos.mpr (hM1 n); positivity
  let step : ℝ := w k / 2
  have hstep_pos : 0 < step := half_pos (hw_pos k)
  let u : ℕ → ℝ := fun m ↦ (2 : ℝ)⁻¹ ^ (k + 1) + (m : ℝ) * step
  have hu_mono : MonotoneOn u (Iic (2 * M k)) := fun m₁ _ m₂ _ hm ↦ by
    have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
    dsimp only [u]; nlinarith
  have hhalf : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by rw [pow_succ]; ring
  have hu_block : ∀ m ≤ 2 * M k, u m ∈ Icc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) := fun m hm ↦ by
    have hm' : (m : ℝ) ≤ 2 * (M k : ℝ) := by exact_mod_cast hm
    have hm_le : (m : ℝ) * step ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      calc (m : ℝ) * step ≤ 2 * (M k : ℝ) * step := mul_le_mul_of_nonneg_right hm' hstep_pos.le
        _ = (M k : ℝ) * w k := by dsimp only [step]; ring
        _ = (2 : ℝ)⁻¹ ^ (k + 1) := mul_div_cancel₀ _ hMp.ne'
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    exact ⟨by dsimp only [u]; nlinarith, by dsimp only [u]; linarith⟩
  have hu_mem : ∀ m ≤ 2 * M k, u m ∈ Icc 0 1 := fun m hm ↦
    ⟨(pow_nonneg (by positivity) _).trans (hu_block m hm).1,
      (hu_block m hm).2.trans (pow_le_one₀ (by positivity) (by norm_num))⟩
  have hu_even : ∀ j ≤ M k, f (u (2 * j)) = 0 := fun j hj ↦ by
    apply hfout
    intro k' j' hmem
    obtain ⟨hlo, hhi⟩ := hu_block (2 * j) (by omega)
    have hblk := hsub_block k' j' hmem
    rcases lt_trichotomy k' k with hk' | rfl | hk'
    · have hp2 : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (k' + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hk')
      linarith [hblk.1, hhi]
    · have h2j : u (2 * j) = (2 : ℝ)⁻¹ ^ (k' + 1) + (j : ℝ) * w k' := by
        dsimp only [u, step]; push_cast; ring
      have hw_eq : (2 : ℝ)⁻¹ ^ (k' + 1) / (M k' : ℝ) = w k' := rfl
      rw [h2j, hw_eq, Set.mem_Ioo] at hmem
      have hj_gt : j'.val < j := by
        exact_mod_cast (by nlinarith [hmem.1, hw_pos k'] : (j'.val : ℝ) < j)
      have hj_lt : j < j'.val + 1 := by
        exact_mod_cast (by nlinarith [hmem.2, hw_pos k'] : (j : ℝ) < j'.val + 1)
      omega
    · have hp2 : (2 : ℝ)⁻¹ ^ k' ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hk')
      linarith [hblk.2, hlo]
  have hu_odd : ∀ j (hj : j < M k),
      f (u (2 * j + 1)) = ((2 : ℝ)⁻¹ ^ (k + 2) / (M k : ℝ)) ^ (1 / q) := fun j hj ↦ by
    let aj : ℝ := (2 : ℝ)⁻¹ ^ (k + 1) + (j : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ))
    let bj : ℝ := (2 : ℝ)⁻¹ ^ (k + 1) + ((j : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ))
    have hmid : u (2 * j + 1) = (aj + bj) / 2 := by dsimp only [u, step, w, aj, bj]; push_cast; ring
    have hlen : bj - aj = w k := by dsimp only [w, aj, bj]; ring
    have hab_lt : aj < bj := by linarith [hw_pos k, hlen]
    have hstep_eq : w k / 2 = (2 : ℝ)⁻¹ ^ (k + 2) / (M k : ℝ) := by
      dsimp only [w]; rw [pow_succ ((2 : ℝ)⁻¹) (k + 1)]; ring
    have hmem_mid : (aj + bj) / 2 ∈ Ioo aj bj := ⟨by linarith, by linarith⟩
    rw [hmid, hfon k ⟨j, hj⟩ _ hmem_mid, tentFn_midpoint r hab_lt.le, hlen, hstep_eq, hr_eq]
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ 2 * j, fun _ _ h ↦ by dsimp at h; omega⟩
  have hsub : (Finset.range (M k)).map emb ⊆ Finset.range (2 * M k) := fun m hm ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
    rw [Finset.mem_range] at hj ⊢; change 2 * j < 2 * M k; omega
  have hbase_pos : 0 ≤ (2 : ℝ)⁻¹ ^ (k + 2) / (M k : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range (M k),
      dist (f (u (2 * j + 1))) (f (u (2 * j))) ^ p =
        ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (p / q) / (M k : ℝ) ^ (p / q) := fun j hj ↦ by
    have hj' : j < M k := Finset.mem_range.mp hj
    rw [hu_odd j hj', hu_even j hj'.le, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg hbase_pos _), ← Real.rpow_mul hbase_pos,
      one_div_mul_eq_div, Real.div_rpow (by positivity) hMp.le]
  calc ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (p / q) * (M k : ℝ) ^ (1 - p / q)
      = ∑ j ∈ Finset.range (M k), dist (f (u (2 * j + 1))) (f (u (2 * j))) ^ p := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_div_assoc', mul_comm (M k : ℝ), mul_div_assoc]
        congr 1; rw [Real.rpow_sub hMp, Real.rpow_one]
    _ = ∑ m ∈ (Finset.range (M k)).map emb, dist (f (u (m + 1))) (f (u m)) ^ p := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ m ∈ Finset.range (2 * M k), dist (f (u (m + 1))) (f (u m)) ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg dist_nonneg p
    _ ≤ pVariationSeminorm p f (Icc 0 1) ^ p := hfp.sum_dist_rpow_le hp_pos hu_mono hu_mem

/-- **Strict scale separation for Wiener $p$-variation.** For any `1 ≤ p` and `p < q`, there
exists a continuous function `f : ℝ → ℝ` with `HasFinitePVariationOn q f (Icc 0 1)` and
`¬ HasFinitePVariationOn p f (Icc 0 1)`. -/
theorem exists_continuous_hasFinitePVariationOn_and_not_hasFinitePVariationOn {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) :
    ∃ f : ℝ → ℝ, Continuous f ∧ HasFinitePVariationOn q f (Icc 0 1) ∧
      ¬ HasFinitePVariationOn p f (Icc 0 1) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_ge_one : 1 ≤ q := hp.trans hpq.le
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  let r : ℝ≥0 := ⟨1 / q, (one_div_pos.mpr hq_pos).le⟩
  have hr0 : 0 < r := NNReal.coe_pos.mp (one_div_pos.mpr hq_pos)
  have hr1 : r ≤ 1 := NNReal.coe_le_coe.mp (div_le_one_of_le₀ hq_ge_one hq_pos.le)
  have hδ : 0 < 1 - p / q := sub_pos.mpr ((div_lt_one hq_pos).mpr hpq)
  have hexM : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      (k : ℝ) ≤ ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (p / q) * (M : ℝ) ^ (1 - p / q) := fun k ↦ by
    have hc : 0 < ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (p / q) := by positivity
    have htend : Tendsto (fun M : ℕ ↦ ((2 : ℝ)⁻¹ ^ (k + 2)) ^ (p / q) * (M : ℝ) ^ (1 - p / q))
        atTop atTop :=
      ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    obtain ⟨M, hM⟩ := ((tendsto_atTop.mp htend (k : ℝ)).and (eventually_ge_atTop 1)).exists
    exact ⟨M, hM.2, hM.1⟩
  choose M hM1 hMk using hexM
  let ι := Σ k : ℕ, Fin (M k)
  let w : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) / (M k : ℝ)
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦ by
    have : 0 < (M k : ℝ) := Nat.cast_pos.mpr (hM1 k); positivity
  let a : ι → ℝ := fun idx ↦ (2 : ℝ)⁻¹ ^ (idx.1 + 1) + (idx.2.val : ℝ) * w idx.1
  let b : ι → ℝ := fun idx ↦ (2 : ℝ)⁻¹ ^ (idx.1 + 1) + ((idx.2.val : ℝ) + 1) * w idx.1
  have hsub_block : ∀ idx : ι,
      Ioo (a idx) (b idx) ⊆ Ioo ((2 : ℝ)⁻¹ ^ (idx.1 + 1)) ((2 : ℝ)⁻¹ ^ idx.1) := by
    rintro ⟨k, j⟩ x ⟨hxa, hxb⟩
    have hMp : 0 < (M k : ℝ) := Nat.cast_pos.mpr (hM1 k)
    have hjM : (j.val : ℝ) + 1 ≤ (M k : ℝ) := by exact_mod_cast j.isLt
    have hj_le : ((j.val : ℝ) + 1) * w k ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      (mul_le_mul_of_nonneg_right hjM (hw_pos k).le).trans_eq (mul_div_cancel₀ _ hMp.ne')
    have h0 : 0 ≤ (j.val : ℝ) * w k := mul_nonneg (Nat.cast_nonneg _) (hw_pos k).le
    have hhalf : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by
      rw [pow_succ]; ring
    exact ⟨by dsimp only [a] at hxa; linarith, by dsimp only [b] at hxb; linarith⟩
  have hdisj : Pairwise fun i₁ i₂ : ι ↦ Disjoint (Ioo (a i₁) (b i₁)) (Ioo (a i₂) (b i₂)) := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hblk₁ : x ∈ Ioo ((2 : ℝ)⁻¹ ^ (k₁ + 1)) ((2 : ℝ)⁻¹ ^ k₁) := hsub_block ⟨k₁, j₁⟩ hx₁
    have hblk₂ : x ∈ Ioo ((2 : ℝ)⁻¹ ^ (k₂ + 1)) ((2 : ℝ)⁻¹ ^ k₂) := hsub_block ⟨k₂, j₂⟩ hx₂
    rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
    · have hp2 : (2 : ℝ)⁻¹ ^ k₂ ≤ (2 : ℝ)⁻¹ ^ (k₁ + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hk)
      linarith [hblk₁.1, hblk₂.2]
    · have hj_ne : j₁.val ≠ j₂.val := fun hj ↦ hne (Sigma.ext rfl (heq_of_eq (Fin.ext hj)))
      rcases lt_or_gt_of_ne hj_ne with hj | hj
      · have hle : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
        dsimp only [a, b] at hx₁ hx₂; nlinarith [hw_pos k₁, hx₁.2, hx₂.1]
      · have hle : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
        dsimp only [a, b] at hx₁ hx₂; nlinarith [hw_pos k₁, hx₂.2, hx₁.1]
    · have hp2 : (2 : ℝ)⁻¹ ^ k₁ ≤ (2 : ℝ)⁻¹ ^ (k₂ + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hk)
      linarith [hblk₂.1, hblk₁.2]
  let f : ℝ → ℝ := fun x ↦ if hx : ∃ i : ι, x ∈ Ioo (a i) (b i) then
    tentFn r (a (Classical.choose hx)) (b (Classical.choose hx)) x else 0
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp only [f]; split_ifs with hx <;> [exact tentFn_nonneg _ _ _ _; exact le_rfl]
  have hfon : ∀ i : ι, ∀ x ∈ Ioo (a i) (b i), f x = tentFn r (a i) (b i) x := fun i x hxi ↦ by
    have hex : ∃ j : ι, x ∈ Ioo (a j) (b j) := ⟨i, hxi⟩
    have heq : Classical.choose hex = i := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hxi
    simp only [f, hex, ↓reduceDIte, heq]
  have hfout : ∀ x, (∀ i : ι, x ∉ Ioo (a i) (b i)) → f x = 0 := fun x hx ↦ by
    have hnot : ¬ ∃ i : ι, x ∈ Ioo (a i) (b i) := by push Not; exact hx
    simp only [f, hnot, ↓reduceDIte]
  have hhold : HolderWith 1 r f := holderWith_of_disjoint_tents hr0 hr1 hf0 hfon hfout
  have hfq : HasFinitePVariationOn q f (Icc 0 1) := by
    rw [← one_div_one_div q]
    exact (hhold.holderOnWith (Icc 0 1)).hasFinitePVariationOn_Icc hr0
  refine ⟨f, hhold.continuous hr0, hfq, fun hfp ↦ ?_⟩
  let K : ℕ := Nat.floor (pVariationSeminorm p f (Icc 0 1) ^ p) + 1
  have hK_lt : pVariationSeminorm p f (Icc 0 1) ^ p < (K : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (pVariationSeminorm p f (Icc 0 1) ^ p)
  have hK_ge := (hMk K).trans (dyadicTent_block_lower hp_pos rfl hM1
    (fun k j ↦ hfon ⟨k, j⟩) (fun x hx ↦ hfout x fun ⟨k, j⟩ ↦ hx k j)
    (fun k j ↦ hsub_block ⟨k, j⟩) hfp K)
  linarith

/-- For any `1 ≤ p` and `p < q`, there exists `f : ℝ → ℝ` continuous on `[0, 1]` with
`HasFinitePVariationOn q f (Icc 0 1)` and `¬ HasFinitePVariationOn p f (Icc 0 1)`. -/
theorem exists_continuousOn_hasFinitePVariationOn_and_not_hasFinitePVariationOn {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ HasFinitePVariationOn q f (Icc 0 1) ∧
      ¬ HasFinitePVariationOn p f (Icc 0 1) :=
  (exists_continuous_hasFinitePVariationOn_and_not_hasFinitePVariationOn hp hpq).imp
    fun _ ⟨hfc, hfq, hfp⟩ ↦ ⟨hfc.continuousOn, hfq, hfp⟩

end Regulated
