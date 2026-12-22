module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Jarník–Besicovitch Hausdorff Dimension Upper Bounds and Planar Witnesses

This module proves Jarník–Besicovitch Hausdorff measure vanishing and Hausdorff dimension upper
bounds for simultaneous power-law $\psi$-approximable sets, superlevel sets of
`TauCeti.simultaneousExponent`, and Liouville numbers, together with explicit nontrivial positive
and negative planar witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$:

- The **Jarník–Besicovitch Hausdorff measure vanishing and dimension upper bound**
  (`TauCeti.hausdorffMeasure_psiApproximableSet_rpow_neg_eq_zero`,
  `TauCeti.dimH_psiApproximableSet_rpow_neg_le`, `TauCeti.dimH_le_simultaneousExponent_le`,
  `TauCeti.dimH_simultaneousExponent_eq_top`, `TauCeti.dimH_setOf_liouville`).
- Explicit nontrivial positive and negative planar witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$
  (`TauCeti.zero_mem_psiApproximableSet_fin_two_inv_sq`,
  `TauCeti.sqrt_two_zero_notMem_psiApproximableSet_fin_two_inv_sq`,
  `TauCeti.exists_mem_psiApproximableSet_fin_two_inv_sq`,
  `TauCeti.exists_notMem_psiApproximableSet_fin_two_inv_sq`).

## Main declarations

- `TauCeti.hausdorffMeasure_psiApproximableSet_rpow_neg_eq_zero`,
  `TauCeti.dimH_psiApproximableSet_rpow_neg_le`, `TauCeti.dimH_le_simultaneousExponent_le`,
  `TauCeti.dimH_simultaneousExponent_eq_top`, `TauCeti.dimH_setOf_liouville`: Jarník–Besicovitch
  Hausdorff measure vanishing and Hausdorff dimension upper bounds, including zero Hausdorff
  dimension for super-exponentially approximable tuples and Liouville numbers.
- `TauCeti.zero_mem_psiApproximableSet_fin_two_inv_sq`,
  `TauCeti.sqrt_two_zero_notMem_psiApproximableSet_fin_two_inv_sq`,
  `TauCeti.exists_mem_psiApproximableSet_fin_two_inv_sq`,
  `TauCeti.exists_notMem_psiApproximableSet_fin_two_inv_sq`: nontrivial positive and negative
  planar witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### Jarník–Besicovitch Hausdorff Dimension Upper Bounds -/

section JarnikBesicovitch

universe u

private lemma univ_eq_iUnion_unitCube_translates (ι : Type*) :
    (univ : Set (ι → ℝ)) = ⋃ z : ι → ℤ, (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹' Icc 0 1 := by
  ext θ
  simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
  exact ⟨fun i ↦ -⌊θ i⌋,
    fun i ↦ by simp only [Pi.zero_apply, Int.cast_neg]; linarith [Int.floor_le (θ i)],
    fun i ↦ by simp only [Pi.one_apply, Int.cast_neg]; linarith [Int.lt_floor_add_one (θ i)]⟩

private lemma subset_iUnion_preimage_inter_unitCube {ι : Type*} {S : Set (ι → ℝ)}
    (hper : ∀ (θ : ι → ℝ) (z : ι → ℤ), (fun i ↦ θ i + (z i : ℝ)) ∈ S ↔ θ ∈ S) :
    S ⊆ ⋃ z : ι → ℤ, (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) ⁻¹' (S ∩ Icc 0 1) := fun θ hθ ↦ by
  obtain ⟨z, hz⟩ := mem_iUnion.1 (univ_eq_iUnion_unitCube_translates ι ▸ mem_univ θ)
  exact mem_iUnion.2 ⟨z, (hper θ z).2 hθ, hz⟩

private lemma resonant_unitCube_round_bounds {ι : Type*} (q : ℕ)
    {θ : ι → ℝ} (hθ : θ ∈ Icc (0 : ι → ℝ) 1) (i : ι) :
    0 ≤ round ((q : ℝ) * θ i) ∧ (round ((q : ℝ) * θ i)).toNat < q + 1 := by
  have hhalf : |(q : ℝ) * θ i - round ((q : ℝ) * θ i)| ≤ 1 / 2 := abs_sub_round _
  have h0 : 0 ≤ (q : ℝ) * θ i := mul_nonneg (Nat.cast_nonneg q) (hθ.1 i)
  have hlow : (-1 / 2 : ℝ) ≤ (round ((q : ℝ) * θ i) : ℝ) := by linarith [(abs_le.1 hhalf).2]
  have hnonneg : 0 ≤ round ((q : ℝ) * θ i) := by
    by_contra! hneg
    have hle : (round ((q : ℝ) * θ i) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    linarith
  have hqθ : (q : ℝ) * θ i ≤ q := mul_le_of_le_one_right (Nat.cast_nonneg q) (hθ.2 i)
  have hhigh : (round ((q : ℝ) * θ i) : ℝ) ≤ (q : ℝ) + 1 / 2 := by linarith [(abs_le.1 hhalf).1]
  have hltZ : round ((q : ℝ) * θ i) < (q : ℤ) + 1 := by
    by_contra! hge
    have hgeR : (q : ℝ) + 1 ≤ (round ((q : ℝ) * θ i) : ℝ) := by exact_mod_cast hge
    linarith
  have hto := Int.toNat_of_nonneg hnonneg
  exact ⟨hnonneg, by omega⟩

private lemma resonantThickenedSet_inter_unitCube_subset_closedBalls
    {ι : Type*} [Fintype ι] {ψ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (hψ : 0 ≤ ψ q) :
    resonantThickenedSet ι ψ q ∩ Icc 0 1 ⊆
      ⋃ p : ι → Fin (q + 1),
        closedBall (fun i ↦ ((p i : ℕ) : ℝ) / (q : ℝ)) (ψ q / (q : ℝ)) := by
  rintro θ ⟨hθ_res, hθ_cube⟩
  rw [mem_resonantThickenedSet_iff_abs_round] at hθ_res
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  let p : ι → Fin (q + 1) := fun i ↦
    ⟨(round ((q : ℝ) * θ i)).toNat, (resonant_unitCube_round_bounds q hθ_cube i).2⟩
  refine mem_iUnion.2 ⟨p, ?_⟩
  rw [mem_closedBall, dist_pi_le_iff (div_nonneg hψ hqR.le)]
  intro i
  rw [Real.dist_eq]
  have hcast : (((p i : ℕ) : ℝ)) = (round ((q : ℝ) * θ i) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (resonant_unitCube_round_bounds q hθ_cube i).1
  have hdiv : θ i - ((p i : ℕ) : ℝ) / (q : ℝ) =
      ((q : ℝ) * θ i - round ((q : ℝ) * θ i)) / (q : ℝ) := by
    rw [hcast]; field_simp [hqR.ne']
  rw [hdiv, abs_div, abs_of_pos hqR]
  exact div_le_div_of_nonneg_right (hθ_res.2 i) hqR.le

private lemma hausdorffMeasure_unitCube_rpow_neg_eq_zero {ι : Type u} [Fintype ι] [Nonempty ι]
    {τ s : ℝ} (hτ : (Fintype.card ι : ℝ)⁻¹ < τ) (hs : (Fintype.card ι + 1 : ℝ) / (τ + 1) < s) :
    μH[s] (psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) ∩ Icc 0 1) = 0 := by
  classical
  let n : ℕ := Fintype.card ι
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hτ_pos : 0 < τ := (inv_pos.2 hn_pos).trans hτ
  have hs_pos : 0 < s := (div_pos (by positivity) (by positivity)).trans hs
  rw [← nonpos_iff_eq_zero]
  refine hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_
  have hexp_lt : (n : ℝ) - s * (τ + 1) < -1 := by
    have h1 : (n : ℝ) + 1 < s * (τ + 1) := (div_lt_iff₀ (by positivity)).1 hs
    linarith
  have hsum_real :
      Summable (fun q : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) + s) * (q : ℝ) ^ ((n : ℝ) - s * (τ + 1))) :=
    (Real.summable_nat_rpow.2 hexp_lt).mul_left _
  have hnn_term : ∀ q : ℕ, 0 ≤ (2 : ℝ) ^ ((n : ℝ) + s) * (q : ℝ) ^ ((n : ℝ) - s * (τ + 1)) :=
    fun q ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have htsum_ne_top : (∑' q : ℕ, ENNReal.ofReal
      ((2 : ℝ) ^ ((n : ℝ) + s) * (q : ℝ) ^ ((n : ℝ) - s * (τ + 1)))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_real]
    exact ENNReal.ofReal_ne_top
  have htend_tail := ENNReal.tendsto_tsum_compl_atTop_zero htsum_ne_top
  have hrange_atTop : Tendsto Finset.range atTop atTop :=
    Finset.range_mono.tendsto_atTop_atTop fun t ↦
      ⟨t.sup id + 1, fun x hx ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  have htend_rad : Tendsto (fun Q : ℕ ↦ (Q : ℝ) ^ (-(1 + τ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 + τ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q₀, hQ₀_pos, hQ₀_rad, hQ₀_tail⟩ := ((eventually_ge_atTop 1).and <|
    (htend_rad.eventually (ge_mem_nhds hδ)).and <|
    ((htend_tail.comp hrange_atTop).eventually (gt_mem_nhds hε))).exists
  let J : Type u :=
    Σ q : ULift.{u} {q : ℕ // q ∉ Finset.range Q₀}, (ι → Fin (q.down.val + 1))
  have hJ_cnt : Countable J := inferInstance
  refine ⟨J, hJ_cnt,
    fun j i ↦ ((j.2 i : ℕ) : ℝ) / (j.1.down.val : ℝ),
    fun j ↦ (j.1.down.val : ℝ) ^ (-(1 + τ)),
    fun j ↦ ?_,
    fun θ ⟨hθ_approx, hθ_cube⟩ ↦ ?_,
    ?_⟩
  · have hq_ge : Q₀ ≤ j.1.down.val := by simpa [Finset.mem_range] using j.1.down.property
    have hQ₀_pos' : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀_pos
    exact (Real.rpow_le_rpow_of_nonpos hQ₀_pos' (by exact_mod_cast hq_ge)
      (by linarith)).trans hQ₀_rad
  · rw [mem_psiApproximableSet_iff_frequently, frequently_atTop] at hθ_approx
    obtain ⟨q, hqQ, hq_pos, p, hp⟩ := hθ_approx Q₀
    have hqQ₀ : q ∉ Finset.range Q₀ := by simpa [Finset.mem_range] using hqQ
    have hmem_res : θ ∈ resonantThickenedSet ι (fun m : ℕ ↦ (m : ℝ) ^ (-τ)) q := ⟨hq_pos, p, hp⟩
    have hcov := resonantThickenedSet_inter_unitCube_subset_closedBalls hq_pos
      (Real.rpow_nonneg (Nat.cast_nonneg q) (-τ)) ⟨hmem_res, hθ_cube⟩
    rw [mem_iUnion] at hcov
    obtain ⟨m, hm⟩ := hcov
    refine mem_iUnion.2 ⟨⟨ULift.up ⟨q, hqQ₀⟩, m⟩, ?_⟩
    have hrad_eq : (q : ℝ) ^ (-τ) / (q : ℝ) = (q : ℝ) ^ (-(1 + τ)) := by
      have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqR]
      ring_nf
    simpa [hrad_eq] using hm
  · rw [zero_add]
    have hsigma := tsum_sigma (fun (q : ULift.{u} {q : ℕ // q ∉ Finset.range Q₀})
      (_ : ι → Fin (q.down.val + 1)) ↦
      ENNReal.ofReal (2 * (q.down.val : ℝ) ^ (-(1 + τ))) ^ s)
    rw [hsigma]
    have hequiv :
        (∑' (i : ULift.{u} {q : ℕ // q ∉ Finset.range Q₀}),
          ∑' (_ : ι → Fin (i.down.val + 1)),
            ENNReal.ofReal (2 * (i.down.val : ℝ) ^ (-(1 + τ))) ^ s) =
        ∑' (q : {q : ℕ // q ∉ Finset.range Q₀}),
          ∑' (_ : ι → Fin (q.val + 1)),
            ENNReal.ofReal (2 * (q.val : ℝ) ^ (-(1 + τ))) ^ s :=
      (Equiv.ulift : ULift.{u} {q : ℕ // q ∉ Finset.range Q₀} ≃
        {q : ℕ // q ∉ Finset.range Q₀}).tsum_eq
        (fun q ↦ ∑' (_ : ι → Fin (q.val + 1)), ENNReal.ofReal (2 * (q.val : ℝ) ^ (-(1 + τ))) ^ s)
    rw [hequiv]
    refine (tsum_le_tsum fun q : {q : ℕ // q ∉ Finset.range Q₀} ↦ ?_).trans hQ₀_tail.le
    have hq_ge : Q₀ ≤ q.val := by simpa [Finset.mem_range] using q.property
    have hq_pos : 0 < q.val := Nat.lt_of_lt_of_le Nat.zero_lt_one (hQ₀_pos.trans hq_ge)
    have hq_real_pos : (0 : ℝ) < q.val := by exact_mod_cast hq_pos
    have hq_ge_one : (1 : ℝ) ≤ q.val := by exact_mod_cast hq_pos
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_pos.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_le : (((q.val + 1) ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (q.val : ℝ) ^ n := by
      push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) n
    calc (((q.val + 1) ^ n : ℕ) : ℝ) * (2 * (q.val : ℝ) ^ (-(1 + τ))) ^ s
        ≤ ((2 : ℝ) ^ n * (q.val : ℝ) ^ n) * ((2 : ℝ) ^ s * ((q.val : ℝ) ^ (-(1 + τ))) ^ s) := by
          rw [Real.mul_rpow zero_le_two (by positivity)]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((2 : ℝ) ^ n * (2 : ℝ) ^ s) * ((q.val : ℝ) ^ n * ((q.val : ℝ) ^ (-(1 + τ))) ^ s) := by
        ring
      _ = (2 : ℝ) ^ ((n : ℝ) + s) * (q.val : ℝ) ^ ((n : ℝ) - s * (τ + 1)) := by
          congr 1
          · rw [← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]
          · rw [← Real.rpow_mul hq_real_pos.le, ← Real.rpow_natCast (q.val : ℝ) n,
              ← Real.rpow_add hq_real_pos]
            congr 1; ring

/-- **Jarník–Besicovitch Hausdorff measure vanishing above the critical dimension**: for a
nonempty finite index set $\iota$ of cardinality $n = |\iota| \ge 1$, every $\tau > 1/n$, and
every $s > \frac{n + 1}{\tau + 1}$, the $s$-dimensional Hausdorff measure of
$\mathcal{W}_\iota(q \mapsto q^{-\tau})$ on $\mathbb{R}^\iota$ vanishes. -/
theorem hausdorffMeasure_psiApproximableSet_rpow_neg_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ s : ℝ} (hτ : (Fintype.card ι : ℝ)⁻¹ < τ) (hs : (Fintype.card ι + 1 : ℝ) / (τ + 1) < s) :
    μH[s] (psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ))) = 0 := by
  refine measure_mono_null
    (subset_iUnion_preimage_inter_unitCube fun _ z ↦ add_intCast_mem_psiApproximableSet_iff z) ?_
  rw [measure_iUnion_null_iff]
  intro z
  have hadd : (fun θ : ι → ℝ ↦ fun i ↦ θ i + (z i : ℝ)) =
      IsometryEquiv.vaddConst (fun i ↦ (z i : ℝ)) := by
    ext θ i
    simp [IsometryEquiv.vaddConst_apply, vadd_eq_add, add_comm (θ i)]
  rw [hadd, IsometryEquiv.hausdorffMeasure_preimage]
  exact hausdorffMeasure_unitCube_rpow_neg_eq_zero hτ hs

/-- **Jarník–Besicovitch Hausdorff dimension upper bound**: for a nonempty finite index set
$\iota$ of cardinality $n = |\iota| \ge 1$ and every $\tau > 1/n$,
$\dim_{\mathrm{H}}(\mathcal{W}_\iota(q \mapsto q^{-\tau})) \le \frac{n + 1}{\tau + 1}$. -/
theorem dimH_psiApproximableSet_rpow_neg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ : ℝ} (hτ : (Fintype.card ι : ℝ)⁻¹ < τ) :
    dimH (psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ))) ≤
      ENNReal.ofReal ((Fintype.card ι + 1 : ℝ) / (τ + 1)) := by
  let c : ℝ := (Fintype.card ι + 1 : ℝ) / (τ + 1)
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hτ_pos : 0 < τ := (inv_pos.2 hn_pos).trans hτ
  have hc_pos : 0 < c := div_pos (by positivity) (by positivity)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let c₀ : ℝ≥0 := ⟨c, hc_pos.le⟩
  let d : ℝ≥0 := c₀ + ε
  have hcd : c < (d : ℝ) := by
    change c < (c₀ : ℝ) + (ε : ℝ)
    exact lt_add_of_pos_right c (NNReal.coe_pos.2 hε)
  have hzero : μH[(d : ℝ)] (psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ))) = 0 :=
    hausdorffMeasure_psiApproximableSet_rpow_neg_eq_zero hτ hcd
  calc dimH (psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ)))
      ≤ (d : ℝ≥0∞) :=
        dimH_le_of_hausdorffMeasure_ne_top (d := d) (by rw [hzero]; exact ENNReal.zero_ne_top)
    _ = ENNReal.ofReal c + ε := by
        change ((c₀ + ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (c₀ : ℝ) + (ε : ℝ≥0∞)
        rw [ENNReal.coe_add, ENNReal.ofReal_coe_nnreal]

/-- **Hausdorff dimension upper bound for Simultaneous Diophantine Exponent Superlevel Sets**:
for a nonempty finite index set $\iota$ of cardinality $n = |\iota| \ge 1$ and every real
$\nu \ge 1/n$,
$\dim_{\mathrm{H}}(\{\theta \in \mathbb{R}^\iota : \omega(\theta) \ge \nu\}) \le
\frac{n + 1}{\nu + 1}$. -/
theorem dimH_le_simultaneousExponent_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : ℝ} (hν : (Fintype.card ι : ℝ)⁻¹ ≤ ν) :
    dimH {θ : ι → ℝ | ENNReal.ofReal ν ≤ simultaneousExponent θ} ≤
      ENNReal.ofReal ((Fintype.card ι + 1 : ℝ) / (ν + 1)) := by
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  rcases hν.eq_or_lt with rfl | hν_gt
  · have hcalc : (n + 1) / (n⁻¹ + 1) = n := by field_simp [hn_pos.ne']; ring
    rw [hcalc, ENNReal.ofReal_natCast]
    exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi ι)
  · have hν_pos : 0 < ν := (inv_pos.2 hn_pos).trans hν_gt
    have htend : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((n + 1) / (max ((n⁻¹ + ν) / 2) (ν - 1 / ((k : ℝ) + 1)) + 1)))
        atTop (𝓝 (ENNReal.ofReal ((n + 1) / (ν + 1)))) := by
      refine ENNReal.tendsto_ofReal (Tendsto.div tendsto_const_nhds ?_ (by positivity))
      have hsub_tend : Tendsto (fun k : ℕ ↦ ν - 1 / ((k : ℝ) + 1)) atTop (𝓝 ν) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hmax_tend : Tendsto (fun k : ℕ ↦ max ((n⁻¹ + ν) / 2) (ν - 1 / ((k : ℝ) + 1)))
          atTop (𝓝 (max ((n⁻¹ + ν) / 2) ν)) :=
        (tendsto_const_nhds (x := (n⁻¹ + ν) / 2)).max hsub_tend
      rw [max_eq_right (by linarith : (n⁻¹ + ν) / 2 ≤ ν)] at hmax_tend
      exact hmax_tend.add (tendsto_const_nhds (x := (1 : ℝ)))
    refine ge_of_tendsto' htend fun k ↦ ?_
    let τ : ℝ := max ((n⁻¹ + ν) / 2) (ν - 1 / ((k : ℝ) + 1))
    have hτ_gt_inv : n⁻¹ < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hτ_lt_ν : τ < ν := max_lt (by linarith) (sub_lt_self ν (by positivity))
    have hsub : {θ : ι → ℝ | ENNReal.ofReal ν ≤ simultaneousExponent θ} ⊆
        psiApproximableSet ι (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) := fun θ hθ ↦
      mem_psiApproximableSet_rpow_neg_iff.2
        (infinite_simultaneousApproximationDenominators_of_lt_simultaneousExponent
          (((ENNReal.ofReal_lt_ofReal_iff hν_pos).2 hτ_lt_ν).trans_le hθ))
    exact (dimH_mono hsub).trans (dimH_psiApproximableSet_rpow_neg_le hτ_gt_inv)

/-- The set of tuples in $\mathbb{R}^\iota$ ($|\iota| \ge 1$) with infinite simultaneous
Diophantine exponent has Hausdorff dimension zero. -/
theorem dimH_simultaneousExponent_eq_top {ι : Type*} [Fintype ι] [Nonempty ι] :
    dimH {θ : ι → ℝ | simultaneousExponent θ = ⊤} = 0 := by
  let n : ℝ := Fintype.card ι
  rw [← nonpos_iff_eq_zero]
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((n + 1) / ((m : ℝ) + 1 + 1)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  refine ge_of_tendsto' htend fun m ↦ ?_
  have hm_ge : n⁻¹ ≤ (m : ℝ) + 1 :=
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 Fintype.card_pos)).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsub : {θ : ι → ℝ | simultaneousExponent θ = ⊤} ⊆
      {θ : ι → ℝ | ENNReal.ofReal ((m : ℝ) + 1) ≤ simultaneousExponent θ} := by
    intro θ hθ
    rw [mem_ofPred_eq] at hθ ⊢
    rw [hθ]
    exact le_top
  exact (dimH_mono hsub).trans (dimH_le_simultaneousExponent_le hm_ge)

/-- The set of Liouville numbers in $\mathbb{R}$ has Hausdorff dimension zero. -/
theorem dimH_setOf_liouville : dimH {ξ : ℝ | Liouville ξ} = 0 := by
  let e : ℝ ≃ᵢ (Fin 1 → ℝ) := (IsometryEquiv.funUnique (Fin 1) ℝ).symm
  have hsub : e '' {ξ : ℝ | Liouville ξ} ⊆
      {θ : Fin 1 → ℝ | simultaneousExponent θ = ⊤} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [mem_ofPred_eq] at hξ ⊢
    have hvec : e ξ = ![ξ] := by ext i; fin_cases i; rfl
    rw [hvec]
    have hexp : simultaneousExponent ![ξ] + 1 = irrationalityExponent ξ :=
      hξ.irrational.simultaneousExponent_add_one
    rw [(irrationalityExponent_eq_top_iff ξ).2 hξ, ENNReal.add_eq_top] at hexp
    exact hexp.resolve_right ENNReal.one_ne_top
  rw [← e.dimH_image, ← nonpos_iff_eq_zero]
  exact (dimH_mono hsub).trans_eq dimH_simultaneousExponent_eq_top

end JarnikBesicovitch

/-! ### Nontrivial Planar Witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$ -/

section Witnesses

/-- Positive planar witness: $(0, 0) \in \mathcal{W}_{\mathrm{Fin}\,2}(q \mapsto q^{-2})$. -/
theorem zero_mem_psiApproximableSet_fin_two_inv_sq :
    (0 : Fin 2 → ℝ) ∈ psiApproximableSet (Fin 2) (fun q : ℕ ↦ (q : ℝ) ^ (-2 : ℝ)) := by
  rw [mem_psiApproximableSet_rpow_neg_iff]
  refine infinite_simultaneousApproximationDenominators_of_lt_simultaneousExponent ?_
  rw [simultaneousExponent_eq_top_of_forall_rat fun _ ↦ ⟨0, by simp⟩]
  exact ENNReal.ofReal_lt_top

/-- Negative planar witness: $(\sqrt{2}, 0) \notin \mathcal{W}_{\mathrm{Fin}\,2}(q \mapsto q^{-2})$,
since $\sqrt{2}$ is badly approximable with one-dimensional simultaneous exponent $1 < 2$. -/
theorem sqrt_two_zero_notMem_psiApproximableSet_fin_two_inv_sq :
    ![√2, (0 : ℝ)] ∉ psiApproximableSet (Fin 2) (fun q : ℕ ↦ (q : ℝ) ^ (-2 : ℝ)) := by
  rw [mem_psiApproximableSet_rpow_neg_iff]
  intro hinf
  have hcomp : (![√2, (0 : ℝ)] ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = ![√2] := by
    ext i; fin_cases i; rfl
  have hinf1 : (simultaneousApproximationDenominators ![√2] 2).Infinite := by
    rw [← hcomp]
    exact hinf.mono (simultaneousApproximationDenominators_mono_comp _ _ 2)
  have hle : ENNReal.ofReal 2 ≤ simultaneousExponent ![√2] :=
    le_simultaneousExponent_of_infinite hinf1
  rw [badlyApproximable_sqrt_two.simultaneousExponent_eq_one] at hle
  norm_num at hle

/-- Non-vacuity witness: $\mathcal{W}_{\mathrm{Fin}\,2}(q \mapsto q^{-2})$ is nonempty on the
nontrivial space $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem exists_mem_psiApproximableSet_fin_two_inv_sq :
    ∃ θ : Fin 2 → ℝ, θ ∈ psiApproximableSet (Fin 2) (fun q : ℕ ↦ (q : ℝ) ^ (-2 : ℝ)) :=
  ⟨0, zero_mem_psiApproximableSet_fin_two_inv_sq⟩

/-- Non-tautology witness: $\mathcal{W}_{\mathrm{Fin}\,2}(q \mapsto q^{-2})$ is a proper subset of
$\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem exists_notMem_psiApproximableSet_fin_two_inv_sq :
    ∃ θ : Fin 2 → ℝ, θ ∉ psiApproximableSet (Fin 2) (fun q : ℕ ↦ (q : ℝ) ^ (-2 : ℝ)) :=
  ⟨![√2, 0], sqrt_two_zero_notMem_psiApproximableSet_fin_two_inv_sq⟩

end Witnesses

end TauCeti
