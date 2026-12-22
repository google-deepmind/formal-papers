module

public import PaperLib.Analysis.Noncompactness.SequenceSpace
public import PaperLib.Topology.BorsukUlam.ClassicalLevel

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Basis

/-!
# Classical Moduli of Noncompact Convexity in $\ell_p(\mathbb{N}, \mathbb{R})$

Exact closed-form evaluations of the Goebel–Sękowski moduli of noncompact convexity
$\Delta_{\ell_p, \varphi}$ for $\varphi \in \{\chi, \beta, \alpha\}$ ($1 < p < \infty$), exact
Kuratowski unit-ball evaluation $\alpha(\overline{B}_{\ell_p}(0, 1)) = 2$ ($1 \le p < \infty$),
and $p = 1$ boundary evaluations on $\ell_1(\mathbb{N}, \mathbb{R})$.

## Main declarations

* `NormedSpace.lp_noncompactConvexityModulus_hausdorff`,
  `NormedSpace.lp_noncompactConvexityModulus_istratescu`,
  `NormedSpace.lp_noncompactConvexityModulus_kuratowski`,
  `NormedSpace.lp_kuratowskiMeasure_closedBall_eq_two`.
* `NormedSpace.lp_one_noncompactConvexityModulus_hausdorff`,
  `NormedSpace.lp_one_noncompactConvexityModulus_istratescu`,
  `NormedSpace.lp_one_noncompactConvexityModulus_kuratowski`.

## References

* Amra Rekić-Vuković, Nermin Okičić, *Another look at the continuity of moduli of noncompact
  convexity*, arXiv:2111.12407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NormedSpace

open Metric Set Bornology Filter Topology
open scoped ENNReal

section ModuliAndWitnesses

private lemma ofReal_pos_of_one_le {p : ℝ} (hp : 1 ≤ p) : 0 < ENNReal.ofReal p :=
  ENNReal.ofReal_pos.mpr (by linarith)

private lemma ofReal_ne_zero_of_one_le {p : ℝ} (hp : 1 ≤ p) : ENNReal.ofReal p ≠ 0 :=
  (ofReal_pos_of_one_le hp).ne'

private lemma toReal_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (by linarith)

private lemma rpow_p_inv {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp, Real.rpow_one]

private lemma sum_single_eq_proj (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    (∑ k ∈ Finset.range N, lp.single (ENNReal.ofReal p) k (x k)) =
      GeneralSchauderBasis.proj
        (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range N) x := by
  ext k
  rw [FunLike.coe_sum, Finset.sum_apply, lp.unconditionalBasis_proj_apply]
  simp only [lp.coeFn_single]
  rw [Finset.sum_pi_single]

private lemma exists_nat_norm_lpTail_lt {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖lpTail p hp n x‖ < ε := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (tendsto_norm_lpTail p hp x) ε hε)
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn⟩

private lemma totallyBounded_image_proj (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (N : ℕ) {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) :
    TotallyBounded (GeneralSchauderBasis.proj
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range N) '' Q) := by
  let F : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    Submodule.span ℝ ((fun k : Fin N ↦ lp.single (ENNReal.ofReal p) k.val (1 : ℝ)) '' Set.univ)
  have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_univ.image _)
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨R, hR⟩ := hQ.subset_closedBall 0
  refine ((isCompact_closedBall (0 : F) R).image continuous_subtypeVal).totallyBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hnorm_proj : ‖GeneralSchauderBasis.proj
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range N) x‖ ≤ ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_of_le_one_left (norm_nonneg x)
        (lp.norm_unconditionalBasis_proj_le (ENNReal.ofReal_ne_top (r := p)) _))
  exact ⟨⟨GeneralSchauderBasis.proj
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range N) x, by
    rw [GeneralSchauderBasis.proj_apply]
    exact F.sum_mem fun k hk ↦ F.smul_mem _ (by
      rw [lp.unconditionalBasis_apply]
      exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, mem_univ _, rfl⟩)⟩,
    mem_closedBall_zero_iff.mpr (hnorm_proj.trans (mem_closedBall_zero_iff.mp (hR hx))), rfl⟩

private lemma real_le_one_of_le_rpow_inv {S p : ℝ} (hp : 1 < p)
    (hle : S ≤ S ^ (1 / p)) : S ≤ 1 := by
  by_contra! hgt
  have hlt := Real.rpow_lt_rpow_of_exponent_lt hgt ((div_lt_one (by linarith)).mpr hp)
  rw [Real.rpow_one] at hlt; linarith

private lemma tendsto_one_sub_rpow_add (ε a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ ↦ (1 - (ε + a / ((n : ℝ) + 2)) ^ p) ^ (1 / p))
      atTop (𝓝 ((1 - ε ^ p) ^ (1 / p))) := by
  have hseq : Tendsto (fun n : ℕ ↦ ε + a / ((n : ℝ) + 2)) atTop (𝓝 (ε + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hcont : Continuous (fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p)) :=
    (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hp)).rpow_const
      fun _ ↦ Or.inr (by positivity)
  have h := hcont.continuousAt.tendsto.comp hseq
  rw [add_zero] at h; exact h

private lemma tendsto_one_sub_half_rpow_add (ε a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - ((ε + a / ((n : ℝ) + 2)) / 2) ^ p) ^ (1 / p))
      atTop (𝓝 (1 - (1 - (ε / 2) ^ p) ^ (1 / p))) :=
  (tendsto_const_nhds.sub (tendsto_one_sub_rpow_add (ε / 2) (a / 2) hp)).congr
    fun _ ↦ by ring_nf

private lemma tendsto_one_sub_rpow_div_two (ε a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - (ε + a / ((n : ℝ) + 2)) ^ p / 2) ^ (1 / p))
      atTop (𝓝 (1 - (1 - ε ^ p / 2) ^ (1 / p))) := by
  have hseq : Tendsto (fun n : ℕ ↦ ε + a / ((n : ℝ) + 2)) atTop (𝓝 (ε + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hcont : Continuous (fun t : ℝ ↦ 1 - (1 - t ^ p / 2) ^ (1 / p)) :=
    continuous_const.sub ((continuous_const.sub
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp).div_const 2)).rpow_const
        fun _ ↦ Or.inr (by positivity))
  have h := hcont.continuousAt.tendsto.comp hseq
  rw [add_zero] at h; exact h

private lemma tendsto_two_mul_one_sub_rpow (d : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ ↦ 2 * (1 - (d - 2 * ((d / 2) / ((n : ℝ) + 2))) ^ p) ^ (1 / p))
      atTop (𝓝 (2 * (1 - d ^ p) ^ (1 / p))) := by
  have hseq : Tendsto (fun n : ℕ ↦ (d / 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcont : Continuous (fun t : ℝ ↦ 2 * (1 - (d - 2 * t) ^ p) ^ (1 / p)) :=
    continuous_const.mul ((continuous_const.sub
      ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr hp)).rpow_const fun _ ↦ Or.inr (by positivity))
  have h := hcont.continuousAt.tendsto.comp hseq
  rw [mul_zero, sub_zero] at h; exact h

private noncomputable def lpShiftedSeq (p : ℝ) (r : ℝ) (n : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  (1 - r ^ p) ^ (1 / p) • lp.single (ENNReal.ofReal p) 0 (1 : ℝ) +
    r • lp.single (ENNReal.ofReal p) (n + 1) (1 : ℝ)

private lemma lpShiftedSeq_apply_zero (p : ℝ) (r : ℝ) (n : ℕ) :
    lpShiftedSeq p r n 0 = (1 - r ^ p) ^ (1 / p) := by
  simp [lpShiftedSeq]

private lemma norm_lpShiftedSeq (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : ‖lpShiftedSeq p r n‖ = 1 := by
  have hp0 : 0 < p := by linarith
  have h1r : 0 ≤ 1 - r ^ p := sub_nonneg.mpr (Real.rpow_le_one hr0 hr1 hp0.le)
  have hdisj :
      Disjoint
        (Function.support
          ((1 - r ^ p) ^ (1 / p) • lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) 0 (1 : ℝ)))
        (Function.support
          (r • lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) (n + 1) (1 : ℝ))) := by
    refine Set.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    simp only [Function.mem_support, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_single, Pi.single_apply, ne_eq] at hk1 hk2
    split_ifs at hk1 hk2 <;> simp_all
  have hpow : ‖lpShiftedSeq p r n‖ ^ p = 1 := by
    rw [lpShiftedSeq, norm_add_rpow_of_disjoint_support p hp hdisj, norm_smul, norm_smul,
      lp.norm_single (ofReal_pos_of_one_le hp), lp.norm_single (ofReal_pos_of_one_le hp),
      norm_one, mul_one, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg h1r _), Real.norm_of_nonneg hr0,
      ← Real.rpow_mul h1r, one_div_mul_cancel hp0.ne', Real.rpow_one, sub_add_cancel]
  rw [← rpow_p_inv (norm_nonneg _) hp0.ne', hpow, Real.one_rpow]

private lemma infDist_convexHull_range_lpShiftedSeq (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r ^ p) ^ (1 / p) ≤
      Metric.infDist 0 (convexHull ℝ (Set.range (lpShiftedSeq p r))) := by
  have hp0 : 0 < p := by linarith
  have h1r : 0 ≤ 1 - r ^ p := sub_nonneg.mpr (Real.rpow_le_one hr0 hr1 hp0.le)
  refine (Metric.le_infDist (convexHull_nonempty_iff.mpr ⟨_, mem_range_self 0⟩)).mpr fun z hz ↦ ?_
  have hconv : Convex ℝ {w : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) |
      w 0 = (1 - r ^ p) ^ (1 / p)} :=
    (convex_singleton ((1 - r ^ p) ^ (1 / p))).linear_preimage
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) 0).toLinearMap
  have hz0 : z 0 = (1 - r ^ p) ^ (1 / p) :=
    convexHull_min (range_subset_iff.mpr fun n ↦ lpShiftedSeq_apply_zero p r n) hconv hz
  rw [dist_zero_left]
  calc (1 - r ^ p) ^ (1 / p)
      = ‖z 0‖ := by rw [hz0, Real.norm_of_nonneg (Real.rpow_nonneg h1r _)]
    _ ≤ ‖z‖ := lp.norm_apply_le_norm (ofReal_ne_zero_of_one_le hp) z 0

private lemma hausdorff_range_lpShiftedSeq (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Metric.hausdorffNoncompactness (Set.range (lpShiftedSeq p r)) = r := by
  set A := Set.range (lpShiftedSeq p r)
  have hA_bdd : IsBounded A := isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (norm_lpShiftedSeq p hp hr0 hr1 n).le⟩
  have htail_eq : ∀ N ≥ 1, lpTailSup p hp N A = r := fun N hN ↦ by
    refine le_antisymm (lpTailSup_le p hp N hr0 ?_) ?_
    · rintro _ ⟨n, rfl⟩
      have hle : ‖lpTail p hp N (lpShiftedSeq p r n)‖ ≤
          ‖r • lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) (n + 1) (1 : ℝ)‖ := by
        refine lp.norm_mono (ofReal_ne_zero_of_one_le hp) fun k ↦ ?_
        simp only [lpTail_apply, lpShiftedSeq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
        split_ifs <;> simp_all
      simpa [norm_smul, Real.norm_of_nonneg hr0,
        lp.norm_single (ofReal_pos_of_one_le hp)] using hle
    · have heq : lpTail p hp N (lpShiftedSeq p r N) =
          r • lp.single (ENNReal.ofReal p) (N + 1) (1 : ℝ) := by
        ext k
        simp only [lpTail_apply, lpShiftedSeq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
        split_ifs <;> simp_all
      have hnorm : ‖lpTail p hp N (lpShiftedSeq p r N)‖ = r := by
        rw [heq, norm_smul, lp.norm_single (ofReal_pos_of_one_le hp), norm_one, mul_one,
          Real.norm_of_nonneg hr0]
      exact hnorm ▸ le_lpTailSup p hp N hA_bdd (mem_range_self N)
  exact tendsto_nhds_unique (lp_tendsto_lpTailSup_hausdorffNoncompactness p hp hA_bdd)
    (tendsto_atTop_of_eventually_const (i₀ := 1) htail_eq)

private lemma istratescu_range_lpShiftedSeq_ge (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * (2 : ℝ) ^ (1 / p) ≤
      Metric.istratescuNoncompactness (Set.range (lpShiftedSeq p r)) := by
  set u := lpShiftedSeq p r
  have htr_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [toReal_ofReal_of_one_le hp]; linarith
  have hdist : ∀ {m n : ℕ}, m ≠ n → dist (u m) (u n) = r * (2 : ℝ) ^ (1 / p) := fun {m n} hmn ↦ by
    have hsub : u m - u n =
        r • (lp.single (ENNReal.ofReal p) (m + 1) (1 : ℝ) -
          lp.single (ENNReal.ofReal p) (n + 1) (1 : ℝ)) := by
      dsimp [u, lpShiftedSeq]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hr0.le,
      lp.norm_single_sub_single_of_ne htr_pos (Nat.succ_ne_succ_iff.mpr hmn),
      toReal_ofReal_of_one_le hp, norm_one, Real.one_rpow, one_add_one_eq_two]
  have hu_inj : Function.Injective u := fun m n heq ↦ by
    by_contra hmn; have h1 := hdist hmn; rw [heq, dist_self] at h1
    have hpos : 0 < r * (2 : ℝ) ^ (1 / p) := by positivity
    linarith
  have hA_bdd : IsBounded (Set.range u) := isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (norm_lpShiftedSeq p hp hr0.le hr1 n).le⟩
  exact Metric.le_istratescuNoncompactness_of_isInfinitelySeparated hA_bdd
    ⟨u, hu_inj, fun n ↦ mem_range_self n, fun _ _ hmn ↦ (hdist hmn).ge⟩

private lemma lp_hausdorff_closedBall_eq_one (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Metric.hausdorffNoncompactness
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) 1) = 1 :=
  Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional lp.not_finite 0

private lemma lp_infDist_le_of_lt_hausdorff {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hA_sub : A ⊆ Metric.closedBall 0 1)
    (hA_ne : A.Nonempty) {c : ℝ} (hc0 : 0 < c) (hcA : c < Metric.hausdorffNoncompactness A) :
    Metric.infDist 0 (convexHull ℝ A) ≤ (1 - c ^ p) ^ (1 / p) := by
  have hp1 : 1 ≤ p := hp.le; have hp0 : 0 < p := by linarith
  have hA_bdd : IsBounded A := Metric.isBounded_closedBall.subset hA_sub
  let P : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun n ↦ GeneralSchauderBasis.proj
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range n)
  have hP_apply : ∀ (n : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (k : ℕ),
      P n y k = if k < n then y k else 0 := fun n y k ↦ by
    dsimp only [P]
    rw [lp.unconditionalBasis_proj_apply]
    simp only [Finset.mem_range]
  have hP_norm : ∀ (n : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)), ‖P n y‖ ≤ ‖y‖ :=
    fun n y ↦ (ContinuousLinearMap.le_opNorm _ y).trans
      (mul_le_of_le_one_left (norm_nonneg y)
        (lp.norm_unconditionalBasis_proj_le (ENNReal.ofReal_ne_top (r := p)) _))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hex_tail : ∀ n : ℕ, ∃ x ∈ A, c < ‖lpTail p hp1 n x‖ := fun n ↦ by
    by_contra hnot; push Not at hnot
    have hsup := lpTailSup_le p hp1 n hc0.le hnot
    have hle := le_of_tendsto (lp_tendsto_lpTailSup_hausdorffNoncompactness p hp1 hA_bdd)
      ((eventually_ge_atTop n).mono fun _ hm ↦ antitone_lpTailSup p hp1 hA_bdd hm)
    linarith
  let step : (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × ℕ) →
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × ℕ) := fun prev ↦
    let hx := hex_tail prev.2; let hN := exists_nat_norm_lpTail_lt hp1 hx.choose δ hδ
    (hx.choose, max (prev.2 + 1) hN.choose)
  have hstep : ∀ prev : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × ℕ,
      (step prev).1 ∈ A ∧ prev.2 < (step prev).2 ∧
      c < ‖lpTail p hp1 prev.2 (step prev).1‖ ∧
      ‖lpTail p hp1 (step prev).2 (step prev).1‖ < δ := fun prev ↦
    ⟨(hex_tail prev.2).choose_spec.1,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self prev.2) (le_max_left _ _),
      (hex_tail prev.2).choose_spec.2,
      (exists_nat_norm_lpTail_lt hp1 (hex_tail prev.2).choose δ hδ).choose_spec
        _ (le_max_right _ _)⟩
  let hN₀_init := exists_nat_norm_lpTail_lt hp1 hA_ne.some δ hδ
  let seq : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) × ℕ :=
    Nat.rec (hA_ne.some, max 1 hN₀_init.choose) fun _ prev ↦ step prev
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := fun j ↦ (seq j).1
  let N : ℕ → ℕ := fun j ↦ (seq j).2
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun j ↦ (hstep (seq j)).2.1
  have hx_mem : ∀ j, x j ∈ A := fun j ↦ by
    cases j with | zero => exact hA_ne.some_mem | succ k => exact (hstep (seq k)).1
  have htail_lt : ∀ j, ‖lpTail p hp1 (N j) (x j)‖ < δ := fun j ↦ by
    cases j with
    | zero => exact hN₀_init.choose_spec (max 1 hN₀_init.choose) (le_max_right _ _)
    | succ k => exact (hstep (seq k)).2.2.2
  have htrunc_lt : ∀ j, ‖P (N j) (x (j + 1))‖ < (1 - c ^ p) ^ (1 / p) := fun j ↦ by
    have hx1 : ‖x (j + 1)‖ ^ p ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (mem_closedBall_zero_iff.mp (hA_sub (hx_mem (j + 1)))) hp0.le
    have hsplit : ‖x (j + 1)‖ ^ p =
        ‖P (N j) (x (j + 1))‖ ^ p + ‖lpTail p hp1 (N j) (x (j + 1))‖ ^ p :=
      norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp1 (N j) (x (j + 1))
    have hcp : c ^ p < ‖lpTail p hp1 (N j) (x (j + 1))‖ ^ p :=
      Real.rpow_lt_rpow hc0.le (hstep (seq j)).2.2.1 hp0
    rw [← rpow_p_inv (norm_nonneg _) hp0.ne']
    exact Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) (by linarith) (by positivity)
  let h : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun j ↦ P (N (j + 1)) (x (j + 1)) - P (N j) (x (j + 1))
  have hdecomp : ∀ j, x (j + 1) =
      P (N j) (x (j + 1)) + h j + lpTail p hp1 (N (j + 1)) (x (j + 1)) := fun j ↦ by
    ext k; have hlt : N j < N (j + 1) := hN_mono (Nat.lt_add_one j)
    simp only [h, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
      hP_apply, lpTail_apply]; split_ifs <;> first | omega | ring
  have hh_norm : ∀ j, ‖h j‖ ≤ 1 := fun j ↦ by
    have h1 : ‖h j‖ ^ p ≤ ‖P (N (j + 1)) (x (j + 1))‖ ^ p := by
      have hdisj : Disjoint (Function.support (P (N j) (x (j + 1))))
          (Function.support (h j)) := by
        refine Set.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
        rw [Function.mem_support] at hk1 hk2
        by_cases hkNj : k < N j
        · have h1 : P (N j) (x (j + 1)) k = x (j + 1) k := by
            rw [hP_apply, ite_eq_left hkNj]
          have h2 : P (N (j + 1)) (x (j + 1)) k = x (j + 1) k := by
            rw [hP_apply, ite_eq_left (hkNj.trans (hN_mono (Nat.lt_add_one j)))]
          have hh0 : h j k = 0 := by
            dsimp only [h]; rw [FunLike.coe_sub, Pi.sub_apply, h1, h2, sub_self]
          exact hk2 hh0
        · have h1 : P (N j) (x (j + 1)) k = 0 := by
            rw [hP_apply, ite_eq_right hkNj]
          exact hk1 h1
      have hpow := norm_add_rpow_of_disjoint_support p hp1 hdisj
      rw [show P (N j) (x (j + 1)) + h j = P (N (j + 1)) (x (j + 1))
        from by dsimp [h]; abel] at hpow
      linarith [Real.rpow_nonneg (norm_nonneg (P (N j) (x (j + 1)))) p]
    have h2 := h1.trans (Real.rpow_le_one (norm_nonneg _)
      ((hP_norm (N (j + 1)) (x (j + 1))).trans
        (mem_closedBall_zero_iff.mp (hA_sub (hx_mem (j + 1))))) hp0.le)
    rw [← rpow_p_inv (norm_nonneg _) hp0.ne']
    exact (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h2
      (by positivity)).trans_eq (Real.one_rpow _)
  have hpair : ∀ {i j : ℕ}, i < j →
      Disjoint (Function.support (h i)) (Function.support (h j)) := fun {i j} hij ↦ by
    have hleN : N (i + 1) ≤ N j := hN_mono.monotone (Nat.succ_le_of_lt hij)
    refine Set.disjoint_left.mpr fun k hki hkj ↦ ?_
    rw [Function.mem_support] at hki hkj
    have hki' : P (N (i + 1)) (x (i + 1)) k - P (N i) (x (i + 1)) k ≠ 0 := by
      simpa only [h, FunLike.coe_sub, Pi.sub_apply] using hki
    have hkj' : P (N (j + 1)) (x (j + 1)) k - P (N j) (x (j + 1)) k ≠ 0 := by
      simpa only [h, FunLike.coe_sub, Pi.sub_apply] using hkj
    by_cases hk : k < N (i + 1)
    · have hk_lt_j : k < N j := hk.trans_le hleN
      have hk_lt_j1 : k < N (j + 1) := hk_lt_j.trans (hN_mono (Nat.lt_add_one j))
      rw [hP_apply, ite_eq_left hk_lt_j1, hP_apply, ite_eq_left hk_lt_j,
        sub_self] at hkj'
      exact hkj' rfl
    · have hk_ge_i : ¬ k < N i := fun hlt ↦ hk (hlt.trans (hN_mono (Nat.lt_add_one i)))
      rw [hP_apply, ite_eq_right hk, hP_apply, ite_eq_right hk_ge_i,
        sub_self] at hki'
      exact hki' rfl
  have hh_disj : (univ : Set ℕ).PairwiseDisjoint fun j ↦ Function.support (h j) :=
    fun i _ j _ hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hlt
      exacts [hpair hlt, False.elim (hij rfl), (hpair hlt).symm]
  have hzk_le : ∀ k : ℕ, 1 ≤ k →
      Metric.infDist 0 (convexHull ℝ A) ≤ (1 - c ^ p) ^ (1 / p) + (k : ℝ) ^ (1 / p - 1) + δ := by
    intro k hk1; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let z : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
      ∑ j ∈ Finset.range k, ((k : ℝ)⁻¹) • x (j + 1)
    have hsum_inv : ∑ _j ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    have hz_mem : z ∈ convexHull ℝ A :=
      (convex_convexHull ℝ A).sum_mem (fun _ _ ↦ by positivity)
        hsum_inv fun j _ ↦ subset_convexHull ℝ A (hx_mem (j + 1))
    have hz_eq : z = ((k : ℝ)⁻¹) • ∑ j ∈ Finset.range k, x (j + 1) := Finset.smul_sum.symm
    have hsum_eq : ∑ j ∈ Finset.range k, x (j + 1) =
        (∑ j ∈ Finset.range k, P (N j) (x (j + 1))) +
        (∑ j ∈ Finset.range k, h j) +
        (∑ j ∈ Finset.range k, lpTail p hp1 (N (j + 1)) (x (j + 1))) := by
      simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hdecomp j
    have hh_sum : ‖∑ j ∈ Finset.range k, h j‖ ≤ (k : ℝ) ^ (1 / p) := by
      have hpow : ‖∑ j ∈ Finset.range k, h j‖ ^ p ≤ k := by
        rw [norm_sum_rpow_of_pairwise_disjoint p hp1 (Finset.range k) h
          (hh_disj.subset (subset_univ _))]
        exact (Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_one (norm_nonneg _) (hh_norm j) hp0.le).trans (by simp)
      rw [← rpow_p_inv (norm_nonneg _) hp0.ne']
      exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (by positivity)
    have h1 : ‖∑ j ∈ Finset.range k, P (N j) (x (j + 1))‖ ≤
        k * (1 - c ^ p) ^ (1 / p) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (htrunc_lt j).le).trans (by simp))
    have h3 : ‖∑ j ∈ Finset.range k, lpTail p hp1 (N (j + 1)) (x (j + 1))‖ ≤ k * δ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (htail_lt (j + 1)).le).trans (by simp))
    have htri : ‖∑ j ∈ Finset.range k, x (j + 1)‖ ≤
        k * (1 - c ^ p) ^ (1 / p) + (k : ℝ) ^ (1 / p) + k * δ := by
      rw [hsum_eq]; exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
        (add_le_add (add_le_add h1 hh_sum) h3)
    have hpow_k : (k : ℝ)⁻¹ * (k : ℝ) ^ (1 / p) = (k : ℝ) ^ (1 / p - 1) := by
      rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, add_comm, ← sub_eq_add_neg]
    have hnorm_z : ‖z‖ ≤ (1 - c ^ p) ^ (1 / p) + (k : ℝ) ^ (1 / p - 1) + δ := by
      rw [hz_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      calc (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.range k, x (j + 1)‖
          ≤ (k : ℝ)⁻¹ * (k * (1 - c ^ p) ^ (1 / p) + (k : ℝ) ^ (1 / p) + k * δ) :=
            mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hk_pos.le)
        _ = (1 - c ^ p) ^ (1 / p) + (k : ℝ) ^ (1 / p - 1) + δ := by
            rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul, hpow_k,
              ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    exact (Metric.infDist_le_dist_of_mem hz_mem).trans (by simpa [dist_zero_left] using hnorm_z)
  have hr_neg : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hpow_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / p - 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop hr_neg).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ ↦ (1 - c ^ p) ^ (1 / p) + (k : ℝ) ^ (1 / p - 1) + δ)
      atTop (𝓝 ((1 - c ^ p) ^ (1 / p) + δ)) := by
    simpa using (tendsto_const_nhds.add hpow_lim).add tendsto_const_nhds
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hzk_le⟩)

/-- **Goebel–Sękowski Hausdorff modulus of noncompact convexity** on `ℓ_p(ℕ, ℝ)` (`1 < p`). -/
theorem lp_noncompactConvexityModulus_hausdorff (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.hausdorffNoncompactness ε = 1 - (1 - ε ^ p) ^ (1 / p) := by
  have hp1 : 1 ≤ p := hp.le; have hp0 : 0 < p := by linarith
  rcases hε.2.eq_or_lt with rfl | hε1
  · simp only [Real.one_rpow, sub_self, one_div, Real.zero_rpow (inv_ne_zero hp0.ne'), sub_zero]
    refine le_antisymm (noncompactConvexityModulus_le_one _ _ _)
      (le_noncompactConvexityModulus_iff.mpr ⟨le_rfl, fun A hA_sub hA_χ ↦ ?_⟩)
    have hle := Metric.hausdorffNoncompactness_mono hA_sub Metric.isBounded_closedBall
    rw [lp_hausdorff_closedBall_eq_one p] at hle; linarith
  · have hlower : 1 - (1 - ε ^ p) ^ (1 / p) ≤ noncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness ε := by
      refine le_noncompactConvexityModulus_iff.mpr
        ⟨sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one hε.1 hε1.le hp0.le)) _),
          fun A hA_sub hA_χ ↦ ?_⟩
      have hA_ne : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.hausdorffNoncompactness_empty] at hA_χ
        linarith [hε.1]
      have hinf_eps : Metric.infDist 0 (convexHull ℝ A) ≤ (1 - ε ^ p) ^ (1 / p) := by
        refine ge_of_tendsto
          (tendsto_one_sub_rpow_add ε (Metric.hausdorffNoncompactness A - ε) hp0.le)
          (Eventually.of_forall fun n : ℕ ↦ lp_infDist_le_of_lt_hausdorff hp hA_sub hA_ne ?_ ?_)
        · have : 0 < (Metric.hausdorffNoncompactness A - ε) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr hA_χ) (by positivity)
          linarith [hε.1]
        · have : (Metric.hausdorffNoncompactness A - ε) / ((n : ℝ) + 2) <
              Metric.hausdorffNoncompactness A - ε := div_lt_self (sub_pos.mpr hA_χ) (by linarith)
          linarith
      linarith
    have hupper : noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ε ≤ 1 - (1 - ε ^ p) ^ (1 / p) := by
      refine ge_of_tendsto (tendsto_const_nhds.sub (tendsto_one_sub_rpow_add ε (1 - ε) hp0.le))
        (Eventually.of_forall fun n : ℕ ↦ ?_)
      set r := ε + (1 - ε) / ((n : ℝ) + 2)
      have hr_gt : ε < r := by
        have : 0 < (1 - ε) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hε1) (by positivity)
        dsimp [r]; linarith
      have hr_lt : r < 1 := by
        have : (1 - ε) / ((n : ℝ) + 2) < 1 - ε := div_lt_self (sub_pos.mpr hε1) (by linarith)
        dsimp [r]; linarith
      have hr0 : 0 ≤ r := hε.1.trans hr_gt.le
      refine (noncompactConvexityModulus_le
        (range_subset_iff.mpr fun m ↦ mem_closedBall_zero_iff.mpr
          (norm_lpShiftedSeq p hp1 hr0 hr_lt.le m).le)
        (by rw [hausdorff_range_lpShiftedSeq p hp1 hr0 hr_lt.le]; exact hr_gt)).trans ?_
      linarith [infDist_convexHull_range_lpShiftedSeq p hp1 hr0 hr_lt.le]
    exact le_antisymm hupper hlower

private lemma lp_one_sub_half_rpow_le_of_hausdorff {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (1 / p)))
    {A : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hA_sub : A ⊆ Metric.closedBall 0 1)
    (hA_le : ε < (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A) :
    1 - (1 - ε ^ p / 2) ^ (1 / p) ≤ 1 - Metric.infDist 0 (convexHull ℝ A) := by
  have hp0 : 0 < p := by linarith
  rcases hε.2.eq_or_lt with rfl | hε2
  · have hle := Metric.hausdorffNoncompactness_mono hA_sub Metric.isBounded_closedBall
    rw [lp_hausdorff_closedBall_eq_one p] at hle
    have : (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A ≤ (2 : ℝ) ^ (1 / p) :=
      mul_le_of_le_one_right (by positivity) hle
    linarith
  · have hχ_gt : (2 : ℝ) ^ (-1 / p) * ε < Metric.hausdorffNoncompactness A := by
      have hmul := mul_lt_mul_of_pos_left hA_le (by positivity : 0 < (2 : ℝ) ^ (-1 / p))
      have h2 : (2 : ℝ) ^ (-1 / p) * ((2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A) =
          Metric.hausdorffNoncompactness A := by
        rw [← mul_assoc, ← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
      linarith
    have hmem_Icc : (2 : ℝ) ^ (-1 / p) * ε ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (by positivity) hε.1,
      (mul_le_mul_of_nonneg_left hε2.le (by positivity)).trans_eq
        (by rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero])⟩
    have hmod := (le_noncompactConvexityModulus_iff.mp
      (lp_noncompactConvexityModulus_hausdorff p hp hmem_Icc).ge).2 A hA_sub hχ_gt
    have hpow_eq : ((2 : ℝ) ^ (-1 / p) * ε) ^ p = ε ^ p / 2 := by
      rw [Real.mul_rpow (by positivity) hε.1, ← Real.rpow_mul zero_le_two, neg_div,
        neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one, inv_mul_eq_div]
    rwa [hpow_eq] at hmod

/-- **Goebel–Sękowski Istrăţescu modulus** on `ℓ_p(ℕ, ℝ)` (`1 < p`). -/
theorem lp_noncompactConvexityModulus_istratescu (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (1 / p))) :
    noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.istratescuNoncompactness ε = 1 - (1 - ε ^ p / 2) ^ (1 / p) := by
  have hp1 : 1 ≤ p := hp.le; have hp0 : 0 < p := by linarith
  have h2p : ε ^ p ≤ 2 := by
    calc ε ^ p ≤ ((2 : ℝ) ^ (1 / p)) ^ p := Real.rpow_le_rpow hε.1 hε.2 hp0.le
      _ = 2 := by rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hlower : 1 - (1 - ε ^ p / 2) ^ (1 / p) ≤ noncompactConvexityModulus
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.istratescuNoncompactness ε :=
    le_noncompactConvexityModulus_iff.mpr
      ⟨sub_le_self 1 (Real.rpow_nonneg (by linarith) _), fun A hA_sub hA_β ↦
        lp_one_sub_half_rpow_le_of_hausdorff hp hε hA_sub
          (hA_β.trans_le
            (lp_istratescuNoncompactness_le p hp1 (Metric.isBounded_closedBall.subset hA_sub)))⟩
  have hupper : noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.istratescuNoncompactness ε ≤ 1 - (1 - ε ^ p / 2) ^ (1 / p) := by
    rcases hε.2.eq_or_lt with rfl | hε2
    · have h2p' : ((2 : ℝ) ^ (1 / p)) ^ p = 2 := by
        rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [h2p', div_self two_ne_zero, sub_self, one_div, Real.zero_rpow (inv_ne_zero hp0.ne'),
        sub_zero]
      exact noncompactConvexityModulus_le_one _ _ _
    · refine ge_of_tendsto
          (tendsto_one_sub_rpow_div_two ε ((2 : ℝ) ^ (1 / p) - ε) hp0.le)
          (Eventually.of_forall fun n : ℕ ↦ ?_)
      set s := ε + ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2)
      have hs_gt : ε < s := by
        have : 0 < ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2) :=
          div_pos (sub_pos.mpr hε2) (by positivity)
        dsimp [s]; linarith
      have hs_lt : s < (2 : ℝ) ^ (1 / p) := by
        have : ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2) < (2 : ℝ) ^ (1 / p) - ε :=
          div_lt_self (sub_pos.mpr hε2) (by linarith)
        dsimp [s]; linarith
      set r := (2 : ℝ) ^ (-1 / p) * s
      have hr0 : 0 < r := mul_pos (by positivity) (hε.1.trans_lt hs_gt)
      have hr1 : r < 1 := (mul_lt_mul_of_pos_left hs_lt (by positivity)).trans_eq
        (by rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero])
      have hrs : r * (2 : ℝ) ^ (1 / p) = s := by
        dsimp [r]
        rw [mul_right_comm, ← Real.rpow_add two_pos, neg_div, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have hrp : r ^ p = s ^ p / 2 := by
        dsimp [r]; rw [Real.mul_rpow (by positivity) (hε.1.trans_lt hs_gt).le,
          ← Real.rpow_mul zero_le_two, neg_div, neg_mul, one_div_mul_cancel hp0.ne',
          Real.rpow_neg_one, inv_mul_eq_div]
      have hβ_ge : s ≤ Metric.istratescuNoncompactness (Set.range (lpShiftedSeq p r)) :=
        hrs ▸ istratescu_range_lpShiftedSeq_ge p hp1 hr0 hr1.le
      refine (noncompactConvexityModulus_le
        (range_subset_iff.mpr fun m ↦ mem_closedBall_zero_iff.mpr
          (norm_lpShiftedSeq p hp1 hr0.le hr1.le m).le)
        (hs_gt.trans_le hβ_ge)).trans ?_
      rw [← hrp]; linarith [infDist_convexHull_range_lpShiftedSeq p hp1 hr0.le hr1.le]
  exact le_antisymm hupper hlower

private lemma antipodalSphere_exists_mem_and_smul_mem_of_isClosed_cover (k : ℕ)
    (C : Fin (k + 1) → Set (AntipodalSphere (k + 1)))
    (hC_closed : ∀ j, IsClosed (C j)) (hC_cov : ∀ v : AntipodalSphere (k + 1), ∃ j, v ∈ C j) :
    ∃ (j : Fin (k + 1)) (v : AntipodalSphere (k + 1)),
      v ∈ C j ∧ (Multiplicative.ofAdd (1 : ZMod 2)) • v ∈ C j := by
  by_contra hnot; push Not at hnot
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg_ne : g ≠ 1 := by decide
  have hgg : ∀ v : AntipodalSphere (k + 1), g • (g • v) = v := fun v ↦ by
    rw [← mul_smul, show g * g = 1 from by decide, one_smul]
  let D : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin (k + 1))) := fun j ↦ Subtype.val '' C j
  have hD_closed : ∀ j, IsClosed (D j) := fun j ↦
    ((hC_closed j).isCompact.image AntipodalSphere.continuous_val).isClosed
  let φ : AntipodalSphere (k + 1) → Fin k → ℝ := fun v j ↦
    Metric.infDist v.val (D j.castSucc) - Metric.infDist (g • v).val (D j.castSucc)
  let w : AntipodalSphere (k + 1) → EuclideanSpace ℝ (Fin k) :=
    fun v ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm (φ v)
  have hw_cont : Continuous w :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun j ↦
      ((Metric.continuous_infDist_pt _).comp AntipodalSphere.continuous_val).sub
        ((Metric.continuous_infDist_pt _).comp (AntipodalSphere.continuous_val.comp
          (AntipodalSphere.continuous_const_smul_antipodalSphere g))))
  have hw_ne : ∀ v : AntipodalSphere (k + 1), w v ≠ 0 := fun v hw0 ↦ by
    have hφ0 : ∀ j : Fin k, φ v j = 0 := fun j ↦
      congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u j) hw0
    have hnot_cast : ∀ j : Fin k, v ∉ C j.castSucc ∧ g • v ∉ C j.castSucc := fun j ↦ by
      have heq : Metric.infDist v.val (D j.castSucc) = Metric.infDist (g • v).val (D j.castSucc) :=
        sub_eq_zero.mp (hφ0 j)
      refine ⟨fun hv ↦ ?_, fun hgv ↦ ?_⟩
      · have hvD : v.val ∈ D j.castSucc := mem_image_of_mem _ hv
        have h0 : Metric.infDist (g • v).val (D j.castSucc) = 0 :=
          heq.symm.trans (((hD_closed j.castSucc).mem_iff_infDist_zero ⟨v.val, hvD⟩).mp hvD)
        obtain ⟨u, huC, hu_eq⟩ := ((hD_closed j.castSucc).mem_iff_infDist_zero ⟨v.val, hvD⟩).mpr h0
        exact hnot j.castSucc v hv (Subtype.val_injective hu_eq ▸ huC)
      · have hgvD : (g • v).val ∈ D j.castSucc := mem_image_of_mem _ hgv
        have h0 : Metric.infDist v.val (D j.castSucc) = 0 :=
          heq.trans (((hD_closed j.castSucc).mem_iff_infDist_zero ⟨(g • v).val, hgvD⟩).mp hgvD)
        obtain ⟨u, huC, hu_eq⟩ :=
          ((hD_closed j.castSucc).mem_iff_infDist_zero ⟨(g • v).val, hgvD⟩).mpr h0
        exact hnot j.castSucc v (Subtype.val_injective hu_eq ▸ huC) hgv
    obtain ⟨j₁, hj₁⟩ := hC_cov v; obtain ⟨j₂, hj₂⟩ := hC_cov (g • v)
    rcases Fin.eq_castSucc_or_eq_last j₁ with ⟨j, rfl⟩ | rfl
    · exact (hnot_cast j).1 hj₁
    · rcases Fin.eq_castSucc_or_eq_last j₂ with ⟨j, rfl⟩ | rfl
      · exact (hnot_cast j).2 hj₂
      · exact hnot (Fin.last k) v hj₁ hj₂
  let F : AntipodalSphere (k + 1) → AntipodalSphere k := fun v ↦
    ⟨‖w v‖⁻¹ • w v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne v))]⟩
  have hF_cont : Continuous F := Continuous.subtype_mk
    ((hw_cont.norm.inv₀ fun v ↦ norm_ne_zero_iff.mpr (hw_ne v)).smul hw_cont) _
  have hF_anti : ∀ (h : Multiplicative (ZMod 2)) (v : AntipodalSphere (k + 1)),
      F (h • v) = h • F v := by
    intro h v
    rcases (by revert h; decide : h = 1 ∨ h = g) with rfl | rfl
    · simp
    · have hφ_neg : φ (g • v) = -φ v := by
        ext i
        change Metric.infDist (g • v).val (D i.castSucc) -
          Metric.infDist (g • (g • v)).val (D i.castSucc) =
            -(Metric.infDist v.val (D i.castSucc) - Metric.infDist (g • v).val (D i.castSucc))
        rw [hgg v]; ring
      have hwg : w (g • v) = -w v := by dsimp [w]; rw [hφ_neg, map_neg]
      ext j
      have h1 : (F (g • v)).val j = -(‖w v‖⁻¹ * (w v) j) := by simp [F, hwg]
      have h2 : (g • F v).val j = -(‖w v‖⁻¹ * (w v) j) := by
        rw [AntipodalSphere.val_smul_apply, AntipodalSphere.zmod2Sign_of_ne_one hg_ne]; simp [F]
      exact h1.trans h2.symm
  exact no_antipodal_map_sphere_succ k F hF_cont hF_anti

private lemma lpShiftedSphere_kuratowski_ge (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let B : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
      {x | x 0 = (1 - r ^ p) ^ (1 / p) ∧ ‖lpTail p hp 1 x‖ = r}
    2 * r ≤ Metric.kuratowskiMeasure B := by
  intro B
  have hp0 : 0 < p := by linarith
  have h1r : 0 ≤ 1 - r ^ p := sub_nonneg.mpr (Real.rpow_le_one hr0.le hr1.le hp0.le)
  have hx₀_mem : lpShiftedSeq p r 0 ∈ B := by
    refine ⟨lpShiftedSeq_apply_zero p r 0, ?_⟩
    have heq : lpTail p hp 1 (lpShiftedSeq p r 0) =
        r • lp.single (ENNReal.ofReal p) 1 (1 : ℝ) := by
      ext k
      simp only [lpTail_apply, lpShiftedSeq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
      split_ifs <;> simp_all
    rw [heq, norm_smul, lp.norm_single (ofReal_pos_of_one_le hp), norm_one, mul_one,
      Real.norm_of_nonneg hr0.le]
  have hB_bdd : IsBounded B := Metric.isBounded_closedBall.subset fun x hx ↦ by
    have htr_norm : ‖GeneralSchauderBasis.proj
        (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range 1) x‖ ^ p =
        1 - r ^ p := by
      have hs := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ)
        (toReal_ofReal_of_one_le hp ▸ hp0) (fun k ↦ x k) (Finset.range 1)
      have heq : (∑ k ∈ Finset.range 1, lp.single (ENNReal.ofReal p) k (x k)) =
          GeneralSchauderBasis.proj
            (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range 1) x :=
        sum_single_eq_proj p 1 x
      rw [toReal_ofReal_of_one_le hp, heq, Finset.sum_range_one] at hs
      rw [hs, hx.1, Real.norm_of_nonneg (Real.rpow_nonneg h1r _),
        ← Real.rpow_mul h1r, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hpow : ‖x‖ ^ p = 1 := by
      rw [norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp 1 x, htr_norm, hx.2,
        sub_add_cancel]
    rw [mem_closedBall_zero_iff, ← rpow_p_inv (norm_nonneg _) hp0.ne', hpow, Real.one_rpow]
  by_contra hlt; push Not at hlt
  set η := (Metric.kuratowskiMeasure B + 2 * r) / 2
  have hη_gt : Metric.kuratowskiMeasure B < η := by dsimp [η]; linarith
  have hη_lt : η < 2 * r := by dsimp [η]; linarith
  obtain ⟨m, U, hU_cov, hU_diam⟩ :=
    Metric.exists_hasDiamCover_of_kuratowskiMeasure_lt hB_bdd hη_gt
  obtain ⟨i₀, _⟩ := mem_iUnion.mp (hU_cov hx₀_mem)
  have hm_ne : m ≠ 0 := by have := i₀.isLt; omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm_ne
  let y₀ : AntipodalSphere (k + 1) → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun v ↦ ∑ j : Fin (k + 1), v.val j • lp.single (ENNReal.ofReal p) (j.val + 1) (1 : ℝ)
  have hy₀_cont : Continuous y₀ := by
    change Continuous fun v : AntipodalSphere (k + 1) ↦
      ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))),
        v.val j • lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) (j.val + 1) (1 : ℝ)
    induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hcoord_a : Continuous (fun v : AntipodalSphere (k + 1) ↦ v.val a) := by
        have hv : Continuous (fun v : AntipodalSphere (k + 1) ↦ (v.val : Fin (k + 1) → ℝ)) :=
          (PiLp.continuous_ofLp 2 fun _ : Fin (k + 1) ↦ ℝ).comp AntipodalSphere.continuous_val
        exact (continuous_apply a).comp hv
      exact (hcoord_a.smul continuous_const).add ih
  have hy₀_apply : ∀ (v : AntipodalSphere (k + 1)) (i : ℕ),
      y₀ v i = ∑ j : Fin (k + 1), v.val j * (if i = j.val + 1 then 1 else 0) := fun v i ↦ by
    have heval : y₀ v i =
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) i) (y₀ v) := rfl
    rw [heval]; dsimp only [y₀]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, lp.evalCLM_apply, lp.coeFn_single, Pi.single_apply]
  have hy₀_apply_zero : ∀ v, y₀ v 0 = 0 := fun v ↦ by rw [hy₀_apply]; simp
  have hy₀_apply_succ : ∀ v (j : Fin (k + 1)), y₀ v (j.val + 1) = v.val j := fun v j ↦ by
    rw [hy₀_apply]
    refine (Finset.sum_eq_single j (fun m _ hm ↦ ?_)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))).trans ?_
    · have hne : j.val + 1 ≠ m.val + 1 := fun h ↦ hm (Fin.ext (Nat.succ.inj h)).symm
      rw [ite_eq_right hne, mul_zero]
    · simp
  have hy₀_ne : ∀ v, y₀ v ≠ 0 := fun v hv0 ↦ by
    have hvj : ∀ j : Fin (k + 1), (v.val j) ^ 2 = 0 := fun j ↦ by
      have h1 : y₀ v (j.val + 1) = 0 := by rw [hv0]; rfl
      rw [hy₀_apply_succ] at h1; simp [h1]
    have hsum := AntipodalSphere.sum_sq_val v
    simp [hvj] at hsum
  have hy₀_tail : ∀ v, lpTail p hp 1 (y₀ v) = y₀ v := fun v ↦ by
    ext i; rcases eq_or_ne i 0 with rfl | hi
    · rw [lpTail_apply, ite_eq_right (by omega), hy₀_apply_zero]
    · rw [lpTail_apply, ite_eq_left (Nat.one_le_iff_ne_zero.mpr hi)]
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hy₀_smul : ∀ v, y₀ (g • v) = -y₀ v := fun v ↦ by
    ext i
    rw [FunLike.coe_neg, Pi.neg_apply, hy₀_apply, hy₀_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : (g • v).val j = -(v.val j) := by
      rw [AntipodalSphere.val_smul_apply, AntipodalSphere.zmod2Sign_of_ne_one (by decide : g ≠ 1),
        neg_one_mul]
    rw [hcoord, neg_mul]
  let Φ : AntipodalSphere (k + 1) → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun v ↦ (1 - r ^ p) ^ (1 / p) • lp.single (ENNReal.ofReal p) 0 (1 : ℝ) +
      (r / ‖y₀ v‖) • y₀ v
  have hΦ_cont : Continuous Φ :=
    continuous_const.add ((continuous_const.div hy₀_cont.norm
      fun v ↦ norm_ne_zero_iff.mpr (hy₀_ne v)).smul hy₀_cont)
  have hΦ_mem : ∀ v, Φ v ∈ B := fun v ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [Φ]
      rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, lp.coeFn_single, Pi.single_apply,
        ite_eq_left rfl, hy₀_apply_zero, mul_one, mul_zero, add_zero]
    · have htail : lpTail p hp 1 (Φ v) = (r / ‖y₀ v‖) • y₀ v := by
        have h0 : lpTail p hp 1 (lp.single (ENNReal.ofReal p) 0 (1 : ℝ)) = 0 := by
          ext i; rw [lpTail_apply, FunLike.coe_zero, Pi.zero_apply]
          by_cases hi : 1 ≤ i
          · rw [ite_eq_left hi, lp.coeFn_single, Pi.single_apply, ite_eq_right (by omega)]
          · rw [ite_eq_right hi]
        dsimp only [Φ]
        rw [map_add, map_smul, map_smul, h0, smul_zero, zero_add, hy₀_tail]
      have hn0 : 0 < ‖y₀ v‖ := norm_pos_iff.mpr (hy₀_ne v)
      rw [htail, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn0.ne']
  obtain ⟨j, v, hv1, hv2⟩ := antipodalSphere_exists_mem_and_smul_mem_of_isClosed_cover k
    (fun j ↦ Φ ⁻¹' closure (U j)) (fun j ↦ isClosed_closure.preimage hΦ_cont) fun v ↦ by
      obtain ⟨j, hvj⟩ := mem_iUnion.mp (hU_cov (hΦ_mem v))
      exact ⟨j, subset_closure hvj⟩
  have hdiam_cl : Metric.diam (closure (U j)) ≤ η := by
    rw [Metric.diam_closure]
    exact (hU_diam j).2
  have hdist_eq : dist (Φ v) (Φ (g • v)) = 2 * r := by
    have hsub : Φ v - Φ (g • v) = ((2 * r) / ‖y₀ v‖) • y₀ v := by
      dsimp [Φ]; rw [hy₀_smul, norm_neg]; module
    have hn0 : 0 < ‖y₀ v‖ := norm_pos_iff.mpr (hy₀_ne v)
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn0.ne']
  linarith [Metric.dist_le_diam_of_mem (hU_diam j).1.closure hv1 hv2]

private lemma lpShiftedSphere_mem_closedBall_and_infDist (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let B : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
      {x | x 0 = (1 - r ^ p) ^ (1 / p) ∧ ‖lpTail p hp 1 x‖ = r}
    B ⊆ Metric.closedBall 0 1 ∧
      (1 - r ^ p) ^ (1 / p) ≤ Metric.infDist 0 (convexHull ℝ B) ∧
      2 * r ≤ Metric.kuratowskiMeasure B := by
  have hp0 : 0 < p := by linarith
  have h1r : 0 ≤ 1 - r ^ p := sub_nonneg.mpr (Real.rpow_le_one hr0.le hr1.le hp0.le)
  set B : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    {x | x 0 = (1 - r ^ p) ^ (1 / p) ∧ ‖lpTail p hp 1 x‖ = r}
  have hx₀_mem : lpShiftedSeq p r 0 ∈ B := by
    refine ⟨lpShiftedSeq_apply_zero p r 0, ?_⟩
    have heq : lpTail p hp 1 (lpShiftedSeq p r 0) =
        r • lp.single (ENNReal.ofReal p) 1 (1 : ℝ) := by
      ext k
      simp only [lpTail_apply, lpShiftedSeq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
      split_ifs <;> simp_all
    rw [heq, norm_smul, lp.norm_single (ofReal_pos_of_one_le hp), norm_one, mul_one,
      Real.norm_of_nonneg hr0.le]
  have hB_sub : B ⊆ Metric.closedBall 0 1 := fun x hx ↦ by
    have htr_norm : ‖GeneralSchauderBasis.proj
        (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range 1) x‖ ^ p =
        1 - r ^ p := by
      have hs := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ)
        (toReal_ofReal_of_one_le hp ▸ hp0) (fun k ↦ x k) (Finset.range 1)
      have heq : (∑ k ∈ Finset.range 1, lp.single (ENNReal.ofReal p) k (x k)) =
          GeneralSchauderBasis.proj
            (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range 1) x :=
        sum_single_eq_proj p 1 x
      rw [toReal_ofReal_of_one_le hp, heq, Finset.sum_range_one] at hs
      rw [hs, hx.1, Real.norm_of_nonneg (Real.rpow_nonneg h1r _),
        ← Real.rpow_mul h1r, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hpow : ‖x‖ ^ p = 1 := by
      rw [norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp 1 x, htr_norm, hx.2,
        sub_add_cancel]
    rw [mem_closedBall_zero_iff, ← rpow_p_inv (norm_nonneg _) hp0.ne', hpow, Real.one_rpow]
  have hB_inf : (1 - r ^ p) ^ (1 / p) ≤ Metric.infDist 0 (convexHull ℝ B) := by
    refine (Metric.le_infDist (convexHull_nonempty_iff.mpr ⟨_, hx₀_mem⟩)).mpr fun z hz ↦ ?_
    have hconv : Convex ℝ {w : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) |
        w 0 = (1 - r ^ p) ^ (1 / p)} :=
      (convex_singleton ((1 - r ^ p) ^ (1 / p))).linear_preimage
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) 0).toLinearMap
    have hz0 : z 0 = (1 - r ^ p) ^ (1 / p) :=
      convexHull_min (fun (w : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hw : w ∈ B) ↦ hw.1)
        hconv hz
    rw [dist_zero_left]
    calc (1 - r ^ p) ^ (1 / p)
        = ‖z 0‖ := by rw [hz0, Real.norm_of_nonneg (Real.rpow_nonneg h1r _)]
      _ ≤ ‖z‖ := lp.norm_apply_le_norm (ofReal_ne_zero_of_one_le hp) z 0
  exact ⟨hB_sub, hB_inf, lpShiftedSphere_kuratowski_ge p hp hr0 hr1⟩

private lemma lp_strongDual_coord_rpow_sum_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) (hg : ‖g‖ = 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, |g (lp.single (ENNReal.ofReal p) k (1 : ℝ))| ^ (p / (p - 1)) ≤ 1 := by
  have hp1 : 1 ≤ p := hp.le; have hp0 : 0 < p := by linarith
  let q := p / (p - 1)
  have hq_pos : 0 < q := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hmul_q : (q - 1) * p = q := by dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
  let c : ℕ → ℝ := fun k ↦ g (lp.single (ENNReal.ofReal p) k (1 : ℝ))
  let coeff : ℕ → ℝ := fun k ↦ if 0 ≤ c k then |c k| ^ (q - 1) else -|c k| ^ (q - 1)
  let v : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    ∑ k ∈ Finset.range M, coeff k • lp.single (ENNReal.ofReal p) k (1 : ℝ)
  have hcoeff_abs : ∀ k, |coeff k| = |c k| ^ (q - 1) := fun k ↦ by
    dsimp [coeff]; split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hcoeff_mul : ∀ k, coeff k * c k = |c k| ^ q := fun k ↦ by
    rcases eq_or_ne (c k) 0 with h0 | hne
    · simp [coeff, h0, Real.zero_rpow hq_pos.ne']
    · have hq1 : (q - 1) + 1 = q := sub_add_cancel q 1
      dsimp [coeff]
      split_ifs with hck
      · conv_lhs => rhs; rw [← abs_of_nonneg hck]
        rw [← Real.rpow_add_one (abs_ne_zero.mpr hne), hq1]
      · have hneg : -c k = |c k| := (abs_of_neg (not_le.mp hck)).symm
        rw [neg_mul, ← mul_neg, hneg, ← Real.rpow_add_one (abs_ne_zero.mpr hne), hq1]
  have hv_disj : (Finset.range M : Set ℕ).PairwiseDisjoint
      fun k ↦ Function.support
        (coeff k • lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) k (1 : ℝ)) :=
    fun i _ j _ hij ↦ by
      refine Set.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
      simp only [Function.mem_support, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single, Pi.single_apply, ne_eq] at hm1 hm2
      split_ifs at hm1 hm2 <;> simp_all
  have hv_pow : ‖v‖ ^ p = ∑ k ∈ Finset.range M, |c k| ^ q := by
    rw [norm_sum_rpow_of_pairwise_disjoint p hp1 (Finset.range M) _ hv_disj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_smul, lp.norm_single (ofReal_pos_of_one_le hp1), norm_one, mul_one,
      Real.norm_eq_abs, hcoeff_abs, ← Real.rpow_mul (abs_nonneg _), hmul_q]
  have hgv : g v = ∑ k ∈ Finset.range M, |c k| ^ q := by
    simp only [v, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ hcoeff_mul k
  have h1 : ∑ k ∈ Finset.range M, |c k| ^ q ≤ ‖v‖ := by
    calc ∑ k ∈ Finset.range M, |c k| ^ q
        = g v := hgv.symm
      _ ≤ ‖g v‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖v‖ := g.le_opNorm v
      _ = ‖v‖ := by rw [hg, one_mul]
  have h2 : ‖v‖ = (∑ k ∈ Finset.range M, |c k| ^ q) ^ (1 / p) := by
    rw [← hv_pow, rpow_p_inv (norm_nonneg _) hp0.ne']
  exact real_le_one_of_le_rpow_inv hp (h1.trans_eq h2)

private lemma lp_kuratowski_le_of_infDist_pos (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hA_sub : A ⊆ Metric.closedBall 0 1)
    (hA_ne : A.Nonempty) (hd_pos : 0 < Metric.infDist 0 (convexHull ℝ A)) :
    Metric.kuratowskiMeasure A ≤
      2 * (1 - Metric.infDist 0 (convexHull ℝ A) ^ p) ^ (1 / p) := by
  have hp1 : 1 ≤ p := hp.le; have hp0 : 0 < p := by linarith
  have hA_bdd : IsBounded A := Metric.isBounded_closedBall.subset hA_sub
  set d : ℝ := Metric.infDist 0 (convexHull ℝ A)
  have hd1 : d ≤ 1 := by
    have hmem_dist : dist (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) hA_ne.some ≤ 1 := by
      rw [dist_zero_left]; exact mem_closedBall_zero_iff.mp (hA_sub hA_ne.some_mem)
    exact (Metric.infDist_le_dist_of_mem (subset_convexHull ℝ A hA_ne.some_mem)).trans hmem_dist
  have hα_bound : ∀ δ ∈ Set.Ioo (0 : ℝ) (d / 2),
      Metric.kuratowskiMeasure A ≤ 2 * (1 - (d - 2 * δ) ^ p) ^ (1 / p) := by
    intro δ hδ
    set r := d - δ
    have hr_pos : 0 < r := by dsimp [r]; linarith [hδ.2]
    have hdisj : Disjoint (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) r)
        (convexHull ℝ A) := by
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hle : d ≤ dist (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) x :=
        Metric.infDist_le_dist_of_mem (x := (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) hx2
      rw [mem_ball_zero_iff, ← dist_zero_left] at hx1
      have hlt_r : dist (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) x < d - δ := hx1
      linarith [hδ.1]
    obtain ⟨f, u, hfu1, hfu2⟩ := geometric_hahn_banach_open
      (convex_ball (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) r)
      Metric.isOpen_ball (convex_convexHull ℝ A) hdisj
    have hu_pos : 0 < u := by
      have h0 := hfu1 0 (mem_ball_zero_iff.mpr (by simpa using hr_pos))
      simpa using h0
    have hf_norm_le : ‖f‖ ≤ u / r := by
      refine ContinuousLinearMap.opNorm_le_bound f (by positivity) fun z ↦ ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hθ_lim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * ‖f z‖) atTop
            (𝓝 ((1 - 0) * ‖f z‖)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const _
        have hle : (1 - 0) * ‖f z‖ ≤ (u / r) * ‖z‖ := by
          refine le_of_tendsto hθ_lim (Eventually.of_forall fun n : ℕ ↦ ?_)
          set θ : ℝ := 1 - 1 / ((n : ℝ) + 2)
          have hθ0 : 0 < θ := by
            have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            dsimp [θ]; linarith
          have hθ1 : θ < 1 := by
            have : 0 < 1 / ((n : ℝ) + 2) := by positivity
            dsimp [θ]; linarith
          have hmem : ∀ s : ℝ, |s| = 1 → ((s * θ * r) / ‖z‖) • z ∈ Metric.ball (0 : _) r := by
            intro s hs
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, hs,
              one_mul, abs_of_pos hθ0, abs_of_pos hr_pos, abs_norm, div_mul_cancel₀ _ hz_pos.ne']
            exact mul_lt_of_lt_one_left hr_pos hθ1
          have hpos_f : θ * f z < (u / r) * ‖z‖ := by
            have hlt := hfu1 (((1 * θ * r) / ‖z‖) • z) (hmem 1 abs_one)
            rw [one_mul, map_smul, smul_eq_mul] at hlt
            calc θ * f z = (‖z‖ / r) * (((θ * r) / ‖z‖) * f z) := by
                  field_simp [hz_pos.ne', hr_pos.ne']
              _ < (‖z‖ / r) * u := mul_lt_mul_of_pos_left hlt (by positivity)
              _ = (u / r) * ‖z‖ := by ring
          have hneg_f : -(θ * f z) < (u / r) * ‖z‖ := by
            have hlt := hfu1 ((((-1 : ℝ) * θ * r) / ‖z‖) • z) (hmem (-1) (by norm_num))
            rw [map_smul, smul_eq_mul] at hlt
            calc -(θ * f z) = (‖z‖ / r) * ((((-1 : ℝ) * θ * r) / ‖z‖) * f z) := by
                  field_simp [hz_pos.ne', hr_pos.ne']
              _ < (‖z‖ / r) * u := mul_lt_mul_of_pos_left hlt (by positivity)
              _ = (u / r) * ‖z‖ := by ring
          have habs : |θ * f z| ≤ (u / r) * ‖z‖ := (abs_lt.mpr ⟨by linarith, hpos_f⟩).le
          rwa [Real.norm_eq_abs, ← abs_of_pos hθ0, ← abs_mul]
        simpa using hle
    have hf_pos : 0 < ‖f‖ := by
      have hb₀ := hfu2 hA_ne.some (subset_convexHull ℝ A hA_ne.some_mem)
      have hle : u ≤ ‖f‖ * ‖hA_ne.some‖ := hb₀.trans ((le_abs_self _).trans (f.le_opNorm _))
      by_contra hnot
      have hf0 : ‖f‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg f)
      rw [hf0, zero_mul] at hle; linarith
    let g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) := (‖f‖⁻¹) • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
    have hg_ge : ∀ x ∈ A, r ≤ g x := fun x hx ↦ by
      have hfx := hfu2 x (subset_convexHull ℝ A hx)
      have hru : r * ‖f‖ ≤ u := by rw [mul_comm]; exact (le_div_iff₀ hr_pos).mp hf_norm_le
      calc r = ‖f‖⁻¹ * (r * ‖f‖) := by field_simp [hf_pos.ne']
        _ ≤ ‖f‖⁻¹ * u := mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hf_pos.le)
        _ ≤ ‖f‖⁻¹ * f x := mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr hf_pos.le)
        _ = g x := rfl
    let q := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hq_pos : 0 < q := hpq.symm.pos
    let c : ℕ → ℝ := fun k ↦ g (lp.single (ENNReal.ofReal p) k (1 : ℝ))
    have hsum_range : ∀ M : ℕ, ∑ k ∈ Finset.range M, |c k| ^ q ≤ 1 :=
      lp_strongDual_coord_rpow_sum_le p hp g hg_norm
    have hc_sum : Summable (fun k ↦ |c k| ^ q) :=
      summable_of_sum_range_le (fun k ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_range
    have hδq : 0 < δ ^ q := Real.rpow_pos_of_pos hδ.1 q
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
      hc_sum.hasSum.tendsto_sum_nat (δ ^ q / 2) (half_pos hδq))
    have hico_lt : ∀ M ≥ N, ∑ k ∈ Finset.Ico N M, |c k| ^ q < δ ^ q := fun M hNM ↦ by
      have h1 := hN N le_rfl; have h2 := hN M hNM; rw [Real.dist_eq, abs_lt] at h1 h2
      have hsum_split : ∑ k ∈ Finset.range M, |c k| ^ q =
          (∑ k ∈ Finset.range N, |c k| ^ q) + ∑ k ∈ Finset.Ico N M, |c k| ^ q :=
        (Finset.sum_range_add_sum_Ico _ hNM).symm
      linarith
    let P : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
      fun n ↦ GeneralSchauderBasis.proj
        (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))) (Finset.range n)
    have htrunc_ge : ∀ x ∈ A, d - 2 * δ ≤ ‖P N x‖ := fun x hx ↦ by
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hA_sub hx)
      have hM_le : ∀ M ≥ N, g (P M x) ≤ ‖P N x‖ + δ := fun M hNM ↦ by
        have hsum_g : g (P M x) = ∑ k ∈ Finset.range M, c k * x k := by
          dsimp only [P]
          rw [GeneralSchauderBasis.proj_apply]
          simp only [map_sum, map_smul, smul_eq_mul, lp.unconditionalBasis_coord,
            lp.unconditionalBasis_apply, lp.evalCLM_apply, c, mul_comm]
        have hsplit : ∑ k ∈ Finset.range M, |c k| * |x k| =
            (∑ k ∈ Finset.range N, |c k| * |x k|) + ∑ k ∈ Finset.Ico N M, |c k| * |x k| :=
          (Finset.sum_range_add_sum_Ico _ hNM).symm
        have hhol1 := Real.inner_le_Lp_mul_Lq (Finset.range N)
          (fun k ↦ |c k|) (fun k ↦ |x k|) hpq.symm
        have hhol2 := Real.inner_le_Lp_mul_Lq (Finset.Ico N M)
          (fun k ↦ |c k|) (fun k ↦ |x k|) hpq.symm
        simp only [abs_abs] at hhol1 hhol2
        have hcN : (∑ k ∈ Finset.range N, |c k| ^ q) ^ (1 / q) ≤ 1 := by
          simpa using Real.rpow_le_one
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (hsum_range N) (by positivity)
        have hcIco : (∑ k ∈ Finset.Ico N M, |c k| ^ q) ^ (1 / q) ≤ δ :=
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (hico_lt M hNM).le (by positivity)).trans_eq (rpow_p_inv hδ.1.le hq_pos.ne')
        have hxN : (∑ k ∈ Finset.range N, |x k| ^ p) ^ (1 / p) = ‖P N x‖ := by
          have hs := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ)
            (toReal_ofReal_of_one_le hp1 ▸ hp0) (fun k ↦ x k) (Finset.range N)
          have heq : (∑ k ∈ Finset.range N, lp.single (ENNReal.ofReal p) k (x k)) = P N x :=
            sum_single_eq_proj p N x
          rw [toReal_ofReal_of_one_le hp1, heq] at hs
          simp_rw [← Real.norm_eq_abs, ← hs, rpow_p_inv (norm_nonneg _) hp0.ne']
        have hxIco : (∑ k ∈ Finset.Ico N M, |x k| ^ p) ^ (1 / p) ≤ 1 := by
          have htr_pos : 0 < (ENNReal.ofReal p).toReal := by
            rw [toReal_ofReal_of_one_le hp1]; exact hp0
          have hs := lp.sum_rpow_le_norm_rpow htr_pos x (Finset.Ico N M)
          rw [toReal_ofReal_of_one_le hp1] at hs
          have hp_le1 : ∑ k ∈ Finset.Ico N M, |x k| ^ p ≤ 1 := by
            simpa [Real.norm_eq_abs] using hs.trans
              (Real.rpow_le_one (norm_nonneg _) hx1 hp0.le)
          simpa using Real.rpow_le_one
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp_le1 (by positivity)
        calc g (P M x)
            = ∑ k ∈ Finset.range M, c k * x k := hsum_g
          _ ≤ ∑ k ∈ Finset.range M, |c k * x k| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ = (∑ k ∈ Finset.range N, |c k| * |x k|) +
                ∑ k ∈ Finset.Ico N M, |c k| * |x k| := by simp_rw [abs_mul]; exact hsplit
          _ ≤ (∑ k ∈ Finset.range N, |c k| ^ q) ^ (1 / q) *
                (∑ k ∈ Finset.range N, |x k| ^ p) ^ (1 / p) +
                (∑ k ∈ Finset.Ico N M, |c k| ^ q) ^ (1 / q) *
                (∑ k ∈ Finset.Ico N M, |x k| ^ p) ^ (1 / p) := add_le_add hhol1 hhol2
          _ ≤ 1 * ‖P N x‖ + δ * 1 := by
              rw [hxN]
              have hterm1 : (∑ k ∈ Finset.range N, |c k| ^ q) ^ (1 / q) * ‖P N x‖ ≤
                  1 * ‖P N x‖ :=
                mul_le_mul_of_nonneg_right hcN (norm_nonneg _)
              have hterm2 : (∑ k ∈ Finset.Ico N M, |c k| ^ q) ^ (1 / q) *
                  (∑ k ∈ Finset.Ico N M, |x k| ^ p) ^ (1 / p) ≤ δ * 1 :=
                mul_le_mul hcIco hxIco
                  (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
                    Real.rpow_nonneg (abs_nonneg _) _) _)
                  hδ.1.le
              exact add_le_add hterm1 hterm2
          _ = ‖P N x‖ + δ := by ring
      have hP_lim : Tendsto (fun M ↦ P M x) atTop (𝓝 x) := by
        simpa only [P, UnconditionalSchauderBasis.toSchauderBasis_proj] using
          (lp.unconditionalBasis (ENNReal.ofReal_ne_top (r := p))).toSchauderBasis.tendsto_proj x
      have hgx_le : g x ≤ ‖P N x‖ + δ :=
        le_of_tendsto (g.continuous.continuousAt.tendsto.comp hP_lim)
          (eventually_atTop.mpr ⟨N, hM_le⟩)
      have hgx_ge := hg_ge x hx; dsimp [r] at hgx_ge; linarith
    set R_tail := (1 - (d - 2 * δ) ^ p) ^ (1 / p)
    have hR_tail0 : 0 ≤ R_tail := Real.rpow_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one (by linarith [hδ.2]) (by linarith [hδ.1]) hp0.le)) _
    have htail_bound : ∀ x ∈ A, ‖lpTail p hp1 N x‖ ≤ R_tail := fun x hx ↦ by
      have h1 : (d - 2 * δ) ^ p ≤ ‖P N x‖ ^ p :=
        Real.rpow_le_rpow (by linarith [hδ.2]) (htrunc_ge x hx) hp0.le
      have h2 : ‖x‖ ^ p ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (mem_closedBall_zero_iff.mp (hA_sub hx)) hp0.le
      have h3 : ‖lpTail p hp1 N x‖ ^ p ≤ 1 - (d - 2 * δ) ^ p := by
        have hsplit : ‖x‖ ^ p = ‖P N x‖ ^ p + ‖lpTail p hp1 N x‖ ^ p :=
          norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp1 N x
        linarith
      rw [← rpow_p_inv (norm_nonneg _) hp0.ne']
      exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h3 (by positivity)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.totallyBounded_iff_hasFiniteEpsNet.mp
      (totallyBounded_image_proj p N hA_bdd) (η / 2) (half_pos hη)
    let e := hS_fin.toFinset.equivFin
    refine Metric.kuratowskiMeasure_le_of_hasDiamCover (n := hS_fin.toFinset.card)
      (by positivity) (Metric.hasDiamCover_iff.mpr
        ⟨fun i ↦ {x ∈ A | dist (P N x) (e.symm i).val < η / 2}, ?_, ?_⟩)
    · intro x hx; obtain ⟨s, hsS, hxs⟩ := hS_net (P N x) (mem_image_of_mem _ hx)
      exact mem_iUnion.mpr ⟨e ⟨s, hS_fin.mem_toFinset.mpr hsS⟩, by simpa using ⟨hx, hxs⟩⟩
    · intro i
      set s := (e.symm i).val
      refine ⟨hA_bdd.subset fun _ hx ↦ hx.1,
        Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_⟩
      have hx_eq : P N x + lpTail p hp1 N x = x := by
        rw [lpTail_def, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
      have hy_eq : P N y + lpTail p hp1 N y = y := by
        rw [lpTail_def, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
      have hsub : x - y = (P N x - s) - (P N y - s) +
          (lpTail p hp1 N x - lpTail p hp1 N y) := by
        conv_lhs => rw [← hx_eq, ← hy_eq]
        abel
      have h1 : ‖P N x - s‖ < η / 2 := by rw [← dist_eq_norm]; exact hx.2
      have h2 : ‖P N y - s‖ < η / 2 := by rw [← dist_eq_norm]; exact hy.2
      have h3 : ‖lpTail p hp1 N x‖ ≤ R_tail := htail_bound x hx.1
      have h4 : ‖lpTail p hp1 N y‖ ≤ R_tail := htail_bound y hy.1
      rw [dist_eq_norm, hsub]
      calc ‖(P N x - s) - (P N y - s) + (lpTail p hp1 N x - lpTail p hp1 N y)‖
          ≤ ‖P N x - s‖ + ‖P N y - s‖ +
              (‖lpTail p hp1 N x‖ + ‖lpTail p hp1 N y‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
        _ ≤ η / 2 + η / 2 + (R_tail + R_tail) := by gcongr
        _ = 2 * R_tail + η := by ring
  refine ge_of_tendsto (tendsto_two_mul_one_sub_rpow d hp0.le)
    (Eventually.of_forall fun n : ℕ ↦ hα_bound _ ⟨?_, ?_⟩)
  · exact div_pos (half_pos hd_pos) (by positivity)
  · exact div_lt_self (half_pos hd_pos) (by linarith)

/-- **Goebel–Sękowski Kuratowski modulus** on `ℓ_p(ℕ, ℝ)` (`1 < p`). -/
theorem lp_noncompactConvexityModulus_kuratowski (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε = 1 - (1 - (ε / 2) ^ p) ^ (1 / p) := by
  have hp1 : 1 ≤ p := hp.le; have hp0 : 0 < p := by linarith
  rcases hε.2.eq_or_lt with rfl | hε2
  · rw [div_self two_ne_zero, Real.one_rpow, sub_self, one_div,
      Real.zero_rpow (inv_ne_zero hp0.ne'), sub_zero]
    refine le_antisymm (noncompactConvexityModulus_le_one _ _ _)
      (le_noncompactConvexityModulus_iff.mpr ⟨le_rfl, fun A hA_sub hA_α ↦ ?_⟩)
    have hle := (Metric.kuratowskiMeasure_mono hA_sub Metric.isBounded_closedBall).trans
      (Metric.kuratowskiMeasure_closedBall_le (x := 0) zero_le_one)
    linarith
  · have hlower : 1 - (1 - (ε / 2) ^ p) ^ (1 / p) ≤ noncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.kuratowskiMeasure ε := by
      have hεp_le : (ε / 2) ^ p ≤ 1 := Real.rpow_le_one (by linarith [hε.1]) (by linarith) hp0.le
      refine le_noncompactConvexityModulus_iff.mpr
        ⟨sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr hεp_le) (1 / p)),
          fun A hA_sub hA_α ↦ ?_⟩
      have hA_ne : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.kuratowskiMeasure_empty] at hA_α
        linarith [hε.1]
      set d : ℝ := Metric.infDist 0 (convexHull ℝ A)
      rcases (Metric.infDist_nonneg (x := (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)))
          (s := convexHull ℝ A)).eq_or_lt with hd0 | hd_pos
      · have hd0' : d = 0 := hd0.symm
        rw [hd0', sub_zero]
        exact sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr hεp_le) _)
      · have hd_pos' : 0 < d := hd_pos
        have hd_nonneg : 0 ≤ d := hd_pos'.le
        have hα_le := lp_kuratowski_le_of_infDist_pos p hp hA_sub hA_ne hd_pos
        have hε2_le : ε / 2 ≤ (1 - d ^ p) ^ (1 / p) := by dsimp [d]; linarith
        have hd1 : d ≤ 1 := by
          have hmem_dist : dist (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) hA_ne.some ≤ 1 := by
            rw [dist_zero_left]; exact mem_closedBall_zero_iff.mp (hA_sub hA_ne.some_mem)
          exact (Metric.infDist_le_dist_of_mem
            (subset_convexHull ℝ A hA_ne.some_mem)).trans hmem_dist
        have hpow_le : (ε / 2) ^ p ≤ 1 - d ^ p := by
          have h1d_nonneg : 0 ≤ 1 - d ^ p :=
            sub_nonneg.mpr (Real.rpow_le_one hd_nonneg hd1 hp0.le)
          calc (ε / 2) ^ p ≤ ((1 - d ^ p) ^ (1 / p)) ^ p :=
                Real.rpow_le_rpow (by linarith [hε.1]) hε2_le hp0.le
            _ = 1 - d ^ p := by
                rw [← Real.rpow_mul h1d_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
        have hd_le : d ≤ (1 - (ε / 2) ^ p) ^ (1 / p) := by
          rw [← rpow_p_inv hd_nonneg hp0.ne']
          exact Real.rpow_le_rpow (Real.rpow_nonneg hd_nonneg _) (by linarith) (by positivity)
        have hd_le' : Metric.infDist 0 (convexHull ℝ A) ≤ (1 - (ε / 2) ^ p) ^ (1 / p) := hd_le
        linarith
    have hupper : noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.kuratowskiMeasure ε ≤ 1 - (1 - (ε / 2) ^ p) ^ (1 / p) := by
      refine ge_of_tendsto (tendsto_one_sub_half_rpow_add ε (2 - ε) hp0.le)
        (Eventually.of_forall fun n : ℕ ↦ ?_)
      set s := ε + (2 - ε) / ((n : ℝ) + 2)
      have hs_gt : ε < s := by
        have : 0 < (2 - ε) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hε2) (by positivity)
        dsimp [s]; linarith
      have hs_lt : s < 2 := by
        have : (2 - ε) / ((n : ℝ) + 2) < 2 - ε := div_lt_self (sub_pos.mpr hε2) (by linarith)
        dsimp [s]; linarith
      obtain ⟨hB_sub, hB_inf, hB_α⟩ := lpShiftedSphere_mem_closedBall_and_infDist p hp1
        (by linarith [hε.1] : 0 < s / 2) (by linarith : s / 2 < 1)
      have hB_α' : ε < Metric.kuratowskiMeasure
          {x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) |
            x 0 = (1 - (s / 2) ^ p) ^ (1 / p) ∧ ‖lpTail p hp1 1 x‖ = s / 2} := by linarith
      exact (noncompactConvexityModulus_le hB_sub hB_α').trans (by linarith)
    exact le_antisymm hupper hlower

/-- On `ℓ_p(ℕ, ℝ)` for every `1 ≤ p`, `Metric.kuratowskiMeasure (closedBall 0 1) = 2`. -/
theorem lp_kuratowskiMeasure_closedBall_eq_two (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Metric.kuratowskiMeasure
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) 1) = 2 := by
  have hup : Metric.kuratowskiMeasure
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) 1) ≤ 2 := by
    simpa using
      Metric.kuratowskiMeasure_closedBall_le
        (x := (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) zero_le_one
  have hseq : Tendsto (fun n : ℕ ↦ 2 * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (2 * (1 - 0))) :=
    Tendsto.const_mul 2 (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have hlo : 2 * (1 - (0 : ℝ)) ≤ Metric.kuratowskiMeasure
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) 1) := by
    refine le_of_tendsto hseq (Eventually.of_forall fun n : ℕ ↦ ?_)
    set r := (1 : ℝ) - 1 / ((n : ℝ) + 2)
    have hr0 : 0 < r := by
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      dsimp [r]; linarith
    have hr1 : r < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [r]; linarith
    obtain ⟨hB_sub, -, hB_α⟩ := lpShiftedSphere_mem_closedBall_and_infDist p hp hr0 hr1
    exact hB_α.trans (Metric.kuratowskiMeasure_mono hB_sub Metric.isBounded_closedBall)
  linarith

private noncomputable def lpOneStdBasis : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 :=
  fun n ↦ lp.single 1 n (1 : ℝ)

private lemma lpOneStdBasis_mem_closedBall_and_infDist :
    Set.range lpOneStdBasis ⊆ Metric.closedBall 0 1 ∧
      1 ≤ Metric.infDist 0 (convexHull ℝ (Set.range lpOneStdBasis)) ∧
      Metric.istratescuNoncompactness (Set.range lpOneStdBasis) = 2 ∧
      Metric.hausdorffNoncompactness (Set.range lpOneStdBasis) = 1 := by
  set E₁ := Set.range lpOneStdBasis
  have hnorm : ∀ n, ‖lpOneStdBasis n‖ = 1 := fun n ↦ by
    simp [lpOneStdBasis, lp.norm_single]
  have hsub_ball : E₁ ⊆ Metric.closedBall 0 1 :=
    range_subset_iff.mpr fun n ↦ mem_closedBall_zero_iff.mpr (hnorm n).le
  have hbdd : IsBounded E₁ := Metric.isBounded_closedBall.subset hsub_ball
  have hdist : ∀ {m n : ℕ}, m ≠ n → dist (lpOneStdBasis m) (lpOneStdBasis n) = 2 :=
      fun {m n} hmn ↦ by
    rw [dist_eq_norm]
    have hsum : HasSum (fun k : ℕ ↦ ‖(lpOneStdBasis m - lpOneStdBasis n) k‖) 2 := by
      have hfin : HasSum (fun k : ℕ ↦ ‖(lpOneStdBasis m - lpOneStdBasis n) k‖)
          (∑ k ∈ ({m, n} : Finset ℕ), ‖(lpOneStdBasis m - lpOneStdBasis n) k‖) := by
        refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [lpOneStdBasis, hk.1, hk.2]
      rw [Finset.sum_pair hmn] at hfin
      have hm : ‖(lpOneStdBasis m - lpOneStdBasis n) m‖ = 1 := by
        simp [lpOneStdBasis, hmn]
      have hn : ‖(lpOneStdBasis m - lpOneStdBasis n) n‖ = 1 := by
        simp [lpOneStdBasis, hmn.symm]
      rwa [hm, hn, one_add_one_eq_two] at hfin
    have hls := lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
      (lpOneStdBasis m - lpOneStdBasis n)
    have htr : (1 : ℝ≥0∞).toReal = 1 := by norm_num
    rw [htr] at hls
    have hls' : HasSum (fun k : ℕ ↦ ‖(lpOneStdBasis m - lpOneStdBasis n) k‖)
        ‖lpOneStdBasis m - lpOneStdBasis n‖ := by simpa using hls
    exact hls'.unique hsum
  have hinj : Function.Injective lpOneStdBasis := fun m n heq ↦ by
    by_contra hmn; have h := hdist hmn; rw [heq, dist_self] at h; norm_num at h
  have hβ_ge : 2 ≤ Metric.istratescuNoncompactness E₁ :=
    Metric.le_istratescuNoncompactness_of_isInfinitelySeparated hbdd
      ⟨lpOneStdBasis, hinj, fun n ↦ mem_range_self n, fun _ _ hmn ↦ (hdist hmn).ge⟩
  have hα_le : Metric.kuratowskiMeasure E₁ ≤ 2 :=
    (Metric.kuratowskiMeasure_mono hsub_ball Metric.isBounded_closedBall).trans <| by
      simpa using
        Metric.kuratowskiMeasure_closedBall_le (x := (0 : lp (fun _ : ℕ ↦ ℝ) 1)) zero_le_one
  have hβ_eq : Metric.istratescuNoncompactness E₁ = 2 :=
    le_antisymm ((Metric.istratescuNoncompactness_le_kuratowskiMeasure hbdd).trans hα_le) hβ_ge
  have hχ_eq : Metric.hausdorffNoncompactness E₁ = 1 := by
    have hχ_le : Metric.hausdorffNoncompactness E₁ ≤ 1 :=
      (Metric.hausdorffNoncompactness_mono hsub_ball Metric.isBounded_closedBall).trans
        (Metric.hausdorffNoncompactness_closedBall_le 0 zero_le_one)
    have h2χ : 2 ≤ 2 * Metric.hausdorffNoncompactness E₁ := by
      calc (2 : ℝ) = Metric.istratescuNoncompactness E₁ := hβ_eq.symm
        _ ≤ Metric.kuratowskiMeasure E₁ := Metric.istratescuNoncompactness_le_kuratowskiMeasure hbdd
        _ ≤ 2 * Metric.hausdorffNoncompactness E₁ :=
          Metric.kuratowskiMeasure_le_two_mul_hausdorff hbdd
    linarith
  let S₁ : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
    {w | ∃ s : Finset ℕ, (∀ k ∉ s, w k = 0) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ s, w k = 1}
  have hconv : Convex ℝ S₁ := by
    rintro w₁ ⟨s₁, hs₁0, hs₁nn, hs₁sum⟩ w₂ ⟨s₂, hs₂0, hs₂nn, hs₂sum⟩ a b ha hb hab
    refine ⟨s₁ ∪ s₂, fun k hk ↦ ?_, fun k ↦ ?_, ?_⟩
    · simp only [Finset.mem_union, not_or] at hk
      rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs₁0 k hk.1, hs₂0 k hk.2, mul_zero, mul_zero,
        add_zero]
    · exact add_nonneg (mul_nonneg ha (hs₁nn k)) (mul_nonneg hb (hs₂nn k))
    · have h1 : ∑ k ∈ s₁ ∪ s₂, w₁ k = ∑ k ∈ s₁, w₁ k :=
        (Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ hs₁0 k hk).symm
      have h2 : ∑ k ∈ s₁ ∪ s₂, w₂ k = ∑ k ∈ s₂, w₂ k :=
        (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ hs₂0 k hk).symm
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, hs₁sum, hs₂sum, mul_one, hab]
  have hsub_S₁ : E₁ ⊆ S₁ := by
    rintro _ ⟨n, rfl⟩
    refine ⟨{n}, fun k hk ↦ ?_, fun k ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hk; simp [lpOneStdBasis, hk]
    · simp only [lpOneStdBasis, lp.coeFn_single, Pi.single_apply]
      split_ifs <;> norm_num
    · simp [lpOneStdBasis]
  have hinf : 1 ≤ Metric.infDist 0 (convexHull ℝ E₁) := by
    refine (Metric.le_infDist (convexHull_nonempty_iff.mpr ⟨_, mem_range_self 0⟩)).mpr fun z hz ↦ ?_
    obtain ⟨s, _, hznn, hzsum⟩ := convexHull_min hsub_S₁ hconv hz
    have hs := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) z s
    have htr : (1 : ℝ≥0∞).toReal = 1 := by norm_num
    rw [htr] at hs
    have hsum_eq : ∑ k ∈ s, ‖z k‖ ^ (1 : ℝ) = 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hznn _)] using hzsum
    have hz_norm : 1 ≤ ‖z‖ := by
      calc (1 : ℝ) = ∑ k ∈ s, ‖z k‖ ^ (1 : ℝ) := hsum_eq.symm
        _ ≤ ‖z‖ ^ (1 : ℝ) := hs
        _ = ‖z‖ := Real.rpow_one ‖z‖
    rw [dist_zero_left]; exact hz_norm
  exact ⟨hsub_ball, hinf, hβ_eq, hχ_eq⟩

/-- Boundary behavior at `p = 1`: `Δ_{ℓ_1, χ}(ε) = 0` for all `ε ∈ [0, 1)`. -/
theorem lp_one_noncompactConvexityModulus_hausdorff {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1) Metric.hausdorffNoncompactness ε = 0 := by
  refine le_antisymm ?_ (noncompactConvexityModulus_nonneg _ _ _)
  obtain ⟨hsub, hinf, -, hχ⟩ := lpOneStdBasis_mem_closedBall_and_infDist
  linarith [noncompactConvexityModulus_le hsub (hχ.symm ▸ hε.2)]

/-- Boundary behavior at `p = 1`: `Δ_{ℓ_1, β}(ε) = 0` for all `ε ∈ [0, 2)`. -/
theorem lp_one_noncompactConvexityModulus_istratescu {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 2) :
    noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1) Metric.istratescuNoncompactness ε = 0 := by
  refine le_antisymm ?_ (noncompactConvexityModulus_nonneg _ _ _)
  obtain ⟨hsub, hinf, hβ, -⟩ := lpOneStdBasis_mem_closedBall_and_infDist
  linarith [noncompactConvexityModulus_le hsub (hβ.symm ▸ hε.2)]

/-- Boundary behavior at `p = 1`: `Δ_{ℓ_1, α}(ε) = 0` for all `ε ∈ [0, 2)`. -/
theorem lp_one_noncompactConvexityModulus_kuratowski {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 2) :
    noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1) Metric.kuratowskiMeasure ε = 0 := by
  refine le_antisymm ?_ (noncompactConvexityModulus_nonneg _ _ _)
  obtain ⟨hsub, hinf, hβ, -⟩ := lpOneStdBasis_mem_closedBall_and_infDist
  have hα : ε < Metric.kuratowskiMeasure (Set.range lpOneStdBasis) :=
    (hβ.symm ▸ hε.2).trans_le
      (Metric.istratescuNoncompactness_le_kuratowskiMeasure
        (Metric.isBounded_closedBall.subset hsub))
  linarith [noncompactConvexityModulus_le hsub hα]

end ModuliAndWitnesses

end NormedSpace
