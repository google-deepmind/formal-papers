module

public import PaperLib.Analysis.Noncompactness.ConvexityModulus
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.Basis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Coordinate Geometry and Kuratowski-Minimal Sets in $\ell_p(\mathbb{N}, \mathbb{R})$

Coordinate geometry of $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$), coordinatewise
compactness and the Brezis–Lieb limit identity, the Hausdorff tail-supremum formula, and Ayerbe
Toledano–Domínguez Benavides–López Acedo's proportional identity
$\alpha(A) = 2^{1/p}\chi(A)$ on bounded $\alpha$-minimal subsets.

## Main declarations

* `NormedSpace.lpTail`, `NormedSpace.lpTailSup`,
  `NormedSpace.norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow`,
  `NormedSpace.norm_add_rpow_of_disjoint_support`, `NormedSpace.norm_sub_rpow_of_disjoint_support`,
  `NormedSpace.norm_sum_rpow_of_pairwise_disjoint`,
  `NormedSpace.lp_tendsto_lpTailSup_hausdorffNoncompactness`,
  `NormedSpace.lp_hausdorffNoncompactness_eq_sInf_lpTailSup`:
  tail projections $R_N = I - P_N$ complementary to `lp.unconditionalBasis` finite-rank projections,
  $\ell_p$ Pythagorean splitting, disjoint-support norm-power additivity, and the tail-supremum
  formula $\chi(Q) = \lim_{N \to \infty} \sup_{x \in Q} \|R_N x\|_p$.
* `NormedSpace.lp_exists_subseq_tendsto_coord`,
  `NormedSpace.lp_tendsto_norm_rpow_sub_brezisLieb`,
  `NormedSpace.lp_tendsto_norm_sub_rpow_brezisLieb`, `NormedSpace.lp_istratescuNoncompactness_le`,
  `NormedSpace.lp_exists_glidingHump_subseq`,
  `NormedSpace.lp_kuratowskiMeasure_eq_two_rpow_hausdorff_of_isMinimalFor`.

## References

* Amra Rekić-Vuković, Nermin Okičić, *Another look at the continuity of moduli of noncompact
  convexity*, arXiv:2111.12407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NormedSpace

open Metric Set Bornology Filter Topology
open scoped ENNReal

section BasisAndProjections

private lemma ofReal_pos_of_one_le {p : ℝ} (hp : 1 ≤ p) : 0 < ENNReal.ofReal p :=
  ENNReal.ofReal_pos.mpr (by linarith)

private lemma ofReal_ne_zero_of_one_le {p : ℝ} (hp : 1 ≤ p) : ENNReal.ofReal p ≠ 0 :=
  (ofReal_pos_of_one_le hp).ne'

private lemma toReal_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (by linarith)

private lemma rpow_p_inv {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp, Real.rpow_one]

private lemma two_mul_rpow_p_inv {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    (2 * x ^ p) ^ (1 / p) = (2 : ℝ) ^ (1 / p) * x := by
  rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hx _), rpow_p_inv hx hp]

private lemma proj_range_apply {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (k : ℕ) :
    ((lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) x) k = if k < N then x k else 0 := by
  rw [lp.unconditionalBasis_proj_apply]
  simp only [Finset.mem_range]

private lemma sum_single_eq_proj_range {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    (∑ k ∈ Finset.range N, lp.single (ENNReal.ofReal p) k (x k)) =
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) x := by
  ext k
  rw [sum_apply, proj_range_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]

private lemma norm_proj_range_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (lp.norm_unconditionalBasis_proj_le _ _))

private lemma tendsto_proj_range {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    Tendsto (fun N ↦ (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
      (Finset.range N) x) atTop (𝓝 x) := by
  simpa only [UnconditionalSchauderBasis.toSchauderBasis_proj] using
    SchauderBasis.tendsto_proj
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).toSchauderBasis x

/-- Complementary coordinate tail projection `R_N = I - P_N` onto coordinates `≥ N` in
`ℓ_p(ℕ, ℝ)`, defined as the complement of the `N`-th canonical Schauder basis projection. -/
noncomputable def lpTail (p : ℝ) (_hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  ContinuousLinearMap.id ℝ _ -
    (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj (Finset.range N)

lemma lpTail_def (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ) :
    lpTail p hp N = ContinuousLinearMap.id ℝ _ -
      (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) := rfl

@[simp, grind =]
theorem lpTail_apply (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (k : ℕ) :
    lpTail p hp N x k = if N ≤ k then x k else 0 := by
  rw [lpTail_def, sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_sub,
    Pi.sub_apply, proj_range_apply]
  split_ifs with h1 h2 h2
  · omega
  · simp
  · simp
  · omega

theorem norm_lpTail_le (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) : ‖lpTail p hp N x‖ ≤ ‖x‖ := by
  rw [lpTail_def, sub_apply, ContinuousLinearMap.id_apply, ← sum_single_eq_proj_range]
  exact lp.norm_sub_sum_single_le x (Finset.range N)

theorem tendsto_norm_lpTail (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    Tendsto (fun N ↦ ‖lpTail p hp N x‖) atTop (𝓝 0) := by
  simpa [lpTail_def] using ((tendsto_const_nhds (x := x)).sub (tendsto_proj_range x)).norm

private lemma exists_nat_norm_lpTail_lt {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖lpTail p hp n x‖ < ε := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (tendsto_norm_lpTail p hp x) ε hε)
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn⟩

/-- `ℓ_p` Pythagorean splitting between initial and tail projections in `ℓ_p(ℕ, ℝ)`. -/
theorem norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    ‖x‖ ^ p =
      ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
          (Finset.range N) x‖ ^ p +
      ‖lpTail p hp N x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have htr : (ENNReal.ofReal p).toReal = p := toReal_ofReal_of_one_le hp
  have hcompl := lp.norm_compl_sum_single (htr.symm ▸ hp0) x (Finset.range N)
  have hs := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (htr.symm ▸ hp0) (fun k ↦ x k)
    (Finset.range N)
  rw [htr, sum_single_eq_proj_range] at hcompl hs
  have htail_eq :
      x - (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) x = lpTail p hp N x := rfl
  rw [htail_eq] at hcompl
  linarith

/-- Disjoint-support additivity of `‖·‖ ^ p` in `ℓ_p(ℕ, ℝ)`. -/
theorem norm_add_rpow_of_disjoint_support (p : ℝ) (hp : 1 ≤ p)
    {x y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hdisj : Disjoint (Function.support x) (Function.support y)) :
    ‖x + y‖ ^ p = ‖x‖ ^ p + ‖y‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have htr : (ENNReal.ofReal p).toReal = p := toReal_ofReal_of_one_le hp
  have hx := lp.hasSum_norm (htr.symm ▸ hp0) x
  have hy := lp.hasSum_norm (htr.symm ▸ hp0) y
  have hxy := lp.hasSum_norm (htr.symm ▸ hp0) (x + y)
  rw [htr] at hx hy hxy
  have hpt : (fun k ↦ ‖(x + y) k‖ ^ p) = fun k ↦ ‖x k‖ ^ p + ‖y k‖ ^ p := by
    ext k; rcases em (k ∈ Function.support x) with hxk | hxk
    · simp [Function.notMem_support.mp (Set.disjoint_left.mp hdisj hxk), Real.zero_rpow hp0.ne']
    · simp [Function.notMem_support.mp hxk, Real.zero_rpow hp0.ne']
  rw [hpt] at hxy; exact hxy.unique (hx.add hy)

/-- Disjoint-support subtraction identity for `‖·‖ ^ p` in `ℓ_p(ℕ, ℝ)`. -/
theorem norm_sub_rpow_of_disjoint_support (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {x y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hdisj : Disjoint (Function.support x) (Function.support y)) :
    ‖x - y‖ ^ p = ‖x‖ ^ p + ‖y‖ ^ p := by
  have hdisj' :
      Disjoint (Function.support (x : ℕ → ℝ)) (Function.support ((-y : lp _ _) : ℕ → ℝ)) := by
    simpa only [FunLike.coe_neg, Function.support_neg] using hdisj
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_rpow_of_disjoint_support p hp hdisj'

/-- Finite sum norm-power additivity for pairwise disjointly supported vectors in `ℓ_p(ℕ, ℝ)`. -/
theorem norm_sum_rpow_of_pairwise_disjoint {ι : Type*} (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (s : Finset ι)
    (u : ι → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Function.support (u i)) :
    ‖∑ i ∈ s, u i‖ ^ p = ∑ i ∈ s, ‖u i‖ ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | @insert a t hat ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hdisj
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih hdisj.1]
    refine norm_add_rpow_of_disjoint_support p hp (Set.disjoint_left.mpr fun k hka hks ↦ ?_)
    have hex : ∃ i ∈ t, k ∈ Function.support (u i) := by
      by_contra hnot; push Not at hnot
      exact hks (by
        simp only [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ Function.notMem_support.mp (hnot i hi))
    rcases hex with ⟨i, hit, hki⟩
    exact Set.disjoint_left.mp (hdisj.2 i hit (fun h ↦ hat (h ▸ hit))) hka hki

/-- Tail supremum `sup_{x ∈ Q} ‖lpTail p hp N x‖` on a subset `Q ⊆ ℓ_p(ℕ, ℝ)`. -/
noncomputable def lpTailSup (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) : ℝ :=
  sSup ((fun x ↦ ‖lpTail p hp N x‖) '' Q)

lemma lpTailSup_def (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) :
    lpTailSup p hp N Q = sSup ((fun x ↦ ‖lpTail p hp N x‖) '' Q) := rfl

theorem lpTailSup_nonneg (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    (Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) : 0 ≤ lpTailSup p hp N Q :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

theorem le_lpTailSup (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) {x : _} (hx : x ∈ Q) :
    ‖lpTail p hp N x‖ ≤ lpTailSup p hp N Q := by
  obtain ⟨R, hR⟩ := hQ.subset_closedBall 0
  refine le_csSup ⟨R, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ ?_⟩ (mem_image_of_mem _ hx)
  exact (norm_lpTail_le p hp N y).trans (mem_closedBall_zero_iff.mp (hR hy))

theorem lpTailSup_le (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Q, ‖lpTail p hp N x‖ ≤ c) : lpTailSup p hp N Q ≤ c := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · simpa [lpTailSup_def] using hc
  · exact csSup_le (hQne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem antitone_lpTailSup (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) :
    Antitone (fun N ↦ lpTailSup p hp N Q) := fun N₁ N₂ hN ↦
  lpTailSup_le p hp N₂ (lpTailSup_nonneg p hp N₁ Q) fun x hx ↦
    (lp.norm_mono (ofReal_ne_zero_of_one_le hp) fun k ↦ by
      simp only [lpTail_apply]; split_ifs <;> simp; omega).trans (le_lpTailSup p hp N₁ hQ hx)

private lemma totallyBounded_image_proj_range (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (N : ℕ) {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) :
    TotallyBounded
      ((lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) '' Q) := by
  let F : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    Submodule.span ℝ ((fun k : Fin N ↦ lp.single (ENNReal.ofReal p) (k : ℕ) (1 : ℝ)) '' Set.univ)
  have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_univ.image _)
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨R, hR⟩ := hQ.subset_closedBall 0
  refine ((isCompact_closedBall (0 : F) R).image continuous_subtypeVal).totallyBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
      (Finset.range N) x, by
    rw [GeneralSchauderBasis.proj_apply]
    refine F.sum_mem fun k hk ↦ F.smul_mem _ ?_
    rw [lp.unconditionalBasis_apply]
    exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, mem_univ _, rfl⟩⟩,
    mem_closedBall_zero_iff.mpr ((norm_proj_range_le N x).trans
      (mem_closedBall_zero_iff.mp (hR hx))), rfl⟩

/-- Exact tail-limit formula for the Hausdorff measure of noncompactness in `ℓ_p(ℕ, ℝ)`. -/
theorem lp_tendsto_lpTailSup_hausdorffNoncompactness (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) :
    Tendsto (fun N ↦ lpTailSup p hp N Q) atTop (𝓝 (Metric.hausdorffNoncompactness Q)) := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · simp [lpTailSup_def]
  · have hle : ∀ N, Metric.hausdorffNoncompactness Q ≤ lpTailSup p hp N Q := fun N ↦ by
      let P := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)
        (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj (Finset.range N)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨S, hS_fin, hS_net⟩ :=
        Metric.totallyBounded_iff_hasFiniteEpsNet.mp (totallyBounded_image_proj_range p N hQ) δ hδ
      refine Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet
        (add_pos_of_nonneg_of_pos (lpTailSup_nonneg p hp N Q) hδ) ⟨S, hS_fin, fun x hx ↦ ?_⟩
      obtain ⟨s, hsS, hxs⟩ := hS_net (P x) (mem_image_of_mem _ hx)
      have htri := dist_triangle x (P x) s
      have htail : dist x (P x) = ‖lpTail p hp N x‖ := by
        rw [dist_eq_norm, lpTail_def, sub_apply, ContinuousLinearMap.id_apply]
      exact ⟨s, hsS, by linarith [le_lpTailSup p hp N hQ hx]⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ
      (lt_add_of_pos_right _ (by positivity : 0 < ε / 3))
    have hev : ∀ᶠ N in atTop, ∀ s ∈ S, ‖lpTail p hp N s‖ < ε / 3 :=
      (Filter.eventually_all_finite hS_fin).mpr fun s _ ↦
        (Metric.tendsto_nhds.mp (tendsto_norm_lpTail p hp s) (ε / 3) (by positivity)).mono
          fun N hN ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN
    refine hev.mono fun N hN ↦ ?_
    have hup : lpTailSup p hp N Q ≤ Metric.hausdorffNoncompactness Q + 2 * (ε / 3) := by
      refine lpTailSup_le p hp N (by linarith [Metric.hausdorffNoncompactness_nonneg Q])
        fun x hx ↦ ?_
      obtain ⟨s, hsS, hxs⟩ := hS_net x hx; rw [dist_eq_norm] at hxs
      calc ‖lpTail p hp N x‖
          = ‖lpTail p hp N (x - s) + lpTail p hp N s‖ := by rw [← map_add, sub_add_cancel]
        _ ≤ ‖lpTail p hp N (x - s)‖ + ‖lpTail p hp N s‖ := norm_add_le _ _
        _ ≤ ‖x - s‖ + ‖lpTail p hp N s‖ := by gcongr; exact norm_lpTail_le p hp N (x - s)
        _ ≤ Metric.hausdorffNoncompactness Q + 2 * (ε / 3) := by linarith [hN s hsS]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle N))]; linarith

/-- Infimum form of the tail-limit formula in `ℓ_p(ℕ, ℝ)`. -/
theorem lp_hausdorffNoncompactness_eq_sInf_lpTailSup (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) :
    Metric.hausdorffNoncompactness Q = sInf (Set.range fun N ↦ lpTailSup p hp N Q) :=
  tendsto_nhds_unique (lp_tendsto_lpTailSup_hausdorffNoncompactness p hp hQ)
    (tendsto_atTop_ciInf (antitone_lpTailSup p hp hQ)
      ⟨0, by rintro _ ⟨N, rfl⟩; exact lpTailSup_nonneg p hp N Q⟩)

end BasisAndProjections

section MinimalSets

/-- **Coordinatewise Bolzano–Weierstrass diagonal extraction** in `ℓ_p(ℕ, ℝ)`. -/
theorem lp_exists_subseq_tendsto_coord (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) {C : ℝ} (hC : ∀ m, ‖x m‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
        (∀ k : ℕ, Tendsto (fun m ↦ x (φ m) k) atTop (𝓝 (y k))) ∧ ‖y‖ ≤ C := by
  have hmem : ∀ m k, x m k ∈ Set.Icc (-C) C := fun m k ↦ abs_le.mp <|
    (lp.norm_apply_le_norm (ofReal_ne_zero_of_one_le hp) (x m) k).trans (hC m)
  let f : ℕ → (k : ℕ) → Set.Icc (-C) C := fun m k ↦ ⟨x m k, hmem m k⟩
  have : CompactSpace (Set.Icc (-C) C) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := f) fun m ↦ mem_univ (f m)
  have hy_coord : ∀ k : ℕ, Tendsto (fun m ↦ x (φ m) k) atTop (𝓝 (g k : ℝ)) := fun k ↦
    continuous_subtypeVal.continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hφ_tend)
  have hpi : Tendsto (fun m ↦ (x (φ m) : ℕ → ℝ)) atTop (𝓝 (fun k ↦ (g k : ℝ))) :=
    tendsto_pi_nhds.mpr hy_coord
  exact ⟨φ, hφ_mono, ⟨fun k ↦ (g k : ℝ), lp.memℓp_of_tendsto (isBounded_iff_forall_norm_le.mpr
    ⟨C, by rintro _ ⟨m, rfl⟩; exact hC (φ m)⟩) hpi⟩, hy_coord,
    lp.norm_le_of_tendsto (Eventually.of_forall fun m ↦ hC (φ m)) hpi⟩

private lemma real_abs_rpow_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |a ^ p - b ^ p| ≤ p * (a + b) ^ (p - 1) * |a - b| := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  · have haux : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
        y ^ p - x ^ p ≤ p * (x + y) ^ (p - 1) * (y - x) := by
      intro x y hx hxy
      rcases eq_or_lt_of_le hxy with rfl | hxylt
      · simp
      · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc x y) := fun t _ ↦
          (continuousAt_id.rpow_const (Or.inr (by linarith))).continuousWithinAt
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
          (fun t ↦ p * t ^ (p - 1)) hxylt hcont fun t ht ↦
          Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt ht.1).ne')
        have hmul : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
          have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxylt.ne'
          field_simp [hyx] at hce ⊢
          linarith
        rw [hmul]
        have hc_pos : 0 < c := hx.trans_lt hc.1
        have hcle : c ≤ x + y := by linarith [hc.2]
        have hpow_le : c ^ (p - 1) ≤ (x + y) ^ (p - 1) :=
          Real.rpow_le_rpow hc_pos.le hcle (by linarith)
        have hd_nonneg : 0 ≤ y - x := sub_nonneg.mpr hxy
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hd_nonneg
    rcases le_total a b with hab | hba
    · have hp_nonneg : 0 ≤ p := by linarith
      rw [abs_sub_comm (a ^ p) (b ^ p),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hp_nonneg)),
        abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact haux ha hab
    · have hp_nonneg : 0 ≤ p := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hp_nonneg)),
        abs_of_nonneg (sub_nonneg.mpr hba), add_comm a b]
      exact haux hb hba

private lemma tendsto_finset_sum' {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_lpTail_rpow_sub_le {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (N : ℕ) {w w₀ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)} {K : ℝ}
    (hw : ‖w‖ ≤ K) (hw₀ : ‖w₀‖ ≤ K) :
    |‖lpTail p hp N w‖ ^ p - ‖lpTail p hp N (w - w₀)‖ ^ p| ≤
      p * (3 * K) ^ (p - 1) * ‖lpTail p hp N w₀‖ := by
  set f := lpTail p hp N w; set g := lpTail p hp N w₀
  rw [map_sub (lpTail p hp N) w w₀]
  have hK0 : 0 ≤ K := (norm_nonneg w).trans hw
  have hfK : ‖f‖ ≤ K := (norm_lpTail_le p hp N w).trans hw
  have hgK : ‖g‖ ≤ K := (norm_lpTail_le p hp N w₀).trans hw₀
  have hfgK : ‖f - g‖ ≤ 2 * K := (norm_sub_le f g).trans (by linarith)
  have hdiff : |‖f‖ - ‖f - g‖| ≤ ‖g‖ := by
    simpa [sub_sub_cancel] using abs_norm_sub_norm_le f (f - g)
  have hadd : ‖f‖ + ‖f - g‖ ≤ 3 * K := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hstep1 : p * (‖f‖ + ‖f - g‖) ^ (p - 1) ≤ p * (3 * K) ^ (p - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hadd hp1) hp0
  exact (real_abs_rpow_sub_rpow_le hp (norm_nonneg _) (norm_nonneg _)).trans
    (mul_le_mul hstep1 hdiff (abs_nonneg _) (by positivity))

private lemma tendsto_norm_proj_range_of_tendsto_coord {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (N : ℕ)
    {w : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    {w₀ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hw : ∀ k : ℕ, Tendsto (fun m ↦ w m k) atTop (𝓝 (w₀ k))) :
    Tendsto
      (fun m ↦ ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) (w m)‖)
      atTop
      (𝓝 ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) w₀‖) := by
  let P := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)
    (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj (Finset.range N)
  have hp0 : 0 < p := by linarith
  have htr : (ENNReal.ofReal p).toReal = p := toReal_ofReal_of_one_le hp
  have hrpow : ∀ x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      ‖P x‖ ^ p = ∑ k ∈ Finset.range N, ‖x k‖ ^ p := fun x ↦ by
    have hs := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (htr.symm ▸ hp0) (fun k ↦ x k)
      (Finset.range N)
    rw [htr, sum_single_eq_proj_range] at hs
    exact hs
  have hsum : Tendsto (fun m ↦ ‖P (w m)‖ ^ p) atTop (𝓝 (‖P w₀‖ ^ p)) := by
    simp_rw [hrpow]
    exact tendsto_finset_sum' (Finset.range N) fun k _ ↦ (hw k).norm.rpow_const (Or.inr hp0.le)
  have hpow_tend := hsum.rpow_const (Or.inr (by positivity : 0 ≤ 1 / p))
  rw [rpow_p_inv (norm_nonneg _) hp0.ne'] at hpow_tend
  exact hpow_tend.congr fun m ↦ rpow_p_inv (norm_nonneg _) hp0.ne'

private lemma exists_nat_norm_proj_range_lt {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (N : ℕ) {z : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hz : ∀ k : ℕ, Tendsto (fun m ↦ z m k) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M,
      ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) (z m)‖ < ε := by
  have htr : Tendsto
      (fun m ↦ ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
        (Finset.range N) (z m)‖) atTop (𝓝 0) := by
    simpa using tendsto_norm_proj_range_of_tendsto_coord hp N (w₀ := 0)
      (fun k ↦ by simpa using hz k)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htr ε hε)
  exact ⟨M, fun m hm ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM m hm⟩

/-- **Brezis–Lieb limit identity** in `ℓ_p(ℕ, ℝ)` (`1 ≤ p`). -/
theorem lp_tendsto_norm_rpow_sub_brezisLieb (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {w : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    {w₀ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)} {C : ℝ} (hC : ∀ m, ‖w m‖ ≤ C)
    (hw : ∀ k : ℕ, Tendsto (fun m ↦ w m k) atTop (𝓝 (w₀ k))) :
    Tendsto (fun m ↦ ‖w m‖ ^ p - ‖w m - w₀‖ ^ p) atTop (𝓝 (‖w₀‖ ^ p)) := by
  have hp0 : 0 < p := by linarith
  have hw₀C : ‖w₀‖ ≤ C := lp.norm_le_of_tendsto (Eventually.of_forall hC) (tendsto_pi_nhds.mpr hw)
  set K := max C 1
  have hwK : ∀ m, ‖w m‖ ≤ K := fun m ↦ (hC m).trans (le_max_left C 1)
  have hw₀K : ‖w₀‖ ≤ K := hw₀C.trans (le_max_left C 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  set M := p * (3 * K) ^ (p - 1) + 1; have hM : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_norm_lpTail_lt hp w₀ (ε / (3 * M)) (by positivity)
  have htail2 : Tendsto (fun N ↦ ‖lpTail p hp N w₀‖ ^ p) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp0.ne'] using (tendsto_norm_lpTail p hp w₀).rpow_const (Or.inr hp0.le)
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htail2 (ε / 3) (by positivity))
  set N := max N₁ N₂
  let P := (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)
    (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj (Finset.range N)
  have hN₁' := hN₁ N (le_max_left N₁ N₂)
  have hN₂' : ‖lpTail p hp N w₀‖ ^ p < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      hN₂ N (le_max_right N₁ N₂)
  have htr1 := (tendsto_norm_proj_range_of_tendsto_coord hp N hw).rpow_const (Or.inr hp0.le)
  have htr2_coord : ∀ k : ℕ,
      Tendsto (fun m ↦ (w m - w₀) k) atTop
        (𝓝 ((0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) k)) :=
    fun k ↦ by simpa [FunLike.coe_sub, Pi.sub_apply] using (hw k).sub_const (w₀ k)
  have htr2_norm : Tendsto (fun m ↦ ‖P (w m - w₀)‖) atTop (𝓝 0) := by
    simpa [P] using tendsto_norm_proj_range_of_tendsto_coord hp N (w₀ := 0) htr2_coord
  have htr2 : Tendsto (fun m ↦ ‖P (w m - w₀)‖ ^ p) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp0.ne'] using htr2_norm.rpow_const (Or.inr hp0.le)
  have htr_diff : Tendsto
      (fun m ↦ (‖P (w m)‖ ^ p - ‖P (w m - w₀)‖ ^ p) - ‖P w₀‖ ^ p) atTop (𝓝 0) := by
    simpa [P] using (htr1.sub htr2).sub_const (‖P w₀‖ ^ p)
  refine (Metric.tendsto_nhds.mp htr_diff (ε / 3) (by positivity)).mono fun m hm ↦ ?_
  rw [Real.dist_eq, sub_zero] at hm
  have hsplit_m : ‖w m‖ ^ p = ‖P (w m)‖ ^ p + ‖lpTail p hp N (w m)‖ ^ p :=
    norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp N (w m)
  have hsplit_sub :
      ‖w m - w₀‖ ^ p = ‖P (w m - w₀)‖ ^ p + ‖lpTail p hp N (w m - w₀)‖ ^ p :=
    norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp N (w m - w₀)
  have hsplit_0 : ‖w₀‖ ^ p = ‖P w₀‖ ^ p + ‖lpTail p hp N w₀‖ ^ p :=
    norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp N w₀
  have htail_est' : |‖lpTail p hp N (w m)‖ ^ p - ‖lpTail p hp N (w m - w₀)‖ ^ p| < ε / 3 :=
    (norm_lpTail_rpow_sub_le hp N (hwK m) hw₀K).trans_lt (by
      calc p * (3 * K) ^ (p - 1) * ‖lpTail p hp N w₀‖
          ≤ M * ‖lpTail p hp N w₀‖ := by gcongr; linarith
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hN₁' hM
        _ = ε / 3 := by field_simp [hM.ne'])
  let a : ℝ := (‖P (w m)‖ ^ p - ‖P (w m - w₀)‖ ^ p) - ‖P w₀‖ ^ p
  let b : ℝ := ‖lpTail p hp N (w m)‖ ^ p - ‖lpTail p hp N (w m - w₀)‖ ^ p
  let d : ℝ := ‖lpTail p hp N w₀‖ ^ p
  have hid : (‖w m‖ ^ p - ‖w m - w₀‖ ^ p) - ‖w₀‖ ^ p = (a + b) - d := by
    dsimp [a, b, d]; linarith
  have h1 : |(a + b) - d| ≤ |a + b| + |d| := abs_sub (a + b) d
  have h2 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h3 : |d| = d := abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.dist_eq, hid]
  have ha : |a| < ε / 3 := hm
  have hb : |b| < ε / 3 := htail_est'
  have hd : d < ε / 3 := hN₂'
  linarith

/-- Shifted Brezis–Lieb identity in `ℓ_p(ℕ, ℝ)`. -/
theorem lp_tendsto_norm_sub_rpow_brezisLieb (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    {z : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)} {C : ℝ} (hC : ∀ k, ‖x k‖ ≤ C)
    (hx : ∀ i : ℕ, Tendsto (fun k ↦ x k i) atTop (𝓝 (z i)))
    (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :
    Tendsto (fun k ↦ ‖x k - y‖ ^ p - ‖x k - z‖ ^ p) atTop (𝓝 (‖z - y‖ ^ p)) := by
  have hbound : ∀ k, ‖x k - y‖ ≤ C + ‖y‖ := fun k ↦
    (norm_sub_le (x k) y).trans (add_le_add_left (hC k) ‖y‖)
  exact (lp_tendsto_norm_rpow_sub_brezisLieb p hp hbound
    (fun i ↦ by simpa [FunLike.coe_sub, Pi.sub_apply] using (hx i).sub_const (y i))).congr
    fun k ↦ by rw [sub_sub_sub_cancel_right]

/-- General separation bound in `ℓ_p(ℕ, ℝ)` (`1 ≤ p`): `β(Q) ≤ 2 ^ (1 / p) * χ(Q)`. -/
theorem lp_istratescuNoncompactness_le (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Q : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hQ : IsBounded Q) :
    Metric.istratescuNoncompactness Q ≤ (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness Q := by
  let P : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun N ↦ (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
      (Finset.range N)
  have hp0 : 0 < p := by linarith
  have hχ0 : 0 ≤ Metric.hausdorffNoncompactness Q := Metric.hausdorffNoncompactness_nonneg Q
  rcases (Metric.istratescuNoncompactness_nonneg Q).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) hχ0
  · refine le_of_not_gt fun hlt ↦ ?_
    set s := ((2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness Q +
      Metric.istratescuNoncompactness Q) / 2
    have hs_gt : (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness Q < s := by dsimp [s]; linarith
    have hs_lt : s < Metric.istratescuNoncompactness Q := by dsimp [s]; linarith
    have hs_pos : 0 < s := lt_of_le_of_lt (mul_nonneg (by positivity) hχ0) hs_gt
    obtain ⟨t, hts, x, -, hx_mem, hx_sep⟩ :=
      Metric.exists_isInfinitelySeparated_of_lt_istratescuNoncompactness hs_pos.le hs_lt
    obtain ⟨C, hC⟩ := hQ.subset_closedBall 0
    obtain ⟨φ, hφ_mono, y, hy_coord, -⟩ := lp_exists_subseq_tendsto_coord p hp x
      fun m ↦ mem_closedBall_zero_iff.mp (hC (hx_mem m))
    let z : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := fun m ↦ x (φ m) - y
    have hz_coord : ∀ k : ℕ, Tendsto (fun m ↦ z m k) atTop (𝓝 0) := fun k ↦ by
      simpa [z, FunLike.coe_sub, Pi.sub_apply] using (hy_coord k).sub_const (y k)
    have hsp_le : ∀ δ : ℝ, 0 < δ →
        t ^ p ≤ 2 * (Metric.hausdorffNoncompactness Q + 4 * δ) ^ p := fun δ hδ ↦ by
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
        (lp_tendsto_lpTailSup_hausdorffNoncompactness p hp hQ) δ hδ)
      obtain ⟨N₂, hN₂⟩ := exists_nat_norm_lpTail_lt hp y δ hδ
      set N₀ := max N₁ N₂
      have hQ_N₀ : lpTailSup p hp N₀ Q ≤ Metric.hausdorffNoncompactness Q + δ := by
        have h1 := hN₁ N₀ (le_max_left N₁ N₂); rw [Real.dist_eq] at h1
        linarith [(le_abs_self _).trans h1.le]
      have hy_N₀ := (hN₂ N₀ (le_max_right N₁ N₂)).le
      obtain ⟨M, hM⟩ := exists_nat_norm_proj_range_lt hp N₀ hz_coord δ hδ
      have hz_bound : ∀ m ≥ M, ‖z m‖ ≤ Metric.hausdorffNoncompactness Q + 3 * δ := fun m hm ↦ by
        have hdecomp : z m = P N₀ (z m) +
            lpTail p hp N₀ (x (φ m)) - lpTail p hp N₀ y := by
          ext k
          simp only [z, P, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
            proj_range_apply, lpTail_apply]
          by_cases hk : k < N₀
          · have hnk : ¬ N₀ ≤ k := by omega
            simp [hk, hnk]
          · have hnk : N₀ ≤ k := by omega
            simp [hk, hnk]
        have hxm_tail : ‖lpTail p hp N₀ (x (φ m))‖ ≤ Metric.hausdorffNoncompactness Q + δ :=
          (le_lpTailSup p hp N₀ hQ (hx_mem (φ m))).trans hQ_N₀
        have hn1 : ‖P N₀ (z m)‖ ≤ δ := (hM m hm).le
        have hn_tri : ‖P N₀ (z m) + lpTail p hp N₀ (x (φ m)) - lpTail p hp N₀ y‖ ≤
            (‖P N₀ (z m)‖ + ‖lpTail p hp N₀ (x (φ m))‖) + ‖lpTail p hp N₀ y‖ := by
          have hsub := norm_sub_le (P N₀ (z m) + lpTail p hp N₀ (x (φ m)))
            (lpTail p hp N₀ y)
          have hadd := norm_add_le (P N₀ (z m)) (lpTail p hp N₀ (x (φ m)))
          linarith
        calc ‖z m‖
            = ‖P N₀ (z m) + lpTail p hp N₀ (x (φ m)) - lpTail p hp N₀ y‖ :=
              congrArg norm hdecomp
          _ ≤ (‖P N₀ (z m)‖ + ‖lpTail p hp N₀ (x (φ m))‖) + ‖lpTail p hp N₀ y‖ :=
              hn_tri
          _ ≤ Metric.hausdorffNoncompactness Q + 3 * δ := by linarith
      obtain ⟨N, hN⟩ := exists_nat_norm_lpTail_lt hp (z M) δ hδ
      obtain ⟨K₀, hK₀⟩ := exists_nat_norm_proj_range_lt hp N hz_coord δ hδ
      set k := max (M + 1) K₀
      have hkM : M < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
      have hdist : t ≤ ‖z M - z k‖ := by
        rw [show z M - z k = x (φ M) - x (φ k) from sub_sub_sub_cancel_right _ _ _, ← dist_eq_norm]
        exact hx_sep (hφ_mono.injective.ne hkM.ne)
      have htr_le : ‖P N (z M - z k)‖ ≤ Metric.hausdorffNoncompactness Q + 4 * δ := by
        rw [map_sub]; exact (norm_sub_le _ _).trans (by
          linarith [norm_proj_range_le N (z M), hz_bound M le_rfl,
            (hK₀ k (le_max_right _ _)).le])
      have htail_le : ‖lpTail p hp N (z M - z k)‖ ≤
          Metric.hausdorffNoncompactness Q + 4 * δ := by
        rw [map_sub]; exact (norm_sub_le _ _).trans (by
          linarith [(hN N le_rfl).le, norm_lpTail_le p hp N (z k), hz_bound k hkM.le])
      calc t ^ p
          ≤ ‖z M - z k‖ ^ p := Real.rpow_le_rpow (by linarith) hdist hp0.le
        _ = ‖P N (z M - z k)‖ ^ p + ‖lpTail p hp N (z M - z k)‖ ^ p :=
            norm_rpow_eq_norm_proj_rpow_add_norm_lpTail_rpow p hp N (z M - z k)
        _ ≤ 2 * (Metric.hausdorffNoncompactness Q + 4 * δ) ^ p := by
            have := Real.rpow_le_rpow (norm_nonneg _) htr_le hp0.le
            have := Real.rpow_le_rpow (norm_nonneg _) htail_le hp0.le; linarith
    have hlim : Tendsto (fun n : ℕ ↦
        2 * (Metric.hausdorffNoncompactness Q + 4 * (1 / ((n : ℝ) + 1))) ^ p)
        atTop (𝓝 (2 * (Metric.hausdorffNoncompactness Q + 4 * 0) ^ p)) :=
      Tendsto.const_mul 2 (Tendsto.rpow_const
        (tendsto_const_nhds.add (Tendsto.const_mul 4 tendsto_one_div_add_atTop_nhds_zero_nat))
        (Or.inr hp0.le))
    have hlim' : Tendsto (fun n : ℕ ↦
        2 * (Metric.hausdorffNoncompactness Q + 4 * (1 / ((n : ℝ) + 1))) ^ p)
        atTop (𝓝 (2 * Metric.hausdorffNoncompactness Q ^ p)) := by simpa using hlim
    have htp : t ^ p ≤ 2 * Metric.hausdorffNoncompactness Q ^ p :=
      ge_of_tendsto hlim'
        (Eventually.of_forall fun n : ℕ ↦ hsp_le (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
    have ht_le : t ≤ (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness Q := by
      have ht0 : 0 ≤ t := by linarith
      calc t = (t ^ p) ^ (1 / p) := (rpow_p_inv ht0 hp0.ne').symm
        _ ≤ (2 * Metric.hausdorffNoncompactness Q ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg ht0 p) htp (by positivity)
        _ = (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness Q :=
            two_mul_rpow_p_inv hχ0 hp0.ne'
    linarith

/-- **Gliding-hump subsequence extraction** in `ℓ_p(ℕ, ℝ)` (`1 ≤ p`). -/
theorem lp_exists_glidingHump_subseq (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (z : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) {r δ : ℝ} (_hr : 0 < r) (hδ : 0 < δ)
    (hz_coord : ∀ k : ℕ, Tendsto (fun m ↦ z m k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun m ↦ ‖z m‖) atTop (𝓝 r)) :
    ∃ (m N : ℕ → ℕ), StrictMono m ∧ StrictMono N ∧ N 0 = 0 ∧
      ∀ j : ℕ,
        ‖(lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
            (Finset.range (N j)) (z (m j))‖ < δ ∧
        r - δ < ‖z (m j)‖ ∧
        ‖lpTail p hp (N (j + 1)) (z (m j))‖ < δ := by
  classical
  let P : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun N ↦ (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
      (Finset.range N)
  have hstep : ∀ (m_prev N_curr : ℕ), ∃ (m_next N_next : ℕ),
      m_prev < m_next ∧ N_curr < N_next ∧
      ‖P N_curr (z m_next)‖ < δ ∧ r - δ < ‖z m_next‖ ∧
      ‖lpTail p hp N_next (z m_next)‖ < δ := fun m_prev N_curr ↦ by
    obtain ⟨I₁, hI₁⟩ := exists_nat_norm_proj_range_lt hp N_curr hz_coord δ hδ
    obtain ⟨I₂, hI₂⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hz_norm δ hδ)
    set m_next := max (m_prev + 1) (max I₁ I₂)
    have hm_norm : r - δ < ‖z m_next‖ := by
      have h := hI₂ m_next ((le_max_right I₁ I₂).trans (le_max_right _ _))
      have habs := abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using h)
      linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_norm_lpTail_lt hp (z m_next) δ hδ
    exact ⟨m_next, max (N_curr + 1) N₀,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self m_prev) (le_max_left _ _),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self N_curr) (le_max_left _ _),
      hI₁ m_next ((le_max_left I₁ I₂).trans (le_max_right _ _)), hm_norm,
      hN₀ (max (N_curr + 1) N₀) (le_max_right _ _)⟩
  let nextPair : ℕ × ℕ → ℕ × ℕ := fun prev ↦
    ((hstep prev.1 prev.2).choose, (hstep prev.1 prev.2).choose_spec.choose)
  have hnextPair : ∀ prev : ℕ × ℕ,
      prev.1 < (nextPair prev).1 ∧ prev.2 < (nextPair prev).2 ∧
      ‖P prev.2 (z (nextPair prev).1)‖ < δ ∧ r - δ < ‖z (nextPair prev).1‖ ∧
      ‖lpTail p hp (nextPair prev).2 (z (nextPair prev).1)‖ < δ :=
    fun prev ↦ (hstep prev.1 prev.2).choose_spec.choose_spec
  let pair : ℕ → ℕ × ℕ := Nat.rec (nextPair (0, 0)) fun _ prev ↦ nextPair prev
  refine ⟨fun j ↦ (pair j).1, Nat.rec 0 fun j _ ↦ (pair j).2,
    strictMono_nat_of_lt_succ fun j ↦ (hnextPair (pair j)).1,
    strictMono_nat_of_lt_succ fun j ↦ ?_, rfl, fun j ↦ ?_⟩
  · cases j with | zero => exact (hnextPair (0, 0)).2.1 | succ k => exact (hnextPair (pair k)).2.1
  · cases j with | zero => exact (hnextPair (0, 0)).2.2 | succ k => exact (hnextPair (pair k)).2.2

private lemma lp_kuratowskiMeasure_ge_of_tendsto_coord_norm {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {A : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))}
    (hA_bdd : IsBounded A) {yseq : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hyseq_inj : Function.Injective yseq) (hyseq_mem : ∀ k, yseq k ∈ A)
    {y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)} {r : ℝ} (hr_pos : 0 < r)
    (hz_coord : ∀ i : ℕ, Tendsto (fun k ↦ (yseq k - y) i) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖yseq k - y‖) atTop (𝓝 r)) :
    (2 : ℝ) ^ (1 / p) * r ≤ Metric.kuratowskiMeasure A := by
  let P : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun N ↦ (lp.unconditionalBasis (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ⊤)).proj
      (Finset.range N)
  have hp0 : 0 < p := by linarith
  let z : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := fun k ↦ yseq k - y
  set c : ℝ := (2 : ℝ) ^ (1 / p) * (1 + (2 : ℝ) ^ (1 / p)) + 2 * (2 : ℝ) ^ (1 / p)
  have hc_pos : 0 < c := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := min (r / (2 * (1 + (2 : ℝ) ^ (1 / p)))) (ε / c)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_r : (1 + (2 : ℝ) ^ (1 / p)) * δ < r := by
    have hpos1 : 0 < 1 + (2 : ℝ) ^ (1 / p) := by positivity
    calc (1 + (2 : ℝ) ^ (1 / p)) * δ
        ≤ (1 + (2 : ℝ) ^ (1 / p)) * (r / (2 * (1 + (2 : ℝ) ^ (1 / p)))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hpos1.le
      _ = r / 2 := by field_simp [hpos1.ne']
      _ < r := half_lt_self hr_pos
  obtain ⟨m, N, hm_mono, hN_mono, -, hgh⟩ :=
    lp_exists_glidingHump_subseq p hp z hr_pos hδ_pos hz_coord hz_norm
  let h : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    fun j ↦ P (N (j + 1)) (z (m j)) - P (N j) (z (m j))
  have hrem : ∀ j, z (m j) - h j =
      P (N j) (z (m j)) + lpTail p hp (N (j + 1)) (z (m j)) := fun j ↦ by
    ext k; have hlt : N j < N (j + 1) := hN_mono (Nat.lt_add_one j)
    simp only [h, P, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      proj_range_apply, lpTail_apply]; split_ifs <;> first | omega | ring
  have hrem_norm : ∀ j, ‖z (m j) - h j‖ < (2 : ℝ) ^ (1 / p) * δ := fun j ↦ by
    have hdisj : Disjoint (Function.support (P (N j) (z (m j))))
        (Function.support (lpTail p hp (N (j + 1)) (z (m j)))) := by
      refine Set.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
      have hlt : N j < N (j + 1) := hN_mono (Nat.lt_add_one j)
      rw [Function.mem_support] at hk1 hk2
      simp only [P, proj_range_apply, lpTail_apply] at hk1 hk2
      split_ifs at hk1 hk2 <;> simp_all
      omega
    have hpow : ‖z (m j) - h j‖ ^ p < 2 * δ ^ p := by
      rw [hrem j, norm_add_rpow_of_disjoint_support p hp hdisj]
      linarith [Real.rpow_lt_rpow (norm_nonneg _) (hgh j).1 hp0,
        Real.rpow_lt_rpow (norm_nonneg _) (hgh j).2.2 hp0]
    calc ‖z (m j) - h j‖ = (‖z (m j) - h j‖ ^ p) ^ (1 / p) :=
          (rpow_p_inv (norm_nonneg _) hp0.ne').symm
      _ < (2 * δ ^ p) ^ (1 / p) := Real.rpow_lt_rpow (by positivity) hpow (by positivity)
      _ = (2 : ℝ) ^ (1 / p) * δ := two_mul_rpow_p_inv hδ_pos.le hp0.ne'
  have hh_norm : ∀ j, r - (1 + (2 : ℝ) ^ (1 / p)) * δ < ‖h j‖ := fun j ↦ by
    have htri : ‖z (m j)‖ ≤ ‖z (m j) - h j‖ + ‖h j‖ := by
      simpa [sub_add_cancel] using norm_add_le (z (m j) - h j) (h j)
    linarith [(hgh j).2.1, hrem_norm j]
  have hblock_disj : ∀ {i j : ℕ}, i < j →
      Disjoint (Function.support (h i)) (Function.support (h j)) := fun {i j} hij ↦ by
    have hleN : N (i + 1) ≤ N j := hN_mono.monotone (Nat.succ_le_of_lt hij)
    have hi_lt : N i < N (i + 1) := hN_mono (Nat.lt_add_one i)
    have hj_lt : N j < N (j + 1) := hN_mono (Nat.lt_add_one j)
    refine Set.disjoint_left.mpr fun k hki hkj ↦ ?_
    rw [Function.mem_support] at hki hkj
    simp only [h, P, FunLike.coe_sub, Pi.sub_apply, proj_range_apply] at hki hkj
    split_ifs at hki hkj <;> simp_all <;> omega
  have hsep : ∀ ⦃i j : ℕ⦄, i ≠ j →
      (2 : ℝ) ^ (1 / p) * r - c * δ ≤ dist (yseq (m i)) (yseq (m j)) := by
    have hlt_sep : ∀ {i j : ℕ}, i < j →
        (2 : ℝ) ^ (1 / p) * r - c * δ ≤ dist (yseq (m i)) (yseq (m j)) := fun {i j} hij ↦ by
      have hhi_pos : 0 < r - (1 + (2 : ℝ) ^ (1 / p)) * δ := sub_pos.mpr hδ_r
      have hpow : 2 * (r - (1 + (2 : ℝ) ^ (1 / p)) * δ) ^ p < ‖h i - h j‖ ^ p := by
        rw [norm_sub_rpow_of_disjoint_support p hp (hblock_disj hij)]
        linarith [Real.rpow_lt_rpow hhi_pos.le (hh_norm i) hp0,
          Real.rpow_lt_rpow hhi_pos.le (hh_norm j) hp0]
      have hdiff_h : (2 : ℝ) ^ (1 / p) * (r - (1 + (2 : ℝ) ^ (1 / p)) * δ) < ‖h i - h j‖ := by
        calc (2 : ℝ) ^ (1 / p) * (r - (1 + (2 : ℝ) ^ (1 / p)) * δ)
            = (2 * (r - (1 + (2 : ℝ) ^ (1 / p)) * δ) ^ p) ^ (1 / p) :=
              (two_mul_rpow_p_inv hhi_pos.le hp0.ne').symm
          _ < (‖h i - h j‖ ^ p) ^ (1 / p) :=
              Real.rpow_lt_rpow (by positivity) hpow (by positivity)
          _ = ‖h i - h j‖ := rpow_p_inv (norm_nonneg _) hp0.ne'
      have hdecomp : h i - h j =
          (yseq (m i) - yseq (m j)) - (z (m i) - h i) + (z (m j) - h j) := by dsimp [z]; abel
      have htri : ‖h i - h j‖ ≤
          ‖yseq (m i) - yseq (m j)‖ + ‖z (m i) - h i‖ + ‖z (m j) - h j‖ := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans
          (add_le_add_left (norm_sub_le (yseq (m i) - yseq (m j)) (z (m i) - h i)) _)
      rw [dist_eq_norm]
      have hcal : (2 : ℝ) ^ (1 / p) * r - c * δ =
          (2 : ℝ) ^ (1 / p) * (r - (1 + (2 : ℝ) ^ (1 / p)) * δ) -
            2 * ((2 : ℝ) ^ (1 / p) * δ) := by dsimp [c]; ring
      linarith [hrem_norm i, hrem_norm j]
    intro i j hij
    rcases lt_trichotomy i j with h1 | rfl | h2
    exacts [hlt_sep h1, False.elim (hij rfl), by rw [dist_comm]; exact hlt_sep h2]
  have hcd : c * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le).trans_eq (mul_div_cancel₀ _ hc_pos.ne')
  rcases le_or_gt ((2 : ℝ) ^ (1 / p) * r - c * δ) 0 with hle0 | hpos0
  · have := Metric.kuratowskiMeasure_nonneg A; linarith
  · have h1 : (2 : ℝ) ^ (1 / p) * r - ε ≤ Metric.istratescuNoncompactness A :=
      (by linarith : (2 : ℝ) ^ (1 / p) * r - ε ≤ (2 : ℝ) ^ (1 / p) * r - c * δ).trans
        (Metric.le_istratescuNoncompactness_of_isInfinitelySeparated hA_bdd
          ⟨fun j ↦ yseq (m j), hyseq_inj.comp hm_mono.injective, fun j ↦ hyseq_mem (m j), hsep⟩)
    have h2 := Metric.istratescuNoncompactness_le_kuratowskiMeasure hA_bdd
    linarith

/-- On every bounded `α`-minimal subset `A ⊆ ℓ_p(ℕ, ℝ)` (`1 ≤ p`),
`Metric.kuratowskiMeasure A = 2 ^ (1 / p) * Metric.hausdorffNoncompactness A`. -/
theorem lp_kuratowskiMeasure_eq_two_rpow_hausdorff_of_isMinimalFor (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hA_bdd : IsBounded A)
    (hA_min : Metric.IsMinimalFor Metric.kuratowskiMeasure A) :
    Metric.kuratowskiMeasure A = (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A := by
  have hp0 : 0 < p := by linarith
  have hupper : Metric.kuratowskiMeasure A ≤
      (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A := by
    rw [← (Metric.isMinimalFor_istratescu_of_kuratowskiMeasure hA_bdd hA_min).2]
    exact lp_istratescuNoncompactness_le p hp hA_bdd
  rcases (Metric.hausdorffNoncompactness_nonneg A).eq_or_lt with hχ0 | hχ_pos
  · rw [← hχ0, mul_zero] at hupper ⊢
    exact le_antisymm hupper (Metric.kuratowskiMeasure_nonneg A)
  · have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
      lp.separableSpace (E := fun _ : ℕ ↦ ℝ) ENNReal.ofReal_ne_top
    obtain ⟨B₀, hB₀A, hB₀_minχ, hB₀χ⟩ :=
      Metric.isStrictlyMinimalizable_hausdorffNoncompactness A hA_min.1 hA_bdd
    have : Infinite B₀ := hB₀_minχ.1.to_subtype
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
      fun k ↦ (Infinite.natEmbedding B₀ k : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
    have hx_inj : Function.Injective x :=
      Subtype.coe_injective.comp (Infinite.natEmbedding B₀).injective
    have hx_mem : ∀ k, x k ∈ B₀ := fun k ↦ (Infinite.natEmbedding B₀ k).property
    obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall 0
    obtain ⟨φ₁, hφ₁_mono, y, hy_coord, -⟩ := lp_exists_subseq_tendsto_coord p hp x
      fun k ↦ mem_closedBall_zero_iff.mp (hR (hB₀A (hx_mem k)))
    let seqNorm : ℕ → Set.Icc 0 R := fun k ↦
      ⟨‖x (φ₁ k)‖, norm_nonneg _, mem_closedBall_zero_iff.mp (hR (hB₀A (hx_mem (φ₁ k))))⟩
    have : CompactSpace (Set.Icc 0 R) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨L_sub, -, φ₂, hφ₂_mono, hL_tend⟩ :=
      isCompact_univ.tendsto_subseq (x := seqNorm) fun _ ↦ mem_univ _
    set L : ℝ := (L_sub : ℝ)
    let yseq : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := fun k ↦ x (φ₁ (φ₂ k))
    have hyseq_inj : Function.Injective yseq := hx_inj.comp (hφ₁_mono.comp hφ₂_mono).injective
    have hyseq_mem : ∀ k, yseq k ∈ B₀ := fun k ↦ hx_mem (φ₁ (φ₂ k))
    have hyseq_coord : ∀ i : ℕ, Tendsto (fun k ↦ yseq k i) atTop (𝓝 (y i)) :=
      fun i ↦ (hy_coord i).comp hφ₂_mono.tendsto_atTop
    have hyseq_norm : Tendsto (fun k ↦ ‖yseq k‖) atTop (𝓝 L) :=
      (continuous_subtypeVal (p := fun t : ℝ ↦ t ∈ Set.Icc 0 R)).continuousAt.tendsto.comp
        hL_tend
    have hy_le_L : ‖y‖ ≤ L := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hyseq_norm ε hε)
      refine lp.norm_le_of_tendsto (Eventually.of_forall fun k ↦ ?_)
        ((tendsto_pi_nhds.mpr hyseq_coord).comp (tendsto_add_atTop_nat K₀))
      have hk := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      rw [Real.dist_eq] at hk; linarith [(le_abs_self _).trans hk.le]
    have hLp_ge : 0 ≤ L ^ p - ‖y‖ ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) hy_le_L hp0.le)
    set r : ℝ := (L ^ p - ‖y‖ ^ p) ^ (1 / p)
    have hr0 : 0 ≤ r := Real.rpow_nonneg hLp_ge _
    have hr_pow : r ^ p = L ^ p - ‖y‖ ^ p := by
      rw [← Real.rpow_mul hLp_ge, one_div_mul_cancel hp0.ne', Real.rpow_one]
    let z : ℕ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := fun k ↦ yseq k - y
    have hz_coord : ∀ i : ℕ, Tendsto (fun k ↦ z k i) atTop (𝓝 0) := fun i ↦ by
      simpa [z, FunLike.coe_sub, Pi.sub_apply] using (hyseq_coord i).sub_const (y i)
    have hz_norm : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 r) := by
      have hbl := lp_tendsto_norm_rpow_sub_brezisLieb p hp
        (fun k ↦ mem_closedBall_zero_iff.mp (hR (hB₀A (hyseq_mem k)))) hyseq_coord
      have hsub : Tendsto (fun k ↦ ‖yseq k‖ ^ p - (‖yseq k‖ ^ p - ‖z k‖ ^ p)) atTop
          (𝓝 (L ^ p - ‖y‖ ^ p)) := (hyseq_norm.rpow_const (Or.inr hp0.le)).sub hbl
      have hzp : Tendsto (fun k ↦ ‖z k‖ ^ p) atTop (𝓝 (r ^ p)) := by
        rw [hr_pow]; exact hsub.congr fun k ↦ by dsimp [z]; ring
      exact ((hzp.rpow_const (Or.inr (by positivity))).congr'
        (Eventually.of_forall fun k ↦ rpow_p_inv (norm_nonneg _) hp0.ne')).trans_eq
        (congrArg 𝓝 (rpow_p_inv hr0 hp0.ne'))
    have hχ_le_r : Metric.hausdorffNoncompactness A ≤ r := by
      let Cset : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) := Set.range yseq
      have hCB₀ : Cset ⊆ B₀ := range_subset_iff.mpr hyseq_mem
      have hC_eq : Metric.hausdorffNoncompactness Cset = Metric.hausdorffNoncompactness A :=
        (hB₀_minχ.2.2 Cset hCB₀ (infinite_range_of_injective hyseq_inj)).trans hB₀χ
      rw [← hC_eq]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp hz_norm (δ / 2) (half_pos hδ))
      obtain ⟨N₁, hN₁⟩ := exists_nat_norm_lpTail_lt hp y (δ / 2) (half_pos hδ)
      have hfin : ∀ᶠ N in atTop, ∀ k ∈ Finset.range M, ‖lpTail p hp N (yseq k)‖ < r + δ :=
        (Filter.eventually_all_finite (Finset.finite_toSet _)).mpr fun k _ ↦
          (Metric.tendsto_nhds.mp (tendsto_norm_lpTail p hp (yseq k)) (r + δ)
            (by linarith)).mono fun N hN ↦ by
              simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hfin
      set N := max N₁ N₂
      have htail_C : lpTailSup p hp N Cset ≤ r + δ := by
        refine lpTailSup_le p hp N (by linarith) ?_
        rintro _ ⟨k, rfl⟩
        rcases lt_or_ge k M with hkM | hkM
        · exact (hN₂ N (le_max_right N₁ N₂) k (Finset.mem_range.mpr hkM)).le
        · have hzm : ‖z k‖ ≤ r + δ / 2 := by
            have h := hM k hkM; rw [Real.dist_eq] at h; linarith [(le_abs_self _).trans h.le]
          have hyN := (hN₁ N (le_max_left N₁ N₂)).le
          rw [show yseq k = z k + y from (sub_add_cancel _ _).symm, map_add]
          exact (norm_add_le _ _).trans (by linarith [norm_lpTail_le p hp N (z k)])
      have hC_bdd : IsBounded Cset := hA_bdd.subset (hCB₀.trans hB₀A)
      exact (le_of_tendsto (lp_tendsto_lpTailSup_hausdorffNoncompactness p hp hC_bdd)
        ((eventually_ge_atTop N).mono fun n hn ↦ antitone_lpTailSup p hp hC_bdd hn)).trans
        htail_C
    have hr_pos : 0 < r := hχ_pos.trans_le hχ_le_r
    have hlower : (2 : ℝ) ^ (1 / p) * r ≤ Metric.kuratowskiMeasure A :=
      lp_kuratowskiMeasure_ge_of_tendsto_coord_norm hp hA_bdd hyseq_inj
        (fun k ↦ hB₀A (hyseq_mem k)) hr_pos hz_coord hz_norm
    exact le_antisymm hupper
      ((mul_le_mul_of_nonneg_left hχ_le_r (by positivity)).trans hlower)

end MinimalSets

end NormedSpace
