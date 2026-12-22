/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral

/-!
# Asymptotic Stability of Weak Marcinkiewicz–Zygmund Constants and QMC Cubature

Establishes asymptotic stability of weak $L^2(\mu)$ Marcinkiewicz–Zygmund constants and Gram
condition numbers along moment-convergent cubature sequences, together with Riemann–QMC observable
convergence and weak Marcinkiewicz–Zygmund stability for uniformly distributed and Halton
sequences on $[0, 1)^d$:

1. **Moment-convergent cubature stability**: if $G_\Phi^{(m)} \to I_\iota$ entrywise, then
   $A_m^*(\Phi) \to 1$, $B_m^*(\Phi) \to 1$, $\eta_m^*(\Phi) \to 0$, eventually
   `massMatrix (w m) (x m) Φ` is positive definite, and $\mathrm{cond}_2(G_\Phi^{(m)}) \to 1$.
2. **Uniformly distributed and Halton QMC stability on $[0, 1)^d$**: uniform-continuity Riemann
   partition approximation proves equal-weight average convergence for any function continuous on
   $[0, 1]^d$, implying $G_\Phi^{(M)} \to I_\iota$, $\eta_M^*(\Phi) \to 0$, and
   $\mathrm{cond}_2(G_\Phi^{(M)}) \to 1$ for any continuous $L^2([0, 1)^d)$-orthonormal basis and
   in particular the $d$-dimensional Halton sequence.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Quadrature.tendsto_massMatrix_one_of_tendsto_quadInner`,
  `Quadrature.tendsto_mzRelConst_zero_of_tendsto_quadInner`,
  `Quadrature.tendsto_mzLowerConst_one_of_tendsto_quadInner`,
  `Quadrature.tendsto_mzUpperConst_one_of_tendsto_quadInner`,
  `Quadrature.eventually_posDef_massMatrix_of_tendsto_quadInner`,
  `Quadrature.tendsto_l2CondNumber_massMatrix_one_of_tendsto_quadInner`:
  entrywise Gram convergence implies weak Marcinkiewicz–Zygmund constant stabilization, eventual
  positive definiteness, and optimal $\ell^2$ conditioning.
* `NumberTheory.Discrepancy.tendsto_unitCube_avg_of_isUniformlyDistributedCube`,
  `NumberTheory.Discrepancy.tendsto_unitCube_avg_haltonSeq`:
  Riemann–QMC convergence of equal-weight empirical averages for continuous functions on
  $[0, 1]^d$ along uniformly distributed sequences and Halton sequences.
* `NumberTheory.Discrepancy.IsUniformlyDistributedCube.tendsto_quadInner`,
  `NumberTheory.Discrepancy.IsUniformlyDistributedCube.tendsto_mzRelConst_zero`,
  `NumberTheory.Discrepancy.IsUniformlyDistributedCube.tendsto_l2CondNumber_massMatrix_one`,
  `NumberTheory.Discrepancy.tendsto_mzRelConst_haltonSeq_zero`,
  `NumberTheory.Discrepancy.tendsto_l2CondNumber_massMatrix_haltonSeq_one`:
  asymptotic weak Marcinkiewicz–Zygmund stability and optimal Gram conditioning for equal-weight
  uniformly distributed and Halton QMC rules.

## References

* J. Marcinkiewicz and A. Zygmund, *Mean values of trigonometrical polynomials*, Fund. Math.
  **28** (1937), 131–166.
* J. H. Halton, *On the efficiency of certain quasi-random sequences of points in evaluating
  multi-dimensional integrals*, Numer. Math. **2** (1960), 84–90, `doi:10.1007/BF01386213`.
* L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, Wiley-Interscience,
  New York, 1974, ISBN 0-471-51045-9.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional
  Conference Series in Applied Mathematics **63**, SIAM, Philadelphia, 1992,
  `doi:10.1137/1.9781611970081`.
* Congpei An, Alvise Sommariva, Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund
  constants in polynomial approximation by orthogonal bases*, arXiv:2601.04708 (2026) (source
  licensed under CC BY 4.0).

## Tags

Marcinkiewicz-Zygmund inequality, cubature stability, Gram matrix, condition number,
quasi-Monte Carlo, Halton sequence, uniform distribution
-/

public section

open MeasureTheory
open PaperLib.MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

namespace Quadrature

/-! ### 1. Asymptotic Stability for Moment-Convergent Cubature Sequences -/

section ConvergentCubature

variable {α ι : Type*} {κ : ℕ → Type*} [∀ m, Fintype (κ m)]

/-- Entrywise convergence `massMatrix (w m) (x m) Φ → 1` whenever all pairwise discrete inner
products `quadInner (w m) (x m) (Φ k) (Φ j)` converge to `δ_{jk}`. -/
theorem tendsto_massMatrix_one_of_tendsto_quadInner [DecidableEq ι]
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) (Φ : ι → α → ℝ)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0))) :
    Filter.Tendsto (fun m ↦ massMatrix (w m) (x m) Φ) Filter.atTop (nhds 1) := by
  change Filter.Tendsto (fun m (j k : ι) ↦ massMatrix (w m) (x m) Φ j k)
    Filter.atTop (nhds (fun j k : ι ↦ (1 : Matrix ι ι ℝ) j k))
  rw [tendsto_pi_nhds]; intro j
  rw [tendsto_pi_nhds]; intro k
  simpa [massMatrix_apply, Matrix.one_apply] using htend j k

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma inner_toEuclideanLin_eq_dotProduct_local
    (B : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    ⟪c, B.toEuclideanLin c⟫_ℝ = c.ofLp ⬝ᵥ (B *ᵥ c.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, _root_.dotProduct_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma mzRelConst_le_sum_abs_mzErrorMatrix {κ' : Type*} [Fintype κ']
    (w : κ' → ℝ) (x : κ' → α) (Φ : ι → α → ℝ) :
    mzRelConst w x Φ ≤ ∑ j : ι, ∑ k : ι, |mzErrorMatrix w x Φ j k| := by
  let E := mzErrorMatrix w x Φ
  -- Step 1: Bound the quadratic form `|c ⬝ᵥ (E *ᵥ c)|` on unit vectors by `∑ j, ∑ k, |E j k|`.
  have hnorm_abs (c : EuclideanSpace ℝ ι) (hc : ‖c‖ = 1) (j : ι) : |c j| ≤ 1 := by
    simpa [hc, Real.norm_eq_abs] using PiLp.norm_apply_le c j
  have hquad_le (c : EuclideanSpace ℝ ι) (hc : ‖c‖ = 1) :
      |c.ofLp ⬝ᵥ (E *ᵥ c.ofLp)| ≤ ∑ j : ι, ∑ k : ι, |E j k| := by
    have hdot : c.ofLp ⬝ᵥ (E *ᵥ c.ofLp) = ∑ j : ι, ∑ k : ι, c j * c k * E j k := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul]
    calc |c j| * |c k| * |E j k|
        ≤ 1 * 1 * |E j k| := by gcongr; exacts [hnorm_abs c hc j, hnorm_abs c hc k]
      _ = |E j k| := by ring
  -- Step 2: Evaluate at unit eigenvectors of `massMatrix w x Φ` for `mzLowerConst` and
  -- `mzUpperConst`.
  let hG := massMatrix_isHermitian w x Φ
  have hTG := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let bG := hTG.eigenvectorBasis finrank_euclideanSpace
  let iMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let iMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have heig_le (μ : ℝ) (c : EuclideanSpace ℝ ι) (hc : ‖c‖ = 1)
      (heig : (massMatrix w x Φ).toEuclideanLin c = μ • c) :
      |1 - μ| ≤ ∑ j : ι, ∑ k : ι, |E j k| := by
    have hE_eig : E.toEuclideanLin c = (1 - μ) • c := by
      apply WithLp.ofLp_injective 2
      have hG_mv : (massMatrix w x Φ) *ᵥ c.ofLp = μ • c.ofLp := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp heig
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        show E = 1 - massMatrix w x Φ from mzErrorMatrix_def w x Φ,
        Matrix.sub_mulVec, Matrix.one_mulVec, hG_mv, sub_smul, one_smul]
    have hval : c.ofLp ⬝ᵥ (E *ᵥ c.ofLp) = 1 - μ := by
      rw [← inner_toEuclideanLin_eq_dotProduct_local, hE_eig, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hc, one_pow, mul_one]
    simpa [hval] using hquad_le c hc
  rw [mzRelConst_def]
  exact max_le
    (heig_le (mzLowerConst w x Φ) (bG iMin) (bG.orthonormal.1 iMin) (by
      simp [Matrix.IsHermitian.eigenvalues₀, mzLowerConst_def, bG, iMin]))
    (heig_le (mzUpperConst w x Φ) (bG iMax) (bG.orthonormal.1 iMax) (by
      simp [Matrix.IsHermitian.eigenvalues₀, mzUpperConst_def, bG, iMax]))

/-- **Asymptotic vanishing of `mzRelConst`**: if `quadInner (w m) (x m) (Φ k) (Φ j) → δ_{jk}` for
all `j, k ∈ ι`, then `mzRelConst (w m) (x m) Φ → 0`. -/
theorem tendsto_mzRelConst_zero_of_tendsto_quadInner
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) (Φ : ι → α → ℝ)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0))) :
    Filter.Tendsto (fun m ↦ mzRelConst (w m) (x m) Φ) Filter.atTop (nhds 0) := by
  have hsum_zero : Filter.Tendsto
      (fun m ↦ ∑ j : ι, ∑ k : ι, |mzErrorMatrix (w m) (x m) Φ j k|) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _j : ι, ∑ _k : ι, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
    have hsub : Filter.Tendsto (fun m ↦ mzErrorMatrix (w m) (x m) Φ j k) Filter.atTop (nhds 0) := by
      simp_rw [mzErrorMatrix_apply]
      simpa using (tendsto_const_nhds (x := if j = k then (1 : ℝ) else 0)).sub (htend j k)
    simpa using hsub.abs
  exact squeeze_zero (fun m ↦ mzRelConst_nonneg (w m) (x m) Φ)
    (fun m ↦ mzRelConst_le_sum_abs_mzErrorMatrix (w m) (x m) Φ) hsum_zero

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private lemma tendsto_one_of_abs_one_sub_le {f r : ℕ → ℝ}
    (hle : ∀ m, |1 - f m| ≤ r m) (hr : Filter.Tendsto r Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun m ↦ |1 - f m|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun m ↦ abs_nonneg _) hle hr
  have hdiff : Filter.Tendsto (fun m ↦ 1 - f m) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hsub)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff

/-- **Asymptotic convergence `mzLowerConst → 1`** under entrywise Gram convergence. -/
theorem tendsto_mzLowerConst_one_of_tendsto_quadInner
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) (Φ : ι → α → ℝ)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0))) :
    Filter.Tendsto (fun m ↦ mzLowerConst (w m) (x m) Φ) Filter.atTop (nhds 1) :=
  tendsto_one_of_abs_one_sub_le
    (fun m ↦ (mzRelConst_def (w m) (x m) Φ) ▸
      le_max_left |1 - mzLowerConst (w m) (x m) Φ| |1 - mzUpperConst (w m) (x m) Φ|)
    (tendsto_mzRelConst_zero_of_tendsto_quadInner w x Φ htend)

/-- **Asymptotic convergence `mzUpperConst → 1`** under entrywise Gram convergence. -/
theorem tendsto_mzUpperConst_one_of_tendsto_quadInner
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) (Φ : ι → α → ℝ)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0))) :
    Filter.Tendsto (fun m ↦ mzUpperConst (w m) (x m) Φ) Filter.atTop (nhds 1) :=
  tendsto_one_of_abs_one_sub_le
    (fun m ↦ (mzRelConst_def (w m) (x m) Φ) ▸
      le_max_right |1 - mzLowerConst (w m) (x m) Φ| |1 - mzUpperConst (w m) (x m) Φ|)
    (tendsto_mzRelConst_zero_of_tendsto_quadInner w x Φ htend)

/-- **Eventual positive definiteness and arbitrary MZ tolerance**: for any `ε > 0`, eventually
`mzRelConst (w m) (x m) Φ < ε` and `(massMatrix (w m) (x m) Φ).PosDef`. -/
theorem eventually_posDef_massMatrix_of_tendsto_quadInner
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) (Φ : ι → α → ℝ)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop,
      mzRelConst (w m) (x m) Φ < ε ∧ (massMatrix (w m) (x m) Φ).PosDef := by
  have hrel := (Metric.tendsto_atTop.mp (tendsto_mzRelConst_zero_of_tendsto_quadInner w x Φ htend))
    ε hε
  have hlow := (tendsto_mzLowerConst_one_of_tendsto_quadInner w x Φ htend).eventually
    (Ioi_mem_nhds zero_lt_one)
  filter_upwards [Filter.eventually_atTop.mpr hrel, hlow] with m hm_rel hm_low
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mzRelConst_nonneg _ _ _)] at hm_rel
  exact ⟨hm_rel, (posDef_massMatrix_iff_mzLowerConst_pos (w m) (x m) Φ).mpr hm_low⟩

/-- **Asymptotic optimal conditioning**: under entrywise Gram convergence `G_m → 1`,
`(massMatrix (w m) (x m) Φ).l2CondNumber → 1`. -/
theorem tendsto_l2CondNumber_massMatrix_one_of_tendsto_quadInner
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) (Φ : ι → α → ℝ)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0))) :
    Filter.Tendsto (fun m ↦ (massMatrix (w m) (x m) Φ).l2CondNumber) Filter.atTop (nhds 1) := by
  have hlow := tendsto_mzLowerConst_one_of_tendsto_quadInner w x Φ htend
  have hup := tendsto_mzUpperConst_one_of_tendsto_quadInner w x Φ htend
  have hdiv : Filter.Tendsto (fun m ↦ mzUpperConst (w m) (x m) Φ / mzLowerConst (w m) (x m) Φ)
      Filter.atTop (nhds 1) := by
    rw [show (fun m ↦ mzUpperConst (w m) (x m) Φ / mzLowerConst (w m) (x m) Φ) =
        (fun m ↦ mzUpperConst (w m) (x m) Φ) / (fun m ↦ mzLowerConst (w m) (x m) Φ) from rfl]
    simpa only [div_one] using hup.div hlow one_ne_zero
  have hev : (fun m ↦ mzUpperConst (w m) (x m) Φ / mzLowerConst (w m) (x m) Φ) =ᶠ[Filter.atTop]
      fun m ↦ (massMatrix (w m) (x m) Φ).l2CondNumber := by
    filter_upwards [hlow.eventually (Ioi_mem_nhds zero_lt_one)] with m hm
    exact (l2CondNumber_massMatrix_eq_div (w m) (x m) Φ hm).symm
  exact hdiv.congr' hev

end ConvergentCubature

end Quadrature

/-! ### 2. Uniformly Distributed and Halton QMC Stability on `[0, 1)^d` -/

namespace NumberTheory.Discrepancy

section CubeQMC

private lemma unitCube_subset_Icc (d : ℕ) :
    unitCube d ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
  intro x hx
  rw [mem_unitCube] at hx
  exact ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2.le⟩

private lemma isCompact_unitIcc (d : ℕ) : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := by
  have hpi : Set.Icc (0 : Fin d → ℝ) 1 = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def]
  rw [hpi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private noncomputable def gridLower {d K : ℕ} (r : Fin d → Fin K) (i : Fin d) : ℝ :=
  ((r i).val : ℝ) / (K : ℝ)

private noncomputable def gridUpper {d K : ℕ} (r : Fin d → Fin K) (i : Fin d) : ℝ :=
  (((r i).val + 1 : ℕ) : ℝ) / (K : ℝ)

private noncomputable def gridBox {d K : ℕ} (r : Fin d → Fin K) : Set (Fin d → ℝ) :=
  axisBox (gridLower r) (gridUpper r)

private lemma gridLower_mem_Icc {d K : ℕ} (hK : 0 < K) (r : Fin d → Fin K) :
    gridLower r ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (by positivity),
   fun i ↦ (div_le_one (by positivity)).mpr (by exact_mod_cast (r i).isLt.le)⟩

private lemma gridUpper_mem_Icc {d K : ℕ} (hK : 0 < K) (r : Fin d → Fin K) :
    gridUpper r ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (by positivity),
   fun i ↦ (div_le_one (by positivity)).mpr (by exact_mod_cast (r i).isLt)⟩

private lemma gridLower_le_gridUpper {d K : ℕ} (hK : 0 < K) (r : Fin d → Fin K) (i : Fin d) :
    gridLower r i ≤ gridUpper r i :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)

private lemma gridBox_subset_unitCube {d K : ℕ} (hK : 0 < K) (r : Fin d → Fin K) :
    gridBox r ⊆ unitCube d := fun z hz ↦ by
  rw [mem_unitCube]
  intro i
  have hzi := mem_axisBox.mp hz i
  exact ⟨(gridLower_mem_Icc hK r).1 i |>.trans hzi.1,
    hzi.2.trans_le ((gridUpper_mem_Icc hK r).2 i)⟩

private lemma gridBox_pairwiseDisjoint {d K : ℕ} (hK : 0 < K) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → Fin K)) (gridBox (d := d) (K := K)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  intro r _ r' _ hne
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ r' i := by
    by_contra h; push Not at h; exact hne (funext h)
  refine Set.disjoint_left.mpr fun z hzr hzr' ↦ ?_
  have hz1 := mem_axisBox.mp hzr i
  have hz2 := mem_axisBox.mp hzr' i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have hle : gridUpper r i ≤ gridLower r' i :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hKpos.le
    linarith [hz1.2, hz2.1]
  · have hle : gridUpper r' i ≤ gridLower r i :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hKpos.le
    linarith [hz1.1, hz2.2]

private lemma iUnion_gridBox_eq_unitCube {d K : ℕ} (hK : 0 < K) :
    (⋃ r ∈ (Finset.univ : Finset (Fin d → Fin K)), gridBox r) = unitCube d := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  ext z
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_const]
  refine ⟨fun ⟨r, hz⟩ ↦ gridBox_subset_unitCube hK r hz, fun hz ↦ ?_⟩
  rw [mem_unitCube] at hz
  have hfloor (i : Fin d) : ⌊z i * (K : ℝ)⌋₊ < K :=
    (Nat.floor_lt (mul_nonneg (hz i).1 hKpos.le)).mpr (by nlinarith [(hz i).2, hKpos])
  refine ⟨fun i ↦ ⟨⌊z i * (K : ℝ)⌋₊, hfloor i⟩, mem_axisBox.mpr fun i ↦ ?_⟩
  exact ⟨(div_le_iff₀ hKpos).mpr (Nat.floor_le (mul_nonneg (hz i).1 hKpos.le)),
    (lt_div_iff₀ hKpos).mpr (by exact_mod_cast Nat.lt_floor_add_one (z i * (K : ℝ)))⟩

private lemma dist_gridLower_lt_inv_of_mem_gridBox {d K : ℕ} (hK : 0 < K)
    (r : Fin d → Fin K) {z : Fin d → ℝ} (hz : z ∈ gridBox r) :
    dist z (gridLower r) < (K : ℝ)⁻¹ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine (dist_pi_lt_iff (inv_pos.mpr hKpos)).mpr fun i ↦ ?_
  have hzi := mem_axisBox.mp hz i
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzi.1)]
  have hdiff : gridUpper r i - gridLower r i = (K : ℝ)⁻¹ := by
    dsimp only [gridLower, gridUpper]
    push_cast
    field_simp [hKpos.ne']
    ring
  linarith [hzi.2]

private lemma abs_integral_unitCube_sub_riemannSum_le {d K : ℕ} (hK : 0 < K)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (Set.Icc (0 : Fin d → ℝ) 1)) {δ : ℝ}
    (hosc : ∀ (r : Fin d → Fin K) {z : Fin d → ℝ}, z ∈ gridBox r → |g z - g (gridLower r)| < δ) :
    |(∫ x in unitCube d, g x) -
        ∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r)| ≤ δ := by
  have hint_unit : IntegrableOn g (unitCube d) volume :=
    (hg.integrableOn_compact (isCompact_unitIcc d)).mono_set (unitCube_subset_Icc d)
  have hint_B (r : Fin d → Fin K) : IntegrableOn g (gridBox r) volume :=
    hint_unit.mono_set (gridBox_subset_unitCube hK r)
  have hB_disj := gridBox_pairwiseDisjoint (d := d) hK
  have hB_union := iUnion_gridBox_eq_unitCube (d := d) hK
  have hint_eq :
      ∫ x in unitCube d, g x = ∑ r : Fin d → Fin K, ∫ x in gridBox r, g x := by
    rw [← hB_union]
    exact MeasureTheory.integral_biUnion_finset Finset.univ
      (fun r _ ↦ measurableSet_axisBox _ _)
      (fun r _ r' _ hne ↦ hB_disj (Set.mem_univ r) (Set.mem_univ r') hne)
      fun r _ ↦ hint_B r
  have hB_lt (r : Fin d → Fin K) : volume (gridBox r) < ⊤ :=
    (measure_mono (gridBox_subset_unitCube hK r)).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  have hterm (r : Fin d → Fin K) :
      |(∫ x in gridBox r, g x) - g (gridLower r) * volume.real (gridBox r)| ≤
        δ * volume.real (gridBox r) := by
    have hc : IntegrableOn (fun _ : Fin d → ℝ ↦ g (gridLower r)) (gridBox r) volume :=
      integrableOn_const (hs := (hB_lt r).ne)
    rw [show g (gridLower r) * volume.real (gridBox r) = ∫ _ in gridBox r, g (gridLower r) by
        rw [setIntegral_const, smul_eq_mul, mul_comm],
      ← integral_sub (hint_B r) hc, ← Real.norm_eq_abs]
    exact MeasureTheory.norm_setIntegral_le_of_norm_le_const (hB_lt r) fun x hx ↦
      (hosc r hx).le
  have hvol_sum : ∑ r : Fin d → Fin K, volume.real (gridBox r) = 1 := by
    have hmeas : ∑ r : Fin d → Fin K, volume (gridBox r) = 1 := by
      rw [← measure_biUnion_finset (by simpa using hB_disj)
          (fun _ _ ↦ show MeasurableSet (gridBox _) from measurableSet_axisBox _ _),
        hB_union, volume_unitCube]
    change (∑ r : Fin d → Fin K, (volume (gridBox r)).toReal) = 1
    rw [← ENNReal.toReal_sum (fun r _ ↦ (hB_lt r).ne), hmeas, ENNReal.toReal_one]
  rw [hint_eq, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (by rw [← Finset.mul_sum, hvol_sum, mul_one])

private lemma abs_avg_sub_pointCountSum_le {d K M : ℕ} (hK : 0 < K) (hM : 1 ≤ M)
    {ω : ℕ → Fin d → ℝ} (hω_mem : ∀ j : ℕ, 1 ≤ j → ω j ∈ unitCube d)
    (g : (Fin d → ℝ) → ℝ) {δ : ℝ}
    (hosc : ∀ (r : Fin d → Fin K) {z : Fin d → ℝ}, z ∈ gridBox r → |g z - g (gridLower r)| < δ) :
    |(M : ℝ)⁻¹ * ∑ j : Fin M, g (ω (j.val + 1)) -
        ∑ r : Fin d → Fin K,
          g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ))| ≤ δ := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let S (r : Fin d → Fin K) : Finset (Fin M) :=
    Finset.univ.filter fun j : Fin M ↦ ω (j.val + 1) ∈ gridBox r
  have hB_disj := gridBox_pairwiseDisjoint (d := d) hK
  have hB_union := iUnion_gridBox_eq_unitCube (d := d) hK
  have hS_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin d → Fin K)) S := by
    intro r _ r' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj1 hj2
    exact Set.disjoint_left.mp (hB_disj (Set.mem_univ r) (Set.mem_univ r') hne)
      (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  have hS_biUnion : Finset.univ.biUnion S = (Finset.univ : Finset (Fin M)) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, S, Finset.mem_filter]
    have hj_mem := hω_mem (j.val + 1) (by omega)
    rw [← hB_union, Set.mem_iUnion₂] at hj_mem
    obtain ⟨r, _, hr⟩ := hj_mem
    exact ⟨r, hr⟩
  have havg_split : (M : ℝ)⁻¹ * ∑ j : Fin M, g (ω (j.val + 1)) =
      ∑ r : Fin d → Fin K, (M : ℝ)⁻¹ * ∑ j ∈ S r, g (ω (j.val + 1)) := by
    rw [← Finset.mul_sum, ← hS_biUnion, Finset.sum_biUnion (fun r _ r' _ hne ↦
      hS_disj (Set.mem_univ r) (Set.mem_univ r') hne)]
  have hmid_split :
      (∑ r : Fin d → Fin K,
          g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ))) =
        ∑ r : Fin d → Fin K, (M : ℝ)⁻¹ * ∑ _j ∈ S r, g (gridLower r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcnt : pointCount (seqPrefix ω M) (gridBox r) = (S r).card := by
      rw [pointCount_eq_card_filter]; rfl
    rw [hcnt, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [havg_split, hmid_split, ← Finset.sum_sub_distrib]
  calc |∑ r : Fin d → Fin K,
          ((M : ℝ)⁻¹ * ∑ j ∈ S r, g (ω (j.val + 1)) -
            (M : ℝ)⁻¹ * ∑ _j ∈ S r, g (gridLower r))|
      ≤ ∑ r : Fin d → Fin K,
          |(M : ℝ)⁻¹ * ∑ j ∈ S r, (g (ω (j.val + 1)) - g (gridLower r))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [← mul_sub, ← Finset.sum_sub_distrib]
    _ ≤ ∑ r : Fin d → Fin K, (M : ℝ)⁻¹ * (((S r).card : ℝ) * δ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hMpos.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMpos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ S r, |g (ω (j.val + 1)) - g (gridLower r)|
            ≤ ∑ _j ∈ S r, δ :=
              Finset.sum_le_sum fun j hj ↦ (hosc r (Finset.mem_filter.mp hj).2).le
          _ = ((S r).card : ℝ) * δ := by simp
    _ = (M : ℝ)⁻¹ * ((∑ r : Fin d → Fin K, (S r).card : ℕ) : ℝ) * δ := by
        rw [Nat.cast_sum]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = δ := by
        have hcard : ∑ r : Fin d → Fin K, (S r).card = M := by
          rw [← Finset.card_biUnion (fun r _ r' _ hne ↦
            hS_disj (Set.mem_univ r) (Set.mem_univ r') hne), hS_biUnion]
          simp
        rw [hcard, inv_mul_cancel₀ hMpos.ne', one_mul]

/-- **QMC observable convergence on `[0, 1)^d`**: for any uniformly distributed sequence `ω` in
`[0, 1]^d` with `ω_j ∈ [0, 1)^d` for `j ≥ 1`, and any function `g` continuous on `[0, 1]^d`, the
equal-weight averages `M⁻¹ * ∑ j : Fin M, g (ω (j + 1))` converge to `∫ x in unitCube d, g x`. -/
theorem tendsto_unitCube_avg_of_isUniformlyDistributedCube {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsUniformlyDistributedCube ω)
    (hω_mem : ∀ j : ℕ, 1 ≤ j → ω j ∈ unitCube d)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (Set.Icc (0 : Fin d → ℝ) 1)) :
    Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g (ω (j.val + 1)))
      Filter.atTop (nhds (∫ x in unitCube d, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose a uniform partition mesh `K ≥ 1` with box oscillation `< ε / 4`.
  have huc : UniformContinuousOn g (Set.Icc (0 : Fin d → ℝ) 1) :=
    (isCompact_unitIcc d).uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let K : ℕ := N₀ + 1
  have hK : 0 < K := Nat.succ_pos N₀
  have hinv_lt : (K : ℝ)⁻¹ < δ := by simpa [K, one_div] using hN₀
  have hosc (r : Fin d → Fin K) {z : Fin d → ℝ} (hz : z ∈ gridBox r) :
      |g z - g (gridLower r)| < ε / 4 := by
    simpa [Real.dist_eq] using hδ z (unitCube_subset_Icc d (gridBox_subset_unitCube hK r hz))
      (gridLower r) (gridLower_mem_Icc hK r)
      ((dist_gridLower_lt_inv_of_mem_gridBox hK r hz).trans hinv_lt)
  -- Step 2: Bound the integral discretization error on `[0, 1)^d` by `ε / 4`.
  have hint_err :
      |(∫ x in unitCube d, g x) -
          ∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r)| ≤ ε / 4 :=
    abs_integral_unitCube_sub_riemannSum_le hK hg hosc
  -- Step 3: Use uniform distribution of `ω` on each box `gridBox r` to bound the counting error.
  have hmid_tend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ r : Fin d → Fin K,
        g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ)))
      Filter.atTop (nhds (∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r))) := by
    refine tendsto_finsetSum _ fun r _ ↦ Filter.Tendsto.const_mul (g (gridLower r)) ?_
    exact (isUniformlyDistributedCube_iff ω).mp hω (gridLower r) (gridLower_mem_Icc hK r)
      (gridUpper r) (gridUpper_mem_Icc hK r) (gridLower_le_gridUpper hK r)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hmid_tend (ε / 4) (by positivity)
  -- Step 4: Combine empirical, counting, and integral bounds via the triangle inequality.
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_right M₀ 1).trans hM
  have hmid := hM₀ M ((le_max_left M₀ 1).trans hM)
  rw [Real.dist_eq] at hmid ⊢
  have hsum_err := abs_avg_sub_pointCountSum_le hK hM1 hω_mem g hosc
  calc |(M : ℝ)⁻¹ * ∑ j : Fin M, g (ω (j.val + 1)) - ∫ x in unitCube d, g x|
      ≤ |(M : ℝ)⁻¹ * ∑ j : Fin M, g (ω (j.val + 1)) -
            ∑ r : Fin d → Fin K,
              g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ))| +
          |∑ r : Fin d → Fin K,
              g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ)) -
            ∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r)| +
          |∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r) -
            ∫ x in unitCube d, g x| := by
        have htri1 := abs_sub_le
          ((M : ℝ)⁻¹ * ∑ j : Fin M, g (ω (j.val + 1)))
          (∑ r : Fin d → Fin K,
            g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ)))
          (∫ x in unitCube d, g x)
        have htri2 := abs_sub_le
          (∑ r : Fin d → Fin K,
            g (gridLower r) * ((pointCount (seqPrefix ω M) (gridBox r) : ℝ) / (M : ℝ)))
          (∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r))
          (∫ x in unitCube d, g x)
        linarith
    _ < ε / 4 + ε / 4 + ε / 4 := by
        have hint_err' :
            |∑ r : Fin d → Fin K, g (gridLower r) * volume.real (gridBox r) -
                ∫ x in unitCube d, g x| ≤ ε / 4 := by
          rwa [abs_sub_comm]
        linarith
    _ < ε := by linarith

/-- **Halton QMC observable convergence on `[0, 1)^d`**: for any continuous function on
`[0, 1]^d`, the `M`-point Halton averages converge to `∫ x in unitCube d, g x`. -/
theorem tendsto_unitCube_avg_haltonSeq {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : Fin d → ℝ) 1)) :
    Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, g (haltonSeq d (j.val + 1)))
      Filter.atTop (nhds (∫ x in unitCube d, g x)) :=
  tendsto_unitCube_avg_of_isUniformlyDistributedCube (isUniformlyDistributedCube_haltonSeq d)
    (fun j _ ↦ haltonSeq_mem_unitCube d j) hg

section QMCStability

variable {d : ℕ} {ω : ℕ → Fin d → ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
/-- Equal-weight QMC Gram entries converge to `δ_{jk}` for any continuous $L^2([0, 1)^d)$-
orthonormal basis along a uniformly distributed sequence `ω` in `[0, 1)^d`. -/
theorem IsUniformlyDistributedCube.tendsto_quadInner
    (hω : IsUniformlyDistributedCube ω)
    (hω_mem : ∀ j : ℕ, 1 ≤ j → ω j ∈ unitCube d)
    {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (unitCube d)) Φ) (j k : ι) :
    Filter.Tendsto
      (fun M : ℕ ↦
        Quadrature.quadInner (fun _ : Fin M ↦ (M : ℝ)⁻¹) (seqPrefix ω M) (Φ k) (Φ j))
      Filter.atTop (nhds (if j = k then 1 else 0)) := by
  have havg := tendsto_unitCube_avg_of_isUniformlyDistributedCube hω hω_mem
    ((hΦ_cont k).mul (hΦ_cont j))
  have hrew : (fun M : ℕ ↦
      Quadrature.quadInner (fun _ : Fin M ↦ (M : ℝ)⁻¹) (seqPrefix ω M) (Φ k) (Φ j)) =
      fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ l : Fin M, Φ k (ω (l.val + 1)) * Φ j (ω (l.val + 1)) := by
    ext M
    rw [Quadrature.quadInner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [seqPrefix_apply, mul_assoc]
  rw [hrew]
  simpa [hΦ.integral_mul_eq_ite k j, eq_comm] using havg

/-- Equal-weight QMC weak MZ relative constant `η_M*(Φ) → 0` for any continuous
$L^2([0, 1)^d)$-orthonormal basis along a uniformly distributed sequence in `[0, 1)^d`. -/
theorem IsUniformlyDistributedCube.tendsto_mzRelConst_zero
    (hω : IsUniformlyDistributedCube ω)
    (hω_mem : ∀ j : ℕ, 1 ≤ j → ω j ∈ unitCube d)
    {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (unitCube d)) Φ) :
    Filter.Tendsto
      (fun M : ℕ ↦ Quadrature.mzRelConst (fun _ : Fin M ↦ (M : ℝ)⁻¹) (seqPrefix ω M) Φ)
      Filter.atTop (nhds 0) :=
  Quadrature.tendsto_mzRelConst_zero_of_tendsto_quadInner _ _ Φ
    (hω.tendsto_quadInner hω_mem hΦ_cont hΦ)

/-- Equal-weight QMC Gram condition number `cond_2(G_M) → 1` for any continuous
$L^2([0, 1)^d)$-orthonormal basis along a uniformly distributed sequence in `[0, 1)^d`. -/
theorem IsUniformlyDistributedCube.tendsto_l2CondNumber_massMatrix_one
    (hω : IsUniformlyDistributedCube ω)
    (hω_mem : ∀ j : ℕ, 1 ≤ j → ω j ∈ unitCube d)
    {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (unitCube d)) Φ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (Quadrature.massMatrix (fun _ : Fin M ↦ (M : ℝ)⁻¹) (seqPrefix ω M) Φ).l2CondNumber)
      Filter.atTop (nhds 1) :=
  Quadrature.tendsto_l2CondNumber_massMatrix_one_of_tendsto_quadInner _ _ Φ
    (hω.tendsto_quadInner hω_mem hΦ_cont hΦ)

/-- **Halton QMC weak MZ stability**: `mzRelConst → 0` for the `d`-dimensional Halton sequence. -/
theorem tendsto_mzRelConst_haltonSeq_zero {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (unitCube d)) Φ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        Quadrature.mzRelConst (fun _ : Fin M ↦ (M : ℝ)⁻¹) (seqPrefix (haltonSeq d) M) Φ)
      Filter.atTop (nhds 0) :=
  (isUniformlyDistributedCube_haltonSeq d).tendsto_mzRelConst_zero
    (fun j _ ↦ haltonSeq_mem_unitCube d j) hΦ_cont hΦ

/-- **Halton QMC Gram conditioning stability**: `cond_2(G_M) → 1` for the `d`-dimensional Halton
sequence. -/
theorem tendsto_l2CondNumber_massMatrix_haltonSeq_one {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (unitCube d)) Φ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (Quadrature.massMatrix (fun _ : Fin M ↦ (M : ℝ)⁻¹)
          (seqPrefix (haltonSeq d) M) Φ).l2CondNumber)
      Filter.atTop (nhds 1) :=
  (isUniformlyDistributedCube_haltonSeq d).tendsto_l2CondNumber_massMatrix_one
    (fun j _ ↦ haltonSeq_mem_unitCube d j) hΦ_cont hΦ

end QMCStability

end CubeQMC

end NumberTheory.Discrepancy

end
