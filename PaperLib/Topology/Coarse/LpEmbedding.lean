module

public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Count

/-!
# Coarse Embeddings from $L^p(\Omega, \mu)$ into $\ell^p(\mathbb{N})$

This module proves that any locally finite pseudometric space (every closed metric ball is finite)
admitting a coarse embedding into a general $L^p(\Omega, \mu)$ space ($1 \le p < \infty$) also
admits a coarse embedding into the sequence space $\ell^p(\mathbb{N})$, combining finite-family
simple-function $\ell^p(\mathbb{N})$ approximation with a dyadic-norm partition of unity and an
$\ell^p$-direct sum.

## Main declarations

- `CoarseSpace.exists_finset_lp_approx_of_Lp_ennreal`,
  `CoarseSpace.exists_finset_lp_approx_of_Lp`: uniform $\ell^p(\mathbb{N})$ approximation of any
  finite family in $L^p(\Omega, \mu)$ ($1 \le p < \infty$) preserving norms within $\varepsilon$
  and pairwise distances within $2\varepsilon$.
- `CoarseSpace.exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall_ennreal`,
  `CoarseSpace.exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall`: global transfer of coarse
  embeddings from $L^p(\Omega, \mu)$ to $\ell^p(\mathbb{N})$ for pseudometric spaces with finite
  closed balls.
- `CoarseSpace.exists_isCoarseEmbedding_lp_of_Lp_of_properSpace_discrete`: specialization to
  discrete proper pseudometric spaces.
- `CoarseSpace.exists_isCoarseEmbedding_lp_of_Lp_of_isIsometricSMul_finite_closedBall_one`:
  specialization to groups with a left-invariant pseudometric whose closed balls at $1$ are finite.
- `CoarseSpace.exists_isCoarseEmbedding_lp_of_Lp_of_isUniformlyLocallyFinite`,
  `CoarseSpace.exists_isCoarseEmbedding_lp_of_Lp_of_hasBoundedGeometry`: specializations to
  uniformly locally finite and bounded-geometry pseudometric spaces.
- `CoarseSpace.exists_isCoarseEmbedding_int_lp`,
  `CoarseSpace.exists_discrete_metricSpace_nat_not_finite_closedBall`: coarse embedding of
  $\mathbb{Z}$ into $\ell^p(\mathbb{N})$ and an example of a discrete metric on $\mathbb{N}$
  without finite closed balls.

## References

* Jintao Deng, Geng Tian, *Higher-order derivatives and their applications to diffeomorphism
  groups*, arXiv:2610.40062 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace CoarseSpace

section FiniteApproximation

/-- Compute the $L^p$-norm of any function that factors through a finite family of simple functions
via a map vanishing at `0` in terms of the joint atoms of the family. -/
private lemma eLpNorm_toReal_rpow_eq_sum_atoms
    {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (s : E → SimpleFunc Ω ℝ) (hs : ∀ x : E, MemLp (s x) p μ)
    (c : (E → ℝ) → ℝ) (hc0 : c 0 = 0)
    (g : Ω → ℝ) (hg_meas : AEStronglyMeasurable g μ) (hg : ∀ ω, g ω = c (fun x ↦ s x ω)) :
    let P : Finset (E → ℝ) := Fintype.piFinset fun x ↦ (s x).range
    let A : (E → ℝ) → Set Ω := fun v ↦ ⋂ x : E, (s x) ⁻¹' {v x}
    (eLpNorm g p μ).toReal ^ p.toReal =
      ∑ v ∈ P.erase 0, (μ (A v)).toReal * |c v| ^ p.toReal := by
  classical
  intro P A
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hA_meas : ∀ v : E → ℝ, MeasurableSet (A v) := fun v ↦
    MeasurableSet.iInter fun x ↦ (s x).measurableSet_fiber (v x)
  have hA_disj : Pairwise (Disjoint on A) := by
    intro v w hne
    change Disjoint (A v) (A w)
    rw [Set.disjoint_left]
    intro ω hωv hωw
    apply hne
    funext x
    have hvx : s x ω = v x := by simpa [A] using Set.mem_iInter.mp hωv x
    have hwx : s x ω = w x := by simpa [A] using Set.mem_iInter.mp hωw x
    exact hvx.symm.trans hwx
  have hA_cov : (⋃ v ∈ (P : Set (E → ℝ)), A v) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion₂.mpr ⟨fun x ↦ s x ω, ?_, ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun x ↦ SimpleFunc.mem_range_self (s x) ω
    · simp [A]
  have hA_fin : ∀ v ∈ P.erase 0, μ (A v) ≠ ∞ := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := Function.ne_iff.mp hv0
    have hsub : A v ⊆ (s x) ⁻¹' {v x} := Set.iInter_subset (fun y ↦ (s y) ⁻¹' {v y}) x
    have hlt : μ ((s x) ⁻¹' {v x}) < ∞ :=
      SimpleFunc.measure_preimage_lt_top_of_memLp hp_top (s x) (hs x) (v x) hx
    exact (lt_of_le_of_lt (measure_mono hsub) hlt).ne
  have hlint : ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂μ =
      ∑ v ∈ P.erase 0, μ (A v) * ‖c v‖ₑ ^ p.toReal := by
    calc
      ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂μ
          = ∫⁻ ω in Set.univ, ‖g ω‖ₑ ^ p.toReal ∂μ := (setLIntegral_univ _).symm
      _ = ∫⁻ ω in ⋃ v ∈ (P : Set (E → ℝ)), A v, ‖g ω‖ₑ ^ p.toReal ∂μ := by rw [hA_cov]
      _ = ∑ v ∈ P, ∫⁻ ω in A v, ‖g ω‖ₑ ^ p.toReal ∂μ :=
            lintegral_biUnion_finset (fun v _ w _ hne ↦ hA_disj hne) (fun v _ ↦ hA_meas v) _
      _ = ∑ v ∈ P, μ (A v) * ‖c v‖ₑ ^ p.toReal := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hconst : Set.EqOn (fun ω ↦ ‖g ω‖ₑ ^ p.toReal)
                (fun _ ↦ ‖c v‖ₑ ^ p.toReal) (A v) := by
              intro ω hω
              dsimp only
              have hEq : (fun x ↦ s x ω) = v := by
                funext x
                simpa [A] using Set.mem_iInter.mp hω x
              rw [hg ω, hEq]
            rw [setLIntegral_congr_fun (hA_meas v) hconst, setLIntegral_const, mul_comm]
      _ = ∑ v ∈ P.erase 0, μ (A v) * ‖c v‖ₑ ^ p.toReal := by
            by_cases h0 : (0 : E → ℝ) ∈ P
            · rw [← Finset.add_sum_erase _ _ h0, hc0, eNorm_zero,
                ENNReal.zero_rpow_of_pos hp_pos, mul_zero, zero_add]
            · rw [Finset.erase_eq_of_notMem h0]
  have hterm_eq : ∀ v ∈ P.erase 0,
      μ (A v) * ‖c v‖ₑ ^ p.toReal = ENNReal.ofReal ((μ (A v)).toReal * |c v| ^ p.toReal) := by
    intro v hv
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hA_fin v hv),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hlint_real : ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂μ =
      ENNReal.ofReal (∑ v ∈ P.erase 0, (μ (A v)).toReal * |c v| ^ p.toReal) := by
    rw [hlint, ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ by positivity)]
    exact Finset.sum_congr rfl hterm_eq
  have heLp : eLpNorm g p μ =
      (ENNReal.ofReal (∑ v ∈ P.erase 0, (μ (A v)).toReal * |c v| ^ p.toReal)) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg_meas, hlint_real]
  have hsum_nonneg : 0 ≤ ∑ v ∈ P.erase 0, (μ (A v)).toReal * |c v| ^ p.toReal :=
    Finset.sum_nonneg fun v _ ↦ by positivity
  rw [heLp, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hsum_nonneg,
    ← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- **Finite-family uniform $\ell^p(\mathbb{N})$ approximation (`ℝ≥0∞` exponent)**:
for any measure space `(Ω, μ)`, `1 ≤ p < ∞`, any finite index type `E`, any family
`h : E → MeasureTheory.Lp ℝ p μ`, and any `ε > 0`, there exists `f : E → lp (fun _ : ℕ ↦ ℝ) p`
such that `|‖f x‖ - ‖h x‖| < ε` for all `x` and `|‖f x - f y‖ - ‖h x - h y‖| < 2 * ε` for all
`x, y`. -/
theorem exists_finset_lp_approx_of_Lp_ennreal
    {E Ω : Type*} [Finite E] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ∞)
    (h : E → Lp ℝ p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → lp (fun _ : ℕ ↦ ℝ) p,
      (∀ x : E, |‖f x‖ - ‖h x‖| < ε) ∧
      (∀ x y : E, |‖f x - f y‖ - ‖h x - h y‖| < 2 * ε) := by
  classical
  cases nonempty_fintype E
  have _ : Fact (1 ≤ p) := ⟨hp₁⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have happrox : ∀ x : E, ∃ s : Lp.simpleFunc ℝ p μ, ‖(s : Lp ℝ p μ) - h x‖ < ε := fun x ↦ by
    have hd := Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) hp_top
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.mp (hd (h x)) ε hε
    exact ⟨s, by rwa [dist_comm, dist_eq_norm] at hs⟩
  choose s_lp hs_dist using happrox
  let s : E → SimpleFunc Ω ℝ := fun x ↦ Lp.simpleFunc.toSimpleFunc (s_lp x)
  have hs_memLp : ∀ x : E, MemLp (s x) p μ := fun x ↦ Lp.simpleFunc.memLp (s_lp x)
  let P : Finset (E → ℝ) := Fintype.piFinset fun x ↦ (s x).range
  let A : (E → ℝ) → Set Ω := fun v ↦ ⋂ x : E, (s x) ⁻¹' {v x}
  let Q : Finset (E → ℝ) := P.erase 0
  let e : Fin Q.card ≃ Q := (Finset.equivFin Q).symm
  let w : (E → ℝ) → ℝ := fun v ↦ (μ (A v)).toReal ^ (1 / p.toReal)
  let raw : E → ℕ → ℝ := fun x n ↦
    if hn : n < Q.card then w (e ⟨n, hn⟩).val * (e ⟨n, hn⟩).val x else 0
  have hmem : ∀ x : E, Memℓp (raw x) p := fun x ↦ by
    rw [memℓp_gen_iff hp_pos]
    refine summable_of_ne_finset_zero (s := Finset.range Q.card) fun n hn ↦ ?_
    have hge : ¬ n < Q.card := by simpa [Finset.mem_range] using hn
    simp [raw, hge, Real.zero_rpow hp_pos.ne']
  let f : E → lp (fun _ : ℕ ↦ ℝ) p := fun x ↦ ⟨raw x, hmem x⟩
  have hsum_raw : ∀ (c : (E → ℝ) → ℝ) (g : ℕ → ℝ),
      (∀ n, g n = if hn : n < Q.card then w (e ⟨n, hn⟩).val * c (e ⟨n, hn⟩).val else 0) →
      ∑' n : ℕ, ‖g n‖ ^ p.toReal = ∑ v ∈ Q, (μ (A v)).toReal * |c v| ^ p.toReal := by
    intro c g hg
    rw [tsum_eq_sum (s := Finset.range Q.card) (fun n hn ↦ by
      have hge : ¬ n < Q.card := by simpa [Finset.mem_range] using hn
      simp [hg n, hge, Real.zero_rpow hp_pos.ne'])]
    calc
      ∑ n ∈ Finset.range Q.card, ‖g n‖ ^ p.toReal
          = ∑ i : Fin Q.card, ‖g i.val‖ ^ p.toReal := (Fin.sum_univ_eq_sum_range _ Q.card).symm
      _ = ∑ i : Fin Q.card, (μ (A (e i).val)).toReal * |c (e i).val| ^ p.toReal := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hg i.val, dite_eq_left i.isLt, Real.norm_eq_abs, abs_mul,
              Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
              abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
              ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne',
              Real.rpow_one]
      _ = ∑ v : Q, (μ (A v.val)).toReal * |c v.val| ^ p.toReal :=
            Equiv.sum_comp e (fun v : Q ↦ (μ (A v.val)).toReal * |c v.val| ^ p.toReal)
      _ = ∑ v ∈ Q, (μ (A v)).toReal * |c v| ^ p.toReal :=
            Finset.sum_coe_sort Q (fun v ↦ (μ (A v)).toReal * |c v| ^ p.toReal)
  have hnorm_eq : ∀ x : E, ‖f x‖ = ‖(s_lp x : Lp ℝ p μ)‖ := fun x ↦ by
    refine Real.rpow_left_injOn hp_pos.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum hp_pos (f x), hsum_raw (fun v ↦ v x) (f x) (fun _ ↦ rfl)]
    have heq := eLpNorm_toReal_rpow_eq_sum_atoms hp0 hp_top s hs_memLp
      (fun v ↦ v x) rfl (s x) (s x).aestronglyMeasurable (fun _ ↦ rfl)
    rw [← heq, Lp.norm_def, eLpNorm_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun (s_lp x)).symm]
  have hsub_eq : ∀ x y : E,
      ‖f x - f y‖ = ‖(s_lp x : Lp ℝ p μ) - (s_lp y : Lp ℝ p μ)‖ := fun x y ↦ by
    refine Real.rpow_left_injOn hp_pos.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum hp_pos (f x - f y)]
    have hg : ∀ n : ℕ, (⇑(f x - f y)) n = if hn : n < Q.card then
        w (e ⟨n, hn⟩).val * ((e ⟨n, hn⟩).val x - (e ⟨n, hn⟩).val y) else 0 := by
      intro n
      change raw x n - raw y n = _
      by_cases hn : n < Q.card <;> simp [raw, hn, mul_sub]
    rw [hsum_raw (fun v ↦ v x - v y) ⇑(f x - f y) hg]
    have heq := eLpNorm_toReal_rpow_eq_sum_atoms hp0 hp_top s hs_memLp
      (fun v ↦ v x - v y) (by simp) (fun ω ↦ s x ω - s y ω)
      ((s x).aestronglyMeasurable.sub (s y).aestronglyMeasurable) (fun _ ↦ rfl)
    rw [← heq, Lp.norm_def]
    have hae : (fun ω ↦ s x ω - s y ω) =ᵐ[μ] ⇑((s_lp x : Lp ℝ p μ) - (s_lp y : Lp ℝ p μ)) := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (s_lp x),
        Lp.simpleFunc.toSimpleFunc_eq_toFun (s_lp y),
        Lp.coeFn_sub (s_lp x : Lp ℝ p μ) (s_lp y : Lp ℝ p μ)] with ω hωx hωy hωsub
      rw [hωsub, Pi.sub_apply, hωx, hωy]
    rw [eLpNorm_congr_ae hae]
  refine ⟨f, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hnorm_eq x]
    exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (hs_dist x)
  · rw [hsub_eq x y]
    have htri : |‖(s_lp x : Lp ℝ p μ) - (s_lp y : Lp ℝ p μ)‖ - ‖h x - h y‖| ≤
        ‖(s_lp x : Lp ℝ p μ) - h x‖ + ‖(s_lp y : Lp ℝ p μ) - h y‖ := by
      calc
        |‖(s_lp x : Lp ℝ p μ) - (s_lp y : Lp ℝ p μ)‖ - ‖h x - h y‖|
            ≤ ‖((s_lp x : Lp ℝ p μ) - (s_lp y : Lp ℝ p μ)) - (h x - h y)‖ :=
              abs_norm_sub_norm_le _ _
        _ = ‖((s_lp x : Lp ℝ p μ) - h x) - ((s_lp y : Lp ℝ p μ) - h y)‖ := by abel_nf
        _ ≤ ‖(s_lp x : Lp ℝ p μ) - h x‖ + ‖(s_lp y : Lp ℝ p μ) - h y‖ := norm_sub_le _ _
    linarith [hs_dist x, hs_dist y]

/-- **Finite-family uniform $\ell^p(\mathbb{N})$ approximation (`ℝ` exponent `1 ≤ p`)**:
for any measure space `(Ω, μ)`, `p : ℝ` with `1 ≤ p`, any finite index type `E`, any family
`h : E → MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ`, and any `ε > 0`, there exists
`f : E → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)` such that `|‖f x‖ - ‖h x‖| < ε` for all `x` and
`|‖f x - f y‖ - ‖h x - h y‖| < 2 * ε` for all `x, y`. -/
theorem exists_finset_lp_approx_of_Lp
    {E Ω : Type*} [Finite E] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p)
    (h : E → Lp ℝ (ENNReal.ofReal p) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      (∀ x : E, |‖f x‖ - ‖h x‖| < ε) ∧
      (∀ x y : E, |‖f x - f y‖ - ‖h x - h y‖| < 2 * ε) :=
  exists_finset_lp_approx_of_Lp_ennreal (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_ne_top h hε

end FiniteApproximation

section DyadicPartition

/-- Dyadic shell condition on `t : ℝ`: `t ≤ 4` for `k = 0`, and `2 ^ k ≤ t ≤ 2 ^ (k + 2)` for
`k ≥ 1`. -/
private def inDyadicShell : ℕ → ℝ → Prop
  | 0, t => t ≤ 4
  | k + 1, t => (2 : ℝ) ^ (k + 1) ≤ t ∧ t ≤ (2 : ℝ) ^ (k + 3)

private lemma inDyadicShell_le {k : ℕ} {t : ℝ} (h : inDyadicShell k t) :
    t ≤ 4 * (2 : ℝ) ^ k := by
  cases k with
  | zero => simpa [inDyadicShell] using h
  | succ m =>
    have h2 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
    linarith [h.2]

/-- Dyadic tent partition of unity on `[0, ∞)`: `1` on `[0, 2]`, linearly descending on `[2, 4]`
for `k = 0`; linearly ascending on `[2^k, 2^(k+1)]` and descending on `[2^(k+1), 2^(k+2)]` for
`k ≥ 1`. -/
private noncomputable def dyadicTent : ℕ → ℝ → ℝ
  | 0, t => max 0 (min 1 ((4 - t) / 2))
  | k + 1, t =>
    max 0 (min ((t - (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))
      (((2 : ℝ) ^ (k + 3) - t) / (2 : ℝ) ^ (k + 2)))

private lemma dyadicTent_nonneg (k : ℕ) (t : ℝ) : 0 ≤ dyadicTent k t := by
  cases k <;> exact le_max_left _ _

private lemma dyadicTent_le_one (k : ℕ) (t : ℝ) : dyadicTent k t ≤ 1 := by
  cases k with
  | zero =>
    exact max_le zero_le_one (min_le_left _ _)
  | succ m =>
    refine max_le zero_le_one ?_
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    by_cases ht : t ≤ (2 : ℝ) ^ (m + 2)
    · refine (min_le_left _ _).trans ?_
      rw [div_le_one hpow]
      have : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
      linarith
    · refine (min_le_right _ _).trans ?_
      rw [div_le_one hpow2]
      have : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by ring
      linarith

private lemma inDyadicShell_of_dyadicTent_ne_zero {k : ℕ} {t : ℝ} (h : dyadicTent k t ≠ 0) :
    inDyadicShell k t := by
  have hpos : 0 < dyadicTent k t := lt_of_le_of_ne (dyadicTent_nonneg k t) h.symm
  cases k with
  | zero =>
    simp only [dyadicTent, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff] at hpos
    change t ≤ 4
    linarith [hpos.2]
  | succ m =>
    simp only [dyadicTent, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff] at hpos
    have h1 : 0 < t - (2 : ℝ) ^ (m + 1) := (div_pos_iff_of_pos_right (by positivity)).mp hpos.1
    have h2 : 0 < (2 : ℝ) ^ (m + 3) - t := (div_pos_iff_of_pos_right (by positivity)).mp hpos.2
    exact ⟨by linarith, by linarith⟩

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact (by linarith : b ≤ b - a).trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
    exact (by linarith : a ≤ a - b).trans (le_abs_self _)
  · rw [max_eq_right ha, max_eq_right hb]

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have hac := abs_le.mp (le_max_left |a - c| |b - d|)
  have hbd := abs_le.mp (le_max_right |a - c| |b - d|)
  constructor
  · have h1 : min c d ≤ a + max |a - c| |b - d| := (min_le_left c d).trans (by linarith)
    have h2 : min c d ≤ b + max |a - c| |b - d| := (min_le_right c d).trans (by linarith)
    have hmin : min c d ≤ min a b + max |a - c| |b - d| := by
      simpa only [min_add_add_right] using le_min h1 h2
    linarith
  · have h1 : min a b ≤ c + max |a - c| |b - d| := (min_le_left a b).trans (by linarith)
    have h2 : min a b ≤ d + max |a - c| |b - d| := (min_le_right a b).trans (by linarith)
    have hmin : min a b ≤ min c d + max |a - c| |b - d| := by
      simpa only [min_add_add_right] using le_min h1 h2
    linarith

private lemma abs_dyadicTent_sub_le (k : ℕ) (t s : ℝ) :
    |dyadicTent k t - dyadicTent k s| ≤ |t - s| / (2 : ℝ) ^ k := by
  cases k with
  | zero =>
    calc
      |dyadicTent 0 t - dyadicTent 0 s|
          ≤ |min 1 ((4 - t) / 2) - min 1 ((4 - s) / 2)| := abs_max_zero_sub_le _ _
      _ ≤ max |(1 : ℝ) - 1| |(4 - t) / 2 - (4 - s) / 2| := abs_min_sub_min_le _ _ _ _
      _ = |t - s| / 2 := by
            rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
              show (4 - t) / 2 - (4 - s) / 2 = -(t - s) / 2 by ring,
              abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |t - s| / (2 : ℝ) ^ 0 := by
            rw [pow_zero, div_one]; linarith [abs_nonneg (t - s)]
  | succ m =>
    have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    have h1 : |(t - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) -
        (s - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1)| = |t - s| / (2 : ℝ) ^ (m + 1) := by
      rw [← sub_div, show t - (2 : ℝ) ^ (m + 1) - (s - (2 : ℝ) ^ (m + 1)) = t - s by ring,
        abs_div, abs_of_pos hpow1]
    have h2 : |((2 : ℝ) ^ (m + 3) - t) / (2 : ℝ) ^ (m + 2) -
        ((2 : ℝ) ^ (m + 3) - s) / (2 : ℝ) ^ (m + 2)| = |t - s| / (2 : ℝ) ^ (m + 2) := by
      rw [← sub_div, show (2 : ℝ) ^ (m + 3) - t - ((2 : ℝ) ^ (m + 3) - s) = -(t - s) by ring,
        abs_div, abs_neg, abs_of_pos hpow2]
    have hle : |t - s| / (2 : ℝ) ^ (m + 2) ≤ |t - s| / (2 : ℝ) ^ (m + 1) := by
      exact div_le_div_of_nonneg_left (abs_nonneg _) hpow1
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    calc
      |dyadicTent (m + 1) t - dyadicTent (m + 1) s|
          ≤ max |(t - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) -
              (s - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1)|
            |((2 : ℝ) ^ (m + 3) - t) / (2 : ℝ) ^ (m + 2) -
              ((2 : ℝ) ^ (m + 3) - s) / (2 : ℝ) ^ (m + 2)| :=
            (abs_max_zero_sub_le _ _).trans (abs_min_sub_min_le _ _ _ _)
      _ = max (|t - s| / (2 : ℝ) ^ (m + 1)) (|t - s| / (2 : ℝ) ^ (m + 2)) := by rw [h1, h2]
      _ = |t - s| / (2 : ℝ) ^ (m + 1) := max_eq_left hle

private lemma dyadicTent_eq_zero_of_ge_pow_succ_two {k : ℕ} {t : ℝ}
    (ht : (2 : ℝ) ^ (k + 2) ≤ t) : dyadicTent k t = 0 := by
  cases k with
  | zero =>
    have h4 : (4 : ℝ) ≤ t := by norm_num at ht; linarith
    simp only [dyadicTent, max_eq_left_iff]
    exact (min_le_right _ _).trans (by linarith)
  | succ m =>
    simp only [dyadicTent, max_eq_left_iff]
    refine (min_le_right _ _).trans ?_
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma dyadicTent_eq_zero_of_le_pow {k : ℕ} {t : ℝ} (hk : 1 ≤ k)
    (ht : t ≤ (2 : ℝ) ^ k) : dyadicTent k t = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [dyadicTent, max_eq_left_iff]
    refine (min_le_left _ _).trans ?_
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma exists_dyadicTent_support {t : ℝ} (_ht : 0 ≤ t) :
    ∃ m : ℕ, (∀ k : ℕ, k ≠ m → k ≠ m + 1 → dyadicTent k t = 0) ∧
      dyadicTent m t + dyadicTent (m + 1) t = 1 := by
  by_cases h2 : t ≤ 2
  · refine ⟨0, fun k hk0 hk1 ↦ dyadicTent_eq_zero_of_le_pow (by omega) ?_, ?_⟩
    · exact h2.trans (by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        simpa using this)
    · have h0 : dyadicTent 0 t = 1 := by
        simp only [dyadicTent]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have h1 : dyadicTent 1 t = 0 := dyadicTent_eq_zero_of_le_pow le_rfl (by simpa using h2)
      rw [h0, h1, add_zero]
  · push Not at h2
    have hex : ∃ n : ℕ, t < (2 : ℝ) ^ (n + 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt t
      refine ⟨N, hN.trans ?_⟩
      have hnat : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      have hpow : (2 : ℝ) ^ N < (2 : ℝ) ^ (N + 1) := by
        have : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [pow_succ]; linarith
      linarith
    have hr_lt : t < (2 : ℝ) ^ (Nat.find hex + 1) := Nat.find_spec hex
    have hr_ne : Nat.find hex ≠ 0 := by
      intro hr0
      rw [hr0] at hr_lt
      norm_num at hr_lt
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
    have hm_le : (2 : ℝ) ^ (m + 1) ≤ t := by
      have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
      rw [not_lt] at hmin
      exact hmin
    have hm_lt : t < (2 : ℝ) ^ (m + 2) := by rwa [hm_eq] at hr_lt
    refine ⟨m, fun k hkm hkm1 ↦ ?_, ?_⟩
    · by_cases hlt : k < m
      · refine dyadicTent_eq_zero_of_ge_pow_succ_two ?_
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans hm_le
      · refine dyadicTent_eq_zero_of_le_pow (by omega) ?_
        exact hm_lt.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    · have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      have hleft : dyadicTent m t = ((2 : ℝ) ^ (m + 2) - t) / (2 : ℝ) ^ (m + 1) := by
        cases m with
        | zero =>
          simp only [dyadicTent]
          have h4 : ((4 : ℝ) - t) / 2 ≤ 1 := by norm_num at hm_le; linarith
          have h0 : 0 ≤ ((4 : ℝ) - t) / 2 := by norm_num at hm_lt; linarith
          rw [min_eq_right h4, max_eq_right h0]
          norm_num
        | succ m' =>
          simp only [dyadicTent]
          have h1 : (2 : ℝ) ^ (m' + 3) = 4 * (2 : ℝ) ^ (m' + 1) := by ring
          have h2' : (2 : ℝ) ^ (m' + 2) = 2 * (2 : ℝ) ^ (m' + 1) := by ring
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) := by positivity
          have hA : ((2 : ℝ) ^ (m' + 3) - t) / (2 : ℝ) ^ (m' + 2) ≤
              (t - (2 : ℝ) ^ (m' + 1)) / (2 : ℝ) ^ (m' + 1) := by
            have h3 : ((2 : ℝ) ^ (m' + 3) - t) / (2 : ℝ) ^ (m' + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have h4 : 1 ≤ (t - (2 : ℝ) ^ (m' + 1)) / (2 : ℝ) ^ (m' + 1) := by
              rw [le_div_iff₀ hpos]; linarith
            exact h3.trans h4
          have hB : 0 ≤ ((2 : ℝ) ^ (m' + 3) - t) / (2 : ℝ) ^ (m' + 2) :=
            div_nonneg (by linarith) (by positivity)
          rw [min_eq_right hA, max_eq_right hB]
      have hright : dyadicTent (m + 1) t = (t - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) := by
        simp only [dyadicTent]
        have h1 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
        have h2' : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
        have hA : (t - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) ≤
            ((2 : ℝ) ^ (m + 3) - t) / (2 : ℝ) ^ (m + 2) := by
          have h3 : (t - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) ≤ 1 := by
            rw [div_le_one hpow1]; linarith
          have h4 : 1 ≤ ((2 : ℝ) ^ (m + 3) - t) / (2 : ℝ) ^ (m + 2) := by
            rw [le_div_iff₀ hpow2]; linarith
          exact h3.trans h4
        have hB : 0 ≤ (t - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) :=
          div_nonneg (by linarith) hpow1.le
        rw [min_eq_left hA, max_eq_right hB]
      rw [hleft, hright, ← add_div,
        show (2 : ℝ) ^ (m + 2) - t + (t - (2 : ℝ) ^ (m + 1)) = (2 : ℝ) ^ (m + 1) by ring,
        div_self hpow1.ne']

private lemma exists_half_le_dyadicTent {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, (1 / 2 : ℝ) ≤ dyadicTent k t := by
  obtain ⟨m, -, hsum⟩ := exists_dyadicTent_support ht
  by_cases hm : (1 / 2 : ℝ) ≤ dyadicTent m t
  · exact ⟨m, hm⟩
  · exact ⟨m + 1, by linarith⟩

private lemma inDyadicShell_of_half_le_dyadicTent {k : ℕ} {t s D : ℝ}
    (_ht : 0 ≤ t) (hD : D ≤ t + s) (hhalf : (1 / 2 : ℝ) ≤ dyadicTent k s)
    (hclose : |t - s| < (1 / 32) * D) : inDyadicShell k t := by
  have habs := abs_lt.mp hclose
  cases k with
  | zero =>
    have hmin : (1 / 2 : ℝ) ≤ min 1 ((4 - s) / 2) := by
      rcases le_max_iff.mp hhalf with h0 | h1
      · linarith
      · exact h1
    have hs3 : s ≤ 3 := by linarith [min_le_right 1 ((4 - s) / 2)]
    change t ≤ 4
    by_contra! ht4
    linarith
  | succ m =>
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hmin : (1 / 2 : ℝ) ≤ min ((s - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1))
        (((2 : ℝ) ^ (m + 3) - s) / (2 : ℝ) ^ (m + 2)) := by
      rcases le_max_iff.mp hhalf with h0 | h1
      · linarith
      · exact h1
    have hs_lo : (3 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) ≤ s := by
      have h1 : (1 / 2 : ℝ) ≤ (s - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) :=
        hmin.trans (min_le_left _ _)
      rw [le_div_iff₀ hpow] at h1
      linarith
    have hs_hi : s ≤ 3 * (2 : ℝ) ^ (m + 1) := by
      have h2 : (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (m + 3) - s) / (2 : ℝ) ^ (m + 2) :=
        hmin.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 2))] at h2
      have h3 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
      have h4 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
      linarith
    refine ⟨?_, ?_⟩
    · by_contra! ht_lo
      linarith
    · by_contra! ht_hi
      have h3 : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
      linarith

/-- For `1 ≤ r` and nonnegative terms over a `Finset`, `∑ a_i ^ r ≤ (∑ a_i) ^ r`. -/
private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rcases hS.eq_or_lt with hS0 | hSpos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0.symm i hi
    rw [← hS0, Real.zero_rpow (by linarith)]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow (by linarith)]).le
  · have hdiv : ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r ≤ 1 := by
      calc
        ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r
            ≤ ∑ i ∈ s, a i / ∑ j ∈ s, a j := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have h0 : 0 ≤ a i / ∑ j ∈ s, a j := div_nonneg (ha i hi) hSpos.le
              have h1 : a i / ∑ j ∈ s, a j ≤ 1 := by
                rw [div_le_one hSpos]
                exact Finset.single_le_sum ha hi
              rcases h0.eq_or_lt with h0' | hpos
              · rw [← h0', Real.zero_rpow (by linarith)]
              · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hr
        _ = (∑ i ∈ s, a i) / ∑ j ∈ s, a j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hSpos.ne'
    have hrpow_pos : 0 < (∑ j ∈ s, a j) ^ r := Real.rpow_pos_of_pos hSpos r
    have hmul : ∑ i ∈ s, a i ^ r = (∑ j ∈ s, a j) ^ r * ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (ha i hi) hSpos.le, mul_div_cancel₀ _ hrpow_pos.ne']
    rw [hmul]
    exact mul_le_of_le_one_right hrpow_pos.le hdiv

/-- Assemble a scalar coordinate `a : ℝ` (at index `0`) and a finitely supported family
`v : ℕ → lp (fun _ : ℕ ↦ ℝ) p` (at indices `n + 1` via `Nat.pairEquiv.symm`) into a single
element of `lp (fun _ : ℕ ↦ ℝ) p`. -/
private noncomputable def lpDirectSum (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (a : ℝ) (v : ℕ → lp (fun _ : ℕ ↦ ℝ) p) (S : Finset ℕ) (hS : ∀ k ∉ S, v k = 0) :
    lp (fun _ : ℕ ↦ ℝ) p :=
  let raw : ℕ → ℝ := fun
    | 0 => a
    | n + 1 => v (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h1 : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖v k n‖ ^ p.toReal := fun k ↦
    (lp.memℓp (v k)).summable hp_pos
  have h2 : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖v k n‖ ^ p.toReal := by
    refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
    simp [hS k hk, Real.zero_rpow hp_pos.ne']
  have hsum_prod : Summable fun q : ℕ × ℕ ↦ ‖v q.1 q.2‖ ^ p.toReal :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨h1, h2⟩
  have hsum_shift : Summable fun n : ℕ ↦ ‖raw (n + 1)‖ ^ p.toReal :=
    (Equiv.summable_iff Nat.pairEquiv.symm).mpr hsum_prod
  have hmem : Memℓp raw p := (memℓp_gen_iff hp_pos).mpr ((summable_nat_add_iff 1).mp hsum_shift)
  ⟨raw, hmem⟩

private lemma lpDirectSum_sub_norm_rpow
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) :
    ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ ^ p.toReal =
      |a - b| ^ p.toReal + ∑ k ∈ S ∪ T, ‖v k - w k‖ ^ p.toReal := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h0 : (lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT) 0 = a - b :=
    rfl
  have hsucc : ∀ n : ℕ,
      (lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT) (n + 1) =
        (v (Nat.pairEquiv.symm n).1 - w (Nat.pairEquiv.symm n).1) (Nat.pairEquiv.symm n).2 :=
    fun _ ↦ rfl
  have h1 : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖(v k - w k) n‖ ^ p.toReal := fun k ↦
    (lp.memℓp (v k - w k)).summable hp_pos
  have h2 : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖(v k - w k) n‖ ^ p.toReal := by
    refine summable_of_ne_finset_zero (s := S ∪ T) fun k hk ↦ ?_
    have hkS : k ∉ S := fun h ↦ hk (Finset.mem_union_left _ h)
    have hkT : k ∉ T := fun h ↦ hk (Finset.mem_union_right _ h)
    simp [hS k hkS, hT k hkT, Real.zero_rpow hp_pos.ne']
  have hprod : Summable fun q : ℕ × ℕ ↦ ‖(v q.1 - w q.1) q.2‖ ^ p.toReal :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨h1, h2⟩
  have hsumm : Summable fun i : ℕ ↦
      ‖(lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT) i‖ ^ p.toReal :=
    (lp.memℓp _).summable hp_pos
  rw [lp.norm_rpow_eq_tsum hp_pos]
  calc
    ∑' i : ℕ, ‖(lpDirectSum p hp0 hp_top a v S hS -
        lpDirectSum p hp0 hp_top b w T hT) i‖ ^ p.toReal
        = ‖(lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT) 0‖ ^ p.toReal +
            ∑' n : ℕ, ‖(lpDirectSum p hp0 hp_top a v S hS -
              lpDirectSum p hp0 hp_top b w T hT) (n + 1)‖ ^ p.toReal :=
          hsumm.tsum_eq_zero_add
    _ = |a - b| ^ p.toReal +
          ∑' n : ℕ, ‖(v (Nat.pairEquiv.symm n).1 - w (Nat.pairEquiv.symm n).1)
            (Nat.pairEquiv.symm n).2‖ ^ p.toReal := by
          rw [h0, Real.norm_eq_abs]; simp_rw [hsucc]
    _ = |a - b| ^ p.toReal + ∑' q : ℕ × ℕ, ‖(v q.1 - w q.1) q.2‖ ^ p.toReal := by
          congr 1
          exact Equiv.tsum_eq Nat.pairEquiv.symm (fun q : ℕ × ℕ ↦ ‖(v q.1 - w q.1) q.2‖ ^ p.toReal)
    _ = |a - b| ^ p.toReal + ∑' k : ℕ, ∑' n : ℕ, ‖(v k - w k) n‖ ^ p.toReal := by
          rw [hprod.tsum_prod' h1]
    _ = |a - b| ^ p.toReal + ∑' k : ℕ, ‖v k - w k‖ ^ p.toReal := by
          congr 2; ext k; exact (lp.norm_rpow_eq_tsum hp_pos (v k - w k)).symm
    _ = |a - b| ^ p.toReal + ∑ k ∈ S ∪ T, ‖v k - w k‖ ^ p.toReal := by
          congr 1
          refine tsum_eq_sum fun k hk ↦ ?_
          have hkS : k ∉ S := fun h ↦ hk (Finset.mem_union_left _ h)
          have hkT : k ∉ T := fun h ↦ hk (Finset.mem_union_right _ h)
          simp [hS k hkS, hT k hkT, Real.zero_rpow hp_pos.ne']

private lemma abs_sub_le_norm_lpDirectSum_sub
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) :
    |a - b| ≤ ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [← Real.rpow_le_rpow_iff (abs_nonneg _) (lp.norm_nonneg' _) hp_pos,
    lpDirectSum_sub_norm_rpow hp0 hp_top hS hT]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (lp.norm_nonneg' _) _)

private lemma norm_block_le_norm_lpDirectSum_sub
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) (k : ℕ) :
    ‖v k - w k‖ ≤ ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  by_cases hk : k ∈ S ∪ T
  · rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (lp.norm_nonneg' _) hp_pos,
      lpDirectSum_sub_norm_rpow hp0 hp_top hS hT]
    exact le_add_of_nonneg_of_le (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.single_le_sum (f := fun j ↦ ‖v j - w j‖ ^ p.toReal)
        (fun j _ ↦ Real.rpow_nonneg (lp.norm_nonneg' _) _) hk)
  · have hkS : k ∉ S := fun h ↦ hk (Finset.mem_union_left _ h)
    have hkT : k ∉ T := fun h ↦ hk (Finset.mem_union_right _ h)
    simp [hS k hkS, hT k hkT, lp.norm_nonneg']

private lemma norm_lpDirectSum_sub_le
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) :
    ‖lpDirectSum p (zero_lt_one.trans_le hp₁).ne' hp_top a v S hS -
      lpDirectSum p (zero_lt_one.trans_le hp₁).ne' hp_top b w T hT‖ ≤
      |a - b| + ∑ k ∈ S ∪ T, ‖v k - w k‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp₁
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1
  let U : Finset (Option ℕ) := insert none ((S ∪ T).image some)
  let c : Option ℕ → ℝ := fun q ↦ match q with
    | none => |a - b|
    | some k => ‖v k - w k‖
  have hc_nonneg : ∀ q ∈ U, 0 ≤ c q := fun q _ ↦ by
    cases q with
    | none => exact abs_nonneg _
    | some k => exact lp.norm_nonneg' _
  have hsum_c : ∑ q ∈ U, c q = |a - b| + ∑ k ∈ S ∪ T, ‖v k - w k‖ := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
  have hsum_cr : ∑ q ∈ U, c q ^ p.toReal =
      |a - b| ^ p.toReal + ∑ k ∈ S ∪ T, ‖v k - w k‖ ^ p.toReal := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)]
  rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _)
    (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ lp.norm_nonneg' _)) hp_pos,
    lpDirectSum_sub_norm_rpow hp0 hp_top hS hT, ← hsum_cr, ← hsum_c]
  exact sum_rpow_le_rpow_sum U hc_nonneg hp_ge1

end DyadicPartition

section GlobalCoarseEmbedding

/-- **Global coarse embedding $L^p(\Omega, \mu) \to \ell^p(\mathbb{N})$ (`ℝ≥0∞` exponent)**:
if `X` is a pseudometric space whose closed balls are all finite and `X` admits a coarse embedding
into `MeasureTheory.Lp ℝ p μ` (`1 ≤ p < ∞`), then `X` admits a coarse embedding into
`lp (fun _ : ℕ ↦ ℝ) p`. -/
theorem exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall_ennreal
    {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hfin : ∀ (x : X) (R : ℝ), (Metric.closedBall x R).Finite)
    {h : X → Lp ℝ p μ}
    (hh : @IsCoarseEmbedding X (Lp ℝ p μ) (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) h) :
    ∃ F : X → lp (fun _ : ℕ ↦ ℝ) p,
      @IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) p)
        (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) F := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · refine ⟨IsEmpty.elim hEmpty, isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
      ⟨id, id, monotone_id, monotone_id, tendsto_id, fun x ↦ IsEmpty.elim hEmpty x⟩⟩
  obtain ⟨x₀⟩ := hne
  have hp₁ : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  obtain ⟨ρ₁, ρ₂, hρ₁_mono, hρ₂_mono, hρ₁_top, hbd⟩ :=
    isCoarseEmbedding_ofPseudoMetricSpace_iff.mp hh
  let h' : X → Lp ℝ p μ := fun x ↦ h x - h x₀
  have hh'_sub : ∀ x y : X, h' x - h' y = h x - h y := fun x y ↦ by dsimp [h']; abel
  have hbd' : ∀ x y : X,
      ρ₁ (dist x y) ≤ ‖h' x - h' y‖ ∧ ‖h' x - h' y‖ ≤ ρ₂ (dist x y) := fun x y ↦ by
    simpa only [dist_eq_norm, hh'_sub x y] using hbd x y
  let N : X → ℝ := fun x ↦ ‖h' x‖
  have hN_nonneg : ∀ x : X, 0 ≤ N x := fun x ↦ norm_nonneg _
  have hN_lip : ∀ x y : X, |N x - N y| ≤ ‖h' x - h' y‖ := fun x y ↦ abs_norm_sub_norm_le _ _
  let A : ℕ → Set X := fun k ↦ {x : X | inDyadicShell k (N x)}
  have hA_fin : ∀ k : ℕ, (A k).Finite := fun k ↦ by
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (Filter.tendsto_atTop.mp hρ₁_top (4 * (2 : ℝ) ^ k + 1))
    refine (hfin x₀ R).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall]
    by_contra! hgt
    have h1 : 4 * (2 : ℝ) ^ k + 1 ≤ ρ₁ (dist x x₀) := hR (dist x x₀) hgt.le
    have h2 : ρ₁ (dist x x₀) ≤ N x := by
      have := (hbd' x x₀).1
      simpa only [h', sub_self, sub_zero, N] using this
    linarith [inDyadicShell_le hx]
  have happrox : ∀ k : ℕ, ∃ f : A k → lp (fun _ : ℕ ↦ ℝ) p,
      (∀ x : A k, |‖f x‖ - N x.val| < 1 / 2) ∧
      (∀ x y : A k, |‖f x - f y‖ - ‖h' x.val - h' y.val‖| < 1) := fun k ↦ by
    have _ : Finite (A k) := (hA_fin k).to_subtype
    obtain ⟨f, hf1, hf2⟩ := exists_finset_lp_approx_of_Lp_ennreal hp₁ hp_top
      (fun x : A k ↦ h' x.val) (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨f, hf1, fun x y ↦ by simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hf2 x y⟩
  choose f₀ hf₀_norm hf₀_diff using happrox
  let f : ℕ → X → lp (fun _ : ℕ ↦ ℝ) p := fun k x ↦
    if hx : x ∈ A k then f₀ k ⟨x, hx⟩ else 0
  let ψ : ℕ → X → ℝ := fun k x ↦ dyadicTent k (N x)
  have hsupp_ex : ∀ x : X, ∃ m : ℕ,
      (∀ k : ℕ, k ∉ ({m, m + 1} : Finset ℕ) → ψ k x • f k x = 0) := fun x ↦ by
    obtain ⟨m, hm, -⟩ := exists_dyadicTent_support (hN_nonneg x)
    refine ⟨m, fun k hk ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [show ψ k x = 0 from hm k hk.1 hk.2, zero_smul]
  choose mX hmX using hsupp_ex
  let S : X → Finset ℕ := fun x ↦ {mX x, mX x + 1}
  let F : X → lp (fun _ : ℕ ↦ ℝ) p := fun x ↦
    lpDirectSum p hp0 hp_top (N x) (fun k ↦ ψ k x • f k x) (S x) (hmX x)
  have hfk_bound : ∀ k x, x ∈ A k → ‖f k x‖ ≤ (9 / 2 : ℝ) * (2 : ℝ) ^ k := fun k x hx ↦ by
    have h1 : |‖f k x‖ - N x| < 1 / 2 := by simpa [f, hx] using hf₀_norm k ⟨x, hx⟩
    have h2 : N x ≤ 4 * (2 : ℝ) ^ k := inDyadicShell_le hx
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith [(abs_lt.mp h1).2]
  have hblock_upper : ∀ k x y,
      ‖ψ k x • f k x - ψ k y • f k y‖ ≤ 6 * ‖h' x - h' y‖ + 1 := fun k x y ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hψ_lip : |ψ k x - ψ k y| ≤ ‖h' x - h' y‖ / (2 : ℝ) ^ k :=
      (abs_dyadicTent_sub_le k (N x) (N y)).trans
        (div_le_div_of_nonneg_right (hN_lip x y) hpow.le)
    by_cases hx : x ∈ A k
    · by_cases hy : y ∈ A k
      · have hdiff : |‖f k x - f k y‖ - ‖h' x - h' y‖| < 1 := by
          simpa [f, hx, hy] using hf₀_diff k ⟨x, hx⟩ ⟨y, hy⟩
        have hdecomp : ψ k x • f k x - ψ k y • f k y =
            ψ k x • (f k x - f k y) + (ψ k x - ψ k y) • f k y := by
          rw [smul_sub, sub_smul]; abel
        have hterm1 : |ψ k x| * ‖f k x - f k y‖ ≤ ‖h' x - h' y‖ + 1 := by
          rw [abs_of_nonneg (dyadicTent_nonneg k (N x))]
          calc
            ψ k x * ‖f k x - f k y‖ ≤ 1 * ‖f k x - f k y‖ :=
              mul_le_mul_of_nonneg_right (dyadicTent_le_one k (N x)) (norm_nonneg _)
            _ ≤ ‖h' x - h' y‖ + 1 := by linarith [(abs_lt.mp hdiff).2]
        have hterm2 : |ψ k x - ψ k y| * ‖f k y‖ ≤ (9 / 2 : ℝ) * ‖h' x - h' y‖ := by
          calc
            |ψ k x - ψ k y| * ‖f k y‖
                ≤ (‖h' x - h' y‖ / (2 : ℝ) ^ k) * ((9 / 2 : ℝ) * (2 : ℝ) ^ k) :=
                  mul_le_mul hψ_lip (hfk_bound k y hy) (norm_nonneg _) (by positivity)
            _ = (9 / 2 : ℝ) * ‖h' x - h' y‖ := by field_simp [hpow.ne']
        calc
          ‖ψ k x • f k x - ψ k y • f k y‖
              = ‖ψ k x • (f k x - f k y) + (ψ k x - ψ k y) • f k y‖ := by rw [hdecomp]
          _ ≤ ‖ψ k x • (f k x - f k y)‖ + ‖(ψ k x - ψ k y) • f k y‖ := norm_add_le _ _
          _ = |ψ k x| * ‖f k x - f k y‖ + |ψ k x - ψ k y| * ‖f k y‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (‖h' x - h' y‖ + 1) + (9 / 2 : ℝ) * ‖h' x - h' y‖ := add_le_add hterm1 hterm2
          _ ≤ 6 * ‖h' x - h' y‖ + 1 := by linarith [norm_nonneg (h' x - h' y)]
      · have hψy : ψ k y = 0 := by
          by_contra hne
          exact hy (inDyadicShell_of_dyadicTent_ne_zero hne)
        calc
          ‖ψ k x • f k x - ψ k y • f k y‖
              = |ψ k x - ψ k y| * ‖f k x‖ := by
                rw [hψy, zero_smul, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs]
          _ ≤ (‖h' x - h' y‖ / (2 : ℝ) ^ k) * ((9 / 2 : ℝ) * (2 : ℝ) ^ k) :=
                mul_le_mul hψ_lip (hfk_bound k x hx) (norm_nonneg _) (by positivity)
          _ = (9 / 2 : ℝ) * ‖h' x - h' y‖ := by field_simp [hpow.ne']
          _ ≤ 6 * ‖h' x - h' y‖ + 1 := by linarith [norm_nonneg (h' x - h' y)]
    · have hψx : ψ k x = 0 := by
        by_contra hne
        exact hx (inDyadicShell_of_dyadicTent_ne_zero hne)
      by_cases hy : y ∈ A k
      · calc
          ‖ψ k x • f k x - ψ k y • f k y‖
              = |ψ k x - ψ k y| * ‖f k y‖ := by
                rw [hψx, zero_smul, zero_sub, norm_neg, zero_sub, abs_neg, norm_smul,
                  Real.norm_eq_abs]
          _ ≤ (‖h' x - h' y‖ / (2 : ℝ) ^ k) * ((9 / 2 : ℝ) * (2 : ℝ) ^ k) :=
                mul_le_mul hψ_lip (hfk_bound k y hy) (norm_nonneg _) (by positivity)
          _ = (9 / 2 : ℝ) * ‖h' x - h' y‖ := by field_simp [hpow.ne']
          _ ≤ 6 * ‖h' x - h' y‖ + 1 := by linarith [norm_nonneg (h' x - h' y)]
      · have hψy : ψ k y = 0 := by
          by_contra hne
          exact hy (inDyadicShell_of_dyadicTent_ne_zero hne)
        simp only [hψx, hψy, zero_smul, sub_self, norm_zero]
        linarith [norm_nonneg (h' x - h' y)]
  have hF_upper : ∀ x y : X, ‖F x - F y‖ ≤ 25 * ‖h' x - h' y‖ + 4 := fun x y ↦ by
    have hcard : (S x ∪ S y).card ≤ 4 := by
      have hSx : (S x).card ≤ 2 := Finset.card_le_two
      have hSy : (S y).card ≤ 2 := Finset.card_le_two
      exact (Finset.card_union_le (S x) (S y)).trans (by omega)
    calc
      ‖F x - F y‖
          ≤ |N x - N y| + ∑ k ∈ S x ∪ S y, ‖ψ k x • f k x - ψ k y • f k y‖ :=
            norm_lpDirectSum_sub_le hp₁ hp_top (hmX x) (hmX y)
      _ ≤ ‖h' x - h' y‖ + ∑ _k ∈ S x ∪ S y, (6 * ‖h' x - h' y‖ + 1) :=
            add_le_add (hN_lip x y) (Finset.sum_le_sum fun k _ ↦ hblock_upper k x y)
      _ = ‖h' x - h' y‖ + ((S x ∪ S y).card : ℝ) * (6 * ‖h' x - h' y‖ + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ‖h' x - h' y‖ + 4 * (6 * ‖h' x - h' y‖ + 1) := by
            gcongr
            exact_mod_cast hcard
      _ = 25 * ‖h' x - h' y‖ + 4 := by ring
  have hF_lower : ∀ x y : X, (1 / 32 : ℝ) * ‖h' x - h' y‖ - 1 / 2 ≤ ‖F x - F y‖ := fun x y ↦ by
    by_cases hcase : (1 / 32 : ℝ) * ‖h' x - h' y‖ ≤ |N x - N y|
    · have h0 := abs_sub_le_norm_lpDirectSum_sub hp0 hp_top (a := N x) (b := N y) (hmX x) (hmX y)
      linarith
    · push Not at hcase
      obtain ⟨k, hψy_half⟩ := exists_half_le_dyadicTent (hN_nonneg y)
      have hy : y ∈ A k := inDyadicShell_of_dyadicTent_ne_zero (by linarith)
      have hx : x ∈ A k := inDyadicShell_of_half_le_dyadicTent (hN_nonneg x)
        (norm_sub_le (h' x) (h' y)) hψy_half hcase
      have hdiff : |‖f k x - f k y‖ - ‖h' x - h' y‖| < 1 := by
        simpa [f, hx, hy] using hf₀_diff k ⟨x, hx⟩ ⟨y, hy⟩
      have hdecomp : ψ k x • f k x - ψ k y • f k y =
          ψ k y • (f k x - f k y) + (ψ k x - ψ k y) • f k x := by
        rw [smul_sub, sub_smul]; abel
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hterm1 : (1 / 2 : ℝ) * ‖h' x - h' y‖ - 1 / 2 ≤ ‖ψ k y • (f k x - f k y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (dyadicTent_nonneg k (N y))]
        by_cases hD1 : 1 ≤ ‖h' x - h' y‖
        · have hfg : ‖h' x - h' y‖ - 1 ≤ ‖f k x - f k y‖ := by linarith [(abs_lt.mp hdiff).1]
          have hmul : (1 / 2 : ℝ) * (‖h' x - h' y‖ - 1) ≤ ψ k y * ‖f k x - f k y‖ :=
            mul_le_mul hψy_half hfg (by linarith) (dyadicTent_nonneg k (N y))
          linarith
        · have hnonneg : 0 ≤ ψ k y * ‖f k x - f k y‖ :=
            mul_nonneg (dyadicTent_nonneg k (N y)) (norm_nonneg _)
          linarith
      have hterm2 : ‖(ψ k x - ψ k y) • f k x‖ ≤ (9 / 64 : ℝ) * ‖h' x - h' y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hψ_lt : |ψ k x - ψ k y| ≤ ((1 / 32 : ℝ) * ‖h' x - h' y‖) / (2 : ℝ) ^ k :=
          (abs_dyadicTent_sub_le k (N x) (N y)).trans
            (div_le_div_of_nonneg_right hcase.le hpow.le)
        calc
          |ψ k x - ψ k y| * ‖f k x‖
              ≤ (((1 / 32 : ℝ) * ‖h' x - h' y‖) / (2 : ℝ) ^ k) * ((9 / 2 : ℝ) * (2 : ℝ) ^ k) :=
                mul_le_mul hψ_lt (hfk_bound k x hx) (norm_nonneg _) (by positivity)
          _ = (9 / 64 : ℝ) * ‖h' x - h' y‖ := by field_simp [hpow.ne']; ring
      have hblk : ‖ψ k x • f k x - ψ k y • f k y‖ ≤ ‖F x - F y‖ :=
        norm_block_le_norm_lpDirectSum_sub hp0 hp_top (hmX x) (hmX y) k
      have hrev : ‖ψ k y • (f k x - f k y)‖ - ‖(ψ k x - ψ k y) • f k x‖ ≤
          ‖ψ k x • f k x - ψ k y • f k y‖ := by
        rw [hdecomp]
        have := norm_add_le (ψ k y • (f k x - f k y) + (ψ k x - ψ k y) • f k x)
          (-((ψ k x - ψ k y) • f k x))
        rw [add_neg_cancel_right, norm_neg] at this
        linarith
      linarith [norm_nonneg (h' x - h' y)]
  refine ⟨F, isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
    ⟨fun t ↦ (1 / 32 : ℝ) * ρ₁ t - 1 / 2, fun t ↦ 25 * ρ₂ t + 4, ?_, ?_, ?_, fun x y ↦ ⟨?_, ?_⟩⟩⟩
  · intro a b hab; linarith [hρ₁_mono hab]
  · intro a b hab; linarith [hρ₂_mono hab]
  · refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp hρ₁_top (32 * M + 16)] with t ht
    linarith
  · rw [dist_eq_norm]
    linarith [hF_lower x y, (hbd' x y).1]
  · rw [dist_eq_norm]
    linarith [hF_upper x y, (hbd' x y).2]

/-- **Global coarse embedding $L^p(\Omega, \mu) \to \ell^p(\mathbb{N})$ (`ℝ` exponent `1 ≤ p`)**:
if `X` is a pseudometric space whose closed balls are all finite and `X` admits a coarse embedding
into `MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ` (`[Fact (1 ≤ ENNReal.ofReal p)]`), then `X` admits
a coarse embedding into `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall
    {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hfin : ∀ (x : X) (R : ℝ), (Metric.closedBall x R).Finite)
    {h : X → Lp ℝ (ENNReal.ofReal p) μ}
    (hh : @IsCoarseEmbedding X (Lp ℝ (ENNReal.ofReal p) μ)
      (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) h) :
    ∃ F : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) F :=
  exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall_ennreal ENNReal.ofReal_ne_top hfin hh

/-- **Discrete proper space specialization**: every discrete proper pseudometric space `Γ`
admitting a coarse embedding into `MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ` admits a coarse
embedding into `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem exists_isCoarseEmbedding_lp_of_Lp_of_properSpace_discrete
    {Γ Ω : Type*} [PseudoMetricSpace Γ] [DiscreteTopology Γ] [ProperSpace Γ]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {h : Γ → Lp ℝ (ENNReal.ofReal p) μ}
    (hh : @IsCoarseEmbedding Γ (Lp ℝ (ENNReal.ofReal p) μ)
      (ofPseudoMetricSpace Γ) (ofPseudoMetricSpace _) h) :
    ∃ F : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (ofPseudoMetricSpace Γ) (ofPseudoMetricSpace _) F :=
  exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall
    (fun x R ↦ (isCompact_closedBall x R).finite_of_discrete) hh

/-- **Left-invariant group specialization**: every group `Γ` equipped with a left-invariant
pseudometric (`IsIsometricSMul Γ Γ`) whose closed balls centered at `1` are finite, and admitting
a coarse embedding into `MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ`, admits a coarse embedding into
`lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem exists_isCoarseEmbedding_lp_of_Lp_of_isIsometricSMul_finite_closedBall_one
    {Γ Ω : Type*} [Group Γ] [PseudoMetricSpace Γ] [IsIsometricSMul Γ Γ]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hfin : ∀ R : ℝ, (Metric.closedBall (1 : Γ) R).Finite)
    {h : Γ → Lp ℝ (ENNReal.ofReal p) μ}
    (hh : @IsCoarseEmbedding Γ (Lp ℝ (ENNReal.ofReal p) μ)
      (ofPseudoMetricSpace Γ) (ofPseudoMetricSpace _) h) :
    ∃ F : Γ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @IsCoarseEmbedding Γ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (ofPseudoMetricSpace Γ) (ofPseudoMetricSpace _) F := by
  refine exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall (fun g R ↦ ?_) hh
  have hsub : Metric.closedBall g R ⊆ (g * ·) '' Metric.closedBall (1 : Γ) R := by
    intro y hy
    refine ⟨g⁻¹ * y, ?_, mul_inv_cancel_left g y⟩
    rw [Metric.mem_closedBall] at hy ⊢
    have hmul := dist_smul g (g⁻¹ * y) (1 : Γ)
    simp only [smul_eq_mul, mul_inv_cancel_left, mul_one] at hmul
    exact hmul.symm.trans_le hy
  exact ((hfin R).image (g * ·)).subset hsub

/-- **Uniformly locally finite specialization**: every pseudometric space `X` whose metric coarse
structure is uniformly locally finite (`IsUniformlyLocallyFinite`) and which admits a coarse
embedding into `MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ` admits a coarse embedding into
`lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem exists_isCoarseEmbedding_lp_of_Lp_of_isUniformlyLocallyFinite
    {X Ω : Type*} [PseudoMetricSpace X]
    [@IsUniformlyLocallyFinite X (ofPseudoMetricSpace X)]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {h : X → Lp ℝ (ENNReal.ofReal p) μ}
    (hh : @IsCoarseEmbedding X (Lp ℝ (ENNReal.ofReal p) μ)
      (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) h) :
    ∃ F : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) F :=
  exists_isCoarseEmbedding_lp_of_Lp_of_finite_closedBall
    (fun _ _ ↦ @IsBounded.finite X (ofPseudoMetricSpace X) _ _
      (isBounded_ofPseudoMetricSpace_iff.mpr Metric.isBounded_closedBall))
    hh

/-- **Bounded-geometry specialization**: every pseudometric space `X` whose metric coarse structure
has bounded geometry (`HasBoundedGeometry`) and which admits a coarse embedding into
`MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ` admits a coarse embedding into
`lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem exists_isCoarseEmbedding_lp_of_Lp_of_hasBoundedGeometry
    {X Ω : Type*} [PseudoMetricSpace X]
    [@HasBoundedGeometry X (ofPseudoMetricSpace X)]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {h : X → Lp ℝ (ENNReal.ofReal p) μ}
    (hh : @IsCoarseEmbedding X (Lp ℝ (ENNReal.ofReal p) μ)
      (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) h) :
    ∃ F : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) F := by
  obtain ⟨C, hC_dense, hC_ulf⟩ :=
    @HasBoundedGeometry.exists_isUniformlyLocallyFinite_subtype X (ofPseudoMetricSpace X) _
  have hC_eq : @Subtype.instCoarseSpace X (ofPseudoMetricSpace X) (· ∈ C) =
      ofPseudoMetricSpace C := comap_subtype_ofPseudoMetricSpace_eq (X := X) (p := (· ∈ C))
  have hC_ulf' : @IsUniformlyLocallyFinite C (ofPseudoMetricSpace C) := hC_eq ▸ hC_ulf
  have hsub_equiv : @IsCoarseEquiv C X (ofPseudoMetricSpace C) (ofPseudoMetricSpace X)
      Subtype.val := by
    rw [← hC_eq]
    exact (@isCoarseEquiv_subtypeVal_iff_isCoarselyDense X (ofPseudoMetricSpace X) C).mpr hC_dense
  obtain ⟨g, hg_equiv, -, -⟩ :=
    @IsCoarseEquiv.exists_isCoarseEquiv C X (ofPseudoMetricSpace C) (ofPseudoMetricSpace X) _
      hsub_equiv
  have hsub_emb : @IsCoarseEmbedding C (Lp ℝ (ENNReal.ofReal p) μ)
      (ofPseudoMetricSpace C) (ofPseudoMetricSpace _) (h ∘ Subtype.val) :=
    @IsCoarseEmbedding.comp C X (Lp ℝ (ENNReal.ofReal p) μ) (ofPseudoMetricSpace C)
      (ofPseudoMetricSpace X) (ofPseudoMetricSpace _) h Subtype.val hh
      (@IsCoarseEquiv.isCoarseEmbedding C X (ofPseudoMetricSpace C) (ofPseudoMetricSpace X) _
        hsub_equiv)
  obtain ⟨FC, hFC⟩ := @exists_isCoarseEmbedding_lp_of_Lp_of_isUniformlyLocallyFinite C Ω _
    hC_ulf' _ μ p _ (h ∘ Subtype.val) hsub_emb
  exact ⟨FC ∘ g, @IsCoarseEmbedding.comp X C (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
    (ofPseudoMetricSpace X) (ofPseudoMetricSpace C) (ofPseudoMetricSpace _) FC g hFC
    (@IsCoarseEquiv.isCoarseEmbedding X C (ofPseudoMetricSpace X) (ofPseudoMetricSpace C) _
      hg_equiv)⟩

end GlobalCoarseEmbedding

section Witnesses

/-- **Positive witness on `ℤ`**: for every `p : ℝ` with `[Fact (1 ≤ ENNReal.ofReal p)]`, `ℤ`
isometrically embeds into `MeasureTheory.Lp ℝ (ENNReal.ofReal p) Measure.count` on `ℕ` and hence
admits a coarse embedding into `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem exists_isCoarseEmbedding_int_lp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ F : ℤ → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      @IsCoarseEmbedding ℤ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace _) F := by
  have hp₁ : 1 ≤ ENNReal.ofReal p := Fact.out
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hmeas : MeasurableSet ({0} : Set ℕ) := MeasurableSet.singleton 0
  have hfin0 : (Measure.count : Measure ℕ) ({0} : Set ℕ) ≠ ∞ := by simp
  let h : ℤ → Lp ℝ (ENNReal.ofReal p) (Measure.count : Measure ℕ) :=
    fun n ↦ indicatorConstLp (ENNReal.ofReal p) hmeas hfin0 (n : ℝ)
  have hh : @IsCoarseEmbedding ℤ (Lp ℝ (ENNReal.ofReal p) (Measure.count : Measure ℕ))
      (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace _) h := by
    refine isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
      ⟨id, id, monotone_id, monotone_id, tendsto_id, fun m n ↦ ?_⟩
    have hd : dist (h m) (h n) = dist m n := by
      rw [dist_eq_norm]
      change ‖indicatorConstLp (ENNReal.ofReal p) hmeas hfin0 (m : ℝ) -
        indicatorConstLp (ENNReal.ofReal p) hmeas hfin0 (n : ℝ)‖ = dist m n
      rw [indicatorConstLp_sub, norm_indicatorConstLp hp0 ENNReal.ofReal_ne_top]
      simp [Int.dist_eq, Real.norm_eq_abs]
    exact ⟨hd.ge, hd.le⟩
  exact @exists_isCoarseEmbedding_lp_of_Lp_of_isUniformlyLocallyFinite ℤ ℕ _
    isUniformlyLocallyFinite_int _ Measure.count p _ h hh

/-- **Negative witness on an infinite discrete `0/1` metric space**: `ℕ` admits a metric space
structure inducing the discrete topology whose closed ball of radius `1` around `0` is infinite,
failing finite closed balls, `ProperSpace`, and `IsUniformlyLocallyFinite`. -/
theorem exists_discrete_metricSpace_nat_not_finite_closedBall :
    ∃ m : MetricSpace ℕ,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℕ) ∧
      (¬ ∀ (x : ℕ) (R : ℝ), (@Metric.closedBall ℕ m.toPseudoMetricSpace x R).Finite) ∧
      (¬ @ProperSpace ℕ m.toPseudoMetricSpace) ∧
      (¬ @IsUniformlyLocallyFinite ℕ (@ofPseudoMetricSpace ℕ m.toPseudoMetricSpace)) := by
  let d : ℕ → ℕ → ℝ := fun a b ↦ if a = b then 0 else 1
  have hd_self : ∀ a, d a a = 0 := fun a ↦ ite_eq_left rfl
  have hd_comm : ∀ a b, d a b = d b a := fun a b ↦ by
    by_cases h : a = b
    · simp [d, h]
    · simp [d, h, Ne.symm h]
  have hd_tri : ∀ a b c, d a c ≤ d a b + d b c := fun a b c ↦ by
    by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
      simp_all [d]
  have hd_open : ∀ s : Set ℕ, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s
    refine ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
    by_cases hxy : x = y
    · exact hxy ▸ hx
    · simp [d, hxy] at hy; linarith
  have hd_eq : ∀ a b, d a b = 0 → a = b := fun a b h ↦ by
    by_contra hne
    simp [d, hne] at h
  let m : MetricSpace ℕ := MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hd_open hd_eq
  have hball_univ : @Metric.closedBall ℕ m.toPseudoMetricSpace 0 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun n ↦ ?_
    change d n 0 ≤ 1
    by_cases hn : n = 0 <;> simp [d, hn]
  have hnot_fin :
      ¬ ∀ (x : ℕ) (R : ℝ), (@Metric.closedBall ℕ m.toPseudoMetricSpace x R).Finite := by
    intro h
    have h0 := h 0 1
    rw [hball_univ] at h0
    exact Set.infinite_univ h0
  refine ⟨m, rfl, hnot_fin, ?_, ?_⟩
  · intro hprop
    exact hnot_fin fun x R ↦
      (@isCompact_closedBall ℕ m.toPseudoMetricSpace hprop x R).finite_of_discrete
  · intro hulf
    exact hnot_fin fun x R ↦
      @IsBounded.finite ℕ (@ofPseudoMetricSpace ℕ m.toPseudoMetricSpace) hulf _
        ((@isBounded_ofPseudoMetricSpace_iff ℕ m.toPseudoMetricSpace _).mpr
          (@Metric.isBounded_closedBall ℕ x R m.toPseudoMetricSpace))

end Witnesses

end CoarseSpace
