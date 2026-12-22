module

public import PaperLib.Analysis.FockSpace.BerezinBMO

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Planar Lattices and Berezin Transforms of Positive Borel Measures

This module formalizes planar $r$-lattices in $\mathbb{C}$, condition $(\mathrm{M})$, and the
extended (`ℝ≥0∞`-valued) and real-valued $t$-Berezin transforms $\widetilde{\mu}_t$ of positive
Borel measures $\mu$ on $\mathbb{C}$. It bridges absolutely continuous measures
$\mathrm{d}\mu = \varphi\, \mathrm{d}A$ ($\varphi \ge 0$) to condition $(\mathrm{I}_1)$ and
`Complex.berezinFun`, and proves the $L^p(\mathbb{C}, \mathrm{d}A)$ / $\ell^p$ and
$C_0(\mathbb{C})$ / $c_0$ equivalences between $\widetilde{\mu}_t$, moving ball masses
$z \mapsto \mu(B(z, \delta))$, and lattice ball sequences $\{\mu(B(a_k, r))\}_{k=0}^\infty$.

## Main declarations

- `Complex.IsPlanarLattice`, `Complex.IsPlanarLattice.of_cover_and_disjoint`,
  `Complex.planarGridLattice`, `Complex.isPlanarLattice_planarGridLattice`,
  `Complex.exists_tsum_exp_le_of_isPlanarLattice`
- `Complex.SatisfiesConditionM`, `Complex.satisfiesConditionM_iff_norm_exp`,
  `Complex.satisfiesConditionM_iff_integrable_exp_sub_sq`, `Complex.HasFiniteBerezinMeasure`,
  `Complex.berezinMeasureENNReal`, `Complex.berezinMeasure`,
  `Complex.HasFiniteBerezinMeasure.continuous_berezinMeasure`,
  `Complex.satisfiesConditionM_withDensity_iff_satisfiesConditionI1`,
  `Complex.berezinMeasure_withDensity_eq_berezinFun`
- `Complex.measure_ball_le_berezinMeasureENNReal`, `Complex.berezinMeasure_memLp_tfae`,
  `Complex.memLp_berezinMeasure_iff_memLp_measure_ball`, `Complex.memLp_berezinMeasure_iff_memℓp`,
  `Complex.memLp_berezinMeasure_iff`, `Complex.isFiniteMeasure_of_memℓp_one`
- `Complex.berezinMeasure_c0_tfae`, `Complex.exists_c0_berezinMeasure_iff_tendsto_measure_ball`,
  `Complex.exists_c0_berezinMeasure_iff_tendsto_lattice`, `Complex.exists_c0_berezinMeasure_iff`
- `Complex.berezinMeasure_dirac`, `Complex.memLp_berezinMeasure_dirac`,
  `Complex.exists_c0_berezinMeasure_dirac`, `Complex.berezinMeasure_volume`,
  `Complex.memLp_top_and_not_memLp_and_not_c0_berezinMeasure_volume`

## References

* Sui Huang, Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*, arXiv:2502.09983
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace Complex

/-! ### 1. Planar $r$-Lattices and Uniform Gaussian Series Bounds -/

/-- A sequence `a : ℕ → ℂ` is a *planar `r`-lattice* if `0 < r`, the open balls `ball (a k) r`
cover `ℂ`, the half-radius balls `ball (a k) (r / 2)` are pairwise disjoint, and for every `δ > 0`
there exists `m : ℕ` such that every `z : ℂ` belongs to finitely many — and at most `m` — balls
`ball (a k) δ`. -/
def IsPlanarLattice (r : ℝ) (a : ℕ → ℂ) : Prop :=
  0 < r ∧ (⋃ k : ℕ, ball (a k) r) = univ ∧
    Pairwise (fun j k ↦ Disjoint (ball (a j) (r / 2)) (ball (a k) (r / 2))) ∧
    ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ z : ℂ,
      Set.Finite {k : ℕ | z ∈ ball (a k) δ} ∧ {k : ℕ | z ∈ ball (a k) δ}.ncard ≤ m

/-- Definitional unfolding of `Complex.IsPlanarLattice`. -/
theorem isPlanarLattice_def (r : ℝ) (a : ℕ → ℂ) :
    IsPlanarLattice r a ↔ 0 < r ∧ (⋃ k : ℕ, ball (a k) r) = univ ∧
      Pairwise (fun j k ↦ Disjoint (ball (a j) (r / 2)) (ball (a k) (r / 2))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ z : ℂ, Set.Finite {k : ℕ | z ∈ ball (a k) δ} ∧
        {k : ℕ | z ∈ ball (a k) δ}.ncard ≤ m := Iff.rfl

/-- Characterization of `Complex.IsPlanarLattice` by its defining conditions. -/
theorem isPlanarLattice_iff (r : ℝ) (a : ℕ → ℂ) :
    IsPlanarLattice r a ↔ 0 < r ∧ (⋃ k : ℕ, ball (a k) r) = univ ∧
      Pairwise (fun j k ↦ Disjoint (ball (a j) (r / 2)) (ball (a k) (r / 2))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ z : ℂ, Set.Finite {k : ℕ | z ∈ ball (a k) δ} ∧
        {k : ℕ | z ∈ ball (a k) δ}.ncard ≤ m := Iff.rfl

/-- Strict positivity `0 < r` for a planar `r`-lattice. -/
theorem IsPlanarLattice.pos {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) : 0 < r := ha.1
/-- Covering property `(⋃ k, ball (a k) r) = univ` for a planar `r`-lattice. -/
theorem IsPlanarLattice.iUnion_ball_eq_univ {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) :
    (⋃ k : ℕ, ball (a k) r) = univ := ha.2.1
/-- Every point `z : ℂ` belongs to `ball (a k) r` for some lattice index `k : ℕ`. -/
theorem IsPlanarLattice.exists_mem_ball {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) (z : ℂ) :
    ∃ k : ℕ, z ∈ ball (a k) r := mem_iUnion.mp (ha.iUnion_ball_eq_univ.symm ▸ mem_univ z)
/-- Pairwise disjointness of the half-radius balls `ball (a k) (r / 2)` for a planar `r`-lattice. -/
theorem IsPlanarLattice.pairwise_disjoint_half_ball {r : ℝ} {a : ℕ → ℂ}
    (ha : IsPlanarLattice r a) :
    Pairwise (fun j k ↦ Disjoint (ball (a j) (r / 2)) (ball (a k) (r / 2))) := ha.2.2.1

/-- For any `δ : ℝ` and `z : ℂ`, only finitely many indices `k : ℕ` satisfy `z ∈ ball (a k) δ`. -/
theorem IsPlanarLattice.finite_mem_ball {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) (δ : ℝ)
    (z : ℂ) : Set.Finite {k : ℕ | z ∈ ball (a k) δ} := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [ball_eq_empty.mpr hδ]
  · exact ((ha.2.2.2 δ hδ).choose_spec z).1

private lemma volume_ball_complex (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball c ρ) = ENNReal.ofReal (π * ρ ^ 2) := by
  rw [Complex.volume_ball c ρ, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hρ, ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]

private lemma norm_sub_sq_le_two_mul_add_two_mul (z a w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z - a‖ ^ 2 + 2 * ‖a - w‖ ^ 2 := by
  have htri : ‖z - w‖ ≤ ‖z - a‖ + ‖a - w‖ := by simpa using norm_add_le (z - a) (a - w)
  nlinarith [norm_nonneg (z - w), norm_nonneg (z - a), norm_nonneg (a - w),
    sq_nonneg (‖z - a‖ - ‖a - w‖)]

private lemma card_finset_mem_ball_le_of_pairwise_disjoint {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {a : ℕ → ℂ} (hdisj : Pairwise (fun j k ↦ Disjoint (ball (a j) (r / 2)) (ball (a k) (r / 2))))
    (z : ℂ) {s : Finset ℕ} (hs : ∀ k ∈ s, z ∈ ball (a k) δ) :
    s.card ≤ ⌊((δ + r / 2) / (r / 2)) ^ 2⌋₊ := by
  have hsub : (⋃ k ∈ s, ball (a k) (r / 2)) ⊆ ball z (δ + r / 2) := fun w hw ↦ by
    rcases mem_iUnion₂.mp hw with ⟨k, hk, hwk⟩
    rw [mem_ball] at hwk ⊢
    linarith [dist_triangle w (a k) z, show dist (a k) z < δ by simpa [dist_comm] using hs k hk]
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset (hdisj.set_pairwise _) (fun _ _ ↦ measurableSet_ball)] at hvol
  simp_rw [volume_ball_complex _ (half_pos hr).le,
    volume_ball_complex z (by positivity : 0 ≤ δ + r / 2)] at hvol
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  exact Nat.le_floor (by rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos])

/-- Volume-packing constructor: any covering family `a : ℕ → ℂ` of radius `r > 0` whose half-radius
balls `ball (a k) (r / 2)` are pairwise disjoint automatically forms a planar `r`-lattice. -/
theorem IsPlanarLattice.of_cover_and_disjoint {r : ℝ} {a : ℕ → ℂ} (hr : 0 < r)
    (hcov : (⋃ k : ℕ, ball (a k) r) = univ)
    (hdisj : Pairwise (fun j k ↦ Disjoint (ball (a j) (r / 2)) (ball (a k) (r / 2)))) :
    IsPlanarLattice r a := by
  refine ⟨hr, hcov, hdisj, fun δ hδ ↦ ⟨⌊((δ + r / 2) / (r / 2)) ^ 2⌋₊, fun z ↦ ?_⟩⟩
  set m := ⌊((δ + r / 2) / (r / 2)) ^ 2⌋₊
  set S : Set ℕ := {k : ℕ | z ∈ ball (a k) δ}
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
    have hle := card_finset_mem_ball_le_of_pairwise_disjoint hr hδ hdisj z (fun k hk ↦ hs hk)
    omega
  exact ⟨hS_fin, Set.ncard_eq_toFinset_card S hS_fin ▸
    card_finset_mem_ball_le_of_pairwise_disjoint hr hδ hdisj z
      fun k hk ↦ (hS_fin.mem_toFinset).mp hk⟩

/-- Explicit overlap multiplicity bound `{k | z ∈ ball (a k) δ}.ncard ≤
⌊((δ + r / 2) / (r / 2)) ^ 2⌋₊` for any planar `r`-lattice and `δ > 0`. -/
theorem IsPlanarLattice.ncard_mem_ball_le {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) {δ : ℝ}
    (hδ : 0 < δ) (z : ℂ) :
    {k : ℕ | z ∈ ball (a k) δ}.ncard ≤ ⌊((δ + r / 2) / (r / 2)) ^ 2⌋₊ := by
  have hfin := ha.finite_mem_ball δ z
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_finset_mem_ball_le_of_pairwise_disjoint ha.pos hδ ha.pairwise_disjoint_half_ball z
    fun k hk ↦ (hfin.mem_toFinset).mp hk

/-- The norms `‖a k‖` of a planar `r`-lattice tend to `+∞` as `k → ∞`. -/
theorem IsPlanarLattice.tendsto_norm_atTop {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) :
    Tendsto (fun k ↦ ‖a k‖) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b
  have hfin := ha.finite_mem_ball (max b 0 + 1) 0
  refine ⟨hfin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
  have hk_not : k ∉ {j : ℕ | (0 : ℂ) ∈ ball (a j) (max b 0 + 1)} := fun hmem ↦ by
    have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
    omega
  simp only [Set.mem_ofPred_eq, mem_ball, dist_zero_left, not_lt] at hk_not
  linarith [le_max_left b 0]

/-- Every planar `r`-lattice tends to infinity along `cocompact ℂ`. -/
theorem IsPlanarLattice.tendsto_cocompact {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a) :
    Tendsto a atTop (cocompact ℂ) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) ?_
  simpa only [Function.comp_def, dist_zero_right] using ha.tendsto_norm_atTop

/-- Explicit rescaled Gaussian-integer grid enumerating `r * (m + n * I)` over `(m, n) ∈ ℤ × ℤ`
via `Denumerable.ofNat (ℤ × ℤ)`. -/
def planarGridLattice (r : ℝ) (k : ℕ) : ℂ :=
  let p := Denumerable.ofNat (ℤ × ℤ) k
  (r : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Definitional unfolding of `Complex.planarGridLattice`. -/
theorem planarGridLattice_def (r : ℝ) :
    planarGridLattice r = fun k : ℕ ↦
      let p := Denumerable.ofNat (ℤ × ℤ) k
      (r : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := rfl

@[simp, grind =] theorem planarGridLattice_apply (r : ℝ) (k : ℕ) :
    planarGridLattice r k = (r : ℂ) * (((Denumerable.ofNat (ℤ × ℤ) k).1 : ℂ) +
      ((Denumerable.ofNat (ℤ × ℤ) k).2 : ℂ) * Complex.I) := rfl

/-- For every `r > 0`, the rescaled grid `planarGridLattice r` is a planar `r`-lattice. -/
theorem isPlanarLattice_planarGridLattice {r : ℝ} (hr : 0 < r) :
    IsPlanarLattice r (planarGridLattice r) := by
  refine IsPlanarLattice.of_cover_and_disjoint hr ?_ ?_
  · refine eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ?_
    set w : ℂ := z / (r : ℂ)
    let m : ℤ := ⌊w.re + 1 / 2⌋
    let n : ℤ := ⌊w.im + 1 / 2⌋
    refine ⟨Encodable.encode (m, n), ?_⟩
    rw [mem_ball, dist_eq_norm, planarGridLattice_apply, Denumerable.ofNat_encode]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [show z = (r : ℂ) * w by dsimp only [w]; field_simp [hr0], ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    set u : ℂ := w - ((m : ℂ) + (n : ℂ) * Complex.I)
    have hu_sq : ‖u‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [u, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      nlinarith [Int.floor_le (w.re + 1 / 2), Int.lt_floor_add_one (w.re + 1 / 2),
        Int.floor_le (w.im + 1 / 2), Int.lt_floor_add_one (w.im + 1 / 2)]
    nlinarith [norm_nonneg u]
  · intro j k hjk
    refine Metric.ball_disjoint_ball ?_
    rw [add_halves, dist_eq_norm, planarGridLattice_apply, planarGridLattice_apply, ← mul_sub,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    set p := Denumerable.ofNat (ℤ × ℤ) j
    set q := Denumerable.ofNat (ℤ × ℤ) k
    have hpq : p ≠ q := fun heq ↦ hjk ((Denumerable.eqv (ℤ × ℤ)).symm.injective heq)
    have hdiff_ne : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
      by_contra! h0; exact hpq (Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2))
    have hint_ge : (1 : ℤ) ≤ (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) := by
      rcases hdiff_ne with h1 | h2
      · linarith [mul_self_pos.mpr h1, mul_self_nonneg (p.2 - q.2)]
      · linarith [mul_self_nonneg (p.1 - q.1), mul_self_pos.mpr h2]
    set v : ℂ := ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
    have hv_sq : 1 ≤ ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [v, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      exact_mod_cast hint_ge
    nlinarith [norm_nonneg v]

private lemma integrable_exp_neg_mul_norm_sub_sq_planar {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Integrable (fun w : ℂ ↦ Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have h0 : Integrable (fun w : ℂ ↦ (β / π) * Real.exp (-β * ‖w‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hc : β / π ≠ 0 := by positivity
  exact (((integrable_const_mul_iff hc.isUnit _).mp h0).comp_sub_right z).congr
    (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])

private lemma integral_exp_neg_mul_norm_sub_sq_planar {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2)) = π / β := by
  have : IsProbabilityMeasure (gaussianPlanarMeasure β) := ⟨gaussianPlanarMeasure_univ hβ⟩
  have hprob : (∫ w : ℂ, (1 : ℝ) ∂gaussianPlanarMeasure β) = 1 := by simp
  rw [integral_gaussianPlanarMeasure hβ.le] at hprob
  simp only [smul_eq_mul, mul_one, integral_const_mul] at hprob
  have h0 : (∫ w : ℂ, Real.exp (-β * ‖w‖ ^ 2)) = π / β := by
    field_simp [hβ.ne', Real.pi_pos.ne'] at hprob ⊢; linarith
  exact (integral_congr_ae (.of_forall fun w ↦ by simp only [norm_sub_rev])).trans
    ((integral_sub_right_eq_self (fun u : ℂ ↦ Real.exp (-β * ‖u‖ ^ 2)) z).trans h0)

/-- Uniform Gaussian lattice series bound: for every planar `r`-lattice `a` and `β > 0`, there
exists `M > 0` such that `∑' k, exp (-β * ‖z - a k‖ ^ 2)` is summable and bounded by `M` uniformly
in `z : ℂ`. -/
theorem exists_tsum_exp_le_of_isPlanarLattice {r β : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a)
    (hβ : 0 < β) :
    ∃ M > 0, ∀ z : ℂ, Summable (fun k : ℕ ↦ Real.exp (-β * ‖z - a k‖ ^ 2)) ∧
      (∑' k : ℕ, Real.exp (-β * ‖z - a k‖ ^ 2)) ≤ M := by
  have hr : 0 < r := ha.pos
  set M : ℝ := Real.exp (β * r ^ 2 / 4) * (8 / (β * r ^ 2))
  refine ⟨M, by positivity, fun z ↦ ?_⟩
  let g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-(β / 2) * ‖z - w‖ ^ 2))
  have hg_meas : Measurable g := by fun_prop
  have hsum_le : ∀ s : Finset ℕ, (∑ k ∈ s, Real.exp (-β * ‖z - a k‖ ^ 2)) ≤ M := fun s ↦ by
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) * volume (ball (a k) (r / 2)) ≤
          ENNReal.ofReal (Real.exp (β * r ^ 2 / 4)) *
            ∫⁻ w in ball (a k) (r / 2), g w ∂volume := fun k ↦ by
      rw [← setLIntegral_const (ball (a k) (r / 2)), ← lintegral_const_mul _ hg_meas]
      refine setLIntegral_mono (hg_meas.const_mul _) fun w hw ↦ ?_
      have hwk : ‖a k - w‖ < r / 2 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw
      have hsq : ‖z - w‖ ^ 2 ≤ 2 * ‖z - a k‖ ^ 2 + r ^ 2 / 2 := by
        nlinarith [norm_sub_sq_le_two_mul_add_two_mul z (a k) w, norm_nonneg (a k - w)]
      dsimp only [g]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    have hfin_enn :
        (∑ k ∈ s, ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2))) *
          ENNReal.ofReal (π * (r / 2) ^ 2) ≤
        ENNReal.ofReal (Real.exp (β * r ^ 2 / 4)) * ENNReal.ofReal (π / (β / 2)) := by
      calc (∑ k ∈ s, ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2))) *
              ENNReal.ofReal (π * (r / 2) ^ 2)
          = ∑ k ∈ s, ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) *
              volume (ball (a k) (r / 2)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [volume_ball_complex (a k) (half_pos hr).le]
        _ ≤ ∑ k ∈ s, ENNReal.ofReal (Real.exp (β * r ^ 2 / 4)) *
              ∫⁻ w in ball (a k) (r / 2), g w ∂volume := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ENNReal.ofReal (Real.exp (β * r ^ 2 / 4)) *
              ∫⁻ w in ⋃ k ∈ s, ball (a k) (r / 2), g w ∂volume := by
            rw [← Finset.mul_sum, lintegral_biUnion_finset
              (ha.pairwise_disjoint_half_ball.set_pairwise _) (fun _ _ ↦ measurableSet_ball)]
        _ ≤ ENNReal.ofReal (Real.exp (β * r ^ 2 / 4)) * ∫⁻ w : ℂ, g w ∂volume :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
        _ = ENNReal.ofReal (Real.exp (β * r ^ 2 / 4)) * ENNReal.ofReal (π / (β / 2)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              (integrable_exp_neg_mul_norm_sub_sq_planar (half_pos hβ) z)
              (ae_of_all _ fun _ ↦ by positivity),
              integral_exp_neg_mul_norm_sub_sq_planar (half_pos hβ) z]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hfin_enn
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin_enn
    have hM_eq : Real.exp (β * r ^ 2 / 4) * (π / (β / 2)) = M * (π * (r / 2) ^ 2) := by
      dsimp only [M]; field_simp [hβ.ne', hr.ne', Real.pi_pos.ne']; ring
    exact le_of_mul_le_mul_right (hM_eq ▸ hreal) (by positivity)
  have hsumm := summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hsum_le⟩

/-- For every planar `r`-lattice `a`, `β > 0`, and `z : ℂ`, `k ↦ exp (-β * ‖z - a k‖ ^ 2)` is
summable. -/
theorem IsPlanarLattice.summable_exp_neg_mul_norm_sub_sq {r β : ℝ} {a : ℕ → ℂ}
    (ha : IsPlanarLattice r a) (hβ : 0 < β) (z : ℂ) :
    Summable (fun k : ℕ ↦ Real.exp (-β * ‖z - a k‖ ^ 2)) :=
  let ⟨_, _, h⟩ := exists_tsum_exp_le_of_isPlanarLattice ha hβ; (h z).1

/-! ### 2. Condition $(\mathrm{M})$, $t$-Berezin Transforms, and Radon–Nikodym Bridge -/

/-- A positive Borel measure `μ` on `ℂ` satisfies *condition $(\mathrm{M})$* at scale `α : ℝ` if
`w ↦ ‖exp (α * conj z * w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)` is `μ`-integrable for every `z : ℂ`. -/
def SatisfiesConditionM (α : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ z : ℂ, Integrable
    (fun w : ℂ ↦ ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) μ

/-- Definitional unfolding of `Complex.SatisfiesConditionM`. -/
theorem satisfiesConditionM_def (α : ℝ) (μ : Measure ℂ) :
    SatisfiesConditionM α μ ↔ ∀ z : ℂ, Integrable
      (fun w : ℂ ↦ ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) μ :=
  Iff.rfl

/-- Characterization of `Complex.SatisfiesConditionM` by its defining condition. -/
theorem satisfiesConditionM_iff (α : ℝ) (μ : Measure ℂ) :
    SatisfiesConditionM α μ ↔ ∀ z : ℂ, Integrable
      (fun w : ℂ ↦ ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) μ :=
  Iff.rfl

/-- Since `|exp(α conj z w)| ^ 2 = |exp(α conj (2 z) w)|`, `SatisfiesConditionM α μ` is equivalent
to `μ`-integrability of `w ↦ ‖exp (α * conj z * w)‖ * Real.exp (-α * ‖w‖ ^ 2)` for all `z : ℂ`. -/
theorem satisfiesConditionM_iff_norm_exp (α : ℝ) (μ : Measure ℂ) :
    SatisfiesConditionM α μ ↔ ∀ z : ℂ, Integrable
      (fun w : ℂ ↦ ‖Complex.exp ((α : ℂ) * conj z * w)‖ * Real.exp (-α * ‖w‖ ^ 2)) μ := by
  have hsq : ∀ u w : ℂ, ‖Complex.exp ((α : ℂ) * conj u * w)‖ ^ 2 =
      ‖Complex.exp ((α : ℂ) * conj (2 * u) * w)‖ := fun u w ↦ by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat]; congr 1
    simp only [map_mul, Complex.conj_ofNat, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  rw [satisfiesConditionM_iff]
  exact ⟨fun h z ↦ (h (z / 2)).congr (.of_forall fun w ↦ by
      dsimp only; rw [hsq (z / 2) w, mul_div_cancel₀ z two_ne_zero]),
    fun h z ↦ (h (2 * z)).congr (.of_forall fun w ↦ by dsimp only; rw [← hsq z w])⟩

private lemma norm_exp_sq_mul_exp_neg_norm_sq (α : ℝ) (z w : ℂ) :
    ‖Complex.exp ((α : ℂ) * conj z * w)‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2) =
      Real.exp (α * ‖z‖ ^ 2) * Real.exp (-α * ‖z - w‖ ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]; ring

/-- `SatisfiesConditionM α μ` is equivalent to `μ`-integrability of `w ↦ exp (-α * ‖z - w‖ ^ 2)`
for every `z : ℂ`. -/
theorem satisfiesConditionM_iff_integrable_exp_sub_sq {α : ℝ} {μ : Measure ℂ} :
    SatisfiesConditionM α μ ↔
      ∀ z : ℂ, Integrable (fun w : ℂ ↦ Real.exp (-α * ‖z - w‖ ^ 2)) μ := by
  rw [satisfiesConditionM_iff]; refine forall_congr' fun z ↦ ?_
  simp_rw [norm_exp_sq_mul_exp_neg_norm_sq]
  exact integrable_const_mul_iff (Real.exp_pos (α * ‖z‖ ^ 2)).ne'.isUnit _

/-- A Borel measure `μ` on `ℂ` has finite `t`-Berezin transform at scale `α : ℝ` if
`w ↦ Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)` is `μ`-integrable for every `z : ℂ`. -/
def HasFiniteBerezinMeasure (α t : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ z : ℂ, Integrable (fun w : ℂ ↦ Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) μ

/-- Definitional unfolding of `Complex.HasFiniteBerezinMeasure`. -/
theorem hasFiniteBerezinMeasure_def (α t : ℝ) (μ : Measure ℂ) :
    HasFiniteBerezinMeasure α t μ ↔
      ∀ z : ℂ, Integrable (fun w : ℂ ↦ Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) μ := Iff.rfl

/-- Characterization of `Complex.HasFiniteBerezinMeasure` by its defining condition. -/
theorem hasFiniteBerezinMeasure_iff (α t : ℝ) (μ : Measure ℂ) :
    HasFiniteBerezinMeasure α t μ ↔
      ∀ z : ℂ, Integrable (fun w : ℂ ↦ Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) μ := Iff.rfl

/-- Condition `(M)` at scale `α` coincides with `HasFiniteBerezinMeasure α 2 μ`. -/
theorem satisfiesConditionM_iff_hasFiniteBerezinMeasure_two (α : ℝ) (μ : Measure ℂ) :
    SatisfiesConditionM α μ ↔ HasFiniteBerezinMeasure α 2 μ := by
  rw [satisfiesConditionM_iff_integrable_exp_sub_sq, hasFiniteBerezinMeasure_iff,
    mul_div_cancel_right₀ α two_ne_zero]

/-- Monotonicity of `HasFiniteBerezinMeasure` in `t`: if `0 ≤ α` and `s ≤ t`, then
`HasFiniteBerezinMeasure α s μ` implies `HasFiniteBerezinMeasure α t μ`. -/
theorem HasFiniteBerezinMeasure.mono_right {α s t : ℝ} (hα : 0 ≤ α) (hst : s ≤ t)
    {μ : Measure ℂ} (hs : HasFiniteBerezinMeasure α s μ) : HasFiniteBerezinMeasure α t μ := by
  intro z
  have hle : α * s ≤ α * t := mul_le_mul_of_nonneg_left hst hα
  refine (hs z).mono' (by fun_prop) (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z - w‖])

/-- Every finite Borel measure `μ` on `ℂ` satisfies `HasFiniteBerezinMeasure α t μ` whenever
`0 ≤ α * t`. -/
theorem hasFiniteBerezinMeasure_of_isFiniteMeasure {α t : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hαt : 0 ≤ α * t) : HasFiniteBerezinMeasure α t μ := fun z ↦
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun w ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - w‖]))

/-- Extended (`ℝ≥0∞`-valued) $t$-Berezin transform of a Borel measure `μ` on `ℂ`. -/
def berezinMeasureENNReal (α t : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (α / π) * ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) ∂μ
/-- Definitional unfolding of `Complex.berezinMeasureENNReal`. -/
theorem berezinMeasureENNReal_def (α t : ℝ) (μ : Measure ℂ) :
    berezinMeasureENNReal α t μ = fun z : ℂ ↦ ENNReal.ofReal (α / π) *
      ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) ∂μ := rfl
@[simp, grind =] theorem berezinMeasureENNReal_apply (α t : ℝ) (μ : Measure ℂ) (z : ℂ) :
    berezinMeasureENNReal α t μ z = ENNReal.ofReal (α / π) *
      ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) ∂μ := rfl

/-- Real-valued $t$-Berezin transform of a Borel measure `μ` on `ℂ`. -/
def berezinMeasure (α t : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  (α / π) * ∫ w : ℂ, Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) ∂μ
/-- Definitional unfolding of `Complex.berezinMeasure`. -/
theorem berezinMeasure_def (α t : ℝ) (μ : Measure ℂ) :
    berezinMeasure α t μ = fun z : ℂ ↦
      (α / π) * ∫ w : ℂ, Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) ∂μ := rfl
@[simp, grind =] theorem berezinMeasure_apply (α t : ℝ) (μ : Measure ℂ) (z : ℂ) :
    berezinMeasure α t μ z = (α / π) * ∫ w : ℂ, Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) ∂μ := rfl

private lemma lowerSemicontinuous_lintegral_complex {F : ℂ → ℂ → ℝ≥0∞}
    (hmeas : ∀ z : ℂ, Measurable (F z))
    (hlsc : ∀ w : ℂ, LowerSemicontinuous (fun z : ℂ ↦ F z w)) (μ : Measure ℂ) :
    LowerSemicontinuous (fun z : ℂ ↦ ∫⁻ w : ℂ, F z w ∂μ) := by
  rw [lowerSemicontinuous_iff_le_liminf]; intro z
  exact (lintegral_mono fun w ↦ (hlsc w).le_liminf z).trans (lintegral_liminf_le hmeas)

/-- For any `α, t : ℝ` and Borel measure `μ` on `ℂ`, `berezinMeasureENNReal α t μ` is lower
semicontinuous. -/
theorem lowerSemicontinuous_berezinMeasureENNReal (α t : ℝ) (μ : Measure ℂ) :
    LowerSemicontinuous (berezinMeasureENNReal α t μ) := by
  have hlsc_int : LowerSemicontinuous
      (fun z : ℂ ↦ ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) ∂μ) :=
    lowerSemicontinuous_lintegral_complex (fun _ ↦ by fun_prop)
      (fun _ ↦ (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous) μ
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  change IsOpen (((fun x ↦ ENNReal.ofReal (α / π) * x) ∘
    fun z : ℂ ↦ ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) ∂μ) ⁻¹' Ioi y)
  rw [preimage_comp]
  by_cases hc : ENNReal.ofReal (α / π) = 0
  · simp [hc]
  · have hset : (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (α / π) * x) ⁻¹' Ioi y =
        Ioi (y / ENNReal.ofReal (α / π)) := by
      ext x; simp only [mem_preimage, mem_Ioi]
      exact ⟨ENNReal.div_lt_of_lt_mul', fun h ↦ by
        rw [mul_comm]; exact (ENNReal.div_lt_iff (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top)).mp h⟩
    rw [hset]; exact hlsc_int.isOpen_preimage _

/-- Measurability of `berezinMeasureENNReal α t μ` for any Borel measure `μ` on `ℂ`. -/
@[fun_prop] theorem measurable_berezinMeasureENNReal (α t : ℝ) (μ : Measure ℂ) :
    Measurable (berezinMeasureENNReal α t μ) :=
  (lowerSemicontinuous_berezinMeasureENNReal α t μ).measurable

/-- Nonnegativity of `berezinMeasure α t μ z` when `0 ≤ α`. -/
theorem berezinMeasure_nonneg {α : ℝ} (hα : 0 ≤ α) (t : ℝ) (μ : Measure ℂ) (z : ℂ) :
    0 ≤ berezinMeasure α t μ z :=
  mul_nonneg (div_nonneg hα Real.pi_nonneg) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- When `0 ≤ α` and `HasFiniteBerezinMeasure α t μ`, `(berezinMeasureENNReal α t μ z).toReal`
equals `berezinMeasure α t μ z`. -/
theorem toReal_berezinMeasureENNReal {α t : ℝ} (hα : 0 ≤ α) {μ : Measure ℂ}
    (hfin : HasFiniteBerezinMeasure α t μ) (z : ℂ) :
    (berezinMeasureENNReal α t μ z).toReal = berezinMeasure α t μ z := by
  rw [berezinMeasureENNReal_apply, berezinMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hα Real.pi_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal (hfin z) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]

/-- When `0 < α` and `HasFiniteBerezinMeasure α t μ`, `ENNReal.ofReal (berezinMeasure α t μ z)`
equals `berezinMeasureENNReal α t μ z`. -/
theorem ofReal_berezinMeasure {α t : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (hfin : HasFiniteBerezinMeasure α t μ) (z : ℂ) :
    ENNReal.ofReal (berezinMeasure α t μ z) = berezinMeasureENNReal α t μ z := by
  rw [berezinMeasure_apply, berezinMeasureENNReal_apply,
    ENNReal.ofReal_mul (div_nonneg hα.le Real.pi_nonneg),
    ofReal_integral_eq_lintegral_ofReal (hfin z) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

/-- For `α > 0`, `HasFiniteBerezinMeasure α t μ` holds if and only if
`berezinMeasureENNReal α t μ z < ∞` for every `z : ℂ`. -/
theorem hasFiniteBerezinMeasure_iff_berezinMeasureENNReal_lt_top {α t : ℝ} (hα : 0 < α)
    {μ : Measure ℂ} :
    HasFiniteBerezinMeasure α t μ ↔ ∀ z : ℂ, berezinMeasureENNReal α t μ z < ∞ := by
  rw [hasFiniteBerezinMeasure_iff]; refine forall_congr' fun z ↦ ?_
  have hc0 : ENNReal.ofReal (α / π) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [berezinMeasureENNReal_apply, ENNReal.mul_lt_top_iff]
  refine ⟨fun hint ↦ Or.inl ⟨ENNReal.ofReal_lt_top,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp hint.2⟩,
    fun hlt ↦ ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr ?_⟩⟩
  rcases hlt with ⟨_, h⟩ | h | h
  · exact h
  · exact absurd h hc0
  · simp_rw [neg_mul] at h ⊢; rw [h]; exact ENNReal.zero_lt_top

private lemma norm_corner_shift_sub_sq_le (z₀ z w : ℂ) (hzu : ‖z - z₀‖ ≤ 1) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hx : 0 ≤ s₁ * (w.re - z₀.re))
    (hy : 0 ≤ s₂ * (w.im - z₀.im)) :
    ‖(z₀ + (s₁ : ℂ) + (s₂ : ℂ) * Complex.I) - w‖ ^ 2 ≤ ‖z - w‖ ^ 2 + 2 := by
  obtain ⟨hre1, hre2⟩ := abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hzu)
  obtain ⟨him1, him2⟩ := abs_le.mp ((Complex.abs_im_le_norm (z - z₀)).trans hzu)
  simp only [Complex.sub_re, Complex.sub_im] at hre1 hre2 him1 him2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, sub_zero, add_zero]
  have hre_prod : (z.re - z₀.re) * (w.re - z₀.re) ≤ s₁ * (w.re - z₀.re) := by
    rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;> nlinarith
  have him_prod : (z.im - z₀.im) * (w.im - z₀.im) ≤ s₂ * (w.im - z₀.im) := by
    rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;> nlinarith
  nlinarith [sq_nonneg (z.re - z₀.re), sq_nonneg (z.im - z₀.im)]

/-- When `0 ≤ α * t` and `HasFiniteBerezinMeasure α t μ`, `berezinMeasure α t μ` is continuous on
`ℂ` (proved by dominating `z ∈ ball z₀ 1` by the four shifted Gaussians at `z₀ ± 1 ± I`). -/
theorem HasFiniteBerezinMeasure.continuous_berezinMeasure {α t : ℝ} (hαt : 0 ≤ α * t)
    {μ : Measure ℂ} (hfin : HasFiniteBerezinMeasure α t μ) :
    Continuous (berezinMeasure α t μ) := by
  rw [berezinMeasure_def]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  set β : ℝ := α * t / 2
  have hβ : 0 ≤ β := div_nonneg hαt zero_le_two
  let c (s₁ s₂ : ℝ) : ℂ := z₀ + (s₁ : ℂ) + (s₂ : ℂ) * Complex.I
  let bound : ℂ → ℝ := fun w ↦ Real.exp (2 * β) *
    (Real.exp (-β * ‖c 1 1 - w‖ ^ 2) + Real.exp (-β * ‖c 1 (-1) - w‖ ^ 2) +
      Real.exp (-β * ‖c (-1) 1 - w‖ ^ 2) + Real.exp (-β * ‖c (-1) (-1) - w‖ ^ 2))
  have hbound_int : Integrable bound μ :=
    ((((hfin (c 1 1)).add (hfin (c 1 (-1)))).add (hfin (c (-1) 1))).add
      (hfin (c (-1) (-1)))).const_mul (Real.exp (2 * β))
  refine continuousAt_of_dominated (.of_forall fun _ ↦ by fun_prop) ?_ hbound_int
    (.of_forall fun _ ↦ Continuous.continuousAt (by fun_prop))
  filter_upwards [ball_mem_nhds z₀ zero_lt_one] with z hz
  refine .of_forall fun w ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hzu : ‖z - z₀‖ ≤ 1 := by rw [mem_ball, dist_eq_norm] at hz; exact hz.le
  have hexp_le : ∀ {s₁ s₂ : ℝ}, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      0 ≤ s₁ * (w.re - z₀.re) → 0 ≤ s₂ * (w.im - z₀.im) →
      Real.exp (-β * ‖z - w‖ ^ 2) ≤ Real.exp (2 * β) * Real.exp (-β * ‖c s₁ s₂ - w‖ ^ 2) :=
    fun hs₁ hs₂ hx hy ↦ by
      have hc := norm_corner_shift_sub_sq_le z₀ z w hzu hs₁ hs₂ hx hy
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  dsimp only [bound]
  have hexp_nn : ∀ s₁ s₂ : ℝ, 0 ≤ Real.exp (2 * β) * Real.exp (-β * ‖c s₁ s₂ - w‖ ^ 2) :=
    fun _ _ ↦ by positivity
  rcases le_or_gt 0 (w.re - z₀.re) with hx | hx <;> rcases le_or_gt 0 (w.im - z₀.im) with hy | hy
  · linarith [hexp_le (s₁ := 1) (s₂ := 1) (by norm_num) (by norm_num) (by linarith) (by linarith),
      hexp_nn 1 (-1), hexp_nn (-1) 1, hexp_nn (-1) (-1)]
  · linarith [hexp_le (s₁ := 1) (s₂ := -1) (by norm_num) (by norm_num) (by linarith) (by linarith),
      hexp_nn 1 1, hexp_nn (-1) 1, hexp_nn (-1) (-1)]
  · linarith [hexp_le (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) (by linarith) (by linarith),
      hexp_nn 1 1, hexp_nn 1 (-1), hexp_nn (-1) (-1)]
  · linarith [hexp_le (s₁ := -1) (s₂ := -1) (by norm_num) (by norm_num) (by linarith) (by linarith),
      hexp_nn 1 1, hexp_nn 1 (-1), hexp_nn (-1) 1]

/-- Radon–Nikodym bridge between condition $(\mathrm{M})$ and condition $(\mathrm{I}_1)$ for
`α > 0` and an a.e. nonnegative `volume`-measurable density `φ : ℂ → ℝ`. -/
theorem satisfiesConditionM_withDensity_iff_satisfiesConditionI1 {α : ℝ} (hα : 0 < α) {φ : ℂ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : 0 ≤ᵐ[volume] φ) :
    SatisfiesConditionM α (volume.withDensity (fun w ↦ ENNReal.ofReal (φ w))) ↔
      SatisfiesConditionI1 α (fun w ↦ (φ w : ℂ)) := by
  rw [satisfiesConditionM_iff_integrable_exp_sub_sq,
    satisfiesConditionI1_iff_hasGaussianHeat_norm hα]
  simp only [Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas, true_and]
  refine forall_congr' fun z ↦ ?_
  rw [integrable_withDensity_iff_integrable_smul₀' hφ_meas.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [hφ_nn] with w hw
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hw, Complex.norm_real, Real.norm_of_nonneg hw]

/-- Radon–Nikodym bridge between `berezinMeasure` and `berezinFun` for `t > 0` and an a.e.
nonnegative `volume`-measurable density `φ : ℂ → ℝ`. -/
theorem berezinMeasure_withDensity_eq_berezinFun (α : ℝ) {t : ℝ} (ht : 0 < t) {φ : ℂ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : 0 ≤ᵐ[volume] φ) (z : ℂ) :
    ((berezinMeasure α t (volume.withDensity (fun w ↦ ENNReal.ofReal (φ w))) z : ℝ) : ℂ) =
      (2 / t : ℂ) * berezinFun α t (fun w ↦ (φ w : ℂ)) z := by
  rw [berezinMeasure_apply, berezinFun_apply, gaussianHeatTransform_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hφ_meas.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : (fun w : ℂ ↦ (ENNReal.ofReal (φ w)).toReal • Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2))
      =ᵐ[volume] fun w : ℂ ↦ φ w * Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) := by
    filter_upwards [hφ_nn] with w hw; simp [ENNReal.toReal_ofReal hw]
  rw [integral_congr_ae hae, show (fun w : ℂ ↦ (φ w : ℂ) *
      (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) : ℂ)) =
    fun w : ℂ ↦ ((φ w * Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) : ℝ) : ℂ) by ext w; push_cast; rfl,
    integral_complex_ofReal]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [ht0, hπ0]

/-- At `t = 2`, `berezinMeasure` on `volume.withDensity (fun w ↦ ENNReal.ofReal (φ w))` coincides
with `berezinFun α 2 (fun w ↦ (φ w : ℂ))`. -/
theorem berezinMeasure_two_withDensity_eq_berezinFun (α : ℝ) {φ : ℂ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : 0 ≤ᵐ[volume] φ) (z : ℂ) :
    ((berezinMeasure α 2 (volume.withDensity (fun w ↦ ENNReal.ofReal (φ w))) z : ℝ) : ℂ) =
      berezinFun α 2 (fun w ↦ (φ w : ℂ)) z := by
  simpa using berezinMeasure_withDensity_eq_berezinFun α zero_lt_two hφ_meas hφ_nn z
/-- At `t = 1`, `berezinMeasure` on `volume.withDensity (fun w ↦ ENNReal.ofReal (φ w))` equals
`2 * berezinFun α 1 (fun w ↦ (φ w : ℂ))`. -/
theorem berezinMeasure_one_withDensity_eq_berezinFun (α : ℝ) {φ : ℂ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : 0 ≤ᵐ[volume] φ) (z : ℂ) :
    ((berezinMeasure α 1 (volume.withDensity (fun w ↦ ENNReal.ofReal (φ w))) z : ℝ) : ℂ) =
      2 * berezinFun α 1 (fun w ↦ (φ w : ℂ)) z := by
  simpa using berezinMeasure_withDensity_eq_berezinFun α zero_lt_one hφ_meas hφ_nn z

/-! ### 3. Lower Ball Bounds and $L^p$ / $\ell^p$ Equivalences -/

/-- Lower ball bound in `ℝ≥0∞`: for `α > 0`, `t ≥ 0`, `δ : ℝ`, and `z : ℂ`,
`μ (ball z δ) ≤ ENNReal.ofReal ((π / α) * exp (α * t * δ ^ 2 / 2)) *
berezinMeasureENNReal α t μ z`. -/
theorem measure_ball_le_berezinMeasureENNReal {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (δ : ℝ)
    (μ : Measure ℂ) (z : ℂ) :
    μ (ball z δ) ≤
      ENNReal.ofReal ((π / α) * Real.exp (α * t * δ ^ 2 / 2)) * berezinMeasureENNReal α t μ z := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * t * δ ^ 2 / 2))
  let f : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (α / π) * ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2))
  have hf_meas : Measurable f := by fun_prop
  calc μ (ball z δ)
      = ∫⁻ _ in ball z δ, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one (ball z δ)).symm
    _ ≤ ∫⁻ w in ball z δ, C * f w ∂μ := by
        refine setLIntegral_mono (hf_meas.const_mul C) fun w hw ↦ ?_
        have hzw : ‖z - w‖ < δ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw
        have hsq : ‖z - w‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (z - w)]
        have hexp_arg : -(α * t * δ ^ 2 / 2) ≤ -(α * t / 2) * ‖z - w‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α * t / 2)]
        dsimp only [C, f]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 : ℝ)
            = ((π / α) * Real.exp (α * t * δ ^ 2 / 2)) *
                ((α / π) * Real.exp (-(α * t * δ ^ 2 / 2))) := by
              rw [mul_mul_mul_comm, div_mul_div_cancel₀ hα.ne', div_self Real.pi_pos.ne', one_mul,
                ← Real.exp_add]; simp
          _ ≤ ((π / α) * Real.exp (α * t * δ ^ 2 / 2)) *
                ((α / π) * Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity))
                (by positivity)
    _ ≤ ∫⁻ w : ℂ, C * f w ∂μ := setLIntegral_le_lintegral _ _
    _ = C * berezinMeasureENNReal α t μ z := by
        rw [lintegral_const_mul _ hf_meas, berezinMeasureENNReal_apply,
          lintegral_const_mul _ (by fun_prop)]

/-- Every measure `μ` satisfying `HasFiniteBerezinMeasure α t μ` (`α > 0`, `t ≥ 0`) assigns finite
mass `μ (ball z δ) < ∞` to every open ball in `ℂ`. -/
theorem HasFiniteBerezinMeasure.measure_ball_lt_top {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    {μ : Measure ℂ} (hfin : HasFiniteBerezinMeasure α t μ) (z : ℂ) (δ : ℝ) : μ (ball z δ) < ∞ :=
  (measure_ball_le_berezinMeasureENNReal hα ht δ μ z).trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ((hasFiniteBerezinMeasure_iff_berezinMeasureENNReal_lt_top hα).mp hfin z))
/-- Every measure `μ` satisfying `HasFiniteBerezinMeasure α t μ` (`α > 0`, `t ≥ 0`) is locally
finite. -/
theorem HasFiniteBerezinMeasure.isLocallyFiniteMeasure {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    {μ : Measure ℂ} (hfin : HasFiniteBerezinMeasure α t μ) : IsLocallyFiniteMeasure μ :=
  ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z zero_lt_one, hfin.measure_ball_lt_top hα ht z 1⟩⟩
/-- Real-valued lower ball bound when `HasFiniteBerezinMeasure α t μ` holds (`α > 0`, `t ≥ 0`). -/
theorem HasFiniteBerezinMeasure.toReal_measure_ball_le {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    {μ : Measure ℂ} (hfin : HasFiniteBerezinMeasure α t μ) (δ : ℝ) (z : ℂ) :
    (μ (ball z δ)).toReal ≤ (π / α) * Real.exp (α * t * δ ^ 2 / 2) * berezinMeasure α t μ z := by
  have hlt : ENNReal.ofReal ((π / α) * Real.exp (α * t * δ ^ 2 / 2)) *
      berezinMeasureENNReal α t μ z ≠ ∞ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteBerezinMeasure_iff_berezinMeasureENNReal_lt_top hα).mp hfin z)).ne
  have htr := ENNReal.toReal_mono hlt (measure_ball_le_berezinMeasureENNReal hα ht δ μ z)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    toReal_berezinMeasureENNReal hα.le hfin] at htr

private lemma lowerSemicontinuous_measure_ball (μ : Measure ℂ) (δ : ℝ) :
    LowerSemicontinuous (fun z : ℂ ↦ μ (ball z δ)) := by
  have hind : ∀ z w : ℂ, (ball w δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
      (ball z δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := fun z w ↦ by
    by_cases hw : w ∈ ball z δ
    · simp [hw, mem_ball_comm.mp hw]
    · simp [hw, show z ∉ ball w δ from fun h ↦ hw (mem_ball_comm.mp h)]
  have heq : (fun z : ℂ ↦ μ (ball z δ)) =
      fun z : ℂ ↦ ∫⁻ w : ℂ, (ball w δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ :=
    funext fun z ↦ (lintegral_indicator_one measurableSet_ball).symm.trans
      (lintegral_congr fun w ↦ (hind z w).symm)
  rw [heq]
  exact lowerSemicontinuous_lintegral_complex
    (fun z ↦ funext (hind z) ▸ measurable_const.indicator measurableSet_ball)
    (fun w ↦ isOpen_ball.lowerSemicontinuous_indicator zero_le_one) μ

private lemma measurable_measure_ball (μ : Measure ℂ) (δ : ℝ) :
    Measurable (fun z : ℂ ↦ μ (ball z δ)) := (lowerSemicontinuous_measure_ball μ δ).measurable

private lemma isLocallyFiniteMeasure_of_eLpNorm_measure_ball_lt_top {δ : ℝ} (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hlt : eLpNorm (fun z : ℂ ↦ μ (ball z δ)) p volume < ∞) :
    IsLocallyFiniteMeasure μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hm := (measurable_measure_ball μ δ).aestronglyMeasurable (μ := volume)
  refine ⟨fun w₀ ↦ ⟨ball w₀ (δ / 2), ball_mem_nhds w₀ (half_pos hδ), ?_⟩⟩
  by_contra! htop; rw [top_le_iff] at htop
  have hconst_top : ∀ z ∈ ball w₀ (δ / 2), μ (ball z δ) = ∞ := fun z hz ↦
    top_unique (htop ▸ measure_mono fun ζ hζ ↦ by
      rw [mem_ball] at hz hζ ⊢; linarith [dist_triangle ζ w₀ z, dist_comm z w₀])
  have hvol_pos : 0 < volume (ball w₀ (δ / 2)) := measure_ball_pos volume w₀ (half_pos hδ)
  by_cases hptop : p = ∞
  · subst hptop; rw [eLpNorm_exponent_top hm, eLpNormEssSup] at hlt
    have hle : ∞ ≤ essSup (fun z : ℂ ↦ ‖μ (ball z δ)‖ₑ) volume := by
      rw [essSup_eq_sInf]; refine le_sInf fun a ha ↦ ?_
      by_contra! ha_lt
      refine hvol_pos.ne' (measure_mono_null (fun z hz ↦ ?_) ha)
      rw [Set.mem_ofPred_eq, hconst_top z hz]; exact ha_lt
    exact (hle.trans_lt hlt).false
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm] at hlt
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hint_top : (∫⁻ z : ℂ, ‖μ (ball z δ)‖ₑ ^ p.toReal ∂volume) = ∞ := top_unique <|
      calc (∞ : ℝ≥0∞)
          = ∞ * volume (ball w₀ (δ / 2)) := (ENNReal.top_mul hvol_pos.ne').symm
        _ = ∫⁻ _ in ball w₀ (δ / 2), (∞ : ℝ≥0∞) ∂volume := (setLIntegral_const _ ∞).symm
        _ ≤ ∫⁻ z in ball w₀ (δ / 2), ‖μ (ball z δ)‖ₑ ^ p.toReal ∂volume :=
            setLIntegral_mono' measurableSet_ball fun z hz ↦ by
              rw [hconst_top z hz]; change ∞ ≤ (∞ : ℝ≥0∞) ^ p.toReal
              rw [ENNReal.top_rpow_of_pos hq_pos]
        _ ≤ ∫⁻ z : ℂ, ‖μ (ball z δ)‖ₑ ^ p.toReal ∂volume := setLIntegral_le_lintegral _ _
    rw [hint_top, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl _ hlt

private lemma exists_finset_ball_cover {r δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℂ, ∀ a₀ : ℂ, ball a₀ r ⊆ ⋃ u ∈ F, ball (a₀ + u) δ := by
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
    (fun u : ℂ ↦ ball u δ) (fun _ ↦ isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self hδ⟩)
  refine ⟨F, fun a₀ w hw ↦ ?_⟩
  have hw0 : w - a₀ ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hw; exact hw.le
  rcases mem_iUnion₂.mp (hF hw0) with ⟨u, huF, hwu⟩
  exact mem_iUnion₂.mpr ⟨u, huF, by
    rw [mem_ball, dist_eq_norm] at hwu ⊢; rwa [show w - (a₀ + u) = (w - a₀) - u by ring]⟩

private lemma memℓp_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {p : ℝ≥0∞}
    (hf : ∀ u ∈ S, Memℓp (f u) p) : Memℓp (fun k : ℕ ↦ ∑ u ∈ S, f u k) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero_mem_ℓp'
  | insert u₀ S' hu₀ ih =>
      simp only [Finset.forall_mem_insert] at hf
      exact (hf.1.add (ih hf.2)).mono' fun k ↦ by simp [Finset.sum_insert hu₀]

private lemma memℓp_lattice_of_memLp_measure_ball {r δ : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a)
    (hδ : 0 < δ) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure ℂ} [IsLocallyFiniteMeasure μ]
    (hLp : MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume) :
    Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_ball_cover (r := r) (half_pos hδ)
  have hshift : ∀ u : ℂ, Memℓp (fun k : ℕ ↦ (μ (ball (a k + u) (δ / 2))).toReal) p := fun u ↦ by
    set b : ℕ → ℝ := fun k ↦ (μ (ball (a k + u) (δ / 2))).toReal
    set g : ℂ → ℝ := fun w ↦ (μ (ball w δ)).toReal
    have hg_meas : AEStronglyMeasurable g volume := hLp.aestronglyMeasurable
    have hb_le_g : ∀ k : ℕ, ∀ w ∈ ball (a k + u) (δ / 2), b k ≤ g w := fun k w hw ↦
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono fun ζ hζ ↦ by
        rw [mem_ball] at hw hζ ⊢; linarith [dist_triangle ζ (a k + u) w, dist_comm w (a k + u)])
    by_cases hptop : p = ∞
    · subst hptop
      set C : ℝ := (eLpNorm g ∞ volume).toReal
      have hae : ∀ᵐ w : ℂ ∂volume, ‖g w‖ ≤ C := by
        filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with w hw
        simpa [toReal_eNorm] using
          ENNReal.toReal_mono hLp.eLpNorm_lt_top.ne (hw.trans eLpNormEssSup_le_eLpNorm_top)
      refine memℓp_infty ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩
      dsimp only [b]; rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      by_contra! hgt
      refine (measure_ball_pos volume (a k + u) (half_pos hδ)).ne'
        (measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hae))
      exact not_le.mpr (hgt.trans_le ((hb_le_g k w hw).trans (le_abs_self _)))
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      set q : ℝ := p.toReal
      have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hptop
      have hI_lt : (∫⁻ w : ℂ, ‖g w‖ₑ ^ q ∂volume) < ∞ := by
        have heLp : eLpNorm g p volume < ∞ := hLp.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_meas] at heLp
        exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq_pos)).mp heLp
      obtain ⟨m, hm⟩ := ha.2.2.2 (δ / 2) (half_pos hδ)
      set V : ℝ := π * (δ / 2) ^ 2
      have hV_pos : 0 < V := by positivity
      refine memℓp_gen (summable_of_sum_le (fun _ ↦ by positivity)
        (c := (m : ℝ) * (∫⁻ w : ℂ, ‖g w‖ₑ ^ q ∂volume).toReal / V) fun s ↦ ?_)
      have hs_enn : (∑ k ∈ s, ENNReal.ofReal (‖b k‖ ^ q)) * ENNReal.ofReal V ≤
          (m : ℝ≥0∞) * ∫⁻ w : ℂ, ‖g w‖ₑ ^ q ∂volume := by
        calc (∑ k ∈ s, ENNReal.ofReal (‖b k‖ ^ q)) * ENNReal.ofReal V
            = ∑ k ∈ s, ENNReal.ofReal (‖b k‖ ^ q) * volume (ball (a k + u) (δ / 2)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [volume_ball_complex _ (half_pos hδ).le]
          _ ≤ ∑ k ∈ s, ∫⁻ w in ball (a k + u) (δ / 2), ‖g w‖ₑ ^ q ∂volume := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [← setLIntegral_const (ball (a k + u) (δ / 2))]
              refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
              have hb_nn : 0 ≤ b k := ENNReal.toReal_nonneg
              rw [Real.norm_of_nonneg hb_nn, ← ENNReal.ofReal_rpow_of_nonneg hb_nn hq_pos.le]
              refine ENNReal.rpow_le_rpow ?_ hq_pos.le
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal ((hb_le_g k w hw).trans (le_abs_self _))
          _ = ∫⁻ w : ℂ, (∑ k ∈ s, (ball (a k + u) (δ / 2)).indicator
                (fun ζ ↦ ‖g ζ‖ₑ ^ q) w) ∂volume := by
              simp_rw [← lintegral_indicator measurableSet_ball]
              exact (lintegral_finsetSum' s fun k _ ↦
                ((hg_meas.eNorm.pow_const q).indicator measurableSet_ball)).symm
          _ ≤ ∫⁻ w : ℂ, (m : ℝ≥0∞) * ‖g w‖ₑ ^ q ∂volume := by
              refine lintegral_mono fun w ↦ ?_
              have hcard_le : (s.filter fun k ↦ w ∈ ball (a k + u) (δ / 2)).card ≤ m := by
                have hfin_wu := (hm (w - u)).1
                have hsub : s.filter (fun k ↦ w ∈ ball (a k + u) (δ / 2)) ⊆
                    hfin_wu.toFinset := fun k hk ↦ by
                  rw [Finset.mem_filter] at hk
                  rw [hfin_wu.mem_toFinset, Set.mem_ofPred_eq, mem_ball, dist_eq_norm]
                  have hk2 := hk.2; rw [mem_ball, dist_eq_norm] at hk2
                  rwa [show w - u - a k = w - (a k + u) by ring]
                exact (Finset.card_le_card hsub).trans
                  (by rw [← Set.ncard_eq_toFinset_card _ hfin_wu]; exact (hm (w - u)).2)
              simp_rw [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              gcongr
          _ = (m : ℝ≥0∞) * ∫⁻ w : ℂ, ‖g w‖ₑ ^ q ∂volume :=
              lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hI_lt.ne) hs_enn
      rw [ENNReal.toReal_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ENNReal.toReal_ofReal hV_pos.le, ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
      rwa [le_div_iff₀ hV_pos]
  refine (memℓp_finset_sum F (fun u _ ↦ hshift u)).mono fun k ↦ ?_
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hcov_k : μ (ball (a k) r) ≤ ∑ u ∈ F, μ (ball (a k + u) (δ / 2)) :=
    (measure_mono (hF (a k))).trans (measure_biUnion_finset_le F _)
  exact (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top).ne
    hcov_k).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne)

private lemma berezinMeasureENNReal_le_lattice_tsum {α t r : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    {a : ℕ → ℂ} (ha : IsPlanarLattice r a) (μ : Measure ℂ) (z : ℂ) :
    berezinMeasureENNReal α t μ z ≤
      ENNReal.ofReal ((α / π) * Real.exp (α * t * r ^ 2 / 2)) *
        ∑' k : ℕ, μ (ball (a k) r) *
          ENNReal.ofReal (Real.exp (-(α * t / 4) * ‖z - a k‖ ^ 2)) := by
  set β : ℝ := α * t / 4
  have hβ : 0 ≤ β := by positivity
  let f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2))
  have hl_le : (∫⁻ w : ℂ, f w ∂μ) ≤
      ENNReal.ofReal (Real.exp (α * t * r ^ 2 / 2)) *
        ∑' k : ℕ, μ (ball (a k) r) * ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) := by
    calc (∫⁻ w : ℂ, f w ∂μ)
        = (μ.withDensity f) univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = (μ.withDensity f) (⋃ k : ℕ, ball (a k) r) := by rw [ha.iUnion_ball_eq_univ]
      _ ≤ ∑' k : ℕ, (μ.withDensity f) (ball (a k) r) := measure_iUnion_le _
      _ = ∑' k : ℕ, ∫⁻ w in ball (a k) r, f w ∂μ := by
            congr 1; ext k; rw [withDensity_apply _ measurableSet_ball]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (α * t * r ^ 2 / 2)) *
            (μ (ball (a k) r) * ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2))) := by
          refine tsum_le_tsum fun k ↦ ?_
          refine (setLIntegral_mono' (g := fun _ ↦
            ENNReal.ofReal (Real.exp (α * t * r ^ 2 / 2)) *
              ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)))
            measurableSet_ball fun w hw ↦ ?_).trans_eq ?_
          · have hwk : ‖w - a k‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
            have hsq : ‖z - a k‖ ^ 2 ≤ 2 * ‖z - w‖ ^ 2 + 2 * r ^ 2 := by
              nlinarith [norm_sub_sq_le_two_mul_add_two_mul z w (a k), norm_nonneg (w - a k),
                ha.pos]
            have hmul := mul_le_mul_of_nonneg_left hsq hβ
            have hβ_eq : α * t = 4 * β := by dsimp only [β]; ring
            dsimp only [f]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hβ_eq]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
          · rw [setLIntegral_const, mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (-β * _)))]
      _ = ENNReal.ofReal (Real.exp (α * t * r ^ 2 / 2)) *
            ∑' k : ℕ, μ (ball (a k) r) * ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) :=
          ENNReal.tsum_mul_left
  rw [berezinMeasureENNReal_apply]
  exact (mul_le_mul_right hl_le _).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hα Real.pi_nonneg)])

private lemma hasFiniteBerezinMeasure_and_le_tsum_of_memℓp_infty {α t r : ℝ} (hα : 0 < α)
    (ht : 0 < t) {a : ℕ → ℂ} (ha : IsPlanarLattice r a) {μ : Measure ℂ}
    (hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞)
    (hℓtop : Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) ∞) :
    HasFiniteBerezinMeasure α t μ ∧
      (∀ z : ℂ, Summable (fun k : ℕ ↦ (μ (ball (a k) r)).toReal *
        Real.exp (-(α * t / 4) * ‖z - a k‖ ^ 2))) ∧
      ∀ z : ℂ, berezinMeasure α t μ z ≤ (α / π) * Real.exp (α * t * r ^ 2 / 2) *
        ∑' k : ℕ, (μ (ball (a k) r)).toReal * Real.exp (-(α * t / 4) * ‖z - a k‖ ^ 2) := by
  set c : ℕ → ℝ := fun k ↦ (μ (ball (a k) r)).toReal
  set β : ℝ := α * t / 4
  obtain ⟨C₀, hC₀⟩ := memℓp_infty_iff.mp hℓtop
  set C : ℝ := max C₀ 0
  have hc_le : ∀ k : ℕ, c k ≤ C := fun k ↦
    ((le_abs_self (c k)).trans (hC₀ ⟨k, rfl⟩)).trans (le_max_left C₀ 0)
  have hsumm : ∀ z : ℂ, Summable (fun k : ℕ ↦ c k * Real.exp (-β * ‖z - a k‖ ^ 2)) := fun z ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right (hc_le k) (Real.exp_pos _).le)
      ((ha.summable_exp_neg_mul_norm_sub_sq (by positivity) z).mul_left C)
  have htsum_enn : ∀ z : ℂ,
      (∑' k : ℕ, μ (ball (a k) r) * ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2))) =
        ENNReal.ofReal (∑' k : ℕ, c k * Real.exp (-β * ‖z - a k‖ ^ 2)) := fun z ↦
    (tsum_congr fun k ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hball_fin k).ne]).symm
      |>.trans (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumm z)).symm
  have hfin : HasFiniteBerezinMeasure α t μ :=
    (hasFiniteBerezinMeasure_iff_berezinMeasureENNReal_lt_top hα).mpr fun z ↦
      (berezinMeasureENNReal_le_lattice_tsum hα.le ht.le ha μ z).trans_lt
        (by rw [htsum_enn z]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ⟨hfin, hsumm, fun z ↦ ?_⟩
  have hle_enn := berezinMeasureENNReal_le_lattice_tsum hα.le ht.le ha μ z
  rw [htsum_enn z, ← ENNReal.ofReal_mul (by positivity)] at hle_enn
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [toReal_berezinMeasureENNReal hα.le hfin z, ENNReal.toReal_ofReal (by positivity)] at htr

private lemma memLp_berezinMeasure_of_memℓp {α t r : ℝ} (hα : 0 < α) (ht : 0 < t) {a : ℕ → ℂ}
    (ha : IsPlanarLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure ℂ}
    (hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞)
    (hℓp : Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p) :
    HasFiniteBerezinMeasure α t μ ∧ MemLp (berezinMeasure α t μ) p volume := by
  set c : ℕ → ℝ := fun k ↦ (μ (ball (a k) r)).toReal
  set β : ℝ := α * t / 4
  have hβ : 0 < β := by positivity
  obtain ⟨hfin, hsumm_cK, hberezin_le⟩ := hasFiniteBerezinMeasure_and_le_tsum_of_memℓp_infty
    hα ht ha hball_fin (hℓp.of_exponent_ge le_top)
  refine ⟨hfin, ?_⟩
  have hcont : Continuous (berezinMeasure α t μ) := hfin.continuous_berezinMeasure (by positivity)
  obtain ⟨M, hM_pos, hM⟩ := exists_tsum_exp_le_of_isPlanarLattice ha hβ
  set A : ℝ := (α / π) * Real.exp (α * t * r ^ 2 / 2)
  by_cases hptop : p = ∞
  · subst hptop
    obtain ⟨C₀, hC₀⟩ := memℓp_infty_iff.mp hℓp
    set C : ℝ := max C₀ 0
    refine memLp_top_of_bound hcont.aestronglyMeasurable (A * (C * M)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (berezinMeasure_nonneg hα.le t μ z)]
    refine (hberezin_le z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (∑' k : ℕ, c k * Real.exp (-β * ‖z - a k‖ ^ 2))
        ≤ ∑' k : ℕ, C * Real.exp (-β * ‖z - a k‖ ^ 2) :=
          (hsumm_cK z).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_right
              (((le_abs_self (c k)).trans (hC₀ ⟨k, rfl⟩)).trans (le_max_left C₀ 0))
              (Real.exp_pos _).le)
            ((hM z).1.mul_left C)
      _ = C * ∑' k : ℕ, Real.exp (-β * ‖z - a k‖ ^ 2) := tsum_mul_left
      _ ≤ C * M := mul_le_mul_of_nonneg_left (hM z).2 (le_max_right C₀ 0)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    set q : ℝ := p.toReal
    have hq_ge : 1 ≤ q := by simpa using ENNReal.toReal_mono hptop hp
    have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge
    rw [memLp_iff_eLpNorm_of_ne_zero hp0,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont.aestronglyMeasurable,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq_pos)]
    have hpt_rpow : ∀ z : ℂ,
        ‖berezinMeasure α t μ z‖ₑ ^ q ≤
          (ENNReal.ofReal A ^ q * ENNReal.ofReal M ^ (q - 1)) *
            ∑' k : ℕ, ENNReal.ofReal (c k ^ q) *
              ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) := fun z ↦ by
      let w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2))
      let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (c k)
      have htsum_rpow : (∑' k : ℕ, w k * f k) ^ q ≤
          ENNReal.ofReal M ^ (q - 1) * ∑' k : ℕ, f k ^ q * w k := by
        have hfin_n : ∀ n : ℕ, (∑ k ∈ Finset.range n, w k * f k) ^ q ≤
            ENNReal.ofReal M ^ (q - 1) * ∑' k : ℕ, f k ^ q * w k := fun n ↦ by
          have hhold := ENNReal.rpow_le_rpow
            (ENNReal.inner_le_weight_mul_Lp_of_nonneg (Finset.range n) hq_ge w f) hq_pos.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (1 - q⁻¹) * q = q - 1 by field_simp [hq_pos.ne'],
            inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one] at hhold
          refine hhold.trans (mul_le_mul ?_ ?_ zero_le zero_le)
          · refine ENNReal.rpow_le_rpow ?_ (sub_nonneg.mpr hq_ge)
            calc (∑ k ∈ Finset.range n, w k)
                ≤ ∑' k : ℕ, w k := sum_le_tsum _
              _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (-β * ‖z - a k‖ ^ 2)) :=
                  (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) (hM z).1).symm
              _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hM z).2
          · refine (sum_le_tsum (Finset.range n)).trans_eq ?_
            congr 1; ext k; exact mul_comm _ _
        exact le_of_tendsto'
          (((ENNReal.continuous_rpow_const).tendsto _).comp
            (ENNReal.tendsto_nat_tsum fun k ↦ w k * f k)) hfin_n
      have hen : ‖berezinMeasure α t μ z‖ₑ ≤ ENNReal.ofReal A * ∑' k : ℕ, w k * f k := by
        rw [← ofReal_norm, Real.norm_of_nonneg (berezinMeasure_nonneg hα.le t μ z)]
        refine (ENNReal.ofReal_le_ofReal (hberezin_le z)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumm_cK z)]
        congr 2; ext k; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
      calc ‖berezinMeasure α t μ z‖ₑ ^ q
          ≤ (ENNReal.ofReal A * ∑' k : ℕ, w k * f k) ^ q := ENNReal.rpow_le_rpow hen hq_pos.le
        _ = ENNReal.ofReal A ^ q * (∑' k : ℕ, w k * f k) ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
        _ ≤ ENNReal.ofReal A ^ q *
              (ENNReal.ofReal M ^ (q - 1) * ∑' k : ℕ, f k ^ q * w k) := by gcongr
        _ = (ENNReal.ofReal A ^ q * ENNReal.ofReal M ^ (q - 1)) *
              ∑' k : ℕ, ENNReal.ofReal (c k ^ q) *
                ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) := by
            rw [← mul_assoc]; congr 1; congr 1; ext k; dsimp only [f, w]
            rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le]
    have hc_ne_top : ENNReal.ofReal A ^ q * ENNReal.ofReal M ^ (q - 1) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq_ge) ENNReal.ofReal_ne_top)
    refine (lintegral_mono hpt_rpow).trans_lt ?_
    rw [lintegral_const_mul' _ _ hc_ne_top, lintegral_tsum (fun _ ↦ by fun_prop)]
    have h_int_k : ∀ k : ℕ, (∫⁻ z : ℂ, ENNReal.ofReal (c k ^ q) *
        ENNReal.ofReal (Real.exp (-β * ‖z - a k‖ ^ 2)) ∂volume) =
        ENNReal.ofReal (c k ^ q) * ENNReal.ofReal (π / β) := fun k ↦ by
      rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_exp_neg_mul_norm_sub_sq_planar hβ (a k)).congr
          (.of_forall fun z ↦ by simp only [norm_sub_rev]))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact congrArg (ENNReal.ofReal (c k ^ q) * ENNReal.ofReal ·)
        ((integral_congr_ae (.of_forall fun z ↦ by simp only [norm_sub_rev])).trans
          (integral_exp_neg_mul_norm_sub_sq_planar hβ (a k)))
    simp_rw [h_int_k, ENNReal.tsum_mul_right]
    have hsumm_cq : Summable (fun k : ℕ ↦ c k ^ q) :=
      (hℓp.summable hq_pos).congr fun k ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_cq]
    exact ENNReal.mul_lt_top hc_ne_top.lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Five-way $L^p$ / $\ell^p$ equivalence for positive Borel measures on $\mathbb{C}$ (`α > 0`,
`t > 0`, `δ > 0`, `1 ≤ p ≤ ∞`, and any planar `r`-lattice `a`), free of `toReal`/Bochner junk
values across arbitrary `μ : Measure ℂ`. -/
theorem berezinMeasure_memLp_tfae {α t δ r : ℝ} {a : ℕ → ℂ} (hα : 0 < α) (ht : 0 < t)
    (hδ : 0 < δ) (ha : IsPlanarLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    List.TFAE
      [eLpNorm (berezinMeasureENNReal α t μ) p volume < ∞,
       HasFiniteBerezinMeasure α t μ ∧ MemLp (berezinMeasure α t μ) p volume,
       eLpNorm (fun z : ℂ ↦ μ (ball z δ)) p volume < ∞,
       IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume,
       (∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p] := by
  tfae_have 2 → 1
  | ⟨hfin, hLp⟩ => by
    have heq : berezinMeasureENNReal α t μ = ENNReal.ofReal ∘ berezinMeasure α t μ :=
      funext fun z ↦ (ofReal_berezinMeasure hα hfin z).symm
    rw [heq, eLpNorm_ofReal _ (ae_of_all _ (berezinMeasure_nonneg hα.le t μ))]
    exact hLp.eLpNorm_lt_top
  tfae_have 1 → 3
  | hlt => by
    let c : ℝ≥0 := ⟨(π / α) * Real.exp (α * t * δ ^ 2 / 2), by positivity⟩
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := volume)
      (g := berezinMeasureENNReal α t μ) (c := c)
      (measurable_measure_ball μ δ).aestronglyMeasurable (.of_forall fun z ↦ ?_) p).trans_lt
      (ENNReal.smul_def c (eLpNorm (berezinMeasureENNReal α t μ) p volume) ▸
        ENNReal.mul_lt_top ENNReal.coe_lt_top hlt)
    change μ (ball z δ) ≤ (c : ℝ≥0∞) * berezinMeasureENNReal α t μ z
    rw [show (c : ℝ≥0∞) = ENNReal.ofReal ((π / α) * Real.exp (α * t * δ ^ 2 / 2)) from
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm]
    exact measure_ball_le_berezinMeasureENNReal hα ht.le δ μ z
  tfae_have 3 → 4
  | hlt => by
    have hloc := isLocallyFiniteMeasure_of_eLpNorm_measure_ball_lt_top hδ hp hlt
    refine ⟨hloc, ?_⟩
    have heq : (fun z : ℂ ↦ μ (ball z δ)) = ENNReal.ofReal ∘ fun z : ℂ ↦ (μ (ball z δ)).toReal :=
      funext fun z ↦ (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne',
      ← eLpNorm_ofReal _ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg), ← heq]
    exact hlt
  tfae_have 4 → 5
  | ⟨hloc, hLp⟩ => ⟨fun _ ↦ measure_ball_lt_top, memℓp_lattice_of_memLp_measure_ball ha hδ hp hLp⟩
  tfae_have 5 → 2
  | ⟨hball_fin, hℓp⟩ => memLp_berezinMeasure_of_memℓp hα ht ha hp hball_fin hℓp
  tfae_finish

/-- Extended vs. real $L^p$ characterization of `berezinMeasure` (`α > 0`, `t > 0`, `1 ≤ p`). -/
theorem eLpNorm_berezinMeasureENNReal_lt_top_iff_memLp {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    eLpNorm (berezinMeasureENNReal α t μ) p volume < ∞ ↔
      HasFiniteBerezinMeasure α t μ ∧ MemLp (berezinMeasure α t μ) p volume :=
  (berezinMeasure_memLp_tfae hα ht zero_lt_one (isPlanarLattice_planarGridLattice zero_lt_one)
    hp μ).out 1 2
/-- Extended vs. real $L^p$ characterization of moving ball masses `z ↦ μ (ball z δ)`. -/
theorem eLpNorm_measure_ball_lt_top_iff_memLp {δ : ℝ} (hδ : 0 < δ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ : Measure ℂ) :
    eLpNorm (fun z : ℂ ↦ μ (ball z δ)) p volume < ∞ ↔
      IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume :=
  (berezinMeasure_memLp_tfae zero_lt_one zero_lt_one hδ
    (isPlanarLattice_planarGridLattice zero_lt_one) hp μ).out 3 4
/-- Equivalence between `berezinMeasure α t μ ∈ L^p(ℂ, dA)` and `z ↦ μ (ball z δ) ∈ L^p(ℂ, dA)`. -/
theorem memLp_berezinMeasure_iff_memLp_measure_ball {α t δ : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hδ : 0 < δ) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    (HasFiniteBerezinMeasure α t μ ∧ MemLp (berezinMeasure α t μ) p volume) ↔
      (IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume) :=
  (berezinMeasure_memLp_tfae hα ht hδ (isPlanarLattice_planarGridLattice zero_lt_one) hp μ).out 2 4
/-- Equivalence between `berezinMeasure α t μ ∈ L^p(ℂ, dA)` and `{μ (ball (a k) r)}_k ∈ ℓ^p`. -/
theorem memLp_berezinMeasure_iff_memℓp {α t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α) (ht : 0 < t)
    (ha : IsPlanarLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    (HasFiniteBerezinMeasure α t μ ∧ MemLp (berezinMeasure α t μ) p volume) ↔
      ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p) :=
  (berezinMeasure_memLp_tfae hα ht zero_lt_one ha hp μ).out 2 5
/-- Equivalence between `z ↦ μ (ball z δ) ∈ L^p(ℂ, dA)` and `{μ (ball (a k) r)}_k ∈ ℓ^p`. -/
theorem memLp_measure_ball_iff_memℓp {δ r : ℝ} {a : ℕ → ℂ} (hδ : 0 < δ)
    (ha : IsPlanarLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    (IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume) ↔
      ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p) :=
  (berezinMeasure_memLp_tfae zero_lt_one zero_lt_one hδ ha hp μ).out 4 5
/-- Equivalence between `eLpNorm (berezinMeasureENNReal α t μ) p volume < ∞` and
`{μ (ball (a k) r)}_k ∈ ℓ^p`. -/
theorem eLpNorm_berezinMeasureENNReal_lt_top_iff_memℓp {α t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α)
    (ht : 0 < t) (ha : IsPlanarLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    eLpNorm (berezinMeasureENNReal α t μ) p volume < ∞ ↔
      ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p) :=
  (berezinMeasure_memLp_tfae hα ht zero_lt_one ha hp μ).out 1 5
/-- Scale invariance of $L^p$ membership of `berezinMeasure` across `s > 0` and `t > 0`. -/
theorem memLp_berezinMeasure_iff {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (μ : Measure ℂ) :
    (HasFiniteBerezinMeasure α s μ ∧ MemLp (berezinMeasure α s μ) p volume) ↔
      (HasFiniteBerezinMeasure α t μ ∧ MemLp (berezinMeasure α t μ) p volume) := by
  have hgrid := isPlanarLattice_planarGridLattice zero_lt_one
  rw [memLp_berezinMeasure_iff_memℓp hα hs hgrid hp μ,
    memLp_berezinMeasure_iff_memℓp hα ht hgrid hp μ]
/-- For finite `μ`, `berezinMeasure α s μ ∈ L^p` iff `berezinMeasure α t μ ∈ L^p`. -/
theorem memLp_berezinMeasure_iff_of_isFiniteMeasure {α s t : ℝ} (hα : 0 < α) (hs : 0 < s)
    (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MemLp (berezinMeasure α s μ) p volume ↔ MemLp (berezinMeasure α t μ) p volume :=
  ⟨fun h ↦ ((memLp_berezinMeasure_iff hα hs ht hp μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα hs).le, h⟩).2,
    fun h ↦ ((memLp_berezinMeasure_iff hα hs ht hp μ).mpr
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩).2⟩
/-- For finite `μ`, `berezinMeasure α t μ ∈ L^p` iff `z ↦ (μ (ball z δ)).toReal ∈ L^p`. -/
theorem memLp_berezinMeasure_iff_memLp_measure_ball_of_isFiniteMeasure {α t δ : ℝ} (hα : 0 < α)
    (ht : 0 < t) (hδ : 0 < δ) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MemLp (berezinMeasure α t μ) p volume ↔
      MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume :=
  ⟨fun h ↦ ((memLp_berezinMeasure_iff_memLp_measure_ball hα ht hδ hp μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩).2,
    fun h ↦ ((memLp_berezinMeasure_iff_memLp_measure_ball hα ht hδ hp μ).mpr
      ⟨inferInstance, h⟩).2⟩
/-- For finite `μ`, `berezinMeasure α t μ ∈ L^p` iff `{μ (ball (a k) r)}_k ∈ ℓ^p`. -/
theorem memLp_berezinMeasure_iff_memℓp_of_isFiniteMeasure {α t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α)
    (ht : 0 < t) (ha : IsPlanarLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ)
    [IsFiniteMeasure μ] :
    MemLp (berezinMeasure α t μ) p volume ↔ Memℓp (fun k ↦ (μ (ball (a k) r)).toReal) p :=
  ⟨fun h ↦ ((memLp_berezinMeasure_iff_memℓp hα ht ha hp μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩).2,
    fun h ↦ ((memLp_berezinMeasure_iff_memℓp hα ht ha hp μ).mpr ⟨fun _ ↦ measure_lt_top μ _, h⟩).2⟩

/-- Any Borel measure `μ` on `ℂ` whose lattice ball masses `{μ (ball (a k) r)}_k` are finite and
summable (`Memℓp ... 1`) is a finite measure on `ℂ`. -/
theorem isFiniteMeasure_of_memℓp_one {r : ℝ} {a : ℕ → ℂ} (ha : IsPlanarLattice r a)
    {μ : Measure ℂ} (hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞)
    (hℓ1 : Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) 1) : IsFiniteMeasure μ := ⟨by
  calc μ univ = μ (⋃ k : ℕ, ball (a k) r) := by rw [ha.iUnion_ball_eq_univ]
    _ ≤ ∑' k : ℕ, μ (ball (a k) r) := measure_iUnion_le _
    _ = ∑' k : ℕ, ENNReal.ofReal ((μ (ball (a k) r)).toReal) := by
          congr 1; ext k; exact (ENNReal.ofReal_toReal (hball_fin k).ne).symm
    _ = ENNReal.ofReal (∑' k : ℕ, (μ (ball (a k) r)).toReal) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hℓ1.summable_of_one).symm
    _ < ∞ := ENNReal.ofReal_lt_top⟩
/-- Any Borel measure `μ` on `ℂ` with `HasFiniteBerezinMeasure α t μ` and
`MemLp (berezinMeasure α t μ) 1 volume` (`α > 0`, `t > 0`) is a finite measure on `ℂ`. -/
theorem isFiniteMeasure_of_memLp_one_berezinMeasure {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {μ : Measure ℂ} (hfin : HasFiniteBerezinMeasure α t μ)
    (hL1 : MemLp (berezinMeasure α t μ) 1 volume) : IsFiniteMeasure μ := by
  have hgrid := isPlanarLattice_planarGridLattice zero_lt_one
  obtain ⟨hball_fin, hℓ1⟩ := (memLp_berezinMeasure_iff_memℓp hα ht hgrid le_rfl μ).mp ⟨hfin, hL1⟩
  exact isFiniteMeasure_of_memℓp_one hgrid hball_fin hℓ1

/-! ### 4. Continuity and $C_0(\mathbb{C})$ / $c_0$ Equivalences -/

/-- If `{μ (ball (a k) r)}_k` is finite and bounded (`Memℓp ... ∞`) for a planar `r`-lattice `a`,
then `berezinMeasure α t μ` is continuous on `ℂ` for all `α > 0` and `t > 0`. -/
theorem continuous_berezinMeasure_of_memℓp_infty {α t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α)
    (ht : 0 < t) (ha : IsPlanarLattice r a) {μ : Measure ℂ}
    (hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞)
    (hℓtop : Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) ∞) :
    Continuous (berezinMeasure α t μ) :=
  (hasFiniteBerezinMeasure_and_le_tsum_of_memℓp_infty hα ht ha hball_fin hℓtop).1
    |>.continuous_berezinMeasure (by positivity)

/-- For every finite Borel measure `μ` on `ℂ` and `0 ≤ α * t`, `berezinMeasure α t μ` is
continuous on `ℂ`. -/
theorem continuous_berezinMeasure_of_isFiniteMeasure {α t : ℝ} (hαt : 0 ≤ α * t) (μ : Measure ℂ)
    [IsFiniteMeasure μ] : Continuous (berezinMeasure α t μ) :=
  (hasFiniteBerezinMeasure_of_isFiniteMeasure hαt).continuous_berezinMeasure hαt

private lemma tendsto_add_right_cocompact (u : ℂ) :
    Tendsto (fun z : ℂ ↦ z + u) (cocompact ℂ) (cocompact ℂ) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) (Filter.tendsto_atTop.mpr fun b ↦ ?_)
  filter_upwards [(tendsto_dist_right_cocompact_atTop (0 : ℂ)).eventually_ge_atTop (b + ‖u‖)]
    with z hz
  simp only [dist_zero_right] at hz; change b ≤ dist (z + u) 0; rw [dist_zero_right]
  linarith [show ‖z‖ ≤ ‖z + u‖ + ‖u‖ by simpa using norm_sub_le (z + u) u]

private lemma tendsto_exp_neg_mul_norm_sub_sq_cocompact {β : ℝ} (hβ : 0 < β) (w : ℂ) :
    Tendsto (fun z : ℂ ↦ Real.exp (-β * ‖z - w‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z - w‖) (cocompact ℂ) atTop := by
    have h := (tendsto_dist_right_cocompact_atTop (0 : ℂ)).comp (tendsto_add_right_cocompact (-w))
    simpa only [Function.comp_def, dist_zero_right, sub_eq_add_neg] using h
  have hsq : Tendsto (fun z : ℂ ↦ β * ‖z - w‖ ^ 2) (cocompact ℂ) atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hβ).comp hnorm
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).congr fun z ↦ by
    rw [Function.comp_apply, neg_mul]

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i₀ s' hi₀ ih =>
      simp only [Finset.forall_mem_insert] at hf
      simpa [Finset.sum_insert hi₀] using hf.1.add (ih hf.2)

/-- Five-way $C_0(\mathbb{C})$ / $c_0$ equivalence for locally finite positive Borel measures on
$\mathbb{C}$ (`α > 0`, `t > 0`, `δ > 0`, and any planar `r`-lattice `a`). -/
theorem berezinMeasure_c0_tfae {α t δ r : ℝ} {a : ℕ → ℂ} (hα : 0 < α) (ht : 0 < t) (hδ : 0 < δ)
    (ha : IsPlanarLattice r a) (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    List.TFAE
      [Tendsto (berezinMeasureENNReal α t μ) (cocompact ℂ) (𝓝 0),
       HasFiniteBerezinMeasure α t μ ∧ Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0),
       HasFiniteBerezinMeasure α t μ ∧ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ,
       Tendsto (fun z : ℂ ↦ (μ (ball z δ)).toReal) (cocompact ℂ) (𝓝 0),
       Tendsto (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) atTop (𝓝 0)] := by
  tfae_have 2 ↔ 3 := and_congr_right fun hfin ↦
    ⟨fun htend ↦ ⟨⟨⟨berezinMeasure α t μ, hfin.continuous_berezinMeasure (by positivity)⟩, htend⟩,
      rfl⟩, fun ⟨h, hh⟩ ↦ hh ▸ zero_at_infty h⟩
  tfae_have 2 → 1
  | ⟨hfin, htend⟩ => by
    have heq : berezinMeasureENNReal α t μ = fun z : ℂ ↦ ENNReal.ofReal (berezinMeasure α t μ z) :=
      funext fun z ↦ (ofReal_berezinMeasure hα hfin z).symm
    rw [heq, ← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp htend
  tfae_have 1 → 4
  | htend => by
    set C : ℝ := (π / α) * Real.exp (α * t * δ ^ 2 / 2)
    have hmul : Tendsto (fun z : ℂ ↦ ENNReal.ofReal C * berezinMeasureENNReal α t μ z)
        (cocompact ℂ) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ zero_le) (measure_ball_le_berezinMeasureENNReal hα ht.le δ μ))
  tfae_have 4 → 5
  | htend => by
    obtain ⟨F, hF⟩ := exists_finset_ball_cover (r := r) hδ
    have hsum_tend := tendsto_finset_sum_zero F fun u _ ↦
      htend.comp ((tendsto_add_right_cocompact u).comp ha.tendsto_cocompact)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ ENNReal.toReal_nonneg) fun k ↦ ?_
    have hcov_k : μ (ball (a k) r) ≤ ∑ u ∈ F, μ (ball (a k + u) δ) :=
      (measure_mono (hF (a k))).trans (measure_biUnion_finset_le F _)
    exact (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top).ne
      hcov_k).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne)
  tfae_have 5 → 2
  | htend => by
    set c : ℕ → ℝ := fun k ↦ (μ (ball (a k) r)).toReal
    have hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞ := fun _ ↦ measure_ball_lt_top
    obtain ⟨hfin, hsumm_cK, hberezin_le⟩ := hasFiniteBerezinMeasure_and_le_tsum_of_memℓp_infty
      hα ht ha hball_fin (memℓp_infty htend.norm.bddAbove_range)
    refine ⟨hfin, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    set β : ℝ := α * t / 4
    have hβ : 0 < β := by positivity
    obtain ⟨M, hM_pos, hM⟩ := exists_tsum_exp_le_of_isPlanarLattice ha hβ
    set A : ℝ := (α / π) * Real.exp (α * t * r ^ 2 / 2)
    have hA_pos : 0 < A := by positivity
    set η : ℝ := ε / (2 * A * M)
    have hη_pos : 0 < η := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend η hη_pos
    have hhead_tend : Tendsto
        (fun z : ℂ ↦ A * ∑ k ∈ Finset.range N, c k * Real.exp (-β * ‖z - a k‖ ^ 2))
        (cocompact ℂ) (𝓝 0) := by
      have h0 := tendsto_finset_sum_zero (Finset.range N) fun k _ ↦ by
        simpa using (tendsto_exp_neg_mul_norm_sub_sq_cocompact hβ (a k)).const_mul (c k)
      simpa using h0.const_mul A
    filter_upwards [(Metric.tendsto_nhds.mp hhead_tend) (ε / 2) (half_pos hε)] with z hz_head
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (berezinMeasure_nonneg hα.le t μ z)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hA_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity))] at hz_head
    have hsplit := ((hsumm_cK z).sum_add_tsum_nat_add N).symm
    have htail_le : A * (∑' k : ℕ, c (k + N) * Real.exp (-β * ‖z - a (k + N)‖ ^ 2)) ≤ ε / 2 := by
      have htail_sum : (∑' k : ℕ, c (k + N) * Real.exp (-β * ‖z - a (k + N)‖ ^ 2)) ≤ η * M := by
        calc (∑' k : ℕ, c (k + N) * Real.exp (-β * ‖z - a (k + N)‖ ^ 2))
            ≤ ∑' k : ℕ, η * Real.exp (-β * ‖z - a (k + N)‖ ^ 2) :=
              ((hsumm_cK z).comp_injective (add_left_injective N)).tsum_le_tsum
                (fun k ↦ mul_le_mul_of_nonneg_right
                  (by
                    have hkN := hN (k + N) (Nat.le_add_left N k)
                    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hkN
                    exact hkN.le)
                  (Real.exp_pos _).le)
                (((hM z).1.comp_injective (add_left_injective N)).mul_left η)
          _ = η * ∑' k : ℕ, Real.exp (-β * ‖z - a (k + N)‖ ^ 2) := tsum_mul_left
          _ ≤ η * ∑' k : ℕ, Real.exp (-β * ‖z - a k‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
              rw [← (hM z).1.sum_add_tsum_nat_add N]
              exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          _ ≤ η * M := mul_le_mul_of_nonneg_left (hM z).2 hη_pos.le
      calc A * (∑' k : ℕ, c (k + N) * Real.exp (-β * ‖z - a (k + N)‖ ^ 2))
          ≤ A * (η * M) := mul_le_mul_of_nonneg_left htail_sum hA_pos.le
        _ = ε / 2 := by dsimp only [η]; field_simp [hA_pos.ne', hM_pos.ne']
    calc berezinMeasure α t μ z
        ≤ A * ∑' k : ℕ, c k * Real.exp (-β * ‖z - a k‖ ^ 2) := hberezin_le z
      _ = A * (∑ k ∈ Finset.range N, c k * Real.exp (-β * ‖z - a k‖ ^ 2)) +
            A * (∑' k : ℕ, c (k + N) * Real.exp (-β * ‖z - a (k + N)‖ ^ 2)) := by
          rw [hsplit, mul_add]
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hz_head htail_le
      _ = ε := add_halves ε
  tfae_finish

/-- Equivalence between `berezinMeasureENNReal α t μ → 0` and finiteness plus
`berezinMeasure α t μ → 0` along `cocompact ℂ`. -/
theorem tendsto_berezinMeasureENNReal_cocompact_iff_tendsto_berezinMeasure {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    Tendsto (berezinMeasureENNReal α t μ) (cocompact ℂ) (𝓝 0) ↔
      HasFiniteBerezinMeasure α t μ ∧ Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0) :=
  (berezinMeasure_c0_tfae hα ht zero_lt_one (isPlanarLattice_planarGridLattice zero_lt_one)
    μ).out 1 2
/-- Equivalence between `berezinMeasure α t μ → 0` along `cocompact ℂ` and lifting to `C₀(ℂ, ℝ)`. -/
theorem tendsto_berezinMeasure_cocompact_iff_exists_c0 {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α t μ ∧ Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0)) ↔
      (HasFiniteBerezinMeasure α t μ ∧ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) :=
  (berezinMeasure_c0_tfae hα ht zero_lt_one (isPlanarLattice_planarGridLattice zero_lt_one)
    μ).out 2 3
/-- Equivalence between `berezinMeasure α t μ → 0` and `(μ (ball · δ)).toReal → 0` along
`cocompact ℂ`. -/
theorem tendsto_berezinMeasure_cocompact_iff_tendsto_measure_ball {α t δ : ℝ} (hα : 0 < α)
    (ht : 0 < t) (hδ : 0 < δ) (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α t μ ∧ Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0)) ↔
      Tendsto (fun z : ℂ ↦ (μ (ball z δ)).toReal) (cocompact ℂ) (𝓝 0) :=
  (berezinMeasure_c0_tfae hα ht hδ (isPlanarLattice_planarGridLattice zero_lt_one) μ).out 2 4
/-- Equivalence between `berezinMeasure α t μ → 0` along `cocompact ℂ` and
`(μ (ball (a k) r)).toReal → 0` as `k → ∞`. -/
theorem tendsto_berezinMeasure_cocompact_iff_tendsto_lattice {α t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α)
    (ht : 0 < t) (ha : IsPlanarLattice r a) (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α t μ ∧ Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0)) ↔
      Tendsto (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) atTop (𝓝 0) :=
  (berezinMeasure_c0_tfae hα ht zero_lt_one ha μ).out 2 5
/-- Equivalence between `berezinMeasure α t μ ∈ C₀(ℂ, ℝ)` and `(μ (ball · δ)).toReal → 0` along
`cocompact ℂ`. -/
theorem exists_c0_berezinMeasure_iff_tendsto_measure_ball {α t δ : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hδ : 0 < δ) (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α t μ ∧ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) ↔
      Tendsto (fun z : ℂ ↦ (μ (ball z δ)).toReal) (cocompact ℂ) (𝓝 0) :=
  (berezinMeasure_c0_tfae hα ht hδ (isPlanarLattice_planarGridLattice zero_lt_one) μ).out 3 4
/-- Equivalence between `berezinMeasure α t μ ∈ C₀(ℂ, ℝ)` and `(μ (ball (a k) r)).toReal → 0` as
`k → ∞`. -/
theorem exists_c0_berezinMeasure_iff_tendsto_lattice {α t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α)
    (ht : 0 < t) (ha : IsPlanarLattice r a) (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α t μ ∧ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) ↔
      Tendsto (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) atTop (𝓝 0) :=
  (berezinMeasure_c0_tfae hα ht zero_lt_one ha μ).out 3 5
/-- Scale invariance of vanishing at infinity of `berezinMeasure` across `s > 0` and `t > 0`. -/
theorem tendsto_berezinMeasure_cocompact_iff {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α s μ ∧ Tendsto (berezinMeasure α s μ) (cocompact ℂ) (𝓝 0)) ↔
      (HasFiniteBerezinMeasure α t μ ∧ Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0)) := by
  rw [tendsto_berezinMeasure_cocompact_iff_tendsto_measure_ball hα hs zero_lt_one μ,
    tendsto_berezinMeasure_cocompact_iff_tendsto_measure_ball hα ht zero_lt_one μ]
/-- Scale invariance of $C_0(\mathbb{C})$ membership of `berezinMeasure` across `s > 0` and
`t > 0`. -/
theorem exists_c0_berezinMeasure_iff {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] :
    (HasFiniteBerezinMeasure α s μ ∧ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α s μ) ↔
      (HasFiniteBerezinMeasure α t μ ∧ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) := by
  rw [exists_c0_berezinMeasure_iff_tendsto_measure_ball hα hs zero_lt_one μ,
    exists_c0_berezinMeasure_iff_tendsto_measure_ball hα ht zero_lt_one μ]
/-- For finite `μ`, `berezinMeasure α s μ → 0` iff `berezinMeasure α t μ → 0`. -/
theorem tendsto_berezinMeasure_cocompact_iff_of_isFiniteMeasure {α s t : ℝ} (hα : 0 < α)
    (hs : 0 < s) (ht : 0 < t) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (berezinMeasure α s μ) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (berezinMeasure α t μ) (cocompact ℂ) (𝓝 0) :=
  ⟨fun h ↦ ((tendsto_berezinMeasure_cocompact_iff hα hs ht μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα hs).le, h⟩).2,
    fun h ↦ ((tendsto_berezinMeasure_cocompact_iff hα hs ht μ).mpr
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩).2⟩
/-- For finite `μ`, `berezinMeasure α s μ` lifts to `C₀(ℂ, ℝ)` iff `berezinMeasure α t μ` does. -/
theorem exists_c0_berezinMeasure_iff_of_isFiniteMeasure {α s t : ℝ} (hα : 0 < α) (hs : 0 < s)
    (ht : 0 < t) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    (∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α s μ) ↔
      (∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) :=
  ⟨fun h ↦ ((exists_c0_berezinMeasure_iff hα hs ht μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα hs).le, h⟩).2,
    fun h ↦ ((exists_c0_berezinMeasure_iff hα hs ht μ).mpr
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩).2⟩
/-- For finite `μ`, `berezinMeasure α t μ` lifts to `C₀(ℂ, ℝ)` iff `(μ (ball · δ)).toReal → 0`. -/
theorem exists_c0_berezinMeasure_iff_tendsto_measure_ball_of_isFiniteMeasure {α t δ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hδ : 0 < δ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    (∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) ↔
      Tendsto (fun z : ℂ ↦ (μ (ball z δ)).toReal) (cocompact ℂ) (𝓝 0) :=
  ⟨fun h ↦ (exists_c0_berezinMeasure_iff_tendsto_measure_ball hα ht hδ μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩,
    fun h ↦ ((exists_c0_berezinMeasure_iff_tendsto_measure_ball hα ht hδ μ).mpr h).2⟩
/-- For finite `μ`, `berezinMeasure α t μ` lifts to `C₀(ℂ, ℝ)` iff
`(μ (ball (a k) r)).toReal → 0`. -/
theorem exists_c0_berezinMeasure_iff_tendsto_lattice_of_isFiniteMeasure {α t r : ℝ} {a : ℕ → ℂ}
    (hα : 0 < α) (ht : 0 < t) (ha : IsPlanarLattice r a) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    (∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t μ) ↔
      Tendsto (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) atTop (𝓝 0) :=
  ⟨fun h ↦ (exists_c0_berezinMeasure_iff_tendsto_lattice hα ht ha μ).mp
      ⟨hasFiniteBerezinMeasure_of_isFiniteMeasure (mul_pos hα ht).le, h⟩,
    fun h ↦ ((exists_c0_berezinMeasure_iff_tendsto_lattice hα ht ha μ).mpr h).2⟩

/-! ### 5. Non-Vacuous Benchmark Witnesses -/

/-- Explicit formula for the extended `t`-Berezin transform of a Dirac measure `δ_{z₀}`. -/
theorem berezinMeasureENNReal_dirac (α t : ℝ) (z₀ z : ℂ) :
    berezinMeasureENNReal α t (Measure.dirac z₀) z =
      ENNReal.ofReal (α / π) * ENNReal.ofReal (Real.exp (-(α * t / 2) * ‖z - z₀‖ ^ 2)) := by
  rw [berezinMeasureENNReal_apply, lintegral_dirac' _ (by fun_prop)]
/-- Explicit formula for the real-valued `t`-Berezin transform of a Dirac measure `δ_{z₀}`. -/
theorem berezinMeasure_dirac (α t : ℝ) (z₀ z : ℂ) :
    berezinMeasure α t (Measure.dirac z₀) z = (α / π) * Real.exp (-(α * t / 2) * ‖z - z₀‖ ^ 2) := by
  rw [berezinMeasure_apply, integral_dirac]

/-- For every `α > 0`, `t > 0`, `z₀ : ℂ`, and `1 ≤ p ≤ ∞`, `berezinMeasure α t (Measure.dirac z₀)`
belongs to `L^p(ℂ, dA)`. -/
theorem memLp_berezinMeasure_dirac {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z₀ : ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : MemLp (berezinMeasure α t (Measure.dirac z₀)) p volume := by
  have hgrid := isPlanarLattice_planarGridLattice zero_lt_one
  rw [memLp_berezinMeasure_iff_memℓp_of_isFiniteMeasure hα ht hgrid hp]
  refine (memℓp_zero ((hgrid.finite_mem_ball 1 z₀).subset fun k hk ↦ ?_)).of_exponent_ge zero_le
  by_contra hnot
  exact hk (by rw [Measure.dirac_apply' _ measurableSet_ball,
    Set.indicator_of_notMem (show z₀ ∉ ball (planarGridLattice 1 k) 1 from hnot),
    ENNReal.toReal_zero])

/-- For every `α > 0`, `t > 0`, and `z₀ : ℂ`, `berezinMeasure α t (Measure.dirac z₀)` is non-zero
at `z₀` and lifts to `C₀(ℂ, ℝ)`. -/
theorem exists_c0_berezinMeasure_dirac {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z₀ : ℂ) :
    berezinMeasure α t (Measure.dirac z₀) z₀ ≠ 0 ∧
      ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t (Measure.dirac z₀) := by
  refine ⟨by rw [berezinMeasure_dirac, sub_self, norm_zero, sq, mul_zero, mul_zero, Real.exp_zero,
      mul_one]; positivity, ?_⟩
  have hgrid := isPlanarLattice_planarGridLattice zero_lt_one
  rw [exists_c0_berezinMeasure_iff_tendsto_lattice_of_isFiniteMeasure hα ht hgrid]
  refine tendsto_nhds_of_eventually_eq ?_
  have hfin := hgrid.finite_mem_ball 1 z₀
  filter_upwards [Filter.eventually_ge_atTop (hfin.toFinset.sup id + 1)] with k hk
  have hnot : z₀ ∉ ball (planarGridLattice 1 k) 1 := fun hm ↦
    absurd (show k ≤ hfin.toFinset.sup id from
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hm)) (by omega)
  rw [Measure.dirac_apply' _ measurableSet_ball, Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

/-- Planar Lebesgue measure `volume` satisfies `HasFiniteBerezinMeasure α t volume` (`α, t > 0`). -/
theorem hasFiniteBerezinMeasure_volume {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasFiniteBerezinMeasure α t volume :=
  fun z ↦ integrable_exp_neg_mul_norm_sub_sq_planar (by positivity) z
/-- Planar Lebesgue measure `volume` satisfies condition $(\mathrm{M})$ at scale `α` (`α > 0`). -/
theorem satisfiesConditionM_volume {α : ℝ} (hα : 0 < α) : SatisfiesConditionM α volume :=
  (satisfiesConditionM_iff_hasFiniteBerezinMeasure_two α volume).mpr
    (hasFiniteBerezinMeasure_volume hα zero_lt_two)
/-- Explicit `t`-Berezin transform of planar Lebesgue `volume` (`α > 0`, `t > 0`). -/
theorem berezinMeasure_volume {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z : ℂ) :
    berezinMeasure α t volume z = 2 / t := by
  rw [berezinMeasure_apply, integral_exp_neg_mul_norm_sub_sq_planar (by positivity) z]
  field_simp [hα.ne', ht.ne', Real.pi_pos.ne']
/-- Extended `t`-Berezin transform of planar Lebesgue `volume` (`α > 0`, `t > 0`). -/
theorem berezinMeasureENNReal_volume {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z : ℂ) :
    berezinMeasureENNReal α t volume z = ENNReal.ofReal (2 / t) := by
  rw [← ofReal_berezinMeasure hα (hasFiniteBerezinMeasure_volume hα ht) z,
    berezinMeasure_volume hα ht z]

/-- For `α > 0` and `t > 0`, `berezinMeasure α t volume` belongs to `L^∞(ℂ, dA)`, fails to belong
to `L^p(ℂ, dA)` for every `1 ≤ p < ∞`, and neither tends to `0` along `cocompact ℂ` nor lifts to
`C₀(ℂ, ℝ)`. -/
theorem memLp_top_and_not_memLp_and_not_c0_berezinMeasure_volume {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    MemLp (berezinMeasure α t volume) ∞ volume ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → ¬ MemLp (berezinMeasure α t volume) p volume) ∧
      ¬ Tendsto (berezinMeasure α t volume) (cocompact ℂ) (𝓝 0) ∧
      ¬ ∃ h : C₀(ℂ, ℝ), ⇑h = berezinMeasure α t volume := by
  have hconst : berezinMeasure α t volume = fun _ : ℂ ↦ 2 / t :=
    funext (berezinMeasure_volume hα ht)
  have hnot_tend : ¬ Tendsto (berezinMeasure α t volume) (cocompact ℂ) (𝓝 0) := by
    rw [hconst]; intro htend
    have : (cocompact ℂ).NeBot := Filter.cocompact_neBot_iff.mpr inferInstance
    linarith [tendsto_nhds_unique tendsto_const_nhds htend, show (0 : ℝ) < 2 / t by positivity]
  refine ⟨hconst ▸ memLp_top_const (2 / t), fun p hp1 hplt hLp ↦ ?_, hnot_tend, ?_⟩
  · have hgrid := isPlanarLattice_planarGridLattice zero_lt_one
    obtain ⟨_, hℓp⟩ := (memLp_berezinMeasure_iff_memℓp hα ht hgrid hp1 volume).mp
      ⟨hasFiniteBerezinMeasure_volume hα ht, hLp⟩
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hplt.ne
    have hsumm := hℓp.summable hq_pos
    have hball_eq : (fun k : ℕ ↦ ‖(volume (ball (planarGridLattice 1 k) 1)).toReal‖ ^ p.toReal) =
        fun _ : ℕ ↦ π ^ p.toReal := by
      ext k; rw [volume_ball_complex _ zero_le_one, one_pow, mul_one,
        ENNReal.toReal_ofReal Real.pi_nonneg, Real.norm_of_nonneg Real.pi_nonneg]
    rw [hball_eq] at hsumm
    linarith [tendsto_nhds_unique tendsto_const_nhds hsumm.tendsto_atTop_zero,
      Real.rpow_pos_of_pos Real.pi_pos p.toReal]
  · rintro ⟨h, hh⟩; exact hnot_tend (hh ▸ zero_at_infty h)

end Complex
