module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.PDE.IntervalDomain

import PaperLib.Analysis.Sobolev.ConvexPoincare.PayneWeinberger
import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Payne–Weinberger Inequality and One-Dimensional Neumann Eigenvalues

Proves under standard Lean axioms the Payne–Weinberger optimal lower bound
`π^2 / (diam Ω)^2 ≤ μ_1(Ω)` for the first nontrivial variational Neumann eigenvalue of the
Laplacian on nonempty bounded convex open domains `Ω ⊆ ℝ^n` (`1 ≤ n`), derives its spectral gap
and diameter corollaries, and establishes both the exact 1D open-interval Neumann spectrum
`μ_k((a, b)) = (k π / (b - a))^2` (attaining equality in the Payne–Weinberger bound at `k = 1`)
and the disconnected non-convex hypothesis-sharpness counterexample.

## Main declarations

* `Spectral.diam_pos_of_nonempty_isBounded`: every nonempty bounded open subset of `ℝ^n` (`1 ≤ n`)
  has strictly positive Euclidean diameter.
* `Spectral.payne_weinberger_neumannEigenvalue_one_ge`: the Payne–Weinberger inequality
  `π^2 / (diam Ω)^2 ≤ μ_1(Ω)` on nonempty bounded convex open domains in `ℝ^n` (`1 ≤ n`), proved
  under standard Lean axioms.
* `Spectral.neumannEigenvalue_one_pos_of_convex`, `Spectral.payne_weinberger_mul_diam_sq_ge`,
  `Spectral.payne_weinberger_diam_ge`: positivity of `μ_1(Ω)` and sharp Euclidean diameter lower
  bound `π / √(μ_1(Ω)) ≤ diam Ω` on convex domains.
* `Spectral.convex_intervalDomain`, `Spectral.diam_intervalDomain`,
  `Spectral.neumannEigenvalue_intervalDomain`,
  `Spectral.payne_weinberger_intervalDomain_eq`, `Spectral.payne_weinberger_intervalDomain_le`:
  convexity, diameter, complete variational Neumann spectrum `μ_k((a, b)) = (k π / (b - a))^2`,
  and unconditional equality in the 1D Payne–Weinberger bound on `TauCeti.PDE.intervalDomain a b`
  under standard Lean axioms.
* `Spectral.neumannEigenvalue_one_sup_eq_zero_of_disjoint`,
  `Spectral.exists_nonconvex_lt_payne_weinberger`: vanishing of `μ_1(U ⊔ V)` on disjoint nonempty
  finite-volume open sets and failure of the Payne–Weinberger bound without convexity under
  standard Lean axioms.

## References

* Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean
  convex domain*, arXiv:2603.16135 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Positive Diameter Guard and the Payne–Weinberger Inequality -/

/-- Every nonempty bounded open subset `Ω` of `ℝ^n` (`1 ≤ n`) has strictly positive Euclidean
diameter. -/
theorem diam_pos_of_nonempty_isBounded {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact Ω.isOpen.diam_pos hb hx₀

/-- **Payne–Weinberger inequality** (Payne–Weinberger, 1960): for every nonempty bounded convex
open domain `Ω` in `ℝ^n` (`1 ≤ n`), the first nontrivial variational Neumann eigenvalue of the
Laplacian satisfies `π^2 / (diam Ω)^2 ≤ μ_1(Ω)`. -/
theorem payne_weinberger_neumannEigenvalue_one_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      neumannEigenvalue Ω 1 := by
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    diam_pos_of_nonempty_isBounded hn hne hb
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinf : ¬ FiniteDimensional ℝ (W1p volume Ω 2) :=
    W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hne
  have hne_top : ∀ (S : Submodule ℝ (W1p volume Ω 2)) [Module.Finite ℝ S], S ≠ ⊤ :=
    fun S _ h ↦ hinf (Module.Finite.of_surjective S.subtype fun x ↦ ⟨⟨x, h.symm ▸ trivial⟩, rfl⟩)
  rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  have hex2 : ((neumannDirichletBilin Ω).courantFischerSet (neumannL2Bilin Ω) ⊤ 1).Nonempty := by
    obtain ⟨v₁, -, hv₁_bot⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (hne_top ⊥))
    have hv₁ : v₁ ≠ 0 := by rwa [Submodule.mem_bot] at hv₁_bot
    let S₁ : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ {v₁}
    have : Module.Finite ℝ S₁ := Module.Finite.span_of_finite ℝ (Set.finite_singleton v₁)
    obtain ⟨v₂, -, hv₂_mem⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (hne_top S₁))
    let b : Fin 2 → W1p volume Ω 2 := ![v₁, v₂]
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two, b] using hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have hv2_eq : v₂ = -(((c 1)⁻¹ * c 0) • v₁) := by
          calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := (inv_smul_smul₀ h1 v₂).symm
            _ = (c 1)⁻¹ • (-(c 0 • v₁)) := by rw [eq_neg_of_add_eq_zero_right hsum]
            _ = -(((c 1)⁻¹ * c 0) • v₁) := by rw [smul_neg, smul_smul]
        exact hv₂_mem (hv2_eq ▸ Submodule.neg_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    let W₀ : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range b)
    have hfin₀ : Module.Finite ℝ W₀ := Module.Finite.span_of_finite ℝ (Set.finite_range b)
    have hdim₀ : Module.finrank ℝ W₀ = 1 + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨_, W₀, ⟨le_top, hfin₀, hdim₀⟩, rfl⟩
  refine le_csInf hex2 ?_
  rintro r ⟨W, ⟨hW_top, hFinW, hDimW⟩, rfl⟩
  let c₁ : W1p volume Ω 2 := W1p.const 1
  obtain ⟨v, hvW, hvne, hvOrtho⟩ := LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank
    (neumannL2Bilin Ω) (by omega : 1 < Module.finrank ℝ W) (fun _ : Fin 1 ↦ c₁)
  have hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value v x = 0 := by
    have h0 : neumannL2Bilin Ω c₁ v = 0 := hvOrtho 0
    rw [neumannL2Bilin_apply, L2.inner_def] at h0
    have hc1 := Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : ℝ)
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.value c₁ x, W1p.value v x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value v x := by
      refine integral_congr_ae ?_
      filter_upwards [hc1] with x hx
      dsimp only [c₁]
      rw [W1p.value_const (mu := volume) (Omega := Ω) (p := 2), hx]
      simp
    linarith
  have hpw := ConvexPoincare.payne_weinberger_w1p_of_integral_eq_zero hb hconv
    (D := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (fun x hx y hy ↦ dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hb hx hy) hint
  have hval_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (W1p.value v x) ^ 2 =
      neumannL2Bilin Ω v v := by
    rw [neumannL2Bilin_apply, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hgrad_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient v x‖ ^ 2 =
      neumannDirichletBilin Ω v v := by
    rw [neumannDirichletBilin_self, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  rw [hval_sq, hgrad_sq] at hpw
  have hbound : (Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2) *
      neumannL2Bilin Ω v v ≤ neumannDirichletBilin Ω v v := by
    have hmul := mul_le_mul_of_nonneg_left hpw
      (by positivity : 0 ≤ Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2)
    have hcancel : (Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2) *
        ((Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) / Real.pi) ^ 2 *
          neumannDirichletBilin Ω v v) = neumannDirichletBilin Ω v v := by
      field_simp [hd.ne', Real.pi_pos.ne']
    rwa [hcancel] at hmul
  have hpos_v : 0 < neumannL2Bilin Ω v v := neumannL2Bilin_isPosDefOn_top Ω v trivial hvne
  have hle_ray := (LinearMap.BilinForm.le_rayleighQuotient_iff hpos_v).mpr hbound
  have hbddW := @LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _
    (neumannDirichletBilin Ω) (neumannL2Bilin Ω) W hFinW
    ((neumannL2Bilin_isPosDefOn_top Ω).mono hW_top)
  exact le_trans hle_ray (le_csSup hbddW ⟨v, ⟨hvW, hvne⟩, rfl⟩)

/-- On every nonempty bounded convex open domain `Ω` in `ℝ^n` (`1 ≤ n`), the first nontrivial
variational Neumann eigenvalue `μ_1(Ω)` is strictly positive. -/
theorem neumannEigenvalue_one_pos_of_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < neumannEigenvalue Ω 1 := by
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    diam_pos_of_nonempty_isBounded hn hne hb
  have hpw := payne_weinberger_neumannEigenvalue_one_ge hn hne hconv hb
  exact lt_of_lt_of_le (by positivity) hpw

/-- Multiplicative form of the Payne–Weinberger inequality: `π^2 ≤ μ_1(Ω) * (diam Ω)^2` for every
nonempty bounded convex open domain `Ω` in `ℝ^n` (`1 ≤ n`). -/
theorem payne_weinberger_mul_diam_sq_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi ^ 2 ≤
      neumannEigenvalue Ω 1 * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
    pow_pos (diam_pos_of_nonempty_isBounded hn hne hb) 2
  exact (div_le_iff₀ hd).mp (payne_weinberger_neumannEigenvalue_one_ge hn hne hconv hb)

/-- Diameter lower bound from the Payne–Weinberger inequality: `π / √(μ_1(Ω)) ≤ diam Ω` for every
nonempty bounded convex open domain `Ω` in `ℝ^n` (`1 ≤ n`). -/
theorem payne_weinberger_diam_ge {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi / Real.sqrt (neumannEigenvalue Ω 1) ≤
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hpos : 0 < neumannEigenvalue Ω 1 :=
    neumannEigenvalue_one_pos_of_convex hn hne hconv hb
  have hd : 0 ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := Metric.diam_nonneg
  have hmul := payne_weinberger_mul_diam_sq_ge hn hne hconv hb
  have hsq : (Real.pi / Real.sqrt (neumannEigenvalue Ω 1)) ^ 2 ≤
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpos.le, div_le_iff₀ hpos, mul_comm]
    exact hmul
  exact le_of_sq_le_sq hsq hd

/-! ### Section 2: One-Dimensional Open Intervals and Their Exact Neumann Spectrum -/

/-- `intervalDomain a b` is convex in `EuclideanSpace ℝ (Fin 1)` for all `a, b : ℝ`. -/
theorem convex_intervalDomain (a b : ℝ) :
    Convex ℝ (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [coe_intervalDomain_eq_ball]
  exact convex_ball _ _

/-- The Euclidean diameter of `intervalDomain a b` equals `b - a` whenever `a < b`. -/
theorem diam_intervalDomain {a b : ℝ} (hab : a < b) :
    Metric.diam (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = b - a := by
  rw [coe_intervalDomain_eq_ball, Metric.diam_ball_eq _ (by linarith)]
  ring

/-! #### Orthonormality and exact variational Neumann spectrum on `(0, 1)` -/

private noncomputable def unitCosNorm (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2

private noncomputable def unitCosFun (k : ℕ) (t : ℝ) : ℝ :=
  unitCosNorm k * Real.cos (k * Real.pi * t)

private theorem integral_unitCosFun_mul (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, unitCosFun j t * unitCosFun k t = if j = k then 1 else 0 := by
  have hcos_int : ∀ m : ℕ, m ≠ 0 →
      ∫ t in (0 : ℝ)..1, Real.cos (m * Real.pi * t) = 0 := by
    intro m hm
    set c : ℝ := m * Real.pi
    have hc : c ≠ 0 := by
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      positivity
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
      have h2 := ((Real.hasDerivAt_sin (c * t)).comp t h1).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp [c, Real.sin_nat_mul_pi]
  have hprod : ∀ t : ℝ, Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t) =
      (Real.cos ((j + k : ℕ) * Real.pi * t) +
        Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * t)) / 2 := by
    intro t
    have h := Real.two_mul_cos_mul_cos (j * Real.pi * t) (k * Real.pi * t)
    have hadd : j * Real.pi * t + k * Real.pi * t = (j + k : ℕ) * Real.pi * t := by
      push_cast; ring
    have hsub : j * Real.pi * t - k * Real.pi * t = ((j : ℝ) - (k : ℝ)) * Real.pi * t := by ring
    rw [hadd, hsub] at h
    linarith
  have hcos_intable : ∀ m : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ Real.cos (m * Real.pi * t)) volume 0 1 := fun m ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    by_cases hj : j = 0
    · subst hj
      simp [unitCosFun, unitCosNorm]
    · have hnorm_j : unitCosNorm j = Real.sqrt 2 := by simp [unitCosNorm, hj]
      have hrew : ∀ t : ℝ, unitCosFun j t * unitCosFun j t =
          Real.cos ((j + j : ℕ) * Real.pi * t) + 1 := by
        intro t
        dsimp only [unitCosFun]
        rw [hnorm_j]
        have h1 := hprod t
        have hzero : ((j : ℝ) - (j : ℝ)) * Real.pi * t = 0 := by ring
        rw [hzero, Real.cos_zero] at h1
        calc Real.sqrt 2 * Real.cos (j * Real.pi * t) *
              (Real.sqrt 2 * Real.cos (j * Real.pi * t))
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (j * Real.pi * t) * Real.cos (j * Real.pi * t)) := by ring
          _ = Real.cos ((j + j : ℕ) * Real.pi * t) + 1 := by
                rw [Real.mul_self_sqrt zero_le_two, h1]; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_add (hcos_intable (j + j)) intervalIntegrable_const,
        hcos_int (j + j) (by omega)]
      simp
  · simp only [hjk, ite_false]
    set d : ℕ := if j ≤ k then k - j else j - k
    have hd_ne : d ≠ 0 := by dsimp only [d]; split_ifs <;> omega
    have hrew : ∀ t : ℝ, unitCosFun j t * unitCosFun k t =
        (unitCosNorm j * unitCosNorm k) *
          ((Real.cos ((j + k : ℕ) * Real.pi * t) + Real.cos ((d : ℕ) * Real.pi * t)) / 2) := by
      intro t
      dsimp only [unitCosFun]
      have h1 := hprod t
      have hdist : Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * t) =
          Real.cos ((d : ℕ) * Real.pi * t) := by
        dsimp only [d]
        split_ifs with hle
        · rw [← Real.cos_neg]; congr 1; rw [Nat.cast_sub hle]; ring
        · have hle' : k ≤ j := by omega
          congr 1; rw [Nat.cast_sub hle']
      rw [hdist] at h1
      linear_combination (unitCosNorm j * unitCosNorm k) * h1
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hcos_intable (j + k)) (hcos_intable d),
      hcos_int (j + k) (by omega), hcos_int d hd_ne]
    simp

private theorem neumannEigenvalue_intervalDomain_unit (k : ℕ) :
    neumannEigenvalue (intervalDomain 0 1) k = ((k : ℝ) * Real.pi) ^ 2 := by
  let H := Lp ℝ 2 (volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))))
  choose raw hraw_val hraw_eig using fun j ↦
    exists_value_ae_eq_cos_and_energyFormH1_eq (zero_lt_one : (0 : ℝ) < 1) j
  let unitCosW1p : ℕ → W1p volume (intervalDomain 0 1) 2 := fun j ↦ unitCosNorm j • raw j
  have hval_ae : ∀ j : ℕ,
      W1p.value (unitCosW1p j) =ᵐ[volume.restrict
          (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ unitCosFun j (x 0) := fun j ↦ by
    filter_upwards [W1p.value_smul_ae (unitCosNorm j) (raw j), hraw_val j] with x hx1 hx2
    dsimp only [unitCosW1p]
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    simp [unitCosFun]
  have heig : ∀ (j : ℕ) (w : W1p volume (intervalDomain 0 1) 2),
      neumannDirichletBilin (intervalDomain 0 1) (unitCosW1p j) w =
        ((j : ℝ) * Real.pi) ^ 2 * neumannL2Bilin (intervalDomain 0 1) (unitCosW1p j) w :=
    fun j w ↦ by
      have h := hraw_eig j w
      rw [energyFormH1_one_zero_zero_eq_inner] at h
      simp only [unitCosW1p, map_smul, LinearMap.smul_apply, smul_eq_mul,
        neumannDirichletBilin_apply, neumannL2Bilin_apply, sub_zero, div_one] at h ⊢
      rw [h]
      ring
  let v : ℕ → H := fun j ↦ W1p.value (unitCosW1p j)
  have hortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hcongr : ∫ x in (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))), ⟪v i x, v j x⟫_ℝ =
        ∫ x in (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
          unitCosFun i (x 0) * unitCosFun j (x 0) := by
      refine integral_congr_ae ?_
      filter_upwards [hval_ae i, hval_ae j] with x hit hjt
      rw [hit, hjt, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcongr, setIntegral_intervalDomain (fun t ↦ unitCosFun i t * unitCosFun j t),
      restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_unitCosFun_mul i j]
  have hcomplete : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_forall_setIntegral_mul_cos_eq_zero f fun j ↦ ?_
    have hj : ⟪v j, f⟫_ℝ = 0 := hf (v j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [L2.inner_def] at hj
    have hcongr : ∫ x in (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))), ⟪v j x, f x⟫_ℝ =
        unitCosNorm j * ∫ x in (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
          f x * Real.cos (j * Real.pi * (x 0 - 0) / (1 - 0)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hval_ae j] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, unitCosFun]
      simp only [sub_zero, div_one]
      ring
    rw [hcongr] at hj
    have hnorm_pos : 0 < unitCosNorm j := by
      dsimp only [unitCosNorm]; split_ifs <;> positivity
    exact (mul_eq_zero.mp hj).resolve_left hnorm_pos.ne'
  let basis : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot hortho hcomplete
  have hval : ∀ j, W1p.value (unitCosW1p j) = basis j := fun j ↦ by simp [basis, v]
  let ν : ℕ → ℝ := fun j ↦ ((j : ℝ) * Real.pi) ^ 2
  have hν_mono : Monotone ν := fun i j hij ↦ by
    dsimp only [ν]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Real.pi_pos.le) 2
  have hν_tend : Tendsto ν atTop atTop := by
    have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) * Real.pi) atTop atTop :=
      Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  exact (neumannEigenvalue_and_counting_of_hilbertBasis hν_mono hν_tend hval heig).1 k

/-- Exact variational Neumann Laplacian eigenvalues on any nonempty bounded open interval
`(a, b) ⊆ ℝ^1` (`a < b`): `μ_k((a, b)) = (k π / (b - a))^2` for all `k : ℕ`, proved
unconditionally under standard Lean axioms. -/
theorem neumannEigenvalue_intervalDomain {a b : ℝ} (hab : a < b) (k : ℕ) :
    neumannEigenvalue (intervalDomain a b) k = ((k : ℝ) * Real.pi / (b - a)) ^ 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 1)) (lineEquiv a)
  have heq : intervalDomain a b = mapOpen e (scaleOpen (b - a) hlen (intervalDomain 0 1)) := by
    apply Opens.ext
    ext x
    simp only [coe_mapOpen, coe_scaleOpen, Set.mem_image, SetLike.mem_coe, mem_intervalDomain,
      Set.mem_Ioo]
    constructor
    · intro hx
      let z := lineEquiv ((x 0 - a) / (b - a))
      have hz : 0 < z 0 ∧ z 0 < 1 := by
        simp only [z, lineEquiv_apply_zero]
        exact ⟨div_pos (sub_pos.mpr hx.1) hlen, (div_lt_one hlen).mpr (by linarith [hx.2])⟩
      refine ⟨(b - a) • z, ⟨z, hz, rfl⟩, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp only [e, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, z, lineEquiv_apply_zero]
      field_simp [hlen.ne']
      ring
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [e, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, lineEquiv_apply_zero]
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  rw [heq, neumannEigenvalue_mapOpen, neumannEigenvalue_scaleOpen,
    neumannEigenvalue_intervalDomain_unit, div_pow]

/-- Exact equality in the one-dimensional Payne–Weinberger bound on `(a, b)` (`a < b`), proved
unconditionally under standard Lean axioms: `μ_1((a, b)) = π^2 / (diam (a, b))^2`. -/
theorem payne_weinberger_intervalDomain_eq {a b : ℝ} (hab : a < b) :
    neumannEigenvalue (intervalDomain a b) 1 =
      Real.pi ^ 2 / Metric.diam (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
  rw [neumannEigenvalue_intervalDomain hab 1, diam_intervalDomain hab]
  simp [div_pow]

/-- Unconditional one-dimensional Payne–Weinberger inequality on `(a, b)` (`a < b`) under standard
Lean axioms. -/
theorem payne_weinberger_intervalDomain_le {a b : ℝ} (hab : a < b) :
    Real.pi ^ 2 / Metric.diam (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 ≤
      neumannEigenvalue (intervalDomain a b) 1 :=
  (payne_weinberger_intervalDomain_eq hab).symm.le

/-! ### Section 3: Disconnected Non-Convex Sharpness Counterexample -/

private theorem memLp_openIndicator {n : ℕ} {Ω A : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    MemLp ((A : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  exact MemLp.of_bound
    (measurable_const.indicator A.isOpen.measurableSet).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (A : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx])

private noncomputable def openIndicatorW1p {n : ℕ}
    {Ω A B : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A : Set _) ∪ (B : Set _))
    (hdisj : Disjoint (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p volume Ω 2 :=
  W1p.mk (memLp_openIndicator.toLp _) 0 (by
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      (A : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ 1)
    have hfderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      intro x hx
      rcases hcov hx with hxA | hxB
      · refine (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [A.isOpen.mem_nhds hxA] with y hy
        simp [f, hy]
      · refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [B.isOpen.mem_nhds hxB] with y hy
        have hyA : y ∉ (A : Set _) := Set.disjoint_right.mp hdisj hy
        simp [f, hyA]
    have hloc : LocallyIntegrableOn (fderiv ℝ f) (Ω : Set _) volume :=
      ((continuousOn_const :
        ContinuousOn (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (Ω : Set _)).congr
        fun x hx ↦ (hfderiv x hx).fderiv).locallyIntegrableOn Ω.isOpen.measurableSet
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
      (fun x hx ↦ (hfderiv x hx).differentiableAt)
    refine (hw.congr_ae memLp_openIndicator.coeFn_toLp.symm).congr_ae_deriv ?_
    have hz := Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    filter_upwards [hz, ae_restrict_mem Ω.isOpen.measurableSet] with x hx0 hxΩ
    rw [hx0, Pi.zero_apply, map_zero, (hfderiv x hxΩ).fderiv])

private theorem value_openIndicatorW1p_ae {n : ℕ}
    {Ω A B : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A : Set _) ∪ (B : Set _))
    (hdisj : Disjoint (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p.value (openIndicatorW1p hcov hdisj) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (A : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ 1) := by
  rw [openIndicatorW1p, W1p.value_mk]
  exact memLp_openIndicator.coeFn_toLp

private theorem gradient_openIndicatorW1p {n : ℕ}
    {Ω A B : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (A : Set _) ∪ (B : Set _))
    (hdisj : Disjoint (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p.gradient (openIndicatorW1p hcov hdisj) = 0 := by
  rw [openIndicatorW1p, W1p.gradient_mk]

private theorem neumannEigenvalue_one_eq_zero_of_disjoint_cover {n : ℕ}
    {Ω U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ≤ Ω) (hV : V ≤ Ω)
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (U : Set _) ∪ (V : Set _))
    (hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin n))))
    (hneU : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hneV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] :
    neumannEigenvalue Ω 1 = 0 := by
  classical
  have hcov' : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin n))) ∪ (U : Set (EuclideanSpace ℝ (Fin n))) :=
    hcov.trans (Set.union_comm (U : Set (EuclideanSpace ℝ (Fin n)))
      (V : Set (EuclideanSpace ℝ (Fin n)))).subset
  let u₁ : W1p volume Ω 2 := openIndicatorW1p hcov hdisj
  let u₂ : W1p volume Ω 2 := openIndicatorW1p hcov' hdisj.symm
  have hu₁_val := value_openIndicatorW1p_ae hcov hdisj
  have hu₂_val := value_openIndicatorW1p_ae hcov' hdisj.symm
  have hu₁_grad : W1p.gradient u₁ = 0 := gradient_openIndicatorW1p _ _
  have hu₂_grad : W1p.gradient u₂ = 0 := gradient_openIndicatorW1p _ _
  let b : Fin 2 → W1p volume Ω 2 := ![u₁, u₂]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval0 : W1p.value (∑ i : Fin 2, c i • b i) = 0 := by
      rw [hc, map_zero]
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        c 0 * (U : Set _).indicator (fun _ ↦ (1 : ℝ)) x +
          c 1 * (V : Set _).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      have hsum : W1p.value (c 0 • u₁ + c 1 • u₂) = 0 := by
        simpa [Fin.sum_univ_two, b] using hval0
      have h1 := W1p.value_add_ae (c 0 • u₁) (c 1 • u₂)
      have h2 := W1p.value_smul_ae (c 0) u₁
      have h3 := W1p.value_smul_ae (c 1) u₂
      have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      filter_upwards [h1, h2, h3, hu₁_val, hu₂_val, hz] with x hx1 hx2 hx3 hxu1 hxu2 hxz
      have hxeq : W1p.value (c 0 • u₁ + c 1 • u₂) x = 0 := by rw [hsum]; exact hxz
      rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hxu1, hxu2] at hxeq
      exact hxeq
    have haeU := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU) hae
    have haeV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV) hae
    have hne_aeU : (ae (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
      ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr (U.isOpen.measure_pos volume hneU).ne')
    have hne_aeV : (ae (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
      ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr (V.isOpen.measure_pos volume hneV).ne')
    obtain ⟨xU, hxU_eq, hxU_mem⟩ :=
      (haeU.and (ae_restrict_mem U.isOpen.measurableSet)).exists
    obtain ⟨xV, hxV_eq, hxV_mem⟩ :=
      (haeV.and (ae_restrict_mem V.isOpen.measurableSet)).exists
    have hxU_notV : xU ∉ (V : Set _) := Set.disjoint_left.mp hdisj hxU_mem
    have hxV_notU : xV ∉ (U : Set _) := Set.disjoint_right.mp hdisj hxV_mem
    simp only [Set.indicator_of_mem hxU_mem, Set.indicator_of_notMem hxU_notV,
      mul_one, mul_zero, add_zero] at hxU_eq
    simp only [Set.indicator_of_notMem hxV_notU, Set.indicator_of_mem hxV_mem,
      mul_zero, mul_one, zero_add] at hxV_eq
    intro i
    fin_cases i
    · exact hxU_eq
    · exact hxV_eq
  let W : Submodule ℝ (W1p volume Ω 2) := Submodule.span ℝ (Set.range b)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range b)
  have hdim : Module.finrank ℝ W = 1 + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hgradW :
      W ≤ LinearMap.ker (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [b, LinearMap.mem_ker, hu₁_grad, hu₂_grad]
  have hle : neumannEigenvalue Ω 1 ≤ 0 := by
    refine neumannEigenvalue_le_of_finrank hdim (C := 0) fun w hw _ ↦ ?_
    have hgw : W1p.gradient w = 0 := by
      simpa [LinearMap.mem_ker] using hgradW hw
    simp [hgw]
  exact le_antisymm hle (neumannEigenvalue_nonneg Ω 1)

/-- On the union `U ⊔ V` of any two disjoint nonempty finite-volume open subsets of `ℝ^n`, the
first nontrivial variational Neumann eigenvalue vanishes: `μ_1(U ⊔ V) = 0`. -/
theorem neumannEigenvalue_one_sup_eq_zero_of_disjoint {n : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin n))))
    (hneU : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hneV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfinU : volume (U : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hfinV : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :
    neumannEigenvalue (U ⊔ V) 1 = 0 := by
  have hfinΩ : volume ((U ⊔ V : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (measure_union_le (U : Set (EuclideanSpace ℝ (Fin n)))
      (V : Set (EuclideanSpace ℝ (Fin n)))).trans_lt (ENNReal.add_lt_top.mpr ⟨hfinU, hfinV⟩)
  have : IsFiniteMeasure (volume.restrict
      ((U ⊔ V : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hfinΩ.ne
  exact neumannEigenvalue_one_eq_zero_of_disjoint_cover le_sup_left le_sup_right
    Subset.rfl hdisj hneU hneV

/-- Hypothesis-sharpness of convexity in the Payne–Weinberger inequality: there exists a nonempty
bounded non-convex open subset `Ω ⊆ ℝ^1` for which `μ_1(Ω) < π^2 / (diam Ω)^2`. -/
theorem exists_nonconvex_lt_payne_weinberger :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 1)),
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ¬ Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      neumannEigenvalue Ω 1 <
        Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 1))) ^ 2 := by
  let U := intervalDomain (-2) (-1)
  let V := intervalDomain 1 2
  let Ω := U ⊔ V
  have hneU : (U : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr (by norm_num)
  have hneV : (V : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr (by norm_num)
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := hneU.mono Set.subset_union_left
  have hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isBounded_intervalDomain.union isBounded_intervalDomain
  have hnotconv : ¬ Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro hconv
    let x := lineEquiv (-3 / 2)
    let y := lineEquiv (3 / 2)
    have hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
      Or.inl (by simp [U, x, mem_intervalDomain, lineEquiv_apply_zero]; norm_num)
    have hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
      Or.inr (by simp [V, y, mem_intervalDomain, lineEquiv_apply_zero]; norm_num)
    have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = 0 := by
      change (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * y 0 = 0
      simp [x, y, lineEquiv_apply_zero]
      ring
    rcases hmid with hU | hV
    · rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Ioo, h0] at hU; linarith
    · rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Ioo, h0] at hV; linarith
  have hdisj : Disjoint (U : Set (EuclideanSpace ℝ (Fin 1)))
      (V : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Ioo] at hxU hxV
    linarith
  have hfinU : volume (U : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
    rw [volume_intervalDomain]; exact ENNReal.ofReal_lt_top
  have hfinV : volume (V : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
    rw [volume_intervalDomain]; exact ENNReal.ofReal_lt_top
  have hmu0 : neumannEigenvalue Ω 1 = 0 :=
    neumannEigenvalue_one_sup_eq_zero_of_disjoint hdisj hneU hneV hfinU hfinV
  have hd : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    Ω.isOpen.diam_pos hb hne.choose_spec
  refine ⟨Ω, hne, hb, hnotconv, ?_⟩
  rw [hmu0]
  positivity

end Spectral
