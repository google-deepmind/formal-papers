/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.EulerLagrange
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.InnerProductSpace.Laplacian.LpDecay
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Topology.MetricSpace.Holder

/-!
# Classical $C^2$ Regularity, Decay, and Positivity of Semilinear Elliptic Ground States

Every Sobolev-subcritical weak solution $u \in H^1(\mathbb{R}^N)$ of
$-\Delta u + \lambda u = |u|^{p-2} u$ ($N \ge 1$, $\lambda > 0$, $2 < p$, and
$p < 2N/(N - 2)$ when $N \ge 3$) admits a globally $C^2$ classical representative $g$ with
$g = u$ and $\nabla g = \nabla u$ almost everywhere, solving $-\Delta g + \lambda g = |g|^{p-2} g$
pointwise and decaying to $0$ at infinity. Nonnegative nontrivial classical solutions (for any
$N \in \mathbb{N}$ and $\lambda > 0$) are strictly positive everywhere and (for $p > 2$ and
decaying solutions) decay exponentially at any rate $c \in (0, \sqrt{\lambda})$. In the
mass-subcritical regime $2 < p < 2 + 4/N$, every mass-sphere minimizer is sign-definite (either
strictly positive or strictly negative everywhere). All results are proved under standard Lean
axioms.

## Main declarations

* `PaperLib.Analysis.SemilinearEllipticSplitting.exists_c2_rep_of_weak_sol`: $C^2$ classical
  representative, pointwise PDE, weak-gradient agreement, and decay at infinity for every
  Sobolev-subcritical weak solution $u \in H^1(\mathbb{R}^N)$ of
  $-\Delta u + \lambda u = |u|^{p-2} u$.
* `PaperLib.Analysis.SemilinearEllipticSplitting.exists_c2_rep_of_isAutonomousLimitSol`:
  specialization to `TauCeti.IsAutonomousLimitSol` in the energy-subcritical regime.
* `PaperLib.Analysis.SemilinearEllipticSplitting.exists_exp_decay_of_c2_pos_sol`: exponential
  decay at any rate $c \in (0, \sqrt{\lambda})$ for nonnegative decaying $C^2$ solutions ($p > 2$).
* `PaperLib.Analysis.SemilinearEllipticSplitting.pos_of_nonneg_nonzero_c2_sol`: strict positivity
  of nonnegative nontrivial $C^2$ solutions via the strong minimum principle.
* `PaperLib.Analysis.SemilinearEllipticSplitting.sign_definite_c2_rep_of_minimizer`: sign
  definiteness and strictly positive or negative $C^2$ representative for every mass-sphere
  minimizer ($2 < p < 2 + 4/N$).

## References

* H. Berestycki and P.-L. Lions, *Nonlinear scalar field equations, I. Existence of a ground state*,
  Arch. Rational Mech. Anal. **82** (1983), no. 4, 313–345, `doi:10.1007/bf00250555`.
* B. Gidas, W.-M. Ni, and L. Nirenberg, *Symmetry and related properties via the maximum
  principle*, Comm. Math. Phys. **68** (1979), no. 3, 209–243, `doi:10.1007/bf01221125`.
* J. Moser, *A new proof of de Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math. **13** (1960), no. 3, 457–468,
  `doi:10.1002/cpa.3160130308`.
* M. H. Protter and H. F. Weinberger, *Maximum Principles in Differential Equations*, Springer,
  1984, `doi:10.1007/978-1-4612-5282-5`.
* V. Volpert, *Elliptic Partial Differential Equations*, Birkhäuser, 2011,
  `doi:10.1007/978-3-0346-0537-3`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.SemilinearEllipticSplitting

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Weak-solution bridge and scalar nonlinearity regularity -/

section WeakBridge

private lemma volume_restrict_top (N : ℕ) :
    (volume.restrict (⊤Ω[N] : Set ℝ^[N])) = (volume : Measure ℝ^[N]) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_volume_of_restrict_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [volume_restrict_top] at h

private lemma integrable_volume_of_restrict_top {N : ℕ} {f : ℝ^[N] → ℝ}
    (h : Integrable f (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) : Integrable f volume := by
  rwa [volume_restrict_top] at h

private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma memLp_value_of_sobolev_subcritical {N : ℕ} {p : ℝ} (hN : 1 ≤ N) (hp2 : 2 < p)
    (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (u : H¹(⊤Ω[N])) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal p) volume := by
  have hp : IsEnergySubcritical N p :=
    isEnergySubcritical_iff.mpr ⟨hN, hp2, fun h3 ↦ by
      simpa only [sobolevCriticalExp_def] using hp_sub h3⟩
  exact memLp_value_of_subcritical_gain hN hp2.le hp.subcritical_gain
    ⟨u, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩

private lemma integrable_pow_mul_of_sobolev_subcritical {N : ℕ} {p : ℝ} (hN : 1 ≤ N) (hp2 : 2 < p)
    (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (u v : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x)
      volume := by
  have hp0 : 0 < p := by linarith
  have hu := memLp_value_of_sobolev_subcritical hN hp2 hp_sub u
  have hv := memLp_value_of_sobolev_subcritical hN hp2 hp_sub v
  have hpow : ∀ w : H¹(⊤Ω[N]), MemLp (W1p.value w : ℝ^[N] → ℝ) (ENNReal.ofReal p) volume →
      Integrable (fun x : ℝ^[N] ↦ |W1p.value w x| ^ p) volume := fun w hw ↦ by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x) volume :=
    (((hu.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
      hu.aestronglyMeasurable).mul hv.aestronglyMeasurable
  refine ((hpow u hu).add (hpow v hv)).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  set a : ℝ := |W1p.value u x|
  set b : ℝ := |W1p.value v x|
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Pi.add_apply]
  by_cases ha0 : a = 0
  · dsimp only [a] at ha0
    rw [ha0]
    simp only [Real.zero_rpow (by linarith : p - 2 ≠ 0), zero_mul, Real.zero_rpow hp0.ne',
      zero_add]
    exact Real.rpow_nonneg (abs_nonneg _) p
  · have hpos : 0 < a := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha0)
    have h1 : a ^ (p - 2) * a = a ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [h1]
    rcases le_total a b with hab | hba
    · have hle : a ^ (p - 1) * b ≤ b ^ p := by
        calc a ^ (p - 1) * b ≤ b ^ (p - 1) * b := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) hab (by linarith)) (abs_nonneg _)
          _ = b ^ p := by
              conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (hpos.trans_le hab),
                Real.rpow_one]
      linarith [Real.rpow_nonneg (abs_nonneg (W1p.value u x)) p]
    · have hle : a ^ (p - 1) * b ≤ a ^ p := by
        calc a ^ (p - 1) * b ≤ a ^ (p - 1) * a :=
              mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg (abs_nonneg _) _)
          _ = a ^ p := by
              conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      linarith [Real.rpow_nonneg (abs_nonneg (W1p.value v x)) p]

private lemma energyFormH1_eq_setIntegral_of_weak_sol {N : ℕ} {p lam : ℝ} (hN : 1 ≤ N)
    (hp2 : 2 < p) (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2)) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x)
    {f : ℝ^[N] → ℝ}
    (hf_ae : f =ᵐ[volume] fun x : ℝ^[N] ↦
      |W1p.value u x| ^ (p - 2) * W1p.value u x - lam * W1p.value u x) :
    ∀ v : H₀¹(⊤Ω[N]),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 u (v : H¹(⊤Ω[N])) =
        ∫ x in ⊤Ω[N], f x * W1p.value (v : H¹(⊤Ω[N])) x := by
  intro v
  rw [PDE.energyFormH1_one_zero_zero_eq_inner]
  have heq := hsol (v : H¹(⊤Ω[N]))
  have hpow_int := integrable_pow_mul_of_sobolev_subcritical hN hp2 hp_sub u (v : H¹(⊤Ω[N]))
  have hinner_eq : lam * ⟪W1p.value u, W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x : ℝ^[N], lam * W1p.value u x * W1p.value (v : H¹(⊤Ω[N])) x := by
    rw [L2.inner_def, setIntegral_top_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hlin_int : Integrable (fun x : ℝ^[N] ↦
      lam * W1p.value u x * W1p.value (v : H¹(⊤Ω[N])) x) volume := by
    have h1 := integrable_volume_of_restrict_top
      ((L2.integrable_inner (W1p.value u) (W1p.value (v : H¹(⊤Ω[N])))).const_mul lam)
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsub : (∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x *
        W1p.value (v : H¹(⊤Ω[N])) x) -
      (∫ x : ℝ^[N], lam * W1p.value u x * W1p.value (v : H¹(⊤Ω[N])) x) =
      ∫ x in ⊤Ω[N], f x * W1p.value (v : H¹(⊤Ω[N])) x := by
    rw [← integral_sub hpow_int hlin_int, setIntegral_top_eq]
    refine integral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [hx]; ring
  linarith

private lemma hasDerivAt_abs_rpow_mul_self {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p * t) ((p + 1) * |x| ^ p) x := by
  have hd := (hasFDerivAt_norm_rpow_smul_self (E := ℝ) hp x).hasDerivAt
  simp only [Real.norm_eq_abs, smul_eq_mul] at hd
  refine hd.congr_deriv ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rcases hp.eq_or_lt with rfl | hp
    · simp
    · simp [Real.zero_rpow hp.ne']
  · have h : |x| ^ (p - 2) * (x * x) = |x| ^ p := by
      rw [← abs_mul_abs_self, ← sq, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.2 hx)]
      norm_num
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, RCLike.inner_apply, conj_trivial,
      one_mul]
    linear_combination p * h

private lemma contDiff_one_abs_rpow_mul_self_sub {p lam : ℝ} (hp : 2 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ (p - 2) * t - lam * t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ |t| ^ (p - 2) * t - lam * t)
      ((p - 1) * |x| ^ (p - 2) - lam) x := fun x ↦ by
    have h1 := hasDerivAt_abs_rpow_mul_self (p := p - 2) (by linarith) x
    have hp1 : p - 2 + 1 = p - 1 := by ring
    rw [hp1] at h1
    have h2 : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    exact h1.sub h2
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun t : ℝ ↦ |t| ^ (p - 2) * t - lam * t) =
      fun x : ℝ ↦ (p - 1) * |x| ^ (p - 2) - lam :=
    funext fun x ↦ (hd x).deriv
  rw [hderiv_eq]
  refine (continuous_const.mul
    (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by linarith))).sub continuous_const

end WeakBridge

/-! ### Global Brezis--Kato $L^q$ bootstrap for $N \ge 3$ -/

section BrezisKato

private def truncOddPow (α M t : ℝ) : ℝ :=
  if |t| ≤ M then |t| ^ (α - 1) * t
  else (α * M ^ (α - 1)) * t - (α - 1) * M ^ α * (if 0 ≤ t then 1 else -1)

private lemma truncOddPow_zero {α M : ℝ} (hM : 0 < M) : truncOddPow α M 0 = 0 := by
  unfold truncOddPow
  simp [hM.le]

private lemma truncOddPow_eq_of_abs_le {α M t : ℝ} (ht : |t| ≤ M) :
    truncOddPow α M t = |t| ^ (α - 1) * t := by
  unfold truncOddPow
  simp [ht]

private lemma truncOddPow_neg {α M : ℝ} (hM : 0 < M) (t : ℝ) :
    truncOddPow α M (-t) = -truncOddPow α M t := by
  unfold truncOddPow
  rw [abs_neg]
  split_ifs with h1 h2 h3
  · ring
  · have ht0 : t = 0 := le_antisymm (by linarith) h3
    rw [ht0, abs_zero] at h1; exact (h1 hM.le).elim
  · ring
  · ring
  · exfalso; linarith

private lemma truncOddPow_eq_pos_tail {α M t : ℝ} (hM : 0 < M) (ht : M ≤ t) :
    truncOddPow α M t = (α * M ^ (α - 1)) * t - (α - 1) * M ^ α := by
  have ht0 : 0 ≤ t := hM.le.trans ht
  unfold truncOddPow
  simp only [ht0, ↓reduceIte, mul_one]
  split_ifs with h1
  · have hteq : t = M := le_antisymm (by rwa [abs_of_nonneg ht0] at h1) ht
    rw [hteq, abs_of_pos hM]
    have hpow : M ^ (α - 1) * M = M ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hM, Real.rpow_one]
    calc M ^ (α - 1) * M = M ^ α := hpow
      _ = α * M ^ α - (α - 1) * M ^ α := by ring
      _ = α * (M ^ (α - 1) * M) - (α - 1) * M ^ α := by rw [hpow]
      _ = (α * M ^ (α - 1)) * M - (α - 1) * M ^ α := by ring
  · rfl

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hL : HasDerivWithinAt f f' (Iic a) a) (hR : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a := by
  rw [hasDerivAt_iff_tendsto_slope, ← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · exact (hasDerivWithinAt_iff_tendsto_slope.mp hL).mono_left
      (nhdsWithin_mono a fun x hx ↦ ⟨le_of_lt hx, ne_of_lt hx⟩)
  · exact (hasDerivWithinAt_iff_tendsto_slope.mp hR).mono_left
      (nhdsWithin_mono a fun x hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)

private lemma hasDerivAt_truncOddPow_of_nonneg {α M t : ℝ} (hα : 1 < α) (hM : 0 < M)
    (ht : 0 ≤ t) :
    HasDerivAt (truncOddPow α M) (α * (min |t| M) ^ (α - 1)) t := by
  rcases lt_trichotomy t M with hlt | hteq | hgt
  · have habs : |t| < M := by rwa [abs_of_nonneg ht]
    have hopen : IsOpen {s : ℝ | |s| < M} := isOpen_lt continuous_abs continuous_const
    have heq : truncOddPow α M =ᶠ[𝓝 t] fun s : ℝ ↦ |s| ^ (α - 1) * s :=
      (hopen.eventually_mem habs).mono fun s hs ↦ truncOddPow_eq_of_abs_le (le_of_lt hs)
    rw [min_eq_left habs.le]
    have hd := hasDerivAt_abs_rpow_mul_self (p := α - 1) (by linarith) t
    rw [sub_add_cancel] at hd
    exact hd.congr_of_eventuallyEq heq
  · subst t
    rw [abs_of_pos hM, min_self]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have heqL : truncOddPow α M =ᶠ[𝓝[Iic M] M] fun s : ℝ ↦ |s| ^ (α - 1) * s := by
        have hpos : Ioi (0 : ℝ) ∈ 𝓝 M := isOpen_Ioi.mem_nhds hM
        filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with s hs0 hsM
        exact truncOddPow_eq_of_abs_le (by rw [abs_of_pos hs0]; exact hsM)
      have hd := hasDerivAt_abs_rpow_mul_self (p := α - 1) (by linarith) M
      rw [sub_add_cancel] at hd
      have hdL := hd.hasDerivWithinAt.congr_of_eventuallyEq heqL
        (truncOddPow_eq_of_abs_le (by rw [abs_of_pos hM]))
      rwa [abs_of_pos hM] at hdL
    · have heqR : EqOn (truncOddPow α M)
          (fun s : ℝ ↦ (α * M ^ (α - 1)) * s - (α - 1) * M ^ α) (Ici M) :=
        fun s hs ↦ truncOddPow_eq_pos_tail hM hs
      have hdR : HasDerivAt (fun s : ℝ ↦ (α * M ^ (α - 1)) * s - (α - 1) * M ^ α)
          (α * M ^ (α - 1)) M := by
        simpa using ((hasDerivAt_id M).const_mul (α * M ^ (α - 1))).sub_const ((α - 1) * M ^ α)
      exact hdR.hasDerivWithinAt.congr heqR (heqR le_rfl)
  · have heq : truncOddPow α M =ᶠ[𝓝 t]
        fun s : ℝ ↦ (α * M ^ (α - 1)) * s - (α - 1) * M ^ α :=
      (isOpen_Ioi.eventually_mem hgt).mono fun s hs ↦ truncOddPow_eq_pos_tail hM (le_of_lt hs)
    have hd : HasDerivAt (fun s : ℝ ↦ (α * M ^ (α - 1)) * s - (α - 1) * M ^ α)
        (α * M ^ (α - 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (α * M ^ (α - 1))).sub_const ((α - 1) * M ^ α)
    rw [abs_of_nonneg ht, min_eq_right hgt.le]
    exact hd.congr_of_eventuallyEq heq

private lemma hasDerivAt_truncOddPow {α M : ℝ} (hα : 1 < α) (hM : 0 < M) (t : ℝ) :
    HasDerivAt (truncOddPow α M) (α * (min |t| M) ^ (α - 1)) t := by
  rcases le_total 0 t with ht | ht
  · exact hasDerivAt_truncOddPow_of_nonneg hα hM ht
  · have hpos : 0 ≤ -t := neg_nonneg.mpr ht
    have hd := ((hasDerivAt_truncOddPow_of_nonneg hα hM hpos).comp t (hasDerivAt_id t).neg).neg
    have hcongr := hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Function.comp_apply, Pi.neg_apply]
      rw [truncOddPow_neg hM, neg_neg])
    refine hcongr.congr_deriv ?_
    rw [abs_neg]; ring

private lemma contDiff_one_truncOddPow {α M : ℝ} (hα : 1 < α) (hM : 0 < M) :
    ContDiff ℝ 1 (truncOddPow α M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_truncOddPow hα hM t).differentiableAt, ?_⟩
  have heq : deriv (truncOddPow α M) = fun t : ℝ ↦ α * (min |t| M) ^ (α - 1) :=
    funext fun t ↦ (hasDerivAt_truncOddPow hα hM t).deriv
  rw [heq]
  exact continuous_const.mul
    ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr (by linarith))

private lemma nnnorm_deriv_truncOddPow_le {α M : ℝ} (hα : 1 < α) (hM : 0 < M) (t : ℝ) :
    ‖deriv (truncOddPow α M) t‖₊ ≤ (α * M ^ (α - 1)).toNNReal := by
  rw [(hasDerivAt_truncOddPow hα hM t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  have hmin_nn : 0 ≤ min |t| M := le_min (abs_nonneg t) hM.le
  rw [abs_of_nonneg (by positivity)]
  have hle : (min |t| M) ^ (α - 1) ≤ M ^ (α - 1) :=
    Real.rpow_le_rpow hmin_nn (min_le_right _ _) (by linarith)
  exact mul_le_mul_of_nonneg_left hle (by linarith)

private lemma mul_truncOddPow_bounds_of_nonneg {α M t : ℝ} (hα : 1 < α) (hM : 0 < M)
    (ht : 0 ≤ t) :
    0 ≤ t * truncOddPow α M t ∧ t * truncOddPow α M t ≤ α * t ^ (α + 1) := by
  rcases le_total t M with hle | hge
  · rw [truncOddPow_eq_of_abs_le (by rwa [abs_of_nonneg ht]), abs_of_nonneg ht]
    by_cases ht0 : t = 0
    · subst ht0; simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hpow : t * (t ^ (α - 1) * t) = t ^ (α + 1) := by
        have h1 : t ^ (α - 1) * t = t ^ α := by
          conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add htpos, Real.rpow_one]
        have h2 : t ^ α * t = t ^ (α + 1) := by
          rw [Real.rpow_add htpos, Real.rpow_one]
        calc t * (t ^ (α - 1) * t) = t ^ (α - 1) * t * t := by ring
          _ = t ^ α * t := by rw [h1]
          _ = t ^ (α + 1) := h2
      rw [hpow]
      exact ⟨Real.rpow_nonneg ht _, le_mul_of_one_le_left (Real.rpow_nonneg ht _) hα.le⟩
  · rw [truncOddPow_eq_pos_tail hM hge]
    have htpos : 0 < t := hM.trans_le hge
    have hpowM : M ^ (α - 1) * M = M ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hM, Real.rpow_one]
    have hF_nn : 0 ≤ (α * M ^ (α - 1)) * t - (α - 1) * M ^ α := by
      have h1 : M ^ (α - 1) * M ≤ M ^ (α - 1) * t :=
        mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hM.le _)
      nlinarith [Real.rpow_nonneg hM.le α]
    have hF_le : (α * M ^ (α - 1)) * t - (α - 1) * M ^ α ≤ α * t ^ α := by
      have h1 : M ^ (α - 1) ≤ t ^ (α - 1) := Real.rpow_le_rpow hM.le hge (by linarith)
      have h2 : t ^ (α - 1) * t = t ^ α := by
        conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add htpos, Real.rpow_one]
      have h1t : M ^ (α - 1) * t ≤ t ^ (α - 1) * t := mul_le_mul_of_nonneg_right h1 ht
      have h3 : (α * M ^ (α - 1)) * t ≤ α * t ^ α := by nlinarith
      nlinarith [Real.rpow_nonneg hM.le α]
    refine ⟨mul_nonneg ht hF_nn, ?_⟩
    have hpowt : t * (α * t ^ α) = α * t ^ (α + 1) := by
      rw [Real.rpow_add htpos, Real.rpow_one]; ring
    calc t * ((α * M ^ (α - 1)) * t - (α - 1) * M ^ α)
        ≤ t * (α * t ^ α) := mul_le_mul_of_nonneg_left hF_le ht
      _ = α * t ^ (α + 1) := hpowt

private lemma mul_truncOddPow_nonneg {α M : ℝ} (hα : 1 < α) (hM : 0 < M) (t : ℝ) :
    0 ≤ t * truncOddPow α M t := by
  rcases le_total 0 t with ht | ht
  · exact (mul_truncOddPow_bounds_of_nonneg hα hM ht).1
  · have h := (mul_truncOddPow_bounds_of_nonneg hα hM (neg_nonneg.mpr ht)).1
    rw [truncOddPow_neg hM] at h; linarith

private lemma mul_truncOddPow_le {α M : ℝ} (hα : 1 < α) (hM : 0 < M) (t : ℝ) :
    t * truncOddPow α M t ≤ α * |t| ^ (α + 1) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact (mul_truncOddPow_bounds_of_nonneg hα hM ht).2
  · rw [abs_of_nonpos ht]
    have h := (mul_truncOddPow_bounds_of_nonneg hα hM (neg_nonneg.mpr ht)).2
    rw [truncOddPow_neg hM] at h; linarith

private lemma deriv_truncOddPow_eq_sq {s M : ℝ} (hs : 1 < s) (hM : 0 < M) (t : ℝ) :
    deriv (truncOddPow (2 * s - 1) M) t =
      ((2 * s - 1) / s ^ 2) * (deriv (truncOddPow s M) t) ^ 2 := by
  rw [(hasDerivAt_truncOddPow (by linarith) hM t).deriv,
    (hasDerivAt_truncOddPow hs hM t).deriv]
  have hmin_nn : 0 ≤ min |t| M := le_min (abs_nonneg t) hM.le
  have hs0 : s ≠ 0 := by linarith
  have hpow : ((min |t| M) ^ (s - 1)) ^ 2 = (min |t| M) ^ (2 * s - 1 - 1) := by
    rw [← Real.rpow_natCast ((min |t| M) ^ (s - 1)) 2, ← Real.rpow_mul hmin_nn]
    congr 1; push_cast; ring
  rw [mul_pow, hpow]
  field_simp [hs0]

private lemma exists_h1_contDiffComp {N : ℕ} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (u : H¹(⊤Ω[N])) :
    ∃ v : H¹(⊤Ω[N]),
      (W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume] (fun x ↦ F (W1p.value u x)) ∧
      (W1p.gradient v : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        (fun x ↦ deriv F (W1p.value u x) • W1p.gradient u x) ∧
      ‖W1p.gradient v‖ ^ 2 =
        ∫ x : ℝ^[N], (deriv F (W1p.value u x)) ^ 2 * ‖W1p.gradient u x‖ ^ 2 := by
  let w : H¹(⊤Ω[N]) := W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u
  have hval : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ F (W1p.value u x) := by
    simpa only [volume_restrict_top] using
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 u
  have hgrad : (W1p.gradient w : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ deriv F (W1p.value u x) • W1p.gradient u x := by
    simpa only [volume_restrict_top] using
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 u
  refine ⟨w, hval, hgrad, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_top_eq]
  refine integral_congr_ae (hgrad.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [real_inner_self_eq_norm_sq, hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma exists_sobolev_top_const {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : H¹(⊤Ω[N]),
      MemLp (W1p.value v : ℝ^[N] → ℝ)
        (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))) volume ∧
      (eLpNorm (W1p.value v : ℝ^[N] → ℝ)
        (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))) volume).toReal ≤
        C * ‖W1p.gradient v‖ := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set q : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hq_pos : 0 < q := by positivity
  set pstar : ℝ≥0∞ := ENNReal.ofReal q
  have hpstar_ne : pstar ≠ ∞ := ENNReal.ofReal_ne_top
  have hexp :
      pstar⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    have h1 : pstar⁻¹ = ENNReal.ofReal (((N : ℝ) - 2) / (2 * (N : ℝ))) := by
      rw [← ENNReal.ofReal_inv_of_pos hq_pos]
      congr 1; simp [q]
    have h2 : ((N : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / (N : ℝ)) := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < N)]
      simp [one_div]
    have h3 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]
    rw [h1, h2, h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [(by linarith : (N : ℝ) ≠ 0)]
    ring
  refine ⟨max 0 (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ^[N])
    (2 : ℝ≥0∞).toReal), le_max_left _ _, fun v ↦ ?_⟩
  let emb := W1p.sobolevEmbeddingTopL (mu := (volume : Measure ℝ^[N])) (p := 2) hpstar_ne hexp v
  have hae : (emb : ℝ^[N] → ℝ) =ᵐ[volume] (W1p.value v : ℝ^[N] → ℝ) := by
    simpa only [volume_restrict_top] using W1p.coeFn_sobolevEmbeddingTopL hpstar_ne hexp v
  have hmem : MemLp (W1p.value v : ℝ^[N] → ℝ) pstar volume := by
    have hmem_emb : MemLp (emb : ℝ^[N] → ℝ) pstar volume := by
      simpa only [volume_restrict_top] using Lp.memLp emb
    exact hmem_emb.ae_eq hae
  have hnorm_eq : (eLpNorm (W1p.value v : ℝ^[N] → ℝ) pstar volume).toReal = ‖emb‖ := by
    rw [Lp.norm_def, ← eLpNorm_congr_ae hae]
    exact congrArg (fun μ ↦ (eLpNorm (emb : ℝ^[N] → ℝ) pstar μ).toReal)
      (volume_restrict_top N).symm
  have hle : ‖emb‖ ≤
      SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ^[N]) (2 : ℝ≥0∞).toReal *
        ‖W1p.gradient v‖ :=
    W1p.norm_sobolevEmbeddingTopL_le hpstar_ne hexp v
  refine ⟨hmem, ?_⟩
  rw [hnorm_eq]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma lintegral_ofReal_abs_rpow_le_of_eLpNorm {N : ℕ} {f : ℝ^[N] → ℝ} {q B : ℝ}
    (hq : 0 < q) (hB : 0 ≤ B) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hle : (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ B) :
    (∫⁻ x : ℝ^[N], ENNReal.ofReal (|f x| ^ q)) ≤ ENNReal.ofReal (B ^ q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have heq : eLpNorm f (ENNReal.ofReal q) volume =
      (∫⁻ x : ℝ^[N], ENNReal.ofReal (|f x| ^ q)) ^ (1 / q) := by
    rw [eLpNorm_eq_eLpNorm' hq0 hq_top hf.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
      htoReal]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  have h1 : eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hle
  rw [heq] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hB hq.le] at h2
  exact h2

private lemma memLp_of_lintegral_abs_rpow_lt_top {N : ℕ} {f : ℝ^[N] → ℝ} {q : ℝ}
    (hq : 0 < q) (hfm : AEStronglyMeasurable f volume)
    (hlt : (∫⁻ x : ℝ^[N], ENNReal.ofReal (|f x| ^ q)) < ⊤) :
    MemLp f (ENNReal.ofReal q) volume := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top hfm, ENNReal.toReal_ofReal hq.le]
  have heq : (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q) =
      ∫⁻ x : ℝ^[N], ENNReal.ofReal (|f x| ^ q) :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rwa [heq]

private lemma integral_pow_mul_truncOddPow_le {N : ℕ} {g h : ℝ^[N] → ℝ} {p s M : ℝ}
    (hp2 : 2 < p) (hs : 1 < s) (hM_pos : 0 < M)
    (h_ae : h =ᵐ[volume] fun x ↦ truncOddPow (2 * s - 1) M (g x))
    (hint_lhs : Integrable (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x * h x) volume)
    (hint_q0 : Integrable (fun x : ℝ^[N] ↦ |g x| ^ (p - 2 + 2 * s)) volume) :
    (∫ x : ℝ^[N], |g x| ^ (p - 2) * g x * h x) ≤
      (2 * s - 1) * ∫ x : ℝ^[N], |g x| ^ (p - 2 + 2 * s) := by
  have hq0_pos : 0 < p - 2 + 2 * s := by linarith
  rw [← integral_const_mul]
  refine integral_mono_ae hint_lhs (hint_q0.const_mul (2 * s - 1)) (h_ae.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, mul_assoc]
  have hbd := mul_truncOddPow_le (α := 2 * s - 1) (by linarith) hM_pos (g x)
  calc |g x| ^ (p - 2) * (g x * truncOddPow (2 * s - 1) M (g x))
      ≤ |g x| ^ (p - 2) * ((2 * s - 1) * |g x| ^ ((2 * s - 1) + 1)) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (abs_nonneg _) _)
    _ = (2 * s - 1) * |g x| ^ (p - 2 + 2 * s) := by
        by_cases hu0 : g x = 0
        · simp [hu0, Real.zero_rpow (by linarith : p - 2 ≠ 0), Real.zero_rpow hq0_pos.ne']
        · have hpos : 0 < |g x| := abs_pos.mpr hu0
          rw [show (2 * s - 1) + 1 = 2 * s by ring, ← mul_assoc,
            mul_comm (|g x| ^ (p - 2)) (2 * s - 1), mul_assoc, ← Real.rpow_add hpos]

private lemma scalar_brezisKato_grad_le {s lam G V I0 : ℝ} (hs : 1 < s) (hlam : 0 < lam)
    (hV : 0 ≤ V) (hI0 : 0 ≤ I0)
    (heq : ((2 * s - 1) / s ^ 2) * G ^ 2 + lam * V ≤ (2 * s - 1) * I0) :
    G ≤ s * √I0 := by
  have h2s : 0 < 2 * s - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : ((2 * s - 1) / s ^ 2) * G ^ 2 ≤ (2 * s - 1) * I0 := by nlinarith [mul_nonneg hlam.le hV]
  have h2 : G ^ 2 ≤ s ^ 2 * I0 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    have hdiv : s ^ 2 * ((2 * s - 1) / s ^ 2 * G ^ 2) = (2 * s - 1) * G ^ 2 := by
      field_simp [hs0.ne']
    rw [hdiv] at hmul
    exact le_of_mul_le_mul_left (hmul.trans_eq (by ring)) h2s
  have hsq : G ^ 2 ≤ (s * √I0) ^ 2 := by rwa [mul_pow, Real.sq_sqrt hI0]
  nlinarith [Real.sqrt_nonneg I0, mul_nonneg hs0.le (Real.sqrt_nonneg I0)]

private lemma brezisKato_grad_inner_eq {N : ℕ} {s M : ℝ} (hs : 1 < s) (hM_pos : 0 < M)
    {u vF vH : H¹(⊤Ω[N])}
    (hvF_grad : (W1p.gradient vF : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ deriv (truncOddPow (2 * s - 1) M) (W1p.value u x) • W1p.gradient u x)
    (hvH_grad_sq : ‖W1p.gradient vH‖ ^ 2 =
      ∫ x : ℝ^[N], (deriv (truncOddPow s M) (W1p.value u x)) ^ 2 * ‖W1p.gradient u x‖ ^ 2) :
    ⟪W1p.gradient u, W1p.gradient vF⟫_ℝ =
      ((2 * s - 1) / s ^ 2) * ‖W1p.gradient vH‖ ^ 2 := by
  rw [L2.inner_def, setIntegral_top_eq, hvH_grad_sq, ← integral_const_mul]
  refine integral_congr_ae (hvF_grad.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, inner_smul_right, real_inner_self_eq_norm_sq,
    deriv_truncOddPow_eq_sq hs hM_pos (W1p.value u x)]
  ring

private lemma brezisKato_val_inner_nonneg {N : ℕ} {s M : ℝ} (hs : 1 < s) (hM_pos : 0 < M)
    {u vF : H¹(⊤Ω[N])}
    (hvF_val : (W1p.value vF : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ truncOddPow (2 * s - 1) M (W1p.value u x)) :
    0 ≤ ⟪W1p.value u, W1p.value vF⟫_ℝ := by
  rw [L2.inner_def, setIntegral_top_eq]
  refine integral_nonneg_of_ae (hvF_val.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  exact mul_truncOddPow_nonneg (α := 2 * s - 1) (by linarith) hM_pos _

private lemma brezisKato_trunc_bound {N : ℕ} {p lam s M C_S qstar : ℝ}
    (hN : 1 ≤ N) (hp2 : 2 < p) (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2))
    (hlam : 0 < lam) (hs : 1 < s) (hM_pos : 0 < M) (hCS_nn : 0 ≤ C_S)
    (hqstar_pos : 0 < qstar) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x)
    (hint_q0 : Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (p - 2 + 2 * s)) volume)
    (hSob : ∀ v : H¹(⊤Ω[N]),
      MemLp (W1p.value v : ℝ^[N] → ℝ) (ENNReal.ofReal qstar) volume ∧
      (eLpNorm (W1p.value v : ℝ^[N] → ℝ) (ENNReal.ofReal qstar) volume).toReal ≤
        C_S * ‖W1p.gradient v‖) :
    (∫⁻ x : ℝ^[N], ENNReal.ofReal (|truncOddPow s M (W1p.value u x)| ^ qstar)) ≤
      ENNReal.ofReal ((C_S * s * √(∫ x : ℝ^[N],
        |W1p.value u x| ^ (p - 2 + 2 * s))) ^ qstar) := by
  set I0 : ℝ := ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2 + 2 * s)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set B : ℝ := C_S * s * √I0
  have hB_nn : 0 ≤ B := by positivity
  obtain ⟨vF, hvF_val, hvF_grad, _⟩ := exists_h1_contDiffComp
    (contDiff_one_truncOddPow (α := 2 * s - 1) (by linarith) hM_pos)
    (nnnorm_deriv_truncOddPow_le (α := 2 * s - 1) (by linarith) hM_pos)
    (truncOddPow_zero hM_pos) u
  obtain ⟨vH, hvH_val, _, hvH_grad_sq⟩ := exists_h1_contDiffComp
    (contDiff_one_truncOddPow (α := s) hs hM_pos)
    (nnnorm_deriv_truncOddPow_le (α := s) hs hM_pos)
    (truncOddPow_zero hM_pos) u
  have hpow_int' := integrable_pow_mul_of_sobolev_subcritical hN hp2 hp_sub u vF
  have heq := hsol vF
  have hgrad_inner := brezisKato_grad_inner_eq hs hM_pos hvF_grad hvH_grad_sq
  have hval_nonneg := brezisKato_val_inner_nonneg hs hM_pos hvF_val
  have hrhs_le := integral_pow_mul_truncOddPow_le hp2 hs hM_pos hvF_val hpow_int' hint_q0
  have hineq : ((2 * s - 1) / s ^ 2) * ‖W1p.gradient vH‖ ^ 2 +
      lam * ⟪W1p.value u, W1p.value vF⟫_ℝ ≤ (2 * s - 1) * I0 := by
    rw [← hgrad_inner, heq]
    exact hrhs_le
  have hgrad_H : ‖W1p.gradient vH‖ ≤ s * √I0 :=
    scalar_brezisKato_grad_le hs hlam hval_nonneg hI0_nn hineq
  obtain ⟨hvH_mem, hvH_sob⟩ := hSob vH
  have hvH_le : (eLpNorm (W1p.value vH : ℝ^[N] → ℝ) (ENNReal.ofReal qstar) volume).toReal ≤ B := by
    calc (eLpNorm (W1p.value vH : ℝ^[N] → ℝ) (ENNReal.ofReal qstar) volume).toReal
        ≤ C_S * ‖W1p.gradient vH‖ := hvH_sob
      _ ≤ C_S * (s * √I0) := mul_le_mul_of_nonneg_left hgrad_H hCS_nn
      _ = B := by dsimp [B]; ring
  have hlint := lintegral_ofReal_abs_rpow_le_of_eLpNorm hqstar_pos hB_nn hvH_mem hvH_le
  refine (le_of_eq ?_).trans hlint
  refine lintegral_congr_ae (hvH_val.symm.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]

private lemma memLp_of_truncOddPow_bound {N : ℕ} {g : ℝ^[N] → ℝ} {s qstar B : ℝ}
    (hs : 1 < s) (hqstar_pos : 0 < qstar) (hfm : AEStronglyMeasurable g volume)
    (hM_bound : ∀ k : ℕ,
      (∫⁻ x : ℝ^[N], ENNReal.ofReal (|truncOddPow s ((k : ℝ) + 1) (g x)| ^ qstar)) ≤
        ENNReal.ofReal (B ^ qstar)) :
    MemLp g (ENNReal.ofReal (s * qstar)) volume := by
  have hmeas_k : ∀ k : ℕ, AEMeasurable (fun x : ℝ^[N] ↦
      ENNReal.ofReal (|truncOddPow s ((k : ℝ) + 1) (g x)| ^ qstar)) volume := fun k ↦ by
    have hc : Continuous (fun t : ℝ ↦ |truncOddPow s ((k : ℝ) + 1) t| ^ qstar) :=
      ((contDiff_one_truncOddPow hs (by positivity)).continuous.abs).rpow_const
        fun _ ↦ Or.inr hqstar_pos.le
    exact (ENNReal.continuous_ofReal.comp hc).measurable.comp_aemeasurable hfm.aemeasurable
  have hliminf : ∀ x : ℝ^[N],
      ENNReal.ofReal (|g x| ^ (s * qstar)) =
      liminf (fun k : ℕ ↦
        ENNReal.ofReal (|truncOddPow s ((k : ℝ) + 1) (g x)| ^ qstar)) atTop := by
    intro x
    have hev :
        (fun k : ℕ ↦ ENNReal.ofReal (|truncOddPow s ((k : ℝ) + 1) (g x)| ^ qstar)) =ᶠ[atTop]
        (fun _ : ℕ ↦ ENNReal.ofReal (|g x| ^ (s * qstar))) := by
      obtain ⟨K, hK⟩ := exists_nat_gt |g x|
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      dsimp only
      have hle : |g x| ≤ (k : ℝ) + 1 := by
        have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [truncOddPow_eq_of_abs_le hle, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      by_cases hu0 : g x = 0
      · simp [hu0, Real.zero_rpow (by linarith : s - 1 ≠ 0), Real.zero_rpow hqstar_pos.ne',
          Real.zero_rpow (by positivity : s * qstar ≠ 0)]
      · have hpos : 0 < |g x| := abs_pos.mpr hu0
        have h1 : |g x| ^ (s - 1) * |g x| = |g x| ^ s := by
          conv_rhs => rw [show s = (s - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        rw [h1, ← Real.rpow_mul (abs_nonneg _)]
    exact (tendsto_const_nhds.congr' hev.symm).liminf_eq.symm
  have hfatou :
      (∫⁻ x : ℝ^[N], ENNReal.ofReal (|g x| ^ (s * qstar))) ≤
      ENNReal.ofReal (B ^ qstar) := by
    calc (∫⁻ x : ℝ^[N], ENNReal.ofReal (|g x| ^ (s * qstar)))
        = ∫⁻ x : ℝ^[N], liminf (fun k : ℕ ↦
            ENNReal.ofReal (|truncOddPow s ((k : ℝ) + 1) (g x)| ^ qstar)) atTop :=
          lintegral_congr hliminf
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x : ℝ^[N],
            ENNReal.ofReal (|truncOddPow s ((k : ℝ) + 1) (g x)| ^ qstar)) atTop :=
          lintegral_liminf_le' hmeas_k
      _ ≤ ENNReal.ofReal (B ^ qstar) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hM_bound).frequently
  exact memLp_of_lintegral_abs_rpow_lt_top (by positivity) hfm
    (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)

private lemma brezisKato_step {N : ℕ} {p lam s : ℝ} (hN : 3 ≤ N) (hp2 : 2 < p)
    (hp_sub : p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hlam : 0 < lam) (hs : 1 < s)
    {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x)
    (hmem : MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal (p - 2 + 2 * s)) volume) :
    MemLp (W1p.value u : ℝ^[N] → ℝ)
      (ENNReal.ofReal (s * (2 * (N : ℝ) / ((N : ℝ) - 2)))) volume := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hqstar_pos : 0 < 2 * (N : ℝ) / ((N : ℝ) - 2) := by positivity
  have hq0_pos : 0 < p - 2 + 2 * s := by linarith
  have hfm : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume := by
    simpa only [volume_restrict_top] using Lp.aestronglyMeasurable (W1p.value u)
  have hint_q0 : Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (p - 2 + 2 * s)) volume := by
    have h1 := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0_pos).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq0_pos.le, Real.norm_eq_abs] using h1
  obtain ⟨C_S, hCS_nn, hSob⟩ := exists_sobolev_top_const hN
  exact memLp_of_truncOddPow_bound hs hqstar_pos hfm fun k ↦
    brezisKato_trunc_bound (by omega) hp2 (fun _ ↦ hp_sub) hlam hs (by positivity) hCS_nn
      hqstar_pos hsol hint_q0 hSob

private lemma memLp_all_of_weak_sol_ge_three {N : ℕ} {p lam : ℝ} (hN : 3 ≤ N) (hp2 : 2 < p)
    (hp_sub : p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hlam : 0 < lam) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x)
    {Q : ℝ} (hQ : 2 ≤ Q) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal Q) volume := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set qstar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  set δ : ℝ := ((N : ℝ) / ((N : ℝ) - 2)) * (qstar - p)
  have hδ_pos : 0 < δ := mul_pos (div_pos hNpos hN2) (sub_pos.mpr hp_sub)
  have hladder : ∀ k : ℕ, ∃ q : ℝ, qstar + (k : ℝ) * δ ≤ q ∧
      MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal q) volume := by
    intro k
    induction k with
    | zero =>
      obtain ⟨_, _, hSob⟩ := exists_sobolev_top_const hN
      refine ⟨qstar, by simp, (hSob u).1⟩
    | succ k ih =>
      obtain ⟨q, hq_ge, hq_mem⟩ := ih
      set s : ℝ := (q - (p - 2)) / 2
      have hq_ge_qstar : qstar ≤ q :=
        le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hq_ge
      have hs_gt_one : 1 < s := by
        dsimp [s]; linarith
      have hmem_s : MemLp (W1p.value u : ℝ^[N] → ℝ)
          (ENNReal.ofReal (p - 2 + 2 * s)) volume := by
        convert hq_mem using 2; dsimp [s]; ring
      have hnext := brezisKato_step hN hp2 hp_sub hlam hs_gt_one hsol hmem_s
      refine ⟨s * qstar, ?_, hnext⟩
      have hgain : δ ≤ s * qstar - q := by
        have h1 : s * qstar - q =
            (2 / ((N : ℝ) - 2)) * q - ((N : ℝ) / ((N : ℝ) - 2)) * (p - 2) := by
          dsimp [s, qstar]
          field_simp [hN2.ne']
          ring
        have h2 : (2 / ((N : ℝ) - 2)) * qstar ≤ (2 / ((N : ℝ) - 2)) * q :=
          mul_le_mul_of_nonneg_left hq_ge_qstar (by positivity)
        have h4 : (2 / ((N : ℝ) - 2)) * qstar -
            ((N : ℝ) / ((N : ℝ) - 2)) * (p - 2) = δ := by
          dsimp [qstar, δ]
          field_simp [hN2.ne']
          ring
        linarith
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((Q - qstar) / δ)
  obtain ⟨q, hq_ge, hq_mem⟩ := hladder k
  have hQq : Q ≤ q := by
    have hk' : Q - qstar < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
    linarith
  have hu2 : MemLp (W1p.value u : ℝ^[N] → ℝ) 2 volume := by
    simpa only [volume_restrict_top] using Lp.memLp (W1p.value u)
  exact hu2.of_le_of_le hq_mem (by norm_num)
    (by simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hQ)
    (ENNReal.ofReal_le_ofReal hQq)

end BrezisKato

/-! ### Uniform global $L^\infty$ bound in all dimensions $N \ge 1$ -/

section GlobalLinfty

private lemma memLp_abs_rpow_mul_self_of_memLp {N : ℕ} {f : ℝ^[N] → ℝ} {p : ℝ}
    {r : ℝ≥0} (hp : 2 < p) (hr : 1 < r)
    (hf : MemLp f (ENNReal.ofReal ((p - 1) * (r : ℝ))) volume) :
    MemLp (fun x : ℝ^[N] ↦ |f x| ^ (p - 2) * f x) (r : ℝ≥0∞) volume := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast zero_lt_one.trans hr
  have hpr_pos : 0 < (p - 1) * (r : ℝ) := by nlinarith
  have hmeas : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |f x| ^ (p - 2) * f x) volume :=
    ((hf.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hint := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpr_pos).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hpr_pos.le] at hint
  have hlt :
      (∫⁻ x : ℝ^[N], ENNReal.ofReal (|(|f x| ^ (p - 2) * f x)| ^ (r : ℝ))) < ⊤ := by
    have hfeq : ∀ x : ℝ^[N],
        |(|f x| ^ (p - 2) * f x)| ^ (r : ℝ) = |f x| ^ ((p - 1) * (r : ℝ)) := by
      intro x
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hx : f x = 0
      · simp [hx, Real.zero_rpow (by linarith : p - 2 ≠ 0), Real.zero_rpow hr_pos.ne',
          Real.zero_rpow hpr_pos.ne']
      · have hpos : 0 < |f x| := abs_pos.mpr hx
        have h1 : |f x| ^ (p - 2) * |f x| = |f x| ^ (p - 1) := by
          conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        rw [h1, ← Real.rpow_mul (abs_nonneg _)]
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hfin
    refine (le_of_eq (lintegral_congr fun x ↦ ?_)).trans_lt hfin
    rw [hfeq x, Real.norm_eq_abs]
  simpa only [ENNReal.ofReal_coe_nnreal] using memLp_of_lintegral_abs_rpow_lt_top hr_pos hmeas hlt

private def rhsFn {N : ℕ} (p lam : ℝ) (g : ℝ^[N] → ℝ) (x : ℝ^[N]) : ℝ :=
  |g x| ^ (p - 2) * g x - lam * g x

private lemma exists_unif_ball_memLp_rhs_ge_three {N : ℕ} {p lam : ℝ} (hN3 : 3 ≤ N)
    (hp2 : 2 < p) (hp_sub : p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hlam : 0 < lam) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x) :
    ∃ (r : ℝ≥0) (B : ℝ), 1 < r ∧ (N : ℝ) < 2 * (r : ℝ) ∧ 0 ≤ B ∧
      ∀ z : ℝ^[N],
        MemLp (rhsFn p lam (W1p.value u : ℝ^[N] → ℝ)) (r : ℝ≥0∞)
          (volume.restrict (ball z (2 * ((N : ℝ) + 1)))) ∧
        (eLpNorm (rhsFn p lam (W1p.value u : ℝ^[N] → ℝ)) (r : ℝ≥0∞)
          (volume.restrict (ball z (2 * ((N : ℝ) + 1))))).toReal ≤ B := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  set r : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
  have hr_coe : (r : ℝ) = (N : ℝ) + 1 := by dsimp [r]; push_cast; ring
  have hr1 : 1 < r := by rw [← NNReal.coe_lt_coe, hr_coe]; push_cast; linarith
  have hrn : (N : ℝ) < 2 * (r : ℝ) := by rw [hr_coe]; linarith
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by rw [hr_coe]; linarith
  have hpr2 : 2 ≤ (p - 1) * (r : ℝ) := by nlinarith
  have hmem_pow : MemLp (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (p - 2) * W1p.value u x)
      (r : ℝ≥0∞) volume :=
    memLp_abs_rpow_mul_self_of_memLp hp2 hr1
      (memLp_all_of_weak_sol_ge_three hN3 hp2 hp_sub hlam hsol hpr2)
  have hmem_u : MemLp (W1p.value u : ℝ^[N] → ℝ) (r : ℝ≥0∞) volume := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      memLp_all_of_weak_sol_ge_three hN3 hp2 hp_sub hlam hsol hr2
  have hf_glob : MemLp (rhsFn p lam (W1p.value u : ℝ^[N] → ℝ)) (r : ℝ≥0∞) volume :=
    hmem_pow.sub (hmem_u.const_mul lam)
  refine ⟨r, (eLpNorm (rhsFn p lam (W1p.value u : ℝ^[N] → ℝ))
    (r : ℝ≥0∞) volume).toReal, hr1, hrn, ENNReal.toReal_nonneg, fun z ↦ ?_⟩
  refine ⟨hf_glob.mono_measure Measure.restrict_le_self, ?_⟩
  exact ENNReal.toReal_mono hf_glob.eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

private lemma exists_unif_ball_memLp_rhs_le_two_aux {N : ℕ} {p lam : ℝ} (hNle2 : N ≤ 2)
    (hp2 : 2 < p) {g : ℝ^[N] → ℝ} (hg2 : MemLp g 2 volume)
    (hgp : MemLp g (ENNReal.ofReal p) volume) :
    ∃ (r : ℝ≥0) (B : ℝ), 1 < r ∧ (N : ℝ) < 2 * (r : ℝ) ∧ 0 ≤ B ∧
      ∀ z : ℝ^[N],
        MemLp (rhsFn p lam g) (r : ℝ≥0∞) (volume.restrict (ball z (2 * ((N : ℝ) + 1)))) ∧
        (eLpNorm (rhsFn p lam g) (r : ℝ≥0∞)
          (volume.restrict (ball z (2 * ((N : ℝ) + 1))))).toReal ≤ B := by
  have hNreal : (N : ℝ) ≤ 2 := by exact_mod_cast hNle2
  set R : ℝ := 2 * ((N : ℝ) + 1)
  set r_real : ℝ := p / (p - 1)
  have hr_gt1 : 1 < r_real := by
    dsimp [r_real]; rw [one_lt_div (by linarith)]; linarith
  have hr_lt2 : r_real < 2 := by
    dsimp [r_real]; rw [div_lt_iff₀ (by linarith)]; linarith
  set r : ℝ≥0 := r_real.toNNReal
  have hr_coe : (r : ℝ) = r_real := Real.coe_toNNReal r_real (by linarith)
  have hr1 : 1 < r := by rw [← NNReal.coe_lt_coe, hr_coe]; exact hr_gt1
  have hrn : (N : ℝ) < 2 * (r : ℝ) := by rw [hr_coe]; linarith
  have hpr_eq : (p - 1) * (r : ℝ) = p := by
    rw [hr_coe]; dsimp [r_real]; field_simp [(by linarith : p - 1 ≠ 0)]
  have hmem_pow : MemLp (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x) (r : ℝ≥0∞) volume := by
    refine memLp_abs_rpow_mul_self_of_memLp hp2 hr1 ?_
    rwa [hpr_eq]
  have hr_le2 : (r : ℝ≥0∞) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, hr_coe]
    exact hr_lt2.le
  set Cvol : ℝ≥0∞ :=
    volume (ball (0 : ℝ^[N]) R) ^ (1 / ((r : ℝ≥0∞)).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hCvol_ne : Cvol ≠ ⊤ := by
    have hne : volume (ball (0 : ℝ^[N]) R) ≠ ⊤ := measure_ball_lt_top.ne
    have hexp_nn : 0 ≤ 1 / ((r : ℝ≥0∞)).toReal - 1 / (2 : ℝ≥0∞).toReal := by
      simp only [ENNReal.coe_toReal, ENNReal.toReal_ofNat, hr_coe]
      rw [sub_nonneg, one_div_le_one_div zero_lt_two (by linarith)]
      exact hr_lt2.le
    exact ENNReal.rpow_ne_top_of_nonneg hexp_nn hne
  set B_enn : ℝ≥0∞ :=
    eLpNorm (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x) (r : ℝ≥0∞) volume +
    eLpNorm (fun x : ℝ^[N] ↦ lam * g x) 2 volume * Cvol
  have hB_ne : B_enn ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hmem_pow.eLpNorm_ne_top,
      ENNReal.mul_ne_top (hg2.const_mul lam).eLpNorm_ne_top hCvol_ne⟩
  refine ⟨r, B_enn.toReal, hr1, hrn, ENNReal.toReal_nonneg, fun z ↦ ?_⟩
  have hvol_eq : (volume.restrict (ball z R)) Set.univ = volume (ball (0 : ℝ^[N]) R) := by
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center volume z R]
  have hmem_lin_z :
      MemLp (fun x : ℝ^[N] ↦ lam * g x) (r : ℝ≥0∞) (volume.restrict (ball z R)) := by
    have : IsFiniteMeasure (volume.restrict (ball z R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact ((hg2.const_mul lam).mono_measure Measure.restrict_le_self).mono_exponent hr_le2
  have hmem_pow_z :
      MemLp (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x)
        (r : ℝ≥0∞) (volume.restrict (ball z R)) :=
    hmem_pow.mono_measure Measure.restrict_le_self
  refine ⟨hmem_pow_z.sub hmem_lin_z, ?_⟩
  have hle_enn :
      eLpNorm (rhsFn p lam g) (r : ℝ≥0∞) (volume.restrict (ball z R)) ≤ B_enn := by
    have h1_le_r : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
      rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, ENNReal.coe_le_coe]
      exact hr1.le
    have htri : eLpNorm (rhsFn p lam g) (r : ℝ≥0∞) (volume.restrict (ball z R)) ≤
        eLpNorm (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x)
          (r : ℝ≥0∞) (volume.restrict (ball z R)) +
        eLpNorm (fun x : ℝ^[N] ↦ lam * g x) (r : ℝ≥0∞) (volume.restrict (ball z R)) :=
      eLpNorm_sub_le h1_le_r
    have h1 :
        eLpNorm (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x)
          (r : ℝ≥0∞) (volume.restrict (ball z R)) ≤
        eLpNorm (fun x : ℝ^[N] ↦ |g x| ^ (p - 2) * g x) (r : ℝ≥0∞) volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have h2 :
        eLpNorm (fun x : ℝ^[N] ↦ lam * g x) (r : ℝ≥0∞) (volume.restrict (ball z R)) ≤
        eLpNorm (fun x : ℝ^[N] ↦ lam * g x) 2 volume * Cvol := by
      calc eLpNorm (fun x : ℝ^[N] ↦ lam * g x) (r : ℝ≥0∞) (volume.restrict (ball z R))
          ≤ eLpNorm (fun x : ℝ^[N] ↦ lam * g x) 2 (volume.restrict (ball z R)) *
              ((volume.restrict (ball z R)) Set.univ) ^
                (1 / ((r : ℝ≥0∞)).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr_le2 hmem_lin_z.aestronglyMeasurable
        _ = eLpNorm (fun x : ℝ^[N] ↦ lam * g x) 2 (volume.restrict (ball z R)) * Cvol := by
            rw [hvol_eq]
        _ ≤ eLpNorm (fun x : ℝ^[N] ↦ lam * g x) 2 volume * Cvol := by
            gcongr; exact Measure.restrict_le_self
    exact htri.trans (add_le_add h1 h2)
  exact ENNReal.toReal_mono hB_ne hle_enn

private lemma exists_unif_ball_memLp_rhs {N : ℕ} {p lam : ℝ} (hN : 1 ≤ N) (hp2 : 2 < p)
    (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hlam : 0 < lam) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x) :
    ∃ (r : ℝ≥0) (B : ℝ), 1 < r ∧ (N : ℝ) < 2 * (r : ℝ) ∧ 0 ≤ B ∧
      ∀ z : ℝ^[N],
        MemLp (rhsFn p lam (W1p.value u : ℝ^[N] → ℝ)) (r : ℝ≥0∞)
          (volume.restrict (ball z (2 * ((N : ℝ) + 1)))) ∧
        (eLpNorm (rhsFn p lam (W1p.value u : ℝ^[N] → ℝ)) (r : ℝ≥0∞)
          (volume.restrict (ball z (2 * ((N : ℝ) + 1))))).toReal ≤ B := by
  by_cases hN3 : 3 ≤ N
  · exact exists_unif_ball_memLp_rhs_ge_three hN3 hp2 (hp_sub hN3) hlam hsol
  · exact exists_unif_ball_memLp_rhs_le_two_aux (by omega) hp2
      (by simpa only [volume_restrict_top] using Lp.memLp (W1p.value u))
      (memLp_value_of_sobolev_subcritical hN hp2 hp_sub u)

private lemma iUnion_int_balls_eq_univ (N : ℕ) :
    (⋃ k : Fin N → ℤ, ball (WithLp.toLp 2 (fun i : Fin N ↦ (k i : ℝ))) ((N : ℝ) + 1)) =
      (univ : Set ℝ^[N]) := by
  ext x
  simp only [mem_iUnion, mem_ball, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊x i⌋, ?_⟩
  rw [dist_eq_norm]
  let w : ℝ^[N] := WithLp.toLp 2 (fun i : Fin N ↦ (⌊x i⌋ : ℝ))
  have hsq : ‖x - w‖ ^ 2 < ((N : ℝ) + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin N, ‖(x - w) i‖ ^ 2 ≤ 1 := by
      intro i
      rw [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      have h0 : 0 ≤ x i - (⌊x i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (x i))
      have h1 : x i - (⌊x i⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one (x i)]
      nlinarith
    have hsum : ∑ i : Fin N, ‖(x - w) i‖ ^ 2 ≤ (N : ℝ) := by
      calc ∑ i : Fin N, ‖(x - w) i‖ ^ 2
          ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (N : ℝ) := by simp
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  nlinarith [norm_nonneg (x - w)]

private lemma ae_abs_le_of_int_balls {N : ℕ} {g : ℝ^[N] → ℝ} {M : ℝ}
    (h : ∀ z : ℝ^[N], ∀ᵐ x ∂volume.restrict (ball z ((N : ℝ) + 1)), |g x| ≤ M) :
    ∀ᵐ x : ℝ^[N] ∂volume, |g x| ≤ M := by
  have huniv : ∀ᵐ x ∂volume.restrict (univ : Set ℝ^[N]), |g x| ≤ M := by
    rw [← iUnion_int_balls_eq_univ N, ae_restrict_iUnion_iff]
    intro k
    exact h (WithLp.toLp 2 (fun i : Fin N ↦ (k i : ℝ)))
  rwa [Measure.restrict_univ] at huniv

private lemma exists_ae_abs_value_le_of_weak_sol {N : ℕ} {p lam : ℝ} (hN : 1 ≤ N) (hp2 : 2 < p)
    (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hlam : 0 < lam) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N] ∂volume, |W1p.value u x| ≤ M := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨r, B, hr1, hrn, hB_nn, hball_mem⟩ := exists_unif_ball_memLp_rhs hN hp2 hp_sub hlam hsol
  have hrn' : (Fintype.card (Fin N) : ℝ) < 2 * (r : ℝ) := by
    rw [Fintype.card_fin]; exact hrn
  obtain ⟨D, hD_pos, hD⟩ := PDE.exists_ae_abs_value_le_mul_add_of_memLp
    (ι := Fin N) (mu := (volume : Measure ℝ^[N])) (lam := 1) (Lam := 1) hr1 hrn'
  let R : ℝ := 2 * ((N : ℝ) + 1)
  have hR_pos : 0 < R := by positivity
  let f : ℝ^[N] → ℝ := rhsFn p lam (W1p.value u : ℝ^[N] → ℝ)
  have hweak :=
    energyFormH1_eq_setIntegral_of_weak_sol hN hp2 hp_sub hsol (f := f) EventuallyEq.rfl
  let I_glob : ℝ := ∫ x : ℝ^[N], (W1p.value u x) ^ 2
  let M : ℝ := D * (R ^ (-(Fintype.card (Fin N) : ℝ) / 2) * √I_glob +
    R ^ (2 - (Fintype.card (Fin N) : ℝ) / (r : ℝ)) * B / 1)
  have hM_nn : 0 ≤ M := by positivity
  have hint_u2 : Integrable (fun x : ℝ^[N] ↦ (W1p.value u x) ^ 2) volume :=
    (by simpa only [volume_restrict_top] using Lp.memLp (W1p.value u) :
      MemLp (W1p.value u : ℝ^[N] → ℝ) 2 volume).integrable_sq
  have hhalf : R / 2 = (N : ℝ) + 1 := by dsimp [R]; ring
  refine ⟨M, hM_nn, ae_abs_le_of_int_balls fun z ↦ ?_⟩
  rw [← hhalf]
  have hsub_top : ball z R ⊆ (⊤Ω[N] : Set ℝ^[N]) := fun _ _ ↦ trivial
  have hloc := hD (Omega := ⊤Ω[N]) (a := fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) (f := f)
    (u := u) (x₀ := z) (R := R)
    (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
    (hball_mem z).1 hweak hR_pos hsub_top
  have hsq_le : ∫ y in ball z R, W1p.value u y ^ 2 ≤ I_glob :=
    setIntegral_le_integral hint_u2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hbound :
      D * (R ^ (-(Fintype.card (Fin N) : ℝ) / 2) *
          √(∫ y in ball z R, W1p.value u y ^ 2) +
        R ^ (2 - (Fintype.card (Fin N) : ℝ) / (r : ℝ)) *
          (eLpNorm f (r : ℝ≥0∞) (volume.restrict (ball z R))).toReal / 1) ≤ M := by
    dsimp only [M]
    have hsqrt : √(∫ y in ball z R, W1p.value u y ^ 2) ≤ √I_glob := Real.sqrt_le_sqrt hsq_le
    have hnorm := (hball_mem z).2
    gcongr
  exact hloc.mono fun x hx ↦ hx.trans hbound

end GlobalLinfty

/-! ### Classical $C^2$ regularity, decay at infinity, exponential decay, and positivity -/

section ClassicalRegularity

private lemma abs_le_of_continuous_of_ae_abs_le {N : ℕ} {g : ℝ^[N] → ℝ} {M : ℝ}
    (hg : Continuous g) (hae : ∀ᵐ x : ℝ^[N] ∂volume, |g x| ≤ M) (x : ℝ^[N]) :
    |g x| ≤ M := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : ℝ^[N] | M < |g y|} := isOpen_lt continuous_const hg.abs
  have hpos : 0 < volume {y : ℝ^[N] | M < |g y|} :=
    hopen.measure_pos volume ⟨x, hlt⟩
  have hzero : volume {y : ℝ^[N] | M < |g y|} = 0 := by
    rw [ae_iff] at hae
    exact measure_mono_null (fun y hy ↦ not_le.mpr hy) hae
  exact hpos.ne' hzero

private lemma rhsFn_memLp_two_and_r {n : ℕ} {p lam M : ℝ} (hp2 : 2 < p) (hlam : 0 < lam)
    (hM_nn : 0 ≤ M) {g : ℝ^[n + 1] → ℝ} (hg_mem2 : MemLp g 2 volume)
    (hg_M_ae : ∀ᵐ x : ℝ^[n + 1] ∂volume, |g x| ≤ M) :
    MemLp (rhsFn p lam g) 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])) ∧
    MemLp (rhsFn p lam g) ((((n + 2 : ℕ) : ℝ≥0)) : ℝ≥0∞)
      (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])) := by
  have hf_meas : AEStronglyMeasurable (rhsFn p lam g) volume :=
    ((((hg_mem2.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
      hg_mem2.aestronglyMeasurable).sub (hg_mem2.aestronglyMeasurable.const_mul lam))
  have hf_bound_ae : ∀ᵐ x : ℝ^[n + 1] ∂volume,
      |rhsFn p lam g x| ≤ (M ^ (p - 2) + lam) * |g x| := by
    filter_upwards [hg_M_ae] with x hx
    dsimp only [rhsFn]
    have hpow : |g x| ^ (p - 2) ≤ M ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
    calc |(|g x| ^ (p - 2) * g x - lam * g x)|
        ≤ |(|g x| ^ (p - 2) * g x)| + |lam * g x| := abs_sub _ _
      _ = |g x| ^ (p - 2) * |g x| + lam * |g x| := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
            abs_of_pos hlam]
      _ ≤ M ^ (p - 2) * |g x| + lam * |g x| := by gcongr
      _ = (M ^ (p - 2) + lam) * |g x| := by ring
  have hf_2 : MemLp (rhsFn p lam g) 2 volume := by
    refine (hg_mem2.const_mul (M ^ (p - 2) + lam)).mono hf_meas ?_
    filter_upwards [hf_bound_ae] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ M ^ (p - 2) + lam)]
    exact hx
  rw [volume_restrict_top]
  refine ⟨hf_2, ?_⟩
  set r : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)
  have hr_coe : (r : ℝ) = (n : ℝ) + 2 := by dsimp [r]; push_cast; ring
  have hr_pos : (0 : ℝ) < (r : ℝ) := by rw [hr_coe]; positivity
  have hf_inf :
      ∀ᵐ x : ℝ^[n + 1] ∂volume, |rhsFn p lam g x| ≤ (M ^ (p - 2) + lam) * M := by
    filter_upwards [hf_bound_ae, hg_M_ae] with x h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlt : (∫⁻ x : ℝ^[n + 1], ENNReal.ofReal (|rhsFn p lam g x| ^ (r : ℝ))) < ⊤ := by
    have hint2 : Integrable (fun x : ℝ^[n + 1] ↦ |rhsFn p lam g x| ^ (2 : ℝ)) volume :=
      hf_2.integrable_sq.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.rpow_two, sq_abs])
    have hdom : ∀ᵐ x : ℝ^[n + 1] ∂volume,
        ENNReal.ofReal (|rhsFn p lam g x| ^ (r : ℝ)) ≤
          ENNReal.ofReal
            ((((M ^ (p - 2) + lam) * M) ^ (n : ℝ)) * |rhsFn p lam g x| ^ (2 : ℝ)) := by
      filter_upwards [hf_inf] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hr_coe]
      by_cases hfx : rhsFn p lam g x = 0
      · simp [hfx, Real.zero_rpow (by positivity : (n : ℝ) + 2 ≠ 0),
          Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
      · have hpos : 0 < |rhsFn p lam g x| := abs_pos.mpr hfx
        rw [Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) hx (Nat.cast_nonneg (α := ℝ) n))
          (Real.rpow_nonneg (abs_nonneg _) _)
    calc (∫⁻ x : ℝ^[n + 1], ENNReal.ofReal (|rhsFn p lam g x| ^ (r : ℝ)))
        ≤ ∫⁻ x : ℝ^[n + 1], ENNReal.ofReal
            ((((M ^ (p - 2) + lam) * M) ^ (n : ℝ)) * |rhsFn p lam g x| ^ (2 : ℝ)) :=
          lintegral_mono_ae hdom
      _ < ⊤ := by
          have hfin :=
            (hint2.const_mul (((M ^ (p - 2) + lam) * M) ^ (n : ℝ))).hasFiniteIntegral
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ by positivity)] at hfin
          exact hfin
  simpa only [ENNReal.ofReal_coe_nnreal] using memLp_of_lintegral_abs_rpow_lt_top hr_pos hf_meas hlt

private lemma rhsFn_holderOn_nhds {n : ℕ} {p lam M : ℝ} {α Cdg : ℝ≥0} (hp2 : 2 < p)
    {g : ℝ^[n + 1] → ℝ} (hg_M_all : ∀ x : ℝ^[n + 1], |g x| ≤ M)
    (hg_holder_univ : HolderOnWith Cdg α g univ) :
    ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (α / 2) (rhsFn p lam g) T := by
  obtain ⟨Lφ, hLφ⟩ :=
    (contDiff_one_abs_rpow_mul_self_sub (lam := lam) hp2).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_Icc (-M) M) isCompact_Icc
  intro x _
  obtain ⟨Cβ, hHβ⟩ := HolderOnWith.exists_holderOnWith_of_le
    ⟨_, hg_holder_univ.mono (subset_univ (ball x 1))⟩ (half_le_self α.val_nonneg) isBounded_ball
  have hmaps : MapsTo g (ball x 1) (Icc (-M) M) := fun y _ ↦ abs_le.mp (hg_M_all y)
  have hfH := hLφ.holderOnWith.comp hHβ hmaps
  rw [one_mul, NNReal.coe_one, NNReal.rpow_one] at hfH
  exact ⟨ball x 1, ball_mem_nhds x one_pos, Lφ * Cβ, hfH⟩

private lemma tendsto_cocompact_of_c2_pde_bound {n : ℕ} {p lam M : ℝ} (hp2 : 2 < p)
    (hlam : 0 < lam) (hM_nn : 0 ≤ M) {g : ℝ^[n + 1] → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_mem2 : MemLp g 2 volume) (hg_M_all : ∀ x : ℝ^[n + 1], |g x| ≤ M)
    (hpde : ∀ x : ℝ^[n + 1], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x) :
    Tendsto g (cocompact ℝ^[n + 1]) (𝓝 0) := by
  refine tendsto_cocompact_of_memLp_of_abs_laplacian_le (p := 2) (K := M ^ (p - 1) + lam * M)
    (Eventually.of_forall fun x ↦ hg_c2.contDiffAt) hg_mem2 (by norm_num) (by norm_num)
    (Eventually.of_forall fun x ↦ ?_)
  have hΔ : Δ g x = lam * g x - |g x| ^ (p - 2) * g x := by linarith [hpde x]
  rw [hΔ]
  have h1 : |(|g x| ^ (p - 2) * g x)| ≤ M ^ (p - 1) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hgx : g x = 0
    · rw [hgx, abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
      exact Real.rpow_nonneg hM_nn _
    · have hpos : 0 < |g x| := abs_pos.mpr hgx
      have hpow : |g x| ^ (p - 2) * |g x| = |g x| ^ (p - 1) := by
        conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      rw [hpow]
      exact Real.rpow_le_rpow (abs_nonneg _) (hg_M_all x) (by linarith)
  have h2 : |lam * g x| ≤ lam * M := by
    rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hg_M_all x) hlam.le
  calc |lam * g x - |g x| ^ (p - 2) * g x|
      ≤ |lam * g x| + |(|g x| ^ (p - 2) * g x)| := abs_sub _ _
    _ ≤ lam * M + M ^ (p - 1) := add_le_add h2 h1
    _ = M ^ (p - 1) + lam * M := add_comm _ _

private lemma holder_of_weak_top {n : ℕ} {u : H¹(⊤Ω[n + 1])} {f g : ℝ^[n + 1] → ℝ}
    (hg : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u : ℝ^[n + 1] → ℝ) = g)
    (hf_memr : MemLp f ((((n + 2 : ℕ) : ℝ≥0)) : ℝ≥0∞)
      (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])))
    (hweak : ∀ v : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : H¹(⊤Ω[n + 1])) =
        ∫ x in (⊤Ω[n + 1] : Set ℝ^[n + 1]), f x * W1p.value (v : H¹(⊤Ω[n + 1])) x) :
    ∃ (α Cdg : ℝ≥0), 0 < α ∧ α ≤ 1 ∧ HolderOnWith Cdg α g univ := by
  set r : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)
  have hr1 : 1 < r := by rw [← NNReal.coe_lt_coe]; dsimp [r]; push_cast; linarith
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * (r : ℝ) := by
    rw [Fintype.card_fin]; dsimp [r]; push_cast; linarith
  obtain ⟨α₀, hα₀0, hα₀1, hdg₀⟩ := PDE.exists_holderOnWith_preciseRepresentative_of_memLp
    (ι := Fin (n + 1)) (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1)
  obtain ⟨α, hα0, hα_lt, hα_sub⟩ := PDE.exists_pos_lt_and_lt_two_sub_div
    hα₀0 (Nat.cast_nonneg _) hrn
  obtain ⟨_, -, hdg⟩ := hdg₀ hr1 hrn hα0 hα_lt hα_sub.le
  have hα1 : α ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one]
    exact hα_lt.le.trans hα₀1
  subst g
  exact ⟨α, _, hα0, hα1, hdg (Omega := ⊤Ω[n + 1]) (K := univ) (R := 1)
    (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hf_memr hweak
    one_pos (by simp)⟩

private lemma c2_of_weak_top {n : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {u : H¹(⊤Ω[n + 1])} {f g : ℝ^[n + 1] → ℝ}
    (hg : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u : ℝ^[n + 1] → ℝ) = g)
    (hf_mem2 : MemLp f 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])))
    (hweak : ∀ v : H₀¹(⊤Ω[n + 1]),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : H¹(⊤Ω[n + 1])) =
        ∫ x in (⊤Ω[n + 1] : Set ℝ^[n + 1]), f x * W1p.value (v : H¹(⊤Ω[n + 1])) x)
    (hfK : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T) :
    ContDiff ℝ 2 g ∧ ∀ x : ℝ^[n + 1], -(Δ g x) = f x := by
  obtain ⟨hcd_on, hneg_lap⟩ := PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq
    (n := n) (Omega := ⊤Ω[n + 1]) (U := ⊤Ω[n + 1]) hα0 hα1 hf_mem2 hweak le_rfl hfK
  rw [hg] at hcd_on hneg_lap
  refine ⟨contDiffOn_univ.mp (by rwa [Opens.coe_top] at hcd_on), fun x ↦ hneg_lap x (by simp)⟩

/-- Every Sobolev-subcritical weak solution $u \in H^1(\mathbb{R}^N)$ of
$-\Delta u + \lambda u = |u|^{p-2} u$ ($N \ge 1$, $\lambda > 0$, $2 < p$, and
$p < 2N/(N - 2)$ when $N \ge 3$) admits a globally $C^2$ classical representative $g$ agreeing
with $u$ and $\nabla u$ almost everywhere, solving $-\Delta g + \lambda g = |g|^{p-2} g$
pointwise, and decaying to $0$ at infinity. -/
theorem exists_c2_rep_of_weak_sol {N : ℕ} {p lam : ℝ} (hN : 1 ≤ N) (hp2 : 2 < p)
    (hp_sub : 3 ≤ N → p < 2 * (N : ℝ) / ((N : ℝ) - 2)) (hlam : 0 < lam) {u : H¹(⊤Ω[N])}
    (hsol : ∀ v : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ =
        ∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value v x) :
    ∃ g : ℝ^[N] → ℝ,
      ContDiff ℝ 2 g ∧
      (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] g ∧
      (W1p.gradient u : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g ∧
      (∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x) ∧
      Tendsto g (cocompact ℝ^[N]) (𝓝 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  obtain ⟨M, hM_nn, hM_ae⟩ := exists_ae_abs_value_le_of_weak_sol hN hp2 hp_sub hlam hsol
  obtain ⟨g, hg⟩ : ∃ g : ℝ^[n + 1] → ℝ,
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u : ℝ^[n + 1] → ℝ) = g :=
    ⟨_, rfl⟩
  have hgu : (W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume] g := by
    rw [← hg]
    simpa only [volume_restrict_top] using W1p.ae_eq_preciseRepresentative u
  have hg_M_ae : ∀ᵐ x : ℝ^[n + 1] ∂volume, |g x| ≤ M := by
    filter_upwards [hgu, hM_ae] with x hxg hxM
    rwa [← hxg]
  have hg_mem2 : MemLp g 2 volume :=
    (by simpa only [volume_restrict_top] using Lp.memLp (W1p.value u) :
      MemLp (W1p.value u : ℝ^[n + 1] → ℝ) 2 volume).ae_eq hgu
  have hf_ae : rhsFn p lam g =ᵐ[volume] fun x : ℝ^[n + 1] ↦
      |W1p.value u x| ^ (p - 2) * W1p.value u x - lam * W1p.value u x :=
    hgu.symm.mono fun x hx ↦ by dsimp only [rhsFn]; rw [hx]
  obtain ⟨hf_mem2, hf_memr⟩ := rhsFn_memLp_two_and_r hp2 hlam hM_nn hg_mem2 hg_M_ae
  have hweak := energyFormH1_eq_setIntegral_of_weak_sol hN hp2 hp_sub hsol hf_ae
  obtain ⟨α, Cdg, hα0, hα1, hg_holder_univ⟩ := holder_of_weak_top hg hf_memr hweak
  have hg_cont : Continuous g := continuousOn_univ.mp (hg_holder_univ.continuousOn hα0)
  have hg_M_all : ∀ x : ℝ^[n + 1], |g x| ≤ M :=
    abs_le_of_continuous_of_ae_abs_le hg_cont hg_M_ae
  obtain ⟨hg_c2, hneg_lap⟩ := c2_of_weak_top (half_pos hα0) ((half_lt_self hα0).trans_le hα1)
    hg hf_mem2 hweak (rhsFn_holderOn_nhds hp2 hg_M_all hg_holder_univ)
  have hpde : ∀ x : ℝ^[n + 1], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x := fun x ↦ by
    have h := hneg_lap x; dsimp only [rhsFn] at h; linarith
  have hgrad_ae : (W1p.gradient u : ℝ^[n + 1] → ℝ^[n + 1]) =ᵐ[volume] ∇ g := by
    have hweak_g : HasWeakFDerivOn volume ⊤Ω[n + 1] (W1p.value u : ℝ^[n + 1] → ℝ)
        (fun x ↦ innerSL ℝ (∇ g x)) :=
      (hasWeakFDerivOn_gradient_of_contDiffOn (hg_c2.contDiffOn.of_le (by norm_num))).congr_ae
        (by simpa only [volume_restrict_top] using hgu.symm)
    exact ae_eq_volume_of_restrict_top ((W1p.hasWeakFDerivOn u).ae_eq hweak_g) |>.mono fun x hx ↦
      (InnerProductSpace.toDual ℝ ℝ^[n + 1]).injective hx
  exact ⟨g, hg_c2, hgu, hgrad_ae, hpde,
    tendsto_cocompact_of_c2_pde_bound hp2 hlam hM_nn hg_c2 hg_mem2 hg_M_all hpde⟩

/-- Every energy-subcritical autonomous weak solution $u \in H_0^1(\mathbb{R}^N)$ of
$-\Delta u + \lambda u = |u|^{p-2} u$ ($\lambda > 0$) has a globally $C^2$ classical
representative $g$ agreeing with $u$ and $\nabla u$ almost everywhere and decaying to $0$ at
infinity. -/
theorem exists_c2_rep_of_isAutonomousLimitSol {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) {u : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam u) :
    ∃ g : ℝ^[N] → ℝ,
      ContDiff ℝ 2 g ∧
      (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g ∧
      (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g ∧
      (∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x) ∧
      Tendsto g (cocompact ℝ^[N]) (𝓝 0) := by
  obtain ⟨hN, hp2, hp_sub⟩ := isEnergySubcritical_iff.mp hp
  refine exists_c2_rep_of_weak_sol hN hp2
    (fun h3 ↦ by simpa only [sobolevCriticalExp_def] using hp_sub h3)
    hlam (u := (u : H¹(⊤Ω[N]))) fun v ↦ ?_
  let v0 : H₀¹(⊤Ω[N]) := ⟨v, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top v⟩
  have hv := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol) v0).2.2
  simpa only [Pi.zero_apply, zero_mul, integral_zero, add_zero, volume_restrict_top] using hv

/-- Exponential decay of nonnegative decaying $C^2$ solutions at any rate
$c \in (0, \sqrt{\lambda})$. -/
theorem exists_exp_decay_of_c2_pos_sol {N : ℕ} {p lam c : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hc0 : 0 < c) (hcl : c < √lam) {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_nn : ∀ x : ℝ^[N], 0 ≤ g x)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x)
    (hdecay : Tendsto g (cocompact ℝ^[N]) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ^[N], g x ≤ C * Real.exp (-(c * ‖x‖)) := by
  have hc2_lt : c ^ 2 < lam := by
    have h := mul_self_lt_mul_self hc0.le hcl
    rwa [← sq, Real.mul_self_sqrt hlam.le] at h
  have hε_pos : 0 < (lam - c ^ 2) ^ (1 / (p - 2)) := by
    exact Real.rpow_pos_of_pos (by linarith) _
  have hev : ∀ᶠ x : ℝ^[N] in cocompact ℝ^[N], g x < (lam - c ^ 2) ^ (1 / (p - 2)) :=
    hdecay.eventually (Iio_mem_nhds hε_pos)
  rw [hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ^[N])
  set R : ℝ := max 1 (R₀ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ^[N]) R).exists_bound_of_continuousOn
    hg_c2.continuous.continuousOn
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbdry : ∀ x : ℝ^[N], ‖x‖ ≤ R → g x ≤ M := fun x hx ↦ by
    have h1 := hM₀ x (mem_closedBall_zero_iff.mpr hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)] at h1
    exact h1.trans (le_max_right _ _)
  have hsub : ∀ x : ℝ^[N], R < ‖x‖ → c ^ 2 * g x ≤ Δ g x := fun x hx ↦ by
    have hxK : x ∉ K := fun hmem ↦ by
      have hle : ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
      linarith [le_max_right (1 : ℝ) (R₀ + 1)]
    have hlt : g x < (lam - c ^ 2) ^ (1 / (p - 2)) := hK_sub hxK
    have hpow : (g x) ^ (p - 2) ≤ lam - c ^ 2 := by
      have h1 := Real.rpow_le_rpow (hg_nn x) hlt.le (by linarith : 0 ≤ p - 2)
      rwa [← Real.rpow_mul (by linarith : 0 ≤ lam - c ^ 2),
        one_div_mul_cancel (by linarith : p - 2 ≠ 0), Real.rpow_one] at h1
    have hΔ : Δ g x = lam * g x - (g x) ^ (p - 2) * g x := by
      have h := hpde x
      rw [abs_of_nonneg (hg_nn x)] at h
      linarith
    rw [hΔ]
    nlinarith [hg_nn x]
  set C : ℝ := M * Real.exp (c * R)
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  rcases le_total R ‖x‖ with hx | hx
  · have h := le_mul_exp_of_sq_mul_le_laplacian hR_pos hc0.le hM_pos.le
      hg_c2.continuous.continuousOn (fun y _ ↦ hg_c2.contDiffAt) hsub
      (fun y hy ↦ hbdry y hy.le) hdecay hx
    refine h.trans (le_of_eq ?_)
    dsimp [C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  · have hexp_ge : 1 ≤ Real.exp (c * R) * Real.exp (-(c * ‖x‖)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc g x ≤ M := hbdry x hx
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (Real.exp (c * R) * Real.exp (-(c * ‖x‖))) :=
          mul_le_mul_of_nonneg_left hexp_ge hM_pos.le
      _ = C * Real.exp (-(c * ‖x‖)) := by dsimp [C]; ring

/-- **Strict positivity** of every nonnegative nontrivial $C^2$ solution of $-\Delta g + \lambda g =
|g|^{p-2} g$ ($\lambda > 0$) via the strong minimum principle. -/
theorem pos_of_nonneg_nonzero_c2_sol {N : ℕ} {p lam : ℝ} (hlam : 0 < lam)
    {g : ℝ^[N] → ℝ} (hg_c2 : ContDiff ℝ 2 g) (hg_nn : ∀ x : ℝ^[N], 0 ≤ g x)
    (hne : ∃ x₀ : ℝ^[N], g x₀ ≠ 0)
    (hpde : ∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x) :
    ∀ x : ℝ^[N], 0 < g x := by
  intro a
  by_contra hle
  have ha0 : g a = 0 := le_antisymm (not_lt.mp hle) (hg_nn a)
  have hbbdd : ∀ x ∈ (univ : Set ℝ^[N]),
      (𝓝 x).IsBoundedUnder (· ≤ ·) fun _ ↦ ‖(0 : ℝ^[N])‖ := fun _ _ ↦ by
    simpa using (isBoundedUnder_const : (𝓝 _).IsBoundedUnder (· ≤ ·) fun _ ↦ (0 : ℝ))
  have heq := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
    (U := (univ : Set ℝ^[N])) (a := a) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ lam)
    isOpen_univ (mem_univ a) isPreconnected_univ (fun x _ ↦ hg_c2.contDiffAt)
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ isBoundedUnder_const) hbbdd
    (fun x _ ↦ by
      simp only [map_zero, add_zero]
      have h := hpde x
      have hnonneg : 0 ≤ |g x| ^ (p - 2) * g x :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hg_nn x)
      linarith)
    ha0.le (fun x _ ↦ by simp only [ha0]; exact hg_nn x)
  obtain ⟨x₀, hx₀⟩ := hne
  have h0 : g x₀ = 0 := by simpa [ha0] using heq (mem_univ x₀)
  exact hx₀ h0

/-- **Sign definiteness of mass-sphere minimizers**: every minimizer $u \in S_\rho(\mathbb{R}^N)$
has a frequency $\lambda > 0$ and a globally $C^2$ classical representative $g$ which is either
strictly positive everywhere (so $u = |u|$) or strictly negative everywhere (so $-u = |u|$). -/
theorem sign_definite_c2_rep_of_minimizer {N : ℕ} {p ρ : ℝ} (hp : IsMassSubcritical N p)
    (hρ : 0 < ρ) {u : H₀¹(⊤Ω[N])} (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_min : autonomousEnergy ⊤Ω[N] p u =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ)) :
    ∃ (lam : ℝ) (g : ℝ^[N] → ℝ),
      0 < lam ∧ IsAutonomousLimitSol p lam u ∧ ContDiff ℝ 2 g ∧
      (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] g ∧
      (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g ∧
      (∀ x : ℝ^[N], -(Δ g x) + lam * g x = |g x| ^ (p - 2) * g x) ∧
      Tendsto g (cocompact ℝ^[N]) (𝓝 0) ∧
      ((∀ x : ℝ^[N], 0 < g x) ∨ (∀ x : ℝ^[N], g x < 0)) := by
  obtain ⟨lam, hlam, hsol⟩ :=
    exists_pos_freq_isAutonomousLimitSol_of_minimizer hp hρ hu_sph hu_min
  obtain ⟨habs_sph, _, habs_sol⟩ := absW1p0_minimizer_and_sol hp hρ hu_sph hu_min hsol
  obtain ⟨g, hg_c2, hgu, hgrad, hpde, hdecay⟩ :=
    exists_c2_rep_of_isAutonomousLimitSol hp.isEnergySubcritical hlam hsol
  obtain ⟨g_abs, hgabs_c2, hgabs_u, _, hpde_abs, _⟩ :=
    exists_c2_rep_of_isAutonomousLimitSol hp.isEnergySubcritical hlam habs_sol
  have habs_ae : (fun x : ℝ^[N] ↦ |g x|) =ᵐ[volume] g_abs := by
    filter_upwards [hgu, value_absW1p0_ae u, hgabs_u] with x h1 h2 h3
    rw [← h1, ← h2, h3]
  have habs_eq : ∀ x : ℝ^[N], |g x| = g_abs x := fun x ↦
    congrFun ((hg_c2.continuous.abs.ae_eq_iff_eq volume hgabs_c2.continuous).mp habs_ae) x
  have hgabs_nn : ∀ x : ℝ^[N], 0 ≤ g_abs x := fun x ↦ by
    rw [← habs_eq x]; exact abs_nonneg _
  have hgabs_ne : ∃ x₀ : ℝ^[N], g_abs x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (W1p.value (absW1p0 u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] 0 :=
      hgabs_u.trans (Eventually.of_forall hall)
    have hnorm0 : ‖W1p.value (absW1p0 u : H¹(⊤Ω[N]))‖ = 0 := by
      have hzero : W1p.value (absW1p0 u : H¹(⊤Ω[N])) = 0 := by
        refine Lp.ext ?_
        have h1 : (W1p.value (absW1p0 u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume.restrict ⊤Ω[N]] 0 :=
          by simpa only [volume_restrict_top] using h0
        exact h1.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).symm
      rw [hzero, norm_zero]
    have hnormρ := mem_massSphere_iff.mp habs_sph
    linarith
  have hgabs_pos : ∀ x : ℝ^[N], 0 < g_abs x :=
    pos_of_nonneg_nonzero_c2_sol hlam hgabs_c2 hgabs_nn hgabs_ne hpde_abs
  have hg_ne0 : ∀ x : ℝ^[N], g x ≠ 0 := fun x hx ↦ by
    have := hgabs_pos x
    rw [← habs_eq x, hx, abs_zero] at this
    exact lt_irrefl 0 this
  have hsign : (∀ x : ℝ^[N], 0 < g x) ∨ (∀ x : ℝ^[N], g x < 0) := by
    rcases lt_or_gt_of_ne (hg_ne0 0) with h0neg | h0pos
    · right
      intro x
      by_contra hxge
      have hxpos : 0 < g x := lt_of_le_of_ne (not_lt.mp hxge) (hg_ne0 x).symm
      obtain ⟨z, hz0⟩ := intermediate_value_univ (0 : ℝ^[N]) x hg_c2.continuous
        ⟨h0neg.le, hxpos.le⟩
      exact hg_ne0 z hz0
    · left
      intro x
      by_contra hxle
      have hxneg : g x < 0 := lt_of_le_of_ne (not_lt.mp hxle) (hg_ne0 x)
      obtain ⟨z, hz0⟩ := intermediate_value_univ x (0 : ℝ^[N]) hg_c2.continuous
        ⟨hxneg.le, h0pos.le⟩
      exact hg_ne0 z hz0
  exact ⟨lam, g, hlam, hsol, hg_c2, hgu, hgrad, hpde, hdecay, hsign⟩

end ClassicalRegularity

end PaperLib.Analysis.SemilinearEllipticSplitting
