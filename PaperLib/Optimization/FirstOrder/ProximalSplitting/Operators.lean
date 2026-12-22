/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Averagedness, Metric Firm Nonexpansiveness, and Fixed Points of Splitting Operators

This module develops operator-theoretic convergence primitives for proximal splitting methods in
real Hilbert spaces, proved under standard Lean axioms:

- Quadratic characterization of $\alpha$-averagedness
  (`PaperLib.Optimization.isAveraged_iff_norm_sub_sq_add_div_le`) and averagedness of
  forward–backward proximal-gradient descent (`PaperLib.Optimization.isAveraged_proxGradStep`).
- Douglas–Rachford splitting (`PaperLib.Optimization.drsStep`), firm nonexpansiveness
  (`PaperLib.Optimization.isFirmlyNonexpansive_drsStep`), shadow-point optimality, and
  Fenchel–Rockafellar fixed-point existence.
- Davis–Yin three-operator splitting (`PaperLib.Optimization.dysStep`),
  $\frac{2}{4 - t L}$-averagedness for $0 < t < 2 / L$
  (`PaperLib.Optimization.isAveraged_dysStep`), shadow-point optimality, and fixed-point existence.
- Coupled primal–dual hybrid gradient (`PaperLib.Optimization.pdhgMetricOp`,
  `PaperLib.Optimization.pdhgDualFirstStep`): symmetric positive-definiteness of the
  Chambolle–Pock metric $M_{\tau,\sigma}$ for $\tau \sigma \|A\|^2 < 1$,
  $M_{\tau,\sigma}$-firm nonexpansiveness of the $\theta = 1$ dual-first step
  (`PaperLib.Optimization.isMetricFirmlyNonexpansive_pdhgDualFirstStep`), saddle and primal
  optimality equivalences, and Fenchel–Rockafellar fixed-point existence.
- Sharpness witnesses proving that Davis–Yin splitting need not be firmly nonexpansive when
  $1 / L < t < 2 / L$ and that dual-first PDHG need not be nonexpansive in the diagonal metric
  $V = \mathrm{diag}(\tau^{-1} I, \sigma^{-1} I)$.

## Main definitions

- `PaperLib.Optimization.drsStep`: Douglas–Rachford splitting operator $T_{\mathrm{DRS}}$.
- `PaperLib.Optimization.dysStep`: Davis–Yin three-operator splitting operator $T_{\mathrm{DYS}}$.
- `PaperLib.Optimization.pdhgMetricOp`: coupled Chambolle–Pock preconditioning metric
  $M_{\tau,\sigma}$.
- `PaperLib.Optimization.pdhgDualFirstStep`: dual-first extrapolated ($\theta = 1$) PDHG operator
  $T_{\mathrm{PDHG}}$.

## Main results

- `PaperLib.Optimization.isAveraged_iff_norm_sub_sq_add_div_le`,
  `PaperLib.Optimization.isAveraged_proxGradStep`
- `PaperLib.Optimization.isFirmlyNonexpansive_drsStep`,
  `PaperLib.Optimization.isAveraged_drsStep`,
  `PaperLib.Optimization.isMinOn_proximalMap_of_isFixedPt_drsStep`,
  `PaperLib.Optimization.exists_isFixedPt_drsStep_of_mem_subdifferential_add`,
  `PaperLib.Optimization.exists_isFixedPt_drsStep_of_isMinOn`,
  `PaperLib.Optimization.exists_isFixedPt_drsStep_of_isMinOn_coe`
- `PaperLib.Optimization.dysStep_zero_grad`, `PaperLib.Optimization.isAveraged_dysStep`,
  `PaperLib.Optimization.isMinOn_proximalMap_of_isFixedPt_dysStep`,
  `PaperLib.Optimization.exists_isFixedPt_dysStep_of_mem_subdifferential_add`,
  `PaperLib.Optimization.exists_isFixedPt_dysStep_of_isMinOn`,
  `PaperLib.Optimization.exists_isFixedPt_dysStep_of_isMinOn_coe`
- `PaperLib.Optimization.isMetricOperator_pdhgMetricOp`,
  `PaperLib.Optimization.isMetricFirmlyNonexpansive_pdhgDualFirstStep`,
  `PaperLib.Optimization.isFixedPt_pdhgDualFirstStep_iff`,
  `PaperLib.Optimization.isMinOn_of_isFixedPt_pdhgDualFirstStep`,
  `PaperLib.Optimization.exists_isFixedPt_pdhgDualFirstStep_of_isMinOn`
- `PaperLib.Optimization.exists_nontrivial_dysStep_isAveraged_and_not_isFirmlyNonexpansive`,
  `PaperLib.Optimization.exists_pdhgDualFirstStep_metricFirm_and_not_diag_nonexpansive`

## References

- P.-L. Lions and B. Mercier, *Splitting Algorithms for the Sum of Two Nonlinear Operators*,
  SIAM J. Numer. Anal. **16** (1979), 964–979, doi:10.1137/0716071.
- J. Eckstein and D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal
  point algorithm for maximal monotone operators*, Math. Program. **55** (1992), 293–318,
  doi:10.1007/BF01581204.
- D. Davis and W. Yin, *A Three-Operator Splitting Scheme and its Optimization Applications*,
  Set-Valued Var. Anal. **25** (2017), 829–858, doi:10.1007/s11228-017-0421-z.
- A. Chambolle and T. Pock, *On the ergodic convergence rates of a first-order primal–dual
  algorithm*, Math. Program. **159** (2016), 253–287, doi:10.1007/s10107-015-0957-3.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
* Nicholas Di, Eric C. Chi, Samy Wu Fung, *A Monte Carlo Approach for Nonsmooth Convex
  Optimization via Proximal Splitting Algorithms*, arXiv:2509.07914 (2025) (source licensed
  under CC BY 4.0).

## Tags

proximal splitting, averaged operator, Douglas–Rachford, Davis–Yin, primal–dual hybrid gradient
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Averagedness Characterization and Forward–Backward Splitting -/

section AveragedCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Quadratic characterization of $\alpha$-averaged operators**: for `α ∈ (0, 1)`, an operator
`T : H → H` is `α`-averaged if and only if
`‖T x - T y‖ ^ 2 + ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2` for all `x, y`. -/
theorem isAveraged_iff_norm_sub_sq_add_div_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {T : H → H} :
    IsAveraged α T ↔
      ∀ x y : H, ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  refine ⟨fun hT x y ↦ hT.norm_sub_sq_add_div_le x y, fun hq ↦ ?_⟩
  refine isAveraged_iff.mpr ⟨⟨hα0, hα1⟩, fun x ↦ α⁻¹ • (T x - (1 - α) • x), ?_, fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    let N : H → H := fun z ↦ α⁻¹ • (T z - (1 - α) • z)
    have hTN : ∀ z, T z = (1 - α) • z + α • N z := fun z ↦ by
      dsimp only [N]
      rw [smul_inv_smul₀ hα0.ne', add_sub_cancel]
    have hsubT : T x - T y = (1 - α) • (x - y) + α • (N x - N y) := by
      rw [hTN x, hTN y, smul_sub, smul_sub]
      abel
    have hsubI : (x - T x) - (y - T y) = α • ((x - N x) - (y - N y)) := by
      rw [hTN x, hTN y, sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have hdiff : (x - y) - (N x - N y) = (x - N x) - (y - N y) := by abel
    have hIsq : (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 =
        α * (1 - α) * ‖(x - N x) - (y - N y)‖ ^ 2 := by
      rw [hsubI, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
      field_simp [hα0.ne']
    have hid : ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 =
        (1 - α) * ‖x - y‖ ^ 2 + α * ‖N x - N y‖ ^ 2 := by
      rw [hsubT, norm_one_sub_smul_add_smul_sq, hdiff, hIsq]
      ring
    have hqxy := hq x y
    rw [hid] at hqxy
    have hNsq : α * ‖N x - N y‖ ^ 2 ≤ α * ‖x - y‖ ^ 2 := by linarith
    have hNsq' : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := le_of_mul_le_mul_left hNsq hα0
    exact (abs_le_of_sq_le_sq' hNsq' (norm_nonneg _)).2
  · rw [smul_inv_smul₀ hα0.ne', add_sub_cancel]

/-- **Averagedness of forward–backward proximal-gradient descent**: if `f` is convex with
`L`-Lipschitz gradient `gradf` (`L > 0`), `g` is proper, convex, and lower semicontinuous, and
`0 < t < 2 / L`, then `TauCeti.proxGradStep gradf g ⟨t, ht.le⟩` is `2 / (4 - t * L)`-averaged. -/
theorem isAveraged_proxGradStep [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < 2 / L)
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) :
    IsAveraged (2 / (4 - t * L)) (TauCeti.proxGradStep gradf g ⟨t, ht.le⟩) := by
  have htL_mul : t * L < 2 := (lt_div_iff₀ hL).mp htL
  have hdenom : 0 < 4 - t * L := by linarith
  have hα0 : 0 < 2 / (4 - t * L) := div_pos zero_lt_two hdenom
  have hα1 : 2 / (4 - t * L) < 1 := (div_lt_one hdenom).mpr (by linarith)
  have hcoef : (1 - 2 / (4 - t * L)) / (2 / (4 - t * L)) = 1 - t * L / 2 := by
    field_simp [hdenom.ne']
    ring
  rw [isAveraged_iff_norm_sub_sq_add_div_le hα0 hα1, hcoef]
  have hcoco : IsCocoercive (1 / L) gradf :=
    (baillon_haddad_isCocoercive_iff hL hf_smooth.hasFDerivAt).mp
      ⟨hf_conv, hf_smooth.lipschitz⟩
  let γ : ℝ≥0 := ⟨t, ht.le⟩
  have hγ : 0 < γ := ht
  intro x y
  set p := TauCeti.proxGradStep gradf g γ x
  set q := TauCeti.proxGradStep gradf g γ y
  set u := x - t • gradf x
  set v := y - t • gradf y
  have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hg_prop hg_conv hg_lsc hγ u v
  change ‖p - q‖ ^ 2 + ‖(u - p) - (v - q)‖ ^ 2 ≤ ‖u - v‖ ^ 2 at hfirm
  set d := (x - p) - (y - q)
  set w := gradf x - gradf y
  have huv_eq : u - v = (x - y) - t • w := by
    dsimp only [u, v, w]
    rw [smul_sub]
    abel
  have hup_eq : (u - p) - (v - q) = d - t • w := by
    dsimp only [u, v, d, w]
    rw [smul_sub]
    abel
  have huv_sq : ‖u - v‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * t * ⟪w, x - y⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
    rw [huv_eq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y) w, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow]
    ring
  have hup_sq : ‖(u - p) - (v - q)‖ ^ 2 = ‖d‖ ^ 2 - 2 * t * ⟪d, w⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
    rw [hup_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
      mul_pow]
    ring
  have hbh : (1 / L) * ‖w‖ ^ 2 ≤ ⟪w, x - y⟫_ℝ := hcoco x y
  have hsq_nonneg : 0 ≤ (2 * t / L) * ‖(L / 2) • d - w‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hcomp : (2 * t / L) * ‖(L / 2) • d - w‖ ^ 2 =
      (t * L / 2) * ‖d‖ ^ 2 - 2 * t * ⟪d, w⟫_ℝ + (2 * t / L) * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_smul_left]
    field_simp [hL.ne']
  have hlin_bh : (2 * t / L) * ‖w‖ ^ 2 ≤ 2 * t * ⟪w, x - y⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * t)
    linarith [show 2 * t * ((1 / L) * ‖w‖ ^ 2) = (2 * t / L) * ‖w‖ ^ 2 by ring]
  rw [huv_sq, hup_sq] at hfirm
  linarith

end AveragedCharacterization

/-! ### Douglas–Rachford and Davis–Yin Splitting Operators -/

section DRSAndDYSSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Douglas–Rachford splitting (DRS) operator** for `f, g : H → EReal` with step size `t`:
`T_DRS z = z + prox_{t g}(2 • prox_{t f} z - z) - prox_{t f} z`. -/
@[expose] noncomputable def drsStep (f g : H → EReal) (t : ℝ≥0) (z : H) : H :=
  let p := TauCeti.proximalMap f t z
  z + TauCeti.proximalMap g t ((2 : ℝ) • p - z) - p

/-- Definitional formula for `PaperLib.Optimization.drsStep`. -/
theorem drsStep_def (f g : H → EReal) (t : ℝ≥0) (z : H) :
    drsStep f g t z =
      z + TauCeti.proximalMap g t ((2 : ℝ) • TauCeti.proximalMap f t z - z) -
        TauCeti.proximalMap f t z :=
  rfl

/-- Reflected-composition identity: `2 • drsStep f g t z - z` equals
`R_g (R_f z)` where `R_φ = 2 • prox_{t φ} - id`. -/
@[simp, grind =]
theorem two_smul_drsStep_sub (f g : H → EReal) (t : ℝ≥0) (z : H) :
    (2 : ℝ) • drsStep f g t z - z =
      (2 : ℝ) • TauCeti.proximalMap g t ((2 : ℝ) • TauCeti.proximalMap f t z - z) -
        ((2 : ℝ) • TauCeti.proximalMap f t z - z) := by
  rw [drsStep_def, smul_sub, smul_add, two_smul, two_smul]
  abel

/-- **Davis–Yin splitting (DYS) operator** for `f, g : H → EReal` and gradient field
`gradh : H → H` with step size `t`:
`T_DYS z = z - prox_{t f} z + prox_{t g}(2 • prox_{t f} z - z - t • gradh (prox_{t f} z))`. -/
@[expose] noncomputable def dysStep (f g : H → EReal) (gradh : H → H) (t : ℝ≥0) (z : H) : H :=
  let p := TauCeti.proximalMap f t z
  z - p + TauCeti.proximalMap g t ((2 : ℝ) • p - z - (t : ℝ) • gradh p)

/-- Definitional formula for `PaperLib.Optimization.dysStep`. -/
theorem dysStep_def (f g : H → EReal) (gradh : H → H) (t : ℝ≥0) (z : H) :
    dysStep f g gradh t z =
      z - TauCeti.proximalMap f t z +
        TauCeti.proximalMap g t
          ((2 : ℝ) • TauCeti.proximalMap f t z - z - (t : ℝ) • gradh (TauCeti.proximalMap f t z)) :=
  rfl

/-- With zero gradient field `gradh = 0`, `dysStep f g 0 t` reduces to `drsStep f g t`. -/
@[simp, grind =]
theorem dysStep_zero_grad (f g : H → EReal) (t : ℝ≥0) (z : H) :
    dysStep f g 0 t z = drsStep f g t z := by
  simp only [dysStep_def, drsStep_def, Pi.zero_apply, smul_zero, sub_zero]
  abel

variable [CompleteSpace H]

/-- **Firm nonexpansiveness of Douglas–Rachford splitting**: for proper, convex, lower
semicontinuous `f, g : H → EReal` and `0 < t`, `drsStep f g t` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_drsStep {f g : H → EReal} {t : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t) :
    IsFirmlyNonexpansive (drsStep f g t) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  let Rf : H → H := fun z ↦ (2 : ℝ) • TauCeti.proximalMap f t z - z
  let Rg : H → H := fun z ↦ (2 : ℝ) • TauCeti.proximalMap g t z - z
  have hRf : LipschitzWith 1 Rf := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp <| by
    rw [isFirmlyNonexpansive_iff]
    exact TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hf_prop hf_conv hf_lsc ht
  have hRg : LipschitzWith 1 Rg := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp <| by
    rw [isFirmlyNonexpansive_iff]
    exact TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hg_prop hg_conv hg_lsc ht
  have heq : (fun z ↦ (2 : ℝ) • drsStep f g t z - z) = fun z ↦ Rg (Rf z) := by
    funext z
    exact two_smul_drsStep_sub f g t z
  rw [heq]
  have hcomp : LipschitzWith 1 (fun z ↦ Rg (Rf z)) := by
    simpa only [Function.comp_def, mul_one] using hRg.comp hRf
  exact hcomp

/-- Every Douglas–Rachford splitting operator is `(1 / 2)`-averaged. -/
theorem isAveraged_drsStep {f g : H → EReal} {t : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t) :
    IsAveraged (1 / 2 : ℝ) (drsStep f g t) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp
    (isFirmlyNonexpansive_drsStep hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc ht)

/-- **Averagedness of Davis–Yin splitting**: for proper, convex, lower semicontinuous `f, g`,
convex `h : H → ℝ` with `L`-Lipschitz gradient `gradh` (`L > 0`), and `0 < t < 2 / L`,
`dysStep f g gradh t` is `2 / (4 - t * L)`-averaged. -/
theorem isAveraged_dysStep {f g : H → EReal} {h : H → ℝ} {gradh : H → H} {L : ℝ} {t : ℝ≥0}
    (hL : 0 < L) (ht : 0 < t) (htL : (t : ℝ) < 2 / L)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_conv : ConvexOn ℝ univ h) (hh_smooth : TauCeti.HasLipschitzGrad L h gradh) :
    IsAveraged (2 / (4 - (t : ℝ) * L)) (dysStep f g gradh t) := by
  have htL_mul : (t : ℝ) * L < 2 := (lt_div_iff₀ hL).mp htL
  have hdenom : 0 < 4 - (t : ℝ) * L := by linarith
  have hα0 : 0 < 2 / (4 - (t : ℝ) * L) := div_pos zero_lt_two hdenom
  have hα1 : 2 / (4 - (t : ℝ) * L) < 1 := (div_lt_one hdenom).mpr (by linarith)
  have hcoef : (1 - 2 / (4 - (t : ℝ) * L)) / (2 / (4 - (t : ℝ) * L)) = 1 - (t : ℝ) * L / 2 := by
    field_simp [hdenom.ne']
    ring
  rw [isAveraged_iff_norm_sub_sq_add_div_le hα0 hα1, hcoef]
  have hcoco : IsCocoercive (1 / L) gradh :=
    (baillon_haddad_isCocoercive_iff hL hh_smooth.hasFDerivAt).mp
      ⟨hh_conv, hh_smooth.lipschitz⟩
  intro z z'
  set p := TauCeti.proximalMap f t z
  set p' := TauCeti.proximalMap f t z'
  set u := (2 : ℝ) • p - z - (t : ℝ) • gradh p
  set u' := (2 : ℝ) • p' - z' - (t : ℝ) • gradh p'
  set q := TauCeti.proximalMap g t u
  set q' := TauCeti.proximalMap g t u'
  have hp_in : ‖p - p'‖ ^ 2 ≤ ⟪p - p', z - z'⟫_ℝ :=
    TauCeti.norm_proximalMap_sub_sq_le_inner hf_prop hf_conv hf_lsc ht z z'
  have hq_in : ‖q - q'‖ ^ 2 ≤ ⟪q - q', u - u'⟫_ℝ :=
    TauCeti.norm_proximalMap_sub_sq_le_inner hg_prop hg_conv hg_lsc ht u u'
  have hmono_f : 0 ≤ ⟪(z - z') - (p - p'), p - p'⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (p - p') (z - z')]
    linarith
  have hmono_g : 0 ≤ ⟪(u - u') - (q - q'), q - q'⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (q - q') (u - u')]
    linarith
  set Δz := z - z'
  set Δp := p - p'
  set Δq := q - q'
  set w := gradh p - gradh p'
  have hu_eq : u - u' = (2 : ℝ) • Δp - Δz - (t : ℝ) • w := by
    dsimp only [u, u', Δp, Δz, w]
    rw [smul_sub, smul_sub]
    abel
  have hT_eq : dysStep f g gradh t z - dysStep f g gradh t z' = Δz - (Δp - Δq) := by
    dsimp only [dysStep, p, q, u, p', q', u', Δz, Δp, Δq]
    abel
  have hres_eq : (z - dysStep f g gradh t z) - (z' - dysStep f g gradh t z') = Δp - Δq := by
    have hsub := hT_eq
    calc (z - dysStep f g gradh t z) - (z' - dysStep f g gradh t z')
        = (z - z') - (dysStep f g gradh t z - dysStep f g gradh t z') := by abel
      _ = Δp - Δq := by rw [hsub]; change Δz - (Δz - (Δp - Δq)) = Δp - Δq; abel
  have hT_sq : ‖dysStep f g gradh t z - dysStep f g gradh t z'‖ ^ 2 =
      ‖Δz‖ ^ 2 - 2 * ⟪Δz, Δp - Δq⟫_ℝ + ‖Δp - Δq‖ ^ 2 := by
    rw [hT_eq, norm_sub_sq_real]
  have hsum_mono : 0 ≤ ⟪Δz, Δp - Δq⟫_ℝ - ‖Δp - Δq‖ ^ 2 - (t : ℝ) * ⟪w, Δq⟫_ℝ := by
    have h1 : ⟪Δz - Δp, Δp⟫_ℝ = ⟪Δz, Δp⟫_ℝ - ‖Δp‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have h2 : ⟪(u - u') - Δq, Δq⟫_ℝ =
        2 * ⟪Δp, Δq⟫_ℝ - ⟪Δz, Δq⟫_ℝ - (t : ℝ) * ⟪w, Δq⟫_ℝ - ‖Δq‖ ^ 2 := by
      rw [hu_eq, inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h3 : ‖Δp - Δq‖ ^ 2 = ‖Δp‖ ^ 2 - 2 * ⟪Δp, Δq⟫_ℝ + ‖Δq‖ ^ 2 := norm_sub_sq_real Δp Δq
    have h4 : ⟪Δz, Δp - Δq⟫_ℝ = ⟪Δz, Δp⟫_ℝ - ⟪Δz, Δq⟫_ℝ := inner_sub_right _ _ _
    linarith [hmono_f, hmono_g]
  have hbh : (1 / L) * ‖w‖ ^ 2 ≤ ⟪w, Δp⟫_ℝ := hcoco p p'
  have hw_split : ⟪w, Δq⟫_ℝ = ⟪w, Δp⟫_ℝ - ⟪w, Δp - Δq⟫_ℝ := by
    calc ⟪w, Δq⟫_ℝ = ⟪w, Δp - (Δp - Δq)⟫_ℝ := by abel_nf
      _ = ⟪w, Δp⟫_ℝ - ⟪w, Δp - Δq⟫_ℝ := inner_sub_right _ _ _
  have hcomp : (2 * (t : ℝ) / L) * ‖(L / 2) • (Δp - Δq) - w‖ ^ 2 =
      ((t : ℝ) * L / 2) * ‖Δp - Δq‖ ^ 2 - 2 * (t : ℝ) * ⟪w, Δp - Δq⟫_ℝ +
        (2 * (t : ℝ) / L) * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_smul_left, real_inner_comm (Δp - Δq) w]
    field_simp [hL.ne']
  have hcomp_nn : 0 ≤ (2 * (t : ℝ) / L) * ‖(L / 2) • (Δp - Δq) - w‖ ^ 2 := by positivity
  have hbh_mul : (2 * (t : ℝ) / L) * ‖w‖ ^ 2 ≤ 2 * (t : ℝ) * ⟪w, Δp⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * (t : ℝ))
    linarith [show 2 * (t : ℝ) * ((1 / L) * ‖w‖ ^ 2) = (2 * (t : ℝ) / L) * ‖w‖ ^ 2 by ring]
  rw [hT_sq, hres_eq]
  rw [hw_split] at hsum_mono
  linarith

/-- **Shadow-point optimality for DYS**: if `z` is a fixed point of `dysStep f g gradh t`,
where `h : H → ℝ` is convex with Fréchet derivative `innerSL ℝ (gradh x)`, then
`p = TauCeti.proximalMap f t z` globally minimizes `(f · : EReal) + g · + h ·` on `H`. -/
theorem isMinOn_proximalMap_of_isFixedPt_dysStep {f g : H → EReal} {h : H → ℝ} {gradh : H → H}
    {t : ℝ≥0} (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t)
    (hh_conv : ConvexOn ℝ univ h) (hh_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradh x)) x)
    {z : H} (hz : Function.IsFixedPt (dysStep f g gradh t) z) :
    IsMinOn (fun w ↦ f w + g w + (h w : EReal)) univ (TauCeti.proximalMap f t z) := by
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  set p := TauCeti.proximalMap f t z
  set q := TauCeti.proximalMap g t ((2 : ℝ) • p - z - (t : ℝ) • gradh p)
  have hqp : q = p := by
    have hfix : z - p + q = z := hz
    calc q = (z - p + q) - z + p := by abel
      _ = z - z + p := by rw [hfix]
      _ = p := by abel
  have hp_sub : (t : ℝ)⁻¹ • (z - p) ∈ TauCeti.subdifferential (innerₗ H) f p :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hf_prop hf_conv hf_lsc ht z
  have hq_sub : (t : ℝ)⁻¹ • (((2 : ℝ) • p - z - (t : ℝ) • gradh p) - q) ∈
      TauCeti.subdifferential (innerₗ H) g q :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hg_prop hg_conv hg_lsc ht _
  have hrew : (t : ℝ)⁻¹ • (((2 : ℝ) • p - z - (t : ℝ) • gradh p) - p) =
      -((t : ℝ)⁻¹ • (z - p)) - gradh p := by
    rw [show (2 : ℝ) • p - z - (t : ℝ) • gradh p - p = -(z - p) - (t : ℝ) • gradh p by module,
      smul_sub, smul_neg, inv_smul_smul₀ ht_pos.ne']
  rw [hqp, hrew] at hq_sub
  have hp_bot : f p ≠ ⊥ := hf_prop.ne_bot p
  have hp_top : f p ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hp_sub
  have hgp_bot : g p ≠ ⊥ := hg_prop.ne_bot p
  have hgp_top : g p ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hq_sub
  refine isMinOn_univ_iff.mpr fun w ↦ ?_
  rcases eq_or_ne (f w) ⊤ with hfw | hfw
  · rw [hfw, EReal.top_add_of_ne_bot (hg_prop.ne_bot w), EReal.top_add_coe]
    exact le_top
  rcases eq_or_ne (g w) ⊤ with hgw | hgw
  · rw [hgw, EReal.add_top_of_ne_bot (hf_prop.ne_bot w), EReal.top_add_coe]
    exact le_top
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp_sub hfw
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hq_sub hgw
  have h3 := hh_conv.add_inner_le_of_hasFDerivAt (hh_deriv p) w
  simp only [innerₗ_apply_apply, inner_sub_right, inner_neg_right] at h1 h2
  rw [real_inner_comm (gradh p) (w - p)] at h2
  rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hgp_top hgp_bot,
    ← EReal.coe_toReal hfw (hf_prop.ne_bot w), ← EReal.coe_toReal hgw (hg_prop.ne_bot w),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Shadow-point optimality for DRS**: for any `z ∈ Fix(drsStep f g t)`,
`p = TauCeti.proximalMap f t z` globally minimizes `f + g` on `H`. -/
theorem isMinOn_proximalMap_of_isFixedPt_drsStep {f g : H → EReal} {t : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t)
    {z : H} (hz : Function.IsFixedPt (drsStep f g t) z) :
    IsMinOn (fun w ↦ f w + g w) univ (TauCeti.proximalMap f t z) := by
  have h0_conv : ConvexOn ℝ univ (0 : H → ℝ) := convexOn_const 0 convex_univ
  have h0_deriv : ∀ x : H, HasFDerivAt (0 : H → ℝ) (innerSL ℝ (0 : H)) x := fun x ↦ by
    rw [show innerSL ℝ (0 : H) = 0 from by ext v; simp]
    exact hasFDerivAt_const (0 : ℝ) x
  have hz' : Function.IsFixedPt (dysStep f g 0 t) z := by
    change dysStep f g 0 t z = z
    rw [dysStep_zero_grad]
    exact hz
  have hmin := isMinOn_proximalMap_of_isFixedPt_dysStep hf_prop hf_conv hf_lsc
    hg_prop hg_conv hg_lsc ht h0_conv h0_deriv hz'
  simpa using hmin

/-- **Fixed-point construction for DYS from subdifferential splitting**: if
`-gradh xStar ∈ ∂f(xStar) + ∂g(xStar)`, then there exists `zStar ∈ Fix(dysStep f g gradh t)`
with `TauCeti.proximalMap f t zStar = xStar`. -/
theorem exists_isFixedPt_dysStep_of_mem_subdifferential_add {f g : H → EReal} {gradh : H → H}
    {t : ℝ≥0} (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t) {xStar : H}
    (hsplit : -gradh xStar ∈ TauCeti.subdifferential (innerₗ H) f xStar +
      TauCeti.subdifferential (innerₗ H) g xStar) :
    ∃ zStar : H, Function.IsFixedPt (dysStep f g gradh t) zStar ∧
      TauCeti.proximalMap f t zStar = xStar := by
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp hsplit
  let zStar : H := xStar + (t : ℝ) • u
  have hp : TauCeti.proximalMap f t zStar = xStar := by
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc ht,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv ht]
    simpa [zStar, inv_smul_smul₀ ht_pos.ne'] using hu
  have hv_eq : (2 : ℝ) • xStar - zStar - (t : ℝ) • gradh xStar = xStar + (t : ℝ) • v := by
    have hgrad : gradh xStar = -(u + v) := neg_eq_iff_eq_neg.mp huv.symm
    dsimp only [zStar]
    rw [hgrad]
    module
  have hq : TauCeti.proximalMap g t ((2 : ℝ) • xStar - zStar - (t : ℝ) • gradh xStar) = xStar := by
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc ht,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv ht, hv_eq]
    simpa [inv_smul_smul₀ ht_pos.ne'] using hv
  refine ⟨zStar, ?_, hp⟩
  change dysStep f g gradh t zStar = zStar
  rw [dysStep_def, hp, hq]
  abel

/-- **Fixed-point existence for DYS from minimizers under Fenchel–Rockafellar qualification**. -/
theorem exists_isFixedPt_dysStep_of_isMinOn {f g : H → EReal} {h : H → ℝ} {gradh : H → H}
    {t : ℝ≥0} (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t)
    (hh_conv : ConvexOn ℝ univ h) (hh_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradh x)) x)
    (hqual : ∃ x₀ : H, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M)
    {xStar : H} (hmin : IsMinOn (fun w ↦ f w + g w + (h w : EReal)) univ xStar) :
    ∃ zStar : H, Function.IsFixedPt (dysStep f g gradh t) zStar ∧
      TauCeti.proximalMap f t zStar = xStar := by
  have hfg_prop : TauCeti.IsProper (f + g) := by
    refine TauCeti.isProper_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · rw [Pi.add_apply, EReal.add_ne_bot_iff]
      exact ⟨hf_prop.ne_bot x, hg_prop.ne_bot x⟩
    · obtain ⟨x₀, hx₀f, hx₀g, -⟩ := hqual
      exact ⟨x₀, EReal.add_ne_top hx₀f hx₀g⟩
  have hfg_conv : Convex ℝ {p : H × ℝ | (f + g) p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply] at hp hq ⊢
    have hft : ∀ {r : H × ℝ}, f r.1 + g r.1 ≤ (r.2 : EReal) → f r.1 ≠ ⊤ ∧ g r.1 ≠ ⊤ :=
      fun {r} hr ↦ ⟨fun htop ↦ by
        rw [htop, EReal.top_add_of_ne_bot (hg_prop.ne_bot r.1)] at hr
        exact (not_le_of_gt (EReal.coe_lt_top r.2)) hr,
      fun htop ↦ by
        rw [htop, EReal.add_top_of_ne_bot (hf_prop.ne_bot r.1)] at hr
        exact (not_le_of_gt (EReal.coe_lt_top r.2)) hr⟩
    obtain ⟨hfp, hgp⟩ := hft hp
    obtain ⟨hfq, hgq⟩ := hft hq
    have hf_le := TauCeti.le_coe_of_convex_epigraph hf_conv hfp hfq ha hb hab
    have hg_le := TauCeti.le_coe_of_convex_epigraph hg_conv hgp hgq ha hb hab
    have hp_real : (f p.1).toReal + (g p.1).toReal ≤ p.2 := by
      rw [← EReal.coe_toReal hfp (hf_prop.ne_bot p.1),
        ← EReal.coe_toReal hgp (hg_prop.ne_bot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      exact hp
    have hq_real : (f q.1).toReal + (g q.1).toReal ≤ q.2 := by
      rw [← EReal.coe_toReal hfq (hf_prop.ne_bot q.1),
        ← EReal.coe_toReal hgq (hg_prop.ne_bot q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
      exact hq
    refine (add_le_add hf_le hg_le).trans ?_
    rw [← EReal.coe_add, show ((a • p + b • q).2 : ℝ) = a * p.2 + b * q.2 from rfl,
      EReal.coe_le_coe_iff]
    nlinarith
  have hneg : -gradh xStar ∈ TauCeti.subdifferential (innerₗ H) (f + g) xStar := by
    rw [TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      hfg_prop hfg_conv hh_conv hh_deriv xStar]
    intro z
    simpa [TauCeti.erealCompositeObj_def, Pi.add_apply, add_comm, add_left_comm, add_assoc] using
      isMinOn_univ_iff.mp hmin z
  rw [TauCeti.subdifferential_innerₗ_add_eq hf_conv hg_conv hf_prop.ne_bot hg_prop.ne_bot hqual]
    at hneg
  exact exists_isFixedPt_dysStep_of_mem_subdifferential_add
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc ht hneg

/-- **Fixed-point existence for DYS when `g` is continuous real-valued** (no explicit qualification
needed). -/
theorem exists_isFixedPt_dysStep_of_isMinOn_coe {f : H → EReal} {g h : H → ℝ} {gradh : H → H}
    {t : ℝ≥0} (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (ht : 0 < t)
    (hh_conv : ConvexOn ℝ univ h) (hh_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradh x)) x)
    {xStar : H} (hmin : IsMinOn (fun w ↦ f w + (g w : EReal) + (h w : EReal)) univ xStar) :
    ∃ zStar : H, Function.IsFixedPt (dysStep f (fun w ↦ (g w : EReal)) gradh t) zStar ∧
      TauCeti.proximalMap f t zStar = xStar := by
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  have hg_prop : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  have hg_epi : Convex ℝ {p : H × ℝ | ((g p.1 : ℝ) : EReal) ≤ p.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := univ) (u := g)).mp hg_conv
  have hg_lsc : LowerSemicontinuous (fun w ↦ (g w : EReal)) :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hqual : ∃ x₀ : H, f x₀ ≠ ⊤ ∧ (g x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (g w : EReal) ≤ M :=
    ⟨x₀, hx₀, EReal.coe_ne_top _, g x₀ + 1,
      ((hg_cont.tendsto x₀).eventually (isOpen_Iio.mem_nhds (lt_add_one (g x₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.mpr hw.le⟩
  exact exists_isFixedPt_dysStep_of_isMinOn hf_prop hf_conv hf_lsc
    hg_prop hg_epi hg_lsc ht hh_conv hh_deriv hqual hmin

/-- **Fixed-point construction for DRS from subdifferential splitting**. -/
theorem exists_isFixedPt_drsStep_of_mem_subdifferential_add {f g : H → EReal} {t : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t) {xStar : H}
    (hsplit : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f xStar +
      TauCeti.subdifferential (innerₗ H) g xStar) :
    ∃ zStar : H, Function.IsFixedPt (drsStep f g t) zStar ∧
      TauCeti.proximalMap f t zStar = xStar := by
  have hsplit' : -(0 : H → H) xStar ∈ TauCeti.subdifferential (innerₗ H) f xStar +
      TauCeti.subdifferential (innerₗ H) g xStar := by simpa using hsplit
  obtain ⟨zStar, hz, hp⟩ := exists_isFixedPt_dysStep_of_mem_subdifferential_add
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc ht hsplit'
  refine ⟨zStar, ?_, hp⟩
  change drsStep f g t zStar = zStar
  rw [← dysStep_zero_grad]
  exact hz

/-- **Fixed-point existence for DRS from minimizers under Fenchel–Rockafellar qualification**. -/
theorem exists_isFixedPt_drsStep_of_isMinOn {f g : H → EReal} {t : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (ht : 0 < t)
    (hqual : ∃ x₀ : H, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M)
    {xStar : H} (hmin : IsMinOn (fun w ↦ f w + g w) univ xStar) :
    ∃ zStar : H, Function.IsFixedPt (drsStep f g t) zStar ∧
      TauCeti.proximalMap f t zStar = xStar := by
  have h0_conv : ConvexOn ℝ univ (0 : H → ℝ) := convexOn_const 0 convex_univ
  have h0_deriv : ∀ x : H, HasFDerivAt (0 : H → ℝ) (innerSL ℝ (0 : H)) x := fun x ↦ by
    rw [show innerSL ℝ (0 : H) = 0 from by ext v; simp]
    exact hasFDerivAt_const (0 : ℝ) x
  have hmin' : IsMinOn (fun w ↦ f w + g w + ((0 : H → ℝ) w : EReal)) univ xStar := by
    simpa using hmin
  obtain ⟨zStar, hz, hp⟩ := exists_isFixedPt_dysStep_of_isMinOn
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc ht h0_conv h0_deriv hqual hmin'
  refine ⟨zStar, ?_, hp⟩
  change drsStep f g t zStar = zStar
  rw [← dysStep_zero_grad]
  exact hz

/-- **Fixed-point existence for DRS when `g` is continuous real-valued** (no explicit qualification
needed). -/
theorem exists_isFixedPt_drsStep_of_isMinOn_coe {f : H → EReal} {g : H → ℝ} {t : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (ht : 0 < t)
    {xStar : H} (hmin : IsMinOn (fun w ↦ f w + (g w : EReal)) univ xStar) :
    ∃ zStar : H, Function.IsFixedPt (drsStep f (fun w ↦ (g w : EReal)) t) zStar ∧
      TauCeti.proximalMap f t zStar = xStar := by
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  have hg_prop : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  have hg_epi : Convex ℝ {p : H × ℝ | ((g p.1 : ℝ) : EReal) ≤ p.2} := by
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := univ) (u := g)).mp hg_conv
  have hg_lsc : LowerSemicontinuous (fun w ↦ (g w : EReal)) :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hqual : ∃ x₀ : H, f x₀ ≠ ⊤ ∧ (g x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (g w : EReal) ≤ M :=
    ⟨x₀, hx₀, EReal.coe_ne_top _, g x₀ + 1,
      ((hg_cont.tendsto x₀).eventually (isOpen_Iio.mem_nhds (lt_add_one (g x₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.mpr hw.le⟩
  exact exists_isFixedPt_drsStep_of_isMinOn hf_prop hf_conv hf_lsc hg_prop hg_epi hg_lsc ht hqual
    hmin

end DRSAndDYSSplitting

/-! ### Coupled-Metric Dual-First PDHG Operator -/

section PDHGSplitting

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The **coupled Chambolle–Pock metric operator** on `WithLp 2 (H₁ × H₂)`:
`M (x, y) = (τ⁻¹ • x + A† y, A x + σ⁻¹ • y)`. -/
@[expose] noncomputable def pdhgMetricOp (A : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  let M₀ : (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
    ((τ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H₁).prodMap ((σ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H₂) +
      ContinuousLinearMap.coprod
        (ContinuousLinearMap.inr ℝ H₁ H₂ ∘L A)
        (ContinuousLinearMap.inl ℝ H₁ H₂ ∘L ContinuousLinearMap.adjoint A)
  e.symm.toContinuousLinearMap ∘L M₀ ∘L e.toContinuousLinearMap

/-- Definitional formula for `PaperLib.Optimization.pdhgMetricOp`. -/
theorem pdhgMetricOp_def (A : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) :
    pdhgMetricOp A τ σ =
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
      let M₀ : (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
        ((τ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H₁).prodMap
            ((σ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H₂) +
          ContinuousLinearMap.coprod
            (ContinuousLinearMap.inr ℝ H₁ H₂ ∘L A)
            (ContinuousLinearMap.inl ℝ H₁ H₂ ∘L ContinuousLinearMap.adjoint A)
      e.symm.toContinuousLinearMap ∘L M₀ ∘L e.toContinuousLinearMap :=
  rfl

/-- Coordinatewise application formula for `PaperLib.Optimization.pdhgMetricOp`. -/
@[simp, grind =]
theorem pdhgMetricOp_apply (A : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    pdhgMetricOp A τ σ z =
      WithLp.toLp 2
        ((τ : ℝ)⁻¹ • z.ofLp.1 + ContinuousLinearMap.adjoint A z.ofLp.2,
          A z.ofLp.1 + (σ : ℝ)⁻¹ • z.ofLp.2) := by
  rw [pdhgMetricOp_def]
  exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp [add_comm]))

/-- **Spectral positive definiteness of the coupled PDHG metric**: whenever `0 < τ`, `0 < σ`, and
`(τ : ℝ) * σ * ‖A‖ ^ 2 < 1`, `pdhgMetricOp A τ σ` is a symmetric positive-definite metric operator
with bounds `(1 - √(τ * σ) * ‖A‖) * min τ⁻¹ σ⁻¹` and
`(1 + √(τ * σ) * ‖A‖) * max τ⁻¹ σ⁻¹`. -/
theorem isMetricOperator_pdhgMetricOp {A : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖A‖ ^ 2 < 1) :
    MonotoneOperator.IsMetricOperator (pdhgMetricOp A τ σ)
      ((1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖A‖) * min (τ : ℝ)⁻¹ (σ : ℝ)⁻¹)
      ((1 + Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖A‖) * max (τ : ℝ)⁻¹ (σ : ℝ)⁻¹) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  let ρ : ℝ := Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖A‖
  have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hρ_sq : ρ ^ 2 < 1 := by
    dsimp only [ρ]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hτ'.le hσ'.le)]
    exact hstep
  have hρ_lt : ρ < 1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hmin_pos : 0 < min (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ := lt_min (inv_pos.mpr hτ') (inv_pos.mpr hσ')
  refine ⟨fun u v ↦ ?_, mul_pos h1ρ hmin_pos, fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, pdhgMetricOp_apply, WithLp.prod_inner_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  · have hquad : ⟪z, pdhgMetricOp A τ σ z⟫_ℝ =
        (τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + 2 * ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
      simp only [pdhgMetricOp_apply, WithLp.prod_inner_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
      rw [real_inner_comm (A z.ofLp.1) z.ofLp.2]
      ring
    have hcs : |2 * ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ| ≤
        ρ * ((τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2) := by
      let a : ℝ := ‖z.ofLp.1‖ / Real.sqrt (τ : ℝ)
      let b : ℝ := ‖z.ofLp.2‖ / Real.sqrt (σ : ℝ)
      have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hsq : a ^ 2 + b ^ 2 = (τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
        dsimp only [a, b]
        rw [div_pow, div_pow, Real.sq_sqrt hτ'.le, Real.sq_sqrt hσ'.le]
        ring
      have hmul_ab : ρ * (2 * (a * b)) = 2 * (‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) := by
        dsimp only [ρ, a, b]
        rw [Real.sqrt_mul hτ'.le]
        field_simp [(Real.sqrt_pos.mpr hτ').ne', (Real.sqrt_pos.mpr hσ').ne']
      have hinner_le : |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ| ≤ ‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, ← hsq]
      calc 2 * |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ|
          ≤ 2 * (‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) := mul_le_mul_of_nonneg_left hinner_le (by norm_num)
        _ = ρ * (2 * (a * b)) := hmul_ab.symm
        _ ≤ ρ * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left hab hρ_nn
    have hlow : (1 - ρ) * ((τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2) ≤
        ⟪z, pdhgMetricOp A τ σ z⟫_ℝ := by
      have hneg := (abs_le.mp hcs).1
      linarith
    have hnorm_sum : min (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ * ‖z‖ ^ 2 ≤
        (τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    calc (1 - ρ) * min (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ * ‖z‖ ^ 2
        = (1 - ρ) * (min (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ * ‖z‖ ^ 2) := by ring
      _ ≤ (1 - ρ) * ((τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sum h1ρ.le
      _ ≤ ⟪z, pdhgMetricOp A τ σ z⟫_ℝ := hlow
  · have hquad : ⟪z, pdhgMetricOp A τ σ z⟫_ℝ =
        (τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + 2 * ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
      simp only [pdhgMetricOp_apply, WithLp.prod_inner_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
      rw [real_inner_comm (A z.ofLp.1) z.ofLp.2]
      ring
    have hcs : |2 * ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ| ≤
        ρ * ((τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2) := by
      let a : ℝ := ‖z.ofLp.1‖ / Real.sqrt (τ : ℝ)
      let b : ℝ := ‖z.ofLp.2‖ / Real.sqrt (σ : ℝ)
      have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hsq : a ^ 2 + b ^ 2 = (τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
        dsimp only [a, b]
        rw [div_pow, div_pow, Real.sq_sqrt hτ'.le, Real.sq_sqrt hσ'.le]
        ring
      have hmul_ab : ρ * (2 * (a * b)) = 2 * (‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) := by
        dsimp only [ρ, a, b]
        rw [Real.sqrt_mul hτ'.le]
        field_simp [(Real.sqrt_pos.mpr hτ').ne', (Real.sqrt_pos.mpr hσ').ne']
      have hinner_le : |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ| ≤ ‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, ← hsq]
      calc 2 * |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ|
          ≤ 2 * (‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) := mul_le_mul_of_nonneg_left hinner_le (by norm_num)
        _ = ρ * (2 * (a * b)) := hmul_ab.symm
        _ ≤ ρ * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left hab hρ_nn
    have hupp : ⟪z, pdhgMetricOp A τ σ z⟫_ℝ ≤
        (1 + ρ) * ((τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2) := by
      have hpos := (abs_le.mp hcs).2
      linarith
    have hnorm_sum : (τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 ≤
        max (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ * ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    calc ⟪z, pdhgMetricOp A τ σ z⟫_ℝ
        ≤ (1 + ρ) * ((τ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 + (σ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2) := hupp
      _ ≤ (1 + ρ) * (max (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by linarith)
      _ = (1 + ρ) * max (τ : ℝ)⁻¹ (σ : ℝ)⁻¹ * ‖z‖ ^ 2 := by ring

/-- **Dual-first extrapolated PDHG step** ($\theta = 1$) on `WithLp 2 (H₁ × H₂)`:
`yNext = prox_{σ g*}(y + σ A x)`,
`xNext = prox_{τ f}(x - τ A† (2 yNext - y))`. -/
@[expose] noncomputable def pdhgDualFirstStep (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  let yNext := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) g) σ
    (z.ofLp.2 + (σ : ℝ) • A z.ofLp.1)
  let xNext := TauCeti.proximalMap f τ
    (z.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A ((2 : ℝ) • yNext - z.ofLp.2))
  WithLp.toLp 2 (xNext, yNext)

/-- Definitional formula for `PaperLib.Optimization.pdhgDualFirstStep`. -/
theorem pdhgDualFirstStep_def (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    pdhgDualFirstStep f g A τ σ z =
      WithLp.toLp 2
        (TauCeti.proximalMap f τ
            (z.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A
              ((2 : ℝ) • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) g) σ
                (z.ofLp.2 + (σ : ℝ) • A z.ofLp.1) - z.ofLp.2)),
          TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) g) σ
            (z.ofLp.2 + (σ : ℝ) • A z.ofLp.1)) :=
  rfl

/-- Dual coordinate of `PaperLib.Optimization.pdhgDualFirstStep`. -/
theorem pdhgDualFirstStep_snd (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    (pdhgDualFirstStep f g A τ σ z).ofLp.2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) g) σ
        (z.ofLp.2 + (σ : ℝ) • A z.ofLp.1) :=
  rfl

/-- Primal coordinate of `PaperLib.Optimization.pdhgDualFirstStep` in terms of its updated dual
coordinate. -/
theorem pdhgDualFirstStep_fst (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    (pdhgDualFirstStep f g A τ σ z).ofLp.1 =
      TauCeti.proximalMap f τ
        (z.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A
          ((2 : ℝ) • (pdhgDualFirstStep f g A τ σ z).ofLp.2 - z.ofLp.2)) :=
  rfl

/-- **$M$-firm nonexpansiveness of dual-first extrapolated PDHG**: for proper, convex, lower
semicontinuous `f : H₁ → EReal`, `g : H₂ → EReal`, and `0 < τ`, `0 < σ`, `pdhgDualFirstStep` is
`pdhgMetricOp A τ σ`-firmly nonexpansive on `WithLp 2 (H₁ × H₂)`. -/
theorem isMetricFirmlyNonexpansive_pdhgDualFirstStep {f : H₁ → EReal} {g : H₂ → EReal}
    (A : H₁ →L[ℝ] H₂) {τ σ : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hτ : 0 < τ) (hσ : 0 < σ) :
    MonotoneOperator.IsMetricFirmlyNonexpansive
      (pdhgMetricOp A τ σ) (pdhgDualFirstStep f g A τ σ) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hgc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc
  have hgc_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) g
  have hgc_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  intro z₁ z₂
  set T₁ := pdhgDualFirstStep f g A τ σ z₁
  set T₂ := pdhgDualFirstStep f g A τ σ z₂
  have hx₁_sub : (τ : ℝ)⁻¹ • (z₁.ofLp.1 - T₁.ofLp.1) -
        ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2) ∈
      TauCeti.subdifferential (innerₗ H₁) f T₁.ofLp.1 := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hf_prop hf_conv hf_lsc hτ
      (z₁.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2))
    rw [← pdhgDualFirstStep_fst f g A τ σ z₁] at h
    have hrew : (τ : ℝ)⁻¹ • (z₁.ofLp.1 - (τ : ℝ) •
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2) - T₁.ofLp.1) =
        (τ : ℝ)⁻¹ • (z₁.ofLp.1 - T₁.ofLp.1) -
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2) := by
      rw [show z₁.ofLp.1 - (τ : ℝ) •
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2) - T₁.ofLp.1 =
          (z₁.ofLp.1 - T₁.ofLp.1) - (τ : ℝ) •
            ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2) by abel,
        smul_sub, inv_smul_smul₀ hτ'.ne']
    rwa [hrew] at h
  have hx₂_sub : (τ : ℝ)⁻¹ • (z₂.ofLp.1 - T₂.ofLp.1) -
        ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2) ∈
      TauCeti.subdifferential (innerₗ H₁) f T₂.ofLp.1 := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hf_prop hf_conv hf_lsc hτ
      (z₂.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2))
    rw [← pdhgDualFirstStep_fst f g A τ σ z₂] at h
    have hrew : (τ : ℝ)⁻¹ • (z₂.ofLp.1 - (τ : ℝ) •
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2) - T₂.ofLp.1) =
        (τ : ℝ)⁻¹ • (z₂.ofLp.1 - T₂.ofLp.1) -
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2) := by
      rw [show z₂.ofLp.1 - (τ : ℝ) •
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2) - T₂.ofLp.1 =
          (z₂.ofLp.1 - T₂.ofLp.1) - (τ : ℝ) •
            ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2) by abel,
        smul_sub, inv_smul_smul₀ hτ'.ne']
    rwa [hrew] at h
  have hy₁_sub : (σ : ℝ)⁻¹ • (z₁.ofLp.2 - T₁.ofLp.2) + A z₁.ofLp.1 ∈
      TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) g) T₁.ofLp.2 := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hgc_prop hgc_conv hgc_lsc hσ
      (z₁.ofLp.2 + (σ : ℝ) • A z₁.ofLp.1)
    rw [← pdhgDualFirstStep_snd f g A τ σ z₁] at h
    have hrew : (σ : ℝ)⁻¹ • (z₁.ofLp.2 + (σ : ℝ) • A z₁.ofLp.1 - T₁.ofLp.2) =
        (σ : ℝ)⁻¹ • (z₁.ofLp.2 - T₁.ofLp.2) + A z₁.ofLp.1 := by
      rw [show z₁.ofLp.2 + (σ : ℝ) • A z₁.ofLp.1 - T₁.ofLp.2 =
          (z₁.ofLp.2 - T₁.ofLp.2) + (σ : ℝ) • A z₁.ofLp.1 by abel,
        smul_add, inv_smul_smul₀ hσ'.ne']
    rwa [hrew] at h
  have hy₂_sub : (σ : ℝ)⁻¹ • (z₂.ofLp.2 - T₂.ofLp.2) + A z₂.ofLp.1 ∈
      TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) g) T₂.ofLp.2 := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hgc_prop hgc_conv hgc_lsc hσ
      (z₂.ofLp.2 + (σ : ℝ) • A z₂.ofLp.1)
    rw [← pdhgDualFirstStep_snd f g A τ σ z₂] at h
    have hrew : (σ : ℝ)⁻¹ • (z₂.ofLp.2 + (σ : ℝ) • A z₂.ofLp.1 - T₂.ofLp.2) =
        (σ : ℝ)⁻¹ • (z₂.ofLp.2 - T₂.ofLp.2) + A z₂.ofLp.1 := by
      rw [show z₂.ofLp.2 + (σ : ℝ) • A z₂.ofLp.1 - T₂.ofLp.2 =
          (z₂.ofLp.2 - T₂.ofLp.2) + (σ : ℝ) • A z₂.ofLp.1 by abel,
        smul_add, inv_smul_smul₀ hσ'.ne']
    rwa [hrew] at h
  have hx_mono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₁) hx₂_sub hx₁_sub
  have hy_mono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₂) hy₂_sub hy₁_sub
  simp only [innerₗ_apply_apply] at hx_mono hy_mono
  have hx_rew :
      ((τ : ℝ)⁻¹ • (z₁.ofLp.1 - T₁.ofLp.1) -
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₁.ofLp.2 - z₁.ofLp.2)) -
        ((τ : ℝ)⁻¹ • (z₂.ofLp.1 - T₂.ofLp.1) -
          ContinuousLinearMap.adjoint A ((2 : ℝ) • T₂.ofLp.2 - z₂.ofLp.2)) =
      (τ : ℝ)⁻¹ • ((z₁.ofLp.1 - z₂.ofLp.1) - (T₁.ofLp.1 - T₂.ofLp.1)) +
        ContinuousLinearMap.adjoint A ((z₁.ofLp.2 - z₂.ofLp.2) - (T₁.ofLp.2 - T₂.ofLp.2)) -
        ContinuousLinearMap.adjoint A (T₁.ofLp.2 - T₂.ofLp.2) := by
    simp only [map_sub, map_smul, smul_sub]
    module
  have hy_rew :
      ((σ : ℝ)⁻¹ • (z₁.ofLp.2 - T₁.ofLp.2) + A z₁.ofLp.1) -
        ((σ : ℝ)⁻¹ • (z₂.ofLp.2 - T₂.ofLp.2) + A z₂.ofLp.1) =
      A ((z₁.ofLp.1 - z₂.ofLp.1) - (T₁.ofLp.1 - T₂.ofLp.1)) +
        (σ : ℝ)⁻¹ • ((z₁.ofLp.2 - z₂.ofLp.2) - (T₁.ofLp.2 - T₂.ofLp.2)) +
        A (T₁.ofLp.1 - T₂.ofLp.1) := by
    simp only [map_sub, smul_sub]
    module
  rw [← sub_nonneg, ← inner_sub_right] at hx_mono hy_mono
  rw [hx_rew] at hx_mono
  rw [hy_rew] at hy_mono
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub] at hx_mono hy_mono
  rw [real_inner_comm (A T₁.ofLp.1) T₁.ofLp.2, real_inner_comm (A T₁.ofLp.1) T₂.ofLp.2,
    real_inner_comm (A T₂.ofLp.1) T₁.ofLp.2, real_inner_comm (A T₂.ofLp.1) T₂.ofLp.2]
    at hy_mono
  have hsum : 0 ≤ ⟪T₁ - T₂, pdhgMetricOp A τ σ (z₁ - z₂)⟫_ℝ -
      ⟪T₁ - T₂, pdhgMetricOp A τ σ (T₁ - T₂)⟫_ℝ := by
    simp only [WithLp.prod_inner_apply, pdhgMetricOp_apply, map_sub, inner_sub_left,
      inner_sub_right, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (A T₁.ofLp.1) T₁.ofLp.2, real_inner_comm (A T₁.ofLp.1) T₂.ofLp.2,
      real_inner_comm (A T₂.ofLp.1) T₁.ofLp.2, real_inner_comm (A T₂.ofLp.1) T₂.ofLp.2]
    linarith [hx_mono, hy_mono]
  change ⟪T₁ - T₂, pdhgMetricOp A τ σ (T₁ - T₂)⟫_ℝ ≤ ⟪T₁ - T₂, pdhgMetricOp A τ σ (z₁ - z₂)⟫_ℝ
  linarith

/-- **Primal–dual saddle characterization of fixed points of `pdhgDualFirstStep`**. -/
theorem isFixedPt_pdhgDualFirstStep_iff {f : H₁ → EReal} {g : H₂ → EReal} (A : H₁ →L[ℝ] H₂)
    {τ σ : ℝ≥0} (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hτ : 0 < τ) (hσ : 0 < σ) (z : WithLp 2 (H₁ × H₂)) :
    Function.IsFixedPt (pdhgDualFirstStep f g A τ σ) z ↔
      -(ContinuousLinearMap.adjoint A z.ofLp.2) ∈ TauCeti.subdifferential (innerₗ H₁) f z.ofLp.1 ∧
        A z.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H₂)
          (TauCeti.fenchelConjugate (innerₗ H₂) g) z.ofLp.2 := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hgc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc
  have hgc_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) g
  have hgc_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  constructor
  · intro hz
    have h1 : (pdhgDualFirstStep f g A τ σ z).ofLp.1 = z.ofLp.1 :=
      congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ q.ofLp.1) hz
    have h2 : (pdhgDualFirstStep f g A τ σ z).ofLp.2 = z.ofLp.2 :=
      congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ q.ofLp.2) hz
    have hy : z.ofLp.2 = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) g) σ
        (z.ofLp.2 + (σ : ℝ) • A z.ofLp.1) :=
      ((pdhgDualFirstStep_snd f g A τ σ z).symm.trans h2).symm
    have hx : z.ofLp.1 = TauCeti.proximalMap f τ
        (z.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A z.ofLp.2) := by
      have hx0 := (pdhgDualFirstStep_fst f g A τ σ z).symm.trans h1
      rw [h2, two_smul, add_sub_cancel_right] at hx0
      exact hx0.symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hτ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hτ] at hx
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hgc_prop hgc_conv hgc_lsc hσ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hgc_prop hgc_conv hσ] at hy
    have hx' : (τ : ℝ)⁻¹ • ((z.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A z.ofLp.2) -
        z.ofLp.1) = -(ContinuousLinearMap.adjoint A z.ofLp.2) := by
      rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hτ'.ne']
    have hy' : (σ : ℝ)⁻¹ • ((z.ofLp.2 + (σ : ℝ) • A z.ofLp.1) - z.ofLp.2) = A z.ofLp.1 := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hσ'.ne']
    rw [hx'] at hx
    rw [hy'] at hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx_sub, hy_sub⟩
    have hy_prox : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) g) σ
        (z.ofLp.2 + (σ : ℝ) • A z.ofLp.1) = z.ofLp.2 := by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hgc_prop hgc_conv hgc_lsc hσ,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hgc_prop hgc_conv hσ]
      simpa [add_sub_cancel_left, inv_smul_smul₀ hσ'.ne'] using hy_sub
    have hx_prox : TauCeti.proximalMap f τ
        (z.ofLp.1 - (τ : ℝ) • ContinuousLinearMap.adjoint A z.ofLp.2) = z.ofLp.1 := by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hτ,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hτ]
      simpa [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hτ'.ne'] using hx_sub
    change pdhgDualFirstStep f g A τ σ z = z
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · rw [pdhgDualFirstStep_fst, pdhgDualFirstStep_snd, hy_prox, two_smul, add_sub_cancel_right]
      exact hx_prox
    · rw [pdhgDualFirstStep_snd]
      exact hy_prox

/-- **Unconditional primal optimality from fixed points of `pdhgDualFirstStep`**: if
`z = (xStar, yStar)` is a fixed point of `pdhgDualFirstStep f g A τ σ`, then `xStar` globally
minimizes `x ↦ f x + g (A x)` on `H₁`. -/
theorem isMinOn_of_isFixedPt_pdhgDualFirstStep {f : H₁ → EReal} {g : H₂ → EReal} (A : H₁ →L[ℝ] H₂)
    {τ σ : ℝ≥0} (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hτ : 0 < τ) (hσ : 0 < σ)
    {z : WithLp 2 (H₁ × H₂)} (hz : Function.IsFixedPt (pdhgDualFirstStep f g A τ σ) z) :
    IsMinOn (fun x ↦ f x + g (A x)) univ z.ofLp.1 := by
  obtain ⟨hx_sub, hy_sub⟩ :=
    (isFixedPt_pdhgDualFirstStep_iff A hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hτ hσ z).mp hz
  have hflip : (innerₗ H₂).flip = innerₗ H₂ := by ext x y; exact real_inner_comm x y
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H₂).flip
      (TauCeti.fenchelConjugate (innerₗ H₂) g) (A z.ofLp.1) = g (A z.ofLp.1) := by
    rw [hflip]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hg_conv hg_lsc hg_prop.ne_bot) (A z.ofLp.1)
  have hy_sub' : z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₂) g (A z.ofLp.1) := by
    have h := (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (innerₗ H₂) (f := g) (y := z.ofLp.2) (x := A z.ofLp.1) hbiconj).mp
        (by rwa [hflip])
    exact h
  have hadj : ∀ (x : H₁) (y : H₂),
      innerₗ H₁ x ((ContinuousLinearMap.adjoint A).toLinearMap y) =
        innerₗ H₂ (A.toLinearMap x) y := fun x y ↦ by
    simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  have hx_sub' : (ContinuousLinearMap.adjoint A).toLinearMap (-z.ofLp.2) ∈
      TauCeti.subdifferential (innerₗ H₁) f z.ofLp.1 := by
    simpa only [ContinuousLinearMap.coe_coe, map_neg] using hx_sub
  have hy_sub'' :
      -(-z.ofLp.2) ∈ TauCeti.subdifferential (innerₗ H₂) g (A.toLinearMap z.ofLp.1) := by
    simpa only [neg_neg, ContinuousLinearMap.coe_coe] using hy_sub'
  have hkt := TauCeti.isGreatest_and_eq_iInf_of_mem_subdifferential
    (innerₗ H₁) (innerₗ H₂) A.toLinearMap (ContinuousLinearMap.adjoint A).toLinearMap hadj
    hf_prop.ne_bot hg_prop.ne_bot hx_sub' hy_sub''
  exact isMinOn_univ_iff.mpr fun x ↦ hkt.1.symm ▸ iInf_le (fun w ↦ f w + g (A w)) x

/-- **Fixed-point existence for `pdhgDualFirstStep`** from a primal minimizer under Rockafellar's
continuity qualification condition. -/
theorem exists_isFixedPt_pdhgDualFirstStep_of_isMinOn {f : H₁ → EReal} {g : H₂ → EReal}
    (A : H₁ →L[ℝ] H₂) {τ σ : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hτ : 0 < τ) (hσ : 0 < σ)
    (hqual : ∃ x₀ : H₁, f x₀ ≠ ⊤ ∧ g (A x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), g w ≤ M)
    {xStar : H₁} (hmin : IsMinOn (fun x ↦ f x + g (A x)) univ xStar) :
    ∃ yStar : H₂,
      Function.IsFixedPt (pdhgDualFirstStep f g A τ σ) (WithLp.toLp 2 (xStar, yStar)) := by
  have hmin_all : ∀ x : H₁, f xStar + g (A xStar) ≤ f x + g (A x) := isMinOn_univ_iff.mp hmin
  have hinf_eq : (⨅ x : H₁, (f x + g (A x))) = f xStar + g (A xStar) :=
    le_antisymm (iInf_le (fun x ↦ f x + g (A x)) xStar) (le_iInf hmin_all)
  have hμ_bot : (⨅ x : H₁, (f x + g (A x))) ≠ ⊥ := by
    rw [hinf_eq, ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨hf_prop.ne_bot xStar, hg_prop.ne_bot (A xStar)⟩
  obtain ⟨hμ_top, ⟨y, hyf, hyg, hgap⟩, -⟩ :=
    TauCeti.fenchel_rockafellar_duality_innerₗ A hf_conv hg_conv hf_prop.ne_bot hg_prop.ne_bot
      hqual hμ_bot
  rw [hinf_eq] at hgap
  have hx_top : f xStar ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot (hg_prop.ne_bot (A xStar))] at hinf_eq
    exact hμ_top hinf_eq
  have hgAx_top : g (A xStar) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (hf_prop.ne_bot xStar)] at hinf_eq
    exact hμ_top hinf_eq
  have hadj : ∀ (x : H₁) (w : H₂),
      innerₗ H₁ x ((ContinuousLinearMap.adjoint A).toLinearMap w) =
        innerₗ H₂ (A.toLinearMap x) w := fun x w ↦ by
    simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨hx_sub, hy_sub⟩ :=
    (TauCeti.kuhn_tucker_fenchel_iff (innerₗ H₁) (innerₗ H₂) A.toLinearMap
      (ContinuousLinearMap.adjoint A).toLinearMap hadj hf_prop.ne_bot hg_prop.ne_bot
      xStar y).mp ⟨hx_top, hgAx_top, hyf, hyg, hgap⟩
  have hflip : (innerₗ H₂).flip = innerₗ H₂ := by ext x y; exact real_inner_comm x y
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H₂).flip
      (TauCeti.fenchelConjugate (innerₗ H₂) g) (A xStar) = g (A xStar) := by
    rw [hflip]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hg_conv hg_lsc hg_prop.ne_bot) (A xStar)
  have hy_conj : A xStar ∈ TauCeti.subdifferential (innerₗ H₂)
      (TauCeti.fenchelConjugate (innerₗ H₂) g) (-y) := by
    have h := (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (innerₗ H₂) (f := g) (y := -y) (x := A xStar) hbiconj).mpr (by
        simpa only [ContinuousLinearMap.coe_coe] using hy_sub)
    rwa [hflip] at h
  refine ⟨-y, ?_⟩
  rw [isFixedPt_pdhgDualFirstStep_iff A hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hτ hσ]
  refine ⟨?_, hy_conj⟩
  simpa only [ContinuousLinearMap.coe_coe, map_neg, neg_neg] using hx_sub

end PDHGSplitting

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma zero_triple_oreal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.IsProper (0 : H → EReal) ∧
      Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : H → EReal) := by
  refine ⟨TauCeti.isProper_coe (0 : H → ℝ), ?_, continuous_const.lowerSemicontinuous⟩
  have h0 := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (univ : Set H))
    (u := (0 : H → ℝ))).mp (convexOn_const 0 convex_univ)
  simpa using h0

/-- **Davis–Yin sharpness witness**: on any nontrivial real Hilbert space `H`, taking `f = g = 0`,
`h x = ‖x‖ ^ 2 / 2` (`L = 1`), and `t = 3 / 2 ∈ (1 / L, 2 / L)`, `dysStep f g id (3 / 2)` is
`(4 / 5)`-averaged and equals `x ↦ -(1 / 2) • x`, which is **not** firmly nonexpansive. -/
theorem exists_nontrivial_dysStep_isAveraged_and_not_isFirmlyNonexpansive (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f g : H → EReal) (h : H → ℝ) (gradh : H → H) (t : ℝ≥0),
      TauCeti.IsProper f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      ConvexOn ℝ univ h ∧ TauCeti.HasLipschitzGrad 1 h gradh ∧
      0 < t ∧ (t : ℝ) < 2 / 1 ∧
      IsAveraged (2 / (4 - (t : ℝ) * 1)) (dysStep f g gradh t) ∧
      ¬ IsFirmlyNonexpansive (dysStep f g gradh t) := by
  obtain ⟨hf_prop, hf_conv, hf_lsc⟩ := zero_triple_oreal H
  let h : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let gradh : H → H := id
  let t : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  have hh_deriv : ∀ x : H, HasFDerivAt h (innerSL ℝ (gradh x)) x := fun x ↦ by
    have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 : ℝ)⁻¹).congr_fderiv
      (show ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) = innerSL ℝ x from by ext v; simp [nsmul_eq_mul])
    simpa [h, gradh, div_eq_inv_mul] using hd
  have hh_conv : ConvexOn ℝ univ h := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    have hconv_sq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
    dsimp only [h, smul_eq_mul]
    linarith
  have hh_smooth : TauCeti.HasLipschitzGrad 1 h gradh :=
    ⟨by norm_num, hh_deriv, fun x y ↦ by simp [gradh]⟩
  have ht : 0 < t := by change (0 : ℝ) < 3 / 2; norm_num
  have htL : (t : ℝ) < 2 / 1 := by change (3 / 2 : ℝ) < 2 / 1; norm_num
  have havg := isAveraged_dysStep (L := 1) one_pos ht htL
    hf_prop hf_conv hf_lsc hf_prop hf_conv hf_lsc hh_conv hh_smooth
  have hdys_eq : dysStep (0 : H → EReal) 0 gradh t = fun z ↦ -(1 / 2 : ℝ) • z := by
    funext z
    have hp : TauCeti.proximalMap (0 : H → EReal) t z = z := by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc ht,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv ht,
        sub_self, smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hf_prop]
      exact fun _ ↦ le_rfl
    have hq : TauCeti.proximalMap (0 : H → EReal) t
        ((2 : ℝ) • z - z - (t : ℝ) • gradh z) =
        (2 : ℝ) • z - z - (t : ℝ) • gradh z := by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc ht,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv ht,
        sub_self, smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hf_prop]
      exact fun _ ↦ le_rfl
    rw [dysStep_def, hp, hq]
    dsimp only [gradh, id_eq, t]
    change z - z + ((2 : ℝ) • z - z - (3 / 2 : ℝ) • z) = -(1 / 2 : ℝ) • z
    rw [two_smul, sub_self, zero_add]
    module
  have hnot_firm : ¬ IsFirmlyNonexpansive (dysStep (0 : H → EReal) 0 gradh t) := by
    rw [hdys_eq, isFirmlyNonexpansive_iff]
    push Not
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine ⟨v, 0, ?_⟩
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hnorm1 : ‖-(1 / 2 : ℝ) • v - -(1 / 2 : ℝ) • (0 : H)‖ ^ 2 = (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      rw [smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      ring
    have hnorm2 : ‖(v - -(1 / 2 : ℝ) • v) - (0 - -(1 / 2 : ℝ) • (0 : H))‖ ^ 2 =
        (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
      have h32 : (v - -(1 / 2 : ℝ) • v) - (0 - -(1 / 2 : ℝ) • (0 : H)) = (3 / 2 : ℝ) • v := by
        module
      rw [h32, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      ring
    rw [hnorm1, hnorm2, sub_zero]
    linarith
  exact ⟨0, 0, h, gradh, t, hf_prop, hf_conv, hf_lsc, hf_prop, hf_conv, hf_lsc,
    hh_conv, hh_smooth, ht, htL, havg, hnot_firm⟩

/-- **PDHG diagonal-metric sharpness witness**: on `H₁ = H₂ = H` (`[Nontrivial H]`) with `A = id`,
`f = 0`, `g = TauCeti.erealIndicator {0}` (`g* = 0`), and `τ = σ = 1 / 2`, the extrapolated
`pdhgDualFirstStep` is `pdhgMetricOp`-firmly nonexpansive yet expands the diagonal metric
`V (x, y) = (τ⁻¹ • x, σ⁻¹ • y)` at `(0, v)` (`‖T (0, v)‖_V ^ 2 = 5/2 * ‖v‖^2 > 2 * ‖v‖^2`). -/
theorem exists_pdhgDualFirstStep_metricFirm_and_not_diag_nonexpansive (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f g : H → EReal) (A : H →L[ℝ] H) (τ σ : ℝ≥0) (z : WithLp 2 (H × H)),
      0 < τ ∧ 0 < σ ∧ (τ : ℝ) * (σ : ℝ) * ‖A‖ ^ 2 < 1 ∧
      MonotoneOperator.IsMetricFirmlyNonexpansive
        (pdhgMetricOp A τ σ) (pdhgDualFirstStep f g A τ σ) ∧
      let V : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
        MonotoneOperator.prodMetricOp
          ((τ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H) ((σ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H)
      MonotoneOperator.metricNorm V (pdhgDualFirstStep f g A τ σ 0) = 0 ∧
      MonotoneOperator.metricNorm V z <
        MonotoneOperator.metricNorm V (pdhgDualFirstStep f g A τ σ z) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨hf_prop, hf_conv, hf_lsc⟩ := zero_triple_oreal H
  let g : H → EReal := TauCeti.erealIndicator ({0} : Set H)
  have hg_prop : TauCeti.IsProper g :=
    TauCeti.isProper_erealIndicator_iff.mpr (singleton_nonempty 0)
  have hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_singleton 0)
  have hg_lsc : LowerSemicontinuous g :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr isClosed_singleton
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let σ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hσ : 0 < σ := by change (0 : ℝ) < 1 / 2; norm_num
  have hstep : (τ : ℝ) * (σ : ℝ) * ‖A‖ ^ 2 < 1 := by
    have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hA2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
    change (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖A‖ ^ 2 < 1
    nlinarith
  have hfirm := isMetricFirmlyNonexpansive_pdhgDualFirstStep A
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hτ hσ
  have hgc_eq : TauCeti.fenchelConjugate (innerₗ H) g = (0 : H → EReal) := funext fun ξ ↦ by
    simp [g]
  have hprox0 : ∀ (r : ℝ≥0), 0 < r → ∀ w : H, TauCeti.proximalMap (0 : H → EReal) r w = w :=
    fun r hr w ↦ by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hr,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hr,
        sub_self, smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hf_prop]
      exact fun _ ↦ le_rfl
  let z : WithLp 2 (H × H) := WithLp.toLp 2 (0, v)
  let V : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
    MonotoneOperator.prodMetricOp
      ((τ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H) ((σ : ℝ)⁻¹ • ContinuousLinearMap.id ℝ H)
  have hT0 : pdhgDualFirstStep (0 : H → EReal) g A τ σ 0 = 0 := by
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · rw [pdhgDualFirstStep_fst, pdhgDualFirstStep_snd, hgc_eq, hprox0 σ hσ, hprox0 τ hτ]
      simp [A]
    · rw [pdhgDualFirstStep_snd, hgc_eq, hprox0 σ hσ]
      simp [A]
  have hTz : pdhgDualFirstStep (0 : H → EReal) g A τ σ z =
      WithLp.toLp 2 (-(1 / 2 : ℝ) • v, v) := by
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · rw [pdhgDualFirstStep_fst, pdhgDualFirstStep_snd, hgc_eq, hprox0 σ hσ, hprox0 τ hτ]
      simp only [z, A, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_id, smul_zero, add_zero]
      change 0 - (1 / 2 : ℝ) • ((2 : ℝ) • v - v) = -(1 / 2 : ℝ) • v
      module
    · rw [pdhgDualFirstStep_snd, hgc_eq, hprox0 σ hσ]
      simp [z, A]
  have hV_sq : ∀ p : H × H, MonotoneOperator.metricNorm V (WithLp.toLp 2 p) ^ 2 =
      2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := fun p ↦ by
    have hV_nn : 0 ≤ ⟪WithLp.toLp 2 p, V (WithLp.toLp 2 p)⟫_ℝ := by
      simp only [V, MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      change 0 ≤ (1 / 2 : ℝ)⁻¹ * ‖p.1‖ ^ 2 + (1 / 2 : ℝ)⁻¹ * ‖p.2‖ ^ 2
      positivity
    rw [MonotoneOperator.metricNorm_def, Real.sq_sqrt hV_nn]
    simp only [V, MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    change (1 / 2 : ℝ)⁻¹ * ‖p.1‖ ^ 2 + (1 / 2 : ℝ)⁻¹ * ‖p.2‖ ^ 2 = 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2
    norm_num
  refine ⟨0, g, A, τ, σ, z, hτ, hσ, hstep, hfirm, ?_, ?_⟩
  · rw [hT0]
    simp
  · have hVz_sq : MonotoneOperator.metricNorm V z ^ 2 = 2 * ‖v‖ ^ 2 := by
      have h := hV_sq (0, v)
      simpa [z] using h
    have hVTz_sq : MonotoneOperator.metricNorm V (pdhgDualFirstStep 0 g A τ σ z) ^ 2 =
        (5 / 2 : ℝ) * ‖v‖ ^ 2 := by
      rw [hTz, hV_sq (-(1 / 2 : ℝ) • v, v)]
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      ring
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hsq_lt : MonotoneOperator.metricNorm V z ^ 2 <
        MonotoneOperator.metricNorm V (pdhgDualFirstStep 0 g A τ σ z) ^ 2 := by
      linarith
    nlinarith [MonotoneOperator.metricNorm_nonneg V z,
      MonotoneOperator.metricNorm_nonneg V (pdhgDualFirstStep 0 g A τ σ z)]

end Witnesses

end PaperLib.Optimization
