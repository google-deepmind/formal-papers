module

public import PaperLib.Analysis.Semigroups.Balakrishnan
public import PaperLib.Analysis.Semigroups.BattyChillTomilovScale.FractionalPower
public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Semigroups.Ergodic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida
import TauCeti.Analysis.Semigroups.Identity

/-!
# Batty–Chill–Tomilov Polynomial Stability Theorem

This module proves the **Batty–Chill–Tomilov polynomial stability theorem** (Batty–Chill–Tomilov
2016, *J. Eur. Math. Soc.* 18(4), 853–929, Theorem 8.4) for uniformly bounded complex-linear
$C_0$-semigroups $(S(t))_{t \ge 0}$ on complex Hilbert spaces $H$ whose generator $A$ may have
$0 \in \sigma(A)$:

If $i\mathbb{R} \setminus \{0\} \subseteq \rho(A)$ and
$$\|R(i\omega, A)\| = O(|\omega|^{-\beta}) \quad (\omega \to 0),
  \qquad
  \|R(i\omega, A)\| = O(|\omega|^{\gamma}) \quad (|\omega| \to \infty)$$
with $\beta \ge 1$ and $\gamma \in \mathbb{R}$, then putting $d \coloneqq \max(\beta, \gamma)$,
there exists $C > 0$ such that
$$\|S(t) (R(1, A) - I) R(1, A)\| \le C (1 + t)^{-1/d} \qquad (t \ge 0).$$

In particular, for every $w \in D(A)$ with $A w \in D(A)$,
$$\|S(t) A w\| \le C (1 + t)^{-1/d} \bigl(\|w\| + \|A w\| + \|A^2 w\|\bigr) \qquad (t \ge 0),$$
and if $(S(t))_{t \ge 0}$ is a contraction semigroup with $\ker A = \{0\}$, then $D(A) \cap R(A)$
is dense in $H$ and $S$ is strongly stable.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_expShift_one_eq`,
  `resolvent_comp_opP_eq`, `opPPow_comp_shiftedNegPow_comm`, `realOperator_shiftedNegPow_comm`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.`
  `norm_resolvent_imag_comp_opPPow_comp_shiftedNegPow_le`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.`
  `norm_realOperator_opPPow_comp_shiftedNegPow_le_inv_time`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_opP_comp_resolvent_one_apply_le_interp`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.`
  `norm_realOperator_comp_resolvent_one_le_of_resolvent_poly`,
  `battyChillTomilov_operator_norm`, `battyChillTomilov_of_mem_domain_and_range`
* `TauCeti.Semigroups.ContractionSemigroup.isStronglyStable_of_resolvent_imag_ne_zero_of_ker_eq_bot`
* `Semigroups.BattyChillTomilov.battyChillTomilov_complex_witness`

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

open TauCeti.Semigroups ContinuousLinearMap

/-! ### Section 1: Shifted semigroup resolvents and commutativity -/

section ShiftedCommutativity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- For a complex-linear `C₀`-semigroup `S` with generator `A`, shifting by `1` translates the
resolvent set by `-1` and preserves the resolvent: `R(z - 1, A - I) = R(z, A)` for every
`z ∈ ρ(A)`. -/
theorem resolvent_expShift_one_eq (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) :
    z - 1 ∈ ((S.expShift 1).complexGenerator (hS.expShift 1)).continuousResolventSet ∧
      LinearPMap.resolvent ((S.expShift 1).complexGenerator (hS.expShift 1)) (z - 1) =
        LinearPMap.resolvent (S.complexGenerator hS) z := by
  have hz' : (z - 1) + (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet := by
    rwa [sub_add_cancel]
  rw [S.complexGenerator_expShift_eq hS 1, Complex.ofReal_one]
  exact ⟨TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff.mpr hz',
    by rw [TauCeti.LinearPMap.resolvent_subScalar hz', sub_add_cancel]⟩

omit [CompleteSpace X] in
/-- First resolvent identity rewritten for `P = I - R(1, A)`: whenever `1, z ∈ ρ(A)` and `z ≠ 1`,
`R(z, A) ∘L P = (-z / (1 - z)) • R(z, A) + (1 - z)⁻¹ • R(1, A)`. -/
theorem resolvent_comp_opP_eq (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (h1 : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) (hz1 : z ≠ 1) :
    LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.opP hS =
      (-z / (1 - z)) • LinearPMap.resolvent (S.complexGenerator hS) z +
        (1 - z)⁻¹ • LinearPMap.resolvent (S.complexGenerator hS) 1 := by
  set A := S.complexGenerator hS
  have h1z_ne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hprod : A.resolvent z ∘L A.resolvent 1 =
      (1 - z)⁻¹ • (A.resolvent z - A.resolvent 1) := by
    rw [LinearPMap.resolvent_sub_resolvent hz h1, smul_smul, inv_mul_cancel₀ h1z_ne, one_smul]
  rw [opP_def, comp_sub, one_def, comp_id, hprod, smul_sub]
  have hc : (1 : ℂ) - (1 - z)⁻¹ = -z / (1 - z) := by field_simp [h1z_ne]; ring
  calc A.resolvent z - ((1 - z)⁻¹ • A.resolvent z - (1 - z)⁻¹ • A.resolvent 1)
      = ((1 : ℂ) - (1 - z)⁻¹) • A.resolvent z + (1 - z)⁻¹ • A.resolvent 1 := by module
    _ = (-z / (1 - z)) • A.resolvent z + (1 - z)⁻¹ • A.resolvent 1 := by rw [hc]

private lemma expShift_one_growthBound_and_zero {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) :
    (S.expShift 1).HasGrowthBound 0 M ∧
      (0 : ℂ) ∈ ((S.expShift 1).complexGenerator (hS.expShift 1)).continuousResolventSet := by
  have hb_neg : (S.expShift 1).HasGrowthBound (-1) M := by simpa using hb.expShift (lambda := 1)
  exact ⟨hb_neg.mono_omega (by norm_num),
    (S.expShift 1).mem_continuousResolventSet_complexGenerator (hS.expShift 1) hb_neg (by simp)⟩

/-- For a uniformly bounded complex-linear `C₀`-semigroup `S` on a complex Banach space `X`,
every fractional power `P ^ r` commutes with every shifted Balakrishnan inverse power
`(I - A) ^ (-s) = (S.expShift 1).negPow (hS.expShift 1) s`. -/
theorem opPPow_comp_shiftedNegPow_comm (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) (r s : ℝ) :
    S.opPPow hS r ∘L (S.expShift 1).negPow (hS.expShift 1) s =
      (S.expShift 1).negPow (hS.expShift 1) s ∘L S.opPPow hS r := by
  set S₁ := S.expShift 1; set hS₁ := hS.expShift 1; set T := S.opPPow hS r
  obtain ⟨hb₁, h0₁⟩ := expShift_one_growthBound_and_zero hS hb
  have hT_res₁ : ∀ {w : ℂ}, w ∈ (S₁.complexGenerator hS₁).continuousResolventSet →
      LinearPMap.resolvent (S₁.complexGenerator hS₁) w ∘L T =
        T ∘L LinearPMap.resolvent (S₁.complexGenerator hS₁) w := fun {w} hw ↦ by
    have hw' : w + 1 ∈ (S.complexGenerator hS).continuousResolventSet := by
      rw [S.complexGenerator_expShift_eq hS 1, Complex.ofReal_one] at hw
      exact TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff.mp hw
    have hreq : LinearPMap.resolvent (S₁.complexGenerator hS₁) w =
        LinearPMap.resolvent (S.complexGenerator hS) (w + 1) := by
      have h := (S.resolvent_expShift_one_eq hS hw').2; rwa [add_sub_cancel_right] at h
    rw [hreq]; exact S.resolvent_opPPow_comm hS hb hw' r
  have hT_pow : ∀ n : ℕ, (LinearPMap.resolvent (S₁.complexGenerator hS₁) 0 ^ n) ∘L T =
      T ∘L (LinearPMap.resolvent (S₁.complexGenerator hS₁) 0 ^ n) := fun n ↦ by
    induction n with
    | zero => simp [one_def]
    | succ n ih =>
      rw [pow_succ, mul_def, comp_assoc, hT_res₁ h0₁, ← comp_assoc, ih, comp_assoc]
  rw [S₁.negPow_def hS₁ s]; split_ifs with hs hθ
  · simp
  · exact (hT_pow ⌊s⌋₊).symm
  · have hθ0 : 0 < s - (⌊s⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (not_lt.mp hs))) (Ne.symm hθ)
    have hθ1 : s - (⌊s⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one s)
    have hT_bal : T ∘L S₁.balakrishnanInv hS₁ (s - (⌊s⌋₊ : ℝ)) =
        S₁.balakrishnanInv hS₁ (s - (⌊s⌋₊ : ℝ)) ∘L T := by
      ext x
      rw [comp_apply, comp_apply, S₁.balakrishnanInv_apply hS₁ hb₁ h0₁ hθ0 hθ1 x,
        S₁.balakrishnanInv_apply hS₁ hb₁ h0₁ hθ0 hθ1 (T x),
        ← Complex.coe_smul, ← Complex.coe_smul, map_smul]; congr 1
      have hint : IntegrableOn
          (fun u : ℝ ↦ (u ^ (-(s - (⌊s⌋₊ : ℝ))) : ℝ) •
            LinearPMap.resolvent (S₁.complexGenerator hS₁) (u : ℂ) x) (Ioi 0) :=
        ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).integrable_comp
          (S₁.integrableOn_rpow_neg_smul_resolvent hS₁ hb₁ h0₁ hθ0 hθ1)
      change (T.restrictScalars ℝ) _ = _
      rw [← (T.restrictScalars ℝ).integral_comp_comm hint]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_mem : (u : ℂ) ∈ (S₁.complexGenerator hS₁).continuousResolventSet :=
        S₁.mem_continuousResolventSet_complexGenerator hS₁ hb₁ (by simpa using mem_Ioi.mp hu)
      change T ((u ^ (-(s - (⌊s⌋₊ : ℝ))) : ℝ) •
        LinearPMap.resolvent (S₁.complexGenerator hS₁) (u : ℂ) x) = _
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]; congr 1
      exact (congrArg (· x) (hT_res₁ hu_mem)).symm
    rw [← comp_assoc, ← hT_pow ⌊s⌋₊, comp_assoc, hT_bal, ← comp_assoc]

/-- For a uniformly bounded complex-linear `C₀`-semigroup `S` on a complex Banach space `X`,
`S(t)` commutes with every shifted Balakrishnan inverse power `(I - A) ^ (-r)`. -/
theorem realOperator_shiftedNegPow_comm (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) (r t : ℝ) (x : X) :
    S.realOperator t ((S.expShift 1).negPow (hS.expShift 1) r x) =
      (S.expShift 1).negPow (hS.expShift 1) r (S.realOperator t x) := by
  by_cases ht : 0 ≤ t
  · obtain ⟨hb₁, h0₁⟩ := expShift_one_growthBound_and_zero hS hb
    apply smul_right_injective X (Real.exp_ne_zero (-(1 * t))); dsimp only
    rw [← S.expShift_realOperator_apply_of_nonneg 1 t ht, ← Complex.coe_smul, ← map_smul,
      Complex.coe_smul, ← S.expShift_realOperator_apply_of_nonneg 1 t ht,
      (S.expShift 1).realOperator_negPow_comm (hS.expShift 1) hb₁ h0₁ r t x]
  · simp [StronglyContinuousSemigroup.realOperator_def,
      Real.toNNReal_eq_zero.mpr (le_of_not_ge ht)]

end ShiftedCommutativity

/-! ### Section 2: Uniform imaginary-axis bound for `R(iω, A) ∘ P^d ∘ (I - A)^{-d}` -/

section ImagResolventBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma norm_one_sub_mul_I_ge_one (ω : ℝ) : (1 : ℝ) ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := by
  simpa using Complex.abs_re_le_norm ((1 : ℂ) - (ω : ℂ) * I)

private lemma norm_one_sub_mul_I_ge_abs (ω : ℝ) : |ω| ≤ ‖(1 : ℂ) - (ω : ℂ) * I‖ := by
  simpa using Complex.abs_im_le_norm ((1 : ℂ) - (ω : ℂ) * I)

/-- Low-frequency bound for `R(iω, A) ∘ P^θ` (`0 < θ < 1`, `ω ≠ 0`). -/
private lemma norm_resolvent_imag_comp_opPPowFrac_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M θ : ℝ} (hb : S.HasGrowthBound 0 M)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {ω : ℝ} (hω : ω ≠ 0)
    (hω_mem : (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L S.opPPowFrac hS θ‖ ≤
      (3 + 2 * M) * |ω| ^ θ *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ +
        (1 + M) * M * |ω| ^ (θ - 1) := by
  set A := S.complexGenerator hS; set z : ℂ := (ω : ℂ) * I
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hω_pos : 0 < |ω| := abs_pos.mpr hω; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  have hz1 : z ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hsin_pos : 0 < Real.sin (Real.pi * θ) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) Real.pi_pos
  let L : (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) := (compL ℂ X X X (A.resolvent z)).restrictScalars ℝ
  have hint0 := S.integrableOn_rpow_sub_one_smul_opP_resolventP hS hb hθ0 hθ1
  have hcomp_int : A.resolvent z ∘L S.opPPowFrac hS θ = (Real.sin (Real.pi * θ) / Real.pi) •
      ∫ s in Ioi (0 : ℝ),
        (s ^ (θ - 1) : ℝ) • (A.resolvent z ∘L (S.opP hS ∘L S.resolventP hS s)) := by
    change L (S.opPPowFrac hS θ) = _
    rw [S.opPPowFrac_def hS θ, map_smul, ← L.integral_comp_comm hint0]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    change L ((s ^ (θ - 1) : ℝ) • (S.opP hS ∘L S.resolventP hS s)) = _; rw [map_smul]; rfl
  have hint_prod : IntegrableOn
      (fun s : ℝ ↦ (s ^ (θ - 1) : ℝ) • (A.resolvent z ∘L (S.opP hS ∘L S.resolventP hS s)))
      (Ioi 0) := IntegrableOn.congr_fun (L.integrable_comp hint0)
    (fun s _ ↦ by
      change L ((s ^ (θ - 1) : ℝ) • (S.opP hS ∘L S.resolventP hS s)) = _; rw [map_smul]; rfl)
    measurableSet_Ioi
  rw [hcomp_int, norm_smul, Real.norm_of_nonneg hsin_pos.le,
    show Ioi (0 : ℝ) = Ioc 0 |ω| ∪ Ioi |ω| from (Ioc_union_Ioi_eq_Ioi hω_pos.le).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_prod.mono_set Ioc_subset_Ioi_self) (hint_prod.mono_set (Ioi_subset_Ioi hω_pos.le))]
  have hpart1 : ‖∫ s in Ioc 0 |ω|,
        (s ^ (θ - 1) : ℝ) • (A.resolvent z ∘L (S.opP hS ∘L S.resolventP hS s))‖ ≤
      (2 + M) * ‖A.resolvent z‖ * (|ω| ^ θ / θ) := by
    have hi1 : IntegrableOn (fun s : ℝ ↦ (2 + M) * ‖A.resolvent z‖ * s ^ (θ - 1)) (Ioc 0 |ω|) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hω_pos.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    refine (norm_integral_le_of_norm_le hi1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      have hbd := (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (S.norm_opP_comp_resolventP_le hS hb hs.1) (norm_nonneg (A.resolvent z)))
      exact (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hs.1.le _)).trans_eq (by ring)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hω_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < θ - 1)),
        Real.zero_rpow (by linarith : θ - 1 + 1 ≠ 0), sub_zero, show θ - 1 + 1 = θ by ring]
  have hRzP : ‖A.resolvent z ∘L S.opP hS‖ ≤ |ω| * ‖A.resolvent z‖ + M := by
    rw [S.resolvent_comp_opP_eq hS h1_mem hω_mem hz1]
    have h1z_ge : (1 : ℝ) ≤ ‖(1 : ℂ) - z‖ := norm_one_sub_mul_I_ge_one ω
    have hR1 : ‖A.resolvent 1‖ ≤ M := by
      simpa using S.norm_resolvent_complexGenerator_le hS hb (by simp : (0 : ℝ) < (1 : ℂ).re)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_div, norm_neg, show ‖z‖ = |ω| by simp [z]]
      exact mul_le_mul_of_nonneg_right (div_le_self hω_pos.le h1z_ge) (norm_nonneg _)
    · rw [norm_smul, norm_inv]
      exact (mul_le_mul ((inv_le_one₀ (by linarith)).mpr h1z_ge) hR1 (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul])
  have hpart2 : ‖∫ s in Ioi |ω|,
        (s ^ (θ - 1) : ℝ) • (A.resolvent z ∘L (S.opP hS ∘L S.resolventP hS s))‖ ≤
      (1 + M) * (|ω| * ‖A.resolvent z‖ + M) * (|ω| ^ (θ - 1) / (1 - θ)) := by
    have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : θ - 2 < -1) hω_pos).const_mul
      ((1 + M) * (|ω| * ‖A.resolvent z‖ + M))
    refine (norm_integral_le_of_norm_le hi2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans hω_pos hs
      rw [← comp_assoc, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      have hbd := (opNorm_comp_le _ _).trans
        (mul_le_mul hRzP (S.norm_resolventP_le hS hb hs0) (norm_nonneg _) (by positivity))
      refine (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hs0.le _)).trans_eq ?_
      rw [show θ - 2 = (θ - 1) - 1 by ring, Real.rpow_sub hs0 (θ - 1) 1, Real.rpow_one]; ring
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hω_pos,
        show θ - 2 + 1 = θ - 1 by ring, show -(|ω| ^ (θ - 1)) / (θ - 1) =
          |ω| ^ (θ - 1) / (1 - θ) by field_simp [h1θ.ne', (show θ - 1 ≠ 0 by linarith)]; ring]
  have hsin1 : (Real.sin (Real.pi * θ) / Real.pi) / θ ≤ 1 := by
    rw [div_le_one hθ0, div_le_iff₀ Real.pi_pos]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * θ)]
  have hsin2 : (Real.sin (Real.pi * θ) / Real.pi) / (1 - θ) ≤ 1 := by
    rw [div_le_one h1θ, div_le_iff₀ Real.pi_pos,
      show Real.pi * θ = Real.pi - Real.pi * (1 - θ) by ring, Real.sin_pi_sub]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * (1 - θ))]
  have hω_pow : |ω| * |ω| ^ (θ - 1) = |ω| ^ θ := by
    rw [show θ - 1 = θ + (-1) by ring, Real.rpow_add hω_pos, Real.rpow_neg_one]
    field_simp [hω_pos.ne']
  calc (Real.sin (Real.pi * θ) / Real.pi) *
          ‖(∫ s in Ioc 0 |ω|,
              (s ^ (θ - 1) : ℝ) • (A.resolvent z ∘L (S.opP hS ∘L S.resolventP hS s))) +
            ∫ s in Ioi |ω|,
              (s ^ (θ - 1) : ℝ) • (A.resolvent z ∘L (S.opP hS ∘L S.resolventP hS s))‖
      ≤ ((Real.sin (Real.pi * θ) / Real.pi) / θ) * ((2 + M) * ‖A.resolvent z‖ * |ω| ^ θ) +
          ((Real.sin (Real.pi * θ) / Real.pi) / (1 - θ)) *
            ((1 + M) * (|ω| * ‖A.resolvent z‖ + M) * |ω| ^ (θ - 1)) :=
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2))
          hsin_pos.le).trans_eq (by ring)
    _ ≤ 1 * ((2 + M) * ‖A.resolvent z‖ * |ω| ^ θ) +
          1 * ((1 + M) * (|ω| * ‖A.resolvent z‖ + M) * |ω| ^ (θ - 1)) := by gcongr
    _ = (3 + 2 * M) * |ω| ^ θ * ‖A.resolvent z‖ + (1 + M) * M * |ω| ^ (θ - 1) := by
          linear_combination (1 + M) * ‖A.resolvent z‖ * hω_pow

omit [CompleteSpace X] in
/-- Iterated remainder bound for `R(iω, A) ∘ P^n` on `{ω : ℝ | 0 < |ω| ≤ 1}`. -/
private lemma norm_resolvent_imag_comp_opP_pow_sub_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h1 : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (n : ℕ) :
    ∃ Dn > 0, ∀ {ω : ℝ}, 0 < |ω| → |ω| ≤ 1 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L (S.opP hS ^ n) -
        ((-(((ω : ℂ) * I)) / (1 - (ω : ℂ) * I)) ^ n) •
          LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ Dn := by
  set A := S.complexGenerator hS
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [one_def]⟩
  | succ m ih =>
    obtain ⟨Dm, hDm_pos, hDm⟩ := ih
    refine ⟨Dm + ‖A.resolvent 1 ∘L (S.opP hS ^ m)‖, by positivity, fun {ω} hω_pos hω1 ↦ ?_⟩
    set z : ℂ := (ω : ℂ) * I; set c : ℂ := -z / (1 - z)
    have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
    have hz1 : z ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
    have hP_succ : S.opP hS ^ (m + 1) = S.opP hS ∘L (S.opP hS ^ m) := by rw [pow_succ', mul_def]
    have hdiff : A.resolvent z ∘L (S.opP hS ^ (m + 1)) - (c ^ (m + 1)) • A.resolvent z =
        c • (A.resolvent z ∘L (S.opP hS ^ m) - (c ^ m) • A.resolvent z) +
          (1 - z)⁻¹ • (A.resolvent 1 ∘L (S.opP hS ^ m)) := by
      rw [hP_succ, ← comp_assoc, S.resolvent_comp_opP_eq hS h1 (h_imag ω hω_ne) hz1,
        add_comp, smul_comp, smul_comp, pow_succ']; module
    have h1z_ge : (1 : ℝ) ≤ ‖(1 : ℂ) - z‖ := norm_one_sub_mul_I_ge_one ω
    have hc_le1 : ‖c‖ ≤ 1 := by
      rw [show ‖c‖ = |ω| / ‖(1 : ℂ) - z‖ by simp [c, z]]
      exact (div_le_self hω_pos.le h1z_ge).trans hω1
    have hinv_le1 : ‖((1 : ℂ) - z)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact (inv_le_one₀ (by linarith)).mpr h1z_ge
    refine (hdiff ▸ norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
    exact (add_le_add (mul_le_mul hc_le1 (hDm hω_pos hω1) (norm_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg _))).trans_eq (by ring)

omit [CompleteSpace X] in
/-- Iterated remainder bound for `R(iω, A) ∘ R(1, A)^n` on `{ω : ℝ | ω ≠ 0}`. -/
private lemma norm_resolvent_imag_comp_resolvent_one_pow_sub_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h1 : (1 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (n : ℕ) :
    ∃ Dn > 0, ∀ {ω : ℝ}, ω ≠ 0 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L
          (LinearPMap.resolvent (S.complexGenerator hS) 1 ^ n) -
        (((1 - (ω : ℂ) * I)⁻¹) ^ n) •
          LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ Dn := by
  set A := S.complexGenerator hS; set R1 := A.resolvent 1
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun _ ↦ by simp [one_def]⟩
  | succ m ih =>
    obtain ⟨Dm, hDm_pos, hDm⟩ := ih
    refine ⟨Dm + ‖R1 ^ (m + 1)‖, by positivity, fun {ω} hω ↦ ?_⟩
    set z : ℂ := (ω : ℂ) * I; have h1z_ge : (1 : ℝ) ≤ ‖(1 : ℂ) - z‖ := norm_one_sub_mul_I_ge_one ω
    have h1z_ne : (1 : ℂ) - z ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1z_ge; linarith
    have hprod : A.resolvent z ∘L R1 = (1 - z)⁻¹ • (A.resolvent z - R1) := by
      rw [LinearPMap.resolvent_sub_resolvent (h_imag ω hω) h1, smul_smul,
        inv_mul_cancel₀ h1z_ne, one_smul]
    have hR_succ : R1 ^ (m + 1) = R1 ∘L (R1 ^ m) := by rw [pow_succ', mul_def]
    have hdiff : A.resolvent z ∘L (R1 ^ (m + 1)) - (((1 - z)⁻¹) ^ (m + 1)) • A.resolvent z =
        (1 - z)⁻¹ • ((A.resolvent z ∘L (R1 ^ m) - (((1 - z)⁻¹) ^ m) • A.resolvent z) -
          R1 ^ (m + 1)) := by
      rw [hR_succ, ← comp_assoc, hprod, smul_comp, sub_comp, ← hR_succ, pow_succ']; module
    rw [hdiff, norm_smul]
    exact (mul_le_mul (by rw [norm_inv]; exact (inv_le_one₀ (by linarith)).mpr h1z_ge)
      ((norm_sub_le _ _).trans (add_le_add (hDm hω) le_rfl)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

/-- Low-frequency uniform bound on `R(iω, A) ∘ P^d` for `0 < |ω| ≤ 1` and `1 ≤ d`. -/
private lemma norm_resolvent_imag_comp_opPPow_low_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M K₀ d : ℝ} (hb : S.HasGrowthBound 0 M) (hd : 1 ≤ d)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlow : ∀ {ω : ℝ}, 0 < |ω| → |ω| ≤ 1 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-d)) :
    ∃ B > 0, ∀ {ω : ℝ}, 0 < |ω| → |ω| ≤ 1 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L S.opPPow hS d‖ ≤ B := by
  set A := S.complexGenerator hS
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  set K₀' : ℝ := max K₀ 1; have hK₀'_pos : 0 < K₀' := zero_lt_one.trans_le (le_max_right K₀ 1)
  have hlow' : ∀ {ω : ℝ}, 0 < |ω| → |ω| ≤ 1 → ‖A.resolvent ((ω : ℂ) * I)‖ ≤ K₀' * |ω| ^ (-d) :=
    fun hω_pos hω1 ↦
      (hlow hω_pos hω1).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (by positivity))
  set n : ℕ := ⌊d⌋₊; set θ : ℝ := d - (n : ℝ)
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hd_pos.le)
  have hθ_lt : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one d)
  obtain ⟨Dn, hDn_pos, hDn⟩ := norm_resolvent_imag_comp_opP_pow_sub_le hS h1_mem h_imag n
  have hcn_le : ∀ {ω : ℝ}, 0 < |ω| →
      ‖(-((ω : ℂ) * I) / (1 - (ω : ℂ) * I)) ^ n‖ ≤ |ω| ^ (n : ℝ) := fun {ω} hω_pos ↦ by
    rw [norm_pow, norm_div, norm_neg, show ‖(ω : ℂ) * I‖ = |ω| by simp, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (div_le_self hω_pos.le (norm_one_sub_mul_I_ge_one ω)) n
  by_cases hθ : θ = 0
  · refine ⟨Dn + K₀', by positivity, fun {ω} hω_pos hω1 ↦ ?_⟩
    set z : ℂ := (ω : ℂ) * I; set c : ℂ := -z / (1 - z); have hdn : d = (n : ℝ) := sub_eq_zero.mp hθ
    rw [hdn, S.opPPow_natCast hS n, ← sub_add_cancel (A.resolvent z ∘L (S.opP hS ^ n))
      ((c ^ n) • A.resolvent z)]
    refine (norm_add_le _ _).trans (add_le_add (hDn hω_pos hω1) ?_); rw [norm_smul]
    calc ‖c ^ n‖ * ‖A.resolvent z‖ ≤ |ω| ^ (n : ℝ) * (K₀' * |ω| ^ (-d)) :=
          mul_le_mul (hcn_le hω_pos) (hlow' hω_pos hω1) (norm_nonneg _) (by positivity)
      _ = K₀' * (|ω| ^ d * |ω| ^ (-d)) := by rw [← hdn]; ring
      _ = K₀' := by rw [← Real.rpow_add hω_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  · have hθ0 : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm hθ)
    refine ⟨Dn * ‖S.opPPowFrac hS θ‖ + (3 + 2 * M) * K₀' + (1 + M) * M, by positivity,
      fun {ω} hω_pos hω1 ↦ ?_⟩
    set z : ℂ := (ω : ℂ) * I; set c : ℂ := -z / (1 - z); have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
    have hop_eq : S.opPPow hS d = (S.opP hS ^ n) ∘L S.opPPowFrac hS θ := by
      simp [opPPow_def, not_lt.mpr hd_pos.le, hθ, n, θ]
    set Q := A.resolvent z ∘L (S.opP hS ^ n) - (c ^ n) • A.resolvent z
    rw [show A.resolvent z ∘L S.opPPow hS d =
        Q ∘L S.opPPowFrac hS θ + (c ^ n) • (A.resolvent z ∘L S.opPPowFrac hS θ) by
      rw [hop_eq, ← comp_assoc]; dsimp only [Q]; rw [sub_comp, smul_comp, sub_add_cancel]]
    have h1 : ‖Q ∘L S.opPPowFrac hS θ‖ ≤ Dn * ‖S.opPPowFrac hS θ‖ :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hDn hω_pos hω1) (norm_nonneg _))
    have hpow_d : |ω| ^ (n : ℝ) * |ω| ^ θ = |ω| ^ d := by
      rw [← Real.rpow_add hω_pos]; congr 1; dsimp [θ]; ring
    have hpow_dm1 : |ω| ^ (n : ℝ) * |ω| ^ (θ - 1) ≤ 1 := by
      rw [← Real.rpow_add hω_pos, show (n : ℝ) + (θ - 1) = d - 1 by dsimp [θ]; ring]
      exact Real.rpow_le_one hω_pos.le hω1 (sub_nonneg.mpr hd)
    have h2 : ‖(c ^ n) • (A.resolvent z ∘L S.opPPowFrac hS θ)‖ ≤
        (3 + 2 * M) * K₀' + (1 + M) * M := by
      rw [norm_smul]
      calc ‖c ^ n‖ * ‖A.resolvent z ∘L S.opPPowFrac hS θ‖
          ≤ |ω| ^ (n : ℝ) * ((3 + 2 * M) * |ω| ^ θ * ‖A.resolvent z‖ +
              (1 + M) * M * |ω| ^ (θ - 1)) := mul_le_mul (hcn_le hω_pos)
            (norm_resolvent_imag_comp_opPPowFrac_le hS hb hθ0 hθ_lt hω_ne (h_imag ω hω_ne))
            (norm_nonneg _) (by positivity)
        _ = (3 + 2 * M) * (|ω| ^ (n : ℝ) * |ω| ^ θ) * ‖A.resolvent z‖ +
              (1 + M) * M * (|ω| ^ (n : ℝ) * |ω| ^ (θ - 1)) := by ring
        _ ≤ (3 + 2 * M) * |ω| ^ d * (K₀' * |ω| ^ (-d)) + (1 + M) * M * 1 := by
            rw [hpow_d]; exact add_le_add
              (mul_le_mul_of_nonneg_left (hlow' hω_pos hω1) (by positivity))
              (mul_le_mul_of_nonneg_left hpow_dm1 (by positivity))
        _ = (3 + 2 * M) * K₀' * (|ω| ^ d * |ω| ^ (-d)) + (1 + M) * M := by ring
        _ = (3 + 2 * M) * K₀' + (1 + M) * M := by
            rw [← Real.rpow_add hω_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (le_of_eq (by ring))

/-- High-frequency uniform bound on `R(iω, A) ∘ (I - A)^{-d}` for `1 ≤ |ω|` and `1 ≤ d`. -/
private lemma norm_resolvent_imag_comp_shiftedNegPow_high_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M K₁ d : ℝ} (hb : S.HasGrowthBound 0 M) (hd : 1 ≤ d)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hhigh : ∀ {ω : ℝ}, 1 ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ d) :
    ∃ B > 0, ∀ {ω : ℝ}, 1 ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L
        (S.expShift 1).negPow (hS.expShift 1) d‖ ≤ B := by
  set A := S.complexGenerator hS; set S₁ := S.expShift 1; set hS₁ := hS.expShift 1
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  obtain ⟨hb₁, h0₁⟩ := expShift_one_growthBound_and_zero hS hb
  have hR0_eq : (S₁.complexGenerator hS₁).resolvent 0 = A.resolvent 1 := by
    have h := (S.resolvent_expShift_one_eq hS h1_mem).2; simpa using h
  set K₁' : ℝ := max K₁ 1; have hK₁'_pos : 0 < K₁' := zero_lt_one.trans_le (le_max_right K₁ 1)
  have hhigh' : ∀ {ω : ℝ}, 1 ≤ |ω| → ‖A.resolvent ((ω : ℂ) * I)‖ ≤ K₁' * |ω| ^ d := fun hω1 ↦
    (hhigh hω1).trans (mul_le_mul_of_nonneg_right (le_max_left K₁ 1) (by positivity))
  set n : ℕ := ⌊d⌋₊; set θ : ℝ := d - (n : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hd_pos.le)
  have hθ1 : θ ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one d)).le
  have hneg_decomp : S₁.negPow hS₁ d = (A.resolvent 1 ^ n) ∘L S₁.negPow hS₁ θ := by
    rw [show d = (n : ℝ) + θ by dsimp [θ]; ring,
      ← S₁.negPow_add hS₁ hb₁ h0₁ (Nat.cast_nonneg n) hθ0, S₁.negPow_natCast hS₁ n, hR0_eq]
  obtain ⟨Dn, hDn_pos, hDn⟩ := norm_resolvent_imag_comp_resolvent_one_pow_sub_le hS h1_mem h_imag n
  obtain ⟨Cθ, hCθ_pos, hCθ⟩ := S₁.norm_resolvent_comp_negPow_le hS₁ hb₁ h0₁ hθ0 hθ1
  refine ⟨Dn * ‖S₁.negPow hS₁ θ‖ + Cθ * (1 + K₁'), by positivity, fun {ω} hω1 ↦ ?_⟩
  have hω_pos : 0 < |ω| := zero_lt_one.trans_le hω1; have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  set z : ℂ := (ω : ℂ) * I
  obtain ⟨hz₁_mem, hz₁_eq⟩ := S.resolvent_expShift_one_eq hS (h_imag ω hω_ne)
  have hz₁_im : (z - 1).im = ω := by simp [z]
  set Q := A.resolvent z ∘L (A.resolvent 1 ^ n) - (((1 - z)⁻¹) ^ n) • A.resolvent z
  rw [show A.resolvent z ∘L S₁.negPow hS₁ d =
      Q ∘L S₁.negPow hS₁ θ + (((1 - z)⁻¹) ^ n) • (A.resolvent z ∘L S₁.negPow hS₁ θ) by
    rw [hneg_decomp, ← comp_assoc]; dsimp only [Q]; rw [sub_comp, smul_comp, sub_add_cancel]]
  have h1 : ‖Q ∘L S₁.negPow hS₁ θ‖ ≤ Dn * ‖S₁.negPow hS₁ θ‖ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hDn hω_ne) (norm_nonneg _))
  have hinvn : ‖((1 - z)⁻¹) ^ n‖ ≤ |ω| ^ (-(n : ℝ)) := by
    rw [norm_pow, norm_inv, show |ω| ^ (-(n : ℝ)) = (|ω|⁻¹) ^ n by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hω_pos.le, neg_one_mul]]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hω_pos (norm_one_sub_mul_I_ge_abs ω)) n
  have hθ_bd : ‖A.resolvent z ∘L S₁.negPow hS₁ θ‖ ≤ Cθ * |ω| ^ (-θ) * (1 + ‖A.resolvent z‖) := by
    have h := hCθ hz₁_mem (by rw [hz₁_im]; exact hω_ne); rwa [hz₁_eq, hz₁_im] at h
  have hpow_prod : |ω| ^ (-(n : ℝ)) * |ω| ^ (-θ) = |ω| ^ (-d) := by
    rw [← Real.rpow_add hω_pos]; congr 1; dsimp [θ]; ring
  have hω_negd_le1 : |ω| ^ (-d) ≤ 1 := by
    rw [← Real.rpow_zero |ω|]; exact Real.rpow_le_rpow_of_exponent_le hω1 (by linarith)
  have h2 : ‖(((1 - z)⁻¹) ^ n) • (A.resolvent z ∘L S₁.negPow hS₁ θ)‖ ≤ Cθ * (1 + K₁') := by
    rw [norm_smul]
    calc ‖((1 - z)⁻¹) ^ n‖ * ‖A.resolvent z ∘L S₁.negPow hS₁ θ‖
        ≤ |ω| ^ (-(n : ℝ)) * (Cθ * |ω| ^ (-θ) * (1 + ‖A.resolvent z‖)) :=
          mul_le_mul hinvn hθ_bd (norm_nonneg _) (by positivity)
      _ = Cθ * |ω| ^ (-d) * (1 + ‖A.resolvent z‖) := by rw [← hpow_prod]; ring
      _ ≤ Cθ * |ω| ^ (-d) * (1 + K₁' * |ω| ^ d) := by gcongr; exact hhigh' hω1
      _ = Cθ * (|ω| ^ (-d) + K₁' * (|ω| ^ (-d) * |ω| ^ d)) := by ring
      _ = Cθ * (|ω| ^ (-d) + K₁') := by
          rw [← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ Cθ * (1 + K₁') := by gcongr
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Uniform imaginary-axis bound for `R(iω, A) ∘ P^d ∘ (I - A)^{-d}`**:
if `S` is a uniformly bounded complex-linear `C₀`-semigroup on a complex Banach space `X` with
`iℝ \ {0} ⊆ ρ(A)`, `‖R(iω, A)‖ ≤ K₀ |ω|^{-β}` (`0 < |ω| ≤ 1`, `β ≥ 1`), and
`‖R(iω, A)‖ ≤ K₁ |ω|^γ` (`1 ≤ |ω|`), then setting `d = max β γ`, there exists `B > 0` such that
`‖R(iω, A) ∘L (P^d ∘L (I - A)^{-d})‖ ≤ B` for every `ω ≠ 0`. -/
theorem norm_resolvent_imag_comp_opPPow_comp_shiftedNegPow_le (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M β γ K₀ K₁ : ℝ} (hb : S.HasGrowthBound 0 M) (hβ : 1 ≤ β)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlow : ∀ ω : ℝ, 0 < |ω| → |ω| ≤ 1 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∀ ω : ℝ, 1 ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ) :
    ∃ B > 0, ∀ ω : ℝ, ω ≠ 0 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L
        (S.opPPow hS (max β γ) ∘L (S.expShift 1).negPow (hS.expShift 1) (max β γ))‖ ≤ B := by
  set d : ℝ := max β γ; have hd : 1 ≤ d := hβ.trans (le_max_left β γ)
  have hlow_d : ∀ {ω : ℝ}, 0 < |ω| → |ω| ≤ 1 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ max K₀ 0 * |ω| ^ (-d) :=
    fun hω_pos hω1 ↦ (hlow _ hω_pos hω1).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (by positivity)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hω_pos hω1 (neg_le_neg (le_max_left β γ)))
          (le_max_right K₀ 0))
  have hhigh_d : ∀ {ω : ℝ}, 1 ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ max K₁ 0 * |ω| ^ d :=
    fun hω1 ↦ (hhigh _ hω1).trans <|
      (mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hω1 (le_max_right β γ))
          (le_max_right K₁ 0))
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := norm_resolvent_imag_comp_opPPow_low_le hS hb hd h_imag hlow_d
  obtain ⟨B₂, hB₂_pos, hB₂⟩ :=
    norm_resolvent_imag_comp_shiftedNegPow_high_le hS hb hd h_imag hhigh_d
  set B : ℝ := max (B₁ * ‖(S.expShift 1).negPow (hS.expShift 1) d‖ + 1)
    (B₂ * ‖S.opPPow hS d‖ + 1)
  refine ⟨B, by positivity, fun ω hω ↦ ?_⟩
  by_cases hω1 : |ω| ≤ 1
  · rw [← comp_assoc]
    exact ((opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB₁ (abs_pos.mpr hω) hω1) (norm_nonneg _))).trans
      ((by linarith : _ ≤ B₁ * ‖(S.expShift 1).negPow (hS.expShift 1) d‖ + 1).trans
        (le_max_left _ _))
  · push Not at hω1
    rw [S.opPPow_comp_shiftedNegPow_comm hS hb d d, ← comp_assoc]
    exact ((opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB₂ hω1.le) (norm_nonneg _))).trans
      ((by linarith : _ ≤ B₂ * ‖S.opPPow hS d‖ + 1).trans (le_max_right _ _))

end ImagResolventBound

/-! ### Section 3: Cutoff Bochner–Plancherel decay for `S(t) (P^d ∘ (I - A)^{-d})` -/

section CutoffPlancherel

private lemma intervalIntegrable_exp_mul_I_smul_orbit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X} {T : ℝ}
    (hT : 0 < T) (z : ℂ) {p : ℝ → ℝ} (hp : Continuous p) (u : X) :
    IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • (p t • S.realOperator t u)) volume 0 T := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
  exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by fun_prop).continuousOn.smul
    (hp.continuousOn.smul ((S.realOperator_continuousOn_Ici u).mono fun _ ht ↦ ht.1))

/-- Cutoff integration-by-parts identity on `[0, T]` (`T > 0`) for any `x ∈ D(A)` and `ω : ℝ`
with `iω ∈ ρ(A)`. -/
private lemma cutoff_bochner_resolvent_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {T : ℝ} (hT : 0 < T) {ω : ℝ}
    (hω : (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (x : (S.complexGenerator hS).domain) :
    ∫ t in (0 : ℝ)..T,
        Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (x : X)) =
      LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)
        (∫ t in (0 : ℝ)..T,
          Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) := by
  let A := S.complexGenerator hS; let z : ℂ := (ω : ℂ) * I; let Ax : X := A x
  have hx_dom : (x : X) ∈ S.domain := by
    rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]; exact x.property
  let f : ℝ → X := fun t ↦
    (Complex.exp (-(z * (t : ℂ))) * ((t * (T - t) : ℝ) : ℂ)) • S.realOperator t (x : X)
  let f' : ℝ → X := fun t ↦ Complex.exp (-(z * (t : ℂ))) •
    (((T - 2 * t) • S.realOperator t (x : X)) +
      ((t * (T - t)) • S.realOperator t (Ax - z • (x : X))))
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) * ((t * (T - t) : ℝ) : ℂ) by
      fun_prop).continuousOn.smul ((S.realOperator_continuousOn_Ici (x : X)).mono fun _ ht ↦ ht.1)
  have hf'_cont : ContinuousOn f' (Icc 0 T) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (T - 2 * t) • S.realOperator t (x : X)) (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
        ((S.realOperator_continuousOn_Ici (x : X)).mono fun _ ht ↦ ht.1)
    have h2 : ContinuousOn
        (fun t : ℝ ↦ (t * (T - t)) • S.realOperator t (Ax - z • (x : X))) (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
    exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by fun_prop).continuousOn.smul
      (h1.add h2)
  have hf_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ))))
        (-z * Complex.exp (-(z * (t : ℂ)))) t := ((Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp t
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).fun_neg).congr_deriv (by dsimp; ring)
    have hpoly : HasDerivAt (fun u : ℝ ↦ ((u * (T - u) : ℝ) : ℂ)) ((T - 2 * t : ℝ) : ℂ) t :=
      (HasDerivAt.ofReal_comp
        ((hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t)))).congr_deriv
        (by dsimp; push_cast; ring)
    have horbit : HasDerivAt (fun u : ℝ ↦ S.realOperator u (x : X)) (S.realOperator t Ax) t := by
      have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨(x : X), hx_dom⟩ ht.1.le).hasDerivAt
        (Ici_mem_nhds ht.1)
      have hgen : S.generator ⟨S.realOperator t (x : X), by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx_dom⟩ =
          S.realOperator t Ax := by
        rw [S.realOperator_generator_map ⟨(x : X), hx_dom⟩]
        exact congrArg (S.realOperator t) (S.complexGenerator_apply hS x).symm
      rwa [hgen] at h1
    refine ((hexp.mul hpoly).smul horbit).congr_deriv ?_; dsimp only [f', Pi.mul_apply]
    rw [← Complex.coe_smul (T - 2 * t), ← Complex.coe_smul (t * (T - t)),
      map_sub, hS.realOperator_map_smul, smul_add, smul_sub]; module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hf_cont hf_deriv
    (by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT.le])
  rw [show f 0 = 0 by simp [f], show f T = 0 by simp [f], sub_zero] at hftc
  have hi1 := intervalIntegrable_exp_mul_I_smul_orbit (S := S) hT z
    (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t) (x : X)
  have hi2 := intervalIntegrable_exp_mul_I_smul_orbit (S := S) hT z
    (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)) (Ax - z • (x : X))
  have hsplit : ∫ t in (0 : ℝ)..T, f' t =
      (∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) +
      ∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) •
        ((t * (T - t)) • S.realOperator t (Ax - z • (x : X))) := by
    simp_rw [show ∀ t, f' t =
      Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X)) +
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X)))
      from fun t ↦ smul_add _ _ _]
    exact intervalIntegral.integral_add hi1 hi2
  rw [hsplit] at hftc
  have hftc_neg : (∫ t in (0 : ℝ)..T,
      Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X)))) =
      -(∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) :=
    eq_neg_of_add_eq_zero_right hftc
  have hgoal_rhs : (A.resolvent z) (∫ t in (0 : ℝ)..T,
      Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) =
      ∫ t in (0 : ℝ)..T, Complex.exp (-(z * (t : ℂ))) •
        ((t * (T - t)) • S.realOperator t (x : X)) := by
    let RzR : X →L[ℝ] X := (A.resolvent z).restrictScalars ℝ; change RzR _ = _
    rw [← neg_neg (∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))),
      map_neg, ← hftc_neg, ← map_neg RzR, ← intervalIntegral.integral_neg]
    change RzR (∫ t in (0 : ℝ)..T, (-fun t : ℝ ↦
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X)))) t) = _
    rw [← RzR.intervalIntegral_comp_comm hi2.neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [RzR, A, z, Ax, Pi.neg_apply]
    rw [coe_restrictScalars', map_neg, map_smul, ← Complex.coe_smul (t * (T - t)),
      ← Complex.coe_smul (t * (T - t)), map_smul, ← S.realOperator_resolvent_comm hS hω t,
      ← smul_neg, ← smul_neg, ← map_neg (S.realOperator t),
      ← map_neg ((S.complexGenerator hS).resolvent _), neg_sub,
      LinearPMap.resolvent_smul_sub_apply hω x]
  exact hgoal_rhs.symm

private lemma memLp_two_indicator_Ioo {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    {g : ℝ → H} (hg : ContinuousOn g (Icc 0 T)) :
    Integrable (Set.indicator (Ioo 0 T) g) volume ∧ MemLp (Set.indicator (Ioo 0 T) g) 2 volume := by
  have hint : Integrable (Set.indicator (Ioo 0 T) g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_⟩
  have hsq : (fun t : ℝ ↦ ‖Set.indicator (Ioo 0 T) g t‖ ^ 2) =
      Set.indicator (Ioo 0 T) (fun t ↦ ‖g t‖ ^ 2) := by
    ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rw [hsq, integrable_indicator_iff measurableSet_Ioo]
  exact ((continuous_norm.comp_continuousOn hg).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integral_cutoff_G_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {S : StronglyContinuousSemigroup H} {M T : ℝ} (hb : S.HasGrowthBound 0 M)
    (hT : 0 < T) (y : H) :
    ∫ t : ℝ, ‖Set.indicator (Ioo 0 T) (fun t ↦ (T - 2 * t) • S.realOperator t y) t‖ ^ 2 ≤
      M ^ 2 * T ^ 3 * ‖y‖ ^ 2 := by
  let G_raw : ℝ → H := fun t ↦ (T - 2 * t) • S.realOperator t y
  have hG_cont : ContinuousOn G_raw (Icc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
      ((S.realOperator_continuousOn_Ici y).mono fun _ ht ↦ ht.1)
  have hind_sq : (fun t : ℝ ↦ ‖Set.indicator (Ioo 0 T) G_raw t‖ ^ 2) =
      Set.indicator (Ioo 0 T) (fun t ↦ ‖G_raw t‖ ^ 2) := by
    ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rw [hind_sq, integral_indicator measurableSet_Ioo]
  refine (setIntegral_mono_on
    (((continuous_norm.comp_continuousOn hG_cont).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
    (integrableOn_const (C := M ^ 2 * T ^ 2 * ‖y‖ ^ 2) measure_Ioo_lt_top.ne)
    measurableSet_Ioo fun t ht ↦ ?_).trans ?_
  · dsimp only [G_raw, Pi.pow_apply, Function.comp_apply]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hT2 : (T - 2 * t) ^ 2 ≤ T ^ 2 := by nlinarith [ht.1, ht.2]
    have hgb := hb.bound t ht.1.le; rw [zero_mul, Real.exp_zero, mul_one] at hgb
    have hSy : ‖S.realOperator t y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _)
      ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))) 2).trans_eq
      (mul_pow _ _ 2)
    exact (mul_le_mul hT2 hSy (sq_nonneg _) (sq_nonneg T)).trans_eq (by ring)
  · rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul]
    exact le_of_eq (by ring)

private lemma integral_cutoff_F_sq_ge {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {S : StronglyContinuousSemigroup H} {M T : ℝ} (hb : S.HasGrowthBound 0 M)
    (hT : 0 < T) (v : H) :
    (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) v‖ ^ 2 ≤
      ∫ t : ℝ, ‖Set.indicator (Ioo 0 T) (fun t ↦ (t * (T - t)) • S.realOperator t v) t‖ ^ 2 := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  let F_raw : ℝ → H := fun t ↦ (t * (T - t)) • S.realOperator t v
  have hF_cont : ContinuousOn F_raw (Icc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
      ((S.realOperator_continuousOn_Ici v).mono fun _ ht ↦ ht.1)
  have hind_sq : (fun t : ℝ ↦ ‖Set.indicator (Ioo 0 T) F_raw t‖ ^ 2) =
      Set.indicator (Ioo 0 T) (fun t ↦ ‖F_raw t‖ ^ 2) := by
    ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rw [hind_sq, integral_indicator measurableSet_Ioo]
  have hsub_mid : Ioo (T / 4) (3 * T / 4) ⊆ Ioo 0 T := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_F_sq : IntegrableOn (fun t : ℝ ↦ ‖F_raw t‖ ^ 2) (Ioo 0 T) :=
    ((continuous_norm.comp_continuousOn hF_cont).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  refine le_trans ?_ (setIntegral_mono_set hint_F_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_mid))
  set c₀ : ℝ := (T ^ 4 / (256 * M ^ 2)) * ‖S.realOperator (3 * T / 4) v‖ ^ 2
  have hconst_le : (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) v‖ ^ 2 ≤
      ∫ _ in Ioo (T / 4) (3 * T / 4), c₀ := by
    rw [setIntegral_const, Real.volume_real_Ioo, show 3 * T / 4 - T / 4 = T / 2 by ring,
      max_eq_left (by positivity), smul_eq_mul]; dsimp only [c₀]; ring_nf; exact le_rfl
  refine hconst_le.trans (setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (hint_F_sq.mono_set hsub_mid) measurableSet_Ioo fun t ht ↦ ?_)
  dsimp only [F_raw, c₀]; have ht_pos : 0 ≤ t := by linarith [ht.1]
  have hrem_nn : 0 ≤ 3 * T / 4 - t := by linarith [ht.2]
  have hstep_S : S.realOperator (3 * T / 4) v =
      S.realOperator (3 * T / 4 - t) (S.realOperator t v) := by
    rw [← comp_apply, ← S.realOperator_add _ _ hrem_nn ht_pos, sub_add_cancel]
  have hgb_rem := hb.bound (3 * T / 4 - t) hrem_nn; rw [zero_mul, Real.exp_zero, mul_one] at hgb_rem
  have hsq_S : ‖S.realOperator (3 * T / 4) v‖ ^ 2 / M ^ 2 ≤ ‖S.realOperator t v‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hnorm_S : ‖S.realOperator (3 * T / 4) v‖ ≤ M * ‖S.realOperator t v‖ := by
      rw [hstep_S]; exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgb_rem (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_S 2).trans_eq (by ring)
  have hφ_sq : T ^ 4 / 256 ≤ (t * (T - t)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity)
      (by nlinarith [ht.1, ht.2] : T ^ 2 / 16 ≤ t * (T - t)) 2
    linarith [show (T ^ 2 / 16) ^ 2 = T ^ 4 / 256 by ring]
  rw [norm_smul, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2]), mul_pow]
  exact (mul_le_mul hφ_sq hsq_S (by positivity) (sq_nonneg _)).trans_eq' (by ring)

/-- Domain estimate at time `3T / 4` via the cutoff Bochner–Plancherel identity. -/
private lemma norm_realOperator_three_fourths_opPPow_shiftedNegPow_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear) {M B d T : ℝ}
    (hb : S.HasGrowthBound 0 M) (hB : 0 < B) (hT : 0 < T)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hcomp_bound : ∀ ω : ℝ, ω ≠ 0 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L
        (S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d)‖ ≤ B)
    (y : (S.complexGenerator hS).domain) :
    ‖S.realOperator (3 * T / 4)
        ((S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d) (y : H))‖ ≤
      (32 * M ^ 2 * B / T) * ‖(y : H)‖ := by
  let A := S.complexGenerator hS; let J := S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  obtain ⟨hb₁, h0₁⟩ := expShift_one_growthBound_and_zero hS hb
  have hJ_res1 : A.resolvent 1 ∘L J = J ∘L A.resolvent 1 := by
    have hR0_eq :
        ((S.expShift 1).complexGenerator (hS.expShift 1)).resolvent 0 = A.resolvent 1 := by
      have h := (S.resolvent_expShift_one_eq hS h1_mem).2; simpa using h
    dsimp only [J]
    rw [← comp_assoc, S.resolvent_opPPow_comm hS hb h1_mem d, comp_assoc, ← hR0_eq,
      (S.expShift 1).resolvent_negPow_comm (hS.expShift 1) hb₁ h0₁ h0₁ d, hR0_eq, ← comp_assoc]
  let w : H := (y : H) - A y
  have hy_eq : A.resolvent 1 w = (y : H) := by
    simpa [A, w] using LinearPMap.resolvent_smul_sub_apply h1_mem y
  have hJy_eq : J (y : H) = A.resolvent 1 (J w) := by
    rw [← hy_eq]; exact (congrArg (· w) hJ_res1).symm
  let xJ : A.domain := ⟨J (y : H), hJy_eq ▸ LinearPMap.resolvent_mem_domain h1_mem (J w)⟩
  let F_raw : ℝ → H := fun t ↦ (t * (T - t)) • S.realOperator t (J (y : H))
  let G_raw : ℝ → H := fun t ↦ (T - 2 * t) • S.realOperator t (y : H)
  have hF_cont : ContinuousOn F_raw (Icc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
      ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
  have hG_cont : ContinuousOn G_raw (Icc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
      ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
  obtain ⟨hF_int, hF_l2⟩ := memLp_two_indicator_Ioo hF_cont
  obtain ⟨hG_int, hG_l2⟩ := memLp_two_indicator_Ioo hG_cont
  have hbf_rel : ∀ ω : ℝ, ω ≠ 0 → bochnerFourier (Set.indicator (Ioo 0 T) F_raw) ω =
      (A.resolvent ((ω : ℂ) * I) ∘L J) (bochnerFourier (Set.indicator (Ioo 0 T) G_raw) ω) :=
    fun ω hω ↦ by
      rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one,
        comp_apply, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]; congr 1
      have hind_int : ∀ (raw : ℝ → H),
          (∫ t : ℝ, Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • Set.indicator (Ioo 0 T) raw t) =
            ∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • raw t := fun raw ↦ by
        have hind : (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) •
              Set.indicator (Ioo 0 T) raw t) =
            Set.indicator (Ioo 0 T) (fun t ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • raw t) := by
          ext t; by_cases ht : t ∈ Ioo 0 T
          · simp only [Set.indicator_of_mem ht, RCLike.inner_apply, conj_trivial]
            congr 2; push_cast; ring
          · simp [ht]
        rw [hind, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hT.le,
          integral_Ioc_eq_integral_Ioo]
      rw [hind_int F_raw, hind_int G_raw, cutoff_bochner_resolvent_eq hS hT (h_imag ω hω) xJ]
      congr 1; let JR : H →L[ℝ] H := J.restrictScalars ℝ
      have hGi := intervalIntegrable_exp_mul_I_smul_orbit (S := S) hT ((ω : ℂ) * I)
        (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t) (y : H)
      change _ = JR _; rw [← JR.intervalIntegral_comp_comm hGi]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [JR, G_raw, xJ, J]
      rw [coe_restrictScalars', comp_apply, S.realOperator_opPPow_comm hS hb d t,
        S.realOperator_shiftedNegPow_comm hS hb d t (y : H), ← Complex.coe_smul (T - 2 * t),
        smul_smul, ← comp_apply, ← map_smul, ← Complex.coe_smul (T - 2 * t), smul_smul]
  have hF_le_G : ∫ t : ℝ, ‖Set.indicator (Ioo 0 T) F_raw t‖ ^ 2 ≤
      B ^ 2 * ∫ t : ℝ, ‖Set.indicator (Ioo 0 T) G_raw t‖ ^ 2 := by
    rw [← hF_int.integral_norm_sq_bochnerFourier_eq hF_l2,
      ← hG_int.integral_norm_sq_bochnerFourier_eq hG_l2, ← integral_const_mul]
    have hbfF_l2 := hF_int.memLp_bochnerFourier_two hF_l2
    have hbfG_l2 := hG_int.memLp_bochnerFourier_two hG_l2
    refine integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hbfF_l2.aestronglyMeasurable).mp hbfF_l2)
      (((memLp_two_iff_integrable_sq_norm hbfG_l2.aestronglyMeasurable).mp hbfG_l2).const_mul _) ?_
    filter_upwards [ae_iff.mpr (show volume ({ω : ℝ | ¬ ω ≠ 0}) = 0 by simp)] with ω hω
    rw [hbf_rel ω hω]
    have hle := ((A.resolvent ((ω : ℂ) * I) ∘L J).le_opNorm
        (bochnerFourier (Set.indicator (Ioo 0 T) G_raw) ω)).trans
      (mul_le_mul_of_nonneg_right (hcomp_bound ω hω) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
  have hcomb_sq : (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
      B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2) := (integral_cutoff_F_sq_ge hb hT (J (y : H))).trans
    (hF_le_G.trans (mul_le_mul_of_nonneg_left (integral_cutoff_G_sq_le hb hT (y : H))
      (sq_nonneg B)))
  have hsq_final : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
      ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcomb_sq (by positivity : 0 ≤ (512 * M ^ 2) / T ^ 5)
    have hL : ((512 * M ^ 2) / T ^ 5) *
        ((T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2) =
        ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 := by field_simp [hT.ne', hM_pos.ne']
    have hR : ((512 * M ^ 2) / T ^ 5) * (B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2)) ≤
        ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 := by
      have h512 : ((512 * M ^ 2) / T ^ 5) * (B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2)) =
          512 * (M ^ 4 * B ^ 2 / T ^ 2 * ‖(y : H)‖ ^ 2) := by field_simp [hT.ne']
      have h1024 : ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 =
          1024 * (M ^ 4 * B ^ 2 / T ^ 2 * ‖(y : H)‖ ^ 2) := by
        have h32 : (32 : ℝ) ^ 2 = 1024 := by norm_num
        field_simp [hT.ne']; rw [h32]; ring
      rw [h512, h1024]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (hL ▸ hmul).trans hR
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_final

/-- **Order-`1` Hilbert-space decay of `S(t) (P^d ∘ (I - A)^{-d})`**:
if `‖R(iω, A) ∘L (P^d ∘L (I - A)^{-d})‖ ≤ B` for all `ω ≠ 0`, then there exists `C₁ > 0` such
that `‖S(t) ((P^d ∘L (I - A)^{-d}) y)‖ ≤ C₁ * (1 + t) ^ (-1) * ‖y‖` for all `t ≥ 0` and `y ∈ H`. -/
theorem norm_realOperator_opPPow_comp_shiftedNegPow_le_inv_time {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M B d : ℝ}
    (hb : S.HasGrowthBound 0 M) (hB : 0 < B)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hcomp_bound : ∀ ω : ℝ, ω ≠ 0 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L
        (S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d)‖ ≤ B) :
    ∃ C₁ > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ y : H,
      ‖S.realOperator t ((S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d) y)‖ ≤
        C₁ * (1 + t) ^ (-(1 : ℝ)) * ‖y‖ := by
  let A := S.complexGenerator hS
  let J := S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set C₁ : ℝ := max (2 * M * (‖J‖ + 1)) (48 * M ^ 2 * B)
  refine ⟨C₁, by positivity, fun {t} ht y ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have hgb := hb.bound t ht; rw [zero_mul, Real.exp_zero, mul_one] at hgb
    have h1t : (2 : ℝ)⁻¹ ≤ (1 + t) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ (by positivity) (by linarith)
    calc ‖S.realOperator t (J y)‖
        ≤ M * (‖J‖ * ‖y‖) := (le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right hgb (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (le_opNorm J y) hM_pos.le))
      _ ≤ (2 * M * (‖J‖ + 1)) * (2 : ℝ)⁻¹ * ‖y‖ := by nlinarith [norm_nonneg J, norm_nonneg y]
      _ ≤ C₁ * (1 + t) ^ (-(1 : ℝ)) * ‖y‖ := by gcongr; exact le_max_left _ _
  · push Not at ht1; set T : ℝ := 4 * t / 3; have hT_pos : 0 < T := by positivity
    have hdom_t : ∀ z : A.domain,
        ‖S.realOperator t (J (z : H))‖ ≤ (24 * M ^ 2 * B / t) * ‖(z : H)‖ := fun z ↦ by
      have h := norm_realOperator_three_fourths_opPPow_shiftedNegPow_le hS hb hB hT_pos h_imag
        hcomp_bound z
      rwa [show 3 * T / 4 = t by dsimp [T]; ring,
        show 32 * M ^ 2 * B / T = 24 * M ^ 2 * B / t by dsimp [T]; field_simp; ring] at h
    have hall_t : ‖S.realOperator t (J y)‖ ≤ (24 * M ^ 2 * B / t) * ‖y‖ := by
      apply le_of_forall_pos_lt_add; intro ε hε
      set K : ℝ := M * ‖J‖ + 24 * M ^ 2 * B / t + 1; have hK : 0 < K := by positivity
      obtain ⟨z, hz_ball, hz_dom⟩ := Metric.dense_iff.mp S.dense_domain y (ε / K) (div_pos hε hK)
      have hz_A : z ∈ A.domain := by
        rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]; exact hz_dom
      have hdist : ‖y - z‖ < ε / K := by
        simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hz_ball
      have hgb := hb.bound t ht; rw [zero_mul, Real.exp_zero, mul_one] at hgb
      have hdiff : ‖S.realOperator t (J y) - S.realOperator t (J z)‖ ≤ M * ‖J‖ * ‖y - z‖ := by
        rw [← map_sub, ← map_sub]
        exact ((S.realOperator t).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right hgb (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_left (J.le_opNorm _) hM_pos.le).trans_eq (by ring)))
      have hz_le : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by simpa [sub_sub_cancel] using norm_sub_le y (y - z)
      have htri : ‖S.realOperator t (J y)‖ ≤
          (24 * M ^ 2 * B / t) * ‖y‖ + (M * ‖J‖ + 24 * M ^ 2 * B / t) * ‖y - z‖ := by
        calc ‖S.realOperator t (J y)‖
            ≤ ‖S.realOperator t (J z)‖ + ‖S.realOperator t (J y) - S.realOperator t (J z)‖ := by
              simpa [add_sub_cancel] using norm_add_le
                (S.realOperator t (J z)) (S.realOperator t (J y) - S.realOperator t (J z))
          _ ≤ (24 * M ^ 2 * B / t) * (‖y‖ + ‖y - z‖) + M * ‖J‖ * ‖y - z‖ :=
              add_le_add ((hdom_t ⟨z, hz_A⟩).trans
                (mul_le_mul_of_nonneg_left hz_le (by positivity))) hdiff
          _ = _ := by ring
      nlinarith [norm_nonneg (y - z), show K * (ε / K) = ε from mul_div_cancel₀ _ hK.ne']
    have ht_inv : t⁻¹ ≤ 2 * (1 + t) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
        inv_mul_le_iff₀ (by linarith)]; linarith
    calc ‖S.realOperator t (J y)‖
        ≤ (24 * M ^ 2 * B) * t⁻¹ * ‖y‖ := by rw [← div_eq_mul_inv]; exact hall_t
      _ ≤ (24 * M ^ 2 * B) * (2 * (1 + t) ^ (-(1 : ℝ))) * ‖y‖ := by gcongr
      _ = (48 * M ^ 2 * B) * (1 + t) ^ (-(1 : ℝ)) * ‖y‖ := by ring
      _ ≤ C₁ * (1 + t) ^ (-(1 : ℝ)) * ‖y‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg y)

end CutoffPlancherel
/-! ### Section 4: Product moment inequality for `P ∘ R(1, A)` -/
section ProductMoment
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Product moment interpolation inequality**: for a uniformly bounded complex-linear
`C₀`-semigroup `S` on a complex Banach space `X` and every real `d ≥ 1`, there exists `C > 0`
such that `‖(P ∘L R(1, A)) x‖ ≤ C * ‖(P^d ∘L (I - A)^{-d}) x‖^(1/d) * ‖x‖^(1 - 1/d)`. -/
theorem norm_opP_comp_resolvent_one_apply_le_interp (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M d : ℝ} (hb : S.HasGrowthBound 0 M) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ x : X,
      ‖(S.opP hS ∘L LinearPMap.resolvent (S.complexGenerator hS) 1) x‖ ≤
        C * ‖(S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d) x‖ ^ (1 / d) *
          ‖x‖ ^ (1 - 1 / d) := by
  set A := S.complexGenerator hS; set S₁ := S.expShift 1; set hS₁ := hS.expShift 1
  set P := S.opP hS; set Q := A.resolvent 1; set Pd := S.opPPow hS d; set Qd := S₁.negPow hS₁ d
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have h1d_nn : 0 ≤ 1 - 1 / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr hd)
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  obtain ⟨hb₁, h0₁⟩ := expShift_one_growthBound_and_zero hS hb
  have hQ_eq : (S₁.complexGenerator hS₁).resolvent 0 = Q := by
    have h := (S.resolvent_expShift_one_eq hS h1_mem).2; simpa using h
  set N : ℕ := ⌈d⌉₊; have hdN : d ≤ (N : ℝ) := Nat.le_ceil d
  obtain ⟨WP, hWP⟩ := S.opP_pow_eq_comp_opPPow hS hb hd hdN
  change P ^ N = WP ∘L Pd at hWP; set WQ : X →L[ℂ] X := S₁.negPow hS₁ ((N : ℝ) - d)
  have hWQ : WQ ∘L Qd = Q ^ N := by
    rw [← hQ_eq, ← S₁.negPow_natCast hS₁ N,
      S₁.negPow_add hS₁ hb₁ h0₁ (sub_nonneg.mpr hdN) hd_pos.le, sub_add_cancel]
  have hPQ_comm : Commute P Q := (S.resolvent_opP_comm hS hb h1_mem).symm
  have hQ_Pd_comm : Q ∘L Pd = Pd ∘L Q := S.resolvent_opPPow_comm hS hb h1_mem d
  have hP_Pd_comm : P ∘L Pd = Pd ∘L P := by
    dsimp only [P]; rw [opP_def, sub_comp, comp_sub, one_def, id_comp, comp_id, hQ_Pd_comm]
  have hQ_Qd_comm : Q ∘L Qd = Qd ∘L Q := by
    rw [← hQ_eq]; exact S₁.resolvent_negPow_comm hS₁ hb₁ h0₁ h0₁ d
  have hP_Qd_comm : P ∘L Qd = Qd ∘L P := by
    simpa [P, opPPow_one] using S.opPPow_comp_shiftedNegPow_comm hS hb 1 d
  let L₁ : X →L[ℂ] X := ∑ k ∈ (Finset.range (2 * N + 1)).filter (N ≤ ·),
    P ^ (k - N) * Q ^ (2 * N - k) * WP * ((Nat.choose (2 * N) k : ℕ) : X →L[ℂ] X)
  let L₂ : X →L[ℂ] X := ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k ↦ ¬ N ≤ k),
    P ^ k * Q ^ (2 * N - k - N) * WQ * ((Nat.choose (2 * N) k : ℕ) : X →L[ℂ] X)
  have hone_split : (1 : X →L[ℂ] X) = L₁ ∘L Pd + L₂ ∘L Qd := by
    have hPQ1 : P + Q = 1 := by dsimp only [P]; rw [opP_def]; exact sub_add_cancel _ _
    have hbin : (1 : X →L[ℂ] X) = ∑ k ∈ Finset.range (2 * N + 1),
        P ^ k * Q ^ (2 * N - k) * ((Nat.choose (2 * N) k : ℕ) : X →L[ℂ] X) := by
      simpa [hPQ1] using hPQ_comm.add_pow (2 * N)
    rw [hbin, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * N + 1)) (N ≤ ·),
      ← mul_def L₁ Pd, ← mul_def L₂ Qd, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : N ≤ k := (Finset.mem_filter.mp hk).2
      rw [mul_assoc (P ^ (k - N) * Q ^ (2 * N - k) * WP), Nat.cast_comm,
        ← mul_assoc (P ^ (k - N) * Q ^ (2 * N - k) * WP), mul_assoc (P ^ (k - N) * Q ^ (2 * N - k)),
        show WP * Pd = WP ∘L Pd from rfl, ← hWP, mul_assoc (P ^ (k - N)),
        ← ((hPQ_comm.pow_left N).pow_right (2 * N - k)).eq,
        ← mul_assoc (P ^ (k - N)), ← pow_add, Nat.sub_add_cancel hkN]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : N ≤ 2 * N - k := by have := (Finset.mem_filter.mp hk).2; omega
      have hpow : Q ^ (2 * N - k) = Q ^ (2 * N - k - N) * Q ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hkN]
      rw [hpow, ← hWQ, ← mul_def WQ Qd]; simp only [mul_assoc, Nat.cast_comm]
  have hPQ_split : P ∘L Q = (L₁ ∘L P) ∘L (Q ∘L Pd) + (L₂ ∘L Q) ∘L (P ∘L Qd) := by
    calc P ∘L Q = (1 : X →L[ℂ] X) ∘L (P ∘L Q) := by rw [one_def, id_comp]
      _ = (L₁ ∘L Pd) ∘L (P ∘L Q) + (L₂ ∘L Qd) ∘L (P ∘L Q) := by rw [hone_split, add_comp]
      _ = (L₁ ∘L P) ∘L (Q ∘L Pd) + (L₂ ∘L Q) ∘L (P ∘L Qd) := by
            congr 1
            · rw [comp_assoc L₁, ← comp_assoc Pd, ← hP_Pd_comm, comp_assoc P, ← hQ_Pd_comm,
                ← comp_assoc L₁]
            · rw [comp_assoc L₂, ← comp_assoc Qd, ← hP_Qd_comm, comp_assoc P, ← hQ_Qd_comm,
                ← comp_assoc P, (mul_def P Q).symm, hPQ_comm.eq, mul_def, comp_assoc Q,
                ← comp_assoc L₂]
  obtain ⟨CP, hCP_pos, hCP⟩ := S.norm_opP_apply_le_interp hS hb hd
  obtain ⟨CQ, hCQ_pos, hCQ⟩ := S₁.norm_resolvent_zero_apply_le_interp hS₁ hb₁ h0₁ hd
  set C : ℝ := ‖L₁ ∘L P‖ * CQ * ‖Pd‖ ^ (1 - 1 / d) + ‖L₂ ∘L Q‖ * CP * ‖Qd‖ ^ (1 - 1 / d) + 1
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  have hPdQd_x : Qd (Pd x) = (Pd ∘L Qd) x :=
    congrArg (· x) (S.opPPow_comp_shiftedNegPow_comm hS hb d d).symm
  have hterm1 : ‖((L₁ ∘L P) ∘L (Q ∘L Pd)) x‖ ≤
      ‖L₁ ∘L P‖ * CQ * ‖Pd‖ ^ (1 - 1 / d) * ‖(Pd ∘L Qd) x‖ ^ (1 / d) * ‖x‖ ^ (1 - 1 / d) := by
    have hQPd : ‖Q (Pd x)‖ ≤ CQ * ‖(Pd ∘L Qd) x‖ ^ (1 / d) * ‖Pd x‖ ^ (1 - 1 / d) := by
      have h := hCQ (Pd x); rwa [hQ_eq, hPdQd_x] at h
    have hPd_pow : ‖Pd x‖ ^ (1 - 1 / d) ≤ ‖Pd‖ ^ (1 - 1 / d) * ‖x‖ ^ (1 - 1 / d) :=
      (Real.rpow_le_rpow (norm_nonneg _) (Pd.le_opNorm x) h1d_nn).trans_eq
        (Real.mul_rpow (norm_nonneg Pd) (norm_nonneg x))
    exact ((L₁ ∘L P).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (hQPd.trans (mul_le_mul_of_nonneg_left hPd_pow (by positivity))) (norm_nonneg _)).trans_eq
      (by ring))
  have hterm2 : ‖((L₂ ∘L Q) ∘L (P ∘L Qd)) x‖ ≤
      ‖L₂ ∘L Q‖ * CP * ‖Qd‖ ^ (1 - 1 / d) * ‖(Pd ∘L Qd) x‖ ^ (1 / d) * ‖x‖ ^ (1 - 1 / d) := by
    have hQd_pow : ‖Qd x‖ ^ (1 - 1 / d) ≤ ‖Qd‖ ^ (1 - 1 / d) * ‖x‖ ^ (1 - 1 / d) :=
      (Real.rpow_le_rpow (norm_nonneg _) (Qd.le_opNorm x) h1d_nn).trans_eq
        (Real.mul_rpow (norm_nonneg Qd) (norm_nonneg x))
    exact ((L₂ ∘L Q).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((hCP (Qd x)).trans (mul_le_mul_of_nonneg_left hQd_pow (by positivity)))
      (norm_nonneg _)).trans_eq (by dsimp only [Pd, Qd]; rw [comp_apply]; ring))
  rw [hPQ_split, add_apply]
  refine ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans ?_
  have hsum_le : (‖L₁ ∘L P‖ * CQ * ‖Pd‖ ^ (1 - 1 / d) + ‖L₂ ∘L Q‖ * CP * ‖Qd‖ ^ (1 - 1 / d)) *
        ‖(Pd ∘L Qd) x‖ ^ (1 / d) * ‖x‖ ^ (1 - 1 / d) ≤
      C * ‖(Pd ∘L Qd) x‖ ^ (1 / d) * ‖x‖ ^ (1 - 1 / d) := by gcongr; dsimp [C]; linarith
  exact (le_of_eq (by ring)).trans hsum_le

end ProductMoment
/-! ### Section 5: Batty–Chill–Tomilov polynomial stability and strong stability -/
section BattyChillTomilov
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Batty–Chill–Tomilov polynomial stability (global resolvent-bound form)**:
if `S` is a uniformly bounded complex-linear `C₀`-semigroup on a complex Hilbert space `H` with
`iℝ \ {0} ⊆ ρ(A)`, `‖R(iω, A)‖ ≤ K₀ |ω|^{-β}` for `0 < |ω| ≤ 1` (`β ≥ 1`), and
`‖R(iω, A)‖ ≤ K₁ |ω|^γ` for `1 ≤ |ω|`, then `‖S(t) ∘ (R(1, A) - I) ∘ R(1, A)‖ = O((1+t)^{-1/d})`
where `d = max β γ`. -/
theorem norm_realOperator_comp_resolvent_one_le_of_resolvent_poly
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M β γ K₀ K₁ : ℝ}
    (hb : S.HasGrowthBound 0 M) (hβ : 1 ≤ β)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlow : ∀ ω : ℝ, 0 < |ω| → |ω| ≤ 1 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∀ ω : ℝ, 1 ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(S.realOperator t).comp
          (((LinearPMap.resolvent (S.complexGenerator hS) 1 - 1) ∘L
            LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ)‖ ≤
        C * (1 + t) ^ (-(1 / max β γ)) := by
  set A := S.complexGenerator hS; set d : ℝ := max β γ
  have hd : 1 ≤ d := hβ.trans (le_max_left β γ); have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have h1d_nn : 0 ≤ 1 - 1 / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr hd)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  obtain ⟨B, hB_pos, hB⟩ :=
    S.norm_resolvent_imag_comp_opPPow_comp_shiftedNegPow_le hS hb hβ h_imag hlow hhigh
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    S.norm_realOperator_opPPow_comp_shiftedNegPow_le_inv_time hS hb hB_pos h_imag hB
  obtain ⟨Ci, hCi_pos, hCi⟩ := S.norm_opP_comp_resolvent_one_apply_le_interp hS hb hd
  set C_tot : ℝ := Ci * C₁ ^ (1 / d) * M ^ (1 - 1 / d)
  refine ⟨C_tot, by positivity, fun t ht ↦ opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  rw [comp_apply, coe_restrictScalars']
  have hneg : ((A.resolvent 1 - 1) ∘L A.resolvent 1) x = -((S.opP hS ∘L A.resolvent 1) x) := by
    dsimp only [A]; rw [opP_def, sub_comp, sub_comp, one_def, id_comp]
    simp only [sub_apply, comp_apply]; abel
  rw [hneg, map_neg, norm_neg, comp_apply, S.realOperator_opP_comm hS hb t,
    S.realOperator_resolvent_comm hS h1_mem t]
  have hcomm_J : (S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d) (S.realOperator t x) =
      S.realOperator t ((S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d) x) := by
    rw [comp_apply, comp_apply, S.realOperator_opPPow_comm hS hb d t,
      S.realOperator_shiftedNegPow_comm hS hb d t x]
  have hgb := hb.bound t ht; rw [zero_mul, Real.exp_zero, mul_one] at hgb
  have hSx : ‖S.realOperator t x‖ ≤ M * ‖x‖ :=
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgb (norm_nonneg x))
  have h1_pow : ‖(S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d)
        (S.realOperator t x)‖ ^ (1 / d) ≤ C₁ ^ (1 / d) * (1 + t) ^ (-(1 / d)) * ‖x‖ ^ (1 / d) := by
    rw [hcomm_J]
    refine (Real.rpow_le_rpow (norm_nonneg _) (hC₁ ht x) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg x),
      Real.mul_rpow hC₁_pos.le (by positivity), ← Real.rpow_mul (by linarith), neg_one_mul]
  have h2_pow : ‖S.realOperator t x‖ ^ (1 - 1 / d) ≤ M ^ (1 - 1 / d) * ‖x‖ ^ (1 - 1 / d) :=
    (Real.rpow_le_rpow (norm_nonneg _) hSx h1d_nn).trans_eq
      (Real.mul_rpow hM_pos.le (norm_nonneg x))
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  calc ‖(S.opP hS ∘L A.resolvent 1) (S.realOperator t x)‖
      ≤ Ci * ‖(S.opPPow hS d ∘L (S.expShift 1).negPow (hS.expShift 1) d)
            (S.realOperator t x)‖ ^ (1 / d) * ‖S.realOperator t x‖ ^ (1 - 1 / d) :=
        hCi (S.realOperator t x)
    _ ≤ Ci * (C₁ ^ (1 / d) * (1 + t) ^ (-(1 / d)) * ‖x‖ ^ (1 / d)) *
          (M ^ (1 - 1 / d) * ‖x‖ ^ (1 - 1 / d)) := by gcongr
    _ = C_tot * (1 + t) ^ (-(1 / d)) * (‖x‖ ^ (1 / d) * ‖x‖ ^ (1 - 1 / d)) := by
        dsimp [C_tot]; ring
    _ = C_tot * (1 + t) ^ (-(1 / d)) * ‖x‖ := by
        rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]

private lemma exists_global_resolvent_bounds_of_asymptotic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {β γ : ℝ} (hβ : 1 ≤ β)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlow : ∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ) :
    ∃ K₀' K₁' : ℝ,
      (∀ ω : ℝ, 0 < |ω| → |ω| ≤ 1 →
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀' * |ω| ^ (-β)) ∧
      (∀ ω : ℝ, 1 ≤ |ω| →
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁' * |ω| ^ γ) := by
  obtain ⟨δ, hδ_pos, K₀, hK₀⟩ := hlow; obtain ⟨R, hR_pos, K₁, hK₁⟩ := hhigh
  set a : ℝ := min δ 1; set b : ℝ := max R 1
  have ha_pos : 0 < a := lt_min hδ_pos zero_lt_one; have hb_ge1 : 1 ≤ b := le_max_right R 1
  have hb_pos : 0 < b := zero_lt_one.trans_le hb_ge1
  have hcont_ne : ∀ ω : ℝ, ω ≠ 0 →
      ContinuousAt (fun t : ℝ ↦
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((t : ℂ) * I)‖) ω := fun ω hω ↦
    continuous_norm.continuousAt.comp <| ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
      (LinearPMap.analyticOnNhd_resolvent _ _ (h_imag ω hω)).continuousAt
      ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).continuousAt)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (fun ω hω ↦ (hcont_ne ω (by linarith [hω.1])).continuousWithinAt)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-b) (-a))
    (fun ω hω ↦ (hcont_ne ω (by linarith [hω.2])).continuousWithinAt)
  set M_mid : ℝ := max (max M₁ M₂) 0; have hM_mid_nn : 0 ≤ M_mid := le_max_right _ _
  have hmid : ∀ {ω : ℝ}, a ≤ |ω| → |ω| ≤ b →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ M_mid := fun {ω} ha hb ↦ by
    rcases le_or_gt 0 ω with hω0 | hω0
    · rw [abs_of_nonneg hω0] at ha hb
      have h := hM₁ ω ⟨ha, hb⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans ((le_max_left M₁ M₂).trans (le_max_left _ _))
    · rw [abs_of_neg hω0] at ha hb
      have h := hM₂ ω ⟨by linarith, by linarith⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans ((le_max_right M₁ M₂).trans (le_max_left _ _))
  refine ⟨max K₀ M_mid, max K₁ (M_mid * b ^ |γ|), fun ω hω_pos hω1 ↦ ?_, fun ω hω1 ↦ ?_⟩
  · by_cases hωδ : |ω| ≤ δ
    · exact (hK₀ ω hω_pos hωδ).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ M_mid)
        (by positivity))
    · push Not at hωδ; have hle := hmid ((min_le_left δ 1).trans hωδ.le) (hω1.trans hb_ge1)
      have hpow_ge1 : 1 ≤ |ω| ^ (-β) := by
        rw [← Real.rpow_zero |ω|]; exact Real.rpow_le_rpow_of_exponent_ge hω_pos hω1 (by linarith)
      exact hle.trans <| (le_mul_of_one_le_right hM_mid_nn hpow_ge1).trans
        (mul_le_mul_of_nonneg_right (le_max_right K₀ M_mid) (by positivity))
  · by_cases hωR : R ≤ |ω|
    · exact (hK₁ ω hωR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hωR; have hωb : |ω| ≤ b := hωR.le.trans (le_max_left R 1)
      have hle := hmid ((min_le_right δ 1).trans hω1) hωb
      have hpow_lb : b ^ (-|γ|) ≤ |ω| ^ γ := by
        rcases le_or_gt 0 γ with hγ0 | hγ0
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hb_ge1
            (neg_nonpos.mpr (abs_nonneg γ))).trans (Real.one_le_rpow hω1 hγ0)
        · rw [abs_of_neg hγ0, neg_neg]
          exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hω1) hωb hγ0.le
      have hmul : M_mid ≤ (M_mid * b ^ |γ|) * |ω| ^ γ := by
        calc M_mid = (M_mid * b ^ |γ|) * b ^ (-|γ|) := by
              rw [mul_assoc, ← Real.rpow_add hb_pos, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ (M_mid * b ^ |γ|) * |ω| ^ γ := by gcongr
      exact hle.trans (hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Batty–Chill–Tomilov Theorem (2016, Theorem 8.4 — operator-norm form)**:
if `S` is a uniformly bounded complex-linear `C₀`-semigroup on a complex Hilbert space `H` with
`iℝ \ {0} ⊆ ρ(A)`, `‖R(iω, A)‖ = O(|ω|^{-β})` as `ω → 0` (`β ≥ 1`), and
`‖R(iω, A)‖ = O(|ω|^γ)` as `|ω| → ∞`, then setting `d = max β γ`,
`‖S(t) ∘ (R(1, A) - I) ∘ R(1, A)‖ = O((1 + t)^{-1/d})` (`t ≥ 0`) and `O(t^{-1/d})` (`t > 0`). -/
theorem battyChillTomilov_operator_norm (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {M β γ : ℝ} (hb : S.HasGrowthBound 0 M) (hβ : 1 ≤ β)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlow : ∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ) :
    (∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(S.realOperator t).comp
          (((LinearPMap.resolvent (S.complexGenerator hS) 1 - 1) ∘L
            LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ)‖ ≤
        C * (1 + t) ^ (-(1 / max β γ))) ∧
    (∃ C > 0, ∀ t : ℝ, 0 < t →
      ‖(S.realOperator t).comp
          (((LinearPMap.resolvent (S.complexGenerator hS) 1 - 1) ∘L
            LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ)‖ ≤
        C * t ^ (-(1 / max β γ))) := by
  obtain ⟨K₀', K₁', hlow', hhigh'⟩ :=
    exists_global_resolvent_bounds_of_asymptotic hS hβ h_imag hlow hhigh
  obtain ⟨C, hC_pos, hC⟩ :=
    S.norm_realOperator_comp_resolvent_one_le_of_resolvent_poly hS hb hβ h_imag hlow' hhigh'
  have hd_pos : 0 < max β γ := zero_lt_one.trans_le (hβ.trans (le_max_left β γ))
  refine ⟨⟨C, hC_pos, hC⟩, ⟨C, hC_pos, fun t ht ↦ (hC t ht.le).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ht (by linarith) (neg_nonpos.mpr (by positivity))) hC_pos.le

/-- **Batty–Chill–Tomilov Theorem (`D(A) ∩ R(A)` vector-decay form)**:
under the hypotheses of `battyChillTomilov_operator_norm`, there exists `C > 0` such that for
every `w : A.domain` with `hz : A w ∈ A.domain`,
`‖S(t) (A w)‖ ≤ C * (1 + t) ^ (-(1 / max β γ)) * (‖w‖ + ‖A w‖ + ‖A (A w)‖)` (`t ≥ 0`) and
`‖S(t) (A w)‖ ≤ (C / t ^ (1 / max β γ)) * (‖w‖ + ‖A w‖ + ‖A (A w)‖)` (`t > 0`). -/
theorem battyChillTomilov_of_mem_domain_and_range (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {M β γ : ℝ} (hb : S.HasGrowthBound 0 M) (hβ : 1 ≤ β)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlow : ∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ) :
    ∃ C > 0,
      (∀ t : ℝ, 0 ≤ t → ∀ (w : (S.complexGenerator hS).domain)
          (hz : S.complexGenerator hS w ∈ (S.complexGenerator hS).domain),
        ‖S.realOperator t (S.complexGenerator hS w)‖ ≤
          C * (1 + t) ^ (-(1 / max β γ)) *
            (‖(w : H)‖ + ‖S.complexGenerator hS w‖ +
              ‖S.complexGenerator hS ⟨S.complexGenerator hS w, hz⟩‖)) ∧
      (∀ t : ℝ, 0 < t → ∀ (w : (S.complexGenerator hS).domain)
          (hz : S.complexGenerator hS w ∈ (S.complexGenerator hS).domain),
        ‖S.realOperator t (S.complexGenerator hS w)‖ ≤
          (C / t ^ (1 / max β γ)) *
            (‖(w : H)‖ + ‖S.complexGenerator hS w‖ +
              ‖S.complexGenerator hS ⟨S.complexGenerator hS w, hz⟩‖)) := by
  set A := S.complexGenerator hS; set R1 := A.resolvent 1
  have h1_mem : (1 : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
  have hd_pos : 0 < max β γ := zero_lt_one.trans_le (hβ.trans (le_max_left β γ))
  obtain ⟨⟨C₀, hC₀_pos, hC₀⟩, _⟩ := S.battyChillTomilov_operator_norm hS hb hβ h_imag hlow hhigh
  have hrep : ∀ (w : A.domain) (hz : A w ∈ A.domain),
      ((R1 - 1) ∘L R1) ((w : H) - (2 : ℂ) • A w + A ⟨A w, hz⟩) = A w := fun w hz ↦ by
    have h1 : R1 ((w : H) - A w) = (w : H) := by
      simpa [R1] using LinearPMap.resolvent_smul_sub_apply h1_mem w
    have h2 : R1 (A w - A ⟨A w, hz⟩) = A w := by
      simpa [R1] using LinearPMap.resolvent_smul_sub_apply h1_mem ⟨A w, hz⟩
    have hv : (w : H) - (2 : ℂ) • A w + A ⟨A w, hz⟩ = ((w : H) - A w) - (A w - A ⟨A w, hz⟩) := by
      module
    rw [comp_apply, hv, map_sub, h1, h2, sub_apply, one_apply_eq_self, h1]; abel
  have hvec_bound : ∀ (t : ℝ), 0 ≤ t → ∀ (w : A.domain) (hz : A w ∈ A.domain),
      ‖S.realOperator t (A w)‖ ≤ (2 * C₀) * (1 + t) ^ (-(1 / max β γ)) *
        (‖(w : H)‖ + ‖A w‖ + ‖A ⟨A w, hz⟩‖) := fun t ht w hz ↦ by
    set v : H := (w : H) - (2 : ℂ) • A w + A ⟨A w, hz⟩
    have hv_norm : ‖v‖ ≤ 2 * (‖(w : H)‖ + ‖A w‖ + ‖A ⟨A w, hz⟩‖) := by
      have h1 := (norm_add_le ((w : H) - (2 : ℂ) • A w) (A ⟨A w, hz⟩)).trans
        (add_le_add (norm_sub_le _ _) le_rfl)
      rw [norm_smul] at h1; norm_num at h1
      linarith [norm_nonneg (w : H), norm_nonneg (A ⟨A w, hz⟩)]
    have hstep : ‖S.realOperator t (A w)‖ ≤ C₀ * (1 + t) ^ (-(1 / max β γ)) * ‖v‖ := by
      rw [← hrep w hz]
      exact (le_opNorm ((S.realOperator t).comp (((R1 - 1) ∘L R1).restrictScalars ℝ)) v).trans
        (mul_le_mul_of_nonneg_right (hC₀ t ht) (norm_nonneg v))
    exact hstep.trans ((mul_le_mul_of_nonneg_left hv_norm (by positivity)).trans_eq (by ring))
  refine ⟨2 * C₀, by positivity, hvec_bound, fun t ht w hz ↦ (hvec_bound t ht.le w hz).trans ?_⟩
  have hrpow : (1 + t) ^ (-(1 / max β γ)) ≤ (t ^ (1 / max β γ))⁻¹ := by
    rw [← Real.rpow_neg ht.le]
    exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (neg_nonpos.mpr (by positivity))
  rw [div_eq_mul_inv (2 * C₀)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity)) (by positivity)

end BattyChillTomilov
end TauCeti.Semigroups.StronglyContinuousSemigroup
namespace TauCeti.Semigroups.ContractionSemigroup
open TauCeti.Semigroups ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dense_range_complexGenerator_of_contraction (C : ContractionSemigroup H)
    (hS : C.toStronglyContinuousSemigroup.IsComplexLinear)
    (hker : LinearPMap.ker (C.toStronglyContinuousSemigroup.complexGenerator hS) = ⊥) :
    Dense (PaperLib.LinearPMap.range (C.toStronglyContinuousSemigroup.complexGenerator hS) :
      Set H) := by
  set S := C.toStronglyContinuousSemigroup; set A := S.complexGenerator hS
  have hker_real : LinearPMap.ker S.generator = ⊥ := by
    ext x; simp only [Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Submodule.zero_mem _⟩
    rcases LinearPMap.mem_ker_iff.mp hx with ⟨u, rfl, hu⟩
    have hu_dom : (u : H) ∈ A.domain := by
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]; exact
          u.property
    have hmem : (u : H) ∈ LinearPMap.ker A := LinearPMap.mem_ker_iff.mpr
      ⟨⟨(u : H), hu_dom⟩, rfl, by rw [S.complexGenerator_apply hS]; exact hu⟩
    rwa [hker, Submodule.mem_bot] at hmem
  have horth : (PaperLib.LinearPMap.range A)ᗮ = ⊥ := by
    ext y; simp only [Submodule.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ Submodule.zero_mem _⟩
    have hfix : y ∈ S.fixedSubmodule := by
      rw [StronglyContinuousSemigroup.mem_fixedSubmodule_iff]; intro t
      have hdiff_mem : y - S.realOperator (t : ℝ) y ∈ PaperLib.LinearPMap.range A := by
        rcases PaperLib.LinearPMap.mem_range.mp
            (S.sub_realOperator_mem_range_generator (t : ℝ) y) with ⟨u, hu⟩
        have hu_dom : (u : H) ∈ A.domain := by
          rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
          exact u.property
        exact PaperLib.LinearPMap.mem_range.mpr
          ⟨⟨(u : H), hu_dom⟩, by rw [S.complexGenerator_apply hS]; exact hu⟩
      have hinner_eq : ⟪S.realOperator (t : ℝ) y, y⟫_ℂ = ⟪y, y⟫_ℂ := by
        have h := (Submodule.mem_orthogonal (PaperLib.LinearPMap.range A) y).mp hy _ hdiff_mem
        rw [inner_sub_left, sub_eq_zero] at h; exact h.symm
      have hnorm_sq : ‖S.realOperator (t : ℝ) y - y‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), hinner_eq, inner_self_eq_norm_sq (𝕜 := ℂ) y]
        have hcontr : ‖S.realOperator (t : ℝ) y‖ ≤ ‖y‖ :=
          ((S.realOperator (t : ℝ)).le_opNorm y).trans
            ((mul_le_mul_of_nonneg_right (C.contracting_real (t : ℝ)) (norm_nonneg y)).trans_eq
              (one_mul _))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hcontr 2; linarith
      have hsub0 : S.realOperator (t : ℝ) y - y = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
      simpa [S.realOperator_coe] using sub_eq_zero.mp hsub0
    rw [S.fixedSubmodule_eq_ker_generator, hker_real, Submodule.mem_bot] at hfix; exact hfix
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr horth)

/-- **Strong stability criterion from Batty–Chill–Tomilov resolvent bounds**:
if `C` is a complex-linear contraction semigroup on a complex Hilbert space `H` whose generator `A`
satisfies `ker A = ⊥`, `iℝ \ {0} ⊆ ρ(A)`, `‖R(iω, A)‖ = O(|ω|^{-β})` as `ω → 0` (`β ≥ 1`), and
`‖R(iω, A)‖ = O(|ω|^γ)` as `|ω| → ∞`, then `C` is strongly stable. -/
theorem isStronglyStable_of_resolvent_imag_ne_zero_of_ker_eq_bot
    (C : ContractionSemigroup H) (hS : C.toStronglyContinuousSemigroup.IsComplexLinear)
    {β γ : ℝ} (hβ : 1 ≤ β)
    (hker : LinearPMap.ker (C.toStronglyContinuousSemigroup.complexGenerator hS) = ⊥)
    (h_imag : ∀ ω : ℝ, ω ≠ 0 →
      (ω : ℂ) * I ∈ (C.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet)
    (hlow : ∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
      ‖LinearPMap.resolvent (C.toStronglyContinuousSemigroup.complexGenerator hS)
          ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β))
    (hhigh : ∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
      ‖LinearPMap.resolvent (C.toStronglyContinuousSemigroup.complexGenerator hS)
          ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ) :
    C.toStronglyContinuousSemigroup.IsStronglyStable := by
  have hdense_range := dense_range_complexGenerator_of_contraction C hS hker
  set S := C.toStronglyContinuousSemigroup; set A := S.complexGenerator hS
  have hb : S.HasGrowthBound 0 1 := C.hasGrowthBound
  have hd_pos : 0 < max β γ := zero_lt_one.trans_le (hβ.trans (le_max_left β γ))
  obtain ⟨K, _, hK, _⟩ := S.battyChillTomilov_of_mem_domain_and_range hS hb hβ h_imag hlow hhigh
  have hdense_dom : Dense (A.domain : Set H) := by
    have hset : (A.domain : Set H) = (S.domain : Set H) := by
      ext x; exact S.complexGenerator_domain hS ▸ S.mem_complexDomain_iff hS x
    exact hset ▸ S.dense_domain
  have hres_le : ∀ {lam : ℝ}, 0 < lam → ‖A.resolvent (lam : ℂ)‖ ≤ 1 / lam := fun {lam} hlam ↦ by
    have h := S.norm_resolvent_complexGenerator_le hS hb (by rw [Complex.ofReal_re]; exact hlam)
    simpa [A, one_div] using h
  have htend_res : ∀ y : H,
      Tendsto (fun lam : ℝ ↦ (lam : ℂ) • A.resolvent (lam : ℂ) y) atTop (𝓝 y) := fun y ↦ by
    refine LinearPMap.tendsto_smul_resolvent_apply (M := 1) ?_ ?_ ?_ hdense_dom y
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact S.mem_continuousResolventSet_complexGenerator hS hb (by simpa using hlam)
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam using hres_le hlam
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      exact (mul_le_mul_of_nonneg_left (hres_le hlam) hlam.le).trans_eq
        (mul_one_div_cancel hlam.ne')
  intro x; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨u, hu_ball, hu_range⟩ := Metric.dense_iff.mp hdense_range x (ε / 4) (by positivity)
  rcases PaperLib.LinearPMap.mem_range.mp hu_range with ⟨w, rfl⟩
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp (htend_res (A w))) (ε / 4) (by positivity)
  set lam : ℝ := max L 1; have hlam_pos : 0 < lam := zero_lt_one.trans_le (le_max_right L 1)
  have hlam_mem : (lam : ℂ) ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by rw [Complex.ofReal_re]; exact hlam_pos)
  let w' : A.domain :=
    (lam : ℂ) • ⟨A.resolvent (lam : ℂ) (w : H), LinearPMap.resolvent_mem_domain hlam_mem (w : H)⟩
  have hAw'_eq : A w' = (lam : ℂ) • A.resolvent (lam : ℂ) (A w) := by
    rw [A.map_smul, ← LinearPMap.resolvent_apply_comm hlam_mem w]
  have hz' : A w' ∈ A.domain := by
    rw [hAw'_eq]; exact A.domain.smul_mem _ (LinearPMap.resolvent_mem_domain hlam_mem (A w))
  have hdecay : Tendsto (fun t : ℝ ↦ S.realOperator t (A w')) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hK t ht w' hz') ?_
    have hpow : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(1 / max β γ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hd_pos)).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using (hpow.const_mul K).mul_const _
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hdecay) (ε / 2) (half_pos hε)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have h1 : ‖S.realOperator t (A w')‖ < ε / 2 := by
    simpa [dist_zero_right] using hT t ((le_max_left T 0).trans ht)
  have hdist1 : ‖x - A w‖ < ε / 4 := by
    simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hu_ball
  have hdist2 : ‖A w - A w'‖ < ε / 4 := by
    have h := hL lam (le_max_left L 1); rwa [← hAw'_eq, dist_comm, dist_eq_norm] at h
  have h2 : ‖S.realOperator t (x - A w')‖ < ε / 2 := by
    have hcontr : ‖S.realOperator t (x - A w')‖ ≤ ‖x - A w'‖ :=
      ((S.realOperator t).le_opNorm (x - A w')).trans
        ((mul_le_mul_of_nonneg_right (C.contracting_real t) (norm_nonneg _)).trans_eq (one_mul _))
    have htri : ‖x - A w'‖ ≤ ‖x - A w‖ + ‖A w - A w'‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - A w) (A w - A w')
    linarith
  rw [dist_zero_right, show S.realOperator t x = S.realOperator t (x - A w') +
      S.realOperator t (A w') by rw [← (S.realOperator t).map_add, sub_add_cancel]]
  exact (norm_add_le _ _).trans_lt (by linarith)

end TauCeti.Semigroups.ContractionSemigroup
namespace Semigroups.BattyChillTomilov
open TauCeti.Semigroups ContinuousLinearMap
/-! ### Section 6: Concrete nontrivial positive and negative witnesses on `ℂ` -/

private lemma id_complexGenerator_zero (y : ℂ) :
    ∃ hy : y ∈ ((StronglyContinuousSemigroup.id ℂ).complexGenerator
      (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ))).domain,
      (StronglyContinuousSemigroup.id ℂ).complexGenerator
        (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)) ⟨y, hy⟩ = 0 := by
  have hy : y ∈ ((StronglyContinuousSemigroup.id ℂ).complexGenerator
      (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ))).domain := by
    rw [StronglyContinuousSemigroup.complexGenerator_domain,
      StronglyContinuousSemigroup.mem_complexDomain_iff]
    exact StronglyContinuousSemigroup.mem_id_domain y
  refine ⟨hy, ?_⟩; rw [StronglyContinuousSemigroup.complexGenerator_apply]
  have hsub : ∀ (A : ℂ →ₗ.[ℝ] ℂ) (_ : A = 0) (v : A.domain), A v = 0 := by rintro A rfl v; rfl
  exact hsub _ StronglyContinuousSemigroup.id_generator_eq_zero _

private lemma expShift_one_id_complex_resolvent_imag (ω : ℝ) :
    let S := (StronglyContinuousSemigroup.id ℂ).expShift 1
    let hS := (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift 1
    (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet ∧
      LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) =
        (((ω : ℂ) * I + 1)⁻¹) • (1 : ℂ →L[ℂ] ℂ) := by
  intro S hS
  have hne : (ω : ℂ) * I + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have his : LinearPMap.IsResolventAt (S.complexGenerator hS) ((ω : ℂ) * I)
      ((((ω : ℂ) * I + 1)⁻¹) • (1 : ℂ →L[ℂ] ℂ)) := by
    rw [(StronglyContinuousSemigroup.id ℂ).complexGenerator_expShift_eq
      (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)) 1, Complex.ofReal_one,
      TauCeti.LinearPMap.isResolventAt_subScalar_iff]
    refine ⟨fun y ↦ (id_complexGenerator_zero _).1, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [(id_complexGenerator_zero _).2, sub_zero]
      change ((ω : ℂ) * I + 1) • ((((ω : ℂ) * I + 1)⁻¹) • y) = y
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    · rw [(id_complexGenerator_zero _).2, sub_zero]
      change (((ω : ℂ) * I + 1)⁻¹) • (((ω : ℂ) * I + 1) • (x : ℂ)) = (x : ℂ)
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact ⟨LinearPMap.mem_continuousResolventSet_iff.mpr ⟨_, his⟩,
    LinearPMap.resolvent_eq_of_isResolventAt his⟩

/-- **Positive and negative nontrivial witnesses on `ℂ`**:
the damped contraction semigroup `(StronglyContinuousSemigroup.id ℂ).expShift 1` satisfies the
Batty–Chill–Tomilov operator-norm decay bound for every `β ≥ 1` and `γ ≥ 0`, has trivial generator
kernel, and is strongly stable, whereas `StronglyContinuousSemigroup.id ℂ` has nontrivial
generator kernel (`0` is an eigenvalue) and fails to be strongly stable. -/
theorem battyChillTomilov_complex_witness {β γ : ℝ} (hβ : 1 ≤ β) (hγ : 0 ≤ γ) :
    let S := (StronglyContinuousSemigroup.id ℂ).expShift 1
    let hS := (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ)).expShift 1
    (∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(S.realOperator t).comp
          (((LinearPMap.resolvent (S.complexGenerator hS) 1 - 1) ∘L
            LinearPMap.resolvent (S.complexGenerator hS) 1).restrictScalars ℝ)‖ ≤
        C * (1 + t) ^ (-(1 / max β γ))) ∧
      S.IsStronglyStable ∧
      LinearPMap.ker ((StronglyContinuousSemigroup.id ℂ).complexGenerator
        (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ))) ≠ ⊥ ∧
      ¬ (StronglyContinuousSemigroup.id ℂ).IsStronglyStable := by
  intro S hS
  let C : ContractionSemigroup ℂ := (StronglyContinuousSemigroup.id ℂ).expShiftContraction 1
    ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).mono_omega zero_le_one)
  have hC_eq : C.toStronglyContinuousSemigroup = S :=
    (StronglyContinuousSemigroup.id ℂ).expShiftContraction_toStronglyContinuousSemigroup 1 _
  have hnorm_res : ∀ ω : ℝ, ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ 1 := by
    intro ω; rw [(expShift_one_id_complex_resolvent_imag ω).2, norm_smul, norm_inv]
    have hge1 : (1 : ℝ) ≤ ‖(ω : ℂ) * I + 1‖ := by
      simpa using Complex.abs_re_le_norm ((ω : ℂ) * I + 1)
    exact (mul_le_mul ((inv_le_one₀ (by linarith)).mpr hge1) norm_id_le
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h_imag :
      ∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet :=
    fun ω _ ↦ (expShift_one_id_complex_resolvent_imag ω).1
  have hlow : ∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₀ * |ω| ^ (-β) :=
    ⟨1, zero_lt_one, 1, fun ω hω_pos hω1 ↦ (hnorm_res ω).trans <| by
      rw [one_mul, ← Real.rpow_zero |ω|]
      exact Real.rpow_le_rpow_of_exponent_ge hω_pos hω1 (by linarith)⟩
  have hhigh : ∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K₁ * |ω| ^ γ :=
    ⟨1, zero_lt_one, 1, fun ω hω1 ↦ (hnorm_res ω).trans <| by
      rw [one_mul]; exact Real.one_le_rpow hω1 hγ⟩
  have hker_bot : LinearPMap.ker (S.complexGenerator hS) = ⊥ := by
    ext x; simp only [Submodule.mem_bot]; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Submodule.zero_mem _⟩
    rcases LinearPMap.mem_ker_iff.mp hx with ⟨u, rfl, hu⟩
    have hres := LinearPMap.resolvent_smul_sub_apply (expShift_one_id_complex_resolvent_imag 0).1 u
    change LinearPMap.resolvent (S.complexGenerator hS) ((0 : ℝ) * I)
      (((0 : ℝ) * I) • (u : ℂ) - S.complexGenerator hS u) = (u : ℂ) at hres
    simp [hu] at hres; exact hres.symm
  have hker_id_ne : LinearPMap.ker ((StronglyContinuousSemigroup.id ℂ).complexGenerator
      (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ))) ≠ ⊥ := by
    intro hbot; obtain ⟨h1_dom, h1_zero⟩ := id_complexGenerator_zero 1
    have hmem : (1 : ℂ) ∈ LinearPMap.ker ((StronglyContinuousSemigroup.id ℂ).complexGenerator
        (StronglyContinuousSemigroup.id_isComplexLinear (X := ℂ))) :=
      LinearPMap.mem_ker_iff.mpr ⟨⟨1, h1_dom⟩, rfl, h1_zero⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero hmem
  have hstable : S.IsStronglyStable := by
    simpa only [hC_eq] using C.isStronglyStable_of_resolvent_imag_ne_zero_of_ker_eq_bot
      (hC_eq ▸ hS) hβ (by simpa only [hC_eq] using hker_bot) (by simpa only [hC_eq] using h_imag)
      (by simpa only [hC_eq] using hlow) (by simpa only [hC_eq] using hhigh)
  exact ⟨(S.battyChillTomilov_operator_norm hS (hC_eq ▸ C.hasGrowthBound) hβ h_imag hlow hhigh).1,
    hstable, hker_id_ne, (TauCeti.Semigroups.not_id_nonuniform_stabilities 1).1⟩
end Semigroups.BattyChillTomilov
end
