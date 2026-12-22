module

public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.HarmonicTheta

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Analytic Continuation and Functional Equations of Real-Analytic Eisenstein Series

This module constructs the completed real-analytic Eisenstein function $\Lambda_q(g, s)$ and
the meromorphic continuation $E^{\sharp}_{\mathrm{cont}}.f_q(g, s)$ of the normalized
real-analytic Eisenstein series $E^\sharp(q, s_1, s_2)(g)$ across $s \in \mathbb{C}$, for all
weights $q \in \mathbb{Z}$ and elements $g \in \mathrm{GL}_2^+(\mathbb{R})$. It establishes
convergence agreement on $\mathrm{Re}(s) > 1$, entirety for $q \ne 0$, holomorphy on
$\mathbb{C} \setminus \{1\}$ with simple pole residue $\pi$, value $-1$ at $s = 0$, and trivial
zeros at $-1, -2, \dots$ for $q = 0$, the completed functional equation
$\Lambda_q(g, s) = \Lambda_q(g, 1 - s)$, the Gamma-ratio functional equation, right
$\mathrm{SO}_2(\mathbb{R})$-equivariance, and left $\mathrm{SL}_2(\mathbb{Z})$-invariance across
the entire domain of continuation.

## Main declarations

- `ModularForm.realAnalyticEisensteinCompleted`, `ModularForm.realAnalyticEisensteinCompleted_def`:
  the completed function $\Lambda_q(g, s)$.
- `ModularForm.sharpRealAnalyticEisensteinCont`, `ModularForm.sharpRealAnalyticEisensteinCont_def`:
  the analytic continuation $E^\sharp_{\mathrm{cont}}.f_q(g, s)$.
- `ModularForm.realAnalyticEisensteinCompleted_eq_gamma_mul_sharpOne`,
  `ModularForm.sharpRealAnalyticEisensteinCont_eq_sharpRealAnalyticEisensteinOne`,
  `ModularForm.det_cpow_mul_sharpRealAnalyticEisensteinCont_eq`: convergence agreement on
  $\mathrm{Re}(s) > 1$.
- `ModularForm.differentiable_realAnalyticEisensteinCompleted`,
  `ModularForm.differentiable_sharpRealAnalyticEisensteinCont`,
  `ModularForm.differentiableAt_sharpRealAnalyticEisensteinCont`,
  `ModularForm.sharpRealAnalyticEisensteinCont_trivial_zero_of_even_ne_zero`,
  `ModularForm.sharpRealAnalyticEisensteinCont_zero_at_zero`,
  `ModularForm.sharpRealAnalyticEisensteinCont_zero_at_neg_nat_add_one`,
  `ModularForm.sharpRealAnalyticEisensteinCont_zero_residue`,
  `ModularForm.differentiable_sub_one_mul_sharpRealAnalyticEisensteinCont_zero`,
  `ModularForm.differentiable_sharpRealAnalyticEisensteinCont_zero_sub_pole`: holomorphy,
  trivial zeros, and pole behavior.
- `ModularForm.realAnalyticEisensteinCompleted_functional_equation`,
  `ModularForm.sharpRealAnalyticEisensteinCont_functional_equation`: completed and Gamma-ratio
  functional equations.
- `ModularForm.realAnalyticEisensteinCompleted_mul_rotation`,
  `ModularForm.sharpRealAnalyticEisensteinCont_mul_rotation`,
  `ModularForm.sharpRealAnalyticEisensteinCont_SL_mul`,
  `ModularForm.sharpRealAnalyticEisensteinCont_SL_eq_one`: automorphic equivariance and
  left $\mathrm{SL}_2(\mathbb{Z})$-invariance across the domain of continuation.

## References

* Michael Montoro, *The Hlawka Zeta Function as a Respectable Object*, arXiv:1810.00382 (2018)
  (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Module Set Submodule UpperHalfPlane
open scoped FourierTransform MatrixGroups Real RealInnerProductSpace SchwartzMap Topology
open scoped UpperHalfPlane

namespace ModularForm

/-! ### 3. Analytic Continuation, Completed Symmetry, and Functional Equations -/

/-- The completed real-analytic Eisenstein function `Λ_q(g, s)` for all `q : ℤ`, `g : GL(2, ℝ)⁺`,
and `s : ℂ`: `0` when `q` is odd, `epsteinCompleted u_z s` when `q = 0`, and the Mellin transform
of `harmonicThetaSign` with prefactor `π^m y^(-m) e^{iqθ}` when `q = ±2m` is nonzero even. -/
def realAnalyticEisensteinCompleted (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) : ℂ := by
  classical
  exact if Odd q then 0
  else if q = 0 then Matrix.epsteinCompleted (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s
  else
    (Real.pi : ℂ) ^ (q.natAbs / 2) * (iwasawaY g : ℂ) ^ (-(q.natAbs / 2 : ℤ)) *
      (iwasawaRotFactor g) ^ q *
      mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) (q.natAbs / 2))
        (s + (q.natAbs / 2 : ℕ))

/-- Definitional equation for `ModularForm.realAnalyticEisensteinCompleted`. -/
theorem realAnalyticEisensteinCompleted_def (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) :
    realAnalyticEisensteinCompleted q g s = by
      classical
      exact if Odd q then 0
      else if q = 0 then Matrix.epsteinCompleted (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s
      else
        (Real.pi : ℂ) ^ (q.natAbs / 2) * (iwasawaY g : ℂ) ^ (-(q.natAbs / 2 : ℤ)) *
          (iwasawaRotFactor g) ^ q *
          mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) (q.natAbs / 2))
            (s + (q.natAbs / 2 : ℕ)) := by
  classical
  rfl

@[simp]
theorem realAnalyticEisensteinCompleted_of_odd {q : ℤ} (hq : Odd q) (g : GL(2, ℝ)⁺) (s : ℂ) :
    realAnalyticEisensteinCompleted q g s = 0 := by
  classical
  rw [realAnalyticEisensteinCompleted_def, ite_eq_left_iff.mpr (fun h ↦ (h hq).elim)]

@[simp]
theorem realAnalyticEisensteinCompleted_zero (g : GL(2, ℝ)⁺) (s : ℂ) :
    realAnalyticEisensteinCompleted 0 g s =
      Matrix.epsteinCompleted (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s := by
  classical
  have hnot : ¬ Odd (0 : ℤ) := by decide
  rw [realAnalyticEisensteinCompleted_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Evaluation of `realAnalyticEisensteinCompleted` at nonzero even weight `q`. -/
theorem realAnalyticEisensteinCompleted_of_even_ne_zero {q : ℤ} (hq : Even q) (hq0 : q ≠ 0)
    (g : GL(2, ℝ)⁺) (s : ℂ) :
    realAnalyticEisensteinCompleted q g s =
      (Real.pi : ℂ) ^ (q.natAbs / 2) * (iwasawaY g : ℂ) ^ (-(q.natAbs / 2 : ℤ)) *
        (iwasawaRotFactor g) ^ q *
        mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) (q.natAbs / 2))
          (s + (q.natAbs / 2 : ℕ)) := by
  classical
  have hnot : ¬ Odd q := Int.not_odd_iff_even.mpr hq
  rw [realAnalyticEisensteinCompleted_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hq0 h).elim)]

/-- The analytic continuation `E^♯_{cont}.f_q(g, s)` of the normalized real-analytic Eisenstein
series across all `q : ℤ` and `s : ℂ`. -/
def sharpRealAnalyticEisensteinCont (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) : ℂ := by
  classical
  exact if Odd q then 0
  else if q = 0 then Matrix.epsteinZetaCont (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s
  else
    (Real.pi : ℂ) ^ s * (Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ *
      realAnalyticEisensteinCompleted q g s

/-- Definitional equation for `ModularForm.sharpRealAnalyticEisensteinCont`. -/
theorem sharpRealAnalyticEisensteinCont_def (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) :
    sharpRealAnalyticEisensteinCont q g s = by
      classical
      exact if Odd q then 0
      else if q = 0 then Matrix.epsteinZetaCont (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s
      else
        (Real.pi : ℂ) ^ s * (Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ *
          realAnalyticEisensteinCompleted q g s := by
  classical
  rfl

@[simp]
theorem sharpRealAnalyticEisensteinCont_of_odd {q : ℤ} (hq : Odd q) (g : GL(2, ℝ)⁺) (s : ℂ) :
    sharpRealAnalyticEisensteinCont q g s = 0 := by
  classical
  rw [sharpRealAnalyticEisensteinCont_def, ite_eq_left_iff.mpr (fun h ↦ (h hq).elim)]

@[simp]
theorem sharpRealAnalyticEisensteinCont_zero (g : GL(2, ℝ)⁺) (s : ℂ) :
    sharpRealAnalyticEisensteinCont 0 g s =
      Matrix.epsteinZetaCont (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s := by
  classical
  have hnot : ¬ Odd (0 : ℤ) := by decide
  rw [sharpRealAnalyticEisensteinCont_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Evaluation of `sharpRealAnalyticEisensteinCont` at nonzero even weight `q`. -/
theorem sharpRealAnalyticEisensteinCont_of_even_ne_zero {q : ℤ} (hq : Even q) (hq0 : q ≠ 0)
    (g : GL(2, ℝ)⁺) (s : ℂ) :
    sharpRealAnalyticEisensteinCont q g s =
      (Real.pi : ℂ) ^ s * (Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ *
        realAnalyticEisensteinCompleted q g s := by
  classical
  have hnot : ¬ Odd q := Int.not_odd_iff_even.mpr hq
  rw [sharpRealAnalyticEisensteinCont_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hq0 h).elim)]

private lemma even_natAbs_div_two_ge_one {q : ℤ} (hq : Even q) (hq0 : q ≠ 0) :
    1 ≤ q.natAbs / 2 := by
  obtain ⟨k, rfl⟩ := hq
  have hk : k ≠ 0 := fun hk0 ↦ hq0 (by simp [hk0])
  omega

private lemma even_two_mul_natAbs_div_two {q : ℤ} (hq : Even q) :
    2 * (q.natAbs / 2) = q.natAbs := by
  obtain ⟨k, rfl⟩ := hq
  omega

private lemma even_q_eq_of_pos_or_neg {q : ℤ} (hq : Even q) :
    (0 < q ∧ q = (2 * (q.natAbs / 2) : ℤ)) ∨
      (q ≤ 0 ∧ q = -((2 * (q.natAbs / 2) : ℕ) : ℤ)) := by
  have hnat : 2 * (q.natAbs / 2) = q.natAbs := even_two_mul_natAbs_div_two hq
  rcases lt_or_ge 0 q with hpos | hnonpos
  · left
    refine ⟨hpos, ?_⟩
    have := Int.natAbs_of_nonneg hpos.le
    omega
  · right
    refine ⟨hnonpos, ?_⟩
    have := Int.ofNat_natAbs_of_nonpos hnonpos
    omega

/-- For even `q ≠ 0` and `1 < s.re`, `realAnalyticEisensteinCompleted q g s` equals
`π^(-s) * Γ(s + |q|/2) * E^♯.f_q(g, s)`. -/
theorem realAnalyticEisensteinCompleted_eq_gamma_mul_sharpOne {q : ℤ} (hq : Even q) (hq0 : q ≠ 0)
    (g : GL(2, ℝ)⁺) {s : ℂ} (hs : 1 < s.re) :
    realAnalyticEisensteinCompleted q g s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s + (q.natAbs / 2 : ℕ)) *
        sharpRealAnalyticEisensteinOne q g s := by
  set z : ℍ := g • UpperHalfPlane.I
  set m : ℕ := q.natAbs / 2
  have hm : 1 ≤ m := even_natAbs_div_two_ge_one hq hq0
  have h2m : 2 * m = q.natAbs := even_two_mul_natAbs_div_two hq
  set pos : Bool := decide (0 < q)
  set a : planarLattice z → ℂ := fun v ↦ (if pos then star (v : ℂ) else (v : ℂ)) ^ (2 * m)
  set r : planarLattice z → ℝ := fun v ↦ ‖(v : ℂ)‖ ^ 2 / z.im
  have ha_zero : a 0 = 0 := by
    have h2m_ne : 2 * m ≠ 0 := by omega
    simp [a, h2m_ne]
  have hr_pos : ∀ v : planarLattice z, a v = 0 ∨ 0 < r v := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · exact Or.inl ha_zero
    · refine Or.inr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr ?_)) z.im_pos)
      exact fun h0 ↦ hv (Subtype.ext h0)
  have hre_sm : 0 < (s + (m : ℂ)).re := by
    have : (s + (m : ℂ)).re = s.re + m := by simp
    linarith [show (0 : ℝ) ≤ m by positivity]
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun v : planarLattice z ↦ a v * Real.exp (-Real.pi * r v * t))
        (harmonicThetaSign pos z m t) := by
    intro t ht
    have hhas : HasSum (fun v : planarLattice z ↦
        (if pos then star (v : ℂ) else (v : ℂ)) ^ (2 * m) *
          Complex.exp (-Real.pi * t * ‖(v : ℂ)‖ ^ 2 / z.im))
        (harmonicThetaSign pos z m t) := by
      cases pos
      · simpa [harmonicThetaSign_false, harmonicThetaNeg_def] using
          (summable_harmonicThetaNeg z m ht).hasSum
      · simpa [harmonicThetaSign_true, harmonicThetaPos_def] using
          (summable_harmonicThetaPos z m ht).hasSum
    refine hhas.congr_fun fun v ↦ ?_
    simp only [a, r, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have h_sum : Summable fun v : planarLattice z ↦ ‖a v‖ / (r v) ^ (s.re + m) := by
    have hnorm : Summable fun v : planarLattice z ↦ ‖(v : ℂ)‖ ^ (-2 * s.re) := by
      refine ZLattice.summable_norm_rpow (L := planarLattice z) (-2 * s.re) ?_
      rw [rank_planarLattice]
      push_cast
      linarith
    refine (hnorm.mul_left (z.im ^ (s.re + m))).of_nonneg_of_le (fun _ ↦ by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [ha_zero, norm_zero, zero_div]
      positivity
    · have hv_ne : (v : ℂ) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
      have hv_pos : 0 < ‖(v : ℂ)‖ := norm_pos_iff.mpr hv_ne
      have hnorm_a : ‖a v‖ = ‖(v : ℂ)‖ ^ (2 * m) := by
        dsimp only [a]
        cases pos <;> simp
      rw [hnorm_a]
      simp only [r]
      rw [Real.div_rpow (sq_nonneg _) z.im_pos.le, div_div_eq_mul_div, div_le_iff₀
        (Real.rpow_pos_of_pos (sq_pos_of_pos hv_pos) _)]
      rw [← Real.rpow_natCast ‖(v : ℂ)‖ (2 * m), ← Real.rpow_natCast ‖(v : ℂ)‖ 2,
        ← Real.rpow_mul hv_pos.le, mul_assoc, ← Real.rpow_add hv_pos]
      have hexp : (-2 * s.re) + (2 : ℕ) * (s.re + (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, mul_comm]
  have hmellin :
      HasSum (fun v : planarLattice z ↦
          (Real.pi : ℂ) ^ (-(s + (m : ℂ))) * Complex.Gamma (s + (m : ℂ)) * a v /
            (r v : ℂ) ^ (s + (m : ℂ)))
        (mellin (harmonicThetaSign pos z m) (s + (m : ℂ))) := by
    have hres := hasSum_mellin_pi_mul hr_pos hre_sm hF h_sum
    simpa only [Complex.add_re, Complex.natCast_re] using hres
  have hsub_mellin :
      mellin (harmonicThetaSign pos z m) (s + (m : ℂ)) =
        (Real.pi : ℂ) ^ (-(s + (m : ℂ))) * Complex.Gamma (s + (m : ℂ)) *
          ((z.im : ℂ) ^ (s + (m : ℂ)) *
            ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
              (if pos then star ((v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ))
                else (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)) ^ (2 * m) *
                (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s - 2 * (m : ℂ))) := by
    rw [← hmellin.tsum_eq, ← (planarLatticeEquiv z).toEquiv.tsum_eq]
    simp only [LinearEquiv.coe_toEquiv]
    have hzero_drop :
        (∑' v : Fin 2 → ℤ,
            (Real.pi : ℂ) ^ (-(s + (m : ℂ))) * Complex.Gamma (s + (m : ℂ)) *
              a (planarLatticeEquiv z v) / (r (planarLatticeEquiv z v) : ℂ) ^ (s + (m : ℂ))) =
          ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
            (Real.pi : ℂ) ^ (-(s + (m : ℂ))) * Complex.Gamma (s + (m : ℂ)) *
              a (planarLatticeEquiv z v.val) /
                (r (planarLatticeEquiv z v.val) : ℂ) ^ (s + (m : ℂ)) := by
      refine (tsum_subtype_eq_of_support_subset (s := {v : Fin 2 → ℤ | v ≠ 0}) fun v hv ↦ ?_
        ).symm.trans (tsum_congr fun _ ↦ rfl)
      intro hv0
      apply hv
      simp [hv0, ha_zero]
    rw [hzero_drop, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    set w : ℂ := (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)
    have hv_real : (fun i : Fin 2 ↦ (v.val i : ℝ)) ≠ 0 := by
      intro h0
      apply v.property
      ext i
      exact Int.cast_eq_zero.mp (congrFun h0 i)
    have hw_ne : w ≠ 0 := by simpa [w] using UpperHalfPlane.linear_ne_zero z hv_real
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hy_pos : 0 < z.im := z.im_pos
    have hcoe_v : ((planarLatticeEquiv z v.val : planarLattice z) : ℂ) = w :=
      coe_planarLatticeEquiv_apply z v.val
    have hrcpow : ((r (planarLatticeEquiv z v.val) : ℝ) : ℂ) ^ (s + (m : ℂ)) =
        (‖w‖ : ℂ) ^ (2 * (s + (m : ℂ))) * (z.im : ℂ) ^ (-(s + (m : ℂ))) := by
      have hw_pow : ((‖w‖ ^ 2 : ℝ) : ℂ) ^ (s + (m : ℂ)) = (‖w‖ : ℂ) ^ (2 * (s + (m : ℂ))) := by
        rw [← Real.rpow_two ‖w‖, ← Complex.cpow_mul_ofReal_nonneg hw_pos.le 2 (s + (m : ℂ)),
          Complex.ofReal_ofNat]
      have hy_pow_inv : ((z.im⁻¹ : ℝ) : ℂ) ^ (s + (m : ℂ)) = (z.im : ℂ) ^ (-(s + (m : ℂ))) := by
        rw [Complex.ofReal_inv,
          Complex.inv_cpow _ _
            (by rw [Complex.arg_ofReal_of_nonneg hy_pos.le]; exact Real.pi_pos.ne),
          ← Complex.cpow_neg]
      dsimp only [r]
      rw [hcoe_v, div_eq_mul_inv, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow (sq_nonneg _),
        hw_pow, hy_pow_inv]
    have hdiv_w : ((‖w‖ : ℂ) ^ (2 * (s + (m : ℂ))) * (z.im : ℂ) ^ (-(s + (m : ℂ))))⁻¹ =
        (z.im : ℂ) ^ (s + (m : ℂ)) * (‖w‖ : ℂ) ^ (-2 * s - 2 * (m : ℂ)) := by
      rw [mul_inv, mul_comm, ← Complex.cpow_neg (z.im : ℂ), neg_neg,
        ← Complex.cpow_neg (‖w‖ : ℂ)]
      congr 2
      ring
    simp only [a, hcoe_v, div_eq_mul_inv, hrcpow, hdiv_w]
    ring
  have hs' : 1 < (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2).re := by
    have hEq : ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = s := by ring
    rw [hEq]
    exact hs
  have hsharp := sharpRealAnalyticEisenstein_eq_tsum q hs' g
  have hdet0 : ((g.val.det : ℝ) : ℂ) ^ (((s - 1 / 2) + (-s + 1 / 2)) / 2) = 1 := by
    have h0 : ((s - 1 / 2) + (-s + 1 / 2)) / 2 = 0 := by ring
    rw [h0, Complex.cpow_zero]
  have hy_eq : ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = s := by ring
  have h2s_eq : -((s - 1 / 2) - (-s + 1 / 2) + 1) = -2 * s := by ring
  rw [sharpRealAnalyticEisensteinOne_def, hsharp, hdet0, one_mul, hy_eq, h2s_eq]
  rw [realAnalyticEisensteinCompleted_of_even_ne_zero hq hq0, hsub_mellin]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy_ne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  have hpi_pow : (Real.pi : ℂ) ^ m * (Real.pi : ℂ) ^ (-(s + (m : ℂ))) = (Real.pi : ℂ) ^ (-s) := by
    rw [← Complex.cpow_natCast (Real.pi : ℂ) m, ← Complex.cpow_add _ _ hpi_ne]
    congr 1
    ring
  have hy_pow :
      (iwasawaY g : ℂ) ^ (-(m : ℤ)) * (z.im : ℂ) ^ (s + (m : ℂ)) = (iwasawaY g : ℂ) ^ s := by
    rw [iwasawaY_def]
    change (z.im : ℂ) ^ (-(m : ℤ)) * (z.im : ℂ) ^ (s + (m : ℂ)) = (z.im : ℂ) ^ s
    rw [← Complex.cpow_intCast (z.im : ℂ) (-(m : ℤ)), ← Complex.cpow_add _ _ hy_ne]
    congr 1
    push_cast
    ring
  have hterm_eq : ∀ v : {v : Fin 2 → ℤ // v ≠ 0},
      (if pos then star ((v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ))
        else (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)) ^ (2 * m) *
        (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s - 2 * (m : ℂ)) =
      (((v.val 0 : ℂ) * star (z : ℂ) + (v.val 1 : ℂ)) /
        (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ)) ^ q *
        (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s) := by
    intro v
    set w : ℂ := (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)
    have hv_real : (fun i : Fin 2 ↦ (v.val i : ℝ)) ≠ 0 := by
      intro h0
      apply v.property
      ext i
      exact Int.cast_eq_zero.mp (congrFun h0 i)
    have hw_ne : w ≠ 0 := by simpa [w] using UpperHalfPlane.linear_ne_zero z hv_real
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hstar_w : (v.val 0 : ℂ) * star (z : ℂ) + (v.val 1 : ℂ) = star w := by simp [w]
    have hw_cpow_split : (‖w‖ : ℂ) ^ (-2 * s - 2 * (m : ℂ)) =
        (‖w‖ : ℂ) ^ (-2 * s) * ((‖w‖ : ℂ) ^ (2 * m))⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hnorm_ne, Complex.cpow_neg,
        ← Complex.cpow_natCast (‖w‖ : ℂ) (2 * m)]
      push_cast
      rfl
    rw [hstar_w, hw_cpow_split]
    rcases even_q_eq_of_pos_or_neg hq with ⟨hpos, hq_pos⟩ | ⟨hnonpos, hq_neg⟩
    · have hpos_true : pos = true := decide_eq_true hpos
      have hq_nat : q = ((2 * m : ℕ) : ℤ) := by simpa [m] using hq_pos
      rw [hpos_true, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hq_nat, zpow_natCast, div_pow]
      ring
    · have hpos_false : pos = false := decide_eq_false (not_lt.mpr hnonpos)
      have hq_nat : q = -((2 * m : ℕ) : ℤ) := by simpa [m] using hq_neg
      rw [hpos_false, ite_eq_right_iff.mpr (fun h ↦ Bool.noConfusion h), hq_nat, _root_.zpow_neg,
        zpow_natCast, ← inv_pow (star w / (‖w‖ : ℂ)) (2 * m), inv_div, div_pow]
      have hconj : w * star w = (‖w‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hw_mul : w ^ (2 * m) * ((‖w‖ : ℂ) ^ (2 * m))⁻¹ =
          (‖w‖ : ℂ) ^ (2 * m) / (star w) ^ (2 * m) := by
        have hst_ne : (star w) ^ (2 * m) ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr hw_ne)
        have hn_ne : (‖w‖ : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hnorm_ne
        rw [eq_div_iff hst_ne, mul_right_comm, mul_inv_eq_iff_eq_mul₀ hn_ne, ← mul_pow, hconj,
          ← pow_mul, ← pow_add]
        congr 1
        omega
      calc w ^ (2 * m) * ((‖w‖ : ℂ) ^ (-2 * s) * ((‖w‖ : ℂ) ^ (2 * m))⁻¹)
          = (w ^ (2 * m) * ((‖w‖ : ℂ) ^ (2 * m))⁻¹) * (‖w‖ : ℂ) ^ (-2 * s) := by ring
        _ = (‖w‖ : ℂ) ^ (2 * m) / (star w) ^ (2 * m) * (‖w‖ : ℂ) ^ (-2 * s) := by rw [hw_mul]
  calc (Real.pi : ℂ) ^ m * (iwasawaY g : ℂ) ^ (-(m : ℤ)) * (iwasawaRotFactor g) ^ q *
        ((Real.pi : ℂ) ^ (-(s + (m : ℂ))) * Complex.Gamma (s + (m : ℂ)) *
          ((z.im : ℂ) ^ (s + (m : ℂ)) *
            ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
              (if pos then star ((v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ))
                else (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)) ^ (2 * m) *
                (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s - 2 * (m : ℂ))))
      = ((Real.pi : ℂ) ^ m * (Real.pi : ℂ) ^ (-(s + (m : ℂ)))) * Complex.Gamma (s + (m : ℂ)) *
          (((iwasawaY g : ℂ) ^ (-(m : ℤ)) * (z.im : ℂ) ^ (s + (m : ℂ))) *
            (iwasawaRotFactor g) ^ q *
            ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
              (if pos then star ((v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ))
                else (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)) ^ (2 * m) *
                (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s - 2 * (m : ℂ))) := by ring
    _ = (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s + (m : ℂ)) *
          ((iwasawaY g : ℂ) ^ s * (iwasawaRotFactor g) ^ q *
            ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
              (((v.val 0 : ℂ) * star (z : ℂ) + (v.val 1 : ℂ)) /
                (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ)) ^ q *
                (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-2 * s)) := by
          rw [hpi_pow, hy_pow, tsum_congr hterm_eq]

/-- On `1 < s.re`, `sharpRealAnalyticEisensteinCont q g s` coincides with
`sharpRealAnalyticEisensteinOne q g s` for every `q : ℤ`. -/
theorem sharpRealAnalyticEisensteinCont_eq_sharpRealAnalyticEisensteinOne (q : ℤ) (g : GL(2, ℝ)⁺)
    {s : ℂ} (hs : 1 < s.re) :
    sharpRealAnalyticEisensteinCont q g s = sharpRealAnalyticEisensteinOne q g s := by
  rcases Int.even_or_odd q with hq | hq
  · rcases eq_or_ne q 0 with rfl | hq0
    · rw [sharpRealAnalyticEisensteinCont_zero,
        sharpRealAnalyticEisensteinOne_zero_eq_epsteinZeta g hs,
        Matrix.epsteinZetaCont_eq_epsteinZeta (epsteinLatticeMatrix_posDef _)]
      simpa using hs
    · rw [sharpRealAnalyticEisensteinCont_of_even_ne_zero hq hq0,
        realAnalyticEisensteinCompleted_eq_gamma_mul_sharpOne hq hq0 g hs]
      have hre : 0 < (s + (q.natAbs / 2 : ℕ)).re := by
        have : (s + (q.natAbs / 2 : ℕ)).re = s.re + (q.natAbs / 2 : ℕ) := by simp
        linarith [show (0 : ℝ) ≤ (q.natAbs / 2 : ℕ) by positivity]
      have hG : Complex.Gamma (s + (q.natAbs / 2 : ℕ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
      have hpi : (Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), add_neg_cancel,
          Complex.cpow_zero]
      calc (Real.pi : ℂ) ^ s * (Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ *
            ((Real.pi : ℂ) ^ (-s) * Complex.Gamma (s + (q.natAbs / 2 : ℕ)) *
              sharpRealAnalyticEisensteinOne q g s)
          = ((Real.pi : ℂ) ^ s * (Real.pi : ℂ) ^ (-s)) *
              ((Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ *
                Complex.Gamma (s + (q.natAbs / 2 : ℕ))) *
              sharpRealAnalyticEisensteinOne q g s := by ring
        _ = sharpRealAnalyticEisensteinOne q g s := by
            rw [hpi, inv_mul_cancel₀ hG, one_mul, one_mul]
  · rw [sharpRealAnalyticEisensteinCont_of_odd hq, sharpRealAnalyticEisensteinOne_def,
      sharpRealAnalyticEisenstein_eq_zero_of_odd hq]

/-- Relation to the two-variable normalized series `sharpRealAnalyticEisenstein q s₁ s₂ g` on
`1 < ((s₁ - s₂ + 1) / 2).re`. -/
theorem det_cpow_mul_sharpRealAnalyticEisensteinCont_eq (q : ℤ) (g : GL(2, ℝ)⁺) {s₁ s₂ : ℂ}
    (hs : 1 < ((s₁ - s₂ + 1) / 2).re) :
    ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) *
        sharpRealAnalyticEisensteinCont q g ((s₁ - s₂ + 1) / 2) =
      sharpRealAnalyticEisenstein q s₁ s₂ g := by
  rw [sharpRealAnalyticEisensteinCont_eq_sharpRealAnalyticEisensteinOne q g hs,
    ← sharpRealAnalyticEisenstein_eq_det_cpow_mul_one]

/-- For nonzero `q : ℤ`, `realAnalyticEisensteinCompleted q g` is entire on `ℂ`. -/
theorem differentiable_realAnalyticEisensteinCompleted {q : ℤ} (hq : q ≠ 0) (g : GL(2, ℝ)⁺) :
    Differentiable ℂ (realAnalyticEisensteinCompleted q g) := by
  rcases Int.even_or_odd q with hev | hodd
  · set m : ℕ := q.natAbs / 2
    have hm : 1 ≤ m := even_natAbs_div_two_ge_one hev hq
    let P := harmonicThetaWeakFEPair (decide (0 < q)) (g • UpperHalfPlane.I) hm
    have hP : IsStrongFEPair P := isStrongFEPair_harmonicThetaWeakFEPair _ _ hm
    have hΛ : Differentiable ℂ fun s : ℂ ↦
        mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m) (s + (m : ℕ)) := by
      have hm_eq : (fun s : ℂ ↦ P.Λ (s + (m : ℕ))) = fun s : ℂ ↦
          mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m) (s + (m : ℕ)) := by
        ext s
        exact congrFun hP.Λ_eq (s + (m : ℕ))
      rw [← hm_eq]
      exact hP.differentiable_Λ.comp (differentiable_id.add_const _)
    have hfun : realAnalyticEisensteinCompleted q g = fun s : ℂ ↦
        (Real.pi : ℂ) ^ m * (iwasawaY g : ℂ) ^ (-(m : ℤ)) * (iwasawaRotFactor g) ^ q *
          mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m) (s + (m : ℕ)) := by
      ext s
      exact realAnalyticEisensteinCompleted_of_even_ne_zero hev hq g s
    rw [hfun]
    exact hΛ.const_mul _
  · have hfun : realAnalyticEisensteinCompleted q g = fun _ ↦ 0 := by
      ext s
      exact realAnalyticEisensteinCompleted_of_odd hodd g s
    rw [hfun]
    exact differentiable_const 0

/-- For nonzero `q : ℤ`, `sharpRealAnalyticEisensteinCont q g` is entire on `ℂ`. -/
theorem differentiable_sharpRealAnalyticEisensteinCont {q : ℤ} (hq : q ≠ 0) (g : GL(2, ℝ)⁺) :
    Differentiable ℂ (sharpRealAnalyticEisensteinCont q g) := by
  rcases Int.even_or_odd q with hev | hodd
  · have hfun : sharpRealAnalyticEisensteinCont q g = fun s : ℂ ↦
        (Real.pi : ℂ) ^ s * (Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ *
          realAnalyticEisensteinCompleted q g s := by
      ext s
      exact sharpRealAnalyticEisensteinCont_of_even_ne_zero hev hq g s
    rw [hfun]
    have hpi : Differentiable ℂ fun s : ℂ ↦ (Real.pi : ℂ) ^ s :=
      Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hgam : Differentiable ℂ fun s : ℂ ↦ (Complex.Gamma (s + (q.natAbs / 2 : ℕ)))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)
    exact (hpi.mul hgam).mul (differentiable_realAnalyticEisensteinCompleted hq g)
  · have hfun : sharpRealAnalyticEisensteinCont q g = fun _ ↦ 0 := by
      ext s
      exact sharpRealAnalyticEisensteinCont_of_odd hodd g s
    rw [hfun]
    exact differentiable_const 0

/-- Trivial zeros of `sharpRealAnalyticEisensteinCont q g` at `-n - |q|/2` for even `q ≠ 0`. -/
theorem sharpRealAnalyticEisensteinCont_trivial_zero_of_even_ne_zero {q : ℤ} (hq : Even q)
    (hq0 : q ≠ 0) (g : GL(2, ℝ)⁺) (n : ℕ) :
    sharpRealAnalyticEisensteinCont q g (-(n : ℂ) - (q.natAbs / 2 : ℕ)) = 0 := by
  rw [sharpRealAnalyticEisensteinCont_of_even_ne_zero hq hq0]
  have harg : (-(n : ℂ) - (q.natAbs / 2 : ℕ)) + (q.natAbs / 2 : ℕ) = -(n : ℂ) := by ring
  rw [harg, Complex.Gamma_neg_nat_eq_zero, _root_.inv_zero, mul_zero, zero_mul]

/-- Holomorphy of `sharpRealAnalyticEisensteinCont 0 g` on `ℂ \ {1}`. -/
theorem differentiableAt_sharpRealAnalyticEisensteinCont_zero (g : GL(2, ℝ)⁺) {s : ℂ}
    (hs : s ≠ 1) : DifferentiableAt ℂ (sharpRealAnalyticEisensteinCont 0 g) s := by
  have hfun : sharpRealAnalyticEisensteinCont 0 g =
      Matrix.epsteinZetaCont (epsteinLatticeMatrix (g • UpperHalfPlane.I)) := by
    ext w
    exact sharpRealAnalyticEisensteinCont_zero g w
  rw [hfun]
  exact Matrix.differentiableAt_epsteinZetaCont (epsteinLatticeMatrix_posDef _)
    (by simpa using hs)

/-- Holomorphy of `sharpRealAnalyticEisensteinCont q g` whenever `q ≠ 0` or `s ≠ 1`. -/
theorem differentiableAt_sharpRealAnalyticEisensteinCont {q : ℤ} (g : GL(2, ℝ)⁺) {s : ℂ}
    (hqs : q ≠ 0 ∨ s ≠ 1) : DifferentiableAt ℂ (sharpRealAnalyticEisensteinCont q g) s := by
  rcases hqs with hq | hs
  · exact (differentiable_sharpRealAnalyticEisensteinCont hq g) s
  · rcases eq_or_ne q 0 with rfl | hq
    · exact differentiableAt_sharpRealAnalyticEisensteinCont_zero g hs
    · exact (differentiable_sharpRealAnalyticEisensteinCont hq g) s

/-- Special value at `s = 0` for `q = 0`: `E^♯_{cont}.f_0(g, 0) = -1`. -/
@[grind =]
theorem sharpRealAnalyticEisensteinCont_zero_at_zero (g : GL(2, ℝ)⁺) :
    sharpRealAnalyticEisensteinCont 0 g 0 = -1 := by
  rw [sharpRealAnalyticEisensteinCont_zero,
    Matrix.epsteinZetaCont_zero (epsteinLatticeMatrix_posDef _)]

/-- Trivial zeros at negative integers `-(n + 1)` for `q = 0`. -/
theorem sharpRealAnalyticEisensteinCont_zero_at_neg_nat_add_one (g : GL(2, ℝ)⁺) (n : ℕ) :
    sharpRealAnalyticEisensteinCont 0 g (-((n + 1 : ℕ) : ℂ)) = 0 := by
  rw [sharpRealAnalyticEisensteinCont_zero,
    Matrix.epsteinZetaCont_neg_nat_add_one (epsteinLatticeMatrix_posDef _) n]

/-- Simple pole residue at `s = 1` for `q = 0`:
`lim_{s → 1} (s - 1) * E^♯_{cont}.f_0(g, s) = π`. -/
theorem sharpRealAnalyticEisensteinCont_zero_residue (g : GL(2, ℝ)⁺) :
    Tendsto (fun s : ℂ ↦ (s - 1) * sharpRealAnalyticEisensteinCont 0 g s)
      (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) := by
  have hfun : (fun s : ℂ ↦ (s - 1) * sharpRealAnalyticEisensteinCont 0 g s) =
      fun s : ℂ ↦ (s - ((2 : ℕ) : ℂ) / 2) *
        Matrix.epsteinZetaCont (epsteinLatticeMatrix (g • UpperHalfPlane.I)) s := by
    ext s
    rw [sharpRealAnalyticEisensteinCont_zero]
    norm_num
  have hres := Matrix.epsteinZetaCont_residue (epsteinLatticeMatrix_posDef (g • UpperHalfPlane.I))
  have hlim : (Real.pi : ℂ) ^ (((2 : ℕ) : ℂ) / 2) /
      (Complex.Gamma (((2 : ℕ) : ℂ) / 2) *
        (Real.sqrt (epsteinLatticeMatrix (g • UpperHalfPlane.I)).det : ℂ)) = (Real.pi : ℂ) := by
    rw [det_epsteinLatticeMatrix]
    norm_num [Complex.Gamma_one]
  rw [hfun]
  simpa [hlim] using hres

/-- Removing the simple pole at `s = 1` by multiplying by `s - 1` (and assigning the value `π` at
`s = 1`) yields an entire function for `q = 0`. -/
theorem differentiable_sub_one_mul_sharpRealAnalyticEisensteinCont_zero (g : GL(2, ℝ)⁺) :
    Differentiable ℂ
      (Function.update (fun s : ℂ ↦ (s - 1) * sharpRealAnalyticEisensteinCont 0 g s) 1
        (Real.pi : ℂ)) := by
  set f : ℂ → ℂ := fun s ↦ (s - 1) * sharpRealAnalyticEisensteinCont 0 g s
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ {1}) := fun s hs ↦
    ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_sharpRealAnalyticEisensteinCont_zero g hs.2)).differentiableWithinAt
  have hlim := sharpRealAnalyticEisensteinCont_zero_residue g
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] 1) fun s : ℂ ↦ ‖f s - f 1‖ :=
    (hlim.sub tendsto_const_nhds).norm.isBoundedUnder_le
  have ho : (fun s : ℂ ↦ f s - f 1) =o[𝓝[≠] 1] fun s : ℂ ↦ (s - 1)⁻¹ :=
    IsBoundedUnder.isLittleO_sub_self_inv hbd
  have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO (s := Set.univ) Filter.univ_mem
    hf_diff ho
  rw [hlim.limUnder_eq] at hrem
  exact differentiableOn_univ.mp hrem

/-- Existence of the finite limit of `E^♯_{cont}.f_0(g, s) - π / (s - 1)` as `s → 1`. -/
theorem tendsto_sharpRealAnalyticEisensteinCont_zero_sub_pole (g : GL(2, ℝ)⁺) :
    ∃ L : ℂ, Tendsto (fun s : ℂ ↦ sharpRealAnalyticEisensteinCont 0 g s - Real.pi / (s - 1))
      (𝓝[≠] 1) (𝓝 L) := by
  set z : ℍ := g • UpperHalfPlane.I
  set u := epsteinLatticeMatrix z
  have hu : u.PosDef := epsteinLatticeMatrix_posDef z
  let P := Matrix.epsteinWeakFEPair hu
  let h : ℂ → ℂ := fun s ↦ (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹
  have hh_diff : DifferentiableAt ℂ h 1 := by
    have hpi : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ s) 1 :=
      (Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) 1
    exact hpi.mul (Complex.differentiable_one_div_Gamma 1)
  have hh_tend : Tendsto h (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) := by
    have h1 : h 1 = (Real.pi : ℂ) := by simp [h, Complex.Gamma_one]
    exact h1 ▸ hh_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun s : ℂ ↦ (h s - h 1) / (s - 1)) (𝓝[≠] 1) (𝓝 (deriv h 1)) := by
    have hder := hasDerivAt_iff_tendsto_slope.mp hh_diff.hasDerivAt
    refine hder.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field]
  have hΛ_eq : ∀ s : ℂ, s ≠ 1 → Matrix.epsteinCompleted u s - 1 / (s - 1) = P.Λ₀ s - 1 / s := by
    intro s hs1
    rw [Matrix.epsteinCompleted_def hu, WeakFEPair.Λ]
    have hdet : u.det = 1 := det_epsteinLatticeMatrix z
    simp only [P, Matrix.epsteinWeakFEPair_f₀, Matrix.epsteinWeakFEPair_g₀,
      Matrix.epsteinWeakFEPair_k, Matrix.epsteinWeakFEPair_ε, hdet, Real.sqrt_one,
      Complex.ofReal_one, inv_one, smul_eq_mul, mul_one, Nat.cast_ofNat]
    norm_num
    have hs1_nz : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs1_nz]
    ring
  have hΛ_tend : Tendsto (fun s : ℂ ↦ Matrix.epsteinCompleted u s - 1 / (s - 1)) (𝓝[≠] 1)
      (𝓝 (P.Λ₀ 1 - 1)) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ P.Λ₀ s - 1 / s) 1 :=
      (P.differentiable_Λ₀ 1).continuousAt.sub (continuousAt_const.div continuousAt_id one_ne_zero)
    have hlim1 : (P.Λ₀ 1 - 1 / (1 : ℂ)) = P.Λ₀ 1 - 1 := by norm_num
    refine (hlim1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hΛ_eq s hs).symm
  refine ⟨(Real.pi : ℂ) * (P.Λ₀ 1 - 1) + deriv h 1, ?_⟩
  refine ((hh_tend.mul hΛ_tend).add hslope).congr' ?_
  filter_upwards [inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds one_ne_zero))] with s hs
  have hs1 : s ≠ 1 := hs.1
  have hs0 : s ≠ 0 := hs.2
  have hE : sharpRealAnalyticEisensteinCont 0 g s = h s * Matrix.epsteinCompleted u s := by
    rw [sharpRealAnalyticEisensteinCont_zero, Matrix.epsteinZetaCont_apply_of_ne_zero hu hs0]
    simp only [h, div_eq_mul_inv, mul_inv, Complex.cpow_neg, inv_inv]
    ring
  have hh1 : h 1 = (Real.pi : ℂ) := by simp [h, Complex.Gamma_one]
  rw [hE, hh1]
  have hs1_nz : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1_nz]
  ring

/-- Subtracting the principal part `π / (s - 1)` from `E^♯_{cont}.f_0(g, s)` and assigning its
limit at `s = 1` yields an entire function on `ℂ`. -/
theorem differentiable_sharpRealAnalyticEisensteinCont_zero_sub_pole (g : GL(2, ℝ)⁺) :
    Differentiable ℂ
      (Function.update
        (fun s : ℂ ↦ sharpRealAnalyticEisensteinCont 0 g s - Real.pi / (s - 1)) 1
        (limUnder (𝓝[≠] 1)
          (fun s : ℂ ↦ sharpRealAnalyticEisensteinCont 0 g s - Real.pi / (s - 1)))) := by
  set f : ℂ → ℂ := fun s ↦ sharpRealAnalyticEisensteinCont 0 g s - Real.pi / (s - 1)
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ {1}) := fun s hs ↦
    ((differentiableAt_sharpRealAnalyticEisensteinCont_zero g hs.2).sub
      ((differentiableAt_const _).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hs.2))).differentiableWithinAt
  obtain ⟨L, hL⟩ := tendsto_sharpRealAnalyticEisensteinCont_zero_sub_pole g
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] 1) fun s : ℂ ↦ ‖f s - f 1‖ :=
    (hL.sub tendsto_const_nhds).norm.isBoundedUnder_le
  have ho : (fun s : ℂ ↦ f s - f 1) =o[𝓝[≠] 1] fun s : ℂ ↦ (s - 1)⁻¹ :=
    IsBoundedUnder.isLittleO_sub_self_inv hbd
  have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO (s := Set.univ) Filter.univ_mem
    hf_diff ho
  exact differentiableOn_univ.mp hrem

private lemma epsteinTheta_inv_epsteinLatticeMatrix (z : ℍ) (t : ℝ) :
    Matrix.epsteinTheta (epsteinLatticeMatrix z)⁻¹ t =
      Matrix.epsteinTheta (epsteinLatticeMatrix z) t := by
  let S_neg : SL(2, ℤ) := -ModularGroup.S
  set J : Matrix (Fin 2) (Fin 2) ℤ := S_neg.val
  set J_inv : Matrix (Fin 2) (Fin 2) ℤ := (S_neg⁻¹).val
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun x ↦ J *ᵥ x
      invFun := fun x ↦ J_inv *ᵥ x
      left_inv := fun x ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h1 : J_inv * J = 1 := by
          dsimp only [J, J_inv]
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [h1, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h1 : J * J_inv = 1 := by
          dsimp only [J, J_inv]
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [h1, Matrix.one_mulVec] }
  rw [Matrix.epsteinTheta_def, Matrix.epsteinTheta_def]
  symm
  rw [← e.tsum_eq]
  symm
  refine tsum_congr fun x ↦ ?_
  rw [inv_epsteinLatticeMatrix]
  set J_R : Matrix (Fin 2) (Fin 2) ℝ :=
    ((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ)
  have hJx : (fun i : Fin 2 ↦ ((e x i : ℤ) : ℝ)) = J_R *ᵥ (fun i : Fin 2 ↦ (x i : ℝ)) := by
    have hS : ((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    have hJR : J_R = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := by
      ext i j
      change (((-ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) = _
      rw [hS]
      fin_cases i <;> fin_cases j <;> simp
    ext i
    have hJ : J = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := hS
    fin_cases i <;>
      simp [e, hJ, hJR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hquad :
      dotProduct (fun i : Fin 2 ↦ (x i : ℝ))
          ((J_Rᵀ * epsteinLatticeMatrix z * J_R) *ᵥ fun i : Fin 2 ↦ (x i : ℝ)) =
        dotProduct (fun i : Fin 2 ↦ ((e x i : ℤ) : ℝ))
          (epsteinLatticeMatrix z *ᵥ fun i : Fin 2 ↦ ((e x i : ℤ) : ℝ)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← hJx]
  change Real.exp (-Real.pi * t * dotProduct (fun i : Fin 2 ↦ (x i : ℝ))
      ((J_Rᵀ * epsteinLatticeMatrix z * J_R) *ᵥ fun i : Fin 2 ↦ (x i : ℝ))) = _
  rw [hquad]

/-- **Completed functional equation**: `Λ_q(g, s) = Λ_q(g, 1 - s)` for all `q : ℤ`,
`g : GL(2, ℝ)⁺`, and `s : ℂ`. -/
theorem realAnalyticEisensteinCompleted_functional_equation (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) :
    realAnalyticEisensteinCompleted q g s = realAnalyticEisensteinCompleted q g (1 - s) := by
  rcases Int.even_or_odd q with hq | hq
  · rcases eq_or_ne q 0 with rfl | hq0
    · set z : ℍ := g • UpperHalfPlane.I
      set u := epsteinLatticeMatrix z
      have hu : u.PosDef := epsteinLatticeMatrix_posDef z
      have hdet : u.det = 1 := det_epsteinLatticeMatrix z
      have hdet_inv : u⁻¹.det = 1 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet, inv_one]
      have hf_modif :
          (Matrix.epsteinWeakFEPair hu.inv).f_modif = (Matrix.epsteinWeakFEPair hu).f_modif := by
        ext t
        have hf_eq : (Matrix.epsteinWeakFEPair hu.inv).f = (Matrix.epsteinWeakFEPair hu).f := by
          ext r
          rw [Matrix.epsteinWeakFEPair_f, Matrix.epsteinWeakFEPair_f]
          dsimp [u]
          rw [epsteinTheta_inv_epsteinLatticeMatrix]
        have hg_eq : (Matrix.epsteinWeakFEPair hu.inv).g = (Matrix.epsteinWeakFEPair hu).g := by
          have hu_inv_inv : u⁻¹⁻¹ = u :=
            Matrix.nonsing_inv_nonsing_inv u
              (isUnit_iff_ne_zero.mpr (by rw [hdet]; exact one_ne_zero))
          ext r
          rw [Matrix.epsteinWeakFEPair_g, Matrix.epsteinWeakFEPair_g, hu_inv_inv]
          dsimp [u]
          rw [epsteinTheta_inv_epsteinLatticeMatrix]
        have hε_eq : (Matrix.epsteinWeakFEPair hu.inv).ε = (Matrix.epsteinWeakFEPair hu).ε := by
          simp [hdet, hdet_inv]
        simp only [WeakFEPair.f_modif, Pi.add_apply, hf_eq, Matrix.epsteinWeakFEPair_f₀,
          Matrix.epsteinWeakFEPair_g₀, Matrix.epsteinWeakFEPair_k, hε_eq]
      have hcomp_inv : Matrix.epsteinCompleted u⁻¹ (1 - s) = Matrix.epsteinCompleted u (1 - s) := by
        rw [Matrix.epsteinCompleted_def hu.inv, Matrix.epsteinCompleted_def hu,
          WeakFEPair.Λ, WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.Λ₀, hf_modif]
        simp [hdet, hdet_inv]
      have hfe := Matrix.epsteinCompleted_functional_equation hu (1 - s)
      have hs_eq : ((2 : ℕ) : ℂ) / 2 - (1 - s) = s := by
        push_cast
        ring
      rw [hs_eq] at hfe
      rw [realAnalyticEisensteinCompleted_zero, realAnalyticEisensteinCompleted_zero]
      change Matrix.epsteinCompleted u s = Matrix.epsteinCompleted u (1 - s)
      rw [hfe, hdet, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, hcomp_inv]
    · set m : ℕ := q.natAbs / 2
      have hm : 1 ≤ m := even_natAbs_div_two_ge_one hq hq0
      let P := harmonicThetaWeakFEPair (decide (0 < q)) (g • UpperHalfPlane.I) hm
      have hP : IsStrongFEPair P := isStrongFEPair_harmonicThetaWeakFEPair _ _ hm
      have hfe := P.functional_equation (1 - s + (m : ℕ))
      have hk_sub : (P.k : ℂ) - (1 - s + (m : ℕ)) = s + (m : ℕ) := by
        simp only [P, harmonicThetaWeakFEPair_k]
        push_cast
        ring
      have hΛ_eq : P.Λ (s + (m : ℕ)) = P.symm.Λ (1 - s + (m : ℕ)) := by
        rw [← hk_sub, hfe]
        simp only [P, harmonicThetaWeakFEPair_ε, one_smul]
      have hmellin_eq :
          mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m) (s + (m : ℕ)) =
            mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m)
              (1 - s + (m : ℕ)) := by
        have h1 : P.Λ (s + (m : ℕ)) =
            mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m) (s + (m : ℕ)) :=
          congrFun hP.Λ_eq (s + (m : ℕ))
        have h2 : P.symm.Λ (1 - s + (m : ℕ)) =
            mellin (harmonicThetaSign (decide (0 < q)) (g • UpperHalfPlane.I) m)
              (1 - s + (m : ℕ)) :=
          congrFun hP.symm_Λ_eq (1 - s + (m : ℕ))
        rw [← h1, ← h2, hΛ_eq]
      rw [realAnalyticEisensteinCompleted_of_even_ne_zero hq hq0,
        realAnalyticEisensteinCompleted_of_even_ne_zero hq hq0, hmellin_eq]
  · rw [realAnalyticEisensteinCompleted_of_odd hq, realAnalyticEisensteinCompleted_of_odd hq]

/-- **Gamma-ratio functional equation**: for every `q : ℤ`, `g : GL(2, ℝ)⁺`, and `s ∈ ℂ \ ℤ`,
`π^(-s) Γ(s) E^♯_{cont}.f_q(g, s) = π^(-(1-s)) Γ(1-s) (Γ(s)² (-i)^q / (Γ(s + q/2) Γ(s - q/2)))
E^♯_{cont}.f_q(g, 1 - s)`. -/
theorem sharpRealAnalyticEisensteinCont_functional_equation (q : ℤ) (g : GL(2, ℝ)⁺) {s : ℂ}
    (hs : ∀ n : ℤ, s ≠ n) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * sharpRealAnalyticEisensteinCont q g s =
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        (Complex.Gamma s ^ 2 * (-Complex.I) ^ q /
          (Complex.Gamma (s + (q : ℂ) / 2) * Complex.Gamma (s - (q : ℂ) / 2))) *
        sharpRealAnalyticEisensteinCont q g (1 - s) := by
  have hs_nat : ∀ k : ℕ, s ≠ -(k : ℂ) := fun k ↦ by simpa using hs (-k)
  have h1s_nat : ∀ k : ℕ, 1 - s ≠ -(k : ℂ) := fun k h ↦
    hs (1 + k) (by push_cast; linear_combination -h)
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs_nat
  have hG1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s_nat
  rcases Int.even_or_odd q with hq | hq
  · rcases eq_or_ne q 0 with rfl | hq0
    · have h0 : Complex.Gamma s ^ 2 * (-Complex.I) ^ (0 : ℤ) /
          (Complex.Gamma (s + ((0 : ℤ) : ℂ) / 2) * Complex.Gamma (s - ((0 : ℤ) : ℂ) / 2)) = 1 := by
        simp only [zpow_zero, mul_one, Int.cast_zero, zero_div, add_zero, sub_zero, ← sq]
        exact div_self (pow_ne_zero 2 hGs)
      rw [h0, mul_one, sharpRealAnalyticEisensteinCont_zero, sharpRealAnalyticEisensteinCont_zero]
      have hu := epsteinLatticeMatrix_posDef (g • UpperHalfPlane.I)
      rw [Matrix.mul_Gamma_mul_epsteinZetaCont hu hs_nat,
        Matrix.mul_Gamma_mul_epsteinZetaCont hu h1s_nat]
      simpa using realAnalyticEisensteinCompleted_functional_equation 0 g s
    · set m : ℕ := q.natAbs / 2
      have hsm_nat : ∀ k : ℕ, s + (m : ℂ) ≠ -(k : ℂ) := fun k h ↦
        hs (-((k : ℤ) + m)) (by push_cast; linear_combination h)
      have h1sm_nat : ∀ k : ℕ, 1 - s + (m : ℂ) ≠ -(k : ℂ) := fun k h ↦
        hs (1 + m + k) (by push_cast; linear_combination -h)
      have hs_sub_m_nat : ∀ k : ℕ, s - (m : ℂ) ≠ -(k : ℂ) := fun k h ↦
        hs ((m : ℤ) - k) (by push_cast; linear_combination h)
      have hGsm : Complex.Gamma (s + (m : ℂ)) ≠ 0 := Complex.Gamma_ne_zero hsm_nat
      have hG1sm : Complex.Gamma (1 - s + (m : ℂ)) ≠ 0 := Complex.Gamma_ne_zero h1sm_nat
      have hGs_sub_m : Complex.Gamma (s - (m : ℂ)) ≠ 0 := Complex.Gamma_ne_zero hs_sub_m_nat
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hpi_s : (Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s = 1 := by
        rw [← Complex.cpow_add _ _ hpi_ne, neg_add_cancel, Complex.cpow_zero]
      have hpi_1s : (Real.pi : ℂ) ^ (-(1 - s)) * (Real.pi : ℂ) ^ (1 - s) = 1 := by
        rw [← Complex.cpow_add _ _ hpi_ne, neg_add_cancel, Complex.cpow_zero]
      have hL_eval : (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s + (m : ℂ)) *
          sharpRealAnalyticEisensteinCont q g s = realAnalyticEisensteinCompleted q g s := by
        rw [sharpRealAnalyticEisensteinCont_of_even_ne_zero hq hq0]
        calc (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s + (m : ℂ)) *
              ((Real.pi : ℂ) ^ s * (Complex.Gamma (s + (m : ℂ)))⁻¹ *
                realAnalyticEisensteinCompleted q g s)
            = ((Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s) *
                (Complex.Gamma (s + (m : ℂ)) * (Complex.Gamma (s + (m : ℂ)))⁻¹) *
                realAnalyticEisensteinCompleted q g s := by ring
          _ = realAnalyticEisensteinCompleted q g s := by
              rw [hpi_s, mul_inv_cancel₀ hGsm, one_mul, one_mul]
      have hR_eval : (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s + (m : ℂ)) *
          sharpRealAnalyticEisensteinCont q g (1 - s) =
          realAnalyticEisensteinCompleted q g (1 - s) := by
        rw [sharpRealAnalyticEisensteinCont_of_even_ne_zero hq hq0]
        calc (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s + (m : ℂ)) *
              ((Real.pi : ℂ) ^ (1 - s) * (Complex.Gamma (1 - s + (m : ℂ)))⁻¹ *
                realAnalyticEisensteinCompleted q g (1 - s))
            = ((Real.pi : ℂ) ^ (-(1 - s)) * (Real.pi : ℂ) ^ (1 - s)) *
                (Complex.Gamma (1 - s + (m : ℂ)) * (Complex.Gamma (1 - s + (m : ℂ)))⁻¹) *
                realAnalyticEisensteinCompleted q g (1 - s) := by ring
          _ = realAnalyticEisensteinCompleted q g (1 - s) := by
              rw [hpi_1s, mul_inv_cancel₀ hG1sm, one_mul, one_mul]
      have hI_pow : (-Complex.I) ^ q = (-1 : ℂ) ^ m := by
        rcases even_q_eq_of_pos_or_neg hq with ⟨_, hq_pos⟩ | ⟨_, hq_neg⟩
        · have hq' : q = 2 * (m : ℤ) := by simpa [m] using hq_pos
          rw [hq', _root_.zpow_mul, show (-Complex.I) ^ (2 : ℤ) = -1 by norm_num, zpow_natCast]
        · have hq' : q = -(2 * (m : ℤ)) := by simpa [m] using hq_neg
          rw [hq', _root_.zpow_neg, _root_.zpow_mul, show (-Complex.I) ^ (2 : ℤ) = -1 by norm_num,
            zpow_natCast, ← inv_pow, inv_neg, inv_one]
      have hG_prod : Complex.Gamma (s + (q : ℂ) / 2) * Complex.Gamma (s - (q : ℂ) / 2) =
          Complex.Gamma (s + (m : ℂ)) * Complex.Gamma (s - (m : ℂ)) := by
        rcases even_q_eq_of_pos_or_neg hq with ⟨_, hq_pos⟩ | ⟨_, hq_neg⟩
        · have hqm : (q : ℂ) / 2 = m := by
            have : q = 2 * (m : ℤ) := by simpa [m] using hq_pos
            rw [this]
            push_cast
            ring
          rw [hqm]
        · have hqm : (q : ℂ) / 2 = -m := by
            have : q = -(2 * (m : ℤ)) := by simpa [m] using hq_neg
            rw [this]
            push_cast
            ring
          rw [hqm, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
      have hsin_pi : Complex.sin (Real.pi * s) ≠ 0 := by
        intro h0
        have href := Complex.Gamma_mul_Gamma_one_sub s
        rw [h0, div_zero] at href
        exact mul_ne_zero hGs hG1s href
      have href1 : Complex.Gamma s * Complex.Gamma (1 - s) =
          (Real.pi : ℂ) / Complex.sin (Real.pi * s) := Complex.Gamma_mul_Gamma_one_sub s
      have href2 : Complex.Gamma (s - (m : ℂ)) * Complex.Gamma (1 - s + (m : ℂ)) =
          (Real.pi : ℂ) / Complex.sin (Real.pi * (s - (m : ℂ))) := by
        simpa only [show 1 - (s - (m : ℂ)) = 1 - s + (m : ℂ) by ring] using
          Complex.Gamma_mul_Gamma_one_sub (s - (m : ℂ))
      have hsin_shift : Complex.sin (Real.pi * (s - (m : ℂ))) =
          (-1 : ℂ) ^ m * Complex.sin (Real.pi * s) := by
        have hcos_pi : Complex.cos ((m : ℂ) * Real.pi) = (-1 : ℂ) ^ m := by
          exact_mod_cast Real.cos_nat_mul_pi m
        rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ),
          Complex.sin_nat_mul_pi, hcos_pi]
        ring
      have hG_rel : Complex.Gamma (s - (m : ℂ)) * Complex.Gamma (1 - s + (m : ℂ)) =
          (-1 : ℂ) ^ m * (Complex.Gamma s * Complex.Gamma (1 - s)) := by
        rw [href2, hsin_shift, href1]
        have hm_pow_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        field_simp [hsin_pi, hm_pow_ne]
        rw [← pow_mul, mul_comm m 2, pow_mul]
        norm_num
      have hfe := realAnalyticEisensteinCompleted_functional_equation q g s
      rw [← hL_eval, ← hR_eval] at hfe
      rw [hG_prod, hI_pow]
      have hratio : Complex.Gamma s * Complex.Gamma (1 - s + (m : ℂ)) =
          (-1 : ℂ) ^ m * (Complex.Gamma (1 - s) * Complex.Gamma s ^ 2 /
            Complex.Gamma (s - (m : ℂ))) := by
        calc Complex.Gamma s * Complex.Gamma (1 - s + (m : ℂ))
            = Complex.Gamma s *
                ((Complex.Gamma (s - (m : ℂ)) * Complex.Gamma (1 - s + (m : ℂ))) /
                  Complex.Gamma (s - (m : ℂ))) := by
                field_simp [hGs_sub_m]
          _ = Complex.Gamma s *
                (((-1 : ℂ) ^ m * (Complex.Gamma s * Complex.Gamma (1 - s))) /
                  Complex.Gamma (s - (m : ℂ))) := by rw [hG_rel]
          _ = (-1 : ℂ) ^ m * (Complex.Gamma (1 - s) * Complex.Gamma s ^ 2 /
                Complex.Gamma (s - (m : ℂ))) := by ring
      calc (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * sharpRealAnalyticEisensteinCont q g s
          = (Complex.Gamma s * (Complex.Gamma (s + (m : ℂ)))⁻¹) *
              ((Real.pi : ℂ) ^ (-s) * Complex.Gamma (s + (m : ℂ)) *
                sharpRealAnalyticEisensteinCont q g s) := by
              field_simp [hGsm]
        _ = (Complex.Gamma s * (Complex.Gamma (s + (m : ℂ)))⁻¹) *
              ((Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s + (m : ℂ)) *
                sharpRealAnalyticEisensteinCont q g (1 - s)) := by rw [hfe]
        _ = (Real.pi : ℂ) ^ (-(1 - s)) * (Complex.Gamma s * Complex.Gamma (1 - s + (m : ℂ))) *
              (Complex.Gamma (s + (m : ℂ)))⁻¹ * sharpRealAnalyticEisensteinCont q g (1 - s) := by
              ring
        _ = (Real.pi : ℂ) ^ (-(1 - s)) *
              ((-1 : ℂ) ^ m * (Complex.Gamma (1 - s) * Complex.Gamma s ^ 2 /
                Complex.Gamma (s - (m : ℂ)))) *
              (Complex.Gamma (s + (m : ℂ)))⁻¹ * sharpRealAnalyticEisensteinCont q g (1 - s) := by
              rw [hratio]
        _ = (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
              (Complex.Gamma s ^ 2 * (-1 : ℂ) ^ m /
                (Complex.Gamma (s + (m : ℂ)) * Complex.Gamma (s - (m : ℂ)))) *
              sharpRealAnalyticEisensteinCont q g (1 - s) := by
              field_simp [hGsm, hGs_sub_m]
  · simp [sharpRealAnalyticEisensteinCont_of_odd hq]

private lemma smul_rotation_I_eq (g : GL(2, ℝ)⁺) (φ : ℝ) :
    (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) • UpperHalfPlane.I = g • UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact iwasawaX_mul_rotation g φ
  · exact iwasawaY_mul_rotation g φ

/-- Right rotation equivariance of `realAnalyticEisensteinCompleted`. -/
theorem realAnalyticEisensteinCompleted_mul_rotation (q : ℤ) (g : GL(2, ℝ)⁺) (φ : ℝ) (s : ℂ) :
    realAnalyticEisensteinCompleted q (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) s =
      Complex.exp (q * φ * Complex.I) * realAnalyticEisensteinCompleted q g s := by
  have hz_eq := smul_rotation_I_eq g φ
  rcases Int.even_or_odd q with hq | hq
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp only [realAnalyticEisensteinCompleted_zero, hz_eq, Int.cast_zero, zero_mul,
        Complex.exp_zero, one_mul]
    · rw [realAnalyticEisensteinCompleted_of_even_ne_zero hq hq0,
        realAnalyticEisensteinCompleted_of_even_ne_zero hq hq0,
        iwasawaY_mul_rotation, iwasawaRotFactor_mul_rotation, mul_zpow,
        ← exp_intCast_mul, hz_eq]
      rw [mul_assoc (q : ℂ) (φ : ℂ) Complex.I]
      ring
  · simp [hq]

/-- Right rotation equivariance of `sharpRealAnalyticEisensteinCont` for all `q : ℤ` and
`s : ℂ`. -/
theorem sharpRealAnalyticEisensteinCont_mul_rotation (q : ℤ) (g : GL(2, ℝ)⁺) (φ : ℝ) (s : ℂ) :
    sharpRealAnalyticEisensteinCont q (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) s =
      Complex.exp (q * φ * Complex.I) * sharpRealAnalyticEisensteinCont q g s := by
  have hz_eq := smul_rotation_I_eq g φ
  rcases Int.even_or_odd q with hq | hq
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp only [sharpRealAnalyticEisensteinCont_zero, hz_eq, Int.cast_zero, zero_mul,
        Complex.exp_zero, one_mul]
    · rw [sharpRealAnalyticEisensteinCont_of_even_ne_zero hq hq0,
        sharpRealAnalyticEisensteinCont_of_even_ne_zero hq hq0,
        realAnalyticEisensteinCompleted_mul_rotation]
      ring
  · simp [hq]

/-- Left `SL(2, ℤ)`-invariance of `sharpRealAnalyticEisensteinCont` throughout the domain of
continuation (all `s : ℂ` for `q ≠ 0`, and all `s ≠ 1` for `q = 0`), proved by the identity
principle from convergence on `1 < s.re`. -/
theorem sharpRealAnalyticEisensteinCont_SL_mul {q : ℤ} (σ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) {s : ℂ}
    (hqs : q ≠ 0 ∨ s ≠ 1) :
    sharpRealAnalyticEisensteinCont q ((↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) s =
      sharpRealAnalyticEisensteinCont q g s := by
  set f₁ : ℂ → ℂ := sharpRealAnalyticEisensteinCont q ((↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g)
  set f₂ : ℂ → ℂ := sharpRealAnalyticEisensteinCont q g
  have hev : f₁ =ᶠ[𝓝 (2 : ℂ)] f₂ := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by norm_num)
    filter_upwards [hmem] with w hw
    dsimp only [f₁, f₂]
    rw [sharpRealAnalyticEisensteinCont_eq_sharpRealAnalyticEisensteinOne q _ hw,
      sharpRealAnalyticEisensteinCont_eq_sharpRealAnalyticEisensteinOne q g hw,
      sharpRealAnalyticEisensteinOne_def, sharpRealAnalyticEisensteinOne_def,
      sharpRealAnalyticEisenstein_SL_mul]
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    norm_num
  rcases eq_or_ne q 0 with rfl | hq
  · have hs1 : s ≠ 1 := hqs.resolve_left (not_ne_iff.mpr rfl)
    have hdiff₁ : AnalyticOnNhd ℂ f₁ {1}ᶜ :=
      DifferentiableOn.analyticOnNhd
        (fun w hw ↦
          (differentiableAt_sharpRealAnalyticEisensteinCont_zero _ hw).differentiableWithinAt)
        isOpen_compl_singleton
    have hdiff₂ : AnalyticOnNhd ℂ f₂ {1}ᶜ :=
      DifferentiableOn.analyticOnNhd
        (fun w hw ↦
          (differentiableAt_sharpRealAnalyticEisensteinCont_zero _ hw).differentiableWithinAt)
        isOpen_compl_singleton
    have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    exact hdiff₁.eqOn_of_preconnected_of_eventuallyEq hdiff₂ hpre h2_mem hev hs1
  · have hdiff₁ : AnalyticOnNhd ℂ f₁ Set.univ :=
      (differentiable_sharpRealAnalyticEisensteinCont hq _).differentiableOn.analyticOnNhd
        isOpen_univ
    have hdiff₂ : AnalyticOnNhd ℂ f₂ Set.univ :=
      (differentiable_sharpRealAnalyticEisensteinCont hq _).differentiableOn.analyticOnNhd
        isOpen_univ
    exact hdiff₁.eqOn_of_preconnected_of_eventuallyEq hdiff₂ isPreconnected_univ (Set.mem_univ 2)
      hev (Set.mem_univ s)

/-- Left `SL(2, ℤ)`-invariance of `sharpRealAnalyticEisensteinCont` at `g = 1`. -/
theorem sharpRealAnalyticEisensteinCont_SL_eq_one {q : ℤ} (σ : SL(2, ℤ)) {s : ℂ}
    (hqs : q ≠ 0 ∨ s ≠ 1) :
    sharpRealAnalyticEisensteinCont q (↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) s =
      sharpRealAnalyticEisensteinCont q 1 s := by
  simpa using sharpRealAnalyticEisensteinCont_SL_mul σ 1 hqs

end ModularForm
