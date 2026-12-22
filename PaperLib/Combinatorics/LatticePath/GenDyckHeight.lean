module

public import PaperLib.Combinatorics.LatticePath.GenDyckPoly

import PaperLib.Combinatorics.Analytic.SaddlePoint
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Generalized `m`-Dyck Paths: Characteristic Roots and Height-Bounded Asymptotics

Smallest positive real roots `smallestCharPolyRoot m h` of `genDyckCharPoly m (h + 1)`, the
corresponding exponential growth bases `betaConst m h = (smallestCharPolyRoot m h)⁻¹`, complex
zero-freeness on the closed disc of radius `r_h`, the exponential upper bound
`#(genDyckFinset m (t * (m + 1)) 0 0 (some h) none) ≤ c_b * (betaConst m h) ^ t`, uniform upper
bounds `betaConst m h < (m + 1) * (1 + 1 / m) ^ m < (m + 1) * Real.exp 1`, and the Chebyshev
closed form `betaConst 1 h = 4 * Real.cos (Real.pi / (h + 2)) ^ 2`.

## Main declarations

- `Combinatorics.smallestCharPolyRoot`, `Combinatorics.smallestCharPolyRoot_def`,
  `Combinatorics.betaConst`, `Combinatorics.betaConst_def`,
  `Combinatorics.smallestCharPolyRoot_pos`, `Combinatorics.smallestCharPolyRoot_le_one`,
  `Combinatorics.eval_smallestCharPolyRoot`, `Combinatorics.pos_eval_of_lt_smallestCharPolyRoot`,
  `Combinatorics.one_le_betaConst`, `Combinatorics.betaConst_lt_gammaConst`,
  `Combinatorics.betaConst_lt_mul_exp`: smallest positive characteristic roots and growth bounds.
- `Combinatorics.exists_const_card_genDyckFinset_height_le`: exponential upper bound on closed
  `h`-height-bounded generalized `m`-Dyck paths.
- `Combinatorics.eval_genDyckCharPoly_one`,
  `Combinatorics.pos_eval_genDyckCharPoly_one_of_le_quarter`, `Combinatorics.betaConst_one`:
  Chebyshev trigonometric evaluation and `m = 1` closed form.
- `Combinatorics.genDyckCharPoly_one_two`, `Combinatorics.betaConst_one_one`,
  `Combinatorics.betaConst_one_two`: concrete non-vacuity and closed-form witnesses.

## References

* Adam Sanitt, John Talbot, *The density Tur\'an problem for hypergraphs*, arXiv:2108.13709
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped PowerSeries Topology

namespace Combinatorics

/-! ### Smallest positive roots, growth constants `betaConst`, and exponential bounds -/

private noncomputable def gammaConst (m : ℕ) : ℝ :=
  (m + 1 : ℝ) * (1 + 1 / (m : ℝ)) ^ m

private theorem one_lt_gammaConst {m : ℕ} (hm : 1 ≤ m) : 1 < gammaConst m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow : 1 ≤ (1 + 1 / (m : ℝ)) ^ m :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
  rw [gammaConst]
  nlinarith

private theorem inv_gammaConst_eq {m : ℕ} (hm : 1 ≤ m) :
    (gammaConst m)⁻¹ = (m + 1 : ℝ)⁻¹ * ((m : ℝ) / (m + 1 : ℝ)) ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp [hm0]
  rw [gammaConst, h1, mul_inv, ← inv_pow, inv_div]

private theorem pos_eval_genDyckCharPoly_of_le_inv_gammaConst {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (_hx0 : 0 ≤ x) (hx : x ≤ (gammaConst m)⁻¹) :
    ∀ n : ℕ, 0 < (genDyckCharPoly m n).eval x ∧
      (m : ℝ) / (m + 1 : ℝ) * (genDyckCharPoly m n).eval x ≤
        (genDyckCharPoly m (n + 1)).eval x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hlt | hle
    · rw [genDyckCharPoly_eq_one_of_le hlt.le, genDyckCharPoly_eq_one_of_le hlt,
        Polynomial.eval_one]
      refine ⟨zero_lt_one, ?_⟩
      rw [mul_one, div_le_one (by positivity)]
      linarith
    · have hchain : ∀ k ≤ m,
          ((m : ℝ) / (m + 1 : ℝ)) ^ k * (genDyckCharPoly m (n - k)).eval x ≤
            (genDyckCharPoly m n).eval x ∧
          0 < (genDyckCharPoly m (n - k)).eval x := by
        intro k hk
        induction k with
        | zero =>
          simp only [pow_zero, one_mul, Nat.sub_zero]
          have hprev := ih (n - 1) (by omega)
          have hpos : 0 < (genDyckCharPoly m n).eval x := by
            have h1 := hprev.2
            rw [show n - 1 + 1 = n by omega] at h1
            have hmpos : (0 : ℝ) < (m : ℝ) / (m + 1 : ℝ) := by positivity
            exact (mul_pos hmpos hprev.1).trans_le h1
          exact ⟨le_rfl, hpos⟩
        | succ k ihk =>
          have hstep := ih (n - (k + 1)) (by omega)
          have hprev := ihk (by omega)
          rw [show n - (k + 1) + 1 = n - k by omega] at hstep
          have hnonneg : (0 : ℝ) ≤ ((m : ℝ) / (m + 1 : ℝ)) ^ k := by positivity
          refine ⟨?_, hstep.1⟩
          calc
            ((m : ℝ) / (m + 1 : ℝ)) ^ (k + 1) * (genDyckCharPoly m (n - (k + 1))).eval x
              = ((m : ℝ) / (m + 1 : ℝ)) ^ k *
                  ((m : ℝ) / (m + 1 : ℝ) * (genDyckCharPoly m (n - (k + 1))).eval x) := by
                rw [pow_succ]; ring
            _ ≤ ((m : ℝ) / (m + 1 : ℝ)) ^ k * (genDyckCharPoly m (n - k)).eval x :=
                mul_le_mul_of_nonneg_left hstep.2 hnonneg
            _ ≤ (genDyckCharPoly m n).eval x := hprev.1
      have hcm := hchain m le_rfl
      have hpn : 0 < (genDyckCharPoly m n).eval x := (hchain 0 (Nat.zero_le m)).2
      have hsucc : (genDyckCharPoly m (n + 1)).eval x =
          (genDyckCharPoly m n).eval x - x * (genDyckCharPoly m (n - m)).eval x := by
        rw [genDyckCharPoly_succ hm hle, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_X]
      have hx_mul : x * (genDyckCharPoly m (n - m)).eval x ≤
          (m + 1 : ℝ)⁻¹ * (genDyckCharPoly m n).eval x := by
        calc x * (genDyckCharPoly m (n - m)).eval x
            ≤ (gammaConst m)⁻¹ * (genDyckCharPoly m (n - m)).eval x :=
              mul_le_mul_of_nonneg_right hx hcm.2.le
          _ = (m + 1 : ℝ)⁻¹ * (((m : ℝ) / (m + 1 : ℝ)) ^ m *
                (genDyckCharPoly m (n - m)).eval x) := by
              rw [inv_gammaConst_eq hm]; ring
          _ ≤ (m + 1 : ℝ)⁻¹ * (genDyckCharPoly m n).eval x :=
              mul_le_mul_of_nonneg_left hcm.1 (by positivity)
      have hlow : (m : ℝ) / (m + 1 : ℝ) * (genDyckCharPoly m n).eval x ≤
          (genDyckCharPoly m (n + 1)).eval x := by
        rw [hsucc]
        have hm1 : (m : ℝ) / (m + 1 : ℝ) = 1 - (m + 1 : ℝ)⁻¹ := by
          have : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]; ring
        calc (m : ℝ) / (m + 1 : ℝ) * (genDyckCharPoly m n).eval x
            = (genDyckCharPoly m n).eval x - (m + 1 : ℝ)⁻¹ * (genDyckCharPoly m n).eval x := by
              rw [hm1, sub_mul, one_mul]
          _ ≤ (genDyckCharPoly m n).eval x - x * (genDyckCharPoly m (n - m)).eval x :=
              sub_le_sub_left hx_mul _
      exact ⟨hpn, hlow⟩

private lemma coe_polynomial_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (P : Polynomial R) :
    PowerSeries.map f (P : R⟦X⟧) = (P.map f : S⟦X⟧) := by
  ext n
  simp [PowerSeries.coeff_map, Polynomial.coeff_coe]

private lemma constantCoeff_coe_polynomial {R : Type*} [Semiring R] (P : Polynomial R) :
    PowerSeries.constantCoeff (P : R⟦X⟧) = P.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]

private lemma eval_map_ofReal (p : Polynomial ℝ) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

private lemma hasNonnegCoeffs_prod {R ι : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (s : Finset ι) {f : ι → R⟦X⟧} (hf : ∀ i ∈ s, PowerSeries.HasNonnegCoeffs (f i)) :
    PowerSeries.HasNonnegCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; infer_instance
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_nn : PowerSeries.HasNonnegCoeffs (f a) := hf a (Finset.mem_insert_self a s)
    have hs_nn : PowerSeries.HasNonnegCoeffs (∏ i ∈ s, f i) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact PowerSeries.instHasNonnegCoeffsMul (f a) (∏ i ∈ s, f i)

private theorem hasFPowerSeriesOnBall_of_onOpenDisc_complex {F : ℂ⟦X⟧} {R₁ : NNReal}
    (hR₁ : 0 < R₁) (hF : F.OnOpenDisc (R₁ : ℝ)) :
    HasFPowerSeriesOnBall F.evalAt
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n F) 0 R₁ := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n F
  have hle : (R₁ : ENNReal) ≤ p.radius := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ F]
    rw [PowerSeries.onOpenDisc_iff] at hF
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr0 hr ↦ ?_
    have hres := PowerSeries.le_radius_of_isRestricted (hF (r : ℝ) (NNReal.coe_pos.mpr hr0)
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr)))
    rwa [Real.eNorm_eq_ofReal (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal] at hres
  refine ⟨hle, ENNReal.coe_pos.mpr hR₁, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_norm : ‖y‖ < (R₁ : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe] at hy
    exact hy
  have hsum := hF.hasSum_evalAt hy_norm
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private theorem onOpenDisc_and_evalAt_of_mul_eq_poly {P Q : Polynomial ℝ} {R : ℝ⟦X⟧} {r₀ : ℝ}
    (hQ0 : Q.coeff 0 = 1)
    (hmul : (Q : ℝ⟦X⟧) * R = (P : ℝ⟦X⟧))
    (hQne : ∀ z : ℂ, ‖z‖ < r₀ → (Q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    R.OnOpenDisc r₀ ∧
      ∀ z : ℂ, ‖z‖ < r₀ →
        (R.map (algebraMap ℝ ℂ)).evalAt z =
          (P.map (algebraMap ℝ ℂ)).eval z / (Q.map (algebraMap ℝ ℂ)).eval z := by
  let Pc := P.map (algebraMap ℝ ℂ)
  let Qc := Q.map (algebraMap ℝ ℂ)
  let g : ℂ → ℂ := fun z ↦ Pc.eval z / Qc.eval z
  have hstep : ∀ (R₁ : NNReal), 0 < R₁ → (R₁ : ℝ) < r₀ →
      R.OnOpenDisc (R₁ : ℝ) ∧ ∀ z : ℂ, ‖z‖ < (R₁ : ℝ) →
        (R.map (algebraMap ℝ ℂ)).evalAt z = g z := by
    intro R₁ hR₁ hR₁r₀
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) R₁) := by
      intro z hz
      have hz' : ‖z‖ < r₀ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact hz.trans_lt hR₁r₀
      exact (Pc.differentiable.differentiableAt.div
        Qc.differentiable.differentiableAt (hQne z hz')).differentiableWithinAt
    have hgp := hg_diff.hasFPowerSeriesOnBall hR₁
    let a : ℕ → ℂ := fun n ↦ (cauchyPowerSeries g 0 R₁ n fun _ ↦ 1)
    let F : ℂ⟦X⟧ := PowerSeries.mk a
    have hof_le : (R₁ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      refine hgp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n ↦ ?_)
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hle_op := (cauchyPowerSeries g 0 R₁ n).le_opNorm (fun _ : Fin n ↦ (1 : ℂ))
      rw [Finset.prod_eq_one (fun _ _ ↦ norm_one), mul_one] at hle_op
      exact hle_op
    have hF_disc : F.OnOpenDisc (R₁ : ℝ) := by
      rw [PowerSeries.onOpenDisc_iff]
      intro r hr0 hr
      apply PowerSeries.isRestricted_of_lt_radius
      rw [Real.eNorm_eq_ofReal hr0.le, PowerSeries.radius_eq_radius_ofScalars ℂ F]
      have hcoeff : (fun n ↦ PowerSeries.coeff n F) = a := funext fun n ↦ PowerSeries.coeff_mk n a
      rw [hcoeff]
      exact ((ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hR₁)).mpr hr).trans_le
        (by rw [ENNReal.ofReal_coe_nnreal]; exact hof_le)
    have hF_eval : ∀ z : ℂ, ‖z‖ < (R₁ : ℝ) → F.evalAt z = g z := by
      intro z hz
      have hz' : z ∈ Metric.eball (0 : ℂ) R₁ := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
          ← NNReal.coe_lt_coe]
        exact hz
      have hsum := hgp.hasSum hz'
      rw [zero_add] at hsum
      have hsumF := hF_disc.hasSum_evalAt hz
      refine hsumF.unique (hsum.congr_fun fun n ↦ ?_)
      rw [PowerSeries.coeff_mk, smul_eq_mul, mul_comm]
      simp [a, smul_eq_mul]
    have hQF : (Qc : ℂ⟦X⟧) * F = (Pc : ℂ⟦X⟧) := by
      let H : ℂ⟦X⟧ := (Qc : ℂ⟦X⟧) * F - (Pc : ℂ⟦X⟧)
      have hH_disc : H.OnOpenDisc (R₁ : ℝ) :=
        ((PowerSeries.onOpenDisc_coe _).mul hF_disc).sub (PowerSeries.onOpenDisc_coe _)
      have hH_eval : ∀ z : ℂ, ‖z‖ < (R₁ : ℝ) → H.evalAt z = 0 := by
        intro z hz
        have hz' : ‖z‖ < r₀ := hz.trans hR₁r₀
        dsimp only [H]
        rw [sub_eq_add_neg, ← Polynomial.coe_neg,
          ((PowerSeries.onOpenDisc_coe _).mul hF_disc).evalAt_add
            (PowerSeries.onOpenDisc_coe _) hz,
          (PowerSeries.onOpenDisc_coe _).evalAt_mul hF_disc hz,
          PowerSeries.evalAt_coe, PowerSeries.evalAt_coe,
          Polynomial.coe_aeval_eq_eval, Polynomial.eval_neg, hF_eval z hz]
        dsimp only [g]
        rw [mul_div_cancel₀ _ (hQne z hz'), add_neg_cancel]
      have hH_ser := hasFPowerSeriesOnBall_of_onOpenDisc_complex hR₁ hH_disc
      have hH_zero : H.evalAt =ᶠ[𝓝 (0 : ℂ)] 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₁] with z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hH_eval z hz
      have hser_zero := HasFPowerSeriesAt.eq_zero_of_eventually hH_ser.hasFPowerSeriesAt hH_zero
      have hcoeff0 : ∀ n : ℕ, PowerSeries.coeff n H = 0 := fun n ↦ by
        have := congrFun hser_zero n
        simpa [FormalMultilinearSeries.ofScalars_eq_zero] using this
      have hH0 : H = 0 := PowerSeries.ext hcoeff0
      exact sub_eq_zero.mp hH0
    have hmap : (Qc : ℂ⟦X⟧) * (R.map (algebraMap ℝ ℂ)) = (Pc : ℂ⟦X⟧) := by
      have h := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) hmul
      rwa [map_mul, coe_polynomial_map, coe_polynomial_map] at h
    have hQc_cc : PowerSeries.constantCoeff (Qc : ℂ⟦X⟧) ≠ 0 := by
      rw [constantCoeff_coe_polynomial, Polynomial.coeff_map, hQ0, map_one]
      exact one_ne_zero
    have hRF : R.map (algebraMap ℝ ℂ) = F := by
      calc R.map (algebraMap ℝ ℂ)
          = ((Qc : ℂ⟦X⟧)⁻¹ * (Qc : ℂ⟦X⟧)) * (R.map (algebraMap ℝ ℂ)) := by
            rw [PowerSeries.inv_mul_cancel _ hQc_cc, one_mul]
        _ = (Qc : ℂ⟦X⟧)⁻¹ * ((Qc : ℂ⟦X⟧) * (R.map (algebraMap ℝ ℂ))) := mul_assoc _ _ _
        _ = (Qc : ℂ⟦X⟧)⁻¹ * ((Qc : ℂ⟦X⟧) * F) := by rw [hmap, hQF]
        _ = ((Qc : ℂ⟦X⟧)⁻¹ * (Qc : ℂ⟦X⟧)) * F := (mul_assoc _ _ _).symm
        _ = F := by rw [PowerSeries.inv_mul_cancel _ hQc_cc, one_mul]
    exact ⟨PowerSeries.onOpenDisc_map_ofReal_iff.mp (hRF ▸ hF_disc),
      fun z hz ↦ by rw [hRF, hF_eval z hz]⟩
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.onOpenDisc_iff]
    intro r hr0 hr
    rcases exists_between hr with ⟨r₁, hrr₁, hr₁r₀⟩
    have hr₁_pos : 0 < r₁ := hr0.trans hrr₁
    lift r₁ to NNReal using hr₁_pos.le
    exact ((hstep r₁ hr₁_pos hr₁r₀).1.isRestricted (abs_lt.mpr ⟨by linarith, hrr₁⟩))
  · intro z hz
    obtain ⟨r₁, hzr₁, hr₁r₀⟩ := exists_between hz
    have hr₁_pos : 0 < r₁ := (norm_nonneg z).trans_lt hzr₁
    lift r₁ to NNReal using hr₁_pos.le
    exact (hstep r₁ hr₁_pos hr₁r₀).2 z hzr₁

/-- Smallest positive real root `r_h` of `genDyckCharPoly m (h + 1)` for `1 ≤ m` and `m ≤ h`
(defaulting to `1` outside the domain). -/
noncomputable def smallestCharPolyRoot (m h : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ h then
    sInf {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ (genDyckCharPoly m (h + 1)).eval x = 0}
  else 1

/-- Definitional unfolding lemma for `smallestCharPolyRoot`. -/
theorem smallestCharPolyRoot_def (m h : ℕ) :
    smallestCharPolyRoot m h =
      if 1 ≤ m ∧ m ≤ h then
        sInf {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ (genDyckCharPoly m (h + 1)).eval x = 0}
      else 1 := by
  unfold smallestCharPolyRoot; rfl

/-- Exponential growth base `β(m, h) = r_h⁻¹` for height-bounded `m`-Dyck paths. -/
noncomputable def betaConst (m h : ℕ) : ℝ := (smallestCharPolyRoot m h)⁻¹

/-- Definitional unfolding lemma for `betaConst`. -/
theorem betaConst_def (m h : ℕ) : betaConst m h = (smallestCharPolyRoot m h)⁻¹ := by
  unfold betaConst; rfl

private theorem smallestCharPolyRoot_spec {m : ℕ} (hm : 1 ≤ m) :
    ∀ n : ℕ, m ≤ n →
      (gammaConst m)⁻¹ < smallestCharPolyRoot m n ∧
      smallestCharPolyRoot m n ≤ 1 ∧
      (genDyckCharPoly m (n + 1)).eval (smallestCharPolyRoot m n) = 0 ∧
      (∀ x : ℝ, 0 ≤ x → x < smallestCharPolyRoot m n → 0 < (genDyckCharPoly m (n + 1)).eval x) ∧
      (m < n → smallestCharPolyRoot m n < smallestCharPolyRoot m (n - 1)) ∧
      (∀ z : ℂ, ‖z‖ ≤ smallestCharPolyRoot m n → z ≠ (smallestCharPolyRoot m n : ℂ) →
        ((genDyckCharPoly m (n + 1)).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
      (Polynomial.derivative (genDyckCharPoly m (n + 1))).eval (smallestCharPolyRoot m n) < 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hmn
    have hgamma_gt : 1 < gammaConst m := one_lt_gammaConst hm
    have hgamma_pos : 0 < gammaConst m := zero_lt_one.trans hgamma_gt
    have hinv_pos : 0 < (gammaConst m)⁻¹ := inv_pos.mpr hgamma_pos
    have hinv_lt : (gammaConst m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgamma_gt
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have hpoly : genDyckCharPoly m (m + 1) = 1 - Polynomial.X := by
        rw [genDyckCharPoly_succ hm le_rfl, Nat.sub_self, genDyckCharPoly_eq_one_of_le le_rfl,
          genDyckCharPoly_eq_one_of_le (Nat.zero_le m), mul_one]
      have hset : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          (genDyckCharPoly m (m + 1)).eval x = 0} = {1} := by
        ext x; simp only [hpoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff, sub_eq_zero]
        constructor
        · rintro ⟨_, h⟩; exact h.symm
        · rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
      have hroot_eq : smallestCharPolyRoot m m = 1 := by
        rw [smallestCharPolyRoot_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hm, le_rfl⟩ hnot),
          hset, csInf_singleton]
      rw [hroot_eq]
      refine ⟨hinv_lt, le_rfl, by simp [hpoly], fun x _ hx ↦ by simp [hpoly, hx],
        fun hfalse ↦ absurd hfalse (lt_irrefl m), fun z _ hzne ↦ ?_, ?_⟩
      · simp only [hpoly, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        intro h; rw [sub_eq_zero] at h; exact hzne h.symm
      · simp [hpoly]
    · have hmn_pred : m ≤ n - 1 := by omega
      have hanti : ∀ k, m ≤ k → k ≤ n - 1 →
          smallestCharPolyRoot m (n - 1) ≤ smallestCharPolyRoot m k := by
        intro k hk hkn
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
        have hd_eq : k + d = n - 1 := hd.symm
        clear hd
        induction d generalizing k with
        | zero => rw [add_zero] at hd_eq; rw [hd_eq]
        | succ d ihd =>
          have hk1 : k + 1 ≤ n - 1 := by omega
          have hstep := (ih (k + 1) (by omega) (by omega)).2.2.2.2.1 (by omega)
          have h1 := ihd (k + 1) (by omega) hk1 (by omega)
          exact h1.trans hstep.le
      have hprev := ih (n - 1) (by omega) hmn_pred
      let rPrev := smallestCharPolyRoot m (n - 1)
      have hrPrev_pos : 0 < rPrev := hinv_pos.trans hprev.1
      have hrPrev_le : rPrev ≤ 1 := hprev.2.1
      have hPprev_rPrev : (genDyckCharPoly m n).eval rPrev = 0 := by
        rw [show n - 1 + 1 = n by omega] at hprev; exact hprev.2.2.1
      have hPnm_pos : 0 < (genDyckCharPoly m (n - m)).eval rPrev := by
        rcases le_or_gt (n - m) m with hnm_le | hnm_gt
        · rw [genDyckCharPoly_eq_one_of_le hnm_le, Polynomial.eval_one]; exact zero_lt_one
        · have hr_lt : rPrev < smallestCharPolyRoot m (n - m - 1) := by
            have hle_k := hanti (n - m - 1 + 1) (by omega) (by omega)
            have hlt_k := (ih (n - m - 1 + 1) (by omega) (by omega)).2.2.2.2.1 (by omega)
            exact hle_k.trans_lt (by simpa using hlt_k)
          have hpos_k := (ih (n - m - 1) (by omega) (by omega)).2.2.2.1 rPrev hrPrev_pos.le hr_lt
          rwa [show n - m - 1 + 1 = n - m by omega] at hpos_k
      have hPsucc_neg : (genDyckCharPoly m (n + 1)).eval rPrev < 0 := by
        rw [genDyckCharPoly_succ hm hmn, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_X, hPprev_rPrev, zero_sub]
        exact neg_lt_zero.mpr (mul_pos hrPrev_pos hPnm_pos)
      let Z : Set ℝ := {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ (genDyckCharPoly m (n + 1)).eval x = 0}
      have hP0 : (genDyckCharPoly m (n + 1)).eval 0 = 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_genDyckCharPoly]
      have hZ_ne : ∃ y ∈ Set.Icc (0 : ℝ) rPrev, (genDyckCharPoly m (n + 1)).eval y = 0 :=
        intermediate_value_Icc' hrPrev_pos.le
          (genDyckCharPoly m (n + 1)).continuous.continuousOn
          ⟨hPsucc_neg.le, by rw [hP0]; exact zero_le_one⟩
      obtain ⟨y, hy_mem, hy_zero⟩ := hZ_ne
      have hy_Z : y ∈ Z := ⟨⟨hy_mem.1, hy_mem.2.trans hrPrev_le⟩, hy_zero⟩
      have hZ_closed : IsClosed Z :=
        isClosed_Icc.inter (isClosed_eq (genDyckCharPoly m (n + 1)).continuous continuous_const)
      have hZ_bdd : BddBelow Z := ⟨0, fun _ hz ↦ hz.1.1⟩
      have hr_mem : sInf Z ∈ Z := hZ_closed.csInf_mem ⟨y, hy_Z⟩ hZ_bdd
      have hr_eq : smallestCharPolyRoot m n = sInf Z := by
        rw [smallestCharPolyRoot_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hm, hmn⟩ hnot)]
      rw [hr_eq]
      set r := sInf Z
      have hr_zero : (genDyckCharPoly m (n + 1)).eval r = 0 := hr_mem.2
      have hr_lt_rPrev : r < rPrev := by
        refine lt_of_le_of_ne (csInf_le hZ_bdd hy_Z |>.trans hy_mem.2) fun heq ↦ ?_
        rw [heq] at hr_zero; linarith
      have hr_pos_lt : ∀ x : ℝ, 0 ≤ x → x < r → 0 < (genDyckCharPoly m (n + 1)).eval x := by
        intro x hx0 hxr
        by_contra hle0
        push Not at hle0
        obtain ⟨z, hz_mem, hz_zero⟩ := intermediate_value_Icc' hx0
          (genDyckCharPoly m (n + 1)).continuous.continuousOn
          ⟨hle0, by rw [hP0]; exact zero_le_one⟩
        have hz_Z : z ∈ Z := ⟨⟨hz_mem.1, hz_mem.2.trans (hxr.le.trans hr_mem.1.2)⟩, hz_zero⟩
        exact (hxr.trans_le (csInf_le hZ_bdd hz_Z)).not_ge hz_mem.2
      have hinv_lt_r : (gammaConst m)⁻¹ < r := by
        by_contra hle
        push Not at hle
        have hpos := (pos_eval_genDyckCharPoly_of_le_inv_gammaConst hm hr_mem.1.1 hle (n + 1)).1
        linarith
      have hR_open : ∀ k < n, (genDyckHeightSeries m k).OnOpenDisc rPrev ∧
          ∀ w : ℂ, ‖w‖ < rPrev →
            ((genDyckHeightSeries m k).map (algebraMap ℝ ℂ)).evalAt w =
              ((genDyckCharPoly m k).map (algebraMap ℝ ℂ)).eval w /
                ((genDyckCharPoly m (k + 1)).map (algebraMap ℝ ℂ)).eval w := by
        intro k hk
        rcases lt_or_ge k m with hkm | hmk
        · rw [genDyckHeightSeries_eq_one_of_lt hm hkm, genDyckCharPoly_eq_one_of_le hkm.le,
            genDyckCharPoly_eq_one_of_le hkm]
          refine ⟨PowerSeries.onOpenDisc_one, fun w _ ↦ ?_⟩
          rw [map_one, PowerSeries.evalAt_one, Polynomial.map_one, Polynomial.eval_one, div_one]
        · have hle_r : rPrev ≤ smallestCharPolyRoot m k := hanti k hmk (by omega)
          have hspec_k := ih k hk hmk
          have hQne : ∀ w : ℂ, ‖w‖ < rPrev →
              ((genDyckCharPoly m (k + 1)).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
            intro w hw
            have hwk : ‖w‖ < smallestCharPolyRoot m k := hw.trans_le hle_r
            have hne : w ≠ (smallestCharPolyRoot m k : ℂ) := by
              intro heq
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (hinv_pos.trans hspec_k.1).le] at hwk
              exact hwk.false
            exact hspec_k.2.2.2.2.2.1 w hwk.le hne
          exact onOpenDisc_and_evalAt_of_mul_eq_poly
            (coeff_zero_genDyckCharPoly m (k + 1))
            (genDyckCharPoly_mul_genDyckHeightSeries hm k) hQne
      let K : ℝ⟦X⟧ := PowerSeries.X * ∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (n - j)
      have hK_nonneg : PowerSeries.HasNonnegCoeffs K := by
        dsimp only [K]
        have hprod_nn : PowerSeries.HasNonnegCoeffs
            (∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (n - j)) :=
          hasNonnegCoeffs_prod (Finset.Icc 1 m) fun _ _ ↦
            instHasNonnegCoeffsGenDyckHeightSeries _ _
        exact PowerSeries.instHasNonnegCoeffsMul PowerSeries.X
          (∏ j ∈ Finset.Icc 1 m, genDyckHeightSeries m (n - j))
      have hP_ne_ball : ∀ w : ℂ, ‖w‖ < rPrev →
          ((genDyckCharPoly m n).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
        intro w hw
        have hne : w ≠ (rPrev : ℂ) := by
          intro heq
          rw [heq, Complex.norm_real, Real.norm_of_nonneg hrPrev_pos.le] at hw
          exact hw.false
        rw [show n = n - 1 + 1 by omega]
        exact hprev.2.2.2.2.2.1 w hw.le hne
      have hprod_eval : ∀ k ≤ m,
          (∏ j ∈ Finset.Icc 1 k, genDyckHeightSeries m (n - j)).OnOpenDisc rPrev ∧
          ∀ w : ℂ, ‖w‖ < rPrev →
            (((∏ j ∈ Finset.Icc 1 k, genDyckHeightSeries m (n - j)).map
              (algebraMap ℝ ℂ)).evalAt w =
              ((genDyckCharPoly m (n - k)).map (algebraMap ℝ ℂ)).eval w /
                ((genDyckCharPoly m n).map (algebraMap ℝ ℂ)).eval w) := by
        intro k hk
        induction k with
        | zero =>
          simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty,
            Nat.sub_zero]
          refine ⟨PowerSeries.onOpenDisc_one, fun w hw ↦ ?_⟩
          rw [map_one, PowerSeries.evalAt_one, div_self (hP_ne_ball w hw)]
        | succ k ihk =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
          have ihk' := ihk (by omega)
          have hRk := hR_open (n - (k + 1)) (by omega)
          rw [hIcc, Finset.prod_insert hnot]
          refine ⟨hRk.1.mul ihk'.1, fun w hw ↦ ?_⟩
          rw [map_mul, PowerSeries.OnOpenDisc.evalAt_mul
              hRk.1.map_ofReal ihk'.1.map_ofReal hw,
            hRk.2 w hw, ihk'.2 w hw, show n - (k + 1) + 1 = n - k by omega]
          have hPnk_ne : ((genDyckCharPoly m (n - k)).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
            rcases le_or_gt (n - k) m with h1 | h1
            · rw [genDyckCharPoly_eq_one_of_le h1]; simp
            · have hle_r : rPrev ≤ smallestCharPolyRoot m (n - k - 1) :=
                hanti _ (by omega) (by omega)
              have hwk : ‖w‖ < smallestCharPolyRoot m (n - k - 1) := hw.trans_le hle_r
              have hne : w ≠ (smallestCharPolyRoot m (n - k - 1) : ℂ) := by
                intro heq
                rw [heq, Complex.norm_real, Real.norm_of_nonneg
                  (hinv_pos.trans (ih _ (by omega) (by omega)).1).le] at hwk
                exact hwk.false
              have hspec := (ih (n - k - 1) (by omega) (by omega)).2.2.2.2.2.1 w hwk.le hne
              rwa [show n - k - 1 + 1 = n - k by omega] at hspec
          field_simp [hPnk_ne, hP_ne_ball w hw]
      have hPm := hprod_eval m le_rfl
      have hK_disc : K.OnOpenDisc rPrev := PowerSeries.onOpenDisc_X.mul hPm.1
      have hK_eval : ∀ w : ℂ, ‖w‖ < rPrev →
          (K.map (algebraMap ℝ ℂ)).evalAt w =
            1 - ((genDyckCharPoly m (n + 1)).map (algebraMap ℝ ℂ)).eval w /
              ((genDyckCharPoly m n).map (algebraMap ℝ ℂ)).eval w := by
        intro w hw
        dsimp only [K]
        rw [map_mul, PowerSeries.map_X,
          PowerSeries.OnOpenDisc.evalAt_mul PowerSeries.onOpenDisc_X hPm.1.map_ofReal hw,
          PowerSeries.evalAt_X, hPm.2 w hw, genDyckCharPoly_succ hm hmn]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_X]
        have hB := hP_ne_ball w hw
        rw [div_eq_mul_inv, div_eq_mul_inv, sub_mul, mul_inv_cancel₀ hB]
        ring
      have hK_coeff1 : 0 < PowerSeries.coeff 1 K := by
        dsimp only [K]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          map_prod]
        have : ∏ j ∈ Finset.Icc 1 m, PowerSeries.constantCoeff (genDyckHeightSeries m (n - j)) =
            1 := Finset.prod_eq_one fun j _ ↦ constantCoeff_genDyckHeightSeries m (n - j)
        rw [this]; exact zero_lt_one
      have hK_coeff2 : 0 < PowerSeries.coeff 2 K := by
        dsimp only [K]
        rw [show (2 : ℕ) = 1 + 1 by rfl, PowerSeries.coeff_succ_X_mul]
        have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : 1 ∉ Finset.Icc 2 m := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.prod_insert hnot, PowerSeries.coeff_one_mul]
        have hcc_prod : PowerSeries.constantCoeff
            (∏ j ∈ Finset.Icc 2 m, genDyckHeightSeries m (n - j)) = 1 := by
          rw [map_prod]
          exact Finset.prod_eq_one fun j _ ↦ constantCoeff_genDyckHeightSeries m (n - j)
        have hR1_pos : 0 < PowerSeries.coeff 1 (genDyckHeightSeries m (n - 1)) := by
          rw [genDyckHeightSeries_def, PowerSeries.coeff_mk, one_mul, Nat.cast_pos,
            Finset.card_pos]
          let arch : GenDyckPath m (m + 1) 0 0 :=
            ((GenDyckPath.repeatRise m 0 m).cast rfl rfl (zero_add m)).append
              ((GenDyckPath.singleFall m m le_rfl).cast rfl rfl (Nat.sub_self m))
          refine ⟨arch, mem_genDyckFinset_iff.mpr ⟨fun h' hh' k hk ↦ ?_, fun _ hd ↦ by simp at hd⟩⟩
          obtain rfl := Option.some.inj hh'
          by_cases hkm : k ≤ m
          · rw [GenDyckPath.height_append_of_le _ _ hkm, GenDyckPath.height_cast]
            have hbd := (GenDyckPath.isHeightBounded_repeatRise (m := m) (j := 0) (r := m)
              (h := n - 1)).mpr (by omega)
            exact hbd k hkm
          · rw [show k = m + 1 by omega, GenDyckPath.height_self]; exact Nat.zero_le _
        have hnonneg_tail : 0 ≤ PowerSeries.coeff 1
            (∏ j ∈ Finset.Icc 2 m, genDyckHeightSeries m (n - j)) := by
          have := hasNonnegCoeffs_prod (Finset.Icc 2 m)
            (fun j _ ↦ instHasNonnegCoeffsGenDyckHeightSeries m (n - j))
          exact PowerSeries.HasNonnegCoeffs.coeff_nonneg this 1
        rw [hcc_prod, mul_one, constantCoeff_genDyckHeightSeries, mul_one]
        linarith
      have hK_r : K.evalAt r = 1 := by
        have hrc : ‖(r : ℂ)‖ < rPrev := by
          rw [Complex.norm_real, Real.norm_of_nonneg hr_mem.1.1]; exact hr_lt_rPrev
        have hc := hK_eval (r : ℂ) hrc
        rw [PowerSeries.evalAt_map_algebraMap, PowerSeries.evalAt_complex_ofReal,
          eval_map_ofReal, hr_zero, Complex.ofReal_zero, zero_div, sub_zero] at hc
        exact Complex.ofReal_injective hc
      have hcplx : ∀ z : ℂ, ‖z‖ ≤ r → z ≠ (r : ℂ) →
          ((genDyckCharPoly m (n + 1)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
        intro z hz hzne hz_zero
        have hz_ne0 : z ≠ 0 := by
          intro h0
          rw [h0, Polynomial.eval_map, Polynomial.eval₂_at_zero,
            coeff_zero_genDyckCharPoly] at hz_zero
          simp at hz_zero
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne0
        have hz_lt : ‖z‖ < rPrev := hz.trans_lt hr_lt_rPrev
        by_cases hz_real : z = (‖z‖ : ℂ)
        · have hnorm_lt : ‖z‖ < r := lt_of_le_of_ne hz fun heq ↦ hzne (by rw [hz_real, heq])
          have hpos_x := hr_pos_lt ‖z‖ (norm_nonneg z) hnorm_lt
          rw [hz_real, eval_map_ofReal] at hz_zero
          exact hpos_x.ne' (Complex.ofReal_injective hz_zero)
        · have hc_val := hK_eval z hz_lt
          rw [hz_zero, zero_div, sub_zero, PowerSeries.evalAt_map_algebraMap] at hc_val
          have hdaff := @PowerSeries.norm_evalAt_complex_lt_of_consecutive_pos K hK_nonneg rPrev
            hK_disc z hz_pos hz_lt hz_real 1 hK_coeff1 hK_coeff2
          have hmono := @PowerSeries.evalAt_mono K hK_nonneg rPrev hK_disc ‖z‖ r
            (norm_nonneg z) hz hr_lt_rPrev
          rw [hc_val, norm_one] at hdaff
          rw [hK_r] at hmono
          linarith
      have hderiv_neg : (Polynomial.derivative (genDyckCharPoly m (n + 1))).eval r < 0 := by
        have heq_on : ∀ᶠ x in 𝓝 r,
            (genDyckCharPoly m (n + 1)).eval x =
              (genDyckCharPoly m n).eval x * (1 - K.evalAt x) := by
          filter_upwards [Metric.ball_mem_nhds r (show 0 < rPrev - r by linarith)] with x hx
          rw [Metric.mem_ball, Real.dist_eq] at hx
          have hxr : |x| < rPrev := by
            have : |x| ≤ |x - r| + |r| := by simpa using abs_add_le (x - r) r
            rw [abs_of_nonneg hr_mem.1.1] at this
            linarith
          have hx_c : ‖(x : ℂ)‖ < rPrev := by rwa [Complex.norm_real, Real.norm_eq_abs]
          have hc := hK_eval (x : ℂ) hx_c
          rw [PowerSeries.evalAt_map_algebraMap, PowerSeries.evalAt_complex_ofReal,
            eval_map_ofReal, eval_map_ofReal] at hc
          have hc' : (1 - K.evalAt x : ℝ) =
              (genDyckCharPoly m (n + 1)).eval x / (genDyckCharPoly m n).eval x := by
            apply Complex.ofReal_injective
            push_cast
            rw [hc]
            ring
          have hPnx : (genDyckCharPoly m n).eval x ≠ 0 := by
            intro h0
            have h0c : ((genDyckCharPoly m n).map (algebraMap ℝ ℂ)).eval (x : ℂ) = 0 := by
              rw [eval_map_ofReal, h0, Complex.ofReal_zero]
            exact hP_ne_ball (x : ℂ) hx_c h0c
          rw [hc', mul_div_cancel₀ _ hPnx]
        have hr_abs : |r| < rPrev := by rwa [abs_of_nonneg hr_mem.1.1]
        have hdK := hK_disc.hasDerivAt_evalAt hr_abs
        have hd1m : HasDerivAt (fun x ↦ 1 - K.evalAt x) (-(d⁄dX K).evalAt r) r :=
          hdK.const_sub 1
        have hdP := (genDyckCharPoly m n).hasDerivAt r
        have hdmul := hdP.mul hd1m
        rw [hK_r, sub_self, mul_zero, zero_add] at hdmul
        have hdLHS := ((genDyckCharPoly m (n + 1)).hasDerivAt r).congr_of_eventuallyEq
          (Filter.EventuallyEq.symm heq_on)
        have huniq := hdLHS.unique hdmul
        have hPnr_pos : 0 < (genDyckCharPoly m n).eval r := by
          rw [show n = n - 1 + 1 by omega]
          exact hprev.2.2.2.1 r hr_mem.1.1 hr_lt_rPrev
        have hdK_nonneg : PowerSeries.HasNonnegCoeffs (d⁄dX K) :=
          @PowerSeries.instHasNonnegCoeffsDerivative _ _ _ _ _ hK_nonneg
        have hdK_pos : 1 ≤ (d⁄dX K).evalAt r := by
          have h0 := @PowerSeries.coeff_mul_pow_le_evalAt (d⁄dX K) hdK_nonneg rPrev r
            hK_disc.derivative hr_mem.1.1 hr_lt_rPrev 0
          rw [PowerSeries.coeff_derivative, pow_zero, mul_one] at h0
          norm_num at h0
          have hc0 : PowerSeries.coeff 1 K = 1 := by
            dsimp only [K]
            rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
              map_prod]
            exact Finset.prod_eq_one fun j _ ↦ constantCoeff_genDyckHeightSeries m (n - j)
          linarith
        rw [huniq]
        nlinarith
      exact ⟨hinv_lt_r, hr_mem.1.2, hr_zero, hr_pos_lt, fun _ ↦ hr_lt_rPrev, hcplx, hderiv_neg⟩

/-- `smallestCharPolyRoot m h` is strictly positive for all `m, h : ℕ`. -/
theorem smallestCharPolyRoot_pos (m h : ℕ) : 0 < smallestCharPolyRoot m h := by
  by_cases hm : 1 ≤ m ∧ m ≤ h
  · have hgamma := one_lt_gammaConst hm.1
    exact (inv_pos.mpr (zero_lt_one.trans hgamma)).trans
      (smallestCharPolyRoot_spec hm.1 h hm.2).1
  · rw [smallestCharPolyRoot_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hm)]
    exact zero_lt_one

/-- `smallestCharPolyRoot m h ≤ 1` for all `m, h : ℕ`. -/
theorem smallestCharPolyRoot_le_one (m h : ℕ) : smallestCharPolyRoot m h ≤ 1 := by
  by_cases hm : 1 ≤ m ∧ m ≤ h
  · exact (smallestCharPolyRoot_spec hm.1 h hm.2).2.1
  · rw [smallestCharPolyRoot_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hm)]

/-- `smallestCharPolyRoot m h` is a root of `genDyckCharPoly m (h + 1)` when `1 ≤ m` and `m ≤ h`. -/
theorem eval_smallestCharPolyRoot {m h : ℕ} (hm : 1 ≤ m) (hh : m ≤ h) :
    (genDyckCharPoly m (h + 1)).eval (smallestCharPolyRoot m h) = 0 :=
  (smallestCharPolyRoot_spec hm h hh).2.2.1

/-- `genDyckCharPoly m (h + 1)` is strictly positive on `[0, smallestCharPolyRoot m h)`. -/
theorem pos_eval_of_lt_smallestCharPolyRoot {m h : ℕ} (hm : 1 ≤ m) (hh : m ≤ h) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < smallestCharPolyRoot m h) :
    0 < (genDyckCharPoly m (h + 1)).eval x :=
  (smallestCharPolyRoot_spec hm h hh).2.2.2.1 x hx0 hx

/-- `1 ≤ betaConst m h` for all `m, h : ℕ`. -/
theorem one_le_betaConst (m h : ℕ) : 1 ≤ betaConst m h := by
  rw [betaConst_def]
  exact one_le_inv_iff₀.mpr ⟨smallestCharPolyRoot_pos m h, smallestCharPolyRoot_le_one m h⟩

/-- `betaConst m h < (m + 1) * (1 + 1 / m)^m` whenever `1 ≤ m`. -/
theorem betaConst_lt_gammaConst {m : ℕ} (hm : 1 ≤ m) (h : ℕ) :
    betaConst m h < (m + 1 : ℝ) * (1 + 1 / (m : ℝ)) ^ m := by
  rw [betaConst_def]
  by_cases hh : m ≤ h
  · have hlt := (smallestCharPolyRoot_spec hm h hh).1
    have hinv_pos : 0 < (gammaConst m)⁻¹ := inv_pos.mpr (zero_lt_one.trans (one_lt_gammaConst hm))
    exact (inv_lt_inv₀ (smallestCharPolyRoot_pos m h) hinv_pos).mpr hlt |>.trans_eq
      (inv_inv (gammaConst m))
  · rw [smallestCharPolyRoot_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h'.2 hh), inv_one]
    exact one_lt_gammaConst hm

/-- `betaConst m h < (m + 1) * exp 1` whenever `1 ≤ m`. -/
theorem betaConst_lt_mul_exp {m : ℕ} (hm : 1 ≤ m) (h : ℕ) :
    betaConst m h < (m + 1 : ℝ) * Real.exp 1 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt1 : 1 + 1 / (m : ℝ) < Real.exp (1 / (m : ℝ)) := by
    simpa [add_comm] using Real.add_one_lt_exp (by positivity : (1 / (m : ℝ)) ≠ 0)
  have hpow : (1 + 1 / (m : ℝ)) ^ m < Real.exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m
        < (Real.exp (1 / (m : ℝ))) ^ m := pow_lt_pow_left₀ hlt1 (by positivity) (by omega)
      _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp 1 := by rw [mul_one_div_cancel hm0.ne']
  exact (betaConst_lt_gammaConst hm h).trans (mul_lt_mul_of_pos_left hpow (by positivity))

private theorem coeff_geom_inv {r : ℝ} (_hr : r ≠ 0) :
    (1 - PowerSeries.C r⁻¹ * PowerSeries.X : ℝ⟦X⟧) * (PowerSeries.mk fun t ↦ (r⁻¹) ^ t) = 1 := by
  ext n
  rcases n with _ | t
  · simp
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero t)), pow_succ', sub_self]

/-- Exponential upper bound on closed `h`-height-bounded `m`-Dyck paths
: for `1 ≤ m` and `m ≤ h`, there exists `c_b > 0` such that
`#(genDyckFinset m (t * (m + 1)) 0 0 (some h) none) ≤ c_b * (betaConst m h) ^ t` for all `t`. -/
theorem exists_const_card_genDyckFinset_height_le {m h : ℕ} (hm : 1 ≤ m) (hh : m ≤ h) :
    ∃ c_b > 0, ∀ t : ℕ,
      ((genDyckFinset m (t * (m + 1)) 0 0 (some h) none).card : ℝ) ≤
        c_b * (betaConst m h) ^ t := by
  have hspec := smallestCharPolyRoot_spec hm h hh
  set r := smallestCharPolyRoot m h
  have hr_pos : 0 < r := smallestCharPolyRoot_pos m h
  have hr_zero : (genDyckCharPoly m (h + 1)).eval r = 0 := hspec.2.2.1
  have hr_cplx : ∀ z : ℂ, ‖z‖ ≤ r → z ≠ (r : ℂ) →
      ((genDyckCharPoly m (h + 1)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := hspec.2.2.2.2.2.1
  have hderiv_neg : (Polynomial.derivative (genDyckCharPoly m (h + 1))).eval r < 0 :=
    hspec.2.2.2.2.2.2
  have hdvd : Polynomial.X - Polynomial.C r ∣ genDyckCharPoly m (h + 1) :=
    Polynomial.dvd_iff_isRoot.mpr hr_zero
  obtain ⟨Q₀, hQ₀⟩ := hdvd
  let L : Polynomial ℝ := 1 - Polynomial.C r⁻¹ * Polynomial.X
  let Q : Polynomial ℝ := Polynomial.C (-r) * Q₀
  have hDQ : genDyckCharPoly m (h + 1) = L * Q := by
    calc genDyckCharPoly m (h + 1)
        = (Polynomial.X - Polynomial.C r) * Q₀ := hQ₀
      _ = L * Q := by
          dsimp only [L, Q]
          have h1 : (1 - Polynomial.C r⁻¹ * Polynomial.X) * Polynomial.C (-r) =
              Polynomial.X - Polynomial.C r := by
            calc (1 - Polynomial.C r⁻¹ * Polynomial.X) * Polynomial.C (-r)
                = Polynomial.C (-r) - (Polynomial.C r⁻¹ * Polynomial.C (-r)) * Polynomial.X := by
                    ring
              _ = Polynomial.C (-r) - Polynomial.C (r⁻¹ * (-r)) * Polynomial.X := by
                    rw [← Polynomial.C_mul]
              _ = Polynomial.C (-r) - Polynomial.C (-1) * Polynomial.X := by
                    rw [mul_neg, inv_mul_cancel₀ hr_pos.ne']
              _ = Polynomial.X - Polynomial.C r := by
                    simp only [map_neg, map_one]; ring
          rw [← mul_assoc, h1]
  have hL_eval : L.eval r = 0 := by
    simp [L, inv_mul_cancel₀ hr_pos.ne']
  have hQ_pos : 0 < Q.eval r := by
    have hd := congrArg (Polynomial.eval r) (congrArg Polynomial.derivative hDQ)
    rw [Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul (p := Polynomial.derivative L) (q := Q),
      Polynomial.eval_mul (p := L) (q := Polynomial.derivative Q),
      hL_eval, zero_mul, add_zero] at hd
    have hdL : (Polynomial.derivative L).eval r = -r⁻¹ := by
      simp [L, Polynomial.derivative_sub, Polynomial.derivative_one]
    rw [hdL] at hd
    nlinarith [inv_pos.mpr hr_pos]
  have hQ0 : Q.coeff 0 = 1 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hDQ
    rw [coeff_zero_genDyckCharPoly, Polynomial.mul_coeff_zero] at hc
    have hL0 : L.coeff 0 = 1 := by simp [L]
    rw [hL0, one_mul] at hc
    exact hc.symm
  have hQc_ne : ∀ z : ℂ, ‖z‖ ≤ r → (Q.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro z hz hQz
    by_cases hzr : z = (r : ℂ)
    · rw [hzr, eval_map_ofReal] at hQz
      exact hQ_pos.ne' (Complex.ofReal_injective hQz)
    · have hDc : ((genDyckCharPoly m (h + 1)).map (algebraMap ℝ ℂ)).eval z = 0 := by
        rw [hDQ, Polynomial.map_mul, Polynomial.eval_mul, hQz, mul_zero]
      exact hr_cplx z hz hzr hDc
  have hP_pos : 0 < (genDyckCharPoly m h).eval r := by
    rcases eq_or_lt_of_le hh with rfl | hlt
    · rw [genDyckCharPoly_eq_one_of_le le_rfl, Polynomial.eval_one]; exact zero_lt_one
    · have hr_lt := hspec.2.2.2.2.1 hlt
      have hpos := pos_eval_of_lt_smallestCharPolyRoot hm (by omega : m ≤ h - 1) hr_pos.le hr_lt
      rwa [show h - 1 + 1 = h by omega] at hpos
  let κ : ℝ := (genDyckCharPoly m h).eval r / Q.eval r
  have hκ_pos : 0 < κ := div_pos hP_pos hQ_pos
  have hPQ_root : (genDyckCharPoly m h - Polynomial.C κ * Q).eval r = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, κ]
    rw [div_mul_cancel₀ _ hQ_pos.ne', sub_self]
  obtain ⟨S₀, hS₀⟩ := Polynomial.dvd_iff_isRoot.mpr hPQ_root
  let S : Polynomial ℝ := Polynomial.C (-r) * S₀
  have hPS : genDyckCharPoly m h - Polynomial.C κ * Q = L * S := by
    calc genDyckCharPoly m h - Polynomial.C κ * Q
        = (Polynomial.X - Polynomial.C r) * S₀ := hS₀
      _ = L * S := by
          dsimp only [L, S]
          have h1 : (1 - Polynomial.C r⁻¹ * Polynomial.X) * Polynomial.C (-r) =
              Polynomial.X - Polynomial.C r := by
            calc (1 - Polynomial.C r⁻¹ * Polynomial.X) * Polynomial.C (-r)
                = Polynomial.C (-r) - (Polynomial.C r⁻¹ * Polynomial.C (-r)) * Polynomial.X := by
                    ring
              _ = Polynomial.C (-r) - Polynomial.C (r⁻¹ * (-r)) * Polynomial.X := by
                    rw [← Polynomial.C_mul]
              _ = Polynomial.C (-r) - Polynomial.C (-1) * Polynomial.X := by
                    rw [mul_neg, inv_mul_cancel₀ hr_pos.ne']
              _ = Polynomial.X - Polynomial.C r := by
                    simp only [map_neg, map_one]; ring
          rw [← mul_assoc, h1]
  let G : ℝ⟦X⟧ := PowerSeries.mk fun t ↦ (r⁻¹) ^ t
  let H : ℝ⟦X⟧ := (S : ℝ⟦X⟧) * (Q : ℝ⟦X⟧)⁻¹
  have hL_coe : (L : ℝ⟦X⟧) = 1 - PowerSeries.C r⁻¹ * PowerSeries.X := by
    dsimp only [L]; push_cast; rfl
  have hLG : (L : ℝ⟦X⟧) * G = 1 := by rw [hL_coe]; exact coeff_geom_inv hr_pos.ne'
  have hQ_cc : PowerSeries.constantCoeff (Q : ℝ⟦X⟧) ≠ 0 := by
    rw [constantCoeff_coe_polynomial, hQ0]; exact one_ne_zero
  have hD_cc : PowerSeries.constantCoeff (genDyckCharPoly m (h + 1) : ℝ⟦X⟧) ≠ 0 := by
    rw [constantCoeff_coe_polynomial, coeff_zero_genDyckCharPoly]; exact one_ne_zero
  have hR_split : genDyckHeightSeries m h = PowerSeries.C κ * G + H := by
    have hDR : (genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * genDyckHeightSeries m h =
        (genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * (PowerSeries.C κ * G + H) := by
      rw [genDyckCharPoly_mul_genDyckHeightSeries hm h]
      calc (genDyckCharPoly m h : ℝ⟦X⟧)
          = (Polynomial.C κ : ℝ⟦X⟧) * (Q : ℝ⟦X⟧) + (L : ℝ⟦X⟧) * (S : ℝ⟦X⟧) := by
            have h1 := congrArg (fun p : Polynomial ℝ ↦ (p : ℝ⟦X⟧)) hPS
            rw [Polynomial.coe_sub (genDyckCharPoly m h) _,
              Polynomial.coe_mul (Polynomial.C κ) Q, Polynomial.coe_mul L S] at h1
            exact (sub_eq_iff_eq_add.mp h1).trans (add_comm _ _)
        _ = (L : ℝ⟦X⟧) * (Q : ℝ⟦X⟧) * (PowerSeries.C κ * G + (S : ℝ⟦X⟧) * (Q : ℝ⟦X⟧)⁻¹) := by
            calc (Polynomial.C κ : ℝ⟦X⟧) * (Q : ℝ⟦X⟧) + (L : ℝ⟦X⟧) * (S : ℝ⟦X⟧)
                = PowerSeries.C κ * ((L : ℝ⟦X⟧) * G) * (Q : ℝ⟦X⟧) +
                    (L : ℝ⟦X⟧) * ((S : ℝ⟦X⟧) * ((Q : ℝ⟦X⟧)⁻¹ * (Q : ℝ⟦X⟧))) := by
                  rw [hLG, PowerSeries.inv_mul_cancel _ hQ_cc]; simp
              _ = (L : ℝ⟦X⟧) * (Q : ℝ⟦X⟧) *
                    (PowerSeries.C κ * G + (S : ℝ⟦X⟧) * (Q : ℝ⟦X⟧)⁻¹) := by ring
        _ = (genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * (PowerSeries.C κ * G + H) := by
            rw [← Polynomial.coe_mul L Q, ← hDQ]
    calc genDyckHeightSeries m h
        = ((genDyckCharPoly m (h + 1) : ℝ⟦X⟧)⁻¹ * (genDyckCharPoly m (h + 1) : ℝ⟦X⟧)) *
            genDyckHeightSeries m h := by rw [PowerSeries.inv_mul_cancel _ hD_cc, one_mul]
      _ = (genDyckCharPoly m (h + 1) : ℝ⟦X⟧)⁻¹ *
            ((genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * genDyckHeightSeries m h) := mul_assoc _ _ _
      _ = (genDyckCharPoly m (h + 1) : ℝ⟦X⟧)⁻¹ *
            ((genDyckCharPoly m (h + 1) : ℝ⟦X⟧) * (PowerSeries.C κ * G + H)) := by rw [hDR]
      _ = PowerSeries.C κ * G + H := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hD_cc, one_mul]
  have hQH : (Q : ℝ⟦X⟧) * H = (S : ℝ⟦X⟧) := by
    dsimp only [H]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hQ_cc, mul_one]
  have hH_an := onOpenDisc_and_evalAt_of_mul_eq_poly hQ0 hQH (fun z hz ↦ hQc_ne z hz.le)
  let g : ℂ → ℂ := fun z ↦ (S.map (algebraMap ℝ ℂ)).eval z / (Q.map (algebraMap ℝ ℂ)).eval z
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) r) :=
    (S.map (algebraMap ℝ ℂ)).continuous.continuousOn.div
      (Q.map (algebraMap ℝ ℂ)).continuous.continuousOn
      fun z hz ↦ hQc_ne z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact ((S.map (algebraMap ℝ ℂ)).differentiable.differentiableAt.div
      (Q.map (algebraMap ℝ ℂ)).differentiable.differentiableAt
      (hQc_ne z hzr.le)).differentiableWithinAt
  let C₂ : ℝ := sSup ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r)
  have hC₂_nonneg : 0 ≤ C₂ := Real.sSup_nonneg fun y ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hH_ser : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((PowerSeries.coeff n H : ℝ) : ℂ))
      0 (Real.toNNReal r) := by
    have hRnn : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr_pos.le
    have hH_cplx : (H.map (algebraMap ℝ ℂ)).OnOpenDisc (Real.toNNReal r : ℝ) := by
      rw [hRnn]; exact hH_an.1.map_ofReal
    have hser := hasFPowerSeriesOnBall_of_onOpenDisc_complex
      (Real.toNNReal_pos.mpr hr_pos) hH_cplx
    refine ⟨hser.r_le, hser.r_pos, fun {y} hy ↦ ?_⟩
    have hy' : ‖y‖ < r := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe, hRnn] at hy
      exact hy
    have hsum := hser.hasSum hy
    rw [zero_add, hH_an.2 y hy'] at hsum
    simpa [g, PowerSeries.coeff_map] using hsum
  refine ⟨κ + C₂, by linarith, fun t ↦ ?_⟩
  have hcoeff_R : ((genDyckFinset m (t * (m + 1)) 0 0 (some h) none).card : ℝ) =
      κ * (r⁻¹) ^ t + PowerSeries.coeff t H := by
    have := congrArg (PowerSeries.coeff t) hR_split
    simpa [genDyckHeightSeries_def, G, PowerSeries.coeff_C_mul] using this
  have hiter : iteratedDeriv t g 0 / (t.factorial : ℂ) = ((PowerSeries.coeff t H : ℝ) : ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hH_ser.iteratedFDeriv_eq_sum_of_completeSpace]
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
      one_pow, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    have hfac : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    field_simp [hfac]
  have hH_bd : |PowerSeries.coeff t H| ≤ C₂ * (r⁻¹) ^ t := by
    have hcauchy := Complex.norm_iteratedDeriv_zero_div_factorial_le hr_pos hg_cont hg_diff t
    rw [hiter, Complex.norm_real, Real.norm_eq_abs] at hcauchy
    simpa [C₂, div_eq_mul_inv, inv_pow] using hcauchy
  rw [hcoeff_R, betaConst_def]
  calc κ * (r⁻¹) ^ t + PowerSeries.coeff t H
      ≤ κ * (r⁻¹) ^ t + |PowerSeries.coeff t H| := by linarith [le_abs_self (PowerSeries.coeff t H)]
    _ ≤ κ * (r⁻¹) ^ t + C₂ * (r⁻¹) ^ t := by linarith
    _ = (κ + C₂) * (r⁻¹) ^ t := by ring

/-! ### Chebyshev formula for `m = 1` -/

private theorem eval_genDyckCharPoly_one_eq_U (y : ℝ) (hy : y ≠ 0) (n : ℕ) :
    (2 * y) ^ n * (genDyckCharPoly 1 n).eval (4 * y ^ 2)⁻¹ =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [Polynomial.Chebyshev.U_one]
    · change (2 * y) ^ (n + 2) * (genDyckCharPoly 1 (n + 2)).eval (4 * y ^ 2)⁻¹ =
        (Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ)).eval y
      have hrec := genDyckCharPoly_succ (m := 1) (n := n + 1) le_rfl (by omega)
      rw [Nat.add_sub_cancel] at hrec
      have heval : (genDyckCharPoly 1 (n + 2)).eval (4 * y ^ 2)⁻¹ =
          (genDyckCharPoly 1 (n + 1)).eval (4 * y ^ 2)⁻¹ -
            (4 * y ^ 2)⁻¹ * (genDyckCharPoly 1 n).eval (4 * y ^ 2)⁻¹ := by
        rw [hrec]; simp
      have hU := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
      have hU_eval := congrArg (Polynomial.eval y) hU
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hU_eval
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hU1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      have hU2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      rw [hU2, hU_eval, hU1, ← ih1, ← ih0, heval]
      have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
      have h4y : 4 * y ^ 2 = (2 * y) ^ 2 := by ring
      rw [h4y]
      field_simp [h2y]
      ring

/-- Chebyshev trigonometric evaluation of `genDyckCharPoly 1 n`
. -/
theorem eval_genDyckCharPoly_one {x θ : ℝ} (hx : 0 < x) (hxθ : x = 1 / (4 * (Real.cos θ) ^ 2))
    (hsin : Real.sin θ ≠ 0) (n : ℕ) :
    (2 * Real.cos θ) ^ n * (genDyckCharPoly 1 n).eval x =
      Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ := by
  have hcos : Real.cos θ ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero, mul_zero, div_zero] at hxθ
    linarith
  have hxinv : x = (4 * (Real.cos θ) ^ 2)⁻¹ := by rw [hxθ, one_div]
  rw [hxinv, eval_genDyckCharPoly_one_eq_U (Real.cos θ) hcos n, eq_div_iff hsin]
  simp

/-- `genDyckCharPoly 1 n` is strictly positive on `[0, 1 / 4]` for all `n : ℕ`. -/
theorem pos_eval_genDyckCharPoly_one_of_le_quarter {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4)
    (n : ℕ) : 0 < (genDyckCharPoly 1 n).eval x := by
  have hinv : (gammaConst 1)⁻¹ = 1 / 4 := by
    rw [gammaConst]; norm_num
  exact (pos_eval_genDyckCharPoly_of_le_inv_gammaConst le_rfl hx0 (hx.trans hinv.symm.le) n).1

/-- Closed-form Chebyshev expression for `betaConst 1 h` when `1 ≤ h`. -/
theorem betaConst_one {h : ℕ} (hh : 1 ≤ h) :
    betaConst 1 h = 4 * (Real.cos (Real.pi / ((h : ℝ) + 2))) ^ 2 := by
  set θ := Real.pi / ((h : ℝ) + 2)
  have hh2 : (3 : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hh 2
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh2
  have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_le.trans_lt (by linarith [Real.pi_pos])
  have hθ_lt_pi : θ < Real.pi := hθ_lt_pi2.trans (by linarith [Real.pi_pos])
  have hcos_ge : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_pi.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
  have hcos_pos : 0 < Real.cos θ := by linarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  set rStar : ℝ := (4 * (Real.cos θ) ^ 2)⁻¹
  have hrStar_pos : 0 < rStar := by positivity
  have hrStar_eval : (genDyckCharPoly 1 (h + 1)).eval rStar = 0 := by
    have hev := eval_genDyckCharPoly_one hrStar_pos
      (by dsimp only [rStar]; rw [one_div]) hsin_pos.ne' (h + 1)
    have hsin0 : Real.sin (((((h + 1 : ℕ) : ℝ) + 1) * θ)) = 0 := by
      have harg : ((((h + 1 : ℕ) : ℝ) + 1) * θ) = Real.pi := by
        dsimp only [θ]; push_cast
        have hne : (h : ℝ) + 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [harg, Real.sin_pi]
    rw [hsin0, zero_div] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ (mul_ne_zero two_ne_zero hcos_pos.ne'))
  set r := smallestCharPolyRoot 1 h
  have hr_pos : 0 < r := smallestCharPolyRoot_pos 1 h
  have hr_le : r ≤ rStar := by
    by_contra hlt
    push Not at hlt
    have hpos := pos_eval_of_lt_smallestCharPolyRoot le_rfl hh hrStar_pos.le hlt
    linarith
  have hr_gt_quarter : 1 / 4 < r := by
    by_contra hle
    push Not at hle
    have hpos := pos_eval_genDyckCharPoly_one_of_le_quarter hr_pos.le hle (h + 1)
    have hzr := eval_smallestCharPolyRoot le_rfl hh
    linarith
  have hr_eq : r = rStar := by
    refine le_antisymm hr_le ?_
    by_contra hlt
    push Not at hlt
    set y : ℝ := (2 * Real.sqrt r)⁻¹
    have hsqrt_gt : 1 < 2 * Real.sqrt r := by
      have hsq : (1 : ℝ) ^ 2 < (2 * Real.sqrt r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le]; linarith
      nlinarith [Real.sqrt_nonneg r]
    have hy_lt1 : y < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
    have hy_gt_cos : Real.cos θ < y := by
      have hy_pos : 0 < y := by positivity
      have hsq : (Real.cos θ) ^ 2 < y ^ 2 := by
        have h1 : y ^ 2 = (4 * r)⁻¹ := by
          dsimp only [y]; rw [inv_pow, mul_pow, Real.sq_sqrt hr_pos.le]; ring
        have h2 : (Real.cos θ) ^ 2 = (4 * rStar)⁻¹ := by
          dsimp only [rStar]; field_simp [hcos_pos.ne']
        rw [h1, h2]
        exact inv_strictAnti₀ (by positivity) (by linarith)
      nlinarith
    set φ : ℝ := Real.arccos y
    have hφ_pos : 0 < φ := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by linarith) hy_lt1 le_rfl
    have hφ_lt_θ : φ < θ := by
      rw [← Real.arccos_cos hθ_pos.le hθ_lt_pi.le]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos θ) hy_gt_cos hy_lt1.le
    have hcos_φ : Real.cos φ = y := Real.cos_arccos (by linarith) hy_lt1.le
    have hφ_lt_pi : φ < Real.pi := hφ_lt_θ.trans hθ_lt_pi
    have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
    have hr_φ : r = 1 / (4 * (Real.cos φ) ^ 2) := by
      rw [hcos_φ]; dsimp only [y]; rw [inv_pow, mul_pow, Real.sq_sqrt hr_pos.le]
      field_simp [hr_pos.ne']; ring
    have hev := eval_genDyckCharPoly_one hr_pos hr_φ hsin_φ.ne' (h + 1)
    rw [eval_smallestCharPolyRoot le_rfl hh, mul_zero, eq_comm, div_eq_zero_iff] at hev
    have hsin_zero : Real.sin ((((h + 1 : ℕ) : ℝ) + 1) * φ) = 0 := hev.resolve_right hsin_φ.ne'
    have harg_pos : 0 < ((((h + 1 : ℕ) : ℝ) + 1) * φ) := mul_pos (by positivity) hφ_pos
    have harg_lt : ((((h + 1 : ℕ) : ℝ) + 1) * φ) < Real.pi := by
      have : ((((h + 1 : ℕ) : ℝ) + 1) * θ) = Real.pi := by
        dsimp only [θ]; push_cast
        have hne : (h : ℝ) + 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [← this]
      exact mul_lt_mul_of_pos_left hφ_lt_θ (by positivity)
    exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne' hsin_zero
  rw [betaConst_def, show smallestCharPolyRoot 1 h = r from rfl, hr_eq]
  dsimp only [rStar]; rw [inv_inv]

/-! ### Non-vacuity witnesses -/

/-- Witness at `m = 1, h = 1`: `P_{1, 2}(X) = 1 - X`. -/
theorem genDyckCharPoly_one_two : genDyckCharPoly 1 2 = 1 - Polynomial.X := by
  rw [genDyckCharPoly_succ le_rfl le_rfl, Nat.sub_self,
    genDyckCharPoly_eq_one_of_le le_rfl, genDyckCharPoly_eq_one_of_le (Nat.zero_le 1), mul_one]

/-- Witness at `m = 1, h = 1`: `smallestCharPolyRoot 1 1 = 1` and
`betaConst 1 1 = 1 = 4 * cos^2(π / 3)`. -/
theorem betaConst_one_one :
    smallestCharPolyRoot 1 1 = 1 ∧
      betaConst 1 1 = 1 ∧ betaConst 1 1 = 4 * (Real.cos (Real.pi / 3)) ^ 2 := by
  have h1 : betaConst 1 1 = 4 * (Real.cos (Real.pi / 3)) ^ 2 := by
    simpa only [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] using betaConst_one (h := 1) le_rfl
  have hval : 4 * (Real.cos (Real.pi / 3)) ^ 2 = 1 := by
    rw [Real.cos_pi_div_three]; norm_num
  have hb : betaConst 1 1 = 1 := h1.trans hval
  have hr : smallestCharPolyRoot 1 1 = 1 := by
    have := congrArg Inv.inv hb
    rwa [betaConst_def, inv_inv, inv_one] at this
  exact ⟨hr, hb, h1⟩

/-- Witness at `m = 1, h = 2`: `betaConst 1 2 = 2 = 4 * cos^2(π / 4)`. -/
theorem betaConst_one_two :
    betaConst 1 2 = 2 ∧ betaConst 1 2 = 4 * (Real.cos (Real.pi / 4)) ^ 2 := by
  have h1 : betaConst 1 2 = 4 * (Real.cos (Real.pi / 4)) ^ 2 := by
    simpa only [show ((2 : ℕ) : ℝ) + 2 = 4 by norm_num] using betaConst_one (h := 2) (by omega)
  have hval : 4 * (Real.cos (Real.pi / 4)) ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨h1.trans hval, h1⟩

end Combinatorics
