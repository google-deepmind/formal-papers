module

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kermack–McKendrick SIR Epidemic Model and Final Size via Lambert $W$

This module formalizes the classical Kermack–McKendrick susceptible-infected-recovered (SIR)
ordinary differential equation system on the unit mass simplex `ODE.massSimplex (Fin 3) 1`, proves
global forward well-posedness, positivity and monotonicity of compartments, asymptotic extinction
of the infective fraction ($I(t) \to 0$), the Kermack–McKendrick first integral
$S + I - \mathcal{R}_0^{-1} \ln S$, and the Ma–Earn final-size equation in both finite-seed and
zero-seed ($I(0) \to 0^+$) Lambert $W_0$ forms.

## Main declarations

* `ODE.sirVectorField`, `ODE.sirVectorField_def`, `ODE.sirVectorField_apply_zero`,
  `ODE.sirVectorField_apply_one`, `ODE.sirVectorField_apply_two`: the SIR vector field
  $(-\beta S I,\, \beta S I - \gamma I,\, \gamma I)$ on `EuclideanSpace ℝ (Fin 3)`.
* `ODE.sirVectorField_sum_eq_zero`, `ODE.sirVectorField_inward`,
  `ODE.lipschitzOnWith_sirVectorField_boxCube`: conservation, boundary inwardness, and Lipschitz
  regularity on `ODE.boxCube (Fin 3) 0 1`.
* `ODE.existsUnique_sir_sol_on_Icc`, `ODE.existsUnique_sir_global_sol`: finite-horizon and global
  forward existence and uniqueness in `ODE.massSimplex (Fin 3) 1`.
* `ODE.sir_S_pos`, `ODE.sir_I_pos`, `ODE.sir_S_antitone`, `ODE.sir_R_monotone`,
  `ODE.sir_tendsto_limits`, `ODE.sir_first_integral`, `ODE.sir_S_limit_pos_and_le`,
  `ODE.sir_final_size_ode_eq`: positivity, monotonicity, convergence $I(t) \to 0$, conservation
  law, and exact finite-seed final size via `Real.lambertW`.
* `ODE.sirFinalSize`, `ODE.sirFinalSize_def`, `ODE.sirFinalSize_one`,
  `ODE.sirFinalSize_implicit_eq`, `ODE.sirFinalSize_eq_zero_iff`, `ODE.sirFinalSize_pos_iff`,
  `ODE.sirFinalSize_nonneg`, `ODE.sirFinalSize_lt_sub_one`, `ODE.sirFinalSize_le_sub_one`,
  `ODE.sirFinalSize_unique_pos`, `ODE.tendsto_sir_finalSize_zero_seed`,
  `ODE.continuousOn_sirFinalSize`, `ODE.sirFinalSize_antitoneOn`,
  `ODE.sirFinalSize_strictAntiOn`, `ODE.sirFinalSize_div_sub_eq_one_sub_exp`,
  `ODE.sirFinalSize_div_sub_strictAntiOn`, `ODE.sirFinalSize_nonvacuous_witness`: zero-seed SIR
  final size $\phi(x) = 1 - x + \mathcal{R}_0^{-1} W_0(-\mathcal{R}_0(1-x)e^{-\mathcal{R}_0(1-x)})$
  and its complete analytical API.

## References

* Irena Papst, Kevin P. O'Keeffe, Steven H. Strogatz, *Modeling the interplay between seasonal
  flu outcomes and individual vaccination decisions*, arXiv:2101.07926 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. SIR Vector Field and Global Forward Well-Posedness -/

section SirWellPosed

/-- The normalized Kermack–McKendrick SIR vector field on `EuclideanSpace ℝ (Fin 3)` with
transmission rate `β` and recovery rate `γ`, acting on `(S, I, R)` by
`(-β * S * I, β * S * I - γ * I, γ * I)`. -/
def sirVectorField (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-β * x 0 * x 1, β * x 0 * x 1 - γ * x 1, γ * x 1]

/-- Defining equality for `ODE.sirVectorField`. -/
theorem sirVectorField_def (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirVectorField β γ x =
      WithLp.toLp 2 ![-β * x 0 * x 1, β * x 0 * x 1 - γ * x 1, γ * x 1] := rfl

/-- Susceptible coordinate of `ODE.sirVectorField β γ x`. -/
@[simp, grind =]
theorem sirVectorField_apply_zero (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirVectorField β γ x 0 = -β * x 0 * x 1 := rfl

/-- Infected coordinate of `ODE.sirVectorField β γ x`. -/
@[simp, grind =]
theorem sirVectorField_apply_one (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirVectorField β γ x 1 = β * x 0 * x 1 - γ * x 1 := rfl

/-- Recovered coordinate of `ODE.sirVectorField β γ x`. -/
@[simp, grind =]
theorem sirVectorField_apply_two (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirVectorField β γ x 2 = γ * x 1 := rfl

/-- `ODE.sirVectorField β γ` conserves total population mass. -/
theorem sirVectorField_sum_eq_zero (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, sirVectorField β γ x i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [sirVectorField_apply_zero, sirVectorField_apply_one, sirVectorField_apply_two]
  ring

/-- For `0 ≤ β` and `0 ≤ γ`, `ODE.sirVectorField β γ` points inward on the boundary faces of
`ODE.nonnegOrthant (Fin 3)`. -/
theorem sirVectorField_inward {β γ : ℝ} (_hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ nonnegOrthant (Fin 3))
    (i : Fin 3) (hxi : x i = 0) :
    0 ≤ sirVectorField β γ x i := by
  fin_cases i
  · change 0 ≤ -β * x 0 * x 1
    have h0 : x 0 = 0 := hxi
    rw [h0]
    ring_nf
    exact le_rfl
  · change 0 ≤ β * x 0 * x 1 - γ * x 1
    have h1 : x 1 = 0 := hxi
    rw [h1]
    ring_nf
    exact le_rfl
  · change 0 ≤ γ * x 1
    exact mul_nonneg hγ (hx 1)

/-- For `0 ≤ β` and `0 ≤ γ`, `ODE.sirVectorField β γ` is `3 * (β + γ)`-Lipschitz on
`ODE.boxCube (Fin 3) 0 1`. -/
theorem lipschitzOnWith_sirVectorField_boxCube {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    LipschitzOnWith ⟨3 * (β + γ), by positivity⟩ (sirVectorField β γ)
      (boxCube (Fin 3) 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖sirVectorField β γ x - sirVectorField β γ y‖ ≤ 3 * (β + γ) * ‖x - y‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, sirVectorField_apply_zero, sirVectorField_apply_one,
    sirVectorField_apply_two]
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
  have hx1 : 0 ≤ x 1 ∧ x 1 ≤ 1 := hx 1
  have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hy 0
  have hy1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := hy 1
  set d0 : ℝ := x 0 - y 0
  set d1 : ℝ := x 1 - y 1
  set d2 : ℝ := x 2 - y 2
  have hprod : |x 0 * x 1 - y 0 * y 1| ≤ |d0| + |d1| := by
    have hid : x 0 * x 1 - y 0 * y 1 = d0 * x 1 + y 0 * d1 := by dsimp [d0, d1]; ring
    rw [hid]
    calc |d0 * x 1 + y 0 * d1|
      _ ≤ |d0 * x 1| + |y 0 * d1| := abs_add_le _ _
      _ = |d0| * |x 1| + |y 0| * |d1| := by rw [abs_mul, abs_mul]
      _ ≤ |d0| * 1 + 1 * |d1| := add_le_add
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hx1.2⟩) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, hy0.2⟩) (abs_nonneg _))
      _ = |d0| + |d1| := by ring
  have hsq_norm : d0 ^ 2 + d1 ^ 2 ≤ d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by linarith [sq_nonneg d2]
  have hprod_sq : (x 0 * x 1 - y 0 * y 1) ^ 2 ≤ 2 * (d0 ^ 2 + d1 ^ 2) := by
    have h1 : (x 0 * x 1 - y 0 * y 1) ^ 2 ≤ (|d0| + |d1|) ^ 2 := by
      rw [← sq_abs (x 0 * x 1 - y 0 * y 1)]
      exact sq_le_sq'
        (by linarith [abs_nonneg d0, abs_nonneg d1, abs_nonneg (x 0 * x 1 - y 0 * y 1)]) hprod
    nlinarith [sq_nonneg (|d0| - |d1|), sq_abs d0, sq_abs d1]
  have hv0 : (-β * x 0 * x 1 - -β * y 0 * y 1) ^ 2 ≤ 2 * β ^ 2 * (d0 ^ 2 + d1 ^ 2) := by
    have h0eq : -β * x 0 * x 1 - -β * y 0 * y 1 = -β * (x 0 * x 1 - y 0 * y 1) := by ring
    rw [h0eq, mul_pow, neg_sq]
    calc β ^ 2 * (x 0 * x 1 - y 0 * y 1) ^ 2
      _ ≤ β ^ 2 * (2 * (d0 ^ 2 + d1 ^ 2)) := mul_le_mul_of_nonneg_left hprod_sq (sq_nonneg β)
      _ = 2 * β ^ 2 * (d0 ^ 2 + d1 ^ 2) := by ring
  have hv1 : ((β * x 0 * x 1 - γ * x 1) - (β * y 0 * y 1 - γ * y 1)) ^ 2 ≤
      4 * β ^ 2 * (d0 ^ 2 + d1 ^ 2) + 2 * γ ^ 2 * d1 ^ 2 := by
    have h1eq : (β * x 0 * x 1 - γ * x 1) - (β * y 0 * y 1 - γ * y 1) =
        β * (x 0 * x 1 - y 0 * y 1) - γ * d1 := by dsimp [d1]; ring
    rw [h1eq]
    have h2ab : (β * (x 0 * x 1 - y 0 * y 1) - γ * d1) ^ 2 ≤
        2 * (β * (x 0 * x 1 - y 0 * y 1)) ^ 2 + 2 * (γ * d1) ^ 2 := by
      nlinarith [sq_nonneg (β * (x 0 * x 1 - y 0 * y 1) + γ * d1)]
    have hmul : 2 * (β * (x 0 * x 1 - y 0 * y 1)) ^ 2 ≤ 4 * β ^ 2 * (d0 ^ 2 + d1 ^ 2) := by
      rw [mul_pow]
      nlinarith [hprod_sq, sq_nonneg β]
    have hgam : 2 * (γ * d1) ^ 2 = 2 * γ ^ 2 * d1 ^ 2 := by ring
    linarith
  have hv2 : (γ * x 1 - γ * y 1) ^ 2 = γ ^ 2 * d1 ^ 2 := by dsimp [d1]; ring
  have hsum : (-β * x 0 * x 1 - -β * y 0 * y 1) ^ 2 +
      ((β * x 0 * x 1 - γ * x 1) - (β * y 0 * y 1 - γ * y 1)) ^ 2 +
      (γ * x 1 - γ * y 1) ^ 2 ≤
      (6 * β ^ 2 + 3 * γ ^ 2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by
    have hd1 : d1 ^ 2 ≤ d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by linarith [sq_nonneg d0, sq_nonneg d2]
    nlinarith [hv0, hv1, hv2, hsq_norm, sq_nonneg β, sq_nonneg γ]
  have hcoeff : 6 * β ^ 2 + 3 * γ ^ 2 ≤ (3 * (β + γ)) ^ 2 := by
    nlinarith [mul_nonneg hβ hγ, sq_nonneg β, sq_nonneg γ]
  exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- Finite-horizon well-posedness of the Kermack–McKendrick SIR ODE on `[0, T]` inside
`ODE.massSimplex (Fin 3) 1`. -/
theorem existsUnique_sir_sol_on_Icc {β γ T : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ massSimplex (Fin 3) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ massSimplex (Fin 3) 1) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (sirVectorField β γ (x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (sirVectorField β γ (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Ioo 0 T, y t ∈ boxCube (Fin 3) 0 1) →
        (∀ t ∈ Ioo 0 T, HasDerivAt y (sirVectorField β γ (y t)) t) → EqOn y x (Icc 0 T) :=
  existsUnique_simplex_sol_on_Icc hT zero_le_one hx₀
    (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ lipschitzOnWith_sirVectorField_boxCube hβ hγ)
    (fun _ _ _ _ ↦ sirVectorField_sum_eq_zero β γ _)
    (fun _ _ _ hz i hzi ↦ sirVectorField_inward hβ hγ (fun j ↦ (hz j).1) i hzi)

private structure SirSolOn (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) where
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  cont : ContinuousOn toFun (Icc 0 T)
  init : toFun 0 = x₀
  simplex : ∀ t ∈ Icc 0 T, toFun t ∈ massSimplex (Fin 3) 1
  dIcc : ∀ t ∈ Icc 0 T, HasDerivWithinAt toFun (sirVectorField β γ (toFun t)) (Icc 0 T) t
  dIoo : ∀ t ∈ Ioo 0 T, HasDerivAt toFun (sirVectorField β γ (toFun t)) t
  uniq : ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
    (∀ t ∈ Ioo 0 T, y t ∈ boxCube (Fin 3) 0 1) →
    (∀ t ∈ Ioo 0 T, HasDerivAt y (sirVectorField β γ (y t)) t) → EqOn y toFun (Icc 0 T)

private noncomputable def chooseSirSolOn {β γ T : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ massSimplex (Fin 3) 1) :
    SirSolOn β γ T x₀ :=
  let h := existsUnique_sir_sol_on_Icc hβ hγ hT hx₀
  { toFun := h.choose
    cont := h.choose_spec.1
    init := h.choose_spec.2.1
    simplex := h.choose_spec.2.2.1
    dIcc := h.choose_spec.2.2.2.1
    dIoo := h.choose_spec.2.2.2.2.1
    uniq := h.choose_spec.2.2.2.2.2 }

/-- Global forward existence and uniqueness on `[0, ∞)` inside `ODE.massSimplex (Fin 3) 1` for the
Kermack–McKendrick SIR ODE. -/
theorem existsUnique_sir_global_sol {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ massSimplex (Fin 3) 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
      (∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1) ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (sirVectorField β γ (x t)) (Ici 0) t) ∧
      (∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn y (Ici 0) → y 0 = x₀ →
        (∀ t ∈ Ioi 0, y t ∈ boxCube (Fin 3) 0 1) →
        (∀ t ∈ Ioi 0, HasDerivAt y (sirVectorField β γ (y t)) t) → EqOn y x (Ici 0) := by
  let sol : ∀ n : ℕ, SirSolOn β γ ((n : ℝ) + 1) x₀ :=
    fun n ↦ chooseSirSolOn hβ hγ (by positivity) hx₀
  have hagree : ∀ m n : ℕ, m ≤ n →
      EqOn (sol n).toFun (sol m).toFun (Icc 0 ((m : ℝ) + 1)) := by
    intro m n hmn
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub : Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) := Icc_subset_Icc_right hle
    have hsubo : Ioo (0 : ℝ) ((m : ℝ) + 1) ⊆ Ioo 0 ((n : ℝ) + 1) := Ioo_subset_Ioo_right hle
    exact (sol m).uniq (sol n).toFun ((sol n).cont.mono hsub) (sol n).init
      (fun t ht ↦ massSimplex_subset_boxCube (Fin 3) 1
        ((sol n).simplex t (hsub (Ioo_subset_Icc_self ht))))
      (fun t ht ↦ (sol n).dIoo t (hsubo ht))
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (sol (Nat.floor (max t 0))).toFun t
  have hx_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 ((n : ℝ) + 1) → x t = (sol n).toFun t := by
    intro n t ht
    set m : ℕ := Nat.floor (max t 0)
    have htm : t ≤ (m : ℝ) + 1 := by
      have hmax : max t 0 = t := max_eq_left ht.1
      have hlt : max t 0 < (m : ℝ) + 1 := Nat.lt_floor_add_one (max t 0)
      rw [hmax] at hlt
      exact hlt.le
    rcases le_total m n with hmn | hnm
    · exact (hagree m n hmn ⟨ht.1, htm⟩).symm
    · exact hagree n m hnm ht
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (((0 : ℕ) : ℝ) + 1) := ⟨le_rfl, by norm_num⟩
  have hx0' : x 0 = x₀ := by
    rw [hx_eq 0 h0_mem]
    exact (sol 0).init
  have hx_simplex : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1 := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htIcc : t ∈ Icc 0 ((n : ℝ) + 1) := ⟨ht, by linarith⟩
    rw [hx_eq n htIcc]
    exact (sol n).simplex t htIcc
  have hx_cont : ContinuousOn x (Ici 0) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hcontN : ContinuousWithinAt (sol n).toFun (Ici 0) t := by
      by_cases ht0 : t = 0
      · subst ht0
        have h0n := (sol n).cont 0 ⟨le_rfl, by positivity⟩
        have hmem : Icc (0 : ℝ) ((n : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < (n : ℝ) + 1)),
            self_mem_nhdsWithin] with s hs_lt hs_ge
          exact ⟨hs_ge, hs_lt.le⟩
        exact h0n.mono_of_mem_nhdsWithin hmem
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        exact ((sol n).cont.continuousAt (Icc_mem_nhds htpos (by linarith))).continuousWithinAt
    have hev : (sol n).toFun =ᶠ[𝓝[Ici 0] t] x := by
      have hlt : Iio ((n : ℝ) + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
      filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with s hs_lt hs_ge
      exact (hx_eq n ⟨hs_ge, hs_lt.le⟩).symm
    exact hcontN.congr_of_eventuallyEq hev.symm (hx_eq n ⟨ht, by linarith⟩)
  have hx_dIoo : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htIoo : t ∈ Ioo 0 ((n : ℝ) + 1) := ⟨ht, by linarith⟩
    have hd := (sol n).dIoo t htIoo
    have hev : (sol n).toFun =ᶠ[𝓝 t] x := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      exact (hx_eq n (Ioo_subset_Icc_self hs)).symm
    rw [hx_eq n (Ioo_subset_Icc_self htIoo)]
    exact hd.congr_of_eventuallyEq hev.symm
  have hx_dIci : ∀ t ∈ Ici 0, HasDerivWithinAt x (sirVectorField β γ (x t)) (Ici 0) t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hd0 : HasDerivWithinAt (sol 0).toFun (sirVectorField β γ ((sol 0).toFun 0))
          (Icc (0 : ℝ) (((0 : ℕ) : ℝ) + 1)) 0 := (sol 0).dIcc 0 h0_mem
      have h1pos : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num
      have hev : (sol 0).toFun =ᶠ[𝓝[Ici 0] 0] x := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1pos), self_mem_nhdsWithin] with
          s hs_lt hs_ge
        exact (hx_eq 0 ⟨hs_ge, hs_lt.le⟩).symm
      have hmem : Icc (0 : ℝ) (((0 : ℕ) : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1pos), self_mem_nhdsWithin] with
          s hs_lt hs_ge
        exact ⟨hs_ge, hs_lt.le⟩
      have hd0' := hd0.mono_of_mem_nhdsWithin hmem
      have heq0 : x 0 = (sol 0).toFun 0 := hx_eq 0 h0_mem
      rw [heq0]
      exact hd0'.congr_of_eventuallyEq hev.symm heq0
    · exact (hx_dIoo t (lt_of_le_of_ne ht (Ne.symm ht0))).hasDerivWithinAt
  refine ⟨x, hx_cont, hx0', hx_simplex, hx_dIci, hx_dIoo,
    fun y hy_cont hy_0 hy_box hy_deriv t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have htIcc : t ∈ Icc 0 ((n : ℝ) + 1) := ⟨ht, by linarith⟩
  have heq := (sol n).uniq y (hy_cont.mono Icc_subset_Ici_self) hy_0
    (fun s hs ↦ hy_box s hs.1) (fun s hs ↦ hy_deriv s hs.1) htIcc
  exact heq.trans (hx_eq n htIcc).symm

end SirWellPosed

/-! ### 2. Qualitative Behavior, First Integral, and Finite-Seed Final Size -/

section SirQualitative

private lemma sir_coord_hasDerivAt {β γ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t)
    (i : Fin 3) {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt (fun s ↦ x s i) (sirVectorField β γ (x t) i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i (sirVectorField β γ (x t))) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hx_deriv t ht)

private lemma sir_coord_continuousOn {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0)) (i : Fin 3) :
    ContinuousOn (fun s ↦ x s i) (Ici 0) :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont

/-- If the initial susceptible proportion `x 0 0` is strictly positive, then `x t 0 > 0` for all
`t ≥ 0`. -/
theorem sir_S_pos {β γ : ℝ} (hβ : 0 ≤ β) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t)
    (hS0 : 0 < x 0 0) : ∀ t ∈ Ici 0, 0 < x t 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hS0
  · let g : ℝ → ℝ := fun s ↦ x s 0 * Real.exp (β * s)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((sir_coord_continuousOn hx_cont 0).mono Icc_subset_Ici_self).mul
        ((continuous_const.mul continuous_id).rexp).continuousOn
    have hg_deriv : ∀ s ∈ interior (Icc 0 t),
        HasDerivWithinAt g (β * x s 0 * (1 - x s 1) * Real.exp (β * s)) (interior (Icc 0 t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hd_S : HasDerivAt (fun u ↦ x u 0) (-β * x s 0 * x s 1) s := by
        simpa using sir_coord_hasDerivAt hx_deriv 0 hs.1
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (β * u)) (Real.exp (β * s) * β) s := by
        simpa using ((hasDerivAt_id' s).const_mul β).exp
      have hd_g := hd_S.mul hd_exp
      convert hd_g.hasDerivWithinAt using 1
      ring
    have hg_mono : MonotoneOn g (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont hg_deriv fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs0 : s ∈ Ici 0 := hs.1.le
      have hS_nn : 0 ≤ x s 0 := (hx_sim s hs0).1 0
      have hI_le : x s 1 ≤ 1 := coord_le_of_mem_massSimplex (hx_sim s hs0) 1
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ hS_nn) (sub_nonneg.mpr hI_le)) (exp_pos _).le
    have hle : x 0 0 ≤ x t 0 * Real.exp (β * t) := by
      simpa [g] using hg_mono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    exact pos_of_mul_pos_left (lt_of_lt_of_le hS0 hle) (exp_pos _).le

/-- If the initial infective proportion `x 0 1` is strictly positive, then `x t 1 > 0` for all
`t ≥ 0`. -/
theorem sir_I_pos {β γ : ℝ} (hβ : 0 ≤ β) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t)
    (hI0 : 0 < x 0 1) : ∀ t ∈ Ici 0, 0 < x t 1 := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hI0
  · let g : ℝ → ℝ := fun s ↦ x s 1 * Real.exp (γ * s)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((sir_coord_continuousOn hx_cont 1).mono Icc_subset_Ici_self).mul
        ((continuous_const.mul continuous_id).rexp).continuousOn
    have hg_deriv : ∀ s ∈ interior (Icc 0 t),
        HasDerivWithinAt g (β * x s 0 * x s 1 * Real.exp (γ * s)) (interior (Icc 0 t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hd_I : HasDerivAt (fun u ↦ x u 1) (β * x s 0 * x s 1 - γ * x s 1) s := by
        simpa using sir_coord_hasDerivAt hx_deriv 1 hs.1
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * s) * γ) s := by
        simpa using ((hasDerivAt_id' s).const_mul γ).exp
      have hd_g := hd_I.mul hd_exp
      convert hd_g.hasDerivWithinAt using 1
      ring
    have hg_mono : MonotoneOn g (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont hg_deriv fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs0 : s ∈ Ici 0 := hs.1.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ ((hx_sim s hs0).1 0)) ((hx_sim s hs0).1 1))
        (exp_pos _).le
    have hle : x 0 1 ≤ x t 1 * Real.exp (γ * t) := by
      simpa [g] using hg_mono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    exact pos_of_mul_pos_left (lt_of_lt_of_le hI0 hle) (exp_pos _).le

/-- Along an SIR trajectory in `ODE.massSimplex (Fin 3) 1`, the susceptible fraction `x t 0` is
antitone on `[0, ∞)`. -/
theorem sir_S_antitone {β γ : ℝ} (hβ : 0 ≤ β) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t) :
    AntitoneOn (fun t ↦ x t 0) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -β * x t 0 * x t 1) (convex_Ici 0)
    (sir_coord_continuousOn hx_cont 0) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [interior_Ici] at ht
    exact (sir_coord_hasDerivAt hx_deriv 0 ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hS : 0 ≤ x t 0 := (hx_sim t ht.le).1 0
    have hI : 0 ≤ x t 1 := (hx_sim t ht.le).1 1
    have hprod : 0 ≤ β * x t 0 * x t 1 := mul_nonneg (mul_nonneg hβ hS) hI
    linarith

/-- Along an SIR trajectory in `ODE.massSimplex (Fin 3) 1`, the recovered fraction `x t 2` is
monotone on `[0, ∞)`. -/
theorem sir_R_monotone {β γ : ℝ} (hγ : 0 ≤ γ) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t) :
    MonotoneOn (fun t ↦ x t 2) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ γ * x t 1) (convex_Ici 0)
    (sir_coord_continuousOn hx_cont 2) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · rw [interior_Ici] at ht
    exact (sir_coord_hasDerivAt hx_deriv 2 ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact mul_nonneg hγ ((hx_sim t ht.le).1 1)

/-- Every SIR trajectory in `ODE.massSimplex (Fin 3) 1` with `0 ≤ β` and `0 < γ` admits limits
`S_inf ∈ [0, x 0 0]` for susceptibles and `R_inf ∈ [x 0 2, 1]` for recovered individuals, while
infectives vanish asymptotically: `x t 1 → 0` as `t → ∞`. -/
theorem sir_tendsto_limits {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t) :
    ∃ S_inf R_inf : ℝ,
      S_inf ∈ Icc 0 (x 0 0) ∧ R_inf ∈ Icc (x 0 2) 1 ∧
      Tendsto (fun t ↦ x t 0) atTop (𝓝 S_inf) ∧
      Tendsto (fun t ↦ x t 2) atTop (𝓝 R_inf) ∧
      Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
  have hS_anti := sir_S_antitone hβ hx_cont hx_sim hx_deriv
  have hR_mono := sir_R_monotone hγ.le hx_cont hx_sim hx_deriv
  let imgS : Set ℝ := (fun t ↦ x t 0) '' Ici 0
  let imgR : Set ℝ := (fun t ↦ x t 2) '' Ici 0
  have hS_ne : imgS.Nonempty := ⟨x 0 0, 0, le_rfl, rfl⟩
  have hR_ne : imgR.Nonempty := ⟨x 0 2, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow imgS := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hx_sim t ht).1 0⟩
  have hR_bdd : BddAbove imgR :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact coord_le_of_mem_massSimplex (hx_sim t ht) 2⟩
  set S_inf : ℝ := sInf imgS
  set R_inf : ℝ := sSup imgR
  have hS_mem : S_inf ∈ Icc 0 (x 0 0) :=
    ⟨le_csInf hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact (hx_sim t ht).1 0),
      csInf_le hS_bdd ⟨0, le_rfl, rfl⟩⟩
  have hR_mem : R_inf ∈ Icc (x 0 2) 1 :=
    ⟨le_csSup hR_bdd ⟨0, le_rfl, rfl⟩,
      csSup_le hR_ne (by rintro _ ⟨t, ht, rfl⟩; exact coord_le_of_mem_massSimplex (hx_sim t ht) 2)⟩
  have hS_tend : Tendsto (fun t ↦ x t 0) atTop (𝓝 S_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hT_lt⟩ :=
      (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right S_inf hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlow : S_inf ≤ x t 0 := csInf_le hS_bdd ⟨t, hT0.trans ht, rfl⟩
    have hhigh : x t 0 ≤ x T 0 := hS_anti hT0 (hT0.trans ht) ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hR_tend : Tendsto (fun t ↦ x t 2) atTop (𝓝 R_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hT_gt⟩ := (lt_csSup_iff hR_bdd hR_ne).mp (sub_lt_self R_inf hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hhigh : x t 2 ≤ R_inf := le_csSup hR_bdd ⟨t, hT0.trans ht, rfl⟩
    have hlow : x T 2 ≤ x t 2 := hR_mono hT0 (hT0.trans ht) ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hI_eq : ∀ t ∈ Ici 0, x t 1 = 1 - x t 0 - x t 2 := fun t ht ↦ by
    have hsum := (hx_sim t ht).2
    rw [Fin.sum_univ_three] at hsum
    linarith
  have hI_tend : Tendsto (fun t ↦ x t 1) atTop (𝓝 (1 - S_inf - R_inf)) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hS_tend |>.sub hR_tend
    refine hlim.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (hI_eq t ht).symm
  have hI_nn : 0 ≤ 1 - S_inf - R_inf :=
    ge_of_tendsto hI_tend
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact (hx_sim t ht).1 1)
  have hI_zero : 1 - S_inf - R_inf = 0 := by
    by_contra hne
    have hI_pos : 0 < 1 - S_inf - R_inf := lt_of_le_of_ne hI_nn (Ne.symm hne)
    set I_inf : ℝ := 1 - S_inf - R_inf
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hI_tend (I_inf / 2) (by positivity)
    set T : ℝ := max T₀ 0
    have hT_ge : 0 ≤ T := le_max_right _ _
    set b : ℝ := T + 4 / (γ * I_inf)
    have hTb : T < b := by
      have : 0 < 4 / (γ * I_inf) := by positivity
      linarith
    have hR_diff : ∀ s ∈ Ioo T b, HasDerivAt (fun u ↦ x u 2) (γ * x s 1) s := fun s hs ↦ by
      simpa using sir_coord_hasDerivAt hx_deriv 2 (lt_of_le_of_lt hT_ge hs.1)
    have hdrift : ∀ s ∈ Ioo T b, γ * (I_inf / 2) ≤ γ * x s 1 := fun s hs ↦ by
      have hsT₀ : T₀ ≤ s := (le_max_left T₀ 0).trans hs.1.le
      have hdist := hT₀ s hsT₀
      rw [Real.dist_eq, abs_lt] at hdist
      exact mul_le_mul_of_nonneg_left (by linarith) hγ.le
    let w : ℝ → ℝ := fun s ↦ x s 2 - (γ * (I_inf / 2)) * s
    have hw_cont : ContinuousOn w (Icc T b) :=
      ((sir_coord_continuousOn hx_cont 2).mono (Icc_subset_Ici_iff hTb.le |>.mpr hT_ge)).sub
        (continuous_const.mul continuous_id).continuousOn
    have hw_deriv : ∀ s ∈ interior (Icc T b),
        HasDerivWithinAt w (γ * x s 1 - γ * (I_inf / 2)) (interior (Icc T b)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hd_w : HasDerivAt w (γ * x s 1 - γ * (I_inf / 2)) s := by
        convert (hR_diff s hs).sub ((hasDerivAt_id' s).const_mul (γ * (I_inf / 2))) using 1
        ring
      exact hd_w.hasDerivWithinAt
    have hw_mono : MonotoneOn w (Icc T b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T b) hw_cont hw_deriv fun s hs ↦ ?_
      rw [interior_Icc] at hs
      linarith [hdrift s hs]
    have hwb := hw_mono ⟨le_rfl, hTb.le⟩ ⟨hTb.le, le_rfl⟩ hTb.le
    have hgap : (γ * (I_inf / 2)) * (b - T) ≤ x b 2 - x T 2 := by
      dsimp [w] at hwb
      linarith
    have hgap_val : (γ * (I_inf / 2)) * (b - T) = 2 := by
      dsimp [b]
      field_simp [hγ.ne', hI_pos.ne']
      ring
    have hb_le : x b 2 ≤ 1 := coord_le_of_mem_massSimplex (hx_sim b (hT_ge.trans hTb.le)) 2
    have hT_nn : 0 ≤ x T 2 := (hx_sim T hT_ge).1 2
    linarith
  rw [hI_zero] at hI_tend
  exact ⟨S_inf, R_inf, hS_mem, hR_mem, hS_tend, hR_tend, hI_tend⟩

/-- **Kermack–McKendrick conservation law**: for `0 < β`, `0 < γ`, and `0 < x 0 0`, the quantity
`S(t) + I(t) - (γ / β) * log (S(t))` is constant for all `t ≥ 0`. -/
theorem sir_first_integral {β γ : ℝ} (hβ : 0 < β) (_hγ : 0 < γ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t)
    (hS0 : 0 < x 0 0) :
    ∀ t ∈ Ici 0,
      x t 0 + x t 1 - (γ / β) * Real.log (x t 0) =
        x 0 0 + x 0 1 - (γ / β) * Real.log (x 0 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · have hS_pos : ∀ s ∈ Ici 0, 0 < x s 0 := sir_S_pos hβ.le hx_cont hx_sim hx_deriv hS0
    let H : ℝ → ℝ := fun s ↦ x s 0 + x s 1 - (γ / β) * Real.log (x s 0)
    have hH_cont : ContinuousOn H (Icc 0 t) := by
      refine (((sir_coord_continuousOn hx_cont 0).mono Icc_subset_Ici_self).add
        ((sir_coord_continuousOn hx_cont 1).mono Icc_subset_Ici_self)).sub ?_
      refine continuousOn_const.mul ?_
      exact ContinuousOn.log ((sir_coord_continuousOn hx_cont 0).mono Icc_subset_Ici_self)
        fun s hs ↦ (hS_pos s hs.1).ne'
    have hH_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt H 0 (interior (Icc 0 t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hS_ne : x s 0 ≠ 0 := (hS_pos s hs.1.le).ne'
      have hd0 : HasDerivAt (fun u ↦ x u 0) (-β * x s 0 * x s 1) s := by
        simpa using sir_coord_hasDerivAt hx_deriv 0 hs.1
      have hd1 : HasDerivAt (fun u ↦ x u 1) (β * x s 0 * x s 1 - γ * x s 1) s := by
        simpa using sir_coord_hasDerivAt hx_deriv 1 hs.1
      have hd_log : HasDerivAt (fun u ↦ Real.log (x u 0)) ((-β * x s 0 * x s 1) / x s 0) s :=
        hd0.log hS_ne
      have hdH := (hd0.add hd1).sub (hd_log.const_mul (γ / β))
      have hzero : (-β * x s 0 * x s 1) + (β * x s 0 * x s 1 - γ * x s 1) -
          (γ / β) * ((-β * x s 0 * x s 1) / x s 0) = 0 := by
        field_simp [hS_ne, hβ.ne']
        ring
      rw [hzero] at hdH
      exact hdH.hasDerivWithinAt
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hH_cont hH_deriv
      (fun _ _ ↦ le_rfl)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hH_cont hH_deriv
      (fun _ _ ↦ le_rfl)
    exact le_antisymm (hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
      (hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)

/-- For `0 < β`, `0 < γ`, `0 < x 0 0`, and `0 < x 0 1`, the limiting susceptible proportion
`S_inf` satisfies `0 < S_inf` and `(β / γ) * S_inf ≤ 1`. -/
theorem sir_S_limit_pos_and_le {β γ S_inf : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t)
    (hS0 : 0 < x 0 0) (hI0 : 0 < x 0 1)
    (hS_tend : Tendsto (fun t ↦ x t 0) atTop (𝓝 S_inf))
    (hI_tend : Tendsto (fun t ↦ x t 1) atTop (𝓝 0)) :
    0 < S_inf ∧ (β / γ) * S_inf ≤ 1 := by
  have hS_pos_all := sir_S_pos hβ.le hx_cont hx_sim hx_deriv hS0
  have hlow : ∀ t ∈ Ici 0,
      x 0 0 * Real.exp (-(β / γ) * (x 0 0 + x 0 1)) ≤ x t 0 := by
    intro t ht
    have hfi := sir_first_integral hβ hγ hx_cont hx_sim hx_deriv hS0 t ht
    have hSI_nn : 0 ≤ x t 0 + x t 1 := add_nonneg ((hx_sim t ht).1 0) ((hx_sim t ht).1 1)
    have hlog_ge : Real.log (x 0 0) - (β / γ) * (x 0 0 + x 0 1) ≤ Real.log (x t 0) := by
      have hmul : (β / γ) * ((γ / β) * Real.log (x t 0)) = Real.log (x t 0) := by
        field_simp [hβ.ne', hγ.ne']
      have hmul0 : (β / γ) * ((γ / β) * Real.log (x 0 0)) = Real.log (x 0 0) := by
        field_simp [hβ.ne', hγ.ne']
      have hdiff : (γ / β) * Real.log (x t 0) - (γ / β) * Real.log (x 0 0) =
          x t 0 + x t 1 - (x 0 0 + x 0 1) := by linarith
      have hge1 : -(x 0 0 + x 0 1) ≤
          (γ / β) * Real.log (x t 0) - (γ / β) * Real.log (x 0 0) := by linarith
      have hge2 := mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ β / γ)
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (hS_pos_all t ht), Real.exp_sub, Real.exp_log hS0,
      div_eq_mul_inv, ← Real.exp_neg] at hexp
    convert hexp using 3
    ring
  have hS_inf_pos : 0 < S_inf := by
    have hpos_const : 0 < x 0 0 * Real.exp (-(β / γ) * (x 0 0 + x 0 1)) :=
      mul_pos hS0 (exp_pos _)
    have hlim_le : x 0 0 * Real.exp (-(β / γ) * (x 0 0 + x 0 1)) ≤ S_inf :=
      ge_of_tendsto hS_tend (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact hlow t ht)
    exact lt_of_lt_of_le hpos_const hlim_le
  have hR0_le : (β / γ) * S_inf ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hS_anti := sir_S_antitone hβ.le hx_cont hx_sim hx_deriv
    have hS_ge : ∀ t ∈ Ici 0, S_inf ≤ x t 0 := by
      intro t ht
      refine le_of_tendsto hS_tend ?_
      filter_upwards [Ici_mem_atTop t] with s hs
      exact hS_anti ht (ht.trans hs) hs
    have hI_deriv : ∀ t ∈ interior (Ici 0),
        HasDerivWithinAt (fun u ↦ x u 1) (β * x t 0 * x t 1 - γ * x t 1) (interior (Ici 0)) t := by
      intro t ht
      rw [interior_Ici] at ht
      exact (sir_coord_hasDerivAt hx_deriv 1 ht).hasDerivWithinAt
    have hI_mono : MonotoneOn (fun t ↦ x t 1) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (sir_coord_continuousOn hx_cont 1) hI_deriv fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have h1 : γ < β * S_inf := by
        have hgt' : 1 < (β * S_inf) / γ := by
          linarith [show β / γ * S_inf = (β * S_inf) / γ by ring]
        have := (lt_div_iff₀ hγ).mp hgt'
        linarith
      have h2 : γ ≤ β * x t 0 := by linarith [mul_le_mul_of_nonneg_left (hS_ge t ht.le) hβ.le]
      have hI_nn : 0 ≤ x t 1 := (hx_sim t ht.le).1 1
      nlinarith
    have hI_le0 : x 0 1 ≤ 0 :=
      ge_of_tendsto hI_tend
        (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact hI_mono le_rfl ht ht)
    linarith
  exact ⟨hS_inf_pos, hR0_le⟩

/-- **Exact finite-seed SIR final size relation**: under `0 < β`, `0 < γ`, `0 < x 0 0`, and
`0 < x 0 1`, letting `R₀ := β / γ`, the asymptotic susceptible limit `S_inf` satisfies both
`S_inf = x 0 0 * exp (-R₀ * (x 0 0 + x 0 1 - S_inf))` and the closed-form Lambert $W_0$ formula
`S_inf = -(1 / R₀) * Real.lambertW (-R₀ * x 0 0 * exp (-R₀ * (x 0 0 + x 0 1)))`. -/
theorem sir_final_size_ode_eq {β γ S_inf : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_sim : ∀ t ∈ Ici 0, x t ∈ massSimplex (Fin 3) 1)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (sirVectorField β γ (x t)) t)
    (hS0 : 0 < x 0 0) (hI0 : 0 < x 0 1)
    (hS_tend : Tendsto (fun t ↦ x t 0) atTop (𝓝 S_inf))
    (hI_tend : Tendsto (fun t ↦ x t 1) atTop (𝓝 0)) :
    let R₀ : ℝ := β / γ
    S_inf = x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1 - S_inf)) ∧
      S_inf = -(1 / R₀) * Real.lambertW (-R₀ * x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1))) := by
  intro R₀
  have hR₀ : 0 < R₀ := div_pos hβ hγ
  obtain ⟨hS_pos, hR0_le⟩ :=
    sir_S_limit_pos_and_le hβ hγ hx_cont hx_sim hx_deriv hS0 hI0 hS_tend hI_tend
  have hlog_lim : Tendsto (fun t ↦ x t 0 + x t 1 - (γ / β) * Real.log (x t 0))
      atTop (𝓝 (S_inf + 0 - (γ / β) * Real.log S_inf)) :=
    ((hS_tend.add hI_tend).sub
      (tendsto_const_nhds.mul ((continuousAt_log hS_pos.ne').tendsto.comp hS_tend)))
  have hconst_lim : Tendsto (fun t ↦ x t 0 + x t 1 - (γ / β) * Real.log (x t 0))
      atTop (𝓝 (x 0 0 + x 0 1 - (γ / β) * Real.log (x 0 0))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (sir_first_integral hβ hγ hx_cont hx_sim hx_deriv hS0 t ht).symm
  have hlim_eq : S_inf - (1 / R₀) * Real.log S_inf =
      x 0 0 + x 0 1 - (1 / R₀) * Real.log (x 0 0) := by
    have h1 := tendsto_nhds_unique hlog_lim hconst_lim
    have hinv : γ / β = 1 / R₀ := by dsimp [R₀]; field_simp [hβ.ne', hγ.ne']
    rw [hinv] at h1
    linarith
  have hlog_div : Real.log S_inf - Real.log (x 0 0) = -R₀ * (x 0 0 + x 0 1 - S_inf) := by
    have hmul := congrArg (R₀ * ·) hlim_eq
    have hmul_eq : R₀ * (S_inf - 1 / R₀ * Real.log S_inf) = R₀ * S_inf - Real.log S_inf := by
      field_simp [hR₀.ne']
    have hmul_eq0 : R₀ * (x 0 0 + x 0 1 - 1 / R₀ * Real.log (x 0 0)) =
        R₀ * (x 0 0 + x 0 1) - Real.log (x 0 0) := by
      field_simp [hR₀.ne']
    linarith
  have hS_exp : S_inf = x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1 - S_inf)) := by
    have hexp := congrArg Real.exp hlog_div
    rw [Real.exp_sub, Real.exp_log hS_pos, Real.exp_log hS0] at hexp
    exact ((div_eq_iff hS0.ne').mp hexp).trans (mul_comm _ _)
  have hw_eq : (-R₀ * S_inf) * Real.exp (-R₀ * S_inf) =
      -R₀ * x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1)) := by
    have hfactor : (-R₀ * S_inf) * Real.exp (-R₀ * S_inf) =
        (-R₀ * (x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1 - S_inf)))) * Real.exp (-R₀ * S_inf) :=
      congrArg (fun u ↦ (-R₀ * u) * Real.exp (-R₀ * S_inf)) hS_exp
    calc (-R₀ * S_inf) * Real.exp (-R₀ * S_inf)
      _ = (-R₀ * (x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1 - S_inf)))) *
            Real.exp (-R₀ * S_inf) := hfactor
      _ = -R₀ * x 0 0 * (Real.exp (-R₀ * (x 0 0 + x 0 1 - S_inf)) * Real.exp (-R₀ * S_inf)) := by
          ring
      _ = -R₀ * x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1 - S_inf) + -R₀ * S_inf) := by
          rw [Real.exp_add]
      _ = -R₀ * x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1)) := by ring_nf
  have hw_ge : -1 ≤ -R₀ * S_inf := by linarith
  have hw_lam : Real.lambertW (-R₀ * x 0 0 * Real.exp (-R₀ * (x 0 0 + x 0 1))) = -R₀ * S_inf := by
    rw [← hw_eq, Real.lambertW_mul_exp_self hw_ge]
  refine ⟨hS_exp, ?_⟩
  rw [hw_lam]
  field_simp [hR₀.ne']

end SirQualitative

/-! ### 3. Zero-Seed Ma–Earn Final Size via Lambert $W_0$ -/

section SirFinalSize

private lemma neg_exp_neg_one_le_neg_mul_exp_neg (z : ℝ) :
    -Real.exp (-1) ≤ -z * Real.exp (-z) := by
  have hz1 : z ≤ Real.exp (z - 1) := by
    simpa [add_sub_cancel] using Real.add_one_le_exp (z - 1)
  have hz_le : z * Real.exp (-z) ≤ Real.exp (-1) := by
    calc z * Real.exp (-z)
      _ ≤ Real.exp (z - 1) * Real.exp (-z) := mul_le_mul_of_nonneg_right hz1 (exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  linarith

/-- The zero-seed ($I(0) \to 0^+$) SIR epidemic final size $\phi(x)$ as a function of basic
reproduction number `R₀` and initially immune fraction `x`, expressed via the principal Lambert
$W_0$ branch:
`sirFinalSize R₀ x = 1 - x + (1 / R₀) * Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)))`.
-/
def sirFinalSize (R₀ x : ℝ) : ℝ :=
  1 - x + (1 / R₀) * Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)))

/-- Defining equality for `ODE.sirFinalSize`. -/
theorem sirFinalSize_def (R₀ x : ℝ) :
    sirFinalSize R₀ x =
      1 - x + (1 / R₀) * Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))) := rfl

/-- When the entire population is initially immune (`x = 1`), the final epidemic size vanishes. -/
@[simp, grind =]
theorem sirFinalSize_one (R₀ : ℝ) : sirFinalSize R₀ 1 = 0 := by
  simp [sirFinalSize_def]

/-- **Ma–Earn implicit final-size equation**: for `0 < R₀` and `x ∈ [0, 1]`, `φ = sirFinalSize R₀ x`
solves `φ = (1 - x) * (1 - Real.exp (-R₀ * φ))`. -/
theorem sirFinalSize_implicit_eq {R₀ x : ℝ} (hR₀ : 0 < R₀) (_hx : x ∈ Icc 0 1) :
    sirFinalSize R₀ x = (1 - x) * (1 - Real.exp (-R₀ * sirFinalSize R₀ x)) := by
  set z : ℝ := R₀ * (1 - x)
  set w : ℝ := Real.lambertW (-z * Real.exp (-z))
  have harg : -Real.exp (-1) ≤ -z * Real.exp (-z) := neg_exp_neg_one_le_neg_mul_exp_neg z
  have hmul : w * Real.exp w = -z * Real.exp (-z) := Real.lambertW_mul_exp harg
  have hphi : sirFinalSize R₀ x = (z + w) / R₀ := by
    rw [sirFinalSize_def]
    dsimp [z, w]
    field_simp [hR₀.ne']
  have hexp_eq : Real.exp (-R₀ * sirFinalSize R₀ x) = Real.exp (-z) * Real.exp (-w) := by
    rw [hphi, show -R₀ * ((z + w) / R₀) = -z + -w by field_simp [hR₀.ne']; ring, Real.exp_add]
  have hw_div : (1 - x) * (Real.exp (-z) * Real.exp (-w)) = -w / R₀ := by
    have hmul2 : w = -z * Real.exp (-z) * Real.exp (-w) := by
      calc w = (w * Real.exp w) * Real.exp (-w) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = -z * Real.exp (-z) * Real.exp (-w) := by rw [hmul]
    have hmul3 : (1 - x) * (Real.exp (-z) * Real.exp (-w)) * R₀ = -w := by
      dsimp [z] at hmul2
      nlinarith [hmul2]
    exact eq_div_of_mul_eq hR₀.ne' hmul3
  rw [mul_sub, mul_one, hexp_eq, hw_div, sirFinalSize_def]
  dsimp [z, w]
  field_simp [hR₀.ne']
  ring

/-- For `0 < R₀` and `x ∈ [0, 1]`, `sirFinalSize R₀ x = 0 ↔ R₀ * (1 - x) ≤ 1`. -/
theorem sirFinalSize_eq_zero_iff {R₀ x : ℝ} (hR₀ : 0 < R₀) (_hx : x ∈ Icc 0 1) :
    sirFinalSize R₀ x = 0 ↔ R₀ * (1 - x) ≤ 1 := by
  set z : ℝ := R₀ * (1 - x)
  have harg : -Real.exp (-1) ≤ -z * Real.exp (-z) := neg_exp_neg_one_le_neg_mul_exp_neg z
  have hphi_eq : sirFinalSize R₀ x = 0 ↔ Real.lambertW (-z * Real.exp (-z)) = -z := by
    rw [sirFinalSize_def]
    dsimp [z]
    constructor <;> intro h
    · have hmul := congrArg (R₀ * ·) h
      have hid : R₀ * (1 - x + 1 / R₀ *
          Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)))) =
          R₀ * (1 - x) + Real.lambertW (-(R₀ * (1 - x)) * Real.exp (-(R₀ * (1 - x)))) := by
        field_simp [hR₀.ne']
      rw [hid, mul_zero] at hmul
      linarith
    · have hrew : -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)) =
          -(R₀ * (1 - x)) * Real.exp (-(R₀ * (1 - x))) := by
        congr 2 <;> ring
      rw [hrew, h]
      field_simp [hR₀.ne']
      ring
  rw [hphi_eq]
  constructor
  · intro hW
    have hge : -1 ≤ Real.lambertW (-z * Real.exp (-z)) := Real.lambertW_ge_neg_one harg
    linarith
  · intro hz1
    exact Real.lambertW_mul_exp_self (by linarith)

/-- For `0 < R₀` and `x ∈ [0, 1]`, the final epidemic size is strictly positive if and only if the
effective reproduction number exceeds `1`: `0 < sirFinalSize R₀ x ↔ 1 < R₀ * (1 - x)`. -/
theorem sirFinalSize_pos_iff {R₀ x : ℝ} (hR₀ : 0 < R₀) (_hx : x ∈ Icc 0 1) :
    0 < sirFinalSize R₀ x ↔ 1 < R₀ * (1 - x) := by
  set z : ℝ := R₀ * (1 - x)
  have hphi_pos : 0 < sirFinalSize R₀ x ↔ -z < Real.lambertW (-z * Real.exp (-z)) := by
    rw [sirFinalSize_def]
    dsimp [z]
    have hid : R₀ * (1 - x + 1 / R₀ *
        Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)))) =
        R₀ * (1 - x) + Real.lambertW (-(R₀ * (1 - x)) * Real.exp (-(R₀ * (1 - x)))) := by
      field_simp [hR₀.ne']
    constructor <;> intro h
    · have h1 := mul_pos hR₀ h
      rw [hid] at h1
      linarith
    · have h1 : 0 < R₀ * (1 - x) +
          Real.lambertW (-(R₀ * (1 - x)) * Real.exp (-(R₀ * (1 - x)))) := by linarith
      rw [← hid] at h1
      exact pos_of_mul_pos_right h1 hR₀.le
  rw [hphi_pos]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have := Real.lambertW_mul_exp_self (w := -z) (by linarith)
    linarith
  · intro hz1
    have hlt_neg1 : -z < -1 := by linarith
    have harg_gt : -Real.exp (-1) < -z * Real.exp (-z) := by
      have hexp : z < Real.exp (z - 1) := by
        simpa [add_sub_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr hz1.ne')
      have hmul : z * Real.exp (-z) < Real.exp (-1) := by
        calc z * Real.exp (-z)
          _ < Real.exp (z - 1) * Real.exp (-z) := mul_lt_mul_of_pos_right hexp (exp_pos _)
          _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      linarith
    exact hlt_neg1.trans (Real.lambertW_neg_one_lt harg_gt)

/-- Nonnegativity of `ODE.sirFinalSize` for `0 < R₀` and `x ∈ [0, 1]`. -/
theorem sirFinalSize_nonneg {R₀ x : ℝ} (hR₀ : 0 < R₀) (hx : x ∈ Icc 0 1) :
    0 ≤ sirFinalSize R₀ x := by
  by_cases hle : R₀ * (1 - x) ≤ 1
  · rw [(sirFinalSize_eq_zero_iff hR₀ hx).mpr hle]
  · exact ((sirFinalSize_pos_iff hR₀ hx).mpr (not_le.mp hle)).le

/-- Strict upper bound `sirFinalSize R₀ x < 1 - x` for `0 < R₀` and `x ∈ [0, 1)`. -/
theorem sirFinalSize_lt_sub_one {R₀ x : ℝ} (hR₀ : 0 < R₀) (hx : x ∈ Ico 0 1) :
    sirFinalSize R₀ x < 1 - x := by
  have hx' : x ∈ Icc 0 1 := ⟨hx.1, hx.2.le⟩
  have himp := sirFinalSize_implicit_eq hR₀ hx'
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hexp : 0 < Real.exp (-R₀ * sirFinalSize R₀ x) := exp_pos _
  nlinarith

/-- Non-strict upper bound `sirFinalSize R₀ x ≤ 1 - x` for `0 < R₀` and `x ∈ [0, 1]`. -/
theorem sirFinalSize_le_sub_one {R₀ x : ℝ} (hR₀ : 0 < R₀) (hx : x ∈ Icc 0 1) :
    sirFinalSize R₀ x ≤ 1 - x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp
  · exact (sirFinalSize_lt_sub_one hR₀ ⟨hx.1, hx_lt⟩).le

/-- Uniqueness of the positive solution to the Ma–Earn final-size equation: if `0 < R₀`,
`x ∈ [0, 1]`, `0 < y`, and `y = (1 - x) * (1 - Real.exp (-R₀ * y))`, then `1 < R₀ * (1 - x)` and
`y = sirFinalSize R₀ x`. -/
theorem sirFinalSize_unique_pos {R₀ x y : ℝ} (hR₀ : 0 < R₀) (hx : x ∈ Icc 0 1) (hy : 0 < y)
    (heq : y = (1 - x) * (1 - Real.exp (-R₀ * y))) :
    1 < R₀ * (1 - x) ∧ y = sirFinalSize R₀ x := by
  have h1x : 0 < 1 - x := by
    by_contra hle
    push Not at hle
    have hx1 : x = 1 := le_antisymm hx.2 (by linarith)
    rw [hx1, sub_self, zero_mul] at heq
    linarith
  have hy_lt : y < 1 - x := by
    have hexp : 0 < Real.exp (-R₀ * y) := exp_pos _
    nlinarith
  let g : ℝ → ℝ := fun u ↦ (1 - x) * (1 - Real.exp (-R₀ * u)) - u
  have hg_cont : ContinuousOn g (Icc 0 y) :=
    (continuous_const.mul
      (continuous_const.sub (continuous_const.mul continuous_id).rexp)).sub
      continuous_id |>.continuousOn
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (R₀ * (1 - x) * Real.exp (-R₀ * u) - 1) u := by
    intro u
    have h1 : HasDerivAt (fun t ↦ -R₀ * t) (-R₀) u := by
      simpa using (hasDerivAt_id' u).const_mul (-R₀)
    have h2 : HasDerivAt (fun t ↦ (1 - x) * (1 - Real.exp (-R₀ * t)) - t)
        ((1 - x) * (0 - Real.exp (-R₀ * u) * -R₀) - 1) u :=
      (((hasDerivAt_const u 1).sub h1.exp).const_mul (1 - x)).sub (hasDerivAt_id' u)
    convert h2 using 1
    ring
  have hg0y : g 0 = g y := by
    dsimp [g]
    rw [mul_zero, Real.exp_zero]
    linarith
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_zero hy hg_cont hg0y fun u _ ↦ hg_deriv u
  have hderiv_c : R₀ * (1 - x) * Real.exp (-R₀ * c) = 1 := by linarith [hgc]
  have hc_pos : 0 < c := hc.1
  have hR0_1x : 1 < R₀ * (1 - x) := by
    have hexp_lt : Real.exp (-R₀ * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith [mul_pos hR₀ h1x]
  have hexp_cy : Real.exp (-R₀ * y) < Real.exp (-R₀ * c) :=
    Real.exp_lt_exp.mpr (by nlinarith [hc.2])
  have hderiv_y : R₀ * (1 - x) * Real.exp (-R₀ * y) < 1 := by
    calc R₀ * (1 - x) * Real.exp (-R₀ * y)
      _ < R₀ * (1 - x) * Real.exp (-R₀ * c) := mul_lt_mul_of_pos_left hexp_cy (mul_pos hR₀ h1x)
      _ = 1 := hderiv_c
  have h1xy : (1 - x) * Real.exp (-R₀ * y) = 1 - x - y := by linarith
  have hw_gt : -1 < -R₀ * (1 - x - y) := by
    have h1 : R₀ * (1 - x - y) < 1 := by rw [← h1xy]; linarith
    linarith
  have hw_eq : (-R₀ * (1 - x - y)) * Real.exp (-R₀ * (1 - x - y)) =
      -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)) := by
    calc (-R₀ * (1 - x - y)) * Real.exp (-R₀ * (1 - x - y))
      _ = (-R₀ * ((1 - x) * Real.exp (-R₀ * y))) * Real.exp (-R₀ * (1 - x - y)) := by
          rw [h1xy]
      _ = -R₀ * (1 - x) * (Real.exp (-R₀ * y) * Real.exp (-R₀ * (1 - x - y))) := by ring
      _ = -R₀ * (1 - x) * Real.exp (-R₀ * y + -R₀ * (1 - x - y)) := by rw [Real.exp_add]
      _ = -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)) := by ring_nf
  have hW : Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))) = -R₀ * (1 - x - y) := by
    rw [← hw_eq, Real.lambertW_mul_exp_self hw_gt.le]
  refine ⟨hR0_1x, ?_⟩
  rw [sirFinalSize_def, hW]
  field_simp [hR₀.ne']
  ring

/-- **Zero-seed limit of the SIR ODE final size**: for `0 < β`, `0 < γ` (`R₀ := β / γ`), and
`x ∈ [0, 1)`, if `S_inf ε` is the asymptotic susceptible limit of any SIR trajectory starting at
`(1 - x - ε, ε, x)` for `ε ∈ (0, 1 - x)`, then the epidemic attack size `(1 - x - ε) - S_inf ε`
converges to `ODE.sirFinalSize R₀ x` as `ε → 0⁺`. -/
theorem tendsto_sir_finalSize_zero_seed {β γ x : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hx : x ∈ Ico 0 1) {sol : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {S_inf : ℝ → ℝ}
    (hsol : ∀ ε ∈ Ioo 0 (1 - x),
      ContinuousOn (sol ε) (Ici 0) ∧ sol ε 0 = WithLp.toLp 2 ![1 - x - ε, ε, x] ∧
      (∀ t ∈ Ici 0, sol ε t ∈ massSimplex (Fin 3) 1) ∧
      (∀ t ∈ Ioi 0, HasDerivAt (sol ε) (sirVectorField β γ (sol ε t)) t) ∧
      Tendsto (fun t ↦ sol ε t 0) atTop (𝓝 (S_inf ε)) ∧
      Tendsto (fun t ↦ sol ε t 1) atTop (𝓝 0)) :
    Tendsto (fun ε ↦ (1 - x - ε) - S_inf ε) (𝓝[>] 0) (𝓝 (sirFinalSize (β / γ) x)) := by
  let R₀ : ℝ := β / γ
  have hR₀ : 0 < R₀ := div_pos hβ hγ
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  let arg : ℝ → ℝ := fun ε ↦ -R₀ * (1 - x - ε) * Real.exp (-R₀ * (1 - x))
  have harg_tend : Tendsto arg (𝓝[>] 0) (𝓝 (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)))) := by
    have hcont : Continuous arg :=
      (continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const
    have hev : arg 0 = -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)) := by simp [arg]
    rw [← hev]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hW_tend : Tendsto (fun ε ↦ Real.lambertW (arg ε)) (𝓝[>] 0)
      (𝓝 (Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))))) := by
    have hmem : -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)) ∈ Ici (-Real.exp (-1)) := by
      simpa [mul_assoc] using neg_exp_neg_one_le_neg_mul_exp_neg (R₀ * (1 - x))
    have hW_cont : ContinuousWithinAt Real.lambertW (Ici (-Real.exp (-1)))
        (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))) :=
      Real.continuousOn_lambertW _ hmem
    have hmap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), arg ε ∈ Ici (-Real.exp (-1)) := by
      filter_upwards [Ioo_mem_nhdsGT h1x] with ε hε
      dsimp [arg]
      have hge : -(R₀ * (1 - x)) * Real.exp (-(R₀ * (1 - x))) ≤
          -R₀ * (1 - x - ε) * Real.exp (-R₀ * (1 - x)) := by
        have : -R₀ * (1 - x) ≤ -R₀ * (1 - x - ε) := by nlinarith [hε.1]
        have hmul := mul_le_mul_of_nonneg_right this (exp_pos (-R₀ * (1 - x))).le
        simpa [mul_assoc] using hmul
      exact (neg_exp_neg_one_le_neg_mul_exp_neg (R₀ * (1 - x))).trans hge
    exact hW_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨harg_tend, hmap⟩)
  have hS_tend : Tendsto S_inf (𝓝[>] 0)
      (𝓝 (-(1 / R₀) * Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))))) := by
    have hlim := (tendsto_const_nhds (x := -(1 / R₀))).mul hW_tend
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h1x] with ε hε
    obtain ⟨hc, h0, hsim, hder, hSt, hIt⟩ := hsol ε hε
    have h00 : sol ε 0 0 = 1 - x - ε := by rw [h0]; rfl
    have h01 : sol ε 0 1 = ε := by rw [h0]; rfl
    have hS0 : 0 < sol ε 0 0 := by rw [h00]; linarith [hε.2]
    have hI0 : 0 < sol ε 0 1 := by rw [h01]; exact hε.1
    have hode := (sir_final_size_ode_eq hβ hγ hc hsim hder hS0 hI0 hSt hIt).2
    rw [h00, h01] at hode
    have hsum : 1 - x - ε + ε = 1 - x := by ring
    rw [hsum] at hode
    exact hode.symm
  have hsub_tend : Tendsto (fun ε ↦ (1 - x - ε) - S_inf ε) (𝓝[>] 0)
      (𝓝 ((1 - x - 0) -
        (-(1 / R₀) * Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x)))))) :=
    ((tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).sub hS_tend)
  convert hsub_tend using 2
  rw [sirFinalSize_def]
  ring

/-- `ODE.sirFinalSize R₀` is continuous on `[0, 1]` for every `0 < R₀`. -/
theorem continuousOn_sirFinalSize {R₀ : ℝ} (_hR₀ : 0 < R₀) :
    ContinuousOn (sirFinalSize R₀) (Icc 0 1) := by
  have harg : Continuous (fun x : ℝ ↦ -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul
      (continuous_const.mul (continuous_const.sub continuous_id)).rexp
  have hmaps : MapsTo (fun x : ℝ ↦ -R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))) (Icc 0 1)
      (Ici (-Real.exp (-1))) := fun x _ ↦ by
    simpa [mul_assoc] using neg_exp_neg_one_le_neg_mul_exp_neg (R₀ * (1 - x))
  have hW : ContinuousOn (fun x ↦ Real.lambertW (-R₀ * (1 - x) * Real.exp (-R₀ * (1 - x))))
      (Icc 0 1) := Real.continuousOn_lambertW.comp harg.continuousOn hmaps
  exact (continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul hW)

/-- `ODE.sirFinalSize R₀` is strictly antitone on `[0, 1 - 1 / R₀]` whenever `1 < R₀`. -/
theorem sirFinalSize_strictAntiOn {R₀ : ℝ} (hR₀ : 1 < R₀) :
    StrictAntiOn (sirFinalSize R₀) (Icc 0 (1 - 1 / R₀)) := by
  intro x hx y hy hxy
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  set zx : ℝ := R₀ * (1 - x)
  set zy : ℝ := R₀ * (1 - y)
  have hzy_ge : 1 ≤ zy := by
    have h1 : 1 / R₀ ≤ 1 - y := by linarith [hy.2]
    have hmul := mul_le_mul_of_nonneg_left h1 hR₀_pos.le
    rw [mul_one_div_cancel hR₀_pos.ne'] at hmul
    exact hmul
  have hzy_lt_zx : zy < zx := mul_lt_mul_of_pos_left (sub_lt_sub_left hxy 1) hR₀_pos
  have hmul_strict : zx * Real.exp (-zx) < zy * Real.exp (-zy) := by
    have hanti : StrictAntiOn (fun z : ℝ ↦ z * Real.exp (-z)) (Ici 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 1)
        (continuous_id.mul continuous_id.neg.rexp).continuousOn fun z hz ↦ ?_
      rw [interior_Ici] at hz
      have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-z) * (-1)) z :=
        (hasDerivAt_id' z).neg.exp
      have h1 := (hasDerivAt_id' z).mul hexp_d
      have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - z) * Real.exp (-z)) z := by
        convert h1 using 1
        ring
      rw [hd.deriv]
      exact mul_neg_of_neg_of_pos (by linarith [mem_Ioi.mp hz]) (exp_pos _)
    exact hanti hzy_ge (hzy_ge.trans hzy_lt_zx.le) hzy_lt_zx
  have hW_lt : Real.lambertW (-zy * Real.exp (-zy)) < Real.lambertW (-zx * Real.exp (-zx)) := by
    have h1 : -Real.exp (-1) ≤ -zy * Real.exp (-zy) := neg_exp_neg_one_le_neg_mul_exp_neg zy
    have h2 : -Real.exp (-1) ≤ -zx * Real.exp (-zx) := neg_exp_neg_one_le_neg_mul_exp_neg zx
    exact Real.lambertW_strictMonoOn h1 h2 (by linarith)
  have hzy_eq : -R₀ * (1 - y) = -zy := by dsimp [zy]; ring
  have hzx_eq : -R₀ * (1 - x) = -zx := by dsimp [zx]; ring
  rw [sirFinalSize_def, sirFinalSize_def, hzy_eq, hzx_eq]
  have hlin : 1 - y < 1 - x := by linarith
  have hWmul : (1 / R₀) * Real.lambertW (-zy * Real.exp (-zy)) <
      (1 / R₀) * Real.lambertW (-zx * Real.exp (-zx)) :=
    mul_lt_mul_of_pos_left hW_lt (one_div_pos.mpr hR₀_pos)
  linarith

/-- `ODE.sirFinalSize R₀` is antitone on `[0, 1]` for every `0 < R₀`. -/
theorem sirFinalSize_antitoneOn {R₀ : ℝ} (hR₀ : 0 < R₀) :
    AntitoneOn (sirFinalSize R₀) (Icc 0 1) := by
  intro x hx y hy hxy
  by_cases hR₁ : R₀ ≤ 1
  · have hx0 : R₀ * (1 - x) ≤ 1 := by nlinarith [hx.1]
    have hy0 : R₀ * (1 - y) ≤ 1 := by nlinarith [hy.1]
    rw [(sirFinalSize_eq_zero_iff hR₀ hx).mpr hx0, (sirFinalSize_eq_zero_iff hR₀ hy).mpr hy0]
  · push Not at hR₁
    set c : ℝ := 1 - 1 / R₀
    rcases le_total y c with hyc | hcy
    · exact (sirFinalSize_strictAntiOn hR₁).antitoneOn ⟨hx.1, hxy.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
    · have hy_eq : sirFinalSize R₀ y = 0 := (sirFinalSize_eq_zero_iff hR₀ hy).mpr (by
        have h1 : 1 - y ≤ 1 / R₀ := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hR₀.le
        rw [mul_one_div_cancel hR₀.ne'] at h2
        exact h2)
      rw [hy_eq]
      exact sirFinalSize_nonneg hR₀ hx

/-- For `0 < R₀` and `x ∈ [0, 1)`, the susceptible attack fraction `sirFinalSize R₀ x / (1 - x)`
equals `1 - Real.exp (-R₀ * sirFinalSize R₀ x)`. -/
theorem sirFinalSize_div_sub_eq_one_sub_exp {R₀ x : ℝ} (hR₀ : 0 < R₀) (hx : x ∈ Ico 0 1) :
    sirFinalSize R₀ x / (1 - x) = 1 - Real.exp (-R₀ * sirFinalSize R₀ x) := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have himp := sirFinalSize_implicit_eq hR₀ ⟨hx.1, hx.2.le⟩
  exact div_eq_of_eq_mul h1x (by linarith [himp])

/-- When `1 < R₀`, the susceptible attack fraction `x ↦ sirFinalSize R₀ x / (1 - x)` is strictly
antitone on `[0, 1 - 1 / R₀]`. -/
theorem sirFinalSize_div_sub_strictAntiOn {R₀ : ℝ} (hR₀ : 1 < R₀) :
    StrictAntiOn (fun x ↦ sirFinalSize R₀ x / (1 - x)) (Icc 0 (1 - 1 / R₀)) := by
  intro x hx y hy hxy
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hc1 : 1 - 1 / R₀ < 1 := sub_lt_self 1 (one_div_pos.mpr hR₀_pos)
  dsimp only
  rw [sirFinalSize_div_sub_eq_one_sub_exp hR₀_pos ⟨hx.1, hx.2.trans_lt hc1⟩,
    sirFinalSize_div_sub_eq_one_sub_exp hR₀_pos ⟨hy.1, hy.2.trans_lt hc1⟩]
  have hphi := sirFinalSize_strictAntiOn hR₀ hx hy hxy
  have hexp : Real.exp (-R₀ * sirFinalSize R₀ x) < Real.exp (-R₀ * sirFinalSize R₀ y) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

end SirFinalSize

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for the Kermack–McKendrick SIR final size at `R₀ = 2`: a fully
susceptible population (`x = 0`) experiences a strictly positive epidemic
`0 < sirFinalSize 2 0 < 1` solving `φ = 1 - exp (-2 * φ)`, while reaching the herd-immunity
threshold (`x = 1 / 2`) yields `sirFinalSize 2 (1 / 2) = 0`. -/
theorem sirFinalSize_nonvacuous_witness :
    0 < sirFinalSize 2 0 ∧ sirFinalSize 2 0 < 1 ∧
      sirFinalSize 2 0 = 1 - Real.exp (-2 * sirFinalSize 2 0) ∧
      sirFinalSize 2 (1 / 2) = 0 := by
  have hpos : 0 < sirFinalSize 2 0 :=
    (sirFinalSize_pos_iff (by norm_num) ⟨le_rfl, zero_le_one⟩).mpr (by norm_num)
  have hlt : sirFinalSize 2 0 < 1 := by
    simpa using sirFinalSize_lt_sub_one (R₀ := 2) (x := 0) (by norm_num) ⟨le_rfl, zero_lt_one⟩
  have himp : sirFinalSize 2 0 = 1 - Real.exp (-2 * sirFinalSize 2 0) := by
    simpa using sirFinalSize_implicit_eq (R₀ := 2) (x := 0) (by norm_num) ⟨le_rfl, zero_le_one⟩
  have hzero : sirFinalSize 2 (1 / 2) = 0 :=
    (sirFinalSize_eq_zero_iff (by norm_num) ⟨by norm_num, by norm_num⟩).mpr (by norm_num)
  exact ⟨hpos, hlt, himp, hzero⟩

end Witnesses

end ODE
