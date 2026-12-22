module

public import PaperLib.Analysis.BooleanFunction.ComplexHypercontractivity

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sub-Quadratic Self-Improving Homogeneous Walsh Chaos Bounds

Continuity of hypercube $L^p$ functionals $p \mapsto \|f\|_p$ on $(0, \infty)$ and the
Ivanisvili–Tkocz sub-quadratic self-improving moment inequality
\[
  \|h\|_q \le \exp\Bigl(\Bigl(\frac{1}{p} - \frac{1}{q}\Bigr) d\Bigr) \|h\|_p
  \qquad (0 < p \le q \le 2)
\]
for degree-$d$ homogeneous Walsh polynomials on $(\iota \to \mathrm{Bool})$ over arbitrary finite
index types `[Fintype ι]`, proved under standard Lean axioms by combining Beckner's dual-exponent
complex hypercontractivity at $r \in (1, 2)$ with Hölder log-convexity and passing to the left-hand
limit $r \to 2^-$.

## Main declarations
- `BooleanFunction.continuousOn_cubeLpNormC`: continuity of $p \mapsto \|f\|_p$ on $(0, \infty)$.
- `BooleanFunction.IsWalshHomogeneous.cubeLpNormC_le_exp_one_div_sub`: complex sub-quadratic
  self-improving moment bound $\|h\|_q \le \exp((1 / p - 1 / q) d) \|h\|_p$ for $0 < p \le q \le 2$.
- `BooleanFunction.cubeLpNorm_le_exp_one_div_sub_of_fourierLevelProj_eq`: real-valued level-$d$
  homogeneous chaos moment bound for $0 < p \le q \le 2$.
- `BooleanFunction.IsWalshHomogeneous.cubeLpNormC_two_le_exp_one_mul_one`,
  `BooleanFunction.cubeLpNorm_two_le_exp_one_mul_one_of_fourierLevelProj_two`: degree-$2$ $(1, 2)$
  specializations $\|h\|_2 \le e\,\|h\|_1$ and $\|f\|_2 \le e\,\|f\|_1$.
- `BooleanFunction.fourierLevelProj_two_fin_three_witness`,
  `BooleanFunction.subquadratic_chaos_sharpness_witness`: concrete non-degenerate degree-$2$
  positive witness on $\mathrm{Fin}\,3$ and sharpness witnesses showing failure without degree
  homogeneity or when $p > q$.

## References

* Vojtěch Dvořák, Ohad Klein, *Probability Mass of Rademacher Sums Beyond One Standard
  Deviation*, arXiv:2104.10005 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter Set
open scoped Topology BigOperators BooleanFunction

local notation "Ω[" ι "]" => (ι → Bool)

section SubquadraticChaos

variable {ι : Type*} [Fintype ι]

/-- Continuity of $p \mapsto \|f\|_p$ on $(0, \infty)$ for `BooleanFunction.cubeLpNormC`. -/
theorem continuousOn_cubeLpNormC (f : Ω[ι] → ℂ) :
    ContinuousOn (fun p : ℝ ↦ cubeLpNormC p f) (Ioi 0) := by
  simp_rw [cubeLpNormC_eq_sum, one_div]
  have hsum : ∀ s : Finset Ω[ι], ContinuousOn (fun p : ℝ ↦ ∑ x ∈ s, ‖f x‖ ^ p) (Ioi 0) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuousOn_const.rpow continuousOn_id fun p (hp : 0 < p) ↦ Or.inr hp).add ih
  exact ((hsum Finset.univ).div_const ((2 : ℝ) ^ Fintype.card ι)).rpow
    (continuousOn_id.inv₀ fun p (hp : 0 < p) ↦ hp.ne') fun p (hp : 0 < p) ↦ Or.inr (inv_pos.mpr hp)

private lemma cubeLpNormC_two_le_exp_of_homogeneous {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    cubeLpNormC 2 h ≤ Real.exp ((1 / p - 1 / 2) * (d : ℝ)) * cubeLpNormC p h := by
  by_cases hh0 : h = 0
  · subst hh0; rw [cubeLpNormC_zero zero_lt_two, cubeLpNormC_zero hp, mul_zero]
  rcases hp2.eq_or_lt with rfl | hp2_lt; · simp
  have hl := ((continuousOn_cubeLpNormC h).continuousAt
    (Ioi_mem_nhds zero_lt_two)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 2))
  have hd_log : HasDerivAt (fun r : ℝ ↦ Real.log (r - 1)) 1 2 := by
    convert ((hasDerivAt_id' (2 : ℝ)).sub_const (1 : ℝ)).log (by norm_num) using 1; norm_num
  have hlog_lim : Tendsto (fun r : ℝ ↦ Real.log (r - 1) / (r - 2)) (𝓝[<] 2) (𝓝 1) :=
    (hd_log.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 2)).congr fun r ↦ by
      rw [slope_def_field, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, sub_zero]
  have hlin_lim : Tendsto (fun r : ℝ ↦ (r - p) / (2 * p)) (𝓝[<] 2) (𝓝 (1 / p - 1 / 2)) := by
    rw [show 1 / p - 1 / 2 = (2 - p) / (2 * p) by field_simp [hp.ne']]
    exact (((continuous_id.sub continuous_const).div_const (2 * p)).continuousAt
      (x := 2)).tendsto.mono_left nhdsWithin_le_nhds
  have hrhs : Tendsto (fun r : ℝ ↦
      Real.exp (((r - p) / (2 * p)) * (Real.log (r - 1) / (r - 2)) * (d : ℝ)) * cubeLpNormC p h)
      (𝓝[<] 2) (𝓝 (Real.exp ((1 / p - 1 / 2) * (d : ℝ)) * cubeLpNormC p h)) := by
    simpa only [Function.comp_apply, mul_one] using ((Real.continuous_exp.tendsto _).comp
      ((hlin_lim.mul hlog_lim).mul_const (d : ℝ))).mul_const (cubeLpNormC p h)
  refine le_of_tendsto_of_tendsto hl hrhs ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt one_lt_two hp2_lt)),
    self_mem_nhdsWithin] with r (hrmax : max 1 p < r) (hr2 : r < 2)
  have hr1 : 1 < r := (le_max_left 1 p).trans_lt hrmax
  have hpr : p < r := (le_max_right 1 p).trans_lt hrmax; have h2r : 0 < 2 - r := sub_pos.mpr hr2
  have hr_pos : 0 < r := zero_lt_one.trans hr1; have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  set r' : ℝ := r / (r - 1); set D : ℝ := p * (2 - r) + (r - p)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set θ : ℝ := (r - p) / D; have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hpr) hD_pos
  have h1mθ_eq : 1 - θ = p * (2 - r) / D := by dsimp [θ, D]; field_simp [hD_pos.ne']; ring
  have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ_eq]; positivity
  have h_inv : 1 / r = (1 - θ) / p + θ / r' := by
    dsimp [θ, D, r']; field_simp [hp.ne', hr_pos.ne', hr_sub.ne', hD_pos.ne']; ring
  have hr_norm_pos : 0 < cubeLpNormC r h := (cubeLpNormC_pos_iff hr_pos).mpr hh0
  have hexp_c : 1 / (r - 1) ^ ((d : ℝ) / 2) = Real.exp (-(Real.log (r - 1) * ((d : ℝ) / 2))) := by
    rw [Real.rpow_def_of_pos hr_sub, one_div, ← Real.exp_neg]
  have hstep : cubeLpNormC r h ^ (1 - θ) * cubeLpNormC r h ^ θ ≤
      (Real.exp (-(Real.log (r - 1) * ((d : ℝ) / 2)) * θ) * cubeLpNormC p h ^ (1 - θ)) *
        cubeLpNormC r h ^ θ := calc
    cubeLpNormC r h ^ (1 - θ) * cubeLpNormC r h ^ θ
        = cubeLpNormC r h := by rw [← Real.rpow_add hr_norm_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ cubeLpNormC p h ^ (1 - θ) * cubeLpNormC r' h ^ θ :=
        cubeLpNormC_le_rpow_mul_rpow hp (div_pos hr_pos hr_sub) hθ_pos.le (by linarith) h_inv h
    _ ≤ cubeLpNormC p h ^ (1 - θ) * ((1 / (r - 1) ^ ((d : ℝ) / 2)) * cubeLpNormC r h) ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cubeLpNormC_nonneg r' h)
          (hh.cubeLpNormC_beckner_dual_le hr1 hr2.le) hθ_pos.le)
          (Real.rpow_nonneg (cubeLpNormC_nonneg p h) _)
    _ = (Real.exp (-(Real.log (r - 1) * ((d : ℝ) / 2)) * θ) * cubeLpNormC p h ^ (1 - θ)) *
          cubeLpNormC r h ^ θ := by
        rw [hexp_c, Real.mul_rpow (Real.exp_nonneg _) (cubeLpNormC_nonneg r h), ← Real.exp_mul]
        ring
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr_norm_pos.le _)
    (le_of_mul_le_mul_right hstep (Real.rpow_pos_of_pos hr_norm_pos θ))
    (one_div_nonneg.mpr h1mθ_pos.le)
  rw [← Real.rpow_mul hr_norm_pos.le, mul_one_div_cancel h1mθ_pos.ne', Real.rpow_one,
    Real.mul_rpow (Real.exp_nonneg _) (Real.rpow_nonneg (cubeLpNormC_nonneg p h) _),
    ← Real.exp_mul, ← Real.rpow_mul (cubeLpNormC_nonneg p h), mul_one_div_cancel h1mθ_pos.ne',
    Real.rpow_one] at hpow
  refine hpow.trans_eq ?_; congr 2; rw [h1mθ_eq]; dsimp [θ]
  have hr2_ne : r - 2 ≠ 0 := sub_ne_zero.mpr hr2.ne
  field_simp [hp.ne', h2r.ne', hr2_ne, hD_pos.ne']; ring

/-- **Sub-Quadratic Self-Improving Homogeneous Walsh Chaos Moment Bound (Ivanisvili–Tkocz)**:
for any degree-$d$ homogeneous Walsh polynomial $h : (\iota \to \mathrm{Bool}) \to \mathbb{C}$
and exponents $0 < p \le q \le 2$, $\|h\|_q \le \exp\bigl((1 / p - 1 / q)\,d\bigr)\,\|h\|_p$. -/
theorem IsWalshHomogeneous.cubeLpNormC_le_exp_one_div_sub {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq2 : q ≤ 2) :
    cubeLpNormC q h ≤ Real.exp ((1 / p - 1 / q) * (d : ℝ)) * cubeLpNormC p h := by
  by_cases hh0 : h = 0
  · subst hh0; rw [cubeLpNormC_zero (hp.trans_le hpq), cubeLpNormC_zero hp, mul_zero]
  rcases hpq.eq_or_lt with rfl | hpq_lt; · simp
  rcases hq2.eq_or_lt with rfl | hq2_lt
  · exact cubeLpNormC_two_le_exp_of_homogeneous hh hp hpq_lt.le
  have hpq_inv : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp hpq_lt)
  have hq2_inv : 0 < 1 / q - 1 / 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (hp.trans hpq_lt) hq2_lt)
  have hp2_inv : 0 < 1 / p - 1 / 2 := by linarith
  set α : ℝ := (1 / p - 1 / q) / (1 / p - 1 / 2)
  have hα0 : 0 ≤ α := div_nonneg hpq_inv.le hp2_inv.le
  have hα1 : α ≤ 1 := (div_le_one hp2_inv).mpr (by linarith)
  have h_inv : 1 / q = (1 - α) / p + α / 2 := by
    calc 1 / q = 1 / p - (1 / p - 1 / q) := by ring
      _ = 1 / p - α * (1 / p - 1 / 2) := by rw [div_mul_cancel₀ _ hp2_inv.ne']
      _ = (1 - α) / p + α / 2 := by ring
  have hp_norm_pos : 0 < cubeLpNormC p h := (cubeLpNormC_pos_iff hp).mpr hh0
  calc cubeLpNormC q h
      ≤ cubeLpNormC p h ^ (1 - α) * cubeLpNormC 2 h ^ α :=
        cubeLpNormC_le_rpow_mul_rpow hp zero_lt_two hα0 hα1 h_inv h
    _ ≤ cubeLpNormC p h ^ (1 - α) *
          (Real.exp ((1 / p - 1 / 2) * (d : ℝ)) * cubeLpNormC p h) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cubeLpNormC_nonneg 2 h)
          (cubeLpNormC_two_le_exp_of_homogeneous hh hp (hpq_lt.trans hq2_lt).le) hα0)
          (Real.rpow_nonneg hp_norm_pos.le _)
    _ = Real.exp (((1 / p - 1 / 2) * (d : ℝ)) * α) *
          (cubeLpNormC p h ^ (1 - α) * cubeLpNormC p h ^ α) := by
        rw [Real.mul_rpow (Real.exp_nonneg _) hp_norm_pos.le, ← Real.exp_mul]; ring
    _ = Real.exp ((1 / p - 1 / q) * (d : ℝ)) * cubeLpNormC p h := by
        rw [← Real.rpow_add hp_norm_pos, sub_add_cancel, Real.rpow_one]; congr 2; dsimp [α]
        rw [show ((1 / p - 1 / 2) * (d : ℝ)) * ((1 / p - 1 / q) / (1 / p - 1 / 2)) =
          ((1 / p - 1 / q) / (1 / p - 1 / 2) * (1 / p - 1 / 2)) * (d : ℝ) by ring,
          div_mul_cancel₀ _ hp2_inv.ne']

/-- Real-valued sub-quadratic homogeneous Walsh chaos moment bound: if
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ satisfies $f^{=d} = f$ and $0 < p \le q \le 2$,
then $\|f\|_q \le \exp\bigl((1 / p - 1 / q)\,d\bigr)\,\|f\|_p$. -/
theorem cubeLpNorm_le_exp_one_div_sub_of_fourierLevelProj_eq {d : ℕ} {f : Ω[ι] → ℝ}
    (hf : fourierLevelProj d f = f) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq2 : q ≤ 2) :
    cubeLpNorm q f ≤ Real.exp ((1 / p - 1 / q) * (d : ℝ)) * cubeLpNorm p f := by
  have heq : (fun x : Ω[ι] ↦ (f x : ℂ)) = fourierLevelProjC d (fun x ↦ (f x : ℂ)) :=
    funext fun x ↦ by
      rw [← congrArg (fun g : Ω[ι] → ℝ ↦ (g x : ℂ)) hf, fourierLevelProj_def,
        fourierLevelProjC_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [Complex.ofReal_mul, fourierCoeffC_ofReal]
  have hh : IsWalshHomogeneous d (fun x : Ω[ι] ↦ (f x : ℂ)) :=
    heq ▸ isWalshHomogeneous_fourierLevelProjC d (fun x ↦ (f x : ℂ))
  simpa only [cubeLpNormC_ofReal_eq_cubeLpNorm] using hh.cubeLpNormC_le_exp_one_div_sub hp hpq hq2

/-- Complex degree-$2$ $(1, 2)$ chaos moment bound: $\|h\|_2 \le e\,\|h\|_1$ for homogeneous
degree-$2$ $h : (\iota \to \mathrm{Bool}) \to \mathbb{C}$. -/
theorem IsWalshHomogeneous.cubeLpNormC_two_le_exp_one_mul_one {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous 2 h) : cubeLpNormC 2 h ≤ Real.exp 1 * cubeLpNormC 1 h := by
  have hb := hh.cubeLpNormC_le_exp_one_div_sub zero_lt_one one_le_two le_rfl
  rwa [show (1 / (1 : ℝ) - 1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num] at hb

/-- Real degree-$2$ $(1, 2)$ chaos moment bound: $\|f\|_2 \le e\,\|f\|_1$ whenever
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ satisfies $f^{=2} = f$. -/
theorem cubeLpNorm_two_le_exp_one_mul_one_of_fourierLevelProj_two {f : Ω[ι] → ℝ}
    (hf : fourierLevelProj 2 f = f) : cubeLpNorm 2 f ≤ Real.exp 1 * cubeLpNorm 1 f := by
  have hb := cubeLpNorm_le_exp_one_div_sub_of_fourierLevelProj_eq hf zero_lt_one one_le_two le_rfl
  rwa [show (1 / (1 : ℝ) - 1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num] at hb

end SubquadraticChaos

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete degree-$2$ homogeneous witness
$f = \chi_{\{0, 1\}} + \chi_{\{0, 2\}} + \chi_{\{1, 2\}}$ on $\mathrm{Fin}\, 3 \to \mathrm{Bool}$
satisfying $f^{=2} = f$, $\|f\|_1 = 3 / 2$, $\|f\|_2 = \sqrt{3}$, $\|f\|_1 < \|f\|_2$, and
$\|f\|_2 \le e\,\|f\|_1$. -/
lemma fourierLevelProj_two_fin_three_witness :
    let f : Ω[Fin 3] → ℝ := walshChar {0, 1} + walshChar {0, 2} + walshChar {1, 2}
    fourierLevelProj 2 f = f ∧ cubeLpNorm 1 f = 3 / 2 ∧ cubeLpNorm 2 f = Real.sqrt 3 ∧
      cubeLpNorm 1 f < cubeLpNorm 2 f ∧ cubeLpNorm 2 f ≤ Real.exp 1 * cubeLpNorm 1 f := by
  intro f
  have hchar : ∀ {S : Finset (Fin 3)}, S.card = 2 → ∀ x : Ω[Fin 3],
      (∑ T ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        fourierCoeff (walshChar S) T * walshChar T x) = walshChar S x := fun {S} hS x ↦ by
    simp_rw [fourierCoeff_walshChar]
    rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS.symm])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) hm)]
    simp
  have hf : fourierLevelProj 2 f = f := funext fun x ↦ by
    change fourierLevelProj 2 (fun y ↦ walshChar {0, 1} y + walshChar {0, 2} y +
      walshChar {1, 2} y) x = walshChar {0, 1} x + walshChar {0, 2} x + walshChar {1, 2} x
    simp_rw [fourierLevelProj_def, fourierCoeff_add, add_mul, Finset.sum_add_distrib]
    rw [hchar (by decide), hchar (by decide), hchar (by decide)]
  let e : (Bool × Bool × Bool) ≃ Ω[Fin 3] :=
    ⟨fun b i ↦ match i with | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2, fun x ↦ (x 0, x 1, x 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun x ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  let s := CommunicationComplexity.boolSign
  have heval : ∀ b₀ b₁ b₂ : Bool, f (e (b₀, b₁, b₂)) = s b₀ * s b₁ + s b₀ * s b₂ + s b₁ * s b₂ :=
    fun _ _ _ ↦ by
      dsimp [f, e, s]
      rw [walshChar_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), walshChar_singleton,
        walshChar_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))), walshChar_singleton,
        walshChar_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), walshChar_singleton]
  have hsum : ∀ g : Ω[Fin 3] → ℝ, cubeExpect g = (∑ b : Bool × Bool × Bool, g (e b)) / 8 :=
    fun g ↦ by
      rw [cubeExpect_def, Fintype.card_fin, show (2 : ℝ) ^ 3 = 8 by norm_num,
        show (@Finset.univ Ω[Fin 3] instFintypeBoolCube) =
          (@Finset.univ Ω[Fin 3] Pi.instFintype) by ext x; simp [@Finset.mem_univ _ Pi.instFintype],
        ← e.sum_comp g]
  have h1 : cubeLpNorm 1 f = 3 / 2 := by
    rw [cubeLpNorm_one, hsum]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, heval, s,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]; norm_num
  have h2 : cubeLpNorm 2 f = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (cubeLpNorm_nonneg 2 f), cubeLpNorm_two_sq, hsum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, heval, s,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]; norm_num
  have hlt : cubeLpNorm 1 f < cubeLpNorm 2 f := by
    rw [h1, h2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hf, h1, h2, hlt, cubeLpNorm_two_le_exp_one_mul_one_of_fourierLevelProj_two hf⟩

/-- Sharpness witnesses showing that the sub-quadratic chaos inequality fails (1) without
degree-$2$ homogeneity (for the vertex indicator $g = \mathbf{1}_{\{0\}}$ on
$\mathrm{Fin}\,4 \to \mathrm{Bool}$, $e\,\|g\|_1 < \|g\|_2$) and (2) when $p > q$ (for
$f = \chi_{\{0, 1\}} + \chi_{\{0, 2\}} + \chi_{\{1, 2\}}$ with $p = 2 > 1 = q$,
$\exp((1 / 2 - 1 / 1) \cdot 2)\,\|f\|_2 < \|f\|_1$). -/
lemma subquadratic_chaos_sharpness_witness :
    (let g : Ω[Fin 4] → ℝ := fun x ↦ if x = (fun _ ↦ false) then 1 else 0
     Real.exp 1 * cubeLpNorm 1 g < cubeLpNorm 2 g) ∧
    (let f : Ω[Fin 3] → ℝ := walshChar {0, 1} + walshChar {0, 2} + walshChar {1, 2}
     fourierLevelProj 2 f = f ∧
       Real.exp ((1 / (2 : ℝ) - 1 / (1 : ℝ)) * ((2 : ℕ) : ℝ)) * cubeLpNorm 2 f <
         cubeLpNorm 1 f) := by
  classical
  refine ⟨?_, ?_⟩
  · intro g
    have hg1 : cubeLpNorm 1 g = 1 / 16 := by
      rw [cubeLpNorm_one, cubeExpect_def, Fintype.card_fin]
      have habs : ∀ x : Ω[Fin 4], |g x| = if x = (fun _ ↦ false) then 1 else 0 := fun x ↦ by
        dsimp [g]; split_ifs <;> norm_num
      simp_rw [habs]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hg2 : cubeLpNorm 2 g = 1 / 4 := by
      rw [← Real.sqrt_sq (cubeLpNorm_nonneg 2 g), cubeLpNorm_two_sq, cubeExpect_def,
        Fintype.card_fin]
      have hsq : ∀ x : Ω[Fin 4], g x ^ 2 = if x = (fun _ ↦ false) then 1 else 0 := fun x ↦ by
        dsimp [g]; split_ifs <;> norm_num
      simp_rw [hsq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show (1 : ℝ) / 2 ^ 4 = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [hg1, hg2]
    linarith [Real.exp_one_lt_d9]
  · intro f
    obtain ⟨hf, h1, h2, -, -⟩ := fourierLevelProj_two_fin_three_witness
    refine ⟨hf, ?_⟩
    rw [h1, h2, show (1 / (2 : ℝ) - 1 / (1 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.exp_neg]
    have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hsqrt3 : Real.sqrt 3 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [inv_mul_lt_iff₀ (Real.exp_pos 1)]
    nlinarith

end Witnesses

end BooleanFunction
