module

public import PaperLib.NumberTheory.MultipleZeta.MultipleEisenstein.DivisorSeries
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Bivariate Divisor Generating Series and Bachmann--Kühn Identities

This module develops the bivariate formal power series formalism in $\mathbb{C}[[X, Y]]$ for
multiple divisor generating series, proving the Bachmann--Kühn stuffle and shuffle identities:

- `PaperLib.MultipleEisenstein.gCoeffOne` and `PaperLib.MultipleEisenstein.gCoeffTwo`:
  factorial-normalized coefficients $A_r(q) = r!\,g_{r+1}(q)$ and
  $A_{r,s}(q) = r!\,s!\,g_{r+1,s+1}(q)$.
- `PaperLib.MultipleEisenstein.singleGRem`: the depth-$1$ shuffle remainder series
  $R_{0,r}^{\mathrm{one}}(q) = \frac{1}{r!} \sum_{m, u \ge 1} u m^r q^{um}$.
- `PaperLib.MultipleEisenstein.gGenSeriesX`, `PaperLib.MultipleEisenstein.gGenSeriesY`,
  `PaperLib.MultipleEisenstein.gGenSeriesXY`, `PaperLib.MultipleEisenstein.gGenSeriesTwo`,
  `PaperLib.MultipleEisenstein.gGenSeriesTwoSwap`,
  `PaperLib.MultipleEisenstein.gStuffleDiagSeries`,
  `PaperLib.MultipleEisenstein.gShuffleRemSeries`: bivariate formal power series $T(X)$, $T(Y)$,
  $T(X+Y)$, $T(X, Y)$, $T(Y, X)$, $\Delta(X, Y)$, and $R_0(X+Y)$ in $\mathbb{C}[[X, Y]]$.
- `PaperLib.MultipleEisenstein.summable_singleGRem_pnat`,
  `PaperLib.MultipleEisenstein.gGenSeriesX_mul_gGenSeriesY_eq_stuffle` and
  `PaperLib.MultipleEisenstein.gGenSeriesX_mul_gGenSeriesY_eq_shuffle`:
  $$T(X)\,T(Y) = T(X, Y) + T(Y, X) + \Delta(X, Y)$$
  and
  $$T(X)\,T(Y) = T(X + Y, X) + T(X + Y, Y) - T(X + Y) + R_0(X + Y)$$
  for all $\|q\| < 1$.

## Main declarations

- `PaperLib.MultipleEisenstein.gCoeffOne`, `PaperLib.MultipleEisenstein.gCoeffTwo`,
  `PaperLib.MultipleEisenstein.singleGRem`,
  `PaperLib.MultipleEisenstein.summable_singleGRem_pnat`
- `PaperLib.MultipleEisenstein.gGenSeriesX`, `PaperLib.MultipleEisenstein.gGenSeriesY`,
  `PaperLib.MultipleEisenstein.gGenSeriesXY`, `PaperLib.MultipleEisenstein.gGenSeriesTwo`,
  `PaperLib.MultipleEisenstein.gGenSeriesTwoSwap`,
  `PaperLib.MultipleEisenstein.gStuffleDiagSeries`,
  `PaperLib.MultipleEisenstein.gShuffleRemSeries`
- `PaperLib.MultipleEisenstein.gGenSeriesX_mul_gGenSeriesY_eq_stuffle`,
  `PaperLib.MultipleEisenstein.gGenSeriesX_mul_gGenSeriesY_eq_shuffle`

## References

* Henrik Bachmann and Ulf Kühn, *The algebra of generating functions for multiple divisor sums and
  applications to multiple zeta values*, The Ramanujan Journal **40** (2015), no. 3, 605–648,
  `doi:10.1007/s11139-015-9707-7`.
* Henrik Bachmann and Koji Tasaka, *The Double Shuffle Relations for Multiple Eisenstein Series*,
  Nagoya Mathematical Journal **230** (2017), 180–212, `doi:10.1017/nmj.2017.9`.
* Henrik Bachmann, *The algebra of bi-brackets and regularized multiple Eisenstein series*, Journal
  of Number Theory **200** (2019), 260–294, `doi:10.1016/j.jnt.2018.12.006`.
* Tom M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Graduate Texts in
  Mathematics, Springer New York, 1990, `doi:10.1007/978-1-4612-0999-7`.
* Jianqiang Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications, World Scientific, 2015, `doi:10.1142/9634`.
* Henrik Bachmann, *A Weighted Sum Formula for Double Eisenstein Series*, arXiv:2607.21358
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MultipleEisenstein

open Complex Filter Finset

/-! ### Section 1: Normalized Coefficients and Bivariate Generating Series -/

section GeneratingSeriesDefs

/-- Normalized depth-$1$ divisor coefficient $A_r(q) = r!\,g_{r+1}(q)$. -/
noncomputable def gCoeffOne (q : ℂ) (r : ℕ) : ℂ :=
  ((r.factorial : ℕ) : ℂ) * singleGSeries (r + 1) q

/-- Definitional expansion of `PaperLib.MultipleEisenstein.gCoeffOne`. -/
theorem gCoeffOne_def (q : ℂ) (r : ℕ) :
    gCoeffOne q r = ((r.factorial : ℕ) : ℂ) * singleGSeries (r + 1) q := by rfl

/-- Normalized depth-$2$ divisor coefficient $A_{r,s}(q) = r!\,s!\,g_{r+1,s+1}(q)$. -/
noncomputable def gCoeffTwo (q : ℂ) (r s : ℕ) : ℂ :=
  ((r.factorial * s.factorial : ℕ) : ℂ) * doubleGSeries (r + 1) (s + 1) q

/-- Definitional expansion of `PaperLib.MultipleEisenstein.gCoeffTwo`. -/
theorem gCoeffTwo_def (q : ℂ) (r s : ℕ) :
    gCoeffTwo q r s =
      ((r.factorial * s.factorial : ℕ) : ℂ) * doubleGSeries (r + 1) (s + 1) q := by rfl

/-- Depth-$1$ shuffle remainder $q$-series
$R_{0,r}^{\mathrm{one}}(q) = \frac{1}{r!} \sum_{m, u \ge 1} u m^r q^{um}$. -/
noncomputable def singleGRem (r : ℕ) (q : ℂ) : ℂ :=
  ∑' m : ℕ+, ∑' u : ℕ+, (u : ℂ) * (((m : ℂ) ^ r) / (r.factorial : ℂ)) * q ^ ((u : ℕ) * (m : ℕ))

/-- Definitional expansion of `PaperLib.MultipleEisenstein.singleGRem`. -/
theorem singleGRem_def (r : ℕ) (q : ℂ) :
    singleGRem r q =
      ∑' m : ℕ+, ∑' u : ℕ+,
        (u : ℂ) * (((m : ℂ) ^ r) / (r.factorial : ℂ)) * q ^ ((u : ℕ) * (m : ℕ)) := by rfl

/-- Bivariate formal power series $T(X) = \sum_{r \ge 0} g_{r+1}(q)\,X^r$ in
$\mathbb{C}[[X, Y]]$. -/
noncomputable def gGenSeriesX (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ if d 1 = 0 then singleGSeries (d 0 + 1) q else 0

/-- Bivariate formal power series $T(Y) = \sum_{s \ge 0} g_{s+1}(q)\,Y^s$ in
$\mathbb{C}[[X, Y]]$. -/
noncomputable def gGenSeriesY (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ if d 0 = 0 then singleGSeries (d 1 + 1) q else 0

/-- Bivariate formal power series $T(X + Y) = \sum_{n \ge 0} g_{n+1}(q)\,(X + Y)^n$ in
$\mathbb{C}[[X, Y]]$. -/
noncomputable def gGenSeriesXY (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ (Nat.choose (d 0 + d 1) (d 0) : ℂ) * singleGSeries (d 0 + d 1 + 1) q

/-- Bivariate formal power series $T(X, Y) = \sum_{r,s \ge 0} g_{r+1,s+1}(q)\,X^r Y^s$ in
$\mathbb{C}[[X, Y]]$. -/
noncomputable def gGenSeriesTwo (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ doubleGSeries (d 0 + 1) (d 1 + 1) q

/-- Swapped bivariate formal power series $T(Y, X) = \sum_{r,s \ge 0} g_{s+1,r+1}(q)\,X^r Y^s$ in
$\mathbb{C}[[X, Y]]$. -/
noncomputable def gGenSeriesTwoSwap (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ doubleGSeries (d 1 + 1) (d 0 + 1) q

/-- Stuffle diagonal series
$\Delta(X, Y) = \sum_{u, v_1, v_2 > 0} e^{v_1 X + v_2 Y} q^{u(v_1 + v_2)}$ in
$\mathbb{C}[[X, Y]]$. -/
noncomputable def gStuffleDiagSeries (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ ∑' u : ℕ+, ∑' v₁ : ℕ+, ∑' v₂ : ℕ+,
    (((v₁ : ℂ) ^ (d 0) / ((d 0).factorial : ℂ)) *
      ((v₂ : ℂ) ^ (d 1) / ((d 1).factorial : ℂ))) * q ^ ((u : ℕ) * ((v₁ : ℕ) + (v₂ : ℕ)))

/-- Shuffle remainder series
$R_0(X + Y) = \sum_{m > 0} e^{m(X + Y)} \frac{q^m}{(1 - q^m)^2}$ in $\mathbb{C}[[X, Y]]$. -/
noncomputable def gShuffleRemSeries (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ ∑' m : ℕ+, ∑' u : ℕ+,
    (u : ℂ) * (((m : ℂ) ^ (d 0 + d 1)) /
      (((d 0).factorial * (d 1).factorial : ℕ) : ℂ)) * q ^ ((u : ℕ) * (m : ℕ))

@[simp]
theorem coeff_gGenSeriesX (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gGenSeriesX q) =
      if d 1 = 0 then singleGSeries (d 0 + 1) q else 0 := by rfl

@[simp]
theorem coeff_gGenSeriesY (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gGenSeriesY q) =
      if d 0 = 0 then singleGSeries (d 1 + 1) q else 0 := by rfl

@[simp]
theorem coeff_gGenSeriesXY (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gGenSeriesXY q) =
      (Nat.choose (d 0 + d 1) (d 0) : ℂ) * singleGSeries (d 0 + d 1 + 1) q := by rfl

@[simp]
theorem coeff_gGenSeriesTwo (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gGenSeriesTwo q) = doubleGSeries (d 0 + 1) (d 1 + 1) q := by rfl

@[simp]
theorem coeff_gGenSeriesTwoSwap (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gGenSeriesTwoSwap q) = doubleGSeries (d 1 + 1) (d 0 + 1) q := by rfl

@[simp]
theorem coeff_gStuffleDiagSeries (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gStuffleDiagSeries q) =
      ∑' u : ℕ+, ∑' v₁ : ℕ+, ∑' v₂ : ℕ+,
        (((v₁ : ℂ) ^ (d 0) / ((d 0).factorial : ℂ)) *
          ((v₂ : ℂ) ^ (d 1) / ((d 1).factorial : ℂ))) *
            q ^ ((u : ℕ) * ((v₁ : ℕ) + (v₂ : ℕ))) := by rfl

@[simp]
theorem coeff_gShuffleRemSeries (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gShuffleRemSeries q) =
      ∑' m : ℕ+, ∑' u : ℕ+,
        (u : ℂ) * (((m : ℂ) ^ (d 0 + d 1)) /
          (((d 0).factorial * (d 1).factorial : ℕ) : ℂ)) * q ^ ((u : ℕ) * (m : ℕ)) := by rfl

end GeneratingSeriesDefs

/-! ### Section 2: Stuffle and Shuffle Identities for Divisor Generating Series -/

section GeneratingSeriesIdentities

private lemma choose_mul_inv_factorial (a b : ℕ) :
    (Nat.choose (a + b) a : ℂ) / (((a + b).factorial : ℕ) : ℂ) =
      ((a.factorial : ℕ) : ℂ)⁻¹ * ((b.factorial : ℕ) : ℂ)⁻¹ := by
  have hc := Nat.choose_eq_factorial_div_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hc
  have hmul : Nat.choose (a + b) a * (a.factorial * b.factorial) = (a + b).factorial := by
    rw [hc, Nat.div_mul_cancel (Nat.factorial_mul_factorial_dvd_factorial_add a b)]
  have hcm : (Nat.choose (a + b) a : ℂ) * ((a.factorial : ℂ) * (b.factorial : ℂ)) =
      ((a + b).factorial : ℂ) := by exact_mod_cast hmul
  have ha0 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb0 : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hab0 : ((a + b).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))
  rw [div_eq_iff hab0]
  calc
    (Nat.choose (a + b) a : ℂ)
      = (Nat.choose (a + b) a : ℂ) * ((a.factorial : ℂ) * (b.factorial : ℂ)) *
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) := by field_simp
    _ = ((a + b).factorial : ℂ) * ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) := by rw [hcm]
    _ = ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) * ((a + b).factorial : ℂ) := mul_comm _ _

/-- Coefficient formula relating `gShuffleRemSeries` and `singleGRem`. -/
theorem coeff_gShuffleRemSeries_eq_choose_mul_singleGRem (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gShuffleRemSeries q) =
      (Nat.choose (d 0 + d 1) (d 0) : ℂ) * singleGRem (d 0 + d 1) q := by
  rw [coeff_gShuffleRemSeries, singleGRem_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun u ↦ ?_
  have hch := choose_mul_inv_factorial (d 0) (d 1)
  have hinv : ((d 0).factorial * (d 1).factorial : ℂ)⁻¹ =
      (Nat.choose (d 0 + d 1) (d 0) : ℂ) * (((d 0 + d 1).factorial : ℕ) : ℂ)⁻¹ := by
    rw [← div_eq_mul_inv, hch, mul_inv]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  rw [hinv]
  ring

private lemma summable_norm_singleGSeries_pnat (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun uv : ℕ+ × ℕ+ ↦
      ‖((uv.2 : ℂ) ^ r / (r.factorial : ℂ)) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))‖) := by
  have hnorm : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hbase := (summable_prod_mul_pow r hnorm).mul_left ((r.factorial : ℝ)⁻¹)
  refine hbase.congr fun uv ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    div_eq_mul_inv]
  ring

private lemma summable_double_prod_pnat (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      (((x.1.2 : ℂ) ^ r / (r.factorial : ℂ)) * q ^ ((x.1.1 : ℕ) * (x.1.2 : ℕ))) *
        (((x.2.2 : ℂ) ^ s / (s.factorial : ℂ)) * q ^ ((x.2.1 : ℕ) * (x.2.2 : ℕ)))) :=
  summable_mul_of_summable_norm (summable_norm_singleGSeries_pnat r hq)
    (summable_norm_singleGSeries_pnat s hq)

private lemma summable_double_swap_pnat (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      (((x.2.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.2.2 : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((x.1.1 : ℕ) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ))) := by
  let e : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ≃ (ℕ+ × ℕ+) × (ℕ+ × ℕ+) :=
    { toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
      left_inv _ := rfl
      right_inv _ := rfl }
  refine (e.summable_iff.mpr (summable_double_prod_pnat r s hq)).congr fun x ↦ ?_
  dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [pow_add]
  ring

private lemma summable_diag_pnat (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun x : ℕ+ × (ℕ+ × ℕ+) ↦
      (((x.2.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.2.2 : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((x.1 : ℕ) * ((x.2.1 : ℕ) + (x.2.2 : ℕ)))) := by
  let emb : ℕ+ × (ℕ+ × ℕ+) → (ℕ+ × ℕ+) × (ℕ+ × ℕ+) := fun x ↦ ((x.1, x.1), x.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    dsimp only [emb] at h
    exact Prod.ext (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.1.1) h)
      (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.2) h)
  refine ((summable_double_swap_pnat r s hq).comp_injective hemb_inj).congr fun x ↦ ?_
  dsimp only [Function.comp_apply, emb]
  rw [Nat.mul_add]

private lemma summable_rem_pnat (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun x : ℕ+ × ℕ+ ↦
      (x.2 : ℂ) * (((x.1 : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
        q ^ ((x.2 : ℕ) * (x.1 : ℕ))) := by
  have hnorm_q : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have h1 := summable_prod_mul_pow (r + s + 1) hnorm_q
  have h2 : Summable (fun x : ℕ+ × ℕ+ ↦
      (x.1 : ℝ) ^ (r + s + 1) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ))) := by
    refine ((Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr h1).congr fun x ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have h3 : Summable (fun x : ℕ+ × ℕ+ ↦
      (x.2 : ℝ) ^ (r + s + 1) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ))) :=
    h1.congr fun x ↦ by rw [mul_comm (x.1 : ℕ) (x.2 : ℕ)]
  have hdom : Summable (fun x : ℕ+ × ℕ+ ↦
      ((r.factorial * s.factorial : ℕ) : ℝ)⁻¹ *
        ((x.1 : ℝ) ^ (r + s + 1) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ)) +
          (x.2 : ℝ) ^ (r + s + 1) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ)))) :=
    (h2.add h3).mul_left _
  have hnorm : Summable (fun x : ℕ+ × ℕ+ ↦
      ‖(x.2 : ℂ) * (((x.1 : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
        q ^ ((x.2 : ℕ) * (x.1 : ℕ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hdom
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast, div_eq_mul_inv]
    have hle : (x.2 : ℝ) * (x.1 : ℝ) ^ (r + s) ≤
        (x.1 : ℝ) ^ (r + s + 1) + (x.2 : ℝ) ^ (r + s + 1) := by
      rcases le_total (x.2 : ℝ) (x.1 : ℝ) with hxy | hxy
      · calc (x.2 : ℝ) * (x.1 : ℝ) ^ (r + s)
            ≤ (x.1 : ℝ) * (x.1 : ℝ) ^ (r + s) := by gcongr
          _ = (x.1 : ℝ) ^ (r + s + 1) := by rw [pow_succ']
          _ ≤ (x.1 : ℝ) ^ (r + s + 1) + (x.2 : ℝ) ^ (r + s + 1) :=
            le_add_of_nonneg_right (by positivity)
      · calc (x.2 : ℝ) * (x.1 : ℝ) ^ (r + s)
            ≤ (x.2 : ℝ) * (x.2 : ℝ) ^ (r + s) := by gcongr
          _ = (x.2 : ℝ) ^ (r + s + 1) := by rw [pow_succ']
          _ ≤ (x.1 : ℝ) ^ (r + s + 1) + (x.2 : ℝ) ^ (r + s + 1) :=
            le_add_of_nonneg_left (by positivity)
    calc
      (x.2 : ℝ) * ((x.1 : ℝ) ^ (r + s) * ((r.factorial * s.factorial : ℕ) : ℝ)⁻¹) *
          ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ))
        = ((r.factorial * s.factorial : ℕ) : ℝ)⁻¹ *
            ((x.2 : ℝ) * (x.1 : ℝ) ^ (r + s) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ))) := by ring
      _ ≤ ((r.factorial * s.factorial : ℕ) : ℝ)⁻¹ *
            (((x.1 : ℝ) ^ (r + s + 1) + (x.2 : ℝ) ^ (r + s + 1)) *
              ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ))) := by gcongr
      _ = ((r.factorial * s.factorial : ℕ) : ℝ)⁻¹ *
            ((x.1 : ℝ) ^ (r + s + 1) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ)) +
              (x.2 : ℝ) ^ (r + s + 1) * ‖q‖ ^ ((x.2 : ℕ) * (x.1 : ℕ))) := by ring
  exact hnorm.of_norm

/-- Summability of the positive-integer series for `PaperLib.MultipleEisenstein.singleGRem`. -/
theorem summable_singleGRem_pnat (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun x : ℕ+ × ℕ+ ↦
      (x.2 : ℂ) * (((x.1 : ℂ) ^ r) / (r.factorial : ℂ)) * q ^ ((x.2 : ℕ) * (x.1 : ℕ))) := by
  simpa using summable_rem_pnat r 0 hq

private lemma coeff_gGenSeriesX_mul_gGenSeriesY (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (gGenSeriesX q * gGenSeriesY q) =
      singleGSeries (d 0 + 1) q * singleGSeries (d 1 + 1) q := by
  rw [MvPowerSeries.coeff_mul]
  let dX : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0)
  let dY : Fin 2 →₀ ℕ := Finsupp.single 1 (d 1)
  have hdXY : dX + dY = d := by
    ext i; fin_cases i <;> simp [dX, dY]
  rw [Finset.sum_eq_single (dX, dY)]
  · simp [dX, dY]
  · rintro ⟨a, b⟩ hab hne
    simp only [Finset.mem_antidiagonal] at hab
    by_cases ha1 : a 1 = 0
    · by_cases hb0 : b 0 = 0
      · exfalso; apply hne
        have ha0 : a 0 = d 0 := by
          have h0 := congrArg (· 0) hab
          rw [FunLike.coe_add, Pi.add_apply, hb0, add_zero] at h0
          exact h0
        have hb1 : b 1 = d 1 := by
          have h1 := congrArg (· 1) hab
          rw [FunLike.coe_add, Pi.add_apply, ha1, zero_add] at h1
          exact h1
        refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_) <;>
          fin_cases i <;> simp [dX, dY, ha0, ha1, hb0, hb1]
      · simp [hb0]
    · simp [ha1]
  · intro hnot
    exfalso; apply hnot
    exact Finset.mem_antidiagonal.mpr hdXY

private lemma doubleGSeries_eq_tsum_m_v {r s : ℕ} {q : ℂ} :
    doubleGSeries (r + 1) (s + 1) q =
      ∑' x : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+),
        (((x.2.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.2.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.1.val.1 : ℕ) * (x.2.1 : ℕ) + (x.1.val.2 : ℕ) * (x.2.2 : ℕ)) := by
  rw [doubleGSeries_def, gSeries_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : ({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+)) ≃
      ({m : Fin 2 → ℕ // StrictAnti m} × (Fin 2 → ℕ)) :=
    { toFun mn :=
        (⟨![(mn.1.val.1 : ℕ) - 1, (mn.1.val.2 : ℕ) - 1], fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · exact absurd hij (lt_irrefl _)
            · dsimp
              have hlt : (mn.1.val.2 : ℕ) < (mn.1.val.1 : ℕ) := mn.1.property
              have hp : 0 < (mn.1.val.2 : ℕ) := mn.1.val.2.pos
              omega
            · exact absurd hij (by decide)
            · exact absurd hij (lt_irrefl _)⟩,
          ![(mn.2.1 : ℕ) - 1, (mn.2.2 : ℕ) - 1])
      invFun mn :=
        (⟨(⟨mn.1.val 0 + 1, Nat.succ_pos _⟩, ⟨mn.1.val 1 + 1, Nat.succ_pos _⟩),
            by
              change mn.1.val 1 + 1 < mn.1.val 0 + 1
              have := mn.1.property (by decide : (0 : Fin 2) < 1)
              omega⟩,
          (⟨mn.2 0 + 1, Nat.succ_pos _⟩, ⟨mn.2 1 + 1, Nat.succ_pos _⟩))
      left_inv mn := by
        ext1
        · apply Subtype.ext
          exact Prod.ext (PNat.eq (Nat.sub_add_cancel mn.1.val.1.pos))
            (PNat.eq (Nat.sub_add_cancel mn.1.val.2.pos))
        · exact Prod.ext (PNat.eq (Nat.sub_add_cancel mn.2.1.pos))
            (PNat.eq (Nat.sub_add_cancel mn.2.2.pos))
      right_inv mn := by
        ext1
        · apply Subtype.ext; funext i; fin_cases i <;> simp
        · funext i; fin_cases i <;> simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_two]
  have hm1 : (x.1.val.1 : ℕ) - 1 + 1 = (x.1.val.1 : ℕ) := Nat.sub_add_cancel x.1.val.1.pos
  have hm2 : (x.1.val.2 : ℕ) - 1 + 1 = (x.1.val.2 : ℕ) := Nat.sub_add_cancel x.1.val.2.pos
  have hn1 : (x.2.1 : ℕ) - 1 + 1 = (x.2.1 : ℕ) := Nat.sub_add_cancel x.2.1.pos
  have hn2 : (x.2.2 : ℕ) - 1 + 1 = (x.2.2 : ℕ) := Nat.sub_add_cancel x.2.2.pos
  have hn1c : (((x.2.1 : ℕ) - 1 : ℕ) : ℂ) + 1 = (x.2.1 : ℂ) := by exact_mod_cast hn1
  have hn2c : (((x.2.2 : ℕ) - 1 : ℕ) : ℂ) + 1 = (x.2.2 : ℂ) := by exact_mod_cast hn2
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
    List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
  rw [hm1, hm2, hn1, hn2, hn1c, hn2c, pow_add]
  ring

private lemma singleGSeries_eq_tsum_uv {r : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    singleGSeries (r + 1) q =
      ∑' uv : ℕ+ × ℕ+,
        ((uv.2 : ℂ) ^ r / (r.factorial : ℂ)) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ)) := by
  rw [singleGSeries_eq_tsum_pnat (r + 1) (Nat.succ_pos r) hq]
  have hs : Summable (fun uv : ℕ+ × ℕ+ ↦
      ((uv.2 : ℂ) ^ r / (r.factorial : ℂ)) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))) := by
    simpa [Nat.add_sub_cancel] using summable_singleGSeries_pnat (r + 1) (Nat.succ_pos r) hq
  rw [hs.tsum_prod' hs.prod_factor]
  simp

/-- **Bachmann--Kühn stuffle identity** for the bivariate divisor generating series on $\|q\| < 1$:
$$T(X)\,T(Y) = T(X, Y) + T(Y, X) + \Delta(X, Y).$$ -/
theorem gGenSeriesX_mul_gGenSeriesY_eq_stuffle {q : ℂ} (hq : ‖q‖ < 1) :
    gGenSeriesX q * gGenSeriesY q =
      gGenSeriesTwo q + gGenSeriesTwoSwap q + gStuffleDiagSeries q := by
  ext d
  rw [map_add, map_add, coeff_gGenSeriesX_mul_gGenSeriesY,
    coeff_gGenSeriesTwo, coeff_gGenSeriesTwoSwap, coeff_gStuffleDiagSeries]
  let r := d 0
  let s := d 1
  change singleGSeries (r + 1) q * singleGSeries (s + 1) q =
    doubleGSeries (r + 1) (s + 1) q + doubleGSeries (s + 1) (r + 1) q +
      ∑' u : ℕ+, ∑' v₁ : ℕ+, ∑' v₂ : ℕ+,
        (((v₁ : ℂ) ^ r / (r.factorial : ℂ)) * ((v₂ : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((u : ℕ) * ((v₁ : ℕ) + (v₂ : ℕ)))
  have hs1n := summable_norm_singleGSeries_pnat r hq
  have hs2n := summable_norm_singleGSeries_pnat s hq
  have hprod_eq : singleGSeries (r + 1) q * singleGSeries (s + 1) q =
      ∑' x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+),
        (((x.2.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.2.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.1.1 : ℕ) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ)) := by
    rw [singleGSeries_eq_tsum_uv hq, singleGSeries_eq_tsum_uv hq,
      tsum_mul_tsum_of_summable_norm hs1n hs2n]
    let e : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ≃ (ℕ+ × ℕ+) × (ℕ+ × ℕ+) :=
      { toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
        invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [pow_add]
    ring
  rw [hprod_eq]
  let eSplit :
      (({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+)) ⊕
        ({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+)) ⊕
          (ℕ+ × (ℕ+ × ℕ+))) ≃
        ((ℕ+ × ℕ+) × (ℕ+ × ℕ+)) :=
    { toFun
        | .inl x => (x.1.val, x.2)
        | .inr (.inl x) => ((x.1.val.2, x.1.val.1), (x.2.2, x.2.1))
        | .inr (.inr x) => ((x.1, x.1), x.2)
      invFun x :=
        if hlt : x.1.2 < x.1.1 then .inl (⟨x.1, hlt⟩, x.2)
        else if hgt : x.1.1 < x.1.2 then .inr (.inl (⟨(x.1.2, x.1.1), hgt⟩, (x.2.2, x.2.1)))
        else .inr (.inr (x.1.1, x.2))
      left_inv x := by
        rcases x with x | x | x
        · simp [x.1.property]
        · rcases x with ⟨⟨⟨u₁, u₂⟩, hu⟩, ⟨v₁, v₂⟩⟩
          have hnot : ¬ u₁ < u₂ := hu.not_gt
          simp [hnot, hu]
        · simp
      right_inv x := by
        rcases x with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
        by_cases h1 : u₂ < u₁
        · simp [h1]
        · by_cases h2 : u₁ < u₂
          · simp [h1, h2]
          · have heq : u₁ = u₂ := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            subst heq
            simp }
  let F :
      ({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+)) ⊕
        ({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+)) ⊕
          (ℕ+ × (ℕ+ × ℕ+)) → ℂ :=
    fun c ↦
      (((eSplit c).2.1 : ℂ) ^ r / (r.factorial : ℂ) *
        ((eSplit c).2.2 : ℂ) ^ s / (s.factorial : ℂ)) *
        q ^ (((eSplit c).1.1 : ℕ) * ((eSplit c).2.1 : ℕ) +
          ((eSplit c).1.2 : ℕ) * ((eSplit c).2.2 : ℕ))
  have hsumSplit : Summable F :=
    (eSplit.summable_iff.mpr (summable_double_swap_pnat r s hq)).congr fun c ↦ by
      dsimp only [Function.comp_apply, F]
      ring
  have hsplit_eq : (∑' x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+),
      (((x.2.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.2.2 : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((x.1.1 : ℕ) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ))) = ∑' c, F c := by
    rw [← eSplit.tsum_eq]
    refine tsum_congr fun c ↦ ?_
    dsimp only [Function.comp_apply, F]
    ring
  have hsumInr : Summable (fun x ↦ F (.inr x)) := hsumSplit.comp_injective Sum.inr_injective
  rw [hsplit_eq, Summable.tsum_sum (hsumSplit.comp_injective Sum.inl_injective) hsumInr]
  rw [Summable.tsum_sum (hsumInr.comp_injective Sum.inl_injective)
    (hsumInr.comp_injective Sum.inr_injective)]
  rw [← add_assoc]
  congr 1
  · congr 1
    · rw [doubleGSeries_eq_tsum_m_v]
      refine tsum_congr fun x ↦ ?_
      dsimp only [Function.comp_apply, F, eSplit, Equiv.coe_fn_mk]
      ring
    · rw [doubleGSeries_eq_tsum_m_v]
      refine tsum_congr fun x ↦ ?_
      dsimp only [Function.comp_apply, F, eSplit, Equiv.coe_fn_mk]
      rw [add_comm ((x.1.val.1 : ℕ) * (x.2.1 : ℕ))]
      ring
  · have hdiag := summable_diag_pnat r s hq
    have hFdiag : (∑' x : ℕ+ × (ℕ+ × ℕ+), F (.inr (.inr x))) =
        ∑' x : ℕ+ × (ℕ+ × ℕ+),
          (((x.2.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.2.2 : ℂ) ^ s / (s.factorial : ℂ))) *
            q ^ ((x.1 : ℕ) * ((x.2.1 : ℕ) + (x.2.2 : ℕ))) := by
      refine tsum_congr fun x ↦ ?_
      dsimp only [Function.comp_apply, F, eSplit, Equiv.coe_fn_mk]
      rw [Nat.mul_add]
      ring
    rw [hFdiag, hdiag.tsum_prod' hdiag.prod_factor]
    refine tsum_congr fun u ↦ ?_
    have hdu := hdiag.prod_factor u
    exact hdu.tsum_prod' hdu.prod_factor

private lemma coeff_monomial_pow_sum (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (((MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ^ r) *
          (MvPowerSeries.X 0) ^ s) =
      if r + s = d 0 + d 1 ∧ s ≤ d 0 then (Nat.choose r (d 1) : ℂ) else 0 := by
  rw [add_pow, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      MvPowerSeries.coeff d
        (MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k) *
          ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.X 0 ^ s) =
        if k + s = d 0 ∧ r - k = d 1 then ((r.choose k : ℕ) : ℂ) else 0 := by
    intro k _
    have heq : MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k) *
        ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.X 0 ^ s =
        MvPowerSeries.monomial (Finsupp.single 0 (k + s) + Finsupp.single 1 (r - k))
          ((r.choose k : ℕ) : ℂ) := by
      have hmul : MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k) *
          ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.X 0 ^ s =
          MvPowerSeries.C ((r.choose k : ℕ) : ℂ) *
            (MvPowerSeries.X 0 ^ (k + s) * MvPowerSeries.X 1 ^ (r - k)) := by
        rw [show ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) =
          MvPowerSeries.C ((r.choose k : ℕ) : ℂ) from (map_natCast _ _).symm, pow_add]
        ring
      ext e
      rw [hmul, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
        one_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
        MvPowerSeries.coeff_monomial]
      simp only [mul_ite, mul_one, mul_zero]
    rw [heq, MvPowerSeries.coeff_monomial]
    have hiff : d = Finsupp.single (0 : Fin 2) (k + s) + Finsupp.single 1 (r - k) ↔
        k + s = d 0 ∧ r - k = d 1 := by
      constructor
      · intro h
        exact ⟨by simpa using congrArg (· 0) h.symm, by simpa using congrArg (· 1) h.symm⟩
      · rintro ⟨h0, h1⟩
        ext i; fin_cases i <;> simp [h0, h1]
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcond
  · rcases hcond with ⟨hsum, hs⟩
    have hk_lt : d 0 - s ∈ Finset.range (r + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (d 0 - s)]
    · have hc1 : d 0 - s + s = d 0 := Nat.sub_add_cancel hs
      have hc2 : r - (d 0 - s) = d 1 := by omega
      simp only [hc1, hc2, and_self, ↓reduceIte]
      rw [← hc2, Nat.choose_symm (by omega)]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [ite_eq_right_iff]
      rintro ⟨h1, _⟩
      exact absurd (by omega : k = d 0 - s) hne
    · intro hnot; exact absurd hk_lt hnot
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd ⟨by omega, by omega⟩ hcond

private lemma coeff_subst_linear_XY_X (f : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0] f) =
      ∑ j ∈ Finset.range (d 0 + 1),
        (Nat.choose (d 0 + d 1 - j) (d 1) : ℂ) * MvPowerSeries.coeff
          (Finsupp.single 0 (d 0 + d 1 - j) + Finsupp.single 1 j) f := by
  have ha : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 0] := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
    fin_cases s <;> simp
  rw [MvPowerSeries.coeff_subst ha f d]
  let φ : ℕ → (Fin 2 →₀ ℕ) := fun j ↦ Finsupp.single 0 (d 0 + d 1 - j) + Finsupp.single 1 j
  have hzero : ∀ e : Fin 2 →₀ ℕ, e ∉ (Finset.range (d 0 + 1)).image φ →
      MvPowerSeries.coeff e f • MvPowerSeries.coeff d
        (e.prod fun s n ↦
          ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
            MvPowerSeries.X 0] s ^ n) = 0 := by
    intro e he
    have hprod : (e.prod fun s n ↦
        ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 0] s ^ n) =
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (e 0) * (MvPowerSeries.X 0) ^ (e 1) := by
      rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
      rfl
    rw [hprod, coeff_monomial_pow_sum]
    split_ifs with hcond
    · exfalso; apply he
      rw [Finset.mem_image]
      refine ⟨e 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2), ?_⟩
      ext i; fin_cases i <;> simp [φ]; omega
    · simp
  rw [finsum_eq_sum_of_support_subset _ (fun e he ↦ by
    by_contra hnot
    exact he (hzero e hnot))]
  rw [Finset.sum_image (f := fun e ↦ MvPowerSeries.coeff e f • MvPowerSeries.coeff d
    (e.prod fun s n ↦
      ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
        MvPowerSeries.X 0] s ^ n))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hprod : ((φ j).prod fun s n ↦
        ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 0] s ^ n) =
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (d 0 + d 1 - j) *
          (MvPowerSeries.X 0) ^ j := by
      rw [Finsupp.prod_of_support_subset (φ j) (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
      simp [φ]
    rw [hprod, coeff_monomial_pow_sum]
    split_ifs with hcond
    · rw [smul_eq_mul, mul_comm]
    · exfalso; exact hcond ⟨by omega, Nat.lt_succ_iff.mp hj⟩
  · intro j₁ _ j₂ _ heq
    simpa [φ] using congrArg (· 1) heq

private lemma coeff_monomial_pow_sum_right (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (((MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ^ r) *
          (MvPowerSeries.X 1) ^ s) =
      if r + s = d 0 + d 1 ∧ s ≤ d 1 then (Nat.choose r (d 0) : ℂ) else 0 := by
  rw [add_pow, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      MvPowerSeries.coeff d
        (MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k) *
          ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.X 1 ^ s) =
        if k = d 0 ∧ r - k + s = d 1 then ((r.choose k : ℕ) : ℂ) else 0 := by
    intro k _
    have heq : MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k) *
        ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.X 1 ^ s =
        MvPowerSeries.monomial (Finsupp.single 0 k + Finsupp.single 1 (r - k + s))
          ((r.choose k : ℕ) : ℂ) := by
      have hmul : MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k) *
          ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.X 1 ^ s =
          MvPowerSeries.C ((r.choose k : ℕ) : ℂ) *
            (MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (r - k + s)) := by
        rw [show ((r.choose k : ℕ) : MvPowerSeries (Fin 2) ℂ) =
          MvPowerSeries.C ((r.choose k : ℕ) : ℂ) from (map_natCast _ _).symm, pow_add]
        ring
      ext e
      rw [hmul, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
        one_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial,
        MvPowerSeries.coeff_monomial]
      simp only [mul_ite, mul_one, mul_zero]
    rw [heq, MvPowerSeries.coeff_monomial]
    have hiff : d = Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (r - k + s) ↔
        k = d 0 ∧ r - k + s = d 1 := by
      constructor
      · intro h
        exact ⟨by simpa using congrArg (· 0) h.symm, by simpa using congrArg (· 1) h.symm⟩
      · rintro ⟨h0, h1⟩
        subst h0
        ext i; fin_cases i <;> simp [h1]
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcond
  · rcases hcond with ⟨hsum, hs⟩
    have hk_lt : d 0 ∈ Finset.range (r + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (d 0)]
    · have hc2 : r - d 0 + s = d 1 := by omega
      simp [hc2]
    · intro k _ hne
      split_ifs with hk
      · exact absurd hk.1 hne
      · rfl
    · intro hnot; exact absurd hk_lt hnot
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    split_ifs with h1
    · exfalso; exact hcond ⟨by omega, by omega⟩
    · rfl

private lemma coeff_subst_linear_XY_Y (f : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 1] f) =
      ∑ j ∈ Finset.range (d 1 + 1),
        (Nat.choose (d 0 + d 1 - j) (d 0) : ℂ) * MvPowerSeries.coeff
          (Finsupp.single 0 (d 0 + d 1 - j) + Finsupp.single 1 j) f := by
  have ha : MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1] := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
    fin_cases s <;> simp
  rw [MvPowerSeries.coeff_subst ha f d]
  let φ : ℕ → (Fin 2 →₀ ℕ) := fun j ↦ Finsupp.single 0 (d 0 + d 1 - j) + Finsupp.single 1 j
  have hzero : ∀ e : Fin 2 →₀ ℕ, e ∉ (Finset.range (d 1 + 1)).image φ →
      MvPowerSeries.coeff e f • MvPowerSeries.coeff d
        (e.prod fun s n ↦
          ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
            MvPowerSeries.X 1] s ^ n) = 0 := by
    intro e he
    have hprod : (e.prod fun s n ↦
        ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 1] s ^ n) =
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (e 0) * (MvPowerSeries.X 1) ^ (e 1) := by
      rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
      rfl
    rw [hprod, coeff_monomial_pow_sum_right]
    split_ifs with hcond
    · exfalso; apply he
      rw [Finset.mem_image]
      refine ⟨e 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2), ?_⟩
      ext i; fin_cases i <;> simp [φ]; omega
    · simp
  rw [finsum_eq_sum_of_support_subset _ (fun e he ↦ by
    by_contra hnot
    exact he (hzero e hnot))]
  rw [Finset.sum_image (f := fun e ↦ MvPowerSeries.coeff e f • MvPowerSeries.coeff d
    (e.prod fun s n ↦
      ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
        MvPowerSeries.X 1] s ^ n))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hprod : ((φ j).prod fun s n ↦
        ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 1] s ^ n) =
        (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ (d 0 + d 1 - j) *
          (MvPowerSeries.X 1) ^ j := by
      rw [Finsupp.prod_of_support_subset (φ j) (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
      simp [φ]
    rw [hprod, coeff_monomial_pow_sum_right]
    split_ifs with hcond
    · rw [smul_eq_mul, mul_comm]
    · exfalso; exact hcond ⟨by omega, Nat.lt_succ_iff.mp hj⟩
  · intro j₁ _ j₂ _ heq
    simpa [φ] using congrArg (· 1) heq

private lemma summable_double_v_sum_pnat (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun x : ℕ+ × ℕ+ × (ℕ+ × ℕ+) ↦
      (((x.2.2.1 : ℂ) ^ a / (a.factorial : ℂ)) * ((x.2.2.2 : ℂ) ^ b / (b.factorial : ℂ))) *
        q ^ (((x.1 : ℕ) + (x.2.1 : ℕ)) * (x.2.2.1 : ℕ) +
          (x.2.1 : ℕ) * (x.2.2.2 : ℕ))) := by
  let e : ℕ+ × ℕ+ × (ℕ+ × ℕ+) ≃ {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+) :=
    { toFun x := (⟨(x.1 + x.2.1, x.2.1), by
        change (x.2.1 : ℕ) < (x.1 : ℕ) + (x.2.1 : ℕ)
        exact lt_add_of_pos_left _ x.1.pos⟩, x.2.2)
      invFun y :=
        (⟨(y.1.val.1 : ℕ) -
            (y.1.val.2 : ℕ), Nat.sub_pos_of_lt ((PNat.coe_lt_coe _ _).mpr y.1.property)⟩,
          y.1.val.2, y.2)
      left_inv x := Prod.ext (PNat.eq (by simp)) (Prod.ext rfl rfl)
      right_inv y := Prod.ext (Subtype.ext (Prod.ext (PNat.eq
        (Nat.sub_add_cancel (Nat.le_of_lt ((PNat.coe_lt_coe _ _).mpr y.1.property)))) rfl)) rfl }
  let emb : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+) → (ℕ+ × ℕ+) × (ℕ+ × ℕ+) :=
    fun y ↦ (y.1.val, y.2)
  have hemb : Function.Injective emb := by
    rintro ⟨m₁, v₁⟩ ⟨m₂, v₂⟩ h
    dsimp only [emb] at h
    exact Prod.ext (Subtype.ext (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.1) h))
      (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.2) h)
  exact (e.summable_iff.mpr ((summable_double_swap_pnat a b hq).comp_injective hemb)).congr
    fun x ↦ by dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, emb]; rfl

private lemma doubleGSeries_eq_tsum_v_sum (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    doubleGSeries (a + 1) (b + 1) q =
      ∑' x : ℕ+ × ℕ+, ∑' v₁ : ℕ+, ∑' v₂ : ℕ+,
        (((v₁ : ℂ) ^ a / (a.factorial : ℂ)) * ((v₂ : ℂ) ^ b / (b.factorial : ℂ))) *
          q ^ (((x.1 : ℕ) + (x.2 : ℕ)) * (v₁ : ℕ) + (x.2 : ℕ) * (v₂ : ℕ)) := by
  let e : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ≃ {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+) :=
    { toFun x := (⟨(x.1.1 + x.1.2, x.1.2), by
        change (x.1.2 : ℕ) < (x.1.1 : ℕ) + (x.1.2 : ℕ)
        exact lt_add_of_pos_left _ x.1.1.pos⟩, x.2)
      invFun y :=
        ((⟨(y.1.val.1 : ℕ) -
            (y.1.val.2 : ℕ), Nat.sub_pos_of_lt ((PNat.coe_lt_coe _ _).mpr y.1.property)⟩,
          y.1.val.2), y.2)
      left_inv x := by
        ext1
        · exact Prod.ext (PNat.eq (by simp)) rfl
        · rfl
      right_inv y := by
        ext1
        · apply Subtype.ext
          exact Prod.ext (PNat.eq
            (Nat.sub_add_cancel (Nat.le_of_lt ((PNat.coe_lt_coe _ _).mpr y.1.property)))) rfl
        · rfl }
  let emb : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+) → (ℕ+ × ℕ+) × (ℕ+ × ℕ+) :=
    fun y ↦ (y.1.val, y.2)
  have hemb : Function.Injective emb := by
    rintro ⟨m₁, v₁⟩ ⟨m₂, v₂⟩ h
    dsimp only [emb] at h
    exact Prod.ext (Subtype.ext (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.1) h))
      (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.2) h)
  have hsub := (summable_double_swap_pnat a b hq).comp_injective hemb
  have he_sum : Summable (fun x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      (((x.2.1 : ℂ) ^ a / (a.factorial : ℂ)) * ((x.2.2 : ℂ) ^ b / (b.factorial : ℂ))) *
        q ^ (((x.1.1 : ℕ) + (x.1.2 : ℕ)) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ))) :=
    (e.summable_iff.mpr hsub).congr fun x ↦ by
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, emb]; rfl
  have he_tsum : (∑' y : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+),
      (((y.2.1 : ℂ) ^ a / (a.factorial : ℂ)) * ((y.2.2 : ℂ) ^ b / (b.factorial : ℂ))) *
        q ^ ((y.1.val.1 : ℕ) * (y.2.1 : ℕ) + (y.1.val.2 : ℕ) * (y.2.2 : ℕ))) =
      ∑' x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+),
        (((x.2.1 : ℂ) ^ a / (a.factorial : ℂ)) * ((x.2.2 : ℂ) ^ b / (b.factorial : ℂ))) *
          q ^ (((x.1.1 : ℕ) + (x.1.2 : ℕ)) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ)) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rfl
  rw [doubleGSeries_eq_tsum_m_v, he_tsum, he_sum.tsum_prod' he_sum.prod_factor]
  refine tsum_congr fun x ↦ ?_
  have hx := he_sum.prod_factor x
  rw [hx.tsum_prod' hx.prod_factor]

private lemma sum_choose_add_sub_left (r s : ℕ) (v₁ v₂ : ℂ) :
    (∑ j ∈ Finset.range (r + 1),
      (Nat.choose (r + s - j) s : ℂ) *
        ((v₁ ^ (r + s - j) / ((r + s - j).factorial : ℂ)) * (v₂ ^ j / (j.factorial : ℂ)))) =
      ((v₁ + v₂) ^ r / (r.factorial : ℂ)) * (v₁ ^ s / (s.factorial : ℂ)) := by
  have hr : ∀ j ∈ Finset.range (r + 1),
      (Nat.choose (r + s - j) s : ℂ) *
        ((v₁ ^ (r + s - j) / ((r + s - j).factorial : ℂ)) * (v₂ ^ j / (j.factorial : ℂ))) =
        ((Nat.choose r j : ℂ) * v₁ ^ (r - j) * v₂ ^ j / (r.factorial : ℂ)) *
          (v₁ ^ s / (s.factorial : ℂ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp hj
    have hsplit : r + s - j = (r - j) + s := by omega
    rw [hsplit]
    have h1 := choose_mul_inv_factorial s (r - j)
    rw [add_comm s (r - j)] at h1
    have hch1 : (Nat.choose (r - j + s) s : ℂ) / ((r - j + s).factorial : ℂ) =
        ((s.factorial : ℕ) : ℂ)⁻¹ * (((r - j).factorial : ℕ) : ℂ)⁻¹ := by
      simpa [mul_comm] using h1
    have hch2 : (Nat.choose r j : ℂ) / (r.factorial : ℂ) =
        ((j.factorial : ℕ) : ℂ)⁻¹ * (((r - j).factorial : ℕ) : ℂ)⁻¹ := by
      have h2 := choose_mul_inv_factorial j (r - j)
      have hjr : j + (r - j) = r := Nat.add_sub_cancel' hj_le
      simpa [hjr] using h2
    rw [pow_add]
    calc
      (Nat.choose (r - j + s) s : ℂ) *
          ((v₁ ^ (r - j) * v₁ ^ s / ((r - j + s).factorial : ℂ)) * (v₂ ^ j / (j.factorial : ℂ)))
        = ((Nat.choose (r - j + s) s : ℂ) / ((r - j + s).factorial : ℂ)) *
            ((j.factorial : ℕ) : ℂ)⁻¹ * (v₁ ^ (r - j) * v₂ ^ j * v₁ ^ s) := by ring
      _ = (((s.factorial : ℕ) : ℂ)⁻¹ * (((r - j).factorial : ℕ) : ℂ)⁻¹) *
            ((j.factorial : ℕ) : ℂ)⁻¹ * (v₁ ^ (r - j) * v₂ ^ j * v₁ ^ s) := by rw [hch1]
      _ = ((((j.factorial : ℕ) : ℂ)⁻¹ * (((r - j).factorial : ℕ) : ℂ)⁻¹) *
            ((s.factorial : ℕ) : ℂ)⁻¹) * (v₁ ^ (r - j) * v₂ ^ j * v₁ ^ s) := by ring
      _ = (((Nat.choose r j : ℕ) : ℂ) / (r.factorial : ℂ) * ((s.factorial : ℕ) : ℂ)⁻¹) *
            (v₁ ^ (r - j) * v₂ ^ j * v₁ ^ s) := by rw [← hch2]
      _ = ((Nat.choose r j : ℂ) * v₁ ^ (r - j) * v₂ ^ j / (r.factorial : ℂ)) *
            (v₁ ^ s / (s.factorial : ℂ)) := by ring
  rw [Finset.sum_congr rfl hr, ← Finset.sum_mul]
  congr 1
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, add_comm v₁ v₂, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma doubleGSeries_sum_choose_left (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑ j ∈ Finset.range (r + 1), (Nat.choose (r + s - j) s : ℂ) *
      doubleGSeries (r + s - j + 1) (j + 1) q) =
      ∑' x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+),
        (((x.1.val.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.val.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)) := by
  let eBij : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+) ≃ ℕ+ × ℕ+ × (ℕ+ × ℕ+) :=
    { toFun x := (x.2.2, x.2.1, (x.1.val.2,
        ⟨(x.1.val.1 : ℕ) -
            (x.1.val.2 : ℕ), Nat.sub_pos_of_lt ((PNat.coe_lt_coe _ _).mpr x.1.property)⟩))
      invFun y := (⟨(y.2.2.1 + y.2.2.2, y.2.2.1), by
          change (y.2.2.1 : ℕ) < (y.2.2.1 : ℕ) + (y.2.2.2 : ℕ)
          exact lt_add_of_pos_right _ y.2.2.2.pos⟩, (y.2.1, y.1))
      left_inv x := Prod.ext (Subtype.ext (Prod.ext (PNat.eq
        (Nat.add_sub_of_le (Nat.le_of_lt ((PNat.coe_lt_coe _ _).mpr x.1.property)))) rfl))
        (Prod.ext rfl rfl)
      right_inv y := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (PNat.eq (by simp)))) }
  let e2 : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ≃ ℕ+ × ℕ+ × (ℕ+ × ℕ+) :=
    { toFun x := (x.1.1, x.1.2, x.2)
      invFun y := ((y.1, y.2.1), y.2.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have hexp_bij : ∀ x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+),
      (((x.2.2 : ℕ) + (x.2.1 : ℕ)) * (x.1.val.2 : ℕ) +
        (x.2.1 : ℕ) * ((x.1.val.1 : ℕ) - (x.1.val.2 : ℕ))) =
        (x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ) := fun x ↦ by
    have hle : (x.1.val.2 : ℕ) ≤ (x.1.val.1 : ℕ) :=
        Nat.le_of_lt ((PNat.coe_lt_coe _ _).mpr x.1.property)
    rw [Nat.add_mul, Nat.mul_sub_left_distrib, add_assoc,
      Nat.add_sub_cancel' (Nat.mul_le_mul_left (x.2.1 : ℕ) hle), add_comm]
  have heq : ∀ j ∈ Finset.range (r + 1),
      (Nat.choose (r + s - j) s : ℂ) * doubleGSeries (r + s - j + 1) (j + 1) q =
        ∑' x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+),
          (Nat.choose (r + s - j) s : ℂ) *
            ((((x.1.val.2 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
                (((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ)) ^ j / (j.factorial : ℂ))) *
              q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ))) := by
    intro j _
    rw [doubleGSeries_eq_tsum_v_sum (r + s - j) j hq]
    have hs1 := summable_double_v_sum_pnat (r + s - j) j hq
    have hs2 : Summable (fun x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
        (((x.2.1 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
            ((x.2.2 : ℂ) ^ j / (j.factorial : ℂ))) *
          q ^ (((x.1.1 : ℕ) + (x.1.2 : ℕ)) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ))) :=
      e2.summable_iff.mpr hs1
    have hprod_mul : (∑' x : ℕ+ × ℕ+, ∑' v₁ : ℕ+, ∑' v₂ : ℕ+,
        (((v₁ : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
            ((v₂ : ℂ) ^ j / (j.factorial : ℂ))) *
          q ^ (((x.1 : ℕ) + (x.2 : ℕ)) * (v₁ : ℕ) + (x.2 : ℕ) * (v₂ : ℕ))) =
        ∑' x : ℕ+ × ℕ+ × (ℕ+ × ℕ+),
          ((((x.2.2.1 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
              ((x.2.2.2 : ℂ) ^ j / (j.factorial : ℂ))) *
            q ^ (((x.1 : ℕ) + (x.2.1 : ℕ)) * (x.2.2.1 : ℕ) +
              (x.2.1 : ℕ) * (x.2.2.2 : ℕ))) := by
      have h1 : (∑' x : ℕ+ × ℕ+, ∑' v₁ : ℕ+, ∑' v₂ : ℕ+,
          (((v₁ : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
              ((v₂ : ℂ) ^ j / (j.factorial : ℂ))) *
            q ^ (((x.1 : ℕ) + (x.2 : ℕ)) * (v₁ : ℕ) + (x.2 : ℕ) * (v₂ : ℕ))) =
          ∑' x : ℕ+ × ℕ+, ∑' v : ℕ+ × ℕ+,
            (((v.1 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
                ((v.2 : ℂ) ^ j / (j.factorial : ℂ))) *
              q ^ (((x.1 : ℕ) + (x.2 : ℕ)) * (v.1 : ℕ) + (x.2 : ℕ) * (v.2 : ℕ)) := by
        refine tsum_congr fun x ↦ ?_
        exact ((hs2.prod_factor x).tsum_prod' (hs2.prod_factor x).prod_factor).symm
      rw [h1, ← hs2.tsum_prod' hs2.prod_factor, ← Equiv.tsum_eq e2.symm
        (fun x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
          (((x.2.1 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
              ((x.2.2 : ℂ) ^ j / (j.factorial : ℂ))) *
            q ^ (((x.1.1 : ℕ) + (x.1.2 : ℕ)) * (x.2.1 : ℕ) + (x.1.2 : ℕ) * (x.2.2 : ℕ)))]
      refine tsum_congr fun y ↦ ?_
      dsimp only [Function.comp_apply, e2, Equiv.coe_fn_symm_mk]
    have heBij_eq : (∑' x : ℕ+ × ℕ+ × (ℕ+ × ℕ+),
        (Nat.choose (r + s - j) s : ℂ) *
          ((((x.2.2.1 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
              ((x.2.2.2 : ℂ) ^ j / (j.factorial : ℂ))) *
            q ^ (((x.1 : ℕ) + (x.2.1 : ℕ)) * (x.2.2.1 : ℕ) +
              (x.2.1 : ℕ) * (x.2.2.2 : ℕ)))) =
        ∑' x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+),
          (Nat.choose (r + s - j) s : ℂ) *
            ((((x.1.val.2 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
                (((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ)) ^ j / (j.factorial : ℂ))) *
              q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ))) := by
      rw [← eBij.tsum_eq]
      refine tsum_congr fun x ↦ ?_
      dsimp only [Function.comp_apply, eBij, Equiv.coe_fn_mk]
      have hle : (x.1.val.2 : ℕ) ≤ (x.1.val.1 : ℕ) :=
          Nat.le_of_lt ((PNat.coe_lt_coe _ _).mpr x.1.property)
      simp only [PNat.mk_coe, Nat.cast_sub hle]
      rw [hexp_bij x]
    rw [hprod_mul, ← tsum_mul_left]
    exact heBij_eq
  rw [Finset.sum_congr rfl heq]
  have hsum_all : ∀ j ∈ Finset.range (r + 1),
      Summable (fun x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+) ↦
        (Nat.choose (r + s - j) s : ℂ) *
          ((((x.1.val.2 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
              (((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ)) ^ j / (j.factorial : ℂ))) *
            q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)))) := by
    intro j _
    have hsj := (summable_double_v_sum_pnat (r + s - j) j hq).mul_left
      (Nat.choose (r + s - j) s : ℂ)
    refine (eBij.summable_iff.mpr hsj).congr fun x ↦ ?_
    dsimp only [Function.comp_apply, eBij, Equiv.coe_fn_mk]
    have hle : (x.1.val.2 : ℕ) ≤ (x.1.val.1 : ℕ) :=
        Nat.le_of_lt ((PNat.coe_lt_coe _ _).mpr x.1.property)
    simp only [PNat.mk_coe, Nat.cast_sub hle]
    rw [hexp_bij x]
  rw [← Summable.tsum_finsetSum hsum_all]
  refine tsum_congr fun x ↦ ?_
  have hs := sum_choose_add_sub_left r s (x.1.val.2 : ℂ) ((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ))
  have hsub_add : (x.1.val.2 : ℂ) + ((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ)) = (x.1.val.1 : ℂ) := by ring
  rw [hsub_add] at hs
  have hmul : (∑ j ∈ Finset.range (r + 1),
      (Nat.choose (r + s - j) s : ℂ) *
        ((((x.1.val.2 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
            (((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ)) ^ j / (j.factorial : ℂ))) *
          q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)))) =
      (∑ j ∈ Finset.range (r + 1),
        (Nat.choose (r + s - j) s : ℂ) *
          (((x.1.val.2 : ℂ) ^ (r + s - j) / ((r + s - j).factorial : ℂ)) *
            (((x.1.val.1 : ℂ) - (x.1.val.2 : ℂ)) ^ j / (j.factorial : ℂ)))) *
        q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, hs]

private lemma doubleGSeries_sum_choose_right (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑ j ∈ Finset.range (s + 1), (Nat.choose (r + s - j) r : ℂ) *
      doubleGSeries (r + s - j + 1) (j + 1) q) =
      ∑' x : {v : ℕ+ × ℕ+ // v.1 < v.2} × (ℕ+ × ℕ+),
        (((x.1.val.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.val.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)) := by
  let eSwap : {v : ℕ+ × ℕ+ // v.1 < v.2} × (ℕ+ × ℕ+) ≃
      {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+) :=
    { toFun x := (⟨(x.1.val.2, x.1.val.1), x.1.property⟩, (x.2.2, x.2.1))
      invFun y := (⟨(y.1.val.2, y.1.val.1), y.1.property⟩, (y.2.2, y.2.1))
      left_inv _ := rfl
      right_inv _ := rfl }
  have hL := doubleGSeries_sum_choose_left s r hq
  rw [add_comm s r] at hL
  rw [hL, ← eSwap.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  dsimp only [Function.comp_apply, eSwap, Equiv.coe_fn_mk]
  rw [add_comm ((x.2.2 : ℕ) * (x.1.val.2 : ℕ))]
  ring

private lemma diag_shuffle_rem_identity (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ+, ∑' u₁ : ℕ+, ∑' u₂ : ℕ+,
      (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((u₁ : ℕ) * (m : ℕ) + (u₂ : ℕ) * (m : ℕ))) =
      (∑' m : ℕ+, ∑' u : ℕ+,
        (u : ℂ) * (((m : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
          q ^ ((u : ℕ) * (m : ℕ))) -
      (Nat.choose (r + s) r : ℂ) * singleGSeries (r + s + 1) q := by
  have h1 : singleGSeries (r + s + 1) q =
      ∑' m : ℕ+, ∑' u : ℕ+,
        ((m : ℂ) ^ (r + s) / ((r + s).factorial : ℂ)) * q ^ ((u : ℕ) * (m : ℕ)) := by
    rw [singleGSeries_eq_tsum_pnat (r + s + 1) (Nat.succ_pos (r + s)) hq]
    have hs := summable_singleGSeries_pnat (r + s + 1) (Nat.succ_pos (r + s)) hq
    rw [← hs.tsum_prod' hs.prod_factor]
    have hsw : Summable (fun mu : ℕ+ × ℕ+ ↦
        ((mu.1 : ℂ) ^ (r + s) / ((r + s).factorial : ℂ)) * q ^ ((mu.2 : ℕ) * (mu.1 : ℕ))) := by
      refine ((Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr hs).congr fun mu ↦ ?_
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        Nat.add_sub_cancel]
    rw [← Equiv.tsum_eq (Equiv.prodComm ℕ+ ℕ+) (fun mn : ℕ+ × ℕ+ ↦
      (((mn.2 : ℂ) ^ (r + s + 1 - 1)) / (((r + s + 1 - 1).factorial : ℕ) : ℂ)) *
        q ^ ((mn.1 : ℕ) * (mn.2 : ℕ)))]
    have h_eq : (∑' x : ℕ+ × ℕ+,
        (((Equiv.prodComm ℕ+ ℕ+ x).2 : ℂ) ^ (r + s + 1 - 1) /
          (((r + s + 1 - 1).factorial : ℕ) : ℂ)) *
          q ^ (((Equiv.prodComm ℕ+ ℕ+ x).1 : ℕ) * ((Equiv.prodComm ℕ+ ℕ+ x).2 : ℕ))) =
        ∑' mu : ℕ+ × ℕ+,
          ((mu.1 : ℂ) ^ (r + s) / ((r + s).factorial : ℂ)) *
            q ^ ((mu.2 : ℕ) * (mu.1 : ℕ)) := by
      refine tsum_congr fun mu ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Nat.add_sub_cancel]
    rw [h_eq, hsw.tsum_prod' hsw.prod_factor]
  have hch := choose_mul_inv_factorial r s
  have hc_eq : ∀ m : ℕ+,
      (Nat.choose (r + s) r : ℂ) * ((m : ℂ) ^ (r + s) / ((r + s).factorial : ℂ)) =
      (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) := by
    intro m
    calc
      (Nat.choose (r + s) r : ℂ) * ((m : ℂ) ^ (r + s) / ((r + s).factorial : ℂ))
        = ((Nat.choose (r + s) r : ℂ) / ((r + s).factorial : ℂ)) * (m : ℂ) ^ (r + s) := by ring
      _ = (((r.factorial : ℕ) : ℂ)⁻¹ * ((s.factorial : ℕ) : ℂ)⁻¹) *
            ((m : ℂ) ^ r * (m : ℂ) ^ s) := by rw [hch, pow_add]
      _ = (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) := by ring
  have hcoeff_fac : ∀ m : ℕ+,
      (((m : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) =
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) := by
    intro m; push_cast; rw [pow_add]; ring
  rw [h1, ← tsum_mul_left]
  have hrem_sum : Summable (fun mu : ℕ+ × ℕ+ ↦
      (mu.2 : ℂ) * (((mu.1 : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
        q ^ ((mu.2 : ℕ) * (mu.1 : ℕ))) := summable_rem_pnat r s hq
  have hsig_sum : Summable (fun mu : ℕ+ × ℕ+ ↦
      (Nat.choose (r + s) r : ℂ) *
        (((mu.1 : ℂ) ^ (r + s) / ((r + s).factorial : ℕ) : ℂ) *
          q ^ ((mu.2 : ℕ) * (mu.1 : ℕ)))) := by
    have hs := ((Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr
      (summable_singleGSeries_pnat (r + s + 1) (Nat.succ_pos (r + s)) hq)).mul_left
      (Nat.choose (r + s) r : ℂ)
    refine hs.congr fun mu ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Nat.add_sub_cancel]
  have h_diff : ∀ m : ℕ+,
      (∑' u₁ : ℕ+, ∑' u₂ : ℕ+,
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((u₁ : ℕ) * (m : ℕ) + (u₂ : ℕ) * (m : ℕ))) =
      (∑' u : ℕ+, (u : ℂ) * (((m : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
        q ^ ((u : ℕ) * (m : ℕ))) -
      (∑' u : ℕ+, (Nat.choose (r + s) r : ℂ) *
        (((m : ℂ) ^ (r + s) / ((r + s).factorial : ℕ) : ℂ) * q ^ ((u : ℕ) * (m : ℕ)))) := by
    intro m
    let z : ℂ := q ^ (m : ℕ)
    have hm : ‖z‖ < 1 := by
      dsimp [z]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq m.pos.ne'
    have hz_pow_mul : ∀ u : ℕ+, q ^ ((u : ℕ) * (m : ℕ)) = z ^ (u : ℕ) := fun u ↦ by
      dsimp [z]; rw [← pow_mul', mul_comm]
    have hne : 1 - z ≠ 0 := by
      intro h0
      have heq : z = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one] at hm
      linarith
    have hgeom : (∑' u : ℕ+, z ^ (u : ℕ)) = z / (1 - z) := by
      have h1' : (∑' u : ℕ+, z ^ (u : ℕ)) = ∑' n : ℕ, z ^ (n + 1) := by
        rw [← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ z ^ n)]
      have h2' : (∑' n : ℕ, z ^ (n + 1)) = z * ∑' n : ℕ, z ^ n := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [pow_succ']
      rw [h1', h2', tsum_geometric_of_norm_lt_one hm, div_eq_mul_inv]
    have hlin : (∑' u : ℕ+, (u : ℂ) * z ^ (u : ℕ)) = z / (1 - z) ^ 2 := by
      have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hm).summable
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (n : ℂ) * z ^ n)]
      have h0 := hs.tsum_eq_zero_add
      simp only [Nat.cast_zero, pow_zero, zero_mul, zero_add] at h0
      rw [← h0, tsum_coe_mul_geometric_of_norm_lt_one hm]
    have hL : (∑' u₁ : ℕ+, ∑' u₂ : ℕ+,
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((u₁ : ℕ) * (m : ℕ) + (u₂ : ℕ) * (m : ℕ))) =
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
          ((∑' u : ℕ+, z ^ (u : ℕ)) * (∑' u : ℕ+, z ^ (u : ℕ))) := by
      have hprod : (∑' u₁ : ℕ+, ∑' u₂ : ℕ+, z ^ (u₁ : ℕ) * z ^ (u₂ : ℕ)) =
          (∑' u : ℕ+, z ^ (u : ℕ)) * (∑' u : ℕ+, z ^ (u : ℕ)) := by
        have hstep : ∀ u₁ : ℕ+, (∑' u₂ : ℕ+, z ^ (u₁ : ℕ) * z ^ (u₂ : ℕ)) =
            z ^ (u₁ : ℕ) * ∑' u₂ : ℕ+, z ^ (u₂ : ℕ) := fun u₁ ↦ tsum_mul_left
        simp_rw [hstep]
        exact tsum_mul_right
      rw [← hprod, ← tsum_mul_left]
      refine tsum_congr fun u₁ ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun u₂ ↦ ?_
      rw [pow_add, hz_pow_mul u₁, hz_pow_mul u₂]
    have hR1 : (∑' u : ℕ+, (u : ℂ) * (((m : ℂ) ^ (r + s)) /
        ((r.factorial * s.factorial : ℕ) : ℂ)) * q ^ ((u : ℕ) * (m : ℕ))) =
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
          (∑' u : ℕ+, (u : ℂ) * z ^ (u : ℕ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      rw [hcoeff_fac m, hz_pow_mul u]
      ring
    have hR2 : (∑' u : ℕ+, (Nat.choose (r + s) r : ℂ) *
        (((m : ℂ) ^ (r + s) / ((r + s).factorial : ℕ) : ℂ) * q ^ ((u : ℕ) * (m : ℕ)))) =
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
          (∑' u : ℕ+, z ^ (u : ℕ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      rw [← hc_eq m, hz_pow_mul u]
      ring
    rw [hL, hR1, hR2, hlin, hgeom, ← mul_sub]
    congr 1
    field_simp
    ring
  have hm_rem : Summable (fun m : ℕ+ ↦ ∑' u : ℕ+,
      (u : ℂ) * (((m : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
        q ^ ((u : ℕ) * (m : ℕ))) := hrem_sum.prod
  have hm_sig : Summable (fun m : ℕ+ ↦ ∑' u : ℕ+,
      (Nat.choose (r + s) r : ℂ) *
        (((m : ℂ) ^ (r + s) / ((r + s).factorial : ℕ) : ℂ) * q ^ ((u : ℕ) * (m : ℕ)))) :=
    hsig_sum.prod
  have hsig_inner :
      (∑' m : ℕ+, (Nat.choose (r + s) r : ℂ) * ∑' u : ℕ+,
        ((m : ℂ) ^ (r + s) / ((r + s).factorial : ℂ)) * q ^ ((u : ℕ) * (m : ℕ))) =
      ∑' m : ℕ+, ∑' u : ℕ+, (Nat.choose (r + s) r : ℂ) *
        (((m : ℂ) ^ (r + s) / ((r + s).factorial : ℕ) : ℂ) * q ^ ((u : ℕ) * (m : ℕ))) :=
    tsum_congr fun _ ↦ tsum_mul_left.symm
  rw [hsig_inner, ← hm_rem.tsum_sub hm_sig, tsum_congr h_diff]

/-- **Bachmann--Kühn shuffle identity** for the bivariate divisor generating series on $\|q\| < 1$:
$$T(X)\,T(Y) = T(X + Y, X) + T(X + Y, Y) - T(X + Y) + R_0(X + Y).$$ -/
theorem gGenSeriesX_mul_gGenSeriesY_eq_shuffle {q : ℂ} (hq : ‖q‖ < 1) :
    gGenSeriesX q * gGenSeriesY q =
      MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0]
          (gGenSeriesTwo q) +
        MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 1]
          (gGenSeriesTwo q) -
        gGenSeriesXY q + gShuffleRemSeries q := by
  ext d
  let r := d 0
  let s := d 1
  rw [map_add, map_sub, map_add,
    coeff_gGenSeriesX_mul_gGenSeriesY, coeff_subst_linear_XY_X, coeff_subst_linear_XY_Y,
    coeff_gGenSeriesXY, coeff_gShuffleRemSeries]
  simp only [coeff_gGenSeriesTwo, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  change singleGSeries (r + 1) q * singleGSeries (s + 1) q =
    (∑ j ∈ Finset.range (r + 1), (Nat.choose (r + s - j) s : ℂ) *
      doubleGSeries (r + s - j + 1) (j + 1) q) +
    (∑ j ∈ Finset.range (s + 1), (Nat.choose (r + s - j) r : ℂ) *
      doubleGSeries (r + s - j + 1) (j + 1) q) -
    (Nat.choose (r + s) r : ℂ) * singleGSeries (r + s + 1) q +
    ∑' m : ℕ+, ∑' u : ℕ+,
      (u : ℂ) * (((m : ℂ) ^ (r + s)) / ((r.factorial * s.factorial : ℕ) : ℂ)) *
        q ^ ((u : ℕ) * (m : ℕ))
  rw [doubleGSeries_sum_choose_left r s hq, doubleGSeries_sum_choose_right r s hq]
  have hs1n := summable_norm_singleGSeries_pnat r hq
  have hs2n := summable_norm_singleGSeries_pnat s hq
  have hprod_eq : singleGSeries (r + 1) q * singleGSeries (s + 1) q =
      ∑' x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+),
        (((x.1.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.2.1 : ℕ) * (x.1.1 : ℕ) + (x.2.2 : ℕ) * (x.1.2 : ℕ)) := by
    rw [singleGSeries_eq_tsum_uv hq, singleGSeries_eq_tsum_uv hq,
      tsum_mul_tsum_of_summable_norm hs1n hs2n]
    let e : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ≃ (ℕ+ × ℕ+) × (ℕ+ × ℕ+) :=
      { toFun x := ((x.2.1, x.1.1), (x.2.2, x.1.2))
        invFun y := ((y.1.2, y.2.2), (y.1.1, y.2.1))
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [pow_add]
    ring
  rw [hprod_eq]
  let eSplit :
      (({v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+)) ⊕
        ({v : ℕ+ × ℕ+ // v.1 < v.2} × (ℕ+ × ℕ+)) ⊕
          (ℕ+ × (ℕ+ × ℕ+))) ≃
        ((ℕ+ × ℕ+) × (ℕ+ × ℕ+)) :=
    { toFun
        | .inl x => (x.1.val, x.2)
        | .inr (.inl x) => (x.1.val, x.2)
        | .inr (.inr x) => ((x.1, x.1), x.2)
      invFun x :=
        if hgt : x.1.2 < x.1.1 then .inl (⟨x.1, hgt⟩, x.2)
        else if hlt : x.1.1 < x.1.2 then .inr (.inl (⟨x.1, hlt⟩, x.2))
        else .inr (.inr (x.1.1, x.2))
      left_inv x := by
        rcases x with x | x | x
        · simp [x.1.property]
        · rcases x with ⟨⟨⟨v₁, v₂⟩, hv⟩, u⟩
          have hnot : ¬ v₂ < v₁ := hv.not_gt
          simp [hnot, hv]
        · simp
      right_inv x := by
        rcases x with ⟨⟨v₁, v₂⟩, u⟩
        by_cases h1 : v₂ < v₁
        · simp [h1]
        · by_cases h2 : v₁ < v₂
          · simp [h1, h2]
          · have heq : v₁ = v₂ := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            subst heq
            simp }
  have hsumAll : Summable (fun x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      (((x.1.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.2 : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((x.2.1 : ℕ) * (x.1.1 : ℕ) + (x.2.2 : ℕ) * (x.1.2 : ℕ))) :=
    ((Equiv.prodComm (ℕ+ × ℕ+) (ℕ+ × ℕ+)).summable_iff).mpr (summable_double_swap_pnat r s hq)
  let F :
      (({v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+)) ⊕
        ({v : ℕ+ × ℕ+ // v.1 < v.2} × (ℕ+ × ℕ+)) ⊕
          (ℕ+ × (ℕ+ × ℕ+))) → ℂ :=
    fun c ↦
      (((eSplit c).1.1 : ℂ) ^ r / (r.factorial : ℂ) *
        ((eSplit c).1.2 : ℂ) ^ s / (s.factorial : ℂ)) *
        q ^ (((eSplit c).2.1 : ℕ) * ((eSplit c).1.1 : ℕ) +
          ((eSplit c).2.2 : ℕ) * ((eSplit c).1.2 : ℕ))
  have hsumSplit : Summable F :=
    (eSplit.summable_iff.mpr hsumAll).congr fun c ↦ by
      dsimp only [Function.comp_apply, F]
      ring
  have hsplit_eq : (∑' x : (ℕ+ × ℕ+) × (ℕ+ × ℕ+),
      (((x.1.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.2 : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((x.2.1 : ℕ) * (x.1.1 : ℕ) + (x.2.2 : ℕ) * (x.1.2 : ℕ))) = ∑' c, F c := by
    rw [← eSplit.tsum_eq]
    refine tsum_congr fun c ↦ ?_
    dsimp only [Function.comp_apply, F]
    ring
  have hsumInr : Summable (fun x ↦ F (.inr x)) := hsumSplit.comp_injective Sum.inr_injective
  rw [hsplit_eq, Summable.tsum_sum (hsumSplit.comp_injective Sum.inl_injective) hsumInr]
  rw [Summable.tsum_sum (hsumInr.comp_injective Sum.inl_injective)
    (hsumInr.comp_injective Sum.inr_injective)]
  have hds : Summable (fun x : ℕ+ × (ℕ+ × ℕ+) ↦
      (((x.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1 : ℂ) ^ s / (s.factorial : ℂ))) *
        q ^ ((x.2.1 : ℕ) * (x.1 : ℕ) + (x.2.2 : ℕ) * (x.1 : ℕ))) := by
    refine (hsumInr.comp_injective Sum.inr_injective).congr fun x ↦ ?_
    dsimp only [Function.comp_apply, F, eSplit, Equiv.coe_fn_mk]
    ring
  have hinr_eq : (∑' x : ℕ+ × (ℕ+ × ℕ+), F (.inr (.inr x))) =
      (∑' m : ℕ+, ∑' u₁ : ℕ+, ∑' u₂ : ℕ+,
        (((m : ℂ) ^ r / (r.factorial : ℂ)) * ((m : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((u₁ : ℕ) * (m : ℕ) + (u₂ : ℕ) * (m : ℕ))) := by
    have hF : (∑' x : ℕ+ × (ℕ+ × ℕ+), F (.inr (.inr x))) =
        ∑' x : ℕ+ × (ℕ+ × ℕ+),
          (((x.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1 : ℂ) ^ s / (s.factorial : ℂ))) *
            q ^ ((x.2.1 : ℕ) * (x.1 : ℕ) + (x.2.2 : ℕ) * (x.1 : ℕ)) :=
      tsum_congr fun x ↦ by dsimp only [F, eSplit, Equiv.coe_fn_mk]; ring
    rw [hF, hds.tsum_prod' hds.prod_factor]
    refine tsum_congr fun m ↦ ?_
    have hdm := hds.prod_factor m
    exact hdm.tsum_prod' hdm.prod_factor
  rw [hinr_eq, diag_shuffle_rem_identity r s hq]
  have hA : (∑' x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+), F (.inl x)) =
      ∑' x : {v : ℕ+ × ℕ+ // v.2 < v.1} × (ℕ+ × ℕ+),
        (((x.1.val.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.val.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)) :=
    tsum_congr fun x ↦ by dsimp only [F, eSplit, Equiv.coe_fn_mk]; ring
  have hB : (∑' x : {v : ℕ+ × ℕ+ // v.1 < v.2} × (ℕ+ × ℕ+), F (.inr (.inl x))) =
      ∑' x : {v : ℕ+ × ℕ+ // v.1 < v.2} × (ℕ+ × ℕ+),
        (((x.1.val.1 : ℂ) ^ r / (r.factorial : ℂ)) * ((x.1.val.2 : ℂ) ^ s / (s.factorial : ℂ))) *
          q ^ ((x.2.1 : ℕ) * (x.1.val.1 : ℕ) + (x.2.2 : ℕ) * (x.1.val.2 : ℕ)) :=
    tsum_congr fun x ↦ by dsimp only [F, eSplit, Equiv.coe_fn_mk]; ring
  rw [hA, hB]
  ring

end GeneratingSeriesIdentities

end PaperLib.MultipleEisenstein
