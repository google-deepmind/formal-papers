module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Bonami--Gross Hypercontractivity, Khintchine--Kahane Inequalities, and Rademacher Type and Cotype

Building on `PaperLib.Analysis.BanachLocalTheory.Khintchine`, this module establishes:

1. **Two-point Bonami--Gross norm hypercontractivity** and the **even-moment vector
   Khintchine--Kahane inequality** `R_{2m}(y) ≤ √(2m - 1) * R_2(y)` in arbitrary real seminormed
   spaces.
2. **Sharp Latała--Oleszkiewicz `L^1`--`L^2` Khintchine--Kahane inequality**
   `(1 / √2) * R_2(y) ≤ R_1(y)` via hypercontractive Fourier-level estimates for the Boolean noise
   operator, together with the `(1 / √3) * R_2(y) ≤ R_1(y)` bound, the full `L^p`--`L^2` vector
   Khintchine--Kahane equivalence, and its `Fin 2 → ℝ` sharpness witness.
3. **Universal two-sided scalar `L^p` Khintchine inequalities** over `ℝ` or `ℂ` (`[RCLike 𝕜]`).
4. **Rademacher type and cotype** (`HasRademacherType`, `HasRademacherCotype`), exponent
   monotonicity, linear isometry and continuous linear equivalence stability, type-to-dual-cotype
   duality, and Kwapień's `(2, 2)` parallelogram characterization of inner product spaces.

## Main definitions

- `PaperLib.BanachLocalTheory.khintchineLowerConst`,
  `PaperLib.BanachLocalTheory.khintchineUpperConst`: universal two-sided Khintchine--Kahane
  constants.
- `PaperLib.BanachLocalTheory.HasRademacherType`,
  `PaperLib.BanachLocalTheory.HasRademacherCotype`: existential Rademacher type and cotype
  predicates wrapping `TauCeti.HasType` and `TauCeti.HasCotype`.

## Main results

- `PaperLib.BanachLocalTheory.bonami_two_point_norm_pow_two_mul_le`,
  `PaperLib.BanachLocalTheory.rademacherMoment_two_mul_le`,
  `PaperLib.BanachLocalTheory.rademacherMoment_four_le`: two-point Bonami--Gross norm inequality
  and even-moment vector Khintchine--Kahane inequality.
- `PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one`,
  `one_div_sqrt_three_mul_rademacherSecondMoment_le_rademacherMoment_one`,
  `PaperLib.BanachLocalTheory.kahane_rademacherMoment_bounds`: sharp Latała--Oleszkiewicz
  `L^1`--`L^2` bound and full vector-valued `L^p`--`L^2` Khintchine--Kahane equivalence.
- `PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one`,
  `PaperLib.BanachLocalTheory.one_div_sqrt_three_mul_norm_toLp_two_le_rademacherMoment_one`,
  `PaperLib.BanachLocalTheory.khintchine_scalar_bounds`,
  `PaperLib.BanachLocalTheory.khintchine_rademacher_lpEquivalence`: universal two-sided scalar
  `L^p` Khintchine bounds over `[RCLike 𝕜]`.
- `PaperLib.BanachLocalTheory.rademacherMoment_one_fin_two_ones`,
  `PaperLib.BanachLocalTheory.khintchine_sharpness_fin_two`: sharpness witnesses on `Fin 2 → ℝ`
  attaining `R_1(![1, 1]) = (1 / √2) * R_2(![1, 1])`.
- `PaperLib.BanachLocalTheory.HasRademacherType.mono_exponent`,
  `PaperLib.BanachLocalTheory.HasRademacherCotype.mono_exponent`,
  `PaperLib.BanachLocalTheory.HasRademacherType.strongDual_cotype`,
  `PaperLib.BanachLocalTheory.hilbertSpace_typeTwo_cotypeTwo_parallelogram`: exponent
  monotonicity, type-to-dual-cotype duality, and Kwapień's inner-product space characterization.

## References

- A. Bonami, *Étude des coefficients de Fourier des fonctions de $L^p(G)$*, Ann. Inst. Fourier
  **20** (1970), 335–402, DOI `10.5802/aif.357`.
- S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. **44** (1972), 583–595, DOI `10.4064/sm-44-6-583-595`.
- B. Maurey and G. Pisier, *Séries de variables aléatoires vectorielles indépendantes et propriétés
  géométriques des espaces de Banach*, Studia Math. **58** (1976), 45–90,
  DOI `10.4064/sm-58-1-45-90`.
- S. Szarek, *On the best constants in the Khinchin inequality*, Studia Math. **58** (1976),
  197–208, DOI `10.4064/sm-58-2-197-208`.
- U. Haagerup, *The best constants in the Khintchine inequality*, Studia Math. **70** (1981),
  231–283, DOI `10.4064/sm-70-3-231-283`.
- M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  DOI `10.1007/978-3-642-20212-4`.
- P. Wojtaszczyk, *Banach Spaces for Analysts*, Cambridge University Press, 1991,
  DOI `10.1017/cbo9780511608735`.
- J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511526138`.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Springer, 2016,
  DOI `10.1007/978-3-319-48520-1`.
- R. Latała and K. Oleszkiewicz, *On the best constant in the Khinchin--Kahane inequality*,
  Studia Math. **109** (1994), 101–104, DOI `10.4064/sm-109-1-101-104`.
* Jan Lang, Ales Nekvinda, *Embeddings between Lorenz sequence spaces are strictly singular*,
  arXiv:2104.00471 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace PaperLib.BanachLocalTheory

open TauCeti

private lemma expect_add_div_two {α : Type*} [Fintype α] (f g : α → ℝ) :
    ((𝔼 a, f a) + (𝔼 a, g a)) / 2 = 𝔼 a, (f a + g a) / 2 := by
  simp_rw [Fintype.expect_eq_sum_div_card, ← add_div, div_div, mul_comm _ (2 : ℝ), ← div_div,
    ← sum_add_distrib, ← sum_div]

private lemma choose_two_mul_le_pow_mul_choose {m : ℕ} (hm : 1 ≤ m) :
    ∀ {k : ℕ}, k ≤ m → (2 * m).choose (2 * k) ≤ (2 * m - 1) ^ k * m.choose k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := choose_two_mul_le_pow_mul_choose hm (Nat.le_of_succ_le hk)
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 * k + 2) * (2 * k + 1))
    have h1 := Nat.choose_succ_right_eq (2 * m) (2 * k + 1)
    have h2 := Nat.choose_succ_right_eq (2 * m) (2 * k)
    have h3 := Nat.choose_succ_right_eq m k
    have hlhs : (2 * m).choose (2 * (k + 1)) * ((2 * k + 2) * (2 * k + 1)) =
        (2 * m).choose (2 * k) * (2 * (m - k) * (2 * m - (2 * k + 1))) := by
      calc (2 * m).choose (2 * (k + 1)) * ((2 * k + 2) * (2 * k + 1))
          = ((2 * m).choose (2 * k + 1 + 1) * (2 * k + 1 + 1)) * (2 * k + 1) := by ring_nf
        _ = ((2 * m).choose (2 * k + 1) * (2 * k + 1)) * (2 * m - (2 * k + 1)) := by rw [h1]; ring
        _ = (2 * m).choose (2 * k) * (2 * (m - k) * (2 * m - (2 * k + 1))) := by
            rw [h2, show 2 * m - 2 * k = 2 * (m - k) by omega, mul_assoc]
    have hrhs : (2 * m - 1) ^ (k + 1) * m.choose (k + 1) * ((2 * k + 2) * (2 * k + 1)) =
        ((2 * m - 1) ^ k * m.choose k) * (2 * (m - k) * ((2 * m - 1) * (2 * k + 1))) := by
      calc (2 * m - 1) ^ (k + 1) * m.choose (k + 1) * ((2 * k + 2) * (2 * k + 1))
          = (2 * m - 1) ^ k * (2 * m - 1) * (m.choose (k + 1) * (k + 1)) *
              (2 * (2 * k + 1)) := by rw [pow_succ]; ring
        _ = ((2 * m - 1) ^ k * m.choose k) * (2 * (m - k) * ((2 * m - 1) * (2 * k + 1))) := by
            rw [h3]; ring
    have hrem : 2 * m - (2 * k + 1) ≤ (2 * m - 1) * (2 * k + 1) :=
      (by omega : 2 * m - (2 * k + 1) ≤ 2 * m - 1).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul ih (Nat.mul_le_mul_left _ hrem)

private lemma two_point_lp_expect_le {α : Type*} [Fintype α] [Nonempty α]
    {p : ℝ} (hp : 1 ≤ p) (u v : α → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    (((𝔼 a, u a) ^ p + (𝔼 a, v a) ^ p) / 2) ^ (1 / p) ≤
      𝔼 a, ((u a ^ p + v a ^ p) / 2) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let mFun : ℝ × ℝ → ℝ := fun z ↦ ((z.1 ^ p + z.2 ^ p) / 2) ^ (1 / p)
  let pred : ℝ × ℝ → Prop := fun z ↦ 0 ≤ z.1 ∧ 0 ≤ z.2
  have hadd : ∀ x y : ℝ × ℝ, pred x → pred y → mFun (x + y) ≤ mFun x + mFun y := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩
    let f : Bool → ℝ := fun b ↦ if b then a₁ else b₁
    let g : Bool → ℝ := fun b ↦ if b then a₂ else b₂
    have hf : ∀ b ∈ (univ : Finset Bool), 0 ≤ f b := by rintro (_ | _) _ <;> assumption
    have hg : ∀ b ∈ (univ : Finset Bool), 0 ≤ g b := by rintro (_ | _) _ <;> assumption
    have hmink := Real.Lp_add_le_of_nonneg (s := univ) hp hf hg
    simp only [f, g, Fintype.sum_bool] at hmink
    have hscale (t : ℝ) (ht : 0 ≤ t) :
        (t / 2) ^ (1 / p) = (2 : ℝ) ^ (-(1 / p)) * t ^ (1 / p) := by
      rw [div_eq_inv_mul, Real.mul_rpow (by positivity) ht,
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    dsimp [mFun]
    rw [hscale _ (by positivity), hscale _ (by positivity), hscale _ (by positivity), ← mul_add]
    exact mul_le_mul_of_nonneg_left hmink (by positivity)
  have hp_add : ∀ x y : ℝ × ℝ, pred x → pred y → pred (x + y) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩
    exact ⟨add_nonneg ha₁ ha₂, add_nonneg hb₁ hb₂⟩
  have hdiv : ∀ (k : ℕ) (z : ℝ × ℝ), pred z →
      mFun ((k : ℚ≥0)⁻¹ • z) = (k : ℚ≥0)⁻¹ • mFun z := by
    rintro k ⟨a, b⟩ ⟨ha, hb⟩
    set c : ℝ := ((k : ℚ≥0)⁻¹ : ℝ)
    have hc : 0 ≤ c := by positivity
    have hp1 : (k : ℚ≥0)⁻¹ • (a, b) = (c * a, c * b) := by ext <;> simp [c, NNRat.smul_def]
    have hp2 (t : ℝ) : (k : ℚ≥0)⁻¹ • t = c * t := by simp [c, NNRat.smul_def]
    rw [hp1, hp2]; dsimp [mFun]
    rw [Real.mul_rpow hc ha, Real.mul_rpow hc hb, ← mul_add, mul_div_assoc,
      Real.mul_rpow (Real.rpow_nonneg hc _) (by positivity),
      ← Real.rpow_mul hc, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hsub := le_expect_nonempty_of_subadditive_on_pred (s := (univ : Finset α))
    (f := fun a ↦ (u a, v a)) hadd hp_add hdiv univ_nonempty fun a _ ↦ ⟨hu a, hv a⟩
  have hexp_pair : (𝔼 a : α, (u a, v a)) = (𝔼 a, u a, 𝔼 a, v a) := by
    ext <;> simp [Finset.expect, Prod.fst_sum, Prod.snd_sum]
  rwa [hexp_pair] at hsub

/-! ### Bonami--Gross hypercontractivity and vector Khintchine--Kahane -/

section KahaneVector

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two-point Bonami--Gross norm inequality.** In any real seminormed space `E`, for every
integer `m ≥ 1` and `r_m = 1 / √(2m - 1)`,
`(((‖x + r_m • y‖^(2m) + ‖x - r_m • y‖^(2m)) / 2)^(1 / m)) ≤ (‖x + y‖^2 + ‖x - y‖^2) / 2`. -/
theorem bonami_two_point_norm_pow_two_mul_le {m : ℕ} (hm : 1 ≤ m) (x y : E) :
    (((‖x + (1 / √(2 * (m : ℝ) - 1)) • y‖ ^ (2 * m) +
        ‖x - (1 / √(2 * (m : ℝ) - 1)) • y‖ ^ (2 * m)) / 2) ^ (1 / (m : ℝ))) ≤
      (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hmR
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hsqrt_ge : (1 : ℝ) ≤ √(2 * (m : ℝ) - 1) := Real.one_le_sqrt.2 (by linarith)
  have hsqrt_pos : (0 : ℝ) < √(2 * (m : ℝ) - 1) := zero_lt_one.trans_le hsqrt_ge
  set r : ℝ := 1 / √(2 * (m : ℝ) - 1)
  have hr_pos : 0 < r := div_pos one_pos hsqrt_pos
  have hr_le : r ≤ 1 := (div_le_one hsqrt_pos).2 hsqrt_ge
  set u : ℝ := ‖x + y‖; set w : ℝ := ‖x - y‖
  set a : ℝ := (u + w) / 2; set b : ℝ := (u - w) / 2
  have hc1 : 0 ≤ (1 + r) / 2 := by linarith
  have hc2 : 0 ≤ (1 - r) / 2 := by linarith
  have hdecomp (s : ℝ) : x + s • y = ((1 + s) / 2) • (x + y) + ((1 - s) / 2) • (x - y) := by
    calc x + s • y
        = (((1 + s) / 2) + ((1 - s) / 2)) • x + (((1 + s) / 2) - ((1 - s) / 2)) • y := by
          have h1 : (1 + s) / 2 + (1 - s) / 2 = 1 := by ring
          have h2 : (1 + s) / 2 - (1 - s) / 2 = s := by ring
          rw [h1, h2, one_smul]
      _ = ((1 + s) / 2) • (x + y) + ((1 - s) / 2) • (x - y) := by
          rw [add_smul, sub_smul, smul_add, smul_sub]; abel
  have hnorm_plus : ‖x + r • y‖ ≤ a + r * b := by
    calc ‖x + r • y‖
        ≤ ‖((1 + r) / 2) • (x + y)‖ + ‖((1 - r) / 2) • (x - y)‖ := hdecomp r ▸ norm_add_le _ _
      _ = a + r * b := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2]
          dsimp [a, b, u, w]; ring
  have hnorm_minus : ‖x - r • y‖ ≤ a - r * b := by
    have hm_eq : x - r • y = x + (-r) • y := by rw [neg_smul, sub_eq_add_neg]
    calc ‖x - r • y‖
        ≤ ‖((1 + -r) / 2) • (x + y)‖ + ‖((1 - -r) / 2) • (x - y)‖ := by
          rw [hm_eq, hdecomp (-r)]; exact norm_add_le _ _
      _ = a - r * b := by
          have hc1' : 0 ≤ (1 + -r) / 2 := by linarith
          have hc2' : 0 ≤ (1 - -r) / 2 := by linarith
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1', Real.norm_of_nonneg hc2']
          dsimp [a, b, u, w]; ring
  have hpow_le : (‖x + r • y‖ ^ (2 * m) + ‖x - r • y‖ ^ (2 * m)) / 2 ≤
      ((u ^ 2 + w ^ 2) / 2) ^ m := by
    calc (‖x + r • y‖ ^ (2 * m) + ‖x - r • y‖ ^ (2 * m)) / 2
        ≤ ((a + r * b) ^ (2 * m) + (a - r * b) ^ (2 * m)) / 2 := by gcongr
      _ = ∑ k ∈ range (m + 1),
            ((2 * m).choose (2 * k) : ℝ) * a ^ (2 * (m - k)) * (r * b) ^ (2 * k) :=
          add_pow_two_mul_add_sub_pow_two_mul a (r * b) m
      _ ≤ ∑ k ∈ range (m + 1), (b ^ 2) ^ k * (a ^ 2) ^ (m - k) * (m.choose k : ℝ) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hch_nat := choose_two_mul_le_pow_mul_choose hm (Nat.lt_succ_iff.1 (mem_range.1 hk))
          have hch : ((2 * m).choose (2 * k) : ℝ) ≤ (2 * (m : ℝ) - 1) ^ k * (m.choose k : ℝ) := by
            have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
            rw [← hsub]; exact_mod_cast hch_nat
          have hr2 : r ^ (2 * k) = ((2 * (m : ℝ) - 1) ^ k)⁻¹ := by
            rw [pow_mul, ← inv_pow]; congr 1; dsimp [r]
            rw [div_pow, one_pow, Real.sq_sqrt h2m1_pos.le, one_div]
          have hpow_pos : (0 : ℝ) < (2 * (m : ℝ) - 1) ^ k := pow_pos h2m1_pos k
          have hcoeff : ((2 * m).choose (2 * k) : ℝ) * r ^ (2 * k) ≤ (m.choose k : ℝ) := by
            rw [hr2]
            calc ((2 * m).choose (2 * k) : ℝ) * ((2 * (m : ℝ) - 1) ^ k)⁻¹
                ≤ ((2 * (m : ℝ) - 1) ^ k * (m.choose k : ℝ)) * ((2 * (m : ℝ) - 1) ^ k)⁻¹ :=
                  mul_le_mul_of_nonneg_right hch (inv_nonneg.2 hpow_pos.le)
              _ = (m.choose k : ℝ) := by
                  rw [mul_comm ((2 * (m : ℝ) - 1) ^ k), mul_inv_cancel_right₀ hpow_pos.ne']
          calc ((2 * m).choose (2 * k) : ℝ) * a ^ (2 * (m - k)) * (r * b) ^ (2 * k)
              = (((2 * m).choose (2 * k) : ℝ) * r ^ (2 * k)) *
                  ((b ^ 2) ^ k * (a ^ 2) ^ (m - k)) := by rw [mul_pow, pow_mul b, pow_mul a]; ring
            _ ≤ (b ^ 2) ^ k * (a ^ 2) ^ (m - k) * (m.choose k : ℝ) := by
                nlinarith [mul_le_mul_of_nonneg_right hcoeff
                  (by positivity : 0 ≤ (b ^ 2) ^ k * (a ^ 2) ^ (m - k))]
      _ = ((u ^ 2 + w ^ 2) / 2) ^ m := by
          rw [← add_pow (b ^ 2) (a ^ 2) m]; congr 1; dsimp [a, b]; ring
  refine (Real.rpow_le_rpow_iff (by positivity) (by positivity) hm0).1 ?_
  rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one,
    Real.rpow_natCast]

private lemma bonami_shift_induction {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∀ (x₀ : E) (z : Fin n → E),
      ((𝔼 ε : Fin n → ℤˣ,
          ‖x₀ + ∑ i, ε i • ((1 / √(2 * (m : ℝ) - 1)) • z i)‖ ^ (2 * m)) ^ (1 / (m : ℝ))) ≤
        𝔼 ε : Fin n → ℤˣ, ‖x₀ + ∑ i, ε i • z i‖ ^ 2 := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hmR
  induction n with
  | zero =>
    intro x₀ z
    simp only [univ_unique, expect_singleton, Fin.sum_univ_zero, add_zero]
    rw [pow_mul, ← Real.rpow_natCast (‖x₀‖ ^ 2) m, ← Real.rpow_mul (sq_nonneg _),
      mul_one_div_cancel hm0.ne', Real.rpow_one]
  | succ n ih =>
    intro x₀ z
    set r : ℝ := 1 / √(2 * (m : ℝ) - 1)
    set z' : Fin n → E := fun i ↦ z i.succ
    set A₁ := (𝔼 ε : Fin n → ℤˣ, ‖(x₀ + r • z 0) + ∑ i, ε i • (r • z' i)‖ ^ (2 * m)) ^
      (1 / (m : ℝ))
    set A₂ := (𝔼 ε : Fin n → ℤˣ, ‖(x₀ - r • z 0) + ∑ i, ε i • (r • z' i)‖ ^ (2 * m)) ^
      (1 / (m : ℝ))
    have hsplit1 : (𝔼 ω : Fin (n + 1) → ℤˣ, ‖x₀ + ∑ i, ω i • (r • z i)‖ ^ (2 * m)) =
        (A₁ ^ (m : ℝ) + A₂ ^ (m : ℝ)) / 2 := by
      have hA₁ : A₁ ^ (m : ℝ) =
          𝔼 ε : Fin n → ℤˣ, ‖(x₀ + r • z 0) + ∑ i, ε i • (r • z' i)‖ ^ (2 * m) := by
        dsimp [A₁]
        rw [← Real.rpow_mul (expect_nonneg fun _ _ ↦ by positivity), one_div_mul_cancel hm0.ne',
          Real.rpow_one]
      have hA₂ : A₂ ^ (m : ℝ) =
          𝔼 ε : Fin n → ℤˣ, ‖(x₀ - r • z 0) + ∑ i, ε i • (r • z' i)‖ ^ (2 * m) := by
        dsimp [A₂]
        rw [← Real.rpow_mul (expect_nonneg fun _ _ ↦ by positivity), one_div_mul_cancel hm0.ne',
          Real.rpow_one]
      rw [hA₁, hA₂, expect_add_div_two,
        expect_fin_succ_units (fun i ↦ r • z i) (fun s ↦ ‖x₀ + s‖ ^ (2 * m))]
      refine expect_congr rfl fun ε _ ↦ ?_
      congr 2
      · congr 2; abel
      · congr 2; abel
    set u : (Fin n → ℤˣ) → ℝ := fun ε ↦ ‖(x₀ + ∑ i, ε i • z' i) + r • z 0‖ ^ 2
    set v : (Fin n → ℤˣ) → ℝ := fun ε ↦ ‖(x₀ + ∑ i, ε i • z' i) - r • z 0‖ ^ 2
    have ih₁ : A₁ ≤ 𝔼 ε, u ε := (ih (x₀ + r • z 0) z').trans_eq
      (expect_congr rfl fun ε _ ↦ by dsimp [u]; congr 2; abel)
    have ih₂ : A₂ ≤ 𝔼 ε, v ε := (ih (x₀ - r • z 0) z').trans_eq
      (expect_congr rfl fun ε _ ↦ by dsimp [v]; congr 2; abel)
    have hsplit2 : (𝔼 ω : Fin (n + 1) → ℤˣ, ‖x₀ + ∑ i, ω i • z i‖ ^ 2) =
        𝔼 ε : Fin n → ℤˣ,
          (‖(x₀ + ∑ i, ε i • z' i) + z 0‖ ^ 2 + ‖(x₀ + ∑ i, ε i • z' i) - z 0‖ ^ 2) / 2 := by
      rw [expect_fin_succ_units z (fun s ↦ ‖x₀ + s‖ ^ 2)]
      refine expect_congr rfl fun ε _ ↦ ?_
      congr 2
      · congr 2; abel
      · congr 2; abel
    rw [hsplit1, hsplit2]
    calc ((A₁ ^ (m : ℝ) + A₂ ^ (m : ℝ)) / 2) ^ (1 / (m : ℝ))
        ≤ (((𝔼 ε, u ε) ^ (m : ℝ) + (𝔼 ε, v ε) ^ (m : ℝ)) / 2) ^ (1 / (m : ℝ)) := by gcongr
      _ ≤ 𝔼 ε, ((u ε ^ (m : ℝ) + v ε ^ (m : ℝ)) / 2) ^ (1 / (m : ℝ)) :=
          two_point_lp_expect_le hmR u v (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      _ ≤ 𝔼 ε : Fin n → ℤˣ, (‖(x₀ + ∑ i, ε i • z' i) + z 0‖ ^ 2 +
            ‖(x₀ + ∑ i, ε i • z' i) - z 0‖ ^ 2) / 2 := by
          refine expect_le_expect fun ε _ ↦ ?_
          dsimp [u, v]
          rw [Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, ← pow_mul]
          exact bonami_two_point_norm_pow_two_mul_le hm (x₀ + ∑ i, ε i • z' i) (z 0)

/-- **Even-moment vector Khintchine--Kahane inequality.** For every integer `m ≥ 1` and every
finite family `y : ι → E` in a real seminormed space,
`rademacherMomentKhintchine (2 * m) y ≤ √(2m - 1) * rademacherSecondMoment y`. -/
theorem rademacherMoment_two_mul_le {m : ℕ} (hm : 1 ≤ m) (y : ι → E) :
    rademacherMomentKhintchine (2 * (m : ℝ)) y ≤ √(2 * (m : ℝ) - 1) * rademacherSecondMoment y := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hmR
  set s : ℝ := √(2 * (m : ℝ) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith)
  let e := Fintype.equivFin ι
  set y' : Fin (Fintype.card ι) → E := y ∘ e.symm
  have hshift := bonami_shift_induction hm (Fintype.card ι) 0 (fun i ↦ s • y' i)
  have hcancel (i : Fin (Fintype.card ι)) :
      (1 / √(2 * (m : ℝ) - 1)) • (s • y' i) = y' i := by
    change (1 / s) • (s • y' i) = y' i
    rw [smul_smul, one_div_mul_cancel hs_pos.ne', one_smul]
  simp only [zero_add, hcancel] at hshift
  have hlhs : ((𝔼 ε : Fin (Fintype.card ι) → ℤˣ, ‖∑ i, ε i • y' i‖ ^ (2 * m)) ^ (1 / (m : ℝ))) =
      rademacherMomentKhintchine (2 * (m : ℝ)) y ^ 2 := by
    rw [← rademacherMoment_comp_equiv_khintchine (2 * (m : ℝ)) e.symm y,
      rademacherMoment_def_khintchine, ← Real.rpow_two,
      ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp : (2 * (m : ℝ))⁻¹ * (2 : ℝ) = 1 / (m : ℝ) := by field_simp [hm0.ne']
    have hpow (ε : Fin (Fintype.card ι) → ℤˣ) :
        ‖∑ i, ε i • y' i‖ ^ (2 * (m : ℝ)) = ‖∑ i, ε i • y' i‖ ^ (2 * m) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, Real.rpow_natCast]
    rw [hexp]
    congr 1
    exact expect_congr rfl fun ε _ ↦ (hpow ε).symm
  have hrhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ, ‖∑ i, ε i • (s • y' i)‖ ^ 2) =
      (s * rademacherSecondMoment y) ^ 2 := by
    rw [← rademacherSecondMoment_sq (fun i ↦ s • y' i), rademacherSecondMoment_smul s y',
      Real.norm_of_nonneg hs_pos.le, rademacherSecondMoment_comp_equiv e.symm y]
  rw [hlhs, hrhs] at hshift
  exact (sq_le_sq₀ (rademacherMoment_nonneg_khintchine _ _)
    (mul_nonneg hs_pos.le (rademacherSecondMoment_nonneg y))).1 hshift

/-- **Fourth-moment vector Khintchine--Kahane inequality.** Every finite family `y` in a real
seminormed space satisfies `rademacherMomentKhintchine 4 y ≤ √3 * rademacherSecondMoment y`. -/
theorem rademacherMoment_four_le (y : ι → E) :
    rademacherMomentKhintchine 4 y ≤ √3 * rademacherSecondMoment y := by
  have h := rademacherMoment_two_mul_le (m := 2) (by decide) y
  norm_num at h
  exact h

/-! ### Latała--Oleszkiewicz `L^1`--`L^2` noise-operator proof (`R_2 ≤ √2 R_1 ≤ √3 R_1`) -/

private def noiseOp {n : ℕ} (r : ℝ) (f : (Fin n → ℤˣ) → ℝ) (ε : Fin n → ℤˣ) : ℝ :=
  ∑ η : Fin n → ℤˣ, (∏ i : Fin n, ((1 + r * (η i : ℝ)) / 2)) * f (ε * η)

private lemma noiseOp_zero {r : ℝ} (f : (Fin 0 → ℤˣ) → ℝ) (ε : Fin 0 → ℤˣ) :
    noiseOp r f ε = f ε := by
  rw [noiseOp, univ_unique, sum_singleton, Fin.prod_univ_zero, one_mul]
  exact congrArg f (Subsingleton.elim _ _)

private lemma noiseOp_succ (r : ℝ) {n : ℕ} (f : (Fin (n + 1) → ℤˣ) → ℝ)
    (δ : ℤˣ) (ε : Fin n → ℤˣ) :
    noiseOp r f (Fin.cons δ ε) =
      noiseOp r (fun ω ↦ (f (Fin.cons 1 ω) + f (Fin.cons (-1) ω)) / 2) ε +
        (δ : ℝ) * r * noiseOp r (fun ω ↦ (f (Fin.cons 1 ω) - f (Fin.cons (-1) ω)) / 2) ε := by
  let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv fun _ ↦ ℤˣ
  unfold noiseOp
  rw [← e.sum_comp, ← univ_product_univ, sum_product_right, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [univ_units_int, sum_pair (by decide)]
  have hprod (u : ℤˣ) : (∏ i : Fin (n + 1), ((1 + r * (e (u, η) i : ℝ)) / 2)) =
      ((1 + r * (u : ℝ)) / 2) * ∏ i : Fin n, ((1 + r * (η i : ℝ)) / 2) :=
    Fin.prod_univ_succ _
  have hmul_cons (u : ℤˣ) : Fin.cons δ ε * e (u, η) = Fin.cons (δ * u) (ε * η) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  rw [hprod 1, hprod (-1), hmul_cons 1, hmul_cons (-1)]
  rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num <;> ring

private lemma expect_noiseOp_sq_le_basic {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∀ h : (Fin n → ℤˣ) → ℝ,
      (𝔼 ε : Fin n → ℤˣ, noiseOp r h ε ^ 2) ≤
        (1 - r ^ 2) * (𝔼 ε, h ε) ^ 2 + r ^ 2 * 𝔼 ε, h ε ^ 2 := by
  induction n with
  | zero =>
    intro h
    simp only [univ_unique, expect_singleton, noiseOp_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    intro h
    set a : (Fin n → ℤˣ) → ℝ := fun ω ↦ (h (Fin.cons 1 ω) + h (Fin.cons (-1) ω)) / 2
    set b : (Fin n → ℤˣ) → ℝ := fun ω ↦ (h (Fin.cons 1 ω) - h (Fin.cons (-1) ω)) / 2
    have hlhs : (𝔼 ω : Fin (n + 1) → ℤˣ, noiseOp r h ω ^ 2) =
        (𝔼 ε, noiseOp r a ε ^ 2) + r ^ 2 * (𝔼 ε, noiseOp r b ε ^ 2) := by
      rw [expect_fin_cons]
      have hstep (ε : Fin n → ℤˣ) :
          (noiseOp r h (Fin.cons 1 ε) ^ 2 + noiseOp r h (Fin.cons (-1) ε) ^ 2) / 2 =
            noiseOp r a ε ^ 2 + r ^ 2 * noiseOp r b ε ^ 2 := by
        rw [noiseOp_succ, noiseOp_succ]; norm_num; ring
      simp_rw [hstep, expect_add_distrib, ← mul_expect]
    have hexp_a : (𝔼 ε, a ε) = 𝔼 ω, h ω := (expect_fin_cons h).symm
    have hexp_sq : (𝔼 ε, a ε ^ 2) + (𝔼 ε, b ε ^ 2) = 𝔼 ω, h ω ^ 2 := by
      rw [← expect_add_distrib, expect_fin_cons]
      exact expect_congr rfl fun ε _ ↦ by dsimp [a, b]; ring
    have hcs : (𝔼 ε, b ε) ^ 2 ≤ 𝔼 ε, b ε ^ 2 := by
      simpa using expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → ℤˣ)) b fun _ ↦ (1 : ℝ)
    have hr2_le : 0 ≤ 1 - r ^ 2 := by nlinarith
    have ih_a := ih a; have ih_b := ih b
    rw [hlhs, ← hexp_a, ← hexp_sq]
    nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left hcs hr2_le]

private lemma expect_noiseOp_sq_le_refined {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∀ f : (Fin n → ℤˣ) → ℝ,
      (𝔼 ε : Fin n → ℤˣ, noiseOp r f ε ^ 2) ≤
        (1 - r ^ 4) * (𝔼 ε, f ε) ^ 2 +
          (r ^ 2 - r ^ 4) * (∑ i : Fin n, (𝔼 ε, (ε i : ℝ) * f ε) ^ 2) +
          r ^ 4 * 𝔼 ε, f ε ^ 2 := by
  induction n with
  | zero =>
    intro f
    simp only [univ_unique, expect_singleton, noiseOp_zero, Fin.sum_univ_zero, mul_zero, add_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    intro f
    set g : (Fin n → ℤˣ) → ℝ := fun ω ↦ (f (Fin.cons 1 ω) + f (Fin.cons (-1) ω)) / 2
    set h : (Fin n → ℤˣ) → ℝ := fun ω ↦ (f (Fin.cons 1 ω) - f (Fin.cons (-1) ω)) / 2
    have hlhs : (𝔼 ω : Fin (n + 1) → ℤˣ, noiseOp r f ω ^ 2) =
        (𝔼 ε, noiseOp r g ε ^ 2) + r ^ 2 * (𝔼 ε, noiseOp r h ε ^ 2) := by
      rw [expect_fin_cons]
      have hstep (ε : Fin n → ℤˣ) :
          (noiseOp r f (Fin.cons 1 ε) ^ 2 + noiseOp r f (Fin.cons (-1) ε) ^ 2) / 2 =
            noiseOp r g ε ^ 2 + r ^ 2 * noiseOp r h ε ^ 2 := by
        rw [noiseOp_succ, noiseOp_succ]; norm_num; ring
      simp_rw [hstep, expect_add_distrib, ← mul_expect]
    have hexp_g : (𝔼 ε, g ε) = 𝔼 ω, f ω := (expect_fin_cons f).symm
    have hexp_h : (𝔼 ε, h ε) = 𝔼 ω, (ω 0 : ℝ) * f ω := by
      rw [expect_fin_cons]; exact expect_congr rfl fun ε _ ↦ by simp [h]; ring
    have hexp_succ (i : Fin n) : (𝔼 ε, (ε i : ℝ) * g ε) = 𝔼 ω, (ω i.succ : ℝ) * f ω := by
      rw [expect_fin_cons]; exact expect_congr rfl fun ε _ ↦ by simp [g]; ring
    have hexp_sq : (𝔼 ε, g ε ^ 2) + (𝔼 ε, h ε ^ 2) = 𝔼 ω, f ω ^ 2 := by
      rw [← expect_add_distrib, expect_fin_cons]
      exact expect_congr rfl fun ε _ ↦ by dsimp [g, h]; ring
    have ih_g := ih g
    have ih_h := expect_noiseOp_sq_le_basic hr0 hr1 n h
    rw [hlhs, Fin.sum_univ_succ (fun j : Fin (n + 1) ↦ (𝔼 ω, (ω j : ℝ) * f ω) ^ 2)]
    simp_rw [← hexp_g, ← hexp_h, ← hexp_succ, ← hexp_sq]
    nlinarith [sq_nonneg r]

private lemma mul_norm_le_noiseOp {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (y : Fin n → E) (ε : Fin n → ℤˣ) :
    r * ‖∑ i, ε i • y i‖ ≤ noiseOp r (fun ω ↦ ‖∑ i, ω i • y i‖) ε := by
  have hw_nn (η : Fin n → ℤˣ) : 0 ≤ ∏ i : Fin n, ((1 + r * (η i : ℝ)) / 2) :=
    prod_nonneg fun i _ ↦ by
      rcases Int.units_eq_one_or (η i) with h | h <;> rw [h] <;> norm_num <;> linarith
  have hmoment (j : Fin n) :
      ∑ η : Fin n → ℤˣ, (∏ i : Fin n, ((1 + r * (η i : ℝ)) / 2)) * (η j : ℝ) = r := by
    let g : Fin n → ℤˣ → ℝ := fun i u ↦
      (1 + r * (u : ℝ)) / 2 * if i = j then (u : ℝ) else 1
    have hfactor (η : Fin n → ℤˣ) :
        (∏ i : Fin n, ((1 + r * (η i : ℝ)) / 2)) * (η j : ℝ) = ∏ i : Fin n, g i (η i) := by
      dsimp [g]
      rw [prod_mul_distrib, Fintype.prod_ite_eq']
    simp_rw [hfactor]
    rw [← Fintype.prod_sum g]
    have hterm (i : Fin n) : (∑ u : ℤˣ, g i u) = if i = j then r else 1 := by
      rw [univ_units_int, sum_pair (by decide)]
      dsimp [g]
      split_ifs with hij <;> norm_num <;> ring
    simp_rw [hterm, Fintype.prod_ite_eq']
  have hvec : r • ∑ i : Fin n, ε i • y i =
      ∑ η : Fin n → ℤˣ,
        (∏ k : Fin n, ((1 + r * (η k : ℝ)) / 2)) • ∑ i : Fin n, (ε i * η i) • y i := by
    have hunit_smul (u : ℤˣ) (v : E) : u • v = ((u : ℤ) : ℝ) • v := by
      rw [Units.smul_def, Int.cast_smul_eq_zsmul]
    simp_rw [smul_sum, hunit_smul, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_smul]; congr 1
    conv_lhs => rw [← hmoment j]
    rw [sum_mul]
    exact sum_congr rfl fun η _ ↦ by push_cast; ring
  calc r * ‖∑ i, ε i • y i‖
      = ‖r • ∑ i, ε i • y i‖ := by rw [norm_smul, Real.norm_of_nonneg hr0]
    _ ≤ ∑ η : Fin n → ℤˣ,
          ‖(∏ k : Fin n, ((1 + r * (η k : ℝ)) / 2)) • ∑ i : Fin n, (ε i * η i) • y i‖ := by
        rw [hvec]; exact norm_sum_le _ _
    _ = noiseOp r (fun ω ↦ ‖∑ i, ω i • y i‖) ε := by
        unfold noiseOp
        exact sum_congr rfl fun η _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn η)]; rfl

/-- **Sharp Latała--Oleszkiewicz `L^1`--`L^2` Khintchine--Kahane inequality.** Every finite family
`y : ι → E` in a real seminormed space satisfies
`(1 / √2) * rademacherSecondMoment y ≤ rademacherMomentKhintchine 1 y`. -/
theorem one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one (y : ι → E) :
    (1 / √2) * rademacherSecondMoment y ≤ rademacherMomentKhintchine 1 y := by
  let e := Fintype.equivFin ι
  set n := Fintype.card ι
  set y' : Fin n → E := y ∘ e.symm
  set f : (Fin n → ℤˣ) → ℝ := fun ε ↦ ‖∑ i, ε i • y' i‖
  have hf_even (ε : Fin n → ℤˣ) : f (-ε) = f ε := by
    change ‖∑ i : Fin n, (-ε i) • y' i‖ = ‖∑ i : Fin n, ε i • y' i‖
    have hneg : ∑ i : Fin n, (-ε i) • y' i = -(∑ i : Fin n, ε i • y' i) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ Units.neg_smul (ε i) (y' i)
    rw [hneg, norm_neg]
  have hf_lin (i : Fin n) : (𝔼 ε : Fin n → ℤˣ, (ε i : ℝ) * f ε) = 0 := by
    have h := Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ))
      (fun ε ↦ -((ε i : ℝ) * f ε)) (fun ε ↦ (ε i : ℝ) * f ε) fun ε ↦ by simp [hf_even ε]
    rw [expect_neg_distrib] at h; linarith
  have hbound (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      r ^ 2 * ((𝔼 ε, f ε ^ 2) - (𝔼 ε, f ε) ^ 2) ≤ (𝔼 ε, f ε) ^ 2 := by
    have hexp_lo : r ^ 2 * (𝔼 ε, f ε ^ 2) ≤ 𝔼 ε, noiseOp r f ε ^ 2 := by
      rw [mul_expect]
      refine expect_le_expect fun ε _ ↦ ?_
      have h1 := mul_norm_le_noiseOp hr0.le hr1.le y' ε
      nlinarith [pow_le_pow_left₀ (mul_nonneg hr0.le (norm_nonneg _)) h1 2]
    have hexp_hi := expect_noiseOp_sq_le_refined hr0.le hr1.le n f
    have hsum0 : ∑ i : Fin n, (𝔼 ε, (ε i : ℝ) * f ε) ^ 2 = 0 :=
      sum_eq_zero fun i _ ↦ by rw [hf_lin i, zero_pow two_ne_zero]
    rw [hsum0, mul_zero, add_zero] at hexp_hi
    have hcomb : (1 - r ^ 2) * (r ^ 2 * ((𝔼 ε, f ε ^ 2) - (𝔼 ε, f ε) ^ 2)) ≤
        (1 - r ^ 2) * (𝔼 ε, f ε) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left hcomb (by nlinarith)
  have hsq : (𝔼 ε, f ε ^ 2) ≤ 2 * (𝔼 ε, f ε) ^ 2 := by
    set B := (𝔼 ε, f ε) ^ 2; set D := (𝔼 ε, f ε ^ 2) - B
    suffices D ≤ B by linarith
    by_contra! hlt
    have hD : 0 < D := (sq_nonneg _).trans_lt hlt
    have hfrac_pos : 0 < (B + D) / (2 * D) := by have : 0 ≤ B := sq_nonneg _; positivity
    have hfrac_lt : (B + D) / (2 * D) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    set r : ℝ := √((B + D) / (2 * D))
    have hb := hbound r (Real.sqrt_pos.2 hfrac_pos)
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hfrac_pos.le hfrac_lt)
    rw [Real.sq_sqrt hfrac_pos.le] at hb
    have hsimp : (B + D) / (2 * D) * D = (B + D) / 2 := by field_simp [hD.ne']
    linarith
  have hR2 : (𝔼 ε, f ε ^ 2) = rademacherSecondMoment y ^ 2 := by
    rw [← rademacherSecondMoment_comp_equiv e.symm y, rademacherSecondMoment_sq]
  have hR1 : (𝔼 ε, f ε) = rademacherMomentKhintchine 1 y := by
    rw [← rademacherMoment_comp_equiv_khintchine 1 e.symm y, rademacherMoment_def_khintchine]
    simp [f, y', Function.comp_def]
  rw [hR2, hR1] at hsq
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hle : rademacherSecondMoment y ≤ √2 * rademacherMomentKhintchine 1 y := by
    refine (sq_le_sq₀ (rademacherSecondMoment_nonneg y)
      (mul_nonneg hsqrt2_pos.le (rademacherMoment_nonneg_khintchine 1 y))).1 ?_
    rwa [mul_pow, Real.sq_sqrt zero_le_two]
  rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt2_pos, one_mul, mul_comm]
  exact hle

/-- **Vector `L^1`--`L^2` Khintchine--Kahane lower bound.** Every finite family `y : ι → E` in a
real seminormed space satisfies
`(1 / √3) * rademacherSecondMoment y ≤ rademacherMomentKhintchine 1 y`. -/
theorem one_div_sqrt_three_mul_rademacherSecondMoment_le_rademacherMoment_one (y : ι → E) :
    (1 / √3) * rademacherSecondMoment y ≤ rademacherMomentKhintchine 1 y :=
  (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (Real.sqrt_pos.2 two_pos) (Real.sqrt_le_sqrt (by norm_num)))
    (rademacherSecondMoment_nonneg y)).trans
    (one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one y)

/-- **Full `L^p`--`L^2` vector Khintchine--Kahane equivalence.** For every `p ≥ 1` and every finite
family `y : ι → E` in a real seminormed space,
`min 1 (1 / √3) * R_2(y) ≤ R_p(y) ≤ √(max 1 (2 ⌈p / 2⌉₊ - 1)) * R_2(y)`. -/
theorem kahane_rademacherMoment_bounds {p : ℝ} (hp : 1 ≤ p) (y : ι → E) :
    min 1 (1 / √3) * rademacherSecondMoment y ≤ rademacherMomentKhintchine p y ∧
      rademacherMomentKhintchine p y ≤
        √(max 1 (2 * (⌈p / 2⌉₊ : ℝ) - 1)) * rademacherSecondMoment y := by
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (rademacherSecondMoment_nonneg y)).trans
    ((one_div_sqrt_three_mul_rademacherSecondMoment_le_rademacherMoment_one y).trans
      (rademacherMoment_mono zero_lt_one hp y)), ?_⟩
  by_cases hp2 : p ≤ 2
  · have hceil : ⌈p / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.2 (by linarith))
      (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
    rw [hceil, show √(max 1 (2 * ((1 : ℕ) : ℝ) - 1)) = 1 by norm_num, one_mul,
      ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono (zero_lt_one.trans_le hp) hp2 y
  · push Not at hp2
    set m : ℕ := ⌈p / 2⌉₊
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith))
    have hp_le : p ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (p / 2); linarith
    rw [max_eq_right (by linarith : (1 : ℝ) ≤ 2 * (m : ℝ) - 1)]
    exact (rademacherMoment_mono (zero_lt_one.trans_le hp) hp_le y).trans
      (rademacherMoment_two_mul_le hm y)

end KahaneVector

/-! ### Universal `L^p` Khintchine constants and scalar two-sided bounds over `ℝ` or `ℂ` -/

/-- Universal Khintchine--Kahane lower constant `A_p`: `1 / √3` for `p < 2` and `1` for `p ≥ 2`. -/
@[expose] def khintchineLowerConst (p : ℝ) : ℝ :=
  if p < 2 then 1 / √3 else 1

/-- Defining formula for `khintchineLowerConst`. -/
theorem khintchineLowerConst_def (p : ℝ) :
    khintchineLowerConst p = if p < 2 then 1 / √3 else 1 :=
  (rfl)

/-- For `p < 2`, the universal Khintchine--Kahane lower constant equals `1 / √3`. -/
@[simp]
theorem khintchineLowerConst_of_lt_two {p : ℝ} (hp : p < 2) :
    khintchineLowerConst p = 1 / √3 := by simp [khintchineLowerConst_def, hp]

/-- For `2 ≤ p`, the universal Khintchine--Kahane lower constant equals `1`. -/
@[simp]
theorem khintchineLowerConst_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    khintchineLowerConst p = 1 := by simp [khintchineLowerConst_def, not_lt.2 hp]

/-- `khintchineLowerConst p` is strictly positive for all `p : ℝ`. -/
theorem khintchineLowerConst_pos (p : ℝ) : 0 < khintchineLowerConst p := by
  rw [khintchineLowerConst_def]; split_ifs <;> positivity

/-- Universal Khintchine--Kahane upper constant `B_p`: `1` for `p ≤ 2` and `√(2 ⌈p / 2⌉₊ - 1)` for
`p > 2`. -/
@[expose] def khintchineUpperConst (p : ℝ) : ℝ :=
  if p ≤ 2 then 1 else √(2 * (⌈p / 2⌉₊ : ℝ) - 1)

/-- Defining formula for `khintchineUpperConst`. -/
theorem khintchineUpperConst_def (p : ℝ) :
    khintchineUpperConst p = if p ≤ 2 then 1 else √(2 * (⌈p / 2⌉₊ : ℝ) - 1) :=
  (rfl)

/-- For `p ≤ 2`, the universal Khintchine--Kahane upper constant equals `1`. -/
@[simp]
theorem khintchineUpperConst_of_le_two {p : ℝ} (hp : p ≤ 2) :
    khintchineUpperConst p = 1 := by simp [khintchineUpperConst_def, hp]

/-- For `2 < p`, the universal Khintchine--Kahane upper constant equals `√(2 ⌈p / 2⌉₊ - 1)`. -/
@[simp]
theorem khintchineUpperConst_of_two_lt {p : ℝ} (hp : 2 < p) :
    khintchineUpperConst p = √(2 * (⌈p / 2⌉₊ : ℝ) - 1) := by
  simp [khintchineUpperConst_def, not_le.2 hp]

/-- `khintchineUpperConst p` is strictly positive for all `p : ℝ`. -/
theorem khintchineUpperConst_pos (p : ℝ) : 0 < khintchineUpperConst p := by
  rw [khintchineUpperConst_def]
  split_ifs with hp
  · exact one_pos
  · push Not at hp
    have hmR : (1 : ℝ) ≤ ⌈p / 2⌉₊ :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
    exact Real.sqrt_pos.2 (by linarith)

section ScalarRCLike

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Scalar `L^1` Khintchine lower bound over `ℝ` or `ℂ` (sharp `1 / √2` constant).** For every
finite scalar family `a : ι → 𝕜`, `(1 / √2) * ‖a‖_2 ≤ rademacherMomentKhintchine 1 a`. -/
theorem one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one (a : ι → 𝕜) :
    (1 / √2) * ‖WithLp.toLp 2 a‖ ≤ rademacherMomentKhintchine 1 a := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a]
  exact one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one a

/-- **Scalar `L^1` Khintchine lower bound over `ℝ` or `ℂ`.** For every finite scalar family
`a : ι → 𝕜`, `(1 / √3) * ‖a‖_2 ≤ rademacherMomentKhintchine 1 a`. -/
theorem one_div_sqrt_three_mul_norm_toLp_two_le_rademacherMoment_one (a : ι → 𝕜) :
    (1 / √3) * ‖WithLp.toLp 2 a‖ ≤ rademacherMomentKhintchine 1 a := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a]
  exact one_div_sqrt_three_mul_rademacherSecondMoment_le_rademacherMoment_one a

/-- **Scalar `L^1` Khintchine upper bound over `ℝ` or `ℂ`.** For every finite scalar family
`a : ι → 𝕜`, `rademacherMomentKhintchine 1 a ≤ ‖a‖_2`. -/
theorem rademacherMoment_one_le_norm_toLp_two (a : ι → 𝕜) :
    rademacherMomentKhintchine 1 a ≤ ‖WithLp.toLp 2 a‖ := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a]
  exact rademacherMoment_one_le_rademacherSecondMoment a

/-- **Scalar `L^p` Khintchine lower bound over `ℝ` or `ℂ`.** For every `p ≥ 1` and `a : ι → 𝕜`,
`khintchineLowerConst p * ‖a‖_2 ≤ rademacherMomentKhintchine p a`. -/
theorem khintchineLowerConst_mul_norm_toLp_two_le_rademacherMoment {p : ℝ} (hp : 1 ≤ p)
    (a : ι → 𝕜) : khintchineLowerConst p * ‖WithLp.toLp 2 a‖ ≤ rademacherMomentKhintchine p a := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a, khintchineLowerConst_def]
  split_ifs with hp2
  · exact (one_div_sqrt_three_mul_rademacherSecondMoment_le_rademacherMoment_one a).trans
      (rademacherMoment_mono zero_lt_one hp a)
  · push Not at hp2
    rw [one_mul, ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono two_pos hp2 a

/-- **Scalar `L^p` Khintchine upper bound over `ℝ` or `ℂ`.** For every `p ≥ 1` and `a : ι → 𝕜`,
`rademacherMomentKhintchine p a ≤ khintchineUpperConst p * ‖a‖_2`. -/
theorem rademacherMoment_le_khintchineUpperConst_mul_norm_toLp_two {p : ℝ} (hp : 1 ≤ p)
    (a : ι → 𝕜) : rademacherMomentKhintchine p a ≤ khintchineUpperConst p * ‖WithLp.toLp 2 a‖ := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a, khintchineUpperConst_def]
  split_ifs with hp2
  · rw [one_mul, ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono (zero_lt_one.trans_le hp) hp2 a
  · push Not at hp2
    set m : ℕ := ⌈p / 2⌉₊
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith))
    have hp_le : p ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (p / 2); linarith
    exact (rademacherMoment_mono (zero_lt_one.trans_le hp) hp_le a).trans
      (rademacherMoment_two_mul_le hm a)

/-- **Two-sided universal scalar `L^p` Khintchine equivalence over `ℝ` or `ℂ`.** For every `p ≥ 1`
and `a : ι → 𝕜`, `A_p ‖a‖_2 ≤ R_p(a) ≤ B_p ‖a‖_2` with `A_p, B_p > 0`. -/
theorem khintchine_scalar_bounds {p : ℝ} (hp : 1 ≤ p) (a : ι → 𝕜) :
    0 < khintchineLowerConst p ∧ 0 < khintchineUpperConst p ∧
      khintchineLowerConst p * ‖WithLp.toLp 2 a‖ ≤ rademacherMomentKhintchine p a ∧
      rademacherMomentKhintchine p a ≤ khintchineUpperConst p * ‖WithLp.toLp 2 a‖ :=
  ⟨khintchineLowerConst_pos p, khintchineUpperConst_pos p,
    khintchineLowerConst_mul_norm_toLp_two_le_rademacherMoment hp a,
    rademacherMoment_le_khintchineUpperConst_mul_norm_toLp_two hp a⟩

end ScalarRCLike

/-- Identification between `TauCeti.rademacherMoment` and `TauCeti.rademacherMomentKhintchine`. -/
theorem rademacherMoment_eq_rademacherMomentKhintchine {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] (p : ℝ) (y : ι → E) :
    TauCeti.rademacherMoment p y = rademacherMomentKhintchine p y := by
  rw [TauCeti.rademacherMoment_def, rademacherMoment_def_khintchine, one_div]

/-- **Two-sided scalar `L^p` Khintchine inequality over `ℝ` or `ℂ` for `TauCeti.rademacherMoment`
(`1 ≤ p`)**. -/
theorem khintchine_rademacher_lpEquivalence {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) (a : ι → 𝕜) :
    0 < khintchineLowerConst p ∧ 0 < khintchineUpperConst p ∧
      khintchineLowerConst p * ‖WithLp.toLp 2 a‖ ≤ TauCeti.rademacherMoment p a ∧
      TauCeti.rademacherMoment p a ≤ khintchineUpperConst p * ‖WithLp.toLp 2 a‖ := by
  rw [rademacherMoment_eq_rademacherMomentKhintchine]
  exact khintchine_scalar_bounds hp a

private lemma expect_units_int (f : ℤˣ → ℝ) : (𝔼 δ : ℤˣ, f δ) = (f 1 + f (-1)) / 2 := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [Fintype.expect_eq_sum_div_card, Fintype.card, univ_units_int, sum_pair hne, card_pair hne]
  norm_num

/-! ### Sharpness witness for Latała--Oleszkiewicz `(1 / √2)` on `Fin 2 → ℝ` -/

/-- **Sharpness witness on `Fin 2 → ℝ`.** For `a = ![1, 1] : Fin 2 → ℝ`, `R_1(a) = 1` while
`R_2(a) = √2`, attaining the Latała--Oleszkiewicz constant `R_1(a) = (1 / √2) * R_2(a)` on the
nose. -/
theorem rademacherMoment_one_fin_two_ones :
    rademacherMomentKhintchine 1 (![1, 1] : Fin 2 → ℝ) = 1 ∧
      rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) = √2 := by
  constructor
  · rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    rw [expect_fin_succ_units (![1, 1] : Fin 2 → ℝ) (norm : ℝ → ℝ)]
    have h1 (ε : Fin 1 → ℤˣ) :
        (‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i.succ + (![1, 1] : Fin 2 → ℝ) 0‖ +
          ‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i.succ - (![1, 1] : Fin 2 → ℝ) 0‖) / 2 = 1 := by
      rw [Fin.sum_univ_one]
      rcases Int.units_eq_one_or (ε 0) with h | h <;>
        simp [h, Real.norm_eq_abs, Units.smul_def] <;> norm_num
    rw [expect_congr rfl fun ε _ ↦ h1 ε, expect_const univ_nonempty]
  · rw [rademacherSecondMoment_eq_norm_toLp_two ℝ]
    have hsq : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)),
        Fin.sum_univ_two]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Sharpness witness on `Fin 2 → ℝ` for `TauCeti.rademacherMoment`:
`R_1(![1, 1]) = 1` while `R_2(![1, 1]) = √2`. -/
theorem khintchine_sharpness_fin_two :
    TauCeti.rademacherMoment 1 (![1, 1] : Fin 2 → ℝ) = 1 ∧
      TauCeti.rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) = √2 := by
  rw [rademacherMoment_eq_rademacherMomentKhintchine]
  exact rademacherMoment_one_fin_two_ones

/-! ### Rademacher Type, Cotype, Duality, and Kwapień's Parallelogram Law -/

section RademacherTypeCotype

/-- `E` has Rademacher type `p` if `TauCeti.HasType E p C` holds for some finite `C : ℝ≥0`. -/
@[expose] def HasRademacherType (E : Type*) [SeminormedAddCommGroup E] (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, TauCeti.HasType E p C

/-- Definitional unfolding of `HasRademacherType`. -/
theorem hasRademacherType_def (E : Type*) [SeminormedAddCommGroup E] (p : ℝ≥0∞) :
    HasRademacherType E p = (∃ C : ℝ≥0, TauCeti.HasType E p C) := rfl

/-- Logical characterization of `HasRademacherType`. -/
theorem hasRademacherType_iff (E : Type*) [SeminormedAddCommGroup E] (p : ℝ≥0∞) :
    HasRademacherType E p ↔ ∃ C : ℝ≥0, TauCeti.HasType E p C := Iff.rfl

/-- `E` has Rademacher cotype `q` if `TauCeti.HasCotype E q C` holds for some finite `C : ℝ≥0`. -/
@[expose] def HasRademacherCotype (E : Type*) [SeminormedAddCommGroup E] (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, TauCeti.HasCotype E q C

/-- Definitional unfolding of `HasRademacherCotype`. -/
theorem hasRademacherCotype_def (E : Type*) [SeminormedAddCommGroup E] (q : ℝ≥0∞) :
    HasRademacherCotype E q = (∃ C : ℝ≥0, TauCeti.HasCotype E q C) := rfl

/-- Logical characterization of `HasRademacherCotype`. -/
theorem hasRademacherCotype_iff (E : Type*) [SeminormedAddCommGroup E] (q : ℝ≥0∞) :
    HasRademacherCotype E q ↔ ∃ C : ℝ≥0, TauCeti.HasCotype E q C := Iff.rfl

private lemma piLp_norm_rpow' {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {r : ℝ≥0∞} (hr : 0 < r.toReal) (x : PiLp r G) :
    ‖x‖ ^ r.toReal = ∑ i : ι, ‖x.ofLp i‖ ^ r.toReal := by
  rw [PiLp.norm_eq_sum hr,
    ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma piLp_norm_le_of_exponent_le' {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {p₁ p₂ : ℝ≥0∞} (hp₁ : p₁ ≠ 0) (hp₁₂ : p₁ ≤ p₂)
    (x : ∀ i, G i) : ‖WithLp.toLp p₂ x‖ ≤ ‖WithLp.toLp p₁ x‖ := by
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [PiLp.norm_nonneg']
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · rw [PiLp.norm_eq_ciSup]
    · have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
      refine ciSup_le fun i ↦ (Real.rpow_le_rpow_iff (norm_nonneg _)
        (PiLp.norm_nonneg' _) hp₁_pos).1 ?_
      rw [piLp_norm_rpow' hp₁_pos]
      exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
  · have hp₁_top : p₁ ≠ ∞ := ne_top_of_le_ne_top hp₂_top hp₁₂
    have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
    have hp₁₂' : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp₂_top hp₁₂
    have hp₂_pos : 0 < p₂.toReal := hp₁_pos.trans_le hp₁₂'
    set N₁ := ‖WithLp.toLp p₁ x‖
    have hN₁_nn : 0 ≤ N₁ := PiLp.norm_nonneg' _
    have hN₁_pow : ∑ i : ι, ‖x i‖ ^ p₁.toReal = N₁ ^ p₁.toReal :=
      (piLp_norm_rpow' hp₁_pos (WithLp.toLp p₁ x)).symm
    have hle_coord (i : ι) : ‖x i‖ ≤ N₁ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hp₁_pos).1
        (hN₁_pow ▸ single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i))
    have hsplit (t : ℝ) (ht : 0 ≤ t) :
        t ^ p₂.toReal = t ^ (p₂.toReal - p₁.toReal) * t ^ p₁.toReal := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hp₂_pos.ne'), sub_add_cancel]
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) hN₁_nn hp₂_pos).1 ?_
    rw [piLp_norm_rpow' hp₂_pos]
    calc ∑ i : ι, ‖(WithLp.toLp p₂ x).ofLp i‖ ^ p₂.toReal
        ≤ ∑ i : ι, N₁ ^ (p₂.toReal - p₁.toReal) * ‖x i‖ ^ p₁.toReal := by
          refine sum_le_sum fun i _ ↦ ?_
          change ‖x i‖ ^ p₂.toReal ≤ _; rw [hsplit _ (norm_nonneg _)]; gcongr; exact hle_coord i
      _ = N₁ ^ p₂.toReal := by rw [← mul_sum, hN₁_pow, ← hsplit _ hN₁_nn]

/-- Rademacher type is downward monotone in the exponent (`p₁ ≤ p₂`). -/
theorem HasRademacherType.mono_exponent {E : Type*} [SeminormedAddCommGroup E]
    {p₁ p₂ : ℝ≥0∞} (h : HasRademacherType E p₂) (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) :
    HasRademacherType E p₁ := by
  obtain ⟨C, hC⟩ := h; refine ⟨C, TauCeti.hasType_iff.2 fun n y ↦ ?_⟩
  exact (TauCeti.hasType_iff.1 hC n y).trans (mul_le_mul_of_nonneg_left
    (piLp_norm_le_of_exponent_le' (zero_lt_one.trans_le hp₁).ne' hp₁₂ y) C.coe_nonneg)

/-- Rademacher cotype is upward monotone in the exponent (`q₁ ≤ q₂`). -/
theorem HasRademacherCotype.mono_exponent {E : Type*} [SeminormedAddCommGroup E]
    {q₁ q₂ : ℝ≥0∞} (h : HasRademacherCotype E q₁) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    HasRademacherCotype E q₂ := by
  obtain ⟨C, hC⟩ := h; refine ⟨C, TauCeti.hasCotype_iff.2 fun n y ↦ ?_⟩
  exact (piLp_norm_le_of_exponent_le' (zero_lt_one.trans_le hq₁).ne' hq₁₂ y).trans
    (TauCeti.hasCotype_iff.1 hC n y)

/-- Linear isometries pull back Rademacher type. -/
theorem HasRademacherType.of_linearIsometry {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F] {p : ℝ≥0∞}
    (h : HasRademacherType F p) (f : E →ₗᵢ[R] F) : HasRademacherType E p :=
  let ⟨C, hC⟩ := h; ⟨C, hC.of_linearIsometry f⟩

/-- Linear isometries pull back Rademacher cotype. -/
theorem HasRademacherCotype.of_linearIsometry {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F] {q : ℝ≥0∞}
    (h : HasRademacherCotype F q) (f : E →ₗᵢ[R] F) : HasRademacherCotype E q :=
  let ⟨C, hC⟩ := h; ⟨C, hC.of_linearIsometry f⟩

/-- Continuous linear equivalences preserve Rademacher type. -/
theorem HasRademacherType.of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : HasRademacherType F p) (U : E ≃L[𝕜] F) :
    HasRademacherType E p :=
  let ⟨_, hC⟩ := h; ⟨_, hC.of_continuousLinearEquiv U⟩

/-- Continuous linear equivalences preserve Rademacher cotype. -/
theorem HasRademacherCotype.of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (h : HasRademacherCotype F q) (U : E ≃L[𝕜] F) :
    HasRademacherCotype E q :=
  let ⟨_, hC⟩ := h; ⟨_, hC.of_continuousLinearEquiv U⟩

private lemma exists_norm_le_one_and_mul_norm_le_re {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (f : StrongDual 𝕜 E) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ x : E, ‖x‖ ≤ 1 ∧ (1 - δ) * ‖f‖ ≤ RCLike.re (f x) := by
  rcases (norm_nonneg f).eq_or_lt with hf0 | hf_pos
  · exact ⟨0, by simp, by simp [← hf0]⟩
  · have h1δ : 0 < 1 - δ := by linarith
    have hnot : ¬ ∀ z : E, ‖f z‖ ≤ ((1 - δ) * ‖f‖) * ‖z‖ := fun hb ↦ by
      have := f.opNorm_le_bound (mul_nonneg h1δ.le hf_pos.le) hb; nlinarith
    push Not at hnot; obtain ⟨z, hz⟩ := hnot
    have hfz_pos : 0 < ‖f z‖ :=
      (mul_nonneg (mul_nonneg h1δ.le hf_pos.le) (norm_nonneg z)).trans_lt hz
    have hz_pos : 0 < ‖z‖ := by
      by_contra! hz0
      have hzn : ‖z‖ = 0 := le_antisymm hz0 (norm_nonneg z)
      have := f.le_opNorm z; rw [hzn, mul_zero] at this; linarith
    set c : 𝕜 := ((‖z‖⁻¹ * ‖f z‖⁻¹ : ℝ) : 𝕜) * starRingEnd 𝕜 (f z)
    refine ⟨c • z, ?_, ?_⟩
    · rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        starRingEnd_apply, norm_star]
      exact le_of_eq (by field_simp [hz_pos.ne', hfz_pos.ne'])
    · have hfx : f (c • z) = ((‖f z‖ / ‖z‖ : ℝ) : 𝕜) := by
        rw [map_smul, smul_eq_mul]; dsimp [c]
        rw [mul_assoc, RCLike.conj_mul]; push_cast
        have : ‖z‖⁻¹ * ‖f z‖⁻¹ * ‖f z‖ ^ 2 = ‖f z‖ / ‖z‖ := by field_simp [hz_pos.ne', hfz_pos.ne']
        exact_mod_cast congrArg (algebraMap ℝ 𝕜) this
      rw [hfx, RCLike.ofReal_re, le_div_iff₀ hz_pos]; exact hz.le

/-- **Quantitative type-to-dual-cotype duality**: if `1 < p < ∞`, `1/p + 1/q = 1`, and
`TauCeti.HasType E p C`, then `TauCeti.HasCotype (StrongDual 𝕜 E) q C` with the same `C`. -/
theorem hasCotype_strongDual_of_hasType {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p q : ℝ≥0∞} [p.HolderConjugate q] {C : ℝ≥0} (hp₁ : 1 < p) (hp_top : p ≠ ∞)
    (hC : TauCeti.HasType E p C) : TauCeti.HasCotype (StrongDual 𝕜 E) q C := by
  have hpq : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp₁)
  set p' := p.toReal; set q' := q.toReal
  have hp_pos : 0 < p' := hpq.pos
  have hq_pos : 0 < q' := hpq.symm.pos
  rw [TauCeti.hasCotype_iff]; intro n f
  set S : ℝ := ∑ i : Fin n, ‖f i‖ ^ q'
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [PiLp.norm_eq_sum hq_pos]
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · change S ^ (1 / q') ≤ _
    rw [← hS0, Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
    exact mul_nonneg C.coe_nonneg (TauCeti.rademacherSecondMoment_nonneg f)
  change S ^ (1 / q') ≤ _
  suffices hδ_all : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * S ^ (1 / q') ≤ (C : ℝ) * TauCeti.rademacherSecondMoment f by
    by_contra! hlt
    set A := S ^ (1 / q'); set B := (C : ℝ) * TauCeti.rademacherSecondMoment f
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hS_pos _
    have hB_nn : 0 ≤ B := mul_nonneg C.coe_nonneg (TauCeti.rademacherSecondMoment_nonneg f)
    set δ := (A - B) / (2 * A)
    have hstep := hδ_all δ (div_pos (by linarith) (by positivity))
      ((div_lt_one (by positivity)).2 (by linarith))
    have hsimp : (1 - δ) * A = (A + B) / 2 := by dsimp [δ]; field_simp [hA_pos.ne']; ring
    linarith
  intro δ hδ0 hδ1
  choose x hx_norm hx_re using fun i ↦ exists_norm_le_one_and_mul_norm_le_re (f i) hδ0 hδ1
  set y : Fin n → E := fun i ↦ ((‖f i‖ ^ (q' - 1) : ℝ) : 𝕜) • x i
  have hy_norm : ‖WithLp.toLp p y‖ ≤ S ^ (1 / p') := by
    rw [PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (sum_le_sum fun i _ ↦ ?_) (one_div_nonneg.2 hp_pos.le)
    have h1 : ‖y i‖ ≤ ‖f i‖ ^ (q' - 1) := by
      dsimp [y]; rw [norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hx_norm i)
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans_eq
      (by rw [← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj])
  have hsum_re : (1 - δ) * S ≤ ∑ i : Fin n, RCLike.re (f i (y i)) := by
    rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_; dsimp [y]
    rw [map_smul, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
      sub_zero]
    have hq1 : ‖f i‖ ^ q' = ‖f i‖ ^ (q' - 1) * ‖f i‖ := by
      conv_lhs => rw [show q' = (q' - 1) + 1 by ring]
      rw [Real.rpow_add' (norm_nonneg _) (by linarith [hpq.symm.lt]), Real.rpow_one]
    rw [hq1, show (1 - δ) * (‖f i‖ ^ (q' - 1) * ‖f i‖) = ‖f i‖ ^ (q' - 1) * ((1 - δ) * ‖f i‖)
      by ring]
    exact mul_le_mul_of_nonneg_left (hx_re i) (Real.rpow_nonneg (norm_nonneg _) _)
  have horth : ∑ i : Fin n, RCLike.re (f i (y i)) =
      𝔼 ε : Fin n → ℤˣ, RCLike.re ((∑ i, ε i • f i) (∑ j, ε j • y j)) := by
    have hexpand (ε : Fin n → ℤˣ) :
        RCLike.re ((∑ i, ε i • f i) (∑ j, ε j • y j)) =
          ∑ i : Fin n, ∑ j : Fin n, ((ε i : ℤ) : ℝ) * (ε j : ℤ) * RCLike.re (f i (y j)) := by
      rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, map_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
        RCLike.smul_re, map_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, RCLike.smul_re]; ring
    simp_rw [hexpand, expect_sum_comm, ← expect_mul, TauCeti.expect_units_apply_mul_apply,
      ite_mul, one_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
  have hcs : (𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • f i‖ * ‖∑ j, ε j • y j‖) ≤
      TauCeti.rademacherSecondMoment f * TauCeti.rademacherSecondMoment y := by
    have hsq := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → ℤˣ))
      (fun ε ↦ ‖∑ i, ε i • f i‖) (fun ε ↦ ‖∑ j, ε j • y j‖)
    rw [← TauCeti.rademacherSecondMoment_sq f, ← TauCeti.rademacherSecondMoment_sq y,
      ← mul_pow] at hsq
    exact (sq_le_sq₀ (expect_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (TauCeti.rademacherSecondMoment_nonneg f)
        (TauCeti.rademacherSecondMoment_nonneg y))).1 hsq
  have hmain : (1 - δ) * S ≤ (C : ℝ) * TauCeti.rademacherSecondMoment f * S ^ (1 / p') := by
    calc (1 - δ) * S
        ≤ 𝔼 ε : Fin n → ℤˣ, RCLike.re ((∑ i, ε i • f i) (∑ j, ε j • y j)) := horth ▸ hsum_re
      _ ≤ 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • f i‖ * ‖∑ j, ε j • y j‖ :=
          expect_le_expect fun ε _ ↦ (RCLike.re_le_norm _).trans ((∑ i, ε i • f i).le_opNorm _)
      _ ≤ TauCeti.rademacherSecondMoment f * TauCeti.rademacherSecondMoment y := hcs
      _ ≤ TauCeti.rademacherSecondMoment f * ((C : ℝ) * S ^ (1 / p')) :=
          mul_le_mul_of_nonneg_left
            ((TauCeti.hasType_iff.1 hC n y).trans (mul_le_mul_of_nonneg_left hy_norm C.coe_nonneg))
            (TauCeti.rademacherSecondMoment_nonneg f)
      _ = (C : ℝ) * TauCeti.rademacherSecondMoment f * S ^ (1 / p') := by ring
  have hS_split : S = S ^ (1 / q') * S ^ (1 / p') := by
    rw [← Real.rpow_add hS_pos, one_div, one_div, add_comm, hpq.inv_add_inv_eq_one, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hS_pos (1 / p'))
  rwa [mul_assoc, ← hS_split]

/-- **Type-to-dual-cotype duality**: if `1 < p < ∞`, `1/p + 1/q = 1`, and `E` has Rademacher
type `p`, then `StrongDual 𝕜 E` has Rademacher cotype `q`. -/
theorem HasRademacherType.strongDual_cotype {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p q : ℝ≥0∞} [p.HolderConjugate q] (hp₁ : 1 < p) (hp_top : p ≠ ∞)
    (h : HasRademacherType E p) : HasRademacherCotype (StrongDual 𝕜 E) q :=
  let ⟨C, hC⟩ := h; ⟨C, hasCotype_strongDual_of_hasType hp₁ hp_top hC⟩

/-- **Hilbert–Kwapień type-2 / cotype-2 / parallelogram characterization**:
1. Every inner product space `H` over `𝕜` satisfies the exact Rademacher orthogonality identity
   `(𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ^ 2) = ∑ i, ‖x i‖ ^ 2` and has `HasRademacherType H 2`
   and `HasRademacherCotype H 2` (with constant `1`).
2. Conversely, any real normed space `E` satisfying `TauCeti.HasType E 2 1` and
   `TauCeti.HasCotype E 2 1` satisfies the parallelogram law and is `InnerProductSpaceable E`. -/
theorem hilbertSpace_typeTwo_cotypeTwo_parallelogram :
    (∀ {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [Fintype ι] [DecidableEq ι] (x : ι → H),
      (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ^ 2) = ∑ i, ‖x i‖ ^ 2) ∧
    (∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
      TauCeti.HasType H 2 1 ∧ TauCeti.HasCotype H 2 1 ∧
        HasRademacherType H 2 ∧ HasRademacherCotype H 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
      TauCeti.HasType E 2 1 ∧ TauCeti.HasCotype E 2 1 →
        (∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ∧
        InnerProductSpaceable E) := by
  refine ⟨fun {𝕜 _ _} _ _ _ _ _ x ↦ TauCeti.expect_norm_sum_units_smul_sq 𝕜 x,
    fun {𝕜 H} _ _ _ ↦ ⟨TauCeti.hasType_two_of_innerProductSpace 𝕜 H,
      TauCeti.hasCotype_two_of_innerProductSpace 𝕜 H,
      ⟨1, TauCeti.hasType_two_of_innerProductSpace 𝕜 H⟩,
      ⟨1, TauCeti.hasCotype_two_of_innerProductSpace 𝕜 H⟩⟩,
    fun {E} _ _ ⟨ht, hc⟩ ↦ ?_⟩
  have hpar (x y : E) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    let z : Fin 2 → E := ![x, y]
    have hR2 : TauCeti.rademacherSecondMoment z ^ 2 = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
      rw [TauCeti.rademacherSecondMoment_sq]
      let e : ℤˣ × (Fin 1 → ℤˣ) ≃ (Fin 2 → ℤˣ) := Fin.consEquiv fun _ ↦ ℤˣ
      rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), ← univ_product_univ, expect_product,
        expect_comm]
      have hf (δ : ℤˣ) : (𝔼 δ₀ : ℤˣ, ‖∑ i : Fin 2, e (δ₀, fun _ ↦ δ) i • z i‖ ^ 2) =
          (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
        rw [expect_units_int]
        have hterm (δ₀ : ℤˣ) : ∑ i : Fin 2, e (δ₀, fun _ ↦ δ) i • z i =
            δ₀ • x + δ • y := by rw [Fin.sum_univ_two]; rfl
        rw [hterm 1, hterm (-1)]
        rcases Int.units_eq_one_or δ with rfl | rfl
        · simp only [Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul]
          rw [show -x + y = -(x - y) by abel, norm_neg, sub_eq_add_neg]
        · simp only [Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul]
          rw [show x + -y = x - y by abel, show -x + -y = -(x + y) by abel, norm_neg, add_comm]
      rw [show (fun ε : Fin 1 → ℤˣ ↦
          𝔼 δ₀ : ℤˣ, ‖∑ i : Fin 2, e (δ₀, ε) i • z i‖ ^ 2) =
          fun _ : Fin 1 → ℤˣ ↦ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 by
        ext ε; have hε : ε = fun _ ↦ ε 0 := by ext i; fin_cases i; rfl
        rw [hε]; exact hf (ε 0)]
      simp [expect_const univ_nonempty]
    have hlp : ‖WithLp.toLp 2 z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ E) (WithLp.toLp 2 z), Fin.sum_univ_two]; rfl
    have ht2 := pow_le_pow_left₀ (TauCeti.rademacherSecondMoment_nonneg z)
      (by simpa using TauCeti.hasType_iff.1 ht 2 z) 2
    have hc2 := pow_le_pow_left₀ (PiLp.norm_nonneg' _)
      (by simpa using TauCeti.hasCotype_iff.1 hc 2 z) 2
    rw [hR2, hlp] at ht2 hc2; linarith
  refine ⟨hpar, ?_⟩
  have : InnerProductSpace ℝ E :=
    InnerProductSpace.ofNorm ℝ fun x y ↦ by simpa only [sq] using hpar x y
  exact InnerProductSpace.toInnerProductSpaceable (𝕜 := ℝ) (E := E)

end RademacherTypeCotype

end PaperLib.BanachLocalTheory

end
