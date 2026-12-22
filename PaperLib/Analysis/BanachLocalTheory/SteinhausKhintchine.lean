module

public import PaperLib.Analysis.BanachLocalTheory.SteinhausMoment
public import PaperLib.Analysis.BanachLocalTheory.SteinhausSawa
public import PaperLib.Analysis.BanachLocalTheory.TypeCotype
public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Steinhaus Khintchine Integral Bridges, Zalduendo's Obstruction, and $(q, s)$-Cotype

Building on `PaperLib.Analysis.BanachLocalTheory.SteinhausMoment` (Steinhaus $p$-th moments and
Kluyver's Bessel integral formula) and `PaperLib.Analysis.BanachLocalTheory.SteinhausSawa`
(Sawa's sharp $L^1$--$L^2$ Steinhaus Khintchine inequality with constant $S_2 = 2 / \sqrt{\pi}$),
this module provides:

1. **Iterated $[0, 2\pi]$ Steinhaus and `[0, 1]` Rademacher integral bridges**: the recursive
   normalized $[0, 2\pi]^n$ integral `BanachLocalTheory.iteratedTwoPiIntegral`, its identification
   with `BanachLocalTheory.steinhausMoment`, and the exact bridge between
   `TauCeti.rademacherMomentKhintchine` and integration of `MeasureTheory.rademacherFun` over
   `MeasureTheory.unitIntervalVolume` and `[0, 1]`.
2. **Zalduendo's $c_0^* = \ell_1$ obstruction**: an explicit positive $\ell_1$ sequence
   $a_n = ((n + 2) \ln^2(n + 2))^{-1}$ defining a functional in `StrongDual 𝕜 (C₀(ℕ, 𝕜))` whose
   coordinate evaluations fail $\ell_s$-summability for every $s \in (0, 1)$.
3. **General two-parameter $(q, s)$-cotype**: the predicate `BanachLocalTheory.HasQSCotype` and
   optimal constant `BanachLocalTheory.qsCotypeConst` ($\mathsf{C}_{q, s}(E)$), coincidence with
   `TauCeti.HasCotype` at $s = 2$, monotonicity in $q$ and $s$, linear-isometry monotonicity, the
   general lower bound `1 ≤ qsCotypeConst E q s` for nontrivial normed groups, and the universal
   evaluation `qsCotypeConst E ∞ s = 1` for $s \ge 1$.

## Main declarations

- `BanachLocalTheory.iteratedTwoPiIntegral`, `BanachLocalTheory.iteratedTwoPiIntegral_def`,
  `BanachLocalTheory.iteratedTwoPiIntegral_zero`, `BanachLocalTheory.iteratedTwoPiIntegral_succ`,
  `BanachLocalTheory.steinhausMoment_fin_eq_iteratedTwoPiIntegral`,
  `BanachLocalTheory.steinhausMoment_one_fin_eq_iteratedTwoPiIntegral`: iterated $[0, 2\pi]$
  integral representation of `BanachLocalTheory.steinhausMoment`.
- `BanachLocalTheory.rademacherMoment_eq_integral_rademacherFun`,
  `BanachLocalTheory.rademacherMoment_eq_intervalIntegral_rademacherFun`: `[0, 1]`
  Rademacher-function integral representation of `TauCeti.rademacherMomentKhintchine`.
- `BanachLocalTheory.zalduendoSeq`, `BanachLocalTheory.zalduendoSeq_def`,
  `BanachLocalTheory.zalduendoSeq_pos`, `BanachLocalTheory.zalduendoSeq_nonneg`,
  `BanachLocalTheory.summable_zalduendoSeq`, `BanachLocalTheory.zalduendoFunctional`,
  `BanachLocalTheory.zalduendoFunctional_apply`,
  `BanachLocalTheory.zalduendoFunctional_apply_single_one`,
  `BanachLocalTheory.norm_zalduendoFunctional`,
  `BanachLocalTheory.not_summable_norm_zalduendoFunctional_rpow`:
  Zalduendo's $c_0^*$ functional failing $\ell_s$-summability for all $s \in (0, 1)$.
- `BanachLocalTheory.HasQSCotype`, `BanachLocalTheory.hasQSCotype_def`,
  `BanachLocalTheory.hasQSCotype_iff`, `BanachLocalTheory.hasQSCotype_two_iff_hasCotype`,
  `BanachLocalTheory.HasQSCotype.norm_toLp_le`, `BanachLocalTheory.HasQSCotype.mono_const`,
  `BanachLocalTheory.HasQSCotype.mono_exponent`, `BanachLocalTheory.HasQSCotype.mono_moment`,
  `BanachLocalTheory.HasQSCotype.of_linearIsometry`, `BanachLocalTheory.hasQSCotype_top_one`,
  `BanachLocalTheory.hasQSCotype_top_of_one_le`, `BanachLocalTheory.qsCotypeConst`,
  `BanachLocalTheory.qsCotypeConst_def`, `BanachLocalTheory.qsCotypeConst_le_of_hasQSCotype`,
  `BanachLocalTheory.hasQSCotype_of_qsCotypeConst_lt`,
  `BanachLocalTheory.qsCotypeConst_mono_exponent`, `BanachLocalTheory.qsCotypeConst_mono_moment`,
  `BanachLocalTheory.qsCotypeConst_le_of_linearIsometry`,
  `BanachLocalTheory.one_le_qsCotypeConst`, `BanachLocalTheory.qsCotypeConst_top_eq_one`:
  $(q, s)$-cotype predicate and constant API.

## References

* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace BanachLocalTheory

open TauCeti

/-! ### 1. Iterated `[0, 2π]` Steinhaus Integral and `unitIntervalVolume` Rademacher Bridge -/

section IntegralBridges

/-- Normalized iterated `[0, 2π]`-integral of a function `f : (Fin n → ℝ) → ℝ`, evaluating
`f ![]` at `n = 0` and averaging `(2 * π)⁻¹ ∫ θ in 0..2π` at each inductive step. -/
def iteratedTwoPiIntegral : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → ℝ
  | 0, f => f ![]
  | _ + 1, f =>
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      iteratedTwoPiIntegral (fun v ↦ f (Fin.cons θ v))

/-- Unfolding formula for `BanachLocalTheory.iteratedTwoPiIntegral`. -/
theorem iteratedTwoPiIntegral_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    iteratedTwoPiIntegral f =
      match n, f with
      | 0, g => g ![]
      | _ + 1, g =>
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedTwoPiIntegral (fun v ↦ g (Fin.cons θ v)) := by
  cases n <;> rfl

/-- Base case `n = 0` of `BanachLocalTheory.iteratedTwoPiIntegral`. -/
@[simp]
theorem iteratedTwoPiIntegral_zero (f : (Fin 0 → ℝ) → ℝ) :
    iteratedTwoPiIntegral f = f ![] := by
  rw [iteratedTwoPiIntegral]

/-- Inductive step of `BanachLocalTheory.iteratedTwoPiIntegral` on `Fin (n + 1)`. -/
@[simp]
theorem iteratedTwoPiIntegral_succ {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    iteratedTwoPiIntegral f =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedTwoPiIntegral (fun v ↦ f (Fin.cons θ v)) := by
  rw [iteratedTwoPiIntegral]

private lemma integral_pi_haarProb_circle_eq_iteratedTwoPiIntegral (n : ℕ)
    (g : (Fin n → Circle) → ℝ) (hg : Continuous g) :
    ∫ z : Fin n → Circle, g z ∂Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle) =
      iteratedTwoPiIntegral (fun θ ↦ g (fun i ↦ Circle.exp (θ i))) := by
  induction n with
  | zero =>
    have hsub : (default : Fin 0 → Circle) = fun i ↦ Circle.exp ((![]) i) :=
      Subsingleton.elim _ _
    rw [integral_unique, iteratedTwoPiIntegral_zero, ← hsub]
    simp [Measure.real]
  | succ n ih =>
    let μₙ : Measure (Fin n → Circle) := Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle)
    let μₙ₁ : Measure (Fin (n + 1) → Circle) :=
      Measure.pi (fun _ : Fin (n + 1) ↦ TauCeti.haarProb Circle)
    have hg_int : Integrable g μₙ₁ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Circle) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.haarProb Circle) 0
    have hsymm (p : Circle × (Fin n → Circle)) : e.symm p = Fin.cons p.1 p.2 := by
      ext j; cases j using Fin.cases <;> simp [e]
    have hfub : ∫ z : Fin (n + 1) → Circle, g z ∂μₙ₁ =
        ∫ w : Circle, (∫ z' : Fin n → Circle, g (Fin.cons w z') ∂μₙ)
          ∂TauCeti.haarProb Circle := by
      calc ∫ z, g z ∂μₙ₁
          = ∫ p, (g ∘ e.symm) p ∂(TauCeti.haarProb Circle).prod μₙ :=
            (hmp.symm.integral_comp e.symm.measurableEmbedding g).symm
        _ = ∫ w : Circle, (∫ z' : Fin n → Circle, g (e.symm (w, z')) ∂μₙ)
            ∂TauCeti.haarProb Circle :=
            integral_prod (g ∘ e.symm)
              ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hg_int)
        _ = ∫ w : Circle, (∫ z' : Fin n → Circle, g (Fin.cons w z') ∂μₙ)
            ∂TauCeti.haarProb Circle := by simp_rw [hsymm]
    rw [hfub, Circle.integral_haarProb_eq_zero_two_pi, smul_eq_mul, iteratedTwoPiIntegral_succ]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hgθ : Continuous (fun z' : Fin n → Circle ↦ g (Fin.cons (Circle.exp θ) z')) :=
      hg.comp (continuous_pi fun j ↦ by
        cases j using Fin.cases with
        | zero => exact continuous_const
        | succ j => exact continuous_apply j)
    rw [ih _ hgθ]
    congr 1
    ext v
    congr 1
    ext j
    cases j using Fin.cases <;> rfl

/-- For `0 ≤ p`, the Steinhaus `p`-th moment of `y : Fin n → E` equals the normalized iterated
`[0, 2π]`-integral of `‖∑ i, (Circle.exp (θ i) : ℂ) • y i‖ ^ p` raised to `p⁻¹`. -/
theorem steinhausMoment_fin_eq_iteratedTwoPiIntegral {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (y : Fin n → E) :
    steinhausMoment p y =
      (iteratedTwoPiIntegral
        (fun θ ↦ ‖∑ i : Fin n, (Circle.exp (θ i) : ℂ) • y i‖ ^ p)) ^ p⁻¹ := by
  rw [steinhausMoment_def]
  congr 1
  have hcont : Continuous (fun z : Fin n → Circle ↦ ‖∑ i : Fin n, (z i : ℂ) • y i‖ ^ p) := by
    have hsum : Continuous (fun z : Fin n → Circle ↦ ∑ i : Fin n, (z i : ℂ) • y i) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_subtypeVal.comp (continuous_apply i)).smul continuous_const
    exact hsum.norm.rpow_const fun _ ↦ Or.inr hp
  exact integral_pi_haarProb_circle_eq_iteratedTwoPiIntegral n _ hcont

/-- For `p = 1`, the first Steinhaus moment `steinhausMoment 1 y` equals the normalized iterated
`[0, 2π]`-integral of `‖∑ i, (Circle.exp (θ i) : ℂ) • y i‖`. -/
theorem steinhausMoment_one_fin_eq_iteratedTwoPiIntegral {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (y : Fin n → E) :
    steinhausMoment 1 y =
      iteratedTwoPiIntegral (fun θ ↦ ‖∑ i : Fin n, (Circle.exp (θ i) : ℂ) • y i‖) := by
  simpa using steinhausMoment_fin_eq_iteratedTwoPiIntegral zero_le_one y

private lemma sum_binary_digits_aux (m a : ℕ) :
    ∑ i ∈ Finset.range m, ((a / 2 ^ i) % 2) * 2 ^ i = a % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 := Nat.div_add_mod (a % (2 ^ m * 2)) (2 ^ m)
    have h2 : a % (2 ^ m * 2) / 2 ^ m = a / 2 ^ m % 2 := Nat.mod_mul_right_div_self a (2 ^ m) 2
    have h3 : a % (2 ^ m * 2) % 2 ^ m = a % 2 ^ m := Nat.mod_mul_right_mod a (2 ^ m) 2
    rw [h2, h3, mul_comm] at h1
    omega

private def dyadicSignMap (N : ℕ) (k : Fin (2 ^ N)) (i : Fin N) : ℤˣ :=
  if (k.val / 2 ^ (N - 1 - i.val)) % 2 = 0 then 1 else -1

private def dyadicSignEquiv (N : ℕ) : Fin (2 ^ N) ≃ (Fin N → ℤˣ) := by
  refine Equiv.ofBijective (dyadicSignMap N) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun k₁ k₂ h12 ↦ ?_, by simp⟩
  ext
  have hmod : ∀ j ∈ Finset.range N, (k₁.val / 2 ^ j) % 2 = (k₂.val / 2 ^ j) % 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    let i : Fin N := ⟨N - 1 - j, by omega⟩
    have hi : N - 1 - i.val = j := by dsimp [i]; omega
    have heq := congrFun h12 i
    dsimp [dyadicSignMap] at heq
    rw [hi] at heq
    have hm1 : (k₁.val / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm2 : (k₂.val / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hne_units : (1 : ℤˣ) ≠ -1 := by decide
    interval_cases (k₁.val / 2 ^ j) % 2 <;> interval_cases (k₂.val / 2 ^ j) % 2
    · rfl
    · simp only [↓reduceIte, Nat.one_ne_zero] at heq; exact absurd heq hne_units
    · simp only [↓reduceIte, Nat.one_ne_zero] at heq; exact absurd heq.symm hne_units
    · rfl
  rw [← Nat.mod_eq_of_lt k₁.isLt, ← sum_binary_digits_aux, ← Nat.mod_eq_of_lt k₂.isLt,
    ← sum_binary_digits_aux]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hmod j hj]

private lemma dyadicSignEquiv_cast (N : ℕ) (k : Fin (2 ^ N)) (i : Fin N) :
    ((dyadicSignEquiv N k i : ℤ) : ℝ) = (-1 : ℝ) ^ (k.val / 2 ^ (N - 1 - i.val)) := by
  change ((dyadicSignMap N k i : ℤ) : ℝ) = _
  dsimp [dyadicSignMap]
  rw [← Nat.div_add_mod (k.val / 2 ^ (N - 1 - i.val)) 2, pow_add, pow_mul]
  have hm : (k.val / 2 ^ (N - 1 - i.val)) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (k.val / 2 ^ (N - 1 - i.val)) % 2 <;> norm_num

/-- **Integral bridge for Rademacher moments**: for every `n : ℕ`, `s : ℝ`, and `y : Fin n → E`,
`rademacherMomentKhintchine s y` equals the `unitIntervalVolume` integral of
`‖∑ i, rademacherFun (i + 1) t • y i‖ ^ s` raised to `s⁻¹`. -/
theorem rademacherMoment_eq_integral_rademacherFun {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (s : ℝ) (y : Fin n → E) :
    rademacherMomentKhintchine s y =
      (∫ t, ‖∑ i : Fin n, MeasureTheory.rademacherFun (i + 1) t • y i‖ ^ s
        ∂MeasureTheory.unitIntervalVolume) ^ s⁻¹ := by
  rw [rademacherMoment_def_khintchine]
  congr 1
  let g : ℝ → ℝ := fun t ↦ ‖∑ i : Fin n, MeasureTheory.rademacherFun (i + 1) t • y i‖ ^ s
  let A : ℕ → ℝ := fun k ↦
    if hk : k < 2 ^ n then ‖∑ i : Fin n, dyadicSignEquiv n ⟨k, hk⟩ i • y i‖ ^ s else 0
  have hstep : ∀ k < 2 ^ n, ∀ t ∈ MeasureTheory.dyadicIco n k, g t = A k := by
    intro k hk t ht
    dsimp [g, A]
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.rademacherFun_on_dyadicIco ht i.isLt, ← dyadicSignEquiv_cast n ⟨k, hk⟩ i,
      Int.cast_smul_eq_zsmul ℝ, Units.smul_def]
  rw [MeasureTheory.integral_dyadicStep_unitIntervalVolume n g A hstep]
  have hsum_fin : ∑ k ∈ Finset.range (2 ^ n), A k =
      ∑ k : Fin (2 ^ n), ‖∑ i : Fin n, dyadicSignEquiv n k i • y i‖ ^ s := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [A]; simp [k.isLt]
  rw [hsum_fin, (dyadicSignEquiv n).sum_comp (fun ε : Fin n → ℤˣ ↦ ‖∑ i, ε i • y i‖ ^ s),
    Fintype.expect_eq_sum_div_card]
  simp

/-- **Interval-integral bridge for Rademacher moments**: for every `n : ℕ`, `s : ℝ`, and
`y : Fin n → E`, `rademacherMomentKhintchine s y` equals
`(∫ t in (0 : ℝ)..1, ‖∑ i, rademacherFun (i + 1) t • y i‖ ^ s) ^ s⁻¹`. -/
theorem rademacherMoment_eq_intervalIntegral_rademacherFun {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (s : ℝ) (y : Fin n → E) :
    rademacherMomentKhintchine s y =
      (∫ t in (0 : ℝ)..1, ‖∑ i : Fin n, MeasureTheory.rademacherFun (i + 1) t • y i‖ ^ s) ^
        s⁻¹ := by
  rw [rademacherMoment_eq_integral_rademacherFun, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.unitIntervalVolume_def, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

end IntegralBridges

/-! ### 2. Zalduendo's $c_0^* = \ell_1$ Sub-Unit Summability Obstruction -/

section Zalduendo

/-- Zalduendo's positive $\ell_1$ sequence $a_n = \frac{1}{(n + 2) \ln^2(n + 2)}$
($n \in \mathbb{N}$). -/
def zalduendoSeq (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2)

/-- Defining formula for `BanachLocalTheory.zalduendoSeq`. -/
theorem zalduendoSeq_def (n : ℕ) :
    zalduendoSeq n = 1 / (((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2) := by
  rw [zalduendoSeq]

/-- Every term `zalduendoSeq n` is strictly positive. -/
theorem zalduendoSeq_pos (n : ℕ) : 0 < zalduendoSeq n := by
  rw [zalduendoSeq_def]
  have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
  have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos hn2
  positivity

/-- Every term `zalduendoSeq n` is nonnegative. -/
theorem zalduendoSeq_nonneg (n : ℕ) : 0 ≤ zalduendoSeq n :=
  (zalduendoSeq_pos n).le

/-- Summability of Zalduendo's sequence `∑ n, zalduendoSeq n`. -/
theorem summable_zalduendoSeq : Summable zalduendoSeq := by
  have hanti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → zalduendoSeq n ≤ zalduendoSeq m :=
    fun m n _ hmn ↦ by
      have hm1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith
      have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by linarith) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      have hmul : ((m : ℝ) + 2) * (Real.log ((m : ℝ) + 2)) ^ 2 ≤
          ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2 :=
        mul_le_mul (by exact_mod_cast Nat.add_le_add_right hmn 2)
          (pow_le_pow_left₀ (Real.log_pos hm1).le hlog_le 2) (sq_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_left zero_le_one
        (mul_pos (by positivity) (sq_pos_of_pos (Real.log_pos hm1))) hmul
  refine (summable_condensed_iff_of_nonneg (fun _ ↦ zalduendoSeq_nonneg _) hanti).1 ?_
  rw [← summable_nat_add_iff 1]
  have hsum_inv_sq : Summable fun k : ℕ ↦
      (Real.log 2) ^ (-2 : ℤ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg zero_le_two _) (zalduendoSeq_nonneg _))
    (fun k ↦ ?_) hsum_inv_sq
  have hlog_le : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos zero_lt_two _
    calc ((k + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 1)) := by rw [Real.log_pow]
      _ ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) :=
          Real.log_le_log h2pos (by push_cast; linarith)
  have h1 : (2 : ℝ) ^ (k + 1) / (((2 ^ (k + 1) : ℕ) : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith
  have h2 : 1 / (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ 2 ≤
      (Real.log 2) ^ (-2 : ℤ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)
    have hlog_pos : 0 < Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) :=
      Real.log_pos (by push_cast; linarith)
    rw [zpow_neg, zpow_two, ← sq, one_div, one_div, ← mul_inv,
      inv_le_inv₀ (sq_pos_of_pos hlog_pos) (by positivity)]
    calc (Real.log 2) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2
        = (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by ring
      _ ≤ (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlog_le 2
  rw [zalduendoSeq_def, mul_one_div, div_mul_eq_div_mul_one_div]
  calc (2 : ℝ) ^ (k + 1) / (((2 ^ (k + 1) : ℕ) : ℝ) + 2) *
        (1 / (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ 2)
      ≤ 1 * ((Real.log 2) ^ (-2 : ℤ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = (Real.log 2) ^ (-2 : ℤ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := one_mul _

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Zalduendo's $c_0^*$ functional** $\varphi(x) = \sum_{n=0}^\infty a_n x_n$ in
`StrongDual 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜)`. -/
def zalduendoFunctional : StrongDual 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜) :=
  ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ
    ⟨fun n ↦ (zalduendoSeq n : 𝕜), memℓp_gen (by
      simpa only [RCLike.norm_ofReal, Real.norm_eq_abs, abs_of_nonneg (zalduendoSeq_nonneg _),
        ENNReal.toReal_one, Real.rpow_one] using summable_zalduendoSeq)⟩

/-- Defining evaluation formula `zalduendoFunctional 𝕜 f = ∑' n, (zalduendoSeq n : 𝕜) * f n`. -/
theorem zalduendoFunctional_apply (f : ZeroAtInftyContinuousMap ℕ 𝕜) :
    zalduendoFunctional 𝕜 f = ∑' n : ℕ, (zalduendoSeq n : 𝕜) * f n := by
  rw [zalduendoFunctional, ZeroAtInftyContinuousMap.dualEquiv_apply, lp.coe_mk]

/-- Evaluation on the unit coordinate vector `single n 1` equals `(zalduendoSeq n : 𝕜)`. -/
@[simp, grind =]
theorem zalduendoFunctional_apply_single_one (n : ℕ) :
    zalduendoFunctional 𝕜 (ZeroAtInftyContinuousMap.single n (1 : 𝕜)) = (zalduendoSeq n : 𝕜) := by
  rw [zalduendoFunctional, ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one, lp.coe_mk]

/-- The dual norm of `zalduendoFunctional 𝕜` equals `∑' n, zalduendoSeq n`. -/
theorem norm_zalduendoFunctional :
    ‖zalduendoFunctional 𝕜‖ = ∑' n : ℕ, zalduendoSeq n := by
  rw [ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one]
  refine tsum_congr fun n ↦ ?_
  rw [zalduendoFunctional_apply_single_one, RCLike.norm_ofReal,
    abs_of_nonneg (zalduendoSeq_nonneg n)]

/-- **Failure of sub-unit $\ell_s$-summability for Zalduendo's $c_0^*$ functional**:
for every `s ∈ (0, 1)`, the series `∑ n, ‖zalduendoFunctional 𝕜 (single n 1)‖ ^ s` diverges. -/
theorem not_summable_norm_zalduendoFunctional_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ Summable fun n : ℕ ↦
      ‖zalduendoFunctional 𝕜 (ZeroAtInftyContinuousMap.single n (1 : 𝕜))‖ ^ s := by
  let α : ℝ := (1 - s) / (2 * s)
  have hα_pos : 0 < α := div_pos (sub_pos.2 hs1) (by positivity)
  have hterm : ∀ n : ℕ, α ^ (2 * s) * (1 / ((n : ℝ) + 2)) ≤
      ‖zalduendoFunctional 𝕜 (ZeroAtInftyContinuousMap.single n (1 : 𝕜))‖ ^ s := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog_le : α * Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ α := by
      have hpow_pos : 0 < ((n : ℝ) + 2) ^ α := Real.rpow_pos_of_pos hn_pos α
      have h1 := Real.log_le_sub_one_of_pos hpow_pos
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hlog_sq :
        (Real.log ((n : ℝ) + 2)) ^ (2 * s) ≤ α ^ (-(2 * s)) * ((n : ℝ) + 2) ^ (1 - s) := by
      have hle' : Real.log ((n : ℝ) + 2) ≤ α⁻¹ * ((n : ℝ) + 2) ^ α := by
        rwa [← le_inv_mul_iff₀ hα_pos] at hlog_le
      have hrpow := Real.rpow_le_rpow hlog_pos.le hle' (by positivity : 0 ≤ 2 * s)
      rw [Real.mul_rpow (inv_nonneg.2 hα_pos.le) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le] at hrpow
      refine hrpow.trans_eq ?_
      congr 2
      dsimp only [α]
      field_simp [hs0.ne']
    have hden_le : ((n : ℝ) + 2) ^ s * (Real.log ((n : ℝ) + 2)) ^ (2 * s) ≤
        α ^ (-(2 * s)) * ((n : ℝ) + 2) := by
      calc ((n : ℝ) + 2) ^ s * (Real.log ((n : ℝ) + 2)) ^ (2 * s)
          ≤ ((n : ℝ) + 2) ^ s * (α ^ (-(2 * s)) * ((n : ℝ) + 2) ^ (1 - s)) :=
            mul_le_mul_of_nonneg_left hlog_sq (Real.rpow_nonneg hn_pos.le _)
        _ = α ^ (-(2 * s)) * (((n : ℝ) + 2) ^ s * ((n : ℝ) + 2) ^ (1 - s)) := by ring
        _ = α ^ (-(2 * s)) * ((n : ℝ) + 2) := by
            rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    have hnorm_eq : ‖zalduendoFunctional 𝕜 (ZeroAtInftyContinuousMap.single n (1 : 𝕜))‖ ^ s =
        1 / (((n : ℝ) + 2) ^ s * (Real.log ((n : ℝ) + 2)) ^ (2 * s)) := by
      rw [zalduendoFunctional_apply_single_one, RCLike.norm_ofReal,
        abs_of_nonneg (zalduendoSeq_nonneg n), zalduendoSeq_def, one_div,
        Real.inv_rpow (mul_nonneg hn_pos.le (sq_nonneg _)),
        Real.mul_rpow hn_pos.le (sq_nonneg _), ← one_div, ← Real.rpow_two (Real.log _),
        ← Real.rpow_mul hlog_pos.le, mul_comm 2 s]
    rw [hnorm_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul_id : α ^ (2 * s) * α ^ (-(2 * s)) = 1 := by
      rw [← Real.rpow_add hα_pos, add_neg_cancel, Real.rpow_zero]
    calc α ^ (2 * s) * (((n : ℝ) + 2) ^ s * (Real.log ((n : ℝ) + 2)) ^ (2 * s))
        ≤ α ^ (2 * s) * (α ^ (-(2 * s)) * ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hα_pos.le _)
      _ = 1 * ((n : ℝ) + 2) := by rw [← mul_assoc, hmul_id]
  intro hsum
  have hharm : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) := by
    have hc : Summable fun n : ℕ ↦ α ^ (2 * s) * (1 / ((n : ℝ) + 2)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum
    have hc' := hc.mul_left (α ^ (2 * s))⁻¹
    refine hc'.congr fun n ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hα_pos _).ne', one_mul]
  have hharm0 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) :=
    (summable_nat_add_iff 1).1 (hharm.congr fun n ↦ by push_cast; ring)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
    (hharm0.congr fun n ↦ by push_cast; ring))

end Zalduendo

/-! ### 3. General Two-Parameter $(q, s)$-Cotype -/

section QSCotype

private lemma piLp_norm_rpow' {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {r : ℝ≥0∞} (hr : 0 < r.toReal) (x : PiLp r G) :
    ‖x‖ ^ r.toReal = ∑ i : ι, ‖x.ofLp i‖ ^ r.toReal := by
  rw [PiLp.norm_eq_sum hr,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma piLp_norm_le_of_exponent_le' {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {p₁ p₂ : ℝ≥0∞} (hp₁ : p₁ ≠ 0) (hp₁₂ : p₁ ≤ p₂)
    (x : ∀ i, G i) : ‖WithLp.toLp p₂ x‖ ≤ ‖WithLp.toLp p₁ x‖ := by
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with _ | _
    · simp [PiLp.norm_nonneg']
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · rw [PiLp.norm_eq_ciSup]
    · have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
      refine ciSup_le fun i ↦ (Real.rpow_le_rpow_iff (norm_nonneg _)
        (PiLp.norm_nonneg' _) hp₁_pos).1 ?_
      rw [piLp_norm_rpow' hp₁_pos]
      exact Finset.single_le_sum
        (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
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
        (hN₁_pow ▸ Finset.single_le_sum
          (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i))
    have hsplit (t : ℝ) (ht : 0 ≤ t) :
        t ^ p₂.toReal = t ^ (p₂.toReal - p₁.toReal) * t ^ p₁.toReal := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hp₂_pos.ne'), sub_add_cancel]
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) hN₁_nn hp₂_pos).1 ?_
    rw [piLp_norm_rpow' hp₂_pos]
    calc ∑ i : ι, ‖(WithLp.toLp p₂ x).ofLp i‖ ^ p₂.toReal
        ≤ ∑ i : ι, N₁ ^ (p₂.toReal - p₁.toReal) * ‖x i‖ ^ p₁.toReal := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖x i‖ ^ p₂.toReal ≤ _
          rw [hsplit _ (norm_nonneg _)]
          gcongr; exact hle_coord i
      _ = N₁ ^ p₂.toReal := by rw [← Finset.mul_sum, hN₁_pow, ← hsplit _ hN₁_nn]

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

variable (E) in
/-- A seminormed abelian group `E` has **Rademacher $(q, s)$-cotype** with constant `C : ℝ≥0`
if every finite family `y : Fin n → E` satisfies
`‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine s y`.
When `s = 2`, this coincides with `TauCeti.HasCotype E q C`. -/
def HasQSCotype (q : ℝ≥0∞) (s : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine s y

/-- Defining formula for `BanachLocalTheory.HasQSCotype`. -/
theorem hasQSCotype_def (q : ℝ≥0∞) (s : ℝ) (C : ℝ≥0) :
    HasQSCotype E q s C ↔
      ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine s y :=
  Iff.rfl

/-- Equivalent `Iff` form of `BanachLocalTheory.HasQSCotype`. -/
theorem hasQSCotype_iff (q : ℝ≥0∞) (s : ℝ) (C : ℝ≥0) :
    HasQSCotype E q s C ↔
      ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine s y :=
  Iff.rfl

/-- For `s = 2`, `HasQSCotype E q 2 C` coincides with `TauCeti.HasCotype E q C`. -/
theorem hasQSCotype_two_iff_hasCotype (q : ℝ≥0∞) (C : ℝ≥0) :
    HasQSCotype E q 2 C ↔ HasCotype E q C := by
  simp only [hasQSCotype_iff, hasCotype_iff, rademacherMoment_two_eq_rademacherSecondMoment]

/-- The $(q, s)$-cotype inequality holds for families indexed by any finite type `ι`. -/
theorem HasQSCotype.norm_toLp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ≥0∞} {s : ℝ} {C : ℝ≥0} (h : HasQSCotype E q s C) (y : ι → E) :
    ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine s y := by
  let e := Fintype.equivFin ι
  have hy := h _ (y ∘ e.symm)
  rwa [rademacherMoment_comp_equiv_khintchine, PiLp.norm_toLp_comp_equiv] at hy

/-- A $(q, s)$-cotype constant may be enlarged. -/
theorem HasQSCotype.mono_const {q : ℝ≥0∞} {s : ℝ} {C C' : ℝ≥0}
    (h : HasQSCotype E q s C) (hC : C ≤ C') : HasQSCotype E q s C' := fun n y ↦
  (h n y).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hC)
    (rademacherMoment_nonneg_khintchine _ _))

/-- Enlarging `q` preserves `(q, s)`-cotype with the same constant (`0 < q`). -/
theorem HasQSCotype.mono_exponent {q q' : ℝ≥0∞} {s : ℝ} {C : ℝ≥0}
    (h : HasQSCotype E q s C) (hqq' : q ≤ q') (hq : 0 < q) : HasQSCotype E q' s C :=
  fun n y ↦ (piLp_norm_le_of_exponent_le' hq.ne' hqq' y).trans (h n y)

/-- Enlarging the Rademacher moment exponent `s ≤ s'` preserves `(q, s)`-cotype with the same
constant (`0 < s`). -/
theorem HasQSCotype.mono_moment {q : ℝ≥0∞} {s s' : ℝ} {C : ℝ≥0}
    (h : HasQSCotype E q s C) (hs : 0 < s) (hss' : s ≤ s') : HasQSCotype E q s' C := fun n y ↦
  (h n y).trans (mul_le_mul_of_nonneg_left (rademacherMoment_mono hs hss' y) C.val_nonneg)

/-- $(q, s)$-cotype passes along linear isometries with the same constant. -/
theorem HasQSCotype.of_linearIsometry {R : Type*} [Semiring R] [Module R E] [Module R F]
    {q : ℝ≥0∞} {s : ℝ} {C : ℝ≥0} (h : HasQSCotype F q s C) (f : E →ₗᵢ[R] F) :
    HasQSCotype E q s C := fun n y ↦ by
  have hR : rademacherMomentKhintchine s (fun i ↦ f (y i)) = rademacherMomentKhintchine s y := by
    rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine]
    congr 1
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    have hsum : ∑ i : Fin n, ε i • f (y i) = f (∑ i : Fin n, ε i • y i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Units.smul_def, Units.smul_def, map_zsmul]
    rw [hsum, f.norm_map]
  have hy : ‖WithLp.toLp q fun i ↦ f (y i)‖ = ‖WithLp.toLp q y‖ :=
    le_antisymm (PiLp.norm_mono fun _ ↦ by simp) (PiLp.norm_mono fun _ ↦ by simp)
  rw [← hy, ← hR]
  exact h n _

/-- Every real normed space has `(∞, 1)`-cotype with constant `1` (and hence `(∞, s)`-cotype with
constant `1` for all `s ≥ 1`). -/
theorem hasQSCotype_top_one [NormedSpace ℝ E] : HasQSCotype E ∞ 1 1 := fun n y ↦ by
  rw [PiLp.norm_eq_ciSup, NNReal.coe_one, one_mul]
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · simp
  refine ciSup_le fun k ↦ ?_
  let σ : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    Equiv.mulLeft (fun j ↦ if j = k then 1 else -1)
  have hsum_add (ε : Fin n → ℤˣ) :
      (∑ j : Fin n, ε j • y j) + ∑ j : Fin n, σ ε j • y j = (2 : ℝ) • (ε k • y k) := by
    rw [← Finset.sum_add_distrib, ← Fintype.sum_ite_eq' k fun j ↦ (2 : ℝ) • (ε j • y j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj; simp [σ, two_smul]
    · have hneg : (σ ε j) • y j = -(ε j • y j) := by
        simp [σ, hj, Units.smul_def]
      simp [hj, hneg]
  have hpt (ε : Fin n → ℤˣ) :
      2 * ‖y k‖ ≤ ‖∑ j : Fin n, ε j • y j‖ + ‖∑ j : Fin n, σ ε j • y j‖ := by
    have h2 : ‖(2 : ℝ) • (ε k • y k)‖ = 2 * ‖y k‖ := by
      rw [norm_smul, Real.norm_ofNat, norm_units_zsmul]
    rw [← h2, ← hsum_add ε]
    exact norm_add_le _ _
  have havg : 2 * ‖y k‖ ≤
      (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • y j‖) +
        𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, σ ε j • y j‖ := by
    calc 2 * ‖y k‖ = 𝔼 _ : Fin n → ℤˣ, (2 * ‖y k‖) :=
          (Finset.expect_const (Finset.univ_nonempty (α := Fin n → ℤˣ)) (2 * ‖y k‖)).symm
      _ ≤ 𝔼 ε : Fin n → ℤˣ, (‖∑ j : Fin n, ε j • y j‖ + ‖∑ j : Fin n, σ ε j • y j‖) :=
          Finset.expect_le_expect fun ε _ ↦ hpt ε
      _ = (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • y j‖) +
            𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, σ ε j • y j‖ := by
          rw [Finset.expect_add_distrib]
  have heq_avg : (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, σ ε j • y j‖) =
      𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • y j‖ :=
    Fintype.expect_equiv σ _ _ fun _ ↦ rfl
  have hr1 : rademacherMomentKhintchine 1 y = 𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • y j‖ := by
    rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    exact Finset.expect_congr rfl fun _ _ ↦ Real.rpow_one _
  rw [heq_avg, ← hr1] at havg
  linarith

/-- Every real normed space has `(∞, s)`-cotype with constant `1` for every `1 ≤ s`. -/
theorem hasQSCotype_top_of_one_le [NormedSpace ℝ E] {s : ℝ} (hs : 1 ≤ s) :
    HasQSCotype E ∞ s 1 :=
  (hasQSCotype_top_one (E := E)).mono_moment zero_lt_one hs

variable (E) in
/-- The **$(q, s)$-cotype constant**
$\mathsf{C}_{q, s}(E) = \inf \{ C \in [0, \infty] : \|y\|_{\ell_q(E)} \le C R_s(y)
\text{ for all } y \} \in [0, \infty]$ of a seminormed abelian group `E`. -/
def qsCotypeConst (q : ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : HasQSCotype E q s C), (C : ℝ≥0∞)

/-- Defining formula for `BanachLocalTheory.qsCotypeConst`. -/
theorem qsCotypeConst_def (q : ℝ≥0∞) (s : ℝ) :
    qsCotypeConst E q s = ⨅ (C : ℝ≥0) (_ : HasQSCotype E q s C), (C : ℝ≥0∞) := by
  rw [qsCotypeConst]

/-- Upper bound `qsCotypeConst E q s ≤ C` from any witnessing `HasQSCotype E q s C`. -/
theorem qsCotypeConst_le_of_hasQSCotype {q : ℝ≥0∞} {s : ℝ} {C : ℝ≥0}
    (h : HasQSCotype E q s C) : qsCotypeConst E q s ≤ C :=
  iInf₂_le C h

/-- Any `C : ℝ≥0` strictly exceeding `qsCotypeConst E q s` witnesses `HasQSCotype E q s C`. -/
theorem hasQSCotype_of_qsCotypeConst_lt {q : ℝ≥0∞} {s : ℝ} {C : ℝ≥0}
    (h : qsCotypeConst E q s < C) : HasQSCotype E q s C := by
  rw [qsCotypeConst_def, iInf_lt_iff] at h
  obtain ⟨C₀, hC₀⟩ := h
  rw [iInf_lt_iff] at hC₀
  obtain ⟨hC₀_witness, hC₀_lt⟩ := hC₀
  exact hC₀_witness.mono_const (ENNReal.coe_lt_coe.1 hC₀_lt).le

/-- Monotonicity of `qsCotypeConst` in the $\ell_q$-exponent: `q ≤ q'` implies
`qsCotypeConst E q' s ≤ qsCotypeConst E q s` (`0 < q`). -/
theorem qsCotypeConst_mono_exponent {q q' : ℝ≥0∞} {s : ℝ} (hqq' : q ≤ q') (hq : 0 < q) :
    qsCotypeConst E q' s ≤ qsCotypeConst E q s :=
  le_iInf₂ fun _ hC ↦ qsCotypeConst_le_of_hasQSCotype (hC.mono_exponent hqq' hq)

/-- Monotonicity of `qsCotypeConst` in the Rademacher moment exponent: `0 < s ≤ s'` implies
`qsCotypeConst E q s' ≤ qsCotypeConst E q s`. -/
theorem qsCotypeConst_mono_moment {q : ℝ≥0∞} {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') :
    qsCotypeConst E q s' ≤ qsCotypeConst E q s :=
  le_iInf₂ fun _ hC ↦ qsCotypeConst_le_of_hasQSCotype (hC.mono_moment hs hss')

/-- $(q, s)$-cotype constants do not increase under linear isometries: if `f : E →ₗᵢ[R] F`,
then `qsCotypeConst E q s ≤ qsCotypeConst F q s`. -/
theorem qsCotypeConst_le_of_linearIsometry {R : Type*} [Semiring R] [Module R E] [Module R F]
    {q : ℝ≥0∞} {s : ℝ} (f : E →ₗᵢ[R] F) :
    qsCotypeConst E q s ≤ qsCotypeConst F q s :=
  le_iInf₂ fun _ hC ↦ qsCotypeConst_le_of_hasQSCotype (hC.of_linearIsometry f)

/-- Every nontrivial normed abelian group has `1 ≤ qsCotypeConst E' q s` for `0 < q` and
`0 < s`, witnessed on `Fin 1 → E'` by any nonzero vector. -/
theorem one_le_qsCotypeConst {E' : Type*} [NormedAddCommGroup E'] [Nontrivial E']
    {q : ℝ≥0∞} {s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    1 ≤ qsCotypeConst E' q s := by
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E')
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have htest := hC 1 (fun _ ↦ v)
  have hr_one : rademacherMomentKhintchine s (fun _ : Fin 1 ↦ v) = ‖v‖ := by
    rw [rademacherMoment_def_khintchine]
    have hexp : (𝔼 ε : Fin 1 → ℤˣ, ‖∑ i : Fin 1, ε i • v‖ ^ s) = ‖v‖ ^ s := by
      have hterm (ε : Fin 1 → ℤˣ) : ‖∑ i : Fin 1, ε i • v‖ ^ s = ‖v‖ ^ s := by
        rw [Fin.sum_univ_one]
        rcases Int.units_eq_one_or (ε 0) with h1 | h1 <;> simp [h1]
      rw [Finset.expect_congr rfl fun ε _ ↦ hterm ε,
        Finset.expect_const (Finset.univ_nonempty (α := Fin 1 → ℤˣ))]
    rw [hexp, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hs.ne', Real.rpow_one]
  have hl_one : ‖WithLp.toLp q (fun _ : Fin 1 ↦ v)‖ = ‖v‖ := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [PiLp.norm_eq_ciSup]; simp
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
      rw [PiLp.norm_eq_sum hq_pos]
      simp [← Real.rpow_mul (norm_nonneg v), mul_inv_cancel₀ hq_pos.ne']
  rw [hl_one, hr_one] at htest
  have h1C : (1 : ℝ) ≤ C := by
    have hmul : 1 * ‖v‖ ≤ (C : ℝ) * ‖v‖ := by simpa using htest
    exact le_of_mul_le_mul_right hmul hv_pos
  exact_mod_cast h1C

/-- Exact evaluation `qsCotypeConst E' ∞ s = 1` for every nontrivial real normed space and
`1 ≤ s`. -/
theorem qsCotypeConst_top_eq_one {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [Nontrivial E'] {s : ℝ} (hs : 1 ≤ s) :
    qsCotypeConst E' ∞ s = 1 :=
  le_antisymm
    (by simpa using qsCotypeConst_le_of_hasQSCotype (hasQSCotype_top_of_one_le (E := E') hs))
    (one_le_qsCotypeConst (E' := E') (by simp) (zero_lt_one.trans_le hs))

end QSCotype

end BanachLocalTheory

end
