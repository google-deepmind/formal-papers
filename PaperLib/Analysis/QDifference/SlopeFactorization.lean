module

public import PaperLib.Analysis.QDifference.NonpositiveSlope

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Slope Factorization for $q$-Difference Operators

Analytic slope-factorization theory for linear $q$-difference operators with convergent
power-series and Laurent-series coefficients ($q \in \mathbb{R}$, $q > 1$), proved under standard
Lean axioms:

* `QDifference.exists_convergent_slope_split`: convergent Hensel slope-splitting theorem in
  $(\mathbb{C}\{x\})[\sigma_q]$.
* `QDifference.exists_pureSlope_factorization`: pure-slope analytic factorization into a
  nonpositive-slope factor and normalized pure-slope factors for each positive integer slope.
-/

public section

open HahnSeries LaurentSeries PowerSeries TauCeti
open scoped LaurentSeries PowerSeries

namespace QDifference

/-! ### Section 1: Convergent slope-splitting Hensel theorem -/

section ConvergentSlopeSplit

private lemma isConvergent_of_norm_coeff_le {f : ℂ⟦X⟧} {B R : ℝ} (hR : 0 < R)
    (hbound : ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ B * R ^ n) : f.IsConvergent := by
  rw [PowerSeries.isConvergent_iff]
  let r : NNReal := ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
  refine lt_of_lt_of_le (show (0 : ENNReal) < (r : ENNReal) by exact_mod_cast inv_pos.mpr hR)
    (PowerSeries.le_radius_of_bound B (r := r) fun n ↦ ?_)
  change ‖PowerSeries.coeff n f‖ * (R⁻¹) ^ n ≤ B
  calc ‖PowerSeries.coeff n f‖ * (R⁻¹) ^ n ≤ (B * R ^ n) * (R⁻¹) ^ n := by gcongr; exact hbound n
    _ = B * (R * R⁻¹) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = B := by rw [mul_inv_cancel₀ hR.ne', one_pow, mul_one]

private lemma exists_common_coeff_bound {d : ℕ} {b : ℕ → ℂ⟦X⟧} {g : ℂ⟦X⟧}
    (hb : ∀ j ≤ d, (b j).IsConvergent) (hg : g.IsConvergent) :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ (∀ n : ℕ, ‖PowerSeries.coeff n g‖ ≤ C * A ^ n) ∧
      (∀ j ≤ d, ∀ m : ℕ, ‖PowerSeries.coeff m (b j)‖ ≤ C * A ^ m) := by
  obtain ⟨Cg, Ag, hCg0, hAg0, hgb⟩ := hg.exists_bound
  have hball : ∀ j ∈ Finset.range (d + 1),
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧ ∀ m, ‖PowerSeries.coeff m (b j)‖ ≤ p.1 * p.2 ^ m :=
    fun j hj ↦ let ⟨Cj, Aj, h1, h2, h3⟩ :=
      (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).exists_bound
      ⟨(Cj, Aj), h1, h2, h3⟩
  choose f hf using hball
  have hne : (Finset.range (d + 1)).attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
  let C : ℝ := max 1 (max Cg
    ((Finset.range (d + 1)).attach.sup' hne fun j ↦ (f j.val j.property).1))
  let A : ℝ := max 1 (max Ag
    ((Finset.range (d + 1)).attach.sup' hne fun j ↦ (f j.val j.property).2))
  refine ⟨C, A, le_max_left _ _, le_max_left _ _, fun n ↦ (hgb n).trans (by
      have hC : Cg ≤ C := (le_max_left Cg _).trans (le_max_right 1 _)
      have hA : Ag ≤ A := (le_max_left Ag _).trans (le_max_right 1 _); gcongr), fun j hjd m ↦ ?_⟩
  have hjmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)
  have h1 := (hf j hjmem).1; have h2 := (hf j hjmem).2.1
  have hCjf : (f j hjmem).1 ≤ C :=
    (Finset.le_sup' (f := fun x : {x // x ∈ Finset.range (d + 1)} ↦ (f x.val x.property).1)
      (Finset.mem_attach _ ⟨j, hjmem⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAjf : (f j hjmem).2 ≤ A :=
    (Finset.le_sup' (f := fun x : {x // x ∈ Finset.range (d + 1)} ↦ (f x.val x.property).2)
      (Finset.mem_attach _ ⟨j, hjmem⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ((hf j hjmem).2.2 m).trans (by gcongr)

private lemma exists_pow_inv_le {q K ε : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, K * (q⁻¹) ^ n ≤ ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have htend : Filter.Tendsto (fun n : ℕ ↦ K * (q⁻¹) ^ n) Filter.atTop (nhds (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)).const_mul K
  rw [mul_zero] at htend; obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact ⟨N₀, fun n hn ↦ by
    have hd := hN₀ n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le⟩

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ k ∈ Finset.range n, f (k + 1) :=
  (Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm
                   exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma exists_powerSeries_of_nonneg_realAddVal {a : ℂ⸨X⸩}
    (ha : (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ a) : ∃ f : ℂ⟦X⟧, (f : ℂ⸨X⸩) = a :=
  TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun n hn ↦ by
    by_contra hne
    have h0n : (0 : ℝ) ≤ (n : ℝ) := WithTop.coe_le_coe.mp
      (ha.trans (LaurentSeries.realAddVal_le_of_coeff_ne_zero hne))
    linarith [show (n : ℝ) < 0 by exact_mod_cast hn]

private lemma sq_succ_le_four_mul_two_pow (m : ℕ) :
    ((m + 1 : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ m := by
  have hnat : ∀ n : ℕ, (n + 1) ^ 2 ≤ 4 * 2 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | n
      · norm_num
      · norm_num
      · have hsq : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
          have : 2 * (n + 3) ^ 2 = (n + 4) ^ 2 + (n ^ 2 + 4 * n + 2) := by ring
          omega
        calc (n + 1 + 1 + 1 + 1) ^ 2 = (n + 4) ^ 2 := by ring
          _ ≤ 2 * (n + 3) ^ 2 := hsq
          _ ≤ 2 * (4 * 2 ^ (n + 2)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (n + 2 + 1) := by rw [pow_succ]; ring
  exact_mod_cast hnat m

private lemma sum_inv_succ_sq_le (k : ℕ) :
    ∑ u ∈ Finset.Icc 1 k, (1 : ℝ) / ((u : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), show ((k + 1 : ℕ) : ℝ) + 1 =
      (k : ℝ) + 2 by push_cast; ring]
    have hstep : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      rw [show (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith

private lemma sum_inv_sq_conv_le (m : ℕ) :
    ∑ u ∈ Finset.Icc 1 (m - 1),
        (1 : ℝ) / ((((u : ℝ) + 1) ^ 2) * ((((m - u : ℕ) : ℝ) + 1) ^ 2)) ≤
      8 / ((m : ℝ) + 1) ^ 2 := by
  have hterm : ∀ u ∈ Finset.Icc 1 (m - 1),
      (1 : ℝ) / ((((u : ℝ) + 1) ^ 2) * ((((m - u : ℕ) : ℝ) + 1) ^ 2)) ≤
        (4 / ((m : ℝ) + 1) ^ 2) *
          (1 / ((u : ℝ) + 1) ^ 2 + 1 / (((m - u : ℕ) : ℝ) + 1) ^ 2) := by
    intro u hu
    have hu1 := (Finset.mem_Icc.mp hu).1; have hum := (Finset.mem_Icc.mp hu).2
    have hcast : ((m - u : ℕ) : ℝ) = (m : ℝ) - (u : ℝ) := Nat.cast_sub (by omega)
    have haux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : ((m : ℝ) + 1) / 2 ≤ a) :
        1 / (a ^ 2 * b ^ 2) ≤ (4 / ((m : ℝ) + 1) ^ 2) * (1 / a ^ 2 + 1 / b ^ 2) := by
      have hdiv : 1 / a ^ 2 ≤ 4 / ((m : ℝ) + 1) ^ 2 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      calc 1 / (a ^ 2 * b ^ 2) = (1 / a ^ 2) * (1 / b ^ 2) := by rw [one_div_mul_one_div]
        _ ≤ (4 / ((m : ℝ) + 1) ^ 2) * (1 / b ^ 2) := by gcongr
        _ ≤ (4 / ((m : ℝ) + 1) ^ 2) * (1 / a ^ 2 + 1 / b ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / a ^ 2 by positivity]
    by_cases hhalf : ((m : ℝ) + 1) / 2 ≤ (u : ℝ) + 1
    · exact haux _ _ (by positivity) (by positivity) hhalf
    · rw [mul_comm (((u : ℝ) + 1) ^ 2), add_comm (1 / ((u : ℝ) + 1) ^ 2)]
      exact haux _ _ (by positivity) (by positivity) (by linarith)
  have hsymm : ∑ u ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (((m - u : ℕ) : ℝ) + 1) ^ 2 =
      ∑ v ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((v : ℝ) + 1) ^ 2 :=
    Finset.sum_bij (fun u _ ↦ m - u)
      (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
      (fun u₁ hu₁ u₂ hu₂ h ↦ by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
      (fun v hv ↦ by
        simp only [Finset.mem_Icc] at hv
        exact ⟨m - v, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hle1 : ∑ u ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((u : ℝ) + 1) ^ 2 ≤ 1 := by
    linarith [sum_inv_succ_sq_le (m - 1), show (0 : ℝ) ≤ 1 / (((m - 1 : ℕ) : ℝ) + 1) by positivity]
  calc _ ≤ ∑ u ∈ Finset.Icc 1 (m - 1), (4 / ((m : ℝ) + 1) ^ 2) *
          (1 / ((u : ℝ) + 1) ^ 2 + 1 / (((m - u : ℕ) : ℝ) + 1) ^ 2) := Finset.sum_le_sum hterm
    _ = (4 / ((m : ℝ) + 1) ^ 2) *
          ((∑ u ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((u : ℝ) + 1) ^ 2) +
            (∑ u ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (((m - u : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 / ((m : ℝ) + 1) ^ 2) * (1 + 1) := by rw [hsymm]; gcongr
    _ = 8 / ((m : ℝ) + 1) ^ 2 := by ring

private lemma hensel_quad_conv_bound {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (m : ℕ)
    (f g w : ℕ → ℂ)
    (hf : ∀ u ∈ Finset.Icc 1 (m - 1), ‖f u‖ ≤ B * R ^ (u - 1) / ((u : ℝ) + 1) ^ 2)
    (hg : ∀ u ∈ Finset.Icc 1 (m - 1),
      ‖g u‖ ≤ B * R ^ (m - u - 1) / (((m - u : ℕ) : ℝ) + 1) ^ 2)
    (hw : ∀ u ∈ Finset.Icc 1 (m - 1), ‖w u‖ ≤ 1) :
    ‖∑ u ∈ Finset.Icc 1 (m - 1), f u * w u * g u‖ ≤
      B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ u ∈ Finset.Icc 1 (m - 1),
          (B * R ^ (u - 1) / ((u : ℝ) + 1) ^ 2) * 1 *
            (B * R ^ (m - u - 1) / (((m - u : ℕ) : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun u hu ↦ by
          rw [norm_mul, norm_mul]; have := hf u hu; have := hg u hu; have := hw u hu; gcongr
    _ = B ^ 2 * R ^ (m - 2) * ∑ u ∈ Finset.Icc 1 (m - 1),
          (1 : ℝ) / ((((u : ℝ) + 1) ^ 2) * ((((m - u : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu1 := (Finset.mem_Icc.mp hu).1; have hum := (Finset.mem_Icc.mp hu).2
        rw [← show R ^ (u - 1) * R ^ (m - u - 1) = R ^ (m - 2) by rw [← pow_add]; congr 1; omega]
        field_simp
    _ ≤ B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2) := by gcongr; exact sum_inv_sq_conv_le m

private noncomputable def henselQtRhs (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ)
    (prev : ℕ → (ℕ → ℂ) × (ℕ → ℂ)) (cur : ℕ → ℂ) (m k : ℕ) : ℂ :=
  (a d 0)⁻¹ *
    (a (d + k) m -
      (∑ i ∈ Finset.range d,
        if d + k - i ≤ e then
          a i 0 * ((q : ℂ) ^ (-(((d - i) * m : ℕ) : ℤ))) * cur (d + k - i)
        else 0) -
      (∑ i ∈ Finset.range (d + 1),
        if d + k - i ≤ e then
          ∑ u ∈ Finset.Icc 1 (m - 1),
            (prev u).2 i * ((q : ℂ) ^ (-(((d - i) * (m - u) : ℕ) : ℤ))) *
              (prev (m - u)).1 (d + k - i)
        else 0))

private noncomputable def henselQtRow (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ)
    (prev : ℕ → (ℕ → ℂ) × (ℕ → ℂ)) (m : ℕ) : ℕ → (ℕ → ℂ)
  | 0 => fun _ ↦ 0
  | step + 1 =>
    let cur := henselQtRow q d e a prev m step
    Function.update cur (e - step) (henselQtRhs q d e a prev cur m (e - step))

private noncomputable def henselPRow (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ)
    (prev : ℕ → (ℕ → ℂ) × (ℕ → ℂ)) (qtCur : ℕ → ℂ) (m r : ℕ) : ℂ :=
  if r ≤ d then
    a r m -
      (∑ k ∈ Finset.Icc 1 (min r e),
        a (r - k) 0 * ((q : ℂ) ^ (-(((d - (r - k)) * m : ℕ) : ℤ))) * qtCur k) -
      (∑ k ∈ Finset.Icc 1 (min r e),
        ∑ u ∈ Finset.Icc 1 (m - 1),
          (prev u).2 (r - k) * ((q : ℂ) ^ (-(((d - (r - k)) * (m - u) : ℕ) : ℤ))) *
            (prev (m - u)).1 k)
  else 0

private noncomputable def henselState (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ) :
    ℕ → (ℕ → ℂ) × (ℕ → ℂ) :=
  Nat.strongRec fun m ih ↦
    if m = 0 then (fun _ ↦ 0, fun r ↦ if r ≤ d then a r 0 else 0)
    else
      let prev : ℕ → (ℕ → ℂ) × (ℕ → ℂ) := fun u ↦ if h : u < m then ih u h else (0, 0)
      let qtCur := henselQtRow q d e a prev m e
      (qtCur, henselPRow q d e a prev qtCur m)

private lemma henselQtRow_stable (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ)
    (prev : ℕ → (ℕ → ℂ) × (ℕ → ℂ)) (m s₁ s₂ k : ℕ) (hs : s₁ ≤ s₂) (hk : e - s₁ < k) :
    henselQtRow q d e a prev m s₂ k = henselQtRow q d e a prev m s₁ k := by
  induction s₂ with
  | zero =>
    have hs1 : s₁ = 0 := by omega
    subst hs1; rfl
  | succ s ih =>
    by_cases h : s₁ = s + 1
    · subst h; rfl
    · simp only [henselQtRow]; rw [Function.update_of_ne (by omega)]; exact ih (by omega)

private lemma henselState_zero (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ) :
    henselState q d e a 0 = (fun _ ↦ 0, fun r ↦ if r ≤ d then a r 0 else 0) := by
  rw [henselState, Nat.strongRec]; simp

private lemma henselState_succ (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    henselState q d e a m =
      let prev := fun u ↦ if u < m then henselState q d e a u else (0, 0)
      let qtCur := henselQtRow q d e a prev m e
      (qtCur, henselPRow q d e a prev qtCur m) := by
  conv_lhs => rw [henselState, Nat.strongRec]
  simp only [show m ≠ 0 by omega, ↓reduceIte]; rfl

private lemma henselState_qt_eq (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ) {m k : ℕ}
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hke : k ≤ e) :
    (henselState q d e a m).1 k =
      (a d 0)⁻¹ *
        (a (d + k) m -
          (∑ i ∈ Finset.range d,
            if d + k - i ≤ e then
              a i 0 * ((q : ℂ) ^ (-(((d - i) * m : ℕ) : ℤ))) *
                (henselState q d e a m).1 (d + k - i)
            else 0) -
          (∑ i ∈ Finset.range (d + 1),
            if d + k - i ≤ e then
              ∑ u ∈ Finset.Icc 1 (m - 1),
                (henselState q d e a u).2 i *
                  ((q : ℂ) ^ (-(((d - i) * (m - u) : ℕ) : ℤ))) *
                  (henselState q d e a (m - u)).1 (d + k - i)
            else 0)) := by
  rw [henselState_succ q d e a m hm]; dsimp only
  set s := e - k
  rw [henselQtRow_stable q d e a _ m (s + 1) e k (by omega) (by omega)]
  simp only [henselQtRow, show e - s = k by omega, Function.update_self]; unfold henselQtRhs
  congr 1; congr 1
  · congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid := Finset.mem_range.mp hi
    split_ifs with hle
    · congr 1; exact (henselQtRow_stable q d e a _ m s e (d + k - i) (by omega) (by omega)).symm
    · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hle
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have := (Finset.mem_Icc.mp hu).1; have := (Finset.mem_Icc.mp hu).2
      simp [show u < m by omega, show m - u < m by omega]
    · rfl

private lemma henselState_p_eq (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ d) :
    (henselState q d e a m).2 r =
      a r m -
        (∑ k ∈ Finset.Icc 1 (min r e),
          a (r - k) 0 * ((q : ℂ) ^ (-(((d - (r - k)) * m : ℕ) : ℤ))) *
            (henselState q d e a m).1 k) -
        (∑ k ∈ Finset.Icc 1 (min r e),
          ∑ u ∈ Finset.Icc 1 (m - 1),
            (henselState q d e a u).2 (r - k) *
              ((q : ℂ) ^ (-(((d - (r - k)) * (m - u) : ℕ) : ℤ))) *
              (henselState q d e a (m - u)).1 k) := by
  rw [henselState_succ q d e a m hm]; dsimp only [henselPRow]
  simp only [hr, ↓reduceIte]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  have := (Finset.mem_Icc.mp hu).1; have := (Finset.mem_Icc.mp hu).2
  simp [show u < m by omega, show m - u < m by omega]

private lemma henselState_p_out (q : ℝ) (d e : ℕ) (a : ℕ → ℕ → ℂ) (m r : ℕ) (hr : d < r) :
    (henselState q d e a m).2 r = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [henselState_zero]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [henselState_succ q d e a m hm]; dsimp only [henselPRow]
    exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma norm_real_zpow_neg {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    ‖(q : ℂ) ^ (-(n : ℤ))‖ = (q⁻¹) ^ n := by
  rw [zpow_neg, norm_inv, zpow_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hq0.le, ← inv_pow]

private lemma hensel_combine_three {x y z T : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hx : ‖T‖ * ‖x‖ ≤ (1 / 4) * M) (hy : ‖T‖ * ‖y‖ ≤ (1 / 4) * M)
    (hz : ‖T‖ * ‖z‖ ≤ (1 / 4) * M) :
    ‖T * (x - y - z)‖ ≤ M := by
  rw [norm_mul]
  calc ‖T‖ * ‖x - y - z‖ ≤ ‖T‖ * (‖x‖ + ‖y‖ + ‖z‖) := by
        gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = ‖T‖ * ‖x‖ + ‖T‖ * ‖y‖ + ‖T‖ * ‖z‖ := by ring
    _ ≤ M := by linarith

private lemma hensel_qt_step_bound {q : ℝ} (hq : 1 < q) {d e m k : ℕ} {a : ℕ → ℕ → ℂ}
    {C R₀ B R : ℝ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hke : k ≤ e) (hB : 0 < B) (hR : 1 ≤ R)
    (hMa_c : (∑ i ∈ Finset.range (d + 1), ‖a i 0‖) / ‖a d 0‖ * (q⁻¹) ^ m ≤ 1 / 4)
    (hB_c : 32 * C * R₀ / ‖a d 0‖ ≤ B) (hR_c : 32 * ((d : ℝ) + 1) * B / ‖a d 0‖ ≤ R)
    (ha_m : ‖a (d + k) m‖ ≤ 8 * C * R₀ * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2)
    (hqt_hi : ∀ l, k < l → l ≤ e →
      ‖(henselState q d e a m).1 l‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2)
    (hprev : ∀ u < m, 1 ≤ u →
      (∀ l, 1 ≤ l → l ≤ e → ‖(henselState q d e a u).1 l‖ ≤ B * R ^ (u - 1) / ((u : ℝ) + 1) ^ 2) ∧
      (∀ r ≤ d, ‖(henselState q d e a u).2 r‖ ≤ B * R ^ (u - 1) / ((u : ℝ) + 1) ^ 2)) :
    ‖(henselState q d e a m).1 k‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqinv_nn : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hqinv_le : q⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hq).le
  set c₀ : ℝ := ‖a d 0‖; set Ma : ℝ := ∑ i ∈ Finset.range (d + 1), ‖a i 0‖
  set T : ℝ := B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2
  rw [henselState_qt_eq q d e a hm hk1 hke]
  refine hensel_combine_three (by positivity) ?_ ?_ ?_
  · rw [norm_inv]
    calc c₀⁻¹ * ‖a (d + k) m‖ ≤ c₀⁻¹ * (8 * C * R₀ * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) := by gcongr
      _ = (8 * C * R₀ / c₀) * (R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) := by ring
      _ ≤ ((1 / 4) * B) * (R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [show 8 * C * R₀ / c₀ =
            (1 / 4) * (32 * C * R₀ / c₀) by ring]) (by positivity)
      _ = (1 / 4) * T := by ring
  · rw [norm_inv]
    have hsum : ‖∑ i ∈ Finset.range d, if d + k - i ≤ e then
        a i 0 * ((q : ℂ) ^ (-(((d - i) * m : ℕ) : ℤ))) * (henselState q d e a m).1 (d + k - i)
        else 0‖ ≤ Ma * (q⁻¹) ^ m * T := by
      calc _ ≤ ∑ i ∈ Finset.range d, ‖a i 0‖ * ((q⁻¹) ^ m * T) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i hi ↦ by
              have hid := Finset.mem_range.mp hi
              split_ifs with hle
              · rw [norm_mul, norm_mul, norm_real_zpow_neg hq0, mul_assoc]
                have hqpow : (q⁻¹) ^ ((d - i) * m) ≤ (q⁻¹) ^ m :=
                  pow_le_pow_of_le_one hqinv_nn hqinv_le (Nat.le_mul_of_pos_left m (by omega))
                have := hqt_hi (d + k - i) (by omega) hle; gcongr
              · rw [norm_zero]; positivity
        _ = (∑ i ∈ Finset.range d, ‖a i 0‖) * ((q⁻¹) ^ m * T) := (Finset.sum_mul _ _ _).symm
        _ ≤ Ma * ((q⁻¹) ^ m * T) := by
            gcongr; exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.le_succ d)) fun _ _ _ ↦ norm_nonneg _
        _ = Ma * (q⁻¹) ^ m * T := by ring
    calc c₀⁻¹ * ‖_‖ ≤ c₀⁻¹ * (Ma * (q⁻¹) ^ m * T) := by gcongr
      _ = (Ma / c₀ * (q⁻¹) ^ m) * T := by ring
      _ ≤ (1 / 4) * T := mul_le_mul_of_nonneg_right hMa_c (by positivity)
  · rw [norm_inv]
    by_cases hm1 : m = 1
    · subst hm1
      have hz : (∑ i ∈ Finset.range (d + 1), if d + k - i ≤ e then
          ∑ u ∈ Finset.Icc 1 (1 - 1), (henselState q d e a u).2 i *
            ((q : ℂ) ^ (-(((d - i) * (1 - u) : ℕ) : ℤ))) *
            (henselState q d e a (1 - u)).1 (d + k - i) else 0) = 0 := by simp
      rw [hz, norm_zero, mul_zero]; positivity
    · have hRm : R ^ (m - 1) = R * R ^ (m - 2) := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      have hsum_i : ‖∑ i ∈ Finset.range (d + 1), if d + k - i ≤ e then
          ∑ u ∈ Finset.Icc 1 (m - 1), (henselState q d e a u).2 i *
            ((q : ℂ) ^ (-(((d - i) * (m - u) : ℕ) : ℤ))) *
            (henselState q d e a (m - u)).1 (d + k - i) else 0‖ ≤
          ((d : ℝ) + 1) * (B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2)) :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i hi ↦ by
          have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          split_ifs with hle
          · exact hensel_quad_conv_bound hB.le (by linarith) m
              (fun u ↦ (henselState q d e a u).2 i)
              (fun u ↦ (henselState q d e a (m - u)).1 (d + k - i))
              (fun u ↦ (q : ℂ) ^ (-(((d - i) * (m - u) : ℕ) : ℤ)))
              (fun u hu ↦ (hprev u (by have := (Finset.mem_Icc.mp hu).2; omega)
                (Finset.mem_Icc.mp hu).1).2 i hid)
              (fun u hu ↦ (hprev (m - u) (by have := (Finset.mem_Icc.mp hu).1; omega)
                (by have := (Finset.mem_Icc.mp hu).2; omega)).1 (d + k - i) (by omega) hle)
              (fun u _ ↦ by rw [norm_real_zpow_neg hq0]; exact pow_le_one₀ hqinv_nn hqinv_le)
          · rw [norm_zero]; positivity).trans (by simp)
      calc c₀⁻¹ * ‖_‖ ≤ c₀⁻¹ * (((d : ℝ) + 1) * (B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2))) :=
            by gcongr
        _ = (8 * ((d : ℝ) + 1) * B / c₀) * (B * R ^ (m - 2) / ((m : ℝ) + 1) ^ 2) := by ring
        _ ≤ ((1 / 4) * R) * (B * R ^ (m - 2) / ((m : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith [show 8 * ((d : ℝ) + 1) * B / c₀ =
              (1 / 4) * (32 * ((d : ℝ) + 1) * B / c₀) by ring]) (by positivity)
        _ = (1 / 4) * (B * (R * R ^ (m - 2)) / ((m : ℝ) + 1) ^ 2) := by ring
        _ = (1 / 4) * T := by rw [← hRm]

private lemma hensel_p_step_bound {q : ℝ} (hq : 1 < q) {d e m r : ℕ} {a : ℕ → ℕ → ℂ}
    {C R₀ B R : ℝ} (hm : 1 ≤ m) (hrd : r ≤ d) (hB : 0 < B) (hR : 1 ≤ R)
    (hMa_1 : (∑ i ∈ Finset.range (d + 1), ‖a i 0‖) * (q⁻¹) ^ m ≤ 1 / 4)
    (hB_1 : 32 * C * R₀ ≤ B) (hR_1 : 32 * ((d : ℝ) + 1) * B ≤ R)
    (ha_m : ‖a r m‖ ≤ 8 * C * R₀ * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2)
    (hqt_m : ∀ k, 1 ≤ k → k ≤ e →
      ‖(henselState q d e a m).1 k‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2)
    (hprev : ∀ u < m, 1 ≤ u →
      (∀ l, 1 ≤ l → l ≤ e → ‖(henselState q d e a u).1 l‖ ≤ B * R ^ (u - 1) / ((u : ℝ) + 1) ^ 2) ∧
      (∀ j ≤ d, ‖(henselState q d e a u).2 j‖ ≤ B * R ^ (u - 1) / ((u : ℝ) + 1) ^ 2)) :
    ‖(henselState q d e a m).2 r‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqinv_nn : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hqinv_le : q⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hq).le
  set Ma : ℝ := ∑ i ∈ Finset.range (d + 1), ‖a i 0‖
  set T : ℝ := B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2
  rw [henselState_p_eq q d e a hm hrd, ← one_mul (_ - _ - _)]
  refine hensel_combine_three (M := T) (by positivity) ?_ ?_ ?_
  · rw [norm_one, one_mul]
    calc ‖a r m‖ ≤ 8 * C * R₀ * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 := ha_m
      _ = (8 * C * R₀) * (R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) := by ring
      _ ≤ ((1 / 4) * B) * (R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 4) * T := by ring
  · rw [norm_one, one_mul]
    have hsum_a : ∑ k ∈ Finset.Icc 1 (min r e), ‖a (r - k) 0‖ ≤ Ma := by
      rw [← Finset.sum_image (f := fun i ↦ ‖a i 0‖) (g := fun k ↦ r - k) (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ norm_nonneg _)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (min r e), ‖a (r - k) 0‖ * ((q⁻¹) ^ m * T) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ by
            have hk1 := (Finset.mem_Icc.mp hk).1; have hkmin := (Finset.mem_Icc.mp hk).2
            rw [norm_mul, norm_mul, norm_real_zpow_neg hq0, mul_assoc]
            have hqpow : (q⁻¹) ^ ((d - (r - k)) * m) ≤ (q⁻¹) ^ m :=
              pow_le_pow_of_le_one hqinv_nn hqinv_le (Nat.le_mul_of_pos_left m (by omega))
            have := hqt_m k hk1 (le_trans hkmin (min_le_right _ _)); gcongr
      _ = (∑ k ∈ Finset.Icc 1 (min r e), ‖a (r - k) 0‖) * ((q⁻¹) ^ m * T) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Ma * ((q⁻¹) ^ m * T) := by gcongr
      _ = (Ma * (q⁻¹) ^ m) * T := by ring
      _ ≤ (1 / 4) * T := mul_le_mul_of_nonneg_right hMa_1 (by positivity)
  · rw [norm_one, one_mul]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
        Finset.sum_empty, Finset.sum_const_zero, norm_zero]; positivity
    · have hRm : R ^ (m - 1) = R * R ^ (m - 2) := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      have hcard : ((Finset.Icc 1 (min r e)).card : ℝ) ≤ (d : ℝ) + 1 := by
        exact_mod_cast (show (Finset.Icc 1 (min r e)).card ≤ d + 1 by rw [Nat.card_Icc]; omega)
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _k ∈ Finset.Icc 1 (min r e), (B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2)) :=
            Finset.sum_le_sum fun k hk ↦
              hensel_quad_conv_bound hB.le (by linarith) m
                (fun u ↦ (henselState q d e a u).2 (r - k))
                (fun u ↦ (henselState q d e a (m - u)).1 k)
                (fun u ↦ (q : ℂ) ^ (-(((d - (r - k)) * (m - u) : ℕ) : ℤ)))
                (fun u hu ↦ (hprev u (by have := (Finset.mem_Icc.mp hu).2; omega)
                  (Finset.mem_Icc.mp hu).1).2 (r - k) (by omega))
                (fun u hu ↦ (hprev (m - u) (by have := (Finset.mem_Icc.mp hu).1; omega)
                  (by have := (Finset.mem_Icc.mp hu).2; omega)).1 k
                  (Finset.mem_Icc.mp hk).1 (le_trans (Finset.mem_Icc.mp hk).2 (min_le_right _ _)))
                (fun u _ ↦ by rw [norm_real_zpow_neg hq0]; exact pow_le_one₀ hqinv_nn hqinv_le)
        _ = ((Finset.Icc 1 (min r e)).card : ℝ) *
              (B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2)) := by simp
        _ ≤ ((d : ℝ) + 1) * (B ^ 2 * R ^ (m - 2) * (8 / ((m : ℝ) + 1) ^ 2)) := by gcongr
        _ = (8 * ((d : ℝ) + 1) * B) * (B * R ^ (m - 2) / ((m : ℝ) + 1) ^ 2) := by ring
        _ ≤ ((1 / 4) * R) * (B * R ^ (m - 2) / ((m : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 4) * (B * (R * R ^ (m - 2)) / ((m : ℝ) + 1) ^ 2) := by ring
        _ = (1 / 4) * T := by rw [← hRm]

private lemma hensel_majorant_bound {q : ℝ} (hq : 1 < q) {d e : ℕ} {a : ℕ → ℕ → ℂ}
    {C R₀ : ℝ} (hC1 : 1 ≤ C) (hR0 : 1 ≤ R₀)
    (ha_bound : ∀ j ≤ d + e, ∀ m : ℕ, ‖a j m‖ ≤ C * R₀ ^ m) :
    ∃ B R : ℝ, 1 ≤ B ∧ 1 ≤ R ∧
      ∀ m ≥ 1,
        (∀ k, 1 ≤ k → k ≤ e →
          ‖(henselState q d e a m).1 k‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) ∧
        (∀ r ≤ d,
          ‖(henselState q d e a m).2 r‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) := by
  set c₀ : ℝ := ‖a d 0‖; set Ma : ℝ := ∑ i ∈ Finset.range (d + 1), ‖a i 0‖
  set K : ℝ := max (Ma / c₀) Ma
  obtain ⟨M₁, hM₁⟩ := exists_pow_inv_le hq (K := K)
    (le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (le_max_right _ _))
    (by norm_num : (0 : ℝ) < 1 / 4)
  set M₀ : ℕ := max 1 M₁
  have hM₀ : ∀ m ≥ M₀, K * (q⁻¹) ^ m ≤ 1 / 4 := fun m hm ↦ hM₁ m ((le_max_right 1 M₁).trans hm)
  let rowNorm : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ 2 *
    ((∑ k ∈ Finset.range (e + 1), ‖(henselState q d e a m).1 k‖) +
      (∑ r ∈ Finset.range (d + 1), ‖(henselState q d e a m).2 r‖))
  have hrow_nn (m : ℕ) : 0 ≤ rowNorm m := mul_nonneg (sq_nonneg _)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let B : ℝ := max 1 (max (32 * C * R₀ / c₀) (max (32 * C * R₀) (∑ m ∈ Finset.range M₀, rowNorm m)))
  let R : ℝ := max (2 * R₀) (max (32 * ((d : ℝ) + 1) * B / c₀) (32 * ((d : ℝ) + 1) * B))
  have hB1 : 1 ≤ B := le_max_left _ _; have hR_2R0 : 2 * R₀ ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := by linarith
  have ha_step : ∀ j ≤ d + e, ∀ m ≥ 1,
      ‖a j m‖ ≤ 8 * C * R₀ * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 := fun j hj m hm ↦ by
    have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have h1 : C * R₀ ^ m ≤ 2 * C * R₀ * R ^ (m - 1) / (2 : ℝ) ^ m := by
      have hpow : R₀ ^ m ≤ R₀ * (R / 2) ^ (m - 1) := by
        conv_lhs => rw [hm_sub, pow_succ']
        gcongr; linarith
      rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by conv_lhs => rw [hm_sub, pow_succ']]
      calc C * R₀ ^ m ≤ C * (R₀ * (R / 2) ^ (m - 1)) := by gcongr
        _ = 2 * C * R₀ * R ^ (m - 1) / (2 * (2 : ℝ) ^ (m - 1)) := by rw [div_pow]; field_simp
    have h2 : 2 * C * R₀ * R ^ (m - 1) / (2 : ℝ) ^ m ≤
        8 * C * R₀ * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := sq_succ_le_four_mul_two_pow m
      calc _ ≤ 2 * C * R₀ * R ^ (m - 1) * (4 * (2 : ℝ) ^ m) := by gcongr
        _ = 8 * C * R₀ * R ^ (m - 1) * (2 : ℝ) ^ m := by ring
    exact (ha_bound j hj m).trans (h1.trans h2)
  refine ⟨B, R, hB1, hR1, fun m hm ↦ ?_⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hmM : m < M₀
    · have hBm : rowNorm m ≤ B :=
        (Finset.single_le_sum (fun u _ ↦ hrow_nn u) (Finset.mem_range.mpr hmM)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hfin {x : ℝ} (hx : ((m : ℝ) + 1) ^ 2 * x ≤ rowNorm m) :
          x ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr <| by
          calc x * ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) ^ 2 * x := by ring
            _ ≤ B := hx.trans hBm
            _ ≤ B * R ^ (m - 1) := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hR1)
      refine ⟨fun k _ hke ↦ hfin (mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))) (sq_nonneg _)),
        fun r hrd ↦ hfin (mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))) (sq_nonneg _))⟩
    · push Not at hmM
      have hKm := hM₀ m hmM
      have hqt_all : ∀ t ≤ e, ∀ k, e < k + t → 1 ≤ k → k ≤ e →
          ‖(henselState q d e a m).1 k‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 := by
        intro t; induction t with
        | zero => intro _ k hgt _ hke; omega
        | succ t iht =>
          intro hte k hgt hk1 hke
          by_cases hgt' : e < k + t
          · exact iht (by omega) k hgt' hk1 hke
          · exact hensel_qt_step_bound hq hm hk1 hke (by linarith) hR1
              ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hKm)
              ((le_max_left _ _).trans (le_max_right _ _))
              ((le_max_left _ _).trans (le_max_right _ _))
              (ha_step (d + k) (by omega) m hm)
              (fun l hkl hle ↦ iht (by omega) l (by omega) (by omega) hle) ih
      have hqt_m : ∀ k, 1 ≤ k → k ≤ e →
          ‖(henselState q d e a m).1 k‖ ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2 :=
        fun k hk1 hke ↦ hqt_all e le_rfl k (by omega) hk1 hke
      exact ⟨hqt_m, fun r hrd ↦ hensel_p_step_bound hq hm hrd (by linarith) hR1
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hKm)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans (le_max_right _ _))
        (ha_step r (by omega) m hm) hqt_m ih⟩

private lemma coe_convergentRescale_iterate {q : ℂˣ} (i : ℕ)
    (f : PowerSeries.convergentSubalgebra ℂ) :
    (((PowerSeries.convergentRescale (K := ℂ) q).toAlgHom^[i] f :
        PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) =
      PowerSeries.rescale ((q : ℂ) ^ i) (f : ℂ⟦X⟧) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (((PowerSeries.convergentRescale (K := ℂ) q)
      (((PowerSeries.convergentRescale (K := ℂ) q).toAlgHom^[i] f)) :
        PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) = _
    rw [PowerSeries.coe_convergentRescale, ih]
    ext n; simp only [PowerSeries.coeff_rescale]; rw [pow_succ', mul_pow, mul_assoc]

private lemma hensel_coeff_product {q : ℝ} (hq : 1 < q) {d e : ℕ} {a : ℕ → ℕ → ℂ}
    (had0 : a d 0 ≠ 0) (hgt : ∀ j, d < j → a j 0 = 0) (hdeg : ∀ j m, d + e < j → a j m = 0)
    (r m : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
        (henselState q d e a y.1).2 x.1 * ((q : ℂ) ^ x.1) ^ y.2 *
          (if x.2 = 0 then (if y.2 = 0 then 1 else 0)
           else if x.2 ≤ e then
             (q : ℂ) ^ (-((d * y.2 : ℕ) : ℤ)) * (henselState q d e a y.2).1 x.2
           else 0) = a r m := by
  let qC : ℕ → ℕ → ℂ := fun k v ↦
    if k = 0 then (if v = 0 then 1 else 0)
    else if k ≤ e then (q : ℂ) ^ (-((d * v : ℕ) : ℤ)) * (henselState q d e a v).1 k else 0
  change ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
    ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
      (henselState q d e a y.1).2 x.1 * ((q : ℂ) ^ x.1) ^ y.2 * qC x.2 y.2 = a r m
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hzpow_mul (i v : ℕ) (hid : i ≤ d) :
      ((q : ℂ) ^ i) ^ v * (q : ℂ) ^ (-((d * v : ℕ) : ℤ)) =
        (q : ℂ) ^ (-(((d - i) * v : ℕ) : ℤ)) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq0]; congr 1; push_cast [Int.ofNat_sub hid]; ring
  have hsplit_antidiag (i l : ℕ) (hid : i ≤ d) (hl1 : 1 ≤ l) (hle : l ≤ e) (hm : 1 ≤ m) :
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
        (henselState q d e a y.1).2 i * ((q : ℂ) ^ i) ^ y.2 * qC l y.2 =
      a i 0 * ((q : ℂ) ^ (-(((d - i) * m : ℕ) : ℤ))) * (henselState q d e a m).1 l +
      ∑ u ∈ Finset.Icc 1 (m - 1),
        (henselState q d e a u).2 i *
          ((q : ℂ) ^ (-(((d - i) * (m - u) : ℕ) : ℤ))) *
          (henselState q d e a (m - u)).1 l := by
    simp only [qC, show l ≠ 0 by omega, hle, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦ (henselState q d e a u).2 i *
        ((q : ℂ) ^ i) ^ v * ((q : ℂ) ^ (-((d * v : ℕ) : ℤ)) * (henselState q d e a v).1 l)),
      Finset.sum_range_succ', show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ]
    have hlast : (henselState q d e a ((m - 1) + 1)).2 i * ((q : ℂ) ^ i) ^ (m - ((m - 1) + 1)) *
        ((q : ℂ) ^ (-((d * (m - ((m - 1) + 1)) : ℕ) : ℤ)) *
          (henselState q d e a (m - ((m - 1) + 1))).1 l) = 0 := by
      rw [show m - ((m - 1) + 1) = 0 by omega, henselState_zero]; simp
    rw [hlast, add_zero, add_comm, sum_Icc_one_eq_sum_range]; congr 1
    · rw [Nat.sub_zero, henselState_zero]; dsimp only
      simp only [hid, ↓reduceIte]; rw [← mul_assoc, mul_assoc (a i 0), hzpow_mul i m hid]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, mul_assoc ((henselState q d e a (j + 1)).2 i),
          hzpow_mul i (m - (j + 1)) hid]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, pow_zero, mul_one]
    rw [Finset.sum_eq_single (r, 0)]
    · rw [henselState_zero]; dsimp only [qC]
      by_cases h : r ≤ d
      · simp [h]
      · simp only [h, ↓reduceIte, zero_mul]; exact (hgt r (by omega)).symm
    · intro x hx hne; have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      simp [qC, henselState_zero, show x.2 ≠ 0 from fun h ↦ hne (Prod.ext (by omega) h)]
    · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero r))).elim
  · by_cases hr_hi : d + e < r
    · rw [hdeg r m hr_hi]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : d < x.1
      · rw [henselState_p_out q d e a y.1 x.1 hx1]; simp
      · simp [qC, show x.2 ≠ 0 by omega, show ¬ x.2 ≤ e by omega]
    · push Not at hr_hi
      by_cases hrd : r ≤ d
      · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k ↦
            ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
              (henselState q d e a y.1).2 i * ((q : ℂ) ^ i) ^ y.2 * qC k y.2),
          Finset.sum_range_succ, Nat.sub_self]
        have hdiag : (∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
            (henselState q d e a y.1).2 r * ((q : ℂ) ^ r) ^ y.2 * qC 0 y.2) =
            (henselState q d e a m).2 r := by
          rw [Finset.sum_eq_single (m, 0)]
          · simp [qC]
          · intro y hy hne; have := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
            simp [qC, show y.2 ≠ 0 from fun h ↦ hne (Prod.ext (by omega) h)]
          · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m))).elim
        have hrest : (∑ i ∈ Finset.range r, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
            (henselState q d e a y.1).2 i * ((q : ℂ) ^ i) ^ y.2 * qC (r - i) y.2) =
            ∑ k ∈ Finset.Icc 1 (min r e),
              (a (r - k) 0 * ((q : ℂ) ^ (-(((d - (r - k)) * m : ℕ) : ℤ))) *
                (henselState q d e a m).1 k +
              ∑ u ∈ Finset.Icc 1 (m - 1), (henselState q d e a u).2 (r - k) *
                ((q : ℂ) ^ (-(((d - (r - k)) * (m - u) : ℕ) : ℤ))) *
                (henselState q d e a (m - u)).1 k) := by
          have hsub : (Finset.Icc 1 (min r e)).image (fun k ↦ r - k) ⊆ Finset.range r := by
            intro i hi; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
            have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ by
              simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega)]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 := (Finset.mem_Icc.mp hk).1; have hkmin := (Finset.mem_Icc.mp hk).2
            have hkr : k ≤ r := le_trans hkmin (min_le_left _ _)
            rw [show r - (r - k) = k by omega]
            exact hsplit_antidiag (r - k) k (by omega) hk1 (le_trans hkmin (min_le_right _ _)) hm
          · intro i hi hnot; have hir := Finset.mem_range.mp hi
            have hgt_e : ¬ r - i ≤ e := fun hle ↦ hnot <| Finset.mem_image.mpr
              ⟨r - i, Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) hle⟩, by omega⟩
            exact Finset.sum_eq_zero fun y _ ↦ by simp [qC, show r - i ≠ 0 by omega, hgt_e]
        rw [hdiag, hrest, Finset.sum_add_distrib, henselState_p_eq q d e a hm hrd]; ring
      · push Not at hrd
        set k := r - d
        have hk1 : 1 ≤ k := by omega
        have hke : k ≤ e := by omega
        rw [show r = d + k by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦
            ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
              (henselState q d e a y.1).2 i * ((q : ℂ) ^ i) ^ y.2 * qC l y.2),
          ← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ d + k + 1))]
        · have hre : ∀ i ∈ Finset.range (d + 1),
              ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
                (henselState q d e a y.1).2 i * ((q : ℂ) ^ i) ^ y.2 * qC (d + k - i) y.2 =
              (if d + k - i ≤ e then
                a i 0 * ((q : ℂ) ^ (-(((d - i) * m : ℕ) : ℤ))) *
                  (henselState q d e a m).1 (d + k - i) else 0) +
              (if d + k - i ≤ e then
                ∑ u ∈ Finset.Icc 1 (m - 1), (henselState q d e a u).2 i *
                  ((q : ℂ) ^ (-(((d - i) * (m - u) : ℕ) : ℤ))) *
                  (henselState q d e a (m - u)).1 (d + k - i) else 0) := by
            intro i hi; have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hle : d + k - i ≤ e
            · simp only [hle, ↓reduceIte]; exact hsplit_antidiag i (d + k - i) hid (by omega) hle hm
            · simp only [hle, ↓reduceIte, add_zero]
              exact Finset.sum_eq_zero fun y _ ↦ by simp [qC, show d + k - i ≠ 0 by omega, hle]
          rw [Finset.sum_congr rfl hre, Finset.sum_add_distrib, Finset.sum_range_succ]
          have hd_term : (if d + k - d ≤ e then
              a d 0 * ((q : ℂ) ^ (-(((d - d) * m : ℕ) : ℤ))) *
                (henselState q d e a m).1 (d + k - d)
            else 0) = a d 0 * (henselState q d e a m).1 k := by simp [hke]
          rw [hd_term, henselState_qt_eq q d e a hm hk1 hke, ← mul_assoc, mul_inv_cancel₀ had0,
            one_mul]; ring
        · intro i hi hnot; rw [Finset.mem_range] at hi hnot
          exact Finset.sum_eq_zero fun y _ ↦ by
            rw [henselState_p_out q d e a y.1 i (by omega)]; simp

/-- **Convergent slope-splitting Hensel theorem**:
an analytic $q$-difference operator $L \in (\mathbb{C}\{x\})[\sigma_q]$ ($q > 1$) whose $d$-th
coefficient has nonzero constant term while all higher coefficients vanish at $0$ splits as
$L = P Q$ in $(\mathbb{C}\{x\})[\sigma_q]$ with $\deg P = d$, $P_0 = L_0$, $P_d(0) \ne 0$,
$\deg Q = \deg L - d$, $Q_0 = 1$, and $Q_k(0) = 0$ for all $k \ge 1$. -/
theorem exists_convergent_slope_split
    {q : ℝ} (hq : 1 < q) (L : ConvergentOp ℂ (realUnit hq))
    (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < L.natDegree)
    (h0 : L.coeff 0 ≠ 0) (htop : L.coeff L.natDegree ≠ 0)
    (hd0 : PowerSeries.coeff 0 (L.coeff d : ℂ⟦X⟧) ≠ 0)
    (hgt : ∀ j : ℕ, d < j → PowerSeries.coeff 0 (L.coeff j : ℂ⟦X⟧) = 0) :
    ∃ P Q : ConvergentOp ℂ (realUnit hq),
      L = P * Q ∧ P.natDegree = d ∧ P.coeff 0 = L.coeff 0 ∧
      PowerSeries.coeff 0 (P.coeff d : ℂ⟦X⟧) ≠ 0 ∧ Q.natDegree = L.natDegree - d ∧
      Q.coeff 0 = 1 ∧ Q.coeff Q.natDegree ≠ 0 ∧
      ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff 0 (Q.coeff k : ℂ⟦X⟧) = 0 := by
  let qU := realUnit hq
  set N := L.natDegree; set e := N - d; have hde : d + e = N := by omega
  let a : ℕ → ℕ → ℂ := fun j m ↦ PowerSeries.coeff m (L.coeff j : ℂ⟦X⟧)
  obtain ⟨C, R₀, hC1, hR0, _, ha_bound⟩ := exists_common_coeff_bound (d := d + e)
    (b := fun j ↦ (L.coeff j : ℂ⟦X⟧)) (g := 0)
    (fun j _ ↦ (PowerSeries.mem_convergentSubalgebra_iff _).mp (L.coeff j).property)
    PowerSeries.isConvergent_zero
  obtain ⟨B, R, hB1, hR1, hmaj⟩ := hensel_majorant_bound hq hC1 hR0 ha_bound
  have hq0 : 0 < q := zero_lt_one.trans hq
  let pSeries : ℕ → ℂ⟦X⟧ := fun i ↦ PowerSeries.mk fun m ↦ (henselState q d e a m).2 i
  let qSeries : ℕ → ℂ⟦X⟧ := fun k ↦ PowerSeries.mk fun m ↦
    if k = 0 then (if m = 0 then 1 else 0)
    else if k ≤ e then (q : ℂ) ^ (-((d * m : ℕ) : ℤ)) * (henselState q d e a m).1 k else 0
  have hmaj_drop {x : ℝ} {m : ℕ} (hx : x ≤ B * R ^ (m - 1) / ((m : ℝ) + 1) ^ 2) :
      x ≤ B * R ^ m := by
    have hsq : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by have := Nat.cast_nonneg (α := ℝ) m; nlinarith
    have hRm : R ^ (m - 1) ≤ R ^ m := pow_le_pow_right₀ hR1 (Nat.sub_le m 1)
    exact hx.trans ((div_le_self (by positivity) hsq).trans (by gcongr))
  have hp_conv (i : ℕ) (hi : i ≤ d) : (pSeries i).IsConvergent :=
    isConvergent_of_norm_coeff_le (B := max B ‖a i 0‖) (R := R) (by linarith) fun m ↦ by
      simp only [pSeries, PowerSeries.coeff_mk]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [henselState_zero]; dsimp only; simp only [hi, ↓reduceIte, pow_zero, mul_one]
        exact le_max_right _ _
      · exact (hmaj_drop ((hmaj m hm).2 i hi)).trans (by gcongr; exact le_max_left _ _)
  have hq_conv (k : ℕ) (hk : k ≤ e) : (qSeries k).IsConvergent := by
    by_cases hk0 : k = 0
    · subst hk0; rw [show qSeries 0 = 1 by ext m; simp [qSeries, PowerSeries.coeff_one]]
      exact PowerSeries.isConvergent_one
    · refine isConvergent_of_norm_coeff_le (B := B) (R := R) (by linarith) fun m ↦ ?_
      simp only [qSeries, PowerSeries.coeff_mk, hk0, ↓reduceIte, hk]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [henselState_zero]; simp only [mul_zero, norm_zero]; positivity
      · rw [norm_mul, norm_real_zpow_neg hq0]
        have hq1 : (q⁻¹) ^ (d * m) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq).le
        exact (mul_le_of_le_one_left (norm_nonneg _) hq1).trans
          (hmaj_drop ((hmaj m hm).1 k (by omega) hk))
  let P : ConvergentOp ℂ qU := ∑ i ∈ Finset.range (d + 1),
    OreExtension.monomial i (⟨pSeries i, if h : i ≤ d then hp_conv i h else by
      rw [show pSeries i = 0 by ext m; simp [pSeries, henselState_p_out q d e a m i (by omega)]]
      exact PowerSeries.isConvergent_zero⟩ : PowerSeries.convergentSubalgebra ℂ)
  let Q : ConvergentOp ℂ qU := ∑ k ∈ Finset.range (e + 1),
    OreExtension.monomial k (⟨qSeries k, if h : k ≤ e then hq_conv k h else by
      rw [show qSeries k = 0 by ext m; simp [qSeries, show k ≠ 0 by omega, h]]
      exact PowerSeries.isConvergent_zero⟩ : PowerSeries.convergentSubalgebra ℂ)
  have hP_coeff (i : ℕ) :
      ((P.coeff i : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) = pSeries i := by
    simp only [P, OreExtension.finsetSum_coeff, OreExtension.coeff_monomial]
    by_cases hi : i ≤ d
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)]; simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjd := Finset.mem_range.mp hj; simp [show j ≠ i by omega]]
      ext m; simp [pSeries, henselState_p_out q d e a m i (by omega)]
  have hQ_coeff (k : ℕ) :
      ((Q.coeff k : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) = qSeries k := by
    simp only [Q, OreExtension.finsetSum_coeff, OreExtension.coeff_monomial]
    by_cases hk : k ≤ e
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)]; simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hje := Finset.mem_range.mp hj; simp [show j ≠ k by omega]]
      ext m; simp [qSeries, show k ≠ 0 by omega, hk]
  have hL_eq : L = P * Q := by
    refine OreExtension.ext fun r ↦ Subtype.ext ?_; ext m
    rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
    change a r m = PowerSeries.coeff m ((PowerSeries.convergentSubalgebraVal ℂ)
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
        P.coeff x.1 * ((PowerSeries.convergentRescale (K := ℂ) qU).toAlgHom^[x.1]) (Q.coeff x.2)))
    rw [map_sum, map_sum]
    have hterm_eq (x : ℕ × ℕ) :
        PowerSeries.coeff m ((PowerSeries.convergentSubalgebraVal ℂ)
          (P.coeff x.1 *
            ((PowerSeries.convergentRescale (K := ℂ) qU).toAlgHom^[x.1]) (Q.coeff x.2))) =
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal m,
          (henselState q d e a y.1).2 x.1 * ((q : ℂ) ^ x.1) ^ y.2 *
            (if x.2 = 0 then (if y.2 = 0 then 1 else 0)
             else if x.2 ≤ e then
               (q : ℂ) ^ (-((d * y.2 : ℕ) : ℤ)) * (henselState q d e a y.2).1 x.2 else 0) := by
      rw [PowerSeries.convergentSubalgebraVal_apply, Subalgebra.coe_mul,
        coe_convergentRescale_iterate, hP_coeff, hQ_coeff, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simp only [PowerSeries.coeff_rescale, pSeries, qSeries, PowerSeries.coeff_mk]
        rw [show (qU : ℂ) = (q : ℂ) from coe_realUnit hq]; ring
    simp_rw [hterm_eq]
    exact (hensel_coeff_product hq hd0 hgt (fun j m' hj ↦ by
      simp only [a, OreExtension.coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < j),
        ZeroMemClass.coe_zero, map_zero]) r m).symm
  have hP0 : P.coeff 0 = L.coeff 0 := Subtype.ext <| by
    ext m; rw [hP_coeff]; simp only [pSeries, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [henselState_zero]; simp [a]
    · rw [henselState_p_eq q d e a hm (Nat.le_of_lt hd1)]; simp [a]
  have hPd0 : PowerSeries.coeff 0 (P.coeff d : ℂ⟦X⟧) ≠ 0 := by
    rw [hP_coeff]; simp only [pSeries, PowerSeries.coeff_mk, henselState_zero, le_rfl, ↓reduceIte]
    exact hd0
  have hPdeg : P.natDegree = d := le_antisymm
    (OreExtension.natDegree_le_iff.mpr fun i hi ↦ Subtype.ext <| by
      rw [hP_coeff]; ext m; simp [pSeries, henselState_p_out q d e a m i hi])
    (OreExtension.le_natDegree_of_ne_zero fun h ↦ hPd0 (by rw [h]; simp))
  have hQ0 : Q.coeff 0 = 1 :=
    Subtype.ext <| by rw [hQ_coeff]; ext m; simp [qSeries, PowerSeries.coeff_one]
  have hQk0 : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff 0 (Q.coeff k : ℂ⟦X⟧) = 0 := fun k hk ↦ by
    rw [hQ_coeff]; simp only [qSeries, PowerSeries.coeff_mk, show k ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> simp [henselState_zero]
  have hQdeg : Q.natDegree = e := by
    have hPne : P ≠ 0 := fun h ↦ h0 (by rw [← hP0, h, OreExtension.coeff_zero])
    have hQne : Q ≠ 0 := fun h ↦ one_ne_zero (by rw [← hQ0, h, OreExtension.coeff_zero])
    have hmul := OreExtension.natDegree_mul
      (PowerSeries.convergentRescale (K := ℂ) qU).injective hPne hQne
    rw [← hL_eq, hPdeg] at hmul; omega
  have hQtop : Q.coeff Q.natDegree ≠ 0 := by
    rw [hQdeg]; intro hzero
    have hcoeff := OreExtension.coeff_mul_add_eq_of_natDegree_le (p := P) (q := Q) hPdeg.le hQdeg.le
    have hiter0 : ∀ i, ((PowerSeries.convergentRescale (K := ℂ) qU).toAlgHom^[i]) 0 = 0 := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [← hL_eq, hde, hzero, hiter0, mul_zero] at hcoeff; exact htop hcoeff
  exact ⟨P, Q, hL_eq, hPdeg, hP0, hPd0, hQdeg, hQ0, hQtop, hQk0⟩

end ConvergentSlopeSplit

/-! ### Section 2: Pure-slope analytic factorization theorem -/

section PureSlopeFactorization

private lemma natDegree_toLaurentOp {q : ℂˣ} (L : ConvergentOp ℂ q) :
    (toLaurentOp ℂ q L).natDegree = L.natDegree := by
  have hzero (j : ℕ) : (toLaurentOp ℂ q L).coeff j = 0 ↔ L.coeff j = 0 := by
    rw [coeff_toLaurentOp]
    exact ⟨fun h ↦ Subtype.ext <| PowerSeries.ext fun n ↦ by
      rw [← LaurentSeries.coeff_coe_powerSeries, h]; simp, fun h ↦ by simp [h]⟩
  exact le_antisymm
    (OreExtension.natDegree_le_iff.mpr fun j hj ↦
      (hzero j).mpr (OreExtension.coeff_eq_zero_of_natDegree_lt hj))
    (OreExtension.natDegree_le_iff.mpr fun j hj ↦
      (hzero j).mp (OreExtension.coeff_eq_zero_of_natDegree_lt hj))

private lemma card_newtonSlopes_laurentOp {q : ℂˣ} {L : LaurentOp ℂ q} (h0 : L.coeff 0 ≠ 0) :
    (newtonSlopes L).card = L.natDegree := by
  have hntd : L.toPolynomial.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero (by simpa using h0))
  have hc := Polynomial.card_newtonSlopes L.toPolynomial
    (LaurentSeries.realAddVal ℂ) (fun _ hx ↦ LaurentSeries.realAddVal_eq_top_iff.mp hx)
  rw [OreExtension.natDegree_toPolynomial, hntd, Nat.sub_zero] at hc
  exact hc

private lemma realAddVal_powerSeries_nonneg (f : ℂ⟦X⟧) :
    (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ (f : ℂ⸨X⸩) := by
  by_cases hf : (f : ℂ⸨X⸩) = 0
  · rw [hf, AddValuation.map_zero]; exact le_top
  · rw [LaurentSeries.realAddVal_of_ne_zero hf]
    have hord : (0 : ℤ) ≤ (f : ℂ⸨X⸩).order := by
      by_contra hlt; push Not at hlt
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hf)
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨f, rfl⟩ _ hlt)
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast hord)

private lemma realAddVal_powerSeries_eq_zero_iff (f : ℂ⟦X⟧) :
    LaurentSeries.realAddVal ℂ (f : ℂ⸨X⸩) = 0 ↔ PowerSeries.coeff 0 f ≠ 0 := by
  constructor
  · intro hv
    have hne : (f : ℂ⸨X⸩) ≠ 0 := fun h ↦ by
      rw [h, AddValuation.map_zero] at hv; exact WithTop.top_ne_coe hv
    rw [LaurentSeries.realAddVal_of_ne_zero hne] at hv
    have hord : (f : ℂ⸨X⸩).order = 0 := by exact_mod_cast WithTop.coe_injective hv
    rw [← LaurentSeries.coeff_coe_powerSeries, Int.natCast_zero, ← hord]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  · intro hc
    refine le_antisymm ?_ (realAddVal_powerSeries_nonneg f)
    simpa using LaurentSeries.realAddVal_le_of_coeff_ne_zero
      (show ((f : ℂ⸨X⸩).coeff (0 : ℤ)) ≠ 0 by
        rwa [← Int.natCast_zero, LaurentSeries.coeff_coe_powerSeries])

private lemma exists_convergentOp_of_nonneg_realAddVal {q : ℂˣ} (M : LaurentOp ℂ q)
    (hconv : ∀ j, (M.coeff j).IsConvergent)
    (hnn : ∀ j, (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ (M.coeff j)) :
    ∃ M' : ConvergentOp ℂ q, toLaurentOp ℂ q M' = M := by
  choose f hf using fun j ↦ exists_powerSeries_of_nonneg_realAddVal (hnn j)
  refine ⟨∑ j ∈ Finset.range (M.natDegree + 1), OreExtension.monomial j
    ⟨f j, (LaurentSeries.isConvergent_coe_iff (f j)).mp (hf j ▸ hconv j)⟩,
    OreExtension.ext fun j ↦ ?_⟩
  rw [coeff_toLaurentOp, OreExtension.finsetSum_coeff]; simp only [OreExtension.coeff_monomial]
  by_cases hj : j ≤ M.natDegree
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)]; simp [hf j]
  · rw [Finset.sum_eq_zero fun i hi ↦ by have := Finset.mem_range.mp hi; simp [show i ≠ j by omega]]
    simp [OreExtension.coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < j)]

private lemma exists_convergentOp_C_mul {q : ℂˣ} {L : ConvergentOp ℂ q} {c : ℂ⸨X⸩}
    (hc : c ≠ 0) (hc_conv : c.IsConvergent)
    (hnn : ∀ j, (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ (c * (toLaurentOp ℂ q L).coeff j))
    (h0 : (toLaurentOp ℂ q L).coeff 0 ≠ 0)
    (htop : (toLaurentOp ℂ q L).coeff (toLaurentOp ℂ q L).natDegree ≠ 0) :
    ∃ M : ConvergentOp ℂ q, toLaurentOp ℂ q M = OreExtension.C c * toLaurentOp ℂ q L ∧
      M.natDegree = L.natDegree ∧ M.coeff 0 ≠ 0 ∧ M.coeff M.natDegree ≠ 0 := by
  let LL := toLaurentOp ℂ q L
  have hLL_deg : LL.natDegree = L.natDegree := natDegree_toLaurentOp L
  obtain ⟨M, hM⟩ := exists_convergentOp_of_nonneg_realAddVal (OreExtension.C c * LL)
    (fun j ↦ by
      rw [OreExtension.coeff_C_mul, coeff_toLaurentOp]
      exact hc_conv.mul ((LaurentSeries.isConvergent_coe_iff _).mpr (L.coeff j).property))
    (fun j ↦ by rw [OreExtension.coeff_C_mul]; exact hnn j)
  have hM_deg : M.natDegree = L.natDegree := by
    rw [← natDegree_toLaurentOp, hM]
    exact le_antisymm
      (OreExtension.natDegree_le_iff.mpr fun j hj ↦ by
        rw [OreExtension.coeff_C_mul,
          OreExtension.coeff_eq_zero_of_natDegree_lt (by omega : LL.natDegree < j), mul_zero])
      (OreExtension.le_natDegree_of_ne_zero <| by
        rw [OreExtension.coeff_C_mul, ← hLL_deg]; exact mul_ne_zero hc htop)
  refine ⟨M, hM, hM_deg, fun h ↦ h0 ?_, fun h ↦ htop ?_⟩
  · have hc0 := congrArg (fun op ↦ op.coeff 0) hM
    rw [coeff_toLaurentOp, h, ZeroMemClass.coe_zero, map_zero, OreExtension.coeff_C_mul] at hc0
    exact (mul_eq_zero.mp hc0.symm).resolve_left hc
  · have hct := congrArg (fun op ↦ op.coeff L.natDegree) hM
    rw [← hM_deg, coeff_toLaurentOp, h, ZeroMemClass.coe_zero, map_zero,
      OreExtension.coeff_C_mul, hM_deg, ← hLL_deg] at hct
    exact (mul_eq_zero.mp hct.symm).resolve_left hc

private lemma coeff_top_ne_zero_of_slopeShift {q : ℂˣ} {A B : ConvergentOp ℂ q} {s : ℤ}
    (h : toLaurentOp ℂ q A = slopeShiftOp ℂ q s (toLaurentOp ℂ q B))
    (htop : B.coeff B.natDegree ≠ 0) : A.coeff A.natDegree ≠ 0 := by
  have hdeg : A.natDegree = B.natDegree := by
    rw [← natDegree_toLaurentOp, h, natDegree_slopeShiftOp, natDegree_toLaurentOp]
  intro hz; apply htop; apply Subtype.ext
  have hc := congrArg (fun op ↦ op.coeff B.natDegree) h
  rw [coeff_toLaurentOp, ← hdeg, hz, ZeroMemClass.coe_zero, map_zero, coeff_slopeShiftOp,
    coeff_toLaurentOp] at hc
  rcases mul_eq_zero.mp hc.symm with h1 | h2
  · exact absurd h1 (by rw [HahnSeries.single_eq_zero_iff]; exact Units.ne_zero _)
  · rw [hdeg] at h2; ext n; rw [← LaurentSeries.coeff_coe_powerSeries, h2]; simp

private lemma realAddVal_zero_le_of_nonneg_newtonSlopes {q : ℂˣ} {L : LaurentOp ℂ q}
    (h0 : L.coeff 0 ≠ 0) (hnonneg : ∀ s ∈ newtonSlopes L, 0 ≤ s) (j : ℕ) :
    LaurentSeries.realAddVal ℂ (L.coeff 0) ≤ LaurentSeries.realAddVal ℂ (L.coeff j) := by
  set v := LaurentSeries.realAddVal ℂ; set P := L.toPolynomial; set h := P.newtonPolygon v
  have hntd : P.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero (by simpa [P] using h0))
  have hh0 : h 0 = v (L.coeff 0) := by rw [← hntd]; simp [h, P, hntd]
  have hh0_ne : h 0 ≠ ⊤ := by
    rw [hh0]; exact fun hc ↦ h0 (LaurentSeries.realAddVal_eq_top_iff.mp hc)
  have hsupp : IsSupportingLine h 0 ((h 0).untop₀ - 0 * (0 : ℕ)) := by
    rw [(Polynomial.isConvexSeq_newtonPolygon P v).isSupportingLine_iff_unitSlope hh0_ne 0]
    exact ⟨fun i hi _ ↦ absurd hi (Nat.succ_ne_zero i), fun h1 ↦ hnonneg _ (by
      rw [newtonSlopes_def, oreNewtonSlopes_def, Polynomial.mem_newtonSlopes]
      exact ⟨0, mem_finiteEdges.mpr ⟨hh0_ne, h1⟩, rfl⟩)⟩
  have hle := isSupportingLine_iff_forall.mp hsupp j
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_mul, add_zero] at hle
  rw [WithTop.coe_untop₀_of_ne_top hh0_ne, hh0] at hle
  exact hle.trans (by simpa [h, P] using Polynomial.newtonPolygon_le P v j)

private lemma exists_zero_face_vertex {q : ℂˣ} {L : LaurentOp ℂ q} (h0 : L.coeff 0 ≠ 0) :
    let u := (Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes L)).card
    u ≤ L.natDegree ∧ L.coeff u ≠ 0 ∧
      (∀ j, LaurentSeries.realAddVal ℂ (L.coeff u) ≤ LaurentSeries.realAddVal ℂ (L.coeff j)) ∧
      (∀ j, u < j →
        LaurentSeries.realAddVal ℂ (L.coeff u) < LaurentSeries.realAddVal ℂ (L.coeff j)) := by
  intro u; set v := LaurentSeries.realAddVal ℂ; set P := L.toPolynomial
  have hLne : L ≠ 0 := fun h ↦ h0 (by simp [h])
  have hntd : P.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero (by simpa [P] using h0))
  obtain ⟨_, u', hface⟩ :=
    Polynomial.exists_isFiniteFace_newtonPolygon (v := v) (newtonPolygon_ne_top_of_ne_zero hLne) 0
  have hu_eq : u' = u := by
    have hr := Polynomial.right_eq_natTrailingDegree_add_card_filter_newtonSlopes_le
      (fun _ hx ↦ LaurentSeries.realAddVal_eq_top_iff.mp hx) hface
    rw [hntd, zero_add] at hr; exact hr
  subst hu_eq
  have hconvP := Polynomial.isLowerConvexEnvelope_newtonPolygon P v
  obtain ⟨c, hsupp, _, hgreat⟩ :=
    hconvP.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hface
  have hsupp_j (j : ℕ) : (c : WithTop ℝ) ≤ v (L.coeff j) := by
    simpa [P] using isSupportingLine_iff_forall.mp hsupp j
  have hvu : v (L.coeff u) = (c : WithTop ℝ) := by simpa [P] using mem_supportingFace.mp hgreat.1
  have hne_u : L.coeff u ≠ 0 := fun h ↦ by
    rw [h, AddValuation.map_zero] at hvu; exact WithTop.top_ne_coe hvu
  refine ⟨OreExtension.le_natDegree_of_ne_zero hne_u, hne_u, fun j ↦ hvu ▸ hsupp_j j, fun j hj ↦ ?_⟩
  rw [hvu]; refine lt_of_le_of_ne (hsupp_j j) fun heq ↦ absurd (hgreat.2 ?_) (not_le_of_gt hj)
  rw [mem_supportingFace]; simpa [P] using heq.symm

private lemma nonpos_newtonSlopes_of_const_ne_zero {q : ℂˣ} {P : ConvergentOp ℂ q}
    (hP0 : P.coeff 0 ≠ 0) (hPd0 : PowerSeries.coeff 0 (P.coeff P.natDegree : ℂ⟦X⟧) ≠ 0) :
    ∀ s ∈ newtonSlopes (toLaurentOp ℂ q P), s ≤ 0 := by
  let L := toLaurentOp ℂ q P
  have hL0 : L.coeff 0 ≠ 0 := fun h ↦ hP0 <| Subtype.ext <| PowerSeries.ext fun n ↦ by
    rw [← LaurentSeries.coeff_coe_powerSeries, ← coeff_toLaurentOp, h]; simp
  obtain ⟨hu_le, _, _, hgt⟩ := exists_zero_face_vertex hL0
  set u := (Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes L)).card
  have hu_eq : u = P.natDegree := by
    by_contra hne
    have h1 := hgt P.natDegree
      (lt_of_le_of_ne (by simpa [L, natDegree_toLaurentOp] using hu_le) hne)
    rw [coeff_toLaurentOp, coeff_toLaurentOp, (realAddVal_powerSeries_eq_zero_iff _).mpr hPd0] at h1
    exact not_lt_of_ge (realAddVal_powerSeries_nonneg _) h1
  have hcard : (newtonSlopes L).card = P.natDegree := by
    rw [card_newtonSlopes_laurentOp hL0, natDegree_toLaurentOp]
  have hfilt : Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes L) = newtonSlopes L :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
  intro s hs; rw [← hfilt, Multiset.mem_filter] at hs; exact hs.2

private lemma pos_newtonSlopes_of_const_one_tail_vanish {q : ℂˣ} {Q : ConvergentOp ℂ q}
    (hQ0 : Q.coeff 0 = 1) (hQk0 : ∀ k, 1 ≤ k → PowerSeries.coeff 0 (Q.coeff k : ℂ⟦X⟧) = 0) :
    ∀ s ∈ newtonSlopes (toLaurentOp ℂ q Q), 0 < s := by
  let L := toLaurentOp ℂ q Q
  have hL0 : L.coeff 0 ≠ 0 := by rw [coeff_toLaurentOp, hQ0]; simp
  obtain ⟨_, _, hmin, _⟩ := exists_zero_face_vertex hL0
  set u := (Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes L)).card
  have hu0 : u = 0 := by
    by_contra hne
    have hle := hmin 0
    rw [coeff_toLaurentOp, coeff_toLaurentOp, hQ0, OneMemClass.coe_one, map_one,
      AddValuation.map_one] at hle
    exact (realAddVal_powerSeries_eq_zero_iff _).mp
      (le_antisymm hle (realAddVal_powerSeries_nonneg _)) (hQk0 u (Nat.pos_of_ne_zero hne))
  intro s hs; by_contra hle; push Not at hle
  have hpos : 0 < u := Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hle⟩⟩
  omega

private lemma list_eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ+}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ k, k ∈ l₁ ↔ k ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | a :: t₁, b :: t₂, hp₁, hp₂, h => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := le_antisymm
      (by rcases List.mem_cons.mp ((h b).mpr (by simp)) with rfl | hb
          · exact le_rfl
          · exact (hp₁.1 b hb).le)
      (by rcases List.mem_cons.mp ((h a).mp (by simp)) with rfl | ha
          · exact le_rfl
          · exact (hp₂.1 a ha).le)
    subst hab; congr 1
    exact list_eq_of_pairwise_lt_of_mem_iff hp₁.2 hp₂.2 fun k ↦ by
      have hk := h k; simp only [List.mem_cons] at hk
      exact ⟨fun h1 ↦ (hk.mp (.inr h1)).resolve_left (ne_of_gt (hp₁.1 k h1)),
        fun h2 ↦ (hk.mpr (.inr h2)).resolve_left (ne_of_gt (hp₂.1 k h2))⟩

private lemma exists_shift_pos_conv {q : ℂˣ} (k : ℕ+) (P : ConvergentOp ℂ q) :
    ∃ P' : ConvergentOp ℂ q,
      toLaurentOp ℂ q P' = slopeShiftOp ℂ q (k : ℤ) (toLaurentOp ℂ q P) ∧
      P'.natDegree = P.natDegree ∧ P'.coeff 0 = P.coeff 0 ∧
      (∀ j n, n < j * (k : ℕ) → PowerSeries.coeff n (P'.coeff j : ℂ⟦X⟧) = 0) ∧
      (∀ j, PowerSeries.coeff (j * (k : ℕ)) (P'.coeff j : ℂ⟦X⟧) ≠ 0 ↔
        PowerSeries.coeff 0 (P.coeff j : ℂ⟦X⟧) ≠ 0) := by
  obtain ⟨P', hP'⟩ := exists_convergentOp_of_nonneg_realAddVal
    (slopeShiftOp ℂ q (k : ℤ) (toLaurentOp ℂ q P))
    (isConvergent_coeff_slopeShiftOp q (k : ℤ) _ fun j ↦ by
      rw [coeff_toLaurentOp]
      exact (LaurentSeries.isConvergent_coe_iff _).mpr (P.coeff j).property)
    (fun j ↦ by
      rw [coeff_slopeShiftOp, coeff_toLaurentOp, AddValuation.map_mul,
        LaurentSeries.realAddVal_single _ (Units.ne_zero _)]
      have h1 : (0 : WithTop ℝ) ≤ ((((k : ℤ) * (j : ℤ) : ℤ) : ℝ) : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (by positivity)
      simpa using add_le_add h1 (realAddVal_powerSeries_nonneg (P.coeff j : ℂ⟦X⟧)))
  refine ⟨P', hP', by rw [← natDegree_toLaurentOp, hP', natDegree_slopeShiftOp,
    natDegree_toLaurentOp], Subtype.ext <| PowerSeries.ext fun n ↦ ?_, fun j n hlt ↦ ?_, fun j ↦ ?_⟩
  · have hc : ((P'.coeff 0 : ℂ⟦X⟧) : ℂ⸨X⸩) = ((P.coeff 0 : ℂ⟦X⟧) : ℂ⸨X⸩) := by
      simpa [coeff_toLaurentOp, coeff_slopeShiftOp, HahnSeries.single_zero_one] using
        congrArg (fun op ↦ op.coeff 0) hP'
    rw [← LaurentSeries.coeff_coe_powerSeries, hc, LaurentSeries.coeff_coe_powerSeries]
  · have hc := congrArg (fun op ↦ (op.coeff j).coeff (n : ℤ)) hP'
    rw [coeff_toLaurentOp, LaurentSeries.coeff_coe_powerSeries, coeff_slopeShiftOp,
      coeff_toLaurentOp, HahnSeries.coeff_single_mul] at hc
    have hneg : (n : ℤ) - (k : ℤ) * (j : ℤ) < 0 := by
      have : (n : ℤ) < (k : ℤ) * (j : ℤ) := by rw [mul_comm]; exact_mod_cast hlt
      omega
    rw [hc, TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨(P.coeff j : ℂ⟦X⟧), rfl⟩ _
      hneg, mul_zero]
  · have hc := congrArg (fun op ↦ (op.coeff j).coeff ((j * (k : ℕ) : ℕ) : ℤ)) hP'
    rw [coeff_toLaurentOp, LaurentSeries.coeff_coe_powerSeries, coeff_slopeShiftOp,
      coeff_toLaurentOp, HahnSeries.coeff_single_mul,
      show (((j * (k : ℕ) : ℕ) : ℤ) - (k : ℤ) * (j : ℤ)) = (0 : ℕ) by push_cast; ring,
      LaurentSeries.coeff_coe_powerSeries] at hc
    rw [hc, mul_ne_zero_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Units.ne_zero _, h⟩⟩

private lemma exists_pureSlope_factorization_pos {q : ℝ} (hq : 1 < q) :
    ∀ N : ℕ, ∀ Q : ConvergentOp ℂ (realUnit hq),
      Q.natDegree = N → 1 ≤ Q.natDegree → Q.coeff 0 = 1 → Q.coeff Q.natDegree ≠ 0 →
      (∀ s ∈ newtonSlopes (toLaurentOp ℂ (realUnit hq) Q), 0 < s) →
      (∀ s ∈ newtonSlopes (toLaurentOp ℂ (realUnit hq) Q), ∃ k : ℤ, (k : ℝ) = s) →
      ∃ factors : List (ℕ+ × ConvergentOp ℂ (realUnit hq)),
        factors.map Prod.fst = positiveIntSlopes (toLaurentOp ℂ (realUnit hq) Q) ∧
        (∀ p ∈ factors, 1 ≤ p.2.natDegree ∧ p.2.coeff 0 = 1 ∧
          (∀ j n, n < j * (p.1 : ℕ) → PowerSeries.coeff n (p.2.coeff j : ℂ⟦X⟧) = 0) ∧
          PowerSeries.coeff (p.2.natDegree * (p.1 : ℕ)) (p.2.coeff p.2.natDegree : ℂ⟦X⟧) ≠ 0) ∧
        toLaurentOp ℂ (realUnit hq) Q =
          (factors.map fun p ↦ toLaurentOp ℂ (realUnit hq) p.2).prod := by
  let qU := realUnit hq
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro Q hN hQdeg1 hQ0 hQtop hpos hint
    let QL := toLaurentOp ℂ qU Q
    have hQL0 : QL.coeff 0 ≠ 0 := by rw [coeff_toLaurentOp, hQ0]; simp
    have hcard : (newtonSlopes QL).card = Q.natDegree := by
      rw [card_newtonSlopes_laurentOp hQL0, natDegree_toLaurentOp]
    obtain ⟨s₀, hs₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (newtonSlopes QL).card)
    obtain ⟨k₀, rfl⟩ := hint s₀ hs₀; have hk₀_pos : 0 < k₀ := by exact_mod_cast hpos _ hs₀
    have hne_set : (positiveIntSlopeSet QL).Nonempty :=
      ⟨⟨k₀.toNat, by omega⟩, mem_positiveIntSlopeSet_iff.mpr (by
        have : ((k₀.toNat : ℕ) : ℝ) = (k₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₀_pos.le
        simpa [this] using hs₀)⟩
    set k₁ : ℕ+ := (positiveIntSlopeSet QL).min' hne_set
    have hk₁_mem : ((k₁ : ℕ) : ℝ) ∈ newtonSlopes QL :=
      mem_positiveIntSlopeSet_iff.mp (Finset.min'_mem _ hne_set)
    have hk₁_min : ∀ s ∈ newtonSlopes QL, ((k₁ : ℕ) : ℝ) ≤ s := fun s hs ↦ by
      obtain ⟨m, rfl⟩ := hint s hs; have hm_pos : 0 < m := by exact_mod_cast hpos _ hs
      have hmem : (⟨m.toNat, by omega⟩ : ℕ+) ∈ positiveIntSlopeSet QL :=
        mem_positiveIntSlopeSet_iff.mpr (by
          have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
          simpa [this] using hs)
      have hle : (k₁ : ℕ) ≤ m.toNat := Finset.min'_le _ _ hmem
      have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
      rw [← this]; exact_mod_cast hle
    let M := slopeShiftOp ℂ qU (-(k₁ : ℤ)) QL
    have hM_slopes := newtonSlopes_slopeShiftOp ℂ qU (-(k₁ : ℤ)) QL
    have hM_nonneg : ∀ s ∈ newtonSlopes M, 0 ≤ s := fun s hs ↦ by
      rw [hM_slopes, Multiset.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs
      have := hk₁_min t ht; push_cast; linarith
    have hM0 : M.coeff 0 = 1 := by
      simp [M, QL, coeff_slopeShiftOp, coeff_toLaurentOp, hQ0, HahnSeries.single_zero_one]
    have hM_nn (j : ℕ) : (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ (M.coeff j) := by
      have := realAddVal_zero_le_of_nonneg_newtonSlopes (by rw [hM0]; exact one_ne_zero) hM_nonneg j
      rwa [hM0, AddValuation.map_one] at this
    obtain ⟨M', hM'⟩ := exists_convergentOp_of_nonneg_realAddVal M
      (isConvergent_coeff_slopeShiftOp qU _ _ fun j ↦ by
        rw [coeff_toLaurentOp]
        exact (LaurentSeries.isConvergent_coe_iff _).mpr (Q.coeff j).property) hM_nn
    have hM'_deg : M'.natDegree = Q.natDegree := by
      rw [← natDegree_toLaurentOp, hM', natDegree_slopeShiftOp, natDegree_toLaurentOp]
    have hM'0 : M'.coeff 0 = 1 := Subtype.ext <| PowerSeries.ext fun n ↦ by
      rw [← LaurentSeries.coeff_coe_powerSeries, ← coeff_toLaurentOp, hM', hM0]
      simp [PowerSeries.coeff_one, HahnSeries.coeff_one]
    obtain ⟨hd₁_le, _, hd₁_min, hd₁_gt⟩ := exists_zero_face_vertex (by rw [hM0]; exact one_ne_zero)
    set d₁ := (Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes M)).card
    have hd₁_pos : 1 ≤ d₁ := Multiset.card_pos_iff_exists_mem.mpr ⟨0, Multiset.mem_filter.mpr
      ⟨by rw [hM_slopes, Multiset.mem_map]; exact ⟨_, hk₁_mem, by push_cast; ring⟩, le_rfl⟩⟩
    have hMd₁_v0 : LaurentSeries.realAddVal ℂ (M.coeff d₁) = 0 :=
      le_antisymm ((hd₁_min 0).trans (by rw [hM0, AddValuation.map_one])) (hM_nn d₁)
    have hM'd₁0 : PowerSeries.coeff 0 (M'.coeff d₁ : ℂ⟦X⟧) ≠ 0 :=
      (realAddVal_powerSeries_eq_zero_iff _).mp (by rw [← coeff_toLaurentOp, hM']; exact hMd₁_v0)
    have hM'_gt : ∀ j, d₁ < j → PowerSeries.coeff 0 (M'.coeff j : ℂ⟦X⟧) = 0 := fun j hj ↦ by
      by_contra hne; have hv0 := (realAddVal_powerSeries_eq_zero_iff _).mpr hne
      rw [← coeff_toLaurentOp, hM'] at hv0
      exact not_lt_of_ge (le_of_eq (hv0.trans hMd₁_v0.symm)) (hd₁_gt j hj)
    have hQ_back : QL = slopeShiftOp ℂ qU (k₁ : ℤ) (toLaurentOp ℂ qU M') := by
      rw [hM', slopeShiftOp_slopeShiftOp, add_neg_cancel, slopeShiftOp_zero]
    by_cases hsplit : d₁ < Q.natDegree
    · obtain ⟨P0, Q0, hPQ, hP0deg, hP0_0, hP0d0, hQ0deg, hQ0_0, hQ0top, hQ0k0⟩ :=
        exists_convergent_slope_split hq M' d₁ hd₁_pos (by omega)
          (by rw [hM'0]; exact one_ne_zero)
          (coeff_top_ne_zero_of_slopeShift hM' hQtop) hM'd₁0 hM'_gt
      obtain ⟨P', hP', hP'deg, hP'0, hP'van, hP'nz⟩ := exists_shift_pos_conv k₁ P0
      obtain ⟨Q', hQ', hQ'deg, hQ'0, _, _⟩ := exists_shift_pos_conv k₁ Q0
      have hQL_mul : QL = toLaurentOp ℂ qU P' * toLaurentOp ℂ qU Q' := by
        rw [hQ_back, hPQ, map_mul, map_mul, ← hP', ← hQ']
      have hP'ne : toLaurentOp ℂ qU P' ≠ 0 := fun h ↦ by
        have := congrArg (fun op ↦ op.coeff 0) h
        rw [coeff_toLaurentOp, hP'0, hP0_0, hM'0] at this; simp at this
      have hQ'ne : toLaurentOp ℂ qU Q' ≠ 0 := fun h ↦ by
        have := congrArg (fun op ↦ op.coeff 0) h
        rw [coeff_toLaurentOp, hQ'0, hQ0_0] at this; simp at this
      have hQ'_gt_k₁ : ∀ s ∈ newtonSlopes (toLaurentOp ℂ qU Q'), ((k₁ : ℕ) : ℝ) < s := fun s hs ↦ by
        rw [hQ', newtonSlopes_slopeShiftOp, Multiset.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs
        have := pos_newtonSlopes_of_const_one_tail_vanish hQ0_0 hQ0k0 t ht; push_cast; linarith
      have hQ'_sub : ∀ s ∈ newtonSlopes (toLaurentOp ℂ qU Q'), s ∈ newtonSlopes QL := fun s hs ↦ by
        rw [hQL_mul, newtonSlopes_mul hP'ne hQ'ne]; exact Multiset.mem_add.mpr (.inr hs)
      obtain ⟨rest, hrest_fst, hrest_ok, hrest_prod⟩ := ih Q'.natDegree (by omega) Q' rfl (by omega)
        (hQ'0.trans hQ0_0) (coeff_top_ne_zero_of_slopeShift hQ' hQ0top)
        (fun s hs ↦ hpos s (hQ'_sub s hs)) (fun s hs ↦ hint s (hQ'_sub s hs))
      have hP'_eq : ∀ s ∈ newtonSlopes (toLaurentOp ℂ qU P'), s = ((k₁ : ℕ) : ℝ) := fun s hs ↦ by
        have hle : s ≤ ((k₁ : ℕ) : ℝ) := by
          rw [hP', newtonSlopes_slopeShiftOp, Multiset.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs
          have := nonpos_newtonSlopes_of_const_ne_zero (by rw [hP0_0, hM'0]; exact one_ne_zero)
            (hP0deg ▸ hP0d0) t ht
          push_cast; linarith
        exact le_antisymm hle (hk₁_min s (by
          rw [hQL_mul, newtonSlopes_mul hP'ne hQ'ne]; exact Multiset.mem_add.mpr (.inl hs)))
      refine ⟨(k₁, P') :: rest, ?_, ?_,
        by simp only [List.map_cons, List.prod_cons, ← hrest_prod]; exact hQL_mul⟩
      · simp only [List.map_cons, hrest_fst]
        refine list_eq_of_pairwise_lt_of_mem_iff
          (List.pairwise_cons.mpr ⟨fun k hk ↦ by
            have := hQ'_gt_k₁ _ (mem_positiveIntSlopes_iff.mp hk); exact_mod_cast this,
            pairwise_lt_positiveIntSlopes _⟩) (pairwise_lt_positiveIntSlopes QL) fun k ↦ ?_
        change k ∈ k₁ :: positiveIntSlopes (toLaurentOp ℂ qU Q') ↔ k ∈ positiveIntSlopes QL
        simp only [List.mem_cons, mem_positiveIntSlopes_iff, hQL_mul, newtonSlopes_mul hP'ne hQ'ne,
          Multiset.mem_add]
        constructor
        · rintro (rfl | hk)
          · exact Multiset.mem_add.mp (by rwa [← newtonSlopes_mul hP'ne hQ'ne, ← hQL_mul])
          · exact .inr hk
        · rintro (h1 | h2)
          · left; exact_mod_cast (hP'_eq _ h1)
          · exact .inr h2
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by rw [hP'deg, hP0deg]; exact hd₁_pos, hP'0.trans (hP0_0.trans hM'0), hP'van,
            (hP'nz P'.natDegree).mpr (by rw [hP'deg, hP0deg]; exact hP0d0)⟩
        · exact hrest_ok p hp
    · have hd₁_eq : d₁ = Q.natDegree :=
        le_antisymm (by simpa [M, QL, natDegree_toLaurentOp] using hd₁_le) (by omega)
      obtain ⟨Q₁, hQ₁, _, _, hQ₁_van, hQ₁_nz⟩ := exists_shift_pos_conv k₁ M'
      have hQ₁_eq : Q₁ = Q := toLaurentOp_injective qU (hQ₁.trans hQ_back.symm)
      subst hQ₁_eq
      have hM_all_le : ∀ s ∈ newtonSlopes M, s ≤ 0 := by
        rw [← hM']; exact nonpos_newtonSlopes_of_const_ne_zero
          (by rw [hM'0]; exact one_ne_zero) (by rw [hM'_deg, ← hd₁_eq]; exact hM'd₁0)
      refine ⟨[(k₁, Q₁)], ?_, ?_, by simp⟩
      · simp only [List.map_cons, List.map_nil]
        refine list_eq_of_pairwise_lt_of_mem_iff (List.pairwise_singleton _ _)
          (pairwise_lt_positiveIntSlopes QL) fun k ↦ ?_
        simp only [List.mem_singleton, mem_positiveIntSlopes_iff]
        refine ⟨fun hk ↦ hk ▸ hk₁_mem, fun hk ↦ ?_⟩
        have hle := hM_all_le _ (by rw [hM_slopes, Multiset.mem_map]; exact ⟨_, hk, rfl⟩)
        have hge := hk₁_min _ hk
        have : ((k : ℕ) : ℝ) = ((k₁ : ℕ) : ℝ) := by push_cast at hle; linarith
        exact_mod_cast this
      · intro p hp; rw [List.mem_singleton.mp hp]
        exact ⟨hQdeg1, hQ0, hQ₁_van,
          (hQ₁_nz Q₁.natDegree).mpr (by rw [← hM'_deg, hM'_deg, ← hd₁_eq]; exact hM'd₁0)⟩

/-- **Analytic pure-slope factorization theorem**:
every analytic $q$-difference operator $L \in (\mathbb{C}\{x\})[\sigma_q]$ ($q > 1$) with
$L_0 \ne 0$, nonzero leading coefficient, and integer Newton slopes factors in
$(\mathbb{C}\llparenthesis X\rrparenthesis)[\sigma_q]$ as
$L = L_0 \cdot L_{k_1} \cdots L_{k_r}$, where $L_0$ has convergent Laurent coefficients, nonzero
leading coefficient, and all Newton slopes $\le 0$, and $(k_1 < \dots < k_r)$ are the distinct
positive integer slopes of $L$ with each $L_{k_i} \in (\mathbb{C}\{x\})[\sigma_q]$ pure of slope
$k_i$ in normalized form. -/
theorem exists_pureSlope_factorization
    {q : ℝ} (hq : 1 < q) (L : ConvergentOp ℂ (realUnit hq))
    (h0 : L.coeff 0 ≠ 0) (htop : L.coeff L.natDegree ≠ 0)
    (hslopes : ∀ s ∈ newtonSlopes (toLaurentOp ℂ (realUnit hq) L), ∃ k : ℤ, (k : ℝ) = s) :
    ∃ (L₀ : LaurentOp ℂ (realUnit hq)) (factors : List (ℕ+ × ConvergentOp ℂ (realUnit hq))),
      (∀ j, (L₀.coeff j).IsConvergent) ∧
      L₀.coeff L₀.natDegree ≠ 0 ∧
      (∀ s ∈ newtonSlopes L₀, s ≤ 0) ∧
      factors.map Prod.fst = positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L) ∧
      (∀ p ∈ factors,
        1 ≤ p.2.natDegree ∧
        p.2.coeff 0 = 1 ∧
        (∀ j n, n < j * (p.1 : ℕ) → PowerSeries.coeff n (p.2.coeff j : ℂ⟦X⟧) = 0) ∧
        PowerSeries.coeff (p.2.natDegree * (p.1 : ℕ)) (p.2.coeff p.2.natDegree : ℂ⟦X⟧) ≠ 0) ∧
      toLaurentOp ℂ (realUnit hq) L =
        L₀ * (factors.map fun p ↦ toLaurentOp ℂ (realUnit hq) p.2).prod := by
  let qU := realUnit hq; let LL := toLaurentOp ℂ qU L
  have hLL_deg : LL.natDegree = L.natDegree := natDegree_toLaurentOp L
  have hL_conv (j : ℕ) : (LL.coeff j).IsConvergent := by
    rw [coeff_toLaurentOp]
    exact (LaurentSeries.isConvergent_coe_iff _).mpr (L.coeff j).property
  have hLL0 : LL.coeff 0 ≠ 0 := fun h ↦ h0 <| Subtype.ext <| PowerSeries.ext fun n ↦ by
    rw [← LaurentSeries.coeff_coe_powerSeries, ← coeff_toLaurentOp, h]; simp
  have hLLtop : LL.coeff LL.natDegree ≠ 0 := fun h ↦
    htop <| Subtype.ext <| PowerSeries.ext fun n ↦ by
      rw [← LaurentSeries.coeff_coe_powerSeries, ← coeff_toLaurentOp, ← hLL_deg, h]; simp
  obtain ⟨hu_le, hu_ne, hu_min, hu_gt⟩ := exists_zero_face_vertex hLL0
  set u := (Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes LL)).card
  have hcard : (newtonSlopes LL).card = L.natDegree := by
    rw [card_newtonSlopes_laurentOp hLL0, hLL_deg]
  by_cases hu_all : u = L.natDegree
  · have hfilt : Multiset.filter (fun s : ℝ ↦ s ≤ 0) (newtonSlopes LL) = newtonSlopes LL :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
    have hnonpos : ∀ s ∈ newtonSlopes LL, s ≤ 0 := fun s hs ↦ by
      rw [← hfilt, Multiset.mem_filter] at hs; exact hs.2
    have hnil : positiveIntSlopes LL = [] := positiveIntSlopes_eq_nil_iff.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
        not_lt_of_ge (hnonpos _ (mem_positiveIntSlopeSet_iff.mp hk)) (Nat.cast_pos.mpr k.pos)
    exact ⟨LL, [], hL_conv, hLLtop, hnonpos, by simpa [LL, qU] using hnil.symm, by simp,
      by simp [LL, qU]⟩
  · by_cases hu0 : u = 0
    · let c := LL.coeff 0
      obtain ⟨Q, hQ, hQdeg, _, hQtop⟩ :=
        exists_convergentOp_C_mul (inv_ne_zero hLL0) (hL_conv 0).inv
        (fun j ↦ by
          rw [AddValuation.map_mul]
          calc (0 : WithTop ℝ) = LaurentSeries.realAddVal ℂ (c⁻¹ * c) := by
                rw [inv_mul_cancel₀ hLL0, AddValuation.map_one]
            _ = LaurentSeries.realAddVal ℂ c⁻¹ + LaurentSeries.realAddVal ℂ c :=
                AddValuation.map_mul _ _ _
            _ ≤ LaurentSeries.realAddVal ℂ c⁻¹ + LaurentSeries.realAddVal ℂ (LL.coeff j) := by
                gcongr; have := hu_min j; rwa [hu0] at this) hLL0 hLLtop
      have hQ_slopes : newtonSlopes (toLaurentOp ℂ qU Q) = newtonSlopes LL := by
        rw [hQ, newtonSlopes_C_mul (inv_ne_zero hLL0)]
      have hQ_pos : ∀ s ∈ newtonSlopes (toLaurentOp ℂ qU Q), 0 < s := fun s hs ↦ by
        rw [hQ_slopes] at hs; by_contra hle; push Not at hle
        have : 0 < u := Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hle⟩⟩
        omega
      have hQ0 : Q.coeff 0 = 1 := Subtype.ext <| PowerSeries.ext fun n ↦ by
        rw [← LaurentSeries.coeff_coe_powerSeries, ← coeff_toLaurentOp, hQ,
          OreExtension.coeff_C_mul, inv_mul_cancel₀ hLL0]
        simp [PowerSeries.coeff_one, HahnSeries.coeff_one]
      obtain ⟨factors, hfst, hok, hprod⟩ := exists_pureSlope_factorization_pos hq Q.natDegree Q rfl
        (by omega) hQ0 hQtop hQ_pos (fun s hs ↦ hslopes s (hQ_slopes ▸ hs))
      refine ⟨OreExtension.C c, factors, fun j ↦ by
          rw [OreExtension.coeff_C]; split_ifs; exacts [hL_conv 0, LaurentSeries.isConvergent_zero],
        by
          rw [OreExtension.natDegree_C, OreExtension.coeff_C]
          simp only [↓reduceIte, ne_eq]
          exact hLL0,
        by simp [newtonSlopes_C], by rw [hfst, hQ, positiveIntSlopes_C_mul (inv_ne_zero hLL0)], hok,
        by rw [← hprod, hQ, ← mul_assoc, ← OreExtension.C_mul, mul_inv_cancel₀ hLL0,
          OreExtension.C_one, one_mul]⟩
    · set m₀ : ℤ := (LL.coeff u).order
      have hsum_m0 : (((-m₀ : ℤ) : ℝ) : WithTop ℝ) + ((m₀ : ℝ) : WithTop ℝ) = 0 := by
        rw [← WithTop.coe_add]; congr 1; push_cast; ring
      obtain ⟨L₁', hL₁', hL₁'_deg, hL₁'0, hL₁'top⟩ := exists_convergentOp_C_mul
        (c := HahnSeries.single (-m₀) (1 : ℂ)) (by simp) (LaurentSeries.isConvergent_single _ _)
        (fun j ↦ by
          rw [AddValuation.map_mul, LaurentSeries.realAddVal_single (-m₀) one_ne_zero]
          have hle := hu_min j; rw [LaurentSeries.realAddVal_of_ne_zero hu_ne] at hle
          rw [← hsum_m0]; gcongr) hLL0 hLLtop
      have hL₁'u0 : PowerSeries.coeff 0 (L₁'.coeff u : ℂ⟦X⟧) ≠ 0 := by
        rw [← LaurentSeries.coeff_coe_powerSeries, Int.natCast_zero, ← coeff_toLaurentOp, hL₁',
          OreExtension.coeff_C_mul, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg]
        exact HahnSeries.coeff_order_eq_zero.not.mpr hu_ne
      have hL₁'gt : ∀ j, u < j → PowerSeries.coeff 0 (L₁'.coeff j : ℂ⟦X⟧) = 0 := fun j hj ↦ by
        by_contra hne; have hv0 := (realAddVal_powerSeries_eq_zero_iff _).mpr hne
        rw [← coeff_toLaurentOp, hL₁', OreExtension.coeff_C_mul, AddValuation.map_mul,
          LaurentSeries.realAddVal_single (-m₀) one_ne_zero] at hv0
        have hlt := hu_gt j hj; rw [LaurentSeries.realAddVal_of_ne_zero hu_ne] at hlt
        have hpos : (0 : WithTop ℝ) <
            ((((-m₀ : ℤ) : ℝ) : WithTop ℝ)) + LaurentSeries.realAddVal ℂ (LL.coeff j) := by
          rw [← hsum_m0]; exact WithTop.add_lt_add_left WithTop.coe_ne_top hlt
        exact absurd hv0 hpos.ne'
      obtain ⟨P, Q, hPQ, hPdeg, hP0, hPd0, hQdeg, hQ0, hQtop, hQk0⟩ :=
        exists_convergent_slope_split hq L₁' u (by omega) (by omega) hL₁'0 hL₁'top hL₁'u0 hL₁'gt
      let L₀ : LaurentOp ℂ qU :=
        OreExtension.C (HahnSeries.single m₀ (1 : ℂ)) * toLaurentOp ℂ qU P
      have hLL_eq : LL = L₀ * toLaurentOp ℂ qU Q := by
        rw [mul_assoc, ← map_mul, ← hPQ, hL₁', ← mul_assoc, ← OreExtension.C_mul,
          HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one,
          OreExtension.C_one, one_mul]
      have hL₀_nonpos : ∀ s ∈ newtonSlopes L₀, s ≤ 0 := fun s hs ↦ by
        rw [newtonSlopes_C_mul (by simp)] at hs
        exact nonpos_newtonSlopes_of_const_ne_zero (hP0 ▸ hL₁'0) (hPdeg ▸ hPd0) s hs
      have hL₀_ne : L₀ ≠ 0 := fun h ↦ hLL0 (by rw [hLL_eq, h, zero_mul, OreExtension.coeff_zero])
      have hQ_ne : toLaurentOp ℂ qU Q ≠ 0 := fun h ↦ by
        have := congrArg (fun op ↦ op.coeff 0) h; rw [coeff_toLaurentOp, hQ0] at this; simp at this
      have hQ_sub : ∀ s ∈ newtonSlopes (toLaurentOp ℂ qU Q), s ∈ newtonSlopes LL := fun s hs ↦ by
        rw [hLL_eq, newtonSlopes_mul hL₀_ne hQ_ne]; exact Multiset.mem_add.mpr (.inr hs)
      obtain ⟨factors, hfst, hok, hprod⟩ := exists_pureSlope_factorization_pos hq Q.natDegree Q rfl
        (by omega) hQ0 hQtop (pos_newtonSlopes_of_const_one_tail_vanish hQ0 hQk0)
        (fun s hs ↦ hslopes s (hQ_sub s hs))
      have hL₀_u_ne : L₀.coeff u ≠ 0 := by
        rw [OreExtension.coeff_C_mul, coeff_toLaurentOp]
        refine mul_ne_zero (by simp) fun h ↦ hPd0 ?_
        rw [← LaurentSeries.coeff_coe_powerSeries, Int.natCast_zero, h]; simp
      have hL₀_deg : L₀.natDegree = u := le_antisymm
        (OreExtension.natDegree_le_iff.mpr fun j hj ↦ by
          rw [OreExtension.coeff_C_mul,
            OreExtension.coeff_eq_zero_of_natDegree_lt
              (by rw [natDegree_toLaurentOp, hPdeg]; exact hj),
            mul_zero]) (OreExtension.le_natDegree_of_ne_zero hL₀_u_ne)
      refine ⟨L₀, factors, fun j ↦ by
          rw [OreExtension.coeff_C_mul, coeff_toLaurentOp]
          exact (LaurentSeries.isConvergent_single _ _).mul
            ((LaurentSeries.isConvergent_coe_iff _).mpr (P.coeff j).property),
        by rwa [hL₀_deg], hL₀_nonpos, ?_, hok, by rwa [← hprod]⟩
      rw [hfst]
      refine list_eq_of_pairwise_lt_of_mem_iff (pairwise_lt_positiveIntSlopes _)
        (pairwise_lt_positiveIntSlopes _) fun k ↦ ?_
      change k ∈ positiveIntSlopes (toLaurentOp ℂ qU Q) ↔ k ∈ positiveIntSlopes LL
      simp only [mem_positiveIntSlopes_iff, hLL_eq, newtonSlopes_mul hL₀_ne hQ_ne, Multiset.mem_add]
      exact ⟨.inr, fun h ↦ h.resolve_left fun h1 ↦
        not_lt_of_ge (hL₀_nonpos _ h1) (Nat.cast_pos.mpr k.pos)⟩

end PureSlopeFactorization

end QDifference
