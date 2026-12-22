module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFourthMoment

/-!
# Global Zero Count, Separated Reduction, and Type II Fourth-Moment Bound

Helper module for `HuxleyZeroDensity` proving:
1. `RiemannZeta.exists_zetaZeroCount_zero_le`: global zero-count bound `N(0, T) ≪ T log T`.
2. `RiemannZeta.exists_separated_zero_reduction`: parity-bucket reduction to `1`-separated zeros.
3. `RiemannZeta.exists_type_II_card_le`: Type II cardinality bound via Ingham's fourth moment.
-/

open scoped Real Topology
open Complex Filter MeasureTheory Set

namespace RiemannZeta

/-! ### Section 1: Global Zero-Count Bound and `1`-Separated Reduction -/

/-- Global zero-count bound: `zetaZeroCount 0 T ≤ C * T * Real.log T` for all `T ≥ 2`. -/
public theorem exists_zetaZeroCount_zero_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaZeroCount 0 T : ℝ) ≤ C * T * Real.log T := by
  obtain ⟨C₁, hC₁, hunit⟩ := exists_zetaZeroCount_unit_strip_le
  set N₀ : ℕ := zetaZeroCount 0 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(N₀ : ℝ) / Real.log 2 + 6 * C₁ + 1, by positivity, fun T hT ↦ ?_⟩
  set K : ℕ := Nat.ceil T
  have hT_le_K : T ≤ (K : ℝ) := Nat.le_ceil T
  have hK_le : (K : ℝ) ≤ 2 * T := by
    have hlt : (K : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hK_mono : zetaZeroCount 0 T ≤ zetaZeroCount 0 (K : ℝ) :=
    zetaZeroCount_mono_right hT_le_K
  have hteles : ∀ n : ℕ, zetaZeroCount 0 (n : ℝ) ≤
      N₀ + ∑ k ∈ Finset.range n, (zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ)) := by
    intro n
    induction n with
    | zero => simp [N₀]
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hle : zetaZeroCount 0 (m : ℝ) ≤ zetaZeroCount 0 ((m : ℝ) + 1) :=
        zetaZeroCount_mono_right (by linarith)
      omega
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogK_nn : 0 ≤ Real.log ((K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hsum_le : ((∑ k ∈ Finset.range K,
      (zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ)) : ℕ) : ℝ) ≤
      6 * C₁ * T * Real.log T := by
    rw [Nat.cast_sum]
    have hlogK : Real.log ((K : ℝ) + 2) ≤ 3 * Real.log T := by
      have hT2 : 4 ≤ T * T := by nlinarith
      have h1 : (K : ℝ) + 2 ≤ T ^ (3 : ℕ) := by rw [pow_three]; nlinarith
      calc Real.log ((K : ℝ) + 2)
          ≤ Real.log (T ^ (3 : ℕ)) := Real.log_le_log (by positivity) h1
        _ = 3 * Real.log T := by rw [Real.log_pow]; push_cast; rfl
    calc ∑ k ∈ Finset.range K,
          ((zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range K, (C₁ * Real.log ((K : ℝ) + 2)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < K := Finset.mem_range.mp hk
          have h1 := hunit (k : ℝ) (Nat.cast_nonneg k)
          have h2 : Real.log ((k : ℝ) + 2) ≤ Real.log ((K : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ K + 2))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
      _ = (K : ℝ) * (C₁ * Real.log ((K : ℝ) + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * T) * (C₁ * (3 * Real.log T)) := by
          gcongr
      _ = 6 * C₁ * T * Real.log T := by ring
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hN₀_le : (N₀ : ℝ) ≤ ((N₀ : ℝ) / Real.log 2) * T * Real.log T := by
    have h1 : (N₀ : ℝ) ≤ ((N₀ : ℝ) / Real.log 2) * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogT_ge (Nat.cast_nonneg N₀)
    have h2 : 0 ≤ ((N₀ : ℝ) / Real.log 2) * Real.log T := by positivity
    nlinarith
  have hcast : (zetaZeroCount 0 T : ℝ) ≤ (N₀ : ℝ) +
      ((∑ k ∈ Finset.range K,
        (zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ)) : ℕ) : ℝ) := by
    exact_mod_cast hK_mono.trans (hteles K)
  have hpos_term : 0 ≤ T * Real.log T := by positivity
  linarith

/-- Parity-bucket reduction: any finite set `Z` of critical-strip zeros with `|Im ρ| ≤ T` (`T ≥ 3`)
has total multiplicity bounded by `C * log T * (S_even.card + S_odd.card)` for two `1`-separated
subsets `S_even, S_odd ⊆ Z`. -/
public theorem exists_separated_zero_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (Z : Finset ℂ), 3 ≤ T →
      (∀ ρ ∈ Z, riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      ∃ S₁ S₂ : Finset ℂ, S₁ ⊆ Z ∧ S₂ ⊆ Z ∧
        (∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₁, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) ∧
        (∀ ρ₁ ∈ S₂, ∀ ρ₂ ∈ S₂, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) ∧
        ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) ≤ C * Real.log T * ((S₁.card : ℝ) + (S₂.card : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hball⟩ := exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨2 * C₀, by positivity, fun T Z hT hZ ↦ ?_⟩
  let bkt : ℂ → ℤ := fun ρ ↦ Int.floor ρ.im
  have hhalf : ∀ W : Finset ℂ, W ⊆ Z →
      (∀ ρ₁ ∈ W, ∀ ρ₂ ∈ W, bkt ρ₁ ≠ bkt ρ₂ →
        bkt ρ₁ + 2 ≤ bkt ρ₂ ∨ bkt ρ₂ + 2 ≤ bkt ρ₁) →
      ∃ S : Finset ℂ, S ⊆ W ∧
        (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) ∧
        ∑ ρ ∈ W, (zetaZeroOrder ρ : ℝ) ≤ (2 * C₀ * Real.log T) * (S.card : ℝ) := by
    intro W hWZ hgap
    set B : Finset ℤ := W.image bkt
    have hne_fib : ∀ m ∈ B, ∃ ρ ∈ W, bkt ρ = m := fun m hm ↦ Finset.mem_image.mp hm
    let rep : ℤ → ℂ := fun m ↦ if h : m ∈ B then Classical.choose (hne_fib m h) else 0
    have hrep_mem : ∀ m ∈ B, rep m ∈ W ∧ bkt (rep m) = m := fun m hm ↦ by
      simp only [rep, hm, ↓reduceDIte]
      exact Classical.choose_spec (hne_fib m hm)
    set S : Finset ℂ := B.image rep
    have hSW : S ⊆ W := by
      intro ρ hρ
      obtain ⟨m, hmB, rfl⟩ := Finset.mem_image.mp hρ
      exact (hrep_mem m hmB).1
    have hcard : S.card = B.card := by
      refine Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
      have h1 := (hrep_mem m₁ hm₁).2
      have h2 := (hrep_mem m₂ hm₂).2
      rw [heq] at h1
      exact h1.symm.trans h2
    have hsep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im| := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ hne
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hρ₁
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hρ₂
      have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (congrArg rep h)
      have hb1 : bkt (rep m₁) = m₁ := (hrep_mem m₁ hm₁).2
      have hb2 : bkt (rep m₂) = m₂ := (hrep_mem m₂ hm₂).2
      have hg : m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁ := by
        rw [← hb1, ← hb2]
        exact hgap _ (hrep_mem m₁ hm₁).1 _ (hrep_mem m₂ hm₂).1 (by rw [hb1, hb2]; exact hm_ne)
      have hlo1 : (m₁ : ℝ) ≤ (rep m₁).im := by
        have h : (bkt (rep m₁) : ℝ) ≤ (rep m₁).im := Int.floor_le _; rwa [hb1] at h
      have hhi1 : (rep m₁).im < (m₁ : ℝ) + 1 := by
        have h : (rep m₁).im < (bkt (rep m₁) : ℝ) + 1 := Int.lt_floor_add_one _; rwa [hb1] at h
      have hlo2 : (m₂ : ℝ) ≤ (rep m₂).im := by
        have h : (bkt (rep m₂) : ℝ) ≤ (rep m₂).im := Int.floor_le _; rwa [hb2] at h
      have hhi2 : (rep m₂).im < (m₂ : ℝ) + 1 := by
        have h : (rep m₂).im < (bkt (rep m₂) : ℝ) + 1 := Int.lt_floor_add_one _; rwa [hb2] at h
      rcases hg with h2 | h2
      · have h2R : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) := by exact_mod_cast h2
        rw [abs_of_neg (by linarith)]; linarith
      · have h2R : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by exact_mod_cast h2
        rw [abs_of_pos (by linarith)]; linarith
    have hfib_le : ∀ m ∈ B,
        ∑ ρ ∈ W.filter (fun ρ ↦ bkt ρ = m), (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * Real.log T := by
      intro m hm
      have hsub : W.filter (fun ρ ↦ bkt ρ = m) ⊆
          zetaZerosInClosedBall ((2 : ℂ) + ((m : ℝ) : ℂ) * I) 4 := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hζ, hre0, hre1, _⟩ := hZ ρ (hWZ hρ.1)
        have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ
        have hζ₁ : riemannZeta₁ ρ = 0 := (riemannZeta₁_eq_zero_iff hρ1).mpr hζ
        have hlo : (m : ℝ) ≤ ρ.im := by
          have h : (bkt ρ : ℝ) ≤ ρ.im := Int.floor_le _; rwa [hρ.2] at h
        have hhi : ρ.im < (m : ℝ) + 1 := by
          have h : ρ.im < (bkt ρ : ℝ) + 1 := Int.lt_floor_add_one _; rwa [hρ.2] at h
        rw [mem_zetaZerosInClosedBall]
        refine ⟨?_, hζ₁⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff_re : |(ρ - ((2 : ℂ) + ((m : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, Complex.re_ofNat, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have hdiff_im : |(ρ - ((2 : ℂ) + ((m : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, Complex.im_ofNat, ofReal_im, mul_im, I_re, mul_zero,
            ofReal_re, I_im, mul_one, add_zero]
          rw [abs_le]; constructor <;> linarith
        have hle := Complex.norm_le_abs_re_add_abs_im (ρ - ((2 : ℂ) + ((m : ℝ) : ℂ) * I))
        linarith
      have hsum_cast : ∑ ρ ∈ W.filter (fun ρ ↦ bkt ρ = m), (zetaZeroOrder ρ : ℝ) ≤
          ((∑ ρ ∈ zetaZerosInClosedBall ((2 : ℂ) + ((m : ℝ) : ℂ) * I) 4,
            zetaZeroOrder ρ : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.sum_le_sum_of_subset hsub
      have hm_abs : |(m : ℝ)| + 2 ≤ T ^ (2 : ℕ) := by
        have hrepZ := hZ (rep m) (hWZ (hrep_mem m hm).1)
        have hbm : bkt (rep m) = m := (hrep_mem m hm).2
        have hlo : (m : ℝ) ≤ (rep m).im := by
          have h : (bkt (rep m) : ℝ) ≤ (rep m).im := Int.floor_le _; rwa [hbm] at h
        have hhi : (rep m).im < (m : ℝ) + 1 := by
          have h : (rep m).im < (bkt (rep m) : ℝ) + 1 := Int.lt_floor_add_one _; rwa [hbm] at h
        have hrep_im := abs_le.mp hrepZ.2.2.2
        have hm_le : |(m : ℝ)| ≤ T + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      have hlog_m : Real.log (|(m : ℝ)| + 2) ≤ 2 * Real.log T := by
        calc Real.log (|(m : ℝ)| + 2)
            ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log (by positivity) hm_abs
          _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; rfl
      calc ∑ ρ ∈ W.filter (fun ρ ↦ bkt ρ = m), (zetaZeroOrder ρ : ℝ)
          ≤ C₀ * Real.log (|(m : ℝ)| + 2) := hsum_cast.trans (hball (m : ℝ))
        _ ≤ C₀ * (2 * Real.log T) := mul_le_mul_of_nonneg_left hlog_m hC₀.le
        _ = 2 * C₀ * Real.log T := by ring
    refine ⟨S, hSW, hsep, ?_⟩
    have hpart := Finset.sum_fiberwise_of_maps_to (s := W) (t := B) (g := bkt)
      (f := fun ρ ↦ (zetaZeroOrder ρ : ℝ)) (fun ρ hρ ↦ Finset.mem_image_of_mem bkt hρ)
    rw [← hpart]
    calc ∑ m ∈ B, ∑ ρ ∈ W.filter (fun ρ ↦ bkt ρ = m), (zetaZeroOrder ρ : ℝ)
        ≤ ∑ _m ∈ B, (2 * C₀ * Real.log T) := Finset.sum_le_sum hfib_le
      _ = (B.card : ℝ) * (2 * C₀ * Real.log T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * C₀ * Real.log T) * (S.card : ℝ) := by rw [hcard]; ring
  set W₁ : Finset ℂ := Z.filter fun ρ ↦ bkt ρ % 2 = 0
  set W₂ : Finset ℂ := Z.filter fun ρ ↦ bkt ρ % 2 ≠ 0
  obtain ⟨S₁, hS₁W, hsep₁, hbd₁⟩ := hhalf W₁ (Finset.filter_subset _ Z) fun ρ₁ h₁ ρ₂ h₂ hne ↦ by
    have hm1 := (Finset.mem_filter.mp h₁).2
    have hm2 := (Finset.mem_filter.mp h₂).2
    omega
  obtain ⟨S₂, hS₂W, hsep₂, hbd₂⟩ := hhalf W₂ (Finset.filter_subset _ Z) fun ρ₁ h₁ ρ₂ h₂ hne ↦ by
    have hm1 := (Finset.mem_filter.mp h₁).2
    have hm2 := (Finset.mem_filter.mp h₂).2
    omega
  refine ⟨S₁, S₂, hS₁W.trans (Finset.filter_subset _ Z), hS₂W.trans (Finset.filter_subset _ Z),
    hsep₁, hsep₂, ?_⟩
  have hsplit : ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) =
      (∑ ρ ∈ W₁, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ W₂, (zetaZeroOrder ρ : ℝ) := by
    simpa [W₁, W₂] using (Finset.sum_filter_add_sum_filter_not Z
      (fun ρ ↦ bkt ρ % 2 = 0) (fun ρ ↦ (zetaZeroOrder ρ : ℝ))).symm
  rw [hsplit]
  linarith

/-! ### Section 2: Type II Zero Count via Fourth Moment of `riemannZeta` -/

/-- Exact value `∫ v : ℝ, Real.exp (-|v|) = 2`. -/
private lemma integral_exp_neg_abs : ∫ v : ℝ, Real.exp (-|v|) = 2 := by
  have hint : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_abs_mul zero_lt_one
  have hpos_int : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) = 1 := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..R, Real.exp (-v)) atTop (𝓝 1) := by
      have heq : ∀ R : ℝ, ∫ v in (0 : ℝ)..R, Real.exp (-v) = 1 - Real.exp (-R) := fun R ↦ by
        have hd : ∀ v ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-v)) v := fun v _ ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) v := (hasDerivAt_id v).neg
          have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-v) * -1) v := h1.exp
          have h3 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (-(Real.exp (-v) * -1)) v := h2.neg
          simpa using h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 R)]
        simp; ring
      simp_rw [heq]
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.sub h0
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (f := fun v : ℝ ↦ Real.exp (-v)) (b := id)
      (by
        refine (hint.integrableOn (s := Set.Ioi 0)).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
        dsimp only; rw [abs_of_pos hv])
      tendsto_id
    exact tendsto_nhds_unique hlim htend
  have hIoi : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-|v|) = 1 := by
    rw [← hpos_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [abs_of_pos hv]
  have hneg_int : ∫ v in Set.Iic (0 : ℝ), Real.exp v = 1 := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..(0 : ℝ), Real.exp v) atTop (𝓝 1) := by
      have heq : ∀ R : ℝ, ∫ v in (-R)..(0 : ℝ), Real.exp v = 1 - Real.exp (-R) := fun R ↦ by
        have hd : ∀ v ∈ Set.uIcc (-R) (0 : ℝ), HasDerivAt Real.exp (Real.exp v) v :=
          fun v _ ↦ Real.hasDerivAt_exp v
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) (-R) 0), Real.exp_zero]
      simp_rw [heq]
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.sub h0
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (b := (0 : ℝ))
      (f := Real.exp) (a := fun R : ℝ ↦ -R)
      (by
        refine (hint.integrableOn (s := Set.Iic 0)).congr_fun (fun v hv ↦ ?_) measurableSet_Iic
        dsimp only; rw [abs_of_nonpos hv, neg_neg])
      tendsto_neg_atTop_atBot
    exact tendsto_nhds_unique hlim htend
  have hIic : ∫ v in (Set.Ioi (0 : ℝ))ᶜ, Real.exp (-|v|) = 1 := by
    rw [Set.compl_Ioi, ← hneg_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
      rw [abs_of_nonpos hv, neg_neg]
  rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint, hIoi, hIic]
  norm_num

/-- Elementary `L²` Cauchy–Schwarz inequality on `ℝ` via quadratic nonnegativity. -/
private lemma sq_integral_mul_le {a b : ℝ → ℝ}
    (ha2 : Integrable (fun v ↦ a v ^ 2)) (hb2 : Integrable (fun v ↦ b v ^ 2))
    (hab : Integrable (fun v ↦ a v * b v)) :
    (∫ v : ℝ, a v * b v) ^ 2 ≤ (∫ v : ℝ, a v ^ 2) * (∫ v : ℝ, b v ^ 2) := by
  set A : ℝ := ∫ v : ℝ, a v ^ 2
  set B : ℝ := ∫ v : ℝ, a v * b v
  set C : ℝ := ∫ v : ℝ, b v ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A + 2 * lam * B + C := fun lam ↦ by
    have hnn : 0 ≤ ∫ v : ℝ, (lam * a v + b v) ^ 2 :=
      MeasureTheory.integral_nonneg fun v ↦ sq_nonneg _
    have hexp : (fun v : ℝ ↦ (lam * a v + b v) ^ 2) =
        fun v ↦ lam ^ 2 * a v ^ 2 + (2 * lam * (a v * b v) + b v ^ 2) := by
      ext v; ring
    have hi1 := MeasureTheory.integral_add (ha2.const_mul (lam ^ 2))
      ((hab.const_mul (2 * lam)).add hb2)
    have hi2 := MeasureTheory.integral_add (hab.const_mul (2 * lam)) hb2
    dsimp only [Pi.add_apply] at hi1 hi2
    rw [hexp, hi1, hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    dsimp only [A, B, C]; linarith
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at h
      have hmul : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at h
    have hdiv : B ^ 2 / A ≤ C := by linarith
    have hmul := (div_le_iff₀ hApos).mp hdiv
    linarith

/-- Double Cauchy–Schwarz for exponential weight `exp(-|v|)`:
`(∫ g v * exp(-|v|))^4 ≤ 8 * ∫ (g v)^4 * exp(-|v|)`. -/
private lemma pow_four_integral_mul_exp_le {g : ℝ → ℝ} (hg_nn : ∀ v, 0 ≤ g v)
    (h1 : Integrable (fun v ↦ g v * Real.exp (-|v|)))
    (h2 : Integrable (fun v ↦ g v ^ 2 * Real.exp (-|v|)))
    (h4 : Integrable (fun v ↦ g v ^ 4 * Real.exp (-|v|))) :
    (∫ v : ℝ, g v * Real.exp (-|v|)) ^ 4 ≤ 8 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|) := by
  have hexp_sq : ∀ v : ℝ, Real.exp (-|v| / 2) ^ 2 = Real.exp (-|v|) := fun v ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hint_exp : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_abs_mul zero_lt_one
  have hcs1 : (∫ v : ℝ, g v * Real.exp (-|v|)) ^ 2 ≤ 2 * ∫ v : ℝ, g v ^ 2 * Real.exp (-|v|) := by
    have h := sq_integral_mul_le (a := fun v ↦ g v * Real.exp (-|v| / 2))
      (b := fun v ↦ Real.exp (-|v| / 2))
      (by simpa [mul_pow, hexp_sq] using h2)
      (by simpa [hexp_sq] using hint_exp)
      (by simpa [mul_assoc, ← Real.exp_add, show ∀ v : ℝ, -|v| / 2 + -|v| / 2 = -|v| from
        fun v ↦ by ring] using h1)
    have hlhs : (fun v : ℝ ↦ g v * Real.exp (-|v| / 2) * Real.exp (-|v| / 2)) =
        fun v ↦ g v * Real.exp (-|v|) := by
      ext v; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have ha_eq : (fun v : ℝ ↦ (g v * Real.exp (-|v| / 2)) ^ 2) =
        fun v ↦ g v ^ 2 * Real.exp (-|v|) := by
      ext v; rw [mul_pow, hexp_sq]
    have hb_eq : (fun v : ℝ ↦ Real.exp (-|v| / 2) ^ 2) = fun v ↦ Real.exp (-|v|) := by
      ext v; exact hexp_sq v
    rw [hlhs, ha_eq, hb_eq, integral_exp_neg_abs] at h
    linarith
  have hcs2 : (∫ v : ℝ, g v ^ 2 * Real.exp (-|v|)) ^ 2 ≤
      2 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|) := by
    have h := sq_integral_mul_le (a := fun v ↦ g v ^ 2 * Real.exp (-|v| / 2))
      (b := fun v ↦ Real.exp (-|v| / 2))
      (by simpa [mul_pow, hexp_sq, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h4)
      (by simpa [hexp_sq] using hint_exp)
      (by simpa [mul_assoc, ← Real.exp_add, show ∀ v : ℝ, -|v| / 2 + -|v| / 2 = -|v| from
        fun v ↦ by ring] using h2)
    have hlhs : (fun v : ℝ ↦ g v ^ 2 * Real.exp (-|v| / 2) * Real.exp (-|v| / 2)) =
        fun v ↦ g v ^ 2 * Real.exp (-|v|) := by
      ext v; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have ha_eq : (fun v : ℝ ↦ (g v ^ 2 * Real.exp (-|v| / 2)) ^ 2) =
        fun v ↦ g v ^ 4 * Real.exp (-|v|) := by
      ext v; rw [mul_pow, hexp_sq]; ring
    have hb_eq : (fun v : ℝ ↦ Real.exp (-|v| / 2) ^ 2) = fun v ↦ Real.exp (-|v|) := by
      ext v; exact hexp_sq v
    rw [hlhs, ha_eq, hb_eq, integral_exp_neg_abs] at h
    linarith
  have hI1_nn : 0 ≤ ∫ v : ℝ, g v * Real.exp (-|v|) :=
    MeasureTheory.integral_nonneg fun v ↦ mul_nonneg (hg_nn v) (Real.exp_pos _).le
  calc (∫ v : ℝ, g v * Real.exp (-|v|)) ^ 4
      = ((∫ v : ℝ, g v * Real.exp (-|v|)) ^ 2) ^ 2 := by ring
    _ ≤ (2 * ∫ v : ℝ, g v ^ 2 * Real.exp (-|v|)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = 4 * (∫ v : ℝ, g v ^ 2 * Real.exp (-|v|)) ^ 2 := by ring
    _ ≤ 4 * (2 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|)) := by gcongr
    _ = 8 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|) := by ring

/-- Exponential decay sum over a `1`-separated finite set in `ℂ`:
`∑ ρ ∈ S, exp(-c * |t - ρ.im|) ≤ 2 / (1 - exp(-c))`. -/
private lemma sum_exp_neg_abs_sub_le {c : ℝ} (hc : 0 < c) (t : ℝ) {S : Finset ℂ}
    (hsep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ ρ ∈ S, Real.exp (-c * |t - ρ.im|) ≤ 2 / (1 - Real.exp (-c)) := by
  classical
  set r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := hasSum_geometric_of_lt_one hr_pos.le hr_lt1
  have hside : ∀ W : Finset ℂ, W ⊆ S → (∀ ρ ∈ W, 0 ≤ t - ρ.im ∨ 0 ≤ ρ.im - t) →
      ∀ φ : ℂ → ℕ, Set.InjOn φ W → (∀ ρ ∈ W, (φ ρ : ℝ) ≤ |t - ρ.im|) →
      ∑ ρ ∈ W, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := by
    intro W _ _ φ hinj hle
    calc ∑ ρ ∈ W, Real.exp (-c * |t - ρ.im|)
        ≤ ∑ ρ ∈ W, r ^ (φ ρ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hpow : r ^ (φ ρ) = Real.exp (-c * (φ ρ : ℝ)) := by
            dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
          rw [hpow]
          exact Real.exp_le_exp.mpr (by nlinarith [hle ρ hρ])
      _ = ∑ k ∈ W.image φ, r ^ k := (Finset.sum_image (by
            intro x hx y hy hxy; exact hinj hx hy hxy)).symm
      _ ≤ ∑' k : ℕ, r ^ k := hgeom.summable.sum_le_tsum _ (fun k _ ↦ pow_nonneg hr_pos.le k)
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
  set S_le : Finset ℂ := S.filter fun ρ ↦ ρ.im ≤ t
  set S_gt : Finset ℂ := S.filter fun ρ ↦ ¬ ρ.im ≤ t
  have h1 : ∑ ρ ∈ S_le, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := by
    refine hside S_le (Finset.filter_subset _ S) (fun ρ hρ ↦ Or.inl (by
      linarith [(Finset.mem_filter.mp hρ).2])) (fun ρ ↦ Nat.floor (t - ρ.im)) ?_ ?_
    · intro ρ₁ h₁ ρ₂ h₂ heq
      by_contra hne
      have hsep12 := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne
      have hnn1 : 0 ≤ t - ρ₁.im := by linarith [(Finset.mem_filter.mp h₁).2]
      have hnn2 : 0 ≤ t - ρ₂.im := by linarith [(Finset.mem_filter.mp h₂).2]
      have hlo1 := Nat.floor_le hnn1
      have hhi1 := Nat.lt_floor_add_one (t - ρ₁.im)
      have hlo2 := Nat.floor_le hnn2
      have hhi2 := Nat.lt_floor_add_one (t - ρ₂.im)
      have heqR : (Nat.floor (t - ρ₁.im) : ℝ) = (Nat.floor (t - ρ₂.im) : ℝ) := by exact_mod_cast heq
      have hlt : |ρ₁.im - ρ₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · intro ρ hρ
      have hnn : 0 ≤ t - ρ.im := by linarith [(Finset.mem_filter.mp hρ).2]
      rw [abs_of_nonneg hnn]
      exact Nat.floor_le hnn
  have h2 : ∑ ρ ∈ S_gt, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := by
    refine hside S_gt (Finset.filter_subset _ S) (fun ρ hρ ↦ Or.inr (by
      have := (Finset.mem_filter.mp hρ).2; linarith)) (fun ρ ↦ Nat.floor (ρ.im - t)) ?_ ?_
    · intro ρ₁ h₁ ρ₂ h₂ heq
      by_contra hne
      have hsep12 := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne
      have hnn1 : 0 ≤ ρ₁.im - t := by have := (Finset.mem_filter.mp h₁).2; linarith
      have hnn2 : 0 ≤ ρ₂.im - t := by have := (Finset.mem_filter.mp h₂).2; linarith
      have hlo1 := Nat.floor_le hnn1
      have hhi1 := Nat.lt_floor_add_one (ρ₁.im - t)
      have hlo2 := Nat.floor_le hnn2
      have hhi2 := Nat.lt_floor_add_one (ρ₂.im - t)
      have heqR : (Nat.floor (ρ₁.im - t) : ℝ) = (Nat.floor (ρ₂.im - t) : ℝ) := by exact_mod_cast heq
      have hlt : |ρ₁.im - ρ₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · intro ρ hρ
      have hnn : 0 ≤ ρ.im - t := by have := (Finset.mem_filter.mp hρ).2; linarith
      rw [abs_sub_comm, abs_of_nonneg hnn]
      exact Nat.floor_le hnn
  have hsplit : ∑ ρ ∈ S, Real.exp (-c * |t - ρ.im|) =
      (∑ ρ ∈ S_le, Real.exp (-c * |t - ρ.im|)) + ∑ ρ ∈ S_gt, Real.exp (-c * |t - ρ.im|) := by
    simpa [S_le, S_gt] using (Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ ρ.im ≤ t)
      (fun ρ ↦ Real.exp (-c * |t - ρ.im|))).symm
  rw [hsplit, div_eq_mul_inv]
  linarith

/-- Polynomial-times-exponential bound on `[0, ∞)`: `(1 + x)^A * exp(-c * x) ≤ C`. -/
private lemma exists_one_add_rpow_mul_exp_neg_le (A : ℝ) (_hA : 0 ≤ A) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ A * Real.exp (-c * x) ≤ C := by
  set n : ℕ := Nat.ceil A
  have hAn : A ≤ (n : ℝ) := Nat.le_ceil A
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine ⟨(2 : ℝ) ^ n * (1 + (n.factorial : ℝ) / c ^ n), by positivity, fun x hx ↦ ?_⟩
  have h1 : (1 + x) ^ A ≤ (1 + x) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hAn
  have h2 : (1 + x) ^ n ≤ (2 : ℝ) ^ n * (1 + x ^ n) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1x : (1 + x) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have hnn : 0 ≤ x ^ n := pow_nonneg hx n
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    · have h1x : (1 + x) ^ n ≤ (2 * x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      rw [mul_pow] at h1x
      have hnn : 0 ≤ (2 : ℝ) ^ n := by positivity
      nlinarith
  have hxn : x ^ n * Real.exp (-c * x) ≤ (n.factorial : ℝ) / c ^ n := by
    have hcx_nn : 0 ≤ c * x := mul_nonneg hc.le hx
    have hpow := Real.pow_div_factorial_le_exp (c * x) hcx_nn n
    rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
    rw [show -c * x = -(c * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc n)]
    linarith
  have hexp_le1 : Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc (1 + x) ^ A * Real.exp (-c * x)
      ≤ (1 + x) ^ n * Real.exp (-c * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ ((2 : ℝ) ^ n * (1 + x ^ n)) * Real.exp (-c * x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * (Real.exp (-c * x) + x ^ n * Real.exp (-c * x)) := by ring
    _ ≤ (2 : ℝ) ^ n * (1 + (n.factorial : ℝ) / c ^ n) := by gcongr

/-- Integrability of `‖ζ(1/2 + (t₀ + v)I)‖^k * exp(-c * |v|)` for any `k : ℕ`, `t₀ : ℝ`, `c > 0`. -/
private lemma integrable_norm_riemannZeta_half_pow_mul_exp (k : ℕ) (t₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun v : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k * Real.exp (-c * |v|) := by
  obtain ⟨Cζ, A, hCζ, hA, hζ⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) (1 / 2)
  have hcont_line : Continuous fun u : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (u : ℂ) * I)‖ := by
    refine (continuous_iff_continuousAt.mpr fun u ↦ ?_).norm
    have hne : ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_line.continuousOn
  set K : ℝ := max Cζ (max M 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans (le_max_right _ _))
  have hall : ∀ u : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + (u : ℂ) * I)‖ ≤ K * (1 + |u|) ^ A := fun u ↦ by
    rcases le_or_gt 1 |u| with hu | hu
    · have h1 := hζ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) (by simp) (by simp) (by simpa using hu)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        add_zero, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu.le
      have h1 : ‖riemannZeta ((1 / 2 : ℝ) + (u : ℂ) * I)‖ ≤ M := by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM u hmem
      have h2 : (1 : ℝ) ≤ (1 + |u|) ^ A := Real.one_le_rpow (by linarith [abs_nonneg u]) hA
      have hMK : M ≤ K := (le_max_left M 1).trans (le_max_right _ _)
      nlinarith
  obtain ⟨Ce, hCe, hpoly⟩ := exists_one_add_rpow_mul_exp_neg_le ((k : ℝ) * A) (by positivity)
    (half_pos hc)
  have hcont : Continuous fun v : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k * Real.exp (-c * |v|) :=
    ((hcont_line.comp (continuous_const.add continuous_id)).pow k).mul (by fun_prop)
  refine ((integrable_exp_neg_abs_mul (half_pos hc)).const_mul
    (K ^ k * (1 + |t₀|) ^ ((k : ℝ) * A) * Ce)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
  have h1 : ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k ≤
      (K * (1 + |t₀ + v|) ^ A) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hall (t₀ + v)) k
  have h2 : (1 + |t₀ + v|) ≤ (1 + |t₀|) * (1 + |v|) := by
    have htri := abs_add_le t₀ v
    nlinarith [abs_nonneg t₀, abs_nonneg v]
  have h3 : ((1 + |t₀ + v|) ^ A) ^ k ≤ (1 + |t₀|) ^ ((k : ℝ) * A) * (1 + |v|) ^ ((k : ℝ) * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm A (k : ℝ),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hexp_split : Real.exp (-c * |v|) =
      Real.exp (-(c / 2) * |v|) * Real.exp (-(c / 2) * |v|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k * Real.exp (-c * |v|)
      ≤ (K ^ k * ((1 + |t₀ + v|) ^ A) ^ k) * Real.exp (-c * |v|) := by
        rw [← mul_pow]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (K ^ k * ((1 + |t₀|) ^ ((k : ℝ) * A) * (1 + |v|) ^ ((k : ℝ) * A))) *
          (Real.exp (-(c / 2) * |v|) * Real.exp (-(c / 2) * |v|)) := by
        rw [← hexp_split]; gcongr
    _ = K ^ k * (1 + |t₀|) ^ ((k : ℝ) * A) *
          ((1 + |v|) ^ ((k : ℝ) * A) * Real.exp (-(c / 2) * |v|)) * Real.exp (-(c / 2) * |v|) := by
        ring
    _ ≤ K ^ k * (1 + |t₀|) ^ ((k : ℝ) * A) * Ce * Real.exp (-(c / 2) * |v|) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hpoly |v| (abs_nonneg v)) (by positivity)) (Real.exp_pos _).le

/-- Type II cardinality bound: any `1`-separated set of Type II zeros with `σ ≤ ρ.re`, `|ρ.im| ≤ T`
has cardinality `≤ C * T^((12/5)(1 - σ)) * (Real.log T)^4`. -/
public theorem exists_type_II_card_le (C_II : ℝ) (hC_II : 0 < C_II) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (7 / 12 : ℝ) < σ → σ ≤ 1 →
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S,
        (1 / 4 : ℝ) ≤ C_II * (T ^ (3 / 5 : ℝ)) ^ (1 / 2 - ρ.re) *
          Real.sqrt (T ^ (1 / 20 : ℝ)) *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            Real.exp (-|v|)) →
      (S.card : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4 := by
  obtain ⟨C₄, hC₄, hfourth⟩ := exists_integral_norm_riemannZeta_pow_four_le
  set f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ pow_nonneg (norm_nonneg _) 4
  have hf_cont : Continuous f := by
    refine ((continuous_iff_continuousAt.mpr fun t ↦ ?_).norm).pow 4
    have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  have htail_int : Integrable fun t : ℝ ↦ f t * Real.exp (-(1 / 4 : ℝ) * |t|) := by
    simpa only [f, zero_add] using integrable_norm_riemannZeta_half_pow_mul_exp 4 0 (by norm_num)
  set I_tail : ℝ := ∫ t : ℝ, f t * Real.exp (-(1 / 4 : ℝ) * |t|)
  have hI_tail_nn : 0 ≤ I_tail :=
    MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (hf_nn t) (Real.exp_pos _).le
  set C_tot : ℝ := 2048 * C_II ^ 4 * (128 * C₄ + 6 * I_tail + 1)
  refine ⟨C_tot, by positivity, fun T σ S hT hσ_lo hσ_hi hS hsep hII ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge2 : 2 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  set X : ℝ := T ^ (1 / 20 : ℝ)
  set Y : ℝ := T ^ (3 / 5 : ℝ)
  have hY_ge1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by norm_num)
  have hX_nn : 0 ≤ X := by positivity
  -- Raise each Type II inequality to the 4th power and apply double Cauchy–Schwarz.
  have hpt_pow4 : ∀ ρ ∈ S,
      (1 / 256 : ℝ) ≤ 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
        ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by
    intro ρ hρ
    have hρ_bd := hII ρ hρ
    have hY_mono : Y ^ (1 / 2 - ρ.re) ≤ Y ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith [(hS ρ hρ).1])
    have hI_nn : 0 ≤ ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
        Real.exp (-|v|) :=
      MeasureTheory.integral_nonneg fun v ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hstep1 : (1 / 4 : ℝ) ≤ C_II * Y ^ (1 / 2 - σ) * Real.sqrt X *
        ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|) := by
      refine hρ_bd.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_mono hC_II.le)
          (Real.sqrt_nonneg X)) hI_nn
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hstep1 4
    have hcs := pow_four_integral_mul_exp_le
      (g := fun v : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖)
      (fun _ ↦ norm_nonneg _)
      (by simpa only [pow_one, neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 1 ρ.im zero_lt_one)
      (by simpa only [neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 2 ρ.im zero_lt_one)
      (by simpa only [neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 4 ρ.im zero_lt_one)
    have hshift : (∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ ^ 4 *
        Real.exp (-|v|)) = ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by
      have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun t : ℝ ↦ f t * Real.exp (-|t - ρ.im|)) ρ.im
      simpa only [f, add_sub_cancel_left] using h
    have hY4 : (Y ^ (1 / 2 - σ)) ^ (4 : ℕ) = Y ^ (2 - 4 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hX4 : (Real.sqrt X) ^ (4 : ℕ) = X ^ 2 := by
      calc (Real.sqrt X) ^ (4 : ℕ) = ((Real.sqrt X) ^ 2) ^ 2 := by ring
        _ = X ^ 2 := by rw [Real.sq_sqrt hX_nn]
    calc (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ 4 := by norm_num
      _ ≤ (C_II * Y ^ (1 / 2 - σ) * Real.sqrt X) ^ 4 *
          (∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            Real.exp (-|v|)) ^ 4 := by
          rw [← mul_pow]; exact hpow
      _ ≤ (C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2) *
          (8 * ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|)) := by
          rw [mul_pow, mul_pow, hY4, hX4, ← hshift]
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
          ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by ring
  -- Integrability of each summand `t ↦ f t * exp(-|t - ρ.im|)`.
  have hint_ρ : ∀ ρ ∈ S, Integrable fun t : ℝ ↦ f t * Real.exp (-|t - ρ.im|) := fun ρ _ ↦ by
    have h0 : Integrable fun t : ℝ ↦ f t * Real.exp (-|t|) := by
      simpa only [f, zero_add, neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 4 0 zero_lt_one
    have hcont : Continuous fun t : ℝ ↦ f t * Real.exp (-|t - ρ.im|) :=
      hf_cont.mul (by fun_prop)
    refine (h0.const_mul (Real.exp |ρ.im|)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn t) (Real.exp_pos _).le)]
    have htri : |t| - |ρ.im| ≤ |t - ρ.im| := abs_sub_abs_le_abs_sub t ρ.im
    have hexp : Real.exp (-|t - ρ.im|) ≤ Real.exp |ρ.im| * Real.exp (-|t|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc f t * Real.exp (-|t - ρ.im|)
        ≤ f t * (Real.exp |ρ.im| * Real.exp (-|t|)) := mul_le_mul_of_nonneg_left hexp (hf_nn t)
      _ = Real.exp |ρ.im| * (f t * Real.exp (-|t|)) := by ring
  -- Sum over `ρ ∈ S` and swap sum with integral.
  have hsum_int : (S.card : ℝ) / 256 ≤ 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
      ∫ t : ℝ, f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
    have h1 : (S.card : ℝ) / 256 ≤ ∑ ρ ∈ S, 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
        ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by
      have hcard_eq : (S.card : ℝ) / 256 = ∑ _ρ ∈ S, (1 / 256 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard_eq]
      exact Finset.sum_le_sum hpt_pow4
    rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum S hint_ρ] at h1
    have hfun : (fun t : ℝ ↦ ∑ ρ ∈ S, f t * Real.exp (-|t - ρ.im|)) =
        fun t ↦ f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
      ext t; rw [Finset.mul_sum]
    rwa [hfun] at h1
  -- Split `∫ ℝ` into `Ioc (-2*T) (2*T)` and its complement.
  have hF_int : Integrable fun t : ℝ ↦ f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
    have h := MeasureTheory.integrable_finsetSum S hint_ρ
    exact h.congr (Eventually.of_forall fun t ↦ (Finset.mul_sum ..).symm)
  have hmain_box : ∫ t in Set.Ioc (-2 * T) (2 * T), f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
      128 * C₄ * T * (Real.log T) ^ 4 := by
    have hsum4 : ∀ t : ℝ, ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 4 := fun t ↦ by
      have h := sum_exp_neg_abs_sub_le zero_lt_one t hsep
      have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
        linarith [Real.add_one_le_exp 1]
      have h2 : 2 / (1 - Real.exp (-1)) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      simpa only [neg_one_mul] using h.trans h2
    have hf_int_box : IntegrableOn f (Set.Ioc (-2 * T) (2 * T)) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ t in Set.Ioc (-2 * T) (2 * T), f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
        ∫ t in Set.Ioc (-2 * T) (2 * T), 4 * f t := by
      refine MeasureTheory.setIntegral_mono_on hF_int.integrableOn (hf_int_box.const_mul 4)
        measurableSet_Ioc fun t _ ↦ ?_
      calc f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ f t * 4 :=
            mul_le_mul_of_nonneg_left (hsum4 t) (hf_nn t)
        _ = 4 * f t := mul_comm _ _
    have hhalf_cast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    have h4th : ∫ t in (-(2 * T))..(2 * T), f t ≤ C₄ * (2 * T) * (Real.log (2 * T)) ^ 4 := by
      simpa only [f, hhalf_cast] using hfourth (2 * T) (by linarith)
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) hT_pos.ne']
      linarith [Real.log_le_log (by norm_num) hT_ge2]
    have hbox_eq : ∫ t in Set.Ioc (-2 * T) (2 * T), f t = ∫ t in (-(2 * T))..(2 * T), f t := by
      rw [intervalIntegral.integral_of_le (by linarith), neg_mul]
    calc ∫ t in Set.Ioc (-2 * T) (2 * T), f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
        ≤ 4 * ∫ t in Set.Ioc (-2 * T) (2 * T), f t := by
          simpa only [MeasureTheory.integral_const_mul] using hmono
      _ = 4 * ∫ t in (-(2 * T))..(2 * T), f t := by rw [hbox_eq]
      _ ≤ 4 * (C₄ * (2 * T) * (Real.log (2 * T)) ^ 4) := by gcongr
      _ ≤ 4 * (C₄ * (2 * T) * (2 * Real.log T) ^ 4) := by
          gcongr
          exact Real.log_nonneg (by linarith)
      _ = 128 * C₄ * T * (Real.log T) ^ 4 := by ring
  have hcompl_box : ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ,
      f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 6 * I_tail := by
    have hsum6 : ∀ t : ℝ, ∑ ρ ∈ S, Real.exp (-(1 / 2 : ℝ) * |t - ρ.im|) ≤ 6 := fun t ↦ by
      have h := sum_exp_neg_abs_sub_le (by norm_num : (0 : ℝ) < 1 / 2) t hsep
      have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div]
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have h2 : 2 / (1 - Real.exp (-(1 / 2 : ℝ))) ≤ 6 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      exact h.trans h2
    have hpt_c : ∀ t ∈ (Set.Ioc (-2 * T) (2 * T))ᶜ,
        f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) := by
      intro t ht
      have htabs : 2 * T ≤ |t| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc] at ht
        push Not at ht
        rcases le_or_gt t (-2 * T) with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have h2 : 2 * T < t := ht hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hsum_le : ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
          Real.exp (-(1 / 4 : ℝ) * |t|) * ∑ ρ ∈ S, Real.exp (-(1 / 2 : ℝ) * |t - ρ.im|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : |t| - |ρ.im| ≤ |t - ρ.im| := abs_sub_abs_le_abs_sub t ρ.im
        have hrim : |ρ.im| ≤ T := (hS ρ hρ).2
        linarith
      calc f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
          ≤ f t * (Real.exp (-(1 / 4 : ℝ) * |t|) *
              ∑ ρ ∈ S, Real.exp (-(1 / 2 : ℝ) * |t - ρ.im|)) :=
            mul_le_mul_of_nonneg_left hsum_le (hf_nn t)
        _ ≤ f t * (Real.exp (-(1 / 4 : ℝ) * |t|) * 6) := by
            gcongr; exact hsum6 t
        _ = 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) := by ring
    calc ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ, f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
        ≤ ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ, 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) :=
          MeasureTheory.setIntegral_mono_on hF_int.integrableOn
            (htail_int.const_mul 6).integrableOn measurableSet_Ioc.compl hpt_c
      _ ≤ ∫ t : ℝ, 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) :=
          MeasureTheory.setIntegral_le_integral (htail_int.const_mul 6)
            (Eventually.of_forall fun t ↦ mul_nonneg (by norm_num)
              (mul_nonneg (hf_nn t) (Real.exp_pos _).le))
      _ = 6 * I_tail := MeasureTheory.integral_const_mul 6 _
  have hfull_int : ∫ t : ℝ, f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
      (128 * C₄ + 6 * I_tail + 1) * T * (Real.log T) ^ 4 := by
    rw [← MeasureTheory.integral_add_compl (s := Set.Ioc (-2 * T) (2 * T)) measurableSet_Ioc hF_int]
    have h1_le : 1 ≤ T * (Real.log T) ^ 4 := by
      have hlog1 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have htail_le : 6 * I_tail ≤ (6 * I_tail + 1) * T * (Real.log T) ^ 4 := by nlinarith
    linarith
  -- Exponent algebra: `Y^(2 - 4σ) * X^2 * T = T^(23/10 - 12σ/5) ≤ T^((12/5)(1 - σ))`.
  have hexp_T : Y ^ (2 - 4 * σ) * X ^ 2 * T ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
    have hY_eq : Y ^ (2 - 4 * σ) = T ^ ((3 / 5 : ℝ) * (2 - 4 * σ)) := by
      dsimp only [Y]; rw [← Real.rpow_mul hT_pos.le]
    have hX_eq : X ^ (2 : ℕ) = T ^ (1 / 10 : ℝ) := by
      dsimp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      congr 1; norm_num
    rw [hY_eq, hX_eq, ← Real.rpow_add hT_pos, ← Real.rpow_add_one hT_pos.ne']
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc (S.card : ℝ) = 256 * ((S.card : ℝ) / 256) := by ring
    _ ≤ 256 * (8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
          ((128 * C₄ + 6 * I_tail + 1) * T * (Real.log T) ^ 4)) := by
        gcongr
        exact hsum_int.trans (mul_le_mul_of_nonneg_left hfull_int (by positivity))
    _ = C_tot * (Y ^ (2 - 4 * σ) * X ^ 2 * T) * (Real.log T) ^ 4 := by dsimp only [C_tot]; ring
    _ ≤ C_tot * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4 := by gcongr

end RiemannZeta
