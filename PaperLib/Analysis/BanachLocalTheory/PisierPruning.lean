module

public import PaperLib.Analysis.BanachLocalTheory.PisierEndpoints

import Mathlib.Data.Nat.Log

/-!
# Greedy Rademacher Pruning for Interior Cotype

Using Pisier submultiplicativity (`PisierSubmult`) and the dyadic level-set cotype criterion
(`PisierEndpoints`), this module proves `TauCeti.exists_uniform_rademacher_tuple_of_no_cotype`:
whenever `2 < q₀` and `X` has no finite cotype `r < q₀`, there exist uniform constants
`C₀, C₁ > 0` such that for arbitrarily large `N` and `L`, there is a bounded tuple
`x : Fin N → X` with `1 / 2 ≤ ‖x i‖ ≤ C₀` whose every `2^j`-subset (`j < L`) satisfies the
`ℓ_{q₀ + ε}`-type Rademacher bound `rademacherSecondMoment ≤ C₁ * (2^j)^(1 / q₀ + 2 * ε)`.
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 4: Record-high greedy Rademacher pruning for interior cotype -/

section GreedyPruning

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Elementary telescoping bound `∑ j ∈ range L, ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2`. -/
private lemma sum_inv_sq_succ_le_two (L : ℕ) :
    ∑ j ∈ range L, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hstrong : ∀ m : ℕ, 1 ≤ m →
          ∑ j ∈ range m, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 - ((m : ℝ))⁻¹ := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          rcases Nat.eq_zero_or_pos m with rfl | hm'
          · simp; norm_num
          · rw [sum_range_succ]
            have h1 := ihm hm'
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm'
            have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
              push_cast
              have hdiff : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
                field_simp [hm_pos.ne']; ring
              rw [hdiff]
              exact inv_anti₀ (by positivity) (by nlinarith)
            linarith
      have := hstrong (L + 1) (Nat.succ_pos L)
      have hpos : (0 : ℝ) ≤ (((L + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith

/-- Elementary polynomial-vs-exponential bound: for every `ε > 0`, there exists `C > 0` such that
`(j + 1)² ≤ C * (2^j)^ε` for all `j : ℕ`. -/
private lemma exists_sq_succ_le_two_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 ≤ C * ((2 ^ j : ℕ) : ℝ) ^ ε := by
  set a : ℝ := (2 : ℝ) ^ ε - 1
  have ha_pos : 0 < a := sub_pos.2 (Real.one_lt_rpow one_lt_two hε)
  refine ⟨9 / a ^ 2 + 1, by positivity, fun j ↦ ?_⟩
  have hpow : ((2 ^ j : ℕ) : ℝ) ^ ε = (1 + a) ^ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
    dsimp [a]; ring_nf
  rw [hpow]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [zero_add, Nat.cast_one, one_pow, pow_zero, mul_one, le_add_iff_nonneg_left]
    positivity
  · rcases eq_or_ne j 1 with rfl | hj1
    · have h1 : (1 + a) ^ 1 ≥ 1 := by linarith
      have h2 : (9 / a ^ 2 + 1) * (1 + a) ^ 1 ≥ 4 := by
        by_cases ha1 : a ≤ 1
        · have : 9 / a ^ 2 ≥ 9 := by rw [ge_iff_le, le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith
          nlinarith
        · push Not at ha1
          have h9 : 0 < 9 / a ^ 2 := by positivity
          have : (9 / a ^ 2 + 1) * (1 + a) = 9 / a ^ 2 + 9 / a + 1 + a := by
            field_simp [ha_pos.ne']; ring
          have : 9 / a + a ≥ 6 := by
            have := sq_nonneg (a - 3)
            rw [ge_iff_le, show 9 / a + a = (9 + a ^ 2) / a by field_simp [ha_pos.ne'],
              le_div_iff₀ ha_pos]
            nlinarith
          nlinarith
      norm_num; linarith
    · have hj2 : 2 ≤ j := by omega
      have hquad : ((j : ℝ) * ((j : ℝ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ j := by
        have hmem : 2 ∈ range (j + 1) := mem_range.2 (by omega)
        have hle2 : a ^ 2 * (j.choose 2 : ℝ) ≤ (1 + a) ^ j := by
          have hbin' := add_pow a 1 j
          rw [add_comm a 1] at hbin'
          rw [hbin']
          have := single_le_sum (f := fun k ↦ a ^ k * (1 : ℝ) ^ (j - k) * (j.choose k : ℝ))
            (fun _ _ ↦ by positivity) hmem
          simpa using this
        have hch : (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hdiv : 2 ∣ j * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
          rw [Nat.cast_div hdiv two_ne_zero, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ j)]
          simp
        rw [hch] at hle2
        linarith
      have hjj : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by
        have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        push_cast; nlinarith
      have hstep : 9 / a ^ 2 * (1 + a) ^ j ≥ 9 * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by
        have := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 9 / a ^ 2)
        have heq : 9 / a ^ 2 * ((j : ℝ) * ((j : ℝ) - 1) / 2 * a ^ 2) =
            9 * ((j : ℝ) * ((j : ℝ) - 1) / 2) := by field_simp [ha_pos.ne']
        linarith
      have hnn : 0 ≤ (1 + a) ^ j := by positivity
      linarith

/-- **Pisier record-high greedy Rademacher pruning**: if a nontrivial normed space `X` over `ℝ`
has no Rademacher cotype `r < q₀` (for `2 < q₀`), then for every `0 < ε < 1/2 - 1/q₀` there
exist constants `C₀, C₁ > 0` (independent of `N, L`) such that for every `N, L : ℕ` there exists a
tuple `x : Fin N → X` with `1/2 ≤ ‖x i‖ ≤ C₀` and `R₂(x|_S) ≤ C₁ * (2^j)^(1/q₀ + 2*ε)` for every
`j < L` and every `S ⊆ Fin N` of size `2^j`. -/
theorem exists_uniform_rademacher_tuple_of_no_cotype [Nontrivial X]
    {q₀ ε : ℝ} (hq₀ : 2 < q₀) (hε0 : 0 < ε) (hε : ε < 1 / 2 - 1 / q₀)
    (hno : ∀ r : ℝ, 2 ≤ r → r < q₀ → ¬∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ N L : ℕ, ∃ x : Fin N → X,
      (∀ i : Fin N, (1 / 2 : ℝ) ≤ ‖x i‖ ∧ ‖x i‖ ≤ C₀) ∧
      (∀ j < L, ∀ S : Finset (Fin N), S.card = 2 ^ j →
        rademacherSecondMoment (fun i : S ↦ x i.val) ≤
          C₁ * ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε)) := by
  let χ := rademacherChar ℝ
  have hχ_norm := rademacherChar_norm (𝕜 := ℝ)
  have hχ_add := rademacherChar_add (𝕜 := ℝ)
  have hχ_one := rademacherChar_one (𝕜 := ℝ)
  let b : ℕ → ℝ := steinhausCotypeConst χ X
  set β : ℝ := 1 / 2 - 1 / q₀
  have hq₀_pos : 0 < q₀ := by linarith
  have hβ_pos : 0 < β := by
    dsimp [β]; rw [sub_pos, one_div_lt_one_div hq₀_pos two_pos]; exact hq₀
  have hβ_lt : β < 1 / 2 := by dsimp [β]; linarith [one_div_pos.2 hq₀_pos]
  have hβε_pos : 0 < β - ε := sub_pos.2 hε
  set θ : ℝ := 1 - 2 * (β - ε)
  have hθ_eq : θ = 2 / q₀ + 2 * ε := by dsimp [θ, β]; ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  -- Lower bound `b n ≥ n ^ β` for every `n ≥ 2`.
  have hb_ge (n : ℕ) (hn2 : 2 ≤ n) : (n : ℝ) ^ β ≤ b n := by
    by_contra! hlt
    have hb1 : 1 ≤ b n :=
      one_le_steinhausCotypeConst χ hχ_norm hχ_add 1 hχ_one (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    set α : ℝ := Real.log (b n) / Real.log (n : ℝ)
    have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg hb1) hlogn.le
    have hα_lt : α < β := by
      rw [div_lt_iff₀ hlogn]
      have h1 : Real.log (b n) < Real.log ((n : ℝ) ^ β) := Real.log_lt_log (by linarith) hlt
      rwa [Real.log_rpow (by positivity)] at h1
    have hpow : (n : ℝ) ^ α = b n := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
        mul_div_cancel₀ _ hlogn.ne', Real.exp_log (by linarith)]
    have hlt_q₀ : 1 / (1 / 2 - α) < q₀ := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 1 / q₀ < 1 / 2 - α := by dsimp [β] at hα_lt; linarith
      have h2 := mul_lt_mul_of_pos_right h1 hq₀_pos
      rw [one_div_mul_cancel hq₀_pos.ne', mul_comm] at h2
      exact h2
    set r : ℝ := (1 / (1 / 2 - α) + q₀) / 2
    have hr2 : 2 ≤ r := by
      have h1 : (2 : ℝ) ≤ 1 / (1 / 2 - α) := by rw [le_div_iff₀ (by linarith)]; linarith
      dsimp [r]; linarith
    exact hno r hr2 (by dsimp [r]; linarith)
      (hasCotype_of_steinhausCotypeConst_le χ hχ_norm hχ_add 1 hχ_one
        (fun y ↦ by
          rw [steinhausSecondMoment_rademacherChar]
          linarith [rademacherSecondMoment_nonneg y])
        hn2 hα0 (by linarith) hpow.ge (by dsimp [r]; linarith))
  -- Choose constants `K` (upper norm bound `C₀`) and `C₁` independent of `N, L`.
  set α_exp : ℝ := 2 * (β - ε) / θ
  have hα_exp_pos : 0 < α_exp := by positivity
  set K : ℝ := max 2 (√(2 * (8 : ℝ) ^ (1 / α_exp)))
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hK_tail : 2 * (2 / K ^ 2) ^ α_exp ≤ 1 / 4 := by
    have hK2 : 2 * (8 : ℝ) ^ (1 / α_exp) ≤ K ^ 2 := by
      have h1 := le_max_right 2 (√(2 * (8 : ℝ) ^ (1 / α_exp)))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hdiv : 2 / K ^ 2 ≤ ((8 : ℝ) ^ (1 / α_exp))⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
      have h8pos : 0 < (8 : ℝ) ^ (1 / α_exp) := by positivity
      calc (2 : ℝ) = ((8 : ℝ) ^ (1 / α_exp))⁻¹ * (2 * (8 : ℝ) ^ (1 / α_exp)) := by
            field_simp [h8pos.ne']
        _ ≤ ((8 : ℝ) ^ (1 / α_exp))⁻¹ * K ^ 2 :=
            mul_le_mul_of_nonneg_left hK2 (inv_nonneg.2 h8pos.le)
    have hrpow : (2 / K ^ 2) ^ α_exp ≤ (1 / 8 : ℝ) := by
      calc (2 / K ^ 2) ^ α_exp
          ≤ (((8 : ℝ) ^ (1 / α_exp))⁻¹) ^ α_exp :=
            Real.rpow_le_rpow (by positivity) hdiv hα_exp_pos.le
        _ = (8 : ℝ)⁻¹ := by
            rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num),
              one_div_mul_cancel hα_exp_pos.ne', Real.rpow_one]
        _ = 1 / 8 := (one_div (8 : ℝ)).symm
    linarith
  obtain ⟨C_poly, hC_poly_pos, hC_poly⟩ := exists_sq_succ_le_two_rpow (ε := ε / (1 / q₀ + ε))
    (by positivity)
  set C₁ : ℝ := 2 * (16 * K ^ 2 * C_poly) ^ (1 / q₀ + ε)
  refine ⟨K, C₁, hK_pos, by positivity, fun N L ↦ ?_⟩
  -- Pick a record high `T` of `u s = b (2^s) / (2^s)^(β - ε)` with `2^T ≥ 8 * K^2 * N` and `T ≥ 1`.
  let u : ℕ → ℝ := fun s ↦ b (2 ^ s) / ((2 ^ s : ℕ) : ℝ) ^ (β - ε)
  obtain ⟨S₀, hS₀⟩ := exists_nat_gt (8 * K ^ 2 * (N : ℝ))
  have h2S₀ : 8 * K ^ 2 * (N : ℝ) < (2 : ℝ) ^ (S₀ + 1) := by
    have h1 : (S₀ : ℝ) < (2 : ℝ) ^ S₀ := by exact_mod_cast Nat.lt_two_pow_self (n := S₀)
    have h2 : (2 : ℝ) ^ S₀ ≤ (2 : ℝ) ^ (S₀ + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ _)
    linarith
  have hex_T : ∃ T : ℕ, S₀ + 1 ≤ T ∧ ∀ s ≤ T, u s ≤ u T := by
    have hne : (range (S₀ + 1)).Nonempty := ⟨0, mem_range.2 (Nat.succ_pos _)⟩
    set U : ℝ := (range (S₀ + 1)).sup' hne u
    have hex_s1 : ∃ s₁ : ℕ, 1 ≤ s₁ ∧ U < ((2 ^ s₁ : ℕ) : ℝ) ^ ε := by
      obtain ⟨s₁, hs₁⟩ := exists_nat_gt (max 1 (U / ((2 : ℝ) ^ ε - 1) + 1))
      have hs₁_ge1 : 1 ≤ s₁ := by
        have : (1 : ℝ) < (s₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs₁
        exact_mod_cast this.le
      refine ⟨s₁, hs₁_ge1, ?_⟩
      have hbase : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hε0)
      have hbern : 1 + (s₁ : ℝ) * ((2 : ℝ) ^ ε - 1) ≤ ((2 : ℝ) ^ ε) ^ s₁ := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ (2 : ℝ) ^ ε - 1 by linarith) s₁
        simpa [add_sub_cancel] using this
      have hpow_eq : ((2 ^ s₁ : ℕ) : ℝ) ^ ε = ((2 : ℝ) ^ ε) ^ s₁ := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [hpow_eq]
      have hlt : U / ((2 : ℝ) ^ ε - 1) < (s₁ : ℝ) := by
        have := lt_of_le_of_lt (le_max_right _ _) hs₁; linarith
      have := (div_lt_iff₀ hbase).1 hlt
      linarith
    obtain ⟨s₁, hs₁_ge1, hs₁_gt⟩ := hex_s1
    have hs₁_u : U < u s₁ := by
      have h2_ge2 : 2 ≤ 2 ^ s₁ := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ s₁ := Nat.pow_le_pow_right two_pos hs₁_ge1
      have hge := hb_ge (2 ^ s₁) h2_ge2
      have hdiv : ((2 ^ s₁ : ℕ) : ℝ) ^ ε ≤ u s₁ := by
        dsimp [u]
        rw [le_div_iff₀ (by positivity)]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 ^ s₁ : ℕ) : ℝ)),
          show ε + (β - ε) = β by ring]
        exact hge
      linarith
    have hne1 : (range (s₁ + 1)).Nonempty := ⟨s₁, mem_range.2 (Nat.lt_succ_self _)⟩
    obtain ⟨T, hT_mem, hT_max⟩ := exists_mem_eq_sup' hne1 u
    have hT_ge : ∀ s ≤ s₁, u s ≤ u T := fun s hs ↦ by
      rw [← hT_max]; exact le_sup' u (mem_range.2 (Nat.lt_succ_of_le hs))
    have hT_gt : S₀ + 1 ≤ T := by
      by_contra! hlt
      have hleU : u T ≤ U := le_sup' u (mem_range.2 hlt)
      have hge_s1 : u s₁ ≤ u T := hT_ge s₁ le_rfl
      linarith
    exact ⟨T, hT_gt, fun s hs ↦ hT_ge s (hs.trans (Nat.lt_succ_iff.1 (mem_range.1 hT_mem)))⟩
  obtain ⟨T, hT_ge, hT_rec⟩ := hex_T
  set M_N : ℕ := 2 ^ T
  have hMN_pos : 0 < M_N := Nat.pow_pos two_pos
  have hMN_real : (M_N : ℝ) = (2 : ℝ) ^ T := by simp [M_N]
  have hMN_large : 8 * K ^ 2 * (N : ℝ) < (M_N : ℝ) := by
    rw [hMN_real]
    exact h2S₀.trans_le (pow_le_pow_right₀ one_le_two hT_ge)
  -- Helper: from `1 ≤ m ≤ 2^T`, record-high gives `b m ≤ b (2^T) * (2 * m / 2^T)^(β - ε)`.
  have hb_ratio {m : ℕ} (hm1 : 1 ≤ m) (hmT : m ≤ M_N) :
      b m ≤ b M_N * (2 * (m : ℝ) / (M_N : ℝ)) ^ (β - ε) := by
    let s := Nat.clog 2 m
    have hs_le_T : s ≤ T := (Nat.clog_le_iff_le_pow one_lt_two).2 hmT
    have hm_le_2s : m ≤ 2 ^ s := Nat.le_pow_clog one_lt_two m
    have h2s_le_2m : 2 ^ s ≤ 2 * m := by
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp [s]
      · have hs1 : 1 ≤ s := by
          have : 0 < s := by
            by_contra! h0
            have h0' : s = 0 := Nat.eq_zero_of_le_zero h0
            rw [h0'] at hm_le_2s; omega
          exact this
        have hlt : 2 ^ (s - 1) < m := Nat.pow_pred_clog_lt_self 2 hm2
        have : 2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ, mul_comm]
        omega
    have hrec := hT_rec s hs_le_T
    dsimp [u] at hrec
    have hbm_le : b m ≤ b (2 ^ s) :=
      steinhausCotypeConst_mono χ hχ_norm hχ_add 1 hχ_one hm_le_2s
    have h2s_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    have hMT_pos : (0 : ℝ) < (M_N : ℝ) := by positivity
    have hrec' : b (2 ^ s) ≤ b M_N * (((2 ^ s : ℕ) : ℝ) / (M_N : ℝ)) ^ (β - ε) := by
      rw [Real.div_rpow h2s_pos.le hMT_pos.le, mul_div_assoc', ← div_mul_eq_mul_div]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos h2s_pos _)).1 hrec
    have hmono : (((2 ^ s : ℕ) : ℝ) / (M_N : ℝ)) ^ (β - ε) ≤
        (2 * (m : ℝ) / (M_N : ℝ)) ^ (β - ε) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast h2s_le_2m) hMT_pos.le) hβε_pos.le
    exact hbm_le.trans (hrec'.trans (mul_le_mul_of_nonneg_left hmono
      (steinhausCotypeConst_nonneg χ M_N)))
  -- Pick near-extremal `y : Fin M_N → X` for `b M_N`.
  have hbT_ge1 : 1 ≤ b M_N := one_le_steinhausCotypeConst χ hχ_norm hχ_add 1 hχ_one hMN_pos
  have hbT_pos : 0 < b M_N := by linarith
  have ht_lt : √(3 / 4 : ℝ) * b M_N < b M_N := by
    have hlt : √(3 / 4 : ℝ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; norm_num
    nlinarith
  obtain ⟨y, hyS, hyL⟩ := exists_steinhausCotypeConst_gt χ hχ_norm hχ_add 1 hχ_one
    (by positivity) ht_lt
  have hsum_y_gt : (3 / 4 : ℝ) * b M_N ^ 2 < ∑ i : Fin M_N, ‖y i‖ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hyL (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  set a : ℝ := b M_N / √(M_N : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = b M_N ^ 2 / (M_N : ℝ) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M_N)]
  -- Step 1: Remove too-small (`< a / 2`) and too-large (`> K * a`) coordinates.
  let S_small : Finset (Fin M_N) := univ.filter (fun i ↦ ‖y i‖ < (1 / 2) * a)
  let S_big : Finset (Fin M_N) := univ.filter (fun i ↦ K * a < ‖y i‖)
  let G₀ : Finset (Fin M_N) := univ.filter (fun i ↦ (1 / 2) * a ≤ ‖y i‖ ∧ ‖y i‖ ≤ K * a)
  have hsmall_sum : ∑ i ∈ S_small, ‖y i‖ ^ 2 ≤ (1 / 4 : ℝ) * b M_N ^ 2 := by
    calc ∑ i ∈ S_small, ‖y i‖ ^ 2
        ≤ ∑ _i ∈ S_small, ((1 / 2) * a) ^ 2 :=
          sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (mem_filter.1 hi).2.le 2
      _ = (S_small.card : ℝ) * ((1 / 4) * a ^ 2) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (M_N : ℝ) * ((1 / 4) * a ^ 2) := by
          have hcard : S_small.card ≤ M_N := (card_le_univ _).trans_eq (Fintype.card_fin M_N)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (1 / 4 : ℝ) * b M_N ^ 2 := by
          rw [ha_sq]; field_simp [(Nat.cast_pos.2 hMN_pos).ne']
  have hbig_sum : ∑ i ∈ S_big, ‖y i‖ ^ 2 ≤ (1 / 4 : ℝ) * b M_N ^ 2 := by
    rcases Nat.eq_zero_or_pos S_big.card with h0 | hk_pos
    · rw [card_eq_zero.1 h0, sum_empty]; positivity
    · set k := S_big.card
      have hk_le_MN : k ≤ M_N := (card_le_univ _).trans_eq (Fintype.card_fin M_N)
      let e : Fin k ≃ S_big :=
        (finCongr (Fintype.card_coe S_big).symm).trans (Fintype.equivFin S_big).symm
      have hS_sub : steinhausSecondMoment χ (fun j : Fin k ↦ y (e j).val) ≤ 1 := by
        rw [← hyS]
        have h1 : steinhausSecondMoment χ (fun j : Fin k ↦ y (e j).val) =
            steinhausSecondMoment χ (fun i : S_big ↦ y i.val) :=
          steinhausSecondMoment_comp_equiv χ e (fun i : S_big ↦ y i.val)
        rw [h1]
        exact steinhausSecondMoment_subset_le χ hχ_add 1 hχ_one y S_big
      have hsum_le_bk : ∑ i ∈ S_big, ‖y i‖ ^ 2 ≤ b k ^ 2 := by
        have heq : ∑ i ∈ S_big, ‖y i‖ ^ 2 = ∑ j : Fin k, ‖y (e j).val‖ ^ 2 := by
          rw [← sum_coe_sort S_big (fun i ↦ ‖y i‖ ^ 2)]
          exact (Fintype.sum_equiv e (fun j ↦ ‖y (e j).val‖ ^ 2)
            (fun i : S_big ↦ ‖y i.val‖ ^ 2) fun _ ↦ rfl).symm
        rw [heq]
        have hs := steinhausCotypeConst_spec χ hχ_norm hχ_add 1 hχ_one (fun j : Fin k ↦ y (e j).val)
        have hle := hs.trans (mul_le_mul_of_nonneg_left hS_sub (steinhausCotypeConst_nonneg χ k))
        rw [mul_one] at hle
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        rwa [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      have hsum_ge_lo : (k : ℝ) * (K * a) ^ 2 ≤ ∑ i ∈ S_big, ‖y i‖ ^ 2 := by
        calc (k : ℝ) * (K * a) ^ 2
            = ∑ _i ∈ S_big, (K * a) ^ 2 := by simp [sum_const, nsmul_eq_mul, k]
          _ ≤ ∑ i ∈ S_big, ‖y i‖ ^ 2 :=
              sum_le_sum fun i hi ↦ pow_le_pow_left₀ (by positivity) (mem_filter.1 hi).2.le 2
      have hbk_le := hb_ratio hk_pos hk_le_MN
      have h2_rpow_le : (2 : ℝ) ^ (2 * (β - ε)) ≤ 2 := by
        calc (2 : ℝ) ^ (2 * (β - ε)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      set p_frac : ℝ := (k : ℝ) / (M_N : ℝ)
      have hp_pos : 0 < p_frac := by positivity
      have hbk_sq : b k ^ 2 ≤ b M_N ^ 2 * (2 * p_frac ^ (2 * (β - ε))) := by
        have hsq := pow_le_pow_left₀ (steinhausCotypeConst_nonneg χ k) hbk_le 2
        rw [mul_pow, ← Real.rpow_natCast ((2 * (k : ℝ) / (M_N : ℝ)) ^ (β - ε)) 2,
          ← Real.rpow_mul (by positivity),
          show (β - ε) * (2 : ℕ) = 2 * (β - ε) by push_cast; ring,
          show 2 * (k : ℝ) / (M_N : ℝ) = 2 * p_frac by dsimp [p_frac]; ring,
          Real.mul_rpow zero_le_two hp_pos.le] at hsq
        exact hsq.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2_rpow_le (by positivity)) (sq_nonneg _))
      have hp_theta : p_frac ^ θ ≤ 2 / K ^ 2 := by
        have h1 : K ^ 2 * p_frac * b M_N ^ 2 ≤ 2 * p_frac ^ (2 * (β - ε)) * b M_N ^ 2 := by
          have hlo : K ^ 2 * p_frac * b M_N ^ 2 = (k : ℝ) * (K * a) ^ 2 := by
            dsimp [p_frac]; rw [mul_pow K a, ha_sq]
            field_simp [(Nat.cast_pos.2 hMN_pos).ne']
          have hle := hsum_ge_lo.trans (hsum_le_bk.trans hbk_sq)
          calc K ^ 2 * p_frac * b M_N ^ 2 = (k : ℝ) * (K * a) ^ 2 := hlo
            _ ≤ b M_N ^ 2 * (2 * p_frac ^ (2 * (β - ε))) := hle
            _ = 2 * p_frac ^ (2 * (β - ε)) * b M_N ^ 2 := by ring
        have h2 : K ^ 2 * p_frac ≤ 2 * p_frac ^ (2 * (β - ε)) :=
          le_of_mul_le_mul_right h1 (sq_pos_of_pos hbT_pos)
        have h3 : p_frac ^ θ * p_frac ^ (2 * (β - ε)) = p_frac := by
          rw [← Real.rpow_add hp_pos, show θ + 2 * (β - ε) = 1 by dsimp [θ]; ring, Real.rpow_one]
        have h4 : K ^ 2 * p_frac ^ θ ≤ 2 := by
          refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hp_pos (2 * (β - ε)))
          rw [mul_assoc, h3]; exact h2
        exact (le_div_iff₀ (sq_pos_of_pos hK_pos)).2 (by linarith)
      have hp_2be : p_frac ^ (2 * (β - ε)) ≤ (2 / K ^ 2) ^ α_exp := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hp_theta hα_exp_pos.le
        rwa [← Real.rpow_mul hp_pos.le,
          show θ * α_exp = 2 * (β - ε) by dsimp [α_exp]; field_simp [hθ_pos.ne']] at hpow
      calc ∑ i ∈ S_big, ‖y i‖ ^ 2
          ≤ b M_N ^ 2 * (2 * p_frac ^ (2 * (β - ε))) := hsum_le_bk.trans hbk_sq
        _ ≤ b M_N ^ 2 * (2 * (2 / K ^ 2) ^ α_exp) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_2be zero_le_two) (sq_nonneg _)
        _ ≤ b M_N ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hK_tail (sq_nonneg _)
        _ = (1 / 4 : ℝ) * b M_N ^ 2 := mul_comm _ _
  have hG₀_card : (M_N : ℝ) / (4 * K ^ 2) ≤ (G₀.card : ℝ) := by
    have hcov : ∑ i : Fin M_N, ‖y i‖ ^ 2 ≤
        ∑ i ∈ G₀, ‖y i‖ ^ 2 + ∑ i ∈ S_small, ‖y i‖ ^ 2 + ∑ i ∈ S_big, ‖y i‖ ^ 2 := by
      have hsub : (univ : Finset (Fin M_N)) ⊆ G₀ ∪ S_small ∪ S_big := fun i _ ↦ by
        simp only [mem_union, G₀, S_small, S_big, mem_filter, mem_univ, true_and]
        by_cases h1 : ‖y i‖ < (1 / 2) * a
        · left; right; exact h1
        · by_cases h2 : K * a < ‖y i‖
          · right; exact h2
          · push Not at h1 h2; left; left; exact ⟨h1, h2⟩
      have hunion (A B : Finset (Fin M_N)) :
          ∑ i ∈ A ∪ B, ‖y i‖ ^ 2 ≤ ∑ i ∈ A, ‖y i‖ ^ 2 + ∑ i ∈ B, ‖y i‖ ^ 2 := by
        have h1 := sum_union_inter (s₁ := A) (s₂ := B) (f := fun i ↦ ‖y i‖ ^ 2)
        have h2 : 0 ≤ ∑ i ∈ A ∩ B, ‖y i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      calc ∑ i : Fin M_N, ‖y i‖ ^ 2
          ≤ ∑ i ∈ G₀ ∪ S_small ∪ S_big, ‖y i‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ ≤ ∑ i ∈ G₀ ∪ S_small, ‖y i‖ ^ 2 + ∑ i ∈ S_big, ‖y i‖ ^ 2 := hunion _ _
        _ ≤ ∑ i ∈ G₀, ‖y i‖ ^ 2 + ∑ i ∈ S_small, ‖y i‖ ^ 2 + ∑ i ∈ S_big, ‖y i‖ ^ 2 :=
            add_le_add (hunion _ _) le_rfl
    have hG₀_sum_ge : (1 / 4 : ℝ) * b M_N ^ 2 ≤ ∑ i ∈ G₀, ‖y i‖ ^ 2 := by linarith
    have hG₀_sum_le : ∑ i ∈ G₀, ‖y i‖ ^ 2 ≤ (G₀.card : ℝ) * (K * a) ^ 2 := by
      calc ∑ i ∈ G₀, ‖y i‖ ^ 2
          ≤ ∑ _i ∈ G₀, (K * a) ^ 2 :=
            sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (mem_filter.1 hi).2.2 2
        _ = (G₀.card : ℝ) * (K * a) ^ 2 := by simp [sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    have hmul : (1 / 4 : ℝ) * b M_N ^ 2 ≤ (G₀.card : ℝ) * (K ^ 2 * (b M_N ^ 2 / (M_N : ℝ))) := by
      have hKa : (K * a) ^ 2 = K ^ 2 * (b M_N ^ 2 / (M_N : ℝ)) := by rw [mul_pow, ha_sq]
      rw [hKa] at hG₀_sum_le
      linarith
    have hcancel : (1 / 4 : ℝ) ≤ (G₀.card : ℝ) * K ^ 2 / (M_N : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hbT_pos)
      calc (1 / 4 : ℝ) * b M_N ^ 2 ≤ (G₀.card : ℝ) * (K ^ 2 * (b M_N ^ 2 / (M_N : ℝ))) := hmul
        _ = (G₀.card : ℝ) * K ^ 2 / (M_N : ℝ) * b M_N ^ 2 := by ring
    have := (le_div_iff₀ (Nat.cast_pos.2 hMN_pos)).1 hcancel
    linarith
  -- Step 2: Rescale `z i := a⁻¹ • y i` and prune maximal disjoint bad `2^j`-blocks for `j < L`.
  let z : Fin M_N → X := fun i ↦ a⁻¹ • y i
  let M_thresh : ℕ → ℝ := fun j ↦
    2 * (16 * K ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2) * ((2 ^ j : ℕ) : ℝ)) ^ (1 / q₀ + ε)
  -- For each `j`, any pairwise-disjoint family `F` of bad `2^j`-subsets of `G₀` has small union.
  have hbad_family_bound (j : ℕ) (F : Finset (Finset (Fin M_N)))
      (hF_sub : ∀ B ∈ F, B ⊆ G₀ ∧ B.card = 2 ^ j ∧
        M_thresh j < rademacherSecondMoment (fun i : B ↦ z i.val))
      (hF_disj : (F : Set (Finset (Fin M_N))).PairwiseDisjoint id) :
      ((F.biUnion id).card : ℝ) ≤ (M_N : ℝ) / (16 * K ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have hcard_bi : (F.biUnion id).card = F.card * 2 ^ j := by
      rw [card_biUnion fun A hA B hB hne ↦ hF_disj hA hB hne]
      calc ∑ B ∈ F, B.card = ∑ _B ∈ F, 2 ^ j := sum_congr rfl fun B hB ↦ (hF_sub B hB).2.1
        _ = F.card * 2 ^ j := by simp [sum_const]
    rw [hcard_bi, Nat.cast_mul]
    rcases Nat.eq_zero_or_pos F.card with hm0 | hm_pos
    · rw [hm0, Nat.cast_zero, zero_mul]; positivity
    · set m := F.card
      have hm_le_MN : m ≤ M_N := by
        have h1 : m * 2 ^ j ≤ M_N := by
          rw [← hcard_bi]; exact (card_le_univ _).trans_eq (Fintype.card_fin M_N)
        exact le_trans (Nat.le_mul_of_pos_right m (Nat.pow_pos two_pos)) h1
      -- Build an explicit equivalence `Fin m × Fin (2^j) ≃ F.biUnion id`.
      let eF : Fin m ≃ F := (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin F).symm
      let eB (t : Fin m) : Fin (2 ^ j) ≃ (eF t).val :=
        (finCongr ((Fintype.card_coe (eF t).val).trans (hF_sub _ (eF t).property).2.1).symm).trans
          (Fintype.equivFin (eF t).val).symm
      let φ : Fin m × Fin (2 ^ j) → Fin M_N := fun p ↦ (eB p.1 p.2).val
      have hφ_inj : Function.Injective φ := fun ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq ↦ by
        by_cases ht : t₁ = t₂
        · subst ht
          exact Prod.ext rfl ((eB t₁).injective (Subtype.ext heq))
        · have hdis := hF_disj (eF t₁).property (eF t₂).property (fun h ↦ ht (eF.injective
            (Subtype.ext h)))
          have hmem1 : φ (t₁, k₁) ∈ (eF t₁).val := (eB t₁ k₁).property
          have hmem2 : φ (t₁, k₁) ∈ (eF t₂).val := by rw [heq]; exact (eB t₂ k₂).property
          exact absurd hmem2 (Finset.disjoint_left.1 hdis hmem1)
      let U : Finset (Fin M_N) := F.biUnion id
      have hφ_mem (p : Fin m × Fin (2 ^ j)) : φ p ∈ U :=
        mem_biUnion.2 ⟨(eF p.1).val, (eF p.1).property, (eB p.1 p.2).property⟩
      let eU : Fin m × Fin (2 ^ j) ≃ U :=
        Equiv.ofBijective (fun p ↦ ⟨φ p, hφ_mem p⟩)
          ((Fintype.bijective_iff_injective_and_card _).2
            ⟨fun p₁ p₂ h ↦ hφ_inj (congrArg Subtype.val h), by
              rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
                hcard_bi]⟩)
      have hS_prod_le : steinhausSecondMoment χ (y ∘ φ) ≤ 1 := by
        rw [← hyS]
        have h1 : steinhausSecondMoment χ (y ∘ φ) =
            steinhausSecondMoment χ (fun i : U ↦ y i.val) :=
          steinhausSecondMoment_comp_equiv χ eU (fun i : U ↦ y i.val)
        rw [h1]
        exact steinhausSecondMoment_subset_le χ hχ_add 1 hχ_one y U
      -- Block-averaging bound: `∑ t, R₂(y|_{B_t})² ≤ b m ^ 2`.
      have hblock_sum_le : ∑ t : Fin m,
          steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ y (φ (t, k))) ^ 2 ≤ b m ^ 2 := by
        have h1 (η : Fin m × Fin (2 ^ j) → ZMod 2) :
            ∑ t : Fin m, ‖∑ k : Fin (2 ^ j), χ (η (t, k)) • y (φ (t, k))‖ ^ 2 ≤
              b m ^ 2 * steinhausSecondMoment χ
                (fun t : Fin m ↦ ∑ k : Fin (2 ^ j), χ (η (t, k)) • y (φ (t, k))) ^ 2 := by
          have hs := steinhausCotypeConst_spec χ hχ_norm hχ_add 1 hχ_one
            (fun t : Fin m ↦ ∑ k : Fin (2 ^ j), χ (η (t, k)) • y (φ (t, k)))
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
          rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
        calc ∑ t : Fin m, steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ y (φ (t, k))) ^ 2
            = 𝔼 η : Fin m × Fin (2 ^ j) → ZMod 2,
                ∑ t : Fin m, ‖∑ k : Fin (2 ^ j), χ (η (t, k)) • y (φ (t, k))‖ ^ 2 := by
              rw [expect_sum_comm]
              exact sum_congr rfl fun t _ ↦ (expect_prod_block_sq χ (y ∘ φ) t).symm
          _ ≤ 𝔼 η : Fin m × Fin (2 ^ j) → ZMod 2,
                b m ^ 2 * steinhausSecondMoment χ
                  (fun t : Fin m ↦ ∑ k : Fin (2 ^ j), χ (η (t, k)) • y (φ (t, k))) ^ 2 :=
              expect_le_expect fun η _ ↦ h1 η
          _ = b m ^ 2 * steinhausSecondMoment χ (y ∘ φ) ^ 2 := by
              rw [← mul_expect]
              congr 1
              exact (steinhausSecondMoment_prod_sq χ hχ_add (y ∘ φ)).symm
          _ ≤ b m ^ 2 * 1 ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (steinhausSecondMoment_nonneg _ _) hS_prod_le 2) (sq_nonneg _)
          _ = b m ^ 2 := by ring
      -- Lower bound each block by `a * M_thresh j`.
      have hblock_lo (t : Fin m) :
          a * M_thresh j < steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ y (φ (t, k))) := by
        have hz_t := (hF_sub (eF t).val (eF t).property).2.2
        have heq1 : steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ z (φ (t, k))) =
            rademacherSecondMoment (fun i : (eF t).val ↦ z i.val) := by
          have hcomp : (fun k : Fin (2 ^ j) ↦ z (φ (t, k))) =
              (fun i : (eF t).val ↦ z i.val) ∘ eB t := rfl
          rw [hcomp, steinhausSecondMoment_comp_equiv χ (eB t) (fun i : (eF t).val ↦ z i.val),
            steinhausSecondMoment_rademacherChar]
        have heq2 : steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ z (φ (t, k))) =
            a⁻¹ * steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ y (φ (t, k))) := by
          have := steinhausSecondMoment_smul χ a⁻¹ (fun k : Fin (2 ^ j) ↦ y (φ (t, k)))
          simpa [z, Real.norm_eq_abs, abs_of_pos ha_pos] using this
        rw [← heq1, heq2] at hz_t
        have hmul := mul_lt_mul_of_pos_left hz_t ha_pos
        rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha_pos.ne', one_mul] at hmul
        exact hmul
      have hsum_lo : (m : ℝ) * (a * M_thresh j) ^ 2 < b m ^ 2 := by
        calc (m : ℝ) * (a * M_thresh j) ^ 2
            = ∑ _t : Fin m, (a * M_thresh j) ^ 2 := by simp [sum_const, nsmul_eq_mul]
          _ < ∑ t : Fin m,
                steinhausSecondMoment χ (fun k : Fin (2 ^ j) ↦ y (φ (t, k))) ^ 2 :=
              sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, mem_univ _⟩ fun t _ ↦
                pow_lt_pow_left₀ (hblock_lo t) (by positivity) two_ne_zero
          _ ≤ b m ^ 2 := hblock_sum_le
      -- Combine with record-high bound `b m ≤ b M_N * (2 m / M_N)^(β - ε)`.
      set q_frac : ℝ := (m : ℝ) / (M_N : ℝ)
      have hq_pos : 0 < q_frac := by positivity
      have h2_rpow_le : (2 : ℝ) ^ (2 * (β - ε)) ≤ 2 := by
        calc (2 : ℝ) ^ (2 * (β - ε)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      have hbm_sq : b m ^ 2 ≤ b M_N ^ 2 * (2 * q_frac ^ (2 * (β - ε))) := by
        have hsq := pow_le_pow_left₀ (steinhausCotypeConst_nonneg χ m) (hb_ratio hm_pos hm_le_MN) 2
        rw [mul_pow, ← Real.rpow_natCast ((2 * (m : ℝ) / (M_N : ℝ)) ^ (β - ε)) 2,
          ← Real.rpow_mul (by positivity),
          show (β - ε) * (2 : ℕ) = 2 * (β - ε) by push_cast; ring,
          show 2 * (m : ℝ) / (M_N : ℝ) = 2 * q_frac by dsimp [q_frac]; ring,
          Real.mul_rpow zero_le_two hq_pos.le] at hsq
        exact hsq.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2_rpow_le (by positivity)) (sq_nonneg _))
      have hM_sq : M_thresh j ^ 2 * q_frac ^ θ < 2 := by
        have h1 : M_thresh j ^ 2 * q_frac * b M_N ^ 2 < 2 * q_frac ^ (2 * (β - ε)) * b M_N ^ 2 := by
          have hlo : M_thresh j ^ 2 * q_frac * b M_N ^ 2 = (m : ℝ) * (a * M_thresh j) ^ 2 := by
            dsimp [q_frac]; rw [mul_pow a (M_thresh j), ha_sq]
            field_simp [(Nat.cast_pos.2 hMN_pos).ne']
          calc M_thresh j ^ 2 * q_frac * b M_N ^ 2 = (m : ℝ) * (a * M_thresh j) ^ 2 := hlo
            _ < b m ^ 2 := hsum_lo
            _ ≤ b M_N ^ 2 * (2 * q_frac ^ (2 * (β - ε))) := hbm_sq
            _ = 2 * q_frac ^ (2 * (β - ε)) * b M_N ^ 2 := by ring
        have h2 : M_thresh j ^ 2 * q_frac < 2 * q_frac ^ (2 * (β - ε)) :=
          lt_of_mul_lt_mul_right h1 (sq_nonneg _)
        have h3 : q_frac ^ θ * q_frac ^ (2 * (β - ε)) = q_frac := by
          rw [← Real.rpow_add hq_pos, show θ + 2 * (β - ε) = 1 by dsimp [θ]; ring, Real.rpow_one]
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (2 * (β - ε))).le
        rw [mul_assoc, h3]; exact h2
      set D : ℝ := 16 * K ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2) * ((2 ^ j : ℕ) : ℝ)
      have hD_pos : 0 < D := by positivity
      have hM_sq_eq : M_thresh j ^ 2 = 4 * D ^ θ := by
        have hMt : M_thresh j = 2 * D ^ (1 / q₀ + ε) := rfl
        rw [hMt, mul_pow, ← Real.rpow_natCast (D ^ (1 / q₀ + ε)) 2, ← Real.rpow_mul hD_pos.le,
          show (1 / q₀ + ε) * (2 : ℕ) = θ by rw [hθ_eq]; push_cast; ring,
          show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hqD_lt : (q_frac * D) ^ θ < 1 := by
        rw [Real.mul_rpow hq_pos.le hD_pos.le]
        rw [hM_sq_eq] at hM_sq
        have h4 : 4 * (q_frac ^ θ * D ^ θ) < 2 := by
          calc 4 * (q_frac ^ θ * D ^ θ) = 4 * D ^ θ * q_frac ^ θ := by ring
            _ < 2 := hM_sq
        have hnn : 0 ≤ q_frac ^ θ * D ^ θ := by positivity
        linarith
      have hqD_le : q_frac * D ≤ 1 := by
        by_contra! hgt
        have h1 : (1 : ℝ) ≤ (q_frac * D) ^ θ := Real.one_le_rpow hgt.le hθ_pos.le
        linarith
      have hmul : (m : ℝ) * D ≤ (M_N : ℝ) := by
        have h1 : (m : ℝ) * D / (M_N : ℝ) ≤ 1 := by
          simpa [q_frac, div_mul_eq_mul_div] using hqD_le
        have h2 := (div_le_iff₀ (Nat.cast_pos.2 hMN_pos)).1 h1
        linarith
      rw [le_div_iff₀ (by positivity)]
      calc (m : ℝ) * ((2 ^ j : ℕ) : ℝ) * (16 * K ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2)
          = (m : ℝ) * D := by dsimp [D]; ring
        _ ≤ (M_N : ℝ) := hmul
  -- For each `j < L`, pick a maximal pairwise-disjoint bad family `F_j` and delete its union.
  have hex_bad (j : ℕ) : ∃ Bad : Finset (Fin M_N),
      (Bad.card : ℝ) ≤ (M_N : ℝ) / (16 * K ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2)) ∧
      ∀ B ⊆ G₀ \ Bad, B.card = 2 ^ j →
        rademacherSecondMoment (fun i : B ↦ z i.val) ≤ M_thresh j := by
    classical
    let GoodF : Finset (Finset (Finset (Fin M_N))) := univ.filter fun F ↦
      (∀ B ∈ F, B ⊆ G₀ ∧ B.card = 2 ^ j ∧
        M_thresh j < rademacherSecondMoment (fun i : B ↦ z i.val)) ∧
      (F : Set (Finset (Fin M_N))).PairwiseDisjoint id
    have hne : GoodF.Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩
    obtain ⟨F, hF_mem, hF_max⟩ := exists_mem_eq_sup' hne (fun F ↦ F.card)
    have hF_prop := (mem_filter.1 hF_mem).2
    refine ⟨F.biUnion id, hbad_family_bound j F hF_prop.1 hF_prop.2, fun B hB_sub hB_card ↦ ?_⟩
    by_contra! hgt
    have hB_G₀ : B ⊆ G₀ := hB_sub.trans sdiff_subset
    have hB_disj (A : Finset (Fin M_N)) (hA : A ∈ F) : Disjoint B A := by
      rw [Finset.disjoint_left]
      intro i hiB hiA
      have hnot := (mem_sdiff.1 (hB_sub hiB)).2
      exact hnot (mem_biUnion.2 ⟨A, hA, hiA⟩)
    have hB_not_mem : B ∉ F := fun hBF ↦ by
      have hdis := hB_disj B hBF
      have hB_ne : B.Nonempty := card_pos.1 (by rw [hB_card]; exact Nat.pow_pos two_pos)
      obtain ⟨i, hi⟩ := hB_ne
      exact Finset.disjoint_left.1 hdis hi hi
    have hins_mem : insert B F ∈ GoodF := by
      refine mem_filter.2 ⟨mem_univ _, fun A hA ↦ ?_, ?_⟩
      · rcases mem_insert.1 hA with rfl | hAF
        · exact ⟨hB_G₀, hB_card, hgt⟩
        · exact hF_prop.1 A hAF
      · rw [coe_insert]
        exact hF_prop.2.insert fun A hA _ ↦ hB_disj A hA
    have hcard_le : (insert B F).card ≤ F.card := by
      rw [← hF_max]; exact le_sup' (fun F' : Finset (Finset (Fin M_N)) ↦ F'.card) hins_mem
    rw [card_insert_of_notMem hB_not_mem] at hcard_le
    omega
  choose Bad hBad_card hBad_good using hex_bad
  let G₁ : Finset (Fin M_N) := G₀ \ (range L).biUnion Bad
  have hG₁_card : N ≤ G₁.card := by
    have hbad_total : (((range L).biUnion Bad).card : ℝ) ≤ (M_N : ℝ) / (8 * K ^ 2) := by
      calc (((range L).biUnion Bad).card : ℝ)
          ≤ ∑ j ∈ range L, ((Bad j).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ j ∈ range L, (M_N : ℝ) / (16 * K ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2)) :=
            sum_le_sum fun j _ ↦ hBad_card j
        _ = (M_N : ℝ) / (16 * K ^ 2) * ∑ j ∈ range L, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ ↦ ?_
            field_simp
        _ ≤ (M_N : ℝ) / (16 * K ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le_two L) (by positivity)
        _ = (M_N : ℝ) / (8 * K ^ 2) := by ring
    have hcard_sdiff : (G₀.card : ℝ) - (((range L).biUnion Bad).card : ℝ) ≤ (G₁.card : ℝ) := by
      have h1 : G₀.card ≤ G₁.card + ((range L).biUnion Bad).card := by
        calc G₀.card ≤ (G₁ ∪ (range L).biUnion Bad).card :=
              card_le_card (by intro i hi; simp only [mem_union, G₁, mem_sdiff]; tauto)
          _ ≤ G₁.card + ((range L).biUnion Bad).card := card_union_le _ _
      have h1r : (G₀.card : ℝ) ≤ (G₁.card : ℝ) + (((range L).biUnion Bad).card : ℝ) := by
        exact_mod_cast h1
      linarith
    have hN_lt : (N : ℝ) < (M_N : ℝ) / (8 * K ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hdiff : (M_N : ℝ) / (4 * K ^ 2) - (M_N : ℝ) / (8 * K ^ 2) = (M_N : ℝ) / (8 * K ^ 2) := by
      ring
    have hN_le : (N : ℝ) ≤ (G₁.card : ℝ) := by linarith
    exact_mod_cast hN_le
  -- Extract an injection `ι_emb : Fin N ↪ G₁` and define `x i = z (ι_emb i)`.
  let eG₁ : Fin G₁.card ≃ G₁ :=
    (finCongr (Fintype.card_coe G₁).symm).trans (Fintype.equivFin G₁).symm
  let ι_emb : Fin N ↪ Fin M_N :=
    ⟨fun i ↦ (eG₁ (Fin.castLE hG₁_card i)).val, fun i₁ i₂ h ↦
      Fin.castLE_injective hG₁_card (eG₁.injective (Subtype.ext h))⟩
  refine ⟨fun i ↦ z (ι_emb i), fun i ↦ ?_, fun j hj S hScard ↦ ?_⟩
  · have hmem : ι_emb i ∈ G₀ := sdiff_subset (eG₁ (Fin.castLE hG₁_card i)).property
    have hbounds := (mem_filter.1 hmem).2
    have hnorm : ‖z (ι_emb i)‖ = a⁻¹ * ‖y (ι_emb i)‖ := by
      simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
    rw [hnorm]
    constructor
    · rw [le_inv_mul_iff₀ ha_pos]; linarith [hbounds.1]
    · rw [inv_mul_le_iff₀ ha_pos]; linarith [hbounds.2]
  · let B : Finset (Fin M_N) := S.map ι_emb
    have hB_card : B.card = 2 ^ j := by rw [card_map, hScard]
    have hB_sub : B ⊆ G₀ \ Bad j := by
      intro idx hidx
      obtain ⟨i, _, rfl⟩ := mem_map.1 hidx
      have hm1 : ι_emb i ∈ G₁ := (eG₁ (Fin.castLE hG₁_card i)).property
      refine mem_sdiff.2 ⟨(mem_sdiff.1 hm1).1, fun hbad ↦ (mem_sdiff.1 hm1).2 ?_⟩
      exact mem_biUnion.2 ⟨j, mem_range.2 hj, hbad⟩
    have hrad_eq : rademacherSecondMoment (fun i : S ↦ z (ι_emb i.val)) =
        rademacherSecondMoment (fun idx : B ↦ z idx.val) := by
      let eSB : S ≃ B :=
        { toFun := fun i ↦ ⟨ι_emb i.val, mem_map.2 ⟨i.val, i.property, rfl⟩⟩
          invFun := fun idx ↦ ⟨Classical.choose (mem_map.1 idx.property),
            (Classical.choose_spec (mem_map.1 idx.property)).1⟩
          left_inv := fun i ↦ Subtype.ext (ι_emb.injective
            (Classical.choose_spec (mem_map.1 (mem_map.2 ⟨i.val, i.property, rfl⟩))).2)
          right_inv := fun idx ↦ Subtype.ext (Classical.choose_spec (mem_map.1 idx.property)).2 }
      rw [← steinhausSecondMoment_rademacherChar (𝕜 := ℝ),
        ← steinhausSecondMoment_rademacherChar (𝕜 := ℝ)]
      exact steinhausSecondMoment_comp_equiv (rademacherChar ℝ) eSB (fun idx : B ↦ z idx.val)
    rw [hrad_eq]
    refine (hBad_good j B hB_sub hB_card).trans ?_
    have hpoly := hC_poly j
    have hM_le : M_thresh j ≤ C₁ * ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε) := by
      dsimp [M_thresh, C₁]
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have h1 : 16 * K ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2) * ((2 ^ j : ℕ) : ℝ) ≤
          (16 * K ^ 2 * C_poly) * (((2 ^ j : ℕ) : ℝ) ^ (ε / (1 / q₀ + ε)) *
            ((2 ^ j : ℕ) : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 16 * K ^ 2)
        have := mul_le_mul_of_nonneg_right this h2j_pos.le
        linarith
      have h2 : (((2 ^ j : ℕ) : ℝ) ^ (ε / (1 / q₀ + ε)) * ((2 ^ j : ℕ) : ℝ)) ^ (1 / q₀ + ε) =
          ((2 ^ j : ℕ) : ℝ) ^ (1 / q₀ + 2 * ε) := by
        rw [Real.mul_rpow (by positivity) h2j_pos.le, ← Real.rpow_mul h2j_pos.le,
          div_mul_cancel₀ _ (by positivity), ← Real.rpow_add h2j_pos]
        congr 1; ring
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / q₀ + ε)
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 16 * K ^ 2 * C_poly) (by positivity), h2] at h3
      linarith
    exact hM_le

end GreedyPruning

end TauCeti

end
