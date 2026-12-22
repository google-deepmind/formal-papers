module

public import PaperLib.Combinatorics.Additive.RegularBohr

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Bohr Set Dilation Cardinality Lower Bounds

This module proves the arc-partition pigeonhole lower bound for dilated per-frequency Bohr sets on
finite abelian groups:

1. `AddChar.BohrSpec.card_dilate_ge`: for any Bohr specification `B` on a finite abelian group `G`
   and any dilation factor `0 < ρ < 1`, `(ρ / 4) ^ B.rank * #B.toFinset ≤ #(B.dilate ρ).toFinset`.
2. `AddChar.BohrSpec.card_le_eight_pow_mul_card_dilate_half`: unconditional half-dilation
   doubling bound `#B.toFinset ≤ 8 ^ B.rank * #(B.dilate (1 / 2)).toFinset`.

## Main declarations

- `AddChar.BohrSpec.card_dilate_ge`
- `AddChar.BohrSpec.card_le_eight_pow_mul_card_dilate_half`

## References

* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace AddChar

/-! ### Dilation Size Lower Bound via Circular Arc Pigeonhole -/

private lemma norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsq : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, hnorm,
      one_pow, map_one, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      simpa [two_mul] using Real.cos_two_mul_eq_one_sub (θ / 2)
    rw [mul_zero, zero_mul, sub_zero, add_zero, hcos]
    calc
      1 + 1 - 2 * (1 - 2 * Real.sin (θ / 2) ^ 2) = 4 * Real.sin (θ / 2) ^ 2 := by ring
      _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have h1 : 0 ≤ ‖Complex.exp (θ * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

private lemma four_mul_arcsin_le_pi_mul {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    4 * Real.arcsin (w / 2) ≤ Real.pi * w := by
  have ha0 : 0 ≤ Real.arcsin (w / 2) := Real.arcsin_nonneg.mpr (by linarith)
  have ha_le : Real.arcsin (w / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hjordan := Real.mul_le_sin ha0 ha_le
  rw [Real.sin_arcsin (by linarith) (by linarith)] at hjordan
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul :=
    mul_le_mul_of_nonneg_left hjordan (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hpi))
  have hlhs : 2 * Real.pi * (2 / Real.pi * Real.arcsin (w / 2)) = 4 * Real.arcsin (w / 2) := by
    field_simp
    ring
  have hrhs : 2 * Real.pi * (w / 2) = Real.pi * w := by ring
  linarith

private lemma ceil_pi_div_le_four_div {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (⌈Real.pi / ρ⌉₊ : ℝ) ≤ 4 / ρ := by
  by_cases hle : ρ ≤ 4 - Real.pi
  · have hceil : (⌈Real.pi / ρ⌉₊ : ℝ) < Real.pi / ρ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (4 - Real.pi) / ρ := by
      rw [le_div_iff₀ hρ0]
      linarith
    have hsum : Real.pi / ρ + 1 ≤ 4 / ρ := by
      calc
        Real.pi / ρ + 1 ≤ Real.pi / ρ + (4 - Real.pi) / ρ := by linarith
        _ = 4 / ρ := by ring
    linarith
  · have hgt : 4 - Real.pi < ρ := lt_of_not_ge hle
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hlt4 : Real.pi / ρ < 4 := by
      rw [div_lt_iff₀ hρ0]
      nlinarith
    have hceil_le : ⌈Real.pi / ρ⌉₊ ≤ 4 := Nat.ceil_le.mpr (by norm_cast; exact hlt4.le)
    have h4_le : (4 : ℝ) ≤ 4 / ρ := by
      rw [le_div_iff₀ hρ0]
      nlinarith
    exact (Nat.cast_le.mpr hceil_le).trans h4_le

private noncomputable def arcBin (K : ℕ) (hK : 0 < K) (L : ℝ) (t : ℝ) : Fin K :=
  ⟨min (K - 1) ⌊(t + L) * (K : ℝ) / (2 * L)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩

private lemma abs_sub_le_of_arcBin_eq {K : ℕ} (hK : 0 < K) {L : ℝ} (hL : 0 < L) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-L) L) (ht₂ : t₂ ∈ Set.Icc (-L) L)
    (heq : arcBin K hK L t₁ = arcBin K hK L t₂) :
    |t₁ - t₂| ≤ 2 * L / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set i := (arcBin K hK L t₁).val
  have hbin : ∀ t ∈ Set.Icc (-L) L, (arcBin K hK L t).val = i →
      (i : ℝ) ≤ (t + L) * K / (2 * L) ∧ (t + L) * K / (2 * L) ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t + L) * K / (2 * L) := by
      have : 0 ≤ t + L := by linarith [ht.1]
      positivity
    dsimp [arcBin] at hti
    set n := ⌊(t + L) * (K : ℝ) / (2 * L)⌋₊
    rcases le_total (K - 1) n with hkn | hnk
    · have hi_eq : K - 1 = i := by simpa [min_eq_left hkn] using hti
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK, Nat.cast_one]
      have htop : (t + L) * K / (2 * L) ≤ K := by
        have htl : t + L ≤ 2 * L := by linarith [ht.2]
        calc
          (t + L) * K / (2 * L) ≤ 2 * L * K / (2 * L) := by gcongr
          _ = K := by field_simp
      constructor
      · have hle : ((K - 1 : ℕ) : ℝ) ≤ (t + L) * K / (2 * L) :=
          (Nat.cast_le.mpr hkn).trans (Nat.floor_le hnn)
        rwa [hi_eq] at hle
      · rw [← hi_eq, hcast]
        linarith
    · have hi_eq : n = i := by simpa [min_eq_right hnk] using hti
      rw [← hi_eq]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  have hdiff : |(t₁ - t₂) * K / (2 * L)| ≤ 1 := by
    have heq_sub : (t₁ - t₂) * K / (2 * L) =
        (t₁ + L) * K / (2 * L) - (t₂ + L) * K / (2 * L) := by ring
    rw [heq_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hKpos, abs_of_pos (by positivity : 0 < 2 * L),
    div_le_one (by positivity)] at hdiff
  rw [le_div_iff₀ hKpos]
  exact hdiff

private lemma card_toFinset_le_card_mul_dilate_of_sig {G α : Type*} [AddCommGroup G] [Fintype G]
    [Fintype α] (B : BohrSpec G) (ρ : ℝ) (f : G → α)
    (hf : ∀ x ∈ B.toFinset, ∀ y ∈ B.toFinset,
      f x = f y → ∀ ψ ∈ B.freq, ‖ψ (x - y) - 1‖ ≤ (B.dilate ρ).width ψ) :
    #B.toFinset ≤ Fintype.card α * #(B.dilate ρ).toFinset := by
  classical
  have hpart : #B.toFinset = ∑ a : α, #{x ∈ B.toFinset | f x = a} := by
    simpa using (card_eq_sum_card_fiberwise (f := f) (s := B.toFinset) (t := Finset.univ)
      fun x _ ↦ mem_univ (f x))
  rw [hpart]
  calc
    ∑ a : α, #{x ∈ B.toFinset | f x = a}
      ≤ ∑ _a : α, #(B.dilate ρ).toFinset := by
        refine sum_le_sum fun a _ ↦ ?_
        rcases ({x ∈ B.toFinset | f x = a} : Finset G).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
        · simp [hemp]
        · have hx₀_mem : x₀ ∈ B.toFinset := (mem_filter.mp hx₀).1
          have hx₀_eq : f x₀ = a := (mem_filter.mp hx₀).2
          refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
            (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
          simp only [mem_coe, mem_filter] at hx
          rw [mem_coe, BohrSpec.mem_toFinset_iff, BohrSpec.dilate_freq]
          exact hf x hx.1 x₀ hx₀_mem (hx.2.trans hx₀_eq.symm)
    _ = Fintype.card α * #(B.dilate ρ).toFinset := by simp

namespace BohrSpec

variable {G : Type*} [AddCommGroup G]

private lemma card_dilate_ge_of_le_two [Fintype G] (B : BohrSpec G)
    (hw : ∀ ψ ∈ B.freq, B.width ψ ≤ 2) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (ρ / 4) ^ B.rank * #B.toFinset ≤ #(B.dilate ρ).toFinset := by
  classical
  set K : ℕ := ⌈Real.pi / ρ⌉₊
  have hKpos_nat : 0 < K := Nat.ceil_pos.mpr (div_pos Real.pi_pos hρ0)
  have hK_ge : Real.pi / ρ ≤ K := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 4 / ρ := ceil_pi_div_le_four_div hρ0 hρ1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos_nat
  let c : AddChar G ℂ → ℂ → Fin K := fun ψ z ↦
    if B.width ψ = 0 then ⟨0, hKpos_nat⟩ else arcBin K hKpos_nat (Real.pi * B.width ψ / 2) z.arg
  let C : G → (B.freq → Fin K) := fun x ψ ↦ c ψ.val (ψ.val x)
  have hcard_sig : Fintype.card (B.freq → Fin K) = K ^ B.rank := by
    rw [rank_def, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hpig : #B.toFinset ≤ K ^ B.rank * #(B.dilate ρ).toFinset := by
    rw [← hcard_sig]
    refine card_toFinset_le_card_mul_dilate_of_sig B ρ C ?_
    intro x hx y hy hxy ψ hψ
    have hnorm_eq : ‖ψ (x - y) - 1‖ = ‖ψ x - ψ y‖ := by
      calc
        ‖ψ (x - y) - 1‖ = ‖ψ y‖ * ‖ψ (x - y) - 1‖ := by rw [ψ.norm_apply, one_mul]
        _ = ‖ψ y * (ψ (x - y) - 1)‖ := (norm_mul _ _).symm
        _ = ‖ψ x - ψ y‖ := by
            congr 1
            rw [mul_sub, mul_one, ← ψ.map_add_eq_mul, add_sub_cancel]
    by_cases hw0 : B.width ψ = 0
    · have hx_eq : ψ x = 1 := by
        have hxnorm : ‖ψ x - 1‖ ≤ 0 := hw0 ▸ (mem_toFinset_iff.mp hx) ψ hψ
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hxnorm)
      have hy_eq : ψ y = 1 := by
        have hynorm : ‖ψ y - 1‖ ≤ 0 := hw0 ▸ (mem_toFinset_iff.mp hy) ψ hψ
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hynorm)
      rw [hnorm_eq, hx_eq, hy_eq, sub_self, norm_zero]
      exact (B.dilate ρ).width_nonneg ψ
    · have hwpos : 0 < B.width ψ := lt_of_le_of_ne (B.width_nonneg ψ) (Ne.symm hw0)
      have hc : arcBin K hKpos_nat (Real.pi * B.width ψ / 2) (ψ x).arg =
          arcBin K hKpos_nat (Real.pi * B.width ψ / 2) (ψ y).arg := by
        have hfun := congr_fun hxy ⟨ψ, hψ⟩
        dsimp [C, c] at hfun
        simpa [hw0] using hfun
      set L : ℝ := Real.pi * B.width ψ / 2
      have hLpos : 0 < L := div_pos (mul_pos Real.pi_pos hwpos) two_pos
      have hrad : 2 * L / (K : ℝ) ≤ (B.dilate ρ).width ψ := by
        rw [dilate_width_of_nonneg B hρ0.le]
        have h2L : 2 * L = Real.pi * B.width ψ := by ring
        rw [h2L, div_le_iff₀ hKpos]
        have hpi_le : Real.pi ≤ ρ * K := by
          rw [mul_comm]
          exact (div_le_iff₀ hρ0).mp hK_ge
        nlinarith [B.width_nonneg ψ]
      have harg_mem : ∀ z ∈ B.toFinset, (ψ z).arg ∈ Set.Icc (-L) L := by
        intro z hz
        have hnorm_le : ‖ψ z - 1‖ ≤ B.width ψ := (mem_toFinset_iff.mp hz) ψ hψ
        have hunit : ψ z = Complex.exp (((ψ z).arg : ℂ) * Complex.I) := by
          have h := Complex.norm_mul_exp_arg_mul_I (ψ z)
          rwa [ψ.norm_apply, Complex.ofReal_one, one_mul, eq_comm] at h
        have hsin_eq : ‖ψ z - 1‖ = 2 * |Real.sin ((ψ z).arg / 2)| := by
          conv_lhs => rw [hunit]
          exact norm_exp_mul_I_sub_one (ψ z).arg
        have hsin_le : |Real.sin ((ψ z).arg / 2)| ≤ B.width ψ / 2 := by linarith
        have harg_Ioc : (ψ z).arg ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
        have hhalf_le : -(Real.pi / 2) ≤ (ψ z).arg / 2 ∧ (ψ z).arg / 2 ≤ Real.pi / 2 :=
          ⟨by linarith [harg_Ioc.1], by linarith [harg_Ioc.2]⟩
        have habs_half : |(ψ z).arg / 2| ≤ Real.arcsin (B.width ψ / 2) := by
          rw [abs_le]
          have hsin_bounds := abs_le.mp hsin_le
          have harcsin_le :
              Real.arcsin (-(B.width ψ / 2)) ≤ Real.arcsin (Real.sin ((ψ z).arg / 2)) ∧
              Real.arcsin (Real.sin ((ψ z).arg / 2)) ≤ Real.arcsin (B.width ψ / 2) :=
            ⟨Real.arcsin_le_arcsin hsin_bounds.1, Real.arcsin_le_arcsin hsin_bounds.2⟩
          rw [Real.arcsin_sin hhalf_le.1 hhalf_le.2, Real.arcsin_neg] at harcsin_le
          exact harcsin_le
        have hjordan := four_mul_arcsin_le_pi_mul (B.width_nonneg ψ) (hw ψ hψ)
        have hle_L : 2 * Real.arcsin (B.width ψ / 2) ≤ L := by
          dsimp [L]
          linarith
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs_half
        exact abs_le.mp (by linarith)
      have hdiff : |(ψ x).arg - (ψ y).arg| ≤ 2 * L / (K : ℝ) :=
        abs_sub_le_of_arcBin_eq hKpos_nat hLpos (harg_mem x hx) (harg_mem y hy) hc
      have hx_unit : ψ x = Complex.exp (((ψ x).arg : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I (ψ x)
        rwa [ψ.norm_apply, Complex.ofReal_one, one_mul, eq_comm] at h
      have hy_unit : ψ y = Complex.exp (((ψ y).arg : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I (ψ y)
        rwa [ψ.norm_apply, Complex.ofReal_one, one_mul, eq_comm] at h
      have hnorm_diff : ‖ψ x - ψ y‖ ≤ |(ψ x).arg - (ψ y).arg| := by
        calc
          ‖ψ x - ψ y‖ = ‖Complex.exp (((ψ x).arg : ℂ) * Complex.I) -
              Complex.exp (((ψ y).arg : ℂ) * Complex.I)‖ := by rw [← hx_unit, ← hy_unit]
          _ = ‖Complex.exp (((ψ y).arg : ℂ) * Complex.I)‖ *
                ‖Complex.exp ((((ψ x).arg - (ψ y).arg : ℝ) : ℂ) * Complex.I) - 1‖ := by
              rw [← norm_mul]
              congr 1
              rw [mul_sub, mul_one, ← Complex.exp_add]
              congr 2
              push_cast
              ring
          _ = 2 * |Real.sin (((ψ x).arg - (ψ y).arg) / 2)| := by
              rw [Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_mul_I_sub_one]
          _ ≤ 2 * |((ψ x).arg - (ψ y).arg) / 2| :=
              mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
          _ = |(ψ x).arg - (ψ y).arg| := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              ring
      exact (hnorm_eq ▸ hnorm_diff).trans (hdiff.trans hrad)
  have hpig_real : (#B.toFinset : ℝ) ≤ (4 / ρ) ^ B.rank * #(B.dilate ρ).toFinset := by
    have hnat : (#B.toFinset : ℝ) ≤ (K : ℝ) ^ B.rank * #(B.dilate ρ).toFinset := by
      exact_mod_cast hpig
    have hpow : (K : ℝ) ^ B.rank ≤ (4 / ρ) ^ B.rank :=
      pow_le_pow_left₀ (le_of_lt hKpos) hK_le B.rank
    exact hnat.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  have hmul : (ρ / 4) ^ B.rank * (4 / ρ) ^ B.rank = 1 := by
    rw [← mul_pow]
    have : (ρ / 4) * (4 / ρ) = 1 := by field_simp
    rw [this, one_pow]
  calc
    (ρ / 4) ^ B.rank * #B.toFinset
      ≤ (ρ / 4) ^ B.rank * ((4 / ρ) ^ B.rank * #(B.dilate ρ).toFinset) :=
        mul_le_mul_of_nonneg_left hpig_real (by positivity)
    _ = ((ρ / 4) ^ B.rank * (4 / ρ) ^ B.rank) * #(B.dilate ρ).toFinset := by ring
    _ = #(B.dilate ρ).toFinset := by rw [hmul, one_mul]

/-- **Bohr set dilation size lower bound**: for any Bohr specification `B` on a finite abelian
group `G` and any dilation factor `0 < ρ < 1`,
`(ρ / 4) ^ B.rank * #B.toFinset ≤ #(B.dilate ρ).toFinset`. -/
theorem card_dilate_ge [Fintype G] (B : BohrSpec G) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (ρ / 4) ^ B.rank * #B.toFinset ≤ #(B.dilate ρ).toFinset := by
  let B' : BohrSpec G := {
    freq := B.freq
    freq_nonempty := B.freq_nonempty
    width := fun ψ ↦ min (B.width ψ) 2
    width_nonneg := fun ψ ↦ le_min (B.width_nonneg ψ) (by norm_num)
    width_eq_zero_of_notMem := fun ψ hψ ↦ by
      rw [B.width_eq_zero_of_notMem ψ hψ]
      norm_num
  }
  have htoFinset : B'.toFinset = B.toFinset := by
    ext x
    simp only [mem_toFinset_iff, B']
    refine forall₂_congr fun ψ _ ↦ ?_
    have h2 : ‖ψ x - 1‖ ≤ 2 := by
      calc
        ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
    exact ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ le_min h h2⟩
  have hsub : (B'.dilate ρ).toFinset ⊆ (B.dilate ρ).toFinset := by
    have hle : B' ≤ B := le_def.mpr ⟨Subset.rfl, fun ψ _ ↦ min_le_left _ _⟩
    exact subBohr_toFinset_subset (subBohr_dilate hle hρ0.le)
  have hcard_ge := card_dilate_ge_of_le_two B' (fun _ _ ↦ min_le_right _ _) hρ0 hρ1
  calc
    (ρ / 4) ^ B.rank * #B.toFinset
      = (ρ / 4) ^ B'.rank * #B'.toFinset := by rw [htoFinset]; rfl
    _ ≤ #(B'.dilate ρ).toFinset := hcard_ge
    _ ≤ #(B.dilate ρ).toFinset := Nat.cast_le.mpr (card_le_card hsub)

/-- Unconditional half-dilation doubling bound for any Bohr specification `B`:
`#B.toFinset ≤ 8 ^ B.rank * #(B.dilate (1 / 2)).toFinset`. -/
theorem card_le_eight_pow_mul_card_dilate_half [Fintype G] (B : BohrSpec G) :
    (#B.toFinset : ℝ) ≤ 8 ^ B.rank * #(B.dilate (1 / 2)).toFinset := by
  have hbase := B.card_dilate_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h8 : (8 : ℝ) ^ B.rank * ((1 / 2 : ℝ) / 4) ^ B.rank = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (#B.toFinset : ℝ)
      = (8 : ℝ) ^ B.rank * (((1 / 2 : ℝ) / 4) ^ B.rank * #B.toFinset) := by
        rw [← mul_assoc, h8, one_mul]
    _ ≤ (8 : ℝ) ^ B.rank * #(B.dilate (1 / 2)).toFinset :=
        mul_le_mul_of_nonneg_left hbase (by positivity)

end BohrSpec

end AddChar
