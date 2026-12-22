module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import PaperLib.NumberTheory.LocalField.Classification

/-!
# Rank-Zero Additive Characters on Nonarchimedean Local Fields

This module defines rank-zero additive characters (`LocalFieldAnalysis.IsRankZeroAddChar`) on
any nonarchimedean local field $K$, establishes their automatic local constancy, continuity,
unitarity, nonvanishing, conjugation symmetry, and conductor-zero characterization, proves
conductor-shift normalization (`LocalFieldAnalysis.isRankZeroAddChar_shift_of_conductor`),
constructs the canonical $p$-adic character `LocalFieldAnalysis.padicStdAddChar`, proves
general existence across mixed and equal characteristic
(`LocalFieldAnalysis.exists_isRankZeroAddChar`), and verifies a concrete witness on
$\mathbb{Q}_2$ (`LocalFieldAnalysis.padicStdAddChar_two_witness`), all under standard Lean
axioms.

## Main declarations

* `LocalFieldAnalysis.IsRankZeroAddChar`, `LocalFieldAnalysis.isRankZeroAddChar_def`,
  `LocalFieldAnalysis.isRankZeroAddChar_iff`,
  `LocalFieldAnalysis.IsRankZeroAddChar.apply_of_mem_integer`,
  `LocalFieldAnalysis.IsRankZeroAddChar.isLocallyConstant`,
  `LocalFieldAnalysis.IsRankZeroAddChar.continuous`,
  `LocalFieldAnalysis.IsRankZeroAddChar.norm_apply_eq_one`,
  `LocalFieldAnalysis.IsRankZeroAddChar.isSmoothUnitaryAddChar`,
  `LocalFieldAnalysis.IsRankZeroAddChar.apply_ne_zero`,
  `LocalFieldAnalysis.IsRankZeroAddChar.apply_neg`,
  `LocalFieldAnalysis.IsRankZeroAddChar.conductor_zero`,
  `LocalFieldAnalysis.isRankZeroAddChar_shift_of_conductor`.
* `LocalFieldAnalysis.padicStdAddChar`, `LocalFieldAnalysis.padicStdAddChar_def`,
  `LocalFieldAnalysis.padicStdAddChar_coe_padicInt`,
  `LocalFieldAnalysis.padicStdAddChar_inv_p`,
  `LocalFieldAnalysis.isRankZeroAddChar_padicStdAddChar`.
* `LocalFieldAnalysis.exists_isRankZeroAddChar`.
* `LocalFieldAnalysis.padicStdAddChar_two_witness`.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter Set Topology TauCeti ValuativeRel
open scoped LaurentSeries NNRat NNReal Pointwise PowerSeries

/-! ### Rank-Zero Additive Characters -/

section RankZeroAddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- A rank-zero additive character $\chi : K \to \mathbb{C}^\times$ is trivial on
$\mathcal{O}_K$ and nontrivial at some $x_0 \in K$ with $|x_0|_K = |\kappa_K|$. -/
def IsRankZeroAddChar (χ : AddChar K ℂ) : Prop :=
  (∀ x ∈ (𝒪[K] : Set K), χ x = 1) ∧
    ∃ x₀ : K, normalizedAbsoluteValue K x₀ = Nat.card 𝓀[K] ∧ χ x₀ ≠ 1

variable (K) in
/-- Defining formula for `IsRankZeroAddChar`. -/
theorem isRankZeroAddChar_def (χ : AddChar K ℂ) :
    IsRankZeroAddChar K χ = ((∀ x ∈ (𝒪[K] : Set K), χ x = 1) ∧
      ∃ x₀ : K, normalizedAbsoluteValue K x₀ = Nat.card 𝓀[K] ∧ χ x₀ ≠ 1) := by
  rfl

/-- Characterization of `IsRankZeroAddChar K χ`. -/
@[simp, grind =]
theorem isRankZeroAddChar_iff {χ : AddChar K ℂ} :
    IsRankZeroAddChar K χ ↔ (∀ x ∈ (𝒪[K] : Set K), χ x = 1) ∧
      ∃ x₀ : K, normalizedAbsoluteValue K x₀ = Nat.card 𝓀[K] ∧ χ x₀ ≠ 1 := by
  exact Iff.rfl

/-- A rank-zero additive character takes value `1` on $\mathcal{O}_K$. -/
theorem IsRankZeroAddChar.apply_of_mem_integer {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {x : K} (hx : x ∈ 𝒪[K]) : χ x = 1 := by
  exact hχ.1 x hx

/-- A rank-zero additive character is locally constant on $K$. -/
theorem IsRankZeroAddChar.isLocallyConstant {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) : IsLocallyConstant χ := by
  have ho : IsOpen (𝒪[K] : Set K) := Valuation.isOpen_integer
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  filter_upwards [(ho.vadd x).mem_nhds ⟨0, zero_mem _, add_zero x⟩] with y hy
  rcases hy with ⟨u, hu, rfl⟩; dsimp only
  rw [vadd_eq_add, AddChar.map_add_eq_mul, hχ.apply_of_mem_integer hu, mul_one]

/-- Every rank-zero additive character on $K$ is continuous. -/
@[fun_prop]
theorem IsRankZeroAddChar.continuous {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) : Continuous χ :=
  hχ.isLocallyConstant.continuous

/-- Every rank-zero additive character takes unit-circle values: $\|\chi(x)\| = 1$. -/
theorem IsRankZeroAddChar.norm_apply_eq_one {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (x : K) : ‖χ x‖ = 1 := by
  set p : ℕ := residueChar K
  have hp_pos : 0 < p := (prime_residueChar K).pos
  have hp_pow {m : ℕ} (hm : 0 < m) (hm_mem : (m • x) ∈ 𝒪[K]) : ‖χ x‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp (by
      rw [← norm_pow, ← AddChar.map_nsmul_eq_pow, hχ.apply_of_mem_integer hm_mem, norm_one])
  by_cases hp0 : (p : K) = 0
  · exact hp_pow hp_pos (by simp [nsmul_eq_mul, hp0, zero_mem])
  · have ho : IsOpen (𝒪[K] : Set K) := Valuation.isOpen_integer
    have htend : Tendsto (fun k : ℕ ↦ (p : K) ^ k * x) atTop (𝓝 0) := by
      simpa using (isTopologicallyNilpotent_residueChar K).mul_const x
    obtain ⟨k, hk⟩ := (htend.eventually (ho.mem_nhds (zero_mem _))).exists
    exact hp_pow (pow_pos hp_pos k) (by rw [nsmul_eq_mul, Nat.cast_pow]; exact hk)

/-- Every rank-zero additive character is a smooth nontrivial unitary additive character. -/
theorem IsRankZeroAddChar.isSmoothUnitaryAddChar {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) : IsSmoothUnitaryAddChar χ := by
  exact ⟨hχ.continuous, hχ.norm_apply_eq_one, hχ.2.imp fun _ hx ↦ hx.2⟩

/-- Every rank-zero additive character takes nonzero values everywhere. -/
theorem IsRankZeroAddChar.apply_ne_zero {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (x : K) : χ x ≠ 0 :=
  hχ.isSmoothUnitaryAddChar.apply_ne_zero x

/-- For a rank-zero additive character $\chi$, $\chi(-x) = \overline{\chi(x)}$. -/
theorem IsRankZeroAddChar.apply_neg {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (x : K) : χ (-x) = star (χ x) :=
  hχ.isSmoothUnitaryAddChar.apply_neg x

/-- A rank-zero additive character has valuation-ball conductor $c = 0$. -/
theorem IsRankZeroAddChar.conductor_zero {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) :
    (∀ z ∈ valuationBall K 0, χ z = 1) ∧ ∃ x₀ ∈ valuationBall K (-1), χ x₀ ≠ 1 := by
  refine ⟨fun z hz ↦
    hχ.apply_of_mem_integer (by rwa [← SetLike.mem_coe, ← valuationBall_zero]), ?_⟩
  obtain ⟨x₀, hx₀_abs, hx₀_ne⟩ := hχ.2
  exact ⟨x₀, mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr (by
    rw [neg_neg, zpow_one, hx₀_abs]), hx₀_ne⟩

/-- Shifting a smooth additive character of conductor $c$ by $\varpi^c$ gives rank zero. -/
theorem isRankZeroAddChar_shift_of_conductor {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) :
    IsRankZeroAddChar K
      (ψ.compAddMonoidHom (AddMonoidHom.mulLeft ((ϖ ^ c : Kˣ) : K))) := by
  refine isRankZeroAddChar_iff.mpr
    ⟨fun x hx ↦ hc_triv _ (valuationBall_eq_smul_integer hϖ c ▸ ⟨x, hx, rfl⟩), ?_⟩
  obtain ⟨x₀, hx₀_ball, hx₀_ne⟩ := hc_nontriv
  have hx₀_abs : normalizedAbsoluteValue K x₀ = (Nat.card 𝓀[K] : ℚ≥0) ^ (-(c - 1)) :=
    mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp (by
      rw [valuationSphere_eq_sdiff, show c - 1 + 1 = c by ring]
      exact ⟨hx₀_ball, fun h ↦ hx₀_ne (hc_triv x₀ h)⟩)
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨((ϖ ^ (-c) : Kˣ) : K) * x₀, ?_, ?_⟩
  · have hϖ_abs : normalizedAbsoluteValue K ((ϖ ^ (-c) : Kˣ) : K) =
        (Nat.card 𝓀[K] : ℚ≥0) ^ c := by
      rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
        toAdd_ofAdd, neg_neg]
    rw [map_mul, hϖ_abs, hx₀_abs, ← zpow_add₀ hq0, show c + -(c - 1) = 1 by ring, zpow_one]
  · change ψ (((ϖ ^ c : Kˣ) : K) * (((ϖ ^ (-c) : Kˣ) : K) * x₀)) ≠ 1
    rwa [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul]

end RankZeroAddChar

/-! ### Explicit $p$-adic Character, Existence on Local Fields, and $\mathbb{Q}_2$ Witness -/

section PadicAndExistence

private lemma padic_pow_mul_le_one_of_le (p : ℕ) [Fact p.Prime] {u : ℚ_[p]} {k m : ℕ}
    (hkm : k ≤ m) (hu : ‖(p : ℚ_[p]) ^ k * u‖ ≤ 1) : ‖(p : ℚ_[p]) ^ m * u‖ ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [pow_add, mul_comm ((p : ℚ_[p]) ^ k), mul_assoc, norm_mul, norm_pow, Padic.norm_p]
  have h1 : ((p : ℝ)⁻¹) ^ d ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le))
  exact (mul_le_mul h1 hu (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma padicTruncChar_congr (p : ℕ) [Fact p.Prime] [NeZero p] {x : ℚ_[p]} {k₁ k₂ : ℕ}
    (hk₁ : ‖(p : ℚ_[p]) ^ k₁ * x‖ ≤ 1) (hk₂ : ‖(p : ℚ_[p]) ^ k₂ * x‖ ≤ 1) :
    ZMod.stdAddChar (PadicInt.toZModPow k₁ (Padic.lift ((p : ℚ_[p]) ^ k₁ * x) hk₁)) =
      ZMod.stdAddChar (PadicInt.toZModPow k₂ (Padic.lift ((p : ℚ_[p]) ^ k₂ * x) hk₂)) := by
  have hle {a b : ℕ} (hab : a ≤ b) (ha : ‖(p : ℚ_[p]) ^ a * x‖ ≤ 1)
      (hb : ‖(p : ℚ_[p]) ^ b * x‖ ≤ 1) :
      ZMod.stdAddChar (PadicInt.toZModPow a (Padic.lift _ ha)) =
        ZMod.stdAddChar (PadicInt.toZModPow b (Padic.lift _ hb)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    let z : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ a * x) ha
    have hz_eq : Padic.lift ((p : ℚ_[p]) ^ (a + d) * x) hb = (p : ℤ_[p]) ^ d * z :=
      PadicInt.ext (by
        simp only [PadicInt.coe_lift, PadicInt.coe_mul, PadicInt.coe_pow,
          PadicInt.coe_natCast, z, pow_add]
        ring)
    obtain ⟨q, hq⟩ := ZMod.intCast_surjective (PadicInt.toZModPow (a + d) z)
    have hlhs : PadicInt.toZModPow (a + d) ((p : ℤ_[p]) ^ d * z) =
        ((p ^ d * q : ℤ) : ZMod (p ^ (a + d))) := by
      rw [map_mul, map_pow, map_natCast, ← hq]; push_cast; rfl
    have hrhs : PadicInt.toZModPow a z = (q : ZMod (p ^ a)) := by
      rw [← PadicInt.cast_toZModPow a (a + d) (Nat.le_add_right a d) z, ← hq,
        ZMod.cast_intCast (pow_dvd_pow p (Nat.le_add_right a d))]
    rw [congrArg (PadicInt.toZModPow (a + d)) hz_eq, hlhs, hrhs,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    have hpd0 : (p : ℂ) ^ d ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    congr 1; push_cast; rw [pow_add, mul_comm ((p : ℂ) ^ a) ((p : ℂ) ^ d)]; field_simp [hpd0]
  rcases le_total k₁ k₂ with h | h
  · exact hle h hk₁ hk₂
  · exact (hle h hk₂ hk₁).symm

/-- The canonical rank-zero additive character $\chi_p : \mathbb{Q}_p \to \mathbb{C}^\times$,
defined via `PadicInt.toZModPow` and `ZMod.stdAddChar`. -/
noncomputable def padicStdAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ :=
  have hex : ∀ x : ℚ_[p], ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := fun x ↦ by
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (ε := (‖x‖ + 1)⁻¹) (by positivity)
    refine ⟨k, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    calc (p : ℝ) ^ (-(k : ℤ)) * ‖x‖ ≤ (‖x‖ + 1)⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_right hk.le (norm_nonneg x)
      _ ≤ (‖x‖ + 1)⁻¹ * (‖x‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  { toFun := fun x ↦
      have _ : NeZero (p ^ (hex x).choose) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      ZMod.stdAddChar
        (PadicInt.toZModPow (hex x).choose (Padic.lift _ (hex x).choose_spec))
    map_zero_eq_one' := by
      dsimp only; have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      have h0 : ‖(p : ℚ_[p]) ^ 0 * 0‖ ≤ 1 := by simp
      rw [padicTruncChar_congr p _ h0]
      have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [Subsingleton.elim (PadicInt.toZModPow 0 _) 0, AddChar.map_zero_eq_one]
    map_add_eq_mul' := fun x y ↦ by
      dsimp only; have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      set m := max (hex x).choose (max (hex y).choose (hex (x + y)).choose)
      have hmx := padic_pow_mul_le_one_of_le p (m := m) (le_max_left _ _) (hex x).choose_spec
      have hmy := padic_pow_mul_le_one_of_le p (m := m)
        ((le_max_left _ _).trans (le_max_right _ _)) (hex y).choose_spec
      have hmxy := padic_pow_mul_le_one_of_le p (m := m)
        ((le_max_right _ _).trans (le_max_right _ _)) (hex (x + y)).choose_spec
      rw [padicTruncChar_congr p (x := x + y) _ hmxy,
        padicTruncChar_congr p (x := x) _ hmx,
        padicTruncChar_congr p (x := y) _ hmy]
      have hsum : Padic.lift ((p : ℚ_[p]) ^ m * (x + y)) hmxy =
          Padic.lift ((p : ℚ_[p]) ^ m * x) hmx + Padic.lift ((p : ℚ_[p]) ^ m * y) hmy :=
        PadicInt.ext (by simp only [PadicInt.coe_lift, PadicInt.coe_add]; ring)
      rw [hsum, map_add, AddChar.map_add_eq_mul] }

/-- Explicit formula for `padicStdAddChar p` at any denominator-clearing exponent $k$. -/
theorem padicStdAddChar_def (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} {k : ℕ} [NeZero (p ^ k)]
    (hk : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1) :
    padicStdAddChar p x = ZMod.stdAddChar (PadicInt.toZModPow k (Padic.lift _ hk)) := by
  dsimp only [padicStdAddChar]; have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact padicTruncChar_congr p _ hk

/-- `padicStdAddChar p` evaluates to `1` on every $p$-adic integer. -/
@[simp, grind =]
theorem padicStdAddChar_coe_padicInt (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    padicStdAddChar p (z : ℚ_[p]) = 1 := by
  have hz : ‖(p : ℚ_[p]) ^ 0 * (z : ℚ_[p])‖ ≤ 1 := by simpa using z.property
  have _ : NeZero (p ^ 0) := ⟨by simp⟩
  rw [padicStdAddChar_def p hz]
  have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [Subsingleton.elim (PadicInt.toZModPow 0 _) 0, AddChar.map_zero_eq_one]

/-- Evaluation of `padicStdAddChar p` at $p^{-1}$. -/
@[simp, grind =]
theorem padicStdAddChar_inv_p (p : ℕ) [Fact p.Prime] :
    padicStdAddChar p ((p : ℚ_[p])⁻¹) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by simp [hp0]
  have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  rw [padicStdAddChar_def p hp1,
    show Padic.lift ((p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹) hp1 = 1 from
      PadicInt.ext (by simp [hp0]),
    map_one, show (1 : ZMod (p ^ 1)) = ((1 : ℤ) : ZMod (p ^ 1)) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  push_cast; rw [pow_one, mul_one]

private lemma padicStdAddChar_inv_p_ne_one (p : ℕ) [Fact p.Prime] :
    padicStdAddChar p ((p : ℚ_[p])⁻¹) ≠ 1 := by
  rw [padicStdAddChar_inv_p, Ne, Complex.exp_eq_one_iff]; rintro ⟨k, hk⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hk' := congrArg (· * (p : ℂ)) hk; rw [div_mul_cancel₀ _ hp0] at hk'
  have h1 : (1 : ℂ) = k * p := by
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (1 - k * p) = 0 := by linear_combination hk'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  have h1z : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast h1
  have hp1 := Int.le_of_dvd zero_lt_one (⟨k, by linarith⟩ : (p : ℤ) ∣ 1)
  have := (Fact.out : p.Prime).two_le; omega

/-- `padicStdAddChar p` is a rank-zero additive character on $\mathbb{Q}_p$. -/
theorem isRankZeroAddChar_padicStdAddChar (p : ℕ) [Fact p.Prime] :
    IsRankZeroAddChar ℚ_[p] (padicStdAddChar p) := by
  refine isRankZeroAddChar_iff.mpr
    ⟨fun x hx ↦ ?_, (p : ℚ_[p])⁻¹, ?_, padicStdAddChar_inv_p_ne_one p⟩
  · rw [Padic.integerRing_eq_subring p] at hx
    exact padicStdAddChar_coe_padicInt p ⟨x, hx⟩
  · have h1 : (normalizedAbsoluteValue ℚ_[p] ((p : ℚ_[p])⁻¹) : ℝ≥0) = (p : ℝ≥0) := by
      rw [Padic.normalizedAbsoluteValue_eq_nnnorm]; exact NNReal.eq (by simp [Padic.norm_p])
    exact NNRat.cast_injective (α := ℝ≥0)
      (h1.trans (congrArg (Nat.cast : ℕ → ℝ≥0) (Padic.natCard_residueField p).symm))

private lemma exists_isRankZeroAddChar_of_finitePadicExtension (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ)
    [Fact p.Prime] [FinitePadicExtension K p] (hcont : Continuous (algebraMap ℚ_[p] K)) :
    ∃ χ : AddChar K ℂ, IsRankZeroAddChar K χ := by
  have _ : CharZero K := FinitePadicExtension.charZero K p
  have _ : Nontrivial ℚ_[p] := ⟨⟨0, 1, zero_ne_one⟩⟩
  let tr : K →ₗ[ℚ_[p]] ℚ_[p] := Algebra.trace ℚ_[p] K
  have _ : ContinuousSMul ℚ_[p] K := ⟨by
    simp_rw [Algebra.smul_def]; exact (hcont.comp continuous_fst).mul continuous_snd⟩
  let b := Module.Basis.ofVectorSpace ℚ_[p] K
  have _ : Finite (Module.Basis.ofVectorSpaceIndex ℚ_[p] K) := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℚ_[p] K)
  have hne_idx : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ_[p] K) := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    exact one_ne_zero (b.ext_elem fun i ↦ (h_empty.false i).elim)
  let d : ℕ := Fintype.card (Module.Basis.ofVectorSpaceIndex ℚ_[p] K)
  have hd_ne : (d : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let x_ne : K := ((p : ℚ_[p])⁻¹ * (d : ℚ_[p])⁻¹) • (1 : K)
  have htr_x : tr x_ne = (p : ℚ_[p])⁻¹ := by
    dsimp only [tr, x_ne]
    rw [LinearMap.map_smul, show (1 : K) = algebraMap ℚ_[p] K 1 from (map_one _).symm,
      Algebra.trace_algebraMap_of_basis b, nsmul_eq_mul, mul_one, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hd_ne, mul_one]
  let ψ : AddChar K ℂ := (padicStdAddChar p).compAddMonoidHom tr.toAddMonoidHom
  have hψ_smooth : IsSmoothUnitaryAddChar ψ := by
    have hstd := isRankZeroAddChar_padicStdAddChar p
    refine ⟨hstd.continuous.comp tr.continuous_of_finiteDimensional,
      fun x ↦ hstd.norm_apply_eq_one _, x_ne, ?_⟩
    change padicStdAddChar p (tr x_ne) ≠ 1
    rw [htr_x]; exact padicStdAddChar_inv_p_ne_one p
  obtain ⟨c, hc_triv, hc_nontriv⟩ := hψ_smooth.exists_conductor
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact ⟨_, isRankZeroAddChar_shift_of_conductor hc_triv hc_nontriv hϖ⟩

/-- Every nonarchimedean local field $K$ admits a rank-zero additive character. -/
theorem exists_isRankZeroAddChar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ∃ χ : AddChar K ℂ, IsRankZeroAddChar K χ := by
  obtain ⟨hp_prime, hxor, hmixed, _⟩ := classification_dichotomy K
  set p := residueChar K; have _ : Fact p.Prime := ⟨hp_prime⟩
  rcases hxor with ⟨⟨hcz⟩, _⟩ | ⟨hcp, _⟩
  · obtain ⟨ext, hext, _⟩ := hmixed hcz
    let _ : FinitePadicExtension K p := ext
    exact exists_isRankZeroAddChar_of_finitePadicExtension K p hext.1
  · have _ : CharP K p := hcp
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
    let e := laurentSeriesContinuousRingEquiv (p := p) hϖ
    have _ : CharP 𝓀[K] p := charP_residueField_residueChar K
    let _ : Algebra (ZMod p) 𝓀[K] := ZMod.algebra 𝓀[K] p
    let b := Module.Basis.ofVectorSpace (ZMod p) 𝓀[K]
    obtain ⟨i, hi⟩ : ∃ i, b.repr (1 : 𝓀[K]) i ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact one_ne_zero (b.repr.injective ((Finsupp.ext hnot).trans (map_zero b.repr).symm))
    let coeffNegOne : 𝓀[K]⸨X⸩ →+ 𝓀[K] :=
      { toFun := fun f : 𝓀[K]⸨X⸩ ↦ f.coeff (-1)
        map_zero' := HahnSeries.coeff_zero
        map_add' := fun _ _ ↦ HahnSeries.coeff_add }
    let _ : NeZero p := ⟨hp_prime.ne_zero⟩
    refine ⟨ZMod.stdAddChar.compAddMonoidHom
      ((b.coord i).toAddMonoidHom.comp (coeffNegOne.comp e.symm.toAddMonoidHom)),
      isRankZeroAddChar_iff.mpr ⟨fun x hx ↦ ?_, (ϖ : K)⁻¹, ?_, ?_⟩⟩
    · have hes : e.symm ((⟨x, hx⟩ : 𝒪[K]) : K) =
          (((powerSeriesEquivIntegerRing (p := p) hϖ).symm ⟨x, hx⟩ : 𝓀[K]⟦X⟧) :
            𝓀[K]⸨X⸩) :=
        laurentSeriesRingEquiv_symm_coe_integer (p := p) hϖ ⟨x, hx⟩
      have hcoeff0 : coeffNegOne (e.symm x) = 0 := by
        dsimp only [coeffNegOne, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        change (e.symm ((⟨x, hx⟩ : 𝒪[K]) : K)).coeff (-1) = 0
        rw [hes, HahnSeries.ofPowerSeries_apply]
        exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ ↦ by
          change (n : ℤ) = -1 at hn; omega
      change ZMod.stdAddChar ((b.coord i) (coeffNegOne (e.symm x))) = 1
      rw [hcoeff0, map_zero, AddChar.map_zero_eq_one]
    · set π : Kˣ := Units.mk0 (ϖ : K) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
      rw [map_inv₀, show (ϖ : K) = (π : K) from rfl, normalizedAbsoluteValue_coe,
        normalizedValuation_irreducible hϖ, toAdd_ofAdd, zpow_neg_one, inv_inv]
    · have hes : e.symm ((ϖ : K)⁻¹) = HahnSeries.single (-1) (1 : 𝓀[K]) := by
        apply e.toRingEquiv.injective
        change e (e.symm ((ϖ : K)⁻¹)) = e (HahnSeries.single (-1) (1 : 𝓀[K]))
        rw [e.apply_symm_apply, ← laurentSeriesRingEquiv_single_one (p := p) hϖ,
          ← laurentSeriesContinuousRingEquiv_apply, ← map_inv₀]
        congr 1; symm; rw [HahnSeries.inv_single, inv_one]
      have hcoeff1 : coeffNegOne (e.symm ((ϖ : K)⁻¹)) = 1 := by
        dsimp only [coeffNegOne, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hes, HahnSeries.coeff_single_same]
      change ZMod.stdAddChar ((b.coord i) (coeffNegOne (e.symm ((ϖ : K)⁻¹)))) ≠ 1
      rw [hcoeff1, Module.Basis.coord_apply]
      exact fun h0 ↦ hi (ZMod.injective_stdAddChar (h0.trans (AddChar.map_zero_eq_one _).symm))

/-- Concrete non-vacuity witness on $\mathbb{Q}_2$ for `padicStdAddChar 2`. -/
theorem padicStdAddChar_two_witness :
    IsRankZeroAddChar ℚ_[2] (padicStdAddChar 2) ∧
      padicStdAddChar 2 1 = 1 ∧ padicStdAddChar 2 (2 : ℚ_[2])⁻¹ = -1 := by
  refine ⟨isRankZeroAddChar_padicStdAddChar 2, ?_, ?_⟩
  · rw [show (1 : ℚ_[2]) = ((1 : ℤ_[2]) : ℚ_[2]) from rfl, padicStdAddChar_coe_padicInt]
  · rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, padicStdAddChar_inv_p 2,
      show 2 * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]

end PadicAndExistence

end LocalFieldAnalysis
