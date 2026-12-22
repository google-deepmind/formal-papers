module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rademacher Type, Cotype, `PiLp`/`lp` Spaces, and Type-to-Dual-Cotype Duality

Building on `TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype` and the Khintchine--Kahane
moment bounds in `PaperLib.Analysis.BanachLocalTheory.Kahane`, this module establishes:

1. **Exponent monotonicity** of `TauCeti.HasType` and `TauCeti.HasCotype`.
2. **Rademacher type of finite `PiLp` sums and `lp` sequence spaces (`1 ≤ r ≤ 2`)** and
   **Rademacher cotype of finite `PiLp` and `lp` spaces (`2 ≤ r < ∞`)** over `ℝ` or `ℂ`.
3. **Sharp exponent obstructions** `p ≤ r` and `r ≤ q` on `lp (fun _ : ℕ ↦ ℝ) r` (`1 ≤ r < ∞`),
   failure of finite cotype on `lp (fun _ : ℕ ↦ ℝ) ∞`, and concrete `[Nontrivial]` witnesses.
4. **Type-to-dual-cotype duality** transporting Rademacher type `p` (`1 < p < ∞`) on `E` to
   Rademacher cotype `q` (`1/p + 1/q = 1`) on `StrongDual 𝕜 E` with the exact same constant `C`.

## Main declarations

- `TauCeti.HasType.mono_exponent`, `TauCeti.HasCotype.mono_exponent`: monotonicity of Rademacher
  type and cotype in the exponent.
- `TauCeti.HasType.piLp`, `TauCeti.hasType_piLp`, `TauCeti.hasType_lp`: Rademacher type `r`
  (`1 ≤ r ≤ 2`) of finite `PiLp` direct sums and `lp` sequence spaces.
- `TauCeti.hasCotype_piLp`, `TauCeti.hasCotype_lp`: Rademacher cotype `r` (`2 ≤ r < ∞`) of finite
  `PiLp` and `lp` sequence spaces with explicit constant `√(3 * (2 * max 1 ⌈r.toReal / 2⌉₊ - 1))`.
- `TauCeti.HasType.le_of_lp`, `TauCeti.HasCotype.le_of_lp`, `TauCeti.not_hasCotype_lp_top`:
  sharpness of Rademacher type and cotype exponents on `lp (fun _ : ℕ ↦ ℝ) r` and failure of
  finite cotype on `lp (fun _ : ℕ ↦ ℝ) ∞`.
- `TauCeti.hasType_lp_two_real`, `TauCeti.not_hasType_lp_one_two`,
  `TauCeti.not_hasCotype_lp_top_two`: concrete positive and negative `[Nontrivial]` witnesses.
- `TauCeti.HasType.strongDual_hasCotype_of_toReal`, `TauCeti.HasType.strongDual_hasCotype`:
  type-to-dual-cotype duality on `StrongDual 𝕜 E` with unchanged constant `C`.
-/

public section

noncomputable section

open Filter Finset
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### Finite `PiLp` norm and expectation Minkowski helpers -/

private lemma piLp_norm_rpow {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {r : ℝ≥0∞} (hr : 0 < r.toReal) (x : PiLp r G) :
    ‖x‖ ^ r.toReal = ∑ i : ι, ‖x.ofLp i‖ ^ r.toReal := by
  rw [PiLp.norm_eq_sum hr,
    ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma piLp_norm_le_of_exponent_le {ι : Type*} [Fintype ι] {G : ι → Type*}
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
      rw [piLp_norm_rpow hp₁_pos]
      exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
  · have hp₁_top : p₁ ≠ ∞ := ne_top_of_le_ne_top hp₂_top hp₁₂
    have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
    have hp₁₂' : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp₂_top hp₁₂
    have hp₂_pos : 0 < p₂.toReal := hp₁_pos.trans_le hp₁₂'
    set N₁ := ‖WithLp.toLp p₁ x‖
    have hN₁_nn : 0 ≤ N₁ := PiLp.norm_nonneg' _
    have hN₁_pow : ∑ i : ι, ‖x i‖ ^ p₁.toReal = N₁ ^ p₁.toReal :=
      (piLp_norm_rpow hp₁_pos (WithLp.toLp p₁ x)).symm
    have hle_coord (i : ι) : ‖x i‖ ≤ N₁ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hp₁_pos).1
        (hN₁_pow ▸ single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i))
    have hsplit (t : ℝ) (ht : 0 ≤ t) :
        t ^ p₂.toReal = t ^ (p₂.toReal - p₁.toReal) * t ^ p₁.toReal := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hp₂_pos.ne'), sub_add_cancel]
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) hN₁_nn hp₂_pos).1 ?_
    rw [piLp_norm_rpow hp₂_pos]
    calc ∑ i : ι, ‖(WithLp.toLp p₂ x).ofLp i‖ ^ p₂.toReal
        ≤ ∑ i : ι, N₁ ^ (p₂.toReal - p₁.toReal) * ‖x i‖ ^ p₁.toReal := by
          refine sum_le_sum fun i _ ↦ ?_
          change ‖x i‖ ^ p₂.toReal ≤ _
          rw [hsplit _ (norm_nonneg _)]
          gcongr; exact hle_coord i
      _ = N₁ ^ p₂.toReal := by rw [← mul_sum, hN₁_pow, ← hsplit _ hN₁_nn]

private lemma expect_lp_sum_le {α κ : Type*} [Fintype α] [Nonempty α]
    {s : ℝ} (hs : 1 ≤ s) (t : Finset κ) (f : κ → α → ℝ) (hf : ∀ k a, 0 ≤ f k a) :
    (𝔼 a : α, (∑ k ∈ t, f k a) ^ s) ^ (1 / s) ≤ ∑ k ∈ t, (𝔼 a : α, f k a ^ s) ^ (1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  induction t using Finset.cons_induction with
  | empty => simp [Real.zero_rpow hs0.ne', Real.zero_rpow (inv_ne_zero hs0.ne')]
  | cons k₀ t' hk₀ ih =>
    simp_rw [sum_cons]
    have hg_nn (a : α) : 0 ≤ ∑ k ∈ t', f k a := sum_nonneg fun k _ ↦ hf k a
    have hmink := Real.Lp_add_le_of_nonneg (s := (univ : Finset α)) hs
      (fun a _ ↦ hf k₀ a) (fun a _ ↦ hg_nn a)
    have hscale (u : α → ℝ) (hu : ∀ a, 0 ≤ u a) :
        (𝔼 a : α, u a ^ s) ^ (1 / s) =
          (Fintype.card α : ℝ) ^ (-(1 / s)) * (∑ a : α, u a ^ s) ^ (1 / s) := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
        Real.mul_rpow (inv_nonneg.2 hcard.le) (sum_nonneg fun a _ ↦ Real.rpow_nonneg (hu a) _),
        Real.inv_rpow hcard.le, Real.rpow_neg hcard.le]
    calc (𝔼 a : α, (f k₀ a + ∑ k ∈ t', f k a) ^ s) ^ (1 / s)
        ≤ (Fintype.card α : ℝ) ^ (-(1 / s)) *
            ((∑ a : α, f k₀ a ^ s) ^ (1 / s) + (∑ a : α, (∑ k ∈ t', f k a) ^ s) ^ (1 / s)) := by
          rw [hscale _ fun a ↦ add_nonneg (hf k₀ a) (hg_nn a)]
          exact mul_le_mul_of_nonneg_left hmink (by positivity)
      _ ≤ (𝔼 a : α, f k₀ a ^ s) ^ (1 / s) + ∑ k ∈ t', (𝔼 a : α, f k a ^ s) ^ (1 / s) := by
          rw [mul_add, ← hscale _ (hf k₀), ← hscale _ hg_nn]
          exact add_le_add le_rfl ih

/-! ### Exponent monotonicity -/

section TypeCotypeMono

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Monotonicity of Rademacher type in the exponent.** If `1 ≤ p₁ ≤ p₂` and `E` has Rademacher
type `p₂` with constant `C`, then `E` has Rademacher type `p₁` with constant `C`. -/
theorem HasType.mono_exponent {p₁ p₂ : ℝ≥0∞} {C : ℝ≥0} (h : HasType E p₂ C)
    (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) : HasType E p₁ C := by
  rw [hasType_iff] at h ⊢
  exact fun n y ↦ (h n y).trans (mul_le_mul_of_nonneg_left
    (piLp_norm_le_of_exponent_le (zero_lt_one.trans_le hp₁).ne' hp₁₂ y) C.coe_nonneg)

/-- **Monotonicity of Rademacher cotype in the exponent.** If `1 ≤ q₁ ≤ q₂` and `E` has Rademacher
cotype `q₁` with constant `C`, then `E` has Rademacher cotype `q₂` with constant `C`. -/
theorem HasCotype.mono_exponent {q₁ q₂ : ℝ≥0∞} {C : ℝ≥0} (h : HasCotype E q₁ C)
    (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) : HasCotype E q₂ C := by
  rw [hasCotype_iff] at h ⊢
  exact fun n y ↦
    (piLp_norm_le_of_exponent_le (zero_lt_one.trans_le hq₁).ne' hq₁₂ y).trans (h n y)

end TypeCotypeMono

/-! ### Rademacher type and cotype of `PiLp` and `lp` (`thm:blt-type-cotype-pilp`) -/

section PiLpAndLp

/-- **Rademacher type of finite `PiLp` direct sums (`1 ≤ r ≤ 2`).** If every fiber `G k` has
Rademacher type `r` (`1 ≤ r ≤ 2`) with constant `C`, then `PiLp r G` has Rademacher type `r` with
constant `C`. -/
theorem HasType.piLp {κ : Type*} [Fintype κ] {G : κ → Type*}
    [∀ k, SeminormedAddCommGroup (G k)] {r : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ≥0}
    (hr : r ≤ 2) (h : ∀ k, HasType (G k) r C) : HasType (PiLp r G) r C := by
  have hr_ne_zero : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hr
  have hp_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne_zero hr_top
  have hp_le_two : r.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hr
  have hs : 1 ≤ 2 / r.toReal := (one_le_div hp_pos).2 hp_le_two
  rw [hasType_iff]
  intro n y
  refine (Real.rpow_le_rpow_iff (rademacherSecondMoment_nonneg y)
    (mul_nonneg C.coe_nonneg (PiLp.norm_nonneg' _)) hp_pos).1 ?_
  have hnorm_sum_sq (ε : Fin n → ℤˣ) :
      ‖∑ i : Fin n, ε i • y i‖ ^ 2 =
        (∑ k : κ, ‖∑ i : Fin n, ε i • (y i).ofLp k‖ ^ r.toReal) ^ (2 / r.toReal) := by
    have happly (k : κ) : (∑ i : Fin n, ε i • y i).ofLp k = ∑ i : Fin n, ε i • (y i).ofLp k := by
      simp [Units.smul_def]
    calc ‖∑ i : Fin n, ε i • y i‖ ^ 2
        = (‖∑ i : Fin n, ε i • y i‖ ^ r.toReal) ^ (2 / r.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
      _ = (∑ k : κ, ‖∑ i : Fin n, ε i • (y i).ofLp k‖ ^ r.toReal) ^ (2 / r.toReal) := by
          rw [piLp_norm_rpow hp_pos]
          simp_rw [happly]
  have hR_pow : rademacherSecondMoment y ^ r.toReal =
      (𝔼 ε : Fin n → ℤˣ,
        (∑ k : κ, ‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal) ^ (2 / r.toReal)) ^
          (1 / (2 / r.toReal)) := by
    rw [rademacherSecondMoment_def, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (expect_nonneg fun _ _ ↦ sq_nonneg _),
      show (1 / 2 : ℝ) * r.toReal = 1 / (2 / r.toReal) by field_simp [hp_pos.ne']]
    simp_rw [hnorm_sum_sq]
  have hfiber (k : κ) :
      (𝔼 ε : Fin n → ℤˣ, (‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal) ^ (2 / r.toReal)) ^
          (1 / (2 / r.toReal)) = rademacherSecondMoment (fun i ↦ (y i).ofLp k) ^ r.toReal := by
    rw [rademacherSecondMoment_def, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (expect_nonneg fun _ _ ↦ sq_nonneg _),
      show 1 / (2 / r.toReal) = (1 / 2 : ℝ) * r.toReal by field_simp [hp_pos.ne']]
    congr 1
    refine expect_congr rfl fun ε _ ↦ ?_
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
  calc rademacherSecondMoment y ^ r.toReal
      = (𝔼 ε : Fin n → ℤˣ,
          (∑ k : κ, ‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal) ^ (2 / r.toReal)) ^
            (1 / (2 / r.toReal)) := hR_pow
    _ ≤ ∑ k : κ,
          (𝔼 ε : Fin n → ℤˣ, (‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal) ^ (2 / r.toReal)) ^
            (1 / (2 / r.toReal)) :=
        expect_lp_sum_le (α := Fin n → ℤˣ) hs univ
          (fun k ε ↦ ‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal)
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    _ = ∑ k : κ, rademacherSecondMoment (fun i ↦ (y i).ofLp k) ^ r.toReal :=
        sum_congr rfl fun k _ ↦ hfiber k
    _ ≤ ∑ k : κ, ((C : ℝ) * ‖WithLp.toLp r (fun i ↦ (y i).ofLp k)‖) ^ r.toReal :=
        sum_le_sum fun k _ ↦ Real.rpow_le_rpow (rademacherSecondMoment_nonneg _)
          (hasType_iff.1 (h k) n (fun i ↦ (y i).ofLp k)) hp_pos.le
    _ = ((C : ℝ) * ‖WithLp.toLp r y‖) ^ r.toReal := by
        simp_rw [Real.mul_rpow C.coe_nonneg (PiLp.norm_nonneg' _), piLp_norm_rpow hp_pos]
        rw [← mul_sum, sum_comm]

/-- Every finite scalar space `PiLp r (fun _ : κ ↦ 𝕜)` (`1 ≤ r ≤ 2`) over `ℝ` or `ℂ` has
Rademacher type `r` with constant `1`. -/
theorem hasType_piLp {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≤ 2) : HasType (PiLp r (fun _ : κ ↦ 𝕜)) r 1 :=
  HasType.piLp hr fun _ ↦ (hasType_two_of_innerProductSpace 𝕜 𝕜).mono_exponent Fact.out hr

private def lpTruncAddHom {κ : Type*} {G : κ → Type*} [∀ k, NormedAddCommGroup (G k)]
    {r : ℝ≥0∞} (s : Finset κ) : lp G r →+ PiLp r (fun j : s ↦ G j.val) where
  toFun x := WithLp.toLp r (fun j : s ↦ x j.val)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma norm_lpTruncAddHom_rpow {κ : Type*} {G : κ → Type*} [∀ k, NormedAddCommGroup (G k)]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (s : Finset κ) (x : lp G r) :
    ‖lpTruncAddHom s x‖ ^ r.toReal = ∑ k ∈ s, ‖x k‖ ^ r.toReal := by
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  exact (piLp_norm_rpow hr_pos (lpTruncAddHom s x)).trans
    (Finset.sum_attach s fun k ↦ ‖x k‖ ^ r.toReal)

private lemma norm_lpTruncAddHom_le {κ : Type*} {G : κ → Type*} [∀ k, NormedAddCommGroup (G k)]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (s : Finset κ) (x : lp G r) :
    ‖lpTruncAddHom s x‖ ≤ 1 * ‖x‖ := by
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  rw [one_mul]
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr_pos).1 ?_
  rw [norm_lpTruncAddHom_rpow hr]
  exact lp.sum_rpow_le_norm_rpow hr_pos x s

private lemma tendsto_norm_lpTruncAddHom {κ : Type*} {G : κ → Type*}
    [∀ k, NormedAddCommGroup (G k)] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (x : lp G r) :
    Tendsto (fun s : Finset κ ↦ ‖lpTruncAddHom s x‖) atTop (𝓝 ‖x‖) := by
  classical
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have hsum : Tendsto (fun s : Finset κ ↦ ∑ k ∈ s, ‖x k‖ ^ r.toReal)
      atTop (𝓝 (‖x‖ ^ r.toReal)) := by
    rw [lp.norm_rpow_eq_tsum hr_pos]
    exact (lp.memℓp x).summable hr_pos |>.hasSum
  have htend : Tendsto (fun s : Finset κ ↦ ‖lpTruncAddHom s x‖ ^ r.toReal)
      atTop (𝓝 (‖x‖ ^ r.toReal)) :=
    hsum.congr fun s ↦ (norm_lpTruncAddHom_rpow hr s x).symm
  have hcont := (Real.continuousAt_rpow_const (‖x‖ ^ r.toReal) (1 / r.toReal)
    (Or.inr (one_div_nonneg.2 hr_pos.le))).tendsto.comp htend
  have h1 : (‖x‖ ^ r.toReal) ^ (1 / r.toReal) = ‖x‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  refine (h1 ▸ hcont).congr fun s ↦ ?_
  dsimp
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]

/-- Every sequence space `lp (fun _ : κ ↦ 𝕜) r` (`1 ≤ r ≤ 2`) over `ℝ` or `ℂ` (in particular
`lp (fun _ : ℕ ↦ 𝕜) r`) has Rademacher type `r` with constant `1`. -/
theorem hasType_lp {𝕜 κ : Type*} [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 2) :
    HasType (lp (fun _ : κ ↦ 𝕜) r) r 1 := by
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hr
  rw [hasType_iff]
  intro n y
  rw [NNReal.coe_one, one_mul]
  have htrunc (s : Finset κ) :
      rademacherSecondMoment (fun i ↦ lpTruncAddHom s (y i)) ≤ ‖WithLp.toLp r y‖ :=
    (hasType_iff.1 (hasType_piLp (𝕜 := 𝕜) (κ := s) hr) n _).trans
      (by simpa [one_mul] using PiLp.norm_toLp_comp_le (p := r) (norm_lpTruncAddHom_le hr_top s) y)
  have htend_sq : Tendsto
      (fun s : Finset κ ↦ rademacherSecondMoment (fun i ↦ lpTruncAddHom s (y i)) ^ 2)
      atTop (𝓝 (rademacherSecondMoment y ^ 2)) := by
    simp_rw [rademacherSecondMoment_sq, Fintype.expect_eq_sum_div_card]
    refine Tendsto.div_const (tendsto_finsetSum univ fun ε _ ↦ ?_) _
    have hmap (s : Finset κ) :
        ∑ i : Fin n, ε i • lpTruncAddHom s (y i) = lpTruncAddHom s (∑ i : Fin n, ε i • y i) := by
      simp [map_sum, Units.smul_def, map_zsmul]
    simp_rw [hmap]
    exact (tendsto_norm_lpTruncAddHom hr_top (∑ i : Fin n, ε i • y i)).pow 2
  have htend : Tendsto
      (fun s : Finset κ ↦ rademacherSecondMoment (fun i ↦ lpTruncAddHom s (y i)))
      atTop (𝓝 (rademacherSecondMoment y)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
    rw [Real.sqrt_sq (rademacherSecondMoment_nonneg _)] at h
    exact h.congr fun s ↦ Real.sqrt_sq (rademacherSecondMoment_nonneg _)
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

/-- **Rademacher cotype of finite `PiLp` spaces (`2 ≤ r < ∞`).** Over `ℝ` or `ℂ`,
`PiLp r (fun _ : κ ↦ 𝕜)` has Rademacher cotype `r` with constant
`√(3 * (2 * max 1 ⌈r.toReal / 2⌉₊ - 1))`. -/
theorem hasCotype_piLp {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr₂ : 2 ≤ r) (hr_top : r ≠ ∞) :
    HasCotype (PiLp r (fun _ : κ ↦ 𝕜)) r
      (Real.toNNReal √(3 * (2 * (max 1 ⌈r.toReal / 2⌉₊ : ℝ) - 1))) := by
  rw [hasCotype_iff]
  intro n y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hp₂ : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr₂
  have hp_pos : 0 < r.toReal := two_pos.trans_le hp₂
  have hm : 1 ≤ max 1 ⌈r.toReal / 2⌉₊ := le_max_left _ _
  have hp_le_2m : r.toReal ≤ 2 * ((max 1 ⌈r.toReal / 2⌉₊ : ℕ) : ℝ) := by
    have h1 : r.toReal / 2 ≤ (⌈r.toReal / 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈r.toReal / 2⌉₊ : ℝ) ≤ (max 1 ⌈r.toReal / 2⌉₊ : ℕ) :=
      Nat.cast_le.2 (le_max_right _ _)
    linarith
  have hRp : ‖WithLp.toLp r y‖ ≤ √3 * rademacherMomentKhintchine r.toReal y := by
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
      (mul_nonneg (Real.sqrt_nonneg _) (rademacherMoment_nonneg_khintchine _ _)) hp_pos).1 ?_
    have hcoord (k : κ) : ∑ i : Fin n, ‖(y i).ofLp k‖ ^ r.toReal ≤
        (√3) ^ r.toReal * 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal := by
      have h2r := piLp_norm_le_of_exponent_le two_ne_zero hr₂ (fun i ↦ (y i).ofLp k)
      have h1 := one_div_sqrt_three_mul_norm_toLp_two_le_rademacherMoment_one
        (fun i ↦ (y i).ofLp k)
      have hsqrt3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt3, mul_comm] at h1
      have hkhin := h1.trans (mul_le_mul_of_nonneg_left
        (rademacherMoment_mono zero_lt_one (one_le_two.trans hp₂) _) hsqrt3.le)
      have hcomb := Real.rpow_le_rpow (PiLp.norm_nonneg' _) (h2r.trans hkhin) hp_pos.le
      rwa [piLp_norm_rpow hp_pos,
        Real.mul_rpow (Real.sqrt_nonneg _) (rademacherMoment_nonneg_khintchine _ _),
        rademacherMoment_rpow_khintchine hp_pos.ne'] at hcomb
    have hlhs : ‖WithLp.toLp r y‖ ^ r.toReal = ∑ k : κ, ∑ i : Fin n, ‖(y i).ofLp k‖ ^ r.toReal := by
      rw [piLp_norm_rpow hp_pos, sum_comm]
      exact sum_congr rfl fun i _ ↦ piLp_norm_rpow hp_pos (y i)
    have hrhs : (√3 * rademacherMomentKhintchine r.toReal y) ^ r.toReal =
        (√3) ^ r.toReal * ∑ k : κ, 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • (y i).ofLp k‖ ^ r.toReal := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (rademacherMoment_nonneg_khintchine _ _),
        rademacherMoment_rpow_khintchine hp_pos.ne', ← expect_sum_comm]
      congr 1; refine expect_congr rfl fun ε _ ↦ ?_
      have happly (k : κ) : (∑ i : Fin n, ε i • y i).ofLp k = ∑ i : Fin n, ε i • (y i).ofLp k := by
        simp [Units.smul_def]
      rw [piLp_norm_rpow hp_pos]; simp_rw [happly]
    rw [hlhs, hrhs, mul_sum]
    exact sum_le_sum fun k _ ↦ hcoord k
  calc ‖WithLp.toLp r y‖
      ≤ √3 * rademacherMomentKhintchine r.toReal y := hRp
    _ ≤ √3 * rademacherMomentKhintchine (2 * ((max 1 ⌈r.toReal / 2⌉₊ : ℕ) : ℝ)) y :=
        mul_le_mul_of_nonneg_left (rademacherMoment_mono hp_pos hp_le_2m y) (Real.sqrt_nonneg _)
    _ ≤ √3 * (√(2 * ((max 1 ⌈r.toReal / 2⌉₊ : ℕ) : ℝ) - 1) * rademacherSecondMoment y) :=
        mul_le_mul_of_nonneg_left (rademacherMoment_two_mul_le hm y) (Real.sqrt_nonneg _)
    _ = √(3 * (2 * (max 1 ⌈r.toReal / 2⌉₊ : ℝ) - 1)) * rademacherSecondMoment y := by
        rw [← mul_assoc, ← Real.sqrt_mul (by norm_num), Nat.cast_max, Nat.cast_one]

/-- **Rademacher cotype of sequence spaces `lp` (`2 ≤ r < ∞`).** Over `ℝ` or `ℂ`,
`lp (fun _ : κ ↦ 𝕜) r` (in particular `lp (fun _ : ℕ ↦ 𝕜) r`) has Rademacher cotype `r` with
constant `√(3 * (2 * max 1 ⌈r.toReal / 2⌉₊ - 1))`. -/
theorem hasCotype_lp {𝕜 κ : Type*} [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr₂ : 2 ≤ r) (hr_top : r ≠ ∞) :
    HasCotype (lp (fun _ : κ ↦ 𝕜) r) r
      (Real.toNNReal √(3 * (2 * (max 1 ⌈r.toReal / 2⌉₊ : ℝ) - 1))) := by
  have hr_pos : 0 < r.toReal := two_pos.trans_le (by simpa using ENNReal.toReal_mono hr_top hr₂)
  set C : ℝ≥0 := Real.toNNReal √(3 * (2 * (max 1 ⌈r.toReal / 2⌉₊ : ℝ) - 1))
  rw [hasCotype_iff]
  intro n y
  have htrunc (s : Finset κ) :
      ‖WithLp.toLp r (fun i ↦ lpTruncAddHom s (y i))‖ ≤ (C : ℝ) * rademacherSecondMoment y := by
    have hmap_r2 : rademacherSecondMoment (fun i ↦ lpTruncAddHom s (y i)) ≤
        rademacherSecondMoment y := by
      simpa [one_mul] using
        (rademacherSecondMoment_map_le (lpTruncAddHom (G := fun _ : κ ↦ 𝕜) (r := r) s)
          (norm_lpTruncAddHom_le hr_top s) y)
    exact (hasCotype_iff.1 (hasCotype_piLp (𝕜 := 𝕜) (κ := s) hr₂ hr_top) n _).trans
      (mul_le_mul_of_nonneg_left hmap_r2 C.coe_nonneg)
  have htend_rpow : Tendsto
      (fun s : Finset κ ↦ ‖WithLp.toLp r (fun i ↦ lpTruncAddHom s (y i))‖ ^ r.toReal)
      atTop (𝓝 (‖WithLp.toLp r y‖ ^ r.toReal)) := by
    rw [piLp_norm_rpow hr_pos (WithLp.toLp r y)]
    refine (tendsto_finsetSum univ fun i _ ↦
      ((Real.continuousAt_rpow_const ‖y i‖ r.toReal (Or.inr hr_pos.le)).tendsto).comp
        (tendsto_norm_lpTruncAddHom hr_top (y i))).congr fun s ↦ ?_
    exact (piLp_norm_rpow hr_pos (WithLp.toLp r fun i ↦ lpTruncAddHom s (y i))).symm
  have htend : Tendsto
      (fun s : Finset κ ↦ ‖WithLp.toLp r (fun i ↦ lpTruncAddHom s (y i))‖)
      atTop (𝓝 ‖WithLp.toLp r y‖) := by
    have h := ((Real.continuousAt_rpow_const (‖WithLp.toLp r y‖ ^ r.toReal) (1 / r.toReal)
      (Or.inr (one_div_nonneg.2 hr_pos.le))).tendsto).comp htend_rpow
    have h1 : (‖WithLp.toLp r y‖ ^ r.toReal) ^ (1 / r.toReal) = ‖WithLp.toLp r y‖ := by
      rw [← Real.rpow_mul (PiLp.norm_nonneg' _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    refine (h1 ▸ h).congr fun s ↦ ?_
    dsimp
    rw [← Real.rpow_mul (PiLp.norm_nonneg' _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

/-! ### Sharpness obstructions and `[Nontrivial]` witnesses on `lp (fun _ : ℕ ↦ ℝ) r` -/

private lemma rademacherSecondMoment_lp_single_fin {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (n : ℕ) :
    rademacherSecondMoment
        (fun i : Fin (n + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ)) =
      ((n : ℝ) + 1) ^ (r⁻¹).toReal := by
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have hnorm_sum (ε : Fin (n + 1) → ℤˣ) :
      ‖∑ i : Fin (n + 1), ε i • lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ)‖ =
        ((n : ℝ) + 1) ^ (r⁻¹).toReal := by
    set g : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then (ε ⟨k, hk⟩ : ℝ) else 0
    have hsum_eq : ∑ i : Fin (n + 1), ε i • lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ) =
        ∑ k ∈ range (n + 1), lp.single (E := fun _ : ℕ ↦ ℝ) r k (g k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) r k (g k)) (n + 1)]
      refine sum_congr rfl fun i _ ↦ ?_
      have hg : g (i : ℕ) = (ε i : ℝ) := by simp [g]; omega
      rw [hg, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
        ← lp.single_smul (E := fun _ : ℕ ↦ ℝ), smul_eq_mul, mul_one]
    have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) hr_pos g (range (n + 1))
    have hrhs : ∑ k ∈ range (n + 1), ‖g k‖ ^ r.toReal = (n : ℝ) + 1 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖g k‖ ^ r.toReal) (n + 1)]
      have hterm (i : Fin (n + 1)) : ‖g (i : ℕ)‖ ^ r.toReal = 1 := by
        have hg : g (i : ℕ) = (ε i : ℝ) := by simp [g]; omega
        rw [hg]; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      simp_rw [hterm]; simp [Nat.cast_add]
    rw [hsum_eq]; rw [hrhs] at hpow
    rw [ENNReal.toReal_inv, ← one_div, ← hpow, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  rw [rademacherSecondMoment_def]
  simp_rw [hnorm_sum]
  rw [expect_const univ_nonempty, Real.sqrt_sq (by positivity)]

private lemma norm_toLp_lp_single_fin {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] (n : ℕ) :
    ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ))‖ =
      ((n : ℝ) + 1) ^ (p⁻¹).toReal := by
  have hr_pos : 0 < r := zero_lt_one.trans_le (Fact.out : 1 ≤ r)
  have hnorm_i (i : Fin (n + 1)) :
      ‖lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ)‖ = ‖(1 : ℝ)‖ :=
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) hr_pos (i : ℕ) (1 : ℝ)
  have hcongr :
      ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ))‖ =
        ‖WithLp.toLp p (Function.const (Fin (n + 1)) (1 : ℝ))‖ :=
    le_antisymm (PiLp.norm_mono fun i ↦ (hnorm_i i).le) (PiLp.norm_mono fun i ↦ (hnorm_i i).ge)
  rw [hcongr, PiLp.norm_toLp_const', norm_one, mul_one, Fintype.card_fin, one_div]
  norm_cast

/-- **Sharpness of Rademacher type on `lp (fun _ : ℕ ↦ ℝ) r`.** For `1 ≤ r < ∞` and `p ≥ 1`, if
`lp (fun _ : ℕ ↦ ℝ) r` has Rademacher type `p` with constant `C`, then `p ≤ r`. -/
theorem HasType.le_of_lp {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] {C : ℝ≥0}
    (hr : r ≠ ∞) (h : HasType (lp (fun _ : ℕ ↦ ℝ) r) p C) : p ≤ r := by
  have key : (r⁻¹).toReal ≤ (p⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have hn := hasType_iff.1 h (n + 1)
        (fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ))
      rwa [rademacherSecondMoment_lp_single_fin hr n, norm_toLp_lp_single_fin n] at hn
  have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp_inv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hr_inv, ← ENNReal.ofReal_toReal hp_inv]
  exact ENNReal.ofReal_le_ofReal key

/-- **Sharpness of Rademacher cotype on `lp (fun _ : ℕ ↦ ℝ) r`.** For `1 ≤ r < ∞` and `q ≥ 1`, if
`lp (fun _ : ℕ ↦ ℝ) r` has Rademacher cotype `q` with constant `C`, then `r ≤ q`. -/
theorem HasCotype.le_of_lp {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] {C : ℝ≥0}
    (hr : r ≠ ∞) (h : HasCotype (lp (fun _ : ℕ ↦ ℝ) r) q C) : r ≤ q := by
  have key : (q⁻¹).toReal ≤ (r⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have hn := hasCotype_iff.1 h (n + 1)
        (fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) r (i : ℕ) (1 : ℝ))
      rwa [rademacherSecondMoment_lp_single_fin hr n, norm_toLp_lp_single_fin n] at hn
  have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hq_inv : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hq_inv, ← ENNReal.ofReal_toReal hr_inv]
  exact ENNReal.ofReal_le_ofReal key

/-- **Failure of finite Rademacher cotype on `ℓ_∞(ℕ, ℝ)`.** For every finite exponent `q < ∞` with
`1 ≤ q` and every constant `C`, `lp (fun _ : ℕ ↦ ℝ) ∞` does not have Rademacher cotype `q` with
constant `C`. -/
theorem not_hasCotype_lp_top {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (C : ℝ≥0) :
    ¬ HasCotype (lp (fun _ : ℕ ↦ ℝ) ∞) q C := fun h ↦ by
  have hq_inv_pos : 0 < (q⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hq)
      (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne')
  have key : (q⁻¹).toReal ≤ 0 :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      set y : Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) ∞ :=
        fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (i : ℕ) (1 : ℝ)
      have hnorm_sum_le (ε : Fin (n + 1) → ℤˣ) : ‖∑ i : Fin (n + 1), ε i • y i‖ ≤ 1 := by
        refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
        let evalK : lp (fun _ : ℕ ↦ ℝ) ∞ →+ ℝ :=
          { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have happly : (∑ i : Fin (n + 1), ε i • y i) k =
            ∑ i : Fin (n + 1), (ε i : ℝ) * (if (i : ℕ) = k then (1 : ℝ) else 0) := by
          change evalK (∑ i : Fin (n + 1), ε i • y i) = _
          rw [map_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
          change (ε i : ℝ) * (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ (i : ℕ) (1 : ℝ) k) = _
          simp [Pi.single_apply, eq_comm]
        rw [Real.norm_eq_abs, happly]
        by_cases hk : k < n + 1
        · let i₀ : Fin (n + 1) := ⟨k, hk⟩
          have hsingle : (∑ i : Fin (n + 1), (ε i : ℝ) * (if (i : ℕ) = k then (1 : ℝ) else 0)) =
              (ε i₀ : ℝ) := by
            rw [sum_eq_single i₀]
            · simp [i₀]
            · intro j _ hj
              have hne : (j : ℕ) ≠ k := fun hjk ↦ hj (Fin.ext hjk)
              simp [hne]
            · intro hi₀; exact absurd (mem_univ i₀) hi₀
          rw [hsingle]
          rcases Int.units_eq_one_or (ε i₀) with hε | hε <;> simp [hε]
        · have hzero : (∑ i : Fin (n + 1), (ε i : ℝ) * (if (i : ℕ) = k then (1 : ℝ) else 0)) =
              0 :=
            sum_eq_zero fun i _ ↦ by
              have hne : (i : ℕ) ≠ k := fun hik ↦ hk (hik ▸ i.isLt)
              simp [hne]
          rw [hzero, abs_zero]
          exact zero_le_one
      have hR2_le : rademacherSecondMoment y ≤ 1 := by
        rw [rademacherSecondMoment_def]
        refine Real.sqrt_le_one.2 (expect_le univ_nonempty fun ε _ ↦ ?_)
        nlinarith [norm_nonneg (∑ i, ε i • y i), hnorm_sum_le ε]
      have hn := (hasCotype_iff.1 h (n + 1) y).trans
        (mul_le_mul_of_nonneg_left hR2_le C.coe_nonneg)
      rw [norm_toLp_lp_single_fin (r := ∞) n, mul_one] at hn
      simpa using hn
  linarith

/-- Positive `[Nontrivial]` witness: the sequence space `ℓ_2(ℕ, ℝ)` has Rademacher type `2` with
constant `1`. -/
theorem hasType_lp_two_real : HasType (lp (fun _ : ℕ ↦ ℝ) 2) 2 1 :=
  hasType_lp (𝕜 := ℝ) (κ := ℕ) le_rfl

/-- Negative `[Nontrivial]` witness: the sequence space `ℓ_1(ℕ, ℝ)` does not have Rademacher type
`2` for any constant `C`. -/
theorem not_hasType_lp_one_two (C : ℝ≥0) : ¬ HasType (lp (fun _ : ℕ ↦ ℝ) 1) 2 C := fun h ↦ by
  have hle : (2 : ℝ≥0∞) ≤ 1 := h.le_of_lp ENNReal.one_ne_top
  norm_num at hle

/-- Negative `[Nontrivial]` witness: the sequence space `ℓ_∞(ℕ, ℝ)` does not have Rademacher cotype
`2` for any constant `C`. -/
theorem not_hasCotype_lp_top_two (C : ℝ≥0) : ¬ HasCotype (lp (fun _ : ℕ ↦ ℝ) ∞) 2 C :=
  not_hasCotype_lp_top ENNReal.ofNat_ne_top C

end PiLpAndLp

/-! ### Type-to-dual-cotype duality (`thm:blt-type-cotype-duality`) -/

section Duality

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_norm_le_one_and_mul_norm_le_re (f : StrongDual 𝕜 E) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ (1 - δ) * ‖f‖ ≤ RCLike.re (f x) := by
  rcases (norm_nonneg f).eq_or_lt with hf0 | hf_pos
  · exact ⟨0, by simp, by simp [← hf0]⟩
  · have h1δ : 0 < 1 - δ := by linarith
    have hnot : ¬ ∀ z : E, ‖f z‖ ≤ ((1 - δ) * ‖f‖) * ‖z‖ := fun hb ↦ by
      have := f.opNorm_le_bound (mul_nonneg h1δ.le hf_pos.le) hb
      nlinarith
    push Not at hnot
    obtain ⟨z, hz⟩ := hnot
    have hfz_pos : 0 < ‖f z‖ :=
      (mul_nonneg (mul_nonneg h1δ.le hf_pos.le) (norm_nonneg z)).trans_lt hz
    have hz_pos : 0 < ‖z‖ := by
      by_contra! hz0
      have hzn : ‖z‖ = 0 := le_antisymm hz0 (norm_nonneg z)
      have := f.le_opNorm z
      rw [hzn, mul_zero] at this; linarith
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
      rw [hfx, RCLike.ofReal_re, le_div_iff₀ hz_pos]
      exact hz.le

/-- **Type-to-dual-cotype duality (`Real.HolderConjugate` form).** Over `ℝ` or `ℂ`, if `E` has
Rademacher type `p` with constant `C` and `p.toReal` is Hölder conjugate to `q.toReal`, then
`StrongDual 𝕜 E` has Rademacher cotype `q` with the exact same constant `C`. -/
theorem HasType.strongDual_hasCotype_of_toReal {p q : ℝ≥0∞} {C : ℝ≥0}
    (h : HasType E p C) (hpq : p.toReal.HolderConjugate q.toReal) :
    HasCotype (StrongDual 𝕜 E) q C := by
  set p' := p.toReal; set q' := q.toReal
  have hp_pos : 0 < p' := hpq.pos
  have hq_pos : 0 < q' := hpq.symm.pos
  have hq_gt_one : 1 < q' := hpq.symm.lt
  rw [hasCotype_iff]
  intro n f
  set S : ℝ := ∑ i : Fin n, ‖f i‖ ^ q'
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [PiLp.norm_eq_sum hq_pos]
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · change S ^ (1 / q') ≤ _
    rw [← hS0, Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
    exact mul_nonneg C.coe_nonneg (rademacherSecondMoment_nonneg f)
  change S ^ (1 / q') ≤ _
  suffices hδ_all : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * S ^ (1 / q') ≤ (C : ℝ) * rademacherSecondMoment f by
    by_contra! hlt
    set A := S ^ (1 / q')
    set B := (C : ℝ) * rademacherSecondMoment f
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hS_pos _
    have hB_nn : 0 ≤ B := mul_nonneg C.coe_nonneg (rademacherSecondMoment_nonneg f)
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
      dsimp [y]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hx_norm i)
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans_eq
      (by rw [← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj])
  have hsum_re : (1 - δ) * S ≤ ∑ i : Fin n, RCLike.re (f i (y i)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    dsimp [y]
    rw [map_smul, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
      sub_zero]
    have hq1 : ‖f i‖ ^ q' = ‖f i‖ ^ (q' - 1) * ‖f i‖ := by
      conv_lhs => rw [show q' = (q' - 1) + 1 by ring]
      rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]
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
    simp_rw [hexpand, expect_sum_comm, ← expect_mul, expect_units_apply_mul_apply,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have hcs : (𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • f i‖ * ‖∑ j, ε j • y j‖) ≤
      rademacherSecondMoment f * rademacherSecondMoment y := by
    have hsq := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → ℤˣ))
      (fun ε ↦ ‖∑ i, ε i • f i‖) (fun ε ↦ ‖∑ j, ε j • y j‖)
    rw [← rademacherSecondMoment_sq f, ← rademacherSecondMoment_sq y, ← mul_pow] at hsq
    exact (sq_le_sq₀ (expect_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (rademacherSecondMoment_nonneg f) (rademacherSecondMoment_nonneg y))).1 hsq
  have hmain : (1 - δ) * S ≤ (C : ℝ) * rademacherSecondMoment f * S ^ (1 / p') := by
    calc (1 - δ) * S
        ≤ 𝔼 ε : Fin n → ℤˣ, RCLike.re ((∑ i, ε i • f i) (∑ j, ε j • y j)) := horth ▸ hsum_re
      _ ≤ 𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • f i‖ * ‖∑ j, ε j • y j‖ :=
          expect_le_expect fun ε _ ↦ (RCLike.re_le_norm _).trans ((∑ i, ε i • f i).le_opNorm _)
      _ ≤ rademacherSecondMoment f * rademacherSecondMoment y := hcs
      _ ≤ rademacherSecondMoment f * ((C : ℝ) * S ^ (1 / p')) :=
          mul_le_mul_of_nonneg_left
            ((hasType_iff.1 h n y).trans (mul_le_mul_of_nonneg_left hy_norm C.coe_nonneg))
            (rademacherSecondMoment_nonneg f)
      _ = (C : ℝ) * rademacherSecondMoment f * S ^ (1 / p') := by ring
  have hS_split : S = S ^ (1 / q') * S ^ (1 / p') := by
    rw [← Real.rpow_add hS_pos, one_div, one_div, add_comm, hpq.inv_add_inv_eq_one, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hS_pos (1 / p'))
  rwa [mul_assoc, ← hS_split]

/-- **Type-to-dual-cotype duality.** Over `ℝ` or `ℂ`, if `1 < p < ∞`, `q` is Hölder conjugate to
`p` (`[p.HolderConjugate q]`), and `E` has Rademacher type `p` with constant `C`, then its
continuous dual `StrongDual 𝕜 E` has Rademacher cotype `q` with the exact same constant `C`. -/
theorem HasType.strongDual_hasCotype {p q : ℝ≥0∞} [p.HolderConjugate q] {C : ℝ≥0}
    (h : HasType E p C) (hp₁ : 1 < p) (hp_top : p ≠ ∞) :
    HasCotype (StrongDual 𝕜 E) q C :=
  h.strongDual_hasCotype_of_toReal
    (ENNReal.HolderConjugate.toReal ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp₁))

end Duality

end TauCeti

end
