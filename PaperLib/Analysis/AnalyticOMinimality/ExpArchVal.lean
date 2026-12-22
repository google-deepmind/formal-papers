/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpModel

/-!
# Archimedean Valuation, Standard Part, and Value Group for Models of $T_{\mathrm{rexp}}$

Equips the ordered field `Real.RexpCarrier K` of any model `K ⊨ T_rexp` with:
* the Archimedean valuation ring `Real.isFinite`, maximal ideal `Real.isInfinitesimal`,
  unit group `Real.isArchUnit`, and standard-part map `Real.st : RexpCarrier K → ℝ`;
* exponential growth and standard-part lemmas for `Real.expOp` in models of `T_exp`;
* the value group `Real.ValGroup K` (logarithmic magnitude scale: `valPos x ≤ valPos y ↔
  isFinite (x / y)`) as a linearly ordered `ℚ`-vector space, together with `Real.valAbs`,
  the ultrametric inequalities, and the strictly monotone `ℚ`-linear embedding
  `Real.valMap e : ValGroup M →ₗ[ℚ] ValGroup K`.

## Main declarations

* `Real.isFinite`, `Real.isInfinitesimal`, `Real.isArchUnit`, `Real.st`.
* `Real.isArchUnit_expOp_of_isFinite`, `Real.not_isFinite_expOp_div_pow`,
  `Real.isInfinitesimal_expOp_sub_one`, `Real.st_expOp_of_isFinite`.
* `Real.ValGroup`, `Real.valPos`, `Real.valAbs`, `Real.valMap`.
-/

open FirstOrder FirstOrder.Language

namespace Real

/-! ### Section 1: Archimedean Valuation Ring, Infinitesimals, Units, and Standard Part -/

section ArchimedeanValuation

variable {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
  [K ⊨ realExpansionTheory rexpFunctionFamily]

@[expose] public section

/-- `x` is finite (lies in the Archimedean convex hull `O_K` of `ℝ` inside `RexpCarrier K`). -/
def isFinite (x : RexpCarrier K) : Prop :=
  ∃ n : ℕ, |x| ≤ (n : RexpCarrier K)

/-- `x` is infinitesimal (lies in the maximal ideal `𝔪_K` of `O_K`). -/
def isInfinitesimal (x : RexpCarrier K) : Prop :=
  ∀ n : ℕ, 0 < n → |x| < ((n : RexpCarrier K))⁻¹

/-- `x` is an Archimedean valuation unit (`x ∈ O_K^\times`). -/
def isArchUnit (x : RexpCarrier K) : Prop :=
  isFinite x ∧ ¬ isInfinitesimal x

/-- `rexpRealHom K` preserves and reflects `<`. -/
@[simp] lemma rexpRealHom_lt_iff (r s : ℝ) :
    rexpRealHom K r < rexpRealHom K s ↔ r < s :=
  (rexpRealHom_strictMono K).lt_iff_lt

/-- `rexpRealHom K` is injective. -/
lemma rexpRealHom_injective : Function.Injective (rexpRealHom K) :=
  (rexpRealHom_strictMono K).injective

/-- `rexpRealHom K` commutes with `abs`. -/
@[simp] lemma rexpRealHom_abs (r : ℝ) :
    |rexpRealHom K r| = rexpRealHom K |r| := by
  rcases le_total r 0 with hr | hr
  · rw [abs_of_nonpos hr, map_neg, abs_of_nonpos]
    simpa only [map_zero] using (rexpRealHom_le_iff (K := K) r 0).mpr hr
  · rw [abs_of_nonneg hr, abs_of_nonneg]
    simpa only [map_zero] using (rexpRealHom_le_iff (K := K) 0 r).mpr hr

/-- `isFinite` is equivalent to being bounded in absolute value by some real constant. -/
lemma isFinite_iff_exists_real {x : RexpCarrier K} :
    isFinite x ↔ ∃ r : ℝ, |x| ≤ rexpRealHom K r := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℝ), by simpa only [map_natCast] using hn⟩
  · rintro ⟨r, hr⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n, hr.trans ?_⟩
    rw [← map_natCast (rexpRealHom K) n]
    exact (rexpRealHom_le_iff (K := K) r n).mpr hn

/-- `isInfinitesimal` is equivalent to `|x| < rexpRealHom K r` for all positive reals `r`. -/
lemma isInfinitesimal_iff_forall_pos_real {x : RexpCarrier K} :
    isInfinitesimal x ↔ ∀ r : ℝ, 0 < r → |x| < rexpRealHom K r := by
  constructor
  · intro hx r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hpos : 0 < n + 1 := Nat.succ_pos n
    have hlt := hx (n + 1) hpos
    have hcast : (((n + 1 : ℕ) : RexpCarrier K))⁻¹ = rexpRealHom K (1 / ((n : ℝ) + 1)) := by
      rw [one_div, map_inv₀, map_add, map_natCast, map_one, Nat.cast_succ]
    rw [hcast] at hlt
    exact hlt.trans ((rexpRealHom_lt_iff (K := K) _ _).mpr hn)
  · intro hx n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n : RexpCarrier K))⁻¹ = rexpRealHom K ((n : ℝ)⁻¹) := by
      rw [map_inv₀, map_natCast]
    rw [hcast]
    exact hx _ (inv_pos.mpr hn')

/-- Every real constant is finite. -/
@[simp] lemma isFinite_rexpRealHom (r : ℝ) : isFinite (rexpRealHom K r) :=
  isFinite_iff_exists_real.mpr ⟨|r|, by rw [rexpRealHom_abs]⟩

/-- `0` is finite. -/
@[simp] lemma isFinite_zero : isFinite (0 : RexpCarrier K) :=
  ⟨0, by simp⟩

/-- `1` is finite. -/
@[simp] lemma isFinite_one : isFinite (1 : RexpCarrier K) :=
  ⟨1, by simp⟩

/-- `isFinite` is invariant under `abs`. -/
@[simp] lemma isFinite_abs_iff {x : RexpCarrier K} : isFinite |x| ↔ isFinite x := by
  simp [isFinite]

/-- `isFinite` is invariant under negation. -/
@[simp] lemma isFinite_neg_iff {x : RexpCarrier K} : isFinite (-x) ↔ isFinite x := by
  simp [isFinite]

/-- If `|x| ≤ |y|` and `y` is finite, then `x` is finite. -/
lemma isFinite_of_abs_le {x y : RexpCarrier K} (h : |x| ≤ |y|) (hy : isFinite y) :
    isFinite x :=
  let ⟨n, hn⟩ := hy; ⟨n, h.trans hn⟩

/-- If `0 ≤ x ≤ y` and `y` is finite, then `x` is finite. -/
lemma isFinite_of_nonneg_of_le {x y : RexpCarrier K} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : isFinite y) : isFinite x :=
  isFinite_of_abs_le (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]) hy

/-- Sum of two finite elements is finite. -/
lemma isFinite_add {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) :
    isFinite (x + y) := by
  rcases hx with ⟨m, hm⟩; rcases hy with ⟨n, hn⟩
  refine ⟨m + n, (abs_add_le x y).trans ?_⟩
  push_cast
  exact add_le_add hm hn

/-- Difference of two finite elements is finite. -/
lemma isFinite_sub {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) :
    isFinite (x - y) := by
  rw [sub_eq_add_neg]; exact isFinite_add hx (isFinite_neg_iff.mpr hy)

/-- Product of two finite elements is finite. -/
lemma isFinite_mul {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) :
    isFinite (x * y) := by
  rcases hx with ⟨m, hm⟩; rcases hy with ⟨n, hn⟩
  refine ⟨m * n, ?_⟩
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul hm hn (abs_nonneg y) (Nat.cast_nonneg m)

/-- Natural powers of a finite element are finite. -/
lemma isFinite_pow {x : RexpCarrier K} (hx : isFinite x) : ∀ k : ℕ, isFinite (x ^ k)
  | 0 => by simp
  | k + 1 => by rw [pow_succ]; exact isFinite_mul (isFinite_pow hx k) hx

/-- `0` is infinitesimal. -/
@[simp] lemma isInfinitesimal_zero : isInfinitesimal (0 : RexpCarrier K) := fun n hn ↦ by
  rw [abs_zero]
  exact inv_pos.mpr (Nat.cast_pos.mpr hn)

/-- `1` is not infinitesimal. -/
@[simp] lemma not_isInfinitesimal_one : ¬ isInfinitesimal (1 : RexpCarrier K) := fun h ↦ by
  have h1 := h 1 zero_lt_one
  simp at h1

/-- Every infinitesimal element is finite. -/
lemma isInfinitesimal.isFinite {x : RexpCarrier K} (hx : isInfinitesimal x) : isFinite x :=
  ⟨1, (hx 1 zero_lt_one).le.trans (by simp)⟩

/-- `isInfinitesimal` is invariant under `abs`. -/
@[simp] lemma isInfinitesimal_abs_iff {x : RexpCarrier K} :
    isInfinitesimal |x| ↔ isInfinitesimal x := by
  simp [isInfinitesimal]

/-- `isInfinitesimal` is invariant under negation. -/
@[simp] lemma isInfinitesimal_neg_iff {x : RexpCarrier K} :
    isInfinitesimal (-x) ↔ isInfinitesimal x := by
  simp [isInfinitesimal]

/-- If `|x| ≤ |y|` and `y` is infinitesimal, then `x` is infinitesimal. -/
lemma isInfinitesimal_of_abs_le {x y : RexpCarrier K} (h : |x| ≤ |y|)
    (hy : isInfinitesimal y) : isInfinitesimal x :=
  fun n hn ↦ h.trans_lt (hy n hn)

/-- Sum of two infinitesimals is infinitesimal. -/
lemma isInfinitesimal_add {x y : RexpCarrier K}
    (hx : isInfinitesimal x) (hy : isInfinitesimal y) : isInfinitesimal (x + y) := by
  rw [isInfinitesimal_iff_forall_pos_real] at hx hy ⊢
  intro r hr
  have h1 := hx (r / 2) (half_pos hr)
  have h2 := hy (r / 2) (half_pos hr)
  have hsum : rexpRealHom K (r / 2) + rexpRealHom K (r / 2) = rexpRealHom K r := by
    rw [← map_add, add_halves]
  exact (abs_add_le x y).trans_lt (hsum ▸ add_lt_add h1 h2)

/-- Difference of two infinitesimals is infinitesimal. -/
lemma isInfinitesimal_sub {x y : RexpCarrier K}
    (hx : isInfinitesimal x) (hy : isInfinitesimal y) : isInfinitesimal (x - y) := by
  rw [sub_eq_add_neg]; exact isInfinitesimal_add hx (isInfinitesimal_neg_iff.mpr hy)

/-- Product of a finite element and an infinitesimal is infinitesimal. -/
lemma isInfinitesimal_mul_of_isFinite {x y : RexpCarrier K}
    (hx : isFinite x) (hy : isInfinitesimal y) : isInfinitesimal (x * y) := by
  rcases hx with ⟨m, hm⟩
  rw [isInfinitesimal_iff_forall_pos_real] at hy ⊢
  intro r hr
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hy' := hy (r / ((m : ℝ) + 1)) (div_pos hr hm1)
  have hxm : |x| < rexpRealHom K ((m : ℝ) + 1) := by
    rw [map_add, map_natCast, map_one]
    exact lt_of_le_of_lt hm (lt_add_one _)
  rw [abs_mul]
  calc |x| * |y|
      ≤ rexpRealHom K ((m : ℝ) + 1) * |y| :=
        mul_le_mul_of_nonneg_right hxm.le (abs_nonneg y)
    _ < rexpRealHom K ((m : ℝ) + 1) * rexpRealHom K (r / ((m : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hy' (by simpa only [map_zero] using
          (rexpRealHom_lt_iff (K := K) 0 _).mpr hm1)
    _ = rexpRealHom K r := by rw [← map_mul, mul_div_cancel₀ _ hm1.ne']

/-- For `x ≠ 0`, `x⁻¹` is infinitesimal iff `x` is infinite (`¬ isFinite x`). -/
lemma isInfinitesimal_inv_iff {x : RexpCarrier K} (hx : x ≠ 0) :
    isInfinitesimal x⁻¹ ↔ ¬ isFinite x := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  constructor
  · rintro hinv ⟨n, hn⟩
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have hlt := hinv (n + 1) hn1
    rw [abs_inv] at hlt
    have hle : |x| < ((n + 1 : ℕ) : RexpCarrier K) := by
      push_cast; exact lt_of_le_of_lt hn (lt_add_one _)
    have hinv_le : (((n + 1 : ℕ) : RexpCarrier K))⁻¹ < |x|⁻¹ :=
      inv_strictAnti₀ hpos hle
    exact (hinv_le.trans hlt).false
  · intro hinf n hn
    rw [abs_inv]
    have hgt : (n : RexpCarrier K) < |x| := by
      by_contra hle
      exact hinf ⟨n, not_lt.mp hle⟩
    exact inv_strictAnti₀ (Nat.cast_pos.mpr hn) hgt

/-- For `x ≠ 0`, `x⁻¹` is finite iff `x` is not infinitesimal. -/
lemma isFinite_inv_iff {x : RexpCarrier K} (hx : x ≠ 0) :
    isFinite x⁻¹ ↔ ¬ isInfinitesimal x := by
  have h := isInfinitesimal_inv_iff (inv_ne_zero hx)
  rw [inv_inv] at h
  exact (not_iff_comm.mp h.symm).symm

/-- `isArchUnit x` iff `x ≠ 0 ∧ isFinite x ∧ isFinite x⁻¹`. -/
lemma isArchUnit_iff {x : RexpCarrier K} :
    isArchUnit x ↔ x ≠ 0 ∧ isFinite x ∧ isFinite x⁻¹ := by
  constructor
  · rintro ⟨hfin, hninf⟩
    have hx : x ≠ 0 := by rintro rfl; exact hninf isInfinitesimal_zero
    exact ⟨hx, hfin, (isFinite_inv_iff hx).mpr hninf⟩
  · rintro ⟨hx, hfin, hfinv⟩
    exact ⟨hfin, (isFinite_inv_iff hx).mp hfinv⟩

/-- Every Archimedean unit is nonzero. -/
lemma isArchUnit.ne_zero {x : RexpCarrier K} (hx : isArchUnit x) : x ≠ 0 :=
  (isArchUnit_iff.mp hx).1

/-- `1` is an Archimedean unit. -/
@[simp] lemma isArchUnit_one : isArchUnit (1 : RexpCarrier K) :=
  ⟨isFinite_one, not_isInfinitesimal_one⟩

/-- Every nonzero real constant is an Archimedean unit. -/
lemma isArchUnit_rexpRealHom {r : ℝ} (hr : r ≠ 0) : isArchUnit (rexpRealHom K r) := by
  rw [isArchUnit_iff]
  refine ⟨fun h ↦ hr (rexpRealHom_injective (K := K) (h.trans (map_zero (rexpRealHom K)).symm)),
    isFinite_rexpRealHom r, ?_⟩
  rw [← map_inv₀]
  exact isFinite_rexpRealHom r⁻¹

/-- `isArchUnit` is closed under multiplication. -/
lemma isArchUnit_mul {x y : RexpCarrier K} (hx : isArchUnit x) (hy : isArchUnit y) :
    isArchUnit (x * y) := by
  rw [isArchUnit_iff] at hx hy ⊢
  refine ⟨mul_ne_zero hx.1 hy.1, isFinite_mul hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact isFinite_mul hx.2.2 hy.2.2

/-- `isArchUnit` is closed under inversion. -/
lemma isArchUnit_inv_iff {x : RexpCarrier K} : isArchUnit x⁻¹ ↔ isArchUnit x := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; exact h.ne_zero (by simp)
    rw [isArchUnit_iff] at h ⊢
    exact ⟨hx, by simpa only [inv_inv] using h.2.2, h.2.1⟩
  · intro h
    rw [isArchUnit_iff] at h ⊢
    exact ⟨inv_ne_zero h.1, h.2.2, by simpa only [inv_inv] using h.2.1⟩

/-- `isArchUnit` is closed under division. -/
lemma isArchUnit_div {x y : RexpCarrier K} (hx : isArchUnit x) (hy : isArchUnit y) :
    isArchUnit (x / y) := by
  rw [div_eq_mul_inv]
  exact isArchUnit_mul hx (isArchUnit_inv_iff.mpr hy)

/-- `isArchUnit` is invariant under negation. -/
@[simp] lemma isArchUnit_neg_iff {x : RexpCarrier K} : isArchUnit (-x) ↔ isArchUnit x := by
  simp [isArchUnit]

/-- `isArchUnit` is invariant under `abs`. -/
@[simp] lemma isArchUnit_abs_iff {x : RexpCarrier K} : isArchUnit |x| ↔ isArchUnit x := by
  simp [isArchUnit]

/-- A real sandwich `0 < r ≤ |x| ≤ s` forces `isArchUnit x`. -/
lemma isArchUnit_of_between {x : RexpCarrier K} {r s : ℝ} (hr : 0 < r)
    (hlo : rexpRealHom K r ≤ |x|) (hhi : |x| ≤ rexpRealHom K s) : isArchUnit x := by
  refine ⟨isFinite_iff_exists_real.mpr ⟨s, hhi⟩, fun hinf ↦ ?_⟩
  have hlt := (isInfinitesimal_iff_forall_pos_real.mp hinf) r hr
  exact not_lt_of_ge hlo hlt

/-- For `n > 0`, `x ^ n` is an Archimedean unit iff `x` is. -/
lemma isArchUnit_pow_iff {x : RexpCarrier K} {n : ℕ} (hn : 0 < n) :
    isArchUnit (x ^ n) ↔ isArchUnit x := by
  constructor
  · intro hpow
    have hfin : isFinite x := by
      by_contra hinf
      rcases hpow.1 with ⟨M, hM⟩
      have hgt : ((M + 1 : ℕ) : RexpCarrier K) < |x| := by
        by_contra hle; exact hinf ⟨M + 1, not_lt.mp hle⟩
      have h1 : (1 : RexpCarrier K) ≤ |x| :=
        le_trans (by exact_mod_cast Nat.succ_pos M) hgt.le
      have hle : |x| ≤ |x| ^ n := le_self_pow₀ h1 hn.ne'
      rw [← abs_pow] at hle
      have hM' : (M : RexpCarrier K) < ((M + 1 : ℕ) : RexpCarrier K) := by
        push_cast; exact lt_add_one _
      exact (hM'.trans (hgt.trans_le (hle.trans hM))).false
    have hninf : ¬ isInfinitesimal x := by
      intro hinf
      apply hpow.2
      intro k hk
      have h1 : |x| < ((k : RexpCarrier K))⁻¹ := hinf k hk
      have hk1 : ((k : RexpCarrier K))⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (Nat.cast_pos.mpr hk)]
        exact_mod_cast hk
      have hlt1 : |x| < 1 := h1.trans_le hk1
      rw [abs_pow]
      exact (pow_le_of_le_one (abs_nonneg x) hlt1.le hn.ne').trans_lt h1
    exact ⟨hfin, hninf⟩
  · intro hx
    induction n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ m ih =>
      rcases m with _ | m
      · simpa only [Nat.zero_add, pow_one] using hx
      · rw [pow_succ]; exact isArchUnit_mul (ih (Nat.succ_pos m)) hx

/-- Integer powers of an Archimedean unit are Archimedean units. -/
lemma isArchUnit_zpow {x : RexpCarrier K} (hx : isArchUnit x) (z : ℤ) :
    isArchUnit (x ^ z) := by
  cases z with
  | ofNat n =>
    rcases n with _ | n
    · simp
    · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
        (isArchUnit_pow_iff (Nat.succ_pos n)).mpr hx
  | negSucc n =>
    rw [zpow_negSucc, isArchUnit_inv_iff]
    exact (isArchUnit_pow_iff (Nat.succ_pos n)).mpr hx

/-- For `n > 0` and `x > 0`, `nthRootK n x` is an Archimedean unit iff `x` is. -/
lemma isArchUnit_nthRootK_iff {n : ℕ} (hn : 0 < n) {x : RexpCarrier K} (hx : 0 < x) :
    isArchUnit (nthRootK n x) ↔ isArchUnit x := by
  rw [← isArchUnit_pow_iff hn, nthRootK_pow hn hx]

/-- Standard part `st : RexpCarrier K → ℝ` (real shadow of a finite element via a cut). -/
noncomputable def st (x : RexpCarrier K) : ℝ :=
  sSup {r : ℝ | rexpRealHom K r ≤ x}

/-- For a finite element `x`, `x - rexpRealHom K (st x)` is infinitesimal. -/
lemma isInfinitesimal_sub_st {x : RexpCarrier K} (hx : isFinite x) :
    isInfinitesimal (x - rexpRealHom K (st x)) := by
  rcases hx with ⟨N, hN⟩
  have hne : {r : ℝ | rexpRealHom K r ≤ x}.Nonempty := by
    refine ⟨-(N : ℝ), ?_⟩
    change rexpRealHom K (-(N : ℝ)) ≤ x
    rw [map_neg, map_natCast]
    exact (abs_le.mp hN).1
  have hbdd : BddAbove {r : ℝ | rexpRealHom K r ≤ x} := by
    refine ⟨(N : ℝ), fun r hr ↦ ?_⟩
    have hle : rexpRealHom K r ≤ rexpRealHom K (N : ℝ) := by
      rw [map_natCast]; exact hr.trans (abs_le.mp hN).2
    exact (rexpRealHom_le_iff (K := K) r N).mp hle
  rw [isInfinitesimal_iff_forall_pos_real]
  intro ε hε
  have hlo : rexpRealHom K (st x - ε / 2) < x := by
    by_contra hle
    have hle' : x ≤ rexpRealHom K (st x - ε / 2) := not_lt.mp hle
    have hub : st x ≤ st x - ε / 2 := csSup_le hne fun r hr ↦
      (rexpRealHom_le_iff (K := K) r _).mp (hr.trans hle')
    linarith
  have hhi : x ≤ rexpRealHom K (st x + ε / 2) := by
    by_contra hgt
    have hmem : st x + ε / 2 ∈ {r : ℝ | rexpRealHom K r ≤ x} := (not_le.mp hgt).le
    have hle : st x + ε / 2 ≤ st x := le_csSup hbdd hmem
    linarith
  rw [abs_lt]
  have heps : rexpRealHom K (ε / 2) < rexpRealHom K ε :=
    (rexpRealHom_lt_iff (K := K) _ _).mpr (half_lt_self hε)
  rw [map_sub] at hlo
  rw [map_add] at hhi
  constructor
  · linarith
  · linarith

/-- Uniqueness of the standard part: if `x - rexpRealHom K r` is infinitesimal, then `st x = r`. -/
lemma st_eq_of_isInfinitesimal_sub {x : RexpCarrier K} {r : ℝ}
    (h : isInfinitesimal (x - rexpRealHom K r)) : st x = r := by
  have hx : isFinite x := by
    have hadd := isFinite_add h.isFinite (isFinite_rexpRealHom r)
    simpa only [sub_add_cancel] using hadd
  have hdiff : isInfinitesimal (rexpRealHom K (st x - r)) := by
    rw [map_sub]
    have heq : rexpRealHom K (st x) - rexpRealHom K r =
        (x - rexpRealHom K r) - (x - rexpRealHom K (st x)) := by ring
    rw [heq]
    exact isInfinitesimal_sub h (isInfinitesimal_sub_st hx)
  by_contra hne
  have hpos : 0 < |st x - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt := (isInfinitesimal_iff_forall_pos_real.mp hdiff) |st x - r| hpos
  rw [rexpRealHom_abs] at hlt
  exact lt_irrefl _ hlt

/-- Standard part of a real constant is itself. -/
@[simp] lemma st_rexpRealHom (r : ℝ) : st (rexpRealHom K r) = r :=
  st_eq_of_isInfinitesimal_sub (by simp)

/-- Standard part is additive on finite elements. -/
lemma st_add {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) :
    st (x + y) = st x + st y := by
  apply st_eq_of_isInfinitesimal_sub
  rw [map_add]
  have heq : (x + y) - (rexpRealHom K (st x) + rexpRealHom K (st y)) =
      (x - rexpRealHom K (st x)) + (y - rexpRealHom K (st y)) := by ring
  rw [heq]
  exact isInfinitesimal_add (isInfinitesimal_sub_st hx) (isInfinitesimal_sub_st hy)

/-- Standard part is subtractive on finite elements. -/
lemma st_sub {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) :
    st (x - y) = st x - st y := by
  apply st_eq_of_isInfinitesimal_sub
  rw [map_sub]
  have heq : (x - y) - (rexpRealHom K (st x) - rexpRealHom K (st y)) =
      (x - rexpRealHom K (st x)) - (y - rexpRealHom K (st y)) := by ring
  rw [heq]
  exact isInfinitesimal_sub (isInfinitesimal_sub_st hx) (isInfinitesimal_sub_st hy)

/-- Standard part is multiplicative on finite elements. -/
lemma st_mul {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) :
    st (x * y) = st x * st y := by
  apply st_eq_of_isInfinitesimal_sub
  rw [map_mul]
  have heq : x * y - rexpRealHom K (st x) * rexpRealHom K (st y) =
      x * (y - rexpRealHom K (st y)) +
        rexpRealHom K (st y) * (x - rexpRealHom K (st x)) := by ring
  rw [heq]
  exact isInfinitesimal_add (isInfinitesimal_mul_of_isFinite hx (isInfinitesimal_sub_st hy))
    (isInfinitesimal_mul_of_isFinite (isFinite_rexpRealHom _) (isInfinitesimal_sub_st hx))

/-- Standard part is monotone on finite elements. -/
lemma st_mono {x y : RexpCarrier K} (hx : isFinite x) (hy : isFinite y) (hxy : x ≤ y) :
    st x ≤ st y := by
  by_contra hgt
  have hpos : 0 < st x - st y := sub_pos.mpr (not_le.mp hgt)
  have hinf := isInfinitesimal_sub (isInfinitesimal_sub_st hx) (isInfinitesimal_sub_st hy)
  have hlt := (isInfinitesimal_iff_forall_pos_real.mp hinf) ((st x - st y) / 2) (half_pos hpos)
  have hbound : rexpRealHom K (st x - st y) ≤
      (y - rexpRealHom K (st y)) - (x - rexpRealHom K (st x)) := by
    rw [map_sub]; linarith
  have hneg : |(x - rexpRealHom K (st x)) - (y - rexpRealHom K (st y))| ≥
      rexpRealHom K (st x - st y) := by
    rw [abs_sub_comm]
    exact hbound.trans (le_abs_self _)
  have hhalf : rexpRealHom K ((st x - st y) / 2) < rexpRealHom K (st x - st y) :=
    (rexpRealHom_lt_iff (K := K) _ _).mpr (half_lt_self hpos)
  exact not_lt_of_ge hneg (hlt.trans hhalf)

/-- A finite element is an Archimedean unit iff its standard part is nonzero. -/
lemma st_ne_zero_iff {x : RexpCarrier K} (hx : isFinite x) :
    st x ≠ 0 ↔ isArchUnit x := by
  constructor
  · intro hne
    refine ⟨hx, fun hinf ↦ hne ?_⟩
    exact st_eq_of_isInfinitesimal_sub (by simpa only [map_zero, sub_zero] using hinf)
  · intro hu h0
    apply hu.2
    have h := isInfinitesimal_sub_st hx
    simpa only [h0, map_zero, sub_zero] using h

/-- Positive Archimedean units have strictly positive standard part. -/
lemma st_pos_of_isArchUnit_pos {x : RexpCarrier K} (hx : 0 < x) (hu : isArchUnit x) :
    0 < st x := by
  have hge : 0 ≤ st x := by
    rw [← st_rexpRealHom (K := K) 0]
    exact st_mono (isFinite_rexpRealHom 0) hu.1 (by simpa only [map_zero] using hx.le)
  exact lt_of_le_of_ne hge ((st_ne_zero_iff hu.1).mpr hu).symm

/-- `rexpCarrierHom e` preserves and reflects `isFinite`. -/
lemma isFinite_rexpCarrierHom_iff {M : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {x : RexpCarrier M} :
    isFinite (rexpCarrierHom e x) ↔ isFinite x := by
  have habs : |rexpCarrierHom e x| = rexpCarrierHom e |x| := by
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, map_neg, abs_of_nonpos]
      simpa only [map_zero] using (rexpCarrierHom_le_iff e x 0).mpr hx
    · rw [abs_of_nonneg hx, abs_of_nonneg]
      simpa only [map_zero] using (rexpCarrierHom_le_iff e 0 x).mpr hx
  simp only [isFinite, habs]
  refine exists_congr fun n ↦ ?_
  rw [← map_natCast (rexpCarrierHom e) n, rexpCarrierHom_le_iff]

/-- `rexpCarrierHom e` preserves and reflects `isInfinitesimal`. -/
lemma isInfinitesimal_rexpCarrierHom_iff {M : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {x : RexpCarrier M} :
    isInfinitesimal (rexpCarrierHom e x) ↔ isInfinitesimal x := by
  have habs : |rexpCarrierHom e x| = rexpCarrierHom e |x| := by
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, map_neg, abs_of_nonpos]
      simpa only [map_zero] using (rexpCarrierHom_le_iff e x 0).mpr hx
    · rw [abs_of_nonneg hx, abs_of_nonneg]
      simpa only [map_zero] using (rexpCarrierHom_le_iff e 0 x).mpr hx
  simp only [isInfinitesimal, habs]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← map_natCast (rexpCarrierHom e) n, ← map_inv₀ (rexpCarrierHom e)]
  exact (rexpCarrierHom_strictMono e).lt_iff_lt

/-- `rexpCarrierHom e` preserves and reflects `isArchUnit`. -/
lemma isArchUnit_rexpCarrierHom_iff {M : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {x : RexpCarrier M} :
    isArchUnit (rexpCarrierHom e x) ↔ isArchUnit x := by
  rw [isArchUnit, isArchUnit, isFinite_rexpCarrierHom_iff, isInfinitesimal_rexpCarrierHom_iff]

end

end ArchimedeanValuation

/-! ### Section 2: Exponential Growth and Standard Part in Models of `T_exp` -/

section ExpArchimedean

variable {M : Type*} [(realExpansion expFunctionFamily).Structure M]
  [M ⊨ realExpansionTheory expFunctionFamily]

@[expose] public section

/-- `expOp` sends finite elements to Archimedean units. -/
lemma isArchUnit_expOp_of_isFinite {x : RexpCarrier (ExpToRexp M)} (hx : isFinite x) :
    isArchUnit (expOp x) := by
  rcases isFinite_iff_exists_real.mp hx with ⟨r, hr⟩
  have hlo : rexpRealHom (ExpToRexp M) (-r) ≤ x := by
    rw [map_neg]; exact (abs_le.mp hr).1
  have hhi : x ≤ rexpRealHom (ExpToRexp M) r := (abs_le.mp hr).2
  refine isArchUnit_of_between (r := Real.exp (-r)) (s := Real.exp r) (Real.exp_pos (-r)) ?_ ?_
  · rw [abs_of_pos (expOp_pos x), ← expOp_rexpRealHom]
    exact expOp_strictMono.monotone hlo
  · rw [abs_of_pos (expOp_pos x), ← expOp_rexpRealHom]
    exact expOp_strictMono.monotone hhi

/-- If `ε` is infinitesimal, then `expOp ε - 1` is infinitesimal. -/
lemma isInfinitesimal_expOp_sub_one {ε : RexpCarrier (ExpToRexp M)}
    (hε : isInfinitesimal ε) : isInfinitesimal (expOp ε - 1) := by
  have hhalf : |ε| < rexpRealHom (ExpToRexp M) (1 / 2) :=
    (isInfinitesimal_iff_forall_pos_real.mp hε) (1 / 2) (by norm_num)
  have hhalf_val : rexpRealHom (ExpToRexp M) (1 / 2) = (2 : RexpCarrier (ExpToRexp M))⁻¹ := by
    rw [one_div, map_inv₀, map_ofNat]
  rw [hhalf_val] at hhalf
  have h1m : (2 : RexpCarrier (ExpToRexp M))⁻¹ < 1 - ε := by
    have hle := (abs_lt.mp hhalf).2
    linarith
  have h1m_pos : (0 : RexpCarrier (ExpToRexp M)) < 1 - ε :=
    lt_trans (inv_pos.mpr two_pos) h1m
  have hlo : ε ≤ expOp ε - 1 := by linarith [one_add_le_expOp ε]
  have hhi : expOp ε - 1 ≤ ε / (1 - ε) := by
    have hneg : 1 - ε ≤ (expOp ε)⁻¹ := by
      have := one_add_le_expOp (-ε)
      rw [expOp_neg] at this
      linarith
    have hinv : expOp ε ≤ (1 - ε)⁻¹ := by
      have := inv_anti₀ h1m_pos hneg
      simpa only [inv_inv] using this
    have hdiff : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by
      field_simp [h1m_pos.ne']; ring
    linarith
  have hinv_fin : isFinite (1 - ε)⁻¹ := by
    refine ⟨2, ?_⟩
    rw [abs_inv, abs_of_pos h1m_pos]
    have := inv_anti₀ (inv_pos.mpr two_pos) h1m.le
    simpa only [inv_inv, Nat.cast_ofNat] using this
  have hbound : |expOp ε - 1| ≤ |ε| * (1 + |(1 - ε)⁻¹|) := by
    rw [abs_le]
    have h1 : |ε| ≤ |ε| * (1 + |(1 - ε)⁻¹|) :=
      le_mul_of_one_le_right (abs_nonneg ε) (by linarith [abs_nonneg (1 - ε)⁻¹])
    have h2 : |ε / (1 - ε)| ≤ |ε| * (1 + |(1 - ε)⁻¹|) := by
      rw [div_eq_mul_inv, abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
    constructor
    · linarith [neg_abs_le ε]
    · exact hhi.trans ((le_abs_self _).trans h2)
  have hprod : isInfinitesimal (|ε| * (1 + |(1 - ε)⁻¹|)) := by
    rw [mul_comm]
    exact isInfinitesimal_mul_of_isFinite
      (isFinite_add isFinite_one (isFinite_abs_iff.mpr hinv_fin))
      (isInfinitesimal_abs_iff.mpr hε)
  have hnonneg : (0 : RexpCarrier (ExpToRexp M)) ≤ |ε| * (1 + |(1 - ε)⁻¹|) :=
    mul_nonneg (abs_nonneg ε) (by linarith [abs_nonneg (1 - ε)⁻¹])
  exact isInfinitesimal_of_abs_le (by rwa [abs_of_nonneg hnonneg]) hprod

/-- Standard part commutes with `expOp` on finite elements. -/
lemma st_expOp_of_isFinite {x : RexpCarrier (ExpToRexp M)} (hx : isFinite x) :
    st (expOp x) = Real.exp (st x) := by
  apply st_eq_of_isInfinitesimal_sub
  let ε := x - rexpRealHom (ExpToRexp M) (st x)
  have hε : isInfinitesimal ε := isInfinitesimal_sub_st hx
  have heq : expOp x - rexpRealHom (ExpToRexp M) (Real.exp (st x)) =
      rexpRealHom (ExpToRexp M) (Real.exp (st x)) * (expOp ε - 1) := by
    rw [← expOp_rexpRealHom, mul_sub, mul_one, ← expOp_add]
    congr 1; simp [ε]
  rw [heq]
  exact isInfinitesimal_mul_of_isFinite (isFinite_rexpRealHom _)
    (isInfinitesimal_expOp_sub_one hε)

/-- **Super-polynomial growth of `expOp`**: for every positive infinite element `x` and every
`n : ℕ`, `expOp x / x ^ n` is infinite. -/
lemma not_isFinite_expOp_div_pow {x : RexpCarrier (ExpToRexp M)}
    (hx : 0 < x) (hinf : ¬ isFinite x) (n : ℕ) :
    ¬ isFinite (expOp x / x ^ n) := by
  intro hfin
  apply hinf
  have hn1 : (0 : RexpCarrier (ExpToRexp M)) < ((n + 1 : ℕ) : RexpCarrier (ExpToRexp M)) :=
    Nat.cast_pos.mpr (Nat.succ_pos n)
  let y : RexpCarrier (ExpToRexp M) := x / ((n + 1 : ℕ) : RexpCarrier (ExpToRexp M))
  have hy_pos : 0 < y := div_pos hx hn1
  have hy_le : y ≤ expOp y := by linarith [one_add_le_expOp y]
  have hpow_le : y ^ (n + 1) ≤ (expOp y) ^ (n + 1) :=
    pow_le_pow_left₀ hy_pos.le hy_le (n + 1)
  have hexp_pow : ∀ k : ℕ, (expOp y) ^ k = expOp ((k : RexpCarrier (ExpToRexp M)) * y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← expOp_add, Nat.cast_succ, add_mul, one_mul]
  have hexp_x : (expOp y) ^ (n + 1) = expOp x := by
    rw [hexp_pow (n + 1)]
    congr 1
    dsimp only [y]
    exact mul_div_cancel₀ x hn1.ne'
  rw [hexp_x, div_pow, pow_succ] at hpow_le
  have hdiv : x / (((n + 1 : ℕ) : RexpCarrier (ExpToRexp M)) ^ (n + 1)) ≤ expOp x / x ^ n := by
    rw [div_le_div_iff₀ (pow_pos hn1 (n + 1)) (pow_pos hx n)]
    have hmul : x ^ n * x / ((n + 1 : ℕ) : RexpCarrier (ExpToRexp M)) ^ (n + 1) *
        ((n + 1 : ℕ) : RexpCarrier (ExpToRexp M)) ^ (n + 1) = x ^ n * x :=
      div_mul_cancel₀ _ (pow_pos hn1 (n + 1)).ne'
    have h1 := mul_le_mul_of_nonneg_right hpow_le (pow_pos hn1 (n + 1)).le
    rw [hmul] at h1
    linarith
  have hfin_scaled : isFinite (x / (((n + 1 : ℕ) : RexpCarrier (ExpToRexp M)) ^ (n + 1))) :=
    isFinite_of_nonneg_of_le (div_nonneg hx.le (pow_pos hn1 (n + 1)).le) hdiv hfin
  have hc_fin : isFinite (((n + 1 : ℕ) : RexpCarrier (ExpToRexp M)) ^ (n + 1)) := by
    rw [← map_natCast (rexpRealHom (ExpToRexp M)), ← map_pow]
    exact isFinite_rexpRealHom _
  have hmul := isFinite_mul hfin_scaled hc_fin
  rwa [div_mul_cancel₀ _ (pow_pos hn1 (n + 1)).ne'] at hmul

end

end ExpArchimedean

/-! ### Section 3: The Value Group `ValGroup K` as a Linearly Ordered `ℚ`-Vector Space -/

section ValueGroupDef

variable (K : Type*) [(realExpansion rexpFunctionFamily).Structure K]
  [K ⊨ realExpansionTheory rexpFunctionFamily]

@[expose] public section

/-- Setoid on positive elements of `RexpCarrier K` identifying elements with Archimedean-unit
ratio (`x ≈ y ↔ isArchUnit (x / y)`). -/
def valSetoid : Setoid {x : RexpCarrier K // 0 < x} where
  r x y := isArchUnit (x.val / y.val)
  iseqv :=
    { refl := fun x ↦ by rw [div_self x.property.ne']; exact isArchUnit_one
      symm := fun {x y} h ↦ by
        rw [← inv_div]
        exact isArchUnit_inv_iff.mpr h
      trans := fun {x y z} h1 h2 ↦ by
        have h : x.val / z.val = (x.val / y.val) * (y.val / z.val) := by
            field_simp [y.property.ne', z.property.ne']
        rw [h]; exact isArchUnit_mul h1 h2 }

/-- The Archimedean value group `Γ_K = K_{>0} / O_K^\times` (logarithmic magnitude scale:
larger positive elements give larger elements of `ValGroup K`). -/
def ValGroup : Type _ := Quotient (valSetoid K)

/-- Canonical projection `K_{>0} → ValGroup K`. -/
def valPos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    (x : RexpCarrier K) (hx : 0 < x) : ValGroup K :=
  Quotient.mk (valSetoid K) ⟨x, hx⟩

/-- Equality criterion in `ValGroup K`: `valPos x = valPos y ↔ isArchUnit (x / y)`. -/
@[simp] lemma valPos_eq_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x y : RexpCarrier K} (hx : 0 < x) (hy : 0 < y) :
    valPos x hx = valPos y hy ↔ isArchUnit (x / y) :=
  Quotient.eq

end

end ValueGroupDef

section ValueGroupAxioms

variable {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
  [K ⊨ realExpansionTheory rexpFunctionFamily]

private noncomputable def vgZero : ValGroup K := valPos 1 zero_lt_one

private noncomputable def vgAdd : ValGroup K → ValGroup K → ValGroup K :=
  Quotient.lift₂ (fun x y ↦ valPos (x.val * y.val) (mul_pos x.property y.property))
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
    apply Quotient.sound
    change isArchUnit ((x₁.val * y₁.val) / (x₂.val * y₂.val))
    rw [mul_div_mul_comm]
    exact isArchUnit_mul hx hy

private noncomputable def vgNeg : ValGroup K → ValGroup K :=
  Quotient.lift (fun x ↦ valPos x.val⁻¹ (inv_pos.mpr x.property)) fun x₁ x₂ hx ↦ by
    apply Quotient.sound
    change isArchUnit (x₁.val⁻¹ / x₂.val⁻¹)
    rw [inv_div_inv, ← inv_div]
    exact isArchUnit_inv_iff.mpr hx

private def vgLe : ValGroup K → ValGroup K → Prop :=
  Quotient.lift₂ (fun x y ↦ isFinite (x.val / y.val)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    apply propext
    have h1 : x₁.val / y₁.val = (x₁.val / x₂.val) * (x₂.val / y₂.val) * (y₂.val / y₁.val) := by
      field_simp [x₂.property.ne', y₁.property.ne', y₂.property.ne']
    have h2 : x₂.val / y₂.val = (x₂.val / x₁.val) * (x₁.val / y₁.val) * (y₁.val / y₂.val) := by
      field_simp [x₁.property.ne', y₁.property.ne', y₂.property.ne']
    have hy' : isArchUnit (y₂.val / y₁.val) := by
      rw [← inv_div]; exact isArchUnit_inv_iff.mpr hy
    have hx' : isArchUnit (x₂.val / x₁.val) := by
      rw [← inv_div]; exact isArchUnit_inv_iff.mpr hx
    constructor
    · intro hf; rw [h2]; exact isFinite_mul (isFinite_mul hx'.1 hf) hy.1
    · intro hf; rw [h1]; exact isFinite_mul (isFinite_mul hx.1 hf) hy'.1

private def vgLt (a b : ValGroup K) : Prop := vgLe a b ∧ ¬ vgLe b a

private noncomputable def vgQsmul (q : ℚ) : ValGroup K → ValGroup K :=
  Quotient.lift (fun x ↦ valPos (nthRootK q.den (x.val ^ q.num))
      (nthRootK_pos q.pos (zpow_pos x.property q.num))) fun x y hxy ↦ by
    apply Quotient.sound
    change isArchUnit (nthRootK q.den (x.val ^ q.num) / nthRootK q.den (y.val ^ q.num))
    rw [← isArchUnit_pow_iff q.pos, div_pow, nthRootK_pow q.pos (zpow_pos x.property _),
      nthRootK_pow q.pos (zpow_pos y.property _), ← div_zpow]
    exact isArchUnit_zpow hxy q.num

private lemma vg_add_assoc (a b c : ValGroup K) : vgAdd (vgAdd a b) c = vgAdd a (vgAdd b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z ↦ ?_
  change valPos (x.val * y.val * z.val) _ = valPos (x.val * (y.val * z.val)) _
  simp [mul_assoc]

private lemma vg_zero_add (a : ValGroup K) : vgAdd vgZero a = a := by
  refine Quotient.inductionOn a fun x ↦ ?_
  change valPos (1 * x.val) _ = valPos x.val x.property
  simp

private lemma vg_add_comm (a b : ValGroup K) : vgAdd a b = vgAdd b a := by
  refine Quotient.inductionOn₂ a b fun x y ↦ ?_
  change valPos (x.val * y.val) _ = valPos (y.val * x.val) _
  simp [mul_comm]

private lemma vg_neg_add_cancel (a : ValGroup K) : vgAdd (vgNeg a) a = vgZero := by
  refine Quotient.inductionOn a fun x ↦ ?_
  change valPos (x.val⁻¹ * x.val) _ = valPos 1 zero_lt_one
  simp [inv_mul_cancel₀ x.property.ne']

private lemma vg_le_refl (a : ValGroup K) : vgLe a a := by
  refine Quotient.inductionOn a fun x ↦ ?_
  change isFinite (x.val / x.val)
  rw [div_self x.property.ne']; exact isFinite_one

private lemma vg_le_trans (a b c : ValGroup K) (hab : vgLe a b) (hbc : vgLe b c) :
    vgLe a c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 ↦ ?_) hab hbc
  change isFinite (x.val / z.val)
  have h : x.val / z.val = (x.val / y.val) * (y.val / z.val) := by
      field_simp [y.property.ne', z.property.ne']
  rw [h]; exact isFinite_mul h1 h2

private lemma vg_le_antisymm (a b : ValGroup K) (hab : vgLe a b) (hba : vgLe b a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 ↦ ?_) hab hba
  apply Quotient.sound
  change isArchUnit (x.val / y.val)
  rw [isArchUnit_iff]
  exact ⟨div_ne_zero x.property.ne' y.property.ne', h1, by rwa [inv_div]⟩

private lemma vg_le_total (a b : ValGroup K) : vgLe a b ∨ vgLe b a := by
  refine Quotient.inductionOn₂ a b fun x y ↦ ?_
  change isFinite (x.val / y.val) ∨ isFinite (y.val / x.val)
  by_cases h : isFinite (x.val / y.val)
  · exact Or.inl h
  · right
    rw [← inv_div]
    exact ((isInfinitesimal_inv_iff (div_ne_zero x.property.ne' y.property.ne')).mpr h).isFinite

private lemma vg_add_le_add_right (a b : ValGroup K) (hab : vgLe a b) (c : ValGroup K) :
    vgLe (vgAdd a c) (vgAdd b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z h ↦ ?_) hab
  change isFinite ((x.val * z.val) / (y.val * z.val))
  rwa [mul_div_mul_right _ _ z.property.ne']

end ValueGroupAxioms

public section

/-- Underlying `AddCommGroup` structure on `ValGroup K`. -/
@[instance_reducible] noncomputable def ValGroup.addCommGroupInst (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    AddCommGroup (ValGroup K) where
  add := vgAdd
  add_assoc := vg_add_assoc
  zero := vgZero
  zero_add := vg_zero_add
  add_zero a := (vg_add_comm a vgZero).trans (vg_zero_add a)
  nsmul := @nsmulRec _ ⟨vgZero⟩ ⟨vgAdd⟩
  neg := vgNeg
  zsmul := @zsmulRec _ ⟨vgZero⟩ ⟨vgAdd⟩ ⟨vgNeg⟩ (@nsmulRec _ ⟨vgZero⟩ ⟨vgAdd⟩)
  neg_add_cancel := vg_neg_add_cancel
  add_comm := vg_add_comm

/-- Additive commutative group structure on `ValGroup K`. -/
noncomputable instance instAddCommGroupValGroup (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    AddCommGroup (ValGroup K) :=
  ValGroup.addCommGroupInst K

/-- Underlying `LinearOrder` structure on `ValGroup K`. -/
@[instance_reducible] noncomputable def ValGroup.linearOrderInst (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    LinearOrder (ValGroup K) where
  le := vgLe
  lt := vgLt
  le_refl := vg_le_refl
  le_trans := vg_le_trans
  le_antisymm := vg_le_antisymm
  le_total := vg_le_total
  toDecidableLE := Classical.decRel _

/-- Linear order on `ValGroup K`. -/
noncomputable instance instLinearOrderValGroup (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    LinearOrder (ValGroup K) :=
  ValGroup.linearOrderInst K

/-- `ValGroup K` is an ordered additive monoid. -/
instance instIsOrderedAddMonoidValGroup (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    IsOrderedAddMonoid (ValGroup K) where
  add_le_add_left a b hab c := vg_add_le_add_right a b hab c

/-- `valPos 1 = 0`. -/
@[simp] lemma valPos_one {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    valPos (1 : RexpCarrier K) zero_lt_one = 0 := by
  change valPos 1 zero_lt_one = vgZero
  rfl

/-- `valPos (x * y) = valPos x + valPos y`. -/
@[simp] lemma valPos_mul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x y : RexpCarrier K} (hx : 0 < x) (hy : 0 < y) :
    valPos (x * y) (mul_pos hx hy) = valPos x hx + valPos y hy := by
  change valPos (x * y) (mul_pos hx hy) = vgAdd (valPos x hx) (valPos y hy)
  rfl

/-- `valPos x⁻¹ = -valPos x`. -/
@[simp] lemma valPos_inv {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x : RexpCarrier K} (hx : 0 < x) :
    valPos x⁻¹ (inv_pos.mpr hx) = -valPos x hx := by
  change valPos x⁻¹ (inv_pos.mpr hx) = vgNeg (valPos x hx)
  rfl

/-- `valPos (x / y) = valPos x - valPos y`. -/
@[simp] lemma valPos_div {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x y : RexpCarrier K} (hx : 0 < x) (hy : 0 < y) :
    valPos (x / y) (div_pos hx hy) = valPos x hx - valPos y hy := by
  rw [sub_eq_add_neg, ← valPos_inv hy, ← valPos_mul hx (inv_pos.mpr hy)]
  congr 1; exact div_eq_mul_inv x y

/-- Order criterion on `valPos`: `valPos x ≤ valPos y ↔ isFinite (x / y)`. -/
@[simp] lemma valPos_le_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x y : RexpCarrier K} (hx : 0 < x) (hy : 0 < y) :
    valPos x hx ≤ valPos y hy ↔ isFinite (x / y) := by
  change vgLe (valPos x hx) (valPos y hy) ↔ isFinite (x / y)
  rfl

/-- Strict order criterion on `valPos`: `valPos x < valPos y ↔ isInfinitesimal (x / y)`. -/
@[simp] lemma valPos_lt_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x y : RexpCarrier K} (hx : 0 < x) (hy : 0 < y) :
    valPos x hx < valPos y hy ↔ isInfinitesimal (x / y) := by
  rw [lt_iff_not_ge, valPos_le_iff, ← inv_div,
    isFinite_inv_iff (div_ne_zero hx.ne' hy.ne'), not_not]

/-- `n • valPos x hx = valPos (x ^ n)`. -/
lemma nsmul_valPos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x : RexpCarrier K} (hx : 0 < x) :
    ∀ n : ℕ, n • valPos x hx = valPos (x ^ n) (pow_pos hx n)
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul, nsmul_valPos hx n, ← valPos_mul]
    congr 1; rw [pow_succ]

/-- `z • valPos x hx = valPos (x ^ z)`. -/
lemma zsmul_valPos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {x : RexpCarrier K} (hx : 0 < x) (z : ℤ) :
    z • valPos x hx = valPos (x ^ z) (zpow_pos hx z) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, nsmul_valPos hx n]
    congr 1; exact (zpow_natCast x n).symm
  | negSucc n =>
    rw [negSucc_zsmul, nsmul_valPos hx (n + 1), ← valPos_inv]
    congr 1; exact (zpow_negSucc x n).symm

/-- `ValGroup K` is torsion-free (`0 < n → n • a = n • b → a = b`). -/
lemma valGroup_nsmul_injective {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {n : ℕ} (hn : 0 < n) {a b : ValGroup K} (h : n • a = n • b) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy ↦ ?_) h
  change n • valPos x.val x.property = n • valPos y.val y.property at hxy
  rw [nsmul_valPos x.property n, nsmul_valPos y.property n, valPos_eq_iff, ← div_pow,
    isArchUnit_pow_iff hn] at hxy
  exact (valPos_eq_iff x.property y.property).mpr hxy

end

private lemma vg_den_nsmul_qsmul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (q : ℚ) (a : ValGroup K) :
    q.den • vgQsmul q a = q.num • a := by
  refine Quotient.inductionOn a fun x ↦ ?_
  change q.den • valPos (nthRootK q.den (x.val ^ q.num)) _ = q.num • valPos x.val x.property
  rw [nsmul_valPos, zsmul_valPos]
  congr 1
  exact nthRootK_pow q.pos (zpow_pos x.property q.num)

private lemma vg_qsmul_one {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (a : ValGroup K) :
    vgQsmul 1 a = a := by
  have h := vg_den_nsmul_qsmul (1 : ℚ) a
  simpa using h

private lemma vg_qsmul_mul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (p q : ℚ) (a : ValGroup K) :
    vgQsmul (p * q) a = vgQsmul p (vgQsmul q a) := by
  have hD : 0 < (p * q).den * (p.den * q.den) :=
    Nat.mul_pos (p * q).pos (Nat.mul_pos p.pos q.pos)
  apply valGroup_nsmul_injective hD
  have hL : ((p * q).den * (p.den * q.den)) • vgQsmul (p * q) a =
      (((p.den * q.den : ℕ) : ℤ) * (p * q).num) • a := by
    rw [mul_nsmul, vg_den_nsmul_qsmul, ← natCast_zsmul, mul_zsmul]
  have hR : ((p * q).den * (p.den * q.den)) • vgQsmul p (vgQsmul q a) =
      ((((p * q).den : ℕ) : ℤ) * (p.num * q.num)) • a := by
    rw [show (p * q).den * (p.den * q.den) = p.den * (q.den * (p * q).den) by ring,
      mul_nsmul, vg_den_nsmul_qsmul p, ← natCast_zsmul, ← mul_zsmul,
      mul_comm ((q.den * (p * q).den : ℕ) : ℤ) p.num, mul_zsmul, natCast_zsmul,
      mul_nsmul, vg_den_nsmul_qsmul q, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul]
    congr 1; ring
  rw [hL, hR]
  congr 1
  have hrat : ((((p.den * q.den : ℕ) : ℤ) * (p * q).num : ℤ) : ℚ) =
      (((((p * q).den : ℕ) : ℤ) * (p.num * q.num) : ℤ) : ℚ) := by
    have hp := Rat.mul_den_eq_num p
    have hq := Rat.mul_den_eq_num q
    have hpq := Rat.mul_den_eq_num (p * q)
    push_cast
    calc (p.den : ℚ) * (q.den : ℚ) * ((p * q).num : ℚ)
        = (p.den : ℚ) * (q.den : ℚ) * ((p * q) * ((p * q).den : ℚ)) := by rw [hpq]
      _ = ((p * (p.den : ℚ)) * (q * (q.den : ℚ))) * ((p * q).den : ℚ) := by ring
      _ = ((p.num : ℚ) * (q.num : ℚ)) * ((p * q).den : ℚ) := by rw [hp, hq]
      _ = ((p * q).den : ℚ) * ((p.num : ℚ) * (q.num : ℚ)) := by ring
  exact_mod_cast hrat

private lemma vg_qsmul_zero {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (q : ℚ) :
    vgQsmul q (0 : ValGroup K) = 0 := by
  apply valGroup_nsmul_injective q.pos
  rw [vg_den_nsmul_qsmul, smul_zero, smul_zero]

private lemma vg_qsmul_add {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (q : ℚ) (a b : ValGroup K) :
    vgQsmul q (a + b) = vgQsmul q a + vgQsmul q b := by
  apply valGroup_nsmul_injective q.pos
  rw [nsmul_add, vg_den_nsmul_qsmul, vg_den_nsmul_qsmul, vg_den_nsmul_qsmul, smul_add]

private lemma vg_add_qsmul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (p q : ℚ) (a : ValGroup K) :
    vgQsmul (p + q) a = vgQsmul p a + vgQsmul q a := by
  have hD : 0 < (p + q).den * (p.den * q.den) :=
    Nat.mul_pos (p + q).pos (Nat.mul_pos p.pos q.pos)
  apply valGroup_nsmul_injective hD
  have hL : ((p + q).den * (p.den * q.den)) • vgQsmul (p + q) a =
      (((p.den * q.den : ℕ) : ℤ) * (p + q).num) • a := by
    rw [mul_nsmul, vg_den_nsmul_qsmul, ← natCast_zsmul, mul_zsmul]
  have hR1 : ((p + q).den * (p.den * q.den)) • vgQsmul p a =
      ((((p + q).den * q.den : ℕ) : ℤ) * p.num) • a := by
    rw [show (p + q).den * (p.den * q.den) = p.den * ((p + q).den * q.den) by ring,
      mul_nsmul, vg_den_nsmul_qsmul, ← natCast_zsmul, mul_zsmul]
  have hR2 : ((p + q).den * (p.den * q.den)) • vgQsmul q a =
      ((((p + q).den * p.den : ℕ) : ℤ) * q.num) • a := by
    rw [show (p + q).den * (p.den * q.den) = q.den * ((p + q).den * p.den) by ring,
      mul_nsmul, vg_den_nsmul_qsmul, ← natCast_zsmul, mul_zsmul]
  rw [nsmul_add, hL, hR1, hR2, ← add_zsmul]
  congr 1
  have hrat : ((((p.den * q.den : ℕ) : ℤ) * (p + q).num : ℤ) : ℚ) =
      ((((((p + q).den * q.den : ℕ) : ℤ) * p.num +
        (((p + q).den * p.den : ℕ) : ℤ) * q.num) : ℤ) : ℚ) := by
    have hp := Rat.mul_den_eq_num p
    have hq := Rat.mul_den_eq_num q
    have hpq := Rat.mul_den_eq_num (p + q)
    push_cast
    calc (p.den : ℚ) * (q.den : ℚ) * ((p + q).num : ℚ)
        = (p.den : ℚ) * (q.den : ℚ) * ((p + q) * ((p + q).den : ℚ)) := by rw [hpq]
      _ = ((p + q).den : ℚ) * (q.den : ℚ) * (p * (p.den : ℚ)) +
            ((p + q).den : ℚ) * (p.den : ℚ) * (q * (q.den : ℚ)) := by ring
      _ = ((p + q).den : ℚ) * (q.den : ℚ) * (p.num : ℚ) +
            ((p + q).den : ℚ) * (p.den : ℚ) * (q.num : ℚ) := by rw [hp, hq]
  exact_mod_cast hrat

private lemma vg_zero_qsmul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (a : ValGroup K) :
    vgQsmul 0 a = 0 := by
  have h := vg_den_nsmul_qsmul (0 : ℚ) a
  simpa using h

public section

/-- Underlying `Module ℚ` structure on `ValGroup K`. -/
@[instance_reducible] noncomputable def ValGroup.moduleRatInst (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    Module ℚ (ValGroup K) where
  smul := vgQsmul
  one_smul := vg_qsmul_one
  mul_smul := vg_qsmul_mul
  smul_zero := vg_qsmul_zero
  smul_add := vg_qsmul_add
  add_smul := vg_add_qsmul
  zero_smul := vg_zero_qsmul

/-- `ℚ`-vector space structure on `ValGroup K`. -/
noncomputable instance instModuleRatValGroup (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    Module ℚ (ValGroup K) :=
  ValGroup.moduleRatInst K

/-- `q • valPos x = valPos (nthRootK q.den (x ^ q.num))`. -/
lemma qsmul_valPos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    (q : ℚ) {x : RexpCarrier K} (hx : 0 < x) :
    q • valPos x hx =
      valPos (nthRootK q.den (x ^ q.num)) (nthRootK_pos q.pos (zpow_pos hx q.num)) := by
  change vgQsmul q (valPos x hx) = _
  rfl

/-- Clearing denominators for `ℚ`-scalar multiplication on `ValGroup K`. -/
lemma den_nsmul_qsmul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (q : ℚ) (a : ValGroup K) :
    q.den • (q • a) = q.num • a :=
  vg_den_nsmul_qsmul q a

/-- Valuation of an element of `RexpCarrier K` (`0` at `0`, `valPos |x|` for `x ≠ 0`). -/
noncomputable def valAbs {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x : RexpCarrier K) : ValGroup K :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hx ↦ valPos |x| (abs_pos.mpr hx))

/-- `valAbs x = valPos |x|` for `x ≠ 0`. -/
lemma valAbs_of_ne_zero {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) :
    valAbs x = valPos |x| (abs_pos.mpr hx) := by
  unfold valAbs; simp only [hx, ↓reduceDIte]

/-- `valAbs x = valPos x` for `0 < x`. -/
lemma valAbs_of_pos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : 0 < x) :
    valAbs x = valPos x hx := by
  rw [valAbs_of_ne_zero hx.ne']
  congr 1; exact abs_of_pos hx

/-- `valAbs (-x) = valAbs x`. -/
@[simp] lemma valAbs_neg {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x : RexpCarrier K) :
    valAbs (-x) = valAbs x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [valAbs_of_ne_zero (neg_ne_zero.mpr hx), valAbs_of_ne_zero hx]
    congr 1; exact abs_neg x

/-- `valAbs (x * y) = valAbs x + valAbs y` for `x ≠ 0, y ≠ 0`. -/
lemma valAbs_mul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    valAbs (x * y) = valAbs x + valAbs y := by
  rw [valAbs_of_ne_zero (mul_ne_zero hx hy), valAbs_of_ne_zero hx, valAbs_of_ne_zero hy,
    ← valPos_mul]
  congr 1; exact abs_mul x y

/-- `valAbs x⁻¹ = -valAbs x` for `x ≠ 0`. -/
lemma valAbs_inv {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) :
    valAbs x⁻¹ = -valAbs x := by
  rw [valAbs_of_ne_zero (inv_ne_zero hx), valAbs_of_ne_zero hx, ← valPos_inv]
  congr 1; exact abs_inv x

/-- `valAbs (x / y) = valAbs x - valAbs y` for `x ≠ 0, y ≠ 0`. -/
lemma valAbs_div {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    valAbs (x / y) = valAbs x - valAbs y := by
  rw [div_eq_mul_inv, valAbs_mul hx (inv_ne_zero hy), valAbs_inv hy, sub_eq_add_neg]

/-- `valAbs (x ^ n) = n • valAbs x` for `x ≠ 0`. -/
lemma valAbs_pow {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) (n : ℕ) :
    valAbs (x ^ n) = n • valAbs x := by
  rw [valAbs_of_ne_zero (pow_ne_zero n hx), valAbs_of_ne_zero hx, nsmul_valPos]
  congr 1; exact abs_pow x n

/-- `valAbs (x ^ z) = z • valAbs x` for `x ≠ 0`. -/
lemma valAbs_zpow {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) (z : ℤ) :
    valAbs (x ^ z) = z • valAbs x := by
  rw [valAbs_of_ne_zero (zpow_ne_zero z hx), valAbs_of_ne_zero hx, zsmul_valPos]
  congr 1; exact abs_zpow x z

/-- `valAbs (rexpRealHom K r) = 0` for `r ≠ 0`. -/
lemma valAbs_rexpRealHom {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {r : ℝ} (hr : r ≠ 0) :
    valAbs (rexpRealHom K r) = 0 := by
  have hne : rexpRealHom K r ≠ 0 :=
    fun h ↦ hr (rexpRealHom_injective (K := K) (h.trans (map_zero (rexpRealHom K)).symm))
  rw [valAbs_of_ne_zero hne, ← valPos_one, valPos_eq_iff, div_one, isArchUnit_abs_iff]
  exact isArchUnit_rexpRealHom hr

/-- `valAbs x ≤ 0 ↔ isFinite x` for `x ≠ 0`. -/
lemma valAbs_le_zero_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) :
    valAbs x ≤ 0 ↔ isFinite x := by
  rw [valAbs_of_ne_zero hx, ← valPos_one, valPos_le_iff, div_one, isFinite_abs_iff]

/-- `valAbs x < 0 ↔ isInfinitesimal x` for `x ≠ 0`. -/
lemma valAbs_lt_zero_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) :
    valAbs x < 0 ↔ isInfinitesimal x := by
  rw [valAbs_of_ne_zero hx, ← valPos_one, valPos_lt_iff, div_one, isInfinitesimal_abs_iff]

/-- `valAbs x = 0 ↔ isArchUnit x` for `x ≠ 0`. -/
lemma valAbs_eq_zero_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) :
    valAbs x = 0 ↔ isArchUnit x := by
  rw [valAbs_of_ne_zero hx, ← valPos_one, valPos_eq_iff, div_one, isArchUnit_abs_iff]

/-- `0 < valAbs x ↔ ¬ isFinite x` for `x ≠ 0`. -/
lemma valAbs_pos_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x : RexpCarrier K} (hx : x ≠ 0) :
    0 < valAbs x ↔ ¬ isFinite x := by
  rw [lt_iff_not_ge, valAbs_le_zero_iff hx]

/-- Order monotonicity of `valAbs`: `|x| ≤ |y|` implies `valAbs x ≤ valAbs y`. -/
lemma valAbs_le_of_abs_le {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : |x| ≤ |y|) : valAbs x ≤ valAbs y := by
  rw [valAbs_of_ne_zero hx, valAbs_of_ne_zero hy, valPos_le_iff]
  refine ⟨1, ?_⟩
  rw [abs_of_pos (div_pos (abs_pos.mpr hx) (abs_pos.mpr hy)), Nat.cast_one,
    div_le_one (abs_pos.mpr hy)]
  exact h

/-- **Ultrametric inequality**: `valAbs (x + y) ≤ max (valAbs x) (valAbs y)`. -/
lemma valAbs_add_le_max {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    valAbs (x + y) ≤ max (valAbs x) (valAbs y) := by
  rcases le_total |x| |y| with h | h
  · refine le_trans ?_ (le_max_right _ _)
    rw [valAbs_of_ne_zero hxy, valAbs_of_ne_zero hy, valPos_le_iff]
    refine ⟨2, ?_⟩
    rw [abs_of_pos (div_pos (abs_pos.mpr hxy) (abs_pos.mpr hy)), div_le_iff₀ (abs_pos.mpr hy)]
    have := abs_add_le x y
    push_cast; linarith
  · refine le_trans ?_ (le_max_left _ _)
    rw [valAbs_of_ne_zero hxy, valAbs_of_ne_zero hx, valPos_le_iff]
    refine ⟨2, ?_⟩
    rw [abs_of_pos (div_pos (abs_pos.mpr hxy) (abs_pos.mpr hx)), div_le_iff₀ (abs_pos.mpr hx)]
    have := abs_add_le x y
    push_cast; linarith

/-- **Strict ultrametric equality**: if `valAbs y < valAbs x`, then `x + y ≠ 0` and
`valAbs (x + y) = valAbs x`. -/
lemma valAbs_add_eq_left_of_lt {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : valAbs y < valAbs x) :
    x + y ≠ 0 ∧ valAbs (x + y) = valAbs x := by
  rw [valAbs_of_ne_zero hy, valAbs_of_ne_zero hx, valPos_lt_iff] at hlt
  have hinf : isInfinitesimal (y / x) := by
    rw [← isInfinitesimal_abs_iff, abs_div]; exact hlt
  have hhalf : |y / x| < rexpRealHom K (1 / 2) :=
    (isInfinitesimal_iff_forall_pos_real.mp hinf) (1 / 2) (by norm_num)
  have hhalf_val : rexpRealHom K (1 / 2) = (2 : RexpCarrier K)⁻¹ := by
    rw [one_div, map_inv₀, map_ofNat]
  rw [hhalf_val] at hhalf
  have hunit : isArchUnit (1 + y / x) := by
    refine isArchUnit_of_between (r := 1 / 2) (s := 3 / 2) (by norm_num) ?_ ?_
    · rw [hhalf_val]
      have h1 : (2 : RexpCarrier K)⁻¹ ≤ 1 + y / x := by linarith [(abs_lt.mp hhalf).1]
      exact h1.trans (le_abs_self _)
    · have h32 : rexpRealHom K (3 / 2) = (3 : RexpCarrier K) / 2 := by
        rw [map_div₀, map_ofNat, map_ofNat]
      rw [h32]
      have hlo := (abs_lt.mp hhalf).1
      have hhi := (abs_lt.mp hhalf).2
      rw [abs_le]
      constructor <;> linarith
  have hne : x + y ≠ 0 := by
    intro h0
    have hdiv0 : 1 + y / x = 0 := by
      have : x + y = x * (1 + y / x) := by field_simp [hx]
      rw [this] at h0
      exact (mul_eq_zero.mp h0).resolve_left hx
    exact hunit.ne_zero hdiv0
  refine ⟨hne, ?_⟩
  rw [valAbs_of_ne_zero hne, valAbs_of_ne_zero hx, valPos_eq_iff, ← abs_div,
    isArchUnit_abs_iff]
  have heq : (x + y) / x = 1 + y / x := by field_simp [hx]
  rwa [heq]

/-- Strict ultrametric equality for subtraction: `valAbs y < valAbs x → x - y ≠ 0 ∧
valAbs (x - y) = valAbs x`. -/
lemma valAbs_sub_eq_left_of_lt {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : valAbs y < valAbs x) :
    x - y ≠ 0 ∧ valAbs (x - y) = valAbs x := by
  rw [sub_eq_add_neg]
  exact valAbs_add_eq_left_of_lt hx (neg_ne_zero.mpr hy) (by simpa only [valAbs_neg] using hlt)

/-- If `x ≠ 0` and `valAbs (x - y) < valAbs x` (with `x ≠ y`), then `y ≠ 0` and
`valAbs y = valAbs x`. -/
lemma valAbs_eq_of_valAbs_sub_lt {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {x y : RexpCarrier K}
    (hx : x ≠ 0) (hxy : x ≠ y) (hlt : valAbs (x - y) < valAbs x) :
    y ≠ 0 ∧ valAbs y = valAbs x := by
  have h := valAbs_sub_eq_left_of_lt hx (sub_ne_zero.mpr hxy) hlt
  simpa only [sub_sub_cancel] using h

/-- Positive rational scalar multiplication preserves strict order on `ValGroup K`. -/
lemma qsmul_lt_qsmul_of_pos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily]
    {q : ℚ} (hq : 0 < q) {a b : ValGroup K} (hab : a < b) : q • a < q • b := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hlt : q.den • (q • a) < q.den • (q • b) := by
    rw [den_nsmul_qsmul, den_nsmul_qsmul]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum.le
    have hm_pos : 0 < m := by omega
    rw [hm, natCast_zsmul, natCast_zsmul]
    clear hm hnum
    induction m with
    | zero => exact (Nat.lt_irrefl 0 hm_pos).elim
    | succ k ih =>
      rcases k with _ | k
      · simpa only [Nat.zero_add, one_nsmul] using hab
      · rw [succ_nsmul, succ_nsmul]
        exact add_lt_add (ih (Nat.succ_pos k)) hab
  by_contra hge
  have hle : q • b ≤ q • a := not_lt.mp hge
  have hle' : q.den • (q • b) ≤ q.den • (q • a) := nsmul_le_nsmul_right hle q.den
  exact not_lt_of_ge hle' hlt

private noncomputable def valMapFun {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) : ValGroup M → ValGroup K :=
  Quotient.lift
    (fun x ↦ valPos (rexpCarrierHom e x.val)
      (by simpa only [map_zero] using rexpCarrierHom_strictMono e x.property))
    fun x y hxy ↦ by
      apply Quotient.sound
      change isArchUnit (rexpCarrierHom e x.val / rexpCarrierHom e y.val)
      rw [← map_div₀, isArchUnit_rexpCarrierHom_iff]
      exact hxy

/-- **Value-group linear map**: any `L_rexp`-embedding `e : M ↪[L_rexp] K` induces a strictly
monotone `ℚ`-linear map `valMap e : ValGroup M →ₗ[ℚ] ValGroup K`. -/
noncomputable def valMap {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) :
    ValGroup M →ₗ[ℚ] ValGroup K where
  toFun := valMapFun e
  map_add' a b := by
    refine Quotient.inductionOn₂ a b fun x y ↦ ?_
    change valPos (rexpCarrierHom e (x.val * y.val)) _ =
      valPos (rexpCarrierHom e x.val * rexpCarrierHom e y.val) _
    simp only [map_mul]
  map_smul' q a := by
    simp only [RingHom.id_apply]
    apply valGroup_nsmul_injective q.pos
    refine Quotient.inductionOn a fun x ↦ ?_
    have hpos : 0 < rexpCarrierHom e (x.val ^ q.num) := by
      simpa only [map_zero] using rexpCarrierHom_strictMono e (zpow_pos x.property q.num)
    have hL : q.den • valMapFun e (q • valPos x.val x.property) =
        valPos (rexpCarrierHom e (x.val ^ q.num)) hpos := by
      rw [qsmul_valPos]
      change q.den • valPos (rexpCarrierHom e (nthRootK q.den (x.val ^ q.num))) _ = _
      rw [nsmul_valPos]
      congr 1
      rw [← map_pow, nthRootK_pow q.pos (zpow_pos x.property q.num)]
    have hR : q.den • (q • valMapFun e (valPos x.val x.property)) =
        valPos (rexpCarrierHom e (x.val ^ q.num)) hpos := by
      change q.den • (q • valPos (rexpCarrierHom e x.val) _) = _
      rw [den_nsmul_qsmul, zsmul_valPos]
      congr 1
      exact (map_zpow₀ (rexpCarrierHom e) x.val q.num).symm
    exact hL.trans hR.symm

/-- Action of `valMap e` on `valPos`. -/
@[simp] lemma valMap_valPos {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {x : RexpCarrier M} (hx : 0 < x) :
    valMap e (valPos x hx) =
      valPos (rexpCarrierHom e x)
        (by simpa only [map_zero] using rexpCarrierHom_strictMono e hx) := by
  change valMapFun e (valPos x hx) = _
  rfl

/-- Action of `valMap e` on `valAbs`. -/
@[simp] lemma valMap_valAbs {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (x : RexpCarrier M) :
    valMap e (valAbs x) = valAbs (rexpCarrierHom e x) := by
  by_cases hx : x = 0
  · subst hx; simp [valAbs]
  · have hne : rexpCarrierHom e x ≠ 0 :=
      fun h ↦ hx ((rexpCarrierHom_strictMono e).injective (by simpa only [map_zero] using h))
    rw [valAbs_of_ne_zero hx, valAbs_of_ne_zero hne, valMap_valPos]
    congr 1
    rcases le_total x 0 with h | h
    · rw [abs_of_nonpos h, map_neg, abs_of_nonpos]
      simpa only [map_zero] using (rexpCarrierHom_le_iff e x 0).mpr h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      simpa only [map_zero] using (rexpCarrierHom_le_iff e 0 x).mpr h

/-- `valMap e` preserves and reflects `≤`. -/
@[simp] lemma valMap_le_iff {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (a b : ValGroup M) :
    valMap e a ≤ valMap e b ↔ a ≤ b := by
  refine Quotient.inductionOn₂ a b fun x y ↦ ?_
  change valMap e (valPos x.val x.property) ≤ valMap e (valPos y.val y.property) ↔
    valPos x.val x.property ≤ valPos y.val y.property
  rw [valMap_valPos, valMap_valPos, valPos_le_iff, valPos_le_iff, ← map_div₀,
    isFinite_rexpCarrierHom_iff]

/-- `valMap e` is strictly monotone. -/
lemma valMap_strictMono {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) : StrictMono (valMap e) := by
  intro a b hab
  rw [lt_iff_le_not_ge, valMap_le_iff, valMap_le_iff]
  exact lt_iff_le_not_ge.mp hab

/-- `valMap e` is injective. -/
lemma valMap_injective {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) : Function.Injective (valMap e) :=
  (valMap_strictMono e).injective

end

end Real
