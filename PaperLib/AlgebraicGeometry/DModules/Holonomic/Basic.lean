module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Basic
public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Inequality

/-!
# Hilbert–Bernstein Polynomials, Bernstein Multiplicity, and Holonomic Definitions

This module introduces Hilbert–Bernstein polynomials (`WeylAlgebra.HasHilbertBernsteinPoly`),
proves uniqueness and the polynomial-degree Bernstein inequality
`Fintype.card σ ≤ χ.natDegree ≤ 2 * Fintype.card σ` in characteristic zero, and defines the
Bernstein multiplicity (`WeylAlgebra.bernsteinMultiplicity`), holonomic filtrations
(`WeylAlgebra.IsHolonomicFiltration`), and holonomic left `WeylAlgebra K σ`-modules
(`WeylAlgebra.IsHolonomic`).

## Main declarations

- `WeylAlgebra.HasHilbertBernsteinPoly`, `WeylAlgebra.hasHilbertBernsteinPoly_def`,
  `WeylAlgebra.hasHilbertBernsteinPoly_iff`, `WeylAlgebra.HasHilbertBernsteinPoly.unique`:
  Hilbert–Bernstein polynomials attached to `K`-filtrations and their uniqueness.
- `WeylAlgebra.leadingCoeff_pos_of_eventually_nonneg`, `WeylAlgebra.stdGenEval`,
  `WeylAlgebra.stdGenEval_apply`, `WeylAlgebra.range_stdGenEval`: positivity of leading
  coefficients for eventually nonnegative rational polynomials and evaluation of
  `bernsteinFiltration K σ k`-tuples on finite generator families.
- `WeylAlgebra.HasHilbertBernsteinPoly.bernstein_inequality`,
  `WeylAlgebra.HasHilbertBernsteinPoly.natDegree_le_two_mul_card`: Bernstein's polynomial degree
  inequality `card σ ≤ χ.natDegree ≤ 2 * card σ`.
- `WeylAlgebra.bernsteinMultiplicity`, `WeylAlgebra.bernsteinMultiplicity_def`,
  `WeylAlgebra.bernsteinMultiplicity_zero`, `WeylAlgebra.bernsteinMultiplicity_add`,
  `WeylAlgebra.bernsteinMultiplicity_eq_zero_of_natDegree_lt`: Bernstein multiplicity
  `n! * χ.coeff n` and basic algebraic properties.
- `WeylAlgebra.IsHolonomicFiltration`, `WeylAlgebra.isHolonomicFiltration_def`,
  `WeylAlgebra.isHolonomicFiltration_iff`, `WeylAlgebra.IsHolonomic`,
  `WeylAlgebra.isHolonomic_def`, `WeylAlgebra.isHolonomic_iff`: holonomic filtrations and
  holonomic left `WeylAlgebra K σ`-modules.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

/-! ### Hilbert–Bernstein polynomials and Bernstein's polynomial degree inequality -/

section HilbertBernsteinPolyBasic

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

variable (K) in
/-- `HasHilbertBernsteinPoly K Γ χ` states that every step `Γ k` is finite-dimensional over `K` and
`finrank K (Γ k) = χ(k)` in `ℚ` for all sufficiently large `k`. -/
def HasHilbertBernsteinPoly (Γ : ℕ → Submodule K M) (χ : ℚ[X]) : Prop :=
  (∀ k : ℕ, Module.Finite K (Γ k)) ∧
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (Module.finrank K (Γ k) : ℚ) = χ.eval (k : ℚ)

/-- Definitional expansion of `WeylAlgebra.HasHilbertBernsteinPoly`. -/
theorem hasHilbertBernsteinPoly_def (Γ : ℕ → Submodule K M) (χ : ℚ[X]) :
    HasHilbertBernsteinPoly K Γ χ = ((∀ k : ℕ, Module.Finite K (Γ k)) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, (Module.finrank K (Γ k) : ℚ) = χ.eval (k : ℚ)) := by rfl

/-- Characterization of `HasHilbertBernsteinPoly K Γ χ`: every step `Γ k` is finite-dimensional
over `K`, and `finrank K (Γ k) = χ.eval k` in `ℚ` for all sufficiently large `k`. -/
@[grind =]
theorem hasHilbertBernsteinPoly_iff (Γ : ℕ → Submodule K M) (χ : ℚ[X]) :
    HasHilbertBernsteinPoly K Γ χ ↔ (∀ k : ℕ, Module.Finite K (Γ k)) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, (Module.finrank K (Γ k) : ℚ) = χ.eval (k : ℚ) := Iff.rfl

/-- Uniqueness of the Hilbert–Bernstein polynomial `χ ∈ ℚ[X]` attached to `Γ`. -/
theorem HasHilbertBernsteinPoly.unique {Γ : ℕ → Submodule K M} {χ₁ χ₂ : ℚ[X]}
    (h₁ : HasHilbertBernsteinPoly K Γ χ₁) (h₂ : HasHilbertBernsteinPoly K Γ χ₂) : χ₁ = χ₂ := by
  obtain ⟨_, k₁, hk₁⟩ := h₁; obtain ⟨_, k₂, hk₂⟩ := h₂
  refine Polynomial.eq_of_infinite_eval_eq χ₁ χ₂ ?_
  let f : ℕ → ℚ := fun k ↦ ((k + max k₁ k₂ : ℕ) : ℚ)
  have hinj : Function.Injective f := fun a b hab ↦ by
    have := Nat.cast_injective hab; omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨k, rfl⟩
  change χ₁.eval ((k + max k₁ k₂ : ℕ) : ℚ) = χ₂.eval ((k + max k₁ k₂ : ℕ) : ℚ)
  rw [← hk₁ _ ((le_max_left k₁ k₂).trans (Nat.le_add_left _ k)),
    ← hk₂ _ ((le_max_right k₁ k₂).trans (Nat.le_add_left _ k))]

end HilbertBernsteinPolyBasic

section HilbertBernsteinInequality

private lemma exists_nat_bound_of_eval_nonneg (χ : ℚ[X]) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ k : ℕ, χ.eval (k : ℚ) ≤ (C : ℚ) * ((k + 1 : ℕ) : ℚ) ^ χ.natDegree := by
  let S : ℚ := ∑ i ∈ Finset.range (χ.natDegree + 1), |χ.coeff i|
  obtain ⟨C, hC⟩ := exists_nat_gt S
  have hC1 : 1 ≤ C := by
    have hpos : (0 : ℚ) < C := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans_lt hC
    have : 0 < C := by exact_mod_cast hpos
    omega
  refine ⟨C, hC1, fun k ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hk1 : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by norm_cast; omega
  have hk_le : (k : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
  calc
    (∑ i ∈ Finset.range (χ.natDegree + 1), χ.coeff i * (k : ℚ) ^ i)
      ≤ ∑ i ∈ Finset.range (χ.natDegree + 1), |χ.coeff i| * ((k + 1 : ℕ) : ℚ) ^ χ.natDegree :=
      Finset.sum_le_sum fun i hi ↦ by
        have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Nat.cast_nonneg k) _)).trans
          (mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le i).trans (pow_le_pow_right₀ hk1 hi_le))
            (abs_nonneg _))
    _ = S * ((k + 1 : ℕ) : ℚ) ^ χ.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ (C : ℚ) * ((k + 1 : ℕ) : ℚ) ^ χ.natDegree :=
      mul_le_mul_of_nonneg_right hC.le (pow_nonneg (by positivity) _)

private lemma abs_sum_tail_le (χ : ℚ[X]) {k : ℕ} (hk1 : (1 : ℚ) ≤ k) :
    |χ.eval (k : ℚ) - χ.leadingCoeff * (k : ℚ) ^ χ.natDegree| ≤
      (∑ i ∈ Finset.range χ.natDegree, |χ.coeff i|) * (k : ℚ) ^ (χ.natDegree - 1) := by
  have heval : χ.eval (k : ℚ) - χ.leadingCoeff * (k : ℚ) ^ χ.natDegree =
      ∑ i ∈ Finset.range χ.natDegree, χ.coeff i * (k : ℚ) ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff,
      add_sub_cancel_right]
  rw [heval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ χ.natDegree - 1 := by have := Finset.mem_range.mp hi; omega
  rw [abs_mul, abs_of_nonneg (a := (k : ℚ) ^ i) (pow_nonneg (Nat.cast_nonneg k) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 hi_le) (abs_nonneg _)

/-- A nonzero rational polynomial that is nonnegative at all sufficiently large natural numbers
has strictly positive leading coefficient. -/
theorem leadingCoeff_pos_of_eventually_nonneg {χ : ℚ[X]} (hne : χ ≠ 0) {k₀ : ℕ}
    (hnn : ∀ k ≥ k₀, 0 ≤ χ.eval (k : ℚ)) : 0 < χ.leadingCoeff := by
  by_contra hle; push Not at hle
  have hlt : χ.leadingCoeff < 0 := lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hne)
  rcases eq_or_ne χ.natDegree 0 with hd0 | hd_pos
  · have hp := hnn k₀ le_rfl
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C,
      ← show χ.leadingCoeff = χ.coeff 0 from congrArg χ.coeff hd0] at hp; linarith
  · let R : ℚ := ∑ i ∈ Finset.range χ.natDegree, |χ.coeff i|
    obtain ⟨M, hM⟩ := exists_nat_gt ((R + 1) / (-χ.leadingCoeff))
    let k := max (max k₀ 1) M
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (le_max_right k₀ 1).trans (le_max_left _ M)
    have hdom : R + 1 < (-χ.leadingCoeff) * k := by
      rw [mul_comm]
      exact (div_lt_iff₀ (neg_pos.mpr hlt)).mp
        (hM.trans_le (by exact_mod_cast le_max_right (max k₀ 1) M))
    have htail : χ.eval (k : ℚ) - χ.leadingCoeff * (k : ℚ) ^ χ.natDegree ≤
        R * (k : ℚ) ^ (χ.natDegree - 1) := (le_abs_self _).trans (abs_sum_tail_le χ hk1)
    have hp : 0 < (k : ℚ) ^ (χ.natDegree - 1) := pow_pos (by linarith) _
    have hstrict := mul_lt_mul_of_pos_right hdom hp
    rw [add_mul, one_mul, neg_mul, neg_mul, mul_assoc,
      show (k : ℚ) * (k : ℚ) ^ (χ.natDegree - 1) = (k : ℚ) ^ χ.natDegree by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd_pos)]] at hstrict
    have hge := hnn k ((le_max_left k₀ 1).trans (le_max_left _ M))
    linarith

private lemma natDegree_le_of_eventually_le_pow {χ : ℚ[X]} {B : ℚ} {e k₀ : ℕ} (hB : 0 ≤ B)
    (hub : ∀ k ≥ k₀, 0 ≤ χ.eval (k : ℚ) ∧ χ.eval (k : ℚ) ≤ B * (k : ℚ) ^ e) :
    χ.natDegree ≤ e := by
  by_cases hχ0 : χ = 0
  · simp [hχ0]
  have hlead_pos := leadingCoeff_pos_of_eventually_nonneg hχ0 fun k hk ↦ (hub k hk).1
  by_contra hgt; push Not at hgt
  let R : ℚ := ∑ i ∈ Finset.range χ.natDegree, |χ.coeff i|
  obtain ⟨M, hM⟩ := exists_nat_gt ((R + B) / χ.leadingCoeff)
  let k := max (max k₀ 1) M
  have hk0 : k₀ ≤ k := (le_max_left k₀ 1).trans (le_max_left _ M)
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (le_max_right k₀ 1).trans (le_max_left _ M)
  have hdom : R + B < χ.leadingCoeff * k := by
    rw [mul_comm]
    exact (div_lt_iff₀ hlead_pos).mp (hM.trans_le (by exact_mod_cast le_max_right (max k₀ 1) M))
  have htail : -(R * (k : ℚ) ^ (χ.natDegree - 1)) ≤
      χ.eval (k : ℚ) - χ.leadingCoeff * (k : ℚ) ^ χ.natDegree :=
    neg_le_of_abs_le (abs_sum_tail_le χ hk1)
  have hub_d : χ.eval (k : ℚ) ≤ B * (k : ℚ) ^ (χ.natDegree - 1) :=
    (hub k hk0).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by omega)) hB)
  have hstrict := mul_lt_mul_of_pos_right hdom
    (pow_pos (by linarith : (0 : ℚ) < k) (χ.natDegree - 1))
  rw [add_mul, mul_assoc, show (k : ℚ) * (k : ℚ) ^ (χ.natDegree - 1) = (k : ℚ) ^ χ.natDegree by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at hstrict
  linarith

variable {K σ M : Type*} [Field K] [CharZero K] [Fintype σ] [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]

variable (σ) in
omit [CharZero K] [Fintype σ] in
/-- Evaluation `K`-linear map from tuples in `bernsteinFiltration K σ k` onto a `WeylAlgebra K σ`-
module `M` along a finite family of generators `y : ι_idx → M`. -/
noncomputable def stdGenEval {ι_idx : Type*} [Fintype ι_idx] [DecidableEq ι_idx]
    (y : ι_idx → M) (k : ℕ) : (ι_idx → bernsteinFiltration K σ k) →ₗ[K] M :=
  LinearMap.lsum K (fun _ ↦ bernsteinFiltration K σ k) K fun j ↦
    { toFun := fun P ↦ P.val • y j
      map_add' := fun P₁ P₂ ↦ add_smul P₁.val P₂.val (y j)
      map_smul' := fun r P ↦ smul_assoc r P.val (y j) }

variable (σ) in
omit [CharZero K] [Fintype σ] in
/-- Evaluation formula `stdGenEval σ y k P = ∑ j, (P j).1 • y j`. -/
@[simp, grind =]
theorem stdGenEval_apply {ι_idx : Type*} [Fintype ι_idx] [DecidableEq ι_idx]
    (y : ι_idx → M) (k : ℕ) (P : ι_idx → bernsteinFiltration K σ k) :
    stdGenEval σ y k P = ∑ j : ι_idx, (P j).val • y j := by
  simp [stdGenEval]

variable (σ) in
omit [CharZero K] [Fintype σ] in
/-- The range of `stdGenEval σ y k` equals the join of the `bernsteinFiltration K σ k`-orbits of
the generators `y j`. -/
theorem range_stdGenEval {ι_idx : Type*} [Fintype ι_idx] [DecidableEq ι_idx]
    (y : ι_idx → M) (k : ℕ) :
    (⨆ j : ι_idx, (bernsteinFiltration K σ k).map
      ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M (y j)).restrictScalars K)) =
      LinearMap.range (stdGenEval σ y k) := by
  refine le_antisymm (iSup_le fun j ↦ ?_) ?_
  · rintro _ ⟨P, hP, rfl⟩
    let f₀ : ι_idx → bernsteinFiltration K σ k := Pi.single j ⟨P, hP⟩
    refine ⟨f₀, ?_⟩
    rw [stdGenEval_apply, Finset.sum_eq_single j]
    · simp [f₀]
    · intro i _ hij
      rw [show f₀ i = 0 from Pi.single_eq_of_ne hij _, ZeroMemClass.coe_zero, zero_smul]
    · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
  · rintro _ ⟨f, rfl⟩
    rw [stdGenEval_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ⟨(f j).val, (f j).property, rfl⟩

/-- **Bernstein's inequality for Hilbert–Bernstein polynomials**: if `Γ` is a
`bernsteinFiltration K σ`-module filtration with `Γ 0 ≠ ⊥` and Hilbert–Bernstein polynomial `χ`,
then `χ ≠ 0`, `0 < χ.leadingCoeff`, and `Fintype.card σ ≤ χ.natDegree`. -/
theorem HasHilbertBernsteinPoly.bernstein_inequality {Γ : ℕ → Submodule K M}
    {χ : ℚ[X]} (hΓ : IsBernsteinFiltration K σ Γ) (hΓ0 : Γ 0 ≠ ⊥)
    (hχ : HasHilbertBernsteinPoly K Γ χ) :
    χ ≠ 0 ∧ 0 < χ.leadingCoeff ∧ Fintype.card σ ≤ χ.natDegree := by
  obtain ⟨hfin, k₀, hk₀⟩ := hχ
  have hne : χ ≠ 0 := by
    rintro rfl
    have hne0 : Γ k₀ ≠ ⊥ := fun hbot ↦ hΓ0 (le_bot_iff.mp (hbot ▸ hΓ.mono (Nat.zero_le k₀)))
    have : Nontrivial (Γ k₀) := Submodule.nontrivial_iff_ne_bot.mpr hne0
    have hp : 0 < Module.finrank K (Γ k₀) := Module.finrank_pos
    have h0 := hk₀ k₀ le_rfl; rw [Polynomial.eval_zero] at h0
    have : Module.finrank K (Γ k₀) = 0 := by exact_mod_cast h0
    omega
  have hlead := leadingCoeff_pos_of_eventually_nonneg hne fun k hk ↦ by
    rw [← hk₀ k hk]; exact Nat.cast_nonneg _
  obtain ⟨C, _, hC⟩ := exists_nat_bound_of_eval_nonneg χ
  have hbound : ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k + 1) ^ χ.natDegree := fun k hk ↦ by
    have hq : (Module.finrank K (Γ k) : ℚ) ≤ ((C * (k + 1) ^ χ.natDegree : ℕ) : ℚ) := by
      rw [hk₀ k hk]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hC k
    exact_mod_cast hq
  exact ⟨hne, hlead, (bernstein_inequality_growth hΓ hΓ0 hbound).2⟩

/-- Upper bound `χ.natDegree ≤ 2 * card σ` when `Γ` is generated in finite degrees by a finite
family `(v i, deg i)` (`Γ k ≤ ⨆ i, (ℬ_{k - deg i} • v i)` for large `k`). -/
theorem HasHilbertBernsteinPoly.natDegree_le_two_mul_card {Γ : ℕ → Submodule K M}
    {χ : ℚ[X]} (hχ : HasHilbertBernsteinPoly K Γ χ)
    {ι : Type*} [Finite ι] (v : ι → M) (deg : ι → ℕ)
    (hgen : ∃ k₁ : ℕ, ∀ k ≥ k₁,
      Γ k ≤ ⨆ i : ι, (bernsteinFiltration K σ (k - deg i)).map
        (LinearMap.toSpanSingleton (WeylAlgebra K σ) M (v i) |>.restrictScalars K)) :
    χ.natDegree ≤ 2 * Fintype.card σ := by
  cases nonempty_fintype ι
  obtain ⟨hfin, k₀, hk₀⟩ := hχ; obtain ⟨k₁, hk₁⟩ := hgen
  set n := Fintype.card σ
  refine natDegree_le_of_eventually_le_pow
    (B := (Fintype.card ι : ℚ) * ((2 * n + 1 : ℕ) : ℚ) ^ (2 * n))
    (k₀ := max (max k₀ k₁) 1) (by positivity) fun k hk ↦ ?_
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk1_le : k₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_one : 1 ≤ k := (le_max_right _ _).trans hk
  refine ⟨by rw [← hk₀ k hk0]; exact Nat.cast_nonneg _, ?_⟩
  classical
  let L := stdGenEval (K := K) σ v k
  have hle_range : Γ k ≤ LinearMap.range L :=
    (hk₁ k hk1_le).trans <| (iSup_mono fun i ↦
      Submodule.map_mono (bernsteinFiltration_mono (Nat.sub_le k (deg i)))).trans_eq
      (range_stdGenEval σ v k)
  have hchoose_le : (k + 2 * n).choose (2 * n) ≤ (2 * n + 1) ^ (2 * n) * k ^ (2 * n) := by
    have hdesc := Nat.descFactorial_le_pow (k + 2 * n) (2 * n)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      (hdesc.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans_eq (mul_pow _ _ _)))
  have hnat : Module.finrank K (Γ k) ≤ Fintype.card ι * ((2 * n + 1) ^ (2 * n) * k ^ (2 * n)) := by
    have : Module.Finite K (LinearMap.range L) := Module.Finite.range L
    calc
      Module.finrank K (Γ k) ≤ Module.finrank K (LinearMap.range L) :=
        Submodule.finrank_mono hle_range
      _ ≤ Module.finrank K (ι → bernsteinFiltration K σ k) := LinearMap.finrank_range_le L
      _ = Fintype.card ι * (k + 2 * n).choose (2 * n) := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          finrank_bernsteinFiltration_symm]
      _ ≤ Fintype.card ι * ((2 * n + 1) ^ (2 * n) * k ^ (2 * n)) :=
        Nat.mul_le_mul_left _ hchoose_le
  rw [← hk₀ k hk0]
  have hq : (Module.finrank K (Γ k) : ℚ) ≤
      ((Fintype.card ι * ((2 * n + 1) ^ (2 * n) * k ^ (2 * n)) : ℕ) : ℚ) := by exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hq

end HilbertBernsteinInequality

/-! ### Bernstein multiplicity and holonomic `WeylAlgebra K σ`-modules -/

section MultiplicityDefs

/-- The Bernstein multiplicity `e_n(χ) := n! * χ.coeff n ∈ ℚ` of a Hilbert–Bernstein polynomial `χ`
at dimension `n`. -/
def bernsteinMultiplicity (n : ℕ) (χ : ℚ[X]) : ℚ :=
  (n.factorial : ℚ) * χ.coeff n

/-- Definitional expansion of `WeylAlgebra.bernsteinMultiplicity`. -/
theorem bernsteinMultiplicity_def (n : ℕ) (χ : ℚ[X]) :
    bernsteinMultiplicity n χ = (n.factorial : ℚ) * χ.coeff n := by rfl

/-- The Bernstein multiplicity of the zero polynomial is `0`. -/
@[simp, grind =]
theorem bernsteinMultiplicity_zero (n : ℕ) : bernsteinMultiplicity n 0 = 0 := by
  simp [bernsteinMultiplicity]

/-- Additivity of `bernsteinMultiplicity` in the polynomial argument. -/
theorem bernsteinMultiplicity_add (n : ℕ) (χ₁ χ₂ : ℚ[X]) :
    bernsteinMultiplicity n (χ₁ + χ₂) =
      bernsteinMultiplicity n χ₁ + bernsteinMultiplicity n χ₂ := by
  simp [bernsteinMultiplicity, mul_add]

/-- Vanishing of `bernsteinMultiplicity n χ` when `χ.natDegree < n`. -/
theorem bernsteinMultiplicity_eq_zero_of_natDegree_lt {n : ℕ} {χ : ℚ[X]} (h : χ.natDegree < n) :
    bernsteinMultiplicity n χ = 0 := by
  rw [bernsteinMultiplicity_def, Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero]

end MultiplicityDefs

section HolonomicDefs

variable (K σ : Type*) [Field K] [Fintype σ] {M : Type*} [AddCommGroup M] [Module K M]
  [Module (WeylAlgebra K σ) M]

/-- `IsHolonomicFiltration K σ Γ` states that `Γ` is an exhaustive `bernsteinFiltration K σ`-module
filtration with finite-dimensional steps satisfying `finrank K (Γ k) ≤ C * (k + 1) ^ card σ` for
all sufficiently large `k`. -/
def IsHolonomicFiltration (Γ : ℕ → Submodule K M) : Prop :=
  IsBernsteinFiltration K σ Γ ∧
    (⨆ k : ℕ, Γ k) = ⊤ ∧
    (∀ k : ℕ, Module.Finite K (Γ k)) ∧
    ∃ C k₀ : ℕ, ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k + 1) ^ Fintype.card σ

/-- Definitional expansion of `WeylAlgebra.IsHolonomicFiltration`. -/
theorem isHolonomicFiltration_def (Γ : ℕ → Submodule K M) :
    IsHolonomicFiltration K σ Γ =
      (IsBernsteinFiltration K σ Γ ∧ (⨆ k : ℕ, Γ k) = ⊤ ∧ (∀ k : ℕ, Module.Finite K (Γ k)) ∧
        ∃ C k₀ : ℕ, ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k + 1) ^ Fintype.card σ) := by rfl

/-- Characterization of `IsHolonomicFiltration K σ Γ`: `Γ` is an exhaustive
`bernsteinFiltration K σ`-module filtration with finite-dimensional steps satisfying
`finrank K (Γ k) ≤ C * (k + 1) ^ card σ` for all sufficiently large `k`. -/
@[grind =]
theorem isHolonomicFiltration_iff (Γ : ℕ → Submodule K M) :
    IsHolonomicFiltration K σ Γ ↔
      IsBernsteinFiltration K σ Γ ∧ (⨆ k : ℕ, Γ k) = ⊤ ∧ (∀ k : ℕ, Module.Finite K (Γ k)) ∧
        ∃ C k₀ : ℕ, ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k + 1) ^ Fintype.card σ := Iff.rfl

variable (M) in
/-- A left `WeylAlgebra K σ`-module `M` (with compatible `K`-module structure) is *holonomic* if it
admits a holonomic `bernsteinFiltration K σ`-module filtration. -/
def IsHolonomic : Prop :=
  ∃ Γ : ℕ → Submodule K M, IsHolonomicFiltration K σ Γ

variable (M) in
/-- Definitional expansion of `WeylAlgebra.IsHolonomic`. -/
theorem isHolonomic_def :
    IsHolonomic K σ M = ∃ Γ : ℕ → Submodule K M, IsHolonomicFiltration K σ Γ := by rfl

variable (M) in
/-- Characterization of `IsHolonomic K σ M`: `M` admits a holonomic
`bernsteinFiltration K σ`-module filtration. -/
@[grind =]
theorem isHolonomic_iff :
    IsHolonomic K σ M ↔ ∃ Γ : ℕ → Submodule K M, IsHolonomicFiltration K σ Γ := Iff.rfl

end HolonomicDefs

end WeylAlgebra
