/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.QuasiBanachConvexity

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Quasi-Normed Abelian Groups and Group Aoki–Rolewicz Renorming

This module develops quasi-normed Abelian groups without scalar homogeneity assumptions (covering
support-measure quasi-norms `L^0(μ)`, polynomial degree, and exponential-type scales alongside
scalar quasi-normed spaces):

1. **Group quasi-norm predicates**: `NormedSpace.IsQuasiNormedGroupFun` and
   `NormedSpace.IsQuasiNormedGroup` on `[AddCommGroup A]`, with symmetric negation invariance
   `N (-x) = N x`, iterated telescoping inequalities, bridges to `IsQuasiNorm` and
   `NormedAddCommGroup`, and limit uniqueness / Cauchy criteria reusing `QuasiTendsto`,
   `IsQuasiCauchy`, and `IsQuasiComplete`.
2. **Aoki–Rolewicz theorem for quasi-normed Abelian groups**: Frink's dyadic chain inequality and
   the `p`-subadditive renorming `pNormRenorm N p` (`p = aokiRolewiczExponent K`) proved without
   any `[Module 𝕜 A]` assumption, together with `IsQuasiCauchy` and convergence criteria for
   `p`-summable series in sequentially quasi-complete groups.
3. **Concrete witnesses**: the discrete `K = 1` group quasi-norm `x ↦ if x = 0 then 0 else 1` on
   any nontrivial `AddCommGroup` and the non-existence of quasi-norms with `K < 1`.

## Main declarations

* `NormedSpace.IsQuasiNormedGroupFun`, `NormedSpace.IsQuasiNormedGroup`
* `NormedSpace.IsQuasiNorm.isQuasiNormedGroup`,
  `NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup`
* `NormedSpace.IsQuasiNormedGroup.eq_of_quasiTendsto`,
  `NormedSpace.QuasiTendsto.isQuasiCauchy_of_group`
* `NormedSpace.IsQuasiNormedGroupFun.sum_rpow_le_four_mul`,
  `NormedSpace.IsQuasiNormedGroup.norm_sum_rpow_le_four_mul`,
  `NormedSpace.IsQuasiNormedGroupFun.pNormRenorm_le`,
  `NormedSpace.IsQuasiNormedGroupFun.le_pNormRenorm`,
  `NormedSpace.IsQuasiNormedGroupFun.pNormRenorm_add_rpow_le`,
  `NormedSpace.IsQuasiNormedGroupFun.isQuasiNormedGroupFun_pNormRenorm`
* `NormedSpace.IsQuasiNormedGroup.isQuasiCauchy_partialSum_of_summable_rpow`,
  `NormedSpace.IsQuasiNormedGroup.exists_quasiTendsto_partialSum_of_summable_rpow`
* `NormedSpace.isQuasiNormedGroupFun_discrete`,
  `NormedSpace.not_isQuasiNormedGroupFun_zero`

## References

* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Finset Function Set
open scoped Topology

namespace NormedSpace

/-! ### 1. Quasi-normed Abelian group predicates and sequential properties -/

section QuasiNormedGroupFun

variable {A : Type*} [AddCommGroup A]

/-- Predicate asserting that `N : A → ℝ` is a `K`-quasi-norm on the Abelian group `A` (no scalar
homogeneity assumed): `1 ≤ K`, `N` is nonnegative, `N x = 0 ↔ x = 0`, `N (-x) = N x`, and
`N (x + y) ≤ K * (N x + N y)`. -/
def IsQuasiNormedGroupFun (K : ℝ) (N : A → ℝ) : Prop :=
  1 ≤ K ∧ (∀ x : A, 0 ≤ N x) ∧ (∀ x : A, N x = 0 ↔ x = 0) ∧
    (∀ x : A, N (-x) = N x) ∧ (∀ x y : A, N (x + y) ≤ K * (N x + N y))

theorem isQuasiNormedGroupFun_def (K : ℝ) (N : A → ℝ) :
    IsQuasiNormedGroupFun K N =
      (1 ≤ K ∧ (∀ x : A, 0 ≤ N x) ∧ (∀ x : A, N x = 0 ↔ x = 0) ∧
        (∀ x : A, N (-x) = N x) ∧ (∀ x y : A, N (x + y) ≤ K * (N x + N y))) :=
  rfl

@[simp, grind =]
theorem isQuasiNormedGroupFun_iff (K : ℝ) (N : A → ℝ) :
    IsQuasiNormedGroupFun K N ↔
      1 ≤ K ∧ (∀ x : A, 0 ≤ N x) ∧ (∀ x : A, N x = 0 ↔ x = 0) ∧
        (∀ x : A, N (-x) = N x) ∧ (∀ x y : A, N (x + y) ≤ K * (N x + N y)) :=
  Iff.rfl

variable {K : ℝ} {N : A → ℝ}

theorem IsQuasiNormedGroupFun.one_le (h : IsQuasiNormedGroupFun K N) : 1 ≤ K := h.1

theorem IsQuasiNormedGroupFun.pos (h : IsQuasiNormedGroupFun K N) : 0 < K :=
  lt_of_lt_of_le zero_lt_one h.1

theorem IsQuasiNormedGroupFun.nonneg (h : IsQuasiNormedGroupFun K N) (x : A) : 0 ≤ N x :=
  h.2.1 x

theorem IsQuasiNormedGroupFun.eq_zero_iff (h : IsQuasiNormedGroupFun K N) (x : A) :
    N x = 0 ↔ x = 0 :=
  h.2.2.1 x

theorem IsQuasiNormedGroupFun.map_zero (h : IsQuasiNormedGroupFun K N) : N 0 = 0 :=
  (h.eq_zero_iff 0).mpr rfl

theorem IsQuasiNormedGroupFun.neg (h : IsQuasiNormedGroupFun K N) (x : A) : N (-x) = N x :=
  h.2.2.2.1 x

theorem IsQuasiNormedGroupFun.sub_rev (h : IsQuasiNormedGroupFun K N) (x y : A) :
    N (x - y) = N (y - x) := by
  rw [← neg_sub y x, h.neg]

theorem IsQuasiNormedGroupFun.add_le (h : IsQuasiNormedGroupFun K N) (x y : A) :
    N (x + y) ≤ K * (N x + N y) :=
  h.2.2.2.2 x y

theorem IsQuasiNormedGroupFun.sub_le (h : IsQuasiNormedGroupFun K N) (x y : A) :
    N (x - y) ≤ K * (N x + N y) := by
  rw [sub_eq_add_neg]; simpa only [h.neg] using h.add_le x (-y)

theorem IsQuasiNormedGroupFun.pos_iff (h : IsQuasiNormedGroupFun K N) (x : A) :
    0 < N x ↔ x ≠ 0 :=
  ⟨fun hp hx ↦ (hx ▸ hp).ne' h.map_zero,
    fun hx ↦ lt_of_le_of_ne (h.nonneg x) (Ne.symm (mt (h.eq_zero_iff x).mp hx))⟩

/-- Monotonicity of `IsQuasiNormedGroupFun` in the quasi-triangle modulus `K`. -/
theorem IsQuasiNormedGroupFun.mono_const (h : IsQuasiNormedGroupFun K N) {K' : ℝ}
    (hK : K ≤ K') : IsQuasiNormedGroupFun K' N :=
  ⟨h.one_le.trans hK, h.nonneg, h.eq_zero_iff, h.neg, fun x y ↦
    (h.add_le x y).trans (mul_le_mul_of_nonneg_right hK (add_nonneg (h.nonneg x) (h.nonneg y)))⟩

end QuasiNormedGroupFun

section QuasiNormedGroup

variable (A : Type*) [AddCommGroup A] [Norm A]

/-- Predicate asserting that `‖·‖` on the Abelian group `A` is a `K`-quasi-norm
(`IsQuasiNormedGroupFun K norm`). -/
def IsQuasiNormedGroup (K : ℝ) : Prop := IsQuasiNormedGroupFun K (norm : A → ℝ)

theorem isQuasiNormedGroup_def (K : ℝ) :
    IsQuasiNormedGroup A K = IsQuasiNormedGroupFun K (norm : A → ℝ) :=
  rfl

@[simp, grind =]
theorem isQuasiNormedGroup_iff (K : ℝ) :
    IsQuasiNormedGroup A K ↔
      1 ≤ K ∧ (∀ x : A, 0 ≤ ‖x‖) ∧ (∀ x : A, ‖x‖ = 0 ↔ x = 0) ∧
        (∀ x : A, ‖-x‖ = ‖x‖) ∧ (∀ x y : A, ‖x + y‖ ≤ K * (‖x‖ + ‖y‖)) :=
  Iff.rfl

variable {A} {K : ℝ}

theorem IsQuasiNormedGroup.one_le (h : IsQuasiNormedGroup A K) : 1 ≤ K := h.1

theorem IsQuasiNormedGroup.pos (h : IsQuasiNormedGroup A K) : 0 < K :=
  IsQuasiNormedGroupFun.pos h

theorem IsQuasiNormedGroup.norm_nonneg (h : IsQuasiNormedGroup A K) (x : A) : 0 ≤ ‖x‖ :=
  h.nonneg x

theorem IsQuasiNormedGroup.norm_eq_zero (h : IsQuasiNormedGroup A K) (x : A) :
    ‖x‖ = 0 ↔ x = 0 :=
  h.eq_zero_iff x

theorem IsQuasiNormedGroup.norm_zero (h : IsQuasiNormedGroup A K) : ‖(0 : A)‖ = 0 :=
  h.map_zero

theorem IsQuasiNormedGroup.norm_neg (h : IsQuasiNormedGroup A K) (x : A) : ‖-x‖ = ‖x‖ :=
  h.neg x

theorem IsQuasiNormedGroup.norm_sub_rev (h : IsQuasiNormedGroup A K) (x y : A) :
    ‖x - y‖ = ‖y - x‖ :=
  h.sub_rev x y

theorem IsQuasiNormedGroup.norm_add_le (h : IsQuasiNormedGroup A K) (x y : A) :
    ‖x + y‖ ≤ K * (‖x‖ + ‖y‖) :=
  h.add_le x y

theorem IsQuasiNormedGroup.norm_sub_le (h : IsQuasiNormedGroup A K) (x y : A) :
    ‖x - y‖ ≤ K * (‖x‖ + ‖y‖) :=
  h.sub_le x y

theorem IsQuasiNormedGroup.norm_sub_le_sub_add_sub (h : IsQuasiNormedGroup A K) (x y z : A) :
    ‖x - z‖ ≤ K * (‖x - y‖ + ‖y - z‖) := by
  rw [show x - z = (x - y) + (y - z) by abel]; exact h.norm_add_le _ _

theorem IsQuasiNormedGroup.mono_const (h : IsQuasiNormedGroup A K) {K' : ℝ} (hK : K ≤ K') :
    IsQuasiNormedGroup A K' :=
  IsQuasiNormedGroupFun.mono_const h hK

/-- Every `IsQuasiNorm 𝕜 A K` is a quasi-normed Abelian group with the same modulus `K`. -/
theorem IsQuasiNorm.isQuasiNormedGroup {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 A]
    (h : IsQuasiNorm 𝕜 A K) : IsQuasiNormedGroup A K :=
  ⟨h.one_le, h.norm_nonneg, h.norm_eq_zero, h.norm_neg, h.norm_add_le⟩

/-- Every `NormedAddCommGroup` is a `1`-quasi-normed Abelian group. -/
theorem IsQuasiNormedGroup.ofNormedAddCommGroup (B : Type*) [NormedAddCommGroup B] :
    IsQuasiNormedGroup B 1 :=
  ⟨le_rfl, _root_.norm_nonneg, fun x ↦ _root_.norm_eq_zero, _root_.norm_neg, fun x y ↦ by
    simpa only [one_mul] using _root_.norm_add_le x y⟩

/-- Iterated quasi-triangle inequality with remainder in a quasi-normed Abelian group. -/
theorem IsQuasiNormedGroup.norm_sub_le_sum_add (h : IsQuasiNormedGroup A K) (u : ℕ → A)
    (p : A) (n m : ℕ) :
    ‖u n - p‖ ≤
      (∑ j ∈ Finset.range m, K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖) +
        K ^ m * ‖u (n + m) - p‖ := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hK0 : 0 ≤ K := h.pos.le
    calc ‖u n - p‖
        ≤ K * (‖u n - u (n + 1)‖ + ‖u (n + 1) - p‖) := h.norm_sub_le_sub_add_sub _ _ _
      _ ≤ K * (‖u n - u (n + 1)‖ + ((∑ j ∈ Finset.range m,
            K ^ (j + 1) * ‖u (n + 1 + j) - u (n + 1 + j + 1)‖) +
            K ^ m * ‖u (n + 1 + m) - p‖)) := by gcongr; exact ih (n + 1)
      _ = (∑ j ∈ Finset.range (m + 1), K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖) +
            K ^ (m + 1) * ‖u (n + (m + 1)) - p‖ := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.sum_range_succ']
          have hsum : ∑ j ∈ Finset.range m,
              K * (K ^ (j + 1) * ‖u (n + 1 + j) - u (n + 1 + j + 1)‖) =
              ∑ j ∈ Finset.range m,
                K ^ (j + 1 + 1) * ‖u (n + (j + 1)) - u (n + (j + 1) + 1)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show n + 1 + j = n + (j + 1) by omega]; ring
          rw [hsum, show n + 1 + m = n + (m + 1) by omega, add_zero, pow_one]; ring

/-- Iterated telescoping bound in a quasi-normed Abelian group. -/
theorem IsQuasiNormedGroup.norm_sub_le_sum (h : IsQuasiNormedGroup A K) (u : ℕ → A)
    (n m : ℕ) :
    ‖u n - u (n + m)‖ ≤
      ∑ j ∈ Finset.range m, K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖ := by
  simpa only [sub_self, h.norm_zero, mul_zero, add_zero] using
    h.norm_sub_le_sum_add u (u (n + m)) n m

/-- Uniqueness of `QuasiTendsto` limits in a quasi-normed Abelian group. -/
theorem IsQuasiNormedGroup.eq_of_quasiTendsto (h : IsQuasiNormedGroup A K) {u : ℕ → A}
    {l₁ l₂ : A} (h₁ : QuasiTendsto u l₁) (h₂ : QuasiTendsto u l₂) : l₁ = l₂ := by
  have hzero : ‖l₁ - l₂‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (h.norm_nonneg _)
    rw [zero_add]
    have hδ : 0 < ε / (2 * K) := div_pos hε (mul_pos two_pos h.pos)
    obtain ⟨N₁, hN₁⟩ := (quasiTendsto_iff_forall_lt h.norm_nonneg).mp h₁ _ hδ
    obtain ⟨N₂, hN₂⟩ := (quasiTendsto_iff_forall_lt h.norm_nonneg).mp h₂ _ hδ
    set N := max N₁ N₂
    calc ‖l₁ - l₂‖ ≤ K * (‖l₁ - u N‖ + ‖u N - l₂‖) := h.norm_sub_le_sub_add_sub l₁ (u N) l₂
      _ = K * (‖u N - l₁‖ + ‖u N - l₂‖) := by rw [h.norm_sub_rev l₁ (u N)]
      _ ≤ K * (ε / (2 * K) + ε / (2 * K)) := mul_le_mul_of_nonneg_left
          (add_le_add (hN₁ N (le_max_left _ _)).le (hN₂ N (le_max_right _ _)).le) h.pos.le
      _ = ε := by field_simp [h.pos.ne']; ring
  exact sub_eq_zero.mp ((h.norm_eq_zero (l₁ - l₂)).mp hzero)

/-- Every quasi-convergent sequence in a quasi-normed Abelian group is quasi-Cauchy. -/
theorem QuasiTendsto.isQuasiCauchy_of_group {u : ℕ → A} {l : A} (hu : QuasiTendsto u l)
    (h : IsQuasiNormedGroup A K) : IsQuasiCauchy u := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (quasiTendsto_iff_forall_lt h.norm_nonneg).mp hu _ (div_pos hε (mul_pos two_pos h.pos))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  calc ‖u m - u n‖ ≤ K * (‖u m - l‖ + ‖l - u n‖) := h.norm_sub_le_sub_add_sub (u m) l (u n)
    _ = K * (‖u m - l‖ + ‖u n - l‖) := by rw [h.norm_sub_rev l (u n)]
    _ < K * (ε / (2 * K) + ε / (2 * K)) :=
        mul_lt_mul_of_pos_left (add_lt_add (hN m hm) (hN n hn)) h.pos
    _ = ε := by field_simp [h.pos.ne']; ring

end QuasiNormedGroup

/-! ### 2. Frink's dyadic chain inequality and group Aoki–Rolewicz theorem -/

section FrinkGroup

private def frinkW (n i : ℕ) : ℝ :=
  if i = 0 ∨ i + 1 = n then 1 else 2

private def frinkS {A : Type*} (g : A → ℝ) (n : ℕ) (a : ℕ → A) : ℝ :=
  ∑ i ∈ Finset.range n, frinkW n i * g (a i)

private lemma frinkW_nonneg (n i : ℕ) : 0 ≤ frinkW n i := by
  unfold frinkW; split_ifs <;> norm_num

private lemma frinkW_le_two (n i : ℕ) : frinkW n i ≤ 2 := by
  unfold frinkW; split_ifs <;> norm_num

private lemma frinkS_le_two_mul {A : Type*} {g : A → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (n : ℕ) (a : ℕ → A) :
    frinkS g n a ≤ 2 * ∑ i ∈ Finset.range n, g (a i) := by
  rw [frinkS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (frinkW_le_two n i) (hg0 _)

private lemma frinkS_one_add_shift_le {A : Type*} {g : A → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    {n : ℕ} (hn : 2 ≤ n) (a : ℕ → A) :
    g (a 0) + frinkS g (n - 1) (fun i ↦ a (1 + i)) ≤ frinkS g n a := by
  have hn' : n = (n - 1) + 1 := by omega
  rw [frinkS, frinkS]
  conv_rhs => rw [hn', Finset.sum_range_succ']
  have hw0 : frinkW (n - 1 + 1) 0 = 1 := by simp [frinkW]
  rw [hw0, one_mul, add_comm (g (a 0))]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  rw [show 1 + i = i + 1 by omega]
  refine mul_le_mul_of_nonneg_right ?_ (hg0 _)
  unfold frinkW
  split_ifs with h1 h2 h3
  · norm_num
  · norm_num
  · exact (h1 (Or.inr (Nat.succ.inj (h3.resolve_left id)))).elim
  · norm_num

private lemma frinkS_split_eq {A : Type*} (g : A → ℝ) {n m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n) (a : ℕ → A) :
    frinkS g (m + 1) a + frinkS g (n - m) (fun i ↦ a (m + i)) = frinkS g n a := by
  have h1 : frinkS g (m + 1) a =
      (∑ i ∈ Finset.range m, frinkW (m + 1) i * g (a i)) +
        frinkW (m + 1) m * g (a m) :=
    Finset.sum_range_succ _ m
  have h2 : frinkS g (n - m) (fun i ↦ a (m + i)) =
      frinkW (n - m) 0 * g (a m) +
        ∑ j ∈ Finset.range (n - m - 1), frinkW (n - m) (j + 1) * g (a (m + 1 + j)) := by
    have hpos : n - m = (n - m - 1) + 1 := by omega
    rw [frinkS]
    conv_lhs => rw [hpos, Finset.sum_range_succ']
    rw [add_comm (frinkW (n - m) 0 * g (a m))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · have hw : frinkW (n - m - 1 + 1) (j + 1) = frinkW (n - m) (j + 1) := by rw [← hpos]
      rw [hw, show m + (j + 1) = m + 1 + j by omega]
    · simp only [add_zero, ← hpos]
  have h3 : frinkS g n a =
      (∑ i ∈ Finset.range m, frinkW n i * g (a i)) + frinkW n m * g (a m) +
        ∑ j ∈ Finset.range (n - m - 1), frinkW n (m + 1 + j) * g (a (m + 1 + j)) := by
    have hn_eq : n = (m + 1) + (n - m - 1) := by omega
    rw [frinkS]
    conv_lhs => rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ]
    simp only [← hn_eq]
  have hleft : ∑ i ∈ Finset.range m, frinkW (m + 1) i * g (a i) =
      ∑ i ∈ Finset.range m, frinkW n i * g (a i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i < m := Finset.mem_range.mp hi
      have hiff : (i = 0 ∨ i + 1 = m + 1) ↔ (i = 0 ∨ i + 1 = n) := by omega
      simp only [frinkW, hiff]
  have hright :
      ∑ j ∈ Finset.range (n - m - 1), frinkW (n - m) (j + 1) * g (a (m + 1 + j)) =
      ∑ j ∈ Finset.range (n - m - 1), frinkW n (m + 1 + j) * g (a (m + 1 + j)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j < n - m - 1 := Finset.mem_range.mp hj
      have hiff : (j + 1 = 0 ∨ j + 1 + 1 = n - m) ↔ (m + 1 + j = 0 ∨ m + 1 + j + 1 = n) := by
        omega
      simp only [frinkW, hiff]
  have hw_mid : frinkW (m + 1) m + frinkW (n - m) 0 = frinkW n m := by
    have w1 : frinkW (m + 1) m = 1 := by simp [frinkW]
    have w2 : frinkW (n - m) 0 = 1 := by simp [frinkW]
    have w3 : frinkW n m = 2 := by unfold frinkW; split_ifs <;> first | rfl | omega
    linarith
  rw [h1, h2, h3, hleft, hright]
  have hmul :
      frinkW (m + 1) m * g (a m) + frinkW (n - m) 0 * g (a m) =
        frinkW n m * g (a m) := by
    rw [← add_mul, hw_mid]
  linarith

private lemma frink_sum_le {A : Type*} [AddCommMonoid A] {g : A → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hmax : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → A, g (∑ i ∈ Finset.range n, a i) ≤ 2 * frinkS g n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Finset.sum_range_one, frinkS, frinkW, true_or, ↓reduceIte, one_mul]
      linarith [hg0 (a 0)]
    by_cases hn2 : n = 2
    · subst hn2
      have hfs : frinkS g 2 a = g (a 0) + g (a 1) := by
        simp [frinkS, Finset.sum_range_succ, frinkW]
      rw [hfs, Finset.sum_range_succ, Finset.sum_range_one]
      have h2 : max (g (a 0)) (g (a 1)) ≤ g (a 0) + g (a 1) :=
        max_le (le_add_of_nonneg_right (hg0 _)) (le_add_of_nonneg_left (hg0 _))
      linarith [hmax (a 0) (a 1)]
    have hn3 : 3 ≤ n := by omega
    let S : ℝ := frinkS g n a
    have hL1 : g (a 0) ≤ S := by
      have hsplit := frinkS_one_add_shift_le hg0 (by omega : 2 ≤ n) a
      have hs0 : 0 ≤ frinkS g (n - 1) (fun i ↦ a (1 + i)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (frinkW_nonneg _ _) (hg0 _)
      linarith
    have hRn1 : g (a (n - 1)) ≤ S := by
      have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i ↦ frinkW n i * g (a i))
        (fun i _ ↦ mul_nonneg (frinkW_nonneg _ _) (hg0 _)) hmem
      have hw : frinkW n (n - 1) = 1 := by unfold frinkW; split_ifs <;> first | rfl | omega
      rwa [hw, one_mul] at hle
    by_cases hc1 : S / 2 < g (a 0)
    · have hR1 : frinkS g (n - 1) (fun i ↦ a (1 + i)) ≤ S / 2 := by
        linarith [frinkS_one_add_shift_le hg0 (by omega : 2 ≤ n) a]
      have hIH := ih (n - 1) (by omega) (by omega) (fun i ↦ a (1 + i))
      have hsum : ∑ i ∈ Finset.range n, a i = a 0 + ∑ i ∈ Finset.range (n - 1), a (1 + i) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
        rw [add_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [show i + 1 = 1 + i by omega]
      rw [hsum]
      exact (hmax _ _).trans (by linarith [max_le hL1 (by linarith : g _ ≤ S)])
    by_cases hc2 : frinkS g (n - 1) a ≤ S / 2
    · have hIH := ih (n - 1) (by omega) (by omega) a
      have hsum : ∑ i ∈ Finset.range n, a i = (∑ i ∈ Finset.range (n - 1), a i) + a (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
      rw [hsum]
      exact (hmax _ _).trans (by linarith [max_le (by linarith : g _ ≤ S) hRn1])
    push Not at hc1 hc2
    classical
    have hQ : ∃ j, S / 2 < frinkS g j a := ⟨n - 1, hc2⟩
    let j₀ : ℕ := Nat.find hQ
    have hj₀_gt : S / 2 < frinkS g j₀ a := Nat.find_spec hQ
    have hj₀_le : j₀ ≤ n - 1 := Nat.find_min' hQ hc2
    have hj₀_ge2 : 2 ≤ j₀ := by
      by_contra hlt
      rcases (by omega : j₀ = 0 ∨ j₀ = 1) with hj0 | hj1
      · rw [hj0] at hj₀_gt
        have hS0 : 0 ≤ S :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (frinkW_nonneg _ _) (hg0 _)
        simp only [frinkS, Finset.range_zero, Finset.sum_empty] at hj₀_gt
        linarith
      · rw [hj1] at hj₀_gt
        simp only [frinkS, Finset.sum_range_one, frinkW, true_or, ↓reduceIte, one_mul] at hj₀_gt
        linarith
    let m : ℕ := j₀ - 1
    have hm1 : 1 ≤ m := by omega
    have hm2 : m + 2 ≤ n := by omega
    have hLm : frinkS g m a ≤ S / 2 := not_lt.mp (Nat.find_min hQ (by omega : m < j₀))
    have hLm1 : S / 2 < frinkS g (m + 1) a := by rwa [show m + 1 = j₀ by omega]
    have hRm : frinkS g (n - m) (fun i ↦ a (m + i)) < S / 2 := by
      linarith [frinkS_split_eq g hm1 hm2 a]
    have hIH_L := ih m (by omega) hm1 a
    have hIH_R := ih (n - m) (by omega) (by omega) (fun i ↦ a (m + i))
    have hsum : ∑ i ∈ Finset.range n, a i =
        (∑ i ∈ Finset.range m, a i) + ∑ i ∈ Finset.range (n - m), a (m + i) := by
      conv_lhs => rw [show n = m + (n - m) by omega, Finset.sum_range_add]
    rw [hsum]
    have hmx :
        max (g (∑ i ∈ Finset.range m, a i)) (g (∑ i ∈ Finset.range (n - m), a (m + i))) ≤ S :=
      max_le (by linarith) (by linarith)
    linarith [hmax (∑ i ∈ Finset.range m, a i) (∑ i ∈ Finset.range (n - m), a (m + i))]

private lemma list_sum_eq_sum_range_group {M : Type*} [AddCommMonoid M] (l : List M) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, add_comm]

private lemma list_sum_rpow_le_four_mul_group {A : Type*} [AddCommGroup A]
    {K : ℝ} {N : A → ℝ} (hN : IsQuasiNormedGroupFun K N) (l : List A) :
    N l.sum ^ aokiRolewiczExponent K ≤
      4 * (l.map (fun x ↦ N x ^ aokiRolewiczExponent K)).sum := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have h2K_rpow : (2 * K) ^ p = 2 := two_mul_rpow_aokiRolewiczExponent hN.one_le
  have hg0 : ∀ x : A, 0 ≤ N x ^ p := fun x ↦ Real.rpow_nonneg (hN.nonneg x) p
  have hmax : ∀ x y : A, N (x + y) ^ p ≤ 2 * max (N x ^ p) (N y ^ p) := fun x y ↦ by
    have htri : N (x + y) ≤ (2 * K) * max (N x) (N y) := by
      have hsum : N x + N y ≤ 2 * max (N x) (N y) := by
        linarith [le_max_left (N x) (N y), le_max_right (N x) (N y)]
      calc N (x + y) ≤ K * (N x + N y) := hN.add_le x y
        _ ≤ K * (2 * max (N x) (N y)) := mul_le_mul_of_nonneg_left hsum hN.pos.le
        _ = (2 * K) * max (N x) (N y) := by ring
    have hmx_nn : 0 ≤ max (N x) (N y) := (hN.nonneg x).trans (le_max_left _ _)
    calc N (x + y) ^ p ≤ ((2 * K) * max (N x) (N y)) ^ p :=
          Real.rpow_le_rpow (hN.nonneg _) htri hp_pos.le
      _ = (2 * K) ^ p * max (N x) (N y) ^ p := Real.mul_rpow (by linarith [hN.one_le]) hmx_nn
      _ = 2 * max (N x ^ p) (N y ^ p) := by
          rw [h2K_rpow]; congr 1
          rcases le_total (N x) (N y) with hle | hle
          · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (hN.nonneg x) hle hp_pos.le)]
          · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (hN.nonneg y) hle hp_pos.le)]
  cases l with
  | nil => simp [hN.map_zero, Real.zero_rpow hp_pos.ne']
  | cons hd tl =>
    let l' : List A := hd :: tl
    have hlen : 1 ≤ l'.length := Nat.succ_pos _
    have h1 := frink_sum_le hg0 hmax l'.length hlen (fun i ↦ l'.getD i 0)
    have h2 := frinkS_le_two_mul hg0 l'.length (fun i ↦ l'.getD i 0)
    rw [← list_sum_eq_sum_range_group l'] at h1
    have hmap : (l'.map (fun x ↦ N x ^ p)).sum =
        ∑ i ∈ Finset.range l'.length, N (l'.getD i 0) ^ p := by
      rw [list_sum_eq_sum_range_group, List.length_map]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < l'.length := Finset.mem_range.mp hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hmap]
    linarith

/-- **Group Aoki–Rolewicz `p`-convexity inequality**: for a `K`-quasi-norm functional `N` on an
Abelian group `A`, with `p = aokiRolewiczExponent K`, every finite sum satisfies
`N (∑ i ∈ s, f i) ^ p ≤ 4 * ∑ i ∈ s, N (f i) ^ p`. -/
theorem IsQuasiNormedGroupFun.sum_rpow_le_four_mul {A ι : Type*} [AddCommGroup A]
    {K : ℝ} {N : A → ℝ} (hN : IsQuasiNormedGroupFun K N) (s : Finset ι) (f : ι → A) :
    N (∑ i ∈ s, f i) ^ aokiRolewiczExponent K ≤
      4 * ∑ i ∈ s, N (f i) ^ aokiRolewiczExponent K := by
  have h := list_sum_rpow_le_four_mul_group hN (s.toList.map f)
  have h1 : (s.toList.map f).sum = ∑ i ∈ s, f i := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have h2 : ((s.toList.map f).map (fun x ↦ N x ^ aokiRolewiczExponent K)).sum =
      ∑ i ∈ s, N (f i) ^ aokiRolewiczExponent K := by
    rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rwa [h1, h2] at h

/-- **Group Aoki–Rolewicz `p`-convexity inequality** for `IsQuasiNormedGroup A K`:
`‖∑ i ∈ s, f i‖ ^ p ≤ 4 * ∑ i ∈ s, ‖f i‖ ^ p` for `p = aokiRolewiczExponent K`. -/
theorem IsQuasiNormedGroup.norm_sum_rpow_le_four_mul {A ι : Type*} [AddCommGroup A] [Norm A]
    {K : ℝ} (hA : IsQuasiNormedGroup A K) (s : Finset ι) (f : ι → A) :
    ‖∑ i ∈ s, f i‖ ^ aokiRolewiczExponent K ≤
      4 * ∑ i ∈ s, ‖f i‖ ^ aokiRolewiczExponent K :=
  IsQuasiNormedGroupFun.sum_rpow_le_four_mul hA s f

section GroupPNormRenorm

variable {A : Type*} [AddCommGroup A] {K : ℝ} {N : A → ℝ}

private def gRenormSet (N : A → ℝ) (p : ℝ) (x : A) : Set ℝ :=
  {r : ℝ | ∃ l : List A, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}

private lemma gRenormSet_nonempty (N : A → ℝ) (p : ℝ) (x : A) :
    (gRenormSet N p x).Nonempty :=
  ⟨N x ^ p, [x], by simp, by simp⟩

private lemma gRenormSet_bddBelow (hN : IsQuasiNormedGroupFun K N) (x : A) :
    BddBelow (gRenormSet N (aokiRolewiczExponent K) x) := by
  refine ⟨(1 / 4 : ℝ) * N x ^ aokiRolewiczExponent K, ?_⟩
  rintro r ⟨l, rfl, rfl⟩
  linarith [list_sum_rpow_le_four_mul_group hN l]

private lemma sInf_gRenormSet_nonneg (hN : IsQuasiNormedGroupFun K N) (x : A) :
    0 ≤ sInf (gRenormSet N (aokiRolewiczExponent K) x) :=
  le_csInf (gRenormSet_nonempty N _ x) fun r ⟨l, _, hr⟩ ↦ by
    rw [hr]
    exact List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
      exact Real.rpow_nonneg (hN.nonneg u) _

private lemma pNormRenorm_rpow_eq_sInf_group (hN : IsQuasiNormedGroupFun K N) (x : A) :
    pNormRenorm N (aokiRolewiczExponent K) x ^ aokiRolewiczExponent K =
      sInf (gRenormSet N (aokiRolewiczExponent K) x) := by
  have hp_pos : 0 < aokiRolewiczExponent K := aokiRolewiczExponent_pos hN.one_le
  rw [pNormRenorm_apply]
  change (sInf (gRenormSet N (aokiRolewiczExponent K) x) ^ (1 / aokiRolewiczExponent K)) ^
      aokiRolewiczExponent K = sInf (gRenormSet N (aokiRolewiczExponent K) x)
  rw [← Real.rpow_mul (sInf_gRenormSet_nonneg hN x),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Upper comparison for `pNormRenorm` on a quasi-normed Abelian group:
`pNormRenorm N p x ≤ N x`. -/
theorem IsQuasiNormedGroupFun.pNormRenorm_le (hN : IsQuasiNormedGroupFun K N) (x : A) :
    pNormRenorm N (aokiRolewiczExponent K) x ≤ N x := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have hle : sInf (gRenormSet N p x) ≤ N x ^ p :=
    csInf_le (gRenormSet_bddBelow hN x) ⟨[x], by simp, by simp⟩
  have hpow := Real.rpow_le_rpow (sInf_gRenormSet_nonneg hN x) hle (one_div_pos.mpr hp_pos).le
  rwa [← Real.rpow_mul (hN.nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow

/-- Lower comparison for `pNormRenorm` on a quasi-normed Abelian group:
`4 ^ (-(1 / p)) * N x ≤ pNormRenorm N p x`. -/
theorem IsQuasiNormedGroupFun.le_pNormRenorm (hN : IsQuasiNormedGroupFun K N) (x : A) :
    (4 : ℝ) ^ (-(1 / aokiRolewiczExponent K)) * N x ≤
      pNormRenorm N (aokiRolewiczExponent K) x := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have hlow : (1 / 4 : ℝ) * N x ^ p ≤ sInf (gRenormSet N p x) :=
    le_csInf (gRenormSet_nonempty N p x) fun r ⟨l, hl, hr⟩ ↦ by
      rw [hr, ← hl]; linarith [list_sum_rpow_le_four_mul_group hN l]
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (hN.nonneg x) p)) hlow (one_div_pos.mpr hp_pos).le
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hN.nonneg x) p),
    ← Real.rpow_mul (hN.nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at hpow
  exact hpow

/-- Negation invariance of `pNormRenorm` on a quasi-normed Abelian group. -/
theorem IsQuasiNormedGroupFun.pNormRenorm_neg (hN : IsQuasiNormedGroupFun K N) (p : ℝ) (x : A) :
    pNormRenorm N p (-x) = pNormRenorm N p x := by
  have hneg_sum (l : List A) : (l.map (-·)).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  have hset : gRenormSet N p (-x) = gRenormSet N p x := by
    ext r; constructor <;> rintro ⟨l, hl, rfl⟩
    · refine ⟨l.map (-·), ?_, ?_⟩
      · rw [hneg_sum, hl, neg_neg]
      · rw [List.map_map]; congr 1
        refine List.map_congr_left fun u _ ↦ by simp [Function.comp_apply, hN.neg]
    · refine ⟨l.map (-·), ?_, ?_⟩
      · rw [hneg_sum, hl]
      · rw [List.map_map]; congr 1
        refine List.map_congr_left fun u _ ↦ by simp [Function.comp_apply, hN.neg]
  change (sInf (gRenormSet N p (-x))) ^ (1 / p) = (sInf (gRenormSet N p x)) ^ (1 / p)
  rw [hset]

/-- `p`-subadditivity of `pNormRenorm` on a quasi-normed Abelian group. -/
theorem IsQuasiNormedGroupFun.pNormRenorm_add_rpow_le (hN : IsQuasiNormedGroupFun K N)
    (x y : A) :
    pNormRenorm N (aokiRolewiczExponent K) (x + y) ^ aokiRolewiczExponent K ≤
      pNormRenorm N (aokiRolewiczExponent K) x ^ aokiRolewiczExponent K +
        pNormRenorm N (aokiRolewiczExponent K) y ^ aokiRolewiczExponent K := by
  set p := aokiRolewiczExponent K
  rw [pNormRenorm_rpow_eq_sInf_group hN, pNormRenorm_rpow_eq_sInf_group hN,
    pNormRenorm_rpow_eq_sInf_group hN]
  have hcat : ∀ r₁ ∈ gRenormSet N p x, ∀ r₂ ∈ gRenormSet N p y,
      sInf (gRenormSet N p (x + y)) ≤ r₁ + r₂ := by
    rintro r₁ ⟨l₁, hl₁, rfl⟩ r₂ ⟨l₂, hl₂, rfl⟩
    refine csInf_le (gRenormSet_bddBelow hN (x + y)) ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [List.sum_append, hl₁, hl₂]
    · rw [List.map_append, List.sum_append]
  have h1 : ∀ r₁ ∈ gRenormSet N p x,
      sInf (gRenormSet N p (x + y)) - sInf (gRenormSet N p y) ≤ r₁ := fun r₁ hr₁ ↦ by
    have : sInf (gRenormSet N p (x + y)) - r₁ ≤ sInf (gRenormSet N p y) :=
      le_csInf (gRenormSet_nonempty N p y) fun r₂ hr₂ ↦ sub_le_iff_le_add'.mpr (hcat r₁ hr₁ r₂ hr₂)
    linarith
  have h2 : sInf (gRenormSet N p (x + y)) - sInf (gRenormSet N p y) ≤ sInf (gRenormSet N p x) :=
    le_csInf (gRenormSet_nonempty N p x) h1
  linarith

/-- **Group Aoki–Rolewicz `p`-norm renorming theorem**: for every `K`-quasi-norm `N` on an
Abelian group `A`, `pNormRenorm N (aokiRolewiczExponent K)` is an equivalent `p`-norm and a
`2 ^ (1 / p - 1)`-group-quasi-norm. -/
theorem IsQuasiNormedGroupFun.isQuasiNormedGroupFun_pNormRenorm
    (hN : IsQuasiNormedGroupFun K N) :
    IsQuasiNormedGroupFun ((2 : ℝ) ^ (1 / aokiRolewiczExponent K - 1))
      (pNormRenorm N (aokiRolewiczExponent K)) := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hN.one_le
  have hp_le : p ≤ 1 := aokiRolewiczExponent_le_one hN.one_le
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p - 1) := by
    have hexp : 0 ≤ 1 / p - 1 := sub_nonneg.mpr ((one_le_div hp_pos).mpr hp_le)
    exact Real.one_le_rpow one_le_two hexp
  have hnn : ∀ x : A, 0 ≤ pNormRenorm N p x := fun x ↦ by
    rw [pNormRenorm_apply]; exact Real.rpow_nonneg (sInf_gRenormSet_nonneg hN x) _
  have heq0 : ∀ x : A, pNormRenorm N p x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h4pos : (0 : ℝ) < (4 : ℝ) ^ (-(1 / p)) := Real.rpow_pos_of_pos (by norm_num) _
      have hle : (4 : ℝ) ^ (-(1 / p)) * N x ≤ 0 := (hN.le_pNormRenorm x).trans hx.le
      exact (hN.eq_zero_iff x).mp (le_antisymm (nonpos_of_mul_nonpos_right hle h4pos) (hN.nonneg x))
    · subst hx; exact le_antisymm ((hN.pNormRenorm_le 0).trans_eq hN.map_zero) (hnn 0)
  have hadd : ∀ x y : A, pNormRenorm N p (x + y) ≤
      (2 : ℝ) ^ (1 / p - 1) * (pNormRenorm N p x + pNormRenorm N p y) := by
    intro x y
    set a := pNormRenorm N p x
    set b := pNormRenorm N p y
    have ha : 0 ≤ a := hnn x
    have hb : 0 ≤ b := hnn y
    have hconc := (Real.concaveOn_rpow hp_pos.le hp_le).2 ha hb
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconc
    have hsum_le : a ^ p + b ^ p ≤ (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by
      have h2 := mul_le_mul_of_nonneg_left hconc zero_le_two
      rw [show 2 * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = a ^ p + b ^ p by ring,
        show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
        Real.div_rpow (add_nonneg ha hb) zero_le_two] at h2
      calc a ^ p + b ^ p ≤ 2 * ((a + b) ^ p / (2 : ℝ) ^ p) := h2
        _ = ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ p) * (a + b) ^ p := by rw [Real.rpow_one]; ring
        _ = (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by rw [← Real.rpow_sub two_pos]
    have hpow2 := Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))
      hsum_le (one_div_pos.mpr hp_pos).le
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (add_nonneg ha hb) _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (add_nonneg ha hb),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      show (1 - p) * (1 / p) = 1 / p - 1 by field_simp [hp_pos.ne']] at hpow2
    have hxy := Real.rpow_le_rpow (Real.rpow_nonneg (hnn (x + y)) p)
      (hN.pNormRenorm_add_rpow_le x y) (one_div_pos.mpr hp_pos).le
    rw [← Real.rpow_mul (hnn (x + y)), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hxy
    exact hxy.trans hpow2
  exact ⟨h1le, hnn, heq0, hN.pNormRenorm_neg p, hadd⟩

end GroupPNormRenorm

section SeriesConvergence

variable {A : Type*} [AddCommGroup A] [Norm A] {K : ℝ}

/-- Partial sums of a series with `∑ n, ‖u n‖ ^ p < ∞` (`p = aokiRolewiczExponent K`) form a
quasi-Cauchy sequence in any `K`-quasi-normed Abelian group. -/
theorem IsQuasiNormedGroup.isQuasiCauchy_partialSum_of_summable_rpow
    (hA : IsQuasiNormedGroup A K) {u : ℕ → A}
    (hsumm : Summable fun n : ℕ ↦ ‖u n‖ ^ aokiRolewiczExponent K) :
    IsQuasiCauchy (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) := by
  set p := aokiRolewiczExponent K
  have hp_pos : 0 < p := aokiRolewiczExponent_pos hA.one_le
  rw [isQuasiCauchy_iff]
  intro ε hε
  have hεp : 0 < ε ^ p / 4 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsumm.hasSum.tendsto_sum_nat.cauchySeq (ε ^ p / 4) hεp
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [hA.norm_sub_rev]
    exact this n hn m hm (le_of_not_ge hmn)
  have hdiff : (∑ k ∈ Finset.range m, u k) - (∑ k ∈ Finset.range n, u k) =
      -(∑ k ∈ Finset.Ico m n, u k) := by
    rw [← Finset.sum_range_add_sum_Ico u hmn]; abel
  have htail : ∑ k ∈ Finset.Ico m n, ‖u k‖ ^ p < ε ^ p / 4 := by
    have heq : (∑ k ∈ Finset.range n, ‖u k‖ ^ p) - (∑ k ∈ Finset.range m, ‖u k‖ ^ p) =
        ∑ k ∈ Finset.Ico m n, ‖u k‖ ^ p := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ‖u k‖ ^ p) hmn]; ring
    have hdist := hN n hn m hm
    rw [Real.dist_eq, heq, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      Real.rpow_nonneg (hA.norm_nonneg _) p)] at hdist
    exact hdist
  have hnorm_p : ‖(∑ k ∈ Finset.range m, u k) - (∑ k ∈ Finset.range n, u k)‖ ^ p < ε ^ p := by
    rw [hdiff, hA.norm_neg]
    calc ‖∑ k ∈ Finset.Ico m n, u k‖ ^ p
        ≤ 4 * ∑ k ∈ Finset.Ico m n, ‖u k‖ ^ p := hA.norm_sum_rpow_le_four_mul _ _
      _ < 4 * (ε ^ p / 4) := mul_lt_mul_of_pos_left htail (by norm_num)
      _ = ε ^ p := by ring
  exact (Real.rpow_lt_rpow_iff (hA.norm_nonneg _) hε.le hp_pos).1 hnorm_p

/-- In a sequentially quasi-complete `K`-quasi-normed Abelian group, every `p`-summable series
(`p = aokiRolewiczExponent K`) converges in the group quasi-norm. -/
theorem IsQuasiNormedGroup.exists_quasiTendsto_partialSum_of_summable_rpow
    (hA : IsQuasiNormedGroup A K) (hcomp : IsQuasiComplete A) {u : ℕ → A}
    (hsumm : Summable fun n : ℕ ↦ ‖u n‖ ^ aokiRolewiczExponent K) :
    ∃ l : A, QuasiTendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) l :=
  hcomp _ (hA.isQuasiCauchy_partialSum_of_summable_rpow hsumm)

end SeriesConvergence

end FrinkGroup

/-! ### 3. Concrete positive and negative witnesses -/

/-- Positive witness: on any Abelian group `A`, the discrete functional `if x = 0 then 0 else 1`
is a `1`-quasi-norm (`K = 1`) without scalar homogeneity. -/
theorem isQuasiNormedGroupFun_discrete (A : Type*) [AddCommGroup A] [DecidableEq A] :
    IsQuasiNormedGroupFun (1 : ℝ) (fun x : A ↦ if x = 0 then (0 : ℝ) else 1) := by
  refine ⟨le_rfl, fun x ↦ by dsimp only; split_ifs <;> norm_num,
    fun x ↦ by dsimp only; split_ifs with h <;> simp [h],
    fun x ↦ by simp only [neg_eq_zero], fun x y ↦ ?_⟩
  rw [one_mul]
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx hy; simp
  · subst hx; simp [hy]
  · subst hy; simp [hx]
  · dsimp only; split_ifs <;> norm_num

/-- Negative witness: on any nontrivial Abelian group `A`, the zero functional is never a group
quasi-norm for any modulus `K`. -/
theorem not_isQuasiNormedGroupFun_zero {A : Type*} [AddCommGroup A] [Nontrivial A] (K : ℝ) :
    ¬ IsQuasiNormedGroupFun K (fun _ : A ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx ((h.eq_zero_iff x).mp rfl)

end NormedSpace
