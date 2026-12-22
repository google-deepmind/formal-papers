/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.NumberTheory.EffectiveBounds.Regulator
import TauCeti.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# Quadratic Ideal-Norm Reciprocal Sum Bound

This file establishes an unconditional effective upper bound on the partial reciprocal ideal-norm
sum `∑_{n=1}^{|d_E|} r_E(n) / n` for any quadratic number field `E` via Gauss-reduced 2D lattice
estimates, together with the uniform lower bound on quadratic regulators:

* `TauCeti.LFunctions.exists_quadratic_regulator_and_idealSum_bound`: there exist explicit
  absolute constants `R₀ > 0` and `C > 0` such that every quadratic number field `E` satisfies
  `R₀ ≤ regulator E` and `∑_{n=1}^{|d_E|} r_E(n) / n ≤ C * classNumber E * regulator E`.
-/

public section

open scoped NumberField nonZeroDivisors Matrix

namespace TauCeti.LFunctions

/-! ### 1. Elementary 2D Lattice Sum Bounds -/

section Lattice2D

private theorem sum_inv_sq_int_le (F : Finset ℤ) (h0 : (0 : ℤ) ∉ F) :
    ∑ k ∈ F, ((k : ℝ) ^ 2)⁻¹ ≤ 4 := by
  classical
  have hnat (A : Finset ℕ) (hA0 : 0 ∉ A) : ∑ k ∈ A, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hIcc (N : ℕ) (hN : 1 ≤ N) : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹ := by
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
          rw [show (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ by
            push_cast; field_simp [hkpos.ne', hk1pos.ne']; ring]
          have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          exact inv_anti₀ (mul_pos hkpos hk1pos)
            (by rw [sq]; exact mul_le_mul_of_nonneg_right hle hk1pos.le)
        linarith
    let N : ℕ := max 1 (A.sup id)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr fun h ↦ hA0 (h ▸ hk),
        (Finset.le_sup (f := id) hk).trans (le_max_right _ _)⟩) fun _ _ _ ↦ by positivity).trans
      ((hIcc N (le_max_left _ _)).trans (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N))))
  rw [← Finset.sum_filter_add_sum_filter_not F (fun k : ℤ ↦ 0 < k)]
  have hpiece (U : Finset ℤ) (hinj : Set.InjOn Int.natAbs U) (hU0 : ∀ k ∈ U, k ≠ 0) :
      ∑ k ∈ U, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [show ∑ k ∈ U, ((k : ℝ) ^ 2)⁻¹ = ∑ j ∈ U.image Int.natAbs, ((j : ℝ) ^ 2)⁻¹ by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]]
    exact hnat _ (by simp only [Finset.mem_image]; rintro ⟨k, hk, h0k⟩; exact hU0 k hk (by omega))
  have hp := hpiece (F.filter (0 < ·)) (fun a ha b hb h ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2; omega)
    (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; omega)
  have hn := hpiece (F.filter (¬ 0 < ·)) (fun a ha b hb h ↦ by
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have : a ≠ 0 := fun h0' ↦ h0 (h0' ▸ ha'.1)
      have : b ≠ 0 := fun h0' ↦ h0 (h0' ▸ hb'.1); omega)
    (fun k hk ↦ fun h0' ↦ h0 (h0' ▸ (Finset.mem_filter.mp hk).1))
  linarith

private theorem card_int_abs_add_le (S : Finset ℤ) (α L : ℝ) (hL : 0 ≤ L)
    (hS : ∀ m ∈ S, |(m : ℝ) + α| ≤ L) : (S.card : ℝ) ≤ 2 * L + 2 := by
  by_cases hne : S.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hne
    have hsub : S ⊆ Finset.Icc ⌊-α - L⌋ ⌊-α + L⌋ := fun m hm ↦ by
      have h := abs_le.mp (hS m hm)
      exact Finset.mem_Icc.mpr ⟨by
        have h1 : (⌊-α - L⌋ : ℝ) ≤ (m : ℝ) := (Int.floor_le (-α - L)).trans (by linarith)
        exact_mod_cast h1, Int.le_floor.mpr (by linarith)⟩
    have hle : ⌊-α - L⌋ ≤ ⌊-α + L⌋ :=
      (Finset.mem_Icc.mp (hsub hm₀)).1.trans (Finset.mem_Icc.mp (hsub hm₀)).2
    have hcard : S.card ≤ (⌊-α + L⌋ + 1 - ⌊-α - L⌋).toNat :=
      (Finset.card_le_card hsub).trans_eq (Int.card_Icc _ _)
    have hcast : ((S.card : ℕ) : ℝ) ≤ ((⌊-α + L⌋ + 1 - ⌊-α - L⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.ofNat_le.mpr hcard).trans (by omega : _ ≤ ⌊-α + L⌋ + 1 - ⌊-α - L⌋)
    have := Int.floor_le (-α + L); have := Int.lt_floor_add_one (-α - L)
    push_cast at hcast; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith

private def normSq2 (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

private def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private def linComb2 (u₁ u₂ : ℝ × ℝ) (a b : ℤ) : ℝ × ℝ :=
  ((a : ℝ) * u₁.1 + (b : ℝ) * u₂.1, (a : ℝ) * u₁.2 + (b : ℝ) * u₂.2)

/-- Existence of a Gauss-reduced `ℤ`-basis `(v₁, v₂)` of a 2D lattice `ℤ u₁ + ℤ u₂`. -/
private theorem exists_reduced_basis_lattice2D (u₁ u₂ : ℝ × ℝ) {M : ℝ}
    (hV : 0 < |det2 u₁ u₂|) (hM : 0 < M)
    (hmin : ∀ a b : ℤ, (a, b) ≠ (0, 0) → M ≤ normSq2 (linComb2 u₁ u₂ a b)) :
    ∃ (a₀ b₀ c₀ d₀ : ℤ),
      a₀ * d₀ - b₀ * c₀ = 1 ∧ M ≤ normSq2 (linComb2 u₁ u₂ a₀ b₀) ∧
      normSq2 (linComb2 u₁ u₂ a₀ b₀) ≤ 2 * |det2 u₁ u₂| := by
  classical
  set V : ℝ := |det2 u₁ u₂|
  have hu₁_pos : 0 < normSq2 u₁ := by simpa [linComb2] using hM.trans_le (hmin 1 0 (by simp))
  let A : ℕ := ⌊Real.sqrt (normSq2 u₁ * normSq2 u₂) / V⌋₊ + 1
  let B : ℕ := ⌊normSq2 u₁ / V⌋₊ + 1
  let box : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(A : ℤ)) (A : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).erase (0, 0)
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_erase, ne_eq, Prod.mk.injEq, one_ne_zero, false_and,
      not_false_eq_true, Finset.mem_product, Finset.mem_Icc, true_and]; omega
  obtain ⟨⟨a₀, b₀⟩, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image box (fun p ↦ normSq2 (linComb2 u₁ u₂ p.1 p.2)) ⟨(1, 0), h10_mem⟩
  have hp₀_ne : (a₀, b₀) ≠ (0, 0) := (Finset.mem_erase.mp hp₀_mem).1
  have hmin_all : ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      normSq2 (linComb2 u₁ u₂ a₀ b₀) ≤ normSq2 (linComb2 u₁ u₂ a b) := fun a b hab ↦ by
    by_cases hle : normSq2 (linComb2 u₁ u₂ a b) ≤ normSq2 u₁
    · refine hp₀_min (a, b) ?_; set x := linComb2 u₁ u₂ a b
      have hcs1 : |det2 x u₂| ^ 2 ≤ normSq2 x * normSq2 u₂ := by
        rw [sq_abs]; simp only [det2, normSq2]; nlinarith [sq_nonneg (x.1 * u₂.1 + x.2 * u₂.2)]
      have hcs2 : |det2 u₁ x| ^ 2 ≤ normSq2 u₁ * normSq2 x := by
        rw [sq_abs]; simp only [det2, normSq2]; nlinarith [sq_nonneg (u₁.1 * x.1 + u₁.2 * x.2)]
      have ha_abs : |(a : ℝ)| ≤ Real.sqrt (normSq2 u₁ * normSq2 u₂) / V := by
        rw [le_div_iff₀ hV, show |(a : ℝ)| * V = |det2 x u₂| by
          rw [← abs_mul]; congr 1; simp only [x, linComb2, det2]; ring]
        exact Real.le_sqrt_of_sq_le
          (hcs1.trans (mul_le_mul_of_nonneg_right hle (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      have hb_abs : |(b : ℝ)| ≤ normSq2 u₁ / V := by
        rw [le_div_iff₀ hV, show |(b : ℝ)| * V = |det2 u₁ x| by
          rw [← abs_mul]; congr 1; simp only [x, linComb2, det2]; ring]
        nlinarith [hcs2.trans (mul_le_mul_of_nonneg_left hle hu₁_pos.le), abs_nonneg (det2 u₁ x)]
      have ha_int : |a| ≤ (A : ℤ) := by
        have := Nat.lt_floor_add_one (Real.sqrt (normSq2 u₁ * normSq2 u₂) / V)
        exact_mod_cast (show ((|a| : ℤ) : ℝ) ≤ (A : ℝ) by
          rw [Int.cast_abs]; dsimp only [A]; push_cast; linarith)
      have hb_int : |b| ≤ (B : ℤ) := by
        have := Nat.lt_floor_add_one (normSq2 u₁ / V)
        exact_mod_cast (show ((|b| : ℤ) : ℝ) ≤ (B : ℝ) by
          rw [Int.cast_abs]; dsimp only [B]; push_cast; linarith)
      simp only [box, Finset.mem_erase, ne_eq, Finset.mem_product, Finset.mem_Icc]
      exact ⟨hab, abs_le.mp ha_int, abs_le.mp hb_int⟩
    · linarith [show normSq2 (linComb2 u₁ u₂ a₀ b₀) ≤ normSq2 u₁ by
        simpa [linComb2] using hp₀_min (1, 0) h10_mem]
  have hv₁_ge_M := hmin a₀ b₀ hp₀_ne
  have hv₁_pos : 0 < normSq2 (linComb2 u₁ u₂ a₀ b₀) := hM.trans_le hv₁_ge_M
  set g : ℕ := Int.gcd a₀ b₀
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (not_and_or.mp fun h ↦ hp₀_ne (Prod.ext h.1 h.2))
  have hg_eq_one : g = 1 := by
    by_contra hne; obtain ⟨a₁, ha₁⟩ := Int.gcd_dvd_left (a := a₀) (b := b₀)
    obtain ⟨b₁, hb₁⟩ := Int.gcd_dvd_right (a := a₀) (b := b₀)
    have hp₁_ne : (a₁, b₁) ≠ (0, 0) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hp₀_ne (Prod.ext (by simpa using ha₁) (by simpa using hb₁))
    have hscale : normSq2 (linComb2 u₁ u₂ a₀ b₀) =
        ((g : ℝ) ^ 2) * normSq2 (linComb2 u₁ u₂ a₁ b₁) := by
      have ha₁' : (a₀ : ℝ) = (g : ℝ) * (a₁ : ℝ) := by exact_mod_cast ha₁
      have hb₁' : (b₀ : ℝ) = (g : ℝ) * (b₁ : ℝ) := by exact_mod_cast hb₁
      simp only [linComb2, normSq2, ha₁', hb₁']; ring
    have hg2 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 2 ≤ g)
      nlinarith
    nlinarith [hmin_all a₁ b₁ hp₁_ne]
  have hbez : a₀ * Int.gcdA a₀ b₀ + b₀ * Int.gcdB a₀ b₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab a₀ b₀
    rw [show a₀.gcd b₀ = 1 from hg_eq_one, Nat.cast_one] at h; exact h.symm
  let v₁ := linComb2 u₁ u₂ a₀ b₀; let v₂' := linComb2 u₁ u₂ (-Int.gcdB a₀ b₀) (Int.gcdA a₀ b₀)
  let α' : ℝ := (v₁.1 * v₂'.1 + v₁.2 * v₂'.2) / normSq2 v₁; let q : ℤ := ⌊α' + 1 / 2⌋
  let c₀ : ℤ := -Int.gcdB a₀ b₀ - q * a₀; let d₀ : ℤ := Int.gcdA a₀ b₀ - q * b₀
  have hdet0 : a₀ * d₀ - b₀ * c₀ = 1 := by dsimp only [c₀, d₀]; linarith
  let v₂ := linComb2 u₁ u₂ c₀ d₀
  have hdot : |v₁.1 * v₂.1 + v₁.2 * v₂.2| ≤ normSq2 v₁ / 2 := by
    have hnum : v₁.1 * v₂.1 + v₁.2 * v₂.2 = (α' - (q : ℝ)) * normSq2 v₁ := by
      have hv₂_eq : v₂.1 = v₂'.1 - (q : ℝ) * v₁.1 ∧ v₂.2 = v₂'.2 - (q : ℝ) * v₁.2 := by
        constructor <;> simp only [v₂, v₂', v₁, linComb2, c₀, d₀, Int.cast_sub, Int.cast_mul,
          Int.cast_neg] <;> ring
      rw [hv₂_eq.1, hv₂_eq.2, sub_mul]; dsimp only [α']
      rw [div_mul_cancel₀ _ hv₁_pos.ne']; simp only [normSq2]; ring
    rw [hnum, abs_mul, abs_of_pos hv₁_pos]
    have hq_lo : (q : ℝ) ≤ α' + 1 / 2 := Int.floor_le (α' + 1 / 2)
    have hq_hi : α' + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one (α' + 1 / 2)
    have habs : |α' - (q : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hv₁_le_v₂ : normSq2 v₁ ≤ normSq2 v₂ := hmin_all c₀ d₀ fun h ↦ by
    rcases Prod.mk.inj h with ⟨hc, hd⟩; rw [hc, hd] at hdet0; norm_num at hdet0
  have hlag : V ^ 2 = normSq2 v₁ * normSq2 v₂ - (v₁.1 * v₂.1 + v₁.2 * v₂.2) ^ 2 := by
    have hdet_v : det2 v₁ v₂ = det2 u₁ u₂ := by
      rw [show det2 v₁ v₂ = ((a₀ * d₀ - b₀ * c₀ : ℤ) : ℝ) * det2 u₁ u₂ by
        simp only [v₁, v₂, linComb2, det2, Int.cast_sub, Int.cast_mul]; ring,
        hdet0, Int.cast_one, one_mul]
    dsimp only [V]; rw [sq_abs, ← hdet_v]; simp only [det2, normSq2]; ring
  have hdot_sq : (v₁.1 * v₂.1 + v₁.2 * v₂.2) ^ 2 ≤ (normSq2 v₁ / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
  exact ⟨a₀, b₀, c₀, d₀, hdet0, hv₁_ge_M, by nlinarith [hV]⟩

/-- **Elementary 2D lattice reciprocal-norm-square sum bound**:
`∑_{p ∈ S} M / ‖p‖² ≤ 4 + 32 * √R * (M / |det(u₁, u₂)|)` for `1 ≤ R`. -/
private theorem sum_inv_normSq_le_of_lattice2D (u₁ u₂ : ℝ × ℝ) {M R : ℝ}
    (hV : 0 < |det2 u₁ u₂|) (hM : 0 < M) (hR : 1 ≤ R)
    (hmin : ∀ a b : ℤ, (a, b) ≠ (0, 0) → M ≤ normSq2 (linComb2 u₁ u₂ a b))
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, p ≠ (0, 0) ∧ normSq2 (linComb2 u₁ u₂ p.1 p.2) ≤ R * M) :
    ∑ p ∈ S, M / normSq2 (linComb2 u₁ u₂ p.1 p.2) ≤
      4 + 32 * Real.sqrt R * (M / |det2 u₁ u₂|) := by
  classical
  set V : ℝ := |det2 u₁ u₂|
  obtain ⟨a₀, b₀, c₀, d₀, hdet, hv₁_ge_M, hv₁_le_2V⟩ :=
    exists_reduced_basis_lattice2D u₁ u₂ hV hM hmin
  set v₁ := linComb2 u₁ u₂ a₀ b₀; set v₂ := linComb2 u₁ u₂ c₀ d₀
  have hv₁_pos : 0 < normSq2 v₁ := hM.trans_le hv₁_ge_M
  let φ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 * a₀ + p.2 * c₀, p.1 * b₀ + p.2 * d₀)
      invFun := fun q ↦ (d₀ * q.1 - c₀ * q.2, -b₀ * q.1 + a₀ * q.2)
      left_inv := fun ⟨m, k⟩ ↦ by
        ext <;> dsimp only
        · linear_combination m * hdet
        · linear_combination k * hdet
      right_inv := fun ⟨a, b⟩ ↦ by
        ext <;> dsimp only
        · linear_combination a * hdet
        · linear_combination b * hdet }
  have hφ_comb (m k : ℤ) : linComb2 u₁ u₂ (φ (m, k)).1 (φ (m, k)).2 = linComb2 v₁ v₂ m k := by
    ext <;> simp only [φ, v₁, v₂, linComb2, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul] <;> ring
  let T : Finset (ℤ × ℤ) := S.image φ.symm
  have hT (q : ℤ × ℤ) (hq : q ∈ T) :
      q ≠ (0, 0) ∧ normSq2 (linComb2 v₁ v₂ q.1 q.2) ≤ R * M := by
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨fun h0 ↦ (hS p hpS).1 (by
      have := congrArg φ h0; rw [φ.apply_symm_apply] at this; simpa [φ] using this), ?_⟩
    rw [← hφ_comb]; simpa [φ.apply_symm_apply] using (hS p hpS).2
  rw [show ∑ p ∈ S, M / normSq2 (linComb2 u₁ u₂ p.1 p.2) =
      ∑ q ∈ T, M / normSq2 (linComb2 v₁ v₂ q.1 q.2) by
    conv_lhs => rw [show S = T.image φ by
      ext p; simp only [T, Finset.mem_image]
      exact ⟨fun hp ↦ ⟨φ.symm p, ⟨p, hp, rfl⟩, φ.apply_symm_apply p⟩,
        fun ⟨_, ⟨p', hp', rfl⟩, h⟩ ↦ by simpa [← h] using hp'⟩]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ φ.injective h)]
    exact Finset.sum_congr rfl fun ⟨m, k⟩ _ ↦ by rw [hφ_comb]]
  let α : ℝ := (v₁.1 * v₂.1 + v₁.2 * v₂.2) / normSq2 v₁
  have hnorm_decomp (m k : ℤ) : normSq2 (linComb2 v₁ v₂ m k) =
      normSq2 v₁ * (((m : ℝ) + (k : ℝ) * α) ^ 2 + ((k : ℝ) * V / normSq2 v₁) ^ 2) := by
    have hVsq : V ^ 2 = (det2 v₁ v₂) ^ 2 := by
      rw [show det2 v₁ v₂ = ((a₀ * d₀ - b₀ * c₀ : ℤ) : ℝ) * det2 u₁ u₂ by
        simp only [v₁, v₂, linComb2, det2, Int.cast_sub, Int.cast_mul]; ring,
        hdet, Int.cast_one, one_mul, sq_abs]
    dsimp only [α]; field_simp [hv₁_pos.ne']; rw [hVsq]; simp only [linComb2, normSq2, det2]; ring
  let T₀ := T.filter (fun q : ℤ × ℤ ↦ q.2 = 0); let T₁ := T.filter (fun q : ℤ × ℤ ↦ q.2 ≠ 0)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun q : ℤ × ℤ ↦ q.2 = 0)]
  have hpart0 : ∑ q ∈ T₀, M / normSq2 (linComb2 v₁ v₂ q.1 q.2) ≤ 4 := by
    let F₀ : Finset ℤ := T₀.image Prod.fst
    have h0_notMem : (0 : ℤ) ∉ F₀ := by
      rintro h0; obtain ⟨⟨m, k⟩, hmk, hm0⟩ := Finset.mem_image.mp h0
      exact (hT (m, k) (Finset.mem_filter.mp hmk).1).1 (Prod.ext hm0 (Finset.mem_filter.mp hmk).2)
    refine (?_ : _ ≤ ∑ m ∈ F₀, ((m : ℝ) ^ 2)⁻¹).trans (sum_inv_sq_int_le F₀ h0_notMem)
    rw [Finset.sum_image fun ⟨m₁, _⟩ h₁ ⟨m₂, _⟩ h₂ hm ↦
      Prod.ext hm ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)]
    refine Finset.sum_le_sum fun ⟨m, k⟩ hmk ↦ ?_
    have hk0 : k = 0 := (Finset.mem_filter.mp hmk).2
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun hm ↦
      h0_notMem (hm ▸ Finset.mem_image_of_mem Prod.fst hmk)
    rw [show normSq2 (linComb2 v₁ v₂ m k) = (m : ℝ) ^ 2 * normSq2 v₁ by
        rw [hk0]; simp only [linComb2, normSq2, Int.cast_zero, zero_mul, add_zero]; ring,
      inv_eq_one_div, div_le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hm0) hv₁_pos)
        (sq_pos_of_ne_zero hm0)]
    nlinarith [sq_pos_of_ne_zero hm0]
  have hpart1 : ∑ q ∈ T₁, M / normSq2 (linComb2 v₁ v₂ q.1 q.2) ≤ 32 * Real.sqrt R * (M / V) := by
    let Kset : Finset ℤ := T₁.image Prod.snd
    have h0K : (0 : ℤ) ∉ Kset := by
      rintro h0; obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp h0
      exact (Finset.mem_filter.mp hq).2 hq0
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Kset)
      (fun q hq ↦ Finset.mem_image_of_mem Prod.snd hq)]
    have hfiber (k : ℤ) (hk : k ∈ Kset) :
        ∑ q ∈ T₁.filter (fun q ↦ q.2 = k), M / normSq2 (linComb2 v₁ v₂ q.1 q.2) ≤
          (8 * Real.sqrt R * (M / V)) * ((k : ℝ) ^ 2)⁻¹ := by
      have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ h0K (h ▸ hk)
      let Fk : Finset ℤ := (T₁.filter (fun q ↦ q.2 = k)).image Prod.fst
      have hcard_Fk : (Fk.card : ℝ) ≤ 4 * Real.sqrt R := by
        have h1 : (Fk.card : ℝ) ≤ 2 * Real.sqrt R + 2 :=
          card_int_abs_add_le Fk ((k : ℝ) * α) (Real.sqrt R) (Real.sqrt_nonneg R) fun m hm ↦ by
            obtain ⟨⟨m', k'⟩, hmk', rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨hqT₁, rfl⟩ := Finset.mem_filter.mp hmk'
            have hle := (hT (m', k') (Finset.mem_filter.mp hqT₁).1).2; rw [hnorm_decomp] at hle
            have hsq : ((m' : ℝ) + (k' : ℝ) * α) ^ 2 ≤ R := by
              nlinarith [sq_nonneg ((k' : ℝ) * V / normSq2 v₁),
                sq_nonneg ((m' : ℝ) + (k' : ℝ) * α)]
            exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])
        have hsR : 1 ≤ Real.sqrt R := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        linarith
      have hterm (q : ℤ × ℤ) (hq : q ∈ T₁.filter (fun q ↦ q.2 = k)) :
          M / normSq2 (linComb2 v₁ v₂ q.1 q.2) ≤ (2 * (M / V)) * ((k : ℝ) ^ 2)⁻¹ := by
        have hq2 : q.2 = k := (Finset.mem_filter.mp hq).2
        have hlo : (k : ℝ) ^ 2 * V / 2 ≤ normSq2 (linComb2 v₁ v₂ q.1 q.2) := by
          rw [hq2]; have h1 := hnorm_decomp q.1 k
          have h2 : normSq2 v₁ * ((k : ℝ) * V / normSq2 v₁) ^ 2 =
              (k : ℝ) ^ 2 * V ^ 2 / normSq2 v₁ := by field_simp [hv₁_pos.ne']
          have h3 : (k : ℝ) ^ 2 * V / 2 ≤ (k : ℝ) ^ 2 * V ^ 2 / normSq2 v₁ := by
            rw [le_div_iff₀ hv₁_pos]
            have hmul := mul_le_mul_of_nonneg_left hv₁_le_2V
              (by positivity : 0 ≤ (k : ℝ) ^ 2 * V / 2)
            linarith
          nlinarith [sq_nonneg ((q.1 : ℝ) + (k : ℝ) * α)]
        calc M / normSq2 (linComb2 v₁ v₂ q.1 q.2)
            ≤ M / ((k : ℝ) ^ 2 * V / 2) := div_le_div_of_nonneg_left hM.le (by positivity) hlo
          _ = (2 * (M / V)) * ((k : ℝ) ^ 2)⁻¹ := by field_simp [hV.ne', hk0]
      have hcard_eq : (T₁.filter (fun q ↦ q.2 = k)).card = Fk.card :=
        (Finset.card_image_of_injOn fun ⟨m₁, _⟩ h₁ ⟨m₂, _⟩ h₂ hm ↦
          Prod.ext hm ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)).symm
      calc ∑ q ∈ T₁.filter (fun q ↦ q.2 = k), M / normSq2 (linComb2 v₁ v₂ q.1 q.2)
          ≤ (Fk.card : ℝ) * ((2 * (M / V)) * ((k : ℝ) ^ 2)⁻¹) := by
            rw [← hcard_eq]; exact (Finset.sum_le_sum hterm).trans (by simp)
        _ ≤ (4 * Real.sqrt R) * ((2 * (M / V)) * ((k : ℝ) ^ 2)⁻¹) := by gcongr
        _ = (8 * Real.sqrt R * (M / V)) * ((k : ℝ) ^ 2)⁻¹ := by ring
    calc ∑ k ∈ Kset, ∑ q ∈ T₁.filter (fun q ↦ q.2 = k), M / normSq2 (linComb2 v₁ v₂ q.1 q.2)
        ≤ (8 * Real.sqrt R * (M / V)) * ∑ k ∈ Kset, ((k : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_le_sum hfiber).trans_eq (Finset.mul_sum ..).symm
      _ ≤ (8 * Real.sqrt R * (M / V)) * 4 := by gcongr; exact sum_inv_sq_int_le Kset h0K
      _ = 32 * Real.sqrt R * (M / V) := by ring
  linarith

end Lattice2D

/-! ### 3. Quadratic Field Ideal-Norm Sum Bound -/

section QuadraticIdealSum

private noncomputable def quadRegMin : ℝ :=
  min 1 (TauCeti.NumberField.Units.regulatorLowerBound 2 1)

private theorem quadRegMin_pos : 0 < quadRegMin :=
  lt_min zero_lt_one (TauCeti.NumberField.Units.regulatorLowerBound_pos 2 1)

private theorem quadRegMin_le_regulator {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) : quadRegMin ≤ NumberField.Units.regulator E := by
  have h1 := TauCeti.NumberField.Units.regulatorLowerBound_le_regulator E
  have hsig := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank E
  have hcard := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
  rw [hdeg] at h1
  rcases (show NumberField.Units.rank E = 0 ∨ NumberField.Units.rank E = 1 by
    rw [NumberField.Units.rank]; omega) with hr | hr
  · rw [hr, TauCeti.NumberField.Units.regulatorLowerBound_rank_zero] at h1
    exact (min_le_left _ _).trans h1
  · rw [hr] at h1; exact (min_le_right _ _).trans h1

/-- A `ℚ`-basis `b : Module.Basis (Fin 2) ℚ E` spanning a nonzero ideal `𝔟` over `ℤ`, with
`|Algebra.discr ℚ b| = (Ideal.absNorm 𝔟)^2 * |discr E|`. -/
private theorem exists_ideal_fin2_basis {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) (𝔟 : (Ideal (𝓞 E))⁰) :
    ∃ b : Module.Basis (Fin 2) ℚ E,
      (∀ x : 𝓞 E, x ∈ (𝔟 : Ideal (𝓞 E)) ↔
        ∃ a c : ℤ, (x : E) = (a : E) * b 0 + (c : E) * b 1) ∧
      (∀ a c : ℤ, (a, c) ≠ (0, 0) →
        ∃ x : 𝓞 E, x ≠ 0 ∧ x ∈ (𝔟 : Ideal (𝓞 E)) ∧
          (x : E) = (a : E) * b 0 + (c : E) * b 1) ∧
      |(Algebra.discr ℚ b : ℝ)| =
        ((Ideal.absNorm (𝔟 : Ideal (𝓞 E)) : ℝ) ^ 2) * ((NumberField.discr E).natAbs : ℝ) := by
  classical
  let I := FractionalIdeal.mk0 E 𝔟
  let b₀ := NumberField.basisOfFractionalIdeal E I
  let eFin : Module.Free.ChooseBasisIndex ℤ I ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b₀, hdeg])
  let b : Module.Basis (Fin 2) ℚ E := b₀.reindex eFin
  have hrange : Set.range b₀ = Set.range b := by
    ext y; simp only [b, Set.mem_range, Module.Basis.coe_reindex]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨eFin i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨eFin.symm j, hj⟩⟩
  have hmem_iff (x : E) : x ∈ (I : Set E) ↔ ∃ a c : ℤ, x = (a : E) * b 0 + (c : E) * b 1 := by
    rw [← NumberField.mem_span_basisOfFractionalIdeal E, hrange,
      Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, f 1, by rw [← hf, Fin.sum_univ_two]; simp [zsmul_eq_mul]⟩,
      fun ⟨a, c, hac⟩ ↦ ⟨![a, c], by rw [Fin.sum_univ_two]; simp [zsmul_eq_mul, ← hac]⟩⟩
  refine ⟨b, ?_, ?_, ?_⟩
  · intro x
    have hI : (x : E) ∈ (I : Set E) ↔ x ∈ (𝔟 : Ideal (𝓞 E)) := by
      simp only [I, FractionalIdeal.coe_mk0, SetLike.mem_coe, FractionalIdeal.mem_coeIdeal]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [show x = y from Subtype.ext hxy.symm],
        fun hx ↦ ⟨x, hx, rfl⟩⟩
    exact hI.symm.trans (hmem_iff (x : E))
  · intro a c hac
    have hI : (a : E) * b 0 + (c : E) * b 1 ∈ (I : Set E) := (hmem_iff _).mpr ⟨a, c, rfl⟩
    rw [FractionalIdeal.coe_mk0, SetLike.mem_coe, FractionalIdeal.mem_coeIdeal] at hI
    obtain ⟨x, hx𝔟, hx_eq⟩ := hI
    refine ⟨x, fun h0 ↦ ?_, hx𝔟, hx_eq⟩
    rw [h0, map_zero] at hx_eq
    have hlin : (a : ℚ) • b 0 + (c : ℚ) • b 1 = 0 := by
      simpa [Algebra.smul_def] using hx_eq.symm
    have ha0 : (a : ℚ) = 0 := by simpa using congrArg (fun z ↦ b.repr z 0) hlin
    have hc0 : (c : ℚ) = 0 := by simpa using congrArg (fun z ↦ b.repr z 1) hlin
    exact hac (Prod.ext (by exact_mod_cast ha0) (by exact_mod_cast hc0))
  · let e0 := (NumberField.integralBasis E).indexEquiv b₀
    let b' := b₀.reindex e0.symm
    have hdiscr_re : Algebra.discr ℚ b = Algebra.discr ℚ b' := by
      have heq : (b : Fin 2 → E) = b' ∘ (e0.trans eFin).symm := by
        ext i; simp [b, b', Module.Basis.reindex_apply]
      rw [heq, Algebra.discr_reindex]
    have hvec : (b' : _ → E) = (NumberField.integralBasis E) ᵥ*
        (((NumberField.integralBasis E).toMatrix b').map (algebraMap ℚ E)) := by
      ext j; simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Module.Basis.toMatrix_apply]
      conv_lhs => rw [← (NumberField.integralBasis E).sum_repr (b' j)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_comm]
    have hdiscr_mul : Algebra.discr ℚ b' =
        ((NumberField.integralBasis E).det b') ^ 2 * (NumberField.discr E : ℚ) := by
      conv_lhs => rw [hvec, Algebra.discr_of_matrix_vecMul]
      rw [Module.Basis.det_apply, ← NumberField.coe_discr E]
    have hdet_r : |(((NumberField.integralBasis E).det b' : ℚ) : ℝ)| =
        (Ideal.absNorm (𝔟 : Ideal (𝓞 E)) : ℝ) := by
      rw [← Rat.cast_abs, show b' = b₀.reindex e0.symm from rfl,
        NumberField.det_basisOfFractionalIdeal_eq_absNorm E I e0]
      simp [I, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
    rw [hdiscr_re, hdiscr_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow,
      hdet_r, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem absNorm_le_abs_norm_of_mem {E : Type*} [Field E] [NumberField E]
    (𝔟 : (Ideal (𝓞 E))⁰) {x : 𝓞 E} (hx : x ∈ (𝔟 : Ideal (𝓞 E))) (hx0 : x ≠ 0) :
    (Ideal.absNorm (𝔟 : Ideal (𝓞 E)) : ℝ) ≤ |(Algebra.norm ℚ (x : E) : ℝ)| := by
  have hdvd : Ideal.absNorm (𝔟 : Ideal (𝓞 E)) ∣ Ideal.absNorm (Ideal.span ({x} : Set (𝓞 E))) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have hpos : 0 < Ideal.absNorm (Ideal.span ({x} : Set (𝓞 E))) := by
    rw [Ideal.absNorm_span_singleton]
    refine Int.natAbs_pos.mpr fun h0 ↦ hx0 (Subtype.ext ?_)
    have hq : Algebra.norm ℚ (x : E) = 0 := by rw [← Algebra.coe_norm_int (K := E) x, h0]; simp
    exact (Algebra.norm_eq_zero_iff (R := ℚ) (S := E)).mp hq
  have hle : Ideal.absNorm (𝔟 : Ideal (𝓞 E)) ≤ (Algebra.norm ℤ x).natAbs := by
    simpa [Ideal.absNorm_span_singleton] using Nat.le_of_dvd hpos hdvd
  rw [← Algebra.coe_norm_int (K := E) x, Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast]
  exact_mod_cast hle

/-- Shared helper: a nonzero ideal `𝔞` in the inverse class of `𝔟` satisfies `𝔞 * 𝔟 = (x)`
for some nonzero `x ∈ 𝔟` with `|N(x)| = N(𝔞) * N(𝔟)`. -/
private theorem exists_principal_gen_of_class {E : Type*} [Field E] [NumberField E]
    {c : ClassGroup (𝓞 E)} {𝔟 : (Ideal (𝓞 E))⁰} (h𝔟 : ClassGroup.mk0 𝔟 = c⁻¹)
    {𝔞 : Ideal (𝓞 E)} (hne : 𝔞 ≠ 0)
    (hcl : ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hne⟩ = c) :
    ∃ x : 𝓞 E, x ≠ 0 ∧ x ∈ (𝔟 : Ideal (𝓞 E)) ∧
      𝔞 * (𝔟 : Ideal (𝓞 E)) = Ideal.span ({x} : Set (𝓞 E)) ∧
      |(Algebra.norm ℚ (x : E) : ℝ)| =
        (Ideal.absNorm 𝔞 : ℝ) * (Ideal.absNorm (𝔟 : Ideal (𝓞 E)) : ℝ) := by
  let 𝔞₀ : (Ideal (𝓞 E))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hne⟩
  have hinv : ClassGroup.mk0 𝔞₀ = (ClassGroup.mk0 𝔟)⁻¹ := by rw [h𝔟, inv_inv]; exact hcl
  obtain ⟨x, hx0, hspan⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hinv
  have hspan' : 𝔞 * (𝔟 : Ideal (𝓞 E)) = Ideal.span ({x} : Set (𝓞 E)) := hspan
  have h1 : (Algebra.norm ℤ x).natAbs = Ideal.absNorm 𝔞 * Ideal.absNorm (𝔟 : Ideal (𝓞 E)) := by
    rw [← Ideal.absNorm_span_singleton, ← hspan', map_mul]
  refine ⟨x, hx0, (hspan' ▸ Ideal.mul_le_right) (Ideal.subset_span rfl), hspan', ?_⟩
  rw [← Algebra.coe_norm_int (K := E) x, Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, h1, Nat.cast_mul]

/-- Class-wise bound for an imaginary quadratic field. -/
private theorem sum_inv_absNorm_class_le_imaginary {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) (hreal : NumberField.InfinitePlace.nrRealPlaces E = 0)
    (c : ClassGroup (𝓞 E)) (S_c : Finset (Ideal (𝓞 E)))
    (hSc : ∀ 𝔞 ∈ S_c, ∃ hne : 𝔞 ≠ 0,
      ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hne⟩ = c ∧
      Ideal.absNorm 𝔞 ≤ (NumberField.discr E).natAbs) :
    ∑ 𝔞 ∈ S_c, ((Ideal.absNorm 𝔞 : ℝ))⁻¹ ≤ 112 := by
  classical
  set D : ℕ := (NumberField.discr E).natAbs
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  obtain ⟨𝔟, h𝔟⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨b, hb_mem, hb_ex, hb_discr⟩ := exists_ideal_fin2_basis hdeg 𝔟
  have hcard_emb : Fintype.card (E →+* ℂ) = 2 := by rw [NumberField.Embeddings.card, hdeg]
  have htot : NumberField.IsTotallyComplex E := NumberField.nrRealPlaces_eq_zero_iff.mp hreal
  obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := Fintype.card_pos_iff.mp (by omega)
  have hσ_ne : NumberField.ComplexEmbedding.conjugate σ ≠ σ := fun heq ↦
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (htot.isComplex _))
      (NumberField.InfinitePlace.isReal_mk_iff.mpr
        (NumberField.ComplexEmbedding.isReal_iff.mpr heq))
  have huniv_emb : (Finset.univ : Finset (E →+* ℂ)) =
      {σ, NumberField.ComplexEmbedding.conjugate σ} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hσ_ne.symm, hcard_emb])).symm
  have hnorm_eq (x : E) : |(Algebra.norm ℚ x : ℝ)| = normSq2 ((σ x).re, (σ x).im) := by
    have hprod' : (algebraMap ℚ ℂ) (Algebra.norm ℚ x) = ∏ τ : E →+* ℂ, τ x :=
      (Algebra.norm_eq_prod_embeddings ℚ ℂ x).trans
        (Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ).symm
          (fun φ ↦ φ x) (fun τ ↦ τ x) (fun _ ↦ rfl))
    rw [huniv_emb, Finset.prod_pair hσ_ne.symm,
      NumberField.ComplexEmbedding.conjugate_coe_eq] at hprod'
    have hmul : (σ x) * starRingEnd ℂ (σ x) = ((normSq2 ((σ x).re, (σ x).im) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [normSq2, sq]
      · simp [normSq2, sq]; ring
    have hre : (Algebra.norm ℚ x : ℝ) = normSq2 ((σ x).re, (σ x).im) :=
      Complex.ofReal_injective (by rw [← hmul, ← hprod']; simp)
    rw [hre, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  let u₁ : ℝ × ℝ := ((σ (b 0)).re, (σ (b 0)).im)
  let u₂ : ℝ × ℝ := ((σ (b 1)).re, (σ (b 1)).im)
  set M : ℝ := (Ideal.absNorm (𝔟 : Ideal (𝓞 E)) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors 𝔟)
  have hV_eq : |det2 u₁ u₂| = (1 / 2) * Real.sqrt (D : ℝ) * M := by
    let eEmb : Fin 2 ≃ (E →+* ℂ) :=
      { toFun := fun i ↦ if i = 0 then σ else NumberField.ComplexEmbedding.conjugate σ
        invFun := fun τ ↦ if τ = σ then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hσ_ne]
        right_inv := fun τ ↦ by
          have hmem : τ ∈ ({σ, NumberField.ComplexEmbedding.conjugate σ} : Finset _) := by
            rw [← huniv_emb]; exact Finset.mem_univ τ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> simp [hσ_ne] }
    let eAlg : Fin 2 ≃ (E →ₐ[ℚ] ℂ) := eEmb.trans (RingHom.equivRatAlgHom E ℂ)
    have hdiscr_c := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b eAlg
    have hdet_mat : (Algebra.embeddingsMatrixReindex ℚ ℂ b eAlg).det =
        (-2 * Complex.I) * (det2 u₁ u₂ : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Algebra.embeddingsMatrix_apply, Equiv.symm_symm, eAlg, Equiv.trans_apply,
        RingHom.equivRatAlgHom_apply, eEmb, Equiv.coe_fn_mk, ↓reduceIte]
      apply Complex.ext
      · simp [det2, u₁, u₂]
      · simp [det2, u₁, u₂]; ring
    have hnorm_sq : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖ = 4 * (det2 u₁ u₂) ^ 2 := by
      rw [hdiscr_c, hdet_mat, norm_pow, norm_mul, norm_mul,
        show ‖(-2 : ℂ)‖ = 2 by simp, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]; norm_num
    have hnorm_lhs : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖ = M ^ 2 * (D : ℝ) := by
      rw [show (algebraMap ℚ ℂ) (Algebra.discr ℚ b) = ((Algebra.discr ℚ b : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_eq_abs, hb_discr]
    have hsq : (2 * |det2 u₁ u₂|) ^ 2 = (Real.sqrt (D : ℝ) * M) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by linarith)]; linarith
    linarith [(sq_eq_sq₀ (by positivity) (by positivity)).mp hsq]
  have hmin : ∀ a c : ℤ, (a, c) ≠ (0, 0) → M ≤ normSq2 (linComb2 u₁ u₂ a c) := fun a c hac ↦ by
    obtain ⟨x, hx0, hx𝔟, hx_eq⟩ := hb_ex a c hac
    rw [show linComb2 u₁ u₂ a c = ((σ (x : E)).re, (σ (x : E)).im) by
      rw [hx_eq]; ext <;> simp [linComb2, u₁, u₂], ← hnorm_eq]
    exact absNorm_le_abs_norm_of_mem 𝔟 hx𝔟 hx0
  have hex_gen (𝔞 : Ideal (𝓞 E)) (h𝔞 : 𝔞 ∈ S_c) :
      ∃ p : ℤ × ℤ, p ≠ (0, 0) ∧
        (∃ x : 𝓞 E, 𝔞 * (𝔟 : Ideal (𝓞 E)) = Ideal.span ({x} : Set (𝓞 E)) ∧
          (x : E) = (p.1 : E) * b 0 + (p.2 : E) * b 1) ∧
        normSq2 (linComb2 u₁ u₂ p.1 p.2) = (Ideal.absNorm 𝔞 : ℝ) * M := by
    obtain ⟨hne, hcl, _⟩ := hSc 𝔞 h𝔞
    obtain ⟨x, hx0, hx𝔟, hspan, hnx⟩ := exists_principal_gen_of_class h𝔟 hne hcl
    obtain ⟨a, c, hac⟩ := (hb_mem x).mp hx𝔟
    have hp0 : (a, c) ≠ (0, 0) := fun hp ↦ by
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at hac; exact hx0 (Subtype.ext hac)
    refine ⟨(a, c), hp0, ⟨x, hspan, hac⟩, ?_⟩
    rw [show linComb2 u₁ u₂ a c = ((σ (x : E)).re, (σ (x : E)).im) by
      rw [hac]; ext <;> simp [linComb2, u₁, u₂], ← hnorm_eq, hnx]
  choose gen hgen_ne hgen_ex hgen_norm using hex_gen
  let S : Finset (ℤ × ℤ) := S_c.attach.image fun 𝔞 ↦ gen 𝔞.val 𝔞.property
  have hsum_eq : ∑ 𝔞 ∈ S_c, ((Ideal.absNorm 𝔞 : ℝ))⁻¹ =
      ∑ p ∈ S, M / normSq2 (linComb2 u₁ u₂ p.1 p.2) := by
    rw [← Finset.sum_attach S_c, Finset.sum_image fun ⟨𝔞₁, h₁⟩ _ ⟨𝔞₂, h₂⟩ _ heq ↦ by
      obtain ⟨x₁, hs₁, he₁⟩ := hgen_ex 𝔞₁ h₁; obtain ⟨x₂, hs₂, he₂⟩ := hgen_ex 𝔞₂ h₂
      have hx_eq : x₁ = x₂ := Subtype.ext (he₁.trans (heq ▸ he₂.symm))
      exact Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero 𝔟)
        (by rw [hs₁, hs₂, hx_eq]))]
    refine Finset.sum_congr rfl fun ⟨𝔞, h𝔞⟩ _ ↦ ?_
    rw [hgen_norm 𝔞 h𝔞]; field_simp [hM_pos.ne']
  rw [hsum_eq]
  have hlat := sum_inv_normSq_le_of_lattice2D u₁ u₂ (by rw [hV_eq]; positivity) hM_pos
    hD_ge1 hmin S fun p hp ↦ by
      obtain ⟨⟨𝔞, h𝔞⟩, _, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨hgen_ne 𝔞 h𝔞, ?_⟩
      rw [hgen_norm 𝔞 h𝔞]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hSc 𝔞 h𝔞).2.2) hM_pos.le
  rw [hV_eq] at hlat
  have hsimp : Real.sqrt (D : ℝ) * (M / (1 / 2 * Real.sqrt (D : ℝ) * M)) = 2 := by
    have hsD : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hM_pos.ne', hsD]
  linarith

/-- Class-wise bound for a real quadratic field. -/
private theorem sum_inv_absNorm_class_le_real {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) (hcmplx : NumberField.InfinitePlace.nrComplexPlaces E = 0)
    (c : ClassGroup (𝓞 E)) (S_c : Finset (Ideal (𝓞 E)))
    (hSc : ∀ 𝔞 ∈ S_c, ∃ hne : 𝔞 ≠ 0,
      ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hne⟩ = c ∧
      Ideal.absNorm 𝔞 ≤ (NumberField.discr E).natAbs) :
    ∑ 𝔞 ∈ S_c, ((Ideal.absNorm 𝔞 : ℝ))⁻¹ ≤
      1360 * (1 + 1 / quadRegMin) * NumberField.Units.regulator E := by
  classical
  set D : ℕ := (NumberField.discr E).natAbs
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  obtain ⟨𝔟, h𝔟⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨b, hb_mem, hb_ex, hb_discr⟩ := exists_ideal_fin2_basis hdeg 𝔟
  have htot : NumberField.IsTotallyReal E := NumberField.nrComplexPlaces_eq_zero_iff.mp hcmplx
  have hcard_emb : Fintype.card (E →+* ℂ) = 2 := by rw [NumberField.Embeddings.card, hdeg]
  let eEmb : Fin 2 ≃ (E →+* ℂ) := (Fintype.equivFinOfCardEq hcard_emb).symm
  let σ₁ : E →+* ℂ := eEmb 0
  let σ₂ : E →+* ℂ := eEmb 1
  have hσ_ne : σ₁ ≠ σ₂ := fun h ↦ by have := eEmb.injective h; simp at this
  have huniv_emb : (Finset.univ : Finset (E →+* ℂ)) = {σ₁, σ₂} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hσ_ne, hcard_emb])).symm
  have him0 (σ : E →+* ℂ) (x : E) : (σ x).im = 0 := by
    have hr := NumberField.InfinitePlace.isReal_mk_iff.mp
      (htot.isReal (NumberField.InfinitePlace.mk σ))
    exact Complex.conj_eq_iff_im.mp (by
      rw [← NumberField.ComplexEmbedding.conjugate_coe_eq]
      exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hr) x)
  have hre_mul (σ : E →+* ℂ) (x y : E) : (σ (x * y)).re = (σ x).re * (σ y).re := by
    rw [map_mul, Complex.mul_re, him0 σ x, him0 σ y]; ring
  have hre_zpow (σ : E →+* ℂ) (x : E) (n : ℤ) : |(σ (x ^ n)).re| = |(σ x).re| ^ n := by
    have hnorm (z : E) : |(σ z).re| = ‖σ z‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real,
        show ((σ z).re : ℂ) = σ z from Complex.ext rfl (him0 σ z).symm]
    rw [hnorm, hnorm, map_zpow₀, norm_zpow]
  have hnorm_eq (x : E) : |(Algebra.norm ℚ x : ℝ)| = |(σ₁ x).re * (σ₂ x).re| := by
    have hprod := (Algebra.norm_eq_prod_embeddings ℚ ℂ x).trans
      (Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ).symm
        (fun φ ↦ φ x) (fun τ ↦ τ x) (fun _ ↦ rfl))
    rw [huniv_emb, Finset.prod_pair hσ_ne] at hprod
    have h1 := congrArg Complex.re hprod
    simp only [Complex.mul_re, him0 σ₁ x, him0 σ₂ x, mul_zero, sub_zero] at h1
    rw [show (Algebra.norm ℚ x : ℝ) = (σ₁ x).re * (σ₂ x).re by simpa using h1]
  let u₁ : ℝ × ℝ := ((σ₁ (b 0)).re, (σ₂ (b 0)).re)
  let u₂ : ℝ × ℝ := ((σ₁ (b 1)).re, (σ₂ (b 1)).re)
  set M : ℝ := (Ideal.absNorm (𝔟 : Ideal (𝓞 E)) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors 𝔟)
  have hV_eq : |det2 u₁ u₂| = 1 * Real.sqrt (D : ℝ) * M := by
    let eAlg : Fin 2 ≃ (E →ₐ[ℚ] ℂ) := eEmb.trans (RingHom.equivRatAlgHom E ℂ)
    have hdiscr_c := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b eAlg
    have hdet_mat : (Algebra.embeddingsMatrixReindex ℚ ℂ b eAlg).det = (det2 u₁ u₂ : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Algebra.embeddingsMatrix_apply, Equiv.symm_symm, eAlg, Equiv.trans_apply,
        RingHom.equivRatAlgHom_apply]
      apply Complex.ext
      · simp [det2, u₁, u₂, σ₁, σ₂, him0]
      · simp [det2, u₁, u₂, σ₁, σ₂, him0]
    have hnorm_sq : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖ = (det2 u₁ u₂) ^ 2 := by
      rw [hdiscr_c, hdet_mat, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm_lhs : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖ = M ^ 2 * (D : ℝ) := by
      rw [show (algebraMap ℚ ℂ) (Algebra.discr ℚ b) = ((Algebra.discr ℚ b : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_eq_abs, hb_discr]
    have hsq : |det2 u₁ u₂| ^ 2 = (1 * Real.sqrt (D : ℝ) * M) ^ 2 := by
      rw [sq_abs, one_mul, mul_pow, Real.sq_sqrt (by linarith)]; linarith
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  set R_E : ℝ := NumberField.Units.regulator E
  have hR_pos : 0 < R_E := NumberField.Units.regulator_pos E
  have hrank : NumberField.Units.rank E = 1 := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank E
    have := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
    rw [NumberField.Units.rank]; omega
  obtain ⟨u₀, hu₀⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hrank
  let w₁ : NumberField.InfinitePlace E := NumberField.InfinitePlace.mk σ₁
  have hreg_u₀ : R_E = |Real.log (|(σ₁ (u₀ : E)).re|)| := by
    have h := NumberField.Units.regulator_eq_mult_abs_log_of_rank_eq_one hrank u₀ hu₀ w₁
    have hnorm1 : ‖σ₁ (u₀ : E)‖ = |(σ₁ (u₀ : E)).re| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real,
        show ((σ₁ (u₀ : E)).re : ℂ) = σ₁ (u₀ : E) from Complex.ext rfl (him0 σ₁ _).symm]
    rw [(htot.isReal w₁).mult_eq_one, Nat.cast_one, one_mul, NumberField.InfinitePlace.apply,
      hnorm1] at h
    exact h
  let ε : (𝓞 E)ˣ := if 1 < |(σ₁ (u₀ : E)).re| then u₀ else u₀⁻¹
  have hε_log1 : Real.log |(σ₁ (ε : E)).re| = R_E := by
    by_cases hgt : 1 < |(σ₁ (u₀ : E)).re|
    · simp only [ε, hgt, ↓reduceIte]; rw [hreg_u₀, abs_of_pos (Real.log_pos hgt)]
    · simp only [ε, hgt, ↓reduceIte]
      have hmul1 : (((u₀ : (𝓞 E)ˣ) : 𝓞 E) : E) * (((u₀⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) = 1 := by
        have h : ((u₀ : 𝓞 E) * ((u₀⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : 𝓞 E) = 1 := Units.mul_inv u₀
        exact_mod_cast congrArg (algebraMap (𝓞 E) E) h
      have hcoe : (((u₀⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) = ((u₀ : E))⁻¹ := eq_inv_of_mul_eq_one_right hmul1
      have hinv : |(σ₁ (((u₀⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E)).re| = |(σ₁ (u₀ : E)).re|⁻¹ := by
        rw [hcoe, ← zpow_neg_one, hre_zpow, zpow_neg_one]
      rw [hinv, Real.log_inv, hreg_u₀,
        abs_of_nonpos (Real.log_nonpos (abs_nonneg _) (not_lt.mp hgt))]
  have hε_ratio : Real.log (|(σ₁ (ε : E)).re| / |(σ₂ (ε : E)).re|) = 2 * R_E := by
    have hprod : |(σ₁ (ε : E)).re| * |(σ₂ (ε : E)).re| = 1 := by
      have h1 : Algebra.norm ℤ (ε : 𝓞 E) * Algebra.norm ℤ ((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have habs1 : |Algebra.norm ℤ (ε : 𝓞 E)| = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, h1⟩) with h | h <;> simp [h]
      rw [← abs_mul, ← hnorm_eq (ε : E), ← Algebra.coe_norm_int (K := E) (ε : 𝓞 E),
        Rat.cast_intCast, ← Int.cast_abs, habs1, Int.cast_one]
    rw [eq_inv_of_mul_eq_one_right hprod, div_inv_eq_mul, ← sq, Real.log_pow, hε_log1]; ring
  let K : ℕ := ⌈R_E⌉₊
  have hex_gen (𝔞 : Ideal (𝓞 E)) (h𝔞 : 𝔞 ∈ S_c) :
      ∃ (k : ℕ) (p : ℤ × ℤ), k < K ∧ p ≠ (0, 0) ∧
        (∃ x : 𝓞 E, 𝔞 * (𝔟 : Ideal (𝓞 E)) = Ideal.span ({x} : Set (𝓞 E)) ∧
          (x : E) = (p.1 : E) * b 0 + (p.2 : E) * b 1 ∧
          |(σ₁ (x : E)).re * (σ₂ (x : E)).re| = (Ideal.absNorm 𝔞 : ℝ) * M ∧
          2 * (k : ℝ) ≤ Real.log (|(σ₁ (x : E)).re| / |(σ₂ (x : E)).re|) ∧
          Real.log (|(σ₁ (x : E)).re| / |(σ₂ (x : E)).re|) < 2 * ((k : ℝ) + 1)) := by
    obtain ⟨hne, hcl, _⟩ := hSc 𝔞 h𝔞
    obtain ⟨x₀, hx₀0, _, hspan₀, hnx₀⟩ := exists_principal_gen_of_class h𝔟 hne hcl
    have hpos_emb (z : 𝓞 E) (hz : z ≠ 0) : 0 < |(σ₁ (z : E)).re| ∧ 0 < |(σ₂ (z : E)).re| := by
      constructor <;> rw [abs_pos] <;> intro h0
      · exact hz (Subtype.ext ((map_eq_zero σ₁).mp (Complex.ext h0 (him0 σ₁ _))))
      · exact hz (Subtype.ext ((map_eq_zero σ₂).mp (Complex.ext h0 (him0 σ₂ _))))
    let n : ℤ := ⌊Real.log (|(σ₁ (x₀ : E)).re| / |(σ₂ (x₀ : E)).re|) / (2 * R_E)⌋
    let u : (𝓞 E)ˣ := ε ^ (-n)
    let x : 𝓞 E := (u : 𝓞 E) * x₀
    have hspan : 𝔞 * (𝔟 : Ideal (𝓞 E)) = Ideal.span ({x} : Set (𝓞 E)) := by
      rw [hspan₀, Ideal.span_singleton_eq_span_singleton]; exact ⟨u, mul_comm _ _⟩
    obtain ⟨a, c, hac⟩ := (hb_mem x).mp ((hspan ▸ Ideal.mul_le_right) (Ideal.subset_span rfl))
    have hx0 : x ≠ 0 := mul_ne_zero (Units.ne_zero u) hx₀0
    have hp0 : (a, c) ≠ (0, 0) := fun hp ↦ by
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at hac; exact hx0 (Subtype.ext hac)
    have hlog_x : Real.log (|(σ₁ (x : E)).re| / |(σ₂ (x : E)).re|) =
        Real.log (|(σ₁ (x₀ : E)).re| / |(σ₂ (x₀ : E)).re|) - (n : ℝ) * (2 * R_E) := by
      have hu : ((u : 𝓞 E) : E) = ((ε : E)) ^ (-n) := by
        let φu := Units.map (algebraMap (𝓞 E) E).toMonoidHom
        have h1 : (φu (ε ^ (-n)) : E) = ((φu ε : Eˣ) : E) ^ (-n) := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val]
        exact h1
      have hx_coe : (x : E) = ((ε : E)) ^ (-n) * (x₀ : E) := by simp [x, hu]
      have hε_div_pos : 0 < |(σ₁ (ε : E)).re| / |(σ₂ (ε : E)).re| :=
        div_pos (hpos_emb (ε : 𝓞 E) (Units.ne_zero ε)).1 (hpos_emb (ε : 𝓞 E) (Units.ne_zero ε)).2
      rw [hx_coe, hre_mul, hre_mul, abs_mul, abs_mul, hre_zpow, hre_zpow, mul_div_mul_comm,
        ← div_zpow, Real.log_mul (zpow_pos hε_div_pos _).ne'
          (div_pos (hpos_emb x₀ hx₀0).1 (hpos_emb x₀ hx₀0).2).ne',
        Real.log_zpow, hε_ratio, Int.cast_neg]; ring
    set lx : ℝ := Real.log (|(σ₁ (x : E)).re| / |(σ₂ (x : E)).re|)
    have hlog_lo : 0 ≤ lx := by
      have hf := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R_E)).mp
        (Int.floor_le (Real.log (|(σ₁ (x₀ : E)).re| / |(σ₂ (x₀ : E)).re|) / (2 * R_E)))
      rw [hlog_x]; linarith
    have hlog_hi : lx < 2 * R_E := by
      have hf := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R_E)).mp
        (Int.lt_floor_add_one (Real.log (|(σ₁ (x₀ : E)).re| / |(σ₂ (x₀ : E)).re|) / (2 * R_E)))
      rw [hlog_x]; linarith
    let k : ℕ := ⌊lx / 2⌋₊
    have hk_lt : k < K := by
      have h1 : (k : ℝ) ≤ lx / 2 := Nat.floor_le (by linarith)
      have h2 : R_E ≤ (K : ℝ) := Nat.le_ceil R_E
      exact_mod_cast (show (k : ℝ) < (K : ℝ) by linarith)
    have hprod_x : |(σ₁ (x : E)).re * (σ₂ (x : E)).re| = (Ideal.absNorm 𝔞 : ℝ) * M := by
      rw [← hnorm_eq, ← Algebra.coe_norm_int (K := E) x, Rat.cast_intCast, ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast, ← Ideal.absNorm_span_singleton, ← hspan, map_mul,
        Nat.cast_mul]
    exact ⟨k, (a, c), hk_lt, hp0, ⟨x, hspan, hac, hprod_x,
      by linarith [Nat.floor_le (show 0 ≤ lx / 2 by linarith)],
      by linarith [Nat.lt_floor_add_one (lx / 2)]⟩⟩
  choose sec gen hsec_lt hgen_ne hgen_ex using hex_gen
  have hsector (k : ℕ) :
      ∑ 𝔞 ∈ S_c.attach.filter (fun 𝔞 ↦ sec 𝔞.val 𝔞.property =
        k), ((Ideal.absNorm 𝔞.val : ℝ))⁻¹ ≤ 1360 := by
    let fk : ℝ := Real.exp (-(k : ℝ))
    let gk : ℝ := Real.exp (k : ℝ)
    have hfg : fk * gk = 1 := by simp [fk, gk, ← Real.exp_add]
    let u₁k : ℝ × ℝ := (fk * u₁.1, gk * u₁.2)
    let u₂k : ℝ × ℝ := (fk * u₂.1, gk * u₂.2)
    have hVk : |det2 u₁k u₂k| = 1 * Real.sqrt (D : ℝ) * M := by
      rw [show det2 u₁k u₂k = (fk * gk) * det2 u₁ u₂ by simp only [u₁k, u₂k, det2]; ring,
        hfg, one_mul, hV_eq]
    have hmin_k (a c : ℤ) (hac : (a, c) ≠ (0, 0)) : M ≤ normSq2 (linComb2 u₁k u₂k a c) := by
      obtain ⟨x, hx0, hx𝔟, hx_eq⟩ := hb_ex a c hac
      rw [show linComb2 u₁k u₂k a c = (fk * (σ₁ (x : E)).re, gk * (σ₂ (x : E)).re) by
        rw [hx_eq]; ext <;> simp [linComb2, u₁k, u₂k, u₁, u₂] <;> ring]
      have hpr : |(fk * (σ₁ (x : E)).re) * (gk * (σ₂ (x : E)).re)| =
          |(σ₁ (x : E)).re * (σ₂ (x : E)).re| := by
        rw [show (fk * (σ₁ (x : E)).re) * (gk * (σ₂ (x : E)).re) =
          (fk * gk) * ((σ₁ (x : E)).re * (σ₂ (x : E)).re) by ring, hfg, one_mul]
      have hMle := absNorm_le_abs_norm_of_mem 𝔟 hx𝔟 hx0; rw [hnorm_eq] at hMle
      simp only [normSq2]
      nlinarith [sq_nonneg (|fk * (σ₁ (x : E)).re| - |gk * (σ₂ (x : E)).re|),
        sq_abs (fk * (σ₁ (x : E)).re), sq_abs (gk * (σ₂ (x : E)).re),
        abs_mul (fk * (σ₁ (x : E)).re) (gk * (σ₂ (x : E)).re)]
    let Fk := S_c.attach.filter (fun 𝔞 ↦ sec 𝔞.val 𝔞.property = k)
    let Sk : Finset (ℤ × ℤ) := Fk.image fun 𝔞 ↦ gen 𝔞.val 𝔞.property
    have hnorm_sector (𝔞 : {x // x ∈ S_c}) (h𝔞 : 𝔞 ∈ Fk) :
        normSq2 (linComb2 u₁k u₂k (gen 𝔞.val 𝔞.property).1 (gen 𝔞.val 𝔞.property).2) ≤
          10 * ((Ideal.absNorm 𝔞.val : ℝ) * M) := by
      obtain ⟨x, _, hac, hprod, hlo, hhi⟩ := hgen_ex 𝔞.val 𝔞.property
      rw [(Finset.mem_filter.mp h𝔞).2] at hlo hhi
      rw [show linComb2 u₁k u₂k (gen 𝔞.val 𝔞.property).1 (gen 𝔞.val 𝔞.property).2 =
          (fk * (σ₁ (x : E)).re, gk * (σ₂ (x : E)).re) by
        rw [hac]; ext <;> simp [linComb2, u₁k, u₂k, u₁, u₂] <;> ring]
      set y₁ : ℝ := |fk * (σ₁ (x : E)).re|
      set y₂ : ℝ := |gk * (σ₂ (x : E)).re|
      have hpr : y₁ * y₂ = (Ideal.absNorm 𝔞.val : ℝ) * M := by
        dsimp only [y₁, y₂]; rw [← abs_mul,
          show (fk * (σ₁ (x : E)).re) * (gk * (σ₂ (x : E)).re) =
            (fk * gk) * ((σ₁ (x : E)).re * (σ₂ (x : E)).re) by ring, hfg, one_mul, hprod]
      have hpr_pos : 0 < y₁ * y₂ := by
        rw [hpr]; exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
          (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨𝔞.val,
            mem_nonZeroDivisors_of_ne_zero (hSc 𝔞.val 𝔞.property).1⟩))) hM_pos
      have hy1_pos : 0 < y₁ := pos_of_mul_pos_left hpr_pos (abs_nonneg _)
      have hy2_pos : 0 < y₂ := pos_of_mul_pos_right hpr_pos (abs_nonneg _)
      have hrat_eq : y₁ / y₂ =
          Real.exp (Real.log (|(σ₁ (x : E)).re| / |(σ₂ (x : E)).re|) - 2 * (k : ℝ)) := by
        have hx1 : 0 < |(σ₁ (x : E)).re| := pos_of_mul_pos_right
          (by simpa [y₁, fk, abs_mul, abs_of_pos (Real.exp_pos _)] using hy1_pos)
          (Real.exp_pos _).le
        have hx2 : 0 < |(σ₂ (x : E)).re| := pos_of_mul_pos_right
          (by simpa [y₂, gk, abs_mul, abs_of_pos (Real.exp_pos _)] using hy2_pos)
          (Real.exp_pos _).le
        rw [Real.exp_sub, Real.exp_log (div_pos hx1 hx2)]
        dsimp only [y₁, y₂, fk, gk]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          mul_div_mul_comm, ← Real.exp_sub, show -(k : ℝ) - (k : ℝ) = -(2 * (k : ℝ)) by ring,
          Real.exp_neg]; ring
      have hy2_le : y₂ ≤ y₁ :=
        (one_le_div hy2_pos).mp (hrat_eq ▸ Real.one_le_exp (by linarith))
      have hy1_le : y₁ ≤ 9 * y₂ := (div_le_iff₀ hy2_pos).mp <| by
        have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have he2 : Real.exp 2 ≤ 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
        exact (hrat_eq.trans_le (Real.exp_le_exp.mpr (by linarith))).trans he2
      have hsq_eq : normSq2 (fk * (σ₁ (x : E)).re, gk * (σ₂ (x : E)).re) = y₁ ^ 2 + y₂ ^ 2 := by
        simp only [normSq2, y₁, y₂, sq_abs]
      rw [hsq_eq]; nlinarith
    have hsum_le : ∑ 𝔞 ∈ Fk, ((Ideal.absNorm 𝔞.val : ℝ))⁻¹ ≤
        10 * ∑ p ∈ Sk, M / normSq2 (linComb2 u₁k u₂k p.1 p.2) := by
      rw [Finset.mul_sum, Finset.sum_image fun ⟨𝔞₁, h₁⟩ _ ⟨𝔞₂, h₂⟩ _ heq ↦ by
        obtain ⟨x₁, hs₁, he₁, _⟩ := hgen_ex 𝔞₁ h₁; obtain ⟨x₂, hs₂, he₂, _⟩ := hgen_ex 𝔞₂ h₂
        have hx_eq : x₁ = x₂ := Subtype.ext (he₁.trans (heq ▸ he₂.symm))
        exact Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero 𝔟)
          (by rw [hs₁, hs₂, hx_eq]))]
      refine Finset.sum_le_sum fun 𝔞 h𝔞 ↦ ?_
      have hnorm_pos := hM_pos.trans_le (hmin_k _ _ (hgen_ne 𝔞.val 𝔞.property))
      have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔞.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨𝔞.val,
          mem_nonZeroDivisors_of_ne_zero (hSc 𝔞.val 𝔞.property).1⟩))
      rw [inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ hNpos hnorm_pos, one_mul]
      linarith [hnorm_sector 𝔞 h𝔞]
    have hlat := sum_inv_normSq_le_of_lattice2D u₁k u₂k (R := 10 * (D : ℝ))
      (by rw [hVk]; positivity) hM_pos (by linarith) hmin_k Sk fun p hp ↦ by
        obtain ⟨𝔞, h𝔞, rfl⟩ := Finset.mem_image.mp hp
        refine ⟨hgen_ne 𝔞.val 𝔞.property, (hnorm_sector 𝔞 h𝔞).trans ?_⟩
        have hNle : (Ideal.absNorm 𝔞.val : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast (hSc 𝔞.val 𝔞.property).2.2
        nlinarith
    rw [hVk, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)] at hlat
    have hsimp : Real.sqrt 10 * Real.sqrt (D : ℝ) * (M / (1 * Real.sqrt (D : ℝ) * M)) =
        Real.sqrt 10 := by
      have hsD : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hM_pos.ne', hsD]
    have hs10 : Real.sqrt 10 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have htotal : ∑ 𝔞 ∈ S_c, ((Ideal.absNorm 𝔞 : ℝ))⁻¹ ≤ 1360 * (K : ℝ) := by
    rw [← Finset.sum_attach S_c, ← Finset.sum_fiberwise_of_maps_to
      (fun 𝔞 _ ↦ Finset.mem_range.mpr (hsec_lt 𝔞.val 𝔞.property))]
    exact (Finset.sum_le_sum fun k _ ↦ hsector k).trans (by simp [mul_comm])
  have hK_le : (K : ℝ) ≤ (1 + 1 / quadRegMin) * R_E := by
    have hceil : (K : ℝ) < R_E + 1 := Nat.ceil_lt_add_one hR_pos.le
    have h1le : (1 : ℝ) ≤ (1 / quadRegMin) * R_E := by
      rw [one_div, inv_mul_eq_div, one_le_div quadRegMin_pos]; exact quadRegMin_le_regulator hdeg
    nlinarith
  nlinarith

private noncomputable def quadIdealSumConst : ℝ := 1360 * (1 + 1 / quadRegMin)

private theorem quadIdealSumConst_pos : 0 < quadIdealSumConst := by
  dsimp only [quadIdealSumConst]; have := quadRegMin_pos; positivity

/-- **Quadratic ideal-norm sum bound**: for any quadratic field `E` with `D = |d_E|`,
`∑_{n=1}^D r_E(n) / n ≤ quadIdealSumConst * classNumber E * regulator E`. -/
private theorem sum_dedekindZetaCoeff_div_le {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) :
    ∑ n ∈ Finset.Icc 1 (NumberField.discr E).natAbs,
        (TauCeti.dedekindZetaCoeff E n : ℝ) / (n : ℝ) ≤
      quadIdealSumConst * (NumberField.classNumber E : ℝ) * NumberField.Units.regulator E := by
  classical
  set D : ℕ := (NumberField.discr E).natAbs
  let Iset : Finset ((Ideal (𝓞 E))⁰) := (Finset.Icc 1 D).biUnion (Ideal.absNormFiber (𝓞 E))
  have hsum_ideals :
      ∑ n ∈ Finset.Icc 1 D, (TauCeti.dedekindZetaCoeff E n : ℝ) / (n : ℝ) =
        ∑ 𝔞 ∈ Iset, ((Ideal.absNorm (𝔞 : Ideal (𝓞 E)) : ℝ))⁻¹ := by
    rw [Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦ Finset.disjoint_left.mpr fun 𝔞 h1 h2 ↦
      hne ((Ideal.mem_absNormFiber.mp h1).symm.trans (Ideal.mem_absNormFiber.mp h2))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    rw [← TauCeti.card_absNormFiber_eq_dedekindZetaCoeff E hn0, div_eq_mul_inv,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun 𝔞 h𝔞 ↦ by rw [Ideal.mem_absNormFiber.mp h𝔞]
  rw [hsum_ideals, ← Finset.sum_fiberwise_of_maps_to (g := ClassGroup.mk0) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hclass_bound (c : ClassGroup (𝓞 E)) :
      ∑ 𝔞 ∈ Iset.filter (fun 𝔞 ↦ ClassGroup.mk0 𝔞 = c),
          ((Ideal.absNorm (𝔞 : Ideal (𝓞 E)) : ℝ))⁻¹ ≤
        quadIdealSumConst * NumberField.Units.regulator E := by
    let S_c : Finset (Ideal (𝓞 E)) :=
      (Iset.filter (fun 𝔞 ↦ ClassGroup.mk0 𝔞 = c)).image Subtype.val
    rw [(Finset.sum_image (f := fun 𝔞 : Ideal (𝓞 E) ↦ ((Ideal.absNorm 𝔞 : ℝ))⁻¹)
      (fun _ _ _ _ h ↦ Subtype.ext h)).symm]
    have hSc : ∀ 𝔞 ∈ S_c, ∃ hne : 𝔞 ≠ 0,
        ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero hne⟩ = c ∧ Ideal.absNorm 𝔞 ≤ D := by
      intro 𝔞 h𝔞; obtain ⟨𝔞₀, hmem, rfl⟩ := Finset.mem_image.mp h𝔞
      obtain ⟨hI, hcl⟩ := Finset.mem_filter.mp hmem
      obtain ⟨n, hn, hfib⟩ := Finset.mem_biUnion.mp hI
      exact ⟨nonZeroDivisors.coe_ne_zero 𝔞₀, hcl,
        (Ideal.mem_absNormFiber.mp hfib).le.trans (Finset.mem_Icc.mp hn).2⟩
    have hsig := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank E
    rcases (show NumberField.InfinitePlace.nrRealPlaces E = 0 ∨
        NumberField.InfinitePlace.nrComplexPlaces E = 0 by omega) with hr0 | hc0
    · have hrank0 : NumberField.Units.rank E = 0 := by
        have := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
        rw [NumberField.Units.rank]; omega
      have hC_ge : 112 ≤ quadIdealSumConst := by
        dsimp only [quadIdealSumConst]; have := quadRegMin_pos; nlinarith [div_pos zero_lt_one this]
      rw [NumberField.Units.regulator_eq_one_of_rank_eq_zero E hrank0, mul_one]
      exact (sum_inv_absNorm_class_le_imaginary hdeg hr0 c S_c hSc).trans hC_ge
    · exact sum_inv_absNorm_class_le_real hdeg hc0 c S_c hSc
  calc ∑ c : ClassGroup (𝓞 E),
          ∑ 𝔞 ∈ Iset.filter (fun 𝔞 ↦ ClassGroup.mk0 𝔞 = c),
            ((Ideal.absNorm (𝔞 : Ideal (𝓞 E)) : ℝ))⁻¹
      ≤ ∑ _c : ClassGroup (𝓞 E), (quadIdealSumConst * NumberField.Units.regulator E) :=
        Finset.sum_le_sum fun c _ ↦ hclass_bound c
    _ = quadIdealSumConst * (NumberField.classNumber E : ℝ) * NumberField.Units.regulator E := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NumberField.classNumber]; ring

end QuadraticIdealSum

/-- **Quadratic regulator and ideal-norm sum bound.** There exist absolute constants `R₀ > 0`
and `C > 0` such that for every quadratic number field `E`, `R₀ ≤ regulator E` and
`∑_{n=1}^{|d_E|} r_E(n) / n ≤ C * classNumber E * regulator E`. -/
theorem exists_quadratic_regulator_and_idealSum_bound :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ (E : Type*) [Field E] [NumberField E], Module.finrank ℚ E = 2 →
        R₀ ≤ NumberField.Units.regulator E ∧
        ∑ n ∈ Finset.Icc 1 (NumberField.discr E).natAbs,
            (TauCeti.dedekindZetaCoeff E n : ℝ) / (n : ℝ) ≤
          C * (NumberField.classNumber E : ℝ) * NumberField.Units.regulator E :=
  ⟨quadRegMin, quadIdealSumConst, quadRegMin_pos, quadIdealSumConst_pos, fun _ _ _ hdeg ↦
    ⟨quadRegMin_le_regulator hdeg, sum_dedekindZetaCoeff_div_le hdeg⟩⟩

end TauCeti.LFunctions
