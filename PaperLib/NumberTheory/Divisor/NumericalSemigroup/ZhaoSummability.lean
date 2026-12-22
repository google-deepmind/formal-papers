module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# Summability of Zhao's Depth-Three Golden-Ratio Weight Series

This module defines Zhao's finite configuration set `PaperLib.AddSubmonoid.zhaoConfigSet M` and
asymptotic golden-ratio weight `PaperLib.AddSubmonoid.zhaoWeight M` parameterizing numerical
semigroups `S` of conductor `2 m(S) + M + 1` (`1 ≤ M ≤ m(S) - 1`), and proves `Summable zhaoWeight`.

Grouping `(L, U₀) ∈ zhaoConfigSet M` by the residue non-gap set `A = [1, M - 1] \ U₀` (`M ∉ A + A`)
and summing `L.erase M` via `1 + φ⁻¹ = φ` yields the exact cancellation identity
`zhaoWeight M = φ^{-(M + 2)} ∑_{A : M ∉ A + A} (φ⁻¹)^{|F(A)|}`, where
`F(A) = ((A + A) ∩ [1, M - 1]) \ A`. Partitioning `[1, M - 1]` into `P = (M - 1) / 2` reflection
pairs `(r, M - r)` (`M / 2 ∉ A` when `M` is even) and bounding stride-`a₁` transitions via the
three-state sub-eigenvector `u = ![14, 10, 16]` shows `∑_A (φ⁻¹)^{|F(A)|} ≤ (P + 1) (5 / 2)^P`,
from which `(5 / 2) / φ^2 ≤ 25 / 26 < 1` gives `Summable zhaoWeight`.

## Main definitions

- `PaperLib.AddSubmonoid.zhaoConfigSet`: finite set of admissible gap-residue pairs `(L, U₀)` in
  `Finset.Icc 1 M` for Frobenius remainder `M`.
- `PaperLib.AddSubmonoid.zhaoWeight`: asymptotic golden-ratio weight
  `∑_{(L, U₀) ∈ zhaoConfigSet M} φ^{-(M + |L| + |U₀|)}`.

## Main results

- `PaperLib.AddSubmonoid.mem_zhaoConfigSet`, `PaperLib.AddSubmonoid.zhaoConfigSet_zero`,
  `PaperLib.AddSubmonoid.zhaoConfigSet_one`: membership characterization and base evaluations.
- `PaperLib.AddSubmonoid.zhaoWeight_zero`, `PaperLib.AddSubmonoid.zhaoWeight_one`,
  `PaperLib.AddSubmonoid.zhaoWeight_nonneg`: evaluations at `0` and `1` and nonnegativity.
- `PaperLib.AddSubmonoid.zhaoWeight_le`, `PaperLib.AddSubmonoid.summable_zhaoWeight`: explicit
  exponential bound `zhaoWeight M ≤ 2 * M * (99 / 100)^M` and summability over `M : ℕ`.

## References

- Y. Zhao, *Constructing numerical semigroups of a given genus*, Semigroup Forum **80** (2010),
  no. 2, 242–254.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.AddSubmonoid

section DefinitionsAndBasic

/-- Zhao's finite configuration set for Frobenius remainder `M`: pairs `(L, U₀)` of subsets of
`Finset.Icc 1 M` such that `M ∈ L`, `L ⊆ U₀`, and `a + b ∉ L` for all `a, b ∈ Finset.Icc 1 M \ U₀`.
When `M = 0`, `Finset.Icc 1 0 = ∅` has no subsets containing `0`, so `zhaoConfigSet 0 = ∅`. -/
def zhaoConfigSet (M : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.Icc 1 M).powerset ×ˢ (Finset.Icc 1 M).powerset).filter
    (fun p ↦ M ∈ p.1 ∧ p.1 ⊆ p.2 ∧
      ∀ a ∈ Finset.Icc 1 M \ p.2, ∀ b ∈ Finset.Icc 1 M \ p.2, a + b ∉ p.1)

/-- Membership criterion for `PaperLib.AddSubmonoid.zhaoConfigSet`. -/
theorem mem_zhaoConfigSet {M : ℕ} {p : Finset ℕ × Finset ℕ} :
    p ∈ zhaoConfigSet M ↔
      p.1 ⊆ Finset.Icc 1 M ∧ p.2 ⊆ Finset.Icc 1 M ∧ M ∈ p.1 ∧ p.1 ⊆ p.2 ∧
        ∀ a ∈ Finset.Icc 1 M \ p.2, ∀ b ∈ Finset.Icc 1 M \ p.2, a + b ∉ p.1 := by
  simp only [zhaoConfigSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  tauto

/-- At `M = 0`, `zhaoConfigSet 0` is empty. -/
theorem zhaoConfigSet_zero : zhaoConfigSet 0 = ∅ := by
  ext p
  rw [mem_zhaoConfigSet]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hp1 _ hM
  have hmem := hp1 hM
  rw [Finset.mem_Icc] at hmem
  omega

/-- At `M = 1`, `zhaoConfigSet 1 = {({1}, {1})}`. -/
theorem zhaoConfigSet_one : zhaoConfigSet 1 = {({1}, {1})} := by
  ext ⟨L, U₀⟩
  rw [mem_zhaoConfigSet, Finset.mem_singleton, Prod.mk.injEq]
  have hI1 : Finset.Icc 1 1 = {1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [hI1]
  constructor
  · rintro ⟨hL, hU, h1L, hLU, _⟩
    have hLeq : L = {1} := Finset.Subset.antisymm hL (Finset.singleton_subset_iff.mpr h1L)
    have hUeq : U₀ = {1} := Finset.Subset.antisymm hU (hLeq ▸ hLU)
    exact ⟨hLeq, hUeq⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The asymptotic golden-ratio weight `∑_{(L, U₀) ∈ zhaoConfigSet M} φ^{-(M + |L| + |U₀|)}` of
Zhao's depth-three configurations at Frobenius remainder `M`. -/
noncomputable def zhaoWeight (M : ℕ) : ℝ :=
  ∑ p ∈ zhaoConfigSet M, Real.goldenRatio ^ (-((M + p.1.card + p.2.card : ℕ) : ℤ))

/-- Definitional unfolding of `PaperLib.AddSubmonoid.zhaoWeight`. -/
theorem zhaoWeight_def (M : ℕ) :
    zhaoWeight M =
      ∑ p ∈ zhaoConfigSet M, Real.goldenRatio ^ (-((M + p.1.card + p.2.card : ℕ) : ℤ)) := by
  rw [zhaoWeight]

/-- At `M = 0`, `zhaoWeight 0 = 0`. -/
theorem zhaoWeight_zero : zhaoWeight 0 = 0 := by
  rw [zhaoWeight_def, zhaoConfigSet_zero, Finset.sum_empty]

/-- At `M = 1`, `zhaoWeight 1 = φ^{-3}`. -/
theorem zhaoWeight_one : zhaoWeight 1 = Real.goldenRatio ^ (-3 : ℤ) := by
  rw [zhaoWeight_def, zhaoConfigSet_one, Finset.sum_singleton]
  simp

/-- For every `M : ℕ`, `0 ≤ zhaoWeight M`. -/
theorem zhaoWeight_nonneg (M : ℕ) : 0 ≤ zhaoWeight M :=
  Finset.sum_nonneg fun _ _ ↦ zpow_nonneg Real.goldenRatio_pos.le _

end DefinitionsAndBasic

section ExactSumFreeReduction

private def sumFreeSubsets (M : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (M - 1)).powerset.filter (fun A ↦ ∀ a ∈ A, ∀ b ∈ A, a + b ≠ M)

private def sumForcedSet (M : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M - 1) \ A).filter (fun r ↦ ∃ a ∈ A, ∃ b ∈ A, a + b = r)

private def freeLSet (M : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M - 1) \ A) \ sumForcedSet M A

private theorem sum_powerset_pow_card (E : Finset ℕ) (r : ℝ) :
    ∑ S ∈ E.powerset, r ^ S.card = (1 + r) ^ E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert x E hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem hx, pow_succ, ← ih]
    · have himg : ∑ S ∈ E.powerset.image (insert x), r ^ S.card =
          r * ∑ S ∈ E.powerset, r ^ S.card := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hxS, pow_succ']
        · intro S₁ hS₁ S₂ hS₂ heq
          have hx₁ : x ∉ S₁ := fun h ↦ hx (Finset.mem_powerset.mp hS₁ h)
          have hx₂ : x ∉ S₂ := fun h ↦ hx (Finset.mem_powerset.mp hS₂ h)
          have her := congr_arg (fun T : Finset ℕ ↦ T.erase x) heq
          simpa only [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using her
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self x T))

private theorem one_add_goldenRatio_inv : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_right_cancel₀ hne
  calc
    (1 + Real.goldenRatio⁻¹) * Real.goldenRatio
        = Real.goldenRatio + 1 := by
          rw [add_mul, one_mul, inv_mul_cancel₀ hne]
    _ = Real.goldenRatio ^ 2 := Real.goldenRatio_sq.symm
    _ = Real.goldenRatio * Real.goldenRatio := sq Real.goldenRatio

private theorem zhaoWeight_eq_sum_sumFreeSubsets {M : ℕ} (hM : 1 ≤ M) :
    zhaoWeight M =
      Real.goldenRatio ^ (-((M + 2 : ℕ) : ℤ)) *
        ∑ A ∈ sumFreeSubsets M, (Real.goldenRatio⁻¹) ^ (sumForcedSet M A).card := by
  classical
  rw [zhaoWeight_def]
  let mkPair : (Σ _ : Finset ℕ, Finset ℕ) → Finset ℕ × Finset ℕ :=
    fun q ↦ (insert M q.2, Finset.Icc 1 M \ q.1)
  have hbij : ∑ p ∈ zhaoConfigSet M, Real.goldenRatio ^ (-((M + p.1.card + p.2.card : ℕ) : ℤ)) =
      ∑ q ∈ (sumFreeSubsets M).sigma (fun A ↦ (freeLSet M A).powerset),
        Real.goldenRatio ^
          (-((M + (insert M q.2).card + (Finset.Icc 1 M \ q.1).card : ℕ) : ℤ)) := by
    symm
    refine Finset.sum_bij (fun q _ ↦ mkPair q) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨A, L'⟩ hq
      rw [Finset.mem_sigma, sumFreeSubsets, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powerset] at hq
      rcases hq with ⟨⟨hA_sub, hA_sum⟩, hL'_sub⟩
      have hsubI : Finset.Icc 1 (M - 1) ⊆ Finset.Icc 1 M :=
        Finset.Icc_subset_Icc_right (by omega)
      have hA_I : A ⊆ Finset.Icc 1 M := hA_sub.trans hsubI
      have hM_notA : M ∉ A := fun hMA ↦ by
        have := Finset.mem_Icc.mp (hA_sub hMA)
        omega
      have hL'_sdiff : L' ⊆ Finset.Icc 1 (M - 1) \ A :=
        hL'_sub.trans (Finset.sdiff_subset)
      rw [mem_zhaoConfigSet]
      refine ⟨?_, Finset.sdiff_subset, Finset.mem_insert_self M L', ?_, ?_⟩
      · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨hM, le_rfl⟩, ?_⟩
        exact hL'_sdiff.trans (Finset.sdiff_subset.trans hsubI)
      · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨hM, le_rfl⟩, hM_notA⟩, fun x hx ↦ ?_⟩
        have hx' := Finset.mem_sdiff.mp (hL'_sdiff hx)
        exact Finset.mem_sdiff.mpr ⟨hsubI hx'.1, hx'.2⟩
      · have hsdiff_eq : Finset.Icc 1 M \ (Finset.Icc 1 M \ A) = A :=
          Finset.sdiff_sdiff_eq_self hA_I
        rw [hsdiff_eq]
        intro a ha b hb hab
        rcases Finset.mem_insert.mp hab with heqM | habL'
        · exact hA_sum a ha b hb heqM
        · have hf := hL'_sub habL'
          rw [freeLSet, Finset.mem_sdiff, sumForcedSet, Finset.mem_filter] at hf
          exact hf.2 ⟨hf.1, a, ha, b, hb, rfl⟩
    · rintro ⟨A₁, L'₁⟩ hq₁ ⟨A₂, L'₂⟩ hq₂ heq
      rw [Finset.mem_sigma, sumFreeSubsets, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powerset] at hq₁ hq₂
      have hsubI : Finset.Icc 1 (M - 1) ⊆ Finset.Icc 1 M :=
        Finset.Icc_subset_Icc_right (by omega)
      have h1 := Prod.mk.inj heq
      have hA₁ : A₁ = Finset.Icc 1 M \ (Finset.Icc 1 M \ A₁) :=
        (Finset.sdiff_sdiff_eq_self (hq₁.1.1.trans hsubI)).symm
      have hA₂ : A₂ = Finset.Icc 1 M \ (Finset.Icc 1 M \ A₂) :=
        (Finset.sdiff_sdiff_eq_self (hq₂.1.1.trans hsubI)).symm
      have hA_eq : A₁ = A₂ := by
        rw [hA₁, h1.2, ← hA₂]
      subst hA_eq
      have hM₁ : M ∉ L'₁ := fun h ↦ by
        have := Finset.mem_Icc.mp ((Finset.mem_sdiff.mp (Finset.sdiff_subset (hq₁.2 h))).1)
        omega
      have hM₂ : M ∉ L'₂ := fun h ↦ by
        have := Finset.mem_Icc.mp ((Finset.mem_sdiff.mp (Finset.sdiff_subset (hq₂.2 h))).1)
        omega
      have hL_eq : L'₁ = L'₂ := by
        have her := congr_arg (fun T : Finset ℕ ↦ T.erase M) h1.1
        simpa only [Finset.erase_insert hM₁, Finset.erase_insert hM₂] using her
      rw [hL_eq]
    · rintro ⟨L, U₀⟩ hp
      rw [mem_zhaoConfigSet] at hp
      rcases hp with ⟨hL_I, hU_I, hM_L, hLU, hsum⟩
      let A := Finset.Icc 1 M \ U₀
      let L' := L.erase M
      have hM_U : M ∈ U₀ := hLU hM_L
      have hA_sub : A ⊆ Finset.Icc 1 (M - 1) := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxU⟩
        have hxne : x ≠ M := fun heq ↦ hxU (heq ▸ hM_U)
        rw [Finset.mem_Icc] at hxI ⊢
        omega
      have hA_mem : A ∈ sumFreeSubsets M := by
        rw [sumFreeSubsets, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hA_sub, fun a ha b hb hab ↦ ?_⟩
        exact hsum a ha b hb (hab.symm ▸ hM_L)
      have hL'_mem : L' ∈ (freeLSet M A).powerset := by
        rw [Finset.mem_powerset]
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxL⟩
        have hxU : x ∈ U₀ := hLU hxL
        have hxI : x ∈ Finset.Icc 1 (M - 1) := by
          have := Finset.mem_Icc.mp (hL_I hxL)
          rw [Finset.mem_Icc]
          omega
        have hx_notA : x ∉ A := fun hxA ↦ (Finset.mem_sdiff.mp hxA).2 hxU
        rw [freeLSet, Finset.mem_sdiff, sumForcedSet, Finset.mem_filter]
        refine ⟨Finset.mem_sdiff.mpr ⟨hxI, hx_notA⟩, ?_⟩
        rintro ⟨_, a, ha, b, hb, rfl⟩
        exact hsum a ha b hb hxL
      refine ⟨⟨A, L'⟩, Finset.mem_sigma.mpr ⟨hA_mem, hL'_mem⟩, ?_⟩
      dsimp only [mkPair, A, L']
      rw [Finset.insert_erase hM_L, Finset.sdiff_sdiff_eq_self hU_I]
  rw [hbij, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [sumFreeSubsets, Finset.mem_filter, Finset.mem_powerset] at hA
  have hsubI : Finset.Icc 1 (M - 1) ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (by omega)
  have hA_I : A ⊆ Finset.Icc 1 M := hA.1.trans hsubI
  have hcard_I1 : (Finset.Icc 1 M).card = M := by
    rw [Nat.card_Icc]
    omega
  have hcard_I2 : (Finset.Icc 1 (M - 1)).card = M - 1 := by
    rw [Nat.card_Icc]
    omega
  have hcard_U : (Finset.Icc 1 M \ A).card = M - A.card := by
    rw [Finset.card_sdiff_of_subset hA_I, hcard_I1]
  have hA_le : A.card ≤ M - 1 := hcard_I2 ▸ Finset.card_le_card hA.1
  have hF_sub : sumForcedSet M A ⊆ Finset.Icc 1 (M - 1) \ A := Finset.filter_subset _ _
  have hF_le : (sumForcedSet M A).card ≤ M - 1 - A.card := by
    have hle := Finset.card_le_card hF_sub
    rwa [Finset.card_sdiff_of_subset hA.1, hcard_I2] at hle
  have hcard_free : (freeLSet M A).card = M - 1 - A.card - (sumForcedSet M A).card := by
    rw [freeLSet, Finset.card_sdiff_of_subset hF_sub, Finset.card_sdiff_of_subset hA.1, hcard_I2]
  have hterm : ∀ L' ∈ (freeLSet M A).powerset,
      Real.goldenRatio ^ (-((M + (insert M L').card + (Finset.Icc 1 M \ A).card : ℕ) : ℤ)) =
        Real.goldenRatio ^ (-((2 * M + 1 - A.card : ℕ) : ℤ)) *
          (Real.goldenRatio⁻¹) ^ L'.card := by
    intro L' hL'
    have hM_not : M ∉ L' := fun h ↦ by
      have h1 := Finset.mem_powerset.mp hL' h
      have h2 := (Finset.mem_sdiff.mp (Finset.sdiff_subset h1)).1
      have h3 := Finset.mem_Icc.mp h2
      omega
    rw [Finset.card_insert_of_notMem hM_not, hcard_U]
    have hnat : M + (L'.card + 1) + (M - A.card) = (2 * M + 1 - A.card) + L'.card := by omega
    rw [hnat, Nat.cast_add, neg_add, zpow_add₀ Real.goldenRatio_ne_zero]
    congr 1
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_pow_card, one_add_goldenRatio_inv,
    ← zpow_natCast Real.goldenRatio (freeLSet M A).card,
    ← zpow_add₀ Real.goldenRatio_ne_zero, hcard_free]
  have hexp : -((2 * M + 1 - A.card : ℕ) : ℤ) +
      ((M - 1 - A.card - (sumForcedSet M A).card : ℕ) : ℤ) =
      -((M + 2 : ℕ) : ℤ) + (-((sumForcedSet M A).card : ℤ)) := by omega
  rw [hexp, zpow_add₀ Real.goldenRatio_ne_zero]
  congr 1
  rw [zpow_neg, zpow_natCast, inv_pow]

end ExactSumFreeReduction

section ThreeStateEigenvectorBound

private noncomputable def zhaoQ (s s' : Fin 3) : ℝ :=
  ((31 : ℝ) / 50) ^ ((if s = 1 ∧ s' ≠ 1 then 1 else 0) + (if s ≠ 2 ∧ s' = 2 then 1 else 0))

private noncomputable def zhaoStep (v : Fin 3 → ℝ) (s : Fin 3) : ℝ :=
  ∑ s' : Fin 3, zhaoQ s s' * v s'

private noncomputable def iterZhaoStep : ℕ → (Fin 3 → ℝ)
  | 0 => fun _ ↦ 1
  | n + 1 => zhaoStep (iterZhaoStep n)

private noncomputable def zhaoEigVec : Fin 3 → ℝ := ![14, 10, 16]

private theorem zhaoStep_mono {v w : Fin 3 → ℝ} (hvw : ∀ s, v s ≤ w s) (s : Fin 3) :
    zhaoStep v s ≤ zhaoStep w s := by
  refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hvw s') ?_
  dsimp only [zhaoQ]
  positivity

private theorem zhaoStep_const_mul (c : ℝ) (v : Fin 3 → ℝ) (s : Fin 3) :
    zhaoStep (fun x ↦ c * v x) s = c * zhaoStep v s := by
  dsimp only [zhaoStep]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

private theorem zhaoEig_cert :
    (∀ s : Fin 3, iterZhaoStep 1 s ≤ (5 / 24 : ℝ) * zhaoEigVec s) ∧
    (∀ s : Fin 3, zhaoStep zhaoEigVec s ≤ (5 / 2 : ℝ) * zhaoEigVec s) := by
  have hall : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ s, P s :=
    fun P h0 h1 h2 s ↦ match s with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2
  refine ⟨hall _ ?_ ?_ ?_, hall _ ?_ ?_ ?_⟩
  · norm_num [Fin.sum_univ_three, iterZhaoStep, zhaoStep, zhaoQ, zhaoEigVec]
  · norm_num [Fin.sum_univ_three, iterZhaoStep, zhaoStep, zhaoQ, zhaoEigVec]
  · norm_num [Fin.sum_univ_three, iterZhaoStep, zhaoStep, zhaoQ, zhaoEigVec]
  · norm_num [Fin.sum_univ_three, zhaoStep, zhaoQ, zhaoEigVec]
  · norm_num [Fin.sum_univ_three, zhaoStep, zhaoQ, zhaoEigVec]
  · norm_num [Fin.sum_univ_three, zhaoStep, zhaoQ, zhaoEigVec]

private theorem iterZhaoStep_le_eig :
    ∀ (k : ℕ) (s : Fin 3),
      iterZhaoStep (k + 1) s ≤ (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * zhaoEigVec s
  | 0, s => by
    simpa only [zero_add, pow_zero, mul_one] using zhaoEig_cert.1 s
  | k + 1, s => by
    change zhaoStep (iterZhaoStep (k + 1)) s ≤
      (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ (k + 1) * zhaoEigVec s
    calc
      zhaoStep (iterZhaoStep (k + 1)) s
          ≤ zhaoStep (fun x ↦ (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * zhaoEigVec x) s :=
            zhaoStep_mono (iterZhaoStep_le_eig k) s
      _ = (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * zhaoStep zhaoEigVec s :=
            zhaoStep_const_mul _ zhaoEigVec s
      _ ≤ (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * ((5 / 2 : ℝ) * zhaoEigVec s) :=
            mul_le_mul_of_nonneg_left (zhaoEig_cert.2 s) (by positivity)
      _ = (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ (k + 1) * zhaoEigVec s := by ring

private theorem sum_iterZhaoStep_not_one_le (n : ℕ) :
    iterZhaoStep n 0 + iterZhaoStep n 2 ≤ ((5 : ℝ) / 2) ^ (n + 1) := by
  rcases n with _ | k
  · norm_num [iterZhaoStep]
  · have h0 := iterZhaoStep_le_eig k 0
    have h2 := iterZhaoStep_le_eig k 2
    have hu : zhaoEigVec 0 = 14 ∧ zhaoEigVec 2 = 16 := by
      norm_num [zhaoEigVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hu.1] at h0
    rw [hu.2] at h2
    have hpow : (0 : ℝ) ≤ ((5 : ℝ) / 2) ^ k := by positivity
    calc
      iterZhaoStep (k + 1) 0 + iterZhaoStep (k + 1) 2
          ≤ (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * 14 + (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * 16 :=
            add_le_add h0 h2
      _ = ((5 : ℝ) / 2) ^ (k + 2) := by ring

private theorem iterZhaoStep_one_le (n : ℕ) :
    iterZhaoStep n 1 ≤ ((5 : ℝ) / 2) ^ (n + 1) := by
  rcases n with _ | k
  · norm_num [iterZhaoStep]
  · have h1 := iterZhaoStep_le_eig k 1
    have hu : zhaoEigVec 1 = 10 := by
      norm_num [zhaoEigVec, Matrix.cons_val_one, Matrix.cons_val]
    rw [hu] at h1
    have hpow : (0 : ℝ) ≤ ((5 : ℝ) / 2) ^ k := by positivity
    calc
      iterZhaoStep (k + 1) 1 ≤ (5 / 24 : ℝ) * ((5 : ℝ) / 2) ^ k * 10 := h1
      _ = (25 / 12 : ℝ) * ((5 : ℝ) / 2) ^ k := by ring
      _ ≤ (25 / 4 : ℝ) * ((5 : ℝ) / 2) ^ k := by nlinarith
      _ = ((5 : ℝ) / 2) ^ (k + 2) := by ring

private theorem sum_chains_head_eq :
    ∀ (n : ℕ) (s : Fin 3),
      ∑ g ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 3)).filter (fun g ↦ g 0 = s),
        ∏ t : Fin n, zhaoQ (g t.castSucc) (g t.succ) = iterZhaoStep n s
  | 0, s => by
    dsimp only [iterZhaoStep]
    have hsing : (Finset.univ : Finset (Fin 1 → Fin 3)).filter (fun g ↦ g 0 = s) =
        {fun _ ↦ s} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hg
        funext i
        rw [Fin.eq_zero i]
        exact hg
      · rintro rfl
        rfl
    rw [hsing, Finset.sum_singleton, Fin.prod_univ_zero]
  | n + 1, s => by
    dsimp only [iterZhaoStep, zhaoStep]
    have hbij : ∑ g ∈ (Finset.univ : Finset (Fin (n + 2) → Fin 3)).filter (fun g ↦ g 0 = s),
        ∏ t : Fin (n + 1), zhaoQ (g t.castSucc) (g t.succ) =
        ∑ g' : Fin (n + 1) → Fin 3,
          zhaoQ s (g' 0) * ∏ t : Fin n, zhaoQ (g' t.castSucc) (g' t.succ) := by
      refine Finset.sum_bij (fun g _ ↦ Fin.tail g) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro g₁ hg₁ g₂ hg₂ heq
        rw [Finset.mem_filter] at hg₁ hg₂
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hg₁.2.trans hg₂.2.symm
        · exact congr_fun heq j
      · intro g' _
        let g : Fin (n + 2) → Fin 3 := Fin.cons s g'
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        funext j
        rfl
      · intro g hg
        rw [Finset.mem_filter] at hg
        have h0 : g (Fin.castSucc 0) = s := hg.2
        rw [Fin.prod_univ_succ, h0]
        rfl
    rw [hbij, ← Finset.sum_fiberwise_of_maps_to
      (g := fun g' : Fin (n + 1) → Fin 3 ↦ g' 0) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hconst : ∀ g' ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 3)).filter (fun g' ↦ g' 0 = s'),
        zhaoQ s (g' 0) * ∏ t : Fin n, zhaoQ (g' t.castSucc) (g' t.succ) =
          zhaoQ s s' * ∏ t : Fin n, zhaoQ (g' t.castSucc) (g' t.succ) := by
      intro g' hg'
      rw [(Finset.mem_filter.mp hg').2]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, sum_chains_head_eq n s']

private def stateOf (M : ℕ) (A : Finset ℕ) (k : Fin ((M - 1) / 2)) : Fin 3 :=
  if k.val + 1 ∈ A then 1
  else if M - (k.val + 1) ∈ A then 2
  else 0

private theorem stateOf_injOn (M : ℕ) :
    Set.InjOn (stateOf M) (sumFreeSubsets M : Set (Finset ℕ)) := by
  intro A₁ hA₁ A₂ hA₂ heq
  rw [Finset.mem_coe, sumFreeSubsets, Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
  set P := (M - 1) / 2
  have hmem_imp : ∀ {B₁ B₂ : Finset ℕ},
      B₁ ⊆ Finset.Icc 1 (M - 1) → (∀ a ∈ B₁, ∀ b ∈ B₁, a + b ≠ M) →
      (∀ k : Fin P, stateOf M B₁ k = stateOf M B₂ k) → B₁ ⊆ B₂ := by
    intro B₁ B₂ hB₁_sub hB₁_sum hst x hx
    have hxI := Finset.mem_Icc.mp (hB₁_sub hx)
    by_cases hle : x ≤ P
    · let k : Fin P := ⟨x - 1, by omega⟩
      have hk1 : k.val + 1 = x := by
        dsimp only [k]
        omega
      have hs := hst k
      dsimp only [stateOf] at hs
      rw [hk1, ite_eq_left hx] at hs
      by_cases hx2 : x ∈ B₂
      · exact hx2
      · rw [ite_eq_right hx2] at hs
        split_ifs at hs
        · nomatch hs
        · nomatch hs
    · have h2x : x + x ≠ M := hB₁_sum x hx x hx
      have hMx_lt : M - x - 1 < P := by omega
      have hMx_pos : 1 ≤ M - x := by omega
      let k : Fin P := ⟨M - x - 1, hMx_lt⟩
      have hk1 : k.val + 1 = M - x := by
        dsimp only [k]
        omega
      have hM_sub : M - (M - x) = x := by omega
      have hnot_low : M - x ∉ B₁ := fun hlow ↦ hB₁_sum (M - x) hlow x hx (by omega)
      have hs := hst k
      dsimp only [stateOf] at hs
      rw [hk1, hM_sub, ite_eq_right hnot_low, ite_eq_left hx] at hs
      by_cases hlow2 : M - x ∈ B₂
      · rw [ite_eq_left hlow2] at hs
        nomatch hs
      · rw [ite_eq_right hlow2] at hs
        by_cases hx2 : x ∈ B₂
        · exact hx2
        · rw [ite_eq_right hx2] at hs
          nomatch hs
  exact Finset.Subset.antisymm
    (hmem_imp hA₁.1 hA₁.2 (congr_fun heq))
    (hmem_imp hA₂.1 hA₂.2 (fun k ↦ (congr_fun heq k).symm))

private theorem sum_stride_penalty_le_card_forced {M a₁ : ℕ} (ha₁ : 1 ≤ a₁)
    (ha₁P : a₁ ≤ (M - 1) / 2) {A : Finset ℕ} (hA : A ∈ sumFreeSubsets M) (ha₁_mem : a₁ ∈ A) :
    let P := (M - 1) / 2
    let edges := ((Finset.univ : Finset (Fin P)) ×ˢ (Finset.univ : Finset (Fin P))).filter
      (fun e ↦ e.2.val = e.1.val + a₁)
    ∑ e ∈ edges,
      ((if stateOf M A e.1 = 1 ∧ stateOf M A e.2 ≠ 1 then 1 else 0) +
        (if stateOf M A e.1 ≠ 2 ∧ stateOf M A e.2 = 2 then 1 else 0)) ≤
      (sumForcedSet M A).card := by
  classical
  intro P edges
  rw [sumFreeSubsets, Finset.mem_filter, Finset.mem_powerset] at hA
  have hpart : (sumForcedSet M A).card =
      ((sumForcedSet M A).filter (· ≤ P)).card +
        ((sumForcedSet M A).filter (fun x ↦ ¬ x ≤ P)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  rw [Finset.sum_add_distrib, hpart]
  have he1 : ∑ e ∈ edges, (if stateOf M A e.1 = 1 ∧ stateOf M A e.2 ≠ 1 then 1 else 0) ≤
      ((sumForcedSet M A).filter (· ≤ P)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_card_of_injOn (fun e ↦ e.2.val + 1) ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      rcases he with ⟨he_ed, hs1, hs2⟩
      rw [Finset.mem_filter] at he_ed
      have hr_mem : e.1.val + 1 ∈ A := by
        dsimp only [stateOf] at hs1
        by_cases h : e.1.val + 1 ∈ A
        · exact h
        · rw [ite_eq_right h] at hs1
          split_ifs at hs1
          · nomatch hs1
          · nomatch hs1
      have hr'_not : e.2.val + 1 ∉ A := fun h ↦ hs2 (by simp [stateOf, h])
      have hr'_leP : e.2.val + 1 ≤ P := e.2.isLt
      have hr'_I : e.2.val + 1 ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_eq : a₁ + (e.1.val + 1) = e.2.val + 1 := by
        have := he_ed.2
        omega
      rw [Finset.mem_coe, Finset.mem_filter, sumForcedSet, Finset.mem_filter]
      exact ⟨⟨Finset.mem_sdiff.mpr ⟨hr'_I, hr'_not⟩, a₁, ha₁_mem, e.1.val + 1, hr_mem,
        hsum_eq⟩, hr'_leP⟩
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      have he₁' := (Finset.mem_filter.mp he₁.1).2
      have he₂' := (Finset.mem_filter.mp he₂.1).2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have he2 : ∑ e ∈ edges, (if stateOf M A e.1 ≠ 2 ∧ stateOf M A e.2 = 2 then 1 else 0) ≤
      ((sumForcedSet M A).filter (fun x ↦ ¬ x ≤ P)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_card_of_injOn (fun e ↦ M - (e.1.val + 1)) ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      rcases he with ⟨he_ed, hs1, hs2⟩
      rw [Finset.mem_filter] at he_ed
      have hk1 := e.1.isLt
      have hk2 := e.2.isLt
      have hr'_hi_mem : M - (e.2.val + 1) ∈ A := by
        dsimp only [stateOf] at hs2
        by_cases h1 : e.2.val + 1 ∈ A
        · rw [ite_eq_left h1] at hs2
          nomatch hs2
        · rw [ite_eq_right h1] at hs2
          by_cases h2 : M - (e.2.val + 1) ∈ A
          · exact h2
          · rw [ite_eq_right h2] at hs2
            nomatch hs2
      have hr_hi_not : M - (e.1.val + 1) ∉ A := by
        intro hmem
        by_cases hlow : e.1.val + 1 ∈ A
        · exact hA.2 (e.1.val + 1) hlow (M - (e.1.val + 1)) hmem (by omega)
        · exact hs1 (by simp [stateOf, hlow, hmem])
      have hgtP : ¬ M - (e.1.val + 1) ≤ P := by omega
      have hr_hi_I : M - (e.1.val + 1) ∈ Finset.Icc 1 (M - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_hi : a₁ + (M - (e.2.val + 1)) = M - (e.1.val + 1) := by
        have := he_ed.2
        omega
      rw [Finset.mem_coe, Finset.mem_filter, sumForcedSet, Finset.mem_filter]
      exact ⟨⟨Finset.mem_sdiff.mpr ⟨hr_hi_I, hr_hi_not⟩, a₁, ha₁_mem, M - (e.2.val + 1),
        hr'_hi_mem, hsum_hi⟩, hgtP⟩
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      have hk₁ := e₁.1.isLt
      have hk₂ := e₂.1.isLt
      have he₁' := (Finset.mem_filter.mp he₁.1).2
      have he₂' := (Finset.mem_filter.mp he₂.1).2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact add_le_add he1 he2

private theorem sum_bucket_min_le {M a₁ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁P : a₁ ≤ (M - 1) / 2) :
    ∑ A ∈ (sumFreeSubsets M).filter (fun A ↦ a₁ ∈ A ∧ ∀ r < a₁, r ∉ A),
      ((31 : ℝ) / 50) ^ (sumForcedSet M A).card ≤ ((5 : ℝ) / 2) ^ ((M - 1) / 2) := by
  classical
  set P := (M - 1) / 2
  set bucket := (sumFreeSubsets M).filter (fun A ↦ a₁ ∈ A ∧ ∀ r < a₁, r ∉ A)
  let edges := ((Finset.univ : Finset (Fin P)) ×ˢ (Finset.univ : Finset (Fin P))).filter
    (fun e ↦ e.2.val = e.1.val + a₁)
  let nLen : Fin a₁ → ℕ := fun c ↦ (P - 1 - c.val) / a₁
  have hidx_lt : ∀ (c : Fin a₁) (q : Fin (nLen c + 1)), c.val + q.val * a₁ < P := by
    intro c q
    have hc := c.isLt
    have hq : q.val * a₁ ≤ P - 1 - c.val :=
      (Nat.le_div_iff_mul_le ha₁).mp (Nat.le_of_lt_succ q.isLt)
    omega
  let headAllowed : Fin a₁ → Finset (Fin 3) :=
    fun c ↦ if c.val + 1 = a₁ then {1} else {0, 2}
  let chainFam : ∀ c : Fin a₁, Finset (Fin (nLen c + 1) → Fin 3) :=
    fun c ↦ (Finset.univ : Finset (Fin (nLen c + 1) → Fin 3)).filter
      (fun g ↦ g 0 ∈ headAllowed c)
  let Φ : Finset ℕ → ∀ c : Fin a₁, Fin (nLen c + 1) → Fin 3 :=
    fun A c q ↦ stateOf M A ⟨c.val + q.val * a₁, hidx_lt c q⟩
  have hle_pi : ∑ A ∈ bucket, ((31 : ℝ) / 50) ^ (sumForcedSet M A).card ≤
      ∑ G ∈ Fintype.piFinset chainFam,
        ∏ c : Fin a₁, ∏ t : Fin (nLen c), zhaoQ (G c t.castSucc) (G c t.succ) := by
    refine Finset.sum_le_sum_of_injOn Φ ?_ (Finset.image_subset_iff.mpr ?_) (fun A hA ↦ ?_)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
        dsimp only [zhaoQ]
        positivity)
    · intro A₁ hA₁ A₂ hA₂ heq
      have hst : stateOf M A₁ = stateOf M A₂ := by
        funext k
        have hk := k.isLt
        have hdiv : k.val / a₁ ≤ (P - 1 - k.val % a₁) / a₁ := by
          refine (Nat.le_div_iff_mul_le ha₁).mpr ?_
          have hdm := Nat.div_add_mod k.val a₁
          have hmc : a₁ * (k.val / a₁) = (k.val / a₁) * a₁ := mul_comm _ _
          omega
        let c : Fin a₁ := ⟨k.val % a₁, Nat.mod_lt k.val ha₁⟩
        let q : Fin (nLen c + 1) := ⟨k.val / a₁, Nat.lt_succ_of_le hdiv⟩
        have hv := congr_fun (congr_fun heq c) q
        dsimp only [Φ] at hv
        have hk_eq : (⟨c.val + q.val * a₁, hidx_lt c q⟩ : Fin P) = k := Fin.ext (by
          dsimp only [c, q]
          rw [mul_comm, add_comm, Nat.div_add_mod])
        rwa [hk_eq] at hv
      exact stateOf_injOn M (Finset.filter_subset _ _ hA₁) (Finset.filter_subset _ _ hA₂) hst
    · intro A hA
      rw [Finset.mem_filter] at hA
      rw [Fintype.mem_piFinset]
      intro c
      dsimp only [chainFam, Φ, headAllowed]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      have hk0 : (⟨c.val + (0 : Fin (nLen c + 1)).val * a₁, hidx_lt c 0⟩ : Fin P) =
          ⟨c.val, lt_of_lt_of_le c.isLt ha₁P⟩ := Fin.ext (by simp)
      rw [hk0]
      by_cases hc_eq : c.val + 1 = a₁
      · rw [ite_eq_left hc_eq, Finset.mem_singleton]
        dsimp only [stateOf]
        rw [hc_eq, ite_eq_left hA.2.1]
      · rw [ite_eq_right hc_eq, Finset.mem_insert, Finset.mem_singleton]
        have hc_lt : c.val + 1 < a₁ := by
          have := c.isLt
          omega
        have hnot : c.val + 1 ∉ A := hA.2.2 (c.val + 1) hc_lt
        dsimp only [stateOf]
        rw [ite_eq_right hnot]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rw [Finset.mem_filter] at hA
      have hpen := sum_stride_penalty_le_card_forced ha₁ ha₁P hA.1 hA.2.1
      have hpow_le : ((31 : ℝ) / 50) ^ (sumForcedSet M A).card ≤
          ((31 : ℝ) / 50) ^ (∑ e ∈ edges,
            ((if stateOf M A e.1 = 1 ∧ stateOf M A e.2 ≠ 1 then 1 else 0) +
              (if stateOf M A e.1 ≠ 2 ∧ stateOf M A e.2 = 2 then 1 else 0))) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hpen
      refine hpow_le.trans (le_of_eq ?_)
      simp_rw [zhaoQ, Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_sigma' (Finset.univ : Finset (Fin a₁))
        (fun c ↦ (Finset.univ : Finset (Fin (nLen c))))]
      symm
      refine Finset.sum_bij
        (fun s _ ↦ (⟨s.1.val + s.2.castSucc.val * a₁, hidx_lt s.1 s.2.castSucc⟩,
          ⟨s.1.val + s.2.succ.val * a₁, hidx_lt s.1 s.2.succ⟩))
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        dsimp only [Fin.val_castSucc, Fin.val_succ]
        ring
      · rintro ⟨c₁, t₁⟩ _ ⟨c₂, t₂⟩ _ heq
        have hv : c₁.val + t₁.val * a₁ = c₂.val + t₂.val * a₁ :=
          congr_arg Fin.val (Prod.mk.inj heq).1
        have hm₁ : (c₁.val + t₁.val * a₁) % a₁ = c₁.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₁.isLt]
        have hm₂ : (c₂.val + t₂.val * a₁) % a₁ = c₂.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₂.isLt]
        have hc_eq : c₁ = c₂ := Fin.ext (hm₁.symm.trans ((congr_arg (· % a₁) hv).trans hm₂))
        subst hc_eq
        have ht_eq : t₁ = t₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right ha₁ (by omega))
        rw [ht_eq]
      · rintro ⟨k₁, k₂⟩ he
        rw [Finset.mem_filter] at he
        have hk₂ : k₂.val < P := k₂.isLt
        have hk2eq : k₂.val = k₁.val + a₁ := he.2
        have hlt_n : k₁.val / a₁ < (P - 1 - k₁.val % a₁) / a₁ := by
          refine (Nat.lt_div_iff_mul_lt ha₁).mpr ?_
          have hdm := Nat.div_add_mod k₁.val a₁
          have hmc : a₁ * (k₁.val / a₁) = (k₁.val / a₁) * a₁ := mul_comm _ _
          have hm1 : (k₁.val / a₁ + 1) * a₁ = (k₁.val / a₁) * a₁ + a₁ := add_one_mul _ _
          omega
        let c : Fin a₁ := ⟨k₁.val % a₁, Nat.mod_lt k₁.val ha₁⟩
        let t : Fin (nLen c) := ⟨k₁.val / a₁, hlt_n⟩
        refine ⟨⟨c, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        have he1 : (⟨c.val + t.castSucc.val * a₁, hidx_lt c t.castSucc⟩ : Fin P) = k₁ := Fin.ext (by
          dsimp only [c, t, Fin.val_castSucc]
          rw [mul_comm, add_comm, Nat.div_add_mod])
        have he2' : (⟨c.val + t.succ.val * a₁, hidx_lt c t.succ⟩ : Fin P) = k₂ := Fin.ext (by
          dsimp only [c, t, Fin.val_succ]
          have hdm := Nat.div_add_mod k₁.val a₁
          have hmc : a₁ * (k₁.val / a₁) = (k₁.val / a₁) * a₁ := mul_comm _ _
          have hm1 : (k₁.val / a₁ + 1) * a₁ = (k₁.val / a₁) * a₁ + a₁ := add_one_mul _ _
          omega)
        exact Prod.ext he1 he2'
  refine hle_pi.trans ?_
  rw [← Finset.prod_univ_sum chainFam
    (fun c g ↦ ∏ t : Fin (nLen c), zhaoQ (g t.castSucc) (g t.succ))]
  have hchain_le : ∀ c : Fin a₁,
      ∑ g ∈ chainFam c, ∏ t : Fin (nLen c), zhaoQ (g t.castSucc) (g t.succ) ≤
        ((5 : ℝ) / 2) ^ (nLen c + 1) := by
    intro c
    by_cases hc_eq : c.val + 1 = a₁
    · have hflt : chainFam c =
          (Finset.univ : Finset (Fin (nLen c + 1) → Fin 3)).filter (fun g ↦ g 0 = 1) := by
        ext g
        simp [chainFam, headAllowed, hc_eq]
      rw [hflt, sum_chains_head_eq]
      exact iterZhaoStep_one_le (nLen c)
    · have hunion : chainFam c =
          ((Finset.univ : Finset (Fin (nLen c + 1) → Fin 3)).filter (fun g ↦ g 0 = 0)) ∪
            (Finset.univ.filter (fun g ↦ g 0 = 2)) := by
        ext g
        simp [chainFam, headAllowed, hc_eq]
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin (nLen c + 1) → Fin 3)).filter (fun g ↦ g 0 = 0))
          (Finset.univ.filter (fun g ↦ g 0 = 2)) := by
        rw [Finset.disjoint_left]
        intro g hg0 hg2
        rw [Finset.mem_filter] at hg0 hg2
        have h02 := hg0.2.symm.trans hg2.2
        nomatch h02
      rw [hunion, Finset.sum_union hdisj, sum_chains_head_eq, sum_chains_head_eq]
      exact sum_iterZhaoStep_not_one_le (nLen c)
  have hprod_le : ∏ c : Fin a₁,
      ∑ g ∈ chainFam c, ∏ t : Fin (nLen c), zhaoQ (g t.castSucc) (g t.succ) ≤
      ∏ c : Fin a₁, ((5 : ℝ) / 2) ^ (nLen c + 1) := by
    have haux : ∀ (m : ℕ) (u v : ℕ → ℝ),
        (∀ i < m, 0 ≤ u i) → (∀ i < m, u i ≤ v i) →
        ∏ i ∈ Finset.range m, u i ≤ ∏ i ∈ Finset.range m, v i := by
      intro m u v hu0 huv
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hmv0 : 0 ≤ ∏ i ∈ Finset.range m, v i :=
          Finset.prod_nonneg fun i hi ↦
            (hu0 i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self m))).trans
              (huv i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self m)))
        exact mul_le_mul
          (ih (fun i hi ↦ hu0 i (by omega)) (fun i hi ↦ huv i (by omega)))
          (huv m (Nat.lt_succ_self m)) (hu0 m (Nat.lt_succ_self m)) hmv0
    let uFn : ℕ → ℝ := fun k ↦ if hk : k < a₁ then
      ∑ g ∈ chainFam ⟨k, hk⟩, ∏ t : Fin (nLen ⟨k, hk⟩), zhaoQ (g t.castSucc) (g t.succ) else 0
    let vFn : ℕ → ℝ := fun k ↦ if hk : k < a₁ then ((5 : ℝ) / 2) ^ (nLen ⟨k, hk⟩ + 1) else 0
    have hu_eq : (∏ c : Fin a₁,
        ∑ g ∈ chainFam c, ∏ t : Fin (nLen c), zhaoQ (g t.castSucc) (g t.succ)) =
        ∏ k ∈ Finset.range a₁, uFn k := by
      rw [← Fin.prod_univ_eq_prod_range uFn a₁]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      dsimp only [uFn]
      rw [dite_eq_left c.isLt]
    have hv_eq : (∏ c : Fin a₁, ((5 : ℝ) / 2) ^ (nLen c + 1)) = ∏ k ∈ Finset.range a₁, vFn k := by
      rw [← Fin.prod_univ_eq_prod_range vFn a₁]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      dsimp only [vFn]
      rw [dite_eq_left c.isLt]
    rw [hu_eq, hv_eq]
    refine haux a₁ uFn vFn (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · dsimp only [uFn]
      rw [dite_eq_left hk]
      refine Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ?_
      dsimp only [zhaoQ]
      positivity
    · dsimp only [uFn, vFn]
      rw [dite_eq_left hk, dite_eq_left hk]
      exact hchain_le ⟨k, hk⟩
  refine hprod_le.trans (le_of_eq ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hcard_sigma : ∑ c : Fin a₁, (nLen c + 1) =
      ((Finset.univ : Finset (Fin a₁)).sigma
        (fun c ↦ (Finset.univ : Finset (Fin (nLen c + 1))))).card := by
    rw [Finset.card_sigma]
    simp
  rw [hcard_sigma, ← Fintype.card_fin P, ← Finset.card_univ]
  refine Finset.card_bij (fun s _ ↦ ⟨s.1.val + s.2.val * a₁, hidx_lt s.1 s.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · rintro ⟨c₁, q₁⟩ _ ⟨c₂, q₂⟩ _ heq
    have hv : c₁.val + q₁.val * a₁ = c₂.val + q₂.val * a₁ := congr_arg Fin.val heq
    have hm₁ : (c₁.val + q₁.val * a₁) % a₁ = c₁.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₁.isLt]
    have hm₂ : (c₂.val + q₂.val * a₁) % a₁ = c₂.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₂.isLt]
    have hc_eq : c₁ = c₂ := Fin.ext (hm₁.symm.trans ((congr_arg (· % a₁) hv).trans hm₂))
    subst hc_eq
    have hq_eq : q₁ = q₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right ha₁ (by omega))
    rw [hq_eq]
  · intro k _
    have hk := k.isLt
    have hdiv : k.val / a₁ ≤ (P - 1 - k.val % a₁) / a₁ := by
      refine (Nat.le_div_iff_mul_le ha₁).mpr ?_
      have hdm := Nat.div_add_mod k.val a₁
      have hmc : a₁ * (k.val / a₁) = (k.val / a₁) * a₁ := mul_comm _ _
      omega
    refine ⟨⟨⟨k.val % a₁, Nat.mod_lt k.val ha₁⟩, ⟨k.val / a₁, Nat.lt_succ_of_le hdiv⟩⟩,
      Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), ?_⟩
    exact Fin.ext (by
      dsimp only
      rw [mul_comm, add_comm, Nat.div_add_mod])

private theorem sum_sumFreeSubsets_le (M : ℕ) :
    ∑ A ∈ sumFreeSubsets M, (Real.goldenRatio⁻¹) ^ (sumForcedSet M A).card ≤
      (((M - 1) / 2 : ℕ) + 1 : ℝ) * ((5 : ℝ) / 2) ^ ((M - 1) / 2) := by
  classical
  set P := (M - 1) / 2
  have hφ_inv_le : Real.goldenRatio⁻¹ ≤ 31 / 50 := by
    rw [inv_le_comm₀ Real.goldenRatio_pos (by norm_num), Real.goldenRatio]
    have h5 : (2.23 : ℝ) ≤ √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.23)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hstep1 : ∑ A ∈ sumFreeSubsets M, (Real.goldenRatio⁻¹) ^ (sumForcedSet M A).card ≤
      ∑ A ∈ sumFreeSubsets M, ((31 : ℝ) / 50) ^ (sumForcedSet M A).card :=
    Finset.sum_le_sum fun A _ ↦
      pow_le_pow_left₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) hφ_inv_le _
  refine hstep1.trans ?_
  let minIdx : Finset ℕ → ℕ := fun A ↦
    if h : (A.filter (· ≤ P)).Nonempty then (A.filter (· ≤ P)).min' h else 0
  have hmaps : ∀ A ∈ sumFreeSubsets M, minIdx A ∈ Finset.range (P + 1) := by
    intro A _
    dsimp only [minIdx]
    split_ifs with h
    · have hmem := Finset.min'_mem (A.filter (· ≤ P)) h
      have hle := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket_le : ∀ j ∈ Finset.range (P + 1),
      ∑ A ∈ (sumFreeSubsets M).filter (fun A ↦ minIdx A = j),
        ((31 : ℝ) / 50) ^ (sumForcedSet M A).card ≤ ((5 : ℝ) / 2) ^ P := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · set B0 := (sumFreeSubsets M).filter (fun A ↦ minIdx A = 0)
      have hle_card : ∑ A ∈ B0, ((31 : ℝ) / 50) ^ (sumForcedSet M A).card ≤ (B0.card : ℝ) := by
        calc
          ∑ A ∈ B0, ((31 : ℝ) / 50) ^ (sumForcedSet M A).card
              ≤ ∑ _A ∈ B0, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
          _ = (B0.card : ℝ) := by simp
      have hcard_le : B0.card ≤ 2 ^ P := by
        let T := Fintype.piFinset fun _ : Fin P ↦ ({0, 2} : Finset (Fin 3))
        have hT_card : T.card = 2 ^ P := by
          have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ by nomatch h
          dsimp only [T]
          rw [Fintype.card_piFinset_const, Finset.card_pair h02]
        rw [← hT_card]
        refine Finset.card_le_card_of_injOn (stateOf M) ?_
          ((stateOf_injOn M).mono (Finset.filter_subset _ _))
        intro A hA
        rw [Finset.mem_coe, Finset.mem_filter] at hA
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro k
        have hk_not : k.val + 1 ∉ A := by
          intro hkA
          have hne : (A.filter (· ≤ P)).Nonempty :=
            ⟨k.val + 1, Finset.mem_filter.mpr ⟨hkA, k.isLt⟩⟩
          have hm0 := hA.2
          dsimp only [minIdx] at hm0
          rw [dite_eq_left hne] at hm0
          have hm_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
          have hm_I := Finset.mem_Icc.mp
            ((Finset.mem_powerset.mp (Finset.mem_filter.mp hA.1).1) hm_mem)
          omega
        dsimp only [stateOf]
        rw [ite_eq_right hk_not]
        split_ifs
        · simp
        · simp
      calc
        ∑ A ∈ B0, ((31 : ℝ) / 50) ^ (sumForcedSet M A).card ≤ (B0.card : ℝ) := hle_card
        _ ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = (2 : ℝ) ^ P := by norm_cast
        _ ≤ ((5 : ℝ) / 2) ^ P := pow_le_pow_left₀ (by norm_num) (by norm_num) P
    · have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_le : j ≤ P := by omega
      have hsub : (sumFreeSubsets M).filter (fun A ↦ minIdx A = j) ⊆
          (sumFreeSubsets M).filter (fun A ↦ j ∈ A ∧ ∀ r < j, r ∉ A) := by
        intro A hA
        rw [Finset.mem_filter] at hA ⊢
        refine ⟨hA.1, ?_⟩
        have hm := hA.2
        dsimp only [minIdx] at hm
        by_cases hne : (A.filter (· ≤ P)).Nonempty
        · rw [dite_eq_left hne] at hm
          have hj_flt : j ∈ A.filter (· ≤ P) := hm ▸ Finset.min'_mem _ hne
          refine ⟨(Finset.mem_filter.mp hj_flt).1, fun r hr hrA ↦ ?_⟩
          have hr_le : r ≤ P := by omega
          have hmin_le : j ≤ r := hm ▸ Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hrA, hr_le⟩)
          omega
        · rw [dite_eq_right hne] at hm
          omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_bucket_min_le hj_pos hj_le)
  calc
    ∑ j ∈ Finset.range (P + 1),
        ∑ A ∈ (sumFreeSubsets M).filter (fun A ↦ minIdx A = j),
          ((31 : ℝ) / 50) ^ (sumForcedSet M A).card
        ≤ ∑ _j ∈ Finset.range (P + 1), ((5 : ℝ) / 2) ^ P := Finset.sum_le_sum hbucket_le
    _ = ((P : ℝ) + 1) * ((5 : ℝ) / 2) ^ P := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Explicit exponential upper bound `zhaoWeight M ≤ 2 * M * (99 / 100)^M` for every `M : ℕ`. -/
theorem zhaoWeight_le (M : ℕ) :
    zhaoWeight M ≤ 2 * (M : ℝ) * ((99 : ℝ) / 100) ^ M := by
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [zhaoWeight_zero]
    norm_num
  · have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
    rw [zhaoWeight_eq_sum_sumFreeSubsets hM]
    set P := (M - 1) / 2
    have hφ_sq : (13 : ℝ) / 5 ≤ Real.goldenRatio ^ 2 := by
      rw [Real.goldenRatio_sq, Real.goldenRatio]
      have h5 : (2.2 : ℝ) ≤ √5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hφ_cube : (4 : ℝ) ≤ Real.goldenRatio ^ 3 := by
      have h5 : (2.2 : ℝ) ≤ √5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hφ_ge : (1.6 : ℝ) ≤ Real.goldenRatio := by
        rw [Real.goldenRatio]
        linarith
      calc
        (4 : ℝ) ≤ (1.6 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.goldenRatio ^ 3 := pow_le_pow_left₀ (by norm_num) hφ_ge 3
    have hzpow_le : Real.goldenRatio ^ (-((M + 2 : ℕ) : ℤ)) ≤
        (Real.goldenRatio ^ 3)⁻¹ * ((Real.goldenRatio ^ 2)⁻¹) ^ P := by
      have hle_exp : 2 * P + 3 ≤ M + 2 := by omega
      have hpow_mono : Real.goldenRatio ^ (2 * P + 3) ≤ Real.goldenRatio ^ (M + 2) :=
        pow_le_pow_right₀ Real.one_lt_goldenRatio.le hle_exp
      rw [zpow_neg, zpow_natCast]
      have hpos : 0 < Real.goldenRatio ^ (2 * P + 3) := pow_pos Real.goldenRatio_pos _
      have heq : (Real.goldenRatio ^ (2 * P + 3))⁻¹ =
          (Real.goldenRatio ^ 3)⁻¹ * ((Real.goldenRatio ^ 2)⁻¹) ^ P := by
        rw [pow_add, pow_mul, mul_inv, inv_pow, mul_comm]
      rw [← heq]
      exact inv_anti₀ hpos hpow_mono
    have hrat_pow : ((5 : ℝ) / 2) ^ P * ((Real.goldenRatio ^ 2)⁻¹) ^ P ≤
        ((99 : ℝ) / 100) ^ (2 * P) := by
      rw [← mul_pow, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ P
      have hinv_le : (Real.goldenRatio ^ 2)⁻¹ ≤ 5 / 13 := by
        rw [inv_le_comm₀ (pow_pos Real.goldenRatio_pos 2) (by norm_num)]
        simpa using hφ_sq
      calc
        (5 : ℝ) / 2 * (Real.goldenRatio ^ 2)⁻¹ ≤ (5 / 2) * (5 / 13) :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        _ ≤ ((99 : ℝ) / 100) ^ 2 := by norm_num
    have h99_pow : ((99 : ℝ) / 100) ^ (2 * P) ≤ (2 : ℝ) * ((99 : ℝ) / 100) ^ M := by
      rcases eq_or_ne M 1 with rfl | hM1
      · dsimp only [P]
        norm_num
      · have h2P_ge : M - 2 ≤ 2 * P := by omega
        have h1 : ((99 : ℝ) / 100) ^ (2 * P) ≤ ((99 : ℝ) / 100) ^ (M - 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2P_ge
        have hM_eq : M = (M - 2) + 2 := by omega
        calc
          ((99 : ℝ) / 100) ^ (2 * P) ≤ ((99 : ℝ) / 100) ^ (M - 2) := h1
          _ ≤ (2 * ((99 : ℝ) / 100) ^ 2) * ((99 : ℝ) / 100) ^ (M - 2) := by
            have hnn : (0 : ℝ) ≤ ((99 : ℝ) / 100) ^ (M - 2) := by positivity
            nlinarith
          _ = 2 * ((99 : ℝ) / 100) ^ M := by
            nth_rw 2 [hM_eq]
            rw [pow_add]
            ring
    have hinv3 : (Real.goldenRatio ^ 3)⁻¹ ≤ (1 : ℝ) / 4 := by
      rw [inv_le_comm₀ (pow_pos Real.goldenRatio_pos 3) (by norm_num)]
      simpa using hφ_cube
    have hP1_le : ((P : ℝ) + 1) ≤ (M : ℝ) := by
      have : P + 1 ≤ M := by omega
      exact_mod_cast this
    calc
      Real.goldenRatio ^ (-((M + 2 : ℕ) : ℤ)) *
          ∑ A ∈ sumFreeSubsets M, (Real.goldenRatio⁻¹) ^ (sumForcedSet M A).card
          ≤ ((Real.goldenRatio ^ 3)⁻¹ * ((Real.goldenRatio ^ 2)⁻¹) ^ P) *
              (((P : ℝ) + 1) * ((5 : ℝ) / 2) ^ P) :=
            mul_le_mul hzpow_le (sum_sumFreeSubsets_le M)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (Real.goldenRatio ^ 3)⁻¹ * ((P : ℝ) + 1) *
            (((5 : ℝ) / 2) ^ P * ((Real.goldenRatio ^ 2)⁻¹) ^ P) := by ring
      _ ≤ ((1 : ℝ) / 4) * (M : ℝ) * (2 * ((99 : ℝ) / 100) ^ M) := by
            refine mul_le_mul
              (mul_le_mul hinv3 hP1_le (by positivity) (by norm_num))
              (hrat_pow.trans h99_pow) (by positivity) (by positivity)
      _ ≤ 2 * (M : ℝ) * ((99 : ℝ) / 100) ^ M := by
            have hnn : (0 : ℝ) ≤ (M : ℝ) * ((99 : ℝ) / 100) ^ M := by positivity
            nlinarith

/-- Zhao's golden-ratio weight series `∑_{M=0}^∞ zhaoWeight M` is summable in `ℝ`. -/
theorem summable_zhaoWeight : Summable zhaoWeight := by
  have hdom : Summable (fun M : ℕ ↦ 2 * ((M : ℝ) * ((99 : ℝ) / 100) ^ M)) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(99 : ℝ) / 100‖ < 1)).summable).mul_left 2
  refine Summable.of_nonneg_of_le zhaoWeight_nonneg (fun M ↦ ?_) hdom
  simpa only [mul_assoc] using zhaoWeight_le M

end ThreeStateEigenvectorBound

end PaperLib.AddSubmonoid
