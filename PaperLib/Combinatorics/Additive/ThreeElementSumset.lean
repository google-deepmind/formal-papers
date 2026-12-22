module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.ProgressionSumset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Element Cauchy–Davenport Bounds over `ℤ` and AP-Covered Subsets of `ZMod p`

This module proves the three-element Cauchy–Davenport bounds of Bollobás–Leader–Tiba over `ℤ` and
Fox–Luo–Pham–Zhou for arithmetic-progression-covered subsets of `ZMod p`.

## Main declarations

* `Int.exists_subset_card_le_three_card_add_ge`: Bollobás–Leader–Tiba three-element sumset bound
  in `ℤ`.
* `ZMod.IsContainedInAP`, `ZMod.isContainedInAP_def`, `ZMod.isContainedInAP_iff`: arithmetic
  progression cover predicate in `ZMod p`.
* `ZMod.exists_subset_card_le_three_card_add_ge_of_ap_cover`: three-element Cauchy–Davenport
  bound for nonempty subsets `A, B ⊆ ZMod p` of equal size `≤ c * p` when `B` is covered by an
  arithmetic progression of length `(1 + c) * #B`.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise BigOperators

/-! ### Three-Element Cauchy–Davenport Theorem over `ℤ` -/

section IntThreeElement

open Finset

private lemma int_avg_gt {n ñ s : ℝ} (hn : 4 ≤ n) (hñ : ñ ≤ n) (hs : s = 16 * n * n) :
    (n - 1) * (2 * n - 2) <
      (n - 1) * (n + ñ) + n * ((n - 1) - ñ - 4 * n / s) := by
  have hn_pos : 0 < n := by linarith
  have hs_pos : 0 < s := by rw [hs]; positivity
  have h4ns : 4 * n * n / s = 1 / 4 := by
    rw [div_eq_iff hs_pos.ne', hs]
    ring
  have hid : (n - 1) * (n + ñ) + n * ((n - 1) - ñ - 4 * n / s) =
      (n - 1) * (2 * n - 2) + (2 * (n - 1) - ñ - 4 * n * n / s) := by
    have : n * (4 * n / s) = 4 * n * n / s := by ring
    linarith [show (n - 1) * (n + ñ) + n * ((n - 1) - ñ) =
      (n - 1) * (2 * n - 2) + (2 * (n - 1) - ñ) by ring]
  linarith

/-- **Bollobás–Leader–Tiba three-element bound over `ℤ`**: for nonempty finite subsets
`A, B ⊆ ℤ` with `#A = #B`, there exists `B' ⊆ B` with `#B' ≤ 3` and
`2 * #A - 1 ≤ #(A + B')`. -/
theorem Int.exists_subset_card_le_three_card_add_ge {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) :
    ∃ B' ⊆ B, #B' ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B') := by
  by_cases hn3 : #A ≤ 3
  · refine ⟨B, Subset.rfl, by omega, ?_⟩
    exact (cauchy_davenport_of_isAddTorsionFree hA hB).trans' (by omega)
  · push Not at hn3
    let bmin := B.min' hB
    let bmax := B.max' hB
    set B₀ : Finset ℤ := B.image (· - bmin)
    have hB₀_card : #B₀ = #A := (card_image_of_injective B sub_left_injective).trans hAB.symm
    have h0B₀ : (0 : ℤ) ∈ B₀ := mem_image.mpr ⟨bmin, min'_mem B hB, sub_self bmin⟩
    let x : ℤ := bmax - bmin
    have hxB₀ : x ∈ B₀ := mem_image.mpr ⟨bmax, max'_mem B hB, rfl⟩
    have hx_pos : 0 < x := by
      have hne : bmin ≠ bmax := by
        intro heq
        have hsub : B ⊆ ({bmin} : Finset ℤ) := fun z hz ↦ mem_singleton.mpr <|
          le_antisymm ((le_max' B z hz).trans_eq heq.symm) (min'_le B z hz)
        have hle1 : #B ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
        omega
      have hle : bmin ≤ bmax := min'_le B bmax (max'_mem B hB)
      omega
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hnonneg : ∀ y ∈ B₀, 0 ≤ y ∧ y ≤ x := by
      intro y hy
      rcases mem_image.mp hy with ⟨b, hb, rfl⟩
      have h1 := min'_le B b hb
      have h2 := le_max' B b hb
      omega
    let s : ℕ := 16 * #A * #A
    have hs : 1 ≤ s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hgap : ∀ b₁ ∈ B₀.erase x, ∀ b₂ ∈ B₀.erase x,
        ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x := by
      intro b₁ hb₁ b₂ hb₂ t ht _ heq
      have hb₁' := hnonneg b₁ (erase_subset _ _ hb₁)
      have hb₂' := hnonneg b₂ (erase_subset _ _ hb₂)
      have hlt₁ : b₁ < x := lt_of_le_of_ne hb₁'.2 (mem_erase.mp hb₁).1
      have hlt₂ : b₂ < x := lt_of_le_of_ne hb₂'.2 (mem_erase.mp hb₂).1
      have habs_lt : |b₂ - b₁| < x := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have heq_abs : |b₂ - b₁| = |t| * x := by
        have htx : t • x = t * x := smul_eq_mul t x
        rw [heq, htx, abs_mul, abs_of_pos hx_pos]
      nlinarith
    have hx_ord : ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({x} : Finset ℤ))) → m • x ≠ 0 := by
      intro m hm _ h0
      rw [nsmul_eq_mul] at h0
      have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
      exact hx0 ((mul_eq_zero.mp h0).resolve_left hm_ne)
    set B' : Finset ℤ := B₀.erase x
    have hB'_card : #B' = #A - 1 := by rw [card_erase_of_mem hxB₀, hB₀_card]
    have hB'r : (#B' : ℝ) = (#A : ℝ) - 1 := by
      rw [hB'_card, Nat.cast_sub (by omega : 1 ≤ #A), Nat.cast_one]
    have hñ_le : #((A + ({x} : Finset ℤ)) \ A) ≤ #A := by
      calc #((A + ({x} : Finset ℤ)) \ A) ≤ #(A + ({x} : Finset ℤ)) := card_le_card sdiff_subset
        _ = #A := card_add_singleton A x
    have hstep_sum : ∀ b ∈ B',
        #(A + ({0, x, b} : Finset ℤ)) =
          #(A ∪ (A + ({x} : Finset ℤ))) +
            #((A + ({b} : Finset ℤ)) \ (A ∪ (A + ({x} : Finset ℤ)))) := by
      intro b _
      have hunion : A + ({0, x, b} : Finset ℤ) =
          (A ∪ (A + ({x} : Finset ℤ))) ∪ (A + ({b} : Finset ℤ)) := by
        ext y
        simp only [mem_add, mem_insert, mem_singleton, mem_union]
        constructor
        · rintro ⟨a, ha, w, hw, rfl⟩
          rcases hw with rfl | rfl | hw
          · exact Or.inl (Or.inl (by simpa using ha))
          · exact Or.inl (Or.inr ⟨a, ha, x, rfl, rfl⟩)
          · exact Or.inr ⟨a, ha, w, hw, rfl⟩
        · rintro ((hy | ⟨a, ha, w, rfl, rfl⟩) | ⟨a, ha, w, hw, rfl⟩)
          · exact ⟨y, hy, 0, Or.inl rfl, add_zero y⟩
          · exact ⟨a, ha, x, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨a, ha, w, Or.inr (Or.inr hw), rfl⟩
      rw [hunion]
      have hunion2 : (A ∪ (A + ({x} : Finset ℤ))) ∪ (A + ({b} : Finset ℤ)) =
          (A ∪ (A + ({x} : Finset ℤ))) ∪
            ((A + ({b} : Finset ℤ)) \ (A ∪ (A + ({x} : Finset ℤ)))) := by
        ext y; simp only [mem_union, mem_sdiff]; tauto
      rw [hunion2, card_union_of_disjoint disjoint_sdiff_self_right]
    have hsum_real : (#B' : ℝ) * (2 * (#A : ℝ) - 2) <
        ∑ b ∈ B', (#(A + ({0, x, b} : Finset ℤ)) : ℝ) := by
      have hdouble := sum_sdiff_union_translate_eq A B' (A ∪ (A + ({x} : Finset ℤ)))
      have hS_card : #(A ∪ (A + ({x} : Finset ℤ))) = #A + #((A + ({x} : Finset ℤ)) \ A) := by
        have hunion : A ∪ (A + ({x} : Finset ℤ)) =
            A ∪ ((A + ({x} : Finset ℤ)) \ A) := by
          ext y; simp only [mem_union, mem_sdiff]; tauto
        rw [hunion, card_union_of_disjoint disjoint_sdiff_self_right]
      have hsum_eq : ∑ b ∈ B', (#(A + ({0, x, b} : Finset ℤ)) : ℝ) =
          (#B' : ℝ) * ((#A : ℝ) + (#((A + ({x} : Finset ℤ)) \ A) : ℝ)) +
            ∑ a ∈ A, ((#B' : ℝ) -
              (#((({a} : Finset ℤ) + B') ∩ (A ∪ (A + ({x} : Finset ℤ)))) : ℝ)) := by
        have h1 : ∀ b ∈ B', (#(A + ({0, x, b} : Finset ℤ)) : ℝ) =
            ((#A : ℝ) + (#((A + ({x} : Finset ℤ)) \ A) : ℝ)) +
              (#((A + ({b} : Finset ℤ)) \ (A ∪ (A + ({x} : Finset ℤ)))) : ℝ) := by
          intro b hb
          have hnat : #(A + ({0, x, b} : Finset ℤ)) =
              (#A + #((A + ({x} : Finset ℤ)) \ A)) +
                #((A + ({b} : Finset ℤ)) \ (A ∪ (A + ({x} : Finset ℤ)))) := by
            rw [hstep_sum b hb, hS_card]
          have hr := congrArg (Nat.cast : ℕ → ℝ) hnat
          rwa [Nat.cast_add, Nat.cast_add] at hr
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]
        congr 1
        have hd_real : (∑ b ∈ B',
            (#((A + ({b} : Finset ℤ)) \ (A ∪ (A + ({x} : Finset ℤ)))) : ℝ)) =
            ∑ a ∈ A, ((#B' -
              #((({a} : Finset ℤ) + B') ∩ (A ∪ (A + ({x} : Finset ℤ)))) : ℕ) : ℝ) := by
          have hr := congrArg (Nat.cast : ℕ → ℝ) hdouble
          rwa [Nat.cast_sum, Nat.cast_sum] at hr
        rw [hd_real]
        refine sum_congr rfl fun a _ ↦ ?_
        have hle : #((({a} : Finset ℤ) + B') ∩ (A ∪ (A + ({x} : Finset ℤ)))) ≤ #B' :=
          (card_le_card inter_subset_left).trans_eq (card_singleton_add a B')
        rw [Nat.cast_sub hle]
      have hlow : (#A : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset ℤ)) \ A) : ℝ) -
          4 * (#A : ℝ) / (s : ℝ)) ≤
          ∑ a ∈ A, ((#B' : ℝ) -
            (#((({a} : Finset ℤ) + B') ∩ (A ∪ (A + ({x} : Finset ℤ)))) : ℝ)) := by
        calc (#A : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset ℤ)) \ A) : ℝ) -
              4 * (#A : ℝ) / (s : ℝ))
            = ∑ _a ∈ A, (((#A : ℝ) - 1) - (#((A + ({x} : Finset ℤ)) \ A) : ℝ) -
                4 * (#A : ℝ) / (s : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ A, ((#B' : ℝ) -
                (#((({a} : Finset ℤ) + B') ∩ (A ∪ (A + ({x} : Finset ℤ)))) : ℝ)) := by
              refine sum_le_sum fun a _ ↦ ?_
              have hc := card_inter_add_translate_le_of_gap (A := A) (A'' := ∅) (B' := B')
                (k' := 0) hs (by omega) hx_ord hgap (fun _ ↦ by simp) a
              rw [sdiff_empty] at hc
              linarith only [hc, hB'r]
      have hn_ge4 : (4 : ℝ) ≤ #A := (Nat.ofNat_le_cast (α := ℝ)).mpr (by omega)
      have hñ_r : (#((A + ({x} : Finset ℤ)) \ A) : ℝ) ≤ #A := (Nat.cast_le (α := ℝ)).mpr hñ_le
      have hs_eq : (s : ℝ) = 16 * (#A : ℝ) * (#A : ℝ) := by
        dsimp [s]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have halg := int_avg_gt hn_ge4 hñ_r hs_eq
      calc (#B' : ℝ) * (2 * (#A : ℝ) - 2)
          = ((#A : ℝ) - 1) * (2 * (#A : ℝ) - 2) := by rw [hB'r]
        _ < ((#A : ℝ) - 1) * ((#A : ℝ) + (#((A + ({x} : Finset ℤ)) \ A) : ℝ)) +
              (#A : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset ℤ)) \ A) : ℝ) -
                4 * (#A : ℝ) / (s : ℝ)) := halg
        _ = (#B' : ℝ) * ((#A : ℝ) + (#((A + ({x} : Finset ℤ)) \ A) : ℝ)) +
              (#A : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset ℤ)) \ A) : ℝ) -
                4 * (#A : ℝ) / (s : ℝ)) := by rw [hB'r]
        _ ≤ (#B' : ℝ) * ((#A : ℝ) + (#((A + ({x} : Finset ℤ)) \ A) : ℝ)) +
              ∑ a ∈ A, ((#B' : ℝ) -
                (#((({a} : Finset ℤ) + B') ∩ (A ∪ (A + ({x} : Finset ℤ)))) : ℝ)) :=
            add_le_add_right hlow _
        _ = ∑ b ∈ B', (#(A + ({0, x, b} : Finset ℤ)) : ℝ) := hsum_eq.symm
    obtain ⟨b, hb, hb_gt⟩ : ∃ b ∈ B',
        (2 * (#A : ℝ) - 2) < (#(A + ({0, x, b} : Finset ℤ)) : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hle_sum : ∑ b ∈ B', (#(A + ({0, x, b} : Finset ℤ)) : ℝ) ≤
          (#B' : ℝ) * (2 * (#A : ℝ) - 2) := by
        calc ∑ b ∈ B', (#(A + ({0, x, b} : Finset ℤ)) : ℝ)
            ≤ ∑ _b ∈ B', (2 * (#A : ℝ) - 2) := sum_le_sum hnone
          _ = (#B' : ℝ) * (2 * (#A : ℝ) - 2) := by rw [sum_const, nsmul_eq_mul]
      exact absurd (hsum_real.trans_le hle_sum) (lt_irrefl _)
    have hb_mem_B₀ : b ∈ B₀ := erase_subset _ _ hb
    rcases mem_image.mp hb_mem_B₀ with ⟨borig, hb_orig, rfl⟩
    refine ⟨({bmin, bmax, borig} : Finset ℤ), ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact min'_mem B hB
      · rcases mem_insert.mp hz with rfl | hz
        · exact max'_mem B hB
        · rw [mem_singleton] at hz
          exact hz ▸ hb_orig
    · calc #({bmin, bmax, borig} : Finset ℤ)
          ≤ #({bmax, borig} : Finset ℤ) + 1 := card_insert_le _ _
        _ ≤ (#({borig} : Finset ℤ) + 1) + 1 := by gcongr; exact card_insert_le _ _
        _ = 3 := by rw [card_singleton]
    · have heq_trans : A + ({bmin, bmax, borig} : Finset ℤ) =
          (A + ({0, x, borig - bmin} : Finset ℤ)).image (· + bmin) := by
        ext y
        simp only [mem_add, mem_insert, mem_singleton, mem_image]
        constructor
        · rintro ⟨a, ha, z, hz, rfl⟩
          refine ⟨a + (z - bmin), ⟨a, ha, z - bmin, ?_, rfl⟩, by abel⟩
          rcases hz with rfl | rfl | rfl
          · exact Or.inl (sub_self bmin)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro ⟨u, ⟨a, ha, z, hz, rfl⟩, rfl⟩
          refine ⟨a, ha, z + bmin, ?_, by abel⟩
          rcases hz with rfl | rfl | rfl
          · exact Or.inl (zero_add bmin)
          · exact Or.inr (Or.inl (by dsimp [x]; abel))
          · exact Or.inr (Or.inr (sub_add_cancel borig bmin))
      rw [heq_trans, card_image_of_injective _ (add_left_injective bmin)]
      have hsub : ((2 * #A - 2 : ℕ) : ℝ) = 2 * (#A : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * #A), Nat.cast_mul, Nat.cast_ofNat]
      have hlt_r : ((2 * #A - 2 : ℕ) : ℝ) < (#(A + ({0, x, borig - bmin} : Finset ℤ)) : ℝ) :=
        hsub.symm ▸ hb_gt
      have hgt_nat : 2 * #A - 2 < #(A + ({0, x, borig - bmin} : Finset ℤ)) :=
        (Nat.cast_lt (α := ℝ)).mp hlt_r
      omega

end IntThreeElement

/-! ### Three-Element Cauchy–Davenport Theorem for AP-Covered Subsets of `ZMod p` -/

section ZModAPCover

open Finset

/-- A finite subset `B ⊆ ZMod p` is *contained in an arithmetic progression of length `L`* if there
exist `x₀, d : ZMod p` (with `d ≠ 0` whenever `2 ≤ #B`) such that every `b ∈ B` is of the form
`x₀ + i • d` for some `i : ℕ` with `(i : ℝ) ≤ L`. -/
def ZMod.IsContainedInAP {p : ℕ} (B : Finset (ZMod p)) (L : ℝ) : Prop :=
  ∃ x₀ d : ZMod p, (2 ≤ #B → d ≠ 0) ∧ ∀ b ∈ B, ∃ i : ℕ, (i : ℝ) ≤ L ∧ b = x₀ + i • d

/-- Definitional unfolding of `ZMod.IsContainedInAP`. -/
theorem ZMod.isContainedInAP_def {p : ℕ} (B : Finset (ZMod p)) (L : ℝ) :
    ZMod.IsContainedInAP B L =
      (∃ x₀ d : ZMod p, (2 ≤ #B → d ≠ 0) ∧ ∀ b ∈ B, ∃ i : ℕ, (i : ℝ) ≤ L ∧ b = x₀ + i • d) :=
  rfl

/-- Logical characterization of `ZMod.IsContainedInAP`. -/
@[simp, grind =]
theorem ZMod.isContainedInAP_iff {p : ℕ} {B : Finset (ZMod p)} {L : ℝ} :
    ZMod.IsContainedInAP B L ↔
      ∃ x₀ d : ZMod p, (2 ≤ #B → d ≠ 0) ∧ ∀ b ∈ B, ∃ i : ℕ, (i : ℝ) ≤ L ∧ b = x₀ + i • d :=
  Iff.rfl

/-- **Three-element Cauchy–Davenport bound for progression-covered subsets of `ZMod p`**:
there exists `c > 0` such that for every prime `p` and nonempty `A, B : Finset (ZMod p)` with
`#A = #B`, `(#A : ℝ) ≤ c * p`, and `ZMod.IsContainedInAP B ((1 + c) * #B)`, there exists
`B' ⊆ B` with `#B' ≤ 3` and `2 * #A - 1 ≤ #(A + B')`. -/
theorem ZMod.exists_subset_card_le_three_card_add_ge_of_ap_cover :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)},
        A.Nonempty → B.Nonempty → #A = #B → (#A : ℝ) ≤ c * p →
        ZMod.IsContainedInAP B ((1 + c) * #B) →
        ∃ B' ⊆ B, #B' ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B') := by
  refine ⟨1 / 100000, by norm_num, fun {p} hp {A B} hA hB hAB hAp hAP ↦ ?_⟩
  have hp_prime : p.Prime := hp.out
  have hp_pos : 0 < p := hp_prime.pos
  by_cases hn3 : #A ≤ 3
  · refine ⟨B, Subset.rfl, by omega, ?_⟩
    have hcd := ZMod.cauchy_davenport hp_prime hA hB
    have hle_p : #A + #B - 1 ≤ p := by
      have h1 : (2 * (#A : ℝ)) ≤ p := by linarith
      have h2 : ((2 * #A : ℕ) : ℝ) ≤ (p : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
      have h3 : 2 * #A ≤ p := (Nat.cast_le (α := ℝ)).mp h2
      omega
    omega
  · push Not at hn3
    rcases hAP with ⟨x₀, d, hd_ne, hB_prog⟩
    have hd : d ≠ 0 := hd_ne (by omega)
    let idx : ↥B → ℕ := fun b ↦ (hB_prog b.val b.property).choose
    have hidx_le : ∀ b : ↥B, (idx b : ℝ) ≤ (1 + 1 / 100000 : ℝ) * #B :=
      fun b ↦ (hB_prog b.val b.property).choose_spec.1
    have hidx_eq : ∀ b : ↥B, (b : ZMod p) = x₀ + (idx b) • d :=
      fun b ↦ (hB_prog b.val b.property).choose_spec.2
    let I : Finset ℕ := B.attach.image idx
    have hI_ne : I.Nonempty := by
      obtain ⟨b, hb⟩ := hB
      exact ⟨idx ⟨b, hb⟩, mem_image_of_mem idx (mem_attach B ⟨b, hb⟩)⟩
    have hI_inj : Function.Injective idx := by
      intro b₁ b₂ heq
      apply Subtype.ext
      rw [hidx_eq b₁, hidx_eq b₂, heq]
    have hI_card : #I = #B := by rw [card_image_of_injective _ hI_inj, card_attach]
    let imin := I.min' hI_ne
    let imax := I.max' hI_ne
    have hmin_lt_max : imin < imax := by
      have hle := min'_le I imax (max'_mem I hI_ne)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hsub : I ⊆ {imin} := fun z hz ↦ mem_singleton.mpr <|
        le_antisymm ((le_max' I z hz).trans_eq heq.symm) (min'_le I z hz)
      have hle1 : #I ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
      omega
    let m : ℕ := imax - imin
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hmin_lt_max
    have hm_le : (m : ℝ) ≤ (1 + 1 / 100000 : ℝ) * #B := by
      rcases mem_image.mp (max'_mem I hI_ne) with ⟨bmax, _, hmax_eq⟩
      have h1 : (imax : ℝ) ≤ (1 + 1 / 100000 : ℝ) * #B := by
        have hb := hidx_le bmax
        rwa [hmax_eq] at hb
      have h2 : (m : ℝ) ≤ imax := (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le imax imin)
      linarith
    have hp_ge : 100000 * #A ≤ p := by
      have h1 : ((100000 * #A : ℕ) : ℝ) ≤ (p : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact (Nat.cast_le (α := ℝ)).mp h1
    have hm_lt_p : m < p := by
      have hBr : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
      have hn_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (by omega)
      have h1 : (m : ℝ) < (p : ℝ) := by linarith
      exact (Nat.cast_lt (α := ℝ)).mp h1
    let x : ZMod p := m • d
    have hx_ne : x ≠ 0 := by
      intro h0
      have h1 : (m : ZMod p) * d = 0 := by simpa only [x, nsmul_eq_mul] using h0
      have hm0 : (m : ZMod p) = 0 := (mul_eq_zero.mp h1).resolve_right hd
      have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm0
      exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt_p)
    let x₀' : ZMod p := x₀ + imin • d
    set B₀ : Finset (ZMod p) := B.image (· - x₀')
    have hB₀_card : #B₀ = #A := (card_image_of_injective B sub_left_injective).trans hAB.symm
    have h0B₀ : (0 : ZMod p) ∈ B₀ := by
      rcases mem_image.mp (min'_mem I hI_ne) with ⟨bmin, _, hmin_eq⟩
      refine mem_image.mpr ⟨bmin.val, bmin.property, ?_⟩
      rw [hidx_eq bmin, show idx bmin = imin from hmin_eq]
      dsimp [x₀']; abel
    have hxB₀ : x ∈ B₀ := by
      rcases mem_image.mp (max'_mem I hI_ne) with ⟨bmax, _, hmax_eq⟩
      refine mem_image.mpr ⟨bmax.val, bmax.property, ?_⟩
      rw [hidx_eq bmax, show idx bmax = imax from hmax_eq]
      dsimp [x, x₀', m]
      have hsum : imin + (imax - imin) = imax := Nat.add_sub_cancel' hmin_lt_max.le
      calc x₀ + imax • d - (x₀ + imin • d)
          = (imin + (imax - imin)) • d - imin • d := by rw [hsum]; abel
        _ = (imax - imin) • d := by rw [add_nsmul]; abel
    have hx_ord : ∀ k : ℕ, 0 < k → k ≤ 2 * #A → k • x ≠ 0 := by
      intro k hk1 hk2 h0
      have hk0 : (k : ZMod p) = 0 := by
        have h1 : (k : ZMod p) * x = 0 := by simpa only [nsmul_eq_mul] using h0
        exact (mul_eq_zero.mp h1).resolve_right hx_ne
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hk0
      have hle_p : p ≤ k := Nat.le_of_dvd hk1 hdvd
      omega
    let s : ℕ := 40000
    have hs : 1 ≤ s := by omega
    have hgap : ∀ b₁ ∈ B₀.erase x, ∀ b₂ ∈ B₀.erase x,
        ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x := by
      intro b₁ hb₁ b₂ hb₂ t ht_pos ht_le heq
      rcases mem_image.mp (erase_subset _ _ hb₁) with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp (erase_subset _ _ hb₂) with ⟨u₂, hu₂, rfl⟩
      let i₁ := idx ⟨u₁, hu₁⟩
      let i₂ := idx ⟨u₂, hu₂⟩
      have hu₁_eq : u₁ = x₀ + i₁ • d := hidx_eq ⟨u₁, hu₁⟩
      have hu₂_eq : u₂ = x₀ + i₂ • d := hidx_eq ⟨u₂, hu₂⟩
      have hi₁_ge : imin ≤ i₁ := min'_le I i₁ (mem_image_of_mem idx (mem_attach B ⟨u₁, hu₁⟩))
      have hi₂_ge : imin ≤ i₂ := min'_le I i₂ (mem_image_of_mem idx (mem_attach B ⟨u₂, hu₂⟩))
      have hi₁_lt : i₁ < imax := by
        have hle := le_max' I i₁ (mem_image_of_mem idx (mem_attach B ⟨u₁, hu₁⟩))
        refine lt_of_le_of_ne hle ?_
        intro heq_i
        apply (mem_erase.mp hb₁).1
        rw [hu₁_eq, heq_i]
        dsimp [x, x₀', m]
        have hsum : imin + (imax - imin) = imax := Nat.add_sub_cancel' hmin_lt_max.le
        calc x₀ + imax • d - (x₀ + imin • d)
            = (imin + (imax - imin)) • d - imin • d := by rw [hsum]; abel
          _ = (imax - imin) • d := by rw [add_nsmul]; abel
      have hi₂_lt : i₂ < imax := by
        have hle := le_max' I i₂ (mem_image_of_mem idx (mem_attach B ⟨u₂, hu₂⟩))
        refine lt_of_le_of_ne hle ?_
        intro heq_i
        apply (mem_erase.mp hb₂).1
        rw [hu₂_eq, heq_i]
        dsimp [x, x₀', m]
        have hsum : imin + (imax - imin) = imax := Nat.add_sub_cancel' hmin_lt_max.le
        calc x₀ + imax • d - (x₀ + imin • d)
            = (imin + (imax - imin)) • d - imin • d := by rw [hsum]; abel
          _ = (imax - imin) • d := by rw [add_nsmul]; abel
      let diff : ℤ := ((i₂ : ℤ) - (i₁ : ℤ)) - t * (m : ℤ)
      have hdiff_zero : (diff : ZMod p) = 0 := by
        have h1 : (diff : ZMod p) * d = 0 := by
          have hx_zmod : t • x = (t : ZMod p) * (m : ZMod p) * d := by
            dsimp [x]
            rw [zsmul_eq_mul, nsmul_eq_mul, mul_assoc]
          have hb1_zmod : u₁ - x₀' = ((i₁ : ZMod p) - (imin : ZMod p)) * d := by
            rw [hu₁_eq]; dsimp [x₀']
            rw [nsmul_eq_mul, nsmul_eq_mul]; ring
          have hb2_zmod : u₂ - x₀' = ((i₂ : ZMod p) - (imin : ZMod p)) * d := by
            rw [hu₂_eq]; dsimp [x₀']
            rw [nsmul_eq_mul, nsmul_eq_mul]; ring
          have heq_zmod : (u₂ - x₀') - (u₁ - x₀') - t • x = 0 := sub_eq_zero.mpr heq
          rw [hb1_zmod, hb2_zmod, hx_zmod] at heq_zmod
          calc (diff : ZMod p) * d
              = (((i₂ : ZMod p) - (i₁ : ZMod p) - (t : ZMod p) * (m : ZMod p)) * d) := by
                  dsimp [diff]; push_cast; rfl
            _ = ((i₂ : ZMod p) - (imin : ZMod p)) * d -
                  ((i₁ : ZMod p) - (imin : ZMod p)) * d -
                    (t : ZMod p) * (m : ZMod p) * d := by ring
            _ = 0 := heq_zmod
        exact (mul_eq_zero.mp h1).resolve_right hd
      have hdvd : (p : ℤ) ∣ diff := (ZMod.intCast_zmod_eq_zero_iff_dvd diff p).mp hdiff_zero
      have hm_int : (m : ℤ) = (imax : ℤ) - (imin : ℤ) := Nat.cast_sub hmin_lt_max.le
      have hm_int_pos : 0 < (m : ℤ) := Int.natCast_pos.mpr hm_pos
      have hdiff_ne : diff ≠ 0 := by
        have h1 : |(i₂ : ℤ) - (i₁ : ℤ)| < (m : ℤ) := by
          have : (imin : ℤ) ≤ i₁ := Int.ofNat_le.mpr hi₁_ge
          have : (imin : ℤ) ≤ i₂ := Int.ofNat_le.mpr hi₂_ge
          have : (i₁ : ℤ) < imax := Int.ofNat_lt.mpr hi₁_lt
          have : (i₂ : ℤ) < imax := Int.ofNat_lt.mpr hi₂_lt
          exact abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
        have h2 : (m : ℤ) ≤ |t| * (m : ℤ) := by nlinarith
        intro hzero
        have h3 : (i₂ : ℤ) - (i₁ : ℤ) = t * (m : ℤ) := sub_eq_zero.mp hzero
        have h4 : |(i₂ : ℤ) - (i₁ : ℤ)| = |t| * (m : ℤ) := by
          rw [h3, abs_mul, abs_of_pos hm_int_pos]
        linarith
      have hdvd_abs : (p : ℤ) ∣ |diff| := by
        rcases le_or_gt 0 diff with hnonneg | hneg
        · rwa [abs_of_nonneg hnonneg]
        · rw [abs_of_neg hneg]
          exact hdvd.neg_right
      have hp_le : (p : ℤ) ≤ |diff| := Int.le_of_dvd (abs_pos.mpr hdiff_ne) hdvd_abs
      have hdiff_bound : |diff| ≤ (40001 : ℤ) * (m : ℤ) := by
        have h1 : |(i₂ : ℤ) - (i₁ : ℤ)| ≤ (m : ℤ) := by
          have : (imin : ℤ) ≤ i₁ := Int.ofNat_le.mpr hi₁_ge
          have : (imin : ℤ) ≤ i₂ := Int.ofNat_le.mpr hi₂_ge
          have : (i₁ : ℤ) < imax := Int.ofNat_lt.mpr hi₁_lt
          have : (i₂ : ℤ) < imax := Int.ofNat_lt.mpr hi₂_lt
          exact abs_sub_le_iff.mpr ⟨by omega, by omega⟩
        have h2 : |t * (m : ℤ)| ≤ (40000 : ℤ) * (m : ℤ) := by
          rw [abs_mul, abs_of_pos hm_int_pos]
          exact mul_le_mul_of_nonneg_right ht_le hm_int_pos.le
        calc |diff| = |((i₂ : ℤ) - (i₁ : ℤ)) - t * (m : ℤ)| := rfl
          _ ≤ |(i₂ : ℤ) - (i₁ : ℤ)| + |t * (m : ℤ)| := abs_sub _ _
          _ ≤ (m : ℤ) + (40000 : ℤ) * (m : ℤ) := add_le_add h1 h2
          _ = (40001 : ℤ) * (m : ℤ) := by ring
      have hdiff_real : (p : ℝ) ≤ 40001 * ((1 + 1 / 100000 : ℝ) * #A) := by
        have h1 : (p : ℝ) ≤ (|diff| : ℝ) := by exact_mod_cast hp_le
        have h2 : (|diff| : ℝ) ≤ 40001 * (m : ℝ) := by exact_mod_cast hdiff_bound
        have hBr : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
        linarith
      have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
      linarith
    let c₂ : ℝ := 1 / 2500
    let k' : ℕ := 5000
    set S : Finset (ZMod p) := A ∪ (A + ({x} : Finset (ZMod p)))
    set A'' : Finset (ZMod p) :=
      {a ∈ A | c₂ * (#A : ℝ) < (#((({a} : Finset (ZMod p)) + B₀.erase x) ∩ S) : ℝ)}
    have hA''_sub : A'' ⊆ A := filter_subset _ _
    have hdeg_out : ∀ a ∈ A \ A'',
        (#((({a} : Finset (ZMod p)) + B₀.erase x) ∩ S) : ℝ) ≤ c₂ * (#A : ℝ) := by
      intro a ha
      have haA : a ∈ A := (mem_sdiff.mp ha).1
      have hnot : a ∉ A'' := (mem_sdiff.mp ha).2
      simp only [A'', mem_filter, not_and, not_lt] at hnot
      exact hnot haA
    have hdense : ∀ u₀ : ZMod p, #{j ∈ Finset.range s | u₀ + j • x ∈ A''} ≤ k' := by
      intro u₀
      set J : Finset ℕ := {j ∈ Finset.range s | u₀ + j • x ∈ A''}
      have hdisj : Set.PairwiseDisjoint (J : Set ℕ)
          (fun j ↦ (({u₀ + j • x} : Finset (ZMod p)) + B₀.erase x) ∩ S) := by
        intro j₁ hj₁ j₂ hj₂ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro y hy₁ hy₂
        rcases mem_inter.mp hy₁ with ⟨hy1, _⟩
        rcases mem_inter.mp hy₂ with ⟨hy2, _⟩
        rcases mem_add.mp hy1 with ⟨u₁, hu₁, b₁, hb₁, h1⟩
        rcases mem_add.mp hy2 with ⟨u₂, hu₂, b₂, hb₂, h2⟩
        rw [mem_singleton] at hu₁ hu₂
        subst hu₁ hu₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hj₂_lt : j₂ < s := mem_range.mp (mem_filter.mp hj₂).1
          have habs : |((j₂ - j₁ : ℕ) : ℤ)| = ((j₂ - j₁ : ℕ) : ℤ) :=
            abs_of_nonneg (Int.natCast_nonneg _)
          have hgap' := hgap b₂ hb₂ b₁ hb₁ ((j₂ - j₁ : ℕ) : ℤ)
            (habs.symm ▸ (by omega : (1 : ℤ) ≤ ((j₂ - j₁ : ℕ) : ℤ)))
            (habs.symm ▸ Int.ofNat_le.mpr (by omega : j₂ - j₁ ≤ s))
          apply hgap'
          have hsum : j₁ + (j₂ - j₁) = j₂ := Nat.add_sub_cancel' hlt.le
          have h12 : (u₀ + j₁ • x) + b₁ = (u₀ + j₂ • x) + b₂ := h1.trans h2.symm
          have hsub : b₁ - b₂ = (u₀ + j₂ • x) - (u₀ + j₁ • x) := by
            calc b₁ - b₂ = ((u₀ + j₁ • x) + b₁) - (u₀ + j₁ • x) - b₂ := by abel
              _ = ((u₀ + j₂ • x) + b₂) - (u₀ + j₁ • x) - b₂ := by rw [h12]
              _ = (u₀ + j₂ • x) - (u₀ + j₁ • x) := by abel
          rw [hsub]
          calc (u₀ + j₂ • x) - (u₀ + j₁ • x) = j₂ • x - j₁ • x := by abel
            _ = (j₁ + (j₂ - j₁)) • x - j₁ • x := by rw [hsum]
            _ = (j₂ - j₁) • x := by rw [add_nsmul]; abel
            _ = ((j₂ - j₁ : ℕ) : ℤ) • x := by rw [natCast_zsmul]
        · have hj₁_lt : j₁ < s := mem_range.mp (mem_filter.mp hj₁).1
          have habs : |((j₁ - j₂ : ℕ) : ℤ)| = ((j₁ - j₂ : ℕ) : ℤ) :=
            abs_of_nonneg (Int.natCast_nonneg _)
          have hgap' := hgap b₁ hb₁ b₂ hb₂ ((j₁ - j₂ : ℕ) : ℤ)
            (habs.symm ▸ (by omega : (1 : ℤ) ≤ ((j₁ - j₂ : ℕ) : ℤ)))
            (habs.symm ▸ Int.ofNat_le.mpr (by omega : j₁ - j₂ ≤ s))
          apply hgap'
          have hsum : j₂ + (j₁ - j₂) = j₁ := Nat.add_sub_cancel' hlt.le
          have h12 : (u₀ + j₂ • x) + b₂ = (u₀ + j₁ • x) + b₁ := h2.trans h1.symm
          have hsub : b₂ - b₁ = (u₀ + j₁ • x) - (u₀ + j₂ • x) := by
            calc b₂ - b₁ = ((u₀ + j₂ • x) + b₂) - (u₀ + j₂ • x) - b₁ := by abel
              _ = ((u₀ + j₁ • x) + b₁) - (u₀ + j₂ • x) - b₁ := by rw [h12]
              _ = (u₀ + j₁ • x) - (u₀ + j₂ • x) := by abel
          rw [hsub]
          calc (u₀ + j₁ • x) - (u₀ + j₂ • x) = j₁ • x - j₂ • x := by abel
            _ = (j₂ + (j₁ - j₂)) • x - j₂ • x := by rw [hsum]
            _ = (j₁ - j₂) • x := by rw [add_nsmul]; abel
            _ = ((j₁ - j₂ : ℕ) : ℤ) • x := by rw [natCast_zsmul]
      have hsum_inter :
          ∑ j ∈ J, (#((({u₀ + j • x} : Finset (ZMod p)) + B₀.erase x) ∩ S) : ℝ) ≤
            2 * (#A : ℝ) := by
        have hsub_S : J.biUnion
            (fun j ↦ (({u₀ + j • x} : Finset (ZMod p)) + B₀.erase x) ∩ S) ⊆ S :=
          biUnion_subset.mpr fun _ _ ↦ inter_subset_right
        have hS_le : #S ≤ 2 * #A := by
          calc #S ≤ #A + #(A + ({x} : Finset (ZMod p))) := card_union_le _ _
            _ = 2 * #A := by rw [card_add_singleton, two_mul]
        have hnat : ∑ j ∈ J, #((({u₀ + j • x} : Finset (ZMod p)) + B₀.erase x) ∩ S) ≤ 2 * #A := by
          rw [← card_biUnion hdisj]
          exact (card_le_card hsub_S).trans hS_le
        have hr := (Nat.cast_le (α := ℝ)).mpr hnat
        rwa [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hr
      have hlow : (#J : ℝ) * (c₂ * (#A : ℝ)) ≤
          ∑ j ∈ J, (#((({u₀ + j • x} : Finset (ZMod p)) + B₀.erase x) ∩ S) : ℝ) := by
        calc (#J : ℝ) * (c₂ * (#A : ℝ)) = ∑ _j ∈ J, (c₂ * (#A : ℝ)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ J, (#((({u₀ + j • x} : Finset (ZMod p)) + B₀.erase x) ∩ S) : ℝ) := by
              refine sum_le_sum fun j hj ↦ ?_
              have hjA'' : u₀ + j • x ∈ A'' := (mem_filter.mp hj).2
              exact (mem_filter.mp hjA'').2.le
      have hn_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (by omega)
      have hJ_r : (#J : ℝ) ≤ (5000 : ℕ) := by
        have hmul : (#J : ℝ) * (#A : ℝ) ≤ 5000 * (#A : ℝ) := by
          dsimp [c₂] at hlow
          linarith only [hlow, hsum_inter]
        have h5000 : (#J : ℝ) ≤ 5000 := le_of_mul_le_mul_right hmul hn_pos
        simpa only [Nat.cast_ofNat] using h5000
      exact (Nat.cast_le (α := ℝ)).mp hJ_r
    obtain ⟨B₃, hB₃_sub, hB₃_card, hB₃_ge⟩ :=
      exists_subset_card_le_three_card_add_ge_of_gap (G := ZMod p) (A := A) (A'' := A'')
        (B := B₀) (x := x) (s := s) (k' := k') (c₂ := c₂) hB₀_card.symm (by omega) h0B₀
        hxB₀ hx_ne hA''_sub (by norm_num [c₂]) (by norm_num [c₂]) hs (by norm_num [s, k'])
        (by norm_num [s, c₂]) hx_ord hgap hdense hdeg_out
    have hB₃_pre : ∃ B' ⊆ B, #B' ≤ 3 ∧ B'.image (· - x₀') = B₃ := by
      refine ⟨B.filter (fun b ↦ b - x₀' ∈ B₃), filter_subset _ _, ?_, ?_⟩
      · calc #(B.filter (fun b ↦ b - x₀' ∈ B₃))
            = #((B.filter (fun b ↦ b - x₀' ∈ B₃)).image (· - x₀')) :=
              (card_image_of_injective _ sub_left_injective).symm
          _ ≤ #B₃ := card_le_card (image_subset_iff.mpr fun b hb ↦ (mem_filter.mp hb).2)
          _ ≤ 3 := hB₃_card
      · ext y
        simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨b, ⟨_, hb3⟩, rfl⟩
          exact hb3
        · intro hy3
          rcases mem_image.mp (hB₃_sub hy3) with ⟨b, hbB, rfl⟩
          exact ⟨b, ⟨hbB, hy3⟩, rfl⟩
    rcases hB₃_pre with ⟨B', hB'_sub, hB'_card, hB'_img⟩
    refine ⟨B', hB'_sub, hB'_card, ?_⟩
    have hsum_eq : #(A + B') = #(A + B₃) := by
      have himg : A + B₃ = (A + B').image (· - x₀') := by
        rw [← hB'_img]
        ext y
        simp only [mem_add, mem_image]
        constructor
        · rintro ⟨a, ha, z, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
        · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨a, ha, b - x₀', ⟨b, hb, rfl⟩, by abel⟩
      rw [himg, card_image_of_injective _ sub_left_injective]
    omega

end ZModAPCover
