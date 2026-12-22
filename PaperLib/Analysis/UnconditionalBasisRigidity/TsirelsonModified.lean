module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Tsirelson

import Mathlib.Data.Nat.Log

/-!
# Modified Tsirelson Norm, Dual Admissible Trees, and the Chunking Lemma

Develops the foundational combinatorial theory of the Figiel–Johnson Tsirelson norm `tENorm` and its
modified (unordered-block) counterpart `modENorm`:
- `tStepENorm` and its coincidence `iSup_tStepENorm_eq_tENorm` with `convexENorm 1`,
- `IsModAdmissible`, `modStepENorm`, `modENorm`, and `tMNorm`,
- depth-indexed Schreier-admissible functional trees `KPlusD`, `KPlus`, and modified trees `MPlus`,
- exact finite-support attainment and `iSup` dual characterizations of `tENorm` and `modENorm`,
- `HasBlocks` and the Chunking Lemma `chunking_hasBlocks`.
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

/-! ### Part 1: Projections for `IsAdmissible`, `tStepENorm`, and `modENorm` -/

/-- Every Schreier-admissible family has at least one block. -/
theorem IsAdmissible.one_le {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsAdmissible E) : 1 ≤ k :=
  (isAdmissible_iff E).1 hE |>.1

/-- Every block of a Schreier-admissible family is nonempty. -/
theorem IsAdmissible.nonempty {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsAdmissible E) (i : Fin k) :
    (E i).Nonempty :=
  (isAdmissible_iff E).1 hE |>.2.1 i

/-- Every element of a block in a Schreier-admissible `k`-block family is at least `k`. -/
theorem IsAdmissible.le_of_mem {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsAdmissible E) (i : Fin k)
    {n : ℕ} (hn : n ∈ E i) : k ≤ n :=
  (isAdmissible_iff E).1 hE |>.2.2.1 i n hn

/-- Blocks of a Schreier-admissible family are strictly ordered. -/
theorem IsAdmissible.lt_of_lt {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsAdmissible E)
    {i j : Fin k} (hij : i < j) {a b : ℕ} (ha : a ∈ E i) (hb : b ∈ E j) : a < b :=
  (isAdmissible_iff E).1 hE |>.2.2.2 hij a ha b hb

/-- The Figiel–Johnson Tsirelson extended norm (`p = 1`) on real sequences. -/
noncomputable abbrev tENorm (x : ℕ → ℝ) : ℝ≥0∞ := convexENorm 1 x

/-- `tENorm` vanishes on the zero sequence. -/
theorem tENorm_zero : tENorm (0 : ℕ → ℝ) = 0 := convexENorm_zero (p := 1)

/-- The real-valued Figiel–Johnson Tsirelson norm (`p = 1`) on real sequences. -/
noncomputable def tNorm (x : ℕ → ℝ) : ℝ := (tENorm x).toReal

/-- Definitional equation for `tNorm`. -/
theorem tNorm_def (x : ℕ → ℝ) : tNorm x = (tENorm x).toReal := rfl

/-- Zero out coordinate `0` of a sequence. -/
def restrictPos (x : ℕ → ℝ) : ℕ → ℝ := fun n ↦ if n = 0 then 0 else x n

@[simp] theorem restrictPos_zero (x : ℕ → ℝ) : restrictPos x 0 = 0 := rfl

theorem restrictPos_of_ne_zero (x : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : restrictPos x n = x n := by
  simp [restrictPos, hn]

/-- Transparent `p = 1` inductive step extended norm on real sequences. -/
noncomputable def tStepENorm : ℕ → (ℕ → ℝ) → ℝ≥0∞
  | 0, x => ⨆ n, ‖x n‖ₑ
  | m + 1, x =>
    max (tStepENorm m x)
      (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsAdmissible E),
        (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, tStepENorm m (Tsirelson.restrict (E i) x))

theorem tStepENorm_monotone (x : ℕ → ℝ) : Monotone (fun m ↦ tStepENorm m x) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

theorem tStepENorm_mono {m : ℕ} {x y : ℕ → ℝ} (h : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) :
    tStepENorm m x ≤ tStepENorm m y := by
  induction m generalizing x y with
  | zero => exact iSup_mono h
  | succ m ih =>
    refine max_le_max (ih h) (iSup_mono fun k ↦ iSup_mono fun E ↦ iSup_mono fun _ ↦
      mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ih fun n ↦ by
        simp only [restrict_apply]; split_ifs <;> [exact h n; exact le_rfl]) _)

@[simp] theorem tStepENorm_zero (m : ℕ) : tStepENorm m (0 : ℕ → ℝ) = 0 := by
  induction m with
  | zero => simp [tStepENorm]
  | succ m ih =>
    simp only [tStepENorm, ih, restrict_zero, Finset.sum_const_zero, mul_zero]
    exact le_antisymm (max_le le_rfl (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl))
      bot_le

theorem tStepENorm_le_tENorm (m : ℕ) (x : ℕ → ℝ) : tStepENorm m x ≤ tENorm x := by
  induction m generalizing x with
  | zero => exact iSup_le fun n ↦ enorm_coord_le_convexENorm (p := 1) x n
  | succ m ih =>
    refine max_le (ih x) (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ih _) _).trans ?_
    rw [tENorm, convexENorm_eq (p := 1) x]
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE (by simp)

/-- Finite sums commute with monotone countable suprema in `ℝ≥0∞`. -/
lemma sum_iSup_monotone_ennreal {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ i, Monotone (g i)) : ∑ i ∈ s, ⨆ m, g i m = ⨆ m, ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]; simp_rw [Finset.sum_insert ha]
    refine le_antisymm ?_ (iSup_le fun m ↦ add_le_add (le_iSup (g a) m)
      (le_iSup (fun k ↦ ∑ i ∈ s, g i k) m))
    rw [ENNReal.iSup_add]; refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.add_iSup]
    exact iSup_le fun m₂ ↦ le_iSup_of_le (max m₁ m₂)
      (add_le_add (hg a (le_max_left _ _)) (Finset.sum_le_sum fun i _ ↦ hg i (le_max_right _ _)))

/-- The supremum of `tStepENorm m x` coincides with `tENorm x = convexENorm 1 x`. -/
theorem iSup_tStepENorm_eq_tENorm (x : ℕ → ℝ) : (⨆ m, tStepENorm m x) = tENorm x := by
  let h : (ℕ → ℝ) → ℝ≥0∞ := fun z ↦ ⨆ m, tStepENorm m z
  have hle : ∀ z, h z ≤ tENorm z := fun z ↦ iSup_le fun m ↦ tStepENorm_le_tENorm m z
  have hfix : ∀ z k (E : Fin k → Finset ℕ), IsAdmissible E →
      (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, h (Tsirelson.restrict (E i) z) ≤ h z := by
    intro z k E hE
    dsimp only [h]
    rw [sum_iSup_monotone_ennreal _ _ (fun i ↦ tStepENorm_monotone _), ENNReal.mul_iSup]
    refine iSup_le fun m ↦ le_trans ?_ (le_iSup (fun r ↦ tStepENorm r z) (m + 1))
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
  have hfin : ∀ (A : Finset ℕ) (z : ℕ → ℝ), tENorm (Tsirelson.restrict A z) < ⊤ := fun A z ↦ by
    refine lt_of_le_of_lt (convexENorm_le_lp (p := 1) _) ?_
    simp only [div_one, ENNReal.rpow_one]
    rw [tsum_eq_sum (s := A) (fun n hn ↦ by simp [restrict_apply, hn])]
    exact ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top
  have hcard : ∀ (N : ℕ) (A : Finset ℕ), A.card ≤ N →
      ∀ z : ℕ → ℝ, tENorm (Tsirelson.restrict A z) ≤ h (Tsirelson.restrict A z) := by
    intro N
    induction N with
    | zero =>
      intro A hA z
      have hAe : A = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hA)
      have hz : Tsirelson.restrict A z = 0 := by ext n; simp [hAe, restrict_apply]
      rw [hz, tENorm_zero]; exact bot_le
    | succ N ih =>
      intro A hA z
      have hstep : tENorm (Tsirelson.restrict A z) ≤
          max (h (Tsirelson.restrict A z)) ((1 / 2 : ℝ≥0∞) * tENorm (Tsirelson.restrict A z)) := by
        conv_lhs => rw [tENorm, convexENorm_eq (p := 1)]
        refine max_le (le_max_of_le_left (le_iSup (fun m ↦ tStepENorm m _) 0)) ?_
        refine iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
        simp only [div_one, ENNReal.rpow_one]
        classical
        let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (E i ∩ A).Nonempty
        have hsumI : ∑ i : Fin k, tENorm (Tsirelson.restrict (E i) (Tsirelson.restrict A z)) =
            ∑ i ∈ I, tENorm (Tsirelson.restrict (E i ∩ A) z) := by
          have hsub : ∑ i : Fin k, tENorm (Tsirelson.restrict (E i) (Tsirelson.restrict A z)) =
              ∑ i ∈ I, tENorm (Tsirelson.restrict (E i) (Tsirelson.restrict A z)) := by
            symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
            have hz : Tsirelson.restrict (E i) (Tsirelson.restrict A z) = 0 := by
              ext n; simp only [restrict_apply, Pi.zero_apply]
              split_ifs with h1 h2
              · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i,
                  ⟨n, Finset.mem_inter.2 ⟨h1, h2⟩⟩⟩) hiI
              · rfl
              · rfl
            rw [hz, tENorm_zero]
          rw [hsub]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg tENorm ?_
          ext n; simp only [restrict_apply, Finset.mem_inter]
          by_cases h1 : n ∈ E i <;> by_cases h2 : n ∈ A <;> simp [h1, h2]
        rw [hsumI]
        by_cases hI0 : I.card = 0
        · rw [Finset.card_eq_zero.1 hI0]; simp
        · by_cases hI1 : I.card = 1
          · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hI1
            rw [hi₀, Finset.sum_singleton]
            refine le_max_of_le_right (mul_le_mul_right (convexENorm_mono fun n ↦ ?_) _)
            simp only [restrict_apply, Finset.mem_inter]
            by_cases h1 : n ∈ E i₀ <;> by_cases h2 : n ∈ A <;> simp [h1, h2]
          · refine le_max_of_le_left ?_
            have hlt_card : ∀ i ∈ I, (E i ∩ A).card ≤ N := by
              intro i hi
              obtain ⟨j, hjI, hji⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) i
              obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hjI).2
              have hxA : x ∈ A := (Finset.mem_inter.1 hx).2
              have hxnot : x ∉ E i ∩ A := fun hxi ↦
                Finset.disjoint_left.1 (hE.disjoint hji.symm)
                  (Finset.mem_inter.1 hxi).1 (Finset.mem_inter.1 hx).1
              have hssub : E i ∩ A ⊂ A :=
                Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun heq ↦
                  hxnot (heq.symm ▸ hxA)⟩
              have := Finset.card_lt_card hssub
              omega
            have hle_h :
                (1 / 2 : ℝ≥0∞) * ∑ i ∈ I, tENorm (Tsirelson.restrict (E i ∩ A) z) ≤
                (1 / 2 : ℝ≥0∞) *
                  ∑ i : Fin k, h (Tsirelson.restrict (E i) (Tsirelson.restrict A z)) := by
              refine mul_le_mul_right ?_ _
              refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
                (Finset.sum_le_sum_of_subset (Finset.subset_univ I))
              have heq : Tsirelson.restrict (E i) (Tsirelson.restrict A z) =
                  Tsirelson.restrict (E i ∩ A) z := by
                ext n; simp only [restrict_apply, Finset.mem_inter]
                by_cases h1 : n ∈ E i <;> by_cases h2 : n ∈ A <;> simp [h1, h2]
              rw [heq]; exact ih (E i ∩ A) (hlt_card i hi) z
            exact hle_h.trans (hfix (Tsirelson.restrict A z) k E hE)
      rcases le_max_iff.1 hstep with h1 | h2
      · exact h1
      · have hne : tENorm (Tsirelson.restrict A z) ≠ ⊤ := (hfin A z).ne
        have hzero : tENorm (Tsirelson.restrict A z) = 0 := by
          have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hne) h2
          rw [ENNReal.toReal_mul, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hreal
          have h0 : (tENorm (Tsirelson.restrict A z)).toReal = 0 := by
            linarith [ENNReal.toReal_nonneg (a := tENorm (Tsirelson.restrict A z))]
          exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right hne
        rw [hzero]; exact bot_le
  refine le_antisymm (hle x) ?_
  rw [tENorm, convexENorm_eq_iSup_restrict_range]
  refine iSup_le fun N ↦ (hcard N (Finset.range N) (by simp) x).trans ?_
  exact iSup_mono fun m ↦ tStepENorm_mono fun n ↦ by simp only [restrict_apply]; split_ifs <;> simp

/-- A finite family of finite subsets of `ℕ` is modified-admissible if `1 ≤ k`, each block is
nonempty and contained in `[k, ∞)`, and the blocks are pairwise disjoint. -/
def IsModAdmissible {k : ℕ} (E : Fin k → Finset ℕ) : Prop :=
  1 ≤ k ∧ (∀ i, (E i).Nonempty) ∧ (∀ i, ∀ n ∈ E i, k ≤ n) ∧
    Pairwise (fun i j ↦ Disjoint (E i) (E j))

/-- Every Schreier-admissible family is modified-admissible. -/
theorem IsAdmissible.isModAdmissible {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsAdmissible E) :
    IsModAdmissible E :=
  ⟨hE.one_le, hE.nonempty, fun i _ hn ↦ hE.le_of_mem i hn, fun _ _ hij ↦ hE.disjoint hij⟩

/-- The `m`-th inductive modified Tsirelson extended norm on real sequences. -/
noncomputable def modStepENorm : ℕ → (ℕ → ℝ) → ℝ≥0∞
  | 0, x => ⨆ n, ‖x n‖ₑ
  | m + 1, x =>
    max (modStepENorm m x)
      (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsModAdmissible E),
        (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, modStepENorm m (Tsirelson.restrict (E i) x))

/-- The modified Tsirelson extended norm `⨆ m, modStepENorm m x`. -/
noncomputable def modENorm (x : ℕ → ℝ) : ℝ≥0∞ := ⨆ m, modStepENorm m x

/-- The real-valued modified Tsirelson norm. -/
noncomputable def tMNorm (x : ℕ → ℝ) : ℝ := (modENorm x).toReal

/-- Definitional equation for `tMNorm`. -/
theorem tMNorm_def (x : ℕ → ℝ) : tMNorm x = (modENorm x).toReal := rfl

theorem modStepENorm_monotone (x : ℕ → ℝ) : Monotone (fun m ↦ modStepENorm m x) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

theorem modStepENorm_le_modENorm (m : ℕ) (x : ℕ → ℝ) : modStepENorm m x ≤ modENorm x :=
  le_iSup (fun k ↦ modStepENorm k x) m

theorem enorm_coord_le_modENorm (x : ℕ → ℝ) (n : ℕ) : ‖x n‖ₑ ≤ modENorm x :=
  (le_iSup (fun k ↦ ‖x k‖ₑ) n).trans (modStepENorm_le_modENorm 0 x)

theorem modStepENorm_mono {m : ℕ} {x y : ℕ → ℝ} (h : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) :
    modStepENorm m x ≤ modStepENorm m y := by
  induction m generalizing x y with
  | zero => exact iSup_mono h
  | succ m ih =>
    refine max_le_max (ih h) (iSup_mono fun k ↦ iSup_mono fun E ↦ iSup_mono fun _ ↦
      mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ih fun n ↦ by
        simp only [restrict_apply]; split_ifs <;> [exact h n; exact le_rfl]) _)

theorem modENorm_mono {x y : ℕ → ℝ} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) : modENorm x ≤ modENorm y :=
  iSup_mono fun _ ↦ modStepENorm_mono fun n ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h n)

@[simp] theorem modStepENorm_zero (m : ℕ) : modStepENorm m (0 : ℕ → ℝ) = 0 := by
  induction m with
  | zero => simp [modStepENorm]
  | succ m ih =>
    simp only [modStepENorm, ih, restrict_zero, Finset.sum_const_zero, mul_zero]
    exact le_antisymm (max_le le_rfl (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl))
      bot_le

@[simp] theorem modENorm_zero : modENorm (0 : ℕ → ℝ) = 0 := by simp [modENorm]

/-- `tMNorm` vanishes on the zero sequence. -/
@[simp] theorem tMNorm_zero : tMNorm (0 : ℕ → ℝ) = 0 := by simp [tMNorm]

theorem tStepENorm_le_modStepENorm (m : ℕ) (x : ℕ → ℝ) : tStepENorm m x ≤ modStepENorm m x := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    refine max_le_max (ih x) (iSup_mono fun k ↦ iSup_mono fun E ↦ ?_)
    refine iSup_le fun hE ↦ le_iSup_of_le hE.isModAdmissible ?_
    exact mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ih _) _

/-- The standard Tsirelson extended norm is bounded by the modified Tsirelson extended norm. -/
theorem tENorm_le_modENorm (x : ℕ → ℝ) : tENorm x ≤ modENorm x := by
  rw [← iSup_tStepENorm_eq_tENorm]
  exact iSup_mono fun m ↦ tStepENorm_le_modStepENorm m x

/-- Implicit fixed-point equation for the modified Tsirelson extended norm. -/
theorem modENorm_eq (x : ℕ → ℝ) :
    modENorm x =
      max (⨆ n, ‖x n‖ₑ)
        (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsModAdmissible E),
          (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, modENorm (Tsirelson.restrict (E i) x)) := by
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      refine max_le ih <| le_max_of_le_right <| iSup_mono fun k ↦ iSup_mono fun E ↦
        iSup_mono fun _ ↦ mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
          modStepENorm_le_modENorm m _) _
  · refine max_le (modStepENorm_le_modENorm 0 x) (iSup_le fun k ↦ iSup_le fun E ↦
      iSup_le fun hE ↦ ?_)
    have hmon (i : Fin k) : Monotone (fun m ↦ modStepENorm m (Tsirelson.restrict (E i) x)) :=
      modStepENorm_monotone _
    simp_rw [modENorm, sum_iSup_monotone_ennreal _ _ hmon, ENNReal.mul_iSup]
    refine iSup_le fun m ↦ le_trans ?_ (modStepENorm_le_modENorm (m + 1) x)
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl

theorem modStepENorm_eq_iSup_restrict_range (m : ℕ) (x : ℕ → ℝ) :
    modStepENorm m x = ⨆ N : ℕ, modStepENorm m (Tsirelson.restrict (Finset.range N) x) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ modStepENorm_mono fun n ↦ by
    simp only [restrict_apply]; split_ifs <;> simp)
  induction m with
  | zero =>
    exact iSup_le fun n ↦ le_iSup_of_le (n + 1) <| le_iSup_of_le n (by simp [restrict_apply])
  | succ m ih =>
    refine max_le (ih.trans (iSup_mono fun _ ↦ le_max_left _ _))
      (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    let N := (Finset.univ.biUnion E).sup id + 1
    refine le_iSup_of_le N <| le_max_of_le_right <|
      le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE ?_
    have hsub (i : Fin k) : E i ⊆ Finset.range N := fun n hn ↦ Finset.mem_range.2 <|
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hn⟩))
    simp_rw [restrict_restrict_of_subset (hsub _)]; exact le_rfl

theorem modENorm_eq_iSup_restrict_range (x : ℕ → ℝ) :
    modENorm x = ⨆ N : ℕ, modENorm (Tsirelson.restrict (Finset.range N) x) :=
  (iSup_congr fun m ↦ modStepENorm_eq_iSup_restrict_range m x).trans iSup_comm

theorem modStepENorm_le_tsum (m : ℕ) (x : ℕ → ℝ) : modStepENorm m x ≤ ∑' n, ‖x n‖ₑ := by
  induction m generalizing x with
  | zero => exact iSup_le fun n ↦ le_tsum (f := fun k ↦ ‖x k‖ₑ) n
  | succ m ih =>
    refine max_le (ih x) <| iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
    refine (mul_le_mul' hhalf (Finset.sum_le_sum fun i _ ↦ ih _)).trans ?_
    rw [one_mul]
    have hsum : ∑ i : Fin k, ∑' n, ‖Tsirelson.restrict (E i) x n‖ₑ =
        ∑ n ∈ Finset.univ.biUnion E, ‖x n‖ₑ := by
      rw [Finset.sum_biUnion fun i _ j _ hij ↦ hE.2.2.2 hij]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_eq_sum (s := E i) (fun n hn ↦ by simp [restrict_apply, hn])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [restrict_apply, hn]
    exact hsum.le.trans (sum_le_tsum _)

theorem modENorm_le_tsum (x : ℕ → ℝ) : modENorm x ≤ ∑' n, ‖x n‖ₑ :=
  iSup_le fun m ↦ modStepENorm_le_tsum m x

theorem modENorm_restrict_lt_top (A : Finset ℕ) (x : ℕ → ℝ) :
    modENorm (Tsirelson.restrict A x) < ⊤ := by
  refine lt_of_le_of_lt (modENorm_le_tsum _) ?_
  rw [tsum_eq_sum (s := A) (fun n hn ↦ by simp [restrict_apply, hn])]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top

theorem tENorm_restrict_lt_top (A : Finset ℕ) (x : ℕ → ℝ) :
    tENorm (Tsirelson.restrict A x) < ⊤ :=
  lt_of_le_of_lt (tENorm_le_modENorm _) (modENorm_restrict_lt_top A x)

/-- Coordinate `0` splits off via `max` in `tENorm`. -/
theorem tENorm_eq_max_zero (x : ℕ → ℝ) :
    tENorm x = max ‖x 0‖ₑ (tENorm (restrictPos x)) := by
  refine le_antisymm ?_ (max_le (enorm_coord_le_convexENorm x 0) (convexENorm_mono fun n ↦ by
    by_cases hn : n = 0 <;> simp [restrictPos, hn]))
  rw [← iSup_tStepENorm_eq_tENorm x]
  refine iSup_le fun m ↦ ?_
  induction m with
  | zero =>
    refine iSup_le fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; exact le_max_left _ _
    · refine le_max_of_le_right ?_
      simpa [restrictPos, hn] using enorm_coord_le_convexENorm (p := 1) (restrictPos x) n
  | succ m ih =>
    refine max_le ih <| le_max_of_le_right <| iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    have hEq (i : Fin k) :
        Tsirelson.restrict (E i) x = Tsirelson.restrict (E i) (restrictPos x) := by
      ext n; simp only [restrict_apply]
      split_ifs with hn
      · have hne : n ≠ 0 := by have := hE.le_of_mem i hn; have := hE.one_le; omega
        simp [restrictPos, hne]
      · rfl
    simp_rw [hEq]
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ tStepENorm_le_tENorm m _) _).trans ?_
    rw [tENorm, convexENorm_eq (p := 1) (restrictPos x)]
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE (by simp)

/-- Coordinate `0` splits off via `max` in `modENorm`. -/
theorem modENorm_eq_max_zero (x : ℕ → ℝ) :
    modENorm x = max ‖x 0‖ₑ (modENorm (restrictPos x)) := by
  refine le_antisymm ?_ (max_le (enorm_coord_le_modENorm x 0) (modENorm_mono fun n ↦ by
    by_cases hn : n = 0 <;> simp [restrictPos, hn]))
  refine iSup_le fun m ↦ ?_
  induction m with
  | zero =>
    refine iSup_le fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; exact le_max_left _ _
    · refine le_max_of_le_right ?_
      simpa [restrictPos, hn] using enorm_coord_le_modENorm (restrictPos x) n
  | succ m ih =>
    refine max_le ih <| le_max_of_le_right <| iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
    have hEq (i : Fin k) :
        Tsirelson.restrict (E i) x = Tsirelson.restrict (E i) (restrictPos x) := by
      ext n; simp only [restrict_apply]
      split_ifs with hn
      · have hne : n ≠ 0 := by have := hE.2.2.1 i n hn; have := hE.1; omega
        simp [restrictPos, hne]
      · rfl
    simp_rw [hEq]
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ modStepENorm_le_modENorm m _) _).trans ?_
    rw [modENorm_eq (restrictPos x)]
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl

/-! ### Part 2: Admissible trees `KPlusD`, `KPlus`, `MPlus`, and exact attainment -/

/-- Depth-indexed norming functionals for the Figiel–Johnson Tsirelson norm `tENorm` on `[1, ∞)`. -/
inductive KPlusD : ℕ → (ℕ → ℝ) → Finset ℕ → Prop
  | single (d p : ℕ) (hp : 1 ≤ p) : KPlusD d (fun n ↦ if n = p then 1 else 0) {p}
  | avg {d k : ℕ} {f : Fin k → ℕ → ℝ} {S : Fin k → Finset ℕ}
      (hS : IsAdmissible S) (hf : ∀ i, KPlusD d (f i) (S i)) :
      KPlusD (d + 1) (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, f i n) (Finset.univ.biUnion S)

/-- Nonnegative Schreier-admissible tree functionals of arbitrary finite depth. -/
def KPlus (f : ℕ → ℝ) (S : Finset ℕ) : Prop := ∃ d, KPlusD d f S

/-- Nonnegative modified-admissible tree functionals. -/
inductive MPlus : (ℕ → ℝ) → Finset ℕ → Prop
  | single (p : ℕ) (hp : 1 ≤ p) : MPlus (fun n ↦ if n = p then 1 else 0) {p}
  | avg {k : ℕ} {f : Fin k → ℕ → ℝ} {S : Fin k → Finset ℕ}
      (hS : IsModAdmissible S) (hf : ∀ i, MPlus (f i) (S i)) :
      MPlus (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, f i n) (Finset.univ.biUnion S)

theorem KPlusD.mono {d d' : ℕ} {f : ℕ → ℝ} {S : Finset ℕ} (h : d ≤ d') (hf : KPlusD d f S) :
    KPlusD d' f S := by
  induction hf generalizing d' with
  | single _ p hp => exact KPlusD.single d' p hp
  | @avg d k f S hS _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show d + 1 + m = (d + m) + 1 by omega]
    exact KPlusD.avg hS fun i ↦ ih i (Nat.le_add_right d m)

theorem KPlus.single (p : ℕ) (hp : 1 ≤ p) : KPlus (fun n ↦ if n = p then 1 else 0) {p} :=
  ⟨0, KPlusD.single 0 p hp⟩

theorem KPlus.avg {k : ℕ} {f : Fin k → ℕ → ℝ} {S : Fin k → Finset ℕ}
    (hS : IsAdmissible S) (hf : ∀ i, KPlus (f i) (S i)) :
    KPlus (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, f i n) (Finset.univ.biUnion S) := by
  choose d hd using hf
  let D := Finset.univ.sup d
  exact ⟨D + 1, KPlusD.avg hS fun i ↦ (hd i).mono (Finset.le_sup (Finset.mem_univ i))⟩

theorem KPlusD.mPlus {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlusD d f S) : MPlus f S := by
  induction hf with
  | single _ p hp => exact MPlus.single p hp
  | avg hS _ ih => exact MPlus.avg hS.isModAdmissible ih

theorem KPlus.mPlus {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) : MPlus f S :=
  let ⟨_, h⟩ := hf; h.mPlus

theorem MPlus.nonneg {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) (n : ℕ) : 0 ≤ f n := by
  induction hf with
  | single p _ => dsimp only; split_ifs <;> norm_num
  | avg _ _ ih => exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ih i)

theorem MPlus.eq_zero_of_not_mem {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) {n : ℕ}
    (hn : n ∉ S) : f n = 0 := by
  induction hf with
  | single p _ => simp only [Finset.mem_singleton] at hn; simp [hn]
  | avg _ _ ih =>
    have hnot (i) : n ∉ _ := fun h ↦ hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h⟩)
    simp [Finset.sum_eq_zero fun i _ ↦ ih i (hnot i)]

theorem MPlus.nonempty {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) : S.Nonempty := by
  induction hf with
  | single p _ => exact Finset.singleton_nonempty p
  | @avg k _ S hS _ ih =>
    obtain ⟨n, hn⟩ := ih ⟨0, hS.1⟩
    exact ⟨n, Finset.mem_biUnion.2 ⟨⟨0, hS.1⟩, Finset.mem_univ _, hn⟩⟩

theorem MPlus.one_le_of_mem {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) {n : ℕ} (hn : n ∈ S) :
    1 ≤ n := by
  induction hf with
  | single p hp => simp only [Finset.mem_singleton] at hn; omega
  | @avg k _ S hS _ ih =>
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hn
    exact ih i hi

theorem MPlus.le_one {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) (n : ℕ) : f n ≤ 1 := by
  induction hf with
  | single p _ => dsimp only; split_ifs <;> norm_num
  | @avg k f S hS hfm ih =>
    dsimp only
    by_cases hn : ∃ i : Fin k, n ∈ S i
    · obtain ⟨i₀, hi₀⟩ := hn
      rw [Finset.sum_eq_single i₀]
      · linarith [ih i₀]
      · intro i _ hne
        exact (hfm i).eq_zero_of_not_mem (Finset.disjoint_left.1 (hS.2.2.2 hne.symm) hi₀)
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hn
      rw [Finset.sum_eq_zero fun i _ ↦ (hfm i).eq_zero_of_not_mem (hn i)]; norm_num

theorem KPlus.nonneg {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) (n : ℕ) : 0 ≤ f n :=
  hf.mPlus.nonneg n

theorem KPlus.eq_zero_of_not_mem {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) {n : ℕ}
    (hn : n ∉ S) : f n = 0 := hf.mPlus.eq_zero_of_not_mem hn

theorem KPlus.nonempty {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) : S.Nonempty :=
  hf.mPlus.nonempty

theorem KPlus.one_le_of_mem {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) {n : ℕ} (hn : n ∈ S) :
    1 ≤ n := hf.mPlus.one_le_of_mem hn

theorem KPlus.le_one {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) (n : ℕ) : f n ≤ 1 :=
  hf.mPlus.le_one n

/-- Heredity of `KPlusD`: restricting to any finite set `A` with nonempty intersection preserves
`KPlusD` and its depth bound. -/
theorem KPlusD.restrict {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlusD d f S)
    {A : Finset ℕ} (hA : (S ∩ A).Nonempty) :
    KPlusD d (Tsirelson.restrict A f) (S ∩ A) := by
  induction hf with
  | single d p hp =>
    obtain ⟨n, hn⟩ := hA
    have hnp : n = p := Finset.mem_singleton.1 (Finset.mem_inter.1 hn).1
    have hpA : p ∈ A := hnp ▸ (Finset.mem_inter.1 hn).2
    have hEqS : ({p} : Finset ℕ) ∩ A = {p} := by ext m; simp [hpA]
    have hEqF : Tsirelson.restrict A (fun n ↦ if n = p then (1 : ℝ) else 0) =
        fun n ↦ if n = p then 1 else 0 := by
      ext m; simp only [restrict_apply]; split_ifs <;> simp_all
    rw [hEqS, hEqF]; exact KPlusD.single d p hp
  | @avg d k f S hS hfm ih =>
    classical
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (S i ∩ A).Nonempty
    have hI_nonempty : I.Nonempty := by
      obtain ⟨n, hn⟩ := hA
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hn
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h1
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hi, h2⟩⟩⟩⟩
    let k' := I.card
    let e : Fin k' ↪o Fin k := I.orderEmbOfFin rfl
    let S' : Fin k' → Finset ℕ := fun j ↦ S (e j) ∩ A
    let f' : Fin k' → ℕ → ℝ := fun j ↦ Tsirelson.restrict A (f (e j))
    have hk'1 : 1 ≤ k' := Finset.Nonempty.card_pos hI_nonempty
    have hk'le : k' ≤ k := by simpa [k'] using Finset.card_le_univ I
    have he_mem (j : Fin k') : e j ∈ I := Finset.orderEmbOfFin_mem I rfl j
    have hS' : IsAdmissible S' :=
      (isAdmissible_iff S').2 ⟨hk'1, fun j ↦ (Finset.mem_filter.1 (he_mem j)).2,
        fun j n hn ↦ hk'le.trans (hS.le_of_mem (e j) (Finset.mem_inter.1 hn).1),
        fun hij a ha b hb ↦ hS.lt_of_lt (e.strictMono hij) (Finset.mem_inter.1 ha).1
          (Finset.mem_inter.1 hb).1⟩
    have hf' (j : Fin k') : KPlusD d (f' j) (S' j) :=
      ih (e j) (Finset.mem_filter.1 (he_mem j)).2
    have hEqS : Finset.univ.biUnion S ∩ A = Finset.univ.biUnion S' := by
      ext n; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, S']
      constructor
      · rintro ⟨⟨i, hi⟩, hnA⟩
        have hiI : i ∈ I :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hi, hnA⟩⟩⟩
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiI
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, hi, hnA⟩
      · rintro ⟨j, h1, h2⟩; exact ⟨⟨e j, h1⟩, h2⟩
    have hEqF : Tsirelson.restrict A (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, f i n) =
        fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin k', f' j n := by
      ext n
      simp only [restrict_apply, f']
      split_ifs with hnA
      · congr 1
        have hsumI : ∑ i : Fin k, f i n = ∑ i ∈ I, f i n := by
          symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
          apply (hfm i).mPlus.eq_zero_of_not_mem
          intro hin
          exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hin, hnA⟩⟩⟩)
        have hImg : Finset.univ.image e = I := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ he_mem j, fun hi ↦ by
            have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this⟩
        rw [hsumI, ← hImg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
      · simp
    rw [hEqS, hEqF]; exact KPlusD.avg hS' hf'

theorem KPlus.restrict {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) {A : Finset ℕ}
    (hA : (S ∩ A).Nonempty) : KPlus (Tsirelson.restrict A f) (S ∩ A) :=
  let ⟨d, hd⟩ := hf; ⟨d, hd.restrict hA⟩

/-- Every `KPlusD` functional is bounded by `tENorm`. -/
theorem KPlusD.sum_le_tENorm {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlusD d f S)
    (x : ℕ → ℝ) : ∑ n ∈ S, ENNReal.ofReal (f n) * ‖x n‖ₑ ≤ tENorm x := by
  induction hf generalizing x with
  | single _ p _ => simp [enorm_coord_le_convexENorm]
  | @avg d k f S hS hfm ih =>
    rw [Finset.sum_biUnion fun i _ j _ hij ↦ hS.disjoint hij]
    have hterm (i : Fin k) :
        ∑ n ∈ S i, ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin k, f j n) * ‖x n‖ₑ =
          (1 / 2 : ℝ≥0∞) *
            ∑ n ∈ S i, ENNReal.ofReal (f i n) * ‖Tsirelson.restrict (S i) x n‖ₑ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, restrict_apply]
        simp only [hn, ite_true]
        congr 1; norm_num [ENNReal.ofReal_div_of_pos]
      · intro j _ hji
        exact (hfm j).mPlus.eq_zero_of_not_mem (Finset.disjoint_left.1 (hS.disjoint hji.symm) hn)
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hterm, ← Finset.mul_sum]
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
      ih i (Tsirelson.restrict (S i) x)) _).trans ?_
    rw [tENorm, convexENorm_eq (p := 1) x]
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le S <| le_iSup_of_le hS (by simp)

/-- Every `KPlus` functional is bounded by `tENorm`. -/
theorem KPlus.sum_le_tENorm {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) (x : ℕ → ℝ) :
    ∑ n ∈ S, ENNReal.ofReal (f n) * ‖x n‖ₑ ≤ tENorm x :=
  let ⟨_, h⟩ := hf; h.sum_le_tENorm x

/-- Every `MPlus` functional is bounded by `modENorm`. -/
theorem MPlus.sum_le_modENorm {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) (x : ℕ → ℝ) :
    ∑ n ∈ S, ENNReal.ofReal (f n) * ‖x n‖ₑ ≤ modENorm x := by
  induction hf generalizing x with
  | single p _ => simp [enorm_coord_le_modENorm]
  | @avg k f S hS hfm ih =>
    rw [Finset.sum_biUnion fun i _ j _ hij ↦ hS.2.2.2 hij]
    have hterm (i : Fin k) :
        ∑ n ∈ S i, ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : Fin k, f j n) * ‖x n‖ₑ =
          (1 / 2 : ℝ≥0∞) *
            ∑ n ∈ S i, ENNReal.ofReal (f i n) * ‖Tsirelson.restrict (S i) x n‖ₑ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, restrict_apply]
        simp only [hn, ite_true]
        congr 1; norm_num [ENNReal.ofReal_div_of_pos]
      · intro j _ hji
        exact (hfm j).eq_zero_of_not_mem (Finset.disjoint_left.1 (hS.2.2.2 hji.symm) hn)
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hterm, ← Finset.mul_sum]
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
      ih i (Tsirelson.restrict (S i) x)) _).trans ?_
    rw [modENorm_eq x]
    exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le S <| le_iSup_of_le hS le_rfl

/-- Real-valued pairing bound for `KPlus`. -/
theorem KPlus.sum_mul_le_tNorm {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) {x : ℕ → ℝ}
    (hx_fin : tENorm x < ⊤) : ∑ n ∈ S, f n * |x n| ≤ tNorm x := by
  have h1 := hf.sum_le_tENorm x
  have hEq : ∑ n ∈ S, ENNReal.ofReal (f n) * ‖x n‖ₑ =
      ENNReal.ofReal (∑ n ∈ S, f n * |x n|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hf.nonneg n) (abs_nonneg _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.ofReal_mul (hf.nonneg n), ← ofReal_norm, Real.norm_eq_abs]
  rw [hEq] at h1
  have h2 := ENNReal.toReal_mono hx_fin.ne h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hf.nonneg n) (abs_nonneg _))] at h2

/-- Exact attainment of `tStepENorm m` on a nonempty finite subset `A ⊆ [1, ∞)` by a
`KPlus` functional supported inside `A`. -/
theorem exists_kPlus_eq_tStepENorm (m : ℕ) {A : Finset ℕ} (hAne : A.Nonempty)
    (hApos : ∀ n ∈ A, 1 ≤ n) (x : ℕ → ℝ) (hx : ∀ n ∈ A, 0 ≤ x n) :
    ∃ f S, KPlus f S ∧ S ⊆ A ∧
      ENNReal.ofReal (∑ n ∈ S, f n * x n) = tStepENorm m (Tsirelson.restrict A x) := by
  induction m generalizing A with
  | zero =>
    obtain ⟨p, hpA, hpmax⟩ := A.exists_max_image x hAne
    refine ⟨fun n ↦ if n = p then 1 else 0, {p}, KPlus.single p (hApos p hpA),
      Finset.singleton_subset_iff.2 hpA, ?_⟩
    simp only [Finset.sum_singleton, ite_true, one_mul, tStepENorm]
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · refine le_iSup_of_le p ?_
      simp only [restrict_apply, hpA, ite_true, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (hx p hpA), le_rfl]
    · rw [restrict_apply]
      split_ifs with hnA
      · rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hx n hnA)]
        exact ENNReal.ofReal_le_ofReal (hpmax n hnA)
      · simp
  | succ m ih =>
    classical
    let AdmA := {p : Σ k : Fin (A.card + 1), (Fin k.val → A.powerset) //
      IsAdmissible (fun i ↦ (p.2 i).val)}
    let val : AdmA → ℝ≥0∞ := fun p ↦
      (1 / 2 : ℝ≥0∞) * ∑ i : Fin p.val.1.val,
        tStepENorm m (Tsirelson.restrict (p.val.2 i).val (Tsirelson.restrict A x))
    have hsup_le :
        (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsAdmissible E),
          (1 / 2 : ℝ≥0∞) * ∑ i : Fin k,
            tStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x))) ≤
        max (tStepENorm m (Tsirelson.restrict A x)) (⨆ p : AdmA, val p) := by
      refine iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (E i ∩ A).Nonempty
      by_cases hI : I.Nonempty
      · refine le_max_of_le_right ?_
        let k' := I.card
        let e : Fin k' ↪o Fin k := I.orderEmbOfFin rfl
        have hk'le_k : k' ≤ k := by simpa [k'] using Finset.card_le_univ I
        have hk'le_A : k' ≤ A.card := by
          let pick : Fin k' → ℕ := fun j ↦
            ((Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2).choose
          have hpick (j : Fin k') : pick j ∈ E (e j) ∩ A :=
            ((Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2).choose_spec
          have hinj : Function.Injective pick := fun j₁ j₂ hEq ↦ by
            by_contra hne
            exact Finset.disjoint_left.1 (hE.disjoint (e.injective.ne hne))
              (Finset.mem_inter.1 (hpick j₁)).1 (hEq ▸ (Finset.mem_inter.1 (hpick j₂)).1)
          have hcard := Fintype.card_le_of_injective
            (fun j : Fin k' ↦ (⟨pick j, (Finset.mem_inter.1 (hpick j)).2⟩ : A))
            (fun j₁ j₂ h ↦ hinj (congrArg Subtype.val h))
          simpa using hcard
        let p : AdmA := ⟨⟨⟨k', Nat.lt_succ_of_le hk'le_A⟩,
          fun j ↦ ⟨E (e j) ∩ A, Finset.mem_powerset.2 Finset.inter_subset_right⟩⟩,
          (isAdmissible_iff _).2 ⟨Finset.Nonempty.card_pos hI,
            fun j ↦ (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2,
            fun j n hn ↦ hk'le_k.trans (hE.le_of_mem (e j) (Finset.mem_inter.1 hn).1),
            fun hij a ha b hb ↦ hE.lt_of_lt (e.strictMono hij) (Finset.mem_inter.1 ha).1
              (Finset.mem_inter.1 hb).1⟩⟩
        refine le_iSup_of_le p (mul_le_mul_right ?_ _)
        have hsumI : ∑ i : Fin k, tStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x)) =
            ∑ i ∈ I, tStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x)) := by
          symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
          have hzero : Tsirelson.restrict (E i) (Tsirelson.restrict A x) = 0 := by
            ext n; simp only [restrict_apply, Pi.zero_apply]
            split_ifs with h1 h2
            · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i,
                ⟨n, Finset.mem_inter.2 ⟨h1, h2⟩⟩⟩) hiI
            · rfl
            · rfl
          rw [hzero, tStepENorm_zero]
        rw [hsumI]
        have hImg : Finset.univ.image e = I := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem I rfl j, fun hi ↦ by
            have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this⟩
        rw [← hImg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
        refine Finset.sum_le_sum fun j _ ↦ le_of_eq (congrArg _ ?_)
        ext n; simp only [restrict_apply, Finset.mem_inter, p]
        by_cases h1 : n ∈ E (e j) <;> by_cases h2 : n ∈ A <;> simp [h1, h2]
      · refine le_max_of_le_left ?_
        have hzero : ∀ i : Fin k,
            tStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x)) = 0 := fun i ↦ by
          have hz : Tsirelson.restrict (E i) (Tsirelson.restrict A x) = 0 := by
            ext n; simp only [restrict_apply, Pi.zero_apply]
            split_ifs with h1 h2
            · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
                ⟨n, Finset.mem_inter.2 ⟨h1, h2⟩⟩⟩⟩ hI
            · rfl
            · rfl
          rw [hz, tStepENorm_zero]
        simp [hzero]
    have hEqMax : tStepENorm (m + 1) (Tsirelson.restrict A x) =
        max (tStepENorm m (Tsirelson.restrict A x)) (⨆ p : AdmA, val p) :=
      le_antisymm (max_le (le_max_left _ _) hsup_le) (max_le (le_max_left _ _)
        (iSup_le fun p ↦ le_max_of_le_right <| le_iSup_of_le p.val.1.val <|
          le_iSup_of_le (fun i ↦ (p.val.2 i).val) <| le_iSup_of_le p.property le_rfl))
    by_cases hcase : (⨆ p : AdmA, val p) ≤ tStepENorm m (Tsirelson.restrict A x)
    · rw [hEqMax, max_eq_left hcase]; exact ih hAne hApos hx
    · push Not at hcase
      have hneAdm : Nonempty AdmA := by
        by_contra hempty
        have h0 : (⨆ p : AdmA, val p) = 0 := le_antisymm (iSup_le fun p ↦ absurd ⟨p⟩ hempty) bot_le
        rw [h0] at hcase; exact not_lt_bot hcase
      obtain ⟨p₀, hp₀⟩ := Finite.exists_max val
      have hsupEq : (⨆ p : AdmA, val p) = val p₀ :=
        le_antisymm (iSup_le hp₀) (le_iSup val p₀)
      rw [hEqMax, max_eq_right hcase.le, hsupEq]
      have hsub (i : Fin p₀.val.1.val) : (p₀.val.2 i).val ⊆ A :=
          Finset.mem_powerset.1 (p₀.val.2 i).property
      have hch (i : Fin p₀.val.1.val) : ∃ f S, KPlus f S ∧ S ⊆ (p₀.val.2 i).val ∧
          ENNReal.ofReal (∑ n ∈ S, f n * x n) =
            tStepENorm m (Tsirelson.restrict (p₀.val.2 i).val x) :=
        ih (p₀.property.nonempty i) (fun n hn ↦ hApos n (hsub i hn)) (fun n hn ↦ hx n (hsub i hn))
      choose f S hfK hSsub hSval using hch
      have hSadm : IsAdmissible S :=
        (isAdmissible_iff S).2 ⟨p₀.property.one_le, fun i ↦ (hfK i).nonempty,
          fun i n hn ↦ p₀.property.le_of_mem i (hSsub i hn),
          fun hij a ha b hb ↦ p₀.property.lt_of_lt hij (hSsub _ ha) (hSsub _ hb)⟩
      refine ⟨fun n ↦ (1 / 2 : ℝ) * ∑ i, f i n, Finset.univ.biUnion S, KPlus.avg hSadm hfK,
        Finset.biUnion_subset.2 fun i _ ↦ (hSsub i).trans (hsub i), ?_⟩
      simp only [val]
      have hsumEq : ∑ n ∈ Finset.univ.biUnion S, ((1 / 2 : ℝ) * ∑ i, f i n) * x n =
          (1 / 2 : ℝ) * ∑ i, ∑ n ∈ S i, f i n * x n := by
        rw [Finset.sum_biUnion fun i _ j _ hij ↦ hSadm.disjoint hij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.sum_eq_single i]
        · ring
        · intro j _ hji
          exact (hfK j).eq_zero_of_not_mem (Finset.disjoint_left.1 (hSadm.disjoint hji.symm) hn)
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsumEq, ENNReal.ofReal_mul (by norm_num),
        show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos],
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun n hn ↦
          mul_nonneg ((hfK i).nonneg n) (hx n (hsub i (hSsub i hn)))]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hSval i, restrict_restrict_of_subset (hsub i)]

/-- Exact attainment of `modStepENorm m` on a nonempty finite subset `A ⊆ [1, ∞)` by an `MPlus`
functional supported inside `A`. -/
theorem exists_mPlus_eq_modStepENorm (m : ℕ) {A : Finset ℕ} (hAne : A.Nonempty)
    (hApos : ∀ n ∈ A, 1 ≤ n) (x : ℕ → ℝ) (hx : ∀ n ∈ A, 0 ≤ x n) :
    ∃ f S, MPlus f S ∧ S ⊆ A ∧
      ENNReal.ofReal (∑ n ∈ S, f n * x n) = modStepENorm m (Tsirelson.restrict A x) := by
  induction m generalizing A with
  | zero =>
    obtain ⟨p, hpA, hpmax⟩ := A.exists_max_image x hAne
    refine ⟨fun n ↦ if n = p then 1 else 0, {p}, MPlus.single p (hApos p hpA),
      Finset.singleton_subset_iff.2 hpA, ?_⟩
    simp only [Finset.sum_singleton, ite_true, one_mul, modStepENorm]
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · refine le_iSup_of_le p ?_
      simp only [restrict_apply, hpA, ite_true, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (hx p hpA), le_rfl]
    · rw [restrict_apply]
      split_ifs with hnA
      · rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hx n hnA)]
        exact ENNReal.ofReal_le_ofReal (hpmax n hnA)
      · simp
  | succ m ih =>
    classical
    let AdmA := {p : Σ k : Fin (A.card + 1), (Fin k.val → A.powerset) //
      IsModAdmissible (fun i ↦ (p.2 i).val)}
    let val : AdmA → ℝ≥0∞ := fun p ↦
      (1 / 2 : ℝ≥0∞) * ∑ i : Fin p.val.1.val,
        modStepENorm m (Tsirelson.restrict (p.val.2 i).val (Tsirelson.restrict A x))
    have hsup_le :
        (⨆ (k : ℕ) (E : Fin k → Finset ℕ) (_ : IsModAdmissible E),
          (1 / 2 : ℝ≥0∞) * ∑ i : Fin k,
            modStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x))) ≤
        max (modStepENorm m (Tsirelson.restrict A x)) (⨆ p : AdmA, val p) := by
      refine iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (E i ∩ A).Nonempty
      by_cases hI : I.Nonempty
      · refine le_max_of_le_right ?_
        let k' := I.card
        let e : Fin k' ↪o Fin k := I.orderEmbOfFin rfl
        have hk'le_k : k' ≤ k := by simpa [k'] using Finset.card_le_univ I
        have hk'le_A : k' ≤ A.card := by
          let pick : Fin k' → ℕ := fun j ↦
            ((Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2).choose
          have hpick (j : Fin k') : pick j ∈ E (e j) ∩ A :=
            ((Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2).choose_spec
          have hinj : Function.Injective pick := fun j₁ j₂ hEq ↦ by
            by_contra hne
            exact Finset.disjoint_left.1 (hE.2.2.2 (e.injective.ne hne))
              (Finset.mem_inter.1 (hpick j₁)).1 (hEq ▸ (Finset.mem_inter.1 (hpick j₂)).1)
          have hcard := Fintype.card_le_of_injective
            (fun j : Fin k' ↦ (⟨pick j, (Finset.mem_inter.1 (hpick j)).2⟩ : A))
            (fun j₁ j₂ h ↦ hinj (congrArg Subtype.val h))
          simpa using hcard
        let p : AdmA := ⟨⟨⟨k', Nat.lt_succ_of_le hk'le_A⟩,
          fun j ↦ ⟨E (e j) ∩ A, Finset.mem_powerset.2 Finset.inter_subset_right⟩⟩,
          ⟨Finset.Nonempty.card_pos hI,
            fun j ↦ (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2,
            fun j n hn ↦ hk'le_k.trans (hE.2.2.1 (e j) n (Finset.mem_inter.1 hn).1),
            fun _ _ hij ↦ (hE.2.2.2 (e.injective.ne hij)).mono Finset.inter_subset_left
              Finset.inter_subset_left⟩⟩
        refine le_iSup_of_le p (mul_le_mul_right ?_ _)
        have hsumI :
            ∑ i : Fin k, modStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x)) =
              ∑ i ∈ I, modStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x)) := by
          symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
          have hzero : Tsirelson.restrict (E i) (Tsirelson.restrict A x) = 0 := by
            ext n; simp only [restrict_apply, Pi.zero_apply]
            split_ifs with h1 h2
            · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i,
                ⟨n, Finset.mem_inter.2 ⟨h1, h2⟩⟩⟩) hiI
            · rfl
            · rfl
          rw [hzero, modStepENorm_zero]
        rw [hsumI]
        have hImg : Finset.univ.image e = I := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem I rfl j, fun hi ↦ by
            have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this⟩
        rw [← hImg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
        refine Finset.sum_le_sum fun j _ ↦ le_of_eq (congrArg _ ?_)
        ext n; simp only [restrict_apply, Finset.mem_inter, p]
        by_cases h1 : n ∈ E (e j) <;> by_cases h2 : n ∈ A <;> simp [h1, h2]
      · refine le_max_of_le_left ?_
        have hzero : ∀ i : Fin k,
            modStepENorm m (Tsirelson.restrict (E i) (Tsirelson.restrict A x)) = 0 := fun i ↦ by
          have hz : Tsirelson.restrict (E i) (Tsirelson.restrict A x) = 0 := by
            ext n; simp only [restrict_apply, Pi.zero_apply]
            split_ifs with h1 h2
            · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
                ⟨n, Finset.mem_inter.2 ⟨h1, h2⟩⟩⟩⟩ hI
            · rfl
            · rfl
          rw [hz, modStepENorm_zero]
        simp [hzero]
    have hEqMax : modStepENorm (m + 1) (Tsirelson.restrict A x) =
        max (modStepENorm m (Tsirelson.restrict A x)) (⨆ p : AdmA, val p) :=
      le_antisymm (max_le (le_max_left _ _) hsup_le) (max_le (le_max_left _ _)
        (iSup_le fun p ↦ le_max_of_le_right <| le_iSup_of_le p.val.1.val <|
          le_iSup_of_le (fun i ↦ (p.val.2 i).val) <| le_iSup_of_le p.property le_rfl))
    by_cases hcase : (⨆ p : AdmA, val p) ≤ modStepENorm m (Tsirelson.restrict A x)
    · rw [hEqMax, max_eq_left hcase]; exact ih hAne hApos hx
    · push Not at hcase
      have hneAdm : Nonempty AdmA := by
        by_contra hempty
        have h0 : (⨆ p : AdmA, val p) = 0 := le_antisymm (iSup_le fun p ↦ absurd ⟨p⟩ hempty) bot_le
        rw [h0] at hcase; exact not_lt_bot hcase
      obtain ⟨p₀, hp₀⟩ := Finite.exists_max val
      have hsupEq : (⨆ p : AdmA, val p) = val p₀ :=
        le_antisymm (iSup_le hp₀) (le_iSup val p₀)
      rw [hEqMax, max_eq_right hcase.le, hsupEq]
      have hsub (i : Fin p₀.val.1.val) : (p₀.val.2 i).val ⊆ A :=
          Finset.mem_powerset.1 (p₀.val.2 i).property
      have hch (i : Fin p₀.val.1.val) : ∃ f S, MPlus f S ∧ S ⊆ (p₀.val.2 i).val ∧
          ENNReal.ofReal (∑ n ∈ S, f n * x n) =
            modStepENorm m (Tsirelson.restrict (p₀.val.2 i).val x) :=
        ih (p₀.property.2.1 i) (fun n hn ↦ hApos n (hsub i hn)) (fun n hn ↦ hx n (hsub i hn))
      choose f S hfM hSsub hSval using hch
      have hSadm : IsModAdmissible S :=
        ⟨p₀.property.1, fun i ↦ (hfM i).nonempty,
          fun i n hn ↦ p₀.property.2.2.1 i n (hSsub i hn),
          fun _ _ hij ↦ (p₀.property.2.2.2 hij).mono (hSsub _) (hSsub _)⟩
      refine ⟨fun n ↦ (1 / 2 : ℝ) * ∑ i, f i n, Finset.univ.biUnion S, MPlus.avg hSadm hfM,
        Finset.biUnion_subset.2 fun i _ ↦ (hSsub i).trans (hsub i), ?_⟩
      simp only [val]
      have hsumEq : ∑ n ∈ Finset.univ.biUnion S, ((1 / 2 : ℝ) * ∑ i, f i n) * x n =
          (1 / 2 : ℝ) * ∑ i, ∑ n ∈ S i, f i n * x n := by
        rw [Finset.sum_biUnion fun i _ j _ hij ↦ hSadm.2.2.2 hij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.sum_eq_single i]
        · ring
        · intro j _ hji
          exact (hfM j).eq_zero_of_not_mem (Finset.disjoint_left.1 (hSadm.2.2.2 hji.symm) hn)
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsumEq, ENNReal.ofReal_mul (by norm_num),
        show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by norm_num [ENNReal.ofReal_div_of_pos],
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun n hn ↦
          mul_nonneg ((hfM i).nonneg n) (hx n (hsub i (hSsub i hn)))]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hSval i, restrict_restrict_of_subset (hsub i)]

/-- Dual `iSup` characterization of `tENorm` on nonnegative sequences vanishing at `0`. -/
theorem tENorm_eq_iSup_kPlus {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx : ∀ n, 0 ≤ x n) :
    tENorm x = ⨆ (f : ℕ → ℝ) (S : Finset ℕ) (_ : KPlus f S),
      ENNReal.ofReal (∑ n ∈ S, f n * x n) := by
  refine le_antisymm ?_ (iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_)
  · rw [tENorm, convexENorm_eq_iSup_restrict_range]
    refine iSup_le fun N ↦ ?_
    change tENorm (Tsirelson.restrict (Finset.range N) x) ≤ _
    rw [← iSup_tStepENorm_eq_tENorm]
    refine iSup_le fun m ↦ ?_
    by_cases hN : N ≤ 1
    · have hz : Tsirelson.restrict (Finset.range N) x = 0 := by
        ext n; simp only [restrict_apply, Finset.mem_range, Pi.zero_apply]
        split_ifs with hn
        · have : n = 0 := by omega
          subst this; exact hx0
        · rfl
      rw [hz, tStepENorm_zero]; exact bot_le
    · have hEq : Tsirelson.restrict (Finset.range N) x = Tsirelson.restrict (Finset.Ico 1 N) x := by
        ext n; simp only [restrict_apply, Finset.mem_range, Finset.mem_Ico]
        by_cases h0 : n = 0
        · subst h0; simp [hx0]
        · have : 1 ≤ n := by omega
          simp [this]
      rw [hEq]
      obtain ⟨f, S, hfK, _, hval⟩ := exists_kPlus_eq_tStepENorm m
        (Finset.nonempty_Ico.2 (by omega : 1 < N)) (fun n hn ↦ (Finset.mem_Ico.1 hn).1)
        x (fun n _ ↦ hx n)
      rw [← hval]
      exact le_iSup_of_le f <| le_iSup_of_le S <| le_iSup_of_le hfK le_rfl
  · refine (le_of_eq ?_).trans (hf.sum_le_tENorm x)
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hf.nonneg n) (hx n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.ofReal_mul (hf.nonneg n), ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hx n)]

/-- Dual `iSup` characterization of `modENorm` on nonnegative sequences vanishing at `0`. -/
theorem modENorm_eq_iSup_mPlus {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx : ∀ n, 0 ≤ x n) :
    modENorm x = ⨆ (f : ℕ → ℝ) (S : Finset ℕ) (_ : MPlus f S),
      ENNReal.ofReal (∑ n ∈ S, f n * x n) := by
  refine le_antisymm ?_ (iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_)
  · rw [modENorm_eq_iSup_restrict_range]
    refine iSup_le fun N ↦ iSup_le fun m ↦ ?_
    by_cases hN : N ≤ 1
    · have hz : Tsirelson.restrict (Finset.range N) x = 0 := by
        ext n; simp only [restrict_apply, Finset.mem_range, Pi.zero_apply]
        split_ifs with hn
        · have : n = 0 := by omega
          subst this; exact hx0
        · rfl
      rw [hz, modStepENorm_zero]; exact bot_le
    · have hEq : Tsirelson.restrict (Finset.range N) x = Tsirelson.restrict (Finset.Ico 1 N) x := by
        ext n; simp only [restrict_apply, Finset.mem_range, Finset.mem_Ico]
        by_cases h0 : n = 0
        · subst h0; simp [hx0]
        · have : 1 ≤ n := by omega
          simp [this]
      rw [hEq]
      obtain ⟨f, S, hfM, _, hval⟩ := exists_mPlus_eq_modStepENorm m
        (Finset.nonempty_Ico.2 (by omega : 1 < N)) (fun n hn ↦ (Finset.mem_Ico.1 hn).1)
        x (fun n _ ↦ hx n)
      rw [← hval]
      exact le_iSup_of_le f <| le_iSup_of_le S <| le_iSup_of_le hfM le_rfl
  · refine (le_of_eq ?_).trans (hf.sum_le_modENorm x)
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hf.nonneg n) (hx n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.ofReal_mul (hf.nonneg n), ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hx n)]

/-! ### Part 3: `HasBlocks` and the Chunking Lemma -/

/-- A functional `g` has `HasBlocks B g T` if it is pointwise dominated by a sum of at most `B`
strictly ordered `KPlus` blocks whose supports are contained in `T`. -/
def HasBlocks (B : ℕ) (g : ℕ → ℝ) (T : Finset ℕ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → ℕ → ℝ) (U : Fin m → Finset ℕ),
    m ≤ B ∧
    (∀ i, KPlus (u i) (U i)) ∧
    (∀ {i j : Fin m}, i < j → ∀ a ∈ U i, ∀ b ∈ U j, a < b) ∧
    (∀ n, g n ≤ ∑ i : Fin m, u i n) ∧
    (∀ i, U i ⊆ T)

theorem HasBlocks.mono {B B' : ℕ} {g : ℕ → ℝ} {T : Finset ℕ} (h : B ≤ B')
    (hg : HasBlocks B g T) : HasBlocks B' g T :=
  let ⟨m, u, U, hm, hu, hord, hsum, hT⟩ := hg
  ⟨m, u, U, hm.trans h, hu, hord, hsum, hT⟩

theorem HasBlocks.of_le {B : ℕ} {g h : ℕ → ℝ} {T : Finset ℕ}
    (hle : ∀ n, g n ≤ h n) (hh : HasBlocks B h T) : HasBlocks B g T :=
  let ⟨m, u, U, hm, hu, hord, hsum, hT⟩ := hh
  ⟨m, u, U, hm, hu, hord, fun n ↦ (hle n).trans (hsum n), hT⟩

theorem HasBlocks.subset {B : ℕ} {g : ℕ → ℝ} {T T' : Finset ℕ} (hsub : T ⊆ T')
    (hg : HasBlocks B g T) : HasBlocks B g T' :=
  let ⟨m, u, U, hm, hu, hord, hsum, hT⟩ := hg
  ⟨m, u, U, hm, hu, hord, hsum, fun i ↦ (hT i).trans hsub⟩

theorem HasBlocks.zero (B : ℕ) (T : Finset ℕ) : HasBlocks B (0 : ℕ → ℝ) T :=
  ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le B, fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i,
    fun _ ↦ by simp, fun i ↦ Fin.elim0 i⟩

theorem HasBlocks.of_kPlus {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) : HasBlocks 1 f S :=
  ⟨1, fun _ ↦ f, fun _ ↦ S, le_rfl, fun _ ↦ hf, fun {i j} hij ↦ by omega,
    fun _ ↦ by simp, fun _ ↦ Subset.rfl⟩

/-- Pairing bound for `HasBlocks`. -/
theorem HasBlocks.sum_le_tENorm {B : ℕ} {g : ℕ → ℝ} {T : Finset ℕ} (hg : HasBlocks B g T)
    (x : ℕ → ℝ) : ∑ n ∈ T, ENNReal.ofReal (g n) * ‖x n‖ₑ ≤ (B : ℝ≥0∞) * tENorm x := by
  obtain ⟨m, u, U, hm, hu, _, hsum, hT⟩ := hg
  calc ∑ n ∈ T, ENNReal.ofReal (g n) * ‖x n‖ₑ
      ≤ ∑ n ∈ T, ENNReal.ofReal (∑ i : Fin m, u i n) * ‖x n‖ₑ := by
        gcongr with n _; exact hsum n
    _ = ∑ n ∈ T, ∑ i : Fin m, ENNReal.ofReal (u i n) * ‖x n‖ₑ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hu i).nonneg n, Finset.sum_mul]
    _ = ∑ i : Fin m, ∑ n ∈ T, ENNReal.ofReal (u i n) * ‖x n‖ₑ := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ n ∈ U i, ENNReal.ofReal (u i n) * ‖x n‖ₑ := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset (hT i) fun n _ hn ↦ ?_).symm
        simp [(hu i).eq_zero_of_not_mem hn]
    _ ≤ ∑ _ : Fin m, tENorm x := Finset.sum_le_sum fun i _ ↦ (hu i).sum_le_tENorm x
    _ = (m : ℝ≥0∞) * tENorm x := by simp
    _ ≤ (B : ℝ≥0∞) * tENorm x := by gcongr

/-- Ordered concatenation of two `HasBlocks` decompositions. -/
theorem HasBlocks.append {B₁ B₂ : ℕ} {g₁ g₂ : ℕ → ℝ} {T₁ T₂ : Finset ℕ}
    (h₁ : HasBlocks B₁ g₁ T₁) (h₂ : HasBlocks B₂ g₂ T₂)
    (hord : ∀ a ∈ T₁, ∀ b ∈ T₂, a < b) :
    HasBlocks (B₁ + B₂) (fun n ↦ g₁ n + g₂ n) (T₁ ∪ T₂) := by
  obtain ⟨m₁, u₁, U₁, hm₁, hu₁, ho₁, hs₁, hT₁⟩ := h₁
  obtain ⟨m₂, u₂, U₂, hm₂, hu₂, ho₂, hs₂, hT₂⟩ := h₂
  let u : Fin (m₁ + m₂) → ℕ → ℝ := Fin.append u₁ u₂
  let U : Fin (m₁ + m₂) → Finset ℕ := Fin.append U₁ U₂
  refine ⟨m₁ + m₂, u, U, Nat.add_le_add hm₁ hm₂, fun i ↦ ?_, fun {i j} hij a ha b hb ↦ ?_,
    fun n ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [u, U] using hu₁ i₁
    · simpa [u, U] using hu₂ i₂
  · refine Fin.addCases
      (fun i₁ ↦ Fin.addCases
        (fun j₁ hij' ha' hb' ↦ by
          have hij1 : i₁ < j₁ := by
            rw [Fin.lt_def] at hij' ⊢; simpa using hij'
          exact ho₁ hij1 a (by simpa [U] using ha') b (by simpa [U] using hb'))
        (fun j₂ _ ha' hb' ↦
          hord a (hT₁ i₁ (by simpa [U] using ha')) b (hT₂ j₂ (by simpa [U] using hb'))) j)
      (fun i₂ ↦ Fin.addCases
        (fun j₁ hij' _ _ ↦ by
          rw [Fin.lt_def] at hij'; simp only [Fin.val_natAdd, Fin.val_castAdd] at hij'; omega)
        (fun j₂ hij' ha' hb' ↦ by
          have hij2 : i₂ < j₂ := by
            rw [Fin.lt_def] at hij' ⊢; simp only [Fin.val_natAdd] at hij'; omega
          exact ho₂ hij2 a (by simpa [U] using ha') b (by simpa [U] using hb')) j)
      i hij ha hb
  · rw [Fin.sum_univ_add]; simpa [u] using add_le_add (hs₁ n) (hs₂ n)
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [U] using (hT₁ i₁).trans Finset.subset_union_left
    · simpa [U] using (hT₂ i₂).trans Finset.subset_union_right

/-- Ordered concatenation of a finite family of `HasBlocks` decompositions. -/
theorem HasBlocks.biUnion {L : ℕ} {B : Fin L → ℕ} {g : Fin L → ℕ → ℝ} {T : Fin L → Finset ℕ}
    (hg : ∀ i, HasBlocks (B i) (g i) (T i))
    (hord : ∀ {i j : Fin L}, i < j → ∀ a ∈ T i, ∀ b ∈ T j, a < b) :
    HasBlocks (∑ i : Fin L, B i) (fun n ↦ ∑ i : Fin L, g i n) (Finset.univ.biUnion T) := by
  induction L with
  | zero =>
    have h0 : (fun n ↦ ∑ i : Fin 0, g i n) = (0 : ℕ → ℝ) := by ext n; simp
    rw [h0]; simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.biUnion_empty]
    exact HasBlocks.zero 0 ∅
  | succ L ih =>
    have hprev := ih (fun i ↦ hg i.castSucc) (fun hij ↦ hord (Fin.castSucc_lt_castSucc_iff.2 hij))
    have hlast := hg (Fin.last L)
    have hord' : ∀ a ∈ Finset.univ.biUnion (fun i : Fin L ↦ T i.castSucc),
        ∀ b ∈ T (Fin.last L), a < b := by
      intro a ha b hb
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 ha
      exact hord (Fin.castSucc_lt_last i) a hi b hb
    have hres := hprev.append hlast hord'
    have hB : (∑ i : Fin L, B i.castSucc) + B (Fin.last L) = ∑ i : Fin (L + 1), B i :=
      (Fin.sum_univ_castSucc B).symm
    have hG : (fun n ↦ (∑ i : Fin L, g i.castSucc n) + g (Fin.last L) n) =
        fun n ↦ ∑ i : Fin (L + 1), g i n := by
      ext n; exact (Fin.sum_univ_castSucc (fun i ↦ g i n)).symm
    have hU : Finset.univ.biUnion (fun i : Fin L ↦ T i.castSucc) ∪ T (Fin.last L) =
        Finset.univ.biUnion T := by
      ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi⟩ | hl)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last L, hl⟩
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hl ↦ Or.inr hl) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi
    rwa [hB, hG, hU] at hres

/-- **Chunking Lemma**: averaging `M ≤ (2^b - 1) * a` strictly ordered `KPlus` blocks all
supported in `[a, ∞)` (`a ≥ 1`) produces at most `b` strictly ordered `KPlus` blocks. -/
theorem chunking_hasBlocks {a b M : ℕ} (ha : 1 ≤ a) (hM : M ≤ (2 ^ b - 1) * a)
    {u : Fin M → ℕ → ℝ} {U : Fin M → Finset ℕ}
    (hu : ∀ i, KPlus (u i) (U i))
    (hord : ∀ {i j : Fin M}, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x < y)
    (hge : ∀ i, ∀ x ∈ U i, a ≤ x) :
    HasBlocks b (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin M, u i n) (Finset.univ.biUnion U) := by
  induction b generalizing a M with
  | zero =>
    have hM0 : M = 0 := by simpa using hM
    subst hM0
    have h0 : (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin 0, u i n) = (0 : ℕ → ℝ) := by ext n; simp
    rw [h0]; simp only [Finset.univ_eq_empty, Finset.biUnion_empty]
    exact HasBlocks.zero 0 ∅
  | succ b ih =>
    by_cases hM0 : M = 0
    · subst hM0
      have h0 : (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin 0, u i n) = (0 : ℕ → ℝ) := by ext n; simp
      rw [h0]; simp only [Finset.univ_eq_empty, Finset.biUnion_empty]
      exact HasBlocks.zero (b + 1) ∅
    · by_cases hle : M ≤ a
      · have hAdm : IsAdmissible U :=
          (isAdmissible_iff U).2 ⟨by omega, fun i ↦ (hu i).nonempty,
            fun i x hx ↦ hle.trans (hge i x hx), hord⟩
        exact (HasBlocks.of_kPlus (KPlus.avg hAdm hu)).mono (Nat.succ_le_succ (Nat.zero_le b))
      · push Not at hle
        have hstep_ge : ∀ (t : ℕ) (ht : t < M), ∀ x ∈ U ⟨t, ht⟩, a + t ≤ x := by
          intro t
          induction t with
          | zero => intro ht x hx; simpa using hge ⟨0, ht⟩ x hx
          | succ t iht =>
            intro ht x hx
            obtain ⟨y, hy⟩ := (hu ⟨t, by omega⟩).nonempty
            have hyge := iht (by omega) y hy
            have hlt := hord (show (⟨t, by omega⟩ : Fin M) < ⟨t + 1, ht⟩ from
              Fin.mk_lt_mk.2 (Nat.lt_succ_self t)) y hy x hx
            omega
        let u₁ : Fin a → ℕ → ℝ := fun i ↦ u ⟨i.val, i.isLt.trans hle⟩
        let U₁ : Fin a → Finset ℕ := fun i ↦ U ⟨i.val, i.isLt.trans hle⟩
        have hAdm₁ : IsAdmissible U₁ :=
          (isAdmissible_iff U₁).2 ⟨ha, fun i ↦ (hu _).nonempty, fun i x hx ↦ hge _ x hx,
            fun hij x hx y hy ↦ hord (Fin.mk_lt_mk.2 hij) x hx y hy⟩
        have hblk₁ : HasBlocks 1 (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin a, u₁ i n)
            (Finset.univ.biUnion U₁) :=
          HasBlocks.of_kPlus (KPlus.avg hAdm₁ fun i ↦ hu _)
        let M' := M - a
        let u₂ : Fin M' → ℕ → ℝ := fun j ↦ u ⟨a + j.val, by omega⟩
        let U₂ : Fin M' → Finset ℕ := fun j ↦ U ⟨a + j.val, by omega⟩
        have hM' : M' ≤ (2 ^ b - 1) * (2 * a) := by
          have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
          have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
          have h3 : 2 ^ (b + 1) - 1 = 1 + 2 * (2 ^ b - 1) := by omega
          have heq : (2 ^ (b + 1) - 1) * a = a + (2 ^ b - 1) * (2 * a) := by rw [h3]; ring
          omega
        have hblk₂ : HasBlocks b (fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin M', u₂ j n)
            (Finset.univ.biUnion U₂) :=
          ih (a := 2 * a) (M := M') (by omega) hM' (fun j ↦ hu _)
            (fun hij x hx y hy ↦ hord (Fin.mk_lt_mk.2 (by omega)) x hx y hy)
            (fun j x hx ↦ by have := hstep_ge (a + j.val) (by omega) x hx; omega)
        have hord12 : ∀ x ∈ Finset.univ.biUnion U₁, ∀ y ∈ Finset.univ.biUnion U₂, x < y := by
          intro x hx y hy
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hx
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hy
          exact hord (Fin.mk_lt_mk.2 (by omega)) x hi y hj
        have hcomb := hblk₁.append hblk₂ hord12
        have hB : 1 + b = b + 1 := Nat.add_comm 1 b
        have hSum : (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin a, u₁ i n +
              (1 / 2 : ℝ) * ∑ j : Fin M', u₂ j n) =
            fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin M, u i n := by
          ext n; rw [← mul_add]; congr 1
          have hsplit : M = a + M' := by omega
          have hfin : ∑ i : Fin M, u i n = ∑ i : Fin (a + M'), u (Fin.cast hsplit.symm i) n :=
            (Equiv.sum_comp (finCongr hsplit.symm) (fun i ↦ u i n)).symm
          rw [hfin, Fin.sum_univ_add]; rfl
        have hUnion : Finset.univ.biUnion U₁ ∪ Finset.univ.biUnion U₂ = Finset.univ.biUnion U := by
          ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            · exact ⟨⟨i.val, i.isLt.trans hle⟩, hi⟩
            · exact ⟨⟨a + j.val, by omega⟩, hj⟩
          · rintro ⟨i, hi⟩
            by_cases hlt : i.val < a
            · exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
            · have hidx : (⟨a + (i.val - a), by omega⟩ : Fin M) = i :=
                Fin.ext (by dsimp only; omega)
              exact Or.inr ⟨⟨i.val - a, by omega⟩, by simpa [U₂, hidx] using hi⟩
        rwa [hB, hSum, hUnion] at hcomb

/-- **Chunking Lemma for `HasBlocks`**: if `g` has `HasBlocks M` with `T ⊆ [a, ∞)` and
`M ≤ (2^b - 1) * a`, then `(1 / 2) * g` has `HasBlocks b`. -/
theorem HasBlocks.half_chunking {a b M : ℕ} (ha : 1 ≤ a) (hM : M ≤ (2 ^ b - 1) * a)
    {g : ℕ → ℝ} {T : Finset ℕ} (hg : HasBlocks M g T) (hge : ∀ x ∈ T, a ≤ x) :
    HasBlocks b (fun n ↦ (1 / 2 : ℝ) * g n) T := by
  obtain ⟨m, u, U, hm, hu, hord, hsum, hU⟩ := hg
  have hch := chunking_hasBlocks ha (hm.trans hM) hu hord (fun i x hx ↦ hge x (hU i hx))
  exact (hch.of_le fun n ↦ mul_le_mul_of_nonneg_left (hsum n) (by norm_num)).subset
    (Finset.biUnion_subset.2 fun i _ ↦ hU i)

end Tsirelson
