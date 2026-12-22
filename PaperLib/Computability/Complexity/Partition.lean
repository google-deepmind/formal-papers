module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Way Partition Optimization, Dynamic Programming, and Binary `Partition` Complexity

Two-way number partitioning functionals (`Finset.*`), computable 1D Subset-Sum DP with
backtracking (`Computability.twoWayPartitionDP`), canonical LSB-first binary encodings
(`Computability.encodeBinaryNat`, `Computability.encodeBinaryNatList`), unconditional `InNP`
membership via unary-encoded column-carry verification, and mutual Karp reductions between
`Computability.partitionLanguage` and `Computability.posPartitionLanguage`.

## References

* Rui Gong, Alejandro Toriello, *Dynamic Interval Scheduling with Random Start and End Times*,
  arXiv:2602.07217 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Two-Way Partition Functionals (`Finset.*`) -/
namespace Finset
section PartitionFunctionals
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximum balanced two-way subset sum for real weights `d : ι → ℝ`. -/
noncomputable def twoWayPartitionVal (d : ι → ℝ) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)

lemma twoWayPartitionVal_def (d : ι → ℝ) : twoWayPartitionVal d = Finset.univ.sup'
    ⟨∅, Finset.mem_univ ∅⟩ (fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)) := by rfl

/-- Minimum two-way subset-sum imbalance for real weights `d : ι → ℝ`. -/
noncomputable def twoWayPartitionImb (d : ι → ℝ) : ℝ :=
  Finset.univ.inf' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦ |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i|

lemma twoWayPartitionImb_def (d : ι → ℝ) : twoWayPartitionImb d = Finset.univ.inf'
    ⟨∅, Finset.mem_univ ∅⟩ (fun E : Finset ι ↦ |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i|) := by rfl

/-- Maximum balanced two-way subset sum for natural-number weights `d : ι → ℕ`. -/
def twoWayPartitionValNat (d : ι → ℕ) : ℕ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)

lemma twoWayPartitionValNat_def (d : ι → ℕ) : twoWayPartitionValNat d = Finset.univ.sup'
    ⟨∅, Finset.mem_univ ∅⟩ (fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)) := by rfl

/-- Minimum two-way subset-sum imbalance for natural-number weights `d : ι → ℕ`. -/
def twoWayPartitionImbNat (d : ι → ℕ) : ℕ :=
  Finset.univ.inf' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset ι ↦ Nat.dist (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)

lemma twoWayPartitionImbNat_def (d : ι → ℕ) : twoWayPartitionImbNat d = Finset.univ.inf'
    ⟨∅, Finset.mem_univ ∅⟩ (fun E : Finset ι ↦ Nat.dist (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)) := by rfl

theorem le_twoWayPartitionVal (d : ι → ℝ) (E : Finset ι) :
    min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i) ≤ twoWayPartitionVal d :=
  Finset.le_sup' (fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)) (Finset.mem_univ E)

theorem twoWayPartitionVal_le_iff (d : ι → ℝ) (t : ℝ) :
    twoWayPartitionVal d ≤ t ↔ ∀ E : Finset ι, min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i) ≤ t :=
  ⟨fun h E ↦ (le_twoWayPartitionVal d E).trans h, fun h ↦ Finset.sup'_le _ _ fun E _ ↦ h E⟩

theorem twoWayPartitionImb_le (d : ι → ℝ) (E : Finset ι) :
    twoWayPartitionImb d ≤ |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i| :=
  Finset.inf'_le (fun E : Finset ι ↦ |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i|) (Finset.mem_univ E)

theorem le_twoWayPartitionImb_iff (d : ι → ℝ) (t : ℝ) :
    t ≤ twoWayPartitionImb d ↔ ∀ E : Finset ι, t ≤ |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i| :=
  ⟨fun h E ↦ h.trans (twoWayPartitionImb_le d E), fun h ↦ Finset.le_inf' _ _ fun E _ ↦ h E⟩

theorem exists_finset_eq_twoWayPartitionVal (d : ι → ℝ) :
    ∃ E : Finset ι, min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i) = twoWayPartitionVal d :=
  let ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i)); ⟨E, hE.symm⟩

theorem exists_finset_eq_twoWayPartitionImb (d : ι → ℝ) :
    ∃ E : Finset ι, |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i| = twoWayPartitionImb d :=
  let ⟨E, _, hE⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.mem_univ ∅⟩
    (fun E : Finset ι ↦ |∑ i ∈ E, d i - ∑ i ∈ Eᶜ, d i|); ⟨E, hE.symm⟩

@[simp, grind =] theorem natCast_twoWayPartitionValNat (d : ι → ℕ) :
    (twoWayPartitionValNat d : ℝ) = twoWayPartitionVal (fun i ↦ (d i : ℝ)) := by
  refine le_antisymm ?_ ((twoWayPartitionVal_le_iff _ _).mpr fun E ↦ by
    simpa [twoWayPartitionValNat_def] using (Nat.cast_le (α := ℝ)).mpr
      (Finset.le_sup' (fun F : Finset ι ↦ min (∑ i ∈ F, d i) (∑ i ∈ Fᶜ, d i)) (Finset.mem_univ E)))
  obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun E : Finset ι ↦ min (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i))
  rw [twoWayPartitionValNat_def, hE]; simpa using le_twoWayPartitionVal (fun i ↦ (d i : ℝ)) E

@[simp, grind =] theorem natCast_twoWayPartitionImbNat (d : ι → ℕ) :
    (twoWayPartitionImbNat d : ℝ) = twoWayPartitionImb (fun i ↦ (d i : ℝ)) := by
  have hd : ∀ a b : ℕ, (Nat.dist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  refine le_antisymm ((le_twoWayPartitionImb_iff _ _).mpr fun E ↦ by
    simpa [twoWayPartitionImbNat_def, hd] using (Nat.cast_le (α := ℝ)).mpr (Finset.inf'_le
      (fun F : Finset ι ↦ Nat.dist (∑ i ∈ F, d i) (∑ i ∈ Fᶜ, d i)) (Finset.mem_univ E))) ?_
  obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.mem_univ ∅⟩
    (fun E : Finset ι ↦ Nat.dist (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i))
  rw [twoWayPartitionImbNat_def, hE]; simpa [hd] using twoWayPartitionImb_le (fun i ↦ (d i : ℝ)) E

theorem twoWayPartitionVal_nonneg (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) : 0 ≤ twoWayPartitionVal d :=
  (show (0 : ℝ) ≤ min (∑ i ∈ (∅ : Finset ι), d i) (∑ i ∈ (∅ : Finset ι)ᶜ, d i) by
    simp [Finset.sum_nonneg fun i _ ↦ hd i]).trans (le_twoWayPartitionVal d ∅)

theorem twoWayPartitionImb_nonneg (d : ι → ℝ) : 0 ≤ twoWayPartitionImb d :=
  (le_twoWayPartitionImb_iff d 0).mpr fun _ ↦ abs_nonneg _

/-- Exact duality: `twoWayPartitionVal d = ((∑ i, d i) - twoWayPartitionImb d) / 2`. -/
theorem twoWayPartitionVal_eq_half_sub_imb (d : ι → ℝ) :
    twoWayPartitionVal d = ((∑ i, d i) - twoWayPartitionImb d) / 2 := by
  have hm : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  refine le_antisymm ((twoWayPartitionVal_le_iff _ _).mpr fun E ↦ by
    rw [hm, Finset.sum_add_sum_compl]; linarith [twoWayPartitionImb_le d E]) ?_
  obtain ⟨E, hE⟩ := exists_finset_eq_twoWayPartitionImb d
  have hle := le_twoWayPartitionVal d E; rwa [hm, Finset.sum_add_sum_compl, hE] at hle

theorem twoWayPartitionImb_eq_sub_two_mul_val (d : ι → ℝ) :
    twoWayPartitionImb d = (∑ i, d i) - 2 * twoWayPartitionVal d := by
  linarith [twoWayPartitionVal_eq_half_sub_imb d]

theorem twoWayPartitionVal_le_half_sum (d : ι → ℝ) : twoWayPartitionVal d ≤ (∑ i, d i) / 2 := by
  linarith [twoWayPartitionVal_eq_half_sub_imb d, twoWayPartitionImb_nonneg d]

/-- Subset-sum supremum characterization of `twoWayPartitionVal`. -/
theorem twoWayPartitionVal_eq_sup_le_half (d : ι → ℝ) : twoWayPartitionVal d =
    sSup {x : ℝ | ∃ E : Finset ι, ∑ i ∈ E, d i = x ∧ x ≤ (∑ i, d i) / 2} := by
  have hgr : IsGreatest {x : ℝ | ∃ E : Finset ι, ∑ i ∈ E, d i = x ∧ x ≤ (∑ i, d i) / 2}
      (twoWayPartitionVal d) := by
    refine ⟨?_, fun x ⟨E, hx, hle⟩ ↦ ?_⟩
    · obtain ⟨E, hE⟩ := exists_finset_eq_twoWayPartitionVal d
      rcases le_total (∑ i ∈ E, d i) (∑ i ∈ Eᶜ, d i) with h | h
      · exact ⟨E, by rw [← hE, min_eq_left h], twoWayPartitionVal_le_half_sum d⟩
      · exact ⟨Eᶜ, by rw [← hE, min_eq_right h], twoWayPartitionVal_le_half_sum d⟩
    · subst hx; have h := le_twoWayPartitionVal d E
      rwa [min_eq_left (by linarith [Finset.sum_add_sum_compl E d])] at h
  exact hgr.csSup_eq.symm

theorem twoWayPartitionImb_eq_zero_iff (d : ι → ℝ) :
    twoWayPartitionImb d = 0 ↔ ∃ E : Finset ι, ∑ i ∈ E, d i = ∑ i ∈ Eᶜ, d i :=
  ⟨fun h ↦ let ⟨E, hE⟩ := exists_finset_eq_twoWayPartitionImb d
    ⟨E, sub_eq_zero.mp (abs_eq_zero.mp (hE.trans h))⟩,
   fun ⟨E, hE⟩ ↦ le_antisymm (by simpa [hE] using twoWayPartitionImb_le d E)
     (twoWayPartitionImb_nonneg d)⟩

theorem twoWayPartitionVal_eq_half_sum_iff (d : ι → ℝ) :
    twoWayPartitionVal d = (∑ i, d i) / 2 ↔ ∃ E : Finset ι, ∑ i ∈ E, d i = ∑ i ∈ Eᶜ, d i := by
  rw [← twoWayPartitionImb_eq_zero_iff, twoWayPartitionVal_eq_half_sub_imb]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Dominant-weight closed form for `twoWayPartitionVal`. -/
theorem twoWayPartitionVal_of_dominant (d : ι → ℝ) {i₀ : ι} (hd : ∀ i, 0 ≤ d i)
    (hdom : (∑ i, d i) / 2 ≤ d i₀) : twoWayPartitionVal d = (∑ i, d i) - d i₀ := by
  have hc : ∑ i ∈ ({i₀} : Finset ι)ᶜ, d i = (∑ i, d i) - d i₀ := by
    have h := Finset.sum_add_sum_compl ({i₀} : Finset ι) d; simp at h; linarith
  refine le_antisymm ((twoWayPartitionVal_le_iff _ _).mpr fun E ↦ ?_) (by
    have hle := le_twoWayPartitionVal d {i₀}
    rwa [Finset.sum_singleton, hc, min_eq_right (by linarith)] at hle)
  have hs : ∀ F : Finset ι, i₀ ∉ F → ∑ i ∈ F, d i ≤ (∑ i, d i) - d i₀ := fun F hF ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      simp only [mem_compl, mem_singleton]; rintro rfl; exact hF hj) fun i _ _ ↦ hd i).trans hc.le
  by_cases hi : i₀ ∈ E
  · exact (min_le_right _ _).trans (hs Eᶜ (by simpa using hi))
  · exact (min_le_left _ _).trans (hs E hi)

theorem twoWayPartitionImb_of_dominant (d : ι → ℝ) {i₀ : ι} (hd : ∀ i, 0 ≤ d i)
    (hdom : (∑ i, d i) / 2 ≤ d i₀) : twoWayPartitionImb d = 2 * d i₀ - ∑ i, d i := by
  rw [twoWayPartitionImb_eq_sub_two_mul_val, twoWayPartitionVal_of_dominant d hd hdom]; ring

/-- Constant-weight closed form for `twoWayPartitionVal`. -/
theorem twoWayPartitionVal_const (c : ℝ) (hc : 0 ≤ c) :
    twoWayPartitionVal (fun _ : ι ↦ c) = (Fintype.card ι / 2 : ℕ) * c := by
  refine le_antisymm ((twoWayPartitionVal_le_iff _ _).mpr fun E ↦ ?_) ?_
  · simp only [Finset.sum_const, nsmul_eq_mul, ← min_mul_of_nonneg _ _ hc]
    have : E.card + Eᶜ.card = Fintype.card ι := by simp [Finset.card_add_card_compl]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : min E.card Eᶜ.card ≤ Fintype.card ι / 2)) hc
  · obtain ⟨E, _, hE⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := Fintype.card ι / 2) (by simpa using Nat.div_le_self (Fintype.card ι) 2)
    have hle := le_twoWayPartitionVal (fun _ : ι ↦ c) E
    have : E.card + Eᶜ.card = Fintype.card ι := by simp [Finset.card_add_card_compl]
    simp only [Finset.sum_const, nsmul_eq_mul, hE] at hle
    rwa [min_eq_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hc)] at hle

theorem twoWayPartitionImb_const (c : ℝ) (hc : 0 ≤ c) :
    twoWayPartitionImb (fun _ : ι ↦ c) = (Fintype.card ι % 2 : ℕ) * c := by
  rw [twoWayPartitionImb_eq_sub_two_mul_val, twoWayPartitionVal_const c hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card ι : ℝ) = 2 * ((Fintype.card ι / 2 : ℕ) : ℝ) +
    ((Fintype.card ι % 2 : ℕ) : ℝ) by exact_mod_cast (Nat.div_add_mod (Fintype.card ι) 2).symm]
  ring

/-- Equivalence invariance of `twoWayPartitionVal` under reindexing `e : ι ≃ κ`. -/
theorem twoWayPartitionVal_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (d : κ → ℝ) : twoWayPartitionVal (d ∘ e) = twoWayPartitionVal d := by
  have hsum : ∀ E : Finset ι, min (∑ i ∈ E, d (e i)) (∑ i ∈ Eᶜ, d (e i)) =
      min (∑ j ∈ E.map e.toEmbedding, d j) (∑ j ∈ (E.map e.toEmbedding)ᶜ, d j) := fun E ↦ by
    have hc : Eᶜ.map e.toEmbedding = (E.map e.toEmbedding)ᶜ := by
      ext j; simp only [Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨i, hi, h⟩ ⟨i', hi', h'⟩ ↦ hi (e.injective (h.trans h'.symm) ▸ hi'),
        fun hj ↦ ⟨e.symm j, fun h ↦ hj ⟨e.symm j, h, e.apply_symm_apply j⟩, e.apply_symm_apply j⟩⟩
    rw [show ∑ i ∈ E, d (e i) = ∑ j ∈ E.map e.toEmbedding, d j from
        (Finset.sum_map E e.toEmbedding d).symm,
      show ∑ i ∈ Eᶜ, d (e i) = ∑ j ∈ (E.map e.toEmbedding)ᶜ, d j by rw [← hc, Finset.sum_map]; rfl]
  refine le_antisymm ((twoWayPartitionVal_le_iff _ _).mpr fun E ↦ by
    dsimp only [Function.comp_apply]; rw [hsum E]; exact le_twoWayPartitionVal d _)
    ((twoWayPartitionVal_le_iff _ _).mpr fun F ↦ by
      have hle := le_twoWayPartitionVal (d ∘ e) (F.map e.symm.toEmbedding)
      dsimp only [Function.comp_apply] at hle
      rwa [hsum _, show (F.map e.symm.toEmbedding).map e.toEmbedding = F by ext j; simp] at hle)

theorem twoWayPartitionImb_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (d : κ → ℝ) : twoWayPartitionImb (d ∘ e) = twoWayPartitionImb d := by
  rw [twoWayPartitionImb_eq_sub_two_mul_val, twoWayPartitionImb_eq_sub_two_mul_val,
    twoWayPartitionVal_comp_equiv, show (∑ i : ι, (d ∘ e) i) = ∑ j : κ, d j from Equiv.sum_comp e d]

@[simp] theorem twoWayPartitionVal_empty [IsEmpty ι] (d : ι → ℝ) : twoWayPartitionVal d = 0 :=
  le_antisymm ((twoWayPartitionVal_le_iff d 0).mpr fun E ↦ by
    rw [Finset.eq_empty_of_isEmpty E, Finset.eq_empty_of_isEmpty (∅ᶜ)]; simp)
    (by simpa [Finset.eq_empty_of_isEmpty (∅ : Finset ι)ᶜ] using le_twoWayPartitionVal d ∅)

@[simp] theorem twoWayPartitionImb_empty [IsEmpty ι] (d : ι → ℝ) : twoWayPartitionImb d = 0 := by
  rw [twoWayPartitionImb_eq_sub_two_mul_val, twoWayPartitionVal_empty]; simp

@[simp] theorem twoWayPartitionVal_unique [Unique ι] (d : ι → ℝ) :
    twoWayPartitionVal d = min 0 (d default) := by
  refine le_antisymm ((twoWayPartitionVal_le_iff _ _).mpr fun E ↦ ?_)
    (by simpa [show (∅ : Finset ι)ᶜ = {default} by ext i; rw [Unique.eq_default i]; simp] using
      le_twoWayPartitionVal d ∅)
  by_cases h : default ∈ E
  · rw [show Eᶜ = ∅ by ext i; rw [Unique.eq_default i]; simp [h],
      show E = {default} by ext i; rw [Unique.eq_default i]; simp [h]]; simp [min_comm]
  · rw [show Eᶜ = {default} by ext i; rw [Unique.eq_default i]; simp [h],
      show E = ∅ by ext i; rw [Unique.eq_default i]; simp [h]]; simp

@[simp] theorem twoWayPartitionImb_unique [Unique ι] (d : ι → ℝ) :
    twoWayPartitionImb d = |d default| := by
  rw [twoWayPartitionImb_eq_sub_two_mul_val, twoWayPartitionVal_unique, Fintype.sum_unique]
  rcases le_total 0 (d default) with h | h
  · rw [min_eq_left h, abs_of_nonneg h]; ring
  · rw [min_eq_right h, abs_of_nonpos h]; ring
end PartitionFunctionals
end Finset

/-! ### Section 2: Computable Subset-Sum DP & Backtracking (`Computability.*`) -/
namespace Computability

/-- Masked subset sum of `ds : List ℕ` selecting indices `i` where `mask[i] = side`. -/
def maskedSum : List ℕ → List Bool → Bool → ℕ
  | [], _, _ => 0 | _, [], _ => 0
  | d :: ds, b :: bs, side => (if b = side then d else 0) + maskedSum ds bs side

lemma maskedSum_def (ds : List ℕ) (mask : List Bool) (side : Bool) : maskedSum ds mask side =
    match ds, mask with
    | [], _ => 0
    | _, [] => 0
    | d :: ds', b :: bs' => (if b = side then d else 0) + maskedSum ds' bs' side := by
  cases ds <;> cases mask <;> rfl

@[simp, grind =] lemma maskedSum_nil (m : List Bool) (s : Bool) : maskedSum [] m s = 0 := by rfl

@[simp, grind =] lemma maskedSum_nil_right (ds : List ℕ) (s : Bool) : maskedSum ds [] s = 0 := by
  cases ds <;> rfl

@[simp, grind =] lemma maskedSum_cons (d : ℕ) (ds : List ℕ) (b : Bool) (bs : List Bool) (s : Bool) :
    maskedSum (d :: ds) (b :: bs) s = (if b = s then d else 0) + maskedSum ds bs s := by rfl

/-- Complementary masks sum to the total weight `ds.sum`. -/
theorem maskedSum_true_add_false (ds : List ℕ) (mask : List Bool) (h : mask.length = ds.length) :
    maskedSum ds mask true + maskedSum ds mask false = ds.sum := by
  induction ds generalizing mask with | nil => simp | cons d ds ih =>
    cases mask with | nil => simp at h | cons b bs =>
      have := ih bs (by simpa using h)
      cases b <;> simp only [maskedSum_cons, List.sum_cons, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false] <;> omega

private lemma maskedSum_set_true (ds : List ℕ) (mask : List Bool) (i : ℕ)
    (hlen : mask.length = ds.length) (hi : i < ds.length) (hf : mask.getD i false = false) :
    maskedSum ds (mask.set i true) true = maskedSum ds mask true + ds.getD i 0 := by
  induction ds generalizing mask i with | nil => simp at hi | cons d ds ih =>
    cases mask with | nil => simp at hlen | cons b bs => cases i with
      | zero => simp only [List.getD_cons_zero] at hf; subst hf
                simp only [List.set_cons_zero, maskedSum_cons, ↓reduceIte, Bool.false_eq_true,
                  List.getD_cons_zero]; omega
      | succ i' => have := ih bs i' (by simpa using hlen) (by simpa using hi) (by simpa using hf)
                   simp only [List.set_cons_succ, maskedSum_cons, List.getD_cons_succ]; omega

private lemma maskedSum_eq_sum_fin (ds : List ℕ) (mask : List Bool) (side : Bool)
    (h : mask.length = ds.length) : maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.val false = side then ds[i] else 0 := by
  induction ds generalizing mask with | nil => simp | cons d ds ih =>
    cases mask with | nil => simp at h | cons b bs =>
      have hs : (∑ i : Fin (d :: ds).length,
          if (b :: bs).getD i.val false = side then (d :: ds)[i] else 0) =
          (if b = side then d else 0) +
            ∑ i : Fin ds.length, if bs.getD i.val false = side then ds[i] else 0 :=
        Fin.sum_univ_succ (n := ds.length) (fun i : Fin (ds.length + 1) ↦
          if (b :: bs).getD i.val false = side then (d :: ds)[i] else 0)
      rw [maskedSum_cons, hs, ih bs (by simpa using h)]

private def dpPrefix (ds : List ℕ) (T : ℕ) : ℕ → List (Option ℕ)
  | 0 => some 0 :: List.replicate T none
  | n + 1 => let prev := dpPrefix ds T n; let d := ds.getD n 0
      (List.range prev.length).map fun s ↦
        match prev.getD s none with
        | some j => some j
        | none => if d ≤ s ∧ (prev.getD (s - d) none).isSome then some (n + 1) else none

private def dpFindOpt (tbl : List (Option ℕ)) : ℕ → ℕ × ℕ
  | 0 => (0, 1) | s + 1 => if (tbl.getD (s + 1) none).isSome then (s + 1, 1) else
      let res := dpFindOpt tbl s; (res.1, res.2 + 1)

private def dpBacktrack (ds : List ℕ) (tbl : List (Option ℕ)) : ℕ → List Bool → List Bool × ℕ
  | 0, mask => (mask, 0)
  | s + 1, mask => match tbl.getD (s + 1) none with
    | some (i + 1) => if h : 0 < ds.getD i 0 ∧ ds.getD i 0 ≤ s + 1 then
        let res := dpBacktrack ds tbl (s + 1 - ds.getD i 0) (mask.set i true)
        (res.1, res.2 + 1) else (mask, 0)
    | _ => (mask, 0)
termination_by s _ => s
decreasing_by simpa [List.getD_eq_getElem?_getD] using Nat.sub_lt (Nat.succ_pos s) h.1

/-- Computable 1D Subset-Sum DP with backtracking returning `(optVal, mask, steps, tableSize)`. -/
def twoWayPartitionDP (ds : List ℕ) : ℕ × List Bool × ℕ × ℕ :=
  let T := ds.sum / 2; let tbl := dpPrefix ds T ds.length; let opt := dpFindOpt tbl T
  let bt := dpBacktrack ds tbl opt.1 (List.replicate ds.length false)
  (opt.1, bt.1, ds.length * (T + 1) + opt.2 + bt.2, T + 1)

private lemma dpPrefix_props (ds : List ℕ) (T n : ℕ) : (dpPrefix ds T n).length = T + 1 ∧
    (dpPrefix ds T n).getD 0 none = some 0 ∧
    (∀ s ≤ T, ((dpPrefix ds T n).getD s none).isSome ↔
      ∃ f : Fin n → Bool, (∑ j : Fin n, if f j then ds.getD j.val 0 else 0) = s) ∧
    (∀ s ≤ T, ∀ j, (dpPrefix ds T n).getD s none = some j → j ≤ n) ∧
    (∀ s ≤ T, (dpPrefix ds T n).getD s none = some 0 → s = 0) ∧
    (∀ s ≤ T, ∀ i, (dpPrefix ds T n).getD s none = some (i + 1) → i < n ∧ 0 < ds.getD i 0 ∧
      ds.getD i 0 ≤ s ∧ ∃ j ≤ i, (dpPrefix ds T n).getD (s - ds.getD i 0) none = some j) := by
  have hz0 : ∀ s, (dpPrefix ds T 0).getD s none = if s = 0 then some 0 else none := fun s ↦ by
    cases s with
    | zero => simp [dpPrefix]
    | succ s =>
      rw [dpPrefix, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]; split_ifs <;> rfl
  induction n with
  | zero =>
    refine ⟨by simp [dpPrefix], by simp [dpPrefix], fun s _ ↦ ?_, fun s _ j hj ↦ ?_,
      fun s _ hj ↦ ?_, fun s _ i hi ↦ ?_⟩
    · cases s with | zero => simp [dpPrefix] | succ s => rw [hz0]; simp
    · rw [hz0] at hj; split_ifs at hj; cases hj; exact le_rfl
    · rw [hz0] at hj; split_ifs at hj with h; exact h
    · rw [hz0] at hi; split_ifs at hi; cases hi
  | succ n ih =>
    obtain ⟨hlen, h0, hiff, hbd, hz, hstep⟩ := ih
    have hget : ∀ s < T + 1, (dpPrefix ds T (n + 1)).getD s none =
        match (dpPrefix ds T n).getD s none with
        | some j => some j
        | none => if ds.getD n 0 ≤ s ∧ ((dpPrefix ds T n).getD (s - ds.getD n 0) none).isSome then
            some (n + 1) else none := fun s hs ↦ by
      rw [dpPrefix, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_range, hlen]; exact hs)]; simp
    have hpr : ∀ s j, s < T + 1 → (dpPrefix ds T n).getD s none = some j →
        (dpPrefix ds T (n + 1)).getD s none = some j := fun s j hs h ↦ by rw [hget s hs, h]
    refine ⟨by simp [dpPrefix, hlen], hpr 0 0 (by omega) h0, fun s hs ↦ ?_,
      fun s hs j hj ↦ ?_, fun s hs hj ↦ ?_, fun s hs i hi ↦ ?_⟩
    · rw [hget s (by omega)]; refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
      · cases hp : (dpPrefix ds T n).getD s none with
        | some _ => obtain ⟨f, hf⟩ := (hiff s hs).mp (by rw [hp]; rfl)
                    exact ⟨Fin.snoc f false, by
                      rw [Fin.sum_univ_castSucc]; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hf⟩
        | none => rw [hp] at h; split_ifs at h with hd
                  · obtain ⟨f, hf⟩ := (hiff (s - ds.getD n 0) (by omega)).mp hd.2
                    refine ⟨Fin.snoc f true, ?_⟩; rw [Fin.sum_univ_castSucc]
                    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
                      ↓reduceIte]; omega
                  · cases h
      · rw [Fin.sum_univ_castSucc] at hf; cases hlast : f (Fin.last n) with
        | false => simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_castSucc]
                     at hf; have hp := (hiff s hs).mpr ⟨f ∘ Fin.castSucc, hf⟩
                   cases hEq : (dpPrefix ds T n).getD s none with
                   | some _ => rfl | none => rw [hEq] at hp; cases hp
        | true => simp only [hlast, ↓reduceIte, Fin.val_last, Fin.val_castSucc] at hf
                  have hsub := (hiff (s - ds.getD n 0) (by omega)).mpr
                    ⟨f ∘ Fin.castSucc, by dsimp only [Function.comp_apply]; omega⟩
                  cases hEq : (dpPrefix ds T n).getD s none with
                  | some _ => rfl | none => rw [ite_eq_left ⟨by omega, hsub⟩]; rfl
    · rw [hget s (by omega)] at hj; cases hp : (dpPrefix ds T n).getD s none with
      | some _ => rw [hp] at hj; cases hj; exact (hbd s hs _ hp).trans (Nat.le_succ n)
      | none => rw [hp] at hj; split_ifs at hj; cases hj; exact le_rfl
    · rw [hget s (by omega)] at hj; cases hp : (dpPrefix ds T n).getD s none with
      | some _ => rw [hp] at hj; cases hj; exact hz s hs hp
      | none => rw [hp] at hj; split_ifs at hj; cases hj
    · rw [hget s (by omega)] at hi; cases hp : (dpPrefix ds T n).getD s none with
      | some _ => rw [hp] at hi; cases hi; obtain ⟨h1, h2, h3, j, hji, hqj⟩ := hstep s hs i hp
                  exact ⟨by omega, h2, h3, j, hji, hpr _ _ (by omega) hqj⟩
      | none => rw [hp] at hi; split_ifs at hi with hd; cases hi
                obtain ⟨j, hq⟩ := Option.isSome_iff_exists.mp hd.2
                have hpos : 0 < ds.getD n 0 := by
                  by_contra h0'; rw [show ds.getD n 0 = 0 by omega, Nat.sub_zero, hp] at hq
                  cases hq
                exact ⟨Nat.lt_succ_self n, hpos, hd.1, j, hbd _ (by omega) j hq,
                  hpr _ _ (by omega) hq⟩

/-- Full correctness and complexity specification of `twoWayPartitionDP`. -/
theorem twoWayPartitionDP_spec (ds : List ℕ) : let res := twoWayPartitionDP ds
    res.2.1.length = ds.length ∧
    res.1 = Finset.twoWayPartitionValNat (fun i : Fin ds.length ↦ ds[i]) ∧
    min (maskedSum ds res.2.1 true) (maskedSum ds res.2.1 false) = res.1 ∧
    res.2.2.2 = ds.sum / 2 + 1 ∧ res.2.2.1 ≤ (ds.length + 1) * (ds.sum / 2 + 1) := by
  dsimp only [twoWayPartitionDP]
  set T := ds.sum / 2; set tbl := dpPrefix ds T ds.length; set opt := dpFindOpt tbl T
  set bt := dpBacktrack ds tbl opt.1 (List.replicate ds.length false)
  obtain ⟨_, h0', hiff, _, hz, hstep⟩ := dpPrefix_props ds T ds.length
  have hfind : ∀ k, (dpFindOpt tbl k).1 ≤ k ∧ (tbl.getD (dpFindOpt tbl k).1 none).isSome ∧
      (∀ s ≤ k, (tbl.getD s none).isSome → s ≤ (dpFindOpt tbl k).1) ∧
      (dpFindOpt tbl k).1 + (dpFindOpt tbl k).2 = k + 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, by simp only [dpFindOpt]; rw [h0']; rfl, fun _ hs _ ↦ hs, rfl⟩
    | succ k ih =>
      simp only [dpFindOpt]; split_ifs with hk
      · exact ⟨le_rfl, hk, fun _ hs _ ↦ hs, rfl⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih
        exact ⟨by omega, h2, fun s hs hsome ↦
          if heq : s = k + 1 then absurd (heq ▸ hsome) hk else h3 s (by omega) hsome, by omega⟩
  obtain ⟨hopt_le, hopt_some, hopt_max, hopt_steps⟩ := hfind T
  obtain ⟨lim, hlim⟩ := Option.isSome_iff_exists.mp hopt_some
  have hbt_spec : ∀ s ≤ T, ∀ lim mask, tbl.getD s none = some lim → mask.length = ds.length →
      (∀ k < lim, mask.getD k false = false) → (dpBacktrack ds tbl s mask).1.length = ds.length ∧
      maskedSum ds (dpBacktrack ds tbl s mask).1 true = maskedSum ds mask true + s ∧
      (dpBacktrack ds tbl s mask).2 ≤ s := fun s ↦ by
    induction s using Nat.strong_induction_on with | ind s ih =>
      intro hs lim mask htbl hlen hzero; cases s with
      | zero => rw [dpBacktrack.eq_1]; exact ⟨hlen, by simp, le_rfl⟩
      | succ s' =>
        cases lim with
        | zero => exact absurd (hz (s' + 1) hs htbl) (by omega)
        | succ i =>
          obtain ⟨hi, hpos, hdle, j, hji, hj⟩ := hstep (s' + 1) hs i htbl
          obtain ⟨h1, h2, h3⟩ := ih (s' + 1 - ds.getD i 0) (by omega) (by omega) j
            (mask.set i true) hj (by simp [hlen]) fun k hk ↦ by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : i ≠ k)]
              exact hzero k (by omega)
          rw [dpBacktrack.eq_2, htbl]; dsimp only; rw [dite_eq_left ⟨hpos, hdle⟩]
          have hset := maskedSum_set_true ds mask i hlen hi (hzero i (Nat.lt_succ_self i))
          exact ⟨h1, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨hbt_len, hbt_sum, hbt_steps⟩ := hbt_spec opt.1 hopt_le lim _ hlim List.length_replicate
    fun k _ ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have hrep0 : ∀ (l : List ℕ) (n : ℕ), maskedSum l (List.replicate n false) true = 0 := fun l ↦ by
    induction l with | nil => intro _; rfl | cons _ _ ih =>
      intro n; cases n with | zero => rfl | succ _ => simp [List.replicate_succ, ih]
  rw [hrep0, Nat.zero_add] at hbt_sum
  change opt.1 ≤ T at hopt_le; change opt.1 + opt.2 = T + 1 at hopt_steps
  change bt.1.length = ds.length at hbt_len
  change maskedSum ds bt.1 true = opt.1 at hbt_sum; change bt.2 ≤ opt.1 at hbt_steps
  have hsum_fin : (∑ i : Fin ds.length, ds[i]) = ds.sum := by simp [Fin.sum_univ_getElem]
  have hget : ∀ j : Fin ds.length, ds.getD j.val 0 = ds[j] := fun j ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]; rfl
  have hopt_eq : opt.1 = Finset.twoWayPartitionValNat (fun i : Fin ds.length ↦ ds[i]) := by
    refine le_antisymm ?_ (by
      rw [Finset.twoWayPartitionValNat_def]; refine Finset.sup'_le _ _ fun E _ ↦ ?_
      have hsumE : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
        rw [Finset.sum_add_sum_compl E (fun j : Fin ds.length ↦ ds[j]), hsum_fin]
      have hcut : ∀ F : Finset (Fin ds.length), ∑ i ∈ F, ds[i] ≤ T → ∑ i ∈ F, ds[i] ≤ opt.1 :=
        fun F hF ↦ hopt_max _ hF ((hiff _ hF).mpr ⟨fun j ↦ decide (j ∈ F), by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun j _ ↦ hget j⟩)
      rcases le_total (∑ i ∈ E, ds[i]) (∑ i ∈ Eᶜ, ds[i]) with h | h
      · rw [min_eq_left h]; exact hcut E (by omega)
      · rw [min_eq_right h]; exact hcut Eᶜ (by omega))
    obtain ⟨f, hf⟩ := (hiff opt.1 hopt_le).mp hopt_some
    let E : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ f j = true
    have hE : ∑ j ∈ E, ds[j] = opt.1 := by
      rw [← hf, ← Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ (hget j).symm
    have hsumE : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
      rw [Finset.sum_add_sum_compl E (fun j : Fin ds.length ↦ ds[j]), hsum_fin]
    have hle := Finset.le_sup' (fun F : Finset (Fin ds.length) ↦
      min (∑ i ∈ F, ds[i]) (∑ i ∈ Fᶜ, ds[i])) (Finset.mem_univ E)
    rwa [← Finset.twoWayPartitionValNat_def, min_eq_left (by omega : ∑ i ∈ E, ds[i] ≤ _), hE] at hle
  have hcomp := maskedSum_true_add_false ds bt.1 hbt_len
  exact ⟨hbt_len, hopt_eq, by rw [hbt_sum, min_eq_left (by omega)], rfl,
    by rw [Nat.add_one_mul]; omega⟩

/-! ### Section 3: Binary Encoding, `InNP`, and Karp Equivalence -/

/-- Canonical LSB-first binary encoding of a natural number (`Nat.bits n`). -/
def encodeBinaryNat (n : ℕ) : List Bool := Nat.bits n

lemma encodeBinaryNat_def (n : ℕ) : encodeBinaryNat n = Nat.bits n := by rfl

@[simp, grind =] lemma encodeBinaryNat_zero : encodeBinaryNat 0 = [] := Nat.zero_bits

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma sum_bits_pow_eq (n : ℕ) : ∑ j ∈ Finset.range (encodeBinaryNat n).length,
    (if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_eq_cons n hn0, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      rw [show ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
            (if (encodeBinaryNat (n / 2)).getD j false then 2 * 2 ^ j else 0) =
            2 * ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
              (if (encodeBinaryNat (n / 2)).getD j false then 2 ^ j else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

theorem encodeBinaryNat_injective : Function.Injective encodeBinaryNat := fun a b h ↦ by
  rw [← sum_bits_pow_eq a, ← sum_bits_pow_eq b, h]

theorem length_encodeBinaryNat_le (n : ℕ) : (encodeBinaryNat n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · by_cases h1 : n = 1
      · subst h1; simp [encodeBinaryNat_def, Nat.one_bits]
      · rw [encodeBinaryNat_eq_cons n hn0, List.length_cons,
          Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ n)]
        have := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)); omega

/-- Prefix-free 2-bit delimiter binary encoding of `List ℕ`. -/
def encodeBinaryNatList (ds : List ℕ) : List Bool :=
  ds.flatMap fun d ↦ (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]

lemma encodeBinaryNatList_def (ds : List ℕ) : encodeBinaryNatList ds =
    ds.flatMap (fun d ↦ (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  rfl

@[simp, grind =] lemma encodeBinaryNatList_nil : encodeBinaryNatList [] = [] := by rfl

@[simp, grind =] lemma encodeBinaryNatList_cons (d : ℕ) (ds : List ℕ) :
    encodeBinaryNatList (d :: ds) = (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++
      [false, false] ++ encodeBinaryNatList ds := by
  simp [encodeBinaryNatList_def, List.append_assoc]

theorem encodeBinaryNatList_injective : Function.Injective encodeBinaryNatList := by
  have htok : ∀ {bs₁ bs₂ r₁ r₂ : List Bool},
      bs₁.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₁ =
        bs₂.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₂ → bs₁ = bs₂ ∧ r₁ = r₂ := by
    intro bs₁; induction bs₁ with
    | nil => intro bs₂ _ _ h; cases bs₂ with | nil => simpa using h | cons _ _ => simp at h
    | cons b₁ bs₁ ih => intro bs₂ _ _ h; cases bs₂ with | nil => simp at h | cons b₂ bs₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at h
        obtain ⟨rfl, ht⟩ := h; obtain ⟨hbs, hr⟩ := ih ht; exact ⟨congrArg (b₁ :: ·) hbs, hr⟩
  intro ds₁ ds₂ h; induction ds₁ generalizing ds₂ with
  | nil => cases ds₂ with | nil => rfl | cons _ _ => have := congrArg List.length h; simp at this
  | cons d₁ ds₁ ih =>
    cases ds₂ with | nil => have := congrArg List.length h; simp at this | cons d₂ ds₂ =>
      rw [encodeBinaryNatList_cons, encodeBinaryNatList_cons] at h
      obtain ⟨hb, hr⟩ := htok h; rw [encodeBinaryNat_injective hb, ih hr]

theorem length_le_length_encodeBinaryNatList (ds : List ℕ) :
    ds.length ≤ (encodeBinaryNatList ds).length := by
  induction ds with | nil => simp | cons _ _ ih =>
    rw [encodeBinaryNatList_cons]; simp only [List.length_cons, List.length_append]; omega

/-- The `Partition` decision language: lists admitting a two-way equal-sum partition. -/
def partitionLanguage : Set (List ℕ) :=
  {ds : List ℕ | ∃ mask : List Bool, mask.length = ds.length ∧
    maskedSum ds mask true = maskedSum ds mask false}

lemma partitionLanguage_def : partitionLanguage = {ds : List ℕ | ∃ mask : List Bool,
    mask.length = ds.length ∧ maskedSum ds mask true = maskedSum ds mask false} := by rfl

@[simp, grind =] lemma mem_partitionLanguage_iff (ds : List ℕ) : ds ∈ partitionLanguage ↔
    ∃ mask : List Bool, mask.length = ds.length ∧
      maskedSum ds mask true = maskedSum ds mask false := by rfl

/-- Positive `Partition` language: `2 ≤ ds.length`, `∀ d ∈ ds, 1 ≤ d`, `ds ∈ partitionLanguage`. -/
def posPartitionLanguage : Set (List ℕ) :=
  {ds : List ℕ | 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds ∈ partitionLanguage}

lemma posPartitionLanguage_def : posPartitionLanguage =
    {ds : List ℕ | 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds ∈ partitionLanguage} := by rfl

@[simp, grind =] lemma mem_posPartitionLanguage_iff (ds : List ℕ) : ds ∈ posPartitionLanguage ↔
    2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds ∈ partitionLanguage := by rfl

theorem mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero (ds : List ℕ) :
    ds ∈ partitionLanguage ↔
      Finset.twoWayPartitionImb (fun i : Fin ds.length ↦ (ds[i] : ℝ)) = 0 := by
  rw [Finset.twoWayPartitionImb_eq_zero_iff, mem_partitionLanguage_iff]
  refine ⟨fun ⟨mask, hlen, heq⟩ ↦ ?_, fun ⟨E, hE⟩ ↦ ?_⟩
  · let E : Finset (Fin ds.length) := Finset.univ.filter fun i ↦ mask.getD i.val false = true
    have hT : maskedSum ds mask true = ∑ i ∈ E, ds[i] := by
      rw [maskedSum_eq_sum_fin ds mask true hlen, ← Finset.sum_filter]
    have hF : maskedSum ds mask false = ∑ i ∈ Eᶜ, ds[i] := by
      rw [maskedSum_eq_sum_fin ds mask false hlen, ← Finset.sum_filter]; congr 1; ext i; simp [E]
    exact ⟨E, by exact_mod_cast (by omega : ∑ i ∈ E, ds[i] = ∑ i ∈ Eᶜ, ds[i])⟩
  · have hEN : ∑ i ∈ E, ds[i] = ∑ i ∈ Eᶜ, ds[i] := by exact_mod_cast hE
    let mask : List Bool := (List.finRange ds.length).map fun i ↦ decide (i ∈ E)
    have hget : ∀ i : Fin ds.length, mask.getD i.val false = decide (i ∈ E) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    refine ⟨mask, by simp [mask], ?_⟩
    rw [maskedSum_eq_sum_fin ds mask true (by simp [mask]),
      maskedSum_eq_sum_fin ds mask false (by simp [mask]), ← Finset.sum_filter, ← Finset.sum_filter,
      show Finset.univ.filter (fun i : Fin ds.length ↦ mask.getD i.val false = true) = E by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, decide_eq_true_eq],
      show Finset.univ.filter (fun i : Fin ds.length ↦ mask.getD i.val false = false) = Eᶜ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget,
          decide_eq_false_iff_not, Finset.mem_compl], hEN]

theorem mem_partitionLanguage_iff_twoWayPartitionVal_eq_half_sum (ds : List ℕ) :
    ds ∈ partitionLanguage ↔
      Finset.twoWayPartitionVal (fun i : Fin ds.length ↦ (ds[i] : ℝ)) =
        (∑ i : Fin ds.length, (ds[i] : ℝ)) / 2 := by
  rw [Finset.twoWayPartitionVal_eq_half_sum_iff, ← Finset.twoWayPartitionImb_eq_zero_iff,
    mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero]

/-! #### Pair-Block Decomposition, `InNP`, and Karp Equivalence -/
private lemma enc_len_props (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => rfl | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private def encBitIdx (L : List Bool) : ℕ → ℕ
  | 0 => 0 | p + 1 => if L.getD (2 * p) false then encBitIdx L p + 1 else 0

private lemma encBitIdx_le (L : List Bool) (p : ℕ) : encBitIdx L p ≤ p := by
  induction p with | zero => exact le_rfl | succ p ih => rw [encBitIdx]; split_ifs <;> omega

private lemma encBitIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, encBitIdx (encodeBinaryNatList (d :: ds)) p = p) ∧
    (∀ q, encBitIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      encBitIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length
  have h1 : ∀ p ≤ m, encBitIdx (encodeBinaryNatList (d :: ds)) p = p := fun p hp ↦ by
    induction p with | zero => rfl | succ p ih =>
      rw [encBitIdx, ((getD_enc_cons d ds p).1 (by omega)).1, ih (by omega)]; rfl
  refine ⟨h1, fun q ↦ ?_⟩; induction q with
  | zero => simp only [encBitIdx, (getD_enc_cons d ds 0).2.1]; rfl
  | succ q ih => rw [show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, encBitIdx, encBitIdx,
      (getD_enc_cons d ds q).2.2.2.1, ih]

private def colCount (L : List Bool) (side : ℕ → Bool) (sd : Bool) (B j : ℕ) : ℕ :=
  ((List.range B).filter fun p ↦ L.getD (2 * p) false && decide (encBitIdx L p = j) &&
    L.getD (2 * p + 1) false && (side p == sd)).length

private def maskToSide : List ℕ → List Bool → ℕ → Bool
  | [], _, _ => false | _, [], _ => false
  | d :: ds, b :: bs, p => if p < (encodeBinaryNat d).length + 1 then b
      else maskToSide ds bs (p - ((encodeBinaryNat d).length + 1))

private lemma colCount_maskToSide (ds : List ℕ) (mask : List Bool) (hlen : mask.length = ds.length)
    (sd : Bool) : (∑ j ∈ Finset.range ((encodeBinaryNatList ds).length / 2),
      colCount (encodeBinaryNatList ds) (maskToSide ds mask) sd
        ((encodeBinaryNatList ds).length / 2) j * 2 ^ j) = maskedSum ds mask sd := by
  have hfreq : ∀ m j, ((List.range m).filter (fun p ↦ decide (p = j))).length =
      if j < m then 1 else 0 := fun m j ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : m = j
      · subst h; simp
      · by_cases hlt : j < m <;> simp [h, hlt, show (j < m + 1) ↔ (j < m) by omega]
  induction ds generalizing mask with | nil => simp | cons d ds ih =>
    cases mask with | nil => simp at hlen | cons b bs =>
      let m := (encodeBinaryNat d).length; let B := (encodeBinaryNatList ds).length / 2
      let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
      let s := maskToSide (d :: ds) (b :: bs); let s' := maskToSide ds bs
      let ind (j : ℕ) := if j < m ∧ (encodeBinaryNat d).getD j false = true ∧ b = sd then 1 else 0
      have hcol : ∀ j, colCount L s sd (m + 1 + B) j = ind j + colCount L' s' sd B j := fun j ↦ by
        let f (p : ℕ) := L.getD (2 * p) false && decide (encBitIdx L p = j) &&
          L.getD (2 * p + 1) false && (s p == sd)
        have hmid : ([m].filter f).length = 0 := by
          simp only [List.filter_cons, List.filter_nil, f, L, m, (getD_enc_cons d ds 0).2.1,
            Bool.false_and]; rfl
        have hpre : ((List.range m).filter f).length = ind j := by
          rw [List.filter_congr (q := fun p ↦ decide (p = j) && (encodeBinaryNat d).getD j false &&
              (b == sd)) fun p hp ↦ by
            have hpm := List.mem_range.mp hp; dsimp only [f, L, s]
            rw [((getD_enc_cons d ds p).1 hpm).1, (encBitIdx_cons d ds).1 p (by omega),
              ((getD_enc_cons d ds p).1 hpm).2, show maskToSide (d :: ds) (b :: bs) p = b by
                simp [maskToSide, m, show p < m + 1 by omega]]
            by_cases hjp : p = j
            · subst hjp; simp
            · simp [hjp]]
          by_cases hc : (encodeBinaryNat d).getD j false = true ∧ b = sd
          · rw [List.filter_congr (q := fun p ↦ decide (p = j)) fun _ _ ↦ by
              simp only [hc.1, hc.2, beq_self_eq_true, Bool.and_true], hfreq m j]
            by_cases hj : j < m
            · rw [ite_eq_left hj]; dsimp only [ind]; rw [ite_eq_left ⟨hj, hc⟩]
            · rw [ite_eq_right hj]; dsimp only [ind]; rw [ite_eq_right fun h ↦ hj h.1]
          · simp only [ind, show ¬ (j < m ∧ (encodeBinaryNat d).getD j false = true ∧ b = sd) from
              fun h ↦ hc h.2, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro p _; by_cases hb1 : (encodeBinaryNat d).getD j false = true <;>
              by_cases hb2 : b = sd <;> simp_all
        have hpost : (((List.range B).map (m + 1 + ·)).filter f).length =
            colCount L' s' sd B j := by
          rw [colCount, List.filter_map, List.length_map]; congr 1
          exact List.filter_congr fun q _ ↦ by
            dsimp only [Function.comp_def, f, L, L', s, s']
            rw [(getD_enc_cons d ds q).2.2.2.1, (encBitIdx_cons d ds).2 q,
              (getD_enc_cons d ds q).2.2.2.2, show maskToSide (d :: ds) (b :: bs) (m + 1 + q) =
                maskToSide ds bs q by simp [maskToSide, m]]
        change ((List.range (m + 1 + B)).filter f).length = _
        rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append, hpre, hmid, hpost, add_zero]
      rw [(enc_len_props ds).2 d, maskedSum_cons, ← ih bs (by simpa using hlen),
        show (∑ j ∈ Finset.range (m + 1 + B), colCount L s sd (m + 1 + B) j * 2 ^ j) =
          (∑ j ∈ Finset.range (m + 1 + B), ind j * 2 ^ j) +
          ∑ j ∈ Finset.range (m + 1 + B), colCount L' s' sd B j * 2 ^ j by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, Nat.add_mul]]
      have h1 : (∑ j ∈ Finset.range (m + 1 + B), ind j * 2 ^ j) = if b = sd then d else 0 := by
        rw [Finset.sum_range_add, Finset.sum_range_succ,
          show (∑ x ∈ Finset.range B, ind (m + 1 + x) * 2 ^ (m + 1 + x)) = 0 from
            Finset.sum_eq_zero fun x _ ↦ by simp [ind, show ¬ m + 1 + x < m by omega],
          show ind m * 2 ^ m = 0 by simp [ind], add_zero, add_zero]
        by_cases hb : b = sd
        · rw [ite_eq_left hb, show (∑ j ∈ Finset.range m, ind j * 2 ^ j) =
              ∑ j ∈ Finset.range (encodeBinaryNat d).length,
                if (encodeBinaryNat d).getD j false = true then 2 ^ j else 0 from
            Finset.sum_congr rfl fun j hj ↦ by
              have hjm : j < m := Finset.mem_range.mp hj
              dsimp only [ind]; cases (encodeBinaryNat d).getD j false <;> simp [hjm, hb],
            sum_bits_pow_eq d]
        · rw [ite_eq_right hb]; exact Finset.sum_eq_zero fun j _ ↦ by simp [ind, hb]
      have h2 : (∑ j ∈ Finset.range (m + 1 + B), colCount L' s' sd B j * 2 ^ j) =
          ∑ j ∈ Finset.range B, colCount L' s' sd B j * 2 ^ j := by
        rw [show m + 1 + B = B + (m + 1) by omega, Finset.sum_range_add,
          show (∑ x ∈ Finset.range (m + 1), colCount L' s' sd B (B + x) * 2 ^ (B + x)) = 0 from
            Finset.sum_eq_zero fun x _ ↦ by
              have h0 : colCount L' s' sd B (B + x) = 0 := by
                rw [colCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro p hp; have h1 := List.mem_range.mp hp; have h2 := encBitIdx_le L' p
                simp [show encBitIdx L' p ≠ B + x by omega]
              rw [h0, zero_mul], add_zero]
      rw [h1, h2]

private lemma side_align (ds : List ℕ) :
    (∀ side : ℕ → Bool, (∀ p < (encodeBinaryNatList ds).length / 2,
      (encodeBinaryNatList ds).getD (2 * p) false = true →
      (encodeBinaryNatList ds).getD (2 * (p + 1)) false = true → side p = side (p + 1)) →
      ∃ mask : List Bool, mask.length = ds.length ∧ ∀ p < (encodeBinaryNatList ds).length / 2,
        (encodeBinaryNatList ds).getD (2 * p) false = true → side p = maskToSide ds mask p) ∧
    (∀ mask : List Bool, mask.length = ds.length → ∀ p < (encodeBinaryNatList ds).length / 2,
      (encodeBinaryNatList ds).getD (2 * p) false = true →
      (encodeBinaryNatList ds).getD (2 * (p + 1)) false = true →
      maskToSide ds mask p = maskToSide ds mask (p + 1)) := by
  induction ds with
  | nil => exact ⟨fun _ _ ↦ ⟨[], rfl, fun _ h ↦ by simp at h⟩, fun _ _ _ h ↦ by simp at h⟩
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length; have hlen := (enc_len_props ds).2 d
    refine ⟨fun side hconst ↦ ?_, fun mask hml p hp h1 h2 ↦ ?_⟩
    · obtain ⟨mask, hml, htl⟩ := ih.1 (fun q ↦ side (m + 1 + q)) fun q hq h1 h2 ↦ by
        have h := hconst (m + 1 + q) (by omega)
        rw [(getD_enc_cons d ds q).2.2.2.1, show m + 1 + q + 1 = m + 1 + (q + 1) by omega,
          (getD_enc_cons d ds (q + 1)).2.2.2.1] at h; exact h h1 h2
      have h0 : ∀ p < m, side p = side 0 := fun p hp ↦ by
        induction p with | zero => rfl | succ p ihp =>
          exact (hconst p (by omega) ((getD_enc_cons d ds p).1 (by omega)).1
            ((getD_enc_cons d ds (p + 1)).1 hp).1).symm.trans (ihp (by omega))
      refine ⟨side 0 :: mask, by simp [hml], fun p hp h1 ↦ ?_⟩
      rcases lt_trichotomy p m with hpm | rfl | hmp
      · rw [h0 p hpm]; simp [maskToSide, m, show p < m + 1 by omega]
      · rw [(getD_enc_cons d ds 0).2.1] at h1; cases h1
      · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
        rw [(getD_enc_cons d ds q).2.2.2.1] at h1; simpa [maskToSide, m] using htl q (by omega) h1
    · cases mask with | nil => simp at hml | cons b bs =>
        rcases lt_trichotomy p m with hpm | rfl | hmp
        · simp [maskToSide, m, show p < m + 1 by omega, show p + 1 < m + 1 by omega]
        · rw [(getD_enc_cons d ds 0).2.1] at h1; cases h1
        · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
          rw [(getD_enc_cons d ds q).2.2.2.1] at h1
          rw [show m + 1 + q + 1 = m + 1 + (q + 1) by omega,
            (getD_enc_cons d ds (q + 1)).2.2.2.1] at h2
          simpa [maskToSide, m, show m + 1 + q + 1 = m + 1 + (q + 1) by omega] using
            ih.2 bs (by simpa using hml) q (by omega) h1 h2

private def carryRec (c : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | j + 1 => (carryRec c j + c j) / 2

private lemma sum_col_eq_bits_add_carry (c k : ℕ → ℕ) (B : ℕ) (hk0 : k 0 = 0)
    (hstep : ∀ j < B, k (j + 1) = (k j + c j) / 2) :
    ∀ m ≤ B, (∑ j ∈ Finset.range m, c j * 2 ^ j) =
      (∑ j ∈ Finset.range m, ((k j + c j) % 2) * 2 ^ j) + k m * 2 ^ m := by
  intro m; induction m with | zero => intro _; simp [hk0] | succ m ih =>
    intro hm; rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), hstep m (by omega),
      pow_succ']
    have hdm : 2 * ((k m + c m) / 2) + (k m + c m) % 2 = k m + c m := Nat.div_add_mod _ 2
    have hpow : (k m + c m) * 2 ^ m =
        ((k m + c m) % 2) * 2 ^ m + ((k m + c m) / 2) * (2 * 2 ^ m) := by
      calc (k m + c m) * 2 ^ m = (2 * ((k m + c m) / 2) + (k m + c m) % 2) * 2 ^ m := by rw [hdm]
        _ = ((k m + c m) % 2) * 2 ^ m + ((k m + c m) / 2) * (2 * 2 ^ m) := by ring
    linarith

private lemma bits_carry_eq_of_sum_eq (b₁ b₂ : ℕ → ℕ) :
    ∀ m k₁ k₂, (∀ j < m, b₁ j < 2 ∧ b₂ j < 2) →
      (∑ j ∈ Finset.range m, b₁ j * 2 ^ j) + k₁ * 2 ^ m =
      (∑ j ∈ Finset.range m, b₂ j * 2 ^ j) + k₂ * 2 ^ m → (∀ j < m, b₁ j = b₂ j) ∧ k₁ = k₂ := by
  intro m; induction m with | zero => intro k₁ k₂ _ h; simpa using h | succ m ih =>
    intro k₁ k₂ hlt h; simp only [Finset.sum_range_succ, pow_succ'] at h
    obtain ⟨hp, ht⟩ := ih (b₁ m + 2 * k₁) (b₂ m + 2 * k₂) (fun j hj ↦ hlt j (by omega))
      (by linarith)
    have hm := hlt m (Nat.lt_succ_self m)
    exact ⟨fun j hj ↦ if hjm : j < m then hp j hjm else by rw [show j = m by omega]; omega,
      by omega⟩

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pmod2 [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % 2) :=
  (psub hf (pmul (pconst 2) (pdiv hf (pconst 2)))).of_eq fun x ↦ by omega

private lemma hL0_bin :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma hB0_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNatList ds).length / 2) :=
  pdiv (hL0_bin.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
end PolyTimeHelpers

/-- `partitionLanguage` belongs to `InNP encodeBinaryNatList` (unconditionally). -/
theorem partitionLanguage_inNP : InNP encodeBinaryNatList partitionLanguage := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p : List ℕ × List Bool ↦ (encodeBinaryNatList p.1).length / 2) := pfst.comp hB0_bin
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (List ℕ × List Bool) × ℕ ↦ encodeBinaryNatList q.1.1) :=
    (pfst.comp pfst).comp hL0_bin
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ encodeBinaryNatList r.1.1.1) := pfst.comp hL1
  have hW1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hW2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.2) := pfst.comp hW1
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hp2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  let uVal (w : List Bool) (B slot j : ℕ) : ℕ :=
    ((List.range B).filter fun r ↦ w.getD (B + (slot * (B + 1) + j) * B + r) false).length
  let uP (slot : ℕ) : ComputableInPolyTime enc1 unaryUnit (fun q : (List ℕ × List Bool) × ℕ ↦
      uVal q.1.2 ((encodeBinaryNatList q.1.1).length / 2) slot q.2) :=
    (pfst.comp hB).count_lt (pgetD hW2 (padd (padd ((pfst.comp pfst).comp hB)
      (pmul (padd (pmul (pconst slot) (padd ((pfst.comp pfst).comp hB) (pconst 1)))
        (pfst.comp psnd)) ((pfst.comp pfst).comp hB))) psnd))
  let uAt0 (slot : ℕ) := ((computableInPolyTime_id enc).prodMk (pconst 0)).comp (uP slot)
  let uSucc (slot : ℕ) := (pfst.prodMk (padd psnd (pconst 1))).comp (uP slot)
  have hSide := hB.forall_lt ((((pgetD hL1 (pmul (pconst 2) psnd)).and
    (pgetD hL1 (pmul (pconst 2) (padd psnd (pconst 1))))).not).or
    ((pgetD hW1 psnd).beq_bool (pgetD hW1 (padd psnd (pconst 1)))))
  have hIdxChk := (peq (uAt0 2) (pconst 0)).and (hB.forall_lt (peq (uSucc 2)
    (ComputableInPolyTime.ite (pgetD hL1 (pmul (pconst 2) psnd))
      (padd (uP 2) (pconst 1)) (pconst 0))))
  have hBase := ((pgetD hL2 (pmul (pconst 2) hp2)).and
    (peq (((pfst.comp pfst).prodMk hp2).comp (uP 2)) hj2)).and
    (pgetD hL2 (padd (pmul (pconst 2) hp2) (pconst 1)))
  have hCT := (pfst.comp hB).count_lt (hBase.and (pgetD hW2 hp2))
  have hCF := (pfst.comp hB).count_lt (hBase.and (pgetD hW2 hp2).not)
  have hBdry := ((peq (uAt0 0) (pconst 0)).and (peq (uAt0 1) (pconst 0))).and
    (peq (((computableInPolyTime_id enc).prodMk hB).comp (uP 0))
      (((computableInPolyTime_id enc).prodMk hB).comp (uP 1)))
  have hStep := hB.forall_lt (((peq (uSucc 0) (pdiv (padd (uP 0) hCT) (pconst 2))).and
    (peq (uSucc 1) (pdiv (padd (uP 1) hCF) (pconst 2)))).and
    (peq (pmod2 (padd (uP 0) hCT)) (pmod2 (padd (uP 1) hCF))))
  refine inNP_iff.mpr ⟨Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ 2, _,
    ((hSide.and hIdxChk).and hBdry).and hStep, fun ds ↦ ?_⟩
  set B := (encodeBinaryNatList ds).length / 2
  have hcol_u : ∀ (w : List Bool) (sd : Bool) (j : ℕ),
      (∀ p < B, uVal w B 2 p = encBitIdx (encodeBinaryNatList ds) p) →
      ((List.range B).filter fun p ↦ (encodeBinaryNatList ds).getD (2 * p) false &&
        decide (uVal w B 2 p = j) && (encodeBinaryNatList ds).getD (2 * p + 1) false &&
        if sd then w.getD p false else !w.getD p false).length =
      colCount (encodeBinaryNatList ds) (fun p ↦ w.getD p false) sd B j := fun w sd j hu ↦ by
    simp only [colCount]; congr 1; refine List.filter_congr fun p hp ↦ ?_
    rw [hu p (List.mem_range.mp hp)]; cases sd <;> cases w.getD p false <;> simp
  refine ⟨fun hmem ↦ ?_, fun ⟨w, _, hVw⟩ ↦ ?_⟩
  · obtain ⟨mask, hml, hmeq⟩ := (mem_partitionLanguage_iff ds).mp hmem
    let side := maskToSide ds mask
    let cT := colCount (encodeBinaryNatList ds) side true B
    let cF := colCount (encodeBinaryNatList ds) side false B
    let kT := carryRec cT; let kF := carryRec cF; let bIdx := encBitIdx (encodeBinaryNatList ds)
    let tab (t : ℕ) := if t < B + 1 then kT t else if t < 2 * (B + 1) then kF (t - (B + 1))
      else bIdx (t - 2 * (B + 1))
    have hcle : ∀ c : ℕ → ℕ, (∀ j, c j ≤ B) → ∀ j, carryRec c j ≤ B := fun c hc j ↦ by
      induction j with | zero => exact Nat.zero_le B | succ j ih =>
        rw [carryRec]; have := hc j; omega
    have htab_le : ∀ t < 3 * (B + 1), tab t ≤ B := fun t ht ↦ by
      have hkT := hcle cT fun j ↦ by
        simpa [cT, colCount] using List.length_filter_le _ (List.range B)
      have hkF := hcle cF fun j ↦ by
        simpa [cF, colCount] using List.length_filter_le _ (List.range B)
      dsimp only [tab]; split_ifs; exacts [hkT _, hkF _, (encBitIdx_le _ _).trans (by omega)]
    let w : List Bool := (List.range B).map side ++
      (List.range (3 * (B + 1) * B)).map fun idx ↦ decide (idx % B < tab (idx / B))
    have hw_side : ∀ p < B, w.getD p false = side p := fun p hp ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hp]),
        List.getElem?_map, List.getElem?_eq_getElem (by simpa using hp)]; simp
    have hcnt : ∀ n v, v ≤ n → ((List.range n).filter fun r ↦ decide (r < v)).length = v := by
      intro n; induction n with | zero => intro v hv; simp [show v = 0 by omega] | succ n ihn =>
        intro v hv; rw [List.range_succ, List.filter_append, List.length_append]
        by_cases hvn : v = n + 1
        · subst hvn; rw [List.filter_eq_self.mpr fun r hr ↦
            decide_eq_true (by have := List.mem_range.mp hr; omega)]; simp
        · simp [ihn v (by omega), show ¬ n < v by omega]
    have hw_u : ∀ slot < 3, ∀ j ≤ B, uVal w B slot j = tab (slot * (B + 1) + j) := by
      intro slot hsl j hj; simp only [uVal]
      have ht : slot * (B + 1) + j < 3 * (B + 1) := by
        rcases (by omega : slot = 0 ∨ slot = 1 ∨ slot = 2) with rfl | rfl | rfl <;> omega
      rw [List.filter_congr (q := fun r ↦ decide (r < tab (slot * (B + 1) + j))) fun r hr ↦ by
        have hrB := List.mem_range.mp hr
        have hlt : (slot * (B + 1) + j) * B + r < 3 * (B + 1) * B := by nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range,
          show B + (slot * (B + 1) + j) * B + r - B = (slot * (B + 1) + j) * B + r by omega,
          List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt),
          List.getElem_range, Option.map_some, Option.getD_some,
          show ((slot * (B + 1) + j) * B + r) / B = slot * (B + 1) + j by
            rw [mul_comm _ B, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrB, add_zero],
          show ((slot * (B + 1) + j) * B + r) % B = r by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrB]],
        hcnt B _ (htab_le _ ht)]
    have hu0 : ∀ j ≤ B, uVal w B 0 j = kT j := fun j hj ↦ by
      rw [hw_u 0 (by decide) j hj]; simp [tab, show j < B + 1 by omega]
    have hu1 : ∀ j ≤ B, uVal w B 1 j = kF j := fun j hj ↦ by
      rw [hw_u 1 (by decide) j hj]; simp [tab, show ¬ B + 1 + j < B + 1 by omega,
        show B + 1 + j < 2 * (B + 1) by omega]
    have hu2 : ∀ j ≤ B, uVal w B 2 j = bIdx j := fun j hj ↦ by
      rw [hw_u 2 (by decide) j hj]; simp [tab, show ¬ 2 * (B + 1) + j < B + 1 by omega,
        show ¬ 2 * (B + 1) + j < 2 * (B + 1) by omega]
    have hcol_eq : ∀ sd j, colCount (encodeBinaryNatList ds) (fun p ↦ w.getD p false) sd B j =
        colCount (encodeBinaryNatList ds) side sd B j := fun sd j ↦ by
      simp only [colCount]; congr 1
      exact List.filter_congr fun p hp ↦ by rw [hw_side p (List.mem_range.mp hp)]
    obtain ⟨hbits_eq, hkB_eq⟩ := bits_carry_eq_of_sum_eq (fun j ↦ (kT j + cT j) % 2)
      (fun j ↦ (kF j + cF j) % 2) B (kT B) (kF B)
      (fun j _ ↦ ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩)
      (by rw [← sum_col_eq_bits_add_carry cT kT B rfl (fun _ _ ↦ rfl) B le_rfl,
        ← sum_col_eq_bits_add_carry cF kF B rfl (fun _ _ ↦ rfl) B le_rfl,
        colCount_maskToSide ds mask hml true, colCount_maskToSide ds mask hml false, hmeq])
    refine ⟨w, ?_, ?_⟩
    · have hB_le : 2 * B ≤ (encodeBinaryNatList ds).length := Nat.mul_div_le _ 2
      simp only [w, List.length_append, List.length_map, List.length_range, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]; nlinarith
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
        Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Function.comp_apply, id_eq]
      refine ⟨⟨⟨fun p hp ↦ ?_, ⟨hu2 0 (Nat.zero_le B), fun p hp ↦ by
        rw [hu2 (p + 1) (by omega), hu2 p (by omega)]; rfl⟩⟩,
        ⟨⟨hu0 0 (Nat.zero_le B), hu1 0 (Nat.zero_le B)⟩,
          by rw [hu0 B le_rfl, hu1 B le_rfl, hkB_eq]⟩⟩, fun j hj ↦ ?_⟩
      · by_cases h12 : (encodeBinaryNatList ds).getD (2 * p) false = true ∧
            (encodeBinaryNatList ds).getD (2 * (p + 1)) false = true
        · by_cases hp1 : p + 1 < B
          · right; rw [hw_side p hp, hw_side (p + 1) hp1]
            exact (side_align ds).2 mask hml p hp h12.1 h12.2
          · have hev := (enc_len_props ds).1
            have hfalse : (encodeBinaryNatList ds).getD (2 * (p + 1)) false = false := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by omega : (encodeBinaryNatList ds).length ≤ 2 * (p + 1))]
              rfl
            rw [hfalse] at h12; exact absurd h12.2 (by decide)
        · left; cases h1 : (encodeBinaryNatList ds).getD (2 * p) false <;>
            cases h2 : (encodeBinaryNatList ds).getD (2 * (p + 1)) false <;> simp_all
      · have hT := (hcol_u w true j fun p hp ↦ hu2 p (by omega)).trans (hcol_eq true j)
        have hF := (hcol_u w false j fun p hp ↦ hu2 p (by omega)).trans (hcol_eq false j)
        simp only [↓reduceIte, Bool.false_eq_true] at hT hF
        rw [hT, hF, hu0 (j + 1) (by omega), hu0 j (by omega), hu1 (j + 1) (by omega),
          hu1 j (by omega)]
        exact ⟨⟨rfl, rfl⟩, hbits_eq j hj⟩
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Function.comp_apply, id_eq] at hVw
    obtain ⟨⟨⟨hS, ⟨hu0, hustep⟩⟩, ⟨⟨hkT0, hkF0⟩, hkB⟩⟩, hSt⟩ := hVw
    let side : ℕ → Bool := fun p ↦ w.getD p false
    have hu2 : ∀ p < B, uVal w B 2 p = encBitIdx (encodeBinaryNatList ds) p := fun p hp ↦ by
      induction p with | zero => exact hu0 | succ p ih =>
        rw [hustep p (by omega), ih (by omega), encBitIdx]
    obtain ⟨mask, hml, halign⟩ := (side_align ds).1 side fun p hp h1 h2 ↦ by
      rcases hS p hp with h | h
      · rw [h1, h2] at h; cases h
      · exact h
    have hcol_eq : ∀ sd j, colCount (encodeBinaryNatList ds) side sd B j =
        colCount (encodeBinaryNatList ds) (maskToSide ds mask) sd B j := fun sd j ↦ by
      simp only [colCount]; congr 1; refine List.filter_congr fun p hp ↦ ?_
      by_cases hd : (encodeBinaryNatList ds).getD (2 * p) false = true
      · rw [halign p (List.mem_range.mp hp) hd]
      · simp only [Bool.eq_false_iff.mpr hd, Bool.false_and]
    have hSt' : ∀ j < B, (uVal w B 0 (j + 1) = (uVal w B 0 j +
          colCount (encodeBinaryNatList ds) side true B j) / 2 ∧
        uVal w B 1 (j + 1) = (uVal w B 1 j +
          colCount (encodeBinaryNatList ds) side false B j) / 2) ∧
        (uVal w B 0 j + colCount (encodeBinaryNatList ds) side true B j) % 2 =
        (uVal w B 1 j + colCount (encodeBinaryNatList ds) side false B j) % 2 := fun j hj ↦ by
      have hT := hcol_u w true j hu2; have hF := hcol_u w false j hu2
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      have h := hSt j hj; rw [hT, hF] at h; exact h
    have heq : (∑ j ∈ Finset.range B, colCount (encodeBinaryNatList ds) side true B j * 2 ^ j) =
        ∑ j ∈ Finset.range B, colCount (encodeBinaryNatList ds) side false B j * 2 ^ j := by
      rw [sum_col_eq_bits_add_carry _ (uVal w B 0) B hkT0 (fun j hj ↦ (hSt' j hj).1.1) B le_rfl,
        sum_col_eq_bits_add_carry _ (uVal w B 1) B hkF0 (fun j hj ↦ (hSt' j hj).1.2) B le_rfl, hkB]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [(hSt' j (Finset.mem_range.mp hj)).2]
    simp_rw [hcol_eq] at heq
    rw [colCount_maskToSide ds mask hml true, colCount_maskToSide ds mask hml false] at heq
    exact ⟨mask, hml, heq⟩

private lemma mem_partitionLanguage_filter_pos_iff (ds : List ℕ) :
    ds.filter (fun d ↦ decide (0 < d)) ∈ partitionLanguage ↔ ds ∈ partitionLanguage := by
  have h12 : ∀ l : List ℕ, (∀ m, m.length = l.length → ∃ m', m'.length =
        (l.filter fun d ↦ decide (0 < d)).length ∧
        maskedSum (l.filter fun d ↦ decide (0 < d)) m' true = maskedSum l m true ∧
        maskedSum (l.filter fun d ↦ decide (0 < d)) m' false = maskedSum l m false) ∧
      (∀ m', m'.length = (l.filter fun d ↦ decide (0 < d)).length → ∃ m, m.length = l.length ∧
        maskedSum l m true = maskedSum (l.filter fun d ↦ decide (0 < d)) m' true ∧
        maskedSum l m false = maskedSum (l.filter fun d ↦ decide (0 < d)) m' false) := by
    intro l; induction l with
    | nil => exact ⟨fun _ _ ↦ ⟨[], rfl, rfl, rfl⟩, fun _ _ ↦ ⟨[], rfl, rfl, rfl⟩⟩
    | cons d ds ih =>
      refine ⟨fun m hm ↦ ?_, fun m' hm' ↦ ?_⟩
      · cases m with | nil => simp at hm | cons b bs =>
          obtain ⟨m', hm', hT, hF⟩ := ih.1 bs (by simpa using hm)
          by_cases hd : 0 < d
          · exact ⟨b :: m', by simp [hd, hm'], by simp [hd, hT], by simp [hd, hF]⟩
          · obtain rfl : d = 0 := by omega
            exact ⟨m', by simp [hm'], by simp [hT], by simp [hF]⟩
      · by_cases hd : 0 < d
        · simp only [List.filter_cons, hd, decide_true, ↓reduceIte] at hm' ⊢
          cases m' with | nil => simp at hm' | cons b bs =>
            obtain ⟨m, hm, hT, hF⟩ := ih.2 bs (by simpa using hm')
            exact ⟨b :: m, by simp [hm], by simp [hT], by simp [hF]⟩
        · obtain rfl : d = 0 := by omega
          simp only [List.filter_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hm' ⊢
          obtain ⟨m, hm, hT, hF⟩ := ih.2 m' hm'
          exact ⟨false :: m, by simp [hm], by simp [hT], by simp [hF]⟩
  exact ⟨fun ⟨m', hm', heq⟩ ↦ let ⟨m, hm, hT, hF⟩ := (h12 ds).2 m' hm'; ⟨m, hm, by omega⟩,
    fun ⟨m, hm, heq⟩ ↦ let ⟨m', hm', hT, hF⟩ := (h12 ds).1 m hm; ⟨m', hm', by omega⟩⟩

private lemma computableInPolyTime_len_bin :
    ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ds ↦ ds.length) := by
  refine (hB0_bin.count_lt (pgetD (pfst.comp hL0_bin) (pmul (pconst 2) psnd)).not).of_eq fun ds ↦ ?_
  change ((List.range ((encodeBinaryNatList ds).length / 2)).filter fun p ↦
    !((encodeBinaryNatList ds).getD (2 * p) false)).length = ds.length
  induction ds with | nil => simp | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (p : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * p) false)
    have h1 : ((List.range m).filter f).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp; dsimp only [f]; rw [((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).1]; simp
    have h2 : ([m].filter f).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1,
        Bool.not_false]; rfl
    have h3 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        f).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by
        dsimp only [Function.comp_def, f]; rw [(getD_enc_cons d ds q).2.2.2.1]
    change ((List.range ((encodeBinaryNatList (d :: ds)).length / 2)).filter f).length = _
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, h1, h2, h3]
    simp only [List.length_cons]; omega

private def keepPair (L : List Bool) (p : ℕ) : List Bool :=
  if L.getD (2 * p) false || (decide (0 < p) && L.getD (2 * (p - 1)) false) then
    [L.getD (2 * p) false, L.getD (2 * p + 1) false] else []

private lemma computableInPolyTime_filterPos_bin :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ ds.filter fun d ↦ decide (0 < d)) := by
  have hkeep := (pgetD (pfst.comp hL0_bin) (pmul (pconst 2) psnd)).or
    ((((pconst 0).prodMk psnd).comp computableInPolyTime_lt_unary).and
      (pgetD (pfst.comp hL0_bin) (pmul (pconst 2) (psub psnd (pconst 1)))))
  have hpair := ((pgetD (pfst.comp hL0_bin) (pmul (pconst 2) psnd)).prodMk
    (((pgetD (pfst.comp hL0_bin) (padd (pmul (pconst 2) psnd) (pconst 1))).prodMk
      (pconst [])).comp computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hpoly := hB0_bin.build_flatMap_bool (ComputableInPolyTime.ite hkeep hpair (pconst []))
  have heq : ∀ ds, encodeBinaryNatList (ds.filter fun d ↦ decide (0 < d)) =
      (List.range ((encodeBinaryNatList ds).length / 2)).flatMap
        (keepPair (encodeBinaryNatList ds)) := fun ds ↦ by
    induction ds with | nil => simp | cons d ds ih =>
      let m := (encodeBinaryNat d).length
      rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ,
        List.flatMap_append, List.flatMap_append,
        show ((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).flatMap
            (keepPair (encodeBinaryNatList (d :: ds))) =
            encodeBinaryNatList (ds.filter fun x ↦ decide (0 < x)) by
          rw [ih, List.flatMap_map]; refine List.flatMap_congr fun q _ ↦ ?_
          dsimp only [Function.comp_def, keepPair]
          rw [(getD_enc_cons d ds q).2.2.2.1, (getD_enc_cons d ds q).2.2.2.2]
          cases q with
          | zero => rw [Nat.add_zero, Nat.add_sub_cancel, (getD_enc_cons d ds 0).2.1]; simp
          | succ q' => rw [show m + 1 + (q' + 1) - 1 = m + 1 + q' by omega,
              show q' + 1 - 1 = q' by omega, (getD_enc_cons d ds q').2.2.2.1]; simp]
      by_cases hd : 0 < d
      · have hmpos : 0 < m := by
          by_contra h0; have := encodeBinaryNat_injective ((List.length_eq_zero_iff.mp
            (by omega : (encodeBinaryNat d).length = 0)).trans encodeBinaryNat_zero.symm); omega
        have h1 : (List.range m).flatMap (keepPair (encodeBinaryNatList (d :: ds))) =
            (encodeBinaryNat d).flatMap fun b ↦ [true, b] := by
          have hrb : encodeBinaryNat d =
              (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
            List.ext_getElem (by simp [m]) fun p hp _ ↦ by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
          conv_rhs => rw [hrb, List.flatMap_map]
          refine List.flatMap_congr fun p hp ↦ ?_; dsimp only [Function.comp_def, keepPair]
          rw [((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).1,
            ((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).2]; rfl
        have h2 : [m].flatMap (keepPair (encodeBinaryNatList (d :: ds))) = [false, false] := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, keepPair]
          rw [(getD_enc_cons d ds 0).2.1, (getD_enc_cons d ds 0).2.2.1,
            ((getD_enc_cons d ds (m - 1)).1 (by omega)).1, decide_eq_true hmpos]; rfl
        rw [List.filter_cons, ite_eq_left (decide_eq_true hd), encodeBinaryNatList_cons, h1, h2,
          List.append_assoc]
      · obtain rfl : d = 0 := by omega
        have hm0 : m = 0 := by simp [m]
        rw [List.filter_cons, ite_eq_right (by simp), hm0, List.range_zero, List.flatMap_nil,
          List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        unfold keepPair; rw [Nat.mul_zero,
          show (encodeBinaryNatList (0 :: ds)).getD 0 false = false from
            (getD_enc_cons 0 ds 0).2.1]; rfl
  rcases computableInPolyTime_iff.mp hpoly with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun ds ↦ by have hout := M.outputsFun ds; rwa [← (heq ds).symm] }⟩

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `partitionLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_partition :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinaryNatList
      posPartitionLanguage partitionLanguage := by
  have hpos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (∀ d ∈ ds, 1 ≤ d)) :=
    (peq (computableInPolyTime_filterPos_bin.comp computableInPolyTime_len_bin)
      computableInPolyTime_len_bin).of_eq fun ds ↦ Bool.eq_iff_iff.mpr (by
      simp only [Function.comp_apply, decide_eq_true_eq, List.length_filter_eq_length_iff]
      exact ⟨fun h d hd ↦ by have := h d hd; omega, fun h d hd ↦ by have := h d hd; omega⟩)
  let f : List ℕ → List ℕ := fun ds ↦
    if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) then ds else [1]
  refine polyTimeManyOneReducible_iff.mpr ⟨f, ComputableInPolyTime.ite
      ((((pconst 2).prodMk computableInPolyTime_len_bin).comp computableInPolyTime_le_unary).and
        hpos) (computableInPolyTime_id encodeBinaryNatList) (pconst [1]), fun ds ↦ ?_⟩
  simp only [f, mem_posPartitionLanguage_iff]; by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hv.1, decide_eq_true hv.2⟩)]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hv.1, hv.2, h⟩⟩
  · have hbf : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hv (by simpa using ht)
    rw [ite_eq_right (by rw [hbf]; decide)]
    refine ⟨fun h ↦ (hv ⟨h.1, h.2.1⟩).elim, fun ⟨mask, hml, hmeq⟩ ↦ ?_⟩
    cases mask with | nil => simp at hml | cons b bs =>
      cases bs with | cons _ _ => simp at hml | nil => cases b <;> simp at hmeq

/-- Polynomial-time many-one reduction from `partitionLanguage` to `posPartitionLanguage`. -/
theorem polyTimeManyOneReducible_partition_posPartition :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinaryNatList
      partitionLanguage posPartitionLanguage := by
  have hnzLen := computableInPolyTime_filterPos_bin.comp computableInPolyTime_len_bin
  let g : List ℕ → List ℕ := fun ds ↦
    let ds' := ds.filter fun d ↦ decide (0 < d)
    if decide (ds'.length = 0) then [1, 1] else if decide (ds'.length = 1) then [1, 2] else ds'
  refine polyTimeManyOneReducible_iff.mpr ⟨g,
    ComputableInPolyTime.ite (peq hnzLen (pconst 0)) (pconst [1, 1])
      (ComputableInPolyTime.ite (peq hnzLen (pconst 1)) (pconst [1, 2])
        computableInPolyTime_filterPos_bin), fun ds ↦ ?_⟩
  set ds' := ds.filter fun d ↦ decide (0 < d)
  have hfilt : ds' ∈ partitionLanguage ↔ ds ∈ partitionLanguage :=
    mem_partitionLanguage_filter_pos_iff ds
  by_cases h0 : ds'.length = 0
  · rw [show g ds = [1, 1] by dsimp only [g]; rw [ite_eq_left (decide_eq_true h0)],
      mem_posPartitionLanguage_iff]
    exact ⟨fun _ ↦ ⟨by decide, fun d hd ↦ by simp at hd; omega, ⟨[true, false], rfl, rfl⟩⟩,
      fun _ ↦ hfilt.mp (by rw [List.eq_nil_of_length_eq_zero h0]; exact ⟨[], rfl, rfl⟩)⟩
  · by_cases h1 : ds'.length = 1
    · rw [show g ds = [1, 2] by dsimp only [g]; rw [ite_eq_right
        (by rw [decide_eq_false h0]; decide), ite_eq_left (decide_eq_true h1)],
        mem_posPartitionLanguage_iff]
      have hnot : ds ∉ partitionLanguage := fun h ↦ by
        obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h1
        have hdp : 0 < d := by simpa [ds'] using (List.mem_filter.mp (by rw [hd]; simp : d ∈ ds')).2
        have hmem' : [d] ∈ partitionLanguage := hd ▸ hfilt.mpr h
        obtain ⟨mask, hml, hmeq⟩ := hmem'
        cases mask with | nil => simp at hml | cons b bs =>
          cases bs with | cons _ _ => simp at hml | nil => cases b <;> simp at hmeq <;> omega
      refine ⟨fun h ↦ (hnot h).elim, fun ⟨_, _, ⟨mask, hml, hmeq⟩⟩ ↦ ?_⟩
      cases mask with | nil => simp at hml | cons b₁ bs =>
        cases bs with | nil => simp at hml | cons b₂ cs =>
          cases cs with | cons _ _ => simp at hml | nil => cases b₁ <;> cases b₂ <;> simp at hmeq
    · rw [show g ds = ds' by dsimp only [g]; rw [ite_eq_right (by rw [decide_eq_false h0]; decide),
        ite_eq_right (by rw [decide_eq_false h1]; decide)], mem_posPartitionLanguage_iff, ← hfilt]
      exact ⟨fun h ↦ ⟨by omega, fun d hd ↦ by
        have := (List.mem_filter.mp hd).2; simp only [decide_eq_true_eq] at this; omega, h⟩,
        fun h ↦ h.2.2⟩

/-- `posPartitionLanguage` belongs to `InNP encodeBinaryNatList`. -/
theorem posPartitionLanguage_inNP : InNP encodeBinaryNatList posPartitionLanguage :=
  InNP.of_manyOneReducible polyTimeManyOneReducible_posPartition_partition partitionLanguage_inNP

theorem isNPHard_posPartition_iff :
    IsNPHard encodeBinaryNatList posPartitionLanguage ↔
      IsNPHard encodeBinaryNatList partitionLanguage :=
  ⟨fun h ↦ h.of_manyOneReducible polyTimeManyOneReducible_posPartition_partition,
   fun h ↦ h.of_manyOneReducible polyTimeManyOneReducible_partition_posPartition⟩

theorem isNPComplete_posPartition_iff :
    IsNPComplete encodeBinaryNatList posPartitionLanguage ↔
      IsNPComplete encodeBinaryNatList partitionLanguage := by
  simp only [isNPComplete_iff, posPartitionLanguage_inNP, partitionLanguage_inNP, true_and]
  exact isNPHard_posPartition_iff

/-! ### Section 4: Nontrivial Concrete Witnesses -/
/-- Witness `[4, 3, 3]`: `Val = 4`, `Imb = 2`, `∉ partitionLanguage`, verified by DP. -/
theorem partition_witness_433 :
    Finset.twoWayPartitionValNat (fun i : Fin 3 ↦ ([4, 3, 3] : List ℕ)[i]) = 4 ∧
    Finset.twoWayPartitionImbNat (fun i : Fin 3 ↦ ([4, 3, 3] : List ℕ)[i]) = 2 ∧
    ([4, 3, 3] : List ℕ) ∉ partitionLanguage ∧
    (twoWayPartitionDP [4, 3, 3]).1 = 4 ∧ (twoWayPartitionDP [4, 3, 3]).2.2.2 = 6 := by
  have himb : Finset.twoWayPartitionImbNat (fun i : Fin 3 ↦ ([4, 3, 3] : List ℕ)[i]) = 2 := by
    decide
  refine ⟨by decide, himb, fun h ↦ ?_,
    (twoWayPartitionDP_spec [4, 3, 3]).2.1.trans (by decide), rfl⟩
  rw [mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero, ← Finset.natCast_twoWayPartitionImbNat]
    at h
  have h0 : Finset.twoWayPartitionImbNat (fun i : Fin 3 ↦ ([4, 3, 3] : List ℕ)[i]) = 0 := by
    exact_mod_cast h
  omega

/-- Witness `[5, 5, 2, 2]`: `Val = 7`, `Imb = 0`, `∈ posPartitionLanguage`, verified by DP. -/
theorem partition_witness_5522 :
    Finset.twoWayPartitionValNat (fun i : Fin 4 ↦ ([5, 5, 2, 2] : List ℕ)[i]) = 7 ∧
    Finset.twoWayPartitionImbNat (fun i : Fin 4 ↦ ([5, 5, 2, 2] : List ℕ)[i]) = 0 ∧
    ([5, 5, 2, 2] : List ℕ) ∈ posPartitionLanguage ∧
    (twoWayPartitionDP [5, 5, 2, 2]).1 = 7 ∧ (twoWayPartitionDP [5, 5, 2, 2]).2.2.2 = 8 :=
  ⟨by decide, by decide, ⟨by decide, fun d hd ↦ by simp at hd; omega,
    ⟨[true, false, true, false], rfl, rfl⟩⟩,
    (twoWayPartitionDP_spec [5, 5, 2, 2]).2.1.trans (by decide), rfl⟩

end Computability
