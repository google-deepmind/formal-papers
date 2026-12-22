module

public import PaperLib.Geometry.SymplecticFloer.ComplexCalculus

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences

/-! Fourier modes, Sobolev norms, and `H^1` compactness for 1-periodic loops. -/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

section HHalfL4

private lemma sum_inv_mul_sub_le_two (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ≤ 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsplit : ∀ k ∈ Finset.Ico 1 m,
      (1 : ℝ) / ((k : ℝ) * ((m : ℝ) - (k : ℝ))) =
        (1 / (m : ℝ)) * (1 / (k : ℝ) + 1 / ((m : ℝ) - (k : ℝ))) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk.2
      linarith
    field_simp [hm_pos.ne', hk_pos.ne', hmk_pos.ne']
    ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  have hle : ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ) + 1 / ((m : ℝ) - (k : ℝ))) ≤ 2 * (m : ℝ) := by
    calc
      ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ) + 1 / ((m : ℝ) - (k : ℝ)))
        ≤ ∑ k ∈ Finset.Ico 1 m, ((1 : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
          have hmk1 : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
            have : k + 1 ≤ m := hk.2
            have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
            linarith
          exact add_le_add (div_le_one_of_le₀ hk1 (by linarith))
            (div_le_one_of_le₀ hmk1 (by linarith))
      _ = ((Finset.Ico 1 m).card : ℝ) * 2 := by simp; ring
      _ ≤ (m : ℝ) * 2 := by
          have hcard : (Finset.Ico 1 m).card ≤ m := by
            rw [Nat.card_Ico]
            exact Nat.sub_le m 1
          have : ((Finset.Ico 1 m).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
          linarith
      _ = 2 * (m : ℝ) := by ring
  calc
    (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ) + 1 / ((m : ℝ) - (k : ℝ)))
      ≤ (1 / (m : ℝ)) * (2 * (m : ℝ)) := by gcongr
    _ = 2 := by field_simp [hm_pos.ne']

private lemma integral_norm_sq_mul_pos_trigPoly (N : ℕ) (a b : Fin N → ℂ) :
    ∫ t in (0 : ℝ)..1,
      ‖(∑ k : Fin N, fourierExp (k.val + 1 : ℤ) t * a k) *
        (∑ l : Fin N, fourierExp (l.val + 1 : ℤ) t * b l)‖ ^ 2 ≤
      2 * (∑ k : Fin N, ((k.val : ℝ) + 1) * ‖a k‖ ^ 2) *
        (∑ l : Fin N, ((l.val : ℝ) + 1) * ‖b l‖ ^ 2) := by
  let S : Finset ℤ := Finset.Icc 2 (2 * (N : ℤ))
  let A : ℕ → ℂ := fun k ↦ if h : 1 ≤ k ∧ k ≤ N then a ⟨k - 1, by omega⟩ else 0
  let B : ℕ → ℂ := fun l ↦ if h : 1 ≤ l ∧ l ≤ N then b ⟨l - 1, by omega⟩ else 0
  let d : ℤ → ℂ := fun m ↦
    if 2 ≤ m then ∑ k ∈ Finset.Ico 1 m.toNat, A k * B (m.toNat - k) else 0
  have hprod : ∀ t : ℝ,
      (∑ k : Fin N, fourierExp (k.val + 1 : ℤ) t * a k) *
        (∑ l : Fin N, fourierExp (l.val + 1 : ℤ) t * b l) =
        ∑ m ∈ S, fourierExp m t * d m := by
    intro t
    have hA : ∑ k : Fin N, fourierExp (k.val + 1 : ℤ) t * a k =
        ∑ k ∈ Finset.Icc 1 N, fourierExp (k : ℤ) t * A k := by
      refine Finset.sum_bij (fun (k : Fin N) _ ↦ k.val + 1) ?_ ?_ ?_ ?_
      · intro k _; simp [Nat.succ_le_of_lt k.isLt]
      · intro k₁ _ k₂ _ h; ext; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro k _
        have h1 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N := ⟨by omega, k.isLt⟩
        simp [A, h1]
    have hB : ∑ l : Fin N, fourierExp (l.val + 1 : ℤ) t * b l =
        ∑ l ∈ Finset.Icc 1 N, fourierExp (l : ℤ) t * B l := by
      refine Finset.sum_bij (fun (l : Fin N) _ ↦ l.val + 1) ?_ ?_ ?_ ?_
      · intro l _; simp [Nat.succ_le_of_lt l.isLt]
      · intro l₁ _ l₂ _ h; ext; omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact ⟨⟨l - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro l _
        have h1 : 1 ≤ l.val + 1 ∧ l.val + 1 ≤ N := ⟨by omega, l.isLt⟩
        simp [B, h1]
    rw [hA, hB, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℤ))
      (t := S) (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
        omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    simp only [d, hm2, ↓reduceIte, Finset.mul_sum]
    have hsum_eq :
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ ((p.1 + p.2 : ℕ) : ℤ) = m),
          fourierExp (p.1 : ℤ) t * A p.1 * (fourierExp (p.2 : ℤ) t * B p.2) =
        ∑ k ∈ Finset.Ico 1 m.toNat,
          fourierExp m t * (A k * B (m.toNat - k)) := by
      let U : Finset ℕ := (Finset.Ico 1 m.toNat).filter (fun k ↦ k ≤ N ∧ m.toNat - k ≤ N)
      have hsub : ∑ k ∈ U, fourierExp m t * (A k * B (m.toNat - k)) =
          ∑ k ∈ Finset.Ico 1 m.toNat, fourierExp m t * (A k * B (m.toNat - k)) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        simp only [U, Finset.mem_filter, not_and, not_le] at hnot
        have hlt : N < k ∨ N < m.toNat - k := by
          by_cases hkN : k ≤ N
          · exact Or.inr (hnot hk hkN)
          · exact Or.inl (Nat.lt_of_not_ge hkN)
        rcases hlt with hkN | hmkN
        · have hA0 : A k = 0 := by simp [A, not_le.mpr hkN]
          simp [hA0]
        · have hB0 : B (m.toNat - k) = 0 := by simp [B, not_le.mpr hmkN]
          simp [hB0]
      rw [← hsub]
      symm
      refine Finset.sum_bij (fun k _ ↦ (k, m.toNat - k)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [U, Finset.mem_filter, Finset.mem_Ico] at hk
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hk.1.1, hk.2.1⟩, ⟨by omega, hk.2.2⟩⟩, by omega⟩
      · intro k₁ _ k₂ _ h
        exact congrArg Prod.fst h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        refine ⟨p.1, ?_, Prod.ext rfl (by omega)⟩
        simp only [U, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hp.1.1.1, by omega⟩, hp.1.1.2, by omega⟩
      · intro k hk
        simp only [U, Finset.mem_filter, Finset.mem_Ico] at hk
        have hadd : (k : ℤ) + ((m.toNat - k : ℕ) : ℤ) = m := by omega
        have hf : fourierExp m t =
            fourierExp (k : ℤ) t * fourierExp ((m.toNat - k : ℕ) : ℤ) t := by
          rw [fourierExp_mul_fourierExp, hadd]
        rw [hf]
        ring
    exact hsum_eq
  have hparseval :
      ∫ t in (0 : ℝ)..1,
        ‖(∑ k : Fin N, fourierExp (k.val + 1 : ℤ) t * a k) *
          (∑ l : Fin N, fourierExp (l.val + 1 : ℤ) t * b l)‖ ^ 2 =
        ∑ m ∈ S, ‖d m‖ ^ 2 := by
    simp_rw [hprod]
    exact integral_norm_sq_coord_trigPoly S d
  rw [hparseval]
  have hdm : ∀ m ∈ S, ‖d m‖ ^ 2 ≤
      2 * ∑ k ∈ Finset.Ico 1 m.toNat,
        ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2nat : 2 ≤ m.toNat := by omega
    simp only [d, hm2, ↓reduceIte]
    have htri : ‖∑ k ∈ Finset.Ico 1 m.toNat, A k * B (m.toNat - k)‖ ≤
        ∑ k ∈ Finset.Ico 1 m.toNat,
          (1 / Real.sqrt ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ)))) *
            Real.sqrt (((k : ℝ) * ‖A k‖ ^ 2) *
              (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [Finset.mem_Ico] at hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
      have hsub_eq : ((m.toNat - k : ℕ) : ℝ) = (m.toNat : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hk.2.le]
      have hmk_pos : (0 : ℝ) < (m.toNat : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (m.toNat : ℝ) := by exact_mod_cast hk.2
        linarith
      rw [hsub_eq, norm_mul]
      have hprod_eq :
          ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat : ℝ) - (k : ℝ)) * ‖B (m.toNat - k)‖ ^ 2) =
            ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ))) * (‖A k‖ * ‖B (m.toNat - k)‖) ^ 2 := by ring
      conv_rhs =>
        rw [hprod_eq, Real.sqrt_mul (mul_nonneg hk_pos.le hmk_pos.le), Real.sqrt_sq (by positivity)]
      field_simp [(Real.sqrt_pos.mpr (mul_pos hk_pos hmk_pos)).ne']
      exact le_rfl
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∑ k ∈ Finset.Ico 1 m.toNat,
      A k * B (m.toNat - k))]) htri
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 m.toNat)
      (fun k ↦ 1 / Real.sqrt ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ))))
      (fun k ↦ Real.sqrt (((k : ℝ) * ‖A k‖ ^ 2) *
        (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2)))
    have hsq1 :
        ∑ k ∈ Finset.Ico 1 m.toNat,
          (1 / Real.sqrt ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ)))) ^ 2 ≤ 2 := by
      have heq : ∀ k ∈ Finset.Ico 1 m.toNat,
          (1 / Real.sqrt ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ)))) ^ 2 =
            1 / ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ))) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hnonneg : 0 ≤ (k : ℝ) * ((m.toNat : ℝ) - (k : ℝ)) := by
          have : (k : ℝ) ≤ (m.toNat : ℝ) := by exact_mod_cast hk.2.le
          exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
        rw [div_pow, one_pow, Real.sq_sqrt hnonneg]
      rw [Finset.sum_congr rfl heq]
      exact sum_inv_mul_sub_le_two m.toNat hm2nat
    have hsq2 :
        ∑ k ∈ Finset.Ico 1 m.toNat,
          (Real.sqrt (((k : ℝ) * ‖A k‖ ^ 2) *
            (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2))) ^ 2 =
        ∑ k ∈ Finset.Ico 1 m.toNat,
          ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (by positivity)
    calc
      ‖∑ k ∈ Finset.Ico 1 m.toNat, A k * B (m.toNat - k)‖ ^ 2
        ≤ (∑ k ∈ Finset.Ico 1 m.toNat,
            (1 / Real.sqrt ((k : ℝ) * ((m.toNat : ℝ) - (k : ℝ)))) ^ 2) *
          (∑ k ∈ Finset.Ico 1 m.toNat,
            (Real.sqrt (((k : ℝ) * ‖A k‖ ^ 2) *
              (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2))) ^ 2) := hsq.trans hcs
      _ ≤ 2 * ∑ k ∈ Finset.Ico 1 m.toNat,
            ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2) := by
          rw [hsq2]
          exact mul_le_mul_of_nonneg_right hsq1 (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hsum_A : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖A k‖ ^ 2 =
      ∑ k : Fin N, ((k.val : ℝ) + 1) * ‖a k‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun (k : Fin N) _ ↦ k.val + 1) ?_ ?_ ?_ ?_
    · intro k _; simp [Nat.succ_le_of_lt k.isLt]
    · intro k₁ _ k₂ _ h; ext; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro k _
      have h1 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N := ⟨by omega, k.isLt⟩
      simp [A, h1]
  have hsum_B : ∑ l ∈ Finset.Icc 1 N, (l : ℝ) * ‖B l‖ ^ 2 =
      ∑ l : Fin N, ((l.val : ℝ) + 1) * ‖b l‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun (l : Fin N) _ ↦ l.val + 1) ?_ ?_ ?_ ?_
    · intro l _; simp [Nat.succ_le_of_lt l.isLt]
    · intro l₁ _ l₂ _ h; ext; omega
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact ⟨⟨l - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro l _
      have h1 : 1 ≤ l.val + 1 ∧ l.val + 1 ≤ N := ⟨by omega, l.isLt⟩
      simp [B, h1]
  have hfib :
      ∑ m ∈ S, ∑ k ∈ Finset.Ico 1 m.toNat,
        ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2) =
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖A k‖ ^ 2) *
        (∑ l ∈ Finset.Icc 1 N, (l : ℝ) * ‖B l‖ ^ 2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℤ))
      (t := S) (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
        omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ (k, m.toNat - k)) ?_ ?_ ?_ ?_
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      have hAk : A k ≠ 0 := by intro h0; apply hne; simp [h0]
      have hBk : B (m.toNat - k) ≠ 0 := by intro h0; apply hne; simp [h0]
      have hkN : k ≤ N := by by_contra hlt; exact hAk (by simp [A, hlt])
      have hmkN : m.toNat - k ≤ N := by by_contra hlt; exact hBk (by simp [B, hlt])
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hk.1, hkN⟩, ⟨by omega, hmkN⟩⟩, by omega⟩
    · intro k₁ _ _ k₂ _ _ h
      exact congrArg Prod.fst h
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨p.1, Finset.mem_Ico.mpr ⟨hp.1.1.1, by omega⟩, ?_, Prod.ext rfl (by omega)⟩
      have hsub : m.toNat - p.1 = p.2 := by omega
      rwa [hsub]
    · intro _ _ _
      rfl
  calc
    ∑ m ∈ S, ‖d m‖ ^ 2
      ≤ ∑ m ∈ S, 2 * ∑ k ∈ Finset.Ico 1 m.toNat,
          ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2) :=
        Finset.sum_le_sum hdm
    _ = 2 * ∑ m ∈ S, ∑ k ∈ Finset.Ico 1 m.toNat,
          ((k : ℝ) * ‖A k‖ ^ 2) * (((m.toNat - k : ℕ) : ℝ) * ‖B (m.toNat - k)‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ = 2 * ((∑ k : Fin N, ((k.val : ℝ) + 1) * ‖a k‖ ^ 2) *
          (∑ l : Fin N, ((l.val : ℝ) + 1) * ‖b l‖ ^ 2)) := by
        rw [hfib, hsum_A, hsum_B]
    _ = 2 * (∑ k : Fin N, ((k.val : ℝ) + 1) * ‖a k‖ ^ 2) *
          (∑ l : Fin N, ((l.val : ℝ) + 1) * ‖b l‖ ^ 2) := by ring

theorem hHalf_l4_bound {n N : ℕ} (c : Fin N → EuclideanSpace ℂ (Fin n)) :
    ∫ t in (0 : ℝ)..1, ‖∑ m : Fin N, fourierExp (m.val + 1 : ℤ) t • c m‖ ^ 4 ≤
      2 * (∑ m : Fin N, ((m.val : ℝ) + 1) * ‖c m‖ ^ 2) ^ 2 := by
  let f : Fin n → ℝ → ℂ := fun j t ↦ ∑ m : Fin N, fourierExp (m.val + 1 : ℤ) t * (c m j)
  have hpt : ∀ t : ℝ,
      ‖∑ m : Fin N, fourierExp (m.val + 1 : ℤ) t • c m‖ ^ 4 =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ‖f j₁ t * f j₂ t‖ ^ 2 := by
    intro t
    have hsq : ‖∑ m : Fin N, fourierExp (m.val + 1 : ℤ) t • c m‖ ^ 2 =
        ∑ j : Fin n, ‖f j t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [f, WithLp.ofLp_sum, Finset.sum_apply]
    have h4 : ‖∑ m : Fin N, fourierExp (m.val + 1 : ℤ) t • c m‖ ^ 4 =
        (‖∑ m : Fin N, fourierExp (m.val + 1 : ℤ) t • c m‖ ^ 2) ^ 2 := by ring
    rw [h4, hsq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [norm_mul, mul_pow]
  have hf_cont : ∀ j : Fin n, Continuous (f j) := fun j ↦
    continuous_finsetSum _ fun m _ ↦ (continuous_fourierExp _).mul continuous_const
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      ∑ j₁ : Fin n, ∫ t in (0 : ℝ)..1, ∑ j₂ : Fin n, ‖f j₁ t * f j₂ t‖ ^ 2
        = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∫ t in (0 : ℝ)..1, ‖f j₁ t * f j₂ t‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          exact intervalIntegral.integral_finsetSum fun j₂ _ ↦
            ((continuous_norm.comp ((hf_cont j₁).mul (hf_cont j₂))).pow 2).intervalIntegrable 0 1
      _ ≤ ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            2 * (∑ m : Fin N, ((m.val : ℝ) + 1) * ‖c m j₁‖ ^ 2) *
              (∑ l : Fin N, ((l.val : ℝ) + 1) * ‖c l j₂‖ ^ 2) := by
          refine Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ ?_
          exact integral_norm_sq_mul_pos_trigPoly N (fun m ↦ c m j₁) (fun l ↦ c l j₂)
      _ = 2 * (∑ j₁ : Fin n, ∑ m : Fin N, ((m.val : ℝ) + 1) * ‖c m j₁‖ ^ 2) *
            (∑ j₂ : Fin n, ∑ l : Fin N, ((l.val : ℝ) + 1) * ‖c l j₂‖ ^ 2) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * (∑ m : Fin N, ((m.val : ℝ) + 1) * ‖c m‖ ^ 2) ^ 2 := by
          have hswap :
              ∑ j : Fin n, ∑ m : Fin N, ((m.val : ℝ) + 1) * ‖c m j‖ ^ 2 =
                ∑ m : Fin N, ((m.val : ℝ) + 1) * ‖c m‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
          rw [hswap, sq]
          ring
  · intro j₁ _
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_finsetSum _ fun j₂ _ ↦
      (continuous_norm.comp ((hf_cont j₁).mul (hf_cont j₂))).pow 2

end HHalfL4

section FourierUniquenessAndCompactness

theorem eq_zero_of_forall_integral_fourierExp_eq_zero_complex {f : ℝ → ℂ}
    (hcont : Continuous f) (hper : ∀ t, f (t + 1) = f t)
    (hcoeff : ∀ k : ℤ, ∫ t in (0 : ℝ)..1, fourierExp (-k) t * f t = 0) :
    ∀ t, f t = 0 := by
  have h01 : f 0 = f 1 := by simpa using (hper 0).symm
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous h01 hcont.continuousOn⟩
  have hgc : ∀ k : ℤ, AddCircle.fourierCoeff g k = 0 := by
    intro k
    change AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 f) k = 0
    rw [AddCircle.fourierCoeff_liftIco_eq (T := (1 : ℝ)) (hT := ⟨zero_lt_one⟩) f k,
      AddCircle.fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, div_one, one_smul]
    convert hcoeff k using 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]
    simp only [fourierExp_def, zero_add, sub_zero, Complex.ofReal_one, div_one, Int.cast_neg,
      smul_eq_mul]
  have hzero_Ico : ∀ t ∈ Ico (0 : ℝ) 1, f t = 0 := by
    intro t ht
    have hzero_fn : AddCircle.fourierCoeff g = 0 := funext hgc
    have hsum_g : Summable (AddCircle.fourierCoeff g) := by
      rw [hzero_fn]
      exact summable_zero
    have hsum := AddCircle.hasSum_fourier_series_apply_of_summable (hT := ⟨zero_lt_one⟩)
      (f := g) hsum_g (t : AddCircle (1 : ℝ))
    have h0 : HasSum (fun _ : ℤ ↦ (0 : ℂ)) (g (t : AddCircle (1 : ℝ))) := by
      simpa [hgc] using hsum
    have hgt : g (t : AddCircle (1 : ℝ)) = 0 := h0.unique hasSum_zero
    simpa [g, AddCircle.liftIco_zero_coe_apply ht] using hgt
  intro t
  have hper_int : ∀ m : ℤ, f (t - (m : ℝ)) = f t := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep : f (t - ((k + 1 : ℕ) : ℝ)) = f (t - (k : ℝ)) := by
        have := hper (t - ((k + 1 : ℕ) : ℝ))
        have heq : t - ((k + 1 : ℕ) : ℝ) + 1 = t - (k : ℝ) := by push_cast; ring
        rw [heq] at this
        exact this.symm
      exact hstep.trans ih
    | pred k ih =>
      have hstep : f (t - ((-(k : ℤ) - 1 : ℤ) : ℝ)) = f (t - ((-(k : ℤ) : ℤ) : ℝ)) := by
        have := hper (t - ((-(k : ℤ) : ℤ) : ℝ))
        have heq : t - ((-(k : ℤ) : ℤ) : ℝ) + 1 = t - ((-(k : ℤ) - 1 : ℤ) : ℝ) := by
          push_cast; ring
        rw [heq] at this
        exact this
      exact hstep.trans ih
  let m : ℤ := ⌊t⌋
  have hm : t - (m : ℝ) ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  rw [← hper_int m]
  exact hzero_Ico (t - (m : ℝ)) hm

theorem eq_zero_of_forall_integral_fourierExp_eq_zero {n : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin n)} (hcont : Continuous f) (hper : ∀ t, f (t + 1) = f t)
    (hcoeff : ∀ k : ℤ, ∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t = 0) :
    ∀ t, f t = 0 := by
  intro t
  ext j
  have hcoord : ∀ s, f s j = 0 :=
    eq_zero_of_forall_integral_fourierExp_eq_zero_complex
      ((EuclideanSpace.proj j).continuous.comp hcont)
      (fun s ↦ by rw [hper s])
      fun k ↦ by
        have hint : IntervalIntegrable (fun s ↦ fourierExp (-k) s • f s) volume 0 1 :=
          ((continuous_fourierExp (-k)).smul hcont).intervalIntegrable 0 1
        have hcomm := (EuclideanSpace.proj j).intervalIntegral_comp_comm hint
        have hk := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v j) (hcoeff k)
        simpa [PiLp.proj_apply] using hcomm.trans hk
  exact hcoord t

private lemma sum_inv_sq_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / ((1 + (k : ℝ)) ^ 2) ≤ 1 / (M : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ioc M N,
      (1 : ℝ) / ((1 + (k : ℝ)) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega))
      (le_of_lt hk.1))
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have heq : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [heq]
    gcongr
    nlinarith
  calc
    ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / ((1 + (k : ℝ)) ^ 2)
      ≤ ∑ k ∈ Finset.Ioc M N, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := Finset.sum_le_sum hterm
    _ ≤ 1 / (M : ℝ) := by
        by_cases hMN : M ≤ N
        · have htel : ∑ k ∈ Finset.Ioc M N, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
              1 / ((M : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
            clear hterm
            induction N, hMN using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              rw [Finset.sum_Ioc_succ_top (by omega), ih]
              push_cast
              ring
          rw [htel]
          have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
          have hM1 : 1 / ((M : ℝ) + 1) ≤ 1 / (M : ℝ) := by gcongr; linarith
          have hN1 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
          linarith
        · have hempty : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          positivity

private lemma sum_inv_sq_int_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|),
      (1 : ℝ) / ((1 + |(k : ℝ)|) ^ 2) ≤ 2 / (M : ℝ) := by
  let Spos := (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < k)
  let Sneg := (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ k < -(M : ℤ))
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Spos, Sneg, Finset.mem_filter] at hk1 hk2
    omega
  have hunion : (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|) = Spos ∪ Sneg := by
    ext k
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, lt_abs]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hpos_eq : ∑ k ∈ Spos, (1 : ℝ) / ((1 + |(k : ℝ)|) ^ 2) =
      ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / ((1 + (k : ℝ)) ^ 2) := by
    refine Finset.sum_bij (fun k _ ↦ k.toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Spos, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Ioc]; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Spos, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      exact ⟨(m : ℤ), by simp only [Spos, Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Spos, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [abs_of_nonneg hk0, hcast]
  have hneg_eq : ∑ k ∈ Sneg, (1 : ℝ) / ((1 + |(k : ℝ)|) ^ 2) =
      ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / ((1 + (k : ℝ)) ^ 2) := by
    refine Finset.sum_bij (fun k _ ↦ (-k).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Sneg, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Ioc]; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Sneg, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      exact ⟨-(m : ℤ), by simp only [Sneg, Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Sneg, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [abs_of_nonpos hk0, hcast]
  rw [hpos_eq, hneg_eq]
  have hle := sum_inv_sq_tail_le M N hM
  rw [show (2 : ℝ) / (M : ℝ) = 1 / (M : ℝ) + 1 / (M : ℝ) by ring]
  linarith

private lemma tail_l1_bound_of_h1 {n : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (b : ℤ → EuclideanSpace ℂ (Fin n)) (M N : ℕ) (hM : 1 ≤ M)
    (hH1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 + |(k : ℝ)|) ^ 2 * ‖b k‖ ^ 2 ≤ C₁ ^ 2) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|), ‖b k‖ ≤
      Real.sqrt (2 / (M : ℝ)) * C₁ := by
  let T := (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun k ↦ (1 : ℝ) / (1 + |(k : ℝ)|))
    (fun k ↦ (1 + |(k : ℝ)|) * ‖b k‖)
  have hrewrite : ∑ k ∈ T, (1 : ℝ) / (1 + |(k : ℝ)|) * ((1 + |(k : ℝ)|) * ‖b k‖) =
      ∑ k ∈ T, ‖b k‖ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : (0 : ℝ) < 1 + |(k : ℝ)| := by positivity
    field_simp [hpos.ne']
  rw [hrewrite] at hcs
  have h1 : ∑ k ∈ T, ((1 : ℝ) / (1 + |(k : ℝ)|)) ^ 2 ≤ 2 / (M : ℝ) := by
    have heq : ∀ k ∈ T, ((1 : ℝ) / (1 + |(k : ℝ)|)) ^ 2 = 1 / ((1 + |(k : ℝ)|) ^ 2) := fun k _ ↦ by
      rw [div_pow, one_pow]
    rw [Finset.sum_congr rfl heq]
    exact sum_inv_sq_int_tail_le M N hM
  have h2 : ∑ k ∈ T, ((1 + |(k : ℝ)|) * ‖b k‖) ^ 2 ≤ C₁ ^ 2 := by
    have heq : ∀ k ∈ T, ((1 + |(k : ℝ)|) * ‖b k‖) ^ 2 = (1 + |(k : ℝ)|) ^ 2 * ‖b k‖ ^ 2 :=
      fun k _ ↦ mul_pow _ _ 2
    rw [Finset.sum_congr rfl heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans hH1
  have hsq : (∑ k ∈ T, ‖b k‖) ^ 2 ≤ (Real.sqrt (2 / (M : ℝ)) * C₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  exact le_of_sq_le_sq hsq (by positivity)

private lemma tail_hHalf_bound_of_h1 {n : ℕ} {C₁ : ℝ}
    (b : ℤ → EuclideanSpace ℂ (Fin n)) (M N : ℕ) (hM : 1 ≤ M)
    (hH1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 + |(k : ℝ)|) ^ 2 * ‖b k‖ ^ 2 ≤ C₁ ^ 2) :
    ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|),
        Real.pi * |(k : ℝ)| * ‖b k‖ ^ 2 ≤
      Real.pi * C₁ ^ 2 / ((M : ℝ) + 1) := by
  let T := (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hterm : ∀ k ∈ T,
      Real.pi * |(k : ℝ)| * ‖b k‖ ^ 2 ≤
        (Real.pi / ((M : ℝ) + 1)) * ((1 + |(k : ℝ)|) ^ 2 * ‖b k‖ ^ 2) := by
    intro k hk
    simp only [T, Finset.mem_filter] at hk
    have hk_ge : (M : ℝ) + 1 ≤ |(k : ℝ)| := by
      have : (M : ℤ) + 1 ≤ |k| := by omega
      have hcast : ((M : ℤ) + 1 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using hcast
    have hmul : |(k : ℝ)| * ((M : ℝ) + 1) ≤ (1 + |(k : ℝ)|) ^ 2 := by
      nlinarith [abs_nonneg (k : ℝ)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hM1_pos]
    have hpi : Real.pi * |(k : ℝ)| * ((M : ℝ) + 1) ≤ Real.pi * (1 + |(k : ℝ)|) ^ 2 := by
      nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg ‖b k‖]
  calc
    ∑ k ∈ T, Real.pi * |(k : ℝ)| * ‖b k‖ ^ 2
      ≤ ∑ k ∈ T, (Real.pi / ((M : ℝ) + 1)) * ((1 + |(k : ℝ)|) ^ 2 * ‖b k‖ ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (Real.pi / ((M : ℝ) + 1)) * ∑ k ∈ T, (1 + |(k : ℝ)|) ^ 2 * ‖b k‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.pi / ((M : ℝ) + 1)) * C₁ ^ 2 := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity).trans hH1
    _ = Real.pi * C₁ ^ 2 / ((M : ℝ) + 1) := by ring

/-- **Compactness and simultaneous uniform + $H^{1/2}$ convergence under a uniform. -/
theorem exists_subseq_h1_convergent {n : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (c : ℕ → ℤ → EuclideanSpace ℂ (Fin n))
    (hsupp : ∀ (N : ℕ) (k : ℤ), (N : ℤ) < |k| → c N k = 0)
    (hH1 : ∀ (N : ℕ),
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 + |(k : ℝ)|) ^ 2 * ‖c N k‖ ^ 2 ≤ C₁ ^ 2) :
    ∃ (σ : ℕ → ℕ) (cStar : ℤ → EuclideanSpace ℂ (Fin n)),
      StrictMono σ ∧
      Summable (fun k : ℤ ↦ ‖cStar k‖) ∧
      Summable (fun k : ℤ ↦ Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) ∧
      (∀ k : ℤ, Tendsto (fun j ↦ c (σ j) k) atTop (𝓝 (cStar k))) ∧
      Continuous (fun t : ℝ ↦ ∑' k : ℤ, fourierExp k t • cStar k) ∧
      (∀ t : ℝ, (∑' k : ℤ, fourierExp k (t + 1) • cStar k) =
        ∑' k : ℤ, fourierExp k t • cStar k) ∧
      (∀ k : ℤ, ∫ t in (0 : ℝ)..1,
          fourierExp (-k) t • (∑' l : ℤ, fourierExp l t • cStar l) = cStar k) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ,
        ‖(∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp k t • c (σ j) k) -
          (∑' k : ℤ, fourierExp k t • cStar k)‖ < ε) ∧
      Tendsto (fun j ↦ ∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j),
          Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2)
        atTop (𝓝 (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2)) := by
  let box : ℤ → Set (EuclideanSpace ℂ (Fin n)) :=
    fun k ↦ Metric.closedBall 0 (C₁ / (1 + |(k : ℝ)|))
  have hmem_box : ∀ N : ℕ, c N ∈ Set.pi Set.univ box := by
    intro N k _
    simp only [box, Metric.mem_closedBall, dist_zero_right]
    by_cases hk : |k| ≤ (N : ℤ)
    · have hkmem : k ∈ Finset.Icc (-(N : ℤ)) N := by
        rw [Finset.mem_Icc]
        exact abs_le.mp hk
      have hterm : (1 + |(k : ℝ)|) ^ 2 * ‖c N k‖ ^ 2 ≤ C₁ ^ 2 :=
        (Finset.single_le_sum (f := fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ 2 * ‖c N l‖ ^ 2)
          (fun _ _ ↦ by positivity) hkmem).trans (hH1 N)
      have hpos : (0 : ℝ) < 1 + |(k : ℝ)| := by positivity
      rw [le_div_iff₀ hpos, mul_comm]
      have hsq : ((1 + |(k : ℝ)|) * ‖c N k‖) ^ 2 ≤ C₁ ^ 2 := by
        rw [mul_pow]
        exact hterm
      exact le_of_sq_le_sq hsq hC₁
    · push Not at hk
      rw [hsupp N k hk, norm_zero]
      positivity
  have hcomp : IsCompact (Set.pi Set.univ box) :=
    isCompact_univ_pi fun k ↦ isCompact_closedBall _ _
  obtain ⟨cStar, _, σ, hσ_mono, hσ_lim⟩ := hcomp.tendsto_subseq hmem_box
  have hlim_k : ∀ k : ℤ, Tendsto (fun j ↦ c (σ j) k) atTop (𝓝 (cStar k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hσ_lim
  have hH1_star : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 + |(k : ℝ)|) ^ 2 * ‖cStar k‖ ^ 2 ≤ C₁ ^ 2 := by
    intro M
    have hlim_sum :
        Tendsto (fun j ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
            (1 + |(k : ℝ)|) ^ 2 * ‖c (σ j) k‖ ^ 2)
          atTop (𝓝 (∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 + |(k : ℝ)|) ^ 2 * ‖cStar k‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ ↦
        tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp (hlim_k k) |>.pow 2)
    refine le_of_tendsto hlim_sum ?_
    filter_upwards [Filter.eventually_ge_atTop M] with j hj
    have hMle : M ≤ σ j := hj.trans (hσ_mono.id_le j)
    have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(σ j : ℤ)) (σ j) := by
      intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans (hH1 (σ j))
  have hsum_norm : Summable (fun k : ℤ ↦ ‖cStar k‖) := by
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := 2 * C₁) fun F ↦ ?_
    let M : ℕ := max 1 (F.sup fun k ↦ k.natAbs)
    have hFsub : F ⊆ Finset.Icc (-(M : ℤ)) M := by
      intro k hk
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ M :=
        (Finset.le_sup (f := fun l : ℤ ↦ l.natAbs) hk).trans (le_max_right _ _)
      have : |k| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      exact abs_le.mp this
    have hinv_le : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) / ((1 + |(k : ℝ)|) ^ 2) ≤ 4 := by
      have hM1 : 1 ≤ M := le_max_left _ _
      have hsplit : Finset.Icc (-(M : ℤ)) M =
          Finset.Icc (-(1 : ℤ)) 1 ∪
            (Finset.Icc (-(M : ℤ)) M).filter (fun k ↦ (1 : ℤ) < |k|) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro ⟨hlo, hhi⟩
          by_cases h1 : |k| ≤ 1
          · exact Or.inl (abs_le.mp h1)
          · exact Or.inr ⟨⟨hlo, hhi⟩, by omega⟩
        · rintro (⟨hlo, hhi⟩ | ⟨⟨hlo, hhi⟩, _⟩)
          · exact ⟨by omega, by omega⟩
          · exact ⟨hlo, hhi⟩
      have hdisj : Disjoint (Finset.Icc (-(1 : ℤ)) 1)
          ((Finset.Icc (-(M : ℤ)) M).filter (fun k ↦ (1 : ℤ) < |k|)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_filter] at hk1 hk2
        have : |k| ≤ 1 := abs_le.mpr hk1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsmall : ∑ k ∈ Finset.Icc (-(1 : ℤ)) 1, (1 : ℝ) / ((1 + |(k : ℝ)|) ^ 2) = 3 / 2 := by
        have hset : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
        rw [hset]
        norm_num
      have hbig := sum_inv_sq_int_tail_le 1 M le_rfl
      have h2 : (2 : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2] at hbig
      have h1cast : ((1 : ℕ) : ℤ) = (1 : ℤ) := rfl
      rw [h1cast] at hbig
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (-(M : ℤ)) M)
      (fun k ↦ (1 : ℝ) / (1 + |(k : ℝ)|))
      (fun k ↦ (1 + |(k : ℝ)|) * ‖cStar k‖)
    have hrew : ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        (1 : ℝ) / (1 + |(k : ℝ)|) * ((1 + |(k : ℝ)|) * ‖cStar k‖) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖cStar k‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpos : (0 : ℝ) < 1 + |(k : ℝ)| := by positivity
      field_simp [hpos.ne']
    rw [hrew] at hcs
    have hsq1 : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((1 : ℝ) / (1 + |(k : ℝ)|)) ^ 2 ≤ 4 := by
      have heq : ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((1 : ℝ) / (1 + |(k : ℝ)|)) ^ 2 = 1 / ((1 + |(k : ℝ)|) ^ 2) := fun k _ ↦ by
        rw [div_pow, one_pow]
      rw [Finset.sum_congr rfl heq]
      exact hinv_le
    have hsq2 : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((1 + |(k : ℝ)|) * ‖cStar k‖) ^ 2 ≤ C₁ ^ 2 := by
      have heq : ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((1 + |(k : ℝ)|) * ‖cStar k‖) ^ 2 = (1 + |(k : ℝ)|) ^ 2 * ‖cStar k‖ ^ 2 :=
        fun k _ ↦ mul_pow _ _ 2
      rw [Finset.sum_congr rfl heq]
      exact hH1_star M
    have hM_le : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖cStar k‖ ≤ 2 * C₁ := by
      have hsq : (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖cStar k‖) ^ 2 ≤ (2 * C₁) ^ 2 := by
        calc
          (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖cStar k‖) ^ 2
            ≤ (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((1 : ℝ) / (1 + |(k : ℝ)|)) ^ 2) *
              (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((1 + |(k : ℝ)|) * ‖cStar k‖) ^ 2) := hcs
          _ ≤ 4 * C₁ ^ 2 :=
              mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
          _ = (2 * C₁) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦ norm_nonneg _).trans hM_le
  have hsum_hHalf_abs : Summable (fun k : ℤ ↦ Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2) := by
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := Real.pi * C₁ ^ 2) fun F ↦ ?_
    let M : ℕ := F.sup fun k ↦ k.natAbs
    have hFsub : F ⊆ Finset.Icc (-(M : ℤ)) M := by
      intro k hk
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ M := Finset.le_sup (f := fun l : ℤ ↦ l.natAbs) hk
      have : |k| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      exact abs_le.mp this
    calc
      ∑ k ∈ F, Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2
        ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, Real.pi * ((1 + |(k : ℝ)|) ^ 2 * ‖cStar k‖ ^ 2) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦ by positivity).trans ?_
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : |(k : ℝ)| ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k : ℝ)]
          have hpi : Real.pi * |(k : ℝ)| ≤ Real.pi * (1 + |(k : ℝ)|) ^ 2 := by
            nlinarith [Real.pi_pos]
          nlinarith [sq_nonneg ‖cStar k‖]
      _ = Real.pi * ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 + |(k : ℝ)|) ^ 2 * ‖cStar k‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ Real.pi * C₁ ^ 2 := by gcongr; exact hH1_star M
  have hsum_hHalf : Summable (fun k : ℤ ↦ Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) :=
    Summable.of_norm_bounded hsum_hHalf_abs fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sq_nonneg ‖cStar k‖)]
  have hstar_tail_l1 : ∀ M : ℕ, 1 ≤ M →
      ∑' k : ℤ, (if (M : ℤ) < |k| then ‖cStar k‖ else 0) ≤ Real.sqrt (2 / (M : ℝ)) * C₁ := by
    intro M hM
    refine Real.tsum_le_of_sum_le (fun _ ↦ by split_ifs <;> positivity) fun F ↦ ?_
    let N : ℕ := max M (F.sup fun k ↦ k.natAbs)
    have hFsub : F.filter (fun k ↦ (M : ℤ) < |k|) ⊆
        (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hle : k.natAbs ≤ N :=
        (Finset.le_sup (f := fun l : ℤ ↦ l.natAbs) hk.1).trans (le_max_right _ _)
      have : |k| ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      exact ⟨abs_le.mp this, hk.2⟩
    calc
      ∑ k ∈ F, (if (M : ℤ) < |k| then ‖cStar k‖ else 0)
        = ∑ k ∈ F.filter (fun k ↦ (M : ℤ) < |k|), ‖cStar k‖ := by rw [Finset.sum_filter]
      _ ≤ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|), ‖cStar k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦ norm_nonneg _
      _ ≤ Real.sqrt (2 / (M : ℝ)) * C₁ := tail_l1_bound_of_h1 hC₁ cStar M N hM (hH1_star N)
  have hstar_tail_hHalf : ∀ M : ℕ, 1 ≤ M →
      ∑' k : ℤ, (if (M : ℤ) < |k| then Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2 else 0) ≤
        Real.pi * C₁ ^ 2 / ((M : ℝ) + 1) := by
    intro M hM
    refine Real.tsum_le_of_sum_le (fun _ ↦ by split_ifs <;> positivity) fun F ↦ ?_
    let N : ℕ := max M (F.sup fun k ↦ k.natAbs)
    have hFsub : F.filter (fun k ↦ (M : ℤ) < |k|) ⊆
        (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hle : k.natAbs ≤ N :=
        (Finset.le_sup (f := fun l : ℤ ↦ l.natAbs) hk.1).trans (le_max_right _ _)
      have : |k| ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      exact ⟨abs_le.mp this, hk.2⟩
    calc
      ∑ k ∈ F, (if (M : ℤ) < |k| then Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2 else 0)
        = ∑ k ∈ F.filter (fun k ↦ (M : ℤ) < |k|), Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2 := by
          rw [Finset.sum_filter]
      _ ≤ ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ (M : ℤ) < |k|),
            Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦ by positivity
      _ ≤ Real.pi * C₁ ^ 2 / ((M : ℝ) + 1) := tail_hHalf_bound_of_h1 cStar M N hM (hH1_star N)
  have hxStar_cont : Continuous (fun t : ℝ ↦ ∑' k : ℤ, fourierExp k t • cStar k) :=
    continuous_tsum (fun k ↦ (continuous_fourierExp k).smul continuous_const) hsum_norm
      fun k t ↦ by rw [norm_smul, norm_fourierExp, one_mul]
  have hxStar_per : ∀ t : ℝ,
      (∑' k : ℤ, fourierExp k (t + 1) • cStar k) = ∑' k : ℤ, fourierExp k t • cStar k := by
    intro t
    simp_rw [fourierExp_add_one]
  have hunif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ,
      ‖(∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp k t • c (σ j) k) -
        (∑' k : ℤ, fourierExp k t • cStar k)‖ < ε := by
    intro ε hε
    let M : ℕ := Nat.ceil (18 * (C₁ + 1) ^ 2 / ε ^ 2) + 1
    have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have htail_lt : Real.sqrt (2 / (M : ℝ)) * C₁ < ε / 3 := by
      have hM_gt : 18 * (C₁ + 1) ^ 2 / ε ^ 2 < (M : ℝ) := by
        have hle := Nat.le_ceil (18 * (C₁ + 1) ^ 2 / ε ^ 2)
        have : (Nat.ceil (18 * (C₁ + 1) ^ 2 / ε ^ 2) : ℝ) < (M : ℝ) := by
          dsimp [M]; push_cast; linarith
        linarith
      have hsq : (Real.sqrt (2 / (M : ℝ)) * C₁) ^ 2 < (ε / 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hdiv : 2 / (M : ℝ) * C₁ ^ 2 < ε ^ 2 / 9 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hM_pos (by norm_num)]
          have hmul : 18 * (C₁ + 1) ^ 2 < (M : ℝ) * ε ^ 2 := by
            rwa [div_lt_iff₀ (sq_pos_of_pos hε)] at hM_gt
          nlinarith [sq_nonneg C₁]
        linarith
      nlinarith [Real.sqrt_nonneg (2 / (M : ℝ))]
    have hfin_lim :
        Tendsto (fun j ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖c (σ j) k - cStar k‖) atTop (𝓝 0) := by
      have h0 : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (0 : ℝ) = 0 := by simp
      rw [← h0]
      exact tendsto_finsetSum _ fun k _ ↦ by
        simpa [sub_self] using ((hlim_k k).sub (tendsto_const_nhds (x := cStar k))).norm
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨J₁, hJ₁⟩ := hfin_lim (ε / 3) (by positivity)
    refine ⟨max J₁ M, fun j hj t ↦ ?_⟩
    have hjJ₁ : J₁ ≤ j := (le_max_left _ _).trans hj
    have hMle : M ≤ σ j := ((le_max_right _ _).trans hj).trans (hσ_mono.id_le j)
    let SM : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    have hsum_t : Summable (fun k : ℤ ↦ fourierExp k t • cStar k) :=
      Summable.of_norm_bounded hsum_norm fun k ↦ by rw [norm_smul, norm_fourierExp, one_mul]
    have hxStar_split :
        (∑' k : ℤ, fourierExp k t • cStar k) =
          (∑ k ∈ SM, fourierExp k t • cStar k) +
            (∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val) :=
      (hsum_t.sum_add_tsum_compl (s := SM)).symm
    have hxN_split :
        (∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp k t • c (σ j) k) =
          (∑ k ∈ SM, fourierExp k t • c (σ j) k) +
            ∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              fourierExp k t • c (σ j) k := by
      have hset : Finset.Icc (-(σ j : ℤ)) (σ j) =
          SM ∪ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|) := by
        ext k
        simp only [SM, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro ⟨hlo, hhi⟩
          by_cases hle : |k| ≤ (M : ℤ)
          · exact Or.inl (abs_le.mp hle)
          · exact Or.inr ⟨⟨hlo, hhi⟩, lt_of_not_ge hle⟩
        · rintro (⟨hlo, hhi⟩ | ⟨⟨hlo, hhi⟩, _⟩)
          · exact ⟨by omega, by omega⟩
          · exact ⟨hlo, hhi⟩
      have hdisj : Disjoint SM
          ((Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [SM, Finset.mem_Icc, Finset.mem_filter] at hk1 hk2
        have : |k| ≤ (M : ℤ) := abs_le.mpr hk1
        omega
      conv_lhs => rw [hset]
      rw [Finset.sum_union hdisj]
    have hdiff_eq :
        (∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp k t • c (σ j) k) -
          (∑' k : ℤ, fourierExp k t • cStar k) =
        (∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k)) +
          (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            fourierExp k t • c (σ j) k) -
          (∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val) := by
      rw [hxN_split, hxStar_split]
      have hsub : (∑ k ∈ SM, fourierExp k t • c (σ j) k) -
          (∑ k ∈ SM, fourierExp k t • cStar k) =
          ∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      rw [← hsub]
      abel
    have h1 : ‖∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k)‖ < ε / 3 := by
      calc
        ‖∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k)‖
          ≤ ∑ k ∈ SM, ‖fourierExp k t • (c (σ j) k - cStar k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ SM, ‖c (σ j) k - cStar k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, norm_fourierExp, one_mul]
        _ < ε / 3 := by
            have h := hJ₁ j hjJ₁
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
              at h
            exact h
    have h2 :
        ‖∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
          fourierExp k t • c (σ j) k‖ < ε / 3 := by
      calc
        ‖∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            fourierExp k t • c (σ j) k‖
          ≤ ∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              ‖fourierExp k t • c (σ j) k‖ := norm_sum_le _ _
        _ = ∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              ‖c (σ j) k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, norm_fourierExp, one_mul]
        _ ≤ Real.sqrt (2 / (M : ℝ)) * C₁ :=
            tail_l1_bound_of_h1 hC₁ (c (σ j)) M (σ j) hM1 (hH1 (σ j))
        _ < ε / 3 := htail_lt
    have h3 : ‖∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val‖ < ε / 3 := by
      have hnorm_sum :
          Summable (fun k : {k : ℤ // k ∉ SM} ↦ ‖fourierExp k.val t • cStar k.val‖) := by
        simpa [Function.comp_def, norm_smul, norm_fourierExp] using
          hsum_norm.subtype (fun k ↦ k ∉ SM)
      have htsum_le :
          ‖∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val‖ ≤
            ∑' k : {k : ℤ // k ∉ SM}, ‖cStar k.val‖ := by
        simpa [norm_smul, norm_fourierExp] using norm_tsum_le_tsum_norm hnorm_sum
      have htsum_eq :
          (∑' k : {k : ℤ // k ∉ SM}, ‖cStar k.val‖) =
            ∑' k : ℤ, (if (M : ℤ) < |k| then ‖cStar k‖ else 0) := by
        symm
        rw [← tsum_subtype_eq_of_support_subset (s := {k : ℤ | k ∉ SM}) (f := fun k ↦
          if (M : ℤ) < |k| then ‖cStar k‖ else 0)]
        · refine tsum_congr fun k ↦ ?_
          have hgt : (M : ℤ) < |k.val| := by
            have hnot := k.property
            simp only [SM, Set.mem_ofPred_eq, Finset.mem_Icc] at hnot
            rw [lt_abs]
            omega
          simp [hgt]
        · intro k hk
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
          simp only [SM, Set.mem_ofPred_eq, Finset.mem_Icc]
          rw [lt_abs] at hk
          omega
      exact htsum_le.trans_lt (htsum_eq ▸ (hstar_tail_l1 M hM1).trans_lt htail_lt)
    rw [hdiff_eq]
    calc
      ‖(∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k)) +
          (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            fourierExp k t • c (σ j) k) -
          (∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val)‖
        ≤ ‖(∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k)) +
            (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              fourierExp k t • c (σ j) k)‖ +
          ‖∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val‖ := norm_sub_le _ _
      _ ≤ ‖∑ k ∈ SM, fourierExp k t • (c (σ j) k - cStar k)‖ +
          ‖∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            fourierExp k t • c (σ j) k‖ +
          ‖∑' k : {k : ℤ // k ∉ SM}, fourierExp k.val t • cStar k.val‖ := by
            gcongr
            exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hcoeff_star : ∀ k : ℤ,
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • (∑' l : ℤ, fourierExp l t • cStar l) = cStar k := by
    intro k
    have hlim_int :
        Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1,
            fourierExp (-k) t •
              (∑ l ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp l t • c (σ j) l))
          atTop
          (𝓝 (∫ t in (0 : ℝ)..1, fourierExp (-k) t • (∑' l : ℤ, fourierExp l t • cStar l))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := hunif (ε / 2) (by positivity)
      refine ⟨J, fun j hj ↦ ?_⟩
      rw [dist_eq_norm]
      have hint1 : IntervalIntegrable
          (fun t ↦ fourierExp (-k) t •
            ∑ l ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp l t • c (σ j) l) volume 0 1 :=
        ((continuous_fourierExp (-k)).smul
          (continuous_finsetSum _ fun l _ ↦
            (continuous_fourierExp l).smul continuous_const)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun t ↦ fourierExp (-k) t • ∑' l : ℤ, fourierExp l t • cStar l) volume 0 1 :=
        ((continuous_fourierExp (-k)).smul hxStar_cont).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖fourierExp (-k) t •
              (∑ l ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp l t • c (σ j) l) -
            fourierExp (-k) t • (∑' l : ℤ, fourierExp l t • cStar l)‖ ≤ ε / 2 := by
        intro t _
        rw [← smul_sub, norm_smul, norm_fourierExp, one_mul]
        exact (hJ j hj t).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simp only [sub_zero, abs_one, mul_one] at hle
      linarith
    have hlim_ev :
        Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1,
            fourierExp (-k) t •
              (∑ l ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp l t • c (σ j) l))
          atTop (𝓝 (cStar k)) := by
      refine (hlim_k k).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k.natAbs] with j hj
      have hkmem : k ∈ Finset.Icc (-(σ j : ℤ)) (σ j) := by
        rw [Finset.mem_Icc]
        have hle : k.natAbs ≤ σ j := hj.trans (hσ_mono.id_le j)
        have habs : |k| ≤ (σ j : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
        exact abs_le.mp habs
      symm
      have hrew : ∀ t : ℝ,
          fourierExp (-k) t •
            (∑ l ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp l t • c (σ j) l) =
          ∑ l ∈ Finset.Icc (-(σ j : ℤ)) (σ j), fourierExp (l - k) t • c (σ j) l := by
        intro t
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul, fourierExp_mul_fourierExp]
        congr 2
        omega
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [integral_fourierExp_smul_const, sub_eq_zero]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          simp [hlk]
        · intro hnot
          exact absurd hkmem hnot
      · intro l _
        exact ((continuous_fourierExp (l - k)).smul continuous_const).intervalIntegrable 0 1
    exact tendsto_nhds_unique hlim_int hlim_ev
  have hhHalf_lim :
      Tendsto (fun j ↦ ∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j),
          Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2)
        atTop (𝓝 (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℕ := Nat.ceil (3 * Real.pi * C₁ ^ 2 / ε) + 1
    have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have htail_lt : Real.pi * C₁ ^ 2 / ((M : ℝ) + 1) < ε / 3 := by
      have hM_gt : 3 * Real.pi * C₁ ^ 2 / ε < (M : ℝ) + 1 := by
        have hle := Nat.le_ceil (3 * Real.pi * C₁ ^ 2 / ε)
        have : (Nat.ceil (3 * Real.pi * C₁ ^ 2 / ε) : ℝ) < (M : ℝ) + 1 := by
          dsimp [M]; push_cast; linarith
        linarith
      rw [div_lt_div_iff₀ hM1_pos (by norm_num)]
      have hmul : 3 * Real.pi * C₁ ^ 2 < ((M : ℝ) + 1) * ε := by
        rwa [div_lt_iff₀ hε] at hM_gt
      linarith
    let SM : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    have hfin_lim :
        Tendsto (fun j ↦ ∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2)
          atTop (𝓝 (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ ↦
        tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp (hlim_k k) |>.pow 2)
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨J₁, hJ₁⟩ := hfin_lim (ε / 3) (by positivity)
    refine ⟨max J₁ M, fun j hj ↦ ?_⟩
    have hjJ₁ : J₁ ≤ j := (le_max_left _ _).trans hj
    have hMle : M ≤ σ j := ((le_max_right _ _).trans hj).trans (hσ_mono.id_le j)
    have hstar_split :
        (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) =
          (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) +
            ∑' k : {k : ℤ // k ∉ SM}, Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2 :=
      (hsum_hHalf.sum_add_tsum_compl (s := SM)).symm
    have hN_split :
        (∑ k ∈ Finset.Icc (-(σ j : ℤ)) (σ j), Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) =
          (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) +
            ∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2 := by
      have hset : Finset.Icc (-(σ j : ℤ)) (σ j) =
          SM ∪ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|) := by
        ext k
        simp only [SM, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro ⟨hlo, hhi⟩
          by_cases hle : |k| ≤ (M : ℤ)
          · exact Or.inl (abs_le.mp hle)
          · exact Or.inr ⟨⟨hlo, hhi⟩, lt_of_not_ge hle⟩
        · rintro (⟨hlo, hhi⟩ | ⟨⟨hlo, hhi⟩, _⟩)
          · exact ⟨by omega, by omega⟩
          · exact ⟨hlo, hhi⟩
      have hdisj : Disjoint SM
          ((Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [SM, Finset.mem_Icc, Finset.mem_filter] at hk1 hk2
        have : |k| ≤ (M : ℤ) := abs_le.mpr hk1
        omega
      conv_lhs => rw [hset]
      rw [Finset.sum_union hdisj]
    have h1 :
        |(∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
          (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2)| < ε / 3 := by
      simpa [Real.dist_eq] using hJ₁ j hjJ₁
    have h2 :
        |∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2| < ε / 3 := by
      calc
        |∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2|
          ≤ ∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              |Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
              Real.pi * |(k : ℝ)| * ‖c (σ j) k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg ‖c (σ j) k‖)]
        _ ≤ Real.pi * C₁ ^ 2 / ((M : ℝ) + 1) :=
            tail_hHalf_bound_of_h1 (c (σ j)) M (σ j) hM1 (hH1 (σ j))
        _ < ε / 3 := htail_lt
    have h3 :
        |∑' k : {k : ℤ // k ∉ SM}, Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2| < ε / 3 := by
      have hnorm_sum : Summable (fun k : {k : ℤ // k ∉ SM} ↦
          ‖Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2‖) := by
        have heq : (fun k : {k : ℤ // k ∉ SM} ↦ ‖Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2‖) =
            fun k ↦ Real.pi * |(k.val : ℝ)| * ‖cStar k.val‖ ^ 2 := by
          ext k
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_nonneg (sq_nonneg ‖cStar k.val‖)]
        rw [heq]
        exact hsum_hHalf_abs.subtype (fun k ↦ k ∉ SM)
      have hle_tsum :
          |∑' k : {k : ℤ // k ∉ SM}, Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2| ≤
            ∑' k : {k : ℤ // k ∉ SM}, Real.pi * |(k.val : ℝ)| * ‖cStar k.val‖ ^ 2 := by
        have h := norm_tsum_le_tsum_norm hnorm_sum
        rw [Real.norm_eq_abs] at h
        have hcongr :
            (∑' k : {k : ℤ // k ∉ SM}, ‖Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2‖) =
              ∑' k : {k : ℤ // k ∉ SM}, Real.pi * |(k.val : ℝ)| * ‖cStar k.val‖ ^ 2 := by
          refine tsum_congr fun k ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_nonneg (sq_nonneg ‖cStar k.val‖)]
        rwa [hcongr] at h
      have htsum_eq :
          (∑' k : {k : ℤ // k ∉ SM}, Real.pi * |(k.val : ℝ)| * ‖cStar k.val‖ ^ 2) =
            ∑' k : ℤ, (if (M : ℤ) < |k| then Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2 else 0) := by
        symm
        rw [← tsum_subtype_eq_of_support_subset (s := {k : ℤ | k ∉ SM}) (f := fun k ↦
          if (M : ℤ) < |k| then Real.pi * |(k : ℝ)| * ‖cStar k‖ ^ 2 else 0)]
        · refine tsum_congr fun k ↦ ?_
          have hgt : (M : ℤ) < |k.val| := by
            have hnot := k.property
            simp only [SM, Set.mem_ofPred_eq, Finset.mem_Icc] at hnot
            rw [lt_abs]
            omega
          simp [hgt]
        · intro k hk
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
          simp only [SM, Set.mem_ofPred_eq, Finset.mem_Icc]
          rw [lt_abs] at hk
          omega
      exact hle_tsum.trans_lt (htsum_eq ▸ (hstar_tail_hHalf M hM1).trans_lt htail_lt)
    rw [Real.dist_eq, hN_split, hstar_split]
    have hrew :
        (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) +
          (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
            Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
        ((∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) +
          ∑' k : {k : ℤ // k ∉ SM}, Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2) =
        ((∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
          (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2)) +
        (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
          Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
        (∑' k : {k : ℤ // k ∉ SM}, Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2) := by ring
    rw [hrew]
    have habs1 := abs_sub
      (((∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
        (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2)) +
      (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
        Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2))
      (∑' k : {k : ℤ // k ∉ SM}, Real.pi * (k.val : ℝ) * ‖cStar k.val‖ ^ 2)
    have habs2 := abs_add_le
      ((∑ k ∈ SM, Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2) -
        (∑ k ∈ SM, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2))
      (∑ k ∈ (Finset.Icc (-(σ j : ℤ)) (σ j)).filter (fun k ↦ (M : ℤ) < |k|),
        Real.pi * (k : ℝ) * ‖c (σ j) k‖ ^ 2)
    linarith
  exact ⟨σ, cStar, hσ_mono, hsum_norm, hsum_hHalf, hlim_k, hxStar_cont, hxStar_per,
    hcoeff_star, hunif, hhHalf_lim⟩

end FourierUniquenessAndCompactness

end TauCeti

