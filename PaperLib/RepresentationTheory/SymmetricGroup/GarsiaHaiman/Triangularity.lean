/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.DunklOpdam
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.Exterior
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.MomentMap
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
import PaperLib.Combinatorics.Young.Content
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.CentralCharacter
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.ContentBound
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulLaplacian
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulLift
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulTrace
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Triangularity for the regular model

The first central power sum bounds the content of any diagram whose column
alternant occurs in Koszul homology. In case of equality the row witness
and a harmonic representative detect every central power sum. Equality of
all content moments then identifies the two diagrams.

## References

* M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. **14** (2001), §3.9.
* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, §§2–4.
-/

public section

open Equiv Finset Matrix
open scoped Kronecker

namespace PaperLib.GarsiaHaiman

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {μ ν : YoungDiagram}

local notation "M" => Matrix (Perm ι) (Perm ι) ℝ

private theorem first_powerSum {X Y : ι → M}
    (h : CherednikPair regularMatrix X Y) (hz : moment (Sum.elim X Y) = 0) :
    ∃ z : ℝ, (2 : ℝ) • (∑ i, X i * Y i) + swapSum ι = (2 * z) • (1 : M) := by
  obtain ⟨z, hc⟩ := h.powerSum_scalar hz 1
  have he := hc (r := id) Function.injective_id
  simp only [pow_one, dunklOpdam_eq, sum_add_distrib, id_eq] at he
  refine ⟨z, ?_⟩
  rw [mul_smul, ← he, smul_add, add_right_inj, two_smul ℝ, swapSum_def]
  exact sum_swap_eq_twice_sum_lt regularMatrix id Function.injective_id

private theorem row_inequality (P Q : ι → M) {z : ℝ}
    (hs : ∑ i, P i * Q i = 0)
    (hz : (2 : ℝ) • (∑ i, (P i + (Q i)ᵀ) * ((P i)ᵀ - Q i)) + swapSum ι =
      (2 * z) • (1 : M))
    (e : ι ≃ ↥μ.cells) {u : Perm ι → ℝ} (hu : u ≠ 0)
    (hur : ∀ i j, (e i).val.1 = (e j).val.1 → regularMatrix (swap i j) *ᵥ u = u)
    (huq : ∀ i, Q i *ᵥ u = 0) :
    (μ.contentSum : ℝ) ≤ z ∧
    ((μ.contentSum : ℝ) = z → (∀ i, ((P i)ᵀ - Q i) *ᵥ u = 0) ∧
      ∃ r : ι ≃ Fin μ.card, ∀ i,
        (∑ j ∈ univ.filter (fun j ↦ r j < r i), regularMatrix (swap i j)) *ᵥ u =
          (YoungDiagram.cellContent (e i) : ℝ) • u) := by
  obtain ⟨hbound, heq⟩ := row_content_bound regularMatrix regularMatrix_transpose e u hur
  rw [← swapSum_def] at hbound heq
  rw [sum_rotation_mul P Q hs] at hz
  have he := congrArg (fun A ↦ u ⬝ᵥ A *ᵥ u) hz
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, sum_mulVec, sub_mulVec, ← mulVec_mulVec, huq, mulVec_zero, sub_zero,
    dotProduct_sum, dotProduct_mulVec u (P _), ← mulVec_transpose] at he
  have hp (i : ι) (_ : i ∈ univ) := dotProduct_self_nonneg ((P i)ᵀ *ᵥ u)
  have hn := sum_nonneg hp
  constructor
  · have hpos := dotProduct_self_pos_iff.mpr hu
    apply le_of_mul_le_mul_right _ hpos
    linarith
  intro hc
  refine ⟨fun i ↦ ?_, heq (by linarith [congrArg (fun x ↦ 2 * x * (u ⬝ᵥ u)) hc])⟩
  rw [sub_mulVec, huq, sub_zero, ← dotProduct_self_eq_zero]
  apply (sum_eq_zero_iff_of_nonneg hp).mp _ i (mem_univ i)
  linarith [congrArg (fun x ↦ 2 * x * (u ⬝ᵥ u)) hc]


private theorem column_inequality {z : ℝ} (f : ι ≃ ↥ν.cells)
    (D B : Matrix (Perm ι × Finset ι) (Perm ι × Finset ι) ℝ)
    (hz : (2 : ℝ) • (D * Dᵀ + Dᵀ * D - (B * Bᵀ + Bᵀ * B)) =
      (2 * z) • 1 - ∑ i, ∑ j, if i = j then 0 else
        regularMatrix (swap i j) ⊗ₖ exteriorPerm (swap i j))
    {v : Perm ι × Finset ι → ℝ} (hv : v ≠ 0) (hd : D *ᵥ v = 0) (ht : Dᵀ *ᵥ v = 0)
    (hvc : ∀ i j, i ≠ j → (f i).val.2 = (f j).val.2 →
      (regularMatrix (swap i j) ⊗ₖ exteriorPerm (swap i j)) *ᵥ v = -v) :
    z ≤ (ν.contentSum : ℝ) ∧ (z = (ν.contentSum : ℝ) →
      (B *ᵥ v = 0 ∧ Bᵀ *ᵥ v = 0) ∧ ∃ r : ι ≃ Fin ν.card, ∀ i,
        (∑ j ∈ univ.filter (fun j ↦ r j < r i),
          regularMatrix (swap i j) ⊗ₖ exteriorPerm (swap i j)) *ᵥ v =
            (YoungDiagram.cellContent (f i) : ℝ) • v) := by
  let R : Perm ι →* Matrix (Perm ι × Finset ι) (Perm ι × Finset ι) ℝ :=
    { toFun σ := regularMatrix σ ⊗ₖ exteriorPerm σ
      map_one' := by simp
      map_mul' := fun σ τ ↦ by simp [mul_kronecker_mul] }
  have ho : ∀ σ, (R σ)ᵀ = R σ⁻¹ := by
    intro σ
    simp [R, ← kroneckerMap_transpose, regularMatrix_transpose, transpose_exteriorPerm]
  obtain ⟨hb, ha⟩ := column_content_bound R ho f v hvc
  dsimp [R] at hb ha
  have he := congrArg (fun A ↦ v ⬝ᵥ A *ᵥ v) hz
  rw [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
    (laplacian_nonneg D v).2.mpr ⟨hd, ht⟩, smul_eq_mul, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at he
  obtain ⟨hn, hk⟩ := laplacian_nonneg B v
  constructor
  · apply le_of_mul_le_mul_right _ (dotProduct_self_pos_iff.mpr hv)
    linarith
  intro hc
  subst z
  exact ⟨hk.mp (by linarith), ha (by linarith)⟩

private theorem row_powerSum {X Y : ι → M} {u : Perm ι → ℝ} (hu : u ≠ 0)
    (hy : ∀ i, Y i *ᵥ u = 0) {n : ℕ} (r : ι ≃ Fin n) (a : ι → ℝ)
    (ha : ∀ i, (∑ j ∈ univ.filter (fun j ↦ r j < r i), regularMatrix (swap i j)) *ᵥ u =
      a i • u) (k : ℕ) {c : ℝ}
    (hc : ∑ i, dunklOpdam regularMatrix X Y i (univ.filter fun j ↦ r j < r i) ^ k =
      c • (1 : M)) :
    ∑ i, a i ^ k = c := by
  have he (i : ι) (l : ℕ) :
      (dunklOpdam regularMatrix X Y i (univ.filter fun j ↦ r j < r i) ^ l) *ᵥ u =
        a i ^ l • u := by
    apply Matrix.pow_mulVec_eq_pow_smul
    rw [dunklOpdam_eq, add_mulVec, ← mulVec_mulVec, hy, mulVec_zero, zero_add, ha]
  apply smul_left_injective ℝ hu
  simpa only [sum_mulVec, he, ← Finset.sum_smul, smul_mulVec, one_mulVec] using
    congrArg (· *ᵥ u) hc

omit [LinearOrder ι] in
private theorem sum_cells (e : ι ≃ ↥μ.cells) (k : ℕ) :
    ∑ c ∈ μ.cells, (YoungDiagram.cellContent c : ℝ) ^ k =
      ∑ i, (YoungDiagram.cellContent (e i) : ℝ) ^ k :=
  (sum_attach _ _).symm.trans (Equiv.sum_comp e _).symm

/-- A column alternant of smaller or equal content in the Koszul homology
of a balanced model must have the shape of the row witness. -/
theorem harmonic_eq_zero (e : ι ≃ ↥μ.cells) (f : ι ≃ ↥ν.cells)
    (hne : ν ≠ μ) (hle : ν.contentSum ≤ μ.contentSum)
    (P Q : ι → M) (hpq : ∀ i j, Commute (P i) (Q j)) (hs : ∑ i, P i * Q i = 0)
    (h : CherednikPair regularMatrix (fun i ↦ P i + (Q i)ᵀ) (fun i ↦ (P i)ᵀ - Q i))
    {u : Perm ι → ℝ} (hu : u ≠ 0)
    (hur : ∀ i j, (e i).val.1 = (e j).val.1 → regularMatrix (swap i j) *ᵥ u = u)
    (huq : ∀ i, Q i *ᵥ u = 0)
    (v : Perm ι × Finset ι → ℝ)
    (hd : (∑ i, P i ⊗ₖ (creation i)ᵀ) *ᵥ v = 0)
    (ht : (∑ i, P i ⊗ₖ (creation i)ᵀ)ᵀ *ᵥ v = 0)
    (hvc : ∀ i j, i ≠ j → (f i).val.2 = (f j).val.2 →
      (regularMatrix (swap i j) ⊗ₖ exteriorPerm (swap i j)) *ᵥ v = -v) : v = 0 := by
  by_contra hv
  have hm := moment_rotation P Q (fun i ↦ hpq i i)
  obtain ⟨z, hz⟩ := first_powerSum h hm
  obtain ⟨hl, hrow⟩ := row_inequality P Q hs hz e hu hur huq
  have hdiff := koszul_laplacian_difference P Q hpq hs h
  dsimp only at hdiff
  rw [hz, smul_kronecker, one_kronecker_one] at hdiff
  obtain ⟨hr, hcol⟩ := column_inequality f _ _ hdiff hv hd ht hvc
  have hle' : (ν.contentSum : ℝ) ≤ μ.contentSum := by exact_mod_cast hle
  obtain ⟨hy, r, ha⟩ := hrow (hl.antisymm (hr.trans hle'))
  obtain ⟨⟨hb, hb'⟩, s, hc⟩ := hcol (hr.antisymm (hle'.trans hl))
  have hD : ∑ i, (P i + (Q i)ᵀ) ⊗ₖ (creation i)ᵀ =
      (∑ i, P i ⊗ₖ (creation i)ᵀ) + (∑ i, Q i ⊗ₖ creation i)ᵀ := by
    simp only [add_kronecker, sum_add_distrib, transpose_sum, ← kroneckerMap_transpose]
  apply hne
  apply PaperLib.YoungDiagram.eq_of_forall_sum_cellContent_pow_eq (R := ℝ)
  intro k
  obtain ⟨c, hsum⟩ := h.powerSum_scalar hm k
  rw [sum_cells f, sum_cells e]
  refine Eq.trans ?_ (row_powerSum hu hy r _ ha k (hsum r.injective)).symm
  exact h.harmonic_powerSum hv (by rw [hD, add_mulVec, hd, hb', add_zero])
    (by rw [hD, transpose_add, transpose_transpose, add_mulVec, ht, hb, add_zero])
    s _ hc k (fun _ ht ↦ hsum ht)

end PaperLib.GarsiaHaiman
