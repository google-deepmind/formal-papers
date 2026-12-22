module

public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Specht Degree Bounds, Frobenius Rim-Hook Ratios, and Cycle Character Bounds

This module establishes unitary Specht character bounds, partition-counting estimates by first-row
length, hook-length depth dimension bounds, Frobenius beta-number rim-hook ratios, and
Murnaghan–Nakayama single-cycle character bounds for finite symmetric groups.

## Main declarations

* `PaperLib.Equiv.Perm.natAbs_spechtChar_le_standardCount`,
  `PaperLib.Equiv.Perm.natAbs_spechtCharValue_le_standardCount`
* `PaperLib.Nat.Partition.card_partition_rowLen_zero_eq_le`
* `PaperLib.YoungDiagram.mul_rowLen_le_card`,
  `PaperLib.YoungDiagram.standardCount_le_pow_sub_rowLen_zero`
* `PaperLib.YoungDiagram.IsRimHook.eq_of_card_eq_of_min_rimHookRows_eq`,
  `PaperLib.YoungDiagram.IsRimHook.standardCount_mul_choose_le`
* `PaperLib.Equiv.Perm.natAbs_spechtChar_mul_le_of_isCycle`,
  `PaperLib.Equiv.Perm.natAbs_spechtChar_mul_choose_le_of_isCycle`

## References

* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Math. 682,
  Springer-Verlag, Berlin, 1978.
* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42, Springer, New York, 1977.
* M. Kassabov, *Symmetric groups and expander graphs*, Invent. Math. 170 (2007), 327–354.
* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib

/-! ### 1. Unitary Specht character bounds and partition counts -/

namespace Equiv.Perm

section SpechtChar

/-- **Unitary degree bound on Specht characters.** Every Specht character value `χ^μ(σ)` has
absolute value at most `TauCeti.standardCount (YoungDiagram.ofPartition μ)`. -/
theorem natAbs_spechtChar_le_standardCount {n : ℕ} (μ : n.Partition)
    (σ : _root_.Equiv.Perm (Fin n)) :
    (TauCeti.spechtChar μ σ).natAbs ≤
      TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) := by
  classical
  let V := TauCeti.spechtModuleℂ μ
  let f : Module.End ℂ V := V.ρ σ
  let m : ℕ := Fintype.card (_root_.Equiv.Perm (Fin n))
  have hm_ne : m ≠ 0 := Fintype.card_ne_zero
  have hm_cast : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hf_pow : f ^ m = 1 := by
    dsimp only [f, m]
    rw [← map_pow, pow_card_eq_one, map_one]
  let E := (Module.End.finite_hasEigenvalue f).toFinset
  have hdim_c : ∑ z ∈ E, (Module.finrank ℂ (f.eigenspace z) : ℂ) = (Module.finrank ℂ V : ℂ) := by
    simpa using (Module.End.trace_pow_eq_sum_eigenvalue_pow hm_cast hf_pow 0).symm
  have hdim : ∑ z ∈ E, (Module.finrank ℂ (f.eigenspace z) : ℝ) = (Module.finrank ℂ V : ℝ) := by
    exact_mod_cast hdim_c
  have htr : LinearMap.trace ℂ V f = ∑ z ∈ E, (Module.finrank ℂ (f.eigenspace z) : ℂ) * z := by
    simpa using Module.End.trace_pow_eq_sum_eigenvalue_pow hm_cast hf_pow 1
  have hnorm_le : ‖LinearMap.trace ℂ V f‖ ≤ (Module.finrank ℂ V : ℝ) := by
    rw [htr, ← hdim]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
    have hz_pow := Module.End.pow_eq_one_of_hasEigenvalue hf_pow
      ((Module.End.finite_hasEigenvalue f).mem_toFinset.mp hz)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_eq_one_of_pow_eq_one hz_pow hm_ne, mul_one]
  have hchar : LinearMap.trace ℂ V f = (TauCeti.spechtChar μ σ : ℂ) :=
    TauCeti.character_spechtModuleℂ_intCast μ σ
  have hfinrank :
      Module.finrank ℂ V = TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]
  rw [hchar, Complex.norm_intCast, hfinrank] at hnorm_le
  have habs := abs_le.mp hnorm_le
  have hlo : -((TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) : ℤ)) ≤
      TauCeti.spechtChar μ σ := by exact_mod_cast habs.1
  have hhi : TauCeti.spechtChar μ σ ≤
      (TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) : ℤ) := by exact_mod_cast habs.2
  omega

/-- Partition-indexed character table version of
`PaperLib.Equiv.Perm.natAbs_spechtChar_le_standardCount`. -/
theorem natAbs_spechtCharValue_le_standardCount {n : ℕ} (μ ρ : n.Partition) :
    (TauCeti.spechtCharValue μ ρ).natAbs ≤
      TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) := by
  obtain ⟨σ, hσ⟩ := ConjClasses.mk_surjective (TauCeti.partitionEquivConjClasses n ρ)
  rw [TauCeti.spechtCharValue_eq_spechtChar _ _ hσ]
  exact natAbs_spechtChar_le_standardCount μ σ

end SpechtChar

end Equiv.Perm

namespace Nat.Partition

private theorem rowLen_zero_mem_parts {m : ℕ} (hm : 1 ≤ m) (p : m.Partition) :
    (_root_.YoungDiagram.ofPartition p).rowLen 0 ∈ p.parts ∧
      1 ≤ (_root_.YoungDiagram.ofPartition p).rowLen 0 ∧
      (_root_.YoungDiagram.ofPartition p).rowLen 0 ≤ m := by
  have hlen_pos : 0 < (p.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]
    exact Multiset.card_pos.mpr fun hemp ↦ by
      have hs := p.parts_sum
      rw [hemp, Multiset.sum_zero] at hs
      omega
  have hmem : (_root_.YoungDiagram.ofPartition p).rowLen 0 ∈ p.parts := by
    have hm0 : (p.parts.sort (· ≥ ·))[0] ∈ p.parts.sort (· ≥ ·) := List.getElem_mem hlen_pos
    rw [_root_.YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hlen_pos]
    exact (Multiset.mem_sort _).mp hm0
  exact ⟨hmem, p.parts_pos hmem, (Multiset.le_sum_of_mem hmem).trans_eq p.parts_sum⟩

private theorem card_partition_le_two_pow : ∀ m : ℕ, Fintype.card m.Partition ≤ 2 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have _ : Subsingleton (_root_.Nat.Partition 0) := ⟨fun p q ↦ _root_.Nat.Partition.ext (by
        have h0 (r : _root_.Nat.Partition 0) : r.parts = 0 := by
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have h1 := Multiset.le_sum_of_mem hx
          have h2 := r.parts_pos hx
          have h3 := r.parts_sum
          omega
        rw [h0 p, h0 q])⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    · classical
      let f : m.Partition → Σ k : {k : ℕ // k ∈ Finset.Icc 1 m}, (m - k.val).Partition := fun p ↦
        have hk := rowLen_zero_mem_parts hm_pos p
        ⟨⟨(_root_.YoungDiagram.ofPartition p).rowLen 0, Finset.mem_Icc.mpr ⟨hk.2.1, hk.2.2⟩⟩,
          { parts := p.parts.erase ((_root_.YoungDiagram.ofPartition p).rowLen 0)
            parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
            parts_sum := by
              have hs := p.parts_sum
              rw [← Multiset.cons_erase hk.1, Multiset.sum_cons] at hs
              change _ = m - (_root_.YoungDiagram.ofPartition p).rowLen 0
              omega }⟩
      have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦ by
        have hk1 := (rowLen_zero_mem_parts hm_pos p₁).1
        have hk2 := (rowLen_zero_mem_parts hm_pos p₂).1
        have hk_eq : (_root_.YoungDiagram.ofPartition p₁).rowLen 0 =
            (_root_.YoungDiagram.ofPartition p₂).rowLen 0 := congrArg (fun s ↦ s.1.val) heq
        have hp_eq : p₁.parts.erase ((_root_.YoungDiagram.ofPartition p₁).rowLen 0) =
            p₂.parts.erase ((_root_.YoungDiagram.ofPartition p₂).rowLen 0) :=
          congrArg (fun s ↦ s.2.parts) heq
        refine _root_.Nat.Partition.ext ?_
        rw [← Multiset.cons_erase hk1, ← Multiset.cons_erase hk2, hp_eq, hk_eq]
      have hgeom : ∀ r : ℕ, (∑ j ∈ Finset.range r, 2 ^ j) ≤ 2 ^ r := fun r ↦ by
        induction r with
        | zero => simp
        | succ r _ =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
      have himg : (Finset.Icc 1 m).image (fun k ↦ m - k) = Finset.range m := by
        ext j
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
        exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨m - j, ⟨by omega, by omega⟩, by omega⟩⟩
      calc
        Fintype.card m.Partition ≤
            Fintype.card (Σ k : {k : ℕ // k ∈ Finset.Icc 1 m}, (m - k.val).Partition) :=
          Fintype.card_le_of_injective f hf_inj
        _ = ∑ k ∈ (Finset.Icc 1 m).attach, Fintype.card (m - k.val).Partition := by
          rw [Fintype.card_sigma, Finset.univ_eq_attach]
        _ ≤ ∑ k ∈ (Finset.Icc 1 m).attach, 2 ^ (m - k.val) := Finset.sum_le_sum fun k _ ↦ by
          have hk_mem := Finset.mem_Icc.mp k.property
          exact ih (m - k.val) (by omega)
        _ = ∑ k ∈ Finset.Icc 1 m, 2 ^ (m - k) :=
          Finset.sum_attach (Finset.Icc 1 m) fun k ↦ 2 ^ (m - k)
        _ = ∑ j ∈ Finset.range m, 2 ^ j := by
          rw [← himg, Finset.sum_image fun k₁ hk₁ k₂ hk₂ _ ↦ by
            rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
            omega]
        _ ≤ 2 ^ m := hgeom m

/-- **Number of partitions of `N` with first row `N - D` (`D ≤ N`).** -/
theorem card_partition_rowLen_zero_eq_le {N D : ℕ} (hD : D ≤ N) :
    (((Finset.univ : Finset N.Partition).filter
      fun μ ↦ (_root_.YoungDiagram.ofPartition μ).rowLen 0 = N - D).card) ≤ 2 ^ D := by
  classical
  rcases Nat.eq_or_lt_of_le hD with rfl | hDN
  · rcases Nat.eq_zero_or_pos D with rfl | hD_pos
    · exact (Finset.card_le_univ _).trans (card_partition_le_two_pow 0)
    · have hemp : ((Finset.univ : Finset D.Partition).filter
          fun μ ↦ (_root_.YoungDiagram.ofPartition μ).rowLen 0 = D - D) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
        have h1 := (rowLen_zero_mem_parts hD_pos μ).2.1
        have h2 := (Finset.mem_filter.mp hμ).2
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  · let S := (Finset.univ : Finset N.Partition).filter
      fun μ ↦ (_root_.YoungDiagram.ofPartition μ).rowLen 0 = N - D
    let g : {μ : N.Partition // μ ∈ S} → D.Partition := fun ⟨μ, hμ⟩ ↦
      have hmem : N - D ∈ μ.parts :=
        (Finset.mem_filter.mp hμ).2 ▸ (rowLen_zero_mem_parts (by omega) μ).1
      { parts := μ.parts.erase (N - D)
        parts_pos := fun hx ↦ μ.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          have hs := μ.parts_sum
          rw [← Multiset.cons_erase hmem, Multiset.sum_cons] at hs
          omega }
    have hg_inj : Function.Injective g := fun ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩ heq ↦ by
      have hm₁ : N - D ∈ μ₁.parts :=
        (Finset.mem_filter.mp hμ₁).2 ▸ (rowLen_zero_mem_parts (by omega) μ₁).1
      have hm₂ : N - D ∈ μ₂.parts :=
        (Finset.mem_filter.mp hμ₂).2 ▸ (rowLen_zero_mem_parts (by omega) μ₂).1
      have hp : μ₁.parts.erase (N - D) = μ₂.parts.erase (N - D) :=
        congrArg _root_.Nat.Partition.parts heq
      refine Subtype.ext (_root_.Nat.Partition.ext ?_)
      rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hp]
    exact (Fintype.card_coe S).symm.trans_le
      ((Fintype.card_le_of_injective g hg_inj).trans (card_partition_le_two_pow D))

end Nat.Partition

/-! ### 2. Hook-length tail bounds, rim-hook uniqueness, and Frobenius beta-number ratios -/

namespace YoungDiagram

section
open _root_.YoungDiagram

/-- Rectangular containment bound: rows `0, …, i` each contain at least `D.rowLen i` cells. -/
theorem mul_rowLen_le_card (D : YoungDiagram) (i : ℕ) :
    (i + 1) * D.rowLen i ≤ D.card := by
  have hsub : Finset.range (i + 1) ×ˢ Finset.range (D.rowLen i) ⊆ D.cells := fun ⟨r, c⟩ hmem ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    exact (D.mem_cells _).mpr
      (D.mem_iff_lt_rowLen.mpr (hmem.2.trans_le (D.rowLen_anti r i (Nat.lt_succ_iff.mp hmem.1))))
  calc
    (i + 1) * D.rowLen i = (Finset.range (i + 1) ×ˢ Finset.range (D.rowLen i)).card := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    _ ≤ D.cells.card := Finset.card_le_card hsub

private def botDiagram (D : YoungDiagram) : YoungDiagram where
  cells := (D.cells.filter fun c ↦ 1 ≤ c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    rintro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ hle hmem
    obtain ⟨⟨r₀, c₀⟩, hf, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hc₀, _⟩ := Finset.mem_filter.mp hf
    rw [Prod.mk.injEq] at heq
    have hle_prod := Prod.mk_le_mk.mp hle
    have hmem₁ : (r₁ + 1, c₁) ∈ D.cells :=
      (D.mem_cells _).mpr (D.isLowerSet
        (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) ((D.mem_cells _).mp hc₀))
    exact Finset.mem_image.mpr ⟨(r₁ + 1, c₁), Finset.mem_filter.mpr ⟨hmem₁, by omega⟩, by simp⟩

private theorem mem_botDiagram_iff {D : YoungDiagram} {r c : ℕ} :
    (r, c) ∈ botDiagram D ↔ (r + 1, c) ∈ D := by
  rw [← mem_cells, botDiagram]
  change (r, c) ∈ (D.cells.filter fun x ↦ 1 ≤ x.1).image (fun x ↦ (x.1 - 1, x.2)) ↔ (r + 1, c) ∈ D
  simp only [Finset.mem_image, Finset.mem_filter, mem_cells]
  refine ⟨fun ⟨⟨r₀, c₀⟩, ⟨hm, _⟩, heq⟩ ↦ ?_, fun hm ↦ ⟨(r + 1, c), ⟨hm, by omega⟩, by simp⟩⟩
  rw [Prod.mk.injEq] at heq
  have hr_eq : r + 1 = r₀ := by omega
  rwa [hr_eq, heq.2.symm]

private theorem botDiagram_mono {D₁ D₂ : YoungDiagram} (h : D₁ ≤ D₂) :
    botDiagram D₁ ≤ botDiagram D₂ :=
  fun ⟨_, _⟩ hm ↦ mem_botDiagram_iff.mpr (h (mem_botDiagram_iff.mp hm))

private theorem cells_eq_rowZero_union_botDiagram (D : YoungDiagram) :
    D.cells = ((Finset.range (D.rowLen 0)).image fun j ↦ (0, j)) ∪
      ((botDiagram D).cells.image fun c ↦ (c.1 + 1, c.2)) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, mem_cells]
  rcases r with _ | r'
  · simp only [mem_iff_lt_rowLen, Prod.mk.injEq, true_and, exists_eq_right]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨a, _, hp⟩ ↦ absurd hp.1 (Nat.succ_ne_zero a.1)⟩
  · refine ⟨fun hm ↦ Or.inr ⟨(r', c), mem_botDiagram_iff.mpr hm, rfl⟩, ?_⟩
    rintro (⟨_, _, hp⟩ | ⟨⟨r₀, c₀⟩, hbot, hp⟩)
    · cases hp
    · rw [Prod.mk.injEq] at hp
      have hrc : r' = r₀ ∧ c = c₀ := ⟨by omega, hp.2.symm⟩
      rwa [hrc.1, hrc.2, ← mem_botDiagram_iff]

private theorem disjoint_rowZero_botDiagram (D : YoungDiagram) :
    Disjoint ((Finset.range (D.rowLen 0)).image fun j ↦ (0, j))
      ((botDiagram D).cells.image fun c ↦ (c.1 + 1, c.2)) :=
  Finset.disjoint_left.mpr fun _ hx₀ hx₁ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₀
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₁
    cases heq

private theorem rowLen_zero_add_card_botDiagram (D : YoungDiagram) :
    D.rowLen 0 + (botDiagram D).card = D.card := by
  have hc := congrArg Finset.card (cells_eq_rowZero_union_botDiagram D)
  rw [Finset.card_union_of_disjoint (disjoint_rowZero_botDiagram D),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Finset.card_range,
    Finset.card_image_of_injective _ (fun a b h ↦ by
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2)] at hc
  exact hc.symm

private theorem rowLen_botDiagram (D : YoungDiagram) (r : ℕ) :
    (botDiagram D).rowLen r = D.rowLen (r + 1) := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    exact (mem_iff_lt_rowLen.mp (mem_botDiagram_iff.mp (mem_iff_lt_rowLen.mpr hlt))).false
  · by_contra! hlt
    exact (mem_iff_lt_rowLen.mp (mem_botDiagram_iff.mpr (mem_iff_lt_rowLen.mpr hlt))).false

private theorem colLen_botDiagram_add_one {D : YoungDiagram} {r c : ℕ}
    (hm : (r, c) ∈ botDiagram D) : (botDiagram D).colLen c + 1 = D.colLen c := by
  have hc_pos : 1 ≤ D.colLen c :=
    mem_iff_lt_colLen.mp (D.up_left_mem (Nat.zero_le _) le_rfl (mem_botDiagram_iff.mp hm))
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hb : (D.colLen c - 1, c) ∈ botDiagram D := mem_iff_lt_colLen.mpr (by omega)
    have hd : (D.colLen c, c) ∈ D := by
      simpa [Nat.sub_add_cancel hc_pos] using mem_botDiagram_iff.mp hb
    exact (mem_iff_lt_colLen.mp hd).false
  · by_contra! hlt
    exact (mem_iff_lt_colLen.mp (mem_botDiagram_iff.mpr (mem_iff_lt_colLen.mpr hlt))).false

private theorem hookLength_botDiagram {D : YoungDiagram} {r c : ℕ}
    (hm : (r, c) ∈ botDiagram D) :
    (botDiagram D).hookLength (r, c) = D.hookLength (r + 1, c) := by
  have hcol := colLen_botDiagram_add_one hm
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_botDiagram]
  omega

private theorem prod_hookLength_cells_eq (D : YoungDiagram) :
    (∏ c ∈ D.cells, D.hookLength c) =
      (∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j)) *
        (∏ c ∈ (botDiagram D).cells, (botDiagram D).hookLength c) := by
  conv_lhs => rw [cells_eq_rowZero_union_botDiagram D]
  rw [Finset.prod_union (disjoint_rowZero_botDiagram D),
    Finset.prod_image (fun _ _ _ _ h ↦ by injection h),
    Finset.prod_image (fun a _ b _ h ↦ by
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2)]
  exact congrArg ((∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j)) * ·)
    (Finset.prod_congr rfl fun ⟨r, c⟩ hm ↦
      (hookLength_botDiagram (((botDiagram D).mem_cells _).mp hm)).symm)

private theorem prod_range_sub_eq_factorial (m : ℕ) :
    (∏ j ∈ Finset.range m, (m - j)) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm (m + 1)]
    exact congrArg (· * (m + 1))
      ((Finset.prod_congr rfl fun k _ ↦ Nat.succ_sub_succ m k).trans ih)

private theorem standardCount_le_botDiagram_mul_choose (D : YoungDiagram) :
    TauCeti.standardCount D ≤
      TauCeti.standardCount (botDiagram D) * D.card.choose (botDiagram D).card := by
  let d := (botDiagram D).card
  let P₀ := ∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j)
  let Pb := ∏ c ∈ (botDiagram D).cells, (botDiagram D).hookLength c
  have hd_le : d ≤ D.card := by
    have h := rowLen_zero_add_card_botDiagram D
    omega
  have hr0 : D.rowLen 0 = D.card - d := by
    have h := rowLen_zero_add_card_botDiagram D
    omega
  have hrow0_ge : (D.card - d).factorial ≤ P₀ := by
    dsimp only [P₀]
    rw [hr0, ← prod_range_sub_eq_factorial (D.card - d)]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    simp only [hookLength_def, armLength_def, hr0]
    omega
  have hf_hl : TauCeti.standardCount D * (P₀ * Pb) = D.card.factorial := by
    have h := TauCeti.standardCount_mul_prod_hookLength D
    rwa [prod_hookLength_cells_eq D] at h
  have hb_hl := TauCeti.standardCount_mul_prod_hookLength (botDiagram D)
  have hch := Nat.choose_mul_factorial_mul_factorial hd_le
  refine Nat.le_of_mul_le_mul_right ?_
    (Nat.mul_pos (Nat.factorial_pos (D.card - d)) (Nat.factorial_pos d))
  calc
    TauCeti.standardCount D * ((D.card - d).factorial * d.factorial) =
        TauCeti.standardCount D * (D.card - d).factorial *
          (TauCeti.standardCount (botDiagram D) * Pb) := by rw [hb_hl, mul_assoc]
    _ ≤ TauCeti.standardCount D * P₀ * (TauCeti.standardCount (botDiagram D) * Pb) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrow0_ge)
    _ = TauCeti.standardCount (botDiagram D) * (TauCeti.standardCount D * (P₀ * Pb)) := by ring
    _ = (TauCeti.standardCount (botDiagram D) * D.card.choose d) *
          ((D.card - d).factorial * d.factorial) := by
      rw [hf_hl, ← hch]
      ring

/-- **Specht dimension bound in terms of depth `|Y| - Y.rowLen 0`.** -/
theorem standardCount_le_pow_sub_rowLen_zero (Y : YoungDiagram) :
    TauCeti.standardCount Y ≤ Y.card ^ (Y.card - Y.rowLen 0) := by
  set D := Y.card - Y.rowLen 0
  have hd_eq : (botDiagram Y).card = D := by
    have h := rowLen_zero_add_card_botDiagram Y
    omega
  have hbot_le : TauCeti.standardCount (botDiagram Y) ≤ D.factorial := by
    rw [← hd_eq, ← TauCeti.standardCount_mul_prod_hookLength (botDiagram Y)]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ (botDiagram Y).hookLength_pos _)
  calc
    TauCeti.standardCount Y ≤ TauCeti.standardCount (botDiagram Y) * Y.card.choose D := by
      simpa only [hd_eq] using standardCount_le_botDiagram_mul_choose Y
    _ ≤ D.factorial * Y.card.choose D := Nat.mul_le_mul_right _ hbot_le
    _ = Y.card.descFactorial D := (Nat.descFactorial_eq_factorial_mul_choose Y.card D).symm
    _ ≤ Y.card ^ D := Nat.descFactorial_le_pow Y.card D

/-- **A rim hook removed from `μ` is uniquely determined by its size and its top row.** -/
theorem IsRimHook.eq_of_card_eq_of_min_rimHookRows_eq {μ τ₁ τ₂ : YoungDiagram} {a b₁ b₂ : ℕ}
    (h₁ : μ.IsRimHook τ₁) (h₂ : μ.IsRimHook τ₂) (hcard : τ₁.card = τ₂.card)
    (hab₁ : μ.rimHookRows τ₁ = Finset.Icc a b₁) (hab₂ : μ.rimHookRows τ₂ = Finset.Icc a b₂) :
    τ₁ = τ₂ := by
  let r := μ.colLen 0
  have hb₁ : b₁ < r := h₁.lt_colLen_of_rimHookRows_eq_Icc hab₁
  have hb₂ : b₂ < r := h₂.lt_colLen_of_rimHookRows_eq_Icc hab₂
  have hc₁ := h₁.card_add_betaNumber hab₁ hb₁
  have hc₂ := h₂.card_add_betaNumber hab₂ hb₂
  have hv_eq : τ₁.betaNumber r b₁ = τ₂.betaNumber r b₂ := by omega
  let x := μ.betaNumber r a
  have hup₁ : τ₁.betaNumber r b₁ + (μ.card - τ₁.card) = x := by
    have hlt := h₁.card_lt
    omega
  have hup₂ : τ₂.betaNumber r b₂ + (μ.card - τ₂.card) = x := by
    have hlt := h₂.card_lt
    omega
  have hu₁ := congrArg Set.range (h₁.update_betaNumber_eq_comp_cycleIcc hab₁ hb₁)
  have hu₂ := congrArg Set.range (h₂.update_betaNumber_eq_comp_cycleIcc hab₂ hb₂)
  rw [hup₁, EquivLike.range_comp] at hu₁
  rw [hup₂, EquivLike.range_comp] at hu₂
  have hrange_eq : Set.range (fun i : Fin r ↦ τ₁.betaNumber r i) =
      Set.range (fun i : Fin r ↦ τ₂.betaNumber r i) := by
    ext z
    have hchar_mem (τ : YoungDiagram) (b : ℕ) (hb : b < r) (h : μ.IsRimHook τ)
        (hab : μ.rimHookRows τ = Finset.Icc a b)
        (hup : τ.betaNumber r b + (μ.card - τ.card) = x) :
        z ∈ Set.range (fun i : Fin r ↦ τ.betaNumber r i) ↔
          z = τ.betaNumber r b ∨
            (z ≠ x ∧ z ∈ Set.range (Function.update (fun i : Fin r ↦ τ.betaNumber r i)
              ⟨b, hb⟩ x)) := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · by_cases hij : i = ⟨b, hb⟩
        · exact Or.inl (hi ▸ congrArg (fun j : Fin r ↦ τ.betaNumber r j) hij)
        · refine Or.inr ⟨fun hzx ↦ ?_, ⟨i, by rwa [Function.update_of_ne hij]⟩⟩
          exact h.betaNumber_ne_betaNumber_add hab i.isLt hb (hi.trans (hzx.trans hup.symm))
      · rintro (rfl | ⟨hne, ⟨i, hi⟩⟩)
        · exact ⟨⟨b, hb⟩, rfl⟩
        · have hij : i ≠ ⟨b, hb⟩ := fun heq ↦ hne (by
            rw [heq, Function.update_self] at hi
            exact hi.symm)
          rw [Function.update_of_ne hij] at hi
          exact ⟨i, hi⟩
    rw [hchar_mem τ₁ b₁ hb₁ h₁ hab₁ hup₁, hchar_mem τ₂ b₂ hb₂ h₂ hab₂ hup₂, hv_eq, hu₁, hu₂]
  have hanti (τ : YoungDiagram) : StrictAnti fun i : Fin r ↦ τ.betaNumber r i :=
    fun _ _ hij ↦ τ.betaNumber_lt_betaNumber hij (Fin.is_lt _)
  rw [(hanti τ₁).range_inj_of_wellFoundedGT (hanti τ₂)] at hrange_eq
  exact eq_of_betaNumber_eq (colLen_le_of_le h₁.le 0) (colLen_le_of_le h₂.le 0)
    fun i hi ↦ congrFun hrange_eq ⟨i, hi⟩

private theorem vand_split {r m : ℕ} (hm : m < r) (g : ℕ → ℕ) :
    (∏ u ∈ Finset.range r, ∏ v ∈ Finset.Ico (u + 1) r, (g u - g v)) =
      (∏ u ∈ Finset.range m, (g u - g m)) * (∏ v ∈ Finset.Ico (m + 1) r, (g m - g v)) *
        (∏ u ∈ (Finset.range r).erase m,
          ∏ v ∈ ((Finset.range r).erase m).filter (u < ·), (g u - g v)) := by
  rw [← Finset.mul_prod_erase (Finset.range r) _ (Finset.mem_range.mpr hm)]
  let F := fun u ↦ ∏ v ∈ ((Finset.range r).erase m).filter (u < ·), (g u - g v)
  have hpart : (Finset.range r).erase m = Finset.range m ∪ Finset.Ico (m + 1) r := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico (m + 1) r) :=
    Finset.disjoint_left.mpr fun u hu hv ↦ by
      rw [Finset.mem_range] at hu
      rw [Finset.mem_Ico] at hv
      omega
  have hinner_lt : ∀ u ∈ Finset.range m,
      (∏ v ∈ Finset.Ico (u + 1) r, (g u - g v)) = (g u - g m) * F u := fun u hu ↦ by
    rw [Finset.mem_range] at hu
    rw [← Finset.mul_prod_erase (Finset.Ico (u + 1) r) _ (Finset.mem_Ico.mpr ⟨hu, hm⟩)]
    refine congrArg ((g u - g m) * ·) (Finset.prod_congr ?_ fun _ _ ↦ rfl)
    ext v
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  have hinner_gt : ∀ u ∈ Finset.Ico (m + 1) r,
      (∏ v ∈ Finset.Ico (u + 1) r, (g u - g v)) = F u := fun u hu ↦ by
    rw [Finset.mem_Ico] at hu
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    omega
  change (∏ v ∈ Finset.Ico (m + 1) r, (g m - g v)) *
    (∏ u ∈ (Finset.range r).erase m, ∏ v ∈ Finset.Ico (u + 1) r, (g u - g v)) =
    (∏ u ∈ Finset.range m, (g u - g m)) * (∏ v ∈ Finset.Ico (m + 1) r, (g m - g v)) *
    (∏ u ∈ (Finset.range r).erase m, F u)
  rw [hpart, Finset.prod_union hdisj, Finset.prod_union hdisj,
    Finset.prod_congr rfl hinner_lt, Finset.prod_mul_distrib, Finset.prod_congr rfl hinner_gt]
  ring

private theorem factorial_eq_prod_range_add_one (n : ℕ) :
    n.factorial = ∏ idx ∈ Finset.range n, (idx + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, mul_comm]

private theorem prod_add_le_choose_mul_prod {m k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ idx < m, idx + 1 ≤ d idx) :
    (∏ idx ∈ Finset.range m, (d idx + k)) ≤
      (m + k).choose k * ∏ idx ∈ Finset.range m, d idx := by
  have hfac_choose : ∀ n : ℕ, n.factorial * (n + k).choose k =
      ∏ idx ∈ Finset.range n, (idx + 1 + k) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Nat.add_choose_mul_factorial_mul_factorial n k
      have h2 : (n + 1 + k).choose k * ((n + 1) * n.factorial) * k.factorial =
          (n + 1 + k) * (n + k).factorial := by
        have h20 := Nat.add_choose_mul_factorial_mul_factorial (n + 1) k
        have hfk : (n + 1 + k).factorial = (n + 1 + k) * (n + k).factorial := by
          conv_lhs => rw [Nat.add_right_comm n 1 k, Nat.factorial_succ]
          rw [Nat.add_right_comm n k 1]
        rwa [Nat.factorial_succ, hfk] at h20
      have hchoose : (n + 1) * (n + 1 + k).choose k = (n + 1 + k) * (n + k).choose k :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos k)) (by
          calc
            (n + 1) * (n + 1 + k).choose k * (n.factorial * k.factorial) =
                (n + 1 + k).choose k * ((n + 1) * n.factorial) * k.factorial := by ring
            _ = (n + 1 + k) * (n + k).factorial := h2
            _ = (n + 1 + k) * ((n + k).choose k * n.factorial * k.factorial) := by rw [← h1]
            _ = (n + 1 + k) * (n + k).choose k * (n.factorial * k.factorial) := by ring)
      rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih]
      calc
        (n + 1) * n.factorial * (n + 1 + k).choose k =
            n.factorial * ((n + 1) * (n + 1 + k).choose k) := by ring
        _ = n.factorial * ((n + 1 + k) * (n + k).choose k) := by rw [hchoose]
        _ = n.factorial * (n + k).choose k * (n + 1 + k) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos m)
  rw [← mul_assoc, hfac_choose m, factorial_eq_prod_range_add_one m,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun idx hidx ↦ by nlinarith [hd idx (Finset.mem_range.mp hidx)]

private theorem strictMono_ge_add_one {m : ℕ} {d : ℕ → ℕ} (hd0 : 0 < m → 1 ≤ d 0)
    (hmono : ∀ idx, idx + 1 < m → d idx < d (idx + 1)) :
    ∀ idx < m, idx + 1 ≤ d idx := by
  intro idx
  induction idx with
  | zero => exact hd0
  | succ idx ih =>
    intro hlt
    have hprev := ih (Nat.lt_of_succ_lt hlt)
    have hstep := hmono idx hlt
    omega

/-- **Multiplicative Frobenius beta-number and hook-length rim-hook inequality.** -/
theorem IsRimHook.standardCount_mul_choose_le {μ τ : YoungDiagram} {a b : ℕ}
    (h : μ.IsRimHook τ) (hab : μ.rimHookRows τ = Finset.Icc a b) :
    TauCeti.standardCount τ * μ.card.choose (μ.card - τ.card) ≤
      TauCeti.standardCount μ * (μ.card - τ.card - 1).choose (b - a) *
        (τ.rowLen b + (μ.card - τ.card)).choose (μ.card - τ.card) *
        (a + (μ.card - τ.card)).choose (μ.card - τ.card) := by
  let D_μ := μ
  let D_τ := τ
  set N := D_μ.card with hN_def
  set k := N - D_τ.card with hk_def
  have hlt_card : D_τ.card < N := h.card_lt
  have hle : a ≤ b := h.le_of_rimHookRows_eq_Icc hab
  set r := D_μ.colLen 0 with hr_def
  have hb_lt : b < r := h.lt_colLen_of_rimHookRows_eq_Icc hab
  have ha_lt : a < r := hle.trans_lt hb_lt
  have hr_τ : D_τ.colLen 0 ≤ r := colLen_le_of_le h.le 0
  set x := D_μ.betaNumber r a with hx_def
  set y := D_τ.betaNumber r b with hy_def
  have hyk : y + k = x := by
    have hc := h.card_add_betaNumber hab hb_lt
    dsimp only [D_μ, D_τ, x, y, k, N] at hc hlt_card ⊢
    omega
  have hβ_lt : ∀ i < a, D_τ.betaNumber r i = D_μ.betaNumber r i := fun i hi ↦
    betaNumber_eq_of_notMem_rimHookRows h.le (by
      rw [hab, Finset.mem_Icc]
      omega)
  have hβ_mid : ∀ i, a ≤ i → i < b → D_τ.betaNumber r i = D_μ.betaNumber r (i + 1) :=
    fun i hai hib ↦ h.betaNumber_eq_betaNumber_succ hab hai hib hb_lt
  have hβ_gt : ∀ i, b < i → D_τ.betaNumber r i = D_μ.betaNumber r i := fun i hi ↦
    betaNumber_eq_of_notMem_rimHookRows h.le (by
      rw [hab, Finset.mem_Icc]
      omega)
  let φ (i : ℕ) : ℕ := if i < a then i else if i < b then i + 1 else i
  have hφ_maps : ∀ i ∈ (Finset.range r).erase b, φ i ∈ (Finset.range r).erase a := fun i hi ↦ by
    rw [Finset.mem_erase, Finset.mem_range] at hi ⊢
    dsimp only [φ]
    split_ifs with h1 h2
    · omega
    · omega
    · omega
  have hφ_lt : ∀ i₁ ∈ (Finset.range r).erase b, ∀ i₂ ∈ (Finset.range r).erase b,
      (i₁ < i₂ ↔ φ i₁ < φ i₂) := fun i₁ h₁' i₂ h₂' ↦ by
    rw [Finset.mem_erase, Finset.mem_range] at h₁' h₂'
    dsimp only [φ]
    split_ifs with ha₁ ha₂ hb₂ hb₁ ha₂' hb₂' ha₂'' hb₂''
    · rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
  have hφ_inj : Set.InjOn φ ((Finset.range r).erase b) := fun i₁ h₁' i₂ h₂' heq ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq ((hφ_lt i₁ h₁' i₂ h₂').mp hlt).ne
    · rfl
    · exact absurd heq ((hφ_lt i₂ h₂' i₁ h₁').mp hgt).ne'
  have hφ_img : ((Finset.range r).erase b).image φ = (Finset.range r).erase a :=
    Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact hφ_maps i hi)
      (by rw [Finset.card_image_of_injOn hφ_inj,
        Finset.card_erase_of_mem (Finset.mem_range.mpr ha_lt),
        Finset.card_erase_of_mem (Finset.mem_range.mpr hb_lt)])
  have hφ_β : ∀ i ∈ (Finset.range r).erase b, D_τ.betaNumber r i = D_μ.betaNumber r (φ i) := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    dsimp only [φ]
    split_ifs with h1 h2
    · exact hβ_lt i h1
    · exact hβ_mid i (Nat.not_lt.mp h1) h2
    · exact hβ_gt i (by omega)
  let P_fact := ∏ j ∈ (Finset.range r).erase a, (D_μ.betaNumber r j).factorial
  have hP_fact_pos : 0 < P_fact := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hfact_μ : (∏ i ∈ Finset.range r, (D_μ.betaNumber r i).factorial) = x.factorial * P_fact :=
    (Finset.mul_prod_erase (Finset.range r) _ (Finset.mem_range.mpr ha_lt)).symm
  have hfact_τ : (∏ i ∈ Finset.range r, (D_τ.betaNumber r i).factorial) = y.factorial * P_fact := by
    rw [← Finset.mul_prod_erase (Finset.range r) _ (Finset.mem_range.mpr hb_lt)]
    refine congrArg (y.factorial * ·) ?_
    dsimp only [P_fact]
    rw [← hφ_img, Finset.prod_image hφ_inj]
    exact Finset.prod_congr rfl fun i hi ↦ congrArg Nat.factorial (hφ_β i hi)
  let P_rest := ∏ u ∈ (Finset.range r).erase a,
    ∏ v ∈ ((Finset.range r).erase a).filter (u < ·), (D_μ.betaNumber r u - D_μ.betaNumber r v)
  have hP_rest_pos : 0 < P_rest := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ hv ↦ by
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hv
    exact Nat.sub_pos_of_lt (D_μ.betaNumber_lt_betaNumber hv.2 hv.1.2)
  have hP_rest_eq : (∏ u ∈ (Finset.range r).erase b,
      ∏ v ∈ ((Finset.range r).erase b).filter (u < ·),
        (D_τ.betaNumber r u - D_τ.betaNumber r v)) = P_rest := by
    dsimp only [P_rest]
    rw [← hφ_img, Finset.prod_image hφ_inj]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hfilt_eq : (((Finset.range r).erase b).image φ).filter (φ u < ·) =
        (((Finset.range r).erase b).filter (u < ·)).image φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨v, hv, hzv⟩, hlt⟩ ↦ ⟨v, ⟨hv, (hφ_lt u hu v hv).mpr (hzv ▸ hlt)⟩, hzv⟩,
        fun ⟨v, ⟨hv, hlt⟩, hzv⟩ ↦ ⟨⟨v, hv, hzv⟩, hzv ▸ (hφ_lt u hu v hv).mp hlt⟩⟩
    rw [hfilt_eq, Finset.prod_image (hφ_inj.mono (Finset.filter_subset _ _))]
    exact Finset.prod_congr rfl fun v hv ↦ by
      rw [hφ_β u hu, hφ_β v (Finset.mem_of_mem_filter v hv)]
  have hvand_μ := vand_split ha_lt (D_μ.betaNumber r)
  have hvand_τ := vand_split hb_lt (D_τ.betaNumber r)
  rw [hP_rest_eq] at hvand_τ
  have hIco_split : (∏ v ∈ Finset.Ico (a + 1) r, (x - D_μ.betaNumber r v)) =
      (∏ i ∈ Finset.Ico (a + 1) (b + 1), (x - D_μ.betaNumber r i)) *
        (∏ j ∈ Finset.Ico (b + 1) r, (x - D_μ.betaNumber r j)) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
      rw [Finset.mem_Ico] at hv₁ hv₂
      omega)]
    refine congrArg (Finset.prod · _) (Finset.ext fun _ ↦ ?_)
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hrange_b_split : (∏ u ∈ Finset.range b, (D_τ.betaNumber r u - y)) =
      (∏ i ∈ Finset.range a, (D_μ.betaNumber r i - y)) *
        (∏ i ∈ Finset.Ico (a + 1) (b + 1), (D_μ.betaNumber r i - y)) := by
    have hb_u : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
      ext _
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hb_u, Finset.prod_union (Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦ by
      rw [Finset.mem_range] at hu₁
      rw [Finset.mem_Ico] at hu₂
      omega)]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi ↦ by rw [hβ_lt i (Finset.mem_range.mp hi)]) ?_
    have himg : (Finset.Ico a b).image (· + 1) = Finset.Ico (a + 1) (b + 1) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨v - 1, ⟨by omega, by omega⟩, by omega⟩⟩
    rw [← himg, Finset.prod_image fun _ _ _ _ _ ↦ by omega]
    exact Finset.prod_congr rfl fun u hu ↦ by
      rw [Finset.mem_Ico] at hu
      rw [hβ_mid u hu.1 hu.2]
  have hgt_eq : (∏ v ∈ Finset.Ico (b + 1) r, (y - D_τ.betaNumber r v)) =
      ∏ j ∈ Finset.Ico (b + 1) r, (y - D_μ.betaNumber r j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hβ_gt j (Finset.mem_Ico.mp hj).1]
  let H_b := ∏ c ∈ Finset.range (D_τ.rowLen b), D_τ.hookLength (b, c)
  let Y_gt := ∏ j ∈ Finset.Ico (b + 1) r, (y - D_μ.betaNumber r j)
  let X_gt := ∏ j ∈ Finset.Ico (b + 1) r, (x - D_μ.betaNumber r j)
  have hy_fact : y.factorial = H_b * Y_gt := by
    have hh := D_τ.prod_hookLength_row_mul_prod_betaNumber_sub_eq_factorial (i := b) hr_τ
    rw [← hy_def] at hh
    change H_b * (∏ v ∈ Finset.Ico (b + 1) r, (y - D_τ.betaNumber r v)) = y.factorial at hh
    rwa [hgt_eq, eq_comm] at hh
  have hx_fact : x.factorial =
      k.factorial * (∏ c ∈ Finset.range (D_τ.rowLen b), (D_τ.hookLength (b, c) + k)) * X_gt := by
    have hyk_prod : ∀ m : ℕ, (m + k).factorial =
        k.factorial * ∏ z ∈ Finset.range m, (m + k - z) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_right_comm m 1 k, Nat.factorial_succ, ih, Finset.prod_range_succ']
        simp only [Nat.sub_zero]
        rw [Finset.prod_congr rfl (fun z _ ↦ show m + k + 1 - (z + 1) = m + k - z by omega)]
        ring
    rw [← hyk, hyk_prod y]
    have hunion := D_τ.image_betaNumber_sub_hookLength_union_image_betaNumber (i := b) hr_τ
    rw [← hy_def] at hunion
    rw [← hunion]
    have hdisj_u : Disjoint
        ((Finset.range (D_τ.rowLen b)).image fun c ↦ y - D_τ.hookLength (b, c))
        ((Finset.Ico (b + 1) r).image (D_τ.betaNumber r)) :=
      Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨j, hj, hzj⟩ := Finset.mem_image.mp hz₂
        exact D_τ.betaNumber_sub_hookLength_ne_betaNumber (Finset.mem_range.mp hc)
          (Finset.mem_Ico.mp hj).2 hzj.symm
    have hinj_c : Set.InjOn (fun c ↦ y - D_τ.hookLength (b, c)) (Finset.range (D_τ.rowLen b)) := by
      intro c₁ hc₁' c₂ hc₂' heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at hc₁' hc₂'
      have hl₁ := D_τ.hookLength_le_betaNumber
        ((D_τ.colLen_anti 0 c₁ (Nat.zero_le _)).trans hr_τ) hc₁'
      have hl₂ := D_τ.hookLength_le_betaNumber
        ((D_τ.colLen_anti 0 c₂ (Nat.zero_le _)).trans hr_τ) hc₂'
      rw [← hy_def] at hl₁ hl₂
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · have hh := D_τ.hookLength_lt_hookLength_of_col_lt (D_τ.mem_iff_lt_rowLen.mpr hc₂') hlt
        omega
      · rfl
      · have hh := D_τ.hookLength_lt_hookLength_of_col_lt (D_τ.mem_iff_lt_rowLen.mpr hc₁') hgt
        omega
    have hinj_j : Set.InjOn (D_τ.betaNumber r) (Finset.Ico (b + 1) r) :=
      (D_τ.injOn_betaNumber r).mono fun _ hj ↦ (Finset.mem_Ico.mp hj).2
    rw [Finset.prod_union hdisj_u, Finset.prod_image hinj_c, Finset.prod_image hinj_j, mul_assoc]
    refine congrArg (k.factorial * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun c hc ↦ ?_) (Finset.prod_congr rfl fun j hj ↦ ?_))
    · have hl := D_τ.hookLength_le_betaNumber
        ((D_τ.colLen_anti 0 c (Nat.zero_le _)).trans hr_τ) (Finset.mem_range.mp hc)
      omega
    · rw [hβ_gt j (Finset.mem_Ico.mp hj).1, hyk]
  have hfrob_μ := TauCeti.standardCount_mul_prod_factorial_betaNumber D_μ hr_def.symm.le
  have hfrob_τ := TauCeti.standardCount_mul_prod_factorial_betaNumber D_τ hr_τ
  let A_lt := ∏ i ∈ Finset.range a, (D_μ.betaNumber r i - x)
  let B_mid := ∏ i ∈ Finset.Ico (a + 1) (b + 1), (x - D_μ.betaNumber r i)
  have hN_fac : N.factorial = D_τ.card.factorial * k.factorial * N.choose k := by
    have hc := Nat.choose_mul_factorial_mul_factorial hlt_card.le
    rw [← Nat.choose_symm hlt_card.le, ← hk_def] at hc
    linarith [show N.choose k * D_τ.card.factorial * k.factorial =
      D_τ.card.factorial * k.factorial * N.choose k by ring]
  have hb1 : (∏ c ∈ Finset.range (D_τ.rowLen b), (D_τ.hookLength (b, c) + k)) ≤
      (D_τ.rowLen b + k).choose k * H_b := by
    let m := D_τ.rowLen b
    rw [← Finset.prod_range_reflect (fun c ↦ D_τ.hookLength (b, c) + k) m]
    dsimp only [H_b]
    rw [← Finset.prod_range_reflect (fun c ↦ D_τ.hookLength (b, c)) m]
    exact prod_add_le_choose_mul_prod (strictMono_ge_add_one
      (fun _ ↦ D_τ.hookLength_pos _) fun _ _ ↦
        D_τ.hookLength_lt_hookLength_of_col_lt (D_τ.mem_iff_lt_rowLen.mpr (by omega)) (by omega))
  have hb2 : (∏ i ∈ Finset.range a, (D_μ.betaNumber r i - y)) ≤ (a + k).choose k * A_lt := by
    have hrew : ∀ i ∈ Finset.range a, D_μ.betaNumber r i - y = (D_μ.betaNumber r i - x) + k :=
      fun i hi ↦ by
        have hlt := D_μ.betaNumber_lt_betaNumber (Finset.mem_range.mp hi) ha_lt
        omega
    dsimp only [A_lt]
    rw [Finset.prod_congr rfl hrew,
      ← Finset.prod_range_reflect (fun i ↦ (D_μ.betaNumber r i - x) + k) a,
      ← Finset.prod_range_reflect (fun i ↦ D_μ.betaNumber r i - x) a]
    refine prod_add_le_choose_mul_prod (strictMono_ge_add_one (fun ha0 ↦ ?_) fun idx hidx ↦ ?_)
    · have hlt : D_μ.betaNumber r a < D_μ.betaNumber r (a - 1 - 0) :=
        D_μ.betaNumber_lt_betaNumber (by omega) ha_lt
      omega
    · have hlt : D_μ.betaNumber r (a - 1 - idx) < D_μ.betaNumber r (a - 1 - (idx + 1)) :=
        D_μ.betaNumber_lt_betaNumber (by omega) (by omega)
      have h2 : D_μ.betaNumber r a < D_μ.betaNumber r (a - 1 - idx) :=
        D_μ.betaNumber_lt_betaNumber (by omega) ha_lt
      omega
  have hb3 : (∏ i ∈ Finset.Ico (a + 1) (b + 1), (D_μ.betaNumber r i - y)) ≤
      (k - 1).choose (b - a) * B_mid := by
    set hm := b - a with hhm_def
    have himg : (Finset.range hm).image (fun idx ↦ a + 1 + idx) = Finset.Ico (a + 1) (b + 1) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
        fun _ ↦ ⟨i - (a + 1), by omega, by omega⟩⟩
    dsimp only [B_mid]
    rw [← himg, Finset.prod_image (fun _ _ _ _ _ ↦ by omega),
      Finset.prod_image (fun _ _ _ _ _ ↦ by omega)]
    have hu_le : ∀ idx < hm, D_μ.betaNumber r (a + 1 + idx) - y ≤ k - 1 - idx := by
      intro idx
      induction idx with
      | zero =>
        intro h0
        have hlt : D_μ.betaNumber r (a + 1 + 0) < D_μ.betaNumber r a :=
          D_μ.betaNumber_lt_betaNumber (by omega) (by omega)
        omega
      | succ idx ih =>
        intro hlt
        have hprev := ih (Nat.lt_of_succ_lt hlt)
        have hstep : D_μ.betaNumber r (a + 1 + (idx + 1)) < D_μ.betaNumber r (a + 1 + idx) :=
          D_μ.betaNumber_lt_betaNumber (by omega) (by omega)
        have hlow : y < D_μ.betaNumber r (a + 1 + (idx + 1)) := by
          have hb_le : a + 1 + (idx + 1) ≤ b := by omega
          have hlt_b : y < D_μ.betaNumber r b := by
            rw [hy_def, betaNumber_def, betaNumber_def]
            have hrl := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
            dsimp only [D_μ, D_τ] at hrl ⊢
            omega
          rcases eq_or_lt_of_le hb_le with h_eq | h_lt
          · rwa [h_eq]
          · exact hlt_b.trans (D_μ.betaNumber_lt_betaNumber h_lt hb_lt)
        omega
    have hv_ge : ∀ idx < hm, idx + 1 ≤ x - D_μ.betaNumber r (a + 1 + idx) :=
      strictMono_ge_add_one
        (fun h0 ↦ by
          have hlt : D_μ.betaNumber r (a + 1 + 0) < D_μ.betaNumber r a :=
            D_μ.betaNumber_lt_betaNumber (by omega) (by omega)
          omega)
        (fun idx hidx ↦ by
          have h1 : D_μ.betaNumber r (a + 1 + (idx + 1)) < D_μ.betaNumber r (a + 1 + idx) :=
            D_μ.betaNumber_lt_betaNumber (by omega) (by omega)
          have h2 : D_μ.betaNumber r (a + 1 + idx) < D_μ.betaNumber r a :=
            D_μ.betaNumber_lt_betaNumber (by omega) (by omega)
          omega)
    have hprod_u : (∏ idx ∈ Finset.range hm, (D_μ.betaNumber r (a + 1 + idx) - y)) ≤
        hm.factorial * (k - 1).choose hm := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact Finset.prod_le_prod fun idx hidx ↦ hu_le idx (Finset.mem_range.mp hidx)
    have hprod_v :
        hm.factorial ≤ ∏ idx ∈ Finset.range hm, (x - D_μ.betaNumber r (a + 1 + idx)) := by
      rw [factorial_eq_prod_range_add_one hm]
      exact Finset.prod_le_prod fun idx hidx ↦ hv_ge idx (Finset.mem_range.mp hidx)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos hm)
    calc
      hm.factorial * ∏ idx ∈ Finset.range hm, (D_μ.betaNumber r (a + 1 + idx) - y) ≤
          hm.factorial * (hm.factorial * (k - 1).choose hm) := Nat.mul_le_mul_left _ hprod_u
      _ = (k - 1).choose hm * hm.factorial * hm.factorial := by ring
      _ ≤ (k - 1).choose hm *
            (∏ idx ∈ Finset.range hm, (x - D_μ.betaNumber r (a + 1 + idx))) * hm.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod_v)
      _ = hm.factorial *
            ((k - 1).choose hm * ∏ idx ∈ Finset.range hm, (x - D_μ.betaNumber r (a + 1 + idx))) :=
        by ring
  have hA_pos : 0 < A_lt := Finset.prod_pos fun i hi ↦
    Nat.sub_pos_of_lt (D_μ.betaNumber_lt_betaNumber (Finset.mem_range.mp hi) ha_lt)
  have hB_pos : 0 < B_mid := Finset.prod_pos fun i hi ↦
    Nat.sub_pos_of_lt (D_μ.betaNumber_lt_betaNumber (Finset.mem_Ico.mp hi).1
      ((Finset.mem_Ico.mp hi).2.trans_le hb_lt))
  have hHb_pos : 0 < H_b := Finset.prod_pos fun _ _ ↦ D_τ.hookLength_pos _
  have hY_pos : 0 < Y_gt := Finset.prod_pos fun j hj ↦ by
    have hlt := D_τ.betaNumber_lt_betaNumber (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    rw [hβ_gt j (Finset.mem_Ico.mp hj).1, ← hy_def] at hlt
    exact Nat.sub_pos_of_lt hlt
  have hX_pos : 0 < X_gt := Finset.prod_pos fun j hj ↦
    Nat.sub_pos_of_lt (D_μ.betaNumber_lt_betaNumber (hle.trans_lt (Finset.mem_Ico.mp hj).1)
      (Finset.mem_Ico.mp hj).2)
  let Z := D_τ.card.factorial * k.factorial * P_fact * P_rest * H_b * Y_gt * X_gt * A_lt * B_mid
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hZ_pos
  have h1 : TauCeti.standardCount D_τ * (H_b * Y_gt * P_fact) =
      D_τ.card.factorial *
        (((∏ i ∈ Finset.range a, (D_μ.betaNumber r i - y)) *
          (∏ i ∈ Finset.Ico (a + 1) (b + 1), (D_μ.betaNumber r i - y)) * Y_gt) * P_rest) := by
    rwa [hfact_τ, hy_fact, hvand_τ, ← hy_def, hrange_b_split, hgt_eq] at hfrob_τ
  have h2 : TauCeti.standardCount D_μ *
      (k.factorial * (∏ c ∈ Finset.range (D_τ.rowLen b), (D_τ.hookLength (b, c) + k)) *
        X_gt * P_fact) =
      (D_τ.card.factorial * k.factorial * N.choose k) *
        ((A_lt * (B_mid * X_gt)) * P_rest) := by
    rwa [hfact_μ, hx_fact, hN_fac, hvand_μ, ← hx_def, hIco_split] at hfrob_μ
  have hexact : TauCeti.standardCount D_τ * N.choose k * Z =
      TauCeti.standardCount D_μ *
        (((∏ c ∈ Finset.range (D_τ.rowLen b), (D_τ.hookLength (b, c) + k)) *
            (∏ i ∈ Finset.range a, (D_μ.betaNumber r i - y))) *
          (∏ i ∈ Finset.Ico (a + 1) (b + 1), (D_μ.betaNumber r i - y))) *
        (D_τ.card.factorial * k.factorial * P_fact * P_rest * Y_gt * X_gt) := by
    dsimp only [Z]
    calc
      TauCeti.standardCount D_τ * N.choose k *
          (D_τ.card.factorial * k.factorial * P_fact * P_rest * H_b * Y_gt * X_gt * A_lt * B_mid) =
        (TauCeti.standardCount D_τ * (H_b * Y_gt * P_fact)) *
          ((D_τ.card.factorial * k.factorial * N.choose k) *
            ((A_lt * (B_mid * X_gt)) * P_rest)) := by ring
      _ = (D_τ.card.factorial *
            (((∏ i ∈ Finset.range a, (D_μ.betaNumber r i - y)) *
              (∏ i ∈ Finset.Ico (a + 1) (b + 1), (D_μ.betaNumber r i - y)) * Y_gt) * P_rest)) *
          (TauCeti.standardCount D_μ *
            (k.factorial * (∏ c ∈ Finset.range (D_τ.rowLen b), (D_τ.hookLength (b, c) + k)) *
              X_gt * P_fact)) := by rw [h1, ← h2]
      _ = _ := by ring
  rw [hexact]
  have hprod3 := Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3
  calc
    TauCeti.standardCount D_μ *
        (((∏ c ∈ Finset.range (D_τ.rowLen b), (D_τ.hookLength (b, c) + k)) *
            (∏ i ∈ Finset.range a, (D_μ.betaNumber r i - y))) *
          (∏ i ∈ Finset.Ico (a + 1) (b + 1), (D_μ.betaNumber r i - y))) *
        (D_τ.card.factorial * k.factorial * P_fact * P_rest * Y_gt * X_gt) ≤
      TauCeti.standardCount D_μ *
        ((((D_τ.rowLen b + k).choose k * H_b) * ((a + k).choose k * A_lt)) *
          ((k - 1).choose (b - a) * B_mid)) *
        (D_τ.card.factorial * k.factorial * P_fact * P_rest * Y_gt * X_gt) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod3)
    _ = TauCeti.standardCount D_μ * (k - 1).choose (b - a) *
        (D_τ.rowLen b + k).choose k * (a + k).choose k * Z := by
      dsimp only [Z]
      ring

end

end YoungDiagram

/-! ### 3. Single `k`-cycle Murnaghan–Nakayama character bounds -/

namespace Equiv.Perm

section SingleCycleBounds

private theorem min_rimHookRows_eq {μ τ : _root_.YoungDiagram} {a b : ℕ}
    (h : μ.IsRimHook τ) (hab : μ.rimHookRows τ = Finset.Icc a b) :
    (μ.rimHookRows τ).min' h.rimHookRows_nonempty = a :=
  le_antisymm
    (Finset.min'_le _ a (hab ▸ Finset.left_mem_Icc.mpr (h.le_of_rimHookRows_eq_Icc hab)))
    (Finset.le_min' _ _ _ fun _ hx ↦ (Finset.mem_Icc.mp (hab ▸ hx)).1)

private theorem natAbs_spechtChar_mul_le_of_isCycle_core {N k D C M : ℕ}
    {μ : N.Partition}
    (hrow : (_root_.YoungDiagram.ofPartition μ).rowLen 0 ≤ N - D)
    (hcol : (_root_.YoungDiagram.ofPartition μ).colLen 0 ≤ N - D)
    {g : _root_.Equiv.Perm (Fin N)} (hg_cyc : g.IsCycle) (hg_supp : g.supportFinset.card = k)
    (hbinom : ∀ a b τ_b w : ℕ, a ≤ b → 1 ≤ w → (b - a) + w = k →
      a ≤ N - D → τ_b ≤ N - D → (a + 1) * (τ_b + w) ≤ N → (b + 1) * (τ_b + 1) ≤ N →
      C * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤ M * N.choose k) :
    C * (TauCeti.spechtChar μ g).natAbs ≤
      N * M * TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) := by
  classical
  have hk_le_N : k ≤ N := by
    simpa only [hg_supp, Fintype.card_fin] using Finset.card_le_univ g.supportFinset
  set D_μ := _root_.YoungDiagram.ofPartition μ
  have hD_μ_card : D_μ.card = N := _root_.YoungDiagram.card_ofPartition μ
  have hparts_g : g.partition.parts =
      k ::ₘ (1 : _root_.Equiv.Perm (Fin (N - k))).partition.parts := by
    rw [_root_.Equiv.Perm.parts_partition_of_isCycle hg_cyc, Fintype.card_fin, hg_supp,
      _root_.Equiv.Perm.parts_partition, _root_.Equiv.Perm.cycleType_one, zero_add,
      Equiv.Perm.supportFinset_one, Finset.card_empty, Fintype.card_fin, Nat.sub_zero]
  have hmn := TauCeti.spechtChar_eq_sum_rimHook μ g (1 : _root_.Equiv.Perm (Fin (N - k))) hparts_g
  let S_rim := (Finset.univ : Finset (N - k).Partition).filter
    fun τ ↦ D_μ.IsRimHook (_root_.YoungDiagram.ofPartition τ)
  have hchar_one : ∀ τ : (N - k).Partition,
      TauCeti.spechtChar τ 1 = (TauCeti.standardCount (_root_.YoungDiagram.ofPartition τ) : ℤ) :=
    fun τ ↦ by
      have hc := TauCeti.character_spechtModuleℂ_intCast τ 1
      rw [FDRep.character, map_one, LinearMap.trace_one, TauCeti.finrank_spechtModuleℂ,
        TauCeti.finrank_spechtModule] at hc
      exact_mod_cast hc.symm
  have hsum_abs : (TauCeti.spechtChar μ g).natAbs ≤
      ∑ τ ∈ S_rim, TauCeti.standardCount (_root_.YoungDiagram.ofPartition τ) := by
    rw [hmn]
    change (∑ τ ∈ S_rim,
      (-1) ^ D_μ.rimHookHeight (_root_.YoungDiagram.ofPartition τ) *
        TauCeti.spechtChar τ 1).natAbs ≤ _
    have htri : ∀ s : Finset (N - k).Partition,
        (∑ τ ∈ s, (-1) ^ D_μ.rimHookHeight (_root_.YoungDiagram.ofPartition τ) *
          TauCeti.spechtChar τ 1).natAbs ≤
        ∑ τ ∈ s, TauCeti.standardCount (_root_.YoungDiagram.ofPartition τ) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons τ s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
        rw [hchar_one τ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
          one_pow, one_mul, Int.natAbs_natCast]
    exact htri S_rim
  have hS_card : S_rim.card ≤ N := by
    let topRow : {τ : (N - k).Partition // τ ∈ S_rim} → Fin N := fun ⟨τ, hτ⟩ ↦
      have hrim : D_μ.IsRimHook (_root_.YoungDiagram.ofPartition τ) := (Finset.mem_filter.mp hτ).2
      ⟨(D_μ.rimHookRows (_root_.YoungDiagram.ofPartition τ)).min' hrim.rimHookRows_nonempty, by
        obtain ⟨a', b', _, hab'⟩ := hrim.exists_rimHookRows_eq_Icc
        rw [min_rimHookRows_eq hrim hab']
        have hb'_lt := hrim.lt_colLen_of_rimHookRows_eq_Icc hab'
        have hle' := hrim.le_of_rimHookRows_eq_Icc hab'
        omega⟩
    have htop_inj : Function.Injective topRow := fun ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq ↦ by
      have hr₁ : D_μ.IsRimHook (_root_.YoungDiagram.ofPartition τ₁) := (Finset.mem_filter.mp hτ₁).2
      have hr₂ : D_μ.IsRimHook (_root_.YoungDiagram.ofPartition τ₂) := (Finset.mem_filter.mp hτ₂).2
      obtain ⟨a₁, b₁, _, hab₁⟩ := hr₁.exists_rimHookRows_eq_Icc
      obtain ⟨a₂, b₂, _, hab₂⟩ := hr₂.exists_rimHookRows_eq_Icc
      have hv := congrArg Fin.val heq
      dsimp only [topRow] at hv
      rw [min_rimHookRows_eq hr₁ hab₁, min_rimHookRows_eq hr₂ hab₂] at hv
      subst hv
      exact Subtype.ext (_root_.YoungDiagram.ofPartition_injective
        (PaperLib.YoungDiagram.IsRimHook.eq_of_card_eq_of_min_rimHookRows_eq hr₁ hr₂
          (by rw [_root_.YoungDiagram.card_ofPartition, _root_.YoungDiagram.card_ofPartition])
          hab₁ hab₂))
    exact (Fintype.card_coe _).symm.trans_le
      ((Fintype.card_le_of_injective topRow htop_inj).trans_eq (Fintype.card_fin N))
  have hper_term : ∀ τ ∈ S_rim,
      C * TauCeti.standardCount (_root_.YoungDiagram.ofPartition τ) ≤
        M * TauCeti.standardCount D_μ := fun τ hτ ↦ by
    have hrim : D_μ.IsRimHook (_root_.YoungDiagram.ofPartition τ) := (Finset.mem_filter.mp hτ).2
    set D_τ := _root_.YoungDiagram.ofPartition τ
    have hD_τ_card : D_τ.card = N - k := _root_.YoungDiagram.card_ofPartition τ
    have hdiff : D_μ.card - D_τ.card = k := by omega
    obtain ⟨a, b, hab_le, hab⟩ := hrim.exists_rimHookRows_eq_Icc
    have hfrob_ineq := PaperLib.YoungDiagram.IsRimHook.standardCount_mul_choose_le hrim hab
    rw [hdiff, hD_μ_card] at hfrob_ineq
    have hcard_row := hrim.card_add_rowLen hab
    rw [hD_μ_card, hD_τ_card] at hcard_row
    have hrl_b : D_τ.rowLen b < D_μ.rowLen b :=
      _root_.YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hab hab_le le_rfl
    have hrl_ab : D_μ.rowLen b ≤ D_μ.rowLen a := D_μ.rowLen_anti a b hab_le
    have hb_col := hrim.lt_colLen_of_rimHookRows_eq_Icc hab
    have hr0_le := D_μ.rowLen_anti 0 b (Nat.zero_le b)
    have hrect_a : (a + 1) * (D_τ.rowLen b + (D_μ.rowLen a - D_τ.rowLen b)) ≤ N := by
      rw [show D_τ.rowLen b + (D_μ.rowLen a - D_τ.rowLen b) = D_μ.rowLen a by omega, ← hD_μ_card]
      exact PaperLib.YoungDiagram.mul_rowLen_le_card D_μ a
    have hrect_b : (b + 1) * (D_τ.rowLen b + 1) ≤ N :=
      (Nat.mul_le_mul_left _ hrl_b).trans
        ((PaperLib.YoungDiagram.mul_rowLen_le_card D_μ b).trans_eq hD_μ_card)
    have hbinom_bound := hbinom a b (D_τ.rowLen b) (D_μ.rowLen a - D_τ.rowLen b)
      hab_le (by omega) (by omega) (by omega) (by omega) hrect_a hrect_b
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos hk_le_N)
    calc
      C * TauCeti.standardCount D_τ * N.choose k =
          C * (TauCeti.standardCount D_τ * N.choose k) := by ring
      _ ≤ C * (TauCeti.standardCount D_μ * (k - 1).choose (b - a) *
            (D_τ.rowLen b + k).choose k * (a + k).choose k) := Nat.mul_le_mul_left _ hfrob_ineq
      _ = TauCeti.standardCount D_μ *
          (C * (k - 1).choose (b - a) * (D_τ.rowLen b + k).choose k * (a + k).choose k) := by ring
      _ ≤ TauCeti.standardCount D_μ * (M * N.choose k) := Nat.mul_le_mul_left _ hbinom_bound
      _ = M * TauCeti.standardCount D_μ * N.choose k := by ring
  calc
    C * (TauCeti.spechtChar μ g).natAbs ≤
        C * ∑ τ ∈ S_rim, TauCeti.standardCount (_root_.YoungDiagram.ofPartition τ) :=
      Nat.mul_le_mul_left _ hsum_abs
    _ = ∑ τ ∈ S_rim, (C * TauCeti.standardCount (_root_.YoungDiagram.ofPartition τ)) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _τ ∈ S_rim, (M * TauCeti.standardCount D_μ) := Finset.sum_le_sum hper_term
    _ = S_rim.card * (M * TauCeti.standardCount D_μ) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * (M * TauCeti.standardCount D_μ) := Nat.mul_le_mul_right _ hS_card
    _ = N * M * TauCeti.standardCount D_μ := by ring

/-- **Parameterized single-cycle Specht character contraction.** If the Frobenius rim-hook
binomial ratios satisfy `c * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤
N.choose k` over all valid rim-hook coordinates, then `c * |χ^μ(g)| ≤ f^μ`. -/
theorem natAbs_spechtChar_mul_le_of_isCycle {N k D c : ℕ}
    {μ : N.Partition}
    (hrow : (_root_.YoungDiagram.ofPartition μ).rowLen 0 ≤ N - D)
    (hcol : (_root_.YoungDiagram.ofPartition μ).colLen 0 ≤ N - D)
    {g : _root_.Equiv.Perm (Fin N)} (hg_cyc : g.IsCycle) (hg_supp : g.supportFinset.card = k)
    (hbinom : ∀ a b τ_b w : ℕ, a ≤ b → 1 ≤ w → (b - a) + w = k →
      a ≤ N - D → τ_b ≤ N - D → (a + 1) * (τ_b + w) ≤ N → (b + 1) * (τ_b + 1) ≤ N →
      c * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤ N.choose k) :
    c * (TauCeti.spechtChar μ g).natAbs ≤
      TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) := by
  have hN_pos : 0 < N := by
    by_contra hN0
    have h0 : N = 0 := by omega
    subst h0
    exact hg_cyc.ne_one (Subsingleton.elim g 1)
  have hcore := natAbs_spechtChar_mul_le_of_isCycle_core (C := c * N) (M := 1)
    hrow hcol hg_cyc hg_supp
    (fun a b τ_b w hab hw hkw ha hτb hra hrb ↦ by
      simpa only [one_mul] using hbinom a b τ_b w hab hw hkw ha hτb hra hrb)
  rw [mul_one] at hcore
  exact Nat.le_of_mul_le_mul_left
    ((by ring : N * (c * (TauCeti.spechtChar μ g).natAbs) =
      c * N * (TauCeti.spechtChar μ g).natAbs).trans_le hcore) hN_pos

/-- **Closed-form single-cycle Specht character bound in terms of `N`, `k`, and depth `D`.**
For any single `k`-cycle `g ∈ Sym(N)` and partition `μ ⊢ N` with `rowLen 0 ≤ N - D` and
`colLen 0 ≤ N - D`, `|χ^μ(g)| * N.choose k` is at most
`N * 2 ^ (k - 1) * (Nat.sqrt N + k).choose k * (N - D + k).choose k * f^μ`. -/
theorem natAbs_spechtChar_mul_choose_le_of_isCycle {N k D : ℕ}
    {μ : N.Partition}
    (hrow : (_root_.YoungDiagram.ofPartition μ).rowLen 0 ≤ N - D)
    (hcol : (_root_.YoungDiagram.ofPartition μ).colLen 0 ≤ N - D)
    {g : _root_.Equiv.Perm (Fin N)} (hg_cyc : g.IsCycle) (hg_supp : g.supportFinset.card = k) :
    (TauCeti.spechtChar μ g).natAbs * N.choose k ≤
      N * 2 ^ (k - 1) * (Nat.sqrt N + k).choose k * (N - D + k).choose k *
        TauCeti.standardCount (_root_.YoungDiagram.ofPartition μ) := by
  have hcore := natAbs_spechtChar_mul_le_of_isCycle_core
    (C := N.choose k)
    (M := 2 ^ (k - 1) * (Nat.sqrt N + k).choose k * (N - D + k).choose k)
    hrow hcol hg_cyc hg_supp fun a b τ_b w hab _ _ ha hτb _ hrb ↦ by
      have hmin_le : min a τ_b ≤ Nat.sqrt N := by
        have hsq : (min a τ_b + 1) * (min a τ_b + 1) ≤ N := by
          calc
            (min a τ_b + 1) * (min a τ_b + 1) ≤ (a + 1) * (τ_b + 1) :=
              Nat.mul_le_mul (Nat.add_le_add_right (min_le_left a τ_b) 1)
                (Nat.add_le_add_right (min_le_right a τ_b) 1)
            _ ≤ (b + 1) * (τ_b + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hab 1)
            _ ≤ N := hrb
        exact (Nat.le_add_right _ 1).trans (Nat.le_sqrt.mpr hsq)
      have hpair_le :
          (τ_b + k).choose k * (a + k).choose k ≤
            (Nat.sqrt N + k).choose k * (N - D + k).choose k := by
        rcases le_total a τ_b with haτ | hτa
        · rw [min_eq_left haτ] at hmin_le
          rw [mul_comm]
          exact Nat.mul_le_mul
            (Nat.choose_le_choose k (Nat.add_le_add_right hmin_le k))
            (Nat.choose_le_choose k (Nat.add_le_add_right hτb k))
        · rw [min_eq_right hτa] at hmin_le
          exact Nat.mul_le_mul
            (Nat.choose_le_choose k (Nat.add_le_add_right hmin_le k))
            (Nat.choose_le_choose k (Nat.add_le_add_right ha k))
      have h2k : (k - 1).choose (b - a) ≤ 2 ^ (k - 1) := Nat.choose_le_two_pow (k - 1) (b - a)
      calc
        N.choose k * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k =
            ((k - 1).choose (b - a) * ((τ_b + k).choose k * (a + k).choose k)) * N.choose k := by
          ring
        _ ≤ (2 ^ (k - 1) * ((Nat.sqrt N + k).choose k * (N - D + k).choose k)) * N.choose k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2k hpair_le)
        _ = 2 ^ (k - 1) * (Nat.sqrt N + k).choose k * (N - D + k).choose k * N.choose k := by ring
  simpa only [mul_comm (N.choose k), mul_assoc] using hcore

end SingleCycleBounds

end Equiv.Perm

end PaperLib
