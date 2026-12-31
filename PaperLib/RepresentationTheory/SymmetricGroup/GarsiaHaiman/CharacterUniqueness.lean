/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts

Adapted from caiusdfolkerts/research, 4b455f80df437627864bbf3b44ccd44e03a92de8,
higher_specht_bases/source/higher_specht/verified/basis_continuation02.lean and
remaining03_coefficients.lean.
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.ColumnVanishing
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundSupport
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.GroupTheory.Perm.Transporter

/-!
# Uniqueness in the transformed Macdonald characterization

For `0 < t < 1 < q`, the two column tests and the mean determine a class
function. This is a version of the triangular characterization of Haglund,
Haiman and Loehr.

The signed row characters have a triangular matrix of column sums. Indeed,
the signed count for a fixed pair of labellings is one when rows and columns
meet at most once, and zero otherwise. This is the class-function counterpart
of the tabloid argument in `HigherSpecht.rowLens_le_of_transported_column_ne_zero`.
The key comparison in `HigherSpecht.linearIndependent_of_pairing_key` then
detects the least total content in an expansion. Both arguments come from
Folkerts's Higher Specht formalization.

Now eliminate the column sum at `μ` from two solutions. The strict supports
for the two tests are orthogonal after twisting by sign. The same pairing
is definite up to the factor `(-1)^n`, so the resulting linear combination
vanishes. Normalization then gives equality.

## References

* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), §§1 and 5, (T1), (T2), (N), (A1) and (A2).
* C. Folkerts, *Higher Specht bases for Springer and Δ-Springer rings*,
  doi:10.5281/zenodo.24168184 and companion Lean formalization.
-/

public section

open YoungDiagram PaperLib.YoungDiagram

namespace PaperLib.GarsiaHaiman

open Equiv Finset TauCeti

noncomputable section

variable {n : ℕ}

variable {μ ν : YoungDiagram}

private def columnSum (d : Fin n ≃ ↥ν.cells) : (Perm (Fin n) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ σ : Perm (Fin n) with ∀ i, (d (σ i)).val.2 = (d i).val.2, f σ
  map_add' f g := by simp [sum_add_distrib]
  map_smul' c f := by simp [mul_sum]

private def signedRows (e : Fin n ≃ ↥μ.cells) : ClassFunction ℂ (Perm (Fin n)) :=
  ⟨fun σ ↦ ∑ π : Perm (Fin n), if ∀ i, (e (π (σ i))).val.1 = (e (π i)).val.1
      then ((Perm.sign σ : ℤ) : ℂ) else 0, by
    refine ClassFunction.mem_iff.mpr fun σ τ ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π ↦ ?_
    have hs : Perm.sign (τ * σ * τ⁻¹) = Perm.sign σ := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    refine if_congr ?_ (by rw [hs]) rfl
    rw [← τ.forall_congr_right]
    simp⟩

private lemma sign_count (z : Fin n → ℕ × ℕ) [Decidable (Function.Injective z)] :
    (∑ σ : Perm (Fin n) with ∀ i, z (σ i) = z i, ((Perm.sign σ : ℤ) : ℂ)) =
      if Function.Injective z then 1 else 0 := by
  rw [← Int.cast_sum]
  split
  · next hi =>
      rw [sum_sign_filter_forall_apply_eq_of_injective (g := z) hi (τ₀ := 1) (fun _ ↦ rfl)]
      simp
  · next hn =>
      rw [not_ne_iff.mp (fun h ↦ hn (injective_of_sum_sign_filter_forall_apply_eq_ne_zero h).1),
        Int.cast_zero]

private lemma columnSum_signedRows_ne_zero_iff (e : Fin n ≃ ↥μ.cells) (d : Fin n ≃ ↥ν.cells) :
    columnSum d (signedRows e).val ≠ 0 ↔
      ∃ π : Perm (Fin n), Function.Injective fun i ↦ ((e (π i)).val.1, (d i).val.2) := by
  classical
  let z (π : Perm (Fin n)) (i : Fin n) := ((e (π i)).val.1, (d i).val.2)
  have he : columnSum d (signedRows e).val =
      ((univ.filter fun π ↦ Function.Injective (z π)).card : ℂ) := by
    simp only [columnSum, signedRows, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_comm, ← sum_boole]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [← sign_count]
    simp only [sum_filter, z, Prod.mk.injEq, forall_and, ite_and]
    exact sum_congr rfl fun σ _ ↦ by split_ifs <;> rfl
  rw [he, Ne, Nat.cast_eq_zero, ← ne_eq, ← Nat.pos_iff_ne_zero, card_pos, filter_nonempty_iff]
  simp [z]

private def shapeLabels (p : n.Partition) : Fin n ≃ ↥(ofPartition p).cells :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card_ofPartition p)).symm

/-- Vanishing of the pairings at and above a key kills the corresponding
coefficient. The diagonal hypothesis allows different indices to have the same key. -/
private theorem eq_zero_of_pairing_key {R V ι κ : Type*} [CommSemiring R] [NoZeroDivisors R]
    [AddCommMonoid V] [Module R V] [LinearOrder κ]
    (key : ι → κ) (L : ι → Module.Dual R V) (v : ι → V)
    (hzero : ∀ i j, i ≠ j → key j ≤ key i → L i (v j) = 0)
    (hdiag : ∀ i, L i (v i) ≠ 0) (s : Finset ι) (c : ι → R)
    {i : ι} (hi : i ∈ s)
    (h : ∀ j ∈ s, key i ≤ key j → L j (∑ l ∈ s, c l • v l) = 0) : c i = 0 := by
  classical
  by_contra hci
  let support := s.filter fun j => c j ≠ 0
  have hsupport : support.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨j, hj, hmax⟩ := support.exists_max_image key hsupport
  have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hp := h j hjs (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))
  rw [map_sum, Finset.sum_eq_single_of_mem j hjs, map_smul, smul_eq_mul] at hp
  · exact (mul_ne_zero hcj (hdiag j)) hp
  · intro l hl hlj
    by_cases hcl : c l = 0
    · rw [hcl, zero_smul, map_zero]
    rw [map_smul, hzero j l hlj.symm (hmax l (Finset.mem_filter.mpr ⟨hl, hcl⟩)), smul_zero]

private lemma coeff_eq_zero_of_columnSum (a : n.Partition → ℂ) (p : n.Partition)
    (h : ∀ r : n.Partition, (ofPartition r).contentSum ≤ (ofPartition p).contentSum →
      columnSum (shapeLabels r) (∑ l, a l • (signedRows (shapeLabels l)).val) = 0) : a p = 0 := by
  refine eq_zero_of_pairing_key (fun r ↦ OrderDual.toDual (ofPartition r).contentSum)
    (fun r ↦ columnSum (shapeLabels r)) (fun l ↦ (signedRows (shapeLabels l)).val) ?_ ?_
    univ a (mem_univ p) (fun r _ ↦ h r)
  · intro r l hne hle
    change (ofPartition r).contentSum ≤ (ofPartition l).contentSum at hle
    by_contra hn
    obtain ⟨π, hπ⟩ := (columnSum_signedRows_ne_zero_iff _ _).mp hn
    exact hle.not_gt (contentSum_lt_of_injective (π.trans (shapeLabels l)) (shapeLabels r) hπ
      (ofPartition_injective.ne hne.symm))
  · intro r
    exact (columnSum_signedRows_ne_zero_iff _ _).mpr
      ⟨1, fun i j h ↦ (shapeLabels r).injective (Subtype.ext h)⟩

private lemma signedRows_span (f : ClassFunction ℂ (Perm (Fin n))) :
    ∃ a : n.Partition → ℂ, ∑ l, a l • (signedRows (shapeLabels l)).val = f.val := by
  have hi : LinearIndependent ℂ (fun p : n.Partition ↦ signedRows (shapeLabels p)) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha p ↦
      coeff_eq_zero_of_columnSum a p fun r _ ↦ ?_
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, map_zero] using
      congrArg (columnSum (shapeLabels r)) (congrArg Subtype.val ha)
  have hs := hi.span_eq_top_of_card_eq_finrank (by
    rw [ClassFunction.finrank_eq_card_conjClasses, ← Nat.card_congr (partitionEquivConjClasses n),
      Nat.card_eq_fintype_card])
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hs.ge (Submodule.mem_top : f ∈ ⊤))
  refine ⟨a, ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val ha

open scoped ComplexConjugate

private lemma rows_orthogonal {g : Perm (Fin n) → ℂ} (e : Fin n ≃ ↥ν.cells)
    (hg : ∀ d : Fin n ≃ ↥ν.transpose.cells, columnSum d g = 0) :
    ∑ σ, (signedRows e).val σ * ((Perm.sign σ : ℤ) : ℂ) * conj (g σ) = 0 := by
  simp only [signedRows, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun π _ ↦ ?_
  have h := congrArg (conj : ℂ →+* ℂ) (hg ((π.trans e).trans ν.transposeCellsEquiv.symm))
  simp only [columnSum, LinearMap.coe_mk, AddHom.coe_mk, Equiv.trans_apply,
    transposeCellsEquiv_symm_apply, Prod.snd_swap, sum_filter, map_sum, apply_ite, map_zero] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun σ _ ↦ ?_
  split
  · rw [Int.cast_units_mul_self, one_mul]
  · rw [zero_mul, zero_mul]

private lemma column_orthogonal {f g : Perm (Fin n) → ℂ}
    (hf : f ∈ ClassFunction ℂ (Perm (Fin n)))
    (hfq : ∀ p : n.Partition, (ofPartition p).contentSum ≤ μ.contentSum →
      columnSum (shapeLabels p) f = 0)
    (hgt : ∀ (ν : YoungDiagram) (d : Fin n ≃ ↥ν.cells), ν.contentSum < μ.transpose.contentSum →
      columnSum d g = 0) :
    ∑ σ, f σ * ((Perm.sign σ : ℤ) : ℂ) * conj (g σ) = 0 := by
  obtain ⟨a, ha⟩ := signedRows_span ⟨f, hf⟩
  change ∑ l, a l • (signedRows (shapeLabels l)).val = f at ha
  rw [← ha]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun p _ ↦ ?_
  rw [← mul_sum]
  by_cases hp : (ofPartition p).contentSum ≤ μ.contentSum
  · rw [coeff_eq_zero_of_columnSum a p (fun r hr ↦ by rw [ha]; exact hfq r (hr.trans hp)), zero_mul]
  refine mul_eq_zero_of_right _ ?_
  simpa only [mul_assoc] using rows_orthogonal (g := g) (shapeLabels p)
    (fun d ↦ hgt _ d (by simpa only [contentSum_transpose, neg_lt_neg_iff] using lt_of_not_ge hp))

private lemma pairing_nondegenerate {t q : ℝ} (ht : 0 < t) (ht' : t < 1) (hq : 1 < q)
    (f : Perm (Fin n) → ℂ)
    (h : ∑ σ, f σ * cycleFactor q σ * ((Perm.sign σ : ℤ) : ℂ) *
      conj (f σ * cycleFactor t σ) = 0) : f = 0 := by
  let Q (σ : Perm (Fin n)) := (σ.partition.parts.map fun k ↦ q ^ k - 1).prod
  let T (σ : Perm (Fin n)) := (σ.partition.parts.map fun k ↦ 1 - t ^ k).prod
  have hp (σ : Perm (Fin n)) : 0 < Q σ * T σ := by
    refine mul_pos (Multiset.prod_pos ?_) (Multiset.prod_pos ?_)
    · intro _ h
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp h
      exact sub_pos.mpr (one_lt_pow₀ hq (σ.partition.parts_pos hk).ne')
    · intro _ h
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp h
      exact sub_pos.mpr (pow_lt_one₀ ht.le ht' (σ.partition.parts_pos hk).ne')
  have hz : ∑ σ, Complex.normSq (f σ) * (Q σ * T σ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    refine Eq.trans ?_ (show (-1 : ℂ) ^ n * _ = 0 from mul_eq_zero_of_right _ h)
    rw [mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    have hs : (-1 : ℂ) ^ n * cycleFactor t σ = ((Perm.sign σ : ℤ) : ℂ) * T σ := by
      rw [← ofReal_cycleFactor]
      exact_mod_cast (sign_mul_prod_one_sub_pow σ t).symm
    have hc : conj (cycleFactor t σ) = cycleFactor t σ := by
      rw [← ofReal_cycleFactor, Complex.conj_ofReal]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
      show (Q σ : ℂ) = cycleFactor q σ from ofReal_cycleFactor q σ, map_mul, hc]
    calc
      _ = conj (f σ) * f σ * (cycleFactor q σ *
          (((Perm.sign σ : ℤ) : ℂ) * ((-1 : ℂ) ^ n * cycleFactor t σ))) := by
        rw [hs, ← mul_assoc ((Perm.sign σ : ℤ) : ℂ), Int.cast_units_mul_self, one_mul]
      _ = _ := by ring
  funext σ
  have he := (sum_eq_zero_iff_of_nonneg fun σ _ ↦
    mul_nonneg (Complex.normSq_nonneg (f σ)) (hp σ).le).mp hz σ (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hp σ).ne')

private lemma columnVanishing_sum {f : Perm (Fin n) → ℂ} {u : ℝ} (hf : ColumnVanishing μ u f)
    (d : Fin n ≃ ↥ν.cells) (hne : ν ≠ μ) (hc : ν.contentSum ≤ μ.contentSum) :
    columnSum d (fun σ ↦ f σ * cycleFactor u σ) = 0 := by
  simpa only [columnSum, LinearMap.coe_mk, AddHom.coe_mk, sum_filter] using
    (columnVanishing_iff _ _ _).mp hf ν d hne hc

private lemma columnSum_combination {f g : Perm (Fin n) → ℂ} (d : Fin n ≃ ↥ν.cells)
    (a b : ℂ) (u : ℝ) :
    columnSum d (fun σ ↦ (a • f - b • g) σ * cycleFactor u σ) =
      a * columnSum d (fun σ ↦ f σ * cycleFactor u σ) -
      b * columnSum d (fun σ ↦ g σ * cycleFactor u σ) := by
  simp only [columnSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

/-- A normalized class function is determined by the two column tests. -/
theorem character_unique {μ : YoungDiagram} (hμ : μ.card = n) {t q : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hq : 1 < q) {f g : Perm (Fin n) → ℂ}
    (hf : f ∈ ClassFunction ℂ _) (hg : g ∈ ClassFunction ℂ _)
    (hfn : ∑ σ, f σ = (n.factorial : ℂ)) (hgn : ∑ σ, g σ = (n.factorial : ℂ))
    (hfq : ColumnVanishing μ q f) (hft : ColumnVanishing μ.transpose t f)
    (hgq : ColumnVanishing μ q g) (hgt : ColumnVanishing μ.transpose t g) :
    f = g := by
  let r := μ.toPartition hμ
  let B (f : Perm (Fin n) → ℂ) := columnSum (shapeLabels r) (fun σ ↦ f σ * cycleFactor q σ)
  have he (a b : ℂ) (hab : a * B f = b * B g) : a • f = b • g := by
    apply sub_eq_zero.mp
    refine pairing_nondegenerate ht ht' hq _ (column_orthogonal (μ := μ) ?_ ?_ ?_)
    · exact mul_cycleFactor_mem ((ClassFunction ℂ _).sub_mem
        ((ClassFunction ℂ _).smul_mem a hf) ((ClassFunction ℂ _).smul_mem b hg)) q
    · intro p hp
      rw [columnSum_combination]
      by_cases h : ofPartition p = μ
      · have : p = r := ofPartition_injective (h.trans (ofPartition_toPartition hμ).symm)
        subst p
        exact sub_eq_zero.mpr hab
      rw [columnVanishing_sum hfq _ h hp, columnVanishing_sum hgq _ h hp,
        mul_zero, mul_zero, sub_zero]
    · intro ν d hd
      have h : ν ≠ μ.transpose := fun h ↦ hd.ne (congrArg contentSum h)
      rw [columnSum_combination, columnVanishing_sum hft _ h hd.le,
        columnVanishing_sum hgt _ h hd.le, mul_zero, mul_zero, sub_zero]
  have hb : B g ≠ 0 := by
    intro hg0
    have hz : g = 0 := by simpa using (he 0 1 (by simp [hg0])).symm
    rw [hz] at hgn
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0)
      (by simpa using hgn.symm)
  have h := he (B g) (B f) (mul_comm _ _)
  have hs := congrArg (fun v : Perm (Fin n) → ℂ ↦ ∑ σ, v σ) h
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hfn, hgn] at hs
  rw [← mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hs] at h
  exact smul_right_injective _ hb h

end

end PaperLib.GarsiaHaiman
