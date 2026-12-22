module

public import PaperLib.GroupTheory.Subgroup.IrredundantCover
public import PaperLib.LinearAlgebra.Submodule.FiniteUnion
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum

/-!
# Finite Unions of Proper Subfields and Intermediate Fields

A field cannot be written as the union of finitely many proper subfields (Białynicki-Birula–Browkin–
Schinzel theorem): whenever a finite family or finite collection of subfields covers a field `K`,
at least one of them equals `⊤`. Equivalently, for any finite collection of proper subfields (or
proper intermediate fields of an arbitrary extension `L / K`), there exists an element of `K`
(respectively `L`) avoiding every member of the collection.

The proof separates the finite and infinite cases:
- When `K` is finite, its multiplicative unit group `Kˣ` is cyclic; a generator `g : Kˣ` lies in
  some member of the covering family, which then contains all powers of `g` as well as `0` and
  hence equals `⊤`.
- When `K` is infinite, passing to a minimal irredundant subcover of the underlying additive
  subgroups (`AddSubgroup.exists_subset_irredundant_cover_of_biUnion_eq_univ`) and applying
  B. H. Neumann's intersection lemma (`AddSubgroup.infinite_iInf_of_biUnion_eq_univ_of_irredundant`)
  shows that the common intersection subfield `F` is infinite; viewing `K` as an `F`-vector space
  and each subfield in the irredundant subcover as an `F`-subspace reduces the claim to finite-union
  avoidance for submodules over infinite division rings (`Submodule.eq_top_of_biUnion_eq_univ`).

## Main declarations

* `Subfield.eq_top_of_biUnion_eq_univ`, `Subfield.eq_top_of_iUnion_eq_univ`,
  `Subfield.eq_top_mem_of_sUnion_eq_univ`: if a finite union of subfields of a field `K` covers `K`,
  at least one subfield equals `⊤`.
* `Subfield.exists_notMem_of_finset_ne_top`, `Subfield.exists_notMem_of_ne_top`,
  `Subfield.exists_notMem_of_finite_ne_top`: existence of an element outside every proper subfield
  in a finite family or finite set.
* `IntermediateField.eq_top_of_biUnion_eq_univ`, `IntermediateField.eq_top_of_iUnion_eq_univ`,
  `IntermediateField.eq_top_mem_of_sUnion_eq_univ`,
  `IntermediateField.exists_notMem_of_finset_ne_top`,
  `IntermediateField.exists_notMem_of_ne_top`,
  `IntermediateField.exists_notMem_of_finite_ne_top`: corresponding results for intermediate fields
  of an arbitrary field extension `L / K`.
* `Subfield.exists_notMem_two_proper_ratFunc_rat`: infinite-field example on `RatFunc ℚ`
  exhibiting two distinct proper subfields whose union avoids some element.
* `Subfield.exists_notMem_two_proper_finite`: finite-field example on `GaloisField 2 6`
  exhibiting two proper subfields whose union avoids some element.
* `Subfield.iUnion_proper_eq_univ_algebraicClosure_rat`: counterexample showing that finiteness
  cannot be omitted, expressing `AlgebraicClosure ℚ` as the infinite union of its proper simple
  subextensions `ℚ⟮x⟯`.

## References

* Martin Brandenburg, *A simple proof of the fundamental theorem of Galois theory*,
  arXiv:2211.07508 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped IntermediateField

namespace Subfield

section FiniteUnion

variable {K : Type*} [Field K]

private lemma coe_iInf_toAddSubgroup {ι : Type*} (s : Finset ι) (L : ι → Subfield K) :
    ((⨅ i ∈ s, L i : Subfield K).toAddSubgroup : Set K) =
      ((⨅ i ∈ s, (L i).toAddSubgroup : AddSubgroup K) : Set K) := by
  ext x
  simp

/-- If a `Finset`-indexed union of subfields of a field `K` covers all of `K`, then at least one
of the subfields equals `⊤`. -/
theorem eq_top_of_biUnion_eq_univ {ι : Type*} (s : Finset ι) {L : ι → Subfield K}
    (hcov : (⋃ i ∈ s, (L i : Set K)) = Set.univ) : ∃ i ∈ s, L i = ⊤ := by
  classical
  rcases finite_or_infinite K with hfin | hinf
  · let _ := Fintype.ofFinite K
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hg_mem : (g : K) ∈ ⋃ i ∈ s, (L i : Set K) := hcov ▸ Set.mem_univ (g : K)
    rcases Set.mem_iUnion₂.mp hg_mem with ⟨i, hi, hgi⟩
    refine ⟨i, hi, eq_top_iff.mpr fun x _ ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · exact (L i).zero_mem
    · obtain ⟨k, hk⟩ := hg (Units.mk0 x hx)
      have hxk : (g : K) ^ k = x := by
        simpa [Units.ext_iff] using hk
      rw [← hxk]
      exact (L i).zpow_mem hgi k
  · have hcov_add : (⋃ i ∈ s, ((L i).toAddSubgroup : Set K)) = Set.univ := hcov
    obtain ⟨t, hts, ht_cov, ht_irr⟩ :=
      AddSubgroup.exists_subset_irredundant_cover_of_biUnion_eq_univ s (fun i ↦ (L i).toAddSubgroup)
        hcov_add
    have ht_inf_add : Infinite ↥(⨅ i ∈ t, (L i).toAddSubgroup) :=
      AddSubgroup.infinite_iInf_of_biUnion_eq_univ_of_irredundant t (fun i ↦ (L i).toAddSubgroup)
        ht_cov ht_irr
    let F : Subfield K := ⨅ i ∈ t, L i
    have hF_set : (F : Set K) = ((⨅ i ∈ t, (L i).toAddSubgroup : AddSubgroup K) : Set K) :=
      coe_iInf_toAddSubgroup t L
    have hF_inf : Infinite F :=
      Set.infinite_coe_iff.mpr (by rw [hF_set]; exact Set.infinite_coe_iff.mp ht_inf_add)
    have hF_le : ∀ i ∈ t, F ≤ L i := fun i hi ↦ biInf_le L hi
    let U : ι → Submodule F K := fun i ↦
      if hi : i ∈ t then
        { carrier := (L i : Set K)
          zero_mem' := (L i).zero_mem
          add_mem' := fun hx hy ↦ (L i).add_mem hx hy
          smul_mem' := fun c _ hx ↦ by
            rw [Subfield.smul_def]
            exact (L i).mul_mem (hF_le i hi c.property) hx }
      else ⊥
    have hcov_U : (⋃ i ∈ t, (U i : Set K)) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      have hx : x ∈ ⋃ i ∈ t, ((L i).toAddSubgroup : Set K) := ht_cov ▸ Set.mem_univ x
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      change x ∈ U i
      simpa [U, hi] using hxi
    obtain ⟨i, hi, hi_top⟩ := Submodule.eq_top_of_biUnion_eq_univ t hcov_U
    refine ⟨i, hts hi, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx_U : x ∈ U i := hi_top ▸ Submodule.mem_top
    simpa [U, hi] using hx_U

/-- If a finite union of subfields of a field `K` covers all of `K`, then at least one of the
subfields equals `⊤`. -/
theorem eq_top_of_iUnion_eq_univ {ι : Type*} [Finite ι] {L : ι → Subfield K}
    (hcov : (⋃ i, (L i : Set K)) = Set.univ) : ∃ i, L i = ⊤ := by
  classical
  cases nonempty_fintype ι
  have hcov' : (⋃ i ∈ (Finset.univ : Finset ι), (L i : Set K)) = Set.univ := by
    simpa using hcov
  obtain ⟨i, _, hi⟩ := eq_top_of_biUnion_eq_univ Finset.univ hcov'
  exact ⟨i, hi⟩

/-- If a finite set `S` of subfields of a field `K` has set-theoretic union equal to `Set.univ`,
then `⊤ ∈ S`. -/
theorem eq_top_mem_of_sUnion_eq_univ {S : Set (Subfield K)} (hfin : S.Finite)
    (hcov : (⋃ L ∈ S, (L : Set K)) = Set.univ) : ⊤ ∈ S := by
  have hcov' : (⋃ L ∈ hfin.toFinset, (L : Set K)) = Set.univ := by
    simpa [hfin.mem_toFinset] using hcov
  obtain ⟨L, hL, hLtop⟩ := eq_top_of_biUnion_eq_univ hfin.toFinset hcov'
  exact hLtop ▸ hfin.mem_toFinset.mp hL

/-- A `Finset`-indexed family of proper subfields of a field `K` cannot cover `K`: there exists
an element `x : K` avoiding every subfield in the family. -/
theorem exists_notMem_of_finset_ne_top {ι : Type*} (s : Finset ι) {L : ι → Subfield K}
    (hL : ∀ i ∈ s, L i ≠ ⊤) : ∃ x : K, ∀ i ∈ s, x ∉ L i := by
  by_contra! hall
  have hcov : (⋃ i ∈ s, (L i : Set K)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hi, hxi⟩ := hall x
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  obtain ⟨i, hi, hitop⟩ := eq_top_of_biUnion_eq_univ s hcov
  exact hL i hi hitop

/-- A finite family of proper subfields of a field `K` cannot cover `K`. -/
theorem exists_notMem_of_ne_top {ι : Type*} [Finite ι] {L : ι → Subfield K}
    (hL : ∀ i, L i ≠ ⊤) : ∃ x : K, ∀ i, x ∉ L i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx⟩ := exists_notMem_of_finset_ne_top Finset.univ fun i _ ↦ hL i
  exact ⟨x, fun i ↦ hx i (Finset.mem_univ i)⟩

/-- A finite set of proper subfields of a field `K` cannot cover `K`. -/
theorem exists_notMem_of_finite_ne_top {S : Set (Subfield K)} (hfin : S.Finite)
    (hproper : ∀ L ∈ S, L ≠ ⊤) : ∃ x : K, ∀ L ∈ S, x ∉ L := by
  obtain ⟨x, hx⟩ :=
    exists_notMem_of_finset_ne_top hfin.toFinset fun L hL ↦ hproper L (hfin.mem_toFinset.mp hL)
  exact ⟨x, fun L hL ↦ hx L (hfin.mem_toFinset.mpr hL)⟩

end FiniteUnion

end Subfield

namespace IntermediateField

section FiniteUnion

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma toSubfield_eq_top_iff (E : IntermediateField F K) :
    E.toSubfield = ⊤ ↔ E = ⊤ :=
  ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ show x ∈ E.toSubfield from h ▸ Subfield.mem_top x,
    fun h ↦ h ▸ rfl⟩

/-- If a `Finset`-indexed union of intermediate fields of an extension `K / F` covers `K`, then at
least one of the intermediate fields equals `⊤`. -/
theorem eq_top_of_biUnion_eq_univ {ι : Type*} (s : Finset ι) {E : ι → IntermediateField F K}
    (hcov : (⋃ i ∈ s, (E i : Set K)) = Set.univ) : ∃ i ∈ s, E i = ⊤ := by
  have hcov' : (⋃ i ∈ s, ((E i).toSubfield : Set K)) = Set.univ := hcov
  obtain ⟨i, hi, hitop⟩ := Subfield.eq_top_of_biUnion_eq_univ s hcov'
  exact ⟨i, hi, (toSubfield_eq_top_iff (E i)).mp hitop⟩

/-- If a finite union of intermediate fields of an extension `K / F` covers `K`, then at least one
of the intermediate fields equals `⊤`. -/
theorem eq_top_of_iUnion_eq_univ {ι : Type*} [Finite ι] {E : ι → IntermediateField F K}
    (hcov : (⋃ i, (E i : Set K)) = Set.univ) : ∃ i, E i = ⊤ := by
  have hcov' : (⋃ i, ((E i).toSubfield : Set K)) = Set.univ := hcov
  obtain ⟨i, hitop⟩ := Subfield.eq_top_of_iUnion_eq_univ hcov'
  exact ⟨i, (toSubfield_eq_top_iff (E i)).mp hitop⟩

/-- If a finite set `S` of intermediate fields of an extension `K / F` has union `Set.univ`, then
`⊤ ∈ S`. -/
theorem eq_top_mem_of_sUnion_eq_univ {S : Set (IntermediateField F K)} (hfin : S.Finite)
    (hcov : (⋃ E ∈ S, (E : Set K)) = Set.univ) : ⊤ ∈ S := by
  have hcov' : (⋃ E ∈ hfin.toFinset, (E : Set K)) = Set.univ := by
    simpa [hfin.mem_toFinset] using hcov
  obtain ⟨E, hE, hEtop⟩ := eq_top_of_biUnion_eq_univ hfin.toFinset hcov'
  exact hEtop ▸ hfin.mem_toFinset.mp hE

/-- A `Finset`-indexed family of proper intermediate fields of an extension `K / F` cannot cover
`K`. -/
theorem exists_notMem_of_finset_ne_top {ι : Type*} (s : Finset ι) {E : ι → IntermediateField F K}
    (hE : ∀ i ∈ s, E i ≠ ⊤) : ∃ x : K, ∀ i ∈ s, x ∉ E i :=
  Subfield.exists_notMem_of_finset_ne_top s fun i hi htop ↦
    hE i hi ((toSubfield_eq_top_iff (E i)).mp htop)

/-- A finite family of proper intermediate fields of an extension `K / F` cannot cover `K`. -/
theorem exists_notMem_of_ne_top {ι : Type*} [Finite ι] {E : ι → IntermediateField F K}
    (hE : ∀ i, E i ≠ ⊤) : ∃ x : K, ∀ i, x ∉ E i :=
  Subfield.exists_notMem_of_ne_top fun i htop ↦ hE i ((toSubfield_eq_top_iff (E i)).mp htop)

/-- A finite set of proper intermediate fields of an extension `K / F` cannot cover `K`. -/
theorem exists_notMem_of_finite_ne_top {S : Set (IntermediateField F K)} (hfin : S.Finite)
    (hproper : ∀ E ∈ S, E ≠ ⊤) : ∃ x : K, ∀ E ∈ S, x ∉ E := by
  obtain ⟨x, hx⟩ :=
    exists_notMem_of_finset_ne_top hfin.toFinset fun E hE ↦ hproper E (hfin.mem_toFinset.mp hE)
  exact ⟨x, fun E hE ↦ hx E (hfin.mem_toFinset.mpr hE)⟩

end FiniteUnion

end IntermediateField

namespace Subfield

section Examples

open Polynomial

private lemma natDegree_linear_rat (a b : ℚ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul_X a ha]
  have h0 : (Polynomial.C b).natDegree = 0 := Polynomial.natDegree_C b
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

private noncomputable def ratFuncInvolution (a b : ℚ) (ha : a ≠ 0) :
    RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.mapRingHom
    (Polynomial.aeval (Polynomial.C a * Polynomial.X + Polynomial.C b) : ℚ[X] →ₐ[ℚ] ℚ[X]).toRingHom
    (fun p hp ↦ by
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      rw [mem_nonZeroDivisors_iff_ne_zero] at hp
      intro hcomp
      have hev : p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) = 0 := by
        rw [Polynomial.comp_eq_aeval]
        simpa [AlgHom.toRingHom_eq_coe] using hcomp
      have hdeg_comp :
          (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree =
            p.natDegree * (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree :=
        Polynomial.natDegree_comp
      rw [hev, Polynomial.natDegree_zero, natDegree_linear_rat a b ha, mul_one] at hdeg_comp
      rcases Polynomial.eq_C_of_natDegree_eq_zero hdeg_comp.symm with hC
      rw [hC, Polynomial.C_comp] at hev
      exact hp (hC ▸ hev))

private lemma ratFuncInvolution_X (a b : ℚ) (ha : a ≠ 0) :
    ratFuncInvolution a b ha RatFunc.X =
      RatFunc.C a * RatFunc.X + RatFunc.C b := by
  rw [ratFuncInvolution, ← RatFunc.algebraMap_X]
  change RatFunc.mapRingHom _ _ (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map,
    ← div_one (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X),
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.map_apply_div]
  simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private noncomputable def frobFixedSubfield (d : ℕ) : Subfield (GaloisField 2 6) where
  carrier := {x : GaloisField 2 6 | x ^ (2 ^ d) = x}
  zero_mem' := by
    have hne : 2 ^ d ≠ 0 := pow_ne_zero d (by decide)
    exact zero_pow hne
  add_mem' {x y} hx hy := by
    have hpow : (x + y) ^ (2 ^ d) = x ^ (2 ^ d) + y ^ (2 ^ d) := add_pow_char_pow x y 2 d
    change (x + y) ^ (2 ^ d) = x + y
    rw [hpow]
    change x ^ (2 ^ d) = x at hx
    change y ^ (2 ^ d) = y at hy
    rw [hx, hy]
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change (x * y) ^ (2 ^ d) = x * y
    rw [mul_pow]
    change x ^ (2 ^ d) = x at hx
    change y ^ (2 ^ d) = y at hy
    rw [hx, hy]
  neg_mem' {x} hx := by
    change (-x) ^ (2 ^ d) = -x
    rw [CharTwo.neg_eq x]
    exact hx
  inv_mem' {x} hx := by
    change x⁻¹ ^ (2 ^ d) = x⁻¹
    rw [inv_pow]
    change x ^ (2 ^ d) = x at hx
    rw [hx]

/-- Infinite-field example on `RatFunc ℚ`: the fixed subfields of `X ↦ -X` and `X ↦ 1 - X` are
distinct proper subfields whose union is not `Set.univ` and avoids `RatFunc.X`. -/
theorem exists_notMem_two_proper_ratFunc_rat :
    ∃ F₁ F₂ : Subfield (RatFunc ℚ),
      F₁ ≠ ⊤ ∧ F₂ ≠ ⊤ ∧ F₁ ≠ F₂ ∧
        (⋃ b : Bool, ((cond b F₁ F₂ : Subfield (RatFunc ℚ)) : Set (RatFunc ℚ))) ≠ Set.univ ∧
        ∃ x : RatFunc ℚ, x ∉ F₁ ∧ x ∉ F₂ := by
  let σ₁ := ratFuncInvolution (-1) 0 (by norm_num)
  let σ₂ := ratFuncInvolution (-1) 1 (by norm_num)
  let F₁ : Subfield (RatFunc ℚ) := RingHom.eqLocusField σ₁ (RingHom.id (RatFunc ℚ))
  let F₂ : Subfield (RatFunc ℚ) := RingHom.eqLocusField σ₂ (RingHom.id (RatFunc ℚ))
  have hσ₁_X : σ₁ RatFunc.X = -RatFunc.X := by
    rw [ratFuncInvolution_X, map_neg, map_one, map_zero, add_zero, neg_one_mul]
  have hσ₂_X : σ₂ RatFunc.X = 1 - RatFunc.X := by
    rw [ratFuncInvolution_X, map_neg, map_one, neg_one_mul, add_comm, sub_eq_add_neg]
  have hX_not_F₁ : (RatFunc.X : RatFunc ℚ) ∉ F₁ := by
    intro hmem
    have heq : σ₁ RatFunc.X = RatFunc.X := hmem
    rw [hσ₁_X] at heq
    have h2 : (2 : RatFunc ℚ) * RatFunc.X = 0 := by
      have : RatFunc.X + RatFunc.X = 0 := add_eq_zero_iff_eq_neg.mpr heq.symm
      simpa [two_mul] using this
    rcases mul_eq_zero.mp h2 with h20 | hX0
    · have : (2 : ℚ) = 0 := RatFunc.C_injective (by simp at h20)
      norm_num at this
    · exact RatFunc.X_ne_zero hX0
  have hX_not_F₂ : (RatFunc.X : RatFunc ℚ) ∉ F₂ := by
    intro hmem
    have heq : σ₂ RatFunc.X = RatFunc.X := hmem
    rw [hσ₂_X] at heq
    have h2 : (2 : RatFunc ℚ) * RatFunc.X = 1 := by
      have h1 : (1 : RatFunc ℚ) = RatFunc.X + RatFunc.X := eq_add_of_sub_eq heq
      simpa [two_mul] using h1.symm
    have hpoly : (2 : ℚ[X]) * Polynomial.X = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa [map_mul, map_ofNat, RatFunc.algebraMap_X, map_one] using h2
    have hdeg := congrArg Polynomial.natDegree hpoly
    have hdegL : ((2 : ℚ[X]) * Polynomial.X).natDegree = 1 := by
      simp
    rw [hdegL, Polynomial.natDegree_one] at hdeg
    exact one_ne_zero hdeg
  have hXsq_F₁ : (RatFunc.X : RatFunc ℚ) ^ 2 ∈ F₁ := by
    change σ₁ (RatFunc.X ^ 2) = RatFunc.X ^ 2
    rw [map_pow, hσ₁_X, neg_sq]
  have hXsq_not_F₂ : (RatFunc.X : RatFunc ℚ) ^ 2 ∉ F₂ := by
    intro hmem
    have heq : σ₂ (RatFunc.X ^ 2) = RatFunc.X ^ 2 := hmem
    rw [map_pow, hσ₂_X] at heq
    have h2 : (2 : RatFunc ℚ) * RatFunc.X = 1 := by
      have hsq : (1 - (RatFunc.X : RatFunc ℚ)) ^ 2 = 1 - 2 * RatFunc.X + RatFunc.X ^ 2 := by
        ring
      rw [hsq] at heq
      have : (1 : RatFunc ℚ) - 2 * RatFunc.X = 0 := by
        have heq' := congrArg (· - (RatFunc.X : RatFunc ℚ) ^ 2) heq
        simpa [add_sub_cancel_right, sub_self] using heq'
      exact (sub_eq_zero.mp this).symm
    have hpoly : (2 : ℚ[X]) * Polynomial.X = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa [map_mul, map_ofNat, RatFunc.algebraMap_X, map_one] using h2
    have hdeg := congrArg Polynomial.natDegree hpoly
    have hdegL : ((2 : ℚ[X]) * Polynomial.X).natDegree = 1 := by
      simp
    rw [hdegL, Polynomial.natDegree_one] at hdeg
    exact one_ne_zero hdeg
  have hF₁_ne : F₁ ≠ ⊤ := fun h ↦ hX_not_F₁ (h ▸ mem_top _)
  have hF₂_ne : F₂ ≠ ⊤ := fun h ↦ hX_not_F₂ (h ▸ mem_top _)
  have hne : F₁ ≠ F₂ := fun h ↦ hXsq_not_F₂ (h ▸ hXsq_F₁)
  refine ⟨F₁, F₂, hF₁_ne, hF₂_ne, hne, fun hcov ↦ ?_, RatFunc.X, hX_not_F₁, hX_not_F₂⟩
  obtain ⟨b, hb⟩ := eq_top_of_iUnion_eq_univ hcov
  cases b <;> simp_all

/-- Finite-field example on `GaloisField 2 6` (of order `64`): there exist two proper subfields
(constructed as Frobenius-fixed subfields) whose union is not `Set.univ` and avoids some element
of `GaloisField 2 6`. -/
theorem exists_notMem_two_proper_finite :
    ∃ F₁ F₂ : Subfield (GaloisField 2 6),
      F₁ ≠ ⊤ ∧ F₂ ≠ ⊤ ∧
        (⋃ b : Bool, ((cond b F₁ F₂ : Subfield (GaloisField 2 6)) : Set (GaloisField 2 6))) ≠
          Set.univ ∧
        ∃ x : GaloisField 2 6, x ∉ F₁ ∧ x ∉ F₂ := by
  classical
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  let F₁ := frobFixedSubfield 2
  let F₂ := frobFixedSubfield 3
  have hcard_64 : Fintype.card (GaloisField 2 6) = 64 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
    norm_num
  have hproper : ∀ d ∈ ({2, 3} : Set ℕ), frobFixedSubfield d ≠ ⊤ := by
    intro d hd htop
    let p : (GaloisField 2 6)[X] := X ^ (2 ^ d) - X
    have h2d : 1 < 2 ^ d := by
      rcases hd with rfl | rfl <;> decide
    have hdeg_p : p.natDegree = 2 ^ d := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (2 ^ d)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact h2d
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hdeg := congrArg Polynomial.natDegree hp0
      rw [hdeg_p, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : (Finset.univ : Finset (GaloisField 2 6)) ⊆ p.roots.toFinset := by
      intro x _
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr ?_)
      have hx : x ∈ frobFixedSubfield d := htop ▸ mem_top x
      change x ^ (2 ^ d) = x at hx
      simp [p, hx]
    have hcard_le : 64 ≤ p.natDegree := by
      calc
        64 = (Finset.univ : Finset (GaloisField 2 6)).card := hcard_64.symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
    rcases hd with rfl | rfl <;> omega
  have hF₁_ne : F₁ ≠ ⊤ := hproper 2 (by simp)
  have hF₂_ne : F₂ ≠ ⊤ := hproper 3 (by simp)
  have hproper_b : ∀ b : Bool, cond b F₁ F₂ ≠ ⊤ := fun b ↦ by
    cases b
    · exact hF₂_ne
    · exact hF₁_ne
  obtain ⟨x, hx⟩ := exists_notMem_of_ne_top hproper_b
  refine ⟨F₁, F₂, hF₁_ne, hF₂_ne, fun hcov ↦ ?_, x, hx true, hx false⟩
  obtain ⟨b, hb⟩ := eq_top_of_iUnion_eq_univ hcov
  exact hproper_b b hb

/-- Counterexample showing that finiteness of the covering family cannot be omitted:
`AlgebraicClosure ℚ` is the union of all simple subfields `ℚ⟮x⟯` (`x : AlgebraicClosure ℚ`), yet
every `ℚ⟮x⟯` is finite over `ℚ` and hence a proper subfield. -/
theorem iUnion_proper_eq_univ_algebraicClosure_rat :
    let F : AlgebraicClosure ℚ → Subfield (AlgebraicClosure ℚ) :=
      fun x ↦ (ℚ⟮x⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)).toSubfield
    (∀ x, F x ≠ ⊤) ∧ (⋃ x, (F x : Set (AlgebraicClosure ℚ))) = Set.univ := by
  let F : AlgebraicClosure ℚ → Subfield (AlgebraicClosure ℚ) :=
    fun x ↦ (ℚ⟮x⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)).toSubfield
  have hnot_fd : ¬ FiniteDimensional ℚ (AlgebraicClosure ℚ) := by
    intro hfd
    let n : ℕ := Module.finrank ℚ (AlgebraicClosure ℚ) + 1
    have hn2 : 2 ≤ n := by
      have hpos : 0 < Module.finrank ℚ (AlgebraicClosure ℚ) := Module.finrank_pos
      omega
    let P : ℤ[X] := X ^ n - C 2
    have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 2 (by omega)
    have hP_natDeg : P.natDegree = n := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    have hP_deg : P.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_natDeg]
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have hI_prime : I.IsPrime := by
      rw [Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)]
      exact Int.prime_iff_natAbs_prime.mpr (by decide)
    have hP_irred_int : Irreducible P := by
      refine Polynomial.irreducible_of_eisenstein_criterion
        hI_prime ?_ ?_ ?_ ?_ hP_monic.isPrimitive
      · rw [hP_monic.leadingCoeff]
        intro h1
        rw [Ideal.mem_span_singleton] at h1
        omega
      · intro k hk
        rw [hP_deg] at hk
        have hkn : k < n := WithBot.coe_lt_coe.mp hk
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [P, I]
        · have h1 : (X ^ n : ℤ[X]).coeff k = 0 := by simp [hkn.ne]
          have h2 : (C (2 : ℤ)).coeff k = 0 := by rw [coeff_C]; simp [hk0]
          dsimp only [P]
          rw [coeff_sub, h1, h2, sub_zero]
          exact I.zero_mem
      · rw [hP_deg]
        exact_mod_cast (by omega : 0 < n)
      · have h0 : P.coeff 0 = -2 := by
          simp [P, coeff_X_pow, show 0 ≠ n by omega]
        rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        omega
    let Q : ℚ[X] := P.map (algebraMap ℤ ℚ)
    have hQ_irred : Irreducible Q :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        hP_monic.isPrimitive).mp hP_irred_int
    have hQ_splits : (Q.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
      IsAlgClosed.splits _
    have hdvd : Q.natDegree ∣ Module.finrank ℚ (AlgebraicClosure ℚ) :=
      hQ_irred.natDegree_dvd_finrank hQ_splits
    have hQ_deg : Q.natDegree = n := by
      have hmap : Q = X ^ n - C (2 : ℚ) := by
        dsimp [Q, P]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
      rw [hmap, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    rw [hQ_deg] at hdvd
    have hle := Nat.le_of_dvd Module.finrank_pos hdvd
    omega
  refine ⟨fun x htop ↦ hnot_fd ?_, Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, ?_⟩⟩
  · have htop' : (ℚ⟮x⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) = ⊤ :=
      (IntermediateField.toSubfield_eq_top_iff _).mp htop
    have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hfd_adj : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx_int
    exact (IntermediateField.equivOfEq htop' |>.trans
      IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  · exact IntermediateField.mem_adjoin_simple_self ℚ x

end Examples

end Subfield
