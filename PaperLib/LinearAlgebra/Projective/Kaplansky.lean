module

public import PaperLib.LinearAlgebra.Projective.Nakayama

import PaperLib.LinearAlgebra.Projective.DualBasis
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.LocalRing.NonLocalRing
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Kaplansky's Decomposition and Local-Ring Freeness Theorems

This module establishes Kaplansky's finite free summand lemma over arbitrary (not necessarily
commutative) local rings, deduces freeness of countably generated projective modules over local
rings, proves Kaplansky's transfinite decomposition of any projective module over an arbitrary ring
into countably generated projective summands, and concludes Kaplansky's theorem that over any local
ring a left module is projective if and only if it is free.

## Main declarations

- `Module.Projective.exists_isCompl_finite_free_mem`,
  `Module.Projective.exists_isCompl_finite_free_subset`,
  `Module.Projective.exists_isCompl_finite_free_of_finite`: Kaplansky's finite free summand lemma
  for single elements, `Finset`s, and `Set.Finite` subsets of projective modules over local rings.
- `Module.Projective.free_of_countable_range_of_isLocalRing`,
  `Module.Projective.free_of_countable_span_of_isLocalRing`: freeness of countably generated
  projective modules over (not necessarily commutative) local rings.
- `Module.Projective.exists_isInternal_countable_projective`,
  `Module.Projective.exists_directSum_countable_projective`: Kaplansky's transfinite decomposition
  of any projective left module over an arbitrary ring into countably generated projective summands.
- `Module.Projective.free_of_isLocalRing`,
  `Module.projective_iff_free_of_isLocalRing`: Kaplansky's theorem over arbitrary local rings.
- `Module.Projective.projective_and_not_free_span_one_zero_rat_prod`,
  `Module.Projective.not_projective_and_not_free_quotient_maximalIdeal_localization_two_int`:
  sharpness witnesses over `ℚ × ℚ` and `ℤ_{(2)}`.

## References

* Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points*, arXiv:2112.00327 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Module.Projective

/-!
### 1. Kaplansky's Finite Free Summand Lemma
-/

section FiniteFreeSummand

variable {R : Type*} [Ring R]

/-- Elementary basis shear on a `b`-indexed free module adding `d i • b k` to `b i` for `i ≠ k`
and fixing `b k`. -/
private noncomputable def basisShearEquiv {ι F : Type*} [AddCommGroup F] [Module R F]
    [DecidableEq ι] (b : Module.Basis ι R F) (k : ι) (d : ι → R) : F ≃ₗ[R] F := by
  let T : F →ₗ[R] F := b.constr ℕ fun i ↦ if i = k then b k else b i + d i • b k
  let T_inv : F →ₗ[R] F := b.constr ℕ fun i ↦ if i = k then b k else b i - d i • b k
  refine LinearEquiv.ofLinearMap T T_inv (b.ext fun i ↦ ?_) (b.ext fun i ↦ ?_)
  · by_cases hik : i = k <;> simp [T, T_inv, hik]
  · by_cases hik : i = k <;> simp [T, T_inv, hik]

private theorem basisShearEquiv_apply_ne {ι F : Type*} [AddCommGroup F] [Module R F]
    [DecidableEq ι] (b : Module.Basis ι R F) {k i : ι} (hik : i ≠ k) (d : ι → R) :
    basisShearEquiv b k d (b i) = b i + d i • b k := by
  simp [basisShearEquiv, hik]

/-- If `r k = ∑ i ∈ S.erase k, r i * d i` for `x₀ = ∑ i ∈ S, r i • b i` with `k ∈ S`, then the
sheared basis `b.map (basisShearEquiv b k d)` represents `x₀` with support strictly smaller than
`S.card`. -/
private theorem support_card_lt_of_shear {ι F : Type*} [AddCommGroup F] [Module R F]
    [DecidableEq ι] (b : Module.Basis ι R F) {x₀ : F} {k : ι}
    (hk : k ∈ (b.repr x₀).support) (d : ι → R)
    (hrk : b.repr x₀ k = ∑ i ∈ (b.repr x₀).support.erase k, b.repr x₀ i * d i) :
    (((b.map (basisShearEquiv b k d)).repr x₀).support).card < ((b.repr x₀).support).card := by
  let S := (b.repr x₀).support
  let r := b.repr x₀
  let b' := b.map (basisShearEquiv b k d)
  have hx₀ : x₀ = ∑ i ∈ S.erase k, r i • b' i := by
    have hsum : x₀ = ∑ i ∈ S, r i • b i := by
      simpa [S, r, Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr x₀).symm
    have hsplit : ∑ i ∈ S, r i • b i = r k • b k + ∑ i ∈ S.erase k, r i • b i :=
      (Finset.add_sum_erase S (fun i ↦ r i • b i) hk).symm
    rw [hsum, hsplit, show r k = ∑ i ∈ S.erase k, r i * d i from hrk, Finset.sum_smul]
    simp_rw [mul_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← smul_add, add_comm (d i • b k) (b i),
      ← basisShearEquiv_apply_ne b (Finset.ne_of_mem_erase hi) d]
    rfl
  have hrepr : b'.repr x₀ = ∑ i ∈ S.erase k, Finsupp.single i (r i) := by
    conv_lhs => rw [hx₀]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsub : (b'.repr x₀).support ⊆ S.erase k := fun j hj ↦ by
    rw [Finsupp.mem_support_iff] at hj
    have happ : b'.repr x₀ j = ∑ i ∈ S.erase k, (Finsupp.single i (r i) : ι →₀ R) j := by
      simpa [map_sum] using congrArg (FunLike.evalLinearMap R (ι →₀ R) j) hrepr
    by_contra hjS
    exact hj (happ.trans <| Finset.sum_eq_zero fun i hi ↦
      Finsupp.single_eq_of_ne fun h ↦ hjS (h ▸ hi))
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hk)

/-- Block-triangular basis-replacement linear equivalence: given a basis `b` of `F`, an endomorphism
`e` of `F`, and a finite set `S` on which the `S × S` coordinate block of `e` is invertible, there
exists an `R`-linear automorphism `U : F ≃ₗ[R] F` sending `b i ↦ e (b i)` for `i ∈ S` and
`b j ↦ b j` for `j ∉ S`. -/
private noncomputable def blockTriangularBasisEquiv {ι F : Type*} [AddCommGroup F] [Module R F]
    [DecidableEq ι] (b : Module.Basis ι R F) (e : Module.End R F) (S : Finset ι)
    (hC : IsUnit (Matrix.of fun i j : S ↦ b.repr (e (b i.val)) j.val)) : F ≃ₗ[R] F := by
  let C : S → S → R := fun i j ↦ b.repr (e (b i.val)) j.val
  let u := hC.unit
  let C_inv : S → S → R := fun i j ↦ (↑u⁻¹ : Matrix S S R) i j
  let tail : S → F := fun k ↦
    ∑ m ∈ (b.repr (e (b k.val))).support.filter (· ∉ S), b.repr (e (b k.val)) m • b m
  let U_lin : F →ₗ[R] F := b.constr ℕ fun i ↦ if i ∈ S then e (b i) else b i
  let V_vec : ι → F := fun j ↦
    if hj : j ∈ S then
      (∑ k : S, C_inv ⟨j, hj⟩ k • b k.val) - ∑ k : S, C_inv ⟨j, hj⟩ k • tail k
    else b j
  let V_lin : F →ₗ[R] F := b.constr ℕ V_vec
  have hU_apply (i : ι) : U_lin (b i) = if i ∈ S then e (b i) else b i := by simp [U_lin]
  have hV_apply (j : ι) : V_lin (b j) = V_vec j := by simp [V_lin]
  have heb_split (k : S) : e (b k.val) = (∑ j : S, C k j • b j.val) + tail k := by
    conv_lhs => rw [show e (b k.val) =
        ∑ m ∈ (b.repr (e (b k.val))).support, b.repr (e (b k.val)) m • b m
      by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr (e (b k.val))).symm]
    rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ S)]
    refine congrArg (· + tail k) ((Finset.sum_subset (fun m hm ↦ (Finset.mem_filter.mp hm).2)
      fun m hmS hm ↦ ?_).trans (Finset.sum_attach S fun j ↦ b.repr (e (b k.val)) j • b j).symm)
    rw [Finsupp.notMem_support_iff.mp fun hne ↦ hm (Finset.mem_filter.mpr ⟨hne, hmS⟩), zero_smul]
  have hU_tail (k : S) : U_lin (tail k) = tail k := by
    dsimp only [tail]; rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_smul, hU_apply, ite_eq_right (Finset.mem_filter.mp hm).2]
  have hV_tail (k : S) : V_lin (tail k) = tail k := by
    dsimp only [tail]; rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_smul, hV_apply]; simp [V_vec, (Finset.mem_filter.mp hm).2]
  refine LinearEquiv.ofLinearMap U_lin V_lin (b.ext fun j ↦ ?_) (b.ext fun i ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, hV_apply]
    by_cases hj : j ∈ S
    · simp only [V_vec, dite_eq_left hj, map_sub, map_sum, map_smul, hU_tail]
      have hhead : ∑ k : S, C_inv ⟨j, hj⟩ k • U_lin (b k.val) =
          (∑ k : S, C_inv ⟨j, hj⟩ k • ∑ m : S, C k m • b m.val) +
            ∑ k : S, C_inv ⟨j, hj⟩ k • tail k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hU_apply, ite_eq_left k.property, heb_split k, smul_add]
      rw [hhead, add_sub_cancel_right]
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hmat : ∀ m : S, ∑ k : S, C_inv ⟨j, hj⟩ k * C k m = (1 : Matrix S S R) ⟨j, hj⟩ m :=
        fun m ↦ by
          have hmul : (↑u⁻¹ : Matrix S S R) * (Matrix.of fun p q : S ↦ C p q) = 1 := u.inv_mul
          simpa [C_inv, Matrix.mul_apply] using congrFun (congrFun hmul ⟨j, hj⟩) m
      simp_rw [← Finset.sum_smul, hmat, Matrix.one_apply]; simp
    · simp [V_vec, hj, hU_apply]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, hU_apply]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have hsplit_i : e (b i) = (∑ j : S, C ⟨i, hi⟩ j • b j.val) + tail ⟨i, hi⟩ := heb_split ⟨i, hi⟩
      rw [hsplit_i, map_add, hV_tail ⟨i, hi⟩, map_sum]
      simp_rw [map_smul, hV_apply, show ∀ j : S, V_vec j.val =
          (∑ k : S, C_inv j k • b k.val) -
              ∑ k : S, C_inv j k • tail k from fun j ↦ dite_eq_left j.property,
        smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      have hmat : ∀ k : S, ∑ j : S, C ⟨i, hi⟩ j * C_inv j k = (1 : Matrix S S R) ⟨i, hi⟩ k :=
        fun k ↦ by
          have hmul : (Matrix.of fun p q : S ↦ C p q) * (↑u⁻¹ : Matrix S S R) = 1 := u.mul_inv
          simpa [C_inv, Matrix.mul_apply] using congrFun (congrFun hmul ⟨i, hi⟩) k
      have h1 : (∑ x : S, ∑ k : S, (C ⟨i, hi⟩ x * C_inv x k) • b k.val) = b i := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, hmat, Matrix.one_apply]; simp
      have h2 : (∑ x : S, ∑ k : S, (C ⟨i, hi⟩ x * C_inv x k) • tail k) = tail ⟨i, hi⟩ := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, hmat, Matrix.one_apply]; simp
      rw [h1, h2, sub_add_cancel]
    · rw [ite_eq_right hi, hV_apply]; simp [V_vec, hi]

private theorem blockTriangularBasisEquiv_apply_mem {ι F : Type*} [AddCommGroup F] [Module R F]
    [DecidableEq ι] (b : Module.Basis ι R F) (e : Module.End R F) (S : Finset ι)
    (hC : IsUnit (Matrix.of fun i j : S ↦ b.repr (e (b i.val)) j.val)) {i : ι} (hi : i ∈ S) :
    blockTriangularBasisEquiv b e S hC (b i) = e (b i) := by
  simp [blockTriangularBasisEquiv, hi]

/-- Minimal-support basis invertibility step for an idempotent endomorphism over a local ring: if
`b` minimizes `(b.repr x₀).support.card` among all `ι`-indexed bases of `F` and `e x₀ = x₀`, then
the `S × S` coordinate block `c i j = b.repr (e (b i)) j` (`S = (b.repr x₀).support`) is a unit in
`Matrix S S R`. -/
private theorem isUnit_coord_matrix_of_min_support [IsLocalRing R] {ι F : Type*}
    [AddCommGroup F] [Module R F] [DecidableEq ι] (b : Module.Basis ι R F) (e : Module.End R F)
    {x₀ : F} (hex₀ : e x₀ = x₀)
    (hmin : ∀ b' : Module.Basis ι R F, ((b.repr x₀).support).card ≤ ((b'.repr x₀).support).card) :
    IsUnit (Matrix.of fun i j : (b.repr x₀).support ↦ b.repr (e (b i.val)) j.val) := by
  let S := (b.repr x₀).support
  let r := b.repr x₀
  let c : ι → ι → R := fun i j ↦ b.repr (e (b i)) j
  have hcoord : ∀ ℓ ∈ S, r ℓ = ∑ i ∈ S, r i * c i ℓ := fun ℓ _ ↦ by
    have hx₀ : x₀ = ∑ i ∈ S, r i • b i := by
      simpa [S, r, Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr x₀).symm
    have hex : e x₀ = ∑ i ∈ S, r i • e (b i) := by
      conv_lhs => rw [hx₀]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul e (r i) (b i)
    simpa [r, c, map_sum, map_smul, smul_eq_mul] using
      congrArg (fun v ↦ b.repr v ℓ) (hex₀.symm.trans hex)
  refine Matrix.isUnit_of_not_isUnit_one_sub_diag (fun ℓ hu ↦ ?_) (fun k ℓ hkℓ hu ↦ ?_)
  · obtain ⟨w, hw⟩ := hu
    have hw' : (w : R) = 1 - c ℓ.val ℓ.val := hw
    have hsplit := (Finset.add_sum_erase S (fun i ↦ r i * c i ℓ.val) ℓ.property).symm
    have hsub : r ℓ.val * (1 - c ℓ.val ℓ.val) = ∑ i ∈ S.erase ℓ.val, r i * c i ℓ.val := by
      rw [mul_sub, mul_one, sub_eq_iff_eq_add', ← hsplit]
      exact hcoord ℓ.val ℓ.property
    let d : ι → R := fun i ↦ c i ℓ.val * (↑w⁻¹ : R)
    have hrℓ : r ℓ.val = ∑ i ∈ S.erase ℓ.val, r i * d i := by
      calc
        r ℓ.val = r ℓ.val * ((w : R) * (↑w⁻¹ : R)) := by simp
        _ = (r ℓ.val * (1 - c ℓ.val ℓ.val)) * (↑w⁻¹ : R) := by rw [hw', mul_assoc]
        _ = (∑ i ∈ S.erase ℓ.val, r i * c i ℓ.val) * (↑w⁻¹ : R) := by rw [hsub]
        _ = ∑ i ∈ S.erase ℓ.val, r i * d i := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    exact (hmin (b.map (basisShearEquiv b ℓ.val d))).not_gt
        (support_card_lt_of_shear b ℓ.property d hrℓ)
  · obtain ⟨u, hu⟩ := hu
    have hu' : (u : R) = c k.val ℓ.val := hu
    have hkℓ' : k.val ≠ ℓ.val := fun h ↦ hkℓ (Subtype.ext h)
    have hℓS : ℓ.val ∈ S.erase k.val := Finset.mem_erase.mpr ⟨hkℓ'.symm, ℓ.property⟩
    have hsplit := (Finset.add_sum_erase S (fun i ↦ r i * c i ℓ.val) k.property).symm
    have hsub : r k.val * c k.val ℓ.val = r ℓ.val - ∑ i ∈ S.erase k.val, r i * c i ℓ.val :=
      eq_sub_iff_add_eq.mpr (hsplit.symm.trans (hcoord ℓ.val ℓ.property).symm)
    let d : ι → R :=
        fun i ↦ (if i = ℓ.val then (1 : R) - c ℓ.val ℓ.val else -c i ℓ.val) * (↑u⁻¹ : R)
    have hrk : r k.val = ∑ i ∈ S.erase k.val, r i * d i := by
      have hsum_d : ∑ i ∈ S.erase k.val, r i * (if i =
          ℓ.val then (1 : R) - c ℓ.val ℓ.val else -c i ℓ.val) =
          r ℓ.val - ∑ i ∈ S.erase k.val, r i * c i ℓ.val := by
        rw [← Finset.add_sum_erase (S.erase k.val) _ hℓS, ite_eq_left rfl, mul_sub, mul_one]
        have herase : ∑ i ∈ (S.erase k.val).erase ℓ.val,
            r i * (if i = ℓ.val then (1 : R) - c ℓ.val ℓ.val else -c i ℓ.val) =
            -∑ i ∈ (S.erase k.val).erase ℓ.val, r i * c i ℓ.val := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hi), mul_neg]
        rw [herase, ← Finset.add_sum_erase (S.erase k.val) (fun i ↦ r i * c i ℓ.val) hℓS]
        abel
      calc
        r k.val = r k.val * ((u : R) * (↑u⁻¹ : R)) := by simp
        _ = (r k.val * c k.val ℓ.val) * (↑u⁻¹ : R) := by rw [hu', mul_assoc]
        _ = (∑ i ∈ S.erase k.val, r i * (if i =
            ℓ.val then (1 : R) - c ℓ.val ℓ.val else -c i ℓ.val)) *
            (↑u⁻¹ : R) := by rw [hsub, hsum_d]
        _ = ∑ i ∈ S.erase k.val, r i * d i := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    exact (hmin (b.map (basisShearEquiv b k.val d))).not_gt
        (support_card_lt_of_shear b k.property d hrk)

/-- Canonical split-section identification `P ≃ₗ[R] LinearMap.range (s ∘ₗ π)` inside `P →₀ R`. -/
private noncomputable def rangeIdemEquiv {P : Type*} [AddCommGroup P] [Module R P]
    {s : P →ₗ[R] P →₀ R} (hs : Finsupp.linearCombination R id ∘ₗ s = LinearMap.id) :
    P ≃ₗ[R] LinearMap.range (s ∘ₗ Finsupp.linearCombination R id) := by
  let π : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
  have hπs : ∀ p : P, π (s p) = p := fun p ↦ DFunLike.congr_fun hs p
  let P₀ : Submodule R (P →₀ R) := LinearMap.range (s ∘ₗ π)
  exact LinearEquiv.ofLinearMap
    (s.codRestrict P₀ fun p ↦ ⟨s p, by simp [π, hπs]⟩)
    (π ∘ₗ P₀.subtype)
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      obtain ⟨w, hw⟩ := z.property; change s (π z.val) = z.val; rw [← hw]; simp [π, hπs])
    (LinearMap.ext hπs)

private theorem rangeIdemEquiv_apply_coe {P : Type*} [AddCommGroup P] [Module R P]
    {s : P →ₗ[R] P →₀ R} (hs : Finsupp.linearCombination R id ∘ₗ s = LinearMap.id) (x : P) :
    (rangeIdemEquiv hs x : P →₀ R) = s x :=
  rfl

/-- **Kaplansky's Finite Free Summand Lemma (single element)**: over a (not necessarily commutative)
local ring `R`, every element `x` of a projective left `R`-module `P` belongs to a finitely
generated free direct summand `E` of `P`. -/
theorem exists_isCompl_finite_free_mem [IsLocalRing R] {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (x : P) :
    ∃ E P' : Submodule R P, IsCompl E P' ∧ Module.Finite R E ∧ Module.Free R E ∧ x ∈ E := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R P›
  let π : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
  have hπs : ∀ p : P, π (s p) = p := fun p ↦ DFunLike.congr_fun hs p
  let e : Module.End R (P →₀ R) := s ∘ₗ π
  let P₀ : Submodule R (P →₀ R) := LinearMap.range e
  let φ : P ≃ₗ[R] P₀ := rangeIdemEquiv hs
  let x₀ : P →₀ R := s x
  have hex₀ : e x₀ = x₀ := by simp [e, x₀, π, hπs]
  have hex_basis : ∃ n : ℕ, ∃ b : Module.Basis P R (P →₀ R), ((b.repr x₀).support).card = n :=
    ⟨((Finsupp.basisSingleOne.repr x₀).support).card, Finsupp.basisSingleOne, rfl⟩
  let b := (Nat.find_spec hex_basis).choose
  have hmin : ∀ b' : Module.Basis P R (P →₀ R),
      ((b.repr x₀).support).card ≤ ((b'.repr x₀).support).card := fun b' ↦ by
    rw [(Nat.find_spec hex_basis).choose_spec]
    exact Nat.find_min' hex_basis ⟨b', rfl⟩
  let S : Finset P := (b.repr x₀).support
  have hC := isUnit_coord_matrix_of_min_support b e hex₀ hmin
  let b_tilde : Module.Basis P R (P →₀ R) := b.map (blockTriangularBasisEquiv b e S hC)
  have hb_mem : ∀ i : S, b_tilde i.val = e (b i.val) := fun i ↦
    blockTriangularBasisEquiv_apply_mem b e S hC i.property
  let E_amb : Submodule R (P →₀ R) := Submodule.span R (Set.range fun i : S ↦ b_tilde i.val)
  let F_amb : Submodule R (P →₀ R) := Submodule.span R (b_tilde '' (S : Set P)ᶜ)
  have hcompl_amb : IsCompl E_amb F_amb := by
    simpa [E_amb, F_amb, Set.image_eq_range] using
      b_tilde.linearIndependent.isCompl_span_image b_tilde.span_eq
        (isCompl_compl (x := (S : Set P)))
  have hE_le : E_amb ≤ P₀ := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; change b_tilde i.val ∈ P₀; rw [hb_mem i]; exact ⟨b i.val, rfl⟩
  have hx₀_mem : x₀ ∈ E_amb := by
    have hx₀_sum : x₀ = ∑ i ∈ S, b.repr x₀ i • b i := by
      simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr x₀).symm
    have hx₀_e : x₀ = ∑ i : S, b.repr x₀ i.val • b_tilde i.val := calc
      x₀ = e (∑ i ∈ S, b.repr x₀ i • b i) := by rw [← hx₀_sum, hex₀]
      _ = ∑ i : S, b.repr x₀ i.val • e (b i.val) := by
        simp only [map_sum, map_smul]; exact (Finset.sum_attach S _).symm
      _ = ∑ i : S, b.repr x₀ i.val • b_tilde i.val :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hb_mem i]
    rw [hx₀_e]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bE_amb : Module.Basis S R E_amb :=
    Module.Basis.span (b_tilde.linearIndependent.comp Subtype.val Subtype.val_injective)
  have : Module.Finite R E_amb := Module.Finite.of_basis bE_amb
  have : Module.Free R E_amb := Module.Free.of_basis bE_amb
  let E₀ : Submodule R P₀ := E_amb.comap P₀.subtype
  let P₀' : Submodule R P₀ := F_amb.comap P₀.subtype
  have hcompl₀ : IsCompl E₀ P₀' := Submodule.isCompl_comap_subtype_of_isCompl_of_le hcompl_amb hE_le
  let eE : E₀ ≃ₗ[R] E_amb := Submodule.submoduleOfEquivOfLe hE_le
  let E : Submodule R P := E₀.map φ.symm.toLinearMap
  let P' : Submodule R P := P₀'.map φ.symm.toLinearMap
  let eEP : E ≃ₗ[R] E_amb := (φ.symm.submoduleMap E₀).symm.trans eE
  refine ⟨E, P', Submodule.isCompl_map φ.symm hcompl₀, Module.Finite.equiv eEP.symm,
    Module.Free.of_equiv eEP.symm, ⟨φ x, ?_, φ.symm_apply_apply x⟩⟩
  change (φ x : P →₀ R) ∈ E_amb
  rwa [rangeIdemEquiv_apply_coe]

/-- If `E₀` and `E₁` are disjoint submodules of `P` that are both finite and free over `R`, then
their supremum `E₀ ⊔ E₁` is finite and free over `R`. -/
private theorem finite_and_free_sup_of_disjoint {P : Type*} [AddCommGroup P] [Module R P]
    {E₀ E₁ : Submodule R P} (hdisj : Disjoint E₀ E₁) [Module.Finite R E₀] [Module.Free R E₀]
    [Module.Finite R E₁] [Module.Free R E₁] :
    Module.Finite R (E₀ ⊔ E₁ : Submodule R P) ∧ Module.Free R (E₀ ⊔ E₁ : Submodule R P) := by
  let S : Submodule R P := E₀ ⊔ E₁
  have hle₀ : E₀ ≤ S := le_sup_left
  have hle₁ : E₁ ≤ S := le_sup_right
  let e_prod : (E₀ × E₁) ≃ₗ[R] S := LinearEquiv.ofBijective
    ((E₀.subtype.coprod E₁.subtype).codRestrict S
      (fun uv ↦ S.add_mem (hle₀ uv.1.property) (hle₁ uv.2.property)))
    ⟨fun uv₁ uv₂ huv ↦ by
        have heq : (uv₁.1 : P) + uv₁.2 = (uv₂.1 : P) + uv₂.2 := congrArg Subtype.val huv
        have hsub : (uv₁.1 : P) - uv₂.1 = (uv₂.2 : P) - uv₁.2 := by
          rw [sub_eq_iff_eq_add, eq_sub_of_add_eq heq]; abel
        have h0 : (uv₁.1 : P) - uv₂.1 = 0 := Submodule.disjoint_def.mp hdisj _
          (E₀.sub_mem uv₁.1.property uv₂.1.property)
              (hsub ▸ E₁.sub_mem uv₂.2.property uv₁.2.property)
        have h1 : uv₁.1 = uv₂.1 := Subtype.ext (sub_eq_zero.mp h0)
        exact Prod.ext h1 (Subtype.ext (add_left_cancel (h1 ▸ heq))),
      fun w ↦ by
        obtain ⟨u₀, hu₀, u₁, hu₁, hw⟩ := Submodule.mem_sup.mp w.property
        exact ⟨(⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩), Subtype.ext hw⟩⟩
  exact ⟨Module.Finite.equiv e_prod, Module.Free.of_equiv e_prod⟩

/-- If `IsCompl A B` in `P` and `IsCompl E₁ Q₁` in `B`, then `IsCompl (A ⊔ E₁.map B.subtype)
(Q₁.map B.subtype)` in `P`. -/
private theorem isCompl_sup_map_subtype {P : Type*} [AddCommGroup P] [Module R P]
    {A B : Submodule R P} (hAB : IsCompl A B) {E₁ Q₁ : Submodule R B} (hEQ : IsCompl E₁ Q₁) :
    IsCompl (A ⊔ E₁.map B.subtype) (Q₁.map B.subtype) :=
  (Submodule.disjoint_map B.subtype_injective hEQ.disjoint).isCompl_sup_left_of_isCompl_sup_right
    (by rwa [← Submodule.map_sup, hEQ.sup_eq_top, Submodule.map_subtype_top])

/-- **Kaplansky's Finite Free Summand Lemma (finite subsets)**: over a (not necessarily commutative)
local ring `R`, every finite subset `S : Finset P` of a projective left `R`-module `P` is contained
in a finitely generated free direct summand `E` of `P`. -/
theorem exists_isCompl_finite_free_subset [IsLocalRing R] {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (S : Finset P) :
    ∃ E P' : Submodule R P, IsCompl E P' ∧ Module.Finite R E ∧ Module.Free R E ∧
      (S : Set P) ⊆ E := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨⊥, ⊤, isCompl_bot_top, inferInstance,
      Module.Free.of_subsingleton R (⊥ : Submodule R P), by simp⟩
  | @insert x S₀ _ ih =>
    obtain ⟨E₀, P₀', hcompl₀, hfin₀, hfree₀, hsub₀⟩ := ih
    have : Module.Projective R P₀' := Module.Projective.of_isCompl hcompl₀.symm
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp
      (hcompl₀.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ E₀ ⊔ P₀')
    obtain ⟨E₁, P₁', hcompl₁, hfin₁, hfree₁, hz_mem⟩ :=
      exists_isCompl_finite_free_mem (R := R) (⟨z, hz⟩ : P₀')
    let E₁_P : Submodule R P := E₁.map P₀'.subtype
    let E : Submodule R P := E₀ ⊔ E₁_P
    have hle₀ : E₀ ≤ E := le_sup_left
    have hle₁ : E₁_P ≤ E := le_sup_right
    let eE₁ : E₁ ≃ₗ[R] E₁_P := Submodule.equivMapOfInjective P₀'.subtype P₀'.subtype_injective E₁
    have : Module.Finite R E₁_P := Module.Finite.equiv eE₁
    have : Module.Free R E₁_P := Module.Free.of_equiv eE₁
    obtain ⟨hfinE, hfreeE⟩ := finite_and_free_sup_of_disjoint
      (hcompl₀.disjoint.mono_right (Submodule.map_subtype_le P₀' E₁))
    refine ⟨E, P₁'.map P₀'.subtype, isCompl_sup_map_subtype hcompl₀ hcompl₁, hfinE, hfreeE, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hyz ▸ E.add_mem (hle₀ hy) (hle₁ ⟨⟨z, hz⟩, hz_mem, rfl⟩), fun a ha ↦ hle₀ (hsub₀ ha)⟩

/-- **Kaplansky's Finite Free Summand Lemma (`Set.Finite` form)**: over a (not necessarily
commutative) local ring `R`, every finite subset `S : Set P` of a projective left `R`-module `P`
is contained in a finitely generated free direct summand `E` of `P`. -/
theorem exists_isCompl_finite_free_of_finite [IsLocalRing R] {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Projective R P] {S : Set P} (hS : S.Finite) :
    ∃ E P' : Submodule R P, IsCompl E P' ∧ Module.Finite R E ∧ Module.Free R E ∧ S ⊆ E := by
  simpa using exists_isCompl_finite_free_subset (R := R) hS.toFinset

end FiniteFreeSummand

/-!
### 2. Countably Generated Projective Modules over Local Rings
-/

section CountableLocal

variable {R : Type*} [Ring R]

/-- Linearly ordered independence criterion for submodules: if `I` is a linear order and each `D a`
is disjoint from `⨆ b : {b : I // b < a}, D b.1`, then `D` is supremum-independent (`iSupIndep D`).
-/
private theorem iSupIndep_of_disjoint_iSup_lt {I P : Type*} [LinearOrder I]
    [AddCommGroup P] [Module R P] (D : I → Submodule R P)
    (hdisj : ∀ a : I, Disjoint (D a) (⨆ b : {b : I // b < a}, D b.val)) : iSupIndep D := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  have key : ∀ (n : ℕ) (s : Finset I), s.card = n → ∀ (v : I → P),
      (∀ i ∈ s, v i ∈ D i) → ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs _ _ _ i hi
      exact (Finset.notMem_empty i (Finset.card_eq_zero.mp hs ▸ hi)).elim
    | succ n ih =>
      intro s hs v hv hsum
      have hs_ne : s.Nonempty := Finset.card_pos.mp (hs ▸ Nat.succ_pos n)
      let m := s.max' hs_ne
      have hm_mem : m ∈ s := Finset.max'_mem s hs_ne
      have hsplit : v m + ∑ j ∈ s.erase m, v j = 0 :=
        (Finset.add_sum_erase s v hm_mem).trans hsum
      have hvm_sup : v m ∈ ⨆ b : {b : I // b < m}, D b.val := by
        rw [eq_neg_of_add_eq_zero_left hsplit]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
        have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
        have hj_lt : j < m := lt_of_le_of_ne (Finset.le_max' s j hj_mem) (Finset.ne_of_mem_erase hj)
        exact le_iSup (fun b : {b : I // b < m} ↦ D b.val) ⟨j, hj_lt⟩ (hv j hj_mem)
      have hvm_zero : v m = 0 := Submodule.disjoint_def.mp (hdisj m) (v m) (hv m hm_mem) hvm_sup
      have herase_zero := ih (s.erase m)
        (by rw [Finset.card_erase_of_mem hm_mem, hs, Nat.succ_sub_one]) v
        (fun j hj ↦ hv j (Finset.mem_of_mem_erase hj)) (by rwa [hvm_zero, zero_add] at hsplit)
      intro i hi
      by_cases him : i = m
      · exact him ▸ hvm_zero
      · exact herase_zero i (Finset.mem_erase.mpr ⟨him, hi⟩)
  exact fun s v hv hsum ↦ key s.card s rfl v hv hsum

private theorem exists_countable_step [IsLocalRing R] {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Projective R P] (AQ : {AQ : Submodule R P × Submodule R P //
      IsCompl AQ.1 AQ.2}) (x : P) :
    ∃ (E : Submodule R P) (AQ' : {AQ : Submodule R P × Submodule R P // IsCompl AQ.1 AQ.2}),
      Module.Free R E ∧ Disjoint E AQ.val.1 ∧ AQ'.val.1 = AQ.val.1 ⊔ E ∧ x ∈ AQ'.val.1 := by
  have : Module.Projective R AQ.val.2 := Module.Projective.of_isCompl AQ.property.symm
  obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp
    (AQ.property.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ AQ.val.1 ⊔ AQ.val.2)
  obtain ⟨E_sub, Q_sub, hcompl, _, hfree, hz_E⟩ :=
    exists_isCompl_finite_free_mem (R := R) (⟨z, hz⟩ : AQ.val.2)
  let E_P : Submodule R P := E_sub.map AQ.val.2.subtype
  have hle₀ : AQ.val.1 ≤ AQ.val.1 ⊔ E_P := le_sup_left
  have hle₁ : E_P ≤ AQ.val.1 ⊔ E_P := le_sup_right
  refine ⟨E_P, ⟨(AQ.val.1 ⊔ E_P, Q_sub.map AQ.val.2.subtype), isCompl_sup_map_subtype AQ.property
      hcompl⟩,
    Module.Free.of_equiv' hfree
      (Submodule.equivMapOfInjective AQ.val.2.subtype AQ.val.2.subtype_injective E_sub),
    (AQ.property.disjoint.mono_right (Submodule.map_subtype_le AQ.val.2 E_sub)).symm, rfl,
    huz ▸ Submodule.add_mem _ (hle₀ hu) (hle₁ ⟨⟨z, hz⟩, hz_E, rfl⟩)⟩

/-- **Countably Generated Projective Modules over Local Rings are Free (indexed range form)**: over
a (not necessarily commutative) local ring `R`, if `P` is a projective left `R`-module spanned by
the range of `g : ι → P` for a countable index type `ι`, then `P` is free over `R`. -/
theorem free_of_countable_range_of_isLocalRing [IsLocalRing R] {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Projective R P] {ι : Type*} [Countable ι] {g : ι → P}
    (hspan : Submodule.span R (Set.range g) = ⊤) : Module.Free R P := by
  by_cases hι : Nonempty ι
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let h : ℕ → P := g ∘ f
    choose stepE stepNext hstep using fun AQ x ↦ exists_countable_step (R := R) (P := P) AQ x
    let st : ℕ → {AQ : Submodule R P × Submodule R P // IsCompl AQ.1 AQ.2} :=
      Nat.rec ⟨(⊥, ⊤), isCompl_bot_top⟩ fun k s ↦ stepNext s (h k)
    let E : ℕ → Submodule R P := fun k ↦ stepE (st k) (h k)
    have : ∀ k : ℕ, Module.Free R (E k) := fun k ↦ (hstep (st k) (h k)).1
    have hpref_eq : ∀ k : ℕ, (st k).val.1 = ⨆ j : {j : ℕ // j < k}, E j.val := fun k ↦ by
      induction k with
      | zero => exact (iSup_eq_bot.mpr fun j ↦ (Nat.not_lt_zero j.val j.property).elim).symm
      | succ k ih =>
        rw [(hstep (st k) (h k)).2.2.1, ih]
        refine le_antisymm
          (sup_le (iSup_le fun j ↦ le_iSup (fun i : {i : ℕ // i < k + 1} ↦ E i.val)
              ⟨j.val, Nat.lt_succ_of_lt j.property⟩)
            (le_iSup (fun i : {i : ℕ // i < k + 1} ↦ E i.val) ⟨k, Nat.lt_succ_self k⟩))
          (iSup_le fun j ↦ (Nat.lt_succ_iff_lt_or_eq.mp j.property).elim
            (fun hlt ↦ le_sup_of_le_left (le_iSup
                (fun i : {i : ℕ // i < k} ↦ E i.val) ⟨j.val, hlt⟩))
            (fun heq ↦ by rw [heq]; exact le_sup_right))
    have hindep : iSupIndep E :=
      iSupIndep_of_disjoint_iSup_lt E fun k ↦ hpref_eq k ▸ (hstep (st k) (h k)).2.1
    have hsup_top : ⨆ k : ℕ, E k = ⊤ := top_unique <| by
      rw [← hspan, ← hf.range_comp g, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hmem : h k ∈ (st (k + 1)).val.1 := (hstep (st k) (h k)).2.2.2
      rw [hpref_eq (k + 1)] at hmem
      exact (iSup_le fun j : {j : ℕ // j < k + 1} ↦ le_iSup E j.val) hmem
    have hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hsup_top
    exact Module.Free.of_equiv
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt : (DirectSum ℕ fun k ↦ E k) ≃ₗ[R] P)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hbot : (⊤ : Submodule R P) = ⊥ := by
      rw [← hspan, Set.range_eq_empty, Submodule.span_empty]
    have : Subsingleton P :=
      (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top hbot.symm)
    exact Module.Free.of_subsingleton R P

/-- **Countably Generated Projective Modules over Local Rings are Free (subset form)**: over a (not
necessarily commutative) local ring `R`, if `P` is a projective left `R`-module admitting a
countable subset `S : Set P` with `Submodule.span R S = ⊤`, then `P` is free over `R`. -/
theorem free_of_countable_span_of_isLocalRing [IsLocalRing R] {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Projective R P] {S : Set P} (hS : S.Countable)
    (hspan : Submodule.span R S = ⊤) : Module.Free R P := by
  have : Countable S := hS.to_subtype
  refine free_of_countable_range_of_isLocalRing (g := (Subtype.val : S → P)) ?_
  rwa [Subtype.range_coe]

end CountableLocal

/-!
### 3. Kaplansky's Projective Decomposition Theorem
-/

section Decomposition

universe u v

variable {R : Type u} [Ring R]

/-- Single-step `e`-support expansion of a subset `X : Set I` under `e : Module.End R (I →₀ R)`. -/
private noncomputable def suppStep {I : Type v} (e : Module.End R (I →₀ R)) (X : Set I) : Set I :=
  ⋃ j ∈ X, ((e (Finsupp.single j 1)).support : Set I)

/-- Countable `e`-closed hull of a single coordinate `i : I` under `e : Module.End R (I →₀ R)`. -/
private noncomputable def suppHull {I : Type v} (e : Module.End R (I →₀ R)) (i : I) : Set I :=
  ⋃ n : ℕ, (suppStep e)^[n] {i}

private theorem mem_suppHull_self {I : Type v} (e : Module.End R (I →₀ R)) (i : I) :
    i ∈ suppHull e i :=
  Set.mem_iUnion.mpr ⟨0, rfl⟩

private theorem countable_suppHull {I : Type v} (e : Module.End R (I →₀ R)) (i : I) :
    (suppHull e i).Countable := by
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  induction n with
  | zero => exact Set.finite_singleton i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.biUnion fun j _ ↦ Finset.finite_toSet _

private theorem suppHull_closed {I : Type v} (e : Module.End R (I →₀ R)) (i : I) {j : I}
    (hj : j ∈ suppHull e i) :
    ((e (Finsupp.single j 1)).support : Set I) ⊆ suppHull e i := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hj
  exact fun k hk ↦ Set.mem_iUnion.mpr ⟨n + 1, by
    rw [Function.iterate_succ_apply']; exact Set.mem_biUnion hn hk⟩

/-- Successor step of the transfinite coordinate filtration. -/
private noncomputable def coordSuccStep {I : Type v} (e : Module.End R (I →₀ R)) (K : Set I) :
    Set I := by
  classical
  exact if h : (Kᶜ : Set I).Nonempty then K ∪ suppHull e h.choose else Set.univ

private theorem coordSuccStep_pos {I : Type v} (e : Module.End R (I →₀ R)) {K : Set I}
    (h : (Kᶜ : Set I).Nonempty) :
    coordSuccStep e K = K ∪ suppHull e h.choose := by
  dsimp only [coordSuccStep]; exact dite_eq_left h

private theorem coordSuccStep_neg {I : Type v} (e : Module.End R (I →₀ R)) {K : Set I}
    (h : ¬ (Kᶜ : Set I).Nonempty) :
    coordSuccStep e K = Set.univ := by
  dsimp only [coordSuccStep]; exact dite_eq_right h

/-- Transfinite coordinate filtration `J α ⊆ I` constructed by `Ordinal.limitRecOn`. -/
private noncomputable def coordFiltration {I : Type v} (e : Module.End R (I →₀ R)) :
    Ordinal.{v} → Set I := fun o ↦
  Ordinal.limitRecOn o ∅ (fun _ Jα ↦ coordSuccStep e Jα)
      (fun o _ f ↦ ⋃ β : Set.Iio o, f β.val β.property)

private theorem coordFiltration_zero {I : Type v} (e : Module.End R (I →₀ R)) :
    coordFiltration e 0 = ∅ := Ordinal.limitRecOn_zero _ _ _

private theorem coordFiltration_add_one {I : Type v} (e : Module.End R (I →₀ R))
    (α : Ordinal.{v}) : coordFiltration e (α + 1) = coordSuccStep e (coordFiltration e α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private theorem coordFiltration_limit {I : Type v} (e : Module.End R (I →₀ R)) {o : Ordinal.{v}}
    (ho : Order.IsSuccLimit o) : coordFiltration e o = ⋃ β : Set.Iio o, coordFiltration e β.val :=
  Ordinal.limitRecOn_limit o _ _ _ ho

private theorem coordFiltration_le_add_one {I : Type v} (e : Module.End R (I →₀ R))
    (α : Ordinal.{v}) : coordFiltration e α ⊆ coordFiltration e (α + 1) := by
  rw [coordFiltration_add_one]
  by_cases h : ((coordFiltration e α)ᶜ : Set I).Nonempty
  · rw [coordSuccStep_pos e h]; exact Set.subset_union_left
  · rw [coordSuccStep_neg e h]; exact Set.subset_univ _

private theorem coordFiltration_monotone {I : Type v} (e : Module.End R (I →₀ R)) :
    Monotone (coordFiltration e) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hαβ]
  | add_one β ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · exact (ih (Order.le_of_lt_succ hlt)).trans (coordFiltration_le_add_one e β)
    · exact Set.Subset.rfl
  | limit o ho _ =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · rw [coordFiltration_limit e ho]
      exact Set.subset_iUnion (fun β : Set.Iio o ↦ coordFiltration e β.val) ⟨α, hlt⟩
    · exact Set.Subset.rfl

private theorem coordFiltration_closed {I : Type v} (e : Module.End R (I →₀ R))
    (α : Ordinal.{v}) {j : I} (hj : j ∈ coordFiltration e α) :
    ((e (Finsupp.single j 1)).support : Set I) ⊆ coordFiltration e α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [coordFiltration_zero] at hj; exact hj.elim
  | add_one α ih =>
    rw [coordFiltration_add_one] at hj ⊢
    by_cases hne : ((coordFiltration e α)ᶜ : Set I).Nonempty
    · rw [coordSuccStep_pos e hne] at hj ⊢
      rcases hj with hjα | hjC
      · exact (ih hjα).trans Set.subset_union_left
      · exact (suppHull_closed e hne.choose hjC).trans Set.subset_union_right
    · rw [coordSuccStep_neg e hne]; exact Set.subset_univ _
  | limit o ho ih =>
    rw [coordFiltration_limit e ho] at hj ⊢
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp hj
    exact (ih β.val β.property hβ).trans
      (Set.subset_iUnion (fun γ : Set.Iio o ↦ coordFiltration e γ.val) β)

private theorem countable_coordFiltration_sdiff {I : Type v} (e : Module.End R (I →₀ R))
    (α : Ordinal.{v}) : (coordFiltration e (α + 1) \ coordFiltration e α).Countable := by
  rw [coordFiltration_add_one]
  by_cases hne : ((coordFiltration e α)ᶜ : Set I).Nonempty
  · rw [coordSuccStep_pos e hne, Set.union_sdiff_left]
    exact (countable_suppHull e hne.choose).mono Set.sdiff_subset
  · rw [coordSuccStep_neg e hne,
      Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne), Set.sdiff_self]
    exact Set.countable_empty

private theorem coordFiltration_ord_succ_eq_univ {I : Type v} (e : Module.End R (I →₀ R)) :
    coordFiltration e (Order.succ (Cardinal.mk I)).ord = Set.univ := by
  classical
  let γ : Ordinal.{v} := (Order.succ (Cardinal.mk I)).ord
  by_contra hne_univ
  have hcompl_ne : ∀ α < γ, ((coordFiltration e α)ᶜ : Set I).Nonempty := fun α hα ↦ by
    rw [← Set.ne_empty_iff_nonempty, Ne, Set.compl_empty_iff]
    exact fun hu ↦ hne_univ (Set.univ_subset_iff.mp (hu ▸ coordFiltration_monotone e hα.le))
  have h0_lt : (0 : Ordinal.{v}) < γ := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact Order.bot_lt_succ (Cardinal.mk I)
  let pick : Ordinal.{v} → I := fun α ↦
    if h : ((coordFiltration e α)ᶜ : Set I).Nonempty then h.choose else (hcompl_ne 0 h0_lt).choose
  have hinj : Set.InjOn pick (Set.Iio γ) := by
    intro α hα β hβ hEq
    wlog hlt : α < β generalizing α β
    · rcases lt_trichotomy α β with hlt' | rfl | hgt
      · exact (hlt hlt').elim
      · rfl
      · exact (this hβ hα hEq.symm hgt).symm
    have hα_c := hcompl_ne α hα
    have hβ_c := hcompl_ne β hβ
    have hpα : pick α = hα_c.choose := dite_eq_left hα_c
    have hpβ : pick β = hβ_c.choose := dite_eq_left hβ_c
    have hmem_succ : hα_c.choose ∈ coordFiltration e (α + 1) := by
      rw [coordFiltration_add_one, coordSuccStep_pos e hα_c]
      exact Or.inr (mem_suppHull_self e hα_c.choose)
    exact (hβ_c.choose_spec (hpβ ▸ hEq ▸ hpα ▸
      coordFiltration_monotone e (Order.succ_le_of_lt hlt) hmem_succ)).elim
  exact Cardinal.not_injective_limitation_set pick hinj

/-- If `K : Set I` is `e`-closed, then `e` maps `Finsupp.supported R R K` into itself. -/
private theorem map_mem_supported_of_closed {I : Type v} (e : Module.End R (I →₀ R)) {K : Set I}
    (hK : ∀ j ∈ K, ((e (Finsupp.single j 1)).support : Set I) ⊆ K) {w : I →₀ R}
    (hw : w ∈ Finsupp.supported R R K) : e w ∈ Finsupp.supported R R K := by
  have hle : (Finsupp.supported R R K).map e ≤ Finsupp.supported R R K := by
    conv_lhs => rw [Finsupp.supported_eq_span_single]
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact hK j hj
  exact hle ⟨w, hw, rfl⟩

/-- Coordinate filter endomorphism `x ↦ x.filter (· ∈ K)` on `I →₀ R`. -/
private noncomputable def filterEnd {I : Type v} (K : Set I) : Module.End R (I →₀ R) :=
  let _ : DecidablePred (· ∈ K) := Classical.decPred (· ∈ K)
  (Finsupp.supported R R K).subtype ∘ₗ Finsupp.restrictDom R R K

private theorem filterEnd_apply {I : Type v} (K : Set I) [DecidablePred (· ∈ K)]
    (x : I →₀ R) (i : I) : filterEnd (R := R) K x i = if i ∈ K then x i else 0 := by
  dsimp only [filterEnd]; let _ : DecidablePred (· ∈ K) := Classical.decPred (· ∈ K)
  change (Finsupp.restrictDom R R K x : I →₀ R) i = _
  rw [Finsupp.restrictDom_apply, Finsupp.filter_apply]; by_cases hi : i ∈ K <;> simp [hi]

private theorem filterEnd_mem_supported {I : Type v} (K : Set I) (x : I →₀ R) :
    filterEnd (R := R) K x ∈ Finsupp.supported R R K := by
  classical
  exact (Finsupp.mem_supported' R _).mpr fun i hi ↦ by rw [filterEnd_apply, ite_eq_right hi]

private theorem filterEnd_eq_self_of_mem_supported {I : Type v} {K : Set I} {x : I →₀ R}
    (hx : x ∈ Finsupp.supported R R K) : filterEnd (R := R) K x = x := by
  classical
  ext i
  rw [filterEnd_apply]
  by_cases hi : i ∈ K
  · exact ite_eq_left hi
  · exact (ite_eq_right hi).trans ((Finsupp.mem_supported' R x).mp hx i hi).symm

private theorem add_filterEnd_sdiff_eq_of_mem_supported {I : Type v} (K₁ : Set I) {K₂ : Set I}
    {x : I →₀ R} (hx : x ∈ Finsupp.supported R R K₂) :
    filterEnd (R := R) K₁ x + filterEnd (R := R) (K₂ \ K₁) x = x := by
  classical
  ext i
  rw [add_apply, filterEnd_apply, filterEnd_apply]
  by_cases hi₁ : i ∈ K₁
  · simp [hi₁]
  · by_cases hi₂ : i ∈ K₂
    · simp [hi₁, hi₂]
    · simp [hi₁, hi₂, ((Finsupp.mem_supported' R x).mp hx i hi₂).symm]

private theorem countable_span_supported {I : Type v} {Δ : Set I} (hΔ : Δ.Countable) :
    ∃ S : Set (Finsupp.supported R R Δ), S.Countable ∧ Submodule.span R S = ⊤ := by
  let singleΔ : Δ → Finsupp.supported R R Δ := fun j ↦
    ⟨Finsupp.single j.val 1, Finsupp.single_mem_supported R 1 j.property⟩
  have : Countable Δ := hΔ.to_subtype
  refine ⟨Set.range singleΔ, Set.countable_range singleΔ, ?_⟩
  apply Submodule.map_injective_of_injective (Finsupp.supported R R Δ).subtype_injective
  rw [Submodule.map_span, Submodule.map_subtype_top]
  conv_rhs => rw [Finsupp.supported_eq_span_single]
  refine congrArg (Submodule.span R) ?_
  ext v; simp only [singleΔ, Set.mem_image, Set.mem_range]
  exact ⟨by rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩,
    by rintro ⟨j, hj, rfl⟩; exact ⟨⟨Finsupp.single j 1,
      Finsupp.single_mem_supported R 1 hj⟩, ⟨⟨j, hj⟩, rfl⟩, rfl⟩⟩

/-- One transfinite step `D₀ α` inside `P₀ = LinearMap.range e`, defined as the kernel of the
coordinate-filtered retraction `P_sub (α + 1) →ₗ[R] P_sub α`. -/
private theorem exists_step_summand_in_range_idem {I : Type v} (e : Module.End R (I →₀ R))
    (he_idem : ∀ z : I →₀ R, e (e z) = e z)
    [Module.Projective R (LinearMap.range e)] (α : Ordinal.{v}) :
    let P₀ := LinearMap.range e
    let P_sub : Ordinal.{v} → Submodule R P₀ := fun β ↦
      (Finsupp.supported R R (coordFiltration e β)).comap P₀.subtype
    ∃ D : Submodule R P₀,
      D ≤ P_sub (α + 1) ∧ Disjoint D (P_sub α) ∧ P_sub (α + 1) = P_sub α ⊔ D ∧
        Module.Projective R D ∧ (∃ S : Set D, S.Countable ∧ Submodule.span R S = ⊤) := by
  intro P₀ P_sub
  have he_eq_of_mem : ∀ z : P₀, e z.val = z.val := fun z ↦ by
    obtain ⟨w, hw⟩ := z.property; rw [← hw]; exact he_idem w
  let J := coordFiltration e
  have hP_sub_mono : Monotone P_sub := fun β₁ β₂ hβ ↦
    Submodule.comap_mono (Finsupp.supported_mono (coordFiltration_monotone e hβ))
  let proj_sub : ∀ β : Ordinal.{v}, P₀ →ₗ[R] P_sub β := fun β ↦
    ((e ∘ₗ filterEnd (R := R) (J β) ∘ₗ P₀.subtype).codRestrict P₀ (fun _ ↦ ⟨_, rfl⟩)).codRestrict
      (P_sub β) fun z ↦ map_mem_supported_of_closed e
        (fun j hj ↦ coordFiltration_closed e β hj) (filterEnd_mem_supported (J β) z.val)
  have hproj_id : ∀ (β : Ordinal.{v}) (x : P_sub β), proj_sub β x.val = x := fun β x ↦ by
    apply Subtype.ext; apply Subtype.ext
    change e (filterEnd (R := R) (J β) x.val.val) = x.val.val
    rw [filterEnd_eq_self_of_mem_supported (show x.val.val ∈ Finsupp.supported R R
        (J β) from x.property),
      he_eq_of_mem x.val]
  let incl_succ : P_sub α →ₗ[R] P_sub (α + 1) :=
    Submodule.inclusion (hP_sub_mono (Order.le_succ α))
  let r_map : P_sub (α + 1) →ₗ[R] P_sub α := proj_sub α ∘ₗ (P_sub (α + 1)).subtype
  have hr_incl : ∀ x : P_sub α, r_map (incl_succ x) = x := hproj_id α
  let D_ker : Submodule R (P_sub (α + 1)) := LinearMap.ker r_map
  let D₀ : Submodule R P₀ := D_ker.map (P_sub (α + 1)).subtype
  have hD₀_le : D₀ ≤ P_sub (α + 1) := Submodule.map_subtype_le (P_sub (α + 1)) D_ker
  have hD₀_disj : Disjoint D₀ (P_sub α) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨y, hy_ker, rfl⟩ hzP
    have h0 : (⟨y.val, hzP⟩ : P_sub α) = 0 := by
      rw [← hr_incl ⟨y.val, hzP⟩, show incl_succ ⟨y.val, hzP⟩ = y from Subtype.ext rfl]
      exact LinearMap.mem_ker.mp hy_ker
    exact congrArg Subtype.val h0
  let _ : AddCommGroup (I →₀ R) := Finsupp.instAddCommGroup
  let q_end : Module.End R (P_sub (α + 1)) :=
    { toFun := fun y ↦ ⟨⟨y.val.val -
        ((r_map y).val : P₀).val, P₀.sub_mem y.val.property ((r_map y).val : P₀).property⟩,
        (Finsupp.supported R R (J (α + 1))).sub_mem y.property
          (hP_sub_mono (Order.le_succ α) (r_map y).property)⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| Subtype.ext <| by
        change (y₁.val.val + y₂.val.val) - ((r_map (y₁ + y₂)).val : P₀).val =
          (y₁.val.val - ((r_map y₁).val : P₀).val) + (y₂.val.val - ((r_map y₂).val : P₀).val)
        rw [map_add]
        change (y₁.val.val + y₂.val.val) - (((r_map y₁).val : P₀).val +
            ((r_map y₂).val : P₀).val) = _
        abel
      map_smul' := fun r y ↦ Subtype.ext <| Subtype.ext <| by
        change r • y.val.val - ((r_map (r • y)).val : P₀).val =
            r • (y.val.val - ((r_map y).val : P₀).val)
        rw [map_smul]
        change r • y.val.val - r • ((r_map y).val : P₀).val = _
        rw [smul_sub] }
  have hq_add : ∀ y : P_sub (α + 1), incl_succ (r_map y) + q_end y = y := fun y ↦
    Subtype.ext <| Subtype.ext <| add_sub_cancel ((r_map y).val : P₀).val y.val.val
  let q_map : P_sub (α + 1) →ₗ[R] D_ker :=
    q_end.codRestrict D_ker fun y ↦ by
      rw [LinearMap.mem_ker]
      have hmap := congrArg r_map (hq_add y)
      rw [map_add, hr_incl] at hmap
      apply Subtype.ext; apply Subtype.ext
      exact add_left_cancel
        ((congrArg (fun w : P_sub α ↦ w.val.val) hmap).trans (add_zero _).symm)
  have hP_succ_sup : P_sub (α + 1) = P_sub α ⊔ D₀ := by
    refine le_antisymm (fun z hz ↦ ?_) (sup_le (hP_sub_mono (Order.le_succ α)) hD₀_le)
    let y : P_sub (α + 1) := ⟨z, hz⟩
    let u : P_sub α := r_map y
    let v : D_ker := q_map y
    exact Submodule.mem_sup.mpr ⟨u.val, u.property, v.val.val, ⟨v.val, v.property, rfl⟩,
        add_sub_cancel u.val z⟩
  have hD₀_proj : Module.Projective R D₀ := by
    have : Module.Projective R (P_sub (α + 1)) :=
      Module.Projective.of_split (P_sub (α + 1)).subtype (proj_sub (α + 1))
        (LinearMap.ext (hproj_id (α + 1)))
    have hD_ker_proj : Module.Projective R D_ker :=
      Module.Projective.of_split D_ker.subtype q_map <| LinearMap.ext fun y ↦
        Subtype.ext <| Subtype.ext <| Subtype.ext <| by
          change y.val.val.val - ((r_map y.val).val : P₀).val = y.val.val.val
          have hy0 : ((r_map y.val).val : P₀).val = 0 :=
            congrArg (fun w : P_sub α ↦ w.val.val) (LinearMap.mem_ker.mp y.property)
          rw [hy0, sub_zero]
    exact @Module.Projective.of_equiv' _ _ _ _ _ _ _ _ hD_ker_proj
      (Submodule.equivMapOfInjective (P_sub (α + 1)).subtype (P_sub (α + 1)).subtype_injective _)
  have hD₀_countable : ∃ S : Set D₀, S.Countable ∧ Submodule.span R S = ⊤ := by
    let Δ : Set I := J (α + 1) \ J α
    let ew_lin : Finsupp.supported R R Δ →ₗ[R] P_sub (α + 1) :=
      { toFun := fun w ↦ ⟨⟨e w.val, ⟨w.val, rfl⟩⟩, map_mem_supported_of_closed e
          (fun j hj ↦ coordFiltration_closed e (α + 1) hj)
          (Finsupp.supported_mono Set.sdiff_subset w.property)⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext <| Subtype.ext <| map_add e w₁.val w₂.val
        map_smul' := fun r w ↦ Subtype.ext <| Subtype.ext <| map_smul e r w.val }
    let ψ : Finsupp.supported R R Δ →ₗ[R] D₀ :=
      ((P_sub (α + 1)).subtype.submoduleMap D_ker) ∘ₗ q_map ∘ₗ ew_lin
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨z, y, hy_ker, rfl⟩
      let w₀ : I →₀ R := filterEnd (R := R) Δ y.val.val
      have hw₀_mem : w₀ ∈ Finsupp.supported R R Δ := filterEnd_mem_supported Δ y.val.val
      refine ⟨⟨w₀, hw₀_mem⟩, Subtype.ext ?_⟩
      have hdecomp := add_filterEnd_sdiff_eq_of_mem_supported (J α)
        (show y.val.val ∈ Finsupp.supported R R (J (α + 1)) from y.property)
      have hr0 : ((r_map y).val : P₀).val = 0 := congrArg (fun u : P_sub α ↦ u.val.val) hy_ker
      have he_decomp : e w₀ = y.val.val := calc
        e w₀ = ((r_map y).val : P₀).val + e w₀ := by rw [hr0, zero_add]
        _ = e (filterEnd (R := R) (J α) y.val.val + w₀) := (map_add e _ _).symm
        _ = y.val.val := by rw [hdecomp, he_eq_of_mem y.val]
      change (q_map (ew_lin ⟨w₀, hw₀_mem⟩)).val.val = y.val
      rw [show ew_lin ⟨w₀, hw₀_mem⟩ = y from Subtype.ext <| Subtype.ext he_decomp]
      apply Subtype.ext
      change y.val.val - ((r_map y).val : P₀).val = y.val.val
      rw [hr0, sub_zero]
    obtain ⟨genΔ, hgenΔ_cnt, hgenΔ_span⟩ :=
      countable_span_supported (R := R) (countable_coordFiltration_sdiff e α)
    refine ⟨ψ '' genΔ, hgenΔ_cnt.image ψ, ?_⟩
    rw [← Submodule.map_span, hgenΔ_span, Submodule.map_top, LinearMap.range_eq_top.mpr hψ_surj]
  exact ⟨D₀, hD₀_le, hD₀_disj, hP_succ_sup, hD₀_proj, hD₀_countable⟩

private theorem le_iSup_toType_of_lt {M : Type*} [CompleteLattice M] (f : Ordinal.{v} → M)
    {α β : Ordinal.{v}} (hlt : α < β) :
    f α ≤ ⨆ a : β.ToType, f (Ordinal.ToType.toOrd a).val := by
  let a : β.ToType := Ordinal.ToType.mk ⟨α, hlt⟩
  have ha : (Ordinal.ToType.toOrd a).val = α := by simp [a]
  exact le_iSup_of_le a (by rw [ha])

/-- Transfinite exhaustion and independence of the summand family inside `P₀ = LinearMap.range e`.
-/
private theorem exists_summand_family_in_range_idem {I : Type v} (e : Module.End R (I →₀ R))
    (he_idem : ∀ z : I →₀ R, e (e z) = e z)
    [Module.Projective R (LinearMap.range e)] :
    let P₀ := LinearMap.range e
    let γ : Ordinal.{v} := (Order.succ (Cardinal.mk I)).ord
    ∃ D_P₀ : γ.ToType → Submodule R P₀,
      iSupIndep D_P₀ ∧ (⨆ a : γ.ToType, D_P₀ a = ⊤) ∧
        (∀ a : γ.ToType, Module.Projective R (D_P₀ a)) ∧
        (∀ a : γ.ToType, ∃ S : Set (D_P₀ a), S.Countable ∧ Submodule.span R S = ⊤) := by
  intro P₀ γ
  let J := coordFiltration e
  let P_sub : Ordinal.{v} → Submodule R P₀ := fun α ↦
    (Finsupp.supported R R (J α)).comap P₀.subtype
  have hP_sub_mono : Monotone P_sub := fun α β hαβ ↦
    Submodule.comap_mono (Finsupp.supported_mono (coordFiltration_monotone e hαβ))
  choose D₀ hD₀_le hD₀_disj hP_succ_sup hD₀_proj hD₀_countable using
    fun α : Ordinal.{v} ↦ exists_step_summand_in_range_idem e he_idem α
  have hsup_eq_P_sub : ∀ β : Ordinal.{v},
      (⨆ α : β.ToType, D₀ (Ordinal.ToType.toOrd α).val) = P_sub β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      have h1 : (⨆ α : (0 : Ordinal.{v}).ToType, D₀ (Ordinal.ToType.toOrd α).val) = ⊥ :=
        iSup_eq_bot.mpr fun α ↦ (IsEmpty.false α).elim
      have h2 : P_sub 0 = ⊥ := by
        dsimp only [P_sub, J]
        rw [coordFiltration_zero, Finsupp.supported_empty, Submodule.comap_bot,
          Submodule.ker_subtype]
      rw [h1, h2]
    | add_one β ih =>
      have hsucc : P_sub (β + 1) = P_sub β ⊔ D₀ β := hP_succ_sup β
      rw [hsucc, ← ih]
      refine le_antisymm (iSup_le fun a ↦ ?_) (sup_le ?_ ?_)
      · let α := Ordinal.ToType.toOrd a
        have hα_lt : α.val < Order.succ β := α.property
        rcases Order.lt_succ_iff_eq_or_lt.mp hα_lt with heq | hlt
        · change D₀ α.val ≤ _; rw [heq]; exact le_sup_right
        · exact le_sup_of_le_left (le_iSup_toType_of_lt D₀ hlt)
      · exact iSup_le fun b ↦ le_iSup_toType_of_lt D₀
          (lt_trans (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).property) (Order.lt_succ β))
      · exact le_iSup_toType_of_lt D₀ (Order.lt_succ β)
    | limit o ho ih =>
      refine le_antisymm
        (iSup_le fun a ↦
          (hD₀_le _).trans (hP_sub_mono (ho.succ_lt (Ordinal.ToType.toOrd a).property).le))
        (fun z hz ↦ ?_)
      have hz_supp : (z.val.support : Set I) ⊆ ⋃ β : Set.Iio o, J β.val := by
        have hzJ : (z.val.support : Set I) ⊆ coordFiltration e o := hz
        rwa [coordFiltration_limit e ho] at hzJ
      by_cases hne : z.val.support.Nonempty
      · choose f hf using fun j : z.val.support ↦ Set.mem_iUnion.mp (hz_supp j.property)
        let β_max : Set.Iio o :=
          z.val.support.attach.sup' (Finset.attach_nonempty_iff.mpr hne) fun j ↦ f j
        have hz_β : z ∈ P_sub β_max.val := fun j hj ↦
          coordFiltration_monotone e
            (Finset.le_sup' (fun k : z.val.support ↦ f k) (Finset.mem_attach _ ⟨j, hj⟩))
                (hf ⟨j, hj⟩)
        rw [← ih β_max.val β_max.property] at hz_β
        exact (iSup_le fun b ↦ le_iSup_toType_of_lt D₀
          (lt_trans (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).property)
              (Set.mem_Iio.mp β_max.property))) hz_β
      · rw [show z = 0 from Subtype.ext
          (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne))]
        exact zero_mem _
  let D_P₀ : γ.ToType → Submodule R P₀ := fun a ↦ D₀ (Ordinal.ToType.toOrd a).val
  refine ⟨D_P₀, iSupIndep_of_disjoint_iSup_lt (I := γ.ToType) (P := P₀) D_P₀ fun a ↦ ?_,
    ?_, fun a ↦ hD₀_proj _, fun a ↦ hD₀_countable _⟩
  · let α := (Ordinal.ToType.toOrd a).val
    have hdisj_α : Disjoint (D₀ α) (P_sub α) := hD₀_disj α
    refine hdisj_α.mono_right ?_
    rw [← hsup_eq_P_sub α]
    exact iSup_le fun b ↦ le_iSup_toType_of_lt D₀
      (Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.lt_iff_lt.mpr b.property))
  · change (⨆ a : γ.ToType, D₀ (Ordinal.ToType.toOrd a).val) = ⊤
    rw [hsup_eq_P_sub γ]
    dsimp only [P_sub, J, γ]
    rw [coordFiltration_ord_succ_eq_univ e, Finsupp.supported_univ, Submodule.comap_top]

/-- **Kaplansky's Projective Decomposition Theorem (internal direct-sum form)**: over an arbitrary
ring `R`, every projective left `R`-module `P` decomposes as an internal direct sum of countably
generated projective submodules. -/
theorem exists_isInternal_countable_projective {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] :
    ∃ (A : Type v) (_ : DecidableEq A) (D : A → Submodule R P),
      DirectSum.IsInternal D ∧
        (∀ a : A, Module.Projective R (D a)) ∧
        (∀ a : A, ∃ S : Set (D a), S.Countable ∧ Submodule.span R S = ⊤) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R P›
  let π : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
  have hπs : ∀ p : P, π (s p) = p := fun p ↦ DFunLike.congr_fun hs p
  let e : Module.End R (P →₀ R) := s ∘ₗ π
  have he_idem : ∀ z : P →₀ R, e (e z) = e z := fun z ↦ by simp [e, π, hπs]
  let φ : P ≃ₗ[R] LinearMap.range e := rangeIdemEquiv hs
  have : Module.Projective R (LinearMap.range e) := Module.Projective.of_equiv' φ
  obtain ⟨D_P₀, hD_P₀_indep, hD_P₀_sup, hD_P₀_proj, hD_P₀_cnt⟩ :=
    exists_summand_family_in_range_idem e he_idem
  let A : Type v := ((Order.succ (Cardinal.mk P)).ord).ToType
  let D : A → Submodule R P := fun a ↦ (D_P₀ a).map φ.symm.toLinearMap
  have hD_indep : iSupIndep D :=
    LinearMap.iSupIndep_map φ.symm.toLinearMap φ.symm.injective hD_P₀_indep
  have hD_sup : ⨆ a : A, D a = ⊤ := by
    dsimp only [D]
    rw [← Submodule.map_iSup, hD_P₀_sup, Submodule.map_top, LinearEquiv.range]
  refine ⟨A, inferInstance, D,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hD_indep hD_sup,
    fun a ↦ ?_, fun a ↦ ?_⟩
  · have : Module.Projective R (D_P₀ a) := hD_P₀_proj a
    exact Module.Projective.of_equiv' (φ.symm.submoduleMap (D_P₀ a))
  · obtain ⟨S₀, hS₀_cnt, hS₀_span⟩ := hD_P₀_cnt a
    let eDa : D_P₀ a ≃ₗ[R] D a := φ.symm.submoduleMap (D_P₀ a)
    refine ⟨eDa.toLinearMap '' S₀, hS₀_cnt.image eDa.toLinearMap, ?_⟩
    rw [← Submodule.map_span, hS₀_span, Submodule.map_top, LinearEquiv.range]

/-- **Kaplansky's Projective Decomposition Theorem (external direct-sum form)**: over an arbitrary
ring `R`, every projective left `R`-module `P` is isomorphic to a direct sum of countably generated
projective left `R`-modules. -/
theorem exists_directSum_countable_projective {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] :
    ∃ (A : Type v) (_ : DecidableEq A) (D : A → Type v) (_ : ∀ a, AddCommGroup (D a))
      (_ : ∀ a, Module R (D a)),
      (∀ a, Module.Projective R (D a)) ∧
        (∀ a, ∃ S : Set (D a), S.Countable ∧ Submodule.span R S = ⊤) ∧
        Nonempty (P ≃ₗ[R] DirectSum A D) := by
  obtain ⟨A, instDec, D, hInt, hProj, hCnt⟩ :=
    exists_isInternal_countable_projective (R := R) (P := P)
  exact ⟨A, instDec, fun a ↦ D a, inferInstance, inferInstance, hProj, hCnt,
    ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap D) hInt).symm⟩⟩

end Decomposition

/-!
### 4. Kaplansky's Theorem on Projective Modules over Local Rings and Sharpness Witnesses
-/

section LocalTheorem

/-- **Kaplansky's Theorem on Projective Modules over Local Rings**: over any (not necessarily
commutative) local ring `R`, every projective left `R`-module `P` (of arbitrary cardinality) is
free over `R`. -/
theorem free_of_isLocalRing {R P : Type*} [Ring R] [IsLocalRing R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] : Module.Free R P := by
  obtain ⟨A, instDec, D, hInt, hProj, hCnt⟩ :=
    exists_isInternal_countable_projective (R := R) (P := P)
  have : ∀ a : A, Module.Free R (D a) := fun a ↦ by
    have : Module.Projective R (D a) := hProj a
    obtain ⟨S, hS_cnt, hS_span⟩ := hCnt a
    exact free_of_countable_span_of_isLocalRing hS_cnt hS_span
  exact Module.Free.of_equiv
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap D) hInt : (DirectSum A fun a ↦ D a) ≃ₗ[R] P)

end LocalTheorem

end Module.Projective

/-- **Kaplansky's Equivalence over Local Rings**: over any (not necessarily commutative) local ring
`R`, a left `R`-module `P` of arbitrary cardinality is projective over `R` if and only if it is
free over `R`. -/
theorem Module.projective_iff_free_of_isLocalRing {R P : Type*} [Ring R] [IsLocalRing R]
    [AddCommGroup P] [Module R P] :
    Module.Projective R P ↔ Module.Free R P :=
  ⟨fun _ ↦ Module.Projective.free_of_isLocalRing, fun _ ↦ inferInstance⟩

namespace Module.Projective

section Sharpness

/-- Over `ℚ × ℚ`, the principal ideal generated by `(1, 0)` is nontrivial, finitely generated, and
projective, yet not free over `ℚ × ℚ`, demonstrating sharpness of the `IsLocalRing` hypothesis in
Kaplansky's theorem. -/
theorem projective_and_not_free_span_one_zero_rat_prod :
    ¬ IsLocalRing (ℚ × ℚ) ∧
      Nontrivial (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      Module.Finite (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      Module.Projective (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      ¬ Module.Free (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) := by
  have ⟨hnt, hfin, hproj, _, _, hnot_free⟩ := Module.ProjectiveDualBasis.spanOneZeroRatProd_witness
  exact ⟨IsLocalRing.not_isLocalRing_of_prod_of_nontrivial ℚ ℚ, hnt, hfin, hproj, hnot_free⟩

attribute [local instance] instIsPrimeSpanTwoInt

/-- Over the local ring `R₂ = ℤ_{(2)}`, the residue module `R₂ ⧸ IsLocalRing.maximalIdeal R₂` is
nontrivial yet neither projective nor free over `R₂`, demonstrating sharpness of projectivity in
Kaplansky's theorem. -/
theorem not_projective_and_not_free_quotient_maximalIdeal_localization_two_int :
    IsLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      Nontrivial
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) ∧
      ¬ Module.Projective (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) ∧
      ¬ Module.Free (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let R₂ := Localization.AtPrime p2
  let 𝔪 := IsLocalRing.maximalIdeal R₂
  let M₂ := R₂ ⧸ 𝔪
  have hnt : Nontrivial M₂ :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal R₂).ne_top
  have hnot_free : ¬ Module.Free R₂ M₂ := fun hfree ↦ by
    have : Module.Free R₂ M₂ := hfree
    have : Module.IsTorsionFree R₂ M₂ := inferInstance
    let t : R₂ := algebraMap ℤ R₂ 2
    have ht_mem : t ∈ 𝔪 :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ p2 2).mpr (Ideal.mem_span_singleton_self 2)
    have ht_ne : t ≠ 0 := fun ht0 ↦
      (by decide : (2 : ℤ) ≠ 0)
        ((IsLocalization.to_map_eq_zero_iff R₂ p2.primeCompl_le_nonZeroDivisors).mp ht0)
    have hsmul : t • (1 : M₂) = 0 := by
      change Ideal.Quotient.mk 𝔪 t * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr ht_mem]
    exact one_ne_zero ((smul_eq_zero.mp hsmul).resolve_left ht_ne)
  exact ⟨inferInstance, hnt,
    mt (Module.projective_iff_free_of_isLocalRing (R := R₂) (P := M₂)).mp hnot_free, hnot_free⟩

end Sharpness

end Module.Projective

end
