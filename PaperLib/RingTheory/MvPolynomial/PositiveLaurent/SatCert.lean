module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.InitialFan
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement

import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# `z`-Homogeneous Saturation Ideals, `e₀`-Shifted Weights, and Finite Buchberger Certificates

This module provides the `Fin (k + 1 + n)` polynomial machinery, Rabinowitsch saturation ideal
`e0SatIdeal`, `e₀`-shifted real weight vectors `e0ShiftWeight`, affine difference hyperplanes
`diffHyperplane`, and finite list-based Buchberger Gröbner basis certificates (`IsZeroRemList`,
`IsGBCert`) needed for the finite rational Gröbner-fan certificate in `InitialCert`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonomialOrder Matrix

attribute [local instance] MvPolynomial.weightedGradedAlgebra

namespace PaperLib

/-! ### 1. `Fin (k + 1 + n)` Variable Helpers, `z`-Grading, and `x₀ ↦ 1` Evaluation -/

section FinVarHelpers

variable {R S : Type*}

/-- Weight assigning `0` to the `k + 1` polynomial variables and `1` to the `n` module variables
in `Fin (k + 1 + n)`. -/
def zWeightFin (k n : ℕ) (idx : Fin (k + 1 + n)) : ℕ :=
  if idx.val < k + 1 then 0 else 1

/-- Total `z`-degree of an exponent vector on `Fin (k + 1 + n)`. -/
noncomputable def zDegFin (k n : ℕ) (α : Fin (k + 1 + n) →₀ ℕ) : ℕ :=
  Finsupp.weight (zWeightFin k n) α

theorem zDegFin_def (k n : ℕ) (α : Fin (k + 1 + n) →₀ ℕ) :
    zDegFin k n α = Finsupp.weight (zWeightFin k n) α := by
  rfl

theorem zDegFin_eq_sum (k n : ℕ) (α : Fin (k + 1 + n) →₀ ℕ) :
    zDegFin k n α = ∑ i : Fin n, α (Fin.natAdd (k + 1) i) := by
  unfold zDegFin
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_add]
  simp only [smul_eq_mul]
  have h1 : ∑ j : Fin (k + 1), α (Fin.castAdd n j) * zWeightFin k n (Fin.castAdd n j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [zWeightFin, j.isLt]
  have h2 : ∑ i : Fin n, α (Fin.natAdd (k + 1) i) * zWeightFin k n (Fin.natAdd (k + 1) i) =
      ∑ i : Fin n, α (Fin.natAdd (k + 1) i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hnot : ¬ (k + 1 + i.val < k + 1) := by omega
      simp [zWeightFin, hnot]
  rw [h1, zero_add, h2]

@[simp]
theorem zDegFin_add (k n : ℕ) (α β : Fin (k + 1 + n) →₀ ℕ) :
    zDegFin k n (α + β) = zDegFin k n α + zDegFin k n β := by
  simp only [zDegFin, map_add]

@[simp]
theorem zDegFin_mapDomain_castAdd (k n : ℕ) (m : Fin (k + 1) →₀ ℕ) :
    zDegFin k n (Finsupp.mapDomain (Fin.castAdd n) m) = 0 := by
  rw [zDegFin_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact Finsupp.mapDomain_of_notMem_range m _ fun ⟨j, hj⟩ ↦ by
    have := congr_arg Fin.val hj; simp at this; omega

/-- Embed an `n`-tuple of `(k + 1)`-variable polynomials as a `z`-linear polynomial in
`Fin (k + 1 + n)`. -/
noncomputable def toZLinearFin [CommSemiring R] {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin (k + 1)) R) : MvPolynomial (Fin (k + 1 + n)) R :=
  ∑ i : Fin n, MvPolynomial.rename (Fin.castAdd n) (f i) * MvPolynomial.X (Fin.natAdd (k + 1) i)

/-- Extract an `n`-tuple of `(k + 1)`-variable polynomials from the `z`-linear part of a polynomial
in `Fin (k + 1 + n)`. -/
noncomputable def fromZLinearFin [CommSemiring R] {k n : ℕ}
    (P : MvPolynomial (Fin (k + 1 + n)) R) : Fin n → MvPolynomial (Fin (k + 1)) R :=
  fun i ↦ ∑ α ∈ P.support,
    if α (Fin.natAdd (k + 1) i) = 1 ∧ zDegFin k n α = 1 then
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) (P.coeff α)
    else 0

theorem map_toZLinearFin [CommSemiring R] [CommSemiring S] (φ : R →+* S) {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin (k + 1)) R) :
    MvPolynomial.map φ (toZLinearFin f) =
      toZLinearFin (fun i ↦ MvPolynomial.map φ (f i)) := by
  simp only [toZLinearFin, map_sum, map_mul, MvPolynomial.map_rename, MvPolynomial.map_X]

theorem map_fromZLinearFin [CommSemiring R] [CommSemiring S] (φ : R →+* S) {k n : ℕ}
    (P : MvPolynomial (Fin (k + 1 + n)) R) (i : Fin n) :
    MvPolynomial.map φ (fromZLinearFin P i) = fromZLinearFin (MvPolynomial.map φ P) i := by
  classical
  simp only [fromZLinearFin, map_sum]
  symm
  refine (Finset.sum_subset (MvPolynomial.support_map_subset φ P) fun α _ hnot ↦ ?_).trans ?_
  · rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs
    · rw [MvPolynomial.map_monomial, MvPolynomial.coeff_map]
    · simp

theorem toZLinearFin_add [CommSemiring R] {k n : ℕ}
    (f g : Fin n → MvPolynomial (Fin (k + 1)) R) :
    toZLinearFin (f + g) = toZLinearFin f + toZLinearFin g := by
  simp only [toZLinearFin, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem toZLinearFin_smul [CommSemiring R] {k n : ℕ}
    (p : MvPolynomial (Fin (k + 1)) R) (f : Fin n → MvPolynomial (Fin (k + 1)) R) :
    toZLinearFin (p • f) = MvPolynomial.rename (Fin.castAdd n) p * toZLinearFin f := by
  simp only [toZLinearFin, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem coeff_toZLinearFin [CommSemiring R] {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin (k + 1)) R) (i : Fin n) (m : Fin (k + 1) →₀ ℕ) :
    (toZLinearFin f).coeff
        (Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1) =
      (f i).coeff m := by
  classical
  simp only [toZLinearFin, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.coeff_mul_X']
    have hsub : Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1 -
        Finsupp.single (Fin.natAdd (k + 1) i) 1 = Finsupp.mapDomain (Fin.castAdd n) m :=
      add_tsub_cancel_right _ _
    have hmem : Fin.natAdd (k + 1) i ∈
        (Finsupp.mapDomain (Fin.castAdd n) m +
          Finsupp.single (Fin.natAdd (k + 1) i) 1).support := by
      rw [Finsupp.mem_support_iff]
      simp
    simp only [hmem, ↓reduceIte, hsub]
    exact MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective (k + 1) n) _ _
  · intro i' _ hne
    rw [MvPolynomial.coeff_mul_X']
    have h0 : Finsupp.mapDomain (Fin.castAdd n) m (Fin.natAdd (k + 1) i') = 0 :=
      Finsupp.mapDomain_of_notMem_range m _ fun ⟨j, hj⟩ ↦ by
        have := congr_arg Fin.val hj; simp at this; omega
    have hnot : Fin.natAdd (k + 1) i' ∉
        (Finsupp.mapDomain (Fin.castAdd n) m +
          Finsupp.single (Fin.natAdd (k + 1) i) 1).support := by
      rw [Finsupp.mem_support_iff, not_not]
      simp [h0, hne.symm]
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

private lemma zDegFin_eq_one_decomposition {k n : ℕ} {α : Fin (k + 1 + n) →₀ ℕ}
    (h1 : zDegFin k n α = 1) :
    ∃! i : Fin n, α (Fin.natAdd (k + 1) i) = 1 ∧
      α = Finsupp.mapDomain (Fin.castAdd n)
          (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) +
        Finsupp.single (Fin.natAdd (k + 1) i) 1 := by
  have hex : ∃ i : Fin n, α (Fin.natAdd (k + 1) i) ≠ 0 := by
    by_contra hall; push Not at hall
    rw [zDegFin_eq_sum, Finset.sum_eq_zero fun i _ ↦ hall i] at h1
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_eq : α (Fin.natAdd (k + 1) i₀) = 1 := by
    have hle := Finset.single_le_sum (f := fun i : Fin n ↦ α (Fin.natAdd (k + 1) i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    rw [zDegFin_eq_sum] at h1
    omega
  have hother : ∀ i' : Fin n, i' ≠ i₀ → α (Fin.natAdd (k + 1) i') = 0 := by
    intro i' hne
    have hpair : α (Fin.natAdd (k + 1) i₀) + α (Fin.natAdd (k + 1) i') ≤ zDegFin k n α := by
      rw [zDegFin_eq_sum]
      have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : Fin n ↦ α (Fin.natAdd (k + 1) i))
        (Finset.subset_univ ({i₀, i'} : Finset (Fin n))) fun _ _ _ ↦ Nat.zero_le _
      rwa [Finset.sum_pair hne.symm] at hle2
    omega
  refine ⟨i₀, ⟨hi₀_eq, ?_⟩, ?_⟩
  · ext idx
    by_cases hlt : idx.val < k + 1
    · let j : Fin (k + 1) := ⟨idx.val, hlt⟩
      have hidx : idx = Fin.castAdd n j := Fin.ext rfl
      rw [hidx, add_apply,
        Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (k + 1) n)]
      have hne : Fin.natAdd (k + 1) i₀ ≠ Fin.castAdd n j := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      simp [hne]
    · let i' : Fin n := ⟨idx.val - (k + 1), by omega⟩
      have hidx : idx = Fin.natAdd (k + 1) i' := Fin.ext (by simp [i']; omega)
      rw [hidx, add_apply]
      have h0 : Finsupp.mapDomain (Fin.castAdd n)
          (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j))
          (Fin.natAdd (k + 1) i') = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ ↦ by
          have := congr_arg Fin.val hj; simp at this; omega
      rw [h0, zero_add, Finsupp.single_apply]
      by_cases heq : i' = i₀
      · rw [heq]; simp [hi₀_eq]
      · simp [heq, hother i' heq]
  · rintro i' ⟨hi', _⟩
    by_contra hne
    have := hother i' hne
    omega

theorem isWeightedHomogeneous_rename_castAdd [CommSemiring R] {k n : ℕ}
    (p : MvPolynomial (Fin (k + 1)) R) :
    MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
      (MvPolynomial.rename (Fin.castAdd n) p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.rename_C]
    exact MvPolynomial.isWeightedHomogeneous_C _ r
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.rename_X]
    have hX : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
        (MvPolynomial.X (Fin.castAdd n j) : MvPolynomial (Fin (k + 1 + n)) R) 0 := by
      have hw : zWeightFin k n (Fin.castAdd n j) = 0 := by simp [zWeightFin, j.isLt]
      rw [← hw]
      exact MvPolynomial.isWeightedHomogeneous_X R (zWeightFin k n) _
    simpa using hp.mul hX

theorem isWeightedHomogeneous_toZLinearFin [CommSemiring R] {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin (k + 1)) R) :
    MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) (toZLinearFin f) 1 := by
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have h1 := isWeightedHomogeneous_rename_castAdd (n := n) (f i)
  have hX : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
      (MvPolynomial.X (Fin.natAdd (k + 1) i) : MvPolynomial (Fin (k + 1 + n)) R) 1 := by
    have hw : zWeightFin k n (Fin.natAdd (k + 1) i) = 1 := by
      have hnot : ¬ (k + 1 + i.val < k + 1) := by omega
      simp [zWeightFin, hnot]
    convert MvPolynomial.isWeightedHomogeneous_X R (zWeightFin k n) (Fin.natAdd (k + 1) i)
    exact hw.symm
  simpa using h1.mul hX

theorem coeff_fromZLinearFin [CommSemiring R] {k n : ℕ}
    (P : MvPolynomial (Fin (k + 1 + n)) R) (i : Fin n) (m : Fin (k + 1) →₀ ℕ) :
    (fromZLinearFin P i).coeff m =
      P.coeff (Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1) := by
  classical
  let α₀ := Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1
  have hα₀_z1 : α₀ (Fin.natAdd (k + 1) i) = 1 ∧ zDegFin k n α₀ = 1 := by
    have h0 : Finsupp.mapDomain (Fin.castAdd n) m (Fin.natAdd (k + 1) i) = 0 :=
      Finsupp.mapDomain_of_notMem_range m _ fun ⟨j, hj⟩ ↦ by
        have := congr_arg Fin.val hj; simp at this; omega
    refine ⟨by simp [α₀, h0], ?_⟩
    rw [zDegFin_add, zDegFin_mapDomain_castAdd, zero_add, zDegFin_eq_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      have : Fin.natAdd (k + 1) i ≠ Fin.natAdd (k + 1) i' :=
        fun h ↦ hne (Fin.natAdd_inj _ |>.mp h).symm
      simp [this]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hα₀_x :
      (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α₀ (Fin.castAdd n j)) = m := by
    ext j
    have hne : Fin.castAdd n j ≠ Fin.natAdd (k + 1) i := fun h ↦ by
      have := congr_arg Fin.val h; simp at this; omega
    simp only [Finsupp.coe_equivFunOnFinite_symm, α₀, add_apply,
      Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (k + 1) n),
      Finsupp.single_apply, hne, ↓reduceIte, add_zero]
  simp only [fromZLinearFin, MvPolynomial.coeff_sum]
  by_cases hmem : α₀ ∈ P.support
  · rw [Finset.sum_eq_single α₀]
    · simp only [hα₀_z1, and_self, ↓reduceIte, MvPolynomial.coeff_monomial, hα₀_x]; rfl
    · intro α _ hne
      split_ifs with hcond
      · rw [MvPolynomial.coeff_monomial]
        have hneq : (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) ≠
            m := by
          intro heq
          obtain ⟨i', ⟨hi', hrec⟩, _⟩ := zDegFin_eq_one_decomposition hcond.2
          have hii' : i' = i := by
            by_contra hne'
            have hpair :
                α (Fin.natAdd (k + 1) i') + α (Fin.natAdd (k + 1) i) ≤ zDegFin k n α := by
              rw [zDegFin_eq_sum]
              have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun r : Fin n ↦ α (Fin.natAdd (k + 1) r))
                (Finset.subset_univ ({i', i} : Finset (Fin n))) fun _ _ _ ↦ Nat.zero_le _
              rwa [Finset.sum_pair hne'] at hle2
            omega
          exact hne (by rw [hrec, heq, hii'])
        simp [hneq.symm]
      · simp
    · intro hnot; exact (hnot hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    split_ifs with hcond
    · rw [MvPolynomial.coeff_monomial]
      have hneq : (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) ≠
          m := by
        intro heq
        obtain ⟨i', ⟨hi', hrec⟩, _⟩ := zDegFin_eq_one_decomposition hcond.2
        have hii' : i' = i := by
          by_contra hne'
          have hpair :
              α (Fin.natAdd (k + 1) i') + α (Fin.natAdd (k + 1) i) ≤ zDegFin k n α := by
            rw [zDegFin_eq_sum]
            have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun r : Fin n ↦ α (Fin.natAdd (k + 1) r))
              (Finset.subset_univ ({i', i} : Finset (Fin n))) fun _ _ _ ↦ Nat.zero_le _
            rwa [Finset.sum_pair hne'] at hle2
          omega
        have hα_eq : α = α₀ := by rw [hrec, heq, hii']
        exact hmem (hα_eq ▸ hα)
      simp [hneq.symm]
    · simp

theorem fromZLinearFin_toZLinearFin [CommSemiring R] {k n : ℕ}
    (f : Fin n → MvPolynomial (Fin (k + 1)) R) :
    fromZLinearFin (toZLinearFin f) = f := by
  funext i; ext m
  rw [coeff_fromZLinearFin, coeff_toZLinearFin]

theorem toZLinearFin_fromZLinearFin [CommSemiring R] {k n : ℕ}
    {P : MvPolynomial (Fin (k + 1 + n)) R}
    (hP : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) P 1) :
    toZLinearFin (fromZLinearFin P) = P := by
  ext α
  by_cases h1 : zDegFin k n α = 1
  · obtain ⟨i, ⟨_, hrec⟩, _⟩ := zDegFin_eq_one_decomposition h1
    conv_lhs => rw [hrec]
    rw [coeff_toZLinearFin, coeff_fromZLinearFin, ← hrec]
  · have hP0 : P.coeff α = 0 := by
      by_contra hne
      exact h1 (hP hne)
    rw [hP0]
    by_contra hne
    exact h1 (isWeightedHomogeneous_toZLinearFin (fromZLinearFin P) hne)

theorem exists_rename_castAdd_of_zDegFin_zero [CommSemiring R] {k n : ℕ}
    {Q : MvPolynomial (Fin (k + 1 + n)) R}
    (hQ : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) Q 0) :
    ∃ q : MvPolynomial (Fin (k + 1)) R, MvPolynomial.rename (Fin.castAdd n) q = Q := by
  classical
  refine ⟨∑ α ∈ Q.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j))
      (Q.coeff α), ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine congr_arg (fun d ↦ MvPolynomial.monomial d (Q.coeff α)) ?_
  have hz0 : zDegFin k n α = 0 := hQ (MvPolynomial.mem_support_iff.mp hα)
  rw [zDegFin_eq_sum] at hz0
  ext idx
  by_cases hlt : idx.val < k + 1
  · let j : Fin (k + 1) := ⟨idx.val, hlt⟩
    have hidx : idx = Fin.castAdd n j := Fin.ext rfl
    rw [hidx, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (k + 1) n)]
    simp
  · let i : Fin n := ⟨idx.val - (k + 1), by omega⟩
    have hidx : idx = Fin.natAdd (k + 1) i := Fin.ext (by simp [i]; omega)
    rw [hidx]
    have h0 : Finsupp.mapDomain (Fin.castAdd n)
        (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j))
        (Fin.natAdd (k + 1) i) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ ↦ by
        have := congr_arg Fin.val hj; simp at this; omega
    have hαi : α (Fin.natAdd (k + 1) i) = 0 := by
      have hle := Finset.single_le_sum (f := fun r : Fin n ↦ α (Fin.natAdd (k + 1) r))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [h0, hαi]

/-- Evaluate `x₀ ↦ 1` on a `(k + 1)`-variable polynomial, giving a `k`-variable polynomial. -/
noncomputable def evalX0OnePoly [CommSemiring R] {k : ℕ}
    (p : MvPolynomial (Fin (k + 1)) R) : MvPolynomial (Fin k) R :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin k) R) MvPolynomial.X) p

theorem evalX0OnePoly_zero [CommSemiring R] {k : ℕ} :
    evalX0OnePoly (0 : MvPolynomial (Fin (k + 1)) R) = 0 :=
  map_zero _

theorem evalX0OnePoly_add [CommSemiring R] {k : ℕ} (p q : MvPolynomial (Fin (k + 1)) R) :
    evalX0OnePoly (p + q) = evalX0OnePoly p + evalX0OnePoly q :=
  map_add _ p q

theorem evalX0OnePoly_monomial [CommSemiring R] {k : ℕ} (m : Fin (k + 1) →₀ ℕ) (c : R) :
    evalX0OnePoly (MvPolynomial.monomial m c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m j.succ) c := by
  simp only [evalX0OnePoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ, Fin.cases_zero, one_pow, one_mul]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp

theorem map_evalX0OnePoly [CommSemiring R] [CommSemiring S] (φ : R →+* S) {k : ℕ}
    (p : MvPolynomial (Fin (k + 1)) R) :
    MvPolynomial.map φ (evalX0OnePoly p) = evalX0OnePoly (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [evalX0OnePoly]
  | add p q hp hq => simp only [evalX0OnePoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [evalX0OnePoly, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X] at hp ⊢
    rw [hp]
    cases j using Fin.cases with
    | zero => simp
    | succ j' => simp

theorem polyToLaurent_evalX0OnePoly {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) :
    polyToLaurent k (evalX0OnePoly p) = evalX0OneRingHom k (polyToLaurent (k + 1) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [evalX0OnePoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [show (MvPolynomial.C r : MvPolynomial (Fin k) ℝ) = MvPolynomial.monomial 0 r from rfl,
      show (MvPolynomial.C r : MvPolynomial (Fin (k + 1)) ℝ) = MvPolynomial.monomial 0 r from rfl,
      polyToLaurent_monomial, polyToLaurent_monomial, evalX0OneRingHom_single, map_zero, map_zero,
      map_zero]
  | add p q hp hq => simp only [evalX0OnePoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [evalX0OnePoly, map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    congr 1
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, map_one]
      rw [show (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl]
      rw [polyToLaurent_monomial, evalX0OneRingHom_single]
      have h0 : dropFirstExp k (natToIntExp (k + 1) (Finsupp.single 0 1)) = 0 := by
        ext j'; simp [dropFirstExp_apply, natToIntExp_apply]
      rw [h0]; rfl
    | succ j' =>
      simp only [Fin.cases_succ]
      rw [show (MvPolynomial.X j' : MvPolynomial (Fin k) ℝ) =
        MvPolynomial.monomial (Finsupp.single j' 1) 1 from rfl]
      rw [show (MvPolynomial.X j'.succ : MvPolynomial (Fin (k + 1)) ℝ) =
        MvPolynomial.monomial (Finsupp.single j'.succ 1) 1 from rfl]
      rw [polyToLaurent_monomial, polyToLaurent_monomial, evalX0OneRingHom_single]
      congr 1
      ext i
      simp [dropFirstExp_apply, natToIntExp_apply, Finsupp.single_apply]

end FinVarHelpers

/-! ### 2. Saturation Ideal and `e₀`-Shifted Weights -/

section SaturationAndWeight

/-- Product of all `k + 1` polynomial variables `∏ j, x_j` inside `Fin (k + 1 + n)`. -/
noncomputable def e0PolyProd (k n : ℕ) {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin (k + 1 + n)) R :=
  ∏ j : Fin (k + 1), MvPolynomial.X (Fin.castAdd n j)

/-- Rabinowitsch saturation polynomial `(∏ j, x_j) * t_sat - 1` in `Fin (k + 1 + n + 1)`. -/
noncomputable def e0SatElimPoly (k n : ℕ) {R : Type*} [CommRing R] :
    MvPolynomial (Fin (k + 1 + n + 1)) R :=
  MvPolynomial.rename Fin.succ (e0PolyProd k n) * MvPolynomial.X 0 - 1

theorem e0SatElimPoly_eq_sub (k n : ℕ) {R : Type*} [CommRing R] :
    e0SatElimPoly k n (R := R) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun idx : Fin (k + 1 + n + 1) ↦
          if idx.val < k + 2 then 1 else 0) 1 -
      MvPolynomial.monomial 0 1 := by
  simp only [e0SatElimPoly, e0PolyProd, map_prod, MvPolynomial.rename_X,
    MvPolynomial.monomial_zero', map_one]
  congr 1
  symm
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_succ]
  have h0 : (Finsupp.equivFunOnFinite.symm fun idx : Fin (k + 1 + n + 1) ↦
      if idx.val < k + 2 then 1 else 0) 0 = 1 := by simp
  rw [h0, pow_one, mul_comm (MvPolynomial.X 0)]
  congr 1
  rw [Fin.prod_univ_add]
  have h1 : ∏ j : Fin (k + 1),
      (MvPolynomial.X (Fin.castAdd n j).succ : MvPolynomial (Fin (k + 1 + n + 1)) R) ^
        ((Finsupp.equivFunOnFinite.symm fun idx : Fin (k + 1 + n + 1) ↦
          if idx.val < k + 2 then 1 else 0) (Fin.castAdd n j).succ) =
      ∏ j : Fin (k + 1), MvPolynomial.X (Fin.castAdd n j).succ :=
    Finset.prod_congr rfl fun j _ ↦ by
      simp; omega
  have h2 : ∏ i : Fin n,
      (MvPolynomial.X (Fin.natAdd (k + 1) i).succ : MvPolynomial (Fin (k + 1 + n + 1)) R) ^
        ((Finsupp.equivFunOnFinite.symm fun idx : Fin (k + 1 + n + 1) ↦
          if idx.val < k + 2 then 1 else 0) (Fin.natAdd (k + 1) i).succ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      simp; omega
  rw [h1, h2, mul_one]

/-- Generators of the Rabinowitsch elimination ideal in `Fin (k + 1 + n + 1)`. -/
noncomputable def e0SatElimGens {k n : ℕ} {R : Type*} [CommRing R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R)) :
    List (MvPolynomial (Fin (k + 1 + n + 1)) R) :=
  (G.map fun g ↦ MvPolynomial.rename Fin.succ (toZLinearFin g)) ++ [e0SatElimPoly k n]

/-- Saturation of the `z`-linear ideal generated by `G` with respect to `∏ j, x_j`. -/
noncomputable def e0SatIdeal {k n : ℕ} {R : Type*} [CommRing R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R)) :
    Ideal (MvPolynomial (Fin (k + 1 + n)) R) :=
  (Ideal.span (Set.range fun r : Fin G.length ↦
      MvPolynomial.rename Fin.succ (toZLinearFin (G.get r))) ⊔
    Ideal.span {e0SatElimPoly k n}).comap
      (MvPolynomial.rename (R := R) (σ := Fin (k + 1 + n)) Fin.succ)

theorem map_e0SatElimPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k n : ℕ) :
    MvPolynomial.map φ (e0SatElimPoly k n (R := R)) = e0SatElimPoly k n (R := S) := by
  simp [e0SatElimPoly, e0PolyProd, map_prod]

theorem e0SatElimGens_def {k n : ℕ} {R : Type*} [CommRing R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R)) :
    e0SatElimGens G =
      (G.map fun g ↦ MvPolynomial.rename Fin.succ (toZLinearFin g)) ++ [e0SatElimPoly k n] := by
  rfl

theorem e0SatIdeal_def {k n : ℕ} {R : Type*} [CommRing R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R)) :
    e0SatIdeal G =
      (Ideal.span (Set.range fun r : Fin G.length ↦
          MvPolynomial.rename Fin.succ (toZLinearFin (G.get r))) ⊔
        Ideal.span {e0SatElimPoly k n}).comap
          (MvPolynomial.rename (R := R) (σ := Fin (k + 1 + n)) Fin.succ) := by
  rfl

private def optionFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun o := Option.casesOn o 0 Fin.succ
  invFun := Fin.cases none some
  left_inv o := by cases o <;> rfl
  right_inv i := by cases i using Fin.cases <;> rfl

theorem mem_e0SatIdeal_iff {k n : ℕ} {R : Type*} [CommRing R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R))
    (P : MvPolynomial (Fin (k + 1 + n)) R) :
    P ∈ e0SatIdeal G ↔
      ∃ N : ℕ, (e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N * P ∈
        Ideal.span (Set.range fun r : Fin G.length ↦ toZLinearFin (G.get r)) := by
  let I₀ : Ideal (MvPolynomial (Fin (k + 1 + n)) R) :=
    Ideal.span (Set.range fun r : Fin G.length ↦ toZLinearFin (G.get r))
  let eEq := MvPolynomial.renameEquiv R (optionFinEquiv (k + 1 + n))
  let e : MvPolynomial (Option (Fin (k + 1 + n))) R →ₐ[R]
      MvPolynomial (Fin (k + 1 + n + 1)) R := eEq.toAlgHom
  have hcomp : e.comp (MvPolynomial.rename (R := R) some) =
      MvPolynomial.rename (R := R) (σ := Fin (k + 1 + n)) Fin.succ := by
    ext j; simp [e, eEq, optionFinEquiv]
  let J₀ : Ideal (MvPolynomial (Option (Fin (k + 1 + n))) R) :=
    I₀.map (MvPolynomial.rename (R := R) (σ := Fin (k + 1 + n)) some) ⊔
      Ideal.span {MvPolynomial.rename some (e0PolyProd k n) * MvPolynomial.X none - 1}
  let J₁ : Ideal (MvPolynomial (Fin (k + 1 + n + 1)) R) :=
    Ideal.span (Set.range fun r : Fin G.length ↦
      MvPolynomial.rename Fin.succ (toZLinearFin (G.get r))) ⊔
    Ideal.span {e0SatElimPoly k n}
  have hmapI : J₀.map e = J₁ := by
    dsimp only [J₀, J₁]
    rw [Ideal.map_sup, Ideal.map_mapₐ, hcomp, Ideal.map_span, Ideal.map_span]
    congr 1
    · congr 1
      ext x
      simp [Set.mem_image, Set.mem_range]
    · congr 1
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, e0SatElimPoly,
        map_sub, map_mul, map_one]
      have h1 : (RingHomClass.toRingHom e) (MvPolynomial.rename (R := R) some (e0PolyProd k n)) =
          MvPolynomial.rename Fin.succ (e0PolyProd k n) :=
        AlgHom.congr_fun hcomp (e0PolyProd k n)
      have h2 : (RingHomClass.toRingHom e) (MvPolynomial.X none) =
          (MvPolynomial.X 0 : MvPolynomial _ R) := by
        change e (MvPolynomial.X none) = _
        simp [e, eEq, optionFinEquiv]
      rw [h1, h2]
      exact eq_comm
  rw [← Ideal.mem_comap_rename_some_map_rename_some_sup_span_iff (I := I₀)
    (f := e0PolyProd k n)]
  change P ∈ J₁.comap (MvPolynomial.rename (R := R) (σ := Fin (k + 1 + n)) Fin.succ) ↔
    P ∈ J₀.comap (MvPolynomial.rename (R := R) (σ := Fin (k + 1 + n)) some)
  rw [← hmapI, ← hcomp, ← Ideal.comap_comapₐ,
    Ideal.comap_map_of_bijective (RingHomClass.toRingHom e) eEq.bijective]

theorem e0SatElimGens_span_eq {k n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R)) :
    Ideal.span ((e0SatElimGens G).toFinset : Set (MvPolynomial (Fin (k + 1 + n + 1)) R)) =
      Ideal.span (Set.range fun r : Fin G.length ↦
        MvPolynomial.rename Fin.succ (toZLinearFin (G.get r))) ⊔
      Ideal.span {e0SatElimPoly k n} := by
  rw [← Ideal.span_union]
  congr 1
  ext x
  simp only [e0SatElimGens, List.toFinset_append, Finset.coe_union, Set.mem_union,
    Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_singleton, Set.mem_range,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨g, hg, rfl⟩ | rfl)
    · obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hg
      exact Or.inl ⟨r, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨r, rfl⟩ | rfl)
    · exact Or.inl ⟨G.get r, List.get_mem _ _, rfl⟩
    · exact Or.inr rfl

theorem isWeightedHomogeneous_e0PolyProd (k n : ℕ) {R : Type*} [CommSemiring R] :
    MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) (e0PolyProd k n : MvPolynomial _ R) 0 := by
  have hprod : (e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) =
      MvPolynomial.rename (Fin.castAdd n) (∏ j : Fin (k + 1), MvPolynomial.X j) := by
    simp [e0PolyProd, map_prod]
  rw [hprod]
  exact isWeightedHomogeneous_rename_castAdd _

theorem e0SatIdeal_isHomogeneous {k n : ℕ} {R : Type*} [CommRing R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R)) :
    (e0SatIdeal G).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule R (zWeightFin k n)) := by
  let I₀ : Ideal (MvPolynomial (Fin (k + 1 + n)) R) :=
    Ideal.span (Set.range fun r : Fin G.length ↦ toZLinearFin (G.get r))
  have hI₀ :
      I₀.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule R (zWeightFin k n)) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨1, isWeightedHomogeneous_toZLinearFin (G.get r)⟩
  have hcomp_mem : ∀ P ∈ e0SatIdeal G, ∀ d : ℕ,
      MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) d P ∈ e0SatIdeal G := by
    intro P hP d
    rw [mem_e0SatIdeal_iff] at hP ⊢
    obtain ⟨N, hN⟩ := hP
    refine ⟨N, ?_⟩
    have hcomp : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) d
        ((e0PolyProd k n) ^ N * P) ∈ I₀ :=
      MvPolynomial.weightedHomogeneousComponent_mem_of_mem R (zWeightFin k n) hI₀ hN d
    have hf0 : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
        ((e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N) 0 := by
      simpa using (isWeightedHomogeneous_e0PolyProd k n (R := R)).pow N
    have heq : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) d
        ((e0PolyProd k n) ^ N * P) =
        (e0PolyProd k n) ^ N * MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) d P := by
      ext α
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul]
      split_ifs with hd
      · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hsum : xy.1 + xy.2 = α := Finset.mem_antidiagonal.mp hxy
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        by_cases h1 : ((e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N).coeff xy.1 = 0
        · simp only [h1, zero_mul]
        · have hw1 : Finsupp.weight (zWeightFin k n) xy.1 = 0 := hf0 h1
          have hw2 : Finsupp.weight (zWeightFin k n) xy.2 = d := by
            have := congr_arg (Finsupp.weight (zWeightFin k n)) hsum
            rw [map_add, hw1, zero_add] at this
            omega
          simp only [hw2, ↓reduceIte]
      · symm
        refine Finset.sum_eq_zero fun xy hxy ↦ ?_
        have hsum : xy.1 + xy.2 = α := Finset.mem_antidiagonal.mp hxy
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        by_cases h1 : ((e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N).coeff xy.1 = 0
        · simp only [h1, zero_mul]
        · have hw1 : Finsupp.weight (zWeightFin k n) xy.1 = 0 := hf0 h1
          have hne : Finsupp.weight (zWeightFin k n) xy.2 ≠ d := by
            intro heq2
            apply hd
            rw [← hsum, map_add, hw1, zero_add, heq2]
          simp only [hne, ↓reduceIte, mul_zero]
    rwa [← heq]
  let S : Set (MvPolynomial (Fin (k + 1 + n)) R) :=
    { Q | Q ∈ e0SatIdeal G ∧ ∃ d : ℕ, MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) Q d }
  have hspan_eq : e0SatIdeal G = Ideal.span S := by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun Q hQ ↦ hQ.1)
    intro P hP
    rw [← MvPolynomial.sum_weightedHomogeneousComponent (zWeightFin k n) P]
    rw [finsum_eq_sum _ (MvPolynomial.weightedHomogeneousComponent_finsupp P)]
    refine Ideal.sum_mem _ fun d _ ↦ Ideal.subset_span ?_
    exact ⟨hcomp_mem P hP d, d, MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d P⟩
  rw [hspan_eq]
  exact Ideal.homogeneous_span _ _ fun Q hQ ↦ hQ.2

theorem zDegFin_pos_of_mem_e0SatIdeal {k n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) R))
    {P : MvPolynomial (Fin (k + 1 + n)) R} (hP : P ∈ e0SatIdeal G)
    {α : Fin (k + 1 + n) →₀ ℕ} (hα : α ∈ P.support) : 1 ≤ zDegFin k n α := by
  let I₀ : Ideal (MvPolynomial (Fin (k + 1 + n)) R) :=
    Ideal.span (Set.range fun r : Fin G.length ↦ toZLinearFin (G.get r))
  have hI₀_ge : ∀ Q ∈ I₀, ∀ β ∈ Q.support, 1 ≤ zDegFin k n β := by
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨r, rfl⟩ β hβ
      have h1 : zDegFin k n β = 1 :=
        isWeightedHomogeneous_toZLinearFin (G.get r) (MvPolynomial.mem_support_iff.mp hβ)
      omega
    · intro β hβ; simp at hβ
    · intro Q₁ Q₂ _ _ ih₁ ih₂ β hβ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
      · exact ih₁ β h
      · exact ih₂ β h
    · intro A Q _ ihQ β hβ
      rw [smul_eq_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
      obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      have hsum : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
      have hQne : Q.coeff xy.2 ≠ 0 := right_ne_zero_of_mul hne
      have hge := ihQ xy.2 (MvPolynomial.mem_support_iff.mpr hQne)
      rw [← hsum, zDegFin_add]
      omega
  by_contra hlt
  have hz0 : zDegFin k n α = 0 := by omega
  have hP0_mem : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0 P ∈ e0SatIdeal G :=
    MvPolynomial.weightedHomogeneousComponent_mem_of_mem R (zWeightFin k n)
      (e0SatIdeal_isHomogeneous G) hP 0
  have hP0_ne : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0 P ≠ 0 := by
    intro h0
    have := congr_arg (fun q ↦ q.coeff α) h0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent,
      AddMonoidAlgebra.coeff_zero, zero_apply] at this
    change (if zDegFin k n α = 0 then P.coeff α else 0) = 0 at this
    simp only [hz0, ↓reduceIte] at this
    exact MvPolynomial.mem_support_iff.mp hα this
  obtain ⟨N, hN⟩ := (mem_e0SatIdeal_iff G _).mp hP0_mem
  have hf_ne : (e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N ≠ 0 := by
    refine pow_ne_zero N ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ MvPolynomial.X_ne_zero _
  have hmul_ne : (e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N *
      MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0 P ≠ 0 :=
    mul_ne_zero hf_ne hP0_ne
  obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hmul_ne
  have hge := hI₀_ge _ hN β hβ
  have hf0 : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
      ((e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N) 0 := by
    simpa using (isWeightedHomogeneous_e0PolyProd k n (R := R)).pow N
  have hmul0 : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
      ((e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) R) ^ N *
        MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0 P) 0 := by
    simpa using hf0.mul (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 0 P)
  have hβ0 : zDegFin k n β = 0 := hmul0 (MvPolynomial.mem_support_iff.mp hβ)
  omega

theorem polyToLaurent_eq_toLaurentHom {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    polyToLaurent k p = MvPolynomial.toLaurentHom p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial m r =>
    rw [polyToLaurent_monomial, MvPolynomial.toLaurentHom_monomial]
    refine congr_arg (fun d ↦ AddMonoidAlgebra.single d r) ?_
    ext j; simp [natToIntExp_apply]

theorem mem_e0SatIdeal_real_iff_laurent {k n : ℕ}
    (G : List (Fin n → MvPolynomial (Fin (k + 1)) ℝ))
    (f : Fin n → MvPolynomial (Fin (k + 1)) ℝ) :
    toZLinearFin f ∈ e0SatIdeal G ↔
      polyToLaurentTuple f ∈ AddMonoidAlgebra.laurentSpanOfList G := by
  let xprod : MvPolynomial (Fin (k + 1)) ℝ := ∏ j : Fin (k + 1), MvPolynomial.X j
  have hxprod_unit : ∀ N : ℕ, ∃ u : AddMonoidAlgebra ℝ (Fin (k + 1) →₀ ℤ),
      u * polyToLaurent (k + 1) (xprod ^ N) = 1 := by
    intro N
    have hpow : xprod ^ N = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun _ : Fin (k + 1) ↦ N) (1 : ℝ) := by
      have h1 : xprod = MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun _ : Fin (k + 1) ↦ (1 : ℕ)) (1 : ℝ) := by
        simp only [xprod]
        have : ∀ s : Finset (Fin (k + 1)),
            (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin (k + 1)) ℝ)) =
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦
                if j ∈ s then 1 else 0) 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin (k + 1) ↦ (0 : ℕ)) = 0 := by
              ext j; simp
            simp [h0]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, ih,
              show (MvPolynomial.X a : MvPolynomial (Fin (k + 1)) ℝ) =
                MvPolynomial.monomial (Finsupp.single a 1) 1 from rfl,
              MvPolynomial.monomial_mul_monomial, one_mul]
            refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : ℝ)) ?_
            ext j
            by_cases hj : j = a
            · subst hj; simp [ha]
            · simp [hj]
        simpa using this Finset.univ
      rw [h1, MvPolynomial.monomial_pow, one_pow]
      refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : ℝ)) ?_
      ext j; simp
    rw [hpow, polyToLaurent_monomial]
    refine ⟨AddMonoidAlgebra.single
      (-(natToIntExp (k + 1) (Finsupp.equivFunOnFinite.symm fun _ ↦ N))) 1, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl
  have he0_eq : (e0PolyProd k n : MvPolynomial (Fin (k + 1 + n)) ℝ) =
      MvPolynomial.rename (Fin.castAdd n) xprod := by
    simp [e0PolyProd, xprod, map_prod]
  rw [mem_e0SatIdeal_iff]
  constructor
  · rintro ⟨N, hN⟩
    rw [Ideal.mem_span_range_iff_exists_fun] at hN
    obtain ⟨c, hc⟩ := hN
    -- Take the `zDeg = 1` homogeneous component of both sides.
    have hcomp := congr_arg (MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1) hc
    have hRHS : MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1
        ((e0PolyProd k n) ^ N * toZLinearFin f) = (e0PolyProd k n) ^ N * toZLinearFin f := by
      have hh : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n)
          ((e0PolyProd k n) ^ N * toZLinearFin f) 1 := by
        simpa using ((isWeightedHomogeneous_e0PolyProd k n (R := ℝ)).pow N).mul
          (isWeightedHomogeneous_toZLinearFin f)
      exact hh.weightedHomogeneousComponent_same
    rw [hRHS, map_sum] at hcomp
    have hterm : ∀ r : Fin G.length,
        MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 1
          (c r * toZLinearFin (G.get r)) =
        MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0 (c r) *
          toZLinearFin (G.get r) := by
      intro r
      ext α
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul]
      split_ifs with h1
      · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hsum : xy.1 + xy.2 = α := Finset.mem_antidiagonal.mp hxy
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        by_cases h2 : (toZLinearFin (G.get r)).coeff xy.2 = 0
        · simp only [h2, mul_zero]
        · have hw2 : Finsupp.weight (zWeightFin k n) xy.2 = 1 :=
            isWeightedHomogeneous_toZLinearFin (G.get r) h2
          have hw1 : Finsupp.weight (zWeightFin k n) xy.1 = 0 := by
            have := congr_arg (Finsupp.weight (zWeightFin k n)) hsum
            rw [map_add, hw2] at this
            omega
          simp [hw1]
      · symm
        refine Finset.sum_eq_zero fun xy hxy ↦ ?_
        have hsum : xy.1 + xy.2 = α := Finset.mem_antidiagonal.mp hxy
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        by_cases h2 : (toZLinearFin (G.get r)).coeff xy.2 = 0
        · simp only [h2, mul_zero]
        · have hw2 : Finsupp.weight (zWeightFin k n) xy.2 = 1 :=
            isWeightedHomogeneous_toZLinearFin (G.get r) h2
          have hne : Finsupp.weight (zWeightFin k n) xy.1 ≠ 0 := by
            intro heq0
            apply h1
            rw [← hsum, map_add, heq0, hw2, zero_add]
          simp [hne]
    have hq : ∀ r : Fin G.length, ∃ q : MvPolynomial (Fin (k + 1)) ℝ,
        MvPolynomial.rename (Fin.castAdd n) q =
          MvPolynomial.weightedHomogeneousComponent (zWeightFin k n) 0 (c r) :=
      fun r ↦ exists_rename_castAdd_of_zDegFin_zero
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 0 (c r))
    choose q hq using hq
    have hpoly_eq : toZLinearFin (xprod ^ N • f) =
        toZLinearFin (∑ r : Fin G.length, q r • G.get r) := by
      have hsum_toZ : toZLinearFin (∑ r : Fin G.length, q r • G.get r) =
          ∑ r : Fin G.length, MvPolynomial.rename (Fin.castAdd n) (q r) *
            toZLinearFin (G.get r) := by
        simp only [toZLinearFin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
          map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [toZLinearFin_smul, map_pow, ← he0_eq, hsum_toZ, ← hcomp]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hq r, hterm r]
    have hf_eq : xprod ^ N • f = ∑ r : Fin G.length, q r • G.get r := by
      have := congr_arg fromZLinearFin hpoly_eq
      rwa [fromZLinearFin_toZLinearFin, fromZLinearFin_toZLinearFin] at this
    obtain ⟨u, hu⟩ := hxprod_unit N
    rw [AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum]
    refine ⟨fun r ↦ u * polyToLaurent (k + 1) (q r), ?_⟩
    funext i
    have hfi := congr_arg (fun t : Fin n → MvPolynomial (Fin (k + 1)) ℝ ↦
      polyToLaurent (k + 1) (t i)) hf_eq
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_mul, map_sum] at hfi
    have hmul := congr_arg (u * ·) hfi
    rw [← mul_assoc, hu, one_mul, Finset.mul_sum] at hmul
    rw [polyToLaurentTuple_apply, hmul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    refine Finset.sum_congr rfl fun r _ ↦ by
      simp only [polyToLaurent_eq_toLaurentHom]
  · intro hfM
    rw [AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum] at hfM
    obtain ⟨h, hh⟩ := hfM
    -- Find `N` large enough that `xprod^N * h r` is a polynomial for every `r`.
    have hexN : ∀ r : Fin G.length, ∃ Nr : ℕ, ∀ m ∈ (h r).coeff.support,
        ∀ j : Fin (k + 1), -(Nr : ℤ) ≤ m j := by
      intro r
      let S := (h r).coeff.support.biUnion fun m ↦
        Finset.univ.image fun j : Fin (k + 1) ↦ (-m j).toNat
      refine ⟨S.sup id, fun m hm j ↦ ?_⟩
      have hmem : (-m j).toNat ∈ S :=
        Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      have hle : (-m j).toNat ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    choose Nr hNr using hexN
    let N : ℕ := Finset.univ.sup Nr
    have hN_le : ∀ r : Fin G.length, ∀ m ∈ (h r).coeff.support,
        ∀ j : Fin (k + 1), -(N : ℤ) ≤ m j := fun r m hm j ↦ by
      have := hNr r m hm j
      have hle : Nr r ≤ N := Finset.le_sup (f := Nr) (Finset.mem_univ r)
      omega
    let μ : Fin (k + 1) →₀ ℤ :=
      Finsupp.equivFunOnFinite.symm fun _ : Fin (k + 1) ↦ (N : ℤ)
    have hxprod_lau : polyToLaurent (k + 1) (xprod ^ N) = AddMonoidAlgebra.single μ (1 : ℝ) := by
      have h1 : xprod = MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun _ : Fin (k + 1) ↦ (1 : ℕ)) (1 : ℝ) := by
        simp only [xprod]
        have : ∀ s : Finset (Fin (k + 1)),
            (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin (k + 1)) ℝ)) =
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦
                if j ∈ s then 1 else 0) 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin (k + 1) ↦ (0 : ℕ)) = 0 := by
              ext j; simp
            simp [h0]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, ih,
              show (MvPolynomial.X a : MvPolynomial (Fin (k + 1)) ℝ) =
                MvPolynomial.monomial (Finsupp.single a 1) 1 from rfl,
              MvPolynomial.monomial_mul_monomial, one_mul]
            refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : ℝ)) ?_
            ext j
            by_cases hj : j = a
            · subst hj; simp [ha]
            · simp [hj]
        simpa using this Finset.univ
      rw [h1, MvPolynomial.monomial_pow, one_pow, polyToLaurent_monomial]
      refine congr_arg (fun d ↦ AddMonoidAlgebra.single d (1 : ℝ)) ?_
      ext j; simp [μ, natToIntExp_apply]
    have hq_ex : ∀ r : Fin G.length, ∃ q : MvPolynomial (Fin (k + 1)) ℝ,
        polyToLaurent (k + 1) q = AddMonoidAlgebra.single μ 1 * h r := by
      intro r
      refine ⟨∑ m ∈ (h r).coeff.support,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ (m j + N).toNat)
          ((h r).coeff m), ?_⟩
      rw [map_sum]
      have hsum_hr : h r =
          ∑ m ∈ (h r).coeff.support, AddMonoidAlgebra.single m ((h r).coeff m) := by
        ext m
        rw [AddMonoidAlgebra.coeff_sum]
        change (h r).coeff m = (FunLike.evalAddMonoidHom _ m)
          (∑ i ∈ (h r).coeff.support, (AddMonoidAlgebra.single i ((h r).coeff i)).coeff)
        rw [map_sum]
        simp only [FunLike.evalAddMonoidHom_apply]
        by_cases hm : m ∈ (h r).coeff.support
        · rw [Finset.sum_eq_single m]
          · simp [AddMonoidAlgebra.coeff_single]
          · intro m' _ hne; simp [AddMonoidAlgebra.coeff_single, hne]
          · intro hnot; exact (hnot hm).elim
        · rw [Finsupp.notMem_support_iff.mp hm]
          exact (Finset.sum_eq_zero fun m' hm' ↦ by
            have hne : m' ≠ m := fun hEq ↦ hm (hEq ▸ hm')
            simp [AddMonoidAlgebra.coeff_single, hne]).symm
      conv_rhs => rw [hsum_hr]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [polyToLaurent_monomial, AddMonoidAlgebra.single_mul_single, one_mul]
      refine congr_arg (fun d ↦ AddMonoidAlgebra.single d ((h r).coeff m)) ?_
      ext j
      have hge := hN_le r m hm j
      simp only [natToIntExp_apply, Finsupp.coe_equivFunOnFinite_symm, add_apply, μ]
      omega
    choose q hq using hq_ex
    have hpoly_eq : xprod ^ N • f = ∑ r : Fin G.length, q r • G.get r := by
      funext i
      apply MvPolynomial.toLaurentHom_injective
      rw [← polyToLaurent_eq_toLaurentHom, ← polyToLaurent_eq_toLaurentHom]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_mul, map_sum, hxprod_lau, hq]
      have hhi := congr_fun hh i
      rw [polyToLaurentTuple_apply] at hhi
      rw [← hhi, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, polyToLaurent_eq_toLaurentHom]
    refine ⟨N, ?_⟩
    have htoZ := congr_arg toZLinearFin hpoly_eq
    rw [toZLinearFin_smul, map_pow, ← he0_eq] at htoZ
    rw [htoZ, Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun r ↦ MvPolynomial.rename (Fin.castAdd n) (q r), ?_⟩
    simp only [toZLinearFin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Nonnegative offset `max(0, max_i (-s_i))` making `s_i + offset ≥ 0` for all `i : Fin n`. -/
noncomputable def e0ShiftOffset {n : ℕ} (s : Fin n → ℝ) : ℝ :=
  (insert (0 : ℝ) (Finset.univ.image fun i : Fin n ↦ -s i)).max' (Finset.insert_nonempty _ _)

theorem e0ShiftOffset_nonneg {n : ℕ} (s : Fin n → ℝ) : 0 ≤ e0ShiftOffset s :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

theorem add_e0ShiftOffset_nonneg {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    0 ≤ s i + e0ShiftOffset s := by
  have hle : -s i ≤ e0ShiftOffset s :=
    Finset.le_max' (insert (0 : ℝ) (Finset.univ.image fun j ↦ -s j)) (-s i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j ↦ -s j) (Finset.mem_univ i)))
  linarith

/-- Nonnegative real weight on `Fin (k + 1 + n)` corresponding to direction `e₀` and shift `s`. -/
noncomputable def e0ShiftWeight (k n : ℕ) (s : Fin n → ℝ) (idx : Fin (k + 1 + n)) : ℝ :=
  if h : idx.val < k + 1 then
    if idx.val = 0 then 1 else 0
  else
    s ⟨idx.val - (k + 1), by omega⟩ + e0ShiftOffset s

theorem e0ShiftWeight_nonneg (k n : ℕ) (s : Fin n → ℝ) (idx : Fin (k + 1 + n)) :
    0 ≤ e0ShiftWeight k n s idx := by
  unfold e0ShiftWeight
  split_ifs
  · norm_num
  · norm_num
  · exact add_e0ShiftOffset_nonneg s _

/-- Affine hyperplane `(a, c)` representing `c + ∑ i, a_i s_i` for the weight difference
`realWeight (e0ShiftWeight k n s) β - realWeight (e0ShiftWeight k n s) α` of two exponents of
`z`-degree. -/
def diffHyperplane (k n : ℕ) (α β : Fin (k + 1 + n) →₀ ℕ) : (Fin n → ℤ) × ℤ :=
  (fun i ↦ (β (Fin.natAdd (k + 1) i) : ℤ) - (α (Fin.natAdd (k + 1) i) : ℤ),
    (β (Fin.castAdd n 0) : ℤ) - (α (Fin.castAdd n 0) : ℤ))

theorem diffHyperplane_def (k n : ℕ) (α β : Fin (k + 1 + n) →₀ ℕ) :
    diffHyperplane k n α β =
      (fun i ↦ (β (Fin.natAdd (k + 1) i) : ℤ) - (α (Fin.natAdd (k + 1) i) : ℤ),
        (β (Fin.castAdd n 0) : ℤ) - (α (Fin.castAdd n 0) : ℤ)) := by
  rfl

/-- Evaluate an integer affine form `(a, c)` at `s : Fin n → ℝ`. -/
def affineEval (n : ℕ) (h : (Fin n → ℤ) × ℤ) (s : Fin n → ℝ) : ℝ :=
  (h.2 : ℝ) + ∑ i : Fin n, (h.1 i : ℝ) * s i

theorem affineEval_def (n : ℕ) (h : (Fin n → ℤ) × ℤ) (s : Fin n → ℝ) :
    affineEval n h s = (h.2 : ℝ) + ∑ i : Fin n, (h.1 i : ℝ) * s i := by
  rfl

theorem realWeight_e0ShiftWeight (k n : ℕ) (s : Fin n → ℝ) (α : Fin (k + 1 + n) →₀ ℕ) :
    realWeight (e0ShiftWeight k n s) α =
      (α (Fin.castAdd n 0) : ℝ) +
        (∑ i : Fin n, (α (Fin.natAdd (k + 1) i) : ℝ) * s i) +
        (zDegFin k n α : ℝ) * e0ShiftOffset s := by
  rw [realWeight_def, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_add, zDegFin_eq_sum,
    Nat.cast_sum, Finset.sum_mul]
  have hx : ∑ j : Fin (k + 1),
      (α (Fin.castAdd n j) : ℝ) * e0ShiftWeight k n s (Fin.castAdd n j) =
      (α (Fin.castAdd n 0) : ℝ) := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [e0ShiftWeight]
    · intro j _ hne
      have hval : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [e0ShiftWeight, j.isLt, hval]
    · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
  have hz : ∑ i : Fin n, (α (Fin.natAdd (k + 1) i) : ℝ) *
        e0ShiftWeight k n s (Fin.natAdd (k + 1) i) =
      (∑ i : Fin n, (α (Fin.natAdd (k + 1) i) : ℝ) * s i) +
        ∑ i : Fin n, (α (Fin.natAdd (k + 1) i) : ℝ) * e0ShiftOffset s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw : e0ShiftWeight k n s (Fin.natAdd (k + 1) i) = s i + e0ShiftOffset s := by
      have hnot : ¬ (Fin.natAdd (k + 1) i).val < k + 1 := by simp; omega
      simp only [e0ShiftWeight, hnot, ↓reduceDIte]
      congr 1
      apply congr_arg s
      ext; simp
    rw [hw]; ring
  rw [hx, hz]; ring

theorem realWeight_e0ShiftWeight_sub (k n : ℕ) (s : Fin n → ℝ)
    {α β : Fin (k + 1 + n) →₀ ℕ} (hz : zDegFin k n α = zDegFin k n β) :
    realWeight (e0ShiftWeight k n s) β - realWeight (e0ShiftWeight k n s) α =
      affineEval n (diffHyperplane k n α β) s := by
  rw [realWeight_e0ShiftWeight, realWeight_e0ShiftWeight, hz, affineEval, diffHyperplane]
  simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
  ring

theorem polyToLaurentTuple_fromZLinearFin_initialForm {k n : ℕ} (s : Fin n → ℝ)
    {b : MvPolynomial (Fin (k + 1 + n)) ℝ}
    (hb : ∀ β ∈ b.support, zDegFin k n β = 1) :
    polyToLaurentTuple (fromZLinearFin (realWeightInitialForm (e0ShiftWeight k n s) b)) =
      tupleShiftedInitialForm (dirE0 k) s (polyToLaurentTuple (fromZLinearFin b)) := by
  let W := e0ShiftWeight k n s
  let fb := fromZLinearFin b
  by_cases hb0 : b = 0
  · subst hb0
    have h1 : realWeightInitialForm W (0 : MvPolynomial (Fin (k + 1 + n)) ℝ) = 0 :=
      realWeightInitialForm_zero W
    have h2 : fromZLinearFin (0 : MvPolynomial (Fin (k + 1 + n)) ℝ) = 0 := by
      funext i; simp [fromZLinearFin]
    have h3 : polyToLaurentTuple (0 : Fin n → MvPolynomial (Fin (k + 1)) ℝ) = 0 := by
      funext i; simp [polyToLaurentTuple_apply]
    rw [h1, h2, h3, tupleShiftedInitialForm_zero]
  · have hwt_m : ∀ (i : Fin n) (m : Fin (k + 1) →₀ ℕ),
        realWeight W
          (Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1) =
        laurentWeight (dirE0 k) (natToIntExp (k + 1) m) + s i + e0ShiftOffset s := by
      intro i m
      let α := Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1
      have hα0 : α (Fin.castAdd n 0) = m 0 := by
        have hne : Fin.natAdd (k + 1) i ≠ Fin.castAdd n 0 := fun h ↦ by
          have := congr_arg Fin.val h; simp at this
        simp [α, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (k + 1) n), hne]
      have hαi : ∀ i' : Fin n, α (Fin.natAdd (k + 1) i') = if i' = i then 1 else 0 := by
        intro i'
        have h0 : Finsupp.mapDomain (Fin.castAdd n) m (Fin.natAdd (k + 1) i') = 0 :=
          Finsupp.mapDomain_of_notMem_range m _ fun ⟨j, hj⟩ ↦ by
            have := congr_arg Fin.val hj; simp at this; omega
        simp only [α, add_apply, h0, zero_add, Finsupp.single_apply,
          Fin.natAdd_inj, eq_comm]
      have hαz : zDegFin k n α = 1 := by
        rw [zDegFin_eq_sum]
        simp only [hαi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [realWeight_e0ShiftWeight, hα0, hαz, laurentWeight_dirE0]
      have hsum : ∑ i' : Fin n, (α (Fin.natAdd (k + 1) i') : ℝ) * s i' = s i := by
        rw [Finset.sum_eq_single i]
        · simp [hαi]
        · intro i' _ hne; simp [hαi, hne]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [hsum]
      simp [natToIntExp_apply]
    have hdeg_rel : realWeightDeg W b =
        tupleShiftedDeg (dirE0 k) s (polyToLaurentTuple fb) + e0ShiftOffset s := by
      symm
      have hle_b : ∀ (i : Fin n) (e : Fin (k + 1) →₀ ℤ),
          e ∈ (polyToLaurentTuple fb i).coeff.support →
          laurentWeight (dirE0 k) e + s i ≤ realWeightDeg W b - e0ShiftOffset s := by
        intro i e he
        rw [Finsupp.mem_support_iff, polyToLaurentTuple_apply] at he
        by_cases hmem : e ∈ Set.range (natToIntExp (k + 1))
        · obtain ⟨m, rfl⟩ := hmem
          rw [coeff_polyToLaurent, coeff_fromZLinearFin] at he
          have hsupp : Finsupp.mapDomain (Fin.castAdd n) m +
              Finsupp.single (Fin.natAdd (k + 1) i) 1 ∈ b.support :=
            MvPolynomial.mem_support_iff.mpr he
          have hle := le_realWeightDeg W hsupp
          rw [hwt_m i m] at hle
          linarith
        · exact (he (coeff_polyToLaurent_eq_zero_of_neg _ hmem)).elim
      have hex_b : ∃ (i : Fin n) (e : Fin (k + 1) →₀ ℤ),
          e ∈ (polyToLaurentTuple fb i).coeff.support ∧
          laurentWeight (dirE0 k) e + s i = realWeightDeg W b - e0ShiftOffset s := by
        obtain ⟨β, hβ, hβ_eq⟩ := exists_mem_support_realWeight_eq W hb0
        obtain ⟨i, ⟨_, hrec⟩, _⟩ := zDegFin_eq_one_decomposition (hb β hβ)
        let m := Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ β (Fin.castAdd n j)
        refine ⟨i, natToIntExp (k + 1) m, ?_, ?_⟩
        · rw [Finsupp.mem_support_iff, polyToLaurentTuple_apply, coeff_polyToLaurent,
            coeff_fromZLinearFin, ← hrec]
          exact MvPolynomial.mem_support_iff.mp hβ
        · have hwt := hwt_m i m
          rw [← hrec, hβ_eq] at hwt
          linarith
      have htd := tupleShiftedDeg_eq_of_le_of_exists (dirE0 k) s hle_b hex_b
      linarith
    funext i; ext e
    rw [coeff_tupleShiftedInitialForm]
    by_cases hmem : e ∈ Set.range (natToIntExp (k + 1))
    · obtain ⟨m, rfl⟩ := hmem
      simp only [polyToLaurentTuple_apply, coeff_polyToLaurent, coeff_fromZLinearFin,
        coeff_realWeightInitialForm]
      have hiff : realWeight W
          (Finsupp.mapDomain (Fin.castAdd n) m + Finsupp.single (Fin.natAdd (k + 1) i) 1) =
          realWeightDeg W b ↔
          laurentWeight (dirE0 k) (natToIntExp (k + 1) m) + s i =
            tupleShiftedDeg (dirE0 k) s (polyToLaurentTuple fb) := by
        rw [hwt_m i m, hdeg_rel]; constructor <;> intro h <;> linarith
      change (if realWeight W (Finsupp.mapDomain (Fin.castAdd n) m +
              Finsupp.single (Fin.natAdd (k + 1) i) 1) = realWeightDeg W b then
            b.coeff (Finsupp.mapDomain (Fin.castAdd n) m +
              Finsupp.single (Fin.natAdd (k + 1) i) 1)
          else 0) =
        if laurentWeight (dirE0 k) (natToIntExp (k + 1) m) + s i =
            tupleShiftedDeg (dirE0 k) s (polyToLaurentTuple fb) then
          b.coeff (Finsupp.mapDomain (Fin.castAdd n) m +
            Finsupp.single (Fin.natAdd (k + 1) i) 1)
        else 0
      rw [if_congr hiff rfl rfl]
    · simp only [polyToLaurentTuple_apply, coeff_polyToLaurent_eq_zero_of_neg _ hmem, ite_self]

end SaturationAndWeight

/-! ### 3. Finite List-Based Buchberger Certificates -/

section GBCert

/-- Explicit finite `0`-remainder witness for `f` on division by a list `B` of rational polynomials
under a monomial order `m_ord`. -/
def IsZeroRemList {m : ℕ} (m_ord : MonomialOrder (Fin m))
    (f : MvPolynomial (Fin m) ℚ) (B q : List (MvPolynomial (Fin m) ℚ)) : Prop :=
  q.length = B.length ∧
  f = ∑ j : Fin B.length, q.getD j.val 0 * B.get j ∧
  ∀ j : Fin B.length, ∀ α ∈ (B.get j).support, ∀ β ∈ (q.getD j.val 0).support,
    f ≠ 0 ∧ α + β ≼[m_ord] m_ord.degree f

theorem isZeroRemList_def {m : ℕ} (m_ord : MonomialOrder (Fin m))
    (f : MvPolynomial (Fin m) ℚ) (B q : List (MvPolynomial (Fin m) ℚ)) :
    IsZeroRemList m_ord f B q ↔
      q.length = B.length ∧
      f = ∑ j : Fin B.length, q.getD j.val 0 * B.get j ∧
      ∀ j : Fin B.length, ∀ α ∈ (B.get j).support, ∀ β ∈ (q.getD j.val 0).support,
        f ≠ 0 ∧ α + β ≼[m_ord] m_ord.degree f := by rfl

theorem isRemainder_zero_of_isZeroRemList {m : ℕ} {m_ord : MonomialOrder (Fin m)}
    {f : MvPolynomial (Fin m) ℚ} {B q : List (MvPolynomial (Fin m) ℚ)}
    (h : IsZeroRemList m_ord f B q) :
    m_ord.IsRemainder f (B.toFinset : Set (MvPolynomial (Fin m) ℚ)) 0 := by
  classical
  obtain ⟨_, hsum, hdeg⟩ := h
  rw [MonomialOrder.isRemainder_iff]
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun b : (B.toFinset : Set _) ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin B.length ↦ B.get j = b.val),
        q.getD j.val 0, ?_, ?_⟩,
    fun c hc ↦ by simp at hc⟩
  · rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul, Finset.sum_mul]
    rw [hsum]
    have hpart : ∑ j : Fin B.length, q.getD j.val 0 * B.get j =
        ∑ b ∈ B.toFinset, ∑ j ∈ Finset.univ.filter (fun j : Fin B.length ↦ B.get j = b),
          q.getD j.val 0 * b := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin B.length ↦ B.get j)
        (fun j _ ↦ List.mem_toFinset.mpr (List.get_mem _ _))]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hpart]
    exact (Finset.sum_coe_sort B.toFinset _).symm
  · intro b
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    set g_b := ∑ j ∈ Finset.univ.filter (fun j : Fin B.length ↦ B.get j = b.val), q.getD j.val 0
    by_cases hb0 : b.val = 0
    · simp [hb0]
    · by_cases hgb0 : g_b = 0
      · simp [hgb0]
      · have hmem_supp : m_ord.degree g_b ∈ g_b.support := m_ord.degree_mem_support hgb0
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hmem_supp
        obtain ⟨j, hj_filt, hne_q⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem_supp
        have hBj : B.get j = b.val := (Finset.mem_filter.mp hj_filt).2
        have hα : m_ord.degree b.val ∈ (B.get j).support := by
          rw [hBj]; exact m_ord.degree_mem_support hb0
        have hβ : m_ord.degree g_b ∈ (q.getD j.val 0).support :=
          MvPolynomial.mem_support_iff.mpr hne_q
        obtain ⟨hf0, hle⟩ := hdeg j (m_ord.degree b.val) hα (m_ord.degree g_b) hβ
        rw [(m_ord.withBotDegree_eq_coe_degree_iff b.val).mpr hb0,
          (m_ord.withBotDegree_eq_coe_degree_iff g_b).mpr hgb0,
          (m_ord.withBotDegree_eq_coe_degree_iff f).mpr hf0]
        change m_ord.toWithBotSyn (WithBot.some (m_ord.degree b.val)) +
            m_ord.toWithBotSyn (WithBot.some (m_ord.degree g_b)) ≤
            m_ord.toWithBotSyn (WithBot.some (m_ord.degree f))
        exact WithBot.coe_le_coe.mpr (by simpa [map_add] using hle)

theorem exists_isZeroRemList_of_isRemainder_zero {m : ℕ} {m_ord : MonomialOrder (Fin m)}
    {f : MvPolynomial (Fin m) ℚ} {B : List (MvPolynomial (Fin m) ℚ)}
    (h : m_ord.IsRemainder f (B.toFinset : Set (MvPolynomial (Fin m) ℚ)) 0) :
    ∃ q : List (MvPolynomial (Fin m) ℚ), IsZeroRemList m_ord f B q := by
  classical
  obtain ⟨g, hfg, hdeg⟩ := h.exists_linearCombination
  -- Pick one canonical index in `B` for each `b ∈ B.toFinset`.
  have hidx_ex : ∀ b : (B.toFinset : Set (MvPolynomial (Fin m) ℚ)),
      ∃ j : Fin B.length, B.get j = b.val := fun b ↦
    List.mem_iff_get.mp (List.mem_toFinset.mp b.property)
  choose idx hidx using hidx_ex
  let qFun : Fin B.length → MvPolynomial (Fin m) ℚ := fun j ↦
    if h : j = idx ⟨B.get j, List.mem_toFinset.mpr (List.get_mem _ _)⟩ then
      g ⟨B.get j, List.mem_toFinset.mpr (List.get_mem _ _)⟩
    else 0
  refine ⟨List.ofFn qFun, List.length_ofFn, ?_, ?_⟩
  · have hqget : ∀ j : Fin B.length, (List.ofFn qFun).getD j.val 0 = qFun j := by
      intro j
      simp [List.getD_eq_getElem?_getD, j.isLt]
    simp only [hqget]
    rw [hfg, add_zero, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin B.length ↦ B.get j)
      (fun j _ ↦ List.mem_toFinset.mpr (List.get_mem _ _))]
    rw [← Finset.sum_coe_sort B.toFinset
      (fun b ↦ ∑ i ∈ Finset.univ.filter (fun j : Fin B.length ↦ B.get j = b),
        qFun i * B.get i)]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    symm
    rw [Finset.sum_eq_single (idx b')]
    · have hget : B.get (idx b') = b'.val := hidx b'
      have hsub : (⟨B.get (idx b'), List.mem_toFinset.mpr (List.get_mem _ _)⟩ :
          (B.toFinset : Set _)) = b' := Subtype.ext hget
      dsimp only [qFun]
      rw [hsub, hget]
      simp
    · intro j hj hne
      have hget : B.get j = b'.val := (Finset.mem_filter.mp hj).2
      have hsub : (⟨B.get j, List.mem_toFinset.mpr (List.get_mem _ _)⟩ :
          (B.toFinset : Set _)) = b' := Subtype.ext hget
      dsimp only [qFun]
      rw [hsub]; simp only [hne, ↓reduceDIte, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx b'⟩)).elim
  · intro j α hα β hβ
    have hqget : (List.ofFn qFun).getD j.val 0 = qFun j := by
      simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hqget] at hβ
    have hBj_ne : B.get j ≠ 0 := fun h0 ↦ by rw [h0] at hα; simp at hα
    have hqj_ne : qFun j ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    let b' : (B.toFinset : Set _) := ⟨B.get j, List.mem_toFinset.mpr (List.get_mem _ _)⟩
    have hqeq : qFun j = g b' := by
      dsimp only [qFun] at hqj_ne ⊢
      change (if h : j = idx b' then g b' else 0) ≠ 0 at hqj_ne
      change (if h : j = idx b' then g b' else 0) = g b'
      by_cases h : j = idx b'
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte] at hqj_ne; exact (hqj_ne rfl).elim
    have hgb_ne : g b' ≠ 0 := hqeq ▸ hqj_ne
    have hbound := hdeg b'
    rw [(m_ord.withBotDegree_eq_coe_degree_iff (B.get j)).mpr hBj_ne,
      (m_ord.withBotDegree_eq_coe_degree_iff (g b')).mpr hgb_ne] at hbound
    have hf0 : f ≠ 0 := by
      intro hf
      rw [hf, MonomialOrder.withBotDegree_zero] at hbound
      change m_ord.toWithBotSyn (WithBot.some (m_ord.degree (B.get j))) +
        m_ord.toWithBotSyn (WithBot.some (m_ord.degree (g b'))) ≤ ⊥ at hbound
      exact not_lt_of_ge hbound (WithBot.bot_lt_coe _)
    rw [(m_ord.withBotDegree_eq_coe_degree_iff f).mpr hf0] at hbound
    have hdeg_le : m_ord.degree (B.get j) + m_ord.degree (g b') ≼[m_ord] m_ord.degree f := by
      have h' : (m_ord.toSyn (m_ord.degree (B.get j)) + m_ord.toSyn (m_ord.degree (g b')) :
          WithBot m_ord.syn) ≤ (m_ord.toSyn (m_ord.degree f) : WithBot m_ord.syn) := hbound
      simpa [map_add] using WithBot.coe_le_coe.mp h'
    refine ⟨hf0, le_trans ?_ hdeg_le⟩
    rw [hqeq] at hβ
    have hα_le : α ≼[m_ord] m_ord.degree (B.get j) := m_ord.le_degree hα
    have hβ_le : β ≼[m_ord] m_ord.degree (g b') := m_ord.le_degree hβ
    simpa [map_add] using add_le_add hα_le hβ_le

/-- Finite rational Gröbner basis certificate: `B` consists of nonzero polynomials, `B` and `S`
generate the same ideal (via explicit quotient lists), and every S-polynomial of `B` has an
explicit `0`-remainder witness. -/
def IsGBCert {m : ℕ} (m_ord : MonomialOrder (Fin m))
    (S B : List (MvPolynomial (Fin m) ℚ)) : Prop :=
  (∀ b ∈ B, b ≠ 0) ∧
  (∀ s ∈ S, ∃ q : List (MvPolynomial (Fin m) ℚ),
    q.length = B.length ∧ s = ∑ j : Fin B.length, q.getD j.val 0 * B.get j) ∧
  (∀ b ∈ B, ∃ q : List (MvPolynomial (Fin m) ℚ),
    q.length = S.length ∧ b = ∑ j : Fin S.length, q.getD j.val 0 * S.get j) ∧
  (∀ g₁ ∈ B, ∀ g₂ ∈ B, ∃ q : List (MvPolynomial (Fin m) ℚ),
    IsZeroRemList m_ord (m_ord.sPolynomial g₁ g₂) B q)

theorem isGBCert_def {m : ℕ} (m_ord : MonomialOrder (Fin m))
    (S B : List (MvPolynomial (Fin m) ℚ)) :
    IsGBCert m_ord S B ↔
      (∀ b ∈ B, b ≠ 0) ∧
      (∀ s ∈ S, ∃ q : List (MvPolynomial (Fin m) ℚ),
        q.length = B.length ∧ s = ∑ j : Fin B.length, q.getD j.val 0 * B.get j) ∧
      (∀ b ∈ B, ∃ q : List (MvPolynomial (Fin m) ℚ),
        q.length = S.length ∧ b = ∑ j : Fin S.length, q.getD j.val 0 * S.get j) ∧
      (∀ g₁ ∈ B, ∀ g₂ ∈ B, ∃ q : List (MvPolynomial (Fin m) ℚ),
        IsZeroRemList m_ord (m_ord.sPolynomial g₁ g₂) B q) := by rfl

theorem isGroebnerBasis_of_isGBCert {m : ℕ} {m_ord : MonomialOrder (Fin m)}
    {S B : List (MvPolynomial (Fin m) ℚ)} (h : IsGBCert m_ord S B) :
    m_ord.IsGroebnerBasis (B.toFinset : Set (MvPolynomial (Fin m) ℚ))
      (Ideal.span (S.toFinset : Set (MvPolynomial (Fin m) ℚ))) := by
  classical
  obtain ⟨hB0, hSB, hBS, hSpoly⟩ := h
  have hspan : Ideal.span (B.toFinset : Set (MvPolynomial (Fin m) ℚ)) =
      Ideal.span (S.toFinset : Set (MvPolynomial (Fin m) ℚ)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro b hb
      obtain ⟨q, _, rfl⟩ := hBS b (List.mem_toFinset.mp hb)
      exact Ideal.sum_mem _ fun j _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_toFinset.mpr (List.get_mem _ _)))
    · rw [Ideal.span_le]
      intro s hs
      obtain ⟨q, _, rfl⟩ := hSB s (List.mem_toFinset.mp hs)
      exact Ideal.sum_mem _ fun j _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_toFinset.mpr (List.get_mem _ _)))
  rw [← hspan]
  refine MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
    (fun g _ hg0 ↦ (m_ord.isUnit_leadingCoeff).2 hg0) fun g₁ hg₁ g₂ hg₂ ↦ ?_
  obtain ⟨q, hq⟩ := hSpoly g₁ (List.mem_toFinset.mp hg₁) g₂ (List.mem_toFinset.mp hg₂)
  exact isRemainder_zero_of_isZeroRemList hq

theorem isGBCert_of_isGroebnerBasis {m : ℕ} {m_ord : MonomialOrder (Fin m)}
    {S B : List (MvPolynomial (Fin m) ℚ)}
    (hB0 : ∀ b ∈ B, b ≠ 0)
    (hGB : m_ord.IsGroebnerBasis (B.toFinset : Set (MvPolynomial (Fin m) ℚ))
      (Ideal.span (S.toFinset : Set (MvPolynomial (Fin m) ℚ)))) :
    IsGBCert m_ord S B := by
  classical
  have hspan_eq : Ideal.span (S.toFinset : Set (MvPolynomial (Fin m) ℚ)) =
      Ideal.span (B.toFinset : Set (MvPolynomial (Fin m) ℚ)) := hGB.ideal_eq_span
  have hmem_list : ∀ (L : List (MvPolynomial (Fin m) ℚ)) (p : MvPolynomial (Fin m) ℚ),
      p ∈ Ideal.span (L.toFinset : Set (MvPolynomial (Fin m) ℚ)) →
      ∃ q : List (MvPolynomial (Fin m) ℚ),
        q.length = L.length ∧ p = ∑ j : Fin L.length, q.getD j.val 0 * L.get j := by
    intro L p hp
    have hrange : (L.toFinset : Set (MvPolynomial (Fin m) ℚ)) = Set.range L.get := by
      ext x; simp [List.mem_iff_get]
    rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, rfl⟩ := hp
    refine ⟨List.ofFn c, List.length_ofFn, Finset.sum_congr rfl fun j _ ↦ ?_⟩
    simp [List.getD_eq_getElem?_getD, j.isLt]
  refine ⟨hB0, ?_, ?_, ?_⟩
  · intro s hs
    exact hmem_list B s (hspan_eq ▸ Ideal.subset_span (List.mem_toFinset.mpr hs))
  · intro b hb
    exact hmem_list S b (hGB.subset (List.mem_toFinset.mpr hb))
  · intro g₁ hg₁ g₂ hg₂
    exact exists_isZeroRemList_of_isRemainder_zero
      (hGB.isRemainder_sPolynomial_zero (List.mem_toFinset.mpr hg₁) (List.mem_toFinset.mpr hg₂))

end GBCert

end PaperLib
