module

public import PaperLib.Combinatorics.Additive.Rectification

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Higher-Order Lev Rectification and Multilinear Signed-Edge Determinant Bounds

This module generalizes Lev's rectification theorem for finite subsets of finite abelian groups from
Freiman order `2` to arbitrary Freiman order `ℓ`, proved completely under standard Lean axioms:

1. **Multilinear signed-edge determinant bounds
   (`Matrix.abs_det_le_pow_of_sum_isSignedEdgeVec`,
   `Matrix.natAbs_det_le_pow_of_sum_isSignedEdgeVec`)**: if every row of an `m × m` integer matrix
   `A` decomposes as a sum of `ℓ` signed edge vectors (`Matrix.IsSignedEdgeVec`), row multilinearity
   of the determinant yields `|det A| ≤ ℓ ^ m` for all `m, ℓ : ℕ`.
2. **Degenerate-order and small-set rectification
   (`Finset.exists_isAddFreimanIso_int_of_le_one_or_card_le_one`)**: whenever `ℓ ≤ 1` or `#A ≤ 1`,
   any finite subset `A` of a commutative additive monoid is Freiman `ℓ`-isomorphic to a finite
   subset of `ℤ`.
3. **General-order Lev rectification (`Finset.exists_isAddFreimanIso_int_of_pow_lt_minFac`,
   `Finset.exists_isAddFreimanIso_nat_of_pow_lt_minFac`,
   `Finset.exists_isAddFreimanIso_int_of_self_pow_lt_minFac`,
   `Finset.exists_isAddFreimanIso_nat_of_self_pow_lt_minFac`,
   `ZMod.exists_isAddFreimanIso_int_of_pow_lt_prime`,
   `ZMod.exists_isAddFreimanIso_int_of_prime_factors_gt`)**: any finite subset `A` of a finite
   abelian group `G` satisfying `ℓ ^ (#A - 1) < (Fintype.card G).minFac` is Freiman `ℓ`-isomorphic
   to a finite subset of `ℤ` (and of `ℕ`). In particular, when `ℓ ≤ #A` and every prime divisor `p`
   of `|G|` (or of `k` for `G = ZMod k`) satisfies `#A ^ #A < p`, `A` is Freiman `ℓ`-rectifiable.
4. **Order-separation sharpness in `ZMod 5` (`ZMod.isAddFreimanIso_two_int_five`,
   `ZMod.not_exists_isAddFreimanIso_three_int_five`,
   `ZMod.isAddFreimanIso_two_int_five_and_not_three`)**: the subset `{0, 1, 2} ⊆ ZMod 5` (where
   `2 ^ (3 - 1) = 4 < 5 < 9 = 3 ^ (3 - 1)`) is Freiman `2`-isomorphic to `{0, 1, 2} ⊆ ℤ`, yet is not
   Freiman `3`-isomorphic to any subset of `ℤ`.

## Main declarations

* `Matrix.abs_det_le_pow_of_sum_isSignedEdgeVec`,
  `Matrix.natAbs_det_le_pow_of_sum_isSignedEdgeVec`: determinant bounds for `m × m` integer matrices
  whose rows are sums of `ℓ` signed edge vectors.
* `Finset.exists_isAddFreimanIso_int_of_le_one_or_card_le_one`: unconditional Freiman
  `ℓ`-rectification when `ℓ ≤ 1` or `#A ≤ 1`.
* `Finset.exists_isAddFreimanIso_int_of_pow_lt_minFac`,
  `Finset.exists_isAddFreimanIso_nat_of_pow_lt_minFac`: general-order Lev rectification over `ℤ`
  and `ℕ` under `ℓ ^ (#A - 1) < (Fintype.card G).minFac`.
* `Finset.exists_isAddFreimanIso_int_of_self_pow_lt_minFac`,
  `Finset.exists_isAddFreimanIso_nat_of_self_pow_lt_minFac`: uniform `#A ^ #A < p` prime-divisor
  criterion for all orders `ℓ ≤ #A`.
* `ZMod.exists_isAddFreimanIso_int_of_pow_lt_prime`,
  `ZMod.exists_isAddFreimanIso_int_of_prime_factors_gt`: specializations to `ZMod p` and `ZMod k`.
* `ZMod.isAddFreimanIso_two_int_five`, `ZMod.not_exists_isAddFreimanIso_three_int_five`,
  `ZMod.isAddFreimanIso_two_int_five_and_not_three`: sharpness witness on `{0, 1, 2} ⊆ ZMod 5`.

## References

* Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*, arXiv:2602.16595 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

private lemma det_eq_sum_of_row_eq_sum {m ℓ : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → Fin ℓ → Fin m → ℤ)
    (hA : ∀ i, A i = ∑ r : Fin ℓ, u i r) :
    A.det = ∑ f : Fin m → Fin ℓ, (Matrix.of fun i ↦ u i (f i)).det := by
  have hA' : A = Matrix.of fun i ↦ ∑ r : Fin ℓ, u i r := by
    ext i j
    simp [hA i, Finset.sum_apply]
  rw [hA']
  exact (Matrix.detRowAlternating : (Fin m → ℤ) [⋀^Fin m]→ₗ[ℤ] ℤ).toMultilinearMap.map_sum u

/-- Every `m × m` integer matrix whose rows decompose as sums of `ℓ` signed edge vectors has
determinant of absolute value at most `(ℓ : ℤ) ^ m`. -/
theorem abs_det_le_pow_of_sum_isSignedEdgeVec {m ℓ : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → Fin ℓ → Fin m → ℤ)
    (hA : ∀ i, A i = ∑ r : Fin ℓ, u i r)
    (hu : ∀ i r, IsSignedEdgeVec (u i r)) : |A.det| ≤ (ℓ : ℤ) ^ m := by
  rw [det_eq_sum_of_row_eq_sum A u hA]
  calc
    |∑ f : Fin m → Fin ℓ, (Matrix.of fun i ↦ u i (f i)).det|
      ≤ ∑ f : Fin m → Fin ℓ, |(Matrix.of fun i ↦ u i (f i)).det| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : Fin m → Fin ℓ, (1 : ℤ) := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        exact abs_det_le_one_of_isSignedEdgeVec _ fun i ↦ hu i (f i)
    _ = (ℓ : ℤ) ^ m := by
        simp

/-- Natural-number absolute value form of `Matrix.abs_det_le_pow_of_sum_isSignedEdgeVec`: if every
row of an `m × m` integer matrix `A` is a sum of `ℓ` signed edge vectors, then
`A.det.natAbs ≤ ℓ ^ m`. -/
theorem natAbs_det_le_pow_of_sum_isSignedEdgeVec {m ℓ : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → Fin ℓ → Fin m → ℤ)
    (hA : ∀ i, A i = ∑ r : Fin ℓ, u i r)
    (hu : ∀ i r, IsSignedEdgeVec (u i r)) : A.det.natAbs ≤ ℓ ^ m := by
  have habs := abs_det_le_pow_of_sum_isSignedEdgeVec A u hA hu
  exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using habs)

end Matrix

section HigherOrderRectificationHelpers

private lemma exists_linearMap_ker_le_and_ne_zero {E : Type*} [AddCommGroup E] [Module ℚ E]
    (W : Submodule ℚ E) (S : Finset E) (hS : ∀ v ∈ S, v ∉ W) :
    ∃ ψ : E →ₗ[ℚ] ℚ, W ≤ LinearMap.ker ψ ∧ ∀ v ∈ S, ψ v ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert v S hvS ih =>
    have hvW : v ∉ W := hS v (Finset.mem_insert_self v S)
    have hS' : ∀ u ∈ S, u ∉ W := fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
    obtain ⟨ψ, hψW, hψS⟩ := ih hS'
    by_cases hψv : ψ v ≠ 0
    · refine ⟨ψ, hψW, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hψv
      · exact hψS u huS
    · push Not at hψv
      obtain ⟨η, hηv, hWη⟩ := Submodule.exists_le_ker_of_notMem hvW
      let bad : Finset ℚ := insert 0 (S.image fun u ↦ -(ψ u / η u))
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self 0 _)
      refine ⟨ψ + t • η, ?_, fun u hu ↦ ?_⟩
      · intro w hw
        simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [LinearMap.mem_ker.mp (hψW hw), LinearMap.mem_ker.mp (hWη hw), mul_zero, add_zero]
      · rcases Finset.mem_insert.mp hu with rfl | huS
        · simp [hψv, ht0, hηv]
        · intro hzero
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
          by_cases hηu : η u = 0
          · rw [hηu, mul_zero, add_zero] at hzero
            exact hψS u huS hzero
          · have ht_eq : t = -(ψ u / η u) := by
              field_simp [hηu]
              linarith
            exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huS, ht_eq.symm⟩))

private def multiEdgeVec {k ℓ : ℕ} (a b : Fin ℓ → Fin k) : Fin k → ℤ :=
  ∑ r : Fin ℓ, (Pi.single (a r) (1 : ℤ) - Pi.single (b r) (1 : ℤ))

private def multiEdgeVecRat {k ℓ : ℕ} (a b : Fin ℓ → Fin k) : Fin k → ℚ :=
  fun u ↦ (multiEdgeVec a b u : ℚ)

private lemma sum_multiEdgeVecRat {k ℓ : ℕ} (a b : Fin ℓ → Fin k) :
    ∑ u : Fin k, multiEdgeVecRat a b u = 0 := by
  have hsingle : ∀ p : Fin k,
      ∑ u : Fin k, (((Pi.single p (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) = 1 := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro u _ hup; simp [hup]
    · simp
  calc
    ∑ u : Fin k, multiEdgeVecRat a b u
      = ∑ u : Fin k, ∑ r : Fin ℓ,
          ((((Pi.single (a r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) -
            (((Pi.single (b r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [multiEdgeVecRat, multiEdgeVec, Finset.sum_apply, Int.cast_sum]
    _ = ∑ r : Fin ℓ, ∑ u : Fin k,
          ((((Pi.single (a r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) -
            (((Pi.single (b r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ)) := Finset.sum_comm
    _ = ∑ r : Fin ℓ, ((1 : ℚ) - 1) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_sub_distrib, hsingle (a r), hsingle (b r)]
    _ = 0 := by simp

private lemma sum_smul_multiEdgeVec {G : Type*} [AddCommGroup G] {k ℓ : ℕ} (z : Fin k → G)
    (a b : Fin ℓ → Fin k) :
    ∑ u : Fin k, multiEdgeVec a b u • z u = (∑ r : Fin ℓ, z (a r)) - (∑ r : Fin ℓ, z (b r)) := by
  have hsingle : ∀ p : Fin k,
      ∑ u : Fin k, ((Pi.single p (1 : ℤ) : Fin k → ℤ) u) • z u = z p := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro u _ hup; simp [hup]
    · simp
  calc
    ∑ u : Fin k, multiEdgeVec a b u • z u
      = ∑ u : Fin k, ∑ r : Fin ℓ,
          (((Pi.single (a r) (1 : ℤ) : Fin k → ℤ) u) • z u -
            ((Pi.single (b r) (1 : ℤ) : Fin k → ℤ) u) • z u) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [multiEdgeVec, Finset.sum_apply, Finset.sum_smul, sub_smul]
    _ = ∑ r : Fin ℓ, ∑ u : Fin k,
          (((Pi.single (a r) (1 : ℤ) : Fin k → ℤ) u) • z u -
            ((Pi.single (b r) (1 : ℤ) : Fin k → ℤ) u) • z u) := Finset.sum_comm
    _ = ∑ r : Fin ℓ, (z (a r) - z (b r)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_sub_distrib, hsingle (a r), hsingle (b r)]
    _ = (∑ r : Fin ℓ, z (a r)) - (∑ r : Fin ℓ, z (b r)) := Finset.sum_sub_distrib _ _

private lemma sum_mul_multiEdgeVecRat {k ℓ : ℕ} (c : Fin k → ℚ) (a b : Fin ℓ → Fin k) :
    ∑ u : Fin k, multiEdgeVecRat a b u * c u =
      (∑ r : Fin ℓ, c (a r)) - (∑ r : Fin ℓ, c (b r)) := by
  have hsingle : ∀ p : Fin k,
      ∑ u : Fin k, (((Pi.single p (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) * c u = c p := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro u _ hup; simp [hup]
    · simp
  calc
    ∑ u : Fin k, multiEdgeVecRat a b u * c u
      = ∑ u : Fin k, ∑ r : Fin ℓ,
          ((((Pi.single (a r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) * c u -
            (((Pi.single (b r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) * c u) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [multiEdgeVecRat, multiEdgeVec, Finset.sum_apply, Int.cast_sum,
            Finset.sum_mul, sub_mul]
    _ = ∑ r : Fin ℓ, ∑ u : Fin k,
          ((((Pi.single (a r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) * c u -
            (((Pi.single (b r) (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) * c u) := Finset.sum_comm
    _ = ∑ r : Fin ℓ, (c (a r) - c (b r)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_sub_distrib, hsingle (a r), hsingle (b r)]
    _ = (∑ r : Fin ℓ, c (a r)) - (∑ r : Fin ℓ, c (b r)) := Finset.sum_sub_distrib _ _

private lemma addOrderOf_ge_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    {g : G} (hg : g ≠ 0) : (Fintype.card G).minFac ≤ addOrderOf g := by
  have hne1 : addOrderOf g ≠ 1 := fun h1 ↦ hg (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hpos : 0 < addOrderOf g := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  exact Nat.minFac_le_of_dvd (by omega) addOrderOf_dvd_card

private lemma exists_tuple_of_multiset_subset {G : Type*} [AddCommMonoid G] {k ℓ : ℕ}
    (A : Finset G) (e : A ≃ Fin k) (φ : G → ℤ) (w : Fin k → ℤ)
    (hφ_z : ∀ i : Fin k, φ (e.symm i : G) = w i)
    (s : Multiset G) (hsA : ∀ ⦃x⦄, x ∈ s → x ∈ (A : Set G)) (hs : Multiset.card s = ℓ) :
    ∃ a : Fin ℓ → Fin k,
      s.sum = ∑ r : Fin ℓ, (e.symm (a r) : G) ∧
      (s.map φ).sum = ∑ r : Fin ℓ, w (a r) := by
  obtain ⟨L, hL⟩ := Quot.exists_rep s
  rw [Multiset.quot_mk_to_coe'] at hL
  subst hL
  have hlen : L.length = ℓ := by simpa using hs
  let a : Fin ℓ → Fin k := fun r ↦
    e ⟨L[r.val]'(by omega), hsA (Multiset.mem_coe.mpr (List.getElem_mem _))⟩
  have hza : ∀ r : Fin ℓ, (e.symm (a r) : G) = L[r.val]'(by omega) := fun r ↦ by
    simp [a]
  have hL_eq : L = List.ofFn (fun r : Fin ℓ ↦ (e.symm (a r) : G)) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_ofFn]
    exact (hza ⟨i, by omega⟩).symm
  refine ⟨a, ?_, ?_⟩
  · calc
      (L : Multiset G).sum = L.sum := Multiset.sum_coe L
      _ = (List.ofFn (fun r : Fin ℓ ↦ (e.symm (a r) : G))).sum := congrArg List.sum hL_eq
      _ = ∑ r : Fin ℓ, (e.symm (a r) : G) := List.sum_ofFn
  · calc
      ((L : Multiset G).map φ).sum = (L.map φ).sum := by
        rw [Multiset.map_coe, Multiset.sum_coe]
      _ = ((List.ofFn (fun r : Fin ℓ ↦ (e.symm (a r) : G))).map φ).sum := by
        rw [← hL_eq]
      _ = (List.ofFn (fun r : Fin ℓ ↦ w (a r))).sum := by
        rw [List.map_ofFn]
        congr 1
        ext r
        simp [Function.comp_apply, hφ_z]
      _ = ∑ r : Fin ℓ, w (a r) := List.sum_ofFn

private lemma exists_isAddFreimanIso_of_linearFunctional
    {G : Type*} [AddCommGroup G] [Fintype G] {k ℓ : ℕ} (A : Finset G) (e : A ≃ Fin k)
    (hℓ_pos : 1 ≤ ℓ) (hℓ_lt : ℓ < (Fintype.card G).minFac)
    (ψ : (Fin k → ℚ) →ₗ[ℚ] ℚ)
    (hrel : ∀ a b : Fin ℓ → Fin k,
      ∑ r : Fin ℓ, (e.symm (a r) : G) = ∑ r : Fin ℓ, (e.symm (b r) : G) →
        ψ (multiEdgeVecRat a b) = 0)
    (hnonrel : ∀ a b : Fin ℓ → Fin k,
      ∑ r : Fin ℓ, (e.symm (a r) : G) ≠ ∑ r : Fin ℓ, (e.symm (b r) : G) →
        ψ (multiEdgeVecRat a b) ≠ 0) :
    ∃ (B : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℤ) φ := by
  classical
  let z : Fin k → G := fun i ↦ (e.symm i : G)
  have hz_mem : ∀ i, z i ∈ A := fun i ↦ (e.symm i).property
  have hz_inj : Function.Injective z := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  let c : Fin k → ℚ := fun u ↦ ψ (Pi.single u 1)
  let D : ℕ := ∏ u : Fin k, (c u).den
  have hD_pos : 0 < D := Finset.prod_pos fun u _ ↦ (c u).pos
  let w : Fin k → ℤ := fun u ↦ (c u).num * ∏ v ∈ Finset.univ.erase u, ((c v).den : ℤ)
  have hw_cast : ∀ u : Fin k, (w u : ℚ) = (D : ℚ) * c u := by
    intro u
    have hD_eq : (D : ℚ) = ((c u).den : ℚ) * ∏ v ∈ Finset.univ.erase u, ((c v).den : ℚ) := by
      simp only [D, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ ((c v).den : ℚ)) (Finset.mem_univ u)]
    have hnum : c u * ((c u).den : ℚ) = ((c u).num : ℚ) := Rat.mul_den_eq_num (c u)
    rw [hD_eq, mul_comm ((c u).den : ℚ), mul_assoc, mul_comm ((c u).den : ℚ), hnum]
    simp [w, mul_comm]
  have hψ_eval : ∀ x : Fin k → ℚ, ψ x = ∑ u : Fin k, x u * c u := by
    intro x
    have hx : x = ∑ u : Fin k, x u • Pi.single u (1 : ℚ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hw_iff : ∀ a b : Fin ℓ → Fin k,
      (∑ r : Fin ℓ, w (a r) = ∑ r : Fin ℓ, w (b r)) ↔
        (∑ r : Fin ℓ, z (a r) = ∑ r : Fin ℓ, z (b r)) := by
    intro a b
    have hdiff_cast :
        (((∑ r : Fin ℓ, w (a r)) - (∑ r : Fin ℓ, w (b r)) : ℤ) : ℚ) =
          (D : ℚ) * ψ (multiEdgeVecRat a b) := by
      rw [hψ_eval, sum_mul_multiEdgeVecRat, mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [Int.cast_sub, Int.cast_sum, hw_cast]
    constructor
    · intro hweq
      by_contra hzne
      have hne0 : ψ (multiEdgeVecRat a b) ≠ 0 := hnonrel a b hzne
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have h0 : (((∑ r : Fin ℓ, w (a r)) - (∑ r : Fin ℓ, w (b r)) : ℤ) : ℚ) = 0 := by
        have : (∑ r : Fin ℓ, w (a r)) - (∑ r : Fin ℓ, w (b r)) = 0 := sub_eq_zero.mpr hweq
        simp [this]
      rw [hdiff_cast] at h0
      exact hne0 ((mul_eq_zero.mp h0).resolve_left hD0)
    · intro hzeq
      rw [hrel a b hzeq, mul_zero] at hdiff_cast
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hdiff_cast)
  have hw_inj : Function.Injective w := by
    intro i j hweq
    have hz_sum : ∑ _r : Fin ℓ, z i = ∑ _r : Fin ℓ, z j :=
      (hw_iff (fun _ ↦ i) (fun _ ↦ j)).mp (by simp [hweq])
    have hnsmul : ℓ • (z i - z j) = 0 := by
      rw [nsmul_sub]
      simpa using sub_eq_zero.mpr hz_sum
    have hz_eq : z i = z j := by
      by_contra hne
      have hdvd : addOrderOf (z i - z j) ∣ ℓ :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsmul
      have hle : addOrderOf (z i - z j) ≤ ℓ := Nat.le_of_dvd hℓ_pos hdvd
      have hp_le := addOrderOf_ge_minFac (sub_ne_zero.mpr hne)
      omega
    exact hz_inj hz_eq
  let φ : G → ℤ := fun g ↦ if hg : g ∈ A then w (e ⟨g, hg⟩) else 0
  have hφ_z : ∀ i : Fin k, φ (e.symm i : G) = w i := fun i ↦ by
    simp only [φ, (e.symm i).property, ↓reduceDIte]
    exact congrArg w (e.apply_symm_apply i)
  let B : Finset ℤ := Finset.univ.image w
  refine ⟨B, φ, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp only [φ, hx, ↓reduceDIte, B, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨e ⟨x, hx⟩, rfl⟩
  · intro x₁ hx₁ x₂ hx₂ hxeq
    simp only [Finset.mem_coe] at hx₁ hx₂
    simp only [φ, hx₁, hx₂, ↓reduceDIte] at hxeq
    exact congrArg Subtype.val (e.injective (hw_inj hxeq))
  · intro y hy
    simp only [Finset.mem_coe, B, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨z i, hz_mem i, hφ_z i⟩
  · intro s t hsA htA hs ht
    obtain ⟨a, hsa, hsφa⟩ := exists_tuple_of_multiset_subset A e φ w hφ_z s hsA hs
    obtain ⟨b, htb, htφb⟩ := exists_tuple_of_multiset_subset A e φ w hφ_z t htA ht
    rw [hsφa, htφb, hsa, htb]
    exact hw_iff a b

private lemma exists_fullRank_relSubmatrix
    {G : Type*} [AddCommGroup G] {k ℓ : ℕ} (hk : 2 ≤ k) (z : Fin k → G)
    (R : Finset (Fin k → ℚ))
    (hR : ∀ v ∈ R, ∃ p : (Fin ℓ → Fin k) × (Fin ℓ → Fin k),
      ∑ r : Fin ℓ, z (p.1 r) = ∑ r : Fin ℓ, z (p.2 r) ∧ multiEdgeVecRat p.1 p.2 = v)
    (v₀ : Fin k → ℚ) (hv₀_W : v₀ ∈ Submodule.span ℚ (R : Set (Fin k → ℚ))) :
    ∃ (m : ℕ) (pickPair : Fin m → (Fin ℓ → Fin k) × (Fin ℓ → Fin k))
      (col : Fin m → Fin k) (y : Fin m → ℚ),
      m ≤ k - 1 ∧
      Function.Injective col ∧
      (∀ t, ∑ r : Fin ℓ, z ((pickPair t).1 r) = ∑ r : Fin ℓ, z ((pickPair t).2 r)) ∧
      (Matrix.of (fun t ↦ multiEdgeVec (pickPair t).1 (pickPair t).2) |>.submatrix id col).det ≠ 0 ∧
      v₀ = ∑ t : Fin m, y t • fun u ↦
        (multiEdgeVec (pickPair t).1 (pickPair t).2 u : ℚ) := by
  classical
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (R : Set (Fin k → ℚ))
  have hW_lt_top : W < ⊤ := by
    let sumAll : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x ↦ ∑ u : Fin k, x u
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
    have hW_le_ker : W ≤ LinearMap.ker sumAll := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨p, _, rfl⟩ := hR v hv
      exact sum_multiEdgeVecRat p.1 p.2
    rw [lt_top_iff_ne_top]
    intro htop
    let e0 : Fin k := ⟨0, by omega⟩
    have hsum : sumAll (Pi.single e0 (1 : ℚ)) = 0 :=
      LinearMap.mem_ker.mp (hW_le_ker (htop ▸ Submodule.mem_top))
    have hsum1 : sumAll (Pi.single e0 (1 : ℚ)) = 1 := by simp [sumAll, Pi.single_apply]
    linarith
  have hfinrank_lt : Module.finrank ℚ W < k := by
    simpa [Module.finrank_pi] using Submodule.finrank_lt hW_lt_top.ne
  obtain ⟨B, hBR, hBspan, hBli⟩ := exists_linearIndependent ℚ (R : Set (Fin k → ℚ))
  let instFintypeB : Fintype B := (R.finite_toSet.subset hBR).fintype
  set m : ℕ := Fintype.card B
  have hm_eq : m = Module.finrank ℚ W := by
    have hsp : Submodule.span ℚ (Set.range ((↑) : B → Fin k → ℚ)) = W := by
      simpa [Subtype.range_coe_subtype] using hBspan
    rw [← hsp, finrank_span_eq_card hBli]
  have hm_le : m ≤ k - 1 := by omega
  let eB : B ≃ Fin m := Fintype.equivFin B
  let rowQ : Fin m → (Fin k → ℚ) := fun t ↦ (eB.symm t : Fin k → ℚ)
  have hrowQ_li : LinearIndependent ℚ rowQ := hBli.comp eB.symm eB.symm.injective
  have hrowQ_span : Submodule.span ℚ (Set.range rowQ) = W := by
    have hrange : Set.range rowQ = B := by
      ext x; simp only [rowQ, Set.mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eB.symm t).property, fun hx ↦ ⟨eB ⟨x, hx⟩, by simp⟩⟩
    exact hrange ▸ hBspan
  have hrowQ_memR : ∀ t : Fin m, rowQ t ∈ R := fun t ↦ hBR (eB.symm t).property
  let pickPair : Fin m → (Fin ℓ → Fin k) × (Fin ℓ → Fin k) := fun t ↦
    Classical.choose (hR (rowQ t) (hrowQ_memR t))
  have hpickPair_rel : ∀ t,
      ∑ r : Fin ℓ, z ((pickPair t).1 r) = ∑ r : Fin ℓ, z ((pickPair t).2 r) := fun t ↦
    (Classical.choose_spec (hR (rowQ t) (hrowQ_memR t))).1
  have hpickPair_eq : ∀ t, multiEdgeVecRat (pickPair t).1 (pickPair t).2 = rowQ t := fun t ↦
    (Classical.choose_spec (hR (rowQ t) (hrowQ_memR t))).2
  let M : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun t ↦
    multiEdgeVec (pickPair t).1 (pickPair t).2
  let MQ : Matrix (Fin m) (Fin k) ℚ := Matrix.of rowQ
  have hMQ_eq : M.map (Int.cast : ℤ → ℚ) = MQ := by
    ext t u; simp only [Matrix.map_apply, M, MQ, Matrix.of_apply]
    exact congrFun (hpickPair_eq t) u
  have hcol_span : Submodule.span ℚ (Set.range MQ.col) = ⊤ := by
    by_contra hne_top
    obtain ⟨f, hf_ne, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne_top)
    let cf : Fin m → ℚ := fun t ↦ f (Pi.single t 1)
    have hcf_ne : cf ≠ 0 := by
      intro hcf0; apply hf_ne; refine LinearMap.ext fun x ↦ ?_
      have hx : x = ∑ t : Fin m, x t • Pi.single t (1 : ℚ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht0 : cf t = 0 := congrFun hcf0 t
      simp only [cf] at ht0; simp [ht0]
    have hcomb : ∑ t : Fin m, cf t • rowQ t = 0 := by
      ext u
      have hfu := LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨u, rfl⟩))
      have hcol_eq : MQ.col u = ∑ t : Fin m, MQ t u • Pi.single t (1 : ℚ) := by
        ext t; simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
      rw [hcol_eq, map_sum] at hfu
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa [cf, MQ, smul_eq_mul, mul_comm] using hfu
    exact hcf_ne (funext (Fintype.linearIndependent_iff.mp hrowQ_li cf hcomb))
  obtain ⟨T, hT_sub, hT_span, hT_li⟩ := exists_linearIndependent ℚ (Set.range MQ.col)
  let instFintypeT : Fintype T := ((Set.finite_range MQ.col).subset hT_sub).fintype
  have hT_card : Fintype.card T = m := by
    have hsp : Submodule.span ℚ (Set.range ((↑) : T → Fin m → ℚ)) = ⊤ := by
      simpa [Subtype.range_coe_subtype, hT_span] using hcol_span
    have hfr := finrank_span_eq_card hT_li
    rw [hsp, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr
    exact hfr.symm
  let eT : T ≃ Fin m := Fintype.equivFinOfCardEq hT_card
  let col : Fin m → Fin k := fun j ↦ Classical.choose (hT_sub (eT.symm j).property)
  have hcol_spec : ∀ j : Fin m, MQ.col (col j) = (eT.symm j : Fin m → ℚ) :=
    fun j ↦ Classical.choose_spec (hT_sub (eT.symm j).property)
  have hcol_li : LinearIndependent ℚ (fun j : Fin m ↦ MQ.col (col j)) := by
    simpa [Function.comp_def, hcol_spec] using hT_li.comp eT.symm eT.symm.injective
  have hcol_inj : Function.Injective col := fun j₁ j₂ h ↦ by
    have hcol_eq : MQ.col (col j₁) = MQ.col (col j₂) := by rw [h]
    rw [hcol_spec j₁, hcol_spec j₂] at hcol_eq
    exact eT.symm.injective (Subtype.ext hcol_eq)
  let A : Matrix (Fin m) (Fin m) ℤ := M.submatrix id col
  let AQ : Matrix (Fin m) (Fin m) ℚ := MQ.submatrix id col
  have hAQ_eq : A.map (Int.cast : ℤ → ℚ) = AQ := by
    ext t j; simp only [A, AQ, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrArg (fun X : Matrix (Fin m) (Fin k) ℚ ↦ X t) hMQ_eq) (col j)
  have hAQ_det_ne : AQ.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col hcol_li)
  have hA_det_ne : A.det ≠ 0 := fun h0 ↦ hAQ_det_ne <| by
    have hdet : AQ.det = ((A.det : ℤ) : ℚ) := hAQ_eq ▸ ((Int.castRingHom ℚ).map_det A).symm
    rw [hdet, h0, Int.cast_zero]
  have hv₀_row : v₀ ∈ Submodule.span ℚ (Set.range rowQ) := by
    rw [hrowQ_span]; exact hv₀_W
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv₀_row
  have hv₀_eq : v₀ = ∑ t : Fin m, y t • fun u ↦ (M t u : ℚ) := by
    calc
      v₀ = ∑ t : Fin m, y t • rowQ t := hy.symm
      _ = ∑ t : Fin m, y t • fun u ↦ (M t u : ℚ) := by
            refine Finset.sum_congr rfl fun t _ ↦ congrArg (y t • ·) ?_
            ext u
            exact congrFun (hpickPair_eq t).symm u
  exact ⟨m, pickPair, col, y, hm_le, hcol_inj, hpickPair_rel, hA_det_ne, hv₀_eq⟩

private lemma contradiction_of_relSubmatrix
    {G : Type*} [AddCommGroup G] [Fintype G] {k ℓ m : ℕ} (z : Fin k → G)
    (hℓ_pos : 1 ≤ ℓ) (hpow_lt : ℓ ^ (k - 1) < (Fintype.card G).minFac)
    (hm_le : m ≤ k - 1) (pickPair : Fin m → (Fin ℓ → Fin k) × (Fin ℓ → Fin k))
    (col : Fin m → Fin k) (hcol_inj : Function.Injective col)
    (hpickPair_rel : ∀ t,
      ∑ r : Fin ℓ, z ((pickPair t).1 r) = ∑ r : Fin ℓ, z ((pickPair t).2 r))
    (p₀ : (Fin ℓ → Fin k) × (Fin ℓ → Fin k))
    (hp₀_ne : ∑ r : Fin ℓ, z (p₀.1 r) ≠ ∑ r : Fin ℓ, z (p₀.2 r))
    (y : Fin m → ℚ)
    (hA_det_ne : (Matrix.submatrix
      (Matrix.of fun t ↦ multiEdgeVec (pickPair t).1 (pickPair t).2) id col).det ≠ 0)
    (hy : multiEdgeVecRat p₀.1 p₀.2 = ∑ t : Fin m, y t • fun u ↦
      (multiEdgeVec (pickPair t).1 (pickPair t).2 u : ℚ)) :
    False := by
  let g : G := (∑ r : Fin ℓ, z (p₀.1 r)) - (∑ r : Fin ℓ, z (p₀.2 r))
  have hg_ne : g ≠ 0 := sub_ne_zero.mpr hp₀_ne
  let v₀_int : Fin k → ℤ := multiEdgeVec p₀.1 p₀.2
  let M : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun t ↦
    multiEdgeVec (pickPair t).1 (pickPair t).2
  let A : Matrix (Fin m) (Fin m) ℤ := M.submatrix id col
  let AQ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.cast : ℤ → ℚ)
  let c_int : Fin m → ℤ := Matrix.mulVec (Matrix.adjugate A.transpose) (v₀_int ∘ col)
  have hmul_sub : Matrix.mulVec AQ.transpose y = fun j ↦ ((v₀_int ∘ col) j : ℚ) := by
    ext j
    have hj := congrFun hy (col j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [Matrix.mulVec]
    calc
      dotProduct (AQ.transpose j) y
        = ∑ t : Fin m, y t * (M t (col j) : ℚ) := by
            rw [dotProduct]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [AQ, A, M, mul_comm]
      _ = multiEdgeVecRat p₀.1 p₀.2 (col j) := hj.symm
      _ = ((v₀_int ∘ col) j : ℚ) := rfl
  have hc_eq : (fun t ↦ (c_int t : ℚ)) = (A.det : ℚ) • y := by
    have hAQ_adj :
        Matrix.adjugate AQ.transpose =
          (Matrix.adjugate A.transpose).map (Int.cast : ℤ → ℚ) := by
      rw [← Matrix.transpose_map]
      exact ((Int.castRingHom ℚ).map_adjugate A.transpose).symm
    have hdet_cast : AQ.transpose.det = (A.det : ℚ) := by
      rw [Matrix.det_transpose]
      exact ((Int.castRingHom ℚ).map_det A).symm
    have h1 : (fun t ↦ (c_int t : ℚ)) =
        Matrix.mulVec (Matrix.adjugate AQ.transpose) (Matrix.mulVec AQ.transpose y) := by
      ext t
      rw [hmul_sub, hAQ_adj]
      simp only [c_int, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    rw [h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, hdet_cast]
  have hcomb_rat :
      (A.det : ℚ) • multiEdgeVecRat p₀.1 p₀.2 =
        ∑ t : Fin m, (c_int t : ℚ) • fun u ↦ (M t u : ℚ) := by
    conv_lhs => rw [hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hct : (c_int t : ℚ) = (A.det : ℚ) * y t := congrFun hc_eq t
    rw [smul_smul, ← hct]
    rfl
  have hcomb_int : A.det • v₀_int = ∑ t : Fin m, c_int t • M t := by
    ext u
    have hu := congrFun hcomb_rat u
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hu
    have hu_eq :
        (((A.det • v₀_int) u : ℤ) : ℚ) = (((∑ t : Fin m, c_int t • M t) u : ℤ) : ℚ) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Int.cast_mul, Int.cast_sum]
      simpa [multiEdgeVecRat, v₀_int, M] using hu
    exact Int.cast_injective hu_eq
  have hdet_g : A.det • g = 0 := by
    have hlhs : ∑ u : Fin k, (A.det • v₀_int) u • z u = A.det • g := by
      calc
        ∑ u : Fin k, (A.det • v₀_int) u • z u
          = ∑ u : Fin k, A.det • (v₀_int u • z u) :=
              Finset.sum_congr rfl fun u _ ↦ by simp [mul_smul]
        _ = A.det • ∑ u : Fin k, v₀_int u • z u := by rw [← Finset.smul_sum]
        _ = A.det • g := by rw [sum_smul_multiEdgeVec]
    have hrhs : ∑ u : Fin k, (∑ t : Fin m, c_int t • M t) u • z u = 0 := by
      calc
        ∑ u : Fin k, (∑ t : Fin m, c_int t • M t) u • z u
          = ∑ u : Fin k, ∑ t : Fin m, c_int t • (M t u • z u) :=
              Finset.sum_congr rfl fun u _ ↦ by
                simp [Finset.sum_apply, Finset.sum_smul, mul_smul]
        _ = ∑ t : Fin m, ∑ u : Fin k, c_int t • (M t u • z u) := Finset.sum_comm
        _ = ∑ t : Fin m, c_int t • ∑ u : Fin k, M t u • z u :=
              Finset.sum_congr rfl fun t _ ↦ Finset.smul_sum.symm
        _ = ∑ t : Fin m, c_int t • (0 : G) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have hMt : ∑ u : Fin k, M t u • z u = 0 := by
                simpa [M] using (sum_smul_multiEdgeVec z (pickPair t).1
                  (pickPair t).2).trans (sub_eq_zero.mpr (hpickPair_rel t))
              rw [hMt]
        _ = 0 := by simp
    rw [← hlhs, hcomb_int, hrhs]
  have hdvd_natAbs : addOrderOf g ∣ A.det.natAbs :=
    Int.natCast_dvd.mp (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdet_g)
  have hp_le_ord : (Fintype.card G).minFac ≤ addOrderOf g := addOrderOf_ge_minFac hg_ne
  have hord_le_det : addOrderOf g ≤ A.det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hA_det_ne) hdvd_natAbs
  have hdet_natAbs_le : A.det.natAbs ≤ ℓ ^ m := by
    let uRow : Fin m → Fin ℓ → Fin m → ℤ :=
      fun t r ↦ (Pi.single ((pickPair t).1 r) (1 : ℤ) - Pi.single ((pickPair t).2 r) 1) ∘ col
    refine Matrix.natAbs_det_le_pow_of_sum_isSignedEdgeVec A uRow ?_ ?_
    · intro t; ext j; simp [A, M, uRow, multiEdgeVec, Finset.sum_apply]
    · intro t r; exact (Matrix.isSignedEdgeVec_single_sub_single _ _).comp_injective hcol_inj
  have hpow_le : ℓ ^ m ≤ ℓ ^ (k - 1) := Nat.pow_le_pow_right hℓ_pos hm_le
  omega

private lemma exists_isAddFreimanIso_int_of_pow_lt_minFac_ge_two
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) {ℓ : ℕ}
    (hk : 2 ≤ #A) (hℓ : 2 ≤ ℓ) (hpow : ℓ ^ (#A - 1) < (Fintype.card G).minFac) :
    ∃ (B : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℤ) φ := by
  classical
  set k : ℕ := #A
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓ_lt : ℓ < (Fintype.card G).minFac := by
    have hle : ℓ ≤ ℓ ^ (k - 1) := Nat.le_self_pow (by omega) ℓ
    omega
  let e : A ≃ Fin k := A.equivFin
  let z : Fin k → G := fun i ↦ (e.symm i : G)
  let pairs : Finset ((Fin ℓ → Fin k) × (Fin ℓ → Fin k)) := Finset.univ
  let R : Finset (Fin k → ℚ) :=
    (pairs.filter fun p ↦ ∑ r : Fin ℓ, z (p.1 r) = ∑ r : Fin ℓ, z (p.2 r)).image
      fun p ↦ multiEdgeVecRat p.1 p.2
  let nonR : Finset (Fin k → ℚ) :=
    (pairs.filter fun p ↦ ∑ r : Fin ℓ, z (p.1 r) ≠ ∑ r : Fin ℓ, z (p.2 r)).image
      fun p ↦ multiEdgeVecRat p.1 p.2
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (R : Set (Fin k → ℚ))
  by_cases hcase : ∀ v ∈ nonR, v ∉ W
  · obtain ⟨ψ, hWψ, hψnonR⟩ := exists_linearMap_ker_le_and_ne_zero W nonR hcase
    refine exists_isAddFreimanIso_of_linearFunctional A e hℓ_pos hℓ_lt ψ ?_ ?_
    · intro a b hrel
      exact LinearMap.mem_ker.mp (hWψ (Submodule.subset_span (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩)))
    · intro a b hnonrel
      exact hψnonR _ (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonrel⟩, rfl⟩)
  · push Not at hcase
    obtain ⟨v₀, hv₀_nonR, hv₀_W⟩ := hcase
    obtain ⟨p₀, hp₀_mem, rfl⟩ := Finset.mem_image.mp hv₀_nonR
    have hp₀_ne : ∑ r : Fin ℓ, z (p₀.1 r) ≠ ∑ r : Fin ℓ, z (p₀.2 r) :=
      (Finset.mem_filter.mp hp₀_mem).2
    have hR : ∀ v ∈ R, ∃ p : (Fin ℓ → Fin k) × (Fin ℓ → Fin k),
        ∑ r : Fin ℓ, z (p.1 r) = ∑ r : Fin ℓ, z (p.2 r) ∧ multiEdgeVecRat p.1 p.2 = v := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨p, (Finset.mem_filter.mp hp).2, rfl⟩
    obtain ⟨m, pickPair, col, y, hm_le, hcol_inj, hpickPair_rel, hA_det_ne, hy⟩ :=
      exists_fullRank_relSubmatrix hk z R hR (multiEdgeVecRat p₀.1 p₀.2) hv₀_W
    exact False.elim (contradiction_of_relSubmatrix z hℓ_pos hpow hm_le pickPair col hcol_inj
      hpickPair_rel p₀ hp₀_ne y hA_det_ne hy)

private lemma exists_nat_of_isAddFreimanIso_int
    {G : Type*} [AddCommMonoid G] (A : Finset G) {ℓ : ℕ}
    {B : Finset ℤ} {φ : G → ℤ} (hφ : IsAddFreimanIso ℓ (A : Set G) (B : Set ℤ) φ) :
    ∃ (B' : Finset ℕ) (ψ : G → ℕ), IsAddFreimanIso ℓ (A : Set G) (B' : Set ℕ) ψ := by
  by_cases hne : A.Nonempty
  · have hBne : B.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨φ a, hφ.bijOn.mapsTo ha⟩
    set m : ℤ := B.min' hBne
    let ψ : G → ℕ := fun g ↦ (φ g - m).toNat
    let B' : Finset ℕ := B.image fun n ↦ (n - m).toNat
    have hm_le : ∀ x ∈ A, m ≤ φ x := fun x hx ↦ Finset.min'_le B (φ x) (hφ.bijOn.mapsTo hx)
    have hψ_cast : ∀ x ∈ A, (ψ x : ℤ) = φ x - m := fun x hx ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_le x hx))
    have hsum_cast : ∀ (s : Multiset G), (∀ ⦃x⦄, x ∈ s → x ∈ (A : Set G)) →
        Multiset.card s = ℓ → ((s.map ψ).sum : ℤ) = (s.map φ).sum - ℓ • m := by
      intro s hsA hs
      have hmap : (s.map ψ).map (Nat.cast : ℕ → ℤ) = s.map (fun x ↦ φ x - m) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x hx ↦ hψ_cast x (hsA hx)
      calc
        ((s.map ψ).sum : ℤ) = ((s.map ψ).map (Nat.cast : ℕ → ℤ)).sum :=
          Nat.cast_multiset_sum (s.map ψ)
        _ = (s.map (fun x ↦ φ x + (-m))).sum := by
          simpa [sub_eq_add_neg] using congrArg Multiset.sum hmap
        _ = (s.map φ).sum + (s.map (fun _ ↦ -m)).sum := Multiset.sum_map_add
        _ = (s.map φ).sum - ℓ • m := by
          simp [Multiset.map_const', hs, sub_eq_add_neg]
    refine ⟨B', ψ, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro x hx
      simp only [Finset.mem_coe, B', Finset.mem_image]
      exact ⟨φ x, hφ.bijOn.mapsTo hx, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hxeq
      have hcast : (ψ x₁ : ℤ) = (ψ x₂ : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hxeq
      rw [hψ_cast x₁ hx₁, hψ_cast x₂ hx₂] at hcast
      exact hφ.bijOn.injOn hx₁ hx₂ (sub_left_inj.mp hcast)
    · intro y hy
      simp only [Finset.mem_coe, B', Finset.mem_image] at hy
      obtain ⟨n, hnB, rfl⟩ := hy
      obtain ⟨x, hxA, rfl⟩ := hφ.bijOn.surjOn hnB
      exact ⟨x, hxA, rfl⟩
    · intro s t hsA htA hs ht
      have hcast_iff :
          (s.map ψ).sum = (t.map ψ).sum ↔ ((s.map ψ).sum : ℤ) = ((t.map ψ).sum : ℤ) := by
        exact_mod_cast Iff.rfl
      rw [hcast_iff, hsum_cast s hsA hs, hsum_cast t htA ht, sub_left_inj]
      exact hφ.map_sum_eq_map_sum hsA htA hs ht
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, fun _ ↦ 0, by simp⟩

end HigherOrderRectificationHelpers

namespace Finset

/-- When the Freiman order satisfies `ℓ ≤ 1` or the set has cardinality `#A ≤ 1`, any finite
subset `A` of a commutative additive monoid is Freiman `ℓ`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_le_one_or_card_le_one
    {G : Type*} [AddCommMonoid G] (A : Finset G) {ℓ : ℕ} (h : ℓ ≤ 1 ∨ #A ≤ 1) :
    ∃ (B : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℤ) φ := by
  classical
  rcases h with hℓ | hA
  · let e : A ≃ Fin #A := A.equivFin
    let φ : G → ℤ := fun x ↦ if hx : x ∈ A then ((e ⟨x, hx⟩ : ℕ) : ℤ) else 0
    let B : Finset ℤ := Finset.univ.image fun i : Fin #A ↦ ((i : ℕ) : ℤ)
    have hbij : Set.BijOn φ (A : Set G) (B : Set ℤ) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_coe] at hx ⊢
        simp only [φ, hx, ↓reduceDIte, B, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨e ⟨x, hx⟩, rfl⟩
      · intro x₁ hx₁ x₂ hx₂ hxeq
        simp only [Finset.mem_coe] at hx₁ hx₂
        simp only [φ, hx₁, hx₂, ↓reduceDIte, Nat.cast_inj] at hxeq
        exact congrArg Subtype.val (e.injective (Fin.ext hxeq))
      · intro y hy
        simp only [Finset.mem_coe, B, Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨i, rfl⟩ := hy
        refine ⟨(e.symm i : G), (e.symm i).property, ?_⟩
        simp [φ, (e.symm i).property]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl
    · exact ⟨B, φ, isAddFreimanIso_zero_iff.mpr hbij⟩
    · exact ⟨B, φ, isAddFreimanIso_one_iff.mpr hbij⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨∅, fun _ ↦ 0, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨{0}, fun _ ↦ 0, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · intro x hx; simp_all
      · intro x₁ hx₁ x₂ hx₂ _; simp_all
      · intro y hy; exact ⟨a, by simp, by simp_all⟩
      · intro s t hsA htA hs ht
        have hs_eq : s = Multiset.replicate ℓ a :=
          Multiset.eq_replicate.mpr ⟨hs, fun x hx ↦ by simpa using hsA hx⟩
        have ht_eq : t = Multiset.replicate ℓ a :=
          Multiset.eq_replicate.mpr ⟨ht, fun x hx ↦ by simpa using htA hx⟩
        subst hs_eq ht_eq
        simp

/-- **Lev's general-order rectification theorem**: any finite subset `A` of a finite abelian group
`G` satisfying `ℓ ^ (#A - 1) < (Fintype.card G).minFac` is Freiman `ℓ`-isomorphic to a finite
subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_pow_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) {ℓ : ℕ}
    (hpow : ℓ ^ (#A - 1) < (Fintype.card G).minFac) :
    ∃ (B : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℤ) φ := by
  by_cases hdeg : ℓ ≤ 1 ∨ #A ≤ 1
  · exact exists_isAddFreimanIso_int_of_le_one_or_card_le_one A hdeg
  · push Not at hdeg
    exact exists_isAddFreimanIso_int_of_pow_lt_minFac_ge_two A hdeg.2 hdeg.1 hpow

/-- **Lev's general-order rectification theorem** over `ℕ`: any finite subset `A` of a finite
abelian group `G` satisfying `ℓ ^ (#A - 1) < (Fintype.card G).minFac` is Freiman `ℓ`-isomorphic to
a finite subset of `ℕ`. -/
theorem exists_isAddFreimanIso_nat_of_pow_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) {ℓ : ℕ}
    (hpow : ℓ ^ (#A - 1) < (Fintype.card G).minFac) :
    ∃ (B : Finset ℕ) (φ : G → ℕ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℕ) φ := by
  obtain ⟨B, φ, hφ⟩ := exists_isAddFreimanIso_int_of_pow_lt_minFac A hpow
  exact exists_nat_of_isAddFreimanIso_int A hφ

/-- Uniform prime-divisor form of **Lev's rectification theorem**: if `A` is a finite subset of a
finite abelian group `G`, `ℓ ≤ #A`, and every prime factor `p` of `Fintype.card G` satisfies
`#A ^ #A < p`, then `A` is Freiman `ℓ`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_self_pow_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) {ℓ : ℕ}
    (hℓ : ℓ ≤ #A) (hp : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → #A ^ #A < p) :
    ∃ (B : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℤ) φ := by
  by_cases hdeg : ℓ ≤ 1 ∨ #A ≤ 1
  · exact exists_isAddFreimanIso_int_of_le_one_or_card_le_one A hdeg
  · push Not at hdeg
    have hcard_ge : 2 ≤ Fintype.card G := le_trans (by omega : 2 ≤ #A) (Finset.card_le_univ A)
    have hmin_prime : (Fintype.card G).minFac.Prime := Nat.minFac_prime (by omega)
    have hself_lt : #A ^ #A < (Fintype.card G).minFac :=
      hp _ hmin_prime (Nat.minFac_dvd _)
    have hpow_le : ℓ ^ (#A - 1) ≤ #A ^ #A :=
      le_trans (Nat.pow_le_pow_left hℓ (#A - 1))
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le #A 1))
    exact exists_isAddFreimanIso_int_of_pow_lt_minFac A (lt_of_le_of_lt hpow_le hself_lt)

/-- Uniform prime-divisor form of **Lev's rectification theorem** over `ℕ`: if `ℓ ≤ #A` and every
prime factor `p` of `Fintype.card G` satisfies `#A ^ #A < p`, then `A` is Freiman `ℓ`-isomorphic
to a finite subset of `ℕ`. -/
theorem exists_isAddFreimanIso_nat_of_self_pow_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) {ℓ : ℕ}
    (hℓ : ℓ ≤ #A) (hp : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → #A ^ #A < p) :
    ∃ (B : Finset ℕ) (φ : G → ℕ), IsAddFreimanIso ℓ (A : Set G) (B : Set ℕ) φ := by
  obtain ⟨B, φ, hφ⟩ := exists_isAddFreimanIso_int_of_self_pow_lt_minFac A hℓ hp
  exact exists_nat_of_isAddFreimanIso_int A hφ

end Finset

namespace ZMod

/-- **Lev rectification in prime cyclic groups**: any finite subset `A` of `ZMod p` (with `p`
prime) satisfying `ℓ ^ (#A - 1) < p` is Freiman `ℓ`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_pow_lt_prime
    {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) {ℓ : ℕ}
    (hpow : ℓ ^ (#A - 1) < p) :
    ∃ (B : Finset ℤ) (φ : ZMod p → ℤ),
      IsAddFreimanIso ℓ (A : Set (ZMod p)) (B : Set ℤ) φ := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hminFac : (Fintype.card (ZMod p)).minFac = p := by
    rw [ZMod.card p]
    exact hp.minFac_eq
  have hpow' : ℓ ^ (#A - 1) < (Fintype.card (ZMod p)).minFac := by
    rwa [hminFac]
  exact Finset.exists_isAddFreimanIso_int_of_pow_lt_minFac A hpow'

/-- **Lev rectification in cyclic groups `ZMod k`**: for any `k ≠ 0`, any finite subset `A` of
`ZMod k`, and any order `ℓ ≤ #A`, if every prime divisor `p` of `k` satisfies `#A ^ #A < p`, then
`A` is Freiman `ℓ`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_prime_factors_gt
    {k : ℕ} [NeZero k] (A : Finset (ZMod k)) {ℓ : ℕ} (hℓ : ℓ ≤ #A)
    (hp : ∀ p : ℕ, p.Prime → p ∣ k → #A ^ #A < p) :
    ∃ (B : Finset ℤ) (φ : ZMod k → ℤ),
      IsAddFreimanIso ℓ (A : Set (ZMod k)) (B : Set ℤ) φ := by
  refine Finset.exists_isAddFreimanIso_int_of_self_pow_lt_minFac A hℓ ?_
  simpa [ZMod.card k] using hp

/-- The subset `{0, 1, 2} ⊆ ZMod 5` (satisfying `2 ^ (3 - 1) = 4 < 5`) is Freiman `2`-isomorphic
to `{0, 1, 2} ⊆ ℤ` via the canonical representative map `x ↦ (x.val : ℤ)`. -/
theorem isAddFreimanIso_two_int_five :
    IsAddFreimanIso 2 (({0, 1, 2} : Finset (ZMod 5)) : Set (ZMod 5))
      (({0, 1, 2} : Finset ℤ) : Set ℤ) (fun x ↦ (x.val : ℤ)) := by
  have hval_le : ∀ x ∈ ({0, 1, 2} : Finset (ZMod 5)), x.val ≤ 2 := by
    decide
  refine isAddFreimanIso_two.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> decide
  · intro x₁ _ x₂ _ h
    exact ZMod.val_injective 5 (Int.ofNat.inj h)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  · intro a ha b hb c hc d hd
    simp only [Finset.mem_coe] at ha hb hc hd
    have ha_le := hval_le a ha
    have hb_le := hval_le b hb
    have hc_le := hval_le c hc
    have hd_le := hval_le d hd
    have hab : (a + b).val = a.val + b.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    have hcd : (c + d).val = c.val + d.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro h
      have hnat : a.val + b.val = c.val + d.val := by omega
      exact ZMod.val_injective 5 (by omega)
    · intro h
      have hnat : a.val + b.val = c.val + d.val := by
        rw [← hab, ← hcd, h]
      omega

/-- **Order-separation sharpness witness**: the subset `{0, 1, 2} ⊆ ZMod 5` (where
`3 ^ (3 - 1) = 9 > 5`) is not Freiman `3`-isomorphic to any subset of `ℤ`. -/
theorem not_exists_isAddFreimanIso_three_int_five :
    ¬ ∃ (B : Set ℤ) (φ : ZMod 5 → ℤ),
      IsAddFreimanIso 3 (({0, 1, 2} : Finset (ZMod 5)) : Set (ZMod 5)) B φ := by
  rintro ⟨B, φ, hφ⟩
  let S : Set (ZMod 5) := (({0, 1, 2} : Finset (ZMod 5)) : Set (ZMod 5))
  have h0 : (0 : ZMod 5) ∈ S := by decide
  have h1 : (1 : ZMod 5) ∈ S := by decide
  have h2 : (2 : ZMod 5) ∈ S := by decide
  have eq1 :
      ((0 ::ₘ 0 ::ₘ {2} : Multiset (ZMod 5)).map φ).sum =
        ((0 ::ₘ 1 ::ₘ {1} : Multiset (ZMod 5)).map φ).sum := by
    refine (hφ.map_sum_eq_map_sum ?_ ?_ (by simp) (by simp)).mpr (by decide)
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  have eq2 :
      ((0 ::ₘ 0 ::ₘ {0} : Multiset (ZMod 5)).map φ).sum =
        ((1 ::ₘ 2 ::ₘ {2} : Multiset (ZMod 5)).map φ).sum := by
    refine (hφ.map_sum_eq_map_sum ?_ ?_ (by simp) (by simp)).mpr (by decide)
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact h0
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] at eq1 eq2
  have hφ01 : φ 0 = φ 1 := by omega
  have h01 : (0 : ZMod 5) = 1 := hφ.bijOn.injOn h0 h1 hφ01
  exact absurd h01 (by decide)

/-- Combined sharpness statement for Lev's higher-order rectification bound: `{0, 1, 2} ⊆ ZMod 5`
is Freiman `2`-rectifiable over `ℤ` (`2 ^ (3 - 1) = 4 < 5`) yet not Freiman `3`-rectifiable over
`ℤ` (`3 ^ (3 - 1) = 9 > 5`). -/
theorem isAddFreimanIso_two_int_five_and_not_three :
    IsAddFreimanIso 2 (({0, 1, 2} : Finset (ZMod 5)) : Set (ZMod 5))
      (({0, 1, 2} : Finset ℤ) : Set ℤ) (fun x ↦ (x.val : ℤ)) ∧
    ¬ ∃ (B : Set ℤ) (φ : ZMod 5 → ℤ),
      IsAddFreimanIso 3 (({0, 1, 2} : Finset (ZMod 5)) : Set (ZMod 5)) B φ :=
  ⟨isAddFreimanIso_two_int_five, not_exists_isAddFreimanIso_three_int_five⟩

end ZMod
