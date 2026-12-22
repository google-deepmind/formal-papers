module

public import PaperLib.Analysis.Normed.ProjectionRigidity.FiniteMeanErgodic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Degree-6 Perturbed Euclidean Norms, Six-Fold Polarization, and Projection Obstructions

This module develops the degree-`6` perturbed Euclidean spaces
`PaperLib.NormedSpace.DegreeSixSpace`, their six-fold multilinear polarization
`PaperLib.NormedSpace.polarSixPerturbed`, and the first-order polarization obstruction for
`1`-complemented subspaces:

1. **Degree-6 perturbed Euclidean norms (`lem:dsix-energy-norm`):** Given vectors
   `a : Q → EuclideanSpace ℝ (Fin n)` indexed by a finite type `Q` and nonnegative weights
   `t : Q → ℝ≥0`, `PaperLib.NormedSpace.DegreeSixSpace a t` is an opaque type synonym for
   `EuclideanSpace ℝ (Fin n)` endowed with the degree-`6` norm
   `‖x‖_t = (‖x‖₂⁶ + ∑ q, t q * ⟪a q, x⟫_ℝ⁶)^(1/6)`. The triangle inequality is proved via an
   isometric embedding into `PiLp 6 (fun _ : Option Q ↦ ℝ)`. Norm comparisons yield the
   continuous linear equivalence `PaperLib.NormedSpace.degreeSixCLE a t` and explicit upper bounds
   on the Banach–Mazur distance
   `TauCeti.banachMazurDist ℝ (DegreeSixSpace a t) (EuclideanSpace ℝ (Fin n))`.
2. **Multilinear polarization & six-fold polarization (`lem:dsix-multilinear-pol`,
   `lem:dsix-sixfold-pol`):** Using the alternating inclusion-exclusion polarization identity and
   zero-diagonal vanishing (`MultilinearMap.eq_zero_of_apply_const_eq_zero`) from
   `TauCeti.LinearAlgebra.Multilinear.Polarization`, symmetric multilinear maps admit a binomial
   expansion along lines `u + s • v` (`PaperLib.MultilinearMap.apply_add_smul_const`). This yields
   the symmetric `6`-linear forms `PaperLib.NormedSpace.polarSixEuclid`,
   `PaperLib.NormedSpace.polarSixProj`, and `PaperLib.NormedSpace.polarSixPerturbed` polarizing
   `PaperLib.NormedSpace.degreeSixEnergy`.
3. **Polarization obstruction for `1`-complemented subspaces (`prop:dsix-obstruction`):**
   If `M` is a `1`-complemented subspace of `DegreeSixSpace a t`, there exists a complementary
   subspace `K` (the kernel of a norm-one idempotent projection onto `M`) such that
   `polarSixPerturbed` vanishes on all `(u₀, u₁, u₂, u₃, u₄, v)` with `uᵣ ∈ M` and `v ∈ K`.

## Main declarations

- `PaperLib.MultilinearMap.factorial_smul_eq_sum_nonempty`,
  `PaperLib.MultilinearMap.apply_add_smul_const`: symmetric multilinear polarization over nonempty
  subsets and binomial expansion along `u + s • v`.
- `PaperLib.NormedSpace.degreeSixEnergy`, `PaperLib.NormedSpace.DegreeSixSpace`,
  `PaperLib.NormedSpace.toEuclidean`, `PaperLib.NormedSpace.ofEuclidean`: degree-`6` energy
  functional and diamond-free carrier type with algebraic linear equivalences to
  `EuclideanSpace ℝ (Fin n)`.
- `PaperLib.NormedSpace.instNormDegreeSixSpace`,
  `PaperLib.NormedSpace.instNormedAddCommGroupDegreeSixSpace`,
  `PaperLib.NormedSpace.instNormedSpaceDegreeSixSpace`: degree-`6` normed vector space structure
  on `DegreeSixSpace a t`.
- `PaperLib.NormedSpace.norm_toEuclidean_le`,
  `PaperLib.NormedSpace.norm_le_const_mul_norm_toEuclidean`,
  `PaperLib.NormedSpace.degreeSixCLE`, `PaperLib.NormedSpace.banachMazurDist_degreeSixSpace_le`,
  `PaperLib.NormedSpace.banachMazurDist_degreeSixSpace_lt`,
  `PaperLib.NormedSpace.exists_delta_banachMazurDist_degreeSixSpace_lt`: norm equivalence,
  continuous linear equivalence to Euclidean space, and Banach–Mazur distance bounds.
- `PaperLib.NormedSpace.polarSixEuclid`, `PaperLib.NormedSpace.polarSixProj`,
  `PaperLib.NormedSpace.polarSixPerturbed`, `PaperLib.NormedSpace.polarSixPerturbed_diag`,
  `PaperLib.NormedSpace.degreeSixEnergy_add_smul`: symmetric `6`-linear polarizations of
  `degreeSixEnergy` and its binomial line expansion.
- `PaperLib.NormedSpace.polarSixPerturbed_eq_zero_of_isIdempotentElem`,
  `PaperLib.NormedSpace.polarSixPerturbed_eq_zero_of_isOneComplemented`: `5`-fold polarization
  obstruction on `1`-complemented subspaces and norm-one idempotent projections.
- `PaperLib.NormedSpace.polarSixPerturbed_witness_fin_three`: concrete `3`-dimensional witness.

## References

* Tomasz Kobos, *Finite-dimensional normed spaces without small-norm hyperplane projections*,
  arXiv:2610.09113 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Module Set
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace PaperLib

/-! ### Symmetric multilinear polarization and binomial expansion -/

namespace MultilinearMap

section Polarization

variable {R M N ι : Type*}

/-- **Multilinear polarization identity for symmetric maps.** For a symmetric multilinear map `f`
over a nonempty finite index type `ι`, `(#ι)! • f m` equals the alternating sum of diagonal values
`f (fun _ ↦ ∑ i ∈ I, m i)` over nonempty subsets `I ⊆ ι`. -/
theorem factorial_smul_eq_sum_nonempty
    [Ring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Fintype ι] [Nonempty ι] (f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N)
    (hsymm : ∀ (σ : Equiv.Perm ι) (m : ι → M), f (fun i ↦ m (σ i)) = f m) (m : ι → M) :
    ((Fintype.card ι).factorial : R) • f m =
      ∑ I ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : R) ^ (Fintype.card ι - #I) • f (fun _ ↦ ∑ i ∈ I, m i) := by
  classical
  have hpol := f.sum_neg_one_pow_card_smul_apply_sum_compl m
  have hrhs : ∑ σ : Equiv.Perm ι, f (fun i ↦ m (σ i)) =
      ((Fintype.card ι).factorial : R) • f m := by
    simp_rw [hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Nat.cast_smul_eq_nsmul]
  rw [hrhs] at hpol
  rw [← hpol]
  let eCompl : Finset ι ≃ Finset ι :=
    ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have hcompl :
      ∑ S : Finset ι, (-1 : R) ^ #S • f (fun _ ↦ ∑ i ∈ Sᶜ, m i) =
        ∑ I : Finset ι, (-1 : R) ^ (Fintype.card ι - #I) • f (fun _ ↦ ∑ i ∈ I, m i) := by
    refine Fintype.sum_equiv eCompl _ _ fun S ↦ ?_
    have hcard : #S = Fintype.card ι - #Sᶜ := by
      simpa [compl_compl] using Finset.card_compl Sᶜ
    simp only [eCompl, Equiv.coe_fn_mk, hcard]
  rw [hcompl]
  have hempty : ((-1 : R) ^ (Fintype.card ι - #(∅ : Finset ι)) •
      f (fun _ ↦ ∑ i ∈ (∅ : Finset ι), m i)) = 0 := by
    have hf0 : f (fun _ ↦ 0) = 0 := by
      change f 0 = 0
      exact f.map_zero
    simp [hf0]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset ι))
    (fun I ↦ (-1 : R) ^ (Fintype.card ι - #I) • f (fun _ ↦ ∑ i ∈ I, m i))
    (Finset.mem_univ ∅)
  rw [hempty, zero_add] at hsplit
  rw [← hsplit]
  congr 1
  ext I
  simp

/-- **Binomial expansion along affine lines for symmetric multilinear maps.** If
`f : (Fin k → M) →ₘₗ[R] N` is symmetric over a commutative semiring `R`, then for all `u v : M`
and `s : R`, `f (fun _ ↦ u + s • v)` expands as the binomial sum over `r ∈ Finset.range (k + 1)`
of `(k.choose r * s ^ r) • f (u, …, u, v, …, v)` with `k - r` copies of `u` and `r` copies of
`v`. -/
theorem apply_add_smul_const
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {k : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N)
    (hsymm : ∀ (σ : Equiv.Perm (Fin k)) (m : Fin k → M), f (fun i ↦ m (σ i)) = f m)
    (u v : M) (s : R) :
    f (fun _ ↦ u + s • v) =
      ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : R) * s ^ r) •
          f (fun i : Fin k ↦ if (i : ℕ) < k - r then u else v) := by
  classical
  have hadd_fn : (fun _ : Fin k ↦ u + s • v) = (fun _ : Fin k ↦ s • v) + (fun _ : Fin k ↦ u) := by
    ext i
    exact add_comm u (s • v)
  rw [hadd_fn, f.map_add_univ]
  have hterm : ∀ S : Finset (Fin k),
      f (S.piecewise (fun _ ↦ s • v) (fun _ ↦ u)) =
        s ^ #S • f (fun i : Fin k ↦ if (i : ℕ) < k - #S then u else v) := by
    intro S
    have hpiece : S.piecewise (fun _ ↦ s • v) (fun _ ↦ u) =
        fun i : Fin k ↦ (if i ∈ S then s else 1) • (if i ∈ S then v else u) := by
      ext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hpiece, f.map_smul_univ]
    have hprod : (∏ i : Fin k, if i ∈ S then s else (1 : R)) = s ^ #S := by
      simp [Finset.prod_const]
    simp only [RingHom.id_apply]; rw [hprod]
    congr 1
    let T : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ¬ ((i : ℕ) < k - #S))
    have hcard_lt : #{i : Fin k | (i : ℕ) < k - #S} = k - #S := by
      have hmap : Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < k - #S) =
          Finset.map ⟨fun j : Fin (k - #S) ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le k #S)⟩,
            fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, hj⟩
          rw [← hj]
          exact j.isLt
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcardT : #T = #S := by
      have hsum : #{i : Fin k | (i : ℕ) < k - #S} + #T = k := by
        simpa [T, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun i : Fin k ↦ (i : ℕ) < k - #S)
      have hle : #S ≤ k := by simpa using Finset.card_le_univ S
      omega
    have hcardTc : Fintype.card {i : Fin k // i ∉ T} = Fintype.card {i : Fin k // i ∉ S} := by
      simp only [Fintype.card_coe, ← Finset.mem_compl, Finset.card_compl, hcardT]
    let eIn : {i : Fin k // i ∈ T} ≃ {i : Fin k // i ∈ S} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcardT)
    let eOut : {i : Fin k // i ∉ T} ≃ {i : Fin k // i ∉ S} :=
      Fintype.equivOfCardEq hcardTc
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sumCompl (· ∈ T)).symm.trans ((eIn.sumCongr eOut).trans (Equiv.sumCompl (· ∈ S)))
    have hσ_mem : ∀ i : Fin k, σ i ∈ S ↔ ¬ ((i : ℕ) < k - #S) := by
      intro i
      by_cases hi : i ∈ T
      · have hmem : σ i = (eIn ⟨i, hi⟩).val := by
          simp [σ, Equiv.sumCompl, hi]
        have hTmem : ¬ ((i : ℕ) < k - #S) := (Finset.mem_filter.1 hi).2
        rw [hmem]
        exact ⟨fun _ ↦ hTmem, fun _ ↦ (eIn ⟨i, hi⟩).property⟩
      · have hmem : σ i = (eOut ⟨i, hi⟩).val := by
          simp [σ, Equiv.sumCompl, hi]
        have hTnot : (i : ℕ) < k - #S := by
          by_contra hnot
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hnot⟩)
        rw [hmem]
        exact ⟨fun hS ↦ absurd hS (eOut ⟨i, hi⟩).property, fun hnot ↦ absurd hTnot hnot⟩
    let target : Fin k → M := fun j ↦ if (j : ℕ) < k - #S then u else v
    have hrew : (fun i : Fin k ↦ if i ∈ S then v else u) = fun i : Fin k ↦ target (σ.symm i) := by
      ext i
      dsimp [target]
      by_cases hi : i ∈ S
      · have hnot : ¬ ((σ.symm i : ℕ) < k - #S) := by
          rw [← hσ_mem (σ.symm i), σ.apply_symm_apply]
          exact hi
        simp [hi, hnot]
      · have hlt : (σ.symm i : ℕ) < k - #S := by
          by_contra hnot
          have hmem : i ∈ S := by
            rw [← σ.apply_symm_apply i]
            exact (hσ_mem (σ.symm i)).2 hnot
          exact hi hmem
        simp [hi, hlt]
    rw [hrew, hsymm σ.symm target]
  simp_rw [hterm]
  have hgroup :
      (∑ S : Finset (Fin k),
        s ^ #S • f (fun i : Fin k ↦ if (i : ℕ) < k - #S then u else v)) =
      ∑ r ∈ Finset.range (k + 1),
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
          s ^ r • f (fun i : Fin k ↦ if (i : ℕ) < k - r then u else v) := by
    rw [← Finset.powerset_univ]
    have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
        (fun r ↦ Finset.powersetCard r (Finset.univ : Finset (Fin k))) := by
      intro r _ r' _ hne
      refine Finset.disjoint_left.2 fun S h1 h2 ↦ hne ?_
      exact (Finset.mem_powersetCard.1 h1).2.symm.trans (Finset.mem_powersetCard.1 h2).2
    have hcover : (Finset.univ : Finset (Fin k)).powerset =
        (Finset.range (k + 1)).biUnion
          (fun r ↦ Finset.powersetCard r (Finset.univ : Finset (Fin k))) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, true_and, true_iff]
      exact ⟨#S, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    rw [hcover, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.1 hS).2]
  rw [hgroup]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R, smul_smul]

end Polarization

end MultilinearMap

/-! ### Degree-6 perturbed Euclidean spaces -/

namespace NormedSpace

section Energy

variable {n : ℕ} {Q : Type*} [Fintype Q]

/-- The **degree-6 perturbed Euclidean energy** on `EuclideanSpace ℝ (Fin n)` associated with
vectors `a : Q → EuclideanSpace ℝ (Fin n)` and real weights `t : Q → ℝ`:
`F_t(x) = ‖x‖^6 + ∑ q, t q * ⟪a q, x⟫_ℝ^6`. -/
noncomputable def degreeSixEnergy (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 6 + ∑ q : Q, t q * ⟪a q, x⟫_ℝ ^ 6

/-- Defining formula for `NormedSpace.degreeSixEnergy`. -/
theorem degreeSixEnergy_def (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    degreeSixEnergy a t x = ‖x‖ ^ 6 + ∑ q : Q, t q * ⟪a q, x⟫_ℝ ^ 6 :=
  (rfl)

@[simp]
theorem degreeSixEnergy_zero (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) :
    degreeSixEnergy a t 0 = 0 := by
  simp [degreeSixEnergy_def]

@[simp]
theorem degreeSixEnergy_neg (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    degreeSixEnergy a t (-x) = degreeSixEnergy a t x := by
  simp [degreeSixEnergy_def, (by decide : Even 6).neg_pow]

/-- Degree-`6` homogeneity of `degreeSixEnergy` under scalar multiplication. -/
theorem degreeSixEnergy_smul (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    degreeSixEnergy a t (c • x) = c ^ 6 * degreeSixEnergy a t x := by
  rw [degreeSixEnergy_def, degreeSixEnergy_def, norm_smul, mul_pow,
    Real.norm_eq_abs, (by decide : Even 6).pow_abs, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [inner_smul_right, mul_pow]
  ring

/-- Nonnegativity of `degreeSixEnergy` when all weights `t q` are nonnegative. -/
theorem degreeSixEnergy_nonneg {a : Q → EuclideanSpace ℝ (Fin n)} {t : Q → ℝ}
    (ht : ∀ q, 0 ≤ t q) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ degreeSixEnergy a t x := by
  rw [degreeSixEnergy_def]
  refine add_nonneg (pow_nonneg (norm_nonneg x) 6) (Finset.sum_nonneg fun q _ ↦ ?_)
  exact mul_nonneg (ht q) ((by decide : Even 6).pow_nonneg _)

/-- Lower comparison `‖x‖ ^ 6 ≤ degreeSixEnergy a t x` for nonnegative weights. -/
theorem norm_pow_six_le_degreeSixEnergy {a : Q → EuclideanSpace ℝ (Fin n)} {t : Q → ℝ}
    (ht : ∀ q, 0 ≤ t q) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 6 ≤ degreeSixEnergy a t x := by
  rw [degreeSixEnergy_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ ?_)
  exact mul_nonneg (ht q) ((by decide : Even 6).pow_nonneg _)

/-- Definiteness of `degreeSixEnergy` for nonnegative weights. -/
theorem degreeSixEnergy_eq_zero_iff {a : Q → EuclideanSpace ℝ (Fin n)} {t : Q → ℝ}
    (ht : ∀ q, 0 ≤ t q) (x : EuclideanSpace ℝ (Fin n)) :
    degreeSixEnergy a t x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hnorm6 : ‖x‖ ^ 6 ≤ 0 := (norm_pow_six_le_degreeSixEnergy ht x).trans_eq h
  have hnorm0 : ‖x‖ ^ 6 = 0 := le_antisymm hnorm6 (pow_nonneg (norm_nonneg x) 6)
  have hnorm : ‖x‖ = 0 := by
    by_contra hne
    exact pow_ne_zero 6 hne hnorm0
  exact norm_eq_zero.1 hnorm

/-- Upper comparison for `degreeSixEnergy` with nonnegative weights via Cauchy–Schwarz. -/
theorem degreeSixEnergy_le {a : Q → EuclideanSpace ℝ (Fin n)} {t : Q → ℝ}
    (ht : ∀ q, 0 ≤ t q) (x : EuclideanSpace ℝ (Fin n)) :
    degreeSixEnergy a t x ≤ (1 + ∑ q : Q, t q * ‖a q‖ ^ 6) * ‖x‖ ^ 6 := by
  rw [degreeSixEnergy_def, add_mul, one_mul, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun q _ ↦ ?_)
  have hcs : |⟪a q, x⟫_ℝ| ≤ ‖a q‖ * ‖x‖ := abs_real_inner_le_norm (a q) x
  have hpow : ⟪a q, x⟫_ℝ ^ 6 ≤ (‖a q‖ * ‖x‖) ^ 6 := by
    rw [← (by decide : Even 6).pow_abs ⟪a q, x⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 6
  have hmul : t q * ⟪a q, x⟫_ℝ ^ 6 ≤ t q * (‖a q‖ * ‖x‖) ^ 6 :=
    mul_le_mul_of_nonneg_left hpow (ht q)
  simpa only [mul_pow, mul_assoc] using hmul

end Energy

section SpaceDef

/-- The **degree-6 perturbed Euclidean space** associated with vectors
`a : Q → EuclideanSpace ℝ (Fin n)` and nonnegative weights `t : Q → ℝ≥0`. Defined as a `def` over
`EuclideanSpace ℝ (Fin n)` so typeclass synthesis never inherits the Euclidean norm or topology,
preventing metric/topology diamonds. -/
@[expose] def DegreeSixSpace {n : ℕ} {Q : Type*}
    (_a : Q → EuclideanSpace ℝ (Fin n)) (_t : Q → ℝ≥0) : Type :=
  EuclideanSpace ℝ (Fin n)

section Algebraic

variable {n : ℕ} {Q : Type*} (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ≥0)

instance instInhabitedDegreeSixSpace : Inhabited (DegreeSixSpace a t) :=
  inferInstanceAs (Inhabited (EuclideanSpace ℝ (Fin n)))

instance instAddCommGroupDegreeSixSpace : AddCommGroup (DegreeSixSpace a t) :=
  inferInstanceAs (AddCommGroup (EuclideanSpace ℝ (Fin n)))

instance instModuleDegreeSixSpace : Module ℝ (DegreeSixSpace a t) :=
  inferInstanceAs (Module ℝ (EuclideanSpace ℝ (Fin n)))

instance instModuleFiniteDegreeSixSpace : Module.Finite ℝ (DegreeSixSpace a t) :=
  inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin n)))

variable {a t}

/-- Canonical `ℝ`-linear equivalence from `DegreeSixSpace a t` to `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def toEuclidean : DegreeSixSpace a t ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := x
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (a t)

/-- Canonical `ℝ`-linear equivalence from `EuclideanSpace ℝ (Fin n)` to `DegreeSixSpace a t`. -/
@[expose] def ofEuclidean : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] DegreeSixSpace a t :=
  toEuclidean.symm

@[simp, grind =]
theorem toEuclidean_ofEuclidean (y : EuclideanSpace ℝ (Fin n)) :
    toEuclidean (ofEuclidean a t y) = y :=
  rfl

@[simp, grind =]
theorem ofEuclidean_toEuclidean (x : DegreeSixSpace a t) :
    ofEuclidean a t (toEuclidean x) = x :=
  rfl

@[simp]
theorem toEuclidean_symm :
    (toEuclidean (a := a) (t := t)).symm = ofEuclidean a t :=
  rfl

@[simp]
theorem ofEuclidean_symm :
    (ofEuclidean a t).symm = toEuclidean :=
  rfl

@[simp]
theorem finrank_degreeSixSpace :
    Module.finrank ℝ (DegreeSixSpace a t) = n :=
  toEuclidean.finrank_eq.trans finrank_euclideanSpace_fin

end Algebraic

end SpaceDef

section NormInstance

/-- Auxiliary embedding `EuclideanSpace ℝ (Fin n) → PiLp 6 (fun _ : Option Q ↦ ℝ)` sending
`none ↦ ‖x‖` and `some q ↦ (t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, x⟫_ℝ|`. -/
private noncomputable def toPiLpSix {n : ℕ} {Q : Type*}
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    PiLp 6 (fun _ : Option Q ↦ ℝ) :=
  WithLp.toLp 6 fun
    | none => ‖x‖
    | some q => (t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, x⟫_ℝ|

private theorem toPiLpSix_nonneg {n : ℕ} {Q : Type*}
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ≥0) (x : EuclideanSpace ℝ (Fin n))
    (j : Option Q) : 0 ≤ toPiLpSix a t x j := by
  cases j with
  | none => exact norm_nonneg x
  | some q => exact mul_nonneg (Real.rpow_nonneg (t q).coe_nonneg _) (abs_nonneg _)

private theorem norm_toPiLpSix_eq {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toPiLpSix a t x‖ = (degreeSixEnergy a (fun q ↦ (t q : ℝ)) x) ^ (1 / 6 : ℝ) := by
  have h16 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [PiLp.norm_eq_of_nat 6 (by norm_cast)]
  congr 1
  rw [Fintype.sum_option, degreeSixEnergy_def]
  congr 1
  · simp [toPiLpSix]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hnn : 0 ≤ (t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, x⟫_ℝ| :=
      toPiLpSix_nonneg a t x (some q)
    change ‖(t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, x⟫_ℝ|‖ ^ 6 = (t q : ℝ) * ⟪a q, x⟫_ℝ ^ 6
    rw [Real.norm_of_nonneg hnn, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (t q).coe_nonneg]
    norm_num [(by decide : Even 6).pow_abs ⟪a q, x⟫_ℝ]

private theorem norm_piLpSix_mono {Q : Type*} [Fintype Q]
    {u v : PiLp 6 (fun _ : Option Q ↦ ℝ)}
    (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) : ‖u‖ ≤ ‖v‖ := by
  have h16 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [PiLp.norm_eq_of_nat 6 (by norm_cast), PiLp.norm_eq_of_nat 6 (by norm_cast)]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 6) ?_
    (by norm_num)
  refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 6
  rw [Real.norm_of_nonneg (hu j), Real.norm_of_nonneg ((hu j).trans (huv j))]
  exact huv j

private theorem degreeSixEnergy_rpow_add_le {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ≥0) (x y : EuclideanSpace ℝ (Fin n)) :
    (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (x + y)) ^ (1 / 6 : ℝ) ≤
      (degreeSixEnergy a (fun q ↦ (t q : ℝ)) x) ^ (1 / 6 : ℝ) +
        (degreeSixEnergy a (fun q ↦ (t q : ℝ)) y) ^ (1 / 6 : ℝ) := by
  have h16 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [← norm_toPiLpSix_eq, ← norm_toPiLpSix_eq, ← norm_toPiLpSix_eq]
  refine le_trans ?_ (norm_add_le (toPiLpSix a t x) (toPiLpSix a t y))
  refine norm_piLpSix_mono (toPiLpSix_nonneg a t (x + y)) fun j ↦ ?_
  rw [PiLp.add_apply]
  cases j with
  | none => exact norm_add_le x y
  | some q =>
    change (t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, x + y⟫_ℝ| ≤
      (t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, x⟫_ℝ| + (t q : ℝ) ^ (1 / 6 : ℝ) * |⟪a q, y⟫_ℝ|
    rw [inner_add_right, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (t q).coe_nonneg _)

variable {n : ℕ} {Q : Type*} [Fintype Q]
  (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ≥0)

/-- The degree-`6` norm `‖x‖ = (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x)) ^ (1 / 6)`
on `DegreeSixSpace a t`. -/
noncomputable instance instNormDegreeSixSpace : Norm (DegreeSixSpace a t) where
  norm x := (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x)) ^ (1 / 6 : ℝ)

/-- Verification of `NormedSpace.Core ℝ (DegreeSixSpace a t)` for the degree-`6` norm. -/
theorem degreeSixNormedSpaceCore :
    NormedSpace.Core ℝ (DegreeSixSpace a t) where
  norm_nonneg x := Real.rpow_nonneg (degreeSixEnergy_nonneg (fun q ↦ (t q).coe_nonneg) _) _
  norm_smul c x := by
    change (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean (c • x))) ^ (1 / 6 : ℝ) =
      ‖c‖ * (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x)) ^ (1 / 6 : ℝ)
    rw [map_smul, degreeSixEnergy_smul, ← (by decide : Even 6).pow_abs c,
      Real.mul_rpow (pow_nonneg (abs_nonneg c) 6)
        (degreeSixEnergy_nonneg (fun q ↦ (t q).coe_nonneg) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
    norm_num [Real.norm_eq_abs]
  norm_triangle x y := by
    change (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean (x + y))) ^ (1 / 6 : ℝ) ≤
      (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x)) ^ (1 / 6 : ℝ) +
        (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean y)) ^ (1 / 6 : ℝ)
    rw [map_add]
    exact degreeSixEnergy_rpow_add_le a t (toEuclidean x) (toEuclidean y)
  norm_eq_zero_iff x := by
    change (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x)) ^ (1 / 6 : ℝ) = 0 ↔ x = 0
    have hnn := degreeSixEnergy_nonneg (a := a) (t := fun q ↦ (t q : ℝ))
      (fun q ↦ (t q).coe_nonneg) (toEuclidean x)
    rw [Real.rpow_eq_zero hnn (by norm_num), degreeSixEnergy_eq_zero_iff (fun q ↦ (t q).coe_nonneg)]
    exact toEuclidean.map_eq_zero_iff

/-- The `NormedAddCommGroup` structure on `DegreeSixSpace a t` induced solely from its degree-`6`
norm, avoiding any metric or topological diamonds with `EuclideanSpace ℝ (Fin n)`. -/
noncomputable instance instNormedAddCommGroupDegreeSixSpace :
    NormedAddCommGroup (DegreeSixSpace a t) :=
  NormedAddCommGroup.ofCore (degreeSixNormedSpaceCore a t)

/-- The real `NormedSpace` structure on `DegreeSixSpace a t` induced by its degree-`6` norm. -/
noncomputable instance instNormedSpaceDegreeSixSpace :
    NormedSpace ℝ (DegreeSixSpace a t) :=
  NormedSpace.ofCore (degreeSixNormedSpaceCore a t)

variable {a t}

/-- Defining formula for the norm on `DegreeSixSpace a t`. -/
theorem norm_degreeSixSpace_def (x : DegreeSixSpace a t) :
    ‖x‖ = (degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x)) ^ (1 / 6 : ℝ) :=
  (rfl)

/-- Raising the degree-`6` norm of `x : DegreeSixSpace a t` to the sixth power recovers
`degreeSixEnergy`. -/
@[simp, grind =]
theorem norm_pow_six_eq_degreeSixEnergy (x : DegreeSixSpace a t) :
    ‖x‖ ^ 6 = degreeSixEnergy a (fun q ↦ (t q : ℝ)) (toEuclidean x) := by
  rw [norm_degreeSixSpace_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (degreeSixEnergy_nonneg (fun q ↦ (t q).coe_nonneg) _)]
  norm_num

/-- Sixth power of the degree-`6` norm of `ofEuclidean a t y` equals `degreeSixEnergy a t y`. -/
theorem norm_ofEuclidean_pow_six (y : EuclideanSpace ℝ (Fin n)) :
    ‖ofEuclidean a t y‖ ^ 6 = degreeSixEnergy a (fun q ↦ (t q : ℝ)) y := by
  rw [norm_pow_six_eq_degreeSixEnergy, toEuclidean_ofEuclidean]

/-- The Euclidean norm of `toEuclidean x` is at most the degree-`6` norm of `x`. -/
theorem norm_toEuclidean_le (x : DegreeSixSpace a t) :
    ‖toEuclidean x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (norm_nonneg x) ?_
  rw [norm_pow_six_eq_degreeSixEnergy]
  exact norm_pow_six_le_degreeSixEnergy (fun q ↦ (t q).coe_nonneg) (toEuclidean x)

/-- Upper norm comparison between the degree-`6` norm and the Euclidean norm on
`DegreeSixSpace a t`. -/
theorem norm_le_const_mul_norm_toEuclidean (x : DegreeSixSpace a t) :
    ‖x‖ ≤ (1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ) * ‖toEuclidean x‖ := by
  have hC : 0 ≤ 1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun q _ ↦ mul_nonneg (t q).coe_nonneg (by positivity))
  refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) ?_
  rw [norm_pow_six_eq_degreeSixEnergy, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hC]
  norm_num [degreeSixEnergy_le (fun q ↦ (t q).coe_nonneg) (toEuclidean x)]

variable (a t)

/-- The canonical continuous `ℝ`-linear equivalence
`DegreeSixSpace a t ≃L[ℝ] EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def degreeSixCLE :
    DegreeSixSpace a t ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquivOfBounds toEuclidean 1
    ((1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ))
    (fun x ↦ by simpa using norm_toEuclidean_le x)
    (fun y ↦ by
      simpa [toEuclidean_symm] using norm_le_const_mul_norm_toEuclidean (ofEuclidean a t y))

@[simp, grind =]
theorem degreeSixCLE_apply (x : DegreeSixSpace a t) :
    degreeSixCLE a t x = toEuclidean x :=
  rfl

@[simp, grind =]
theorem degreeSixCLE_symm_apply (y : EuclideanSpace ℝ (Fin n)) :
    (degreeSixCLE a t).symm y = ofEuclidean a t y :=
  rfl

@[simp]
theorem toLinearEquiv_degreeSixCLE :
    (degreeSixCLE a t).toLinearEquiv = toEuclidean :=
  rfl

/-- Operator norm bound `‖degreeSixCLE a t‖ ≤ 1`. -/
theorem norm_degreeSixCLE_le :
    ‖(degreeSixCLE a t : DegreeSixSpace a t →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa using norm_toEuclidean_le x

/-- Operator norm bound for `(degreeSixCLE a t).symm`. -/
theorem norm_degreeSixCLE_symm_le :
    ‖((degreeSixCLE a t).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] DegreeSixSpace a t)‖ ≤
      (1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  simpa using norm_le_const_mul_norm_toEuclidean (ofEuclidean a t y)

/-- **Banach–Mazur distance upper bound for `DegreeSixSpace a t` (`lem:dsix-energy-norm`).** -/
theorem banachMazurDist_degreeSixSpace_le :
    TauCeti.banachMazurDist ℝ (DegreeSixSpace a t) (EuclideanSpace ℝ (Fin n)) ≤
      (1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ) := by
  refine (TauCeti.banachMazurDist_le (degreeSixCLE a t)).trans ?_
  calc ‖(degreeSixCLE a t : DegreeSixSpace a t →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ‖((degreeSixCLE a t).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] DegreeSixSpace a t)‖
      ≤ 1 * (1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ) :=
        mul_le_mul (norm_degreeSixCLE_le a t) (norm_degreeSixCLE_symm_le a t)
          (norm_nonneg _) zero_le_one
    _ = (1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ) := one_mul _

variable {a t}

/-- Strict Banach–Mazur distance bound `< 1 + ε` when the weighted norm sum
`∑ q, (t q : ℝ) * ‖a q‖ ^ 6` is strictly less than `(1 + ε) ^ 6 - 1`. -/
theorem banachMazurDist_degreeSixSpace_lt {ε : ℝ} (hε : 0 < ε)
    (ht : ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6 < (1 + ε) ^ 6 - 1) :
    TauCeti.banachMazurDist ℝ (DegreeSixSpace a t) (EuclideanSpace ℝ (Fin n)) < 1 + ε := by
  refine (banachMazurDist_degreeSixSpace_le a t).trans_lt ?_
  have hsum_lt : 1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6 < (1 + ε) ^ 6 := by linarith
  have h16 : (1 + ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6) ^ (1 / 6 : ℝ) <
      ((1 + ε) ^ 6) ^ (1 / 6 : ℝ) :=
    Real.rpow_lt_rpow (add_nonneg zero_le_one (Finset.sum_nonneg fun q _ ↦
      mul_nonneg (t q).coe_nonneg (by positivity))) hsum_lt (by norm_num)
  have hrhs : ((1 + ε) ^ 6) ^ (1 / 6 : ℝ) = 1 + ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rwa [hrhs] at h16

/-- Existence of a positive weight threshold `δ > 0` ensuring
`banachMazurDist ℝ (DegreeSixSpace a t) (EuclideanSpace ℝ (Fin n)) < 1 + ε` whenever
`∀ q, (t q : ℝ) < δ`. -/
theorem exists_delta_banachMazurDist_degreeSixSpace_lt (a : Q → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Q → ℝ≥0, (∀ q, (t q : ℝ) < δ) →
      TauCeti.banachMazurDist ℝ (DegreeSixSpace a t) (EuclideanSpace ℝ (Fin n)) < 1 + ε := by
  set S : ℝ := ∑ q : Q, ‖a q‖ ^ 6
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ pow_nonneg (norm_nonneg _) 6
  have hnum_pos : 0 < (1 + ε) ^ 6 - 1 := by
    have h1 : (1 : ℝ) < 1 + ε := lt_add_of_pos_right 1 hε
    have hpow : (1 : ℝ) ^ 6 < (1 + ε) ^ 6 := pow_lt_pow_left₀ h1 zero_le_one (by norm_num)
    linarith
  set δ : ℝ := ((1 + ε) ^ 6 - 1) / (S + 1)
  refine ⟨δ, div_pos hnum_pos (by linarith), fun t ht ↦ banachMazurDist_degreeSixSpace_lt hε ?_⟩
  have hle : ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6 ≤ δ * S := by
    calc ∑ q : Q, (t q : ℝ) * ‖a q‖ ^ 6
        ≤ ∑ q : Q, δ * ‖a q‖ ^ 6 := Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (ht q).le (pow_nonneg (norm_nonneg _) 6)
      _ = δ * S := by rw [← Finset.mul_sum]
  have hlt : δ * S < (1 + ε) ^ 6 - 1 := by
    dsimp [δ]
    calc (((1 + ε) ^ 6 - 1) / (S + 1)) * S
        = ((1 + ε) ^ 6 - 1) * (S / (S + 1)) := by ring
      _ < ((1 + ε) ^ 6 - 1) * 1 :=
        mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (lt_add_one S)) hnum_pos
      _ = (1 + ε) ^ 6 - 1 := mul_one _
  exact hle.trans_lt hlt

end NormInstance

/-! ### Six-fold polarization of the degree-6 energy -/

section SixFoldPolarization

private noncomputable def rawPolarSixEuclid (n : ℕ) :
    (Fin 6 → EuclideanSpace ℝ (Fin n)) →ₘₗ[ℝ] ℝ :=
  MultilinearMap.mk'
    (fun x ↦ ⟪x 0, x 1⟫_ℝ * ⟪x 2, x 3⟫_ℝ * ⟪x 4, x 5⟫_ℝ)
    (fun x i u v ↦ by
      fin_cases i <;>
        simp [inner_add_left, inner_add_right, add_mul, mul_add])
    (fun x i c u ↦ by
      fin_cases i <;>
        simp [inner_smul_left, inner_smul_right] <;>
        ring)

/-- The symmetric `6`-linear form `B₀` on `EuclideanSpace ℝ (Fin n)` polarizing `‖x‖^6`:
`(6!)⁻¹ ∑_{σ ∈ S_6} ⟪x_{σ 0}, x_{σ 1}⟫ ⟪x_{σ 2}, x_{σ 3}⟫ ⟪x_{σ 4}, x_{σ 5}⟫`. -/
noncomputable def polarSixEuclid (n : ℕ) :
    (Fin 6 → EuclideanSpace ℝ (Fin n)) →ₘₗ[ℝ] ℝ :=
  ((Nat.factorial 6 : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin 6), (rawPolarSixEuclid n).domDomCongr σ

/-- Pointwise evaluation formula for `NormedSpace.polarSixEuclid`. -/
theorem polarSixEuclid_apply (n : ℕ) (x : Fin 6 → EuclideanSpace ℝ (Fin n)) :
    polarSixEuclid n x =
      (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin 6),
          ⟪x (σ 0), x (σ 1)⟫_ℝ * ⟪x (σ 2), x (σ 3)⟫_ℝ * ⟪x (σ 4), x (σ 5)⟫_ℝ := by
  simp [polarSixEuclid, rawPolarSixEuclid, smul_apply, sum_apply, smul_eq_mul]

/-- Symmetry of `NormedSpace.polarSixEuclid` under permutations of `Fin 6`. -/
theorem polarSixEuclid_symm (n : ℕ) (σ : Equiv.Perm (Fin 6))
    (x : Fin 6 → EuclideanSpace ℝ (Fin n)) :
    polarSixEuclid n (fun i ↦ x (σ i)) = polarSixEuclid n x := by
  rw [polarSixEuclid_apply, polarSixEuclid_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
  rfl

/-- Diagonal evaluation of `NormedSpace.polarSixEuclid`: `B₀(x, …, x) = ‖x‖^6`. -/
@[simp]
theorem polarSixEuclid_diag (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    polarSixEuclid n (fun _ ↦ x) = ‖x‖ ^ 6 := by
  rw [polarSixEuclid_apply]
  have hterm : ⟪x, x⟫_ℝ * ⟪x, x⟫_ℝ * ⟪x, x⟫_ℝ = ‖x‖ ^ 6 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by norm_num : ((Nat.factorial 6 : ℕ) : ℝ) ≠ 0), one_mul]

/-- The rank-one symmetric `6`-linear form `B_a(x_0, …, x_5) = ∏ r, ⟪a, x_r⟫_ℝ` associated with
`a : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polarSixProj {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    (Fin 6 → EuclideanSpace ℝ (Fin n)) →ₘₗ[ℝ] ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 6) ℝ).compLinearMap
    fun _ ↦ (innerSL ℝ a).toLinearMap

/-- Defining formula for `NormedSpace.polarSixProj`. -/
theorem polarSixProj_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    polarSixProj a =
      (MultilinearMap.mkPiAlgebra ℝ (Fin 6) ℝ).compLinearMap
        fun _ ↦ (innerSL ℝ a).toLinearMap :=
  (rfl)

/-- Pointwise evaluation formula for `NormedSpace.polarSixProj`. -/
@[simp]
theorem polarSixProj_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (x : Fin 6 → EuclideanSpace ℝ (Fin n)) :
    polarSixProj a x = ∏ r : Fin 6, ⟪a, x r⟫_ℝ := by
  simp [polarSixProj_def]

/-- Symmetry of `NormedSpace.polarSixProj` under permutations of `Fin 6`. -/
theorem polarSixProj_symm {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin 6))
    (x : Fin 6 → EuclideanSpace ℝ (Fin n)) :
    polarSixProj a (fun i ↦ x (σ i)) = polarSixProj a x := by
  simp only [polarSixProj_apply]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Diagonal evaluation of `NormedSpace.polarSixProj`: `B_a(x, …, x) = ⟪a, x⟫_ℝ^6`. -/
theorem polarSixProj_diag {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    polarSixProj a (fun _ ↦ x) = ⟪a, x⟫_ℝ ^ 6 := by
  simp [polarSixProj_apply]

/-- The symmetric `6`-linear polarization `B_t = B₀ + ∑ q, t q • B_{a q}` of
`degreeSixEnergy a t`. -/
noncomputable def polarSixPerturbed {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) :
    (Fin 6 → EuclideanSpace ℝ (Fin n)) →ₘₗ[ℝ] ℝ :=
  polarSixEuclid n + ∑ q : Q, t q • polarSixProj (a q)

/-- Defining formula for `NormedSpace.polarSixPerturbed`. -/
theorem polarSixPerturbed_def {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) :
    polarSixPerturbed a t = polarSixEuclid n + ∑ q : Q, t q • polarSixProj (a q) :=
  (rfl)

/-- Pointwise evaluation formula for `NormedSpace.polarSixPerturbed`. -/
@[simp]
theorem polarSixPerturbed_apply {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin n)) :
    polarSixPerturbed a t x = polarSixEuclid n x + ∑ q : Q, t q * polarSixProj (a q) x := by
  simp [polarSixPerturbed_def, add_apply, sum_apply, smul_apply, smul_eq_mul]

/-- Symmetry of `NormedSpace.polarSixPerturbed` under permutations of `Fin 6`. -/
theorem polarSixPerturbed_symm {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) (σ : Equiv.Perm (Fin 6))
    (x : Fin 6 → EuclideanSpace ℝ (Fin n)) :
    polarSixPerturbed a t (fun i ↦ x (σ i)) = polarSixPerturbed a t x := by
  simp only [polarSixPerturbed_apply, polarSixEuclid_symm, polarSixProj_symm]

/-- Diagonal evaluation of `NormedSpace.polarSixPerturbed`: `B_t(x, …, x) = F_t(x)`. -/
theorem polarSixPerturbed_diag {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polarSixPerturbed a t (fun _ ↦ x) = degreeSixEnergy a t x := by
  simp [polarSixPerturbed_apply, degreeSixEnergy_def]

/-- **Six-fold binomial expansion of `degreeSixEnergy` (`lem:dsix-sixfold-pol`).** For all
`u v : EuclideanSpace ℝ (Fin n)` and `s : ℝ`, `F_t(u + s • v)` expands as
`∑ r ∈ Finset.range 7, (6.choose r) * s^r * B_t(u, …, u, v, …, v)`. -/
theorem degreeSixEnergy_add_smul {n : ℕ} {Q : Type*} [Fintype Q]
    (a : Q → EuclideanSpace ℝ (Fin n)) (t : Q → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    degreeSixEnergy a t (u + s • v) =
      ∑ r ∈ Finset.range 7,
        (Nat.choose 6 r : ℝ) * s ^ r *
          polarSixPerturbed a t (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u else v) := by
  rw [← polarSixPerturbed_diag a t (u + s • v)]
  rw [MultilinearMap.apply_add_smul_const (polarSixPerturbed a t)
    (polarSixPerturbed_symm a t) u v s]
  simp only [smul_eq_mul]

end SixFoldPolarization

/-! ### Polarization obstruction for `1`-complemented subspaces -/

section PolarizationObstruction

variable {n : ℕ} {Q : Type*} [Fintype Q]
  {a : Q → EuclideanSpace ℝ (Fin n)} {t : Q → ℝ≥0}

private noncomputable def permSnocLift (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun i := if h : (i : ℕ) < 5 then (σ ⟨i.val, h⟩).castSucc else Fin.last 5
  invFun i := if h : (i : ℕ) < 5 then (σ.symm ⟨i.val, h⟩).castSucc else Fin.last 5
  left_inv i := by
    by_cases h : (i : ℕ) < 5
    · simp [h]
    · have hi : i = Fin.last 5 := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      subst hi
      simp
  right_inv i := by
    by_cases h : (i : ℕ) < 5
    · simp [h]
    · have hi : i = Fin.last 5 := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      subst hi
      simp

private theorem snoc_comp_permSnocLift {α : Type*} (σ : Equiv.Perm (Fin 5))
    (w : Fin 5 → α) (z : α) :
    Fin.snoc (α := fun _ ↦ α) (fun r ↦ w (σ r)) z =
      fun i ↦ Fin.snoc (α := fun _ ↦ α) w z (permSnocLift σ i) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : permSnocLift σ (Fin.last 5) = Fin.last 5 := by simp [permSnocLift]
    rw [hlast, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    have hcast : permSnocLift σ j.castSucc = (σ j).castSucc := by
      simp [permSnocLift, j.isLt]
    rw [hcast, Fin.snoc_castSucc]

private theorem snoc_const_five_eq_ite {α : Type*} (u v : α) :
    Fin.snoc (α := fun _ ↦ α) (fun _ : Fin 5 ↦ u) v =
      fun i : Fin 6 ↦ if (i : ℕ) < 6 - 1 then u else v := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    simp
  · rw [Fin.snoc_castSucc]
    simp [j.isLt]

/-- **Polarization obstruction for norm-one idempotent projections (`prop:dsix-obstruction`).**
If `P : DegreeSixSpace a t →L[ℝ] DegreeSixSpace a t` is idempotent (`P * P = P`) with `‖P‖ ≤ 1`,
then `polarSixPerturbed` vanishes on all `(u₀, u₁, u₂, u₃, u₄, v)` with `uᵣ ∈ range P` and
`v ∈ ker P`. -/
theorem polarSixPerturbed_eq_zero_of_isIdempotentElem
    {P : DegreeSixSpace a t →L[ℝ] DegreeSixSpace a t}
    (hP_idem : IsIdempotentElem P) (hP_norm : ‖P‖ ≤ 1)
    (u : Fin 5 → LinearMap.range P.toLinearMap) (v : LinearMap.ker P.toLinearMap) :
    polarSixPerturbed a (fun q ↦ (t q : ℝ))
      (Fin.snoc (fun r ↦ toEuclidean (u r).val) (toEuclidean v.val)) = 0 := by
  let tR : Q → ℝ := fun q ↦ (t q : ℝ)
  have hdiag : ∀ u₀ : LinearMap.range P.toLinearMap,
      polarSixPerturbed a tR
        (Fin.snoc (fun _ : Fin 5 ↦ toEuclidean u₀.val) (toEuclidean v.val)) = 0 := by
    intro u₀
    let u' : EuclideanSpace ℝ (Fin n) := toEuclidean u₀.val
    let v' : EuclideanSpace ℝ (Fin n) := toEuclidean v.val
    have hPu : P u₀.val = u₀.val := by
      obtain ⟨z, hz⟩ := u₀.property
      rw [← hz]
      exact congrArg (fun f : DegreeSixSpace a t →L[ℝ] DegreeSixSpace a t ↦ f z) hP_idem.eq
    have hPv : P v.val = 0 := v.property
    have hline : ∀ s : ℝ, degreeSixEnergy a tR u' ≤ degreeSixEnergy a tR (u' + s • v') := by
      intro s
      have hnorm_le : ‖u₀.val‖ ≤ ‖u₀.val + s • v.val‖ := by
        calc ‖u₀.val‖ = ‖P (u₀.val + s • v.val)‖ := by
              rw [map_add, map_smul, hPu, hPv, smul_zero, add_zero]
          _ ≤ ‖P‖ * ‖u₀.val + s • v.val‖ := P.le_opNorm _
          _ ≤ 1 * ‖u₀.val + s • v.val‖ :=
              mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
          _ = ‖u₀.val + s • v.val‖ := one_mul _
      have hpow : ‖u₀.val‖ ^ 6 ≤ ‖u₀.val + s • v.val‖ ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 6
      simpa only [norm_pow_six_eq_degreeSixEnergy, map_add, map_smul, u', v', tR] using hpow
    set c₁ : ℝ := 6 * polarSixPerturbed a tR (Fin.snoc (fun _ : Fin 5 ↦ u') v')
    set C : ℝ := ∑ r ∈ Finset.Ico 2 7,
      (Nat.choose 6 r : ℝ) *
        |polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v')|
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hquad : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ c₁ * s + C * s ^ 2 := by
      intro s hs
      have hsub : 0 ≤ degreeSixEnergy a tR (u' + s • v') - degreeSixEnergy a tR u' :=
        sub_nonneg.2 (hline s)
      rw [degreeSixEnergy_add_smul a tR u' v' s] at hsub
      have hrange7 :
          ∑ r ∈ Finset.range 7,
            (Nat.choose 6 r : ℝ) * s ^ r *
              polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v') =
          degreeSixEnergy a tR u' + c₁ * s +
            ∑ r ∈ Finset.Ico 2 7,
              (Nat.choose 6 r : ℝ) * s ^ r *
                polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v') := by
        have h7 : Finset.range 7 = insert 0 (insert 1 (Finset.Ico 2 7)) := by decide
        rw [h7, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
        have h0 : (Nat.choose 6 0 : ℝ) * s ^ 0 *
            polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - 0 then u' else v') =
            degreeSixEnergy a tR u' := by
          have hite0 : (fun i : Fin 6 ↦ if (i : ℕ) < 6 - 0 then u' else v') = fun _ ↦ u' := by
            ext i
            simp [i.isLt]
          rw [hite0, polarSixPerturbed_diag]
          norm_num
        have h1 : (Nat.choose 6 1 : ℝ) * s ^ 1 *
            polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - 1 then u' else v') =
            c₁ * s := by
          rw [← snoc_const_five_eq_ite u' v']
          dsimp [c₁]
          norm_num
          ring
        rw [h0, h1, add_assoc]
      rw [hrange7, add_assoc (degreeSixEnergy a tR u'), add_sub_cancel_left] at hsub
      have htail :
          ∑ r ∈ Finset.Ico 2 7,
            (Nat.choose 6 r : ℝ) * s ^ r *
              polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v') ≤
          C * s ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr2 : 2 ≤ r := (Finset.mem_Ico.1 hr).1
        have hpow_le : |s ^ r| ≤ s ^ 2 := by
          rw [abs_pow, ← sq_abs s]
          exact pow_le_pow_of_le_one (abs_nonneg s) hs hr2
        calc (Nat.choose 6 r : ℝ) * s ^ r *
              polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v')
            ≤ |(Nat.choose 6 r : ℝ) * s ^ r *
                polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v')| :=
              le_abs_self _
          _ = (Nat.choose 6 r : ℝ) * |s ^ r| *
                |polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v')| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ (Nat.choose 6 r : ℝ) * s ^ 2 *
                |polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v')| := by
              gcongr
          _ = (Nat.choose 6 r : ℝ) *
                |polarSixPerturbed a tR (fun i : Fin 6 ↦ if (i : ℕ) < 6 - r then u' else v')| *
                s ^ 2 := by ring
      linarith
    have hc₁ : c₁ = 0 := by
      by_contra hne
      have hc_pos : 0 < |c₁| := abs_pos.2 hne
      set δ : ℝ := min 1 (|c₁| / (2 * (C + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc_pos (by linarith))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_le_rat : δ ≤ |c₁| / (2 * (C + 1)) := min_le_right _ _
      let s : ℝ := if 0 < c₁ then -δ else δ
      have hs_abs : |s| = δ := by
        dsimp [s]
        split_ifs <;> simp [abs_of_pos hδ_pos]
      have hs_sq : s ^ 2 = δ ^ 2 := by
        dsimp [s]
        split_ifs <;> simp
      have hcs : c₁ * s = -(|c₁| * δ) := by
        dsimp [s]
        split_ifs with hc
        · rw [abs_of_pos hc]; ring
        · have hneg : c₁ < 0 := lt_of_le_of_ne (not_lt.1 hc) hne
          rw [abs_of_neg hneg]; ring
      have hquad_s := hquad s (hs_abs.trans_le hδ_le1)
      have htail_lt : C * δ ^ 2 < |c₁| * δ / 2 := by
        have h1 : C * δ ^ 2 < (C + 1) * δ ^ 2 := by
          nlinarith [sq_pos_of_pos hδ_pos]
        have h2 : (C + 1) * δ ^ 2 ≤ (C + 1) * (|c₁| / (2 * (C + 1))) * δ := by
          have hmul : (C + 1) * δ ≤ (C + 1) * (|c₁| / (2 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le_rat (by linarith)
          nlinarith [hδ_pos.le]
        have h3 : (C + 1) * (|c₁| / (2 * (C + 1))) * δ = |c₁| * δ / 2 := by
          have hC0 : C + 1 ≠ 0 := by linarith
          field_simp [hC0]
        linarith
      have hpos_prod : 0 < |c₁| * δ := mul_pos hc_pos hδ_pos
      rw [hcs, hs_sq] at hquad_s
      linarith
    dsimp [c₁] at hc₁
    linarith
  let coordMap : LinearMap.range P.toLinearMap →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    toEuclidean.toLinearMap.comp (LinearMap.range P.toLinearMap).subtype
  let evalV : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ g (toEuclidean v.val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Λ : (Fin 5 → LinearMap.range P.toLinearMap) →ₘₗ[ℝ] ℝ :=
    (evalV.compMultilinearMap (polarSixPerturbed a tR).curryRight).compLinearMap
      fun _ ↦ coordMap
  have hΛ_apply (m : Fin 5 → LinearMap.range P.toLinearMap) :
      Λ m = polarSixPerturbed a tR (Fin.snoc (fun r ↦ toEuclidean (m r).val)
          (toEuclidean v.val)) := by
    dsimp only [Λ]
    rw [MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply]
    dsimp only [evalV, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MultilinearMap.curryRight_apply]
    congr 1
  have hΛ_symm : ∀ (m : Fin 5 → LinearMap.range P.toLinearMap) (σ : Equiv.Perm (Fin 5)),
      Λ (m ∘ σ) = Λ m := by
    intro m σ
    have harg : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (fun r ↦ toEuclidean (m (σ r)).val) (toEuclidean v.val) =
        fun i ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (fun r ↦ toEuclidean (m r).val) (toEuclidean v.val) (permSnocLift σ i) :=
      snoc_comp_permSnocLift σ (fun r ↦ toEuclidean (m r).val) (toEuclidean v.val)
    rw [hΛ_apply, hΛ_apply]
    simp only [Function.comp_apply]
    have hsnoc1 : Fin.snoc (fun r ↦ toEuclidean (m (σ r)).val) (toEuclidean v.val) =
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (fun r ↦ toEuclidean (m (σ r)).val) (toEuclidean v.val) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    have hsnoc2 : Fin.snoc (fun r ↦ toEuclidean (m r).val) (toEuclidean v.val) =
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
          (fun r ↦ toEuclidean (m r).val) (toEuclidean v.val) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hsnoc1, harg, ← hsnoc2]
    exact polarSixPerturbed_symm a tR (permSnocLift σ) _
  have hΛ_diag : ∀ u₀ : LinearMap.range P.toLinearMap, Λ (fun _ ↦ u₀) = 0 := by
    intro u₀
    rw [hΛ_apply]
    exact hdiag u₀
  have hΛ_zero : Λ = 0 := Λ.eq_zero_of_apply_const_eq_zero hΛ_symm hΛ_diag
  have hres := MultilinearMap.congr_fun hΛ_zero u
  rw [hΛ_apply] at hres
  exact hres

/-- **Polarization obstruction for `1`-complemented subspaces (`prop:dsix-obstruction`).** If
`M : Submodule ℝ (DegreeSixSpace a t)` is `1`-complemented, then there exists a complementary
subspace `K : Submodule ℝ (DegreeSixSpace a t)` (`IsCompl M K`) such that `polarSixPerturbed`
vanishes on all `(u₀, u₁, u₂, u₃, u₄, v)` with `uᵣ ∈ M` and `v ∈ K`. -/
theorem polarSixPerturbed_eq_zero_of_isOneComplemented
    {M : Submodule ℝ (DegreeSixSpace a t)} (hM : M.IsOneComplemented) :
    ∃ K : Submodule ℝ (DegreeSixSpace a t), IsCompl M K ∧
      ∀ (u : Fin 5 → M) (v : K),
        polarSixPerturbed a (fun q ↦ (t q : ℝ))
          (Fin.snoc (fun r ↦ toEuclidean (u r).val) (toEuclidean v.val)) = 0 := by
  obtain ⟨P, hP_idem, hP_range, hP_norm⟩ :=
    Submodule.isOneComplemented_iff_exists_isIdempotentElem.1 hM
  let K : Submodule ℝ (DegreeSixSpace a t) := LinearMap.ker P.toLinearMap
  have hcompl : IsCompl M K := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxM, hxK⟩
      rw [← hP_range] at hxM
      rw [SetLike.mem_coe, LinearMap.mem_range] at hxM
      obtain ⟨y, rfl⟩ := hxM
      dsimp [K] at hxK
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hxK
      change P (P y) = 0 at hxK
      have hPP : P (P y) = P y :=
        congrArg (fun f : DegreeSixSpace a t →L[ℝ] DegreeSixSpace a t ↦ f y) hP_idem.eq
      rw [hPP] at hxK
      exact hxK
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [← hP_range]
        exact LinearMap.mem_range_self P.toLinearMap x
      · dsimp [K]
        rw [LinearMap.mem_ker]
        change P (x - P x) = 0
        rw [map_sub, sub_eq_zero]
        exact (congrArg (fun f : DegreeSixSpace a t →L[ℝ] DegreeSixSpace a t ↦ f x)
          hP_idem.eq).symm
  refine ⟨K, hcompl, fun u v ↦ ?_⟩
  let u' : Fin 5 → LinearMap.range P.toLinearMap :=
      fun r ↦ ⟨(u r).val, hP_range.symm ▸ (u r).property⟩
  convert polarSixPerturbed_eq_zero_of_isIdempotentElem hP_idem hP_norm u' v using 2

end PolarizationObstruction

/-! ### Concrete three-dimensional witnesses -/

section Witnesses

/-- **Concrete `3`-dimensional `DegreeSixSpace` witness.** On `ℝ³` perturbed by two non-collinear
functionals `a₀ = (1, 0, 1)` and `a₁ = (0, 1, 1)` with weights `(1/100, 2/100)`, `DegreeSixSpace`
has dimension `3`, strictly exceeds the Euclidean norm at `(1, 1, 0)`, and lies within
Banach–Mazur distance `< 3 / 2` of `EuclideanSpace ℝ (Fin 3)`. -/
private theorem degreeSixSpace_fin_three_witness :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 1], !₂[0, 1, 1]]
    let t : Fin 2 → ℝ≥0 := ![1 / 100, 2 / 100]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    Module.finrank ℝ (DegreeSixSpace a t) = 3 ∧
      ‖v‖ < ‖ofEuclidean a t v‖ ∧
      TauCeti.banachMazurDist ℝ (DegreeSixSpace a t) (EuclideanSpace ℝ (Fin 3)) < 3 / 2 := by
  intro a t v
  refine ⟨finrank_degreeSixSpace a t, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 6 (norm_nonneg (ofEuclidean a t v)) ?_
    rw [norm_ofEuclidean_pow_six, degreeSixEnergy_def, Fin.sum_univ_two]
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num [v]
    have ha0v : ⟪a 0, v⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [a, v]
    have ha1v : ⟪a 1, v⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [a, v]
    have hv6 : ‖v‖ ^ 6 = 8 := by
      calc ‖v‖ ^ 6 = (‖v‖ ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [hv_sq]
        _ = 8 := by norm_num
    rw [hv6, ha0v, ha1v]
    norm_num [t]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    refine banachMazurDist_degreeSixSpace_lt (ε := 1 / 2) (by norm_num) ?_
    rw [Fin.sum_univ_two]
    have ha0_sq : ‖a 0‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num [a]
    have ha1_sq : ‖a 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num [a]
    have ha0_6 : ‖a 0‖ ^ 6 = 8 := by
      calc ‖a 0‖ ^ 6 = (‖a 0‖ ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [ha0_sq]
        _ = 8 := by norm_num
    have ha1_6 : ‖a 1‖ ^ 6 = 8 := by
      calc ‖a 1‖ ^ 6 = (‖a 1‖ ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [ha1_sq]
        _ = 8 := by norm_num
    rw [ha0_6, ha1_6]
    norm_num [t]

/-- **Concrete `3`-dimensional polarization obstruction witness.** In `ℝ³` perturbed by the single
vector `a = (1, 0, 1)` with weight `1`, the polarization form `polarSixPerturbed` evaluated at
`(e₀, e₀, e₀, e₀, e₀, e₂)` equals `1 ≠ 0`, obstructing norm-one projection onto `span {e₀, e₁}`
along `span {e₂}`. -/
theorem polarSixPerturbed_witness_fin_three :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 1]]
    let t : Fin 1 → ℝ := ![1]
    let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    polarSixPerturbed a t (Fin.snoc (fun _ : Fin 5 ↦ e₀) e₂) = 1 := by
  intro a t e₀ e₂
  let w : Fin 6 → EuclideanSpace ℝ (Fin 3) := Fin.snoc (fun _ : Fin 5 ↦ e₀) e₂
  have hw_eq : Fin.snoc (fun _ : Fin 5 ↦ e₀) e₂ = w := rfl
  rw [hw_eq, polarSixPerturbed_apply, Fin.sum_univ_one]
  have h02 : ⟪e₀, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [e₀, e₂]
  have h20 : ⟪e₂, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h02]
  have hw_last : w (Fin.last 5) = e₂ := by simp [w, Fin.snoc]
  have hw_lt : ∀ i : Fin 6, i ≠ Fin.last 5 → w i = e₀ := by
    intro i hi
    have hne5 : (i : ℕ) ≠ 5 := by simpa using Fin.val_ne_of_ne hi
    have hlt : i.val < 5 := by have := i.isLt; omega
    simp [w, Fin.snoc, hlt]
  have heuc : polarSixEuclid 3 w = 0 := by
    rw [polarSixEuclid_apply]
    have hsum0 : ∑ σ : Equiv.Perm (Fin 6),
        ⟪w (σ 0), w (σ 1)⟫_ℝ * ⟪w (σ 2), w (σ 3)⟫_ℝ * ⟪w (σ 4), w (σ 5)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hpair0 {j₀ j₁ : Fin 6} (h0 : σ j₀ = Fin.last 5) (hne : j₁ ≠ j₀) :
          ⟪w (σ j₀), w (σ j₁)⟫_ℝ = 0 := by
        have hne' : σ j₁ ≠ Fin.last 5 := by rw [← h0]; exact σ.injective.ne hne
        rw [h0, hw_last, hw_lt _ hne', h20]
      have hpair1 {j₀ j₁ : Fin 6} (h0 : σ j₀ = Fin.last 5) (hne : j₁ ≠ j₀) :
          ⟪w (σ j₁), w (σ j₀)⟫_ℝ = 0 := by
        have hne' : σ j₁ ≠ Fin.last 5 := by rw [← h0]; exact σ.injective.ne hne
        rw [h0, hw_last, hw_lt _ hne', h02]
      obtain ⟨k, hk⟩ := σ.surjective (Fin.last 5)
      fin_cases k <;> dsimp at hk
      · rw [hpair0 hk (by decide), zero_mul, zero_mul]
      · rw [hpair1 hk (by decide), zero_mul, zero_mul]
      · rw [hpair0 hk (by decide), mul_zero, zero_mul]
      · rw [hpair1 hk (by decide), mul_zero, zero_mul]
      · rw [hpair0 hk (by decide), mul_zero]
      · rw [hpair1 hk (by decide), mul_zero]
    rw [hsum0, mul_zero]
  have hproj : polarSixProj (a 0) w = 1 := by
    rw [polarSixProj_apply]
    have hae0 : ⟪a 0, e₀⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [a, e₀]
    have hae2 : ⟪a 0, e₂⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [a, e₂]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hw_last, hae2]
    · rw [hw_lt j.castSucc (Fin.castSucc_lt_last j).ne, hae0]
  rw [heuc, hproj]
  norm_num [t]

end Witnesses

end NormedSpace

end PaperLib
