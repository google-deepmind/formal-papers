/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobius

import Mathlib.Algebra.Field.ZMod
import PaperLib.Order.MobiusInversion.Inversion

/-!
# Explicit Integer Möbius Coefficient and `finsum` Inversion Interface on Subspace Lattices

This module provides the explicit integer-valued subspace-lattice Möbius coefficient
`Submodule.mobiusCoeff` (defined without assuming finite-dimensionality), its identification with
the canonical incidence-algebra Möbius function `IncidenceAlgebra.mu ℤ` from
`PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobius`, and the corresponding `finsum`-form
interval orthogonality and lower/upper Möbius inversion equivalences, all factored onto
`PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobius` and
`PaperLib.Order.MobiusInversion.Inversion` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Alternating Gaussian binomial aliases**:
  `Submodule.sum_neg_one_pow_mul_pow_choose_two_mul_qBinom` and
  `Submodule.sum_neg_one_pow_sub_mul_pow_choose_two_mul_qBinom` specialize
  `Finset.sum_alternating_pow_choose_two_qBinom` and
  `Finset.sum_alternating_sub_pow_choose_two_qBinom` to commutative rings.
- **Explicit integer Möbius coefficient and canonical bridge**: `Submodule.mobiusCoeff` gives the
  closed formula $(-1)^{\dim W - \dim U} |F|^{\binom{\dim W - \dim U}{2}}$ for $U \le W$ and $0$
  otherwise (`Submodule.mobiusCoeff_def`, `Submodule.mobiusCoeff_self`,
  `Submodule.mobiusCoeff_of_le`, `Submodule.mobiusCoeff_of_not_le`), agreeing with
  `IncidenceAlgebra.mu ℤ` on finite-dimensional subspace lattices
  (`IncidenceAlgebra.mu_submodule_eq`).
- **Interval orthogonality and `finsum` inversion**: pulling back `IncidenceAlgebra.mu_mul_zeta`,
  `IncidenceAlgebra.zeta_mul_mu`, `IncidenceAlgebra.moebius_inversion_bot_iff`, and
  `IncidenceAlgebra.moebius_inversion_top_iff` along `IncidenceAlgebra.mu_submodule_eq` yields
  `Submodule.sum_mobiusCoeff_Icc_left`, `Submodule.sum_mobiusCoeff_Icc_right`,
  `Submodule.moebius_lower_inversion_iff`, and `Submodule.moebius_upper_inversion_iff`.
- **Counting applications**: `Submodule.natCard_span_range_eq`, `Matrix.natCard_colSpan_eq`, and
  `Submodule.natCard_sup_eq_top_and_finrank_eq` are publicly re-exported from
  `PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobius`.

## Main definitions

- `Submodule.mobiusCoeff`: explicit integer-valued subspace-lattice Möbius coefficient
  `(-1)^(dim W - dim U) * |F|^((dim W - dim U).choose 2)` for `U ≤ W` and `0` otherwise.

## Main results

- `Submodule.sum_neg_one_pow_mul_pow_choose_two_mul_qBinom`,
  `Submodule.sum_neg_one_pow_sub_mul_pow_choose_two_mul_qBinom`: commutative-ring alternating
  $q$-binomial vanishing identities.
- `Submodule.mobiusCoeff_def`, `Submodule.mobiusCoeff_self`, `Submodule.mobiusCoeff_of_le`,
  `Submodule.mobiusCoeff_of_not_le`: defining characterization and evaluation lemmas for
  `Submodule.mobiusCoeff`.
- `IncidenceAlgebra.mu_submodule_eq`: equality of `IncidenceAlgebra.mu ℤ U W` and
  `Submodule.mobiusCoeff F U W`.
- `Submodule.sum_mobiusCoeff_Icc_left`, `Submodule.sum_mobiusCoeff_Icc_right`: left and right
  interval orthogonality on `Submodule F V`.
- `Submodule.moebius_lower_inversion_iff`, `Submodule.moebius_upper_inversion_iff`: lower and
  upper Möbius inversion on `Submodule F V`.

## References

- P. Hall, *The Eulerian functions of a group*, Quart. J. Math. **os-7** (1936), 134–151,
  doi:10.1093/qmath/os-7.1.134.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius Functions*,
  Z. Wahrscheinlichkeitstheorie und Verwandte Gebiete **2** (1964), 340–368,
  doi:10.1007/bf00531932.
- R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*,
  J. Combin. Theory Ser. A **20** (1976), 336–356, doi:10.1016/0097-3165(76)90028-5.
- [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], 2nd ed., Cambridge Studies
  in Advanced Mathematics **49**, Cambridge University Press (2012), ISBN 978-1-107-60262-5.
* Anina Gruica, Daniella Bar-Lev, Alberto Ravagnani, Eitan Yaakobi, *A Combinatorial Perspective
  on Random Access Efficiency for DNA Storage*, arXiv:2401.15722 (2024) (source licensed under
  CC BY 4.0).

## Tags

subspace lattice, Möbius inversion, Gaussian binomial, incidence algebra, finite vector space
-/

public section

namespace Submodule

section AlternatingQBinom

/-- Alternating Gaussian binomial identity over any commutative ring `R`:
$\sum_{k=0}^{n} (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = [n = 0]$. -/
theorem sum_neg_one_pow_mul_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k =
      if n = 0 then 1 else 0 :=
  Finset.sum_alternating_pow_choose_two_qBinom q n

/-- Dual-sign alternating Gaussian binomial sum:
$\sum_{k=0}^{n} (-1)^{n - k} q^{\binom{n - k}{2}} \binom{n}{k}_q = [n = 0]$. -/
theorem sum_neg_one_pow_sub_mul_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * q ^ ((n - k).choose 2) * qBinom q n k =
      if n = 0 then 1 else 0 :=
  Finset.sum_alternating_sub_pow_choose_two_qBinom q n

end AlternatingQBinom

section MobiusCoeff

variable (F : Type*) {V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Explicit integer Möbius coefficient on the subspace lattice `Submodule F V`:
`(-1)^(dim W - dim U) * |F|^((dim W - dim U).choose 2)` when `U ≤ W`, and `0` otherwise. -/
noncomputable def mobiusCoeff (U W : Submodule F V) : ℤ :=
  @ite ℤ (U ≤ W) (Classical.propDecidable _)
    ((-1 : ℤ) ^ (Module.finrank F W - Module.finrank F U) *
      (Fintype.card F : ℤ) ^ ((Module.finrank F W - Module.finrank F U).choose 2))
    0

/-- Definitional formula for `Submodule.mobiusCoeff`. -/
theorem mobiusCoeff_def (U W : Submodule F V) :
    mobiusCoeff F U W =
      @ite ℤ (U ≤ W) (Classical.propDecidable _)
        ((-1 : ℤ) ^ (Module.finrank F W - Module.finrank F U) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F W - Module.finrank F U).choose 2))
        0 := by
  rw [mobiusCoeff]

/-- On the diagonal `U = U`, the subspace Möbius coefficient equals `1`. -/
@[simp]
theorem mobiusCoeff_self (U : Submodule F V) : mobiusCoeff F U U = 1 := by
  classical
  rw [mobiusCoeff_def]
  simp

end MobiusCoeff

section MobiusCoeffSimp

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Explicit evaluation of `Submodule.mobiusCoeff` on a nested pair `U ≤ W`. -/
theorem mobiusCoeff_of_le {U W : Submodule F V} (h : U ≤ W) :
    mobiusCoeff F U W =
      (-1 : ℤ) ^ (Module.finrank F W - Module.finrank F U) *
        (Fintype.card F : ℤ) ^ ((Module.finrank F W - Module.finrank F U).choose 2) := by
  classical
  rw [mobiusCoeff_def]
  simp [h]

/-- Vanishing of `Submodule.mobiusCoeff` whenever `¬ U ≤ W`. -/
theorem mobiusCoeff_of_not_le {U W : Submodule F V} (h : ¬ U ≤ W) :
    mobiusCoeff F U W = 0 := by
  classical
  rw [mobiusCoeff_def]
  simp [h]

end MobiusCoeffSimp

end Submodule

namespace IncidenceAlgebra

/-- Identification of the incidence-algebra Möbius function `IncidenceAlgebra.mu ℤ U W` on the
subspace lattice `Submodule F V` with the explicit closed formula `Submodule.mobiusCoeff F U W`. -/
theorem mu_submodule_eq {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U W : Submodule F V)
    [LocallyFiniteOrder (Submodule F V)] [DecidableEq (Submodule F V)] :
    (mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) U W = Submodule.mobiusCoeff F U W := by
  by_cases hUW : U ≤ W
  · rw [mu_submodule_of_le ℤ hUW, Submodule.mobiusCoeff_of_le hUW, Nat.card_eq_fintype_card]
  · rw [apply_eq_zero_of_not_le hUW, Submodule.mobiusCoeff_of_not_le hUW]

end IncidenceAlgebra

namespace Submodule

section OrthogonalityAndInversion

open scoped Submodule

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma finsum_indicator_finset {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) (t : Set α) (ht : ∀ x, x ∈ s ↔ x ∈ t) :
    (∑ᶠ x : α, t.indicator f x) = ∑ x ∈ s, f x := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun x hx ↦ ?_]
  · exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem ((ht x).mp hx) f
  · rw [Finset.mem_coe, ht]
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot f)

/-- Left interval orthogonality of `Submodule.mobiusCoeff` on `[U, W]`:
$\sum_{U \le X \le W} \mu(U, X) = [U = W]$. -/
theorem sum_mobiusCoeff_Icc_left (U W : Submodule F V) :
    (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator (mobiusCoeff F U) X) =
      @ite ℤ (U = W) (Classical.propDecidable _) 1 0 := by
  classical
  have h1 :
      (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator (mobiusCoeff F U) X) =
        ∑ X ∈ Finset.Icc U W, mobiusCoeff F U X :=
    finsum_indicator_finset (Finset.Icc U W) (mobiusCoeff F U) (Set.Icc U W) fun _ ↦ Finset.mem_Icc
  have h2 :
      ∑ X ∈ Finset.Icc U W, mobiusCoeff F U X =
        ((IncidenceAlgebra.mu ℤ * IncidenceAlgebra.zeta ℤ :
          IncidenceAlgebra ℤ (Submodule F V)) U W) := by
    rw [IncidenceAlgebra.mul_apply]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [← IncidenceAlgebra.mu_submodule_eq U X, IncidenceAlgebra.zeta_apply,
      ite_eq_left (Finset.mem_Icc.mp hX).2, mul_one]
  rw [h1, h2, IncidenceAlgebra.mu_mul_zeta, IncidenceAlgebra.one_apply]
  congr

/-- Right interval orthogonality of `Submodule.mobiusCoeff` on `[U, W]`:
$\sum_{U \le X \le W} \mu(X, W) = [U = W]$. -/
theorem sum_mobiusCoeff_Icc_right (U W : Submodule F V) :
    (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator (fun X ↦ mobiusCoeff F X W) X) =
      @ite ℤ (U = W) (Classical.propDecidable _) 1 0 := by
  classical
  have h1 :
      (∑ᶠ X : Submodule F V, (Set.Icc U W).indicator (fun X ↦ mobiusCoeff F X W) X) =
        ∑ X ∈ Finset.Icc U W, mobiusCoeff F X W :=
    finsum_indicator_finset (Finset.Icc U W) (fun X ↦ mobiusCoeff F X W) (Set.Icc U W)
      fun _ ↦ Finset.mem_Icc
  have h2 :
      ∑ X ∈ Finset.Icc U W, mobiusCoeff F X W =
        ((IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ :
          IncidenceAlgebra ℤ (Submodule F V)) U W) := by
    rw [IncidenceAlgebra.mul_apply]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [← IncidenceAlgebra.mu_submodule_eq X W, IncidenceAlgebra.zeta_apply,
      ite_eq_left (Finset.mem_Icc.mp hX).1, one_mul]
  rw [h1, h2, IncidenceAlgebra.zeta_mul_mu, IncidenceAlgebra.one_apply]
  congr

/-- Lower Möbius inversion on `Submodule F V`:
$(\forall W,\ g(W) = \sum_{U \le W} f(U)) \iff
 (\forall W,\ f(W) = \sum_{U \le W} \mu(U, W) \cdot g(U))$. -/
theorem moebius_lower_inversion_iff {M : Type*} [AddCommGroup M] (f g : Submodule F V → M) :
    (∀ W : Submodule F V, g W = ∑ᶠ U : Submodule F V, (Set.Iic W).indicator f U) ↔
      (∀ W : Submodule F V,
        f W = ∑ᶠ U : Submodule F V, (Set.Iic W).indicator (fun U ↦ mobiusCoeff F U W • g U) U) := by
  classical
  have hL : ∀ W : Submodule F V,
      (∑ᶠ U : Submodule F V, (Set.Iic W).indicator f U) = ∑ U ∈ Finset.Iic W, f U := fun W ↦
    finsum_indicator_finset (Finset.Iic W) f (Set.Iic W) fun _ ↦ Finset.mem_Iic
  have hR : ∀ W : Submodule F V,
      (∑ᶠ U : Submodule F V, (Set.Iic W).indicator (fun U ↦ mobiusCoeff F U W • g U) U) =
        ∑ U ∈ Finset.Iic W,
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) U W • g U := fun W ↦ by
    rw [finsum_indicator_finset (Finset.Iic W) _ (Set.Iic W) fun _ ↦ Finset.mem_Iic]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [IncidenceAlgebra.mu_submodule_eq]
  simp_rw [hL, hR]
  exact IncidenceAlgebra.moebius_inversion_bot_iff

/-- Upper Möbius inversion on `Submodule F V`:
$(\forall U,\ g(U) = \sum_{U \le W} f(W)) \iff
 (\forall U,\ f(U) = \sum_{U \le W} \mu(U, W) \cdot g(W))$. -/
theorem moebius_upper_inversion_iff {M : Type*} [AddCommGroup M] (f g : Submodule F V → M) :
    (∀ U : Submodule F V, g U = ∑ᶠ W : Submodule F V, (Set.Ici U).indicator f W) ↔
      (∀ U : Submodule F V,
        f U = ∑ᶠ W : Submodule F V, (Set.Ici U).indicator (fun W ↦ mobiusCoeff F U W • g W) W) := by
  classical
  have hL : ∀ U : Submodule F V,
      (∑ᶠ W : Submodule F V, (Set.Ici U).indicator f W) = ∑ W ∈ Finset.Ici U, f W := fun U ↦
    finsum_indicator_finset (Finset.Ici U) f (Set.Ici U) fun _ ↦ Finset.mem_Ici
  have hR : ∀ U : Submodule F V,
      (∑ᶠ W : Submodule F V, (Set.Ici U).indicator (fun W ↦ mobiusCoeff F U W • g W) W) =
        ∑ W ∈ Finset.Ici U,
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Submodule F V)) U W • g W := fun U ↦ by
    rw [finsum_indicator_finset (Finset.Ici U) _ (Set.Ici U) fun _ ↦ Finset.mem_Ici]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [IncidenceAlgebra.mu_submodule_eq]
  simp_rw [hL, hR]
  exact IncidenceAlgebra.moebius_inversion_top_iff

end OrthogonalityAndInversion

section Witness

-- Non-vacuity witness on $\mathbb{F}_2^2$: the Möbius coefficient between $\bot$ and $\top$ is
-- $(-1)^2 \cdot 2^{\binom{2}{2}} = 2$, and interval orthogonality vanishes on $[\bot, \top]$.
example :
    mobiusCoeff (ZMod 2) (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ⊤ = 2 ∧
      (∑ᶠ X : Submodule (ZMod 2) (Fin 2 → ZMod 2),
        (Set.Icc (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ⊤).indicator
          (mobiusCoeff (ZMod 2) ⊥) X) = 0 := by
  constructor
  · rw [mobiusCoeff_of_le bot_le, finrank_top, finrank_bot, Nat.sub_zero,
      Module.finrank_fin_fun, ZMod.card 2]
    norm_num
  · rw [sum_mobiusCoeff_Icc_left]
    have hne : (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≠ ⊤ := bot_ne_top
    simp [hne]

end Witness

end Submodule
