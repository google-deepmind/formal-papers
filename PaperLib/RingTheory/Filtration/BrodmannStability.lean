/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Colon

import PaperLib.RingTheory.GradedAlgebra.GradedPrimeFiltration
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import TauCeti.RingTheory.ReesAlgebra.Grading

/-!
# Ratliff's Lemma and Brodmann's Asymptotic Stability Theorem

This module proves Ratliff's lemma on asymptotic submodule and ideal colons `(I^(n+1) M :_M I) =
I^n M`, Brodmann's asymptotic stability theorem for `associatedPrimes R ((I.adicFiltration
M).GradedPiece n)` and `associatedPrimes R (M ⧸ I^n M)` over a commutative Noetherian ring `R`,
and the API for `Ideal.asymptoticAssociatedPrimes I`, under standard Lean axioms.

## Main declarations

* `Submodule.colonIdeal` (and `_def`, `mem_colonIdeal_iff`, `colonIdeal_eq_colon`): submodule colon
  `(N :_M I)` by an ideal.
* `Ideal.exists_colonIdeal_pow_smul_eq`, `Ideal.exists_colon_pow_eq`: Ratliff's lemma for modules
  and Noetherian domains.
* `Ideal.finite_iUnion_associatedPrimes_adicGradedPiece`,
  `Ideal.associatedPrimes_gradedPiece_eventually_constant`,
  `Ideal.associatedPrimes_quotient_pow_smul_eventually_constant`,
  `Ideal.associatedPrimes_quotient_pow_eventually_constant`: Brodmann's stability theorem.
* `Ideal.asymptoticAssociatedPrimes` (and `_def`, `mem_asymptoticAssociatedPrimes_iff`,
  `exists_associatedPrimes_quotient_pow_eq_asymptotic`, `asymptoticAssociatedPrimes_finite`,
  `isPrime_of_mem_asymptoticAssociatedPrimes`, `le_of_mem_asymptoticAssociatedPrimes`,
  `isHomogeneous_of_mem_asymptoticAssociatedPrimes`, `asymptoticAssociatedPrimes_top`,
  `asymptoticAssociatedPrimes_span_two_int`): asymptotic associated primes API and examples.

## References

* Aldo Conca, *A note on the 𝑉-invariant*, arXiv:2401.00022 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial DirectSum Filter
open scoped DirectSum

/-! ### Submodule colon by an ideal and Ratliff's lemma -/

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The submodule colon `(N :_M I) = {x : M | ∀ r ∈ I, r • x ∈ N}` of a submodule `N` by an
ideal `I`. -/
def colonIdeal (N : Submodule R M) (I : Ideal R) : Submodule R M where
  carrier := {x : M | ∀ r ∈ I, r • x ∈ N}
  add_mem' hx hy r hr := by rw [smul_add]; exact N.add_mem (hx r hr) (hy r hr)
  zero_mem' r _ := by rw [smul_zero]; exact N.zero_mem
  smul_mem' c x hx r hr := by rw [smul_comm]; exact N.smul_mem c (hx r hr)

/-- Definitional carrier description of `Submodule.colonIdeal`. -/
lemma colonIdeal_def (N : Submodule R M) (I : Ideal R) :
    (N.colonIdeal I : Set M) = {x : M | ∀ r ∈ I, r • x ∈ N} := (rfl)

/-- Membership criterion for `Submodule.colonIdeal`. -/
@[simp, grind =]
lemma mem_colonIdeal_iff {N : Submodule R M} {I : Ideal R} {x : M} :
    x ∈ N.colonIdeal I ↔ ∀ r ∈ I, r • x ∈ N := Iff.rfl

/-- For ideals of a commutative semiring, `Submodule.colonIdeal` agrees with `Submodule.colon`. -/
theorem colonIdeal_eq_colon (J I : Ideal R) : J.colonIdeal I = J.colon (I : Set R) := by
  ext x; simp only [mem_colonIdeal_iff, Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul, mul_comm]

end Submodule

namespace Ideal

section Ratliff

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma pow_smul_range_lsmul_le (I : Ideal R) (a : R) (j : ℕ) :
    I ^ j • LinearMap.range (LinearMap.lsmul R M a) ≤
      (I ^ j • (⊤ : Submodule R M)).map (LinearMap.lsmul R M a) := by
  rw [Submodule.smul_le]; rintro r hr _ ⟨m, rfl⟩
  exact ⟨r • m, Submodule.smul_mem_smul hr Submodule.mem_top, by simp⟩

/-- **Ratliff's lemma for modules.** If `R` is Noetherian, `M` is a finitely generated `R`-module,
and `I` contains a non-zerodivisor on `M`, then `(I ^ (n + 1) • ⊤ :_M I) = I ^ n • ⊤` for all
sufficiently large `n`. -/
theorem exists_colonIdeal_pow_smul_eq [IsNoetherianRing R] [Module.Finite R M] {I : Ideal R}
    (hreg : ∃ a ∈ I, ∀ m : M, a • m = 0 → m = 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (I ^ (n + 1) • (⊤ : Submodule R M)).colonIdeal I = I ^ n • ⊤ := by
  obtain ⟨a, haI, ha_reg⟩ := hreg
  let N : Submodule R M := LinearMap.range (LinearMap.lsmul R M a)
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul N
  have hcolon_le : ∀ n ≥ k,
      (I ^ (n + 1) • (⊤ : Submodule R M)).colonIdeal I ≤ I ^ (n + 1 - k) • ⊤ := fun n hn x hx ↦ by
    have hax : a • x ∈ I ^ (n + 1) • (⊤ : Submodule R M) ⊓ N := ⟨hx a haI, ⟨x, rfl⟩⟩
    rw [hk (n + 1) (Nat.le_succ_of_le hn)] at hax
    have hle : I ^ (n + 1 - k) • (I ^ k • (⊤ : Submodule R M) ⊓ N) ≤ I ^ (n + 1 - k) • N :=
      smul_mono_right (I ^ (n + 1 - k)) inf_le_right
    obtain ⟨y, hy, hay⟩ := pow_smul_range_lsmul_le I a (n + 1 - k) (hle hax)
    rwa [sub_eq_zero.mp (ha_reg (x - y) (by rw [smul_sub, sub_eq_zero]; exact hay.symm))]
  let F : I.Filtration M :=
    { N := fun m ↦ (I ^ (m + k) • (⊤ : Submodule R M)).colonIdeal I
      mono := fun m x hx r hr ↦ (by
        rw [show m + 1 + k = (m + k) + 1 by omega, pow_succ', mul_smul]
        exact Submodule.smul_le_right : I ^ (m + 1 + k) • (⊤ : Submodule R M) ≤ _) (hx r hr)
      smul_le := fun m ↦ Submodule.smul_le.mpr fun r hr x hx s hs ↦ by
        rw [show m + 1 + k = (m + k) + 1 by omega, pow_succ', mul_smul]
        exact Submodule.smul_mem_smul hs (hx r hr) }
  have hFle : F ≤ I.stableFiltration ⊤ := fun m ↦ by
    cases m with
    | zero => simp only [Ideal.stableFiltration_N, pow_zero, one_smul]; exact le_top
    | succ j =>
      change (I ^ (j + 1 + k) • (⊤ : Submodule R M)).colonIdeal I ≤ I ^ (j + 1) • ⊤
      rw [show j + 1 + k = (j + k) + 1 by omega]
      exact (hcolon_le (j + k) (Nat.le_add_left k j)).trans_eq
        (by rw [show j + k + 1 - k = j + 1 by omega])
  obtain ⟨m₀, hm₀⟩ := (I.stableFiltration_stable ⊤).of_le hFle
  refine ⟨m₀ + k, fun n hn ↦ le_antisymm ?_ fun x hx r hr ↦ by
    rw [pow_succ', mul_smul]; exact Submodule.smul_mem_smul hr hx⟩
  have hcol : F.N (n - k + 1) = (I ^ (n + 1) • (⊤ : Submodule R M)).colonIdeal I := by
    change (I ^ (n - k + 1 + k) • (⊤ : Submodule R M)).colonIdeal I = _
    rw [show n - k + 1 + k = n + 1 by omega]
  rw [← hcol, ← hm₀ (n - k) (by omega), Submodule.smul_le]; intro r hr x hx
  simpa only [show n - k + k = n by omega] using hx r hr

/-- **Ratliff's lemma for ideals.** For any nonzero ideal `I` of a Noetherian integral domain `R`,
`(I ^ (n + 1) : I) = I ^ n` for all sufficiently large `n`. -/
theorem exists_colon_pow_eq [IsNoetherianRing R] [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (I ^ (n + 1)).colon (I : Set R) = I ^ n := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨n₀, hn₀⟩ := exists_colonIdeal_pow_smul_eq (M := R)
    ⟨a, haI, fun m hm ↦ (mul_eq_zero.mp hm).resolve_left ha0⟩
  have hpow : ∀ k : ℕ, (I ^ k • (⊤ : Submodule R R) : Ideal R) = I ^ k :=
    fun k ↦ by rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
  exact ⟨n₀, fun n hn ↦ by simpa only [hpow, Submodule.colonIdeal_eq_colon] using hn₀ n hn⟩

end Ratliff

/-! ### Rees-algebra action on the associated graded module -/

section ReesAction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma pow_add_smul_top_mem {I : Ideal R} {k n : ℕ} {r : R} (hr : r ∈ I ^ k) {x : M}
    (hx : x ∈ (I.adicFiltration M).N n) : r • x ∈ (I.adicFiltration M).N (k + n) := by
  simpa only [Ideal.adicFiltration_N, pow_add, mul_smul] using Submodule.smul_mem_smul hr hx

private lemma lof_gradedProj_eq {I : Ideal R} {d₁ d₂ : ℕ} (hd : d₁ = d₂) {x : M}
    (hx₁ : x ∈ (I.adicFiltration M).N d₁) (hx₂ : x ∈ (I.adicFiltration M).N d₂) :
    DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece d₁
        ((I.adicFiltration M).gradedProj d₁ ⟨x, hx₁⟩) =
      DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece d₂
        ((I.adicFiltration M).gradedProj d₂ ⟨x, hx₂⟩) := by subst hd; rfl

private lemma adicGraded_linearMap_ext {I : Ideal R}
    {f g : (I.adicFiltration M).AssociatedGraded →ₗ[R] (I.adicFiltration M).AssociatedGraded}
    (h : ∀ n (x : (I.adicFiltration M).N n),
      f (DirectSum.lof R ℕ _ n ((I.adicFiltration M).gradedProj n x)) =
      g (DirectSum.lof R ℕ _ n ((I.adicFiltration M).gradedProj n x))) : f = g := by
  apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro z
  obtain ⟨x, rfl⟩ := (I.adicFiltration M).gradedProj_surjective n z; exact h n x

private noncomputable def smulPiece (I : Ideal R) (k n : ℕ) (r : R) (hr : r ∈ I ^ k) :
    (I.adicFiltration M).GradedPiece n →ₗ[R] (I.adicFiltration M).GradedPiece (k + n) :=
  Submodule.mapQ ((I.adicFiltration M).stepSubmodule n)
    ((I.adicFiltration M).stepSubmodule (k + n))
    { toFun := fun x ↦ ⟨r • x.val, pow_add_smul_top_mem hr x.property⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add r x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (smul_comm r c x.val) }
    (fun x hx ↦ by
      rw [Submodule.mem_comap, Ideal.Filtration.mem_stepSubmodule_iff]
      rw [Ideal.Filtration.mem_stepSubmodule_iff] at hx
      change r • x.val ∈ (I.adicFiltration M).N (k + n + 1)
      simpa only [Nat.add_assoc] using pow_add_smul_top_mem hr hx)

private lemma smulPiece_gradedProj (I : Ideal R) (k n : ℕ) (r : R) (hr : r ∈ I ^ k)
    (x : (I.adicFiltration M).N n) :
    smulPiece (M := M) I k n r hr ((I.adicFiltration M).gradedProj n x) =
      (I.adicFiltration M).gradedProj (k + n) ⟨r • x.val, pow_add_smul_top_mem hr x.property⟩ := by
  rw [Ideal.Filtration.gradedProj_def, Ideal.Filtration.gradedProj_def]; rfl

private noncomputable def smulHom (I : Ideal R) (k : ℕ) :
    ↥(I ^ k) →+ Module.End R (I.adicFiltration M).AssociatedGraded where
  toFun r := DirectSum.toModule R ℕ _ fun n ↦
    (DirectSum.lof R ℕ _ (k + n)).comp (smulPiece (M := M) I k n r.val r.property)
  map_zero' := adicGraded_linearMap_ext fun n x ↦ by
    rw [LinearMap.zero_apply, DirectSum.toModule_lof, LinearMap.comp_apply, smulPiece_gradedProj,
      ((I.adicFiltration M).gradedProj_eq_zero_iff (k + n) _).mpr (by
        change (0 : R) • x.val ∈ _; rw [zero_smul]; exact Submodule.zero_mem _), map_zero]
  map_add' r s := adicGraded_linearMap_ext fun n x ↦ by
    simp only [LinearMap.add_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
      smulPiece_gradedProj, ← map_add]
    exact congrArg _ (congrArg ((I.adicFiltration M).gradedProj (k + n))
      (Subtype.ext (add_smul r.val s.val x.val)))

private lemma smulHom_lof (I : Ideal R) (k n : ℕ) (r : ↥(I ^ k))
    (z : (I.adicFiltration M).GradedPiece n) :
    smulHom (M := M) I k r (DirectSum.lof R ℕ _ n z) =
      DirectSum.lof R ℕ _ (k + n) (smulPiece (M := M) I k n r.val r.property z) :=
  DirectSum.toModule_lof R n z

private lemma smulHom_zero_deg (I : Ideal R) (r : ↥(I ^ 0)) :
    smulHom (M := M) I 0 r = r.val • LinearMap.id :=
  adicGraded_linearMap_ext fun n x ↦ by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smulHom_lof, smulPiece_gradedProj]
    rw [← map_smul, ← map_smul]
    exact lof_gradedProj_eq (Nat.zero_add n)
      (pow_add_smul_top_mem r.property x.property) (Submodule.smul_mem _ r.val x.property)

private lemma smulHom_comp (I : Ideal R) (j k : ℕ) (a : ↥(I ^ j)) (b : ↥(I ^ k)) :
    (smulHom (M := M) I j a).comp (smulHom (M := M) I k b) =
      smulHom (M := M) I (j +
          k) ⟨a.val * b.val, pow_add I j k ▸ Ideal.mul_mem_mul a.property b.property⟩ :=
  adicGraded_linearMap_ext fun n x ↦ by
    simp only [LinearMap.comp_apply, smulHom_lof, smulPiece_gradedProj]
    have hmul : a.val • b.val • x.val = (a.val * b.val) • x.val := (mul_smul a.val b.val x.val).symm
    have hmem := pow_add_smul_top_mem a.property (pow_add_smul_top_mem b.property x.property)
    rw [congrArg ((I.adicFiltration M).gradedProj (j + (k + n))) (Subtype.ext hmul :
      (⟨a.val • b.val • x.val, hmem⟩ : (I.adicFiltration M).N _) =
          ⟨(a.val * b.val) • x.val, hmul ▸ hmem⟩)]
    exact lof_gradedProj_eq (Nat.add_assoc j k n).symm _ _

private noncomputable def reesMon (I : Ideal R) (k : ℕ) (r : R) (hr : r ∈ I ^ k) : reesAlgebra I :=
  ⟨Polynomial.monomial k r, reesAlgebra.monomial_mem.mpr hr⟩

private noncomputable def reesActionFun (I : Ideal R) (f : reesAlgebra I) :
    Module.End R (I.adicFiltration M).AssociatedGraded :=
  ∑ k ∈ f.val.support, smulHom (M := M) I k ⟨f.val.coeff k, f.property k⟩

private lemma reesActionFun_eq_sum (I : Ideal R) (f : reesAlgebra I) {s : Finset ℕ}
    (hs : f.val.support ⊆ s) :
    reesActionFun (M := M) I f = ∑ k ∈ s, smulHom (M := M) I k ⟨f.val.coeff k, f.property k⟩ :=
  Finset.sum_subset hs fun k _ hk ↦ by
    rw [show (⟨f.val.coeff k, f.property k⟩ : ↥(I ^ k)) = 0 from
      Subtype.ext (Polynomial.notMem_support_iff.mp hk), map_zero]

private lemma reesActionFun_monomial (I : Ideal R) (k : ℕ) (r : ↥(I ^ k)) :
    reesActionFun (M := M) I (reesMon I k r.val r.property) = smulHom (M := M) I k r := by
  rw [reesActionFun_eq_sum I _ (Polynomial.support_monomial_subset k r.val), Finset.sum_singleton]
  exact congrArg (smulHom (M := M) I k) (Subtype.ext (Polynomial.coeff_monomial_same k r.val))

private noncomputable def reesActionAddHom (I : Ideal R) :
    reesAlgebra I →+ Module.End R (I.adicFiltration M).AssociatedGraded where
  toFun := reesActionFun (M := M) I
  map_zero' := by simp [reesActionFun]
  map_add' f g := by
    classical
    rw [reesActionFun_eq_sum I (f + g) Polynomial.support_add,
      reesActionFun_eq_sum I f Finset.subset_union_left,
      reesActionFun_eq_sum I g Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← map_add]; exact congrArg _ (Subtype.ext (Polynomial.coeff_add f.val g.val k))

private noncomputable def reesAction (I : Ideal R) :
    reesAlgebra I →ₐ[R] Module.End R (I.adicFiltration M).AssociatedGraded where
  toFun := reesActionAddHom (M := M) I
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    change reesActionFun (M := M) I 1 = 1
    rw [show (1 : reesAlgebra I) = reesMon I 0 1 (by simp) from Subtype.ext (by simp [reesMon]),
      reesActionFun_monomial I 0 ⟨1, by simp⟩, smulHom_zero_deg, one_smul]; rfl
  map_mul' f g := by
    change reesActionAddHom (M := M) I (f * g) =
      reesActionAddHom (M := M) I f * reesActionAddHom (M := M) I g
    conv_lhs => rw [reesAlgebra.as_sum_support f, reesAlgebra.as_sum_support g]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, map_sum]
    conv_rhs => rw [reesAlgebra.as_sum_support f, reesAlgebra.as_sum_support g]
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change reesActionFun (M := M) I (reesMon I j _ (f.property j) * reesMon I k _ (g.property k)) =
      reesActionFun (M := M) I (reesMon I j _ (f.property j)) *
        reesActionFun (M := M) I (reesMon I k _ (g.property k))
    rw [show reesMon I j _ (f.property j) * reesMon I k _ (g.property k) =
        reesMon I (j + k) _ (pow_add I j k ▸ Ideal.mul_mem_mul (f.property j) (g.property k)) from
        Subtype.ext (Polynomial.monomial_mul_monomial j k _ _),
      reesActionFun_monomial I (j + k) ⟨_, _⟩,
      reesActionFun_monomial I j ⟨_, f.property j⟩, reesActionFun_monomial I k ⟨_, g.property k⟩]
    exact (smulHom_comp I j k ⟨f.val.coeff j, f.property j⟩ ⟨g.val.coeff k, g.property k⟩).symm
  commutes' r := by
    change reesActionFun (M := M) I (algebraMap R (reesAlgebra I) r) = r • LinearMap.id
    rw [show algebraMap R (reesAlgebra I) r = reesMon I 0 r (by simp) from
      Subtype.ext (by simp only [reesMon, Polynomial.monomial_zero_left]; rfl),
      reesActionFun_monomial I 0 ⟨r, by simp⟩, smulHom_zero_deg]

private noncomputable local instance instModuleReesAlgebraAdicGraded (I : Ideal R) :
    Module (reesAlgebra I) (I.adicFiltration M).AssociatedGraded :=
  Module.compHom (I.adicFiltration M).AssociatedGraded (reesAction (M := M) I).toRingHom

private local instance instIsScalarTowerReesAlgebraAdicGraded (I : Ideal R) :
    IsScalarTower R (reesAlgebra I) (I.adicFiltration M).AssociatedGraded where
  smul_assoc r f z := by
    change reesAction (M := M) I (r • f) z = r • reesAction (M := M) I f z
    rw [map_smul, LinearMap.smul_apply]

private lemma monomial_smul_lof (I : Ideal R) (k n : ℕ) {r : R} (hr : r ∈ I ^ k)
    (z : (I.adicFiltration M).GradedPiece n) :
    reesMon I k r hr • DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece n z =
      DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece (k + n)
        (smulPiece (M := M) I k n r hr z) := by
  change reesActionFun (M := M) I (reesMon I k r hr) _ = _
  rw [reesActionFun_monomial I k ⟨r, hr⟩, smulHom_lof]

private noncomputable abbrev adicGradedPieceSubmodule (I : Ideal R) (n : ℕ) :
    Submodule R (I.adicFiltration M).AssociatedGraded :=
  LinearMap.range (DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece n)

private noncomputable local instance instDecompositionAdicGradedPieceSubmodule (I : Ideal R) :
    DirectSum.Decomposition (adicGradedPieceSubmodule (M := M) I) where
  decompose' := DirectSum.lmap fun n ↦
    LinearMap.rangeRestrict (DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece n)
  left_inv z := by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of n y =>
      rw [← DirectSum.lof_eq_of R, DirectSum.lmap_lof, DirectSum.lof_eq_of R]
      simp only [DirectSum.coeAddMonoidHom_of]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv z := by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of n y =>
      rcases y with ⟨_, y, rfl⟩
      simp only [DirectSum.coeAddMonoidHom_of]; rw [DirectSum.lmap_lof]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

private local instance instGradedSMulReesAlgebraAdicGraded (I : Ideal R) :
    SetLike.GradedSMul (reesAlgebra.grade I) (adicGradedPieceSubmodule (M := M) I) where
  smul_mem {k n f z} hf hz := by
    obtain ⟨r, hr, hfr⟩ := reesAlgebra.mem_grade_iff.mp hf; obtain ⟨y, rfl⟩ := hz
    rw [show f = reesMon I k r hr from Subtype.ext hfr.symm, monomial_smul_lof I k n hr]
    exact ⟨smulPiece (M := M) I k n r hr y, rfl⟩

private lemma adicGraded_module_finite (I : Ideal R) [Module.Finite R M] :
    Module.Finite (reesAlgebra I) (I.adicFiltration M).AssociatedGraded := by
  classical
  let ι := DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let t : Finset (I.adicFiltration M).AssociatedGraded :=
    s.image fun m ↦ ι 0 ((I.adicFiltration M).gradedProj 0 ⟨m, by simp⟩)
  let S : Submodule (reesAlgebra I) (I.adicFiltration M).AssociatedGraded :=
    Submodule.span (reesAlgebra I) (t : Set (I.adicFiltration M).AssociatedGraded)
  rw [Module.finite_def]; refine ⟨t, Submodule.eq_top_iff'.mpr fun z ↦ ?_⟩
  induction z using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    obtain ⟨⟨x, hx⟩, rfl⟩ := (I.adicFiltration M).gradedProj_surjective n y
    have hN := Ideal.adicFiltration_N I M n
    have hgoal : ∀ (u : M) (hu : u ∈ I ^ n • (⊤ : Submodule R M)),
        ι n ((I.adicFiltration M).gradedProj n ⟨u, hN.symm ▸ hu⟩) ∈ S := fun u hu ↦ by
      refine Submodule.smul_induction_on' hu (fun r hr m _ ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h₁ h₂ ↦ ?_)
      · let mk : M → (I.adicFiltration M).N n :=
          fun v ↦ ⟨r • v, hN.symm ▸ Submodule.smul_mem_smul hr Submodule.mem_top⟩
        refine Submodule.span_induction
          (p := fun m _ ↦ ι n ((I.adicFiltration M).gradedProj n (mk m)) ∈ S)
          ?_ ?_ ?_ ?_ (hs.symm ▸ Submodule.mem_top : m ∈ Submodule.span R (s : Set M))
        · intro m hm
          have hsm := S.smul_mem (reesMon I n r hr)
            (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))
          rw [monomial_smul_lof I n 0 hr, smulPiece_gradedProj] at hsm
          rwa [← lof_gradedProj_eq (Nat.add_zero n)
            (pow_add_smul_top_mem hr (by simp : m ∈ (I.adicFiltration M).N 0)) (mk m).property]
        · rw [((I.adicFiltration M).gradedProj_eq_zero_iff n (mk 0)).mpr
            (by change r • (0 : M) ∈ _; rw [smul_zero]; exact Submodule.zero_mem _), map_zero]
          exact S.zero_mem
        · intro m₁ m₂ _ _ h₁ h₂
          rw [show mk (m₁ + m₂) = mk m₁ + mk m₂ from Subtype.ext (smul_add r m₁ m₂),
            map_add, map_add]; exact S.add_mem h₁ h₂
        · intro c m _ hm
          rw [show mk (c • m) = c • mk m from Subtype.ext (smul_comm r c m),
            map_smul, map_smul, ← algebraMap_smul (reesAlgebra I) c]; exact S.smul_mem _ hm
      · rw [show (⟨u₁ + u₂, hN.symm ▸ Submodule.add_mem _ hu₁ hu₂⟩ : (I.adicFiltration M).N n) =
            ⟨u₁, hN.symm ▸ hu₁⟩ + ⟨u₂, hN.symm ▸ hu₂⟩ from rfl, map_add, map_add]
        exact S.add_mem h₁ h₂
    exact hgoal x (hN ▸ hx)

/-- For a finitely generated module `M` over a commutative Noetherian ring `R` and any ideal `I`,
only finitely many prime ideals occur as associated primes across all graded pieces of
`I.adicFiltration M`. -/
theorem finite_iUnion_associatedPrimes_adicGradedPiece [IsNoetherianRing R] [Module.Finite R M]
    (I : Ideal R) :
    (⋃ n : ℕ, associatedPrimes R ((I.adicFiltration M).GradedPiece n)).Finite := by
  have hFin : Module.Finite (reesAlgebra I) (I.adicFiltration M).AssociatedGraded :=
    adicGraded_module_finite (M := M) I
  have heq : ∀ n : ℕ, associatedPrimes R ((I.adicFiltration M).GradedPiece n) =
      associatedPrimes R (adicGradedPieceSubmodule (M := M) I n) := fun n ↦
    LinearEquiv.AssociatedPrimes.eq (LinearEquiv.ofInjective
      (DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece n) (DirectSum.of_injective n))
  simp_rw [heq]
  exact Submodule.finite_iUnion_associatedPrimes_grade (R₀ := R)
    (reesAlgebra.grade I) (adicGradedPieceSubmodule (M := M) I)

private lemma lof_apply_eq {I : Ideal R} {n : ℕ} (z : (I.adicFiltration M).GradedPiece n) :
    (DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece n z) n = z := by
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]

private lemma lof_apply_ne {I : Ideal R} {n m : ℕ} (h : m ≠ n)
    (z : (I.adicFiltration M).GradedPiece n) :
    (DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece n z) m = 0 := by
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h]

private lemma comp_smul {I : Ideal R} (n : ℕ) (r : R) (y : (I.adicFiltration M).AssociatedGraded) :
    (r • y) n = r • y n := map_smul (DirectSum.component R ℕ _ n) r y

private lemma comp_sum {ι : Type*} {I : Ideal R} (n : ℕ) (s : Finset ι)
    (f : ι → (I.adicFiltration M).AssociatedGraded) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  map_sum (DirectSum.component R ℕ _ n) f s

private lemma rees_smul_lof_coeff (I : Ideal R) (f : reesAlgebra I) {j m : ℕ} (hjm : j ≤ m)
    (w : (I.adicFiltration M).GradedPiece j) :
    DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece m
        ((f • DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece j w) m) =
      reesMon I (m - j) (f.val.coeff (m - j)) (f.property (m - j)) •
        DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece j w := by
  classical
  have hf_sum : f • DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece j w =
      ∑ k ∈ insert (m - j) f.val.support, DirectSum.lof R ℕ (I.adicFiltration M).GradedPiece (k + j)
        (smulPiece (M := M) I k j (f.val.coeff k) (f.property k) w) := by
    change reesActionFun (M := M) I f _ = _
    rw [reesActionFun_eq_sum I f (Finset.subset_insert (m - j) _), LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ smulHom_lof I k j ⟨f.val.coeff k, f.property k⟩ w
  rw [hf_sum, comp_sum, map_sum, monomial_smul_lof I (m - j) j (f.property (m - j)) w,
    Finset.sum_eq_single (m - j)]
  · have hcomp : ∀ {a b : ℕ} (_ : a = b) (z : (I.adicFiltration M).GradedPiece a),
        DirectSum.lof R ℕ _ b ((DirectSum.lof R ℕ _ a z) b) = DirectSum.lof R ℕ _ a z := by
      rintro a _ rfl z; exact congrArg _ (lof_apply_eq z)
    exact hcomp (Nat.sub_add_cancel hjm) _
  · intro k _ hkne; rw [lof_apply_ne (by omega : m ≠ k + j), map_zero]
  · intro hnot; exact (hnot (Finset.mem_insert_self _ _)).elim

private lemma mem_associatedPrimes_gradedPiece_eventually_const [IsNoetherianRing R]
    [Module.Finite R M] (I : Ideal R) {P : Ideal R} (hP : P.IsPrime) :
    ∃ N : ℕ, ∀ n ≥ N,
      (P ∈ associatedPrimes R ((I.adicFiltration M).GradedPiece n) ↔
        P ∈ associatedPrimes R ((I.adicFiltration M).GradedPiece N)) := by
  classical
  let gp := (I.adicFiltration M).GradedPiece; let G := (I.adicFiltration M).AssociatedGraded
  let ι := DirectSum.lof R ℕ gp
  have hFinG : Module.Finite (reesAlgebra I) G := adicGraded_module_finite (M := M) I
  have hNoethG : IsNoetherian (reesAlgebra I) G :=
    isNoetherian_of_isNoetherianRing_of_finite (reesAlgebra I) G
  let T : Submodule (reesAlgebra I) G :=
    { carrier := {y : G | ∃ s ∉ P, s • y = 0}
      zero_mem' := ⟨1, hP.one_notMem, smul_zero 1⟩
      add_mem' := fun {y₁ y₂} ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ ↦
        ⟨s₁ * s₂, fun hm ↦ (hP.mem_or_mem hm).elim hs₁ hs₂, by
          rw [smul_add, mul_smul, smul_comm s₁ s₂ y₁, h₁, smul_zero, zero_add,
            mul_smul, h₂, smul_zero]⟩
      smul_mem' := fun f y ⟨s, hs, hy⟩ ↦ ⟨s, hs, by
        rw [← algebraMap_smul (reesAlgebra I) s, smul_smul, mul_comm, ← smul_smul,
          algebraMap_smul, hy, smul_zero]⟩ }
  let L : Submodule (reesAlgebra I) G :=
    { carrier := {y : G | ∀ p ∈ P, p • y ∈ T}
      zero_mem' := fun p _ ↦ by rw [smul_zero]; exact T.zero_mem
      add_mem' := fun h₁ h₂ p hp ↦ by rw [smul_add]; exact T.add_mem (h₁ p hp) (h₂ p hp)
      smul_mem' := fun f y hy p hp ↦ by
        rw [← algebraMap_smul (reesAlgebra I) p, smul_smul, mul_comm, ← smul_smul,
          algebraMap_smul]; exact T.smul_mem f (hy p hp) }
  have hT_hom : ∀ (y : G) (n : ℕ), y ∈ T → ι n (y n) ∈ T := fun y n ⟨s, hs, hy⟩ ↦
    ⟨s, hs, by rw [← map_smul, show s • y n = 0 by rw [← comp_smul, hy]; rfl, map_zero]⟩
  have hL_hom : ∀ (y : G) (n : ℕ), y ∈ L → ι n (y n) ∈ L := fun y n hy p hp ↦ by
    have hcomp := hT_hom (p • y) n (hy p hp); rwa [comp_smul, map_smul] at hcomp
  have hchar : ∀ n : ℕ, P ∈ associatedPrimes R (gp n) ↔ ∃ x : gp n, ι n x ∈ L ∧ ι n x ∉ T := by
    intro n; rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]; constructor
    · rintro ⟨_, x, hx⟩
      refine ⟨x, fun p hp ↦ ⟨1, hP.one_notMem, ?_⟩, fun ⟨s, hs, hsx⟩ ↦ hs ?_⟩
      · have hpx : p • x = 0 := by
          have : p ∈ (⊥ : Submodule R (gp n)).colon {x} := hx ▸ hp
          simpa only [Submodule.mem_colon_singleton, Submodule.mem_bot] using this
        rw [one_smul, ← map_smul, hpx, map_zero]
      · rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
        have h0 := congrArg (fun g : G ↦ g n) hsx; rw [comp_smul, lof_apply_eq] at h0; exact h0
    · rintro ⟨x, hxL, hxT⟩
      obtain ⟨S, hS⟩ := IsNoetherian.noetherian P
      have hchoose : ∀ p : S, ∃ s ∉ P, s • (p.val • x) = 0 := fun p ↦ by
        obtain ⟨s, hs, hsp⟩ := hxL p.val (hS ▸ Submodule.subset_span p.property)
        have h0 := congrArg (fun g : G ↦ g n) hsp
        rw [comp_smul, comp_smul, lof_apply_eq] at h0; exact ⟨s, hs, h0⟩
      choose sf hsf_not hsf_zero using hchoose
      let s : R := ∏ p : S, sf p
      have hs_not : s ∉ P := Submonoid.prod_mem P.primeCompl fun p _ ↦ hsf_not p
      refine ⟨hP, s • x, le_antisymm ?_ fun t ht ↦ ?_⟩
      · rw [← hS, Submodule.span_le]; intro p hpS
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot]
        let p' : S := ⟨p, hpS⟩
        rw [show s = (∏ q ∈ Finset.univ.erase p', sf q) * sf p' by
          rw [mul_comm, Finset.mul_prod_erase Finset.univ sf (Finset.mem_univ p')],
          mul_smul, smul_comm p (∏ q ∈ Finset.univ.erase p', sf q),
          smul_comm p (sf p'), hsf_zero p', smul_zero]
      · rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at ht; by_contra htP
        exact hxT ⟨t * s, fun hts ↦ (hP.mem_or_mem hts).elim htP hs_not, by
          rw [← map_smul, mul_smul, ht, map_zero]⟩
  obtain ⟨gens, hgens⟩ := IsNoetherian.noetherian L
  let d : ℕ := gens.sup fun y ↦ y.support.sup id
  let H : Set G := {z : G | ∃ j ≤ d, ∃ w : gp j, z = ι j w ∧ z ∈ L}
  have hL_eq_spanH : L = Submodule.span (reesAlgebra I) H := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨_, _, _, _, hzL⟩ ↦ hzL)
    rw [← hgens, Submodule.span_le]; intro y hy
    have hyL : y ∈ L := hgens ▸ Submodule.subset_span hy
    rw [SetLike.mem_coe, show y = ∑ j ∈ y.support, ι j (y j) from by
      have h := (DFinsupp.sum_single (f := y)).symm; rw [DFinsupp.sum] at h; exact h]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.subset_span ⟨j, ?_, y j, rfl, hL_hom y j hyL⟩
    exact (Finset.le_sup (f := id) hj).trans (Finset.le_sup (f := fun g : G ↦ g.support.sup id) hy)
  have hstep : ∀ m ≥ d, (∀ x : gp m, ι m x ∈ L → ι m x ∈ T) →
      (∀ x : gp (m + 1), ι (m + 1) x ∈ L → ι (m + 1) x ∈ T) := fun m hm hTm x hxL ↦ by
    rw [hL_eq_spanH, Finsupp.mem_span_iff_linearCombination] at hxL; obtain ⟨c, hc⟩ := hxL
    have hx_eq : ι (m + 1) x = ∑ u ∈ c.support, ι (m + 1) (((c u) • (u : G)) (m + 1)) := by
      have hcomp := congrArg (fun g : G ↦ g (m + 1)) hc; rw [lof_apply_eq] at hcomp
      rw [← hcomp, Finsupp.linearCombination_apply, Finsupp.sum, comp_sum, map_sum]
    rw [hx_eq]; refine Submodule.sum_mem T fun u _ ↦ ?_
    obtain ⟨j, hjd, w, hu_eq, huL⟩ := u.property; have hjm : j ≤ m := hjd.trans hm
    rw [hu_eq, rees_smul_lof_coeff I (c u) (Nat.le_succ_of_le hjm) w]
    have hpow_eq : I ^ (m + 1 - j) = I * I ^ (m - j) := by
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
    have hmul_T : ∀ r : R, (hr : r ∈ I * I ^ (m - j)) →
        reesMon I (m + 1 - j) r (hpow_eq.symm ▸ hr) • ι j w ∈ T := fun r hr ↦ by
      induction hr using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        have hmon : reesMon I (m + 1 - j) (a * b) (hpow_eq.symm ▸ Ideal.mul_mem_mul ha hb) =
            reesMon I 1 a ((pow_one I).symm ▸ ha) * reesMon I (m - j) b hb := Subtype.ext (by
          rw [Subalgebra.coe_mul, reesMon, reesMon, reesMon, Polynomial.monomial_mul_monomial,
            show 1 + (m - j) = m + 1 - j by omega])
        rw [hmon, mul_smul]
        have hvL : reesMon I (m - j) b hb • ι j w ∈ L := L.smul_mem _ (hu_eq ▸ huL)
        rw [monomial_smul_lof I (m - j) j hb] at hvL ⊢
        have hvT : ∀ {k : ℕ} (_ : k = m) (z : gp k), ι k z ∈ L → ι k z ∈ T := by
          rintro k rfl z hz; exact hTm z hz
        exact T.smul_mem _ (hvT (Nat.sub_add_cancel hjm) _ hvL)
      | add r₁ hr₁ r₂ hr₂ h₁ h₂ =>
        rw [show reesMon I (m + 1 - j) (r₁ + r₂) (hpow_eq.symm ▸ Ideal.add_mem _ hr₁ hr₂) =
            reesMon I (m + 1 - j) r₁ (hpow_eq.symm ▸ hr₁) +
            reesMon I (m + 1 - j) r₂ (hpow_eq.symm ▸ hr₂) from
            Subtype.ext (map_add (Polynomial.monomial (m + 1 - j)) r₁ r₂), add_smul]
        exact T.add_mem h₁ h₂
    exact hmul_T ((c u).val.coeff (m + 1 - j)) (hpow_eq ▸ (c u).property (m + 1 - j))
  by_cases hzero : ∃ n₀ ≥ d, P ∉ associatedPrimes R (gp n₀)
  · obtain ⟨n₀, hn₀d, hn₀⟩ := hzero
    have hall : ∀ m ≥ n₀, ∀ x : gp m, ι m x ∈ L → ι m x ∈ T := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => exact fun x hxL ↦ by by_contra hxT; exact hn₀ ((hchar n₀).mpr ⟨x, hxL, hxT⟩)
      | succ k hk ih => exact hstep k (hn₀d.trans hk) ih
    refine ⟨n₀, fun n hn ↦ iff_of_false (fun hmem ↦ ?_) hn₀⟩
    obtain ⟨x, hxL, hxT⟩ := (hchar n).mp hmem; exact hxT (hall n hn x hxL)
  · push Not at hzero; exact ⟨d, fun n hn ↦ iff_of_true (hzero n hn) (hzero d le_rfl)⟩

/-- **Brodmann's theorem for associated graded pieces.** For any finitely generated module `M` over
a commutative Noetherian ring `R` and any ideal `I`, the set of associated primes
`associatedPrimes R ((I.adicFiltration M).GradedPiece n)` is eventually constant in `n`. -/
theorem associatedPrimes_gradedPiece_eventually_constant [IsNoetherianRing R] [Module.Finite R M]
    (I : Ideal R) :
    ∃ N : ℕ, ∀ n ≥ N,
      associatedPrimes R ((I.adicFiltration M).GradedPiece n) =
        associatedPrimes R ((I.adicFiltration M).GradedPiece N) := by
  classical
  have hfin := finite_iUnion_associatedPrimes_adicGradedPiece (M := M) I
  let S : Finset (Ideal R) := hfin.toFinset
  have hP_stab : ∀ P : S, ∃ N : ℕ, ∀ n ≥ N,
      (P.val ∈ associatedPrimes R ((I.adicFiltration M).GradedPiece n) ↔
        P.val ∈ associatedPrimes R ((I.adicFiltration M).GradedPiece N)) := fun P ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hfin.mem_toFinset.mp P.property)
    exact mem_associatedPrimes_gradedPiece_eventually_const (M := M) I hm.isPrime
  choose N_of hN_of using hP_stab
  let N : ℕ := Finset.univ.sup N_of
  refine ⟨N, fun n hn ↦ Set.ext fun P ↦ ?_⟩
  by_cases hPS : P ∈ S
  · have hle : N_of ⟨P, hPS⟩ ≤ N := Finset.le_sup (Finset.mem_univ (⟨P, hPS⟩ : S))
    exact (hN_of ⟨P, hPS⟩ n (hle.trans hn)).trans (hN_of ⟨P, hPS⟩ N hle).symm
  · have hnot : ∀ m : ℕ, P ∉ associatedPrimes R ((I.adicFiltration M).GradedPiece m) :=
      fun m hm ↦ hPS (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨m, hm⟩))
    exact iff_of_false (hnot n) (hnot N)

end ReesAction

/-! ### Brodmann's theorem for adic quotients and asymptotic associated primes -/

section BrodmannQuotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma adic_quotient_short_exact (I : Ideal R) (n : ℕ) :
    associatedPrimes R ((I.adicFiltration M).GradedPiece n) ⊆
        associatedPrimes R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) ∧
      associatedPrimes R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) ⊆
        associatedPrimes R ((I.adicFiltration M).GradedPiece n) ∪
          associatedPrimes R (M ⧸ (I ^ n • (⊤ : Submodule R M))) := by
  have hle : I ^ (n + 1) • (⊤ : Submodule R M) ≤ I ^ n • ⊤ := by
    simpa only [Ideal.adicFiltration_N] using (I.adicFiltration M).mono n
  let ι : (I.adicFiltration M).GradedPiece n →ₗ[R] M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)) :=
    Submodule.mapQ ((I.adicFiltration M).stepSubmodule n) (I ^ (n + 1) • ⊤)
      ((I.adicFiltration M).N n).subtype fun x hx ↦ by
        rw [Ideal.Filtration.mem_stepSubmodule_iff, Ideal.adicFiltration_N] at hx; exact hx
  have hι_apply : ∀ x : (I.adicFiltration M).N n,
      ι ((I.adicFiltration M).gradedProj n x) = Submodule.Quotient.mk x.val := fun x ↦ by
    rw [Ideal.Filtration.gradedProj_def]; rfl
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    obtain ⟨x, rfl⟩ := (I.adicFiltration M).gradedProj_surjective n z
    rw [LinearMap.mem_ker, hι_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact ((I.adicFiltration M).gradedProj_eq_zero_iff n x).mpr (by rwa [Ideal.adicFiltration_N])
  have hexact : Function.Exact ι (Submodule.factor hle) := by
    rw [LinearMap.exact_iff]; ext y; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Submodule.mkQ_apply]; constructor
    · intro hm
      have hm' : m ∈ (I.adicFiltration M).N n :=
        (Ideal.adicFiltration_N I M n).symm ▸ (Submodule.Quotient.mk_eq_zero _).mp hm
      exact ⟨(I.adicFiltration M).gradedProj n ⟨m, hm'⟩, hι_apply ⟨m, hm'⟩⟩
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := (I.adicFiltration M).gradedProj_surjective n z; rw [hι_apply] at hz
      exact (Submodule.Quotient.mk_eq_zero _).mpr <| (sub_sub_cancel x.val m) ▸ Submodule.sub_mem _
        ((Ideal.adicFiltration_N I M n) ▸ x.property) (hle ((Submodule.Quotient.eq _).mp hz))
  exact ⟨associatedPrimes.subset_of_injective hι_inj,
    associatedPrimes.subset_union_of_exact hι_inj hexact⟩

private lemma antitone_finite_set_eventually_const {α : Type*} (D : ℕ → Set α)
    (hant : ∀ n : ℕ, D (n + 1) ⊆ D n) (hfin : (D 0).Finite) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, D k = D k₀ := by
  classical
  have hfin_n : ∀ n : ℕ, (D n).Finite := fun n ↦ hfin.subset (by
    induction n with | zero => exact Set.Subset.rfl | succ n ih => exact (hant n).trans ih)
  let c : ℕ → ℕ := fun n ↦ (hfin_n n).toFinset.card
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀_min⟩ := WellFounded.has_min Nat.lt_wfRel.wf (Set.range c) ⟨c 0, 0, rfl⟩
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hsub : D k ⊆ D k₀ := by
    induction k, hk using Nat.le_induction with
    | base => exact Set.Subset.rfl | succ m _ ih => exact (hant m).trans ih
  have hfin_eq : (hfin_n k).toFinset = (hfin_n k₀).toFinset :=
    Finset.eq_of_subset_of_card_le
      (fun a ha ↦ (hfin_n k₀).mem_toFinset.mpr (hsub ((hfin_n k).mem_toFinset.mp ha)))
      (not_lt.mp (hk₀_min (c k) ⟨k, rfl⟩))
  ext a; rw [← (hfin_n k).mem_toFinset, ← (hfin_n k₀).mem_toFinset, hfin_eq]

/-- **Brodmann's theorem for modules.** For any finitely generated module `M` over a commutative
Noetherian ring `R` and any ideal `I`, the set `associatedPrimes R (M ⧸ (I ^ n • ⊤))` is
eventually constant in `n`. -/
theorem associatedPrimes_quotient_pow_smul_eventually_constant [IsNoetherianRing R]
    [Module.Finite R M] (I : Ideal R) :
    ∃ N : ℕ, ∀ n ≥ N,
      associatedPrimes R (M ⧸ (I ^ n • (⊤ : Submodule R M))) =
        associatedPrimes R (M ⧸ (I ^ N • (⊤ : Submodule R M))) := by
  obtain ⟨N₁, hN₁⟩ := associatedPrimes_gradedPiece_eventually_constant (M := M) I
  let T : Set (Ideal R) := associatedPrimes R ((I.adicFiltration M).GradedPiece N₁)
  let Q : ℕ → Set (Ideal R) := fun n ↦ associatedPrimes R (M ⧸ (I ^ n • (⊤ : Submodule R M)))
  let D : ℕ → Set (Ideal R) := fun k ↦ Q (N₁ + 1 + k) \ T
  have hT_sub : ∀ k : ℕ, T ⊆ Q (N₁ + 1 + k) := fun k ↦ by
    rw [show N₁ + 1 + k = (N₁ + k) + 1 by omega]; dsimp only [T]
    rw [← hN₁ (N₁ + k) (Nat.le_add_right N₁ k)]
    exact (adic_quotient_short_exact (M := M) I (N₁ + k)).1
  have hant : ∀ k : ℕ, D (k + 1) ⊆ D k := fun k P ⟨hPmem, hPnotT⟩ ↦ by
    rcases (adic_quotient_short_exact (M := M) I (N₁ + 1 + k)).2 hPmem with hPG | hPQ
    · rw [hN₁ (N₁ + 1 + k) (by omega)] at hPG; exact (hPnotT hPG).elim
    · exact ⟨hPQ, hPnotT⟩
  obtain ⟨k₀, hk₀⟩ := antitone_finite_set_eventually_const D hant
    ((associatedPrimes.finite R (M ⧸ (I ^ (N₁ + 1) • (⊤ : Submodule R M)))).subset Set.sdiff_subset)
  refine ⟨N₁ + 1 + k₀, fun n hn ↦ ?_⟩
  have hsplit : ∀ k, Q (N₁ + 1 + k) = T ∪ D k := fun k ↦ (Set.union_sdiff_cancel (hT_sub k)).symm
  change Q n = Q (N₁ + 1 + k₀)
  rw [show Q n = Q (N₁ + 1 + (n - (N₁ + 1))) by rw [show N₁ + 1 + (n - (N₁ + 1)) = n by omega],
    hsplit, hk₀ (n - (N₁ + 1)) (by omega), ← hsplit]

/-- **Brodmann's theorem for ideals.** For any ideal `I` of a commutative Noetherian ring `R`, the
set `associatedPrimes R (R ⧸ I ^ n)` is eventually constant in `n`. -/
theorem associatedPrimes_quotient_pow_eventually_constant [IsNoetherianRing R] (I : Ideal R) :
    ∃ N : ℕ, ∀ n ≥ N, associatedPrimes R (R ⧸ I ^ n) = associatedPrimes R (R ⧸ I ^ N) := by
  obtain ⟨N, hN⟩ := associatedPrimes_quotient_pow_smul_eventually_constant (M := R) I
  have heq : ∀ n : ℕ,
      associatedPrimes R (R ⧸ (I ^ n • (⊤ : Submodule R R))) = associatedPrimes R (R ⧸ I ^ n) :=
    fun n ↦ LinearEquiv.AssociatedPrimes.eq (Submodule.quotEquivOfEq _ _ (by
      rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]))
  exact ⟨N, fun n hn ↦ by rw [← heq n, ← heq N]; exact hN n hn⟩

end BrodmannQuotient

/-! ### Asymptotic associated primes `𝒜(I)` -/

section AsymptoticAssociatedPrimes

variable {R : Type*} [CommRing R]

/-- The set of asymptotic associated primes of an ideal `I`, consisting of those prime ideals `P`
that belong to `associatedPrimes R (R ⧸ I ^ n)` for all sufficiently large `n`. -/
def asymptoticAssociatedPrimes (I : Ideal R) : Set (Ideal R) :=
  {P : Ideal R | ∀ᶠ n in Filter.atTop, P ∈ associatedPrimes R (R ⧸ I ^ n)}

/-- Definitional unfolding of `Ideal.asymptoticAssociatedPrimes`. -/
lemma asymptoticAssociatedPrimes_def (I : Ideal R) :
    I.asymptoticAssociatedPrimes =
      {P : Ideal R | ∀ᶠ n in Filter.atTop, P ∈ associatedPrimes R (R ⧸ I ^ n)} := (rfl)

/-- Membership criterion for `Ideal.asymptoticAssociatedPrimes`. -/
@[simp, grind =]
lemma mem_asymptoticAssociatedPrimes_iff {I P : Ideal R} :
    P ∈ I.asymptoticAssociatedPrimes ↔
      ∀ᶠ n in Filter.atTop, P ∈ associatedPrimes R (R ⧸ I ^ n) := Iff.rfl

/-- Over a commutative Noetherian ring `R`, `associatedPrimes R (R ⧸ I ^ n)` eventually equals
`I.asymptoticAssociatedPrimes`. -/
theorem exists_associatedPrimes_quotient_pow_eq_asymptotic [IsNoetherianRing R] (I : Ideal R) :
    ∃ N : ℕ, ∀ n ≥ N, associatedPrimes R (R ⧸ I ^ n) = I.asymptoticAssociatedPrimes := by
  obtain ⟨N, hN⟩ := I.associatedPrimes_quotient_pow_eventually_constant
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hN n hn]; ext P; rw [mem_asymptoticAssociatedPrimes_iff, Filter.eventually_atTop]; constructor
  · exact fun hP ↦ ⟨N, fun m hm ↦ (hN m hm).symm ▸ hP⟩
  · rintro ⟨M, hM⟩; exact (hN (max N M) (le_max_left N M)) ▸ hM (max N M) (le_max_right N M)

/-- Over a commutative Noetherian ring `R`, `I.asymptoticAssociatedPrimes` is finite. -/
theorem asymptoticAssociatedPrimes_finite [IsNoetherianRing R] (I : Ideal R) :
    I.asymptoticAssociatedPrimes.Finite := by
  obtain ⟨N, hN⟩ := I.exists_associatedPrimes_quotient_pow_eq_asymptotic
  rw [← hN N le_rfl]; exact associatedPrimes.finite R (R ⧸ I ^ N)

/-- Every asymptotic associated prime of an ideal `I` is a prime ideal. -/
theorem isPrime_of_mem_asymptoticAssociatedPrimes {I P : Ideal R}
    (hP : P ∈ I.asymptoticAssociatedPrimes) : P.IsPrime :=
  (mem_asymptoticAssociatedPrimes_iff.mp hP).exists.choose_spec.isPrime

/-- Every asymptotic associated prime of an ideal `I` contains `I`. -/
theorem le_of_mem_asymptoticAssociatedPrimes {I P : Ideal R}
    (hP : P ∈ I.asymptoticAssociatedPrimes) : I ≤ P := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (mem_asymptoticAssociatedPrimes_iff.mp hP)
  have hn : P ∈ associatedPrimes R (R ⧸ I ^ max N 1) := hN (max N 1) (le_max_left N 1)
  refine hn.isPrime.le_of_pow_le (n := max N 1) fun r hr ↦ hn.annihilator_le ?_
  rw [Submodule.mem_annihilator]; intro x _
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I ^ max N 1) (r * y) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right y (I ^ max N 1) hr

/-- Over a Noetherian graded commutative ring, every asymptotic associated prime of a homogeneous
ideal is homogeneous. -/
theorem isHomogeneous_of_mem_asymptoticAssociatedPrimes {ι σ : Type*} [IsNoetherianRing R]
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ι → σ} [GradedRing 𝒜]
    {I P : Ideal R} (hI : I.IsHomogeneous 𝒜) (hP : P ∈ I.asymptoticAssociatedPrimes) :
    P.IsHomogeneous 𝒜 := by
  obtain ⟨n, hn⟩ := (mem_asymptoticAssociatedPrimes_iff.mp hP).exists
  exact (hI.pow n).isHomogeneous_of_mem_associatedPrimes_quotient hn

/-- The unit ideal has no asymptotic associated primes. -/
theorem asymptoticAssociatedPrimes_top : (⊤ : Ideal R).asymptoticAssociatedPrimes = ∅ := by
  ext P; simp only [Set.mem_empty_iff_false, iff_false, mem_asymptoticAssociatedPrimes_iff]
  intro hP; obtain ⟨n, hn⟩ := hP.exists
  have hsub : Subsingleton (R ⧸ (⊤ : Ideal R) ^ n) := by
    rw [show (⊤ : Ideal R) ^ n = ⊤ by simp]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  exact not_isAssociatedPrime_of_subsingleton hn

/-- Concrete non-vacuity computation over `ℤ`: the asymptotic associated primes of `(2)` consist
precisely of `{(2)}`. -/
theorem asymptoticAssociatedPrimes_span_two_int :
    (Ideal.span {(2 : ℤ)}).asymptoticAssociatedPrimes = {Ideal.span {(2 : ℤ)}} := by
  have hmax2 : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  ext P; simp only [Set.mem_singleton_iff]; constructor
  · exact fun hP ↦ (hmax2.eq_of_le (isPrime_of_mem_asymptoticAssociatedPrimes hP).ne_top
      (le_of_mem_asymptoticAssociatedPrimes hP)).symm
  · rintro rfl
    rw [mem_asymptoticAssociatedPrimes_iff, Filter.eventually_atTop]; refine ⟨1, fun n hn ↦ ?_⟩
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    have hpow : (2 : ℤ) * (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    refine ⟨hmax2.isPrime, Ideal.Quotient.mk _ ((2 : ℤ) ^ (n - 1)), le_antisymm ?_ fun r hr ↦ ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ n) ((2 : ℤ) * (2 : ℤ) ^ (n - 1)) = 0
      rw [hpow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    · rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
      change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ n) (r * (2 : ℤ) ^ (n - 1)) = 0 at hr
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
      obtain ⟨k, hk⟩ := hr; rw [← hpow] at hk
      rw [Ideal.mem_span_singleton]
      exact ⟨k, mul_right_cancel₀ (pow_ne_zero (n - 1) (by decide : (2 : ℤ) ≠ 0))
        (by rw [hk, mul_right_comm])⟩

end AsymptoticAssociatedPrimes

end Ideal
