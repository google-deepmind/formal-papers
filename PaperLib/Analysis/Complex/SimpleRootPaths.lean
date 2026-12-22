module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous Simple Root Branches and Spectral Arcs Over Intervals

This module establishes global continuous branch selection for polynomial families and square
matrices over the unit interval `[0, 1]` and its homeomorphs (compact real intervals `[a, b]` and
compact Jordan arcs) whenever every fiber is separable, together with injectivity and pairwise
disjointness of the resulting spectral arcs under fiberwise spectral separation:

1. **Continuous simple root branches over `[0, 1]`, homeomorphs, and `[a, b]`**:
   Using the root-space covering theorem `TauCeti.Polynomial.isCoveringMap_fst_isRoot` and path
   lifting `IsCoveringMap.liftPath` (with uniqueness `IsCoveringMap.eq_of_comp_eq`), any family
   `F : unitInterval → 𝕜[X]` of constant degree `d`, continuous coefficients up to degree `d`, and
   separable fibers over a complete algebraically closed nontrivially normed field `𝕜` admits `d`
   global continuous root functions `r : Fin d → C(unitInterval, 𝕜)` that remain pointwise
   distinct, exhaust the roots of `F t`, and factor `F t` at every parameter `t`
   (`Polynomial.exists_continuous_roots_of_separable_unitInterval`, with monic specialization and
   transfers to arbitrary `e : unitInterval ≃ₜ P` and `Set.Icc a b` for `a ≤ b`).
2. **Characteristic polynomial continuity and continuous eigenvalue curves**:
   Composing `TauCeti.Topology.Instances.Matrix`'s `Matrix.continuous_charpoly_coeff` with a
   continuous matrix family `A : B → Matrix n n R` yields `Matrix.continuous_coeff_charpoly`.
   For continuous `A : P → Matrix (Fin n) (Fin n) 𝕜` with `(A p).charpoly.Separable` everywhere
   (condition `(S)`) over `P ≃ₜ unitInterval`, extracting roots of the characteristic polynomial
   produces `n` global continuous eigenvalue curves `lam : Fin n → C(P, 𝕜)`
   (`Matrix.exists_continuous_eigenvalues_of_separable_unitInterval` and transfers).
3. **Disjoint injective spectral arcs under `(S)` and `(N2)`**:
   When a family additionally satisfies fiberwise spectral disjointness
   `∀ s t, s ≠ t → Disjoint (spectrum 𝕜 (A s)) (spectrum 𝕜 (A t))` (condition `(N2)`), each
   eigenvalue branch `lam j` is injective (hence a closed topological embedding / Jordan arc),
   the `n` spectral ranges `Set.range (lam j)` are pairwise disjoint, and their union equals
   `⋃ t, spectrum 𝕜 (A t)`.
4. **Nontrivial witnesses and circle monodromy sharpness**:
   - `Matrix.upperShearFamily` gives an explicit continuous, non-diagonal upper-triangular
     `2 × 2` complex matrix family on `unitInterval` satisfying both `(S)` and `(N2)`.
   - `Polynomial.circleMonodromyPoly` (`z ↦ X ^ 2 - C (z : ℂ)`) and `Matrix.circleCompanionFamily`
     have constant degree `2`, continuous coefficients, and separable fibers at every point of
     `Circle`, yet admit no continuous global root or eigenvalue selection over `Circle`, showing
     that simple connectivity / interval base hypotheses are essential.

## Main declarations

* `Polynomial.exists_continuous_roots_of_separable_unitInterval`,
  `Polynomial.exists_continuous_roots_of_separable_monic_unitInterval`,
  `Polynomial.exists_continuous_roots_of_separable_homeomorph_unitInterval`,
  `Polynomial.exists_continuous_roots_of_separable_monic_homeomorph_unitInterval`,
  `Polynomial.exists_continuous_roots_of_separable_Icc`,
  `Polynomial.exists_continuous_roots_of_separable_monic_Icc`: global continuous simple root
  branches over `[0, 1]`, homeomorphs of `[0, 1]`, and compact intervals `[a, b]`.
* `Matrix.continuous_coeff_charpoly`: continuity of characteristic polynomial coefficients for
  continuous matrix families over commutative topological rings.
* `Matrix.exists_continuous_eigenvalues_of_separable_unitInterval`,
  `Matrix.exists_continuous_eigenvalues_of_separable_homeomorph_unitInterval`,
  `Matrix.exists_continuous_eigenvalues_of_separable_Icc`: global continuous eigenvalue curves for
  separable continuous matrix families.
* `Matrix.eigenvalues_injective_and_pairwise_disjoint_of_disjoint_spectrum`,
  `Matrix.exists_continuous_eigenvalues_disjoint_unitInterval`,
  `Matrix.exists_continuous_eigenvalues_disjoint_homeomorph_unitInterval`,
  `Matrix.exists_continuous_eigenvalues_disjoint_Icc`: injectivity, pairwise disjointness of
  ranges, and spectral union characterization under `(S)` and `(N2)`.
* `Matrix.upperShearFamily`, `Matrix.upperShearFamily_witness`: explicit non-diagonal `Fin 2`
  continuous matrix family on `unitInterval` satisfying `(S)` and `(N2)`.
* `Polynomial.circleMonodromyPoly`, `Polynomial.not_exists_continuous_isRoot_circleMonodromyPoly`,
  `Polynomial.not_exists_continuous_roots_circleMonodromyPoly`, `Matrix.circleCompanionFamily`,
  `Matrix.not_exists_continuous_eigenvalues_circleCompanionFamily`: monodromy obstruction over
  `Circle` despite everywhere separable fibers.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Function

namespace Polynomial

section UnitIntervalRoots

/-- Over a complete algebraically closed nontrivially normed field `𝕜`, any polynomial family
`F : unitInterval → 𝕜[X]` of constant degree `d` with continuous coefficients up to degree `d`
and separable fibers admits `d` global continuous root branches `r : Fin d → C(unitInterval, 𝕜)`
that are pointwise distinct, exhaust the roots of `F t`, and factor `F t` at every `t`. -/
theorem exists_continuous_roots_of_separable_unitInterval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {d : ℕ} {F : unitInterval → 𝕜[X]}
    (hF : ∀ i ≤ d, Continuous fun t ↦ (F t).coeff i) (hdeg : ∀ t, (F t).natDegree = d)
    (hsep : ∀ t, (F t).Separable) :
    ∃ r : Fin d → C(unitInterval, 𝕜),
      (∀ t, Function.Injective (fun j ↦ r j t)) ∧
      (∀ t z, (F t).IsRoot z ↔ ∃ j, r j t = z) ∧
      (∀ t, F t = C ((F t).coeff d) * ∏ j : Fin d, (X - C (r j t))) := by
  classical
  let E := {q : unitInterval × 𝕜 // (F q.1).IsRoot q.2}
  let p : E → unitInterval := fun q ↦ q.val.1
  have hcov : IsCoveringMap p := TauCeti.Polynomial.isCoveringMap_fst_isRoot hF hdeg hsep
  have hcard : (F 0).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep 0)),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let e₀ := (F 0).roots.toFinset.equivFinOfCardEq hcard
  let z₀ : Fin d → 𝕜 := fun j ↦ (e₀.symm j).val
  have hz₀_inj : Function.Injective z₀ := Subtype.val_injective.comp e₀.symm.injective
  have hz₀_root : ∀ j : Fin d, (F 0).IsRoot (z₀ j) := fun j ↦
    (mem_roots (hsep 0).ne_zero).1 (Multiset.mem_toFinset.1 (e₀.symm j).property)
  let q₀ : Fin d → E := fun j ↦ ⟨(0, z₀ j), hz₀_root j⟩
  let γ : C(unitInterval, unitInterval) := ContinuousMap.id unitInterval
  let Γ : Fin d → C(unitInterval, E) := fun j ↦ hcov.liftPath γ (q₀ j) rfl
  have hΓ_fst : ∀ j t, (Γ j t).val.1 = t := fun j t ↦
    congrFun (hcov.liftPath_lifts γ (q₀ j) rfl) t
  have hΓ_zero : ∀ j, Γ j 0 = q₀ j := fun j ↦ hcov.liftPath_zero γ (q₀ j) rfl
  let r : Fin d → C(unitInterval, 𝕜) := fun j ↦
    ⟨fun t ↦ (Γ j t).val.2, continuous_snd.comp (continuous_subtypeVal.comp (Γ j).continuous)⟩
  have hroot : ∀ j t, (F t).IsRoot (r j t) := fun j t ↦ by
    have hmem := (Γ j t).property
    rwa [hΓ_fst j t] at hmem
  have hinj : ∀ t, Function.Injective (fun j ↦ r j t) := by
    intro t i j hij
    have hpt : Γ i t = Γ j t := Subtype.ext (Prod.ext ((hΓ_fst i t).trans (hΓ_fst j t).symm) hij)
    have hcomp : p ∘ Γ i = p ∘ Γ j :=
      (hcov.liftPath_lifts γ (q₀ i) rfl).trans (hcov.liftPath_lifts γ (q₀ j) rfl).symm
    have hpath : (Γ i : unitInterval → E) = Γ j :=
      hcov.eq_of_comp_eq (Γ i).continuous (Γ j).continuous hcomp t hpt
    have h0 : Γ i 0 = Γ j 0 := congrFun hpath 0
    rw [hΓ_zero i, hΓ_zero j] at h0
    have hz : z₀ i = z₀ j := congrArg (fun q : E ↦ q.val.2) h0
    exact hz₀_inj hz
  have hprod : ∀ t, F t = C ((F t).coeff d) * ∏ j : Fin d, (X - C (r j t)) := by
    intro t
    have ha : (F t).coeff d ≠ 0 := by
      simpa only [leadingCoeff, hdeg t] using leadingCoeff_ne_zero.2 (hsep t).ne_zero
    let P : 𝕜[X] := C ((F t).coeff d)⁻¹ * F t
    have hP_monic : P.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [leadingCoeff, hdeg t]; exact inv_mul_cancel₀ ha)
    have hP_deg : P.natDegree = d := by
      rw [natDegree_C_mul (inv_ne_zero ha), hdeg t]
    have hP_root : ∀ j : Fin d, P.IsRoot (r j t) := fun j ↦ by
      rw [IsRoot, eval_mul, eval_C, (hroot j t).eq_zero, mul_zero]
    have hP_eq : ∏ j : Fin d, (X - C (r j t)) = P := by
      rw [← Sym.toMonic_ofFn]
      exact Sym.toMonic_ofFn_eq_of_forall_isRoot hP_monic hP_deg (hinj t) hP_root
    rw [hP_eq]
    simp only [P, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  refine ⟨r, hinj, fun t z ↦ ?_, hprod⟩
  have ha : (F t).coeff d ≠ 0 := by
    simpa only [leadingCoeff, hdeg t] using leadingCoeff_ne_zero.2 (hsep t).ne_zero
  rw [hprod t, IsRoot.def, eval_mul, eval_C, eval_prod, mul_eq_zero, or_iff_right ha,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, eval_sub, eval_X, eval_C, sub_eq_zero, true_and]
  exact exists_congr fun _ ↦ eq_comm

/-- Monic specialization of `Polynomial.exists_continuous_roots_of_separable_unitInterval`:
assuming each `F t` is monic of degree `d` and separable, with continuous lower coefficients
`i < d`, `F t` factors directly as `∏ j : Fin d, (X - C (r j t))`. -/
theorem exists_continuous_roots_of_separable_monic_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {d : ℕ}
    {F : unitInterval → 𝕜[X]} (hF : ∀ i < d, Continuous fun t ↦ (F t).coeff i)
    (hmonic : ∀ t, (F t).Monic) (hdeg : ∀ t, (F t).natDegree = d)
    (hsep : ∀ t, (F t).Separable) :
    ∃ r : Fin d → C(unitInterval, 𝕜),
      (∀ t, Function.Injective (fun j ↦ r j t)) ∧
      (∀ t z, (F t).IsRoot z ↔ ∃ j, r j t = z) ∧
      (∀ t, F t = ∏ j : Fin d, (X - C (r j t))) := by
  have hF_le : ∀ i ≤ d, Continuous fun t ↦ (F t).coeff i := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hconst : (fun t ↦ (F t).coeff i) = fun _ ↦ 1 := _root_.funext fun t ↦ by
        rw [← hdeg t]
        exact (hmonic t).leadingCoeff
      rw [hconst]
      exact continuous_const
    · exact hF i hlt
  obtain ⟨r, hinj, hroot, hprod⟩ :=
    exists_continuous_roots_of_separable_unitInterval hF_le hdeg hsep
  refine ⟨r, hinj, hroot, fun t ↦ ?_⟩
  have hcoeff : (F t).coeff d = 1 := by
    rw [← hdeg t]
    exact (hmonic t).leadingCoeff
  simpa only [hcoeff, map_one, one_mul] using hprod t

end UnitIntervalRoots

section HomeomorphAndIccRoots

/-- Transfer of `Polynomial.exists_continuous_roots_of_separable_unitInterval` along an arbitrary
homeomorphism `e : unitInterval ≃ₜ P`. -/
theorem exists_continuous_roots_of_separable_homeomorph_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {P : Type*}
    [TopologicalSpace P] (e : unitInterval ≃ₜ P) {d : ℕ} {F : P → 𝕜[X]}
    (hF : ∀ i ≤ d, Continuous fun p ↦ (F p).coeff i) (hdeg : ∀ p, (F p).natDegree = d)
    (hsep : ∀ p, (F p).Separable) :
    ∃ r : Fin d → C(P, 𝕜),
      (∀ p, Function.Injective (fun j ↦ r j p)) ∧
      (∀ p z, (F p).IsRoot z ↔ ∃ j, r j p = z) ∧
      (∀ p, F p = C ((F p).coeff d) * ∏ j : Fin d, (X - C (r j p))) := by
  obtain ⟨r₀, hinj, hroot, hprod⟩ := exists_continuous_roots_of_separable_unitInterval
    (F := fun t ↦ F (e t)) (fun i hi ↦ (hF i hi).comp e.continuous)
    (fun t ↦ hdeg (e t)) (fun t ↦ hsep (e t))
  let r : Fin d → C(P, 𝕜) := fun j ↦ (r₀ j).comp ⟨e.symm, e.symm.continuous⟩
  refine ⟨r, fun p ↦ ?_, fun p z ↦ ?_, fun p ↦ ?_⟩
  · simpa only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk] using hinj (e.symm p)
  · simpa only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.apply_symm_apply] using
      hroot (e.symm p) z
  · simpa only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.apply_symm_apply] using
      hprod (e.symm p)

/-- Monic specialization of
`Polynomial.exists_continuous_roots_of_separable_homeomorph_unitInterval` for a family over
`P ≃ₜ unitInterval`. -/
theorem exists_continuous_roots_of_separable_monic_homeomorph_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {P : Type*}
    [TopologicalSpace P] (e : unitInterval ≃ₜ P) {d : ℕ} {F : P → 𝕜[X]}
    (hF : ∀ i < d, Continuous fun p ↦ (F p).coeff i) (hmonic : ∀ p, (F p).Monic)
    (hdeg : ∀ p, (F p).natDegree = d) (hsep : ∀ p, (F p).Separable) :
    ∃ r : Fin d → C(P, 𝕜),
      (∀ p, Function.Injective (fun j ↦ r j p)) ∧
      (∀ p z, (F p).IsRoot z ↔ ∃ j, r j p = z) ∧
      (∀ p, F p = ∏ j : Fin d, (X - C (r j p))) := by
  obtain ⟨r₀, hinj, hroot, hprod⟩ := exists_continuous_roots_of_separable_monic_unitInterval
    (F := fun t ↦ F (e t)) (fun i hi ↦ (hF i hi).comp e.continuous)
    (fun t ↦ hmonic (e t)) (fun t ↦ hdeg (e t)) (fun t ↦ hsep (e t))
  let r : Fin d → C(P, 𝕜) := fun j ↦ (r₀ j).comp ⟨e.symm, e.symm.continuous⟩
  refine ⟨r, fun p ↦ ?_, fun p z ↦ ?_, fun p ↦ ?_⟩
  · simpa only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk] using hinj (e.symm p)
  · simpa only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.apply_symm_apply] using
      hroot (e.symm p) z
  · simpa only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.apply_symm_apply] using
      hprod (e.symm p)

/-- Specialization of `Polynomial.exists_continuous_roots_of_separable_homeomorph_unitInterval` to
any nonempty compact real interval `Set.Icc a b` (`a ≤ b`). -/
theorem exists_continuous_roots_of_separable_Icc {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {a b : ℝ} (hab : a ≤ b) {d : ℕ} {F : Set.Icc a b → 𝕜[X]}
    (hF : ∀ i ≤ d, Continuous fun t ↦ (F t).coeff i) (hdeg : ∀ t, (F t).natDegree = d)
    (hsep : ∀ t, (F t).Separable) :
    ∃ r : Fin d → C(Set.Icc a b, 𝕜),
      (∀ t, Function.Injective (fun j ↦ r j t)) ∧
      (∀ t z, (F t).IsRoot z ↔ ∃ j, r j t = z) ∧
      (∀ t, F t = C ((F t).coeff d) * ∏ j : Fin d, (X - C (r j t))) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact exists_continuous_roots_of_separable_homeomorph_unitInterval (iccHomeoI a b hlt).symm
      hF hdeg hsep
  · classical
    let t₀ : Set.Icc a a := ⟨a, le_rfl, le_rfl⟩
    have hcard : (F t₀).roots.toFinset.card = d := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep t₀)),
        IsAlgClosed.card_roots_eq_natDegree, hdeg]
    let e₀ := (F t₀).roots.toFinset.equivFinOfCardEq hcard
    let z₀ : Fin d → 𝕜 := fun j ↦ (e₀.symm j).val
    have hz₀_inj : Function.Injective z₀ := Subtype.val_injective.comp e₀.symm.injective
    have hz₀_root : ∀ j : Fin d, (F t₀).IsRoot (z₀ j) := fun j ↦
      (mem_roots (hsep t₀).ne_zero).1 (Multiset.mem_toFinset.1 (e₀.symm j).property)
    have hsub : ∀ t : Set.Icc a a, t = t₀ :=
      fun t ↦ Subtype.ext (le_antisymm t.property.2 t.property.1)
    let r : Fin d → C(Set.Icc a a, 𝕜) := fun j ↦ ContinuousMap.const (Set.Icc a a) (z₀ j)
    have hprod : ∀ t, F t = C ((F t).coeff d) * ∏ j : Fin d, (X - C (r j t)) := by
      intro t
      rw [hsub t]
      have ha : (F t₀).coeff d ≠ 0 := by
        simpa only [leadingCoeff, hdeg t₀] using leadingCoeff_ne_zero.2 (hsep t₀).ne_zero
      let P : 𝕜[X] := C ((F t₀).coeff d)⁻¹ * F t₀
      have hP_monic : P.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
        (by rw [leadingCoeff, hdeg t₀]; exact inv_mul_cancel₀ ha)
      have hP_deg : P.natDegree = d := by
        rw [natDegree_C_mul (inv_ne_zero ha), hdeg t₀]
      have hP_root : ∀ j : Fin d, P.IsRoot (z₀ j) := fun j ↦ by
        rw [IsRoot, eval_mul, eval_C, (hz₀_root j).eq_zero, mul_zero]
      have hP_eq : ∏ j : Fin d, (X - C (z₀ j)) = P := by
        rw [← Sym.toMonic_ofFn]
        exact Sym.toMonic_ofFn_eq_of_forall_isRoot hP_monic hP_deg hz₀_inj hP_root
      simp only [r, ContinuousMap.const_apply, P, hP_eq, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ ha, map_one, one_mul]
    refine ⟨r, fun _ ↦ hz₀_inj, fun t z ↦ ?_, hprod⟩
    have ha : (F t).coeff d ≠ 0 := by
      simpa only [leadingCoeff, hdeg t] using leadingCoeff_ne_zero.2 (hsep t).ne_zero
    rw [hprod t, IsRoot.def, eval_mul, eval_C, eval_prod, mul_eq_zero, or_iff_right ha,
      Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, eval_sub, eval_X, eval_C, sub_eq_zero, true_and]
    exact exists_congr fun _ ↦ eq_comm

/-- Monic specialization of `Polynomial.exists_continuous_roots_of_separable_Icc` on `Set.Icc a b`
(`a ≤ b`). -/
theorem exists_continuous_roots_of_separable_monic_Icc {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {a b : ℝ} (hab : a ≤ b) {d : ℕ} {F : Set.Icc a b → 𝕜[X]}
    (hF : ∀ i < d, Continuous fun t ↦ (F t).coeff i) (hmonic : ∀ t, (F t).Monic)
    (hdeg : ∀ t, (F t).natDegree = d) (hsep : ∀ t, (F t).Separable) :
    ∃ r : Fin d → C(Set.Icc a b, 𝕜),
      (∀ t, Function.Injective (fun j ↦ r j t)) ∧
      (∀ t z, (F t).IsRoot z ↔ ∃ j, r j t = z) ∧
      (∀ t, F t = ∏ j : Fin d, (X - C (r j t))) := by
  have hF_le : ∀ i ≤ d, Continuous fun t ↦ (F t).coeff i := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hconst : (fun t ↦ (F t).coeff i) = fun _ ↦ 1 := _root_.funext fun t ↦ by
        rw [← hdeg t]
        exact (hmonic t).leadingCoeff
      rw [hconst]
      exact continuous_const
    · exact hF i hlt
  obtain ⟨r, hinj, hroot, hprod⟩ := exists_continuous_roots_of_separable_Icc hab hF_le hdeg hsep
  refine ⟨r, hinj, hroot, fun t ↦ ?_⟩
  have hcoeff : (F t).coeff d = 1 := by
    rw [← hdeg t]
    exact (hmonic t).leadingCoeff
  simpa only [hcoeff, map_one, one_mul] using hprod t

end HomeomorphAndIccRoots

end Polynomial

namespace Matrix

section CharpolyContinuityAndEigenvalues

/-- If `A : B → Matrix n n R` is continuous over a commutative topological ring `R`, then each
characteristic polynomial coefficient `b ↦ (A b).charpoly.coeff i` is continuous. -/
theorem continuous_coeff_charpoly {B n R : Type*} [TopologicalSpace B] [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {A : B → Matrix n n R}
    (hA : Continuous A) (i : ℕ) :
    Continuous fun b ↦ (A b).charpoly.coeff i :=
  (continuous_charpoly_coeff i).comp hA

/-- For a continuous matrix family `A : unitInterval → Matrix (Fin n) (Fin n) 𝕜` whose
characteristic polynomial is everywhere separable over a complete algebraically closed nontrivially
normed field `𝕜`, there exist `n` continuous eigenvalue branches `lam : Fin n → C(unitInterval, 𝕜)`
that are pointwise distinct, enumerate `spectrum 𝕜 (A t)`, and factor `(A t).charpoly`. -/
theorem exists_continuous_eigenvalues_of_separable_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {n : ℕ}
    {A : unitInterval → Matrix (Fin n) (Fin n) 𝕜} (hA : Continuous A)
    (hsep : ∀ t, (A t).charpoly.Separable) :
    ∃ lam : Fin n → C(unitInterval, 𝕜),
      (∀ t, Function.Injective (fun j ↦ lam j t)) ∧
      (∀ t z, z ∈ spectrum 𝕜 (A t) ↔ ∃ j, lam j t = z) ∧
      (∀ t, (A t).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j t))) := by
  obtain ⟨lam, hinj, hroot, hprod⟩ :=
    Polynomial.exists_continuous_roots_of_separable_monic_unitInterval
      (F := fun t ↦ (A t).charpoly) (fun i _ ↦ continuous_coeff_charpoly hA i)
      (fun t ↦ (A t).charpoly_monic)
      (fun t ↦ (charpoly_natDegree_eq_dim (A t)).trans (Fintype.card_fin n)) hsep
  refine ⟨lam, hinj, fun t z ↦ ?_, hprod⟩
  exact mem_spectrum_iff_isRoot_charpoly.trans (hroot t z)

/-- Transfer of `Matrix.exists_continuous_eigenvalues_of_separable_unitInterval` along an arbitrary
homeomorphism `e : unitInterval ≃ₜ P`. -/
theorem exists_continuous_eigenvalues_of_separable_homeomorph_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {P : Type*}
    [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n : ℕ} {A : P → Matrix (Fin n) (Fin n) 𝕜}
    (hA : Continuous A) (hsep : ∀ p, (A p).charpoly.Separable) :
    ∃ lam : Fin n → C(P, 𝕜),
      (∀ p, Function.Injective (fun j ↦ lam j p)) ∧
      (∀ p z, z ∈ spectrum 𝕜 (A p) ↔ ∃ j, lam j p = z) ∧
      (∀ p, (A p).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j p))) := by
  obtain ⟨lam, hinj, hroot, hprod⟩ :=
    Polynomial.exists_continuous_roots_of_separable_monic_homeomorph_unitInterval e
      (F := fun p ↦ (A p).charpoly) (fun i _ ↦ continuous_coeff_charpoly hA i)
      (fun p ↦ (A p).charpoly_monic)
      (fun p ↦ (charpoly_natDegree_eq_dim (A p)).trans (Fintype.card_fin n)) hsep
  refine ⟨lam, hinj, fun p z ↦ ?_, hprod⟩
  exact mem_spectrum_iff_isRoot_charpoly.trans (hroot p z)

/-- Specialization of `Matrix.exists_continuous_eigenvalues_of_separable_homeomorph_unitInterval` to
any nonempty compact real interval `Set.Icc a b` (`a ≤ b`). -/
theorem exists_continuous_eigenvalues_of_separable_Icc {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {A : Set.Icc a b → Matrix (Fin n) (Fin n) 𝕜} (hA : Continuous A)
    (hsep : ∀ t, (A t).charpoly.Separable) :
    ∃ lam : Fin n → C(Set.Icc a b, 𝕜),
      (∀ t, Function.Injective (fun j ↦ lam j t)) ∧
      (∀ t z, z ∈ spectrum 𝕜 (A t) ↔ ∃ j, lam j t = z) ∧
      (∀ t, (A t).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j t))) := by
  obtain ⟨lam, hinj, hroot, hprod⟩ :=
    Polynomial.exists_continuous_roots_of_separable_monic_Icc hab
      (F := fun t ↦ (A t).charpoly) (fun i _ ↦ continuous_coeff_charpoly hA i)
      (fun t ↦ (A t).charpoly_monic)
      (fun t ↦ (charpoly_natDegree_eq_dim (A t)).trans (Fintype.card_fin n)) hsep
  refine ⟨lam, hinj, fun t z ↦ ?_, hprod⟩
  exact mem_spectrum_iff_isRoot_charpoly.trans (hroot t z)

end CharpolyContinuityAndEigenvalues

section DisjointSpectralArcs

/-- Under fiberwise spectral disjointness `(N2)`, any collection of pointwise-distinct eigenvalue
selectors `lam : Fin n → P → 𝕜` covering `spectrum 𝕜 (A p)` at each `p` consists of injective
branches whose ranges are pairwise disjoint and whose union equals `⋃ p, spectrum 𝕜 (A p)`. -/
theorem eigenvalues_injective_and_pairwise_disjoint_of_disjoint_spectrum {P 𝕜 m : Type*}
    [Field 𝕜] [Fintype m] [DecidableEq m] {n : ℕ} {A : P → Matrix m m 𝕜}
    {lam : Fin n → P → 𝕜} (hpinj : ∀ p, Function.Injective (fun j ↦ lam j p))
    (hspec : ∀ p z, z ∈ spectrum 𝕜 (A p) ↔ ∃ j, lam j p = z)
    (hdisj : ∀ s t : P, s ≠ t → Disjoint (spectrum 𝕜 (A s)) (spectrum 𝕜 (A t))) :
    (∀ j, Function.Injective (lam j)) ∧
      Pairwise (Disjoint on fun j ↦ Set.range (lam j)) ∧
      (⋃ j : Fin n, Set.range (lam j)) = ⋃ p : P, spectrum 𝕜 (A p) := by
  have hinj : ∀ j, Function.Injective (lam j) := by
    intro j s t hst
    by_contra hne
    have hs : lam j s ∈ spectrum 𝕜 (A s) := (hspec s (lam j s)).2 ⟨j, rfl⟩
    have ht : lam j s ∈ spectrum 𝕜 (A t) := hst ▸ (hspec t (lam j t)).2 ⟨j, rfl⟩
    exact (hdisj s t hne).le_bot ⟨hs, ht⟩
  have hpair : Pairwise (Disjoint on fun j ↦ Set.range (lam j)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨s, rfl⟩ ⟨t, hts⟩
    have hst : s = t := by
      by_contra hne
      have hs : lam i s ∈ spectrum 𝕜 (A s) := (hspec s (lam i s)).2 ⟨i, rfl⟩
      have ht : lam i s ∈ spectrum 𝕜 (A t) := hts ▸ (hspec t (lam j t)).2 ⟨j, rfl⟩
      exact (hdisj s t hne).le_bot ⟨hs, ht⟩
    subst hst
    exact hij (hpinj s hts.symm)
  have hunion : (⋃ j : Fin n, Set.range (lam j)) = ⋃ p : P, spectrum 𝕜 (A p) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, hspec]
    exact ⟨fun ⟨j, p, hjp⟩ ↦ ⟨p, j, hjp⟩, fun ⟨p, j, hjp⟩ ↦ ⟨j, p, hjp⟩⟩
  exact ⟨hinj, hpair, hunion⟩

/-- Under both separable characteristic polynomials `(S)` and fiberwise spectral disjointness
`(N2)`, a continuous family `A : unitInterval → Matrix (Fin n) (Fin n) 𝕜` admits `n` continuous,
injective eigenvalue branches whose ranges are pairwise disjoint spectral arcs whose union equals
`⋃ t, spectrum 𝕜 (A t)`. -/
theorem exists_continuous_eigenvalues_disjoint_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {n : ℕ}
    {A : unitInterval → Matrix (Fin n) (Fin n) 𝕜} (hA : Continuous A)
    (hsep : ∀ t, (A t).charpoly.Separable)
    (hdisj : ∀ s t, s ≠ t → Disjoint (spectrum 𝕜 (A s)) (spectrum 𝕜 (A t))) :
    ∃ lam : Fin n → C(unitInterval, 𝕜),
      (∀ t, Function.Injective (fun j ↦ lam j t)) ∧
      (∀ t z, z ∈ spectrum 𝕜 (A t) ↔ ∃ j, lam j t = z) ∧
      (∀ t, (A t).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j t))) ∧
      (∀ j, Function.Injective (lam j)) ∧
      Pairwise (Disjoint on fun j ↦ Set.range (lam j)) ∧
      (⋃ j : Fin n, Set.range (lam j)) = ⋃ t : unitInterval, spectrum 𝕜 (A t) := by
  obtain ⟨lam, hpinj, hspec, hprod⟩ :=
    exists_continuous_eigenvalues_of_separable_unitInterval hA hsep
  obtain ⟨hinj, hpair, hunion⟩ :=
    eigenvalues_injective_and_pairwise_disjoint_of_disjoint_spectrum hpinj hspec hdisj
  exact ⟨lam, hpinj, hspec, hprod, hinj, hpair, hunion⟩

/-- Transfer of `Matrix.exists_continuous_eigenvalues_disjoint_unitInterval` along an arbitrary
homeomorphism `e : unitInterval ≃ₜ P`. -/
theorem exists_continuous_eigenvalues_disjoint_homeomorph_unitInterval {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {P : Type*}
    [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n : ℕ} {A : P → Matrix (Fin n) (Fin n) 𝕜}
    (hA : Continuous A) (hsep : ∀ p, (A p).charpoly.Separable)
    (hdisj : ∀ p q, p ≠ q → Disjoint (spectrum 𝕜 (A p)) (spectrum 𝕜 (A q))) :
    ∃ lam : Fin n → C(P, 𝕜),
      (∀ p, Function.Injective (fun j ↦ lam j p)) ∧
      (∀ p z, z ∈ spectrum 𝕜 (A p) ↔ ∃ j, lam j p = z) ∧
      (∀ p, (A p).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j p))) ∧
      (∀ j, Function.Injective (lam j)) ∧
      Pairwise (Disjoint on fun j ↦ Set.range (lam j)) ∧
      (⋃ j : Fin n, Set.range (lam j)) = ⋃ p : P, spectrum 𝕜 (A p) := by
  obtain ⟨lam, hpinj, hspec, hprod⟩ :=
    exists_continuous_eigenvalues_of_separable_homeomorph_unitInterval e hA hsep
  obtain ⟨hinj, hpair, hunion⟩ :=
    eigenvalues_injective_and_pairwise_disjoint_of_disjoint_spectrum hpinj hspec hdisj
  exact ⟨lam, hpinj, hspec, hprod, hinj, hpair, hunion⟩

/-- Specialization of `Matrix.exists_continuous_eigenvalues_disjoint_homeomorph_unitInterval` to any
nonempty compact real interval `Set.Icc a b` (`a ≤ b`). -/
theorem exists_continuous_eigenvalues_disjoint_Icc {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {A : Set.Icc a b → Matrix (Fin n) (Fin n) 𝕜} (hA : Continuous A)
    (hsep : ∀ t, (A t).charpoly.Separable)
    (hdisj : ∀ s t, s ≠ t → Disjoint (spectrum 𝕜 (A s)) (spectrum 𝕜 (A t))) :
    ∃ lam : Fin n → C(Set.Icc a b, 𝕜),
      (∀ t, Function.Injective (fun j ↦ lam j t)) ∧
      (∀ t z, z ∈ spectrum 𝕜 (A t) ↔ ∃ j, lam j t = z) ∧
      (∀ t, (A t).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j t))) ∧
      (∀ j, Function.Injective (lam j)) ∧
      Pairwise (Disjoint on fun j ↦ Set.range (lam j)) ∧
      (⋃ j : Fin n, Set.range (lam j)) = ⋃ t : Set.Icc a b, spectrum 𝕜 (A t) := by
  obtain ⟨lam, hpinj, hspec, hprod⟩ := exists_continuous_eigenvalues_of_separable_Icc hab hA hsep
  obtain ⟨hinj, hpair, hunion⟩ :=
    eigenvalues_injective_and_pairwise_disjoint_of_disjoint_spectrum hpinj hspec hdisj
  exact ⟨lam, hpinj, hspec, hprod, hinj, hpair, hunion⟩

end DisjointSpectralArcs

section Witnesses

/-- An explicit continuous, non-diagonal upper-triangular `2 × 2` complex matrix family on
`unitInterval` with eigenvalues `t` and `t + 2`. -/
def upperShearFamily (t : unitInterval) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (t : ℂ)
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => (t : ℂ) + 2

/-- Definitional unfolding of `Matrix.upperShearFamily`. -/
theorem upperShearFamily_def (t : unitInterval) :
    upperShearFamily t = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (t : ℂ)
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => (t : ℂ) + 2 :=
  rfl

@[simp, grind =]
theorem upperShearFamily_apply_zero_zero (t : unitInterval) :
    upperShearFamily t 0 0 = (t : ℂ) :=
  rfl

@[simp, grind =]
theorem upperShearFamily_apply_zero_one (t : unitInterval) :
    upperShearFamily t 0 1 = 1 :=
  rfl

@[simp, grind =]
theorem upperShearFamily_apply_one_zero (t : unitInterval) :
    upperShearFamily t 1 0 = 0 :=
  rfl

@[simp, grind =]
theorem upperShearFamily_apply_one_one (t : unitInterval) :
    upperShearFamily t 1 1 = (t : ℂ) + 2 :=
  rfl

/-- `Matrix.upperShearFamily t` is nowhere diagonal for `t : unitInterval`. -/
theorem upperShearFamily_not_diagonal (t : unitInterval) :
    ¬ ∃ d : Fin 2 → ℂ, upperShearFamily t = Matrix.diagonal d := by
  rintro ⟨d, hd⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hd
  have hdiag := Matrix.diagonal_apply_ne d (by decide : (0 : Fin 2) ≠ 1)
  simp only [upperShearFamily_apply_zero_one, hdiag] at h01
  exact one_ne_zero h01

/-- `Matrix.upperShearFamily` is continuous on `unitInterval`. -/
@[continuity, fun_prop]
theorem continuous_upperShearFamily : Continuous upperShearFamily := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    upperShearFamily_apply_zero_zero, upperShearFamily_apply_zero_one,
    upperShearFamily_apply_one_zero, upperShearFamily_apply_one_one] <;> fun_prop

/-- Explicit factorization of the characteristic polynomial of `Matrix.upperShearFamily t`. -/
theorem charpoly_upperShearFamily (t : unitInterval) :
    (upperShearFamily t).charpoly =
      (Polynomial.X - Polynomial.C (t : ℂ)) * (Polynomial.X - Polynomial.C ((t : ℂ) + 2)) := by
  rw [charpoly_fin_two]
  have htr : (upperShearFamily t).trace = (t : ℂ) + ((t : ℂ) + 2) := by
    simp [trace, Fin.sum_univ_two]
  have hdet : (upperShearFamily t).det = (t : ℂ) * ((t : ℂ) + 2) := by
    simp [det_fin_two]
  rw [htr, hdet]
  simp only [map_add, map_mul]
  ring

/-- `Matrix.upperShearFamily` satisfies separability `(S)` at every `t : unitInterval`. -/
theorem separable_charpoly_upperShearFamily (t : unitInterval) :
    (upperShearFamily t).charpoly.Separable := by
  rw [charpoly_upperShearFamily]
  refine Polynomial.separable_X_sub_C.mul Polynomial.separable_X_sub_C ?_
  have hne : (t : ℂ) ≠ (t : ℂ) + 2 := fun h ↦ by
    have h0 : (0 : ℂ) = 2 := by linear_combination h
    norm_num at h0
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit

/-- Exact spectrum of `Matrix.upperShearFamily t` at every `t : unitInterval`. -/
theorem spectrum_upperShearFamily (t : unitInterval) :
    spectrum ℂ (upperShearFamily t) = {(t : ℂ), (t : ℂ) + 2} := by
  ext z
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_upperShearFamily, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `Matrix.upperShearFamily` satisfies fiberwise spectral disjointness `(N2)` on `unitInterval`. -/
theorem disjoint_spectrum_upperShearFamily {s t : unitInterval} (hst : s ≠ t) :
    Disjoint (spectrum ℂ (upperShearFamily s)) (spectrum ℂ (upperShearFamily t)) := by
  rw [spectrum_upperShearFamily s, spectrum_upperShearFamily t, Set.disjoint_left]
  have hne_real : (s : ℝ) ≠ (t : ℝ) := fun h ↦ hst (Subtype.ext h)
  rintro z (rfl | rfl) (h1 | h2)
  · exact hne_real (Complex.ofReal_injective h1)
  · have hre := congrArg Complex.re h2
    simp only [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat] at hre
    linarith [s.property.2, t.property.1]
  · have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofNat] at hre
    linarith [s.property.1, t.property.2]
  · have hre := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofNat] at hre
    exact hne_real (by linarith)

/-- Bundled joint witness confirming that `Matrix.upperShearFamily` is continuous, nowhere
diagonal, and satisfies both `(S)` and `(N2)` on `unitInterval`. -/
theorem upperShearFamily_witness :
    Continuous upperShearFamily ∧
      (∀ t, ¬ ∃ d : Fin 2 → ℂ, upperShearFamily t = Matrix.diagonal d) ∧
      (∀ t, (upperShearFamily t).charpoly.Separable) ∧
      (∀ s t, s ≠ t →
        Disjoint (spectrum ℂ (upperShearFamily s)) (spectrum ℂ (upperShearFamily t))) :=
  ⟨continuous_upperShearFamily, upperShearFamily_not_diagonal, separable_charpoly_upperShearFamily,
    fun _ _ hst ↦ disjoint_spectrum_upperShearFamily hst⟩

end Witnesses

end Matrix

namespace Polynomial

section CircleMonodromy

/-- The monic quadratic polynomial family `z ↦ X ^ 2 - C (z : ℂ)` parameterized by `Circle`. -/
noncomputable def circleMonodromyPoly (z : Circle) : ℂ[X] :=
  X ^ 2 - C (z : ℂ)

/-- Definitional unfolding of `Polynomial.circleMonodromyPoly`. -/
theorem circleMonodromyPoly_def (z : Circle) :
    circleMonodromyPoly z = X ^ 2 - C (z : ℂ) :=
  rfl

@[simp, grind =]
theorem eval_circleMonodromyPoly (z : Circle) (w : ℂ) :
    (circleMonodromyPoly z).eval w = w ^ 2 - (z : ℂ) := by
  simp [circleMonodromyPoly_def]

/-- For every `z : Circle`, `Polynomial.circleMonodromyPoly z` is monic. -/
@[simp]
theorem monic_circleMonodromyPoly (z : Circle) : (circleMonodromyPoly z).Monic := by
  rw [circleMonodromyPoly_def]
  exact monic_X_pow_sub_C (z : ℂ) (by decide : 2 ≠ 0)

/-- For every `z : Circle`, `Polynomial.circleMonodromyPoly z` has degree `2`. -/
@[simp]
theorem natDegree_circleMonodromyPoly (z : Circle) : (circleMonodromyPoly z).natDegree = 2 := by
  rw [circleMonodromyPoly_def]
  exact natDegree_X_pow_sub_C (n := 2) (z : ℂ)

/-- Every coefficient of `Polynomial.circleMonodromyPoly` depends continuously on `z : Circle`. -/
@[continuity, fun_prop]
theorem continuous_coeff_circleMonodromyPoly (i : ℕ) :
    Continuous fun z : Circle ↦ (circleMonodromyPoly z).coeff i := by
  have heq : (fun z : Circle ↦ (circleMonodromyPoly z).coeff i) =
      fun z : Circle ↦ (X ^ 2 : ℂ[X]).coeff i - (C (z : ℂ)).coeff i := by
    ext z
    simp [circleMonodromyPoly_def]
  rw [heq]
  by_cases hi : i = 0
  · subst hi
    simp only [coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, coeff_C_zero, zero_sub]
    exact (continuous_subtypeVal : Continuous fun z : Circle ↦ (z : ℂ)).neg
  · simp [coeff_C, hi, continuous_const]

/-- For every `z : Circle`, `Polynomial.circleMonodromyPoly z` is separable. -/
theorem separable_circleMonodromyPoly (z : Circle) : (circleMonodromyPoly z).Separable := by
  rw [circleMonodromyPoly_def]
  exact separable_X_pow_sub_C_unit (Circle.toUnits z) (by norm_num)

/-- **Monodromy obstruction over `Circle`**: there does not exist a continuous root selector
`s : C(Circle, ℂ)` for `Polynomial.circleMonodromyPoly`. -/
theorem not_exists_continuous_isRoot_circleMonodromyPoly :
    ¬ ∃ s : C(Circle, ℂ), ∀ z : Circle, (circleMonodromyPoly z).IsRoot (s z) := by
  rintro ⟨s, hs⟩
  let q : ℝ → ℂ := fun t ↦ s (Circle.exp t) * Complex.exp (-(t * Complex.I / 2))
  have hq_cont : Continuous q := by
    refine (s.continuous.comp Circle.exp.continuous).mul ?_
    fun_prop
  have hq_sq : ∀ t : ℝ, (q t) ^ 2 = 1 := by
    intro t
    have hroot := hs (Circle.exp t)
    rw [IsRoot.def, eval_circleMonodromyPoly, sub_eq_zero, Circle.coe_exp] at hroot
    have h2 : (2 : ℕ) * -(t * Complex.I / 2) = -(t * Complex.I) := by
      push_cast
      ring
    calc
      (q t) ^ 2 = (s (Circle.exp t)) ^ 2 * (Complex.exp (-(t * Complex.I / 2))) ^ 2 := by ring
      _ = Complex.exp (t * Complex.I) * Complex.exp ((2 : ℕ) * -(t * Complex.I / 2)) := by
          rw [hroot, ← Complex.exp_natCast_mul]
      _ = Complex.exp (t * Complex.I + -(t * Complex.I)) := by rw [h2, ← Complex.exp_add]
      _ = 1 := by simp
  have hq_pm : ∀ t : ℝ, q t = 1 ∨ q t = -1 := fun t ↦ sq_eq_one_iff.mp (hq_sq t)
  let U : Set ℝ := (q ⁻¹' {-1})ᶜ
  let V : Set ℝ := (q ⁻¹' {1})ᶜ
  have hU : IsOpen U := (isClosed_singleton.preimage hq_cont).isOpen_compl
  have hV : IsOpen V := (isClosed_singleton.preimage hq_cont).isOpen_compl
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro t htU htV
    rcases hq_pm t with h1 | hneg1
    · exact htV h1
    · exact htU hneg1
  have hcov : Set.univ ⊆ U ∪ V := by
    intro t _
    rcases hq_pm t with h1 | hneg1
    · left
      intro hmem
      have h1' : (1 : ℂ) = -1 := h1.symm.trans hmem
      norm_num at h1'
    · right
      intro hmem
      have h1' : (-1 : ℂ) = 1 := hneg1.symm.trans hmem
      norm_num at h1'
  have hq_eq : q (2 * Real.pi) = q 0 := by
    rcases isPreconnected_univ.subset_or_subset hU hV hUV hcov with hsubU | hsubV
    · have h2pi : q (2 * Real.pi) = 1 :=
        (hq_pm (2 * Real.pi)).resolve_right fun h ↦ hsubU (Set.mem_univ _) h
      have h0 : q 0 = 1 := (hq_pm 0).resolve_right fun h ↦ hsubU (Set.mem_univ _) h
      exact h2pi.trans h0.symm
    · have h2pi : q (2 * Real.pi) = -1 :=
        (hq_pm (2 * Real.pi)).resolve_left fun h ↦ hsubV (Set.mem_univ _) h
      have h0 : q 0 = -1 := (hq_pm 0).resolve_left fun h ↦ hsubV (Set.mem_univ _) h
      exact h2pi.trans h0.symm
  have hexp_per : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
    apply Circle.coe_injective
    simp [Circle.coe_exp, Complex.exp_two_pi_mul_I]
  have hs0_ne : s (Circle.exp 0) ≠ 0 := by
    intro h0
    have hroot := hs (Circle.exp 0)
    rw [IsRoot.def, eval_circleMonodromyPoly, h0, zero_pow two_ne_zero, zero_sub, neg_eq_zero,
      Circle.exp_zero, Circle.coe_one] at hroot
    exact one_ne_zero hroot
  have h2pi : Complex.exp (-((2 * Real.pi : ℂ) * Complex.I / 2)) = -1 := by
    have harg : -((2 * Real.pi : ℂ) * Complex.I / 2) = -(Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h0_eq : q 0 = s (Circle.exp 0) := by simp [q]
  have h2pi_eq : q (2 * Real.pi) = -s (Circle.exp 0) := by
    simp only [q, hexp_per, Complex.ofReal_mul, Complex.ofReal_ofNat, h2pi]
    ring
  rw [h2pi_eq, h0_eq] at hq_eq
  have htwo : (2 : ℂ) * s (Circle.exp 0) = 0 := by linear_combination -hq_eq
  rcases mul_eq_zero.mp htwo with h2 | hs0
  · norm_num at h2
  · exact hs0_ne hs0

/-- No global pair of continuous root branches `r : Fin 2 → C(Circle, ℂ)` can exhaust the roots of
`Polynomial.circleMonodromyPoly` over `Circle`. -/
theorem not_exists_continuous_roots_circleMonodromyPoly :
    ¬ ∃ r : Fin 2 → C(Circle, ℂ),
      (∀ z, Function.Injective (fun j ↦ r j z)) ∧
      (∀ z w, (circleMonodromyPoly z).IsRoot w ↔ ∃ j, r j z = w) := by
  rintro ⟨r, -, hroot⟩
  exact not_exists_continuous_isRoot_circleMonodromyPoly
    ⟨r 0, fun z ↦ (hroot z (r 0 z)).2 ⟨0, rfl⟩⟩

/-- No global pair of continuous root branches `r : Fin 2 → C(Circle, ℂ)` can factor
`Polynomial.circleMonodromyPoly` over `Circle`. -/
theorem not_exists_continuous_prod_circleMonodromyPoly :
    ¬ ∃ r : Fin 2 → C(Circle, ℂ),
      ∀ z : Circle, circleMonodromyPoly z = ∏ j : Fin 2, (X - C (r j z)) := by
  rintro ⟨r, hprod⟩
  refine not_exists_continuous_isRoot_circleMonodromyPoly ⟨r 0, fun z ↦ ?_⟩
  rw [IsRoot.def, hprod z, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)

end CircleMonodromy

end Polynomial

namespace Matrix

section CircleCompanion

/-- The `2 × 2` companion matrix family over `Circle` with characteristic polynomial
`Polynomial.circleMonodromyPoly z = X ^ 2 - C (z : ℂ)`. -/
def circleCompanionFamily (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => (z : ℂ)
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional unfolding of `Matrix.circleCompanionFamily`. -/
theorem circleCompanionFamily_def (z : Circle) :
    circleCompanionFamily z = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => (z : ℂ)
      | 1, 0 => 1
      | 1, 1 => 0 :=
  rfl

@[simp, grind =]
theorem circleCompanionFamily_apply_zero_zero (z : Circle) :
    circleCompanionFamily z 0 0 = 0 :=
  rfl

@[simp, grind =]
theorem circleCompanionFamily_apply_zero_one (z : Circle) :
    circleCompanionFamily z 0 1 = (z : ℂ) :=
  rfl

@[simp, grind =]
theorem circleCompanionFamily_apply_one_zero (z : Circle) :
    circleCompanionFamily z 1 0 = 1 :=
  rfl

@[simp, grind =]
theorem circleCompanionFamily_apply_one_one (z : Circle) :
    circleCompanionFamily z 1 1 = 0 :=
  rfl

/-- `Matrix.circleCompanionFamily` is continuous on `Circle`. -/
@[continuity, fun_prop]
theorem continuous_circleCompanionFamily : Continuous circleCompanionFamily := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    circleCompanionFamily_apply_zero_zero, circleCompanionFamily_apply_zero_one,
    circleCompanionFamily_apply_one_zero, circleCompanionFamily_apply_one_one] <;> fun_prop

/-- The characteristic polynomial of `Matrix.circleCompanionFamily z` equals
`Polynomial.circleMonodromyPoly z`. -/
theorem charpoly_circleCompanionFamily (z : Circle) :
    (circleCompanionFamily z).charpoly = Polynomial.circleMonodromyPoly z := by
  rw [charpoly_fin_two, Polynomial.circleMonodromyPoly_def]
  have htr : (circleCompanionFamily z).trace = 0 := by simp [trace, Fin.sum_univ_two]
  have hdet : (circleCompanionFamily z).det = -(z : ℂ) := by simp [det_fin_two]
  rw [htr, hdet]
  simp [sub_eq_add_neg]

/-- `Matrix.circleCompanionFamily z` has a separable characteristic polynomial at every
`z : Circle`. -/
theorem separable_charpoly_circleCompanionFamily (z : Circle) :
    (circleCompanionFamily z).charpoly.Separable := by
  rw [charpoly_circleCompanionFamily]
  exact Polynomial.separable_circleMonodromyPoly z

/-- Even though `Matrix.circleCompanionFamily` is continuous and has separable characteristic
polynomial at every `z : Circle`, no continuous pair of eigenvalue branches exists on `Circle`. -/
theorem not_exists_continuous_eigenvalues_circleCompanionFamily :
    ¬ ∃ lam : Fin 2 → C(Circle, ℂ),
      ∀ z w, w ∈ spectrum ℂ (circleCompanionFamily z) ↔ ∃ j, lam j z = w := by
  rintro ⟨lam, hspec⟩
  refine Polynomial.not_exists_continuous_isRoot_circleMonodromyPoly ⟨lam 0, fun z ↦ ?_⟩
  rw [← charpoly_circleCompanionFamily, ← mem_spectrum_iff_isRoot_charpoly]
  exact (hspec z (lam 0 z)).2 ⟨0, rfl⟩

end CircleCompanion

end Matrix
