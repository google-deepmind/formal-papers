module

public import PaperLib.InformationTheory.Coding.ReedMullerWeight
public import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
public import TauCeti.Algebra.MvPolynomial.AffineMap
public import Mathlib.Algebra.MvPolynomial.Equiv

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperplane Slices, Polynomial Translations, and Standard DGM Indicators

Hyperplane slicing, polynomial translation, and canonical DGM indicator polynomials for
generalized $q$-ary Reed–Muller codes `TauCeti.reedMullerCode F (ν : ℤ) m` over finite fields $F$
of cardinality $q = \lvert F\rvert$: coordinate normalizations to leading or prefix projections,
hyperplane slices `ReedMuller.slicePoly` and iterated `(X 0 - C α)` divisibility, Serre's
empty-hyperplane slice lemma, reducedness and degree drop for `AffineEquiv.constVAdd` translations,
and standard DGM indicator polynomials `ReedMuller.stdIndicatorPoly` with top/sub-top coefficients.

## Main declarations

* `ReedMuller.exists_linearEquiv_comp_eq_proj_zero`,
  `ReedMuller.exists_linearEquiv_comp_eq_proj_prefix`: linear coordinate normalizations.
* `ReedMuller.slicePoly`, `ReedMuller.slicePoly_mem_and_eval`,
  `ReedMuller.exists_eq_X_zero_sub_C_mul`, `ReedMuller.exists_eq_prod_X_zero_sub_C_mul`,
  `ReedMuller.exists_empty_hyperplane_slice`: hyperplane slicing, divisibility, and avoidance.
* `ReedMuller.constVAdd_smul_mem_reduced`, `ReedMuller.totalDegree_constVAdd_smul_sub_le`:
  reducedness preservation and degree drop under `AffineEquiv.constVAdd` polynomial translations.
* `ReedMuller.stdIndicatorFactor`, `ReedMuller.stdIndicatorPoly`,
  `ReedMuller.coeff_stdIndicatorPoly_top`, `ReedMuller.coeff_stdIndicatorPoly_sub`:
  standard DGM indicator polynomials and top/sub-top monomial coefficients.

## References

* Sudhir R. Ghorpade, Rati Ludhani, *On the Minimum Distance, Minimum Weight Codewords, and the
  Dimension of Projective Reed-Muller Codes*, arXiv:2309.10196 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ReedMuller

open Finset MvPolynomial TauCeti
open scoped BigOperators

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma surjective_pi_of_linearIndependent_dual {F : Type*} [Field F] {m r : ℕ}
    {ψ : Fin r → Module.Dual F (Fin m → F)} (hlin : LinearIndependent F ψ) :
    Function.Surjective (LinearMap.pi ψ) := by
  let L := LinearMap.pi ψ
  rw [← LinearMap.range_eq_top]; by_contra hne
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨α, hα_zero, hα_v⟩ :=
    LinearMap.exists_extend_of_notMem (0 : LinearMap.range L →ₗ[F] F) hv (1 : F)
  have hcomb : ∑ i : Fin r, α (Pi.single i 1) • ψ i = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have h0 : α (L x) = 0 := by simpa using LinearMap.congr_fun hα_zero ⟨L x, L.mem_range_self x⟩
    rw [show L x = ∑ i : Fin r, ψ i x • Pi.single i (1 : F) from
      funext fun _ ↦ by simp [L, Pi.single_apply], map_sum] at h0
    simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using h0
  have hα_single := fun i ↦ linearIndependent_iff'.mp hlin Finset.univ
    (fun i ↦ α (Pi.single i 1)) hcomb i (Finset.mem_univ i)
  rw [show v = ∑ i : Fin r, v i • Pi.single i (1 : F) from
    funext fun _ ↦ by simp [Pi.single_apply], map_sum] at hα_v
  simp [hα_single] at hα_v

private lemma finrank_ker_pi_of_linearIndependent_dual {F : Type*} [Field F] {m r : ℕ}
    {ψ : Fin r → Module.Dual F (Fin m → F)} (hlin : LinearIndependent F ψ) :
    Module.finrank F (LinearMap.ker (LinearMap.pi ψ)) = m - r := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ψ)
  rw [LinearMap.range_eq_top.mpr (surjective_pi_of_linearIndependent_dual hlin), finrank_top,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hrk; omega

/-! ### 1. Linear coordinate normalizations -/

section LinearCoordinateChange

/-- For any nonzero linear functional `φ : Module.Dual F (Fin (m' + 1) → F)`, there exists a
linear automorphism `A : (Fin (m' + 1) → F) ≃ₗ[F] (Fin (m' + 1) → F)` with `φ (A x) = x 0`. -/
theorem exists_linearEquiv_comp_eq_proj_zero {F : Type*} [Field F] {m' : ℕ}
    {φ : Module.Dual F (Fin (m' + 1) → F)} (hφ : φ ≠ 0) :
    ∃ A : (Fin (m' + 1) → F) ≃ₗ[F] (Fin (m' + 1) → F), ∀ x, φ (A x) = x 0 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin (m' + 1) → F, φ v ≠ 0 := by
    by_contra h_all; push Not at h_all; exact hφ (LinearMap.ext h_all)
  let u₀ : Fin (m' + 1) → F := (φ v₀)⁻¹ • v₀
  have hφ_u₀ : φ u₀ = 1 := by simp [u₀, inv_mul_cancel₀ hv₀]
  have hlin₁ : LinearIndependent F (fun _ : Fin 1 ↦ φ) := linearIndependent_unique_iff.mpr hφ
  have hker_eq : LinearMap.ker φ = LinearMap.ker (LinearMap.pi fun _ : Fin 1 ↦ φ) := by
    ext x; simp [funext_iff]
  have hfin_ker : Module.finrank F (LinearMap.ker φ) = m' := by
    rw [hker_eq, finrank_ker_pi_of_linearIndependent_dual hlin₁]; omega
  let eK : (Fin m' → F) ≃ₗ[F] LinearMap.ker φ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hfin_ker])
  let tailMap : (Fin (m' + 1) → F) →ₗ[F] (Fin m' → F) := LinearMap.funLeft F F Fin.succ
  let L : (Fin (m' + 1) → F) →ₗ[F] (Fin (m' + 1) → F) :=
    (LinearMap.proj (R := F) (0 : Fin (m' + 1))).smulRight u₀ +
      (LinearMap.ker φ).subtype.comp (eK.toLinearMap.comp tailMap)
  have hφ_L : ∀ x, φ (L x) = x 0 := fun x ↦ by
    have hmem := (eK (tailMap x)).property; rw [LinearMap.mem_ker] at hmem; simp [L, hφ_u₀, hmem]
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    have hx0 : x 0 = 0 := by rw [← hφ_L x, hx, map_zero]
    have htail0 : tailMap x = 0 := eK.injective
      (Subtype.ext ((by simpa [L, hx0] using hx : (eK (tailMap x)).val = 0).trans (by simp)))
    ext j; exact Fin.cases hx0 (fun k ↦ congrFun htail0 k) j
  exact ⟨LinearEquiv.ofInjectiveEndo L hL_inj, hφ_L⟩

/-- For any `t ≤ m'` and linearly independent family `ψ : Fin t → Module.Dual F (Fin m' → F)`,
there exists a linear automorphism `B : (Fin m' → F) ≃ₗ[F] (Fin m' → F)` straightening `ψ` to the
first `t` coordinate projections. -/
theorem exists_linearEquiv_comp_eq_proj_prefix {F : Type*} [Field F] {m' t : ℕ}
    (htm' : t ≤ m') {ψ : Fin t → Module.Dual F (Fin m' → F)} (hlin : LinearIndependent F ψ) :
    ∃ B : (Fin m' → F) ≃ₗ[F] (Fin m' → F),
      ∀ (i : Fin t) (y : Fin m' → F), ψ i (B y) = y ⟨i.val, i.isLt.trans_le htm'⟩ := by
  choose u hu using fun i : Fin t ↦ surjective_pi_of_linearIndependent_dual hlin (Pi.single i 1)
  let K := LinearMap.ker (LinearMap.pi ψ)
  let eK : (Fin (m' - t) → F) ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_pi, Fintype.card_fin, finrank_ker_pi_of_linearIndependent_dual hlin])
  let headMap : (Fin m' → F) →ₗ[F] (Fin t → F) :=
    LinearMap.funLeft F F fun i : Fin t ↦ ⟨i.val, i.isLt.trans_le htm'⟩
  let restMap : (Fin m' → F) →ₗ[F] (Fin (m' - t) → F) :=
    LinearMap.funLeft F F fun j : Fin (m' - t) ↦ ⟨t + j.val, by omega⟩
  let secMap : (Fin t → F) →ₗ[F] (Fin m' → F) := ∑ i : Fin t, (LinearMap.proj i).smulRight (u i)
  let L : (Fin m' → F) →ₗ[F] (Fin m' → F) :=
    secMap.comp headMap + K.subtype.comp (eK.toLinearMap.comp restMap)
  have hψ_L : ∀ (i : Fin t) (y : Fin m' → F), ψ i (L y) = y ⟨i.val, i.isLt.trans_le htm'⟩ := by
    intro i y
    have hk_zero : ψ i (eK (restMap y)).val = 0 :=
      congrFun (LinearMap.mem_ker.mp (eK (restMap y)).property) i
    have hsec : ψ i (secMap (headMap y)) = y ⟨i.val, i.isLt.trans_le htm'⟩ := by
      simp only [secMap, headMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, LinearMap.funLeft_apply, map_sum, map_smul, smul_eq_mul]
      have h_ui : ∀ j : Fin t, ψ i (u j) = if i = j then 1 else 0 := fun j ↦ by
        have h := congrFun (hu j) i; rw [LinearMap.pi_apply] at h; simpa [Pi.single_apply] using h
      simp [h_ui]
    simp [L, hsec, hk_zero]
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker] at hy
    have hhead : headMap y = 0 := funext fun i ↦ by
      change y ⟨i.val, i.isLt.trans_le htm'⟩ = 0; rw [← hψ_L i y, hy, map_zero]
    have hrest : restMap y = 0 := eK.injective
      (Subtype.ext ((by simpa [L, hhead] using hy : (eK (restMap y)).val = 0).trans (by simp)))
    ext k; by_cases hk : k.val < t
    · exact congrFun hhead ⟨k.val, hk⟩
    · simpa [restMap, show t + (k.val - t) = k.val by omega] using
        congrFun hrest ⟨k.val - t, by omega⟩
  exact ⟨LinearEquiv.ofInjectiveEndo L hL_inj, hψ_L⟩

end LinearCoordinateChange

/-! ### 2. Hyperplane slices and reduced polynomial divisibility -/

section HyperplaneSliceDivisibility

/-- The hyperplane slice polynomial obtained by specializing `X 0` of `h` to `α : F`. -/
def slicePoly {F : Type*} [CommRing F] {m' : ℕ}
    (h : MvPolynomial (Fin (m' + 1)) F) (α : F) : MvPolynomial (Fin m') F :=
  (MvPolynomial.finSuccEquiv F m' h).eval (MvPolynomial.C α)

/-- Definitional formula for `ReedMuller.slicePoly`. -/
theorem slicePoly_def {F : Type*} [CommRing F] {m' : ℕ}
    (h : MvPolynomial (Fin (m' + 1)) F) (α : F) :
    slicePoly h α = (MvPolynomial.finSuccEquiv F m' h).eval (MvPolynomial.C α) :=
  (rfl)

/-- Evaluating `ReedMuller.slicePoly h α` at `x'` equals evaluating `h` at `Fin.cons α x'`. -/
@[simp]
theorem eval_slicePoly {F : Type*} [CommRing F] {m' : ℕ}
    (h : MvPolynomial (Fin (m' + 1)) F) (α : F) (x' : Fin m' → F) :
    MvPolynomial.eval x' (slicePoly h α) = MvPolynomial.eval (Fin.cons α x') h := by
  rw [slicePoly_def, Polynomial.eval_eq_sum_range, map_sum, MvPolynomial.eval_eq_eval_mv_eval',
    Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  simp

/-- Taking a hyperplane slice `ReedMuller.slicePoly h α` never increases total degree. -/
theorem totalDegree_slicePoly_le {F : Type*} [CommRing F] {m' : ℕ}
    (h : MvPolynomial (Fin (m' + 1)) F) (α : F) :
    (slicePoly h α).totalDegree ≤ h.totalDegree := by
  rw [slicePoly_def, Polynomial.eval_eq_sum_range]
  refine totalDegree_finset_sum_le _ _ h.totalDegree fun d _ ↦ ?_
  by_cases h0 : (MvPolynomial.finSuccEquiv F m' h).coeff d = 0
  · simp [h0]
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← map_pow, MvPolynomial.totalDegree_C, add_zero]
    exact (Nat.le_add_right _ d).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le h d h0)

private lemma coeff_finSuccEquiv_mem_reduced {F : Type*} [Field F] [Fintype F] {m' : ℕ}
    {h : MvPolynomial (Fin (m' + 1)) F} (hh_red : h ∈ reducedMvPolySubmodule F (m' + 1))
    (d : ℕ) : (MvPolynomial.finSuccEquiv F m' h).coeff d ∈ reducedMvPolySubmodule F m' := by
  rw [mem_reducedMvPolySubmodule_iff]; intro m_exp hm j
  have hm_cons : m_exp.cons d ∈ h.support :=
    (MvPolynomial.mem_support_coeff_finSuccEquiv (f := h) (i := d) (m := m_exp)).mp hm
  simpa using (mem_reducedMvPolySubmodule_iff.mp hh_red) (m_exp.cons d) hm_cons j.succ

/-- Taking a hyperplane slice `ReedMuller.slicePoly h α` preserves membership in
`TauCeti.reducedMvPolySubmodule`. -/
theorem slicePoly_mem_reduced {F : Type*} [Field F] [Fintype F] {m' : ℕ}
    {h : MvPolynomial (Fin (m' + 1)) F} (hh_red : h ∈ reducedMvPolySubmodule F (m' + 1))
    (α : F) :
    slicePoly h α ∈ reducedMvPolySubmodule F m' := by
  rw [slicePoly_def, Polynomial.eval_eq_sum_range]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  rw [← map_pow, mul_comm, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (coeff_finSuccEquiv_mem_reduced hh_red d)

/-- Combined reducedness, total-degree bound, and evaluation formula for `ReedMuller.slicePoly`. -/
theorem slicePoly_mem_and_eval {F : Type*} [Field F] [Fintype F] {m' : ℕ}
    {h : MvPolynomial (Fin (m' + 1)) F} (hh_red : h ∈ reducedMvPolySubmodule F (m' + 1))
    (α : F) :
    slicePoly h α ∈ reducedMvPolySubmodule F m' ∧ (slicePoly h α).totalDegree ≤ h.totalDegree ∧
      ∀ x' : Fin m' → F,
        MvPolynomial.eval x' (slicePoly h α) = MvPolynomial.eval (Fin.cons α x') h :=
  ⟨slicePoly_mem_reduced hh_red α, totalDegree_slicePoly_le h α, eval_slicePoly h α⟩

/-- If a nonzero reduced polynomial `f` in `m' + 1` variables vanishes on `x 0 = α`, then
`X 0 - C α` divides `f` with a nonzero reduced quotient `g` satisfying
`g.totalDegree + 1 ≤ f.totalDegree`. -/
theorem exists_eq_X_zero_sub_C_mul {F : Type*} [Field F] [Fintype F] {m' : ℕ}
    {f : MvPolynomial (Fin (m' + 1)) F} (hf_red : f ∈ reducedMvPolySubmodule F (m' + 1))
    (hf0 : f ≠ 0) {α : F} (hα : ∀ x' : Fin m' → F, MvPolynomial.eval (Fin.cons α x') f = 0) :
    ∃ g ∈ reducedMvPolySubmodule F (m' + 1),
      g ≠ 0 ∧ g.totalDegree + 1 ≤ f.totalDegree ∧
        f = (MvPolynomial.X 0 - MvPolynomial.C α) * g := by
  let e := MvPolynomial.finSuccEquiv F m'
  let P : Polynomial (MvPolynomial (Fin m') F) := e f
  obtain ⟨hPeval_red, -, hPeval_eq⟩ := slicePoly_mem_and_eval hf_red α
  have hPeval_zero : P.eval (MvPolynomial.C α) = 0 := by
    have heq : reducedMvPolyEvalEquiv F m' ⟨slicePoly f α, hPeval_red⟩ = 0 := by
      ext x'; rw [reducedMvPolyEvalEquiv_apply]; exact (hPeval_eq x').trans (hα x')
    exact congrArg Subtype.val ((reducedMvPolyEvalEquiv F m').injective
      (heq.trans (map_zero _).symm))
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hPeval_zero
  let g : MvPolynomial (Fin (m' + 1)) F := e.symm Q
  have heC : e (MvPolynomial.C α) = Polynomial.C (MvPolynomial.C α) := by
    simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using e.commutes α
  have hfg : f = (MvPolynomial.X 0 - MvPolynomial.C α) * g := by
    apply e.injective
    rw [map_mul, map_sub, MvPolynomial.finSuccEquiv_X_zero, heC, e.apply_symm_apply]; exact hPQ
  have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by rw [hfg, h0, mul_zero])
  have hQ0 : Q ≠ 0 := fun h0 ↦ hg0 (by simp [g, h0])
  have hQ_coeff_red : ∀ d : ℕ, Q.coeff d ∈ reducedMvPolySubmodule F m' := by
    suffices hstep : ∀ k : ℕ, Q.coeff (Q.natDegree + 1 - k) ∈ reducedMvPolySubmodule F m' from
      fun d ↦ if hd : d ≤ Q.natDegree then
        (show Q.natDegree + 1 - (Q.natDegree + 1 - d) = d by omega) ▸ hstep (Q.natDegree + 1 - d)
      else (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hd)).symm ▸ Submodule.zero_mem _
    intro k; induction k with
    | zero =>
      rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
      exact Submodule.zero_mem _
    | succ k ih =>
      by_cases hk : Q.natDegree + 1 ≤ k
      · rwa [show Q.natDegree + 1 - (k + 1) = 0 by omega,
          ← show Q.natDegree + 1 - k = 0 by omega]
      · let d := Q.natDegree - k
        rw [show Q.natDegree + 1 - k = d + 1 by omega] at ih
        rw [show Q.natDegree + 1 - (k + 1) = d by omega]
        have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin m') F) ↦ p.coeff (d + 1)) hPQ
        simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul] at hc
        rw [show Q.coeff d = P.coeff (d + 1) + α • Q.coeff (d + 1) by
          rw [hc, Algebra.smul_def, MvPolynomial.algebraMap_eq, sub_add_cancel]]
        exact Submodule.add_mem _ (coeff_finSuccEquiv_mem_reduced hf_red (d + 1))
          (Submodule.smul_mem _ α ih)
  have hP_deg_lt : P.natDegree < Fintype.card F := by
    change (MvPolynomial.finSuccEquiv F m' f).natDegree < Fintype.card F
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp hf_red) 0
  have hPQ_deg : P.natDegree = 1 + Q.natDegree := by
    rw [hPQ, (Polynomial.monic_X_sub_C _).natDegree_mul' hQ0, Polynomial.natDegree_X_sub_C]
  have hg_red : g ∈ reducedMvPolySubmodule F (m' + 1) := by
    rw [mem_reducedMvPolySubmodule_iff]; intro dm hdm j
    have hcoeff_ne : (Q.coeff (dm 0)).coeff dm.tail ≠ 0 := by
      rw [← e.apply_symm_apply Q, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
      exact MvPolynomial.mem_support_iff.mp hdm
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have hQ_dm0_ne : Q.coeff (dm 0) ≠ 0 := fun h0 ↦ by rw [h0] at hcoeff_ne; simp at hcoeff_ne
      exact (Polynomial.le_natDegree_of_ne_zero hQ_dm0_ne).trans_lt (by omega)
    · simpa [Finsupp.tail_apply] using (mem_reducedMvPolySubmodule_iff.mp
        (hQ_coeff_red (dm 0))) dm.tail (MvPolynomial.mem_support_iff.mpr hcoeff_ne) j'
  have hg_deg : g.totalDegree + 1 ≤ f.totalDegree := by
    classical
    obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup g.support
      (MvPolynomial.support_nonempty.mpr hg0) (fun s ↦ s.sum fun _ e ↦ e)
    have hm₀_deg : g.totalDegree = m₀.sum fun _ e ↦ e := hm₀_eq
    let m₁ : Fin (m' + 1) →₀ ℕ := Finsupp.single 0 1 + m₀
    have hm₁_sum : (m₁.sum fun _ e ↦ e) = g.totalDegree + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ← hm₀_deg, add_comm]
    have hg_m₁ : g.coeff m₁ = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega
    have hf_m₁ : f.coeff m₁ ≠ 0 := by
      rw [hfg, sub_mul, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X_mul,
        MvPolynomial.coeff_C_mul, hg_m₁, mul_zero, sub_zero]
      exact MvPolynomial.mem_support_iff.mp hm₀_mem
    exact hm₁_sum ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hf_m₁)
  exact ⟨g, hg_red, hg0, hg_deg, hfg⟩

/-- Iterated divisibility by `∏ α ∈ A₀, (X 0 - C α)` for a nonzero reduced polynomial `f`
vanishing on all slices `x 0 = α` (`α ∈ A₀`). -/
theorem exists_eq_prod_X_zero_sub_C_mul {F : Type*} [Field F] [Fintype F] {m' : ℕ}
    {f : MvPolynomial (Fin (m' + 1)) F} (hf_red : f ∈ reducedMvPolySubmodule F (m' + 1))
    (hf0 : f ≠ 0) (A₀ : Finset F)
    (hA₀ : ∀ α ∈ A₀, ∀ x' : Fin m' → F, MvPolynomial.eval (Fin.cons α x') f = 0) :
    ∃ h ∈ reducedMvPolySubmodule F (m' + 1),
      h ≠ 0 ∧ h.totalDegree + #A₀ ≤ f.totalDegree ∧
        f = (∏ α ∈ A₀, (MvPolynomial.X 0 - MvPolynomial.C α)) * h := by
  classical
  induction A₀ using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf_red, hf0, by simp, by simp⟩
  | insert α A' hα_not ih =>
    obtain ⟨g, hg_red, hg0, hg_deg, hfg⟩ :=
      exists_eq_X_zero_sub_C_mul hf_red hf0 (hA₀ α (Finset.mem_insert_self α A'))
    have hA'_g : ∀ β ∈ A', ∀ x' : Fin m' → F, MvPolynomial.eval (Fin.cons β x') g = 0 := by
      intro β hβ x'; have hev := hA₀ β (Finset.mem_insert_of_mem hβ) x'
      rw [hfg, map_mul, map_sub, MvPolynomial.eval_X, Fin.cons_zero, MvPolynomial.eval_C,
        mul_eq_zero] at hev
      exact hev.resolve_left (sub_ne_zero.mpr fun h ↦ hα_not (h ▸ hβ))
    obtain ⟨h, hh_red, hh0, hh_deg, hgh⟩ := ih hg_red hg0 hA'_g
    exact ⟨h, hh_red, hh0, by rw [Finset.card_insert_of_notMem hα_not]; omega,
      by rw [Finset.prod_insert hα_not, mul_assoc, ← hgh, hfg]⟩

end HyperplaneSliceDivisibility

/-! ### 3. Hyperplane avoidance / empty-slice lemma -/

section HyperplaneAvoidance

/-- **Empty-hyperplane slice lemma (Serre / Kasami–Lin–Peterson counting)**: when `1 ≤ m'`,
`1 ≤ ν`, `t ≤ m'`, `ν = t * (q - 1) + s` with `s < q - 1`, every codeword
`c ∈ reedMullerCode F (ν : ℤ) (m' + 1)` of Hamming weight `(q - s) * q ^ (m' - t)` is disjoint
from at least one affine hyperplane `φ x = α` with `φ ≠ 0`. -/
theorem exists_empty_hyperplane_slice {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' ν t s : ℕ} (hm' : 1 ≤ m') (hν_pos : 1 ≤ ν) (htm' : t ≤ m')
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : (Fin (m' + 1) → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) (m' + 1))
    (hc_wt : hammingNorm c = (Fintype.card F - s) * Fintype.card F ^ (m' - t)) :
    ∃ (φ : Module.Dual F (Fin (m' + 1) → F)) (α : F),
      φ ≠ 0 ∧ ∀ x : Fin (m' + 1) → F, c x ≠ 0 → φ x ≠ α := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hwt_lt : hammingNorm c < Fintype.card F ^ (m' + 1) := by
    rw [hc_wt]; rcases eq_or_ne t 0 with rfl | ht_ne
    · rw [Nat.sub_zero, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    · calc (Fintype.card F - s) * Fintype.card F ^ (m' - t)
          ≤ Fintype.card F * Fintype.card F ^ (m' - 1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
        _ = Fintype.card F ^ m' := by rw [← pow_succ', show m' - 1 + 1 = m' by omega]
        _ < Fintype.card F ^ (m' + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m')
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Fin (m' + 1) → F, c P₀ = 0 := by
    by_contra h_all_nz; push Not at h_all_nz
    have hcard : hammingNorm c = Fintype.card F ^ (m' + 1) := by
      change #(Finset.univ.filter fun x ↦ c x ≠ 0) = Fintype.card F ^ (m' + 1)
      rw [Finset.filter_true_of_mem fun x _ ↦ h_all_nz x, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega
  let c' : (Fin (m' + 1) → F) → F := fun x ↦ c (LinearEquiv.refl F _ x + P₀)
  obtain ⟨hc'_mem, hc'_wt_eq⟩ := comp_affine_mem_and_hammingNorm (LinearEquiv.refl F _) P₀ hc
  have hc'_zero : c' 0 = 0 := by simp [c', hP₀]
  let U : Finset (Fin (m' + 1) → F) := Finset.univ.filter fun x ↦ c' x ≠ 0
  have hU_card : #U = (Fintype.card F - s) * Fintype.card F ^ (m' - t) := by
    rw [← hc_wt, ← hc'_wt_eq]; rfl
  let Hyp := {H : Projectivization.Subspace F (Fin (m' + 1) → F) //
    Module.finrank F H.submodule = m'}
  have : Finite Hyp :=
    Finite.of_equiv _ (Projectivization.Subspace.equivGrassmannian F m' (Fin (m' + 1) → F)).symm
  let instHyp : Fintype Hyp := Fintype.ofFinite Hyp
  have hm_rank : Module.finrank F (Fin (m' + 1) → F) = m' + 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hcard_Hyp : Fintype.card Hyp = ∑ i ∈ Finset.range (m' + 1), Fintype.card F ^ i := by
    rw [← Nat.card_eq_fintype_card, Projectivization.Subspace.natCard_hyperplanes hm_rank,
      Nat.card_eq_fintype_card]
  have hex_disj : ∃ H : Hyp, ∀ x ∈ U, x ∉ H.val.submodule := by
    by_contra h_every_meets; push Not at h_every_meets
    let B : ℕ := minDistFormula (Fintype.card F) m' t s
    have hB_pos : 1 ≤ B := minDistFormula_pos (by omega)
    have hU_le_qB : #U ≤ Fintype.card F * B := by
      rcases eq_or_lt_of_le htm' with rfl | ht_lt_m'
      · rw [hU_card, show B = 1 from minDistFormula_of_le (le_refl t), mul_one, Nat.sub_self,
          pow_zero, mul_one]; omega
      · conv_lhs => rw [hU_card, show m' - t = (m' - t - 1) + 1 by omega, pow_succ']
        rw [show B = (Fintype.card F - s) * Fintype.card F ^ (m' - t - 1) from
          minDistFormula_of_lt ht_lt_m']
        exact le_of_eq (by ring)
    have hslice_ge : ∀ H : Hyp, B ≤ #(U.filter fun x ↦ x ∈ H.val.submodule) := by
      intro H; obtain ⟨x₀, hx₀U, hx₀H⟩ := h_every_meets H
      let eW : (Fin m' → F) ≃ₗ[F] H.val.submodule :=
        LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, H.property])
      let f₀ := ((reducedMvPolyEvalEquiv F (m' + 1)).symm c').val
      let gW : (Fin m' → F) →ᵃ[F] (Fin (m' + 1) → F) :=
        (H.val.submodule.subtype.comp eW.toLinearMap).toAffineMap
      let cW := evalFuncLinearMap F m' (gW.compMvPolynomial f₀)
      have hcW_eval : ∀ y : Fin m' → F, cW y = c' (eW y).val := fun y ↦ by
        change evalFuncLinearMap F m' _ y = c' (eW y).val
        rw [evalFuncLinearMap_apply, AffineMap.eval_compMvPolynomial, ← evalFuncLinearMap_apply,
          evalFuncLinearMap_reducedMvPolyEvalEquiv_symm]; rfl
      have hcW_mem : cW ∈ reedMullerCode F (ν : ℤ) m' :=
        eval_mem_reedMullerCode_of_totalDegree_le F ((totalDegree_compMvPolynomial_le gW f₀).trans
          (mem_reedMullerCode_iff_totalDegree_le.mp hc'_mem))
      have hcW_ne : cW ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hx₀U).2 <| by
        have := congrFun h0 (eW.symm ⟨x₀, hx₀H⟩); rw [hcW_eval] at this; simpa using this
      have hcW_wt : hammingNorm cW = #(U.filter fun x ↦ x ∈ H.val.submodule) :=
        Finset.card_bij (fun y _ ↦ (eW y).val)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hcW_eval y ▸ (Finset.mem_filter.mp hy).2⟩, (eW y).property⟩)
          (fun _ _ _ _ h ↦ eW.injective (Subtype.ext h))
          (fun x hx ↦ ⟨eW.symm ⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hcW_eval]; simpa using
              (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩, by simp⟩)
      rw [← hcW_wt]
      rcases eq_or_lt_of_le htm' with rfl | ht_lt_m'
      · rw [show B = 1 from minDistFormula_of_le (le_refl t)]
        exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hcW_ne)
      · have hν_le_m' : ν ≤ m' * (Fintype.card F - 1) := by
          have h1 := Nat.mul_le_mul_right (Fintype.card F - 1) ht_lt_m'
          have h2 := Nat.succ_mul t (Fintype.card F - 1); omega
        exact le_hammingNorm_of_mem_reedMullerCode hν_le_m' hν_eq hs hcW_mem hcW_ne
    have hpoint_deg : ∀ x ∈ U,
        #(Finset.univ.filter fun H : Hyp ↦ x ∈ H.val.submodule) =
          ∑ i ∈ Finset.range m', Fintype.card F ^ i := by
      intro x hxU
      let pX := Projectivization.mk F x (fun h0 ↦ (Finset.mem_filter.mp hxU).2 (h0 ▸ hc'_zero))
      have hmem_pX : ∀ H : Hyp, x ∈ H.val.submodule ↔ pX ∈ H.val := fun H ↦ by
        rw [Projectivization.Subspace.mem_iff_submodule_le, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem]
      let eHyp : {H : Hyp // H ∈ Finset.univ.filter fun H : Hyp ↦ x ∈ H.val.submodule} ≃
          {H : Projectivization.Subspace F (Fin (m' + 1) → F) //
            Module.finrank F H.submodule = m' ∧ pX ∈ H} :=
        ⟨fun H ↦ ⟨H.val.val, H.val.property,
            (hmem_pX H.val).mp (Finset.mem_filter.mp H.property).2⟩,
         fun H ↦ ⟨⟨H.val, H.property.1⟩,
           Finset.mem_filter.mpr
             ⟨Finset.mem_univ _, (hmem_pX ⟨H.val, H.property.1⟩).mpr H.property.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eHyp,
        Projectivization.Subspace.natCard_hyperplanes_mem hm_rank pX, Nat.card_eq_fintype_card]
    have hdouble : ∑ H : Hyp, #(U.filter fun x ↦ x ∈ H.val.submodule) =
        #U * ∑ i ∈ Finset.range m', Fintype.card F ^ i := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.card_filter]
      rw [Finset.sum_congr rfl hpoint_deg, Finset.sum_const, smul_eq_mul]
    have hlhs : (∑ i ∈ Finset.range (m' + 1), Fintype.card F ^ i) * B ≤
        ∑ H : Hyp, #(U.filter fun x ↦ x ∈ H.val.submodule) := by
      rw [← hcard_Hyp, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun H _ ↦ hslice_ge H
    have hsum_pos : 1 ≤ ∑ i ∈ Finset.range m', Fintype.card F ^ i := by
      simpa using Finset.single_le_sum (f := fun i ↦ Fintype.card F ^ i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hm')
    have hrange_succ : ∑ i ∈ Finset.range (m' + 1), Fintype.card F ^ i =
        Fintype.card F * (∑ i ∈ Finset.range m', Fintype.card F ^ i) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ ↦ pow_succ' _ i)
    have hmul_le := (Nat.mul_le_mul_right _ hU_le_qB).trans_eq
      (show Fintype.card F * B * (∑ i ∈ Finset.range m', Fintype.card F ^ i) =
        Fintype.card F * (∑ i ∈ Finset.range m', Fintype.card F ^ i) * B by ring)
    rw [hrange_succ, add_mul, one_mul] at hlhs; omega
  rcases hex_disj with ⟨H, hH_disj⟩
  have hquot_rank : Module.finrank F ((Fin (m' + 1) → F) ⧸ H.val.submodule) =
      Module.finrank F F := by
    have hadd := Submodule.finrank_quotient_add_finrank H.val.submodule
    rw [hm_rank, H.property] at hadd; rw [Module.finrank_self]; omega
  let eQ : ((Fin (m' + 1) → F) ⧸ H.val.submodule) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ hquot_rank
  let φ : Module.Dual F (Fin (m' + 1) → F) := eQ.toLinearMap.comp H.val.submodule.mkQ
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨z, hz⟩ := H.val.submodule.mkQ_surjective (eQ.symm 1)
    intro h0; have h1 : φ z = 1 := by simp [φ, hz]
    rw [h0, LinearMap.zero_apply] at h1; exact zero_ne_one h1
  refine ⟨φ, φ P₀, hφ_ne, fun x hx_nz hφ_eq ↦ hH_disj (x - P₀)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c', sub_add_cancel] using hx_nz⟩) ?_⟩
  have h0 : φ (x - P₀) = 0 := by rw [map_sub, hφ_eq, sub_self]
  exact (Submodule.Quotient.mk_eq_zero H.val.submodule).mp (eQ.injective (by simpa [φ] using h0))

end HyperplaneAvoidance

/-! ### Univariate product helpers for reducedness and monomial coefficients -/

private lemma finSuccEquiv_rename_succ {F : Type*} [CommRing F] {n : ℕ}
    (Q : MvPolynomial (Fin n) F) :
    MvPolynomial.finSuccEquiv F n (MvPolynomial.rename Fin.succ Q) = Polynomial.C Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using
      (MvPolynomial.finSuccEquiv F n).commutes a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_aeval_X_zero {F : Type*} [CommRing F] {n : ℕ} (p : Polynomial F) :
    MvPolynomial.finSuccEquiv F n
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) F) p) =
      p.map MvPolynomial.C := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Polynomial.map_add, hp₁, hp₂]
  | monomial d a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 1; simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using
      (MvPolynomial.finSuccEquiv F n).commutes a

private lemma coeff_prod_aeval_X {F : Type*} [CommRing F] :
    ∀ {n : ℕ} (P : Fin n → Polynomial F) (d : Fin n →₀ ℕ),
      (∏ k : Fin n,
        Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) F) (P k)).coeff d =
        ∏ k : Fin n, (P k).coeff (d k)
  | 0, _, d => by rw [Subsingleton.elim d 0]; simp
  | n + 1, P, d => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    let Q : MvPolynomial (Fin n) F := ∏ k : Fin n, Polynomial.aeval (MvPolynomial.X k) (P k.succ)
    have hrename : (∏ k : Fin n,
        Polynomial.aeval (MvPolynomial.X k.succ : MvPolynomial (Fin (n + 1)) F) (P k.succ)) =
        MvPolynomial.rename Fin.succ Q := by
      rw [map_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      induction P k.succ using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | monomial r a =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
          MvPolynomial.rename_C, MvPolynomial.rename_X]
    rw [hrename, ← d.cons_tail, ← MvPolynomial.finSuccEquiv_coeff_coeff, map_mul,
      finSuccEquiv_aeval_X_zero, finSuccEquiv_rename_succ, Polynomial.coeff_mul_C,
      Polynomial.coeff_map, MvPolynomial.coeff_C_mul,
      coeff_prod_aeval_X (fun k ↦ P k.succ) d.tail]; rfl

private lemma prod_aeval_X_mem_reduced {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : Fin n → Polynomial F) (hdeg : ∀ k, (P k).natDegree < Fintype.card F) :
    (∏ k : Fin n, Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) F) (P k)) ∈
      reducedMvPolySubmodule F n := by
  rw [mem_reducedMvPolySubmodule_iff]; intro d hd k
  have hne : ∏ j : Fin n, (P j).coeff (d j) ≠ 0 := by
    rw [← coeff_prod_aeval_X]; exact MvPolynomial.mem_support_iff.mp hd
  exact (Polynomial.le_natDegree_of_ne_zero
    ((Finset.prod_ne_zero_iff.mp hne) k (Finset.mem_univ k))).trans_lt (hdeg k)

/-! ### 4. Polynomial translations and coordinate-invariance degree drop -/

section PolyTranslation

/-- Translating a reduced polynomial via `AffineEquiv.constVAdd F (Fin n → F) w • p` preserves
membership in `TauCeti.reducedMvPolySubmodule`. -/
theorem constVAdd_smul_mem_reduced {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (w : Fin n → F) {p : MvPolynomial (Fin n) F} (hp : p ∈ reducedMvPolySubmodule F n) :
    AffineEquiv.constVAdd F (Fin n → F) w • p ∈ reducedMvPolySubmodule F n := by
  classical
  let e := AffineEquiv.constVAdd F (Fin n → F) w
  rw [p.as_sum, Finset.smul_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_lt : ∀ k : Fin n, d k < Fintype.card F := mem_reducedMvPolySubmodule_iff.mp hp d hd
  have hmon : e • MvPolynomial.monomial d (p.coeff d) =
      p.coeff d • ∏ k : Fin n, Polynomial.aeval (MvPolynomial.X k)
        ((Polynomial.X - Polynomial.C (w k)) ^ d k) := by
    rw [MvPolynomial.monomial_eq, smul_mul', MvPolynomial.affineEquiv_smul_C,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    congr 1; rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _
      (fun _ _ ↦ by simp), MvPolynomial.affineEquiv_smul_def, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow, ← MvPolynomial.affineEquiv_smul_def, MvPolynomial.constVAdd_smul_X, map_pow,
      map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hmon]; exact Submodule.smul_mem _ _ (prod_aeval_X_mem_reduced _ fun k ↦
    (Polynomial.natDegree_pow_le.trans (by simp)).trans_lt (hd_lt k))

private lemma totalDegree_constVAdd_smul_monomial_sub_le {F σ : Type*} [CommRing F]
    [Fintype σ] [DecidableEq σ] (w : σ → F) :
    ∀ (N : ℕ) {d : σ →₀ ℕ} (a : F), (d.sum fun _ r ↦ r) = N + 1 →
      (AffineEquiv.constVAdd F (σ → F) w • MvPolynomial.monomial d a -
        MvPolynomial.monomial d a).totalDegree ≤ N
  | 0, d, a, hsum => by
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hsum
    have hmon : MvPolynomial.monomial (Finsupp.single j 1) a =
        MvPolynomial.C a * MvPolynomial.X j := by simp [MvPolynomial.monomial_eq]
    rw [hmon, show AffineEquiv.constVAdd F (σ → F) w • (MvPolynomial.C a * MvPolynomial.X j) -
        MvPolynomial.C a * MvPolynomial.X j = MvPolynomial.C (-(a * w j)) by
      rw [smul_mul', MvPolynomial.affineEquiv_smul_C, MvPolynomial.constVAdd_smul_X,
        mul_sub, ← MvPolynomial.C_mul, map_neg]; ring,
      MvPolynomial.totalDegree_C]
  | N' + 1, d, a, hsum => by
    have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hsum; omega
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hdj : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    let d' : σ →₀ ℕ := d - Finsupp.single j 1
    have hd_eq : d' + Finsupp.single j 1 = d := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [d', Nat.sub_add_cancel hdj]
      · simp [d', hkj]
    have hd'_sum : (d'.sum fun _ r ↦ r) = N' + 1 := by
      have hadd : ((d' + Finsupp.single j 1).sum fun _ r ↦ r) = (d'.sum fun _ r ↦ r) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rw [hd_eq, hsum] at hadd; omega
    let e := AffineEquiv.constVAdd F (σ → F) w
    let M' := MvPolynomial.monomial d' a
    have hM_eq : MvPolynomial.monomial d a = M' * MvPolynomial.X j := by
      rw [← hd_eq, show (MvPolynomial.X j : MvPolynomial σ F) =
        MvPolynomial.monomial (Finsupp.single j 1) 1 by
          rw [← pow_one (MvPolynomial.X j), MvPolynomial.X_pow_eq_monomial],
        MvPolynomial.monomial_mul_monomial, mul_one]
    have hsplit : e • (M' * MvPolynomial.X j) - M' * MvPolynomial.X j =
        (e • M' - M') * MvPolynomial.X j - MvPolynomial.C (w j) * (e • M') := by
      rw [smul_mul', MvPolynomial.constVAdd_smul_X]; ring
    rw [hM_eq, hsplit]; refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hih : (e • M' - M').totalDegree ≤ N' :=
        totalDegree_constVAdd_smul_monomial_sub_le w N' a hd'_sum
      have hX : (MvPolynomial.X j : MvPolynomial σ F).totalDegree ≤ 1 := by
        cases subsingleton_or_nontrivial F
        · rw [Subsingleton.elim (MvPolynomial.X j : MvPolynomial σ F) 0]; simp
        · simp
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.affineEquiv_smul_def]
      exact (totalDegree_compMvPolynomial_le e.symm.toAffineMap M').trans
        ((MvPolynomial.totalDegree_monomial_le d' a).trans (le_of_eq hd'_sum))

/-- **Translation degree-drop lemma**: if `p.totalDegree ≤ D + 1`, then
`(AffineEquiv.constVAdd F (σ → F) w • p - p).totalDegree ≤ D`. -/
theorem totalDegree_constVAdd_smul_sub_le {F σ : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (w : σ → F) {p : MvPolynomial σ F} {D : ℕ} (hp : p.totalDegree ≤ D + 1) :
    (AffineEquiv.constVAdd F (σ → F) w • p - p).totalDegree ≤ D := by
  classical
  rw [p.as_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine totalDegree_finset_sum_le p.support _ D fun d hd ↦ ?_
  rcases eq_or_ne (d.sum fun _ r ↦ r) 0 with h0 | hne
  · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using h0)
    subst hd0
    simp [MvPolynomial.monomial_zero']
  · have hle : (d.sum fun _ r ↦ r) ≤ D + 1 := (MvPolynomial.le_totalDegree hd).trans hp
    exact (totalDegree_constVAdd_smul_monomial_sub_le w ((d.sum fun _ r ↦ r) - 1) (p.coeff d)
      (by omega)).trans (by omega)

end PolyTranslation

/-! ### 5. Standard DGM indicator polynomials and top/sub-top coefficients -/

section StdIndicatorPoly

private lemma card_filter_lt {m' t : ℕ} (htm' : t ≤ m') :
    #(Finset.univ.filter fun k : Fin m' ↦ k.val < t) = t := by
  trans #(Finset.univ : Finset (Fin t))
  · exact Finset.card_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin t))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun i _ ↦ ⟨⟨i.val, i.isLt.trans_le htm'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
  · simp

/-- Univariate factor of `ReedMuller.stdIndicatorPoly` in coordinate `k : Fin m'`: equal to
`1 - (X + C (b k)) ^ (|F| - 1)` for `k.val < t` and `1` otherwise. -/
def stdIndicatorFactor {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (b : Fin t → F) (k : Fin m') : Polynomial F :=
  if hk : k.val < t then 1 - (Polynomial.X + Polynomial.C (b ⟨k.val, hk⟩)) ^ (Fintype.card F - 1)
  else 1

/-- Definitional formula for `ReedMuller.stdIndicatorFactor`. -/
theorem stdIndicatorFactor_def {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (b : Fin t → F) (k : Fin m') :
    stdIndicatorFactor b k =
      if hk : k.val < t then
        1 - (Polynomial.X + Polynomial.C (b ⟨k.val, hk⟩)) ^ (Fintype.card F - 1)
      else 1 :=
  (rfl)

private lemma coeff_stdIndicatorFactor_top {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (b : Fin t → F) {k : Fin m'} (hk : k.val < t) :
    (stdIndicatorFactor b k).coeff (Fintype.card F - 1) = -1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [stdIndicatorFactor_def]; simp only [hk, ↓reduceDIte]
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega),
    Polynomial.coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one, zero_sub]

/-- Standard coordinate-aligned DGM indicator polynomial
`C c * ∏ k : Fin t, (1 - (X k + C (b k)) ^ (|F| - 1))` in `m'` variables. -/
def stdIndicatorPoly {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (c : F) (b : Fin t → F) : MvPolynomial (Fin m') F :=
  MvPolynomial.C c * ∏ k : Fin m',
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin m') F) (stdIndicatorFactor b k)

/-- Definitional formula for `ReedMuller.stdIndicatorPoly`. -/
theorem stdIndicatorPoly_def {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (c : F) (b : Fin t → F) :
    stdIndicatorPoly (m' := m') c b =
      MvPolynomial.C c * ∏ k : Fin m',
        Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin m') F) (stdIndicatorFactor b k) :=
  (rfl)

/-- Every `ReedMuller.stdIndicatorPoly c b` belongs to `TauCeti.reducedMvPolySubmodule F m'`. -/
theorem stdIndicatorPoly_mem_reduced {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (c : F) (b : Fin t → F) :
    stdIndicatorPoly (m' := m') c b ∈ reducedMvPolySubmodule F m' := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [stdIndicatorPoly_def, show MvPolynomial.C c * _ = c • _ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]]
  refine Submodule.smul_mem _ _ (prod_aeval_X_mem_reduced _ fun k ↦ ?_)
  rw [stdIndicatorFactor_def]; split_ifs with hk
  · have hdeg : ((Polynomial.X + Polynomial.C (b ⟨k.val, hk⟩)) ^ (Fintype.card F - 1)).natDegree ≤
        Fintype.card F - 1 := Polynomial.natDegree_pow_le.trans (by simp)
    exact (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt (by simp; omega) (hdeg.trans_lt (by omega)))
  · simp; omega

/-- Evaluation formula for `ReedMuller.stdIndicatorPoly c b` when `t ≤ m'`. -/
@[simp]
theorem eval_stdIndicatorPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m' t : ℕ}
    (htm' : t ≤ m') (c : F) (b : Fin t → F) (y : Fin m' → F) :
    MvPolynomial.eval y (stdIndicatorPoly c b) =
      if ∀ i : Fin t, y ⟨i.val, i.isLt.trans_le htm'⟩ + b i = 0 then c else 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [stdIndicatorPoly_def, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
  by_cases hall : ∀ i : Fin t, y ⟨i.val, i.isLt.trans_le htm'⟩ + b i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    suffices ∏ k : Fin m', MvPolynomial.eval y
        (Polynomial.aeval (MvPolynomial.X k) (stdIndicatorFactor b k)) = 1 by rw [this, mul_one]
    refine Finset.prod_eq_one fun k _ ↦ ?_; rw [stdIndicatorFactor_def]; split_ifs with hk
    · simp [hall ⟨k.val, hk⟩, zero_pow (show Fintype.card F - 1 ≠ 0 by omega)]
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]; push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    refine mul_eq_zero_of_right c
      (Finset.prod_eq_zero (Finset.mem_univ ⟨i₀.val, i₀.isLt.trans_le htm'⟩) ?_)
    simp [stdIndicatorFactor_def, i₀.isLt, FiniteField.pow_card_sub_one_eq_one _ hi₀]

/-- Top-degree coefficient formula for `ReedMuller.stdIndicatorPoly c b`: the exponent `dTop`
with `dTop k = |F| - 1` for `k < t` and `0` otherwise has total degree `t * (|F| - 1)` and
coefficient `c * (-1) ^ t`. -/
theorem coeff_stdIndicatorPoly_top {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (htm' : t ≤ m') (c : F) (b : Fin t → F) :
    let dTop : Fin m' →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun k ↦ if k.val < t then Fintype.card F - 1 else 0
    (dTop.sum fun _ r ↦ r) = t * (Fintype.card F - 1) ∧
      (stdIndicatorPoly c b).coeff dTop = c * (-1 : F) ^ t := by
  let dTop : Fin m' →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun k ↦ if k.val < t then Fintype.card F - 1 else 0
  have hdTop_apply (k : Fin m') : dTop k = if k.val < t then Fintype.card F - 1 else 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [Finsupp.sum_fintype dTop (fun _ r ↦ r) (fun _ ↦ rfl)]
    simp_rw [hdTop_apply, ← Finset.sum_filter]
    rw [Finset.sum_const, card_filter_lt htm', smul_eq_mul]
  · rw [stdIndicatorPoly_def, MvPolynomial.coeff_C_mul, coeff_prod_aeval_X]; congr 1
    have hfac : ∀ k : Fin m',
        (stdIndicatorFactor b k).coeff (dTop k) = if k.val < t then (-1 : F) else 1 := fun k ↦ by
      rw [hdTop_apply]; by_cases hk : k.val < t
      · simp only [hk, ↓reduceIte]; exact coeff_stdIndicatorFactor_top b hk
      · simp [stdIndicatorFactor_def, hk]
    rw [Finset.prod_congr rfl fun k _ ↦ hfac k, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, card_filter_lt htm']

/-- Sub-top-degree coefficient formula for `ReedMuller.stdIndicatorPoly c b` when
`3 ≤ Fintype.card F` and `t ≤ m'`: lowering the exponent at coordinate `i₀ : Fin t` from
`|F| - 1` to `|F| - 2` yields total degree `t * (|F| - 1) - 1` and coefficient
`c * ((-1) ^ (t - 1) * b i₀)`. -/
theorem coeff_stdIndicatorPoly_sub {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (hq3 : 3 ≤ Fintype.card F) (htm' : t ≤ m') (i₀ : Fin t) (c : F) (b : Fin t → F) :
    let dSub : Fin m' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦
      if k.val = i₀.val then Fintype.card F - 2
      else if k.val < t then Fintype.card F - 1 else 0
    (dSub.sum fun _ r ↦ r) = t * (Fintype.card F - 1) - 1 ∧
      (stdIndicatorPoly c b).coeff dSub = c * ((-1 : F) ^ (t - 1) * b i₀) := by
  classical
  let dSub : Fin m' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦
    if k.val = i₀.val then Fintype.card F - 2 else if k.val < t then Fintype.card F - 1 else 0
  have hdSub_apply (k : Fin m') : dSub k = if k.val = i₀.val then Fintype.card F - 2
    else if k.val < t then Fintype.card F - 1 else 0 := rfl
  let k₀ : Fin m' := ⟨i₀.val, i₀.isLt.trans_le htm'⟩
  have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin m' ↦ k.val < t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀.isLt⟩
  have hcard_S : #((Finset.univ.erase k₀).filter fun k : Fin m' ↦ k.val < t) = t - 1 := by
    rw [show (Finset.univ.erase k₀).filter (fun k : Fin m' ↦ k.val < t) =
        (Finset.univ.filter fun k : Fin m' ↦ k.val < t).erase k₀ by ext k; simp [and_comm],
      Finset.card_erase_of_mem hk₀_mem, card_filter_lt htm']
  refine ⟨?_, ?_⟩
  · rw [Finsupp.sum_fintype dSub (fun _ r ↦ r) (fun _ ↦ rfl),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hsum_er : ∑ k ∈ Finset.univ.erase k₀, dSub k = (t - 1) * (Fintype.card F - 1) := by
      have hterm : ∀ k ∈ Finset.univ.erase k₀,
          dSub k = if k.val < t then Fintype.card F - 1 else 0 := fun k hk ↦ by
        have hk_ne : k.val ≠ i₀.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp [hdSub_apply, hk_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, hcard_S, smul_eq_mul]
    rw [show dSub k₀ = Fintype.card F - 2 by simp [hdSub_apply, k₀], hsum_er]
    have ht_pos : 1 ≤ t := Fin.pos i₀
    rw [show t * (Fintype.card F - 1) = (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]]
    omega
  · rw [stdIndicatorPoly_def, MvPolynomial.coeff_C_mul, coeff_prod_aeval_X,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have hk₀_fac : (stdIndicatorFactor b k₀).coeff (dSub k₀) = b i₀ := by
      have hi₀_eq : (⟨k₀.val, i₀.isLt⟩ : Fin t) = i₀ := Fin.ext rfl
      simp only [stdIndicatorFactor_def, k₀, i₀.isLt, ↓reduceDIte, hi₀_eq, hdSub_apply, ↓reduceIte]
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega),
        Polynomial.coeff_X_add_C_pow,
        show Fintype.card F - 1 - (Fintype.card F - 2) = 1 by omega, pow_one,
        show (Fintype.card F - 1).choose (Fintype.card F - 2) = Fintype.card F - 1 from by
          rw [← Nat.choose_symm (by omega),
            show Fintype.card F - 1 - (Fintype.card F - 2) = 1 by omega, Nat.choose_one_right],
        show ((Fintype.card F - 1 : ℕ) : F) = -1 by
          rw [Nat.cast_sub (by omega), Nat.cast_card_eq_zero, Nat.cast_one, zero_sub]]
      ring
    have herase_prod : ∏ k ∈ Finset.univ.erase k₀, (stdIndicatorFactor b k).coeff (dSub k) =
        (-1 : F) ^ (t - 1) := by
      have hterm : ∀ k ∈ Finset.univ.erase k₀,
          (stdIndicatorFactor b k).coeff (dSub k) = if k.val < t then (-1 : F) else 1 := by
        intro k hk; have hk_ne : k.val ≠ i₀.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        by_cases hlt : k.val < t
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hdSub_apply]
          simp only [hk_ne, ↓reduceIte, hlt]; exact coeff_stdIndicatorFactor_top b hlt
        · simp [stdIndicatorFactor_def, hlt, hdSub_apply, hk_ne]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, hcard_S]
    rw [hk₀_fac, herase_prod]; ring

end StdIndicatorPoly

end ReedMuller
