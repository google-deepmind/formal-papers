/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.Geometry.HyperplaneArrangement.Freeness
public import PaperLib.Geometry.HyperplaneArrangement.SaitoCriterion

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Jacobian Syzygies, Irrelevant Saturation, and Freeness in Dimension Three

Develops graded ternary Jacobian syzygies, the minimal syzygy degree `MvPolynomial.mdr`, and
irrelevant saturation `MvPolynomial.IsIrrelevantSaturated` with respect to Mathlib's irrelevant
ideal `MvPolynomial.idealOfVars`, and proves the exact equivalence between freeness of a nonempty
central hyperplane arrangement in `K³` (over a field of characteristic zero) and irrelevant
saturation of its Jacobian ideal, together with the exponent formula
`exponents A = {1, mdr(Q(A)), |A| - 1 - mdr(Q(A))}`.

## Main declarations

* `MvPolynomial`: `HasHomogJacobianSyzygy`, `mdr`, `hasHomogJacobianSyzygy_mdr`,
  `mdr_le_of_hasHomogJacobianSyzygy`, `le_mdr_of_forall_not`, `IsIrrelevantSaturated`,
  `isIrrelevantSaturated_iff_forall_X_mul`.
* `HyperplaneArrangement`: `coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy`,
  `exists_euler_add_jacobianSyzygy`, `exists_euler_add_jacobianSyzygy_homog`,
  `isIrrelevantSaturated_jacobianIdeal_iff_isFreeCoord`,
  `isIrrelevantSaturated_jacobianIdeal_iff_isFreeCentral`, `exponents_eq_of_isFreeCentral_three`,
  `coordTriangleCentral`, `coordTriangleCentral_rat_witness`,
  `not_isIrrelevantSaturated_jacobianIdeal_genericFourPlanesCentral_rat`.

## References

* Marek Janasz, Izabela Leśniak, *On free line arrangements with double, triple and quadruple
  points*, arXiv:2504.05872 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Part 1: Graded Jacobian syzygies, `mdr`, and irrelevant saturation -/

namespace MvPolynomial

section GradedJacobianSyzygy

variable {R : Type*} [CommRing R]

/-- A ternary polynomial `f` admits a nonzero homogeneous Jacobian syzygy of degree `r` if there
exists a nonzero `v ∈ jacobianSyzygySubmodule f` whose entries are homogeneous of degree `r`. -/
def HasHomogJacobianSyzygy (f : MvPolynomial (Fin 3) R) (r : ℕ) : Prop :=
  ∃ v ∈ jacobianSyzygySubmodule f, v ≠ 0 ∧ ∀ i : Fin 3, (v i).IsHomogeneous r

/-- Definitional expansion of `MvPolynomial.HasHomogJacobianSyzygy`. -/
theorem hasHomogJacobianSyzygy_def (f : MvPolynomial (Fin 3) R) (r : ℕ) :
    HasHomogJacobianSyzygy f r ↔
      ∃ v ∈ jacobianSyzygySubmodule f, v ≠ 0 ∧ ∀ i : Fin 3, (v i).IsHomogeneous r := Iff.rfl

/-- Characterization of `MvPolynomial.HasHomogJacobianSyzygy` in explicit Jacobian-sum form. -/
theorem hasHomogJacobianSyzygy_iff (f : MvPolynomial (Fin 3) R) (r : ℕ) :
    HasHomogJacobianSyzygy f r ↔
      ∃ v : Fin 3 → MvPolynomial (Fin 3) R,
        (∑ i : Fin 3, v i * pderiv i f = 0) ∧ v ≠ 0 ∧ ∀ i : Fin 3, (v i).IsHomogeneous r := by
  simp only [hasHomogJacobianSyzygy_def, mem_jacobianSyzygySubmodule_iff]

/-- The minimal degree `mdr(f)` of a nonzero homogeneous Jacobian syzygy of `f` (or `0` if none
exists). -/
noncomputable def mdr (f : MvPolynomial (Fin 3) R) : ℕ := sInf {r : ℕ | HasHomogJacobianSyzygy f r}

/-- Definitional expansion of `MvPolynomial.mdr`. -/
theorem mdr_def (f : MvPolynomial (Fin 3) R) :
    mdr f = sInf {r : ℕ | HasHomogJacobianSyzygy f r} := by rfl

/-- If `f` admits a nonzero homogeneous Jacobian syzygy, then it admits one of degree `mdr f`. -/
theorem hasHomogJacobianSyzygy_mdr {f : MvPolynomial (Fin 3) R}
    (h : ∃ r, HasHomogJacobianSyzygy f r) : HasHomogJacobianSyzygy f (mdr f) :=
  Nat.sInf_mem (s := {r : ℕ | HasHomogJacobianSyzygy f r}) h

/-- Every degree `r` carrying a nonzero homogeneous Jacobian syzygy bounds `mdr f` from above. -/
theorem mdr_le_of_hasHomogJacobianSyzygy {f : MvPolynomial (Fin 3) R} {r : ℕ}
    (h : HasHomogJacobianSyzygy f r) : mdr f ≤ r := Nat.sInf_le h

/-- If `f` admits a nonzero homogeneous Jacobian syzygy and none of degree `< m`, then
`m ≤ mdr f`. -/
theorem le_mdr_of_forall_not {f : MvPolynomial (Fin 3) R} {m : ℕ}
    (hex : ∃ r, HasHomogJacobianSyzygy f r) (h : ∀ r < m, ¬ HasHomogJacobianSyzygy f r) :
    m ≤ mdr f := by
  by_contra hlt; exact h (mdr f) (Nat.lt_of_not_ge hlt) (hasHomogJacobianSyzygy_mdr hex)

end GradedJacobianSyzygy

section IrrelevantSaturation

/-- An ideal `I` of `MvPolynomial σ R` is irrelevant-saturated if `𝔪^N * (g) ≤ I` for some `N : ℕ`
implies `g ∈ I`, where `𝔪 = idealOfVars σ R`. -/
def IsIrrelevantSaturated {R σ : Type*} [CommSemiring R] (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ g : MvPolynomial σ R, (∃ N : ℕ, idealOfVars σ R ^ N * Ideal.span {g} ≤ I) → g ∈ I

/-- Definitional expansion of `MvPolynomial.IsIrrelevantSaturated`. -/
theorem isIrrelevantSaturated_def {R σ : Type*} [CommSemiring R] (I : Ideal (MvPolynomial σ R)) :
    IsIrrelevantSaturated I ↔
      ∀ g : MvPolynomial σ R, (∃ N : ℕ, idealOfVars σ R ^ N * Ideal.span {g} ≤ I) → g ∈ I :=
  Iff.rfl

/-- An ideal `I` of `MvPolynomial σ R` is irrelevant-saturated if and only if every `g` satisfying
`X i * g ∈ I` for all `i : σ` already lies in `I`. -/
theorem isIrrelevantSaturated_iff_forall_X_mul {R σ : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) :
    IsIrrelevantSaturated I ↔ ∀ g : MvPolynomial σ R, (∀ i : σ, X i * g ∈ I) → g ∈ I := by
  constructor
  · intro hsat g hg; refine hsat g ⟨1, ?_⟩
    rw [pow_one, Ideal.mul_le]; intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [show X i * (g * r) = r * (X i * g) by ring]; exact I.mul_mem_left r (hg i)
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [add_mul]; exact I.add_mem ihx ihy
    | smul c _ _ ihx => rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left c ihx
  · intro h1 g ⟨N, hN⟩
    induction N generalizing g with
    | zero => rw [pow_zero, one_mul] at hN; exact hN (Ideal.subset_span rfl)
    | succ N ih =>
      refine h1 g fun i ↦ ih (X i * g) ?_
      rw [Ideal.mul_le]; intro a ha b hb; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have ha' : a * (r * X i) ∈ idealOfVars σ R ^ (N + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul ha (Ideal.mul_mem_left _ r (Ideal.subset_span ⟨i, rfl⟩))
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hN (Ideal.mul_mem_mul ha' (Ideal.subset_span rfl))

end IrrelevantSaturation
end MvPolynomial

/-! ### Part 2: Euler splitting, Hilbert–Burch saturation, and graded Nakayama lifting -/

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization
open Module (Dual)
open MvPolynomial (C X pderiv homogeneousComponent)

/-! #### 2.1 Private polynomial, homogeneity, projection, and subspace-avoidance helpers -/

section PolyHelpers
open MvPolynomial (homogeneousComponent_of_mem homogeneousComponent_isHomogeneous
  homogeneousComponent_eq_zero sum_homogeneousComponent isHomogeneous_zero isHomogeneous_X rename
  rename_X)

private lemma proj3_ne_zero' (K : Type*) [Field K] (i : Fin 3) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) i : Dual K (Fin 3 → K)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single i (1 : K)); simp at this

private lemma homogeneousComponent_mul_of_isHomogeneous {K σ : Type*} [CommSemiring K]
    {p q : MvPolynomial σ K} {d : ℕ} (hq : q.IsHomogeneous d) (k : ℕ) :
    homogeneousComponent k (p * q) =
      if d ≤ k then homogeneousComponent (k - d) p * q else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent (φ := p)]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ r, homogeneousComponent k (homogeneousComponent r p * q) =
      if r + d = k then homogeneousComponent r p * q else 0 := fun r ↦ by
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous r p).mul hq)]
    by_cases h : r + d = k <;> simp [h, Ne.symm]
  simp_rw [hterm]; split_ifs with hdk
  · by_cases hlt : k - d < p.totalDegree + 1
    · rw [Finset.sum_eq_single (k - d) (fun r _ hr ↦ by simp [show r + d ≠ k by omega])
        (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm),
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_add_cancel hdk) h]
    · rw [homogeneousComponent_eq_zero (k - d) p (by omega), zero_mul]
      exact Finset.sum_eq_zero fun r hr ↦ by
        simp [show r + d ≠ k by rw [Finset.mem_range] at hr; omega]
  · exact Finset.sum_eq_zero fun r _ ↦ by simp [show r + d ≠ k by omega]

private lemma isHomogeneous_of_mul_isHomogeneous {K σ : Type*} [Field K]
    {p q : MvPolynomial σ K} {d m : ℕ} (hq : q.IsHomogeneous m) (hq0 : q ≠ 0)
    (hpq : (p * q).IsHomogeneous d) : p.IsHomogeneous (d - m) ∧ (d < m → p = 0) := by
  have hzero : ∀ r, r + m ≠ d → homogeneousComponent r p = 0 := fun r hr ↦ by
    have h1 := homogeneousComponent_mul_of_isHomogeneous (p := p) hq (r + m)
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h1
    have h2 : homogeneousComponent (r + m) (p * q) = 0 := by
      rw [homogeneousComponent_of_mem hpq]; simp [hr]
    exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_right hq0
  have hvan : d < m → p = 0 := fun hlt ↦ by
    rw [← sum_homogeneousComponent (φ := p)]; exact Finset.sum_eq_zero fun r _ ↦ hzero r (by omega)
  refine ⟨?_, hvan⟩; by_cases hdm : m ≤ d
  · have hp_eq : p = homogeneousComponent (d - m) p := by
      conv_lhs => rw [← sum_homogeneousComponent (φ := p)]
      by_cases hlt' : d - m < p.totalDegree + 1
      · exact Finset.sum_eq_single (d - m) (fun r _ hr ↦ hzero r (by omega))
          (fun hm ↦ absurd (Finset.mem_range.mpr hlt') hm)
      · rw [homogeneousComponent_eq_zero (d - m) p (by omega)]
        exact Finset.sum_eq_zero fun r hr ↦ hzero r (by rw [Finset.mem_range] at hr; omega)
    rw [hp_eq]; exact homogeneousComponent_isHomogeneous (d - m) p
  · rw [hvan (by omega)]; exact isHomogeneous_zero σ K (d - m)

private lemma totalDegree_pderiv_lt {K σ : Type*} [CommRing K] {p : MvPolynomial σ K} {i : σ}
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hstep : ∀ m ∈ (pderiv i p).support, m.sum (fun _ e ↦ e) + 1 ≤ p.totalDegree := fun m hm ↦ by
    have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 :=
      left_ne_zero_of_mul (by rwa [← MvPolynomial.coeff_pderiv, ← MvPolynomial.mem_support_iff])
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl] at hle
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp
  rw [MvPolynomial.totalDegree,
    Finset.sup_lt_iff (by change 0 < p.totalDegree; have := hstep m₀ hm₀; omega)]
  exact fun m hm ↦ by have := hstep m hm; omega

private lemma eq_C_of_forall_pderiv_eq_zero {K σ : Type*} [Field K] [CharZero K]
    {p : MvPolynomial σ K} (hp : ∀ i : σ, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m; rw [MvPolynomial.coeff_C]; split_ifs with hm
  · rw [← hm]
  · obtain ⟨i, hmi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h; exact hm (Finsupp.ext fun i ↦ by simpa using h i)
    let m' : σ →₀ ℕ := m - Finsupp.single i 1
    have hm_eq : m' + Finsupp.single i 1 = m := Finsupp.ext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [m', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [m', hj]
    have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff m') (hp i)
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_add_one_ne_zero (m' i))

private lemma euler_sum_definingPoly {K : Type*} [Field K]
    (A : Finset (ℙ K (Dual K (Fin 3 → K)))) :
    ∑ i : Fin 3, X i * pderiv i (definingPoly A) = C (A.card : K) * definingPoly A := by
  have h1 := eulerDeriv_of_isHomogeneous (isHomogeneous_definingPoly A)
  rw [eulerDeriv_def, coordDeriv_apply] at h1
  simpa [nsmul_eq_mul, MvPolynomial.C_eq_natCast] using h1

private lemma isRelPrime_pderiv_definingPoly {K : Type*} [Field K] [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) :
    ∀ q : MvPolynomial (Fin 3) K, (∀ i : Fin 3, q ∣ pderiv i (definingPoly A)) → IsUnit q := by
  set f := definingPoly A; have heuler := euler_sum_definingPoly A
  have hd_ne : (A.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  intro q hq; by_contra hnu
  have hq0 : q ≠ 0 := fun h ↦ mul_ne_zero (MvPolynomial.C_ne_zero.mpr hd_ne)
    (definingPoly_ne_zero A) <| by
      rw [← heuler]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show pderiv i (definingPoly A) = 0 from zero_dvd_iff.mp (h ▸ hq i), mul_zero]
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0
  have hp_pderiv : ∀ i, p ∣ pderiv i f := fun i ↦ hp_dvd.trans (hq i)
  obtain ⟨r, hr⟩ : p ∣ f := ((Units.mk0 (A.card : K) hd_ne).isUnit.map C).dvd_mul_left.mp (by
    change p ∣ C (A.card : K) * f; rw [← heuler]
    exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hp_pderiv i) _)
  have hp_ndvd_r : ¬ (p ∣ r) := fun ⟨s, hs⟩ ↦ hp_irr.not_isUnit
    (squarefree_definingPoly A p ⟨s, by change f = _; rw [hr, hs]; ring⟩)
  have hp_all : ∀ i, pderiv i p = 0 := fun i ↦ by
    have hdp : p ∣ pderiv i p * r + p * pderiv i r := by
      have h := hp_pderiv i; rw [hr, MvPolynomial.pderiv_mul] at h; convert h using 1
    obtain ⟨s, hs⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr).dvd_or_dvd
      ((dvd_add_left (dvd_mul_right p _)).mp hdp)).resolve_right hp_ndvd_r
    by_contra hne
    have hlt := totalDegree_pderiv_lt hne; have hdeg := congrArg MvPolynomial.totalDegree hs
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp_irr.ne_zero (fun h ↦ hne (by simp [hs, h]))]
      at hdeg; omega
  have hpC := eq_C_of_forall_pderiv_eq_zero hp_all
  exact hp_irr.not_isUnit (hpC ▸ (Units.mk0 (p.coeff 0)
    fun h ↦ hp_irr.ne_zero (by rw [hpC, h, map_zero])).isUnit.map C)

private lemma exists_notMem_finset_proper_submodules {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (S : Finset (Submodule K V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W₀ S _ ih =>
    obtain ⟨v, hv⟩ := ih fun W hW ↦ hS W (Finset.mem_insert_of_mem hW)
    obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W₀ := by
      by_contra! hall; exact hS W₀ (Finset.mem_insert_self W₀ S) (eq_top_iff.mpr fun x _ ↦ hall x)
    have hbad : ∀ W ∈ insert W₀ S, Set.Subsingleton {t : K | v + t • w ∈ W} :=
      fun W hW t₁ ht₁ t₂ ht₂ ↦ by
        by_contra hne
        have hwW : w ∈ W := by
          have hd : (t₁ - t₂) • w ∈ W := by
            rw [sub_smul, show t₁ • w - t₂ • w = (v + t₁ • w) - (v + t₂ • w) by abel]
            exact W.sub_mem ht₁ ht₂
          simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using W.smul_mem (t₁ - t₂)⁻¹ hd
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · exact hw hwW
        · exact hv W hWS (by simpa using W.sub_mem ht₁ (W.smul_mem t₁ hwW))
    have hfin : (⋃ W ∈ insert W₀ S, {t : K | v + t • w ∈ W}).Finite :=
      (insert W₀ S).finite_toSet.biUnion fun W hW ↦ (hbad W hW).finite
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset hfin.toFinset
    exact ⟨v + t • w, fun W hW hmem ↦ ht (hfin.mem_toFinset.mpr (Set.mem_biUnion hW hmem))⟩

section DropLast
variable {K : Type*} [CommSemiring K]
private noncomputable def dropLastHom (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) K) 0)

private lemma dropLastHom_X_castSucc (n : ℕ) (i : Fin n) :
    dropLastHom (K := K) n (X i.castSucc) = X i := by simp [dropLastHom]

private lemma dropLastHom_X_last (n : ℕ) :
    dropLastHom (K := K) n (X (Fin.last n)) = 0 := by simp [dropLastHom]

private lemma dropLastHom_rename (n : ℕ) (q : MvPolynomial (Fin n) K) :
    dropLastHom (K := K) n (rename Fin.castSucc q) = q :=
  AlgHom.congr_fun (show (dropLastHom (K := K) n).comp (rename Fin.castSucc) = AlgHom.id K _ from
    MvPolynomial.algHom_ext fun i ↦ by simp [dropLastHom_X_castSucc]) q

private lemma dropLastHom_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsHomogeneous d) : (dropLastHom n p).IsHomogeneous d := by
  have h1 : ∀ i : Fin (n + 1),
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) K) X 0 i).IsHomogeneous 1 :=
    Fin.lastCases (by rw [Fin.snoc_last]; exact isHomogeneous_zero _ _ 1)
      fun i ↦ by rw [Fin.snoc_castSucc]; exact isHomogeneous_X K i
  simpa only [dropLastHom, one_mul] using hp.aeval _ h1

private lemma dropLastHom_homogeneousComponent (n d : ℕ) (p : MvPolynomial (Fin (n + 1)) K) :
    dropLastHom n (homogeneousComponent d p) = homogeneousComponent d (dropLastHom n p) := by
  conv_rhs => rw [← sum_homogeneousComponent (φ := p)]
  rw [map_sum, map_sum]
  have hterm : ∀ k, homogeneousComponent d (dropLastHom n (homogeneousComponent k p)) =
      if k = d then dropLastHom n (homogeneousComponent k p) else 0 := fun k ↦ by
    rw [homogeneousComponent_of_mem
      (dropLastHom_isHomogeneous (homogeneousComponent_isHomogeneous k p))]
    by_cases h : k = d <;> simp [h, Ne.symm]
  simp_rw [hterm]; by_cases hlt : d < p.totalDegree + 1
  · rw [Finset.sum_eq_single d (fun _ _ hkd ↦ by simp [hkd])
      (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]
    exact (Finset.sum_eq_zero fun k hk ↦ by
      simp [show k ≠ d by rw [Finset.mem_range] at hk; omega]).symm

private noncomputable def homogVec {σ : Type*} (d : ℕ) (v : Fin 3 → MvPolynomial σ K) :
    Fin 3 → MvPolynomial σ K := fun i ↦ homogeneousComponent d (v i)

private lemma sum_homogVec {σ : Type*} (v : Fin 3 → MvPolynomial σ K) :
    ∑ d ∈ Finset.range (Finset.univ.sup (fun i : Fin 3 ↦ (v i).totalDegree) + 1),
      homogVec d v = v := by
  funext i; rw [Finset.sum_apply]
  have hle := Finset.le_sup (f := fun j : Fin 3 ↦ (v j).totalDegree) (Finset.mem_univ i)
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hle 1))]
  · exact sum_homogeneousComponent (φ := v i)
  · exact fun d _ hd ↦ homogeneousComponent_eq_zero d (v i) (by rw [Finset.mem_range] at hd; omega)
end DropLast

private lemma X_last_dvd_sub_rename_dropLastHom {K : Type*} [CommRing K] (n : ℕ)
    (f : MvPolynomial (Fin (n + 1)) K) :
    X (Fin.last n) ∣ f - rename Fin.castSucc (dropLastHom n f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [dropLastHom]
  | add p q hp hq => convert dvd_add hp hq using 1; rw [map_add, map_add]; ring
  | mul_X p i hp =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [map_mul, dropLastHom_X_last, mul_zero, map_zero, sub_zero]; exact dvd_mul_left _ _
    · rw [map_mul, dropLastHom_X_castSucc, map_mul, rename_X, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private lemma dropLastHom_eq_zero_iff {K : Type*} [CommRing K] (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) K) : dropLastHom n p = 0 ↔ X (Fin.last n) ∣ p :=
  ⟨fun h0 ↦ by simpa [h0] using X_last_dvd_sub_rename_dropLastHom n p,
    fun ⟨q, hq⟩ ↦ by rw [hq, map_mul, dropLastHom_X_last, zero_mul]⟩

end PolyHelpers

/-! #### 2.2 Euler splitting of `logDerSubmodule A` -/
section EulerSplitting

/-- Every Jacobian syzygy `v ∈ jacobianSyzygySubmodule (definingPoly A)` defines a logarithmic
derivation `coordDeriv v ∈ logDerSubmodule A`. -/
theorem coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy {K : Type*} [Field K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} {v : Fin 3 → MvPolynomial (Fin 3) K}
    (hv : v ∈ MvPolynomial.jacobianSyzygySubmodule (definingPoly A)) :
    coordDeriv v ∈ logDerSubmodule A := by
  rw [mem_logDerSubmodule_iff_dvd_definingPoly, coordDeriv_apply,
    MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp hv]; exact dvd_zero _

private lemma euler_split_of_dvd {K : Type*} [Field K] [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty)
    {θ : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)}
    {q : MvPolynomial (Fin 3) K} (hq : θ (definingPoly A) = definingPoly A * q) :
    let p : MvPolynomial (Fin 3) K := C (A.card : K)⁻¹ * q
    let v : Fin 3 → MvPolynomial (Fin 3) K := fun i ↦ (θ - p • eulerDeriv K (Fin 3)) (X i)
    v ∈ MvPolynomial.jacobianSyzygySubmodule (definingPoly A) ∧
      θ = p • eulerDeriv K (Fin 3) + coordDeriv v := by
  have hd_ne : (A.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  intro p v; have hsub : coordDeriv v = θ - p • eulerDeriv K (Fin 3) := (deriv_eq_coordDeriv _).symm
  refine ⟨?_, by rw [hsub, add_sub_cancel]⟩
  rw [MvPolynomial.mem_jacobianSyzygySubmodule_iff, ← coordDeriv_apply, hsub, sub_apply, smul_apply,
    smul_eq_mul, eulerDeriv_of_isHomogeneous (isHomogeneous_definingPoly A), hq, nsmul_eq_mul,
    ← MvPolynomial.C_eq_natCast, show p * (C (A.card : K) * definingPoly A) =
      (C (A.card : K)⁻¹ * C (A.card : K)) * (definingPoly A * q) by dsimp only [p]; ring,
    ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul, sub_self]

/-- **Euler splitting**: over a field of characteristic zero, every logarithmic derivation of a
nonempty central arrangement in `K³` decomposes as a multiple of `eulerDeriv` plus a coordinate
derivation coming from `jacobianSyzygySubmodule (definingPoly A)`. -/
theorem exists_euler_add_jacobianSyzygy {K : Type*} [Field K] [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty)
    {θ : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)}
    (hθ : θ ∈ logDerSubmodule A) :
    ∃ (p : MvPolynomial (Fin 3) K) (v : Fin 3 → MvPolynomial (Fin 3) K),
      v ∈ MvPolynomial.jacobianSyzygySubmodule (definingPoly A) ∧
        θ = p • eulerDeriv K (Fin 3) + coordDeriv v :=
  let ⟨_, hq⟩ := mem_logDerSubmodule_iff_dvd_definingPoly.mp hθ; ⟨_, _, euler_split_of_dvd hA hq⟩

/-- **Homogeneous Euler splitting**: over a field of characteristic zero, every homogeneous
logarithmic derivation of degree `d` of a nonempty central arrangement in `K³` decomposes as a
multiple of `eulerDeriv` plus a coordinate derivation from a degree-`d` homogeneous syzygy in
`jacobianSyzygySubmodule (definingPoly A)`. -/
theorem exists_euler_add_jacobianSyzygy_homog {K : Type*} [Field K] [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty)
    {θ : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)} {d : ℕ}
    (hθ : θ ∈ logDerSubmodule A) (hhom : IsHomogeneousDeriv θ d) :
    ∃ (p : MvPolynomial (Fin 3) K) (v : Fin 3 → MvPolynomial (Fin 3) K),
      v ∈ MvPolynomial.jacobianSyzygySubmodule (definingPoly A) ∧
        (∀ i : Fin 3, (v i).IsHomogeneous d) ∧ θ = p • eulerDeriv K (Fin 3) + coordDeriv v := by
  obtain ⟨q, hq⟩ := mem_logDerSubmodule_iff_dvd_definingPoly.mp hθ
  have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr hA
  obtain ⟨hq_hom, hq_zero⟩ := isHomogeneous_of_mul_isHomogeneous (isHomogeneous_definingPoly A)
    (definingPoly_ne_zero A) (by
      rw [mul_comm, ← hq]
      exact isHomogeneousDeriv_apply_of_isHomogeneous hhom (isHomogeneous_definingPoly A))
  obtain ⟨hv_mem, hθ_eq⟩ := euler_split_of_dvd hA hq; let p := C (A.card : K)⁻¹ * q
  have hpE_hom : IsHomogeneousDeriv (p • eulerDeriv K (Fin 3)) d := by
    by_cases hd0 : d = 0
    · subst hd0; simp [p, hq_zero (by omega), isHomogeneousDeriv_zero]
    · have hp_hom : p.IsHomogeneous (d - 1) := by
        simpa [p, show d + (A.card - 1) - A.card = d - 1 by omega] using hq_hom.C_mul (A.card : K)⁻¹
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using
        isHomogeneousDeriv_smul hp_hom (isHomogeneousDeriv_eulerDeriv (K := K) (σ := Fin 3))
  exact ⟨p, _, hv_mem,
    fun i ↦ (isHomogeneousDeriv_iff.mp hhom i).sub (isHomogeneousDeriv_iff.mp hpE_hom i), hθ_eq⟩

end EulerSplitting

/-! #### 2.3 Direction 1: `IsFreeCoord A → IsIrrelevantSaturated (jacobianIdeal f)` -/

section FreeToSaturated
variable {K : Type*} [Field K]
open Submodule (span span_le subset_span mem_span_range_iff_exists_fun)
private abbrev S3 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

private lemma swap_euler_in_saito_basis [CharZero K] {A : Finset (ℙ K (Dual K (Fin 3 → K)))}
    (hA : A.Nonempty) {θ : Fin 3 → Derivation K (S3 K) (S3 K)} {d : Fin 3 → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (definingPoly A)) :
    ∃ e : Fin 3 ≃ Fin 3,
      span (S3 K) (Set.range ![eulerDeriv K (Fin 3), θ (e 1), θ (e 2)]) = logDerSubmodule A := by
  classical
  have hspan := span_eq_logDerSubmodule_of_associated_det (fun j ↦ (hθd j).1) hdet
  obtain ⟨p, hp⟩ := (mem_span_range_iff_exists_fun (S3 K)).mp
    (hspan.symm ▸ eulerDeriv_mem_logDerSubmodule A)
  have hp1 := congrArg (homogComponentDeriv 1) hp
  rw [homogComponentDeriv_of_isHomogeneousDeriv isHomogeneousDeriv_eulerDeriv,
    homogComponentDeriv_sum] at hp1
  let r : Fin 3 → S3 K := fun j ↦ if d j ≤ 1 then homogeneousComponent (1 - d j) (p j) else 0
  have heuler_eq : ∑ j : Fin 3, r j • θ j = eulerDeriv K (Fin 3) := by
    rw [← hp1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [homogComponentDeriv_smul_of_isHomogeneousDeriv 1 (p j) (hθd j).2]
    by_cases hle : d j ≤ 1 <;> simp [r, hle]
  have hd0_ann : ∀ j, d j = 0 → θ j (definingPoly A) = 0 := fun j hdj ↦ by
    obtain ⟨q, hq⟩ := mem_logDerSubmodule_iff_dvd_definingPoly.mp (hθd j).1
    have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hq0 : q = 0 := (isHomogeneous_of_mul_isHomogeneous (isHomogeneous_definingPoly A)
      (definingPoly_ne_zero A) (by
        rw [mul_comm, ← hq]
        exact isHomogeneousDeriv_apply_of_isHomogeneous (hdj ▸ (hθd j).2)
          (isHomogeneous_definingPoly A))).2 (by omega)
    simp [hq, hq0]
  have hex_j0 : ∃ j₀ : Fin 3, d j₀ = 1 ∧ MvPolynomial.eval (0 : Fin 3 → K) (p j₀) ≠ 0 := by
    by_contra! hall
    have hzero : eulerDeriv K (Fin 3) (definingPoly A) = 0 := by
      rw [← heuler_eq, deriv_sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul]; by_cases hle : d j ≤ 1
      · by_cases h1 : d j = 1
        · have h0 : (p j).coeff 0 = 0 := by
            simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hall j h1
          simp [r, h1, MvPolynomial.homogeneousComponent_zero, h0]
        · rw [hd0_ann j (by omega), mul_zero]
      · simp [r, hle]
    rw [eulerDeriv_of_isHomogeneous (isHomogeneous_definingPoly A), nsmul_eq_mul,
      ← MvPolynomial.C_eq_natCast] at hzero
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr hA).ne')) (definingPoly_ne_zero A) hzero
  obtain ⟨j₀, hdj₀, hpj₀⟩ := hex_j0
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 j₀; have he0 : e 0 = j₀ := Equiv.swap_apply_left 0 j₀
  refine ⟨e, le_antisymm (span_le.mpr (by
    rintro _ ⟨k, rfl⟩; fin_cases k <;>
      [exact eulerDeriv_mem_logDerSubmodule A; exact (hθd (e 1)).1; exact (hθd (e 2)).1])) ?_⟩
  rw [← hspan, span_le]; rintro _ ⟨j, rfl⟩
  rcases eq_or_ne j j₀ with rfl | hj
  · let c₀ : K := MvPolynomial.eval (0 : Fin 3 → K) (p j)
    have hrj₀ : r j = C c₀ := by
      simp [r, hdj₀, c₀, MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_zero,
        MvPolynomial.constantCoeff_eq]
    have hsum_e : ∑ k : Fin 3, r (e k) • θ (e k) = eulerDeriv K (Fin 3) :=
      (Fintype.sum_equiv e _ (fun k ↦ r k • θ k) fun _ ↦ rfl).trans heuler_eq
    rw [Fin.sum_univ_three, he0, hrj₀] at hsum_e
    have hθj₀ : θ j = (C c₀⁻¹ : S3 K) •
        (eulerDeriv K (Fin 3) - r (e 1) • θ (e 1) - r (e 2) • θ (e 2)) := by
      have h1 : (C c₀ : S3 K) • θ j =
          eulerDeriv K (Fin 3) - r (e 1) • θ (e 1) - r (e 2) • θ (e 2) := by
        rw [← hsum_e]; abel
      rw [← h1, smul_smul, ← map_mul, inv_mul_cancel₀ hpj₀, map_one, one_smul]
    rw [hθj₀]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (subset_span ⟨0, rfl⟩) (Submodule.smul_mem _ _ (subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (subset_span ⟨2, rfl⟩)))
  · have hne0 : e.symm j ≠ 0 := fun h ↦ hj (by rw [← he0, ← h, e.apply_symm_apply])
    rcases (by have := (e.symm j).isLt; omega : e.symm j = 1 ∨ e.symm j = 2) with h1 | h2
    · exact subset_span ⟨1, by simp [show e 1 = j by rw [← h1, e.apply_symm_apply]]⟩
    · exact subset_span ⟨2, by simp [show e 2 = j by rw [← h2, e.apply_symm_apply]]⟩

private lemma exists_homog_syzygy_basis_of_isFreeCoord [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) (hfree : IsFreeCoord A) :
    ∃ (ψ : Fin 2 → Fin 3 → S3 K) (deg : Fin 2 → ℕ),
      (∀ j, ψ j ∈ MvPolynomial.jacobianSyzygySubmodule (definingPoly A)) ∧
      (∀ j i, (ψ j i).IsHomogeneous (deg j)) ∧
      span (S3 K) (Set.range ψ) = MvPolynomial.jacobianSyzygySubmodule (definingPoly A) ∧
      LinearIndependent (S3 K) ψ ∧
      Associated (saitoMatrix ![eulerDeriv K (Fin 3), coordDeriv (ψ 0), coordDeriv (ψ 1)]).det
        (definingPoly A) ∧ 1 + deg 0 + deg 1 = A.card ∧ coordExponents A = {1, deg 0, deg 1} := by
  classical
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def A).mp hfree
  obtain ⟨e, hspan_swap⟩ := swap_euler_in_saito_basis hA hθd hdet
  obtain ⟨_, v₁, hv₁_mem, hv₁_hom, hθ₁⟩ :=
    exists_euler_add_jacobianSyzygy_homog hA (hθd (e 1)).1 (hθd (e 1)).2
  obtain ⟨_, v₂, hv₂_mem, hv₂_hom, hθ₂⟩ :=
    exists_euler_add_jacobianSyzygy_homog hA (hθd (e 2)).1 (hθd (e 2)).2
  let ψ : Fin 2 → Fin 3 → S3 K := ![v₁, v₂]; let deg : Fin 2 → ℕ := ![d (e 1), d (e 2)]
  let η : Fin 3 → Derivation K (S3 K) (S3 K) :=
    ![eulerDeriv K (Fin 3), coordDeriv (ψ 0), coordDeriv (ψ 1)]
  let dη : Fin 3 → ℕ := ![1, deg 0, deg 1]
  have hη_mem : ∀ k, η k ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (η k) (dη k) := fun k ↦ by
    fin_cases k
    · exact ⟨eulerDeriv_mem_logDerSubmodule A, isHomogeneousDeriv_eulerDeriv⟩
    · exact ⟨coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy hv₁_mem,
        isHomogeneousDeriv_iff.mpr fun i ↦ by simpa [η, ψ, dη, deg] using hv₁_hom i⟩
    · exact ⟨coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy hv₂_mem,
        isHomogeneousDeriv_iff.mpr fun i ↦ by simpa [η, ψ, dη, deg] using hv₂_hom i⟩
  have hspan_η : span (S3 K) (Set.range η) = logDerSubmodule A := by
    refine le_antisymm (span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (hη_mem k).1)) ?_
    rw [← hspan_swap, span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
    · exact subset_span ⟨0, rfl⟩
    · change θ (e 1) ∈ _; rw [hθ₁]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (subset_span ⟨0, rfl⟩))
        (subset_span ⟨1, rfl⟩)
    · change θ (e 2) ∈ _; rw [hθ₂]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (subset_span ⟨0, rfl⟩))
        (subset_span ⟨2, rfl⟩)
  have hdet_η := associated_det_saitoMatrix_of_span hspan_η
  have hli_η := ((saito_criterion fun k ↦ (hη_mem k).1).mpr hdet_η).2
  have hsum_deg : 1 + deg 0 + deg 1 = A.card := by
    simpa [dη, Fin.sum_univ_three] using ((associated_det_saitoMatrix_iff_of_homogeneous
      (fun k ↦ (hη_mem k).1) (fun k ↦ (hη_mem k).2)).mp hdet_η).2
  have hexp : coordExponents A = {1, deg 0, deg 1} := by
    rw [coordExponents_eq_of_saito hη_mem hdet_η,
      show (Finset.univ : Finset (Fin 3)).val = {(0 : Fin 3), 1, 2} by decide]; simp [dη]
  have hspan_ψ : span (S3 K) (Set.range ψ) =
      MvPolynomial.jacobianSyzygySubmodule (definingPoly A) := by
    refine le_antisymm (span_le.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j <;> assumption))
      fun v hv ↦ ?_
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (S3 K)).mp
      (hspan_η.symm ▸ coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy hv)
    have hc0 : c 0 = 0 := by
      have happ := congrArg (fun D ↦ D (definingPoly A)) hc
      have hη1 : η 1 (definingPoly A) = 0 := by
        simpa [η, ψ, coordDeriv_apply] using MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp hv₁_mem
      have hη2 : η 2 (definingPoly A) = 0 := by
        simpa [η, ψ, coordDeriv_apply] using MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp hv₂_mem
      rw [deriv_sum_apply, Fin.sum_univ_three, smul_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hη1, hη2, mul_zero, mul_zero, add_zero, add_zero,
        coordDeriv_apply, MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp hv] at happ
      change c 0 * eulerDeriv K (Fin 3) (definingPoly A) = 0 at happ
      rw [eulerDeriv_of_isHomogeneous (isHomogeneous_definingPoly A), nsmul_eq_mul,
        ← MvPolynomial.C_eq_natCast] at happ
      exact (mul_eq_zero.mp happ).resolve_right (mul_ne_zero
        (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'))
        (definingPoly_ne_zero A))
    rw [mem_span_range_iff_exists_fun]; refine ⟨![c 1, c 2], funext fun i ↦ ?_⟩
    have hi := congrArg (fun D ↦ D (X i)) hc; rw [deriv_sum_apply, Fin.sum_univ_three, hc0] at hi
    simpa [η, ψ, Fin.sum_univ_two, smul_eq_mul] using hi
  have hli_ψ : LinearIndependent (S3 K) ψ := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hη0 : ∑ k : Fin 3, (![0, c 0, c 1] k) • η k = 0 := deriv_ext_X fun i ↦ by
      have hi := congrFun hc i; rw [deriv_sum_apply, Fin.sum_univ_three]
      simpa [η, Fin.sum_univ_two, smul_eq_mul] using hi
    have h0 := Fintype.linearIndependent_iff.mp hli_η ![0, c 0, c 1] hη0
    fin_cases j <;> [simpa using h0 1; simpa using h0 2]
  exact ⟨ψ, deg, fun j ↦ by fin_cases j <;> assumption,
    fun j i ↦ by fin_cases j <;> [exact hv₁_hom i; exact hv₂_hom i],
    hspan_ψ, hli_ψ, hdet_η, hsum_deg, hexp⟩

private lemma prime_X_fin3 (i : Fin 3) : Prime (X i : S3 K) := by
  simpa [linearPoly_proj] using prime_linearPoly (proj3_ne_zero' K i)

private lemma not_X_dvd_X_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ¬ ((X i : S3 K) ∣ X j) := fun ⟨_, hq⟩ ↦ by
  have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : K))) hq
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hev

private lemma koszul_syzygy_fin3 {α β γ : S3 K} (h : X 2 * α - X 1 * β + X 0 * γ = 0) :
    ∃ p q r : S3 K, α = X 0 * p + X 1 * q ∧ β = X 0 * r + X 2 * q ∧ γ = X 1 * r - X 2 * p := by
  let π : S3 K →ₐ[K] S3 K :=
    (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)).comp (dropLastHom 2)
  have hπ0 : π (X 0) = X 0 := by
    change MvPolynomial.rename Fin.castSucc (dropLastHom 2 (X (0 : Fin 2).castSucc)) = X 0
    rw [dropLastHom_X_castSucc, MvPolynomial.rename_X]; rfl
  have hπ1 : π (X 1) = X 1 := by
    change MvPolynomial.rename Fin.castSucc (dropLastHom 2 (X (1 : Fin 2).castSucc)) = X 1
    rw [dropLastHom_X_castSucc, MvPolynomial.rename_X]; rfl
  have hπ2 : π (X 2) = 0 := by
    change MvPolynomial.rename Fin.castSucc (dropLastHom 2 (X (Fin.last 2))) = 0
    rw [dropLastHom_X_last, map_zero]
  have hπh := congrArg π h
  rw [map_add, map_sub, map_mul, map_mul, map_mul, map_zero, hπ0, hπ1, hπ2, zero_mul, zero_sub]
    at hπh
  have h10 : X 1 * π β = X 0 * π γ := by linear_combination -hπh
  obtain ⟨r, hr⟩ := ((prime_X_fin3 0).dvd_or_dvd ⟨π γ, h10⟩).resolve_left
    (not_X_dvd_X_of_ne (by decide : (0 : Fin 3) ≠ 1))
  have hπγ : π γ = X 1 * r := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) <| by rw [← h10, hr]; ring
  obtain ⟨q, hq⟩ := X_last_dvd_sub_rename_dropLastHom 2 β
  obtain ⟨p', hp'⟩ := X_last_dvd_sub_rename_dropLastHom 2 γ
  have hβ : β = X 0 * r + X 2 * q := by change β - π β = X 2 * q at hq; linear_combination hq + hr
  have hγ : γ = X 1 * r - X 2 * (-p') := by
    change γ - π γ = X 2 * p' at hp'; linear_combination hp' + hπγ
  exact ⟨-p', q, r, mul_left_cancel₀ (MvPolynomial.X_ne_zero 2) <| by
    linear_combination h + X 1 * hβ - X 0 * hγ, hβ, hγ⟩

private lemma dvd_of_forall_dvd_mul_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {Δ : Fin 3 → R}
    (hrel : ∀ q : R, (∀ k : Fin 3, q ∣ Δ k) → IsUnit q) {d x : R}
    (hd : ∀ l : Fin 3, d ∣ Δ l * x) : d ∣ x := by
  induction d using WfDvdMonoid.induction_on_irreducible generalizing x with
  | zero =>
    obtain ⟨l, hl⟩ : ∃ l, Δ l ≠ 0 := by
      by_contra! h; exact not_isUnit_zero (hrel 0 fun k ↦ by rw [h k])
    rw [(mul_eq_zero.mp (zero_dvd_iff.mp (hd l))).resolve_left hl]
  | unit _ hu => exact hu.dvd
  | mul d' p _ hp ih =>
    obtain ⟨l₀, hl₀⟩ : ∃ l, ¬ (p ∣ Δ l) := by by_contra! h; exact hp.not_isUnit (hrel p h)
    obtain ⟨x', rfl⟩ : p ∣ x := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd
      ((dvd_mul_right p d').trans (hd l₀))).resolve_left hl₀
    exact mul_dvd_mul_left p (ih fun l ↦ let ⟨q, hq⟩ := hd l;
      ⟨q, mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩)

private lemma isIrrelevantSaturated_of_isFreeCoord [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) (hfree : IsFreeCoord A) :
    MvPolynomial.IsIrrelevantSaturated (MvPolynomial.jacobianIdeal (definingPoly A)) := by
  set f := definingPoly A; let Xv : Fin 3 → S3 K := X
  obtain ⟨ψ, _, hψ_mem, _, _, _, ⟨u, hu⟩, _, _⟩ := exists_homog_syzygy_basis_of_isFreeCoord hA hfree
  let M : (Fin 2 → S3 K) →ₗ[S3 K] (Fin 3 → S3 K) :=
    ⟨⟨fun q i ↦ ψ 0 i * q 0 + ψ 1 i * q 1, fun _ _ ↦ funext fun _ ↦ by dsimp; ring⟩,
      fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
  let Δ : Fin 3 → S3 K := fun
    | 0 => ψ 0 1 * ψ 1 2 - ψ 1 1 * ψ 0 2 | 1 => -(ψ 0 0 * ψ 1 2 - ψ 1 0 * ψ 0 2)
    | 2 => ψ 0 0 * ψ 1 1 - ψ 1 0 * ψ 0 1
  have hsum_X_minor : ∑ k : Fin 3, Δ k * X k * (u : S3 K) = f := by
    rw [← Finset.sum_mul, show ∑ k : Fin 3, Δ k * X k = (saitoMatrix ![eulerDeriv K (Fin 3),
      coordDeriv (ψ 0), coordDeriv (ψ 1)]).det by
      rw [Fin.sum_univ_three, Matrix.det_fin_three]; simp only [Δ, saitoMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, eulerDeriv_X, coordDeriv_X]; ring, hu]
  have hker : ∀ j : Fin 2, ψ j 0 * pderiv 0 f + ψ j 1 * pderiv 1 f + ψ j 2 * pderiv 2 f = 0 :=
    fun j ↦ by simpa [Fin.sum_univ_three] using
      MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp (hψ_mem j)
  have hrel_ik : ∀ i k : Fin 3, pderiv i f * Δ k = pderiv k f * Δ i := fun
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => by dsimp only [Δ]; linear_combination -ψ 1 2 * hker 0 + ψ 0 2 * hker 1
    | 0, 2 => by dsimp only [Δ]; linear_combination ψ 1 1 * hker 0 - ψ 0 1 * hker 1
    | 1, 0 => by dsimp only [Δ]; linear_combination ψ 1 2 * hker 0 - ψ 0 2 * hker 1
    | 1, 2 => by dsimp only [Δ]; linear_combination -ψ 1 0 * hker 0 + ψ 0 0 * hker 1
    | 2, 0 => by dsimp only [Δ]; linear_combination -ψ 1 1 * hker 0 + ψ 0 1 * hker 1
    | 2, 1 => by dsimp only [Δ]; linear_combination ψ 1 0 * hker 0 - ψ 0 0 * hker 1
  let w : (S3 K)ˣ := (Units.mk0 (A.card : K)
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne')).map C.toMonoidHom * u
  have hpderiv_eq : ∀ i, pderiv i f = (w : S3 K) * Δ i := fun i ↦
    mul_right_cancel₀ (definingPoly_ne_zero A) <| by
      have hmul_u := congrArg (· * (u : S3 K)) (show pderiv i f * ∑ k : Fin 3, Δ k * X k =
          (∑ k : Fin 3, X k * pderiv k f) * Δ i by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by linear_combination X k * hrel_ik i k)
      rw [mul_assoc, Finset.sum_mul, hsum_X_minor, euler_sum_definingPoly A] at hmul_u
      rw [hmul_u]; change _ = (C (A.card : K) * (u : S3 K) * _) * _; ring
  have hrel_M : ∀ q : S3 K, (∀ k : Fin 3, q ∣ Δ k) → IsUnit q := fun q hq ↦
    isRelPrime_pderiv_definingPoly hA q fun k ↦ hpderiv_eq k ▸ dvd_mul_of_dvd_right (hq k) _
  obtain ⟨k₀, hk₀⟩ : ∃ k, Δ k ≠ 0 := by
    by_contra! h; exact not_isUnit_zero (hrel_M 0 fun k ↦ by rw [h k])
  let L : (Fin 3 → S3 K) →ₗ[S3 K] S3 K := ⟨⟨fun v ↦ ∑ i : Fin 3, v i * Δ i,
    fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]⟩,
    fun _ _ ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]⟩
  have hJ_eq : MvPolynomial.jacobianIdeal f = LinearMap.range L := by
    rw [show LinearMap.range L = Ideal.span (Set.range Δ) by
      ext x; rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      simp [L, smul_eq_mul]]
    refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ by
      rw [hpderiv_eq i]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
        rw [← hi]; have hmem : (w : S3 K) * Δ i ∈ MvPolynomial.jacobianIdeal f := by
          rw [← hpderiv_eq i]; exact RingTheory.derivation_mem_jacobianIdeal _ f i
        simpa [← mul_assoc] using Ideal.mul_mem_left _ ((w⁻¹ : (S3 K)ˣ) : S3 K) hmem)
  have hcomp0 : ∀ q : Fin 2 → S3 K, L (M q) = 0 := fun q ↦ by
    change ∑ i : Fin 3, (ψ 0 i * q 0 + ψ 1 i * q 1) * Δ i = 0
    rw [Fin.sum_univ_three]; dsimp only [Δ]; ring
  have hinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]; intro q hq
    have hm : ∀ i : Fin 3, ψ 0 i * q 0 + ψ 1 i * q 1 = 0 := fun i ↦ congrFun hq i
    have hmul : ∀ k : Fin 3, ∀ j : Fin 2, Δ k * q j = 0 := fun
      | 0, 0 => by dsimp only [Δ]; linear_combination ψ 1 2 * hm 1 - ψ 1 1 * hm 2
      | 0, 1 => by dsimp only [Δ]; linear_combination -ψ 0 2 * hm 1 + ψ 0 1 * hm 2
      | 1, 0 => by dsimp only [Δ]; linear_combination -ψ 1 2 * hm 0 + ψ 1 0 * hm 2
      | 1, 1 => by dsimp only [Δ]; linear_combination ψ 0 2 * hm 0 - ψ 0 0 * hm 2
      | 2, 0 => by dsimp only [Δ]; linear_combination ψ 1 1 * hm 0 - ψ 1 0 * hm 1
      | 2, 1 => by dsimp only [Δ]; linear_combination -ψ 0 1 * hm 0 + ψ 0 0 * hm 1
    funext j; exact (mul_eq_zero.mp (hmul k₀ j)).resolve_left hk₀
  have hexact : ∀ v : Fin 3 → S3 K, L v = 0 → ∃ q : Fin 2 → S3 K, M q = v := fun v hv ↦ by
    have hv' : v 0 * Δ 0 + v 1 * Δ 1 + v 2 * Δ 2 = 0 := by simpa [L, Fin.sum_univ_three] using hv
    let c : Fin 3 → Fin 2 → S3 K := fun
      | 0, 0 => v 1 * ψ 1 2 - v 2 * ψ 1 1 | 0, 1 => -(v 1 * ψ 0 2 - v 2 * ψ 0 1)
      | 1, 0 => -(v 0 * ψ 1 2 - v 2 * ψ 1 0) | 1, 1 => v 0 * ψ 0 2 - v 2 * ψ 0 0
      | 2, 0 => v 0 * ψ 1 1 - v 1 * ψ 1 0 | 2, 1 => -(v 0 * ψ 0 1 - v 1 * ψ 0 0)
    have hcram : ∀ k i : Fin 3, M (c k) i = Δ k * v i := fun
      | 0, 0 | 1, 1 | 2, 2 => by dsimp only [M, c, Δ, LinearMap.coe_mk, AddHom.coe_mk] at hv' ⊢
                                 linear_combination -hv'
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => by
          dsimp only [M, c, Δ, LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hcross : ∀ l : Fin 3, ∀ j : Fin 2, Δ l * c k₀ j = Δ k₀ * c l j := fun l j ↦
      congrFun (hinj (show M (Δ l • c k₀) = M (Δ k₀ • c l) by
        rw [map_smul, map_smul]; funext i; simp only [Pi.smul_apply, smul_eq_mul, hcram]; ring)) j
    choose q hq using fun j : Fin 2 ↦
      dvd_of_forall_dvd_mul_of_isRelPrime hrel_M fun l ↦ ⟨c l j, hcross l j⟩
    refine ⟨q, funext fun i ↦ mul_left_cancel₀ hk₀ ?_⟩
    have hi := hcram k₀ i; change ψ 0 i * c k₀ 0 + ψ 1 i * c k₀ 1 = Δ k₀ * v i at hi
    rw [hq 0, hq 1] at hi; change Δ k₀ * (ψ 0 i * q 0 + ψ 1 i * q 1) = Δ k₀ * v i
    linear_combination hi
  rw [hJ_eq, MvPolynomial.isIrrelevantSaturated_iff_forall_X_mul]; intro g hg
  choose uvec huvec using hg
  have hker : ∀ a b : Fin 3, L (Xv b • uvec a - Xv a • uvec b) = 0 := fun a b ↦ by
    rw [map_sub, map_smul, map_smul, huvec a, huvec b, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨a₂, ha₂⟩ := hexact _ (hker 0 1); obtain ⟨a₁, ha₁⟩ := hexact _ (hker 0 2)
  obtain ⟨a₀, ha₀⟩ := hexact _ (hker 1 2)
  have ha_rel : Xv 2 • a₂ - Xv 1 • a₁ + Xv 0 • a₀ = 0 := hinj <| by
    rw [map_zero, map_add, map_sub, map_smul, map_smul, map_smul, ha₂, ha₁, ha₀]
    funext k; simp [smul_eq_mul]; ring
  choose pvec qvec rvec hkosz_spec using fun j : Fin 2 ↦
    koszul_syzygy_fin3 (by have hj := congrFun ha_rel j; simpa [Xv, smul_eq_mul] using hj)
  have hshift : Xv 1 • (uvec 0 - M qvec) = Xv 0 • (uvec 1 + M pvec) := by
    rw [show a₂ = Xv 0 • pvec + Xv 1 • qvec from funext fun j ↦ (hkosz_spec j).1, map_add,
      map_smul, map_smul] at ha₂; funext k; have hk := congrFun ha₂ k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linear_combination -hk
  choose tvec htvec using fun k : Fin 3 ↦
    ((prime_X_fin3 0).dvd_or_dvd ⟨(uvec 1 + M pvec) k, by
      simpa [Xv, Pi.smul_apply, smul_eq_mul] using congrFun hshift k⟩).resolve_left
      (not_X_dvd_X_of_ne (by decide : (0 : Fin 3) ≠ 1))
  refine ⟨tvec, mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) ?_⟩
  rw [← smul_eq_mul (X 0), ← map_smul, show Xv 0 • tvec = uvec 0 - M qvec from
    funext fun k ↦ (htvec k).symm, map_sub, huvec 0, hcomp0 qvec, sub_zero]

end FreeToSaturated

/-! #### 2.4 Direction 2: `IsIrrelevantSaturated (jacobianIdeal f) → IsFreeCoord A` -/
section SaturatedToFree
variable {K : Type*} [Field K]
open Submodule (span span_le subset_span mem_span_range_iff_exists_fun)
open MvPolynomial (homogeneousComponent_of_mem homogeneousComponent_isHomogeneous
  isHomogeneous_zero isHomogeneous_X totalDegree_X X_ne_zero rename)
private abbrev Sn (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K

private lemma map_jacobianIdeal_coordAlgEquiv (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (f : S3 K) :
    (MvPolynomial.jacobianIdeal f).map (coordAlgEquiv e).toRingHom =
      MvPolynomial.jacobianIdeal (coordAlgEquiv e f) := by
  have hle : ∀ (e' : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (g : S3 K),
      MvPolynomial.jacobianIdeal (coordAlgEquiv e' g) ≤
        (MvPolynomial.jacobianIdeal g).map (coordAlgEquiv e').toRingHom := fun e' g ↦ by
    refine RingTheory.jacobianIdeal_le_iff.mpr fun j ↦ ?_
    let D := transportDeriv e'.symm (pderiv (R := K) j)
    rw [show pderiv j (coordAlgEquiv e' g) = coordAlgEquiv e' (D g) by
        simp [D, transportDeriv_apply, ← coordAlgEquiv_symm],
      deriv_eq_coordDeriv D, coordDeriv_apply, map_sum]
    exact Ideal.sum_mem _ fun i _ ↦ by
      rw [map_mul]; exact Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem _ (RingTheory.derivation_mem_jacobianIdeal _ g i))
  refine le_antisymm ?_ (hle e f); rw [Ideal.map_le_iff_le_comap]; intro p hp
  have hmem := hle e.symm (coordAlgEquiv e f)
  rw [← coordAlgEquiv_symm, AlgEquiv.symm_apply_apply] at hmem
  have h2 := Ideal.mem_map_of_mem (coordAlgEquiv e).toRingHom (hmem hp)
  rwa [Ideal.map_map, show (coordAlgEquiv e).toRingHom.comp (coordAlgEquiv e).symm.toRingHom =
    RingHom.id _ from RingHom.ext fun x ↦ (coordAlgEquiv e).apply_symm_apply x, Ideal.map_id] at h2

private lemma jacobianIdeal_of_associated {f g : S3 K} (h : Associated f g) :
    MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g := by
  obtain ⟨u, rfl⟩ := h
  have hc : (u : S3 K) = C ((u : S3 K).coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
  let c : Kˣ := Units.mk0 ((u : S3 K).coeff 0) fun h0 ↦ u.ne_zero (by rw [hc, h0, map_zero])
  refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ by
    have hmem : C (c : K) * pderiv i f ∈ MvPolynomial.jacobianIdeal (f * (u : S3 K)) := by
      rw [← MvPolynomial.pderiv_C_mul, show C (c : K) = (u : S3 K) from hc.symm, mul_comm]
      exact RingTheory.derivation_mem_jacobianIdeal (pderiv (R := K)) ((u : S3 K) * f) i
    simpa [← mul_assoc, ← map_mul] using Ideal.mul_mem_left _ (C ((c⁻¹ : Kˣ) : K)) hmem)
    (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ by
      rw [mul_comm, hc, MvPolynomial.pderiv_C_mul]
      exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal (pderiv (R := K)) f i))

private lemma exists_regular_linearPoly [CharZero K] {A : Finset (ℙ K (Dual K (Fin 3 → K)))}
    (hsat : MvPolynomial.IsIrrelevantSaturated (MvPolynomial.jacobianIdeal (definingPoly A))) :
    ∃ α : Dual K (Fin 3 → K), α ≠ 0 ∧ ∀ g : S3 K,
      linearPoly α * g ∈ MvPolynomial.jacobianIdeal (definingPoly A) →
        g ∈ MvPolynomial.jacobianIdeal (definingPoly A) := by
  classical
  set J := MvPolynomial.jacobianIdeal (definingPoly A)
  have : Module.Finite (S3 K) (S3 K ⧸ J) :=
    Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
  have hfin : (associatedPrimes (S3 K) (S3 K ⧸ J)).Finite := associatedPrimes.finite _ _
  have hnot_le : ∀ p ∈ associatedPrimes (S3 K) (S3 K ⧸ J),
      ¬ (MvPolynomial.idealOfVars (Fin 3) K ≤ p) := fun p hp hle ↦ by
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hprime, x, rfl⟩ := hp; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hg : g ∈ J := (MvPolynomial.isIrrelevantSaturated_iff_forall_X_mul J).mp hsat g fun i ↦ by
      have hmem := hle (Ideal.subset_span ⟨i, rfl⟩)
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by
        rwa [map_mul, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def])
    exact hprime.ne_top (by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hg])
  let linMap : Dual K (Fin 3 → K) →ₗ[K] S3 K :=
    { toFun := linearPoly, map_add' := linearPoly_add
      map_smul' := fun c α ↦ by rw [linearPoly_smul, Algebra.smul_def]; rfl }
  let subOf (p : Ideal (S3 K)) : Submodule K (Dual K (Fin 3 → K)) :=
    (p.restrictScalars K).comap linMap
  let bad : Finset (Submodule K (Dual K (Fin 3 → K))) := insert ⊥ (hfin.toFinset.image subOf)
  have hbad_ne : ∀ W ∈ bad, W ≠ ⊤ := fun W hW ↦ by
    rcases Finset.mem_insert.mp hW with rfl | hWimg
    · exact fun hbot ↦ proj3_ne_zero' K 0 ((Submodule.mem_bot K).mp
        (show (LinearMap.proj (R := K) (0 : Fin 3) : Dual K (Fin 3 → K)) ∈ (⊥ : Submodule _ _) from
          hbot.symm ▸ Submodule.mem_top))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hWimg; intro htop
      refine hnot_le p (hfin.mem_toFinset.mp hp) (by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
        simpa [subOf, linMap] using (htop.symm ▸ Submodule.mem_top :
          (LinearMap.proj (R := K) i : Dual K (Fin 3 → K)) ∈ subOf p))
  obtain ⟨α, hα⟩ := exists_notMem_finset_proper_submodules bad hbad_ne
  refine ⟨α, fun h0 ↦ hα ⊥ (Finset.mem_insert_self _ _) (by rw [h0]; exact Submodule.zero_mem _),
    fun g hg ↦ ?_⟩
  have hnot_mem : linearPoly α ∉ ⋃ p ∈ associatedPrimes (S3 K) (S3 K ⧸ J), (p : Set (S3 K)) := by
    simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
    exact fun p hp hmem ↦ hα (subOf p) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨p, hfin.mem_toFinset.mpr hp, rfl⟩)) hmem
  rw [biUnion_associatedPrimes_eq_zero_divisors (S3 K) (S3 K ⧸ J)] at hnot_mem; by_contra hg_not
  exact hnot_mem ⟨Ideal.Quotient.mk J g, mt Ideal.Quotient.eq_zero_iff_mem.mp hg_not, by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hg⟩

private lemma graded_nakayama_li {n r : ℕ} {b : Fin r → Fin 3 → Sn K (n + 1)}
    {b' : Fin r → Fin 3 → Sn K n} (hb_map : ∀ j, dropLastHom n ∘ b j = b' j)
    (hb'_li : LinearIndependent (Sn K n) b') : LinearIndependent (Sn K (n + 1)) b := by
  have hdrop : ∀ c : Fin r → Sn K (n + 1), (∑ k : Fin r, c k • b k = 0) →
      ∀ k, X (Fin.last n) ∣ c k := fun c hc k ↦ by
    have hc' : ∑ j : Fin r, dropLastHom n (c j) • b' j = 0 := funext fun i ↦ by
      have hi := congrArg (dropLastHom n) (congrFun hc i)
      rw [Finset.sum_apply, Pi.zero_apply, map_sum, map_zero] at hi
      rw [Finset.sum_apply, Pi.zero_apply]
      simpa [Pi.smul_apply, smul_eq_mul, map_mul,
        show ∀ j, dropLastHom n (b j i) = b' j i from fun j ↦ congrFun (hb_map j) i] using hi
    exact (dropLastHom_eq_zero_iff n (c k)).mp
      (Fintype.linearIndependent_iff.mp hb'_li (fun j ↦ dropLastHom n (c j)) hc' k)
  have hdeg_ind : ∀ N : ℕ, ∀ c : Fin r → Sn K (n + 1),
      (∀ j, (c j).totalDegree ≤ N) → (∑ j : Fin r, c j • b j = 0) → ∀ j, c j = 0 := by
    intro N; induction N with
    | zero =>
      intro c hc_deg hc_sum j; obtain ⟨q, hq⟩ := hdrop c hc_sum j; by_contra hcj
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain (X_ne_zero _) (fun h ↦ hcj (by simp [hq, h])),
        totalDegree_X] at htd; have := hc_deg j; omega
    | succ N ih =>
      intro c hc_deg hc_sum; choose c' hc' using hdrop c hc_sum
      have hc'_sum : ∑ k : Fin r, c' k • b k = 0 := funext fun i ↦
        mul_left_cancel₀ (X_ne_zero (Fin.last n)) <| by
          rw [Pi.zero_apply, mul_zero, Finset.sum_apply, Finset.mul_sum]
          have hi := congrFun hc_sum i; rw [Finset.sum_apply, Pi.zero_apply] at hi
          rw [← hi]; exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, hc' k, mul_assoc]
      have hc'_deg : ∀ k, (c' k).totalDegree ≤ N := fun k ↦ by
        by_cases h0 : c' k = 0
        · simp [h0]
        · have htd := congrArg MvPolynomial.totalDegree (hc' k)
          rw [MvPolynomial.totalDegree_mul_of_isDomain (X_ne_zero _) h0, totalDegree_X] at htd
          have := hc_deg k; omega
      exact fun j ↦ by rw [hc' j, ih c' hc'_deg hc'_sum j, mul_zero]
  rw [Fintype.linearIndependent_iff]; intro c hc
  exact hdeg_ind (Finset.univ.sup fun j : Fin r ↦ (c j).totalDegree) c
    (fun j ↦ Finset.le_sup (f := fun k : Fin r ↦ (c k).totalDegree) (Finset.mem_univ j)) hc

private lemma graded_nakayama_lift {n r : ℕ}
    (M : Submodule (Sn K (n + 1)) (Fin 3 → Sn K (n + 1)))
    (hM_hom : ∀ v ∈ M, ∀ d : ℕ, homogVec (K := K) d v ∈ M)
    (hM_sat : ∀ v : Fin 3 → Sn K (n + 1), (X (Fin.last n) : Sn K (n + 1)) • v ∈ M → v ∈ M)
    (M' : Submodule (Sn K n) (Fin 3 → Sn K n))
    (hM'_iff : ∀ w : Fin 3 → Sn K n, w ∈ M' ↔ ∃ v ∈ M, dropLastHom n ∘ v = w)
    (b' : Fin r → Fin 3 → Sn K n) (deg : Fin r → ℕ)
    (hb'_mem : ∀ j, b' j ∈ M') (hb'_hom : ∀ j i, (b' j i).IsHomogeneous (deg j))
    (hb'_span : span (Sn K n) (Set.range b') = M') (hb'_li : LinearIndependent (Sn K n) b') :
    ∃ b : Fin r → Fin 3 → Sn K (n + 1), (∀ j, b j ∈ M) ∧ (∀ j i, (b j i).IsHomogeneous (deg j)) ∧
      span (Sn K (n + 1)) (Set.range b) = M ∧ LinearIndependent (Sn K (n + 1)) b := by
  classical
  choose v₀ hv₀_mem hv₀_map using fun j : Fin r ↦ (hM'_iff (b' j)).mp (hb'_mem j)
  let b : Fin r → Fin 3 → Sn K (n + 1) := fun j ↦ homogVec (deg j) (v₀ j)
  have hb_mem : ∀ j, b j ∈ M := fun j ↦ hM_hom (v₀ j) (hv₀_mem j) (deg j)
  have hb_hom : ∀ j i, (b j i).IsHomogeneous (deg j) := fun j i ↦
    homogeneousComponent_isHomogeneous (deg j) (v₀ j i)
  have hb_map : ∀ j, dropLastHom n ∘ b j = b' j := fun j ↦ funext fun i ↦ by
    change dropLastHom n (homogeneousComponent (deg j) (v₀ j i)) = b' j i
    rw [dropLastHom_homogeneousComponent,
      show dropLastHom n (v₀ j i) = b' j i from congrFun (hv₀_map j) i,
      homogeneousComponent_of_mem (hb'_hom j i)]; simp
  let L := span (Sn K (n + 1)) (Set.range b)
  have hhom_mem_L : ∀ d : ℕ, ∀ v ∈ M, (∀ i : Fin 3, (v i).IsHomogeneous d) → v ∈ L := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv hv_hom
      obtain ⟨q', hq'⟩ := (mem_span_range_iff_exists_fun (Sn K n)).mp
        (hb'_span.symm ▸ (hM'_iff _).mpr ⟨v, hv, rfl⟩)
      let p : Fin r → Sn K (n + 1) := fun j ↦
        if deg j ≤ d then rename Fin.castSucc (homogeneousComponent (d - deg j) (q' j)) else 0
      let s : Fin 3 → Sn K (n + 1) := ∑ j : Fin r, p j • b j
      have hs_L : s ∈ L :=
        Submodule.sum_mem L fun j _ ↦ Submodule.smul_mem L (p j) (subset_span ⟨j, rfl⟩)
      have hs_M : s ∈ M := Submodule.sum_mem M fun j _ ↦ Submodule.smul_mem M (p j) (hb_mem j)
      have hs_hom : ∀ i : Fin 3, (s i).IsHomogeneous d := fun i ↦ by
        simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_; dsimp only [p]; split_ifs with hle
        · simpa [Nat.sub_add_cancel hle] using ((homogeneousComponent_isHomogeneous
            (d - deg j) (q' j)).rename_isHomogeneous (f := Fin.castSucc)).mul (hb_hom j i)
        · rw [zero_mul]; exact isHomogeneous_zero _ _ d
      have hs_map : dropLastHom n ∘ s = dropLastHom n ∘ v := funext fun i ↦ by
        have hi := congrArg (homogeneousComponent d) (congrFun hq' i)
        dsimp only [Function.comp_apply] at hi
        rw [homogeneousComponent_of_mem (dropLastHom_isHomogeneous (hv_hom i)),
          Finset.sum_apply, map_sum] at hi; simp only [↓reduceIte] at hi
        dsimp only [Function.comp_apply, s]; rw [Finset.sum_apply, map_sum, ← hi]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, map_mul,
          show dropLastHom n (b j i) = b' j i from congrFun (hb_map j) i,
          Pi.smul_apply, smul_eq_mul, homogeneousComponent_mul_of_isHomogeneous (hb'_hom j i) d]
        dsimp only [p]; split_ifs with hle <;> [rw [dropLastHom_rename]; simp]
      let w := v - s; have hw_hom : ∀ i, (w i).IsHomogeneous d := fun i ↦ (hv_hom i).sub (hs_hom i)
      choose u hu using fun i : Fin 3 ↦ (dropLastHom_eq_zero_iff n (w i)).mp (by
        dsimp only [w]; rw [Pi.sub_apply, map_sub, sub_eq_zero]; exact (congrFun hs_map i).symm)
      have hw_eq : w = (X (Fin.last n) : Sn K (n + 1)) • u := funext fun i ↦ hu i
      have hw_L : w ∈ L := by
        by_cases hd0 : d = 0
        · have hu0 : u = 0 := funext fun i ↦ (isHomogeneous_of_mul_isHomogeneous (d := 0)
            (isHomogeneous_X K (Fin.last n)) (X_ne_zero _)
            (by rw [mul_comm, ← hu i]; exact hd0 ▸ hw_hom i)).2 (by omega)
          rw [hw_eq, hu0, smul_zero]; exact L.zero_mem
        · rw [hw_eq]; exact Submodule.smul_mem L _ (ih (d - 1) (by omega) u
            (hM_sat u (hw_eq ▸ M.sub_mem hv hs_M)) fun i ↦ (isHomogeneous_of_mul_isHomogeneous
              (isHomogeneous_X K (Fin.last n)) (X_ne_zero _)
              (by rw [mul_comm, ← hu i]; exact hw_hom i)).1)
      rw [show v = w + s by simp [w]]; exact L.add_mem hw_L hs_L
  refine ⟨b, hb_mem, hb_hom, le_antisymm
    (span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hb_mem j)) fun v hv ↦ ?_,
    graded_nakayama_li hb_map hb'_li⟩
  rw [← sum_homogVec v]
  exact Submodule.sum_mem L fun d _ ↦ hhom_mem_L d (homogVec d v) (hM_hom v hv d)
    fun i ↦ homogeneousComponent_isHomogeneous d (v i)

private lemma isHomogeneous_fin1_eq_C_mul_X_pow {p : Sn K 1} {k : ℕ} (hp : p.IsHomogeneous k) :
    p = C (p.coeff (Finsupp.single 0 k)) * X 0 ^ k := by
  classical
  ext m
  have hm_eq : m = Finsupp.single (0 : Fin 1) (m 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  by_cases h : m = Finsupp.single (0 : Fin 1) k
  · simp [h]
  · simp only [h, ↓reduceIte]; by_contra hne; have hdeg := hp hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg; exact h (by rw [← hdeg]; exact hm_eq)

private lemma mkHom_mem_span_of_mem_span {r d : ℕ} {c : Fin r → Fin 3 → K} {deg : Fin r → ℕ}
    (hdeg : ∀ j, deg j ≤ d) {v : Fin 3 → K} (hv : v ∈ span K (Set.range c)) :
    (fun i : Fin 3 ↦ (C (v i) * X (0 : Fin 1) ^ d : Sn K 1)) ∈
      span (Sn K 1) (Set.range fun j i ↦ (C (c j i) * X (0 : Fin 1) ^ deg j : Sn K 1)) := by
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K).mp hv
  rw [mem_span_range_iff_exists_fun]
  refine ⟨fun j ↦ C (a j) * X (0 : Fin 1) ^ (d - deg j), funext fun i ↦ ?_⟩
  have hi := congrFun ha i; rw [Finset.sum_apply] at hi; rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; rw [← hi, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, show C (a j) * X (0 : Fin 1) ^ (d - deg j) * (C (c j i) * X (0 : Fin 1) ^ deg j) =
    C (a j) * C (c j i) * (X (0 : Fin 1) ^ (d - deg j) * X (0 : Fin 1) ^ deg j) by ring,
    ← pow_add, Nat.sub_add_cancel (hdeg j)]

private lemma fin1_extend_basis_step {r : ℕ} {V₀ V₁ : Submodule K (Fin 3 → K)} (hle : V₀ ≤ V₁)
    {c : Fin r → Fin 3 → K} (hc_li : LinearIndependent K c) (hc_span : span K (Set.range c) = V₀) :
    ∃ (s : ℕ) (c' : Fin s → Fin 3 → K), (∀ j, c' j ∈ V₁) ∧ LinearIndependent K (Fin.append c c') ∧
      span K (Set.range (Fin.append c c')) = V₁ := by
  classical
  let U : Submodule K V₁ := V₀.comap V₁.subtype; obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let W' : Submodule K (Fin 3 → K) := W.map V₁.subtype
  have hW'_le : W' ≤ V₁ := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hinf : V₀ ⊓ W' = ⊥ := eq_bot_iff.mpr fun x ⟨hx0, y, hyW, hyx⟩ ↦ by
    subst hyx; have h : y ∈ U ⊓ W := ⟨hx0, hyW⟩
    rw [hUW.inf_eq_bot, Submodule.mem_bot] at h; rw [Submodule.mem_bot, h]; rfl
  let BW := Module.finBasis K W'; let s := Module.finrank K W'
  let c' : Fin s → Fin 3 → K := fun j ↦ (BW j : Fin 3 → K)
  refine ⟨s, c', fun j ↦ hW'_le (BW j).property, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro a ha
    rw [Fin.sum_univ_add] at ha; simp only [Fin.append_left, Fin.append_right] at ha
    let uvec : Fin 3 → K := ∑ j : Fin r, a (Fin.castAdd s j) • c j
    let wsub : W' := ∑ j : Fin s, a (Fin.natAdd r j) • BW j
    have huV0 : uvec ∈ V₀ := hc_span ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    have hsum0 : uvec + (wsub : Fin 3 → K) = 0 := by simpa [wsub, c'] using ha
    have hwsub0 : wsub = 0 := Subtype.ext ((Submodule.mem_bot K).mp <| hinf ▸
      (⟨by rw [eq_neg_of_add_eq_zero_right hsum0]; exact V₀.neg_mem huV0, wsub.property⟩ :
        (wsub : Fin 3 → K) ∈ V₀ ⊓ W'))
    exact Fin.addCases (Fintype.linearIndependent_iff.mp hc_li _ (by simpa [hwsub0] using hsum0))
      (Fintype.linearIndependent_iff.mp BW.linearIndependent _ hwsub0)
  · refine le_antisymm (span_le.mpr fun _ ⟨idx, hi⟩ ↦ hi ▸ Fin.addCases
      (fun j ↦ by simpa using hle (hc_span ▸ subset_span ⟨j, rfl⟩))
      (fun j ↦ by simpa [c'] using hW'_le (BW j).property) idx) fun x hx ↦ ?_
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
      (show (⟨x, hx⟩ : V₁) ∈ U ⊔ W by rw [hUW.sup_eq_top]; exact Submodule.mem_top)
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K).mp
      (show (u : Fin 3 → K) ∈ span K (Set.range c) by rw [hc_span]; exact hu)
    have hwW' : (w : Fin 3 → K) ∈ W' := ⟨w, hw, rfl⟩
    have hw_eq : (w : Fin 3 → K) = ∑ j : Fin s, BW.repr ⟨w, hwW'⟩ j • c' j := by
      simpa only [c', Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (BW.sum_repr ⟨w, hwW'⟩).symm
    rw [mem_span_range_iff_exists_fun]; refine ⟨Fin.append a fun j ↦ BW.repr ⟨w, hwW'⟩ j, ?_⟩
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
    rw [ha, ← hw_eq]; exact congrArg Subtype.val huw

private lemma exists_homog_basis_fin1 (N : Submodule (Sn K 1) (Fin 3 → Sn K 1))
    (hN_hom : ∀ v ∈ N, ∀ d : ℕ, homogVec (K := K) d v ∈ N) :
    ∃ (r : ℕ) (b : Fin r → Fin 3 → Sn K 1) (deg : Fin r → ℕ),
      (∀ j, b j ∈ N) ∧ (∀ j i, (b j i).IsHomogeneous (deg j)) ∧
      span (Sn K 1) (Set.range b) = N ∧ LinearIndependent (Sn K 1) b := by
  classical
  let mkHom (k : ℕ) (c : Fin 3 → K) : Fin 3 → Sn K 1 := fun i ↦ C (c i) * X 0 ^ k
  let V : ℕ → Submodule K (Fin 3 → K) := fun k ↦
    { carrier := {c | mkHom k c ∈ N}
      zero_mem' := by change mkHom k 0 ∈ N; convert N.zero_mem; ext; simp [mkHom]
      add_mem' := fun {a b} ha hb ↦ by
        change mkHom k (a + b) ∈ N; rw [show mkHom k (a + b) = mkHom k a + mkHom k b from
          funext fun _ ↦ by simp [mkHom, add_mul]]; exact N.add_mem ha hb
      smul_mem' := fun a {c} hc ↦ by
        change mkHom k (a • c) ∈ N; rw [show mkHom k (a • c) = (C a : Sn K 1) • mkHom k c from
          funext fun i ↦ by simp [mkHom, map_mul, mul_assoc]]; exact N.smul_mem (C a) hc }
  have hV_mono : Monotone V := fun a b hab c hc ↦ by
    change mkHom b c ∈ N
    rw [show mkHom b c = ((X (0 : Fin 1) : Sn K 1) ^ (b - a)) • mkHom a c from funext fun i ↦ by
      dsimp only [mkHom]; rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← pow_add,
        Nat.sub_add_cancel hab]]
    exact N.smul_mem _ hc
  have hmem_of_homog : ∀ {r d : ℕ} {c : Fin r → Fin 3 → K} {deg : Fin r → ℕ},
      (∀ j, deg j ≤ d) → V d ≤ span K (Set.range c) → ∀ w ∈ N,
      (∀ i : Fin 3, (w i).IsHomogeneous d) →
      w ∈ span (Sn K 1) (Set.range fun j ↦ mkHom (deg j) (c j)) :=
    fun {r d c deg} hdeg hspan w hw hw_hom ↦ by
      let u : Fin 3 → K := fun i ↦ (w i).coeff (Finsupp.single 0 d)
      have hw_eq : w = mkHom d u := funext fun i ↦ by
        simpa [mkHom, u] using isHomogeneous_fin1_eq_C_mul_X_pow (hw_hom i)
      rw [hw_eq]
      exact mkHom_mem_span_of_mem_span hdeg (hspan (by change mkHom d u ∈ N; rwa [← hw_eq]))
  have hstep : ∀ k : ℕ, ∃ (r : ℕ) (c : Fin r → Fin 3 → K) (deg : Fin r → ℕ),
      (∀ j, deg j ≤ k) ∧ LinearIndependent K c ∧ span K (Set.range c) = V k ∧
      (∀ j, mkHom (deg j) (c j) ∈ N) ∧ (∀ d ≤ k, ∀ w ∈ N, (∀ i : Fin 3, (w i).IsHomogeneous d) →
        w ∈ span (Sn K 1) (Set.range fun j ↦ mkHom (deg j) (c j))) := by
    intro k; induction k with
    | zero =>
      let B := Module.finBasis K (V 0)
      have hspan0 : span K (Set.range fun j ↦ (B j : Fin 3 → K)) = V 0 := by
        rw [show (Set.range fun j ↦ (B j : Fin 3 → K)) = Set.range ((V 0).subtype ∘ B) from rfl,
          Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      exact ⟨Module.finrank K (V 0), fun j ↦ (B j : Fin 3 → K), fun _ ↦ 0, fun _ ↦ le_rfl,
        B.linearIndependent.map' (V 0).subtype (Submodule.ker_subtype _), hspan0, fun j ↦
            (B j).property,
        fun d hd w hw hw_hom ↦ by
          obtain rfl : d = 0 := by omega
          exact hmem_of_homog (fun _ ↦ le_rfl) hspan0.ge w hw hw_hom⟩
    | succ k ih =>
      obtain ⟨r, c, deg, hdeg_le, hc_li, hc_span, hc_mem, hc_gen⟩ := ih
      obtain ⟨s, c', hc'_mem, hli_new, hspan_new⟩ :=
        fin1_extend_basis_step (hV_mono (Nat.le_succ k)) hc_li hc_span
      let c_new := Fin.append c c'; let deg_new : Fin (r + s) → ℕ := Fin.append deg fun _ ↦ k + 1
      have hdeg_new : ∀ idx, deg_new idx ≤ k + 1 := Fin.addCases
        (fun j ↦ by simpa [deg_new] using Nat.le_succ_of_le (hdeg_le j)) (fun _ ↦ by simp [deg_new])
      refine ⟨r + s, c_new, deg_new, hdeg_new, hli_new, hspan_new,
        Fin.addCases (fun j ↦ by simpa [c_new, deg_new] using hc_mem j)
          (fun j ↦ by simp only [c_new, deg_new, Fin.append_right]; exact hc'_mem j),
        fun d hd w hw hw_hom ↦ ?_⟩
      by_cases hdk : d ≤ k
      · exact Submodule.span_mono
          (by rintro _ ⟨j, rfl⟩; exact ⟨Fin.castAdd s j, by simp [c_new, deg_new]⟩)
          (hc_gen d hdk w hw hw_hom)
      · obtain rfl : d = k + 1 := by omega
        exact hmem_of_homog hdeg_new hspan_new.ge w hw hw_hom
  obtain ⟨K₀, hK₀⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian K (Fin 3 → K)) ⟨V, hV_mono⟩
  obtain ⟨r, c, deg, hdeg_le, hc_li, hc_span, hc_mem, hc_gen⟩ := hstep K₀
  let b : Fin r → Fin 3 → Sn K 1 := fun j ↦ mkHom (deg j) (c j)
  refine ⟨r, b, deg, hc_mem, fun j i ↦ by
      simpa [b, mkHom] using ((isHomogeneous_X K (0 : Fin 1)).pow (deg j)).C_mul (c j i), ?_, ?_⟩
  · refine le_antisymm (span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hc_mem j)) fun v hv ↦ ?_
    rw [← sum_homogVec v]; refine Submodule.sum_mem _ fun d _ ↦ ?_
    by_cases hle : d ≤ K₀
    · exact hc_gen d hle (homogVec d v) (hN_hom v hv d)
        fun i ↦ homogeneousComponent_isHomogeneous d (v i)
    · have hVd : V d = V K₀ := (hK₀ d (by omega)).symm
      exact hmem_of_homog (fun j ↦ (hdeg_le j).trans (by omega)) (hVd ▸ hc_span.ge)
        (homogVec d v) (hN_hom v hv d) fun i ↦ homogeneousComponent_isHomogeneous d (v i)
  · rw [Fintype.linearIndependent_iff]; intro p hp j; ext m
    have hm_eq : m = Finsupp.single (0 : Fin 1) (m 0) := Finsupp.ext fun l ↦ by fin_cases l; simp
    rw [hm_eq, AddMonoidAlgebra.coeff_zero]; let D : ℕ := m 0 + deg j
    let a : Fin r → K := fun k ↦ if deg k ≤ D then (p k).coeff (Finsupp.single 0 (D - deg k)) else 0
    have ha_sum : ∑ k : Fin r, a k • c k = 0 := funext fun i ↦ by
      have hi := congrArg (fun q : Sn K 1 ↦ q.coeff (Finsupp.single 0 D)) (congrFun hp i)
      rw [Finset.sum_apply, Pi.zero_apply, MvPolynomial.coeff_sum] at hi
      change ∑ k : Fin r, ((p k • b k) i).coeff (Finsupp.single 0 D) = 0 at hi
      rw [Finset.sum_apply, Pi.zero_apply, ← hi]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [b, mkHom, Pi.smul_apply, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_mul_monomial']
      have hle_iff : Finsupp.single (0 : Fin 1) (deg k) ≤ Finsupp.single 0 D ↔ deg k ≤ D := by
        simp [Finsupp.le_def]
      by_cases hle : deg k ≤ D
      · simp only [a, hle, ↓reduceIte, hle_iff.mpr hle]
        rw [show Finsupp.single (0 : Fin 1) D - Finsupp.single 0 (deg k) =
          Finsupp.single 0 (D - deg k) from Finsupp.ext fun l ↦ by fin_cases l; simp]
      · simp [a, hle, mt hle_iff.mp hle]
    simpa [a, D] using Fintype.linearIndependent_iff.mp hc_li a ha_sum j

private lemma finrank_jacobianSyzygySubmodule_eq_two [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) :
    Module.finrank (S3 K) (MvPolynomial.jacobianSyzygySubmodule (definingPoly A)) = 2 := by
  classical
  set f := definingPoly A; set M := MvPolynomial.jacobianSyzygySubmodule f
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, pderiv i f ≠ 0 := by
    by_contra! hall; exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr hA).ne')) (definingPoly_ne_zero A) <| by
      rw [← euler_sum_definingPoly A]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, mul_zero]
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 i₀; have he0 : pderiv (e 0) f ≠ 0 := by simpa [e] using hi₀
  let u : Fin 2 → M := fun j ↦ ⟨fun k ↦
      if k = e 0 then -pderiv (e j.succ) f else if k = e j.succ then pderiv (e 0) f else 0, by
    rw [MvPolynomial.mem_jacobianSyzygySubmodule_iff, ← Equiv.sum_comp e (fun k ↦ _ * pderiv k f),
      Fin.sum_univ_three]; fin_cases j <;> simp [e.injective.eq_iff] <;> ring⟩
  have hφ : Function.Injective (Fintype.linearCombination (S3 K) u) := by
    rw [injective_iff_map_eq_zero]; intro c hc; funext j
    have hj := congrFun (congrArg Subtype.val hc) (e j.succ)
    rw [Fintype.linearCombination_apply, Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul] at hj
    refine (mul_eq_zero.mp ?_).resolve_right he0
    fin_cases j <;> simpa [u, e.injective.eq_iff] using hj
  let ψ : M →ₗ[S3 K] (Fin 2 → S3 K) := ⟨⟨fun v j ↦ v.val (e j.succ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro v hv; apply Subtype.ext; funext k
    have hsum := (Equiv.sum_comp e (fun j ↦ v.val j * pderiv j f)).trans
      (MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp v.property)
    have h1 : v.val (e 1) = 0 := congrFun hv 0; have h2 : v.val (e 2) = 0 := congrFun hv 1
    rw [Fin.sum_univ_three, h1, h2, zero_mul, zero_mul, add_zero, add_zero] at hsum
    have h0 := (mul_eq_zero.mp hsum).resolve_right he0
    obtain ⟨m, rfl⟩ := e.surjective k; fin_cases m <;> assumption
  have h2 : Module.rank (S3 K) (Fin 2 → S3 K) = (2 : ℕ) := by simp
  exact Module.finrank_eq_of_rank_eq (le_antisymm (h2 ▸ LinearMap.rank_le_of_injective ψ hψ)
    (h2 ▸ LinearMap.rank_le_of_injective _ hφ))

private lemma isFreeCoord_of_X2_regular [CharZero K] {A : Finset (ℙ K (Dual K (Fin 3 → K)))}
    (hA : A.Nonempty) (hreg : ∀ g : S3 K, X 2 * g ∈ MvPolynomial.jacobianIdeal (definingPoly A) →
      g ∈ MvPolynomial.jacobianIdeal (definingPoly A)) : IsFreeCoord A := by
  classical
  set f := definingPoly A; set M := MvPolynomial.jacobianSyzygySubmodule f
  have hM_hom : ∀ v ∈ M, ∀ d : ℕ, homogVec (K := K) d v ∈ M := fun v hv d ↦ by
    rw [MvPolynomial.mem_jacobianSyzygySubmodule_iff] at hv ⊢
    have hc := congrArg (homogeneousComponent (d + (A.card - 1))) hv
    rw [map_sum, map_zero] at hc; rw [← hc]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [homogeneousComponent_mul_of_isHomogeneous (isHomogeneous_definingPoly A).pderiv]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; rfl
  have hM_sat : ∀ v : Fin 3 → S3 K, (X (Fin.last 2) : S3 K) • v ∈ M → v ∈ M := fun v hv ↦ by
    rw [MvPolynomial.mem_jacobianSyzygySubmodule_iff] at hv ⊢
    refine (mul_eq_zero.mp ?_).resolve_left (X_ne_zero (Fin.last 2))
    rw [Finset.mul_sum, ← hv]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  let barMap : (Fin 3 → Sn K 2) →ₗ[Sn K 2] Sn K 2 :=
    { toFun := fun v ↦ ∑ i : Fin 3, v i * dropLastHom 2 (pderiv i f)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let Mbar := LinearMap.ker barMap
  have hMbar_iff : ∀ w : Fin 3 → Sn K 2, w ∈ Mbar ↔ ∃ v ∈ M, dropLastHom 2 ∘ v = w := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hvw⟩ ↦ by
      rw [← hvw]; change ∑ i : Fin 3, dropLastHom 2 (v i) * dropLastHom 2 (pderiv i f) = 0
      rw [← map_zero (dropLastHom 2), ← MvPolynomial.mem_jacobianSyzygySubmodule_iff.mp hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).symm⟩
    have hw' : ∑ i : Fin 3, w i * dropLastHom 2 (pderiv i f) = 0 := hw
    let v₀ : Fin 3 → S3 K := fun i ↦ rename Fin.castSucc (w i)
    obtain ⟨h, hh⟩ := (dropLastHom_eq_zero_iff 2 (∑ i : Fin 3, v₀ i * pderiv i f)).mp
      (by rw [map_sum]; simpa [v₀, map_mul, dropLastHom_rename] using hw')
    have hh_mem : h ∈ MvPolynomial.jacobianIdeal f := hreg h (by
      rw [show (X 2 : S3 K) = X (Fin.last 2) from rfl, ← hh]
      exact Ideal.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f i))
    have hh_span : h ∈ Ideal.span (Set.range fun i : Fin 3 ↦ pderiv i f) := by
      rwa [← RingTheory.jacobianIdeal_def (D := fun i : Fin 3 ↦ pderiv (R := K) i) f]
    obtain ⟨u, hu⟩ := (mem_span_range_iff_exists_fun (S3 K)).mp hh_span
    refine ⟨v₀ - (X (2 : Fin 3) : S3 K) • u, ?_, funext fun i ↦ ?_⟩
    · rw [MvPolynomial.mem_jacobianSyzygySubmodule_iff]
      have hu' : ∑ i : Fin 3, u i * pderiv i f = h := by
        rw [← hu]; exact Finset.sum_congr rfl fun i _ ↦ (smul_eq_mul (u i) _).symm
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i : Fin 3, (v₀ i - X 2 * u i) * pderiv i f) =
          (∑ i : Fin 3, v₀ i * pderiv i f) - X 2 * ∑ i : Fin 3, u i * pderiv i f by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc],
        show (X 2 : S3 K) = X (Fin.last 2) from rfl, hh, hu', sub_self]
    · change dropLastHom 2 (v₀ i - X 2 * u i) = w i
      rw [map_sub, map_mul, show (X 2 : S3 K) = X (Fin.last 2) from rfl,
        dropLastHom_X_last, zero_mul, sub_zero, dropLastHom_rename]
  have hMbar_hom : ∀ w ∈ Mbar, ∀ d : ℕ, homogVec (K := K) d w ∈ Mbar := fun w hw d ↦ by
    obtain ⟨v, hv, rfl⟩ := (hMbar_iff w).mp hw
    exact (hMbar_iff _).mpr ⟨homogVec d v, hM_hom v hv d,
      funext fun i ↦ dropLastHom_homogeneousComponent 2 d (v i)⟩
  have hMbar_sat : ∀ w : Fin 3 → Sn K 2, (X (Fin.last 1) : Sn K 2) • w ∈ Mbar → w ∈ Mbar :=
    fun w hw ↦ (mul_eq_zero.mp <| by
      change X (Fin.last 1) * ∑ i : Fin 3, w i * dropLastHom 2 (pderiv i f) = 0
      rw [Finset.mul_sum, ← (hw : ∑ i : Fin 3,
        ((X (Fin.last 1) : Sn K 2) • w) i * dropLastHom 2 (pderiv i f) = 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, mul_assoc]).resolve_left (X_ne_zero (Fin.last 1))
  let N : Submodule (Sn K 1) (Fin 3 → Sn K 1) :=
    { carrier := {y | ∃ w ∈ Mbar, dropLastHom 1 ∘ w = y}
      zero_mem' := ⟨0, Mbar.zero_mem, funext fun _ ↦ map_zero _⟩
      add_mem' := fun ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ ↦
        ⟨w₁ + w₂, Mbar.add_mem hw₁ hw₂, funext fun i ↦ by simp [← congrFun h₁ i, ← congrFun h₂ i]⟩
      smul_mem' := fun c _ ⟨w, hw, hw_eq⟩ ↦ ⟨rename Fin.castSucc c • w, Mbar.smul_mem _ hw,
        funext fun i ↦ by rw [← hw_eq]; simp [smul_eq_mul, map_mul, dropLastHom_rename]⟩ }
  have hN_hom : ∀ y ∈ N, ∀ d : ℕ, homogVec (K := K) d y ∈ N := by
    rintro _ ⟨w, hw, rfl⟩ d; exact ⟨homogVec d w, hMbar_hom w hw d,
      funext fun i ↦ dropLastHom_homogeneousComponent 1 d (w i)⟩
  obtain ⟨r, b₁, deg, hb₁_mem, hb₁_hom, hb₁_span, hb₁_li⟩ := exists_homog_basis_fin1 N hN_hom
  obtain ⟨b₂, hb₂_mem, hb₂_hom, hb₂_span, hb₂_li⟩ :=
    graded_nakayama_lift Mbar hMbar_hom hMbar_sat N (fun _ ↦ Iff.rfl) b₁ deg
      hb₁_mem hb₁_hom hb₁_span hb₁_li
  obtain ⟨ψ, hψ_mem, hψ_hom, hψ_span, hψ_li⟩ :=
    graded_nakayama_lift M hM_hom hM_sat Mbar hMbar_iff b₂ deg hb₂_mem hb₂_hom hb₂_span hb₂_li
  have hr_eq : r = 2 := by
    let B : Module.Basis (Fin r) (S3 K) M :=
      Module.Basis.mk (v := fun j ↦ ⟨ψ j, hψ_mem j⟩) (hψ_li.of_comp M.subtype) fun ⟨v, hv⟩ _ ↦ by
        obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (S3 K)).mp (hψ_span.symm ▸ hv)
        exact (mem_span_range_iff_exists_fun (S3 K)).mpr
          ⟨c, Subtype.ext (by simpa [Submodule.coe_sum] using hc)⟩
    rw [← show Module.finrank (S3 K) M = r by simpa using Module.finrank_eq_card_basis B]
    exact finrank_jacobianSyzygySubmodule_eq_two hA
  subst hr_eq
  let θ : Fin 3 → Derivation K (S3 K) (S3 K) :=
    ![eulerDeriv K (Fin 3), coordDeriv (ψ 0), coordDeriv (ψ 1)]
  let dθ : Fin 3 → ℕ := ![1, deg 0, deg 1]
  have hθ_mem : ∀ k, θ k ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ k) (dθ k) := fun k ↦ by
    fin_cases k <;> [exact ⟨eulerDeriv_mem_logDerSubmodule A, isHomogeneousDeriv_eulerDeriv⟩;
      exact ⟨coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy (hψ_mem 0),
        isHomogeneousDeriv_iff.mpr fun i ↦ by simpa [θ, dθ] using hψ_hom 0 i⟩;
      exact ⟨coordDeriv_mem_logDerSubmodule_of_mem_jacobianSyzygy (hψ_mem 1),
        isHomogeneousDeriv_iff.mpr fun i ↦ by simpa [θ, dθ] using hψ_hom 1 i⟩]
  have hspan_θ : span (S3 K) (Set.range θ) = logDerSubmodule A := by
    refine le_antisymm (span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (hθ_mem k).1)) fun η hη ↦ ?_
    obtain ⟨p, v, hv, rfl⟩ := exists_euler_add_jacobianSyzygy hA hη
    have hvM : v ∈ span (S3 K) (Set.range ψ) := by rw [hψ_span]; exact hv
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (S3 K)).mp hvM
    rw [show coordDeriv v = c 0 • θ 1 + c 1 • θ 2 by
      rw [← hc, Fin.sum_univ_two, coordDeriv_add, coordDeriv_smul, coordDeriv_smul]; rfl]
    exact Submodule.add_mem _ (Submodule.smul_mem _ p (subset_span ⟨0, rfl⟩))
      (Submodule.add_mem _ (Submodule.smul_mem _ (c 0) (subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ (c 1) (subset_span ⟨2, rfl⟩)))
  exact (isFreeCoord_def A).mpr ⟨θ, dθ, hθ_mem, associated_det_saitoMatrix_of_span hspan_θ⟩

private lemma isFreeCoord_of_isIrrelevantSaturated [CharZero K]
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty)
    (hsat : MvPolynomial.IsIrrelevantSaturated (MvPolynomial.jacobianIdeal (definingPoly A))) :
    IsFreeCoord A := by
  obtain ⟨α, hα, hreg_α⟩ := exists_regular_linearPoly hsat
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hα
  let e₂ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ 2)
  let e := (shearToCoordEquiv α i₀ hi₀).trans e₂
  have hmap_α : coordAlgEquiv e (linearPoly α) = X 2 := by
    rw [coordAlgEquiv_trans, AlgEquiv.trans_apply, coordAlgEquiv_linearPoly,
      shearToCoordEquiv_dual, linearPoly_proj, coordAlgEquiv_X,
      show (LinearMap.proj (R := K) i₀).comp e₂.symm.toLinearMap =
        (LinearMap.proj (R := K) (2 : Fin 3) : Dual K (Fin 3 → K)) from by ext v; simp [e₂],
      linearPoly_proj]
  have hJ_B : MvPolynomial.jacobianIdeal (definingPoly (mapCentral e A)) =
      (MvPolynomial.jacobianIdeal (definingPoly A)).map (coordAlgEquiv e).toRingHom := by
    rw [jacobianIdeal_of_associated (associated_definingPoly_mapCentral e A).symm,
      ← map_jacobianIdeal_coordAlgEquiv e (definingPoly A)]
  refine (isFreeCoord_mapCentral_iff e A).mp (isFreeCoord_of_X2_regular
    (by rw [← Finset.card_pos, card_mapCentral]; exact Finset.card_pos.mpr hA) fun g hg ↦ ?_)
  rw [hJ_B] at hg ⊢; let g₀ := (coordAlgEquiv e).symm g
  have hg_eq : g = coordAlgEquiv e g₀ := (AlgEquiv.apply_symm_apply _ g).symm
  have hback := Ideal.mem_map_of_mem (coordAlgEquiv e).symm.toRingHom
    (by rwa [map_mul, hmap_α, ← hg_eq] : coordAlgEquiv e (linearPoly α * g₀) ∈
      (MvPolynomial.jacobianIdeal (definingPoly A)).map (coordAlgEquiv e).toRingHom)
  rw [Ideal.map_map, show (coordAlgEquiv e).symm.toRingHom.comp (coordAlgEquiv e).toRingHom =
    RingHom.id _ from RingHom.ext fun x ↦ (coordAlgEquiv e).symm_apply_apply x,
    Ideal.map_id] at hback
  rw [hg_eq]
  exact Ideal.mem_map_of_mem _ (hreg_α g₀ ((coordAlgEquiv e).symm_apply_apply (linearPoly α * g₀) ▸
    hback))

end SaturatedToFree

/-! #### 2.5 Main equivalence and exponent–`mdr` formula -/
section MainTheorems
variable {K : Type*} [Field K] [CharZero K]

/-- **Saturation–freeness equivalence (coordinate form)**: for a nonempty central hyperplane
arrangement `A` in `K³` over a field `K` of characteristic zero, the Jacobian ideal
`MvPolynomial.jacobianIdeal (definingPoly A)` is irrelevant-saturated if and only if `A` is
coordinate-free. -/
theorem isIrrelevantSaturated_jacobianIdeal_iff_isFreeCoord
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) :
    MvPolynomial.IsIrrelevantSaturated (MvPolynomial.jacobianIdeal (definingPoly A)) ↔
      IsFreeCoord A :=
  ⟨isFreeCoord_of_isIrrelevantSaturated hA, isIrrelevantSaturated_of_isFreeCoord hA⟩

/-- **Saturation–freeness equivalence (coordinate-free form)**: for a nonempty central hyperplane
arrangement `A` in `K³` over a field `K` of characteristic zero, the Jacobian ideal
`MvPolynomial.jacobianIdeal (definingPoly A)` is irrelevant-saturated if and only if `A` is free. -/
theorem isIrrelevantSaturated_jacobianIdeal_iff_isFreeCentral
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) :
    MvPolynomial.IsIrrelevantSaturated (MvPolynomial.jacobianIdeal (definingPoly A)) ↔
      IsFreeCentral A := by
  rw [isFreeCentral_coord_iff]; exact isIrrelevantSaturated_jacobianIdeal_iff_isFreeCoord hA

/-- **Exponent–`mdr` formula for free arrangements in `K³`**: if `A` is a nonempty free central
hyperplane arrangement in `K³` over a field `K` of characteristic zero and
`r = MvPolynomial.mdr (definingPoly A)`, then `2 * r ≤ A.card - 1` and
`exponents A = {1, r, A.card - 1 - r}`. -/
theorem exponents_eq_of_isFreeCentral_three
    {A : Finset (ℙ K (Dual K (Fin 3 → K)))} (hA : A.Nonempty) (hfree : IsFreeCentral A) :
    let r := MvPolynomial.mdr (definingPoly A)
    2 * r ≤ A.card - 1 ∧ exponents A = {1, r, A.card - 1 - r} := by
  obtain ⟨ψ, deg, hψ_mem, hψ_hom, hψ_span, hψ_li, _, hsum_deg, hexp⟩ :=
    exists_homog_syzygy_basis_of_isFreeCoord hA ((isFreeCentral_coord_iff A).mp hfree)
  let dmin := min (deg 0) (deg 1)
  have hhas_min : MvPolynomial.HasHomogJacobianSyzygy (definingPoly A) dmin := by
    dsimp only [dmin]; rcases le_total (deg 0) (deg 1) with hle | hle
    · rw [min_eq_left hle]; exact ⟨ψ 0, hψ_mem 0, hψ_li.ne_zero 0, hψ_hom 0⟩
    · rw [min_eq_right hle]; exact ⟨ψ 1, hψ_mem 1, hψ_li.ne_zero 1, hψ_hom 1⟩
  have hno_lt : ∀ m < dmin, ¬ MvPolynomial.HasHomogJacobianSyzygy (definingPoly A) m :=
    fun m hm ⟨v, hv_mem, hv_ne, hv_hom⟩ ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (S3 K)).mp (hψ_span.symm ▸ hv_mem)
      apply hv_ne; funext i; have hi := congrArg (homogeneousComponent m) (congrFun hc i)
      rw [MvPolynomial.homogeneousComponent_of_mem (hv_hom i), Finset.sum_apply, map_sum] at hi
      simp only [↓reduceIte] at hi; rw [← hi]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, homogeneousComponent_mul_of_isHomogeneous (hψ_hom j i) m]
      have hgt : m < deg j := lt_of_lt_of_le hm (by fin_cases j <;> simp [dmin])
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge
  have hmdr_eq : MvPolynomial.mdr (definingPoly A) = dmin :=
    le_antisymm (MvPolynomial.mdr_le_of_hasHomogJacobianSyzygy hhas_min)
      (MvPolynomial.le_mdr_of_forall_not ⟨dmin, hhas_min⟩ hno_lt)
  dsimp only; rw [hmdr_eq, exponents_coord, hexp]; by_cases hle : deg 0 ≤ deg 1
  · have hmin : dmin = deg 0 := min_eq_left hle
    rw [show A.card - 1 - dmin = deg 1 by omega, ← hmin]; exact ⟨by omega, rfl⟩
  · have hmin : dmin = deg 1 := min_eq_right (Nat.le_of_not_ge hle)
    rw [show A.card - 1 - dmin = deg 0 by omega, hmin, Multiset.pair_comm (deg 0) (deg 1)]
    exact ⟨by omega, rfl⟩

end MainTheorems

/-! #### 2.6 Concrete positive and negative witnesses -/
section Witnesses

/-- The coordinate triangle `{x₀ = 0, x₁ = 0, x₂ = 0}` in `ℙ K (Dual K (Fin 3 → K))`. -/
noncomputable def coordTriangleCentral (K : Type*) [Field K] :
    Finset (ℙ K (Dual K (Fin 3 → K))) := by
  classical
  exact {Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 3)) (proj3_ne_zero' K 0),
    Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 3)) (proj3_ne_zero' K 1),
    Projectivization.mk K (LinearMap.proj (R := K) (2 : Fin 3)) (proj3_ne_zero' K 2)}

/-- The coordinate triangle in `K³` consists of `3` distinct hyperplanes. -/
theorem card_coordTriangleCentral (K : Type*) [Field K] : (coordTriangleCentral K).card = 3 := by
  classical
  let H : Fin 3 → ℙ K (Dual K (Fin 3 → K)) := fun i ↦
    Projectivization.mk K (LinearMap.proj (R := K) i) (proj3_ne_zero' K i)
  have hne : ∀ i j : Fin 3, i ≠ j → H i ≠ H j := fun i j hij heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have h0 := LinearMap.congr_fun hc (Pi.single i (1 : K))
    have h1 := LinearMap.congr_fun hc (Pi.single j (1 : K)); simp [hij.symm] at h0 h1
  change ({H 0, H 1, H 2} : Finset _).card = 3
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne 1 2 (by decide)]
  · simp [hne 0 1 (by decide), hne 0 2 (by decide)]

private lemma coordTriangle_saito (K : Type*) [Field K] :
    let θ : Fin 3 → Derivation K (S3 K) (S3 K) := fun j ↦ (X j : S3 K) • pderiv j
    (∀ j, θ j ∈ logDerSubmodule (coordTriangleCentral K) ∧ IsHomogeneousDeriv (θ j) 1) ∧
      Associated (saitoMatrix θ).det (definingPoly (coordTriangleCentral K)) := by
  classical
  let θ : Fin 3 → Derivation K (S3 K) (S3 K) := fun j ↦ (X j : S3 K) • pderiv j
  have hdvd : ∀ j i : Fin 3,
      linearPoly (LinearMap.proj (R := K) i) ∣ θ j (linearPoly (LinearMap.proj (R := K) i)) :=
    fun j i ↦ by
      simp only [linearPoly_proj, θ, smul_apply, smul_eq_mul, MvPolynomial.pderiv_X,
        Pi.single_apply]; split_ifs with h <;> [rw [h, mul_one]; simp]
  have hθd : ∀ j : Fin 3,
      θ j ∈ logDerSubmodule (coordTriangleCentral K) ∧ IsHomogeneousDeriv (θ j) 1 := fun j ↦
    ⟨mem_logDerSubmodule_iff.mpr fun H hH ↦ by
      simp only [coordTriangleCentral, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl <;>
        exact (dvd_deriv_linearPoly_iff_of_mk_eq (proj3_ne_zero' K _) rfl (θ j)).mp (hdvd j _),
    isHomogeneousDeriv_iff.mpr fun i ↦ by
      simp only [θ, smul_apply, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs
      · simpa using MvPolynomial.isHomogeneous_X K j
      · rw [mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ 1⟩
  have hmat : saitoMatrix θ = Matrix.diagonal (X : Fin 3 → S3 K) := by
    ext i j; simp only [saitoMatrix_apply, θ, smul_apply, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Matrix.diagonal_apply]; by_cases h : i = j <;> simp [h]
  exact ⟨hθd, (associated_det_saitoMatrix_iff_of_homogeneous
    (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mpr
      ⟨by rw [hmat, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        MvPolynomial.X_ne_zero i, by simp [card_coordTriangleCentral]⟩⟩

/-- Over every field `K`, the coordinate triangle in `K³` is free. -/
theorem isFreeCentral_coordTriangleCentral (K : Type*) [Field K] :
    IsFreeCentral (coordTriangleCentral K) := by
  rw [isFreeCentral_coord_iff]; obtain ⟨hθd, hdet⟩ := coordTriangle_saito K
  exact (isFreeCoord_def _).mpr ⟨_, fun _ ↦ 1, hθd, hdet⟩

/-- Over every field `K`, the coordinate triangle in `K³` has exponents `{1, 1, 1}`. -/
theorem exponents_coordTriangleCentral (K : Type*) [Field K] :
    exponents (coordTriangleCentral K) = {1, 1, 1} := by
  rw [exponents_coord]; obtain ⟨hθd, hdet⟩ := coordTriangle_saito K
  rw [coordExponents_eq_of_saito hθd hdet,
    show (Finset.univ : Finset (Fin 3)).val = {(0 : Fin 3), 1, 2} by decide]; simp

/-- Over every field `K` of characteristic zero, the Jacobian ideal of the coordinate triangle in
`K³` is irrelevant-saturated. -/
theorem isIrrelevantSaturated_jacobianIdeal_coordTriangleCentral (K : Type*) [Field K]
    [CharZero K] :
    MvPolynomial.IsIrrelevantSaturated
      (MvPolynomial.jacobianIdeal (definingPoly (coordTriangleCentral K))) :=
  (isIrrelevantSaturated_jacobianIdeal_iff_isFreeCentral
    (Finset.card_pos.mp (by rw [card_coordTriangleCentral]; omega))).mpr
    (isFreeCentral_coordTriangleCentral K)

/-- Over every field `K` of characteristic zero, the defining polynomial of the coordinate triangle
in `K³` has `mdr = 1`. -/
theorem mdr_definingPoly_coordTriangleCentral (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.mdr (definingPoly (coordTriangleCentral K)) = 1 := by
  have ⟨_, hexp⟩ := exponents_eq_of_isFreeCentral_three
    (Finset.card_pos.mp (by rw [card_coordTriangleCentral]; omega))
    (isFreeCentral_coordTriangleCentral K)
  rw [exponents_coordTriangleCentral, card_coordTriangleCentral] at hexp
  simpa using (show MvPolynomial.mdr (definingPoly (coordTriangleCentral K)) ∈
    ({1, 1, 1} : Multiset ℕ) by rw [hexp]; simp)

/-- Positive rational witness: the coordinate triangle in `ℙ ℚ (Dual ℚ (Fin 3 → ℚ))` is free, its
Jacobian ideal is irrelevant-saturated, `mdr = 1`, and `exponents = {1, 1, 1}`. -/
theorem coordTriangleCentral_rat_witness :
    IsFreeCentral (coordTriangleCentral ℚ) ∧
      MvPolynomial.IsIrrelevantSaturated
        (MvPolynomial.jacobianIdeal (definingPoly (coordTriangleCentral ℚ))) ∧
      MvPolynomial.mdr (definingPoly (coordTriangleCentral ℚ)) = 1 ∧
      exponents (coordTriangleCentral ℚ) = {1, 1, 1} :=
  ⟨isFreeCentral_coordTriangleCentral ℚ, isIrrelevantSaturated_jacobianIdeal_coordTriangleCentral ℚ,
    mdr_definingPoly_coordTriangleCentral ℚ, exponents_coordTriangleCentral ℚ⟩

/-- Negative witness over every characteristic-zero field `K`: the four generic planes in `K³` are
not free, hence their Jacobian ideal is not irrelevant-saturated. -/
theorem not_isIrrelevantSaturated_jacobianIdeal_genericFourPlanesCentral (K : Type*) [Field K]
    [CharZero K] :
    ¬ MvPolynomial.IsIrrelevantSaturated
        (MvPolynomial.jacobianIdeal (definingPoly (genericFourPlanesCentral K))) := by
  rw [isIrrelevantSaturated_jacobianIdeal_iff_isFreeCentral
    (Finset.card_pos.mp (by rw [card_genericFourPlanesCentral]; omega))]
  exact not_isFreeCentral_genericFourPlanesCentral K

/-- Concrete rational negative witness: the Jacobian ideal of `genericFourPlanesCentral ℚ` is not
irrelevant-saturated. -/
theorem not_isIrrelevantSaturated_jacobianIdeal_genericFourPlanesCentral_rat :
    ¬ MvPolynomial.IsIrrelevantSaturated
        (MvPolynomial.jacobianIdeal (definingPoly (genericFourPlanesCentral ℚ))) :=
  not_isIrrelevantSaturated_jacobianIdeal_genericFourPlanesCentral ℚ

end Witnesses

end HyperplaneArrangement
