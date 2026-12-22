/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Finite Projective Point Sets and Zero-Dimensional Homogeneous Ideals

Foundations for finite point sets and zero-dimensional closed subschemes in
$\mathbb{P}^n_K = \mathrm{Proj}\,K[X_0, \dots, X_n]$:
1. Homogeneous point-evaluation ideals `homogEvalIdeal v` of coordinate vectors `v : σ → K`,
   together with scaling invariance, primality, and irrelevant saturation.
2. Projective Lagrange interpolation, exact Hilbert function values in degrees `m` with
   `r ≤ m + 1`, and homogeneous colon ideals for finite pairwise non-proportional point sets.
3. Classification of radical, saturated homogeneous ideals of eventually constant Hilbert function
   over algebraically closed fields as intersections of homogeneous point-evaluation ideals, plus
   concrete witnesses over `ℚ`.

## Main declarations

* `MvPolynomial.homogEvalIdeal`, `MvPolynomial.homogEvalIdeal_def`,
  `MvPolynomial.mem_homogEvalIdeal_iff`, `MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous`,
  `MvPolynomial.homogEvalIdeal_smul`, `MvPolynomial.isPrime_homogEvalIdeal`,
  `MvPolynomial.isSaturated_homogEvalIdeal`
* `MvPolynomial.hilbertFun_iInf_homogEvalIdeal_le`,
  `MvPolynomial.hilbertFun_iInf_homogEvalIdeal_eq_of_ge`, `MvPolynomial.colon_iInf_homogEvalIdeal`,
  `MvPolynomial.colon_iInf_homogEvalIdeal_eq_self_iff`
* `MvPolynomial.exists_points_of_isRadical_isSaturated_hilbertFun_eventually_eq`
* `MvPolynomial.hilbertFun_twoPoints_projLine_rat`,
  `MvPolynomial.colon_twoPoints_projLine_rat_eq_self`

## References

* Meghana Bhat, Ronnie Sebastian, *On the variety of sum of powers of certain complete
  intersection forms*, arXiv:2610.21544 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Homogeneous point-evaluation ideals -/

section HomogEvalIdeal

/-- The homogeneous vanishing ideal of a coordinate vector `v : σ → K`, consisting of all
polynomials every homogeneous component of which vanishes at `v`. -/
noncomputable def homogEvalIdeal {σ K : Type*} [CommSemiring K] (v : σ → K) :
    HomogeneousIdeal (homogeneousSubmodule σ K) where
  carrier := {p | ∀ d, eval v (homogeneousComponent d p) = 0}
  add_mem' ha hb d := by simp [ha d, hb d]
  zero_mem' d := by simp
  smul_mem' c x hx d := by
    change eval v (homogeneousComponent d (c * x)) = 0
    rw [homogeneousComponent_mul, map_sum]
    exact Finset.sum_eq_zero fun ij _ ↦ by simp [hx ij.2]
  is_homogeneous' d p hp d' := by
    change eval v (homogeneousComponent d'
      ((_root_.DirectSum.decompose (homogeneousSubmodule σ K) p d : homogeneousSubmodule σ K d) :
        MvPolynomial σ K)) = 0
    erw [decomposition.decompose'_apply]
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d p)]
    split_ifs with h <;> [exact h ▸ hp d'; simp]

theorem homogEvalIdeal_def {σ K : Type*} [CommSemiring K] (v : σ → K) :
    (homogEvalIdeal v).toIdeal.carrier = {p | ∀ d, eval v (homogeneousComponent d p) = 0} := rfl

@[simp, grind =]
theorem mem_homogEvalIdeal_iff {σ K : Type*} [CommSemiring K] (v : σ → K)
    {p : MvPolynomial σ K} :
    p ∈ homogEvalIdeal v ↔ ∀ d, eval v (homogeneousComponent d p) = 0 := Iff.rfl

/-- A homogeneous polynomial lies in `homogEvalIdeal v` iff it vanishes at `v`. -/
theorem mem_homogEvalIdeal_iff_of_isHomogeneous {σ K : Type*} [CommSemiring K] (v : σ → K)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ homogEvalIdeal v ↔ eval v p = 0 := by
  rw [mem_homogEvalIdeal_iff]
  refine ⟨fun h ↦ by simpa [homogeneousComponent_eq_self hp] using h d, fun h d' ↦ ?_⟩
  rw [homogeneousComponent_of_mem hp]; split_ifs <;> simp [h]

/-- Scaling `v` by a nonzero scalar `c` leaves `homogEvalIdeal v` unchanged over a domain. -/
theorem homogEvalIdeal_smul {σ K : Type*} [CommRing K] [IsDomain K] (v : σ → K)
    {c : K} (hc : c ≠ 0) : homogEvalIdeal (c • v) = homogEvalIdeal v := by
  ext p; simp only [HomogeneousIdeal.mem_iff, mem_homogEvalIdeal_iff]
  exact forall_congr' fun d ↦ by
    rw [(homogeneousComponent_isHomogeneous d p).eval_smul c v, mul_eq_zero,
      or_iff_right (pow_ne_zero d hc)]

/-- Over an integral domain `K`, `homogEvalIdeal v` is a prime ideal for every `v : σ → K`. -/
theorem isPrime_homogEvalIdeal {σ K : Type*} [CommRing K] [IsDomain K] (v : σ → K) :
    (homogEvalIdeal v).toIdeal.IsPrime := by
  classical
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : MvPolynomial σ K) ∈ homogEvalIdeal v := by
      rw [← HomogeneousIdeal.mem_iff, htop]; exact Submodule.mem_top
    simpa using (mem_homogEvalIdeal_iff_of_isHomogeneous v (isHomogeneous_one σ K)).mp h1
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨ha, hb⟩
    have ha' : ∃ d, eval v (homogeneousComponent d a) ≠ 0 := not_forall.mp ha
    have hb' : ∃ d, eval v (homogeneousComponent d b) ≠ 0 := not_forall.mp hb
    let d₁ := Nat.find ha'; let d₂ := Nat.find hb'
    have hab_d : eval v (homogeneousComponent (d₁ + d₂) (a * b)) = 0 :=
      (mem_homogEvalIdeal_iff v).mp hab (d₁ + d₂)
    rw [homogeneousComponent_mul, map_sum, Finset.sum_eq_single (d₁, d₂)] at hab_d
    · rw [map_mul] at hab_d; exact mul_ne_zero (Nat.find_spec ha') (Nat.find_spec hb') hab_d
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij; rw [map_mul]
      by_cases hi : i < d₁
      · rw [not_not.mp (Nat.find_min ha' hi), zero_mul]
      · have hj : j < d₂ := by
          have : i ≠ d₁ ∨ j ≠ d₂ := by
            by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          omega
        rw [not_not.mp (Nat.find_min hb' hj), mul_zero]
    · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

/-- For any nonzero vector `v : σ → K` over an integral domain `K`, `homogEvalIdeal v` is a
saturated homogeneous ideal. -/
theorem isSaturated_homogEvalIdeal {σ K : Type*} [CommRing K] [IsDomain K]
    {v : σ → K} (hv : v ≠ 0) : (homogEvalIdeal v).IsSaturated := by
  rw [← HomogeneousIdeal.not_irrelevant_le_iff_isSaturated (hP := isPrime_homogEvalIdeal v)]
  intro hle; obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hXi : (X i : MvPolynomial σ K) ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule σ K) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    change ((_root_.DirectSum.decompose (homogeneousSubmodule σ K) (X i) 0 :
      homogeneousSubmodule σ K 0) : MvPolynomial σ K) = 0
    erw [decomposition.decompose'_apply]
    rw [homogeneousComponent_of_mem (isHomogeneous_X K i)]
    simp
  have hmem := (mem_homogEvalIdeal_iff_of_isHomogeneous v (isHomogeneous_X K i)).mp (hle hXi)
  exact hi (by simpa using hmem)

end HomogEvalIdeal

/-! ### 2. Projective Lagrange interpolation, Hilbert function, and colon ideals -/

section FinitePoints

variable {K : Type*} [Field K] {n r : ℕ}

private lemma exists_linearForm_sep {u w : Fin (n + 1) → K}
    (hu : u ≠ 0) (hw : w ≠ 0) (hsep : ¬ ∃ c : K, u = c • w) :
    ∃ L : MvPolynomial (Fin (n + 1)) K, L.IsHomogeneous 1 ∧ eval u L ≠ 0 ∧ eval w L = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hex : ∃ b : Fin (n + 1), w b * u a - w a * u b ≠ 0 := by
    by_contra h; push Not at h
    have hwa : w a ≠ 0 := fun hwa0 ↦ hw (by
      ext b; have hb := h b
      rw [hwa0, zero_mul, sub_zero, mul_eq_zero] at hb; exact hb.resolve_right ha)
    refine hsep ⟨u a / w a, ?_⟩; ext b; have hb := sub_eq_zero.mp (h b)
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hwa]
    rw [mul_comm (u b), mul_comm (u a), hb]
  obtain ⟨b, hb⟩ := hex
  exact ⟨C (w b) * X a - C (w a) * X b,
    ((isHomogeneous_X K a).C_mul (w b)).sub ((isHomogeneous_X K b).C_mul (w a)),
    by simpa using hb, by simp [mul_comm]⟩

private lemma exists_lagrange_form {v : Fin r → (Fin (n + 1) → K)}
    (hv : ∀ i, v i ≠ 0) (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j)
    {m : ℕ} (hm : r ≤ m + 1) (i : Fin r) :
    ∃ P : MvPolynomial (Fin (n + 1)) K,
      P.IsHomogeneous m ∧ eval (v i) P = 1 ∧ ∀ j : Fin r, j ≠ i → eval (v j) P = 0 := by
  classical
  choose L hL_hom hL_i hL_j using fun j (hji : j ≠ i) ↦
    exists_linearForm_sep (hv i) (hv j) (hsep i j hji.symm)
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (hv i)
  let Q : MvPolynomial (Fin (n + 1)) K :=
    X a₀ ^ (m - (r -
        1)) * ∏ j ∈ (Finset.univ.erase i).attach, L j.val (Finset.ne_of_mem_erase j.property)
  have hprod_hom : (∏ j ∈ (Finset.univ.erase i).attach,
      L j.val (Finset.ne_of_mem_erase j.property)).IsHomogeneous (r - 1) := by
    have hcard : #(Finset.univ.erase i).attach = r - 1 := by
      rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    simpa [hcard] using IsHomogeneous.prod ((Finset.univ.erase i).attach)
      (fun j ↦ L j.val (Finset.ne_of_mem_erase j.property)) (fun _ ↦ 1)
      (fun j _ ↦ hL_hom j.val (Finset.ne_of_mem_erase j.property))
  have hQ_hom : Q.IsHomogeneous m := by
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Fin.pos i).ne'
    simpa [Q, show (m - (r - 1)) + (r - 1) = m by omega] using
      (isHomogeneous_X_pow a₀ (m - (r - 1))).mul hprod_hom
  have hQ_i : eval (v i) Q ≠ 0 := by
    simp only [Q, map_mul, map_pow, eval_X, map_prod]
    exact mul_ne_zero (pow_ne_zero _ ha₀)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL_i j.val (Finset.ne_of_mem_erase j.property))
  refine ⟨C (eval (v i) Q)⁻¹ * Q, hQ_hom.C_mul _, by simp [inv_mul_cancel₀ hQ_i], fun j hji ↦ ?_⟩
  have hQj : eval (v j) Q = 0 := by
    simp only [Q, map_mul, map_pow, eval_X, map_prod]
    rw [Finset.prod_eq_zero
      (Finset.mem_attach _ ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩) (hL_j j hji),
      mul_zero]
  simp [hQj]

private noncomputable def evalHomogLinearMap (v : Fin r → (Fin (n + 1) → K)) (m : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) K m →ₗ[K] (Fin r → K) where
  toFun p i := eval (v i) p.val
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp [Algebra.smul_def]

private lemma ker_evalHomogLinearMap (v : Fin r → (Fin (n + 1) → K)) (m : ℕ) :
    LinearMap.ker (evalHomogLinearMap v m) =
      ((⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal).restrictScalars K).comap
        (homogeneousSubmodule (Fin (n + 1)) K m).subtype := by
  ext ⟨p, hp⟩
  have hhp : p.IsHomogeneous m := hp
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.restrictScalars_mem, Ideal.mem_iInf]
  exact ⟨fun h i ↦ (mem_homogEvalIdeal_iff_of_isHomogeneous (v i) hhp).mpr (congr_fun h i),
    fun h ↦ by ext i; exact (mem_homogEvalIdeal_iff_of_isHomogeneous (v i) hhp).mp (h i)⟩

/-- For any family of `r` vectors `v : Fin r → (Fin (n + 1) → K)`, the Hilbert function of the
intersection `⨅ i, (homogEvalIdeal (v i)).toIdeal` is bounded above by `r` in every degree `m`. -/
theorem hilbertFun_iInf_homogEvalIdeal_le (v : Fin r → (Fin (n + 1) → K)) (m : ℕ) :
    hilbertFun K n (⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal) m ≤ r := by
  change Module.finrank K _ ≤ r
  rw [← ker_evalHomogLinearMap v m,
    LinearEquiv.finrank_eq (evalHomogLinearMap v m).quotKerEquivRange]
  exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])

/-- **Projective Lagrange interpolation**: for `r` nonzero pairwise non-proportional vectors
`v : Fin r → (Fin (n + 1) → K)`, the Hilbert function of `⨅ i, (homogEvalIdeal (v i)).toIdeal`
equals `r` in every degree `m` with `r ≤ m + 1`. -/
theorem hilbertFun_iInf_homogEvalIdeal_eq_of_ge {v : Fin r → (Fin (n + 1) → K)}
    (hv : ∀ i, v i ≠ 0) (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j)
    {m : ℕ} (hm : r ≤ m + 1) :
    hilbertFun K n (⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal) m = r := by
  classical
  change Module.finrank K _ = r
  rw [← ker_evalHomogLinearMap v m,
    LinearEquiv.finrank_eq (evalHomogLinearMap v m).quotKerEquivRange]
  have hrange : LinearMap.range (evalHomogLinearMap v m) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    have hex : ∀ i : Fin r, ∃ P : homogeneousSubmodule (Fin (n + 1)) K m,
        evalHomogLinearMap v m P = Pi.single i (1 : K) := fun i ↦ by
      obtain ⟨P, hP_hom, hP_i, hP_j⟩ := exists_lagrange_form hv hsep hm i
      refine ⟨⟨P, hP_hom⟩, ?_⟩; ext j
      by_cases hji : j = i
      · subst hji; simp [evalHomogLinearMap, hP_i]
      · simp [evalHomogLinearMap, Pi.single_eq_of_ne hji, hP_j j hji]
    choose P hP using hex
    refine ⟨∑ i : Fin r, w i • P i, ?_⟩
    rw [map_sum]; simp_rw [map_smul, hP]; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Colon of an intersection of point-evaluation ideals by a homogeneous form `h` removes
precisely those points at which `h` vanishes. -/
theorem colon_iInf_homogEvalIdeal (v : Fin r → (Fin (n + 1) → K))
    {h : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hh : h.IsHomogeneous d) :
    (⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal).colon {h} =
      ⨅ (i : Fin r) (_ : eval (v i) h ≠ 0), (homogEvalIdeal (v i)).toIdeal := by
  classical
  ext p; simp only [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [(isPrime_homogEvalIdeal (v i)).mul_mem_iff_mem_or_mem]
  have hh_iff := mem_homogEvalIdeal_iff_of_isHomogeneous (v i) hh
  exact ⟨fun h' hne ↦ h'.elim id fun hh_mem ↦ (hne (hh_iff.mp hh_mem)).elim,
    fun hp ↦ if h0 : eval (v i) h = 0 then Or.inr (hh_iff.mpr h0) else Or.inl (hp h0)⟩

/-- For `r` nonzero pairwise non-proportional vectors `v : Fin r → (Fin (n + 1) → K)` and a
homogeneous form `h`, the colon ideal `(I_v : h)` equals `I_v` if and only if `h` does not vanish
at any of the points `v i`. -/
theorem colon_iInf_homogEvalIdeal_eq_self_iff {v : Fin r → (Fin (n + 1) → K)}
    (hv : ∀ i, v i ≠ 0) (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j)
    {h : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hh : h.IsHomogeneous d) :
    (⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal).colon {h} =
        ⨅ i : Fin r, (homogEvalIdeal (v i)).toIdeal ↔
      ∀ i : Fin r, eval (v i) h ≠ 0 := by
  rw [colon_iInf_homogEvalIdeal v hh]
  refine ⟨fun heq i hzero ↦ ?_, fun hall ↦ by simp [hall]⟩
  obtain ⟨P, hP_hom, hP_i, hP_j⟩ := exists_lagrange_form hv hsep (by omega : r ≤ (r - 1) + 1) i
  have hP_lhs : P ∈ ⨅ (j : Fin r) (_ : eval (v j) h ≠ 0), (homogEvalIdeal (v j)).toIdeal := by
    simp only [Ideal.mem_iInf]
    exact fun j hj ↦ (mem_homogEvalIdeal_iff_of_isHomogeneous (v j) hP_hom).mpr
      (hP_j j fun h' ↦ hj (h' ▸ hzero))
  rw [heq] at hP_lhs
  exact one_ne_zero (hP_i.symm.trans
    ((mem_homogEvalIdeal_iff_of_isHomogeneous (v i) hP_hom).mp (Ideal.mem_iInf.mp hP_lhs i)))

end FinitePoints

/-! ### 3. Reduced 0-dimensional ideal classification over algebraically closed fields -/

section ZeroDimClassification

/-- Given a finite set of minimal primes of `I` and one minimal prime `P`, there is an element `u`
lying in all other minimal primes of `I` but outside `P`. -/
protected lemma exists_mem_other_minimalPrimes_notMem {R : Type*} [CommRing R]
    {I P : Ideal R} (hP : P ∈ I.minimalPrimes) (hfin : I.minimalPrimes.Finite) :
    ∃ u : R, (∀ Q ∈ hfin.toFinset.erase P, u ∈ Q) ∧ u ∉ P := by
  classical
  by_contra h; push Not at h
  have hinf : (hfin.toFinset.erase P).inf id ≤ P := fun u hu ↦
    h u fun Q hQ ↦ (Finset.inf_le (f := id) hQ) hu
  obtain ⟨Q, hQ, hQP⟩ := hP.1.1.prod_le.mp (Ideal.prod_le_inf.trans hinf)
  have hQmin : Q ∈ I.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ)
  exact (Finset.ne_of_mem_erase hQ) (le_antisymm hQP (hP.2 hQmin.1 hQP))

/-- The irrelevant ideal of `K[X_0, ..., X_n]` is contained in the ideal generated by the
variables `X_i`. -/
protected lemma irrelevant_le_span_X {K : Type*} [Field K] {n : ℕ} :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K)).toIdeal ≤
      Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi p hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hp1 : p ∈ homogeneousSubmodule (Fin (n + 1)) K 1 ^ (k + 1) := by
    rwa [homogeneousSubmodule_one_pow]
  rw [_root_.pow_succ] at hp1
  refine Submodule.mul_induction_on hp1 (fun u _ v hv ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
  rw [homogeneousSubmodule_one_eq_span_X] at hv
  refine Ideal.mul_mem_left _ u (Submodule.span_induction (fun _ hx ↦ Ideal.subset_span hx)
    (zero_mem _) (fun _ _ _ _ ↦ add_mem)
    (fun r _ _ ha ↦ by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha) hv)

/-- If the dehomogenization of a homogeneous polynomial `q` at `X_k` lies in the dehomogenized
ideal of `J`, then `X_k ^ N * q ∈ J` for some `N`. -/
protected lemma exists_X_pow_mul_mem_of_dehomogenize_mem {K : Type*} [Field K] {n : ℕ}
    (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)) (k : Fin (n + 1))
    {d : ℕ} {q : MvPolynomial (Fin (n + 1)) K} (hq : q.IsHomogeneous d)
    (hmem : TauCeti.dehomogenize k q ∈ J.toIdeal.map (TauCeti.dehomogenize (R := K) k)) :
    ∃ N : ℕ, X k ^ N * q ∈ J.toIdeal := by
  have hq_piece : Ideal.Quotient.mk J.toIdeal q ∈ J.quotientGrading (d • 1) := by
    simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece
      (homogeneousSubmodule (Fin (n + 1)) K) J.toIdeal ((mem_homogeneousSubmodule d q).mpr hq)
  have haway0 : HomogeneousLocalization.Away.mk J.quotientGrading
      (J.mk_X_mem_quotientGrading k) d (Ideal.Quotient.mk J.toIdeal q) hq_piece = 0 := by
    apply (J.awayEquivDehomogenize k).injective
    rw [map_zero, HomogeneousIdeal.awayEquivDehomogenize_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hval0 := congrArg HomogeneousLocalization.val haway0
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff] at hval0
  rcases hval0 with ⟨⟨_, N, rfl⟩, hce⟩
  exact ⟨N, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]; exact hce⟩

private lemma exists_homogEvalIdeal_eq_of_isPrime_relevant {K : Type*} [Field K] [IsAlgClosed K]
    {n M B : ℕ} (P : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K))
    [hP_prime : P.toIdeal.IsPrime]
    (hP_rel : ¬ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) ≤ P)
    (hB : ∀ m ≥ M, hilbertFun K n P.toIdeal m ≤ B) :
    ∃ v : Fin (n + 1) → K, v ≠ 0 ∧ P = homogEvalIdeal v := by
  classical
  have hex_k : ∃ k : Fin (n + 1), X k ∉ P.toIdeal := by
    by_contra hall; push Not at hall
    exact hP_rel (MvPolynomial.irrelevant_le_span_X.trans
      (Ideal.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ hall k))
  obtain ⟨k, hk⟩ := hex_k
  let Pk : Ideal (MvPolynomial (Fin n) K) := P.toIdeal.map (TauCeti.dehomogenize (R := K) k)
  let Qk := MvPolynomial (Fin n) K ⧸ Pk
  have hdom_P : IsDomain (MvPolynomial (Fin (n + 1)) K ⧸ P.toIdeal) :=
    (Ideal.Quotient.isDomain_iff_prime P.toIdeal).mpr hP_prime
  have hXk_ne : Ideal.Quotient.mk P.toIdeal (X k) ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hdom_loc : IsDomain (Localization.Away (Ideal.Quotient.mk P.toIdeal (X k))) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (Ideal.Quotient.mk P.toIdeal (X k))) _ (by
        rintro _ ⟨j, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j hXk_ne))
  have hdom_away : IsDomain (HomogeneousLocalization.Away P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (X k))) :=
    Function.Injective.isDomain (algebraMap _ _) (HomogeneousLocalization.val_injective _)
  have hdom_Qk : IsDomain Qk := (P.awayEquivDehomogenize k).toRingEquiv.isDomain_iff.mp hdom_away
  have hfin_Qk : Module.Finite K Qk := by
    let b := Module.Basis.ofVectorSpace K Qk; by_contra hnot
    have : Infinite (Module.Basis.ofVectorSpaceIndex K Qk) :=
      not_finite_iff_infinite.mp fun _ ↦ hnot (Module.Finite.of_basis b)
    let ι : Fin (B + 1) ↪ Module.Basis.ofVectorSpaceIndex K Qk :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin (B + 1) ↪ ℕ).trans (Infinite.natEmbedding _)
    have hf : LinearIndependent K (b ∘ ι) := b.linearIndependent.comp ι ι.injective
    choose g hg using fun j : Fin (B + 1) ↦ Ideal.Quotient.mk_surjective (b (ι j))
    let m : ℕ := max M (Finset.univ.sup fun j : Fin (B + 1) ↦ (g j).totalDegree)
    choose h hh_hom hh_deh using fun j : Fin (B + 1) ↦
      TauCeti.exists_isHomogeneous_dehomogenize_eq k
        ((Finset.le_sup (f := fun j : Fin (B + 1) ↦ (g j).totalDegree) (Finset.mem_univ j)).trans
          (le_max_right M _))
    let A := homogeneousSubmodule (Fin (n + 1)) K m
    let Pm := (P.toIdeal.restrictScalars K).comap A.subtype
    let u : Fin (B + 1) → A ⧸ Pm := fun j ↦ Submodule.Quotient.mk ⟨h j, hh_hom j⟩
    have : Module.Finite K A := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (n + 1)) K m)
    have : Module.Finite K (A ⧸ Pm) := Module.Finite.of_surjective Pm.mkQ Pm.mkQ_surjective
    have hli_u : LinearIndependent K u := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hmem : ∑ j : Fin (B + 1), C (c j) * h j ∈ P.toIdeal := by
        have hmk : Pm.mkQ ⟨∑ j : Fin (B + 1), C (c j) * h j,
            IsHomogeneous.sum _ _ _ fun j _ ↦ (hh_hom j).C_mul (c j)⟩ = 0 := by
          rw [← hc, show (⟨∑ j : Fin (B + 1), C (c j) * h j,
              IsHomogeneous.sum _ _ _ fun j _ ↦ (hh_hom j).C_mul (c j)⟩ : A) =
              ∑ j : Fin (B + 1), c j • (⟨h j, hh_hom j⟩ : A) by ext1; simp [Algebra.smul_def],
            map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
        exact (Submodule.Quotient.mk_eq_zero Pm).mp hmk
      have hdeh : ∑ j : Fin (B + 1), C (c j) * g j ∈ Pk := by
        have h1 : TauCeti.dehomogenize (R := K) k (∑ j : Fin (B + 1), C (c j) * h j) ∈ Pk :=
          Ideal.mem_map_of_mem _ hmem
        simpa [map_sum, map_mul, hh_deh] using h1
      refine Fintype.linearIndependent_iff.mp hf c ?_
      have hmk := Ideal.Quotient.eq_zero_iff_mem.mpr hdeh
      rw [map_sum] at hmk; convert hmk using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hg j, Function.comp_apply, Algebra.smul_def (R := K) (A := Qk)]; rfl
    have hcard_le : B + 1 ≤ hilbertFun K n P.toIdeal m := by
      change B + 1 ≤ Module.finrank K (A ⧸ Pm)
      simpa using hli_u.fintype_card_le_finrank
    have := hB m (le_max_left _ _); omega
  let : Field Qk := ((Algebra.IsIntegral.isField_iff_isField (R := K) (S := Qk)
    (RingHom.injective (algebraMap K Qk))).mp (Field.toIsField K)).toField
  choose a ha using fun j : Fin n ↦
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Qk)).2
      (Ideal.Quotient.mk Pk (X j))
  let v : Fin (n + 1) → K := k.insertNth 1 a
  have h_eval_mk : ∀ q : MvPolynomial (Fin n) K,
      Ideal.Quotient.mk Pk q = algebraMap K Qk (eval a q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; rfl
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p j hp => simp [hp, ha j]
  refine ⟨v, fun h0 ↦ by have := congr_fun h0 k; simp [v] at this, ?_⟩
  have hcomp : ∀ (d : ℕ) (q : MvPolynomial (Fin (n + 1)) K), q.IsHomogeneous d →
      (q ∈ P.toIdeal ↔ eval v q = 0) := fun d q hq ↦ ⟨fun hqP ↦ by
    have h0 : algebraMap K Qk (eval a (TauCeti.dehomogenize k q)) = 0 := by
      rw [← h_eval_mk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ hqP
    rw [TauCeti.eval_dehomogenize] at h0
    exact (RingHom.injective (algebraMap K Qk)) (h0.trans (map_zero _).symm), fun hqv ↦ by
    have hqPk : TauCeti.dehomogenize k q ∈ Pk := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, h_eval_mk, TauCeti.eval_dehomogenize]; simp [v, hqv]
    obtain ⟨N, hpow⟩ := MvPolynomial.exists_X_pow_mul_mem_of_dehomogenize_mem P k hq hqPk
    exact (hP_prime.mul_mem_iff_mem_or_mem.mp hpow).resolve_left
      fun hpowP ↦ hk (hP_prime.mem_of_pow_mem N hpowP)⟩
  ext p; simp only [HomogeneousIdeal.mem_iff]
  exact ⟨fun hp d ↦ (hcomp d _ (homogeneousComponent_isHomogeneous d p)).mp
      (homogeneousComponent_mem_of_mem P.isHomogeneous hp d),
    fun hp ↦ by
      rw [← sum_homogeneousComponent p]
      exact P.toIdeal.sum_mem fun d _ ↦
        (hcomp d _ (homogeneousComponent_isHomogeneous d p)).mpr (hp d)⟩

/-- **Classification of reduced saturated 0-dimensional ideals over algebraically closed fields**:
if `I` is a radical, saturated homogeneous ideal of `K[X_0, ..., X_n]` over `[IsAlgClosed K]`
whose Hilbert function is eventually constant equal to `B`, then `I` is the intersection of the
homogeneous point-evaluation ideals of `B` nonzero pairwise non-proportional vectors in
`K^{n+1}`. -/
theorem exists_points_of_isRadical_isSaturated_hilbertFun_eventually_eq
    {K : Type*} [Field K] [IsAlgClosed K] {n B : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K))
    (hrad : I.toIdeal.IsRadical) (hsat : I.IsSaturated)
    (hhilb : ∃ M : ℕ, ∀ m ≥ M, hilbertFun K n I.toIdeal m = B) :
    ∃ v : Fin B → (Fin (n + 1) → K),
      (∀ i, v i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j) ∧
      I.toIdeal = ⨅ i : Fin B, (homogEvalIdeal (v i)).toIdeal := by
  classical
  obtain ⟨M, hM⟩ := hhilb
  have hfin : I.toIdeal.minimalPrimes.Finite := I.toIdeal.finite_minimalPrimes_of_isNoetherianRing
  let S : Finset (Ideal (MvPolynomial (Fin (n + 1)) K)) := hfin.toFinset
  have hI_eq_inf : I.toIdeal = ⨅ P ∈ S, P := by
    rw [← hrad.radical, ← Ideal.sInf_minimalPrimes, sInf_eq_iInf]
    exact iInf_congr fun P ↦ iInf_congr_Prop hfin.mem_toFinset.symm fun _ ↦ rfl
  have hP_data : ∀ P ∈ S, ∃ v : Fin (n + 1) → K, v ≠ 0 ∧ P = (homogEvalIdeal v).toIdeal := by
    intro P hPS
    have hPmin : P ∈ I.toIdeal.minimalPrimes := hfin.mem_toFinset.mp hPS
    have : P.IsPrime := hPmin.1.1
    let Ph : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
      ⟨P, I.isHomogeneous.isHomogeneous_of_mem_minimalPrimes hPmin⟩
    have hPrel : ¬ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) ≤ Ph := by
      intro hle
      obtain ⟨u, hu_other, hu_notP⟩ := MvPolynomial.exists_mem_other_minimalPrimes_notMem hPmin hfin
      have hu_sat : u ∈ I.toIdeal := hsat fun g hg ↦ by
        change g * u ∈ I.toIdeal; rw [hI_eq_inf]; simp only [Ideal.mem_iInf]; intro Q hQS
        by_cases hQP : Q = P
        · rw [hQP]; exact Ideal.mul_mem_right u P (hle hg)
        · exact Q.mul_mem_left g (hu_other Q (Finset.mem_erase.mpr ⟨hQP, hQS⟩))
      exact hu_notP (hPmin.1.2 hu_sat)
    obtain ⟨v, hv0, hv_eq⟩ := exists_homogEvalIdeal_eq_of_isPrime_relevant Ph hPrel
      (fun m hm ↦ (hilbertFun_anti hPmin.1.2 m).trans_eq (hM m hm))
    exact ⟨v, hv0, congrArg HomogeneousIdeal.toIdeal hv_eq⟩
  let r := S.card; let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  choose v_fn hv_ne hv_eq using fun i : Fin r ↦ hP_data (e i).val (e i).property
  have hv_sep : ∀ i j : Fin r, i ≠ j → ¬ ∃ c : K, v_fn i = c • v_fn j := by
    rintro i j hij ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hv_ne i (by rw [hc, h0, zero_smul])
    have heq_sub : e i = e j :=
      Subtype.ext (by rw [hv_eq i, hv_eq j, hc, homogEvalIdeal_smul _ hc0])
    exact hij (e.injective heq_sub)
  have hI_iInf : I.toIdeal = ⨅ i : Fin r, (homogEvalIdeal (v_fn i)).toIdeal := by
    rw [hI_eq_inf]
    refine le_antisymm (le_iInf fun i ↦ hv_eq i ▸ iInf₂_le (e i).val (e i).property)
      (le_iInf₂ fun P hPS ↦ ?_)
    have := iInf_le (fun i : Fin r ↦ (homogEvalIdeal (v_fn i)).toIdeal) (e.symm ⟨P, hPS⟩)
    rwa [← hv_eq (e.symm ⟨P, hPS⟩), e.apply_symm_apply] at this
  have hrB : r = B := by
    have h1 := hM (max M r) (le_max_left _ _)
    have h2 : hilbertFun K n I.toIdeal (max M r) = r := by
      rw [hI_iInf]; exact hilbertFun_iInf_homogEvalIdeal_eq_of_ge hv_ne hv_sep (by omega)
    exact h2.symm.trans h1
  subst hrB
  exact ⟨v_fn, hv_ne, hv_sep, hI_iInf⟩

end ZeroDimClassification

/-! ### 4. Concrete `[Nontrivial]` witnesses over `ℚ` -/

section Witnesses

private lemma twoPoints_projLine_rat_valid :
    let v : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1]]
    (∀ i, v i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ ∃ c : ℚ, v i = c • v j) := by
  refine ⟨fun i ↦ by fin_cases i <;> intro h0 <;> [exact one_ne_zero (congr_fun h0 0);
      exact one_ne_zero (congr_fun h0 1)], fun i j hij ⟨c, hc⟩ ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h0 := congr_fun hc 0; simp at h0
  · have h1 := congr_fun hc 1; simp at h1
  · exact hij rfl

/-- Over `ℚ`, the two standard coordinate points `[1 : 0]` and `[0 : 1]` in `ℙ¹_ℚ` form a
pair of nonzero non-proportional vectors whose vanishing ideal has Hilbert function `2` in every
degree `m ≥ 1`. -/
theorem hilbertFun_twoPoints_projLine_rat {m : ℕ} (hm : 1 ≤ m) :
    let v : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1]]
    hilbertFun ℚ 1 (⨅ i : Fin 2, (homogEvalIdeal (v i)).toIdeal) m = 2 :=
  hilbertFun_iInf_homogEvalIdeal_eq_of_ge twoPoints_projLine_rat_valid.1
    twoPoints_projLine_rat_valid.2 (by omega)

/-- Over `ℚ`, the linear form `X 0 + X 1` does not vanish at either `[1 : 0]` or `[0 : 1]` in
`ℙ¹_ℚ`, so the colon of their intersection ideal by `X 0 + X 1` equals itself, whereas the colon
by `X 0` is strictly larger. -/
theorem colon_twoPoints_projLine_rat_eq_self :
    let v : Fin 2 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1]]
    let I := ⨅ i : Fin 2, (homogEvalIdeal (v i)).toIdeal
    I.colon {X 0 + X 1} = I ∧ I.colon {X 0} ≠ I := by
  have hsum_hom : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 :=
    (isHomogeneous_X ℚ 0).add (isHomogeneous_X ℚ 1)
  refine ⟨(colon_iInf_homogEvalIdeal_eq_self_iff twoPoints_projLine_rat_valid.1
      twoPoints_projLine_rat_valid.2 hsum_hom).mpr fun i ↦ by fin_cases i <;> simp,
    (colon_iInf_homogEvalIdeal_eq_self_iff twoPoints_projLine_rat_valid.1
      twoPoints_projLine_rat_valid.2 (isHomogeneous_X ℚ 0)).not.mpr fun h ↦ h 1 (by simp)⟩

end Witnesses

end MvPolynomial
