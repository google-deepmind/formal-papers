module

public import PaperLib.AlgebraicGeometry.LinearSystem.PencilLuroth

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Bertini's Theorem for Reducible Projective Linear Systems

This file establishes the partial-derivative vanishing submodule
`MvPolynomial.allPderivZeroSubmodule` (its Frobenius `p`-th power characterization and exact
dimension formula over fields of prime characteristic) and combines it with
`MvPolynomial.pencil_luroth_factorization` and prime-factor avoidance to prove Bertini's theorem
for reducible projective linear systems over algebraically closed fields, together with concrete
sharpness witnesses over `AlgebraicClosure ℚ` and `AlgebraicClosure (ZMod 2)`.

## Main declarations

* `MvPolynomial.allPderivZeroSubmodule`, `MvPolynomial.allPderivZeroSubmodule_def`,
  `MvPolynomial.mem_allPderivZeroSubmodule_iff`: degree-`d` forms with all partial derivatives zero.
* `MvPolynomial.exists_pderiv_ne_zero_of_not_ringChar_dvd`,
  `MvPolynomial.allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd`: nonvanishing of some partial
  derivative when `¬ ringChar K ∣ d`.
* `MvPolynomial.exists_pow_eq_of_forall_pderiv_eq_zero`,
  `MvPolynomial.exists_pow_eq_of_mem_allPderivZeroSubmodule`,
  `MvPolynomial.finrank_allPderivZeroSubmodule_eq`,
  `MvPolynomial.finrank_allPderivZeroSubmodule_le`,
  `MvPolynomial.finrank_allPderivZeroSubmodule_le_ite`,
  `MvPolynomial.not_irreducible_of_mem_allPderivZeroSubmodule`: Frobenius `p`-th power
  characterization, exact dimension `(n + d / p).choose n`, and reducibility for `d ≥ 2`.
* `MvPolynomial.finrank_le_add_one_of_forall_reducible_of_not_common_dvd`,
  `MvPolynomial.finrank_le_max_of_forall_reducible_of_not_common_dvd`,
  `MvPolynomial.finrank_le_ite_of_forall_reducible_of_not_common_dvd`: Bertini's theorem for
  fixed-component-free reducible linear systems over algebraically closed fields.
* `MvPolynomial.finrank_le_choose_of_forall_reducible`,
  `MvPolynomial.exists_irreducible_mem_of_choose_lt_finrank`,
  `MvPolynomial.exists_irreducible_rep_mem_subspace_of_choose_lt_finrank`: unconditional
  `(n + d - 1).choose n` reducible-system bound and irreducible-member existence for `2 ≤ n` and
  `2 ≤ d`.
* `MvPolynomial.binaryFormSubmodule`, `MvPolynomial.binaryFormSubmodule_def`,
  `MvPolynomial.mem_binaryFormSubmodule_iff`, `MvPolynomial.binaryFormSubmodule_witness`,
  `MvPolynomial.allPderivZeroSubmodule_frob_witness`,
  `MvPolynomial.allPderivZeroSubmodule_frob_witness_two_four`,
  `MvPolynomial.allPderivZeroSubmodule_frob_witness_three_two`: tightness witnesses over
  `AlgebraicClosure ℚ` and `AlgebraicClosure (ZMod 2)`.

## References

* Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein, *Linear system of hypersurfaces passing
  through a Galois orbit*, arXiv:2310.10361 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial LinearAlgebra.Projectivization

namespace MvPolynomial

section AllPderivZero

/-- The `R`-submodule of degree-`d` homogeneous polynomials in `n + 1` variables all of whose
partial derivatives vanish. -/
def allPderivZeroSubmodule (R : Type*) [CommSemiring R] (n d : ℕ) :
    Submodule R (homogeneousSubmodule (Fin (n + 1)) R d) where
  carrier := {f | ∀ i : Fin (n + 1), pderiv i (f : MvPolynomial (Fin (n + 1)) R) = 0}
  zero_mem' i := by simp
  add_mem' {f₁ f₂} h₁ h₂ i := by simp [h₁ i, h₂ i]
  smul_mem' c {f} hf i := by
    change pderiv i ((c • f : homogeneousSubmodule (Fin (n + 1)) R d) :
      MvPolynomial (Fin (n + 1)) R) = 0
    rw [SetLike.val_smul, smul_eq_C_mul, pderiv_C_mul, hf i, mul_zero]

/-- Definitional carrier formula for `MvPolynomial.allPderivZeroSubmodule`. -/
theorem allPderivZeroSubmodule_def (R : Type*) [CommSemiring R] (n d : ℕ) :
    (allPderivZeroSubmodule R n d : Set (homogeneousSubmodule (Fin (n + 1)) R d)) =
      {f : homogeneousSubmodule (Fin (n + 1)) R d |
        ∀ i : Fin (n + 1), pderiv i (f : MvPolynomial (Fin (n + 1)) R) = 0} := rfl

/-- Membership characterization for `MvPolynomial.allPderivZeroSubmodule`. -/
@[simp, grind =]
theorem mem_allPderivZeroSubmodule_iff {R : Type*} [CommSemiring R] {n d : ℕ}
    {f : homogeneousSubmodule (Fin (n + 1)) R d} :
    f ∈ allPderivZeroSubmodule R n d ↔
      ∀ i : Fin (n + 1), pderiv i (f : MvPolynomial (Fin (n + 1)) R) = 0 := Iff.rfl

/-- Over a field `K`, if `¬ ringChar K ∣ d`, then every nonzero homogeneous polynomial of degree
`d` in `n + 1` variables has at least one nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_not_ringChar_dvd {K : Type*} [Field K] {n d : ℕ}
    (hd : ¬ ringChar K ∣ d) {f : homogeneousSubmodule (Fin (n + 1)) K d} (hf : f ≠ 0) :
    ∃ i : Fin (n + 1), pderiv i (f : MvPolynomial (Fin (n + 1)) K) ≠ 0 := by
  by_contra! hall
  have heuler := f.property.sum_X_mul_pderiv
  simp only [hall, mul_zero, Finset.sum_const_zero] at heuler
  rw [nsmul_eq_mul] at heuler
  have hd0 : (d : MvPolynomial (Fin (n + 1)) K) ≠ 0 := by
    rw [← C_eq_natCast]
    exact (map_ne_zero C).mpr fun h0 ↦ hd (ringChar.dvd h0)
  have hf0 : (f : MvPolynomial (Fin (n + 1)) K) = 0 :=
    (mul_eq_zero.mp heuler.symm).resolve_left hd0
  exact hf (Subtype.ext hf0)

/-- Over a field `K`, if `¬ ringChar K ∣ d`, then `allPderivZeroSubmodule K n d = ⊥`. -/
theorem allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd {K : Type*} [Field K] {n d : ℕ}
    (hd : ¬ ringChar K ∣ d) :
    allPderivZeroSubmodule K n d = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_not_ringChar_dvd hd hne
  exact hi (mem_allPderivZeroSubmodule_iff.mp hf i)

private lemma dvd_apply_of_forall_pderiv_eq_zero {K σ : Type*} [Field K] {p : ℕ} [CharP K p]
    {f : MvPolynomial σ K} (hf : ∀ i : σ, pderiv i f = 0) {s : σ →₀ ℕ} (hs : s ∈ f.support)
    (i : σ) : p ∣ s i := by
  classical
  by_cases hsi : s i = 0
  · simp [hsi]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hsi
  let m : σ →₀ ℕ := s - Finsupp.single i 1
  have hsub : m + Finsupp.single i 1 = s := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [m, hk]
    · simp [m, hj]
  have h0 : (pderiv i f).coeff m = 0 := by
    rw [hf i]
    rfl
  rw [coeff_pderiv, hsub] at h0
  have hmi : m i = k := by simp [m, hk]
  rw [hmi, ← Nat.cast_succ] at h0
  have hc0 : ((k + 1 : ℕ) : K) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (mem_support_iff.mp hs)
  rw [hk]
  exact (CharP.cast_eq_zero_iff K p (k + 1)).mp hc0

private lemma totalDegree_pow_of_ne_zero {K σ : Type*} [Field K] {g : MvPolynomial σ K}
    (hg : g ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    (g ^ m).totalDegree = m * g.totalDegree := by
  induction m with
  | zero => exact (hm rfl).elim
  | succ r ihr =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero r hg) hg, ihr hr0]
      ring

/-- Over a perfect field `K` of prime characteristic `p`, every polynomial `f` whose partial
derivatives all vanish is the `p`-th power of a polynomial `g`. -/
theorem exists_pow_eq_of_forall_pderiv_eq_zero {K σ : Type*} [Field K] [PerfectField K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] {f : MvPolynomial σ K}
    (hf : ∀ i : σ, pderiv i f = 0) :
    ∃ g : MvPolynomial σ K, g ^ p = f := by
  classical
  have : ExpChar K p := .prime hp.out
  let g : MvPolynomial σ K :=
    ∑ s ∈ f.support,
      monomial (s.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (f.coeff s))
  refine ⟨g, ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [monomial_pow, frobeniusEquiv_symm_pow_p]
  have hexp : p • s.mapRange (· / p) (Nat.zero_div p) = s := by
    ext i
    rw [smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (dvd_apply_of_forall_pderiv_eq_zero hf hs i)
  rw [hexp]

/-- Over a perfect field `K` of prime characteristic `p`, every nonzero member of
`allPderivZeroSubmodule K n d` forces `p ∣ d` and is the `p`-th power of a degree-`(d / p)`
homogeneous polynomial. -/
theorem exists_pow_eq_of_mem_allPderivZeroSubmodule {K : Type*} [Field K] [PerfectField K]
    {n d p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {f : homogeneousSubmodule (Fin (n + 1)) K d} (hf : f ∈ allPderivZeroSubmodule K n d)
    (hf0 : f ≠ 0) :
    p ∣ d ∧ ∃ g : homogeneousSubmodule (Fin (n + 1)) K (d / p),
      (g : MvPolynomial (Fin (n + 1)) K) ^ p = (f : MvPolynomial (Fin (n + 1)) K) := by
  have hf_ne : (f : MvPolynomial (Fin (n + 1)) K) ≠ 0 := Subtype.coe_injective.ne hf0
  obtain ⟨g, hgp⟩ := exists_pow_eq_of_forall_pderiv_eq_zero
    (mem_allPderivZeroSubmodule_iff.mp hf)
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf_ne (by rw [← hgp, hg0, zero_pow hp.out.ne_zero])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  have hg_hom : g.IsHomogeneous g.totalDegree := by
    have hmul_hom : (g * g ^ k).IsHomogeneous d := by
      rw [← pow_succ', hgp]
      exact f.property
    exact IsHomogeneous.of_mul_left hmul_hom (pow_ne_zero k hg_ne)
  have hdeg : (k + 1) * g.totalDegree = d := by
    rw [← totalDegree_pow_of_ne_zero hg_ne hp.out.ne_zero, hgp]
    exact f.property.totalDegree hf_ne
  have hpd : (k + 1) ∣ d := ⟨g.totalDegree, hdeg.symm⟩
  have hdeg_div : g.totalDegree = d / (k + 1) :=
    Nat.eq_div_of_mul_eq_right hp.out.ne_zero hdeg
  exact ⟨hpd, ⟨g, (mem_homogeneousSubmodule (d / (k + 1)) g).mpr (hdeg_div ▸ hg_hom)⟩, hgp⟩

/-- Over a perfect field `K` of prime characteristic `p`, every member of
`allPderivZeroSubmodule K n d` is reducible when `2 ≤ d`. -/
theorem not_irreducible_of_mem_allPderivZeroSubmodule {K : Type*} [Field K] [PerfectField K]
    {n d p : ℕ} [hp : Fact p.Prime] [CharP K p] (hd : 2 ≤ d)
    {f : homogeneousSubmodule (Fin (n + 1)) K d} (hf : f ∈ allPderivZeroSubmodule K n d) :
    ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K) := by
  by_cases hf0 : f = 0
  · rw [hf0, ZeroMemClass.coe_zero]
    exact not_irreducible_zero
  obtain ⟨hpd, g_sub, hgp⟩ := exists_pow_eq_of_mem_allPderivZeroSubmodule hf hf0
  let g : MvPolynomial (Fin (n + 1)) K := g_sub.val
  change g ^ p = (f : MvPolynomial (Fin (n + 1)) K) at hgp
  rw [← hgp]
  intro hirr
  have hg_ne : g ≠ 0 := fun hg0 ↦ hirr.ne_zero (by rw [hg0, zero_pow hp.out.ne_zero])
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp2
  have hfac : g ^ p = g * g ^ (k + 1) := by
    rw [hk]
    ring
  have hgu : ¬ IsUnit g := by
    rw [isUnit_iff_totalDegree_eq_zero hg_ne, g_sub.property.totalDegree hg_ne]
    have hpos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.out.pos
    omega
  exact (hirr.isUnit_or_isUnit hfac).elim hgu fun hu ↦
    hgu (isUnit_of_dvd_unit (dvd_pow_self g (by omega)) hu)

/-- Over any field `K` of prime characteristic `p` with `p ∣ d`, the Frobenius kernel
`allPderivZeroSubmodule K n d` has exact `K`-dimension `(n + d / p).choose n`. -/
theorem finrank_allPderivZeroSubmodule_eq {K : Type*} [Field K]
    (n : ℕ) {d p : ℕ} [hp : Fact p.Prime] [CharP K p] (hpd : p ∣ d) :
    Module.finrank K (allPderivZeroSubmodule K n d) = (n + d / p).choose n := by
  classical
  have : ExpChar K p := .prime hp.out
  let U := homogeneousSubmodule (Fin (n + 1)) K (d / p)
  let V := allPderivZeroSubmodule K n d
  let Idx := {s : Fin (n + 1) →₀ ℕ // s.degree = d / p}
  let eIdx : Idx ≃ (Finset.univ.finsuppAntidiag (d / p) : Finset (Fin (n + 1) →₀ ℕ)) :=
    Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  let _ : Fintype Idx := Fintype.ofEquiv _ eIdx.symm
  let bU : Module.Basis Idx K U := TauCeti.homogeneousMonomialBasis (d / p)
  let φ : Idx → V := fun s ↦
    ⟨⟨(bU s).val ^ p, by
      have hh := (bU s).property.pow p
      rwa [Nat.div_mul_cancel hpd] at hh⟩, fun i ↦ by
      change pderiv i ((bU s).val ^ p) = 0
      rw [TauCeti.coe_homogeneousMonomialBasis, monomial_pow, one_pow, pderiv_monomial,
        smul_apply, smul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, mul_zero,
        monomial_zero]⟩
  have hφ_coeff (s : Idx) (m : Fin (n + 1) →₀ ℕ) :
      ((φ s).val.val).coeff m = if p • s.val = m then 1 else 0 := by
    change ((bU s).val ^ p).coeff m = _
    rw [TauCeti.coe_homogeneousMonomialBasis, monomial_pow, one_pow, coeff_monomial]
    exact if_congr eq_comm rfl rfl
  have hφ_indep : LinearIndependent K φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun v : V ↦ (v.val : MvPolynomial (Fin (n + 1)) K).coeff (p • j.val)) hc
    rw [Submodule.coe_sum, Submodule.coe_sum, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply, coeff_sum] at h0
    have hsum :
        (∑ x : Idx, (((c x • φ x : V).val : homogeneousSubmodule _ K d).val).coeff (p • j.val)) =
        c j := by
      rw [Finset.sum_eq_single j]
      · rw [SetLike.val_smul, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, hφ_coeff,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
      · intro s _ hsj
        have hne : p • s.val ≠ p • j.val := fun heq ↦ hsj (Subtype.ext (Finsupp.ext fun k ↦ by
          have hk := DFunLike.congr_fun heq k
          simp only [smul_apply, smul_eq_mul] at hk
          exact Nat.eq_of_mul_eq_mul_left hp.out.pos hk))
        rw [SetLike.val_smul, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, hφ_coeff,
          ite_eq_right hne, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    exact hsum.symm.trans h0
  have hspan : ∀ v : V, v ∈ Submodule.span K (Set.range φ) := by
    intro v
    have hsupp : ∀ s ∈ v.val.val.support, ∃ t : Idx, p • t.val = s := by
      intro s hs
      let t : Fin (n + 1) →₀ ℕ := s.mapRange (· / p) (Nat.zero_div p)
      have hpt : p • t = s := by
        ext i
        rw [smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (dvd_apply_of_forall_pderiv_eq_zero v.property hs i)
      have ht_deg : t.degree = d / p := by
        have hs_deg : s.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact v.val.property (mem_support_iff.mp hs)
        have hmul_deg : p * t.degree = s.degree := by
          rw [← hpt, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
        exact Nat.eq_div_of_mul_eq_right hp.out.ne_zero (hmul_deg.trans hs_deg)
      exact ⟨⟨t, ht_deg⟩, hpt⟩
    have hv_eq : v = ∑ t : Idx, (v.val.val.coeff (p • t.val)) • φ t := by
      apply Subtype.ext
      apply Subtype.ext
      ext s
      rw [Submodule.coe_sum, Submodule.coe_sum, coeff_sum]
      by_cases hs : s ∈ v.val.val.support
      · obtain ⟨t₀, ht₀⟩ := hsupp s hs
        rw [Finset.sum_eq_single t₀]
        · rw [SetLike.val_smul, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, hφ_coeff,
            ite_eq_left ht₀, mul_one, ht₀]
        · intro t _ hne
          have hne' : p • t.val ≠ s := fun heq ↦ hne (Subtype.ext (Finsupp.ext fun k ↦ by
            have hk := DFunLike.congr_fun (heq.trans ht₀.symm) k
            simp only [smul_apply, smul_eq_mul] at hk
            exact Nat.eq_of_mul_eq_mul_left hp.out.pos hk))
          rw [SetLike.val_smul, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, hφ_coeff,
            ite_eq_right hne', mul_zero]
        · intro habs; exact (habs (Finset.mem_univ t₀)).elim
      · rw [notMem_support_iff.mp hs, eq_comm]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [SetLike.val_smul, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, hφ_coeff]
        by_cases heq : p • t.val = s
        · rw [ite_eq_left heq, heq, notMem_support_iff.mp hs, zero_mul]
        · rw [ite_eq_right heq, mul_zero]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have htop : Submodule.span K (Set.range φ) = ⊤ := eq_top_iff.mpr fun v _ ↦ hspan v
  let bV : Module.Basis Idx K V := Module.Basis.mk hφ_indep htop.ge
  change Module.finrank K V = (n + d / p).choose n
  rw [Module.finrank_eq_card_basis bV, ← Module.finrank_eq_card_basis bU,
    finrank_homogeneousSubmodule_fin_succ]

/-- Over a field `K` of prime characteristic `p`, the `K`-dimension of
`allPderivZeroSubmodule K n d` is at most `(n + d / p).choose n`. -/
theorem finrank_allPderivZeroSubmodule_le {K : Type*} [Field K]
    (n d : ℕ) {p : ℕ} [hp : Fact p.Prime] [CharP K p] :
    Module.finrank K (allPderivZeroSubmodule K n d) ≤ (n + d / p).choose n := by
  by_cases hpd : p ∣ d
  · rw [finrank_allPderivZeroSubmodule_eq n hpd]
  · have hnot : ¬ ringChar K ∣ d := by rwa [ringChar.eq K p]
    rw [allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd hnot]
    simp

/-- Over any field `K`, for `1 ≤ d`, the `K`-dimension of `allPderivZeroSubmodule K n d` is `0`
unless `0 < ringChar K` and `ringChar K ∣ d`, in which case it equals
`(n + d / ringChar K).choose n`. -/
theorem finrank_allPderivZeroSubmodule_le_ite {K : Type*} [Field K]
    (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank K (allPderivZeroSubmodule K n d) ≤
      if ringChar K ∣ d ∧ 0 < ringChar K then (n + d / ringChar K).choose n else 0 := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    split_ifs with h
    · exact finrank_allPderivZeroSubmodule_le n d
    · have hnot : ¬ ringChar K ∣ d := fun hdvd ↦ h ⟨hdvd, hp.pos⟩
      rw [allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd hnot]
      simp
  · split_ifs with h
    · exact absurd h.2 (by rw [h0]; exact lt_irrefl 0)
    · have hnot : ¬ ringChar K ∣ d := by rw [h0]; exact zero_dvd_iff.not.mpr (by omega)
      rw [allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd hnot]
      simp

end AllPderivZero

section BertiniTheorem

private noncomputable def evalBinHomogLinearMap {K : Type*} [Field K] {n dz d : ℕ} (m : ℕ)
    {u v : MvPolynomial (Fin (n + 1)) K}
    (hu : u.IsHomogeneous dz) (hv : v.IsHomogeneous dz) (hd : m * dz = d) :
    homogeneousSubmodule (Fin 2) K m →ₗ[K] homogeneousSubmodule (Fin (n + 1)) K d where
  toFun P := ⟨evalBinHomog u v P.val, hd ▸ isHomogeneous_evalBinHomog hu hv P.property⟩
  map_add' P Q := Subtype.ext (map_add (evalBinHomog u v) P.val Q.val)
  map_smul' c P := Subtype.ext (by
    change evalBinHomog u v ((c • P : homogeneousSubmodule (Fin 2) K m) :
      MvPolynomial (Fin 2) K) =
      ((c • ⟨evalBinHomog u v P.val, _⟩ : homogeneousSubmodule (Fin (n + 1)) K d) :
        MvPolynomial (Fin (n + 1)) K)
    rw [SetLike.val_smul, SetLike.val_smul, smul_eq_C_mul, smul_eq_C_mul, map_mul,
      evalBinHomog_apply, aeval_C, algebraMap_eq])

private noncomputable def evalBinHomogSubmodule {K : Type*} [Field K] {n dz d : ℕ} (m : ℕ)
    {u v : MvPolynomial (Fin (n + 1)) K}
    (hu : u.IsHomogeneous dz) (hv : v.IsHomogeneous dz) (hd : m * dz = d) :
    Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) :=
  LinearMap.range (evalBinHomogLinearMap m hu hv hd)

private lemma finrank_evalBinHomogSubmodule_le {K : Type*} [Field K] {n dz d : ℕ} (m : ℕ)
    {u v : MvPolynomial (Fin (n + 1)) K}
    (hu : u.IsHomogeneous dz) (hv : v.IsHomogeneous dz) (hd : m * dz = d) :
    Module.finrank K (evalBinHomogSubmodule m hu hv hd) ≤ m + 1 := by
  calc
    Module.finrank K (evalBinHomogSubmodule m hu hv hd) ≤
        Module.finrank K (homogeneousSubmodule (Fin 2) K m) := LinearMap.finrank_range_le _
    _ = m + 1 := TauCeti.finrank_homogeneousSubmodule_fin_two K m

private lemma homogenize_prod_multiset_X_sub_C {K : Type*} [Field K] (ms : Multiset K) :
    ((ms.map fun α ↦ Polynomial.X - Polynomial.C α).prod).natDegree = ms.card ∧
    ((ms.map fun α ↦ Polynomial.X - Polynomial.C α).prod).homogenize ms.card =
      (ms.map fun α : K ↦ (X 0 - C α * X 1 : MvPolynomial (Fin 2) K)).prod := by
  induction ms using Multiset.induction_on with
  | empty => simp [Polynomial.homogenize_one]
  | cons α s ih =>
    rcases ih with ⟨hdeg_s, hhom_s⟩
    have hs_ne : (s.map fun β ↦ Polynomial.X - Polynomial.C β).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦ by
        rw [Multiset.mem_map] at h0
        obtain ⟨β, _, hβ0⟩ := h0
        exact Polynomial.X_sub_C_ne_zero β hβ0
    have hdeg_cons : ((Polynomial.X - Polynomial.C α) *
        (s.map fun β ↦ Polynomial.X - Polynomial.C β).prod).natDegree = 1 + s.card := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hs_ne,
        Polynomial.natDegree_X_sub_C, hdeg_s]
    refine ⟨by simpa [Nat.add_comm] using hdeg_cons, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm s.card 1,
      Polynomial.homogenize_mul _ _ (le_of_eq (Polynomial.natDegree_X_sub_C α))
        (le_of_eq hdeg_s), hhom_s, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    rw [Polynomial.homogenize_sub, Polynomial.homogenize_X (by decide),
      Polynomial.homogenize_C, pow_zero, mul_one, pow_one]

private lemma evalBinHomog_homogenize_splits {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (u v : MvPolynomial (Fin (n + 1)) K) {A : K[X]} {m : ℕ}
    (hA_le : A.natDegree ≤ m) :
    evalBinHomog u v (A.homogenize m) =
      C A.leadingCoeff * v ^ (m - A.natDegree) *
        (A.roots.map fun α : K ↦ u - C α * v).prod := by
  by_cases hA0 : A = 0
  · subst hA0
    simp [Polynomial.homogenize_zero]
  have hA_card : A.roots.card = A.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A)
  have hA_prod : A = Polynomial.C A.leadingCoeff *
      (A.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hA_card).symm
  have hm_add : m = A.natDegree + (m - A.natDegree) := by omega
  have hhom_pad : A.homogenize m = A.homogenize A.natDegree * X 1 ^ (m - A.natDegree) := by
    have hmul := Polynomial.homogenize_mul A 1 (le_rfl : A.natDegree ≤ A.natDegree)
      (by simp : (1 : K[X]).natDegree ≤ m - A.natDegree)
    rw [mul_one, ← hm_add, Polynomial.homogenize_one] at hmul
    exact hmul
  have hAhom_deg : A.homogenize A.natDegree =
      C A.leadingCoeff * (A.roots.map fun α : K ↦ X 0 - C α * X 1).prod := by
    have h1 : A.homogenize A.roots.card =
        (Polynomial.C A.leadingCoeff *
          (A.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod).homogenize A.roots.card :=
      congrArg (Polynomial.homogenize · A.roots.card) hA_prod
    rw [← hA_card, h1, Polynomial.homogenize_C_mul, (homogenize_prod_multiset_X_sub_C A.roots).2]
  rw [hhom_pad, hAhom_deg, map_mul, map_mul, map_pow, map_multiset_prod, Multiset.map_map]
  have h1 : (A.roots.map (⇑(evalBinHomog u v) ∘ fun α : K ↦ X 0 - C α * X 1)) =
      (A.roots.map fun α : K ↦ u - C α * v) := by
    congr 1; ext α; simp
  rw [h1]
  simp
  ring

private lemma exists_squarefree_pderiv_ne_zero_in_pencil {K : Type*} [Field K]
    [IsAlgClosed K] {n d : ℕ} (hd : 2 ≤ d)
    {f g : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : IsRelPrime f g)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f ≠ 0)
    (hred : ∀ c : K, ¬ Irreducible (f + C c * g)) :
    ∃ c₀ : K, pderiv i₀ (f + C c₀ * g) ≠ 0 ∧ (f + C c₀ * g) ≠ 0 ∧
      ¬ ∃ (r : ℕ) (c : K) (h : MvPolynomial (Fin (n + 1)) K),
        2 ≤ r ∧ f + C c₀ * g = C c * h ^ r := by
  classical
  obtain ⟨m, dz, u, v, A, B, μ, hm_ge_two, _, _, _, _, _, _, huv,
    hfin_red, hA_le, hB_le, hmax_AB, hAB_coprime, _, hWronsk, hμ0, hf_eq_A, hg_eq_B⟩ :=
    pencil_luroth_factorization hd hf hg hf0 hg0 hfg hi₀ hred
  have hS_pd_fin : ({c : K | pderiv i₀ (f + C c * g) = 0}).Finite := by
    refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ ?_
    simp only [Set.mem_ofPred_eq, map_add, pderiv_C_mul] at hc₁ hc₂
    by_cases hpg : pderiv i₀ g = 0
    · exfalso; apply hi₀; simpa [hpg] using hc₁
    · obtain ⟨s, hs⟩ := exists_coeff_ne_zero hpg
      have hsub : C (c₁ - c₂) * pderiv i₀ g = 0 := by
        rw [map_sub, sub_mul]; linear_combination hc₁ - hc₂
      have hcs := congrArg (fun q : MvPolynomial (Fin (n + 1)) K ↦ q.coeff s) hsub
      rw [coeff_C_mul, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcs
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_right hs)
  have hAB_top : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 := by
    rcases le_total A.natDegree B.natDegree with hle | hle
    · right
      have hBm : B.natDegree = m := (max_eq_right hle).symm.trans hmax_AB
      rw [← hBm]
      exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hBm; omega
    · left
      have hAm : A.natDegree = m := (max_eq_left hle).symm.trans hmax_AB
      rw [← hAm]
      exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hAm; omega
  have hS_deg_fin : ({c : K | (A + Polynomial.C c * B).coeff m = 0}).Finite := by
    by_cases hBm0 : B.coeff m = 0
    · refine Set.Finite.subset (Set.finite_empty : (∅ : Set K).Finite) fun c hc ↦ ?_
      simp only [Set.mem_ofPred_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, hBm0, mul_zero,
        add_zero] at hc
      rcases hAB_top with hAm | hBm
      · exact (hAm hc).elim
      · exact (hBm hBm0).elim
    · refine (Set.finite_singleton (-(A.coeff m / B.coeff m))).subset fun c hc ↦ ?_
      simp only [Set.mem_ofPred_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hc
      rw [Set.mem_singleton_iff, ← neg_div, eq_div_iff hBm0]
      linear_combination hc
  let W_poly : K[X] := A.derivative * B - A * B.derivative
  let S_mult : Set K := (fun α ↦ -(A.eval α / B.eval α)) '' (W_poly.roots.toFinset : Set K)
  have hS_mult_fin : S_mult.Finite := (Finset.finite_toSet _).image _
  let Bad_α : Set K := {α : K | ¬ Irreducible (u - C α * v)}
  have hBad_α_fin : Bad_α.Finite := by
    have hinj : Function.Injective (fun α : K ↦ -α) := neg_injective
    refine (hfin_red.preimage hinj.injOn).subset fun α hα ↦ ?_
    change ¬ Irreducible (u + C (-α) * v)
    change ¬ Irreducible (u - C α * v) at hα
    rwa [map_neg, neg_mul, ← sub_eq_add_neg]
  let S_fib : Set K := (fun α ↦ -(A.eval α / B.eval α)) '' Bad_α
  have hS_fib_fin : S_fib.Finite := hBad_α_fin.image _
  have hall_fin :
      ({c : K | pderiv i₀ (f + C c * g) = 0} ∪
        {c : K | (A + Polynomial.C c * B).coeff m = 0} ∪ S_mult ∪ S_fib).Finite :=
    ((hS_pd_fin.union hS_deg_fin).union hS_mult_fin).union hS_fib_fin
  obtain ⟨c₀, hc₀⟩ := (Set.infinite_univ.sdiff hall_fin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, not_or, true_and] at hc₀
  rcases hc₀ with ⟨⟨⟨hc₀_pd, hc₀_deg⟩, hc₀_mult⟩, hc₀_fib⟩
  have hfc₀_ne : f + C c₀ * g ≠ 0 := fun h0 ↦ hc₀_pd (by rw [h0, map_zero])
  refine ⟨c₀, hc₀_pd, hfc₀_ne, ?_⟩
  let R₀ : K[X] := A + Polynomial.C c₀ * B
  have hR₀_le : R₀.natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hA_le
      (Polynomial.natDegree_C_mul_le c₀ B |>.trans hB_le))
  have hR₀_deg : R₀.natDegree = m :=
    le_antisymm hR₀_le (Polynomial.le_natDegree_of_ne_zero hc₀_deg)
  have hR₀_ne : R₀ ≠ 0 := fun h0 ↦ hc₀_deg (by
    change R₀.coeff m = 0; rw [h0, Polynomial.coeff_zero])
  have hcard_roots : R₀.roots.card = m :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits R₀)).trans hR₀_deg
  have hB_eval_ne (α : K) (hroot : R₀.eval α = 0) : B.eval α ≠ 0 := by
    intro hB0
    have hA0 : A.eval α = 0 := by
      have h1 : A.eval α + c₀ * B.eval α = 0 := by
        simpa [R₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hroot
      simpa [hB0] using h1
    obtain ⟨P, Q, hPQ⟩ := hAB_coprime
    have hev1 := congrArg (Polynomial.eval α) hPQ
    simp [Polynomial.eval_add, Polynomial.eval_mul, hA0, hB0] at hev1
  have hnodup_roots : R₀.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro α
    by_contra! hgt
    rw [Polynomial.count_roots] at hgt
    have hsq_dvd : (Polynomial.X - Polynomial.C α) ^ 2 ∣ R₀ :=
      (pow_dvd_pow _ hgt).trans (Polynomial.pow_rootMultiplicity_dvd R₀ α)
    have hroot_R₀ : R₀.eval α = 0 :=
      Polynomial.IsRoot.def.mp (Polynomial.dvd_iff_isRoot.mp
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsq_dvd))
    have hroot_R₀' : R₀.derivative.eval α = 0 := by
      obtain ⟨Q, hQ⟩ := hsq_dvd
      rw [hQ, sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_mul]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    have hBα := hB_eval_ne α hroot_R₀
    have hc₀_eq : c₀ = -(A.eval α / B.eval α) := by
      have h1 : A.eval α + c₀ * B.eval α = 0 := by
        simpa [R₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hroot_R₀
      rw [← neg_div, eq_div_iff hBα]
      linear_combination h1
    have hW_eval : W_poly.eval α = 0 := by
      have h1 : A.eval α + c₀ * B.eval α = 0 := by
        simpa [R₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hroot_R₀
      have h2 : A.derivative.eval α + c₀ * B.derivative.eval α = 0 := by
        simpa [R₀, Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hroot_R₀'
      simp only [W_poly, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination B.eval α * h2 - B.derivative.eval α * h1
    exact hc₀_mult ⟨α, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hWronsk).mpr hW_eval),
      hc₀_eq.symm⟩
  have hfc₀_prod : f + C c₀ * g =
      C (μ * R₀.leadingCoeff) * (R₀.roots.map fun α : K ↦ u - C α * v).prod := by
    have hfc₀_eq : f + C c₀ * g = C μ * evalBinHomog u v (R₀.homogenize m) := by
      rw [hf_eq_A, hg_eq_B]
      have hadd_hom : R₀.homogenize m = A.homogenize m + C c₀ * B.homogenize m := by
        dsimp only [R₀]
        rw [Polynomial.homogenize_add, Polynomial.homogenize_C_mul]
      rw [hadd_hom, map_add, map_mul]
      have hc₀_eval : evalBinHomog u v (C c₀) = C c₀ := by
        rw [evalBinHomog_apply, aeval_C, algebraMap_eq]
      rw [hc₀_eval]
      ring
    rw [hfc₀_eq, evalBinHomog_homogenize_splits u v hR₀_le, hR₀_deg, Nat.sub_self, pow_zero,
      mul_one, map_mul]
    ring
  have hroots_ne : R₀.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard_roots; omega
  obtain ⟨α₁, hα₁_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hα₁_eval : R₀.eval α₁ = 0 := (Polynomial.mem_roots hR₀_ne).mp hα₁_mem
  have hq₁_irr : Irreducible (u - C α₁ * v) := by
    by_contra hnot_irr
    have hBα₁ := hB_eval_ne α₁ hα₁_eval
    have hc₀_eq : c₀ = -(A.eval α₁ / B.eval α₁) := by
      have h1 : A.eval α₁ + c₀ * B.eval α₁ = 0 := by
        simpa [R₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hα₁_eval
      rw [← neg_div, eq_div_iff hBα₁]
      linear_combination h1
    exact hc₀_fib ⟨α₁, hnot_irr, hc₀_eq.symm⟩
  have hq₁_prime : Prime (u - C α₁ * v) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₁_irr
  obtain ⟨rest, hroots_cons⟩ := Multiset.exists_cons_of_mem hα₁_mem
  have hnot_mem_rest : α₁ ∉ rest := by
    rw [hroots_cons, Multiset.nodup_cons] at hnodup_roots
    exact hnodup_roots.1
  have hq₁_not_dvd_rest :
      ¬ (u - C α₁ * v) ∣ (rest.map fun α : K ↦ u - C α * v).prod := by
    intro hdvd_prod
    obtain ⟨q, hq_mem, hq_dvd⟩ := hq₁_prime.exists_mem_multiset_dvd hdvd_prod
    rw [Multiset.mem_map] at hq_mem
    obtain ⟨α₂, hα₂_rest, rfl⟩ := hq_mem
    have hα_ne : α₁ ≠ α₂ := fun heq ↦ hnot_mem_rest (heq ▸ hα₂_rest)
    have hq₁_sub : u - C α₁ * v ∣ C (α₂ - α₁) * v := by
      have h := dvd_sub dvd_rfl hq_dvd
      have heq : (u - C α₁ * v) - (u - C α₂ * v) = C (α₂ - α₁) * v := by
        rw [map_sub]; ring
      rwa [heq] at h
    have hp_v : u - C α₁ * v ∣ v :=
      ((IsUnit.mk0 _ (sub_ne_zero.mpr hα_ne.symm)).map C).dvd_mul_left.mp hq₁_sub
    have hp_u : u - C α₁ * v ∣ u := by
      have h := dvd_add dvd_rfl (dvd_mul_of_dvd_right hp_v (C α₁))
      rwa [sub_add_cancel] at h
    exact hq₁_irr.not_isUnit (huv hp_u hp_v)
  rintro ⟨r, c, h, hr2, hpow_eq⟩
  have hc_ne : c ≠ 0 := fun hc0 ↦ hfc₀_ne (by rw [hpow_eq, hc0, map_zero, zero_mul])
  have hq₁_dvd_fc₀ : u - C α₁ * v ∣ f + C c₀ * g := by
    rw [hfc₀_prod, hroots_cons, Multiset.map_cons, Multiset.prod_cons]
    exact ⟨C (μ * R₀.leadingCoeff) * (rest.map fun α : K ↦ u - C α * v).prod, by ring⟩
  rw [hpow_eq] at hq₁_dvd_fc₀
  have hq₁_dvd_hr : u - C α₁ * v ∣ h ^ r :=
    ((IsUnit.mk0 c hc_ne).map C).dvd_mul_left.mp hq₁_dvd_fc₀
  have hq₁_dvd_h : u - C α₁ * v ∣ h := hq₁_prime.dvd_of_dvd_pow hq₁_dvd_hr
  have hsq_dvd_fc₀ : (u - C α₁ * v) ^ 2 ∣ f + C c₀ * g := by
    rw [hpow_eq]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hr2).trans (pow_dvd_pow_of_dvd hq₁_dvd_h r)) (C c)
  rw [hfc₀_prod, hroots_cons, Multiset.map_cons, Multiset.prod_cons, sq] at hsq_dvd_fc₀
  have hmul_eq : C (μ * R₀.leadingCoeff) *
      ((u - C α₁ * v) * (rest.map fun α : K ↦ u - C α * v).prod) =
      (u - C α₁ * v) * (C (μ * R₀.leadingCoeff) *
        (rest.map fun α : K ↦ u - C α * v).prod) := by ring
  rw [hmul_eq] at hsq_dvd_fc₀
  have hq₁_dvd_rhs : u - C α₁ * v ∣
      C (μ * R₀.leadingCoeff) * (rest.map fun α : K ↦ u - C α * v).prod :=
    (mul_dvd_mul_iff_left hq₁_irr.ne_zero).mp hsq_dvd_fc₀
  have hlead_ne : μ * R₀.leadingCoeff ≠ 0 :=
    mul_ne_zero hμ0 (Polynomial.leadingCoeff_ne_zero.mpr hR₀_ne)
  exact hq₁_not_dvd_rest (((IsUnit.mk0 _ hlead_ne).map C).dvd_mul_left.mp hq₁_dvd_rhs)

private lemma exists_finite_divisor_representatives {K : Type*} [Field K] {n : ℕ}
    {f₀ : MvPolynomial (Fin (n + 1)) K} (hf₀ : f₀ ≠ 0) :
    ∃ DivSet : Finset (MvPolynomial (Fin (n + 1)) K),
      ∀ p : MvPolynomial (Fin (n + 1)) K, p ∣ f₀ →
        ∃ D ∈ DivSet, ∃ c : K, c ≠ 0 ∧ p = C c * D := by
  classical
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin (n + 1)) K) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let NF := UniqueFactorizationMonoid.normalizedFactors f₀
  refine ⟨NF.powerset.toFinset.image Multiset.prod, fun p hdvd ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hf₀ (zero_dvd_iff.mp (h0 ▸ hdvd))
  have hle : UniqueFactorizationMonoid.normalizedFactors p ≤ NF :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hp0 hf₀).mp hdvd
  let D := (UniqueFactorizationMonoid.normalizedFactors p).prod
  have hD_mem : D ∈ NF.powerset.toFinset.image Multiset.prod :=
    Finset.mem_image.mpr ⟨UniqueFactorizationMonoid.normalizedFactors p,
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hle), rfl⟩
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp0
  have hu_deg0 : (u : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 :=
    (isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit
  let c : K := (u : MvPolynomial (Fin (n + 1)) K).coeff 0
  have hu_eq : (u : MvPolynomial (Fin (n + 1)) K) = C c :=
    totalDegree_eq_zero_iff_eq_C.mp hu_deg0
  have hc0 : c ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hu_eq, h0, map_zero])
  refine ⟨D, hD_mem, c, hc0, ?_⟩
  change p = C c * (UniqueFactorizationMonoid.normalizedFactors p).prod
  rw [← hu_eq, mul_comm, hu]

private lemma exists_mem_evalBinHomogSubmodule_of_not_proper_power {K : Type*} [Field K]
    [IsAlgClosed K] {n d : ℕ} (hd : 2 ≤ d)
    {f₀ : MvPolynomial (Fin (n + 1)) K} (hf₀_hom : f₀.IsHomogeneous d) (hf₀_ne : f₀ ≠ 0)
    {i₀ : Fin (n + 1)} (hi₀ : pderiv i₀ f₀ ≠ 0)
    (hnot_pow : ¬ ∃ (r : ℕ) (c : K) (h : MvPolynomial (Fin (n + 1)) K),
      2 ≤ r ∧ f₀ = C c * h ^ r)
    {DivSet : Finset (MvPolynomial (Fin (n + 1)) K)}
    (hDivSet : ∀ p : MvPolynomial (Fin (n + 1)) K, p ∣ f₀ →
      ∃ D ∈ DivSet, ∃ c : K, c ≠ 0 ∧ p = C c * D)
    {g : homogeneousSubmodule (Fin (n + 1)) K d}
    (hg_ne : g ≠ 0) (hrel : IsRelPrime f₀ g.val)
    (hred : ∀ c : K, ¬ Irreducible (f₀ + C c * g.val)) :
    ∃ (m : ℕ) (hm : 2 ≤ m ∧ m ∣ d) (D₁ D₂ : DivSet)
      (hD₁ : D₁.val.IsHomogeneous (d / m)) (hD₂ : D₂.val.IsHomogeneous (d / m)),
      g ∈ evalBinHomogSubmodule m hD₁ hD₂ (Nat.mul_div_cancel' hm.2) := by
  classical
  have hg0 : g.val ≠ 0 := Subtype.coe_injective.ne hg_ne
  obtain ⟨m, dz, u, v, A, B, μ, hm_ge_two, _, hmdz_eq, hu_hom, hv_hom, _, _, _,
    _, hA_le, _, _, _, _, _, _, hf₀_eq_A, hg_eq_B⟩ :=
    pencil_luroth_factorization hd hf₀_hom g.property hf₀_ne hg0 hrel hi₀ hred
  have hm_dvd_d : m ∣ d := ⟨dz, hmdz_eq.symm⟩
  have hdz_eq : dz = d / m := Nat.eq_div_of_mul_eq_right (by omega) hmdz_eq
  subst hdz_eq
  have hA_card : A.roots.card = A.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A)
  have hf₀_prod : f₀ = C (μ * A.leadingCoeff) * v ^ (m - A.natDegree) *
      (A.roots.map fun α : K ↦ u - C α * v).prod := by
    rw [hf₀_eq_A, evalBinHomog_homogenize_splits u v hA_le, map_mul]
    ring
  have hex_L : ∃ (L₁ L₂ : MvPolynomial (Fin (n + 1)) K) (M₁₁ M₁₂ M₂₁ M₂₂ : K),
      L₁ ∣ f₀ ∧ L₂ ∣ f₀ ∧
      L₁.IsHomogeneous (d / m) ∧ L₂.IsHomogeneous (d / m) ∧
      u = C M₁₁ * L₁ + C M₁₂ * L₂ ∧ v = C M₂₁ * L₁ + C M₂₂ * L₂ := by
    by_cases hk : 1 ≤ m - A.natDegree
    · by_cases hAdeg0 : A.natDegree = 0
      · exfalso
        have hroots_empty : A.roots = 0 := Multiset.card_eq_zero.mp (hA_card.trans hAdeg0)
        rw [hAdeg0, Nat.sub_zero, hroots_empty, Multiset.map_zero, Multiset.prod_zero,
          mul_one] at hf₀_prod
        exact hnot_pow ⟨m, μ * A.leadingCoeff, v, hm_ge_two, hf₀_prod⟩
      · have hne_roots : A.roots ≠ 0 :=
          fun h0 ↦ hAdeg0 (hA_card.symm.trans (Multiset.card_eq_zero.mpr h0))
        obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne_roots
        have hv_dvd : v ∣ f₀ := by
          rw [hf₀_prod]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) _) _
        have huα_dvd : u - C α * v ∣ f₀ := by
          rw [hf₀_prod]
          exact dvd_mul_of_dvd_right (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hα)) _
        exact ⟨u - C α * v, v, 1, α, 0, 1, huα_dvd, hv_dvd,
          hu_hom.sub (hv_hom.C_mul α), hv_hom, by simp, by simp⟩
    · have hAm : A.natDegree = m := le_antisymm hA_le (by omega)
      have hcard_m : A.roots.card = m := hA_card.trans hAm
      by_cases hall_eq : A.roots.toFinset.card ≤ 1
      · exfalso
        have hne_roots : A.roots ≠ 0 := by
          intro h0; rw [h0, Multiset.card_zero] at hcard_m; omega
        obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hne_roots
        have hrep : A.roots = Multiset.replicate m α₀ := by
          rw [Multiset.eq_replicate]
          refine ⟨hcard_m, fun β hβ ↦ ?_⟩
          exact Finset.card_le_one.mp hall_eq β (Multiset.mem_toFinset.mpr hβ) α₀
            (Multiset.mem_toFinset.mpr hα₀)
        rw [hAm, Nat.sub_self, pow_zero, mul_one, hrep, Multiset.map_replicate,
          Multiset.prod_replicate] at hf₀_prod
        exact hnot_pow ⟨m, μ * A.leadingCoeff, u - C α₀ * v, hm_ge_two, hf₀_prod⟩
      · obtain ⟨α₁, α₂, hα₁, hα₂, hα_ne⟩ := Finset.one_lt_card_iff.mp (not_le.mp hall_eq)
        have hdvd₁ : u - C α₁ * v ∣ f₀ := by
          rw [hf₀_prod]
          exact dvd_mul_of_dvd_right
            (Multiset.dvd_prod (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp hα₁))) _
        have hdvd₂ : u - C α₂ * v ∣ f₀ := by
          rw [hf₀_prod]
          exact dvd_mul_of_dvd_right
            (Multiset.dvd_prod (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp hα₂))) _
        let δ : K := (α₂ - α₁)⁻¹
        have hδ : (α₂ - α₁) * δ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hα_ne.symm)
        have hv_lin : v = C δ * (u - C α₁ * v) + C (-δ) * (u - C α₂ * v) := by
          have hsub : (u - C α₁ * v) - (u - C α₂ * v) = C (α₂ - α₁) * v := by
            rw [map_sub]; ring
          calc v = C 1 * v := by simp
            _ = C ((α₂ - α₁) * δ) * v := by rw [hδ]
            _ = C δ * (C (α₂ - α₁) * v) := by rw [map_mul]; ring
            _ = C δ * ((u - C α₁ * v) - (u - C α₂ * v)) := by rw [hsub]
            _ = C δ * (u - C α₁ * v) + C (-δ) * (u - C α₂ * v) := by rw [map_neg]; ring
        have hu_lin : u = C (1 + α₁ * δ) * (u - C α₁ * v) + C (-(α₁ * δ)) * (u - C α₂ * v) := by
          calc u = (u - C α₁ * v) + C α₁ * v := (sub_add_cancel _ _).symm
            _ = (u - C α₁ * v) + C α₁ * (C δ * (u - C α₁ * v) + C (-δ) * (u - C α₂ * v)) := by
                rw [← hv_lin]
            _ = C (1 + α₁ * δ) * (u - C α₁ * v) + C (-(α₁ * δ)) * (u - C α₂ * v) := by
                simp only [map_add, map_one, map_neg, map_mul]; ring
        exact ⟨u - C α₁ * v, u - C α₂ * v, 1 + α₁ * δ, -(α₁ * δ), δ, -δ,
          hdvd₁, hdvd₂, hu_hom.sub (hv_hom.C_mul α₁), hu_hom.sub (hv_hom.C_mul α₂),
          hu_lin, hv_lin⟩
  obtain ⟨L₁, L₂, M₁₁, M₁₂, M₂₁, M₂₂, hL₁_dvd, hL₂_dvd, hL₁_hom, hL₂_hom, hu_L, hv_L⟩ := hex_L
  obtain ⟨D₁, hD₁_mem, c₁, hc₁0, hL₁_eq⟩ := hDivSet L₁ hL₁_dvd
  obtain ⟨D₂, hD₂_mem, c₂, hc₂0, hL₂_eq⟩ := hDivSet L₂ hL₂_dvd
  have hD₁_hom : D₁.IsHomogeneous (d / m) := by
    have h : (C c₁⁻¹ * L₁).IsHomogeneous (d / m) := hL₁_hom.C_mul c₁⁻¹
    rwa [hL₁_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁0, map_one, one_mul] at h
  have hD₂_hom : D₂.IsHomogeneous (d / m) := by
    have h : (C c₂⁻¹ * L₂).IsHomogeneous (d / m) := hL₂_hom.C_mul c₂⁻¹
    rwa [hL₂_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₂0, map_one, one_mul] at h
  let U₁ : MvPolynomial (Fin 2) K := C (M₁₁ * c₁) * X 0 + C (M₁₂ * c₂) * X 1
  let V₁ : MvPolynomial (Fin 2) K := C (M₂₁ * c₁) * X 0 + C (M₂₂ * c₂) * X 1
  have hU₁_hom : U₁.IsHomogeneous 1 :=
    ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)
  have hV₁_hom : V₁.IsHomogeneous 1 :=
    ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)
  have hu_D : evalBinHomog D₁ D₂ U₁ = u := by
    simp only [U₁, evalBinHomog_apply, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hu_L, hL₁_eq, hL₂_eq]
    ring
  have hv_D : evalBinHomog D₁ D₂ V₁ = v := by
    simp only [V₁, evalBinHomog_apply, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv_L, hL₁_eq, hL₂_eq]
    ring
  let Q_bin : MvPolynomial (Fin 2) K := C μ * evalBinHomog U₁ V₁ (B.homogenize m)
  have hQ_hom : Q_bin.IsHomogeneous m := by
    have h1 := isHomogeneous_evalBinHomog hU₁_hom hV₁_hom
      (Polynomial.isHomogeneous_homogenize (n := m) B)
    rw [mul_one] at h1
    exact h1.C_mul μ
  have hg_Q : g.val = evalBinHomog D₁ D₂ Q_bin := by
    rw [hg_eq_B]
    simp only [Q_bin, evalBinHomog_apply, map_mul, aeval_C, algebraMap_eq]
    congr 1
    have hcomp := comp_aeval_apply ![U₁, V₁] (aeval ![D₁, D₂]) (B.homogenize m)
    have hvec : (fun i : Fin 2 ↦ aeval ![D₁, D₂] (![U₁, V₁] i)) = ![u, v] := by
      funext i; fin_cases i
      · exact hu_D
      · exact hv_D
    rw [hvec] at hcomp
    exact hcomp.symm
  exact ⟨m, ⟨hm_ge_two, hm_dvd_d⟩, ⟨D₁, hD₁_mem⟩, ⟨D₂, hD₂_mem⟩, hD₁_hom, hD₂_hom,
    ⟨⟨Q_bin, hQ_hom⟩, Subtype.ext hg_Q.symm⟩⟩

private lemma finrank_le_add_one_of_not_le_allPderivZero {K : Type*} [Field K]
    [IsAlgClosed K] {n d : ℕ} (hd : 2 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hnot_pd : ¬ W ≤ allPderivZeroSubmodule K n d)
    (hno : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K))
    (hred : ∀ f ∈ W, ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K W ≤ d + 1 := by
  classical
  have hex_f : ∃ f ∈ W, f ∉ allPderivZeroSubmodule K n d := by
    by_contra! hall; exact hnot_pd hall
  obtain ⟨f_init, hf_init_W, hf_not_pd⟩ := hex_f
  have hf_init_0 : f_init ≠ 0 := fun h0 ↦ hf_not_pd (h0 ▸ Submodule.zero_mem _)
  rw [mem_allPderivZeroSubmodule_iff, not_forall] at hf_not_pd
  obtain ⟨i₀, hi₀_init⟩ := hf_not_pd
  obtain ⟨g_init, hg_init_W, hg_init_0, hrel_init⟩ :=
    exists_relPrime_mem_of_not_common_dvd hno hf_init_W hf_init_0
  have hred_pencil_init : ∀ c : K, ¬ Irreducible (f_init.val + C c * g_init.val) := fun c ↦ by
    have hmem : f_init + c • g_init ∈ W := W.add_mem hf_init_W (W.smul_mem c hg_init_W)
    simpa [SetLike.val_smul, smul_eq_C_mul] using hred (f_init + c • g_init) hmem
  obtain ⟨c₀, hc₀_pd, hc₀_ne, hnot_pow⟩ :=
    exists_squarefree_pderiv_ne_zero_in_pencil hd f_init.property g_init.property
      (Subtype.coe_injective.ne hf_init_0) (Subtype.coe_injective.ne hg_init_0)
      hrel_init hi₀_init hred_pencil_init
  let f₀ : homogeneousSubmodule (Fin (n + 1)) K d := f_init + c₀ • g_init
  have hf₀_W : f₀ ∈ W := W.add_mem hf_init_W (W.smul_mem c₀ hg_init_W)
  have hf₀_val : f₀.val = f_init.val + C c₀ * g_init.val := by
    simp [f₀, SetLike.val_smul, smul_eq_C_mul]
  have hf₀_ne : f₀.val ≠ 0 := hf₀_val ▸ hc₀_ne
  have hi₀ : pderiv i₀ f₀.val ≠ 0 := hf₀_val ▸ hc₀_pd
  have hnot_pow₀ : ¬ ∃ (r : ℕ) (c : K) (h : MvPolynomial (Fin (n + 1)) K),
      2 ≤ r ∧ f₀.val = C c * h ^ r := hf₀_val ▸ hnot_pow
  obtain ⟨DivSet, hDivSet⟩ := exists_finite_divisor_representatives hf₀_ne
  let fac : Finset (MvPolynomial (Fin (n + 1)) K) :=
    (UniqueFactorizationMonoid.factors f₀.val).toFinset
  let dvdSub (p : MvPolynomial (Fin (n + 1)) K) :
      Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) :=
    { carrier := {f | p ∣ f.val}
      zero_mem' := dvd_zero p
      add_mem' := fun hf₁ hf₂ ↦ dvd_add hf₁ hf₂
      smul_mem' := fun c f hf ↦ by
        change p ∣ (c • f).val
        rw [SetLike.val_smul, smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hf (C c) }
  let BinIdx :=
    { t : Fin (d + 1) × DivSet × DivSet //
      (2 ≤ (t.1 : ℕ) ∧ (t.1 : ℕ) ∣ d) ∧
      t.2.1.val.IsHomogeneous (d / (t.1 : ℕ)) ∧ t.2.2.val.IsHomogeneous (d / (t.1 : ℕ)) }
  let binSub (idx : BinIdx) : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) :=
    evalBinHomogSubmodule (idx.val.1 : ℕ) idx.property.2.1 idx.property.2.2
      (Nat.mul_div_cancel' idx.property.1.2)
  have hnot_le_fac : ∀ p : fac, ¬ W ≤ dvdSub p.val := fun ⟨p, hp⟩ hle ↦ by
    have hirr : Irreducible p :=
      UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp)
    exact hno ⟨p, hirr.not_isUnit, hirr.ne_zero, fun f hfW ↦ hle hfW⟩
  by_contra! hgt_d1
  have hnot_le_bin : ∀ idx : BinIdx, ¬ W ≤ binSub idx := fun idx hle ↦ by
    have hm_le_d : (idx.val.1 : ℕ) ≤ d := Nat.le_of_dvd (by omega) idx.property.1.2
    have hfin_le : Module.finrank K W ≤ (idx.val.1 : ℕ) + 1 :=
      (Submodule.finrank_mono hle).trans
        (finrank_evalBinHomogSubmodule_le (idx.val.1 : ℕ) idx.property.2.1 idx.property.2.2 _)
    omega
  let fam : fac ⊕ BinIdx → Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) :=
    Sum.elim (fun p ↦ dvdSub p.val) binSub
  have hnot_le_all : ∀ j : fac ⊕ BinIdx, ¬ W ≤ fam j := by
    rintro (p | idx)
    · exact hnot_le_fac p
    · exact hnot_le_bin idx
  obtain ⟨g, hgW, hg_avoid⟩ := Submodule.exists_mem_notMem_iUnion hnot_le_all
  have hg_ne : g ≠ 0 := by
    rintro rfl
    have hunit : ¬ IsUnit f₀.val := by
      rw [isUnit_iff_totalDegree_eq_zero hf₀_ne, f₀.property.totalDegree hf₀_ne]
      omega
    obtain ⟨p, hp⟩ := UniqueFactorizationMonoid.exists_mem_factors hf₀_ne hunit
    exact hg_avoid (Sum.inl ⟨p, Multiset.mem_toFinset.mpr hp⟩) (dvd_zero p)
  have hrel : IsRelPrime f₀.val g.val := by
    rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hf₀_ne]
    intro q hqf₀ hqg hqprime
    obtain ⟨p, hp_fac, hqp⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd
      hf₀_ne hqprime.irreducible hqf₀
    exact hg_avoid (Sum.inl ⟨p, Multiset.mem_toFinset.mpr hp_fac⟩)
      (hqp.dvd_iff_dvd_left.mp hqg)
  have hred_g : ∀ c : K, ¬ Irreducible (f₀.val + C c * g.val) := fun c ↦ by
    have hmem : f₀ + c • g ∈ W := W.add_mem hf₀_W (W.smul_mem c hgW)
    simpa [SetLike.val_smul, smul_eq_C_mul] using hred (f₀ + c • g) hmem
  obtain ⟨m, hm, D₁, D₂, hD₁, hD₂, hg_mem⟩ :=
    exists_mem_evalBinHomogSubmodule_of_not_proper_power hd f₀.property hf₀_ne hi₀ hnot_pow₀
      hDivSet hg_ne hrel hred_g
  have hm_lt : m < d + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hm.2)
  exact hg_avoid (Sum.inr ⟨(⟨m, hm_lt⟩, D₁, D₂), hm, hD₁, hD₂⟩) hg_mem

/-- **Bertini's theorem for reducible linear systems (characteristic not dividing `d`)**: over an
algebraically closed field `K` with `2 ≤ d` and `¬ ringChar K ∣ d`, any linear system
`W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)` without fixed component whose every
member is reducible satisfies `Module.finrank K W ≤ d + 1`. -/
theorem finrank_le_add_one_of_forall_reducible_of_not_common_dvd {K : Type*} [Field K]
    [IsAlgClosed K] {n d : ℕ} (hd : 2 ≤ d) (hchar : ¬ ringChar K ∣ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hno : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K))
    (hred : ∀ f ∈ W, ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K W ≤ d + 1 := by
  by_cases hW_bot : W = ⊥
  · rw [hW_bot, finrank_bot]
    omega
  have hnot_pd : ¬ W ≤ allPderivZeroSubmodule K n d := by
    rw [allPderivZeroSubmodule_eq_bot_of_not_ringChar_dvd hchar, le_bot_iff]
    exact hW_bot
  exact finrank_le_add_one_of_not_le_allPderivZero hd hnot_pd hno hred

/-- **Bertini's theorem for reducible linear systems (characteristic `p` dividing `d`)**: over an
algebraically closed field `K` of prime characteristic `p` with `2 ≤ d` and `p ∣ d`, any linear
system `W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)` without fixed component whose
every member is reducible satisfies `Module.finrank K W ≤ max (d + 1) ((n + d / p).choose n)`. -/
theorem finrank_le_max_of_forall_reducible_of_not_common_dvd {K : Type*} [Field K]
    [IsAlgClosed K] {n d p : ℕ} [hp : Fact p.Prime] [CharP K p] (hd : 2 ≤ d) (hpd : p ∣ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hno : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K))
    (hred : ∀ f ∈ W, ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K W ≤ max (d + 1) ((n + d / p).choose n) := by
  by_cases hle_pd : W ≤ allPderivZeroSubmodule K n d
  · exact le_max_of_le_right
      ((Submodule.finrank_mono hle_pd).trans (finrank_allPderivZeroSubmodule_eq n hpd).le)
  · exact le_max_of_le_left
      (finrank_le_add_one_of_not_le_allPderivZero hd hle_pd hno hred)

/-- Unified characteristic-independent statement of Bertini's theorem for fixed-component-free
reducible linear systems over an algebraically closed field `K`. -/
theorem finrank_le_ite_of_forall_reducible_of_not_common_dvd {K : Type*} [Field K]
    [IsAlgClosed K] {n d : ℕ} (hd : 2 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hno : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K))
    (hred : ∀ f ∈ W, ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K W ≤
      if ringChar K ∣ d ∧ 0 < ringChar K then
        max (d + 1) ((n + d / ringChar K).choose n)
      else d + 1 := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    split_ifs with h
    · exact finrank_le_max_of_forall_reducible_of_not_common_dvd hd h.1 hno hred
    · have hnot : ¬ ringChar K ∣ d := fun hdvd ↦ h ⟨hdvd, hp.pos⟩
      exact finrank_le_add_one_of_forall_reducible_of_not_common_dvd hd hnot hno hred
  · split_ifs with h
    · exact absurd h.2 (by rw [h0]; exact lt_irrefl 0)
    · have hnot : ¬ ringChar K ∣ d := by rw [h0]; exact zero_dvd_iff.not.mpr (by omega)
      exact finrank_le_add_one_of_forall_reducible_of_not_common_dvd hd hnot hno hred

private lemma add_one_le_choose_pred_of_two_le {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    d + 1 ≤ (n + d - 1).choose n := by
  have hmono : ∀ m : ℕ, 2 ≤ m → (2 + d - 1).choose 2 ≤ (m + d - 1).choose m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero => simp
    | succ r ihr =>
      refine ihr.trans ?_
      rw [show 2 + (r + 1) + d - 1 = (2 + r + d - 1) + 1 by omega,
        show 2 + (r + 1) = (2 + r) + 1 by omega, Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
  have h2 : d + 1 ≤ (d + 1).choose 2 := by
    rw [Nat.choose_two_right, show d + 1 - 1 = d by omega]
    have hmul : (d + 1) * 2 ≤ (d + 1) * d := Nat.mul_le_mul_left (d + 1) hd
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
  exact h2.trans ((show (d + 1).choose 2 = (2 + d - 1).choose 2 by congr 1; omega) ▸ hmono n hn)

/-- **Unconditional reducible linear-system dimension bound over algebraically closed fields**: for
`2 ≤ n` and `2 ≤ d`, any linear system `W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)`
(with or without fixed component) whose every member is reducible satisfies
`Module.finrank K W ≤ (n + d - 1).choose n`. -/
theorem finrank_le_choose_of_forall_reducible {K : Type*} [Field K] [IsAlgClosed K]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hred : ∀ f ∈ W, ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K W ≤ (n + d - 1).choose n := by
  by_cases hcom : ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K)
  · exact finrank_le_choose_of_common_dvd hcom
  · have hbound := finrank_le_ite_of_forall_reducible_of_not_common_dvd hd hcom hred
    have hd1_le : d + 1 ≤ (n + d - 1).choose n := add_one_le_choose_pred_of_two_le hn hd
    split_ifs at hbound with h
    · refine hbound.trans (max_le hd1_le ?_)
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
      · have hp2 : 2 ≤ ringChar K := hp.two_le
        have hdiv_lt : d / ringChar K ≤ d - 1 := by
          have hlt : d / ringChar K < d := Nat.div_lt_self (by omega) hp2
          omega
        exact Nat.choose_le_choose n (by omega)
      · exact absurd h.2 (by rw [h0]; exact lt_irrefl 0)
    · exact hbound.trans hd1_le

/-- Over an algebraically closed field `K` with `2 ≤ n` and `2 ≤ d`, every linear system
`W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)` of vector-space dimension
`(n + d - 1).choose n < Module.finrank K W` contains an irreducible form. -/
theorem exists_irreducible_mem_of_choose_lt_finrank {K : Type*} [Field K] [IsAlgClosed K]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (h : (n + d - 1).choose n < Module.finrank K W) :
    ∃ f ∈ W, Irreducible (f : MvPolynomial (Fin (n + 1)) K) := by
  by_contra! hred
  exact not_le_of_gt h (finrank_le_choose_of_forall_reducible hn hd hred)

/-- Projective-subspace formulation of `exists_irreducible_mem_of_choose_lt_finrank`: over an
algebraically closed field `K` with `2 ≤ n` and `2 ≤ d`, every projective linear system
`L : Projectivization.Subspace K (homogeneousSubmodule (Fin (n + 1)) K d)` with
`(n + d - 1).choose n < Module.finrank K L.submodule` contains a point whose representative is
irreducible. -/
theorem exists_irreducible_rep_mem_subspace_of_choose_lt_finrank {K : Type*} [Field K]
    [IsAlgClosed K] {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    {L : Projectivization.Subspace K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (h : (n + d - 1).choose n < Module.finrank K L.submodule) :
    ∃ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) K) := by
  obtain ⟨f, hfL, hfirr⟩ := exists_irreducible_mem_of_choose_lt_finrank hn hd h
  have hf0 : f ≠ 0 := fun h0 ↦ hfirr.ne_zero (by rw [h0, ZeroMemClass.coe_zero])
  let p := Projectivization.mk K f hf0
  have hpL : p ∈ L := (Projectivization.Subspace.mem_submodule_iff L hf0).mp hfL
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K f hf0
  have hrep_eq : (p.rep : MvPolynomial (Fin (n + 1)) K) = C (u : K) * f.val := by
    have h1 := congrArg (Subtype.val : homogeneousSubmodule (Fin (n + 1)) K d →
      MvPolynomial (Fin (n + 1)) K) hu.symm
    simpa [p, Units.smul_def, SetLike.val_smul, smul_eq_C_mul] using h1
  refine ⟨p, hpL, ?_⟩
  rw [hrep_eq]
  have huC : IsUnit (C (u : K) : MvPolynomial (Fin (n + 1)) K) := u.isUnit.map C
  exact Associated.irreducible ⟨huC.unit, by simp [mul_comm]⟩ hfirr

end BertiniTheorem

section Witnesses

/-- The `(d + 1)`-dimensional binary-form linear system
`span_K {X 0 ^ k * X 1 ^ (d - k) | 0 ≤ k ≤ d}` inside `homogeneousSubmodule (Fin (n + 1)) K d` for
`1 ≤ n`, defined as the set of degree-`d` forms obtained by substituting `(X 0, X 1)` into a
degree-`d` binary form. -/
def binaryFormSubmodule (K : Type*) [Field K] (n d : ℕ) (hn : 1 ≤ n) :
    Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) where
  carrier := {f | ∃ P : homogeneousSubmodule (Fin 2) K d,
    evalBinHomog (X 0) (X ⟨1, by omega⟩) P.val = f.val}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
    refine ⟨P₁ + P₂, ?_⟩
    change evalBinHomog (X 0) (X ⟨1, by omega⟩) (P₁.val + P₂.val) = f₁.val + f₂.val
    rw [map_add, hP₁, hP₂]
  smul_mem' := by
    rintro c f ⟨P, hP⟩
    refine ⟨c • P, ?_⟩
    have hcP : ((c • P : homogeneousSubmodule (Fin 2) K d) :
        MvPolynomial (Fin 2) K) = C c * P.val := by
      rw [SetLike.val_smul, smul_eq_C_mul]
    have hcf : ((c • f : homogeneousSubmodule (Fin (n + 1)) K d) :
        MvPolynomial (Fin (n + 1)) K) = C c * f.val := by
      rw [SetLike.val_smul, smul_eq_C_mul]
    rw [hcP, hcf, map_mul, evalBinHomog_apply, aeval_C, algebraMap_eq, hP]

/-- Definitional carrier formula for `MvPolynomial.binaryFormSubmodule`. -/
theorem binaryFormSubmodule_def (K : Type*) [Field K] (n d : ℕ) (hn : 1 ≤ n) :
    (binaryFormSubmodule K n d hn : Set (homogeneousSubmodule (Fin (n + 1)) K d)) =
      {f | ∃ P : homogeneousSubmodule (Fin 2) K d,
        evalBinHomog (X 0) (X ⟨1, by omega⟩) P.val = f.val} := rfl

/-- Membership characterization for `MvPolynomial.binaryFormSubmodule`. -/
@[simp, grind =]
theorem mem_binaryFormSubmodule_iff {K : Type*} [Field K] {n d : ℕ} {hn : 1 ≤ n}
    {f : homogeneousSubmodule (Fin (n + 1)) K d} :
    f ∈ binaryFormSubmodule K n d hn ↔
      ∃ P : homogeneousSubmodule (Fin 2) K d,
        evalBinHomog (X 0) (X ⟨1, by omega⟩) P.val = f.val := Iff.rfl

/-- Tightness witness for `finrank_le_add_one_of_forall_reducible_of_not_common_dvd`: over any
algebraically closed field `K` (in particular `AlgebraicClosure ℚ`) with `1 ≤ n` and `2 ≤ d`,
`binaryFormSubmodule K n d hn` has exact dimension `d + 1`, has no non-unit common divisor, and has
every member reducible. -/
theorem binaryFormSubmodule_witness (K : Type*) [Field K] [IsAlgClosed K]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    Module.finrank K (binaryFormSubmodule K n d hn) = d + 1 ∧
      (¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
        ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ binaryFormSubmodule K n d hn, g ∣ f.val) ∧
      ∀ f ∈ binaryFormSubmodule K n d hn, ¬ Irreducible f.val := by
  let x₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hx01 : (0 : Fin (n + 1)) ≠ x₁ := by simp [x₁, Fin.ext_iff]
  let ret : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval fun i : Fin (n + 1) ↦ if i = 0 then X 0 else if i = x₁ then X 1 else 0
  have hret_left : ∀ P : MvPolynomial (Fin 2) K,
      ret (evalBinHomog (X 0) (X x₁) P) = P := by
    intro P
    have hcomp : ret.comp (evalBinHomog (X 0) (X x₁)) = AlgHom.id K _ := by
      apply algHom_ext
      intro j
      fin_cases j
      · simp [ret]
      · simp [ret, hx01.symm]
    exact DFunLike.congr_fun hcomp P
  let Lmap : homogeneousSubmodule (Fin 2) K d →ₗ[K] homogeneousSubmodule (Fin (n + 1)) K d :=
    evalBinHomogLinearMap d (isHomogeneous_X K (0 : Fin (n + 1)))
      (isHomogeneous_X K x₁) (Nat.mul_one d)
  have hrange : binaryFormSubmodule K n d hn = LinearMap.range Lmap := by
    ext f
    simp only [mem_binaryFormSubmodule_iff, LinearMap.mem_range, Lmap, evalBinHomogLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff]
    rfl
  have hinj : Function.Injective Lmap := by
    intro P Q hPQ
    apply Subtype.ext
    have hval : evalBinHomog (X 0) (X x₁) P.val = evalBinHomog (X 0) (X x₁) Q.val :=
      congrArg Subtype.val hPQ
    rw [← hret_left P.val, ← hret_left Q.val, hval]
  have hfin : Module.finrank K (binaryFormSubmodule K n d hn) = d + 1 := by
    rw [hrange, LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_homogeneousSubmodule_fin_two]
  have hno_com : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ binaryFormSubmodule K n d hn, g ∣ f.val := by
    rintro ⟨g, hgu, _, hdiv⟩
    let f₀ : homogeneousSubmodule (Fin (n + 1)) K d := ⟨X 0 ^ d, isHomogeneous_X_pow 0 d⟩
    let f₁ : homogeneousSubmodule (Fin (n + 1)) K d := ⟨X x₁ ^ d, isHomogeneous_X_pow x₁ d⟩
    have hf₀ : f₀ ∈ binaryFormSubmodule K n d hn :=
      mem_binaryFormSubmodule_iff.mpr ⟨⟨X 0 ^ d, isHomogeneous_X_pow 0 d⟩, by simp [f₀]⟩
    have hf₁ : f₁ ∈ binaryFormSubmodule K n d hn :=
      mem_binaryFormSubmodule_iff.mpr ⟨⟨X 1 ^ d, isHomogeneous_X_pow 1 d⟩, by simp [x₁, f₁]⟩
    have hg0 : g ∣ X 0 ^ d := hdiv f₀ hf₀
    have hg1 : g ∣ X x₁ ^ d := hdiv f₁ hf₁
    have hrel : IsRelPrime (X (0 : Fin (n + 1)) ^ d : MvPolynomial (Fin (n + 1)) K) (X x₁ ^ d) := by
      refine IsRelPrime.pow (fun p hp0 hp1 ↦ ?_)
      by_contra hp_nu
      have h0p : X (0 : Fin (n + 1)) ∣ p := by
        rcases prime_X.irreducible.dvd_iff.mp hp0 with hu | ha
        · exact (hp_nu hu).elim
        · exact ha.dvd
      exact hx01 (X_dvd_X.mp (h0p.trans hp1))
    exact hgu (hrel hg0 hg1)
  have hred_all : ∀ f ∈ binaryFormSubmodule K n d hn, ¬ Irreducible f.val := by
    intro f hf hirr
    obtain ⟨P, hP⟩ := mem_binaryFormSubmodule_iff.mp hf
    have hP0 : P.val ≠ 0 := fun h0 ↦ hirr.ne_zero (by rw [← hP, h0, map_zero])
    have hP_red : ¬ Irreducible P.val := not_irreducible_of_isAlgClosed_fin_two P.property hd
    rw [P.property.irreducible_iff_not_exists_mul hP0 (by omega)] at hP_red
    push Not at hP_red
    obtain ⟨d₁, d₂, hd₁, hd₂, hsum, A, B, hA, hB, hAB⟩ := hP_red
    have hfA_hom : (evalBinHomog (X 0) (X x₁) A).IsHomogeneous d₁ := by
      simpa using isHomogeneous_evalBinHomog (isHomogeneous_X K (0 : Fin (n + 1)))
        (isHomogeneous_X K x₁) hA
    have hfB_hom : (evalBinHomog (X 0) (X x₁) B).IsHomogeneous d₂ := by
      simpa using isHomogeneous_evalBinHomog (isHomogeneous_X K (0 : Fin (n + 1)))
        (isHomogeneous_X K x₁) hB
    have hf0 : f.val ≠ 0 := hirr.ne_zero
    rw [f.property.irreducible_iff_not_exists_mul hf0 (by omega)] at hirr
    exact hirr ⟨d₁, d₂, hd₁, hd₂, hsum, evalBinHomog (X 0) (X x₁) A,
      evalBinHomog (X 0) (X x₁) B, hfA_hom, hfB_hom, by rw [← hP, hAB, map_mul]⟩
  exact ⟨hfin, hno_com, hred_all⟩

/-- Tightness witness for the Frobenius branch `(n + d / p).choose n` over
`K := AlgebraicClosure (ZMod 2)`: for `1 ≤ n` and even `d ≥ 2`,
`allPderivZeroSubmodule K n d` has dimension `(n + d / 2).choose n`, has no fixed component, and
has every member reducible. -/
theorem allPderivZeroSubmodule_frob_witness {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (heven : 2 ∣ d) :
    let K := AlgebraicClosure (ZMod 2)
    Module.finrank K (allPderivZeroSubmodule K n d) = (n + d / 2).choose n ∧
      (¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
        ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ allPderivZeroSubmodule K n d, g ∣ f.val) ∧
      ∀ f ∈ allPderivZeroSubmodule K n d, ¬ Irreducible f.val := by
  intro K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank K (allPderivZeroSubmodule K n d) = (n + d / 2).choose n :=
    finrank_allPderivZeroSubmodule_eq n heven
  have hred : ∀ f ∈ allPderivZeroSubmodule K n d, ¬ Irreducible f.val :=
    fun f hf ↦ not_irreducible_of_mem_allPderivZeroSubmodule hd hf
  have hno_com : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ allPderivZeroSubmodule K n d, g ∣ f.val := by
    rintro ⟨g, hgu, _, hdiv⟩
    let x₁ : Fin (n + 1) := ⟨1, by omega⟩
    have hx01 : (0 : Fin (n + 1)) ≠ x₁ := by simp [x₁, Fin.ext_iff]
    have hpderiv_Xd (j : Fin (n + 1)) :
        ∀ i : Fin (n + 1), pderiv i ((X j : MvPolynomial (Fin (n + 1)) K) ^ d) = 0 := by
      intro i
      rw [X_pow_eq_monomial, pderiv_monomial, Finsupp.single_apply]
      obtain ⟨k, rfl⟩ := heven
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        have h20 : (2 : K) = 0 := CharP.cast_eq_zero (R := K) 2
        rw [h20, zero_mul, mul_zero, monomial_zero]
      · simp [hij]
    let f₀ : homogeneousSubmodule (Fin (n + 1)) K d := ⟨X 0 ^ d, isHomogeneous_X_pow 0 d⟩
    let f₁ : homogeneousSubmodule (Fin (n + 1)) K d := ⟨X x₁ ^ d, isHomogeneous_X_pow x₁ d⟩
    have hg0 : g ∣ X 0 ^ d := hdiv f₀ (hpderiv_Xd 0)
    have hg1 : g ∣ X x₁ ^ d := hdiv f₁ (hpderiv_Xd x₁)
    have hrel : IsRelPrime (X (0 : Fin (n + 1)) ^ d : MvPolynomial (Fin (n + 1)) K) (X x₁ ^ d) := by
      refine IsRelPrime.pow (fun p hp0 hp1 ↦ ?_)
      by_contra hp_nu
      have h0p : X (0 : Fin (n + 1)) ∣ p := by
        rcases prime_X.irreducible.dvd_iff.mp hp0 with hu | ha
        · exact (hp_nu hu).elim
        · exact ha.dvd
      exact hx01 (X_dvd_X.mp (h0p.trans hp1))
    exact hgu (hrel hg0 hg1)
  exact ⟨hfin, hno_com, hred⟩

/-- Concrete sharpness witness at `(n, d) = (2, 4)` over `AlgebraicClosure (ZMod 2)`: the Frobenius
kernel system has dimension `6 > 5 = d + 1`, no fixed component, and every member reducible. -/
theorem allPderivZeroSubmodule_frob_witness_two_four :
    let K := AlgebraicClosure (ZMod 2)
    Module.finrank K (allPderivZeroSubmodule K 2 4) = 6 ∧
      4 + 1 < Module.finrank K (allPderivZeroSubmodule K 2 4) ∧
      (¬ ∃ g : MvPolynomial (Fin 3) K,
        ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ allPderivZeroSubmodule K 2 4, g ∣ f.val) ∧
      ∀ f ∈ allPderivZeroSubmodule K 2 4, ¬ Irreducible f.val := by
  obtain ⟨hfin, hno, hred⟩ :=
    allPderivZeroSubmodule_frob_witness (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) (by decide : 2 ∣ 4)
  have hfin6 : Module.finrank (AlgebraicClosure (ZMod 2))
      (allPderivZeroSubmodule (AlgebraicClosure (ZMod 2)) 2 4) = 6 :=
    hfin.trans (by decide)
  exact ⟨hfin6, by omega, hno, hred⟩

/-- Concrete sharpness witness at `(n, d) = (3, 2)` over `AlgebraicClosure (ZMod 2)`: the Frobenius
kernel system has dimension `4 > 3 = d + 1`, no fixed component, and every member reducible. -/
theorem allPderivZeroSubmodule_frob_witness_three_two :
    let K := AlgebraicClosure (ZMod 2)
    Module.finrank K (allPderivZeroSubmodule K 3 2) = 4 ∧
      2 + 1 < Module.finrank K (allPderivZeroSubmodule K 3 2) ∧
      (¬ ∃ g : MvPolynomial (Fin 4) K,
        ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ allPderivZeroSubmodule K 3 2, g ∣ f.val) ∧
      ∀ f ∈ allPderivZeroSubmodule K 3 2, ¬ Irreducible f.val := by
  obtain ⟨hfin, hno, hred⟩ :=
    allPderivZeroSubmodule_frob_witness (by decide : 1 ≤ 3) (by decide : 2 ≤ 2) (by decide : 2 ∣ 2)
  have hfin4 : Module.finrank (AlgebraicClosure (ZMod 2))
      (allPderivZeroSubmodule (AlgebraicClosure (ZMod 2)) 3 2) = 4 :=
    hfin.trans (by decide)
  exact ⟨hfin4, by omega, hno, hred⟩

end Witnesses

end MvPolynomial
