module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Monogenicity of Subfields of Cyclotomic Fields

Let $L / \mathbb{Q}$ be a characteristic-zero field extension containing a primitive $m$-th root
of unity $\zeta$ ($m > 1$), and fix $c \in \mathbb{Z}$. Whenever $u = \zeta + c \zeta^{-1}$
generates a proper subfield $\mathbb{Q}(u) < \mathbb{Q}(\zeta)$, we prove that the ring of
integers of $\mathbb{Q}(u)$ is $\mathbb{Z}[u]$ and hence $\mathbb{Q}(u)$ is monogenic.

## Main definitions

* `IsPrimitiveRoot.cyclotomicShiftPoly`: the polynomial
  $\sum_{k=0}^N a_k X^{N-k} (X^2 + c)^k \in \mathbb{Q}[X]$ of degree at most $2N$ whose evaluation
  at $\zeta$ equals $\zeta^N \sum_{k=0}^N a_k (\zeta + c \zeta^{-1})^k$.

## Main results

* `IsPrimitiveRoot.two_mul_finrank_adjoin_le_totient`: if $\mathbb{Q}(\zeta + c \zeta^{-1}) <
  \mathbb{Q}(\zeta)$, then $2 [\mathbb{Q}(\zeta + c \zeta^{-1}) : \mathbb{Q}] \le \varphi(m)$.
* `IsPrimitiveRoot.adjoin_add_mul_inv_lt_iff`: $\mathbb{Q}(\zeta + c \zeta^{-1}) <
  \mathbb{Q}(\zeta)$ if and only if there is a primitive $m$-th root of unity $\beta \ne \zeta$
  with $\beta + c \beta^{-1} = \zeta + c \zeta^{-1}$.
* `IsPrimitiveRoot.integralClosure_adjoin_add_mul_inv_eq_adjoin` and
  `IsPrimitiveRoot.isMonogenic_adjoin_add_mul_inv`: for $\mathbb{Q}(\zeta + c \zeta^{-1}) <
  \mathbb{Q}(\zeta)$, the integral closure of $\mathbb{Z}$ in $\mathbb{Q}(\zeta + c \zeta^{-1})$
  is $\mathbb{Z}[\zeta + c \zeta^{-1}]$ and $\mathbb{Q}(\zeta + c \zeta^{-1})$ is monogenic.
* `IsPrimitiveRoot.isMonogenic_adjoin_add_inv` and
  `IsPrimitiveRoot.isMonogenic_adjoin_sub_inv_of_four_dvd`: specializations to the maximal real
  cyclotomic subfield $\mathbb{Q}(\zeta + \zeta^{-1})$ ($m > 2$) and the imaginary subfield
  $\mathbb{Q}(\zeta - \zeta^{-1})$ ($m > 4$, $4 \mid m$), as well as root-of-unity formulations.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997,
  Proposition 2.16 (`IsPrimitiveRoot.integralClosure_adjoin_add_inv_eq_adjoin` and
  `IsPrimitiveRoot.isMonogenic_adjoin_add_inv`).
* T. Nakahara and S. I. A. Shah, *Monogenesis of the rings of integers in certain imaginary
  abelian fields*, Nagoya Math. J. 168 (2002), 85–92
  (`IsPrimitiveRoot.integralClosure_adjoin_sub_inv_eq_adjoin_of_four_dvd` and
  `IsPrimitiveRoot.isMonogenic_adjoin_sub_inv_of_four_dvd`).
* Michail Karatarakis, Sumandeep Kaur, *Monogenity of the irreducible factors of
  $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials*, arXiv:2609.38844 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace IsPrimitiveRoot

open scoped NumberField
open Polynomial IntermediateField

/-- Auxiliary polynomial $\sum_{k=0}^N a_k X^{N - k} (X^2 + c)^k \in \mathbb{Q}[X]$ used to
relate integral combinations of powers of $\zeta + c \zeta^{-1}$ to polynomials in $\zeta$. -/
@[expose] noncomputable def cyclotomicShiftPoly (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ) :
    Polynomial ℚ :=
  ∑ k : Fin (N + 1),
    Polynomial.C (a k) * Polynomial.X ^ (N - k.val) *
      (Polynomial.X ^ 2 + Polynomial.C (c : ℚ)) ^ k.val

/-- Unfolding lemma for `cyclotomicShiftPoly`. -/
theorem cyclotomicShiftPoly_def (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ) :
    cyclotomicShiftPoly c N a =
      ∑ k : Fin (N + 1),
        Polynomial.C (a k) * Polynomial.X ^ (N - k.val) *
          (Polynomial.X ^ 2 + Polynomial.C (c : ℚ)) ^ k.val :=
  rfl

private lemma natDegree_cyclotomicShiftTerm_le (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ)
    (k : Fin (N + 1)) :
    (Polynomial.C (a k) * Polynomial.X ^ (N - k.val) *
      (Polynomial.X ^ 2 + Polynomial.C (c : ℚ)) ^ k.val).natDegree ≤ N + k.val := by
  have h1 : (Polynomial.C (a k) * Polynomial.X ^ (N - k.val)).natDegree ≤ N - k.val :=
    (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add])
  have hquad : (Polynomial.X ^ 2 + Polynomial.C (c : ℚ)).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; exact max_le le_rfl (Nat.zero_le 2))
  have h2 : ((Polynomial.X ^ 2 + Polynomial.C (c : ℚ)) ^ k.val).natDegree ≤ 2 * k.val :=
    (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left k.val hquad).trans_eq (mul_comm _ _))
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- The degree of `cyclotomicShiftPoly c N a` is at most `2 * N`. -/
theorem natDegree_cyclotomicShiftPoly_le (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ) :
    (cyclotomicShiftPoly c N a).natDegree ≤ 2 * N :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (natDegree_cyclotomicShiftTerm_le c N a k).trans (by have := Nat.lt_succ_iff.mp k.isLt; omega)

/-- The coefficient of `X ^ (2 * N)` in `cyclotomicShiftPoly c N a` is
`a ⟨N, Nat.lt_succ_self N⟩`. -/
theorem coeff_cyclotomicShiftPoly_two_mul (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ) :
    (cyclotomicShiftPoly c N a).coeff (2 * N) = a ⟨N, Nat.lt_succ_self N⟩ := by
  rw [cyclotomicShiftPoly]
  change (Polynomial.lcoeff ℚ (2 * N)) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩]
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul]
    set q : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (c : ℚ)
    have hq_monic : q.Monic := Polynomial.monic_X_pow_add_C (c : ℚ) (by decide : 2 ≠ 0)
    have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
    have hqN_monic : (q ^ N).Monic := hq_monic.pow N
    have hqN_deg : (q ^ N).natDegree = 2 * N := by
      rw [hq_monic.natDegree_pow, hq_deg, mul_comm]
    rw [← hqN_deg, Polynomial.coeff_natDegree, hqN_monic.leadingCoeff, mul_one]
  · intro k _ hk
    have hk_lt : k.val < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hk (Fin.ext h))
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_cyclotomicShiftTerm_le c N a k).trans_lt (by omega))
  · simp

/-- Evaluating `cyclotomicShiftPoly c N a` at a nonzero `ζ` gives
`ζ ^ N * ∑ k, (a k : L) * (ζ + (c : L) * ζ⁻¹) ^ k.1`. -/
theorem aeval_cyclotomicShiftPoly {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : ζ ≠ 0)
    (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ) :
    Polynomial.aeval ζ (cyclotomicShiftPoly c N a) =
      ζ ^ N * ∑ k : Fin (N + 1), (a k : L) * (ζ + (c : L) * ζ⁻¹) ^ k.val := by
  rw [cyclotomicShiftPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_intCast]
  have ha : (algebraMap ℚ L) (a k) = (a k : L) := rfl
  have hquad : ζ ^ 2 + (c : L) = ζ * (ζ + (c : L) * ζ⁻¹) := by field_simp
  have hpow : ζ ^ N = ζ ^ (N - k.val) * ζ ^ k.val := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.isLt)]
  rw [ha, hquad, mul_pow, hpow]
  ring

private lemma inv_eq_pow_sub_one {L : Type*} [Field L] {m : ℕ} (hm : 0 < m) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) : ζ⁻¹ = ζ ^ (m - 1) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel hm, hζ.pow_eq_one]

private lemma add_mul_inv_mem_adjoin {L : Type*} [Field L] [CharZero L] (ζ : L) (c : ℤ) :
    ζ + (c : L) * ζ⁻¹ ∈ ℚ⟮ζ⟯ := by
  have hζ_mem : ζ ∈ ℚ⟮ζ⟯ := IntermediateField.mem_adjoin_simple_self ℚ ζ
  exact add_mem hζ_mem (mul_mem (by simp) (inv_mem hζ_mem))

private lemma restrict_finrank_mul {L : Type*} [Field L] [CharZero L] {u ζ : L}
    (hle : ℚ⟮u⟯ ≤ ℚ⟮ζ⟯) :
    Module.finrank ℚ ℚ⟮u⟯ * Module.finrank (IntermediateField.restrict hle) ℚ⟮ζ⟯ =
      Module.finrank ℚ ℚ⟮ζ⟯ := by
  let F : IntermediateField ℚ ℚ⟮ζ⟯ := IntermediateField.restrict hle
  let : Module.Free ℚ F := Module.Free.of_divisionRing ℚ F
  let : Module.Free F ℚ⟮ζ⟯ := Module.Free.of_divisionRing F ℚ⟮ζ⟯
  rw [(IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finrank_eq]
  exact Module.finrank_mul_finrank ℚ F ℚ⟮ζ⟯

private lemma two_le_finrank_restrict_of_lt {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    2 ≤ Module.finrank (IntermediateField.restrict hproper.le) ℚ⟮ζ⟯ := by
  let F : IntermediateField ℚ ℚ⟮ζ⟯ := IntermediateField.restrict hproper.le
  change 2 ≤ Module.finrank F ℚ⟮ζ⟯
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (hζ.isIntegral (by omega)).tower_top
  have : FiniteDimensional F ℚ⟮ζ⟯ := FiniteDimensional.right ℚ F ℚ⟮ζ⟯
  have h_pos : 0 < Module.finrank F ℚ⟮ζ⟯ := Module.finrank_pos
  have h_ne_one : Module.finrank F ℚ⟮ζ⟯ ≠ 1 := by
    intro h1
    have h_tower := restrict_finrank_mul hproper.le
    rw [show IntermediateField.restrict hproper.le = F from rfl, h1, mul_one] at h_tower
    exact hproper.ne (IntermediateField.eq_of_le_of_finrank_eq hproper.le h_tower)
  omega

/-- If $\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ for a primitive $m$-th root of unity
$\zeta$ ($m > 1$), then $2 [\mathbb{Q}(\zeta + c \zeta^{-1}) : \mathbb{Q}] \le \varphi(m)$. -/
theorem two_mul_finrank_adjoin_le_totient {L : Type*} [Field L] [CharZero L] {m : ℕ}
    (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    2 * Module.finrank ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ ≤ m.totient := by
  have : NeZero m := ⟨by omega⟩
  have : IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have h_tot := IsCyclotomicExtension.Rat.finrank m ℚ⟮ζ⟯
  have h_tower := restrict_finrank_mul hproper.le
  have h2 := two_le_finrank_restrict_of_lt hm hζ c hproper
  calc 2 * Module.finrank ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯
      = Module.finrank ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ * 2 := mul_comm _ _
    _ ≤ Module.finrank ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ *
          Module.finrank (IntermediateField.restrict hproper.le) ℚ⟮ζ⟯ := Nat.mul_le_mul_left _ h2
    _ = m.totient := h_tower.trans h_tot

/-- For a primitive $m$-th root of unity $\zeta$ ($m > 1$) and $c \in \mathbb{Z}$, we have
$\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ if and only if there exists another
primitive $m$-th root of unity $\beta \ne \zeta$ such that
$\beta + c \beta^{-1} = \zeta + c \zeta^{-1}$. -/
theorem adjoin_add_mul_inv_lt_iff {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : 1 < m)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ) :
    ℚ⟮ζ + (c : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯ ↔
      ∃ β : L, IsPrimitiveRoot β m ∧ β ≠ ζ ∧ β + (c : L) * β⁻¹ = ζ + (c : L) * ζ⁻¹ := by
  have hu_mem : ζ + (c : L) * ζ⁻¹ ∈ ℚ⟮ζ⟯ := add_mul_inv_mem_adjoin ζ c
  have hle : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.mpr hu_mem
  have hζ_rat : IsIntegral ℚ ζ := (hζ.isIntegral (by omega)).tower_top
  let ζ' : ℚ⟮ζ⟯ := IntermediateField.AdjoinSimple.gen ℚ ζ
  let u' : ℚ⟮ζ⟯ := ⟨ζ + (c : L) * ζ⁻¹, hu_mem⟩
  have hu'_eq : u' = ζ' + algebraMap ℚ ℚ⟮ζ⟯ (c : ℚ) * ζ'⁻¹ := by
    apply Subtype.ext
    change (u' : L) = (ζ' : L) + ℚ⟮ζ⟯.val (algebraMap ℚ ℚ⟮ζ⟯ (c : ℚ)) * (ζ' : L)⁻¹
    rw [AlgHom.commutes]; simp [u', ζ']
  constructor
  · intro hproper
    let F : IntermediateField ℚ ℚ⟮ζ⟯ := IntermediateField.restrict hproper.le
    have : NeZero m := ⟨by omega⟩
    have : IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζ_rat
    have : FiniteDimensional F ℚ⟮ζ⟯ := FiniteDimensional.right ℚ F ℚ⟮ζ⟯
    have : IsGalois ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.isGalois {m} ℚ ℚ⟮ζ⟯
    have : IsGalois F ℚ⟮ζ⟯ := IsGalois.tower_top_of_isGalois ℚ F ℚ⟮ζ⟯
    have hcard : 1 < Nat.card Gal(ℚ⟮ζ⟯/F) := by
      rw [IsGalois.card_aut_eq_finrank]
      exact lt_of_lt_of_le (by decide) (two_le_finrank_restrict_of_lt hm hζ c hproper)
    have : Finite Gal(ℚ⟮ζ⟯/F) := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype Gal(ℚ⟮ζ⟯/F) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨σ, hσ⟩ := Fintype.exists_ne_of_one_lt_card hcard (1 : Gal(ℚ⟮ζ⟯/F))
    let β' : ℚ⟮ζ⟯ := σ ζ'
    refine ⟨(β' : L), ?_, ?_, ?_⟩
    · have hζ' : IsPrimitiveRoot ζ' m :=
        IsPrimitiveRoot.of_map_of_injective
          (show IsPrimitiveRoot (algebraMap ℚ⟮ζ⟯ L ζ') m by simpa [ζ'] using hζ)
          (algebraMap ℚ⟮ζ⟯ L).injective
      exact (hζ'.map_of_injective σ.injective).map_of_injective (algebraMap ℚ⟮ζ⟯ L).injective
    · intro hβζ
      let pb := IntermediateField.adjoin.powerBasis hζ_rat
      have hid : (σ.restrictScalars ℚ).toAlgHom = AlgHom.id ℚ ℚ⟮ζ⟯ :=
        pb.algHom_ext (by simpa [pb, ζ'] using Subtype.ext hβζ)
      exact hσ (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hid x)
    · have huF : u' ∈ F :=
        (IntermediateField.mem_restrict hproper.le u').mpr
          (IntermediateField.mem_adjoin_simple_self ℚ _)
      have hfix : σ u' = u' := σ.commutes ⟨u', huF⟩
      have hσ_c : σ (algebraMap ℚ ℚ⟮ζ⟯ (c : ℚ)) = algebraMap ℚ ℚ⟮ζ⟯ (c : ℚ) :=
        (σ.restrictScalars ℚ).commutes (c : ℚ)
      have hσ_u' : σ u' = β' + algebraMap ℚ ℚ⟮ζ⟯ (c : ℚ) * β'⁻¹ := by
        rw [hu'_eq, map_add, map_mul, map_inv₀, hσ_c]
      simpa [u', β'] using congrArg (algebraMap ℚ⟮ζ⟯ L) (hσ_u'.symm.trans hfix)
  · rintro ⟨β, hβ, hne, heq⟩
    refine lt_of_le_not_ge hle fun hge ↦ ?_
    have hζu : ζ ∈ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ := hge (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    have hβ_rat : IsIntegral ℚ β := (hβ.isIntegral (by omega)).tower_top
    let pbζ := IntermediateField.adjoin.powerBasis hζ_rat
    let pbβ := IntermediateField.adjoin.powerBasis hβ_rat
    have : NeZero m := ⟨by omega⟩
    have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by omega)
    have hmp : minpoly ℚ pbζ.gen = minpoly ℚ pbβ.gen := by
      simp only [pbζ, pbβ, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
      rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (K := ℚ) hirr,
        ← hβ.minpoly_eq_cyclotomic_of_irreducible (K := ℚ) hirr]
    let φ : ℚ⟮ζ⟯ →ₐ[ℚ] L := ℚ⟮β⟯.val.comp (pbζ.equivOfMinpoly pbβ hmp).toAlgHom
    have hφζ : φ ζ' = β := by
      simp only [φ, AlgHom.comp_apply]
      change (pbζ.equivOfMinpoly pbβ hmp pbζ.gen : L) = β
      rw [PowerBasis.equivOfMinpoly_gen]; simp [pbβ]
    have hφu : φ u' = ζ + (c : L) * ζ⁻¹ := by
      rw [hu'_eq, map_add, map_mul, map_inv₀, AlgHom.commutes, hφζ]
      simpa using heq
    have hu'_int : IsIntegral ℚ u' := by
      rw [IntermediateField.isIntegral_iff,
        show (u' : L) = ζ + algebraMap ℚ L (c : ℚ) * ζ ^ (m - 1) by
          simp [u', inv_eq_pow_sub_one (by omega) hζ]]
      exact hζ_rat.add (isIntegral_algebraMap.mul (hζ_rat.pow (m - 1)))
    have h_sub_eq : ℚ⟮u'⟯.toSubalgebra = Algebra.adjoin ℚ ({u'} : Set ℚ⟮ζ⟯) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu'_int.tower_top.isAlgebraic
    have h_eq_le : Algebra.adjoin ℚ ({u'} : Set ℚ⟮ζ⟯) ≤ AlgHom.equalizer φ ℚ⟮ζ⟯.val :=
      AlgHom.adjoin_le_equalizer φ ℚ⟮ζ⟯.val (Set.eqOn_singleton.mpr hφu)
    have hu_lift : ζ + (c : L) * ζ⁻¹ ∈ IntermediateField.lift ℚ⟮u'⟯ :=
      (IntermediateField.mem_lift u').mpr (IntermediateField.mem_adjoin_simple_self ℚ u')
    have hζ'_mem : ζ' ∈ Algebra.adjoin ℚ ({u'} : Set ℚ⟮ζ⟯) := by
      rw [← h_sub_eq]
      exact (IntermediateField.mem_lift ζ').mp
        ((IntermediateField.adjoin_simple_le_iff.mpr hu_lift) hζu)
    have hφ_eq : φ ζ' = ℚ⟮ζ⟯.val ζ' := h_eq_le hζ'_mem
    rw [hφζ] at hφ_eq
    exact hne hφ_eq

private lemma isIntegral_add_mul_inv {L : Type*} [Field L] {m : ℕ}
    (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ) :
    IsIntegral ℤ (ζ + (c : L) * ζ⁻¹) := by
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (by omega)
  rw [inv_eq_pow_sub_one (by omega) hζ]
  have hc_int : IsIntegral ℤ (algebraMap ℤ L c) := isIntegral_algebraMap
  exact hζ_int.add (by simpa using hc_int.mul (hζ_int.pow (m - 1)))

/-- For a primitive $m$-th root of unity $\zeta$ ($m > 1$) and $c \in \mathbb{Z}$, the element
$\zeta + c \zeta^{-1}$ is an algebraic integer in $\mathbb{Q}(\zeta + c \zeta^{-1})$. -/
theorem isIntegral_adjoin_add_mul_inv {L : Type*} [Field L] [CharZero L] {m : ℕ}
    (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ) :
    IsIntegral ℤ
      (⟨ζ + (c : L) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩ :
        ℚ⟮ζ + (c : L) * ζ⁻¹⟯) := by
  let uK : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ :=
    ⟨ζ + (c : L) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  change IsIntegral ℤ uK
  rw [← isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮ζ + (c : L) * ζ⁻¹⟯) (B := L)]
  exact isIntegral_add_mul_inv hm hζ c

private theorem exists_intCast_eq_of_isIntegral_sum {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ) :
    ∀ (N : ℕ) (a : Fin (N + 1) → ℚ), 2 * N < m.totient →
      IsIntegral ℤ (∑ k : Fin (N + 1), (a k : L) * (ζ + (c : L) * ζ⁻¹) ^ k.val) →
      ∀ k : Fin (N + 1), ∃ z : ℤ, (z : ℚ) = a k
  | 0, a, _, hα, k => by
    rw [Fin.sum_univ_one] at hα
    simp only [Fin.val_zero, pow_zero, mul_one] at hα
    have ha0 : IsIntegral ℤ (a 0) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := L)).mp (by simpa using hα)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha0
    rw [Fin.eq_zero k]
    exact ⟨z, by simpa using hz⟩
  | N + 1, a, hdeg, hα, k => by
    set u : L := ζ + (c : L) * ζ⁻¹
    set α : L := ∑ j : Fin (N + 2), (a j : L) * u ^ j.val
    have hu_mem : u ∈ ℚ⟮ζ⟯ := add_mul_inv_mem_adjoin ζ c
    have hα_mem : α ∈ ℚ⟮ζ⟯ :=
      sum_mem fun j _ ↦ mul_mem (by simp) (pow_mem hu_mem j.val)
    let γ : ℚ⟮ζ⟯ := ⟨ζ ^ (N + 1) * α,
      mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) _) hα_mem⟩
    have hγ_int : IsIntegral ℤ γ := by
      rw [← isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮ζ⟯) (B := L)]
      exact ((hζ.isIntegral (by omega)).pow (N + 1)).mul hα
    have : NeZero m := ⟨by omega⟩
    have : IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    let ζ' : ℚ⟮ζ⟯ := IntermediateField.AdjoinSimple.gen ℚ ζ
    have hζ' : IsPrimitiveRoot ζ' m :=
      IsPrimitiveRoot.of_map_of_injective
        (show IsPrimitiveRoot (algebraMap ℚ⟮ζ⟯ L ζ') m by simpa [ζ'] using hζ)
        (algebraMap ℚ⟮ζ⟯ L).injective
    obtain ⟨y, hy⟩ :=
      (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ').isIntegral_iff.mp hγ_int
    have hy_mem : (y : ℚ⟮ζ⟯) ∈ (Polynomial.aeval (R := ℤ) ζ').range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ ζ']
      exact y.property
    obtain ⟨p, hp⟩ := hy_mem
    change Polynomial.aeval ζ' p = (y : ℚ⟮ζ⟯) at hp
    have hpL : Polynomial.aeval ζ p = ζ ^ (N + 1) * α := by
      let ι : ℚ⟮ζ⟯ →ₐ[ℤ] L := ℚ⟮ζ⟯.val.restrictScalars ℤ
      have h1 : Polynomial.aeval (ι ζ') p = ι (Polynomial.aeval ζ' p) :=
        Polynomial.aeval_algHom_apply ι ζ' p
      have hζ'_eq : ι ζ' = ζ := IntermediateField.AdjoinSimple.coe_gen ℚ ζ
      rw [← hζ'_eq, h1, hp]
      exact congrArg ι hy
    set Φ : ℤ[X] := Polynomial.cyclotomic m ℤ
    set f : ℤ[X] := p %ₘ Φ
    have hΦ_deg : Φ.natDegree = m.totient := Polynomial.natDegree_cyclotomic m ℤ
    have hΦ_ne : Φ ≠ 1 := fun h ↦ by
      have hd := congrArg Polynomial.natDegree h
      rw [hΦ_deg, Polynomial.natDegree_one] at hd
      exact (Nat.totient_pos.mpr (by omega)).ne' hd
    have hf_deg : f.natDegree < m.totient :=
      hΦ_deg ▸ Polynomial.natDegree_modByMonic_lt p (Polynomial.cyclotomic.monic m ℤ) hΦ_ne
    have hΦ_aeval : Polynomial.aeval ζ Φ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ.isRoot_cyclotomic (by omega)
    have hf_aeval : Polynomial.aeval ζ f = ζ ^ (N + 1) * α := by
      have hdiv := congrArg (Polynomial.aeval ζ) (Polynomial.modByMonic_add_div p Φ)
      simp only [map_add, map_mul, hΦ_aeval, zero_mul, add_zero] at hdiv
      exact hdiv.trans hpL
    set g : ℚ[X] := cyclotomicShiftPoly c (N + 1) a
    set fℚ : ℚ[X] := f.map (Int.castRingHom ℚ)
    have hdiff_deg : (g - fℚ).natDegree < m.totient :=
      (Polynomial.natDegree_sub_le g fℚ).trans_lt
        (max_lt ((natDegree_cyclotomicShiftPoly_le c (N + 1) a).trans_lt hdeg)
          (Polynomial.natDegree_map_le.trans_lt hf_deg))
    have hdiff_aeval : Polynomial.aeval ζ (g - fℚ) = 0 := by
      rw [map_sub, aeval_cyclotomicShiftPoly (hζ.ne_zero (by omega)) c (N + 1) a]
      have hfℚ_aeval : Polynomial.aeval ζ fℚ = Polynomial.aeval ζ f := by
        simp only [fℚ, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1; ext z; simp
      rw [hfℚ_aeval, hf_aeval, sub_self]
    have hgf : g = fℚ := by
      by_contra hne
      have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
        Polynomial.cyclotomic.irreducible_rat (by omega)
      have hmin : minpoly ℚ ζ = Polynomial.cyclotomic m ℚ :=
        (hζ.minpoly_eq_cyclotomic_of_irreducible (K := ℚ) hirr).symm
      have hle_deg := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ ζ hdiff_aeval)
        (sub_ne_zero.mpr hne)
      rw [hmin, Polynomial.natDegree_cyclotomic] at hle_deg
      omega
    have hlast : (f.coeff (2 * (N + 1)) : ℚ) = a ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by
      have hcoeff := congrArg (fun q : ℚ[X] ↦ q.coeff (2 * (N + 1))) hgf
      rw [coeff_cyclotomicShiftPoly_two_mul, Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
      exact hcoeff.symm
    let a' : Fin (N + 1) → ℚ := fun j ↦ a j.castSucc
    have hα' : IsIntegral ℤ (∑ j : Fin (N + 1), (a' j : L) * u ^ j.val) := by
      have hsum : α =
          (∑ j : Fin (N + 1), (a' j : L) * u ^ j.val) +
            (a (Fin.last (N + 1)) : L) * u ^ (N + 1) := Fin.sum_univ_castSucc _
      have hlastL : ((f.coeff (2 * (N + 1)) : ℤ) : L) = (a (Fin.last (N + 1)) : L) := by
        simpa [Fin.last] using congrArg (algebraMap ℚ L) hlast
      rw [show ∑ j : Fin (N + 1), (a' j : L) * u ^ j.val =
          α - ((f.coeff (2 * (N + 1)) : ℤ) : L) * u ^ (N + 1) by
        rw [hsum, hlastL, add_sub_cancel_right]]
      exact hα.sub (by simpa using (isIntegral_algebraMap (R := ℤ) (A := L)
        (x := f.coeff (2 * (N + 1)))).mul ((isIntegral_add_mul_inv hm hζ c).pow (N + 1)))
    have ih_res := exists_intCast_eq_of_isIntegral_sum hm hζ c N a' (by omega) hα'
    refine Fin.lastCases ⟨f.coeff (2 * (N + 1)), hlast⟩ ih_res k

/-- If $\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ for a primitive $m$-th root of unity
$\zeta$ ($m > 1$) and $c \in \mathbb{Z}$, then the integral closure of $\mathbb{Z}$ in
$\mathbb{Q}(\zeta + c \zeta^{-1})$ equals $\mathbb{Z}[\zeta + c \zeta^{-1}]$. -/
theorem integralClosure_adjoin_add_mul_inv_eq_adjoin {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    integralClosure ℤ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ =
      Algebra.adjoin ℤ
        ({⟨ζ + (c : L) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} :
          Set ℚ⟮ζ + (c : L) * ζ⁻¹⟯) := by
  let uK : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ :=
    ⟨ζ + (c : L) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have huK_int : IsIntegral ℤ uK := hζ.isIntegral_adjoin_add_mul_inv hm c
  refine le_antisymm ?_ (Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr huK_int))
  intro x hx
  change IsIntegral ℤ x at hx
  have hu_rat : IsIntegral ℚ (ζ + (c : L) * ζ⁻¹) :=
    (isIntegral_add_mul_inv hm hζ c).tower_top
  have : FiniteDimensional ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ :=
    IntermediateField.adjoin.finiteDimensional hu_rat
  let pb := IntermediateField.adjoin.powerBasis hu_rat
  have hfin : pb.dim = Module.finrank ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ :=
    (IntermediateField.adjoin.finrank hu_rat).symm
  have hd_pos : 0 < pb.dim := hfin ▸ Module.finrank_pos
  have hd_le : 2 * pb.dim ≤ m.totient :=
    hfin ▸ hζ.two_mul_finrank_adjoin_le_totient hm c hproper
  set N : ℕ := pb.dim - 1
  have hd_eq : pb.dim = N + 1 := (Nat.sub_add_cancel hd_pos).symm
  have hdeg : 2 * N < m.totient := by omega
  let a : Fin (N + 1) → ℚ := fun k ↦ pb.basis.repr x (Fin.cast hd_eq.symm k)
  have hx_repr : x = ∑ k : Fin (N + 1), algebraMap ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ (a k) * uK ^ k.val := by
    rw [(pb.basis.sum_repr x).symm]
    refine Fintype.sum_equiv (finCongr hd_eq) _ _ fun i ↦ ?_
    simp only [finCongr_apply, Algebra.smul_def, PowerBasis.basis_eq_pow, Fin.val_cast, a]
    rw [show Fin.cast hd_eq.symm (Fin.cast hd_eq i) = i from Fin.ext rfl]
    rfl
  have hxL_int : IsIntegral ℤ (∑ k : Fin (N + 1), (a k : L) * (ζ + (c : L) * ζ⁻¹) ^ k.val) := by
    have hxL : (x : L) = ∑ k : Fin (N + 1), (a k : L) * (ζ + (c : L) * ζ⁻¹) ^ k.val := by
      simpa [uK] using congrArg (algebraMap ℚ⟮ζ + (c : L) * ζ⁻¹⟯ L) hx_repr
    have hx_alg : IsIntegral ℤ (algebraMap ℚ⟮ζ + (c : L) * ζ⁻¹⟯ L x) :=
      (isIntegral_algebraMap_iff (R := ℤ)).mpr hx
    simpa [hxL] using hx_alg
  obtain ⟨z, hz⟩ := Classical.axiom_of_choice
    (exists_intCast_eq_of_isIntegral_sum hm hζ c N a hdeg hxL_int)
  rw [hx_repr]
  refine sum_mem fun k _ ↦ mul_mem ?_ (pow_mem (Algebra.self_mem_adjoin_singleton ℤ uK) k.val)
  rw [show algebraMap ℚ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ (a k) =
      algebraMap ℤ ℚ⟮ζ + (c : L) * ζ⁻¹⟯ (z k) by rw [← hz k]; simp]
  exact Subalgebra.algebraMap_mem _ (z k)

/-- If $\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ for a primitive $m$-th root of unity
$\zeta$ ($m > 1$) and $c \in \mathbb{Z}$, then $\zeta + c \zeta^{-1}$ generates the ring of
integers $\mathcal{O}_{\mathbb{Q}(\zeta + c \zeta^{-1})}$ as a $\mathbb{Z}$-algebra. -/
theorem adjoin_singleton_eq_top_of_lt_cyclotomic {L : Type*} [Field L] [CharZero L] {m : ℕ}
    (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    Algebra.adjoin ℤ
      ({(⟨⟨ζ + (c : L) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩,
        hζ.isIntegral_adjoin_add_mul_inv hm c⟩ : 𝓞 ℚ⟮ζ + (c : L) * ζ⁻¹⟯)} :
        Set (𝓞 ℚ⟮ζ + (c : L) * ζ⁻¹⟯)) = ⊤ := by
  set K := ℚ⟮ζ + (c : L) * ζ⁻¹⟯
  let uK : K := ⟨ζ + (c : L) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  let uInt : 𝓞 K := ⟨uK, hζ.isIntegral_adjoin_add_mul_inv hm c⟩
  rw [eq_top_iff]
  rintro x -
  have hx_mem : (x : K) ∈ integralClosure ℤ K := x.property
  rw [hζ.integralClosure_adjoin_add_mul_inv_eq_adjoin hm c hproper] at hx_mem
  let ι : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have hmap : Subalgebra.map ι (Algebra.adjoin ℤ ({uInt} : Set (𝓞 K))) =
      Algebra.adjoin ℤ ({uK} : Set K) := by rw [AlgHom.map_adjoin_singleton]; rfl
  rw [← hmap, Subalgebra.mem_map] at hx_mem
  obtain ⟨y, hy_mem, hy_eq⟩ := hx_mem
  rwa [← NumberField.RingOfIntegers.ext hy_eq]

/-- If $\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ for a primitive $m$-th root of unity
$\zeta$ ($m > 1$) and $c \in \mathbb{Z}$, then $\mathbb{Q}(\zeta + c \zeta^{-1})$ is monogenic. -/
theorem isMonogenic_adjoin_add_mul_inv {L : Type*} [Field L] [CharZero L] {m : ℕ}
    (hm : 1 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    TauCeti.NumberField.IsMonogenic ℚ⟮ζ + (c : L) * ζ⁻¹⟯ :=
  TauCeti.NumberField.isMonogenic_def.mpr
    ⟨_, hζ.adjoin_singleton_eq_top_of_lt_cyclotomic hm c hproper⟩

private lemma adjoin_add_inv_lt {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : 2 < m)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ℚ⟮ζ + ((1 : ℤ) : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯ := by
  refine (hζ.adjoin_add_mul_inv_lt_iff (by omega) 1).mpr ⟨ζ⁻¹, hζ.inv, ?_, ?_⟩
  · intro hinv
    have hsq : ζ ^ 2 = 1 := by
      have := congrArg (· * ζ) hinv
      rwa [inv_mul_cancel₀ (hζ.ne_zero (by omega)), ← sq, eq_comm] at this
    have hle : m ≤ 2 := Nat.le_of_dvd (by decide) (hζ.dvd_of_pow_eq_one 2 hsq)
    omega
  · simp [add_comm]

/-- For a primitive $m$-th root of unity $\zeta$ with $m > 2$, the integral closure of $\mathbb{Z}$
in the maximal real subfield $\mathbb{Q}(\zeta + \zeta^{-1})$ is $\mathbb{Z}[\zeta + \zeta^{-1}]$.
-/
theorem integralClosure_adjoin_add_inv_eq_adjoin {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 2 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    integralClosure ℤ ℚ⟮ζ + ζ⁻¹⟯ =
      Algebra.adjoin ℤ
        ({⟨ζ + ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮ζ + ζ⁻¹⟯) := by
  have hu : ζ + ((1 : ℤ) : L) * ζ⁻¹ = ζ + ζ⁻¹ := by simp
  have h := hζ.integralClosure_adjoin_add_mul_inv_eq_adjoin (by omega) 1 (adjoin_add_inv_lt hm hζ)
  rw [hu] at h; exact h

/-- For a primitive $m$-th root of unity $\zeta$ with $m > 2$, the maximal real cyclotomic
subfield $\mathbb{Q}(\zeta + \zeta^{-1})$ is monogenic. -/
theorem isMonogenic_adjoin_add_inv {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 2 < m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    TauCeti.NumberField.IsMonogenic ℚ⟮ζ + ζ⁻¹⟯ := by
  have hu : ζ + ((1 : ℤ) : L) * ζ⁻¹ = ζ + ζ⁻¹ := by simp
  have h := hζ.isMonogenic_adjoin_add_mul_inv (by omega) 1 (adjoin_add_inv_lt hm hζ)
  rwa [hu] at h

private lemma isPrimitiveRoot_neg_inv_of_four_dvd {L : Type*} [Field L] {m : ℕ}
    (h4 : 4 ∣ m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    IsPrimitiveRoot (-ζ⁻¹) m := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · have heven : Even m := even_iff_two_dvd.mpr (dvd_trans (by decide) h4)
    rw [neg_pow, heven.neg_one_pow, one_mul, hζ.inv.pow_eq_one]
  · by_cases heven : Even d
    · rw [neg_pow, heven.neg_one_pow, one_mul] at hd
      exact hζ.inv.dvd_of_pow_eq_one d hd
    · rw [Nat.not_even_iff_odd] at heven
      rw [neg_pow, heven.neg_one_pow, neg_one_mul, neg_eq_iff_eq_neg] at hd
      have h2d : (ζ⁻¹) ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, hd, neg_one_sq]
      have h2d' : 2 ∣ d :=
        Nat.dvd_of_mul_dvd_mul_left (by decide)
          (dvd_trans h4 (hζ.inv.dvd_of_pow_eq_one (2 * d) h2d))
      exact absurd (even_iff_two_dvd.mpr h2d') (Nat.not_even_iff_odd.mpr heven)

private lemma adjoin_sub_inv_lt_of_four_dvd {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 4 < m) (h4 : 4 ∣ m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ℚ⟮ζ + ((-1 : ℤ) : L) * ζ⁻¹⟯ < ℚ⟮ζ⟯ := by
  refine (hζ.adjoin_add_mul_inv_lt_iff (by omega) (-1)).mpr
    ⟨-ζ⁻¹, isPrimitiveRoot_neg_inv_of_four_dvd h4 hζ, ?_, ?_⟩
  · intro hneg
    have h4pow : ζ ^ 4 = 1 := by
      have hsq : ζ ^ 2 = -1 := by
        have := congrArg (· * ζ) hneg
        rwa [neg_mul, inv_mul_cancel₀ (hζ.ne_zero (by omega)), ← sq, eq_comm] at this
      rw [show 4 = 2 * 2 by rfl, pow_mul, hsq]; norm_num
    have hle : m ≤ 4 := Nat.le_of_dvd (by decide) (hζ.dvd_of_pow_eq_one 4 h4pow)
    omega
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, inv_neg, inv_inv]
    ring

/-- For a primitive $m$-th root of unity $\zeta$ with $m > 4$ and $4 \mid m$, the integral closure
of $\mathbb{Z}$ in $\mathbb{Q}(\zeta - \zeta^{-1})$ is $\mathbb{Z}[\zeta - \zeta^{-1}]$. -/
theorem integralClosure_adjoin_sub_inv_eq_adjoin_of_four_dvd {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 4 < m) (h4 : 4 ∣ m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    integralClosure ℤ ℚ⟮ζ - ζ⁻¹⟯ =
      Algebra.adjoin ℤ
        ({⟨ζ - ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮ζ - ζ⁻¹⟯) := by
  have hu : ζ + ((-1 : ℤ) : L) * ζ⁻¹ = ζ - ζ⁻¹ := by simp [sub_eq_add_neg]
  have h := hζ.integralClosure_adjoin_add_mul_inv_eq_adjoin (by omega) (-1)
    (adjoin_sub_inv_lt_of_four_dvd hm h4 hζ)
  rw [hu] at h; exact h

/-- For a primitive $m$-th root of unity $\zeta$ with $m > 4$ and $4 \mid m$, the field
$\mathbb{Q}(\zeta - \zeta^{-1})$ is monogenic. -/
theorem isMonogenic_adjoin_sub_inv_of_four_dvd {L : Type*} [Field L] [CharZero L]
    {m : ℕ} (hm : 4 < m) (h4 : 4 ∣ m) {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    TauCeti.NumberField.IsMonogenic ℚ⟮ζ - ζ⁻¹⟯ := by
  have hu : ζ + ((-1 : ℤ) : L) * ζ⁻¹ = ζ - ζ⁻¹ := by simp [sub_eq_add_neg]
  have h := hζ.isMonogenic_adjoin_add_mul_inv (by omega) (-1)
    (adjoin_sub_inv_lt_of_four_dvd hm h4 hζ)
  rwa [hu] at h

private lemma four_lt_and_four_dvd_orderOf {L : Type*} [Field L] [CharZero L] {N : ℕ}
    (hN : 1 ≤ N) {α : L} (hpow : α ^ (2 * N) = -1) (hsq : α ^ 2 ≠ -1) :
    4 < orderOf α ∧ 4 ∣ orderOf α := by
  have h4N : α ^ (4 * N) = 1 := by
    rw [show 4 * N = 2 * N * 2 by ring, pow_mul, hpow]; norm_num
  have hm_pos : 0 < orderOf α :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4 * N, by omega, h4N⟩)
  obtain ⟨q, hmq⟩ := orderOf_dvd_iff_pow_eq_one.mpr h4N
  have hq_odd : ¬ 2 ∣ q := by
    rintro ⟨q', rfl⟩
    have h2N_one : α ^ (2 * N) = 1 := orderOf_dvd_iff_pow_eq_one.mp ⟨q', by linarith⟩
    exact absurd (hpow ▸ h2N_one) (by norm_num)
  have hcop : Nat.Coprime 4 q :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hq_odd).pow_left 2
  have h4_dvd : 4 ∣ orderOf α := hcop.dvd_of_dvd_mul_right ⟨N, by rw [hmq]⟩
  have hm_ne_four : orderOf α ≠ 4 := by
    intro hm4
    have hα4 : α ^ 4 = 1 := hm4 ▸ pow_orderOf_eq_one α
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : α ^ (2 * (k + k)) = 1 := by
        rw [show 2 * (k + k) = 4 * k by ring, pow_mul, hα4, one_pow]
      exact absurd (hpow ▸ h1) (by norm_num)
    · have h2 : α ^ (2 * (2 * k + 1)) = α ^ 2 := by
        rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring, pow_add, pow_mul, hα4, one_pow, one_mul]
      exact hsq (hpow ▸ h2).symm
  exact ⟨lt_of_le_of_ne (Nat.le_of_dvd hm_pos h4_dvd) hm_ne_four.symm, h4_dvd⟩

private lemma isPrimitiveRoot_orderOf {M : Type*} [CommMonoid M] (x : M) :
    IsPrimitiveRoot x (orderOf x) := by
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨pow_orderOf_eq_one x, fun d hd ↦ orderOf_dvd_iff_pow_eq_one.mpr hd⟩

/-- If $N \ge 1$, $\alpha^{2N} = -1$, and $\alpha^2 \ne -1$ in a field of characteristic zero,
then the integral closure of $\mathbb{Z}$ in $\mathbb{Q}(\alpha - \alpha^{-1})$ is
$\mathbb{Z}[\alpha - \alpha^{-1}]$. -/
theorem integralClosure_adjoin_sub_inv_eq_adjoin_of_pow_two_mul_eq_neg_one
    {L : Type*} [Field L] [CharZero L] {N : ℕ} (hN : 1 ≤ N) {α : L}
    (hpow : α ^ (2 * N) = -1) (hsq : α ^ 2 ≠ -1) :
    integralClosure ℤ ℚ⟮α - α⁻¹⟯ =
      Algebra.adjoin ℤ
        ({⟨α - α⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮α - α⁻¹⟯) := by
  obtain ⟨hm4, h4⟩ := four_lt_and_four_dvd_orderOf hN hpow hsq
  exact (isPrimitiveRoot_orderOf α).integralClosure_adjoin_sub_inv_eq_adjoin_of_four_dvd hm4 h4

/-- If $N \ge 1$, $\alpha^{2N} = -1$, and $\alpha^2 \ne -1$ in a field of characteristic zero,
then $\mathbb{Q}(\alpha - \alpha^{-1})$ is monogenic. -/
theorem isMonogenic_adjoin_sub_inv_of_pow_two_mul_eq_neg_one
    {L : Type*} [Field L] [CharZero L] {N : ℕ} (hN : 1 ≤ N) {α : L}
    (hpow : α ^ (2 * N) = -1) (hsq : α ^ 2 ≠ -1) :
    TauCeti.NumberField.IsMonogenic ℚ⟮α - α⁻¹⟯ := by
  obtain ⟨hm4, h4⟩ := four_lt_and_four_dvd_orderOf hN hpow hsq
  exact (isPrimitiveRoot_orderOf α).isMonogenic_adjoin_sub_inv_of_four_dvd hm4 h4

private lemma two_lt_orderOf_of_isRootOfUnity {L : Type*} [Field L] {α : L}
    (hroot : ∃ m : ℕ, 0 < m ∧ α ^ m = 1) (hsq : α ^ 2 ≠ 1) :
    2 < orderOf α := by
  have hpos : 0 < orderOf α := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr hroot)
  have hne1 : orderOf α ≠ 1 := fun h1 ↦
    hsq (by rw [show α = 1 by simpa [h1] using pow_orderOf_eq_one α, one_pow])
  have hne2 : orderOf α ≠ 2 := fun h2 ↦
    hsq (by simpa [h2] using pow_orderOf_eq_one α)
  omega

/-- If $\alpha$ is a root of unity with $\alpha^2 \ne 1$ in a field of characteristic zero, then
the integral closure of $\mathbb{Z}$ in $\mathbb{Q}(\alpha + \alpha^{-1})$ is
$\mathbb{Z}[\alpha + \alpha^{-1}]$. -/
theorem integralClosure_adjoin_add_inv_eq_adjoin_of_isRootOfUnity
    {L : Type*} [Field L] [CharZero L] {α : L}
    (hroot : ∃ m : ℕ, 0 < m ∧ α ^ m = 1) (hsq : α ^ 2 ≠ 1) :
    integralClosure ℤ ℚ⟮α + α⁻¹⟯ =
      Algebra.adjoin ℤ
        ({⟨α + α⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮α + α⁻¹⟯) :=
  (isPrimitiveRoot_orderOf α).integralClosure_adjoin_add_inv_eq_adjoin
    (two_lt_orderOf_of_isRootOfUnity hroot hsq)

/-- If $\alpha$ is a root of unity with $\alpha^2 \ne 1$ in a field of characteristic zero, then
$\mathbb{Q}(\alpha + \alpha^{-1})$ is monogenic. -/
theorem isMonogenic_adjoin_add_inv_of_isRootOfUnity
    {L : Type*} [Field L] [CharZero L] {α : L}
    (hroot : ∃ m : ℕ, 0 < m ∧ α ^ m = 1) (hsq : α ^ 2 ≠ 1) :
    TauCeti.NumberField.IsMonogenic ℚ⟮α + α⁻¹⟯ :=
  (isPrimitiveRoot_orderOf α).isMonogenic_adjoin_add_inv
    (two_lt_orderOf_of_isRootOfUnity hroot hsq)

end IsPrimitiveRoot
