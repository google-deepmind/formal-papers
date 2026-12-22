/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.DihedralSubgroups
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.IntegralDomain

/-!
# Semisimple Element Orders and Dihedral Point-Stabilizer Subgroups in `PSL(2, k)`

This module establishes the semisimple element-order dichotomy and point-stabilizer subgroup
structure for $\mathrm{PSL}(2, k)$ over finite fields $k$ of arbitrary prime characteristic $p$
(both $p = 2$ and odd $p$):

1. **Semisimple element orders**: over a finite field $k$ with $\lvert k \rvert = p^s$ and
   $d = \gcd(2, p - 1)$, every element $g \in \mathrm{PSL}(2, k)$ with $p \nmid \mathrm{ord}(g)$
   has order dividing $(p^s - 1)/d$ or $(p^s + 1)/d$.
2. **Cyclicity of $p'$-stabilizers on $\mathbb{P}^1(\overline{k})$**: over a field $k$ of prime
   characteristic $p$, every subgroup $C \le \mathrm{PSL}(2, k)$ with $p \nmid \lvert C \rvert$
   fixing a point of $\mathbb{P}^1(\overline{k})$ is cyclic.
3. **Dihedral embedding of index-$\le 2$ overgroups**: over a finite field $k$ of cardinality
   $p^s$ and characteristic $p$, every subgroup $H \le \mathrm{PSL}(2, k)$ admitting a subgroup
   $C \le H$ of index at most $2$ with $p \nmid \lvert C \rvert$ fixing a point of
   $\mathbb{P}^1(\overline{k})$ embeds into $\mathrm{DihedralGroup}((p^s - 1)/d)$ or
   $\mathrm{DihedralGroup}((p^s + 1)/d)$.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.orderOf_dvd_card_sub_one_div_or_add_one_div_of_not_dvd`.
* `Matrix.ProjectiveSpecialLinearGroup.isCyclic_of_fix_onePoint_algClosure_of_not_dvd`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_dihedral_of_stab_index_le_two_algClosure`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups
open OnePoint

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

namespace Matrix.ProjectiveSpecialLinearGroup

section SemisimpleAndDihedral

private lemma exp_pos_and_div_pos {k : Type*} [Field k] [Finite k] (p s : ℕ)
    [hp : Fact p.Prime] (hcard : Nat.card k = p ^ s) :
    1 ≤ s ∧ 1 ≤ (p ^ s - 1) / Nat.gcd 2 (p - 1) ∧ 2 ≤ (p ^ s + 1) / Nat.gcd 2 (p - 1) := by
  have hk_gt1 : 1 < Nat.card k := Finite.one_lt_card
  have hs1 : 1 ≤ s := by
    by_contra hs0; have hs_eq : s = 0 := by omega
    rw [hs_eq, pow_zero] at hcard; omega
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hps_ge : p ≤ p ^ s := Nat.le_self_pow (by omega) p
  rcases eq_or_ne p 2 with rfl | hp_ne2
  · have hd : Nat.gcd 2 (2 - 1) = 1 := by decide
    rw [hd, Nat.div_one, Nat.div_one]; exact ⟨hs1, by omega, by omega⟩
  · have hp_odd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)
    obtain ⟨u, hu⟩ := Odd.pow hp_odd (n := s)
    obtain ⟨r, hr⟩ := hp_odd
    have hd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left ⟨r, by omega⟩
    rw [hd]; exact ⟨hs1, by omega, by omega⟩

private lemma cayley_hamilton_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : A.det = 1) : A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet
  rw [sq, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma charP_matrix_fin_two {K : Type*} [Field K] (p : ℕ) [CharP K p] :
    CharP (Matrix (Fin 2) (Fin 2) K) p :=
  ⟨fun m ↦ ⟨fun hm ↦ (CharP.cast_eq_zero_iff K p m).mp
      (by simpa [Matrix.natCast_apply] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X 0 0) hm),
    fun hd ↦ by
      have hm : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).mpr hd
      ext i j; simp [Matrix.natCast_apply, hm]⟩⟩

private lemma psl_pow_eq_one_of_algClosure_pow_eq_scalar {k : Type*} [Field k]
    (M : SL(2, k)) {m : ℕ} {c : AlgebraicClosure k} (hc_sq : c ^ 2 = 1)
    (hAm : ((Matrix.SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) M :
      SL(2, AlgebraicClosure k)) : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)) ^ m =
        c • (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k))) :
    (M : PSL(2, k)) ^ m = 1 := by
  let ι := algebraMap k (AlgebraicClosure k)
  rw [← Matrix.SpecialLinearGroup.coe_pow, ← map_pow] at hAm
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
  · left
    apply Subtype.ext; ext i j; apply ι.injective
    have hij := congrArg (fun X ↦ X i j) (hAm.trans (one_smul _ _))
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply] at hij
    simpa [Matrix.one_apply] using hij
  · right
    apply Subtype.ext; ext i j; apply ι.injective
    have hij := congrArg (fun X ↦ X i j) (hAm.trans (neg_one_smul _ _))
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply] at hij
    simpa [Matrix.one_apply] using hij

private lemma matrix_pow_eq_scalar_of_root {L : Type*} [Field L]
    {A : Matrix (Fin 2) (Fin 2) L} (hdet : A.det = 1)
    {μ : L} (hμ0 : μ ≠ 0) (htr : μ + μ⁻¹ = A.trace) (hμ_ne : μ ≠ μ⁻¹)
    {m : ℕ} {c : L} (hc_sq : c ^ 2 = 1) (hμm : μ ^ m = c) :
    A ^ m = c • (1 : Matrix (Fin 2) (Fin 2) L) := by
  have hch : A ^ 2 = (μ + μ⁻¹) • A - 1 := htr.symm ▸ cayley_hamilton_fin_two A hdet
  set B₁ : Matrix (Fin 2) (Fin 2) L := A - μ • 1
  set B₂ : Matrix (Fin 2) (Fin 2) L := A - μ⁻¹ • 1
  have hAB₁ : A * B₁ = μ⁻¹ • B₁ := by
    dsimp only [B₁]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← sq, hch, smul_sub, smul_smul,
      inv_mul_cancel₀ hμ0, one_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAB₂ : A * B₂ = μ • B₂ := by
    dsimp only [B₂]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← sq, hch, smul_sub, smul_smul,
      mul_inv_cancel₀ hμ0, one_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hpow₁ : ∀ n : ℕ, A ^ n * B₁ = (μ⁻¹) ^ n • B₁ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hAB₁, Matrix.mul_smul, ih, smul_smul, mul_comm, pow_succ]
  have hpow₂ : ∀ n : ℕ, A ^ n * B₂ = μ ^ n • B₂ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hAB₂, Matrix.mul_smul, ih, smul_smul, mul_comm, pow_succ]
  have hinv_m : (μ⁻¹) ^ m = c := by
    rw [inv_pow, hμm]; rcases sq_eq_one_iff.mp hc_sq with rfl | rfl <;> simp
  have hdiff : B₂ - B₁ = (μ - μ⁻¹) • (1 : Matrix (Fin 2) (Fin 2) L) := by
    dsimp only [B₁, B₂]; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine (smul_right_inj (sub_ne_zero.mpr hμ_ne)).mp ?_
  calc (μ - μ⁻¹) • A ^ m
      = A ^ m * (B₂ - B₁) := by rw [hdiff, Matrix.mul_smul, Matrix.mul_one]
    _ = A ^ m * B₂ - A ^ m * B₁ := Matrix.mul_sub _ _ _
    _ = c • B₂ - c • B₁ := by rw [hpow₂ m, hpow₁ m, hμm, hinv_m]
    _ = (μ - μ⁻¹) • (c • 1) := by rw [← smul_sub, hdiff, smul_comm]

/-- Over a finite field `k` of cardinality `p ^ s` and characteristic `p`, every element
`g ∈ PSL(2, k)` whose order is not divisible by `p` has order dividing `(p ^ s - 1) / d` or
`(p ^ s + 1) / d`, where `d = Nat.gcd 2 (p - 1)`. -/
theorem orderOf_dvd_card_sub_one_div_or_add_one_div_of_not_dvd {k : Type*} [Field k]
    [Finite k] (p s : ℕ) [hp : Fact p.Prime] [CharP k p] (hcard : Nat.card k = p ^ s)
    {g : PSL(2, k)} (hg : ¬ p ∣ orderOf g) :
    orderOf g ∣ (p ^ s - 1) / Nat.gcd 2 (p - 1) ∨
      orderOf g ∣ (p ^ s + 1) / Nat.gcd 2 (p - 1) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hs_pos := (exp_pos_and_div_pos p s hcard).1
  by_cases hg1 : g = 1
  · subst hg1; exact Or.inl (by simp)
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  let L := AlgebraicClosure k
  let ι : k →+* L := algebraMap k L
  let A : Matrix (Fin 2) (Fin 2) L := (Matrix.SpecialLinearGroup.map ι M : Matrix (Fin 2) (Fin 2) L)
  have hAdet : A.det = 1 := (Matrix.SpecialLinearGroup.map ι M).det_coe
  set t : L := A.trace
  have ht_frob : t ^ (p ^ s) = t := by
    have ht_eq : t = ι ((M : Matrix (Fin 2) (Fin 2) k).trace) := by
      simp [t, A, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map_apply_coe]
    rw [ht_eq, ← map_pow]; congr 1
    set trk := (M : Matrix (Fin 2) (Fin 2) k).trace
    by_cases htr0 : trk = 0
    · rw [htr0, zero_pow (pow_ne_zero s hp.out.ne_zero)]
    · let u : kˣ := Units.mk0 trk htr0
      have hu : u ^ (p ^ s - 1) = 1 := by
        have h1 : u ^ Fintype.card kˣ = 1 := pow_card_eq_one
        rwa [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard] at h1
      rw [← Nat.sub_add_cancel (Nat.one_le_pow s p hp.out.pos), pow_succ,
        ← Units.val_mk0 htr0, ← Units.val_pow_eq_pow_val, hu, Units.val_one, one_mul]
  let P : Polynomial L := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have hP_deg : P.degree = 2 := by
    dsimp only [P]
    have h1 : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X).degree = 2 := by
      refine (Polynomial.degree_sub_eq_left_of_degree_lt ?_).trans (Polynomial.degree_X_pow 2)
      calc (Polynomial.C t * Polynomial.X).degree
          ≤ (Polynomial.C t).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X.le
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial L).degree := (Polynomial.degree_X_pow 2).symm
    exact (Polynomial.degree_add_eq_left_of_degree_lt
      (by rw [h1, Polynomial.degree_one]; decide)).trans h1
  obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root P (by rw [hP_deg]; decide)
  have hμ_eq : μ ^ 2 - t * μ + 1 = 0 := by simpa [P] using hμ_root
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0] at hμ_eq; norm_num at hμ_eq
  have hμ_sum : μ + μ⁻¹ = t :=
    mul_right_cancel₀ hμ0 (by rw [add_mul, inv_mul_cancel₀ hμ0]; linear_combination hμ_eq)
  have hμ_ne : μ ≠ μ⁻¹ := by
    intro hEq
    have hμ_sq : μ ^ 2 = 1 := mul_right_cancel₀ hμ0 <| by
      calc μ ^ 2 * μ = μ * (μ * μ) := by ring
        _ = μ * (μ * μ⁻¹) := by nth_rw 3 [hEq]
        _ = 1 * μ := by rw [mul_inv_cancel₀ hμ0, mul_one, one_mul]
    have htr2 : A.trace = 2 * μ := by change t = 2 * μ; rw [← hμ_sum, ← hEq, two_mul]
    have hnilp2 : (A - μ • 1) ^ 2 = 0 := by
      have hch := cayley_hamilton_fin_two A hAdet
      have hexp : (A - μ • (1 : Matrix (Fin 2) (Fin 2) L)) ^ 2 =
          A ^ 2 - (2 * μ) • A + (μ ^ 2) • 1 := by
        rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← sq, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul, ← sq]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hexp, hch, htr2, hμ_sq, one_smul]
      abel
    have hnilp_p : (A - μ • 1) ^ p = 0 := by
      rw [← Nat.add_sub_of_le hp.out.two_le, pow_add, hnilp2, zero_mul]
    have hcharM : CharP (Matrix (Fin 2) (Fin 2) L) p := charP_matrix_fin_two p
    have hAp : A ^ p = (μ ^ p) • 1 := by
      have hsub : (A - μ • 1) ^ p = A ^ p - (μ • 1) ^ p :=
        sub_pow_char_of_commute (p := p) ((Commute.one_right A).smul_right μ)
      rw [smul_pow, one_pow] at hsub
      exact sub_eq_zero.mp (hsub.symm.trans hnilp_p)
    have hμp_sq : (μ ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hμ_sq, one_pow]
    have hgp := psl_pow_eq_one_of_algClosure_pow_eq_scalar M hμp_sq hAp
    rcases hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hgp) with h1 | hp_eq
    · exact hg1 (orderOf_eq_one_iff.mp h1)
    · exact hg (hp_eq ▸ dvd_rfl)
  have hμ_frob : μ ^ (p ^ s) = μ ∨ μ ^ (p ^ s) = μ⁻¹ := by
    have hf : (μ + μ⁻¹) ^ (p ^ s) = μ + μ⁻¹ := by rwa [hμ_sum]
    rw [add_pow_char_pow, inv_pow] at hf
    have hprod : (μ ^ (p ^ s) - μ) * (μ * μ ^ (p ^ s) - 1) = 0 := by
      have hf' := congrArg (fun x ↦ μ * (x * μ ^ (p ^ s))) hf
      rw [add_mul, inv_mul_cancel₀ (pow_ne_zero _ hμ0), add_mul, mul_add, mul_add,
        ← mul_assoc μ μ⁻¹, mul_inv_cancel₀ hμ0, one_mul] at hf'
      linear_combination hf'
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (mul_left_cancel₀ hμ0 (by rw [mul_inv_cancel₀ hμ0]; exact sub_eq_zero.mp h2))
  have hfinish : ∀ E : ℕ, (p ≠ 2 → 2 * (E / 2) = E ∧ Nat.gcd 2 (p - 1) = 2) →
      μ ^ E = 1 → orderOf (M : PSL(2, k)) ∣ E / Nat.gcd 2 (p - 1) := by
    intro E hdodd hμE
    set m := E / Nat.gcd 2 (p - 1)
    obtain ⟨c, hc_sq, hμm⟩ : ∃ c : L, c ^ 2 = 1 ∧ μ ^ m = c := by
      rcases eq_or_ne p 2 with rfl | hp_ne2
      · exact ⟨1, one_pow 2, by simpa [m] using hμE⟩
      · obtain ⟨hE2, hd_eq⟩ := hdodd hp_ne2
        exact ⟨μ ^ m, by dsimp only [m]; rw [hd_eq, ← pow_mul, mul_comm, hE2, hμE], rfl⟩
    exact orderOf_dvd_of_pow_eq_one (psl_pow_eq_one_of_algClosure_pow_eq_scalar M hc_sq
      (matrix_pow_eq_scalar_of_root hAdet hμ0 hμ_sum hμ_ne hc_sq hμm))
  have hparity : ∀ hp_ne2 : p ≠ 2,
      (2 * ((p ^ s - 1) / 2) = p ^ s - 1 ∧ Nat.gcd 2 (p - 1) = 2) ∧
        (2 * ((p ^ s + 1) / 2) = p ^ s + 1 ∧ Nat.gcd 2 (p - 1) = 2) := by
    intro hp_ne2
    have hp_odd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)
    obtain ⟨u, hu⟩ := Odd.pow hp_odd (n := s)
    obtain ⟨r, hr⟩ := hp_odd
    have hd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left ⟨r, by omega⟩
    have hu1 : 1 ≤ u := by
      have := hp.out.two_le; have := Nat.le_self_pow (by omega : s ≠ 0) p; omega
    exact ⟨⟨by omega, hd⟩, ⟨by omega, hd⟩⟩
  rcases hμ_frob with h1 | h2
  · refine Or.inl (hfinish (p ^ s - 1) (fun hp_ne2 ↦ (hparity hp_ne2).1) ?_)
    exact mul_right_cancel₀ hμ0
      (by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow s p hp.out.pos), one_mul]; exact h1)
  · refine Or.inr (hfinish (p ^ s + 1) (fun hp_ne2 ↦ (hparity hp_ne2).2) ?_)
    rw [pow_succ, h2, inv_mul_cancel₀ hμ0]

private noncomputable def borelDiagSqHom (L : Type*) [Field L] [DecidableEq L] :
    MulAction.stabilizer PSL(2, L) (∞ : OnePoint L) →* Lˣ where
  toFun g :=
    Quotient.liftOn' g.val
      (fun M : SL(2, L) ↦ if h : (M : Matrix (Fin 2) (Fin 2) L) 0 0 = 0 then 1
        else Units.mk0 ((M : Matrix (Fin 2) (Fin 2) L) 0 0 ^ 2) (pow_ne_zero 2 h))
      fun M₁ M₂ hEq ↦ by
        rcases mk_eq_mk_iff.mp (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hEq))
          with rfl | rfl
        · rfl
        · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero, even_two,
            Even.neg_pow]
  map_one' := by
    change (if h : ((1 : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) 0 0 = 0 then 1
      else Units.mk0 _ (pow_ne_zero 2 h)) = 1
    simp
  map_mul' g₁ g₂ := by
    obtain ⟨M₁, hM₁⟩ := QuotientGroup.mk_surjective g₁.val
    obtain ⟨M₂, hM₂⟩ := QuotientGroup.mk_surjective g₂.val
    have hc₁ : (M₁ : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 :=
      (mk_smul_infty_eq_infty_iff M₁).mp (hM₁.symm ▸ g₁.property)
    have hc₂ : (M₂ : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 :=
      (mk_smul_infty_eq_infty_iff M₂).mp (hM₂.symm ▸ g₂.property)
    have ha₁ : (M₁ : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
      have hd := M₁.det_coe; rw [Matrix.det_fin_two, hc₁, mul_zero, sub_zero] at hd
      exact left_ne_zero_of_mul_eq_one hd
    have ha₂ : (M₂ : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
      have hd := M₂.det_coe; rw [Matrix.det_fin_two, hc₂, mul_zero, sub_zero] at hd
      exact left_ne_zero_of_mul_eq_one hd
    have hmul_eq : g₁.val * g₂.val = ((M₁ * M₂ : SL(2, L)) : PSL(2, L)) := by
      rw [QuotientGroup.mk_mul, hM₁, hM₂]
    have ha₁₂ : ((M₁ * M₂ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) 0 0 =
        (M₁ : Matrix (Fin 2) (Fin 2) L) 0 0 * (M₂ : Matrix (Fin 2) (Fin 2) L) 0 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
    have ha₁₂_ne : ((M₁ * M₂ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 :=
      ha₁₂ ▸ mul_ne_zero ha₁ ha₂
    change Quotient.liftOn' (g₁.val * g₂.val) _ _ =
      Quotient.liftOn' g₁.val _ _ * Quotient.liftOn' g₂.val _ _
    rw [hmul_eq, ← hM₁, ← hM₂]
    simp only [Quotient.liftOn'_mk'', ha₁₂_ne, ha₁, ha₂, ↓reduceDIte]
    apply Units.ext; simp [ha₁₂, mul_pow]

private lemma mem_ker_borelDiagSqHom_iff {L : Type*} [Field L] [DecidableEq L]
    {g : MulAction.stabilizer PSL(2, L) (∞ : OnePoint L)} :
    g ∈ (borelDiagSqHom L).ker ↔ ∃ x : L, g.val = upperRightHom x := by
  rw [MonoidHom.mem_ker]
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective g.val
  have hc : (M : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 :=
    (mk_smul_infty_eq_infty_iff M).mp (hM.symm ▸ g.property)
  have hdet : (M : Matrix (Fin 2) (Fin 2) L) 0 0 * (M : Matrix (Fin 2) (Fin 2) L) 1 1 = 1 := by
    have hd := M.det_coe; rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  have ha : (M : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  constructor
  · intro hg
    change Quotient.liftOn' g.val _ _ = 1 at hg
    rw [← hM, Quotient.liftOn'_mk''] at hg
    simp only [ha, ↓reduceDIte] at hg
    have hsq : (M : Matrix (Fin 2) (Fin 2) L) 0 0 ^ 2 = 1 := congrArg Units.val hg
    have hd : (M : Matrix (Fin 2) (Fin 2) L) 0 0 = (M : Matrix (Fin 2) (Fin 2) L) 1 1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · rw [h1] at hdet ⊢; simpa using hdet.symm
      · rw [hneg] at hdet ⊢; linear_combination hdet
    exact ⟨_, hM.symm.trans (mk_eq_upperRightHom M hc hd)⟩
  · rintro ⟨x, hx⟩
    rw [upperRightHom_apply] at hx
    have hMx := hM.trans hx
    change Quotient.liftOn' g.val _ _ = 1
    rw [← hM, hMx, Quotient.liftOn'_mk'']
    simp [Matrix.SpecialLinearGroup.transvection_coe]

/-- Over a field `k` of prime characteristic `p`, every subgroup `C ≤ PSL(2, k)` with
`¬ p ∣ Nat.card C` that fixes a point `x₀ : OnePoint (AlgebraicClosure k)` is cyclic. -/
theorem isCyclic_of_fix_onePoint_algClosure_of_not_dvd {k : Type*} [Field k]
    [DecidableEq (AlgebraicClosure k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {C : Subgroup PSL(2, k)} (hpC : ¬ p ∣ Nat.card C)
    {x₀ : OnePoint (AlgebraicClosure k)}
    (hfix : ∀ g ∈ C,
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) g • x₀ = x₀) :
    IsCyclic C := by
  have hC_fin : Finite C := Nat.finite_of_card_ne_zero fun h0 ↦ hpC (h0 ▸ dvd_zero p)
  let L := AlgebraicClosure k
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  have hι_inj : Function.Injective ιPSL :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field (algebraMap k L)
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, L) (∞ : OnePoint L) x₀
  let ψ : C →* MulAction.stabilizer PSL(2, L) (∞ : OnePoint L) :=
    { toFun := fun c ↦ ⟨σ⁻¹ * ιPSL c.val * σ, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hσ, hfix c.val c.property, ← hσ,
          inv_smul_smul]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b ↦ by apply Subtype.ext; simp only [map_mul, Subgroup.coe_mul]; group }
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    have h1 : σ⁻¹ * ιPSL a.val * σ = σ⁻¹ * ιPSL b.val * σ := congrArg Subtype.val hab
    exact Subtype.ext <| hι_inj <| by
      calc ιPSL a.val = σ * (σ⁻¹ * ιPSL a.val * σ) * σ⁻¹ := by group
        _ = σ * (σ⁻¹ * ιPSL b.val * σ) * σ⁻¹ := by rw [h1]
        _ = ιPSL b.val := by group
  let χ : C →* Lˣ := (borelDiagSqHom L).comp ψ
  have hχ_inj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]; intro c hc
    obtain ⟨x, hx⟩ := mem_ker_borelDiagSqHom_iff.mp (hc : ψ c ∈ (borelDiagSqHom L).ker)
    have hpow_p : (ψ c).val ^ p = 1 := by
      rw [hx, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero L p, zero_mul,
        AddChar.map_zero_eq_one]
    have hcp : c ^ p = 1 := hψ_inj <| Subtype.ext <| by
      rw [map_pow, Subgroup.coe_pow, hpow_p, map_one, Subgroup.coe_one]
    rcases hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hcp) with h1 | hp_ord
    · exact orderOf_eq_one_iff.mp h1
    · exact (hpC (hp_ord ▸ orderOf_dvd_natCard c)).elim
  have : Finite χ.range := Finite.of_equiv C (mulEquivRangeOfInjective χ hχ_inj).toEquiv
  exact (mulEquivRangeOfInjective χ hχ_inj).isCyclic.mpr inferInstance

private lemma exists_dihedral_of_fix_onePoint_not_dvd {k : Type*} [Field k] [Finite k]
    [DecidableEq (AlgebraicClosure k)] (p s : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hcard : Nat.card k = p ^ s) {K : Subgroup PSL(2, k)} (hpK : ¬ p ∣ Nat.card K)
    {x₀ : OnePoint (AlgebraicClosure k)}
    (hfix : ∀ g ∈ K,
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) g • x₀ = x₀) :
    (∃ G : Subgroup (DihedralGroup ((p ^ s - 1) / Nat.gcd 2 (p - 1))), Nonempty (K ≃* G)) ∨
      (∃ G : Subgroup (DihedralGroup ((p ^ s + 1) / Nat.gcd 2 (p - 1))), Nonempty (K ≃* G)) := by
  obtain ⟨_, hm₁_pos, hm₂_ge2⟩ := exp_pos_and_div_pos p s hcard
  have hm₁_nz : NeZero ((p ^ s - 1) / Nat.gcd 2 (p - 1)) := ⟨by omega⟩
  have hm₂_nz : NeZero ((p ^ s + 1) / Nat.gcd 2 (p - 1)) := ⟨by omega⟩
  have hK_cyc : IsCyclic K := isCyclic_of_fix_onePoint_algClosure_of_not_dvd p hpK hfix
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  have hord : orderOf (g₀ : PSL(2, k)) = Nat.card K := by rw [← hg₀, Subgroup.orderOf_coe]
  rcases orderOf_dvd_card_sub_one_div_or_add_one_div_of_not_dvd p s hcard (hord.symm ▸ hpK)
    with hd₁ | hd₂
  · exact Or.inl (DihedralGroup.exists_subgroup_mulEquiv_of_isCyclic_dvd (hord ▸ hd₁))
  · exact Or.inr (DihedralGroup.exists_subgroup_mulEquiv_of_isCyclic_dvd (hord ▸ hd₂))

private lemma not_forall_fix_of_char_two_index_two {k : Type*} [Field k] [Finite k]
    [DecidableEq (AlgebraicClosure k)] [CharP k 2]
    {H : Subgroup PSL(2, k)} {C : Subgroup H} [IsCyclic C]
    (hidx2 : C.index = 2) (hpC : ¬ 2 ∣ Nat.card C) (hC3 : 3 ≤ Nat.card C)
    {x₀ : OnePoint (AlgebraicClosure k)} :
    ¬ ∀ h : H,
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) h.val • x₀ =
          x₀ := by
  intro hall
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := AlgebraicClosure k
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  have hι_inj : Function.Injective ιPSL :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field (algebraMap k L)
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, L) (∞ : OnePoint L) x₀
  let ψH : H →* MulAction.stabilizer PSL(2, L) (∞ : OnePoint L) :=
    { toFun := fun h ↦ ⟨σ⁻¹ * ιPSL h.val * σ, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hσ, hall h, ← hσ, inv_smul_smul]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b ↦ by apply Subtype.ext; simp only [map_mul, Subgroup.coe_mul]; group }
  have hψH_inj : Function.Injective ψH := fun a b hab ↦ by
    have h1 : σ⁻¹ * ιPSL a.val * σ = σ⁻¹ * ιPSL b.val * σ := congrArg Subtype.val hab
    exact Subtype.ext <| hι_inj <| by
      calc ιPSL a.val = σ * (σ⁻¹ * ιPSL a.val * σ) * σ⁻¹ := by group
        _ = σ * (σ⁻¹ * ιPSL b.val * σ) * σ⁻¹ := by rw [h1]
        _ = ιPSL b.val := by group
  let χH : H →* Lˣ := (borelDiagSqHom L).comp ψH
  have hH_card : Nat.card H = 2 * Nat.card C := by
    have hm := C.card_mul_index; rw [hidx2] at hm; omega
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 ⟨Nat.card C, hH_card⟩
  have ht_sq : t ^ 2 = 1 := by
    have h := pow_orderOf_eq_one t
    rwa [ht_ord] at h
  have ht_ker : t ∈ χH.ker := by
    rw [MonoidHom.mem_ker]
    have hsq1 : (χH t : L) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ht_sq, map_one, Units.val_one]
    have hsub0 : ((χH t : L) - 1) ^ 2 = 0 := by
      have h2 : (2 : L) = 0 := CharP.cast_eq_zero L 2
      linear_combination hsq1 - ((χH t : L) - 1) * h2
    exact Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
  obtain ⟨w, hw⟩ := mem_ker_borelDiagSqHom_iff.mp ht_ker
  have hw0 : w ≠ 0 := fun h0 ↦ by
    rw [h0, AddChar.map_zero_eq_one] at hw
    have ht1 : t = 1 := hψH_inj (Subtype.ext (hw.trans (by rw [map_one, Subgroup.coe_one])))
    rw [ht1, orderOf_one] at ht_ord; omega
  have hpow2_ker : ∀ g : H, g ∈ χH.ker → g ^ 2 = 1 := fun g hg ↦ by
    obtain ⟨y, hy⟩ := mem_ker_borelDiagSqHom_iff.mp hg
    apply hψH_inj; apply Subtype.ext
    rw [map_pow, Subgroup.coe_pow, hy, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      CharP.cast_eq_zero L 2, zero_mul, AddChar.map_zero_eq_one, map_one, Subgroup.coe_one]
  have hC_norm : C.Normal := Subgroup.normal_of_index_eq_two hidx2
  obtain ⟨c₀, hc₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have hcomm_tc : c₀.val * t * c₀.val⁻¹ * t⁻¹ = 1 := by
    have hmemC : c₀.val * t * c₀.val⁻¹ * t⁻¹ ∈ C := by
      have hconj_inv : t * c₀.val⁻¹ * t⁻¹ ∈ C := hC_norm.conj_mem _ (C.inv_mem c₀.property) t
      simpa [mul_assoc] using C.mul_mem c₀.property hconj_inv
    have hmemK : c₀.val * t * c₀.val⁻¹ * t⁻¹ ∈ χH.ker :=
      χH.ker.mul_mem (χH.normal_ker.conj_mem _ ht_ker c₀.val) (χH.ker.inv_mem ht_ker)
    let u : C := ⟨c₀.val * t * c₀.val⁻¹ * t⁻¹, hmemC⟩
    have hu_sq : u ^ 2 = 1 := Subtype.ext (hpow2_ker _ hmemK)
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hu_sq) with h1 | h2
    · exact congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
    · have hdvdC : orderOf u ∣ Nat.card C := orderOf_dvd_natCard u
      rw [h2] at hdvdC
      exact (hpC hdvdC).elim
  have hcomm_psl : Commute (ψH c₀.val).val (upperRightHom w) := by
    rw [← hw]
    change (ψH c₀.val).val * (ψH t).val = (ψH t).val * (ψH c₀.val).val
    have h1 : c₀.val * t = t * c₀.val := by
      calc c₀.val * t = (c₀.val * t * c₀.val⁻¹ * t⁻¹) * (t * c₀.val) := by group
        _ = t * c₀.val := by rw [hcomm_tc, one_mul]
    rw [← Subgroup.coe_mul, ← map_mul, h1, map_mul, Subgroup.coe_mul]
  obtain ⟨y, hy⟩ := exists_eq_upperRightHom_of_commute hw0 hcomm_psl
  have hc₀_ker : c₀.val ∈ χH.ker := mem_ker_borelDiagSqHom_iff.mpr ⟨y, hy⟩
  have hc₀_sq : c₀ ^ 2 = 1 := Subtype.ext (hpow2_ker c₀.val hc₀_ker)
  have hle2 : Nat.card C ≤ 2 := Nat.le_of_dvd zero_lt_two (hc₀ ▸ orderOf_dvd_of_pow_eq_one hc₀_sq)
  omega

private lemma fixed_set_of_stab_infty_ne_upperRight {L : Type*} [Field L] [DecidableEq L]
    {γ : PSL(2, L)} (hinf : γ • (∞ : OnePoint L) = ∞) (hnU : ∀ x : L, γ ≠ upperRightHom x) :
    ∃ w₀ : L, ∀ z : OnePoint L, γ • z = z ↔ z = ∞ ∨ z = (w₀ : OnePoint L) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective γ
  have hc : (M : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 := (mk_smul_infty_eq_infty_iff M).mp hinf
  have hdet : (M : Matrix (Fin 2) (Fin 2) L) 0 0 * (M : Matrix (Fin 2) (Fin 2) L) 1 1 = 1 := by
    have hd := M.det_coe; rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  set a := (M : Matrix (Fin 2) (Fin 2) L) 0 0
  set b := (M : Matrix (Fin 2) (Fin 2) L) 0 1
  set d := (M : Matrix (Fin 2) (Fin 2) L) 1 1
  have hd0 : d ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have had_ne : a - d ≠ 0 := fun h0 ↦
    hnU (a * b) (mk_eq_upperRightHom M hc (sub_eq_zero.mp h0))
  refine ⟨-b * (a - d)⁻¹, fun z ↦ ?_⟩
  induction z using OnePoint.rec with
  | infty => simp [hinf]
  | coe w =>
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hc, zero_mul, zero_add]
    change (if d = 0 then (∞ : OnePoint L) else ((a * w + b) / d : OnePoint L)) = w ↔
      (w : OnePoint L) = ∞ ∨ (w : OnePoint L) = (-b * (a - d)⁻¹ : L)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
    simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, false_or, div_eq_iff hd0]
    exact ⟨fun hw ↦ by
        have hlin : (a - d) * w = -b := by linear_combination hw
        rw [← hlin, mul_comm (a - d) w, mul_assoc, mul_inv_cancel₀ had_ne, mul_one],
      fun hw ↦ by
        rw [hw]
        have h1 : (a - d) * (-b * (a - d)⁻¹) = -b := by
          rw [mul_comm (-b), ← mul_assoc, mul_inv_cancel₀ had_ne, one_mul]
        linear_combination h1⟩

private lemma antidiag_sq_and_conj_diag {L : Type*} [Field L] [DecidableEq L]
    {τ δ : PSL(2, L)} (hτ_inf : τ • (∞ : OnePoint L) = ((0 : L) : OnePoint L))
    (hτ_zero : τ • ((0 : L) : OnePoint L) = ∞)
    (hδ_inf : δ • (∞ : OnePoint L) = ∞)
    (hδ_zero : δ • ((0 : L) : OnePoint L) = ((0 : L) : OnePoint L)) :
    τ ^ 2 = 1 ∧ τ * δ * τ⁻¹ = δ⁻¹ := by
  obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective τ
  obtain ⟨D, rfl⟩ := QuotientGroup.mk_surjective δ
  obtain ⟨_, hT00⟩ := (mk_smul_infty_eq_coe_iff (A := T) (e := 0)).mp hτ_inf
  rw [zero_mul] at hT00
  have hT11 : (T : Matrix (Fin 2) (Fin 2) L) 1 1 = 0 := (mk_smul_zero_eq_infty_iff T).mp hτ_zero
  have hD10 : (D : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 := (mk_smul_infty_eq_infty_iff D).mp hδ_inf
  obtain ⟨_, hD01⟩ := (mk_smul_zero_eq_coe_iff (A := D) (e := 0)).mp hδ_zero
  rw [zero_mul] at hD01
  have hTdet : (T : Matrix (Fin 2) (Fin 2) L) 0 1 * (T : Matrix (Fin 2) (Fin 2) L) 1 0 = -1 := by
    have hd := T.det_coe; rw [Matrix.det_fin_two, hT00, hT11, mul_zero, zero_sub] at hd
    linear_combination -hd
  have hTsq : T ^ 2 = -1 := by
    apply Subtype.ext
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
        Matrix.one_apply, Fin.isValue, Fin.reduceEq, hT00, hT11, ↓reduceIte]
    · linear_combination hTdet
    · ring
    · ring
    · linear_combination hTdet
  refine ⟨?_, ?_⟩
  · rw [← QuotientGroup.mk_pow, hTsq, QuotientGroup.eq_one_iff]
    exact Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)
  · rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
    congr 1; apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.isValue, hT00, hT11, hD10, hD01]
    · linear_combination -(D : Matrix (Fin 2) (Fin 2) L) 1 1 * hTdet
    · ring
    · ring
    · linear_combination -(D : Matrix (Fin 2) (Fin 2) L) 0 0 * hTdet

/-- Over a finite field `k` of cardinality `p ^ s` and characteristic `p`, if `H ≤ PSL(2, k)`
contains a subgroup `C ≤ H` of index at most `2` with `¬ p ∣ Nat.card C` fixing a point
`x₀ : OnePoint (AlgebraicClosure k)`, then `H` is isomorphic to a subgroup of
`DihedralGroup ((p ^ s - 1) / d)` or `DihedralGroup ((p ^ s + 1) / d)`, where
`d = Nat.gcd 2 (p - 1)`. -/
theorem exists_dihedral_of_stab_index_le_two_algClosure {k : Type*} [Field k] [Finite k]
    [DecidableEq (AlgebraicClosure k)] (p s : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hcard : Nat.card k = p ^ s) {H : Subgroup PSL(2, k)} {C : Subgroup H}
    (hidx : C.index ≤ 2) (hpC : ¬ p ∣ Nat.card C)
    {x₀ : OnePoint (AlgebraicClosure k)}
    (hfix : ∀ g ∈ C,
      TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) (g : PSL(2, k)) •
        x₀ = x₀) :
    (∃ G : Subgroup (DihedralGroup ((p ^ s - 1) / Nat.gcd 2 (p - 1))), Nonempty (H ≃* G)) ∨
      (∃ G : Subgroup (DihedralGroup ((p ^ s + 1) / Nat.gcd 2 (p - 1))), Nonempty (H ≃* G)) := by
  obtain ⟨hs1, hm₁_pos, hm₂_ge2⟩ := exp_pos_and_div_pos p s hcard
  set d := Nat.gcd 2 (p - 1)
  set m₁ := (p ^ s - 1) / d
  set m₂ := (p ^ s + 1) / d
  have hm₁_nz : NeZero m₁ := ⟨by omega⟩
  have hm₂_nz : NeZero m₂ := ⟨by omega⟩
  let L := AlgebraicClosure k
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  have hι_inj : Function.Injective ιPSL :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field (algebraMap k L)
  have hC_cyc : IsCyclic C := by
    let fC : C →* PSL(2, k) := H.subtype.comp C.subtype
    have hfC : Function.Injective fC := Subtype.val_injective.comp Subtype.val_injective
    let eC := mulEquivRangeOfInjective fC hfC
    have hC'_cyc : IsCyclic fC.range :=
      isCyclic_of_fix_onePoint_algClosure_of_not_dvd p
        (by rwa [← Nat.card_congr eC.toEquiv])
        (by rintro _ ⟨c, rfl⟩; exact hfix c.val c.property)
    exact eC.isCyclic.mpr hC'_cyc
  have hC_dvd : Nat.card C ∣ m₁ ∨ Nat.card C ∣ m₂ := by
    obtain ⟨c₀, hc₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
    have hord : orderOf (c₀.val.val : PSL(2, k)) = Nat.card C := by
      rw [← hc₀, ← Subgroup.orderOf_coe c₀, ← Subgroup.orderOf_coe c₀.val]
    rw [← hord]
    exact orderOf_dvd_card_sub_one_div_or_add_one_div_of_not_dvd p s hcard (hord.symm ▸ hpC)
  have hidx_ne0 : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rcases (show C.index = 1 ∨ C.index = 2 by omega) with hidx1 | hidx2
  · have hC_top : C = ⊤ := Subgroup.index_eq_one.mp hidx1
    have hpH : ¬ p ∣ Nat.card H := by
      have heq : Nat.card H = Nat.card C :=
        Nat.card_congr (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hC_top.symm)).toEquiv
      rwa [heq]
    exact exists_dihedral_of_fix_onePoint_not_dvd p s hcard hpH fun g hg ↦
      hfix ⟨g, hg⟩ (by rw [hC_top]; trivial)
  · have hH_card : Nat.card H = 2 * Nat.card C := by
      have hm := C.card_mul_index; rw [hidx2] at hm; omega
    have hC_pos : 0 < Nat.card C := Nat.card_pos
    rcases (show Nat.card C = 1 ∨ Nat.card C = 2 ∨ 3 ≤ Nat.card C by omega) with hC1 | hC2 | hC3
    · rw [hC1, mul_one] at hH_card
      exact Or.inl (DihedralGroup.exists_subgroup_mulEquiv_of_card_eq_two hH_card m₁)
    · have hp_ne2 : p ≠ 2 := fun hp2 ↦ hpC (by rw [hp2, hC2])
      have hH4 : Nat.card H = 4 := by rw [hH_card, hC2]
      have hpH : ¬ p ∣ Nat.card H := by
        rw [hH4]; intro hd4
        exact hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp
          (hp.out.dvd_of_dvd_pow (n := 2) hd4) |>.resolve_left hp.out.ne_one)
      by_cases hH_cyc : IsCyclic H
      · obtain ⟨h₀, hh₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
        have hord : orderOf (h₀.val : PSL(2, k)) = Nat.card H := by rw [← hh₀, Subgroup.orderOf_coe]
        rcases orderOf_dvd_card_sub_one_div_or_add_one_div_of_not_dvd p s hcard
            (hord.symm ▸ hpH) with hd₁ | hd₂
        · exact Or.inl (DihedralGroup.exists_subgroup_mulEquiv_of_isCyclic_dvd (hord ▸ hd₁))
        · exact Or.inr (DihedralGroup.exists_subgroup_mulEquiv_of_isCyclic_dvd (hord ▸ hd₂))
      · have hexp2 : Monoid.exponent H = 2 := by
          apply Nat.dvd_antisymm
          · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
            have hdvd4 : orderOf x ∣ 4 := hH4 ▸ orderOf_dvd_natCard x
            have hne4 : orderOf x ≠ 4 := fun h4 ↦ hH_cyc (isCyclic_of_orderOf_eq_card x (hH4 ▸ h4))
            have hle4 : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
            have hpos_x : 0 < orderOf x := orderOf_pos x
            interval_cases hor : orderOf x
            · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hor]; exact one_dvd 2)
            · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hor])
            · exact absurd hdvd4 (by decide)
            · exact absurd rfl hne4
          · obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 ⟨2, hH4⟩
            have h := Monoid.order_dvd_exponent t
            rwa [ht] at h
        have hKF : IsKleinFour H := ⟨hH4, hexp2⟩
        have heD2 : Nonempty (H ≃* DihedralGroup 2) := IsKleinFour.nonempty_mulEquiv
        have hp_odd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)
        obtain ⟨u, hu⟩ := Odd.pow hp_odd (n := s)
        obtain ⟨r, hr⟩ := hp_odd
        have hd_eq : d = 2 := Nat.gcd_eq_left ⟨r, by omega⟩
        have h2_dvd : 2 ∣ m₁ ∨ 2 ∣ m₂ := by
          dsimp only [m₁, m₂]; rw [hd_eq]
          rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
          · exact Or.inl ⟨v, by omega⟩
          · exact Or.inr ⟨v + 1, by omega⟩
        rcases h2_dvd with hd₁ | hd₂
        · exact Or.inl (DihedralGroup.exists_subgroup_mulEquiv_of_mulEquiv_dvd heD2 hd₁)
        · exact Or.inr (DihedralGroup.exists_subgroup_mulEquiv_of_mulEquiv_dvd heD2 hd₂)
    · by_cases hall : ∀ h : H, ιPSL h.val • x₀ = x₀
      · rcases eq_or_ne p 2 with rfl | hp_ne2
        · exact (not_forall_fix_of_char_two_index_two hidx2 hpC hC3 hall).elim
        · have hpH : ¬ p ∣ Nat.card H := by
            rw [hH_card]; intro hd_mul
            rcases hp.out.dvd_mul.mp hd_mul with hd2 | hdC
            · exact hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hp.out.ne_one)
            · exact hpC hdC
          exact exists_dihedral_of_fix_onePoint_not_dvd p s hcard hpH fun g hg ↦ hall ⟨g, hg⟩
      · push Not at hall
        obtain ⟨τ, hτ_move⟩ := hall
        have hτC : τ ∉ C := fun hmem ↦ hτ_move (hfix τ hmem)
        obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, L) (∞ : OnePoint L) x₀
        obtain ⟨c₀, hc₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
        set γ₀ : PSL(2, L) := σ⁻¹ * ιPSL c₀.val.val * σ
        have hγ₀_inf : γ₀ • (∞ : OnePoint L) = ∞ := by
          dsimp only [γ₀]; rw [mul_smul, mul_smul, hσ, hfix c₀.val c₀.property, ← hσ, inv_smul_smul]
        have hγ₀_nU : ∀ x : L, γ₀ ≠ upperRightHom x := by
          intro x hx
          have hpow_p : γ₀ ^ p = 1 := by
            rw [hx, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero L p, zero_mul,
              AddChar.map_zero_eq_one]
          have hc₀_p : c₀ ^ p = 1 := by
            apply Subtype.ext; apply Subtype.ext; apply hι_inj
            have hconj_p : (MulAut.conj σ⁻¹ (ιPSL c₀.val.val)) ^ p = 1 := by
              simpa [MulAut.conj_apply, γ₀] using hpow_p
            rw [← map_pow] at hconj_p
            have h1 : ιPSL c₀.val.val ^ p = 1 :=
              (MulAut.conj σ⁻¹).injective (hconj_p.trans (map_one _).symm)
            rw [Subgroup.coe_pow, Subgroup.coe_pow, map_pow, h1, Subgroup.coe_one,
              Subgroup.coe_one, map_one]
          rcases hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hc₀_p) with h1 | hp_eq
          · omega
          · exact hpC (hc₀ ▸ hp_eq ▸ dvd_rfl)
        obtain ⟨w₀, hw₀⟩ := fixed_set_of_stab_infty_ne_upperRight hγ₀_inf hγ₀_nU
        let ρ : PSL(2, L) := σ * upperRightHom w₀
        have hρ_inf : ρ • (∞ : OnePoint L) = x₀ := by
          dsimp only [ρ]; rw [mul_smul, upperRightHom_smul_infty, hσ]
        let y₀ : OnePoint L := ρ • ((0 : L) : OnePoint L)
        have hc₀_fix_iff : ∀ z : OnePoint L, ιPSL c₀.val.val • z = z ↔ z = x₀ ∨ z = y₀ := by
          intro z
          have h1 : ιPSL c₀.val.val • z = z ↔ γ₀ • (σ⁻¹ • z) = σ⁻¹ • z := by
            dsimp only [γ₀]
            rw [mul_smul, mul_smul, smul_inv_smul]
            exact ⟨fun h ↦ by rw [h], fun h ↦ MulAction.injective σ⁻¹ h⟩
          have hy₀_eq : y₀ = σ • (w₀ : OnePoint L) := by
            dsimp only [y₀, ρ]; rw [mul_smul, upperRightHom_smul_coe, zero_add]
          rw [h1, hw₀, ← hσ, hy₀_eq]
          exact ⟨fun h ↦ h.imp (fun h' ↦ by rw [← h', smul_inv_smul])
              (fun h' ↦ by rw [← h', smul_inv_smul]),
            fun h ↦ h.imp (fun h' ↦ by rw [h', inv_smul_smul])
              (fun h' ↦ by rw [h', inv_smul_smul])⟩
        have hy₀_ne_x₀ : y₀ ≠ x₀ := fun hEq ↦
          OnePoint.coe_ne_infty 0 (MulAction.injective ρ (hEq.trans hρ_inf.symm))
        have hC_fix_both : ∀ c ∈ C, ιPSL (c : PSL(2, k)) • x₀ = x₀ ∧
            ιPSL (c : PSL(2, k)) • y₀ = y₀ := by
          have hzC : Subgroup.zpowers c₀ = ⊤ :=
            Subgroup.eq_of_le_of_card_ge le_top (by rw [Nat.card_zpowers, hc₀, Subgroup.card_top])
          have hpow_fix : ∀ z : OnePoint L, ιPSL c₀.val.val • z = z →
              ∀ m : ℤ, (ιPSL c₀.val.val ^ m) • z = z := by
            intro z hz m
            have hnat : ∀ r : ℕ, (ιPSL c₀.val.val ^ r) • z = z := fun r ↦ by
              induction r with
              | zero => simp
              | succ r ih => rw [pow_succ', mul_smul, ih, hz]
            cases m with
            | ofNat r => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat r
            | negSucc r => rw [zpow_negSucc]; exact inv_smul_eq_iff.mpr (hnat (r + 1)).symm
          intro c hc
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
            (show (⟨c, hc⟩ : C) ∈ Subgroup.zpowers c₀ by rw [hzC]; trivial)
          have hcn : (c : PSL(2, k)) = c₀.val.val ^ n := by
            simpa using (congrArg (fun x : C ↦ (x.val : PSL(2, k))) hn).symm
          rw [hcn, map_zpow]
          exact ⟨hpow_fix x₀ ((hc₀_fix_iff x₀).mpr (Or.inl rfl)) n,
            hpow_fix y₀ ((hc₀_fix_iff y₀).mpr (Or.inr rfl)) n⟩
        have hC_norm : C.Normal := Subgroup.normal_of_index_eq_two hidx2
        have hτ_swap : ιPSL τ.val • x₀ = y₀ ∧ ιPSL τ.val • y₀ = x₀ := by
          have hconj_mem : τ⁻¹ * c₀.val * τ ∈ C := by
            simpa [mul_assoc] using hC_norm.conj_mem c₀.val c₀.property τ⁻¹
          have hboth := hC_fix_both (τ⁻¹ * c₀.val * τ) hconj_mem
          have htx : ιPSL c₀.val.val • (ιPSL τ.val • x₀) = ιPSL τ.val • x₀ := by
            have h1 := hboth.1
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul] at h1
            exact inv_smul_eq_iff.mp h1
          have hty : ιPSL c₀.val.val • (ιPSL τ.val • y₀) = ιPSL τ.val • y₀ := by
            have h2 := hboth.2
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul] at h2
            exact inv_smul_eq_iff.mp h2
          have hx_eq : ιPSL τ.val • x₀ = y₀ := ((hc₀_fix_iff _).mp htx).resolve_left hτ_move
          exact ⟨hx_eq, ((hc₀_fix_iff _).mp hty).resolve_right fun hy_eq ↦
            hy₀_ne_x₀ (MulAction.injective (ιPSL τ.val) (hy_eq.trans hx_eq.symm))⟩
        let φ : H →* PSL(2, L) := (MulAut.conj ρ⁻¹).toMonoidHom.comp (ιPSL.comp H.subtype)
        have hφ_inj : Function.Injective φ :=
          (MulAut.conj ρ⁻¹).injective.comp (hι_inj.comp Subtype.val_injective)
        have hφ_apply : ∀ h : H, φ h = ρ⁻¹ * ιPSL h.val * ρ := fun h ↦ by simp [φ]
        have hφτ_inf : φ τ • (∞ : OnePoint L) = ((0 : L) : OnePoint L) := by
          rw [hφ_apply, mul_smul, mul_smul, hρ_inf, hτ_swap.1]
          dsimp only [y₀]; rw [inv_smul_smul]
        have hφτ_zero : φ τ • ((0 : L) : OnePoint L) = ∞ := by
          rw [hφ_apply, mul_smul, mul_smul]
          change ρ⁻¹ • (ιPSL τ.val • y₀) = ∞
          rw [hτ_swap.2, ← hρ_inf, inv_smul_smul]
        have hτ_sq : τ ^ 2 = 1 := hφ_inj <| by
          rw [map_pow, map_one]
          exact (antidiag_sq_and_conj_diag hφτ_inf hφτ_zero (one_smul _ _) (one_smul _ _)).1
        have hτ_conj : ∀ c ∈ C, τ * c * τ⁻¹ = c⁻¹ := fun c hc ↦ hφ_inj <| by
          rw [map_mul, map_mul, map_inv, map_inv]
          have hboth := hC_fix_both c hc
          have hc_inf : φ c • (∞ : OnePoint L) = ∞ := by
            rw [hφ_apply, mul_smul, mul_smul, hρ_inf, hboth.1, ← hρ_inf, inv_smul_smul]
          have hc_zero : φ c • ((0 : L) : OnePoint L) = ((0 : L) : OnePoint L) := by
            rw [hφ_apply, mul_smul, mul_smul]
            change ρ⁻¹ • (ιPSL c.val • y₀) = _
            rw [hboth.2]; dsimp only [y₀]; rw [inv_smul_smul]
          exact (antidiag_sq_and_conj_diag hφτ_inf hφτ_zero hc_inf hc_zero).2
        have heD := DihedralGroup.mulEquiv_of_index_two_isCyclic hidx2 hτC hτ_sq hτ_conj
        rcases hC_dvd with hd₁ | hd₂
        · exact Or.inl (DihedralGroup.exists_subgroup_mulEquiv_of_mulEquiv_dvd heD hd₁)
        · exact Or.inr (DihedralGroup.exists_subgroup_mulEquiv_of_mulEquiv_dvd heD hd₂)

end SemisimpleAndDihedral

end Matrix.ProjectiveSpecialLinearGroup

end
