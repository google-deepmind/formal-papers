module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DiskFrobenius
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkSplitting
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.FiniteFieldModel

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Residue Field of `ℂ_[p]` and Universal Teichmüller Lift

Constructs the residue field `PadicResidueField p = O_{ℂ_[p]} ⧸ m_{ℂ_[p]}` of `ℂ_[p]` and the
universal multiplicative Teichmüller lift `Dwork.teichLift : AlgebraicClosure (ZMod p) → ℂ_[p]`:

1. `Dwork.padicValSubring p`, `Dwork.padicMaxIdeal p`, and `Dwork.PadicResidueField p`, proved to
   be an algebraically closed field of characteristic `p`.
2. `Dwork.teichLift`: the unique multiplicative lift of `AlgebraicClosure (ZMod p)` into the roots
   of unity (and `0`) of `ℂ_[p]`, compatible with every `FqSubfield p d m` simultaneously.
3. Exact `p`-adic trace congruence `Dwork.norm_sum_pow_teichLift_sub_fqTrace_le` and Dwork
   splitting character identifications `Dwork.prod_dworkTheta_teichLift_eq_canonicalAddChar` and
   `Dwork.prod_dworkThetaInv_teichLift_eq_canonicalAddChar`.
4. Explicit bijection `Dwork.teichLiftUnitsEquiv` between `(FqSubfield p d m)ˣ` and powers
   `ζ ^ t` (`t : Fin (p ^ (d * m) - 1)`) of any primitive `(p ^ (d * m) - 1)`-th root in `ℂ_[p]`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators

/-! ### Part 1: Valuation Subring, Maximal Ideal, and Residue Field of `ℂ_[p]` -/

section ResidueField

variable (p : ℕ) [Fact p.Prime]

/-- Valuation subring `O_{ℂ_[p]} = {x : ℂ_[p] | ‖x‖ ≤ 1}`. -/
def padicValSubring : Subring ℂ_[p] where
  carrier := {x : ℂ_[p] | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    calc ‖a * b‖ = ‖a‖ * ‖b‖ := norm_mul a b
      _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by change ‖(1 : ℂ_[p])‖ ≤ 1; rw [norm_one]
  add_mem' {a b} ha hb := by
    change ‖a + b‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by change ‖(0 : ℂ_[p])‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' {a} ha := by change ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

@[simp] lemma mem_padicValSubring {x : ℂ_[p]} : x ∈ padicValSubring p ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- Maximal ideal `m_{ℂ_[p]} = {x : O_{ℂ_[p]} | ‖x‖ < 1}`. -/
def teichMaxIdeal : Ideal (padicValSubring p) where
  carrier := {x : padicValSubring p | ‖(x : ℂ_[p])‖ < 1}
  add_mem' {a b} ha hb := by
    change ‖(a : ℂ_[p]) + (b : ℂ_[p])‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by change ‖(0 : ℂ_[p])‖ < 1; rw [norm_zero]; exact zero_lt_one
  smul_mem' c {x} hx := by
    change ‖(c : ℂ_[p]) * (x : ℂ_[p])‖ < 1
    rw [norm_mul]
    calc ‖(c : ℂ_[p])‖ * ‖(x : ℂ_[p])‖ ≤ 1 * ‖(x : ℂ_[p])‖ :=
          mul_le_mul_of_nonneg_right c.property (norm_nonneg _)
      _ = ‖(x : ℂ_[p])‖ := one_mul _
      _ < 1 := hx

@[simp] lemma mem_teichMaxIdeal {x : padicValSubring p} :
    x ∈ teichMaxIdeal p ↔ ‖(x : ℂ_[p])‖ < 1 := Iff.rfl

instance instIsMaximalTeichMaxIdeal : (teichMaxIdeal p).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by simp [mem_teichMaxIdeal] at h1, fun I x hI hx hxI => ?_⟩
  have hnorm_ge : 1 ≤ ‖(x : ℂ_[p])‖ := not_lt.mp hx
  have hnorm_eq : ‖(x : ℂ_[p])‖ = 1 := le_antisymm x.property hnorm_ge
  have hx_ne : (x : ℂ_[p]) ≠ 0 := by rw [← norm_ne_zero_iff, hnorm_eq]; exact one_ne_zero
  let y : padicValSubring p :=
    ⟨(x : ℂ_[p])⁻¹, by rw [mem_padicValSubring, norm_inv, hnorm_eq, inv_one]⟩
  have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx_ne)
  rw [← hyx]
  exact I.mul_mem_left y hxI

/-- Residue field `k_p = O_{ℂ_[p]} ⧸ m_{ℂ_[p]}` of `ℂ_[p]`. -/
abbrev PadicResidueField : Type := padicValSubring p ⧸ teichMaxIdeal p

instance instFieldPadicResidueField : Field (PadicResidueField p) :=
  Ideal.Quotient.field (teichMaxIdeal p)

/-- Canonical reduction homomorphism `O_{ℂ_[p]} →+* k_p`. -/
def padicRed : padicValSubring p →+* PadicResidueField p :=
  Ideal.Quotient.mk (teichMaxIdeal p)

lemma padicRed_eq_zero_iff (x : padicValSubring p) :
    padicRed p x = 0 ↔ ‖(x : ℂ_[p])‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma padicRed_eq_iff (x y : padicValSubring p) :
    padicRed p x = padicRed p y ↔ ‖(x : ℂ_[p]) - (y : ℂ_[p])‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, padicRed_eq_zero_iff]; rfl

lemma norm_natCast_padicComplex_le_one (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

lemma teich_norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ :=
  norm_p_padicComplex (p := p)

instance instCharPPadicResidueField : CharP (PadicResidueField p) p := by
  have hp : p.Prime := Fact.out
  have hp_zero : ((p : ℕ) : PadicResidueField p) = 0 := by
    change padicRed p ((p : ℕ) : padicValSubring p) = 0
    rw [padicRed_eq_zero_iff]
    change ‖(p : ℂ_[p])‖ < 1
    rw [teich_norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  refine ⟨fun k => ⟨fun hk => ?_, fun hpk => ?_⟩⟩
  · by_contra hndvd
    have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hndvd
    have hbez := Nat.gcd_eq_gcd_ab p k
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : PadicResidueField p) = 0 := by
      have hcast := congr_arg (Int.cast (R := PadicResidueField p)) hbez
      push_cast at hcast
      rw [hp_zero, hk, zero_mul, zero_mul, add_zero] at hcast
      exact hcast
    exact one_ne_zero h1
  · obtain ⟨m, rfl⟩ := hpk
    rw [Nat.cast_mul, hp_zero, zero_mul]

instance instAlgebraZModPadicResidueField : Algebra (ZMod p) (PadicResidueField p) :=
  ZMod.algebra (PadicResidueField p) p

private lemma norm_le_one_of_monic_root {Q : Polynomial (padicValSubring p)} (hQ : Q.Monic)
    {α : ℂ_[p]} (hroot : (Q.map (padicValSubring p).subtype).eval α = 0) :
    ‖α‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set n := Q.natDegree
  have hQ_C : (Q.map (padicValSubring p).subtype).Monic := hQ.map _
  have hdeg : (Q.map (padicValSubring p).subtype).natDegree = n := hQ.natDegree_map _
  have heval : (Q.map (padicValSubring p).subtype).eval α =
      α ^ n + ∑ i ∈ Finset.range n,
        ((Q.coeff i : padicValSubring p) : ℂ_[p]) * α ^ i := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff, hQ.leadingCoeff, map_one, one_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map]; rfl
  rw [heval] at hroot
  have hpow_eq : α ^ n = -∑ i ∈ Finset.range n,
      ((Q.coeff i : padicValSubring p) : ℂ_[p]) * α ^ i :=
    eq_neg_of_add_eq_zero_left hroot
  have hsum_le : ‖∑ i ∈ Finset.range n,
      ((Q.coeff i : padicValSubring p) : ℂ_[p]) * α ^ i‖ < ‖α‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, Finset.range_zero, Finset.sum_empty, norm_zero, pow_zero]
      exact zero_lt_one
    · refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (norm_nonneg α) (n - 1)) fun i hi => ?_).trans_lt ?_
      · have hilt : i < n := Finset.mem_range.mp hi
        rw [norm_mul, norm_pow]
        calc ‖((Q.coeff i : padicValSubring p) : ℂ_[p])‖ * ‖α‖ ^ i
            ≤ 1 * ‖α‖ ^ i :=
                mul_le_mul_of_nonneg_right (Q.coeff i).property (pow_nonneg (norm_nonneg _) _)
          _ = ‖α‖ ^ i := one_mul _
          _ ≤ ‖α‖ ^ (n - 1) := pow_le_pow_right₀ hgt.le (by omega)
      · exact pow_lt_pow_right₀ hgt (by omega)
  rw [← norm_pow, hpow_eq, norm_neg] at hsum_le
  exact lt_irrefl _ hsum_le

instance instIsAlgClosedPadicResidueField : IsAlgClosed (PadicResidueField p) := by
  refine IsAlgClosed.of_exists_root _ fun P hP_monic hP_irr => ?_
  have hsurj : Function.Surjective (padicRed p) := Ideal.Quotient.mk_surjective
  let liftCoeff : ℕ → padicValSubring p := fun i =>
    if i = P.natDegree then 1
    else if i < P.natDegree then (hsurj (P.coeff i)).choose
    else 0
  let Q : Polynomial (padicValSubring p) :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (liftCoeff i)
  have hQ_coeff : ∀ i, Q.coeff i = liftCoeff i := fun i => by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hi : i < P.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    · rw [Finset.sum_eq_zero]
      · simp only [liftCoeff, show i ≠ P.natDegree by omega, show ¬ i < P.natDegree by omega,
          ↓reduceIte]
      · intro b hb; have hblt := Finset.mem_range.mp hb
        simp [show b ≠ i by omega]
  have hQ_deg : Q.natDegree = P.natDegree := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [hQ_coeff]
      simp only [liftCoeff, show m ≠ P.natDegree by omega, show ¬ m < P.natDegree by omega,
        ↓reduceIte]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hQ_coeff]; simp [liftCoeff]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff]
    simp [liftCoeff]
  have hQ_map : Q.map (padicRed p) = P := by
    ext i
    rw [Polynomial.coeff_map, hQ_coeff]
    dsimp only [liftCoeff]
    by_cases heq : i = P.natDegree
    · subst heq
      simp only [↓reduceIte, map_one]
      exact hP_monic.leadingCoeff.symm
    · simp only [heq, ↓reduceIte]
      by_cases hlt : i < P.natDegree
      · simp only [hlt, ↓reduceIte]; exact (hsurj (P.coeff i)).choose_spec
      · simp only [hlt, ↓reduceIte, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hQ_C_deg : (Q.map (padicValSubring p).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hQ_monic.map _).ne_zero, hQ_monic.natDegree_map, hQ_deg]
    have hP_pos : 0 < P.natDegree := by
      by_contra h0
      push Not at h0
      have hdeg0 : P.natDegree = 0 := Nat.le_zero.mp h0
      have hP1 : P = 1 := by
        have hlc : P.coeff 0 = 1 := by
          rw [← hdeg0, ← Polynomial.leadingCoeff, hP_monic.leadingCoeff]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hlc, map_one]
      exact hP_irr.not_isUnit (hP1 ▸ isUnit_one)
    exact_mod_cast hP_pos.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (Q.map (padicValSubring p).subtype) hQ_C_deg
  have hα_le : ‖α‖ ≤ 1 := norm_le_one_of_monic_root p hQ_monic hα_root
  let α₀ : padicValSubring p := ⟨α, hα_le⟩
  refine ⟨padicRed p α₀, ?_⟩
  rw [← hQ_map, Polynomial.eval_map]
  have hhom : Polynomial.eval₂ (padicRed p) (padicRed p α₀) Q = padicRed p (Q.eval α₀) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
  rw [hhom]
  have hQ_eval0 : Q.eval α₀ = 0 := by
    apply Subtype.ext
    have hsub : ((Q.eval α₀ : padicValSubring p) : ℂ_[p]) =
        (Q.map (padicValSubring p).subtype).eval α := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_eval_map]
      simp [Polynomial.eval_eq_sum_range, α₀, hQ_monic.natDegree_map]
    rw [hsub, hα_root]; rfl
  rw [hQ_eval0, map_zero]

/-- Universal ring homomorphism `AlgebraicClosure (ZMod p) →+* PadicResidueField p`. -/
def padicResidueLift : AlgebraicClosure (ZMod p) →+* PadicResidueField p :=
  (IsAlgClosed.lift (R := ZMod p) (S := AlgebraicClosure (ZMod p))
    (M := PadicResidueField p)).toRingHom

lemma padicResidueLift_injective : Function.Injective (padicResidueLift p) :=
  (padicResidueLift p).injective

end ResidueField

/-! ### Part 2: Roots of `X^{p^D} - X` in `ℂ_[p]` and Universal Teichmüller Lift -/

section Teichmuller

variable {p : ℕ} [Fact p.Prime]

lemma norm_le_one_of_pow_eq_self {D : ℕ} (hD : 1 ≤ D) {x : ℂ_[p]} (hx : x ^ (p ^ D) = x) :
    ‖x‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpow : ‖x‖ ^ (p ^ D) = ‖x‖ := by rw [← norm_pow, hx]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : ‖x‖ ^ (p ^ D - 1) = 1 :=
      mul_right_cancel₀ hpos.ne' (by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hpow, one_mul])
    have hne : p ^ D - 1 ≠ 0 := by
      have := one_lt_pow₀ hp.one_lt (by omega : D ≠ 0); omega
    exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one hne).mp (by simpa using h1)).le

lemma norm_eq_one_of_pow_eq_self {D : ℕ} (hD : 1 ≤ D) {x : ℂ_[p]} (hx : x ^ (p ^ D) = x)
    (hx0 : x ≠ 0) : ‖x‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hpow : ‖x‖ ^ (p ^ D) = ‖x‖ := by rw [← norm_pow, hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1 : ‖x‖ ^ (p ^ D - 1) = 1 :=
    mul_right_cancel₀ hpos.ne' (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hpow, one_mul])
  have hne : p ^ D - 1 ≠ 0 := by
    have := one_lt_pow₀ hp.one_lt (by omega : D ≠ 0); omega
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hne).mp (by simpa using h1)

private lemma norm_natCast_eq_one_of_not_dvd {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hle : ‖(m : ℂ_[p])‖ ≤ 1 := norm_natCast_padicComplex_le_one p m
  by_contra hne
  have hlt : ‖(m : ℂ_[p])‖ < 1 := lt_of_le_of_ne hle hne
  have hm0 : ((m : ℕ) : PadicResidueField p) = 0 := by
    change padicRed p ((m : ℕ) : padicValSubring p) = 0
    rw [padicRed_eq_zero_iff]
    exact hlt
  exact hm ((CharP.cast_eq_zero_iff (PadicResidueField p) p m).mp hm0)

/-- Two `(p^D)`-Teichmüller roots in `ℂ_[p]` with `‖x - y‖ < 1` must be equal. -/
theorem eq_of_pow_eq_self_of_norm_sub_lt_one {D : ℕ} (hD : 1 ≤ D) {x y : ℂ_[p]}
    (hx : x ^ (p ^ D) = x) (hy : y ^ (p ^ D) = y) (hxy : ‖x - y‖ < 1) : x = y := by
  have hp : p.Prime := Fact.out
  by_cases hy0 : y = 0
  · subst hy0
    by_contra hx0
    have h1 := norm_eq_one_of_pow_eq_self hD hx hx0
    rw [sub_zero, h1] at hxy
    exact lt_irrefl 1 hxy
  · have hy_norm : ‖y‖ = 1 := norm_eq_one_of_pow_eq_self hD hy hy0
    by_contra hne
    set u : ℂ_[p] := x / y
    set δ : ℂ_[p] := u - 1
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr (fun hu => hne ((div_eq_one_iff_eq hy0).mp hu))
    have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
    have hδ_lt : ‖δ‖ < 1 := by
      have h1 : δ = (x - y) / y := by simp only [δ, u]; field_simp [hy0]
      rw [h1, norm_div, hy_norm, div_one]; exact hxy
    set N := p ^ D - 1
    have hN_pos : 1 ≤ N := by
      have := one_lt_pow₀ hp.one_lt (by omega : D ≠ 0); omega
    have hu_pow : u ^ N = 1 := by
      have hxu : x ^ N = 1 := by
        by_cases hx0 : x = 0
        · exfalso; rw [hx0, zero_sub, norm_neg, hy_norm] at hxy; exact lt_irrefl 1 hxy
        · exact mul_right_cancel₀ hx0 (by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hx, one_mul])
      have hyu : y ^ N = 1 := mul_right_cancel₀ hy0 (by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hy, one_mul])
      rw [div_pow, hxu, hyu, div_one]
    have hndvd : ¬ p ∣ N := by
      intro hdvd
      have hpd : p ∣ p ^ D := dvd_pow_self p (by omega)
      have h1 : p ∣ 1 := by
        have hsub : p ^ D - N = 1 := by omega
        rw [← hsub]; exact Nat.dvd_sub hpd hdvd
      exact hp.not_dvd_one h1
    have hN_norm : ‖(N : ℂ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd hndvd
    have hexp : (1 + δ) ^ N = 1 + (N : ℂ_[p]) * δ +
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 2 ≤ k),
          ((N.choose k : ℕ) : ℂ_[p]) * δ ^ k := by
      rw [add_comm, add_pow]
      have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (N + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right]
      rw [← add_assoc]
      congr 1
      · ring
      · have hfilt : ((Finset.range (N + 1)).erase 0).erase 1 =
            (Finset.range (N + 1)).filter (fun k => 2 ≤ k) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun k _ => by ring
    have h1δ : 1 + δ = u := by simp [δ]
    rw [h1δ, hu_pow] at hexp
    have hmain : (N : ℂ_[p]) * δ =
        -∑ k ∈ (Finset.range (N + 1)).filter (fun k => 2 ≤ k),
          ((N.choose k : ℕ) : ℂ_[p]) * δ ^ k := by
      linear_combination -hexp
    have hlhs_norm : ‖(N : ℂ_[p]) * δ‖ = ‖δ‖ := by rw [norm_mul, hN_norm, one_mul]
    have hrhs_lt : ‖∑ k ∈ (Finset.range (N + 1)).filter (fun k => 2 ≤ k),
        ((N.choose k : ℕ) : ℂ_[p]) * δ ^ k‖ < ‖δ‖ := by
      refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg ‖δ‖)
        fun k hk => ?_).trans_lt ?_
      · have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
        rw [norm_mul, norm_pow]
        calc ‖((N.choose k : ℕ) : ℂ_[p])‖ * ‖δ‖ ^ k
            ≤ 1 * ‖δ‖ ^ k := mul_le_mul_of_nonneg_right
                (norm_natCast_padicComplex_le_one p _) (pow_nonneg (norm_nonneg _) _)
          _ = ‖δ‖ ^ k := one_mul _
          _ ≤ ‖δ‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hδ_lt.le hk2
      · nlinarith
    rw [hmain, norm_neg] at hlhs_norm
    linarith

/-- Every `y ∈ PadicResidueField p` satisfying `y ^ (p ^ D) = y` (`D ≥ 1`) has a unique
Teichmüller lift `x ∈ ℂ_[p]` with `x ^ (p ^ D) = x` and `padicRed p x = y`. -/
theorem exists_unique_teichmuller_lift {D : ℕ} (hD : 1 ≤ D) (y : PadicResidueField p)
    (hy : y ^ (p ^ D) = y) :
    ∃! x : ℂ_[p], x ^ (p ^ D) = x ∧ ∀ hx : ‖x‖ ≤ 1, padicRed p ⟨x, hx⟩ = y := by
  classical
  have hp : p.Prime := Fact.out
  set N := p ^ D - 1
  have hN_pos : 1 ≤ N := by have := one_lt_pow₀ hp.one_lt (by omega : D ≠ 0); omega
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) hN_pos
  let liftVal : Option (Fin N) → ℂ_[p]
    | none => 0
    | some t => ζ ^ t.val
  have hlift_pow : ∀ o : Option (Fin N), (liftVal o) ^ (p ^ D) = liftVal o := fun o => by
    cases o with
    | none => exact zero_pow (Nat.pow_pos hp.pos).ne'
    | some t =>
      simp only [liftVal]
      have hN1 : p ^ D = N + 1 := by omega
      rw [hN1, pow_succ, ← pow_mul, mul_comm t.val N, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hlift_norm : ∀ o : Option (Fin N), ‖liftVal o‖ ≤ 1 := fun o =>
    norm_le_one_of_pow_eq_self hD (hlift_pow o)
  let redVal : Option (Fin N) → PadicResidueField p := fun o =>
    padicRed p ⟨liftVal o, hlift_norm o⟩
  have hred_inj : Function.Injective redVal := by
    intro o₁ o₂ h
    have hsub : ‖liftVal o₁ - liftVal o₂‖ < 1 := (padicRed_eq_iff p _ _).mp h
    have heq : liftVal o₁ = liftVal o₂ :=
      eq_of_pow_eq_self_of_norm_sub_lt_one hD (hlift_pow o₁) (hlift_pow o₂) hsub
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some t₂ =>
        exfalso
        have hζ0 : ζ ^ t₂.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
        exact hζ0 heq.symm
    | some t₁ =>
      cases o₂ with
      | none =>
        exfalso
        have hζ0 : ζ ^ t₁.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
        exact hζ0 heq
      | some t₂ =>
        congr 1
        exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr t₁.isLt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr t₂.isLt)) heq)
  let P : Polynomial (PadicResidueField p) := Polynomial.X ^ (p ^ D) - Polynomial.X
  have hP0 : P ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ hp.one_lt (by omega : D ≠ 0))
  let R : Finset (PadicResidueField p) := P.roots.toFinset
  have hred_mem : ∀ o : Option (Fin N), redVal o ∈ R := fun o => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    change (padicRed p ⟨liftVal o, hlift_norm o⟩) ^ (p ^ D) =
      padicRed p ⟨liftVal o, hlift_norm o⟩
    rw [← map_pow]
    congr 1; exact Subtype.ext (hlift_pow o)
  have hR_le : R.card ≤ p ^ D := by
    calc R.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ D := Polynomial.natDegree_X_pow_sub_X (one_lt_pow₀ hp.one_lt (by omega : D ≠ 0))
  have himg_card : (Finset.univ.image redVal).card = p ^ D := by
    rw [Finset.card_image_of_injective _ hred_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
    omega
  have himg_sub : Finset.univ.image redVal ⊆ R := fun z hz => by
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hz
    exact hred_mem o
  have himg_eq : Finset.univ.image redVal = R :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hy_mem : y ∈ R := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact hy
  rw [← himg_eq] at hy_mem
  obtain ⟨o, _, ho⟩ := Finset.mem_image.mp hy_mem
  refine ⟨liftVal o, ⟨hlift_pow o, fun _ => ho⟩, fun x' ⟨hx'_pow, hx'_red⟩ => ?_⟩
  have hsub : ‖x' - liftVal o‖ < 1 := by
    change ‖(⟨x', norm_le_one_of_pow_eq_self hD hx'_pow⟩ : padicValSubring p).val -
      (⟨liftVal o, hlift_norm o⟩ : padicValSubring p).val‖ < 1
    rw [← padicRed_eq_iff p, hx'_red (norm_le_one_of_pow_eq_self hD hx'_pow)]
    exact ho.symm
  exact eq_of_pow_eq_self_of_norm_sub_lt_one hD hx'_pow (hlift_pow o) hsub

theorem exists_pow_eq_self_algClosure (a : AlgebraicClosure (ZMod p)) :
    ∃ D : ℕ, 1 ≤ D ∧ a ^ (p ^ D) = a := by
  let S : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)) :=
    IntermediateField.adjoin (ZMod p) ({a} : Set (AlgebraicClosure (ZMod p)))
  have hfin_dim : FiniteDimensional (ZMod p) S :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have hfin : Finite S := Module.finite_of_finite (ZMod p)
  let _ : Fintype S := Fintype.ofFinite S
  let _ : CharP S p := (RingHom.charP_iff_charP S.val.toRingHom p).mpr inferInstance
  obtain ⟨D, hcard⟩ := FiniteField.card S p
  refine ⟨D.val, D.property, ?_⟩
  let aS : S := ⟨a, IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton a)⟩
  have haS : aS ^ (Fintype.card S) = aS := FiniteField.pow_card aS
  rw [hcard.2] at haS
  exact congr_arg Subtype.val haS

end Teichmuller

section TeichmullerDef

variable (p : ℕ) [Fact p.Prime]

/-- Universal Teichmüller lift `teichLift p : AlgebraicClosure (ZMod p) → ℂ_[p]`. -/
def teichLift (a : AlgebraicClosure (ZMod p)) : ℂ_[p] :=
  let hD := exists_pow_eq_self_algClosure (p := p) a
  let D := hD.choose
  have hD1 : 1 ≤ D := hD.choose_spec.1
  have haD : a ^ (p ^ D) = a := hD.choose_spec.2
  have hyD : (padicResidueLift p a) ^ (p ^ D) = padicResidueLift p a := by
    rw [← map_pow, haD]
  (exists_unique_teichmuller_lift (p := p) hD1 (padicResidueLift p a) hyD).choose

end TeichmullerDef

section Teichmuller

variable {p : ℕ} [Fact p.Prime]

private lemma pow_eq_self_of_dvd {K : Type*} [CommMonoid K] {x : K} {q : ℕ}
    (hx : x ^ q = x) : ∀ t : ℕ, 1 ≤ t → x ^ (q ^ t) = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simpa using hx
  | succ k _ ih => rw [pow_succ, pow_mul, ih, hx]

lemma teichLift_pow_eq_self {a : AlgebraicClosure (ZMod p)} {D : ℕ} (hD : 1 ≤ D)
    (ha : a ^ (p ^ D) = a) : (teichLift p a) ^ (p ^ D) = teichLift p a := by
  let hD0 := exists_pow_eq_self_algClosure (p := p) a
  let D0 := hD0.choose
  have hD0_1 : 1 ≤ D0 := hD0.choose_spec.1
  have haD0 : a ^ (p ^ D0) = a := hD0.choose_spec.2
  have hyD0 : (padicResidueLift p a) ^ (p ^ D0) = padicResidueLift p a := by
    rw [← map_pow, haD0]
  have hyD : (padicResidueLift p a) ^ (p ^ D) = padicResidueLift p a := by
    rw [← map_pow, ha]
  have hteich_eq : teichLift p a =
      (exists_unique_teichmuller_lift (p := p) hD0_1 (padicResidueLift p a) hyD0).choose := rfl
  have hspec0 :=
    (exists_unique_teichmuller_lift (p := p) hD0_1 (padicResidueLift p a) hyD0).choose_spec
  rw [← hteich_eq] at hspec0
  obtain ⟨x₁, ⟨hx₁_pow, hx₁_red⟩, _⟩ :=
    exists_unique_teichmuller_lift (p := p) hD (padicResidueLift p a) hyD
  have hDD : 1 ≤ D0 * D := Nat.mul_pos hD0_1 hD
  have hx0_mul : (teichLift p a) ^ (p ^ (D0 * D)) = teichLift p a := by
    rw [pow_mul]; exact pow_eq_self_of_dvd hspec0.1.1 D hD
  have hx1_mul : x₁ ^ (p ^ (D0 * D)) = x₁ := by
    rw [mul_comm, pow_mul]; exact pow_eq_self_of_dvd hx₁_pow D0 hD0_1
  have hsub : ‖teichLift p a - x₁‖ < 1 := by
    change ‖(⟨teichLift p a, norm_le_one_of_pow_eq_self hD0_1 hspec0.1.1⟩ : padicValSubring p).val -
      (⟨x₁, norm_le_one_of_pow_eq_self hD hx₁_pow⟩ : padicValSubring p).val‖ < 1
    rw [← padicRed_eq_iff p, hspec0.1.2 _, hx₁_red _]
  have heq : teichLift p a = x₁ :=
    eq_of_pow_eq_self_of_norm_sub_lt_one hDD hx0_mul hx1_mul hsub
  rw [heq]; exact hx₁_pow

lemma norm_teichLift_le_one (a : AlgebraicClosure (ZMod p)) : ‖teichLift p a‖ ≤ 1 := by
  obtain ⟨D, hD, ha⟩ := exists_pow_eq_self_algClosure (p := p) a
  exact norm_le_one_of_pow_eq_self hD (teichLift_pow_eq_self hD ha)

lemma padicRed_teichLift (a : AlgebraicClosure (ZMod p)) :
    padicRed p ⟨teichLift p a, norm_teichLift_le_one a⟩ = padicResidueLift p a := by
  let hD0 := exists_pow_eq_self_algClosure (p := p) a
  let D0 := hD0.choose
  have hD0_1 : 1 ≤ D0 := hD0.choose_spec.1
  have haD0 : a ^ (p ^ D0) = a := hD0.choose_spec.2
  have hyD0 : (padicResidueLift p a) ^ (p ^ D0) = padicResidueLift p a := by
    rw [← map_pow, haD0]
  have hteich_eq : teichLift p a =
      (exists_unique_teichmuller_lift (p := p) hD0_1 (padicResidueLift p a) hyD0).choose := rfl
  have hspec :=
    (exists_unique_teichmuller_lift (p := p) hD0_1 (padicResidueLift p a) hyD0).choose_spec.1.2
  rw [← hteich_eq] at hspec
  exact hspec (norm_teichLift_le_one a)

@[simp] lemma teichLift_zero : teichLift p 0 = 0 := by
  have hp : p.Prime := Fact.out
  have h0 : (0 : AlgebraicClosure (ZMod p)) ^ (p ^ 1) = 0 := zero_pow (Nat.pow_pos hp.pos).ne'
  have hpow : (teichLift p 0) ^ (p ^ 1) = teichLift p 0 := teichLift_pow_eq_self le_rfl h0
  have hsub : ‖teichLift p 0 - 0‖ < 1 := by
    change ‖(⟨teichLift p 0, norm_teichLift_le_one 0⟩ : padicValSubring p).val -
      (0 : padicValSubring p).val‖ < 1
    rw [← padicRed_eq_iff p, padicRed_teichLift, map_zero, map_zero]
  exact eq_of_pow_eq_self_of_norm_sub_lt_one le_rfl hpow (zero_pow (Nat.pow_pos hp.pos).ne') hsub

@[simp] lemma teichLift_one : teichLift p 1 = 1 := by
  have h1 : (1 : AlgebraicClosure (ZMod p)) ^ (p ^ 1) = 1 := one_pow _
  have hpow : (teichLift p 1) ^ (p ^ 1) = teichLift p 1 := teichLift_pow_eq_self le_rfl h1
  have hsub : ‖teichLift p 1 - 1‖ < 1 := by
    change ‖(⟨teichLift p 1, norm_teichLift_le_one 1⟩ : padicValSubring p).val -
      (1 : padicValSubring p).val‖ < 1
    rw [← padicRed_eq_iff p, padicRed_teichLift, map_one, map_one]
  exact eq_of_pow_eq_self_of_norm_sub_lt_one le_rfl hpow (one_pow _) hsub

lemma teichLift_mul (a b : AlgebraicClosure (ZMod p)) :
    teichLift p (a * b) = teichLift p a * teichLift p b := by
  obtain ⟨Da, hDa, ha⟩ := exists_pow_eq_self_algClosure (p := p) a
  obtain ⟨Db, hDb, hb⟩ := exists_pow_eq_self_algClosure (p := p) b
  have hD : 1 ≤ Da * Db := Nat.mul_pos hDa hDb
  have ha' : a ^ (p ^ (Da * Db)) = a := by rw [pow_mul]; exact pow_eq_self_of_dvd ha Db hDb
  have hb' : b ^ (p ^ (Da * Db)) = b := by
    rw [mul_comm, pow_mul]; exact pow_eq_self_of_dvd hb Da hDa
  have hab' : (a * b) ^ (p ^ (Da * Db)) = a * b := by rw [mul_pow, ha', hb']
  have hpow_lhs : (teichLift p (a * b)) ^ (p ^ (Da * Db)) = teichLift p (a * b) :=
    teichLift_pow_eq_self hD hab'
  have hpow_rhs : (teichLift p a * teichLift p b) ^ (p ^ (Da * Db)) =
      teichLift p a * teichLift p b := by
    rw [mul_pow, teichLift_pow_eq_self hD ha', teichLift_pow_eq_self hD hb']
  have hsub : ‖teichLift p (a * b) - teichLift p a * teichLift p b‖ < 1 := by
    change ‖(⟨teichLift p (a * b), norm_teichLift_le_one (a * b)⟩ : padicValSubring p).val -
      (⟨teichLift p a, norm_teichLift_le_one a⟩ *
        ⟨teichLift p b, norm_teichLift_le_one b⟩ : padicValSubring p).val‖ < 1
    rw [← padicRed_eq_iff p, map_mul, padicRed_teichLift, padicRed_teichLift,
      padicRed_teichLift, map_mul]
  exact eq_of_pow_eq_self_of_norm_sub_lt_one hD hpow_lhs hpow_rhs hsub

lemma teichLift_pow (a : AlgebraicClosure (ZMod p)) (k : ℕ) :
    teichLift p (a ^ k) = (teichLift p a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, teichLift_mul, ih, pow_succ]

lemma teichLift_prod {ι : Type*} (s : Finset ι) (f : ι → AlgebraicClosure (ZMod p)) :
    teichLift p (∏ i ∈ s, f i) = ∏ i ∈ s, teichLift p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, teichLift_mul, ih, Finset.prod_insert hi]

lemma teichLift_injective : Function.Injective (teichLift p) := by
  intro a b h
  apply padicResidueLift_injective p
  rw [← padicRed_teichLift a, ← padicRed_teichLift b]
  congr 1; exact Subtype.ext h

lemma teichLift_eq_zero_iff {a : AlgebraicClosure (ZMod p)} : teichLift p a = 0 ↔ a = 0 := by
  constructor
  · intro h; exact teichLift_injective (h.trans (teichLift_zero (p := p)).symm)
  · rintro rfl; exact teichLift_zero

lemma norm_teichLift_eq_one {a : AlgebraicClosure (ZMod p)} (ha : a ≠ 0) :
    ‖teichLift p a‖ = 1 := by
  obtain ⟨D, hD, hpow⟩ := exists_pow_eq_self_algClosure (p := p) a
  exact norm_eq_one_of_pow_eq_self hD (teichLift_pow_eq_self hD hpow)
    (fun h0 => ha (teichLift_eq_zero_iff.mp h0))

end Teichmuller

/-! ### Part 3: Trace Congruence and Dwork Splitting Identification -/

section TraceAndSplitting

variable {p : ℕ} [Fact p.Prime]

private lemma norm_add_pow_p_sub_le {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a + b) ^ p - (a ^ p + b ^ p)‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hexp : (a + b) ^ p - (a ^ p + b ^ p) =
      ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 1 ≤ k ∧ k < p),
        a ^ k * b ^ (p - k) * ((p.choose k : ℕ) : ℂ_[p]) := by
    rw [add_pow]
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
    have hp_mem : p ∈ (Finset.range (p + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hp.ne_zero, Finset.mem_range.mpr (Nat.lt_succ_self p)⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hp_mem]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      Nat.sub_self, Nat.choose_self]
    have hfilt : ((Finset.range (p + 1)).erase 0).erase p =
        (Finset.range (p + 1)).filter (fun k => 1 ≤ k ∧ k < p) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]; ring
  rw [hexp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))
    fun k hk => ?_
  have hk' := (Finset.mem_filter.mp hk).2
  have hdvd : p ∣ p.choose k := Nat.Prime.dvd_choose_self hp (by omega) hk'.2
  obtain ⟨c, hc⟩ := hdvd
  have hc_norm : ‖((p.choose k : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [hc, Nat.cast_mul, norm_mul, teich_norm_p]
    calc (p : ℝ)⁻¹ * ‖(c : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_natCast_padicComplex_le_one p c)
            (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = (p : ℝ)⁻¹ := mul_one _
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖a‖ ^ k * ‖b‖ ^ (p - k) * ‖((p.choose k : ℕ) : ℂ_[p])‖
      ≤ 1 * 1 * (p : ℝ)⁻¹ := by
        refine mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg _) ha)
          (pow_le_one₀ (norm_nonneg _) hb) (pow_nonneg (norm_nonneg _) _) zero_le_one)
          hc_norm (norm_nonneg _) (by positivity)
    _ = (p : ℝ)⁻¹ := by ring

private lemma norm_sum_pow_p_sub_le {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p])
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∑ i ∈ s, f i) ^ p - ∑ i ∈ s, (f i) ^ p‖ ≤ (p : ℝ)⁻¹ := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.ne_zero, sub_self, norm_zero]
    exact inv_nonneg.mpr (Nat.cast_nonneg p)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hfs : ‖∑ i ∈ s, f i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
    have h1 := norm_add_pow_p_sub_le hfa hfs
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsplit : (f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + ∑ i ∈ s, f i ^ p) =
        ((f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + (∑ i ∈ s, f i) ^ p)) +
          ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

/-- Exact `p`-adic trace congruence: for every `x : FqSubfield p d m` (`1 ≤ d`, `1 ≤ m`), the
Teichmüller trace `∑_{j < d * m} (teichLift p x)^{p^j}` agrees with `(fqTrace p d m x).val`
within `(p : ℝ)⁻¹`. -/
theorem norm_sum_pow_teichLift_sub_fqTrace_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : FqSubfield p d m) :
    ‖(∑ j ∈ Finset.range (d * m), (teichLift p x.val) ^ (p ^ j)) -
        (((fqTrace p d m x).val : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  set D := d * m
  have hD : 1 ≤ D := Nat.mul_pos hd hm
  set t := teichLift p x.val
  have hx_pow : x.val ^ (p ^ D) = x.val := (mem_fqSubfield_of_pos hd hm).mp x.property
  have ht_pow : t ^ (p ^ D) = t := teichLift_pow_eq_self hD hx_pow
  have ht_le : ‖t‖ ≤ 1 := norm_teichLift_le_one x.val
  set S : ℂ_[p] := ∑ j ∈ Finset.range D, t ^ (p ^ j)
  set r₀ : ℕ := (fqTrace p d m x).val
  have hS_le : ‖S‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht_le
  -- Step 1: S and r₀ have the same residue mod m_{ℂ_[p]}, so ‖S - r₀‖ < 1
  have hδ_lt : ‖S - (r₀ : ℂ_[p])‖ < 1 := by
    rw [← padicRed_eq_iff p ⟨S, hS_le⟩ ⟨(r₀ : ℂ_[p]), norm_natCast_padicComplex_le_one p r₀⟩]
    have hred_S : padicRed p ⟨S, hS_le⟩ =
        ∑ j ∈ Finset.range D, (padicResidueLift p x.val) ^ (p ^ j) := by
      have hS_sub : (⟨S, hS_le⟩ : padicValSubring p) =
          ∑ j ∈ Finset.range D, ⟨t, ht_le⟩ ^ (p ^ j) := by
        apply Subtype.ext; simp [S]
      rw [hS_sub, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_pow, padicRed_teichLift]
    have hred_r : padicRed p ⟨(r₀ : ℂ_[p]), norm_natCast_padicComplex_le_one p r₀⟩ =
        padicResidueLift p (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x)) := by
      have hr_zmod : (r₀ : ZMod p) = fqTrace p d m x := ZMod.natCast_zmod_val _
      rw [← hr_zmod, map_natCast, map_natCast]
      have hsub : (⟨(r₀ : ℂ_[p]), norm_natCast_padicComplex_le_one p r₀⟩ : padicValSubring p) =
          (r₀ : padicValSubring p) := Subtype.ext (by simp)
      rw [hsub, map_natCast]
    rw [hred_S, hred_r, algebraMap_fqTrace p d m x, max_eq_right hd, max_eq_right hm, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_pow]
  -- Step 2: ‖S^p - S‖ ≤ p⁻¹ since Frobenius permutes the terms of S
  have hS_frob : ‖S ^ p - S‖ ≤ (p : ℝ)⁻¹ := by
    have hshift : ∑ j ∈ Finset.range D, (t ^ (p ^ j)) ^ p = S := by
      have hterm : ∀ j, (t ^ (p ^ j)) ^ p = t ^ (p ^ (j + 1)) := fun j => by
        rw [← pow_mul, ← pow_succ]
      simp_rw [hterm]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
      change ∑ j ∈ Finset.range D, t ^ (p ^ (j + 1)) = ∑ j ∈ Finset.range D, t ^ (p ^ j)
      rw [hk, Finset.sum_range_succ, Finset.sum_range_succ' (fun j => t ^ (p ^ j))]
      have hk1 : k + 1 = D := hk.symm
      rw [hk1, ht_pow, pow_zero, pow_one, add_comm]
    calc ‖S ^ p - S‖ = ‖(∑ j ∈ Finset.range D, t ^ (p ^ j)) ^ p -
            ∑ j ∈ Finset.range D, (t ^ (p ^ j)) ^ p‖ := by rw [hshift]
      _ ≤ (p : ℝ)⁻¹ := norm_sum_pow_p_sub_le (Finset.range D) (fun j => t ^ (p ^ j)) fun j _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht_le
  -- Step 3: Fermat's little theorem gives ‖r₀^p - r₀‖ ≤ p⁻¹
  have hr_frob : ‖(r₀ : ℂ_[p]) ^ p - (r₀ : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    have hflt : ((r₀ : ZMod p) ^ p) = (r₀ : ZMod p) := ZMod.pow_card _
    have hle_nat : r₀ ≤ r₀ ^ p := Nat.le_self_pow hp.ne_zero r₀
    have hdvd : p ∣ (r₀ ^ p - r₀) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_nat, Nat.cast_pow, hflt, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have hcast : (r₀ : ℂ_[p]) ^ p - (r₀ : ℂ_[p]) = ((r₀ ^ p - r₀ : ℕ) : ℂ_[p]) := by
      rw [Nat.cast_sub hle_nat, Nat.cast_pow]
    rw [hcast, hc, Nat.cast_mul, norm_mul, teich_norm_p]
    calc (p : ℝ)⁻¹ * ‖(c : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_natCast_padicComplex_le_one p c)
            (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = (p : ℝ)⁻¹ := mul_one _
  -- Step 4: Write δ = S - r₀; then ‖δ^p - δ‖ ≤ p⁻¹ and ‖δ‖ < 1 forces ‖δ‖ ≤ p⁻¹
  set δ := S - (r₀ : ℂ_[p])
  have hS_eq : S = (r₀ : ℂ_[p]) + δ := by simp [δ]
  have hδ_frob : ‖δ ^ p - δ‖ ≤ (p : ℝ)⁻¹ := by
    have hid : δ ^ p - δ = (S ^ p - S) - ((r₀ : ℂ_[p]) ^ p - (r₀ : ℂ_[p])) -
        (((r₀ : ℂ_[p]) + δ) ^ p - ((r₀ : ℂ_[p]) ^ p + δ ^ p)) := by
      rw [hS_eq]; ring
    rw [hid, sub_eq_add_neg, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hS_frob ?_)
      rw [norm_neg]; exact hr_frob
    · rw [norm_neg]
      exact norm_add_pow_p_sub_le (norm_natCast_padicComplex_le_one p r₀) hδ_lt.le
  by_contra hgt
  push Not at hgt
  have hδ_pos : 0 < ‖δ‖ := lt_trans (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)) hgt
  have hpow_lt : ‖δ ^ p‖ < ‖δ‖ := by
    rw [norm_pow]
    calc ‖δ‖ ^ p < ‖δ‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hδ_pos hδ_lt hp.one_lt
      _ = ‖δ‖ := pow_one _
  have hnorm_sub : ‖δ ^ p - δ‖ = ‖δ‖ := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := δ ^ p) (y := -δ) (by rw [norm_neg]; exact hpow_lt.ne)
    rw [norm_neg, max_eq_right hpow_lt.le] at h
    simpa [sub_eq_add_neg] using h
  rw [hnorm_sub] at hδ_frob
  linarith

lemma dworkThetaInv_one_eq_inv : dworkThetaInv p 1 = (dworkTheta p 1)⁻¹ := by
  have hgy : ‖dworkGamma p * (1 : ℂ_[p])‖ < 1 := by rw [mul_one]; exact norm_dworkGamma_lt_one
  exact eq_inv_of_mul_eq_one_right (dworkTheta_mul_inv hgy)

lemma dworkThetaInv_one_pow_p : (dworkThetaInv p 1) ^ p = 1 := by
  rw [dworkThetaInv_one_eq_inv, inv_pow, dworkTheta_one_pow_p, inv_one]

/-- Dwork splitting formula for `θ^+` evaluated on Teichmüller lifts of `FqSubfield p d m`. -/
theorem prod_dworkTheta_teichLift_eq_canonicalAddChar {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : FqSubfield p d m) :
    ∏ j ∈ Finset.range (d * m), dworkTheta p ((teichLift p x.val) ^ (p ^ j)) =
      canonicalAddChar p d m (dworkTheta p 1) (dworkTheta_one_pow_p (p := p)) x := by
  rw [canonicalAddChar_apply]
  exact prod_dworkTheta_teichmuller (Nat.mul_pos hd hm)
    (teichLift_pow_eq_self (Nat.mul_pos hd hm) ((mem_fqSubfield_of_pos hd hm).mp x.property))
    (norm_sum_pow_teichLift_sub_fqTrace_le hd hm x)

/-- Dwork splitting formula for `θ^-` evaluated on Teichmüller lifts of `FqSubfield p d m`. -/
theorem prod_dworkThetaInv_teichLift_eq_canonicalAddChar {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : FqSubfield p d m) :
    ∏ j ∈ Finset.range (d * m), dworkThetaInv p ((teichLift p x.val) ^ (p ^ j)) =
      canonicalAddChar p d m (dworkThetaInv p 1) (dworkThetaInv_one_pow_p (p := p)) x := by
  rw [canonicalAddChar_apply]
  exact prod_dworkThetaInv_teichmuller (Nat.mul_pos hd hm)
    (teichLift_pow_eq_self (Nat.mul_pos hd hm) ((mem_fqSubfield_of_pos hd hm).mp x.property))
    (norm_sum_pow_teichLift_sub_fqTrace_le hd hm x)

end TraceAndSplitting

/-! ### Part 4: Bijection Between `(FqSubfield p d m)ˣ` and Primitive Roots of Unity -/

section UnitsBijection

variable {p : ℕ} [Fact p.Prime]

/-- Bijection between `(FqSubfield p d m)ˣ` and `Fin (p ^ (d * m) - 1)` matching `teichLift` with
powers of any primitive `(p ^ (d * m) - 1)`-th root of unity `ζ : ℂ_[p]`. -/
theorem exists_teichLift_units_equiv {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ (d * m) - 1)) :
    ∃ e : (FqSubfield p d m)ˣ ≃ Fin (p ^ (d * m) - 1),
      ∀ a : (FqSubfield p d m)ˣ, teichLift p (a : FqSubfield p d m).val = ζ ^ (e a).val := by
  classical
  have hp : p.Prime := Fact.out
  set D := d * m
  have hD : 1 ≤ D := Nat.mul_pos hd hm
  set N := p ^ D - 1
  have hN_pos : 1 ≤ N := by have := one_lt_pow₀ hp.one_lt (by omega : D ≠ 0); omega
  let S : Finset ℂ_[p] := Finset.univ.image (fun t : Fin N => ζ ^ t.val)
  have hpow_inj : Function.Injective (fun t : Fin N => ζ ^ t.val) := fun t₁ t₂ h =>
    Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr t₁.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr t₂.isLt)) h)
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hpow_inj, Finset.card_univ, Fintype.card_fin]
  have hf_inj : Function.Injective (fun a : (FqSubfield p d m)ˣ =>
      teichLift p (a : FqSubfield p d m).val) := fun a₁ a₂ h =>
    Units.ext (Subtype.ext (teichLift_injective h))
  let P : Polynomial ℂ_[p] := Polynomial.X ^ N - Polynomial.C 1
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < N) 1
  have hR_le : P.roots.toFinset.card ≤ N := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = N := Polynomial.natDegree_X_pow_sub_C 1
  have hS_sub : S ⊆ P.roots.toFinset := fun z hz => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    rw [← pow_mul, mul_comm t.val N, pow_mul, hζ.pow_eq_one, one_pow]
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hmem : ∀ a : (FqSubfield p d m)ˣ, teichLift p (a : FqSubfield p d m).val ∈ S := fun a => by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    have ha_ne : (a : FqSubfield p d m).val ≠ 0 := fun h0 => a.ne_zero (Subtype.ext h0)
    have ht_ne : teichLift p (a : FqSubfield p d m).val ≠ 0 :=
      fun h0 => ha_ne (teichLift_eq_zero_iff.mp h0)
    have hpow :=
      teichLift_pow_eq_self hD ((mem_fqSubfield_of_pos hd hm).mp (a : FqSubfield p d m).property)
    exact mul_right_cancel₀ ht_ne (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hpow, one_mul])
  let toFun : (FqSubfield p d m)ˣ → Fin N := fun a =>
    (Finset.mem_image.mp (hmem a)).choose
  have htoFun_spec : ∀ a : (FqSubfield p d m)ˣ,
      ζ ^ (toFun a).val = teichLift p (a : FqSubfield p d m).val := fun a =>
    (Finset.mem_image.mp (hmem a)).choose_spec.2
  have htoFun_inj : Function.Injective toFun := fun a₁ a₂ h =>
    hf_inj (show teichLift p (a₁ : FqSubfield p d m).val =
        teichLift p (a₂ : FqSubfield p d m).val by
      rw [← htoFun_spec a₁, ← htoFun_spec a₂, h])
  have hcard_units : Fintype.card (FqSubfield p d m)ˣ = Fintype.card (Fin N) := by
    rw [Fintype.card_congr (unitsEquivNeZero (G₀ := FqSubfield p d m)),
      Fintype.card_subtype_compl, card_fqSubfield p d m hd hm, Fintype.card_unique,
      Fintype.card_fin]
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, hcard_units⟩
  exact ⟨Equiv.ofBijective toFun hbij, fun a => (htoFun_spec a).symm⟩

end UnitsBijection

end Dwork

end
