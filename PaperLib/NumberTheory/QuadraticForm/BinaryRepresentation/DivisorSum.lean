module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Prime
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Jacobi's Two-Square Formula, Eisenstein's Norm Formula, and Sharpness Witnesses

Jacobi's two-square divisor-sum formula for `x² + y²` and Eisenstein's norm divisor-sum formula
for `x² + x y + y²`, proved via Euclidean factorization in the rings of Gaussian and Eisenstein
integers `QuadraticAlgebra ℤ (-1) b` (`b ∈ {0, 1}`), together with concrete non-vacuity and
sharpness witnesses on `TauCeti.BinaryQuadraticForm ℤ`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one`: Jacobi's two-square formula
  `r_{[1,0,1]}(n) = 4 * ∑ d ∈ n.divisors, kroneckerSym (-4) d` for `n ≥ 1`.
* `TauCeti.BinaryQuadraticForm.reprCount_mk_one_one_one`: Eisenstein's norm divisor-sum formula
  `r_{[1,1,1]}(n) = 6 * ∑ d ∈ n.divisors, kroneckerSym (-3) d` for `n ≥ 1`.
* `TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one_five_and_three`,
  `TauCeti.BinaryQuadraticForm.reprCount_mk_one_one_one_seven_and_two`,
  `TauCeti.BinaryQuadraticForm.reprCount_mk_two_two_two_two_and_three`,
  `TauCeti.BinaryQuadraticForm.equivModRootFinset_mk_one_zero_one_five_and_three`: concrete
  split/inert, universal-bound (`12`), imprimitive-bound (`6`), and modular-root non-vacuity and
  sharpness witnesses.

## References

* Christian Aebi, Grant Cairns, *Following in Yiu's Footsteps but on the Eisenstein Lattice*,
  arXiv:2309.13551 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset QuadraticAlgebra
open scoped ArithmeticFunction.zeta

namespace TauCeti.BinaryQuadraticForm

/-! ### Jacobi's two-square formula and Eisenstein's norm divisor-sum formula -/

private abbrev QuadRing (b : ℤ) := QuadraticAlgebra ℤ (-1) b

private abbrev unitNormForm (b : ℤ) : BinaryQuadraticForm ℤ := ⟨1, b, 1⟩

private theorem unitNormForm_discrim_lt_zero {b : ℤ} (hb : b = 0 ∨ b = 1) :
    (unitNormForm b).discrim < 0 := by
  rcases hb with rfl | rfl <;> norm_num [discrim_def, _root_.discrim]

private theorem quadRing_norm_eq (b : ℤ) (z : QuadRing b) :
    z.norm = z.re ^ 2 + b * z.re * z.im + z.im ^ 2 := by rw [QuadraticAlgebra.norm_def]; ring

private theorem quadRing_four_mul_norm (b : ℤ) (z : QuadRing b) :
    4 * z.norm = (2 * z.re + b * z.im) ^ 2 + (4 - b ^ 2) * z.im ^ 2 := by
  rw [quadRing_norm_eq]; ring

private theorem quadRing_norm_nonneg {b : ℤ} (hb : b = 0 ∨ b = 1) (z : QuadRing b) :
    0 ≤ z.norm := by
  have hb2 : 3 ≤ 4 - b ^ 2 := by rcases hb with rfl | rfl <;> norm_num
  nlinarith [quadRing_four_mul_norm b z, sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im]

private theorem quadRing_norm_eq_zero_iff {b : ℤ} (hb : b = 0 ∨ b = 1) {z : QuadRing b} :
    z.norm = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  have hb2 : 3 ≤ 4 - b ^ 2 := by rcases hb with rfl | rfl <;> norm_num
  have h4 := quadRing_four_mul_norm b z
  have him : z.im = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im])
  rw [him] at h4
  have hre : z.re = 0 := by have := sq_eq_zero_iff.mp (by nlinarith : (2 * z.re) ^ 2 = 0); omega
  ext <;> simp [hre, him]

private def nearDiv (m N : ℤ) : ℤ := (2 * m + N) / (2 * N)

private theorem two_mul_sub_nearDiv_sq_le (m : ℤ) {N : ℤ} (hN : 0 < N) :
    (2 * (m - N * nearDiv m N)) ^ 2 ≤ N ^ 2 := by
  have hsub : 2 * (m - N * nearDiv m N) = (2 * m + N) % (2 * N) - N := by
    dsimp [nearDiv]; linear_combination -Int.mul_ediv_add_emod (2 * m + N) (2 * N)
  rw [hsub]
  nlinarith [Int.emod_nonneg (2 * m + N) (by omega : 2 * N ≠ 0),
    Int.emod_lt_of_pos (2 * m + N) (by omega : 0 < 2 * N)]

private def quadDiv (b : ℤ) (z w : QuadRing b) : QuadRing b :=
  if w = 0 then 0 else ⟨nearDiv (z * star w).re w.norm, nearDiv (z * star w).im w.norm⟩

private def quadMod (b : ℤ) (z w : QuadRing b) : QuadRing b := z - w * quadDiv b z w

private theorem quadMod_norm_lt {b : ℤ} (hb : b = 0 ∨ b = 1) (z : QuadRing b) {w : QuadRing b}
    (hw : w ≠ 0) : (quadMod b z w).norm < w.norm := by
  have hN : 0 < w.norm := lt_of_le_of_ne (quadRing_norm_nonneg hb w)
    (Ne.symm ((quadRing_norm_eq_zero_iff hb).not.mpr hw))
  set u := z * star w; set N := w.norm
  set q : QuadRing b := ⟨nearDiv u.re N, nearDiv u.im N⟩
  have hmul : quadMod b z w * star w = ⟨u.re - N * q.re, u.im - N * q.im⟩ := by
    have hww := (QuadraticAlgebra.algebraMap_norm_eq_mul_star w).symm
    rw [show quadMod b z w * star w = u - algebraMap ℤ (QuadRing b) N * q by
      rw [quadMod, quadDiv, ite_eq_right hw, sub_mul, mul_right_comm, hww]]
    ext <;> simp
  have hprod : (quadMod b z w * star w).norm = (quadMod b z w).norm * N := by
    rw [map_mul, QuadraticAlgebra.norm_star]
  have hre := two_mul_sub_nearDiv_sq_le u.re hN; have him := two_mul_sub_nearDiv_sq_le u.im hN
  set α := u.re - N * q.re; set β := u.im - N * q.im
  have hαβ : |2 * α * (2 * β)| ≤ N ^ 2 := by
    have hsq : (2 * α * (2 * β)) ^ 2 ≤ (N ^ 2) ^ 2 := by
      calc (2 * α * (2 * β)) ^ 2 = (2 * α) ^ 2 * (2 * β) ^ 2 := by ring
        _ ≤ N ^ 2 * N ^ 2 := mul_le_mul hre him (sq_nonneg _) (sq_nonneg _)
        _ = (N ^ 2) ^ 2 := by ring
    simpa [abs_of_nonneg (sq_nonneg N)] using sq_le_sq.mp hsq
  have hbound : 4 * (quadMod b z w * star w).norm ≤ 3 * N ^ 2 := by
    rw [hmul, quadRing_norm_eq]; dsimp only
    rcases hb with rfl | rfl <;> [nlinarith; (have := abs_le.mp hαβ; nlinarith)]
  nlinarith

private instance instQuadEuclideanDomain {b : ℤ} [hb : Fact (b = 0 ∨ b = 1)] :
    EuclideanDomain (QuadRing b) where
  __ := (inferInstance : CommRing (QuadRing b))
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
  quotient := quadDiv b
  quotient_zero z := by simp [quadDiv]
  remainder := quadMod b
  quotient_mul_add_remainder_eq z w := by simp [quadMod]
  r z w := z.norm.natAbs < w.norm.natAbs
  r_wellFounded := (measure (fun z : QuadRing b ↦ z.norm.natAbs)).wf
  remainder_lt z {w} hw := by
    have := quadMod_norm_lt hb.out z hw; have := quadRing_norm_nonneg hb.out (quadMod b z w)
    have := quadRing_norm_nonneg hb.out w; omega
  mul_left_not_lt z {w} hw := by
    rw [not_lt]
    have h1 : 1 ≤ w.norm := by
      have := lt_of_le_of_ne (quadRing_norm_nonneg hb.out w)
        (Ne.symm ((quadRing_norm_eq_zero_iff hb.out).not.mpr hw)); omega
    have hle : z.norm ≤ (z * w).norm := by
      rw [map_mul]; exact le_mul_of_one_le_right (quadRing_norm_nonneg hb.out z) h1
    have := quadRing_norm_nonneg hb.out z; omega

private theorem quadDiv_mul_cancel_left {b : ℤ} [hb : Fact (b = 0 ∨ b = 1)] {w : QuadRing b}
    (hw : w ≠ 0) (q : QuadRing b) : quadDiv b (w * q) w = q := by
  have hrem : quadMod b (w * q) w = 0 := by
    by_contra hne0
    obtain ⟨c, hc⟩ : w ∣ quadMod b (w * q) w := dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hc0 : c ≠ 0 := fun h ↦ hne0 (hc.trans (by simp [h]))
    have hc1 : 1 ≤ c.norm := by
      have := lt_of_le_of_ne (quadRing_norm_nonneg hb.out c)
        (Ne.symm ((quadRing_norm_eq_zero_iff hb.out).not.mpr hc0)); omega
    have hlt := quadMod_norm_lt hb.out (w * q) hw
    have hn : (quadMod b (w * q) w).norm = w.norm * c.norm := by rw [hc, map_mul]
    nlinarith [quadRing_norm_nonneg hb.out w]
  exact mul_left_cancel₀ hw (sub_eq_zero.mp hrem).symm

private theorem reprCount_mul_norm_of_forall_dvd {b : ℤ} [hb : Fact (b = 0 ∨ b = 1)]
    {π : QuadRing b} {d : ℕ} (hd : 0 < d) (hπ_norm : π.norm = (d : ℤ))
    (hdvd_all : ∀ z : QuadRing b, (d : ℤ) ∣ z.norm → π ∣ z) (n' : ℕ) :
    (unitNormForm b).reprCount (d * n') = (unitNormForm b).reprCount n' := by
  have ha : 0 < (unitNormForm b).a := by simp
  have hD := unitNormForm_discrim_lt_zero hb.out
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have hπ0 : π ≠ 0 := fun h ↦ hdZ (by simpa [h] using hπ_norm.symm)
  have hev (x y : ℤ) : (unitNormForm b).eval x y = (⟨x, y⟩ : QuadRing b).norm := by
    rw [quadRing_norm_eq, eval_def]; simp
  have heta (z : QuadRing b) : (⟨z.re, z.im⟩ : QuadRing b) = z := by ext <;> rfl
  rw [reprCount_def, reprCount_def]
  refine card_nbij' (fun v ↦ let q := quadDiv b ⟨v.1, v.2⟩ π; (q.re, q.im))
    (fun v ↦ let z := π * ⟨v.1, v.2⟩; (z.re, z.im)) ?_ ?_ ?_ ?_
  · intro v hv; rw [mem_coe, mem_reprShell_iff_of_posDef ha hD, hev] at hv ⊢; dsimp only
    obtain ⟨q, hq⟩ := hdvd_all ⟨v.1, v.2⟩ ⟨n', by exact_mod_cast hv⟩
    rw [heta, hq, quadDiv_mul_cancel_left hπ0]
    have hn := congrArg QuadraticAlgebra.norm hq
    rw [hv, map_mul, hπ_norm, Nat.cast_mul] at hn; exact mul_left_cancel₀ hdZ hn.symm
  · intro v hv; rw [mem_coe, mem_reprShell_iff_of_posDef ha hD, hev] at hv ⊢; dsimp only
    rw [heta, map_mul, hπ_norm, hv, Nat.cast_mul]
  · intro v hv; dsimp only; rw [mem_coe, mem_reprShell_iff_of_posDef ha hD, hev] at hv
    obtain ⟨q, hq⟩ := hdvd_all ⟨v.1, v.2⟩ ⟨n', by exact_mod_cast hv⟩
    have heq : π * quadDiv b ⟨v.1, v.2⟩ π = ⟨v.1, v.2⟩ := by rw [hq, quadDiv_mul_cancel_left hπ0]
    rw [heta]; exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  · intro v _; dsimp only; rw [heta, quadDiv_mul_cancel_left hπ0]

private theorem prime_of_norm_eq_prime {b : ℤ} [hb : Fact (b = 0 ∨ b = 1)] {π : QuadRing b}
    {p : ℕ} (hp : p.Prime) (hπ_norm : π.norm = (p : ℤ)) : Prime π := by
  refine _root_.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu) with h | h <;>
      { have := hp.two_le; omega }
  · have hn := congrArg QuadraticAlgebra.norm hxy; rw [hπ_norm, map_mul] at hn
    have hx0 := quadRing_norm_nonneg hb.out x; have hy0 := quadRing_norm_nonneg hb.out y
    have hnat : x.norm.natAbs * y.norm.natAbs = p := by
      simpa [Int.natAbs_mul] using (congrArg Int.natAbs hn).symm
    rcases hp.eq_one_or_self_of_dvd x.norm.natAbs ⟨y.norm.natAbs, hnat.symm⟩ with hx1 | hxp
    · left; have h1 : x.norm = 1 := by omega
      exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h1.symm ▸ isUnit_one)
    · right; have : y.norm.natAbs = 1 := by nlinarith [hp.pos]
      have h1 : y.norm = 1 := by omega
      exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h1.symm ▸ isUnit_one)

private theorem reprCount_unitNormForm_prime {b : ℤ} (hb : b = 0 ∨ b = 1) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ b ^ 2 - 4) :
    ((unitNormForm b).reprCount p : ℤ) =
      (orderUnitCount (b ^ 2 - 4) : ℤ) * (1 + kroneckerSym (b ^ 2 - 4) p) := by
  have hn0 : (4 - b ^ 2).toNat ≠ 0 := by rcases hb with rfl | rfl <;> decide
  have hn4 : (-(4 - b ^ 2).toNat : ℤ) % 4 = 0 ∨ (-(4 - b ^ 2).toNat : ℤ) % 4 = 1 := by
    rcases hb with rfl | rfl <;> decide
  have hD_eq : (-(4 - b ^ 2).toNat : ℤ) = b ^ 2 - 4 := by rcases hb with rfl | rfl <;> decide
  have hprf : primitiveReducedForms (4 - b ^ 2).toNat = {unitNormForm b} := by
    ext f; rw [mem_primitiveReducedForms hn0, hD_eq, mem_singleton]
    refine ⟨fun ⟨hd, hr, _⟩ ↦ ?_, ?_⟩
    · rw [discrim_def] at hd; rw [isReducedForm_iff] at hr
      have hdlt : discrim f.a f.b f.c < 0 := by rcases hb with rfl | rfl <;> omega
      have ha : 0 < f.a := pos_of_nonneg_of_discrim_lt_zero ((abs_nonneg _).trans hr.1) hdlt
      rw [_root_.discrim] at hd
      have hb2 : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos ha] using hr.1)
      have hac : f.a ^ 2 ≤ f.a * f.c := by simpa [sq] using mul_le_mul_of_nonneg_left hr.2.1 ha.le
      have ha1 : f.a = 1 := by rcases hb with rfl | rfl <;> norm_num at hd <;> nlinarith
      have hb_b : -1 ≤ f.b ∧ f.b ≤ 1 := abs_le.mp (ha1 ▸ hr.1)
      rcases hb with rfl | rfl
      · have hb0 : f.b = 0 := by
          rcases (by omega : f.b = -1 ∨ f.b = 0 ∨ f.b = 1) with hb' | hb' | hb' <;>
            { rw [ha1, hb'] at hd; omega }
        have hc1 : f.c = 1 := by rw [ha1, hb0] at hd; omega
        ext <;> assumption
      · have hne0 : f.b ≠ 0 := by intro hb0; rw [ha1, hb0] at hd; omega
        have habs : |f.b| = f.a := by
          rcases (by omega : f.b = -1 ∨ f.b = 1) with hb' | hb' <;> simp [ha1, hb']
        have hb1 : f.b = 1 := by have := hr.2.2 (Or.inl habs); omega
        have hc1 : f.c = 1 := by rw [ha1, hb1] at hd; omega
        ext <;> assumption
    · rintro rfl
      refine ⟨by simp [discrim_def, _root_.discrim], ?_,
        isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)⟩
      rw [isReducedForm_iff]; rcases hb with rfl | rfl <;> norm_num
  have hsum := sum_primitiveReducedForms_reprCount_eq hn0 hn4 hp (hD_eq ▸ hndvd)
  rwa [hprf, sum_singleton, hD_eq] at hsum

private theorem reprCount_unitNormForm_ramified {b : ℤ} (hb : b = 0 ∨ b = 1) {p : ℕ}
    (hp : p.Prime) (h0 : kroneckerSym (b ^ 2 - 4) p = 0) (k m : ℕ) :
    (unitNormForm b).reprCount (p ^ k * m) = (unitNormForm b).reprCount m := by
  let : Fact (b = 0 ∨ b = 1) := ⟨hb⟩
  have hbp : (b = 0 ∧ p = 2) ∨ (b = 1 ∧ p = 3) := by
    have hgcd := kroneckerSym_eq_zero_iff.mp h0; rw [Int.gcd_eq_natAbs_gcd_natAbs] at hgcd
    rcases hb with rfl | rfl
    · refine Or.inl ⟨rfl, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n := 2) ?_)⟩
      by_contra hnd; exact hgcd ((hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one)
    · refine Or.inr ⟨rfl, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ?_⟩
      by_contra hnd; exact hgcd ((hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one)
  set π : QuadRing b := ⟨1, 1⟩
  have hπ_norm : π.norm = (p : ℤ) := by
    rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [π, quadRing_norm_eq]
  have hprime : Prime π := prime_of_norm_eq_prime hp hπ_norm
  have hπ_dvd_star : π ∣ star π := ⟨⟨b, -1⟩, by ext <;> simp [π]; ring⟩
  have hdvd_all (z : QuadRing b) (hzn : (p : ℤ) ∣ z.norm) : π ∣ z := by
    obtain ⟨q, hq⟩ := hzn
    have hzz : π ∣ z * star z := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hq, map_mul, ← hπ_norm,
        QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      exact ⟨star π * algebraMap ℤ (QuadRing b) q, by ring⟩
    rcases hprime.dvd_or_dvd hzz with h1 | ⟨w, hw⟩
    · exact h1
    · exact hπ_dvd_star.trans ⟨star w, by rw [← mul_comm (star w), ← star_mul, ← hw, star_star]⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, reprCount_mul_norm_of_forall_dvd hp.pos hπ_norm hdvd_all, ih]

private theorem reprCount_unitNormForm_inert {b : ℤ} (hb : b = 0 ∨ b = 1) {p : ℕ} (hp : p.Prime)
    (hm1 : kroneckerSym (b ^ 2 - 4) p = -1) {m : ℕ} (hndvd_m : ¬ p ∣ m) (k : ℕ) :
    ((unitNormForm b).reprCount (p ^ k * m) : ℤ) =
      (∑ i ∈ range (k + 1), (-1 : ℤ) ^ i) * ((unitNormForm b).reprCount m : ℤ) := by
  let : Fact (b = 0 ∨ b = 1) := ⟨hb⟩
  have ha : 0 < (unitNormForm b).a := by simp
  have hD := unitNormForm_discrim_lt_zero hb
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hev (x y : ℤ) : (unitNormForm b).eval x y = (⟨x, y⟩ : QuadRing b).norm := by
    rw [quadRing_norm_eq, eval_def]; simp
  have hndvdD : ¬ (p : ℤ) ∣ b ^ 2 - 4 := fun hd ↦ by
    have hgcd : Int.gcd (b ^ 2 - 4) (p : ℤ) ≠ 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
      exact fun h ↦ hp.not_dvd_one (h ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) dvd_rfl)
    have hz := kroneckerSym_eq_zero_iff.mpr hgcd
    omega
  have hno_p : (unitNormForm b).reprCount p = 0 := by
    have h := reprCount_unitNormForm_prime hb hp hndvdD; rw [hm1] at h; omega
  have hprime_p : Prime (p : QuadRing b) := by
    refine _root_.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hn := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
      rw [QuadraticAlgebra.norm_natCast] at hn
      rcases Int.isUnit_iff.mp hn with h | h <;> nlinarith [hp.two_le]
    · by_contra! hnu; rcases hnu with ⟨hx, hy⟩
      have hnu_abs {z : QuadRing b} (hz : ¬ IsUnit z) : z.norm.natAbs ≠ 1 := fun h1 ↦ hz <|
        QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
          ((by have := quadRing_norm_nonneg hb z; omega : z.norm = 1).symm ▸ isUnit_one)
      have hn := congrArg (Int.natAbs ∘ QuadraticAlgebra.norm) hxy
      simp only [Function.comp_apply, QuadraticAlgebra.norm_natCast, map_mul, Int.natAbs_pow,
        Int.natAbs_natCast, Int.natAbs_mul] at hn
      obtain ⟨j, hj2, hjeq⟩ := (Nat.dvd_prime_pow hp).mp ⟨y.norm.natAbs, hn⟩
      have hj1 : j = 1 := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact absurd hjeq (hnu_abs hx)
        · rfl
        · exact absurd (by nlinarith [pow_pos hp.pos 2] : y.norm.natAbs = 1) (hnu_abs hy)
      have hxnorm : (unitNormForm b).eval x.re x.im = (p : ℤ) := by
        rw [hev, show (⟨x.re, x.im⟩ : QuadRing b) = x by ext <;> rfl,
          ← Int.natAbs_of_nonneg (quadRing_norm_nonneg hb x), hjeq, hj1, pow_one]
      exact (reprCount_eq_zero_iff_of_posDef ha hD).mp hno_p x.re x.im hxnorm
  have hdvd_p (z : QuadRing b) (hd : (p : ℤ) ∣ z.norm) : (p : QuadRing b) ∣ z := by
    obtain ⟨q, hq⟩ := hd
    have hpzz : (p : QuadRing b) ∣ z * star z := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hq, map_mul]; simp
    exact (hprime_p.dvd_or_dvd hpzz).elim id fun ⟨w, hw⟩ ↦
      ⟨star w, by simpa [mul_comm] using congrArg star hw⟩
  have hstep2 (n' : ℕ) := reprCount_mul_norm_of_forall_dvd (pow_pos hp.pos 2)
    (by simp [QuadraticAlgebra.norm_natCast])
    (fun z hzn ↦ hdvd_p z ((dvd_pow_self (p : ℤ) two_ne_zero).trans (by simpa using hzn))) n'
  have hbase1 : (unitNormForm b).reprCount (p * m) = 0 := by
    rw [reprCount_eq_zero_iff_of_posDef ha hD]; intro x y hxy
    obtain ⟨c, hc⟩ := hdvd_p ⟨x, y⟩ ⟨m, by rw [← hev]; push_cast at hxy; exact hxy⟩
    have hn := congrArg QuadraticAlgebra.norm hc
    rw [← hev, hxy, map_mul, QuadraticAlgebra.norm_natCast] at hn
    exact hndvd_m (Int.natCast_dvd_natCast.mp
      ⟨c.norm, mul_left_cancel₀ hpZ (by push_cast at hn; linarith)⟩)
  have hpow2 (j n' : ℕ) :
      (unitNormForm b).reprCount (p ^ (2 * j) * n') = (unitNormForm b).reprCount n' := by
    induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, mul_assoc, hstep2, ih]
  have hsum_even (j : ℕ) : ∑ i ∈ range (2 * j + 1), (-1 : ℤ) ^ i = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        Odd.neg_one_pow ⟨j, rfl⟩, Even.neg_one_pow ⟨j + 1, by omega⟩]; norm_num
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [hpow2 j m, hsum_even j, one_mul]
  · rw [pow_succ, mul_assoc, hpow2 j (p * m), hbase1, sum_range_succ, hsum_even j,
      Odd.neg_one_pow ⟨j, rfl⟩]; simp

private theorem reprCount_unitNormForm_split {b : ℤ} (hb : b = 0 ∨ b = 1) {p : ℕ} (hp : p.Prime)
    (hp1 : kroneckerSym (b ^ 2 - 4) p = 1) {m : ℕ} (hndvd_m : ¬ p ∣ m) (k : ℕ) :
    (unitNormForm b).reprCount (p ^ k * m) = (k + 1) * (unitNormForm b).reprCount m := by
  let : Fact (b = 0 ∨ b = 1) := ⟨hb⟩
  have ha : 0 < (unitNormForm b).a := by simp
  have hD := unitNormForm_discrim_lt_zero hb
  have hndvdD : ¬ (p : ℤ) ∣ b ^ 2 - 4 := fun hd ↦ by
    have hgcd : Int.gcd (b ^ 2 - 4) (p : ℤ) ≠ 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
      exact fun h ↦ hp.not_dvd_one (h ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) dvd_rfl)
    have hz := kroneckerSym_eq_zero_iff.mpr hgcd
    omega
  have hpos_p : 0 < (unitNormForm b).reprCount p := by
    have h := reprCount_unitNormForm_prime hb hp hndvdD
    have := two_le_orderUnitCount (b ^ 2 - 4); rw [hp1] at h; omega
  obtain ⟨x₀, y₀, hx₀y₀⟩ := (reprCount_pos_iff_of_posDef ha hD).mp hpos_p
  set π : QuadRing b := ⟨x₀, y₀⟩
  have hev (x y : ℤ) : (unitNormForm b).eval x y = (⟨x, y⟩ : QuadRing b).norm := by
    rw [quadRing_norm_eq, eval_def]; simp
  have heta (z : QuadRing b) : (⟨z.re, z.im⟩ : QuadRing b) = z := by ext <;> rfl
  have hπ_norm : π.norm = (p : ℤ) := (hev x₀ y₀).symm.trans hx₀y₀
  have hprime : Prime π := prime_of_norm_eq_prime hp hπ_norm
  have hπ0 : π ≠ 0 := fun h ↦ hp.ne_zero (by simpa [h] using hπ_norm.symm)
  have hstar_π0 : star π ≠ 0 := star_ne_zero.mpr hπ0
  have hprZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dvd_star : ¬ (π ∣ star π) := fun ⟨u, hu⟩ ↦ by
    have hu_norm : u.norm = 1 := by
      have hn := congrArg QuadraticAlgebra.norm hu
      rw [QuadraticAlgebra.norm_star, map_mul, hπ_norm] at hn
      have : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
    have hp_im : ((p : QuadRing b) * star u).im = (π ^ 2).im := by
      have hp_eq : (p : QuadRing b) = π ^ 2 * u := by
        rw [show (p : QuadRing b) = algebraMap ℤ (QuadRing b) π.norm by simp [hπ_norm],
          QuadraticAlgebra.algebraMap_norm_eq_mul_star, hu]; ring
      rw [hp_eq, mul_assoc, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hu_norm, map_one,
        mul_one]
    have hp_dvd_im : (p : ℤ) ∣ π.im * (2 * π.re + b * π.im) := ⟨-u.im, by
      have him : ((p : QuadRing b) * star u).im = (p : ℤ) * (-u.im) := by simp
      have hsq_im : (π ^ 2).im = π.im * (2 * π.re + b * π.im) := by simp only [sq, im_mul]; ring
      linarith⟩
    have hp_dvd_πim : (p : ℤ) ∣ π.im := (hprZ.dvd_or_dvd hp_dvd_im).elim id fun h2 ↦ by
      have h4 := quadRing_four_mul_norm b π; rw [hπ_norm] at h4
      have hdvd_rhs : (p : ℤ) ∣ (4 - b ^ 2) * π.im ^ 2 := by
        rw [show (4 - b ^ 2) * π.im ^ 2 = 4 * (p : ℤ) - (2 * π.re + b * π.im) ^ 2 by linarith]
        exact dvd_sub (dvd_mul_left _ _) (dvd_pow h2 two_ne_zero)
      exact hprZ.dvd_of_dvd_pow ((hprZ.dvd_or_dvd hdvd_rhs).resolve_left fun h ↦
        hndvdD (by convert h.neg_right using 1; ring))
    have hnorm := quadRing_norm_eq b π; rw [hπ_norm] at hnorm
    obtain ⟨c₁, hc₁⟩ : (p : ℤ) ∣ π.re := hprZ.dvd_of_dvd_pow (n := 2) <| by
      rw [show π.re ^ 2 = (p : ℤ) - π.im * (b * π.re + π.im) by linarith]
      exact dvd_sub dvd_rfl (hp_dvd_πim.mul_right _)
    obtain ⟨c₂, hc₂⟩ := hp_dvd_πim; rw [hc₁, hc₂] at hnorm
    have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
      rw [Nat.cast_pow]; exact ⟨c₁ ^ 2 + b * c₁ * c₂ + c₂ ^ 2, by linarith⟩
    nlinarith [Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp hp2_dvd), hp.two_le]
  have hnot_dvd_prod (t : ℕ) (v : ℤ × ℤ) (hv : v ∈ (unitNormForm b).reprShell m) :
      ¬ (π ∣ (star π) ^ t * (⟨v.1, v.2⟩ : QuadRing b)) := fun hdvd ↦ by
    rcases hprime.dvd_or_dvd hdvd with h1 | ⟨q, hq⟩
    · exact hnot_dvd_star (hprime.dvd_of_dvd_pow h1)
    · have hn := congrArg QuadraticAlgebra.norm hq
      rw [← hev, (mem_reprShell_iff_of_posDef ha hD).mp hv, map_mul, hπ_norm] at hn
      exact hndvd_m (Int.natCast_dvd_natCast.mp ⟨q.norm, hn⟩)
  have hsurj (t : ℕ) (v : ℤ × ℤ) (hv : v ∈ (unitNormForm b).reprShell (p ^ t * m)) :
      ∃ i ≤ t, ∃ u ∈ (unitNormForm b).reprShell m,
        (⟨v.1, v.2⟩ : QuadRing b) = π ^ i * (star π) ^ (t - i) * ⟨u.1, u.2⟩ := by
    induction t generalizing v with
    | zero => exact ⟨0, le_rfl, v, by simpa using hv, by simp⟩
    | succ t ih =>
      set z : QuadRing b := ⟨v.1, v.2⟩
      have hznorm : z.norm = (p : ℤ) ^ (t + 1) * (m : ℤ) := by
        rw [← hev]; exact_mod_cast (mem_reprShell_iff_of_posDef ha hD).mp hv
      have hp_elem : π * star π = (p : QuadRing b) := by
        rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hπ_norm]; simp
      have hπ_dvd_zz : π ∣ z * star z := by
        rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hznorm, pow_succ', mul_assoc, map_mul]
        exact ⟨star π * algebraMap ℤ (QuadRing b) ((p : ℤ) ^ t * (m : ℤ)),
          by simp [← hp_elem, mul_assoc]⟩
      have hpZ0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      by_cases hπz : π ∣ z
      · obtain ⟨z', hz'⟩ := hπz
        have hz'norm : z'.norm = ((p ^ t * m : ℕ) : ℤ) := by
          have hn := congrArg QuadraticAlgebra.norm hz'
          rw [hznorm, map_mul, hπ_norm, pow_succ', mul_assoc] at hn
          exact_mod_cast mul_left_cancel₀ hpZ0 hn.symm
        obtain ⟨i, hit, u, hu, hzeq⟩ := ih (z'.re, z'.im)
          ((mem_reprShell_iff_of_posDef ha hD).mpr (by rwa [hev, heta]))
        rw [heta] at hzeq
        exact ⟨i + 1, Nat.succ_le_succ hit, u, hu,
          by rw [hz', hzeq, Nat.succ_sub_succ_eq_sub, pow_succ']; ring⟩
      · obtain ⟨w₀, hw₀⟩ := (hprime.dvd_or_dvd hπ_dvd_zz).resolve_left hπz
        set z' : QuadRing b := star w₀
        have hz' : z = star π * z' := by simpa [z', star_mul, mul_comm] using congrArg star hw₀
        have hz'norm : z'.norm = ((p ^ t * m : ℕ) : ℤ) := by
          have hn := congrArg QuadraticAlgebra.norm hz'
          rw [hznorm, map_mul, QuadraticAlgebra.norm_star, hπ_norm, pow_succ', mul_assoc] at hn
          exact_mod_cast mul_left_cancel₀ hpZ0 hn.symm
        obtain ⟨i, hit, u, hu, hzeq⟩ := ih (z'.re, z'.im)
          ((mem_reprShell_iff_of_posDef ha hD).mpr (by rwa [hev, heta]))
        have hz'_eq := (heta z').symm.trans hzeq
        exact ⟨i, Nat.le_succ_of_le hit, u, hu,
          by rw [hz', hz'_eq, show t + 1 - i = (t - i) + 1 by omega, pow_succ]; ring⟩
  rw [reprCount_def, reprCount_def, ← card_range (k + 1), ← card_product]; symm
  refine card_bij (fun x _ ↦
    let z : QuadRing b := π ^ x.1 * (star π) ^ (k - x.1) * ⟨x.2.1, x.2.2⟩; (z.re, z.im)) ?_ ?_ ?_
  · rintro ⟨i, u⟩ hiu; obtain ⟨hi, hu⟩ := mem_product.mp hiu
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [mem_reprShell_iff_of_posDef ha hD, hev]; dsimp only
    rw [heta, map_mul, map_mul, map_pow, map_pow, QuadraticAlgebra.norm_star, hπ_norm, ← hev,
      (mem_reprShell_iff_of_posDef ha hD).mp hu, ← pow_add, Nat.add_sub_of_le hik]
    push_cast; rfl
  · rintro ⟨i₁, u₁⟩ h₁ ⟨i₂, u₂⟩ h₂ heq
    obtain ⟨_, hu₁⟩ := mem_product.mp h₁; obtain ⟨_, hu₂⟩ := mem_product.mp h₂
    have hz_eq : π ^ i₁ * ((star π) ^ (k - i₁) * ⟨u₁.1, u₁.2⟩) =
        π ^ i₂ * ((star π) ^ (k - i₂) * ⟨u₂.1, u₂.2⟩) := by
      have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      dsimp only at h1 h2; simpa only [mul_assoc] using QuadraticAlgebra.ext h1 h2
    have hlt_abs {a c : ℕ} (hac : a < c) {v₁ v₂ : ℤ × ℤ} (hv₁ : v₁ ∈ (unitNormForm b).reprShell m)
        (he : π ^ a * ((star π) ^ (k - a) * ⟨v₁.1, v₁.2⟩) =
          π ^ c * ((star π) ^ (k - c) * ⟨v₂.1, v₂.2⟩)) : False := by
      have hsplit : π ^ c = π ^ a * (π * π ^ (c - a - 1)) := by
        calc π ^ c = π ^ (a + (1 + (c - a - 1))) := by congr 1; omega
          _ = π ^ a * (π * π ^ (c - a - 1)) := by rw [pow_add, pow_add, pow_one]
      rw [hsplit, mul_assoc] at he
      exact hnot_dvd_prod (k - a) v₁ hv₁ ⟨π ^ (c - a - 1) * ((star π) ^ (k - c) * ⟨v₂.1, v₂.2⟩),
        by rw [mul_left_cancel₀ (pow_ne_zero a hπ0) he]; ring⟩
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact False.elim (hlt_abs hlt hu₁ hz_eq)
      · rfl
      · exact False.elim (hlt_abs hgt hu₂ hz_eq.symm)
    subst hi_eq
    have hu_eq := mul_left_cancel₀ (pow_ne_zero (k - i₁) hstar_π0)
      (mul_left_cancel₀ (pow_ne_zero i₁ hπ0) hz_eq)
    exact Prod.ext rfl (Prod.ext (congrArg QuadraticAlgebra.re hu_eq)
      (congrArg QuadraticAlgebra.im hu_eq))
  · intro v hv; obtain ⟨i, hik, u, hu, hzeq⟩ := hsurj k v hv
    exact ⟨(i, u), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hik), hu⟩,
      by dsimp only; rw [← hzeq]⟩

private theorem reprCount_unitNormForm_one {b : ℤ} (hb : b = 0 ∨ b = 1) :
    (unitNormForm b).reprCount 1 = orderUnitCount (b ^ 2 - 4) := by
  have ha : 0 < (unitNormForm b).a := by simp
  have hD := unitNormForm_discrim_lt_zero hb
  have hsub : (unitNormForm b).reprShell 1 ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    intro ⟨x, y⟩ hxy
    have hev := (mem_reprShell_iff_of_posDef ha hD).mp hxy
    rw [eval_def] at hev; dsimp only at hev
    have h4 : (2 * x + b * y) ^ 2 + (4 - b ^ 2) * y ^ 2 = 4 := by linear_combination 4 * hev
    have hb3 : 3 ≤ 4 - b ^ 2 := by rcases hb with rfl | rfl <;> norm_num
    have hy2 : y ^ 2 ≤ 1 ^ 2 := by
      have : 3 * y ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * x + b * y)]
      have : y ^ 2 ≤ 1 := by omega
      simpa using this
    have hx2 : x ^ 2 ≤ 1 ^ 2 := by
      have h4' : (2 * y + b * x) ^ 2 + (4 - b ^ 2) * x ^ 2 = 4 := by linear_combination 4 * hev
      have : 3 * x ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * y + b * x)]
      have : x ^ 2 ≤ 1 := by omega
      simpa using this
    rw [mem_product, mem_Icc, mem_Icc]
    exact ⟨abs_le.mp (by simpa using sq_le_sq.mp hx2), abs_le.mp (by simpa using sq_le_sq.mp hy2)⟩
  have heq : (unitNormForm b).reprShell 1 =
      (Icc (-1) 1 ×ˢ Icc (-1) 1).filter
        (fun v ↦ 1 * v.1 ^ 2 + b * v.1 * v.2 + 1 * v.2 ^ 2 = 1) := by
    ext ⟨x, y⟩
    refine ⟨fun h ↦ mem_filter.mpr ⟨hsub h, by
      simpa [eval_def] using (mem_reprShell_iff_of_posDef ha hD).mp h⟩, fun h ↦ ?_⟩
    rw [mem_reprShell_iff_of_posDef ha hD, eval_def]
    exact (mem_filter.mp h).2
  rw [reprCount_def, heq]; rcases hb with rfl | rfl <;> decide

private def kroneckerArith (D : ℤ) (hD1 : D ≠ -1) (hD1' : D ≠ 1) : ArithmeticFunction ℤ where
  toFun n := kroneckerSym D n
  map_zero' := by simp [kroneckerSym_zero_right, hD1, hD1']

private theorem sum_divisors_kroneckerSym_mul {D : ℤ} (hD1 : D ≠ -1) (hD1' : D ≠ 1) {m n : ℕ}
    (hcop : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, kroneckerSym D d) =
      (∑ d ∈ m.divisors, kroneckerSym D d) * (∑ d ∈ n.divisors, kroneckerSym D d) := by
  have hmult : (kroneckerArith D hD1 hD1').IsMultiplicative :=
    ⟨by simp [kroneckerArith], fun {_ _} _ ↦ by
      simp [kroneckerArith, Nat.cast_mul, kroneckerSym_mul_right_of_ne_neg_one hD1]⟩
  let F := kroneckerArith D hD1 hD1' * (ζ : ArithmeticFunction ℤ)
  have hF : F.IsMultiplicative := hmult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hval (x : ℕ) : F x = ∑ d ∈ x.divisors, kroneckerSym D d := by
    rw [show F = _ from rfl, ArithmeticFunction.coe_mul_zeta_apply]; rfl
  simpa only [hval] using hF.map_mul_of_coprime hcop

private theorem reprCount_unitNormForm {b : ℤ} (hb : b = 0 ∨ b = 1) {n : ℕ} (hn : 1 ≤ n) :
    ((unitNormForm b).reprCount n : ℤ) =
      (orderUnitCount (b ^ 2 - 4) : ℤ) * ∑ d ∈ n.divisors, kroneckerSym (b ^ 2 - 4) d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [reprCount_unitNormForm_one hb, Nat.divisors_one, sum_singleton, Nat.cast_one,
        kroneckerSym_one_right, mul_one]
    · set p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
      have hn0 : n ≠ 0 := by omega
      set k := n.factorization p; set m := ordCompl[p] n
      have hdecomp : n = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      have hk : 0 < k := hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
      have hndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hn0
      have hm_lt : m < n := by
        rw [hdecomp]; exact lt_mul_of_one_lt_left hm_pos (Nat.one_lt_pow hk.ne' hp.one_lt)
      have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd_m).pow_left k
      have hD1 : b ^ 2 - 4 ≠ -1 := by rcases hb with rfl | rfl <;> decide
      have hD1' : b ^ 2 - 4 ≠ 1 := by rcases hb with rfl | rfl <;> decide
      have hsum_split : (∑ d ∈ n.divisors, kroneckerSym (b ^ 2 - 4) d) =
          (∑ i ∈ range (k + 1), kroneckerSym (b ^ 2 - 4) p ^ i) *
            ∑ d ∈ m.divisors, kroneckerSym (b ^ 2 - 4) d := by
        rw [hdecomp, sum_divisors_kroneckerSym_mul hD1 hD1' hcop, Nat.sum_divisors_prime_pow hp]
        congr 1; refine sum_congr rfl fun i _ ↦ ?_; rw [Nat.cast_pow, kroneckerSym_pow_right]
      rw [hsum_split]
      rcases kroneckerSym_trichotomy (b ^ 2 - 4) p with hk0 | hk1 | hkm1
      · rw [hdecomp, reprCount_unitNormForm_ramified hb hp hk0 k m, ih m hm_lt hm_pos, hk0]
        have hsum0 : ∑ i ∈ range (k + 1), (0 : ℤ) ^ i = 1 := by
          rw [sum_eq_single 0 (fun i _ hi ↦ zero_pow hi)
            (fun h ↦ absurd (mem_range.mpr (by omega)) h)]; rfl
        rw [hsum0, one_mul]
      · rw [hdecomp, reprCount_unitNormForm_split hb hp hk1 hndvd_m k, Nat.cast_mul,
          ih m hm_lt hm_pos, hk1]
        simp only [one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
      · rw [hdecomp, reprCount_unitNormForm_inert hb hp hkm1 hndvd_m k, ih m hm_lt hm_pos, hkm1]
        ring

/-- **Jacobi's two-square theorem**: for every integer `n ≥ 1`,
`((⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).reprCount n : ℤ) = 4 * ∑ d ∈ n.divisors, kroneckerSym (-4) d`.
-/
theorem reprCount_mk_one_zero_one {n : ℕ} (hn : 1 ≤ n) :
    ((⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).reprCount n : ℤ) =
      4 * ∑ d ∈ n.divisors, kroneckerSym (-4) d := by
  simpa using reprCount_unitNormForm (Or.inl rfl) hn

/-- **Eisenstein's norm formula**: for every integer `n ≥ 1`,
`((⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).reprCount n : ℤ) = 6 * ∑ d ∈ n.divisors, kroneckerSym (-3) d`.
-/
theorem reprCount_mk_one_one_one {n : ℕ} (hn : 1 ≤ n) :
    ((⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).reprCount n : ℤ) =
      6 * ∑ d ∈ n.divisors, kroneckerSym (-3) d := by
  simpa using reprCount_unitNormForm (Or.inr rfl) hn

/-! ### Non-vacuity and sharpness witnesses -/

/-- Split versus inert prime representations for `x² + y²`: `r_{[1, 0, 1]}(5) = 8` whereas
`r_{[1, 0, 1]}(3) = 0`. -/
theorem reprCount_mk_one_zero_one_five_and_three :
    (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).reprCount 5 = 8 ∧
      (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).reprCount 3 = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩; let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h5 := reprCount_mk_one_zero_one (n := 5) (by decide)
  have h3 := reprCount_mk_one_zero_one (n := 3) (by decide)
  rw [Nat.Prime.sum_divisors (by decide), Nat.cast_one, kroneckerSym_one_right,
    kroneckerSym_eq_legendreSym (-4) 5 (by decide),
    (legendreSym.eq_one_iff 5 (by decide)).mpr ⟨1, by decide⟩] at h5
  rw [Nat.Prime.sum_divisors (by decide), Nat.cast_one, kroneckerSym_one_right,
    kroneckerSym_eq_legendreSym (-4) 3 (by decide),
    (legendreSym.eq_neg_one_iff 3).mpr (by decide)] at h3
  omega

/-- Sharpness of the universal prime bound `12`: `x² + x y + y²` represents `7` in `12` ways and
`2` in `0` ways. -/
theorem reprCount_mk_one_one_one_seven_and_two :
    (⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).reprCount 7 = 12 ∧
      (⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).reprCount 2 = 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 := reprCount_mk_one_one_one (n := 7) (by decide)
  have h2 := reprCount_mk_one_one_one (n := 2) (by decide)
  rw [Nat.Prime.sum_divisors (by decide), Nat.cast_one, kroneckerSym_one_right,
    kroneckerSym_eq_legendreSym (-3) 7 (by decide),
    (legendreSym.eq_one_iff 7 (by decide)).mpr ⟨2, by decide⟩] at h7
  rw [Nat.Prime.sum_divisors (by decide), Nat.cast_one, kroneckerSym_one_right, Nat.cast_ofNat,
    kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight] at h2
  norm_num at h2; omega

/-- Sharpness of the imprimitive prime bound `6`: `2 x² + 2 x y + 2 y²` represents `2` in `6` ways
and `3` in `0` ways. -/
theorem reprCount_mk_two_two_two_two_and_three :
    (⟨2, 2, 2⟩ : BinaryQuadraticForm ℤ).reprCount 2 = 6 ∧
      (⟨2, 2, 2⟩ : BinaryQuadraticForm ℤ).reprCount 3 = 0 := by
  have ha : 0 < (⟨2, 2, 2⟩ : BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨2, 2, 2⟩ : BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [discrim_def, _root_.discrim]
  have hc : (⟨2, 2, 2⟩ : BinaryQuadraticForm ℤ).content = 2 := by rw [content_def]; decide
  refine ⟨?_, reprCount_prime_eq_zero_of_not_isPrimitive ha hD
    (by rw [isPrimitive_iff, hc]; decide) Nat.prime_three (by omega)⟩
  have hshell : (⟨2, 2, 2⟩ : BinaryQuadraticForm ℤ).reprShell 2 = (unitNormForm 1).reprShell 1 := by
    ext ⟨x, y⟩
    rw [mem_reprShell_iff_of_posDef ha hD,
      mem_reprShell_iff_of_posDef (by simp) (unitNormForm_discrim_lt_zero (Or.inr rfl)),
      eval_def, eval_def]
    dsimp only; push_cast; constructor <;> intro h <;> linarith
  rw [reprCount_def, hshell, ← reprCount_def, reprCount_unitNormForm_one (Or.inr rfl)]; rfl

/-- Non-vacuity and non-tautology witness for `equivModRootFinset`: at `f = ⟨1, 0, 1⟩`, `2` lies in
`f.equivModRootFinset 5`, `0` does not, and `f.equivModRootFinset 3 = ∅`. -/
theorem equivModRootFinset_mk_one_zero_one_five_and_three :
    2 ∈ (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).equivModRootFinset 5 ∧
      0 ∉ (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).equivModRootFinset 5 ∧
      (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).equivModRootFinset 3 = ∅ := by
  have hD : (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).discrim = -4 := by
    norm_num [discrim_def, _root_.discrim]
  have hprim : (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).IsPrimitive :=
    isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)
  have h5 := reprCount_mk_one_zero_one_five_and_three.1
  have h3 := reprCount_mk_one_zero_one_five_and_three.2
  rw [reprCount_prime_of_isPrimitive (by decide) (by omega) hprim (by decide), hD,
    orderUnitCount_neg_four] at h5
  rw [reprCount_prime_of_isPrimitive (by decide) (by omega) hprim (by decide), hD,
    orderUnitCount_neg_four] at h3
  have hmod5 : modRootFinset (-4) 5 = {2, 3} := by rw [modRootFinset_def]; decide
  have hsub5 : (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).equivModRootFinset 5 ⊆ {2, 3} := by
    rw [← hmod5, ← hD]; exact equivModRootFinset_subset_modRootFinset _ 5
  have hc2 : #({2, 3} : Finset ℕ) = 2 := by decide
  have heq5 : (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).equivModRootFinset 5 = {2, 3} :=
    eq_of_subset_of_card_le hsub5 (by omega)
  exact ⟨by simp [heq5], by simp [heq5], card_eq_zero.mp (by omega)⟩

end TauCeti.BinaryQuadraticForm
