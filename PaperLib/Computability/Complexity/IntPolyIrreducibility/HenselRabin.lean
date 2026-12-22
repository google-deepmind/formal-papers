module

public import PaperLib.Computability.Complexity.IntPolyIrreducibility.Cert
public import PaperLib.Computability.Complexity.IntPolyIrreducibility.Soundness
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

/-!
# Primitivity, Good-Prime, Rabin, and Hensel Witnesses for Integer Polynomials

Constructs the non-lattice components of the NP irreducibility certificate verified by
`PaperLib.Computability.IntPolyIrred.checkIrredCert`:
1. A bounded Bézout primitivity witness `u` with `dotProd u cs = 1`.
2. A small prime `p` not dividing `P.leadingCoeff * resultant P P'`, via Chebyshev's lower bound
   `Nat.two_pow_le_lcmUpto` and a Leibniz determinant bound on the Sylvester matrix.
3. An irreducible monic factor `hBar ∣ P mod p` with a Rabin repeated-squaring irreducibility
   certificate `rabin` whose entries lie in `[0, p)`.
4. Linear Hensel lifts `(h_k, q_k, r_k, s, t, w)` modulo `p^k` with explicit coefficient bounds.

## References

- D. G. Cantor, *Irreducible polynomials with integral coefficients have succinct certificates*,
  Journal of Algorithms 2 (1981), no. 4, 385–392, `doi:10.1016/0196-6774(81)90036-5`.
- M. O. Rabin, *Probabilistic algorithms in finite fields*, SIAM J. Comput. 9 (1980), no. 2,
  273–280, `doi:10.1137/0209024`.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139856065`.
-/

public section

namespace PaperLib.Computability.IntPolyIrred

open Polynomial

/-! ### Bounded Bézout Primitivity Witness -/

private lemma exists_bezout_bounded (a b : ℤ) :
    ∃ x y : ℤ, x * a + y * b = (Int.gcd a b : ℤ) ∧
      x.natAbs ≤ max b.natAbs 1 ∧ y.natAbs ≤ max a.natAbs 1 := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, if 0 ≤ b then 1 else -1, ?_, by simp, by split_ifs <;> simp⟩
    simp only [zero_mul, zero_add, Int.gcd_zero_left]
    split_ifs with hb
    · rw [one_mul, Int.natAbs_of_nonneg hb]
    · rw [neg_one_mul]; omega
  by_cases hb : b = 0
  · subst hb
    refine ⟨if 0 ≤ a then 1 else -1, 0, ?_, by split_ifs <;> simp, by simp⟩
    simp only [mul_zero, add_zero, Int.gcd_zero_right]
    split_ifs with ha0
    · rw [one_mul, Int.natAbs_of_nonneg ha0]
    · rw [neg_one_mul]; omega
  set g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  have hg_dvd_a : (g : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_b : (g : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_le_a : g ≤ a.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr hg_dvd_a)
  have hg_le_b : g ≤ b.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr hg_dvd_b)
  set a' : ℤ := a / (g : ℤ)
  set b' : ℤ := b / (g : ℤ)
  have ha'_mul : a' * (g : ℤ) = a := Int.ediv_mul_cancel hg_dvd_a
  have hb'_mul : b' * (g : ℤ) = b := Int.ediv_mul_cancel hg_dvd_b
  have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (by rw [← hb'_mul, h0, zero_mul])
  have hb'_abs_pos : 0 < b'.natAbs := Int.natAbs_pos.mpr hb'_ne
  have hb'_abs_le : b'.natAbs ≤ b.natAbs := by
    have : b'.natAbs * g = b.natAbs := by
      have := congrArg Int.natAbs hb'_mul
      simpa [Int.natAbs_mul] using this
    nlinarith
  let x0 : ℤ := Int.gcdA a b
  let y0 : ℤ := Int.gcdB a b
  have hbez0 : x0 * a + y0 * b = (g : ℤ) := by
    have := Int.gcd_eq_gcd_ab a b
    linarith
  let x : ℤ := x0 % (b'.natAbs : ℤ)
  let q : ℤ := x0 / (b'.natAbs : ℤ)
  have hx_nonneg : 0 ≤ x := Int.emod_nonneg x0 (by omega)
  have hx_lt : x < (b'.natAbs : ℤ) := Int.emod_lt_of_pos x0 (by omega)
  have hx0_eq : x0 = q * (b'.natAbs : ℤ) + x := by
    have hmul : (b'.natAbs : ℤ) * q + x = x0 := Int.mul_ediv_add_emod x0 (b'.natAbs : ℤ)
    linarith [mul_comm q (b'.natAbs : ℤ)]
  let sgn : ℤ := if 0 ≤ b' then 1 else -1
  have hsgn_mul : sgn * b' = (b'.natAbs : ℤ) := by
    simp only [sgn]
    split_ifs with h0
    · rw [one_mul, Int.natAbs_of_nonneg h0]
    · rw [neg_one_mul]; omega
  let y : ℤ := y0 + q * sgn * a'
  have hbez : x * a + y * b = (g : ℤ) := by
    have hcross : q * (b'.natAbs : ℤ) * a = q * sgn * a' * b := by
      calc q * (b'.natAbs : ℤ) * a = q * (sgn * b') * (a' * (g : ℤ)) := by
            rw [hsgn_mul, ha'_mul]
        _ = q * sgn * a' * (b' * (g : ℤ)) := by ring
        _ = q * sgn * a' * b := by rw [hb'_mul]
    calc x * a + y * b = (x0 - q * (b'.natAbs : ℤ)) * a + (y0 + q * sgn * a') * b := by
          rw [show x = x0 - q * (b'.natAbs : ℤ) by linarith]
      _ = x0 * a + y0 * b + (q * sgn * a' * b - q * (b'.natAbs : ℤ) * a) := by ring
      _ = (g : ℤ) := by rw [hbez0, hcross, sub_self, add_zero]
  have hx_abs : x.natAbs ≤ max b.natAbs 1 := by omega
  have hy_abs : y.natAbs ≤ max a.natAbs 1 := by
    have hyb : y * b = (g : ℤ) - x * a := by linarith
    have h1 : (y.natAbs : ℤ) * (b.natAbs : ℤ) ≤ (g : ℤ) + x * (a.natAbs : ℤ) := by
      have hl : (y.natAbs : ℤ) * (b.natAbs : ℤ) = |(y * b)| := by
        rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      rw [hl, hyb]
      calc |(g : ℤ) - x * a| ≤ |(g : ℤ)| + |x * a| := abs_sub _ _
        _ = (g : ℤ) + x * (a.natAbs : ℤ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg g), abs_mul, abs_of_nonneg hx_nonneg,
              ← Int.natCast_natAbs]
    have h2 : (g : ℤ) + x * (a.natAbs : ℤ) ≤ (b.natAbs : ℤ) * (a.natAbs : ℤ) := by
      have hxl : x ≤ (b.natAbs : ℤ) - 1 := by omega
      have hga : (g : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast hg_le_a
      nlinarith [Nat.cast_nonneg (α := ℤ) a.natAbs]
    have hb_pos : (0 : ℤ) < (b.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hb
    have hya : (y.natAbs : ℤ) ≤ (a.natAbs : ℤ) := by nlinarith
    omega
  exact ⟨x, y, hbez, hx_abs, hy_abs⟩

private def listNatGcd : List ℤ → ℕ
  | [] => 0
  | c :: t => Nat.gcd c.natAbs (listNatGcd t)

private lemma listNatGcd_dvd_mem {l : List ℤ} {c : ℤ} (hc : c ∈ l) :
    (listNatGcd l : ℤ) ∣ c := by
  induction l with
  | nil => simp at hc
  | cons a t ih =>
    simp only [listNatGcd]
    rcases List.mem_cons.mp hc with rfl | ht
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) (ih ht)

private lemma listNatGcd_le_of_bound {l : List ℤ} {M : ℕ} (hM : ∀ c ∈ l, c.natAbs ≤ M) :
    listNatGcd l ≤ M := by
  induction l with
  | nil => simp [listNatGcd]
  | cons a t ih =>
    simp only [listNatGcd]
    by_cases ha : a = 0
    · simp only [ha, Int.natAbs_zero, Nat.gcd_zero_left]
      exact ih fun c hc ↦ hM c (List.mem_cons_of_mem _ hc)
    · exact (Nat.gcd_le_left _ (Int.natAbs_pos.mpr ha)).trans (hM a (List.mem_cons_self ..))

private lemma exists_dotProd_eq_listNatGcd (l : List ℤ) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : ∀ c ∈ l, c.natAbs ≤ M) :
    ∃ u : List ℤ, u.length = l.length ∧ dotProd u l = (listNatGcd l : ℤ) ∧
      ∀ z ∈ u, z.natAbs ≤ M ^ l.length := by
  induction l with
  | nil => exact ⟨[], rfl, by rw [dotProd_def]; simp [listNatGcd], by simp⟩
  | cons c t ih =>
    have hcM : c.natAbs ≤ M := hM c (List.mem_cons_self ..)
    have htM : ∀ z ∈ t, z.natAbs ≤ M := fun z hz ↦ hM z (List.mem_cons_of_mem _ hz)
    obtain ⟨u', hu'len, hu'dot, hu'bound⟩ := ih htM
    have hgM : listNatGcd t ≤ M := listNatGcd_le_of_bound htM
    obtain ⟨x, y, hxy, hx_le, hy_le⟩ := exists_bezout_bounded c (listNatGcd t : ℤ)
    refine ⟨x :: u'.map (y * ·), by simp [hu'len], ?_, ?_⟩
    · rw [dotProd_eq_sum, List.length_cons, List.length_map, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have htail : ∑ k ∈ Finset.range u'.length,
          (u'.map (y * ·)).getD k 0 * t.getD k 0 = y * dotProd u' t := by
        rw [dotProd_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k < u'.length := Finset.mem_range.mp hk
        have h1 : (u'.map (y * ·)).getD k 0 = y * u'.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hkl, Option.map_some, Option.getD_some, Option.getD_some]
        rw [h1]
        ring
      rw [htail, hu'dot, add_comm]
      simpa [listNatGcd, Int.gcd] using hxy
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · have hxM : z.natAbs ≤ M := by
          rw [Int.natAbs_natCast] at hx_le
          omega
        calc z.natAbs ≤ M := hxM
          _ = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ (t.length + 1) := Nat.pow_le_pow_right hM1 (by omega)
      · rcases List.mem_map.mp hz' with ⟨w, hw, rfl⟩
        have hyM : y.natAbs ≤ M := by omega
        rw [Int.natAbs_mul, List.length_cons, pow_succ']
        exact Nat.mul_le_mul hyM (hu'bound w hw)

/-- Construct a bounded Bézout primitivity witness `u` for a primitive polynomial
`ofCoeffList cs`. -/
theorem exists_primitivity_bezout {cs : List ℤ}
    (hprim : Polynomial.IsPrimitive (ofCoeffList cs)) :
    ∃ u : List ℤ, u.length = cs.length ∧ dotProd u cs = 1 ∧
      ∀ z ∈ u, z.natAbs ≤ (heightBound cs).toNat ^ cs.length := by
  set M := (heightBound cs).toNat
  have hM_ge : ∀ c ∈ cs, c.natAbs ≤ M := fun c hc ↦ by
    have h1 : (c.natAbs : ℤ) ≤ (cs.map fun z ↦ (z.natAbs : ℤ)).sum := by
      have hmem : (c.natAbs : ℤ) ∈ cs.map fun z ↦ (z.natAbs : ℤ) :=
        List.mem_map.mpr ⟨c, hc, rfl⟩
      exact List.single_le_sum (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩; exact Nat.cast_nonneg _) _ hmem
    have : heightBound cs = (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1 := rfl
    omega
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ (cs.map fun z ↦ (z.natAbs : ℤ)).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩; exact Nat.cast_nonneg _
    have : heightBound cs = (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1 := rfl
    omega
  obtain ⟨u, hulen, hudot, hubound⟩ := exists_dotProd_eq_listNatGcd cs M hM1 hM_ge
  have hg_dvd : C (listNatGcd cs : ℤ) ∣ ofCoeffList cs := by
    refine ⟨ofCoeffList (cs.map fun z ↦ z / (listNatGcd cs : ℤ)), ?_⟩
    ext i
    rw [coeff_C_mul, coeff_ofCoeffList, coeff_ofCoeffList]
    by_cases hi : i < cs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
      exact (Int.mul_ediv_cancel' (listNatGcd_dvd_mem (List.getElem_mem hi))).symm
    · have hle : cs.length ≤ i := Nat.le_of_not_lt hi
      simp [List.getD_eq_getElem?_getD, hle]
  have hunit : IsUnit (listNatGcd cs : ℤ) :=
    Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim _ hg_dvd
  have hg1 : listNatGcd cs = 1 := by
    have := Int.isUnit_iff.mp hunit
    omega
  rw [hg1, Nat.cast_one] at hudot
  exact ⟨u, hulen, hudot, hubound⟩

/-! ### Chebyshev Small Good-Prime Existence -/

private lemma sq_lt_two_pow {K : ℕ} (hK : 5 ≤ K) : K ^ 2 < 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : 2 * k + 1 < k ^ 2 := by nlinarith
    omega

private lemma two_pow_le_primorial_sq {K : ℕ} (hK : 7 ≤ K) :
    2 ^ K ≤ primorial (K ^ 2) := by
  have hlcm : 2 ^ (K ^ 2) ≤ Nat.lcmUpto (K ^ 2) := Chebyshev.two_pow_le_lcmUpto (by nlinarith)
  have hlog : Nat.log 2 (K ^ 2) ≤ K :=
    ((Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr (sq_lt_two_pow (by omega))).le
  have hlcm_le : Nat.lcmUpto (K ^ 2) ≤ (primorial (K ^ 2)) ^ K := by
    rw [Nat.lcmUpto_eq_prod_pow_log, primorial, ← Nat.primesLE_eq_filter_range, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    exact Nat.pow_le_pow_right hpp.pos
      ((Nat.log_anti_left (by decide : 1 < 2) hpp.two_le).trans hlog)
  have hpow : (2 ^ K) ^ K ≤ (primorial (K ^ 2)) ^ K := by
    rw [← pow_mul, ← sq]; exact hlcm.trans hlcm_le
  exact (Nat.pow_le_pow_iff_left (by omega : K ≠ 0)).mp hpow

private lemma exists_prime_not_dvd_of_lt_two_pow {N K : ℕ} (hN : 0 < N) (hK : 7 ≤ K)
    (hlt : N < 2 ^ K) : ∃ p : ℕ, Nat.Prime p ∧ p ≤ K ^ 2 ∧ ¬ (p ∣ N) := by
  by_contra hall; push Not at hall
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ N) → (∏ p ∈ s, p) ∣ N := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs; rw [Finset.prod_insert ha]
      have ha' := hs a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes ha'.1 (hs p (Finset.mem_insert_of_mem hp)).1).mpr
          (fun heq ↦ ha (heq ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
  have hdvd : primorial (K ^ 2) ∣ N := hprod_dvd _ fun p hp ↦ by
    have hmem := Finset.mem_filter.mp hp
    exact ⟨hmem.2, hall p hmem.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1))⟩
  have hle := Nat.le_of_dvd hN hdvd
  have hge := two_pow_le_primorial_sq hK
  omega

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma natAbs_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (K : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ K) :
    M.det.natAbs ≤ n.factorial * K ^ n := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs :=
        natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), K ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul, natAbs_prod]
        have hle : ∏ i : Fin n, (M (σ i) i).natAbs ≤ K ^ n := by
          calc ∏ i : Fin n, (M (σ i) i).natAbs ≤ ∏ _i : Fin n, K :=
                Finset.prod_le_prod fun i _ ↦ hM (σ i) i
            _ = K ^ n := by simp
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simpa [hs] using hle
    _ = n.factorial * K ^ n := by simp [Fintype.card_perm]

/-- Check that `checkPrime p = true` for every prime `p`. -/
lemma checkPrime_of_natPrime {p : ℕ} (hp : Nat.Prime p) : checkPrime p = true := by
  rw [checkPrime_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  refine ⟨hp.two_le, fun q hq ↦ ?_⟩
  by_cases hq2 : q < 2
  · exact Or.inl hq2
  · right
    intro hmod
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

/-- Existence of a small good prime `p ≤ (9 * B^2 + 7)^2` not dividing `P.leadingCoeff` and such
that `P mod p` is squarefree of degree `d`. -/
theorem exists_good_prime {cs : List ℤ} (h2 : 2 ≤ cs.length) (hlast : cs.getLastD 0 ≠ 0)
    (hIrr : Irreducible (ofCoeffList cs)) :
    let B := (_root_.Computability.encodeBinaryIntList cs).length
    let P := ofCoeffList cs
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ (9 * B ^ 2 + 7) ^ 2 ∧
      ¬ ((p : ℤ) ∣ P.leadingCoeff) ∧
      Squarefree (P.map (Int.castRingHom (ZMod p))) ∧
      (P.map (Int.castRingHom (ZMod p))).natDegree = P.natDegree := by
  intro B P
  set d := cs.length - 1
  have hlast' : cs.getD d 0 ≠ 0 := by rwa [← getLastD_eq_getD_sub_one]
  have hP_deg_ne := natDegree_ofCoeffList_eq_of_getD_ne_zero hlast'
  have hP_deg : P.natDegree = d := hP_deg_ne.1
  have hP_ne : P ≠ 0 := hP_deg_ne.2
  have hP_prim : P.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨Q, hQ⟩
    rcases hIrr.isUnit_or_isUnit hQ with hu | hu
    · exact isUnit_C.mp hu
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hle : P.natDegree ≤ (C r).natDegree + Q.natDegree := by
        rw [hQ]; exact Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, hq0, hP_deg] at hle
      omega
  set PQ : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPQ_irr : Irreducible PQ :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hIrr
  have hPQ_sep : PQ.Separable := hPQ_irr.separable
  have hPQ_deg : PQ.natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _) P, hP_deg]
  have hPQ_deriv_deg : PQ.derivative.natDegree = d - 1 := by
    rw [natDegree_derivative, hPQ_deg]
  set R : ℤ := Polynomial.resultant P P.derivative d (d - 1)
  have hR_ne : R ≠ 0 := by
    intro h0
    have hmap : Polynomial.resultant PQ PQ.derivative d (d - 1) = 0 := by
      have h1 := Polynomial.resultant_map_map P P.derivative d (d - 1) (Int.castRingHom ℚ)
      rw [← Polynomial.derivative_map] at h1
      rw [h1]
      change (Int.castRingHom ℚ) R = 0
      rw [h0, map_zero]
    rw [← hPQ_deriv_deg, ← hPQ_deg] at hmap
    exact Polynomial.resultant_ne_zero PQ PQ.derivative hPQ_sep hmap
  set N : ℕ := (P.leadingCoeff * R).natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr (mul_ne_zero (leadingCoeff_ne_zero.mpr hP_ne) hR_ne)
  have hB_ge : cs.length + (cs.map fun z ↦ z.natAbs.size + 1).sum ≤ B :=
    length_and_bits_le_encodeBinaryIntList cs
  have hd_lt_B : d < B := by omega
  have hB2 : 2 ≤ B := by omega
  have hcoeff_lt : ∀ i, (P.coeff i).natAbs < 2 ^ B := fun i ↦ by
    rw [coeff_ofCoeffList]
    by_cases hi : i < cs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hmem : cs[i].natAbs.size + 1 ∈ cs.map fun z ↦ z.natAbs.size + 1 :=
        List.mem_map.mpr ⟨cs[i], List.getElem_mem hi, rfl⟩
      have hsz : cs[i].natAbs.size + 1 ≤ B :=
        (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem).trans (by omega)
      calc cs[i].natAbs < 2 ^ cs[i].natAbs.size := Nat.size_le.mp le_rfl
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
        Option.getD_none]
      positivity
  have h2B_le : 2 * B ≤ 2 ^ B := by
    have haux : ∀ n, 2 ≤ n → 2 * n ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ b _ ih =>
        have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
        omega
    exact haux B hB2
  have hR_abs : R.natAbs ≤ (d + (d - 1)).factorial * (d * 2 ^ B) ^ (d + (d - 1)) := by
    refine natAbs_det_le (Polynomial.sylvester P P.derivative d (d - 1)) (d * 2 ^ B) fun i j ↦ ?_
    unfold Polynomial.sylvester
    simp only [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs with h1
      · rw [coeff_derivative, Int.natAbs_mul, ← Nat.cast_succ, Int.natAbs_natCast, mul_comm]
        by_cases hle : i.val - j₁.val + 1 ≤ d
        · exact Nat.mul_le_mul hle (hcoeff_lt _).le
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.natAbs_zero, mul_zero]
          exact Nat.zero_le _
      · simp
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs with h1
      · exact (hcoeff_lt _).le.trans (Nat.le_mul_of_pos_left _ (by omega))
      · simp
  have hN_lt : N < 2 ^ (9 * B ^ 2 + 7) := by
    set m := d + (d - 1)
    have hm_le : m ≤ 2 * B := by omega
    have hfac : m.factorial ≤ (2 ^ B) ^ (2 * B) := by
      calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
        _ ≤ (2 * B) ^ (2 * B) := Nat.pow_le_pow_left hm_le _ |>.trans
            (Nat.pow_le_pow_right (by omega) hm_le)
        _ ≤ (2 ^ B) ^ (2 * B) := Nat.pow_le_pow_left h2B_le _
    have hbase : d * 2 ^ B ≤ 2 ^ (2 * B) := by
      calc d * 2 ^ B ≤ (2 ^ B) * 2 ^ B :=
            Nat.mul_le_mul_right _ (hd_lt_B.le.trans (by omega : B ≤ 2 ^ B))
        _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
    have hpow : (d * 2 ^ B) ^ m ≤ 2 ^ (4 * B ^ 2) := by
      calc (d * 2 ^ B) ^ m ≤ (2 ^ (2 * B)) ^ (2 * B) :=
            (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hm_le)
        _ = 2 ^ (4 * B ^ 2) := by rw [← pow_mul]; congr 1; ring
    have hfac2 : m.factorial ≤ 2 ^ (2 * B ^ 2) :=
      hfac.trans (by rw [← pow_mul]; exact le_of_eq (congrArg (2 ^ ·) (by ring)))
    have hlc_lt : P.leadingCoeff.natAbs < 2 ^ B := hcoeff_lt P.natDegree
    have hR_le : R.natAbs ≤ 2 ^ (6 * B ^ 2) := by
      calc R.natAbs ≤ m.factorial * (d * 2 ^ B) ^ m := hR_abs
        _ ≤ 2 ^ (2 * B ^ 2) * 2 ^ (4 * B ^ 2) := Nat.mul_le_mul hfac2 hpow
        _ = 2 ^ (6 * B ^ 2) := by rw [← pow_add]; congr 1; ring
    have hN_le : N < 2 ^ (B + 6 * B ^ 2) := by
      rw [pow_add]
      simp only [N, Int.natAbs_mul]
      calc P.leadingCoeff.natAbs * R.natAbs
          ≤ P.leadingCoeff.natAbs * 2 ^ (6 * B ^ 2) := Nat.mul_le_mul_left _ hR_le
        _ < 2 ^ B * 2 ^ (6 * B ^ 2) := Nat.mul_lt_mul_of_pos_right hlc_lt (by positivity)
    exact hN_le.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
  obtain ⟨p, hp, hp_le, hp_ndvd⟩ := exists_prime_not_dvd_of_lt_two_pow hN_pos (by omega) hN_lt
  have hlc_ndvd : ¬ ((p : ℤ) ∣ P.leadingCoeff) := fun hd ↦ hp_ndvd <| by
    have : p ∣ P.leadingCoeff.natAbs := Int.natCast_dvd.mp hd
    exact dvd_trans this (by simp [N, Int.natAbs_mul])
  have hR_ndvd : ¬ ((p : ℤ) ∣ R) := fun hd ↦ hp_ndvd <| by
    have : p ∣ R.natAbs := Int.natCast_dvd.mp hd
    exact dvd_trans this (by simp [N, Int.natAbs_mul])
  let _ : Fact p.Prime := ⟨hp⟩
  set φ := Int.castRingHom (ZMod p)
  have hlc_bar : φ P.leadingCoeff ≠ 0 := fun h0 ↦
    hlc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hdeg_bar : (P.map φ).natDegree = d := by
    rw [natDegree_map_of_leadingCoeff_ne_zero φ hlc_bar, hP_deg]
  have hR_bar_ne : Polynomial.resultant (P.map φ) (P.map φ).derivative d (d - 1) ≠ 0 := by
    have h1 := Polynomial.resultant_map_map P P.derivative d (d - 1) φ
    rw [← Polynomial.derivative_map] at h1
    rw [h1]
    intro h0
    exact hR_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hR_exact_ne : Polynomial.resultant (P.map φ) (P.map φ).derivative ≠ 0 := by
    have hdd : (P.map φ).derivative.natDegree ≤ d - 1 := by
      have := natDegree_derivative_le (P.map φ)
      omega
    have hadd := Polynomial.resultant_add_right_deg (P.map φ) (P.map φ).derivative
      d (P.map φ).derivative.natDegree ((d - 1) - (P.map φ).derivative.natDegree) le_rfl
    rw [Nat.add_sub_of_le hdd] at hadd
    intro h0
    apply hR_bar_ne
    rw [hadd, ← hdeg_bar, h0, mul_zero]
  have hcop : IsCoprime (P.map φ) (P.map φ).derivative := by
    by_contra hnc
    exact hR_exact_ne (Polynomial.resultant_eq_zero_iff.mpr
      ⟨Or.inl (ne_zero_of_natDegree_gt (by rw [hdeg_bar]; omega : 0 < (P.map φ).natDegree)), hnc⟩)
  exact ⟨p, hp, hp_le, hlc_ndvd, Polynomial.Separable.squarefree hcop, by rw [hdeg_bar, hP_deg]⟩

/-! ### Lifting Polynomials from `(ZMod p)[X]` to `ℤ[X]` -/

/-- Canonical lift of a polynomial `g : (ZMod p)[X]` of degree `< n` to a length-`n` list of
integers in `[0, p)`. -/
def liftPoly (p n : ℕ) (g : (ZMod p)[X]) : List ℤ :=
  (List.range n).map fun i ↦ ((g.coeff i).val : ℤ)

lemma length_liftPoly (p n : ℕ) (g : (ZMod p)[X]) : (liftPoly p n g).length = n := by
  simp [liftPoly]

lemma liftPoly_mem_bounds {p n : ℕ} [NeZero p] (g : (ZMod p)[X]) {z : ℤ}
    (hz : z ∈ liftPoly p n g) : 0 ≤ z ∧ z < (p : ℤ) := by
  rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
  exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _)⟩

lemma map_ofCoeffList_liftPoly {p n : ℕ} [NeZero p] {g : (ZMod p)[X]}
    (hg : ∀ i ≥ n, g.coeff i = 0) :
    (ofCoeffList (liftPoly p n g)).map (Int.castRingHom (ZMod p)) = g := by
  ext i
  rw [coeff_map, coeff_ofCoeffList]
  simp only [Int.coe_castRingHom]
  unfold liftPoly
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [hi]), List.getElem_range, Option.map_some,
      Option.getD_some, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Int.cast_zero, hg i (Nat.le_of_not_lt hi)]

/-! ### Rabin Witness Construction -/

private lemma exists_bezout_deg_lt {p : ℕ} [Fact p.Prime] {h g : (ZMod p)[X]}
    (hmon : h.Monic) (hl : 1 ≤ h.natDegree) (hcop : IsCoprime h g)
    (hg : ∀ i ≥ h.natDegree, g.coeff i = 0) :
    ∃ a b : (ZMod p)[X], a * h + b * g = 1 ∧
      (∀ i ≥ h.natDegree, a.coeff i = 0) ∧ (∀ i ≥ h.natDegree, b.coeff i = 0) := by
  rcases hcop with ⟨a0, b0, hab0⟩
  set b := b0 %ₘ h
  set u := b0 /ₘ h
  set a := a0 + u * g
  have hab : a * h + b * g = 1 := by
    have hdiv : b + h * u = b0 := modByMonic_add_div b0 h
    calc a * h + b * g = a0 * h + (b + h * u) * g := by simp only [a]; ring
      _ = a0 * h + b0 * g := by rw [hdiv]
      _ = 1 := hab0
  have hb_lt : b ≠ 0 → b.natDegree < h.natDegree := fun hb0 ↦
    Polynomial.natDegree_lt_natDegree hb0 (degree_modByMonic_lt b0 hmon)
  have hb_deg : ∀ i ≥ h.natDegree, b.coeff i = 0 := fun i hi ↦ by
    by_cases hb0 : b = 0
    · simp [hb0]
    · exact coeff_eq_zero_of_natDegree_lt ((hb_lt hb0).trans_le hi)
  have ha_deg : ∀ i ≥ h.natDegree, a.coeff i = 0 := fun i hi ↦ by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hdeg_ah : (a * h).natDegree = a.natDegree + h.natDegree := by
        rw [mul_comm, hmon.natDegree_mul' ha0, add_comm]
      have hah_eq : a * h = 1 - b * g := eq_sub_of_add_eq hab
      have hdeg_g : g = 0 ∨ g.natDegree < h.natDegree := by
        by_cases hg0 : g = 0
        · exact Or.inl hg0
        · right; by_contra hge
          exact leadingCoeff_ne_zero.mpr hg0 (hg g.natDegree (by omega))
      have hdeg_bg : (b * g).natDegree < 2 * h.natDegree := by
        by_cases hb0 : b = 0
        · simp [hb0]; omega
        · rcases hdeg_g with rfl | hgl
          · simp; omega
          · exact natDegree_mul_le.trans_lt (by have := hb_lt hb0; omega)
      have hdeg_1bg : (1 - b * g).natDegree < 2 * h.natDegree := by
        refine (natDegree_sub_le 1 (b * g)).trans_lt ?_
        rw [natDegree_one]; omega
      rw [← hah_eq, hdeg_ah] at hdeg_1bg
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨a, b, hab, ha_deg, hb_deg⟩

private noncomputable def buildPowSeq (p : ℕ) [Fact p.Prime] (hBar : (ZMod p)[X]) :
    ℕ → (ZMod p)[X] → (ZMod p)[X] →
      List (List ℤ × List ℤ) × List (List ℤ × List ℤ)
  | 0, _, c => ([], [(liftPoly p hBar.natDegree c, [])])
  | n + 1, s, c =>
    let l := hBar.natDegree
    let j := p.bits.length - (n + 1)
    let sq := s * s
    let sNext := sq %ₘ hBar
    let u := sq /ₘ hBar
    let rhs := if p.bits.getD j false then c * s else c
    let cNext := rhs %ₘ hBar
    let v := rhs /ₘ hBar
    let tail := buildPowSeq p hBar n sNext cNext
    ((liftPoly p l s, liftPoly p l u) :: tail.1, (liftPoly p l c, liftPoly p l v) :: tail.2)

private lemma buildPowSeq_spec (p : ℕ) [Fact p.Prime] {hBar : (ZMod p)[X]}
    (hmon : hBar.Monic) (hl : 1 ≤ hBar.natDegree) :
    ∀ (n : ℕ), n ≤ p.bits.length → ∀ (s c : (ZMod p)[X]),
      (∀ i ≥ hBar.natDegree, s.coeff i = 0) →
      (∀ i ≥ hBar.natDegree, c.coeff i = 0) →
      let res := buildPowSeq p hBar n s c
      let φ := Int.castRingHom (ZMod p)
      res.1.length = n ∧
      res.2.length = n + 1 ∧
      (∀ pair ∈ res.1, pair.1.length = hBar.natDegree ∧ pair.2.length = hBar.natDegree ∧
        (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
        (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
      (∀ pair ∈ res.2, pair.1.length = hBar.natDegree ∧ pair.2.length ≤ hBar.natDegree ∧
        (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
        (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
      (n ≠ 0 → (ofCoeffList (res.1.getD 0 ([], [])).1).map φ = s) ∧
      (ofCoeffList (res.2.getD 0 ([], [])).1).map φ = c ∧
      (∀ j < n,
        (j + 1 < n →
          (ofCoeffList (res.1.getD j ([], [])).1).map φ *
            (ofCoeffList (res.1.getD j ([], [])).1).map φ =
          (ofCoeffList (res.1.getD (j + 1) ([], [])).1).map φ +
            (ofCoeffList (res.1.getD j ([], [])).2).map φ * hBar) ∧
        (if p.bits.getD (p.bits.length - n + j) false then
          (ofCoeffList (res.2.getD j ([], [])).1).map φ *
            (ofCoeffList (res.1.getD j ([], [])).1).map φ
        else (ofCoeffList (res.2.getD j ([], [])).1).map φ) =
          (ofCoeffList (res.2.getD (j + 1) ([], [])).1).map φ +
            (ofCoeffList (res.2.getD j ([], [])).2).map φ * hBar) ∧
      (∀ i ≥ hBar.natDegree,
        ((ofCoeffList (res.2.getD n ([], [])).1).map φ).coeff i = 0) := by
  intro n
  induction n with
  | zero =>
    intro _ s c _ hc
    refine ⟨rfl, rfl, by simp [buildPowSeq], ?_, by simp, ?_, by simp, ?_⟩
    · intro pair hp; simp only [buildPowSeq, List.mem_singleton] at hp; subst hp
      exact ⟨length_liftPoly _ _ _, by simp, fun z hz ↦ liftPoly_mem_bounds _ hz, by simp⟩
    · exact map_ofCoeffList_liftPoly hc
    · rw [show (buildPowSeq p hBar 0 s c).2.getD 0 ([], []) = (liftPoly p hBar.natDegree c, [])
        from rfl, map_ofCoeffList_liftPoly hc]
      exact hc
  | succ n ih =>
    intro hn s c hs hc
    set l := hBar.natDegree; set j0 := p.bits.length - (n + 1)
    set sq := s * s; set sNext := sq %ₘ hBar; set u := sq /ₘ hBar
    set rhs := if p.bits.getD j0 false then c * s else c
    set cNext := rhs %ₘ hBar; set v := rhs /ₘ hBar
    have hdeg_mod : ∀ f : (ZMod p)[X], ∀ i ≥ l, (f %ₘ hBar).coeff i = 0 := fun f i hi ↦ by
      by_cases h0 : f %ₘ hBar = 0
      · simp [h0]
      · exact coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_lt_natDegree h0 (degree_modByMonic_lt f hmon)).trans_le hi)
    have hdeg_div : ∀ f : (ZMod p)[X], (∀ i ≥ 2 * l, f.coeff i = 0) →
        ∀ i ≥ l, (f /ₘ hBar).coeff i = 0 := fun f hf i hi ↦ by
      by_cases h0 : f /ₘ hBar = 0
      · simp [h0]
      · have hmul : hBar * (f /ₘ hBar) = f - f %ₘ hBar :=
          eq_sub_of_add_eq' (modByMonic_add_div f hBar)
        have hdeg_mul : (hBar * (f /ₘ hBar)).natDegree = l + (f /ₘ hBar).natDegree :=
          hmon.natDegree_mul' h0
        have hf_lt : f.natDegree < 2 * l := by
          by_cases hf0 : f = 0
          · simp [hf0]; omega
          · by_contra hge; exact leadingCoeff_ne_zero.mpr hf0 (hf f.natDegree (by omega))
        have hfm_lt : (f %ₘ hBar).natDegree < l := by
          by_cases hm0 : f %ₘ hBar = 0
          · simp [hm0]; omega
          · exact Polynomial.natDegree_lt_natDegree hm0 (degree_modByMonic_lt f hmon)
        have hsub_lt : (f - f %ₘ hBar).natDegree < 2 * l :=
          (natDegree_sub_le f (f %ₘ hBar)).trans_lt (by omega)
        rw [← hmul, hdeg_mul] at hsub_lt
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hmul_2l : ∀ f g : (ZMod p)[X], (∀ i ≥ l, f.coeff i = 0) →
        (∀ i ≥ l, g.coeff i = 0) → ∀ i ≥ 2 * l, (f * g).coeff i = 0 := fun f g hf hg i hi ↦ by
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      by_cases hal : a < l
      · rw [hg (i - a) (by omega), mul_zero]
      · rw [hf a (by omega), zero_mul]
    have hsNext_deg : ∀ i ≥ l, sNext.coeff i = 0 := hdeg_mod sq
    have hcNext_deg : ∀ i ≥ l, cNext.coeff i = 0 := hdeg_mod rhs
    have hu_deg : ∀ i ≥ l, u.coeff i = 0 := hdeg_div sq (hmul_2l s s hs hs)
    have hv_deg : ∀ i ≥ l, v.coeff i = 0 := hdeg_div rhs (by
      intro i hi
      by_cases hb : p.bits.getD j0 false
      · simp only [rhs, hb, ↓reduceIte]; exact hmul_2l c s hc hs i hi
      · simp only [rhs, hb]; exact hc i (by omega))
    obtain ⟨h1len, h2len, h1b, h2b, h10, h20, hstep, hfin⟩ :=
      ih (by omega) sNext cNext hsNext_deg hcNext_deg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [buildPowSeq]; simp only [List.length_cons]; exact congrArg (· + 1) h1len
    · dsimp only [buildPowSeq]; simp only [List.length_cons]; exact congrArg (· + 1) h2len
    · intro pair hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨length_liftPoly _ _ _, length_liftPoly _ _ _,
          fun z hz ↦ liftPoly_mem_bounds _ hz, fun z hz ↦ liftPoly_mem_bounds _ hz⟩
      · exact h1b pair hp'
    · intro pair hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨length_liftPoly _ _ _, (length_liftPoly _ _ _).le,
          fun z hz ↦ liftPoly_mem_bounds _ hz, fun z hz ↦ liftPoly_mem_bounds _ hz⟩
      · exact h2b pair hp'
    · intro _; exact map_ofCoeffList_liftPoly hs
    · exact map_ofCoeffList_liftPoly hc
    · intro j hj
      cases j with
      | zero =>
        constructor
        · intro h1n
          simp only [buildPowSeq, List.getD_cons_zero, List.getD_cons_succ]
          rw [map_ofCoeffList_liftPoly hs, map_ofCoeffList_liftPoly hu_deg, h10 (by omega),
            mul_comm u hBar]
          exact (modByMonic_add_div sq hBar).symm
        · simp only [buildPowSeq, List.getD_cons_zero, List.getD_cons_succ, add_zero]
          rw [map_ofCoeffList_liftPoly hc, map_ofCoeffList_liftPoly hs,
            map_ofCoeffList_liftPoly hv_deg, h20, mul_comm v hBar]
          exact (modByMonic_add_div rhs hBar).symm
      | succ j =>
        have hidx : p.bits.length - (n + 1) + (j + 1) = p.bits.length - n + j := by omega
        dsimp only [buildPowSeq]
        simp only [List.getD_cons_succ, Nat.add_lt_add_iff_right]
        rw [hidx]; exact hstep j (by omega)
    · dsimp only [buildPowSeq]; simp only [List.getD_cons_succ]; exact hfin

private lemma exists_rabin_witness {p : ℕ} [Fact p.Prime] {hk : List ℤ}
    {hBar : (ZMod p)[X]} (hhk_map : (ofCoeffList hk).map (Int.castRingHom (ZMod p)) = hBar)
    (hhk_len : hk.length = hBar.natDegree + 1)
    (hIrr : Irreducible hBar) (hmon : hBar.Monic) (hl : 1 ≤ hBar.natDegree) :
    ∃ rabin : List RabinStep, checkRabin p hk rabin = true ∧
      rabin.length = hBar.natDegree - 1 ∧
      ∀ step ∈ rabin,
        step.1.1.length = p.bits.length ∧
        step.1.2.length = p.bits.length + 1 ∧
        (∀ pair ∈ step.1.1, pair.1.length ≤ hBar.natDegree ∧
          pair.2.length ≤ hBar.natDegree ∧
          (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
          (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
        (∀ pair ∈ step.1.2, pair.1.length ≤ hBar.natDegree ∧
          pair.2.length ≤ hBar.natDegree ∧
          (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
          (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
        step.2.1.length ≤ hBar.natDegree ∧ step.2.2.length ≤ hBar.natDegree ∧
        (∀ z ∈ step.2.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
        (∀ z ∈ step.2.2, 0 ≤ z ∧ z < (p : ℤ)) := by
  set l := hBar.natDegree; set b := p.bits.length; set φ := Int.castRingHom (ZMod p)
  set π := Ideal.Quotient.mk (Ideal.span ({hBar} : Set (ZMod p)[X]))
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hbuild : ∀ m ≤ l - 1,
      ∃ rabin : List RabinStep,
        rabin.length = m ∧
        (∀ r < m,
          let prev :=
            if r = 0 then [0, 1]
            else ((rabin.getD (r - 1) (([], []), ([], []))).1.2.getD b ([], [])).1
          let step := rabin.getD r (([], []), ([], []))
          let gm := (step.1.2.getD b ([], [])).1
          checkPowStep p hk prev step.1 = true ∧
          polyEqModP (polyAdd (polyMul step.2.1 hk) (polyMul step.2.2 (polySub gm [0, 1])))
            [1] p = true) ∧
        (∀ r < m,
          let gm := ((rabin.getD r (([], []), ([], []))).1.2.getD b ([], [])).1
          π ((ofCoeffList gm).map φ) = (π X) ^ (p ^ (r + 1)) ∧
          ∀ i ≥ l, ((ofCoeffList gm).map φ).coeff i = 0) ∧
        (∀ step ∈ rabin,
          step.1.1.length = b ∧ step.1.2.length = b + 1 ∧
          (∀ pair ∈ step.1.1, pair.1.length ≤ l ∧ pair.2.length ≤ l ∧
            (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
            (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
          (∀ pair ∈ step.1.2, pair.1.length ≤ l ∧ pair.2.length ≤ l ∧
            (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
            (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
          step.2.1.length ≤ l ∧ step.2.2.length ≤ l ∧
          (∀ z ∈ step.2.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
          (∀ z ∈ step.2.2, 0 ≤ z ∧ z < (p : ℤ))) := by
    intro m; induction m with
    | zero => intro _; exact ⟨[], rfl, by simp, by simp, by simp⟩
    | succ m ih =>
      intro hm
      have hl2 : 2 ≤ l := by omega
      obtain ⟨rab0, hlen0, hchk0, hpow0, hbound0⟩ := ih (by omega)
      set prevList : List ℤ :=
        if m = 0 then [0, 1]
        else ((rab0.getD (m - 1) (([], []), ([], []))).1.2.getD b ([], [])).1
      set prevBar : (ZMod p)[X] := (ofCoeffList prevList).map φ
      have hprev_deg : ∀ i ≥ l, prevBar.coeff i = 0 := by
        by_cases hm0 : m = 0
        · simp only [prevBar, prevList, hm0, ↓reduceIte, ofCoeffList_X, Polynomial.map_X]
          intro i hi; rw [coeff_X]; simp [show i ≠ 1 by omega]
        · simp only [prevBar, prevList, hm0, ↓reduceIte]; exact (hpow0 (m - 1) (by omega)).2
      have h1_deg : ∀ i ≥ l, (1 : (ZMod p)[X]).coeff i = 0 := fun i hi ↦ by
        simp [coeff_one, show i ≠ 0 by omega]
      set ps : PowStep := buildPowSeq p hBar b prevBar 1
      obtain ⟨hps1, hps2, hps1b, hps2b, hps10, hps20, hps_step, hps_fin⟩ :=
        buildPowSeq_spec p hmon hl b le_rfl prevBar 1 hprev_deg h1_deg
      have hb_ne : b ≠ 0 := by
        dsimp only [b]; rw [Nat.size_eq_bits_len]; exact (Nat.size_pos.mpr hp_pos).ne'
      have hchk_ps : checkPowStep p hk prevList ps = true := by
        rw [checkPowStep_def]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨⟨⟨hps1, hps2⟩, ?_⟩, ?_⟩, fun j hj ↦ ?_⟩
        · rw [polyEqModP_eq_true_iff _ _ hp_pos]; exact hps10 hb_ne
        · rw [polyEqModP_eq_true_iff _ _ hp_pos, ofCoeffList_one, Polynomial.map_one]
          exact hps20
        · obtain ⟨hsq_eq, hacc_eq⟩ := hps_step j hj
          constructor
          · by_cases hj1 : j + 1 < p.bits.length
            · simp only [hj1, ↓reduceIte]
              rw [polyEqModP_eq_true_iff _ _ hp_pos, ofCoeffList_polyMul, ofCoeffList_polyAdd,
                ofCoeffList_polyMul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
                hhk_map]
              exact hsq_eq hj1
            · simp only [hj1, ↓reduceIte]
          · rw [polyEqModP_eq_true_iff _ _ hp_pos, ofCoeffList_polyAdd, ofCoeffList_polyMul,
              Polynomial.map_add, Polynomial.map_mul, hhk_map]
            have hsub : b - b + j = j := by omega
            rw [hsub] at hacc_eq
            by_cases hbit : p.bits.getD j false = true
            · simp only [hbit, ↓reduceIte, ofCoeffList_polyMul, Polynomial.map_mul]
                at hacc_eq ⊢
              exact hacc_eq
            · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hacc_eq ⊢
              exact hacc_eq
      set gmList : List ℤ := (ps.2.getD b ([], [])).1
      set gmBar : (ZMod p)[X] := (ofCoeffList gmList).map φ
      have hgm_pow : π gmBar = (π X) ^ (p ^ (m + 1)) := by
        have hst := checkPowStep_sound hp_pos hchk_ps
        dsimp only at hst
        rw [hhk_map] at hst
        by_cases hm0 : m = 0
        · subst hm0
          simp only [prevList, ↓reduceIte, ofCoeffList_X, Polynomial.map_X] at hst
          rw [Nat.zero_add, pow_one]; exact hst
        · have hprev_pow : π prevBar = (π X) ^ (p ^ m) := by
            have := (hpow0 (m - 1) (by omega)).1
            simp only [prevBar, prevList, hm0, ↓reduceIte]
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
          rw [hst, hprev_pow, ← pow_mul, ← pow_succ]
      have hnot_dvd : ¬ (hBar ∣ gmBar - X) := by
        intro hdvd
        have hsub_zero : π (gmBar - X) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
        have hXpow_zero : π (X ^ p ^ (m + 1) - X) = 0 := by
          rw [map_sub, map_pow, ← hgm_pow, ← map_sub, hsub_zero]
        have hdvdX : hBar ∣ X ^ p ^ (m + 1) - X :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hXpow_zero)
        have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
        have hdiv : l ∣ m + 1 :=
          hIrr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (by simpa only [hcard] using hdvdX)
        have hle := Nat.le_of_dvd (Nat.succ_pos m) hdiv
        omega
      have hcop_gm : IsCoprime hBar (gmBar - X) :=
        hIrr.coprime_iff_not_dvd.mpr hnot_dvd
      have hgmX_deg : ∀ i ≥ l, (gmBar - X).coeff i = 0 := fun i hi ↦ by
        rw [coeff_sub, hps_fin i hi, coeff_X]; simp [show i ≠ 1 by omega]
      obtain ⟨amBar, bmBar, hab_eq, ham_deg, hbm_deg⟩ :=
        exists_bezout_deg_lt hmon hl hcop_gm hgmX_deg
      set amList := liftPoly p l amBar
      set bmList := liftPoly p l bmBar
      have hbez_chk : polyEqModP (polyAdd (polyMul amList hk)
          (polyMul bmList (polySub gmList [0, 1]))) [1] p = true := by
        rw [polyEqModP_eq_true_iff _ _ hp_pos, ofCoeffList_polyAdd, ofCoeffList_polyMul,
          ofCoeffList_polyMul, ofCoeffList_polySub, ofCoeffList_X, ofCoeffList_one,
          Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_one, hhk_map, map_ofCoeffList_liftPoly ham_deg,
          map_ofCoeffList_liftPoly hbm_deg]
        exact hab_eq
      set newStep : RabinStep := (ps, (amList, bmList))
      refine ⟨rab0 ++ [newStep], by simp [hlen0], ?_, ?_, ?_⟩
      · intro r hr
        have hget : ∀ idx < m, (rab0 ++ [newStep]).getD idx (([], []), ([], [])) =
            rab0.getD idx (([], []), ([], [])) := fun idx hidx ↦ by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        by_cases hrm : r < m
        · have hprev_eq : (if r = 0 then [0, 1] else
              (((rab0 ++ [newStep]).getD (r - 1) (([], []), ([], []))).1.2.getD b ([], [])).1) =
              (if r = 0 then [0, 1] else
                ((rab0.getD (r - 1) (([], []), ([], []))).1.2.getD b ([], [])).1) := by
            split_ifs with hr0
            · rfl
            · rw [hget (r - 1) (by omega)]
          rw [hprev_eq, hget r hrm]
          exact hchk0 r hrm
        · have hreq : r = m := by omega
          subst r
          have hget_last : (rab0 ++ [newStep]).getD m (([], []), ([], [])) = newStep := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen0,
              Nat.sub_self]
            rfl
          have hprev_eq : (if m = 0 then [0, 1] else
              (((rab0 ++ [newStep]).getD (m - 1) (([], []), ([], []))).1.2.getD b ([], [])).1) =
              prevList := by
            split_ifs with hm0
            · simp [prevList, hm0]
            · simp only [prevList, hm0, ↓reduceIte]
              rw [hget (m - 1) (by omega)]
          rw [hprev_eq, hget_last]
          exact ⟨hchk_ps, hbez_chk⟩
      · intro r hr
        by_cases hrm : r < m
        · have hget : (rab0 ++ [newStep]).getD r (([], []), ([], [])) =
              rab0.getD r (([], []), ([], [])) := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hget]
          exact hpow0 r hrm
        · have hreq : r = m := by omega
          subst r
          have hget_last : (rab0 ++ [newStep]).getD m (([], []), ([], [])) = newStep := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen0,
              Nat.sub_self]
            rfl
          rw [hget_last]
          exact ⟨hgm_pow, hps_fin⟩
      · intro step hstep
        rcases List.mem_append.mp hstep with hs0 | hs1
        · exact hbound0 step hs0
        · simp only [List.mem_singleton] at hs1
          subst hs1
          exact ⟨hps1, hps2,
            fun pair hp ↦ ⟨(hps1b pair hp).1.le, (hps1b pair hp).2.1.le,
              (hps1b pair hp).2.2.1, (hps1b pair hp).2.2.2⟩,
            fun pair hp ↦ ⟨(hps2b pair hp).1.le, (hps2b pair hp).2.1,
              (hps2b pair hp).2.2.1, (hps2b pair hp).2.2.2⟩,
            (length_liftPoly _ _ _).le, (length_liftPoly _ _ _).le,
            fun z hz ↦ liftPoly_mem_bounds _ hz, fun z hz ↦ liftPoly_mem_bounds _ hz⟩
  obtain ⟨rabin, hlen, hchk, _, hbound⟩ := hbuild (l - 1) le_rfl
  refine ⟨rabin, ?_, hlen, hbound⟩
  rw [checkRabin_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, hhk_len,
    Nat.add_sub_cancel]
  exact ⟨hlen, hchk⟩

/-! ### Linear Hensel Lifting -/

private lemma hensel_lift_iter {P : ℤ[X]} {p d l : ℕ} [Fact p.Prime]
    (hP_deg : P.natDegree = d) (hld : l ≤ d)
    {hBar qBar sBar tBar : (ZMod p)[X]}
    (hmon : hBar.Monic) (hh_deg : hBar.natDegree = l)
    (hq_deg : ∀ i > d - l, qBar.coeff i = 0)
    (hP_bar : P.map (Int.castRingHom (ZMod p)) = hBar * qBar)
    (hbez : sBar * hBar + tBar * qBar = 1) :
    ∀ m ≥ 1, ∃ h q r : ℤ[X],
      h.Monic ∧ h.natDegree = l ∧
      (∀ i < l, 0 ≤ h.coeff i ∧ h.coeff i < (p : ℤ) ^ m) ∧
      (∀ i > d - l, q.coeff i = 0) ∧
      (∀ i ≤ d - l, 0 ≤ q.coeff i ∧ q.coeff i < (p : ℤ) ^ m) ∧
      h.map (Int.castRingHom (ZMod p)) = hBar ∧
      q.map (Int.castRingHom (ZMod p)) = qBar ∧
      P = h * q + C ((p : ℤ) ^ m) * r := by
  set φ := Int.castRingHom (ZMod p)
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    set h1 := ofCoeffList (liftPoly p (l + 1) hBar)
    set q1 := ofCoeffList (liftPoly p (d - l + 1) qBar)
    have hh1_map : h1.map φ = hBar :=
      map_ofCoeffList_liftPoly fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega)
    have hq1_map : q1.map φ = qBar :=
      map_ofCoeffList_liftPoly fun i hi ↦ hq_deg i (by omega)
    have hh1_coeff_l : h1.coeff l = 1 := by
      rw [coeff_ofCoeffList]; unfold liftPoly
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp), List.getElem_range,
        Option.map_some, Option.getD_some, ← hh_deg, ← leadingCoeff, hmon.leadingCoeff,
        ZMod.val_one]
      rfl
    have hh1_deg : h1.natDegree = l := by
      have := (natDegree_ofCoeffList_eq_of_getD_ne_zero (cs := liftPoly p (l + 1) hBar)
        (by
          rw [length_liftPoly, Nat.add_sub_cancel, ← coeff_ofCoeffList, hh1_coeff_l]; decide)).1
      rwa [length_liftPoly, Nat.add_sub_cancel] at this
    have hh1_mon : h1.Monic := by rw [Monic, leadingCoeff, hh1_deg, hh1_coeff_l]
    have hh1_bounds : ∀ i < l, 0 ≤ h1.coeff i ∧ h1.coeff i < (p : ℤ) ^ 1 := fun i hi ↦ by
      rw [pow_one, coeff_ofCoeffList]; unfold liftPoly
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_range,
        Option.map_some, Option.getD_some]
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _)⟩
    have hq1_deg : ∀ i > d - l, q1.coeff i = 0 := fun i hi ↦
      coeff_ofCoeffList_eq_zero_of_le _ (by rw [length_liftPoly]; omega)
    have hq1_bounds :
        ∀ i ≤ d - l, 0 ≤ q1.coeff i ∧ q1.coeff i < (p : ℤ) ^ 1 := fun i hi ↦ by
      rw [pow_one, coeff_ofCoeffList]
      unfold liftPoly
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_range,
        Option.map_some, Option.getD_some]
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _)⟩
    have hdiff0 : (P - h1 * q1).map φ = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hh1_map, hq1_map, hP_bar, sub_self]
    have hdvd_p : ∀ i, (p : ℤ) ∣ (P - h1 * q1).coeff i := fun i ↦ by
      have hc := congrArg (fun F : (ZMod p)[X] ↦ F.coeff i) hdiff0
      rw [coeff_map, Int.coe_castRingHom, coeff_zero] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
    let r1 : ℤ[X] := ∑ i ∈ (P - h1 * q1).support, monomial i ((P - h1 * q1).coeff i / p)
    have hr1_eq : P = h1 * q1 + C ((p : ℤ) ^ 1) * r1 := by
      rw [pow_one]
      have hmul : C (p : ℤ) * r1 = P - h1 * q1 := by
        ext i
        rw [coeff_C_mul, show r1.coeff i = (lcoeff ℤ i) r1 from rfl, map_sum]
        simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
        split_ifs with hi
        · exact Int.mul_ediv_cancel' (hdvd_p i)
        · rw [mul_zero]; exact (notMem_support_iff.mp hi).symm
      rw [hmul, add_sub_cancel]
    exact ⟨h1, q1, r1, hh1_mon, hh1_deg, hh1_bounds, hq1_deg, hq1_bounds,
      hh1_map, hq1_map, hr1_eq⟩
  | succ m hm ih =>
    obtain ⟨hm_p, qm_p, rm_p, hmon_m, hdeg_m, hbm_m, hqm_deg, hqm_b, hmap_m, qmap_m, hP_m⟩ := ih
    set rBar := rm_p.map φ
    set dhBar := (rBar * tBar) %ₘ hBar
    set uBar := (rBar * tBar) /ₘ hBar
    set dqBar := rBar * sBar + uBar * qBar
    have hstep_bar : dqBar * hBar + dhBar * qBar = rBar := by
      have hdiv : dhBar + hBar * uBar = rBar * tBar := modByMonic_add_div _ hBar
      calc dqBar * hBar + dhBar * qBar
          = rBar * (sBar * hBar) + (dhBar + hBar * uBar) * qBar := by simp only [dqBar]; ring
        _ = rBar * (sBar * hBar + tBar * qBar) := by rw [hdiv]; ring
        _ = rBar := by rw [hbez, mul_one]
    have hdh_deg : ∀ i ≥ l, dhBar.coeff i = 0 := fun i hi ↦ by
      by_cases h0 : dhBar = 0
      · simp [h0]
      · have hlt := Polynomial.natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hmon)
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hrm_deg : ∀ i > d, rm_p.coeff i = 0 := fun i hi ↦ by
      have heq : C ((p : ℤ) ^ m) * rm_p = P - hm_p * qm_p := eq_sub_of_add_eq' hP_m.symm
      have hc := congrArg (fun F : ℤ[X] ↦ F.coeff i) heq
      have hPi : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hP_deg]; omega)
      rw [coeff_C_mul, coeff_sub, hPi] at hc
      have hhq0 : (hm_p * qm_p).coeff i = 0 := by
        rw [coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ hm_p.coeff a * qm_p.coeff b)]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases hal : a ≤ l
        · rw [hqm_deg (i - a) (by omega), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (p := hm_p) (by rw [hdeg_m]; omega), zero_mul]
      rw [hhq0, sub_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero m (ne_of_gt hp_pos))
    have hdq_deg : ∀ i > d - l, dqBar.coeff i = 0 := fun i hi ↦ by
      by_cases h0 : dqBar = 0
      · simp [h0]
      · have hdeg_mul : (dqBar * hBar).natDegree = dqBar.natDegree + l := by
          rw [mul_comm, hmon.natDegree_mul' h0, hh_deg, add_comm]
        have heq : dqBar * hBar = rBar - dhBar * qBar := eq_sub_of_add_eq hstep_bar
        have hrBar_le : rBar.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
          rw [coeff_map, hrm_deg j (by omega), map_zero]
        have hdhq_le : (dhBar * qBar).natDegree ≤ d := by
          refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ dhBar.coeff a * qBar.coeff b)]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases hal : a < l
          · rw [hq_deg (j - a) (by omega), mul_zero]
          · rw [hdh_deg a (by omega), zero_mul]
        have hle : (dqBar * hBar).natDegree ≤ d := by
          rw [heq]; exact (natDegree_sub_le _ _).trans (max_le hrBar_le hdhq_le)
        rw [hdeg_mul] at hle
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    set dh := ofCoeffList (liftPoly p l dhBar)
    set dq := ofCoeffList (liftPoly p (d - l + 1) dqBar)
    have hdh_map : dh.map φ = dhBar := map_ofCoeffList_liftPoly hdh_deg
    have hdq_map : dq.map φ = dqBar := map_ofCoeffList_liftPoly fun i hi ↦ hdq_deg i (by omega)
    have hdh_zero : ∀ i ≥ l, dh.coeff i = 0 := fun i hi ↦
      coeff_ofCoeffList_eq_zero_of_le _ (by rw [length_liftPoly]; omega)
    have hdq_zero : ∀ i > d - l, dq.coeff i = 0 := fun i hi ↦
      coeff_ofCoeffList_eq_zero_of_le _ (by rw [length_liftPoly]; omega)
    have hdh_b : ∀ i < l, 0 ≤ dh.coeff i ∧ dh.coeff i < (p : ℤ) := fun i hi ↦ by
      rw [coeff_ofCoeffList]
      unfold liftPoly
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [hi]), List.getElem_range,
        Option.map_some, Option.getD_some]
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _)⟩
    have hdq_b : ∀ i ≤ d - l, 0 ≤ dq.coeff i ∧ dq.coeff i < (p : ℤ) := fun i hi ↦ by
      rw [coeff_ofCoeffList]
      unfold liftPoly
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_range,
        Option.map_some, Option.getD_some]
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _)⟩
    set hNext := hm_p + C ((p : ℤ) ^ m) * dh
    set qNext := qm_p + C ((p : ℤ) ^ m) * dq
    have hhNext_deg : hNext.natDegree = l := by
      have hle : hNext.natDegree ≤ l := natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega),
          hdh_zero i (by omega), mul_zero, add_zero]
      have hge : l ≤ hNext.natDegree := le_natDegree_of_ne_zero (by
        rw [coeff_add, coeff_C_mul, hdh_zero l le_rfl, mul_zero, add_zero, ← hdeg_m,
          ← leadingCoeff, hmon_m.leadingCoeff]
        exact one_ne_zero)
      exact le_antisymm hle hge
    have hhNext_mon : hNext.Monic := by
      rw [Monic, leadingCoeff, hhNext_deg, coeff_add, coeff_C_mul, hdh_zero l le_rfl,
        mul_zero, add_zero, ← hdeg_m, ← leadingCoeff, hmon_m.leadingCoeff]
    have hhNext_b : ∀ i < l, 0 ≤ hNext.coeff i ∧ hNext.coeff i < (p : ℤ) ^ (m + 1) :=
      fun i hi ↦ by
        rw [coeff_add, coeff_C_mul, pow_succ]
        obtain ⟨h1, h2⟩ := hbm_m i hi
        obtain ⟨h3, h4⟩ := hdh_b i hi
        have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos hp_pos m
        exact ⟨by nlinarith, by nlinarith⟩
    have hqNext_deg : ∀ i > d - l, qNext.coeff i = 0 := fun i hi ↦ by
      rw [coeff_add, coeff_C_mul, hqm_deg i hi, hdq_zero i hi, mul_zero, add_zero]
    have hqNext_b : ∀ i ≤ d - l, 0 ≤ qNext.coeff i ∧ qNext.coeff i < (p : ℤ) ^ (m + 1) :=
      fun i hi ↦ by
        rw [coeff_add, coeff_C_mul, pow_succ]
        obtain ⟨h1, h2⟩ := hqm_b i hi
        obtain ⟨h3, h4⟩ := hdq_b i hi
        have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos hp_pos m
        exact ⟨by nlinarith, by nlinarith⟩
    have hpm0 : φ ((p : ℤ) ^ m) = 0 := by simp [φ, zero_pow (by omega : m ≠ 0)]
    have hhNext_map : hNext.map φ = hBar := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpm0, C_0, zero_mul,
        add_zero, hmap_m]
    have hqNext_map : qNext.map φ = qBar := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpm0, C_0, zero_mul,
        add_zero, qmap_m]
    set err := rm_p - dh * qm_p - hm_p * dq
    have herr0 : err.map φ = 0 := by
      simp only [err, Polynomial.map_sub, Polynomial.map_mul, hdh_map, hdq_map, hmap_m, qmap_m]
      change rBar - dhBar * qBar - hBar * dqBar = 0
      rw [← hstep_bar]; ring
    have hdvd_err : ∀ i, (p : ℤ) ∣ err.coeff i := fun i ↦ by
      have hc := congrArg (fun F : (ZMod p)[X] ↦ F.coeff i) herr0
      rw [coeff_map, Int.coe_castRingHom, coeff_zero] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
    let errDiv : ℤ[X] := ∑ i ∈ err.support, monomial i (err.coeff i / p)
    have herr_eq : C (p : ℤ) * errDiv = err := by
      ext i
      rw [coeff_C_mul, show errDiv.coeff i = (lcoeff ℤ i) errDiv from rfl, map_sum]
      simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
      split_ifs with hi
      · exact Int.mul_ediv_cancel' (hdvd_err i)
      · rw [mul_zero]; exact (notMem_support_iff.mp hi).symm
    let rNext : ℤ[X] := errDiv - C ((p : ℤ) ^ (m - 1)) * (dh * dq)
    have hP_next : P = hNext * qNext + C ((p : ℤ) ^ (m + 1)) * rNext := by
      have hpow_split : (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1) =
          (p : ℤ) ^ m * (p : ℤ) ^ m := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have hC_split : C ((p : ℤ) ^ (m + 1)) * C ((p : ℤ) ^ (m - 1)) =
          C ((p : ℤ) ^ m) * C ((p : ℤ) ^ m) := by
        rw [← map_mul, ← map_mul, hpow_split]
      have hC_succ : C ((p : ℤ) ^ (m + 1)) = C ((p : ℤ) ^ m) * C (p : ℤ) := by
        rw [← map_mul, pow_succ]
      symm
      calc hNext * qNext + C ((p : ℤ) ^ (m + 1)) * rNext
          = hm_p * qm_p + C ((p : ℤ) ^ m) * (dh * qm_p + hm_p * dq) +
              C ((p : ℤ) ^ m) * C ((p : ℤ) ^ m) * (dh * dq) +
              C ((p : ℤ) ^ m) * (C (p : ℤ) * errDiv) -
              C ((p : ℤ) ^ (m + 1)) * C ((p : ℤ) ^ (m - 1)) * (dh * dq) := by
            simp only [hNext, qNext, rNext, hC_succ]; ring
        _ = hm_p * qm_p + C ((p : ℤ) ^ m) * (dh * qm_p + hm_p * dq + err) := by
            rw [hC_split, herr_eq]; ring
        _ = hm_p * qm_p + C ((p : ℤ) ^ m) * rm_p := by simp only [err]; ring
        _ = P := hP_m.symm
    exact ⟨hNext, qNext, rNext, hhNext_mon, hhNext_deg, hhNext_b, hqNext_deg, hqNext_b,
      hhNext_map, hqNext_map, hP_next⟩

/-- Master non-lattice witness constructor: for an irreducible nonconstant integer polynomial `cs`
and any Hensel exponent `k ≥ 1`, constructs `(u, p, hk, qk, rk, s, t, w, rabin)` satisfying all
non-lattice checks of `checkIrredCert`, together with explicit size bounds. -/
theorem exists_hensel_rabin_cert {cs : List ℤ} (h2 : 2 ≤ cs.length)
    (hlast : cs.getLastD 0 ≠ 0) (hIrr : Irreducible (ofCoeffList cs))
    (kFn : ℕ → ℕ) (hkFn : ∀ l, 1 ≤ kFn l) :
    let B := (_root_.Computability.encodeBinaryIntList cs).length
    let d := cs.length - 1
    let H := (heightBound cs).toNat
    ∃ (u : List ℤ) (p l : ℕ) (hk qk rk s t w : List ℤ) (rabin : List RabinStep),
      let k := kFn l
      Nat.Prime p ∧
      p ≤ (9 * B ^ 2 + 7) ^ 2 ∧
      1 ≤ l ∧ l ≤ d ∧
      u.length = cs.length ∧
      dotProd u cs = 1 ∧
      (∀ z ∈ u, z.natAbs ≤ H ^ cs.length) ∧
      checkPrime p = true ∧
      ((cs.getD d 0) % (p : ℤ)).toNat ≠ 0 ∧
      hk.length = l + 1 ∧
      hk.getD l 0 = 1 ∧
      (∀ i < l, 0 ≤ hk.getD i 0 ∧ hk.getD i 0 < (p : ℤ) ^ k) ∧
      (∀ z ∈ hk, z.natAbs ≤ p ^ k) ∧
      qk.length = d - l + 1 ∧
      (∀ z ∈ qk, z.natAbs ≤ p ^ k) ∧
      rk.length = d + 1 ∧
      (∀ z ∈ rk, z.natAbs ≤ H + (d + 1) * p ^ (2 * k)) ∧
      s.length = d ∧ (∀ z ∈ s, z.natAbs ≤ p) ∧
      t.length = d ∧ (∀ z ∈ t, z.natAbs ≤ p) ∧
      w.length = 2 * d + 1 ∧
      (∀ z ∈ w, z.natAbs ≤ 2 * d * p * p ^ k + 1) ∧
      polyEq cs (polyAdd (polyMul hk qk) (polyScale ((p : ℤ) ^ k) rk)) = true ∧
      polyEq [1]
        (polySub (polyAdd (polyMul s hk) (polyMul t qk)) (polyScale (p : ℤ) w)) = true ∧
      checkRabin p hk rabin = true ∧
      rabin.length = l - 1 ∧
      (∀ step ∈ rabin,
        step.1.1.length = p.bits.length ∧ step.1.2.length = p.bits.length + 1 ∧
        (∀ pair ∈ step.1.1, pair.1.length ≤ l ∧ pair.2.length ≤ l ∧
          (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
          (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
        (∀ pair ∈ step.1.2, pair.1.length ≤ l ∧ pair.2.length ≤ l ∧
          (∀ z ∈ pair.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
          (∀ z ∈ pair.2, 0 ≤ z ∧ z < (p : ℤ))) ∧
        step.2.1.length ≤ l ∧ step.2.2.length ≤ l ∧
        (∀ z ∈ step.2.1, 0 ≤ z ∧ z < (p : ℤ)) ∧
        (∀ z ∈ step.2.2, 0 ≤ z ∧ z < (p : ℤ))) := by
  intro B d H
  set P := ofCoeffList cs
  have hlast' : cs.getD d 0 ≠ 0 := by rwa [← getLastD_eq_getD_sub_one]
  have hP_deg_ne := natDegree_ofCoeffList_eq_of_getD_ne_zero hlast'
  have hP_prim : P.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨Q, hQ⟩
    rcases hIrr.isUnit_or_isUnit hQ with hu | hu
    · exact isUnit_C.mp hu
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hle : P.natDegree ≤ (C r).natDegree + Q.natDegree := by
        rw [hQ]; exact Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, hq0, hP_deg_ne.1] at hle
      omega
  obtain ⟨u, hulen, hudot, hubound⟩ := exists_primitivity_bezout hP_prim
  obtain ⟨p, hp, hp_le, hlc_ndvd, hsqf, hdeg_bar⟩ := exists_good_prime h2 hlast hIrr
  let _ : Fact p.Prime := ⟨hp⟩
  set φ := Int.castRingHom (ZMod p)
  set Pbar := P.map φ
  have hPbar_deg : Pbar.natDegree = d := by rw [hdeg_bar, hP_deg_ne.1]
  obtain ⟨f0, hf0_irr, hf0_dvd⟩ :=
    exists_irreducible_of_natDegree_pos (by omega : 0 < Pbar.natDegree)
  set hBar := C f0.leadingCoeff⁻¹ * f0
  have hf0_lc_ne : f0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0_irr.ne_zero
  have hBar_mon : hBar.Monic := by
    rw [Monic, ← coeff_natDegree, natDegree_C_mul (inv_ne_zero hf0_lc_ne), coeff_C_mul,
      coeff_natDegree, inv_mul_cancel₀ hf0_lc_ne]
  have hBar_irr : Irreducible hBar :=
    (associated_unit_mul_left f0 _
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hf0_lc_ne)))).symm.irreducible hf0_irr
  have hBar_dvd : hBar ∣ Pbar := by
    rcases hf0_dvd with ⟨q, hq⟩
    refine ⟨C f0.leadingCoeff * q, ?_⟩
    rw [hq]
    calc f0 * q = (C f0.leadingCoeff⁻¹ * C f0.leadingCoeff) * (f0 * q) := by
          rw [← C_mul, inv_mul_cancel₀ hf0_lc_ne, C_1, one_mul]
      _ = (C f0.leadingCoeff⁻¹ * f0) * (C f0.leadingCoeff * q) := by ring
  set l := hBar.natDegree
  have hl1 : 1 ≤ l := by
    by_contra h0
    have hl0 : hBar.natDegree = 0 := by omega
    exact hBar_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hBar_irr.ne_zero, hl0]; rfl))
  have hld : l ≤ d := by
    rw [← hPbar_deg]
    exact natDegree_le_of_dvd hBar_dvd
      (ne_zero_of_natDegree_gt (by rw [hPbar_deg]; omega : 0 < Pbar.natDegree))
  rcases hBar_dvd with ⟨qBar, hP_bar⟩
  have hqBar_ne : qBar ≠ 0 := fun h0 ↦
    ne_zero_of_natDegree_gt (by omega : 0 < Pbar.natDegree) (by rw [hP_bar, h0, mul_zero])
  have hqBar_deg : qBar.natDegree = d - l := by
    have := hBar_mon.natDegree_mul' hqBar_ne
    rw [← hP_bar, hPbar_deg] at this
    omega
  have hcop_hq : IsCoprime hBar qBar := by
    have hgcd_unit : IsUnit (EuclideanDomain.gcd hBar qBar) := by
      refine hsqf (EuclideanDomain.gcd hBar qBar) ?_
      rw [hP_bar]
      exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left hBar qBar)
        (EuclideanDomain.gcd_dvd_right hBar qBar)
    rcases isUnit_iff_exists_inv.mp hgcd_unit with ⟨inv, hinv⟩
    refine ⟨inv * EuclideanDomain.gcdA hBar qBar, inv * EuclideanDomain.gcdB hBar qBar, ?_⟩
    calc inv * EuclideanDomain.gcdA hBar qBar * hBar + inv * EuclideanDomain.gcdB hBar qBar * qBar
        = inv * (hBar * EuclideanDomain.gcdA hBar qBar +
            qBar * EuclideanDomain.gcdB hBar qBar) := by ring
      _ = inv * EuclideanDomain.gcd hBar qBar := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = 1 := by rw [mul_comm, hinv]
  -- Reduce Bézout pair `(sBar, tBar)` to degrees `< d`
  obtain ⟨sBar, tBar, hbez_bar, hsBar_deg, htBar_deg⟩ :
      ∃ sBar tBar : (ZMod p)[X], sBar * hBar + tBar * qBar = 1 ∧
        (∀ i ≥ d, sBar.coeff i = 0) ∧ (∀ i ≥ d, tBar.coeff i = 0) := by
    rcases hcop_hq with ⟨s0, t0, hst0⟩
    set tBar := t0 %ₘ hBar
    set u0 := t0 /ₘ hBar
    set sBar := s0 + u0 * qBar
    have hst : sBar * hBar + tBar * qBar = 1 := by
      have hdiv : tBar + hBar * u0 = t0 := modByMonic_add_div t0 hBar
      calc sBar * hBar + tBar * qBar = s0 * hBar + (tBar + hBar * u0) * qBar := by
            simp only [sBar]; ring
        _ = 1 := by rw [hdiv]; exact hst0
    have ht_lt : ∀ i ≥ l, tBar.coeff i = 0 := fun i hi ↦ by
      by_cases ht0 : tBar = 0
      · simp [ht0]
      · exact coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_lt_natDegree ht0 (degree_modByMonic_lt t0 hBar_mon)).trans_le hi)
    have hs_lt : ∀ i ≥ d, sBar.coeff i = 0 := fun i hi ↦ by
      by_cases hs0 : sBar = 0
      · simp [hs0]
      · have hdeg_sh : (sBar * hBar).natDegree = sBar.natDegree + l := by
          rw [mul_comm, hBar_mon.natDegree_mul' hs0, add_comm]
        have heq : sBar * hBar = 1 - tBar * qBar := eq_sub_of_add_eq hst
        have hlt_tq : (tBar * qBar).natDegree < d := by
          by_cases ht0 : tBar = 0
          · simp [ht0]; omega
          · have htdeg := Polynomial.natDegree_lt_natDegree ht0 (degree_modByMonic_lt t0 hBar_mon)
            exact natDegree_mul_le.trans_lt (by omega)
        have hlt_sh : (sBar * hBar).natDegree < d + l := by
          rw [heq]; refine (natDegree_sub_le 1 (tBar * qBar)).trans_lt ?_
          rw [natDegree_one]; omega
        rw [hdeg_sh] at hlt_sh
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨sBar, tBar, hst, hs_lt, fun i hi ↦ ht_lt i (by omega)⟩
  set k := kFn l
  obtain ⟨hkP, qkP, rkP, hmon_k, hdeg_k, hbk, hqk_deg, hqk_b, hmap_k, qmap_k, hP_k⟩ :=
    hensel_lift_iter hP_deg_ne.1 hld hBar_mon rfl
      (fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega)) hP_bar hbez_bar k (hkFn l)
  set hk : List ℤ := (List.range (l + 1)).map hkP.coeff
  set qk : List ℤ := (List.range (d - l + 1)).map qkP.coeff
  set rk : List ℤ := (List.range (d + 1)).map rkP.coeff
  set s : List ℤ := liftPoly p d sBar
  set t : List ℤ := liftPoly p d tBar
  have hof_range : ∀ (n : ℕ) (F : ℤ[X]), (∀ i ≥ n, F.coeff i = 0) →
      ofCoeffList ((List.range n).map F.coeff) = F := fun n F hF ↦ by
    ext i; rw [coeff_ofCoeffList]
    by_cases hi : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [hi]), List.getElem_range,
        Option.map_some, Option.getD_some]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
        Option.getD_none, hF i (by omega)]
  have hof_hk : ofCoeffList hk = hkP :=
    hof_range (l + 1) hkP fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hof_qk : ofCoeffList qk = qkP :=
    hof_range (d - l + 1) qkP fun i hi ↦ hqk_deg i (by omega)
  have hrk_deg : ∀ i > d, rkP.coeff i = 0 := fun i hi ↦ by
    have heq : C ((p : ℤ) ^ k) * rkP = P - hkP * qkP := eq_sub_of_add_eq' hP_k.symm
    have hc := congrArg (fun F : ℤ[X] ↦ F.coeff i) heq
    have hPi : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hP_deg_ne.1]; omega)
    rw [coeff_C_mul, coeff_sub, hPi] at hc
    have hhq0 : (hkP * qkP).coeff i = 0 := by
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ hkP.coeff a * qkP.coeff b)]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hal : a ≤ l
      · rw [hqk_deg (i - a) (by omega), mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (p := hkP) (by rw [hdeg_k]; omega), zero_mul]
    rw [hhq0, sub_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hof_rk : ofCoeffList rk = rkP := hof_range (d + 1) rkP fun i hi ↦ hrk_deg i (by omega)
  have hof_s_map : (ofCoeffList s).map φ = sBar := map_ofCoeffList_liftPoly hsBar_deg
  have hof_t_map : (ofCoeffList t).map φ = tBar := map_ofCoeffList_liftPoly htBar_deg
  set bezDiff : ℤ[X] := ofCoeffList s * hkP + ofCoeffList t * qkP - 1
  have hbezDiff0 : bezDiff.map φ = 0 := by
    simp only [bezDiff, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_one, hof_s_map, hof_t_map]
    rw [show hkP.map φ = hBar from hmap_k, show qkP.map φ = qBar from qmap_k, hbez_bar, sub_self]
  have hbezDiff_dvd : ∀ i, (p : ℤ) ∣ bezDiff.coeff i := fun i ↦ by
    have hc := congrArg (fun F : (ZMod p)[X] ↦ F.coeff i) hbezDiff0
    rw [coeff_map, Int.coe_castRingHom, coeff_zero] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  have hbezDiff_deg : ∀ i > 2 * d, bezDiff.coeff i = 0 := fun i hi ↦ by
    simp only [bezDiff, coeff_sub, coeff_add, coeff_one, show i ≠ 0 by omega,
      ↓reduceIte, sub_zero]
    have h1 : (ofCoeffList s * hkP).coeff i = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (ofCoeffList s).coeff a * hkP.coeff b)]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases had : a < d
      · rw [coeff_eq_zero_of_natDegree_lt (p := hkP) (by rw [hdeg_k]; omega), mul_zero]
      · rw [coeff_ofCoeffList_eq_zero_of_le s (by rw [length_liftPoly]; omega), zero_mul]
    have h2' : (ofCoeffList t * qkP).coeff i = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (ofCoeffList t).coeff a * qkP.coeff b)]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases had : a < d
      · rw [hqk_deg (i - a) (by omega), mul_zero]
      · rw [coeff_ofCoeffList_eq_zero_of_le t (by rw [length_liftPoly]; omega), zero_mul]
    rw [h1, h2', add_zero]
  set w : List ℤ := (List.range (2 * d + 1)).map fun i ↦ bezDiff.coeff i / (p : ℤ)
  have hCw_eq : C (p : ℤ) * ofCoeffList w = bezDiff := by
    ext i; rw [coeff_C_mul, coeff_ofCoeffList]
    by_cases hi : i < 2 * d + 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [hi]), List.getElem_range,
        Option.map_some, Option.getD_some]
      exact Int.mul_ediv_cancel' (hbezDiff_dvd i)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [w]; omega),
        Option.getD_none, mul_zero, hbezDiff_deg i (by omega)]
  have hhk_all : ∀ j, (hkP.coeff j).natAbs ≤ p ^ k := fun j ↦ by
    by_cases hlt : j < l
    · obtain ⟨h0, hup⟩ := hbk j hlt
      have : ((hkP.coeff j).natAbs : ℤ) < ((p ^ k : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg h0, Nat.cast_pow]; exact hup
      exact (Nat.cast_lt.mp this).le
    · by_cases heq : j = l
      · subst heq; rw [← hdeg_k, ← leadingCoeff, hmon_k.leadingCoeff, Int.natAbs_one]
        exact Nat.one_le_pow k p hp.pos
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.natAbs_zero]; omega
  have hqk_all : ∀ j, (qkP.coeff j).natAbs ≤ p ^ k := fun j ↦ by
    by_cases hle : j ≤ d - l
    · obtain ⟨h0, hup⟩ := hqk_b j hle
      have : ((qkP.coeff j).natAbs : ℤ) < ((p ^ k : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg h0, Nat.cast_pow]; exact hup
      exact (Nat.cast_lt.mp this).le
    · rw [hqk_deg j (by omega), Int.natAbs_zero]; omega
  have hhk_len : hk.length = l + 1 := by simp [hk]
  obtain ⟨rabin, hrabin_chk, hrabin_len, hrabin_b⟩ :=
    exists_rabin_witness (by rw [hof_hk]; exact hmap_k) hhk_len hBar_irr hBar_mon hl1
  refine ⟨u, p, l, hk, qk, rk, s, t, w, rabin, hp, hp_le, hl1, hld, hulen, hudot, hubound,
    checkPrime_of_natPrime hp, ?_, hhk_len, ?_, ?_, ?_, by simp [qk], ?_, by simp [rk], ?_,
    length_liftPoly _ _ _, ?_, length_liftPoly _ _ _, ?_, by simp [w], ?_, ?_, ?_,
    hrabin_chk, hrabin_len, hrabin_b⟩
  · rw [ne_eq, emod_toNat_eq_zero_iff hp.pos, ← coeff_ofCoeffList,
      show d = P.natDegree from hP_deg_ne.1.symm, ← leadingCoeff]
    exact hlc_ndvd
  · rw [← coeff_ofCoeffList, hof_hk, ← hdeg_k, ← leadingCoeff, hmon_k.leadingCoeff]
  · intro i hi; rw [← coeff_ofCoeffList, hof_hk]; exact hbk i hi
  · intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact hhk_all i
  · intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact hqk_all i
  · intro z hz
    rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
    have heq : C ((p : ℤ) ^ k) * rkP = P - hkP * qkP := eq_sub_of_add_eq' hP_k.symm
    have hc := congrArg (fun F : ℤ[X] ↦ F.coeff i) heq
    rw [coeff_C_mul, coeff_sub] at hc
    have h1 : (rkP.coeff i).natAbs ≤ (P.coeff i - (hkP * qkP).coeff i).natAbs := by
      have hab := congrArg Int.natAbs hc
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hab
      exact (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k)).trans_eq hab
    have hPi : (P.coeff i).natAbs ≤ H := by
      rw [coeff_ofCoeffList]
      by_cases hi' : i < cs.length
      · have hle : ((cs.getD i 0).natAbs : ℤ) ≤ (cs.map fun z ↦ (z.natAbs : ℤ)).sum :=
          List.single_le_sum (fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨w, _, rfl⟩; exact Nat.cast_nonneg _) _
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
                exact List.mem_map.mpr ⟨cs[i], List.getElem_mem hi', rfl⟩)
        have : heightBound cs = (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1 := rfl
        omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi'),
          Option.getD_none]
        simp
    have hhq_abs : ((hkP * qkP).coeff i).natAbs ≤ (d + 1) * p ^ (2 * k) := by
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ hkP.coeff a * qkP.coeff b)]
      calc (∑ a ∈ Finset.range (i + 1), hkP.coeff a * qkP.coeff (i - a)).natAbs
          ≤ ∑ a ∈ Finset.range (i + 1), (hkP.coeff a * qkP.coeff (i - a)).natAbs :=
            natAbs_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.range (i + 1), p ^ (2 * k) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [Int.natAbs_mul, two_mul, pow_add]
            exact Nat.mul_le_mul (hhk_all a) (hqk_all (i - a))
        _ = (i + 1) * p ^ (2 * k) := by simp
        _ ≤ (d + 1) * p ^ (2 * k) :=
            Nat.mul_le_mul_right _ (by have := List.mem_range.mp hi; omega)
    exact h1.trans ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add hPi hhq_abs))
  · intro z hz; obtain ⟨h0, hlt⟩ := liftPoly_mem_bounds _ hz; omega
  · intro z hz; obtain ⟨h0, hlt⟩ := liftPoly_mem_bounds _ hz; omega
  · intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    have hdiv : (bezDiff.coeff i / (p : ℤ)).natAbs ≤ (bezDiff.coeff i).natAbs := by
      have hab := congrArg Int.natAbs (Int.mul_ediv_cancel' (hbezDiff_dvd i))
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hab
      exact (Nat.le_mul_of_pos_left _ hp.pos).trans_eq hab
    have hmul_b : ∀ (f : List ℤ) (g : ℤ[X]), f.length = d →
        (∀ x ∈ f, x.natAbs ≤ p) → (∀ j, (g.coeff j).natAbs ≤ p ^ k) →
        ((ofCoeffList f * g).coeff i).natAbs ≤ d * p * p ^ k := fun f g hflen hfb hgb ↦ by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (ofCoeffList f).coeff a * g.coeff b)]
      have hsub : ∑ a ∈ Finset.range (i + 1), (ofCoeffList f).coeff a * g.coeff (i - a) =
          ∑ a ∈ Finset.range (min (i + 1) d), (ofCoeffList f).coeff a * g.coeff (i - a) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun a ha hna ↦ ?_
        rw [Finset.mem_range] at ha hna
        rw [coeff_ofCoeffList_eq_zero_of_le f (by omega), zero_mul]
      rw [hsub]
      calc (∑ a ∈ Finset.range (min (i + 1) d),
              (ofCoeffList f).coeff a * g.coeff (i - a)).natAbs
          ≤ ∑ a ∈ Finset.range (min (i + 1) d),
              ((ofCoeffList f).coeff a * g.coeff (i - a)).natAbs := natAbs_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.range (min (i + 1) d), p * p ^ k := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have had : a < d := (lt_min_iff.mp (Finset.mem_range.mp ha)).2
            rw [Int.natAbs_mul]
            have hfa : ((ofCoeffList f).coeff a).natAbs ≤ p := by
              rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : a < f.length), Option.getD_some]
              exact hfb _ (List.getElem_mem (by omega))
            exact Nat.mul_le_mul hfa (hgb (i - a))
        _ = min (i + 1) d * (p * p ^ k) := by simp
        _ ≤ d * (p * p ^ k) := Nat.mul_le_mul_right _ (min_le_right _ _)
        _ = d * p * p ^ k := by ring
    have hs_b : ∀ x ∈ s, x.natAbs ≤ p := fun x hx ↦ by
      obtain ⟨h0, hlt⟩ := liftPoly_mem_bounds _ hx; omega
    have ht_b : ∀ x ∈ t, x.natAbs ≤ p := fun x hx ↦ by
      obtain ⟨h0, hlt⟩ := liftPoly_mem_bounds _ hx; omega
    have h1 := hmul_b s hkP (length_liftPoly _ _ _) hs_b hhk_all
    have h2' := hmul_b t qkP (length_liftPoly _ _ _) ht_b hqk_all
    have h1c : ((1 : ℤ[X]).coeff i).natAbs ≤ 1 := by rw [coeff_one]; split_ifs <;> simp
    have hbd : (bezDiff.coeff i).natAbs ≤ 2 * d * p * p ^ k + 1 := by
      simp only [bezDiff, coeff_sub, coeff_add]
      have h12 := Int.natAbs_sub_le ((ofCoeffList s * hkP).coeff i + (ofCoeffList t * qkP).coeff i)
        ((1 : ℤ[X]).coeff i)
      have h34 := Int.natAbs_add_le ((ofCoeffList s * hkP).coeff i) ((ofCoeffList t * qkP).coeff i)
      have h2d : 2 * d * p * p ^ k = d * p * p ^ k + d * p * p ^ k := by ring
      omega
    exact hdiv.trans hbd
  · rw [polyEq_eq_true_iff, ofCoeffList_polyAdd, ofCoeffList_polyMul, ofCoeffList_polyScale,
      hof_hk, hof_qk, hof_rk]
    exact hP_k
  · rw [polyEq_eq_true_iff, ofCoeffList_one, ofCoeffList_polySub, ofCoeffList_polyAdd,
      ofCoeffList_polyMul, ofCoeffList_polyMul, ofCoeffList_polyScale, hof_hk, hof_qk, hCw_eq]
    simp only [bezDiff]; ring

end PaperLib.Computability.IntPolyIrred

end
