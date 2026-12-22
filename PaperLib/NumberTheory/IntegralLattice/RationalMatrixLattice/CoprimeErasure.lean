module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coprime Erasure and Linear Diophantine Progression Identities

This module develops the arithmetic of coprime divisor erasure (`PaperLib.Nat.coprimePart` and
`PaperLib.Int.coprimePart`), linear coprime progressions, and greatest common divisor
factorizations for bilinear integer combinations.

## Main definitions

* `PaperLib.Nat.coprimePart`: largest natural divisor of `b` coprime to `a`.
* `PaperLib.Int.coprimePart`: largest natural divisor of `b.natAbs` coprime to `a.natAbs`.

## Main results

* `PaperLib.Nat.coprimePart_dvd`, `PaperLib.Nat.coprime_coprimePart`,
  `PaperLib.Nat.dvd_coprimePart`, `PaperLib.Nat.coprimePart_pos`,
  `PaperLib.Nat.prime_dvd_coprimePart_iff`: divisibility, coprimality, and prime-factor
  characterization of `PaperLib.Nat.coprimePart`.
* `PaperLib.Int.gcd_sub_eq_one_iff_coprimePart`: reduction of `Int.gcd a (c * x - b) = 1` to
  `Int.gcd (PaperLib.Int.coprimePart c a) (c * x - b) = 1` when `a ≠ 0` and `Int.gcd b c = 1`.
* `PaperLib.Int.modEq_sub_mul_of_coprime`, `PaperLib.Int.bijOn_emod_sub_mul_of_coprime`:
  injectivity and bijectivity of `k ↦ (c * k - b) % a` on `Set.Ico (0 : ℤ) a` when `a > 0` and
  `Int.gcd a c = 1`.
* `PaperLib.Int.gcd_mul_one_add_mul_sub_eq_one`,
  `PaperLib.Int.gcd_mul_one_add_mul_gcdA_sub_eq_one`: linear coprime progression witness
  `x = 1 + b * u` for arbitrary `c * u + PaperLib.Int.coprimePart c a * v = 1` and its explicit
  `Int.gcdA` specialization.
* `PaperLib.Int.gcd_det_mul_add_eq_one`, `PaperLib.Int.gcd_det_mul_gcdA_add_gcdB`: coprimality of
  `a * d - b * c` and `c * x + d * y` for arbitrary `a * x + b * y = 1` and its
  `Int.gcdA`/`Int.gcdB` corollary.
* `PaperLib.Nat.gcd_mul_left_mul_right`, `PaperLib.Int.gcd_mul_left_mul_right`: product identity
  `gcd(a * x, b * y) * gcd(x, y) = gcd(a * x, y) * gcd(x, b * y)` for coprime `a, b`.
* `PaperLib.Int.gcd_add_mul_dvd_mul`, `PaperLib.Int.gcd_add_mul_eq_mul_of_modEq`,
  `PaperLib.Int.gcd_add_mul_eq_mul`: divisibility `Int.gcd (a * x + b * y) (c * y) ∣ (a * c).natAbs`
  for coprime `x, y` and attainment `Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs` for any
  modular inverse `u` and its `Int.gcdA` specialization.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University
  Press, 2008. DOI: `10.1093/oso/9780199219858.001.0001`.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Springer, 1990.
  DOI: `10.1007/978-1-4757-2103-4`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993.
  DOI: `10.1007/978-3-662-02945-9`.
* H. Davenport, *Multiplicative Number Theory*, Springer, 1980.
  DOI: `10.1007/978-1-4757-5927-3`.
* Seungwon Jung, *Stop using Landau gauge for Tight-binding Models*, arXiv:2410.11909 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-- Largest natural divisor of `b` that is coprime to `a`. For `b = 0`, `0.divisors = ∅` so
`coprimePart a 0 = 0`. -/
def coprimePart (a b : ℕ) : ℕ :=
  (b.divisors.filter (Nat.Coprime · a)).sup id

lemma coprimePart_def (a b : ℕ) :
    coprimePart a b = (b.divisors.filter (Nat.Coprime · a)).sup id := by
  rw [coprimePart]

/-- Divisibility `PaperLib.Nat.coprimePart a b ∣ b` for `b ≠ 0`. -/
lemma coprimePart_dvd {a b : ℕ} (hb : b ≠ 0) : coprimePart a b ∣ b := by
  have hne : (b.divisors.filter (Nat.Coprime · a)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hb, Nat.coprime_one_left a⟩⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [coprimePart, hsup]
  exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1

/-- Coprimality `Nat.Coprime (PaperLib.Nat.coprimePart a b) a` for `b ≠ 0`. -/
lemma coprime_coprimePart {a b : ℕ} (hb : b ≠ 0) : Nat.Coprime (coprimePart a b) a := by
  have hne : (b.divisors.filter (Nat.Coprime · a)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hb, Nat.coprime_one_left a⟩⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [coprimePart, hsup]
  exact (Finset.mem_filter.mp hm).2

/-- Maximality: any divisor `d ∣ b` coprime to `a` divides `PaperLib.Nat.coprimePart a b`
(for `b ≠ 0`). -/
lemma dvd_coprimePart {a b d : ℕ} (hb : b ≠ 0) (hdb : d ∣ b) (hda : Nat.Coprime d a) :
    d ∣ coprimePart a b := by
  let e := coprimePart a b
  have heb : e ∣ b := coprimePart_dvd hb
  have hea : Nat.Coprime e a := coprime_coprimePart hb
  have hmb : Nat.lcm d e ∣ b := Nat.lcm_dvd hdb heb
  have hma : Nat.Coprime (Nat.lcm d e) a := by
    refine Nat.coprime_of_dvd fun p hp hplcm hpa ↦ ?_
    rcases hp.dvd_mul.mp (dvd_trans hplcm (Nat.lcm_dvd_mul d e)) with hpd | hpe
    · exact hp.not_dvd_one (hda ▸ Nat.dvd_gcd hpd hpa)
    · exact hp.not_dvd_one (hea ▸ Nat.dvd_gcd hpe hpa)
  have hm_mem : Nat.lcm d e ∈ b.divisors.filter (Nat.Coprime · a) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmb, hb⟩, hma⟩
  have hm_le : Nat.lcm d e ≤ e := Finset.le_sup (f := id) hm_mem
  have hm_pos : 0 < Nat.lcm d e :=
    Nat.lcm_pos (Nat.pos_of_dvd_of_pos hdb (Nat.pos_of_ne_zero hb))
      (Nat.pos_of_dvd_of_pos heb (Nat.pos_of_ne_zero hb))
  have he_le : e ≤ Nat.lcm d e := Nat.le_of_dvd hm_pos (Nat.dvd_lcm_right d e)
  have heq : Nat.lcm d e = e := Nat.le_antisymm hm_le he_le
  change d ∣ e
  rw [← heq]
  exact Nat.dvd_lcm_left d e

/-- Strict positivity `0 < PaperLib.Nat.coprimePart a b` for `b ≠ 0`. -/
lemma coprimePart_pos {a b : ℕ} (hb : b ≠ 0) : 0 < coprimePart a b :=
  Nat.pos_of_dvd_of_pos (coprimePart_dvd hb) (Nat.pos_of_ne_zero hb)

/-- Prime-factor characterization `p ∣ PaperLib.Nat.coprimePart a b ↔ p ∣ b ∧ ¬ p ∣ a` for
prime `p` and `b ≠ 0`. -/
lemma prime_dvd_coprimePart_iff {a b p : ℕ} (hp : p.Prime) (hb : b ≠ 0) :
    p ∣ coprimePart a b ↔ p ∣ b ∧ ¬ p ∣ a := by
  constructor
  · intro hp_dvd
    refine ⟨dvd_trans hp_dvd (coprimePart_dvd hb), fun hpa ↦ ?_⟩
    have h1 : p ∣ Nat.gcd (coprimePart a b) a := Nat.dvd_gcd hp_dvd hpa
    rw [(coprime_coprimePart hb).gcd_eq_one] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  · rintro ⟨hpb, hpa⟩
    exact dvd_coprimePart hb hpb (hp.coprime_iff_not_dvd.mpr hpa)

private lemma gcd_mul_of_coprime_pairs {a b x y : ℕ}
    (hab : Nat.Coprime a b) (hxy : Nat.Coprime x y) :
    Nat.gcd (a * x) (b * y) = Nat.gcd a y * Nat.gcd x b := by
  refine Nat.dvd_antisymm ?_ ?_
  · by_cases hd0 : Nat.gcd (a * x) (b * y) = 0
    · obtain ⟨hax, hby⟩ := Nat.gcd_eq_zero_iff.mp hd0
      rcases mul_eq_zero.mp hax with rfl | rfl <;>
        rcases mul_eq_zero.mp hby with rfl | rfl <;> simp_all
    · set d := Nat.gcd (a * x) (b * y)
      have hda : d ∣ a * x := Nat.gcd_dvd_left (a * x) (b * y)
      have hdb : d ∣ b * y := Nat.gcd_dvd_right (a * x) (b * y)
      set u := Nat.gcd d a
      have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h ↦
        hd0 (Nat.gcd_eq_zero_iff.mp h).1
      have hud : u ∣ d := Nat.gcd_dvd_left d a
      have hua : u ∣ a := Nat.gcd_dvd_right d a
      have huy : u ∣ y := by
        have huby : u ∣ b * y := dvd_trans hud hdb
        have hub : Nat.Coprime u b := hab.coprime_dvd_left hua
        exact hub.dvd_of_dvd_mul_left huby
      have hu_ay : u ∣ Nat.gcd a y := Nat.dvd_gcd hua huy
      obtain ⟨d', hd'⟩ := hud
      obtain ⟨a', ha'⟩ := hua
      have hda' : Nat.Coprime d' a' := by
        have hmul : u * Nat.gcd d' a' = u * 1 := by
          calc
            u * Nat.gcd d' a' = Nat.gcd (u * d') (u * a') := (Nat.gcd_mul_left u d' a').symm
            _ = u := by rw [← hd', ← ha']
            _ = u * 1 := (mul_one u).symm
        exact Nat.mul_left_cancel hu_pos hmul
      have hd'x : d' ∣ x := by
        have hmul : u * d' ∣ u * (a' * x) := by
          rw [← hd', ← mul_assoc u a' x, ← ha']
          exact hda
        exact hda'.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hu_pos hmul)
      have hd'b : d' ∣ b := by
        have hd'by : d' ∣ b * y := dvd_trans ⟨u, by rw [hd', mul_comm]⟩ hdb
        have hd'y : Nat.Coprime d' y := hxy.coprime_dvd_left hd'x
        exact hd'y.dvd_of_dvd_mul_right hd'by
      have hd'_xb : d' ∣ Nat.gcd x b := Nat.dvd_gcd hd'x hd'b
      rw [hd']
      exact mul_dvd_mul hu_ay hd'_xb
  · have hcop : Nat.Coprime (Nat.gcd a y) (Nat.gcd x b) :=
      (hab.coprime_dvd_left (Nat.gcd_dvd_left a y)).coprime_dvd_right (Nat.gcd_dvd_right x b)
    refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a y) x)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a y) b)
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x b) a)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right x b) y)

/-- Multiplicative GCD identity `Nat.gcd (a * x) (b * y) * Nat.gcd x y =
Nat.gcd (a * x) y * Nat.gcd x (b * y)` for coprime `a` and `b`. -/
theorem gcd_mul_left_mul_right {a b x y : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd (a * x) (b * y) * Nat.gcd x y = Nat.gcd (a * x) y * Nat.gcd x (b * y) := by
  by_cases hxy : Nat.gcd x y = 0
  · obtain ⟨hx, hy⟩ := Nat.gcd_eq_zero_iff.mp hxy
    simp [hx, hy]
  · have hxy_pos : 0 < Nat.gcd x y := Nat.pos_of_ne_zero hxy
    let g := Nat.gcd x y
    let x' := x / g
    let y' := y / g
    have hx : x = g * x' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
    have hy : y = g * y' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
    have hxy' : Nat.Coprime x' y' := Nat.coprime_div_gcd_div_gcd hxy_pos
    have h1 : Nat.gcd (a * x) y = g * Nat.gcd a y' := by
      conv_lhs => rw [hx, hy]
      rw [mul_left_comm a g x', Nat.gcd_mul_left]
      congr 1
      rw [mul_comm a x']
      exact hxy'.gcd_mul_left_cancel a
    have h2 : Nat.gcd x (b * y) = g * Nat.gcd x' b := by
      conv_lhs => rw [hx, hy]
      rw [mul_left_comm b g y', Nat.gcd_mul_left]
      congr 1
      rw [Nat.gcd_comm x' _, mul_comm b y']
      exact ((Nat.Coprime.symm hxy').gcd_mul_left_cancel b).trans (Nat.gcd_comm b x')
    have h3 : Nat.gcd (a * x) (b * y) = g * (Nat.gcd a y' * Nat.gcd x' b) := by
      conv_lhs => rw [hx, hy]
      rw [mul_left_comm a g x', mul_left_comm b g y', Nat.gcd_mul_left,
        gcd_mul_of_coprime_pairs hab hxy']
    rw [h1, h2, h3]
    ring

end PaperLib.Nat

namespace PaperLib.Int

/-- Largest natural divisor of `b.natAbs` that is coprime to `a.natAbs`. -/
def coprimePart (a b : ℤ) : ℕ :=
  PaperLib.Nat.coprimePart a.natAbs b.natAbs

lemma coprimePart_def (a b : ℤ) :
    coprimePart a b = PaperLib.Nat.coprimePart a.natAbs b.natAbs := by
  rw [coprimePart]

@[simp]
lemma coprimePart_zero_right (a : ℤ) : coprimePart a 0 = 0 := by
  simp [coprimePart_def, PaperLib.Nat.coprimePart_def]

/-- Divisibility `(PaperLib.Int.coprimePart a b : ℤ) ∣ b` for `b ≠ 0`. -/
lemma coprimePart_dvd {a b : ℤ} (hb : b ≠ 0) : (coprimePart a b : ℤ) ∣ b :=
  Int.natCast_dvd.mpr (PaperLib.Nat.coprimePart_dvd (Int.natAbs_ne_zero.mpr hb))

/-- Coprimality `Nat.Coprime (PaperLib.Int.coprimePart a b) a.natAbs` for `b ≠ 0`. -/
lemma coprime_coprimePart {a b : ℤ} (hb : b ≠ 0) :
    Nat.Coprime (coprimePart a b) a.natAbs :=
  PaperLib.Nat.coprime_coprimePart (Int.natAbs_ne_zero.mpr hb)

/-- Strict positivity `0 < PaperLib.Int.coprimePart a b` for `b ≠ 0`. -/
lemma coprimePart_pos {a b : ℤ} (hb : b ≠ 0) : 0 < coprimePart a b :=
  PaperLib.Nat.coprimePart_pos (Int.natAbs_ne_zero.mpr hb)

/-- Reduction of `Int.gcd a (c * x - b) = 1` to
`Int.gcd (PaperLib.Int.coprimePart c a) (c * x - b) = 1` when `a ≠ 0` and `Int.gcd b c = 1`. -/
lemma gcd_sub_eq_one_iff_coprimePart {a b c x : ℤ} (ha : a ≠ 0) (hbc : Int.gcd b c = 1) :
    Int.gcd a (c * x - b) = 1 ↔ Int.gcd (coprimePart c a : ℤ) (c * x - b) = 1 := by
  have ha_abs : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  change Nat.Coprime a.natAbs (c * x - b).natAbs ↔
    Nat.Coprime (PaperLib.Nat.coprimePart c.natAbs a.natAbs) (c * x - b).natAbs
  constructor
  · intro h
    exact h.coprime_dvd_left (PaperLib.Nat.coprimePart_dvd ha_abs)
  · intro h
    refine Nat.coprime_of_dvd fun p hp hpa hpcxb ↦ ?_
    have hpc : ¬ p ∣ c.natAbs := by
      intro hpc_dvd
      have hpc_int : (p : ℤ) ∣ c := Int.natCast_dvd.mpr hpc_dvd
      have hpcxb_int : (p : ℤ) ∣ c * x - b := Int.natCast_dvd.mpr hpcxb
      have hpb_int : (p : ℤ) ∣ b := by
        have hsub : (p : ℤ) ∣ c * x - (c * x - b) :=
          dvd_sub (Int.dvd_mul_of_dvd_left hpc_int) hpcxb_int
        simpa using hsub
      have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp hpb_int
      have hgcd : p ∣ Int.gcd b c := Nat.dvd_gcd hpb hpc_dvd
      rw [hbc] at hgcd
      exact hp.ne_one (Nat.dvd_one.mp hgcd)
    have hpE : p ∣ PaperLib.Nat.coprimePart c.natAbs a.natAbs :=
      (PaperLib.Nat.prime_dvd_coprimePart_iff hp ha_abs).mpr ⟨hpa, hpc⟩
    have hgcd_div :
        p ∣ Nat.gcd (PaperLib.Nat.coprimePart c.natAbs a.natAbs) (c * x - b).natAbs :=
      Nat.dvd_gcd hpE hpcxb
    rw [h] at hgcd_div
    exact hp.not_dvd_one hgcd_div

/-- Injectivity of `k ↦ c * k - b` modulo `a` on `[0, a)` whenever `Int.gcd a c = 1`. -/
theorem modEq_sub_mul_of_coprime {a b c : ℤ} (hac : Int.gcd a c = 1)
    {k l : ℤ} (hk0 : 0 ≤ k) (hka : k < a) (hl0 : 0 ≤ l) (hla : l < a)
    (hmod : c * k - b ≡ c * l - b [ZMOD a]) : k = l := by
  have hdvd_rev : a ∣ c * l - b - (c * k - b) := Int.modEq_iff_dvd.mp hmod
  have hdvd : a ∣ c * (k - l) := by
    obtain ⟨q, hq⟩ := hdvd_rev
    refine ⟨-q, ?_⟩
    linear_combination -hq
  have hdvd_kl : a ∣ k - l := by
    have hcop : Nat.Coprime a.natAbs c.natAbs := hac
    have ha_pos : 0 ≤ a := by omega
    have hdvd_nat : a.natAbs ∣ c.natAbs * (k - l).natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg ha_pos] using hdvd)
    have hdvd_abs : (a.natAbs : ℤ) ∣ k - l :=
      Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hdvd_nat)
    rwa [Int.natAbs_of_nonneg ha_pos] at hdvd_abs
  obtain ⟨q, hq⟩ := hdvd_kl
  have hlt1 : -a < k - l := by omega
  have hlt2 : k - l < a := by omega
  rw [hq] at hlt1 hlt2
  have ha_pos : 0 < a := by omega
  have hq_lt1 : -1 < q := by nlinarith
  have hq_lt2 : q < 1 := by nlinarith
  have hq0 : q = 0 := by omega
  rw [hq0, mul_zero] at hq
  omega

/-- Bijectivity of `k ↦ (c * k - b) % a` on `Set.Ico (0 : ℤ) a` whenever `a > 0` and
`Int.gcd a c = 1`. -/
theorem bijOn_emod_sub_mul_of_coprime {a b c : ℤ} (ha : 0 < a) (hac : Int.gcd a c = 1) :
    Set.BijOn (fun k : ℤ ↦ (c * k - b) % a) (Set.Ico 0 a) (Set.Ico 0 a) := by
  refine ⟨fun k _ ↦ ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩,
    fun k hk l hl hkl ↦ modEq_sub_mul_of_coprime hac hk.1 hk.2 hl.1 hl.2 hkl,
    fun r hr ↦ ?_⟩
  let u : ℤ := Int.gcdB a c
  have hbez : a * Int.gcdA a c + c * u = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    rw [hac, Nat.cast_one] at h
    exact h.symm
  let k : ℤ := (u * (r + b)) % a
  refine ⟨k, ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩, ?_⟩
  have hk_div : u * (r + b) = k + a * (u * (r + b) / a) := by
    simpa [k, add_comm] using (Int.emod_add_mul_ediv (u * (r + b)) a).symm
  have hlin : c * k - b = r + a * (-(r + b) * Int.gcdA a c - c * (u * (r + b) / a)) := by
    linear_combination -c * hk_div + (r + b) * hbez
  dsimp only
  rw [hlin, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]

/-- Given `a ≠ 0`, `Int.gcd b c = 1`, and any integers `u, v` solving
`c * u + (coprimePart c a : ℤ) * v = 1`, setting `x = 1 + b * u` gives
`Int.gcd a (c * x - b) = 1`. -/
theorem gcd_mul_one_add_mul_sub_eq_one {a b c u v : ℤ} (ha : a ≠ 0) (hbc : Int.gcd b c = 1)
    (huv : c * u + (coprimePart c a : ℤ) * v = 1) :
    Int.gcd a (c * (1 + b * u) - b) = 1 := by
  rw [gcd_sub_eq_one_iff_coprimePart ha hbc]
  let E_nat := coprimePart c a
  let E : ℤ := (E_nat : ℤ)
  have hcop : Nat.Coprime E_nat c.natAbs := coprime_coprimePart ha
  have hident : c * (1 + b * u) - b = c - b * v * E := by
    change c * (1 + b * u) - b = c - b * v * (coprimePart c a : ℤ)
    linear_combination b * huv
  change Nat.Coprime E_nat (c * (1 + b * u) - b).natAbs
  rw [hident]
  refine Nat.coprime_of_dvd fun p hp hpE hpc ↦ ?_
  have hpE_int : (p : ℤ) ∣ E := Int.natCast_dvd.mpr hpE
  have hpc_int : (p : ℤ) ∣ c - b * v * E := Int.natCast_dvd.mpr hpc
  have hpc' : (p : ℤ) ∣ c := by
    have hadd : (p : ℤ) ∣ (c - b * v * E) + b * v * E :=
      dvd_add hpc_int (Int.dvd_mul_of_dvd_right hpE_int)
    simpa using hadd
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpE (Int.natCast_dvd.mp hpc'))

/-- Explicit Bézout witness `x = 1 + b * Int.gcdA c (PaperLib.Int.coprimePart c a)` satisfying
`Int.gcd a (c * x - b) = 1` whenever `a ≠ 0` and `Int.gcd b c = 1`. -/
theorem gcd_mul_one_add_mul_gcdA_sub_eq_one {a b c : ℤ} (ha : a ≠ 0) (hbc : Int.gcd b c = 1) :
    Int.gcd a (c * (1 + b * Int.gcdA c (coprimePart c a)) - b) = 1 := by
  let E : ℤ := (coprimePart c a : ℤ)
  have hcop : Nat.Coprime (coprimePart c a) c.natAbs := coprime_coprimePart ha
  have hgcd1 : Int.gcd c E = 1 := by simpa [Int.gcd, E, Int.natAbs_natCast] using hcop.symm
  have hbez : c * Int.gcdA c E + E * Int.gcdB c E = 1 := by
    have h := (Int.gcd_eq_gcd_ab c E).symm
    rwa [hgcd1, Nat.cast_one] at h
  exact gcd_mul_one_add_mul_sub_eq_one ha hbc hbez

/-- Coprimality of `a * d - b * c` and `c * x + d * y` whenever `Int.gcd c d = 1` and
`a * x + b * y = 1`. -/
theorem gcd_det_mul_add_eq_one {a b c d x y : ℤ}
    (hcd : Int.gcd c d = 1) (hxy : a * x + b * y = 1) :
    Int.gcd (a * d - b * c) (c * x + d * y) = 1 := by
  let u := Int.gcdA c d
  let v := Int.gcdB c d
  have h2 : c * u + d * v = 1 := by
    have h := Int.gcd_eq_gcd_ab c d
    rw [hcd, Nat.cast_one] at h
    exact h.symm
  have hcomb : (a * d - b * c) * (x * v - y * u) +
      (a * u + b * v) * (c * x + d * y) = 1 := by
    calc
      (a * d - b * c) * (x * v - y * u) + (a * u + b * v) * (c * x + d * y) =
          (a * x + b * y) * (c * u + d * v) := by ring
      _ = 1 * 1 := by rw [hxy, h2]
      _ = 1 := one_mul 1
  change Nat.Coprime (a * d - b * c).natAbs (c * x + d * y).natAbs
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
  have hdvd1 : (p : ℤ) ∣ (a * d - b * c) * (x * v - y * u) +
      (a * u + b * v) * (c * x + d * y) :=
    dvd_add (Int.dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hp1))
      (Int.dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hp2))
  rw [hcomb] at hdvd1
  exact hp.not_dvd_one (Int.natCast_dvd.mp hdvd1)

/-- Coprimality of `a * d - b * c` and `c * Int.gcdA a b + d * Int.gcdB a b` whenever
`Int.gcd a b = 1` and `Int.gcd c d = 1`. -/
theorem gcd_det_mul_gcdA_add_gcdB {a b c d : ℤ}
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1) :
    Int.gcd (a * d - b * c) (c * Int.gcdA a b + d * Int.gcdB a b) = 1 := by
  have h1 : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [hab, Nat.cast_one] at h
    exact h.symm
  exact gcd_det_mul_add_eq_one hcd h1

/-- Integer multiplicative GCD identity `Int.gcd (a * x) (b * y) * Int.gcd x y =
Int.gcd (a * x) y * Int.gcd x (b * y)` for coprime `a` and `b`. -/
theorem gcd_mul_left_mul_right {a b x y : ℤ} (hab : Int.gcd a b = 1) :
    Int.gcd (a * x) (b * y) * Int.gcd x y = Int.gcd (a * x) y * Int.gcd x (b * y) := by
  simpa [Int.gcd, Int.natAbs_mul] using PaperLib.Nat.gcd_mul_left_mul_right hab

private lemma gcd_add_mul_left_eq {a b x y : ℤ} :
    Int.gcd (a * x + b * y) y = Int.gcd (a * x) y := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : (Int.gcd (a * x + b * y) y : ℤ) ∣ a * x + b * y := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd (a * x + b * y) y : ℤ) ∣ y := Int.gcd_dvd_right _ _
    have hsub : (Int.gcd (a * x + b * y) y : ℤ) ∣ (a * x + b * y) - b * y :=
      dvd_sub h1 (Int.dvd_mul_of_dvd_right h2)
    rw [add_sub_cancel_right] at hsub
    exact Int.natCast_dvd.mp hsub
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : (Int.gcd (a * x) y : ℤ) ∣ a * x := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd (a * x) y : ℤ) ∣ y := Int.gcd_dvd_right _ _
    have hadd : (Int.gcd (a * x) y : ℤ) ∣ a * x + b * y :=
      dvd_add h1 (Int.dvd_mul_of_dvd_right h2)
    exact Int.natCast_dvd.mp hadd

/-- Divisibility `Int.gcd (a * x + b * y) (c * y) ∣ (a * c).natAbs` for coprime `x, y`. -/
theorem gcd_add_mul_dvd_mul {a b c x y : ℤ} (hxy : Int.gcd x y = 1) :
    Int.gcd (a * x + b * y) (c * y) ∣ (a * c).natAbs := by
  rw [Int.natAbs_mul]
  by_cases hy : y = 0
  · subst hy
    rw [mul_zero, mul_zero, add_zero, Int.gcd_zero_right]
    rw [Int.gcd_zero_right] at hxy
    rw [Int.natAbs_mul, hxy, mul_one]
    exact dvd_mul_right a.natAbs c.natAbs
  · let g := Int.gcd a y
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h ↦
      hy (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2)
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a y
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_right a y
    have hay' : Int.gcd a' y' = 1 := by
      have hmul : g * Int.gcd a' y' = g * 1 := by
        change g * Nat.gcd a'.natAbs y'.natAbs = g * 1
        rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast g, ← Int.natAbs_mul, ← ha',
          ← Int.natAbs_mul, ← hy', mul_one]
        rfl
      exact Nat.mul_left_cancel hg_pos hmul
    have hxy' : Int.gcd x y' = 1 := by
      have hy'_dvd : y'.natAbs ∣ y.natAbs := by
        rw [hy', Int.natAbs_mul]
        exact dvd_mul_left y'.natAbs g
      exact Nat.Coprime.coprime_dvd_right hy'_dvd hxy
    have hM_y' : Int.gcd (a' * x + b * y') y' = 1 := by
      rw [gcd_add_mul_left_eq]
      change Nat.gcd (a' * x).natAbs y'.natAbs = 1
      rw [Int.natAbs_mul]
      exact (Nat.Coprime.mul_left hay' hxy').gcd_eq_one
    have hM_cy' : Int.gcd (a' * x + b * y') (c * y') = Int.gcd (a' * x + b * y') c := by
      change Nat.gcd (a' * x + b * y').natAbs (c * y').natAbs =
        Nat.gcd (a' * x + b * y').natAbs c.natAbs
      rw [Int.natAbs_mul, mul_comm c.natAbs y'.natAbs,
        Nat.gcd_comm (a' * x + b * y').natAbs,
        Nat.Coprime.gcd_mul_left_cancel c.natAbs (Nat.Coprime.symm hM_y'),
        Nat.gcd_comm]
    have hfactor : Int.gcd (a * x + b * y) (c * y) = g * Int.gcd (a' * x + b * y') (c * y') := by
      have h1 : a * x + b * y = (g : ℤ) * (a' * x + b * y') := by
        calc
          a * x + b * y = ((g : ℤ) * a') * x + b * ((g : ℤ) * y') := by rw [← ha', ← hy']
          _ = (g : ℤ) * (a' * x + b * y') := by ring
      have h2 : c * y = (g : ℤ) * (c * y') := by
        calc
          c * y = c * ((g : ℤ) * y') := by rw [← hy']
          _ = (g : ℤ) * (c * y') := by ring
      change Nat.gcd (a * x + b * y).natAbs (c * y).natAbs =
        g * Nat.gcd (a' * x + b * y').natAbs (c * y').natAbs
      rw [h1, h2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    rw [hfactor, hM_cy']
    exact mul_dvd_mul (Int.natCast_dvd.mp (Int.gcd_dvd_left a y))
      (Int.natCast_dvd.mp (Int.gcd_dvd_right (a' * x + b * y') c))

/-- For `a > 0`, `c > 0`, `Nat.Coprime (Int.gcd a b) c.natAbs`, `k ≠ 0`, `Int.gcd k c = 1`,
and any `u : ℤ` satisfying `(c / g) * u ≡ 1 [ZMOD PaperLib.Int.coprimePart (c / g) (a * k)]`
where `g = Int.gcd b c`, setting `l = 1 + (b / g) * k * u`, `x = c * l - b * k`, and `y = a * k`
yields `Int.gcd x y = 1` and `Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs`. -/
theorem gcd_add_mul_eq_mul_of_modEq {a b c k u : ℤ} (ha : 0 < a) (hc : 0 < c)
    (habc : Nat.Coprime (Int.gcd a b) c.natAbs) (hk : k ≠ 0) (hkc : Int.gcd k c = 1)
    (hu : (c / (Int.gcd b c : ℤ)) * u ≡ 1
      [ZMOD (coprimePart (c / (Int.gcd b c : ℤ)) (a * k) : ℤ)]) :
    let g : ℤ := Int.gcd b c
    let b' : ℤ := b / g
    let l : ℤ := 1 + b' * k * u
    let x : ℤ := c * l - b * k
    let y : ℤ := a * k
    Int.gcd x y = 1 ∧ Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs := by
  intro g b' l x y
  let c' : ℤ := c / g
  have hg_pos_nat : 0 < Int.gcd b c := Nat.pos_of_ne_zero fun h ↦
    hc.ne' (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).2)
  have hg_pos : (0 : ℤ) < g := Int.natCast_pos.mpr hg_pos_nat
  obtain ⟨b0, hb0⟩ := Int.gcd_dvd_left b c
  obtain ⟨c0, hc0⟩ := Int.gcd_dvd_right b c
  have hb'_eq : b' = b0 := by
    dsimp [b']
    rw [hb0]
    exact Int.mul_ediv_cancel_left b0 hg_pos.ne'
  have hc'_eq : c' = c0 := by
    dsimp [c']
    rw [hc0]
    exact Int.mul_ediv_cancel_left c0 hg_pos.ne'
  have hbc' : Int.gcd b' c' = 1 := by
    have hmul : Int.gcd b c * Int.gcd b0 c0 = Int.gcd b c * 1 := by
      change Int.gcd b c * Nat.gcd b0.natAbs c0.natAbs = Int.gcd b c * 1
      rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast (Int.gcd b c), ← Int.natAbs_mul, ← hb0,
        ← Int.natAbs_mul, ← hc0, mul_one]
      rfl
    rw [hb'_eq, hc'_eq]
    exact Nat.mul_left_cancel hg_pos_nat hmul
  have hak_ne : a * k ≠ 0 := mul_ne_zero ha.ne' hk
  have hb'k_c' : Int.gcd (b' * k) c' = 1 := by
    have hkc' : Int.gcd k c' = 1 := by
      have hc'_dvd : c'.natAbs ∣ c.natAbs := by
        rw [hc'_eq, hc0, Int.natAbs_mul]
        exact dvd_mul_left c0.natAbs (Int.gcd b c)
      exact Nat.Coprime.coprime_dvd_right hc'_dvd hkc
    change Nat.gcd (b' * k).natAbs c'.natAbs = 1
    rw [Int.natAbs_mul]
    exact (Nat.Coprime.mul_left hbc' hkc').gcd_eq_one
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hu
  have huv : c' * u + (coprimePart c' (a * k) : ℤ) * v = 1 := by
    dsimp [c']
    linear_combination -hv
  have hcop_ak : Int.gcd (a * k) (c' * l - b' * k) = 1 := by
    simpa [l, mul_assoc] using gcd_mul_one_add_mul_sub_eq_one hak_ne hb'k_c' huv
  have hx_eq : x = g * (c' * l - b' * k) := by
    have h1 : c = g * c' := by rw [hc'_eq, hc0]
    have h2 : b = g * b' := by rw [hb'_eq, hb0]
    change c * l - b * k = g * (c' * l - b' * k)
    rw [h1, h2]
    ring
  have hg_ak : Int.gcd g (a * k) = 1 := by
    have hga : Nat.Coprime g.natAbs a.natAbs := by
      have hg_dvd_b : g.natAbs ∣ b.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_left b c)
      have hg_dvd_c : g.natAbs ∣ c.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_right b c)
      refine Nat.coprime_of_dvd fun p hp hpg hpa ↦ ?_
      have hpgab : p ∣ Int.gcd a b := Nat.dvd_gcd hpa (dvd_trans hpg hg_dvd_b)
      exact hp.not_dvd_one (habc ▸ Nat.dvd_gcd hpgab (dvd_trans hpg hg_dvd_c))
    have hgk : Nat.Coprime g.natAbs k.natAbs := by
      have hg_dvd_c : g.natAbs ∣ c.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_right b c)
      exact Nat.Coprime.coprime_dvd_left hg_dvd_c (Nat.Coprime.symm hkc)
    simpa [Int.gcd, Int.natAbs_natCast, Int.natAbs_mul] using Nat.Coprime.mul_right hga hgk
  have hxy : Int.gcd x y = 1 := by
    rw [hx_eq]
    have hmul_cop : Nat.Coprime (g * (c' * l - b' * k)).natAbs (a * k).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.Coprime.mul_left hg_ak (Nat.Coprime.symm hcop_ak)
    exact hmul_cop.gcd_eq_one
  have hlk : Int.gcd l k = 1 := by
    have hident : 1 * l + (-(b' * u)) * k = 1 := by
      dsimp [l]
      ring
    refine Nat.coprime_of_dvd fun p hp hpl hpk ↦ ?_
    have hdvd1 : (p : ℤ) ∣ 1 * l + (-(b' * u)) * k :=
      dvd_add (Int.dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpl))
        (Int.dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpk))
    rw [hident] at hdvd1
    exact hp.not_dvd_one (Int.natCast_dvd.mp hdvd1)
  have hmax : Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs := by
    have haxby : a * x + b * y = (a * c) * l := by
      change a * (c * l - b * k) + b * (a * k) = (a * c) * l
      ring
    have hcy : c * y = (a * c) * k := by
      change c * (a * k) = (a * c) * k
      ring
    change Nat.gcd (a * x + b * y).natAbs (c * y).natAbs = (a * c).natAbs
    rw [haxby, hcy, Int.natAbs_mul (a * c) l, Int.natAbs_mul (a * c) k, Nat.gcd_mul_left]
    change (a * c).natAbs * Int.gcd l k = (a * c).natAbs
    rw [hlk, mul_one]
  exact ⟨hxy, hmax⟩

/-- Explicit Bézout witness achieving `Int.gcd x y = 1` and
`Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs` for `a > 0`, `c > 0`,
`Int.gcd (Int.gcd a b) c.natAbs = 1`, `k ≠ 0`, and `Int.gcd k c = 1`. -/
theorem gcd_add_mul_eq_mul {a b c k : ℤ} (ha : 0 < a) (hc : 0 < c)
    (habc : Nat.Coprime (Int.gcd a b) c.natAbs) (hk : k ≠ 0) (hkc : Int.gcd k c = 1) :
    let g : ℤ := Int.gcd b c
    let c' : ℤ := c / g
    let b' : ℤ := b / g
    let l : ℤ := 1 + b' * k * Int.gcdA c' (coprimePart c' (a * k))
    let x : ℤ := c * l - b * k
    let y : ℤ := a * k
    Int.gcd x y = 1 ∧ Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs := by
  let c' : ℤ := c / (Int.gcd b c : ℤ)
  let E : ℤ := (coprimePart c' (a * k) : ℤ)
  have hcop : Nat.Coprime (coprimePart c' (a * k)) c'.natAbs :=
    coprime_coprimePart (mul_ne_zero ha.ne' hk)
  have hgcd1 : Int.gcd c' E = 1 := by simpa [Int.gcd, E, Int.natAbs_natCast] using hcop.symm
  have hbez : c' * Int.gcdA c' E + E * Int.gcdB c' E = 1 := by
    have h := (Int.gcd_eq_gcd_ab c' E).symm
    rwa [hgcd1, Nat.cast_one] at h
  have hu : c' * Int.gcdA c' E ≡ 1 [ZMOD E] :=
    Int.modEq_iff_dvd.mpr ⟨Int.gcdB c' E, by linear_combination -hbez⟩
  exact gcd_add_mul_eq_mul_of_modEq ha hc habc hk hkc hu

end PaperLib.Int
