module

public import PaperLib.RingTheory.RootsOfUnity.VanishingSum

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Composite Vanishing Sums and the Lam--Leung Theorem

This module proves the general Lam--Leung vanishing sum theorem characterizing the lengths of
vanishing sums of $n$-th roots of unity over arbitrary characteristic-zero integral domains,
extending the prime-power and minimal-length results of
`PaperLib.RingTheory.RootsOfUnity.VanishingSum` to arbitrary composite orders:

1. **Sylvester two-prime Frobenius threshold**: if $p$ and $q$ are distinct primes dividing $n$,
   every weight $s \ge (p - 1)(q - 1)$ lies in `rootsOfUnity.vanishingWeightSubmonoid n`
   (`rootsOfUnity.mem_vanishingWeightSubmonoid_of_le_mul_pred`), and when $2 \mid n$ and $q$ is an
   odd prime dividing $n$, every weight $s \ge q$ lies in `rootsOfUnity.vanishingWeightSubmonoid n`
   (`rootsOfUnity.mem_vanishingWeightSubmonoid_of_two_dvd_of_odd_prime_dvd`).
2. **Asymmetric vanishing bound at odd squarefree orders**: for an odd squarefree integer $m$ whose
   two smallest prime divisors are $p_1 < p_2$ and a primitive $m$-th root of unity $\eta$ in a
   characteristic-zero integral domain $R$, any equality $\sum_{i = 0}^{s_1 - 1} \eta^{e_1(i)} =
   \sum_{j = 0}^{s_2 - 1} \eta^{e_2(j)}$ between nonempty power sums sharing no common $m$-th root
   of unity satisfies $(p_1 - 1)(p_2 - 1) \le (p_2 - 1) s_1 + s_2$
   (`IsPrimitiveRoot.mul_pred_le_of_sum_pow_eq_sum_pow`).
3. **General Lam--Leung vanishing sum theorem**: over any characteristic-zero integral domain $R$
   and any $n \ne 0$, a primitive $n$-th root of unity $\zeta \in R$ admits a vanishing sum of
   powers of length $s$ if and only if $s \in \mathrm{rootsOfUnity.vanishingWeightSubmonoid}\; n$
   (`IsPrimitiveRoot.mem_vanishingWeightSubmonoid_of_sum_pow_eq_zero`,
   `IsPrimitiveRoot.exists_sum_pow_eq_zero_iff_mem_vanishingWeightSubmonoid`,
   `IsPrimitiveRoot.vanishing_sum_tfae`), and every vanishing sum of $s$ $n$-th roots of unity in
   $R$ has length $s \in \mathrm{rootsOfUnity.vanishingWeightSubmonoid}\; n$
   (`rootsOfUnity.mem_vanishingWeightSubmonoid_of_sum_eq_zero`,
   `rootsOfUnity.sum_ne_zero_of_notMem_vanishingWeightSubmonoid`).
4. **Composite non-vacuity and Frobenius-gap sharpness witnesses**: at $n = 6$, an explicit
   $5$-term power sum $\sum_{i = 0}^4 \zeta^{e_i} = 0$ realizes the mixed weight $5 = 2 + 3$ not
   divisible by any single prime factor of $6$ (`IsPrimitiveRoot.sum_pow_six_five_eq_zero`), while
   at $n = 15$ and $n = 35$, no $7$-term sum of $15$-th roots of unity and no $6$-term sum of
   $35$-th roots of unity can vanish in characteristic zero despite $7 > (15).\mathrm{minFac} = 3$
   and $6 > (35).\mathrm{minFac} = 5$ (`rootsOfUnity.sum_ne_zero_fifteen_seven`,
   `rootsOfUnity.sum_ne_zero_thirtyFive_six`).

## Main declarations

- `rootsOfUnity.mem_vanishingWeightSubmonoid_of_le_mul_pred`,
  `rootsOfUnity.mem_vanishingWeightSubmonoid_of_two_dvd_of_odd_prime_dvd`: Sylvester two-prime
  Frobenius threshold and even-composite threshold for `rootsOfUnity.vanishingWeightSubmonoid`.
- `IsPrimitiveRoot.mul_pred_le_of_sum_pow_eq_sum_pow`: asymmetric weight inequality
  $(p_1 - 1)(p_2 - 1) \le (p_2 - 1) s_1 + s_2$ for disjoint-term power-sum equalities at odd
  squarefree orders.
- `IsPrimitiveRoot.mem_vanishingWeightSubmonoid_of_sum_pow_eq_zero`,
  `IsPrimitiveRoot.sum_pow_ne_zero_of_notMem_vanishingWeightSubmonoid`,
  `IsPrimitiveRoot.exists_sum_pow_eq_zero_iff_mem_vanishingWeightSubmonoid`,
  `IsPrimitiveRoot.vanishing_sum_tfae`: the Lam--Leung vanishing sum characterization and
  cyclotomic `List.TFAE` equivalence for primitive $n$-th roots of unity in characteristic zero.
- `rootsOfUnity.mem_vanishingWeightSubmonoid_of_sum_eq_zero`,
  `rootsOfUnity.sum_ne_zero_of_notMem_vanishingWeightSubmonoid`: weight membership and nonvanishing
  criteria for general sums of $n$-th roots of unity in characteristic-zero integral domains.
- `IsPrimitiveRoot.sum_pow_six_five_eq_zero`, `rootsOfUnity.sum_ne_zero_fifteen_seven`,
  `rootsOfUnity.sum_ne_zero_thirtyFive_six`: explicit composite vanishing witness at $n = 6$ and
  Frobenius-gap nonvanishing witnesses at $n = 15$ and $n = 35$.

## References

* Ronan Egan, Pádraig Ó Catháin, *On complete morphisms of Butson Hadamard matrices*,
  arXiv:2610.28394 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SylvesterFrobenius

namespace rootsOfUnity

/-- Sylvester two-prime Frobenius threshold for `rootsOfUnity.vanishingWeightSubmonoid`: if $p$ and
$q$ are distinct primes dividing $n$, then every natural number $s \ge (p - 1)(q - 1)$ belongs to
`rootsOfUnity.vanishingWeightSubmonoid` at $n$. -/
theorem mem_vanishingWeightSubmonoid_of_le_mul_pred {n p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hs : (p - 1) * (q - 1) ≤ s) :
    s ∈ vanishingWeightSubmonoid n := by
  have hqp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hpq.symm
  let f : Fin q → Fin q := fun x ↦ ⟨(x.val * p) % q, Nat.mod_lt _ hq.pos⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' := Nat.ModEq.cancel_right_of_coprime hqp (Fin.ext_iff.mp hab)
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hab'
    exact Fin.ext hab'
  obtain ⟨r, hr⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2 ⟨s % q, Nat.mod_lt _ hq.pos⟩
  have hmod : r.val * p ≡ s [MOD q] := Fin.ext_iff.mp hr
  have hrp_bound : r.val * p ≤ s + (q - 1) := by
    calc
      r.val * p ≤ (q - 1) * p := Nat.mul_le_mul_right p (Nat.le_sub_one_of_lt r.isLt)
      _ = (p - 1 + 1) * (q - 1) := by rw [Nat.sub_add_cancel hp.pos, mul_comm]
      _ = (p - 1) * (q - 1) + (q - 1) := by rw [add_mul, one_mul]
      _ ≤ s + (q - 1) := Nat.add_le_add_right hs (q - 1)
  have hrp_le : r.val * p ≤ s := by
    by_contra! hlt
    have hdvd : q ∣ r.val * p - s := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
    have hq_le : q ≤ r.val * p - s := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    have hp2 : 2 ≤ q := hq.two_le
    omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hrp_le).mp hmod
  rw [mul_comm q k] at hk
  have hs_eq : s = r.val * p + k * q := by omega
  rw [hs_eq]
  exact add_mem (mul_mem_vanishingWeightSubmonoid_of_prime_dvd r.val hp hpn)
    (mul_mem_vanishingWeightSubmonoid_of_prime_dvd k hq hqn)

/-- If $2 \mid n$ and $q$ is an odd prime dividing $n$, then every natural number $s \ge q$ belongs
to `rootsOfUnity.vanishingWeightSubmonoid` at $n$. -/
theorem mem_vanishingWeightSubmonoid_of_two_dvd_of_odd_prime_dvd {n q s : ℕ} (h2 : 2 ∣ n)
    (hq : q.Prime) (hodd : Odd q) (hqn : q ∣ n) (hs : q ≤ s) :
    s ∈ vanishingWeightSubmonoid n := by
  have h2q : 2 ≠ q := by rintro rfl; rcases hodd with ⟨k, hk⟩; omega
  exact mem_vanishingWeightSubmonoid_of_le_mul_pred Nat.prime_two hq h2q h2 hqn (by omega)

end rootsOfUnity

end SylvesterFrobenius

section InternalLamLeungHelpers

namespace IsPrimitiveRoot

private def posPart (z : ℤ) : ℕ := (max z 0).natAbs

private def negPart (z : ℤ) : ℕ := (max (-z) 0).natAbs

private def posWt {m : ℕ} (D : Fin m → ℤ) : ℕ := ∑ x : Fin m, posPart (D x)

private def negWt {m : ℕ} (D : Fin m → ℤ) : ℕ := ∑ x : Fin m, negPart (D x)

private def vecWt {m : ℕ} (g : Fin m → ℕ) : ℕ := ∑ x : Fin m, g x

private def evalRoot {R : Type*} [CommRing R] {m : ℕ} (η : R) (D : Fin m → ℤ) : R :=
  ∑ x : Fin m, (D x : R) * η ^ x.val

private def modHist {n s : ℕ} (e : Fin s → ℕ) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin s ↦ e i % n = x.val)).card

private lemma natCast_posPart_sub_negPart (z : ℤ) :
    (posPart z : ℤ) - (negPart z : ℤ) = z := by
  simp only [posPart, negPart]; omega

private lemma posPart_eq_zero_iff {z : ℤ} : posPart z = 0 ↔ z ≤ 0 := by
  simp only [posPart, Int.natAbs_eq_zero]; omega

private lemma negPart_eq_zero_iff {z : ℤ} : negPart z = 0 ↔ 0 ≤ z := by
  simp only [negPart, Int.natAbs_eq_zero]; omega

private lemma natCast_posWt_sub_negWt {m : ℕ} (D : Fin m → ℤ) :
    (posWt D : ℤ) - (negWt D : ℤ) = ∑ x : Fin m, D x := by
  simp only [posWt, negWt, Nat.cast_sum, ← Finset.sum_sub_distrib, natCast_posPart_sub_negPart]

private lemma posWt_eq_zero_iff {m : ℕ} {D : Fin m → ℤ} :
    posWt D = 0 ↔ ∀ x : Fin m, D x ≤ 0 := by
  simp only [posWt, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    posPart_eq_zero_iff]

private lemma negWt_eq_zero_iff {m : ℕ} {D : Fin m → ℤ} :
    negWt D = 0 ↔ ∀ x : Fin m, 0 ≤ D x := by
  simp only [negWt, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    negPart_eq_zero_iff]

private lemma posWt_sub_bounds_of_posWt_eq_zero {m : ℕ} {D₁ D₂ : Fin m → ℤ}
    (h₂ : posWt D₂ = 0) :
    posWt D₁ ≤ posWt (D₁ - D₂) ∧ posWt (D₁ - D₂) ≤ posWt D₁ + negWt D₂ ∧
      negWt (D₁ - D₂) ≤ negWt D₁ := by
  have hle : ∀ x : Fin m, D₂ x ≤ 0 := posWt_eq_zero_iff.mp h₂
  refine ⟨Finset.sum_le_sum fun x _ ↦ ?_, (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
    Finset.sum_add_distrib, Finset.sum_le_sum fun x _ ↦ ?_⟩
  · have := hle x; simp only [posPart, Pi.sub_apply]; omega
  · have := hle x; simp only [posPart, negPart, Pi.sub_apply]; omega
  · have := hle x; simp only [negPart, Pi.sub_apply]; omega

private lemma evalRoot_neg {R : Type*} [CommRing R] {m : ℕ} (η : R) (D : Fin m → ℤ) :
    evalRoot η (-D) = -evalRoot η D := by simp [evalRoot, ← Finset.sum_neg_distrib]

private lemma evalRoot_sub {R : Type*} [CommRing R] {m : ℕ} (η : R) (D₁ D₂ : Fin m → ℤ) :
    evalRoot η (D₁ - D₂) = evalRoot η D₁ - evalRoot η D₂ := by
  simp only [evalRoot, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma vecWt_pos_of_evalRoot_ne_zero {R : Type*} [CommRing R] {m : ℕ} {η : R}
    {g : Fin m → ℕ} (hne : evalRoot η (fun x : Fin m ↦ (g x : ℤ)) ≠ 0) : 1 ≤ vecWt g := by
  by_contra! hw0
  have hg0 : g = 0 := by
    ext x
    have hle : g x ≤ vecWt g := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    change g x = 0; omega
  exact hne (by simp [hg0, evalRoot])

private lemma exists_sum_pow_eq_evalRoot_natCast {R : Type*} [CommRing R] {m : ℕ} (η : R)
    (g : Fin m → ℕ) :
    ∃ e : Fin (vecWt g) → ℕ, ∑ i : Fin (vecWt g), η ^ e i =
      evalRoot η (fun x : Fin m ↦ (g x : ℤ)) := by
  have hcard : Fintype.card (Fin (vecWt g)) = Fintype.card (Σ x : Fin m, Fin (g x)) :=
    (Fintype.card_fin (vecWt g)).trans (by simp [vecWt])
  let equiv := Fintype.equivOfCardEq hcard
  refine ⟨fun i ↦ (equiv i).1.val, ?_⟩
  rw [equiv.sum_comp (fun p : Σ x : Fin m, Fin (g x) ↦ η ^ p.1.val), Fintype.sum_sigma]
  simp [evalRoot]

private lemma vecWt_modHist {n s : ℕ} (hn : 0 < n) (e : Fin s → ℕ) :
    vecWt (modHist (n := n) e) = s := by
  let f : Fin s → Fin n := fun i ↦ ⟨e i % n, Nat.mod_lt _ hn⟩
  have hfib : ∀ x : Fin n, modHist e x = (Finset.univ.filter (fun i : Fin s ↦ f i = x)).card :=
    fun x ↦ by simp only [modHist, f, Fin.ext_iff]
  simp only [vecWt, hfib]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ) (t := Finset.univ) (fun i _ ↦ Finset.mem_univ (f i))
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum.symm

private lemma evalRoot_modHist {R : Type*} [CommRing R] {n s : ℕ} (hn : 0 < n) {ζ : R}
    (hζn : ζ ^ n = 1) (e : Fin s → ℕ) :
    evalRoot ζ (fun x : Fin n ↦ (modHist e x : ℤ)) = ∑ i : Fin s, ζ ^ e i := by
  let f : Fin s → Fin n := fun i ↦ ⟨e i % n, Nat.mod_lt _ hn⟩
  have hfib : ∀ x : Fin n, modHist e x = (Finset.univ.filter (fun i : Fin s ↦ f i = x)).card :=
    fun x ↦ by simp only [modHist, f, Fin.ext_iff]
  simp only [evalRoot, hfib, Int.cast_natCast]
  have hrew : ∀ i : Fin s, ζ ^ e i = ζ ^ (f i).val := fun i ↦ by
    have hdiv := (Nat.div_add_mod (e i) n).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, hζn, one_pow, one_mul]
  simp_rw [hrew]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ ↦ Finset.mem_univ (f i))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ f i = x), ζ ^ (f i).val =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin s ↦ f i = x), ζ ^ x.val :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma sum_pow_orthog {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} {ω : R} (hp : p.Prime)
    (hω : IsPrimitiveRoot ω p) (b b₀ : Fin p) :
    ∑ c : Fin p, ω ^ (c.val * (b.val + (p - b₀.val))) = if b = b₀ then (p : R) else 0 := by
  split_ifs with hbb
  · subst hbb
    have hp_add : b.val + (p - b.val) = p := by omega
    simp only [hp_add, mul_comm _ p, pow_mul, hω.pow_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · set d := b.val + (p - b₀.val)
    have hndvd : ¬ p ∣ d := by
      rintro ⟨_ | _ | k, hk⟩
      · omega
      · exact Fin.val_ne_of_ne hbb (by omega)
      · have hring : p * (k + 1 + 1) = p + p + p * k := by ring
        omega
    have hcop : d.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm
    have hωd : IsPrimitiveRoot (ω ^ d) p := hω.pow_of_coprime d hcop
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ ω ^ (c * d)) p]
    have hrew : ∑ c ∈ Finset.range p, ω ^ (c * d) = ∑ c ∈ Finset.range p, (ω ^ d) ^ c :=
      Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm, pow_mul]
    rw [hrew]
    exact hωd.geom_sum_eq_zero hp.one_lt

private lemma exists_fiber_sum_pow_eq_zero_of_dvd_div {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {n p s : ℕ} {ζ : R} (hn : n ≠ 0) (hp : p.Prime) (hdvd : p ∣ n)
    (hpm : p ∣ n / p) (hζ : IsPrimitiveRoot ζ n) {e : Fin s → ℕ}
    (hsum : ∑ i : Fin s, ζ ^ e i = 0) (b₀ : Fin p) :
    ∃ e' : Fin (modHist e b₀) → ℕ, ∑ j, (ζ ^ p) ^ e' j = 0 := by
  set m := n / p
  have hm_mul : m * p = n := Nat.div_mul_cancel hdvd
  have hω : IsPrimitiveRoot (ζ ^ m) p := hζ.pow (Nat.pos_of_ne_zero hn) hm_mul.symm
  have htwist : ∀ t : Fin p, ∑ i : Fin s, ζ ^ e i * (ζ ^ m) ^ (t.val * (e i % p)) = 0 := by
    intro t
    have hcop_m : (1 + t.val * m).Coprime m := by simp
    have hndvd : ¬ p ∣ 1 + t.val * m := fun ht ↦
      hp.not_dvd_one (Nat.add_sub_cancel 1 (t.val * m) ▸
        Nat.dvd_sub ht (dvd_mul_of_dvd_right hpm t.val))
    have hcop_n : (1 + t.val * m).Coprime n :=
      hm_mul ▸ hcop_m.mul_right (((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm)
    have h0 := (hζ.sum_pow_eq_zero_iff hn (hζ.pow_of_coprime _ hcop_n) e).mp hsum
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    have hmod : e i = p * (e i / p) + e i % p := (Nat.div_add_mod (e i) p).symm
    have hω_mod : (ζ ^ m) ^ (t.val * e i) = (ζ ^ m) ^ (t.val * (e i % p)) := by
      conv_lhs => rw [hmod]
      rw [left_distrib, ← mul_assoc, mul_comm t.val p, mul_assoc, pow_add, pow_mul,
        hω.pow_eq_one, one_pow, one_mul]
    rw [← hω_mod, ← pow_mul, ← pow_add, ← pow_mul]
    congr 1; ring
  have hfour : (p : R) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ e i % p = b₀.val), ζ ^ e i = 0 := by
    have hlhs : ∑ t : Fin p,
        (∑ i : Fin s, ζ ^ e i * (ζ ^ m) ^ (t.val * (e i % p))) *
          (ζ ^ m) ^ (t.val * (p - b₀.val)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [htwist t, zero_mul]
    rw [← hlhs]
    simp_rw [Finset.sum_mul, mul_assoc, ← pow_add, ← left_distrib]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin s,
        ∑ t : Fin p, ζ ^ e i * (ζ ^ m) ^ (t.val * (e i % p + (p - b₀.val))) =
          if e i % p = b₀.val then (p : R) * ζ ^ e i else 0 := by
      intro i
      rw [← Finset.mul_sum]
      let bi : Fin p := ⟨e i % p, Nat.mod_lt _ hp.pos⟩
      have hbi : bi = b₀ ↔ e i % p = b₀.val := Fin.ext_iff
      rw [sum_pow_orthog hp hω bi b₀]
      simp only [hbi]
      split_ifs
      · exact mul_comm _ _
      · exact mul_zero _
    simp_rw [hinner, ← Finset.sum_filter, Finset.mul_sum]
  have hfb : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ e i % p = b₀.val), ζ ^ e i = 0 :=
    (mul_eq_zero.mp hfour).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hdiv : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ e i % p = b₀.val),
      (ζ ^ p) ^ (e i / p) = 0 := by
    have hrew : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ e i % p = b₀.val), ζ ^ e i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ e i % p = b₀.val), (ζ ^ p) ^ (e i / p)) *
          ζ ^ b₀.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmod : e i % p = b₀.val := (Finset.mem_filter.mp hi).2
      have heq : e i = p * (e i / p) + b₀.val := by
        have hd := (Nat.div_add_mod (e i) p).symm; omega
      rw [← pow_mul, ← pow_add, ← heq]
    rw [hrew] at hfb
    exact (mul_eq_zero.mp hfb).resolve_right (pow_ne_zero b₀.val (hζ.ne_zero hn))
  set S := Finset.univ.filter (fun i : Fin s ↦ e i % p = b₀.val)
  change ∃ e' : Fin S.card → ℕ, ∑ j, (ζ ^ p) ^ e' j = 0
  refine ⟨fun j ↦ e (S.equivFin.symm j).val / p, ?_⟩
  have h1 := S.equivFin.symm.sum_comp (fun x : S ↦ (ζ ^ p) ^ (e x.val / p))
  rw [h1, Finset.sum_coe_sort S (fun i ↦ (ζ ^ p) ^ (e i / p))]
  exact hdiv

private noncomputable def crtFinEquiv {m p n : ℕ} (hm : 0 < m) (hp : 0 < p) (hcop : m.Coprime p)
    (hmul : m * p = n) : Fin m × Fin p ≃ Fin n := by
  let toFun : Fin m × Fin p → Fin (m * p) :=
    fun jb ↦ ⟨(p * jb.1.val + m * jb.2.val) % (m * p), Nat.mod_lt _ (mul_pos hm hp)⟩
  have hinj : Function.Injective toFun := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    have hmod_mp : p * j₁.val + m * b₁.val ≡ p * j₂.val + m * b₂.val [MOD m * p] :=
      Fin.ext_iff.mp h
    have hj_m : p * j₁.val ≡ p * j₂.val [MOD m] := by
      simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using hmod_mp.of_dvd (dvd_mul_right m p)
    have hb_p : m * b₁.val ≡ m * b₂.val [MOD p] := by
      have hmod_p := hmod_mp.of_dvd (dvd_mul_left p m)
      have h1 : (p * j₁.val + m * b₁.val) % p = (m * b₁.val) % p := by
        rw [add_comm, Nat.add_mul_mod_self_left]
      have h2 : (p * j₂.val + m * b₂.val) % p = (m * b₂.val) % p := by
        rw [add_comm, Nat.add_mul_mod_self_left]
      exact h1.symm.trans (hmod_p.trans h2)
    have hj_eq := Nat.ModEq.cancel_left_of_coprime hcop hj_m
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj_eq
    have hb_eq := Nat.ModEq.cancel_left_of_coprime hcop.symm hb_p
    rw [Nat.ModEq, Nat.mod_eq_of_lt b₁.isLt, Nat.mod_eq_of_lt b₂.isLt] at hb_eq
    exact Prod.ext (Fin.ext hj_eq) (Fin.ext hb_eq)
  exact (Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by simp⟩)).trans (finCongr hmul)

private lemma crtFinEquiv_apply_val {m p n : ℕ} (hm : 0 < m) (hp : 0 < p) (hcop : m.Coprime p)
    (hmul : m * p = n) (j : Fin m) (b : Fin p) :
    (crtFinEquiv hm hp hcop hmul (j, b)).val = (p * j.val + m * b.val) % (m * p) := by
  simp [crtFinEquiv]

private lemma evalRoot_crt_eq {R : Type*} [CommRing R] {m p n : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hcop : m.Coprime p) (hmul : m * p = n) {ζ : R} (hζn : ζ ^ n = 1) (D : Fin n → ℤ) :
    evalRoot ζ D =
      ∑ b : Fin p, evalRoot (ζ ^ p) (fun j ↦ D (crtFinEquiv hm hp hcop hmul (j, b))) *
        (ζ ^ m) ^ b.val := by
  unfold evalRoot
  rw [← (crtFinEquiv hm hp hcop hmul).sum_comp (fun x : Fin n ↦ (D x : R) * ζ ^ x.val),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [crtFinEquiv_apply_val]
  have hpow : ζ ^ ((p * j.val + m * b.val) % (m * p)) = (ζ ^ p) ^ j.val * (ζ ^ m) ^ b.val := by
    have hdiv := (Nat.div_add_mod (p * j.val + m * b.val) (m * p)).symm
    have hζmp : ζ ^ (m * p) = 1 := hmul.symm ▸ hζn
    have hlhs : ζ ^ (p * j.val + m * b.val) = ζ ^ ((p * j.val + m * b.val) % (m * p)) := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, hζmp, one_pow, one_mul]
    rw [← hlhs, pow_add, pow_mul, pow_mul]
  rw [hpow, mul_assoc]

private lemma sum_evalRoot_mul_pow_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {m p n : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬ p ∣ m) (hmul : m * p = n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (F : Fin p → Fin m → ℤ) :
    ∑ b : Fin p, evalRoot (ζ ^ p) (F b) * (ζ ^ m) ^ b.val = 0 ↔
      ∀ b : Fin p, evalRoot (ζ ^ p) (F b) = evalRoot (ζ ^ p) (F ⟨0, hp.pos⟩) := by
  have hn_pos : 0 < n := hmul ▸ mul_pos hm hp.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hω : IsPrimitiveRoot (ζ ^ m) p := hζ.pow hn_pos hmul.symm
  have hη : IsPrimitiveRoot (ζ ^ p) m := hζ.pow hn_pos (hmul.symm.trans (mul_comm m p))
  refine ⟨fun hsum ↦ ?_, fun hconst ↦ ?_⟩
  · let P : Polynomial ℤ :=
      ∑ b : Fin p, ∑ j : Fin m,
        Polynomial.C (F b j) * (Polynomial.X : Polynomial ℤ) ^ (p * j.val + m * b.val)
    have haeval_eq : ∀ ξ : R, Polynomial.aeval ξ P =
        ∑ b : Fin p, evalRoot (ξ ^ p) (F b) * (ξ ^ m) ^ b.val := by
      intro ξ
      simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom, Polynomial.aeval_X, evalRoot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, pow_mul, pow_mul, mul_assoc]
    have hdvdP : Polynomial.cyclotomic n ℤ ∣ P :=
      (hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hn_ne P).mp ((haeval_eq ζ).trans hsum)
    have hcop_pm : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
    let g : Fin p → Fin p := fun t ↦ ⟨(1 + t.val * m) % p, Nat.mod_lt _ hp.pos⟩
    have hinj_g : Function.Injective g := by
      intro t₁ t₂ ht
      have hmul' : t₁.val * m ≡ t₂.val * m [MOD p] :=
        Nat.ModEq.add_left_cancel' 1 (Fin.ext_iff.mp ht)
      have heq := Nat.ModEq.cancel_right_of_coprime hcop_pm hmul'
      rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at heq
      exact Fin.ext heq
    have hsurj_g : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj_g, rfl⟩).2
    have hconj_zero : ∀ c : Fin p, c.val ≠ 0 →
        ∑ b : Fin p, evalRoot (ζ ^ p) (F b) * (ζ ^ m) ^ (c.val * b.val) = 0 := by
      intro c hc0
      obtain ⟨t, ht⟩ := hsurj_g c
      set k := 1 + t.val * m
      have hk_mod : k % p = c.val := Fin.ext_iff.mp ht
      have hcop_km : k.Coprime m := by simp [k]
      have hndvd_kp : ¬ p ∣ k := fun hpk ↦ hc0 (hk_mod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hpk))
      have hcop_kn : k.Coprime n :=
        hmul ▸ hcop_km.mul_right (((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd_kp).symm)
      have hζk : IsPrimitiveRoot (ζ ^ k) n := hζ.pow_of_coprime k hcop_kn
      have hk_aeval : Polynomial.aeval (ζ ^ k) P = 0 :=
        (hζk.aeval_eq_zero_iff_cyclotomic_int_dvd hn_ne P).mpr hdvdP
      rw [haeval_eq] at hk_aeval
      have hηk : (ζ ^ k) ^ p = ζ ^ p := by
        rw [← pow_mul, mul_comm k p, pow_mul]
        change (ζ ^ p) ^ (1 + t.val * m) = ζ ^ p
        rw [pow_add, pow_one, mul_comm t.val m, pow_mul, hη.pow_eq_one, one_pow, mul_one]
      have hωk : (ζ ^ k) ^ m = (ζ ^ m) ^ c.val := by
        rw [← pow_mul, mul_comm k m, pow_mul]
        have hdiv := (Nat.div_add_mod k p).symm
        conv_lhs => rw [hdiv]
        rw [hk_mod, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      rw [hηk, hωk] at hk_aeval
      have hpow_cb : ∀ b : Fin p, ((ζ ^ m) ^ c.val) ^ b.val = (ζ ^ m) ^ (c.val * b.val) :=
        fun b ↦ (pow_mul _ _ _).symm
      simp_rw [hpow_cb] at hk_aeval
      exact hk_aeval
    let cZero : Fin p := ⟨0, hp.pos⟩
    have hfour_eq : ∀ b₀ : Fin p,
        evalRoot (ζ ^ p) (F b₀) * (p : R) = ∑ b : Fin p, evalRoot (ζ ^ p) (F b) := by
      intro b₀
      let S : R := ∑ c : Fin p, (ζ ^ m) ^ (c.val * (p - b₀.val)) *
        ∑ b : Fin p, evalRoot (ζ ^ p) (F b) * (ζ ^ m) ^ (c.val * b.val)
      have hS_rhs : S = ∑ b : Fin p, evalRoot (ζ ^ p) (F b) := by
        have hsingle : S = (ζ ^ m) ^ (cZero.val * (p - b₀.val)) *
            ∑ b : Fin p, evalRoot (ζ ^ p) (F b) * (ζ ^ m) ^ (cZero.val * b.val) :=
          Finset.sum_eq_single cZero
            (fun c _ hc0 ↦ by rw [hconj_zero c (Fin.val_ne_of_ne hc0), mul_zero])
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
        simpa only [cZero, zero_mul, pow_zero, one_mul, mul_one] using hsingle
      have hS_lhs : S = evalRoot (ζ ^ p) (F b₀) * (p : R) := by
        dsimp only [S]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ b : Fin p,
            ∑ c : Fin p, (ζ ^ m) ^ (c.val * (p - b₀.val)) *
              (evalRoot (ζ ^ p) (F b) * (ζ ^ m) ^ (c.val * b.val)) =
              if b = b₀ then evalRoot (ζ ^ p) (F b) * (p : R) else 0 := by
          intro b
          have hrew : ∑ c : Fin p, (ζ ^ m) ^ (c.val * (p - b₀.val)) *
                (evalRoot (ζ ^ p) (F b) * (ζ ^ m) ^ (c.val * b.val)) =
              evalRoot (ζ ^ p) (F b) *
                ∑ c : Fin p, (ζ ^ m) ^ (c.val * (b.val + (p - b₀.val))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hexp : c.val * (b.val + (p - b₀.val)) =
                c.val * (p - b₀.val) + c.val * b.val := by ring
            rw [hexp, pow_add]; ring
          rw [hrew, sum_pow_orthog hp hω b b₀]
          split_ifs
          · rfl
          · exact mul_zero _
        simp_rw [hinner]; simp
      exact hS_lhs.symm.trans hS_rhs
    intro b
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
      ((hfour_eq b).trans (hfour_eq cZero).symm)
  · simp_rw [hconst, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun b ↦ (ζ ^ m) ^ b) p, hω.geom_sum_eq_zero hp.one_lt,
      mul_zero]

private lemma evalRoot_eq_zero_prime_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} {ω : R} (hp : p.Prime) (hω : IsPrimitiveRoot ω p) (D : Fin p → ℤ) :
    evalRoot ω D = 0 ↔ ∀ j : Fin p, D j = D ⟨0, hp.pos⟩ := by
  refine ⟨fun h0 ↦ ?_, fun hconst ↦ ?_⟩
  · let jTop : Fin p := ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
    let P : Polynomial ℤ :=
      ∑ j : Fin p, Polynomial.C (D j) * (Polynomial.X : Polynomial ℤ) ^ j.val
    have haeval : Polynomial.aeval ω P = 0 := by
      simpa only [P, evalRoot, map_sum, map_mul, map_pow, Polynomial.aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom, Polynomial.aeval_X] using h0
    have hdvdP : Polynomial.cyclotomic p ℤ ∣ P :=
      (hω.aeval_eq_zero_iff_cyclotomic_int_dvd hp.ne_zero P).mp haeval
    have hcyc : Polynomial.cyclotomic p ℤ =
        ∑ j : Fin p, (Polynomial.X : Polynomial ℤ) ^ j.val := by
      rw [Polynomial.cyclotomic_prime ℤ (hp := ⟨hp⟩),
        Fin.sum_univ_eq_sum_range (fun j ↦ (Polynomial.X : Polynomial ℤ) ^ j) p]
    let Q : Polynomial ℤ := P - Polynomial.C (D jTop) * Polynomial.cyclotomic p ℤ
    have hdvdQ : Polynomial.cyclotomic p ℤ ∣ Q := dvd_sub hdvdP (dvd_mul_left _ _)
    have hQ_sum : Q = ∑ j ∈ Finset.univ.erase jTop,
        Polynomial.C (D j - D jTop) * (Polynomial.X : Polynomial ℤ) ^ j.val := by
      have hrew : Q = ∑ j : Fin p,
          Polynomial.C (D j - D jTop) * (Polynomial.X : Polynomial ℤ) ^ j.val := by
        simp only [Q, P, hcyc, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sub, sub_mul]
      rw [hrew, ← Finset.add_sum_erase _ _ (Finset.mem_univ jTop)]
      simp
    have hQ_zero : Q = 0 := by
      by_contra hQ_ne
      have hdeg_le : Q.natDegree ≤ p - 2 := by
        rw [hQ_sum]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
        have hj_ne : j.val ≠ p - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
        have hlt_p : j.val < p := j.isLt
        have hp2 : 2 ≤ p := hp.two_le
        exact (Polynomial.natDegree_C_mul_X_pow_le (D j - D jTop) j.val).trans (by omega)
      have hcyc_deg : (Polynomial.cyclotomic p ℤ).natDegree = p - 1 := by
        rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
      have hle_deg := Polynomial.natDegree_le_of_dvd hdvdQ hQ_ne
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hcoeff : ∀ j : Fin p, D j = D jTop := by
      intro j
      rcases eq_or_ne j jTop with rfl | hj_ne
      · rfl
      · have hc : (∑ x ∈ Finset.univ.erase jTop,
            (Polynomial.C (D x - D jTop) * (Polynomial.X : Polynomial ℤ) ^ x.val).coeff j.val) =
            0 := by
          let coeffHom : Polynomial ℤ →+ ℤ :=
            { toFun := fun p ↦ p.coeff j.val
              map_zero' := by rw [Polynomial.coeff_zero]
              map_add' := fun _ _ ↦ by rw [Polynomial.coeff_add] }
          calc
            _ = coeffHom Q := by rw [hQ_sum, map_sum]; rfl
            _ = 0 := by rw [hQ_zero, map_zero]
        have hsingle : (∑ x ∈ Finset.univ.erase jTop,
            (Polynomial.C (D x - D jTop) * (Polynomial.X : Polynomial ℤ) ^ x.val).coeff j.val) =
            D j - D jTop := by
          rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp only [ite_true, mul_one]
          · intro x _ hxj
            have hne_val : j.val ≠ x.val := Fin.val_ne_of_ne hxj.symm
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp only [hne_val, ite_false, mul_zero]
          · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩) hmem
        rw [hsingle] at hc
        omega
    intro j
    exact (hcoeff j).trans (hcoeff ⟨0, hp.pos⟩).symm
  · unfold evalRoot
    simp_rw [hconst, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) p, hω.geom_sum_eq_zero hp.one_lt, mul_zero]

private lemma sub_inf_eq_of_sub_const {p : ℕ} (hp : 0 < p) (u v : Fin p → ℕ)
    (hdiff : ∀ j : Fin p, (u j : ℤ) - (v j : ℤ) = (u ⟨0, hp⟩ : ℤ) - (v ⟨0, hp⟩ : ℤ)) :
    ∀ j : Fin p,
      u j - Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ u =
        v j - Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ v := by
  intro j
  let hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  set ku := Finset.univ.inf' hne u
  set kv := Finset.univ.inf' hne v
  obtain ⟨ju, _, hju⟩ := Finset.exists_mem_eq_inf' hne u
  obtain ⟨jv, _, hjv⟩ := Finset.exists_mem_eq_inf' hne v
  have hku_j : ku ≤ u j := Finset.inf'_le u (Finset.mem_univ j)
  have hkv_j : kv ≤ v j := Finset.inf'_le v (Finset.mem_univ j)
  have hku_jv : ku ≤ u jv := Finset.inf'_le u (Finset.mem_univ jv)
  have hkv_ju : kv ≤ v ju := Finset.inf'_le v (Finset.mem_univ ju)
  have hdj := hdiff j
  have hdju := hdiff ju
  have hdjv := hdiff jv
  omega

/-- Packaged CRT decomposition of an exponent tuple `e : Fin s → ℕ` at `m * p = n` (`¬ p ∣ m`). -/
private lemma exists_crt_nat_fibers {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {m p n s : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬ p ∣ m) (hmul : m * p = n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) {e : Fin s → ℕ} (hsum : ∑ i : Fin s, ζ ^ e i = 0) :
    ∃ F : Fin p → Fin m → ℕ, (∑ b : Fin p, vecWt (F b) = s) ∧
      ∀ b : Fin p, evalRoot (ζ ^ p) (fun j ↦ (F b j : ℤ)) =
        evalRoot (ζ ^ p) (fun j ↦ (F ⟨0, hp.pos⟩ j : ℤ)) := by
  have hn_pos : 0 < n := hmul ▸ mul_pos hm hp.pos
  have hcop : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  let g := modHist (n := n) e
  let equiv := crtFinEquiv hm hp.pos hcop hmul
  let F : Fin p → Fin m → ℕ := fun b j ↦ g (equiv (j, b))
  refine ⟨F, ?_, ?_⟩
  · simp only [vecWt, F]
    rw [← Fintype.sum_prod_type_right (f := fun jb : Fin m × Fin p ↦ g (equiv jb)),
      equiv.sum_comp g]
    exact vecWt_modHist hn_pos e
  · have hcrt := evalRoot_crt_eq hm hp.pos hcop hmul hζ.pow_eq_one (fun x : Fin n ↦ (g x : ℤ))
    have hg0 : evalRoot ζ (fun x : Fin n ↦ (g x : ℤ)) = 0 :=
      (evalRoot_modHist (n := n) hn_pos hζ.pow_eq_one e).trans hsum
    rw [hg0] at hcrt
    exact (sum_evalRoot_mul_pow_eq_zero_iff hm hp hpm hmul hζ
      (fun b j ↦ (F b j : ℤ))).mp hcrt.symm

private lemma mem_vanishingWeightSubmonoid_of_mul_primes {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {p₁ p₂ n s : ℕ} {ζ : R} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hmul : p₁ * p₂ = n) (hζ : IsPrimitiveRoot ζ n) {e : Fin s → ℕ}
    (hsum : ∑ i : Fin s, ζ ^ e i = 0) :
    s ∈ rootsOfUnity.vanishingWeightSubmonoid n := by
  have hn_pos : 0 < n := hmul ▸ mul_pos hp₁.pos hp₂.pos
  have hnp₂ : ¬ p₂ ∣ p₁ := fun hd ↦ hne ((Nat.dvd_prime hp₁).mp hd |>.resolve_left hp₂.ne_one).symm
  have hη : IsPrimitiveRoot (ζ ^ p₂) p₁ := hζ.pow hn_pos (hmul.symm.trans (mul_comm p₁ p₂))
  obtain ⟨F, hs_sum, hconst_eval⟩ := exists_crt_nat_fibers hp₁.pos hp₂ hnp₂ hmul hζ hsum
  let hne₁ : (Finset.univ : Finset (Fin p₁)).Nonempty := ⟨⟨0, hp₁.pos⟩, Finset.mem_univ _⟩
  let k : Fin p₂ → ℕ := fun b ↦ Finset.univ.inf' hne₁ (F b)
  let F' : Fin p₂ → Fin p₁ → ℕ := fun b j ↦ F b j - k b
  have hF'_eq : ∀ b : Fin p₂, ∀ j : Fin p₁, F' b j = F' ⟨0, hp₂.pos⟩ j := by
    intro b
    have hsub : evalRoot (ζ ^ p₂) (fun j ↦ (F b j : ℤ) - (F ⟨0, hp₂.pos⟩ j : ℤ)) = 0 := by
      change evalRoot (ζ ^ p₂) ((fun j ↦ (F b j : ℤ)) - (fun j ↦ (F ⟨0, hp₂.pos⟩ j : ℤ))) = 0
      rw [evalRoot_sub, hconst_eval b, sub_self]
    exact sub_inf_eq_of_sub_const hp₁.pos (F b) (F ⟨0, hp₂.pos⟩)
      ((evalRoot_eq_zero_prime_iff hp₁ hη _).mp hsub)
  have hwt_b : ∀ b : Fin p₂, vecWt (F b) = vecWt (F' ⟨0, hp₂.pos⟩) + k b * p₁ := by
    intro b
    simp only [vecWt]
    have hpt : ∀ j : Fin p₁, F b j = F' ⟨0, hp₂.pos⟩ j + k b := fun j ↦ by
      rw [← hF'_eq b j]
      have hle : k b ≤ F b j := Finset.inf'_le (F b) (Finset.mem_univ j)
      dsimp only [F']; omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm p₁ (k b)]
  have hs_decomp : s = vecWt (F' ⟨0, hp₂.pos⟩) * p₂ + (∑ b : Fin p₂, k b) * p₁ := by
    rw [← hs_sum]
    simp_rw [hwt_b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm p₂ _, Finset.sum_mul]
  rw [hs_decomp]
  exact add_mem
    (rootsOfUnity.mul_mem_vanishingWeightSubmonoid_of_prime_dvd _ hp₂ (hmul ▸ dvd_mul_left p₂ p₁))
    (rootsOfUnity.mul_mem_vanishingWeightSubmonoid_of_prime_dvd _ hp₁ (hmul ▸ dvd_mul_right p₁ p₂))

private lemma mul_pred_le_of_add_ge_p1 {p₁ p₂ q u a y : ℕ} (hp₁ : 3 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    (hp₂q : p₂ ≤ q) (hu1 : 1 ≤ u) (hu2 : u ≤ p₁ - 2) (ha : 1 ≤ a) (hay : p₁ ≤ a + y) :
    (p₁ - 1) * (p₂ - 1) ≤ u * ((p₂ - 1) * a) + (q - u) * y := by
  have hp1_1 : 1 ≤ p₁ := by omega
  have hp1_2 : 2 ≤ p₁ := by omega
  have hp2_1 : 1 ≤ p₂ := by omega
  have huq : u ≤ q := by omega
  zify [hp1_1, hp1_2, hp2_1, huq] at hp₁ hp₁₂ hp₂q hu1 hu2 ha hay ⊢
  have h1 : 0 ≤ ((u : ℤ) - 1) * p₂ * (a - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : ((q : ℤ) - u) * (p₁ - 1) ≤ (q - u) * (a + y - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : ((p₂ : ℤ) - u) * (p₁ - 1) ≤ (q - u) * (p₁ - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

private lemma mul_pred_le_of_weighted_ge {p₁ p₂ q u x y : ℕ} (hp₁ : 3 ≤ p₁)
    (hp₁₂ : p₁ + 2 ≤ p₂) (hp₂q : p₂ + 2 ≤ q) (hu1 : 1 ≤ u) (hu2 : u ≤ p₁ - 2) (hx : p₂ ≤ x)
    (hxy : (p₁ - 1) * (p₂ - 1) ≤ x + (p₂ - 1) * y) :
    (p₁ - 1) * (p₂ - 1) ≤ u * x + (q - u) * y := by
  rcases le_or_gt (p₂ - 1) (q - u) with hqu_ge | hqu_lt
  · calc
      (p₁ - 1) * (p₂ - 1) ≤ 1 * x + (p₂ - 1) * y := by simpa only [one_mul] using hxy
      _ ≤ u * x + (q - u) * y := Nat.add_le_add (Nat.mul_le_mul_right x hu1)
          (Nat.mul_le_mul_right y hqu_ge)
  · have hp1_1 : 1 ≤ p₁ := by omega
    have hp1_2 : 2 ≤ p₁ := by omega
    have hp2_1 : 1 ≤ p₂ := by omega
    have huq : u ≤ q := by omega
    zify [hp1_1, hp1_2, hp2_1, huq] at hp₁ hp₁₂ hp₂q hu1 hu2 hx hqu_lt hxy ⊢
    have hup_pos : 0 < (u : ℤ) * p₂ - q := by
      have : 0 ≤ ((u : ℤ) - 1) * (p₂ - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hmul_x : ((u : ℤ) * p₂ - q) * p₂ ≤ (u * p₂ - q) * x :=
      mul_le_mul_of_nonneg_left hx hup_pos.le
    have hmul_y : ((q : ℤ) - u) * ((p₁ - 1) * (p₂ - 1) - x) ≤ (q - u) * ((p₂ - 1) * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hq_coeff : 0 ≤ ((p₁ : ℤ) - 1) * (p₂ - 1) - p₂ := by nlinarith
    have hq_step : ((p₂ : ℤ) + 2 - u) * (p₁ - 1) * (p₂ - 1) + (u * p₂ - (p₂ + 2)) * p₂ ≤
        (q - u) * (p₁ - 1) * (p₂ - 1) + (u * p₂ - q) * p₂ := by nlinarith
    have hbase : ((p₁ : ℤ) - 1) * (p₂ - 1) * (p₂ - 1) ≤
        (p₂ + 2 - u) * (p₁ - 1) * (p₂ - 1) + (u * p₂ - (p₂ + 2)) * p₂ := by
      have hp2_diff : 0 ≤ (p₂ : ℤ) * p₂ - (p₁ - 1) * (p₂ - 1) := by nlinarith
      have hu_term : 0 ≤ ((u : ℤ) - 1) * (p₂ * p₂ - (p₁ - 1) * (p₂ - 1)) :=
        mul_nonneg (by linarith) hp2_diff
      nlinarith
    have hcomb : ((p₁ : ℤ) - 1) * (p₂ - 1) * (p₂ - 1) ≤
        (p₂ - 1) * (u * x + (q - u) * y) := by linarith
    nlinarith

private lemma exists_max_prime_dvd {n : ℕ} (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
  have hn0 : n ≠ 0 := by omega
  let S := n.divisors.filter Nat.Prime
  have hmin_mem : n.minFac ∈ S :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, hn0⟩,
      Nat.minFac_prime hn.ne'⟩
  let p := S.max' ⟨n.minFac, hmin_mem⟩
  obtain ⟨hp_div, hp_prime⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨n.minFac, hmin_mem⟩)
  exact ⟨p, hp_prime, (Nat.mem_divisors.mp hp_div).1, fun q hq hqn ↦
    Finset.le_max' S q (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqn, hn0⟩, hq⟩)⟩

private lemma exists_two_least_primes_of_not_prime {m : ℕ} (hm_gt1 : 1 < m) (hm_sq : Squarefree m)
    (hm_np : ¬ m.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ∣ m ∧ p₂.Prime ∧ p₂ ∣ m ∧ p₁ < p₂ ∧
      ∀ q : ℕ, q.Prime → q ∣ m → q = p₁ ∨ p₂ ≤ q := by
  let p₁ := m.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime hm_gt1.ne'
  have hp₁m : p₁ ∣ m := Nat.minFac_dvd m
  have hmul : (m / p₁) * p₁ = m := Nat.div_mul_cancel hp₁m
  have hmdiv_gt1 : 1 < m / p₁ := by
    have hpos : 1 ≤ m / p₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hp₁m) hp₁.pos
    rcases eq_or_lt_of_le hpos with h1 | hgt
    · exfalso
      have hm_eq : p₁ = m := by rw [← h1, one_mul] at hmul; exact hmul
      exact hm_np (hm_eq ▸ hp₁)
    · exact hgt
  let p₂ := (m / p₁).minFac
  have hp₂ : p₂.Prime := Nat.minFac_prime hmdiv_gt1.ne'
  have hp₂_div : p₂ ∣ m / p₁ := Nat.minFac_dvd (m / p₁)
  have hp₂m : p₂ ∣ m := hp₂_div.trans ⟨p₁, hmul.symm⟩
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq ↦
    (Nat.squarefree_iff_prime_squarefree.mp hm_sq p₁ hp₁)
      (hmul ▸ mul_dvd_mul_right (heq ▸ hp₂_div) p₁)
  have hp₁_lt_p₂ : p₁ < p₂ := lt_of_le_of_ne (Nat.minFac_le_of_dvd hp₂.two_le hp₂m) hp₁_ne_p₂
  refine ⟨p₁, p₂, hp₁, hp₁m, hp₂, hp₂m, hp₁_lt_p₂, fun q hq hqm ↦ ?_⟩
  rcases eq_or_ne q p₁ with rfl | hqp₁
  · exact Or.inl rfl
  · right
    rw [← hmul] at hqm
    have hq_div : q ∣ m / p₁ := (hq.dvd_mul.mp hqm).resolve_right
      (fun hqp ↦ hqp₁ ((Nat.dvd_prime hp₁).mp hqp |>.resolve_left hq.ne_one))
    exact Nat.minFac_le_of_dvd hq.two_le hq_div

private lemma minFac_le_posWt_of_evalRoot_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {m : ℕ} (hm : 1 < m) {η : R} (hη : IsPrimitiveRoot η m) {D : Fin m → ℤ}
    (heval : evalRoot η D = 0) (hneg : negWt D = 0) (hpos : 0 < posWt D) :
    m.minFac ≤ posWt D := by
  let g : Fin m → ℕ := fun x ↦ posPart (D x)
  have hg_cast : (fun x : Fin m ↦ (g x : ℤ)) = D := by
    ext x
    have h0 := negPart_eq_zero_iff.mpr (negWt_eq_zero_iff.mp hneg x)
    have hsub := natCast_posPart_sub_negPart (D x)
    rw [h0, Nat.cast_zero, sub_zero] at hsub
    exact hsub
  obtain ⟨e, he⟩ := exists_sum_pow_eq_evalRoot_natCast η g
  rw [hg_cast, heval] at he
  exact hη.minFac_le_of_sum_pow_eq_zero hm hpos he

private lemma asymmetric_kernel_step_branch {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {m m' q p₁ p₂ : ℕ} {η' : R} (hm'_gt1 : 1 < m') (hm'_sq : Squarefree m')
    (hm_odd : Odd m) (hq : q.Prime) (hqm : q ∣ m) (hm'_mul : m' * q = m) (hnqm' : ¬ q ∣ m')
    (hq_max : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q) (hp₁_ge3 : 3 ≤ p₁) (hp₂_odd : Odd p₂)
    (hp₁₂ : p₁ + 2 ≤ p₂) (hp₂_le_q : p₂ ≤ q) (hmin'_eq : m'.minFac = p₁)
    (hleast' : ∀ r : ℕ, r.Prime → r ∣ m' → r = p₁ ∨ p₂ ≤ r) (hη' : IsPrimitiveRoot η' m')
    (ih_m' : ∀ {E : Fin m' → ℤ}, evalRoot η' E = 0 → 0 < posWt E → 0 < negWt E →
      (p₁ - 1) * (p₂ - 1) ≤ (p₂ - 1) * posWt E + negWt E)
    {D : Fin m → ℤ} {Dc : Fin q → Fin m' → ℤ} (hpos : 0 < posWt D)
    (hpos_sum : ∑ c : Fin q, posWt (Dc c) = posWt D)
    (hneg_sum : ∑ c : Fin q, negWt (Dc c) = negWt D)
    (hconst_eval : ∀ c : Fin q, evalRoot η' (Dc c) = evalRoot η' (Dc ⟨0, hq.pos⟩)) :
    (p₁ - 1) * (p₂ - 1) ≤ (p₂ - 1) * posWt D + negWt D := by
  let Cpos := Finset.univ.filter (fun c : Fin q ↦ 0 < posWt (Dc c))
  let Cneg := Finset.univ.filter (fun c : Fin q ↦ posWt (Dc c) = 0)
  set u := Cpos.card
  have hpart : Cpos ∪ Cneg = Finset.univ := by
    ext c
    simp only [Cpos, Cneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hdisj : Disjoint Cpos Cneg := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    omega
  have hCneg_card : Cneg.card = q - u := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos_sum.trans_ne hpos.ne')
  have hc₀_mem : c₀ ∈ Cpos :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, Nat.pos_of_ne_zero hc₀⟩
  have hu_pos : 1 ≤ u := Finset.card_pos.mpr ⟨c₀, hc₀_mem⟩
  rcases le_or_gt (p₁ - 1) u with hu_large | hu_small
  · have hu_le_pos : u ≤ posWt D := by
      rw [← hpos_sum, ← hpart, Finset.sum_union hdisj]
      have h1 : u ≤ ∑ c ∈ Cpos, posWt (Dc c) := by
        simpa only [u, Finset.sum_const, smul_eq_mul, mul_one] using
          Finset.sum_le_sum (s := Cpos) (f := fun _ ↦ 1) (g := fun c ↦ posWt (Dc c))
            fun c hc ↦ (Finset.mem_filter.mp hc).2
      omega
    calc
      (p₁ - 1) * (p₂ - 1) = (p₂ - 1) * (p₁ - 1) := mul_comm _ _
      _ ≤ (p₂ - 1) * posWt D := Nat.mul_le_mul_left _ (hu_large.trans hu_le_pos)
      _ ≤ (p₂ - 1) * posWt D + negWt D := Nat.le_add_right _ _
  · have hu_le_p1 : u ≤ p₁ - 2 := by omega
    have hCneg_pos : 0 < Cneg.card := by omega
    let xFn : Fin q → ℕ := fun c ↦ (p₂ - 1) * posWt (Dc c) + negWt (Dc c)
    obtain ⟨cPos, hcPos_mem, hcPos_min⟩ := Finset.exists_min_image Cpos xFn ⟨c₀, hc₀_mem⟩
    obtain ⟨cNeg, hcNeg_mem, hcNeg_min⟩ := Finset.exists_min_image Cneg
      (fun c ↦ negWt (Dc c)) (Finset.card_pos.mp hCneg_pos)
    have hcPos_pos : 0 < posWt (Dc cPos) := (Finset.mem_filter.mp hcPos_mem).2
    have hcNeg_zero : posWt (Dc cNeg) = 0 := (Finset.mem_filter.mp hcNeg_mem).2
    have hsum_lower : u * xFn cPos + (q - u) * negWt (Dc cNeg) ≤
        (p₂ - 1) * posWt D + negWt D := by
      have hrew : (p₂ - 1) * posWt D + negWt D = ∑ c : Fin q, xFn c := by
        rw [← hpos_sum, ← hneg_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hrew, ← hpart, Finset.sum_union hdisj]
      have hb1 : u * xFn cPos ≤ ∑ c ∈ Cpos, xFn c := by
        simpa only [u, Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun c hc ↦ hcPos_min c hc
      have hb2 : (q - u) * negWt (Dc cNeg) ≤ ∑ c ∈ Cneg, xFn c := by
        rw [← hCneg_card]
        have hcongr : ∑ c ∈ Cneg, xFn c = ∑ c ∈ Cneg, negWt (Dc c) :=
          Finset.sum_congr rfl fun c hc ↦ by simp [xFn, (Finset.mem_filter.mp hc).2]
        rw [hcongr]
        simpa only [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun c hc ↦ hcNeg_min c hc
      exact Nat.add_le_add hb1 hb2
    let E : Fin m' → ℤ := Dc cPos - Dc cNeg
    have hE_eval : evalRoot η' E = 0 := by
      rw [evalRoot_sub, hconst_eval cPos, hconst_eval cNeg, sub_self]
    obtain ⟨hE_pos_low, hE_pos_up, hE_neg_up⟩ :=
      posWt_sub_bounds_of_posWt_eq_zero (D₁ := Dc cPos) hcNeg_zero
    have hE_pos : 0 < posWt E := lt_of_lt_of_le hcPos_pos hE_pos_low
    rcases Nat.eq_zero_or_pos (negWt E) with hE_neg0 | hE_neg_pos
    · have hp₁_le_E : p₁ ≤ posWt E :=
        hmin'_eq ▸ minFac_le_posWt_of_evalRoot_eq_zero hm'_gt1 hη' hE_eval hE_neg0 hE_pos
      have hstep := mul_pred_le_of_add_ge_p1 hp₁_ge3 (by omega) hp₂_le_q hu_pos hu_le_p1
        hcPos_pos (hp₁_le_E.trans hE_pos_up)
      have hx_le : u * ((p₂ - 1) * posWt (Dc cPos)) ≤ u * xFn cPos :=
        Nat.mul_le_mul_left u (Nat.le_add_right _ _)
      exact hstep.trans ((Nat.add_le_add_right hx_le _).trans hsum_lower)
    · have hm'_np : ¬ m'.Prime := by
        intro hm'p
        have hconstE := (evalRoot_eq_zero_prime_iff hm'p hη' E).mp hE_eval
        rcases le_or_gt (E ⟨0, hm'p.pos⟩) 0 with he0_le | he0_gt
        · exact absurd (posWt_eq_zero_iff.mpr fun j ↦ (hconstE j).symm ▸ he0_le) hE_pos.ne'
        · exact absurd (negWt_eq_zero_iff.mpr fun j ↦ (hconstE j).symm ▸ he0_gt.le)
            hE_neg_pos.ne'
      have hp₂_lt_q : p₂ + 2 ≤ q := by
        obtain ⟨r₁, r₂, hr₁, hr₁m', hr₂, hr₂m', hr₁₂, _⟩ :=
          exists_two_least_primes_of_not_prime hm'_gt1 hm'_sq hm'_np
        have hp₁_le_r₁ : p₁ ≤ r₁ := by
          rcases hleast' r₁ hr₁ hr₁m' with h1 | h2
          · exact h1.symm.le
          · omega
        have hr₂_ne_p₁ : r₂ ≠ p₁ := by omega
        have hp₂_le_r₂ : p₂ ≤ r₂ := (hleast' r₂ hr₂ hr₂m').resolve_left hr₂_ne_p₁
        have hr₂_le_q : r₂ ≤ q := hq_max r₂ hr₂ (hr₂m'.trans ⟨q, hm'_mul.symm⟩)
        have hr₂_ne_q : r₂ ≠ q := fun heq ↦ hnqm' (heq ▸ hr₂m')
        rcases hp₂_odd with ⟨k₂, hk₂⟩
        rcases hm_odd.of_dvd_nat hqm with ⟨kq, hkq⟩
        omega
      have hih_E := ih_m' hE_eval hE_pos hE_neg_pos
      have hxy : (p₁ - 1) * (p₂ - 1) ≤ xFn cPos + (p₂ - 1) * negWt (Dc cNeg) := by
        calc
          (p₁ - 1) * (p₂ - 1) ≤ (p₂ - 1) * posWt E + negWt E := hih_E
          _ ≤ (p₂ - 1) * (posWt (Dc cPos) + negWt (Dc cNeg)) + negWt (Dc cPos) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hE_pos_up) hE_neg_up
          _ = xFn cPos + (p₂ - 1) * negWt (Dc cNeg) := by dsimp only [xFn]; ring
      have hx_ge : p₂ ≤ xFn cPos := by
        have hneg_cPos : 1 ≤ negWt (Dc cPos) := hE_neg_pos.trans_le hE_neg_up
        have : p₂ - 1 ≤ (p₂ - 1) * posWt (Dc cPos) :=
          Nat.le_mul_of_pos_right (p₂ - 1) hcPos_pos
        dsimp only [xFn]; omega
      exact (mul_pred_le_of_weighted_ge hp₁_ge3 hp₁₂ hp₂_lt_q hu_pos hu_le_p1 hx_ge
        hxy).trans hsum_lower

private lemma asymmetric_kernel_bound_odd_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {m p₁ p₂ : ℕ} (hm_gt1 : 1 < m) (hm_sq : Squarefree m) (hm_odd : Odd m)
    (hp₁ : p₁.Prime) (hp₁m : p₁ ∣ m) (hp₂_odd : Odd p₂) (hp₁₂ : p₁ + 2 ≤ p₂)
    (hleast : ∀ q : ℕ, q.Prime → q ∣ m → q = p₁ ∨ p₂ ≤ q) {η : R} (hη : IsPrimitiveRoot η m)
    {D : Fin m → ℤ} (heval : evalRoot η D = 0) (hpos : 0 < posWt D) (hneg : 0 < negWt D) :
    (p₁ - 1) * (p₂ - 1) ≤ (p₂ - 1) * posWt D + negWt D := by
  induction m using Nat.strong_induction_on generalizing η with
  | ind m ih =>
    have hp₁_ge3 : 3 ≤ p₁ := by
      rcases hm_odd.of_dvd_nat hp₁m with ⟨k, hk⟩; have := hp₁.two_le; omega
    have hmin_eq : m.minFac = p₁ := by
      have hmf_le : m.minFac ≤ p₁ := Nat.minFac_le_of_dvd hp₁.two_le hp₁m
      rcases hleast m.minFac (Nat.minFac_prime hm_gt1.ne') (Nat.minFac_dvd m) with h1 | h2
      · exact h1
      · omega
    obtain ⟨q, hq, hqm, hq_max⟩ := exists_max_prime_dvd hm_gt1
    set m' := m / q
    have hm'_mul : m' * q = m := Nat.div_mul_cancel hqm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq.pos
    rcases eq_or_lt_of_le hm'_pos with hm'1 | hm'_gt1
    · have hmq : q = m := by rw [← hm'1, one_mul] at hm'_mul; exact hm'_mul
      have hconst := (evalRoot_eq_zero_prime_iff (hmq ▸ hq) hη D).mp heval
      rcases le_or_gt (D ⟨0, by omega⟩) 0 with hd0_le | hd0_gt
      · exact absurd (posWt_eq_zero_iff.mpr fun j ↦ (hconst j).symm ▸ hd0_le) hpos.ne'
      · exact absurd (negWt_eq_zero_iff.mpr fun j ↦ (hconst j).symm ▸ hd0_gt.le) hneg.ne'
    · have hm'_lt : m' < m := Nat.div_lt_self (by omega) hq.one_lt
      have hm'_sq : Squarefree m' := (hm'_mul.symm ▸ hm_sq).of_mul_left
      have hm'_odd : Odd m' := hm_odd.of_dvd_nat ⟨q, hm'_mul.symm⟩
      have hnqm' : ¬ q ∣ m' := fun hqm' ↦
        (Nat.squarefree_iff_prime_squarefree.mp hm_sq q hq)
          (hm'_mul ▸ mul_dvd_mul_right hqm' q)
      have hcop : m'.Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnqm').symm
      have hp₁_lt_q : p₁ < q := by
        have hmf' : m'.minFac.Prime := Nat.minFac_prime hm'_gt1.ne'
        have hmf'_dvd : m'.minFac ∣ m := (Nat.minFac_dvd m').trans ⟨q, hm'_mul.symm⟩
        have hmf'_le : m'.minFac ≤ q := hq_max m'.minFac hmf' hmf'_dvd
        have hmf'_ne : m'.minFac ≠ q := fun heq ↦ hnqm' (heq ▸ Nat.minFac_dvd m')
        have hp₁_le_mf' : p₁ ≤ m'.minFac :=
          hmin_eq ▸ Nat.minFac_le_of_dvd hmf'.two_le hmf'_dvd
        omega
      have hp₁m' : p₁ ∣ m' :=
        (hp₁.dvd_mul.mp (hm'_mul.symm ▸ hp₁m)).resolve_right
          (fun hpq ↦ hp₁_lt_q.ne ((Nat.dvd_prime hq).mp hpq |>.resolve_left hp₁.ne_one))
      have hp₂_le_q : p₂ ≤ q := (hleast q hq hqm).resolve_left hp₁_lt_q.ne'
      have hleast' : ∀ r : ℕ, r.Prime → r ∣ m' → r = p₁ ∨ p₂ ≤ r :=
        fun r hr hrm' ↦ hleast r hr (hrm'.trans ⟨q, hm'_mul.symm⟩)
      have hmin'_eq : m'.minFac = p₁ := by
        have hmf'_le : m'.minFac ≤ p₁ := Nat.minFac_le_of_dvd hp₁.two_le hp₁m'
        rcases hleast' m'.minFac (Nat.minFac_prime hm'_gt1.ne') (Nat.minFac_dvd m') with h1 | h2
        · exact h1
        · omega
      have hη' : IsPrimitiveRoot (η ^ q) m' :=
        hη.pow (by omega) (hm'_mul.symm.trans (mul_comm m' q))
      let equiv := crtFinEquiv hm'_pos hq.pos hcop hm'_mul
      let Dc : Fin q → Fin m' → ℤ := fun c j ↦ D (equiv (j, c))
      have hpos_sum : ∑ c : Fin q, posWt (Dc c) = posWt D := by
        simp only [posWt, Dc]
        rw [← Fintype.sum_prod_type_right
          (f := fun jc : Fin m' × Fin q ↦ posPart (D (equiv jc))),
          equiv.sum_comp (fun x ↦ posPart (D x))]
      have hneg_sum : ∑ c : Fin q, negWt (Dc c) = negWt D := by
        simp only [negWt, Dc]
        rw [← Fintype.sum_prod_type_right
          (f := fun jc : Fin m' × Fin q ↦ negPart (D (equiv jc))),
          equiv.sum_comp (fun x ↦ negPart (D x))]
      have hcrt := evalRoot_crt_eq hm'_pos hq.pos hcop hm'_mul hη.pow_eq_one D
      rw [heval] at hcrt
      have hconst_eval :=
        (sum_evalRoot_mul_pow_eq_zero_iff hm'_pos hq hnqm' hm'_mul hη Dc).mp hcrt.symm
      exact asymmetric_kernel_step_branch hm'_gt1 hm'_sq hm_odd hq hqm hm'_mul hnqm'
        hq_max hp₁_ge3 hp₂_odd hp₁₂ hp₂_le_q hmin'_eq hleast' hη'
        (fun hE_eval hE_pos hE_neg ↦
          ih m' hm'_lt hm'_gt1 hm'_sq hm'_odd hp₁m' hleast' hη' hE_eval hE_pos hE_neg)
        hpos hpos_sum hneg_sum hconst_eval

private lemma odd_squarefree_step_of_ih {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {m p n p₁ p₂ s : ℕ} {η : R} (hm_gt1 : 1 < m) (hm_sq : Squarefree m) (hm_odd : Odd m)
    (hp : p.Prime) (hmul : m * p = n) (hp₁ : p₁.Prime) (hp₁m : p₁ ∣ m) (hp₂ : p₂.Prime)
    (hp₂m : p₂ ∣ m) (hp₁₂ : p₁ + 2 ≤ p₂) (hp₂p : p₂ + 2 ≤ p)
    (hleast : ∀ q : ℕ, q.Prime → q ∣ m → q = p₁ ∨ p₂ ≤ q) (hη : IsPrimitiveRoot η m)
    (ih_m : ∀ {t : ℕ} {e' : Fin t → ℕ}, ∑ i : Fin t, η ^ e' i = 0 →
      t ∈ rootsOfUnity.vanishingWeightSubmonoid m)
    (F : Fin p → Fin m → ℕ) (hs_eq : ∑ b : Fin p, vecWt (F b) = s)
    (hconst : ∀ b : Fin p,
      evalRoot η (fun x : Fin m ↦ (F b x : ℤ)) =
        evalRoot η (fun x : Fin m ↦ (F ⟨0, hp.pos⟩ x : ℤ))) :
    s ∈ rootsOfUnity.vanishingWeightSubmonoid n := by
  induction s using Nat.strong_induction_on generalizing F with
  | ind s ih_s =>
    have hWm_le : rootsOfUnity.vanishingWeightSubmonoid m ≤
        rootsOfUnity.vanishingWeightSubmonoid n :=
      rootsOfUnity.vanishingWeightSubmonoid_mono ⟨p, hmul.symm⟩
    by_cases h0_eval : evalRoot η (fun x : Fin m ↦ (F ⟨0, hp.pos⟩ x : ℤ)) = 0
    · rw [← hs_eq]
      refine sum_mem fun b _ ↦ ?_
      obtain ⟨e', he'⟩ := exists_sum_pow_eq_evalRoot_natCast η (F b)
      rw [hconst b, h0_eval] at he'
      exact hWm_le (ih_m he')
    · let hne_p : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
      obtain ⟨bMin, _, hbMin⟩ := Finset.exists_min_image Finset.univ (fun b ↦ vecWt (F b)) hne_p
      by_cases hall_eq : ∀ b : Fin p, vecWt (F b) = vecWt (F bMin)
      · have hs_mul : s = vecWt (F bMin) * p := by
          rw [← hs_eq]
          simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_comm p _]
        rw [hs_mul]
        exact rootsOfUnity.mul_mem_vanishingWeightSubmonoid_of_prime_dvd _ hp
          (hmul ▸ dvd_mul_left p m)
      · push Not at hall_eq
        obtain ⟨bMax, hbMax_ne⟩ := hall_eq
        have hbMax_gt : vecWt (F bMin) < vecWt (F bMax) :=
          lt_of_le_of_ne (hbMin bMax (Finset.mem_univ bMax)) hbMax_ne.symm
        let D : Fin m → ℤ := fun x ↦ (F bMin x : ℤ) - (F bMax x : ℤ)
        have hD_eval : evalRoot η D = 0 := by
          change evalRoot η ((fun x ↦ (F bMin x : ℤ)) - (fun x ↦ (F bMax x : ℤ))) = 0
          rw [evalRoot_sub, hconst bMin, hconst bMax, sub_self]
        rcases Nat.eq_zero_or_pos (posWt D) with hD_pos0 | hD_pos
        · have hpt_le : ∀ x : Fin m, F bMin x ≤ F bMax x := fun x ↦ by
            have hx := posWt_eq_zero_iff.mp hD_pos0 x
            dsimp only [D] at hx; omega
          let g : Fin m → ℕ := fun x ↦ F bMax x - F bMin x
          have hg_add : ∀ x : Fin m, F bMin x + g x = F bMax x := fun x ↦ by
            have := hpt_le x; dsimp only [g]; omega
          have hwt_add : vecWt (F bMin) + vecWt g = vecWt (F bMax) := by
            simp only [vecWt, ← Finset.sum_add_distrib, hg_add]
          have hg_eval : evalRoot η (fun x : Fin m ↦ (g x : ℤ)) = 0 := by
            have hg_eq : (fun x : Fin m ↦ (g x : ℤ)) = -D := by
              ext x; have := hpt_le x; dsimp only [g, D, Pi.neg_apply]; omega
            rw [hg_eq, evalRoot_neg, hD_eval, neg_zero]
          obtain ⟨eg, heg⟩ := exists_sum_pow_eq_evalRoot_natCast η g
          rw [hg_eval] at heg
          let F' : Fin p → Fin m → ℕ := fun b ↦ if b = bMax then F bMin else F b
          set s' : ℕ := ∑ b : Fin p, vecWt (F' b) with hs'_def
          have hs'_add : s' + vecWt g = s := by
            have hs_split := (Finset.add_sum_erase Finset.univ (fun b ↦ vecWt (F b))
              (Finset.mem_univ bMax)).symm
            have hs'_split := (Finset.add_sum_erase Finset.univ (fun b ↦ vecWt (F' b))
              (Finset.mem_univ bMax)).symm
            have herase_eq : ∑ b ∈ Finset.univ.erase bMax, vecWt (F' b) =
                ∑ b ∈ Finset.univ.erase bMax, vecWt (F b) :=
              Finset.sum_congr rfl fun b hb ↦ by simp [F', (Finset.mem_erase.mp hb).1]
            have hbMax_F' : vecWt (F' bMax) = vecWt (F bMin) := by simp [F']
            rw [hs'_def, ← hs_eq, hs_split, hs'_split, herase_eq, hbMax_F']; omega
          have hF'_const : ∀ b : Fin p,
              evalRoot η (fun x : Fin m ↦ (F' b x : ℤ)) =
                evalRoot η (fun x : Fin m ↦ (F' ⟨0, hp.pos⟩ x : ℤ)) := by
            have hall_F' : ∀ b : Fin p,
                evalRoot η (fun x : Fin m ↦ (F' b x : ℤ)) =
                  evalRoot η (fun x : Fin m ↦ (F ⟨0, hp.pos⟩ x : ℤ)) := fun b ↦ by
              by_cases hbb : b = bMax <;> simp [F', hbb, hconst]
            exact fun b ↦ (hall_F' b).trans (hall_F' ⟨0, hp.pos⟩).symm
          rw [← hs'_add]
          exact add_mem (ih_s s' (by omega) F' rfl hF'_const) (hWm_le (ih_m heg))
        · have hD_diff : (posWt D : ℤ) - (negWt D : ℤ) =
              (vecWt (F bMin) : ℤ) - (vecWt (F bMax) : ℤ) := by
            rw [natCast_posWt_sub_negWt]
            simp only [D, Finset.sum_sub_distrib, vecWt, Nat.cast_sum]
          have hpos_le : posWt D ≤ vecWt (F bMin) :=
            Finset.sum_le_sum fun x _ ↦ by simp only [posPart, D]; omega
          have hneg_le : negWt D ≤ vecWt (F bMax) :=
            Finset.sum_le_sum fun x _ ↦ by simp only [negPart, D]; omega
          have hkern := asymmetric_kernel_bound_odd_squarefree hm_gt1 hm_sq hm_odd hp₁ hp₁m
            (hm_odd.of_dvd_nat hp₂m) hp₁₂ hleast hη hD_eval hD_pos (by omega)
          have hs_lower : (p - 1) * vecWt (F bMin) + vecWt (F bMax) ≤ s := by
            rw [← hs_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ bMax)]
            have herase_card : (Finset.univ.erase bMax).card = p - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ bMax), Finset.card_univ,
                Fintype.card_fin]
            have herase_le : (p - 1) * vecWt (F bMin) ≤
                ∑ b ∈ Finset.univ.erase bMax, vecWt (F b) := by
              rw [← herase_card]
              simpa only [Finset.sum_const, smul_eq_mul] using
                Finset.sum_le_sum fun b _ ↦ hbMin b (Finset.mem_univ b)
            omega
          have hs_thresh : (p₁ - 1) * (p₂ - 1) ≤ s :=
            (hkern.trans (Nat.add_le_add (Nat.mul_le_mul (by omega) hpos_le) hneg_le)).trans
              hs_lower
          exact rootsOfUnity.mem_vanishingWeightSubmonoid_of_le_mul_pred hp₁ hp₂ (by omega)
            (hp₁m.trans ⟨p, hmul.symm⟩) (hp₂m.trans ⟨p, hmul.symm⟩) hs_thresh

end IsPrimitiveRoot

end InternalLamLeungHelpers

section MainLamLeungTheorems

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

namespace IsPrimitiveRoot

/-- Asymmetric vanishing bound at odd squarefree orders: if $m$ is an odd squarefree integer and
$p_1 \ne p_2$ are distinct primes dividing $m$ such that $p_1$ and $p_2$ are the two smallest
prime divisors of $m$, then for any primitive $m$-th root of unity $\eta \in R$ in a
characteristic-zero integral domain $R$, any equality
$\sum_{i = 0}^{s_1 - 1} \eta^{e_1(i)} = \sum_{j = 0}^{s_2 - 1} \eta^{e_2(j)}$ between nonempty
power sums ($s_1 > 0$, $s_2 > 0$) sharing no common term ($\eta^{e_1(i)} \ne \eta^{e_2(j)}$ for all
$i, j$) satisfies $(p_1 - 1)(p_2 - 1) \le (p_2 - 1) s_1 + s_2$. -/
theorem mul_pred_le_of_sum_pow_eq_sum_pow {m p₁ p₂ s₁ s₂ : ℕ} {η : R} (hm_sq : Squarefree m)
    (hm_odd : Odd m) (hp₁ : p₁.Prime) (hp₁m : p₁ ∣ m) (hp₂ : p₂.Prime) (hp₂m : p₂ ∣ m)
    (hne : p₁ ≠ p₂) (hmin : ∀ q : ℕ, q.Prime → q ∣ m → p₁ ≤ q)
    (hleast : ∀ q : ℕ, q.Prime → q ∣ m → q ≠ p₁ → p₂ ≤ q)
    (hη : IsPrimitiveRoot η m) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {e₁ : Fin s₁ → ℕ}
    {e₂ : Fin s₂ → ℕ} (hdisj : ∀ i j, η ^ e₁ i ≠ η ^ e₂ j)
    (heq : ∑ i : Fin s₁, η ^ e₁ i = ∑ j : Fin s₂, η ^ e₂ j) :
    (p₁ - 1) * (p₂ - 1) ≤ (p₂ - 1) * s₁ + s₂ := by
  have hm_pos : 0 < m := by rcases hm_odd with ⟨k, hk⟩; omega
  have hm_gt1 : 1 < m := by
    have := Nat.le_of_dvd hm_pos hp₁m; have := hp₁.two_le; omega
  have hp₁_lt_p₂ : p₁ < p₂ := lt_of_le_of_ne (hmin p₂ hp₂ hp₂m) hne
  have hp₂_odd : Odd p₂ := hm_odd.of_dvd_nat hp₂m
  have hp₁₂_gap : p₁ + 2 ≤ p₂ := by
    rcases hm_odd.of_dvd_nat hp₁m with ⟨k₁, hk₁⟩
    rcases hp₂_odd with ⟨k₂, hk₂⟩; omega
  have hleast_or : ∀ q : ℕ, q.Prime → q ∣ m → q = p₁ ∨ p₂ ≤ q := fun q hq hqm ↦ by
    rcases eq_or_ne q p₁ with rfl | hqne
    · exact Or.inl rfl
    · exact Or.inr (hleast q hq hqm hqne)
  let g₁ := modHist (n := m) e₁
  let g₂ := modHist (n := m) e₂
  have hsupp : ∀ x : Fin m, g₁ x = 0 ∨ g₂ x = 0 := by
    intro x
    by_contra! hboth
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
    have hpow_i : η ^ e₁ i = η ^ x.val := by
      have hd := (Nat.div_add_mod (e₁ i) m).symm
      conv_lhs => rw [hd]
      rw [(Finset.mem_filter.mp hi).2, pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
    have hpow_j : η ^ e₂ j = η ^ x.val := by
      have hd := (Nat.div_add_mod (e₂ j) m).symm
      conv_lhs => rw [hd]
      rw [(Finset.mem_filter.mp hj).2, pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
    exact hdisj i j (hpow_i.trans hpow_j.symm)
  let D : Fin m → ℤ := fun x ↦ (g₁ x : ℤ) - (g₂ x : ℤ)
  have hpos_D : posWt D = s₁ := by
    have hpt : ∀ x : Fin m, posPart (D x) = g₁ x := fun x ↦ by
      rcases hsupp x with h0 | h0 <;> simp [posPart, D, h0]
    simp_rw [posWt, hpt]
    exact vecWt_modHist hm_pos e₁
  have hneg_D : negWt D = s₂ := by
    have hpt : ∀ x : Fin m, negPart (D x) = g₂ x := fun x ↦ by
      rcases hsupp x with h0 | h0 <;> simp [negPart, D, h0]
    simp_rw [negWt, hpt]
    exact vecWt_modHist hm_pos e₂
  have heval_D : evalRoot η D = 0 := by
    change evalRoot η ((fun x : Fin m ↦ (g₁ x : ℤ)) - (fun x : Fin m ↦ (g₂ x : ℤ))) = 0
    rw [evalRoot_sub, evalRoot_modHist (n := m) hm_pos hη.pow_eq_one e₁,
      evalRoot_modHist (n := m) hm_pos hη.pow_eq_one e₂, heq, sub_self]
  rw [← hpos_D, ← hneg_D]
  exact asymmetric_kernel_bound_odd_squarefree hm_gt1 hm_sq hm_odd hp₁ hp₁m hp₂_odd hp₁₂_gap
    hleast_or hη heval_D (hpos_D.symm ▸ hs₁) (hneg_D.symm ▸ hs₂)

/-- Lam--Leung vanishing sum theorem for primitive roots of unity: over a characteristic-zero
integral domain $R$, if $\zeta \in R$ is a primitive $n$-th root of unity ($n \ne 0$) and
$\sum_{i = 0}^{s - 1} \zeta^{e_i} = 0$, then $s$ belongs to
`rootsOfUnity.vanishingWeightSubmonoid` at $n$. -/
theorem mem_vanishingWeightSubmonoid_of_sum_pow_eq_zero {n s : ℕ} {ζ : R} (hn : n ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) {e : Fin s → ℕ} (hsum : ∑ i : Fin s, ζ ^ e i = 0) :
    s ∈ rootsOfUnity.vanishingWeightSubmonoid n := by
  induction n using Nat.strong_induction_on generalizing ζ s with
  | ind n ih =>
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    rcases eq_or_lt_of_le hn_pos with hn1 | hn_gt1
    · rw [← hn1] at hζ ⊢
      have hζ1 : ζ = 1 := by simpa only [pow_one] using (IsPrimitiveRoot.iff_def ζ 1).mp hζ |>.1
      simp only [hζ1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hsum
      rw [hsum]
      exact zero_mem _
    · by_cases hsq : Squarefree n
      · obtain ⟨p, hp, hpn, hp_max⟩ := exists_max_prime_dvd hn_gt1
        set m := n / p
        have hm_mul : m * p = n := Nat.div_mul_cancel hpn
        have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp.pos
        rcases eq_or_lt_of_le hm_pos with hm1 | hm_gt1
        · have hnp : p = n := by rw [← hm1, one_mul] at hm_mul; exact hm_mul
          have hn_prime : n.Prime := hnp ▸ hp
          have hζ_p1 : IsPrimitiveRoot ζ (n ^ 1) := by simpa only [pow_one] using hζ
          have hmem :=
            (hζ_p1.exists_sum_pow_eq_zero_prime_pow_iff_mem_vanishingWeightSubmonoid hn_prime
              Nat.one_pos).mp ⟨e, hsum⟩
          simpa only [pow_one] using hmem
        · have hm_lt : m < n := Nat.div_lt_self hn_pos hp.one_lt
          have hm_sq : Squarefree m := (hm_mul.symm ▸ hsq).of_mul_left
          have hnpm : ¬ p ∣ m := fun hpm ↦
            (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
              (hm_mul ▸ mul_dvd_mul_right hpm p)
          by_cases hm_prime : m.Prime
          · have hmp_ne : m ≠ p := fun heq ↦ hnpm (heq ▸ dvd_rfl)
            exact mem_vanishingWeightSubmonoid_of_mul_primes hm_prime hp hmp_ne hm_mul hζ hsum
          · have hη : IsPrimitiveRoot (ζ ^ p) m :=
              hζ.pow hn_pos (hm_mul.symm.trans (mul_comm m p))
            obtain ⟨F, hs_sum, hconst⟩ := exists_crt_nat_fibers hm_pos hp hnpm hm_mul hζ hsum
            obtain ⟨p₁, p₂, hp₁, hp₁m, hp₂, hp₂m, hp₁_lt_p₂, hleast⟩ :=
              exists_two_least_primes_of_not_prime hm_gt1 hm_sq hm_prime
            have hp₂_lt_p : p₂ < p := lt_of_le_of_ne
              (hp_max p₂ hp₂ (hp₂m.trans ⟨p, hm_mul.symm⟩)) (fun heq ↦ hnpm (heq ▸ hp₂m))
            by_cases h2 : 2 ∣ n
            · by_cases h0_eval : evalRoot (ζ ^ p) (fun x : Fin m ↦ (F ⟨0, hp.pos⟩ x : ℤ)) = 0
              · rw [← hs_sum]
                refine sum_mem fun b _ ↦ ?_
                obtain ⟨e', he'⟩ := exists_sum_pow_eq_evalRoot_natCast (ζ ^ p) (F b)
                rw [hconst b, h0_eval] at he'
                exact rootsOfUnity.vanishingWeightSubmonoid_mono ⟨p, hm_mul.symm⟩
                  (ih m hm_lt (by omega) hη he')
              · have hp_le_s : p ≤ s := by
                  rw [← hs_sum]
                  have h1 : ∀ b : Fin p, 1 ≤ vecWt (F b) := fun b ↦
                    vecWt_pos_of_evalRoot_ne_zero (fun h0 ↦ h0_eval ((hconst b).symm.trans h0))
                  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                    mul_one] using Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ h1 b
                have hp₂_ge3 : 3 ≤ p₂ := by have := hp₁.two_le; omega
                exact rootsOfUnity.mem_vanishingWeightSubmonoid_of_two_dvd_of_odd_prime_dvd h2
                  hp₂ (hp₂.odd_of_ne_two (by omega)) (hp₂m.trans ⟨p, hm_mul.symm⟩)
                  (hp₂_lt_p.le.trans hp_le_s)
            · have hn_odd : Odd n := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2)
              have hm_odd : Odd m := hn_odd.of_dvd_nat ⟨p, hm_mul.symm⟩
              have hp₁₂_gap : p₁ + 2 ≤ p₂ := by
                rcases hm_odd.of_dvd_nat hp₁m with ⟨k₁, hk₁⟩
                rcases hm_odd.of_dvd_nat hp₂m with ⟨k₂, hk₂⟩; omega
              have hp₂p_gap : p₂ + 2 ≤ p := by
                rcases hm_odd.of_dvd_nat hp₂m with ⟨k₂, hk₂⟩
                rcases hn_odd.of_dvd_nat hpn with ⟨kp, hkp⟩; omega
              exact odd_squarefree_step_of_ih hm_gt1 hm_sq hm_odd hp hm_mul hp₁ hp₁m hp₂ hp₂m
                hp₁₂_gap hp₂p_gap hleast hη (fun he' ↦ ih m hm_lt (by omega) hη he')
                F hs_sum hconst
      · rw [Nat.squarefree_iff_prime_squarefree] at hsq
        push Not at hsq
        obtain ⟨p, hp, hpp_dvd⟩ := hsq
        have hdvd : p ∣ n := (dvd_mul_left p p).trans hpp_dvd
        have hpm : p ∣ n / p := by
          refine Nat.dvd_of_mul_dvd_mul_left hp.pos ?_
          rwa [mul_comm p (n / p), Nat.div_mul_cancel hdvd]
        have hm_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hp.pos
        have hm_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
        have hη : IsPrimitiveRoot (ζ ^ p) (n / p) :=
          hζ.pow hn_pos (mul_comm (n / p) p ▸ (Nat.div_mul_cancel hdvd).symm)
        rw [← vecWt_modHist hp.pos e]
        refine sum_mem fun b _ ↦ ?_
        obtain ⟨e', he'⟩ := exists_fiber_sum_pow_eq_zero_of_dvd_div hn hp hdvd hpm hζ hsum b
        exact rootsOfUnity.vanishingWeightSubmonoid_mono ⟨p, (Nat.div_mul_cancel hdvd).symm⟩
          (ih (n / p) hm_lt hm_pos.ne' hη he')

/-- Contrapositive of the Lam--Leung theorem for primitive roots of unity: if
$s \notin \mathrm{rootsOfUnity.vanishingWeightSubmonoid}\; n$ ($n \ne 0$), then no sum of $s$
powers of a primitive $n$-th root of unity $\zeta$ in a characteristic-zero integral domain $R$
can vanish. -/
theorem sum_pow_ne_zero_of_notMem_vanishingWeightSubmonoid {n s : ℕ} {ζ : R} (hn : n ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (hs : s ∉ rootsOfUnity.vanishingWeightSubmonoid n)
    (e : Fin s → ℕ) :
    ∑ i : Fin s, ζ ^ e i ≠ 0 :=
  fun hsum ↦ hs (hζ.mem_vanishingWeightSubmonoid_of_sum_pow_eq_zero hn hsum)

/-- Exact Lam--Leung weight characterization for primitive $n$-th roots of unity ($n \ne 0$) over
any characteristic-zero integral domain $R$: a vanishing sum of powers of $\zeta$ of length $s$
exists if and only if $s$ belongs to `rootsOfUnity.vanishingWeightSubmonoid` at $n$. -/
theorem exists_sum_pow_eq_zero_iff_mem_vanishingWeightSubmonoid {n s : ℕ} {ζ : R} (hn : n ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) :
    (∃ e : Fin s → ℕ, ∑ i : Fin s, ζ ^ e i = 0) ↔
      s ∈ rootsOfUnity.vanishingWeightSubmonoid n :=
  ⟨fun ⟨_, hsum⟩ ↦ hζ.mem_vanishingWeightSubmonoid_of_sum_pow_eq_zero hn hsum,
    hζ.exists_sum_pow_eq_zero_of_mem_vanishingWeightSubmonoid hn⟩

/-- Three-way equivalence (`List.TFAE`) for a primitive $n$-th root of unity $\zeta$ ($n \ne 0$)
in a characteristic-zero integral domain $R$: existence of a vanishing sum of $s$ powers of
$\zeta$, existence of $s$ monomials in $\mathbb{Z}[X]$ whose sum is divisible by $\Phi_n(X)$, and
membership $s \in \mathrm{rootsOfUnity.vanishingWeightSubmonoid}\; n$. -/
theorem vanishing_sum_tfae {n s : ℕ} {ζ : R} (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) :
    List.TFAE
      [∃ e : Fin s → ℕ, ∑ i : Fin s, ζ ^ e i = 0,
       ∃ e : Fin s → ℕ,
         Polynomial.cyclotomic n ℤ ∣ ∑ i : Fin s, (Polynomial.X : Polynomial ℤ) ^ e i,
       s ∈ rootsOfUnity.vanishingWeightSubmonoid n] := by
  tfae_have 1 ↔ 2 := exists_congr (hζ.sum_pow_eq_zero_iff_cyclotomic_int_dvd hn)
  tfae_have 1 ↔ 3 := hζ.exists_sum_pow_eq_zero_iff_mem_vanishingWeightSubmonoid hn
  tfae_finish

end IsPrimitiveRoot

namespace rootsOfUnity

/-- General Lam--Leung theorem for arbitrary sums of $n$-th roots of unity: over a
characteristic-zero integral domain $R$, if $n \ne 0$, $u_i^n = 1$ for all $i : \mathrm{Fin}\; s$,
and $\sum_{i = 0}^{s - 1} u_i = 0$, then $s \in \mathrm{rootsOfUnity.vanishingWeightSubmonoid}\; n$.
-/
theorem mem_vanishingWeightSubmonoid_of_sum_eq_zero {n s : ℕ} (hn : n ≠ 0) {u : Fin s → R}
    (hu : ∀ i, u i ^ n = 1) (hsum : ∑ i : Fin s, u i = 0) :
    s ∈ vanishingWeightSubmonoid n := by
  obtain ⟨d, hd_ne, hd_dvd, ζ, hζ, hpow⟩ := exists_isPrimitiveRoot_dvd_of_pow_eq_one (R := R) hn
  choose e _ he using fun i ↦ hpow (u i) (hu i)
  have hsum' : ∑ i : Fin s, ζ ^ e i = 0 := by simpa only [he] using hsum
  exact vanishingWeightSubmonoid_mono hd_dvd
    (hζ.mem_vanishingWeightSubmonoid_of_sum_pow_eq_zero hd_ne hsum')

/-- If $s \notin \mathrm{rootsOfUnity.vanishingWeightSubmonoid}\; n$ ($n \ne 0$), then no sum of
$s$ $n$-th roots of unity ($u_i^n = 1$) in a characteristic-zero integral domain $R$ can vanish. -/
theorem sum_ne_zero_of_notMem_vanishingWeightSubmonoid {n s : ℕ} (hn : n ≠ 0)
    (hs : s ∉ vanishingWeightSubmonoid n) {u : Fin s → R} (hu : ∀ i, u i ^ n = 1) :
    ∑ i : Fin s, u i ≠ 0 :=
  fun hsum ↦ hs (mem_vanishingWeightSubmonoid_of_sum_eq_zero hn hu hsum)

end rootsOfUnity

end MainLamLeungTheorems

section CompositeWitnesses

namespace IsPrimitiveRoot

/-- Explicit $5$-term vanishing sum witness at the composite order $n = 6$: for any primitive
$6$-th root of unity $\zeta$ in an integral domain $R$, the $5$ powers with exponent tuple
$(0, 3, 0, 2, 4)$ satisfy $\sum_{i = 0}^4 \zeta^{e_i} = (1 + \zeta^3) + (1 + \zeta^2 + \zeta^4) = 0$
with $2 \nmid 5$ and $3 \nmid 5$. -/
theorem sum_pow_six_five_eq_zero {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 6) :
    ∑ i : Fin 5, ζ ^ (![0, 3, 0, 2, 4] i) = 0 ∧ ¬ 2 ∣ 5 ∧ ¬ 3 ∣ 5 := by
  refine ⟨?_, by decide, by decide⟩
  have h2 := hζ.sum_pow_mul_div_prime_eq_zero (by decide) Nat.prime_two ⟨3, rfl⟩
  have h3 := hζ.sum_pow_mul_div_prime_eq_zero (by decide) Nat.prime_three ⟨2, rfl⟩
  rw [Fin.sum_univ_two] at h2
  rw [Fin.sum_univ_three] at h3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
    show 6 / 2 = 3 by decide, show 6 / 3 = 2 by decide, show 2 * 2 = 4 by decide] at h2 h3
  rw [Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    ζ ^ 0 + ζ ^ 3 + ζ ^ 0 + ζ ^ 2 + ζ ^ 4 = (ζ ^ 0 + ζ ^ 3) + (ζ ^ 0 + ζ ^ 2 + ζ ^ 4) := by ring
    _ = 0 := by rw [h2, h3, add_zero]

end IsPrimitiveRoot

namespace rootsOfUnity

/-- Sharpness witness at the largest Frobenius gap $s = 7$ of $W(15)$: over any characteristic-zero
integral domain $R$, no $7$-term sum of $15$-th roots of unity can vanish, even though
$(15).\mathrm{minFac} = 3 < 7$. -/
theorem sum_ne_zero_fifteen_seven {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u : Fin 7 → R} (hu : ∀ i, u i ^ 15 = 1) :
    ∑ i : Fin 7, u i ≠ 0 ∧ (15).minFac < 7 :=
  ⟨sum_ne_zero_of_notMem_vanishingWeightSubmonoid (by decide)
      seven_notMem_vanishingWeightSubmonoid_fifteen hu,
    lt_of_le_of_lt (Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) ⟨5, rfl⟩) (by decide)⟩

/-- Sharpness witness at the Frobenius gap $s = 6$ of $W(35)$: over any characteristic-zero
integral domain $R$, no $6$-term sum of $35$-th roots of unity can vanish, even though
$(35).\mathrm{minFac} = 5 < 6$. -/
theorem sum_ne_zero_thirtyFive_six {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u : Fin 6 → R} (hu : ∀ i, u i ^ 35 = 1) :
    ∑ i : Fin 6, u i ≠ 0 ∧ (35).minFac < 6 :=
  ⟨sum_ne_zero_of_notMem_vanishingWeightSubmonoid (by decide)
      six_notMem_vanishingWeightSubmonoid_thirtyFive hu,
    lt_of_le_of_lt (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) ⟨7, rfl⟩) (by decide)⟩

end rootsOfUnity

end CompositeWitnesses
