module

public import PaperLib.NumberTheory.Analytic.RomanoffSumset.GaussSum
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.KloostermanSum
public import PaperLib.NumberTheory.Analytic.RomanoffSumset.SelbergSieveWeight

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite-Prime Factorization and Upper Bound for the Quaternary Singular Series

Local-factor arithmetic for the quaternary singular series
$$\mathfrak{S}(D; m) = \sum_{q = 1}^{\infty} \frac{S(q; D, 0, m, 0)}{q^4}$$
associated with squarefree divisibility tuples $D : \mathrm{Fin}\,4 \to \mathbb{N}$ and nonzero
integers $m$:

1. **Higher prime-power vanishing** (`quatKloostermanSum_prime_pow_eq_zero`): for every odd prime
   $p \nmid m$, every $k \ge 2$, and every squarefree tuple $D$, $S(p^k; D, 0, m, 0) = 0$.
2. **Prime-modulus local factor identity** (`one_add_quatKloostermanSum_prime_div_eq`): for every
   odd prime $p$ and $I = \{j : p \mid D_j\}$,
   $1 + S(p; D, 0, m, 0) / p^4 = p^{|I|} N_p(m; I) / p^3$.
3. **Finite-prime factorization** (`singularSeries_div_prod_eq_mul_local`): for every squarefree
   $d$ coprime to $210 |m|$ and $D_I(j) = \prod_{p \mid d,\, j \in I(p)} p$,
   $\mathfrak{S}(D_I; m) / \prod_j D_I(j) =
   \mathfrak{S}(1; m) \prod_{p \mid d} N_p(m; I(p)) / N_p(m)$.
4. **Global upper bound** (`norm_singularSeries_one_le`):
   $\|\mathfrak{S}(1; m)\| \le 6 \prod_{p \mid |m|} (1 + 3/p)$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.quatKloostermanSum_prime_pow_eq_zero`
- `PaperLib.NumberTheory.RomanoffSumset.one_add_quatKloostermanSum_prime_div_eq`
- `PaperLib.NumberTheory.RomanoffSumset.singularSeries_div_prod_eq_mul_local`
- `PaperLib.NumberTheory.RomanoffSumset.norm_singularSeries_one_le`

## References

- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**,
  Amer. Math. Soc., Providence, RI, 2004. DOI: `10.1090/coll/053`.
- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Mathematica **49** (1926), 407–464. DOI: `10.1007/bf02566742`.
-/

public section

open Finset

namespace PaperLib.NumberTheory.RomanoffSumset

/-! ### 1. Higher Prime-Power Vanishing -/

private lemma quadGaussSum_prime_pow_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ r : ℕ, 1 ≤ r → ∀ {b₁ b₂ : ℤ}, ¬ (p : ℤ) ∣ b₁ → ¬ (p : ℤ) ∣ b₂ →
      (p : ℤ) ∣ b₁ - b₂ → quadGaussSum (p ^ r) b₁ 0 = quadGaussSum (p ^ r) b₂ 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr b₁ b₂ hb₁ hb₂ hsub
    rcases r with _ | r
    · omega
    rcases r with _ | r
    · simpa [pow_one] using quadGaussSum_congr_mod (q := p) hsub (dvd_zero _)
    rcases r with _ | r
    · rw [quadGaussSum_prime_sq hp hp2 hb₁, quadGaussSum_prime_sq hp hp2 hb₂]
    · rw [quadGaussSum_prime_pow_add_two hp hp2 hb₁ (r + 1),
        quadGaussSum_prime_pow_add_two hp hp2 hb₂ (r + 1),
        ih (r + 1) (by omega) (by omega) hb₁ hb₂ hsub]

private lemma quadGaussSum_prime_pow_sqf_mod_p {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 2 ≤ k) {d : ℕ} (hd : Squarefree d) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s)
    {a₁ a₂ : ℤ} (ha₁ : ¬ (p : ℤ) ∣ a₁) (ha₂ : ¬ (p : ℤ) ∣ a₂) (hsub : (p : ℤ) ∣ a₁ - a₂) :
    quadGaussSum (p ^ k) (s * a₁ * (d : ℤ) ^ 2) 0 =
      quadGaussSum (p ^ k) (s * a₂ * (d : ℤ) ^ 2) 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hpd : p ∣ d
  · rcases hpd with ⟨d', rfl⟩
    have hnd' : ¬ p ∣ d' := fun h ↦ by
      have hsq : p * p ∣ p * d' := mul_dvd_mul_left p h
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    have hnd'Z : ¬ (p : ℤ) ∣ (d' : ℤ) := fun h ↦ hnd' (Int.ofNat_dvd.mp h)
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hrew : ∀ a : ℤ,
        s * a * ((p * d' : ℕ) : ℤ) ^ 2 = (s * a * (d' : ℤ) ^ 2) * (p : ℤ) ^ 2 := fun a ↦ by
      push_cast; ring
    rw [hrew a₁, hrew a₂, quadGaussSum_prime_pow_add_two_mul_sq hp.one_le r,
      quadGaussSum_prime_pow_add_two_mul_sq hp.one_le r]
    congr 1
    rcases r with _ | r
    · simp
    · have hnd1 : ¬ (p : ℤ) ∣ s * a₁ * (d' : ℤ) ^ 2 := fun h ↦ by
        rcases hpZ.dvd_or_dvd h with h1 | h2
        · rcases hpZ.dvd_or_dvd h1 with h1' | h2'
          · exact hs h1'
          · exact ha₁ h2'
        · exact hnd'Z (hpZ.dvd_of_dvd_pow h2)
      have hnd2 : ¬ (p : ℤ) ∣ s * a₂ * (d' : ℤ) ^ 2 := fun h ↦ by
        rcases hpZ.dvd_or_dvd h with h1 | h2
        · rcases hpZ.dvd_or_dvd h1 with h1' | h2'
          · exact hs h1'
          · exact ha₂ h2'
        · exact hnd'Z (hpZ.dvd_of_dvd_pow h2)
      have hdiff : (p : ℤ) ∣ s * a₁ * (d' : ℤ) ^ 2 - s * a₂ * (d' : ℤ) ^ 2 := by
        rw [show s * a₁ * (d' : ℤ) ^ 2 - s * a₂ * (d' : ℤ) ^ 2 =
            (a₁ - a₂) * (s * (d' : ℤ) ^ 2) by ring]
        exact dvd_mul_of_dvd_left hsub _
      exact quadGaussSum_prime_pow_mod_p hp hp2 (r + 1) (by omega) hnd1 hnd2 hdiff
  · have hndZ : ¬ (p : ℤ) ∣ (d : ℤ) := fun h ↦ hpd (Int.ofNat_dvd.mp h)
    have hnd1 : ¬ (p : ℤ) ∣ s * a₁ * (d : ℤ) ^ 2 := fun h ↦ by
      rcases hpZ.dvd_or_dvd h with h1 | h2
      · rcases hpZ.dvd_or_dvd h1 with h1' | h2'
        · exact hs h1'
        · exact ha₁ h2'
      · exact hndZ (hpZ.dvd_of_dvd_pow h2)
    have hnd2 : ¬ (p : ℤ) ∣ s * a₂ * (d : ℤ) ^ 2 := fun h ↦ by
      rcases hpZ.dvd_or_dvd h with h1 | h2
      · rcases hpZ.dvd_or_dvd h1 with h1' | h2'
        · exact hs h1'
        · exact ha₂ h2'
      · exact hndZ (hpZ.dvd_of_dvd_pow h2)
    have hdiff : (p : ℤ) ∣ s * a₁ * (d : ℤ) ^ 2 - s * a₂ * (d : ℤ) ^ 2 := by
      rw [show s * a₁ * (d : ℤ) ^ 2 - s * a₂ * (d : ℤ) ^ 2 =
          (a₁ - a₂) * (s * (d : ℤ) ^ 2) by ring]
      exact dvd_mul_of_dvd_left hsub _
    exact quadGaussSum_prime_pow_mod_p hp hp2 k (by omega) hnd1 hnd2 hdiff

/-- Higher prime-power vanishing of the quaternary Kloosterman-type sum at $h = 0, u = 0$:
for every odd prime $p \nmid m$, every $k \ge 2$, and squarefree positive $D_j$,
$S(p^k; D, 0, m, 0) = 0$. -/
theorem quatKloostermanSum_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 2 ≤ k) {D : Fin 4 → ℕ} (hD : ∀ j, Squarefree (D j) ∧ 1 ≤ D j)
    {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    quatKloostermanSum (p ^ k) D 0 m 0 = 0 := by
  rw [quatKloostermanSum_def]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  let F : ℕ → ℂ := fun a ↦
    ∏ j : Fin 4, quadGaussSum (p ^ k) (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) 0
  have hF_mod : ∀ {r t : ℕ}, ¬ p ∣ r → F (r + p * t) = F r := by
    intro r t hnr
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hs : ¬ (p : ℤ) ∣ quatSign j := fun hd ↦ by
      have h1 : p ∣ 1 := by simpa [quatSign_natAbs] using Int.natAbs_dvd_natAbs.mpr hd
      exact hp.not_dvd_one h1
    have ha2 : ¬ (p : ℤ) ∣ (r : ℤ) := fun hd ↦ hnr (Int.ofNat_dvd.mp hd)
    have ha1 : ¬ (p : ℤ) ∣ ((r + p * t : ℕ) : ℤ) := fun hd ↦ by
      have h1 : p ∣ r + p * t := Int.ofNat_dvd.mp hd
      exact hnr ((Nat.dvd_add_left (dvd_mul_right p t)).mp h1)
    have hsub : (p : ℤ) ∣ ((r + p * t : ℕ) : ℤ) - (r : ℤ) :=
      ⟨(t : ℤ), by push_cast; ring⟩
    exact quadGaussSum_prime_pow_sqf_mod_p hp hp2 hk (hD j).1 (quatSign j) hs ha1 ha2 hsub
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hcop_iff : ∀ a : ℕ, Nat.Coprime a (p ^ k) ↔ ¬ p ∣ a := fun a ↦ by
    rw [Nat.coprime_pow_right_iff (by omega), hp.coprime_iff_not_dvd.symm, Nat.coprime_comm]
  have hbij : ∑ a ∈ (Finset.range (p ^ k)).filter (fun a ↦ Nat.Coprime a (p ^ k)),
        F a * addCharZMod (p ^ k) (-m * (a : ℤ)) =
      ∑ r ∈ (Finset.range p).erase 0, ∑ t ∈ Finset.range (p ^ (k - 1)),
        F (r + p * t) * addCharZMod (p ^ k) (-m * ((r + p * t : ℕ) : ℤ)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ ↦ x.1 + p * x.2) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro x hx
      rcases mem_product.mp hx with ⟨hr, ht⟩
      have hr0 : x.1 ≠ 0 := (mem_erase.mp hr).1
      have hrp : x.1 < p := mem_range.mp (mem_erase.mp hr).2
      have htk : x.2 < p ^ (k - 1) := mem_range.mp ht
      have hlt : x.1 + p * x.2 < p ^ k := by
        rw [hpk_eq]; nlinarith
      have hnd : ¬ p ∣ x.1 + p * x.2 := fun h ↦ by
        have h1 : p ∣ x.1 := (Nat.dvd_add_left (dvd_mul_right p x.2)).mp h
        exact hr0 (Nat.eq_zero_of_dvd_of_lt h1 hrp)
      exact mem_filter.mpr ⟨mem_range.mpr hlt, (hcop_iff _).mpr hnd⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases mem_product.mp hx₁ with ⟨hr₁, _⟩
      rcases mem_product.mp hx₂ with ⟨hr₂, _⟩
      have h1 : x₁.1 < p := mem_range.mp (mem_erase.mp hr₁).2
      have h2 : x₂.1 < p := mem_range.mp (mem_erase.mp hr₂).2
      have hmod : x₁.1 = x₂.1 := by
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
          congrArg (· % p) heq
      exact Prod.ext hmod (Nat.eq_of_mul_eq_mul_left hp.pos (by omega))
    · intro a ha
      rcases mem_filter.mp ha with ⟨hlt, hcop⟩
      have ha_lt : a < p * p ^ (k - 1) := by rw [← hpk_eq]; exact mem_range.mp hlt
      have hnd : ¬ p ∣ a := (hcop_iff a).mp hcop
      have hmod0 : a % p ≠ 0 := fun h0 ↦ hnd (Nat.dvd_of_mod_eq_zero h0)
      refine ⟨(a % p, a / p), mem_product.mpr
        ⟨mem_erase.mpr ⟨hmod0, mem_range.mpr (Nat.mod_lt a hp.pos)⟩,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [mul_comm] using ha_lt))⟩, ?_⟩
      rw [add_comm, Nat.div_add_mod]
  rw [hbij]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hnr : ¬ p ∣ r := fun h ↦ (mem_erase.mp hr).1
    (Nat.eq_zero_of_dvd_of_lt h (mem_range.mp (mem_erase.mp hr).2))
  have hinner : ∑ t ∈ Finset.range (p ^ (k - 1)),
      F (r + p * t) * addCharZMod (p ^ k) (-m * ((r + p * t : ℕ) : ℤ)) =
      (F r * addCharZMod (p ^ k) (-m * (r : ℤ))) *
        ∑ t ∈ Finset.range (p ^ (k - 1)), addCharZMod (p ^ (k - 1)) (-m * (t : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hF_mod hnr, show -m * ((r + p * t : ℕ) : ℤ) =
        -m * (r : ℤ) + (p : ℤ) * (-m * (t : ℤ)) by push_cast; ring,
      addCharZMod_add, hpk_eq, addCharZMod_mul_left hp.ne_zero (p ^ (k - 1))]
    ring
  rw [hinner, sum_addCharZMod_range (Nat.one_le_pow _ _ hp.pos)]
  have hndvd : ¬ ((p ^ (k - 1) : ℕ) : ℤ) ∣ -m := fun h ↦ by
    have hp_dvd : (p : ℤ) ∣ ((p ^ (k - 1) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))
    exact hm (dvd_neg.mp (hp_dvd.trans h))
  simp only [hndvd, ↓reduceIte, mul_zero]

/-! ### 2. Prime-Modulus Local Factor Identity -/

/-- Prime-modulus local factor identity relating $1 + S(p; D, 0, m, 0)/p^4$ to the coordinate-
vanishing solution count `quatSubSolCountMod p m I`. -/
theorem one_add_quatKloostermanSum_prime_div_eq {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    {D : Fin 4 → ℕ} (_hD : ∀ j, Squarefree (D j) ∧ 1 ≤ D j)
    (m : ℤ) (I : Finset (Fin 4)) (hI : ∀ j : Fin 4, p ∣ D j ↔ j ∈ I) :
    (1 : ℂ) + quatKloostermanSum p D 0 m 0 / (p : ℂ) ^ 4 =
      ((p : ℂ) ^ I.card * (quatSubSolCountMod p m I : ℂ)) / (p : ℂ) ^ 3 := by
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfilt : (Finset.range p).filter (fun a ↦ Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a; simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨fun h0 ↦ ?_, hlt⟩
      subst h0; exact hp.ne_one (by simpa using hcop)
    · rintro ⟨ha0, hlt⟩
      exact ⟨hlt, (hp.coprime_iff_not_dvd.mpr fun h ↦ ha0 (Nat.eq_zero_of_dvd_of_lt h hlt)).symm⟩
  have hfull : (p : ℂ) ^ 4 + quatKloostermanSum p D 0 m 0 =
      ∑ a ∈ Finset.range p,
        (∏ j : Fin 4, quadGaussSum p (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) 0) *
          addCharZMod p (-m * (a : ℤ)) := by
    rw [quatKloostermanSum_def, hfilt]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    have h0 : (∏ j : Fin 4, quadGaussSum p (quatSign j * ((0 : ℕ) : ℤ) * ((D j : ℤ) ^ 2)) 0) *
        addCharZMod p (-m * ((0 : ℕ) : ℤ)) = (p : ℂ) ^ 4 := by
      simp [quadGaussSum_def]
    rw [← h0, Finset.add_sum_erase (Finset.range p)
      (fun a ↦ (∏ j : Fin 4, quadGaussSum p (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) 0) *
        addCharZMod p (-m * (a : ℤ))) (mem_range.mpr hp.pos)]
  let Q : (Fin 4 → ZMod p) → ZMod p := fun x ↦
    ∑ j : Fin 4, (quatSign j : ZMod p) * ((D j : ZMod p) ^ 2) * (x j) ^ 2
  have hexpand : ∑ a ∈ Finset.range p,
        (∏ j : Fin 4, quadGaussSum p (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) 0) *
          addCharZMod p (-m * (a : ℤ)) =
      (p : ℂ) * (((Finset.univ : Finset (Fin 4 → ZMod p)).filter
        fun x ↦ Q x = (m : ZMod p)).card : ℂ) := by
    have hprod_expand : ∀ a : ℕ,
        (∏ j : Fin 4, quadGaussSum p (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) 0) *
          addCharZMod p (-m * (a : ℤ)) =
        ∑ x : Fin 4 → ZMod p,
          addCharZMod p ((∑ j : Fin 4,
            quatSign j * ((D j : ℤ) ^ 2) * (ZMod.val (x j) : ℤ) ^ 2 - m) * (a : ℤ)) := by
      intro a
      have hg : ∀ j : Fin 4,
          quadGaussSum p (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2)) 0 =
          ∑ r : ZMod p,
            addCharZMod p (quatSign j * (a : ℤ) * ((D j : ℤ) ^ 2) * (ZMod.val r : ℤ) ^ 2) := by
        intro j; rw [quadGaussSum_def]; simp only [zero_mul, add_zero]
        refine Finset.sum_bij (fun r _ ↦ (r : ZMod p)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
        · intro r₁ hr₁ r₂ hr₂ h
          simpa [ZMod.val_natCast_of_lt (mem_range.mp hr₁),
            ZMod.val_natCast_of_lt (mem_range.mp hr₂)] using congrArg ZMod.val h
        · intro y _; exact ⟨ZMod.val y, mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
        · intro r hr; rw [ZMod.val_natCast_of_lt (mem_range.mp hr)]
      simp_rw [hg]
      rw [Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hprod_e : ∀ (s : Finset (Fin 4)) (g : Fin 4 → ℤ),
          ∏ j ∈ s, addCharZMod p (g j) = addCharZMod p (∑ j ∈ s, g j) := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, addCharZMod_add]
      rw [hprod_e, ← addCharZMod_add]
      congr 1; rw [sub_mul, Finset.sum_mul]
      have hsum_eq : ∑ j : Fin 4, quatSign j * (a : ℤ) * (D j : ℤ) ^ 2 * (ZMod.val (x j) : ℤ) ^ 2 =
          ∑ j : Fin 4, quatSign j * (D j : ℤ) ^ 2 * (ZMod.val (x j) : ℤ) ^ 2 * (a : ℤ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]; ring
    simp_rw [hprod_expand]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin 4 → ZMod p,
        ∑ a ∈ Finset.range p,
          addCharZMod p ((∑ j : Fin 4,
            quatSign j * ((D j : ℤ) ^ 2) * (ZMod.val (x j) : ℤ) ^ 2 - m) * (a : ℤ)) =
        if Q x = (m : ZMod p) then (p : ℂ) else 0 := by
      intro x
      rw [sum_addCharZMod_range hp.one_le]
      have hiff : (p : ℤ) ∣
          (∑ j : Fin 4, quatSign j * (D j : ℤ) ^ 2 * (ZMod.val (x j) : ℤ) ^ 2 - m) ↔
          Q x = (m : ZMod p) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [sub_eq_zero]
        have hQ : (∑ j : Fin 4, (quatSign j : ZMod p) * (D j : ZMod p) ^ 2 *
            ((ZMod.val (x j) : ℕ) : ZMod p) ^ 2) = Q x :=
          Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.natCast_zmod_val]
        rw [hQ]
      simp only [hiff]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hcount : ((Finset.univ : Finset (Fin 4 → ZMod p)).filter fun x ↦ Q x = (m : ZMod p)).card =
      p ^ I.card * quatSubSolCountMod p m I := by
    have hsub_zmod : quatSubSolCountMod p m I =
        ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
          fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 - (y 2) ^ 2 - (y 3) ^ 2 = (m : ZMod p) ∧
            ∀ j ∈ I, y j = 0).card := by
      rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨p', rfl⟩; rfl
    rw [hsub_zmod]
    have hcard_prod : p ^ I.card *
        ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
          fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 - (y 2) ^ 2 - (y 3) ^ 2 = (m : ZMod p) ∧
            ∀ j ∈ I, y j = 0).card =
        ((Finset.univ : Finset (I → ZMod p)) ×ˢ
          ((Finset.univ : Finset (Fin 4 → ZMod p)).filter
            fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 - (y 2) ^ 2 - (y 3) ^ 2 = (m : ZMod p) ∧
              ∀ j ∈ I, y j = 0)).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    rw [hcard_prod]
    have hD_unit : ∀ j : Fin 4, j ∉ I → IsUnit (D j : ZMod p) := fun j hj ↦
      (ZMod.isUnit_iff_coprime (D j) p).mpr
        ((hp.coprime_iff_not_dvd.mpr (mt (hI j).mp hj)).symm)
    have hD_zero : ∀ j : Fin 4, j ∈ I → (D j : ZMod p) = 0 := fun j hj ↦
      (ZMod.natCast_eq_zero_iff (D j) p).mpr ((hI j).mpr hj)
    have hQ_eq : ∀ x : Fin 4 → ZMod p,
        let y : Fin 4 → ZMod p := fun j ↦ if j ∈ I then 0 else (D j : ZMod p) * x j
        Q x = (y 0) ^ 2 + (y 1) ^ 2 - (y 2) ^ 2 - (y 3) ^ 2 := by
      intro x y
      have hterm : ∀ j : Fin 4,
          (quatSign j : ZMod p) * (D j : ZMod p) ^ 2 * x j ^ 2 =
          (quatSign j : ZMod p) * y j ^ 2 := fun j ↦ by
        dsimp only [y]
        by_cases hj : j ∈ I
        · simp [hj, hD_zero j hj]
        · simp only [hj, ↓reduceIte]; ring
      dsimp only [Q]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fin.sum_univ_four]
      simp only [quatSign_zero, quatSign_one, quatSign_two, quatSign_three,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
      ring
    refine Finset.card_bij
      (fun x _ ↦ (fun j : I ↦ x j.val, fun j : Fin 4 ↦ if j ∈ I then 0 else (D j : ZMod p) * x j))
      ?_ ?_ ?_
    · intro x hx
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, fun j hj ↦ by simp [hj]⟩⟩
      rw [← hQ_eq x]; exact (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      ext j
      by_cases hj : j ∈ I
      · exact congrFun h1 ⟨j, hj⟩
      · have hmul : (D j : ZMod p) * x₁ j = (D j : ZMod p) * x₂ j := by
          have := congrFun h2 j; simpa [hj] using this
        exact (hD_unit j hj).mul_left_cancel hmul
    · intro u hu
      rcases mem_product.mp hu with ⟨_, hy⟩
      rcases (mem_filter.mp hy).2 with ⟨hyeq, hy0⟩
      let x : Fin 4 → ZMod p := fun j ↦
        if hj : j ∈ I then u.1 ⟨j, hj⟩ else (D j : ZMod p)⁻¹ * u.2 j
      have hx_y : ∀ j : Fin 4, (if j ∈ I then 0 else (D j : ZMod p) * x j) = u.2 j := fun j ↦ by
        by_cases hj : j ∈ I
        · simp [hj, hy0 j hj]
        · simp only [hj, ↓reduceIte, x, ↓reduceDIte]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ (hD_unit j hj), one_mul]
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hQ_eq x]; simpa [hx_y] using hyeq
      · exact Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [x, hj]) (funext hx_y)
  have hcomb : (p : ℂ) ^ 4 + quatKloostermanSum p D 0 m 0 =
      (p : ℂ) * ((p : ℂ) ^ I.card * (quatSubSolCountMod p m I : ℂ)) := by
    rw [hfull, hexpand, hcount]; push_cast; ring
  have h1 : (1 : ℂ) + quatKloostermanSum p D 0 m 0 / (p : ℂ) ^ 4 =
      ((p : ℂ) ^ 4 + quatKloostermanSum p D 0 m 0) / (p : ℂ) ^ 4 := by
    field_simp [hpC]
  rw [h1, hcomb]; field_simp [hpC]

/-! ### 3. General Finite-Prime Factorization for Multiplicative `tsum` -/

private lemma tsum_factor_prime {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf0 : f 0 = 0)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b)
    (hsum : Summable (fun q ↦ ‖f q‖))
    {p : ℕ} (hp : p.Prime) :
    ∑' q : ℕ, f q = (∑' k : ℕ, f (p ^ k)) * ∑' b : ℕ, if p ∣ b then 0 else f b := by
  let Spos : Set ℕ := {q | 1 ≤ q}
  let Sb : Set ℕ := {b | ¬ p ∣ b}
  let e : ℕ × Sb ≃ Spos :=
    { toFun := fun x ↦ ⟨p ^ x.1 * x.2.val, Nat.mul_pos (pow_pos hp.pos _)
        (Nat.pos_of_ne_zero fun h0 ↦ x.2.property (h0 ▸ dvd_zero p))⟩
      invFun := fun q ↦ (q.val.factorization p,
        ⟨q.val / p ^ q.val.factorization p, fun hpr ↦ by
          set k := q.val.factorization p
          have hpow : p ^ k ∣ q.val := Nat.ordProj_dvd q.val p
          have h1 : p ^ (k + 1) ∣ q.val := by
            rw [pow_succ, ← Nat.mul_div_cancel' hpow]; exact mul_dvd_mul_left _ hpr
          have hq1 : 1 ≤ q.val := q.property
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega⟩)
      left_inv := fun ⟨k, ⟨b, hb⟩⟩ ↦ by
        have hb0 : b ≠ 0 := fun h0 ↦ hb (h0 ▸ dvd_zero p)
        have hfac : (p ^ k * b).factorization p = k := by
          rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hb0, add_apply,
            Nat.factorization_pow, smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
            Nat.factorization_eq_zero_of_not_dvd hb, add_zero]
        refine Prod.ext hfac (Subtype.ext ?_)
        dsimp only; rw [hfac, Nat.mul_div_cancel_left b (pow_pos hp.pos k)]
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Nat.mul_div_cancel' (Nat.ordProj_dvd q p)) }
  have hsum_k : Summable (fun k : ℕ ↦ ‖f (p ^ k)‖) :=
    hsum.comp_injective (Nat.pow_right_injective hp.two_le)
  have hsum_b : Summable (fun b : Sb ↦ ‖f b.val‖) := hsum.comp_injective Subtype.val_injective
  have hprod_eq : (∑' k : ℕ, f (p ^ k)) * (∑' b : Sb, f b.val) = ∑' q : Spos, f q.val := by
    rw [tsum_mul_tsum_of_summable_norm hsum_k hsum_b, ← Equiv.tsum_eq e]
    refine tsum_congr fun ⟨k, ⟨b, hb⟩⟩ ↦ ?_
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ hb (h0 ▸ dvd_zero p)
    have hcop : Nat.Coprime (p ^ k) b := (hp.coprime_iff_not_dvd.mpr hb).pow_left k
    exact (hmul (p ^ k) b (Nat.one_le_pow k p hp.pos) hb1 hcop).symm
  have hpos_eq : ∑' q : Spos, f q.val = ∑' q : ℕ, f q := by
    rw [tsum_subtype Spos f]
    refine tsum_congr fun q ↦ ?_
    by_cases hq : 1 ≤ q
    · simp [Spos, Set.indicator, hq]
    · have hq0 : q = 0 := by omega
      simp [Spos, Set.indicator, hq0, hf0]
  have hB_eq : ∑' b : Sb, f b.val = ∑' b : ℕ, if p ∣ b then 0 else f b := by
    rw [tsum_subtype Sb f]
    refine tsum_congr fun b ↦ ?_
    by_cases hpb : p ∣ b <;> simp [Sb, Set.indicator, hpb]
  rw [← hpos_eq, ← hprod_eq, hB_eq]

private lemma tsum_factor_primes {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {f : ℕ → R} (hf0 : f 0 = 0)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b)
    (hsum : Summable (fun q ↦ ‖f q‖)) :
    ∑' q : ℕ, f q =
      (∏ p ∈ S, ∑' k : ℕ, f (p ^ k)) *
        ∑' b : ℕ, if ∀ p ∈ S, ¬ p ∣ b then f b else 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert p S hp_not ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    let f' : ℕ → R := fun b ↦ if p ∣ b then 0 else f b
    have hf'0 : f' 0 = 0 := by simp [f']
    have hf'mul : ∀ a b, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f' (a * b) = f' a * f' b := by
      intro a b ha hb hcop
      dsimp only [f']
      by_cases hpa : p ∣ a
      · simp [hpa, dvd_mul_of_dvd_left hpa b]
      · by_cases hpb : p ∣ b
        · simp [hpa, hpb, dvd_mul_of_dvd_right hpb a]
        · have hpab : ¬ p ∣ a * b := fun h ↦ (hp.dvd_mul.mp h).elim hpa hpb
          simp [hpa, hpb, hpab, hmul a b ha hb hcop]
    have hf'sum : Summable (fun q ↦ ‖f' q‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun q ↦ by dsimp only [f']; split_ifs <;> simp) hsum
    have hstep1 := tsum_factor_prime hf0 hmul hsum hp
    have hstep2 := ih (fun q hq ↦ hS q (mem_insert_of_mem hq)) hf'0 hf'mul hf'sum
    have hprod_eq : ∏ q ∈ S, (∑' k : ℕ, f' (q ^ k)) = ∏ q ∈ S, (∑' k : ℕ, f (q ^ k)) := by
      refine Finset.prod_congr rfl fun q hq ↦ tsum_congr fun k ↦ ?_
      have hq' := hS q (mem_insert_of_mem hq)
      have hnd : ¬ p ∣ q ^ k := fun h ↦
        hp_not ((Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow h) ▸ hq)
      simp [f', hnd]
    have htail_eq : (∑' b : ℕ, if ∀ q ∈ S, ¬ q ∣ b then f' b else 0) =
        ∑' b : ℕ, if ∀ q ∈ insert p S, ¬ q ∣ b then f b else 0 := by
      refine tsum_congr fun b ↦ ?_
      dsimp only [f']
      by_cases hpb : p ∣ b <;> simp [hpb]
    rw [hstep1, hstep2, hprod_eq, htail_eq, Finset.prod_insert hp_not, mul_assoc]

/-! ### 4. Summability and Finite-Prime Factorization of the Singular Series -/

private noncomputable def singTerm (D : Fin 4 → ℕ) (m : ℤ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else quatKloostermanSum q D 0 m 0 / (q : ℂ) ^ 4

private lemma singTerm_zero (D : Fin 4 → ℕ) (m : ℤ) : singTerm D m 0 = 0 := by
  simp [singTerm]

private lemma singTerm_one (D : Fin 4 → ℕ) (m : ℤ) : singTerm D m 1 = 1 := by
  simp [singTerm]

private lemma singTerm_mul_of_coprime (D : Fin 4 → ℕ) (m : ℤ) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    singTerm D m (a * b) = singTerm D m a * singTerm D m b := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [singTerm, hab, show a ≠ 0 by omega, show b ≠ 0 by omega, ↓reduceIte]
  rw [quatKloostermanSum_zero_h_zero_u_mul_of_coprime ha hb hcop D m]
  push_cast; ring

private lemma summable_norm_singTerm {D : Fin 4 → ℕ} (hD : ∀ j, Squarefree (D j))
    {m : ℤ} (hm : m ≠ 0) :
    Summable (fun q : ℕ ↦ ‖singTerm D m q‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_quatKloostermanSum_le (ε := (1 : ℝ) / 100) (by norm_num)
  let K : ℝ := C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (m.natAbs : ℝ) ^ ((1 : ℝ) / 4)
  have hsum_p : Summable (fun q : ℕ ↦ K * ((q : ℝ) ^ ((124 : ℝ) / 100))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left K
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum_p
  by_cases hq : q = 0
  · subst hq; simp only [singTerm, ↓reduceIte, norm_zero]
    have hK : 0 ≤ K := by positivity
    positivity
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hgcd_le : ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m.natAbs : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.gcd_le_right q (Int.natAbs_pos.mpr hm)) (by norm_num)
    have hnum := hbound q hq1 D hD 0 m 0
    have hnum' : ‖quatKloostermanSum q D 0 m 0‖ ≤ K * (q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100) := by
      calc ‖quatKloostermanSum q D 0 m 0‖
          ≤ C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100) *
              ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := hnum
        _ ≤ C * (∏ j : Fin 4, ((D j : ℝ) ^ 2)) * (q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100) *
              (m.natAbs : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left hgcd_le (by positivity)
        _ = K * (q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100) := by dsimp only [K]; ring
    have hpow : (q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100) / (q : ℝ) ^ (4 : ℕ) =
        ((q : ℝ) ^ ((124 : ℝ) / 100))⁻¹ := by
      rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_sub hqR, ← Real.rpow_neg hqR.le]
      congr 1; norm_num
    simp only [singTerm, hq, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
    calc ‖quatKloostermanSum q D 0 m 0‖ / (q : ℝ) ^ 4
        ≤ (K * (q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100)) / (q : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right hnum' (by positivity)
      _ = K * ((q : ℝ) ^ ((11 : ℝ) / 4 + 1 / 100) / (q : ℝ) ^ 4) := by ring
      _ = K * ((q : ℝ) ^ ((124 : ℝ) / 100))⁻¹ := by rw [hpow]

private lemma quatKloostermanSum_eq_one_of_coprime {q : ℕ} (hq : 1 ≤ q) {D : Fin 4 → ℕ}
    (hcop : ∀ j : Fin 4, Nat.Coprime (D j) q) (m : ℤ) :
    quatKloostermanSum q D 0 m 0 = quatKloostermanSum q (fun _ ↦ 1) 0 m 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [quatKloostermanSum_def, quatKloostermanSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
  have h1 := quadGaussSum_mul_sq_of_coprime (q := q) (c := D j) (hcop j) (quatSign j * (a : ℤ)) 0
  simpa using h1

private lemma prime_dvd_finset_prod' {p : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ A, q) : ∃ q ∈ A, p ∣ q := by
  induction A using Finset.induction_on with
  | empty => simp only [prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, mem_insert_self a s, h⟩
    · obtain ⟨q, hqs, hpq⟩ := ih h
      exact ⟨q, mem_insert_of_mem hqs, hpq⟩

private lemma squarefree_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes (hA p (mem_insert_self p s))
        (hA r (mem_insert_of_mem hr))).mpr (ne_of_mem_of_not_mem hr hp).symm
    exact (Nat.squarefree_mul hcop).mpr
      ⟨(hA p (mem_insert_self p s)).squarefree, ih fun r hr ↦ hA r (mem_insert_of_mem hr)⟩

/-- Finite-prime factorization of the quaternary singular series for squarefree $d$ coprime to
$210 |m|$. -/
theorem singularSeries_div_prod_eq_mul_local {m : ℤ} (hm : m ≠ 0)
    {d : ℕ} (_hd_sqf : Squarefree d) (hd_cop : Nat.Coprime d (210 * m.natAbs))
    (I : ℕ → Finset (Fin 4)) :
    let D_I : Fin 4 → ℕ := fun j ↦ ∏ p ∈ d.primeFactors.filter (fun p ↦ j ∈ I p), p
    (∑' q : ℕ, if q = 0 then (0 : ℂ) else quatKloostermanSum q D_I 0 m 0 / (q : ℂ) ^ 4) /
      (∏ j : Fin 4, (D_I j : ℂ)) =
      (∑' q : ℕ, if q = 0 then (0 : ℂ) else
          quatKloostermanSum q (fun _ ↦ 1) 0 m 0 / (q : ℂ) ^ 4) *
        ∏ p ∈ d.primeFactors,
          ((quatSubSolCountMod p m (I p) : ℂ) / (quatSolCountMod p m : ℂ)) := by
  intro D_I
  have hD_sf : ∀ j : Fin 4, Squarefree (D_I j) ∧ 1 ≤ D_I j := fun j ↦
    ⟨squarefree_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le⟩
  have h1_sf : ∀ j : Fin 4, Squarefree ((fun _ : Fin 4 ↦ 1) j) ∧ 1 ≤ (fun _ : Fin 4 ↦ 1) j :=
    fun _ ↦ ⟨squarefree_one, le_rfl⟩
  have hp_props : ∀ p ∈ d.primeFactors, p.Prime ∧ p ≠ 2 ∧ ¬ ((p : ℤ) ∣ m) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hcop_p : Nat.Coprime p (210 * m.natAbs) := hd_cop.coprime_dvd_left hpd
    have hp2 : p ≠ 2 := fun h2 ↦ by
      subst h2
      have h210 : 2 ∣ 210 * m.natAbs := dvd_mul_of_dvd_left (by norm_num) _
      exact Nat.Prime.not_dvd_one Nat.prime_two (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h210)
    have hpm : ¬ ((p : ℤ) ∣ m) := fun h ↦ by
      have hm1 : p ∣ m.natAbs := Int.natCast_dvd.mp h
      exact hp'.not_dvd_one
        (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hm1 210))
    exact ⟨hp', hp2, hpm⟩
  have hI_iff : ∀ p ∈ d.primeFactors, ∀ j : Fin 4, p ∣ D_I j ↔ j ∈ I p := by
    intro p hp j
    have hp' := Nat.prime_of_mem_primeFactors hp
    constructor
    · intro hpd
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod' hp' hpd
      have hq' := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
      rw [(Nat.prime_dvd_prime_iff_eq hp' hq').mp hpq]
      exact (mem_filter.mp hq).2
    · intro hj
      exact Finset.dvd_prod_of_mem (fun q ↦ q) (mem_filter.mpr ⟨hp, hj⟩)
  have hfac_DI := tsum_factor_primes d.primeFactors
    (fun p hp ↦ (hp_props p hp).1) (singTerm_zero D_I m)
    (fun a b ha hb hc ↦ singTerm_mul_of_coprime D_I m ha hb hc)
    (summable_norm_singTerm (fun j ↦ (hD_sf j).1) hm)
  have hfac_1 := tsum_factor_primes d.primeFactors
    (fun p hp ↦ (hp_props p hp).1) (singTerm_zero (fun _ ↦ 1) m)
    (fun a b ha hb hc ↦ singTerm_mul_of_coprime (fun _ ↦ 1) m ha hb hc)
    (summable_norm_singTerm (fun j ↦ (h1_sf j).1) hm)
  have htail_eq : (∑' b : ℕ, if ∀ p ∈ d.primeFactors, ¬ p ∣ b then singTerm D_I m b else 0) =
      ∑' b : ℕ, if ∀ p ∈ d.primeFactors, ¬ p ∣ b then singTerm (fun _ ↦ 1) m b else 0 := by
    refine tsum_congr fun b ↦ ?_
    split_ifs with hb
    · by_cases hb0 : b = 0
      · subst hb0; simp [singTerm]
      · simp only [singTerm, hb0, ↓reduceIte]
        congr 1
        refine quatKloostermanSum_eq_one_of_coprime (Nat.pos_of_ne_zero hb0) (fun j ↦ ?_) m
        refine Nat.Coprime.prod_left fun p hp ↦ ?_
        have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        exact hp'.coprime_iff_not_dvd.mpr (hb p (mem_filter.mp hp).1)
    · rfl
  have hlocal_DI : ∀ p ∈ d.primeFactors,
      ∑' k : ℕ, singTerm D_I m (p ^ k) =
        ((p : ℂ) ^ (I p).card * (quatSubSolCountMod p m (I p) : ℂ)) / (p : ℂ) ^ 3 := by
    intro p hp
    rcases hp_props p hp with ⟨hp', hp2, hpm⟩
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun k hk ↦ by
      have hk2 : 2 ≤ k := by
        simp only [mem_insert, mem_singleton, not_or] at hk; omega
      have hpk : p ^ k ≠ 0 := pow_ne_zero k hp'.ne_zero
      simp only [singTerm, hpk, ↓reduceIte]
      rw [quatKloostermanSum_prime_pow_eq_zero hp' hp2 hk2 hD_sf hpm, zero_div]]
    rw [Finset.sum_pair (by decide), pow_zero, pow_one, singTerm_one]
    simp only [singTerm, hp'.ne_zero, ↓reduceIte]
    exact one_add_quatKloostermanSum_prime_div_eq hp' hp2 hD_sf m (I p) (hI_iff p hp)
  have hlocal_1 : ∀ p ∈ d.primeFactors,
      ∑' k : ℕ, singTerm (fun _ ↦ 1) m (p ^ k) = (quatSolCountMod p m : ℂ) / (p : ℂ) ^ 3 := by
    intro p hp
    rcases hp_props p hp with ⟨hp', hp2, hpm⟩
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun k hk ↦ by
      have hk2 : 2 ≤ k := by
        simp only [mem_insert, mem_singleton, not_or] at hk; omega
      have hpk : p ^ k ≠ 0 := pow_ne_zero k hp'.ne_zero
      simp only [singTerm, hpk, ↓reduceIte]
      rw [quatKloostermanSum_prime_pow_eq_zero hp' hp2 hk2 h1_sf hpm, zero_div]]
    rw [Finset.sum_pair (by decide), pow_zero, pow_one, singTerm_one]
    simp only [singTerm, hp'.ne_zero, ↓reduceIte]
    have h1 := one_add_quatKloostermanSum_prime_div_eq hp' hp2 h1_sf m ∅
      (fun j ↦ by simp [hp'.not_dvd_one])
    simpa [quatSubSolCountMod_empty] using h1
  have hprod_DI : (∏ j : Fin 4, (D_I j : ℂ)) =
      ∏ p ∈ d.primeFactors, (p : ℂ) ^ (I p).card := by
    have h1 : ∀ j : Fin 4, (D_I j : ℂ) =
        ∏ p ∈ d.primeFactors, if j ∈ I p then (p : ℂ) else 1 := fun j ↦ by
      dsimp only [D_I]; rw [Nat.cast_prod, Finset.prod_filter]
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 2; ext j; simp
  have hprod_ne : (∏ j : Fin 4, (D_I j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (by have := (hD_sf j).2; omega)
  have hsol_ne : ∀ p ∈ d.primeFactors, (quatSolCountMod p m : ℂ) ≠ 0 := by
    intro p hp
    rcases hp_props p hp with ⟨hp', hp2, hpm⟩
    rw [quatSolCountMod_eq hp' hp2 hpm]
    have h2 : 2 ≤ p := hp'.two_le
    have hsq : 1 < p ^ 2 := by nlinarith
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp'.ne_zero (by omega))
  have hp3_ne : ∀ p ∈ d.primeFactors, (p : ℂ) ^ 3 ≠ 0 := fun p hp ↦
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr (hp_props p hp).1.ne_zero)
  have hpi_ne : ∀ p ∈ d.primeFactors, (p : ℂ) ^ (I p).card ≠ 0 := fun p hp ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp_props p hp).1.ne_zero)
  change (∑' q : ℕ, singTerm D_I m q) / (∏ j : Fin 4, (D_I j : ℂ)) =
    (∑' q : ℕ, singTerm (fun _ ↦ 1) m q) *
      ∏ p ∈ d.primeFactors, ((quatSubSolCountMod p m (I p) : ℂ) / (quatSolCountMod p m : ℂ))
  rw [hfac_DI, hfac_1, htail_eq,
    Finset.prod_congr rfl hlocal_DI, Finset.prod_congr rfl hlocal_1, hprod_DI]
  set T := ∑' b : ℕ, if ∀ p ∈ d.primeFactors, ¬ p ∣ b then singTerm (fun _ ↦ 1) m b else 0
  have hratio :
      (∏ p ∈ d.primeFactors,
        ((p : ℂ) ^ (I p).card * (quatSubSolCountMod p m (I p) : ℂ)) / (p : ℂ) ^ 3) /
        (∏ p ∈ d.primeFactors, (p : ℂ) ^ (I p).card) =
      (∏ p ∈ d.primeFactors, (quatSolCountMod p m : ℂ) / (p : ℂ) ^ 3) *
        ∏ p ∈ d.primeFactors, ((quatSubSolCountMod p m (I p) : ℂ) / (quatSolCountMod p m : ℂ)) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    field_simp [hp3_ne p hp, hpi_ne p hp, hsol_ne p hp]
  rw [mul_div_right_comm, hratio]; ring

/-! ### 5. Global Upper Bound on `‖𝔖(1; m)‖` -/

private lemma quadGaussSum_neg_zero (q : ℕ) (a : ℤ) :
    quadGaussSum q (-a) 0 = star (quadGaussSum q a 0) := by
  rw [quadGaussSum_def, quadGaussSum_def, star_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_addCharZMod]; congr 1; ring

private lemma prod_quatSign_quadGaussSum_one (q : ℕ) (a : ℤ) :
    (∏ j : Fin 4, quadGaussSum q (quatSign j * a * ((1 : ℕ) : ℤ) ^ 2) 0) =
      ((‖quadGaussSum q a 0‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  rw [Fin.prod_univ_four]
  simp only [quatSign_zero, quatSign_one, quatSign_two, quatSign_three,
    Nat.cast_one, one_pow, mul_one, one_mul, neg_one_mul, quadGaussSum_neg_zero]
  have hms : quadGaussSum q a 0 * star (quadGaussSum q a 0) =
      ((‖quadGaussSum q a 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc quadGaussSum q a 0 * quadGaussSum q a 0 *
        star (quadGaussSum q a 0) * star (quadGaussSum q a 0)
      = (quadGaussSum q a 0 * star (quadGaussSum q a 0)) ^ 2 := by ring
    _ = ((‖quadGaussSum q a 0‖ ^ 2 : ℝ) : ℂ) ^ 2 := by rw [hms]

private lemma norm_singTerm_one_prime_of_not_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    ‖singTerm (fun _ ↦ 1) m p‖ = 1 / (p : ℝ) ^ 2 := by
  have hfilt : (Finset.range p).filter (fun a ↦ Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a; simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      exact ⟨fun h0 ↦ hp.ne_one (by subst h0; simpa using hcop), hlt⟩
    · rintro ⟨ha0, hlt⟩
      exact ⟨hlt, (hp.coprime_iff_not_dvd.mpr fun h ↦ ha0 (Nat.eq_zero_of_dvd_of_lt h hlt)).symm⟩
  have hval : quatKloostermanSum p (fun _ ↦ 1) 0 m 0 = -((p : ℂ) ^ 2) := by
    rw [quatKloostermanSum_def, hfilt]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    have hterm : ∀ a ∈ (Finset.range p).erase 0,
        (∏ j : Fin 4, quadGaussSum p (quatSign j * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 2) 0) *
          addCharZMod p (-m * (a : ℤ)) =
        (p : ℂ) ^ 2 * addCharZMod p (-m * (a : ℤ)) := by
      intro a ha
      rw [prod_quatSign_quadGaussSum_one]
      have ha_nd : ¬ (p : ℤ) ∣ (a : ℤ) := fun h ↦
        (mem_erase.mp ha).1 (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h)
          (mem_range.mp (mem_erase.mp ha).2))
      have hsq := quadGaussSum_zero_linear_prime_pow (r := 1) hp hp2 ha_nd
      simp only [pow_one] at hsq
      rw [hsq]; push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum0 := sum_addCharZMod_range hp.one_le (-m)
    have hnd : ¬ (p : ℤ) ∣ -m := fun h ↦ hm (dvd_neg.mp h)
    simp only [hnd, ↓reduceIte] at hsum0
    have her := Finset.add_sum_erase (Finset.range p) (fun a ↦ addCharZMod p (-m * (a : ℤ)))
      (mem_range.mpr hp.pos)
    simp only [Nat.cast_zero, mul_zero, addCharZMod_zero] at her
    rw [hsum0] at her
    have hsum_er : ∑ a ∈ (Finset.range p).erase 0, addCharZMod p (-m * (a : ℤ)) = -1 := by
      linear_combination her
    rw [hsum_er]; ring
  simp only [singTerm, hp.ne_zero, ↓reduceIte, hval, norm_div, norm_neg, norm_pow,
    Complex.norm_natCast]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp [hpR]

private lemma norm_singTerm_one_two_pow_le (m : ℤ) {k : ℕ} (hk : 2 ≤ k) :
    ‖singTerm (fun _ ↦ 1) m (2 ^ k)‖ ≤ ((1 : ℝ) / 2) ^ (k - 1) := by
  have hq0 : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  simp only [singTerm, hq0, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
  have hS : ‖quatKloostermanSum (2 ^ k) (fun _ ↦ 1) 0 m 0‖ ≤
      ((2 ^ (k - 1) : ℕ) : ℝ) * (4 * ((2 ^ k : ℕ) : ℝ) ^ 2) := by
    rw [quatKloostermanSum_def]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    have hcard : ((Finset.range (2 ^ k)).filter (fun a ↦ Nat.Coprime a (2 ^ k))).card =
        2 ^ (k - 1) := by
      have htot : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
      rw [← htot, Nat.totient]
      congr 1; ext a; simp only [mem_filter, mem_range, Nat.coprime_comm]
    calc ‖∑ a ∈ (Finset.range (2 ^ k)).filter (fun a ↦ Nat.Coprime a (2 ^ k)),
            (∏ j : Fin 4, quadGaussSum (2 ^ k) (quatSign j * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 2) 0) *
              addCharZMod (2 ^ k) (-m * (a : ℤ))‖
        ≤ ∑ a ∈ (Finset.range (2 ^ k)).filter (fun a ↦ Nat.Coprime a (2 ^ k)),
            ‖(∏ j : Fin 4, quadGaussSum (2 ^ k) (quatSign j * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 2) 0) *
              addCharZMod (2 ^ k) (-m * (a : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.range (2 ^ k)).filter (fun a ↦ Nat.Coprime a (2 ^ k)),
            (4 * ((2 ^ k : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum fun a ha ↦ by
            rw [norm_mul, norm_addCharZMod, mul_one, prod_quatSign_quadGaussSum_one,
              norm_pow, Complex.norm_real]
            have hcop := (mem_filter.mp ha).2
            have ha_nd : ¬ (2 : ℤ) ∣ (a : ℤ) := fun h ↦ by
              have h2a : 2 ∣ a := Int.ofNat_dvd.mp h
              have h2q : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
              exact Nat.Prime.not_dvd_one Nat.prime_two (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2q)
            rw [norm_sq_quadGaussSum_two_pow hk ha_nd, Real.norm_of_nonneg (by positivity)]
            ring_nf; exact le_rfl
      _ = ((2 ^ (k - 1) : ℕ) : ℝ) * (4 * ((2 ^ k : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc ‖quatKloostermanSum (2 ^ k) (fun _ ↦ 1) 0 m 0‖ / ((2 ^ k : ℕ) : ℝ) ^ 4
      ≤ (((2 ^ (k - 1) : ℕ) : ℝ) * (4 * ((2 ^ k : ℕ) : ℝ) ^ 2)) / ((2 ^ k : ℕ) : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hS (by positivity)
    _ = ((1 : ℝ) / 2) ^ (k - 1) := by
          push_cast
          have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [one_div, inv_pow, h2k]
          field_simp [(show (2 : ℝ) ^ (k - 1) ≠ 0 by positivity)]
          ring

private lemma tsum_norm_singTerm_one_two_le (m : ℤ) :
    ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (2 ^ k)‖ ≤ 3 := by
  have h1 : singTerm (fun _ ↦ 1) m 2 = 0 := by
    simp only [singTerm, OfNat.ofNat_ne_zero, ↓reduceIte, div_eq_zero_iff]
    left
    rw [quatKloostermanSum_def]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [prod_quatSign_quadGaussSum_one]
    have hcop := (mem_filter.mp ha).2
    have ha_nd : ¬ (2 : ℤ) ∣ (a : ℤ) := fun h ↦
      Nat.Prime.not_dvd_one Nat.prime_two
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp h) dvd_rfl)
    simp [quadGaussSum_two_zero ha_nd]
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 0 else ((1 : ℝ) / 2) ^ (k - 1)
  have hg_sum : Summable g := by
    have hgeom : Summable (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : Summable (fun k : ℕ ↦ 2 * ((1 : ℝ) / 2) ^ k) := hgeom.mul_left 2
    refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [g]; split_ifs <;> positivity)
      (fun k ↦ ?_) h2
    dsimp only [g]
    rcases k with _ | k
    · norm_num
    rcases k with _ | k
    · positivity
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.succ.injEq, add_tsub_cancel_right]
      rw [pow_succ']; ring_nf; exact le_rfl
  have hle : ∀ k : ℕ, ‖singTerm (fun _ ↦ 1) m (2 ^ k)‖ ≤ g k := fun k ↦ by
    dsimp only [g]
    rcases k with _ | k
    · simp [singTerm_one]
    rcases k with _ | k
    · simp [h1]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ.injEq]
      exact norm_singTerm_one_two_pow_le m (by omega)
  have hsum_f : Summable (fun k : ℕ ↦ ‖singTerm (fun _ ↦ 1) m (2 ^ k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg_sum
  have htsum_g : ∑' k : ℕ, g k = 2 := by
    have hsplit := hg_sum.tsum_eq_zero_add
    have hshift : Summable (fun k : ℕ ↦ g (k + 1)) := hg_sum.comp_injective Nat.succ_injective
    rw [hsplit, hshift.tsum_eq_zero_add]
    have htail : ∑' k : ℕ, g (k + 1 + 1) = ∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) :=
      tsum_congr fun k ↦ by simp [g]
    rw [htail]
    have hgeom : ∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) = 1 := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hg0 : g 0 = 1 := rfl
    have hg1 : g 1 = 0 := rfl
    rw [hg0, hg1, hgeom]; norm_num
  exact (hsum_f.tsum_le_tsum hle hg_sum).trans (by linarith)

private lemma norm_singTerm_one_odd_prime_pow_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ‖singTerm (fun _ ↦ 1) m (p ^ k)‖ ≤ ((1 : ℝ) / (p : ℝ)) ^ k := by
  have hq0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [singTerm, hq0, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
  have hS : ‖quatKloostermanSum (p ^ k) (fun _ ↦ 1) 0 m 0‖ ≤
      ((p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 2 := by
    rw [quatKloostermanSum_def]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    calc ‖∑ a ∈ (Finset.range (p ^ k)).filter (fun a ↦ Nat.Coprime a (p ^ k)),
            (∏ j : Fin 4, quadGaussSum (p ^ k) (quatSign j * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 2) 0) *
              addCharZMod (p ^ k) (-m * (a : ℤ))‖
        ≤ ∑ a ∈ (Finset.range (p ^ k)).filter (fun a ↦ Nat.Coprime a (p ^ k)),
            ‖(∏ j : Fin 4, quadGaussSum (p ^ k) (quatSign j * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 2) 0) *
              addCharZMod (p ^ k) (-m * (a : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (Finset.range (p ^ k)).filter (fun a ↦ Nat.Coprime a (p ^ k)),
            ((p ^ k : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum fun a ha ↦ by
            rw [norm_mul, norm_addCharZMod, mul_one, prod_quatSign_quadGaussSum_one,
              norm_pow, Complex.norm_real]
            have hcop := (mem_filter.mp ha).2
            have ha_nd : ¬ (p : ℤ) ∣ (a : ℤ) := fun h ↦
              hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp h)
                (dvd_pow_self p (by omega)))
            rw [quadGaussSum_zero_linear_prime_pow hp hp2 ha_nd,
              Real.norm_of_nonneg (by positivity)]
      _ ≤ ((p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hpk_ne : ((p ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  calc ‖quatKloostermanSum (p ^ k) (fun _ ↦ 1) 0 m 0‖ / ((p ^ k : ℕ) : ℝ) ^ 4
      ≤ (((p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 2) / ((p ^ k : ℕ) : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hS (by positivity)
    _ = ((1 : ℝ) / (p : ℝ)) ^ k := by
          rw [one_div, inv_pow]; push_cast
          field_simp [(show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)]

private lemma tsum_norm_singTerm_one_odd_prime_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ) :
    ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖ ≤ 1 + 3 / (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hgeom : Summable (fun k : ℕ ↦ ((1 : ℝ) / (p : ℝ)) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hlt1
  have hle : ∀ k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖ ≤ ((1 : ℝ) / (p : ℝ)) ^ k := fun k ↦ by
    rcases k with _ | k
    · simp [singTerm_one]
    · exact norm_singTerm_one_odd_prime_pow_le hp hp2 m (by omega)
  have hsum : Summable (fun k : ℕ ↦ ‖singTerm (fun _ ↦ 1) m (p ^ k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom
  calc ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖
      ≤ ∑' k : ℕ, ((1 : ℝ) / (p : ℝ)) ^ k := hsum.tsum_le_tsum hle hgeom
    _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := tsum_geometric_of_lt_one (by positivity) hlt1
    _ ≤ 1 + 3 / (p : ℝ) := by
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := sub_pos.mpr hlt1
          rw [← one_div, div_le_iff₀ hpos]
          have hmul : (1 + 3 / (p : ℝ)) * (1 - 1 / (p : ℝ)) =
              1 + (2 * (p : ℝ) - 3) / (p : ℝ) ^ 2 := by
            field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
          rw [hmul]
          have hnn : 0 ≤ (2 * (p : ℝ) - 3) / (p : ℝ) ^ 2 :=
            div_nonneg (by linarith) (by positivity)
          linarith

private lemma norm_singTerm_one_coprime_le {m : ℤ} {b : ℕ} (hb : 1 ≤ b)
    (hcop : ∀ p ∈ (2 * m.natAbs).primeFactors, ¬ p ∣ b) (hm : m ≠ 0) :
    ‖singTerm (fun _ ↦ 1) m b‖ ≤ 1 / (b : ℝ) ^ 2 := by
  have hb0 : b ≠ 0 := by omega
  have h2m0 : 2 * m.natAbs ≠ 0 := Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hm)
  have hp_good : ∀ p ∈ b.primeFactors, p.Prime ∧ p ≠ 2 ∧ ¬ ((p : ℤ) ∣ m) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpb := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ 2 * m.natAbs := fun h ↦
      hcop p (Nat.mem_primeFactors.mpr ⟨hp', h, h2m0⟩) hpb
    refine ⟨hp', fun h2 ↦ hnd (h2 ▸ dvd_mul_right 2 m.natAbs), fun hpm ↦ ?_⟩
    exact hnd (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hpm) 2)
  by_cases hsf : Squarefree b
  · have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ ((p : ℤ) ∣ m)) →
        ‖singTerm (fun _ ↦ 1) m (∏ p ∈ S, p)‖ = 1 / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2 := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp [singTerm_one]
      | @insert p s hp ih =>
        intro hS
        rcases hS p (mem_insert_self p s) with ⟨hp', hp2, hpm⟩
        have hs_pos : 1 ≤ ∏ r ∈ s, r :=
          Finset.one_le_prod fun r hr ↦ (hS r (mem_insert_of_mem hr)).1.one_lt.le
        have hcop_ps : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
          (Nat.coprime_primes hp' (hS r (mem_insert_of_mem hr)).1).mpr
            (ne_of_mem_of_not_mem hr hp).symm
        rw [Finset.prod_insert hp, singTerm_mul_of_coprime _ _ hp'.one_le hs_pos hcop_ps,
          norm_mul, norm_singTerm_one_prime_of_not_dvd hp' hp2 hpm,
          ih fun r hr ↦ hS r (mem_insert_of_mem hr)]
        push_cast; ring
    have heq := hprod b.primeFactors hp_good
    rw [Nat.prod_primeFactors_of_squarefree hsf] at heq
    exact heq.le
  · have hex : ∃ p ∈ b.primeFactors, 2 ≤ b.factorization p := by
      by_contra hall
      push Not at hall
      refine hsf ?_
      rw [← Nat.prod_factorization_pow_eq_self hb0, Nat.prod_factorization_eq_prod_primeFactors]
      have heq : (∏ p ∈ b.primeFactors, p ^ b.factorization p) = ∏ p ∈ b.primeFactors, p :=
        Finset.prod_congr rfl fun p hp ↦ by
          have hp' := Nat.prime_of_mem_primeFactors hp
          have h1 := hp'.factorization_pos_of_dvd hb0 (Nat.dvd_of_mem_primeFactors hp)
          have h2 := hall p hp
          rw [show b.factorization p = 1 by omega, pow_one]
      rw [heq]
      exact squarefree_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    rcases hex with ⟨p, hp, hk2⟩
    rcases hp_good p hp with ⟨hp', hp2, hpm⟩
    set k := b.factorization p
    set r := b / p ^ k
    have hpow_dvd : p ^ k ∣ b := Nat.ordProj_dvd b p
    have hmul : p ^ k * r = b := Nat.mul_div_cancel' hpow_dvd
    have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hb hpow_dvd) (pow_pos hp'.pos k)
    have hndp : ¬ p ∣ r := fun hpr ↦ by
      have h1 : p ^ (k + 1) ∣ b := by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hpr
      have hle := (hp'.pow_dvd_iff_le_factorization hb0).mp h1; omega
    have hcop_kr : (p ^ k).Coprime r := (hp'.coprime_iff_not_dvd.mpr hndp).pow_left k
    have hzero : singTerm (fun _ ↦ 1) m b = 0 := by
      rw [← hmul, singTerm_mul_of_coprime _ _ (Nat.one_le_pow k p hp'.pos) hr1 hcop_kr]
      simp only [singTerm, pow_ne_zero k hp'.ne_zero, ↓reduceIte,
        quatKloostermanSum_prime_pow_eq_zero hp' hp2 hk2 (fun _ ↦ ⟨squarefree_one, le_rfl⟩) hpm,
        zero_div, zero_mul]
    rw [hzero, norm_zero]; positivity

private lemma tsum_inv_sq_le_two :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) ≤ 2 := by
  refine Real.tsum_le_of_sum_range_le
    (fun n ↦ by split_ifs <;> positivity) fun N ↦ ?_
  have haux : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.range (k + 1), (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) ≤
        2 - 1 / (k : ℝ) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simp [Finset.sum_range_succ]; norm_num
    | succ r hr ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
            1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)]; ring]
        exact one_div_le_one_div_of_le (mul_pos hr_pos hr1_pos) (by push_cast; nlinarith)
      linarith
  rcases N with _ | N
  · simp
  rcases N with _ | N
  · simp
  · have h1 := haux (N + 1) (by omega)
    have hnn : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Global upper bound for the quaternary singular series at $D \equiv 1$:
for every nonzero integer $m$,
$\|\mathfrak{S}(1; m)\| \le 6 \prod_{p \mid |m|} (1 + 3/p)$. -/
theorem norm_singularSeries_one_le {m : ℤ} (hm : m ≠ 0) :
    ‖∑' q : ℕ, if q = 0 then (0 : ℂ) else
        quatKloostermanSum q (fun _ ↦ 1) 0 m 0 / (q : ℂ) ^ 4‖ ≤
      6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) := by
  have hsum : Summable (fun q : ℕ ↦ ‖singTerm (fun _ ↦ 1) m q‖) :=
    summable_norm_singTerm (fun _ ↦ squarefree_one) hm
  change ‖∑' q : ℕ, singTerm (fun _ ↦ 1) m q‖ ≤ _
  have hnorm_le : ‖∑' q : ℕ, singTerm (fun _ ↦ 1) m q‖ ≤
      ∑' q : ℕ, ‖singTerm (fun _ ↦ 1) m q‖ := norm_tsum_le_tsum_norm hsum
  let S := (2 * m.natAbs).primeFactors
  have hfac := tsum_factor_primes (R := ℝ) (f := fun q ↦ ‖singTerm (fun _ ↦ 1) m q‖) S
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
    (by simp [singTerm])
    (fun a b ha hb hc ↦ by rw [singTerm_mul_of_coprime _ _ ha hb hc, norm_mul])
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hsum)
  have h2_mem : 2 ∈ S := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_right 2 m.natAbs,
      Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hm)⟩
  have hprod_le : (∏ p ∈ S, ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖) ≤
      3 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) := by
    rw [← Finset.mul_prod_erase S _ h2_mem]
    have hsub : S.erase 2 ⊆ m.natAbs.primeFactors := fun p hp ↦ by
      have hp_ne2 : p ≠ 2 := (mem_erase.mp hp).1
      have hpS := (mem_erase.mp hp).2
      have hp' := Nat.prime_of_mem_primeFactors hpS
      have hpm : p ∣ m.natAbs := (hp'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hpS)).resolve_left
        fun h2 ↦ hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h2)
      exact Nat.mem_primeFactors.mpr ⟨hp', hpm, Int.natAbs_ne_zero.mpr hm⟩
    have herase_le : (∏ p ∈ S.erase 2, ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖) ≤
        ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) := by
      calc (∏ p ∈ S.erase 2, ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖)
          ≤ ∏ p ∈ S.erase 2, (1 + 3 / (p : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
                fun p hp ↦ tsum_norm_singTerm_one_odd_prime_le
                  (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2) (mem_erase.mp hp).1 m
        _ ≤ ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) :=
              Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ ↦ by positivity)
                fun p _ _ ↦ by
                  have hnn : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
                  linarith
    exact mul_le_mul (tsum_norm_singTerm_one_two_le m) herase_le
      (Finset.prod_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (by norm_num)
  have htail_le : (∑' b : ℕ, if ∀ p ∈ S, ¬ p ∣ b then ‖singTerm (fun _ ↦ 1) m b‖ else 0) ≤ 2 := by
    have hsum_inv : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
      have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_) h1
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, one_div, Real.rpow_two]; exact le_rfl
    have hle_b : ∀ b : ℕ, (if ∀ p ∈ S, ¬ p ∣ b then ‖singTerm (fun _ ↦ 1) m b‖ else 0) ≤
        (if b = 0 then (0 : ℝ) else 1 / (b : ℝ) ^ 2) := fun b ↦ by
      by_cases hb0 : b = 0
      · subst hb0; split_ifs <;> simp [singTerm]
      · simp only [hb0, ↓reduceIte]
        split_ifs with hcop
        · exact norm_singTerm_one_coprime_le (Nat.pos_of_ne_zero hb0) hcop hm
        · positivity
    have hsum_tail : Summable
        (fun b : ℕ ↦ if ∀ p ∈ S, ¬ p ∣ b then ‖singTerm (fun _ ↦ 1) m b‖ else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle_b hsum_inv
    exact (hsum_tail.tsum_le_tsum hle_b hsum_inv).trans tsum_inv_sq_le_two
  calc ‖∑' q : ℕ, singTerm (fun _ ↦ 1) m q‖
      ≤ ∑' q : ℕ, ‖singTerm (fun _ ↦ 1) m q‖ := hnorm_le
    _ = (∏ p ∈ S, ∑' k : ℕ, ‖singTerm (fun _ ↦ 1) m (p ^ k)‖) *
          ∑' b : ℕ, if ∀ p ∈ S, ¬ p ∣ b then ‖singTerm (fun _ ↦ 1) m b‖ else 0 := hfac
    _ ≤ (3 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ))) * 2 :=
          mul_le_mul hprod_le htail_le
            (tsum_nonneg fun _ ↦ by split_ifs <;> positivity) (by positivity)
    _ = 6 * ∏ p ∈ m.natAbs.primeFactors, (1 + 3 / (p : ℝ)) := by ring

end PaperLib.NumberTheory.RomanoffSumset
