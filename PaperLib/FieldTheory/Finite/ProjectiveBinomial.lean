module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Root Counts of Projective Binomials $X^{q+1} - bX + b$ over Finite Fields (Bluher's Theorem)

This module formalizes Bluher's theorem (A. W. Bluher, "On $x^{q+1} + ax + b$",
*Finite Fields Appl.* 10 (2004), 285--305, Theorem 5.6) on the root counts and parameter
distributions of the projective-type binomial $x^{p^k + 1} - b x + b = 0$ over a finite field $K$
of cardinality $|K| = p^m$ ($p$ prime, $m, k \ge 1$):

1. **Root-count and parameter-count definitions (`FiniteField.bluherRootCount`,
   `FiniteField.bluherParameterCount`)**: for a finite field `K` and parameters `p, k : ℕ`,
   `bluherRootCount K p k b` counts solutions `x : K` to `x ^ (p ^ k + 1) - b * x + b = 0`, and
   `bluherParameterCount K p k i` counts nonzero parameters `b : K` having `bluherRootCount` equal
   to `i`.
2. **Possible root counts (`FiniteField.bluherRootCount_mem_of_ne_zero`)**: setting
   $Q := p^{\gcd(m, k)}$, every nonzero parameter $b \in K^\times$ has
   $\mathrm{bluherRootCount}(K, p, k, b) \in \{0, 1, 2, Q + 1\}$.
3. **Exact distribution of parameter counts (`FiniteField.bluherParameterCount_even`,
   `FiniteField.bluherParameterCount_odd_of_odd_prime`,
   `FiniteField.bluherParameterCount_odd_of_even_prime`,
   `FiniteField.bluherParameterCount_top_eq_zero_iff`)**: setting $h := m / \gcd(m, k)$, we
   establish Bluher's closed formulas for $N_0, N_1, N_2, N_{Q+1}$ across the three parity cases
   ($h$ even; $h$ odd and $p$ odd; $h$ odd and $p = 2$) and deduce that for $h > 1$ (i.e.
   $m \nmid k$), $N_{Q+1} = 0$ holds if and only if $h = 2$.

## Main declarations
* `FiniteField.bluherRootCount`, `FiniteField.bluherRootCount_def`,
  `FiniteField.bluherRootCount_zero`, `FiniteField.bluherRootCount_pos_iff`,
  `FiniteField.bluherRootCount_eq_zero_iff`: root-count function and basic API.
* `FiniteField.bluherParameterCount`, `FiniteField.bluherParameterCount_def`,
  `FiniteField.bluherParameterCount_pos_iff`, `FiniteField.bluherParameterCount_eq_zero_iff`:
  nonzero parameter-count function and basic API.
* `FiniteField.bluherRootCount_mem_of_ne_zero`: dichotomy showing every nonzero $b \in K^\times$
  gives $0, 1, 2,$ or $Q + 1$ roots in $K$.
* `FiniteField.bluherParameterCount_even`, `FiniteField.bluherParameterCount_odd_of_odd_prime`,
  `FiniteField.bluherParameterCount_odd_of_even_prime`,
  `FiniteField.bluherParameterCount_top_eq_zero_iff`: exact parameter distributions and $N_{Q+1}=0$
  characterization.

## References

* Xiaoqiang Wang, Dabin Zheng, *Several classes of PcN power functions over finite fields*,
  arXiv:2104.12942 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteField

/-! ### 1. Root-Count and Parameter-Count Definitions and Basic API -/

section Definitions
variable (K : Type*) [Field K] [Finite K]
/-- The number of roots `x : K` of the projective-type binomial `x ^ (p ^ k + 1) - b * x + b = 0`
in a finite field `K`. -/
noncomputable def bluherRootCount (p k : ℕ) (b : K) : ℕ :=
  Nat.card {x : K // x ^ (p ^ k + 1) - b * x + b = 0}
omit [Finite K] in
/-- Definitional unfolding of `FiniteField.bluherRootCount`. -/
theorem bluherRootCount_def (p k : ℕ) (b : K) :
    bluherRootCount K p k b = Nat.card {x : K // x ^ (p ^ k + 1) - b * x + b = 0} := rfl
/-- The number of nonzero parameters `b : K` (`b ≠ 0`) for which `x ^ (p ^ k + 1) - b * x + b = 0`
has exactly `i` roots in `K`. -/
noncomputable def bluherParameterCount (p k i : ℕ) : ℕ :=
  Nat.card {b : K // b ≠ 0 ∧ bluherRootCount K p k b = i}
omit [Finite K] in
/-- Definitional unfolding of `FiniteField.bluherParameterCount`. -/
theorem bluherParameterCount_def (p k i : ℕ) :
    bluherParameterCount K p k i = Nat.card {b : K // b ≠ 0 ∧ bluherRootCount K p k b = i} := rfl
omit [Finite K] in
/-- At `b = 0`, the unique root of `x ^ (p ^ k + 1) = 0` in a field is `x = 0`, so
`bluherRootCount K p k 0 = 1`. -/
@[simp] theorem bluherRootCount_zero (p k : ℕ) : bluherRootCount K p k 0 = 1 := by
  rw [bluherRootCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, ⟨0, by simp⟩⟩
  simp only [zero_mul, sub_zero, add_zero, pow_eq_zero_iff (Nat.succ_ne_zero _)] at hx hy
  exact Subtype.ext (hx.trans hy.symm)
/-- Positivity of `bluherRootCount K p k b` is equivalent to the existence of a root in `K`. -/
theorem bluherRootCount_pos_iff {p k : ℕ} {b : K} :
    0 < bluherRootCount K p k b ↔ ∃ x : K, x ^ (p ^ k + 1) - b * x + b = 0 := by
  have _ : Finite {x : K // x ^ (p ^ k + 1) - b * x + b = 0} := Subtype.finite
  rw [bluherRootCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, inferInstance⟩⟩
/-- Vanishing of `bluherRootCount K p k b` is equivalent to having no roots in `K`. -/
theorem bluherRootCount_eq_zero_iff {p k : ℕ} {b : K} :
    bluherRootCount K p k b = 0 ↔ ∀ x : K, x ^ (p ^ k + 1) - b * x + b ≠ 0 := by
  constructor
  · intro h0 x hx; exact Nat.ne_of_gt ((bluherRootCount_pos_iff K).mpr ⟨x, hx⟩) h0
  · intro hall; by_contra hne
    obtain ⟨x, hx⟩ := (bluherRootCount_pos_iff K).mp (Nat.pos_of_ne_zero hne); exact hall x hx
/-- Positivity of `bluherParameterCount K p k i` is equivalent to the existence of a nonzero
parameter `b : K` with `bluherRootCount K p k b = i`. -/
theorem bluherParameterCount_pos_iff {p k i : ℕ} :
    0 < bluherParameterCount K p k i ↔ ∃ b : K, b ≠ 0 ∧ bluherRootCount K p k b = i := by
  have _ : Finite {b : K // b ≠ 0 ∧ bluherRootCount K p k b = i} := Subtype.finite
  rw [bluherParameterCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨b, hb⟩, _⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨⟨b, hb⟩, inferInstance⟩⟩
/-- Vanishing of `bluherParameterCount K p k i` is equivalent to no nonzero parameter `b : K`
having `bluherRootCount K p k b = i`. -/
theorem bluherParameterCount_eq_zero_iff {p k i : ℕ} :
    bluherParameterCount K p k i = 0 ↔ ∀ b : K, b ≠ 0 → bluherRootCount K p k b ≠ i := by
  constructor
  · intro h0 b hb hi; exact Nat.ne_of_gt ((bluherParameterCount_pos_iff K).mpr ⟨b, hb, hi⟩) h0
  · intro hall; by_contra hne
    obtain ⟨b, hb, hi⟩ := (bluherParameterCount_pos_iff K).mp (Nat.pos_of_ne_zero hne)
    exact hall b hb hi

end Definitions
/-! ### 2. Rational Parametrization and Frobenius-Subfield Bridges -/
section Helpers
private def bluherRat {K : Type*} [Field K] (p k : ℕ) (x : K) : K := x ^ (p ^ k + 1) / (x - 1)
private lemma bluherRat_ne_zero {K : Type*} [Field K] (p k : ℕ) {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : bluherRat p k x ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hx0) (sub_ne_zero.mpr hx1)
private lemma bluherRat_sub_pow_eq {K : Type*} [Field K] (p k : ℕ) {x₀ : K} (hx₀1 : x₀ ≠ 1) :
    bluherRat p k x₀ - x₀ ^ (p ^ k) = x₀ ^ (p ^ k) / (x₀ - 1) := by
  have hx1' : x₀ - 1 ≠ 0 := sub_ne_zero.mpr hx₀1
  rw [bluherRat, pow_succ]; field_simp [hx1']; ring
private lemma bluherRat_sub_pow_ne_zero {K : Type*} [Field K] (p k : ℕ) {x₀ : K}
    (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) : bluherRat p k x₀ - x₀ ^ (p ^ k) ≠ 0 := by
  rw [bluherRat_sub_pow_eq p k hx₀1]; exact div_ne_zero (pow_ne_zero _ hx₀0) (sub_ne_zero.mpr hx₀1)
private lemma eq_zero_iff_bluherRat_eq {K : Type*} [Field K] (p k : ℕ) {b : K} (hb : b ≠ 0)
    (x : K) : x ^ (p ^ k + 1) - b * x + b = 0 ↔ x ≠ 0 ∧ x ≠ 1 ∧ bluherRat p k x = b := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by rintro rfl; simp [hb] at hx
    have hx1 : x ≠ 1 := by rintro rfl; simp at hx
    refine ⟨hx0, hx1, ?_⟩; rw [bluherRat, div_eq_iff (sub_ne_zero.mpr hx1)]; linear_combination hx
  · rintro ⟨_, hx1, rfl⟩
    have hdiv : bluherRat p k x * (x - 1) = x ^ (p ^ k + 1) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hx1)
    linear_combination -hdiv
private def rootEquivBluherRatFiber {K : Type*} [Field K] (p k : ℕ) {b : K} (hb : b ≠ 0) :
    {x : K // x ^ (p ^ k + 1) - b * x + b = 0} ≃
      {x : {x : K // x ≠ 0 ∧ x ≠ 1} // bluherRat p k x.val = b} where
  toFun x := ⟨⟨x.val, ((eq_zero_iff_bluherRat_eq p k hb x.val).mp x.property).1,
    ((eq_zero_iff_bluherRat_eq p k hb x.val).mp x.property).2.1⟩,
    ((eq_zero_iff_bluherRat_eq p k hb x.val).mp x.property).2.2⟩
  invFun x := ⟨x.val.val,
      (eq_zero_iff_bluherRat_eq p k hb x.val.val).mpr ⟨x.val.property.1, x.val.property.2,
          x.property⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
private lemma bluherRootCount_eq_natCard_fiber {K : Type*} [Field K] (p k : ℕ)
    {b : K} (hb : b ≠ 0) : bluherRootCount K p k b =
      Nat.card {x : {x : K // x ≠ 0 ∧ x ≠ 1} // bluherRat p k x.val = b} := by
  rw [bluherRootCount_def, Nat.card_congr (rootEquivBluherRatFiber p k hb)]
private lemma charP_of_natCard_eq_prime_pow {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (_hm : 0 < m) (hK : Nat.card K = p ^ m) : CharP K p := by
  obtain ⟨q, hq⟩ := CharP.exists K; let _ := Fintype.ofFinite K
  obtain ⟨n, hq_prime, hcard⟩ := FiniteField.card K q
  rw [Nat.card_eq_fintype_card, hcard] at hK
  have hdvd : q ∣ p := hq_prime.dvd_of_dvd_pow
    (hK ▸ dvd_pow_self q (Nat.pos_iff_ne_zero.mp n.pos))
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
  · exact (Nat.not_prime_one hq_prime).elim
  · exact hq
private lemma finrank_zmod_eq_of_natCard_eq_prime_pow {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] :
    Module.finrank (ZMod p) K = m := by
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
  rw [Nat.card_zmod, hK] at hcard; exact Nat.pow_right_injective hp.one_lt hcard.symm
private noncomputable def frobField (K : Type*) [Field K] (p d : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] : IntermediateField (ZMod p) K :=
  IntermediateField.frobeniusPow (ZMod p) K d
private lemma mem_frobField_iff_pow_prime_pow {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] (x : K) :
    x ∈ frobField K p (Nat.gcd m k) ↔ x ^ (p ^ k) = x := by
  have hm_rank := finrank_zmod_eq_of_natCard_eq_prime_pow hp hK
  rw [frobField, Nat.gcd_comm, ← hm_rank, ← IntermediateField.frobeniusPow_eq_gcd (K := ZMod p) k,
    IntermediateField.mem_frobeniusPow, Nat.card_zmod]
private lemma mem_frobField_iff_pow_gcd {K : Type*} [Field K] (p d : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] (x : K) : x ∈ frobField K p d ↔ x ^ (p ^ d) = x := by
  rw [frobField, IntermediateField.mem_frobeniusPow, Nat.card_zmod]
private lemma natCard_frobField_of_dvd {K : Type*} [Field K] [Finite K] {p m d : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) (hd : d ∣ m) [Fact p.Prime] [Algebra (ZMod p) K] :
    Nat.card (frobField K p d) = p ^ d := by
  have hm_rank := finrank_zmod_eq_of_natCard_eq_prime_pow hp hK
  rw [frobField, IntermediateField.natCard_frobeniusPow_of_dvd (hm_rank ▸ hd), Nat.card_zmod]
private lemma natCard_frobField {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] :
    Nat.card (frobField K p (Nat.gcd m k)) = p ^ Nat.gcd m k :=
  natCard_frobField_of_dvd hp hK (Nat.gcd_dvd_left m k)
private lemma finrank_frobField_over {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] :
    Module.finrank (frobField K p (Nat.gcd m k)) K = m / Nat.gcd m k := by
  have hm_rank := finrank_zmod_eq_of_natCard_eq_prime_pow hp hK
  have hd_rank : Module.finrank (ZMod p) (frobField K p (Nat.gcd m k)) = Nat.gcd m k := by
    rw [frobField, IntermediateField.finrank_frobeniusPow_of_dvd
      (hm_rank ▸ Nat.gcd_dvd_left m k)]
  have hmul := Module.finrank_mul_finrank (ZMod p) (frobField K p (Nat.gcd m k)) K
  rw [hd_rank, hm_rank] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left k hm)
    (hmul.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm)
private lemma natCard_eq_mul_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (c : ℕ) (hf : ∀ b : β, Nat.card {a : α // f a = b} = c) :
    Nat.card α = c * Nat.card β := by
  classical
  let _ := Fintype.ofFinite β; rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp_rw [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
private lemma add_pow_prime_pow {R : Type*} [CommRing R] (p k : ℕ) [Fact p.Prime] [CharP R p]
    (x y : R) : (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_succ, ← pow_mul,
      ← pow_succ]
private lemma sub_pow_prime_pow {R : Type*} [CommRing R] (p k : ℕ) [Fact p.Prime] [CharP R p]
    (x y : R) : (x - y) ^ (p ^ k) = x ^ (p ^ k) - y ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_succ, ← pow_mul,
      ← pow_succ]
private lemma gcd_pow_sub_one {p m k : ℕ} (hp : 1 < p) (hm : 0 < m) :
    Nat.gcd (p ^ k - 1) (p ^ m - 1) = p ^ Nat.gcd m k - 1 := by
  set d := Nat.gcd m k; set g := Nat.gcd (p ^ k - 1) (p ^ m - 1)
  have hdvd_k : p ^ d - 1 ∣ p ^ k - 1 := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right m k; rw [ht, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ d) 1 t
  have hdvd_m : p ^ d - 1 ∣ p ^ m - 1 := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left m k; rw [ht, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ d) 1 t
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hdvd_k hdvd_m)
  have hpm_pos : 0 < p ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' hp)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hpm_pos; have : NeZero g := ⟨hg_pos.ne'⟩
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (zero_lt_one.trans hp)
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (zero_lt_one.trans hp)
  have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow d p (zero_lt_one.trans hp)
  have hpow_k : (p : ZMod g) ^ k = 1 := by
    have hmod : p ^ k ≡ 1 [MOD g] := ((Nat.modEq_iff_dvd' hpk1).mpr (Nat.gcd_dvd_left _ _)).symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (p ^ k) 1 g).mpr hmod
  have hpow_m : (p : ZMod g) ^ m = 1 := by
    have hmod : p ^ m ≡ 1 [MOD g] := ((Nat.modEq_iff_dvd' hpm1).mpr (Nat.gcd_dvd_right _ _)).symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (p ^ m) 1 g).mpr hmod
  have hord_d : orderOf (p : ZMod g) ∣ d :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow_m) (orderOf_dvd_iff_pow_eq_one.mpr hpow_k)
  have hpow_d : (p : ZMod g) ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_d
  have hpow_d' : ((p ^ d : ℕ) : ZMod g) = ((1 : ℕ) : ZMod g) := by push_cast; exact hpow_d
  have hmod_d : 1 ≡ p ^ d [MOD g] := ((ZMod.natCast_eq_natCast_iff (p ^ d) 1 g).mp hpow_d').symm
  exact (Nat.modEq_iff_dvd' hpd1).mp hmod_d
private lemma units_pow_sub_one_eq_iff_exists_frobField {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K]
    (k : ℕ) (u u' : Kˣ) :
    u' ^ (p ^ k - 1) = u ^ (p ^ k - 1) ↔
      ∃ c : frobField K p (Nat.gcd m k), c ≠ 0 ∧ (u' : K)⁻¹ = c⁻¹ • (u : K)⁻¹ := by
  classical
  let _ := Fintype.ofFinite K
  set F := frobField K p (Nat.gcd m k)
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  constructor
  · intro heq
    have hdiv : (u' * u⁻¹) ^ (p ^ k - 1) = 1 := by rw [mul_pow, heq, inv_pow, mul_inv_cancel]
    have hmem : ((u' * u⁻¹ : Kˣ) : K) ∈ F := by
      rw [mem_frobField_iff_pow_prime_pow hp hK]
      have h1' : ((u' * u⁻¹ : Kˣ) : K) ^ (p ^ k - 1) = 1 := congrArg Units.val hdiv
      calc ((u' * u⁻¹ : Kˣ) : K) ^ (p ^ k)
          = ((u' * u⁻¹ : Kˣ) : K) ^ (p ^ k - 1 + 1) := by rw [Nat.sub_add_cancel hpos_pk]
        _ = ((u' * u⁻¹ : Kˣ) : K) ^ (p ^ k - 1) * ((u' * u⁻¹ : Kˣ) : K) := pow_succ _ _
        _ = ((u' * u⁻¹ : Kˣ) : K) := by rw [h1', one_mul]
    set c : F := ⟨((u' * u⁻¹ : Kˣ) : K), hmem⟩
    refine ⟨c, fun h0 ↦ (u' * u⁻¹).ne_zero (congrArg Subtype.val h0), ?_⟩
    change (u' : K)⁻¹ = ((c⁻¹ : F) : K) * (u : K)⁻¹
    have hcinv : ((c⁻¹ : F) : K) = ((c : F) : K)⁻¹ := rfl
    rw [hcinv, show ((c : F) : K) = ((u' * u⁻¹ : Kˣ) : K) from rfl, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ u.ne_zero, mul_one]
  · rintro ⟨c, hc_ne, hinv⟩
    have hc_val : ((c : F) : K) ≠ 0 := fun h0 ↦ hc_ne (Subtype.ext h0)
    have hmul : (u' : K) = ((c : F) : K) * (u : K) := by
      apply inv_injective; change (u' : K)⁻¹ = (((c : F) : K) * (u : K))⁻¹; rw [mul_inv]; exact hinv
    have hc_pk : ((c : F) : K) ^ (p ^ k) = ((c : F) : K) :=
      (mem_frobField_iff_pow_prime_pow hp hK ((c : F) : K)).mp c.property
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hmul, mul_pow]
    suffices h1 : ((c : F) : K) ^ (p ^ k - 1) = 1 by rw [h1, one_mul]
    apply mul_right_cancel₀ hc_val; rw [← pow_succ, Nat.sub_add_cancel hpos_pk, hc_pk, one_mul]

/-! ### 3. Linearized Kernel Analysis and Possible Root Counts -/

private noncomputable def bluherLinMap {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) (x₀ : K) : K →ₗ[frobField K p (Nat.gcd m k)] K where
  toFun z := (bluherRat p k x₀ - x₀ ^ (p ^ k)) * z ^ (p ^ k) - x₀ * z
  map_add' z₁ z₂ := by rw [add_pow_prime_pow p k]; ring
  map_smul' c z := by
    change (bluherRat p k x₀ - x₀ ^ (p ^ k)) * ((c : K) * z) ^ (p ^ k) - x₀ * ((c : K) * z) =
      (c : K) * ((bluherRat p k x₀ - x₀ ^ (p ^ k)) * z ^ (p ^ k) - x₀ * z)
    have hc : (c : K) ^ (p ^ k) = (c : K) :=
      (mem_frobField_iff_pow_prime_pow hp hK (c : K)).mp c.property
    rw [mul_pow, hc]; ring
private lemma bluherLinMap_apply_inv_sub_eq_one_iff {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀1 : x₀ ≠ 1) {x : K} (hxx₀ : x ≠ x₀) :
    bluherLinMap hp hK k x₀ (x - x₀)⁻¹ = 1 ↔
      x ^ (p ^ k + 1) - bluherRat p k x₀ * x + bluherRat p k x₀ = 0 := by
  set b := bluherRat p k x₀
  have hb0 : x₀ ^ (p ^ k + 1) - b * x₀ + b = 0 := by
    rw [show b = x₀ ^ (p ^ k + 1) / (x₀ - 1) from rfl]; field_simp [sub_ne_zero.mpr hx₀1]; ring
  have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  have hx_eq : x = x₀ + (x - x₀)⁻¹⁻¹ := by rw [inv_inv, add_sub_cancel]
  set z := (x - x₀)⁻¹; have hz : z ≠ 0 := inv_ne_zero hsub
  have hzpow : z ^ (p ^ k + 1) ≠ 0 := pow_ne_zero _ hz
  change (b - x₀ ^ (p ^ k)) * z ^ (p ^ k) - x₀ * z = 1 ↔ _
  have hpoly : x ^ (p ^ k + 1) - b * x + b =
      (x₀ ^ (p ^ k + 1) - b * x₀ + b) +
        (1 - ((b - x₀ ^ (p ^ k)) * z ^ (p ^ k) - x₀ * z)) / z ^ (p ^ k + 1) := by
    rw [hx_eq, pow_succ, add_pow_prime_pow p k]; simp only [inv_pow]; field_simp [hz, hzpow]; ring
  rw [hpoly, hb0, zero_add, div_eq_zero_iff, or_iff_left hzpow, sub_eq_zero, eq_comm]
private def otherRootsEquivLinFiber {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀1 : x₀ ≠ 1) :
    {x : K // x ^ (p ^ k + 1) - bluherRat p k x₀ * x + bluherRat p k x₀ = 0 ∧ x ≠ x₀} ≃
      {z : K // bluherLinMap hp hK k x₀ z = 1} where
  toFun x := ⟨(x.val -
      x₀)⁻¹, (bluherLinMap_apply_inv_sub_eq_one_iff hp hK k hx₀1 x.property.2).mpr x.property.1⟩
  invFun z :=
    have hz0 : z.val ≠ 0 := by
      intro hz0; have h0 : bluherLinMap hp hK k x₀ z.val = 0 := by rw [hz0]; exact map_zero _
      rw [z.property] at h0; exact one_ne_zero h0
    have hxx₀ : x₀ + z.val⁻¹ ≠ x₀ := by simp [hz0]
    ⟨x₀ + z.val⁻¹,
      (bluherLinMap_apply_inv_sub_eq_one_iff hp hK k hx₀1 hxx₀).mp (by
        have hinv : (x₀ + z.val⁻¹ - x₀)⁻¹ = z.val := by rw [add_sub_cancel_left, inv_inv]
        rw [hinv]; exact z.property),
      hxx₀⟩
  left_inv x := Subtype.ext (by simp); right_inv z := Subtype.ext (by simp)
private lemma bluherRootCount_bluherRat_eq_one_add {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀1 : x₀ ≠ 1) :
    bluherRootCount K p k (bluherRat p k x₀) =
      1 + Nat.card {z : K // bluherLinMap hp hK k x₀ z = 1} := by
  classical
  let _ := Fintype.ofFinite K
  set b := bluherRat p k x₀
  have hb0 : x₀ ^ (p ^ k + 1) - b * x₀ + b = 0 := by
    rw [show b = x₀ ^ (p ^ k + 1) / (x₀ - 1) from rfl]; field_simp [sub_ne_zero.mpr hx₀1]; ring
  rw [bluherRootCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit : Finset.univ.filter (fun x : K ↦ x ^ (p ^ k + 1) - b * x + b = 0) =
      insert x₀ (Finset.univ.filter
        (fun x : K ↦ x ^ (p ^ k + 1) - b * x + b = 0 ∧ x ≠ x₀)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hx : x = x₀
    · subst hx; simp [hb0]
    · simp [hx]
  rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, Nat.card_congr (otherRootsEquivLinFiber hp hK k hx₀1)]
private lemma natCard_ker_bluherLinMap {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) :
    Nat.card (LinearMap.ker (bluherLinMap hp hK k x₀)) ∈ ({1, p ^ Nat.gcd m k} : Set ℕ) := by
  set F := frobField K p (Nat.gcd m k); set L := bluherLinMap hp hK k x₀
  by_cases hker : LinearMap.ker L = ⊥
  · left; rw [hker]; exact Nat.card_unique
  · right; rw [← ne_eq, Submodule.ne_bot_iff] at hker; obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hker
    have hcoeff : bluherRat p k x₀ - x₀ ^ (p ^ k) ≠ 0 := bluherRat_sub_pow_ne_zero p k hx₀0 hx₀1
    have hw₀_eq : w₀ ^ (p ^ k) = x₀ / (bluherRat p k x₀ - x₀ ^ (p ^ k)) * w₀ := by
      have h0 : L w₀ = 0 := LinearMap.mem_ker.mp hw₀_mem
      change (bluherRat p k x₀ - x₀ ^ (p ^ k)) * w₀ ^ (p ^ k) - x₀ * w₀ = 0 at h0
      rw [div_mul_eq_mul_div, eq_div_iff hcoeff]; linear_combination h0
    have heq : F ≃ LinearMap.ker L :=
      { toFun := fun a ↦ ⟨(a : K) * w₀, by
          rw [LinearMap.mem_ker]; change (bluherRat p k x₀ - x₀ ^ (p ^ k)) *
            ((a : K) * w₀) ^ (p ^ k) - x₀ * ((a : K) * w₀) = 0
          have ha : (a : K) ^ (p ^ k) = (a : K) :=
            (mem_frobField_iff_pow_prime_pow hp hK (a : K)).mp a.property
          rw [mul_pow, ha, hw₀_eq]; field_simp [hcoeff]; ring⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w / w₀, by
          rw [mem_frobField_iff_pow_prime_pow hp hK, div_pow]
          have hw_eq : w ^ (p ^ k) = x₀ / (bluherRat p k x₀ - x₀ ^ (p ^ k)) * w := by
            have h0 : L w = 0 := LinearMap.mem_ker.mp hw
            change (bluherRat p k x₀ - x₀ ^ (p ^ k)) * w ^ (p ^ k) - x₀ * w = 0 at h0
            rw [div_mul_eq_mul_div, eq_div_iff hcoeff]; linear_combination h0
          rw [hw_eq, hw₀_eq]; field_simp [hw₀_ne]⟩
        left_inv := fun a ↦ Subtype.ext (mul_div_cancel_right₀ (a : K) hw₀_ne)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (div_mul_cancel₀ w hw₀_ne) }
    rw [← Nat.card_congr heq, natCard_frobField hp hK]; exact Set.mem_singleton _
private lemma ker_bluherLinMap_of_unit_pow {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {u : Kˣ}
    (hu_pow : (u : K) ^ (p ^ k - 1) = x₀ - 1) :
    ((u : K) / x₀) ∈ LinearMap.ker (bluherLinMap hp hK k x₀) := by
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hu_pk : (u : K) ^ (p ^ k) = (x₀ - 1) * (u : K) := by
    rw [← Nat.sub_add_cancel hpos_pk, pow_succ, hu_pow]
  rw [LinearMap.mem_ker]
  change (bluherRat p k x₀ - x₀ ^ (p ^ k)) * ((u : K) / x₀) ^ (p ^ k) - x₀ * ((u : K) / x₀) = 0
  rw [bluherRat_sub_pow_eq p k hx₀1, div_pow, hu_pk]; field_simp [hx₀0, sub_ne_zero.mpr hx₀1]; ring
private lemma bluherLinMap_apply_unit_mul {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {u : Kˣ}
    (hu_pow : (u : K) ^ (p ^ k - 1) = x₀ - 1) (y : K) :
    bluherLinMap hp hK k x₀ (((u : K) / x₀) * y) = (u : K) * (y ^ (p ^ k) - y) := by
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hu_pk : (u : K) ^ (p ^ k) = (x₀ - 1) * (u : K) := by
    rw [← Nat.sub_add_cancel hpos_pk, pow_succ, hu_pow]
  change (bluherRat p k x₀ - x₀ ^ (p ^ k)) * (((u : K) / x₀) * y) ^ (p ^ k) -
    x₀ * (((u : K) / x₀) * y) = (u : K) * (y ^ (p ^ k) - y)
  rw [bluherRat_sub_pow_eq p k hx₀1, mul_pow, div_pow, hu_pk]
  field_simp [hx₀0, sub_ne_zero.mpr hx₀1]
private lemma unit_pow_of_mem_ker_bluherLinMap {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {w₀ : K} (hw₀_ne : w₀ ≠ 0)
    (hw₀_mem : w₀ ∈ LinearMap.ker (bluherLinMap hp hK k x₀)) :
    (Units.mk0 (x₀ * w₀) (mul_ne_zero hx₀0 hw₀_ne) : K) ^ (p ^ k - 1) = x₀ - 1 := by
  have h0 : bluherLinMap hp hK k x₀ w₀ = 0 := LinearMap.mem_ker.mp hw₀_mem
  change (bluherRat p k x₀ - x₀ ^ (p ^ k)) * w₀ ^ (p ^ k) - x₀ * w₀ = 0 at h0
  have hx1' : x₀ - 1 ≠ 0 := sub_ne_zero.mpr hx₀1; rw [bluherRat_sub_pow_eq p k hx₀1] at h0
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hu_mul : (x₀ * w₀) ^ (p ^ k - 1) * (x₀ * w₀) = (x₀ - 1) * (x₀ * w₀) := by
    rw [← pow_succ, Nat.sub_add_cancel hpos_pk, mul_pow]; field_simp [hx1'] at h0
    linear_combination h0
  exact mul_right_cancel₀ (mul_ne_zero hx₀0 hw₀_ne) hu_mul
private lemma natCard_bluherLinMap_fiber_of_mem {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) (x₀ : K) {z₁ : K} (hz₁ : bluherLinMap hp hK k x₀ z₁ = 1) :
    Nat.card {z : K // bluherLinMap hp hK k x₀ z = 1} =
      Nat.card (LinearMap.ker (bluherLinMap hp hK k x₀)) := by
  set L := bluherLinMap hp hK k x₀
  exact Nat.card_congr
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z - z₁, by rw [LinearMap.mem_ker, map_sub, hz, hz₁, sub_self]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w + z₁, by rw [map_add, LinearMap.mem_ker.mp hw, zero_add, hz₁]⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sub_add_cancel z z₁)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (add_sub_cancel_right w z₁) }
private lemma natCard_ker_bluherLinMap_eq_top_of_unit_pow {K : Type*} [Field K] [Finite K]
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {u : Kˣ}
    (hu_pow : (u : K) ^ (p ^ k - 1) = x₀ - 1) :
    Nat.card (LinearMap.ker (bluherLinMap hp hK k x₀)) = p ^ Nat.gcd m k := by
  set L := bluherLinMap hp hK k x₀
  have hd_pos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ p ^ Nat.gcd m k := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hker := natCard_ker_bluherLinMap hp hK k hx₀0 hx₀1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hker
  rcases hker with hker1 | hkerQ
  · exfalso; have _ : Finite (LinearMap.ker L) := Subtype.finite
    have hw₀_mem := ker_bluherLinMap_of_unit_pow hp hK k hx₀0 hx₀1 hu_pow
    have hw₀_ne : (u : K) / x₀ ≠ 0 := div_ne_zero u.ne_zero hx₀0
    have _ : Nontrivial (LinearMap.ker L) :=
      ⟨⟨0, Submodule.zero_mem _⟩, ⟨(u : K) / x₀, hw₀_mem⟩,
        fun h ↦ hw₀_ne (congrArg Subtype.val h).symm⟩
    have h1lt := Finite.one_lt_card (α := LinearMap.ker L); rw [hker1] at h1lt; omega
  · exact hkerQ

end Helpers

/-- **Bluher's root-count dichotomy**: for a finite field `K` of cardinality `p ^ m` (`p` prime,
`0 < m`, `0 < k`) and any nonzero `b : K`, the number of roots of `x ^ (p ^ k + 1) - b * x + b = 0`
in `K` lies in `{0, 1, 2, p ^ Nat.gcd m k + 1}`. -/
theorem bluherRootCount_mem_of_ne_zero {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    {b : K} (hb : b ≠ 0) :
    bluherRootCount K p k b ∈ ({0, 1, 2, p ^ Nat.gcd m k + 1} : Set ℕ) := by
  have _ := hk; have : CharP K p := charP_of_natCard_eq_prime_pow hp hm hK
  have : Fact p.Prime := ⟨hp⟩; let : Algebra (ZMod p) K := ZMod.algebra K p
  by_cases hroot : ∃ x₀ : K, x₀ ^ (p ^ k + 1) - b * x₀ + b = 0
  · obtain ⟨x₀, hx₀⟩ := hroot
    obtain ⟨hx₀0, hx₀1, rfl⟩ := (eq_zero_iff_bluherRat_eq p k hb x₀).mp hx₀
    rw [bluherRootCount_bluherRat_eq_one_add hp hK k hx₀1]; set L := bluherLinMap hp hK k x₀
    by_cases h1 : ∃ z₁ : K, L z₁ = 1
    · obtain ⟨z₁, hz₁⟩ := h1; rw [natCard_bluherLinMap_fiber_of_mem hp hK k x₀ hz₁]
      have hker := natCard_ker_bluherLinMap hp hK k hx₀0 hx₀1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hker ⊢
      rcases hker with hker1 | hkerQ
      · right; right; left; rw [hker1]
      · right; right; right; rw [hkerQ, add_comm]
    · have hempty : Nat.card {z : K // L z = 1} = 0 := by
        rw [Nat.card_eq_zero]; exact Or.inl ⟨fun ⟨z, hz⟩ ↦ h1 ⟨z, hz⟩⟩
      rw [hempty, add_zero]; simp
  · left; exact (bluherRootCount_eq_zero_iff K).mpr (not_exists.mp hroot)

/-! ### 4. Double-Counting Equations and Relative Trace/Norm Bridges -/

section CountingHelpers

private lemma natCard_subtype_ne_zero (K : Type*) [Field K] [Finite K] :
    Nat.card {b : K // b ≠ 0} = Nat.card K - 1 := by
  classical
  let _ := Fintype.ofFinite K; have hK_pos : 0 < Fintype.card K := Fintype.card_pos
  have heq : {b : K // b ≠ 0} ⊕ Unit ≃ K :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
      invFun := fun x ↦ if hx : x = 0 then Sum.inr () else Sum.inl ⟨x, hx⟩
      left_inv := fun s ↦ by
        rcases s with b | ⟨⟩
        · dsimp; rw [dite_eq_right]
        · dsimp; rw [dite_eq_left]; rfl
      right_inv := fun x ↦ by dsimp; split_ifs with hx <;> simp [hx] }
  have hcard := Fintype.card_congr heq
  rw [Fintype.card_sum, Fintype.card_unique (α := Unit)] at hcard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega
private lemma natCard_subtype_ne_zero_ne_one (K : Type*) [Field K] [Finite K] :
    Nat.card {x : K // x ≠ 0 ∧ x ≠ 1} = Nat.card K - 2 := by
  classical
  let _ := Fintype.ofFinite K; have hK_two : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have heq : {x : K // x ≠ 0 ∧ x ≠ 1} ⊕ Unit ≃ {b : K // b ≠ 0} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.val, x.property.1⟩) (fun _ ↦ ⟨1, one_ne_zero⟩)
      invFun := fun b ↦ if hb1 : b.val = 1 then Sum.inr () else Sum.inl ⟨b.val, b.property, hb1⟩
      left_inv := fun s ↦ by
        rcases s with x | ⟨⟩
        · dsimp; rw [dite_eq_right]; exact x.property.2
        · dsimp; rw [dite_eq_left]; rfl
      right_inv := fun b ↦ by dsimp; split_ifs with hb1 <;> ext <;> simp [hb1] }
  have hcard := Fintype.card_congr heq
  rw [Fintype.card_sum, Fintype.card_unique (α := Unit),
    ← Nat.card_eq_fintype_card (α := {b : K // b ≠ 0}), natCard_subtype_ne_zero] at hcard
  rw [Nat.card_eq_fintype_card]; omega
private lemma bluherParameterCount_linear_system {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m) :
    let Q := p ^ Nat.gcd m k
    bluherParameterCount K p k 0 + bluherParameterCount K p k 1 +
        bluherParameterCount K p k 2 + bluherParameterCount K p k (Q + 1) = Nat.card K - 1 ∧
      bluherParameterCount K p k 1 + 2 * bluherParameterCount K p k 2 +
        (Q + 1) * bluherParameterCount K p k (Q + 1) = Nat.card K - 2 := by
  classical
  let _ := Fintype.ofFinite K; set Q := p ^ Nat.gcd m k
  have hd_pos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  set B := {b : K // b ≠ 0}; set S := {x : K // x ≠ 0 ∧ x ≠ 1}
  let f : B → ℕ := fun b ↦ bluherRootCount K p k b.val
  have hf_mem : ∀ b : B, f b ∈ ({0, 1, 2, Q + 1} : Set ℕ) :=
    fun b ↦ bluherRootCount_mem_of_ne_zero hp hm hk hK b.property
  have hN_eq (i : ℕ) :
      Finset.card (Finset.univ.filter fun b : B ↦ f b = i) = bluherParameterCount K p k i := by
    rw [bluherParameterCount_def, Nat.card_eq_fintype_card, ← Fintype.card_subtype]; symm
    let e : {b : K // b ≠ 0 ∧ bluherRootCount K p k b = i} ≃ {b : B // f b = i} :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩, invFun :=
          fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr e
  have hpart : (Finset.univ : Finset B) =
      (Finset.univ.filter fun b : B ↦ f b = 0) ∪ ((Finset.univ.filter fun b : B ↦ f b = 1) ∪
      ((Finset.univ.filter fun b : B ↦ f b = 2) ∪
       (Finset.univ.filter fun b : B ↦ f b = Q + 1))) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    have hm' := hf_mem b; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'; exact hm'
  have hdisj2 : Disjoint (Finset.univ.filter fun b : B ↦ f b = 2)
      (Finset.univ.filter fun b : B ↦ f b = Q + 1) := by
    rw [Finset.disjoint_filter]; intro _ _ h2 hQ; omega
  have hdisj1 : Disjoint (Finset.univ.filter fun b : B ↦ f b = 1)
      ((Finset.univ.filter fun b : B ↦ f b = 2) ∪
       (Finset.univ.filter fun b : B ↦ f b = Q + 1)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_filter] <;> intro _ _ h1 h2 <;> omega
  have hdisj0 : Disjoint (Finset.univ.filter fun b : B ↦ f b = 0)
      ((Finset.univ.filter fun b : B ↦ f b = 1) ∪
      ((Finset.univ.filter fun b : B ↦ f b = 2) ∪
       (Finset.univ.filter fun b : B ↦ f b = Q + 1))) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_filter] <;> intro _ _ h0 h1 <;> omega
  refine ⟨?_, ?_⟩
  · have hcardB : Finset.card (Finset.univ : Finset B) = Nat.card K - 1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_subtype_ne_zero]
    rw [← hcardB, hpart, Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2, hN_eq 0, hN_eq 1, hN_eq 2, hN_eq (Q + 1)]; ring
  · let φ : S → B := fun x ↦ ⟨bluherRat p k x.val, bluherRat_ne_zero p k x.property.1 x.property.2⟩
    have hcardS : Nat.card S = ∑ b : B, f b := by
      rw [Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm, Nat.card_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [f]; rw [bluherRootCount_eq_natCard_fiber p k b.property]
      exact Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩,
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [natCard_subtype_ne_zero_ne_one] at hcardS
    rw [hcardS, hpart, Finset.sum_union hdisj0, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hsum_const (i : ℕ) :
        (∑ b ∈ Finset.univ.filter (fun b : B ↦ f b = i), f b) =
          i * bluherParameterCount K p k i := by
      rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2),
        Finset.sum_const, smul_eq_mul, hN_eq i, mul_comm]
    rw [hsum_const 0, hsum_const 1, hsum_const 2, hsum_const (Q + 1)]; ring
private lemma trace_pow_prime_pow_sub_eq_zero {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] (y : K) :
    Algebra.trace (frobField K p (Nat.gcd m k)) K (y ^ (p ^ k) - y) = 0 := by
  set d := Nat.gcd m k; set F := frobField K p d; set r := k / d
  have hdr : d * r = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  let seq : ℕ → K := fun j ↦ y ^ ((p ^ d) ^ j)
  have hstep : ∀ j : ℕ, seq (j + 1) - seq j = (seq j) ^ Nat.card F - seq j := by
    intro j; have hcardF : Nat.card F = p ^ d := natCard_frobField hp hK
    dsimp only [seq]; rw [hcardF, pow_succ, pow_mul, ← pow_mul, mul_comm]
  have htel : y ^ (p ^ k) - y = ∑ j ∈ Finset.range r, ((seq j) ^ Nat.card F - seq j) := by
    simp_rw [← hstep]; rw [Finset.sum_range_sub seq r]
    dsimp only [seq]; rw [pow_zero, pow_one, ← pow_mul, hdr]
  rw [htel, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub
    (K := F) (L := K) ((seq j) ^ Nat.card F - seq j)).mpr ⟨seq j, rfl⟩
private lemma trace_pow_prime_pow_eq {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] (k : ℕ) (y : K) :
    Algebra.trace (frobField K p (Nat.gcd m k)) K (y ^ (p ^ k)) =
      Algebra.trace (frobField K p (Nat.gcd m k)) K y := by
  have h0 := trace_pow_prime_pow_sub_eq_zero hp hK y (k := k)
  rw [map_sub, sub_eq_zero] at h0; exact h0
private noncomputable def frobSubLinearMapK {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (k : ℕ) : K →ₗ[frobField K p (Nat.gcd m k)] K where
  toFun y := y ^ (p ^ k) - y
  map_add' y₁ y₂ := by rw [add_pow_prime_pow p k]; ring
  map_smul' c y := by
    change ((c : K) * y) ^ (p ^ k) - (c : K) * y = (c : K) * (y ^ (p ^ k) - y)
    have hc : (c : K) ^ (p ^ k) = (c : K) :=
      (mem_frobField_iff_pow_prime_pow hp hK (c : K)).mp c.property
    rw [mul_pow, hc]; ring
private lemma range_frobSubLinearMapK_eq_ker_trace {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (_hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) :
    LinearMap.range (frobSubLinearMapK hp hK k) =
      LinearMap.ker (Algebra.trace (frobField K p (Nat.gcd m k)) K) := by
  set F := frobField K p (Nat.gcd m k); set T := frobSubLinearMapK hp hK k
  have hker : LinearMap.ker T = LinearMap.range (Algebra.linearMap F K) := by
    ext y; rw [LinearMap.mem_ker, LinearMap.mem_range]
    change y ^ (p ^ k) - y = 0 ↔ ∃ c : F, (c : K) = y
    rw [sub_eq_zero, ← mem_frobField_iff_pow_prime_pow hp hK]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨c, hc⟩ ↦ hc ▸ c.property⟩
  have hker_rank : Module.finrank F (LinearMap.ker T) = 1 := by
    rw [hker, LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap F K)),
      Module.finrank_self]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact trace_pow_prime_pow_sub_eq_zero hp hK y
  · have hrank := LinearMap.finrank_range_add_finrank_ker T
    have htr_ker := FiniteField.finrank_ker_trace (K := F) (L := K)
    have hpos : 0 < Module.finrank F K := Module.finrank_pos
    dsimp only [F, T] at hrank htr_ker hker_rank hpos ⊢; omega
private lemma trace_eq_zero_iff_exists_pow_prime_pow_sub {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) (x : K) :
    Algebra.trace (frobField K p (Nat.gcd m k)) K x = 0 ↔ ∃ y : K, y ^ (p ^ k) - y = x := by
  rw [← LinearMap.mem_ker, ← range_frobSubLinearMapK_eq_ker_trace hp hm hK k, LinearMap.mem_range]
  rfl
private lemma natCard_pow_prime_pow_sub_fiber {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) {x : K}
    (hx : Algebra.trace (frobField K p (Nat.gcd m k)) K x = 0) :
    Nat.card {y : K // y ^ (p ^ k) - y = x} = p ^ Nat.gcd m k := by
  set F := frobField K p (Nat.gcd m k)
  obtain ⟨y₀, hy₀⟩ := (trace_eq_zero_iff_exists_pow_prime_pow_sub hp hm hK k x).mp hx
  have heq : {y : K // y ^ (p ^ k) - y = x} ≃ F :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y - y₀, by
        rw [mem_frobField_iff_pow_prime_pow hp hK, sub_pow_prime_pow p k]
        linear_combination hy - hy₀⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨(c : K) + y₀, by
        have hc' : (c : K) ^ (p ^ k) = (c : K) :=
          (mem_frobField_iff_pow_prime_pow hp hK (c : K)).mp hc
        rw [add_pow_prime_pow p k, hc']; linear_combination hy₀⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (sub_add_cancel y y₀)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (add_sub_cancel_right (c : K) y₀) }
  rw [Nat.card_congr heq, natCard_frobField hp hK]
private lemma exists_units_pow_sub_one_iff_norm_eq_one {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K]
    (k : ℕ) (w : Kˣ) :
    (∃ u : Kˣ, u ^ (p ^ k - 1) = w) ↔
      Algebra.norm (frobField K p (Nat.gcd m k)) (w : K) = 1 := by
  classical
  let _ := Fintype.ofFinite K
  set d := Nat.gcd m k; have hcardF : Nat.card (frobField K p d) = p ^ d := natCard_frobField hp hK
  rw [FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one
      (K := frobField K p d) (L := K), hcardF]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, ht⟩ : p ^ d - 1 ∣ p ^ k - 1 := by
      rw [← gcd_pow_sub_one hp.one_lt hm]; exact Nat.gcd_dvd_left _ _
    refine ⟨u ^ t, ?_⟩
    have hu' : (u : K) ^ (p ^ k - 1) = (w : K) := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ht, hu']
  · rintro ⟨u, hu⟩
    have hbez : ((p ^ d - 1 : ℕ) : ℤ) =
        (p ^ k - 1 : ℕ) * Nat.gcdA (p ^ k - 1) (p ^ m - 1) +
        (p ^ m - 1 : ℕ) * Nat.gcdB (p ^ k - 1) (p ^ m - 1) := by
      rw [← gcd_pow_sub_one hp.one_lt hm, Nat.gcd_eq_gcd_ab]
    have hum : u ^ (p ^ m - 1) = 1 := by
      have hcardKu : Fintype.card Kˣ = p ^ m - 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_units, hK]
      rw [← hcardKu]; exact pow_card_eq_one (x := u)
    refine ⟨u ^ Nat.gcdA (p ^ k - 1) (p ^ m - 1), ?_⟩
    apply Units.ext; have hu' : u ^ (p ^ d - 1) = w := Units.ext hu
    rw [← hu', ← zpow_natCast u (p ^ d - 1), hbez, zpow_add, zpow_mul, zpow_mul,
      zpow_natCast, zpow_natCast, hum, one_zpow, mul_one, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
private lemma natCard_units_pow_sub_one_fiber {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K]
    (k : ℕ) {w : Kˣ}
    (hw : Algebra.norm (frobField K p (Nat.gcd m k)) (w : K) = 1) :
    Nat.card {u : Kˣ // u ^ (p ^ k - 1) = w} = p ^ Nat.gcd m k - 1 := by
  set F := frobField K p (Nat.gcd m k)
  obtain ⟨u₀, hu₀⟩ := (exists_units_pow_sub_one_iff_norm_eq_one hp hm hK k w).mpr hw
  have heq : {u : Kˣ // u ^ (p ^ k - 1) = w} ≃ (frobField K p (Nat.gcd m k))ˣ :=
    { toFun := fun ⟨u, hu⟩ ↦
        have hmem : ((u * u₀⁻¹ : Kˣ) : K) ∈ F := by
          rw [mem_frobField_iff_pow_prime_pow hp hK]
          have h1 : (u * u₀⁻¹) ^ (p ^ k - 1) = 1 := by
            rw [mul_pow, hu, inv_pow, hu₀, mul_inv_cancel]
          have h1' : ((u * u₀⁻¹ : Kˣ) : K) ^ (p ^ k - 1) = 1 := congrArg Units.val h1
          have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
          calc ((u * u₀⁻¹ : Kˣ) : K) ^ (p ^ k)
              = ((u * u₀⁻¹ : Kˣ) : K) ^ (p ^ k - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
            _ = ((u * u₀⁻¹ : Kˣ) : K) ^ (p ^ k - 1) * ((u * u₀⁻¹ : Kˣ) : K) := pow_succ _ _
            _ = ((u * u₀⁻¹ : Kˣ) : K) := by rw [h1', one_mul]
        Units.mk0 ⟨((u * u₀⁻¹ : Kˣ) : K), hmem⟩
          (fun h ↦ (u * u₀⁻¹).ne_zero (congrArg Subtype.val h))
      invFun := fun c ↦
        let cK : Kˣ := Units.mk0 ((c : F) : K) (fun h ↦ c.ne_zero (Subtype.ext h))
        ⟨cK * u₀, by
          have hc : ((c : F) : K) ^ (p ^ k) = ((c : F) : K) :=
            (mem_frobField_iff_pow_prime_pow hp hK ((c : F) : K)).mp (c : F).property
          have hc1 : cK ^ (p ^ k - 1) = 1 := by
            apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
            apply mul_right_cancel₀ cK.ne_zero
            have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
            change ((c : F) : K) ^ (p ^ k - 1) * ((c : F) : K) = 1 * ((c : F) : K)
            rw [← pow_succ, Nat.sub_add_cancel hpos, hc, one_mul]
          rw [mul_pow, hc1, one_mul, hu₀]⟩
      left_inv := fun ⟨u, _⟩ ↦ by ext; simp
      right_inv := fun c ↦ by ext; simp }
  rw [Nat.card_congr heq, Nat.card_units, natCard_frobField hp hK]

/-! ### 5. Exact Enumeration of $N_{Q+1}$ and $N_1$ -/

private lemma bluherRootCount_bluherRat_eq_top_iff {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) :
    bluherRootCount K p k (bluherRat p k x₀) = p ^ Nat.gcd m k + 1 ↔
      ∃ u : Kˣ, (u : K) ^ (p ^ k - 1) = x₀ - 1 ∧
        Algebra.trace (frobField K p (Nat.gcd m k)) K (u : K)⁻¹ = 0 := by
  set Q := p ^ Nat.gcd m k; set L := bluherLinMap hp hK k x₀
  have hd_pos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  rw [bluherRootCount_bluherRat_eq_one_add hp hK k hx₀1]
  constructor
  · intro hcount
    have hfib_card : Nat.card {z : K // L z = 1} = Q := by dsimp only [L] at hcount ⊢; omega
    have _ : Finite {z : K // L z = 1} := Subtype.finite
    obtain ⟨⟨z₁, hz₁⟩, _⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card {z : K // L z = 1})
    rw [natCard_bluherLinMap_fiber_of_mem hp hK k x₀ hz₁] at hfib_card
    have hne_bot : LinearMap.ker L ≠ ⊥ := by
      intro hbot; rw [hbot, Nat.card_unique] at hfib_card; omega
    rw [Submodule.ne_bot_iff] at hne_bot
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hne_bot
    set u := Units.mk0 (x₀ * w₀) (mul_ne_zero hx₀0 hw₀_ne)
    refine ⟨u, unit_pow_of_mem_ker_bluherLinMap hp hK k hx₀0 hx₀1 hw₀_ne hw₀_mem, ?_⟩
    rw [trace_eq_zero_iff_exists_pow_prime_pow_sub hp hm hK k]
    refine ⟨z₁ / w₀, ?_⟩
    have h1' : (bluherRat p k x₀ - x₀ ^ (p ^ k)) * z₁ ^ (p ^ k) - x₀ * z₁ = 1 := hz₁
    have h0 : (bluherRat p k x₀ - x₀ ^ (p ^ k)) * w₀ ^ (p ^ k) - x₀ * w₀ = 0 :=
      LinearMap.mem_ker.mp hw₀_mem
    have hw_pk : w₀ ^ (p ^ k) ≠ 0 := pow_ne_zero _ hw₀_ne
    change (z₁ / w₀) ^ (p ^ k) - z₁ / w₀ = (x₀ * w₀)⁻¹
    rw [div_pow, div_sub_div _ _ hw_pk hw₀_ne, inv_eq_one_div,
      div_eq_div_iff (mul_ne_zero hw_pk hw₀_ne) (mul_ne_zero hx₀0 hw₀_ne)]
    linear_combination w₀ * w₀ ^ (p ^ k) * h1' - w₀ * z₁ ^ (p ^ k) * h0
  · rintro ⟨u, hu_pow, htr⟩
    obtain ⟨y, hy⟩ := (trace_eq_zero_iff_exists_pow_prime_pow_sub hp hm hK k (u : K)⁻¹).mp htr
    have hz₁ : L (((u : K) / x₀) * y) = 1 := by
      rw [bluherLinMap_apply_unit_mul hp hK k hx₀0 hx₀1 hu_pow y, hy, mul_inv_cancel₀ u.ne_zero]
    rw [natCard_bluherLinMap_fiber_of_mem hp hK k x₀ hz₁,
      natCard_ker_bluherLinMap_eq_top_of_unit_pow hp hm hK k hx₀0 hx₀1 hu_pow]; omega
private lemma bluherRootCount_bluherRat_eq_one_iff {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) {x₀ : K} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) :
    bluherRootCount K p k (bluherRat p k x₀) = 1 ↔
      ∃ u : Kˣ, (u : K) ^ (p ^ k - 1) = x₀ - 1 ∧
        Algebra.trace (frobField K p (Nat.gcd m k)) K (u : K)⁻¹ ≠ 0 := by
  set Q := p ^ Nat.gcd m k; set L := bluherLinMap hp hK k x₀
  have hd_pos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  rw [bluherRootCount_bluherRat_eq_one_add hp hK k hx₀1]
  constructor
  · intro hcount
    have hempty : ¬ ∃ z₁ : K, L z₁ = 1 := by
      rintro ⟨z₁, hz₁⟩; have _ : Finite {z : K // L z = 1} := Subtype.finite
      have hpos : 0 < Nat.card {z : K // L z = 1} :=
        Nat.card_pos_iff.mpr ⟨⟨z₁, hz₁⟩, inferInstance⟩
      dsimp only [L] at hcount hpos; omega
    have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      exact hempty ((Finite.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hbot)) 1)
    rw [Submodule.ne_bot_iff] at hker_ne_bot
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hker_ne_bot
    set u := Units.mk0 (x₀ * w₀) (mul_ne_zero hx₀0 hw₀_ne)
    have hu_pow := unit_pow_of_mem_ker_bluherLinMap hp hK k hx₀0 hx₀1 hw₀_ne hw₀_mem
    refine ⟨u, hu_pow, fun htr ↦ ?_⟩
    have htop := (bluherRootCount_bluherRat_eq_top_iff hp hm hK k hx₀0 hx₀1).mpr ⟨u, hu_pow, htr⟩
    rw [bluherRootCount_bluherRat_eq_one_add hp hK k hx₀1] at htop; omega
  · rintro ⟨u, hu_pow, htr⟩
    have hno1 : ¬ ∃ z₁ : K, L z₁ = 1 := by
      rintro ⟨z₁, hz₁⟩
      have htop : bluherRootCount K p k (bluherRat p k x₀) = Q + 1 := by
        rw [bluherRootCount_bluherRat_eq_one_add hp hK k hx₀1,
          natCard_bluherLinMap_fiber_of_mem hp hK k x₀ hz₁,
          natCard_ker_bluherLinMap_eq_top_of_unit_pow hp hm hK k hx₀0 hx₀1 hu_pow, add_comm]
      obtain ⟨u', hu'_pow, htr'⟩ :=
        (bluherRootCount_bluherRat_eq_top_iff hp hm hK k hx₀0 hx₀1).mp htop
      have hunit_eq : u' ^ (p ^ k - 1) = u ^ (p ^ k - 1) := by
        apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu'_pow, hu_pow]
      obtain ⟨c, hc_ne, hu'_eq⟩ :=
        (units_pow_sub_one_eq_iff_exists_frobField hp hK k u u').mp hunit_eq
      rw [hu'_eq, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left htr] at htr'
      exact inv_ne_zero hc_ne htr'
    have h0 : Nat.card {z : K // L z = 1} = 0 := by
      rw [Nat.card_eq_zero]; exact Or.inl ⟨fun ⟨z, hz⟩ ↦ hno1 ⟨z, hz⟩⟩
    rw [h0, add_zero]
private lemma bluherUnitLift_fiber_card {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K]
    (k : ℕ) {P : Kˣ → Prop}
    (hP_inv : ∀ (u₀ u : Kˣ), u ^ (p ^ k - 1) = u₀ ^ (p ^ k - 1) → (P u ↔ P u₀))
    {x₁ : K} (hx₁0 : x₁ ≠ 0) (hx₁1 : x₁ ≠ 1)
    (h_ex : ∃ u₀ : Kˣ, (u₀ : K) ^ (p ^ k - 1) = x₁ - 1 ∧ P u₀) :
    Nat.card {u : {u : Kˣ // (u : K) ^ (p ^ k - 1) ≠ -1 ∧ P u} //
      1 + (u.val : K) ^ (p ^ k - 1) = x₁} = p ^ Nat.gcd m k - 1 := by
  obtain ⟨u₀, hu₀_pow, hP₀⟩ := h_ex
  set w := Units.mk0 (x₁ - 1) (sub_ne_zero.mpr hx₁1)
  have hu₀_w : u₀ ^ (p ^ k - 1) = w := Units.ext hu₀_pow
  have hnorm : Algebra.norm (frobField K p (Nat.gcd m k)) (w : K) = 1 :=
    (exists_units_pow_sub_one_iff_norm_eq_one hp hm hK k w).mp ⟨u₀, hu₀_w⟩
  have heq : {u : {u : Kˣ // (u : K) ^ (p ^ k - 1) ≠ -1 ∧ P u} //
      1 + (u.val : K) ^ (p ^ k - 1) = x₁} ≃ {u : Kˣ // u ^ (p ^ k - 1) = w} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u.val, Units.ext (by
        change (u.val : K) ^ (p ^ k - 1) = x₁ - 1; linear_combination hu)⟩
      invFun := fun ⟨u, hu⟩ ↦
        have hu_pow : (u : K) ^ (p ^ k - 1) = x₁ - 1 := congrArg Units.val hu
        have hu_ne : (u : K) ^ (p ^ k - 1) ≠ -1 := by
          rw [hu_pow]; intro hneg; apply hx₁0; linear_combination hneg
        have hPu : P u := (hP_inv u₀ u (hu.trans hu₀_w.symm)).mpr hP₀
        ⟨⟨u, hu_ne, hPu⟩, by change 1 + (u : K) ^ (p ^ k - 1) = x₁; linear_combination hu_pow⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]; exact natCard_units_pow_sub_one_fiber hp hm hK k hnorm
private lemma bluherParameterCount_top_relation {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] :
    let Q := p ^ Nat.gcd m k
    let F := frobField K p (Nat.gcd m k)
    Nat.card {v : K // v ∉ F ∧ v ^ (p ^ (2 * k)) ≠ v} =
      Q * (Q ^ 2 - 1) * bluherParameterCount K p k (Q + 1) := by
  set d := Nat.gcd m k; set Q := p ^ d; set F := frobField K p d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  set V := {v : K // v ∉ F ∧ v ^ (p ^ (2 * k)) ≠ v}
  set U := {u : Kˣ // (u : K) ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K (u : K)⁻¹ = 0}
  set X := {x : K // x ≠ 0 ∧ x ≠ 1 ∧ bluherRootCount K p k (bluherRat p k x) = Q + 1}
  set B := {b : K // b ≠ 0 ∧ bluherRootCount K p k b = Q + 1}
  have hv_sub_ne : ∀ v : V, v.val ^ (p ^ k) - v.val ≠ 0 := by
    intro v h0; apply v.property.1; rw [mem_frobField_iff_pow_prime_pow hp hK]; exact
        sub_eq_zero.mp h0
  have hv_pow_ne : ∀ v : V, ((v.val ^ (p ^ k) - v.val)⁻¹) ^ (p ^ k - 1) ≠ -1 := by
    intro v hneg; have hsub_ne : v.val ^ (p ^ k) - v.val ≠ 0 := hv_sub_ne v
    have h1 : (v.val ^ (p ^ k) - v.val) ^ (p ^ k) + (v.val ^ (p ^ k) - v.val) = 0 := by
      have hmul := congrArg (fun z : K ↦ z * (v.val ^ (p ^ k) - v.val) ^ (p ^ k)) hneg
      have hpow_split : (v.val ^ (p ^ k) - v.val) ^ (p ^ k) =
          (v.val ^ (p ^ k) - v.val) ^ (p ^ k - 1) * (v.val ^ (p ^ k) - v.val) := by
        nth_rw 2 [← Nat.sub_add_cancel hpos_pk]; exact pow_succ _ _
      rw [inv_pow, hpow_split, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsub_ne), one_mul]
        at hmul
      rw [← hpow_split] at hmul; linear_combination hmul
    rw [sub_pow_prime_pow p k, ← pow_mul, ← pow_add, ← two_mul] at h1
    apply v.property.2; linear_combination h1
  let f₁ : V → U := fun v ↦
    ⟨Units.mk0 (v.val ^ (p ^ k) - v.val)⁻¹ (inv_ne_zero (hv_sub_ne v)), hv_pow_ne v, by
      have hinv : ((Units.mk0 (v.val ^ (p ^ k) - v.val)⁻¹ (inv_ne_zero (hv_sub_ne v)) : Kˣ) : K)⁻¹ =
          v.val ^ (p ^ k) - v.val := inv_inv _
      rw [hinv]; exact trace_pow_prime_pow_sub_eq_zero hp hK v.val⟩
  have hf₁_card : ∀ u : U, Nat.card {v : V // f₁ v = u} = Q := by
    intro u
    have heq : {v : V // f₁ v = u} ≃ {v : K // v ^ (p ^ k) - v = (u.val : K)⁻¹} :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v.val, by
          have hv' : (v.val ^ (p ^ k) - v.val)⁻¹ = (u.val : K) :=
              congrArg (fun w : U ↦ (w.val : K)) hv
          rw [← hv', inv_inv]⟩
        invFun := fun ⟨v, hv⟩ ↦
          have hv_not_F : v ∉ F := by
            intro hvF; rw [mem_frobField_iff_pow_prime_pow hp hK] at hvF
            rw [hvF, sub_self] at hv; exact inv_ne_zero u.val.ne_zero hv.symm
          have hv_2k : v ^ (p ^ (2 * k)) ≠ v := by
            intro hv2k; apply u.property.1; set w : K := (u.val : K); have hwK : w ≠ 0 :=
                u.val.ne_zero
            have hadd : (w⁻¹) ^ (p ^ k) + w⁻¹ = 0 := by
              rw [← hv, sub_pow_prime_pow p k, ← pow_mul, ← pow_add, ← two_mul]
              linear_combination hv2k
            have hmul2 : ((w⁻¹) ^ (p ^ k) + w⁻¹) * w ^ (p ^ k) = 0 := by rw [hadd, zero_mul]
            rw [add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hwK)] at hmul2
            have hmul3 : 1 + w⁻¹ * w ^ (p ^ k) = 0 := hmul2
            rw [← Nat.sub_add_cancel hpos_pk, pow_succ, mul_comm (w ^ (p ^ k - 1)) w, ← mul_assoc,
              inv_mul_cancel₀ hwK, one_mul] at hmul3
            exact eq_neg_of_add_eq_zero_right hmul3
          ⟨⟨v, hv_not_F, hv_2k⟩, Subtype.ext (Units.ext (by
            change (v ^ (p ^ k) - v)⁻¹ = (u.val : K); rw [hv, inv_inv]))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq]; exact natCard_pow_prime_pow_sub_fiber hp hm hK k u.property.2
  have hu_x_ne0 : ∀ u : U, 1 + (u.val : K) ^ (p ^ k - 1) ≠ 0 :=
    fun u h0 ↦ u.property.1 (eq_neg_of_add_eq_zero_right h0)
  have hu_x_ne1 : ∀ u : U, 1 + (u.val : K) ^ (p ^ k - 1) ≠ 1 :=
    fun u h1 ↦ pow_ne_zero (p ^ k - 1) u.val.ne_zero (by simp at h1)
  let f₂ : U → X := fun u ↦
    ⟨1 + (u.val : K) ^ (p ^ k - 1), hu_x_ne0 u, hu_x_ne1 u,
      (bluherRootCount_bluherRat_eq_top_iff hp hm hK k (hu_x_ne0 u) (hu_x_ne1 u)).mpr
        ⟨u.val, by simp, u.property.2⟩⟩
  have hf₂_card : ∀ x : X, Nat.card {u : U // f₂ u = x} = Q - 1 := by
    intro x
    have heq : {u : U // f₂ u = x} ≃ {u : U // 1 + (u.val : K) ^ (p ^ k - 1) = x.val} :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩,
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq]
    exact bluherUnitLift_fiber_card hp hm hK k
      (fun u₀ u heq' ↦ by
        obtain ⟨c, hc_ne, hu_eq⟩ := (units_pow_sub_one_eq_iff_exists_frobField hp hK k u₀ u).mp heq'
        rw [hu_eq, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero hc_ne)])
      x.property.1 x.property.2.1
          ((bluherRootCount_bluherRat_eq_top_iff hp hm hK k x.property.1 x.property.2.1).mp
              x.property.2.2)
  let f₃ : X → B :=
      fun x ↦ ⟨bluherRat p k x.val, bluherRat_ne_zero p k x.property.1 x.property.2.1,
          x.property.2.2⟩
  have hf₃_card : ∀ b : B, Nat.card {x : X // f₃ x = b} = Q + 1 := by
    intro b
    have heq : {x : X // f₃ x = b} ≃ {x : {x : K // x ≠ 0 ∧
        x ≠ 1} // bluherRat p k x.val = b.val} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val, x.property.1, x.property.2.1⟩, congrArg Subtype.val hx⟩,
        invFun := fun x ↦
          ⟨⟨x.val.val, x.val.property.1, x.val.property.2, x.property.symm ▸ b.property.2⟩,
              Subtype.ext x.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, ← bluherRootCount_eq_natCard_fiber p k b.property.1]; exact b.property.2
  have h1 := natCard_eq_mul_of_fiber_card f₁ Q hf₁_card
  have h2 := natCard_eq_mul_of_fiber_card f₂ (Q - 1) hf₂_card
  have h3 := natCard_eq_mul_of_fiber_card f₃ (Q + 1) hf₃_card
  have hB : Nat.card B = bluherParameterCount K p k (Q + 1) := rfl
  dsimp only; rw [h1, h2, h3, hB]
  have hsq : (Q - 1) * (Q + 1) = Q ^ 2 - 1 := by
    zify [show 1 ≤ Q by omega, show 1 ≤ Q ^ 2 by nlinarith]; ring
  calc Q * ((Q - 1) * ((Q + 1) * bluherParameterCount K p k (Q + 1)))
      = Q * ((Q - 1) * (Q + 1)) * bluherParameterCount K p k (Q + 1) := by ring
    _ = Q * (Q ^ 2 - 1) * bluherParameterCount K p k (Q + 1) := by rw [hsq]
private lemma bluherParameterCount_top_of_even {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [CharP K p]
    (heven : Even (m / Nat.gcd m k)) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - Q) / (Q ^ 2 - 1) := by
  classical
  let _ := Fintype.ofFinite K; have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d; set F := frobField K p d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hdm : d * h = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hQh : Q ^ h = p ^ m := by rw [← pow_mul, hdm]
  have hcop : Nat.Coprime h (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hgcd2 : Nat.gcd m (2 * k) = 2 * d := by
    have hk_d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
    have hk_eq : 2 * k = d * (2 * (k / d)) := by
      calc 2 * k = 2 * (d * (k / d)) := by rw [hk_d]
        _ = d * (2 * (k / d)) := by ring
    rw [← hdm, hk_eq, Nat.gcd_mul_left, mul_comm 2 (k / d),
      hcop.symm.gcd_mul_left_cancel_right 2,
      Nat.gcd_eq_right (even_iff_two_dvd.mp heven), mul_comm]
  have h2d_dvd : 2 * d ∣ m := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp heven
    rw [← hdm, ht, ← mul_assoc, mul_comm d 2]; exact dvd_mul_right _ _
  set F₂ := frobField K p (2 * d)
  have hsub_le : F ≤ F₂ := by
    intro v hv; rw [mem_frobField_iff_pow_gcd p (2 * d)]
    have hv' : v ^ (p ^ d) = v := (mem_frobField_iff_pow_gcd p d v).mp hv
    calc v ^ (p ^ (2 * d)) = v ^ ((p ^ d) ^ 2) := by rw [mul_comm 2 d, pow_mul]
      _ = v ^ (p ^ d * p ^ d) := by rw [sq]
      _ = (v ^ (p ^ d)) ^ (p ^ d) := pow_mul v (p ^ d) (p ^ d)
      _ = v := by rw [hv', hv']
  have hV_eq : {v : K // v ∉ F ∧ v ^ (p ^ (2 * k)) ≠ v} = {v : K // v ∉ F₂} := by
    refine congrArg Subtype (funext fun v ↦ propext ?_)
    have hv2k : v ^ (p ^ (2 * k)) = v ↔ v ∈ F₂ := by
      have h0 := mem_frobField_iff_pow_prime_pow hp hK v (k := 2 * k); exact (hgcd2 ▸ h0).symm
    exact ⟨fun h hvF₂ ↦ h.2 (hv2k.mpr hvF₂),
      fun h ↦ ⟨fun hvF ↦ h (hsub_le hvF), fun heq ↦ h (hv2k.mp heq)⟩⟩
  have hcardV : Nat.card {v : K // v ∉ F ∧ v ^ (p ^ (2 * k)) ≠ v} = Q ^ h - Q ^ 2 := by
    rw [hV_eq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have hcardF₂ : Fintype.card F₂ = Q ^ 2 := by
      rw [← Nat.card_eq_fintype_card, natCard_frobField_of_dvd hp hK h2d_dvd, mul_comm 2 d, pow_mul]
    rw [hcardF₂, ← Nat.card_eq_fintype_card, hK, ← hQh]
  have hrel := bluherParameterCount_top_relation hp hm hK (k := k)
  dsimp only at hrel ⊢; rw [hcardV] at hrel
  have hh2 : 2 ≤ h := by
    obtain ⟨t, ht⟩ := heven
    have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hd_pos; omega
  have hQh_eq : Q ^ h - Q ^ 2 = Q * (Q ^ (h - 1) - Q) := by
    have : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this, sq, ← Nat.mul_sub_left_distrib]
  rw [hQh_eq, mul_assoc] at hrel
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) hrel
  have h4_le_Q2 : 4 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ2 2; have hpos_sq : 0 < Q ^ 2 - 1 := by omega
  rw [hcancel, Nat.mul_div_cancel_left _ hpos_sq]
private lemma bluherParameterCount_top_of_odd {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [CharP K p]
    (hodd : Odd (m / Nat.gcd m k)) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) := by
  classical
  let _ := Fintype.ofFinite K; have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d; set F := frobField K p d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hdm : d * h = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hQh : Q ^ h = p ^ m := by rw [← pow_mul, hdm]
  have hcop : Nat.Coprime h (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop2 : Nat.Coprime h 2 := Nat.odd_iff.mp hodd |> fun hmod ↦
    Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have hgcd2 : Nat.gcd m (2 * k) = d := by
    have hk_d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
    have hk_eq : 2 * k = d * (2 * (k / d)) := by
      calc 2 * k = 2 * (d * (k / d)) := by rw [hk_d]
        _ = d * (2 * (k / d)) := by ring
    rw [← hdm, hk_eq, Nat.gcd_mul_left, mul_comm 2 (k / d),
      hcop.symm.gcd_mul_left_cancel_right 2, hcop2.gcd_eq_one, mul_one]
  have hV_eq : {v : K // v ∉ F ∧ v ^ (p ^ (2 * k)) ≠ v} = {v : K // v ∉ F} := by
    refine congrArg Subtype (funext fun v ↦ propext ?_)
    have hv2k : v ^ (p ^ (2 * k)) = v ↔ v ∈ F := by
      have h0 := mem_frobField_iff_pow_prime_pow hp hK v (k := 2 * k); exact (hgcd2 ▸ h0).symm
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ h (hv2k.mp heq)⟩⟩
  have hcardV : Nat.card {v : K // v ∉ F ∧ v ^ (p ^ (2 * k)) ≠ v} = Q ^ h - Q := by
    rw [hV_eq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have hcardF : Fintype.card F = Q := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_frobField hp hK
    rw [hcardF, ← Nat.card_eq_fintype_card, hK, ← hQh]
  have hrel := bluherParameterCount_top_relation hp hm hK (k := k)
  dsimp only at hrel ⊢; rw [hcardV] at hrel
  have hh1 : 1 ≤ h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hd_pos
  have hQh_eq : Q ^ h - Q = Q * (Q ^ (h - 1) - 1) := by
    have : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh1]
    have hsub_eq : Q * Q ^ (h - 1) - Q = Q * (Q ^ (h - 1) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [this, hsub_eq]
  rw [hQh_eq, mul_assoc] at hrel
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) hrel
  have h4_le_Q2 : 4 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ2 2; have hpos_sq : 0 < Q ^ 2 - 1 := by omega
  rw [hcancel, Nat.mul_div_cancel_left _ hpos_sq]
private lemma bluherParameterCount_one_relation {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (k : ℕ) :
    let Q := p ^ Nat.gcd m k
    let F := frobField K p (Nat.gcd m k)
    Nat.card {w : K // w ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K w ≠ 0} =
      (Q - 1) * bluherParameterCount K p k 1 := by
  set d := Nat.gcd m k; set Q := p ^ d; set F := frobField K p d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  set U₁ := {u : Kˣ // (u : K) ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K (u : K)⁻¹ ≠ 0}
  set X₁ := {x : K // x ≠ 0 ∧ x ≠ 1 ∧ bluherRootCount K p k (bluherRat p k x) = 1}
  set B₁ := {b : K // b ≠ 0 ∧ bluherRootCount K p k b = 1}
  have hu_x_ne0 : ∀ u : U₁, 1 + (u.val : K) ^ (p ^ k - 1) ≠ 0 :=
    fun u h0 ↦ u.property.1 (eq_neg_of_add_eq_zero_right h0)
  have hu_x_ne1 : ∀ u : U₁, 1 + (u.val : K) ^ (p ^ k - 1) ≠ 1 :=
    fun u h1 ↦ pow_ne_zero (p ^ k - 1) u.val.ne_zero (by simp at h1)
  let g₁ : U₁ → X₁ := fun u ↦
    ⟨1 + (u.val : K) ^ (p ^ k - 1), hu_x_ne0 u, hu_x_ne1 u,
      (bluherRootCount_bluherRat_eq_one_iff hp hm hK k (hu_x_ne0 u) (hu_x_ne1 u)).mpr
        ⟨u.val, by simp, u.property.2⟩⟩
  have hg₁_card : ∀ x : X₁, Nat.card {u : U₁ // g₁ u = x} = Q - 1 := by
    intro x
    have heq : {u : U₁ // g₁ u = x} ≃ {u : U₁ // 1 + (u.val : K) ^ (p ^ k - 1) = x.val} :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩,
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq]
    exact bluherUnitLift_fiber_card hp hm hK k
      (fun u₀ u heq' ↦ by
        obtain ⟨c, hc_ne, hu_eq⟩ := (units_pow_sub_one_eq_iff_exists_frobField hp hK k u₀ u).mp heq'
        rw [hu_eq, map_smul, smul_eq_mul, ne_eq, mul_eq_zero, not_or]
        exact and_iff_right (inv_ne_zero hc_ne))
      x.property.1 x.property.2.1
          ((bluherRootCount_bluherRat_eq_one_iff hp hm hK k x.property.1 x.property.2.1).mp
              x.property.2.2)
  let g₂ : X₁ → B₁ :=
      fun x ↦ ⟨bluherRat p k x.val, bluherRat_ne_zero p k x.property.1 x.property.2.1,
          x.property.2.2⟩
  have hg₂_card : ∀ b : B₁, Nat.card {x : X₁ // g₂ x = b} = 1 := by
    intro b
    have heq : {x : X₁ // g₂ x = b} ≃ {x : {x : K // x ≠ 0 ∧
        x ≠ 1} // bluherRat p k x.val = b.val} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val, x.property.1, x.property.2.1⟩, congrArg Subtype.val hx⟩,
        invFun := fun x ↦
          ⟨⟨x.val.val, x.val.property.1, x.val.property.2, x.property.symm ▸ b.property.2⟩,
              Subtype.ext x.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, ← bluherRootCount_eq_natCard_fiber p k b.property.1]; exact b.property.2
  have hinv_equiv : U₁ ≃ {w : K // w ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K w ≠ 0} :=
    { toFun := fun u ↦ ⟨(u.val : K)⁻¹,
        fun hneg ↦ u.property.1 (by
          rw [inv_pow] at hneg; have h2 := inv_eq_iff_eq_inv.mp hneg
          rw [inv_neg, inv_one] at h2; exact h2), u.property.2⟩
      invFun := fun w ↦
        have hw0 : w.val ≠ 0 := fun h0 ↦ w.property.2 (by rw [h0, map_zero])
        ⟨(Units.mk0 w.val hw0)⁻¹,
          fun hneg ↦ w.property.1 (by
            have h1 : (w.val⁻¹) ^ (p ^ k - 1) = -1 := hneg; rw [inv_pow] at h1
            have h2 := inv_eq_iff_eq_inv.mp h1; rw [inv_neg, inv_one] at h2; exact h2),
          by simpa using w.property.2⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by ext; simp)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp) }
  dsimp only
  rw [← Nat.card_congr hinv_equiv, natCard_eq_mul_of_fiber_card g₁ (Q - 1) hg₁_card,
    natCard_eq_mul_of_fiber_card g₂ 1 hg₂_card, one_mul]; rfl
private lemma natCard_trace_ne_zero {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [Fact p.Prime] [Algebra (ZMod p) K] :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    Nat.card {w : K // Algebra.trace (frobField K p (Nat.gcd m k)) K w ≠ 0} =
      (Q - 1) * Q ^ (h - 1) := by
  classical
  let _ := Fintype.ofFinite K
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d; set F := frobField K p d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hdm : d * h = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hQh : Q ^ h = p ^ m := by rw [← pow_mul, hdm]
  have hh1 : 1 ≤ h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hd_pos
  have heq : {w : K // Algebra.trace F K w ≠ 0} ≃
      {w : K // w ∉ LinearMap.ker (Algebra.trace F K)} :=
    { toFun := fun w ↦ ⟨w.val, fun hm' ↦ w.property (LinearMap.mem_ker.mp hm')⟩,
      invFun := fun w ↦ ⟨w.val, fun ht' ↦ w.property (LinearMap.mem_ker.mpr ht')⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  dsimp only
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hker_card : Fintype.card (LinearMap.ker (Algebra.trace F K)) = Q ^ (h - 1) := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_ker_trace (K := F) (L := K),
      natCard_frobField hp hK, finrank_frobField_over hp hm hK]
  rw [hker_card, ← Nat.card_eq_fintype_card, hK, ← hQh]
  have hQh_eq : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh1]
  rw [hQh_eq, ← Nat.sub_one_mul]
private lemma bluherParameterCount_one_of_even_or_odd_prime {K : Type*} [Field K] [Finite K]
    {p m k : ℕ} (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    [hcharK : CharP K p] (hcase : Even (m / Nat.gcd m k) ∨ Odd p) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k 1 = Q ^ (h - 1) := by
  have : Fact p.Prime := ⟨hp⟩; let instAlg : Algebra (ZMod p) K := @ZMod.algebra K _ p hcharK
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d; set F := frobField K p d
  have hcharF : CharP F p :=
    (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mpr hcharK
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_sub_ne : p ^ k - 1 ≠ 0 := by have := Nat.one_lt_pow hk.ne' hp.one_lt; omega
  have h2ne_of_ne_two (hp2 : p ≠ 2) : (2 : F) ≠ 0 := by
    intro h2; have h2' : ((2 : ℕ) : F) = 0 := by norm_num at h2 ⊢; exact h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2'
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd; have hp_ge := hp.two_le; omega
  have hno_neg : ∀ w : K, w ^ (p ^ k - 1) = -1 → Algebra.trace F K w = 0 := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hpk_sub_ne] at hw; simp at hw
    have hwpk : w ^ (p ^ k) = -w := by
      rw [← Nat.sub_add_cancel hpos_pk, pow_succ, hw, neg_one_mul]
    have htr2 : (2 : F) * Algebra.trace F K w = 0 := by
      have h1 := trace_pow_prime_pow_eq hp hK k w
      rw [hwpk, map_neg] at h1; linear_combination -h1
    rcases hcase with heven | hodd_p
    · by_cases hp2 : p = 2
      · have hcharK2 : CharP K 2 := hp2 ▸ hcharK; have hcharF2 : CharP F 2 := hp2 ▸ hcharF
        have hwF : w ∈ F := by
          rw [mem_frobField_iff_pow_prime_pow hp hK, hwpk]; exact CharTwo.neg_eq w
        set c : F := ⟨w, hwF⟩; have hw_alg : w = algebraMap F K c := rfl
        rw [hw_alg, Algebra.trace_algebraMap, finrank_frobField_over hp hm hK, nsmul_eq_mul]
        obtain ⟨t, ht⟩ := heven
        have h2F : (2 : F) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl
        have hzero : ((h : ℕ) : F) = 0 := by
          rw [show h = t + t from ht, Nat.cast_add, ← two_mul, h2F, zero_mul]
        rw [hzero, zero_mul]
      · exact (mul_eq_zero.mp htr2).resolve_left (h2ne_of_ne_two hp2)
    · exact (mul_eq_zero.mp htr2).resolve_left (h2ne_of_ne_two (by
        rintro rfl; exact Nat.not_even_iff_odd.mpr hodd_p even_two))
  have heq : {w : K // w ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K w ≠ 0} ≃
      {w : K // Algebra.trace F K w ≠ 0} :=
    { toFun := fun w ↦ ⟨w.val, w.property.2⟩,
      invFun := fun w ↦ ⟨w.val, fun hneg ↦ w.property (hno_neg w.val hneg), w.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrel := @bluherParameterCount_one_relation K _ _ p m hp hm hK ⟨hp⟩ hcharK instAlg k
  dsimp only at hrel ⊢
  rw [Nat.card_congr heq, natCard_trace_ne_zero hp hm hK (k := k)] at hrel
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q - 1) hrel).symm
private lemma bluherParameterCount_one_of_odd_and_even_prime {K : Type*} [Field K] [Finite K]
    {p m k : ℕ} (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    [hcharK : CharP K p] (hodd : Odd (m / Nat.gcd m k)) (hp2 : p = 2) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k 1 = Q ^ (h - 1) - 1 := by
  classical
  let _ := Fintype.ofFinite K
  have : CharP K 2 := hp2 ▸ hcharK; have : Fact p.Prime := ⟨hp⟩
  let instAlg : Algebra (ZMod p) K := @ZMod.algebra K _ p hcharK
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d; set F := frobField K p d
  have hcharF : CharP F p :=
    (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mpr hcharK
  have : CharP F 2 := hp2 ▸ hcharF
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hpos_pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_sub_ne : p ^ k - 1 ≠ 0 := by have := Nat.one_lt_pow hk.ne' hp.one_lt; omega
  have hneg_iff : ∀ w : K, w ^ (p ^ k - 1) = -1 ↔ w ∈ F ∧ w ≠ 0 := by
    intro w; rw [CharTwo.neg_eq]
    constructor
    · intro hw
      have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hpk_sub_ne] at hw; exact zero_ne_one hw
      refine ⟨?_, hw0⟩
      rw [mem_frobField_iff_pow_prime_pow hp hK, ← Nat.sub_add_cancel hpos_pk, pow_succ, hw,
        one_mul]
    · rintro ⟨hwF, hw0⟩
      rw [mem_frobField_iff_pow_prime_pow hp hK] at hwF
      apply mul_right_cancel₀ hw0; rw [← pow_succ, Nat.sub_add_cancel hpos_pk, hwF, one_mul]
  have htr_F : ∀ c : F, Algebra.trace F K (algebraMap F K c) = c := by
    intro c; rw [Algebra.trace_algebraMap, finrank_frobField_over hp hm hK, nsmul_eq_mul]
    obtain ⟨t, ht⟩ := hodd
    have h2F : ((2 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl
    have hone : ((h : ℕ) : F) = 1 := by
      rw [show h = 2 * t + 1 from ht, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      change ((2 : ℕ) : F) * (t : F) + 1 = 1; rw [h2F, zero_mul, zero_add]
    rw [hone, one_mul]
  have hpart_W :
      Nat.card {w : K // Algebra.trace F K w ≠ 0} =
        Nat.card {w : K // w ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K w ≠ 0} +
        Nat.card {w : K // w ^ (p ^ k - 1) = -1 ∧ Algebra.trace F K w ≠ 0} := by
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1.1 h2.1
  have hcard_excl :
      Nat.card {w : K // w ^ (p ^ k - 1) = -1 ∧ Algebra.trace F K w ≠ 0} = Q - 1 := by
    have heq : {w : K // w ^ (p ^ k - 1) = -1 ∧ Algebra.trace F K w ≠ 0} ≃ {c : F // c ≠ 0} :=
      { toFun := fun w ↦ have hwF := (hneg_iff w.val).mp w.property.1
          ⟨⟨w.val, hwF.1⟩, fun hc0 ↦ hwF.2 (congrArg Subtype.val hc0)⟩
        invFun := fun c ↦
          ⟨(c : K), (hneg_iff (c : K)).mpr ⟨c.val.property, fun h0 ↦ c.property (Subtype.ext h0)⟩,
            by change Algebra.trace F K (algebraMap F K c.val) ≠ 0; rw [htr_F]; exact c.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, natCard_subtype_ne_zero, natCard_frobField hp hK]
  rw [natCard_trace_ne_zero hp hm hK (k := k), hcard_excl] at hpart_W
  have hcardW :
      Nat.card {w : K // w ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K w ≠ 0} =
        (Q - 1) * (Q ^ (h - 1) - 1) := by
    dsimp only [Q, h, d] at hpart_W ⊢
    have hsub :
        Nat.card {w : K // w ^ (p ^ k - 1) ≠ -1 ∧ Algebra.trace F K w ≠ 0} =
          (p ^ m.gcd k - 1) * (p ^ m.gcd k) ^ (m / m.gcd k - 1) - (p ^ m.gcd k - 1) * 1 := by omega
    rw [hsub, ← Nat.mul_sub_left_distrib]
  have hrel := @bluherParameterCount_one_relation K _ _ p m hp hm hK ⟨hp⟩ hcharK instAlg k
  dsimp only at hrel ⊢; rw [hcardW] at hrel
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q - 1) hrel).symm
private lemma bluherParameterCount_solve_zero_two {Q h N0 N1 N2 Ntop A B C : ℕ}
    (hQ2 : 2 ≤ Q) (hh1 : 1 ≤ h)
    (hsum1 : N0 + N1 + N2 + Ntop = Q ^ h - 1)
    (hsum2 : N1 + 2 * N2 + (Q + 1) * Ntop = Q ^ h - 2)
    (htop_mul : (Q ^ 2 - 1) * Ntop = B)
    (hA : ((Q : ℤ) - 1) * ((Q : ℤ) ^ h - 2 - (N1 : ℤ)) - (B : ℤ) = (A : ℤ))
    (hC : (2 * (Q : ℤ) ^ 2 - 2) + ((Q : ℤ) + 1) * (A : ℤ) + 2 * (Q : ℤ) * (B : ℤ) =
      ((Q : ℤ) - 1) * (C : ℤ)) :
    N0 = C / (2 * (Q + 1)) ∧ N2 = A / (2 * (Q - 1)) := by
  have h2_le_Qh : 2 ≤ Q ^ h := le_trans hQ2 (Nat.le_self_pow (by omega : h ≠ 0) Q)
  have h1_le_Qh : 1 ≤ Q ^ h := by omega
  have h1_le_Q2 : 1 ≤ Q ^ 2 := by nlinarith
  have hN2_mul : (2 * (Q - 1)) * N2 = A := by
    zify [show 1 ≤ Q by omega, h1_le_Q2, h2_le_Qh] at hsum2 htop_mul ⊢
    linear_combination (Q - 1 : ℤ) * hsum2 - htop_mul + hA
  have hN0_mul : (2 * (Q + 1)) * N0 = C := by
    have hprod : ((Q : ℤ) - 1) * (((2 * (Q + 1) : ℕ) : ℤ) * (N0 : ℤ)) =
        ((Q : ℤ) - 1) * (C : ℤ) := by
      zify [show 1 ≤ Q by omega, h1_le_Q2, h2_le_Qh, h1_le_Qh] at hsum1 hsum2 htop_mul hN2_mul ⊢
      linear_combination (2 * (Q : ℤ) ^ 2 - 2) * (hsum1 - hsum2) +
        ((Q : ℤ) + 1) * hN2_mul + 2 * (Q : ℤ) * htop_mul + hC
    exact_mod_cast mul_left_cancel₀ (by omega : ((Q : ℤ) - 1) ≠ 0) hprod
  exact ⟨by rw [← hN0_mul, Nat.mul_div_cancel_left _ (by omega)],
    by rw [← hN2_mul, Nat.mul_div_cancel_left _ (by omega)]⟩
private lemma bluherParameterCount_linear_system_pow {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k 0 + bluherParameterCount K p k 1 +
        bluherParameterCount K p k 2 + bluherParameterCount K p k (Q + 1) = Q ^ h - 1 ∧
      bluherParameterCount K p k 1 + 2 * bluherParameterCount K p k 2 +
        (Q + 1) * bluherParameterCount K p k (Q + 1) = Q ^ h - 2 := by
  have hQh : (p ^ Nat.gcd m k) ^ (m / Nat.gcd m k) = p ^ m := by
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)]
  obtain ⟨hsum1, hsum2⟩ := bluherParameterCount_linear_system hp hm hk hK
  dsimp only at hsum1 hsum2 ⊢; rw [hK, ← hQh] at hsum1 hsum2; exact ⟨hsum1, hsum2⟩
end CountingHelpers

/-! ### 6. Bluher's Parameter Distribution Theorems -/

/-- **Bluher's distribution theorem (even $h$)**: when $h = m / \gcd(m, k)$ is even and
$Q = p^{\gcd(m, k)}$, the nonzero parameter counts $N_i = \mathrm{bluherParameterCount}(K, p, k, i)$
satisfy:
* $N_0 = (Q^{h + 1} - Q) / (2(Q + 1))$,
* $N_1 = Q^{h - 1}$,
* $N_2 = (Q - 2)(Q^h - 1) / (2(Q - 1))$,
* $N_{Q + 1} = (Q^{h - 1} - Q) / (Q^2 - 1)$. -/
theorem bluherParameterCount_even {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    (heven : Even (m / Nat.gcd m k)) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k 0 = (Q ^ (h + 1) - Q) / (2 * (Q + 1)) ∧
    bluherParameterCount K p k 1 = Q ^ (h - 1) ∧
    bluherParameterCount K p k 2 = (Q - 2) * (Q ^ h - 1) / (2 * (Q - 1)) ∧
    bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - Q) / (Q ^ 2 - 1) := by
  have : CharP K p := charP_of_natCard_eq_prime_pow hp hm hK
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hh2 : 2 ≤ h := by
    obtain ⟨t, ht⟩ := heven
    have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hd_pos; omega
  have hN1 : bluherParameterCount K p k 1 = Q ^ (h - 1) :=
    bluherParameterCount_one_of_even_or_odd_prime hp hm hk hK (Or.inl heven)
  have hNtop : bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - Q) / (Q ^ 2 - 1) :=
    bluherParameterCount_top_of_even hp hm hK heven
  obtain ⟨hsum1, hsum2⟩ := bluherParameterCount_linear_system_pow hp hm hk hK
  have hdvd_top : Q ^ 2 - 1 ∣ Q ^ (h - 1) - Q := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp heven
    have ht1 : 1 ≤ t := by omega
    have hh_sub : h - 1 = 2 * (t - 1) + 1 := by omega
    rw [hh_sub, pow_succ' Q (2 * (t - 1)), pow_mul Q 2 (t - 1)]
    have hsub_eq : Q * (Q ^ 2) ^ (t - 1) - Q = Q * ((Q ^ 2) ^ (t - 1) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hsub_eq]; exact dvd_mul_of_dvd_right (by
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Q ^ 2) 1 (t - 1)) Q
  have htop_mul : (Q ^ 2 - 1) * bluherParameterCount K p k (Q + 1) = Q ^ (h - 1) - Q := by
    rw [hNtop]; exact Nat.mul_div_cancel' hdvd_top
  have hQh1_split : Q ^ (h + 1) = Q * Q ^ h := pow_succ' Q h
  have hQh_split : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hQ_le_Qh1 : Q ≤ Q ^ (h - 1) := Nat.le_self_pow (by omega) Q
  have h1_le_Qh : 1 ≤ Q ^ h := Nat.one_le_pow h Q (by omega)
  have hQ_le_Qh_succ : Q ≤ Q ^ (h + 1) := Nat.le_self_pow (by omega) Q
  obtain ⟨hN0, hN2⟩ := @bluherParameterCount_solve_zero_two Q h
    (bluherParameterCount K p k 0) (bluherParameterCount K p k 1)
    (bluherParameterCount K p k 2) (bluherParameterCount K p k (Q + 1))
    ((Q - 2) * (Q ^ h - 1)) (Q ^ (h - 1) - Q) (Q ^ (h + 1) - Q)
    hQ2 (by omega : 1 ≤ h) hsum1 hsum2 htop_mul
    (by
      zify [show 1 ≤ Q by omega, hQ2, hQ_le_Qh1, h1_le_Qh] at hN1 hQh_split ⊢
      rw [hN1]; linear_combination hQh_split)
    (by
      zify [show 1 ≤ Q by omega, hQ2, hQ_le_Qh1, h1_le_Qh, hQ_le_Qh_succ]
        at hQh1_split hQh_split ⊢
      linear_combination (1 - (Q : ℤ)) * hQh1_split - 2 * hQh_split)
  exact ⟨hN0, hN1, hN2, hNtop⟩

/-- **Bluher's distribution theorem (odd $h$, odd prime $p$)**: when $h = m / \gcd(m, k)$ is odd,
$p$ is odd, and $Q = p^{\gcd(m, k)}$, the nonzero parameter counts
$N_i = \mathrm{bluherParameterCount}(K, p, k, i)$ satisfy:
* $N_0 = (Q^{h + 1} - 1) / (2(Q + 1))$,
* $N_1 = Q^{h - 1}$,
* $N_2 = (Q^{h + 1} + 3 - 2 Q^h - 2 Q) / (2(Q - 1))$,
* $N_{Q + 1} = (Q^{h - 1} - 1) / (Q^2 - 1)$. -/
theorem bluherParameterCount_odd_of_odd_prime {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    (hodd_h : Odd (m / Nat.gcd m k)) (hodd_p : Odd p) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k 0 = (Q ^ (h + 1) - 1) / (2 * (Q + 1)) ∧
    bluherParameterCount K p k 1 = Q ^ (h - 1) ∧
    bluherParameterCount K p k 2 = (Q ^ (h + 1) + 3 - 2 * Q ^ h - 2 * Q) / (2 * (Q - 1)) ∧
    bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) := by
  have : CharP K p := charP_of_natCard_eq_prime_pow hp hm hK
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ3 : 3 ≤ Q := le_trans (by
    obtain ⟨t, ht⟩ := hodd_p; have := hp.two_le; omega) (Nat.le_self_pow hd_pos.ne' p)
  have hh1 : 1 ≤ h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hd_pos
  have hN1 : bluherParameterCount K p k 1 = Q ^ (h - 1) :=
    bluherParameterCount_one_of_even_or_odd_prime hp hm hk hK (Or.inr hodd_p)
  have hNtop : bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) :=
    bluherParameterCount_top_of_odd hp hm hK hodd_h
  obtain ⟨hsum1, hsum2⟩ := bluherParameterCount_linear_system_pow hp hm hk hK
  have hdvd_top : Q ^ 2 - 1 ∣ Q ^ (h - 1) - 1 := by
    obtain ⟨t, ht⟩ := hodd_h; have hh_sub : h - 1 = 2 * t := by omega
    simpa only [hh_sub, pow_mul, one_pow] using Nat.sub_dvd_pow_sub_pow (Q ^ 2) 1 t
  have htop_mul : (Q ^ 2 - 1) * bluherParameterCount K p k (Q + 1) = Q ^ (h - 1) - 1 := by
    rw [hNtop]; exact Nat.mul_div_cancel' hdvd_top
  have hQh1_split : Q ^ (h + 1) = Q * Q ^ h := pow_succ' Q h
  have hQh_split : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh1]
  have h1_le_Qh1 : 1 ≤ Q ^ (h - 1) := Nat.one_le_pow (h - 1) Q (by omega)
  have hQ_le_Qh : Q ≤ Q ^ h := Nat.le_self_pow (by omega : h ≠ 0) Q
  have h1_le_Qh_succ : 1 ≤ Q ^ (h + 1) := Nat.one_le_pow (h + 1) Q (by omega)
  have h2Qh_le : 2 * Q ^ h + 2 * Q ≤ Q ^ (h + 1) + 3 := by
    have h3Qh : 3 * Q ^ h ≤ Q * Q ^ h := Nat.mul_le_mul_right _ hQ3; nlinarith
  have hA_cast : ((Q ^ (h + 1) + 3 - 2 * Q ^ h - 2 * Q : ℕ) : ℤ) =
      (Q : ℤ) ^ (h + 1) + 3 - 2 * (Q : ℤ) ^ h - 2 * (Q : ℤ) := by
    rw [Nat.sub_sub, Nat.cast_sub h2Qh_le, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    push_cast; ring
  obtain ⟨hN0, hN2⟩ := @bluherParameterCount_solve_zero_two Q h
    (bluherParameterCount K p k 0) (bluherParameterCount K p k 1)
    (bluherParameterCount K p k 2) (bluherParameterCount K p k (Q + 1))
    (Q ^ (h + 1) + 3 - 2 * Q ^ h - 2 * Q) (Q ^ (h - 1) - 1) (Q ^ (h + 1) - 1)
    (by omega : 2 ≤ Q) hh1 hsum1 hsum2 htop_mul
    (by
      rw [hA_cast]; zify [show 1 ≤ Q by omega, h1_le_Qh1] at hN1 hQh1_split hQh_split ⊢
      rw [hN1]; linear_combination -hQh1_split + hQh_split)
    (by
      rw [hA_cast]; zify [show 1 ≤ Q by omega, h1_le_Qh1, h1_le_Qh_succ]
        at hQh1_split hQh_split ⊢
      linear_combination 2 * hQh1_split - 2 * hQh_split)
  exact ⟨hN0, hN1, hN2, hNtop⟩

/-- **Bluher's distribution theorem (odd $h$, $p = 2$)**: when $h = m / \gcd(m, k)$ is odd,
$p = 2$, and $Q = 2^{\gcd(m, k)}$, the nonzero parameter counts
$N_i = \mathrm{bluherParameterCount}(K, 2, k, i)$ satisfy:
* $N_0 = (Q^{h + 1} + Q) / (2(Q + 1))$,
* $N_1 = Q^{h - 1} - 1$,
* $N_2 = (Q - 2)(Q^h - 1) / (2(Q - 1))$,
* $N_{Q + 1} = (Q^{h - 1} - 1) / (Q^2 - 1)$. -/
theorem bluherParameterCount_odd_of_even_prime {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    (hodd_h : Odd (m / Nat.gcd m k)) (hp2 : p = 2) :
    let Q := p ^ Nat.gcd m k
    let h := m / Nat.gcd m k
    bluherParameterCount K p k 0 = (Q ^ (h + 1) + Q) / (2 * (Q + 1)) ∧
    bluherParameterCount K p k 1 = Q ^ (h - 1) - 1 ∧
    bluherParameterCount K p k 2 = (Q - 2) * (Q ^ h - 1) / (2 * (Q - 1)) ∧
    bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) := by
  have : CharP K p := charP_of_natCard_eq_prime_pow hp hm hK
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have hh1 : 1 ≤ h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hd_pos
  have hN1 : bluherParameterCount K p k 1 = Q ^ (h - 1) - 1 :=
    bluherParameterCount_one_of_odd_and_even_prime hp hm hk hK hodd_h hp2
  have hNtop : bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) :=
    bluherParameterCount_top_of_odd hp hm hK hodd_h
  obtain ⟨hsum1, hsum2⟩ := bluherParameterCount_linear_system_pow hp hm hk hK
  have hdvd_top : Q ^ 2 - 1 ∣ Q ^ (h - 1) - 1 := by
    obtain ⟨t, ht⟩ := hodd_h; have hh_sub : h - 1 = 2 * t := by omega
    simpa only [hh_sub, pow_mul, one_pow] using Nat.sub_dvd_pow_sub_pow (Q ^ 2) 1 t
  have htop_mul : (Q ^ 2 - 1) * bluherParameterCount K p k (Q + 1) = Q ^ (h - 1) - 1 := by
    rw [hNtop]; exact Nat.mul_div_cancel' hdvd_top
  have hQh1_split : Q ^ (h + 1) = Q * Q ^ h := pow_succ' Q h
  have hQh_split : Q ^ h = Q * Q ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh1]
  have h1_le_Qh1 : 1 ≤ Q ^ (h - 1) := Nat.one_le_pow (h - 1) Q (by omega)
  have h1_le_Qh : 1 ≤ Q ^ h := Nat.one_le_pow h Q (by omega)
  obtain ⟨hN0, hN2⟩ := @bluherParameterCount_solve_zero_two Q h
    (bluherParameterCount K p k 0) (bluherParameterCount K p k 1)
    (bluherParameterCount K p k 2) (bluherParameterCount K p k (Q + 1))
    ((Q - 2) * (Q ^ h - 1)) (Q ^ (h - 1) - 1) (Q ^ (h + 1) + Q)
    hQ2 hh1 hsum1 hsum2 htop_mul
    (by
      zify [show 1 ≤ Q by omega, hQ2, h1_le_Qh1, h1_le_Qh] at hN1 hQh_split ⊢
      rw [hN1]; linear_combination hQh_split)
    (by
      zify [show 1 ≤ Q by omega, hQ2, h1_le_Qh1, h1_le_Qh] at hQh1_split hQh_split ⊢
      linear_combination (1 - (Q : ℤ)) * hQh1_split - 2 * hQh_split)
  exact ⟨hN0, hN1, hN2, hNtop⟩

/-- **Characterization of the top root count $Q + 1$**: for $1 < h = m / \gcd(m, k)$ (i.e.
$m \nmid k$), there are zero parameters $b \in K^\times$ with $Q + 1$ roots if and only if
$h = 2$. -/
theorem bluherParameterCount_top_eq_zero_iff {K : Type*} [Field K] [Finite K] {p m k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = p ^ m)
    (hh : 1 < m / Nat.gcd m k) :
    bluherParameterCount K p k (p ^ Nat.gcd m k + 1) = 0 ↔ m / Nat.gcd m k = 2 := by
  set d := Nat.gcd m k; set Q := p ^ d; set h := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hQ2 : 2 ≤ Q := le_trans hp.two_le (Nat.le_self_pow hd_pos.ne' p)
  have h4_le_Q2 : 4 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ2 2; have hpos_sq : 0 < Q ^ 2 - 1 := by omega
  rcases Nat.even_or_odd h with heven | hodd
  · obtain ⟨_, _, _, htop⟩ := bluherParameterCount_even hp hm hk hK heven; rw [htop]
    constructor
    · intro h0; by_contra hne2; have hh4 : 4 ≤ h := by obtain ⟨t, ht⟩ := heven; omega
      have hle : Q ^ 2 - 1 ≤ Q ^ (h - 1) - Q := by
        have hQ3 : Q ^ 3 ≤ Q ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hcube : Q ^ 2 - 1 + Q ≤ Q ^ 3 := by
          have hQ3' : Q ^ 3 = Q * Q ^ 2 := pow_succ' Q 2
          have h2Q2 : 2 * Q ^ 2 ≤ Q * Q ^ 2 := Nat.mul_le_mul_right (Q ^ 2) hQ2
          have hQ_le_Q2 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q; omega
        omega
      have hpos : 0 < (Q ^ (h - 1) - Q) / (Q ^ 2 - 1) := Nat.div_pos hle hpos_sq
      dsimp only [Q, h, d] at hpos; rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
    · intro hh2; rw [show m / Nat.gcd m k = 2 from hh2]; simp
  · have htop : bluherParameterCount K p k (Q + 1) = (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) := by
      rcases Nat.even_or_odd p with hp_even | hp_odd
      · exact (bluherParameterCount_odd_of_even_prime hp hm hk hK hodd
          ((Nat.Prime.even_iff hp).mp hp_even)).2.2.2
      · exact (bluherParameterCount_odd_of_odd_prime hp hm hk hK hodd hp_odd).2.2.2
    rw [htop]; constructor
    · intro h0; exfalso; have hh3 : 3 ≤ h := by obtain ⟨t, ht⟩ := hodd; omega
      have hle : Q ^ 2 - 1 ≤ Q ^ (h - 1) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      have hpos : 0 < (Q ^ (h - 1) - 1) / (Q ^ 2 - 1) := Nat.div_pos hle hpos_sq
      rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
    · intro hh2; exfalso; obtain ⟨t, ht⟩ := hodd; dsimp only [h, d] at hh2 ht; rw [hh2] at ht; omega
end FiniteField
