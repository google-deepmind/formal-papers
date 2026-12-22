module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Minimal Vanishing Sums of Roots of Unity and Mann's Theorem
This module develops Mann's structural theory of minimal vanishing sums of roots of unity in
characteristic-zero integral domains, under standard Lean axioms:

1. **Minimal vanishing sums**: `rootsOfUnity.IsMinimalVanishingSum` captures nonempty
   integer-linear vanishing relations $\sum_{i \in \iota} a_i \eta_i = 0$ among roots of unity
   $\eta_i$ with $a_i \ne 0$ for all $i$ and no proper nonempty vanishing subsum. Length-$1$
   vanishing sums are impossible in characteristic-zero integral domains
   (`rootsOfUnity.not_minimalVanishingSum_of_card_eq_one`).
2. **Mann's order bound (Theorem 1)**: For any minimal vanishing sum in a characteristic-zero
   integral domain $R$ indexed by $\iota$, all ratios $\eta_i \eta_{i_0}^{-1}$ are
   `primorial (Fintype.card ι)`-th roots of unity, expressed ring-theoretically as
   $\eta_i^{|\iota|\#} = \eta_{i_0}^{|\iota|\#}$
   (`rootsOfUnity.mann_minimalVanishingSum_pow_eq_one`, with field division corollary
   `rootsOfUnity.mann_minimalVanishingSum_div_pow_eq_one`). The proof minimizes the cyclic
   generator order $d$, transfers to `CyclotomicField d ℚ`, and applies degree and
   minimal-polynomial rigidity across subfields $\mathbb{Q}(\zeta_d^p)$.
3. **Mann's decomposition (Corollary 1.1)**: Every vanishing $\mathbb{Z}$-linear combination of
   roots of unity partitions into minimal blocks with normalized primorial-order roots of unity
   (`rootsOfUnity.exists_partition_minimalVanishingSum`).
4. **Length-$4$ splitting and length-$6$ distinctness**: Unit-modulus four-term vanishing sums in
   $\mathbb{C}$ split into antipodal pairs
   (`Complex.eq_neg_or_of_sum_four_eq_zero_of_norm_eq_one`), precluding unit-coefficient minimal
   vanishing sums of length $4$ (`rootsOfUnity.not_minimalVanishingSum_unit_four`), and any
   unit-coefficient minimal vanishing sum of length $6$ has pairwise distinct roots
   (`rootsOfUnity.not_minimalVanishingSum_unit_six_repeated`).
5. **Finite normalized catalog**: For every length $p$, the set
   `Complex.normalizedMinimalVanishingSums` of normalized unit-coefficient minimal vanishing sums
   in $\mathbb{C}$ with first entry $1$ is finite and captures every unit-coefficient minimal
   vanishing sum up to global scaling (`Complex.exists_mem_normalizedMinimalVanishingSums`).

## Main declarations
- `rootsOfUnity.IsMinimalVanishingSum`, `rootsOfUnity.isMinimalVanishingSum_def`,
  `rootsOfUnity.isMinimalVanishingSum_iff`, `rootsOfUnity.not_minimalVanishingSum_of_card_eq_one`
- `rootsOfUnity.mann_minimalVanishingSum_pow_eq_one`,
  `rootsOfUnity.mann_minimalVanishingSum_div_pow_eq_one`,
  `rootsOfUnity.mann_minimalVanishingSum_exists_prime_coset_eq`,
  `rootsOfUnity.exists_partition_minimalVanishingSum`
- `Complex.eq_neg_or_of_sum_four_eq_zero_of_norm_eq_one`,
  `rootsOfUnity.not_minimalVanishingSum_unit_four`,
  `rootsOfUnity.not_minimalVanishingSum_unit_six_repeated`
- `Complex.normalizedMinimalVanishingSums`, `Complex.normalizedMinimalVanishingSums_def`,
  `Complex.mem_normalizedMinimalVanishingSums_iff`,
  `Complex.normalizedMinimalVanishingSums_finite`,
  `Complex.exists_mem_normalizedMinimalVanishingSums`

## References
* Frederic Matter, Tobias Fischer, Marius Pesavento, Marc E. Pfetsch, *Ambiguities in
  Direction-of-Arrival Estimation with Linear Arrays*, arXiv:2110.10756 (2021) (source licensed
  under CC BY 4.0). -/

public section
section MinimalVanishingSumDef

namespace rootsOfUnity

/-- A finite family of roots of unity `η : ι → R` with integer weights `a : ι → ℤ` forms a
minimal vanishing sum if `ι` is nonempty, every coefficient `a i` is nonzero, every `η i` is a
root of unity, $\sum_i a_i \eta_i = 0$, and no nonempty proper subset $S \subsetneq \iota$ has
$\sum_{i \in S} a_i \eta_i = 0$. -/
def IsMinimalVanishingSum (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (η : ι → R) : Prop :=
  Nonempty ι ∧ (∀ i, a i ≠ 0) ∧ (∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1) ∧
    ∑ i, (a i : R) * η i = 0 ∧
    ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, (a i : R) * η i ≠ 0

/-- Explicit unapplied definition of `rootsOfUnity.IsMinimalVanishingSum`. -/
theorem isMinimalVanishingSum_def (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] :
    IsMinimalVanishingSum R (ι := ι) = fun a η ↦
      Nonempty ι ∧ (∀ i, a i ≠ 0) ∧ (∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1) ∧
        ∑ i, (a i : R) * η i = 0 ∧
        ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, (a i : R) * η i ≠ 0 := by
  rfl

/-- Characterization equivalence for `rootsOfUnity.IsMinimalVanishingSum`. -/
@[simp]
theorem isMinimalVanishingSum_iff (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (η : ι → R) :
    IsMinimalVanishingSum R a η ↔
      Nonempty ι ∧ (∀ i, a i ≠ 0) ∧ (∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1) ∧
        ∑ i, (a i : R) * η i = 0 ∧
        ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, (a i : R) * η i ≠ 0 := by
  rfl

/-- In a characteristic-zero integral domain, no single-term nonzero integer multiple of a root
of unity can vanish, so no minimal vanishing sum can have length `1`. -/
theorem not_minimalVanishingSum_of_card_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 1)
    (a : ι → ℤ) (η : ι → R) :
    ¬ IsMinimalVanishingSum R a η := by
  rw [isMinimalVanishingSum_iff]
  rintro ⟨_, ha, hη, hsum, _⟩
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hcard
  have huniv : (Finset.univ : Finset ι) = {i} := by ext j; simp [hi j]
  rw [huniv, Finset.sum_singleton] at hsum
  obtain ⟨n, hn_pos, hn_pow⟩ := hη i
  have hη_ne : η i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn_pos.ne'] at hn_pow
    exact zero_ne_one hn_pow
  rcases mul_eq_zero.mp hsum with ha0 | hη0
  · exact ha i (Int.cast_eq_zero.mp ha0)
  · exact hη_ne hη0

/-- Every minimal vanishing sum in a characteristic-zero integral domain has at least two
summands. -/
theorem two_le_card_of_isMinimalVanishingSum {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [Fintype ι] {a : ι → ℤ} {η : ι → R}
    (hmin : IsMinimalVanishingSum R a η) :
    2 ≤ Fintype.card ι := by
  have : Nonempty ι := hmin.1
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hne : Fintype.card ι ≠ 1 := fun h1 ↦ not_minimalVanishingSum_of_card_eq_one h1 a η hmin
  omega

private lemma isMinimalVanishingSum_mul_rootOfUnity {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [Fintype ι] {a : ι → ℤ} {η : ι → R} (hmin : IsMinimalVanishingSum R a η)
    {u : R} {m : ℕ} (hm : 0 < m) (hu : u ^ m = 1) :
    IsMinimalVanishingSum R a (fun i ↦ η i * u) := by
  rcases (isMinimalVanishingSum_iff R a η).mp hmin with ⟨hne, ha, hη, hsum, hsub⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hm.ne'] at hu
    exact zero_ne_one hu
  refine (isMinimalVanishingSum_iff R a (fun i ↦ η i * u)).mpr ⟨hne, ha, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨n, hn, hηn⟩ := hη i
    exact ⟨n * m, mul_pos hn hm, by
      rw [mul_pow, pow_mul, hηn, one_pow, one_mul, mul_comm, pow_mul, hu, one_pow]⟩
  · calc
      ∑ i, (a i : R) * (η i * u) = (∑ i, (a i : R) * η i) * u := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hsum, zero_mul]
  · intro S hSne hSuniv
    have heq : ∑ i ∈ S, (a i : R) * (η i * u) = (∑ i ∈ S, (a i : R) * η i) * u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact mul_ne_zero (hsub S hSne hSuniv) hu_ne

end rootsOfUnity

end MinimalVanishingSumDef

section MannOrderTheorem
section PrivateHelpers

private lemma sum_intCast_mul_pow_eq_zero_iff {R S : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing S] [IsDomain S] [CharZero S] {n : ℕ} (hn : n ≠ 0) {ζ : R} {ζ' : S}
    (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n) {ι : Type*} (T : Finset ι)
    (a : ι → ℤ) (e : ι → ℕ) :
    ∑ i ∈ T, (a i : R) * ζ ^ e i = 0 ↔ ∑ i ∈ T, (a i : S) * ζ' ^ e i = 0 := by
  let P : Polynomial ℤ := ∑ i ∈ T, Polynomial.C (a i) * Polynomial.X ^ e i
  have hR : Polynomial.aeval ζ P = ∑ i ∈ T, (a i : R) * ζ ^ e i := by simp [P, eq_intCast]
  have hS : Polynomial.aeval ζ' P = ∑ i ∈ T, (a i : S) * ζ' ^ e i := by simp [P, eq_intCast]
  rw [← hR, ← hS, hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hn,
    hζ'.aeval_eq_zero_iff_cyclotomic_int_dvd hn]

private lemma exists_mul_mod_eq_one_of_coprime {m p : ℕ} (hp : 1 < p) (hcop : m.Coprime p) :
    ∃ u : ℕ, (m * u) % p = 1 := by
  have hbez : (m : ℤ) * Int.gcdA m p + (p : ℤ) * Int.gcdB m p = 1 := by
    have hg := Nat.gcd_eq_gcd_ab m p
    rw [hcop, Nat.cast_one] at hg
    exact hg.symm
  let u : ℕ := (Int.gcdA m p % (p : ℤ)).toNat
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (by omega)
  have hu_cast : (u : ℤ) = Int.gcdA m p % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hmodZ : ((m * u : ℕ) : ℤ) % (p : ℤ) = 1 := by
    push_cast
    rw [hu_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have heq : (m : ℤ) * Int.gcdA m p = 1 - (p : ℤ) * Int.gcdB m p := by linarith
    rw [heq, show (1 - (p : ℤ) * Int.gcdB m p) = 1 + (p : ℤ) * (-Int.gcdB m p) by ring,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact ⟨u, by exact_mod_cast hmodZ⟩

private lemma cyclotomicField_finrank_intermediate {d p : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd : 0 < d) (hp : p.Prime)
    (hdvd : p ∣ d) :
    let ζ : CyclotomicField d ℚ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
    Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ ^ p}) = (d / p).totient ∧
      Module.finrank ℚ (CyclotomicField d ℚ) = d.totient := by
  let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  set m := d / p
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd hdvd) hp.pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have hm_mul : p * m = d := by rw [mul_comm, Nat.div_mul_cancel hdvd]
  have hζp : IsPrimitiveRoot (ζ ^ p) m := hζ.pow hd hm_mul.symm
  have : IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ ^ p}) :=
    IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension ℚ hζp
  exact ⟨IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat hm_pos),
    IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat hd)⟩

private lemma cyclotomicField_adjoin_zeta_eq_top {d : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (p : ℕ) :
    let ζ : CyclotomicField d ℚ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
    IntermediateField.adjoin (IntermediateField.adjoin ℚ {ζ ^ p}) {ζ} = ⊤ := by
  let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have htopQ : IntermediateField.adjoin ℚ {ζ} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra ℚ _
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  exact IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ htopQ

private lemma cyclotomic_case_dvd_coset_eq_zero {d p : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd : 0 < d) (hp : p.Prime)
    (hdvd : p ∣ d) (hpm : p ∣ d / p) {ι : Type*} [Fintype ι] (a : ι → ℤ) (e : ι → ℕ)
    (hsum : ∑ i : ι, (a i : CyclotomicField d ℚ) *
      (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0)
    (r : ℕ) (hr : r < p) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ e i % p = r),
      (a i : CyclotomicField d ℚ) *
        (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0 := by
  let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  let F := IntermediateField.adjoin ℚ {ζ ^ p}
  set m := d / p
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd hdvd) hp.pos
  have hfin := cyclotomicField_finrank_intermediate hd hp hdvd
  have htot : d.totient = p * m.totient := by
    have hm_mul : p * m = d := by rw [mul_comm, Nat.div_mul_cancel hdvd]
    rw [← hm_mul, Nat.totient_mul_of_dvd hpm]
  have hmul_rank : Module.finrank ℚ F * Module.finrank F (CyclotomicField d ℚ) =
      Module.finrank ℚ (CyclotomicField d ℚ) :=
    Module.finrank_mul_finrank ℚ F (CyclotomicField d ℚ)
  rw [hfin.1, hfin.2, htot, mul_comm p m.totient] at hmul_rank
  have hfin_FL : Module.finrank F (CyclotomicField d ℚ) = p :=
    mul_left_cancel₀ (Nat.totient_pos.mpr hm_pos).ne' hmul_rank
  have hdeg : (minpoly F ζ).natDegree = p := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) ζ)
    rw [cyclotomicField_adjoin_zeta_eq_top p, IntermediateField.finrank_top'] at h1
    rw [← h1, hfin_FL]
  let ζpF : F := ⟨ζ ^ p, IntermediateField.mem_adjoin_simple_self ℚ (ζ ^ p)⟩
  let BF : ℕ → F := fun c ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ e i % p = c), (a i : F) * ζpF ^ (e i / p)
  let Q : Polynomial F := ∑ c ∈ Finset.range p, Polynomial.C (BF c) * Polynomial.X ^ c
  have hBF_L : ∀ c, algebraMap F (CyclotomicField d ℚ) (BF c) * ζ ^ c =
      ∑ i ∈ Finset.univ.filter (fun i ↦ e i % p = c), (a i : CyclotomicField d ℚ) * ζ ^ e i := by
    intro c
    have halg : algebraMap F (CyclotomicField d ℚ) (BF c) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ e i % p = c),
          (a i : CyclotomicField d ℚ) * (ζ ^ p) ^ (e i / p) := by
      simp only [BF, map_sum, map_mul, map_pow, map_intCast]; rfl
    rw [halg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmod : e i % p = c := (Finset.mem_filter.mp hi).2
    have hdiv : e i = p * (e i / p) + c := by
      have := (Nat.div_add_mod (e i) p).symm; omega
    conv_rhs => rw [hdiv, pow_add, pow_mul]
    ring
  have haeval : Polynomial.aeval ζ Q = 0 := by
    have hsplit : ∑ c ∈ Finset.range p,
        ∑ i ∈ Finset.univ.filter (fun i ↦ e i % p = c),
          (a i : CyclotomicField d ℚ) * ζ ^ e i = 0 := by
      rw [Finset.sum_fiberwise_of_maps_to]
      · exact hsum
      · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt (e i) hp.pos)
    have hval : Polynomial.aeval ζ Q = ∑ c ∈ Finset.range p,
        ∑ i ∈ Finset.univ.filter (fun i ↦ e i % p = c),
          (a i : CyclotomicField d ℚ) * ζ ^ e i := by
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact Finset.sum_congr rfl fun c _ ↦ hBF_L c
    rw [hval, hsplit]
  have hQ_deg : Q.natDegree ≤ p - 1 := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun c hc ↦
      (Polynomial.natDegree_C_mul_X_pow_le (BF c) c).trans
        (by have := Finset.mem_range.mp hc; omega)
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F ζ haeval) hQ_ne
    rw [hdeg] at hle; omega
  have hr_mem : r ∈ Finset.range p := Finset.mem_range.mpr hr
  have hBF : BF r = 0 := by
    have hcoeff : Q.coeff r = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r] at hcoeff
    · simpa using hcoeff
    · intro c _ hcr; simp [hcr.symm]
    · intro hnot; exact absurd hr_mem hnot
  have hBF_L0 : algebraMap F (CyclotomicField d ℚ) (BF r) = 0 := by rw [hBF, map_zero]
  rw [← hBF_L r, hBF_L0, zero_mul]

private lemma cyclotomic_case_not_dvd_coset_eq {d p : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd : 0 < d) (hp : p.Prime)
    (hdvd : p ∣ d) (hpm : ¬ p ∣ d / p) {ι : Type*} [Fintype ι] (a : ι → ℤ) (e : ι → ℕ)
    (hsum : ∑ i : ι, (a i : CyclotomicField d ℚ) *
      (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0)
    (u : ℕ) (hu : ((d / p) * u) % p = 1) :
    ∀ c < p,
      ∑ i ∈ Finset.univ.filter (fun i ↦ (e i * u) % p = c),
          (a i : CyclotomicField d ℚ) *
            (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i =
        (∑ i ∈ Finset.univ.filter (fun i ↦ (e i * u) % p = 0),
          (a i : CyclotomicField d ℚ) *
            (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i) *
          ((IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ (d / p)) ^ c := by
  intro c hc
  let ζ := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  set m := d / p
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd hdvd) hp.pos
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hd.ne'
  have hm_mul : m * p = d := Nat.div_mul_cancel hdvd
  have hω : IsPrimitiveRoot (ζ ^ m) p := hζ.pow hd hm_mul.symm
  let F := IntermediateField.adjoin ℚ {ζ ^ p}
  have hfin := cyclotomicField_finrank_intermediate hd hp hdvd
  have htot : d.totient = (p - 1) * m.totient := by
    have hm_mul' : p * m = d := by rw [mul_comm, hm_mul]
    rw [← hm_mul', Nat.totient_mul_of_prime_of_not_dvd hp hpm]
  have hmul_rank : Module.finrank ℚ F * Module.finrank F (CyclotomicField d ℚ) =
      Module.finrank ℚ (CyclotomicField d ℚ) :=
    Module.finrank_mul_finrank ℚ F (CyclotomicField d ℚ)
  rw [hfin.1, hfin.2, htot, mul_comm (p - 1) m.totient] at hmul_rank
  have hfin_FL : Module.finrank F (CyclotomicField d ℚ) = p - 1 :=
    mul_left_cancel₀ (Nat.totient_pos.mpr hm_pos).ne' hmul_rank
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have hζ_mem : ζ ∈ IntermediateField.adjoin F {ζ ^ m} := by
    have hbez : (p : ℤ) * Int.gcdA p m + (m : ℤ) * Int.gcdB p m = 1 := by
      have hg := Nat.gcd_eq_gcd_ab p m; rw [hcop, Nat.cast_one] at hg; exact hg.symm
    have h1 : ζ ^ p ∈ IntermediateField.adjoin F {ζ ^ m} :=
      IntermediateField.algebraMap_mem _
        (⟨ζ ^ p, IntermediateField.mem_adjoin_simple_self ℚ (ζ ^ p)⟩ : F)
    have h2 : ζ ^ m ∈ IntermediateField.adjoin F {ζ ^ m} :=
      IntermediateField.mem_adjoin_simple_self F (ζ ^ m)
    have hcomb := mul_mem (zpow_mem h1 (Int.gcdA p m)) (zpow_mem h2 (Int.gcdB p m))
    have heq : (ζ ^ p) ^ Int.gcdA p m * (ζ ^ m) ^ Int.gcdB p m = ζ := by
      rw [← zpow_natCast ζ p, ← zpow_natCast ζ m, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ hζ_ne, hbez, zpow_one]
    rwa [heq] at hcomb
  have hadj_top : IntermediateField.adjoin F {ζ ^ m} = ⊤ := by
    rw [eq_top_iff, ← cyclotomicField_adjoin_zeta_eq_top p]
    exact IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact hζ_mem
  have : Fact p.Prime := ⟨hp⟩
  have hminpoly : minpoly F (ζ ^ m) = Polynomial.cyclotomic p F := by
    have hdeg : (minpoly F (ζ ^ m)).natDegree = p - 1 := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) (ζ ^ m))
      rw [hadj_top, IntermediateField.finrank_top'] at h1
      rw [← h1, hfin_FL]
    have hroot : Polynomial.aeval (ζ ^ m) (Polynomial.cyclotomic p F) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.IsRoot.def,
        Polynomial.map_cyclotomic] using hω.isRoot_cyclotomic hp.pos
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (Polynomial.cyclotomic.monic p F) (minpoly.dvd F _ hroot) ?_).symm
    rw [hdeg, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  let r : ι → ℕ := fun i ↦ (e i * u) % p
  let q : ι → ℤ := fun i ↦ ((e i : ℤ) - (m : ℤ) * (r i : ℤ)) / (p : ℤ)
  have hdecomp : ∀ i : ι, (e i : ℤ) = (m : ℤ) * (r i : ℤ) + (p : ℤ) * q i := fun i ↦ by
    have h1 : (m * r i) % p = e i % p := by
      calc
        (m * ((e i * u) % p)) % p = (m * (e i * u)) % p := Nat.mul_mod_mod m (e i * u) p
        _ = ((m * u) * e i) % p := by ring_nf
        _ = (((m * u) % p) * (e i % p)) % p := Nat.mul_mod (m * u) (e i) p
        _ = e i % p := by rw [hu]; simp
    have hmodZ : ((m * r i : ℕ) : ℤ) % (p : ℤ) = (e i : ℤ) % (p : ℤ) := by exact_mod_cast h1
    push_cast at hmodZ
    have hmod_sub : ((e i : ℤ) - (m : ℤ) * (r i : ℤ)) % (p : ℤ) = 0 := by
      rw [Int.sub_emod, ← hmodZ, sub_self, Int.zero_emod]
    have hdvd_int : (p : ℤ) ∣ (e i : ℤ) - (m : ℤ) * (r i : ℤ) :=
      Int.dvd_of_emod_eq_zero hmod_sub
    linarith [Int.mul_ediv_cancel' hdvd_int]
  let ζpF : F := ⟨ζ ^ p, IntermediateField.mem_adjoin_simple_self ℚ (ζ ^ p)⟩
  let BF : ℕ → F := fun k ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ r i = k), (a i : F) * ζpF ^ (q i)
  let Q : Polynomial F := ∑ k ∈ Finset.range p, Polynomial.C (BF k) * Polynomial.X ^ k
  have hBF_L : ∀ k, algebraMap F (CyclotomicField d ℚ) (BF k) * (ζ ^ m) ^ k =
      ∑ i ∈ Finset.univ.filter (fun i ↦ r i = k), (a i : CyclotomicField d ℚ) * ζ ^ e i := by
    intro k
    have halg : algebraMap F (CyclotomicField d ℚ) (BF k) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ r i = k),
          (a i : CyclotomicField d ℚ) * (ζ ^ p) ^ (q i) := by
      simp only [BF, map_sum, map_mul, map_intCast]; rfl
    rw [halg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hrk : r i = k := (Finset.mem_filter.mp hi).2
    have hpow : (ζ ^ p) ^ (q i) * (ζ ^ m) ^ k = ζ ^ e i := by
      rw [← zpow_natCast ζ p, ← zpow_mul, ← zpow_natCast (ζ ^ m) k, ← zpow_natCast ζ m,
        ← zpow_mul, ← zpow_add₀ hζ_ne, ← hrk,
        show (p : ℤ) * q i + (m : ℤ) * (r i : ℤ) = (e i : ℤ) by linarith [hdecomp i],
        zpow_natCast]
    calc
      (a i : CyclotomicField d ℚ) * (ζ ^ p) ^ q i * (ζ ^ m) ^ k =
          (a i : CyclotomicField d ℚ) * ((ζ ^ p) ^ q i * (ζ ^ m) ^ k) := by ring
      _ = (a i : CyclotomicField d ℚ) * ζ ^ e i := by rw [hpow]
  have haeval : Polynomial.aeval (ζ ^ m) Q = 0 := by
    have hsplit : ∑ k ∈ Finset.range p,
        ∑ i ∈ Finset.univ.filter (fun i ↦ r i = k),
          (a i : CyclotomicField d ℚ) * ζ ^ e i = 0 := by
      rw [Finset.sum_fiberwise_of_maps_to]
      · exact hsum
      · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hval : Polynomial.aeval (ζ ^ m) Q = ∑ k ∈ Finset.range p,
        ∑ i ∈ Finset.univ.filter (fun i ↦ r i = k),
          (a i : CyclotomicField d ℚ) * ζ ^ e i := by
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact Finset.sum_congr rfl fun k _ ↦ hBF_L k
    rw [hval, hsplit]
  obtain ⟨H, hQ_eq⟩ := minpoly.dvd F (ζ ^ m) haeval
  rw [hminpoly, Polynomial.cyclotomic_prime F p] at hQ_eq
  have hQ_deg : Q.natDegree ≤ p - 1 := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun k hk ↦
      (Polynomial.natDegree_C_mul_X_pow_le (BF k) k).trans
        (by have := Finset.mem_range.mp hk; omega)
  have hH_deg : H.natDegree = 0 := by
    by_cases hH : H = 0
    · simp [hH]
    · have hmon : (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial F) ^ k).Monic := by
        rw [← Polynomial.cyclotomic_prime F p]; exact Polynomial.cyclotomic.monic p F
      have hdeg_sum := hmon.natDegree_mul' hH
      have hdeg_cyc : (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial F) ^ k).natDegree =
          p - 1 := by
        rw [← Polynomial.cyclotomic_prime F p, Polynomial.natDegree_cyclotomic,
          Nat.totient_prime hp]
      rw [← hQ_eq, hdeg_cyc] at hdeg_sum; omega
  have hH_C : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hH_deg
  have hBF_eq : ∀ k < p, BF k = H.coeff 0 := fun k hk ↦ by
    have hk_mem : k ∈ Finset.range p := Finset.mem_range.mpr hk
    have hQ_coeff : Q.coeff k = BF k := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hnot; exact absurd hk_mem hnot
    have hRHS_coeff : ((∑ j ∈ Finset.range p, (Polynomial.X : Polynomial F) ^ j) * H).coeff k =
        H.coeff 0 := by
      rw [hH_C, Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Polynomial.coeff_X_pow, hjk.symm]
      · intro hnot; exact absurd hk_mem hnot
    rw [← hQ_coeff, hQ_eq, hRHS_coeff]
  have hBF_c : BF c = BF 0 := (hBF_eq c hc).trans (hBF_eq 0 hp.pos).symm
  rw [← hBF_L c, hBF_c]
  have hL0 := hBF_L 0
  rw [pow_zero, mul_one] at hL0
  rw [hL0]

private lemma exists_min_order_of_isMinimalVanishingSum {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [Fintype ι] {a : ι → ℤ} {ν : ι → R}
    (hmin : rootsOfUnity.IsMinimalVanishingSum R a ν) :
    ∃ d : ℕ, 0 < d ∧
      (∃ ζ : R, IsPrimitiveRoot ζ d ∧ ∃ e : ι → ℕ, (∀ i, e i < d) ∧ ∀ i, ν i = ζ ^ e i) ∧
      ∀ d' < d, ¬ (0 < d' ∧
        ∃ ζ' : R, IsPrimitiveRoot ζ' d' ∧ ∃ e' : ι → ℕ, ∀ i, ν i = ζ' ^ e' i) := by
  classical
  have hpred : ∃ d : ℕ, 0 < d ∧
      ∃ ζ : R, IsPrimitiveRoot ζ d ∧ ∃ e : ι → ℕ, ∀ i, ν i = ζ ^ e i := by
    obtain ⟨_, _, hν, _, _⟩ := hmin
    choose n hn_pos hn_pow using hν
    let N : ℕ := ∏ i : ι, n i
    have hN_pos : 0 < N := Finset.prod_pos fun i _ ↦ hn_pos i
    have hνN : ∀ i, ν i ^ N = 1 := fun i ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
      rw [show N = n i * k from hk, pow_mul, hn_pow i, one_pow]
    obtain ⟨d₀, hd₀_ne, _, ζ₀, hζ₀, hpow⟩ :=
      rootsOfUnity.exists_isPrimitiveRoot_dvd_of_pow_eq_one (R := R) hN_pos.ne'
    choose e _ he_eq using fun i ↦ hpow (ν i) (hνN i)
    exact ⟨d₀, Nat.pos_of_ne_zero hd₀_ne, ζ₀, hζ₀, e, fun i ↦ (he_eq i).symm⟩
  let d := Nat.find hpred
  obtain ⟨hd_pos, ζ, hζ, e, he⟩ := Nat.find_spec hpred
  refine ⟨d, hd_pos, ⟨ζ, hζ, fun i ↦ e i % d, fun i ↦ Nat.mod_lt _ hd_pos, fun i ↦ ?_⟩,
    fun d' hd' ↦ Nat.find_min hpred hd'⟩
  rw [he i]
  have hd_div : e i = d * (e i / d) + e i % d := (Nat.div_add_mod (e i) d).symm
  conv_lhs => rw [hd_div, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma not_forall_prime_dvd_of_min_order {R : Type*} [CommRing R]
    {ι : Type*} {ν : ι → R} {d p : ℕ} (hd_pos : 0 < d) (hp : p.Prime) (hdvd : p ∣ d)
    {ζ : R} (hζ : IsPrimitiveRoot ζ d) {e : ι → ℕ} (he : ∀ i, ν i = ζ ^ e i)
    (hd_min : ∀ d' < d, ¬ (0 < d' ∧
      ∃ ζ' : R, IsPrimitiveRoot ζ' d' ∧ ∃ e' : ι → ℕ, ∀ i, ν i = ζ' ^ e' i)) :
    ¬ ∀ i : ι, p ∣ e i := by
  intro hp_dvd_all
  set m := d / p
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) hp.pos
  have hm_lt : m < d := Nat.div_lt_self hd_pos hp.one_lt
  have hm_mul : p * m = d := by rw [mul_comm, Nat.div_mul_cancel hdvd]
  exact hd_min m hm_lt ⟨hm_pos, ζ ^ p, hζ.pow hd_pos hm_mul.symm, fun i ↦ e i / p, fun i ↦ by
    rw [he i, ← pow_mul, Nat.mul_div_cancel' (hp_dvd_all i)]⟩

private lemma cyclotomic_prime_coset_nonempty {d p : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd_pos : 0 < d) (hp : p.Prime)
    (hdvd : p ∣ d) (hpm : ¬ p ∣ d / p) {ι : Type*} [Fintype ι] {a : ι → ℤ} {e : ι → ℕ}
    {i₀ : ι} (he_i₀ : e i₀ = 0) (hnot_all_dvd : ¬ ∀ i : ι, p ∣ e i)
    (hsumL : ∑ i : ι, (a i : CyclotomicField d ℚ) *
      (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0)
    (hsubL : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      ∑ i ∈ S, (a i : CyclotomicField d ℚ) *
        (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i ≠ 0) :
    ∃ u : ℕ, ((d / p) * u) % p = 1 ∧
      (∀ c < p,
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c),
            (a i : CyclotomicField d ℚ) *
              (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i =
          (∑ i ∈ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0),
            (a i : CyclotomicField d ℚ) *
              (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i) *
            ((IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ (d / p)) ^ c) ∧
      (∀ c < p, (Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c)).Nonempty) ∧
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0),
        (a i : CyclotomicField d ℚ) *
          (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i ≠ 0 := by
  classical
  let ζL := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  set m := d / p
  have hζL : IsPrimitiveRoot ζL d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime hp.one_lt
    (hp.coprime_iff_not_dvd.mpr hpm).symm
  have hcoset := cyclotomic_case_not_dvd_coset_eq hd_pos hp hdvd hpm a e hsumL u hu
  let S₀ := Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0)
  have hS₀_ne : S₀.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [he_i₀]⟩⟩
  have hS₀_val_ne : ∑ i ∈ S₀, (a i : CyclotomicField d ℚ) * ζL ^ e i ≠ 0 := by
    by_cases hS₀_univ : S₀ = Finset.univ
    · have hndvd_u : ¬ p ∣ u := fun hpu ↦
        one_ne_zero (hu.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpu m)))
      refine fun _ ↦ hnot_all_dvd fun i ↦ (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero ?_)).resolve_right
        hndvd_u
      exact (Finset.mem_filter.mp (show i ∈ S₀ from hS₀_univ ▸ Finset.mem_univ i)).2
    · exact hsubL S₀ hS₀_ne hS₀_univ
  have hSc_ne : ∀ c < p, (Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c)).Nonempty :=
    fun c hc ↦ by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hc_eq := hcoset c hc; rw [hemp, Finset.sum_empty] at hc_eq
      exact hS₀_val_ne ((mul_eq_zero.mp hc_eq.symm).resolve_right
        (pow_ne_zero c (pow_ne_zero m (hζL.ne_zero hd_pos.ne'))))
  exact ⟨u, hu, hcoset, hSc_ne, hS₀_val_ne⟩

private lemma min_order_squarefree_and_coset {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [Fintype ι] {a : ι → ℤ} {ν : ι → R}
    (hmin : rootsOfUnity.IsMinimalVanishingSum R a ν) {i₀ : ι} (hi₀ : ν i₀ = 1)
    {d : ℕ} (hd_pos : 0 < d) {ζ : R} (hζ : IsPrimitiveRoot ζ d) {e : ι → ℕ}
    (he_lt : ∀ i, e i < d) (he : ∀ i, ν i = ζ ^ e i)
    (hd_min : ∀ d' < d, ¬ (0 < d' ∧
      ∃ ζ' : R, IsPrimitiveRoot ζ' d' ∧ ∃ e' : ι → ℕ, ∀ i, ν i = ζ' ^ e' i)) :
    Squarefree d ∧ ∀ p : ℕ, (hp : p.Prime) → p ∣ d →
      ∃ r : ι → Fin p, r i₀ = ⟨0, hp.pos⟩ ∧
        (∀ c : Fin p, (Finset.univ.filter (fun i ↦ r i = c)).Nonempty) ∧
        ∀ c : Fin p,
          ∑ i ∈ Finset.univ.filter (fun i ↦ r i = c), (a i : R) * ν i =
            (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ⟨0, hp.pos⟩), (a i : R) * ν i) *
              (ζ ^ (d / p)) ^ c.val := by
  classical
  have he_i₀ : e i₀ = 0 := by
    by_contra hne
    exact absurd ((hζ.pow_eq_one_iff_dvd (e i₀)).mp ((he i₀).symm.trans hi₀))
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (he_lt i₀))
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  let ζL := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζL : IsPrimitiveRoot ζL d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have hsumL : ∑ i : ι, (a i : CyclotomicField d ℚ) * ζL ^ e i = 0 := by
    rw [← sum_intCast_mul_pow_eq_zero_iff hd_pos.ne' hζ hζL Finset.univ a e]
    simpa [← he] using hmin.2.2.2.1
  have hsubL : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      ∑ i ∈ S, (a i : CyclotomicField d ℚ) * ζL ^ e i ≠ 0 := fun S hSne hSuniv ↦ by
    rw [ne_eq, ← sum_intCast_mul_pow_eq_zero_iff hd_pos.ne' hζ hζL S a e]
    simpa [← he] using hmin.2.2.2.2 S hSne hSuniv
  have hndvd_sq : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ d / p := fun p hp hdvd hpm ↦ by
    let S₀ := Finset.univ.filter (fun i : ι ↦ e i % p = 0)
    have hS₀_zero := cyclotomic_case_dvd_coset_eq_zero hd_pos hp hdvd hpm a e hsumL 0 hp.pos
    by_cases hS₀_univ : S₀ = Finset.univ
    · exact not_forall_prime_dvd_of_min_order hd_pos hp hdvd hζ he hd_min fun i ↦ by
        have hi : i ∈ S₀ := hS₀_univ ▸ Finset.mem_univ i
        exact Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hi).2
    · exact hsubL S₀ ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [he_i₀]⟩⟩
        hS₀_univ hS₀_zero
  have hsq : Squarefree d := Nat.squarefree_iff_prime_squarefree.mpr fun p hp ⟨k, hk⟩ ↦
    hndvd_sq p hp ⟨p * k, by rw [hk, mul_assoc]⟩
      ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
  refine ⟨hsq, fun p hp hdvd ↦ ?_⟩
  obtain ⟨u, _, hcoset, hSc_ne, _⟩ := cyclotomic_prime_coset_nonempty hd_pos hp hdvd
    (hndvd_sq p hp hdvd) he_i₀
    (not_forall_prime_dvd_of_min_order hd_pos hp hdvd hζ he hd_min) hsumL hsubL
  let r : ι → Fin p := fun i ↦ ⟨(e i * u) % p, Nat.mod_lt _ hp.pos⟩
  have hfilt : ∀ c : Fin p, Finset.univ.filter (fun i ↦ r i = c) =
      Finset.univ.filter (fun i ↦ (e i * u) % p = c.val) := fun c ↦ by ext i; simp [r, Fin.ext_iff]
  refine ⟨r, Fin.ext (by simp [r, he_i₀]),
    fun c ↦ by rw [hfilt]; exact hSc_ne c.val c.isLt, fun c ↦ ?_⟩
  let Sc := Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c.val)
  let S0 := Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0)
  let P : Polynomial ℤ := (∑ i ∈ Sc, Polynomial.C (a i) * Polynomial.X ^ e i) -
    (∑ i ∈ S0, Polynomial.C (a i) * Polynomial.X ^ e i) * (Polynomial.X ^ (d / p)) ^ c.val
  have hPL : Polynomial.aeval ζL P = 0 := by
    simp only [P, map_sub, map_mul, map_sum, map_pow, Polynomial.aeval_X,
      eq_intCast, map_intCast, sub_eq_zero]
    exact hcoset c.val c.isLt
  have hPR : Polynomial.aeval ζ P = 0 :=
    (hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hd_pos.ne' P).mpr
      ((hζL.aeval_eq_zero_iff_cyclotomic_int_dvd hd_pos.ne' P).mp hPL)
  simp only [P, map_sub, map_mul, map_sum, map_pow, Polynomial.aeval_X,
    eq_intCast, map_intCast, sub_eq_zero] at hPR
  rw [hfilt c, hfilt ⟨0, hp.pos⟩]
  simpa only [he] using hPR

private lemma min_order_squarefree_and_prime_le {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [Fintype ι] {a : ι → ℤ} {ν : ι → R}
    (hmin : rootsOfUnity.IsMinimalVanishingSum R a ν) {i₀ : ι} (hi₀ : ν i₀ = 1)
    {d : ℕ} (hd_pos : 0 < d) {ζ : R} (hζ : IsPrimitiveRoot ζ d) {e : ι → ℕ}
    (he_lt : ∀ i, e i < d) (he : ∀ i, ν i = ζ ^ e i)
    (hd_min : ∀ d' < d, ¬ (0 < d' ∧
      ∃ ζ' : R, IsPrimitiveRoot ζ' d' ∧ ∃ e' : ι → ℕ, ∀ i, ν i = ζ' ^ e' i)) :
    Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ Fintype.card ι := by
  obtain ⟨hsq, hcos⟩ := min_order_squarefree_and_coset hmin hi₀ hd_pos hζ he_lt he hd_min
  refine ⟨hsq, fun p hp hdvd ↦ ?_⟩
  obtain ⟨r, _, hne, _⟩ := hcos p hp hdvd
  choose g hg using hne
  exact by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g fun c₁ c₂ heq ↦
      (Finset.mem_filter.mp (hg c₁)).2.symm.trans (heq ▸ (Finset.mem_filter.mp (hg c₂)).2)

end PrivateHelpers

namespace rootsOfUnity

/-- **Mann's Theorem 1 (Primorial Order Bound)**: Let $R$ be a characteristic-zero integral domain
and let $\eta : \iota \to R$ with integer weights $a : \iota \to \mathbb{Z}$ form a minimal
vanishing sum of roots of unity (`rootsOfUnity.IsMinimalVanishingSum`). Writing
$P = \mathrm{primorial}(|\iota|)$ for the product of all primes $p \le |\iota|$, every pair of
roots satisfies $\eta_i^P = \eta_{i_0}^P$. -/
theorem mann_minimalVanishingSum_pow_eq_one {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} [Fintype ι] {a : ι → ℤ} {η : ι → R}
    (hmin : IsMinimalVanishingSum R a η) (i₀ i : ι) :
    η i ^ primorial (Fintype.card ι) = η i₀ ^ primorial (Fintype.card ι) := by
  obtain ⟨n₀, hn₀_pos, hn₀_pow⟩ := hmin.2.2.1 i₀
  let u₀ : R := η i₀ ^ (n₀ - 1)
  have hu₀_mul : η i₀ * u₀ = 1 := by
    calc
      η i₀ * u₀ = η i₀ ^ (1 + (n₀ - 1)) := by rw [pow_add, pow_one]
      _ = η i₀ ^ n₀ := by congr 1; omega
      _ = 1 := hn₀_pow
  let ν : ι → R := fun j ↦ η j * u₀
  have hmin_ν : IsMinimalVanishingSum R a ν :=
    isMinimalVanishingSum_mul_rootOfUnity hmin hn₀_pos
      (by rw [← pow_mul, mul_comm, pow_mul, hn₀_pow, one_pow] : u₀ ^ n₀ = 1)
  obtain ⟨d, hd_pos, ⟨ζ, hζ, e, he_lt, he⟩, hd_min⟩ :=
    exists_min_order_of_isMinimalVanishingSum hmin_ν
  obtain ⟨hsq, hprime_le⟩ :=
    min_order_squarefree_and_prime_le hmin_ν hu₀_mul hd_pos hζ he_lt he hd_min
  have hd_dvd_P : d ∣ primorial (Fintype.card ι) := by
    have hsub : d.primeFactors ⊆ (Finset.range (Fintype.card ι + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hprime_le p hp.1 hp.2.1), hp.1⟩
    have hprod := Finset.prod_dvd_prod_of_subset d.primeFactors _ (fun p ↦ p) hsub
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at hprod
  have hνP : ν i ^ primorial (Fintype.card ι) = 1 := by
    obtain ⟨k, hk⟩ := hd_dvd_P
    rw [he i, ← pow_mul, hk, show e i * (d * k) = d * (e i * k) by ring,
      pow_mul, hζ.pow_eq_one, one_pow]
  change (η i * u₀) ^ primorial (Fintype.card ι) = 1 at hνP
  rw [mul_pow] at hνP
  calc
    η i ^ primorial (Fintype.card ι) =
        (η i ^ primorial (Fintype.card ι) * u₀ ^ primorial (Fintype.card ι)) *
          η i₀ ^ primorial (Fintype.card ι) := by
      rw [mul_assoc, ← mul_pow, mul_comm u₀, hu₀_mul, one_pow, mul_one]
    _ = η i₀ ^ primorial (Fintype.card ι) := by rw [hνP, one_mul]

/-- Field-division formulation of Mann's Theorem 1: over any characteristic-zero field $K$, if
`IsMinimalVanishingSum K a η`, then $(\eta_i / \eta_{i_0})^{|\iota|\#} = 1$ for all $i, i_0$. -/
theorem mann_minimalVanishingSum_div_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] {a : ι → ℤ} {η : ι → K}
    (hmin : IsMinimalVanishingSum K a η) (i₀ i : ι) :
    (η i / η i₀) ^ primorial (Fintype.card ι) = 1 := by
  obtain ⟨n₀, hn₀_pos, hn₀_pow⟩ := hmin.2.2.1 i₀
  have hi₀_ne : η i₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn₀_pos.ne'] at hn₀_pow
    exact zero_ne_one hn₀_pow
  rw [div_pow, mann_minimalVanishingSum_pow_eq_one hmin i₀ i, div_self]
  exact pow_ne_zero _ hi₀_ne

/-- **Mann's prime-coset equality**: if `IsMinimalVanishingSum R a η` in a characteristic-zero
integral domain `R` with `η i₀ = 1` and `p` is a prime dividing every positive common exponent
annihilating `η`, then there exist a primitive `p`-th root of unity `ω : R` and a residue map
`r : ι → Fin p` with `r i₀ = ⟨0, hp.pos⟩` such that every fiber `{i | r i = c}` is nonempty and
satisfies `∑_{r i = c} a_i η_i = (∑_{r i = 0} a_i η_i) * ω ^ c`. -/
theorem mann_minimalVanishingSum_exists_prime_coset_eq {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [Fintype ι] {a : ι → ℤ} {η : ι → R}
    (hmin : IsMinimalVanishingSum R a η) {i₀ : ι} (hi₀ : η i₀ = 1)
    {p : ℕ} (hp : p.Prime) (hp_dvd : ∀ m : ℕ, 0 < m → (∀ i, η i ^ m = 1) → p ∣ m) :
    ∃ (ω : R) (r : ι → Fin p),
      IsPrimitiveRoot ω p ∧
      r i₀ = ⟨0, hp.pos⟩ ∧
      (∀ c : Fin p, (Finset.univ.filter (fun i ↦ r i = c)).Nonempty) ∧
      ∀ c : Fin p,
        ∑ i ∈ Finset.univ.filter (fun i ↦ r i = c), (a i : R) * η i =
          (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ⟨0, hp.pos⟩), (a i : R) * η i) * ω ^ c.val := by
  classical
  obtain ⟨d, hd_pos, ⟨ζ, hζ, e, he_lt, he⟩, hd_min⟩ :=
    exists_min_order_of_isMinimalVanishingSum hmin
  obtain ⟨_, hcos⟩ := min_order_squarefree_and_coset hmin hi₀ hd_pos hζ he_lt he hd_min
  have hdvd : p ∣ d := hp_dvd d hd_pos fun i ↦ by
    rw [he i, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨r, hr0, hne, hcoset⟩ := hcos p hp hdvd
  exact ⟨ζ ^ (d / p), r, hζ.pow hd_pos (Nat.div_mul_cancel hdvd).symm, hr0, hne, hcoset⟩

/-- Product-of-primes-in-`Icc` identity for `primorial`: for every $n \in \mathbb{N}$,
`primorial n` equals $\prod_{p \in [1, n],\, p\text{ prime}} p$. -/
theorem primorial_eq_prod_Icc_filter_prime (n : ℕ) :
    primorial n = ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p := by
  rw [primorial]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨hlt, hp⟩ ↦ ⟨⟨hp.pos, Nat.lt_succ_iff.mp hlt⟩, hp⟩,
    fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le hle, hp⟩⟩

end rootsOfUnity

end MannOrderTheorem

section MannPartition

namespace rootsOfUnity

private lemma exists_partition_minimalVanishingSum_finset {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [DecidableEq ι] {a : ι → ℤ} {η : ι → R}
    (ha : ∀ i, a i ≠ 0) (hη : ∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1) :
    ∀ k : ℕ, ∀ s : Finset ι, s.card = k → ∑ i ∈ s, (a i : R) * η i = 0 →
      ∃ (parts : Finset (Finset ι)) (ζ : Finset ι → R) (ν : ι → R),
        (∀ B ∈ parts, B.Nonempty) ∧
        (parts : Set (Finset ι)).PairwiseDisjoint id ∧
        parts.biUnion id = s ∧
        ∀ B ∈ parts,
          IsMinimalVanishingSum R (fun i : B ↦ a i.val) (fun i : B ↦ ν i.val) ∧
          (∃ n : ℕ, 0 < n ∧ ζ B ^ n = 1) ∧
          (∀ i ∈ B, η i = ζ B * ν i) ∧
          (∀ i ∈ B, ν i ^ primorial B.card = 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hcard hsum
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · refine ⟨∅, fun _ ↦ 1, fun _ ↦ 1, fun _ h ↦ absurd h (Finset.notMem_empty _),
        by simp, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · by_cases hmin : IsMinimalVanishingSum R (fun i : s ↦ a i.val) (fun i : s ↦ η i.val)
      · have ⟨i₀, hi₀⟩ := hs_ne
        obtain ⟨n₀, hn₀_pos, hn₀_pow⟩ := hη i₀
        let u₀ : R := η i₀ ^ (n₀ - 1)
        have hu₀_mul : η i₀ * u₀ = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hn₀_pos, hn₀_pow]
        have hu₀_pow : u₀ ^ n₀ = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hn₀_pow, one_pow]
        let ν : ι → R := fun i ↦ η i * u₀
        have hmin_ν : IsMinimalVanishingSum R (fun i : s ↦ a i.val) (fun i : s ↦ ν i.val) :=
          isMinimalVanishingSum_mul_rootOfUnity hmin hn₀_pos hu₀_pow
        refine ⟨{s}, fun _ ↦ η i₀, ν, ?_, by simp, by simp, ?_⟩
        · intro B hB; rw [Finset.mem_singleton.mp hB]; exact hs_ne
        · intro B hB
          rcases Finset.mem_singleton.mp hB with rfl
          refine ⟨hmin_ν, ⟨n₀, hn₀_pos, hn₀_pow⟩, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
          · dsimp [ν]; rw [mul_comm (η i) u₀, ← mul_assoc, hu₀_mul, one_mul]
          · have hpow := mann_minimalVanishingSum_pow_eq_one hmin_ν ⟨i₀, hi₀⟩ ⟨i, hi⟩
            have hν_i₀ : ν i₀ = 1 := hu₀_mul
            have hcard_coe : Fintype.card B = B.card := Fintype.card_coe B
            simpa [hν_i₀, hcard_coe] using hpow
      · rw [isMinimalVanishingSum_iff] at hmin
        have h1 : Nonempty s := ⟨⟨hs_ne.choose, hs_ne.choose_spec⟩⟩
        have h2 : ∀ i : s, a i.val ≠ 0 := fun i ↦ ha i.val
        have h3 : ∀ i : s, ∃ n : ℕ, 0 < n ∧ η i.val ^ n = 1 := fun i ↦ hη i.val
        have h4 : ∑ i : s, (a i.val : R) * η i.val = 0 := by
          rwa [Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ (a i : R) * η i)]
        push Not at hmin
        obtain ⟨S_sub, hS_ne, hS_univ, hS_zero⟩ := hmin h1 h2 h3 h4
        let T : Finset ι := S_sub.image Subtype.val
        have hT_sub : T ⊆ s := Finset.image_subset_iff.mpr fun i _ ↦ i.property
        have hT_ne : T.Nonempty := hS_ne.image Subtype.val
        have hT_ssub : T ⊂ s := by
          refine ssubset_iff_subset_ne.mpr ⟨hT_sub, fun heq ↦ hS_univ ?_⟩
          ext ⟨x, hx⟩
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq ▸ hx : x ∈ T)
          exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
        have hT_sum : ∑ i ∈ T, (a i : R) * η i = 0 := by
          rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext hxy)]; exact hS_zero
        have hsT_sum : ∑ i ∈ s \ T, (a i : R) * η i = 0 := by
          have hadd := Finset.sum_sdiff hT_sub (f := fun i ↦ (a i : R) * η i)
          rw [hT_sum, hsum, add_zero] at hadd; exact hadd
        have hT_lt : T.card < k := hcard ▸ Finset.card_lt_card hT_ssub
        have hsT_lt : (s \ T).card < k := by
          have hsub := Finset.card_sdiff_add_card_eq_card hT_sub
          have hpos : 0 < T.card := hT_ne.card_pos
          omega
        obtain ⟨P₁, ζ₁, ν₁, hP₁_ne, hP₁_disj, hP₁_union, hP₁_prop⟩ :=
          ih T.card hT_lt T rfl hT_sum
        obtain ⟨P₂, ζ₂, ν₂, hP₂_ne, hP₂_disj, hP₂_union, hP₂_prop⟩ :=
          ih (s \ T).card hsT_lt (s \ T) rfl hsT_sum
        have hB₁_sub : ∀ B ∈ P₁, B ⊆ T := fun B hB ↦
          hP₁_union ▸ Finset.subset_biUnion_of_mem id hB
        have hB₂_sub : ∀ B ∈ P₂, B ⊆ s \ T := fun B hB ↦
          hP₂_union ▸ Finset.subset_biUnion_of_mem id hB
        have hB₂_not_sub : ∀ B ∈ P₂, ¬ B ⊆ T := fun B hB hBT ↦ by
          obtain ⟨x, hx⟩ := hP₂_ne B hB
          exact (Finset.mem_sdiff.mp (hB₂_sub B hB hx)).2 (hBT hx)
        refine ⟨P₁ ∪ P₂, fun B ↦ if B ⊆ T then ζ₁ B else ζ₂ B,
          fun i ↦ if i ∈ T then ν₁ i else ν₂ i, ?_, ?_, ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_union.mp hB with h1' | h2'
          · exact hP₁_ne B h1'
          · exact hP₂_ne B h2'
        · intro B₁ hB₁ B₂ hB₂ hne
          rcases Finset.mem_union.mp hB₁ with h1a | h1b <;>
            rcases Finset.mem_union.mp hB₂ with h2a | h2b
          · exact hP₁_disj h1a h2a hne
          · exact Disjoint.mono (hB₁_sub B₁ h1a) (hB₂_sub B₂ h2b) disjoint_sdiff_self_right
          · exact Disjoint.mono (hB₂_sub B₁ h1b) (hB₁_sub B₂ h2a) disjoint_sdiff_self_left
          · exact hP₂_disj h1b h2b hne
        · rw [Finset.union_biUnion, hP₁_union, hP₂_union]
          exact Finset.union_sdiff_of_subset hT_sub
        · intro B hB
          rcases Finset.mem_union.mp hB with h1' | h2'
          · obtain ⟨hminB, hζB, hηB, hνB⟩ := hP₁_prop B h1'
            have hBT : B ⊆ T := hB₁_sub B h1'
            have heq_ν : (fun i : B ↦ if i.val ∈ T then ν₁ i.val else ν₂ i.val) =
                (fun i : B ↦ ν₁ i.val) := by ext i; simp [hBT i.property]
            refine ⟨heq_ν ▸ hminB, by simp [hBT, hζB],
              fun i hi ↦ by simp [hBT, hBT hi, hηB i hi],
              fun i hi ↦ by simp [hBT hi, hνB i hi]⟩
          · obtain ⟨hminB, hζB, hηB, hνB⟩ := hP₂_prop B h2'
            have hBT : ¬ B ⊆ T := hB₂_not_sub B h2'
            have hnot_mem : ∀ i ∈ B, i ∉ T := fun i hi ↦
              (Finset.mem_sdiff.mp (hB₂_sub B h2' hi)).2
            have heq_ν : (fun i : B ↦ if i.val ∈ T then ν₁ i.val else ν₂ i.val) =
                (fun i : B ↦ ν₂ i.val) := by ext i; simp [hnot_mem i.val i.property]
            refine ⟨heq_ν ▸ hminB, by simp [hBT, hζB],
              fun i hi ↦ by simp [hBT, hnot_mem i hi, hηB i hi],
              fun i hi ↦ by simp [hnot_mem i hi, hνB i hi]⟩

/-- **Mann's Corollary 1.1 (Minimal Block Decomposition)**: Every vanishing $\mathbb{Z}$-linear
combination $\sum_i a_i \eta_i = 0$ of roots of unity in a characteristic-zero integral domain $R$
with $a_i \ne 0$ admits a partition `parts` of `Finset.univ` into nonempty blocks $B$, together
with roots of unity $\zeta_B$ and $\nu_i$ such that $\eta_i = \zeta_B \nu_i$ on $B$, each block
$(a|_B, \nu|_B)$ is a minimal vanishing sum, and every $\nu_i$ is a `primorial P_max`-th root of
unity where `P_max = parts.sup Finset.card` is the maximum block cardinality. -/
theorem exists_partition_minimalVanishingSum {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℤ} {η : ι → R}
    (ha : ∀ i, a i ≠ 0) (hη : ∀ i, ∃ n : ℕ, 0 < n ∧ η i ^ n = 1)
    (hsum : ∑ i, (a i : R) * η i = 0) :
    ∃ (parts : Finset (Finset ι)) (ζ : Finset ι → R) (ν : ι → R),
      (∀ B ∈ parts, B.Nonempty) ∧
      (parts : Set (Finset ι)).PairwiseDisjoint id ∧
      parts.biUnion id = Finset.univ ∧
      ∀ B ∈ parts,
        IsMinimalVanishingSum R (fun i : B ↦ a i.val) (fun i : B ↦ ν i.val) ∧
        (∃ n : ℕ, 0 < n ∧ ζ B ^ n = 1) ∧
        (∀ i ∈ B, η i = ζ B * ν i) ∧
        (∀ i ∈ B, ν i ^ primorial (parts.sup Finset.card) = 1) := by
  obtain ⟨parts, ζ, ν, hne, hdisj, hunion, hprop⟩ :=
    exists_partition_minimalVanishingSum_finset ha hη (Finset.univ : Finset ι).card
      Finset.univ rfl hsum
  refine ⟨parts, ζ, ν, hne, hdisj, hunion, fun B hB ↦ ?_⟩
  obtain ⟨hminB, hζB, hηB, hνB⟩ := hprop B hB
  refine ⟨hminB, hζB, hηB, fun i hi ↦ ?_⟩
  obtain ⟨k, hk⟩ := primorial_dvd_primorial (Finset.le_sup hB)
  rw [hk, pow_mul, hνB i hi, one_pow]

end rootsOfUnity

end MannPartition

section LengthFourAndSix

namespace Complex

/-- Any four unit-modulus complex numbers $z_0, z_1, z_2, z_3 \in \mathbb{C}$ satisfying
$z_0 + z_1 + z_2 + z_3 = 0$ split into two cancelling antipodal pairs. -/
theorem eq_neg_or_of_sum_four_eq_zero_of_norm_eq_one {z₀ z₁ z₂ z₃ : ℂ}
    (h₀ : ‖z₀‖ = 1) (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = 1)
    (hsum : z₀ + z₁ + z₂ + z₃ = 0) :
    (z₀ + z₁ = 0 ∧ z₂ + z₃ = 0) ∨
    (z₀ + z₂ = 0 ∧ z₁ + z₃ = 0) ∨
    (z₀ + z₃ = 0 ∧ z₁ + z₂ = 0) := by
  have hc₀ : z₀ * starRingEnd ℂ z₀ = 1 := by simp [mul_conj', h₀]
  have hc₁ : z₁ * starRingEnd ℂ z₁ = 1 := by simp [mul_conj', h₁]
  have hc₂ : z₂ * starRingEnd ℂ z₂ = 1 := by simp [mul_conj', h₂]
  have hc₃ : z₃ * starRingEnd ℂ z₃ = 1 := by simp [mul_conj', h₃]
  have hconj : starRingEnd ℂ z₀ + starRingEnd ℂ z₁ + starRingEnd ℂ z₂ + starRingEnd ℂ z₃ = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hsym3 : z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃ = 0 := by
    have heq : z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃ =
        (z₀ * z₁ * z₂) * (z₃ * starRingEnd ℂ z₃) + (z₀ * z₁ * z₃) * (z₂ * starRingEnd ℂ z₂) +
          (z₀ * z₂ * z₃) * (z₁ * starRingEnd ℂ z₁) +
          (z₁ * z₂ * z₃) * (z₀ * starRingEnd ℂ z₀) := by
      rw [hc₀, hc₁, hc₂, hc₃, mul_one, mul_one, mul_one, mul_one]
    have hfac : (z₀ * z₁ * z₂ * z₃) *
        (starRingEnd ℂ z₀ + starRingEnd ℂ z₁ + starRingEnd ℂ z₂ + starRingEnd ℂ z₃) =
        z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃ := by
      rw [heq]; ring
    rw [← hfac, hconj, mul_zero]
  have hprod : (z₀ + z₁) * (z₀ + z₂) * (z₀ + z₃) = 0 := by
    rw [show (z₀ + z₁) * (z₀ + z₂) * (z₀ + z₃) = z₀ ^ 2 * (z₀ + z₁ + z₂ + z₃) +
        (z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃) by ring,
      hsum, hsym3, mul_zero, zero_add]
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h01 | h02
    · exact Or.inl ⟨h01, by linear_combination hsum - h01⟩
    · exact Or.inr (Or.inl ⟨h02, by linear_combination hsum - h02⟩)
  · exact Or.inr (Or.inr ⟨h3, by linear_combination hsum - h3⟩)

end Complex

namespace rootsOfUnity

/-- No unit-coefficient minimal vanishing sum of roots of unity of length $4$ exists in any
characteristic-zero integral domain $R$. -/
theorem not_minimalVanishingSum_unit_four {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 4) (η : ι → R) :
    ¬ IsMinimalVanishingSum R (fun _ ↦ (1 : ℤ)) η := by
  classical
  intro hmin
  obtain ⟨_, _, hη, hsumR, hsub⟩ := hmin
  choose n hn_pos hn_pow using hη
  let N : ℕ := ∏ i : ι, n i
  have hN_pos : 0 < N := Finset.prod_pos fun i _ ↦ hn_pos i
  have hηN : ∀ i, η i ^ N = 1 := fun i ↦ by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [show N = n i * k from hk, pow_mul, hn_pow i, one_pow]
  obtain ⟨d, hd_ne, _, ζ, hζ, hpow⟩ :=
    exists_isPrimitiveRoot_dvd_of_pow_eq_one (R := R) hN_pos.ne'
  choose e _ he using fun i ↦ hpow (η i) (hηN i)
  let ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζC : IsPrimitiveRoot ζC d := Complex.isPrimitiveRoot_exp d hd_ne
  have hsumC : ∑ i : ι, ((1 : ℤ) : ℂ) * ζC ^ e i = 0 := by
    rw [← sum_intCast_mul_pow_eq_zero_iff hd_ne hζ hζC Finset.univ (fun _ ↦ 1) e]
    simpa [← he] using hsumR
  let equiv : Fin 4 ≃ ι := (finCongr hcard.symm).trans (Fintype.equivFin ι).symm
  let z : Fin 4 → ℂ := fun k ↦ ζC ^ e (equiv k)
  have hz_norm : ∀ k : Fin 4, ‖z k‖ = 1 := fun k ↦ by
    refine Complex.norm_eq_one_of_pow_eq_one ?_ hd_ne
    dsimp [z]; rw [← pow_mul, mul_comm, pow_mul, hζC.pow_eq_one, one_pow]
  have hz_sum : z 0 + z 1 + z 2 + z 3 = 0 := by
    have heqv := equiv.sum_comp (fun i ↦ ((1 : ℤ) : ℂ) * ζC ^ e i)
    simp only [Int.cast_one, one_mul] at heqv hsumC
    rw [hsumC] at heqv
    simpa [Fin.sum_univ_four, z, add_assoc] using heqv
  have hsplit := Complex.eq_neg_or_of_sum_four_eq_zero_of_norm_eq_one
    (hz_norm 0) (hz_norm 1) (hz_norm 2) (hz_norm 3) hz_sum
  have hpair : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → z k₁ + z k₂ = 0 → False := fun k₁ k₂ hk hpairC ↦ by
    let S : Finset ι := {equiv k₁, equiv k₂}
    have hS_ne : S.Nonempty := ⟨equiv k₁, by simp [S]⟩
    have hS_card : S.card = 2 := Finset.card_pair (fun heq ↦ hk (equiv.injective heq))
    have hS_univ : S ≠ Finset.univ := fun heq ↦ by
      have hc := congrArg Finset.card heq; rw [hS_card, Finset.card_univ, hcard] at hc; omega
    have hS_zeroC : ∑ i ∈ S, ((1 : ℤ) : ℂ) * ζC ^ e i = 0 := by
      rw [Finset.sum_pair (fun heq ↦ hk (equiv.injective heq))]; simpa [z] using hpairC
    have hS_zeroR : ∑ i ∈ S, ((1 : ℤ) : R) * η i = 0 := by
      have htr := (sum_intCast_mul_pow_eq_zero_iff hd_ne hζ hζC S (fun _ ↦ 1) e).mpr hS_zeroC
      simpa [← he] using htr
    exact hsub S hS_ne hS_univ hS_zeroR
  rcases hsplit with ⟨h01, _⟩ | ⟨h02, _⟩ | ⟨h03, _⟩
  · exact hpair 0 1 (by decide) h01
  · exact hpair 0 2 (by decide) h02
  · exact hpair 0 3 (by decide) h03

private lemma unit_six_coset_setup {d p : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd_pos : 0 < d) (hp : p.Prime)
    (hdvd : p ∣ d) (hpm : ¬ p ∣ d / p) {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 6)
    {i₀ i₁ : ι} (hi_ne : i₀ ≠ i₁) (e : ι → ℕ) (he_i₀ : e i₀ = 0) (he_i₁ : e i₁ = 0)
    (hnot_all_dvd : ¬ ∀ i : ι, p ∣ e i)
    (hsumL : ∑ i : ι, ((1 : ℤ) : CyclotomicField d ℚ) *
      (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0)
    (hsubL : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      ∑ i ∈ S, ((1 : ℤ) : CyclotomicField d ℚ) *
        (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i ≠ 0) :
    ∃ u : ℕ, ((d / p) * u) % p = 1 ∧
      (∀ c < p,
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c),
            (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i =
          (∑ i ∈ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0),
            (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i) *
            ((IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ (d / p)) ^ c) ∧
      2 ≤ (Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0)).card ∧
      (∀ c < p, 1 ≤ (Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c)).card) ∧
      ∑ c ∈ Finset.range p,
        (Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c)).card = 6 ∧
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = 0),
        (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i ≠ 0 := by
  classical
  obtain ⟨u, hu, hcoset, hSc_ne, hS0_ne⟩ := cyclotomic_prime_coset_nonempty (a := fun _ ↦ 1)
    hd_pos hp hdvd hpm he_i₀ hnot_all_dvd hsumL hsubL
  let S : ℕ → Finset ι := fun c ↦ Finset.univ.filter (fun i : ι ↦ (e i * u) % p = c)
  have hS0_ge : 2 ≤ (S 0).card := by
    have hsub : {i₀, i₁} ⊆ S 0 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [he_i₀]⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [Finset.mem_singleton.mp hx1, he_i₁]⟩
    simpa [Finset.card_pair hi_ne] using Finset.card_le_card hsub
  have hsum_cards : ∑ c ∈ Finset.range p, (S c).card = 6 := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.range p).biUnion S = Finset.univ := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        exact ⟨(e i * u) % p, Nat.mod_lt _ hp.pos, rfl⟩
      rw [hun, Finset.card_univ, hcard]
    · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      exact fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  exact ⟨u, hu, fun c hc ↦ by simpa using hcoset c hc, hS0_ge,
    fun c hc ↦ (hSc_ne c hc).card_pos, hsum_cards, by simpa using hS0_ne⟩

private lemma unit_six_case_p_five {d : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd_pos : 0 < d) (hdvd5 : 5 ∣ d)
    (hpm5 : ¬ 5 ∣ d / 5) {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 6) {i₀ i₁ : ι}
    (hi_ne : i₀ ≠ i₁) (e : ι → ℕ) (he_i₀ : e i₀ = 0) (he_i₁ : e i₁ = 0)
    (hnot_all_dvd : ¬ ∀ i : ι, 5 ∣ e i)
    (hsumL : ∑ i : ι, ((1 : ℤ) : CyclotomicField d ℚ) *
      (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0)
    (hsubL : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      ∑ i ∈ S, ((1 : ℤ) : CyclotomicField d ℚ) *
        (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i ≠ 0) :
    False := by
  classical
  let ζL := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζL : IsPrimitiveRoot ζL d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  obtain ⟨u, _, hcoset, hS0_ge, hc_ge1, hsum_cards, _⟩ :=
    unit_six_coset_setup hd_pos Nat.prime_five hdvd5 hpm5 hcard hi_ne e he_i₀ he_i₁
      hnot_all_dvd hsumL hsubL
  let S : ℕ → Finset ι := fun c ↦ Finset.univ.filter (fun i : ι ↦ (e i * u) % 5 = c)
  have hsplit5 : (S 0).card + (S 1).card + (S 2).card + (S 3).card + (S 4).card = 6 := by
    change ∑ c ∈ Finset.range 5, (S c).card = 6 at hsum_cards
    simpa [Finset.sum_range_succ, add_assoc] using hsum_cards
  have h0_ge : 2 ≤ (S 0).card := hS0_ge
  have h1_ge : 1 ≤ (S 1).card := hc_ge1 1 (by decide)
  have h2_ge : 1 ≤ (S 2).card := hc_ge1 2 (by decide)
  have h3_ge : 1 ≤ (S 3).card := hc_ge1 3 (by decide)
  have h4_ge : 1 ≤ (S 4).card := hc_ge1 4 (by decide)
  have hS0_eq2 : (S 0).card = 2 := by omega
  have hS1_eq1 : (S 1).card = 1 := by omega
  have hi₀_mem : i₀ ∈ S 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [he_i₀]⟩
  have hi₁_mem : i₁ ∈ S 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by simp [he_i₁]⟩
  have hS0_eq : S 0 = {i₀, i₁} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [hS0_eq2, Finset.card_pair hi_ne])).symm
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hi₀_mem
    · exact (Finset.mem_singleton.mp hx1) ▸ hi₁_mem
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS1_eq1
  have hc1 := hcoset 1 (by decide)
  change ∑ i ∈ S 1, ζL ^ e i = (∑ i ∈ S 0, ζL ^ e i) * (ζL ^ (d / 5)) ^ 1 at hc1
  rw [hj, Finset.sum_singleton, hS0_eq, Finset.sum_pair hi_ne, he_i₀, he_i₁] at hc1
  simp only [pow_zero, pow_one] at hc1
  have hpow_d : (ζL ^ e j) ^ d = ((1 + 1 : CyclotomicField d ℚ) * (ζL ^ (d / 5))) ^ d :=
    congrArg (· ^ d) hc1
  have hLHS : (ζL ^ e j) ^ d = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζL.pow_eq_one, one_pow]
  have hRHS : ((1 + 1 : CyclotomicField d ℚ) * (ζL ^ (d / 5))) ^ d =
      (2 : CyclotomicField d ℚ) ^ d := by
    rw [mul_pow, ← pow_mul, mul_comm (d / 5) d, pow_mul, hζL.pow_eq_one, one_pow, mul_one]
    norm_num
  rw [hLHS, hRHS] at hpow_d
  have h2d_gt : (1 : ℕ) < 2 ^ d := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
    omega
  exact h2d_gt.ne' (Nat.cast_injective (by push_cast; exact hpow_d.symm :
    ((2 ^ d : ℕ) : CyclotomicField d ℚ) = ((1 : ℕ) : CyclotomicField d ℚ)))

private lemma unit_six_case_three_or_six {d : ℕ} [NeZero d]
    [IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ)] (hd_pos : 0 < d) (hd36 : d = 3 ∨ d = 6)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 6) {i₀ i₁ : ι} (hi_ne : i₀ ≠ i₁)
    (e : ι → ℕ) (he_i₀ : e i₀ = 0) (he_i₁ : e i₁ = 0)
    (hnot_all_dvd : ¬ ∀ i : ι, 3 ∣ e i)
    (hsumL : ∑ i : ι, ((1 : ℤ) : CyclotomicField d ℚ) *
      (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i = 0)
    (hsubL : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      ∑ i ∈ S, ((1 : ℤ) : CyclotomicField d ℚ) *
        (IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)) ^ e i ≠ 0) :
    False := by
  classical
  let ζL := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζL : IsPrimitiveRoot ζL d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have hdvd3 : 3 ∣ d := by rcases hd36 with rfl | rfl <;> norm_num
  have hpm3 : ¬ 3 ∣ d / 3 := by rcases hd36 with rfl | rfl <;> norm_num
  set m := d / 3
  have hm12 : m = 1 ∨ m = 2 := by rcases hd36 with rfl | rfl <;> [left; right] <;> decide
  have hm_mul : m * 3 = d := Nat.div_mul_cancel hdvd3
  have hω : IsPrimitiveRoot (ζL ^ m) 3 := hζL.pow hd_pos hm_mul.symm
  have hω_sum : (1 : CyclotomicField d ℚ) + ζL ^ m + (ζL ^ m) ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hω.geom_sum_eq_zero (by decide : 1 < 3)
  obtain ⟨u, hu, hcoset, hS0_ge, hc_ge1, hsum_cards, _⟩ :=
    unit_six_coset_setup hd_pos Nat.prime_three hdvd3 hpm3 hcard hi_ne e he_i₀ he_i₁
      hnot_all_dvd hsumL hsubL
  let S : ℕ → Finset ι := fun c ↦ Finset.univ.filter (fun i : ι ↦ (e i * u) % 3 = c)
  have hsum3 : (S 0).card + (S 1).card + (S 2).card = 6 := by
    change ∑ c ∈ Finset.range 3, (S c).card = 6 at hsum_cards
    simpa [Finset.sum_range_succ, add_assoc] using hsum_cards
  have hfactor : ∀ c < 3, ∀ i ∈ S c,
      ∃ sgn : ℤ, (sgn = 1 ∨ (m = 2 ∧ sgn = -1)) ∧
        ζL ^ e i = (sgn : CyclotomicField d ℚ) * (ζL ^ m) ^ c := by
    intro c _ i hi
    have hr : (e i * u) % 3 = c := (Finset.mem_filter.mp hi).2
    have h1 : (m * c) % 3 = e i % 3 := by
      calc
        (m * c) % 3 = (m * ((e i * u) % 3)) % 3 := by rw [hr]
        _ = (m * (e i * u)) % 3 := Nat.mul_mod_mod m (e i * u) 3
        _ = ((m * u) * e i) % 3 := by ring_nf
        _ = (((m * u) % 3) * (e i % 3)) % 3 := Nat.mul_mod (m * u) (e i) 3
        _ = e i % 3 := by rw [hu]; simp
    have hmodZ : ((m * c : ℕ) : ℤ) % 3 = (e i : ℤ) % 3 := by exact_mod_cast h1
    push_cast at hmodZ
    have hmod_sub : ((e i : ℤ) - (m : ℤ) * (c : ℤ)) % (3 : ℤ) = 0 := by
      rw [Int.sub_emod, ← hmodZ, sub_self, Int.zero_emod]
    have hdvd_int : (3 : ℤ) ∣ (e i : ℤ) - (m : ℤ) * (c : ℤ) :=
      Int.dvd_of_emod_eq_zero hmod_sub
    let q : ℤ := ((e i : ℤ) - (m : ℤ) * (c : ℤ)) / (3 : ℤ)
    have he_eq : (e i : ℤ) = (m : ℤ) * (c : ℤ) + (3 : ℤ) * q := by
      linarith [Int.mul_ediv_cancel' hdvd_int]
    have hζ_eq : ζL ^ e i = (ζL ^ 3) ^ q * (ζL ^ m) ^ c := by
      rw [← zpow_natCast ζL (e i), ← zpow_natCast ζL 3, ← zpow_natCast ζL m,
        ← zpow_natCast (ζL ^ (m : ℤ)) c, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ (hζL.ne_zero hd_pos.ne')]
      congr 1
      push_cast
      linarith [he_eq]
    rcases hm12 with hm1 | hm2
    · have hd3 : d = 3 := by rw [← hm_mul, hm1, one_mul]
      have hζ3 : ζL ^ 3 = 1 := by rw [← hd3, hζL.pow_eq_one]
      exact ⟨1, Or.inl rfl, by rw [hζ_eq, hζ3, one_zpow, Int.cast_one]⟩
    · have hd6 : d = 6 := by rw [← hm_mul, hm2]
      have hζ3_neg : ζL ^ 3 = -1 :=
        (hζL.pow hd_pos (by rw [hd6] : d = 3 * 2)).eq_neg_one_of_two_right
      rw [hζ3_neg] at hζ_eq
      rcases Int.even_or_odd q with hq | hq
      · exact ⟨1, Or.inl rfl, by rw [hζ_eq, hq.neg_one_zpow, Int.cast_one]⟩
      · exact ⟨-1, Or.inr ⟨hm2, rfl⟩, by rw [hζ_eq, hq.neg_one_zpow, Int.cast_neg, Int.cast_one]⟩
  have hcoset_sgn : ∀ c < 3, ∃ b : ℤ,
      ∑ i ∈ S c, ζL ^ e i = (b : CyclotomicField d ℚ) * (ζL ^ m) ^ c ∧
      2 ∣ b - ((S c).card : ℤ) := fun c hc ↦ by
    choose sgn hsgn_prop hsgn_eq using fun i : {x // x ∈ S c} ↦ hfactor c hc i.val i.property
    refine ⟨∑ i : {x // x ∈ S c}, sgn i, ?_, ?_⟩
    · calc
        ∑ i ∈ S c, ζL ^ e i = ∑ i : {x // x ∈ S c}, ζL ^ e i.val := by
          rw [← Finset.sum_attach (S c) (fun i ↦ ζL ^ e i), Finset.univ_eq_attach]
        _ = ∑ i : {x // x ∈ S c}, (sgn i : CyclotomicField d ℚ) * (ζL ^ m) ^ c :=
          Finset.sum_congr rfl fun i _ ↦ hsgn_eq i
        _ = (∑ i : {x // x ∈ S c}, (sgn i : CyclotomicField d ℚ)) * (ζL ^ m) ^ c :=
          (Finset.sum_mul _ _ _).symm
        _ = ((∑ i : {x // x ∈ S c}, sgn i : ℤ) : CyclotomicField d ℚ) * (ζL ^ m) ^ c := by
          push_cast; rfl
    · have hdiff : (∑ i : {x // x ∈ S c}, sgn i) - ((S c).card : ℤ) =
          ∑ i : {x // x ∈ S c}, (sgn i - 1) := by simp [Finset.sum_sub_distrib]
      rw [hdiff]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rcases hsgn_prop i with h | ⟨_, h⟩ <;> simp [h]
  obtain ⟨b₀, hb₀_sum, hb₀_par⟩ := hcoset_sgn 0 (by decide)
  obtain ⟨b₁, hb₁_sum, hb₁_par⟩ := hcoset_sgn 1 (by decide)
  obtain ⟨b₂, hb₂_sum, hb₂_par⟩ := hcoset_sgn 2 (by decide)
  have hω1_ne : (ζL ^ m) ^ 1 ≠ 0 := pow_ne_zero 1 (pow_ne_zero m (hζL.ne_zero hd_pos.ne'))
  have hω2_ne : (ζL ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero m (hζL.ne_zero hd_pos.ne'))
  have hb1_eq : b₁ = b₀ := by
    have hc1 := hcoset 1 (by decide)
    change ∑ i ∈ S 1, ζL ^ e i = (∑ i ∈ S 0, ζL ^ e i) * (ζL ^ m) ^ 1 at hc1
    rw [hb₁_sum, hb₀_sum, pow_zero, mul_one] at hc1
    exact Int.cast_injective (mul_right_cancel₀ hω1_ne hc1)
  have hb2_eq : b₂ = b₀ := by
    have hc2 := hcoset 2 (by decide)
    change ∑ i ∈ S 2, ζL ^ e i = (∑ i ∈ S 0, ζL ^ e i) * (ζL ^ m) ^ 2 at hc2
    rw [hb₂_sum, hb₀_sum, pow_zero, mul_one] at hc2
    exact Int.cast_injective (mul_right_cancel₀ hω2_ne hc2)
  have hpar01 : 2 ∣ ((S 0).card : ℤ) - ((S 1).card : ℤ) := by
    have h := dvd_sub hb₀_par hb₁_par; rw [hb1_eq] at h; convert h.neg_right using 1; ring
  have hpar02 : 2 ∣ ((S 0).card : ℤ) - ((S 2).card : ℤ) := by
    have h := dvd_sub hb₀_par hb₂_par; rw [hb2_eq] at h; convert h.neg_right using 1; ring
  have hS0_ge' : 2 ≤ (S 0).card := hS0_ge
  have hS1_ge : 1 ≤ (S 1).card := hc_ge1 1 (by decide)
  have hS2_ge : 1 ≤ (S 2).card := hc_ge1 2 (by decide)
  have hS012 : (S 0).card = 2 ∧ (S 1).card = 2 ∧ (S 2).card = 2 := by
    obtain ⟨k₁, hk₁⟩ := hpar01
    obtain ⟨k₂, hk₂⟩ := hpar02
    change ((S 0).card : ℤ) - ((S 1).card : ℤ) = 2 * k₁ at hk₁
    change ((S 0).card : ℤ) - ((S 2).card : ℤ) = 2 * k₂ at hk₂
    omega
  have hi₀_mem : i₀ ∈ S 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [he_i₀]⟩
  have hi₁_mem : i₁ ∈ S 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by simp [he_i₁]⟩
  have hS0_eq : S 0 = {i₀, i₁} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [hS012.1, Finset.card_pair hi_ne])).symm
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hi₀_mem
    · exact (Finset.mem_singleton.mp hx1) ▸ hi₁_mem
  have hb₀_val : b₀ = 2 := by
    have hsum0 : ∑ i ∈ S 0, ζL ^ e i = 2 := by
      rw [hS0_eq, Finset.sum_pair hi_ne, he_i₀, he_i₁]; norm_num
    rw [hb₀_sum, pow_zero, mul_one] at hsum0
    exact Int.cast_injective (by simpa using hsum0)
  obtain ⟨j₁, j₂, hj_ne, hS1_eq⟩ := Finset.card_eq_two.mp hS012.2.1
  obtain ⟨k₁, k₂, hk_ne, hS2_eq⟩ := Finset.card_eq_two.mp hS012.2.2
  have hj_mem1 : j₁ ∈ S 1 := hS1_eq ▸ Finset.mem_insert_self j₁ {j₂}
  have hj_mem2 : j₂ ∈ S 1 := hS1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
  have hk_mem1 : k₁ ∈ S 2 := hS2_eq ▸ Finset.mem_insert_self k₁ {k₂}
  have hk_mem2 : k₂ ∈ S 2 := hS2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂)
  obtain ⟨sj1, hsj1_prop, hsj1_eq⟩ := hfactor 1 (by decide) j₁ hj_mem1
  obtain ⟨sj2, hsj2_prop, hsj2_eq⟩ := hfactor 1 (by decide) j₂ hj_mem2
  obtain ⟨sk1, hsk1_prop, hsk1_eq⟩ := hfactor 2 (by decide) k₁ hk_mem1
  obtain ⟨sk2, hsk2_prop, hsk2_eq⟩ := hfactor 2 (by decide) k₂ hk_mem2
  have hsj1_pos : sj1 = 1 := by
    have h1 := hb₁_sum
    rw [hS1_eq, Finset.sum_pair hj_ne, hsj1_eq, hsj2_eq, hb1_eq, hb₀_val, ← add_mul] at h1
    have h1' := mul_right_cancel₀ hω1_ne h1
    have hint : (sj1 + sj2 : ℤ) = 2 :=
      Int.cast_injective (α := CyclotomicField d ℚ) (by simpa using h1')
    rcases hsj1_prop with h | ⟨_, h⟩ <;> rcases hsj2_prop with h' | ⟨_, h'⟩ <;> omega
  have hsk1_pos : sk1 = 1 := by
    have h2 := hb₂_sum
    rw [hS2_eq, Finset.sum_pair hk_ne, hsk1_eq, hsk2_eq, hb2_eq, hb₀_val, ← add_mul] at h2
    have h2' := mul_right_cancel₀ hω2_ne h2
    have hint : (sk1 + sk2 : ℤ) = 2 :=
      Int.cast_injective (α := CyclotomicField d ℚ) (by simpa using h2')
    rcases hsk1_prop with h | ⟨_, h⟩ <;> rcases hsk2_prop with h' | ⟨_, h'⟩ <;> omega
  have hij : i₀ ≠ j₁ := fun h ↦ by
    have h0 := (Finset.mem_filter.mp hi₀_mem).2
    have h1 := (Finset.mem_filter.mp hj_mem1).2; rw [h] at h0; omega
  have hik : i₀ ≠ k₁ := fun h ↦ by
    have h0 := (Finset.mem_filter.mp hi₀_mem).2
    have h2 := (Finset.mem_filter.mp hk_mem1).2; rw [h] at h0; omega
  have hjk : j₁ ≠ k₁ := fun h ↦ by
    have h1 := (Finset.mem_filter.mp hj_mem1).2
    have h2 := (Finset.mem_filter.mp hk_mem1).2; rw [h] at h1; omega
  let T : Finset ι := {i₀, j₁, k₁}
  have hT_ne : T.Nonempty := ⟨i₀, by simp [T]⟩
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hT_univ : T ≠ Finset.univ := fun heq ↦ by
    have hc := congrArg Finset.card heq; rw [hT_card, Finset.card_univ, hcard] at hc; omega
  have hT_sum : ∑ i ∈ T, ((1 : ℤ) : CyclotomicField d ℚ) * ζL ^ e i = 0 := by
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    simp only [Int.cast_one, one_mul]
    rw [he_i₀, pow_zero, hsj1_eq, hsj1_pos, Int.cast_one, one_mul, pow_one,
      hsk1_eq, hsk1_pos, Int.cast_one, one_mul, ← add_assoc]
    exact hω_sum
  exact hsubL T hT_ne hT_univ hT_sum

/-- No unit-coefficient minimal vanishing sum of roots of unity of length $6$ in any
characteristic-zero integral domain $R$ can have a repeated root; equivalently, $\eta$ is
injective. -/
theorem not_minimalVanishingSum_unit_six_repeated {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 6) {η : ι → R}
    (hmin : IsMinimalVanishingSum R (fun _ ↦ (1 : ℤ)) η) :
    Function.Injective η := by
  classical
  by_contra hnot_inj
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i₀, i₁, heq_i, hi_ne⟩ := hnot_inj
  obtain ⟨n₀, hn₀_pos, hn₀_pow⟩ := hmin.2.2.1 i₀
  let u₀ : R := η i₀ ^ (n₀ - 1)
  have hu₀_mul : η i₀ * u₀ = 1 := by
    calc
      η i₀ * u₀ = η i₀ ^ (1 + (n₀ - 1)) := by rw [pow_add, pow_one]
      _ = η i₀ ^ n₀ := by congr 1; omega
      _ = 1 := hn₀_pow
  let ν : ι → R := fun i ↦ η i * u₀
  have hmin_ν : IsMinimalVanishingSum R (fun _ ↦ (1 : ℤ)) ν :=
    isMinimalVanishingSum_mul_rootOfUnity hmin hn₀_pos
      (by rw [← pow_mul, mul_comm, pow_mul, hn₀_pow, one_pow] : u₀ ^ n₀ = 1)
  have hν_i₀ : ν i₀ = 1 := hu₀_mul
  have hν_i₁ : ν i₁ = 1 := by dsimp [ν]; rw [← heq_i, hu₀_mul]
  obtain ⟨d, hd_pos, ⟨ζ, hζ, e, he_lt, he⟩, hd_min⟩ :=
    exists_min_order_of_isMinimalVanishingSum hmin_ν
  obtain ⟨hsq, hprime_le⟩ :=
    min_order_squarefree_and_prime_le hmin_ν hν_i₀ hd_pos hζ he_lt he hd_min
  have he_i₀ : e i₀ = 0 := by
    by_contra hne
    exact absurd ((hζ.pow_eq_one_iff_dvd (e i₀)).mp ((he i₀).symm.trans hν_i₀))
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (he_lt i₀))
  have he_i₁ : e i₁ = 0 := by
    by_contra hne
    exact absurd ((hζ.pow_eq_one_iff_dvd (e i₁)).mp ((he i₁).symm.trans hν_i₁))
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (he_lt i₁))
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  let ζL := IsCyclotomicExtension.zeta d ℚ (CyclotomicField d ℚ)
  have hζL : IsPrimitiveRoot ζL d := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  have hsumL : ∑ i : ι, ((1 : ℤ) : CyclotomicField d ℚ) * ζL ^ e i = 0 := by
    rw [← sum_intCast_mul_pow_eq_zero_iff hd_pos.ne' hζ hζL Finset.univ (fun _ ↦ 1) e]
    simpa [← he] using hmin_ν.2.2.2.1
  have hsubL : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      ∑ i ∈ S, ((1 : ℤ) : CyclotomicField d ℚ) * ζL ^ e i ≠ 0 := by
    intro S hSne hSuniv
    rw [ne_eq, ← sum_intCast_mul_pow_eq_zero_iff hd_pos.ne' hζ hζL S (fun _ ↦ 1) e]
    have := hmin_ν.2.2.2.2 S hSne hSuniv
    simpa [← he] using this
  have hnot_5 : ¬ 5 ∣ d := fun hdvd5 ↦ by
    have hpm5 : ¬ 5 ∣ d / 5 := fun ⟨k, hk⟩ ↦ by
      have hsq5 : 5 * 5 ∣ d := ⟨k, by rw [← Nat.div_mul_cancel hdvd5, hk]; ring⟩
      exact Nat.prime_five.ne_one (Nat.isUnit_iff.mp (hsq 5 hsq5))
    have hnot_all_5 : ¬ ∀ i : ι, 5 ∣ e i :=
      not_forall_prime_dvd_of_min_order hd_pos Nat.prime_five hdvd5 hζ he hd_min
    exact unit_six_case_p_five hd_pos hdvd5 hpm5 hcard hi_ne e he_i₀ he_i₁
      hnot_all_5 hsumL hsubL
  have hd_dvd_6 : d ∣ 6 := by
    have hsub : d.primeFactors ⊆ {2, 3} := fun p hp ↦ by
      rw [Nat.mem_primeFactors] at hp
      have hp_le : p ≤ 6 := hcard ▸ hprime_le p hp.1 hp.2.1
      have hp_ge : 2 ≤ p := hp.1.two_le
      have hp5 : p ≠ 5 := fun hp5 ↦ hnot_5 (hp5 ▸ hp.2.1)
      have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp.1 (by decide)
      have hp6 : p ≠ 6 := by rintro rfl; exact absurd hp.1 (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hprod := Finset.prod_dvd_prod_of_subset d.primeFactors {2, 3} (fun p ↦ p) hsub
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod
    simpa using hprod
  have hd_le_6 : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd_6
  by_cases hd1 : d = 1
  · subst hd1
    have h0 : ∀ i, e i = 0 := fun i ↦ Nat.lt_one_iff.mp (he_lt i)
    have hsum_val := hmin_ν.2.2.2.1
    simp [he, h0, hcard] at hsum_val
  · by_cases hd2 : d = 2
    · subst hd2
      have hζ_neg : ζ = -1 := hζ.eq_neg_one_of_two_right
      have hν_neg : ∃ j : ι, ν j = -1 := by
        by_contra hnone
        push Not at hnone
        have hall1 : ∀ i : ι, ν i = 1 := fun i ↦ by
          have hlt := he_lt i
          rcases (by omega : e i = 0 ∨ e i = 1) with hi0 | hi1
          · rw [he i, hi0, pow_zero]
          · exact absurd (by rw [he i, hi1, pow_one, hζ_neg]) (hnone i)
        have hsum_val := hmin_ν.2.2.2.1
        simp [hall1, hcard] at hsum_val
      obtain ⟨j, hj⟩ := hν_neg
      have hij : i₀ ≠ j := fun heq ↦ by
        rw [← heq, hν_i₀] at hj
        have h2 : ((2 : ℕ) : R) = ((0 : ℕ) : R) := by push_cast; linear_combination hj
        exact absurd (Nat.cast_injective h2) (by decide)
      let S : Finset ι := {i₀, j}
      have hS_ne : S.Nonempty := ⟨i₀, by simp [S]⟩
      have hS_univ : S ≠ Finset.univ := fun heq ↦ by
        have hc := congrArg Finset.card heq
        rw [Finset.card_pair hij, Finset.card_univ, hcard] at hc
        omega
      have hS_sum : ∑ i ∈ S, ((1 : ℤ) : R) * ν i = 0 := by
        rw [Finset.sum_pair hij, Int.cast_one, one_mul, one_mul, hν_i₀, hj, add_neg_cancel]
      exact hmin_ν.2.2.2.2 S hS_ne hS_univ hS_sum
    · have hd36 : d = 3 ∨ d = 6 := by
        have hd4 : d ≠ 4 := fun h4 ↦ by rw [h4] at hd_dvd_6; norm_num at hd_dvd_6
        have hd5 : d ≠ 5 := fun h5 ↦ by rw [h5] at hd_dvd_6; norm_num at hd_dvd_6
        omega
      have hdvd3 : 3 ∣ d := by rcases hd36 with rfl | rfl <;> decide
      have hnot_all_3 : ¬ ∀ i : ι, 3 ∣ e i :=
        not_forall_prime_dvd_of_min_order hd_pos Nat.prime_three hdvd3 hζ he hd_min
      exact unit_six_case_three_or_six hd_pos hd36 hcard hi_ne e he_i₀ he_i₁
        hnot_all_3 hsumL hsubL

end rootsOfUnity

end LengthFourAndSix

section NormalizedCatalog

namespace Complex

/-- For each length $p \in \mathbb{N}$, `Complex.normalizedMinimalVanishingSums p` is the set of
tuples $\nu : \mathrm{Fin}\, p \to \mu_{p\#}(\mathbb{C})$ normalized by $\nu_0 = 1$ (when $p > 0$)
whose underlying complex values form a unit-coefficient minimal vanishing sum. -/
def normalizedMinimalVanishingSums (p : ℕ) :
    Set (Fin p → rootsOfUnity (primorial p) ℂ) :=
  {ν | (∀ hp : 0 < p, ν ⟨0, hp⟩ = 1) ∧
    rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin p ↦ (1 : ℤ))
      (fun k ↦ ((ν k : ℂˣ) : ℂ))}

/-- Unapplied definition of `Complex.normalizedMinimalVanishingSums`. -/
theorem normalizedMinimalVanishingSums_def :
    normalizedMinimalVanishingSums = fun p : ℕ ↦
      {ν : Fin p → rootsOfUnity (primorial p) ℂ |
        (∀ hp : 0 < p, ν ⟨0, hp⟩ = 1) ∧
          rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin p ↦ (1 : ℤ))
            (fun k ↦ ((ν k : ℂˣ) : ℂ))} := by
  rfl

/-- Membership criterion for `Complex.normalizedMinimalVanishingSums`. -/
@[simp]
theorem mem_normalizedMinimalVanishingSums_iff (p : ℕ)
    (ν : Fin p → rootsOfUnity (primorial p) ℂ) :
    ν ∈ normalizedMinimalVanishingSums p ↔
      (∀ hp : 0 < p, ν ⟨0, hp⟩ = 1) ∧
        rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin p ↦ (1 : ℤ))
          (fun k ↦ ((ν k : ℂˣ) : ℂ)) := by
  rfl

/-- For every length $p \in \mathbb{N}$, `Complex.normalizedMinimalVanishingSums p` is finite. -/
theorem normalizedMinimalVanishingSums_finite (p : ℕ) :
    (normalizedMinimalVanishingSums p).Finite := by
  have : NeZero (primorial p) := ⟨(primorial_pos p).ne'⟩
  exact Set.toFinite _

noncomputable instance instFintypeNormalizedMinimalVanishingSums (p : ℕ) :
    Fintype (normalizedMinimalVanishingSums p) :=
  (normalizedMinimalVanishingSums_finite p).fintype

/-- **Completeness of the finite normalized catalog**: every unit-coefficient minimal vanishing
sum $\eta : \mathrm{Fin}\, p \to \mathbb{C}$ ($p > 0$) is a scalar multiple
$\eta_k = \eta_0 \nu_k$ for an element $\nu \in \mathrm{normalizedMinimalVanishingSums}(p)$. -/
theorem exists_mem_normalizedMinimalVanishingSums {p : ℕ} (hp : 0 < p) {η : Fin p → ℂ}
    (hmin : rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin p ↦ (1 : ℤ)) η) :
    ∃ ν ∈ normalizedMinimalVanishingSums p,
      η = fun k ↦ η ⟨0, hp⟩ * ((ν k : ℂˣ) : ℂ) := by
  have : NeZero (primorial p) := ⟨(primorial_pos p).ne'⟩
  let i₀ : Fin p := ⟨0, hp⟩
  have hdiv : ∀ k : Fin p, (η k / η i₀) ^ primorial p = 1 := fun k ↦ by
    simpa [Fintype.card_fin] using
      rootsOfUnity.mann_minimalVanishingSum_div_pow_eq_one hmin i₀ k
  let ν : Fin p → rootsOfUnity (primorial p) ℂ := fun k ↦
    rootsOfUnity.mkOfPowEq (η k / η i₀) (hdiv k)
  obtain ⟨n₀, hn₀_pos, hn₀_pow⟩ := hmin.2.2.1 i₀
  have hi₀_ne : η i₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn₀_pos.ne'] at hn₀_pow; exact zero_ne_one hn₀_pow
  have hν_val : ∀ k, ((ν k : ℂˣ) : ℂ) = η k / η i₀ := fun k ↦
    rootsOfUnity.coe_mkOfPowEq (hdiv k)
  have hν0 : ∀ hp' : 0 < p, ν ⟨0, hp'⟩ = 1 := fun _ ↦ by
    apply Subtype.ext; apply Units.ext
    rw [show (ν ⟨0, _⟩ : ℂˣ).val = ((ν i₀ : ℂˣ) : ℂ) from rfl, hν_val i₀, div_self hi₀_ne,
      OneMemClass.coe_one, Units.val_one]
  have hinv_pow : (η i₀)⁻¹ ^ n₀ = 1 := by rw [inv_pow, hn₀_pow, inv_one]
  have hmin_ν : rootsOfUnity.IsMinimalVanishingSum ℂ (fun _ : Fin p ↦ (1 : ℤ))
      (fun k ↦ ((ν k : ℂˣ) : ℂ)) := by
    have heq : (fun k ↦ ((ν k : ℂˣ) : ℂ)) = (fun k ↦ η k * (η i₀)⁻¹) := by
      ext k; rw [hν_val k, div_eq_mul_inv]
    rw [heq]
    exact rootsOfUnity.isMinimalVanishingSum_mul_rootOfUnity hmin hn₀_pos hinv_pow
  refine ⟨ν, (mem_normalizedMinimalVanishingSums_iff p ν).mpr ⟨hν0, hmin_ν⟩, ?_⟩
  ext k; rw [hν_val k, mul_div_cancel₀ _ hi₀_ne]

/-- There are no minimal vanishing sums of length $0$. -/
theorem normalizedMinimalVanishingSums_zero : normalizedMinimalVanishingSums 0 = ∅ := by
  ext ν
  simp only [mem_normalizedMinimalVanishingSums_iff, rootsOfUnity.isMinimalVanishingSum_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hne
  exact Fin.elim0 hne.some

/-- There are no minimal vanishing sums of length $1$. -/
theorem normalizedMinimalVanishingSums_one : normalizedMinimalVanishingSums 1 = ∅ := by
  ext ν
  simp only [mem_normalizedMinimalVanishingSums_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hmin
  exact rootsOfUnity.not_minimalVanishingSum_of_card_eq_one (Fintype.card_fin 1) _ _ hmin

/-- There are no unit-coefficient minimal vanishing sums of length $4$. -/
theorem normalizedMinimalVanishingSums_four : normalizedMinimalVanishingSums 4 = ∅ := by
  ext ν
  simp only [mem_normalizedMinimalVanishingSums_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hmin
  exact rootsOfUnity.not_minimalVanishingSum_unit_four (Fintype.card_fin 4) _ hmin

/-- The normalized length-$2$ pair $(1, -1)$ witnesses nonemptiness of
`Complex.normalizedMinimalVanishingSums 2`. -/
theorem normalizedMinimalVanishingSums_two_nonempty :
    (normalizedMinimalVanishingSums 2).Nonempty := by
  have : NeZero (primorial 2) := ⟨(primorial_pos 2).ne'⟩
  let u1 : rootsOfUnity (primorial 2) ℂ := rootsOfUnity.mkOfPowEq (1 : ℂ) (one_pow _)
  let u2 : rootsOfUnity (primorial 2) ℂ := rootsOfUnity.mkOfPowEq (-1 : ℂ) (by
    rw [primorial_two]; norm_num)
  let ν : Fin 2 → rootsOfUnity (primorial 2) ℂ := ![u1, u2]
  have hν0 : ((ν 0 : ℂˣ) : ℂ) = 1 := rootsOfUnity.coe_mkOfPowEq _
  have hν1 : ((ν 1 : ℂˣ) : ℂ) = -1 := rootsOfUnity.coe_mkOfPowEq _
  refine ⟨ν, (mem_normalizedMinimalVanishingSums_iff 2 ν).mpr ⟨fun _ ↦ ?_, ?_⟩⟩
  · apply Subtype.ext; apply Units.ext; change ((ν 0 : ℂˣ) : ℂ) = 1; exact hν0
  · refine (rootsOfUnity.isMinimalVanishingSum_iff ℂ _ _).mpr ⟨⟨0⟩, fun _ ↦ by decide, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨1, Nat.one_pos, by simp [hν0]⟩
      · exact ⟨2, by decide, by simp [hν1]⟩
    · simp [Fin.sum_univ_two, hν0, hν1]
    · intro S hSne hSuniv
      have hS1 : S.card = 1 := by
        have hlt : S.card < (Finset.univ : Finset (Fin 2)).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
        have hpos : 0 < S.card := hSne.card_pos
        rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS1
      fin_cases k <;> simp [hν0, hν1]

end Complex

end NormalizedCatalog

end
