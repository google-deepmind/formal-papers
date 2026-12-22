module

public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Data.Rat.SquarefreePart

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.LinearCombination

/-!
# Cyclotomic Norm Squares, the Brock–Turyn Obstruction, and Relative Norms

This module develops complex conjugation on cyclotomic intermediate fields
$\mathbb{Q}(\zeta_n) \subseteq \mathbb{C}$, proves the Brock–Turyn valuation and squarefree-part
obstruction for rational integers realized as norm squares $\|z\|^2 = m$ of elements
$z \in \mathbb{Q}(\zeta_n)$ under standard Lean axioms, constructs relative norm maps into
$\mathbb{Q}(i)$ (when $4 \mid n$) and $\mathbb{Q}(\zeta_q)$ (when $q \mid n$), and derives the
combined prime-divisor obstruction for global norms of cyclotomic algebraic integers in
$\mathbb{Z}[\zeta_n]$:

1. **Complex conjugation on $\mathbb{Q}(\zeta_n)$** (`Complex.coe_cyclotomicSubfieldAut_neg_one`,
   `Complex.star_mem_cyclotomicIntermediateField`, `Complex.mul_cyclotomicSubfieldAut_neg_one_coe`):
   identifies the Galois automorphism associated with $-1 \in (\mathbb{Z}/n\mathbb{Z})^\times$
   with restriction of complex conjugation, proving $x \cdot \sigma_{-1}(x) = \|x\|^2$.
2. **Brock–Turyn norm-square theorem** (`Complex.even_padicValInt_of_normSq_eq_int`,
   `Complex.brock_turyn_odd_padicValInt`, `Complex.brock_turyn_pow_ne_neg_one`,
   `Complex.brock_turyn_squarefreePart`): for $z \in \mathbb{Q}(\zeta_n)$ ($n \ne 0$) with
   $\|z\|^2 = m \in \mathbb{Z}$ and any prime $p$ coprime to $n$ satisfying
   $p^k \equiv -1 \pmod{n}$, clearing denominators into $\mathcal{O}_{\mathbb{Q}(\zeta_n)}$ and
   applying unramified prime decomposition together with Frobenius stabilization forces
   $v_p(m)$ to be even.
3. **Gaussian and prime-conductor specializations** (`Complex.brock_turyn_four_squarefreePart`,
   `GaussianInt.prime_dvd_squarefreePart_norm`, `Complex.brock_turyn_prime_squarefreePart`,
   `Complex.brock_turyn_prime_mod_four_eq_three_squarefreePart`,
   `Complex.brock_turyn_fermat_prime_squarefreePart`): specializes the Brock–Turyn theorem to
   $\mathbb{Q}(i)$, $\mathbb{Z}[i]$, odd prime conductors $q > 2$, primes $q \equiv 3 \pmod{4}$,
   and Fermat primes $q = 2^s + 1$.
4. **Relative norms and integer norm obstructions** (`ZMod.modFourOneSubgroup`,
   `ZMod.modPrimeOneSubgroup`, `Complex.cyclotomicRelNormFour`, `Complex.cyclotomicRelNormPrime`,
   `Complex.cyclotomicHalfNormPrime`, `Complex.exists_cyclotomic_prime_normSq_eq_norm`,
   `Complex.cyclotomic_int_norm_obstruction`): descends $N_{\mathbb{Q}(\zeta_n)/\mathbb{Q}}(x)$ to
   norm squares in $\mathbb{Q}(i)$ and $\mathbb{Q}(\zeta_q)$ and combines both obstructions on
   $\mathbb{Z}[\zeta_n]$, with concrete sharpness witnesses at $(n, m) = (4, 3)$ and $(7, 2)$.

## Main declarations

- `Complex.coe_cyclotomicSubfieldAut_neg_one`, `Complex.star_mem_cyclotomicIntermediateField`,
  `Complex.cyclotomicRingHom_neg_one_eq_star`, `Complex.mul_cyclotomicSubfieldAut_neg_one_coe`,
  `Complex.cyclotomicSubfieldAut_mul_apply`.
- `Complex.even_padicValInt_of_normSq_eq_int`, `Complex.brock_turyn_odd_padicValInt`,
  `Complex.brock_turyn_pow_ne_neg_one`, `Complex.brock_turyn_squarefreePart`.
- `Complex.brock_turyn_four_squarefreePart`, `GaussianInt.coe_mem_cyclotomicIntermediateField_four`,
  `GaussianInt.prime_dvd_squarefreePart_norm`, `Complex.brock_turyn_prime_squarefreePart`,
  `Complex.brock_turyn_prime_isSquare_squarefreePart`,
  `ZMod.odd_orderOf_iff_isSquare_of_mod_four_eq_three`,
  `Complex.brock_turyn_prime_mod_four_eq_three_squarefreePart`,
  `Complex.brock_turyn_fermat_prime_squarefreePart`.
- `ZMod.modFourOneSubgroup`, `ZMod.neg_one_notMem_modFourOneSubgroup`,
  `ZMod.modPrimeOneSubgroup`, `ZMod.neg_one_notMem_modPrimeOneSubgroup`.
- `Complex.cyclotomicRelNormFour`, `Complex.cyclotomicRelNormFour_mem`,
  `Complex.norm_eq_normSq_cyclotomicRelNormFour`,
  `Complex.ratCast_norm_eq_normSq_cyclotomicRelNormFour`,
  `Complex.cyclotomicRelNormPrime`, `Complex.cyclotomicRelNormPrime_mem`,
  `Complex.cyclotomicHalfNormPrime`, `Complex.cyclotomicHalfNormPrime_mem`,
  `Complex.norm_eq_normSq_cyclotomicHalfNormPrime`,
  `Complex.ratCast_norm_eq_normSq_cyclotomicHalfNormPrime`,
  `Complex.exists_cyclotomic_prime_normSq_eq_norm`.
- `Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int`,
  `Complex.cyclotomic_int_norm_obstruction`,
  `Complex.not_exists_mem_cyclotomicIntermediateField_four_normSq_eq_three`,
  `Complex.exists_mem_cyclotomicIntermediateField_seven_normSq_eq_two`.

## References

* Ilias S. Kotsireas, Christoph Koutschan, Arne Winterhof, *Quaternary Legendre pairs II*,
  arXiv:2408.16318 (2024) (source licensed under CC BY 4.0).
-/

public section

open NumberField Polynomial IsCyclotomicExtension
open scoped Pointwise

section ComplexConjugation

namespace Complex

local instance instIsCyclotomicExtNormSq (n : ℕ) :
    IsCyclotomicExtension ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n) :=
  isCyclotomicExtension_cyclotomicIntermediateField n

private lemma pow_val_neg_one_eq_star_of_pow_eq_one {n : ℕ} [NeZero n] {w : ℂ} (hw : w ^ n = 1) :
    w ^ ((-1 : (ZMod n)ˣ) : ZMod n).val = star w := by
  have hn : n ≠ 0 := NeZero.ne n
  have hw0 : w ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hn] at hw)
  have hnorm : ‖w‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg w) hn).mp (by rw [← norm_pow, hw, norm_one])
  have hstar_mul : w * star w = 1 := by
    rw [star_def, mul_conj, normSq_eq_norm_sq, hnorm, one_pow, ofReal_one]
  obtain ⟨q, hq⟩ : n ∣ ((-1 : (ZMod n)ˣ) : ZMod n).val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; simp
  have hpow_mul : w * w ^ ((-1 : (ZMod n)ˣ) : ZMod n).val = 1 := by
    rw [← pow_succ', hq, pow_mul, hw, one_pow]
  exact mul_left_cancel₀ hw0 (hpow_mul.trans hstar_mul.symm)

/-- The Galois automorphism `cyclotomicSubfieldAut n (-1)` of $\mathbb{Q}(\zeta_n)$ acts as complex
conjugation upon coercion to $\mathbb{C}$. -/
@[simp, grind =]
theorem coe_cyclotomicSubfieldAut_neg_one (n : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) :
    (cyclotomicSubfieldAut n (-1) x : ℂ) = star (x : ℂ) := by
  let E : IntermediateField ℚ ℂ :=
    ((cyclotomicRingHom n (-1)).eqLocusField (starRingEnd ℂ)).toIntermediateField fun q ↦ by simp
  have hle : cyclotomicIntermediateField n ≤ E :=
    cyclotomicIntermediateField_le_iff.mpr fun z _ hz ↦
      (cyclotomicRingHom_apply_of_pow_eq_one (-1) hz).trans
        (pow_val_neg_one_eq_star_of_pow_eq_one hz)
  have hx : cyclotomicRingHom n (-1) (x : ℂ) = star (x : ℂ) := hle x.property
  rwa [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe] at hx

/-- Every cyclotomic intermediate field $\mathbb{Q}(\zeta_n) \subseteq \mathbb{C}$ is closed under
complex conjugation. -/
theorem star_mem_cyclotomicIntermediateField {n : ℕ} {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField n) :
    star z ∈ cyclotomicIntermediateField n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [cyclotomicIntermediateField_zero] at hz ⊢
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    change star (q : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ); simp
  · have : NeZero n := ⟨hn⟩
    rw [← coe_cyclotomicSubfieldAut_neg_one n ⟨z, hz⟩]
    exact (cyclotomicSubfieldAut n (-1) ⟨z, hz⟩).property

/-- On elements of `cyclotomicIntermediateField n`, the global lift `cyclotomicRingHom n (-1)`
agrees with complex conjugation. -/
theorem cyclotomicRingHom_neg_one_eq_star {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField n) :
    cyclotomicRingHom n (-1) z = star z := by
  change cyclotomicRingHom n (-1) (⟨z, hz⟩ : cyclotomicIntermediateField n) = star z
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe, coe_cyclotomicSubfieldAut_neg_one]

/-- Multiplying $x \in \mathbb{Q}(\zeta_n)$ by its $(-1)$-automorphism image yields $\|x\|^2$. -/
theorem mul_cyclotomicSubfieldAut_neg_one_coe (n : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) :
    (x : ℂ) * (cyclotomicSubfieldAut n (-1) x : ℂ) = ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [coe_cyclotomicSubfieldAut_neg_one, star_def, mul_conj, normSq_eq_norm_sq]

/-- Group-law compatibility for `cyclotomicSubfieldAut n`: $(u v)$ acts as $u$ after $v$. -/
theorem cyclotomicSubfieldAut_mul_apply (n : ℕ) [NeZero n] (u v : (ZMod n)ˣ)
    (x : cyclotomicIntermediateField n) :
    cyclotomicSubfieldAut n (u * v) x =
      cyclotomicSubfieldAut n u (cyclotomicSubfieldAut n v x) := by
  simp only [cyclotomicSubfieldAut_def, map_mul, AlgEquiv.mul_apply]

end Complex

end ComplexConjugation

section BrockTuryn

namespace Complex

local instance instIsCyclotomicExtBrockTuryn (n : ℕ) :
    IsCyclotomicExtension ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n) :=
  isCyclotomicExtension_cyclotomicIntermediateField n

local instance instNumberFieldCyclotomicBrockTuryn (n : ℕ) :
    NumberField (cyclotomicIntermediateField n) :=
  IsCyclotomicExtension.numberField ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n)

private lemma exists_int_mul_mem_ringOfIntegers (K : Type*) [Field K] [NumberField K] (x : K) :
    ∃ (a : 𝓞 K) (d : ℤ), d ≠ 0 ∧ (a : K) = (d : K) * x := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) K :=
    IsIntegralClosure.isLocalization ℤ ℚ K (𝓞 K)
  obtain ⟨⟨a, s⟩, hs⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) x
  obtain ⟨d, hd_mem, hd_eq⟩ := s.property
  refine ⟨a, d, mem_nonZeroDivisors_iff_ne_zero.mp hd_mem, ?_⟩
  have h1 : x * (s.val : K) = (a : K) := hs
  have h2 : (s.val : K) = (d : K) := by rw [← hd_eq]; simp
  rw [← h1, h2, mul_comm]

private lemma emultiplicity_smul_span_eq {R : Type*} [CommRing R] {G : Type*} [Group G]
    [MulSemiringAction G R] {σ : G} {P : Ideal R} (hP : σ • P = P) (a : R) :
    emultiplicity P (Ideal.span {σ • a}) = emultiplicity P (Ideal.span {a}) := by
  let φ : R ≃+* R := MulSemiringAction.toRingEquiv G R σ
  have hmap_P : P.map φ.toRingHom = P := by
    change Ideal.map (MulSemiringAction.toRingHom G R σ) P = P
    rw [← Ideal.pointwise_smul_def, hP]
  have hmap_symm_P : P.map φ.symm.toRingHom = P := by
    nth_rw 1 [← hmap_P]; rw [Ideal.map_map]; simp
  have hmap_a : (Ideal.span {a}).map φ.toRingHom = Ideal.span {σ • a} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [emultiplicity_eq_emultiplicity_iff]
  intro r
  constructor
  · rintro ⟨J, hJ⟩
    refine ⟨J.map φ.symm.toRingHom, ?_⟩
    have h1 := congrArg (Ideal.map φ.symm.toRingHom) hJ
    rw [← hmap_a, Ideal.map_map] at h1
    have h1' : Ideal.span {a} = (P ^ r * J).map φ.symm.toRingHom := by simpa using h1
    rw [h1', Ideal.map_mul, Ideal.map_pow, hmap_symm_P]
  · rintro ⟨J, hJ⟩
    refine ⟨J.map φ.toRingHom, ?_⟩
    have h1 := congrArg (Ideal.map φ.toRingHom) hJ
    rwa [hmap_a, Ideal.map_mul, Ideal.map_pow, hmap_P] at h1

private lemma even_factorization_of_mul_neg_one_smul_eq_nat {n : ℕ} [NeZero n]
    {a : 𝓞 (cyclotomicIntermediateField n)} {N : ℕ} (hN : N ≠ 0)
    (ha : a * (cyclotomicSubfieldAut n (-1) • a) = (N : 𝓞 (cyclotomicIntermediateField n)))
    {p : ℕ} (hp : p.Prime) (hcop : p.Coprime n) {k : ℕ} (hk : (p : ZMod n) ^ k = -1) :
    Even (N.factorization p) := by
  let K := cyclotomicIntermediateField n
  have : Fact p.Prime := ⟨hp⟩
  let pIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : pIdeal.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := pIdeal.nonempty_primesOver (S := 𝓞 K)
  have : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver ⟨hP_prime, hP_over⟩
  let σ : Gal(K/ℚ) := cyclotomicSubfieldAut n (-1)
  have hσ_stab : σ ∈ MulAction.stabilizer Gal(K/ℚ) P := by
    have hmap := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer n K p P hcop
    have hmem_zpow : IsCyclotomicExtension.Rat.galEquivZMod n K σ ∈
        Subgroup.zpowers (ZMod.unitOfCoprime p hcop) := by
      rw [show IsCyclotomicExtension.Rat.galEquivZMod n K σ = (-1 : (ZMod n)ˣ) from
        cyclotomicGalEquivUnitsZMod_cyclotomicSubfieldAut n (-1)]
      refine ⟨(k : ℤ), ?_⟩
      dsimp only; rw [zpow_natCast]; ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, hk, Units.val_neg, Units.val_one]
    rw [← hmap] at hmem_zpow
    rcases hmem_zpow with ⟨τ, hτ, hτ_eq⟩
    exact ((IsCyclotomicExtension.Rat.galEquivZMod n K).injective hτ_eq) ▸ hτ
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hcomap : P.under ℤ = pIdeal := hP_over.over.symm
    rw [hbot, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 K))
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))] at hcomap
    have hp_mem : (p : ℤ) ∈ (⊥ : Ideal ℤ) := hcomap ▸ Ideal.subset_span (Set.mem_singleton _)
    exact hp.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp hp_mem))
  have hPrimeP : Prime P := Ideal.prime_of_isPrime hP_ne_bot hP_prime
  have hp_map_ne_bot : pIdeal.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [hp.ne_zero]
  have hram : P.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P (hp.coprime_iff_not_dvd.mp hcop)
  have hmult_p : emultiplicity P (Ideal.span {(p : 𝓞 K)}) = 1 := by
    have hm1 : multiplicity P (pIdeal.map (algebraMap ℤ (𝓞 K))) = 1 := by
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pIdeal P hp_map_ne_bot, hram]
    have hmap_eq : pIdeal.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton]; simp
    have hfin : FiniteMultiplicity P (Ideal.span {(p : 𝓞 K)}) :=
      FiniteMultiplicity.of_prime_left hPrimeP (hmap_eq ▸ hp_map_ne_bot)
    rw [hfin.emultiplicity_eq_multiplicity, ← hmap_eq, hm1, Nat.cast_one]
  let v := N.factorization p
  let u := ordCompl[p] N
  have hNu : p ^ v * u = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hu_not_dvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hN
  have hmult_u : emultiplicity P (Ideal.span {(u : 𝓞 K)}) = 0 := by
    rw [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    intro huP
    have hu_under : (u : ℤ) ∈ P.under ℤ := huP
    rw [← hP_over.over, Ideal.mem_span_singleton] at hu_under
    exact hu_not_dvd (Int.natCast_dvd_natCast.mp hu_under)
  have hspan_N : Ideal.span {(N : 𝓞 K)} =
      Ideal.span {(p : 𝓞 K)} ^ v * Ideal.span {(u : 𝓞 K)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, ← Nat.cast_pow,
      ← Nat.cast_mul, hNu]
  have hmult_N : emultiplicity P (Ideal.span {(N : 𝓞 K)}) = v := by
    rw [hspan_N, emultiplicity_mul hPrimeP, emultiplicity_pow hPrimeP, hmult_p, hmult_u,
      mul_one, add_zero]
  have hspan_a : Ideal.span {(N : 𝓞 K)} = Ideal.span {a} * Ideal.span {σ • a} := by
    rw [← ha, Ideal.span_singleton_mul_span_singleton]
  have ha_ne : Ideal.span {a} ≠ ⊥ := fun hbot ↦ hN <| by
    rw [hbot, Ideal.bot_mul, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] at hspan_a
    exact hspan_a
  have hfin_a : FiniteMultiplicity P (Ideal.span {a}) :=
    FiniteMultiplicity.of_prime_left hPrimeP ha_ne
  let r := multiplicity P (Ideal.span {a})
  have hmult_a : emultiplicity P (Ideal.span {a}) = r := hfin_a.emultiplicity_eq_multiplicity
  have hmult_sa : emultiplicity P (Ideal.span {σ • a}) = r := by
    rw [emultiplicity_smul_span_eq hσ_stab a, hmult_a]
  have heq : (v : ℕ∞) = ((r + r : ℕ) : ℕ∞) := by
    rw [← hmult_N, hspan_a, emultiplicity_mul hPrimeP, hmult_a, hmult_sa, Nat.cast_add]
  exact ⟨r, ENat.natCast_inj.mp heq⟩

/-- **Brock–Turyn norm-square valuation theorem** (Turyn 1965, Brock 1988): if
$z \in \mathbb{Q}(\zeta_n)$ ($n \ne 0$) satisfies $\|z\|^2 = m$ for an integer $m \in \mathbb{Z}$,
and $p$ is a prime coprime to $n$ with $p^k \equiv -1 \pmod{n}$ for some $k \in \mathbb{N}$, then
$v_p(m)$ is even. -/
theorem even_padicValInt_of_normSq_eq_int {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField n) {m : ℤ} (hzm : ‖z‖ ^ 2 = (m : ℝ))
    {p : ℕ} (hp : p.Prime) (hcop : p.Coprime n) {k : ℕ} (hk : (p : ZMod n) ^ k = -1) :
    Even (padicValInt p m) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_nonneg : 0 ≤ m := by
      have h0 : (0 : ℝ) ≤ (m : ℝ) := hzm ▸ sq_nonneg ‖z‖
      exact_mod_cast h0
    let x : cyclotomicIntermediateField n := ⟨z, hz⟩
    obtain ⟨a, d, hd0, had⟩ :=
      exists_int_mul_mem_ringOfIntegers (cyclotomicIntermediateField n) x
    let σ := cyclotomicSubfieldAut n (-1)
    have hmul_K : x * σ x = (m : cyclotomicIntermediateField n) := by
      apply (IntermediateField.val (cyclotomicIntermediateField n)).injective
      change (x : ℂ) * (σ x : ℂ) = (m : ℂ)
      rw [mul_cyclotomicSubfieldAut_neg_one_coe, hzm, ofReal_intCast]
    have hsmul_coe : ((σ • a : 𝓞 (cyclotomicIntermediateField n)) :
        cyclotomicIntermediateField n) = σ (a : cyclotomicIntermediateField n) := rfl
    let N : ℕ := (m * d ^ 2).natAbs
    have hmd_pos : 0 < m * d ^ 2 :=
      mul_pos (lt_of_le_of_ne hm_nonneg hm.symm) (sq_pos_of_ne_zero hd0)
    have hN_cast : (N : ℤ) = m * d ^ 2 := Int.natAbs_of_nonneg hmd_pos.le
    have hN0 : N ≠ 0 := fun h0 ↦ hmd_pos.ne (by rwa [h0, Nat.cast_zero] at hN_cast)
    have ha_prod : a * (σ • a) = (N : 𝓞 (cyclotomicIntermediateField n)) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 (cyclotomicIntermediateField n))
        (cyclotomicIntermediateField n)
      change (a : cyclotomicIntermediateField n) * ((σ • a : 𝓞 _) : cyclotomicIntermediateField n) =
        ((N : ℤ) : cyclotomicIntermediateField n)
      rw [hsmul_coe, had, map_mul, map_intCast, hN_cast, Int.cast_mul, Int.cast_pow]
      calc
        ((d : cyclotomicIntermediateField n) * x) * ((d : cyclotomicIntermediateField n) * σ x)
            = (x * σ x) * (d : cyclotomicIntermediateField n) ^ 2 := by ring
        _ = (m : cyclotomicIntermediateField n) * (d : cyclotomicIntermediateField n) ^ 2 := by
            rw [hmul_K]
    have heven_N : Even (N.factorization p) :=
      even_factorization_of_mul_neg_one_smul_eq_nat hN0 ha_prod hp hcop hk
    have hval_eq : N.factorization p = padicValInt p m + 2 * padicValInt p d := by
      have h1 : N.factorization p = padicValInt p (m * (d * d)) := by
        rw [Nat.factorization_def N hp, ← sq]
        rfl
      rw [h1, padicValInt.mul hm (mul_ne_zero hd0 hd0), padicValInt.mul hd0 hd0, two_mul]
    rw [hval_eq] at heven_N
    exact (Nat.even_add.mp heven_N).mpr (even_two_mul _)

/-- Contrapositive odd-valuation form of the Brock–Turyn theorem: if $z \in \mathbb{Q}(\zeta_n)$
($n \ne 0$) has $\|z\|^2 = m \in \mathbb{Z}$ and $v_p(m)$ is odd for a prime $p$ coprime to $n$,
then $p^k \not\equiv -1 \pmod{n}$ for every $k \in \mathbb{N}$. -/
theorem brock_turyn_odd_padicValInt {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField n) {m : ℤ} (hzm : ‖z‖ ^ 2 = (m : ℝ))
    {p : ℕ} (hp : p.Prime) (hodd : Odd (padicValInt p m)) (hcop : p.Coprime n) (k : ℕ) :
    (p : ZMod n) ^ k ≠ -1 := fun hk ↦
  Nat.not_even_iff_odd.mpr hodd (even_padicValInt_of_normSq_eq_int hz hzm hp hcop hk)

/-- Squarefree-part form of the Brock–Turyn theorem: if $z \in \mathbb{Q}(\zeta_n)$ ($n \ne 0$) has
$\|z\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then no prime divisor $p$ of the squarefree part of
$m$ that is coprime to $n$ can satisfy $p^k \equiv -1 \pmod{n}$. -/
theorem brock_turyn_pow_ne_neg_one {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField n) {m : ℤ} (hm : m ≠ 0) (hzm : ‖z‖ ^ 2 = (m : ℝ))
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) (hcop : p.Coprime n)
    (k : ℕ) : (p : ZMod n) ^ k ≠ -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hodd_rat : Odd (padicValRat p (m : ℚ)) :=
    (Rat.prime_dvd_squarefreePart_iff hmQ).mp hdvd
  rw [padicValRat.of_int, Int.odd_natCast] at hodd_rat
  exact brock_turyn_odd_padicValInt hz hzm hp hodd_rat hcop k

/-- Multiplicative-order form of the Brock–Turyn theorem: under the hypotheses of
`brock_turyn_pow_ne_neg_one`, the multiplicative order $f = \mathrm{ord}_n(p)$ is either odd, or
even with $p^{f/2} \not\equiv -1 \pmod{n}$. -/
theorem brock_turyn_squarefreePart {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField n) {m : ℤ} (hm : m ≠ 0) (hzm : ‖z‖ ^ 2 = (m : ℝ))
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) (hcop : p.Coprime n) :
    Odd (orderOf (p : ZMod n)) ∨
      (Even (orderOf (p : ZMod n)) ∧ (p : ZMod n) ^ (orderOf (p : ZMod n) / 2) ≠ -1) := by
  rcases Nat.even_or_odd (orderOf (p : ZMod n)) with heven | hodd
  · exact Or.inr ⟨heven, brock_turyn_pow_ne_neg_one hz hm hzm hp hdvd hcop _⟩
  · exact Or.inl hodd

/-- Level $n = 4$ specialization of the Brock–Turyn theorem: if $z \in \mathbb{Q}(i)$ satisfies
$\|z\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then every prime dividing the squarefree part of $m$
satisfies $p = 2$ or $p \equiv 1 \pmod{4}$. -/
theorem brock_turyn_four_squarefreePart {z : ℂ} (hz : z ∈ cyclotomicIntermediateField 4)
    {m : ℤ} (hm : m ≠ 0) (hzm : ‖z‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) :
    p = 2 ∨ p % 4 = 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact Or.inl rfl
  · right
    have hcop : p.Coprime 4 := by
      have hcop2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      exact hcop2.pow_right 2
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · exact h1
    · exfalso
      have hne := brock_turyn_pow_ne_neg_one hz hm hzm hp hdvd hcop 1
      apply hne
      rw [pow_one, ← ZMod.natCast_mod p 4, h3]
      decide

end Complex

namespace GaussianInt

/-- Every Gaussian integer $\alpha \in \mathbb{Z}[i]$ embeds into
`Complex.cyclotomicIntermediateField 4`. -/
theorem coe_mem_cyclotomicIntermediateField_four (α : GaussianInt) :
    (α : ℂ) ∈ Complex.cyclotomicIntermediateField 4 := by
  rw [GaussianInt.toComplex_def]
  have hI : Complex.I ∈ Complex.cyclotomicIntermediateField 4 :=
    Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (by simp [Complex.I_pow_four])
  exact add_mem (intCast_mem _ α.re) (mul_mem (intCast_mem _ α.im) hI)

/-- Every prime dividing the squarefree part of the norm of a nonzero Gaussian integer satisfies
$p = 2$ or $p \equiv 1 \pmod{4}$. -/
theorem prime_dvd_squarefreePart_norm {α : GaussianInt} (hα : α ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (α.norm : ℚ).squarefreePart) :
    p = 2 ∨ p % 4 = 1 := by
  have hnorm_ne : α.norm ≠ 0 := GaussianInt.norm_eq_zero.not.mpr hα
  have hnorm_eq : ‖(α : ℂ)‖ ^ 2 = (α.norm : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, GaussianInt.intCast_real_norm]
  exact Complex.brock_turyn_four_squarefreePart
    (coe_mem_cyclotomicIntermediateField_four α) hnorm_ne hnorm_eq hp hdvd

end GaussianInt

namespace ZMod

/-- For a prime $q \equiv 3 \pmod{4}$, a nonzero residue $x \in \mathbb{Z}/q\mathbb{Z}$ has odd
multiplicative order if and only if $x$ is a quadratic residue in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem odd_orderOf_iff_isSquare_of_mod_four_eq_three {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3)
    {x : ZMod q} (hx : x ≠ 0) :
    Odd (orderOf x) ↔ IsSquare x := by
  have : Fact q.Prime := ⟨hq⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨x ^ (t + 1), ?_⟩
    calc
      x = 1 * x := (one_mul x).symm
      _ = x ^ orderOf x * x := by rw [pow_orderOf_eq_one]
      _ = x ^ (2 * t + 1) * x := by rw [ht]
      _ = x ^ (t + 1) * x ^ (t + 1) := by ring
  · intro hsq
    have hpow : x ^ (Fintype.card (ZMod q) / 2) = 1 :=
      (FiniteField.isSquare_iff hchar hx).mp hsq
    rw [ZMod.card q] at hpow
    have hdvd : orderOf x ∣ q / 2 := orderOf_dvd_of_pow_eq_one hpow
    have hodd_half : Odd (q / 2) := ⟨q / 4, by omega⟩
    exact Odd.of_dvd_nat hodd_half hdvd

end ZMod

namespace Complex

/-- Odd prime conductor specialization of the Brock–Turyn theorem: if $q > 2$ is prime and
$z \in \mathbb{Q}(\zeta_q)$ satisfies $\|z\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then every
prime $p$ dividing the squarefree part of $m$ satisfies $p = q$ or $\mathrm{ord}_q(p)$ is odd. -/
theorem brock_turyn_prime_squarefreePart {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0) (hzm : ‖z‖ ^ 2 = (m : ℝ))
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) :
    p = q ∨ Odd (orderOf (p : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  rcases eq_or_ne p q with rfl | hpq
  · exact Or.inl rfl
  · right
    have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    rcases brock_turyn_squarefreePart hz hm hzm hp hdvd hcop with hodd | ⟨heven, hne_neg⟩
    · exact hodd
    · exfalso
      obtain ⟨r, hr⟩ := heven
      let u : (ZMod q)ˣ := ZMod.unitOfCoprime p hcop
      have hord_u : orderOf (p : ZMod q) = orderOf u := by
        rw [← ZMod.coe_unitOfCoprime p hcop]
        exact orderOf_injective (Units.coeHom (ZMod q)) Units.coeHom_injective u
      have hf_pos : 0 < orderOf (p : ZMod q) := by
        rw [hord_u]
        exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      have hr_pos : 0 < r := by omega
      have hr_div : orderOf (p : ZMod q) / 2 = r := by omega
      have hsq : ((p : ZMod q) ^ r) ^ 2 = 1 := by
        rw [← pow_mul, mul_two, ← hr, pow_orderOf_eq_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · have hdvd_r : orderOf (p : ZMod q) ∣ r := orderOf_dvd_of_pow_eq_one h1
        have hle : orderOf (p : ZMod q) ≤ r := Nat.le_of_dvd hr_pos hdvd_r
        omega
      · exact hne_neg (hr_div ▸ hneg1)

/-- Quadratic-residue corollary of `brock_turyn_prime_squarefreePart`: for any prime $q > 2$ and
$z \in \mathbb{Q}(\zeta_q)$ with $\|z\|^2 = m \in \mathbb{Z} \setminus \{0\}$, every prime $p$
dividing the squarefree part of $m$ satisfies $p = q$ or is a square modulo $q$. -/
theorem brock_turyn_prime_isSquare_squarefreePart {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {z : ℂ}
    (hz : z ∈ cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0) (hzm : ‖z‖ ^ 2 = (m : ℝ))
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) :
    p = q ∨ IsSquare (p : ZMod q) := by
  rcases brock_turyn_prime_squarefreePart hq hq2 hz hm hzm hp hdvd with rfl | ⟨t, ht⟩
  · exact Or.inl rfl
  · right
    refine ⟨(p : ZMod q) ^ (t + 1), ?_⟩
    calc
      (p : ZMod q) = 1 * (p : ZMod q) := (one_mul _).symm
      _ = (p : ZMod q) ^ orderOf (p : ZMod q) * (p : ZMod q) := by rw [pow_orderOf_eq_one]
      _ = (p : ZMod q) ^ (2 * t + 1) * (p : ZMod q) := by rw [ht]
      _ = (p : ZMod q) ^ (t + 1) * (p : ZMod q) ^ (t + 1) := by ring

/-- Specialization to primes $q \equiv 3 \pmod{4}$: if $z \in \mathbb{Q}(\zeta_q)$ satisfies
$\|z\|^2 = m \in \mathbb{Z} \setminus \{0\}$, every prime $p$ dividing the squarefree part of $m$
satisfies $p = q$ or is a quadratic residue modulo $q$. -/
theorem brock_turyn_prime_mod_four_eq_three_squarefreePart {q : ℕ} (hq : q.Prime)
    (hq3 : q % 4 = 3) {z : ℂ} (hz : z ∈ cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0)
    (hzm : ‖z‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) :
    p = q ∨ IsSquare (p : ZMod q) :=
  brock_turyn_prime_isSquare_squarefreePart hq (by omega) hz hm hzm hp hdvd

/-- Fermat-prime specialization: if $q = 2^s + 1$ is prime and $z \in \mathbb{Q}(\zeta_q)$
satisfies $\|z\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then every prime $p$ dividing the
squarefree part of $m$ satisfies $p = q$ or $p \equiv 1 \pmod{q}$. -/
theorem brock_turyn_fermat_prime_squarefreePart {q s : ℕ} (hq : q.Prime) (hq_eq : q = 2 ^ s + 1)
    {z : ℂ} (hz : z ∈ cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0)
    (hzm : ‖z‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) :
    p = q ∨ p % q = 1 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · subst hq_eq
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · exact Or.inr hodd
  · have hq2 : 2 < q := by
      have : 2 ≤ 2 ^ s := le_self_pow₀ (by norm_num) hs0
      omega
    rcases brock_turyn_prime_squarefreePart hq hq2 hz hm hzm hp hdvd with rfl | hodd
    · exact Or.inl rfl
    · right
      have : Fact q.Prime := ⟨hq⟩
      have hcop : p.Coprime q := by
        by_contra hncop
        have hdvd_pq : p ∣ q := by
          by_contra hnpq
          exact hncop (hp.coprime_iff_not_dvd.mpr hnpq)
        have heq_pq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd_pq
        subst heq_pq
        simp at hodd
      let u : (ZMod q)ˣ := ZMod.unitOfCoprime p hcop
      have hord_eq : orderOf (p : ZMod q) = orderOf u := by
        rw [← ZMod.coe_unitOfCoprime p hcop]
        exact orderOf_injective (Units.coeHom (ZMod q)) Units.coeHom_injective u
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
      have hcard : Fintype.card (ZMod q)ˣ = 2 ^ s := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hq, hq_eq, add_tsub_cancel_right]
      rw [hcard, ← hord_eq] at hdvd_card
      have hcop2 : (orderOf (p : ZMod q)).Coprime (2 ^ s) :=
        (Nat.coprime_two_right.mpr hodd).pow_right s
      have hord1 : orderOf (p : ZMod q) = 1 := hcop2.eq_one_of_dvd hdvd_card
      have hp1 : (p : ZMod q) = 1 := orderOf_eq_one_iff.mp hord1
      have hval := congrArg ZMod.val hp1
      rwa [ZMod.val_natCast, ZMod.val_one q] at hval

end Complex

end BrockTuryn

section RelativeNorms

namespace ZMod

/-- The subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ consisting of units reducing to $1$ modulo
$q$ when $q \mid n$ (and the full unit group when $q \nmid n$). -/
def modPrimeOneSubgroup (n q : ℕ) : Subgroup (ZMod n)ˣ :=
  if hq : q ∣ n then (ZMod.unitsMap hq).ker else ⊤

/-- Definitional unfolding of `ZMod.modPrimeOneSubgroup`. -/
theorem modPrimeOneSubgroup_def (n q : ℕ) :
    modPrimeOneSubgroup n q = if hq : q ∣ n then (ZMod.unitsMap hq).ker else ⊤ := by rfl

/-- Computable decidability of membership in `ZMod.modPrimeOneSubgroup`. -/
instance instDecidableMemModPrimeOneSubgroup (n q : ℕ) :
    DecidablePred (· ∈ modPrimeOneSubgroup n q) := fun u ↦
  decidable_of_iff (if hq : q ∣ n then ZMod.unitsMap hq u = 1 else True)
    (by rw [modPrimeOneSubgroup_def]; split_ifs <;> simp)

/-- When $q \mid n$, membership in `modPrimeOneSubgroup n q` means `ZMod.unitsMap hq u = 1`. -/
theorem mem_modPrimeOneSubgroup_iff_unitsMap {n q : ℕ} (hq : q ∣ n) {u : (ZMod n)ˣ} :
    u ∈ modPrimeOneSubgroup n q ↔ ZMod.unitsMap hq u = 1 := by
  simp only [modPrimeOneSubgroup_def, hq, ↓reduceDIte, MonoidHom.mem_ker]

/-- When $n \ne 0$, $q \mid n$, and $1 < q$, a unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ lies in
`modPrimeOneSubgroup n q` if and only if `(u : ZMod n).val % q = 1`. -/
@[simp, grind =]
theorem mem_modPrimeOneSubgroup_iff {n q : ℕ} [NeZero n] (hq : q ∣ n) (hq1 : 1 < q)
    {u : (ZMod n)ˣ} :
    u ∈ modPrimeOneSubgroup n q ↔ (u : ZMod n).val % q = 1 := by
  have : Fact (1 < q) := ⟨hq1⟩
  have : NeZero q := NeZero.of_gt hq1
  rw [mem_modPrimeOneSubgroup_iff_unitsMap hq, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map,
    MonoidHom.coe_ofClass, Units.val_one]
  have hcast : ZMod.castHom hq (ZMod q) (u : ZMod n) = (((u : ZMod n).val : ℕ) : ZMod q) := by
    nth_rw 1 [← ZMod.natCast_zmod_val (u : ZMod n)]; rw [map_natCast]
  rw [hcast]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_one q] at hv
  · intro h
    apply ZMod.val_injective q
    rwa [ZMod.val_natCast, ZMod.val_one q]

/-- For $2 < q$ and $q \mid n$, $-1 \notin \mathrm{modPrimeOneSubgroup}(n, q)$. -/
theorem neg_one_notMem_modPrimeOneSubgroup {n q : ℕ} (hq2 : 2 < q) (hq : q ∣ n) :
    (-1 : (ZMod n)ˣ) ∉ modPrimeOneSubgroup n q := by
  rw [mem_modPrimeOneSubgroup_iff_unitsMap hq, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map,
    MonoidHom.coe_ofClass, Units.val_neg, Units.val_one, map_neg, map_one]
  intro h
  have h' : (-1 : ZMod q) = 1 := by simpa using h
  have h2 : (2 : ZMod q) = 0 := by linear_combination -h'
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp h2)
  omega

/-- The subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ consisting of units congruent to
$1 \pmod{4}$ when $4 \mid n$ (and the full unit group when $4 \nmid n$). -/
def modFourOneSubgroup (n : ℕ) : Subgroup (ZMod n)ˣ :=
  if h4 : 4 ∣ n then (ZMod.unitsMap h4).ker else ⊤

/-- Definitional unfolding of `ZMod.modFourOneSubgroup`. -/
theorem modFourOneSubgroup_def (n : ℕ) :
    modFourOneSubgroup n = if h4 : 4 ∣ n then (ZMod.unitsMap h4).ker else ⊤ := by rfl

/-- Computable decidability of membership in `ZMod.modFourOneSubgroup`. -/
instance instDecidableMemModFourOneSubgroup (n : ℕ) :
    DecidablePred (· ∈ modFourOneSubgroup n) := fun u ↦
  decidable_of_iff (if h4 : 4 ∣ n then ZMod.unitsMap h4 u = 1 else True)
    (by rw [modFourOneSubgroup_def]; split_ifs <;> simp)

/-- `modFourOneSubgroup n` coincides with `modPrimeOneSubgroup n 4`. -/
theorem modFourOneSubgroup_eq_modPrimeOneSubgroup (n : ℕ) :
    modFourOneSubgroup n = modPrimeOneSubgroup n 4 := by
  rw [modFourOneSubgroup_def, modPrimeOneSubgroup_def]

/-- When $n \ne 0$ and $4 \mid n$, a unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ belongs to
`modFourOneSubgroup n` if and only if `(u : ZMod n).val % 4 = 1`. -/
@[simp, grind =]
theorem mem_modFourOneSubgroup_iff {n : ℕ} [NeZero n] (h4 : 4 ∣ n) {u : (ZMod n)ˣ} :
    u ∈ modFourOneSubgroup n ↔ (u : ZMod n).val % 4 = 1 := by
  rw [modFourOneSubgroup_eq_modPrimeOneSubgroup]
  exact mem_modPrimeOneSubgroup_iff h4 (by norm_num)

/-- When $4 \mid n$, $-1 \notin \mathrm{modFourOneSubgroup}(n)$. -/
theorem neg_one_notMem_modFourOneSubgroup {n : ℕ} (h4 : 4 ∣ n) :
    (-1 : (ZMod n)ˣ) ∉ modFourOneSubgroup n := by
  rw [modFourOneSubgroup_eq_modPrimeOneSubgroup]
  exact neg_one_notMem_modPrimeOneSubgroup (by norm_num) h4

end ZMod

namespace Complex

local instance instIsCyclotomicExtRelNorm (n : ℕ) :
    IsCyclotomicExtension ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n) :=
  isCyclotomicExtension_cyclotomicIntermediateField n

local instance instNumberFieldCyclotomicRelNorm (n : ℕ) :
    NumberField (cyclotomicIntermediateField n) :=
  IsCyclotomicExtension.numberField ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n)

private lemma mem_cyclotomicIntermediateField_of_fixed_unitsMap_ker {m n : ℕ} [NeZero n]
    (hm0 : m ≠ 0) (hm : m ∣ n) {y : cyclotomicIntermediateField n}
    (hfix : ∀ u : (ZMod n)ˣ, ZMod.unitsMap hm u = 1 → cyclotomicSubfieldAut n u y = y) :
    (y : ℂ) ∈ cyclotomicIntermediateField m := by
  have : NeZero m := ⟨hm0⟩
  have : IsGalois ℚ (cyclotomicIntermediateField n) :=
    IsCyclotomicExtension.isGalois ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n)
  let E : IntermediateField ℚ (cyclotomicIntermediateField n) :=
    ((cyclotomicIntermediateField m).toSubfield.comap
      (IntermediateField.val (cyclotomicIntermediateField n)).toRingHom).toIntermediateField
      fun q ↦ by simp
  have hy_fixed : y ∈ IntermediateField.fixedField E.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let u : (ZMod n)ˣ := cyclotomicGalEquivUnitsZMod n σ
    have hσu : σ = cyclotomicSubfieldAut n u :=
      (cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod n σ).symm
    rw [hσu]
    apply hfix u
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0
    have hζm : ζ ^ m = 1 := hζ.pow_eq_one
    have hζn : ζ ^ n = 1 := by obtain ⟨c, rfl⟩ := hm; rw [pow_mul, hζm, one_pow]
    let zE : cyclotomicIntermediateField n := ⟨ζ, mem_cyclotomicIntermediateField_of_pow_eq_one hζn⟩
    have hzE : zE ∈ E := mem_cyclotomicIntermediateField_of_pow_eq_one hζm
    have hσ_zeta : σ zE = zE := hσ ⟨zE, hzE⟩
    rw [hσu, cyclotomicSubfieldAut_apply_of_pow_eq_one u (Subtype.ext hζn)] at hσ_zeta
    have hpow_eq : ζ ^ (u : ZMod n).val = ζ ^ 1 := by
      simpa using congrArg Subtype.val hσ_zeta
    have hmod_ord : (u : ZMod n).val % orderOf ζ = 1 % orderOf ζ :=
      (hζ.isOfFinOrder hm0).pow_inj_mod.mp hpow_eq
    rw [← hζ.eq_orderOf] at hmod_ord
    have hmod : (u : ZMod n).val ≡ 1 [MOD m] := hmod_ord
    ext
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
    have hcast : ZMod.castHom hm (ZMod m) (u : ZMod n) = ((u : ZMod n).val : ZMod m) := by
      nth_rw 1 [← ZMod.natCast_zmod_val (u : ZMod n)]; rw [map_natCast]
    rw [hcast]
    simpa using (ZMod.natCast_eq_natCast_iff (u : ZMod n).val 1 m).mpr hmod
  rw [IsGalois.fixedField_fixingSubgroup E] at hy_fixed
  exact hy_fixed

private lemma norm_coe_eq_prod_units {n : ℕ} [NeZero n] (x : cyclotomicIntermediateField n) :
    ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ∏ u : (ZMod n)ˣ, (cyclotomicSubfieldAut n u x : ℂ) := by
  have : IsGalois ℚ (cyclotomicIntermediateField n) :=
    IsCyclotomicExtension.isGalois ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n)
  have h2 := congrArg (IntermediateField.val (cyclotomicIntermediateField n))
    (Algebra.norm_eq_prod_automorphisms ℚ x)
  rw [map_prod] at h2
  have h2' : ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ∏ σ : Gal(cyclotomicIntermediateField n/ℚ), (σ x : ℂ) := by simpa using h2
  rw [h2']
  exact Fintype.prod_equiv (cyclotomicGalEquivUnitsZMod n).toEquiv
    (fun σ ↦ (σ x : ℂ)) (fun u ↦ (cyclotomicSubfieldAut n u x : ℂ))
    fun σ ↦ by simp

private lemma norm_coe_eq_normSq_of_half_finset {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)ˣ)
    (hdisj : ∀ u : (ZMod n)ˣ, ¬ (u ∈ S ∧ -u ∈ S))
    (hcover : ∀ u : (ZMod n)ˣ, u ∈ S ∨ -u ∈ S)
    (x : cyclotomicIntermediateField n) :
    ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ((‖∏ u ∈ S, (cyclotomicSubfieldAut n u x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_coe_eq_prod_units]
  let S_neg : Finset (ZMod n)ˣ := S.image (-·)
  have hdisj_set : Disjoint S S_neg := Finset.disjoint_left.mpr fun u hu hu_neg ↦ by
    rcases Finset.mem_image.mp hu_neg with ⟨v, hv, rfl⟩
    exact hdisj v ⟨hv, hu⟩
  have hunion : S ∪ S_neg = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact (hcover u).imp_right fun hnu ↦ Finset.mem_image.mpr ⟨-u, hnu, neg_neg u⟩
  rw [← hunion, Finset.prod_union hdisj_set]
  have hprod_neg : ∏ u ∈ S_neg, (cyclotomicSubfieldAut n u x : ℂ) =
      star (∏ u ∈ S, (cyclotomicSubfieldAut n u x : ℂ)) := by
    rw [Finset.prod_image (fun a _ b _ hab ↦ neg_inj.mp hab)]
    change ∏ u ∈ S, (cyclotomicSubfieldAut n (-u) x : ℂ) =
      (starRingEnd ℂ) (∏ u ∈ S, (cyclotomicSubfieldAut n u x : ℂ))
    rw [map_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [show (-u : (ZMod n)ˣ) = (-1) * u by simp, cyclotomicSubfieldAut_mul_apply,
      coe_cyclotomicSubfieldAut_neg_one]; rfl
  rw [hprod_neg, star_def, mul_conj, normSq_eq_norm_sq]

private lemma prod_cyclotomicSubfieldAut_mem_of_mul_invariant {m n : ℕ} [NeZero n]
    (hm0 : m ≠ 0) (hm : m ∣ n) (S : Finset (ZMod n)ˣ)
    (hinv : ∀ v : (ZMod n)ˣ, ZMod.unitsMap hm v = 1 → ∀ u ∈ S, v * u ∈ S)
    (x : cyclotomicIntermediateField n) :
    (∏ u ∈ S, (cyclotomicSubfieldAut n u x : ℂ)) ∈ cyclotomicIntermediateField m := by
  let y : cyclotomicIntermediateField n := ∏ u ∈ S, cyclotomicSubfieldAut n u x
  have hy_coe : (y : ℂ) = ∏ u ∈ S, (cyclotomicSubfieldAut n u x : ℂ) := by simp [y]
  rw [← hy_coe]
  refine mem_cyclotomicIntermediateField_of_fixed_unitsMap_ker hm0 hm fun v hv ↦ ?_
  have hvinv : ZMod.unitsMap hm v⁻¹ = 1 := by rw [map_inv, hv, inv_one]
  simp only [y, map_prod]
  refine Finset.prod_bij (fun u _ ↦ v * u) (fun u hu ↦ hinv v hv u hu)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun u hu ↦ ⟨v⁻¹ * u, hinv v⁻¹ hvinv u hu, mul_inv_cancel_left v u⟩)
    fun u _ ↦ (cyclotomicSubfieldAut_mul_apply n v u x).symm

/-- Relative norm from $\mathbb{Q}(\zeta_n)$ into $\mathbb{Q}(i)$ along
`ZMod.modFourOneSubgroup n`. -/
noncomputable def cyclotomicRelNormFour (n : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) : ℂ :=
  ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
    (cyclotomicSubfieldAut n u x : ℂ)

/-- Definitional unfolding of `Complex.cyclotomicRelNormFour`. -/
theorem cyclotomicRelNormFour_def (n : ℕ) [NeZero n] (x : cyclotomicIntermediateField n) :
    cyclotomicRelNormFour n x =
      ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
        (cyclotomicSubfieldAut n u x : ℂ) := by rfl

/-- `cyclotomicRelNormFour n` maps $1$ to $1$. -/
@[simp, grind =]
theorem cyclotomicRelNormFour_one (n : ℕ) [NeZero n] :
    cyclotomicRelNormFour n 1 = 1 := by simp [cyclotomicRelNormFour_def]

/-- `cyclotomicRelNormFour n` maps $0$ to $0$. -/
@[simp, grind =]
theorem cyclotomicRelNormFour_zero (n : ℕ) [NeZero n] :
    cyclotomicRelNormFour n 0 = 0 := by
  rw [cyclotomicRelNormFour_def]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Subgroup.one_mem _⟩)
    (by simp)

/-- `cyclotomicRelNormFour n` is multiplicative. -/
theorem cyclotomicRelNormFour_mul (n : ℕ) [NeZero n]
    (x y : cyclotomicIntermediateField n) :
    cyclotomicRelNormFour n (x * y) =
      cyclotomicRelNormFour n x * cyclotomicRelNormFour n y := by
  simp [cyclotomicRelNormFour_def, Finset.prod_mul_distrib]

/-- When $4 \mid n$, `cyclotomicRelNormFour n x` belongs to $\mathbb{Q}(i)$
(`cyclotomicIntermediateField 4`). -/
theorem cyclotomicRelNormFour_mem {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (x : cyclotomicIntermediateField n) :
    cyclotomicRelNormFour n x ∈ cyclotomicIntermediateField 4 := by
  rw [cyclotomicRelNormFour_def]
  refine prod_cyclotomicSubfieldAut_mem_of_mul_invariant (by norm_num) h4 _ (fun v hv u hu ↦ ?_) x
  rw [Finset.mem_filter] at hu ⊢
  refine ⟨Finset.mem_univ _, Subgroup.mul_mem _ ?_ hu.2⟩
  rwa [ZMod.modFourOneSubgroup_eq_modPrimeOneSubgroup, ZMod.mem_modPrimeOneSubgroup_iff_unitsMap h4]

/-- When $4 \mid n$, the global field norm $N_{\mathbb{Q}(\zeta_n)/\mathbb{Q}}(x)$ equals
$\|\mathrm{cyclotomicRelNormFour}(n, x)\|^2$ in $\mathbb{C}$. -/
theorem norm_eq_normSq_cyclotomicRelNormFour {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (x : cyclotomicIntermediateField n) :
    ((Algebra.norm ℚ x : ℚ) : ℂ) = ((‖cyclotomicRelNormFour n x‖ ^ 2 : ℝ) : ℂ) := by
  rw [cyclotomicRelNormFour_def]
  let S : Finset (ZMod n)ˣ :=
    (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n)
  have hmem_S : ∀ u : (ZMod n)ˣ, u ∈ S ↔ ZMod.unitsMap h4 u = 1 := fun u ↦ by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      ZMod.modFourOneSubgroup_eq_modPrimeOneSubgroup,
      ZMod.mem_modPrimeOneSubgroup_iff_unitsMap h4]
  have hneg_map : ∀ u : (ZMod n)ˣ, ZMod.unitsMap h4 (-u) = -ZMod.unitsMap h4 u := fun u ↦ by
    ext; simp [ZMod.unitsMap_def]
  have h4_units : ∀ w : (ZMod 4)ˣ, w = 1 ∨ w = -1 := by decide
  have h4_ne : (1 : (ZMod 4)ˣ) ≠ -1 := by decide
  refine norm_coe_eq_normSq_of_half_finset S ?_ ?_ x
  · rintro u ⟨hu, hnu⟩
    rw [hmem_S] at hu hnu; rw [hneg_map, hu] at hnu; exact h4_ne hnu.symm
  · intro u
    rw [hmem_S, hmem_S, hneg_map]
    rcases h4_units (ZMod.unitsMap h4 u) with h1 | hneg1
    · exact Or.inl h1
    · right; rw [hneg1, neg_neg]

/-- Real-valued form of `norm_eq_normSq_cyclotomicRelNormFour`. -/
theorem ratCast_norm_eq_normSq_cyclotomicRelNormFour {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (x : cyclotomicIntermediateField n) :
    (Algebra.norm ℚ x : ℝ) = ‖cyclotomicRelNormFour n x‖ ^ 2 :=
  ofReal_injective (by simpa using norm_eq_normSq_cyclotomicRelNormFour h4 x)

/-- Relative norm from $\mathbb{Q}(\zeta_n)$ into $\mathbb{Q}(\zeta_q)$ along
`ZMod.modPrimeOneSubgroup n q`. -/
noncomputable def cyclotomicRelNormPrime (n q : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) : ℂ :=
  ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modPrimeOneSubgroup n q),
    (cyclotomicSubfieldAut n u x : ℂ)

/-- Definitional unfolding of `Complex.cyclotomicRelNormPrime`. -/
theorem cyclotomicRelNormPrime_def (n q : ℕ) [NeZero n] (x : cyclotomicIntermediateField n) :
    cyclotomicRelNormPrime n q x =
      ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modPrimeOneSubgroup n q),
        (cyclotomicSubfieldAut n u x : ℂ) := by rfl

/-- `cyclotomicRelNormPrime n q` maps $1$ to $1$. -/
@[simp, grind =]
theorem cyclotomicRelNormPrime_one (n q : ℕ) [NeZero n] :
    cyclotomicRelNormPrime n q 1 = 1 := by simp [cyclotomicRelNormPrime_def]

/-- `cyclotomicRelNormPrime n q` maps $0$ to $0$. -/
@[simp, grind =]
theorem cyclotomicRelNormPrime_zero (n q : ℕ) [NeZero n] :
    cyclotomicRelNormPrime n q 0 = 0 := by
  rw [cyclotomicRelNormPrime_def]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Subgroup.one_mem _⟩)
    (by simp)

/-- `cyclotomicRelNormPrime n q` is multiplicative. -/
theorem cyclotomicRelNormPrime_mul (n q : ℕ) [NeZero n]
    (x y : cyclotomicIntermediateField n) :
    cyclotomicRelNormPrime n q (x * y) =
      cyclotomicRelNormPrime n q x * cyclotomicRelNormPrime n q y := by
  simp [cyclotomicRelNormPrime_def, Finset.prod_mul_distrib]

/-- When $q \ne 0$ and $q \mid n$, `cyclotomicRelNormPrime n q x` belongs to
`cyclotomicIntermediateField q`. -/
theorem cyclotomicRelNormPrime_mem {n q : ℕ} [NeZero n] (hq0 : q ≠ 0) (hq : q ∣ n)
    (x : cyclotomicIntermediateField n) :
    cyclotomicRelNormPrime n q x ∈ cyclotomicIntermediateField q := by
  rw [cyclotomicRelNormPrime_def]
  refine prod_cyclotomicSubfieldAut_mem_of_mul_invariant hq0 hq _ (fun v hv u hu ↦ ?_) x
  rw [Finset.mem_filter] at hu ⊢
  exact ⟨Finset.mem_univ _,
    Subgroup.mul_mem _ ((ZMod.mem_modPrimeOneSubgroup_iff_unitsMap hq).mpr hv) hu.2⟩

/-- Half-system Galois product from $\mathbb{Q}(\zeta_n)$ into $\mathbb{Q}(\zeta_q)$ over units
whose reduction modulo $q$ lies in $\{1, \dots, (q - 1)/2\}$. -/
noncomputable def cyclotomicHalfNormPrime (n q : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) : ℂ :=
  if hq : q ∣ n then
    ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun u ↦ (ZMod.unitsMap hq u : ZMod q).val ≤ (q - 1) / 2),
      (cyclotomicSubfieldAut n u x : ℂ)
  else 1

/-- Definitional unfolding of `Complex.cyclotomicHalfNormPrime`. -/
theorem cyclotomicHalfNormPrime_def (n q : ℕ) [NeZero n]
    (x : cyclotomicIntermediateField n) :
    cyclotomicHalfNormPrime n q x =
      if hq : q ∣ n then
        ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
            (fun u ↦ (ZMod.unitsMap hq u : ZMod q).val ≤ (q - 1) / 2),
          (cyclotomicSubfieldAut n u x : ℂ)
      else 1 := by rfl

/-- When $q \ne 0$ and $q \mid n$, `cyclotomicHalfNormPrime n q x` belongs to
`cyclotomicIntermediateField q`. -/
theorem cyclotomicHalfNormPrime_mem {n q : ℕ} [NeZero n] (hq0 : q ≠ 0) (hq : q ∣ n)
    (x : cyclotomicIntermediateField n) :
    cyclotomicHalfNormPrime n q x ∈ cyclotomicIntermediateField q := by
  simp only [cyclotomicHalfNormPrime_def, hq, ↓reduceDIte]
  refine prod_cyclotomicSubfieldAut_mem_of_mul_invariant hq0 hq _ (fun v hv u hu ↦ ?_) x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rwa [map_mul, hv, one_mul]

/-- For any odd prime $q > 2$ dividing $n$, $N_{\mathbb{Q}(\zeta_n)/\mathbb{Q}}(x)$ equals
$\|\mathrm{cyclotomicHalfNormPrime}(n, q, x)\|^2$ in $\mathbb{C}$. -/
theorem norm_eq_normSq_cyclotomicHalfNormPrime {n q : ℕ} [NeZero n] (hq_prime : q.Prime)
    (hq2 : 2 < q) (hq : q ∣ n) (x : cyclotomicIntermediateField n) :
    ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ((‖cyclotomicHalfNormPrime n q x‖ ^ 2 : ℝ) : ℂ) := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have hodd_q : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
  simp only [cyclotomicHalfNormPrime_def, hq, ↓reduceDIte]
  let T : Finset (ZMod n)ˣ :=
    (Finset.univ : Finset (ZMod n)ˣ).filter
      (fun u ↦ (ZMod.unitsMap hq u : ZMod q).val ≤ (q - 1) / 2)
  have hneg_coe : ∀ u : (ZMod n)ˣ,
      (ZMod.unitsMap hq (-u) : ZMod q) = -(ZMod.unitsMap hq u : ZMod q) := fun u ↦ by
    simp [ZMod.unitsMap_def]
  refine norm_coe_eq_normSq_of_half_finset T ?_ ?_ x
  · rintro u ⟨hu, hnu⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu hnu
    rw [hneg_coe] at hnu
    let w : ZMod q := (ZMod.unitsMap hq u : ZMod q)
    have hw0 : w ≠ 0 := Units.ne_zero _
    have : NeZero w := ⟨hw0⟩
    have hneg_val : (-w).val = q - w.val := ZMod.val_neg_of_ne_zero w
    have hw_lt : w.val < q := w.val_lt
    change w.val ≤ (q - 1) / 2 at hu; change (-w).val ≤ (q - 1) / 2 at hnu
    rw [hneg_val] at hnu; omega
  · intro u
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hneg_coe]
    let w : ZMod q := (ZMod.unitsMap hq u : ZMod q)
    have hw0 : w ≠ 0 := Units.ne_zero _
    have : NeZero w := ⟨hw0⟩
    have hneg_val : (-w).val = q - w.val := ZMod.val_neg_of_ne_zero w
    have hw_lt : w.val < q := w.val_lt
    have hw_pos : 0 < w.val := Nat.pos_of_ne_zero fun h ↦ hw0 ((ZMod.val_eq_zero w).mp h)
    change w.val ≤ (q - 1) / 2 ∨ (-w).val ≤ (q - 1) / 2
    rw [hneg_val]; omega

/-- Real-valued form of `norm_eq_normSq_cyclotomicHalfNormPrime`. -/
theorem ratCast_norm_eq_normSq_cyclotomicHalfNormPrime {n q : ℕ} [NeZero n]
    (hq_prime : q.Prime) (hq2 : 2 < q) (hq : q ∣ n) (x : cyclotomicIntermediateField n) :
    (Algebra.norm ℚ x : ℝ) = ‖cyclotomicHalfNormPrime n q x‖ ^ 2 :=
  ofReal_injective (by simpa using norm_eq_normSq_cyclotomicHalfNormPrime hq_prime hq2 hq x)

/-- For any odd prime $q > 2$ dividing $n$ and $x \in \mathbb{Q}(\zeta_n)$, there exists
$y \in \mathbb{Q}(\zeta_q)$ such that $N_{\mathbb{Q}(\zeta_n)/\mathbb{Q}}(x) = \|y\|^2$. -/
theorem exists_cyclotomic_prime_normSq_eq_norm {n q : ℕ} [NeZero n] (hq_prime : q.Prime)
    (hq2 : 2 < q) (hq : q ∣ n) (x : cyclotomicIntermediateField n) :
    ∃ y ∈ cyclotomicIntermediateField q,
      ((Algebra.norm ℚ x : ℚ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) :=
  ⟨cyclotomicHalfNormPrime n q x, cyclotomicHalfNormPrime_mem hq_prime.ne_zero hq x,
    norm_eq_normSq_cyclotomicHalfNormPrime hq_prime hq2 hq x⟩

end Complex

end RelativeNorms

section IntegerNormObstruction

namespace Complex

local instance instIsCyclotomicExtIntNorm (n : ℕ) :
    IsCyclotomicExtension ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n) :=
  isCyclotomicExtension_cyclotomicIntermediateField n

local instance instNumberFieldCyclotomicIntNorm (n : ℕ) :
    NumberField (cyclotomicIntermediateField n) :=
  IsCyclotomicExtension.numberField ({n} : Set ℕ) ℚ (cyclotomicIntermediateField n)

/-- Every element of the integral cyclotomic subring $\mathbb{Z}[\mu_n] \subseteq \mathbb{C}$
($n \ne 0$) lies in `cyclotomicIntermediateField n`. -/
theorem mem_cyclotomicIntermediateField_of_mem_adjoin_int {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1}) :
    z ∈ cyclotomicIntermediateField n :=
  Algebra.adjoin_induction (fun _ hw ↦ mem_cyclotomicIntermediateField_of_pow_eq_one hw)
    (intCast_mem _) (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hz

private lemma isIntegral_of_mem_adjoin_int_roots {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1}) :
    IsIntegral ℤ z := by
  refine Algebra.adjoin_induction ?_ (fun _ ↦ isIntegral_algebraMap)
    (fun _ _ _ _ ha hb ↦ ha.add hb) (fun _ _ _ _ ha hb ↦ ha.mul hb) hz
  intro w hw
  refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), ?_⟩
  have hw' : w ^ n = 1 := hw
  simp [hw']

/-- **Combined integer-norm obstruction on $\mathbb{Z}[\zeta_n]$**: for $4 \mid n$ ($n \ne 0$)
and $z \in \mathbb{Z}[\mu_n] \subseteq \mathbb{C}$, there exists a unique integer $M \in \mathbb{Z}$
equal to the global Galois product $\prod_{u \in (\mathbb{Z}/n\mathbb{Z})^\times} \sigma_u(z)$, and
$M$ satisfies $M \ge 0$, $M = \|\mathrm{cyclotomicRelNormFour}(n, z)\|^2$, and for $M \ne 0$ every
prime $p$ dividing the squarefree part of $M$ obeys both $(p = 2 \vee p \equiv 1 \pmod{4})$ and
$(p = q \vee \mathrm{Odd}(\mathrm{ord}_q(p)))$ for every odd prime $q \mid n$. -/
theorem cyclotomic_int_norm_obstruction {n : ℕ} [NeZero n] (h4 : 4 ∣ n) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1}) :
    ∃! M : ℤ,
      (∏ u : (ZMod n)ˣ, cyclotomicRingHom n u z) = (M : ℂ) ∧
      0 ≤ M ∧
      (M : ℝ) = ‖cyclotomicRelNormFour n
        ⟨z, mem_cyclotomicIntermediateField_of_mem_adjoin_int hz⟩‖ ^ 2 ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → p = q ∨ Odd (orderOf (p : ZMod q))) := by
  let x : cyclotomicIntermediateField n :=
    ⟨z, mem_cyclotomicIntermediateField_of_mem_adjoin_int hz⟩
  have hx_int_C : IsIntegral ℤ (algebraMap (cyclotomicIntermediateField n) ℂ x) :=
    isIntegral_of_mem_adjoin_int_roots hz
  have hx_int : IsIntegral ℤ x := isIntegral_algebraMap_iff.mp hx_int_C
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx_int
  obtain ⟨M, hM_rat⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hnorm_int
  have hM_eq : (M : ℚ) = Algebra.norm ℚ x := hM_rat
  have hprod_eq : (∏ u : (ZMod n)ˣ, cyclotomicRingHom n u z) = (M : ℂ) := by
    have hterm : ∀ u : (ZMod n)ˣ, cyclotomicRingHom n u z = (cyclotomicSubfieldAut n u x : ℂ) :=
      fun u ↦ by
        change cyclotomicRingHom n u (x : ℂ) = (cyclotomicSubfieldAut n u x : ℂ)
        rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe]
    simp_rw [hterm]
    rw [← norm_coe_eq_prod_units x, ← hM_eq, Rat.cast_intCast]
  have hM_real : (M : ℝ) = ‖cyclotomicRelNormFour n x‖ ^ 2 := by
    rw [← Rat.cast_intCast (α := ℝ), hM_eq]
    exact ratCast_norm_eq_normSq_cyclotomicRelNormFour h4 x
  have hM_nonneg : 0 ≤ M := by
    have h0 : (0 : ℝ) ≤ (M : ℝ) := hM_real ▸ sq_nonneg _
    exact_mod_cast h0
  refine ⟨M, ⟨hprod_eq, hM_nonneg, hM_real, ?_⟩, ?_⟩
  · intro hM0 p hp hdvd
    refine ⟨brock_turyn_four_squarefreePart (cyclotomicRelNormFour_mem h4 x) hM0 hM_real.symm
      hp hdvd, fun q hq_prime hq2 hq_dvd ↦ ?_⟩
    have hM_half : ‖cyclotomicHalfNormPrime n q x‖ ^ 2 = (M : ℝ) := by
      rw [← ratCast_norm_eq_normSq_cyclotomicHalfNormPrime hq_prime hq2 hq_dvd x, ← hM_eq,
        Rat.cast_intCast]
    exact brock_turyn_prime_squarefreePart hq_prime hq2
      (cyclotomicHalfNormPrime_mem hq_prime.ne_zero hq_dvd x) hM0 hM_half hp hdvd
  · rintro M' ⟨hprod', -, -, -⟩
    exact Int.cast_injective (hprod'.symm.trans hprod_eq)

/-- Non-existence witness at $(n, m) = (4, 3)$: the integer $3$ is not the norm square of any
element of $\mathbb{Q}(i)$. -/
theorem not_exists_mem_cyclotomicIntermediateField_four_normSq_eq_three :
    ¬ ∃ z ∈ cyclotomicIntermediateField 4, ‖z‖ ^ 2 = 3 := by
  rintro ⟨z, hz, hzm⟩
  have h3 : ‖z‖ ^ 2 = ((3 : ℤ) : ℝ) := by simpa using hzm
  have hsqfree : Squarefree (3 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_three)).squarefree
  have hdvd : ((3 : ℕ) : ℤ) ∣ ((3 : ℤ) : ℚ).squarefreePart := by
    rw [Rat.squarefreePart_intCast_of_squarefree hsqfree]; exact dvd_rfl
  rcases brock_turyn_four_squarefreePart hz (by norm_num) h3 Nat.prime_three hdvd with h | h <;>
    omega

/-- Sharpness witness at $(n, m) = (7, 2)$: the Gauss quadratic period sum
$1 + \zeta_7 + \zeta_7^2 + \zeta_7^4 \in \mathbb{Q}(\zeta_7)$ has norm square $2$, realizing the
prime $p = 2$ of odd multiplicative order $\mathrm{ord}_7(2) = 3 > 1$. -/
theorem exists_mem_cyclotomicIntermediateField_seven_normSq_eq_two :
    ∃ z ∈ cyclotomicIntermediateField 7,
      ‖z‖ ^ 2 = 2 ∧ orderOf (2 : ZMod 7) = 3 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hζ7 : ζ ^ 7 = 1 := hζ.pow_eq_one
  have hζ_mem : ζ ∈ cyclotomicIntermediateField 7 :=
    mem_cyclotomicIntermediateField_of_pow_eq_one hζ7
  let z : ℂ := 1 + ζ + ζ ^ 2 + ζ ^ 4
  have hz_mem : z ∈ cyclotomicIntermediateField 7 :=
    add_mem (add_mem (add_mem (one_mem _) hζ_mem) (pow_mem hζ_mem 2)) (pow_mem hζ_mem 4)
  have hgeom : ∑ i ∈ Finset.range 7, ζ ^ i = 0 := hζ.geom_sum_eq_zero (by norm_num)
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    simpa [Finset.sum_range_succ, pow_zero, pow_one, add_assoc] using hgeom
  have hstar_ζ : star ζ = ζ ^ 6 := by
    have h1 := pow_val_neg_one_eq_star_of_pow_eq_one hζ7
    have hval : ((-1 : (ZMod 7)ˣ) : ZMod 7).val = 6 := by decide
    rwa [hval, eq_comm] at h1
  have hpow12 : (ζ ^ 6) ^ 2 = ζ ^ 5 := by
    calc
      (ζ ^ 6) ^ 2 = ζ ^ 7 * ζ ^ 5 := by ring
      _ = ζ ^ 5 := by rw [hζ7, one_mul]
  have hpow24 : (ζ ^ 6) ^ 4 = ζ ^ 3 := by
    calc
      (ζ ^ 6) ^ 4 = (ζ ^ 7) ^ 3 * ζ ^ 3 := by ring
      _ = ζ ^ 3 := by rw [hζ7, one_pow, one_mul]
  have hstar_z : star z = 1 + ζ ^ 6 + ζ ^ 5 + ζ ^ 3 := by
    simp [z, hstar_ζ, hpow12, hpow24]
  have hprod : z * star z = 2 := by
    rw [hstar_z]
    dsimp only [z]
    linear_combination 2 * hsum + (3 + ζ + ζ ^ 2 + ζ ^ 3) * hζ7
  have hnormSq : ‖z‖ ^ 2 = 2 := by
    have hC : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
      rw [← normSq_eq_norm_sq, ← mul_conj, ← star_def, hprod]
      norm_num
    exact ofReal_injective hC
  have hord : orderOf (2 : ZMod 7) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  exact ⟨z, hz_mem, hnormSq, hord⟩

end Complex

end IntegerNormObstruction
