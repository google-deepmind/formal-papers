module

public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Teichmuller

import PaperLib.AlgebraicGeometry.Prismatization.CartierWittDivisor
import Mathlib.LinearAlgebra.SModEq.Pow
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Ghost Map Injectivity, Frobenius Lifts, and Dwork's Integrality Lemma

This module establishes the exact $p$-regularity criterion for injectivity of the Witt ghost
homomorphism $w : W(R) \to R^{\mathbb{N}}$, the universal prime-power binomial congruence in any
commutative ring, the theory of Frobenius lifts modulo $p$, and Dwork's unconditional integrality
lemma identifying the exact image of $w : W(R) \to R^{\mathbb{N}}$ with the Dwork ghost subring
$\mathcal{D}_{p, \sigma}(R) \subseteq R^{\mathbb{N}}$ without any $p$-torsion-freeness hypothesis
on $R$. When multiplication by $p$ is injective on $R$, $w$ restricts to a canonical ring
isomorphism $W(R) \xrightarrow{\sim} \mathcal{D}_{p, \sigma}(R)$, specializing over $\mathbb{Z}$
(with $\sigma = \mathrm{id}_{\mathbb{Z}}$) to the congruence characterization
$g_{n + 1} \equiv g_n \pmod{p^{n + 1} \mathbb{Z}}$.

## Main declarations

- `WittVector.ghostMap_injective_iff`, `WittVector.ghostMap_injective_of_isSMulRegular`,
  `WittVector.ker_ghostMap_eq_bot_iff`, `WittVector.ext_of_isSMulRegular`,
  `WittVector.ghostMap_injective_int`, `WittVector.exists_ne_zero_mem_ker_ghostMap_zmod`:
  injectivity of `WittVector.ghostMap` iff `IsSMulRegular R (p : R)`, ghost extensionality over
  $p$-regular rings, and nontrivial witnesses over `ℤ` and `ZMod p`.
- `WittVector.pow_add_dvd_pow_prime_pow_sub`, `WittVector.pow_succ_dvd_pow_prime_pow_sub`:
  universal prime-power binomial congruences in arbitrary commutative rings.
- `WittVector.IsModPFrobeniusLift`, `WittVector.IsModPFrobeniusLift.pow_succ_dvd_apply_pow_sub`,
  `WittVector.IsModPFrobeniusLift.comp`, `WittVector.IsModPFrobeniusLift.congr_ringEquiv`,
  `WittVector.instIsModPFrobeniusLiftIdInt`,
  `WittVector.instIsModPFrobeniusLiftFrobeniusCharP`,
  `WittVector.instIsModPFrobeniusLiftWittFrobenius`,
  `WittVector.not_isModPFrobeniusLift_id_polynomial_zmod`: Frobenius lifts modulo $p$, prime-power
  congruences, composition with mod-$p$ identity lifts and ring-equivalence transfer, canonical
  instances, and negative witness on `Polynomial (ZMod p)`.
- `WittVector.dworkSubring`, `WittVector.pow_succ_dvd_ghostComponent_succ_sub_apply`,
  `WittVector.ghostMap_mem_dworkSubring`, `WittVector.ghostMap_range_eq_dworkSubring`,
  `WittVector.dworkSubring_eq_of_isModPFrobeniusLift`, `WittVector.toDworkSubring`,
  `WittVector.dworkRingEquiv`: the Dwork ghost subring, unconditional image characterization,
  independence from the choice of Frobenius lift, and canonical isomorphism under $p$-regularity.
- `WittVector.mem_range_ghostMap_int_iff`, `WittVector.dworkIntRingEquiv`,
  `WittVector.dworkIntShiftedPow`, `WittVector.dworkIntShiftedPow_ne_intCast_and_ne_teichmuller`,
  `WittVector.natCastSeq_notMem_dworkSubring_int`: specialization over `ℤ` and separation
  witnesses.
-/

public section

namespace WittVector

/-! ### 1. Exact `p`-Regularity Criterion for Ghost Map Injectivity -/

section GhostInjective

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

/-- If scalar multiplication by `(p : R)` is injective on a commutative ring `R`, then the Witt
ghost homomorphism `ghostMap : WittVector p R → ℕ → R` is injective. -/
theorem ghostMap_injective_of_isSMulRegular (hreg : IsSMulRegular R (p : R)) :
    Function.Injective (ghostMap : WittVector p R → ℕ → R) := by
  intro x y hxy
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm : ghostComponent m x = ghostComponent m y := congrFun hxy m
    rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
      Finset.sum_range_succ, Finset.sum_range_succ, tsub_self, pow_zero, pow_one, pow_one] at hm
    have hsum : ∑ i ∈ Finset.range m, (p : R) ^ i * x.coeff i ^ p ^ (m - i) =
        ∑ i ∈ Finset.range m, (p : R) ^ i * y.coeff i ^ p ^ (m - i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    rw [hsum] at hm
    have hpow : (p : R) ^ m • x.coeff m = (p : R) ^ m • y.coeff m := by
      simpa only [smul_eq_mul] using add_left_cancel hm
    exact (hreg.pow m) hpow

/-- **Exact `p`-regularity criterion for ghost map injectivity**: over any commutative ring `R`,
`ghostMap : WittVector p R → ℕ → R` is injective if and only if multiplication by `(p : R)` is
injective on `R` (`IsSMulRegular R (p : R)`). -/
theorem ghostMap_injective_iff :
    Function.Injective (ghostMap : WittVector p R → ℕ → R) ↔ IsSMulRegular R (p : R) := by
  refine ⟨fun hinj a b hab ↦ ?_, ghostMap_injective_of_isSMulRegular⟩
  let r : R := a - b
  have hpr : (p : R) * r = 0 := by
    have hab' : (p : R) * a = (p : R) * b := by simpa only [smul_eq_mul] using hab
    rw [mul_sub, hab', sub_self]
  have hz : ghostMap (verschiebung (teichmuller p r)) = ghostMap (0 : WittVector p R) := by
    ext (_ | k)
    · simp [ghostComponent_zero_verschiebung]
    · simp only [ghostMap_apply, ghostComponent_verschiebung, ghostComponent_teichmuller, map_zero]
      rcases k with _ | k
      · simpa using hpr
      · have hpos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.out.pos
        rw [← Nat.sub_add_cancel hpos, pow_succ', ← mul_assoc, hpr, zero_mul]
  have hv0 : verschiebung (teichmuller p r) = 0 := hinj hz
  have hr0 : r = 0 := by
    have hc := congrArg (fun w : WittVector p R ↦ w.coeff 1) hv0
    simpa [verschiebung_coeff_succ] using hc
  exact sub_eq_zero.mp hr0

/-- The kernel of `ghostMap : WittVector p R →+* ℕ → R` is trivial if and only if `(p : R)` is
regular on `R`. -/
theorem ker_ghostMap_eq_bot_iff :
    RingHom.ker (ghostMap : WittVector p R →+* ℕ → R) = ⊥ ↔ IsSMulRegular R (p : R) :=
  (RingHom.ker_eq_bot_iff_eq_zero _).trans <|
    (injective_iff_map_eq_zero _).symm.trans ghostMap_injective_iff

/-- Two Witt vectors over a `p`-regular commutative ring `R` are equal if and only if all of their
ghost components agree. -/
theorem ext_of_isSMulRegular (hreg : IsSMulRegular R (p : R)) {x y : WittVector p R} :
    x = y ↔ ∀ n : ℕ, ghostComponent n x = ghostComponent n y := by
  rw [← (ghostMap_injective_of_isSMulRegular hreg).eq_iff, funext_iff]
  rfl

/-- Positive `[Nontrivial]` witness for ghost injectivity: `ghostMap` on `WittVector p ℤ` is
injective. -/
theorem ghostMap_injective_int :
    Function.Injective (ghostMap : WittVector p ℤ → ℕ → ℤ) :=
  ghostMap_injective_of_isSMulRegular fun _ _ h ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (by simpa only [smul_eq_mul] using h)

/-- Negative `[Nontrivial]` witness for ghost injectivity: over `ZMod p`, the nonzero Witt vector
`verschiebung (teichmuller p 1)` lies in the kernel of `ghostMap`. -/
theorem exists_ne_zero_mem_ker_ghostMap_zmod :
    ∃ x : WittVector p (ZMod p),
      x ≠ 0 ∧ x ∈ RingHom.ker (ghostMap : WittVector p (ZMod p) →+* ℕ → ZMod p) := by
  refine ⟨verschiebung (teichmuller p (1 : ZMod p)), ?_, ?_⟩
  · intro h
    have hc := congrArg (fun w : WittVector p (ZMod p) ↦ w.coeff 1) h
    simp only [verschiebung_coeff_succ, teichmuller_coeff_zero, zero_coeff] at hc
    exact one_ne_zero hc
  · rw [RingHom.mem_ker]
    ext (_ | k)
    · simp [ghostComponent_zero_verschiebung]
    · simp [ghostComponent_verschiebung]

end GhostInjective

/-! ### 2. Prime-Power Binomial Congruence -/

section BinomialCongruence

variable {p : ℕ} {R : Type*} [CommRing R]

/-- **Prime-power binomial congruence**: in any commutative ring `R`, for any `p : ℕ`, if `1 ≤ m`
and `(p : R) ^ m ∣ a - b`, then `(p : R) ^ (m + k) ∣ a ^ p ^ k - b ^ p ^ k` for every `k : ℕ`. -/
theorem pow_add_dvd_pow_prime_pow_sub {a b : R} {m : ℕ} (hm : 1 ≤ m)
    (h : (p : R) ^ m ∣ a - b) (k : ℕ) :
    (p : R) ^ (m + k) ∣ a ^ p ^ k - b ^ p ^ k := by
  have hmod : a ^ p ^ k ≡ b ^ p ^ k [SMOD Ideal.span {(p : R)} ^ (m + k)] := by
    induction k with
    | zero =>
      simpa only [pow_zero, pow_one, add_zero, SModEq.sub_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] using h
    | succ k ih =>
      simp_rw [pow_succ _ k, pow_mul, ← add_assoc]
      exact ih.pow_add_one (Ideal.mem_span_singleton_self (p : R)) (by omega)
  simpa only [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hmod

/-- Specialization of `pow_add_dvd_pow_prime_pow_sub` at `m = 1`: if `(p : R) ∣ a - b`, then
`(p : R) ^ (k + 1) ∣ a ^ p ^ k - b ^ p ^ k` for every `k : ℕ`. -/
theorem pow_succ_dvd_pow_prime_pow_sub {a b : R} (h : (p : R) ∣ a - b) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ a ^ p ^ k - b ^ p ^ k := by
  rw [Nat.add_comm k 1]
  exact pow_add_dvd_pow_prime_pow_sub le_rfl (by simpa using h) k

end BinomialCongruence

/-! ### 3. Frobenius Lifts Modulo `p` -/

/-- A ring endomorphism `σ : R →+* R` of a commutative ring `R` is a **Frobenius lift modulo `p`**
if `(p : R)` divides `σ r - r ^ p` for every `r : R`. -/
class IsModPFrobeniusLift (p : ℕ) {R : Type*} [CommRing R] (σ : R →+* R) : Prop where
  /-- Every element `r : R` satisfies `(p : R) ∣ σ r - r ^ p`. -/
  dvd_apply_sub_pow : ∀ r : R, (p : R) ∣ σ r - r ^ p

section FrobeniusLift

/-- Explicit unfolding characterization of `WittVector.IsModPFrobeniusLift`. -/
theorem isModPFrobeniusLift_def (p : ℕ) {R : Type*} [CommRing R] (σ : R →+* R) :
    IsModPFrobeniusLift p σ ↔ ∀ r : R, (p : R) ∣ σ r - r ^ p :=
  ⟨fun h ↦ h.dvd_apply_sub_pow, fun h ↦ ⟨h⟩⟩

/-- Simplification lemma characterizing `IsModPFrobeniusLift p σ` by mod-`p` divisibility. -/
@[simp, grind =]
theorem isModPFrobeniusLift_iff {p : ℕ} {R : Type*} [CommRing R] {σ : R →+* R} :
    IsModPFrobeniusLift p σ ↔ ∀ r : R, (p : R) ∣ σ r - r ^ p :=
  isModPFrobeniusLift_def p σ

/-- For any Frobenius lift `σ : R →+* R` modulo `p`, every `r : R` and `k : ℕ` satisfy
`(p : R) ^ (k + 1) ∣ σ r ^ p ^ k - r ^ p ^ (k + 1)`. -/
theorem IsModPFrobeniusLift.pow_succ_dvd_apply_pow_sub {p : ℕ} {R : Type*}
    [CommRing R] {σ : R →+* R} [IsModPFrobeniusLift p σ] (r : R) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ σ r ^ p ^ k - r ^ p ^ (k + 1) := by
  have hpow : r ^ p ^ (k + 1) = (r ^ p) ^ p ^ k := by rw [pow_succ', pow_mul]
  rw [hpow]
  exact pow_succ_dvd_pow_prime_pow_sub (IsModPFrobeniusLift.dvd_apply_sub_pow (p := p) r) k

/-- Composing a Frobenius lift `τ : R →+* R` modulo `p` with a ring endomorphism `σ : R →+* R`
congruent to the identity modulo `p` (`IsModPFrobeniusLift p τ` and `∀ r, (p : R) ∣ σ r - r`)
produces a Frobenius lift `τ.comp σ` modulo `p`. -/
theorem IsModPFrobeniusLift.comp {p : ℕ} {R : Type*} [CommRing R] {τ σ : R →+* R}
    (hτ : IsModPFrobeniusLift p τ) (hσ : ∀ r : R, (p : R) ∣ σ r - r) :
    IsModPFrobeniusLift p (τ.comp σ) where
  dvd_apply_sub_pow r := by
    rw [RingHom.comp_apply]
    have h1 : (p : R) ∣ τ (σ r) - σ r ^ p := hτ.dvd_apply_sub_pow (σ r)
    have h2 : (p : R) ∣ σ r ^ p - r ^ p :=
      (hσ r).trans (sub_dvd_pow_sub_pow (σ r) r p)
    have h12 := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at h12

/-- Conjugating a Frobenius lift `σ : R →+* R` modulo `p` by a ring isomorphism `e : R ≃+* S`
yields a Frobenius lift modulo `p` on `S`. -/
theorem IsModPFrobeniusLift.congr_ringEquiv {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    {σ : R →+* R} (hσ : IsModPFrobeniusLift p σ) (e : R ≃+* S) :
    IsModPFrobeniusLift p ((e : R →+* S).comp (σ.comp (e.symm : S →+* R))) where
  dvd_apply_sub_pow s := by
    simp only [RingHom.comp_apply]
    obtain ⟨c, hc⟩ := hσ.dvd_apply_sub_pow (e.symm s)
    refine ⟨e c, ?_⟩
    have he := congrArg e hc
    rw [map_sub, map_pow, e.apply_symm_apply, map_mul, map_natCast] at he
    exact he

/-- By Fermat's little theorem, `RingHom.id ℤ` is a Frobenius lift modulo any prime `p`. -/
instance instIsModPFrobeniusLiftIdInt {p : ℕ} [Fact p.Prime] :
    IsModPFrobeniusLift p (RingHom.id ℤ) where
  dvd_apply_sub_pow r := by
    rw [RingHom.id_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]

/-- On any commutative ring `R` of exponential characteristic `p`, the `p`-th power endomorphism
`_root_.frobenius R p` is a Frobenius lift modulo `p`. -/
instance instIsModPFrobeniusLiftFrobeniusCharP {p : ℕ} {R : Type*} [CommRing R] [ExpChar R p] :
    IsModPFrobeniusLift p (_root_.frobenius R p) where
  dvd_apply_sub_pow r := by
    rw [frobenius_def, sub_self]
    exact dvd_zero _

/-- Over any commutative ring `R`, the Witt Frobenius endomorphism `WittVector.frobenius` is a
Frobenius lift modulo `p` on `WittVector p R`. -/
instance instIsModPFrobeniusLiftWittFrobenius {p : ℕ} [hp : Fact p.Prime] {R : Type*}
    [CommRing R] : IsModPFrobeniusLift p (WittVector.frobenius (p := p) (R := R)) where
  dvd_apply_sub_pow x := by
    set u := x.shift 1
    have hx : x = teichmuller p (x.coeff 0) + verschiebung u :=
      eq_teichmuller_add_verschiebung_shift x
    rw [hx, map_add, frobenius_teichmuller_eq_pow, frobenius_verschiebung]
    set t := teichmuller p (x.coeff 0)
    obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp.out t (verschiebung u)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p - 1 = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
      have := hp.out.two_le; omega)
    rw [hc, verschiebung_pow_p, hk, pow_succ']
    exact ⟨u - (p : WittVector p R) ^ k * verschiebung (u ^ p) - t * verschiebung u * c, by ring⟩

/-- Negative `[Nontrivial]` witness for `IsModPFrobeniusLift`: on `Polynomial (ZMod p)`, the
identity endomorphism is not a Frobenius lift modulo `p`, because `(p : Polynomial (ZMod p)) = 0`
while `X - X ^ p ≠ 0`. -/
theorem not_isModPFrobeniusLift_id_polynomial_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsModPFrobeniusLift p (RingHom.id (Polynomial (ZMod p))) := by
  intro h
  have hdvd := h.dvd_apply_sub_pow Polynomial.X
  rw [RingHom.id_apply, CharP.cast_eq_zero (Polynomial (ZMod p)) p, zero_dvd_iff,
    sub_eq_zero] at hdvd
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff 1) hdvd
  rw [Polynomial.coeff_X_one, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h1 ↦
    (hp.out.ne_one h1.symm).elim] at hcoeff
  exact one_ne_zero hcoeff

end FrobeniusLift

/-! ### 4. Dwork Ghost Subring and Unconditional Dwork Integrality Lemma -/

section DworkSubring

variable {p : ℕ} {R : Type*} [CommRing R]

variable (p) in
/-- The **Dwork ghost subring** $\mathcal{D}_{p, \sigma}(R) \subseteq R^{\mathbb{N}}$ attached to a
natural number `p` and a ring endomorphism `σ : R →+* R`, consisting of all sequences `g : ℕ → R`
such that `(p : R) ^ (n + 1)` divides `g (n + 1) - σ (g n)` for every `n : ℕ`. -/
@[expose]
def dworkSubring (σ : R →+* R) : Subring (ℕ → R) where
  carrier := {g : ℕ → R | ∀ n : ℕ, (p : R) ^ (n + 1) ∣ g (n + 1) - σ (g n)}
  mul_mem' {g h} hg hh n := by
    change (p : R) ^ (n + 1) ∣ g (n + 1) * h (n + 1) - σ (g n * h n)
    have heq : g (n + 1) * h (n + 1) - σ (g n * h n) =
        (g (n + 1) - σ (g n)) * h (n + 1) + σ (g n) * (h (n + 1) - σ (h n)) := by
      rw [map_mul]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left (hg n) _) (dvd_mul_of_dvd_right (hh n) _)
  one_mem' n := by
    change (p : R) ^ (n + 1) ∣ 1 - σ 1
    rw [map_one, sub_self]
    exact dvd_zero _
  add_mem' {g h} hg hh n := by
    change (p : R) ^ (n + 1) ∣ g (n + 1) + h (n + 1) - σ (g n + h n)
    have heq : g (n + 1) + h (n + 1) - σ (g n + h n) =
        (g (n + 1) - σ (g n)) + (h (n + 1) - σ (h n)) := by
      rw [map_add]; ring
    rw [heq]
    exact dvd_add (hg n) (hh n)
  zero_mem' n := by
    change (p : R) ^ (n + 1) ∣ 0 - σ 0
    rw [map_zero, sub_self]
    exact dvd_zero _
  neg_mem' {g} hg n := by
    change (p : R) ^ (n + 1) ∣ -g (n + 1) - σ (-g n)
    have heq : -g (n + 1) - σ (-g n) = -(g (n + 1) - σ (g n)) := by
      rw [map_neg]; ring
    rw [heq]
    exact (hg n).neg_right

variable (p) in
/-- Carrier-set characterization of `WittVector.dworkSubring`. -/
theorem dworkSubring_def (σ : R →+* R) :
    (dworkSubring p σ : Set (ℕ → R)) =
      {g : ℕ → R | ∀ n : ℕ, (p : R) ^ (n + 1) ∣ g (n + 1) - σ (g n)} :=
  rfl

/-- Membership criterion for `WittVector.dworkSubring p σ`. -/
@[simp, grind =]
theorem mem_dworkSubring_iff {σ : R →+* R} {g : ℕ → R} :
    g ∈ dworkSubring p σ ↔ ∀ n : ℕ, (p : R) ^ (n + 1) ∣ g (n + 1) - σ (g n) :=
  Iff.rfl

end DworkSubring

section DworkIntegrality

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- For any Frobenius lift `σ : R →+* R` modulo `p` and any Witt vector `x : WittVector p R`,
`(p : R) ^ (n + 1)` divides `ghostComponent (n + 1) x - σ (ghostComponent n x)` for all `n : ℕ`. -/
theorem pow_succ_dvd_ghostComponent_succ_sub_apply {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (x : WittVector p R) (n : ℕ) :
    (p : R) ^ (n + 1) ∣ ghostComponent (n + 1) x - σ (ghostComponent n x) :=
  (TauCeti.WittVector.mem_range_ghostMap_iff σ
    (IsModPFrobeniusLift.dvd_apply_sub_pow (p := p)) (ghostMap x)).mp ⟨x, rfl⟩ n

/-- Every Witt ghost sequence `ghostMap x` lies in `dworkSubring p σ`. -/
theorem ghostMap_mem_dworkSubring {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (x : WittVector p R) : ghostMap x ∈ dworkSubring p σ :=
  pow_succ_dvd_ghostComponent_succ_sub_apply x

/-- As subrings of `ℕ → R`, the range of `ghostMap : WittVector p R →+* ℕ → R` coincides with
`dworkSubring p σ`. -/
theorem ghostMap_range_eq_dworkSubring {σ : R →+* R} [IsModPFrobeniusLift p σ] :
    (ghostMap (p := p) (R := R)).range = dworkSubring p σ :=
  Subring.ext fun g ↦ (RingHom.mem_range).trans
    (TauCeti.WittVector.mem_range_ghostMap_iff σ
      (IsModPFrobeniusLift.dvd_apply_sub_pow (p := p)) g)

/-- The Dwork ghost subring `dworkSubring p σ` is independent of the choice of Frobenius lift
`σ : R →+* R` modulo `p`. -/
theorem dworkSubring_eq_of_isModPFrobeniusLift (σ τ : R →+* R) [IsModPFrobeniusLift p σ]
    [IsModPFrobeniusLift p τ] : dworkSubring p σ = dworkSubring p τ := by
  rw [← ghostMap_range_eq_dworkSubring (σ := σ), ← ghostMap_range_eq_dworkSubring (σ := τ)]

variable (p) in
/-- Corestriction of `WittVector.ghostMap` to the Dwork ghost subring `dworkSubring p σ` as a
ring homomorphism. -/
@[expose] noncomputable def toDworkSubring (σ : R →+* R) [IsModPFrobeniusLift p σ] :
    WittVector p R →+* dworkSubring p σ :=
  (ghostMap (p := p) (R := R)).codRestrict (dworkSubring p σ) ghostMap_mem_dworkSubring

variable (p) in
/-- Explicit unfolding of `WittVector.toDworkSubring`. -/
theorem toDworkSubring_def (σ : R →+* R) [IsModPFrobeniusLift p σ] :
    toDworkSubring p σ =
      (ghostMap (p := p) (R := R)).codRestrict (dworkSubring p σ) ghostMap_mem_dworkSubring :=
  rfl

/-- Coercing `toDworkSubring p σ x` back to `ℕ → R` recovers `ghostMap x`. -/
@[simp, grind =]
theorem coe_toDworkSubring_apply {σ : R →+* R} [IsModPFrobeniusLift p σ] (x : WittVector p R) :
    (toDworkSubring p σ x : ℕ → R) = ghostMap x :=
  rfl

/-- By Dwork's integrality lemma, `toDworkSubring p σ` is unconditionally surjective over every
commutative ring `R`. -/
theorem toDworkSubring_surjective {σ : R →+* R} [IsModPFrobeniusLift p σ] :
    Function.Surjective (toDworkSubring p σ) := by
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := (TauCeti.WittVector.mem_range_ghostMap_iff σ
    (IsModPFrobeniusLift.dvd_apply_sub_pow (p := p)) g).mpr hg
  exact ⟨x, Subtype.ext hx⟩

/-- **Dwork ghost subring isomorphism**: when scalar multiplication by `(p : R)` is injective on
`R`, `toDworkSubring p σ` upgrades to a canonical ring isomorphism
`WittVector p R ≃+* dworkSubring p σ`. -/
@[expose] noncomputable def dworkRingEquiv {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (hreg : IsSMulRegular R (p : R)) : WittVector p R ≃+* dworkSubring p σ :=
  RingEquiv.ofBijective (toDworkSubring p σ)
    ⟨fun _ _ hxy ↦ ghostMap_injective_of_isSMulRegular hreg (congrArg Subtype.val hxy),
      toDworkSubring_surjective⟩

/-- Explicit unfolding of `WittVector.dworkRingEquiv`. -/
theorem dworkRingEquiv_def {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (hreg : IsSMulRegular R (p : R)) :
    dworkRingEquiv (σ := σ) hreg =
      RingEquiv.ofBijective (toDworkSubring p σ)
        ⟨fun _ _ hxy ↦ ghostMap_injective_of_isSMulRegular hreg (congrArg Subtype.val hxy),
          toDworkSubring_surjective⟩ :=
  rfl

/-- Coercing `dworkRingEquiv hreg x` back to `ℕ → R` recovers `ghostMap x`. -/
@[simp, grind =]
theorem coe_dworkRingEquiv_apply {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (hreg : IsSMulRegular R (p : R)) (x : WittVector p R) :
    (dworkRingEquiv (σ := σ) hreg x : ℕ → R) = ghostMap x :=
  rfl

/-- Applying `ghostMap` to `(dworkRingEquiv hreg).symm g` recovers the underlying sequence `g`. -/
@[simp, grind =]
theorem ghostMap_dworkRingEquiv_symm {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (hreg : IsSMulRegular R (p : R)) (g : dworkSubring p σ) :
    ghostMap ((dworkRingEquiv (σ := σ) hreg).symm g) = (g : ℕ → R) :=
  congrArg Subtype.val ((dworkRingEquiv (σ := σ) hreg).apply_symm_apply g)

/-- The `n`-th ghost component of `(dworkRingEquiv hreg).symm g` equals `(g : ℕ → R) n`. -/
@[simp, grind =]
theorem ghostComponent_dworkRingEquiv_symm {σ : R →+* R} [IsModPFrobeniusLift p σ]
    (hreg : IsSMulRegular R (p : R)) (g : dworkSubring p σ) (n : ℕ) :
    ghostComponent n ((dworkRingEquiv (σ := σ) hreg).symm g) = (g : ℕ → R) n :=
  congrFun (ghostMap_dworkRingEquiv_symm hreg g) n

end DworkIntegrality

/-! ### 5. Specialization over `ℤ` and Separation Witnesses -/

section DworkInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Dwork's criterion over `ℤ`**: a sequence `g : ℕ → ℤ` lies in the range of
`ghostMap : WittVector p ℤ → ℕ → ℤ` if and only if `(p : ℤ) ^ (n + 1) ∣ g (n + 1) - g n` for every
`n : ℕ`. -/
theorem mem_range_ghostMap_int_iff {g : ℕ → ℤ} :
    g ∈ Set.range (ghostMap : WittVector p ℤ → ℕ → ℤ) ↔
      ∀ n : ℕ, ((p : ℤ) ^ (n + 1)) ∣ g (n + 1) - g n :=
  TauCeti.WittVector.mem_range_ghostMap_iff (RingHom.id ℤ)
    (IsModPFrobeniusLift.dvd_apply_sub_pow (p := p)) g

/-- Canonical ring isomorphism `WittVector p ℤ ≃+* dworkSubring p (RingHom.id ℤ)`. -/
@[expose] noncomputable def dworkIntRingEquiv :
    WittVector p ℤ ≃+* dworkSubring p (RingHom.id ℤ) :=
  dworkRingEquiv (p := p) (σ := RingHom.id ℤ) fun _ _ h ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (by simpa only [smul_eq_mul] using h)

/-- Explicit unfolding of `WittVector.dworkIntRingEquiv`. -/
theorem dworkIntRingEquiv_def :
    dworkIntRingEquiv (p := p) =
      dworkRingEquiv (p := p) (σ := RingHom.id ℤ) fun _ _ h ↦
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          (by simpa only [smul_eq_mul] using h) :=
  rfl

/-- Coercing `dworkIntRingEquiv x` back to `ℕ → ℤ` recovers `ghostMap x`. -/
@[simp, grind =]
theorem coe_dworkIntRingEquiv_apply (x : WittVector p ℤ) :
    (dworkIntRingEquiv x : ℕ → ℤ) = ghostMap x :=
  rfl

/-- Applying `ghostMap` to `dworkIntRingEquiv.symm g` recovers the underlying integer sequence
`g`. -/
@[simp, grind =]
theorem ghostMap_dworkIntRingEquiv_symm (g : dworkSubring p (RingHom.id ℤ)) :
    ghostMap (dworkIntRingEquiv.symm g) = (g : ℕ → ℤ) :=
  ghostMap_dworkRingEquiv_symm _ g

/-- The `n`-th ghost component of `dworkIntRingEquiv.symm g` equals `(g : ℕ → ℤ) n`. -/
@[simp, grind =]
theorem ghostComponent_dworkIntRingEquiv_symm (g : dworkSubring p (RingHom.id ℤ)) (n : ℕ) :
    ghostComponent n (dworkIntRingEquiv.symm g) = (g : ℕ → ℤ) n :=
  ghostComponent_dworkRingEquiv_symm _ g n

variable (p) in
/-- The unique Witt vector in `WittVector p ℤ` whose `n`-th ghost component equals
`1 + (p : ℤ) ^ (n + 1)` for all `n : ℕ`, constructed via Dwork's isomorphism over `ℤ`. -/
@[expose] noncomputable def dworkIntShiftedPow : WittVector p ℤ :=
  dworkIntRingEquiv.symm ⟨fun n ↦ 1 + (p : ℤ) ^ (n + 1), fun n ↦ by
    rw [RingHom.id_apply]
    refine ⟨(p : ℤ) - 1, ?_⟩
    rw [pow_succ]
    ring⟩

variable (p) in
/-- Explicit unfolding of `WittVector.dworkIntShiftedPow`. -/
theorem dworkIntShiftedPow_def :
    dworkIntShiftedPow p =
      dworkIntRingEquiv.symm ⟨fun n ↦ 1 + (p : ℤ) ^ (n + 1), fun n ↦ by
        rw [RingHom.id_apply]
        refine ⟨(p : ℤ) - 1, ?_⟩
        rw [pow_succ]
        ring⟩ :=
  rfl

/-- The `n`-th ghost component of `dworkIntShiftedPow p` equals `1 + (p : ℤ) ^ (n + 1)`. -/
@[simp, grind =]
theorem ghostComponent_dworkIntShiftedPow (n : ℕ) :
    ghostComponent n (dworkIntShiftedPow p) = 1 + (p : ℤ) ^ (n + 1) := by
  rw [dworkIntShiftedPow_def, ghostComponent_dworkIntRingEquiv_symm]

/-- Positive separation witness in `WittVector p ℤ`: `dworkIntShiftedPow p` is neither a scalar
integer cast `(m : WittVector p ℤ)` nor a Teichmüller representative `teichmuller p a`. -/
theorem dworkIntShiftedPow_ne_intCast_and_ne_teichmuller :
    (∀ m : ℤ, dworkIntShiftedPow p ≠ (m : WittVector p ℤ)) ∧
      (∀ a : ℤ, dworkIntShiftedPow p ≠ teichmuller p a) := by
  refine ⟨fun m hm ↦ ?_, fun a ha ↦ ?_⟩
  · have h0 := congrArg (ghostComponent 0) hm
    have h1 := congrArg (ghostComponent 1) hm
    rw [ghostComponent_dworkIntShiftedPow, pow_one, map_intCast, Int.cast_id] at h0
    rw [ghostComponent_dworkIntShiftedPow, map_intCast, Int.cast_id, ← h0] at h1
    have hp2 : 2 ≤ p := hp.out.two_le
    have hlt : 1 + p < 1 + p ^ 2 := by nlinarith
    exact (ne_of_gt (by exact_mod_cast hlt)) h1
  · have h0 := congrArg (ghostComponent 0) ha
    have h1 := congrArg (ghostComponent 1) ha
    rw [ghostComponent_dworkIntShiftedPow, pow_one, ghostComponent_teichmuller, pow_zero,
      pow_one] at h0
    rw [ghostComponent_dworkIntShiftedPow, ghostComponent_teichmuller, pow_one, ← h0] at h1
    have hp2 : 2 ≤ p := hp.out.two_le
    have hlt1 : 1 + p ^ 2 < (1 + p) ^ 2 := by nlinarith
    have hle2 : (1 + p) ^ 2 ≤ (1 + p) ^ p := Nat.pow_le_pow_right (by omega) hp2
    exact (ne_of_lt (by exact_mod_cast hlt1.trans_le hle2)) h1

/-- Negative `[Nontrivial]` witness for `dworkSubring`: the sequence `n ↦ (n : ℤ)` does not belong
to `dworkSubring p (RingHom.id ℤ)`. -/
theorem natCastSeq_notMem_dworkSubring_int :
    (fun n : ℕ ↦ (n : ℤ)) ∉ dworkSubring p (RingHom.id ℤ) := by
  intro h
  have h0 := (mem_dworkSubring_iff.mp h) 0
  simp only [Nat.zero_add, pow_one, Nat.cast_one, Nat.cast_zero, RingHom.id_apply, sub_zero] at h0
  exact hp.out.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp h0))

end DworkInt

end WittVector
