module

public import PaperLib.RingTheory.WittVector.GaloisRing.Basic

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.WittVector.AdicLift

/-!
# Galois Rings: Generalized Frobenius Trace and Categoricity

This module develops the generalized Frobenius trace `Tr : W_n(k) →+ ZMod (p ^ n)` over a finite
field `k` of characteristic `p`, proves its `(ZMod (p ^ n))`-linearity, Frobenius invariance,
truncation compatibility, and surjectivity, and establishes the axiomatic characterization
`PaperLib.IsGaloisRing R p n s` and categoricity theorem `R ≃+* PaperLib.GaloisRing p n s`.

## Main declarations

* `PaperLib.TruncatedWittVector.galoisTrace`, `PaperLib.TruncatedWittVector.galoisTrace_apply`,
  `PaperLib.TruncatedWittVector.primeWittHom_galoisTrace`,
  `PaperLib.TruncatedWittVector.galoisTrace_primeWittHom_mul`,
  `PaperLib.TruncatedWittVector.galoisTrace_frobeniusEquiv`,
  `PaperLib.TruncatedWittVector.galoisTrace_truncate`,
  `PaperLib.TruncatedWittVector.galoisTrace_surjective`: generalized Frobenius trace
  `W_n(k) →+ ZMod (p ^ n)` and its algebraic and functorial properties.
* `PaperLib.IsGaloisRing`, `PaperLib.isGaloisRing_def`, `PaperLib.isGaloisRing_iff`,
  `PaperLib.RingEquiv.isGaloisRing_iff`: axiomatic characterization of finite Galois rings
  `GR(p ^ n, p ^ (n * s))`.
* `PaperLib.GaloisRing.natCard_eq`, `PaperLib.GaloisRing.ringEquivZMod`,
  `PaperLib.GaloisRing.ringEquivGaloisField`, `PaperLib.GaloisRing.instIsGaloisRing`,
  `PaperLib.IsGaloisRing.natCard_residueField`,
  `PaperLib.IsGaloisRing.nonempty_residueField_ringEquiv`,
  `PaperLib.IsGaloisRing.nonempty_ringEquiv_galoisRing`: boundary identifications and categoricity
  of Galois rings up to ring isomorphism.

## References

* Deng-Ming Xu, Chen Meng, Gang Wang, Fang-Wei Fu, *The Jacobi sums over Galois rings of
  arbitrary characters and their applications in constructing asymptotically optimal codebooks*,
  arXiv:2105.14177 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped PaperLib.TruncatedWittVector

namespace TruncatedWittVector

open _root_.TruncatedWittVector

/-! ### 1. Generalized Frobenius Trace -/

section GaloisTrace

variable {p n : ℕ} [hp : Fact p.Prime] {k : Type*}

private noncomputable def finrankZMod (p : ℕ) (k : Type*) [Field k] [CharP k p] : ℕ :=
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  Module.finrank (ZMod p) k

private theorem finrankZMod_eq [Field k] [CharP k p] [Module (ZMod p) k] :
    finrankZMod p k = Module.finrank (ZMod p) k := by
  dsimp only [finrankZMod]
  have hmod : (ZMod.algebra k p).toModule = ‹Module (ZMod p) k› := Subsingleton.elim _ _
  exact congrArg (@Module.finrank (ZMod p) k _ _) hmod

private theorem finrankZMod_pos [Field k] [Finite k] [CharP k p] : 0 < finrankZMod p k := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  exact Module.finrank_pos

private theorem coeff_frobeniusEquiv_pow [CommRing k] [CharP k p] [PerfectRing k p]
    (j : ℕ) (x : TruncatedWittVector p n k) (i : Fin n) :
    ((frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x).coeff i = x.coeff i ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change (frobeniusEquiv ((frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x)).coeff i = _
    rw [_root_.TruncatedWittVector.frobeniusEquiv_apply, coeff_frobeniusEnd, ih, pow_succ, pow_mul]

private theorem frobeniusEquiv_pow_finrankZMod_eq_one [Field k] [Finite k] [CharP k p] :
    (frobeniusEquiv (p := p) (n := n) (R := k) ^ finrankZMod p k) = 1 := by
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  ext x i
  rw [coeff_frobeniusEquiv_pow, finrankZMod_eq, FiniteField.pow_finrank_eq_card p k,
    FiniteField.pow_card]
  rfl

private theorem sum_frobeniusEquiv_shift [Field k] [Finite k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    (∑ j ∈ Finset.range (finrankZMod p k),
      (frobeniusEquiv (p := p) (n := n) (R := k) ^ (j + 1)) x) =
      ∑ j ∈ Finset.range (finrankZMod p k),
        (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x := by
  have hd_pos : 0 < finrankZMod p k := finrankZMod_pos
  conv_rhs => rw [← Nat.sub_add_cancel hd_pos, Finset.sum_range_succ']
  rw [← Nat.sub_add_cancel hd_pos, Finset.sum_range_succ, Nat.sub_add_cancel hd_pos, pow_zero,
    frobeniusEquiv_pow_finrankZMod_eq_one, add_comm]

private theorem sum_frobeniusEquiv_mem_fixedSubring [Field k] [Finite k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    (∑ j ∈ Finset.range (finrankZMod p k),
      (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x) ∈ frobeniusFixedSubring p n k := by
  rw [mem_frobeniusFixedSubring_iff, ← _root_.TruncatedWittVector.frobeniusEquiv_apply, map_sum]
  have hshift : (∑ j ∈ Finset.range (finrankZMod p k),
      frobeniusEquiv ((frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x)) =
      ∑ j ∈ Finset.range (finrankZMod p k),
        (frobeniusEquiv (p := p) (n := n) (R := k) ^ (j + 1)) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    rfl
  rw [hshift, sum_frobeniusEquiv_shift]

/-- The **generalized Frobenius trace** `Tr : W_n(k) →+ ZMod (p ^ n)` over a finite field `k` of
characteristic `p`, defined by mapping `∑_{j < [k : 𝔽_p]} F_n^j(x)` along the canonical isomorphism
`W_n(k)^{F_n = 1} ≃+* ZMod (p ^ n)`. -/
noncomputable def galoisTrace [Field k] [Fintype k] [CharP k p] :
    TruncatedWittVector p n k →+ ZMod (p ^ n) :=
  let sumHom : TruncatedWittVector p n k →+ frobeniusFixedSubring p n k :=
    { toFun := fun x ↦
        ⟨∑ j ∈ Finset.range (finrankZMod p k),
          (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x,
          sum_frobeniusEquiv_mem_fixedSubring x⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp [Finset.sum_add_distrib]) }
  (zmodPowEquivFrobeniusFixedSubring p n k).symm.toAddMonoidHom.comp sumHom

/-- Explicit evaluation of `PaperLib.TruncatedWittVector.galoisTrace` via
`zmodPowEquivFrobeniusFixedSubring`. -/
theorem galoisTrace_apply [Field k] [Fintype k] [CharP k p] [Module (ZMod p) k]
    (x : TruncatedWittVector p n k) :
    galoisTrace x =
      (zmodPowEquivFrobeniusFixedSubring p n k).symm
        ⟨∑ j ∈ Finset.range (Module.finrank (ZMod p) k),
          (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x,
          by simpa only [← finrankZMod_eq] using sum_frobeniusEquiv_mem_fixedSubring x⟩ := by
  dsimp only [galoisTrace]
  change (zmodPowEquivFrobeniusFixedSubring p n k).symm _ = _
  refine congrArg _ (Subtype.ext ?_)
  change ∑ j ∈ Finset.range (finrankZMod p k),
    (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x = _
  rw [finrankZMod_eq]

/-- Applying `primeWittHom p n k` to `galoisTrace x` recovers the Frobenius orbit sum
`∑_{j < [k : 𝔽_p]} F_n^j(x)`. -/
@[simp, grind =] theorem primeWittHom_galoisTrace [Field k] [Fintype k] [CharP k p]
    [Module (ZMod p) k] (x : TruncatedWittVector p n k) :
    primeWittHom p n k (galoisTrace x) =
      ∑ j ∈ Finset.range (Module.finrank (ZMod p) k),
        (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x := by
  rw [galoisTrace_apply, ← coe_zmodPowEquivFrobeniusFixedSubring_apply, RingEquiv.apply_symm_apply]

private theorem primeWittHom_galoisTrace_finrankZMod [Field k] [Fintype k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    primeWittHom p n k (galoisTrace x) =
      ∑ j ∈ Finset.range (finrankZMod p k),
        (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) x := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  rw [primeWittHom_galoisTrace, finrankZMod_eq]

/-- `(ZMod (p ^ n))`-linearity of `PaperLib.TruncatedWittVector.galoisTrace` along
`primeWittHom p n k`. -/
theorem galoisTrace_primeWittHom_mul [Field k] [Fintype k] [CharP k p]
    (c : ZMod (p ^ n)) (x : TruncatedWittVector p n k) :
    galoisTrace (primeWittHom p n k c * x) = c * galoisTrace x := by
  have hpow : ∀ m : ℕ, (frobeniusEquiv (p := p) (n := n) (R := k) ^ m)
      (primeWittHom p n k c) = primeWittHom p n k c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change frobeniusEquiv ((frobeniusEquiv (p := p) (n := n) (R := k) ^ m)
        (primeWittHom p n k c)) = _
      rw [ih, _root_.TruncatedWittVector.frobeniusEquiv_apply, frobeniusEnd_primeWittHom]
  apply primeWittHom_injective p n k
  rw [map_mul (primeWittHom p n k), primeWittHom_galoisTrace_finrankZMod,
    primeWittHom_galoisTrace_finrankZMod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, hpow j]

/-- `PaperLib.TruncatedWittVector.galoisTrace` is invariant under the Frobenius endomorphism
`frobeniusEnd`. -/
@[simp, grind =] theorem galoisTrace_frobeniusEnd [Field k] [Fintype k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    galoisTrace (frobeniusEnd x) = galoisTrace x := by
  rw [← _root_.TruncatedWittVector.frobeniusEquiv_apply]
  apply primeWittHom_injective p n k
  rw [primeWittHom_galoisTrace_finrankZMod, primeWittHom_galoisTrace_finrankZMod]
  have hshift : (∑ j ∈ Finset.range (finrankZMod p k),
      (frobeniusEquiv (p := p) (n := n) (R := k) ^ j) (frobeniusEquiv x)) =
      ∑ j ∈ Finset.range (finrankZMod p k),
        (frobeniusEquiv (p := p) (n := n) (R := k) ^ (j + 1)) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    rfl
  rw [hshift, sum_frobeniusEquiv_shift]

/-- `PaperLib.TruncatedWittVector.galoisTrace` is invariant under the Frobenius automorphism
`frobeniusEquiv`. -/
theorem galoisTrace_frobeniusEquiv [Field k] [Fintype k] [CharP k p]
    (x : TruncatedWittVector p n k) :
    galoisTrace (frobeniusEquiv x) = galoisTrace x := by
  rw [_root_.TruncatedWittVector.frobeniusEquiv_apply, galoisTrace_frobeniusEnd]

/-- Compatibility of `PaperLib.TruncatedWittVector.galoisTrace` with truncation
`W_n(k) →+* W_m(k)` (`m ≤ n`). -/
theorem galoisTrace_truncate [Field k] [Fintype k] [CharP k p] {m : ℕ} (hm : m ≤ n)
    (x : TruncatedWittVector p n k) :
    ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (galoisTrace x) =
      galoisTrace (truncate hm x) := by
  have hcomm : ∀ r : ℕ, truncate hm ((frobeniusEquiv (p := p) (n := n) (R := k) ^ r) x) =
      (frobeniusEquiv (p := p) (n := m) (R := k) ^ r) (truncate hm x) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ']
      change truncate hm (frobeniusEquiv ((frobeniusEquiv (p := p) (n := n) (R := k) ^ r) x)) =
        frobeniusEquiv ((frobeniusEquiv (p := p) (n := m) (R := k) ^ r) (truncate hm x))
      rw [_root_.TruncatedWittVector.frobeniusEquiv_apply,
        _root_.TruncatedWittVector.frobeniusEquiv_apply, truncate_frobeniusEnd hm, ih]
  apply primeWittHom_injective p m k
  rw [← truncate_primeWittHom hm, primeWittHom_galoisTrace_finrankZMod,
    primeWittHom_galoisTrace_finrankZMod, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hcomm j

/-- `PaperLib.TruncatedWittVector.galoisTrace : W_n(k) →+ ZMod (p ^ n)` is surjective for every
`n : ℕ`. -/
theorem galoisTrace_surjective [Field k] [Fintype k] [CharP k p] :
    Function.Surjective (galoisTrace (p := p) (n := n) (k := k)) := by
  cases n with
  | zero =>
    intro y
    refine ⟨0, ?_⟩
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; exact inferInstance
    exact Subsingleton.elim _ _
  | succ m =>
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod p) k (1 : ZMod p)
    have hsum_a : (∑ j ∈ Finset.range (finrankZMod p k), a ^ p ^ j) = 1 := by
      have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) k a
      rw [ha, map_one, Nat.card_zmod, ← finrankZMod_eq] at htr
      exact htr.symm
    let x : TruncatedWittVector p (m + 1) k := teichmuller a
    let t : ZMod (p ^ (m + 1)) := galoisTrace x
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hmod : ZMod.castHom (pow_dvd_pow p hm1) (ZMod (p ^ 1)) t = 1 := by
      dsimp only [t]
      rw [galoisTrace_truncate hm1 x]
      apply primeWittHom_injective p 1 k
      ext i
      rw [Fin.eq_zero i, map_one (primeWittHom p 1 k), ← constantCoeff_apply,
        ← constantCoeff_apply, primeWittHom_galoisTrace_finrankZMod, map_sum, map_one]
      simp_rw [constantCoeff_apply]
      have hterm : ∀ j ∈ Finset.range (finrankZMod p k),
          ((frobeniusEquiv (p := p) (n := 1) (R := k) ^ j) (truncate hm1 x)).coeff 0 =
            a ^ p ^ j := fun j _ ↦ by
        rw [coeff_frobeniusEquiv_pow, coeff_truncate]
        change x.coeff 0 ^ p ^ j = a ^ p ^ j
        dsimp only [x]
        rw [coeff_teichmuller_zero]
      exact (Finset.sum_congr rfl hterm).trans hsum_a
    have ht_unit : IsUnit t := by
      rw [← ZMod.natCast_zmod_val t, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (Nat.succ_pos m)]
      intro hdvd
      have h0 : ZMod.castHom (pow_dvd_pow p hm1) (ZMod (p ^ 1)) t = 0 := by
        rw [← ZMod.natCast_zmod_val t, map_natCast]
        obtain ⟨q, hq⟩ := hdvd
        have hp0 : (p : ZMod (p ^ 1)) = 0 := by
          have : CharP (ZMod (p ^ 1)) p := by rw [pow_one]; exact ZMod.charP p
          exact CharP.cast_eq_zero (ZMod (p ^ 1)) p
        rw [hq, Nat.cast_mul, hp0, zero_mul]
      have h10 : (0 : ZMod (p ^ 1)) = 1 := h0.symm.trans hmod
      have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.out.one_lt⟩
      exact zero_ne_one h10
    obtain ⟨u, hu⟩ := ht_unit
    intro y
    refine ⟨primeWittHom p (m + 1) k (y * ↑u⁻¹) * x, ?_⟩
    rw [galoisTrace_primeWittHom_mul, show galoisTrace x = t from rfl, ← hu, mul_assoc,
      Units.inv_mul, mul_one]

end GaloisTrace

end TruncatedWittVector

/-! ### 2. Axiomatic Galois Rings and Categoricity -/

/-- A commutative ring `R` is a **Galois ring** with parameters `(p, n, s)`
(`IsGaloisRing R p n s`) if `p` is prime, `1 ≤ n`, `1 ≤ s`, `R` is finite local of characteristic
`p ^ n` and cardinality `p ^ (n * s)`, and its unique maximal ideal is principal generated by
`p`. -/
class IsGaloisRing (R : Type*) [CommRing R] (p n s : ℕ) : Prop where
  /-- `p` is a prime number. -/
  prime_p : Fact p.Prime
  /-- The exponent `n` is at least `1`. -/
  one_le_n : 1 ≤ n
  /-- The residue degree `s` is at least `1`. -/
  one_le_s : 1 ≤ s
  /-- `R` is a finite ring. -/
  finite : Finite R
  /-- `R` has characteristic `p ^ n`. -/
  charP : CharP R (p ^ n)
  /-- `R` is a local ring. -/
  isLocalRing : IsLocalRing R
  /-- `R` has cardinality `p ^ (n * s)`. -/
  natCard_eq : Nat.card R = p ^ (n * s)
  /-- The unique maximal ideal of `R` is `(p)`. -/
  maximalIdeal_eq_span_p : @IsLocalRing.maximalIdeal R _ isLocalRing = Ideal.span {(p : R)}

/-- Definitional unfolding of `PaperLib.IsGaloisRing R p n s`. -/
theorem isGaloisRing_def (R : Type*) [CommRing R] (p n s : ℕ) :
    IsGaloisRing R p n s ↔
      Fact p.Prime ∧ 1 ≤ n ∧ 1 ≤ s ∧ Finite R ∧ CharP R (p ^ n) ∧ Nat.card R = p ^ (n * s) ∧
        ∃ (hloc : IsLocalRing R), @IsLocalRing.maximalIdeal R _ hloc = Ideal.span {(p : R)} :=
  ⟨fun h ↦ ⟨h.prime_p, h.one_le_n, h.one_le_s, h.finite, h.charP, h.natCard_eq, h.isLocalRing,
      h.maximalIdeal_eq_span_p⟩,
   fun ⟨h1, h2, h3, h4, h5, h7, h6, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Characterization of `PaperLib.IsGaloisRing R p n s`. -/
@[grind =] theorem isGaloisRing_iff {R : Type*} [CommRing R] {p n s : ℕ} :
    IsGaloisRing R p n s ↔
      Fact p.Prime ∧ 1 ≤ n ∧ 1 ≤ s ∧ Finite R ∧ CharP R (p ^ n) ∧ Nat.card R = p ^ (n * s) ∧
        ∃ (hloc : IsLocalRing R), @IsLocalRing.maximalIdeal R _ hloc = Ideal.span {(p : R)} :=
  isGaloisRing_def R p n s

private theorem isGaloisRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {p n s : ℕ} (hR : IsGaloisRing R p n s) : IsGaloisRing S p n s := by
  let _ : Finite R := hR.finite
  let _ : CharP R (p ^ n) := hR.charP
  let _ : IsLocalRing R := hR.isLocalRing
  have hp_gt : 1 < p ^ n := one_lt_pow₀ hR.prime_p.out.one_lt (by have := hR.one_le_n; omega)
  have hR_nt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ by
    have hdvd : p ^ n ∣ 1 := (CharP.cast_eq_zero_iff R (p ^ n) 1).mp (by simpa using h01.symm)
    exact absurd (Nat.le_of_dvd zero_lt_one hdvd) (by omega)⟩⟩
  have hS_nt : Nontrivial S := ⟨⟨e 0, e 1, fun h ↦ zero_ne_one (e.injective h)⟩⟩
  have hS_fin : Finite S := Finite.of_equiv R e.toEquiv
  have hS_char : CharP S (p ^ n) := ⟨fun m ↦ by
    rw [← map_natCast e, ← map_zero e, e.injective.eq_iff, CharP.cast_eq_zero_iff R (p ^ n)]⟩
  have hS_loc : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hS_card : Nat.card S = p ^ (n * s) := by
    rw [← Nat.card_congr e.toEquiv, hR.natCard_eq]
  have hmap_max : Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S := by
    apply IsLocalRing.eq_maximalIdeal
    exact Ideal.map_isMaximal_of_equiv e
  have hS_max : IsLocalRing.maximalIdeal S = Ideal.span {(p : S)} := by
    rw [← hmap_max, hR.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨hR.prime_p, hR.one_le_n, hR.one_le_s, hS_fin, hS_char, hS_loc, hS_card, hS_max⟩

/-- Ring isomorphisms preserve and reflect `PaperLib.IsGaloisRing`. -/
theorem RingEquiv.isGaloisRing_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {p n s : ℕ} : IsGaloisRing R p n s ↔ IsGaloisRing S p n s :=
  ⟨isGaloisRing_of_ringEquiv e, isGaloisRing_of_ringEquiv e.symm⟩

namespace GaloisRing

/-- Cardinality of the canonical Galois ring `PaperLib.GaloisRing p n s` (`s ≠ 0`) is
`p ^ (n * s)`. -/
theorem natCard_eq (p n s : ℕ) [Fact p.Prime] [NeZero s] :
    Nat.card (GaloisRing p n s) = p ^ (n * s) := by
  rw [TruncatedWittVector.natCard_eq, GaloisField.card p s (NeZero.ne s), ← pow_mul, mul_comm]

/-- Canonical ring isomorphism `PaperLib.GaloisRing p n 1 ≃+* ZMod (p ^ n)`. -/
@[expose] noncomputable def ringEquivZMod (p n : ℕ) [Fact p.Prime] :
    GaloisRing p n 1 ≃+* ZMod (p ^ n) :=
  (_root_.TruncatedWittVector.mapEquiv n (GaloisField.equivZmodP p).toRingEquiv).trans
    (_root_.TruncatedWittVector.zmodEquivTrunc p n).symm

/-- Canonical ring isomorphism `PaperLib.GaloisRing p 1 s ≃+* GaloisField p s`. -/
@[expose] noncomputable def ringEquivGaloisField (p s : ℕ) [Fact p.Prime] :
    GaloisRing p 1 s ≃+* GaloisField p s :=
  _root_.TruncatedWittVector.oneEquiv p (GaloisField p s)

/-- The canonical Galois ring `PaperLib.GaloisRing p n s` (`n ≠ 0`, `s ≠ 0`) satisfies
`PaperLib.IsGaloisRing`. -/
@[expose] instance instIsGaloisRing (p n s : ℕ) [hp : Fact p.Prime] [NeZero n] [NeZero s] :
    IsGaloisRing (GaloisRing p n s) p n s where
  prime_p := hp
  one_le_n := NeZero.one_le
  one_le_s := NeZero.one_le
  finite := by
    let _ : Fintype (GaloisField p s) := Fintype.ofFinite _
    exact Finite.of_fintype _
  charP := _root_.TruncatedWittVector.charP p (GaloisField p s) n
  isLocalRing := inferInstance
  natCard_eq := natCard_eq p n s
  maximalIdeal_eq_span_p := TruncatedWittVector.maximalIdeal_eq_span_p

end GaloisRing

namespace IsGaloisRing

private theorem mul_unit_eq_zero {R : Type*} [Ring R] {a : R} (u : Rˣ) (h : a * u = 0) :
    a = 0 := by
  have h1 := congrArg (fun x : R ↦ x * (↑u⁻¹ : R)) h
  simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using h1

private theorem eq_zero_or_exists_pow_p_mul_unit {R : Type*} [CommRing R] {p n s : ℕ}
    (hR : IsGaloisRing R p n s) (x : R) :
    x = 0 ∨ ∃ k < n, ∃ u : Rˣ, x = (p : R) ^ k * u := by
  let _ : CharP R (p ^ n) := hR.charP
  let _ : IsLocalRing R := hR.isLocalRing
  have hstep : ∀ t : ℕ, ∀ y : R,
      y = 0 ∨ (∃ k < t, ∃ u : Rˣ, y = (p : R) ^ k * u) ∨ (p : R) ^ t ∣ y := by
    intro t
    induction t with
    | zero => intro y; exact Or.inr (Or.inr (by simp))
    | succ t ih =>
      intro y
      rcases ih y with rfl | ⟨k, hk, u, rfl⟩ | ⟨z, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, Nat.lt_succ_of_lt hk, u, rfl⟩)
      · by_cases hzu : IsUnit z
        · obtain ⟨u, rfl⟩ := hzu
          exact Or.inr (Or.inl ⟨t, Nat.lt_succ_self t, u, rfl⟩)
        · have hz_max : z ∈ IsLocalRing.maximalIdeal R := hzu
          change z ∈ @IsLocalRing.maximalIdeal R _ hR.isLocalRing at hz_max
          rw [hR.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hz_max
          obtain ⟨w, rfl⟩ := hz_max
          exact Or.inr (Or.inr ⟨w, by rw [pow_succ]; ring⟩)
  rcases hstep n x with rfl | h | ⟨z, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr h
  · left
    rw [← Nat.cast_pow, CharP.cast_eq_zero R (p ^ n), zero_mul]

private theorem pow_p_mul_eq_zero_iff {R : Type*} [CommRing R] {p n s : ℕ}
    (hR : IsGaloisRing R p n s) {j : ℕ} (hj : j ≤ n) (y : R) :
    (p : R) ^ j * y = 0 ↔ (p : R) ^ (n - j) ∣ y := by
  let _ : Fact p.Prime := hR.prime_p
  let _ : CharP R (p ^ n) := hR.charP
  refine ⟨fun hmul ↦ ?_, ?_⟩
  · rcases eq_zero_or_exists_pow_p_mul_unit hR y with rfl | ⟨k, _, u, rfl⟩
    · exact dvd_zero _
    · have hp_jk : (p : R) ^ (j + k) = 0 :=
        mul_unit_eq_zero u (by rw [pow_add, mul_assoc]; exact hmul)
      rw [← Nat.cast_pow, CharP.cast_eq_zero_iff R (p ^ n)] at hp_jk
      have hle : n ≤ j + k := (Nat.pow_dvd_pow_iff_le_right hR.prime_p.out.one_lt).mp hp_jk
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) (by omega)) _
  · rintro ⟨z, rfl⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, ← Nat.cast_pow,
      CharP.cast_eq_zero R (p ^ n), zero_mul]

private theorem natCard_ideal_pow_p {R : Type*} [CommRing R] {p n s : ℕ}
    (hR : IsGaloisRing R p n s) (j : ℕ) (hj : j ≤ n) :
    let _ : IsLocalRing R := hR.isLocalRing
    Nat.card (Ideal.span {(p : R) ^ j}) = (Nat.card (IsLocalRing.ResidueField R)) ^ (n - j) := by
  let _ : Finite R := hR.finite
  let _ : CharP R (p ^ n) := hR.charP
  let _ : IsLocalRing R := hR.isLocalRing
  have hdown : ∀ m : ℕ, m ≤ n →
      Nat.card (Ideal.span {(p : R) ^ (n - m)}) =
        (Nat.card (IsLocalRing.ResidueField R)) ^ m := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.sub_zero, pow_zero, ← Nat.cast_pow, CharP.cast_eq_zero R (p ^ n),
        Ideal.span_singleton_zero]
      exact Nat.card_unique
    | succ m ih =>
      have hm_lt : m < n := by omega
      let j₀ := n - (m + 1)
      have hj₀_succ : j₀ + 1 = n - m := by omega
      let I₀ : AddSubgroup R := (Ideal.span {(p : R) ^ j₀}).toAddSubgroup
      let I₁ : AddSubgroup R := (Ideal.span {(p : R) ^ (j₀ + 1)}).toAddSubgroup
      have hI₁_le : I₁ ≤ I₀ := by
        intro x hx
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hx ⊢
        obtain ⟨z, rfl⟩ := hx
        exact ⟨(p : R) * z, by rw [pow_succ]; ring⟩
      let I₁_sub : AddSubgroup I₀ := I₁.comap I₀.subtype
      let mulHom : R →+ I₀ :=
        { toFun := fun r ↦ ⟨(p : R) ^ j₀ * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩
          map_zero' := Subtype.ext (mul_zero _)
          map_add' := fun r₁ r₂ ↦ Subtype.ext (mul_add _ _ _) }
      let qHom : R →+ (I₀ ⧸ I₁_sub) := (QuotientAddGroup.mk' I₁_sub).comp mulHom
      have hq_surj : Function.Surjective qHom := by
        intro q
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk'_surjective I₁_sub q
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
        exact ⟨r, rfl⟩
      have hq_ker : qHom.ker = (IsLocalRing.maximalIdeal R).toAddSubgroup := by
        ext r
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
          Submodule.mem_toAddSubgroup]
        change (p : R) ^ j₀ * r ∈ Ideal.span {(p : R) ^ (j₀ + 1)} ↔
          r ∈ @IsLocalRing.maximalIdeal R _ hR.isLocalRing
        rw [hR.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw⟩
          have hsub : (p : R) ^ j₀ * (r - (p : R) * w) = 0 := by
            calc (p : R) ^ j₀ * (r - (p : R) * w) =
                  (p : R) ^ j₀ * r - (p : R) ^ (j₀ + 1) * w := by rw [pow_succ]; ring
              _ = 0 := sub_eq_zero.mpr hw
          have hdvd := (pow_p_mul_eq_zero_iff hR (by omega) _).mp hsub
          obtain ⟨t, ht⟩ := dvd_trans (dvd_pow_self (p : R) (by omega)) hdvd
          exact ⟨t + w, by linear_combination ht⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t, by rw [pow_succ]; ring⟩
      have hquot_equiv : (R ⧸ (IsLocalRing.maximalIdeal R).toAddSubgroup) ≃+ (I₀ ⧸ I₁_sub) :=
        (QuotientAddGroup.quotientAddEquivOfEq hq_ker.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective qHom hq_surj)
      have hsub_equiv : I₁_sub ≃ I₁ :=
        ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, hI₁_le y.property⟩, y.property⟩, fun _
            ↦ rfl, fun _ ↦ rfl⟩
      have hcard_mul := AddSubgroup.card_mul_index I₁_sub
      change Nat.card I₁_sub * Nat.card (I₀ ⧸ I₁_sub) = Nat.card I₀ at hcard_mul
      rw [Nat.card_congr hsub_equiv, ← Nat.card_congr hquot_equiv.toEquiv] at hcard_mul
      have hI₁_card : Nat.card I₁ = (Nat.card (IsLocalRing.ResidueField R)) ^ m := by
        have hih := ih hm_lt.le
        rw [← hj₀_succ] at hih
        exact hih
      have hI₀_card : Nat.card I₀ = Nat.card (Ideal.span {(p : R) ^ j₀}) := rfl
      have hres_card : Nat.card (R ⧸ (IsLocalRing.maximalIdeal R).toAddSubgroup) =
          Nat.card (IsLocalRing.ResidueField R) := rfl
      rw [← hI₀_card, ← hcard_mul, hI₁_card, hres_card, pow_succ]
  have h := hdown (n - j) (Nat.sub_le n j)
  rwa [Nat.sub_sub_self hj] at h

/-- The residue field of any `PaperLib.IsGaloisRing R p n s` has cardinality `p ^ s`. -/
theorem natCard_residueField {R : Type*} [CommRing R] {p n s : ℕ} [hR : IsGaloisRing R p n s] :
    let _ : IsLocalRing R := hR.isLocalRing
    Nat.card (IsLocalRing.ResidueField R) = p ^ s := by
  let _ : Finite R := hR.finite
  let _ : IsLocalRing R := hR.isLocalRing
  have h0 := natCard_ideal_pow_p hR 0 (Nat.zero_le n)
  rw [pow_zero, Ideal.span_singleton_one, Nat.sub_zero] at h0
  have htop : Nat.card (⊤ : Ideal R) = Nat.card R :=
    Nat.card_congr (Submodule.topEquiv (R := R) (M := R)).toEquiv
  rw [htop, hR.natCard_eq, mul_comm, pow_mul] at h0
  exact (Nat.pow_left_injective (by have := hR.one_le_n; omega) h0).symm

/-- The residue field of any `PaperLib.IsGaloisRing R p n s` is isomorphic as a ring to
`GaloisField p s`. -/
theorem nonempty_residueField_ringEquiv {R : Type*} [CommRing R] {p n s : ℕ}
    [hR : IsGaloisRing R p n s] :
    let _ : Fact p.Prime := hR.prime_p
    let _ : IsLocalRing R := hR.isLocalRing
    Nonempty (IsLocalRing.ResidueField R ≃+* GaloisField p s) := by
  let _ : Fact p.Prime := hR.prime_p
  let _ : Finite R := hR.finite
  let _ : IsLocalRing R := hR.isLocalRing
  have hfin_res : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  let _ : Fintype (GaloisField p s) := Fintype.ofFinite _
  have hcard : Fintype.card (IsLocalRing.ResidueField R) = Fintype.card (GaloisField p s) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_residueField (hR := hR),
      GaloisField.card p s (by have := hR.one_le_s; omega)]
  exact ⟨FiniteField.ringEquivOfCardEq hcard⟩

/-- **Categoricity of Galois rings**: every `PaperLib.IsGaloisRing R p n s` is isomorphic as a ring
to `PaperLib.GaloisRing p n s = TruncatedWittVector p n (GaloisField p s)`. -/
theorem nonempty_ringEquiv_galoisRing {R : Type*} [CommRing R] {p n s : ℕ}
    [hR : IsGaloisRing R p n s] :
    let _ : Fact p.Prime := hR.prime_p
    Nonempty (R ≃+* GaloisRing p n s) := by
  classical
  let _ : Fact p.Prime := hR.prime_p
  let _ : Finite R := hR.finite
  let _ : CharP R (p ^ n) := hR.charP
  let _ : IsLocalRing R := hR.isLocalRing
  have _ : NeZero s := ⟨by have := hR.one_le_s; omega⟩
  obtain ⟨eRes⟩ := nonempty_residueField_ringEquiv (hR := hR)
  let q : R →+* GaloisField p s := eRes.toRingHom.comp (IsLocalRing.residue R)
  have hq_surj : Function.Surjective q := eRes.surjective.comp IsLocalRing.residue_surjective
  have hq_ker : RingHom.ker q = Ideal.span {(p : R)} := by
    have hmax_eq : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} := hR.maximalIdeal_eq_span_p
    rw [← hmax_eq]
    ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff _ eRes.injective, IsLocalRing.residue_eq_zero_iff]
  let qEquiv : R ⧸ Ideal.span {(p : R)} ≃+* GaloisField p s :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  have _ : IsAdicComplete (Ideal.span {(p : R)}) R :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) (by
      rw [Ideal.span_singleton_pow, ← Nat.cast_pow, CharP.cast_eq_zero R (p ^ n)]
      simp)
  let Φ : WittVector p (GaloisField p s) →+* R :=
    TauCeti.WittVector.adicLift (Ideal.span {(p : R)}) qEquiv.symm.toRingHom
  have hqΦ : ∀ x : WittVector p (GaloisField p s), q (Φ x) = x.coeff 0 := fun x ↦ by
    change qEquiv (Ideal.Quotient.mk (Ideal.span {(p : R)}) (Φ x)) = x.coeff 0
    rw [TauCeti.WittVector.mk_adicLift, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, qEquiv.apply_symm_apply]
  have hker_le : RingHom.ker (WittVector.truncate (p := p) (R := GaloisField p s) n) ≤
      RingHom.ker Φ := by
    intro x hx
    rw [WittVector.mem_ker_truncate] at hx
    rw [RingHom.mem_ker]
    obtain ⟨b, hb⟩ := WittVector.exists_eq_sum_teichmullerCoeff_add_pow_mul x n
    have hsum0 : (∑ i ∈ Finset.range n,
        WittVector.teichmuller p (x.teichmullerCoeff i) *
          (p : WittVector p (GaloisField p s)) ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hc0 : x.teichmullerCoeff i = 0 :=
        eq_zero_of_pow_eq_zero ((WittVector.teichmullerCoeff_pow x i).trans
          (hx i (Finset.mem_range.mp hi)))
      rw [hc0, WittVector.teichmuller_zero, zero_mul]
    rw [hsum0, zero_add] at hb
    rw [hb, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
      CharP.cast_eq_zero R (p ^ n), zero_mul]
  let Ψ : GaloisRing p n s →+* R :=
    RingHom.liftOfRightInverse (WittVector.truncate n) _root_.TruncatedWittVector.out
      _root_.TruncatedWittVector.truncateFun_out ⟨Φ, hker_le⟩
  have hΨ_trunc : ∀ x : WittVector p (GaloisField p s), Ψ (WittVector.truncate n x) = Φ x :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n (GaloisField p s) y
    rw [hΨ_trunc] at hy
    by_contra hne
    have hex : ∃ i < n, x.teichmullerCoeff i ≠ 0 := by
      by_contra! hall
      apply hne
      rw [← map_zero (WittVector.truncate n)]
      refine _root_.TruncatedWittVector.ext fun i ↦ ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.zero_coeff,
        ← WittVector.teichmullerCoeff_pow, hall i.val i.isLt,
        zero_pow (pow_ne_zero _ hR.prime_p.out.ne_zero)]
    let m := Nat.find hex
    have hm_lt : m < n := (Nat.find_spec hex).1
    have hm_ne : x.teichmullerCoeff m ≠ 0 := (Nat.find_spec hex).2
    have hlt_zero : ∀ i < m, x.teichmullerCoeff i = 0 := fun i hi ↦
      not_not.mp fun hne_i ↦ Nat.find_min hex hi ⟨lt_trans hi hm_lt, hne_i⟩
    obtain ⟨b, hb⟩ := WittVector.exists_eq_sum_teichmullerCoeff_add_pow_mul x n
    have hΦx : Φ x = 0 := hy
    rw [hb, map_add, map_sum, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
      CharP.cast_eq_zero R (p ^ n), zero_mul, add_zero] at hΦx
    let tailSum : R := ∑ k ∈ Finset.range (n - (m + 1)),
      Φ (WittVector.teichmuller p (x.teichmullerCoeff (m + 1 + k))) * (p : R) ^ k
    have htail : (∑ k ∈ Finset.range (n - (m + 1)),
        Φ (WittVector.teichmuller p (x.teichmullerCoeff (m + 1 + k)) *
          (p : WittVector p (GaloisField p s)) ^ (m + 1 + k))) =
        (p : R) ^ m * ((p : R) * tailSum) := by
      dsimp only [tailSum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, map_natCast, show m + 1 + k = m + (k + 1) by omega, pow_add,
        pow_succ']
      ring
    have hpre : (∑ i ∈ Finset.range m,
        Φ (WittVector.teichmuller p (x.teichmullerCoeff i) *
          (p : WittVector p (GaloisField p s)) ^ i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hlt_zero i (Finset.mem_range.mp hi), WittVector.teichmuller_zero, zero_mul, map_zero]
    have hsplit : (∑ i ∈ Finset.range n,
        Φ (WittVector.teichmuller p (x.teichmullerCoeff i) *
          (p : WittVector p (GaloisField p s)) ^ i)) =
        (p : R) ^ m *
          (Φ (WittVector.teichmuller p (x.teichmullerCoeff m)) + (p : R) * tailSum) := by
      rw [show n = (m + 1) + (n - (m + 1)) by omega, Finset.sum_range_add, Finset.sum_range_succ,
        hpre, zero_add, map_mul, map_pow, map_natCast, htail]
      ring
    rw [hsplit] at hΦx
    let uElem : R := Φ (WittVector.teichmuller p (x.teichmullerCoeff m)) + (p : R) * tailSum
    have hq_u : q uElem = x.teichmullerCoeff m := by
      dsimp only [uElem]
      have hqp : q (p : R) = 0 := by
        rw [← RingHom.mem_ker, hq_ker]
        exact Ideal.mem_span_singleton_self (p : R)
      rw [map_add, map_mul, hqp, zero_mul, add_zero, hqΦ, WittVector.teichmuller_coeff_zero]
    have hu_unit : IsUnit uElem := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      change uElem ∉ @IsLocalRing.maximalIdeal R _ hR.isLocalRing
      rw [hR.maximalIdeal_eq_span_p, ← hq_ker, RingHom.mem_ker, hq_u]
      exact hm_ne
    obtain ⟨u, hu⟩ := hu_unit
    have hpm_zero : (p : R) ^ m = 0 := mul_unit_eq_zero u (hu.symm ▸ hΦx)
    rw [← Nat.cast_pow, CharP.cast_eq_zero_iff R (p ^ n)] at hpm_zero
    have hn_le : n ≤ m := (Nat.pow_dvd_pow_iff_le_right hR.prime_p.out.one_lt).mp hpm_zero
    omega
  let _ : Fintype (GaloisField p s) := Fintype.ofFinite _
  let _ : Fintype (GaloisRing p n s) := _root_.TruncatedWittVector.instFintype
  let _ : Fintype R := Fintype.ofFinite R
  have hΨ_bij : Function.Bijective Ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΨ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, GaloisRing.natCard_eq p n s,
      hR.natCard_eq]
  exact ⟨(RingEquiv.ofBijective Ψ hΨ_bij).symm⟩

end IsGaloisRing

end PaperLib
