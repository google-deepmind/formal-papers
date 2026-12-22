module

public import PaperLib.RingTheory.Frobenius.BracketPower.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.RegularLocalRing.Frobenius

/-!
# Minimal-Prime Multipliers and Hochster–Huneke Tight Closure

Over a commutative ring `R`, elements outside all minimal primes form the multiplicative submonoid
`Ring.minimalPrimeCompl R` (`R^∘`). In exponential characteristic `p`, uniform multipliers in `R^∘`
define the Hochster–Huneke *tight closure* `I.tightClosure p` (`I^*`) and `I.IsTightlyClosed p`.

This module develops the general calculus of tight closure (idempotence for finitely generated tight
closures and over Noetherian rings, colon stability) and its prime-characteristic theory:
nilradical characterization of `⊥^*`, prime and radical tight closure, minimal-prime determination,
flat-Frobenius and regular-ring triviality, and principal normality in integrally closed Noetherian
domains.

## Main declarations

- `Ring.minimalPrimeCompl`, `Ring.zero_notMem_minimalPrimeCompl`,
  `Ring.mem_minimalPrimeCompl_iff_ne_zero`.
- `Ideal.tightClosure`, `Ideal.IsTightlyClosed`, `Ideal.frobeniusClosure_le_tightClosure`,
  `Ideal.le_tightClosure`, `Ideal.tightClosure_tightClosure_of_fg`,
  `Ideal.tightClosure_tightClosure`, `Ideal.IsTightlyClosed.colon`.
- `Ideal.bot_tightClosure`, `Ideal.Quotient.instCharPOfIsPrime`, `Ideal.IsPrime.isTightlyClosed`,
  `Ideal.tightClosure_le_radical`, `Ideal.radical_tightClosure`, `Ideal.IsRadical.isTightlyClosed`,
  `Ideal.mem_tightClosure_iff_forall_minimalPrimes`, `Ideal.isTightlyClosed_of_flat_frobenius`,
  `Ideal.isTightlyClosed_span_singleton_of_isIntegrallyClosed`, `IsRegularRing.isTightlyClosed`.
-/

@[expose] public section

/-! ### 1. Minimal-prime multipliers and Hochster–Huneke tight closure -/

namespace Ring

/-- The multiplicative submonoid `R^∘` of elements of a commutative ring `R` lying outside every
minimal prime ideal of `R`. -/
def minimalPrimeCompl (R : Type*) [CommRing R] : Submonoid R where
  carrier := {c : R | ∀ P ∈ minimalPrimes R, c ∉ P}
  one_mem' _ hP := hP.isPrime.one_notMem
  mul_mem' ha hb P hP hmul := (hP.isPrime.mem_or_mem hmul).elim (ha P hP) (hb P hP)

/-- Definitional carrier formula for `Ring.minimalPrimeCompl`. -/
theorem minimalPrimeCompl_def (R : Type*) [CommRing R] :
    (minimalPrimeCompl R : Set R) = {c : R | ∀ P ∈ minimalPrimes R, c ∉ P} := rfl

/-- Membership criterion for `Ring.minimalPrimeCompl`: `c ∈ R^∘` iff `c ∉ P` for every minimal
prime `P` of `R`. -/
@[grind =] theorem mem_minimalPrimeCompl_iff {R : Type*} [CommRing R] {c : R} :
    c ∈ minimalPrimeCompl R ↔ ∀ P ∈ minimalPrimes R, c ∉ P := Iff.rfl

/-- Over any nontrivial commutative ring `R`, `0 ∉ Ring.minimalPrimeCompl R`. -/
theorem zero_notMem_minimalPrimeCompl (R : Type*) [CommRing R] [Nontrivial R] :
    (0 : R) ∉ minimalPrimeCompl R := by
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top : (⊥ : Ideal R) ≠ ⊤)
  exact fun h0 ↦ (mem_minimalPrimeCompl_iff.mp h0) P hP P.zero_mem

/-- Over an integral domain `R`, `c ∈ Ring.minimalPrimeCompl R ↔ c ≠ 0`. -/
theorem mem_minimalPrimeCompl_iff_ne_zero {R : Type*} [CommRing R] [IsDomain R] {c : R} :
    c ∈ minimalPrimeCompl R ↔ c ≠ 0 := by
  rw [mem_minimalPrimeCompl_iff, IsDomain.minimalPrimes_eq_singleton_bot]; simp

end Ring

namespace Ideal

section TightClosureDefs

variable {R : Type*} [CommRing R]

/-- The Hochster–Huneke *tight closure* `I^*` of an ideal `I` in a commutative ring `R` of
exponential characteristic `p`. -/
def tightClosure (I : Ideal R) (p : ℕ) [ExpChar R p] : Ideal R where
  carrier := {x : R | ∃ c ∈ Ring.minimalPrimeCompl R, ∃ E : ℕ,
    ∀ e ≥ E, c * x ^ p ^ e ∈ I.frobeniusBracketPow p e}
  zero_mem' := ⟨1, (Ring.minimalPrimeCompl R).one_mem, 0, fun e _ ↦ by
    rw [zero_pow (expChar_pow_pos R p e).ne', mul_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨c₁, hc₁, E₁, hE₁⟩ ⟨c₂, hc₂, E₂, hE₂⟩
    refine ⟨c₁ * c₂, (Ring.minimalPrimeCompl R).mul_mem hc₁ hc₂, max E₁ E₂, fun e he ↦ ?_⟩
    have hsum : c₁ * c₂ * (x + y) ^ p ^ e =
        c₂ * (c₁ * x ^ p ^ e) + c₁ * (c₂ * y ^ p ^ e) := by rw [add_pow_expChar_pow]; ring
    rw [hsum]
    exact add_mem (Ideal.mul_mem_left _ c₂ (hE₁ e ((le_max_left E₁ E₂).trans he)))
      (Ideal.mul_mem_left _ c₁ (hE₂ e ((le_max_right E₁ E₂).trans he)))
  smul_mem' := by
    rintro r x ⟨c, hc, E, hE⟩
    refine ⟨c, hc, E, fun e he ↦ ?_⟩
    have hr : c * (r • x) ^ p ^ e = r ^ p ^ e * (c * x ^ p ^ e) := by
      rw [smul_eq_mul, mul_pow]; ring
    exact hr ▸ Ideal.mul_mem_left _ _ (hE e he)

/-- Definitional carrier formula for `Ideal.tightClosure`. -/
theorem tightClosure_def (I : Ideal R) (p : ℕ) [ExpChar R p] :
    (I.tightClosure p : Set R) = {x : R | ∃ c ∈ Ring.minimalPrimeCompl R, ∃ E : ℕ,
      ∀ e ≥ E, c * x ^ p ^ e ∈ I.frobeniusBracketPow p e} := rfl

/-- Membership criterion for `Ideal.tightClosure`: `x ∈ I^*` iff there exist `c ∈ R^∘` and `E : ℕ`
such that `c * x ^ p ^ e ∈ I^[p^e]` for all `e ≥ E`. -/
@[grind =] theorem mem_tightClosure_iff {I : Ideal R} (p : ℕ) [ExpChar R p] {x : R} :
    x ∈ I.tightClosure p ↔ ∃ c ∈ Ring.minimalPrimeCompl R, ∃ E : ℕ,
      ∀ e ≥ E, c * x ^ p ^ e ∈ I.frobeniusBracketPow p e := Iff.rfl

/-- An ideal `I` of `R` is *tightly closed* (at `p`) if `I.tightClosure p = I`. -/
def IsTightlyClosed (I : Ideal R) (p : ℕ) [ExpChar R p] : Prop := I.tightClosure p = I

/-- Definitional characterization of `Ideal.IsTightlyClosed`. -/
theorem isTightlyClosed_def (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.IsTightlyClosed p ↔ I.tightClosure p = I := Iff.rfl

/-- The Frobenius closure of any ideal is contained in its tight closure: `I^F ≤ I^*`. -/
theorem frobeniusClosure_le_tightClosure (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.frobeniusClosure p ≤ I.tightClosure p := fun _ hx ↦
  let ⟨E, hE⟩ := (mem_frobeniusClosure_iff p).mp hx
  (mem_tightClosure_iff p).mpr ⟨1, (Ring.minimalPrimeCompl R).one_mem, E, fun e he ↦ by
    rw [one_mul, ← mem_frobeniusContraction_iff]
    exact I.frobeniusContraction_mono_right p he hE⟩

/-- Every ideal is contained in its tight closure: `I ≤ I^*`. -/
theorem le_tightClosure (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I ≤ I.tightClosure p := (I.le_frobeniusClosure p).trans (I.frobeniusClosure_le_tightClosure p)

/-- Elementwise characterization of `Ideal.IsTightlyClosed`. -/
@[grind =]
theorem isTightlyClosed_iff {I : Ideal R} (p : ℕ) [ExpChar R p] :
    I.IsTightlyClosed p ↔ ∀ x : R,
      (∃ c ∈ Ring.minimalPrimeCompl R, ∃ E : ℕ,
        ∀ e ≥ E, c * x ^ p ^ e ∈ I.frobeniusBracketPow p e) → x ∈ I := by
  rw [isTightlyClosed_def, le_antisymm_iff, and_iff_left (I.le_tightClosure p)]
  exact ⟨fun h _ hx ↦ h ((mem_tightClosure_iff p).mpr hx),
    fun h x hx ↦ h x ((mem_tightClosure_iff p).mp hx)⟩

/-- Tight closure is monotone with respect to ideal inclusion. -/
theorem tightClosure_mono {I J : Ideal R} (p : ℕ) [ExpChar R p] (hIJ : I ≤ J) :
    I.tightClosure p ≤ J.tightClosure p := fun _ hx ↦
  let ⟨c, hc, E, hE⟩ := (mem_tightClosure_iff p).mp hx
  (mem_tightClosure_iff p).mpr
    ⟨c, hc, E, fun e he ↦ frobeniusBracketPow_mono p e hIJ (hE e he)⟩

/-- The tight closure of an intersection is contained in the intersection of tight closures:
`(I ⊓ J)^* ≤ I^* ⊓ J^*`. -/
theorem tightClosure_inf_le (I J : Ideal R) (p : ℕ) [ExpChar R p] :
    (I ⊓ J).tightClosure p ≤ I.tightClosure p ⊓ J.tightClosure p :=
  le_inf (tightClosure_mono p inf_le_left) (tightClosure_mono p inf_le_right)

/-- The sum of tight closures is contained in the tight closure of the sum:
`I^* ⊔ J^* ≤ (I ⊔ J)^*`. -/
theorem sup_tightClosure_le (I J : Ideal R) (p : ℕ) [ExpChar R p] :
    I.tightClosure p ⊔ J.tightClosure p ≤ (I ⊔ J).tightClosure p :=
  sup_le (tightClosure_mono p le_sup_left) (tightClosure_mono p le_sup_right)

/-- Unconditional idempotence of tight closure for finitely generated tight closures: if
`I.tightClosure p` is finitely generated, then `(I^*)^* = I^*`. -/
theorem tightClosure_tightClosure_of_fg {I : Ideal R} (p : ℕ) [ExpChar R p]
    (hfg : (I.tightClosure p).FG) :
    (I.tightClosure p).tightClosure p = I.tightClosure p := by
  classical
  refine le_antisymm ?_ ((I.tightClosure p).le_tightClosure p)
  rcases hfg with ⟨s, hs⟩
  have hex : ∀ z : s, ∃ c ∈ Ring.minimalPrimeCompl R, ∃ E : ℕ,
      ∀ e ≥ E, c * (z : R) ^ p ^ e ∈ I.frobeniusBracketPow p e :=
    fun z ↦ (mem_tightClosure_iff p).mp (hs ▸ Ideal.subset_span z.property)
  choose cz hcz Ez hEz using hex
  let U : Finset s := Finset.univ
  let d : R := ∏ z ∈ U, cz z
  have hd_mem : d ∈ Ring.minimalPrimeCompl R :=
    Submonoid.prod_mem (Ring.minimalPrimeCompl R) fun z _ ↦ hcz z
  let E₁ : ℕ := U.sup Ez
  have hd_mul : ∀ e ≥ E₁, ∀ y ∈ (I.tightClosure p).frobeniusBracketPow p e,
      d * y ∈ I.frobeniusBracketPow p e := fun e he ↦ by
    rw [← hs, frobeniusBracketPow_span]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨z, hz, rfl⟩
      let zs : s := ⟨z, hz⟩
      have hzsU : zs ∈ U := Finset.mem_univ zs
      have hprod : d * z ^ p ^ e = (∏ u ∈ U.erase zs, cz u) * (cz zs * (zs : R) ^ p ^ e) := by
        change (∏ u ∈ U, cz u) * (zs : R) ^ p ^ e = _
        rw [← Finset.mul_prod_erase U cz hzsU]; ring
      exact hprod ▸ Ideal.mul_mem_left _ _ (hEz zs e ((Finset.le_sup hzsU).trans he))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ihu ihv => rw [mul_add]; exact add_mem ihu ihv
    | smul r _ _ ihu => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r ihu
  intro x hx
  rcases (mem_tightClosure_iff p).mp hx with ⟨c, hc, E₀, hE₀⟩
  refine (mem_tightClosure_iff p).mpr
    ⟨d * c, (Ring.minimalPrimeCompl R).mul_mem hd_mem hc, max E₀ E₁, fun e he ↦ ?_⟩
  rw [mul_assoc]
  exact hd_mul e ((le_max_right E₀ E₁).trans he) _ (hE₀ e ((le_max_left E₀ E₁).trans he))

/-- If `I.tightClosure p` is finitely generated, then `I.tightClosure p` is tightly closed. -/
theorem isTightlyClosed_tightClosure_of_fg {I : Ideal R} (p : ℕ) [ExpChar R p]
    (hfg : (I.tightClosure p).FG) : (I.tightClosure p).IsTightlyClosed p :=
  tightClosure_tightClosure_of_fg p hfg

/-- Over any Noetherian commutative ring `R` of exponential characteristic `p`, `(I^*)^* = I^*`. -/
@[simp]
theorem tightClosure_tightClosure [IsNoetherianRing R] (I : Ideal R) (p : ℕ) [ExpChar R p] :
    (I.tightClosure p).tightClosure p = I.tightClosure p :=
  tightClosure_tightClosure_of_fg p (I.tightClosure p).fg_of_isNoetherianRing

/-- Over any Noetherian commutative ring `R` of exponential characteristic `p`, `I.tightClosure p`
is tightly closed. -/
theorem isTightlyClosed_tightClosure [IsNoetherianRing R] (I : Ideal R) (p : ℕ) [ExpChar R p] :
    (I.tightClosure p).IsTightlyClosed p := I.tightClosure_tightClosure p

/-- If `I` is tightly closed, then `I.colon S` is tightly closed for every subset `S : Set R`. -/
theorem IsTightlyClosed.colon_set {I : Ideal R} {p : ℕ} [ExpChar R p]
    (hI : I.IsTightlyClosed p) (S : Set R) : (I.colon S).IsTightlyClosed p := by
  rw [isTightlyClosed_iff]
  intro x ⟨c, hc, E, hE⟩
  rw [Submodule.mem_colon]
  intro s hs
  rw [smul_eq_mul]
  have hxs : x * s ∈ I.tightClosure p := (mem_tightClosure_iff p).mpr ⟨c, hc, E, fun e he ↦ by
    have hmul_mem : ∀ y ∈ (I.colon S).frobeniusBracketPow p e,
        s ^ p ^ e * y ∈ I.frobeniusBracketPow p e := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨z, hz, rfl⟩
        have hzs : z * s ∈ I := by simpa only [smul_eq_mul] using Submodule.mem_colon.mp hz s hs
        have hmap := Ideal.mem_map_of_mem (iterateFrobenius R p e) hzs
        rwa [iterateFrobenius_def, mul_pow, mul_comm] at hmap
      | zero => simp
      | add _ _ _ _ ihu ihv => rw [mul_add]; exact add_mem ihu ihv
      | smul r _ _ ihu => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r ihu
    have heq : c * (x * s) ^ p ^ e = s ^ p ^ e * (c * x ^ p ^ e) := by rw [mul_pow]; ring
    exact heq ▸ hmul_mem _ (hE e he)⟩
  rwa [hI] at hxs

/-- If `I` is tightly closed, then `(I :_R Ideal.span S)` is tightly closed for `S : Set R`. -/
theorem IsTightlyClosed.colon_span {I : Ideal R} {p : ℕ} [ExpChar R p]
    (hI : I.IsTightlyClosed p) (S : Set R) :
    (I.colon (Ideal.span S : Set R)).IsTightlyClosed p := by
  rw [Ideal.colon_span]; exact hI.colon_set S

/-- If `I` is tightly closed, then `(I :_R J)` is tightly closed for every ideal `J : Ideal R`. -/
theorem IsTightlyClosed.colon {I : Ideal R} {p : ℕ} [ExpChar R p]
    (hI : I.IsTightlyClosed p) (J : Ideal R) :
    (I.colon (J : Set R)).IsTightlyClosed p := hI.colon_set (J : Set R)

end TightClosureDefs

/-! ### 2. Tight closure in prime characteristic `p` -/

section PrimeChar

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Over any commutative ring `R` of prime characteristic `p`, `⊥.tightClosure p = nilradical R`. -/
@[simp]
theorem bot_tightClosure : (⊥ : Ideal R).tightClosure p = nilradical R := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x ⟨m, hxm⟩ ↦ ?_)
  · rcases (mem_tightClosure_iff p).mp hx with ⟨c, hc, E, hE⟩
    have hc0 : c * x ^ p ^ E = 0 := by
      have hm := hE E le_rfl
      rwa [bot_frobeniusBracketPow, Ideal.mem_bot] at hm
    rw [show nilradical R = sInf (minimalPrimes R) from Ideal.sInf_minimalPrimes.symm,
      Ideal.mem_sInf]
    exact fun P hP ↦ hP.isPrime.mem_of_pow_mem _
      ((hP.isPrime.mem_or_mem (hc0 ▸ P.zero_mem)).resolve_left (hc P hP))
  · refine (mem_tightClosure_iff p).mpr ⟨1, (Ring.minimalPrimeCompl R).one_mem, m, fun e he ↦ ?_⟩
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_add_of_le (he.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
    rw [one_mul, hk, pow_add, hxm, zero_mul, bot_frobeniusBracketPow]
    exact Submodule.zero_mem _

/-- Every prime ideal `Q` of a characteristic-`p` ring endows `R ⧸ Q` with characteristic `p`. -/
instance Quotient.instCharPOfIsPrime (Q : Ideal R) [Q.IsPrime] : CharP (R ⧸ Q) p := by
  have : Nontrivial (R ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr ‹Q.IsPrime›.ne_top
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk Q), CharP.cast_eq_zero, map_zero])

/-- Over a Noetherian ring `R` of prime characteristic `p`, every prime ideal `Q` is tightly
closed (`Q^* = Q`). -/
theorem IsPrime.isTightlyClosed [IsNoetherianRing R] {Q : Ideal R} (hQ : Q.IsPrime) :
    Q.IsTightlyClosed p := by
  rw [isTightlyClosed_iff]
  rintro x ⟨c, hc, E, hE⟩
  by_contra hxQ
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
  have : P.IsPrime := hP.isPrime
  let Qbar : Ideal (R ⧸ P) := Q.map (Ideal.Quotient.mk P)
  have : Qbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by simpa [Ideal.mk_ker] using hPQ)
  let L := Localization.AtPrime Qbar
  have : IsDomain L :=
    IsLocalization.isDomain_of_le_nonZeroDivisors L Qbar.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Qbar.primeCompl L inferInstance
  let f : R →+* L := (algebraMap (R ⧸ P) L).comp (Ideal.Quotient.mk P)
  have hcbar_ne : Ideal.Quotient.mk P c ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hc P hP
  have hfc_ne : f c ≠ 0 := fun h0 ↦ hcbar_ne
    ((IsLocalization.injective L Qbar.primeCompl_le_nonZeroDivisors) (by simpa [f] using h0))
  have hxbar_notMem : Ideal.Quotient.mk P x ∉ Qbar := fun hmem ↦ by
    rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem with
      ⟨y, hyQ, hyx⟩
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hyx
    exact hxQ (by simpa using Q.sub_mem hyQ (hPQ hyx))
  have hfx_unit : IsUnit (f x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff L Qbar (Ideal.Quotient.mk P x)).mpr hxbar_notMem
  let mL : Ideal L := Qbar.map (algebraMap (R ⧸ P) L)
  have hmL_ne_top : mL ≠ ⊤ := by
    change Ideal.map (algebraMap (R ⧸ P) L) Qbar ≠ ⊤
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal Qbar L]
    exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top
  have hfc_mem_pow : ∀ n : ℕ, f c ∈ mL ^ n := fun n ↦ by
    let e := max E n
    have hn_le : n ≤ p ^ e :=
      (le_max_right E n).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have hcx_pow : c * x ^ p ^ e ∈ Q ^ p ^ e :=
      Q.frobeniusBracketPow_le_pow p e (hE e (le_max_left E n))
    have hmem_pe : f c * (f x) ^ p ^ e ∈ mL ^ p ^ e := by
      have h1 : Ideal.Quotient.mk P (c * x ^ p ^ e) ∈ Qbar ^ p ^ e :=
        Ideal.map_pow (Ideal.Quotient.mk P) Q (p ^ e) ▸ Ideal.mem_map_of_mem _ hcx_pow
      have h2 : f (c * x ^ p ^ e) ∈ mL ^ p ^ e :=
        Ideal.map_pow (algebraMap (R ⧸ P) L) Qbar (p ^ e) ▸ Ideal.mem_map_of_mem _ h1
      simpa [f, map_mul, map_pow] using h2
    rcases hfx_unit.pow (p ^ e) with ⟨u, hu⟩
    have hfc_pe : f c ∈ mL ^ p ^ e := by
      rw [← hu] at hmem_pe
      simpa [mul_assoc] using Ideal.mul_mem_right (↑u⁻¹) (mL ^ p ^ e) hmem_pe
    exact Ideal.pow_le_pow_right hn_le hfc_pe
  have hbot : f c ∈ (⨅ n : ℕ, mL ^ n) := Ideal.mem_iInf.mpr hfc_mem_pow
  rw [Ideal.iInf_pow_eq_bot_of_isDomain mL hmL_ne_top, Ideal.mem_bot] at hbot
  exact hfc_ne hbot

/-- Over a Noetherian ring `R` of prime characteristic `p`, `I.tightClosure p ≤ I.radical`. -/
theorem tightClosure_le_radical [IsNoetherianRing R] (I : Ideal R) :
    I.tightClosure p ≤ I.radical := by
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun Q ⟨hIQ, hQ⟩ ↦ (tightClosure_mono p hIQ).trans (hQ.isTightlyClosed p).le

/-- Over a Noetherian ring `R` of prime characteristic `p`, `(I^*).radical = I.radical`. -/
@[simp]
theorem radical_tightClosure [IsNoetherianRing R] (I : Ideal R) :
    (I.tightClosure p).radical = I.radical :=
  le_antisymm ((Ideal.radical_mono (I.tightClosure_le_radical p)).trans (Ideal.radical_idem I).le)
    (Ideal.radical_mono (I.le_tightClosure p))

/-- Over a Noetherian ring `R` of prime characteristic `p`, radical ideals are tightly closed. -/
theorem IsRadical.isTightlyClosed [IsNoetherianRing R] {I : Ideal R} (hI : I.IsRadical) :
    I.IsTightlyClosed p :=
  le_antisymm ((I.tightClosure_le_radical p).trans hI.radical.le) (I.le_tightClosure p)

/-- **Minimal-prime determination of tight closure**: over a Noetherian ring `R` of prime
characteristic `p`, `x ∈ I.tightClosure p` iff for every `P ∈ minimalPrimes R`,
`Ideal.Quotient.mk P x ∈ (I.map (Ideal.Quotient.mk P)).tightClosure p`. -/
theorem mem_tightClosure_iff_forall_minimalPrimes [IsNoetherianRing R] {I : Ideal R} {x : R} :
    x ∈ I.tightClosure p ↔
      ∀ (P : Ideal R) (hP : P ∈ minimalPrimes R),
        have := hP.isPrime
        Ideal.Quotient.mk P x ∈ (I.map (Ideal.Quotient.mk P)).tightClosure p := by
  classical
  refine ⟨fun hx P hP ↦ ?_, fun h ↦ ?_⟩
  · have : P.IsPrime := hP.isPrime
    rcases (mem_tightClosure_iff p).mp hx with ⟨c, hc, E, hE⟩
    refine (mem_tightClosure_iff p).mpr ⟨Ideal.Quotient.mk P c, ?_, E, fun e he ↦ ?_⟩
    · rw [Ring.mem_minimalPrimeCompl_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact hc P hP
    · have hmap_eq : (I.map (Ideal.Quotient.mk P)).frobeniusBracketPow p e =
          (I.frobeniusBracketPow p e).map (Ideal.Quotient.mk P) := by
        rw [frobeniusBracketPow_def, frobeniusBracketPow_def, Ideal.map_map, Ideal.map_map,
          RingHom.iterateFrobenius_comm]
      rw [hmap_eq, ← map_pow, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hE e he)
  · have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    let s : Finset (Ideal R) := hfin.toFinset
    have hs_mem : ∀ P : Ideal R, P ∈ s ↔ P ∈ minimalPrimes R := fun P ↦ hfin.mem_toFinset
    have hlift : ∀ P : s, ∃ cP : R, cP ∉ P.val ∧ ∃ EP : ℕ, ∀ e ≥ EP,
        cP * x ^ p ^ e ∈ I.frobeniusBracketPow p e ⊔ P.val := fun P ↦ by
      have hP : P.val ∈ minimalPrimes R := (hs_mem P.val).mp P.property
      have : P.val.IsPrime := hP.isPrime
      rcases (mem_tightClosure_iff p).mp (h P.val hP) with ⟨cbar, hcbar, EP, hEP⟩
      obtain ⟨cP, rfl⟩ := Ideal.Quotient.mk_surjective cbar
      have hcP : cP ∉ P.val := by
        rwa [Ring.mem_minimalPrimeCompl_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem] at hcbar
      refine ⟨cP, hcP, EP, fun e he ↦ ?_⟩
      have hqe := hEP e he
      have hmap_eq : (I.map (Ideal.Quotient.mk P.val)).frobeniusBracketPow p e =
          (I.frobeniusBracketPow p e).map (Ideal.Quotient.mk P.val) := by
        rw [frobeniusBracketPow_def, frobeniusBracketPow_def, Ideal.map_map, Ideal.map_map,
          RingHom.iterateFrobenius_comm]
      rw [hmap_eq] at hqe
      rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hqe with
        ⟨y, hyI, hy_eq⟩
      have hsub : cP * x ^ p ^ e - y ∈ P.val := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, ← hy_eq, sub_self]
      have hsum : cP * x ^ p ^ e = y + (cP * x ^ p ^ e - y) := by ring
      exact hsum ▸ Submodule.add_mem_sup hyI hsub
    choose cP hcP EP hEP using hlift
    have hd_ex : ∀ P : s, ∃ dP : R, dP ∉ P.val ∧ ∀ Q : s, Q ≠ P → dP ∈ Q.val := fun P ↦ by
      have hP : P.val ∈ minimalPrimes R := (hs_mem P.val).mp P.property
      obtain ⟨g, hgP, hg_all⟩ := Ideal.exists_notMem_forall_le_of_mem_minimalPrimes ⊥ hfin hP
      refine ⟨g, hgP, fun Q hQP ↦ ?_⟩
      have hQ : Q.val ∈ minimalPrimes R := (hs_mem Q.val).mp Q.property
      by_contra hgQ
      have hPQ : P.val ≤ Q.val := hg_all Q.val hQ.isPrime bot_le hgQ
      exact hQP (Subtype.ext (le_antisymm (hQ.2 ⟨hP.isPrime, bot_le⟩ hPQ) hPQ))
    choose dP hdP_not hdP_in using hd_ex
    let U : Finset s := Finset.univ
    let b : R := ∑ P ∈ U, dP P * cP P
    have hb_reg : b ∈ Ring.minimalPrimeCompl R :=
      Ring.mem_minimalPrimeCompl_iff.mpr fun Q hQ hbin ↦ by
        let Qs : s := ⟨Q, (hs_mem Q).mpr hQ⟩
        have hrest : ∑ P ∈ U.erase Qs, dP P * cP P ∈ Q := Q.sum_mem fun P hPe ↦
          Ideal.mul_mem_right _ Q (hdP_in P Qs (Finset.mem_erase.mp hPe).1.symm)
        have hb_split : b = dP Qs * cP Qs + ∑ P ∈ U.erase Qs, dP P * cP P := by
          change ∑ P ∈ U, dP P * cP P = _
          rw [← Finset.add_sum_erase U (fun P : s ↦ dP P * cP P) (Finset.mem_univ Qs)]
        have hterm : dP Qs * cP Qs ∈ Q := (Q.add_mem_iff_left hrest).mp (hb_split ▸ hbin)
        exact (hQ.isPrime.mem_or_mem hterm).elim (hdP_not Qs) (hcP Qs)
    let E₀ : ℕ := U.sup EP
    have hb_nil : ∀ e ≥ E₀, b * x ^ p ^ e ∈ I.frobeniusBracketPow p e ⊔ nilradical R :=
      fun e he ↦ by
        change (∑ P ∈ U, dP P * cP P) * x ^ p ^ e ∈ _
        rw [Finset.sum_mul]
        refine Submodule.sum_mem _ fun P hPU ↦ ?_
        rcases Submodule.mem_sup.mp (hEP P e ((Finset.le_sup hPU).trans he)) with
          ⟨u, huI, v, hvP, huv⟩
        refine Submodule.mem_sup.mpr ⟨dP P * u, Ideal.mul_mem_left _ _ huI, dP P * v, ?_, ?_⟩
        · rw [show nilradical R = sInf (minimalPrimes R) from Ideal.sInf_minimalPrimes.symm,
            Ideal.mem_sInf]
          intro Q hQ
          let Qs : s := ⟨Q, (hs_mem Q).mpr hQ⟩
          by_cases hQP : Qs = P
          · have hQP1 : Q = P.val := congrArg Subtype.val hQP
            exact hQP1 ▸ Ideal.mul_mem_left _ _ hvP
          · exact Ideal.mul_mem_right _ _ (hdP_in P Qs hQP)
        · linear_combination dP P * huv
    obtain ⟨N, hN⟩ :=
      Ideal.exists_radical_pow_le_of_fg (⊥ : Ideal R) (Ideal.fg_of_isNoetherianRing _)
    have hN_le : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    refine (mem_tightClosure_iff p).mpr
      ⟨b ^ p ^ N, Submonoid.pow_mem _ hb_reg (p ^ N), E₀ + N, fun e he ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, e = k + N := ⟨e - N, by omega⟩
    rcases Submodule.mem_sup.mp (hb_nil k (by omega)) with ⟨u, huI, v, hvN, huv⟩
    have hpow := congrArg (iterateFrobenius R p N) huv
    have hv0 : iterateFrobenius R p N v = 0 := Ideal.mem_bot.mp
      (hN (Ideal.pow_le_pow_right hN_le (Ideal.pow_mem_pow hvN (p ^ N))))
    have hrhs : iterateFrobenius R p N (b * x ^ p ^ k) = b ^ p ^ N * x ^ p ^ (k + N) := by
      rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm k N]
    rw [map_add, hv0, add_zero, hrhs] at hpow
    rw [← hpow, ← frobeniusBracketPow_frobeniusBracketPow, frobeniusBracketPow_def]
    exact Ideal.mem_map_of_mem (iterateFrobenius R p N) huI

/-- **Flat Frobenius triviality of tight closure**: over a Noetherian ring `R` of prime
characteristic `p` with flat Frobenius endomorphism, every ideal `I` is tightly closed. -/
theorem isTightlyClosed_of_flat_frobenius [IsNoetherianRing R]
    (hF : (frobenius R p).Flat) (I : Ideal R) : I.IsTightlyClosed p := by
  rw [isTightlyClosed_iff]
  rintro x ⟨c, hc, E, hE⟩
  let K : Ideal R := I.colon (Ideal.span {x} : Set R)
  have hc_pow : ∀ n : ℕ, c ∈ K ^ n := fun n ↦ by
    let e := max E n
    have hn_le : n ≤ p ^ e :=
      (le_max_right E n).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have hc_br : c ∈ K.frobeniusBracketPow p e := by
      rw [colon_frobeniusBracketPow_of_flat hF I (Submodule.fg_span_singleton x) e,
        frobeniusBracketPow_span_singleton, Ideal.colon_span, Submodule.mem_colon_singleton,
        smul_eq_mul]
      exact hE e (le_max_left E n)
    exact Ideal.pow_le_pow_right hn_le (K.frobeniusBracketPow_le_pow p e hc_br)
  have hc_inf : c ∈ (⨅ n : ℕ, K ^ n • (⊤ : Ideal R)) := by
    rw [Submodule.mem_iInf]
    exact fun n ↦ by simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hc_pow n
  obtain ⟨k, hk⟩ := (K.mem_iInf_smul_pow_eq_bot_iff c).mp hc_inf
  have hsub_zero : (1 - (k : R)) * c = 0 := by rw [sub_mul, one_mul, ← smul_eq_mul, hk, sub_self]
  have hsub_nil : 1 - (k : R) ∈ nilradical R := by
    rw [show nilradical R = sInf (minimalPrimes R) from Ideal.sInf_minimalPrimes.symm,
      Ideal.mem_sInf]
    exact fun P hP ↦ (hP.isPrime.mem_or_mem (hsub_zero ▸ P.zero_mem)).resolve_right (hc P hP)
  have hk_unit : IsUnit (k : R) := by
    have hnilp : IsNilpotent (1 - (k : R)) := hsub_nil
    simpa only [sub_sub_cancel] using hnilp.isUnit_one_sub
  have hone_K : (1 : R) ∈ I.colon (Ideal.span {x} : Set R) :=
    (Ideal.eq_top_iff_one K).mp (Ideal.eq_top_of_isUnit_mem K k.property hk_unit)
  rwa [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at hone_K

/-- **Principal normality for tight closure**: in an integrally closed Noetherian domain `R` of
prime characteristic `p`, every principal ideal `Ideal.span {a}` is tightly closed. -/
theorem isTightlyClosed_span_singleton_of_isIntegrallyClosed
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (a : R) :
    (Ideal.span {a}).IsTightlyClosed p := by
  by_cases ha : a = 0
  · subst ha
    have hbot : Ideal.span ({(0 : R)} : Set R) = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
    rw [hbot, isTightlyClosed_def, bot_tightClosure p, nilradical_eq_zero, Ideal.zero_eq_bot]
  · rw [isTightlyClosed_iff]
    rintro x ⟨c, hc, E, hE⟩
    rw [Ring.mem_minimalPrimeCompl_iff_ne_zero] at hc
    have hy_ex : ∀ j : ℕ, ∃ y : R, c * x ^ p ^ (E + j) = a ^ p ^ (E + j) * y := fun j ↦ by
      have hm := hE (E + j) (Nat.le_add_right E j)
      rwa [frobeniusBracketPow_span_singleton, Ideal.mem_span_singleton] at hm
    choose y hy using hy_ex
    let J : ℕ →o Ideal R :=
      { toFun := fun k ↦ Ideal.span (y '' Set.Iic k)
        monotone' := fun _ _ hij ↦ Ideal.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hij)) }
    obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› J
    have hy_mem : y (k + 1) ∈ Ideal.span (y '' (Finset.Iic k : Set ℕ)) := by
      rw [Finset.coe_Iic, show Ideal.span (y '' Set.Iic k) = Ideal.span (y '' Set.Iic (k + 1)) from
        hk (k + 1) (Nat.le_succ k)]
      exact Ideal.subset_span ⟨k + 1, Set.mem_Iic.mpr le_rfl, rfl⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' R).mp hy_mem
    let K := FractionRing R
    have haK : algebraMap R K a ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff R K).not.mpr ha
    have hcK : algebraMap R K c ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff R K).not.mpr hc
    let u : K := algebraMap R K x / algebraMap R K a
    have hyK : ∀ j : ℕ, algebraMap R K (y j) = algebraMap R K c * u ^ p ^ (E + j) := fun j ↦ by
      have hmap := congrArg (algebraMap R K) (hy j)
      rw [map_mul, map_pow, map_mul, map_pow] at hmap
      have hpow_ne : algebraMap R K a ^ p ^ (E + j) ≠ 0 := pow_ne_zero _ haK
      rw [div_pow]
      apply mul_left_cancel₀ hpow_ne
      calc algebraMap R K a ^ p ^ (E + j) * algebraMap R K (y j)
          = algebraMap R K c * algebraMap R K x ^ p ^ (E + j) := hmap.symm
        _ = algebraMap R K a ^ p ^ (E + j) *
              (algebraMap R K c *
                (algebraMap R K x ^ p ^ (E + j) / algebraMap R K a ^ p ^ (E + j))) := by
            field_simp [hpow_ne]
    have hu_rel : u ^ p ^ (E + (k + 1)) =
        ∑ j ∈ Finset.Iic k, algebraMap R K (r j) * u ^ p ^ (E + j) := by
      apply mul_left_cancel₀ hcK
      rw [← hyK (k + 1), ← hr, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, map_mul, hyK j]; ring
    let P : Polynomial R := Polynomial.X ^ p ^ (E + (k + 1)) -
      ∑ j ∈ Finset.Iic k, Polynomial.C (r j) * Polynomial.X ^ p ^ (E + j)
    have hP_monic : P.Monic := by
      apply Polynomial.monic_X_pow_sub
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj ↦ ?_)
      have hp_lt : p ^ (E + j) < p ^ (E + (k + 1)) :=
        Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by rw [Finset.mem_Iic] at hj; omega)
      calc (Polynomial.C (r j) * Polynomial.X ^ p ^ (E + j)).degree
          ≤ (Polynomial.C (r j)).degree + (Polynomial.X ^ p ^ (E + j) : Polynomial R).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + ↑(p ^ (E + j)) := by
          gcongr; · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
        _ = (p ^ (E + j) : ℕ) := zero_add _
        _ < (p ^ (E + (k + 1)) : ℕ) := Nat.cast_lt.mpr hp_lt
    have hP_eval : Polynomial.aeval u P = 0 := by
      simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      exact sub_eq_zero.mpr hu_rel
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨P, hP_monic, hP_eval⟩
    refine Ideal.mem_span_singleton.mpr ⟨z, IsFractionRing.injective R K ?_⟩
    rw [map_mul, hz]
    exact (mul_div_cancel₀ _ haK).symm

end PrimeChar

end Ideal

/-- Over any regular ring `R` of prime characteristic `p`, every ideal `I` is tightly closed
(`I^* = I`), combining `TauCeti.IsRegularRing.flat_frobenius` with
`Ideal.isTightlyClosed_of_flat_frobenius`. -/
theorem IsRegularRing.isTightlyClosed {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsRegularRing R] (I : Ideal R) : I.IsTightlyClosed p :=
  Ideal.isTightlyClosed_of_flat_frobenius p (TauCeti.IsRegularRing.flat_frobenius p) I
