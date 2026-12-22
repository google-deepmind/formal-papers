module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import PaperLib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.RingTheory.WittVector.PadicInt

import TauCeti.RingTheory.WittVector.Units

/-!
# Artin–Schreier–Witt Operators, Prime Fixed Subrings, Exact Sequences, and Cyclic `p^n`-Cokernels

Artin–Schreier–Witt theory on `WittVector p R` and `TruncatedWittVector p n R` in characteristic
`p`: `(ZMod (p ^ n))`-modules; operators `F - id` and `F_n - id`, truncated prime Witt embeddings,
Frobenius-fixed subrings, and cokernels; intertwining, domain kernel rigidity, and
`ZMod p × ZMod p` counterexamples; four-way surjectivity `TFAE`, exact sequences, and cokernels.

## Main declarations
* `TruncatedWittVector.natCast_pow_char_eq_zero`, `TruncatedWittVector.instModuleZModPow`.
* `WittVector.artinSchreierWitt`, `TruncatedWittVector.artinSchreierWitt`,
  `TruncatedWittVector.primeWittHom`,
  `WittVector.frobeniusFixedSubring`, `TruncatedWittVector.frobeniusFixedSubring`,
  `WittVector.ArtinSchreierWittCoker`, `TruncatedWittVector.ArtinSchreierWittCoker`,
  `WittVector.artinSchreierWittCokerMk`, `TruncatedWittVector.artinSchreierWittCokerMk`.
* `WittVector.padicIntEquivFrobeniusFixedSubring`,
  `TruncatedWittVector.zmodPowEquivFrobeniusFixedSubring`,
  `WittVector.teichmuller_prod_zmod_mem_ker_and_notMem_range_padicIntHom`,
  `TruncatedWittVector.teichmuller_prod_zmod_mem_ker_and_notMem_range_primeWittHom`.
* `WittVector.artinSchreierWitt_surjective_tfae`, `WittVector.artinSchreierWitt_surjective_iff`,
  `TruncatedWittVector.artinSchreierWitt_surjective_iff`,
  `WittVector.exact_padicIntHom_artinSchreierWitt`,
  `TruncatedWittVector.exact_primeWittHom_artinSchreierWitt`,
  `WittVector.artinSchreierWittCokerZModAddEquiv`,
  `TruncatedWittVector.artinSchreierWittCokerOneLinearEquiv`,
  `TruncatedWittVector.artinSchreierWittCokerZModLinearEquiv`.
-/

@[expose] public section

/-! ### 1. Prime-Power Characteristic of Truncated Witt Rings (`prop:witt-truncated-char`) -/

namespace TruncatedWittVector
section CharPPow
variable (p n : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]

/-- In `TruncatedWittVector p n R` over a characteristic-`p` ring `R`, `(p ^ n : W_n(R)) = 0`. -/
theorem natCast_pow_char_eq_zero : ((p ^ n : ℕ) : TruncatedWittVector p n R) = 0 :=
  CharP.cast_eq_zero (TruncatedWittVector p n R) (p ^ n)

/-- Scoped `(ZMod (p ^ n))`-module structure on `TruncatedWittVector p n R` when `R` has
characteristic `p`. Declared `scoped` to avoid a `SMul` diamond with `Algebra` structures (such as
`(primeWittHom p n R).toAlgebra` or `ZMod.algebra`) on the `CommRing`
`TruncatedWittVector p n R`. -/
noncomputable scoped instance instModuleZModPow :
    Module (ZMod (p ^ n)) (TruncatedWittVector p n R) :=
  AddCommGroup.zmodModule fun x ↦ by rw [nsmul_eq_mul, natCast_pow_char_eq_zero, zero_mul]
end CharPPow
end TruncatedWittVector
/-! ### 2. Artin–Schreier–Witt Operators, Prime Embeddings, Fixed Subrings, and Cokernels -/

namespace WittVector
section OperatorsAndEmbeddings
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
local notation "𝕎" => WittVector p

/-- The Artin–Schreier–Witt additive endomorphism `wp(x) = F(x) - x` on `WittVector p R`. -/
noncomputable def artinSchreierWitt : 𝕎 R →+ 𝕎 R :=
  (frobenius (p := p) (R := R)).toAddMonoidHom - AddMonoidHom.id (𝕎 R)

/-- Unfolding equation for `WittVector.artinSchreierWitt`. -/
theorem artinSchreierWitt_def :
    artinSchreierWitt p R =
      (frobenius (p := p) (R := R)).toAddMonoidHom - AddMonoidHom.id (𝕎 R) := rfl

variable {p R} in
@[simp, grind =] theorem artinSchreierWitt_apply (x : 𝕎 R) :
    artinSchreierWitt p R x = frobenius x - x := rfl

variable {p R} in
/-- Zeroth Witt coordinate of `WittVector.artinSchreierWitt` in characteristic `p`:
`(wp(x))_0 = x_0 ^ p - x_0`. -/
@[grind =] theorem coeff_zero_artinSchreierWitt [CharP R p] (x : 𝕎 R) :
    (artinSchreierWitt p R x).coeff 0 = x.coeff 0 ^ p - x.coeff 0 := by
  rw [artinSchreierWitt_apply, sub_coeff_zero, coeff_frobenius_charP]

/-- The Frobenius-fixed subring `W(R)^{F = 1} = {x ∈ W(R) | F(x) = x}` of `WittVector p R`. -/
noncomputable def frobeniusFixedSubring : Subring (𝕎 R) :=
  (frobenius (p := p) (R := R)).eqLocus (RingHom.id (𝕎 R))

/-- Unfolding equation for `WittVector.frobeniusFixedSubring`. -/
theorem frobeniusFixedSubring_def :
    frobeniusFixedSubring p R =
      (frobenius (p := p) (R := R)).eqLocus (RingHom.id (𝕎 R)) := rfl

variable {p R} in
@[simp, grind =] theorem mem_frobeniusFixedSubring_iff {x : 𝕎 R} :
    x ∈ frobeniusFixedSubring p R ↔ frobenius x = x := Iff.rfl

/-- The additive kernel of `WittVector.artinSchreierWitt p R` equals the underlying additive
subgroup of `WittVector.frobeniusFixedSubring p R`. -/
@[simp, grind =] theorem ker_artinSchreierWitt :
    (artinSchreierWitt p R).ker = (frobeniusFixedSubring p R).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, artinSchreierWitt_apply, sub_eq_zero, Subring.mem_toAddSubgroup,
    mem_frobeniusFixedSubring_iff]

/-- The **Artin–Schreier–Witt cokernel** `ASW(R) = W(R) ⧸ im(wp)` of a commutative ring `R`. -/
def ArtinSchreierWittCoker : Type _ := 𝕎 R ⧸ (artinSchreierWitt p R).range

/-- Unfolding equation for `WittVector.ArtinSchreierWittCoker`. -/
theorem artinSchreierWittCoker_def :
    ArtinSchreierWittCoker p R = (𝕎 R ⧸ (artinSchreierWitt p R).range) := rfl

/-- Additive commutative group structure on `WittVector.ArtinSchreierWittCoker p R`. -/
noncomputable instance ArtinSchreierWittCoker.instAddCommGroup :
    AddCommGroup (ArtinSchreierWittCoker p R) :=
  QuotientAddGroup.Quotient.addCommGroup (artinSchreierWitt p R).range

/-- Canonical additive quotient projection `W(R) →+ WittVector.ArtinSchreierWittCoker p R`. -/
noncomputable def artinSchreierWittCokerMk : 𝕎 R →+ ArtinSchreierWittCoker p R :=
  QuotientAddGroup.mk' (artinSchreierWitt p R).range

/-- Unfolding equation for `WittVector.artinSchreierWittCokerMk`. -/
theorem artinSchreierWittCokerMk_def :
    artinSchreierWittCokerMk p R = QuotientAddGroup.mk' (artinSchreierWitt p R).range := rfl

/-- `WittVector.artinSchreierWittCokerMk` is surjective. -/
theorem artinSchreierWittCokerMk_surjective :
    Function.Surjective (artinSchreierWittCokerMk p R) :=
  QuotientAddGroup.mk'_surjective _

variable {p R} in
/-- `artinSchreierWittCokerMk p R x = 0` if and only if `x` is of the form `frobenius y - y`. -/
@[simp, grind =] theorem artinSchreierWittCokerMk_eq_zero_iff (x : 𝕎 R) :
    artinSchreierWittCokerMk p R x = 0 ↔ ∃ y : 𝕎 R, frobenius y - y = x := by
  change QuotientAddGroup.mk' (artinSchreierWitt p R).range x = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [artinSchreierWitt_apply]

variable {p R} in
/-- `WittVector.artinSchreierWittCokerMk` annihilates `WittVector.artinSchreierWitt p R x`. -/
@[grind =] theorem artinSchreierWittCokerMk_artinSchreierWitt (x : 𝕎 R) :
    artinSchreierWittCokerMk p R (artinSchreierWitt p R x) = 0 :=
  (artinSchreierWittCokerMk_eq_zero_iff (artinSchreierWitt p R x)).mpr ⟨x, rfl⟩

variable {p R} in
/-- Two Witt vectors have the same image under `WittVector.artinSchreierWittCokerMk` if and only if
their difference is of the form `frobenius z - z`. -/
theorem artinSchreierWittCokerMk_eq_iff (x y : 𝕎 R) :
    artinSchreierWittCokerMk p R x = artinSchreierWittCokerMk p R y ↔
      ∃ z : 𝕎 R, frobenius z - z = x - y := by
  rw [← sub_eq_zero, ← map_sub, artinSchreierWittCokerMk_eq_zero_iff]
end OperatorsAndEmbeddings
end WittVector

namespace TruncatedWittVector
section OperatorsAndEmbeddings
variable (p n : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]

/-- The truncated Artin–Schreier–Witt additive endomorphism `wp_n(x) = F_n(x) - x` on
`TruncatedWittVector p n R` over a commutative ring `R` of characteristic `p`. -/
noncomputable def artinSchreierWitt :
    TruncatedWittVector p n R →+ TruncatedWittVector p n R :=
  (frobeniusEnd (p := p) (n := n) (R := R)).toAddMonoidHom -
    AddMonoidHom.id (TruncatedWittVector p n R)

/-- Unfolding equation for `TruncatedWittVector.artinSchreierWitt`. -/
theorem artinSchreierWitt_def :
    artinSchreierWitt p n R =
      (frobeniusEnd (p := p) (n := n) (R := R)).toAddMonoidHom -
        AddMonoidHom.id (TruncatedWittVector p n R) := rfl

variable {p n R} in
@[simp, grind =] theorem artinSchreierWitt_apply (x : TruncatedWittVector p n R) :
    artinSchreierWitt p n R x = frobeniusEnd x - x := rfl

variable {p n R} in
/-- Zeroth Witt coordinate of `TruncatedWittVector.artinSchreierWitt` (`n ≠ 0`):
`(wp_n(x))_0 = x_0 ^ p - x_0`. -/
@[grind =] theorem coeff_zero_artinSchreierWitt [NeZero n] (x : TruncatedWittVector p n R) :
    (artinSchreierWitt p n R x).coeff 0 = x.coeff 0 ^ p - x.coeff 0 := by
  simpa only [constantCoeff_apply, coeff_frobeniusEnd, artinSchreierWitt_apply] using
    map_sub (constantCoeff (p := p) (A := R) (n := n)) (frobeniusEnd x) x

/-- The canonical truncated prime Witt ring homomorphism `ZMod (p ^ n) →+* W_n(R)` over a
characteristic-`p` commutative ring `R`. -/
noncomputable def primeWittHom : ZMod (p ^ n) →+* TruncatedWittVector p n R :=
  (map n (ZMod.castHom dvd_rfl R)).comp (zmodEquivTrunc p n).toRingHom

/-- Unfolding equation for `TruncatedWittVector.primeWittHom`. -/
theorem primeWittHom_def :
    primeWittHom p n R = (map n (ZMod.castHom dvd_rfl R)).comp (zmodEquivTrunc p n).toRingHom := rfl

/-- The truncated prime Witt homomorphism `ι_{R, n} : ZMod (p ^ n) →+* TruncatedWittVector p n R`
is injective for every `n : ℕ` and every commutative ring `R` of prime characteristic `p`. -/
theorem primeWittHom_injective : Function.Injective (primeWittHom p n R) :=
  (map_injective n (ZMod.castHom dvd_rfl R) (ZMod.castHom_injective R)).comp
    (zmodEquivTrunc p n).injective

variable {p n R} in
/-- Truncating `TauCeti.WittVector.padicIntHom p R c` to length `n` agrees with
`TruncatedWittVector.primeWittHom p n R (PadicInt.toZModPow n c)`. -/
@[simp, grind =] theorem wittVector_truncate_padicIntHom (c : ℤ_[p]) :
    WittVector.truncate n (TauCeti.WittVector.padicIntHom p R c) =
      primeWittHom p n R (PadicInt.toZModPow n c) := by
  have htr : WittVector.truncate n (WittVector.fromPadicInt p c) =
      zmodEquivTrunc p n (PadicInt.toZModPow n c) := by
    rw [WittVector.fromPadicInt, WittVector.truncate_lift]; rfl
  ext i
  rw [WittVector.coeff_truncate, TauCeti.WittVector.coeff_padicIntHom, primeWittHom_def,
    RingHom.comp_apply, RingEquiv.coe_toRingHom, map_coeff]
  simpa only [WittVector.coeff_truncate] using
    congrArg (fun x ↦ ZMod.castHom dvd_rfl R (coeff i x)) htr

variable {p n R} in
/-- Compatibility of `TruncatedWittVector.primeWittHom` with truncation `W_m(R) →+* W_n(R)` for
`n ≤ m`. -/
@[simp, grind =] theorem truncate_primeWittHom {m : ℕ} (hm : n ≤ m) (c : ZMod (p ^ m)) :
    truncate hm (primeWittHom p m R c) =
      primeWittHom p n R (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ n)) c) := by
  rw [primeWittHom_def, RingHom.comp_apply, ← map_truncate]
  exact congrArg (map n (ZMod.castHom dvd_rfl R)) (commutes' p n hm c)

/-- The Frobenius-fixed subring `W_n(R)^{F_n = 1} = {x ∈ W_n(R) | F_n(x) = x}` of
`TruncatedWittVector p n R`. -/
noncomputable def frobeniusFixedSubring : Subring (TruncatedWittVector p n R) :=
  (frobeniusEnd (p := p) (n := n) (R := R)).eqLocus (RingHom.id (TruncatedWittVector p n R))

/-- Unfolding equation for `TruncatedWittVector.frobeniusFixedSubring`. -/
theorem frobeniusFixedSubring_def :
    frobeniusFixedSubring p n R =
      (frobeniusEnd (p := p) (n := n) (R := R)).eqLocus
        (RingHom.id (TruncatedWittVector p n R)) := rfl

variable {p n R} in
@[simp, grind =] theorem mem_frobeniusFixedSubring_iff {x : TruncatedWittVector p n R} :
    x ∈ frobeniusFixedSubring p n R ↔ frobeniusEnd x = x := Iff.rfl

/-- The additive kernel of `TruncatedWittVector.artinSchreierWitt p n R` equals the underlying
additive subgroup of `TruncatedWittVector.frobeniusFixedSubring p n R`. -/
@[simp, grind =] theorem ker_artinSchreierWitt :
    (artinSchreierWitt p n R).ker = (frobeniusFixedSubring p n R).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, artinSchreierWitt_apply, sub_eq_zero, Subring.mem_toAddSubgroup,
    mem_frobeniusFixedSubring_iff]

/-- The **truncated Artin–Schreier–Witt cokernel** `ASW_n(R) = W_n(R) ⧸ im(wp_n)` of a
characteristic-`p` commutative ring `R`. -/
def ArtinSchreierWittCoker : Type _ :=
  TruncatedWittVector p n R ⧸ (artinSchreierWitt p n R).range

/-- Unfolding equation for `TruncatedWittVector.ArtinSchreierWittCoker`. -/
theorem artinSchreierWittCoker_def :
    ArtinSchreierWittCoker p n R =
      (TruncatedWittVector p n R ⧸ (artinSchreierWitt p n R).range) := rfl

/-- Additive commutative group structure on `TruncatedWittVector.ArtinSchreierWittCoker p n R`. -/
noncomputable instance ArtinSchreierWittCoker.instAddCommGroup :
    AddCommGroup (ArtinSchreierWittCoker p n R) :=
  QuotientAddGroup.Quotient.addCommGroup (artinSchreierWitt p n R).range

/-- Canonical `(ZMod (p ^ n))`-module structure on `ArtinSchreierWittCoker p n R`. -/
noncomputable instance ArtinSchreierWittCoker.instModuleZModPow :
    Module (ZMod (p ^ n)) (ArtinSchreierWittCoker p n R) :=
  QuotientAddGroup.zmodModule fun x ↦ by
    rw [nsmul_eq_mul, natCast_pow_char_eq_zero, zero_mul]; exact zero_mem _

/-- Canonical `(ZMod p)`-module structure on `ArtinSchreierWittCoker p 1 R`, registered at low
priority; at concrete primes where `p ^ 1` reduces to `p`, it is definitionally equal to
`ArtinSchreierWittCoker.instModuleZModPow` (both via `QuotientAddGroup.zmodModule`). -/
noncomputable instance (priority := low) ArtinSchreierWittCoker.instModuleZModOne :
    Module (ZMod p) (ArtinSchreierWittCoker p 1 R) :=
  QuotientAddGroup.zmodModule fun x ↦ by
    have hp1 : ((p : ℕ) : TruncatedWittVector p 1 R) = 0 := by
      simpa only [pow_one] using natCast_pow_char_eq_zero p 1 R
    rw [nsmul_eq_mul, hp1, zero_mul]; exact zero_mem _

/-- Canonical additive quotient projection
`W_n(R) →+ TruncatedWittVector.ArtinSchreierWittCoker p n R`. -/
noncomputable def artinSchreierWittCokerMk :
    TruncatedWittVector p n R →+ ArtinSchreierWittCoker p n R :=
  QuotientAddGroup.mk' (artinSchreierWitt p n R).range

/-- Unfolding equation for `TruncatedWittVector.artinSchreierWittCokerMk`. -/
theorem artinSchreierWittCokerMk_def :
    artinSchreierWittCokerMk p n R = QuotientAddGroup.mk' (artinSchreierWitt p n R).range := rfl

/-- `TruncatedWittVector.artinSchreierWittCokerMk` is surjective. -/
theorem artinSchreierWittCokerMk_surjective :
    Function.Surjective (artinSchreierWittCokerMk p n R) :=
  QuotientAddGroup.mk'_surjective _

variable {p n R} in
/-- `artinSchreierWittCokerMk p n R x = 0` if and only if `x` is of the form
`frobeniusEnd y - y`. -/
@[simp, grind =] theorem artinSchreierWittCokerMk_eq_zero_iff (x : TruncatedWittVector p n R) :
    artinSchreierWittCokerMk p n R x = 0 ↔
      ∃ y : TruncatedWittVector p n R, frobeniusEnd y - y = x := by
  change QuotientAddGroup.mk' (artinSchreierWitt p n R).range x = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [artinSchreierWitt_apply]

variable {p n R} in
/-- `TruncatedWittVector.artinSchreierWittCokerMk` annihilates `artinSchreierWitt p n R x`. -/
@[grind =] theorem artinSchreierWittCokerMk_artinSchreierWitt
    (x : TruncatedWittVector p n R) :
    artinSchreierWittCokerMk p n R (artinSchreierWitt p n R x) = 0 :=
  (artinSchreierWittCokerMk_eq_zero_iff (artinSchreierWitt p n R x)).mpr ⟨x, rfl⟩

variable {p n R} in
/-- Two truncated Witt vectors have the same image under
`TruncatedWittVector.artinSchreierWittCokerMk` if and only if their difference is of the form
`frobeniusEnd z - z`. -/
theorem artinSchreierWittCokerMk_eq_iff (x y : TruncatedWittVector p n R) :
    artinSchreierWittCokerMk p n R x = artinSchreierWittCokerMk p n R y ↔
      ∃ z : TruncatedWittVector p n R, frobeniusEnd z - z = x - y := by
  rw [← sub_eq_zero, ← map_sub, artinSchreierWittCokerMk_eq_zero_iff]
end OperatorsAndEmbeddings
/-! ### 3. Intertwining Identities, Fixed-Subring Rigidity, and Disconnected Failure -/
section Intertwining
variable {p n m k : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [CharP R p] [CharP S p]

/-- `WittVector.truncate n` intertwines `WittVector.artinSchreierWitt` and
`TruncatedWittVector.artinSchreierWitt`. -/
@[grind =] theorem artinSchreierWitt_wittVector_truncate (x : WittVector p R) :
    artinSchreierWitt p n R (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.artinSchreierWitt p R x) := by
  rw [artinSchreierWitt_apply, WittVector.artinSchreierWitt_apply, map_sub,
    frobeniusEnd_wittVector_truncate]

/-- `TruncatedWittVector.truncate hm` (`n ≤ m`) commutes with `artinSchreierWitt`. -/
@[grind =] theorem truncate_artinSchreierWitt (hm : n ≤ m) (x : TruncatedWittVector p m R) :
    truncate hm (artinSchreierWitt p m R x) = artinSchreierWitt p n R (truncate hm x) := by
  rw [artinSchreierWitt_apply, artinSchreierWitt_apply, map_sub, truncate_frobeniusEnd]

/-- Functorial pushforward `TruncatedWittVector.map n f` along any ring homomorphism `f : R →+* S`
between characteristic-`p` rings intertwines `TruncatedWittVector.artinSchreierWitt`. -/
@[grind =] theorem map_artinSchreierWitt (f : R →+* S) (x : TruncatedWittVector p n R) :
    map n f (artinSchreierWitt p n R x) = artinSchreierWitt p n S (map n f x) := by
  rw [artinSchreierWitt_apply, artinSchreierWitt_apply, map_sub]
  congr 1; ext i; rw [map_coeff, coeff_frobeniusEnd, coeff_frobeniusEnd, map_coeff, map_pow]

/-- `TruncatedWittVector.artinSchreierWitt` commutes with `TruncatedWittVector.verschiebung`. -/
@[grind =] theorem artinSchreierWitt_verschiebung (x : TruncatedWittVector p n R) :
    artinSchreierWitt p (n + 1) R (verschiebung x) = verschiebung (artinSchreierWitt p n R x) := by
  rw [artinSchreierWitt_apply, artinSchreierWitt_apply, map_sub, verschiebung_frobeniusEnd]

/-- `TruncatedWittVector.artinSchreierWitt` commutes with `n`-fold shifted Verschiebung
`TruncatedWittVector.verschiebungIterate n : W_k(R) →+ W_{n + k}(R)`. -/
@[grind =] theorem artinSchreierWitt_verschiebungIterate (n : ℕ)
    (y : TruncatedWittVector p k R) :
    artinSchreierWitt p (n + k) R (verschiebungIterate n y) =
      verschiebungIterate n (artinSchreierWitt p k R y) := by
  rw [artinSchreierWitt_apply, artinSchreierWitt_apply, map_sub, verschiebungIterate_frobeniusEnd]

/-- Under `TruncatedWittVector.oneEquiv p R : W_1(R) ≃+* R`, `artinSchreierWitt p 1 R`
corresponds to the scalar Artin–Schreier map `ExpChar.artinSchreierHom R p` (`r ↦ r ^ p - r`). -/
@[grind =] theorem oneEquiv_artinSchreierWitt (x : TruncatedWittVector p 1 R) :
    oneEquiv p R (artinSchreierWitt p 1 R x) =
      ExpChar.artinSchreierHom R p (oneEquiv p R x) := by
  rw [artinSchreierWitt_apply, map_sub, oneEquiv_apply, coeff_frobeniusEnd,
    oneEquiv_apply, ExpChar.artinSchreierHom_apply]
end Intertwining
end TruncatedWittVector

namespace WittVector
section IntertwiningAndRigidity
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
local notation "𝕎" => WittVector p

/-- Functorial pushforward `WittVector.map f` along any ring homomorphism `f : R →+* S` between
characteristic-`p` rings intertwines `WittVector.artinSchreierWitt`. -/
@[grind =] theorem map_artinSchreierWitt (f : R →+* S) (x : 𝕎 R) :
    map f (artinSchreierWitt p R x) = artinSchreierWitt p S (map f x) := by
  rw [artinSchreierWitt_apply, artinSchreierWitt_apply, map_sub]
  congr 1; ext i; rw [map_coeff, coeff_frobenius_charP, coeff_frobenius_charP, map_coeff, map_pow]

/-- `WittVector.artinSchreierWitt` commutes with `WittVector.verschiebung` in characteristic `p`. -/
@[grind =] theorem artinSchreierWitt_verschiebung (x : 𝕎 R) :
    artinSchreierWitt p R (verschiebung x) = verschiebung (artinSchreierWitt p R x) := by
  rw [artinSchreierWitt_apply, ← verschiebung_frobenius_comm x,
    ← map_sub (verschiebung : 𝕎 R →+ 𝕎 R), artinSchreierWitt_apply]

/-- Over `ZMod p`, `WittVector.artinSchreierWitt` vanishes identically. -/
@[simp, grind =] theorem artinSchreierWitt_zmod_eq_zero : artinSchreierWitt p (ZMod p) = 0 := by
  ext x i; rw [artinSchreierWitt_apply, frobenius_zmodp, sub_self, AddMonoidHom.zero_apply]

/-- The image of `TauCeti.WittVector.padicIntHom p R` lies in
`(WittVector.artinSchreierWitt p R).ker`. -/
theorem padicIntHom_mem_ker_artinSchreierWitt (c : ℤ_[p]) :
    TauCeti.WittVector.padicIntHom p R c ∈ (artinSchreierWitt p R).ker := by
  rw [ker_artinSchreierWitt, Subring.mem_toAddSubgroup, mem_frobeniusFixedSubring_iff]
  exact TauCeti.WittVector.frobenius_padicIntHom p R c

/-- Whenever every Frobenius-fixed element `r ^ p = r` in `R` lies in the prime subring
`Set.range (ZMod.castHom dvd_rfl R)`, the range of `TauCeti.WittVector.padicIntHom p R` equals
`WittVector.frobeniusFixedSubring p R`. -/
theorem range_padicIntHom_eq_frobeniusFixedSubring_of_forall_pow_eq
    (hfix : ∀ r : R, r ^ p = r → r ∈ Set.range (ZMod.castHom dvd_rfl R)) :
    (TauCeti.WittVector.padicIntHom p R).range = frobeniusFixedSubring p R := by
  ext x
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ mem_frobeniusFixedSubring_iff.mpr
      (TauCeti.WittVector.frobenius_padicIntHom p R c),
    fun hx ↦ ?_⟩
  rw [mem_frobeniusFixedSubring_iff] at hx
  have hcoord : ∀ i : ℕ, ∃ a : ZMod p, ZMod.castHom dvd_rfl R a = x.coeff i := fun i ↦
    hfix (x.coeff i) (by simpa only [coeff_frobenius_charP] using congrArg (fun z ↦ z.coeff i) hx)
  let w : 𝕎 (ZMod p) := mk p fun i ↦ (hcoord i).choose
  refine ⟨toPadicInt p w, ?_⟩
  have hw : fromPadicInt p (toPadicInt p w) = w := fromPadicInt_comp_toPadicInt_ext p w
  ext i
  rw [TauCeti.WittVector.coeff_padicIntHom, hw]
  exact (hcoord i).choose_spec

/-- Under `∀ r : R, r ^ p = r → r ∈ Set.range (ZMod.castHom dvd_rfl R)`, the additive kernel of
`WittVector.artinSchreierWitt p R` equals
`(TauCeti.WittVector.padicIntHom p R).toAddMonoidHom.range`. -/
theorem ker_artinSchreierWitt_eq_range_padicIntHom_of_forall_pow_eq
    (hfix : ∀ r : R, r ^ p = r → r ∈ Set.range (ZMod.castHom dvd_rfl R)) :
    (artinSchreierWitt p R).ker = (TauCeti.WittVector.padicIntHom p R).toAddMonoidHom.range := by
  rw [ker_artinSchreierWitt,
    ← range_padicIntHom_eq_frobeniusFixedSubring_of_forall_pow_eq hfix]; rfl
section Domain
variable [IsDomain R]

private theorem pow_char_eq_self_iff_mem_range_zmodCast (r : R) :
    r ^ p = r ↔ r ∈ Set.range (ZMod.castHom dvd_rfl R) := by
  have hmem : r ^ p = r ↔ r ∈ TauCeti.frobeniusFixedSubring R p 1 := by
    rw [TauCeti.mem_frobeniusFixedSubring, pow_one]
  rw [hmem, ExpChar.frobeniusFixedSubring_one_eq_range_castHom R p]; exact RingHom.mem_range

/-- Over an integral domain `R` of characteristic `p`, `(TauCeti.WittVector.padicIntHom p R).range`
equals `WittVector.frobeniusFixedSubring p R`. -/
theorem range_padicIntHom_eq_frobeniusFixedSubring :
    (TauCeti.WittVector.padicIntHom p R).range = frobeniusFixedSubring p R :=
  range_padicIntHom_eq_frobeniusFixedSubring_of_forall_pow_eq fun r hr ↦
    (pow_char_eq_self_iff_mem_range_zmodCast r).mp hr

/-- Over an integral domain `R` of characteristic `p`, `(WittVector.artinSchreierWitt p R).ker`
equals `(TauCeti.WittVector.padicIntHom p R).toAddMonoidHom.range`. -/
theorem ker_artinSchreierWitt_eq_range_padicIntHom :
    (artinSchreierWitt p R).ker = (TauCeti.WittVector.padicIntHom p R).toAddMonoidHom.range :=
  ker_artinSchreierWitt_eq_range_padicIntHom_of_forall_pow_eq fun r hr ↦
    (pow_char_eq_self_iff_mem_range_zmodCast r).mp hr

variable (p R) in
/-- Canonical ring isomorphism `ℤ_[p] ≃+* WittVector.frobeniusFixedSubring p R` over any integral
domain `R` of characteristic `p`. -/
noncomputable def padicIntEquivFrobeniusFixedSubring : ℤ_[p] ≃+* frobeniusFixedSubring p R :=
  RingEquiv.ofBijective
    ((TauCeti.WittVector.padicIntHom p R).codRestrict (frobeniusFixedSubring p R) fun c ↦
      mem_frobeniusFixedSubring_iff.mpr (TauCeti.WittVector.frobenius_padicIntHom p R c))
    ⟨fun a b hab ↦ TauCeti.WittVector.padicIntHom_injective p R (congrArg Subtype.val hab),
      fun y ↦ by
      have hy : (y : 𝕎 R) ∈ (TauCeti.WittVector.padicIntHom p R).range := by
        rw [range_padicIntHom_eq_frobeniusFixedSubring]; exact y.property
      obtain ⟨c, hc⟩ := hy; exact ⟨c, Subtype.ext hc⟩⟩

/-- Underlying ring homomorphism of `WittVector.padicIntEquivFrobeniusFixedSubring`. -/
theorem padicIntEquivFrobeniusFixedSubring_def :
    (padicIntEquivFrobeniusFixedSubring p R).toRingHom =
      (TauCeti.WittVector.padicIntHom p R).codRestrict (frobeniusFixedSubring p R) fun c ↦
        mem_frobeniusFixedSubring_iff.mpr (TauCeti.WittVector.frobenius_padicIntHom p R c) := rfl

@[simp, grind =] theorem coe_padicIntEquivFrobeniusFixedSubring_apply (c : ℤ_[p]) :
    ((padicIntEquivFrobeniusFixedSubring p R c : frobeniusFixedSubring p R) : 𝕎 R) =
      TauCeti.WittVector.padicIntHom p R c := rfl

@[simp, grind =] theorem padicIntEquivFrobeniusFixedSubring_symm_padicIntHom (c : ℤ_[p]) :
    (padicIntEquivFrobeniusFixedSubring p R).symm
      ⟨TauCeti.WittVector.padicIntHom p R c, TauCeti.WittVector.frobenius_padicIntHom p R c⟩ =
        c := by
  apply (padicIntEquivFrobeniusFixedSubring p R).injective
  ext1; rw [RingEquiv.apply_symm_apply, coe_padicIntEquivFrobeniusFixedSubring_apply]
end Domain

private theorem zmodCast_prod_ne_one_zero [CharP (ZMod p × ZMod p) p] (a : ZMod p) :
    ZMod.castHom dvd_rfl (ZMod p × ZMod p) a ≠ (1, 0) := by
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective a
  intro h
  rw [map_natCast] at h
  exact one_ne_zero ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))

variable (p) in
/-- **Disconnected counterexample on `W(ZMod p × ZMod p)`**: the Teichmüller idempotent
`teichmuller p (1, 0)` lies in `ker(artinSchreierWitt)` yet outside `Set.range(padicIntHom)`. -/
theorem teichmuller_prod_zmod_mem_ker_and_notMem_range_padicIntHom :
    let _ : CharP (ZMod p × ZMod p) p := Prod.charP (ZMod p) (ZMod p) p
    teichmuller p ((1, 0) : ZMod p × ZMod p) ∈
        (artinSchreierWitt p (ZMod p × ZMod p)).ker ∧
      teichmuller p ((1, 0) : ZMod p × ZMod p) ∉
        Set.range (TauCeti.WittVector.padicIntHom p (ZMod p × ZMod p)) := by
  let _ : CharP (ZMod p × ZMod p) p := Prod.charP (ZMod p) (ZMod p) p
  refine ⟨?_, ?_⟩
  · rw [ker_artinSchreierWitt, Subring.mem_toAddSubgroup, mem_frobeniusFixedSubring_iff,
      frobenius_eq_map_frobenius, map_teichmuller, _root_.frobenius_def]
    rw [show ((1, 0) : ZMod p × ZMod p) ^ p = (1, 0) from
      Prod.ext (one_pow p) (zero_pow (Fact.out : p.Prime).ne_zero)]
  · rintro ⟨c, hc⟩
    have h0 := congrArg (fun x : WittVector p (ZMod p × ZMod p) ↦ x.coeff 0) hc
    rw [TauCeti.WittVector.coeff_padicIntHom, teichmuller_coeff_zero] at h0
    exact zmodCast_prod_ne_one_zero _ h0
end IntertwiningAndRigidity
end WittVector

namespace TruncatedWittVector
section Rigidity
variable {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

/-- Over `ZMod p`, `TruncatedWittVector.frobeniusEnd` is the identity ring homomorphism. -/
@[simp, grind =] theorem frobeniusEnd_zmod_eq_id :
    frobeniusEnd (p := p) (n := n) (R := ZMod p) = RingHom.id _ := by
  ext x i; rw [coeff_frobeniusEnd, RingHom.id_apply, ZMod.pow_card]

/-- Over `ZMod p`, `TruncatedWittVector.artinSchreierWitt` vanishes identically. -/
@[simp, grind =] theorem artinSchreierWitt_zmod_eq_zero : artinSchreierWitt p n (ZMod p) = 0 := by
  ext x i
  rw [artinSchreierWitt_apply, frobeniusEnd_zmod_eq_id, RingHom.id_apply, sub_self,
    AddMonoidHom.zero_apply]

/-- Every image of `TruncatedWittVector.primeWittHom p n R` is fixed by `frobeniusEnd`. -/
@[simp, grind =] theorem frobeniusEnd_primeWittHom (c : ZMod (p ^ n)) :
    frobeniusEnd (primeWittHom p n R c) = primeWittHom p n R c := by
  have h := map_artinSchreierWitt (ZMod.castHom dvd_rfl R) (zmodEquivTrunc p n c)
  rw [artinSchreierWitt_zmod_eq_zero, AddMonoidHom.zero_apply, map_zero, eq_comm,
    artinSchreierWitt_apply, sub_eq_zero] at h
  exact h

/-- The image of `TruncatedWittVector.primeWittHom p n R` lies in
`(TruncatedWittVector.artinSchreierWitt p n R).ker`. -/
theorem primeWittHom_mem_ker_artinSchreierWitt (c : ZMod (p ^ n)) :
    primeWittHom p n R c ∈ (artinSchreierWitt p n R).ker := by
  rw [ker_artinSchreierWitt, Subring.mem_toAddSubgroup, mem_frobeniusFixedSubring_iff]
  exact frobeniusEnd_primeWittHom c

/-- Whenever every Frobenius-fixed element `r ^ p = r` in `R` lies in the prime subring
`Set.range (ZMod.castHom dvd_rfl R)`, the range of `TruncatedWittVector.primeWittHom p n R` equals
`TruncatedWittVector.frobeniusFixedSubring p n R`. -/
theorem range_primeWittHom_eq_frobeniusFixedSubring_of_forall_pow_eq
    (hfix : ∀ r : R, r ^ p = r → r ∈ Set.range (ZMod.castHom dvd_rfl R)) :
    (primeWittHom p n R).range = frobeniusFixedSubring p n R := by
  ext x
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ mem_frobeniusFixedSubring_iff.mpr (frobeniusEnd_primeWittHom c),
    fun hx ↦ ?_⟩
  rw [mem_frobeniusFixedSubring_iff] at hx
  have hcoord : ∀ i : Fin n, ∃ a : ZMod p, ZMod.castHom dvd_rfl R a = x.coeff i := fun i ↦
    hfix (x.coeff i) (by simpa only [coeff_frobeniusEnd] using congrArg (coeff i) hx)
  let w : TruncatedWittVector p n (ZMod p) := mk p fun i ↦ (hcoord i).choose
  refine ⟨(zmodEquivTrunc p n).symm w, ?_⟩
  have hw : (zmodEquivTrunc p n).toRingHom ((zmodEquivTrunc p n).symm w) = w :=
    RingEquiv.apply_symm_apply (zmodEquivTrunc p n) w
  rw [primeWittHom_def, RingHom.comp_apply, hw]
  ext i; rw [map_coeff, coeff_mk]; exact (hcoord i).choose_spec

/-- Under `∀ r : R, r ^ p = r → r ∈ Set.range (ZMod.castHom dvd_rfl R)`, the additive kernel of
`TruncatedWittVector.artinSchreierWitt p n R` equals
`(TruncatedWittVector.primeWittHom p n R).toAddMonoidHom.range`. -/
theorem ker_artinSchreierWitt_eq_range_primeWittHom_of_forall_pow_eq
    (hfix : ∀ r : R, r ^ p = r → r ∈ Set.range (ZMod.castHom dvd_rfl R)) :
    (artinSchreierWitt p n R).ker = (primeWittHom p n R).toAddMonoidHom.range := by
  rw [ker_artinSchreierWitt,
    ← range_primeWittHom_eq_frobeniusFixedSubring_of_forall_pow_eq hfix]; rfl
section Domain
variable [IsDomain R]

/-- Over an integral domain `R` of characteristic `p`,
`(TruncatedWittVector.primeWittHom p n R).range` equals
`TruncatedWittVector.frobeniusFixedSubring p n R`. -/
theorem range_primeWittHom_eq_frobeniusFixedSubring :
    (primeWittHom p n R).range = frobeniusFixedSubring p n R :=
  range_primeWittHom_eq_frobeniusFixedSubring_of_forall_pow_eq fun r hr ↦
    (WittVector.pow_char_eq_self_iff_mem_range_zmodCast r).mp hr

/-- Over an integral domain `R` of characteristic `p`,
`(TruncatedWittVector.artinSchreierWitt p n R).ker` equals
`(TruncatedWittVector.primeWittHom p n R).toAddMonoidHom.range`. -/
theorem ker_artinSchreierWitt_eq_range_primeWittHom :
    (artinSchreierWitt p n R).ker = (primeWittHom p n R).toAddMonoidHom.range :=
  ker_artinSchreierWitt_eq_range_primeWittHom_of_forall_pow_eq fun r hr ↦
    (WittVector.pow_char_eq_self_iff_mem_range_zmodCast r).mp hr

variable (p n R) in
/-- Canonical ring isomorphism `ZMod (p ^ n) ≃+* TruncatedWittVector.frobeniusFixedSubring p n R`
over any integral domain `R` of characteristic `p`. -/
noncomputable def zmodPowEquivFrobeniusFixedSubring :
    ZMod (p ^ n) ≃+* frobeniusFixedSubring p n R :=
  RingEquiv.ofBijective
    ((primeWittHom p n R).codRestrict (frobeniusFixedSubring p n R) fun c ↦
      mem_frobeniusFixedSubring_iff.mpr (frobeniusEnd_primeWittHom c))
    ⟨fun a b hab ↦ primeWittHom_injective p n R (congrArg Subtype.val hab), fun y ↦ by
      have hy : (y : TruncatedWittVector p n R) ∈ (primeWittHom p n R).range := by
        rw [range_primeWittHom_eq_frobeniusFixedSubring]; exact y.property
      obtain ⟨c, hc⟩ := hy; exact ⟨c, Subtype.ext hc⟩⟩

/-- Underlying ring homomorphism of `TruncatedWittVector.zmodPowEquivFrobeniusFixedSubring`. -/
theorem zmodPowEquivFrobeniusFixedSubring_def :
    (zmodPowEquivFrobeniusFixedSubring p n R).toRingHom =
      (primeWittHom p n R).codRestrict (frobeniusFixedSubring p n R) fun c ↦
        mem_frobeniusFixedSubring_iff.mpr (frobeniusEnd_primeWittHom c) := rfl

@[simp, grind =] theorem coe_zmodPowEquivFrobeniusFixedSubring_apply (c : ZMod (p ^ n)) :
    ((zmodPowEquivFrobeniusFixedSubring p n R c : frobeniusFixedSubring p n R) :
      TruncatedWittVector p n R) = primeWittHom p n R c := rfl

@[simp, grind =] theorem zmodPowEquivFrobeniusFixedSubring_symm_primeWittHom (c : ZMod (p ^ n)) :
    (zmodPowEquivFrobeniusFixedSubring p n R).symm
      ⟨primeWittHom p n R c, frobeniusEnd_primeWittHom c⟩ = c := by
  apply (zmodPowEquivFrobeniusFixedSubring p n R).injective
  ext1; rw [RingEquiv.apply_symm_apply, coe_zmodPowEquivFrobeniusFixedSubring_apply]
end Domain

variable (p n) in
/-- **Disconnected counterexample on `W_n(ZMod p × ZMod p)`** (`n ≠ 0`): the truncated Teichmüller
idempotent `teichmuller (1, 0)` lies in `ker(artinSchreierWitt)` yet outside
`Set.range(primeWittHom)`. -/
theorem teichmuller_prod_zmod_mem_ker_and_notMem_range_primeWittHom [NeZero n] :
    let _ : CharP (ZMod p × ZMod p) p := Prod.charP (ZMod p) (ZMod p) p
    teichmuller (p := p) (n := n) ((1, 0) : ZMod p × ZMod p) ∈
        (artinSchreierWitt p n (ZMod p × ZMod p)).ker ∧
      teichmuller (p := p) (n := n) ((1, 0) : ZMod p × ZMod p) ∉
        Set.range (primeWittHom p n (ZMod p × ZMod p)) := by
  let _ : CharP (ZMod p × ZMod p) p := Prod.charP (ZMod p) (ZMod p) p
  refine ⟨?_, ?_⟩
  · rw [ker_artinSchreierWitt, Subring.mem_toAddSubgroup, mem_frobeniusFixedSubring_iff]
    refine ext fun i ↦ ?_
    rw [coeff_frobeniusEnd]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · rw [show i = 0 from Fin.ext hi0, coeff_teichmuller_zero]
      exact Prod.ext (one_pow p) (zero_pow (Fact.out : p.Prime).ne_zero)
    · rw [coeff_teichmuller_of_ne_zero _ hi0, zero_pow (Fact.out : p.Prime).ne_zero]
  · rintro ⟨c, hc⟩
    have h0 := congrArg (coeff 0) hc
    rw [primeWittHom_def, RingHom.comp_apply, map_coeff, coeff_teichmuller_zero] at h0
    exact WittVector.zmodCast_prod_ne_one_zero _ h0
end Rigidity
end TruncatedWittVector
/-! ### 4. Surjectivity TFAE, Exact Sequences, and Cokernel Structure (`thm:witt-asw-exact`) -/

namespace WittVector
section Approx
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
local notation "𝕎" => WittVector p

private noncomputable def aswApprox (z : 𝕎 R)
    (hsurj : Function.Surjective (ExpChar.artinSchreierHom R p)) : ℕ → 𝕎 R
  | 0 => 0
  | k + 1 =>
    let s := aswApprox z hsurj k
    s + verschiebung^[k] (teichmuller p (hsurj ((z - artinSchreierWitt p R s).coeff k)).choose)

private theorem aswApprox_coeff_eq (z : 𝕎 R)
    (hsurj : Function.Surjective (ExpChar.artinSchreierHom R p)) {i k m : ℕ}
    (hi : i < k) (hkm : k ≤ m) :
    (aswApprox z hsurj m).coeff i = (aswApprox z hsurj k).coeff i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ihm =>
    exact (add_iterate_verschiebung_coeff_of_lt _ _ (lt_of_lt_of_le hi hkm)).trans ihm

private theorem aswApprox_truncate_eq (z : 𝕎 R)
    (hsurj : Function.Surjective (ExpChar.artinSchreierHom R p)) (k : ℕ) :
    truncate k (artinSchreierWitt p R (aswApprox z hsurj k)) = truncate k z := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    set s := aswApprox z hsurj k
    set ck : R := (hsurj ((z - artinSchreierWitt p R s).coeff k)).choose
    have hck : ck ^ p - ck = (z - artinSchreierWitt p R s).coeff k :=
      (hsurj ((z - artinSchreierWitt p R s).coeff k)).choose_spec
    have hstep : artinSchreierWitt p R (aswApprox z hsurj (k + 1)) =
        artinSchreierWitt p R s + verschiebung^[k] (artinSchreierWitt p R (teichmuller p ck)) := by
      change artinSchreierWitt p R (s + verschiebung^[k] (teichmuller p ck)) = _
      rw [map_add,
        Function.Commute.iterate_right (artinSchreierWitt_verschiebung (p := p) (R := R)) k]
    have hker : z - artinSchreierWitt p R s ∈ RingHom.ker (truncate k) := by
      rw [RingHom.mem_ker, map_sub, ih, sub_self]
    have hz_eq : z = artinSchreierWitt p R s +
        verschiebung^[k] ((z - artinSchreierWitt p R s).shift k) := by
      rw [← eq_iterate_verschiebung ((mem_ker_truncate k _).mp hker), add_sub_cancel]
    refine TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ ?_
    rw [coeff_truncate, coeff_truncate, hstep]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · rw [add_iterate_verschiebung_coeff_of_lt _ _ hik]
      simpa only [coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨i, hik⟩) ih
    · rw [add_iterate_verschiebung_coeff_self, coeff_zero_artinSchreierWitt,
        teichmuller_coeff_zero, hck]
      conv_rhs => rw [hz_eq]
      rw [add_iterate_verschiebung_coeff_self, shift_coeff, add_zero]
end Approx
section SurjectivityAndExact
variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]
local notation "𝕎" => WittVector p

/-- **Four-way Artin–Schreier–Witt surjectivity equivalence**: over any commutative ring `R` of
prime characteristic `p`, the following four conditions are equivalent:
1. `ExpChar.artinSchreierHom R p` (`r ↦ r ^ p - r`) is surjective;
2. `TruncatedWittVector.artinSchreierWitt p n R` is surjective for every `n : ℕ`;
3. `TruncatedWittVector.artinSchreierWitt p n R` is surjective for some `n ≥ 1`;
4. `WittVector.artinSchreierWitt p R` is surjective. -/
theorem artinSchreierWitt_surjective_tfae :
    [Function.Surjective (ExpChar.artinSchreierHom R p),
     ∀ n : ℕ, Function.Surjective (TruncatedWittVector.artinSchreierWitt p n R),
     ∃ n : ℕ, 1 ≤ n ∧ Function.Surjective (TruncatedWittVector.artinSchreierWitt p n R),
     Function.Surjective (artinSchreierWitt p R)].TFAE := by
  have h14 : Function.Surjective (ExpChar.artinSchreierHom R p) →
      Function.Surjective (artinSchreierWitt p R) := fun hsurj z ↦ by
    let x : 𝕎 R := mk p fun k ↦ (aswApprox z hsurj (k + 1)).coeff k
    refine ⟨x, ext fun k ↦ ?_⟩
    have htr : truncate (k + 1) x = truncate (k + 1) (aswApprox z hsurj (k + 1)) :=
      TruncatedWittVector.ext fun ⟨i, hi⟩ ↦ by
        rw [coeff_truncate, coeff_mk, coeff_truncate]
        exact (aswApprox_coeff_eq z hsurj (Nat.lt_succ_self i) hi).symm
    have hwp : truncate (k + 1) (artinSchreierWitt p R x) = truncate (k + 1) z := by
      rw [← TruncatedWittVector.artinSchreierWitt_wittVector_truncate, htr,
        TruncatedWittVector.artinSchreierWitt_wittVector_truncate, aswApprox_truncate_eq]
    simpa only [coeff_truncate, Fin.val_last] using
      congrArg (TruncatedWittVector.coeff (Fin.last k)) hwp
  have h42 : Function.Surjective (artinSchreierWitt p R) →
      ∀ n : ℕ, Function.Surjective (TruncatedWittVector.artinSchreierWitt p n R) :=
    fun hsurj n y ↦ by
      obtain ⟨z, rfl⟩ := truncate_surjective p n R y
      obtain ⟨x, hx⟩ := hsurj z
      exact ⟨truncate n x, by rw [TruncatedWittVector.artinSchreierWitt_wittVector_truncate, hx]⟩
  have h23 : (∀ n : ℕ, Function.Surjective (TruncatedWittVector.artinSchreierWitt p n R)) →
      ∃ n : ℕ, 1 ≤ n ∧ Function.Surjective (TruncatedWittVector.artinSchreierWitt p n R) :=
    fun hall ↦ ⟨1, le_rfl, hall 1⟩
  have h31 : (∃ n : ℕ, 1 ≤ n ∧ Function.Surjective (TruncatedWittVector.artinSchreierWitt p n R)) →
      Function.Surjective (ExpChar.artinSchreierHom R p) := by
    rintro ⟨n, hn, hsurj⟩ a
    have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
    obtain ⟨x, hx⟩ := hsurj (TruncatedWittVector.teichmuller a)
    refine ⟨x.coeff 0, ?_⟩
    have h0 := congrArg (TruncatedWittVector.coeff 0) hx
    rwa [TruncatedWittVector.coeff_zero_artinSchreierWitt,
      TruncatedWittVector.coeff_teichmuller_zero] at h0
  tfae_have 1 → 4 := h14
  tfae_have 4 → 2 := h42
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- `WittVector.artinSchreierWitt p R` is surjective if and only if the scalar Artin–Schreier map
`ExpChar.artinSchreierHom R p` is surjective. -/
theorem artinSchreierWitt_surjective_iff :
    Function.Surjective (artinSchreierWitt p R) ↔
      Function.Surjective (ExpChar.artinSchreierHom R p) :=
  (artinSchreierWitt_surjective_tfae p R).out 4 1

/-- Exactness at the middle term `W(K)` of the Artin–Schreier–Witt sequence
`0 → ℤ_[p] →[padicIntHom] W(K) →[artinSchreierWitt] W(K) → 0` over any integral domain `K` of
characteristic `p` (in particular any field `K` of characteristic `p`). -/
theorem exact_padicIntHom_artinSchreierWitt (K : Type*) [CommRing K] [IsDomain K] [CharP K p] :
    Function.Exact (TauCeti.WittVector.padicIntHom p K).toAddMonoidHom
      (artinSchreierWitt p K) := fun _ ↦ by
  rw [← AddMonoidHom.mem_ker, ker_artinSchreierWitt_eq_range_padicIntHom]
  exact AddMonoidHom.mem_range

/-- Over an Artin–Schreier-closed field `K` of characteristic `p` (including every separably closed
or algebraically closed field of characteristic `p`), `WittVector.artinSchreierWitt p K` is
surjective. -/
theorem artinSchreierWitt_surjective_of_isArtinSchreierClosed (K : Type*) [Field K] [CharP K p]
    (hK : Field.IsArtinSchreierClosed K) :
    Function.Surjective (artinSchreierWitt p K) :=
  (artinSchreierWitt_surjective_iff p K).mpr
    ((Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom K p).mp hK)

/-- Over the finite prime field `ZMod p`, `WittVector.ArtinSchreierWittCoker p (ZMod p)` is
canonically isomorphic as an additive group to `ℤ_[p]`. -/
noncomputable def artinSchreierWittCokerZModAddEquiv :
    ArtinSchreierWittCoker p (ZMod p) ≃+ ℤ_[p] :=
  let toHom : ArtinSchreierWittCoker p (ZMod p) →+ ℤ_[p] :=
    QuotientAddGroup.lift (artinSchreierWitt p (ZMod p)).range
      (toPadicInt p).toAddMonoidHom
      (by rintro _ ⟨x, rfl⟩; rw [artinSchreierWitt_zmod_eq_zero, AddMonoidHom.zero_apply];
          exact zero_mem _)
  let invHom : ℤ_[p] →+ ArtinSchreierWittCoker p (ZMod p) :=
    (artinSchreierWittCokerMk p (ZMod p)).comp (fromPadicInt p).toAddMonoidHom
  { toHom with
    invFun := invHom
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := artinSchreierWittCokerMk_surjective p (ZMod p) q
      change artinSchreierWittCokerMk p (ZMod p) (fromPadicInt p (toPadicInt p x)) = _
      exact congrArg (artinSchreierWittCokerMk p (ZMod p)) (fromPadicInt_comp_toPadicInt_ext p x)
    right_inv := fun c ↦ toPadicInt_comp_fromPadicInt_ext p c }

@[simp, grind =] theorem artinSchreierWittCokerZModAddEquiv_mk (x : 𝕎 (ZMod p)) :
    artinSchreierWittCokerZModAddEquiv p (artinSchreierWittCokerMk p (ZMod p) x) =
      toPadicInt p x := rfl

@[simp, grind =] theorem artinSchreierWittCokerZModAddEquiv_symm_apply (c : ℤ_[p]) :
    (artinSchreierWittCokerZModAddEquiv p).symm c =
      artinSchreierWittCokerMk p (ZMod p) (fromPadicInt p c) := rfl

/-- Over `ZMod p`, `WittVector.ArtinSchreierWittCoker p (ZMod p)` is `Nontrivial`. -/
theorem nontrivial_artinSchreierWittCoker_zmod :
    Nontrivial (ArtinSchreierWittCoker p (ZMod p)) :=
  (artinSchreierWittCokerZModAddEquiv p).symm.injective.nontrivial

/-- Over an Artin–Schreier-closed field `K` of characteristic `p`,
`WittVector.ArtinSchreierWittCoker p K` is trivial (`Subsingleton`). -/
theorem subsingleton_artinSchreierWittCoker_of_isArtinSchreierClosed
    (K : Type*) [Field K] [CharP K p] (hK : Field.IsArtinSchreierClosed K) :
    Subsingleton (ArtinSchreierWittCoker p K) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  have hzero : ∀ q : ArtinSchreierWittCoker p K, q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := artinSchreierWittCokerMk_surjective p K q
    rw [artinSchreierWittCokerMk_eq_zero_iff]
    exact artinSchreierWitt_surjective_of_isArtinSchreierClosed p K hK x
  rw [hzero q₁, hzero q₂]

/-- Over `AlgebraicClosure (ZMod p)`,
`WittVector.ArtinSchreierWittCoker p (AlgebraicClosure (ZMod p))` is trivial. -/
theorem subsingleton_artinSchreierWittCoker_algebraicClosure_zmod :
    Subsingleton (ArtinSchreierWittCoker p (AlgebraicClosure (ZMod p))) :=
  subsingleton_artinSchreierWittCoker_of_isArtinSchreierClosed p (AlgebraicClosure (ZMod p))
    (Field.isArtinSchreierClosed_algebraicClosure (ZMod p))
end SurjectivityAndExact
end WittVector

namespace TruncatedWittVector
section SurjectivityExactAndCokernels
variable (p n : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]

/-- For `n ≠ 0`, `TruncatedWittVector.artinSchreierWitt p n R` is surjective if and only if the
scalar Artin–Schreier map `ExpChar.artinSchreierHom R p` is surjective. -/
theorem artinSchreierWitt_surjective_iff [NeZero n] :
    Function.Surjective (artinSchreierWitt p n R) ↔
      Function.Surjective (ExpChar.artinSchreierHom R p) := by
  have h20 : (∃ m : ℕ, 1 ≤ m ∧ Function.Surjective (artinSchreierWitt p m R)) ↔
      Function.Surjective (ExpChar.artinSchreierHom R p) :=
    (WittVector.artinSchreierWitt_surjective_tfae p R).out 3 1
  have h01 : Function.Surjective (ExpChar.artinSchreierHom R p) ↔
      ∀ m : ℕ, Function.Surjective (artinSchreierWitt p m R) :=
    (WittVector.artinSchreierWitt_surjective_tfae p R).out 1 2
  exact ⟨fun hsurj ↦ h20.mp ⟨n, NeZero.one_le, hsurj⟩, fun hsurj ↦ h01.mp hsurj n⟩

/-- Sharpness of `[NeZero n]` in `TruncatedWittVector.artinSchreierWitt_surjective_iff`: at
length `0`, `artinSchreierWitt p 0 (ZMod p)` is vacuously surjective while the scalar
Artin–Schreier map on `ZMod p` is not surjective. -/
theorem artinSchreierWitt_zero_surjective_zmod_and_not_surjective_base :
    Function.Surjective (artinSchreierWitt p 0 (ZMod p)) ∧
      ¬ Function.Surjective (ExpChar.artinSchreierHom (ZMod p) p) := by
  refine ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := h 1
  rw [ExpChar.artinSchreierHom_apply, ZMod.pow_card, sub_self] at hr
  exact zero_ne_one hr

/-- Exactness at the middle term `W_n(K)` of the truncated Artin–Schreier–Witt sequence
`0 → ZMod (p ^ n) →[primeWittHom] W_n(K) →[artinSchreierWitt] W_n(K) → 0` over any integral domain
`K` of characteristic `p`. -/
theorem exact_primeWittHom_artinSchreierWitt (K : Type*) [CommRing K] [IsDomain K] [CharP K p] :
    Function.Exact (primeWittHom p n K).toAddMonoidHom (artinSchreierWitt p n K) := fun _ ↦ by
  rw [← AddMonoidHom.mem_ker, ker_artinSchreierWitt_eq_range_primeWittHom]
  exact AddMonoidHom.mem_range

/-- Over an Artin–Schreier-closed field `K` of characteristic `p`,
`TruncatedWittVector.artinSchreierWitt p n K` is surjective for every `n : ℕ`. -/
theorem artinSchreierWitt_surjective_of_isArtinSchreierClosed (K : Type*) [Field K] [CharP K p]
    (hK : Field.IsArtinSchreierClosed K) :
    Function.Surjective (artinSchreierWitt p n K) := by
  have h01 : Function.Surjective (ExpChar.artinSchreierHom K p) ↔
      ∀ m : ℕ, Function.Surjective (artinSchreierWitt p m K) :=
    (WittVector.artinSchreierWitt_surjective_tfae p K).out 1 2
  exact h01.mp ((Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom K p).mp hK) n

/-- **Length-`1` Artin–Schreier–Witt cokernel comparison**: for every field `K` of characteristic
`p`, `oneEquiv p K` induces a canonical `(ZMod p)`-linear isomorphism
`ArtinSchreierWittCoker p 1 K ≃ₗ[ZMod p] Field.ArtinSchreierCoker K p`. -/
noncomputable def artinSchreierWittCokerOneLinearEquiv (K : Type*) [Field K] [CharP K p] :
    ArtinSchreierWittCoker p 1 K ≃ₗ[ZMod p] Field.ArtinSchreierCoker K p :=
  let toHom : ArtinSchreierWittCoker p 1 K →+ Field.ArtinSchreierCoker K p :=
    QuotientAddGroup.lift (artinSchreierWitt p 1 K).range
      ((Field.artinSchreierCokerMk K p).comp (oneEquiv p K).toAddMonoidHom)
      (by
        rintro _ ⟨x, rfl⟩
        change Field.artinSchreierCokerMk K p (oneEquiv p K (artinSchreierWitt p 1 K x)) = 0
        rw [oneEquiv_artinSchreierWitt, Field.artinSchreierCokerMk_artinSchreierHom])
  let invHom : Field.ArtinSchreierCoker K p →+ ArtinSchreierWittCoker p 1 K :=
    QuotientAddGroup.lift (ExpChar.artinSchreierHom K p).range
      ((artinSchreierWittCokerMk p 1 K).comp (oneEquiv p K).symm.toAddMonoidHom)
      (by
        rintro _ ⟨r, rfl⟩
        change artinSchreierWittCokerMk p 1 K
          ((oneEquiv p K).symm (ExpChar.artinSchreierHom K p r)) = 0
        rw [artinSchreierWittCokerMk_eq_zero_iff]
        exact ⟨(oneEquiv p K).symm r, (oneEquiv p K).injective <| by
          rw [← artinSchreierWitt_apply, oneEquiv_artinSchreierWitt,
            RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]⟩)
  { toHom.toZModLinearMap p with
    invFun := invHom
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := artinSchreierWittCokerMk_surjective p 1 K q
      change artinSchreierWittCokerMk p 1 K ((oneEquiv p K).symm (oneEquiv p K x)) = _
      rw [RingEquiv.symm_apply_apply]
    right_inv := fun q ↦ by
      obtain ⟨r, rfl⟩ := Field.artinSchreierCokerMk_surjective K p q
      change Field.artinSchreierCokerMk K p (oneEquiv p K ((oneEquiv p K).symm r)) = _
      rw [RingEquiv.apply_symm_apply] }

@[simp, grind =] theorem artinSchreierWittCokerOneLinearEquiv_mk {K : Type*} [Field K] [CharP K p]
    (x : TruncatedWittVector p 1 K) :
    artinSchreierWittCokerOneLinearEquiv p K (artinSchreierWittCokerMk p 1 K x) =
      Field.artinSchreierCokerMk K p (x.coeff 0) :=
  congrArg (Field.artinSchreierCokerMk K p) (oneEquiv_apply x)

@[simp, grind =] theorem artinSchreierWittCokerOneLinearEquiv_symm_mk {K : Type*} [Field K]
    [CharP K p] (r : K) :
    (artinSchreierWittCokerOneLinearEquiv p K).symm (Field.artinSchreierCokerMk K p r) =
      artinSchreierWittCokerMk p 1 K ((oneEquiv p K).symm r) := rfl

/-- Over the finite prime field `ZMod p`, `ArtinSchreierWittCoker p n (ZMod p)` is canonically
isomorphic as a `(ZMod (p ^ n))`-module to `ZMod (p ^ n)`. -/
noncomputable def artinSchreierWittCokerZModLinearEquiv :
    ArtinSchreierWittCoker p n (ZMod p) ≃ₗ[ZMod (p ^ n)] ZMod (p ^ n) :=
  let toHom : ArtinSchreierWittCoker p n (ZMod p) →+ ZMod (p ^ n) :=
    QuotientAddGroup.lift (artinSchreierWitt p n (ZMod p)).range
      (zmodEquivTrunc p n).symm.toAddMonoidHom
      (by rintro _ ⟨x, rfl⟩; rw [artinSchreierWitt_zmod_eq_zero, AddMonoidHom.zero_apply];
          exact zero_mem _)
  let invHom : ZMod (p ^ n) →+ ArtinSchreierWittCoker p n (ZMod p) :=
    (artinSchreierWittCokerMk p n (ZMod p)).comp (zmodEquivTrunc p n).toAddMonoidHom
  { toHom.toZModLinearMap (p ^ n) with
    invFun := invHom
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := artinSchreierWittCokerMk_surjective p n (ZMod p) q
      change artinSchreierWittCokerMk p n (ZMod p)
        (zmodEquivTrunc p n ((zmodEquivTrunc p n).symm x)) = _
      rw [RingEquiv.apply_symm_apply]
    right_inv := fun c ↦ by
      change (zmodEquivTrunc p n).symm (zmodEquivTrunc p n c) = c
      rw [RingEquiv.symm_apply_apply] }

@[simp, grind =] theorem artinSchreierWittCokerZModLinearEquiv_mk
    (x : TruncatedWittVector p n (ZMod p)) :
    artinSchreierWittCokerZModLinearEquiv p n (artinSchreierWittCokerMk p n (ZMod p) x) =
      (zmodEquivTrunc p n).symm x := rfl

@[simp, grind =] theorem artinSchreierWittCokerZModLinearEquiv_symm_apply (c : ZMod (p ^ n)) :
    (artinSchreierWittCokerZModLinearEquiv p n).symm c =
      artinSchreierWittCokerMk p n (ZMod p) (zmodEquivTrunc p n c) := rfl

/-- Over `ZMod p`, `ArtinSchreierWittCoker p n (ZMod p)` has cardinality `p ^ n`. -/
@[simp, grind =] theorem natCard_artinSchreierWittCoker_zmod :
    Nat.card (ArtinSchreierWittCoker p n (ZMod p)) = p ^ n := by
  rw [Nat.card_congr (artinSchreierWittCokerZModLinearEquiv p n).toEquiv, Nat.card_zmod]

/-- For `n ≠ 0`, `TruncatedWittVector.ArtinSchreierWittCoker p n (ZMod p)` is `Nontrivial`. -/
theorem nontrivial_artinSchreierWittCoker_zmod [NeZero n] :
    Nontrivial (ArtinSchreierWittCoker p n (ZMod p)) := by
  have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne n)⟩
  exact (artinSchreierWittCokerZModLinearEquiv p n).symm.injective.nontrivial

/-- Over an Artin–Schreier-closed field `K` of characteristic `p`,
`ArtinSchreierWittCoker p n K` is trivial (`Subsingleton`) for every `n : ℕ`. -/
theorem subsingleton_artinSchreierWittCoker_of_isArtinSchreierClosed
    (K : Type*) [Field K] [CharP K p] (hK : Field.IsArtinSchreierClosed K) :
    Subsingleton (ArtinSchreierWittCoker p n K) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  have hzero : ∀ q : ArtinSchreierWittCoker p n K, q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := artinSchreierWittCokerMk_surjective p n K q
    rw [artinSchreierWittCokerMk_eq_zero_iff]
    exact artinSchreierWitt_surjective_of_isArtinSchreierClosed p n K hK x
  rw [hzero q₁, hzero q₂]

/-- Over `AlgebraicClosure (ZMod p)`, `ArtinSchreierWittCoker p n (AlgebraicClosure (ZMod p))` is
trivial for every `n : ℕ`. -/
theorem subsingleton_artinSchreierWittCoker_algebraicClosure_zmod :
    Subsingleton (ArtinSchreierWittCoker p n (AlgebraicClosure (ZMod p))) :=
  subsingleton_artinSchreierWittCoker_of_isArtinSchreierClosed p n (AlgebraicClosure (ZMod p))
    (Field.isArtinSchreierClosed_algebraicClosure (ZMod p))
end SurjectivityExactAndCokernels
end TruncatedWittVector
