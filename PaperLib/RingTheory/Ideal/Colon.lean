module

public import PaperLib.LinearAlgebra.Submodule.Saturation
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.RingTheory.Localization.Defs

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Localization.Ideal

/-!
# Colon Ideals, Residuated Quantales, and Ideal Saturation

For left ideals of an associative semiring `R`, multiplication distributes over arbitrary suprema
(`Ideal.mul_sSup`, `Ideal.sSup_mul`), equipping `Ideal R` with a canonical `IsQuantale` structure
(`Ideal.instIsQuantale`). Over a commutative semiring `R`, the set-indexed submodule colon
`I.colon (J : Set R)` specializes to the residuated ideal quotient `(I : J)`, satisfying the
universal adjunction `K ≤ I.colon (J : Set R) ↔ K * J ≤ I` (`Ideal.le_colon_set_iff`) and the
associated residuated commutative quantale laws: contravariant conversion of binary, indexed, and
set suprema into infima, iterated-division adjunction `I.colon (J * K) = (I.colon J).colon K`,
triple-colon involutivity, coprime absorption, radical invariance on the divisor, and compatibility
with ring equivalences.

Iterating colon division along powers of a divisor ideal `J` defines the ideal saturation
`I.idealSaturation J = ⨆ n : ℕ, I.colon (J ^ n)` (`(I : J^∞)`) and its principal specialization
`I.elemSaturation a = I.idealSaturation (span {a})` (`(I : a^∞)`). Principal saturation coincides
with the multiplicative-powers submodule saturation `I.saturationBy (Submonoid.powers a)` from
`PaperLib.LinearAlgebra.Submodule.Saturation` (`Ideal.elemSaturation_eq_saturationBy`) and is
unconditionally idempotent. Whenever `J` is finitely generated, `I.idealSaturation J` is closed
under colon division by `J`, idempotent, equal to `⊤` precisely when `J ≤ I.radical`, and commutes
with localization along `algebraMap R S` (`Ideal.map_algebraMap_colon_of_fg`,
`Ideal.map_algebraMap_idealSaturation_of_fg`). Over a Noetherian commutative semiring, the
ascending colon-power filtration stabilizes at a uniform exponent
(`Ideal.exists_colon_pow_eq_idealSaturation`). Explicit arithmetic witnesses on `ℤ` verify the
strict chain `(12) < ((12) : (2)) = (6) < ((12) : (2)^∞) = (3) < ⊤`.

## Main declarations

* `Ideal.mul_sSup`, `Ideal.sSup_mul`, `Ideal.instIsQuantale`: quantale structure on `Ideal R` over
  any semiring `R`.
* `Ideal.mem_colon_set_iff`, `Ideal.le_colon_set_iff`, `Ideal.colon_set_mul_le`,
  `Ideal.mul_colon_set_le`, `Ideal.le_mul_colon_set`, `Ideal.leftMulResiduation_eq_colon_set`,
  `Ideal.rightMulResiduation_eq_colon_set`, `Ideal.colon_set_self`, `Ideal.colon_set_top`,
  `Ideal.colon_set_mono_left`, `Ideal.colon_set_anti_right`, `Ideal.colon_set_sup`,
  `Ideal.colon_set_iSup`, `Ideal.colon_set_sSup`, `Ideal.colon_set_mul`, `Ideal.colon_set_comm`,
  `Ideal.le_colon_set_colon_set`, `Ideal.colon_set_colon_set_colon_set`,
  `Ideal.colon_set_eq_left_of_isCoprime`, `Ideal.colon_set_eq_left_of_sup_eq_top`,
  `Ideal.map_ringEquiv_colon_set`, `Ideal.radical_colon_set_le`,
  `Ideal.radical_colon_set_radical`: residuated commutative quantale and colon-ideal calculus.
* `Ideal.idealSaturation`, `Ideal.elemSaturation`, `Ideal.monotone_colon_pow`,
  `Ideal.mem_idealSaturation_iff`, `Ideal.coe_idealSaturation`, `Ideal.le_idealSaturation`,
  `Ideal.colon_le_idealSaturation`, `Ideal.colon_pow_le_idealSaturation`,
  `Ideal.idealSaturation_mono_left`, `Ideal.idealSaturation_anti_right`,
  `Ideal.idealSaturation_mono`, `Ideal.idealSaturation_top`, `Ideal.idealSaturation_bot`,
  `Ideal.top_idealSaturation`, `Ideal.idealSaturation_self`, `Ideal.inf_idealSaturation`,
  `Ideal.colon_pow_eq_self_of_colon_eq_self`, `Ideal.idealSaturation_eq_self_of_colon_eq_self`,
  `Ideal.colon_eq_self_iff_idealSaturation_eq_self`: ideal saturation `(I : J^∞)` and principal
  saturation `(I : a^∞)`.
* `Ideal.elemSaturation_eq_saturationBy`, `Ideal.mem_elemSaturation_iff`,
  `Ideal.isSaturatedBy_powers_elemSaturation`, `Ideal.elemSaturation_colon_singleton`,
  `Ideal.elemSaturation_colon_span_singleton`, `Ideal.elemSaturation_idem`: bridge to
  `Submodule.saturationBy (Submonoid.powers a)` and unconditional principal idempotence.
* `Ideal.idealSaturation_colon_of_fg`, `Ideal.idealSaturation_colon_pow_of_fg`,
  `Ideal.idealSaturation_idem_of_fg`, `Ideal.idealSaturation_eq_top_iff_le_radical_of_fg`,
  `Ideal.exists_colon_pow_eq_idealSaturation`: finite-generation closure, idempotence, radical
  support criterion, and Noetherian stabilization.
* `Ideal.map_algebraMap_colon_of_fg`, `Ideal.map_algebraMap_idealSaturation_of_fg`,
  `Ideal.map_ringEquiv_idealSaturation`: localization and ring-equivalence compatibility.
* `Ideal.colon_span_twelve_span_two_int`, `Ideal.idealSaturation_span_twelve_span_two_int`,
  `Ideal.elemSaturation_span_twelve_two_int`, `Ideal.idealSaturation_span_three_span_two_int`,
  `Ideal.strict_chain_colon_idealSaturation_int`: concrete arithmetic witnesses on `ℤ`.

## References

* Violeta Leoreanu-Fotea, Ece Yetkin Celikel, Tarik Arabaci, Unsal Tekir, *Quasi sdf-absorbing
  ideals in commutative rings*, arXiv:2605.05279 (2026) (source licensed under CC BY 4.0).
-/

namespace Ideal

@[expose] public section

/-! ### Quantale structure on ideals over an arbitrary semiring -/

section Quantale

variable {R : Type*} [Semiring R]

/-- Left multiplication of ideals over a semiring distributes over arbitrary set suprema. -/
theorem mul_sSup (I : Ideal R) (S : Set (Ideal R)) :
    I * sSup S = ⨆ J ∈ S, I * J := by
  rw [sSup_eq_iSup, mul_iSup]
  exact iSup_congr fun J ↦ mul_iSup I _

/-- Right multiplication of ideals over a semiring distributes over arbitrary set suprema. -/
theorem sSup_mul (S : Set (Ideal R)) (I : Ideal R) :
    sSup S * I = ⨆ J ∈ S, J * I := by
  rw [sSup_eq_iSup, iSup_mul]
  exact iSup_congr fun J ↦ iSup_mul _ I

/-- Over any semiring `R`, the complete lattice `Ideal R` of left ideals equipped with ideal
multiplication forms a quantale. -/
instance instIsQuantale : IsQuantale (Ideal R) where
  mul_sSup_distrib := mul_sSup
  sSup_mul_distrib := sSup_mul

end Quantale

/-! ### Residuated commutative quantale and colon-ideal calculus -/

section ColonCalculus

variable {R : Type*} [CommSemiring R]

/-- Elementwise membership criterion for the colon ideal `I.colon (J : Set R)` over a commutative
semiring: `r ∈ I.colon (J : Set R)` if and only if `r * j ∈ I` for every `j ∈ J`. -/
@[simp, grind =]
theorem mem_colon_set_iff {I J : Ideal R} {r : R} :
    r ∈ I.colon (J : Set R) ↔ ∀ j ∈ J, r * j ∈ I := by
  simp only [Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul]

/-- **Residuation adjunction for colon ideals.** Over a commutative semiring, `K` is contained in
`I.colon (J : Set R)` if and only if `K * J ≤ I`. -/
theorem le_colon_set_iff {I J K : Ideal R} :
    K ≤ I.colon (J : Set R) ↔ K * J ≤ I :=
  ⟨fun h ↦ mul_le.mpr fun _ hr s hs ↦ mem_colon_set_iff.mp (h hr) s hs,
    fun h _ hr ↦ mem_colon_set_iff.mpr fun _ hs ↦ h (mul_mem_mul hr hs)⟩

/-- Right counit of the colon-multiplication adjunction: `(I : J) * J ≤ I`. -/
theorem colon_set_mul_le (I J : Ideal R) :
    I.colon (J : Set R) * J ≤ I :=
  le_colon_set_iff.mp le_rfl

/-- Commuted counit of the colon-multiplication adjunction: `J * (I : J) ≤ I`. -/
theorem mul_colon_set_le (I J : Ideal R) :
    J * I.colon (J : Set R) ≤ I :=
  (Ideal.mul_comm J _).trans_le (colon_set_mul_le I J)

/-- Unit of the colon-multiplication adjunction: `I ≤ ((I * J) : J)`. -/
theorem le_mul_colon_set (I J : Ideal R) :
    I ≤ (I * J).colon (J : Set R) :=
  le_colon_set_iff.mpr le_rfl

/-- Over a commutative semiring, the left quantale residuation `Quantale.leftMulResiduation J I`
(`J ⇨ₗ I`) on `Ideal R` coincides with the colon ideal `I.colon (J : Set R)`. -/
theorem leftMulResiduation_eq_colon_set (J I : Ideal R) :
    Quantale.leftMulResiduation J I = I.colon (J : Set R) :=
  le_antisymm (sSup_le fun _ hK ↦ le_colon_set_iff.mpr hK)
    (Quantale.leftMulResiduation_le_iff_mul_le.mpr (colon_set_mul_le I J))

/-- Over a commutative semiring, the right quantale residuation `Quantale.rightMulResiduation J I`
(`J ⇨ᵣ I`) on `Ideal R` coincides with the colon ideal `I.colon (J : Set R)`. -/
theorem rightMulResiduation_eq_colon_set (J I : Ideal R) :
    Quantale.rightMulResiduation J I = I.colon (J : Set R) :=
  le_antisymm (sSup_le fun K hK ↦ le_colon_set_iff.mpr ((Ideal.mul_comm K J).trans_le hK))
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr (mul_colon_set_le I J))

/-- Dividing any ideal by itself yields the unit ideal `⊤`. -/
@[simp, grind =]
theorem colon_set_self (I : Ideal R) :
    I.colon (I : Set R) = ⊤ :=
  Submodule.colon_eq_top_iff_le.mpr le_rfl

/-- Dividing any ideal by the unit ideal `⊤` leaves the dividend ideal unchanged. -/
@[grind =]
theorem colon_set_top (I : Ideal R) :
    I.colon ((⊤ : Ideal R) : Set R) = I := by
  rw [Submodule.top_coe, Submodule.colon_univ]

/-- Colon ideal formation is monotone in the dividend ideal `I`. -/
theorem colon_set_mono_left {I₁ I₂ : Ideal R} (h : I₁ ≤ I₂) (J : Ideal R) :
    I₁.colon (J : Set R) ≤ I₂.colon (J : Set R) :=
  Submodule.colon_mono h Set.Subset.rfl

/-- Colon ideal formation is antitone in the divisor ideal `J`. -/
theorem colon_set_anti_right (I : Ideal R) {J₁ J₂ : Ideal R} (h : J₁ ≤ J₂) :
    I.colon (J₂ : Set R) ≤ I.colon (J₁ : Set R) :=
  Submodule.colon_mono le_rfl h

/-- Colon division converts a binary join of divisor ideals into the intersection of colon
ideals. -/
@[simp, grind =]
theorem colon_set_sup (I J₁ J₂ : Ideal R) :
    I.colon ((J₁ ⊔ J₂ : Ideal R) : Set R) =
      I.colon (J₁ : Set R) ⊓ I.colon (J₂ : Set R) := by
  refine le_antisymm
    (le_inf (colon_set_anti_right I le_sup_left) (colon_set_anti_right I le_sup_right)) ?_
  rw [le_colon_set_iff, mul_sup]
  exact sup_le ((mul_mono_left inf_le_left).trans (colon_set_mul_le I J₁))
    ((mul_mono_left inf_le_right).trans (colon_set_mul_le I J₂))

/-- Colon division converts an arbitrary indexed supremum of divisor ideals into the indexed
infimum of colon ideals. -/
@[simp, grind =]
theorem colon_set_iSup {ι : Sort*} (I : Ideal R) (J : ι → Ideal R) :
    I.colon ((⨆ i, J i : Ideal R) : Set R) = ⨅ i, I.colon (J i : Set R) := by
  refine le_antisymm (le_iInf fun i ↦ colon_set_anti_right I (le_iSup J i)) ?_
  rw [le_colon_set_iff, mul_iSup]
  exact iSup_le fun i ↦ (mul_mono_left (iInf_le _ i)).trans (colon_set_mul_le I (J i))

/-- Colon division converts an arbitrary set supremum of divisor ideals into the bounded infimum
of colon ideals. -/
@[simp, grind =]
theorem colon_set_sSup (I : Ideal R) (S : Set (Ideal R)) :
    I.colon ((sSup S : Ideal R) : Set R) = ⨅ J ∈ S, I.colon (J : Set R) := by
  rw [sSup_eq_iSup, colon_set_iSup]
  exact iInf_congr fun J ↦ colon_set_iSup I _

/-- **Iterated colon law.** Dividing `I` by an ideal product `J * K` equals dividing `I.colon J`
by `K`: `(I : (J * K)) = ((I : J) : K)`. -/
@[simp, grind =]
theorem colon_set_mul (I J K : Ideal R) :
    I.colon ((J * K : Ideal R) : Set R) = (I.colon (J : Set R)).colon (K : Set R) := by
  refine le_antisymm ?_ ?_
  · rw [le_colon_set_iff, le_colon_set_iff, Ideal.mul_assoc, Ideal.mul_comm K J]
    exact colon_set_mul_le I (J * K)
  · rw [le_colon_set_iff, Ideal.mul_comm J K, ← Ideal.mul_assoc]
    exact le_colon_set_iff.mp (colon_set_mul_le (I.colon (J : Set R)) K)

/-- Iterated colon division commutes in its right-hand divisors:
`((I : J) : K) = ((I : K) : J)`. -/
theorem colon_set_comm (I J K : Ideal R) :
    (I.colon (J : Set R)).colon (K : Set R) = (I.colon (K : Set R)).colon (J : Set R) := by
  rw [← colon_set_mul, Ideal.mul_comm J K, colon_set_mul]

/-- Galois-closure inflation for self-dual colon division into a fixed target ideal `I`:
`J ≤ (I : (I : J))`. -/
theorem le_colon_set_colon_set (I J : Ideal R) :
    J ≤ I.colon (I.colon (J : Set R) : Set R) :=
  le_colon_set_iff.mpr (mul_colon_set_le I J)

/-- Triple-colon involutivity: `(I : (I : (I : J))) = (I : J)`. -/
@[simp, grind =]
theorem colon_set_colon_set_colon_set (I J : Ideal R) :
    I.colon (I.colon (I.colon (J : Set R) : Set R) : Set R) = I.colon (J : Set R) :=
  le_antisymm (colon_set_anti_right I (le_colon_set_colon_set I J))
    (le_colon_set_colon_set I (I.colon (J : Set R)))

/-- If `I` and `J` are coprime ideals, then dividing `I` by `J` returns `I`. -/
theorem colon_set_eq_left_of_isCoprime {I J : Ideal R} (h : IsCoprime I J) :
    I.colon (J : Set R) = I := by
  refine le_antisymm ?_ le_colon
  calc
    I.colon (J : Set R) = I.colon (J : Set R) * ⊤ := (mul_top _).symm
    _ = I.colon (J : Set R) * (I ⊔ J) := by rw [h.sup_eq]
    _ = I.colon (J : Set R) * I ⊔ I.colon (J : Set R) * J := mul_sup _ _ _
    _ ≤ I := sup_le mul_le_right (colon_set_mul_le I J)

/-- If `I ⊔ J = ⊤`, then dividing `I` by `J` returns `I`. -/
theorem colon_set_eq_left_of_sup_eq_top {I J : Ideal R} (h : I ⊔ J = ⊤) :
    I.colon (J : Set R) = I :=
  colon_set_eq_left_of_isCoprime (isCoprime_iff_sup_eq.mpr h)

/-- Ring equivalences commute with colon ideal formation. -/
theorem map_ringEquiv_colon_set {S : Type*} [CommSemiring S] (e : R ≃+* S) (I J : Ideal R) :
    (I.colon (J : Set R)).map e.toRingHom =
      (I.map e.toRingHom).colon (J.map e.toRingHom : Set S) := by
  refine le_antisymm ?_ ?_
  · rw [le_colon_set_iff, ← Ideal.map_mul]
    exact map_mono (colon_set_mul_le I J)
  · intro b hb
    rw [mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨e.symm b, mem_colon_set_iff.mpr fun a ha ↦ ?_, e.apply_symm_apply b⟩
    have hmem : b * e a ∈ I.map e.toRingHom :=
      mem_colon_set_iff.mp hb (e a) (mem_map_of_mem e.toRingHom ha)
    obtain ⟨c, hc, hce⟩ := (mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem
    have hca : c = e.symm b * a :=
      e.injective (by simpa [map_mul, e.apply_symm_apply] using hce)
    exact hca ▸ hc

/-- The radical of `(I : J)` is contained in `(√I : J)`. -/
theorem radical_colon_set_le (I J : Ideal R) :
    (I.colon (J : Set R)).radical ≤ I.radical.colon (J : Set R) := by
  intro r hr
  obtain ⟨n, hrn⟩ := mem_radical_iff.mp hr
  refine mem_colon_set_iff.mpr fun j hj ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero] at hrn
    refine mem_radical_iff.mpr ⟨1, ?_⟩
    have hjI : 1 * j ∈ I := mem_colon_set_iff.mp hrn j hj
    rw [one_mul] at hjI
    rw [pow_one]
    exact I.mul_mem_left r hjI
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine mem_radical_iff.mpr ⟨k + 1, ?_⟩
    have hpow : (r * j) ^ (k + 1) = r ^ (k + 1) * j * j ^ k := by ring
    rw [hpow]
    exact I.mul_mem_right (j ^ k) (mem_colon_set_iff.mp hrn j hj)

/-- Replacing the divisor `J` by `J.radical` when dividing into `I.radical` leaves the colon ideal
unchanged: `(√I : √J) = (√I : J)`. -/
@[simp, grind =]
theorem radical_colon_set_radical (I J : Ideal R) :
    I.radical.colon (J.radical : Set R) = I.radical.colon (J : Set R) := by
  refine le_antisymm (colon_set_anti_right I.radical le_radical) ?_
  intro r hr
  refine mem_colon_set_iff.mpr fun j hj ↦ ?_
  obtain ⟨m, hjm⟩ := mem_radical_iff.mp hj
  have hrm : r * j ^ m ∈ I.radical := mem_colon_set_iff.mp hr (j ^ m) hjm
  obtain ⟨k, hrjk⟩ := mem_radical_iff.mp hrm
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero, mul_one] at hrm
    exact I.radical.mul_mem_right j hrm
  · refine mem_radical_iff.mpr ⟨m * k, ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hexp : (r * j) ^ ((d + 1) * k) = r ^ (d * k) * (r * j ^ (d + 1)) ^ k := by
      rw [mul_pow, mul_pow, ← pow_mul, add_mul, one_mul, pow_add, mul_assoc]
    rw [hexp]
    exact I.mul_mem_left (r ^ (d * k)) hrjk

end ColonCalculus

/-! ### Ideal saturation `(I : J^∞)` and principal saturation `(I : a^∞)` -/

section Saturation

variable {R : Type*} [CommSemiring R]

/-- The ideal saturation `(I : J^∞) = ⨆ n : ℕ, I.colon (J ^ n)` of an ideal `I` with respect to an
ideal `J` over a commutative semiring `R`. -/
def idealSaturation (I J : Ideal R) : Ideal R :=
  ⨆ n : ℕ, I.colon ((J ^ n : Ideal R) : Set R)

/-- Definitional expansion of `Ideal.idealSaturation` as `⨆ n : ℕ, I.colon (J ^ n)`. -/
theorem idealSaturation_def (I J : Ideal R) :
    I.idealSaturation J = ⨆ n : ℕ, I.colon ((J ^ n : Ideal R) : Set R) :=
  rfl

/-- Principal-element saturation `(I : a^∞) := I.idealSaturation (span {a})` of an ideal `I` with
respect to an element `a : R`. -/
def elemSaturation (I : Ideal R) (a : R) : Ideal R :=
  I.idealSaturation (span {a})

/-- Definitional expansion of `Ideal.elemSaturation` as `I.idealSaturation (span {a})`. -/
theorem elemSaturation_def (I : Ideal R) (a : R) :
    I.elemSaturation a = I.idealSaturation (span {a}) :=
  rfl

/-- The sequence of colon ideals `n ↦ I.colon (J ^ n)` is monotone in `n : ℕ`. -/
theorem monotone_colon_pow (I J : Ideal R) :
    Monotone (fun n : ℕ ↦ I.colon ((J ^ n : Ideal R) : Set R)) :=
  fun _ _ hmn ↦ colon_set_anti_right I (pow_le_pow_right hmn)

/-- Underlying carrier of `I.idealSaturation J` as the ascending union of `I.colon (J ^ n)`. -/
theorem coe_idealSaturation (I J : Ideal R) :
    (I.idealSaturation J : Set R) =
      ⋃ n : ℕ, (I.colon ((J ^ n : Ideal R) : Set R) : Set R) := by
  rw [idealSaturation_def]
  exact Submodule.coe_iSup_of_directed _ (monotone_colon_pow I J).directed_le

/-- Membership in `I.idealSaturation J`: an element `r : R` belongs to `(I : J^∞)` if and only if
`r ∈ I.colon (J ^ n)` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_idealSaturation_iff {I J : Ideal R} {r : R} :
    r ∈ I.idealSaturation J ↔ ∃ n : ℕ, r ∈ I.colon ((J ^ n : Ideal R) : Set R) := by
  rw [idealSaturation_def]
  exact Submodule.mem_iSup_of_directed _ (monotone_colon_pow I J).directed_le

/-- Every ideal `I` is contained in its saturation `I.idealSaturation J`. -/
theorem le_idealSaturation (I J : Ideal R) :
    I ≤ I.idealSaturation J := by
  intro r hr
  refine mem_idealSaturation_iff.mpr ⟨0, ?_⟩
  rw [pow_zero, one_eq_top, colon_set_top]
  exact hr

/-- The single-step colon ideal `I.colon J` is contained in `I.idealSaturation J`. -/
theorem colon_le_idealSaturation (I J : Ideal R) :
    I.colon (J : Set R) ≤ I.idealSaturation J := by
  intro r hr
  refine mem_idealSaturation_iff.mpr ⟨1, ?_⟩
  rwa [pow_one]

/-- Every finite-power colon ideal `I.colon (J ^ n)` is contained in `I.idealSaturation J`. -/
theorem colon_pow_le_idealSaturation (I J : Ideal R) (n : ℕ) :
    I.colon ((J ^ n : Ideal R) : Set R) ≤ I.idealSaturation J :=
  le_iSup (fun m : ℕ ↦ I.colon ((J ^ m : Ideal R) : Set R)) n

/-- `Ideal.idealSaturation` is monotone in the dividend ideal `I`. -/
theorem idealSaturation_mono_left {I₁ I₂ : Ideal R} (h : I₁ ≤ I₂) (J : Ideal R) :
    I₁.idealSaturation J ≤ I₂.idealSaturation J :=
  iSup_mono fun n ↦ colon_set_mono_left h (J ^ n)

/-- `Ideal.idealSaturation` is antitone in the saturating ideal `J`. -/
theorem idealSaturation_anti_right (I : Ideal R) {J₁ J₂ : Ideal R} (h : J₁ ≤ J₂) :
    I.idealSaturation J₂ ≤ I.idealSaturation J₁ :=
  iSup_mono fun n ↦ colon_set_anti_right I (pow_right_mono h n)

/-- Joint variance of `Ideal.idealSaturation`: monotone on the left and antitone on the right. -/
theorem idealSaturation_mono {I₁ I₂ J₁ J₂ : Ideal R} (hI : I₁ ≤ I₂) (hJ : J₂ ≤ J₁) :
    I₁.idealSaturation J₁ ≤ I₂.idealSaturation J₂ :=
  (idealSaturation_mono_left hI J₁).trans (idealSaturation_anti_right I₂ hJ)

/-- Saturating any ideal `I` with respect to the unit ideal `⊤` leaves `I` unchanged. -/
@[simp, grind =]
theorem idealSaturation_top (I : Ideal R) :
    I.idealSaturation ⊤ = I := by
  rw [idealSaturation_def]
  have hpow (n : ℕ) : I.colon (((⊤ : Ideal R) ^ n : Ideal R) : Set R) = I := by
    rw [top_pow, colon_set_top]
  simp_rw [hpow]
  exact iSup_const

/-- Saturating any ideal `I` with respect to the zero ideal `⊥` yields the unit ideal `⊤`. -/
@[simp, grind =]
theorem idealSaturation_bot (I : Ideal R) :
    I.idealSaturation ⊥ = ⊤ := by
  refine top_unique ?_
  refine le_trans ?_ (colon_le_idealSaturation I ⊥)
  rw [Submodule.colon_bot]

/-- Saturating the unit ideal `⊤` with respect to any ideal `J` yields `⊤`. -/
@[simp, grind =]
theorem top_idealSaturation (J : Ideal R) :
    (⊤ : Ideal R).idealSaturation J = ⊤ :=
  top_unique (le_idealSaturation ⊤ J)

/-- Saturating any ideal `I` with respect to itself yields the unit ideal `⊤`. -/
@[simp, grind =]
theorem idealSaturation_self (I : Ideal R) :
    I.idealSaturation I = ⊤ := by
  refine top_unique ?_
  refine le_trans ?_ (colon_le_idealSaturation I I)
  rw [colon_set_self]

/-- `Ideal.idealSaturation` preserves binary intersections in the dividend ideal. -/
@[simp, grind =]
theorem inf_idealSaturation (I₁ I₂ J : Ideal R) :
    (I₁ ⊓ I₂).idealSaturation J = I₁.idealSaturation J ⊓ I₂.idealSaturation J := by
  refine le_antisymm
    (le_inf (idealSaturation_mono_left inf_le_left J) (idealSaturation_mono_left inf_le_right J)) ?_
  intro r hr
  obtain ⟨hr₁, hr₂⟩ := mem_inf.mp hr
  rw [mem_idealSaturation_iff] at hr₁ hr₂ ⊢
  obtain ⟨m₁, hm₁⟩ := hr₁
  obtain ⟨m₂, hm₂⟩ := hr₂
  refine ⟨max m₁ m₂, ?_⟩
  rw [Submodule.inf_colon]
  exact ⟨monotone_colon_pow I₁ J (le_max_left m₁ m₂) hm₁,
    monotone_colon_pow I₂ J (le_max_right m₁ m₂) hm₂⟩

/-- If `I` is already fixed under colon division by `J`, then `I` is fixed under colon division by
every power `J ^ n`. -/
theorem colon_pow_eq_self_of_colon_eq_self {I J : Ideal R} (h : I.colon (J : Set R) = I) (n : ℕ) :
    I.colon ((J ^ n : Ideal R) : Set R) = I := by
  induction n with
  | zero => rw [pow_zero, one_eq_top, colon_set_top]
  | succ n ih => rw [pow_succ, colon_set_mul, ih, h]

/-- If `I` is fixed under colon division by `J`, then the saturation `I.idealSaturation J` equals
`I`. -/
theorem idealSaturation_eq_self_of_colon_eq_self {I J : Ideal R} (h : I.colon (J : Set R) = I) :
    I.idealSaturation J = I := by
  rw [idealSaturation_def]
  simp_rw [colon_pow_eq_self_of_colon_eq_self h]
  exact iSup_const

/-- An ideal `I` over a commutative semiring is fixed under single-step colon division by `J` if
and only if `I` equals its saturation `I.idealSaturation J`. -/
theorem colon_eq_self_iff_idealSaturation_eq_self {I J : Ideal R} :
    I.colon (J : Set R) = I ↔ I.idealSaturation J = I :=
  ⟨idealSaturation_eq_self_of_colon_eq_self,
    fun h ↦ le_antisymm ((colon_le_idealSaturation I J).trans_eq h) le_colon⟩

/-! ### Principal saturation and bridge to `Submodule.saturationBy` -/

/-- Principal saturation `I.elemSaturation a` coincides with the submodule scalar saturation
`I.saturationBy (Submonoid.powers a)` from `PaperLib.LinearAlgebra.Submodule.Saturation`. -/
theorem elemSaturation_eq_saturationBy (I : Ideal R) (a : R) :
    I.elemSaturation a = I.saturationBy (Submonoid.powers a) := by
  ext r
  rw [elemSaturation_def, mem_idealSaturation_iff, Submodule.mem_saturationBy_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [span_singleton_pow, colon_span, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hn
    exact ⟨a ^ n, ⟨n, rfl⟩, hn⟩
  · rintro ⟨_, ⟨n, rfl⟩, hn⟩
    refine ⟨n, ?_⟩
    rw [span_singleton_pow, colon_span, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hn

/-- Elementwise membership criterion for principal saturation `(I : a^∞)`: `r ∈ I.elemSaturation a`
if and only if `a ^ n * r ∈ I` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_elemSaturation_iff {I : Ideal R} {a r : R} :
    r ∈ I.elemSaturation a ↔ ∃ n : ℕ, a ^ n * r ∈ I := by
  rw [elemSaturation_eq_saturationBy, Submodule.mem_saturationBy_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨a ^ n, ⟨n, rfl⟩, h⟩

/-- The principal saturation `I.elemSaturation a` is saturated with respect to `Submonoid.powers a`
in the sense of `Submodule.IsSaturatedBy`. -/
theorem isSaturatedBy_powers_elemSaturation (I : Ideal R) (a : R) :
    (I.elemSaturation a).IsSaturatedBy (Submonoid.powers a) := by
  rw [elemSaturation_eq_saturationBy]
  exact I.isSaturatedBy_saturationBy (Submonoid.powers a)

/-- Principal saturation stabilizes unconditionally under further colon division by `{a}`. -/
@[simp, grind =]
theorem elemSaturation_colon_singleton (I : Ideal R) (a : R) :
    (I.elemSaturation a).colon {a} = I.elemSaturation a := by
  refine le_antisymm ?_ le_colon
  intro r hr
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_elemSaturation_iff] at hr
  obtain ⟨n, hn⟩ := hr
  refine mem_elemSaturation_iff.mpr ⟨n + 1, ?_⟩
  have heq : a ^ (n + 1) * r = a ^ n * (r * a) := by ring
  exact heq ▸ hn

/-- Principal saturation stabilizes unconditionally under further colon division by `span {a}`. -/
theorem elemSaturation_colon_span_singleton (I : Ideal R) (a : R) :
    (I.elemSaturation a).colon (span {a} : Set R) = I.elemSaturation a := by
  rw [colon_span, elemSaturation_colon_singleton]

/-- Principal saturation `(I : a^∞)` is unconditionally idempotent. -/
@[simp, grind =]
theorem elemSaturation_idem (I : Ideal R) (a : R) :
    (I.elemSaturation a).elemSaturation a = I.elemSaturation a := by
  simp only [elemSaturation_eq_saturationBy, Submodule.saturationBy_saturationBy]

/-! ### Finite generation, idempotence, radical criterion, and Noetherian stabilization -/

/-- When the divisor ideal `J` is finitely generated, `I.idealSaturation J` is closed under further
colon division by `J`. -/
theorem idealSaturation_colon_of_fg (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.idealSaturation J).colon (J : Set R) = I.idealSaturation J := by
  refine le_antisymm ?_ le_colon
  intro r hr
  classical
  obtain ⟨s, hs⟩ := hJ
  have hgen (g : s) : ∃ n : ℕ, r * g.val ∈ I.colon ((J ^ n : Ideal R) : Set R) := by
    have hg : g.val ∈ J := hs ▸ subset_span g.property
    exact mem_idealSaturation_iff.mp (mem_colon_set_iff.mp hr g.val hg)
  choose n hn using hgen
  let N : ℕ := s.attach.sup n
  have hrN : r ∈ (I.colon ((J ^ N : Ideal R) : Set R)).colon (J : Set R) := by
    have hJcoe : (J : Set R) = (span (s : Set R) : Set R) := congrArg SetLike.coe hs.symm
    rw [hJcoe, colon_span]
    refine Submodule.mem_colon.mpr fun b hb ↦ ?_
    let g : s := ⟨b, hb⟩
    have hle : n g ≤ N := Finset.le_sup (Finset.mem_attach s g)
    exact monotone_colon_pow I J hle (hn g)
  refine mem_idealSaturation_iff.mpr ⟨N + 1, ?_⟩
  rw [pow_succ', Ideal.mul_comm J (J ^ N), colon_set_mul]
  exact hrN

/-- When `J` is finitely generated, `I.idealSaturation J` is invariant under colon division by
every power `J ^ n`. -/
theorem idealSaturation_colon_pow_of_fg (I : Ideal R) {J : Ideal R} (hJ : J.FG) (n : ℕ) :
    (I.idealSaturation J).colon ((J ^ n : Ideal R) : Set R) = I.idealSaturation J :=
  colon_pow_eq_self_of_colon_eq_self (idealSaturation_colon_of_fg I hJ) n

/-- When `J` is finitely generated, ideal saturation `(I : J^∞)` is idempotent. -/
theorem idealSaturation_idem_of_fg (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.idealSaturation J).idealSaturation J = I.idealSaturation J :=
  idealSaturation_eq_self_of_colon_eq_self (idealSaturation_colon_of_fg I hJ)

/-- For a finitely generated ideal `J`, the saturation `I.idealSaturation J` equals the unit ideal
`⊤` if and only if `J ≤ I.radical`. -/
theorem idealSaturation_eq_top_iff_le_radical_of_fg {I J : Ideal R} (hJ : J.FG) :
    I.idealSaturation J = ⊤ ↔ J ≤ I.radical := by
  constructor
  · intro htop
    have h1 : (1 : R) ∈ I.idealSaturation J := htop ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := mem_idealSaturation_iff.mp h1
    intro j hj
    refine mem_radical_iff.mpr ⟨n, ?_⟩
    simpa only [one_mul] using mem_colon_set_iff.mp hn (j ^ n) (pow_mem_pow hj n)
  · intro hrad
    obtain ⟨n, hn⟩ := exists_pow_le_of_le_radical_of_fg hrad hJ
    refine top_unique ?_
    refine le_trans ?_ (colon_pow_le_idealSaturation I J n)
    exact (Submodule.colon_eq_top_iff_le.mpr hn).ge

/-- Over a Noetherian commutative semiring `R`, the ascending colon-power filtration
`n ↦ I.colon (J ^ n)` stabilizes at a uniform index `N : ℕ` equal to `I.idealSaturation J`. -/
theorem exists_colon_pow_eq_idealSaturation [IsNoetherianRing R] (I J : Ideal R) :
    ∃ N : ℕ, ∀ n ≥ N, I.colon ((J ^ n : Ideal R) : Set R) = I.idealSaturation J := by
  let f : ℕ →o Ideal R :=
    ⟨fun n ↦ I.colon ((J ^ n : Ideal R) : Set R), monotone_colon_pow I J⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  refine ⟨N, fun n hn ↦ le_antisymm (colon_pow_le_idealSaturation I J n) ?_⟩
  rw [idealSaturation_def]
  refine iSup_le fun m ↦ ?_
  rcases le_or_gt N m with hNm | hmN
  · change f m ≤ f n
    rw [← hN m hNm, hN n hn]
  · exact monotone_colon_pow I J (hmN.le.trans hn)

/-! ### Localization and ring-equivalence compatibility -/

/-- Extending ideals along the localization map `algebraMap R S` commutes with colon ideal
formation whenever the divisor ideal `J` is finitely generated. -/
theorem map_algebraMap_colon_of_fg (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S]
    [IsLocalization M S] {I J : Ideal R} (hJ : J.FG) :
    (I.map (algebraMap R S)).colon (J.map (algebraMap R S) : Set S) =
      (I.colon (J : Set R)).map (algebraMap R S) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · classical
    obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨s, hs⟩ := hJ
    have hgen (g : s) : ∃ t ∈ M, t * (g.val * a) ∈ I := by
      have hgJ : algebraMap R S g.val ∈ J.map (algebraMap R S) :=
        mem_map_of_mem (algebraMap R S) (hs ▸ subset_span g.property)
      have hmul : algebraMap R S g.val * IsLocalization.mk' S a u ∈ I.map (algebraMap R S) := by
        rw [mul_comm]
        exact mem_colon_set_iff.mp hx _ hgJ
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul] at hmul
      exact (IsLocalization.mk'_mem_map_algebraMap_iff M S I (g.val * a) u).mp hmul
    choose t htM htg using hgen
    let v : R := ∏ g ∈ s.attach, t g
    have hvM : v ∈ M := M.prod_mem fun g _ ↦ htM g
    have hva : v * a ∈ I.colon (J : Set R) := by
      rw [← hs, colon_span, Submodule.mem_colon]
      intro b hb
      let g : s := ⟨b, hb⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t (Finset.mem_attach s g)
      have heq : (v * a) • b = c * (t g * (g.val * a)) := by
        change ((∏ i ∈ s.attach, t i) * a) * g.val = c * (t g * (g.val * a))
        rw [hc]
        ring
      rw [heq]
      exact I.mul_mem_left c (htg g)
    exact (IsLocalization.mk'_mem_map_algebraMap_iff M S _ a u).mpr ⟨v, hvM, hva⟩
  · rw [le_colon_set_iff, ← Ideal.map_mul]
    exact map_mono (colon_set_mul_le I J)

/-- Extending ideals along the localization map `algebraMap R S` commutes with ideal saturation
`Ideal.idealSaturation` whenever the saturating ideal `J` is finitely generated. -/
theorem map_algebraMap_idealSaturation_of_fg (M : Submonoid R) (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization M S] {I J : Ideal R} (hJ : J.FG) :
    (I.map (algebraMap R S)).idealSaturation (J.map (algebraMap R S)) =
      (I.idealSaturation J).map (algebraMap R S) := by
  rw [idealSaturation_def, idealSaturation_def, map_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [← Ideal.map_pow, map_algebraMap_colon_of_fg M S hJ.pow]

/-- Ring equivalences commute with `Ideal.idealSaturation`. -/
theorem map_ringEquiv_idealSaturation {S : Type*} [CommSemiring S] (e : R ≃+* S) (I J : Ideal R) :
    (I.idealSaturation J).map e.toRingHom =
      (I.map e.toRingHom).idealSaturation (J.map e.toRingHom) := by
  rw [idealSaturation_def, idealSaturation_def, map_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [map_ringEquiv_colon_set, Ideal.map_pow]

end Saturation

/-! ### Concrete arithmetic witnesses on `ℤ` -/

section IntWitnesses

/-- In `ℤ`, the colon ideal `((12) : (2))` equals `(6)`. -/
theorem colon_span_twelve_span_two_int :
    (span {(12 : ℤ)}).colon (span {(2 : ℤ)} : Set ℤ) = span {(6 : ℤ)} := by
  rw [colon_span]
  refine le_antisymm (fun r hr ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_span_singleton] at hr
    obtain ⟨k, hk⟩ := hr
    exact mem_span_singleton.mpr ⟨k, by omega⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_span_singleton]
    exact ⟨1, by norm_num⟩

/-- In `ℤ`, the ideal saturation `((12) : (2)^∞)` equals `(3)`. -/
theorem idealSaturation_span_twelve_span_two_int :
    (span {(12 : ℤ)}).idealSaturation (span {(2 : ℤ)}) = span {(3 : ℤ)} := by
  refine le_antisymm ?_ ?_
  · rw [idealSaturation_def]
    refine iSup_le fun n r hr ↦ ?_
    have hmem : r * (2 : ℤ) ^ n ∈ span {(12 : ℤ)} :=
      mem_colon_set_iff.mp hr ((2 : ℤ) ^ n) (pow_mem_pow (mem_span_singleton_self (2 : ℤ)) n)
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hmem
    have hdvd : (3 : ℤ) ∣ r * (2 : ℤ) ^ n := ⟨4 * k, by linarith⟩
    have hcop0 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ n) := hcop0.pow_right
    exact mem_span_singleton.mpr (hcop.dvd_of_dvd_mul_right hdvd)
  · refine le_trans ?_ (colon_pow_le_idealSaturation (span {(12 : ℤ)}) (span {(2 : ℤ)}) 2)
    rw [span_singleton_pow, colon_span, span_singleton_le_iff_mem,
      Submodule.mem_colon_singleton, smul_eq_mul, mem_span_singleton]
    exact ⟨1, by norm_num⟩

/-- In `ℤ`, the principal saturation `((12) : 2^∞)` equals `(3)`. -/
theorem elemSaturation_span_twelve_two_int :
    (span {(12 : ℤ)}).elemSaturation 2 = span {(3 : ℤ)} :=
  idealSaturation_span_twelve_span_two_int

/-- In `ℤ`, the proper nonzero ideal `(3)` is a fixed point of saturation with respect to `(2)`,
contrasting with the strict growth `(12) < ((12) : (2)^∞)`. -/
theorem idealSaturation_span_three_span_two_int :
    (span {(3 : ℤ)}).idealSaturation (span {(2 : ℤ)}) = span {(3 : ℤ)} := by
  rw [← idealSaturation_span_twelve_span_two_int]
  exact idealSaturation_idem_of_fg _ (Submodule.fg_span_singleton _)

private lemma span_strict_lt_of_dvd_not_dvd_int {a b : ℤ} (hdvd : b ∣ a) (hndvd : ¬ a ∣ b) :
    span {a} < span {b} := by
  rw [lt_iff_le_not_ge, span_singleton_le_span_singleton, span_singleton_le_span_singleton]
  exact ⟨hdvd, hndvd⟩

/-- Strict three-step chain `(12) < ((12) : (2)) < ((12) : (2)^∞) < ⊤` in the nontrivial lattice
`Ideal ℤ`, witnessing that colon division and iterated saturation are genuinely distinct proper
operations. -/
theorem strict_chain_colon_idealSaturation_int :
    span {(12 : ℤ)} < (span {(12 : ℤ)}).colon (span {(2 : ℤ)} : Set ℤ) ∧
      (span {(12 : ℤ)}).colon (span {(2 : ℤ)} : Set ℤ) <
        (span {(12 : ℤ)}).idealSaturation (span {(2 : ℤ)}) ∧
      (span {(12 : ℤ)}).idealSaturation (span {(2 : ℤ)}) < ⊤ := by
  rw [colon_span_twelve_span_two_int, idealSaturation_span_twelve_span_two_int]
  refine ⟨span_strict_lt_of_dvd_not_dvd_int ⟨2, by norm_num⟩ (by omega),
    span_strict_lt_of_dvd_not_dvd_int ⟨2, by norm_num⟩ (by omega), ?_⟩
  rw [← span_singleton_one]
  exact span_strict_lt_of_dvd_not_dvd_int ⟨3, by norm_num⟩ (by omega)

end IntWitnesses

end

end Ideal
