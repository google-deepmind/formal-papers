module

public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank

/-!
# Ordering Signatures and the Lorenz–Leicht–Harrison Prime Ideal Classification

Over a field $K$ with $\mathrm{char}(K) \neq 2$ (`[Invertible (2 : K)]`), every prime cone
$\alpha \in \mathrm{Sper}(K)$ (`RealSpectrum K`) induces a compatible strict linear order
`RealSpectrum.linearOrder` on $K$ (from
`PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic`)
whose Sylvester integer signature defines a surjective ring homomorphism
`TauCeti.WittRing.orderingSignature α : WittRing K →+* ℤ`. Assembling all orderings produces the
total signature map `TauCeti.WittRing.totalSignature K : WittRing K →+* (RealSpectrum K → ℤ)`.

This module establishes the ordering signature API, the Lorenz–Leicht and Harrison classification
of all prime ideals of `WittRing K`, the canonical bijection between `RealSpectrum K` and
characteristic-zero prime ideals of `WittRing K`, and the identification of `RealSpectrum K` with
`minimalPrimes (WittRing K)` when `K` is formally real.

## Main declarations

* `TauCeti.WittRing.orderingSignature`, `TauCeti.WittRing.orderingPrimeIdeal`,
  `TauCeti.WittRing.orderingModPrimeIdeal`, `TauCeti.WittRing.totalSignature`: ordering signatures
  $\sigma_\alpha : W(K) \to \mathbb{Z}$, ideals $\mathfrak{p}_\alpha$ and
  $\mathfrak{p}_{\alpha, p}$, base change, and total signature $\sigma_{\mathrm{tot}}$.
* `TauCeti.WittRing.quotient_mk_wittClass_rankOne_eq_one_or_neg_one`,
  `TauCeti.WittRing.intCast_surjective_quotient_prime`: rank-one involutivity (using
  `TauCeti.WittRing.wittClass_rankOne_sq` from `PythagorasLevel`) and surjectivity of
  $\mathbb{Z} \to W(K)/\mathfrak{p}$.
* `TauCeti.WittRing.isMaximal_fundamentalIdeal`, `TauCeti.WittRing.quotientFundamentalIdealEquiv`,
  `TauCeti.WittRing.two_mem_prime_iff`, `TauCeti.WittRing.orderingModPrimeIdeal_two`: maximality of
  $I(K)$, isomorphism $W(K)/I(K) \simeq \mathbb{Z}/2\mathbb{Z}$, and uniqueness of $I(K)$ among
  prime ideals containing $2$.
* `TauCeti.WittRing.orderingOfPrimeIdeal`,
  `TauCeti.WittRing.orderingPrimeIdeal_orderingOfPrimeIdeal_le`,
  `TauCeti.WittRing.prime_dichotomy_of_two_notMem`,
  `TauCeti.WittRing.realSpectrumEquivCharZeroPrime`, `TauCeti.WittRing.mem_minimalPrimes_iff`:
  Harrison prime ideal classification and bijection with `RealSpectrum K`.

## References

* Olivier Benoist, Samuel Lerbet, *Separating components of real algebraic varieties by
  cohomological invariants*, arXiv:2610.18562 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix
open TauCeti PaperLib

/-! ### 1. Ordering signature homomorphisms -/

namespace TauCeti.WittRing

section OrderingSignatureDefs

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- The *signature ring homomorphism* $\sigma_\alpha : W(K) \to \mathbb{Z}$ attached to a prime
cone $\alpha \in \mathrm{Sper}(K)$ of a field $K$ with `Invertible (2 : K)`. -/
noncomputable def orderingSignature (α : RealSpectrum K) : WittRing K →+* ℤ :=
  let _ := α.linearOrder; let _ := α.isStrictOrderedRing; WittRing.signature

/-- Definitional expansion of `TauCeti.WittRing.orderingSignature` in terms of
`WittRing.signature` for `α.linearOrder`. -/
theorem orderingSignature_def (α : RealSpectrum K) :
    orderingSignature α = @WittRing.signature K _ α.linearOrder α.isStrictOrderedRing ‹_› := rfl

/-- If $(a : K) \in \alpha$, the rank-one class $\langle a \rangle$ has $\alpha$-signature $1$. -/
theorem orderingSignature_rankOne_of_mem (α : RealSpectrum K) {a : Kˣ} (ha : (a : K) ∈ α) :
    orderingSignature α (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) = 1 := by
  let _ := α.linearOrder; let _ := α.isStrictOrderedRing
  change WittRing.signature (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) = 1
  rw [WittRing.signature_wittClass, RegularFormClass.signature_mk_rankOne]
  split_ifs with hpos
  · rfl
  · exact absurd
      (lt_iff_le_and_ne.mpr ⟨show (a : K) - 0 ∈ α by simpa using ha, a.ne_zero.symm⟩) hpos

/-- If $-(a : K) \in \alpha$, the rank-one class $\langle a \rangle$ has $\alpha$-signature $-1$. -/
theorem orderingSignature_rankOne_of_neg_mem (α : RealSpectrum K) {a : Kˣ} (ha : -(a : K) ∈ α) :
    orderingSignature α (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) = -1 := by
  have hneg := orderingSignature_rankOne_of_mem α (a := -a) (by simpa using ha)
  rwa [wittClass_rankOne_neg, map_neg, neg_eq_iff_eq_neg] at hneg

/-- Value of `orderingSignature α` on any rank-one Witt class $\langle a \rangle$. -/
theorem orderingSignature_rankOne (α : RealSpectrum K) (a : Kˣ) [Decidable ((a : K) ∈ α)] :
    orderingSignature α (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) =
      if (a : K) ∈ α then 1 else -1 := by
  split_ifs with ha
  · exact orderingSignature_rankOne_of_mem α ha
  · exact orderingSignature_rankOne_of_neg_mem α ((α.mem_or_neg_mem (a : K)).resolve_left ha)

/-- Value of `orderingSignature α` on a one-fold Pfister class $\langle\langle a \rangle\rangle$:
$0$ when $a \in \alpha$ and $2$ when $a \notin \alpha$. -/
theorem orderingSignature_oneFoldPfisterClass (α : RealSpectrum K) (a : Kˣ)
    [Decidable ((a : K) ∈ α)] :
    orderingSignature α (oneFoldPfisterClass a) = if (a : K) ∈ α then 0 else 2 := by
  rw [oneFoldPfisterClass_eq, wittClass_rankOne_neg, map_add, map_one, map_neg,
    orderingSignature_rankOne]
  split_ifs <;> norm_num

/-- Every ordering signature homomorphism $\sigma_\alpha : W(K) \to \mathbb{Z}$ is surjective. -/
theorem orderingSignature_surjective (α : RealSpectrum K) :
    Function.Surjective (orderingSignature α) := fun n ↦ ⟨n, map_intCast (orderingSignature α) n⟩

/-- Over a linearly ordered field $F$, `orderingSignature (RealSpectrum.ofLinearOrder F)` coincides
with `WittRing.signature`. -/
@[simp]
theorem orderingSignature_ofLinearOrder {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Invertible (2 : F)] :
    orderingSignature (RealSpectrum.ofLinearOrder F) = WittRing.signature := by
  ext x
  obtain ⟨q, rfl⟩ := wittClass_surjective x
  induction q using RegularFormClass.induction_on_rankOne with
  | zero => simp
  | add_rankOne c a ih =>
    rw [map_add, map_add, map_add, ih]; congr 1; classical
    rw [orderingSignature_rankOne, WittRing.signature_wittClass,
      RegularFormClass.signature_mk_rankOne]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (lt_of_le_of_ne (RealSpectrum.mem_ofLinearOrder_iff.mp h1) a.ne_zero.symm) h2
    · exact absurd (RealSpectrum.mem_ofLinearOrder_iff.mpr h2.le) h1
    · rfl

/-- Compatibility of `orderingSignature` with scalar extension `WittRing.baseChange`:
$\sigma_\beta(r_{L/K}(x)) = \sigma_{\mathrm{Sper}(i)(\beta)}(x)$ for every field extension $L / K$
and $\beta \in \mathrm{Sper}(L)$. -/
theorem orderingSignature_baseChange {L : Type v} [Field L] [Algebra K L] [Invertible (2 : L)]
    (β : RealSpectrum L) (x : WittRing K) :
    orderingSignature β (WittRing.baseChange (L := L) x) =
      orderingSignature (RealSpectrum.comap (algebraMap K L) β) x := by
  obtain ⟨q, rfl⟩ := wittClass_surjective x
  induction q using RegularFormClass.induction_on_rankOne with
  | zero => simp
  | add_rankOne c a ih =>
    rw [map_add, map_add, map_add, map_add, ih]; congr 1
    have hbc : WittRing.baseChange (L := L)
        (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) =
        wittClass (Quotient.mk (regularFormSetoid L)
          ⟨1, fun _ ↦ Units.map (algebraMap K L).toMonoidHom a⟩) := by
      rw [WittRing.baseChange_wittClass, RegularFormClass.baseChange_mk,
        RegularFormPresentation.baseChange_def]
    rw [hbc]
    rcases (RealSpectrum.comap (algebraMap K L) β).mem_or_neg_mem (a : K) with ha | hna
    · rw [orderingSignature_rankOne_of_mem _ ha,
        orderingSignature_rankOne_of_mem β (by simpa using ha)]
    · rw [orderingSignature_rankOne_of_neg_mem _ hna,
        orderingSignature_rankOne_of_neg_mem β (by simpa using hna)]

/-- The *signature prime ideal* $\mathfrak{p}_\alpha := \ker(\sigma_\alpha) \trianglelefteq W(K)$
attached to an ordering $\alpha \in \mathrm{Sper}(K)$. -/
noncomputable def orderingPrimeIdeal (α : RealSpectrum K) : Ideal (WittRing K) :=
  RingHom.ker (orderingSignature α)

/-- Definitional expansion of `TauCeti.WittRing.orderingPrimeIdeal`. -/
theorem orderingPrimeIdeal_def (α : RealSpectrum K) :
    orderingPrimeIdeal α = RingHom.ker (orderingSignature α) := rfl

/-- Membership in `orderingPrimeIdeal α` means vanishing under `orderingSignature α`. -/
@[simp, grind =]
theorem mem_orderingPrimeIdeal_iff {α : RealSpectrum K} {x : WittRing K} :
    x ∈ orderingPrimeIdeal α ↔ orderingSignature α x = 0 := Iff.rfl

/-- For every $\alpha \in \mathrm{Sper}(K)$, $\mathfrak{p}_\alpha = \ker(\sigma_\alpha)$ is a
prime ideal of `WittRing K`. -/
instance isPrime_orderingPrimeIdeal (α : RealSpectrum K) : (orderingPrimeIdeal α).IsPrime :=
  RingHom.ker_isPrime (orderingSignature α)

/-- The *modulo-$p$ signature ideal*
$\mathfrak{p}_{\alpha, p} := \sigma_\alpha^{-1}(p \mathbb{Z}) \trianglelefteq W(K)$ for
$\alpha \in \mathrm{Sper}(K)$ and $p \in \mathbb{N}$. -/
noncomputable def orderingModPrimeIdeal (α : RealSpectrum K) (p : ℕ) : Ideal (WittRing K) :=
  Ideal.comap (orderingSignature α) (Ideal.span {(p : ℤ)})

/-- Definitional expansion of `TauCeti.WittRing.orderingModPrimeIdeal`. -/
theorem orderingModPrimeIdeal_def (α : RealSpectrum K) (p : ℕ) :
    orderingModPrimeIdeal α p = Ideal.comap (orderingSignature α) (Ideal.span {(p : ℤ)}) := rfl

/-- Membership in `orderingModPrimeIdeal α p` means `(p : ℤ)` divides `orderingSignature α x`. -/
@[simp, grind =]
theorem mem_orderingModPrimeIdeal_iff {α : RealSpectrum K} {p : ℕ} {x : WittRing K} :
    x ∈ orderingModPrimeIdeal α p ↔ (p : ℤ) ∣ orderingSignature α x := Ideal.mem_span_singleton

/-- For $p = 0$, the modulo-$0$ signature ideal $\mathfrak{p}_{\alpha, 0}$ coincides with
$\mathfrak{p}_\alpha = \ker(\sigma_\alpha)$. -/
@[simp]
theorem orderingModPrimeIdeal_zero (α : RealSpectrum K) :
    orderingModPrimeIdeal α 0 = orderingPrimeIdeal α := by ext x; simp

/-- Inclusion $\mathfrak{p}_\alpha \le \mathfrak{p}_{\alpha, p}$ for every $p \in \mathbb{N}$. -/
theorem orderingPrimeIdeal_le_orderingModPrimeIdeal (α : RealSpectrum K) (p : ℕ) :
    orderingPrimeIdeal α ≤ orderingModPrimeIdeal α p := fun _ hx ↦ by
  rw [mem_orderingModPrimeIdeal_iff, mem_orderingPrimeIdeal_iff.mp hx]; exact dvd_zero _

/-- When $p$ is prime, $\mathfrak{p}_{\alpha, p} = \sigma_\alpha^{-1}(p \mathbb{Z})$ is a maximal
ideal of `WittRing K`. -/
theorem isMaximal_orderingModPrimeIdeal (α : RealSpectrum K) {p : ℕ} (hp : Nat.Prime p) :
    (orderingModPrimeIdeal α p).IsMaximal := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  exact Ideal.comap_isMaximal_of_surjective (orderingSignature α) (orderingSignature_surjective α)

variable (K) in
/-- The *total signature homomorphism*
$\sigma_{\mathrm{tot}} : W(K) \to \prod_{\alpha \in \mathrm{Sper}(K)} \mathbb{Z}$. -/
noncomputable def totalSignature :
    WittRing K →+* (RealSpectrum K → ℤ) := RingHom.pi orderingSignature

variable (K) in
/-- Definitional expansion of `TauCeti.WittRing.totalSignature`. -/
theorem totalSignature_def : totalSignature K = RingHom.pi orderingSignature := rfl

/-- Evaluating `totalSignature K x` at an ordering $\alpha \in \mathrm{Sper}(K)$ yields
`orderingSignature α x`. -/
@[simp, grind =]
theorem totalSignature_apply (x : WittRing K) (α : RealSpectrum K) :
    totalSignature K x α = orderingSignature α x := rfl

/-- An element $x \in W(K)$ lies in $\ker(\sigma_{\mathrm{tot}})$ if and only if
$\sigma_\alpha(x) = 0$ for every $\alpha \in \mathrm{Sper}(K)$. -/
theorem mem_ker_totalSignature_iff {x : WittRing K} :
    x ∈ RingHom.ker (totalSignature K) ↔ ∀ α : RealSpectrum K, orderingSignature α x = 0 := by
  rw [RingHom.mem_ker, funext_iff]; rfl

/-- $\ker(\sigma_{\mathrm{tot}})$ equals the intersection $\bigcap_{\alpha \in \mathrm{Sper}(K)}
\mathfrak{p}_\alpha$. -/
theorem ker_totalSignature_eq_iInf_orderingPrimeIdeal :
    RingHom.ker (totalSignature K) = ⨅ α : RealSpectrum K, orderingPrimeIdeal α := by
  ext x; rw [mem_ker_totalSignature_iff, Ideal.mem_iInf]; rfl

end OrderingSignatureDefs

/-! ### 2. Lorenz–Leicht and Harrison classification of prime ideals of `W(K)` -/

section HarrisonPrimeClassification

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- **Lorenz–Leicht & Harrison Classification, Part (1a)**: modulo any prime ideal
$\mathfrak{p} \trianglelefteq W(K)$, every rank-one Witt class $\langle a \rangle$ maps to $1$ or
$-1$. -/
theorem quotient_mk_wittClass_rankOne_eq_one_or_neg_one
    (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime] (a : Kˣ) :
    Ideal.Quotient.mk 𝔭 (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) = 1 ∨
      Ideal.Quotient.mk 𝔭 (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) = -1 :=
  sq_eq_one_iff.mp (by rw [← map_pow, wittClass_rankOne_sq, map_one])

/-- **Lorenz–Leicht & Harrison Classification, Part (1b)**: for every prime ideal
$\mathfrak{p} \trianglelefteq W(K)$, the canonical integer map $\mathbb{Z} \to W(K)/\mathfrak{p}$
is surjective. -/
theorem intCast_surjective_quotient_prime (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime] :
    Function.Surjective (Int.castRingHom (WittRing K ⧸ 𝔭)) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨q, rfl⟩ := wittClass_surjective x
  induction q using RegularFormClass.induction_on_rankOne with
  | zero => exact ⟨0, by simp⟩
  | add_rankOne c a ih =>
    obtain ⟨n, hn⟩ := ih
    rcases quotient_mk_wittClass_rankOne_eq_one_or_neg_one 𝔭 a with h1 | hn1
    · exact ⟨n + 1, by simp [map_add, ← hn, h1]⟩
    · exact ⟨n - 1, by simp [map_add, ← hn, hn1, sub_eq_add_neg]⟩

/-- **Lorenz–Leicht & Harrison Classification, Part (2a)**: the fundamental ideal $I(K)$ is a
maximal ideal of `WittRing K`. -/
instance isMaximal_fundamentalIdeal : (fundamentalIdeal K).IsMaximal := by
  have : (⊥ : Ideal (ZMod 2)).IsMaximal := Ideal.bot_isMaximal
  have heq : fundamentalIdeal K = Ideal.comap (WittRing.dimMod2 (K := K)) ⊥ := by ext x; simp
  exact heq ▸ Ideal.comap_isMaximal_of_surjective _ (ZMod.ringHom_surjective WittRing.dimMod2)

variable (K) in
/-- **Lorenz–Leicht & Harrison Classification, Part (2b)**: canonical ring isomorphism
$W(K) / I(K) \simeq+* \mathbb{Z} / 2 \mathbb{Z}$ induced by `WittRing.dimMod2`. -/
noncomputable def quotientFundamentalIdealEquiv :
    (WittRing K ⧸ fundamentalIdeal K) ≃+* ZMod 2 :=
  { Ideal.Quotient.lift (fundamentalIdeal K) WittRing.dimMod2
      (fun _ hx ↦ mem_fundamentalIdeal_iff.mp hx) with
    invFun := fun z ↦ if z = 0 then 0 else 1
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      dsimp only
      split_ifs with h0
      · rw [RingHom.toFun_eq_coe, Ideal.Quotient.lift_mk] at h0
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_fundamentalIdeal_iff.mpr h0)).symm
      · rw [RingHom.toFun_eq_coe, Ideal.Quotient.lift_mk] at h0
        have hz : WittRing.dimMod2 x = 1 := by
          generalize WittRing.dimMod2 x = z at h0 ⊢
          fin_cases z; exacts [absurd rfl h0, rfl]
        change (1 : WittRing K ⧸ fundamentalIdeal K) = _
        rw [← map_one (Ideal.Quotient.mk (fundamentalIdeal K)), eq_comm, Ideal.Quotient.eq,
          mem_fundamentalIdeal_iff, map_sub, map_one, hz, sub_self]
    right_inv := fun z ↦ by
      fin_cases z
      · change Ideal.Quotient.lift _ _ _ (if (0 : ZMod 2) = 0 then 0 else 1) = 0; simp
      · change Ideal.Quotient.lift _ _ _ (if (1 : ZMod 2) = 0 then 0 else 1) = 1; simp }

variable (K) in
/-- Definitional expansion of `TauCeti.WittRing.quotientFundamentalIdealEquiv`. -/
theorem quotientFundamentalIdealEquiv_def :
    (quotientFundamentalIdealEquiv K).toRingHom =
      Ideal.Quotient.lift (fundamentalIdeal K) WittRing.dimMod2
        (fun _ hx ↦ mem_fundamentalIdeal_iff.mp hx) := rfl

/-- Evaluating `quotientFundamentalIdealEquiv K` on `Ideal.Quotient.mk (fundamentalIdeal K) x`
yields `WittRing.dimMod2 x`. -/
@[simp, grind =]
theorem quotientFundamentalIdealEquiv_mk (x : WittRing K) :
    quotientFundamentalIdealEquiv K (Ideal.Quotient.mk (fundamentalIdeal K) x) =
      WittRing.dimMod2 x := rfl

/-- Explicit formula for `(quotientFundamentalIdealEquiv K).symm`: `0` maps to `0` and `1` maps to
`1` in `WittRing K ⧸ fundamentalIdeal K`. -/
@[simp, grind =]
theorem quotientFundamentalIdealEquiv_symm_apply (z : ZMod 2) :
    (quotientFundamentalIdealEquiv K).symm z = if z = 0 then 0 else 1 := rfl

/-- $2 \cdot 1_{W(K)}$ belongs to the fundamental ideal $I(K)$. -/
theorem two_mem_fundamentalIdeal : (2 : WittRing K) ∈ fundamentalIdeal K := by
  rw [mem_fundamentalIdeal_iff, map_ofNat]; decide

/-- **Lorenz–Leicht & Harrison Classification, Part (2c)**: $I(K)$ is the unique prime ideal of
`WittRing K` containing $2$. -/
theorem two_mem_prime_iff (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime] :
    (2 : WittRing K) ∈ 𝔭 ↔ 𝔭 = fundamentalIdeal K := by
  refine ⟨fun h2 ↦ ?_, fun h ↦ h ▸ two_mem_fundamentalIdeal⟩
  have hle : fundamentalIdeal K ≤ 𝔭 := by
    rw [fundamentalIdeal_eq_span_oneFoldPfisterClass, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    change oneFoldPfisterClass a ∈ 𝔭
    rw [oneFoldPfisterClass_eq, wittClass_rankOne_neg, ← sub_eq_add_neg,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    rcases quotient_mk_wittClass_rankOne_eq_one_or_neg_one 𝔭 a with h1 | hn1
    · rw [h1, sub_self]
    · rw [hn1, ← map_one (Ideal.Quotient.mk 𝔭), ← map_neg, ← map_sub,
        show (1 : WittRing K) - -1 = 2 by ring, Ideal.Quotient.eq_zero_iff_mem]
      exact h2
  exact ((isMaximal_fundamentalIdeal (K := K)).eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm

/-- **Lorenz–Leicht & Harrison Classification, Part (2d)**: for every ordering
$\alpha \in \mathrm{Sper}(K)$, $\mathfrak{p}_{\alpha, 2} = I(K)$. -/
@[simp]
theorem orderingModPrimeIdeal_two (α : RealSpectrum K) :
    orderingModPrimeIdeal α 2 = fundamentalIdeal K := by
  have : (orderingModPrimeIdeal α 2).IsPrime :=
    (isMaximal_orderingModPrimeIdeal α Nat.prime_two).isPrime
  exact (two_mem_prime_iff (orderingModPrimeIdeal α 2)).mp
    (by rw [mem_orderingModPrimeIdeal_iff, map_ofNat]; exact dvd_refl 2)

private theorem binary_add_represented {F : Type*} [Field F] {a b : Fˣ}
    (hab : (a : F) + (b : F) ≠ 0) :
    Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩ +
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ b⟩ =
      Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ Units.mk0 ((a : F) + (b : F)) hab⟩ +
        Quotient.mk (regularFormSetoid F)
          ⟨1, fun _ ↦ a * b * Units.mk0 ((a : F) + (b : F)) hab⟩ := by
  set s : Fˣ := Units.mk0 ((a : F) + (b : F)) hab
  rw [RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two,
    RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two,
    RegularFormClass.mk_eq_mk_iff, presentedForm_two, presentedForm_two]
  refine equivalent_binaryNormalForm_of_mem_unitValueSet ?_
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff, Set.mem_range]
  exact ⟨![1, 1], by simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, s]⟩

/-- **Lorenz–Leicht & Harrison Classification, Part (3a)**: the ring ordering
$\alpha_{\mathfrak{p}} = \{a \in K \mid a = 0 \lor \langle a \rangle - 1 \in \mathfrak{p}\} \in
\mathrm{Sper}(K)$ attached to a prime ideal $\mathfrak{p} \trianglelefteq W(K)$ with
$2 \notin \mathfrak{p}$. -/
noncomputable def orderingOfPrimeIdeal (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime]
    (h2 : (2 : WittRing K) ∉ 𝔭) : RealSpectrum K where
  asSubsemiring :=
    { carrier := {a : K | a = 0 ∨ ∃ u : Kˣ, (u : K) = a ∧
        wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩) - 1 ∈ 𝔭}
      zero_mem' := .inl rfl
      one_mem' := .inr ⟨1, rfl, by
        rw [RegularFormClass.mk_rankOne_one, map_one, sub_self]; exact 𝔭.zero_mem⟩
      mul_mem' := by
        rintro a b (rfl | ⟨u, rfl, hu⟩) (rfl | ⟨v, rfl, hv⟩)
        · exact .inl (zero_mul _)
        · exact .inl (zero_mul _)
        · exact .inl (mul_zero _)
        · refine .inr ⟨u * v, rfl, ?_⟩
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at hu hv ⊢
          rw [← RegularFormClass.mk_rankOne_mul_mk_rankOne, map_mul, map_mul, hu, hv, mul_one]
      add_mem' := by
        rintro a b (rfl | ⟨u, rfl, hu⟩) (rfl | ⟨v, rfl, hv⟩)
        · exact .inl (add_zero _)
        · exact .inr ⟨v, (zero_add _).symm, hv⟩
        · exact .inr ⟨u, (add_zero _).symm, hu⟩
        · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at hu hv
          have huv_ne : (u : K) + (v : K) ≠ 0 := fun h0 ↦ by
            have hvu : v = -u := Units.ext (eq_neg_of_add_eq_zero_right h0)
            rw [hvu, wittClass_rankOne_neg, map_neg, hu] at hv
            have h20 : Ideal.Quotient.mk 𝔭 2 = 0 := by
              rw [show (2 : WittRing K) = 1 - -1 by ring, map_sub, map_neg, map_one, hv, sub_self]
            exact h2 (Ideal.Quotient.eq_zero_iff_mem.mp h20)
          set s : Kˣ := Units.mk0 ((u : K) + (v : K)) huv_ne
          refine .inr ⟨s, rfl, ?_⟩
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
          have hbin := congrArg (fun c ↦ Ideal.Quotient.mk 𝔭 (wittClass c))
            (binary_add_represented huv_ne)
          change _ = Ideal.Quotient.mk 𝔭
            (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ s⟩ +
              Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u * v * s⟩)) at hbin
          rw [← RegularFormClass.mk_rankOne_mul_mk_rankOne (u * v) s,
            ← RegularFormClass.mk_rankOne_mul_mk_rankOne u v] at hbin
          simp only [map_add, map_mul, hu, hv, one_mul] at hbin
          have htwo_ne : (2 : WittRing K ⧸ 𝔭) ≠ 0 := fun h20 ↦
            h2 (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h20))
          have h2s : (2 : WittRing K ⧸ 𝔭) *
              (Ideal.Quotient.mk 𝔭 (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ s⟩)) -
                1) = 0 := by linear_combination -hbin
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2s).resolve_left htwo_ne) }
  isOrdering := by
    refine Subsemiring.IsPreordering.isOrdering_of_isSpanning
      { mem_of_isSquare := ?_, neg_one_notMem := ?_ } (Subsemiring.isSpanning_def.mpr fun a ↦ ?_)
    · rintro a ⟨r, rfl⟩
      by_cases hr0 : r = 0
      · subst hr0; exact .inl (mul_zero 0)
      · refine .inr ⟨Units.mk0 r hr0 ^ 2, by simp [sq], ?_⟩
        rw [RegularFormClass.mk_rankOne_eq_one_of_isSquare (IsSquare.sq _), map_one, sub_self]
        exact 𝔭.zero_mem
    · rintro (h0 | ⟨u, hu_val, hu_mem⟩)
      · exact one_ne_zero (neg_eq_zero.mp h0)
      · have hu_eq : u = -1 := Units.ext hu_val
        rw [hu_eq, wittClass_rankOne_neg, RegularFormClass.mk_rankOne_one, map_one,
          show (-1 : WittRing K) - 1 = -2 by ring, Ideal.neg_mem_iff] at hu_mem
        exact h2 hu_mem
    · by_cases ha0 : a = 0
      · exact .inl (.inl ha0)
      · let ua : Kˣ := Units.mk0 a ha0
        rcases quotient_mk_wittClass_rankOne_eq_one_or_neg_one 𝔭 ua with h1 | hn1
        · exact .inl (.inr ⟨ua, rfl, by
            rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]⟩)
        · exact .inr (.inr ⟨-ua, by simp [ua], by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero,
              wittClass_rankOne_neg, map_neg, hn1, neg_neg]⟩)

/-- Definitional carrier expansion of `TauCeti.WittRing.orderingOfPrimeIdeal`. -/
theorem orderingOfPrimeIdeal_def (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime]
    (h2 : (2 : WittRing K) ∉ 𝔭) :
    (orderingOfPrimeIdeal 𝔭 h2 : Set K) =
      {a : K | a = 0 ∨ ∃ u : Kˣ, (u : K) = a ∧
        wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩) - 1 ∈ 𝔭} := rfl

/-- Membership criterion for `orderingOfPrimeIdeal 𝔭 h2`: an element $a \in K$ belongs to
$\alpha_{\mathfrak{p}}$ iff $a = 0$ or $a$ is a unit with
$\langle a \rangle - 1 \in \mathfrak{p}$. -/
@[simp, grind =]
theorem mem_orderingOfPrimeIdeal_iff {𝔭 : Ideal (WittRing K)} [𝔭.IsPrime]
    {h2 : (2 : WittRing K) ∉ 𝔭} {a : K} :
    a ∈ orderingOfPrimeIdeal 𝔭 h2 ↔
      a = 0 ∨ ∃ u : Kˣ, (u : K) = a ∧
        wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩) - 1 ∈ 𝔭 := Iff.rfl

/-- Unit membership criterion for `orderingOfPrimeIdeal 𝔭 h2`: a unit $u \in K^\times$ belongs to
$\alpha_{\mathfrak{p}}$ iff $\langle u \rangle - 1 \in \mathfrak{p}$. -/
theorem unit_mem_orderingOfPrimeIdeal_iff {𝔭 : Ideal (WittRing K)} [𝔭.IsPrime]
    {h2 : (2 : WittRing K) ∉ 𝔭} {u : Kˣ} :
    (u : K) ∈ orderingOfPrimeIdeal 𝔭 h2 ↔
      wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩) - 1 ∈ 𝔭 :=
  ⟨fun h ↦ (h.resolve_left u.ne_zero).elim fun _ ⟨hvu, hv⟩ ↦ Units.ext hvu ▸ hv,
    fun h ↦ .inr ⟨u, rfl, h⟩⟩

/-- **Lorenz–Leicht & Harrison Classification, Part (3b)**: if $2 \notin \mathfrak{p}$, then
$\mathfrak{p}_{\alpha_{\mathfrak{p}}} \le \mathfrak{p}$. -/
theorem orderingPrimeIdeal_orderingOfPrimeIdeal_le (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime]
    (h2 : (2 : WittRing K) ∉ 𝔭) :
    orderingPrimeIdeal (orderingOfPrimeIdeal 𝔭 h2) ≤ 𝔭 := by
  set α := orderingOfPrimeIdeal 𝔭 h2
  have hdiff (x : WittRing K) : x - (orderingSignature α x : WittRing K) ∈ 𝔭 := by
    obtain ⟨q, rfl⟩ := wittClass_surjective x
    induction q using RegularFormClass.induction_on_rankOne with
    | zero => simp
    | add_rankOne c a ih =>
      rw [map_add, map_add, Int.cast_add]
      have ha_mem : wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) -
          (orderingSignature α
            (wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩)) : WittRing K) ∈ 𝔭 := by
        rcases α.mem_or_neg_mem (a : K) with ha | hna
        · rw [orderingSignature_rankOne_of_mem α ha, Int.cast_one]
          exact unit_mem_orderingOfPrimeIdeal_iff.mp ha
        · rw [orderingSignature_rankOne_of_neg_mem α hna, Int.cast_neg, Int.cast_one,
            sub_neg_eq_add]
          have hu := unit_mem_orderingOfPrimeIdeal_iff.mp (show ((-a : Kˣ) : K) ∈ α by simpa)
          rw [wittClass_rankOne_neg] at hu
          exact 𝔭.neg_mem_iff.mp (by convert hu using 1; ring)
      convert 𝔭.add_mem ih ha_mem using 1; ring
  exact fun x hx ↦ by simpa [show orderingSignature α x = 0 from hx] using hdiff x

/-- **Lorenz–Leicht & Harrison Classification, Part (3c)**: every prime ideal $\mathfrak{p}$ of
`WittRing K` with $2 \notin \mathfrak{p}$ equals either $\mathfrak{p}_{\alpha_{\mathfrak{p}}}$
(when $\mathrm{char}(W(K)/\mathfrak{p}) = 0$) or $\mathfrak{p}_{\alpha_{\mathfrak{p}}, p}$ for a
unique odd prime $p$ (when $\mathrm{char}(W(K)/\mathfrak{p}) = p$, in which case $\mathfrak{p}$ is
maximal). -/
theorem prime_dichotomy_of_two_notMem (𝔭 : Ideal (WittRing K)) [𝔭.IsPrime]
    (h2 : (2 : WittRing K) ∉ 𝔭) :
    (𝔭 = orderingPrimeIdeal (orderingOfPrimeIdeal 𝔭 h2) ∧ CharZero (WittRing K ⧸ 𝔭)) ∨
      ∃! p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧
        𝔭 = orderingModPrimeIdeal (orderingOfPrimeIdeal 𝔭 h2) p ∧
        CharP (WittRing K ⧸ 𝔭) p ∧ 𝔭.IsMaximal := by
  set α := orderingOfPrimeIdeal 𝔭 h2
  have hker_le : RingHom.ker (orderingSignature α) ≤ 𝔭 :=
    orderingPrimeIdeal_orderingOfPrimeIdeal_le 𝔭 h2
  have hsurj : Function.Surjective (orderingSignature α) := orderingSignature_surjective α
  let J : Ideal ℤ := Ideal.map (orderingSignature α) 𝔭
  have hcomapJ : Ideal.comap (orderingSignature α) J = 𝔭 := by
    ext x
    simp only [J, Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurj]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hsub : x - y ∈ RingHom.ker (orderingSignature α) := by
      rw [RingHom.mem_ker, map_sub, hyx, sub_self]
    simpa using 𝔭.add_mem hy (hker_le hsub)
  have hJ_prime : J.IsPrime := by
    refine ⟨fun htop ↦ Ideal.IsPrime.ne_top (I := 𝔭) ‹_› ?_, fun {a b} hab ↦ ?_⟩
    · rw [← hcomapJ, htop]; exact Ideal.comap_top
    · obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
      have hxy : x * y ∈ 𝔭 := by rw [← hcomapJ, Ideal.mem_comap, map_mul]; exact hab
      exact (Ideal.IsPrime.mem_or_mem ‹_› hxy).imp
        (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)
  by_cases hJ0 : J = ⊥
  · left
    have hp_eq : 𝔭 = orderingPrimeIdeal α := by
      rw [← hcomapJ, hJ0, orderingPrimeIdeal_def, RingHom.ker_eq_comap_bot]
    refine ⟨hp_eq, charZero_of_inj_zero fun n hn ↦ ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem, hp_eq,
      mem_orderingPrimeIdeal_iff, map_natCast] at hn
    exact Int.ofNat_eq_zero.mp hn
  · right
    obtain ⟨g, hJ_span⟩ := Submodule.IsPrincipal.principal J
    change J = Ideal.span {g} at hJ_span
    have hg0 : g ≠ 0 := fun hg0 ↦ hJ0 (by rw [hJ_span, hg0, Ideal.span_singleton_eq_bot])
    have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp (hJ_span ▸ hJ_prime)
    let p : ℕ := g.natAbs
    have hp_prime : Nat.Prime p :=
      Nat.prime_iff_prime_int.mpr ((Int.associated_natAbs g).prime_iff.mp hg_prime)
    have hspan_p : J = Ideal.span {(p : ℤ)} := by
      rw [hJ_span, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
    have hp_eq : 𝔭 = orderingModPrimeIdeal α p := by rw [← hcomapJ, hspan_p]; rfl
    have hp_ne2 : p ≠ 2 := fun hp2 ↦ h2 <| by
      rw [hp_eq, hp2, orderingModPrimeIdeal_two]; exact two_mem_fundamentalIdeal
    have hchar_of_eq {q : ℕ} (hq : 𝔭 = orderingModPrimeIdeal α q) : CharP (WittRing K ⧸ 𝔭) q :=
      ⟨fun n ↦ by
        rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem, hq,
          mem_orderingModPrimeIdeal_iff, map_natCast, Int.natCast_dvd_natCast]⟩
    have hchar : CharP (WittRing K ⧸ 𝔭) p := hchar_of_eq hp_eq
    exact ⟨p, ⟨hp_prime, hp_ne2, hp_eq, hchar, hp_eq ▸ isMaximal_orderingModPrimeIdeal α hp_prime⟩,
      fun q ⟨_, _, hq_eq, _, _⟩ ↦ CharP.eq (WittRing K ⧸ 𝔭) (hchar_of_eq hq_eq) hchar⟩

/-- $2 \notin \mathfrak{p}_\alpha$ for every $\alpha \in \mathrm{Sper}(K)$. -/
theorem two_notMem_orderingPrimeIdeal (α : RealSpectrum K) :
    (2 : WittRing K) ∉ orderingPrimeIdeal α := by
  rw [mem_orderingPrimeIdeal_iff, map_ofNat]; decide

/-- The quotient $W(K) / \mathfrak{p}_\alpha$ has characteristic zero for every
$\alpha \in \mathrm{Sper}(K)$. -/
instance charZero_quotient_orderingPrimeIdeal (α : RealSpectrum K) :
    CharZero (WittRing K ⧸ orderingPrimeIdeal α) :=
  charZero_of_inj_zero fun n hn ↦ by
    rw [← map_natCast (Ideal.Quotient.mk (orderingPrimeIdeal α)),
      Ideal.Quotient.eq_zero_iff_mem, mem_orderingPrimeIdeal_iff, map_natCast] at hn
    exact Int.ofNat_eq_zero.mp hn

/-- Recovering the ordering from its kernel: $\alpha_{\mathfrak{p}_\alpha} = \alpha$. -/
@[simp]
theorem orderingOfPrimeIdeal_orderingPrimeIdeal (α : RealSpectrum K)
    (h2 : (2 : WittRing K) ∉ orderingPrimeIdeal α := two_notMem_orderingPrimeIdeal α) :
    orderingOfPrimeIdeal (orderingPrimeIdeal α) h2 = α := by
  ext a; by_cases ha0 : a = 0
  · subst ha0; simp [zero_mem]
  · let ua : Kˣ := Units.mk0 a ha0
    change (ua : K) ∈ _ ↔ (ua : K) ∈ α
    rw [unit_mem_orderingOfPrimeIdeal_iff, mem_orderingPrimeIdeal_iff, map_sub, map_one,
      sub_eq_zero]
    rcases α.mem_or_neg_mem (ua : K) with hmem | hnmem
    · rw [orderingSignature_rankOne_of_mem α hmem]; exact ⟨fun _ ↦ hmem, fun _ ↦ rfl⟩
    · rw [orderingSignature_rankOne_of_neg_mem α hnmem]
      exact ⟨fun h ↦ absurd h (by decide),
        fun h ↦ absurd (α.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem h hnmem) ua.ne_zero⟩

/-- For a prime ideal $\mathfrak{p}$ of `WittRing K` with `CharZero (WittRing K ⧸ 𝔭)`,
$2 \notin \mathfrak{p}$. -/
theorem two_notMem_of_charZero_quotient (𝔭 : Ideal (WittRing K))
    [CharZero (WittRing K ⧸ 𝔭)] : (2 : WittRing K) ∉ 𝔭 := fun h2 ↦ by
  have h0 : ((2 : ℕ) : WittRing K ⧸ 𝔭) = (0 : ℕ) := by
    rw [Nat.cast_zero, ← map_natCast (Ideal.Quotient.mk 𝔭), Nat.cast_ofNat,
      Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  exact absurd (Nat.cast_injective h0) (by decide)

variable (K) in
/-- **Lorenz–Leicht & Harrison Classification, Part (4a)**: canonical equivalence between the real
spectrum $\mathrm{Sper}(K)$ and the prime ideals of `WittRing K` of residue characteristic $0$. -/
noncomputable def realSpectrumEquivCharZeroPrime :
    RealSpectrum K ≃ {𝔭 : Ideal (WittRing K) // 𝔭.IsPrime ∧ CharZero (WittRing K ⧸ 𝔭)} where
  toFun α := ⟨orderingPrimeIdeal α, inferInstance, inferInstance⟩
  invFun 𝔭 :=
    let _ := 𝔭.property.1; let _ := 𝔭.property.2
    orderingOfPrimeIdeal 𝔭.val (two_notMem_of_charZero_quotient 𝔭.val)
  left_inv α := orderingOfPrimeIdeal_orderingPrimeIdeal α _
  right_inv := by
    rintro ⟨𝔭, hprime, hchar⟩
    apply Subtype.ext; dsimp only
    rcases prime_dichotomy_of_two_notMem 𝔭 (two_notMem_of_charZero_quotient 𝔭) with
      ⟨hp_eq, _⟩ | ⟨p, ⟨hp_prime, _, _, hchar_p, _⟩, _⟩
    · exact hp_eq.symm
    · exfalso; let _ := hchar
      have hp0 : ((p : ℕ) : WittRing K ⧸ 𝔭) = (0 : ℕ) := by
        rw [Nat.cast_zero]; exact @CharP.cast_eq_zero _ _ p hchar_p
      exact hp_prime.ne_zero (Nat.cast_injective hp0)

variable (K) in
/-- Definitional expansion of `TauCeti.WittRing.realSpectrumEquivCharZeroPrime`. -/
theorem realSpectrumEquivCharZeroPrime_def (α : RealSpectrum K) :
    realSpectrumEquivCharZeroPrime K α =
      ⟨orderingPrimeIdeal α, isPrime_orderingPrimeIdeal α,
        charZero_quotient_orderingPrimeIdeal α⟩ := rfl

/-- The underlying prime ideal of `realSpectrumEquivCharZeroPrime K α` is
`orderingPrimeIdeal α`. -/
@[simp, grind =]
theorem realSpectrumEquivCharZeroPrime_apply (α : RealSpectrum K) :
    (realSpectrumEquivCharZeroPrime K α).val = orderingPrimeIdeal α := rfl

/-- The inverse `(realSpectrumEquivCharZeroPrime K).symm` sends a characteristic-zero prime ideal
$\mathfrak{p}$ of `WittRing K` to `orderingOfPrimeIdeal 𝔭`. -/
@[simp, grind =]
theorem realSpectrumEquivCharZeroPrime_symm_apply
    (𝔭 : {𝔭 : Ideal (WittRing K) // 𝔭.IsPrime ∧ CharZero (WittRing K ⧸ 𝔭)}) :
    (realSpectrumEquivCharZeroPrime K).symm 𝔭 =
      @orderingOfPrimeIdeal K _ _ 𝔭.val 𝔭.property.1
          (@two_notMem_of_charZero_quotient K _ _ 𝔭.val 𝔭.property.2) :=
  rfl

/-- Distinct orderings have incomparable signature kernels:
$\mathfrak{p}_\alpha \le \mathfrak{p}_\beta \iff \alpha = \beta$. -/
@[simp]
theorem orderingPrimeIdeal_le_iff {α β : RealSpectrum K} :
    orderingPrimeIdeal α ≤ orderingPrimeIdeal β ↔ α = β := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  ext a; by_cases ha0 : a = 0
  · subst ha0; simp [zero_mem]
  · let ua : Kˣ := Units.mk0 a ha0
    change (ua : K) ∈ α ↔ (ua : K) ∈ β
    have hmem_iff (γ : RealSpectrum K) (u : Kˣ) :
        (u : K) ∈ γ ↔ wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ u⟩) - 1 ∈
          orderingPrimeIdeal γ := by
      conv_lhs => rw [← orderingOfPrimeIdeal_orderingPrimeIdeal γ]
      exact unit_mem_orderingOfPrimeIdeal_iff
    refine ⟨fun ha ↦ (hmem_iff β ua).mpr (hle ((hmem_iff α ua).mp ha)), fun hb ↦ ?_⟩
    by_contra hna
    have hneg_a : ((-ua : Kˣ) : K) ∈ α :=
      by simpa using (α.mem_or_neg_mem (ua : K)).resolve_left hna
    have hneg_β : ((-ua : Kˣ) : K) ∈ β :=
      (hmem_iff β (-ua)).mpr (hle ((hmem_iff α (-ua)).mp hneg_a))
    exact ua.ne_zero
      (β.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hb (by simpa using hneg_β))

/-- **Lorenz–Leicht & Harrison Classification, Part (4b)**: over a formally real field $K$
(`IsFormallyReal K`), the minimal prime ideals of `WittRing K` are precisely the ordering signature
kernels $\{\mathfrak{p}_\alpha \mid \alpha \in \mathrm{Sper}(K)\}$. -/
theorem mem_minimalPrimes_iff [IsFormallyReal K] {𝔭 : Ideal (WittRing K)} :
    𝔭 ∈ minimalPrimes (WittRing K) ↔ ∃ α : RealSpectrum K, 𝔭 = orderingPrimeIdeal α := by
  rw [minimalPrimes_eq_minimals, Set.mem_ofPred_eq]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have : 𝔭.IsPrime := hmin.prop
    by_cases h2 : (2 : WittRing K) ∈ 𝔭
    · obtain ⟨α₀⟩ := RealSpectrum.nonempty_iff_isSemireal.mpr
        (Field.isFormallyReal_iff_isSemireal.mp ‹_›)
      have hle : orderingPrimeIdeal α₀ ≤ 𝔭 := by
        rw [(two_mem_prime_iff 𝔭).mp h2, ← orderingModPrimeIdeal_two α₀]
        exact orderingPrimeIdeal_le_orderingModPrimeIdeal α₀ 2
      exact ⟨α₀, (hmin.eq_of_le (isPrime_orderingPrimeIdeal α₀) hle).symm⟩
    · exact ⟨orderingOfPrimeIdeal 𝔭 h2,
        (hmin.eq_of_le (isPrime_orderingPrimeIdeal _)
          (orderingPrimeIdeal_orderingOfPrimeIdeal_le 𝔭 h2)).symm⟩
  · rintro ⟨α, rfl⟩
    refine ⟨isPrime_orderingPrimeIdeal α, fun 𝔮 hq_prime hle ↦ ?_⟩
    have : 𝔮.IsPrime := hq_prime
    have h2q : (2 : WittRing K) ∉ 𝔮 := fun h2 ↦ two_notMem_orderingPrimeIdeal α (hle h2)
    have hα_eq : orderingOfPrimeIdeal 𝔮 h2q = α := orderingPrimeIdeal_le_iff.mp
      ((orderingPrimeIdeal_orderingOfPrimeIdeal_le 𝔮 h2q).trans hle)
    exact hα_eq ▸ orderingPrimeIdeal_orderingOfPrimeIdeal_le 𝔮 h2q

end HarrisonPrimeClassification

end TauCeti.WittRing
