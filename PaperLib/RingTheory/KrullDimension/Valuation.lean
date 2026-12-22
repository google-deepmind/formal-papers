module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Ideal
public import TauCeti.RingTheory.Catenary

import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Valuation Spectra, Polynomials over Valuation Domains, and Seidenberg's Domain

This module formalizes Krull dimension and catenarity for commutative rings with total divisibility
(`PreValuationRing`), prime-fiber rigidity and univariate polynomial Krull dimension over arbitrary
valuation domains (`ValuationRing`), the local pullback (`D + M`) subring construction
(`IsLocalRing.residuePullbackSubring`), and Seidenberg's non-Noetherian one-dimensional local
domain (`ValuationRing.seidenbergSubring`) attaining `ringKrullDim A[X] = 2 * ringKrullDim A + 1`:

* **`D + M` pullback subrings**: `PreValuationRing R` models total divisibility and
  `ValuationRing V` models valuation domains. For local `T` and
  `D : Subring (IsLocalRing.ResidueField T)`, `IsLocalRing.residuePullbackSubring D` is
  `(IsLocalRing.residue T)⁻¹(D)`; over a field `k`, `ValuationRing.seidenbergSubring k` and
  `ValuationRing.seidenbergMaximalIdeal k` realize `k + X (RatFunc k)⟦X⟧` and its conductor ideal.
* **Valuation spectra and catenarity**: in `[LinearOrder α] [Nonempty α]`,
  `Order.krullDim α = n ↔ ENat.card α = n + 1` (`↔ Finite α ∧ Nat.card α = n + 1`), and finite
  linear orders are catenary. For `[CommRing R] [PreValuationRing R] [Nontrivial R]`, `nilradical R`
  is the unique minimal prime, `ringKrullDim R = n ↔ ENat.card (PrimeSpectrum R) = n + 1`, and
  `TauCeti.Excellence.IsCatenary R ↔ FiniteRingKrullDim R` (`↔ ringKrullDim R < ⊤`).
* **Polynomials over valuation domains**: over any valuation domain `V` (not assumed Noetherian),
  nonzero polynomials admit primitive-monomial factorizations, strict chains in `PrimeSpectrum V[X]`
  have at most one vertical step, every prime `Q` over `p` satisfies `(Q = p V[X] ∧ Q.height =
  p.height) ∨ (p V[X] < Q ∧ Q.height = p.height + 1)`, and `ringKrullDim V[X] = ringKrullDim V + 1`.
* **Seidenberg's domain**: over any field `k`, `A_k := ValuationRing.seidenbergSubring k` is a
  one-dimensional local domain (`A_k ⧸ m ≃+* k`) that is neither a valuation domain nor Noetherian,
  and `⊥ < ker φ < m A_k[X] < m A_k[X] ⊔ (X)` gives `ringKrullDim A_k[X] = 3 = 2 * dim A_k + 1`.

## Main declarations

* `IsLocalRing.residuePullbackSubring`, `ValuationRing.seidenbergSubring`,
  `ValuationRing.seidenbergMaximalIdeal`, `ValuationRing.seidenbergQuotientEquiv`,
  `ValuationRing.seidenbergEvalHom`.
* `Order.krullDim_fin`, `Order.krullDim_of_finite`, `Order.krullDim_eq_top_of_infinite`,
  `Order.krullDim_eq_natCast_iff_enatCard_eq`,
  `Order.krullDim_eq_natCast_iff_finite_and_natCard_eq`, `Order.isCatenary_of_finite`.
* `PreValuationRing.le_total_ideal`, `PreValuationRing.isPrime_nilradical`,
  `PreValuationRing.minimalPrimes_eq_singleton_nilradical`,
  `PreValuationRing.ringKrullDim_eq_natCast_iff_enatCard_eq`,
  `PreValuationRing.isCatenary_iff_finiteRingKrullDim`.
* `ValuationRing.exists_eq_C_mul_and_coeff_eq_one`, `ValuationRing.eq_of_comap_C_eq_of_ltSeries`,
  `ValuationRing.eq_map_C_and_height_eq_or_lt_and_height_eq_add_one`,
  `ValuationRing.ringKrullDim_polynomial`, `ValuationRing.ringKrullDim_seidenbergSubring`,
  `ValuationRing.ringKrullDim_polynomial_seidenbergSubring`.
-/

public section

/-! ### Pullback (`D + M`) subrings of local rings -/

namespace IsLocalRing
variable {T : Type*} [CommRing T] [IsLocalRing T]

/-- The pullback subring `(IsLocalRing.residue T)⁻¹(D)` of a local commutative ring `T`. -/
def residuePullbackSubring (D : Subring (IsLocalRing.ResidueField T)) : Subring T :=
  D.comap (IsLocalRing.residue T)

/-- Definitional unfolding of `IsLocalRing.residuePullbackSubring`. -/
theorem residuePullbackSubring_def (D : Subring (IsLocalRing.ResidueField T)) :
    residuePullbackSubring D = D.comap (IsLocalRing.residue T) := by rfl

/-- Membership characterization for `IsLocalRing.residuePullbackSubring D`: `f` lies in the
pullback subring iff its residue class `IsLocalRing.residue T f` lies in `D`. -/
@[simp, grind =] theorem mem_residuePullbackSubring_iff
    {D : Subring (IsLocalRing.ResidueField T)} {f : T} :
    f ∈ residuePullbackSubring D ↔ IsLocalRing.residue T f ∈ D := by rfl

/-- Every element of `maximalIdeal T` belongs to `IsLocalRing.residuePullbackSubring D`. -/
theorem mem_residuePullbackSubring_of_mem_maximalIdeal
    {D : Subring (IsLocalRing.ResidueField T)} {f : T} (hf : f ∈ IsLocalRing.maximalIdeal T) :
    f ∈ residuePullbackSubring D := by
  rw [mem_residuePullbackSubring_iff, (IsLocalRing.residue_eq_zero_iff f).mpr hf]; exact D.zero_mem

/-- The maximal ideal of `T` is contained in `IsLocalRing.residuePullbackSubring D`. -/
theorem maximalIdeal_subset_residuePullbackSubring (D : Subring (IsLocalRing.ResidueField T)) :
    (IsLocalRing.maximalIdeal T : Set T) ⊆ residuePullbackSubring D :=
  fun _ hf ↦ mem_residuePullbackSubring_of_mem_maximalIdeal hf

end IsLocalRing

/-! ### Krull dimension and catenarity of linear orders -/

namespace Order
private theorem natCast_le_krullDim_of_card_eq {α : Type*} [LinearOrder α] {s : Finset α} {n : ℕ}
    (hs : s.card = n + 1) : (n : WithBot ℕ∞) ≤ krullDim α :=
  let e := s.orderEmbOfFin hs
  le_iSup (fun l : LTSeries α ↦ (l.length : WithBot ℕ∞))
    ⟨n, e, fun _ ↦ e.strictMono Fin.castSucc_lt_succ⟩

/-- The order Krull dimension of `Fin (n + 1)` equals `n`. -/
@[simp] theorem krullDim_fin (n : ℕ) : krullDim (Fin (n + 1)) = n := by
  refine le_antisymm (iSup_le fun s ↦ ?_) (natCast_le_krullDim_of_card_eq (s := .univ) (by simp))
  have hcard := Fintype.card_le_of_injective s s.strictMono.injective
  simp only [Fintype.card_fin] at hcard
  exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))

/-- The order Krull dimension of a finite nonempty linear order `α` equals `Nat.card α - 1`. -/
theorem krullDim_of_finite {α : Type*} [LinearOrder α] [Finite α] [Nonempty α] :
    krullDim α = ((Nat.card α - 1 : ℕ) : WithBot ℕ∞) := by
  cases nonempty_fintype α
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm (iSup_le fun s ↦ ?_)
    (natCast_le_krullDim_of_card_eq (s := Finset.univ) (by simp; omega))
  have hcard := Fintype.card_le_of_injective s s.strictMono.injective
  simp only [Fintype.card_fin] at hcard
  exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))

/-- Every infinite linear order has infinite order Krull dimension (`⊤`). -/
theorem krullDim_eq_top_of_infinite {α : Type*} [LinearOrder α] [Infinite α] : krullDim α = ⊤ := by
  rw [ENat.WithBot.eq_top_iff_forall_ge]; intro n
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
  exact natCast_le_krullDim_of_card_eq hs

/-- A nonempty linear order `α` has `krullDim α = n` iff `Finite α ∧ Nat.card α = n + 1`. -/
theorem krullDim_eq_natCast_iff_finite_and_natCard_eq {α : Type*} [LinearOrder α] [Nonempty α]
    (n : ℕ) : krullDim α = n ↔ Finite α ∧ Nat.card α = n + 1 := by
  by_cases hfin : Finite α
  · have hpos : 0 < Nat.card α := Nat.card_pos
    rw [krullDim_of_finite]
    refine ⟨fun h ↦ ⟨hfin, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩ <;> [norm_cast at h; norm_cast] <;> omega
  · have : Infinite α := not_finite_iff_infinite.mp hfin
    rw [krullDim_eq_top_of_infinite]
    exact ⟨fun h ↦ absurd h.symm (WithBot.coe_inj.not.mpr (ENat.natCast_ne_top n)),
      fun h ↦ (hfin h.1).elim⟩

/-- A nonempty linear order `α` has `krullDim α = n` iff `ENat.card α = n + 1`. -/
theorem krullDim_eq_natCast_iff_enatCard_eq {α : Type*} [LinearOrder α] [Nonempty α] (n : ℕ) :
    krullDim α = n ↔ ENat.card α = n + 1 := by
  rw [krullDim_eq_natCast_iff_finite_and_natCard_eq]
  by_cases hfin : Finite α
  · rw [ENat.card_eq_coe_natCard]
    exact ⟨fun ⟨_, h⟩ ↦ by exact_mod_cast h, fun h ↦ ⟨hfin, by exact_mod_cast h⟩⟩
  · have : Infinite α := not_finite_iff_infinite.mp hfin
    rw [ENat.card_eq_top_of_infinite]
    refine ⟨fun h ↦ (hfin h.1).elim, fun h ↦ ?_⟩
    have htop : (⊤ : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by simpa using h
    exact absurd htop.symm (ENat.natCast_ne_top (n + 1))

/-- Every finite linear order is catenary. -/
instance isCatenary_of_finite {α : Type*} [LinearOrder α] [Finite α] :
    TauCeti.Order.IsCatenary α := by
  rw [TauCeti.Order.isCatenary_iff_krullDim_Icc_add]
  refine ⟨fun a b hab ↦ ?_, fun a b c hab hbc ↦ ?_⟩
  · have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    rw [krullDim_of_finite]; exact WithBot.coe_inj.not.mpr (ENat.natCast_ne_top _)
  · cases nonempty_fintype α
    have : Nonempty (Set.Icc a c) := ⟨⟨a, le_rfl, hab.trans hbc⟩⟩
    have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    have : Nonempty (Set.Icc b c) := ⟨⟨b, le_rfl, hbc⟩⟩
    rw [krullDim_of_finite, krullDim_of_finite, krullDim_of_finite]
    let sab := (Set.Icc a b).toFinset; let sbc := (Set.Icc b c).toFinset
    let sac := (Set.Icc a c).toFinset
    have hunion : sab ∪ sbc = sac := by
      ext x; simp only [sab, sbc, sac, Finset.mem_union, Set.mem_toFinset, Set.mem_Icc]
      rcases le_total x b with hxb | hbx <;> grind
    have hinter : sab ∩ sbc = {b} := by
      ext x; simp only [sab, sbc, Finset.mem_inter, Set.mem_toFinset, Set.mem_Icc,
        Finset.mem_singleton]; grind
    have hcard := Finset.card_union_add_card_inter sab sbc
    rw [hunion, hinter, Finset.card_singleton] at hcard
    have h1 : 1 ≤ sab.card := Finset.one_le_card.mpr ⟨a, by simp [sab, hab]⟩
    have h2 : 1 ≤ sbc.card := Finset.one_le_card.mpr ⟨b, by simp [sbc, hbc]⟩
    simp only [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    simp only [sab, sbc, sac] at hcard h1 h2; norm_cast; omega

end Order

/-! ### Linearly ordered valuation spectra and catenarity criterion -/

namespace PreValuationRing
section Total
variable (R : Type*) [CommRing R] [PreValuationRing R]

/-- In a commutative ring `R` with total divisibility, `Ideal R` is totally ordered. -/
theorem le_total_ideal : Std.Total (α := Ideal R) (· ≤ ·) :=
  PreValuationRing.iff_ideal_total.mp inferInstance

/-- In a commutative ring `R` with total divisibility, `PrimeSpectrum R` is totally ordered. -/
instance instTotalPrimeSpectrum : Std.Total (α := PrimeSpectrum R) (· ≤ ·) :=
  ⟨fun p q ↦ (le_total_ideal R).total p.asIdeal q.asIdeal⟩

@[instance_reducible]
private noncomputable def primeSpectrumLinearOrder : LinearOrder (PrimeSpectrum R) :=
  { (inferInstance : PartialOrder (PrimeSpectrum R)) with
    le_total := (instTotalPrimeSpectrum R).total, toDecidableLE := Classical.decRel _ }

end Total
section Nontrivial
variable {R : Type*} [CommRing R] [PreValuationRing R] [Nontrivial R]

/-- In a nontrivial commutative ring `R` with total divisibility, `nilradical R` is prime. -/
instance isPrime_nilradical : (nilradical R).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    exact hm.ne_top (eq_top_iff.mpr (htop ▸ nilradical_le_prime m))
  · by_contra! hnot; rcases hnot with ⟨hx, hy⟩
    rw [nilradical_eq_sInf, Ideal.mem_sInf] at hx hy; push Not at hx hy
    obtain ⟨p₀, hp₀, hxp₀⟩ := hx; obtain ⟨p₁, hp₁, hyp₁⟩ := hy
    have : p₀.IsPrime := hp₀; have : p₁.IsPrime := hp₁
    rcases (le_total_ideal R).total p₀ p₁ with hle | hle
    · exact (hp₀.mul_mem_iff_mem_or_mem.mp (nilradical_le_prime p₀ hxy)).elim hxp₀ (hyp₁ <| hle ·)
    · exact (hp₁.mul_mem_iff_mem_or_mem.mp (nilradical_le_prime p₁ hxy)).elim (hxp₀ <| hle ·) hyp₁

variable (R) in
/-- In a nontrivial `PreValuationRing`, `nilradical R` is the unique minimal prime ideal of `R`. -/
@[simp] theorem minimalPrimes_eq_singleton_nilradical : minimalPrimes R = {nilradical R} := by
  ext p; simp only [minimalPrimes_eq_minimals, Set.mem_ofPred_eq, Set.mem_singleton_iff, Minimal]
  exact ⟨fun ⟨hp, hmin⟩ ↦ le_antisymm
      (hmin inferInstance (@nilradical_le_prime _ _ p hp)) (@nilradical_le_prime _ _ p hp),
    fun h ↦ h ▸ ⟨inferInstance, fun q hq _ ↦ @nilradical_le_prime _ _ q hq⟩⟩

/-- Every prime ideal of a nontrivial `PreValuationRing` lies between `nilradical R` and
`IsLocalRing.maximalIdeal R`. -/
theorem nilradical_le_and_le_maximalIdeal (p : Ideal R) [p.IsPrime] :
    nilradical R ≤ p ∧ p ≤ IsLocalRing.maximalIdeal R :=
  ⟨nilradical_le_prime p, IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)⟩

variable (R)
/-- For nontrivial `R` with `[PreValuationRing R]`, `ringKrullDim R = n` iff
`Finite (PrimeSpectrum R) ∧ Nat.card (PrimeSpectrum R) = n + 1`. -/
theorem ringKrullDim_eq_natCast_iff_finite_and_natCard_eq (n : ℕ) :
    ringKrullDim R = n ↔ Finite (PrimeSpectrum R) ∧ Nat.card (PrimeSpectrum R) = n + 1 :=
  @Order.krullDim_eq_natCast_iff_finite_and_natCard_eq _ (primeSpectrumLinearOrder R)
    inferInstance n

/-- For nontrivial `R` with `[PreValuationRing R]`, `ringKrullDim R = n` iff
`ENat.card (PrimeSpectrum R) = n + 1`. -/
theorem ringKrullDim_eq_natCast_iff_enatCard_eq (n : ℕ) :
    ringKrullDim R = n ↔ ENat.card (PrimeSpectrum R) = n + 1 :=
  @Order.krullDim_eq_natCast_iff_enatCard_eq _ (primeSpectrumLinearOrder R) inferInstance n

/-- A nontrivial `PreValuationRing` has finite Krull dimension iff `PrimeSpectrum R` is finite. -/
theorem finiteRingKrullDim_iff_finite_primeSpectrum :
    FiniteRingKrullDim R ↔ Finite (PrimeSpectrum R) := by
  refine ⟨fun _ ↦ ?_, fun hfin ↦ FiniteRingKrullDim.of_ringKrullDim_eq_natCast
    (@Order.krullDim_of_finite _ (primeSpectrumLinearOrder R) hfin inferInstance)⟩
  by_contra hinf
  exact ringKrullDim_ne_top (@Order.krullDim_eq_top_of_infinite _ (primeSpectrumLinearOrder R)
    (not_finite_iff_infinite.mp hinf))

/-- **Catenarity criterion**: a nontrivial `PreValuationRing` is catenary iff
`FiniteRingKrullDim R`. -/
theorem isCatenary_iff_finiteRingKrullDim :
    TauCeti.Excellence.IsCatenary R ↔ FiniteRingKrullDim R := by
  rw [finiteRingKrullDim_iff_finite_primeSpectrum]
  refine ⟨fun hcat ↦ ?_, fun hfin ↦ @Order.isCatenary_of_finite _ (primeSpectrumLinearOrder R) hfin⟩
  let p₀ : PrimeSpectrum R := ⟨nilradical R, inferInstance⟩
  let m : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hIcc : Order.krullDim (Set.Icc p₀ m) ≠ ⊤ :=
    (TauCeti.Order.isCatenary_iff_krullDim_Icc_add.mp hcat).1 p₀ m
      (nilradical_le_and_le_maximalIdeal m.asIdeal).1
  let e : PrimeSpectrum R ≃o Set.Icc p₀ m :=
    { toFun p := ⟨p, (nilradical_le_and_le_maximalIdeal p.asIdeal).1,
        (nilradical_le_and_le_maximalIdeal p.asIdeal).2⟩
      invFun q := q.val, left_inv _ := rfl, right_inv _ := rfl, map_rel_iff' := Iff.rfl }
  have hne_top : ringKrullDim R ≠ ⊤ := by
    rw [ringKrullDim, Order.krullDim_eq_of_orderIso e]; exact hIcc
  have : FiniteRingKrullDim R := finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance, hne_top⟩
  exact (finiteRingKrullDim_iff_finite_primeSpectrum R).mp this

/-- A nontrivial `R` with `[PreValuationRing R]` is catenary iff `ringKrullDim R < ⊤`. -/
theorem isCatenary_iff_ringKrullDim_lt_top :
    TauCeti.Excellence.IsCatenary R ↔ ringKrullDim R < ⊤ := by
  rw [isCatenary_iff_finiteRingKrullDim, finiteRingKrullDim_iff_ne_bot_and_top, lt_top_iff_ne_top]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Order.krullDim_ne_bot_iff.mpr inferInstance, h⟩⟩

/-- A nontrivial `R` with `[PreValuationRing R]` is catenary iff `ringKrullDim R ≠ ⊤`. -/
theorem isCatenary_iff_ringKrullDim_ne_top :
    TauCeti.Excellence.IsCatenary R ↔ ringKrullDim R ≠ ⊤ := by
  rw [isCatenary_iff_ringKrullDim_lt_top, lt_top_iff_ne_top]

end Nontrivial
end PreValuationRing

/-! ### Prime fibers and Krull dimension of polynomial rings over valuation domains -/

namespace ValuationRing
open Polynomial

section PolynomialFiber
variable {R : Type*} [CommRing R]

private theorem isPrime_map_C_aux (p : Ideal R) [p.IsPrime] : (p.map (C : R →+* R[X])).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp (Ideal.isDomain_map_C_quotient ‹p.IsPrime›)

private theorem comap_C_map_C_aux (I : Ideal R) : (I.map (C : R →+* R[X])).comap C = I := by
  ext a; simp only [Ideal.mem_comap, Ideal.mem_map_C_iff, coeff_C]
  exact ⟨fun h ↦ by simpa using h 0, fun ha n ↦ by split_ifs <;> simp [ha]⟩

/-- **Vertical fiber rigidity**: over any commutative ring `R`, if `P < Q` are prime ideals of
`R[X]` with `P.comap C = Q.comap C`, then `P = (P.comap C).map C`. -/
theorem eq_map_C_comap_of_lt_of_comap_C_eq {P Q : Ideal R[X]} [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) (hcomap : P.comap C = Q.comap C) : P = (P.comap C).map C := by
  let p : Ideal R := P.comap C
  have hp : p.IsPrime := Ideal.IsPrime.comap C
  rcases (Ideal.map_comap_le : p.map C ≤ P).eq_or_lt with hEq | hlt
  · exact hEq.symm
  exfalso
  let pSpec : PrimeSpectrum R := ⟨p, hp⟩
  have hfib : Order.krullDim (PrimeSpectrum.comap (C : R →+* R[X]) ⁻¹' {pSpec}) ≤ (1 : ℕ) := by
    rw [show (C : R →+* R[X]) = algebraMap R R[X] from rfl,
      Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R R[X] pSpec),
      ← ringKrullDim,
      ← ringKrullDim_eq_of_ringEquiv (polyEquivTensor R pSpec.asIdeal.ResidueField).toRingEquiv,
      ← Ring.krullDimLE_iff]
    infer_instance
  let s : LTSeries (PrimeSpectrum.comap (C : R →+* R[X]) ⁻¹' {pSpec}) :=
    ⟨2, ![⟨⟨p.map C, isPrime_map_C_aux p⟩, PrimeSpectrum.ext (comap_C_map_C_aux p)⟩,
        ⟨⟨P, ‹_›⟩, rfl⟩, ⟨⟨Q, ‹_›⟩, PrimeSpectrum.ext hcomap.symm⟩], fun i ↦ by
      fin_cases i <;> [exact hlt; exact hPQ]⟩
  have hbad : (2 : WithBot ℕ∞) ≤ (1 : ℕ) := (Order.LTSeries.length_le_krullDim s).trans hfib
  norm_cast at hbad

/-- Over any commutative ring `R`, if `P < Q` in `PrimeSpectrum R[X]` contract to the same prime of
`R`, then every prime `Q' < P` contracts strictly below `P ∩ R`. -/
theorem comap_C_lt_of_lt_of_lt_of_comap_C_eq {Q' P Q : PrimeSpectrum R[X]}
    (hQ'P : Q' < P) (hPQ : P < Q) (hcomap : P.asIdeal.comap C = Q.asIdeal.comap C) :
    Q'.asIdeal.comap C < P.asIdeal.comap C := by
  refine (Ideal.comap_mono hQ'P.le).lt_of_ne fun hEq ↦ ?_
  have hP := eq_map_C_comap_of_lt_of_comap_C_eq hPQ hcomap
  have hPQ' : P ≤ Q' := by change P.asIdeal ≤ Q'.asIdeal; rw [hP, ← hEq]; exact Ideal.map_comap_le
  exact (hQ'P.trans_le hPQ').false

end PolynomialFiber
section PolynomialValuation
variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- **Primitive-monomial factorization**: every nonzero `f ∈ V[X]` over a valuation domain `V`
factors as `f = C c * f₀` where `c ≠ 0` divides every coefficient of `f` and `f₀` has some
coefficient equal to `1`. -/
theorem exists_eq_C_mul_and_coeff_eq_one {f : V[X]} (hf : f ≠ 0) :
    ∃ (c : V) (f₀ : V[X]), c ≠ 0 ∧ f = C c * f₀ ∧ (∀ n, c ∣ f.coeff n) ∧ ∃ j, f₀.coeff j = 1 := by
  obtain ⟨j, hj, hdiv⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd
    (Polynomial.support_nonempty.mpr hf) (fun i ↦ f.coeff i)
  let c := f.coeff j
  have hc : c ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hdiv_all (n : ℕ) : c ∣ f.coeff n :=
    if hn : n ∈ f.support then hdiv n hn else (Polynomial.notMem_support_iff.mp hn) ▸ dvd_zero c
  let f₀ : V[X] := ∑ i ∈ f.support, monomial i (hdiv_all i).choose
  have hcoeff (n : ℕ) : f₀.coeff n = if n ∈ f.support then (hdiv_all n).choose else 0 := by
    simp [f₀, Finsupp.single_apply]
  refine ⟨c, f₀, hc, ?_, hdiv_all, j, ?_⟩
  · ext n; rw [coeff_C_mul, hcoeff]
    by_cases hn : n ∈ f.support
    · rw [ite_eq_left hn, ← (hdiv_all n).choose_spec]
    · rw [ite_eq_right hn, mul_zero, Polynomial.notMem_support_iff.mp hn]
  · rw [hcoeff, ite_eq_left hj]
    exact mul_left_cancel₀ hc ((hdiv_all j).choose_spec.symm.trans (mul_one c).symm)

/-- Over a valuation domain `V`, any prime `P` of `V[X]` with `P ≤ q.map C` (`q ≠ ⊤`) satisfies
`P = (P.comap C).map C`. -/
theorem eq_map_C_comap_of_le_map_C {P : Ideal V[X]} [P.IsPrime] {q : Ideal V} (hq : q ≠ ⊤)
    (hPq : P ≤ q.map C) : P = (P.comap C).map C := by
  refine le_antisymm (fun g hg ↦ ?_) Ideal.map_comap_le
  rcases eq_or_ne g 0 with rfl | hg0
  · exact Ideal.zero_mem _
  obtain ⟨c, g₀, _, hgf, _, j, hj1⟩ := exists_eq_C_mul_and_coeff_eq_one hg0
  rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› (hgf ▸ hg) with hcP | hg₀P
  · exact hgf ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C hcP)
  · exact (hq ((Ideal.eq_top_iff_one q).mpr (hj1 ▸ Ideal.mem_map_C_iff.mp (hPq hg₀P) j))).elim

/-- **At most one vertical step across any strict chain**: in `s : LTSeries (PrimeSpectrum V[X])`,
at most one index `i : Fin s.length` satisfies `(s i.castSucc) ∩ V = (s i.succ) ∩ V`. -/
theorem eq_of_comap_C_eq_of_ltSeries (s : LTSeries (PrimeSpectrum V[X])) (i j : Fin s.length)
    (hi : (s i.castSucc).asIdeal.comap C = (s i.succ).asIdeal.comap C)
    (hj : (s j.castSucc).asIdeal.comap C = (s j.succ).asIdeal.comap C) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl | hlt
  · rfl
  exfalso
  have hPi := eq_map_C_comap_of_lt_of_comap_C_eq (s.step i) hi
  have hPj := eq_map_C_comap_of_lt_of_comap_C_eq (s.step j) hj
  have hle_map : (s i.succ).asIdeal ≤ ((s j.castSucc).asIdeal.comap C).map C :=
    hPj ▸ s.monotone (show i.succ ≤ j.castSucc from hlt)
  have hPi_succ := eq_map_C_comap_of_le_map_C (Ideal.IsPrime.comap (f := C)).ne_top hle_map
  exact (s.step i).ne (PrimeSpectrum.ext (by rw [hPi, hi, ← hPi_succ]))

/-- Over a valuation domain `V`, `(p.map Polynomial.C).height = p.height` for any prime `p`. -/
theorem height_map_C (p : Ideal V) [p.IsPrime] : (p.map (C : V →+* V[X])).height = p.height := by
  let Qp : PrimeSpectrum V[X] := ⟨p.map C, isPrime_map_C_aux p⟩
  let pp : PrimeSpectrum V := ⟨p, ‹_›⟩
  rw [show (p.map (C : V →+* V[X])).height = Qp.asIdeal.height from rfl,
    show p.height = pp.asIdeal.height from rfl,
    PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  refine le_antisymm (Order.height_le_iff.mpr fun s hs ↦ ?_)
    (Order.height_le_iff.mpr fun t ht ↦ ?_)
  · have hstrict (i : Fin s.length) :
        PrimeSpectrum.comap C (s i.castSucc) < PrimeSpectrum.comap C (s i.succ) := by
      change (s i.castSucc).asIdeal.comap C < (s i.succ).asIdeal.comap C
      refine (Ideal.comap_mono (s.step i).le).lt_of_ne fun hEq ↦ (s.step i).ne <| PrimeSpectrum.ext
        (by rw [eq_map_C_comap_of_le_map_C (Ideal.IsPrime.ne_top ‹_›)
          ((s.monotone (Fin.le_last i.castSucc)).trans hs), hEq,
          ← eq_map_C_comap_of_le_map_C (Ideal.IsPrime.ne_top ‹_›)
          ((s.monotone (Fin.le_last i.succ)).trans hs)])
    exact Order.length_le_height (p := ⟨s.length, fun k ↦ PrimeSpectrum.comap C (s k), hstrict⟩)
      ((Ideal.comap_mono hs).trans_eq (comap_C_map_C_aux p))
  · let mapSpec : PrimeSpectrum V → PrimeSpectrum V[X] :=
      fun q ↦ ⟨q.asIdeal.map C, isPrime_map_C_aux q.asIdeal⟩
    have hmap_strict : StrictMono mapSpec := fun q₁ q₂ hlt ↦
      (Ideal.map_mono hlt.le).lt_of_ne fun hEq ↦ hlt.ne (PrimeSpectrum.ext
        (by rw [← comap_C_map_C_aux q₁.asIdeal, hEq, comap_C_map_C_aux q₂.asIdeal]))
    simpa using Order.length_le_height (p := t.map mapSpec hmap_strict) (Ideal.map_mono ht)

private theorem orderHeight_le_comap_add_one :
    ∀ (n : ℕ) (x : PrimeSpectrum V[X]) (s : LTSeries (PrimeSpectrum V[X])),
      s.length = n → s.last = x →
        (n : ℕ∞) ≤ Order.height (PrimeSpectrum.comap (C : V →+* V[X]) x) + 1
  | 0, _, _, _, _ => by simp
  | m + 1, x, s, hlen, hlast => by
    let y : PrimeSpectrum V[X] := s.eraseLast.last
    have hyx : y < x := hlast ▸ s.eraseLast_last_rel_last (by omega)
    have hlen_erase : s.eraseLast.length = m := by simp [hlen]
    rcases (Ideal.comap_mono hyx.le : y.asIdeal.comap C ≤ x.asIdeal.comap C).eq_or_lt
      with hEq | hlt
    · have hy_eq : y.asIdeal = (x.asIdeal.comap C).map C :=
        hEq ▸ eq_map_C_comap_of_lt_of_comap_C_eq hyx hEq
      have hy_height : Order.height y = Order.height (PrimeSpectrum.comap (C : V →+* V[X]) x) := by
        have : (x.asIdeal.comap (C : V →+* V[X])).IsPrime := Ideal.IsPrime.comap C
        rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight, hy_eq]
        exact height_map_C (x.asIdeal.comap C)
      have hm : (m : ℕ∞) ≤ Order.height (PrimeSpectrum.comap C x) := by
        rw [← hy_height, ← hlen_erase]; exact Order.length_le_height_last
      rw [Nat.cast_add, Nat.cast_one]; exact add_le_add hm le_rfl
    · have hlt' : PrimeSpectrum.comap C y < PrimeSpectrum.comap C x := hlt
      have hm := (orderHeight_le_comap_add_one m y s.eraseLast hlen_erase rfl).trans
        (Order.height_add_one_le hlt')
      rw [Nat.cast_add, Nat.cast_one]; exact add_le_add hm le_rfl

/-- **Prime height dichotomy over a valuation domain**: for every prime ideal `Q` of `V[X]`
contracting to `p := Q.comap C`, either `Q = p.map C` with `Q.height = p.height`, or `p.map C < Q`
with `Q.height = p.height + 1`. -/
theorem eq_map_C_and_height_eq_or_lt_and_height_eq_add_one (Q : Ideal V[X]) [Q.IsPrime] :
    (Q = (Q.comap C).map C ∧ Q.height = (Q.comap C).height) ∨
      ((Q.comap C).map C < Q ∧ Q.height = (Q.comap C).height + 1) := by
  let p : Ideal V := Q.comap C
  have hp : p.IsPrime := Ideal.IsPrime.comap C
  rcases (Ideal.map_comap_le : p.map C ≤ Q).eq_or_lt with hEq | hlt
  · exact .inl ⟨hEq.symm, by rw [← hEq, comap_C_map_C_aux p, height_map_C p]⟩
  · refine .inr ⟨hlt, le_antisymm ?_ ?_⟩
    · let x : PrimeSpectrum V[X] := ⟨Q, ‹_›⟩
      rw [show Q.height = x.asIdeal.height from rfl,
        show p.height = (PrimeSpectrum.comap C x).asIdeal.height from rfl,
        PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
      exact Order.height_le fun s hs ↦ orderHeight_le_comap_add_one s.length x s rfl hs
    · have : (p.map (C : V →+* V[X])).IsPrime := isPrime_map_C_aux p
      rw [← height_map_C p]; exact Ideal.height_add_one_le_of_lt_of_isPrime hlt

variable (V) in
/-- **Krull dimension of univariate polynomial rings over valuation domains**: over an arbitrary
valuation domain `V` (not assumed Noetherian), `ringKrullDim V[X] = ringKrullDim V + 1`. -/
@[simp] theorem ringKrullDim_polynomial : ringKrullDim V[X] = ringKrullDim V + 1 := by
  refine le_antisymm ?_ ringKrullDim_succ_le_ringKrullDim_polynomial
  rw [ringKrullDim, Order.krullDim_eq_iSup_height]; refine iSup_le fun x ↦ ?_
  rw [← PrimeSpectrum.height_eq_orderHeight]
  have hle_height : x.asIdeal.height ≤ (x.asIdeal.comap C).height + 1 := by
    rcases eq_map_C_and_height_eq_or_lt_and_height_eq_add_one x.asIdeal with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact le_self_add
    · rw [h]
  let px : PrimeSpectrum V := ⟨x.asIdeal.comap C, Ideal.IsPrime.comap C⟩
  have hpx : (px.asIdeal.height : WithBot ℕ∞) ≤ ringKrullDim V := by
    rw [PrimeSpectrum.height_eq_orderHeight]; exact Order.height_le_krullDim px
  exact (WithBot.coe_le_coe.mpr hle_height).trans
    ((WithBot.coe_add _ 1).le.trans (add_le_add hpx le_rfl))

/-- Over a valuation domain `V` of finite Krull dimension, `V[X]` has finite Krull dimension. -/
instance finiteRingKrullDim_polynomial [FiniteRingKrullDim V] : FiniteRingKrullDim V[X] := by
  refine finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance, ?_⟩
  rw [ringKrullDim_polynomial]
  have htop : ringKrullDim V ≠ ⊤ := ringKrullDim_ne_top
  lift ringKrullDim V to ℕ∞ using ringKrullDim_ne_bot with d
  lift d to ℕ using by simpa using htop
  exact WithBot.coe_inj.not.mpr (ENat.natCast_ne_top (d + 1))

end PolynomialValuation

/-! ### Seidenberg's domain: a one-dimensional local domain with `dim A_k[X] = 3` -/

/-- **Seidenberg's subring** `A_k = {f ∈ (RatFunc k)⟦X⟧ | constantCoeff f ∈ k}`. -/
noncomputable def seidenbergSubring (k : Type*) [Field k] : Subring (PowerSeries (RatFunc k)) :=
  (algebraMap k (RatFunc k)).range.comap PowerSeries.constantCoeff

/-- Definitional unfolding of `ValuationRing.seidenbergSubring`. -/
theorem seidenbergSubring_def (k : Type*) [Field k] :
    seidenbergSubring k = (algebraMap k (RatFunc k)).range.comap PowerSeries.constantCoeff := by rfl

/-- Membership characterization for `ValuationRing.seidenbergSubring k`: a power series lies in
`A_k` iff its constant coefficient lies in the image of `k` inside `RatFunc k`. -/
@[simp, grind =] theorem mem_seidenbergSubring_iff {k : Type*} [Field k]
    {f : PowerSeries (RatFunc k)} :
    f ∈ seidenbergSubring k ↔ PowerSeries.constantCoeff f ∈ (algebraMap k (RatFunc k)).range := by
  rfl

section SeidenbergExplicit
variable (k : Type*) [Field k]

/-- Seidenberg's subring `ValuationRing.seidenbergSubring k` is an integral domain. -/
instance instIsDomainSeidenbergSubring : IsDomain (seidenbergSubring k) :=
  Subring.instIsDomainSubtypeMem (seidenbergSubring k)

/-- **Seidenberg's maximal (conductor) ideal** `m = {f ∈ A_k | constantCoeff f = 0}`. -/
noncomputable def seidenbergMaximalIdeal : Ideal (seidenbergSubring k) :=
  RingHom.ker ((PowerSeries.constantCoeff (R := RatFunc k)).comp (seidenbergSubring k).subtype)

/-- Definitional unfolding of `ValuationRing.seidenbergMaximalIdeal`. -/
theorem seidenbergMaximalIdeal_def : seidenbergMaximalIdeal k =
    RingHom.ker ((PowerSeries.constantCoeff (R := RatFunc k)).comp
      (seidenbergSubring k).subtype) := by rfl

private theorem algebraMap_num_coeff_zero_seidenberg (f : seidenbergSubring k) :
    algebraMap k (RatFunc k) (((PowerSeries.constantCoeff f.val).num).coeff 0) =
      PowerSeries.constantCoeff f.val := by
  obtain ⟨c, hc⟩ := f.property; rw [← hc, RatFunc.algebraMap_eq_C, RatFunc.num_C, coeff_C_zero]

/-- Constant-term evaluation `A_k →+* k` on `ValuationRing.seidenbergSubring k`. -/
noncomputable def seidenbergConstantCoeff : seidenbergSubring k →+* k where
  toFun f := ((PowerSeries.constantCoeff f.val).num).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := (algebraMap k (RatFunc k)).injective <| by
    simp only [map_add, algebraMap_num_coeff_zero_seidenberg]; exact map_add _ f.val g.val
  map_mul' f g := (algebraMap k (RatFunc k)).injective <| by
    simp only [map_mul, algebraMap_num_coeff_zero_seidenberg]; exact map_mul _ f.val g.val

/-- Definitional formula for `ValuationRing.seidenbergConstantCoeff`. -/
theorem seidenbergConstantCoeff_def (f : seidenbergSubring k) :
    seidenbergConstantCoeff k f = ((PowerSeries.constantCoeff f.val).num).coeff 0 := by rfl

/-- Canonical scalar inclusion `k →+* seidenbergSubring k`. -/
noncomputable def seidenbergConstRingHom : k →+* seidenbergSubring k where
  toFun c := ⟨PowerSeries.C (algebraMap k (RatFunc k) c), ⟨c, PowerSeries.constantCoeff_C _⟩⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Definitional formula for `ValuationRing.seidenbergConstRingHom`. -/
theorem seidenbergConstRingHom_def (c : k) :
    seidenbergConstRingHom k c = ⟨PowerSeries.C (algebraMap k (RatFunc k) c),
      mem_seidenbergSubring_iff.mpr ⟨c, PowerSeries.constantCoeff_C _⟩⟩ := by rfl

/-- The power series indeterminate `s = PowerSeries.X` inside `seidenbergSubring k`. -/
noncomputable def seidenbergS : seidenbergSubring k := ⟨PowerSeries.X, ⟨0, by simp⟩⟩

/-- Definitional unfolding of `ValuationRing.seidenbergS`. -/
theorem seidenbergS_def :
    seidenbergS k = ⟨PowerSeries.X, mem_seidenbergSubring_iff.mpr ⟨0, by simp⟩⟩ := by rfl

/-- The coercion of `ValuationRing.seidenbergS k` to `PowerSeries (RatFunc k)` is
`PowerSeries.X`. -/
@[simp, grind =] theorem coe_seidenbergS :
    (seidenbergS k : PowerSeries (RatFunc k)) = PowerSeries.X := by rfl

/-- The element `t * s = PowerSeries.C RatFunc.X * PowerSeries.X` inside `seidenbergSubring k`. -/
noncomputable def seidenbergTS : seidenbergSubring k :=
  ⟨PowerSeries.C RatFunc.X * PowerSeries.X, ⟨0, by simp⟩⟩

/-- Definitional unfolding of `ValuationRing.seidenbergTS`. -/
theorem seidenbergTS_def : seidenbergTS k =
    ⟨PowerSeries.C RatFunc.X * PowerSeries.X, mem_seidenbergSubring_iff.mpr ⟨0, by simp⟩⟩ := by rfl

/-- The coercion of `ValuationRing.seidenbergTS k` to `PowerSeries (RatFunc k)` is
`PowerSeries.C RatFunc.X * PowerSeries.X`. -/
@[simp, grind =] theorem coe_seidenbergTS :
    (seidenbergTS k : PowerSeries (RatFunc k)) = PowerSeries.C RatFunc.X * PowerSeries.X := by rfl

/-- Seidenberg's evaluation map `φ : (seidenbergSubring k)[X] →+* PowerSeries (RatFunc k)`. -/
noncomputable def seidenbergEvalHom : (seidenbergSubring k)[X] →+* PowerSeries (RatFunc k) :=
  eval₂RingHom (seidenbergSubring k).subtype (PowerSeries.C RatFunc.X)

/-- Definitional unfolding of `ValuationRing.seidenbergEvalHom`. -/
theorem seidenbergEvalHom_def : seidenbergEvalHom k =
    eval₂RingHom (seidenbergSubring k).subtype (PowerSeries.C RatFunc.X) := by rfl

/-- `ValuationRing.seidenbergEvalHom k` sends the polynomial indeterminate `X` to
`PowerSeries.C RatFunc.X`. -/
@[simp, grind =] theorem seidenbergEvalHom_X : seidenbergEvalHom k X = PowerSeries.C RatFunc.X := by
  simp [seidenbergEvalHom]

end SeidenbergExplicit
section SeidenbergImplicit
variable {k : Type*} [Field k]

/-- Decomposition `A_k = k + X (RatFunc k)⟦X⟧` of `ValuationRing.seidenbergSubring k`. -/
theorem mem_seidenbergSubring_iff_exists_add_X_mul {f : PowerSeries (RatFunc k)} :
    f ∈ seidenbergSubring k ↔ ∃ (c : k) (g : PowerSeries (RatFunc k)),
      f = PowerSeries.C (algebraMap k (RatFunc k) c) + PowerSeries.X * g := by
  rw [mem_seidenbergSubring_iff, RingHom.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f, ?_⟩, ?_⟩
  · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
    rw [← hc, add_comm]
  · rintro ⟨c, g, rfl⟩; exact ⟨c, by simp⟩

/-- Membership characterization for `ValuationRing.seidenbergMaximalIdeal k`: an element lies in
the maximal ideal iff its underlying power series has zero constant term. -/
@[simp, grind =] theorem mem_seidenbergMaximalIdeal_iff {f : seidenbergSubring k} :
    f ∈ seidenbergMaximalIdeal k ↔ PowerSeries.constantCoeff f.val = 0 := by rfl

/-- Membership in `seidenbergMaximalIdeal k` is equivalent to divisibility by `PowerSeries.X`. -/
theorem mem_seidenbergMaximalIdeal_iff_X_dvd {f : seidenbergSubring k} :
    f ∈ seidenbergMaximalIdeal k ↔ PowerSeries.X ∣ f.val := PowerSeries.X_dvd_iff.symm

/-- Embedding `seidenbergConstantCoeff k f` via `RatFunc.C` recovers
`PowerSeries.constantCoeff f.1`. -/
@[simp, grind =] theorem C_seidenbergConstantCoeff (f : seidenbergSubring k) :
    RatFunc.C (seidenbergConstantCoeff k f) = PowerSeries.constantCoeff f.val := by
  rw [← RatFunc.algebraMap_eq_C]; exact algebraMap_num_coeff_zero_seidenberg k f

/-- Evaluating `seidenbergConstantCoeff k f` in `RatFunc k` recovers `constantCoeff f.1`. -/
theorem algebraMap_seidenbergConstantCoeff (f : seidenbergSubring k) :
    algebraMap k (RatFunc k) (seidenbergConstantCoeff k f) = PowerSeries.constantCoeff f.val :=
  algebraMap_num_coeff_zero_seidenberg k f

/-- The coercion of `seidenbergConstRingHom k c` to `PowerSeries (RatFunc k)` is the constant
power series `PowerSeries.C (algebraMap k (RatFunc k) c)`. -/
@[simp, grind =] theorem coe_seidenbergConstRingHom_apply (c : k) :
    (seidenbergConstRingHom k c : PowerSeries (RatFunc k)) =
      PowerSeries.C (algebraMap k (RatFunc k) c) := by rfl

/-- `seidenbergConstantCoeff k` is a left inverse to `seidenbergConstRingHom k`. -/
@[simp, grind =] theorem seidenbergConstantCoeff_seidenbergConstRingHom (c : k) :
    seidenbergConstantCoeff k (seidenbergConstRingHom k c) = c :=
  (algebraMap k (RatFunc k)).injective <| by
    rw [algebraMap_seidenbergConstantCoeff, coe_seidenbergConstRingHom_apply,
      PowerSeries.constantCoeff_C]

/-- `f ∈ seidenbergSubring k` is a unit if and only if `PowerSeries.constantCoeff f.1 ≠ 0`. -/
theorem isUnit_seidenbergSubring_iff {f : seidenbergSubring k} :
    IsUnit f ↔ PowerSeries.constantCoeff f.val ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h0 ↦ ?_, fun hf0 ↦ ?_⟩
  · have h1 : PowerSeries.constantCoeff (u.val * (u⁻¹).val).val = 1 := by simp
    rw [Subring.coe_mul, map_mul, hu, h0, zero_mul] at h1; exact zero_ne_one h1
  · obtain ⟨c, hc⟩ := f.property
    have hinv_mem : (f.val)⁻¹ ∈ seidenbergSubring k := by
      rw [mem_seidenbergSubring_iff, PowerSeries.constantCoeff_inv, ← hc, ← map_inv₀]
      exact ⟨c⁻¹, rfl⟩
    exact ⟨⟨f, ⟨(f.val)⁻¹, hinv_mem⟩, Subtype.ext (PowerSeries.mul_inv_cancel f.val hf0),
      Subtype.ext (PowerSeries.inv_mul_cancel f.val hf0)⟩, rfl⟩

/-- `ValuationRing.seidenbergEvalHom k` acts on constant polynomials `C a` by coercion to
`PowerSeries (RatFunc k)`. -/
@[simp, grind =] theorem seidenbergEvalHom_C (a : seidenbergSubring k) :
    seidenbergEvalHom k (C a) = a.val := by simp [seidenbergEvalHom]

end SeidenbergImplicit
section SeidenbergMain
variable (k : Type*) [Field k]

/-- `ValuationRing.seidenbergSubring k` as an `IsLocalRing.residuePullbackSubring`. -/
theorem seidenbergSubring_eq_residuePullbackSubring :
    seidenbergSubring k = IsLocalRing.residuePullbackSubring
      ((IsLocalRing.residue (PowerSeries (RatFunc k))).comp
        (PowerSeries.C.comp (algebraMap k (RatFunc k)))).range := by
  ext f; simp only [mem_seidenbergSubring_iff, IsLocalRing.mem_residuePullbackSubring_iff,
    RingHom.mem_range, RingHom.coe_comp, Function.comp_apply]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, map_sub,
      PowerSeries.constantCoeff_C, hc, sub_self]; exact not_isUnit_zero
  · have hnu : ¬ IsUnit (f - PowerSeries.C (algebraMap k (RatFunc k) c)) := by
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
        map_sub, hc, sub_self]
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, map_sub,
      PowerSeries.constantCoeff_C, sub_eq_zero] at hnu; exact hnu.symm

/-- `ValuationRing.seidenbergConstantCoeff k` is surjective. -/
theorem seidenbergConstantCoeff_surjective : Function.Surjective (seidenbergConstantCoeff k) :=
  fun c ↦ ⟨seidenbergConstRingHom k c, seidenbergConstantCoeff_seidenbergConstRingHom c⟩

/-- The kernel of `seidenbergConstantCoeff k` is `seidenbergMaximalIdeal k`. -/
@[simp] theorem ker_seidenbergConstantCoeff :
    RingHom.ker (seidenbergConstantCoeff k) = seidenbergMaximalIdeal k := by
  ext f; rw [RingHom.mem_ker, mem_seidenbergMaximalIdeal_iff, ← algebraMap_seidenbergConstantCoeff]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (algebraMap k (RatFunc k)).injective (h.trans (map_zero _).symm)⟩

private theorem seidenbergS_ne_zero : seidenbergS k ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : seidenbergSubring k ↦ PowerSeries.coeff 1 x.val) h; simp at h1

private theorem seidenbergS_mem_maximalIdeal : seidenbergS k ∈ seidenbergMaximalIdeal k := by simp

/-- Seidenberg's domain `ValuationRing.seidenbergSubring k` is a local ring. -/
instance instIsLocalRingSeidenbergSubring : IsLocalRing (seidenbergSubring k) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  rw [mem_nonunits_iff, isUnit_seidenbergSubring_iff, not_not] at ha hb ⊢
  change PowerSeries.constantCoeff (a.val + b.val) = 0; rw [map_add, ha, hb, add_zero]

/-- The unique maximal ideal of `seidenbergSubring k` is `seidenbergMaximalIdeal k`. -/
@[simp] theorem maximalIdeal_seidenbergSubring :
    IsLocalRing.maximalIdeal (seidenbergSubring k) = seidenbergMaximalIdeal k := by
  ext f; rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_seidenbergSubring_iff,
    not_not, mem_seidenbergMaximalIdeal_iff]

/-- `ValuationRing.seidenbergMaximalIdeal k` is maximal in `seidenbergSubring k`. -/
instance isMaximal_seidenbergMaximalIdeal : (seidenbergMaximalIdeal k).IsMaximal :=
  maximalIdeal_seidenbergSubring k ▸ IsLocalRing.maximalIdeal.isMaximal (seidenbergSubring k)

/-- Explicit ring isomorphism `(seidenbergSubring k ⧸ seidenbergMaximalIdeal k) ≃+* k`. -/
noncomputable def seidenbergQuotientEquiv :
    (seidenbergSubring k ⧸ seidenbergMaximalIdeal k) ≃+* k where
  toFun := Ideal.Quotient.lift (seidenbergMaximalIdeal k) (seidenbergConstantCoeff k)
    fun _ hf ↦ RingHom.mem_ker.mp ((ker_seidenbergConstantCoeff k).symm ▸ hf)
  invFun c := Ideal.Quotient.mk (seidenbergMaximalIdeal k) (seidenbergConstRingHom k c)
  left_inv x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.eq, ← ker_seidenbergConstantCoeff,
      RingHom.mem_ker, map_sub, seidenbergConstantCoeff_seidenbergConstRingHom, sub_self]
  right_inv c := by rw [Ideal.Quotient.lift_mk, seidenbergConstantCoeff_seidenbergConstRingHom]
  map_mul' := map_mul _
  map_add' := map_add _

variable {k} in
/-- Evaluating `ValuationRing.seidenbergQuotientEquiv k` on a residue class `mk f` returns
`seidenbergConstantCoeff k f`. -/
@[simp, grind =] theorem seidenbergQuotientEquiv_mk (f : seidenbergSubring k) :
    seidenbergQuotientEquiv k (Ideal.Quotient.mk (seidenbergMaximalIdeal k) f) =
      seidenbergConstantCoeff k f := by rfl

variable {k} in
/-- Applying the inverse of `ValuationRing.seidenbergQuotientEquiv k` to `c : k` returns the
residue class of `seidenbergConstRingHom k c`. -/
@[simp, grind =] theorem seidenbergQuotientEquiv_symm_apply (c : k) :
    (seidenbergQuotientEquiv k).symm c =
      Ideal.Quotient.mk (seidenbergMaximalIdeal k) (seidenbergConstRingHom k c) := by rfl

variable {k} in
/-- Every nonzero prime ideal `p ≠ ⊥` of `seidenbergSubring k` equals `seidenbergMaximalIdeal k`. -/
theorem eq_seidenbergMaximalIdeal_of_isPrime_of_ne_bot
    {p : Ideal (seidenbergSubring k)} [p.IsPrime] (hp : p ≠ ⊥) : p = seidenbergMaximalIdeal k := by
  refine le_antisymm (maximalIdeal_seidenbergSubring k ▸
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) fun g hg ↦ ?_
  obtain ⟨f, hfp, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  let m := f.val.order.toNat; let u := f.val.divXPowOrder
  have hu0 : PowerSeries.constantCoeff u ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr fun h ↦ hf0 (Subtype.ext h)
  obtain ⟨h, hgh⟩ := mem_seidenbergMaximalIdeal_iff_X_dvd.mp hg
  let w : seidenbergSubring k := ⟨PowerSeries.X * u⁻¹ * h ^ (m + 1), ⟨0, by simp⟩⟩
  have hgpow : g ^ (m + 1) = f * w := Subtype.ext <| by
    change g.val ^ (m + 1) = f.val * (PowerSeries.X * u⁻¹ * h ^ (m + 1))
    rw [hgh, mul_pow, ← PowerSeries.X_pow_order_mul_divXPowOrder (f := f.val), pow_succ]
    linear_combination -PowerSeries.X ^ m * PowerSeries.X * h ^ (m + 1) *
      PowerSeries.mul_inv_cancel u hu0
  exact Ideal.IsPrime.mem_of_pow_mem ‹p.IsPrime› (m + 1) (hgpow ▸ Ideal.mul_mem_right w p hfp)

variable {k} in
/-- Every prime ideal of `seidenbergSubring k` is either `⊥` or `seidenbergMaximalIdeal k`. -/
theorem eq_bot_or_eq_seidenbergMaximalIdeal_of_isPrime
    (p : Ideal (seidenbergSubring k)) [p.IsPrime] : p = ⊥ ∨ p = seidenbergMaximalIdeal k :=
  (eq_or_ne p ⊥).imp_right eq_seidenbergMaximalIdeal_of_isPrime_of_ne_bot

/-- `PrimeSpectrum (seidenbergSubring k)` consists solely of `⊥` and `seidenbergMaximalIdeal k`. -/
theorem primeSpectrum_seidenbergSubring_univ :
    (Set.univ : Set (PrimeSpectrum (seidenbergSubring k))) =
      {⟨⊥, inferInstance⟩, ⟨seidenbergMaximalIdeal k, inferInstance⟩} := by
  ext p; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, PrimeSpectrum.ext_iff,
    true_iff]
  exact eq_bot_or_eq_seidenbergMaximalIdeal_of_isPrime p.asIdeal

/-- Seidenberg's domain `ValuationRing.seidenbergSubring k` has Krull dimension `1`. -/
@[simp] theorem ringKrullDim_seidenbergSubring : ringKrullDim (seidenbergSubring k) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim, Order.krullDim_le_one_iff]; intro p
    rcases eq_bot_or_eq_seidenbergMaximalIdeal_of_isPrime p.asIdeal with hp | hp
    · exact .inl fun q _ ↦ show p.asIdeal ≤ q.asIdeal by rw [hp]; exact bot_le
    · refine .inr fun q _ ↦ ?_; change q.asIdeal ≤ p.asIdeal
      rw [hp, ← maximalIdeal_seidenbergSubring]; exact IsLocalRing.le_maximalIdeal q.isPrime.ne_top
  · rw [ringKrullDim, Order.one_le_krullDim_iff]
    refine ⟨⟨⊥, inferInstance⟩, ⟨seidenbergMaximalIdeal k, inferInstance⟩,
      bot_lt_iff_ne_bot.mpr fun h ↦ seidenbergS_ne_zero k ?_⟩
    have hm_bot : seidenbergMaximalIdeal k = ⊥ := congrArg PrimeSpectrum.asIdeal h
    exact (Submodule.mem_bot (R := seidenbergSubring k)).mp
      (hm_bot ▸ seidenbergS_mem_maximalIdeal k)

/-- Seidenberg's domain `ValuationRing.seidenbergSubring k` has finite Krull dimension. -/
instance instFiniteRingKrullDimSeidenbergSubring : FiniteRingKrullDim (seidenbergSubring k) :=
  FiniteRingKrullDim.of_ringKrullDim_eq_natCast (ringKrullDim_seidenbergSubring k)

/-- In `ValuationRing.seidenbergSubring k`, `s` does not divide `t * s`. -/
theorem not_seidenbergS_dvd_seidenbergTS : ¬ seidenbergS k ∣ seidenbergTS k := by
  rintro ⟨q, hq⟩
  have hq1 : PowerSeries.X * PowerSeries.C RatFunc.X = PowerSeries.X * q.val := by
    have h := congrArg Subtype.val hq
    simp only [Subring.coe_mul, coe_seidenbergS, coe_seidenbergTS] at h; rwa [mul_comm] at h
  obtain ⟨c, hc⟩ := q.property
  rw [← mul_left_cancel₀ PowerSeries.X_ne_zero hq1, PowerSeries.constantCoeff_C,
    RatFunc.algebraMap_eq_C] at hc
  have hdeg := congrArg RatFunc.intDegree hc; simp at hdeg

/-- In `ValuationRing.seidenbergSubring k`, `t * s` does not divide `s`. -/
theorem not_seidenbergTS_dvd_seidenbergS : ¬ seidenbergTS k ∣ seidenbergS k := by
  rintro ⟨q, hq⟩
  have hq1 : (PowerSeries.X : PowerSeries (RatFunc k)) * 1 =
      PowerSeries.X * (PowerSeries.C RatFunc.X * q.val) := by
    have h := congrArg Subtype.val hq
    simp only [Subring.coe_mul, coe_seidenbergS, coe_seidenbergTS] at h
    rw [mul_one]; exact h.trans (by ring)
  have hc1 := congrArg PowerSeries.constantCoeff (mul_left_cancel₀ PowerSeries.X_ne_zero hq1)
  simp only [map_one, map_mul, PowerSeries.constantCoeff_C] at hc1
  obtain ⟨c, hc⟩ := q.property; rw [← hc, RatFunc.algebraMap_eq_C] at hc1
  have hdeg := congrArg RatFunc.intDegree (eq_inv_of_mul_eq_one_right hc1.symm); simp at hdeg

/-- Seidenberg's domain `seidenbergSubring k` does not have total divisibility. -/
theorem not_preValuationRing_seidenbergSubring : ¬ PreValuationRing (seidenbergSubring k) :=
  fun h ↦ (@ValuationRing.dvd_total (seidenbergSubring k) _ h (seidenbergS k) (seidenbergTS k)).elim
    (not_seidenbergS_dvd_seidenbergTS k) (not_seidenbergTS_dvd_seidenbergS k)

/-- Seidenberg's domain `seidenbergSubring k` is not a valuation domain. -/
theorem not_valuationRing_seidenbergSubring : ¬ ValuationRing (seidenbergSubring k) :=
  fun h ↦ not_preValuationRing_seidenbergSubring k h.toPreValuationRing

/-- `P₁ := RingHom.ker (seidenbergEvalHom k)` is prime in `(seidenbergSubring k)[X]`. -/
instance isPrime_ker_seidenbergEvalHom : (RingHom.ker (seidenbergEvalHom k)).IsPrime :=
  RingHom.ker_isPrime (seidenbergEvalHom k)

/-- `P₂ := (seidenbergMaximalIdeal k).map C` is prime in `(seidenbergSubring k)[X]`. -/
instance isPrime_map_C_seidenbergMaximalIdeal :
    ((seidenbergMaximalIdeal k).map (C : seidenbergSubring k →+* _)).IsPrime :=
  isPrime_map_C_aux (seidenbergMaximalIdeal k)

private theorem comap_evalZero_eq_map_C_sup_span_X {R : Type*} [CommRing R] (I : Ideal R) :
    I.comap (evalRingHom (0 : R)) = I.map C ⊔ Ideal.span {X} := by
  refine le_antisymm (fun F hF ↦ ?_) (sup_le ?_ ?_)
  · rw [Ideal.mem_comap, coe_evalRingHom] at hF
    have hdvd : (X : R[X]) ∣ F - C (F.eval 0) := by
      simpa using (X_sub_C_dvd_sub_C_eval (a := (0 : R)) (p := F))
    rw [show F = C (F.eval 0) + (F - C (F.eval 0)) by ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem C hF))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hdvd))
  · rw [Ideal.map_le_iff_le_comap]; intro a ha; simpa using ha
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, coe_evalRingHom, eval_X]; exact I.zero_mem

/-- `P₃ := (seidenbergMaximalIdeal k).map C ⊔ Ideal.span {X}` is maximal in `(A_k)[X]`. -/
theorem isMaximal_map_C_seidenbergMaximalIdeal_sup_span_X :
    ((seidenbergMaximalIdeal k).map C ⊔ Ideal.span {(X : (seidenbergSubring k)[X])}).IsMaximal := by
  rw [← comap_evalZero_eq_map_C_sup_span_X]
  exact Ideal.comap_isMaximal_of_surjective _ fun a ↦ ⟨C a, eval_C⟩

/-- `P₃ := (seidenbergMaximalIdeal k).map C ⊔ Ideal.span {X}` is prime in `(A_k)[X]`. -/
instance isPrime_map_C_seidenbergMaximalIdeal_sup_span_X :
    ((seidenbergMaximalIdeal k).map C ⊔ Ideal.span {(X : (seidenbergSubring k)[X])}).IsPrime :=
  (isMaximal_map_C_seidenbergMaximalIdeal_sup_span_X k).isPrime

/-- Strict inclusion `⊥ < RingHom.ker (seidenbergEvalHom k)` (`P₀ < P₁`). -/
theorem bot_lt_ker_seidenbergEvalHom :
    (⊥ : Ideal (seidenbergSubring k)[X]) < RingHom.ker (seidenbergEvalHom k) := by
  refine bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨C (seidenbergS k) * X - C (seidenbergTS k), ?_, fun h0 ↦ ?_⟩)
  · rw [RingHom.mem_ker, map_sub, map_mul, seidenbergEvalHom_C, seidenbergEvalHom_X,
      seidenbergEvalHom_C, coe_seidenbergS, coe_seidenbergTS, mul_comm, sub_self]
  · have h1 := congrArg (fun p : (seidenbergSubring k)[X] ↦ p.coeff 1) h0
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero,
      coeff_zero] at h1
    exact seidenbergS_ne_zero k h1

/-- Strict inclusion `RingHom.ker (seidenbergEvalHom k) < (seidenbergMaximalIdeal k).map C`
(`P₁ < P₂`). -/
theorem ker_seidenbergEvalHom_lt_map_C_seidenbergMaximalIdeal :
    RingHom.ker (seidenbergEvalHom k) < (seidenbergMaximalIdeal k).map C := by
  refine lt_of_le_of_ne (fun F hF ↦ ?_) (fun hEq ↦ ?_)
  · rw [RingHom.mem_ker, seidenbergEvalHom_def, coe_eval₂RingHom] at hF
    have h0 := congrArg PowerSeries.constantCoeff hF
    rw [map_zero, hom_eval₂, PowerSeries.constantCoeff_C] at h0
    have hcomp : PowerSeries.constantCoeff.comp (seidenbergSubring k).subtype =
        (algebraMap k (RatFunc k)).comp (seidenbergConstantCoeff k) :=
      RingHom.ext fun g ↦ (algebraMap_seidenbergConstantCoeff g).symm
    rw [hcomp, ← eval₂_map, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap] at h0
    have hFmap := (RatFunc.algebraMap_injective k) (h0.trans (map_zero _).symm)
    rw [Ideal.mem_map_C_iff]; intro j
    have hj := congrArg (fun p : k[X] ↦ p.coeff j) hFmap
    simp only [coeff_map, coeff_zero] at hj; rwa [← ker_seidenbergConstantCoeff, RingHom.mem_ker]
  · have hmem :=
      Ideal.mem_map_of_mem (C : seidenbergSubring k →+* _) (seidenbergS_mem_maximalIdeal k)
    rw [← hEq, RingHom.mem_ker, seidenbergEvalHom_C, coe_seidenbergS] at hmem
    exact PowerSeries.X_ne_zero hmem

/-- Strict inclusion `(seidenbergMaximalIdeal k).map C < (seidenbergMaximalIdeal k).map C ⊔ (X)`
(`P₂ < P₃`). -/
theorem map_C_seidenbergMaximalIdeal_lt_sup_span_X :
    (seidenbergMaximalIdeal k).map C <
      (seidenbergMaximalIdeal k).map C ⊔ Ideal.span {(X : (seidenbergSubring k)[X])} := by
  refine lt_of_le_of_ne le_sup_left fun hEq ↦ ?_
  have hmem := hEq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self X)
  have h1 := (Ideal.mem_map_C_iff.mp hmem) 1
  rw [coeff_X_one, mem_seidenbergMaximalIdeal_iff] at h1; simp at h1

/-- Contraction `P₀ ∩ A_k = ⊥`. -/
@[simp] theorem comap_C_bot_seidenbergSubring :
    (⊥ : Ideal (seidenbergSubring k)[X]).comap C = ⊥ := by ext a; simp [Polynomial.C_eq_zero]

/-- Contraction `P₁ ∩ A_k = ⊥`. -/
@[simp] theorem comap_C_ker_seidenbergEvalHom :
    (RingHom.ker (seidenbergEvalHom k)).comap C = ⊥ := by
  ext a; rw [Ideal.mem_comap, RingHom.mem_ker, seidenbergEvalHom_C, Submodule.mem_bot,
    Subtype.ext_iff]; rfl

/-- Contraction `P₂ ∩ A_k = m`. -/
theorem comap_C_map_C_seidenbergMaximalIdeal :
    ((seidenbergMaximalIdeal k).map (C : seidenbergSubring k →+* _)).comap C =
      seidenbergMaximalIdeal k := comap_C_map_C_aux (seidenbergMaximalIdeal k)

/-- Contraction `P₃ ∩ A_k = m`. -/
@[simp] theorem comap_C_map_C_seidenbergMaximalIdeal_sup_span_X :
    ((seidenbergMaximalIdeal k).map C ⊔
        Ideal.span {(X : (seidenbergSubring k)[X])}).comap C = seidenbergMaximalIdeal k := by
  rw [← comap_evalZero_eq_map_C_sup_span_X]; ext a; simp [Ideal.mem_comap]

/-- **Seidenberg's theorem**: over any field `k`, `ringKrullDim (seidenbergSubring k)[X] = 3`. -/
@[simp] theorem ringKrullDim_polynomial_seidenbergSubring :
    ringKrullDim (seidenbergSubring k)[X] = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := Polynomial.ringKrullDim_le (R := seidenbergSubring k)
    rw [ringKrullDim_seidenbergSubring] at hle; norm_num at hle; exact hle
  · let s : LTSeries (PrimeSpectrum (seidenbergSubring k)[X]) :=
      ⟨3, ![⟨⊥, inferInstance⟩, ⟨RingHom.ker (seidenbergEvalHom k), inferInstance⟩,
          ⟨(seidenbergMaximalIdeal k).map C, inferInstance⟩,
          ⟨(seidenbergMaximalIdeal k).map C ⊔ Ideal.span {X}, inferInstance⟩], fun i ↦ by
        fin_cases i <;> [exact bot_lt_ker_seidenbergEvalHom k;
          exact ker_seidenbergEvalHom_lt_map_C_seidenbergMaximalIdeal k;
          exact map_C_seidenbergMaximalIdeal_lt_sup_span_X k]⟩
    exact Order.LTSeries.length_le_krullDim s

/-- `(seidenbergSubring k)[X]` attains `2 * ringKrullDim (seidenbergSubring k) + 1`. -/
theorem ringKrullDim_polynomial_seidenbergSubring_eq_two_mul_add_one :
    ringKrullDim (seidenbergSubring k)[X] = 2 * ringKrullDim (seidenbergSubring k) + 1 := by
  rw [ringKrullDim_polynomial_seidenbergSubring, ringKrullDim_seidenbergSubring]; norm_num

/-- `(seidenbergSubring k)[X]` has finite Krull dimension. -/
instance instFiniteRingKrullDimPolynomialSeidenbergSubring :
    FiniteRingKrullDim (seidenbergSubring k)[X] :=
  FiniteRingKrullDim.of_ringKrullDim_eq_natCast (ringKrullDim_polynomial_seidenbergSubring k)

/-- Seidenberg's domain `ValuationRing.seidenbergSubring k` is not Noetherian. -/
theorem not_isNoetherianRing_seidenbergSubring : ¬ IsNoetherianRing (seidenbergSubring k) :=
  fun hnoeth ↦ by
    have hdim := @Polynomial.ringKrullDim_of_isNoetherianRing (seidenbergSubring k) _ hnoeth
    rw [ringKrullDim_polynomial_seidenbergSubring, ringKrullDim_seidenbergSubring] at hdim
    norm_num at hdim

end SeidenbergMain
/-! ### Concrete non-vacuity and sharpness witnesses -/
section Witnesses
/-- `ZMod 4` is a nontrivial commutative ring with total divisibility (`PreValuationRing (ZMod 4)`)
that is not an integral domain (`(2 : ZMod 4) * 2 = 0`). -/
scoped instance instPreValuationRingZModFour : PreValuationRing (ZMod 4) where
  cond' a b := by
    have ha : a.val < 4 := ZMod.val_lt a; have hb : b.val < 4 := ZMod.val_lt b
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
    interval_cases a.val <;> interval_cases b.val <;> first
      | exact ⟨0, .inl (by decide)⟩ | exact ⟨0, .inr (by decide)⟩ | exact ⟨1, .inl (by decide)⟩
      | exact ⟨2, .inl (by decide)⟩ | exact ⟨2, .inr (by decide)⟩ | exact ⟨3, .inl (by decide)⟩

/-- `ZMod 4` is a non-domain witness satisfying `PreValuationRing (ZMod 4)` and
`ringKrullDim (ZMod 4) = 0`. -/
theorem not_isDomain_zmod_four_and_ringKrullDim_eq_zero :
    ¬ IsDomain (ZMod 4) ∧ ringKrullDim (ZMod 4) = 0 := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have hmul : (2 : ZMod 4) * 2 = 0 := by decide
    rcases mul_eq_zero.mp hmul with h2 | h2 <;> revert h2 <;> decide
  · have hle (p q : PrimeSpectrum (ZMod 4)) : p ≤ q := fun x hx ↦ by
      have hxval : x.val < 4 := ZMod.val_lt x
      rw [← ZMod.natCast_zmod_val x] at hx ⊢
      interval_cases x.val
      · simp
      · exact (p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hx)).elim
      · exact q.isPrime.mem_of_pow_mem 2
          (by rw [show ((2 : ℕ) : ZMod 4) ^ 2 = 0 by decide]; simp)
      · have h1 : (1 : ZMod 4) ∈ p.asIdeal := by
          rw [show (1 : ZMod 4) = (3 : ZMod 4) * ((3 : ℕ) : ZMod 4) by decide]
          exact p.asIdeal.mul_mem_left (3 : ZMod 4) hx
        exact (p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)).elim
    have : Subsingleton (PrimeSpectrum (ZMod 4)) := ⟨fun p q ↦ le_antisymm (hle p q) (hle q p)⟩
    rw [show (0 : WithBot ℕ∞) = (0 : ℕ) from rfl,
      PreValuationRing.ringKrullDim_eq_natCast_iff_finite_and_natCard_eq (ZMod 4) 0]
    exact ⟨inferInstance, Nat.card_unique⟩

/-- Concrete sharpness comparison: `PowerSeries ℚ` is a one-dimensional valuation domain with
`ringKrullDim (PowerSeries ℚ)[X] = 2`, whereas Seidenberg's one-dimensional local domain
`seidenbergSubring ℚ` satisfies `ringKrullDim (seidenbergSubring ℚ)[X] = 3`. -/
theorem ringKrullDim_polynomial_powerSeries_rat_ne_seidenberg :
    ringKrullDim (PowerSeries ℚ) = 1 ∧ ringKrullDim (PowerSeries ℚ)[X] = 2 ∧
      ringKrullDim (seidenbergSubring ℚ) = 1 ∧ ringKrullDim (seidenbergSubring ℚ)[X] = 3 := by
  refine ⟨IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ), ?_,
    ringKrullDim_seidenbergSubring ℚ, ringKrullDim_polynomial_seidenbergSubring ℚ⟩
  rw [ValuationRing.ringKrullDim_polynomial (PowerSeries ℚ),
    IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)]; norm_num

end Witnesses
end ValuationRing
