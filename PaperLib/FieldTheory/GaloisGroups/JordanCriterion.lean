module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.NumberTheory.Padics.PadicVal.Rat

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.Convex.Sequence.Rationality
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.GroupTheory.Perm.Jordan
import TauCeti.GroupTheory.Perm.Recognition
import TauCeti.NumberTheory.NewtonPolygon.Factorization
import TauCeti.NumberTheory.NewtonPolygon.Irreducible
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Jordan's Prime-Cycle Criterion and the Newton Index

This module establishes Jordan's prime-cycle criterion for permutation groups without explicit
primitivity assumptions and proves Jordan's `p`-adic Newton polygon criterion over `ℚ` via the
Newton index.

## Main declarations

* `MulAction.isPreprimitive_of_isCycle_mem_of_card_lt`: a transitive finite permutation group
  containing a cycle of prime length `p` with `Nat.card α < 2 * p` acts primitively.
* `Equiv.Perm.exists_isCycle_pow_of_prime_dvd_orderOf_of_card_lt`: any permutation `σ` on fewer
  than `2 * p` points whose order is divisible by a prime `p` has a power `σ ^ (orderOf σ / p)`
  that is a `p`-cycle.
* `Equiv.Perm.alternatingGroup_le_of_isPretransitive_of_isCycle_mem`,
  `Equiv.Perm.alternatingGroup_le_of_isPretransitive_of_prime_dvd_orderOf`,
  `Equiv.Perm.eq_top_of_alternatingGroup_le_of_not_le`: Jordan's prime-cycle criterion for
  transitive subgroups containing a prime cycle (or an element of order divisible by `p`) with
  `p + 3 ≤ Nat.card α < 2 * p`, promotion to the full symmetric group, and sharpness at
  `Nat.card α = 2 * p` in
  `Equiv.Perm.not_forall_alternatingGroup_le_of_isPretransitive_of_isCycle_mem_of_card_eq_two_mul`.
* `Polynomial.padicRatValuation`, `Polynomial.exists_int_padicRatValuation`: real-valued `p`-adic
  additive valuation on `ℚ`.
* `Polynomial.coeffSupportBound`, `Polynomial.newtonIndex`, `Polynomial.newtonIndex_pos`,
  `Polynomial.prime_dvd_newtonIndex_iff`: the Newton index of a rational polynomial and its prime
  divisors.
* `Polynomial.Gal.alternatingGroup_le_range_galActionHom_of_prime_dvd_newtonIndex`,
  `Polynomial.Gal.surjective_galActionHom_of_prime_dvd_newtonIndex_of_not_isSquare_discr`:
  Jordan's `p`-adic Newton polygon criterion for `Aₙ ≤ Gal(f/ℚ)` and `Gal(f/ℚ) ≅ Sₙ`, together
  with the degree-8 realization
  `Polynomial.Gal.surjective_galActionHom_X_pow_eight_add_six_mul_X_pow_three_add_twelve`.

## References

* John Cullinan, *On the Irreducibility of the Krawtchouck Polynomials*, arXiv:2212.07539 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial Equiv Equiv.Perm MulAction

/-! ### Part 1: Jordan's prime-cycle criterion without explicit primitivity -/

namespace MulAction

/-- A transitive finite permutation group containing a cycle of prime length `p` with
`Nat.card α < 2 * p` acts primitively on `α`. -/
theorem isPreprimitive_of_isCycle_mem_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (hG : MulAction.IsPretransitive G α)
    {g : Equiv.Perm α} (hg : g ∈ G) (hgc : g.IsCycle) (hgp : g.supportFinset.card.Prime)
    (hlt : Nat.card α < 2 * g.supportFinset.card) : MulAction.IsPreprimitive G α := by
  let H := Subgroup.zpowers g
  have hmem : ∀ (h : H) (x : α), x ∈ (g.supportFinset : Set α) →
      (h • x) ∈ (g.supportFinset : Set α) := by
    rintro ⟨h, hh⟩ x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    change (g ^ k) x ∈ g.supportFinset
    rw [mem_supportFinset_iff]
    rw [Finset.mem_coe, mem_supportFinset_iff] at hx
    intro hfix
    have hcomm : g ((g ^ k) x) = (g ^ k) (g x) :=
      Equiv.Perm.congr_fun (Commute.self_zpow g k) x
    rw [hcomm] at hfix
    exact hx ((g ^ k).injective hfix)
  let S : SubMulAction H α := { carrier := (g.supportFinset : Set α), smul_mem' := hmem }
  have hStrans : IsPretransitive H S := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    obtain ⟨k, hk⟩ := hgc.sameCycle (mem_supportFinset_iff.mp (Finset.mem_coe.mp hx))
      (mem_supportFinset_iff.mp (Finset.mem_coe.mp hy))
    exact ⟨⟨g ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, Subtype.ext hk⟩⟩
  have hScard : Nat.Prime (Nat.card S) := by
    have hcard : Nat.card S = g.supportFinset.card := by
      change Nat.card (g.supportFinset : Set α) = g.supportFinset.card
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hcard ▸ hgp
  have hSprim : IsPreprimitive H S := IsPreprimitive.of_prime_card hScard
  let φ : H →* G := Subgroup.inclusion (Subgroup.zpowers_le.mpr hg)
  let f : S →ₑ[φ] α := { toFun := Subtype.val, map_smul' := fun _ _ ↦ rfl }
  have hrange : (Set.range f).ncard = g.supportFinset.card := by
    have hr : Set.range f = (g.supportFinset : Set α) := Subtype.range_coe
    rw [hr, Set.ncard_coe_finset]
  exact IsPreprimitive.of_card_lt (φ := φ) (f := f) (hrange ▸ hlt)

end MulAction

namespace Equiv.Perm

open TauCeti

/-- If `p` is a prime dividing `orderOf σ` and `Nat.card α < 2 * p`, then `σ ^ (orderOf σ / p)`
is a single cycle of length `p`. -/
theorem exists_isCycle_pow_of_prime_dvd_orderOf_of_card_lt {α : Type*} [Fintype α]
    [DecidableEq α] {p : ℕ} (hp : p.Prime) (hlt : Nat.card α < 2 * p)
    {σ : Equiv.Perm α} (hdvd : p ∣ orderOf σ) :
    (σ ^ (orderOf σ / p)).IsCycle ∧ (σ ^ (orderOf σ / p)).supportFinset.card = p := by
  let g := σ ^ (orderOf σ / p)
  have hord : orderOf g = p := by
    have hdiv_pos : 0 < orderOf σ / p := Nat.div_pos (Nat.le_of_dvd (orderOf_pos σ) hdvd) hp.pos
    rw [orderOf_pow' σ hdiv_pos.ne', Nat.gcd_comm, Nat.gcd_eq_left (Nat.div_dvd_of_dvd hdvd)]
    have hdiv : (orderOf σ / p * p) / (orderOf σ / p) = p := Nat.mul_div_cancel_left p hdiv_pos
    rwa [Nat.div_mul_cancel hdvd] at hdiv
  have hsupp_lt : g.supportFinset.card < 2 * orderOf g := by
    rw [hord]
    exact (Finset.card_le_univ g.supportFinset).trans_lt (Nat.card_eq_fintype_card (α := α) ▸ hlt)
  have hcyc : g.IsCycle := isCycle_of_prime_order (hord ▸ hp) hsupp_lt
  exact ⟨hcyc, hcyc.orderOf.symm.trans hord⟩

/-- **Jordan's prime-cycle criterion (cycle form).** A transitive subgroup of a finite symmetric
group on `n` points containing a cycle of prime length `p` with `p + 3 ≤ n < 2 * p` contains
the alternating group. -/
theorem alternatingGroup_le_of_isPretransitive_of_isCycle_mem {α : Type*} [Fintype α]
    [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (hG : MulAction.IsPretransitive G α)
    {g : Equiv.Perm α} (hg : g ∈ G) (hgc : g.IsCycle) (hgp : g.supportFinset.card.Prime)
    (hlt : Nat.card α < 2 * g.supportFinset.card) (hle : g.supportFinset.card + 3 ≤ Nat.card α) :
    alternatingGroup α ≤ G :=
  TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    (MulAction.isPreprimitive_of_isCycle_mem_of_card_lt hG hg hgc hgp hlt)
    hgp hle hgc rfl hg

/-- **Jordan's prime-cycle criterion (order form).** A transitive subgroup of a finite symmetric
group on `n` points containing an element whose order is divisible by a prime `p` with
`p + 3 ≤ n < 2 * p` contains the alternating group. -/
theorem alternatingGroup_le_of_isPretransitive_of_prime_dvd_orderOf {α : Type*}
    [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPretransitive G α) {p : ℕ} (hp : p.Prime)
    (hlt : Nat.card α < 2 * p) (hle : p + 3 ≤ Nat.card α)
    {σ : Equiv.Perm α} (hσ : σ ∈ G) (hdvd : p ∣ orderOf σ) :
    alternatingGroup α ≤ G := by
  let k := orderOf σ / p
  obtain ⟨hk_cyc, hk_card⟩ := exists_isCycle_pow_of_prime_dvd_orderOf_of_card_lt hp hlt hdvd
  change (σ ^ k).IsCycle at hk_cyc
  change (σ ^ k).supportFinset.card = p at hk_card
  rw [← hk_card] at hp hlt hle
  exact alternatingGroup_le_of_isPretransitive_of_isCycle_mem hG (pow_mem hσ k) hk_cyc hp hlt hle

/-- If a subgroup of permutations contains the alternating group and is not contained in it,
then it is the full symmetric group. -/
theorem eq_top_of_alternatingGroup_le_of_not_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (hA : alternatingGroup α ≤ G)
    (hnot : ¬ G ≤ alternatingGroup α) : G = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  by_cases hτ : τ ∈ alternatingGroup α
  · exact hA hτ
  · obtain ⟨σ, hσG, hσA⟩ := not_le_iff_exists_mem_notMem.mp hnot
    have hsign_σ : Equiv.Perm.sign σ = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left
        (fun h ↦ hσA (Equiv.Perm.mem_alternatingGroup.mpr h))
    have hsign_τ : Equiv.Perm.sign τ = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left
        (fun h ↦ hτ (Equiv.Perm.mem_alternatingGroup.mpr h))
    have hprod : τ * σ⁻¹ ∈ alternatingGroup α := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsign_τ, hsign_σ]; decide
    simpa using G.mul_mem (hA hprod) hσG

/-- **Sharpness of `Nat.card α < 2 * p` in Jordan's criterion.** On `Fin 2 × Fin 3` (`6 = 2 * 3`
points), the imprimitive wreath product `S₃ ≀ S₂` is transitive and contains a `3`-cycle, yet does
not contain `A₆`. -/
theorem not_forall_alternatingGroup_le_of_isPretransitive_of_isCycle_mem_of_card_eq_two_mul :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : Subgroup (Equiv.Perm α)),
      MulAction.IsPretransitive G α →
      ∀ g ∈ G, g.IsCycle → g.supportFinset.card.Prime →
        Nat.card α = 2 * g.supportFinset.card → g.supportFinset.card + 3 ≤ Nat.card α →
        alternatingGroup α ≤ G := by
  intro hall
  let α := Fin 2 × Fin 3
  let G : Subgroup (Equiv.Perm α) :=
    { carrier := {σ : Equiv.Perm α | ∃ τ : Equiv.Perm (Fin 2), ∀ x : α, (σ x).1 = τ x.1}
      one_mem' := ⟨1, fun _ ↦ rfl⟩
      mul_mem' := fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ ⟨τ₁ * τ₂, fun x ↦ by simp [Perm.mul_apply, h₁, h₂]⟩
      inv_mem' := fun {σ} ⟨τ, h⟩ ↦ ⟨τ⁻¹, fun y ↦ by
        have hy := (h (σ⁻¹ y)).symm
        simp only [Perm.coe_inv, Equiv.apply_symm_apply] at hy
        exact Perm.eq_inv_iff_eq.mpr hy⟩ }
  have hGtrans : MulAction.IsPretransitive G α := ⟨fun x y ↦
    ⟨⟨(Equiv.swap x.1 y.1).prodCongr (Equiv.swap x.2 y.2), Equiv.swap x.1 y.1, fun _ ↦ rfl⟩,
      Prod.ext (Equiv.swap_apply_left x.1 y.1) (Equiv.swap_apply_left x.2 y.2)⟩⟩
  let a : α := (0, 0); let b : α := (0, 1); let c : α := (0, 2); let d : α := (1, 0)
  let g : Equiv.Perm α := Equiv.swap a b * Equiv.swap b c
  have hg3 : g.IsThreeCycle := by
    have h0 := isThreeCycle_swap_mul_swap_same (a := b) (b := a) (c := c)
      (by decide) (by decide) (by decide)
    rwa [Equiv.swap_comm b a] at h0
  have hgG : g ∈ G := ⟨1, by decide⟩
  have hgcard : g.supportFinset.card = 3 := hg3.card_supportFinset
  have hleG : alternatingGroup α ≤ G :=
    hall α G hGtrans g hgG hg3.isCycle (by rw [hgcard]; exact Nat.prime_three)
      (by simp [α, hgcard]) (by simp [α, hgcard])
  let h : Equiv.Perm α := Equiv.swap a b * Equiv.swap b d
  have hh3 : h.IsThreeCycle := by
    have h0 := isThreeCycle_swap_mul_swap_same (a := b) (b := a) (c := d)
      (by decide) (by decide) (by decide)
    rwa [Equiv.swap_comm b a] at h0
  obtain ⟨τ, hτ⟩ := hleG hh3.mem_alternatingGroup
  have h01 : (h a).1 = (h b).1 := (hτ a).trans (hτ b).symm
  exact absurd h01 (by decide)

end Equiv.Perm

/-! ### Part 2: Rational `p`-adic valuation, Newton index, and Jordan's Newton polygon criterion -/

namespace Polynomial

section PadicRatValuation

/-- The real-valued `p`-adic additive valuation on `ℚ`, normalized by `v_p(p) = 1` and
`v_p(0) = ⊤`. -/
noncomputable def padicRatValuation (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℝ) :=
  (TauCeti.padicRealValuation p).comap (algebraMap ℚ ℚ_[p])

/-- Defining formula for `Polynomial.padicRatValuation` as the pullback of
`TauCeti.padicRealValuation` from `ℚ_[p]` to `ℚ`. -/
theorem padicRatValuation_def (p : ℕ) [Fact p.Prime] :
    padicRatValuation p = (TauCeti.padicRealValuation p).comap (algebraMap ℚ ℚ_[p]) := by
  rfl

/-- The `p`-adic valuation of `0 : ℚ` is `⊤`. -/
theorem padicRatValuation_zero (p : ℕ) [Fact p.Prime] : padicRatValuation p 0 = ⊤ :=
  (padicRatValuation p).map_zero

/-- The `p`-adic valuation of `1 : ℚ` is `0`. -/
theorem padicRatValuation_one (p : ℕ) [Fact p.Prime] : padicRatValuation p 1 = 0 :=
  (padicRatValuation p).map_one

@[simp]
theorem padicRatValuation_p (p : ℕ) [Fact p.Prime] : padicRatValuation p p = 1 := by
  change TauCeti.padicRealValuation p (algebraMap ℚ ℚ_[p] (p : ℚ)) = 1
  rw [map_natCast, TauCeti.padicRealValuation_p]

@[simp]
theorem padicRatValuation_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) :
    padicRatValuation p z =
      if z = 0 then ⊤ else (((padicValInt p z : ℤ) : ℝ) : WithTop ℝ) := by
  split_ifs with hz
  · subst hz; simp
  · have hz' : (z : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hz
    change TauCeti.padicRealValuation p (z : ℚ_[p]) = _
    rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hz', WithTop.map_coe,
      Padic.valuation_intCast]

@[simp]
theorem padicRatValuation_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicRatValuation p n =
      if n = 0 then ⊤ else (((multiplicity p n : ℕ) : ℝ) : WithTop ℝ) := by
  split_ifs with hn
  · subst hn; simp
  · have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
    change TauCeti.padicRealValuation p (n : ℚ_[p]) = _
    rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hn', WithTop.map_coe,
      Padic.valuation_natCast, Int.cast_natCast]

/-- Evaluating `TauCeti.padicRealValuation p` on a rational cast `(q : ℚ_[p])` agrees with
`padicRatValuation p q`. -/
theorem padicRatValuation_ratCast (p : ℕ) [Fact p.Prime] (q : ℚ) :
    TauCeti.padicRealValuation p (q : ℚ_[p]) = padicRatValuation p q := by
  rfl

/-- On nonzero rationals, `padicRatValuation p q` equals `padicValRat p q` cast into
`WithTop ℝ`. -/
theorem padicRatValuation_apply (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicRatValuation p q = (((padicValRat p q : ℤ) : ℝ) : WithTop ℝ) := by
  have hq' : (q : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq
  change TauCeti.padicRealValuation p (q : ℚ_[p]) = _
  rw [TauCeti.padicRealValuation_eq_map, Padic.addValuation.apply hq', WithTop.map_coe,
    Padic.valuation_ratCast]

/-- On `ℚ`, `padicRatValuation p` takes integer values on all nonzero elements. -/
theorem exists_int_padicRatValuation (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ∃ n : ℤ, padicRatValuation p q = ((n : ℝ) : WithTop ℝ) :=
  ⟨padicValRat p q, padicRatValuation_apply p hq⟩

end PadicRatValuation

section NewtonIndex

/-- Upper bound on primes dividing the numerator or denominator of any nonzero coefficient of
`f : ℚ[X]`. -/
def coeffSupportBound (f : ℚ[X]) : ℕ :=
  ∏ n ∈ f.support, (f.coeff n).num.natAbs * (f.coeff n).den

/-- Defining formula for `Polynomial.coeffSupportBound`. -/
theorem coeffSupportBound_def (f : ℚ[X]) :
    coeffSupportBound f = ∏ n ∈ f.support, (f.coeff n).num.natAbs * (f.coeff n).den := by
  rfl

/-- `coeffSupportBound f` is strictly positive for every `f : ℚ[X]`. -/
theorem coeffSupportBound_pos (f : ℚ[X]) : 0 < coeffSupportBound f :=
  Finset.prod_pos fun n hn ↦ mul_pos
    (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (mem_support_iff.mp hn))) (f.coeff n).den_pos

private noncomputable def realDen (s : ℝ) : ℕ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = s then h.choose.den else 1

private theorem realDen_pos (s : ℝ) : 0 < realDen s := by
  classical
  dsimp [realDen]; split_ifs with h
  · exact h.choose.den_pos
  · exact one_pos

private theorem realDen_ratCast (q : ℚ) : realDen (q : ℝ) = q.den := by
  classical
  dsimp [realDen]; split_ifs with h
  · exact congrArg Rat.den (Rat.cast_injective h.choose_spec)
  · exact absurd ⟨q, rfl⟩ h

private theorem exists_rat_eq_of_mem_newtonSlopes (f : ℚ[X]) (p : ℕ) [Fact p.Prime]
    {s : ℝ} (hs : s ∈ f.newtonSlopes (padicRatValuation p)) :
    ∃ q : ℚ, (q : ℝ) = s := by
  have hne_top : f.newtonPolygon (padicRatValuation p) ≠ ⊤ := fun htop ↦ by
    rcases eq_or_ne f 0 with rfl | hf
    · simp at hs
    · exact newtonPolygon_ne_top_of_ne_zero
        (fun _ hx ↦ (padicRatValuation p).top_iff.mp hx) hf htop
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon hne_top s
  have hcnt : 0 < (f.newtonSlopes (padicRatValuation p)).count s := Multiset.count_pos.mpr hs
  rw [count_newtonSlopes_of_isFiniteFace hface] at hcnt
  have hint : ∀ n : ℕ, padicRatValuation p (f.coeff n) ≠ ⊤ →
      ∃ z : ℤ, padicRatValuation p (f.coeff n) = ((z : ℝ) : WithTop ℝ) := fun n hn ↦
    exists_int_padicRatValuation p fun h0 ↦ hn (by rw [h0, padicRatValuation_zero])
  obtain ⟨q, hqs, _⟩ := (f.isLowerConvexEnvelope_newtonPolygon
    (padicRatValuation p)).exists_rat_eq_and_den_dvd_of_isFiniteFace hint hface (by omega)
  exact ⟨q, hqs⟩

private theorem eq_zero_of_mem_newtonSlopes_of_coeffSupportBound_lt {f : ℚ[X]}
    {p : ℕ} [Fact p.Prime] (hp : coeffSupportBound f < p)
    {s : ℝ} (hs : s ∈ f.newtonSlopes (padicRatValuation p)) : s = 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp at hs
  have hcoeff_zero : ∀ n ∈ f.support, padicRatValuation p (f.coeff n) = 0 := fun n hn ↦ by
    have hfn : f.coeff n ≠ 0 := mem_support_iff.mp hn
    have hnot_mul : ¬ p ∣ (f.coeff n).num.natAbs * (f.coeff n).den := fun h ↦
      Nat.not_dvd_of_pos_of_lt (coeffSupportBound_pos f) hp (h.trans (Finset.dvd_prod_of_mem _ hn))
    rw [padicRatValuation_apply p hfn, (padicValRat.eq_zero_iff hfn).mpr
      ⟨fun h ↦ hnot_mul (dvd_mul_of_dvd_left h _), fun h ↦ hnot_mul (dvd_mul_of_dvd_right h _)⟩,
      Int.cast_zero, WithTop.coe_zero]
  have htr0 : padicRatValuation p f.trailingCoeff = 0 :=
    hcoeff_zero _ (mem_support_iff.mpr (Polynomial.trailingCoeff_ne_zero.mpr hf0))
  have hld0 : padicRatValuation p f.leadingCoeff = 0 :=
    hcoeff_zero _ (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hf0))
  refine (forall_mem_newtonSlopes_eq_iff (htr0 ▸ WithTop.zero_ne_top)
    (hld0 ▸ WithTop.zero_ne_top) (m := 0)).mpr ⟨?_, fun n ↦ ?_⟩ s hs
  · rw [htr0, hld0, WithTop.untop₀_zero, zero_mul, add_zero]
  · rw [htr0, WithTop.untop₀_zero, zero_mul, add_zero, WithTop.coe_zero]
    rcases eq_or_ne (f.coeff n) 0 with h0 | hne
    · rw [h0, padicRatValuation_zero]; exact le_top
    · rw [hcoeff_zero n (mem_support_iff.mpr hne)]

/-- The **Newton index** `N_f` of a rational polynomial `f : ℚ[X]`: the least common multiple of
the denominators of all slopes of the `p`-adic Newton polygons of `f` across all primes `p`. -/
noncomputable def newtonIndex (f : ℚ[X]) : ℕ :=
  (Finset.range (coeffSupportBound f + 1)).lcm fun p ↦
    if hp : p.Prime then
      ((f.newtonSlopes (@padicRatValuation p ⟨hp⟩)).map realDen).lcm
    else 1

private theorem newtonIndex_def (f : ℚ[X]) :
    f.newtonIndex =
      (Finset.range (coeffSupportBound f + 1)).lcm fun p ↦
        if hp : p.Prime then
          ((f.newtonSlopes (@padicRatValuation p ⟨hp⟩)).map realDen).lcm
        else 1 := by
  rfl

private theorem multiset_lcm_pos {m : Multiset ℕ} (hm : ∀ a ∈ m, 0 < a) : 0 < m.lcm := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [Multiset.lcm_eq_zero_iff] at h0
  exact (hm 0 h0).ne' rfl

/-- The Newton index of any rational polynomial is strictly positive. -/
theorem newtonIndex_pos (f : ℚ[X]) : 0 < f.newtonIndex := by
  rw [newtonIndex_def, Finset.lcm_def]
  refine multiset_lcm_pos fun a ha ↦ ?_
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp ha
  split_ifs with hp
  · exact multiset_lcm_pos fun b hb ↦ by
      obtain ⟨s, -, rfl⟩ := Multiset.mem_map.mp hb; exact realDen_pos s
  · exact one_pos

private theorem prime_dvd_multiset_lcm_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (m : Multiset ℕ) :
    ℓ ∣ m.lcm ↔ ∃ a ∈ m, ℓ ∣ a := by
  induction m using Multiset.induction_on with
  | empty => simp [hℓ.ne_one]
  | cons x m ih =>
    rw [Multiset.lcm_cons]
    refine ⟨fun hd ↦ ?_, fun ⟨a, ha, hla⟩ ↦ ?_⟩
    · rcases hℓ.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul x m.lcm)) with hx | hm
      · exact ⟨x, Multiset.mem_cons_self _ _, hx⟩
      · obtain ⟨a, ha, hla⟩ := ih.mp hm; exact ⟨a, Multiset.mem_cons_of_mem ha, hla⟩
    · rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact hla.trans (Nat.dvd_lcm_left a m.lcm)
      · exact (ih.mpr ⟨a, ha, hla⟩).trans (Nat.dvd_lcm_right x m.lcm)

private theorem prime_dvd_finset_lcm_iff {β : Type*} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (s : Finset β) (g : β → ℕ) :
    ℓ ∣ s.lcm g ↔ ∃ b ∈ s, ℓ ∣ g b := by
  rw [Finset.lcm_def, prime_dvd_multiset_lcm_iff hℓ]
  simp only [Multiset.mem_map, Finset.mem_val]
  exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨b, hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨g b, ⟨b, hb, rfl⟩, h⟩⟩

/-- A prime `ℓ` divides `f.newtonIndex` if and only if there is some prime `p` and some finite
`p`-adic Newton slope `q : ℚ` of `f` such that `ℓ ∣ q.den`. -/
theorem prime_dvd_newtonIndex_iff {f : ℚ[X]} {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∣ f.newtonIndex ↔
      ∃ (p : ℕ) (_ : Fact p.Prime) (q : ℚ),
        (q : ℝ) ∈ f.newtonSlopes (padicRatValuation p) ∧ ℓ ∣ q.den := by
  rw [newtonIndex_def, prime_dvd_finset_lcm_iff hℓ]
  constructor
  · rintro ⟨p, _, hp_dvd⟩
    split_ifs at hp_dvd with hp
    · rw [prime_dvd_multiset_lcm_iff hℓ] at hp_dvd
      obtain ⟨d, hd_mem, hℓd⟩ := hp_dvd
      obtain ⟨s, hs_mem, rfl⟩ := Multiset.mem_map.mp hd_mem
      obtain ⟨q, rfl⟩ := @exists_rat_eq_of_mem_newtonSlopes f p ⟨hp⟩ s hs_mem
      rw [realDen_ratCast] at hℓd
      exact ⟨p, ⟨hp⟩, q, hs_mem, hℓd⟩
    · exact absurd hp_dvd hℓ.not_dvd_one
  · rintro ⟨p, hp, q, hq_mem, hℓq⟩
    by_cases hp_le : p ≤ coeffSupportBound f
    · refine ⟨p, Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), ?_⟩
      split_ifs with hp'
      · have hval : (@padicRatValuation p ⟨hp'⟩) = (@padicRatValuation p hp) := rfl
        rw [hval, prime_dvd_multiset_lcm_iff hℓ]
        exact ⟨q.den, Multiset.mem_map.mpr ⟨(q : ℝ), hq_mem, realDen_ratCast q⟩, hℓq⟩
      · exact absurd hp.out hp'
    · have hq0 := eq_zero_of_mem_newtonSlopes_of_coeffSupportBound_lt (not_le.mp hp_le) hq_mem
      rw [Rat.cast_eq_zero.mp hq0, Rat.den_zero] at hℓq
      exact absurd hℓq hℓ.not_dvd_one

end NewtonIndex

end Polynomial

namespace Polynomial.Gal

open TauCeti

attribute [local instance] Gal.splits_ℚ_ℂ

private theorem prime_dvd_natCard_gal_of_prime_dvd_newtonIndex {f : ℚ[X]} (hirr : Irreducible f)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ f.newtonIndex) :
    ℓ ∣ Nat.card f.Gal := by
  obtain ⟨p, hp, q, hq_mem, hℓ_den⟩ := (Polynomial.prime_dvd_newtonIndex_iff hℓ).mp hdvd
  set f_p := f.map (algebraMap ℚ ℚ_[p])
  have hfp0 : f_p ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
  have hfp_slopes : (q : ℝ) ∈ f_p.newtonSlopes (padicRealValuation p) :=
    (f.newtonSlopes_map (padicRatValuation p) (algebraMap ℚ ℚ_[p])
      (fun r ↦ (padicRatValuation_ratCast p r).symm)) ▸ hq_mem
  have hfp_c0 : f_p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, _root_.map_ne_zero]
    intro hc0
    obtain ⟨q₀, hq₀⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hirr.isUnit_or_isUnit hq₀ with hX | ⟨u, hu⟩
    · exact Polynomial.not_isUnit_X hX
    · have hdeg1 : f.natDegree = 1 := by
        rw [hq₀, ← hu, Polynomial.natDegree_mul Polynomial.X_ne_zero u.ne_zero,
          Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
      obtain ⟨c, d, hcd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg1.le
      have hd0 : d = 0 := by simpa [hcd] using hc0
      have hf_eq : f = Polynomial.monomial 1 c := by simp [hcd, hd0, Polynomial.C_mul_X_eq_monomial]
      rw [hf_eq, Polynomial.newtonSlopes_monomial] at hq_mem
      exact Multiset.notMem_zero _ hq_mem
  obtain ⟨h, ⟨hfin, hc0, hslopes, hprod⟩, -⟩ :=
    Polynomial.existsUnique_C_mul_finprod_eq (padicRealValuation p)
      (Nat.one_lt_cast.mpr hp.out.one_lt)
      (fun _ hx ↦ norm_eq_rpow_neg_padicRealValuation hx) hfp_c0
  set f₀ := ∏ᶠ m, h m
  have hf₀_pure : f₀.IsPureSlopeFactorization (padicRealValuation p) h := ⟨hfin, hc0, hslopes, rfl⟩
  have hv0 : ∀ x : ℚ_[p], padicRealValuation p x = ⊤ → x = 0 :=
    fun _ hx ↦ (padicRealValuation p).top_iff.mp hx
  have hfp_eq : f_p = C (f_p.coeff 0) * f₀ := hprod.symm
  have hf₀_slopes : f₀.newtonSlopes (padicRealValuation p) =
      f_p.newtonSlopes (padicRealValuation p) := by
    rw [hfp_eq, Polynomial.newtonSlopes_C_mul f₀ (padicRealValuation p)
      ((padicRealValuation p).ne_top_iff.mpr hfp_c0)]
  have hhq_deg : 0 < (h (q : ℝ)).natDegree := by
    rw [hf₀_pure.natDegree_apply hv0 (q : ℝ), hf₀_slopes]
    exact Multiset.count_pos.mpr hfp_slopes
  have hhq_ne_zero : h (q : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hhq_deg
  have hhq_not_unit : ¬ IsUnit (h (q : ℝ)) := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hg_irr, hg_dvd_hq⟩ := WfDvdMonoid.exists_irreducible_factor hhq_not_unit hhq_ne_zero
  have hg_dvd_fp : g ∣ f_p :=
    hfp_eq ▸ dvd_mul_of_dvd_right (hg_dvd_hq.trans (hf₀_pure.dvd (q : ℝ))) _
  have hℓ_dvd_g : ℓ ∣ g.natDegree := hℓ_den.trans
    (Polynomial.den_dvd_natDegree_of_dvd (fun _ hx ↦ exists_int_padicRealValuation hx)
      (by simp [hc0 (q : ℝ)]) (hslopes (q : ℝ)) hg_dvd_hq)
  let E := f_p.SplittingField
  have hg_splits : (g.map (algebraMap ℚ_[p] E)).Splits :=
    (Polynomial.SplittingField.splits f_p).of_dvd (Polynomial.map_ne_zero hfp0)
      (Polynomial.map_dvd (algebraMap ℚ_[p] E) hg_dvd_fp)
  obtain ⟨α, hα⟩ := hg_splits.exists_eval_eq_zero
    (Polynomial.natDegree_pos_iff_degree_pos.mp
      (by rw [Polynomial.natDegree_map]; exact hg_irr.natDegree_pos)).ne'
  rw [Polynomial.eval_map_algebraMap] at hα
  have hminpoly_deg : (minpoly ℚ_[p] α).natDegree = g.natDegree := by
    rw [(minpoly.eq_of_irreducible hg_irr hα).symm, mul_comm,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_irr.ne_zero))]
  have hfinE : FiniteDimensional ℚ_[p] E := Polynomial.IsSplittingField.finiteDimensional E f_p
  let Kα := IntermediateField.adjoin ℚ_[p] ({α} : Set E)
  have hg_dvd_finrank : g.natDegree ∣ Module.finrank ℚ_[p] E := ⟨Module.finrank Kα E, by
    rw [← Module.finrank_mul_finrank ℚ_[p] Kα E,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hminpoly_deg]⟩
  have hℓ_dvd_fpgal : ℓ ∣ Nat.card f_p.Gal := by
    rw [Polynomial.Gal.card_of_separable hirr.separable.map]
    exact hℓ_dvd_g.trans hg_dvd_finrank
  have hf_splits_E : Fact ((f.map (algebraMap ℚ E)).Splits) := ⟨by
    rw [show f.map (algebraMap ℚ E) = f_p.map (algebraMap ℚ_[p] E) by
      rw [Polynomial.map_map, IsScalarTower.algebraMap_eq ℚ ℚ_[p] E]]
    exact Polynomial.SplittingField.splits f_p⟩
  let restrictQ : f_p.Gal →* Gal(E/ℚ) :=
    { toFun := fun σ ↦ σ.restrictScalars ℚ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let ψ : f_p.Gal →* f.Gal := (Gal.restrict f E).comp restrictQ
  have hψ_inj : Function.Injective ψ := fun σ τ hστ ↦ by
    ext x hx
    have hx_f : x ∈ f.rootSet E := by
      have hroot_eq : f_p.rootSet E = f.rootSet E := by dsimp [f_p]; rw [Polynomial.rootSet_map]
      exact hroot_eq ▸ hx
    have heq := congrArg
      (fun g : f.Gal ↦ ((Gal.galActionHom f E g ⟨x, hx_f⟩ : f.rootSet E) : E)) hστ
    simp only [ψ, MonoidHom.comp_apply, Gal.galActionHom_restrict] at heq
    exact heq
  exact hℓ_dvd_fpgal.trans (Subgroup.card_dvd_of_injective ψ hψ_inj)

/-- **Jordan's `p`-adic Newton polygon criterion for `Aₙ`.** If `f : ℚ[X]` is irreducible of
degree `n` and `ℓ` is a prime dividing `f.newtonIndex` with `ℓ + 3 ≤ n < 2 * ℓ`, then the
Galois group of `f` over `ℚ` contains the alternating group on its complex roots. -/
theorem alternatingGroup_le_range_galActionHom_of_prime_dvd_newtonIndex
    {f : ℚ[X]} (hirr : Irreducible f) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlt : f.natDegree < 2 * ℓ) (hle : ℓ + 3 ≤ f.natDegree)
    (hdvd : ℓ ∣ f.newtonIndex) :
    alternatingGroup (f.rootSet ℂ) ≤ (Gal.galActionHom f ℂ).range := by
  have hℓ_gal : ℓ ∣ Nat.card f.Gal :=
    prime_dvd_natCard_gal_of_prime_dvd_newtonIndex hirr hℓ hdvd
  have hcard_range : Fintype.card (Gal.galActionHom f ℂ).range = Nat.card f.Gal :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_congr
      (Equiv.ofInjective (Gal.galActionHom f ℂ) (Gal.galActionHom_injective f ℂ)).symm)
  have hp_fact : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨σ, hσord⟩ := exists_prime_orderOf_dvd_card ℓ (hcard_range.symm ▸ hℓ_gal)
  have hcard_roots : Nat.card (f.rootSet ℂ) = f.natDegree := by
    rw [Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hirr.separable Fact.out]
  exact Equiv.Perm.alternatingGroup_le_of_isPretransitive_of_prime_dvd_orderOf
    (isPretransitive_range_galActionHom ℂ hirr) hℓ (hcard_roots ▸ hlt) (hcard_roots ▸ hle)
    σ.property (by simpa using hσord.symm.dvd)

/-- **Jordan's `p`-adic Newton polygon criterion for `Sₙ`.** If `f : ℚ[X]` is irreducible of
degree `n`, `ℓ` is a prime dividing `f.newtonIndex` with `ℓ + 3 ≤ n < 2 * ℓ`, and `f.discr` is
not a square in `ℚ`, then `Gal(f/ℚ)` induces the full symmetric group on the complex roots
of `f`. -/
theorem surjective_galActionHom_of_prime_dvd_newtonIndex_of_not_isSquare_discr
    {f : ℚ[X]} (hirr : Irreducible f) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlt : f.natDegree < 2 * ℓ) (hle : ℓ + 3 ≤ f.natDegree)
    (hdvd : ℓ ∣ f.newtonIndex) (hnsq : ¬ IsSquare f.discr) :
    Function.Surjective (Gal.galActionHom f ℂ) := by
  have hA := alternatingGroup_le_range_galActionHom_of_prime_dvd_newtonIndex hirr hℓ hlt hle hdvd
  have hnotA : ¬ (Gal.galActionHom f ℂ).range ≤ alternatingGroup (f.rootSet ℂ) := by
    rwa [← Gal.sign_eq_one_iff_range_le_alternatingGroup f ℂ,
      ← hirr.separable.isSquare_discr_iff_sign_eq_one (by simp)]
  rw [← MonoidHom.range_eq_top]
  exact Equiv.Perm.eq_top_of_alternatingGroup_le_of_not_le hA hnotA

/-! ### Concrete witness -/

private theorem padicRatValuation_natCast_of_not_dvd (p : ℕ) [Fact p.Prime]
    {n : ℕ} (hn0 : n ≠ 0) (hdvd : ¬ p ∣ n) : padicRatValuation p n = 0 := by
  rw [padicRatValuation_natCast, ite_eq_right hn0, multiplicity_eq_zero_of_not_dvd hdvd,
    Nat.cast_zero, WithTop.coe_zero]

private theorem five_dvd_neg_one_fifth_den : 5 ∣ (-1 / 5 : ℚ).den := by
  have h : (-1 / 5 : ℚ) = mkRat (-1) 5 := by norm_num
  rw [h]; decide

private theorem zmod5_sign_eight : ((-1 : ZMod 5) ^ (8 * (8 - 1) / 2)) = 1 := by decide

private theorem zmod5_four_pow_five : ((4 : ZMod 5) ^ 5) = 4 := by decide

private theorem zmod5_f5_eval_four : (4 : ZMod 5) ^ 8 + (4 : ZMod 5) ^ 3 + 2 = 2 := by decide

private theorem zmod5_res_eval :
    (3 : ZMod 5) ^ 8 * ((-1) ^ (8 * 2) * 2 ^ 2 * ((-1) ^ (8 * 5) * 2 ^ 5)) = 3 := by decide

private theorem zmod5_not_isSquare_three : ¬ IsSquare (3 : ZMod 5) := by decide

/-- **Degree-8 Newton index witness.** The Eisenstein polynomial `X ^ 8 + 6 * X ^ 3 + 12` over `ℚ`
is irreducible (Eisenstein at `3`), has `2`-adic Newton slopes `-1/3` and `-1/5`
(so `5 ∣ newtonIndex`), and has non-square discriminant (`discr ≡ 3 [MOD 5]`), so Jordan's
Newton polygon criterion yields full Galois group `S₈`. -/
theorem surjective_galActionHom_X_pow_eight_add_six_mul_X_pow_three_add_twelve :
    Function.Surjective
      (Gal.galActionHom (X ^ 8 + 6 * X ^ 3 + 12 : ℚ[X]) ℂ) := by
  set f : ℚ[X] := X ^ 8 + 6 * X ^ 3 + 12
  have hf_eq : f = X ^ 8 + C 6 * X ^ 3 + C 12 := by dsimp [f]; simp only [← C_ofNat]
  have hf_deg : f.natDegree = 8 := by dsimp [f]; compute_degree!
  have hf_mon : f.Monic := by dsimp [f]; rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hirr : Irreducible f := by
    refine irreducible_of_eisenstein (v := padicRatValuation 3)
      (fun _ hx ↦ exists_int_padicRatValuation 3 hx) ?_ ?_ ?_
    · rw [hf_mon.leadingCoeff, padicRatValuation_one]
    · have hc0 : f.coeff 0 = ((3 : ℕ) : ℚ) * ((4 : ℕ) : ℚ) := by dsimp [f]; norm_num
      rw [hc0, (padicRatValuation 3).map_mul, padicRatValuation_p 3,
        padicRatValuation_natCast_of_not_dvd 3 (by decide) (by decide)]
      simp
    · intro n hn0 hn8
      rw [hf_deg] at hn8
      rcases eq_or_ne n 3 with rfl | h3
      · have hc3 : f.coeff 3 = ((3 : ℕ) : ℚ) * ((2 : ℕ) : ℚ) := by rw [hf_eq]; norm_num
        rw [hc3, (padicRatValuation 3).map_mul, padicRatValuation_p 3,
          padicRatValuation_natCast_of_not_dvd 3 (by decide) (by decide)]
        simp
      · have hc0' : f.coeff n = 0 := by
          rw [hf_eq, coeff_add, coeff_add, coeff_X_pow, ite_eq_right hn8.ne, coeff_C_mul_X_pow,
            ite_eq_right h3, coeff_C, ite_eq_right hn0.ne', add_zero, add_zero]
        rw [hc0', padicRatValuation_zero]; exact le_top
  have hdvd : 5 ∣ f.newtonIndex := by
    rw [prime_dvd_newtonIndex_iff Nat.prime_five]
    refine ⟨2, ⟨Nat.prime_two⟩, -1 / 5, ?_, five_dvd_neg_one_fifth_den⟩
    set v := padicRatValuation 2
    have hc0 : v (f.coeff 0) = 2 := by
      have h12 : f.coeff 0 = ((2 : ℕ) : ℚ) ^ 2 * ((3 : ℕ) : ℚ) := by dsimp [f]; norm_num
      rw [h12, v.map_mul, v.map_pow, padicRatValuation_p 2,
        padicRatValuation_natCast_of_not_dvd 2 (by decide) (by decide)]
      norm_num
    have hc3 : v (f.coeff 3) = 1 := by
      have h6 : f.coeff 3 = ((2 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) := by dsimp [f]; norm_num
      rw [h6, v.map_mul, padicRatValuation_p 2,
        padicRatValuation_natCast_of_not_dvd 2 (by decide) (by decide)]
      norm_num
    have hc8 : v (f.coeff 8) = 0 := by
      rw [show f.coeff 8 = 1 by dsimp [f]; simp, v.map_one]
    let fL : ℕ → ℝ := fun n ↦ (8 : ℝ) / 5 + (-1 / 5 : ℝ) * n
    let L : ℕ → WithTop ℝ := fun n ↦ (fL n : WithTop ℝ)
    have hL_le : L ≤ f.newtonPolygon v := by
      refine le_newtonPolygon (isConvexSeq_affine (8 / 5) (-1 / 5)) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | h0
      · rw [hc0]; exact WithTop.coe_le_coe.mpr (by dsimp [fL]; norm_num)
      rcases eq_or_ne n 3 with rfl | h3
      · rw [hc3]; exact WithTop.coe_le_coe.mpr (by dsimp [fL]; norm_num)
      rcases eq_or_ne n 8 with rfl | h8
      · rw [hc8]; exact WithTop.coe_le_coe.mpr (by dsimp [fL]; norm_num)
      have hc_other : f.coeff n = 0 := by
        rw [hf_eq, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
        simp [h0, h3, h8]
      rw [hc_other, v.map_zero]; exact le_top
    have hnp3 : f.newtonPolygon v 3 = L 3 := le_antisymm
      ((hc3 ▸ f.newtonPolygon_le v 3).trans (WithTop.coe_le_coe.mpr (by dsimp [fL]; norm_num)))
      (hL_le 3)
    have hnp8 : f.newtonPolygon v 8 = L 8 := le_antisymm
      ((hc8 ▸ f.newtonPolygon_le v 8).trans (WithTop.coe_le_coe.mpr (by dsimp [fL]; norm_num)))
      (hL_le 8)
    have hnp4 : f.newtonPolygon v 4 = L 4 :=
      (f.isConvexSeq_newtonPolygon v).eq_affine_of_affine_le hnp3 hnp8 (by omega) (by omega)
        (hL_le 4)
    have h3_edge : 3 ∈ finiteEdges (f.newtonPolygon v) := by
      rw [finiteEdges_newtonPolygon f v (fun _ hx ↦ v.top_iff.mp hx),
        natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by dsimp [f]; norm_num), hf_deg]
      decide
    rw [mem_newtonSlopes]
    refine ⟨3, h3_edge, ?_⟩
    have h4 : (L 4).untop₀ = (4 : ℝ) / 5 := by
      change WithTop.untop₀ (((8 : ℝ) / 5 + (-1 / 5 : ℝ) * (4 : ℕ) : ℝ) : WithTop ℝ) = 4 / 5
      rw [WithTop.untop₀_coe]; norm_num
    have h3 : (L 3).untop₀ = (1 : ℝ) := by
      change WithTop.untop₀ (((8 : ℝ) / 5 + (-1 / 5 : ℝ) * (3 : ℕ) : ℝ) : WithTop ℝ) = 1
      rw [WithTop.untop₀_coe]; norm_num
    rw [unitSlope_def, hnp4, hnp3, h4, h3]; norm_num
  have hnsq : ¬ IsSquare f.discr := by
    let fZ : ℤ[X] := X ^ 8 + 6 * X ^ 3 + 12
    rw [show f = fZ.map (Int.castRingHom ℚ) by dsimp [f, fZ]; simp, isSquare_discr_map_rat_iff]
    rintro ⟨d, hd⟩
    have hfZ_deg : fZ.natDegree = 8 := by dsimp [fZ]; compute_degree!
    have hfZ_mon : fZ.Monic := by
      dsimp [fZ]; rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
    have h5_prime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let φ := Int.castRingHom (ZMod 5)
    have hdeg5 : (fZ.map φ).natDegree = fZ.natDegree := hfZ_mon.natDegree_map φ
    have hdiscr5 : (fZ.map φ).discr = (3 : ZMod 5) := by
      have hres := (hfZ_mon.map φ).resultant_deriv
      rw [hdeg5.trans hfZ_deg, zmod5_sign_eight, one_mul] at hres
      rw [← hres]
      have hf5 : fZ.map φ = X ^ 8 + X ^ 3 + 2 := by
        dsimp [fZ, φ]
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_ofNat]
        rw [show (6 : (ZMod 5)[X]) = 1 by rw [← C_ofNat, ← C_1]; congr 1,
          show (12 : (ZMod 5)[X]) = 2 by rw [← C_ofNat, ← C_ofNat]; congr 1, one_mul]
      have hbin5 : (X - C (4 : ZMod 5) : (ZMod 5)[X]) ^ 5 = X ^ 5 + 1 := by
        rw [sub_pow_char, ← C_pow, zmod5_four_pow_five, C_ofNat,
          show (4 : (ZMod 5)[X]) = -1 by rw [← C_1, ← C_neg, ← C_ofNat]; congr 1,
          sub_neg_eq_add]
      have hdf5 : derivative (X ^ 8 + X ^ 3 + 2 : (ZMod 5)[X]) =
          C (3 : ZMod 5) * (X ^ 2 * (X - C (4 : ZMod 5)) ^ 5) := by
        rw [derivative_add, derivative_add, derivative_X_pow, derivative_X_pow,
          derivative_ofNat, add_zero, hbin5]
        have h8 : ((8 : ℕ) : ZMod 5) = 3 := rfl
        have h3 : ((3 : ℕ) : ZMod 5) = 3 := rfl
        rw [h8, h3]; ring
      rw [hf5, hdf5]
      have hdeg_f5 : (X ^ 8 + X ^ 3 + 2 : (ZMod 5)[X]).natDegree ≤ 8 := by compute_degree!
      have hdeg_x2 : (X ^ 2 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
      have hdeg_sub : ((X - C (4 : ZMod 5) : (ZMod 5)[X]) ^ 5).natDegree = 5 := by compute_degree!
      rw [resultant_C_mul_right,
        show (8 - 1 : ℕ) = (X ^ 2 : (ZMod 5)[X]).natDegree +
          ((X - C (4 : ZMod 5) : (ZMod 5)[X]) ^ 5).natDegree by rw [hdeg_x2, hdeg_sub],
        resultant_mul_right _ _ _ 8 hdeg_f5, hdeg_x2, hdeg_sub,
        resultant_X_pow_right _ 8 2 hdeg_f5, resultant_X_sub_C_pow_right _ 4 8 5 hdeg_f5,
        show (X ^ 8 + X ^ 3 + 2 : (ZMod 5)[X]).coeff 0 = 2 by simp,
        show (X ^ 8 + X ^ 3 + 2 : (ZMod 5)[X]).eval 4 = 2 by simpa using zmod5_f5_eval_four]
      exact zmod5_res_eval
    have hsq5 : IsSquare (3 : ZMod 5) := by
      rw [← hdiscr5, discr_map_of_natDegree_eq φ hdeg5, hd, map_mul]; exact ⟨φ d, rfl⟩
    exact absurd hsq5 zmod5_not_isSquare_three
  exact surjective_galActionHom_of_prime_dvd_newtonIndex_of_not_isSquare_discr
    hirr Nat.prime_five (by rw [hf_deg]; decide) (by rw [hf_deg]) hdvd hnsq

end Polynomial.Gal
