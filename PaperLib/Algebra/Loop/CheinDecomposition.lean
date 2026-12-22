module

public import PaperLib.Algebra.Loop.CheinLoop
public import PaperLib.Algebra.Loop.CheinRALoop
public import Mathlib.GroupTheory.PGroup

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Primary Decomposition and Direct-Product Splitting of Chein RA-Loops

Primary decomposition for finite groups `G` with Klein-four central quotient
`G / Z(G) ≅ (ℤ/2ℤ)²` and direct-product splitting of finite Chein RA-loops
(`[JesLeaMil95, Theorem 1.1]`):

- Every finite group `G` with `G / Z(G) ≅ (ℤ/2ℤ)²` splits as `G ≃* P × A`, where `P ≤ G` is a
  `2`-subgroup with Klein-four central quotient and `A ≤ Z(G)` has odd order
  (`Loop.IsKleinFourCentralQuotient.exists_prod_twoGroup_oddCenter`).
- Any multiplicative group isomorphism induces a Chein loop isomorphism
  (`Loop.CheinLoop.ofMulEquiv`), and splitting an odd-order abelian direct factor gives
  `CheinLoop (P × A) hVPA (p₀, a₀) ≃* CheinLoop P hVP p₀ × A`
  (`Loop.CheinLoop.mulEquivProd`, `Loop.CheinLoop.mulEquiv_prod_of_mulEquiv`).
- Combining with `Loop.IsRALoop.exists_cheinLoop_mulEquiv`, every finite nonassociative RA-loop
  is isomorphic to `CheinLoop P hVP p₀ × A` for a finite `2`-group `P` with Klein-four central
  quotient, `p₀ ∈ Z(P)`, and an odd-order abelian group `A`
  (`Loop.IsRALoop.exists_prod_cheinLoop_twoGroup`).

## Main declarations

- `Loop.IsKleinFourCentralQuotient.exists_prod_twoGroup_oddCenter`: splitting of a finite group
  with Klein-four central quotient into a `2`-group and a central odd-order abelian factor.
- `Loop.CheinLoop.ofMulEquiv`, `Loop.CheinLoop.mulEquivProd`,
  `Loop.CheinLoop.mulEquiv_prod_of_mulEquiv`: functoriality and odd-abelian direct-product
  splitting for Chein loops.
- `Loop.IsRALoop.exists_prod_cheinLoop_twoGroup`: finite Jespers–Leal–Milies structure
  classification `L ≃* CheinLoop P hVP p₀ × A`.
- `Loop.CheinLoop.dihedralFourProdZMod3_witness`: concrete `48`-element splitting witness on
  `DihedralGroup 4 × Multiplicative (ZMod 3)`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Loop

open scoped commutatorElement

section FiniteDecomposition

private theorem mul_center_comm' {G : Type u} [Group G] {z : G} (hz : z ∈ Subgroup.center G)
    (x : G) : x * z = z * x :=
  Subgroup.mem_center_iff.mp hz x

private theorem pow_mul_two_pow_decomp : ∀ n : ℕ, 0 < n →
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m
  | 0, h => absurd rfl (Nat.ne_of_gt h)
  | n + 1, _ => by
      by_cases he : Even (n + 1)
      · obtain ⟨n', hn'⟩ := he
        have hn'_lt : n' < n + 1 := by omega
        have hn'_pos : 0 < n' := by omega
        obtain ⟨k, m, hm, rfl⟩ := pow_mul_two_pow_decomp n' hn'_pos
        exact ⟨k + 1, m, hm, by rw [hn']; ring⟩
      · exact ⟨0, n + 1, Nat.not_even_iff_odd.mp he, by simp⟩
termination_by n => n

private theorem orderOf_subgroup_coe {G : Type u} [Group G] (H : Subgroup G) (a : H) :
    orderOf a = orderOf (a : G) := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one]; exact Subtype.ext (pow_orderOf_eq_one (a : G))
  · rw [orderOf_dvd_iff_pow_eq_one]
    exact congrArg Subtype.val (pow_orderOf_eq_one a)

private theorem odd_of_dvd_odd {k m : ℕ} (hm : Odd m) (hd : k ∣ m) : Odd k := by
  by_contra hnot
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
  obtain ⟨q, hq⟩ := hd
  exact (Nat.not_even_iff_odd.mpr hm) ⟨t * q, by rw [hq, ht]; ring⟩

private theorem subgroup_sq_two_pow {G : Type u} [Group G] (hV4 : IsKleinFourCentralQuotient G)
    (x y : G) : (x * y) ^ 2 = ⁅x, y⁆ * (x ^ 2 * y ^ 2) := by
  have hc := hV4.commutatorElement_mem_center x y
  have hswap : y * x = ⁅x, y⁆ * (x * y) := by
    rw [hV4.commutatorElement_comm x y]
    simp only [commutatorElement_def, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  calc (x * y) ^ 2 = x * (y * x) * y := by simp only [sq, mul_assoc]
    _ = x * (⁅x, y⁆ * (x * y)) * y := by rw [hswap]
    _ = (⁅x, y⁆ * (x * (x * y))) * y := by
        rw [← mul_assoc x ⁅x, y⁆ (x * y), mul_center_comm' hc x, mul_assoc ⁅x, y⁆ x (x * y)]
    _ = ⁅x, y⁆ * (x ^ 2 * y ^ 2) := by simp only [sq, mul_assoc]

/-- Every finite group `G` with Klein-four central quotient `G / Z(G) ≅ (ℤ/2ℤ)²` decomposes as
`G ≃* P × A`, where `P ≤ G` is a `2`-subgroup with Klein-four central quotient and `A ≤ Z(G)`
has odd order. -/
theorem IsKleinFourCentralQuotient.exists_prod_twoGroup_oddCenter
    {G : Type u} [Group G] [Finite G] (hV4 : IsKleinFourCentralQuotient G) :
    ∃ P A : Subgroup G,
      IsKleinFourCentralQuotient P ∧ IsPGroup 2 P ∧ Odd (Nat.card A) ∧
        A ≤ Subgroup.center G ∧ Nonempty (G ≃* P × A) := by
  have odd_mem_center : ∀ x : G, Odd (orderOf x) → x ∈ Subgroup.center G := fun x hx ↦ by
    obtain ⟨t, ht⟩ := hx
    have hpow : (x ^ 2) ^ (t + 1) = x := by
      rw [← pow_mul, show 2 * (t + 1) = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one,
        one_mul]
    exact hpow ▸ Subgroup.pow_mem _ (hV4.sq_mem_center x) (t + 1)
  let P : Subgroup G :=
    { carrier := {x : G | ∃ k : ℕ, x ^ (2 ^ k) = 1}
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by rintro x ⟨k, hk⟩; exact ⟨k, by rw [inv_pow, hk, inv_one]⟩
      mul_mem' := by
        rintro x y ⟨k₁, hx⟩ ⟨k₂, hy⟩
        let m := max k₁ k₂ + 1
        refine ⟨m + 1, ?_⟩
        rw [pow_succ', pow_mul, subgroup_sq_two_pow hV4 x y]
        have hc1 : Commute ⁅x, y⁆ (x ^ 2 * y ^ 2) :=
          (Subgroup.mem_center_iff.mp (hV4.commutatorElement_mem_center x y) _).symm
        have hc2 : Commute (x ^ 2) (y ^ 2) :=
          (Subgroup.mem_center_iff.mp (hV4.sq_mem_center x) _).symm
        rw [hc1.mul_pow, hc2.mul_pow]
        have hcom : ⁅x, y⁆ ^ (2 ^ m) = 1 := by
          have hm : 2 ^ m = 2 * 2 ^ (max k₁ k₂) := by simp [m, pow_succ']
          rw [hm, pow_mul, hV4.commutatorElement_sq, one_pow]
        have hx' : (x ^ 2) ^ (2 ^ m) = 1 := by
          have hd : 2 ^ k₁ ∣ 2 * 2 ^ m := by
            rw [← pow_succ']
            exact Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hd
          rw [← pow_mul, hq, pow_mul, hx, one_pow]
        have hy' : (y ^ 2) ^ (2 ^ m) = 1 := by
          have hd : 2 ^ k₂ ∣ 2 * 2 ^ m := by
            rw [← pow_succ']
            exact Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hd
          rw [← pow_mul, hq, pow_mul, hy, one_pow]
        rw [hcom, hx', hy', mul_one, mul_one] }
  let A : Subgroup G :=
    { carrier := {x : G | Odd (orderOf x)}
      one_mem' := by simp
      inv_mem' := by intro x hx; simpa only [Set.mem_ofPred_eq, orderOf_inv] using hx
      mul_mem' := by
        intro x y hx hy
        have hc : Commute x y := (Subgroup.mem_center_iff.mp (odd_mem_center x hx) y).symm
        have hpow : (x * y) ^ (orderOf x * orderOf y) = 1 := by
          rw [hc.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
            mul_comm (orderOf x) (orderOf y), pow_mul, pow_orderOf_eq_one, one_pow]
        exact odd_of_dvd_odd (hx.mul hy) (orderOf_dvd_of_pow_eq_one hpow) }
  have hP2 : IsPGroup 2 P := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine IsPGroup.iff_orderOf.mpr fun g ↦ ?_
    obtain ⟨k, hk⟩ := g.property
    have hgpow : g ^ (2 ^ k) = 1 := Subtype.ext hk
    obtain ⟨k₁, _, hk₁⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hgpow)
    exact ⟨k₁, hk₁⟩
  have hAC : A ≤ Subgroup.center G := fun x hx ↦ odd_mem_center x hx
  have hAodd : Odd (Nat.card A) := by
    by_contra hnot
    have hev : 2 ∣ Nat.card A := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 hev
    rw [orderOf_subgroup_coe] at ha
    have hodd : Odd (orderOf (a : G)) := a.property
    rw [ha] at hodd
    exact (by decide : ¬ Odd 2) hodd
  let mulHom : P × A →* G :=
    { toFun := fun pa ↦ pa.1.val * pa.2.val
      map_one' := mul_one 1
      map_mul' := fun pa₁ pa₂ ↦ by
        have ha1 := hAC pa₁.2.property
        have ha2 := hAC pa₂.2.property
        calc (pa₁.1.val * pa₂.1.val) * (pa₁.2.val * pa₂.2.val)
            = pa₁.1.val * (pa₂.1.val * pa₁.2.val) * pa₂.2.val := by simp only [mul_assoc]
          _ = pa₁.1.val * (pa₁.2.val * pa₂.1.val) * pa₂.2.val := by
              rw [mul_center_comm' ha1 pa₂.1.val]
          _ = (pa₁.1.val * pa₁.2.val) * (pa₂.1.val * pa₂.2.val) := by simp only [mul_assoc] }
  have hbij : Function.Bijective mulHom := by
    refine ⟨(injective_iff_map_eq_one mulHom).mpr fun ⟨p, a⟩ hpa ↦ ?_, fun g ↦ ?_⟩
    · have hp_eq : p.val = a.val⁻¹ := eq_inv_of_mul_eq_one_left hpa
      have ha_odd : Odd (orderOf a.val) := a.property
      have hp_odd : Odd (orderOf p.val) := by
        simpa only [hp_eq, orderOf_inv] using ha_odd
      obtain ⟨k, hk⟩ := p.property
      have hdvd : orderOf p.val ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
      have hord1 : orderOf p.val = 1 := by
        have hp_le : orderOf p.val ∣ 2 ^ k := hdvd
        obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp_le
        rw [hm] at hp_odd ⊢
        cases m with
        | zero => rfl
        | succ m' =>
            exfalso
            exact (Nat.not_even_iff_odd.mpr hp_odd) ⟨2 ^ m', by rw [pow_succ', two_mul]⟩
      have hp1 : p = 1 := Subtype.ext (orderOf_eq_one_iff.mp hord1)
      have ha1 : a = 1 := Subtype.ext (by
        have h : p.val * a.val = 1 := hpa
        rwa [congrArg Subtype.val hp1, Subgroup.coe_one, one_mul] at h)
      exact Prod.ext hp1 ha1
    · obtain ⟨k, m, hm, hord⟩ := pow_mul_two_pow_decomp (orderOf g) (orderOf_pos g)
      have hcop : Nat.Coprime (2 ^ k) m :=
        Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr (even_iff_two_dvd.not.mp
          (Nat.not_even_iff_odd.mpr hm)))
      have hbez : (1 : ℤ) = (2 ^ k : ℤ) * Int.gcdA (2 ^ k : ℤ) (m : ℤ) +
          (m : ℤ) * Int.gcdB (2 ^ k : ℤ) (m : ℤ) := by
        have h := Int.gcd_eq_gcd_ab (2 ^ k : ℤ) (m : ℤ)
        rw [show Int.gcd (2 ^ k : ℤ) (m : ℤ) = 1 from by exact_mod_cast hcop.gcd_eq_one] at h
        simpa only [Nat.cast_one] using h
      let u := Int.gcdA (2 ^ k : ℤ) (m : ℤ)
      let v := Int.gcdB (2 ^ k : ℤ) (m : ℤ)
      let p : G := g ^ ((m : ℤ) * v)
      let a : G := g ^ ((2 ^ k : ℤ) * u)
      have hordZ : (orderOf g : ℤ) = (2 ^ k : ℤ) * (m : ℤ) := by exact_mod_cast hord
      have h2kZ : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by push_cast; rfl
      have hgp : p ∈ P := ⟨k, by
        dsimp only [p]
        rw [← zpow_natCast, ← zpow_mul, h2kZ,
          show ((m : ℤ) * v) * (2 ^ k : ℤ) = v * ((2 ^ k : ℤ) * (m : ℤ)) by ring,
          ← hordZ, mul_comm v (orderOf g : ℤ), zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          one_zpow]⟩
      have hga : a ∈ A := by
        have hapow : a ^ m = 1 := by
          dsimp only [a]
          rw [← zpow_natCast, ← zpow_mul,
            show ((2 ^ k : ℤ) * u) * (m : ℤ) = u * ((2 ^ k : ℤ) * (m : ℤ)) by ring,
            ← hordZ, mul_comm u (orderOf g : ℤ), zpow_mul, zpow_natCast, pow_orderOf_eq_one,
            one_zpow]
        exact odd_of_dvd_odd hm (orderOf_dvd_of_pow_eq_one hapow)
      refine ⟨(⟨p, hgp⟩, ⟨a, hga⟩), ?_⟩
      change p * a = g
      dsimp only [p, a]
      rw [← zpow_add, show (m : ℤ) * v + (2 ^ k : ℤ) * u = 1 from by linarith, zpow_one]
  let e : G ≃* P × A := (MulEquiv.ofBijective mulHom hbij).symm
  let _ : CommGroup A :=
    { mul_comm := fun a₁ a₂ ↦ Subtype.ext (Subgroup.mem_center_iff.mp
        (hAC a₁.property) a₂.val).symm }
  have hVPA : IsKleinFourCentralQuotient (P × A) := hV4.of_mulEquiv e
  exact ⟨P, A, hVPA.of_prod_commGroup, hP2, hAodd, hAC, ⟨e⟩⟩

private theorem mulEquiv_centralCommutator {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hV4G : IsKleinFourCentralQuotient G) (hV4H : IsKleinFourCentralQuotient H) :
    e (centralCommutator hV4G) = centralCommutator hV4H := by
  obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4G
  have he : ⁅e a, e b⁆ = e (centralCommutator hV4G) := by
    rw [← hab, commutatorElement_def, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv]
  have hne : ⁅e a, e b⁆ ≠ 1 := by
    rw [he]
    intro h1
    exact centralCommutator_ne_one hV4G (e.injective (h1.trans (map_one e).symm))
  exact he.symm.trans (commutatorElement_eq_centralCommutator_of_ne_one hV4H hne)

private theorem mulEquiv_centralFlip {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hV4G : IsKleinFourCentralQuotient G) (hV4H : IsKleinFourCentralQuotient H)
    (g : G) : e (centralFlip hV4G g) = centralFlip hV4H (e g) := by
  have hcen : e g ∈ Subgroup.center H ↔ g ∈ Subgroup.center G := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h x; exact e.injective (by simpa only [map_mul] using h (e x))
    · intro h y
      have he := congrArg e (h (e.symm y))
      simpa only [map_mul, MulEquiv.apply_symm_apply] using he
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFlip_of_mem_center hV4G hg, centralFlip_of_mem_center hV4H (hcen.mpr hg)]
  · rw [centralFlip_of_not_mem_center hV4G hg, centralFlip_of_not_mem_center hV4H (mt hcen.mp hg),
      map_mul, mulEquiv_centralCommutator e hV4G hV4H]

/-- Group isomorphisms induce multiplicative isomorphisms between Chein loops. -/
@[expose] noncomputable def CheinLoop.ofMulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hV4G : IsKleinFourCentralQuotient G) (hV4H : IsKleinFourCentralQuotient H)
    (g₀ : G) : CheinLoop G hV4G g₀ ≃* CheinLoop H hV4H (e g₀) where
  toFun x := ⟨e x.fst, x.snd⟩
  invFun y := ⟨e.symm y.fst, y.snd⟩
  left_inv x := CheinLoop.ext (e.symm_apply_apply x.fst) rfl
  right_inv y := CheinLoop.ext (e.apply_symm_apply y.fst) rfl
  map_mul' := by
    rintro ⟨a, (_ | _)⟩ ⟨b, (_ | _)⟩ <;>
      simp [map_mul, mulEquiv_centralFlip e hV4G hV4H]

private theorem centralFlip_prod_eq {P : Type u} {A : Type v} [Group P] [CommGroup A]
    (hVP : IsKleinFourCentralQuotient P) (hVPA : IsKleinFourCentralQuotient (P × A))
    (p : P) (a : A) : centralFlip hVPA (p, a) = (centralFlip hVP p, a) := by
  have hcomm : centralCommutator hVPA = (centralCommutator hVP, (1 : A)) := by
    obtain ⟨x, y, hxy⟩ := exists_commutatorElement_eq_centralCommutator hVP
    have heq : ⁅(x, (1 : A)), (y, (1 : A))⁆ = (centralCommutator hVP, (1 : A)) := by
      ext <;> simp [commutatorElement_def, ← hxy]
    have hne : ⁅(x, (1 : A)), (y, (1 : A))⁆ ≠ 1 := fun h1 ↦
      centralCommutator_ne_one hVP (congrArg Prod.fst (heq.symm.trans h1))
    exact (commutatorElement_eq_centralCommutator_of_ne_one hVPA hne).symm.trans heq
  have hcen : (p, a) ∈ Subgroup.center (P × A) ↔ p ∈ Subgroup.center P := by
    rw [Subgroup.center_prod, CommGroup.center_eq_top, Subgroup.mem_prod]
    simp only [Subgroup.mem_top, and_true]
  by_cases hp : p ∈ Subgroup.center P
  · rw [centralFlip_of_mem_center hVPA (hcen.mpr hp), centralFlip_of_mem_center hVP hp]
  · rw [centralFlip_of_not_mem_center hVPA (mt hcen.mp hp),
      centralFlip_of_not_mem_center hVP hp, hcomm]
    simp only [Prod.mk_mul_mk, mul_one]

/-- For a finite odd-order abelian group `A`, `CheinLoop (P × A) hVPA (p₀, a₀)` splits as
`CheinLoop P hVP p₀ × A`. -/
@[expose] noncomputable def CheinLoop.mulEquivProd {P : Type u} {A : Type v}
    [Group P] [CommGroup A] (hVP : IsKleinFourCentralQuotient P)
    (hVPA : IsKleinFourCentralQuotient (P × A)) (hodd : Odd (Nat.card A)) (p₀ : P) (a₀ : A) :
    CheinLoop (P × A) hVPA (p₀, a₀) ≃* CheinLoop P hVP p₀ × A :=
  let r : A := (a₀⁻¹) ^ ((Nat.card A + 1) / 2)
  have hr2 : a₀ * (r * r) = 1 := by
    have hpow : r * r = (a₀⁻¹) ^ (Nat.card A + 1) := by
      dsimp only [r]
      rw [← pow_add]
      obtain ⟨k, hk⟩ := hodd
      rw [show (Nat.card A + 1) / 2 + (Nat.card A + 1) / 2 = Nat.card A + 1 by omega]
    rw [hpow, pow_succ, pow_card_eq_one', one_mul, mul_inv_cancel]
  { toFun := fun w ↦ (⟨w.fst.1, w.snd⟩, if w.snd then w.fst.2 * r⁻¹ else w.fst.2)
    invFun := fun q ↦ ⟨(q.1.fst, if q.1.snd then q.2 * r else q.2), q.1.snd⟩
    left_inv := by
      rintro ⟨⟨p, a⟩, (_ | _)⟩ <;> simp
    right_inv := by
      rintro ⟨⟨p, (_ | _)⟩, a⟩ <;> simp
    map_mul' := by
      rintro ⟨⟨p₁, a₁⟩, (_ | _)⟩ ⟨⟨p₂, a₂⟩, (_ | _)⟩ <;>
        simp only [CheinLoop.mul_false_false, CheinLoop.mul_false_true,
          CheinLoop.mul_true_false, CheinLoop.mul_true_true,
          centralFlip_prod_eq hVP hVPA, Prod.mk_mul_mk, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq, true_and]
      · ac_rfl
      · ac_rfl
      · rw [eq_inv_of_mul_eq_one_left hr2, mul_inv_rev]
        ac_rfl }

/-- Every Chein loop `CheinLoop G hV4 g₀` over a finite group `G` splits as a direct product
`CheinLoop P hVP p₀ × A`, where `P` is a finite `2`-group with Klein-four central quotient and
`A ≤ Z(G)` has odd order. -/
theorem CheinLoop.mulEquiv_prod_of_mulEquiv {G : Type u} [Group G] [Finite G]
    (hV4 : IsKleinFourCentralQuotient G) (g₀ : G) :
    ∃ (P A : Subgroup G) (hVP : IsKleinFourCentralQuotient P) (p₀ : P),
      IsPGroup 2 P ∧ Odd (Nat.card A) ∧ A ≤ Subgroup.center G ∧
        (g₀ ∈ Subgroup.center G → p₀ ∈ Subgroup.center P) ∧
        Nonempty (CheinLoop G hV4 g₀ ≃* CheinLoop P hVP p₀ × A) := by
  obtain ⟨P, A, hVP, hP2, hAodd, hAC, ⟨e⟩⟩ := hV4.exists_prod_twoGroup_oddCenter
  let _ : CommGroup A :=
    { mul_comm := fun a₁ a₂ ↦ Subtype.ext (Subgroup.mem_center_iff.mp
        (hAC a₁.property) a₂.val).symm }
  have hVPA : IsKleinFourCentralQuotient (P × A) := hV4.of_mulEquiv e
  refine ⟨P, A, hVP, (e g₀).1, hP2, hAodd, hAC, ?_, ?_⟩
  · intro hg₀
    have h1 : e g₀ ∈ Subgroup.center (P × A) :=
      (Subgroup.map_center_eq e ▸ ⟨g₀, hg₀, rfl⟩)
    rw [Subgroup.center_prod, Subgroup.mem_prod] at h1
    exact h1.1
  · let e1 := CheinLoop.ofMulEquiv e hV4 hVPA g₀
    let e2 := CheinLoop.mulEquivProd hVP hVPA hAodd (e g₀).1 (e g₀).2
    exact ⟨e1.trans e2⟩

/-- Every finite nonassociative RA-loop `L` decomposes as `CheinLoop P hVP p₀ × A`, where `P`
is a finite `2`-group with Klein-four central quotient, `p₀ ∈ Z(P)`, and `A` is a finite
odd-order abelian group. -/
theorem IsRALoop.exists_prod_cheinLoop_twoGroup {L : Type u} [Loop L] [Finite L]
    (hRA : IsRALoop L) (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (hVP : IsKleinFourCentralQuotient P) (p₀ : P)
      (A : Type u) (_ : CommGroup A) (_ : Finite A),
      IsPGroup 2 P ∧ Odd (Nat.card A) ∧ p₀ ∈ Subgroup.center P ∧
        Nonempty (L ≃* CheinLoop P hVP p₀ × A) := by
  obtain ⟨G, hG, hV4, g₀, hg₀, ⟨e₁⟩⟩ := hRA.exists_cheinLoop_mulEquiv hna
  have _ : Finite (CheinLoop G hV4 g₀) := Finite.of_equiv L e₁.toEquiv
  have _ : Finite G :=
    Finite.of_injective (fun g : G ↦ (⟨g, false⟩ : CheinLoop G hV4 g₀))
      fun _ _ h ↦ congrArg CheinLoop.fst h
  obtain ⟨P, A, hVP, p₀, hP2, hAodd, hAC, hp₀, ⟨e₂⟩⟩ := CheinLoop.mulEquiv_prod_of_mulEquiv hV4 g₀
  let hAcomm : CommGroup A :=
    { mul_comm := fun a₁ a₂ ↦ Subtype.ext (Subgroup.mem_center_iff.mp
        (hAC a₁.property) a₂.val).symm }
  exact ⟨↥P, inferInstance, inferInstance, hVP, p₀, ↥A, hAcomm, inferInstance,
    hP2, hAodd, hp₀ hg₀, ⟨e₁.trans e₂⟩⟩

end FiniteDecomposition

section Witnesses

/-- Concrete `48`-element witness over `DihedralGroup 4 × Multiplicative (ZMod 3)` demonstrating
the direct-product splitting `CheinLoop.mulEquivProd`. -/
theorem CheinLoop.dihedralFourProdZMod3_witness :
    let A := Multiplicative (ZMod 3)
    let hVPA : IsKleinFourCentralQuotient (DihedralGroup 4 × A) :=
      dihedralFour_isKleinFourCentralQuotient.prod_commGroup A
    let g₀ : DihedralGroup 4 × A := (1, Multiplicative.ofAdd 1)
    IsRALoop (CheinLoop (DihedralGroup 4 × A) hVPA g₀) ∧
      (¬ ∀ u v w : CheinLoop (DihedralGroup 4 × A) hVPA g₀, (u * v) * w = u * (v * w)) ∧
      Nat.card (CheinLoop (DihedralGroup 4 × A) hVPA g₀) = 48 ∧
      Nonempty (CheinLoop (DihedralGroup 4 × A) hVPA g₀ ≃*
        CheinLoop (DihedralGroup 4) dihedralFour_isKleinFourCentralQuotient 1 × A) := by
  intro A hVPA g₀
  have hg₀ : g₀ ∈ Subgroup.center (DihedralGroup 4 × A) := by
    rw [Subgroup.center_prod, CommGroup.center_eq_top, Subgroup.mem_prod]
    exact ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩
  have hodd : Odd (Nat.card A) := by
    have hcard : Nat.card A = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd]; simp
    rw [hcard]; decide
  have hcardL : Nat.card (CheinLoop (DihedralGroup 4 × A) hVPA g₀) = 48 := by
    rw [CheinLoop.nat_card_eq, Nat.card_prod, Nat.card_eq_fintype_card (α := DihedralGroup 4),
      DihedralGroup.card, Nat.card_congr Multiplicative.toAdd]
    simp
  exact ⟨CheinLoop.isRALoop hg₀, CheinLoop.not_mul_assoc, hcardL,
    ⟨CheinLoop.mulEquivProd dihedralFour_isKleinFourCentralQuotient hVPA hodd 1 _⟩⟩

end Witnesses

end Loop
