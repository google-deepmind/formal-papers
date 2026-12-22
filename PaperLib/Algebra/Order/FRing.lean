module

public import PaperLib.Algebra.Order.PartialOrdering
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Ring.Subsemiring.Order

import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Commutative $f$-Rings and $f$-Ring Partial Orderings

This module develops the theory of commutative lattice-ordered $f$-rings in the sense of
Birkhoff and Pierce, together with their cone-theoretic counterpart ($f$-ring partial orderings):

1. **Commutative $f$-rings (`Ring.IsFRing`)**: commutative lattice-ordered rings (`IsOrderedRing`)
   satisfying the Birkhoff--Pierce axiom $x \wedge y = 0,\; 0 \le z \implies (x z) \wedge y = 0$,
   along with orthogonal splitting of positive and negative parts
   (`Ring.IsFRing.posPart_mul_negPart_eq_zero`), nonnegativity of squares
   (`Ring.IsFRing.sq_nonneg`), instances for linearly ordered commutative rings and products,
   and the witness $\mathbb{Z} \times \mathbb{Z}$.
2. **$f$-Ring partial orderings (`Subsemiring.IsFRingPartialOrdering`)**: partial orderings $P$ on
   a commutative ring $B$ such that every $b \in B$ admits a decomposition $b = p - n$ with
   $p, n \in P$ and $p n = 0$, idempotent splitting sufficiency, maximality on reduced rings
   (`Subsemiring.IsFRingPartialOrdering.isMaximalPartialOrdering`, and in particular on von
   Neumann regular rings via `isMaximalPartialOrdering_of_vnr`), the induced lattice structure
   `Subsemiring.fRingLatticeOfCone` on reduced rings, and the equivalence
   `Subsemiring.isFRingPartialOrdering_iff_exists_isFRing`.

## Main declarations

- `Ring.IsFRing`, `Ring.isFRing_iff`, `Ring.IsFRing.mul_inf_eq_zero`,
  `Ring.IsFRing.posPart_mul_negPart_eq_zero`, `Ring.IsFRing.sq_nonneg`,
  `Ring.IsFRing.instOfLinearOrder`, `Ring.IsFRing.instProd`,
  `Ring.isFRing_prod_int`, `Ring.not_isTotal_prod_int`.
- `Subsemiring.IsFRingPartialOrdering`, `Subsemiring.isFRingPartialOrdering_def`,
  `Subsemiring.isFRingPartialOrdering_of_exists_idempotent_mem`,
  `Subsemiring.IsFRingPartialOrdering.posPart`, `Subsemiring.IsFRingPartialOrdering.negPart`,
  `Subsemiring.IsFRingPartialOrdering.posPart_negPart_spec`,
  `Subsemiring.IsFRingPartialOrdering.isMaximalPartialOrdering`,
  `Subsemiring.IsFRingPartialOrdering.isMaximalPartialOrdering_of_vnr`,
  `Subsemiring.fRingLatticeOfCone`, `Subsemiring.fRingLatticeOfCone_le_iff`,
  `Subsemiring.isFRing_of_isFRingPartialOrdering`,
  `Subsemiring.isFRingPartialOrdering_of_isFRing`,
  `Subsemiring.isFRingPartialOrdering_iff_exists_isFRing`.

## References

* Jose Capco, *Real closed * reduced partially ordered rings*, arXiv:0906.0282 (2009) (source
  licensed under CC BY 3.0).
-/

public section

namespace Ring

/-- A commutative *$f$-ring* (Birkhoff--Pierce) is a lattice-ordered commutative ring
(`IsOrderedRing`) in which $x \wedge y = 0$ and $0 \le z$ imply $(x z) \wedge y = 0$. -/
class IsFRing (A : Type*) [CommRing A] [Lattice A] : Prop extends IsOrderedRing A where
  /-- The defining $f$-ring law: disjoint elements remain disjoint after multiplication by any
  nonnegative element. -/
  inf_mul_eq_zero : ∀ {x y z : A}, x ⊓ y = 0 → 0 ≤ z → (x * z) ⊓ y = 0

/-- Equivalence characterization of `Ring.IsFRing` for an ordered lattice ring. -/
theorem isFRing_iff {A : Type*} [CommRing A] [Lattice A] [IsOrderedRing A] :
    IsFRing A ↔ ∀ {x y z : A}, x ⊓ y = 0 → 0 ≤ z → (x * z) ⊓ y = 0 :=
  ⟨fun h ↦ h.inf_mul_eq_zero, fun h ↦ ⟨h⟩⟩

namespace IsFRing

variable {A : Type*} [CommRing A] [Lattice A] [IsFRing A]

/-- Left-multiplication form of the Birkhoff--Pierce $f$-ring law: if $x \wedge y = 0$ and
$0 \le z$, then $(z x) \wedge y = 0$. -/
theorem mul_inf_eq_zero {x y z : A} (hxy : x ⊓ y = 0) (hz : 0 ≤ z) : (z * x) ⊓ y = 0 := by
  rw [mul_comm]
  exact inf_mul_eq_zero hxy hz

private lemma posPart_sub_negPart_eq (a : A) : (a ⊔ 0) - (-a ⊔ 0) = a := by
  have hsup : a + ((-a) ⊔ 0) = a ⊔ 0 := by
    rw [add_sup, add_neg_cancel, add_zero, sup_comm]
  exact sub_eq_iff_eq_add.mpr hsup.symm

private lemma posPart_inf_negPart_eq_zero (a : A) : (a ⊔ 0) ⊓ (-a ⊔ 0) = 0 := by
  have hsub : a = (a ⊔ 0) - (-a ⊔ 0) := (posPart_sub_negPart_eq a).symm
  have hle1 : a ≤ (a ⊔ 0) - (-a ⊔ 0) := le_of_eq hsub
  have hpb : a ≤ (a ⊔ 0) - (a ⊔ 0) ⊓ (-a ⊔ 0) :=
    hle1.trans (sub_le_sub_left inf_le_right _)
  have hp0 : 0 ≤ (a ⊔ 0) - (a ⊔ 0) ⊓ (-a ⊔ 0) := sub_nonneg.mpr inf_le_left
  have hsup_le : a ⊔ 0 ≤ (a ⊔ 0) - (a ⊔ 0) ⊓ (-a ⊔ 0) := sup_le hpb hp0
  have hd_le : (a ⊔ 0) ⊓ (-a ⊔ 0) ≤ 0 := by
    have h' := add_le_add_right hsup_le ((a ⊔ 0) ⊓ (-a ⊔ 0) - (a ⊔ 0))
    simpa using h'
  exact le_antisymm hd_le (le_inf le_sup_right le_sup_right)

private lemma inf_add_le_add_inf {a c d : A} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ⊓ (c + d) ≤ (a ⊓ c) + (a ⊓ d) := by
  let u : A := a ⊓ (c + d)
  have huc1 : u - d ≤ a := (sub_le_self u hd).trans inf_le_left
  have huc2 : u - d ≤ c := sub_le_iff_le_add.mpr inf_le_right
  have huc : u ≤ (a ⊓ c) + d := sub_le_iff_le_add.mp (le_inf huc1 huc2)
  have hu1 : u - (a ⊓ c) ≤ d := sub_le_iff_le_add'.mpr huc
  have hu2 : u - (a ⊓ c) ≤ a := (sub_le_self u (le_inf ha hc)).trans inf_le_left
  exact sub_le_iff_le_add'.mp (le_inf hu2 hu1)

/-- In any commutative $f$-ring, the positive and negative parts of an element have zero product:
$(a \vee 0) \cdot (-a \vee 0) = 0$. -/
theorem posPart_mul_negPart_eq_zero (a : A) : (a ⊔ 0) * (-a ⊔ 0) = 0 := by
  let p : A := a ⊔ 0
  let n : A := (-a) ⊔ 0
  have h0p : 0 ≤ p := le_sup_right
  have h0n : 0 ≤ n := le_sup_right
  have hdisj : p ⊓ n = 0 := posPart_inf_negPart_eq_zero a
  have h0pn : 0 ≤ p * n := mul_nonneg h0p h0n
  have hp_np : p ⊓ (p * n) = 0 := by
    have h1 : (n * p) ⊓ p = 0 := inf_mul_eq_zero (by rwa [inf_comm]) h0p
    rwa [mul_comm, inf_comm] at h1
  have hsum_inf : p ⊓ (n + p * n) = 0 := by
    refine le_antisymm ?_ (le_inf h0p (add_nonneg h0n h0pn))
    calc p ⊓ (n + p * n) ≤ (p ⊓ n) + (p ⊓ (p * n)) := inf_add_le_add_inf h0p h0n h0pn
      _ = 0 := by rw [hdisj, hp_np, add_zero]
  have hpn_inf : (p * n) ⊓ (n + p * n) = 0 := inf_mul_eq_zero hsum_inf h0n
  have hpn_le : p * n ≤ n + p * n := le_add_of_nonneg_left h0n
  rw [← inf_eq_left.mpr hpn_le, hpn_inf]

/-- Every square in a commutative $f$-ring is nonnegative: $0 \le a^2$. -/
theorem sq_nonneg (a : A) : 0 ≤ a ^ 2 := by
  have ha_eq : a = (a ⊔ 0) - (-a ⊔ 0) := (posPart_sub_negPart_eq a).symm
  have hasq : a ^ 2 = (a ⊔ 0) ^ 2 + ((-a) ⊔ 0) ^ 2 := by
    calc a ^ 2 = ((a ⊔ 0) - ((-a) ⊔ 0)) ^ 2 := by rw [← ha_eq]
      _ = (a ⊔ 0) ^ 2 + ((-a) ⊔ 0) ^ 2 - 2 * ((a ⊔ 0) * ((-a) ⊔ 0)) := by ring
      _ = (a ⊔ 0) ^ 2 + ((-a) ⊔ 0) ^ 2 := by rw [posPart_mul_negPart_eq_zero a]; ring
  rw [hasq, sq, sq]
  exact add_nonneg (mul_nonneg le_sup_right le_sup_right) (mul_nonneg le_sup_right le_sup_right)

/-- Every linearly ordered commutative ring is a commutative $f$-ring. -/
instance instOfLinearOrder {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] :
    IsFRing R where
  inf_mul_eq_zero {x y z} hxy hz := by
    rcases le_total x y with hle | hle
    · rw [inf_eq_left.mpr hle] at hxy
      rw [hxy, zero_mul, inf_eq_left.mpr (hxy ▸ hle)]
    · rw [inf_eq_right.mpr hle] at hxy
      rw [hxy]
      exact inf_eq_right.mpr (mul_nonneg (hxy ▸ hle) hz)

/-- The direct product of two commutative $f$-rings is a commutative $f$-ring. -/
instance instProd {R S : Type*} [CommRing R] [Lattice R] [IsFRing R] [CommRing S] [Lattice S]
    [IsFRing S] : IsFRing (R × S) where
  inf_mul_eq_zero {x y z} hxy hz := by
    have hxy1 : x.1 ⊓ y.1 = 0 := congrArg Prod.fst hxy
    have hxy2 : x.2 ⊓ y.2 = 0 := congrArg Prod.snd hxy
    exact Prod.ext (inf_mul_eq_zero hxy1 hz.1) (inf_mul_eq_zero hxy2 hz.2)

end IsFRing

/-- The product ring $\mathbb{Z} \times \mathbb{Z}$ with the product lattice order is a
commutative $f$-ring. -/
theorem isFRing_prod_int : IsFRing (ℤ × ℤ) := inferInstance

/-- The product lattice order on $\mathbb{Z} \times \mathbb{Z}$ is not a linear order,
witnessed by $(1, -1)$ and $(-1, 1)$. -/
theorem not_isTotal_prod_int : ¬ @Std.Total (ℤ × ℤ) (· ≤ ·) := by
  intro h
  rcases h.total (1, -1) (-1, 1) with h1 | h2
  · exact absurd h1.1 (by decide)
  · exact absurd h2.2 (by decide)

end Ring

namespace Subsemiring

section FRingPartialOrdering

variable {B : Type*} [CommRing B]

/-- Explicit $f$-ring cone property for a partial ordering $P$ on a commutative ring $B$:
every $b \in B$ admits positive and negative parts $p, n \in P$ with $b = p - n$ and
$p n = 0$. -/
@[expose]
def IsFRingPartialOrdering (P : Subsemiring B) : Prop :=
  IsPartialOrdering P ∧ ∀ b : B, ∃ p n : B, p ∈ P ∧ n ∈ P ∧ b = p - n ∧ p * n = 0

/-- Equivalence unfolding of `Subsemiring.IsFRingPartialOrdering`. -/
theorem isFRingPartialOrdering_def (P : Subsemiring B) :
    IsFRingPartialOrdering P ↔
      IsPartialOrdering P ∧ ∀ b : B, ∃ p n : B, p ∈ P ∧ n ∈ P ∧ b = p - n ∧ p * n = 0 :=
  Iff.rfl

/-- Every partial ordering admitting idempotent splitting ($e b \in P$, $-(1 - e) b \in P$) is an
$f$-ring partial ordering (`Subsemiring.IsFRingPartialOrdering`). -/
theorem isFRingPartialOrdering_of_exists_idempotent_mem {P : Subsemiring B}
    (hPO : IsPartialOrdering P)
    (hsplit : ∀ b : B, ∃ e : B, IsIdempotentElem e ∧ e * b ∈ P ∧ -(1 - e) * b ∈ P) :
    IsFRingPartialOrdering P := by
  refine ⟨hPO, fun b ↦ ?_⟩
  obtain ⟨e, he_idem, heb, h1eb⟩ := hsplit b
  refine ⟨e * b, -(1 - e) * b, heb, h1eb, by ring, ?_⟩
  calc e * b * (-(1 - e) * b) = -((e - e * e) * b ^ 2) := by ring
    _ = 0 := by rw [he_idem.eq, sub_self, zero_mul, neg_zero]

/-- Chosen positive part $x^+$ of $x \in B$ with respect to an $f$-ring partial ordering
`hP : IsFRingPartialOrdering P`. -/
noncomputable def IsFRingPartialOrdering.posPart {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) : B :=
  (hP.2 x).choose

/-- Chosen negative part $x^-$ of $x \in B$ with respect to an $f$-ring partial ordering
`hP : IsFRingPartialOrdering P`. -/
noncomputable def IsFRingPartialOrdering.negPart {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) : B :=
  (hP.2 x).choose_spec.choose

/-- Defining specification for `posPart` and `negPart`: both lie in $P$,
$x = x^+ - x^-$, and $x^+ \cdot x^- = 0$. -/
theorem IsFRingPartialOrdering.posPart_negPart_spec {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) :
    hP.posPart x ∈ P ∧ hP.negPart x ∈ P ∧
      x = hP.posPart x - hP.negPart x ∧
      hP.posPart x * hP.negPart x = 0 :=
  (hP.2 x).choose_spec.choose_spec

/-- The positive part `hP.posPart x` belongs to the cone $P$. -/
@[simp]
theorem IsFRingPartialOrdering.posPart_mem {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) : hP.posPart x ∈ P :=
  (hP.posPart_negPart_spec x).1

/-- The negative part `hP.negPart x` belongs to the cone $P$. -/
@[simp]
theorem IsFRingPartialOrdering.negPart_mem {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) : hP.negPart x ∈ P :=
  (hP.posPart_negPart_spec x).2.1

/-- Splitting identity `hP.posPart x - hP.negPart x = x`. -/
@[simp]
theorem IsFRingPartialOrdering.posPart_sub_negPart {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) : hP.posPart x - hP.negPart x = x :=
  (hP.posPart_negPart_spec x).2.2.1.symm

/-- Orthogonality identity `hP.posPart x * hP.negPart x = 0`. -/
@[simp]
theorem IsFRingPartialOrdering.posPart_mul_negPart {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) (x : B) : hP.posPart x * hP.negPart x = 0 :=
  (hP.posPart_negPart_spec x).2.2.2

/-- On a reduced commutative ring $B$, every $f$-ring partial ordering $P$ is a maximal partial
ordering (`Subsemiring.IsMaximalPartialOrdering P`). -/
theorem IsFRingPartialOrdering.isMaximalPartialOrdering [IsReduced B]
    {P : Subsemiring B} (hP : IsFRingPartialOrdering P) :
    IsMaximalPartialOrdering P := by
  refine ⟨hP.1, fun Q hQ hPQ ↦ le_antisymm ?_ hPQ⟩
  intro b hbQ
  obtain ⟨p, n, hp, hn, hb_eq, hpn⟩ := hP.2 b
  have hn_sq : n ^ 2 = 0 := by
    have h1 : n * b + n ^ 2 = 0 := by
      calc n * b + n ^ 2 = n * (p - n) + n ^ 2 := by rw [hb_eq]
        _ = p * n := by ring
        _ = 0 := hpn
    exact hQ.eq_zero_of_add_eq_zero_right (Q.mul_mem (hPQ hn) hbQ) (hQ.sq_mem n) h1
  have hn0 : n = 0 := IsReduced.eq_zero n ⟨2, hn_sq⟩
  simpa [hb_eq, hn0] using hp

/-- On a von Neumann regular commutative ring $B$, every $f$-ring partial ordering $P$ is a
maximal partial ordering (`Subsemiring.IsMaximalPartialOrdering P`). -/
theorem IsFRingPartialOrdering.isMaximalPartialOrdering_of_vnr
    (hvnr : Ring.IsVonNeumannRegular B) {P : Subsemiring B} (hP : IsFRingPartialOrdering P) :
    IsMaximalPartialOrdering P := by
  have htfae : Ring.IsVonNeumannRegular B ↔ IsReduced B ∧ Ring.KrullDimLE 0 B :=
    (Ring.isVonNeumannRegular_comm_tfae B).out 1 3
  have : IsReduced B := (htfae.mp hvnr).1
  exact hP.isMaximalPartialOrdering

/-- Canonical lattice structure induced by an $f$-ring partial ordering cone $P \le B$ on a
reduced commutative ring $B$. -/
@[expose, instance_reducible]
noncomputable def fRingLatticeOfCone [IsReduced B] {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) : Lattice B where
  le a b := b - a ∈ P
  le_refl a := by simp [P.zero_mem]
  le_trans a b c hab hbc := by simpa [sub_add_sub_cancel] using P.add_mem hbc hab
  le_antisymm a b hab hba := by
    have h0 : b - a = 0 := hP.1.eq_zero_of_mem_neg hab (by simpa [neg_sub] using hba)
    exact (sub_eq_zero.mp h0).symm
  sup a b := b + hP.posPart (a - b)
  le_sup_left a b := by
    obtain ⟨_, hn, hsub, _⟩ := hP.posPart_negPart_spec (a - b)
    have heq : b + hP.posPart (a - b) - a = hP.negPart (a - b) := by
      calc b + hP.posPart (a - b) - a = hP.posPart (a - b) - (a - b) := by ring
        _ = hP.negPart (a - b) := by linear_combination -hsub
    exact heq ▸ hn
  le_sup_right a b := by simp
  sup_le a b c hac hbc := by
    obtain ⟨hp, hn, hsub, hpn⟩ := hP.posPart_negPart_spec (a - b)
    let p := hP.posPart (a - b)
    let n := hP.negPart (a - b)
    let u := c - (b + p)
    obtain ⟨up, un, hup, hun, hu_eq, hupn⟩ := hP.2 u
    have hc_a : u + n = c - a := by
      dsimp [u, n, p]
      calc c - (b + hP.posPart (a - b)) + hP.negPart (a - b)
          = c - b - (hP.posPart (a - b) - hP.negPart (a - b)) := by ring
        _ = c - b - (a - b) := by rw [← hsub]
        _ = c - a := by ring
    have hc_b : u + p = c - b := by dsimp [u]; ring
    have hca_un : (c - a) * un = -(un ^ 2) + n * un := by
      rw [← hc_a, hu_eq]
      calc (up - un + n) * un = up * un - un ^ 2 + n * un := by ring
        _ = -(un ^ 2) + n * un := by rw [hupn, zero_sub]
    have hp_un2 : p * un ^ 2 = 0 := by
      have h1 : p * ((c - a) * un) ∈ P := P.mul_mem hp (P.mul_mem hac hun)
      have h2 : p * ((c - a) * un) = -(p * un ^ 2) := by
        rw [hca_un]
        calc p * (-(un ^ 2) + n * un) = -(p * un ^ 2) + (p * n) * un := by ring
          _ = -(p * un ^ 2) := by rw [hpn, zero_mul, add_zero]
      exact hP.1.eq_zero_of_mem_neg (P.mul_mem hp (hP.1.sq_mem un)) (h2 ▸ h1)
    have hpun0 : p * un = 0 := by
      refine IsReduced.eq_zero _ ⟨2, ?_⟩
      calc (p * un) ^ 2 = p * (p * un ^ 2) := by ring
        _ = 0 := by rw [hp_un2, mul_zero]
    have hcb_un : (c - b) * un = -(un ^ 2) := by
      rw [← hc_b, hu_eq]
      calc (up - un + p) * un = up * un - un ^ 2 + p * un := by ring
        _ = -(un ^ 2) := by rw [hupn, hpun0, zero_sub, add_zero]
    have hun20 : un ^ 2 = 0 :=
      hP.1.eq_zero_of_mem_neg (hP.1.sq_mem un) (hcb_un ▸ P.mul_mem hbc hun)
    have hun0 : un = 0 := IsReduced.eq_zero _ ⟨2, hun20⟩
    change u ∈ P
    rw [hu_eq, hun0, sub_zero]
    exact hup
  inf a b := b - hP.negPart (a - b)
  inf_le_left a b := by
    obtain ⟨hp, _, hsub, _⟩ := hP.posPart_negPart_spec (a - b)
    have heq : a - (b - hP.negPart (a - b)) = hP.posPart (a - b) := by
      calc a - (b - hP.negPart (a - b)) = (a - b) + hP.negPart (a - b) := by ring
        _ = hP.posPart (a - b) := by linear_combination hsub
    exact heq ▸ hp
  inf_le_right a b := by simp
  le_inf a b c hab hac := by
    obtain ⟨hp, hn, hsub, hpn⟩ := hP.posPart_negPart_spec (b - c)
    let p := hP.posPart (b - c)
    let n := hP.negPart (b - c)
    let u := (c - n) - a
    obtain ⟨up, un, hup, hun, hu_eq, hupn⟩ := hP.2 u
    have hba : u + p = b - a := by
      dsimp [u, n, p]
      calc c - hP.negPart (b - c) - a + hP.posPart (b - c)
          = c - a + (hP.posPart (b - c) - hP.negPart (b - c)) := by ring
        _ = c - a + (b - c) := by rw [← hsub]
        _ = b - a := by ring
    have hca : u + n = c - a := by dsimp [u]; ring
    have hba_un : (b - a) * un = -(un ^ 2) + p * un := by
      rw [← hba, hu_eq]
      calc (up - un + p) * un = up * un - un ^ 2 + p * un := by ring
        _ = -(un ^ 2) + p * un := by rw [hupn, zero_sub]
    have hn_un2 : n * un ^ 2 = 0 := by
      have h1 : n * ((b - a) * un) ∈ P := P.mul_mem hn (P.mul_mem hab hun)
      have h2 : n * ((b - a) * un) = -(n * un ^ 2) := by
        rw [hba_un]
        calc n * (-(un ^ 2) + p * un) = -(n * un ^ 2) + (p * n) * un := by ring
          _ = -(n * un ^ 2) := by rw [hpn, zero_mul, add_zero]
      exact hP.1.eq_zero_of_mem_neg (P.mul_mem hn (hP.1.sq_mem un)) (h2 ▸ h1)
    have hnun0 : n * un = 0 := by
      refine IsReduced.eq_zero _ ⟨2, ?_⟩
      calc (n * un) ^ 2 = n * (n * un ^ 2) := by ring
        _ = 0 := by rw [hn_un2, mul_zero]
    have hca_un : (c - a) * un = -(un ^ 2) := by
      rw [← hca, hu_eq]
      calc (up - un + n) * un = up * un - un ^ 2 + n * un := by ring
        _ = -(un ^ 2) := by rw [hupn, hnun0, zero_sub, add_zero]
    have hun20 : un ^ 2 = 0 :=
      hP.1.eq_zero_of_mem_neg (hP.1.sq_mem un) (hca_un ▸ P.mul_mem hac hun)
    have hun0 : un = 0 := IsReduced.eq_zero _ ⟨2, hun20⟩
    change u ∈ P
    rw [hu_eq, hun0, sub_zero]
    exact hup

/-- Order characterization for the lattice induced by an $f$-ring partial ordering cone $P$. -/
theorem fRingLatticeOfCone_le_iff [IsReduced B] {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) {a b : B} :
    @LE.le B (fRingLatticeOfCone hP).toLE a b ↔ b - a ∈ P :=
  Iff.rfl

/-- Equipped with `Subsemiring.fRingLatticeOfCone hP`, `(B, P)` satisfies `Ring.IsFRing` (with
$0 \le x \iff x \in P$). -/
theorem isFRing_of_isFRingPartialOrdering [IsReduced B] {P : Subsemiring B}
    (hP : IsFRingPartialOrdering P) :
    let : Lattice B := fRingLatticeOfCone hP
    Ring.IsFRing B := by
  let : Lattice B := fRingLatticeOfCone hP
  have hle : ∀ x y : B,
      @LE.le B (fRingLatticeOfCone hP).toLE x y ↔ y - x ∈ P := fun _ _ ↦ Iff.rfl
  have hadd : IsOrderedAddMonoid B :=
    { add_le_add_left := fun a b hab c ↦ by
        rw [hle] at hab ⊢
        simpa [add_sub_add_left_eq_sub] using hab }
  have h01 : ZeroLEOneClass B :=
    { zero_le_one := by rw [hle, sub_zero]; exact P.one_mem }
  have hord : IsOrderedRing B := IsOrderedRing.of_mul_nonneg fun x y hx hy ↦ by
    rw [hle, sub_zero] at hx hy ⊢
    exact P.mul_mem hx hy
  refine ⟨fun {x y z} hxy hz ↦ ?_⟩
  have hxP : x ∈ P := by
    rw [← sub_zero x, ← hle]
    exact (le_refl 0).trans (hxy ▸ inf_le_left)
  have hyP : y ∈ P := by
    rw [← sub_zero y, ← hle]
    exact (le_refl 0).trans (hxy ▸ inf_le_right)
  have hzP : z ∈ P := by rwa [hle, sub_zero] at hz
  have hxy0 : x * y = 0 := by
    have hinf : y - hP.negPart (x - y) = 0 := hxy
    let p_xy := hP.posPart (x - y)
    let n_xy := hP.negPart (x - y)
    have h1 : y = n_xy := sub_eq_zero.mp hinf
    obtain ⟨_, _, hsub', hpn'⟩ := hP.posPart_negPart_spec (x - y)
    have h2 : x = p_xy := by
      change x = hP.posPart (x - y)
      linear_combination hsub' + h1
    rw [h2, h1]
    exact hpn'
  let d : B := (x * z) ⊓ y
  have hd0 : 0 ≤ d := le_inf (mul_nonneg ((hle 0 x).mpr (by simpa using hxP))
    ((hle 0 z).mpr (by simpa using hzP))) ((hle 0 y).mpr (by simpa using hyP))
  have hdP : d ∈ P := by rwa [hle, sub_zero] at hd0
  have hdxz : x * z - d ∈ P := (hle d (x * z)).mp inf_le_left
  have hdy : y - d ∈ P := (hle d y).mp inf_le_right
  have hd_sq : d ^ 2 = 0 := by
    have hdx_neg : -(d * x) ∈ P := by
      have h1 : x * (y - d) ∈ P := P.mul_mem hxP hdy
      have h2 : x * (y - d) = -(d * x) := by rw [mul_sub, hxy0, zero_sub]; ring
      exact h2 ▸ h1
    have hdx0 : d * x = 0 := hP.1.eq_zero_of_mem_neg (P.mul_mem hdP hxP) hdx_neg
    have hdsq_neg : -(d ^ 2) ∈ P := by
      have h1 : d * (x * z - d) ∈ P := P.mul_mem hdP hdxz
      have h2 : d * (x * z - d) = -(d ^ 2) := by
        calc d * (x * z - d) = (d * x) * z - d ^ 2 := by ring
          _ = -(d ^ 2) := by rw [hdx0, zero_mul, zero_sub]
      exact h2 ▸ h1
    exact hP.1.eq_zero_of_mem_neg (hP.1.sq_mem d) hdsq_neg
  exact IsReduced.eq_zero d ⟨2, hd_sq⟩

end FRingPartialOrdering

/-- Any commutative $f$-ring (`Ring.IsFRing`) has nonnegative cone `Subsemiring.nonneg B`
satisfying `Subsemiring.IsFRingPartialOrdering`. -/
theorem isFRingPartialOrdering_of_isFRing (B : Type*) [CommRing B] [Lattice B] [Ring.IsFRing B] :
    IsFRingPartialOrdering (Subsemiring.nonneg B) := by
  refine ⟨⟨Ring.IsFRing.sq_nonneg, fun {a} ha hna ↦ le_antisymm (neg_nonneg.mp hna) ha⟩,
    fun b ↦ ⟨b ⊔ 0, (-b) ⊔ 0, le_sup_right, le_sup_right, ?_,
      Ring.IsFRing.posPart_mul_negPart_eq_zero b⟩⟩
  have hsup : b + ((-b) ⊔ 0) = b ⊔ 0 := by
    rw [add_sup, add_neg_cancel, add_zero, sup_comm]
  exact (sub_eq_iff_eq_add.mpr hsup.symm).symm

/-- Equivalence between `Subsemiring.IsFRingPartialOrdering P` and `Ring.IsFRing` lattice
orderings with positive cone $P$ on any reduced commutative ring $B$. -/
theorem isFRingPartialOrdering_iff_exists_isFRing {B : Type*} [CommRing B] [IsReduced B]
    (P : Subsemiring B) :
    IsFRingPartialOrdering P ↔
      ∃ (L : Lattice B),
        let : Lattice B := L
        ∃ (hF : Ring.IsFRing B),
          let : IsOrderedRing B := hF.toIsOrderedRing
          Subsemiring.nonneg B = P := by
  constructor
  · intro hP
    let : Lattice B := fRingLatticeOfCone hP
    have hF : Ring.IsFRing B := isFRing_of_isFRingPartialOrdering hP
    refine ⟨fRingLatticeOfCone hP, hF, ?_⟩
    let : IsOrderedRing B := hF.toIsOrderedRing
    ext x
    change @LE.le B (fRingLatticeOfCone hP).toLE 0 x ↔ x ∈ P
    rw [fRingLatticeOfCone_le_iff, sub_zero]
  · rintro ⟨L, hF, rfl⟩
    let : Lattice B := L
    exact isFRingPartialOrdering_of_isFRing B

end Subsemiring
