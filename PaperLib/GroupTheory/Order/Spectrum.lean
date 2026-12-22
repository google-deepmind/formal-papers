module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# Element-Order Spectra, Nilpotent Coprime Commutativity, and the Gruenberg–Kegel Prime Graph

This module develops the arithmetic and graph-theoretic invariants of finite-order elements in
monoids and groups: the order spectrum $\omega(M)$ (`Monoid.orderSpectrum`), the prime spectrum
$\pi(M)$ (`Monoid.primeSpectrum`), and the Gruenberg–Kegel prime graph $\Gamma(M)$
(`Monoid.primeGraph`), together with coprime-order commutativity in arbitrary nilpotent groups,
central-prime connectedness of $\Gamma(G)$, and explicit separation witnesses on
$\mathrm{Sym}(3)$ and $\mathbb{Z}/6\mathbb{Z}$.

## Main declarations

- `Monoid.orderSpectrum`: the set $\omega(M) \subseteq \mathbb{N}$ of positive element orders
  realized by finite-order elements of a monoid $M$.
- `Monoid.primeSpectrum`: the set $\pi(M) \subseteq \mathbb{N}$ of prime element orders of $M$.
- `Monoid.primeGraph`: the Gruenberg–Kegel simple graph $\Gamma(M)$ on $\pi(M)$ with $p \sim q$
  whenever $p \neq q$ and $p q \in \omega(M)$.
- `Monoid.orderSpectrum_eq_singleton_one_tfae`, `Group.orderSpectrum_eq_singleton_one_tfae`:
  three-way and four-way equivalences characterizing the absence of nontrivial finite-order
  elements and torsion-freeness.
- `Monoid.orderSpectrum_prod`, `Monoid.primeSpectrum_prod`: least-common-multiple and union
  formulas for spectra of direct products $M_1 \times M_2$.
- `Commute.of_coprime_orderOf_of_isNilpotent`: elements of coprime `orderOf` in any nilpotent
  group (not assumed finite) commute.
- `Group.mul_mem_orderSpectrum_of_coprime_of_isNilpotent`: coprime orders in $\omega(G)$ multiply
  within $\omega(G)$ for any nilpotent group $G$.
- `MulEquiv.primeGraphIso`: canonical graph isomorphism $\Gamma(M_1) \simeq_g \Gamma(M_2)$ induced
  by a monoid isomorphism $M_1 \simeq_* M_2$.
- `Group.primeGraph_eq_top_of_isNilpotent`, `CommGroup.primeGraph_eq_top`: completeness of
  $\Gamma(G)$ for nilpotent and commutative groups.
- `Group.connected_primeGraph_of_primeSpectrum_center_nonempty`,
  `Group.connected_primeGraph_of_center_nontrivial`: connectedness (with walk diameter at most $2$)
  of $\Gamma(G)$ whenever $Z(G)$ realizes a prime order or $G$ is finite with nontrivial center.
- `primeGraph_perm_fin_three_eq_bot`, `primeGraph_multiplicative_zmod_six_eq_top`: concrete
  separation witnesses on $\mathrm{Sym}(3)$ and $\mathbb{Z}/6\mathbb{Z}$ sharing prime spectrum
  $\{2, 3\}$ with edgeless disconnected vs. complete connected prime graphs.

## References

* Xuanlong Ma, Samir Zahirović, Yubo Lv, Yanhong She, *Forbidden subgraphs in enhanced power
  graphs of finite groups*, arXiv:2104.04754 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

/-! ### 1. Order spectrum, prime spectrum, and Gruenberg–Kegel prime graph -/

namespace Monoid

section Defs

variable {M : Type*} [Monoid M]

variable (M) in
/-- The *order spectrum* $\omega(M)$ of a monoid $M$ is the set of natural numbers realized as
`orderOf x` for finite-order elements $x \in M$. -/
def orderSpectrum : Set ℕ :=
  {n : ℕ | ∃ x : M, IsOfFinOrder x ∧ orderOf x = n}

variable (M) in
/-- Definitional expansion of `Monoid.orderSpectrum`. -/
theorem orderSpectrum_def :
    orderSpectrum M = {n : ℕ | ∃ x : M, IsOfFinOrder x ∧ orderOf x = n} :=
  rfl

/-- Membership in `Monoid.orderSpectrum`. -/
@[simp, grind =]
theorem mem_orderSpectrum_iff {n : ℕ} :
    n ∈ orderSpectrum M ↔ ∃ x : M, IsOfFinOrder x ∧ orderOf x = n :=
  Iff.rfl

variable (M) in
/-- The *prime spectrum* $\pi(M)$ of a monoid $M$ is the set of prime numbers belonging to the
order spectrum $\omega(M)$. -/
def primeSpectrum : Set ℕ :=
  {p ∈ orderSpectrum M | p.Prime}

variable (M) in
/-- Definitional expansion of `Monoid.primeSpectrum`. -/
theorem primeSpectrum_def :
    primeSpectrum M = {p ∈ orderSpectrum M | p.Prime} :=
  rfl

/-- Membership in `Monoid.primeSpectrum`. -/
@[simp, grind =]
theorem mem_primeSpectrum_iff {p : ℕ} :
    p ∈ primeSpectrum M ↔ p ∈ orderSpectrum M ∧ p.Prime :=
  Iff.rfl

variable (M) in
/-- The *Gruenberg–Kegel prime graph* $\Gamma(M)$ of a monoid $M$ is the simple undirected graph
with vertex type `Monoid.primeSpectrum M` in which two vertices $u$ and $v$ are adjacent if and
only if $(u : \mathbb{N}) \neq (v : \mathbb{N})$ and $(u : \mathbb{N}) \cdot (v : \mathbb{N})$
belongs to `Monoid.orderSpectrum M`. -/
def primeGraph : SimpleGraph (primeSpectrum M) where
  Adj u v := (u : ℕ) ≠ (v : ℕ) ∧ (u : ℕ) * (v : ℕ) ∈ orderSpectrum M
  symm := ⟨fun u v ⟨hne, hmul⟩ ↦ ⟨hne.symm, mul_comm (u : ℕ) (v : ℕ) ▸ hmul⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

variable (M) in
/-- Definitional expansion of `Monoid.primeGraph`. -/
theorem primeGraph_def :
    primeGraph M =
      { Adj := fun u v : primeSpectrum M ↦
          (u : ℕ) ≠ (v : ℕ) ∧ (u : ℕ) * (v : ℕ) ∈ orderSpectrum M
        symm := ⟨fun u v ⟨hne, hmul⟩ ↦ ⟨hne.symm, mul_comm (u : ℕ) (v : ℕ) ▸ hmul⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency in `Monoid.primeGraph`. -/
@[simp, grind =]
theorem primeGraph_adj_iff {u v : primeSpectrum M} :
    (primeGraph M).Adj u v ↔ (u : ℕ) ≠ (v : ℕ) ∧ (u : ℕ) * (v : ℕ) ∈ orderSpectrum M :=
  Iff.rfl

end Defs

/-! ### 2. Fundamental properties of order and prime spectra -/

section BasicMonoid

variable {M M₁ M₂ : Type*} [Monoid M] [Monoid M₁] [Monoid M₂]

variable (M) in
/-- Every monoid realizes order $1$ at the identity element. -/
theorem one_mem_orderSpectrum : 1 ∈ orderSpectrum M :=
  ⟨1, IsOfFinOrder.one, orderOf_one⟩

variable (M) in
/-- Zero never belongs to the order spectrum of a monoid, since finite-order elements have
strictly positive order. -/
theorem zero_notMem_orderSpectrum : 0 ∉ orderSpectrum M := by
  rintro ⟨x, hx, h0⟩
  exact hx.orderOf_pos.ne' h0

/-- Every element of `Monoid.orderSpectrum M` is strictly positive. -/
theorem pos_of_mem_orderSpectrum {n : ℕ} (hn : n ∈ orderSpectrum M) : 0 < n := by
  rcases hn with ⟨x, hx, rfl⟩
  exact hx.orderOf_pos

/-- Positive-order characterization of membership in `Monoid.orderSpectrum M`: a natural number $n$
belongs to $\omega(M)$ if and only if $0 < n$ and $n = \mathrm{orderOf}(x)$ for some $x \in M$. -/
theorem mem_orderSpectrum_iff_pos_and_exists {n : ℕ} :
    n ∈ orderSpectrum M ↔ 0 < n ∧ ∃ x : M, orderOf x = n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.orderOf_pos, x, rfl⟩
  · rintro ⟨hn, x, rfl⟩
    exact ⟨x, orderOf_pos_iff.mp hn, rfl⟩

/-- The order of any finite-order element belongs to `Monoid.orderSpectrum M`. -/
theorem orderOf_mem_orderSpectrum {x : M} (hx : IsOfFinOrder x) :
    orderOf x ∈ orderSpectrum M :=
  ⟨x, hx, rfl⟩

/-- Divisor closure of `Monoid.orderSpectrum M`: if $n \in \omega(M)$ and $d \mid n$, then
$d \in \omega(M)$. -/
theorem mem_orderSpectrum_of_dvd {n d : ℕ} (hn : n ∈ orderSpectrum M) (hd : d ∣ n) :
    d ∈ orderSpectrum M := by
  rcases hn with ⟨x, hx, rfl⟩
  have h0 : orderOf x ≠ 0 := hx.orderOf_pos.ne'
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hx.orderOf_pos
  have hord : orderOf (x ^ (orderOf x / d)) = d := orderOf_pow_orderOf_div h0 hd
  exact ⟨x ^ (orderOf x / d), orderOf_pos_iff.mp (hord.symm ▸ hd_pos), hord⟩

variable (M) in
/-- The prime spectrum $\pi(M)$ is contained in the order spectrum $\omega(M)$. -/
theorem primeSpectrum_subset_orderSpectrum : primeSpectrum M ⊆ orderSpectrum M :=
  fun _ hp ↦ hp.1

/-- The order spectrum of a monoid $M$ equals $\{1\}$ if and only if every finite-order element of
$M$ is $1$. -/
theorem orderSpectrum_eq_singleton_one_iff :
    orderSpectrum M = {1} ↔ ∀ x : M, IsOfFinOrder x → x = 1 := by
  constructor
  · intro h x hx
    have hmem : orderOf x ∈ ({1} : Set ℕ) := h ▸ orderOf_mem_orderSpectrum hx
    exact orderOf_eq_one_iff.mp (Set.mem_singleton_iff.mp hmem)
  · intro h
    ext n
    simp only [mem_orderSpectrum_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h x hx, orderOf_one]
    · rintro rfl
      exact ⟨1, IsOfFinOrder.one, orderOf_one⟩

/-- The prime spectrum of a monoid $M$ is empty if and only if every finite-order element of $M$
is $1$. -/
theorem primeSpectrum_eq_empty_iff :
    primeSpectrum M = ∅ ↔ ∀ x : M, IsOfFinOrder x → x = 1 := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    by_contra hx1
    have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
    exact h p ⟨mem_orderSpectrum_of_dvd (orderOf_mem_orderSpectrum hx) hdvd, hp⟩
  · rintro h p ⟨⟨x, hx, rfl⟩, hp⟩
    rw [h x hx, orderOf_one] at hp
    exact Nat.not_prime_one hp

/-- In any monoid $M$, $\pi(M) = \emptyset$ if and only if $\omega(M) = \{1\}$. -/
theorem primeSpectrum_eq_empty_iff_orderSpectrum_eq_singleton_one :
    primeSpectrum M = ∅ ↔ orderSpectrum M = {1} :=
  primeSpectrum_eq_empty_iff.trans orderSpectrum_eq_singleton_one_iff.symm

variable (M) in
/-- Three-way characterization of the absence of nontrivial finite-order elements in a monoid $M$:
$\omega(M) = \{1\}$, $\pi(M) = \emptyset$, and triviality of every finite-order element are
equivalent. -/
theorem orderSpectrum_eq_singleton_one_tfae :
    List.TFAE
      [orderSpectrum M = {1},
       primeSpectrum M = ∅,
       ∀ x : M, IsOfFinOrder x → x = 1] := by
  tfae_have 1 ↔ 3 := orderSpectrum_eq_singleton_one_iff
  tfae_have 2 ↔ 3 := primeSpectrum_eq_empty_iff
  tfae_finish

/-- For a monoid $M$ of bounded positive exponent (`Monoid.ExponentExists M`), a natural number $p$
belongs to `Monoid.primeSpectrum M` if and only if $p$ is prime and divides `Monoid.exponent M`. -/
theorem mem_primeSpectrum_iff_dvd_exponent (hM : ExponentExists M) {p : ℕ} :
    p ∈ primeSpectrum M ↔ p.Prime ∧ p ∣ exponent M := by
  constructor
  · rintro ⟨⟨x, _, rfl⟩, hp⟩
    exact ⟨hp, order_dvd_exponent x⟩
  · rintro ⟨hp, hdvd⟩
    have hexp_pos : 0 < exponent M := hM.exponent_pos
    have hlt : exponent M / p < exponent M := Nat.div_lt_self hexp_pos hp.one_lt
    have hdiv_pos : 0 < exponent M / p :=
      Nat.div_pos (Nat.le_of_dvd hexp_pos hdvd) hp.pos
    obtain ⟨x, hx⟩ := exponent_min (exponent M / p) hdiv_pos hlt
    have hx_fin : IsOfFinOrder x := hM.isOfFinOrder
    have hp_dvd_ord : p ∣ orderOf x := by
      by_contra hndvd
      have hcop : p.Coprime (orderOf x) := hp.coprime_iff_not_dvd.mpr hndvd
      have hord_dvd : orderOf x ∣ p * (exponent M / p) := by
        rw [Nat.mul_div_cancel' hdvd]
        exact order_dvd_exponent x
      exact hx (orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_left hord_dvd))
    exact ⟨mem_orderSpectrum_of_dvd (orderOf_mem_orderSpectrum hx_fin) hp_dvd_ord, hp⟩

/-- Injective monoid homomorphisms induce inclusion of order spectra. -/
theorem orderSpectrum_subset_of_injective (f : M₁ →* M₂) (hf : Function.Injective f) :
    orderSpectrum M₁ ⊆ orderSpectrum M₂ := by
  rintro n ⟨x, hx, rfl⟩
  exact ⟨f x, f.isOfFinOrder hx, orderOf_injective f hf x⟩

/-- Injective monoid homomorphisms induce inclusion of prime spectra. -/
theorem primeSpectrum_subset_of_injective (f : M₁ →* M₂) (hf : Function.Injective f) :
    primeSpectrum M₁ ⊆ primeSpectrum M₂ :=
  fun _ ⟨hn, hp⟩ ↦ ⟨orderSpectrum_subset_of_injective f hf hn, hp⟩

variable (M₁ M₂) in
/-- Product formula for the order spectrum: $\omega(M_1 \times M_2)$ is the set of least common
multiples $\mathrm{lcm}(a, b)$ as $a$ ranges over $\omega(M_1)$ and $b$ ranges over
$\omega(M_2)$. -/
theorem orderSpectrum_prod :
    orderSpectrum (M₁ × M₂) = Set.image2 Nat.lcm (orderSpectrum M₁) (orderSpectrum M₂) := by
  ext n
  simp only [mem_orderSpectrum_iff, Set.mem_image2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [IsOfFinOrder.prod_iff] at hx
    exact ⟨orderOf x.1, ⟨x.1, hx.1, rfl⟩, orderOf x.2, ⟨x.2, hx.2, rfl⟩, (Prod.orderOf x).symm⟩
  · rintro ⟨a, ⟨x₁, hx₁, rfl⟩, b, ⟨x₂, hx₂, rfl⟩, rfl⟩
    exact ⟨(x₁, x₂), IsOfFinOrder.prod_iff.mpr ⟨hx₁, hx₂⟩, Prod.orderOf (x₁, x₂)⟩

variable (M₁ M₂) in
/-- Product formula for the prime spectrum: $\pi(M_1 \times M_2) = \pi(M_1) \cup \pi(M_2)$. -/
theorem primeSpectrum_prod :
    primeSpectrum (M₁ × M₂) = primeSpectrum M₁ ∪ primeSpectrum M₂ := by
  ext p
  constructor
  · rintro ⟨hp_ord, hp⟩
    rw [orderSpectrum_prod, Set.mem_image2] at hp_ord
    obtain ⟨a, ha, b, hb, hlcm⟩ := hp_ord
    have ha_dvd : a ∣ p := hlcm ▸ Nat.dvd_lcm_left a b
    have hb_dvd : b ∣ p := hlcm ▸ Nat.dvd_lcm_right a b
    rcases (Nat.dvd_prime hp).mp ha_dvd with rfl | rfl
    · rcases (Nat.dvd_prime hp).mp hb_dvd with rfl | rfl
      · rw [Nat.lcm_one_left] at hlcm
        exact absurd (hlcm ▸ hp) Nat.not_prime_one
      · exact Or.inr ⟨hb, hp⟩
    · exact Or.inl ⟨ha, hp⟩
  · rintro (hp₁ | hp₂)
    · exact primeSpectrum_subset_of_injective (MonoidHom.inl M₁ M₂) (Prod.mk_left_injective 1) hp₁
    · exact primeSpectrum_subset_of_injective (MonoidHom.inr M₁ M₂) (Prod.mk_right_injective 1) hp₂

end BasicMonoid

end Monoid

namespace MulEquiv

section SpectrumEquiv

variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]

/-- Monoid isomorphisms preserve `Monoid.orderSpectrum`. -/
theorem orderSpectrum_eq (e : M₁ ≃* M₂) :
    Monoid.orderSpectrum M₁ = Monoid.orderSpectrum M₂ :=
  Set.Subset.antisymm
    (Monoid.orderSpectrum_subset_of_injective e.toMonoidHom e.injective)
    (Monoid.orderSpectrum_subset_of_injective e.symm.toMonoidHom e.symm.injective)

/-- Monoid isomorphisms preserve `Monoid.primeSpectrum`. -/
theorem primeSpectrum_eq (e : M₁ ≃* M₂) :
    Monoid.primeSpectrum M₁ = Monoid.primeSpectrum M₂ :=
  Set.Subset.antisymm
    (Monoid.primeSpectrum_subset_of_injective e.toMonoidHom e.injective)
    (Monoid.primeSpectrum_subset_of_injective e.symm.toMonoidHom e.symm.injective)

end SpectrumEquiv

end MulEquiv

namespace Group

section BasicGroup

variable {G : Type*} [Group G]

/-- A group $G$ has order spectrum $\{1\}$ if and only if $G$ is torsion-free
(`IsMulTorsionFree G`). -/
theorem orderSpectrum_eq_singleton_one_iff_isMulTorsionFree :
    Monoid.orderSpectrum G = {1} ↔ IsMulTorsionFree G := by
  rw [Monoid.orderSpectrum_eq_singleton_one_iff, isMulTorsionFree_iff_not_isOfFinOrder]
  exact ⟨fun h x hx hfin ↦ hx (h x hfin), fun h x hfin ↦ by_contra fun hx ↦ h hx hfin⟩

/-- A group $G$ has empty prime spectrum if and only if $G$ is torsion-free
(`IsMulTorsionFree G`). -/
theorem primeSpectrum_eq_empty_iff_isMulTorsionFree :
    Monoid.primeSpectrum G = ∅ ↔ IsMulTorsionFree G :=
  Monoid.primeSpectrum_eq_empty_iff_orderSpectrum_eq_singleton_one.trans
    orderSpectrum_eq_singleton_one_iff_isMulTorsionFree

variable (G) in
/-- Four-way characterization of torsion-freeness in a group $G$: $\omega(G) = \{1\}$,
$\pi(G) = \emptyset$, triviality of every finite-order element, and `IsMulTorsionFree G` are
equivalent. -/
theorem orderSpectrum_eq_singleton_one_tfae :
    List.TFAE
      [Monoid.orderSpectrum G = {1},
       Monoid.primeSpectrum G = ∅,
       ∀ g : G, IsOfFinOrder g → g = 1,
       IsMulTorsionFree G] := by
  tfae_have 1 ↔ 3 := Monoid.orderSpectrum_eq_singleton_one_iff
  tfae_have 2 ↔ 3 := Monoid.primeSpectrum_eq_empty_iff
  tfae_have 1 ↔ 4 := orderSpectrum_eq_singleton_one_iff_isMulTorsionFree
  tfae_finish

/-- By Lagrange's and Cauchy's theorems, a natural number $p$ belongs to `Monoid.primeSpectrum G`
for a finite group $G$ if and only if $p$ is prime and divides `Nat.card G`. -/
theorem mem_primeSpectrum_iff_dvd_natCard [Finite G] {p : ℕ} :
    p ∈ Monoid.primeSpectrum G ↔ p.Prime ∧ p ∣ Nat.card G := by
  constructor
  · rintro ⟨⟨g, _, rfl⟩, hp⟩
    exact ⟨hp, orderOf_dvd_natCard g⟩
  · rintro ⟨hp, hdvd⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    exact ⟨⟨g, orderOf_pos_iff.mp (hg ▸ hp.pos), hg⟩, hp⟩

/-- For a finite group $G$ and a commutative semiring $k$, `(Nat.card G : k)` is a unit in $k$ if
and only if `(p : k)` is a unit in $k$ for every $p \in \pi(G)$ (bridging
`TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf` to `Monoid.primeSpectrum`). -/
theorem isUnit_natCard_iff_forall_mem_primeSpectrum [Finite G] {k : Type*} [CommSemiring k] :
    IsUnit (Nat.card G : k) ↔ ∀ p ∈ Monoid.primeSpectrum G, IsUnit (p : k) := by
  rw [TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf]
  constructor
  · rintro h p ⟨⟨g, _, rfl⟩, _⟩
    exact h g
  · intro h g
    have hg_fin : IsOfFinOrder g := isOfFinOrder_of_finite g
    suffices ∀ n : ℕ, 0 < n → n ∣ orderOf g → IsUnit (n : k) from
      this (orderOf g) hg_fin.orderOf_pos dvd_rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn_pos hdvd
      by_cases hn1 : n = 1
      · subst hn1
        simp
      · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hp_dvd
        have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn_pos
        have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
        have hp_mem : p ∈ Monoid.primeSpectrum G :=
          ⟨Monoid.mem_orderSpectrum_of_dvd (Monoid.orderOf_mem_orderSpectrum hg_fin)
            (dvd_of_mul_right_dvd hdvd), hp⟩
        rw [Nat.cast_mul]
        exact (h p hp_mem).mul (ih m hm_lt hm_pos (dvd_of_mul_left_dvd hdvd))

/-- For a torsion group $G$ (where every element has finite order) and any set
$\pi \subseteq \mathbb{N}$, `IsPiGroup π G` holds if and only if `Monoid.primeSpectrum G ⊆ π`. -/
theorem isPiGroup_iff_primeSpectrum_subset {π : Set ℕ} (hfin : ∀ g : G, IsOfFinOrder g) :
    IsPiGroup π G ↔ Monoid.primeSpectrum G ⊆ π := by
  rw [isPiGroup_iff]
  constructor
  · rintro h p ⟨⟨g, _, hg⟩, hp⟩
    exact (h g).2 p hp (hg ▸ dvd_rfl)
  · intro h g
    exact ⟨hfin g, fun p hp hdvd ↦
      h ⟨Monoid.mem_orderSpectrum_of_dvd (Monoid.orderOf_mem_orderSpectrum (hfin g)) hdvd, hp⟩⟩

end BasicGroup

end Group

/-! ### 3. Coprime-order commutativity in arbitrary nilpotent groups -/

section NilpotentCoprime

private lemma central_comm_pow_left {G : Type*} [Group G] {x y : G}
    (hz : ⁅x, y⁆ ∈ Subgroup.center G) (k : ℕ) :
    x ^ k * y = y * x ^ k * ⁅x, y⁆ ^ k := by
  have hzc : ∀ g : G, g * ⁅x, y⁆ = ⁅x, y⁆ * g := Subgroup.mem_center_iff.mp hz
  have hxy : x * y = y * x * ⁅x, y⁆ := by
    calc
      x * y = ⁅x, y⁆ * (y * x) := by group
      _ = y * x * ⁅x, y⁆ := (hzc (y * x)).symm
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x ^ (k + 1) * y = x * (x ^ k * y) := by rw [pow_succ', mul_assoc]
      _ = x * (y * x ^ k * ⁅x, y⁆ ^ k) := by rw [ih]
      _ = (x * y) * x ^ k * ⁅x, y⁆ ^ k := by simp only [mul_assoc]
      _ = (y * x * ⁅x, y⁆) * x ^ k * ⁅x, y⁆ ^ k := by rw [hxy]
      _ = y * x * (⁅x, y⁆ * x ^ k) * ⁅x, y⁆ ^ k := by simp only [mul_assoc]
      _ = y * x * (x ^ k * ⁅x, y⁆) * ⁅x, y⁆ ^ k := by rw [← hzc (x ^ k)]
      _ = y * (x * x ^ k) * (⁅x, y⁆ * ⁅x, y⁆ ^ k) := by simp only [mul_assoc]
      _ = y * x ^ (k + 1) * ⁅x, y⁆ ^ (k + 1) := by rw [← pow_succ', ← pow_succ']

private lemma central_comm_pow_right {G : Type*} [Group G] {x y : G}
    (hz : ⁅x, y⁆ ∈ Subgroup.center G) (k : ℕ) :
    x * y ^ k = y ^ k * x * ⁅x, y⁆ ^ k := by
  have hzc : ∀ g : G, g * ⁅x, y⁆ = ⁅x, y⁆ * g := Subgroup.mem_center_iff.mp hz
  have hxy : x * y = y * x * ⁅x, y⁆ := by
    calc
      x * y = ⁅x, y⁆ * (y * x) := by group
      _ = y * x * ⁅x, y⁆ := (hzc (y * x)).symm
  induction k with
  | zero => simp
  | succ k ih =>
    have hzy : ⁅x, y⁆ ^ k * y = y * ⁅x, y⁆ ^ k :=
      ((Commute.symm (hzc y)).pow_left k).eq
    calc
      x * y ^ (k + 1) = (x * y ^ k) * y := by rw [pow_succ, ← mul_assoc]
      _ = (y ^ k * x * ⁅x, y⁆ ^ k) * y := by rw [ih]
      _ = y ^ k * x * (⁅x, y⁆ ^ k * y) := by simp only [mul_assoc]
      _ = y ^ k * x * (y * ⁅x, y⁆ ^ k) := by rw [hzy]
      _ = y ^ k * (x * y) * ⁅x, y⁆ ^ k := by simp only [mul_assoc]
      _ = y ^ k * (y * x * ⁅x, y⁆) * ⁅x, y⁆ ^ k := by rw [hxy]
      _ = (y ^ k * y) * x * (⁅x, y⁆ * ⁅x, y⁆ ^ k) := by simp only [mul_assoc]
      _ = y ^ (k + 1) * x * ⁅x, y⁆ ^ (k + 1) := by rw [← pow_succ, ← pow_succ']

/-- In any nilpotent group $G$ (not assumed finite), two elements $x, y \in G$ whose natural-valued
element orders `orderOf x` and `orderOf y` are coprime commute. -/
theorem Commute.of_coprime_orderOf_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    {x y : G} (hcop : Nat.Coprime (orderOf x) (orderOf y)) : Commute x y := by
  suffices ∀ (c : ℕ) (H : Type _) [Group H] [Group.IsNilpotent H],
      Group.nilpotencyClass H ≤ c →
      ∀ {a b : H}, Nat.Coprime (orderOf a) (orderOf b) → Commute a b from
    this (Group.nilpotencyClass G) G le_rfl hcop
  intro c
  induction c with
  | zero =>
    intro H _ _ hc a b _
    have : Subsingleton H :=
      Group.nilpotencyClass_zero_iff_subsingleton.mp (Nat.eq_zero_of_le_zero hc)
    exact Subsingleton.elim (a * b) (b * a)
  | succ c ih =>
    intro H _ _ hc a b hab
    let q : H →* H ⧸ Subgroup.center H := QuotientGroup.mk' (Subgroup.center H)
    have hcl : Group.nilpotencyClass (H ⧸ Subgroup.center H) ≤ c := by
      rw [Group.nilpotencyClass_quotient_center]
      omega
    have hcop_q : Nat.Coprime (orderOf (q a)) (orderOf (q b)) :=
      Nat.Coprime.coprime_dvd_left (orderOf_map_dvd q a)
        (Nat.Coprime.coprime_dvd_right (orderOf_map_dvd q b) hab)
    have hcomm_q : Commute (q a) (q b) := ih (H ⧸ Subgroup.center H) hcl hcop_q
    have hz : ⁅a, b⁆ ∈ Subgroup.center H := by
      rw [← QuotientGroup.eq_one_iff]
      change q ⁅a, b⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr hcomm_q
    have hzm : ⁅a, b⁆ ^ orderOf a = 1 := by
      have h1 := central_comm_pow_left hz (orderOf a)
      rw [pow_orderOf_eq_one, one_mul, mul_one] at h1
      exact mul_left_cancel (h1.symm.trans (mul_one b).symm)
    have hzn : ⁅a, b⁆ ^ orderOf b = 1 := by
      have h2 := central_comm_pow_right hz (orderOf b)
      rw [pow_orderOf_eq_one, mul_one, one_mul] at h2
      exact mul_left_cancel (h2.symm.trans (mul_one a).symm)
    have hz_dvd : orderOf ⁅a, b⁆ ∣ Nat.gcd (orderOf a) (orderOf b) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzm) (orderOf_dvd_of_pow_eq_one hzn)
    rw [hab.gcd_eq_one, Nat.dvd_one] at hz_dvd
    exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp hz_dvd)

/-- In any nilpotent group $G$ (not assumed finite), if $a, b \in \omega(G)$ are coprime, then
$a b \in \omega(G)$. -/
theorem Group.mul_mem_orderSpectrum_of_coprime_of_isNilpotent {G : Type*} [Group G]
    [Group.IsNilpotent G] {a b : ℕ} (ha : a ∈ Monoid.orderSpectrum G)
    (hb : b ∈ Monoid.orderSpectrum G) (hab : Nat.Coprime a b) :
    a * b ∈ Monoid.orderSpectrum G := by
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  have hcomm : Commute x y := Commute.of_coprime_orderOf_of_isNilpotent hab
  have hmul_pos : 0 < orderOf x * orderOf y := mul_pos hx.orderOf_pos hy.orderOf_pos
  have hord : orderOf (x * y) = orderOf x * orderOf y :=
    hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hab
  exact ⟨x * y, orderOf_pos_iff.mp (hord.symm ▸ hmul_pos), hord⟩

end NilpotentCoprime

/-! ### 4. Structural theorems for the Gruenberg–Kegel prime graph -/

namespace MulEquiv

section PrimeGraphIso

variable {M M₁ M₂ M₃ : Type*} [Monoid M] [Monoid M₁] [Monoid M₂] [Monoid M₃]

/-- A monoid isomorphism $e : M_1 \simeq_* M_2$ induces a canonical graph isomorphism
`e.primeGraphIso : Monoid.primeGraph M₁ ≃g Monoid.primeGraph M₂` between their Gruenberg–Kegel
prime graphs. -/
def primeGraphIso (e : M₁ ≃* M₂) :
    Monoid.primeGraph M₁ ≃g Monoid.primeGraph M₂ where
  toFun u := ⟨u.val, e.primeSpectrum_eq ▸ u.property⟩
  invFun v := ⟨v.val, e.primeSpectrum_eq.symm ▸ v.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, Monoid.primeGraph_adj_iff, ne_eq, e.orderSpectrum_eq]

/-- Definitional expansion of `MulEquiv.primeGraphIso`. -/
theorem primeGraphIso_def (e : M₁ ≃* M₂) :
    e.primeGraphIso =
      { toFun := fun u ↦ ⟨u.val, e.primeSpectrum_eq ▸ u.property⟩
        invFun := fun v ↦ ⟨v.val, e.primeSpectrum_eq.symm ▸ v.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by
          intro u v
          simp only [Equiv.coe_fn_mk, Monoid.primeGraph_adj_iff, ne_eq, e.orderSpectrum_eq] } :=
  rfl

/-- Forward evaluation of `MulEquiv.primeGraphIso` preserves the underlying prime number. -/
@[simp, grind =]
theorem primeGraphIso_apply (e : M₁ ≃* M₂) (u : Monoid.primeSpectrum M₁) :
    ((e.primeGraphIso u : Monoid.primeSpectrum M₂) : ℕ) = u :=
  rfl

/-- Inverse evaluation of `MulEquiv.primeGraphIso` preserves the underlying prime number. -/
@[simp, grind =]
theorem primeGraphIso_symm_apply (e : M₁ ≃* M₂) (v : Monoid.primeSpectrum M₂) :
    ((e.primeGraphIso.symm v : Monoid.primeSpectrum M₁) : ℕ) = v :=
  rfl

/-- The inverse of `e.primeGraphIso` is the prime-graph isomorphism induced by `e.symm`. -/
@[simp]
theorem primeGraphIso_symm (e : M₁ ≃* M₂) :
    e.primeGraphIso.symm = e.symm.primeGraphIso := by
  ext v
  rfl

variable (M) in
/-- The identity monoid isomorphism induces the identity isomorphism on `Monoid.primeGraph M`. -/
@[simp]
theorem primeGraphIso_refl :
    (MulEquiv.refl M).primeGraphIso = SimpleGraph.Iso.refl := by
  ext u
  rfl

/-- `MulEquiv.primeGraphIso` respects composition of monoid isomorphisms. -/
theorem primeGraphIso_trans (e₁ : M₁ ≃* M₂) (e₂ : M₂ ≃* M₃) :
    (e₁.trans e₂).primeGraphIso = e₁.primeGraphIso.trans e₂.primeGraphIso := by
  ext u
  rfl

end PrimeGraphIso

end MulEquiv

namespace Monoid

/-- Cross-edge adjacency in the Gruenberg–Kegel prime graph of a direct product: any
$p \in \pi(M_1)$ and $q \in \pi(M_2)$ with $p \neq q$ are adjacent in $\Gamma(M_1 \times M_2)$. -/
theorem primeGraph_prod_adj_of_ne {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {p q : ℕ}
    (hp : p ∈ primeSpectrum M₁) (hq : q ∈ primeSpectrum M₂) (hne : p ≠ q) :
    (primeGraph (M₁ × M₂)).Adj
      ⟨p, primeSpectrum_subset_of_injective (MonoidHom.inl M₁ M₂) (Prod.mk_left_injective 1) hp⟩
      ⟨q, primeSpectrum_subset_of_injective (MonoidHom.inr M₁ M₂)
        (Prod.mk_right_injective 1) hq⟩ := by
  refine ⟨hne, ?_⟩
  rw [orderSpectrum_prod, Set.mem_image2]
  have hcop : p.Coprime q := (Nat.coprime_primes hp.2 hq.2).mpr hne
  exact ⟨p, hp.1, q, hq.1, hcop.lcm_eq_mul⟩

end Monoid

namespace Group

section PrimeGraphStructure

variable {G : Type*} [Group G]

variable (G) in
/-- For any nilpotent group $G$ (not assumed finite), the Gruenberg–Kegel prime graph $\Gamma(G)$
is complete (`⊤`). -/
theorem primeGraph_eq_top_of_isNilpotent [Group.IsNilpotent G] :
    Monoid.primeGraph G = ⊤ := by
  ext u v
  simp only [Monoid.primeGraph_adj_iff, SimpleGraph.top_adj, Ne, Subtype.ext_iff]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  have hcop : (u : ℕ).Coprime (v : ℕ) := (Nat.coprime_primes u.property.2 v.property.2).mpr hne
  exact mul_mem_orderSpectrum_of_coprime_of_isNilpotent u.property.1 v.property.1 hcop

/-- Every prime in the prime spectrum of the center $Z(G)$ belongs to the prime spectrum of $G$. -/
theorem mem_primeSpectrum_of_mem_primeSpectrum_center {p : ℕ}
    (hp : p ∈ Monoid.primeSpectrum (Subgroup.center G)) :
    p ∈ Monoid.primeSpectrum G :=
  Monoid.primeSpectrum_subset_of_injective
    (Subgroup.center G).subtype (Subgroup.center G).subtype_injective hp

/-- A prime $p \in \pi(Z(G))$ realized in the center of $G$ is adjacent in $\Gamma(G)$ to every
distinct prime $v \in \pi(G)$. -/
theorem primeGraph_adj_of_mem_primeSpectrum_center {p : ℕ}
    (hp : p ∈ Monoid.primeSpectrum (Subgroup.center G))
    (v : Monoid.primeSpectrum G) (hne : p ≠ (v : ℕ)) :
    (Monoid.primeGraph G).Adj ⟨p, mem_primeSpectrum_of_mem_primeSpectrum_center hp⟩ v := by
  rw [Monoid.primeGraph_adj_iff]
  refine ⟨hne, ?_⟩
  rcases hp with ⟨⟨z, _, hz_ord⟩, hp_prime⟩
  rcases v with ⟨q, ⟨⟨y, _, hy_ord⟩, hq_prime⟩⟩
  have hz_ord' : orderOf (z : G) = p := by
    rw [Subgroup.orderOf_coe, hz_ord]
  have hcomm : Commute (z : G) y := (Subgroup.mem_center_iff.mp z.property y).symm
  have hcop : (orderOf (z : G)).Coprime (orderOf y) := by
    rw [hz_ord', hy_ord]
    exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
  have hord : orderOf ((z : G) * y) = p * q := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hz_ord', hy_ord]
  have hpos : 0 < p * q := mul_pos hp_prime.pos hq_prime.pos
  exact ⟨(z : G) * y, orderOf_pos_iff.mp (hord.symm ▸ hpos), hord⟩

/-- Whenever $\pi(Z(G))$ is nonempty, every pair of vertices $u, v \in \pi(G)$ is joined in
$\Gamma(G)$ by a walk of length at most $2$. -/
theorem exists_walk_length_le_two_of_primeSpectrum_center_nonempty
    (hc : (Monoid.primeSpectrum (Subgroup.center G)).Nonempty)
    (u v : Monoid.primeSpectrum G) :
    ∃ w : (Monoid.primeGraph G).Walk u v, w.length ≤ 2 := by
  obtain ⟨p, hp⟩ := hc
  let c : Monoid.primeSpectrum G := ⟨p, mem_primeSpectrum_of_mem_primeSpectrum_center hp⟩
  have hstep :
      ∀ x : Monoid.primeSpectrum G, ∃ wx : (Monoid.primeGraph G).Walk c x, wx.length ≤ 1 := by
    intro x
    by_cases hcx : c = x
    · subst hcx
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le 1⟩
    · have hne : p ≠ (x : ℕ) := fun h ↦ hcx (Subtype.ext h)
      exact ⟨(primeGraph_adj_of_mem_primeSpectrum_center hp x hne).toWalk, le_rfl⟩
  obtain ⟨wu, hwu⟩ := hstep u
  obtain ⟨wv, hwv⟩ := hstep v
  refine ⟨wu.reverse.append wv, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

/-- Whenever $\pi(Z(G))$ is nonempty, the Gruenberg–Kegel prime graph $\Gamma(G)$ is connected. -/
theorem connected_primeGraph_of_primeSpectrum_center_nonempty
    (hc : (Monoid.primeSpectrum (Subgroup.center G)).Nonempty) :
    (Monoid.primeGraph G).Connected := by
  obtain ⟨p, hp⟩ := hc
  refine (SimpleGraph.connected_iff_exists_forall_reachable (Monoid.primeGraph G)).mpr
    ⟨⟨p, mem_primeSpectrum_of_mem_primeSpectrum_center hp⟩, fun v ↦ ?_⟩
  obtain ⟨w, _⟩ := exists_walk_length_le_two_of_primeSpectrum_center_nonempty ⟨p, hp⟩
    ⟨p, mem_primeSpectrum_of_mem_primeSpectrum_center hp⟩ v
  exact w.reachable

variable (G) in
/-- For any finite group $G$ with nontrivial center (`Nontrivial (Subgroup.center G)`), the
Gruenberg–Kegel prime graph $\Gamma(G)$ is connected. -/
theorem connected_primeGraph_of_center_nontrivial [Finite G] [Nontrivial (Subgroup.center G)] :
    (Monoid.primeGraph G).Connected := by
  have hcard : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hcard.ne'
  exact connected_primeGraph_of_primeSpectrum_center_nonempty
    ⟨p, mem_primeSpectrum_iff_dvd_natCard.mpr ⟨hp, hdvd⟩⟩

/-- Contrapositive central obstruction: if $G$ is a finite group whose Gruenberg–Kegel prime graph
$\Gamma(G)$ is not connected, then the center of $G$ is trivial (`Subgroup.center G = ⊥`). -/
theorem center_eq_bot_of_not_connected_primeGraph [Finite G]
    (hnc : ¬ (Monoid.primeGraph G).Connected) :
    Subgroup.center G = ⊥ := by
  by_contra hne
  have : Nontrivial (Subgroup.center G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  exact hnc (connected_primeGraph_of_center_nontrivial G)

end PrimeGraphStructure

end Group

namespace CommGroup

/-- For any commutative group $G$, the Gruenberg–Kegel prime graph $\Gamma(G)$ is complete (`⊤`). -/
theorem primeGraph_eq_top (G : Type*) [CommGroup G] :
    Monoid.primeGraph G = ⊤ :=
  Group.primeGraph_eq_top_of_isNilpotent G

end CommGroup

/-! ### 5. Explicit separation witnesses on $\mathrm{Sym}(3)$ and $\mathbb{Z}/6\mathbb{Z}$ -/

section Witnesses

private lemma prime_dvd_six_iff {p : ℕ} : p.Prime ∧ p ∣ 6 ↔ p = 2 ∨ p = 3 := by
  constructor
  · rintro ⟨hp, hdvd⟩
    have h1 : p ∣ 2 * 3 := hdvd
    rcases hp.dvd_mul.mp h1 with h2 | h3
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
    · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one)
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, by decide⟩
    · exact ⟨Nat.prime_three, by decide⟩

/-- The symmetric group $\mathrm{Sym}(3)$ (`Equiv.Perm (Fin 3)`) has prime spectrum $\{2, 3\}$. -/
theorem primeSpectrum_perm_fin_three :
    Monoid.primeSpectrum (Equiv.Perm (Fin 3)) = {2, 3} := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  ext p
  rw [Group.mem_primeSpectrum_iff_dvd_natCard, hcard, prime_dvd_six_iff]
  simp

/-- The symmetric group $\mathrm{Sym}(3)$ has no element of order $6$
($6 \notin \omega(\mathrm{Sym}(3))$), since an element of order $6 = |\mathrm{Sym}(3)|$ would
force $\mathrm{Sym}(3)$ to be commutative. -/
theorem six_notMem_orderSpectrum_perm_fin_three :
    6 ∉ Monoid.orderSpectrum (Equiv.Perm (Fin 3)) := by
  rintro ⟨g, _, hg⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have htop : Subgroup.zpowers g = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zpowers, hg, hcard]
  have hcomm_zpow : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro a b
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top b)
    rw [← zpow_add, add_comm, zpow_add]
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 := by
    decide
  exact hne (hcomm_zpow _ _)

/-- The Gruenberg–Kegel prime graph of $\mathrm{Sym}(3)$ is edgeless (`⊥`). -/
theorem primeGraph_perm_fin_three_eq_bot :
    Monoid.primeGraph (Equiv.Perm (Fin 3)) = ⊥ := by
  ext u v
  simp only [Monoid.primeGraph_adj_iff, SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hmul
  have hu : (u : ℕ) = 2 ∨ (u : ℕ) = 3 := by
    simpa [primeSpectrum_perm_fin_three] using u.property
  have hv : (v : ℕ) = 2 ∨ (v : ℕ) = 3 := by
    simpa [primeSpectrum_perm_fin_three] using v.property
  have hprod : (u : ℕ) * (v : ℕ) = 6 := by
    rcases hu with hu2 | hu3 <;> rcases hv with hv2 | hv3
    · exact absurd (hu2.trans hv2.symm) hne
    · rw [hu2, hv3]
    · rw [hu3, hv2]
    · exact absurd (hu3.trans hv3.symm) hne
  exact six_notMem_orderSpectrum_perm_fin_three (hprod ▸ hmul)

/-- The Gruenberg–Kegel prime graph of $\mathrm{Sym}(3)$ is disconnected (it has two isolated
vertices $2$ and $3$). -/
theorem not_connected_primeGraph_perm_fin_three :
    ¬ (Monoid.primeGraph (Equiv.Perm (Fin 3))).Connected := by
  have h2 : 2 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
    rw [primeSpectrum_perm_fin_three]; simp
  have h3 : 3 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
    rw [primeSpectrum_perm_fin_three]; simp
  have : Nontrivial (Monoid.primeSpectrum (Equiv.Perm (Fin 3))) :=
    ⟨⟨2, h2⟩, ⟨3, h3⟩, by simp⟩
  rw [primeGraph_perm_fin_three_eq_bot]
  exact SimpleGraph.not_connected_bot

/-- The cyclic group $\mathbb{Z}/6\mathbb{Z}$ (`Multiplicative (ZMod 6)`) has prime spectrum
$\{2, 3\}$, matching $\pi(\mathrm{Sym}(3))$. -/
theorem primeSpectrum_multiplicative_zmod_six :
    Monoid.primeSpectrum (Multiplicative (ZMod 6)) = {2, 3} := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  ext p
  rw [Group.mem_primeSpectrum_iff_dvd_natCard, hcard, prime_dvd_six_iff]
  simp

/-- In contrast to $\mathrm{Sym}(3)$, the cyclic group $\mathbb{Z}/6\mathbb{Z}$ realizes element
order $6$ ($6 \in \omega(\mathbb{Z}/6\mathbb{Z})$). -/
theorem six_mem_orderSpectrum_multiplicative_zmod_six :
    6 ∈ Monoid.orderSpectrum (Multiplicative (ZMod 6)) := by
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 6)) = 6 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  exact ⟨Multiplicative.ofAdd (1 : ZMod 6),
    isOfFinOrder_of_finite (Multiplicative.ofAdd (1 : ZMod 6)), hord⟩

/-- The Gruenberg–Kegel prime graph of $\mathbb{Z}/6\mathbb{Z}$ is complete (`⊤`). -/
theorem primeGraph_multiplicative_zmod_six_eq_top :
    Monoid.primeGraph (Multiplicative (ZMod 6)) = ⊤ :=
  CommGroup.primeGraph_eq_top (Multiplicative (ZMod 6))

/-- The Gruenberg–Kegel prime graph of $\mathbb{Z}/6\mathbb{Z}$ is connected. -/
theorem connected_primeGraph_multiplicative_zmod_six :
    (Monoid.primeGraph (Multiplicative (ZMod 6))).Connected := by
  have h2 : 2 ∈ Monoid.primeSpectrum (Multiplicative (ZMod 6)) := by
    rw [primeSpectrum_multiplicative_zmod_six]; simp
  have : Nonempty (Monoid.primeSpectrum (Multiplicative (ZMod 6))) := ⟨⟨2, h2⟩⟩
  rw [primeGraph_multiplicative_zmod_six_eq_top]
  exact SimpleGraph.connected_top

/-- The Gruenberg–Kegel prime graph of $\mathbb{Z}/6\mathbb{Z}$ is nonempty of edges (`≠ ⊥`),
separating $\mathbb{Z}/6\mathbb{Z}$ from $\mathrm{Sym}(3)$ despite identical prime spectra. -/
theorem primeGraph_multiplicative_zmod_six_ne_bot :
    Monoid.primeGraph (Multiplicative (ZMod 6)) ≠ ⊥ := by
  intro hbot
  have h2 : 2 ∈ Monoid.primeSpectrum (Multiplicative (ZMod 6)) := by
    rw [primeSpectrum_multiplicative_zmod_six]; simp
  have h3 : 3 ∈ Monoid.primeSpectrum (Multiplicative (ZMod 6)) := by
    rw [primeSpectrum_multiplicative_zmod_six]; simp
  have : Nontrivial (Monoid.primeSpectrum (Multiplicative (ZMod 6))) :=
    ⟨⟨2, h2⟩, ⟨3, h3⟩, by simp⟩
  exact SimpleGraph.not_connected_bot (hbot ▸ connected_primeGraph_multiplicative_zmod_six)

end Witnesses
