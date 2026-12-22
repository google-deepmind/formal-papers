module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.GroupTheory.Order.Spectrum
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The $N$-Prime Graph of a Group

This module defines and develops the basic theory of the $N$-prime graph $\Gamma_{\mathrm{N}}(X)$
of a group $X$ (introduced by E. Pacifici, Á. del Río, and M. Vergani, *J. London Math. Soc.*
2026), as a directed refinement of the Gruenberg–Kegel prime graph `Monoid.primeGraph X`
(`PaperLib.GroupTheory.Order.Spectrum`) using `Digraph`
(`PaperLib.Combinatorics.Digraph.Basic`).

The vertex set of $\Gamma_{\mathrm{N}}(X)$ is the prime spectrum `Monoid.primeSpectrum X`, and a
directed arc $q \to p$ (`(Group.nPrimeGraph X).Adj q p`) holds if and only if $q \neq p$ and some
element $y \in X$ of order $q$ normalizes a subgroup $P \le X$ of prime order $p$.

## Main declarations

- `Group.nPrimeGraph`, `Group.nPrimeGraph_def`, `Group.nPrimeGraph_adj_iff`: the $N$-prime digraph
  $\Gamma_{\mathrm{N}}(X)$ and its definitional and adjacency characterizations.
- `Group.nPrimeGraph_isLoopless`: $\Gamma_{\mathrm{N}}(X)$ is loopless for every group $X$.
- `Group.nPrimeGraph_adj_of_zpowers`, `Group.exists_zpowers_of_nPrimeGraph_adj`: characterization
  of arcs $q \to p$ via cyclic normalizers $y \in N_X(\langle u \rangle)$ with
  $\mathrm{orderOf}(u) = p$ and $\mathrm{orderOf}(y) = q$.
- `Group.nPrimeGraph_adj_of_injective`: functoriality of $\Gamma_{\mathrm{N}}$ along injective
  group homomorphisms.
- `Group.nPrimeGraph_adj_of_commute`, `Group.nPrimeGraph_adj_of_primeGraph_adj`,
  `Group.primeGraph_toDigraph_le_nPrimeGraph`: commuting elements of distinct prime orders and
  undirected edges of the Gruenberg–Kegel prime graph `Monoid.primeGraph X` induce directed arcs
  in $\Gamma_{\mathrm{N}}(X)$.
- `Group.primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd`,
  `Group.primeGraph_adj_of_nPrimeGraph_adj_two`: partial converse showing that an arc $q \to p$
  with $q \nmid p - 1$ (in particular $p = 2$) forces an undirected edge in `Monoid.primeGraph X`.
- `Group.nPrimeGraph_eq_loopless_top_of_isNilpotent`: in any nilpotent group $X$,
  $\Gamma_{\mathrm{N}}(X)$ is the complete loopless digraph.
- `MulEquiv.nPrimeGraphIso`, `MulEquiv.nPrimeGraphIso_def`, `MulEquiv.nPrimeGraphIso_apply`,
  `MulEquiv.nPrimeGraphIso_symm_apply`, `MulEquiv.nPrimeGraphIso_symm`,
  `MulEquiv.nPrimeGraphIso_refl`, `MulEquiv.nPrimeGraphIso_trans`: canonical digraph isomorphism
  induced by a group isomorphism $G \simeq_* H$.
- `Group.nPrimeGraph_perm_fin_three_adj_two_three`,
  `Group.not_nPrimeGraph_perm_fin_three_adj_three_two`,
  `Group.not_isSymmetric_nPrimeGraph_perm_fin_three`,
  `Group.primeGraph_toDigraph_lt_nPrimeGraph_perm_fin_three`,
  `Group.nPrimeGraph_multiplicative_zmod_six_adj_two_three`,
  `Group.nPrimeGraph_multiplicative_zmod_six_adj_three_two`: separation witnesses on
  $\mathrm{Sym}(3)$ (single arc $2 \to 3$ without $3 \to 2$, strictly finer than
  `Monoid.primeGraph`) and $\mathbb{Z}/6\mathbb{Z}$ (bidirected $2 \leftrightarrow 3$).

## References

* Brecht F. Verbeken, *The N-Prime Graph Question is equivalent to the Prime Graph Question*,
  arXiv:2607.29105 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Definition and basic properties of the $N$-prime graph -/

namespace Group

section Defs

variable {X : Type*} [Group X]

variable (X) in
/-- The *$N$-prime graph* $\Gamma_{\mathrm{N}}(X)$ of a group $X$ is the directed graph on
`Monoid.primeSpectrum X` with a directed arc $q \to p$ whenever
$(q : \mathbb{N}) \neq (p : \mathbb{N})$ and there exist a subgroup $P \le X$ of cardinality $p$
and an element $y \in N_X(P)$ of order $q$. -/
def nPrimeGraph : Digraph (Monoid.primeSpectrum X) where
  Adj q p :=
    (q : ℕ) ≠ (p : ℕ) ∧
      ∃ P : Subgroup X, Nat.card P = (p : ℕ) ∧
        ∃ y ∈ Subgroup.normalizer (P : Set X), orderOf y = (q : ℕ)

variable (X) in
/-- Definitional expansion of `Group.nPrimeGraph`. -/
theorem nPrimeGraph_def :
    nPrimeGraph X =
      { Adj := fun q p : Monoid.primeSpectrum X ↦
          (q : ℕ) ≠ (p : ℕ) ∧
            ∃ P : Subgroup X, Nat.card P = (p : ℕ) ∧
              ∃ y ∈ Subgroup.normalizer (P : Set X), orderOf y = (q : ℕ) } := by
  rfl

/-- Adjacency in `Group.nPrimeGraph`: an arc $q \to p$ holds if and only if $q \neq p$ and some
element of order $q$ normalizes a subgroup of order $p$. -/
theorem nPrimeGraph_adj_iff {q p : Monoid.primeSpectrum X} :
    (nPrimeGraph X).Adj q p ↔
      (q : ℕ) ≠ (p : ℕ) ∧
        ∃ P : Subgroup X, Nat.card P = (p : ℕ) ∧
          ∃ y ∈ Subgroup.normalizer (P : Set X), orderOf y = (q : ℕ) :=
  Iff.rfl

end Defs

section Basic

variable {X : Type*} [Group X]

variable (X) in
/-- The $N$-prime graph $\Gamma_{\mathrm{N}}(X)$ of any group $X$ is loopless. -/
theorem nPrimeGraph_isLoopless : (nPrimeGraph X).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro p hp
  exact (nPrimeGraph_adj_iff.mp hp).1 rfl

/-- Cyclic normalizer criterion for adjacency in `Group.nPrimeGraph`: if $q \neq p$,
$\mathrm{orderOf}(u) = p$, $\mathrm{orderOf}(v) = q$, and $v \in N_X(\langle u \rangle)$, then
$q \to p$ in $\Gamma_{\mathrm{N}}(X)$. -/
theorem nPrimeGraph_adj_of_zpowers {q p : Monoid.primeSpectrum X}
    (hne : (q : ℕ) ≠ (p : ℕ)) {u v : X} (hu : orderOf u = (p : ℕ)) (hv : orderOf v = (q : ℕ))
    (hnorm : v ∈ Subgroup.normalizer (Subgroup.zpowers u : Set X)) :
    (nPrimeGraph X).Adj q p :=
  nPrimeGraph_adj_iff.mpr
    ⟨hne, Subgroup.zpowers u, (Nat.card_zpowers u).trans hu, v, hnorm, hv⟩

private lemma exists_zpowers_eq_of_prime_card {P : Subgroup X} {p : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p) :
    ∃ u : X, orderOf u = p ∧ Subgroup.zpowers u = P := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : Nat.card P ≠ 0 := hP ▸ hp.ne_zero
  have : Finite P := Nat.finite_of_card_ne_zero hpos
  have hlt : 1 < Nat.card P := hP ▸ hp.one_lt
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hlt
  obtain ⟨u₀, hu₀⟩ := exists_ne (1 : P)
  have htop : Subgroup.zpowers u₀ = ⊤ := zpowers_eq_top_of_prime_card hP hu₀
  have hu₀_ord : orderOf u₀ = p := (orderOf_eq_card_of_zpowers_eq_top htop).trans hP
  refine ⟨(u₀ : X), (Subgroup.orderOf_coe u₀).trans hu₀_ord, ?_⟩
  ext x
  constructor
  · intro hx
    exact Subgroup.zpowers_le.mpr u₀.property hx
  · intro hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (htop.symm ▸ Subgroup.mem_top (⟨x, hx⟩ : P))
    exact ⟨k, congrArg Subtype.val hk⟩

/-- Converse cyclic normalizer characterization: any arc $q \to p$ in $\Gamma_{\mathrm{N}}(X)$
is witnessed by elements $u, v \in X$ of orders $p$ and $q$ with $v \in N_X(\langle u \rangle)$,
since every subgroup of prime order $p$ is cyclic. -/
theorem exists_zpowers_of_nPrimeGraph_adj {q p : Monoid.primeSpectrum X}
    (hadj : (nPrimeGraph X).Adj q p) :
    ∃ u v : X, orderOf u = (p : ℕ) ∧ orderOf v = (q : ℕ) ∧
      v ∈ Subgroup.normalizer (Subgroup.zpowers u : Set X) := by
  rcases nPrimeGraph_adj_iff.mp hadj with ⟨_, P, hP, v, hv_norm, hv_ord⟩
  obtain ⟨u, hu_ord, hu_eq⟩ := exists_zpowers_eq_of_prime_card p.property.2 hP
  exact ⟨u, v, hu_ord, hv_ord, hu_eq ▸ hv_norm⟩

/-- Injective group homomorphisms preserve adjacency in `Group.nPrimeGraph`. -/
theorem nPrimeGraph_adj_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) {q p : Monoid.primeSpectrum G}
    (hadj : (nPrimeGraph G).Adj q p) :
    (nPrimeGraph H).Adj
      ⟨q.val, Monoid.primeSpectrum_subset_of_injective f hf q.property⟩
      ⟨p.val, Monoid.primeSpectrum_subset_of_injective f hf p.property⟩ := by
  rcases nPrimeGraph_adj_iff.mp hadj with ⟨hne, P, hP, y, hy_norm, hy_ord⟩
  refine nPrimeGraph_adj_iff.mpr ⟨hne, P.map f, ?_, f y, ?_, ?_⟩
  · exact (Nat.card_congr (P.equivMapOfInjective f hf).toEquiv).symm.trans hP
  · rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨y * x * y⁻¹, (Subgroup.mem_normalizer_iff.mp hy_norm x).mp hx, ?_⟩
      simp [map_mul, map_inv]
    · rintro ⟨z, hz, hhz⟩
      have hh : h = f (y⁻¹ * z * y) := by
        have hconj : h = (f y)⁻¹ * (f y * h * (f y)⁻¹) * f y := by group
        rw [hconj, ← hhz]
        simp [map_mul, map_inv]
      rw [hh]
      exact ⟨y⁻¹ * z * y, (Subgroup.mem_normalizer_iff''.mp hy_norm z).mp hz, rfl⟩
  · exact (orderOf_injective f hf y).trans hy_ord

end Basic

/-! ### 2. Comparison with the Gruenberg–Kegel prime graph and nilpotent groups -/

section PrimeGraphComparison

variable {X : Type*} [Group X]

/-- Commuting elements of distinct prime orders $p$ and $q$ yield an arc $q \to p$ in
`Group.nPrimeGraph`. -/
theorem nPrimeGraph_adj_of_commute {q p : Monoid.primeSpectrum X}
    (hne : (q : ℕ) ≠ (p : ℕ)) {u v : X} (hu : orderOf u = (p : ℕ)) (hv : orderOf v = (q : ℕ))
    (hcomm : Commute u v) : (nPrimeGraph X).Adj q p := by
  refine nPrimeGraph_adj_of_zpowers hne hu hv ?_
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨k, rfl⟩
    have hc : v * u ^ k = u ^ k * v := (hcomm.symm.zpow_right k).eq
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩
    have hinv : v⁻¹ * u ^ k = u ^ k * v⁻¹ := (hcomm.symm.inv_left.zpow_right k).eq
    have hh : h = v⁻¹ * (v * h * v⁻¹) * v := by group
    rw [hh, ← hk, hinv, mul_assoc, inv_mul_cancel, mul_one]
    exact ⟨k, rfl⟩

/-- Every undirected edge in the Gruenberg–Kegel prime graph `Monoid.primeGraph X` induces a
directed arc in `Group.nPrimeGraph X`. -/
theorem nPrimeGraph_adj_of_primeGraph_adj {q p : Monoid.primeSpectrum X}
    (hadj : (Monoid.primeGraph X).Adj q p) : (nPrimeGraph X).Adj q p := by
  rcases Monoid.primeGraph_adj_iff.mp hadj with ⟨hne, g, _, hg_ord⟩
  have hq_pos : 0 < (q : ℕ) := q.property.2.pos
  have hp_pos : 0 < (p : ℕ) := p.property.2.pos
  have hu : orderOf (g ^ (q : ℕ)) = (p : ℕ) := by
    rw [orderOf_pow' g q.property.2.ne_zero, hg_ord, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hq_pos]
  have hv : orderOf (g ^ (p : ℕ)) = (q : ℕ) := by
    rw [orderOf_pow' g p.property.2.ne_zero, hg_ord, Nat.gcd_eq_right (dvd_mul_left _ _),
      Nat.mul_div_cancel _ hp_pos]
  exact nPrimeGraph_adj_of_commute hne hu hv (Commute.pow_pow_self g (q : ℕ) (p : ℕ))

variable (X) in
/-- The bidirected Gruenberg–Kegel prime graph embeds as a spanning subdigraph of
`Group.nPrimeGraph X`. -/
theorem primeGraph_toDigraph_le_nPrimeGraph :
    (Monoid.primeGraph X).toDigraph ≤ nPrimeGraph X :=
  fun _ _ hadj ↦ nPrimeGraph_adj_of_primeGraph_adj hadj

/-- Partial converse between `Group.nPrimeGraph` and `Monoid.primeGraph`: if $q \to p$ in
$\Gamma_{\mathrm{N}}(X)$ and $q \nmid p - 1$, then $q$ and $p$ are adjacent in `Monoid.primeGraph X`
(since the automorphism group of a subgroup of order $p$ has order $p - 1$, forcing $y$ to
centralize the subgroup). -/
theorem primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd {q p : Monoid.primeSpectrum X}
    (hadj : (nPrimeGraph X).Adj q p) (hndvd : ¬ ((q : ℕ) ∣ (p : ℕ) - 1)) :
    (Monoid.primeGraph X).Adj q p := by
  rcases nPrimeGraph_adj_iff.mp hadj with ⟨hne, P, hP, y, hy_norm, hy_ord⟩
  have : Fact (p : ℕ).Prime := ⟨p.property.2⟩
  have : NeZero (p : ℕ) := ⟨p.property.2.ne_zero⟩
  have : Finite P := Nat.finite_of_card_ne_zero (hP ▸ p.property.2.ne_zero)
  have : IsCyclic P := isCyclic_of_prime_card hP
  let φ : MulAut P ≃* (ZMod (Nat.card P))ˣ := IsCyclic.mulAutMulEquiv P
  have : Finite (MulAut P) := Finite.of_equiv (ZMod (Nat.card P))ˣ φ.symm.toEquiv
  have : Fintype (MulAut P) := Fintype.ofFinite (MulAut P)
  have hcard_aut : Nat.card (MulAut P) = (p : ℕ) - 1 := by
    rw [Nat.card_congr φ.toEquiv, hP, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime p.property.2]
  let σ : MulAut P := P.normalizerMonoidHom ⟨y, hy_norm⟩
  have hσ_q : σ ^ (q : ℕ) = 1 := by
    rw [← map_pow]
    have hyq : (⟨y, hy_norm⟩ : Subgroup.normalizer (P : Set X)) ^ (q : ℕ) = 1 := by
      ext
      simp [← hy_ord, pow_orderOf_eq_one]
    rw [hyq, map_one]
  have hσ_p : σ ^ ((p : ℕ) - 1) = 1 := by
    rw [← hcard_aut, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hcop : Nat.Coprime (q : ℕ) ((p : ℕ) - 1) := q.property.2.coprime_iff_not_dvd.mpr hndvd
  have hord_σ : orderOf σ = 1 := by
    have hdvd : orderOf σ ∣ Nat.gcd (q : ℕ) ((p : ℕ) - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hσ_q) (orderOf_dvd_of_pow_eq_one hσ_p)
    rwa [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  have hσ_one : σ = 1 := orderOf_eq_one_iff.mp hord_σ
  have hy_ker : (⟨y, hy_norm⟩ : Subgroup.normalizer (P : Set X)) ∈ P.normalizerMonoidHom.ker :=
    hσ_one
  rw [Subgroup.normalizerMonoidHom_ker] at hy_ker
  obtain ⟨u, hu_ord, hu_eq⟩ := exists_zpowers_eq_of_prime_card p.property.2 hP
  have hu_mem : u ∈ P := hu_eq ▸ Subgroup.mem_zpowers u
  have hcomm : Commute y u := (Subgroup.mem_centralizer_iff.mp hy_ker u hu_mem).symm
  have hcop_yu : (orderOf y).Coprime (orderOf u) := by
    rw [hy_ord, hu_ord]
    exact (Nat.coprime_primes q.property.2 p.property.2).mpr hne
  have hord_mul : orderOf (y * u) = (q : ℕ) * (p : ℕ) := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_yu, hy_ord, hu_ord]
  have hpos_mul : 0 < (q : ℕ) * (p : ℕ) := mul_pos q.property.2.pos p.property.2.pos
  exact Monoid.primeGraph_adj_iff.mpr
    ⟨hne, y * u, orderOf_pos_iff.mp (hord_mul.symm ▸ hpos_mul), hord_mul⟩

/-- Any incoming arc $q \to 2$ in `Group.nPrimeGraph X` forces an undirected edge between $q$ and
$2$ in `Monoid.primeGraph X`. -/
theorem primeGraph_adj_of_nPrimeGraph_adj_two {q p : Monoid.primeSpectrum X}
    (hadj : (nPrimeGraph X).Adj q p) (hp : (p : ℕ) = 2) :
    (Monoid.primeGraph X).Adj q p := by
  refine primeGraph_adj_of_nPrimeGraph_adj_of_not_dvd hadj ?_
  rw [hp]
  exact q.property.2.not_dvd_one

variable (X) in
/-- For any nilpotent group $X$ (not assumed finite), the $N$-prime graph $\Gamma_{\mathrm{N}}(X)$
is the complete loopless digraph. -/
theorem nPrimeGraph_eq_loopless_top_of_isNilpotent [Group.IsNilpotent X] :
    nPrimeGraph X = (⊤ : SimpleGraph (Monoid.primeSpectrum X)).toDigraph := by
  ext q p
  rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
  refine ⟨fun hadj ↦ (nPrimeGraph_isLoopless X).ne_of_adj hadj, fun hne ↦ ?_⟩
  apply nPrimeGraph_adj_of_primeGraph_adj
  rw [primeGraph_eq_top_of_isNilpotent X, SimpleGraph.top_adj]
  exact hne

end PrimeGraphComparison

end Group

/-! ### 3. Functoriality under group isomorphisms -/

namespace MulEquiv

section NPrimeGraphIso

variable {G G₁ G₂ G₃ : Type*} [Group G] [Group G₁] [Group G₂] [Group G₃]

/-- A group isomorphism $e : G_1 \simeq_* G_2$ induces a canonical digraph isomorphism
`e.nPrimeGraphIso : (Group.nPrimeGraph G₁).Iso (Group.nPrimeGraph G₂)` between their
$N$-prime graphs. -/
def nPrimeGraphIso (e : G₁ ≃* G₂) :
    (Group.nPrimeGraph G₁).Iso (Group.nPrimeGraph G₂) where
  toFun u := ⟨u.val, e.primeSpectrum_eq ▸ u.property⟩
  invFun v := ⟨v.val, e.primeSpectrum_eq.symm ▸ v.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro q p
    constructor
    · intro h
      exact Group.nPrimeGraph_adj_of_injective e.symm.toMonoidHom e.symm.injective h
    · intro h
      exact Group.nPrimeGraph_adj_of_injective e.toMonoidHom e.injective h

/-- Definitional expansion of `MulEquiv.nPrimeGraphIso`. -/
theorem nPrimeGraphIso_def (e : G₁ ≃* G₂) :
    e.nPrimeGraphIso =
      { toFun := fun u ↦ ⟨u.val, e.primeSpectrum_eq ▸ u.property⟩
        invFun := fun v ↦ ⟨v.val, e.primeSpectrum_eq.symm ▸ v.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := @fun _ _ ↦
          ⟨fun h ↦ Group.nPrimeGraph_adj_of_injective e.symm.toMonoidHom e.symm.injective h,
            fun h ↦ Group.nPrimeGraph_adj_of_injective e.toMonoidHom e.injective h⟩ } := by
  rfl

/-- Forward evaluation of `MulEquiv.nPrimeGraphIso` preserves the underlying prime number. -/
@[simp, grind =]
theorem nPrimeGraphIso_apply (e : G₁ ≃* G₂) (u : Monoid.primeSpectrum G₁) :
    ((e.nPrimeGraphIso u : Monoid.primeSpectrum G₂) : ℕ) = u := by
  rfl

/-- Inverse evaluation of `MulEquiv.nPrimeGraphIso` preserves the underlying prime number. -/
theorem nPrimeGraphIso_symm_apply (e : G₁ ≃* G₂) (v : Monoid.primeSpectrum G₂) :
    ((e.nPrimeGraphIso.symm v : Monoid.primeSpectrum G₁) : ℕ) = v := by
  rfl

/-- The inverse of `e.nPrimeGraphIso` is the $N$-prime graph isomorphism induced by `e.symm`. -/
@[simp]
theorem nPrimeGraphIso_symm (e : G₁ ≃* G₂) :
    e.nPrimeGraphIso.symm = e.symm.nPrimeGraphIso := by
  ext v
  rfl

variable (G) in
/-- The identity group isomorphism induces the identity isomorphism on `Group.nPrimeGraph G`. -/
@[simp]
theorem nPrimeGraphIso_refl :
    (MulEquiv.refl G).nPrimeGraphIso = RelIso.refl _ := by
  ext u
  rfl

/-- `MulEquiv.nPrimeGraphIso` respects composition of group isomorphisms. -/
theorem nPrimeGraphIso_trans (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) :
    (e₁.trans e₂).nPrimeGraphIso = e₁.nPrimeGraphIso.trans e₂.nPrimeGraphIso := by
  ext u
  rfl

end NPrimeGraphIso

end MulEquiv

/-! ### 4. Separation witnesses on $\mathrm{Sym}(3)$ and $\mathbb{Z}/6\mathbb{Z}$ -/

namespace Group

section Witnesses

/-- In the symmetric group $\mathrm{Sym}(3)$, there is a directed arc $2 \to 3$ in
$\Gamma_{\mathrm{N}}(\mathrm{Sym}(3))$, witnessed by a transposition normalizing the subgroup of
order $3$. -/
theorem nPrimeGraph_perm_fin_three_adj_two_three :
    (nPrimeGraph (Equiv.Perm (Fin 3))).Adj
      ⟨2, by rw [primeSpectrum_perm_fin_three]; simp⟩
      ⟨3, by rw [primeSpectrum_perm_fin_three]; simp⟩ := by
  let u : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let v : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hu_ord : orderOf u = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hv_ord : orderOf v = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hvu : v * u * v⁻¹ = u⁻¹ := by decide
  have hvu' : v⁻¹ * u * v = u⁻¹ := by decide
  refine nPrimeGraph_adj_of_zpowers (by decide) hu_ord hv_ord ?_
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨k, rfl⟩
    change v * u ^ k * v⁻¹ ∈ Subgroup.zpowers u
    rw [← conj_zpow, hvu]
    exact ⟨-k, by simp [zpow_neg]⟩
  · rintro ⟨k, hk⟩
    change u ^ k = v * h * v⁻¹ at hk
    have hh : h = v⁻¹ * (v * h * v⁻¹) * v := by group
    have hconj' : v⁻¹ * u ^ k * v = (v⁻¹ * u * v) ^ k := by
      simpa using (conj_zpow (a := v⁻¹) (b := u) (i := k)).symm
    rw [hh, ← hk, hconj', hvu']
    exact ⟨-k, by simp [zpow_neg]⟩

/-- In the symmetric group $\mathrm{Sym}(3)$, there is no directed arc $3 \to 2$ in
$\Gamma_{\mathrm{N}}(\mathrm{Sym}(3))$. -/
theorem not_nPrimeGraph_perm_fin_three_adj_three_two :
    ¬ (nPrimeGraph (Equiv.Perm (Fin 3))).Adj
        ⟨3, by rw [primeSpectrum_perm_fin_three]; simp⟩
        ⟨2, by rw [primeSpectrum_perm_fin_three]; simp⟩ := by
  intro hadj
  have hpg := primeGraph_adj_of_nPrimeGraph_adj_two hadj rfl
  rw [primeGraph_perm_fin_three_eq_bot] at hpg
  exact hpg

/-- The $N$-prime graph of $\mathrm{Sym}(3)$ is not symmetric (it contains $2 \to 3$ without
$3 \to 2$). -/
theorem not_isSymmetric_nPrimeGraph_perm_fin_three :
    ¬ (nPrimeGraph (Equiv.Perm (Fin 3))).IsSymmetric := by
  intro hsymm
  exact not_nPrimeGraph_perm_fin_three_adj_three_two
    (hsymm nPrimeGraph_perm_fin_three_adj_two_three)

/-- For $\mathrm{Sym}(3)$, $\Gamma_{\mathrm{N}}(\mathrm{Sym}(3))$ is strictly finer than the
bidirected Gruenberg–Kegel prime graph $\Gamma(\mathrm{Sym}(3))$. -/
theorem primeGraph_toDigraph_lt_nPrimeGraph_perm_fin_three :
    (Monoid.primeGraph (Equiv.Perm (Fin 3))).toDigraph < nPrimeGraph (Equiv.Perm (Fin 3)) := by
  refine lt_of_le_of_ne (primeGraph_toDigraph_le_nPrimeGraph (Equiv.Perm (Fin 3))) ?_
  intro heq
  have hadj :
      (Monoid.primeGraph (Equiv.Perm (Fin 3))).toDigraph.Adj
        ⟨2, by rw [primeSpectrum_perm_fin_three]; simp⟩
        ⟨3, by rw [primeSpectrum_perm_fin_three]; simp⟩ := by
    rw [heq]
    exact nPrimeGraph_perm_fin_three_adj_two_three
  rw [SimpleGraph.toDigraph_adj, primeGraph_perm_fin_three_eq_bot] at hadj
  exact hadj

/-- In the cyclic group $\mathbb{Z}/6\mathbb{Z}$, the arc $2 \to 3$ holds in
$\Gamma_{\mathrm{N}}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem nPrimeGraph_multiplicative_zmod_six_adj_two_three :
    (nPrimeGraph (Multiplicative (ZMod 6))).Adj
      ⟨2, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩
      ⟨3, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩ := by
  apply nPrimeGraph_adj_of_primeGraph_adj
  rw [primeGraph_multiplicative_zmod_six_eq_top, SimpleGraph.top_adj]
  simp

/-- In the cyclic group $\mathbb{Z}/6\mathbb{Z}$, the reverse arc $3 \to 2$ also holds in
$\Gamma_{\mathrm{N}}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem nPrimeGraph_multiplicative_zmod_six_adj_three_two :
    (nPrimeGraph (Multiplicative (ZMod 6))).Adj
      ⟨3, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩
      ⟨2, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩ := by
  apply nPrimeGraph_adj_of_primeGraph_adj
  rw [primeGraph_multiplicative_zmod_six_eq_top, SimpleGraph.top_adj]
  simp

end Witnesses

end Group
