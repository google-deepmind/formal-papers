module

public import PaperLib.GroupTheory.Order.Spectrum
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import Mathlib.GroupTheory.Order.Min

/-!
# Minimum and Maximum Element Orders, Nilpotent Exponent Attainment, and Landau's Function

Building on extended element orders `extOrderOf`
(`PaperLib.GroupTheory.Torsion.PrimaryDecomposition`), the minimum nontrivial element order
`Monoid.minOrder` (`Mathlib.GroupTheory.Order.Min`), and element-order spectra
`Monoid.orderSpectrum` and `Monoid.primeSpectrum` (`PaperLib.GroupTheory.Order.Spectrum`), this
module develops the structure of minimum and maximum element orders across finite and infinite
monoids and groups, proves exact exponent attainment for arbitrary nilpotent groups of bounded
positive exponent, and establishes Landau's partition-LCM characterization and arithmetic bounds for
the maximum permutation order on $\mathrm{Sym}(n)$.

## Main declarations

- `Monoid.maxOrder` (`AddMonoid.maxOrder`): the maximum extended element order
  $\mathfrak{M}(M) = \sup_{x \in M} \widehat{\mathrm{ord}}(x) \in \mathbb{N}_\infty$.
- `Equiv.Perm.landau`: Landau's function
  $g(n) = \max_{\sigma \in S_n} \mathrm{ord}(\sigma) \in \mathbb{N}$.
- `Monoid.minOrder_eq_iInf_extOrderOf`, `Monoid.minOrder_eq_sInf_primeSpectrum`,
  `Group.minOrder_eq_top_iff_isMulTorsionFree`, `Group.minOrder_eq_minFac_natCard`,
  `Monoid.minOrder_prod`: extended-order infimum and prime-spectrum formulas, group torsion-freeness
  equivalence, Cauchy least-prime-factor specialization, and direct-product formula for
  `Monoid.minOrder`.
- `Monoid.maxOrder_lt_top_iff_exponentExists`, `Monoid.exists_orderOf_eq_maxOrder`,
  `Monoid.maxOrder_eq_exponent_iff`: bounded-exponent dichotomy and attainment for
  `Monoid.maxOrder`.
- `Group.exists_orderOf_eq_exponent_of_isNilpotent`, `Group.maxOrder_eq_exponent_of_isNilpotent`:
  every nilpotent group of bounded positive exponent (and in particular every finite nilpotent
  group) realizes an element of order equal to its exponent.
- `Group.isCyclic_iff_maxOrder_eq_natCard`, `maxOrder_multiplicative_int`,
  `maxOrder_lt_exponent_perm_fin_three`: finite cyclicity criterion and separation witnesses on
  $\mathbb{Z}$ and $\mathrm{Sym}(3)$.
- `Equiv.Perm.mem_orderSpectrum_fin_iff`, `Equiv.Perm.isGreatest_landau`, `Equiv.Perm.landau_mono`,
  `Equiv.Perm.lcm_landau_le_landau_add`: Landau's partition-LCM characterization of $\omega(S_n)$
  and $g(n)$, monotonicity, super-LCM inequality, and initial values $g(0), \dots, g(5)$.

## References

* Xuanlong Ma, Samir Zahirović, Yubo Lv, Yanhong She, *Forbidden subgraphs in enhanced power
  graphs of finite groups*, arXiv:2104.04754 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Extended element orders, maximum element order, and Landau's function -/

section ExtendedOrderBasic

variable {M : Type*} [Monoid M]

/-- Every element $x$ of a monoid $M$ has extended order at least $1$ in $\mathbb{N}_\infty$. -/
@[to_additive /-- Every element $x$ of an additive monoid $M$ has extended additive order at
least $1$ in $\mathbb{N}_\infty$. -/]
theorem one_le_extOrderOf (x : M) : 1 ≤ extOrderOf x :=
  Order.one_le_iff_pos.mpr (bot_lt_iff_ne_bot.mpr (extOrderOf_ne_zero x))

/-- An element $x \in M$ has extended order $1$ if and only if $x = 1$. -/
@[to_additive (attr := simp, grind =)
  /-- An element $x \in M$ has extended additive order $1$ if and only if $x = 0$. -/]
theorem extOrderOf_eq_one_iff {x : M} : extOrderOf x = 1 ↔ x = 1 := by
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, extOrderOf_eq_coe_iff Nat.one_pos, orderOf_eq_one_iff]

end ExtendedOrderBasic

namespace Monoid

section MaxOrderDefs

variable {M M₁ M₂ : Type*} [Monoid M] [Monoid M₁] [Monoid M₂]

variable (M) in
/-- The *maximum element order* $\mathfrak{M}(M) \in \mathbb{N}_\infty$ of a monoid $M$ is the
supremum of `extOrderOf x` over all $x \in M$. -/
@[to_additive /-- The *maximum additive element order* $\mathfrak{M}(M) \in \mathbb{N}_\infty$ of
an additive monoid $M$ is the supremum of `extAddOrderOf x` over all $x \in M$. -/]
noncomputable def maxOrder : ℕ∞ :=
  ⨆ x : M, extOrderOf x

variable (M) in
/-- Definitional expansion of `Monoid.maxOrder`. -/
@[to_additive /-- Definitional expansion of `AddMonoid.maxOrder`. -/]
theorem maxOrder_def : maxOrder M = ⨆ x : M, extOrderOf x :=
  rfl

/-- Upper-bound universal property of `Monoid.maxOrder`. -/
@[to_additive (attr := simp, grind =)
  /-- Upper-bound universal property of `AddMonoid.maxOrder`. -/]
theorem maxOrder_le_iff {n : ℕ∞} : maxOrder M ≤ n ↔ ∀ x : M, extOrderOf x ≤ n :=
  iSup_le_iff

/-- Every element's extended order is bounded above by `Monoid.maxOrder M`. -/
@[to_additive /-- Every element's extended additive order is bounded above by
`AddMonoid.maxOrder M`. -/]
theorem extOrderOf_le_maxOrder (x : M) : extOrderOf x ≤ maxOrder M :=
  le_iSup extOrderOf x

variable (M) in
/-- In every monoid $M$, `1 ≤ Monoid.maxOrder M`. -/
@[to_additive /-- In every additive monoid $M$, `1 ≤ AddMonoid.maxOrder M`. -/]
theorem one_le_maxOrder : 1 ≤ maxOrder M := by
  simpa only [extOrderOf_one] using extOrderOf_le_maxOrder (1 : M)

variable (M) in
/-- The maximum element order of a subsingleton monoid is $1$. -/
@[to_additive (attr := simp, grind =)
  /-- The maximum element order of a subsingleton additive monoid is $1$. -/]
theorem maxOrder_of_subsingleton [Subsingleton M] : maxOrder M = 1 := by
  refine le_antisymm ?_ (one_le_maxOrder M)
  rw [maxOrder_le_iff]
  intro x
  rw [Subsingleton.elim x 1, extOrderOf_one]

/-- Injective monoid homomorphisms are monotone on `Monoid.maxOrder`. -/
@[to_additive /-- Injective additive monoid homomorphisms are monotone on `AddMonoid.maxOrder`. -/]
theorem maxOrder_le_of_injective (f : M₁ →* M₂) (hf : Function.Injective f) :
    maxOrder M₁ ≤ maxOrder M₂ := by
  rw [maxOrder_le_iff]
  intro x
  rw [← f.extOrderOf_apply_of_injective hf x]
  exact extOrderOf_le_maxOrder (f x)

end MaxOrderDefs

end Monoid

namespace MulEquiv

/-- Monoid isomorphisms preserve `Monoid.maxOrder`. -/
@[to_additive /-- Additive monoid isomorphisms preserve `AddMonoid.maxOrder`. -/]
theorem maxOrder_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) :
    Monoid.maxOrder M₁ = Monoid.maxOrder M₂ :=
  le_antisymm
    (Monoid.maxOrder_le_of_injective e.toMonoidHom e.injective)
    (Monoid.maxOrder_le_of_injective e.symm.toMonoidHom e.symm.injective)

end MulEquiv

namespace Equiv.Perm

/-- *Landau's function* $g(n)$ is the maximum element order `orderOf σ` as $\sigma$ ranges over
the symmetric group `Equiv.Perm (Fin n)`. -/
noncomputable def landau (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup orderOf

/-- Definitional expansion of `Equiv.Perm.landau`. -/
theorem landau_def (n : ℕ) :
    landau n = (Finset.univ : Finset (Equiv.Perm (Fin n))).sup orderOf :=
  rfl

/-- Upper-bound characterization of `Equiv.Perm.landau n`. -/
@[simp, grind =]
theorem landau_le_iff {n m : ℕ} :
    landau n ≤ m ↔ ∀ σ : Equiv.Perm (Fin n), orderOf σ ≤ m :=
  Finset.sup_le_iff.trans ⟨fun h σ ↦ h σ (Finset.mem_univ σ), fun h σ _ ↦ h σ⟩

end Equiv.Perm

/-! ### 2. Structure of minimum element orders -/

namespace Monoid

section MinOrderStructure

variable {M M₁ M₂ : Type*} [Monoid M] [Monoid M₁] [Monoid M₂]

variable (M) in
/-- `Monoid.minOrder M` coincides with the infimum of `extOrderOf x` over all non-identity elements
$x \neq 1$ of $M$. -/
@[to_additive /-- `AddMonoid.minOrder M` coincides with the infimum of `extAddOrderOf x` over all
nonzero elements $x \neq 0$ of $M$. -/]
theorem minOrder_eq_iInf_extOrderOf :
    minOrder M = ⨅ (x : M) (_ : x ≠ 1), extOrderOf x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x hx ↦ ?_
    by_cases hfin : IsOfFinOrder x
    · rw [extOrderOf_of_isOfFinOrder hfin]
      exact minOrder_le_orderOf hx hfin
    · rw [extOrderOf_eq_top_iff.mpr hfin]
      exact le_top
  · rw [le_minOrder]
    intro x hx hfin
    rw [← extOrderOf_of_isOfFinOrder hfin]
    exact iInf₂_le x hx

variable (M) in
/-- Every monoid $M$ satisfies `2 ≤ Monoid.minOrder M`. -/
@[to_additive /-- Every additive monoid $M$ satisfies `2 ≤ AddMonoid.minOrder M`. -/]
theorem two_le_minOrder : 2 ≤ minOrder M := by
  rw [le_minOrder]
  intro x hx hfin
  have hpos : 0 < orderOf x := hfin.orderOf_pos
  have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have h2 : 2 ≤ orderOf x := by omega
  exact_mod_cast h2

/-- The minimum nontrivial element order `Monoid.minOrder M` equals `⊤` if and only if every
finite-order element of $M$ equals $1$. -/
@[to_additive /-- The minimum nontrivial additive element order `AddMonoid.minOrder M` equals `⊤`
if and only if every finite-order element of $M$ equals $0$. -/]
theorem minOrder_eq_top_iff_forall_isOfFinOrder :
    minOrder M = ⊤ ↔ ∀ x : M, IsOfFinOrder x → x = 1 := by
  rw [← top_le_iff, le_minOrder]
  constructor
  · intro h x hfin
    by_contra hx
    exact ENat.natCast_ne_top (orderOf x) (top_le_iff.mp (h hx hfin))
  · intro h x hx hfin
    exact (hx (h x hfin)).elim

variable (M) in
/-- Unconditionally for any monoid $M$, `Monoid.minOrder M` equals the infimum in
$\mathbb{N}_\infty$ of its prime spectrum `Monoid.primeSpectrum M`. -/
theorem minOrder_eq_sInf_primeSpectrum :
    minOrder M = sInf ((↑) '' primeSpectrum M) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨p, ⟨⟨x, hx_fin, hx_ord⟩, hp⟩, rfl⟩
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hx_ord
      exact Nat.not_prime_one (hx_ord ▸ hp)
    simpa only [hx_ord] using minOrder_le_orderOf hx1 hx_fin
  · rw [le_minOrder]
    intro x hx hfin
    have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
    have hpos : 0 < orderOf x := hfin.orderOf_pos
    let p := (orderOf x).minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hdvd : p ∣ orderOf x := Nat.minFac_dvd (orderOf x)
    have hp_mem : p ∈ primeSpectrum M :=
      ⟨mem_orderSpectrum_of_dvd (orderOf_mem_orderSpectrum hfin) hdvd, hp⟩
    have hle : (p : ℕ∞) ≤ (orderOf x : ℕ∞) := Nat.cast_le.mpr (Nat.minFac_le hpos)
    exact (sInf_le (Set.mem_image_of_mem _ hp_mem)).trans hle

/-- Whenever `Monoid.minOrder M < ⊤`, there exist a prime $p \in \pi(M)$ and an element $x \in M$
of order $p$ attaining `Monoid.minOrder M = p`. -/
theorem exists_prime_orderOf_eq_minOrder (h : minOrder M < ⊤) :
    ∃ p ∈ primeSpectrum M, ∃ x : M, orderOf x = p ∧ minOrder M = p := by
  have hne : (primeSpectrum M).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro hemp
    have htop : minOrder M = ⊤ :=
      minOrder_eq_top_iff_forall_isOfFinOrder.mpr (primeSpectrum_eq_empty_iff.mp hemp)
    exact h.ne htop
  let p := sInf (primeSpectrum M)
  have hp_mem : p ∈ primeSpectrum M := Nat.sInf_mem hne
  have hmin : minOrder M = (p : ℕ∞) := by
    rw [minOrder_eq_sInf_primeSpectrum, ENat.natCast_sInf hne, sInf_image]
  rcases hp_mem.1 with ⟨x, _, hx_ord⟩
  exact ⟨p, hp_mem, x, hx_ord, hmin⟩

/-- Injective monoid homomorphisms reverse inequality on `Monoid.minOrder`. -/
@[to_additive /-- Injective additive monoid homomorphisms reverse inequality on
`AddMonoid.minOrder`. -/]
theorem minOrder_le_of_injective (f : M₁ →* M₂) (hf : Function.Injective f) :
    minOrder M₂ ≤ minOrder M₁ := by
  rw [le_minOrder]
  intro x hx hfin
  have hfx1 : f x ≠ 1 := fun hfx ↦ hx (hf (hfx.trans f.map_one.symm))
  have hfx_fin : IsOfFinOrder (f x) := f.isOfFinOrder hfin
  simpa only [orderOf_injective f hf x] using minOrder_le_orderOf hfx1 hfx_fin

variable (M₁ M₂) in
/-- Direct-product formula for minimum nontrivial element orders:
$\mathfrak{m}(M_1 \times M_2) = \min(\mathfrak{m}(M_1), \mathfrak{m}(M_2))$. -/
@[to_additive /-- Direct-product formula for minimum nontrivial additive element orders:
$\mathfrak{m}(M_1 \times M_2) = \min(\mathfrak{m}(M_1), \mathfrak{m}(M_2))$. -/]
theorem minOrder_prod :
    minOrder (M₁ × M₂) = min (minOrder M₁) (minOrder M₂) := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    exact ⟨minOrder_le_of_injective (MonoidHom.inl M₁ M₂) (Prod.mk_left_injective 1),
      minOrder_le_of_injective (MonoidHom.inr M₁ M₂) (Prod.mk_right_injective 1)⟩
  · rw [le_minOrder]
    intro x hx hfin
    rw [IsOfFinOrder.prod_iff] at hfin
    have hor : x.1 ≠ 1 ∨ x.2 ≠ 1 := by
      by_contra hboth
      push Not at hboth
      exact hx (Prod.ext hboth.1 hboth.2)
    have hpos : 0 < orderOf x := (IsOfFinOrder.prod_iff.mpr hfin).orderOf_pos
    rw [Prod.orderOf] at hpos ⊢
    rcases hor with hx1 | hx2
    · have hle : (orderOf x.1 : ℕ∞) ≤ (Nat.lcm (orderOf x.1) (orderOf x.2) : ℕ∞) :=
        Nat.cast_le.mpr (Nat.le_of_dvd hpos (Nat.dvd_lcm_left _ _))
      exact (min_le_left _ _).trans ((minOrder_le_orderOf hx1 hfin.1).trans hle)
    · have hle : (orderOf x.2 : ℕ∞) ≤ (Nat.lcm (orderOf x.1) (orderOf x.2) : ℕ∞) :=
        Nat.cast_le.mpr (Nat.le_of_dvd hpos (Nat.dvd_lcm_right _ _))
      exact (min_le_right _ _).trans ((minOrder_le_orderOf hx2 hfin.2).trans hle)

end MinOrderStructure

end Monoid

namespace MulEquiv

/-- Monoid isomorphisms preserve `Monoid.minOrder`. -/
@[to_additive /-- Additive monoid isomorphisms preserve `AddMonoid.minOrder`. -/]
theorem minOrder_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) :
    Monoid.minOrder M₁ = Monoid.minOrder M₂ :=
  le_antisymm
    (Monoid.minOrder_le_of_injective e.symm.toMonoidHom e.symm.injective)
    (Monoid.minOrder_le_of_injective e.toMonoidHom e.injective)

end MulEquiv

namespace Group

section MinOrderGroup

variable {G : Type*} [Group G]

/-- In any group $G$ (not assumed commutative), `Monoid.minOrder G = ⊤` if and only if $G$ is
torsion-free (`IsMulTorsionFree G`). -/
@[to_additive /-- In any additive group $G$ (not assumed commutative), `AddMonoid.minOrder G = ⊤`
if and only if $G$ is torsion-free (`IsAddTorsionFree G`). -/]
theorem minOrder_eq_top_iff_isMulTorsionFree :
    Monoid.minOrder G = ⊤ ↔ IsMulTorsionFree G := by
  rw [Monoid.minOrder_eq_top_iff_forall_isOfFinOrder, isMulTorsionFree_iff_not_isOfFinOrder]
  exact ⟨fun h x hx hfin ↦ hx (h x hfin), fun h x hfin ↦ by_contra fun hx ↦ h hx hfin⟩

variable (G) in
/-- For any finite nontrivial group $G$, `Monoid.minOrder G` equals the least prime factor
`(Nat.card G).minFac` of `Nat.card G`. -/
theorem minOrder_eq_minFac_natCard [Finite G] [Nontrivial G] :
    Monoid.minOrder G = (Nat.card G).minFac := by
  have hcard : 1 < Nat.card G := Finite.one_lt_card
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hcard.ne'
  have hdvd : p ∣ Nat.card G := Nat.minFac_dvd (Nat.card G)
  have hp_mem : p ∈ Monoid.primeSpectrum G :=
    mem_primeSpectrum_iff_dvd_natCard.mpr ⟨hp, hdvd⟩
  rw [Monoid.minOrder_eq_sInf_primeSpectrum]
  refine le_antisymm (sInf_le (Set.mem_image_of_mem _ hp_mem)) ?_
  refine le_sInf ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨hq_prime, hq_dvd⟩ := mem_primeSpectrum_iff_dvd_natCard.mp hq
  exact Nat.cast_le.mpr (Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd)

end MinOrderGroup

end Group

/-! ### 3. Maximum element orders, bounded-exponent dichotomy, and nilpotent attainment -/

namespace Monoid

section MaxOrderDichotomy

variable {M : Type*} [Monoid M]

/-- Whenever `Monoid.ExponentExists M`, the maximum element order is bounded above by the exponent
`Monoid.exponent M`. -/
@[to_additive /-- Whenever `AddMonoid.ExponentExists M`, the maximum additive element order is
bounded above by `AddMonoid.exponent M`. -/]
theorem maxOrder_le_exponent (h : ExponentExists M) :
    maxOrder M ≤ (exponent M : ℕ∞) := by
  rw [maxOrder_le_iff]
  intro x
  rw [extOrderOf_of_isOfFinOrder h.isOfFinOrder, Nat.cast_le]
  exact orderOf_le_exponent h x

/-- A monoid $M$ has finite maximum element order (`Monoid.maxOrder M < ⊤`) if and only if $M$ has
bounded positive exponent (`Monoid.ExponentExists M`). -/
@[to_additive /-- An additive monoid $M$ has finite maximum element order
(`AddMonoid.maxOrder M < ⊤`) if and only if `AddMonoid.ExponentExists M`. -/]
theorem maxOrder_lt_top_iff_exponentExists :
    maxOrder M < ⊤ ↔ ExponentExists M := by
  constructor
  · intro h
    cases hB : maxOrder M with
    | top => exact absurd (hB ▸ h) (lt_irrefl ⊤)
    | coe B =>
      refine ⟨B.factorial, Nat.factorial_pos B, fun x ↦ ?_⟩
      have hx : extOrderOf x ≤ (B : ℕ∞) := hB ▸ extOrderOf_le_maxOrder x
      have hfin : IsOfFinOrder x := by
        by_contra hnf
        rw [extOrderOf_eq_top_iff.mpr hnf] at hx
        exact ENat.natCast_ne_top B (top_le_iff.mp hx)
      rw [extOrderOf_of_isOfFinOrder hfin, Nat.cast_le] at hx
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hfin.orderOf_pos hx)
  · intro h
    exact lt_of_le_of_lt (maxOrder_le_exponent h) (ENat.natCast_lt_top (exponent M))

/-- A monoid $M$ has infinite maximum element order (`Monoid.maxOrder M = ⊤`) if and only if $M$
does not have bounded positive exponent (`¬ Monoid.ExponentExists M`). -/
@[to_additive /-- An additive monoid $M$ has infinite maximum element order
(`AddMonoid.maxOrder M = ⊤`) if and only if `¬ AddMonoid.ExponentExists M`. -/]
theorem maxOrder_eq_top_iff_not_exponentExists :
    maxOrder M = ⊤ ↔ ¬ ExponentExists M := by
  rw [← maxOrder_lt_top_iff_exponentExists, lt_top_iff_ne_top, not_not]

/-- Whenever `Monoid.maxOrder M < ⊤`, the supremum `Monoid.maxOrder M` is attained as the natural
order `orderOf x` of some finite-order element $x \in M$. -/
@[to_additive /-- Whenever `AddMonoid.maxOrder M < ⊤`, the supremum `AddMonoid.maxOrder M` is
attained as `addOrderOf x` for some finite-order element $x \in M$. -/]
theorem exists_orderOf_eq_maxOrder (h : maxOrder M < ⊤) :
    ∃ x : M, IsOfFinOrder x ∧ (orderOf x : ℕ∞) = maxOrder M := by
  have hM : ExponentExists M := maxOrder_lt_top_iff_exponentExists.mp h
  obtain ⟨x, hx⟩ := ENat.exists_eq_iSup_of_lt_top (f := (extOrderOf : M → ℕ∞)) h
  refine ⟨x, hM.isOfFinOrder, ?_⟩
  rw [← extOrderOf_of_isOfFinOrder hM.isOfFinOrder, hx, maxOrder_def]

/-- For a monoid $M$ of bounded positive exponent, `Monoid.maxOrder M = Monoid.exponent M` holds
if and only if $M$ contains an element whose order equals `Monoid.exponent M`. -/
@[to_additive /-- For an additive monoid $M$ of bounded positive exponent,
`AddMonoid.maxOrder M = AddMonoid.exponent M` holds if and only if $M$ contains an element whose
additive order equals `AddMonoid.exponent M`. -/]
theorem maxOrder_eq_exponent_iff (h : ExponentExists M) :
    maxOrder M = (exponent M : ℕ∞) ↔ ∃ x : M, orderOf x = exponent M := by
  constructor
  · intro heq
    obtain ⟨x, _, hx⟩ := exists_orderOf_eq_maxOrder (maxOrder_lt_top_iff_exponentExists.mpr h)
    exact ⟨x, Nat.cast_inj.mp (hx.trans heq)⟩
  · rintro ⟨x, hx⟩
    refine le_antisymm (maxOrder_le_exponent h) ?_
    simpa only [extOrderOf_of_isOfFinOrder h.isOfFinOrder, hx] using extOrderOf_le_maxOrder x

end MaxOrderDichotomy

end Monoid

namespace Group

section NilpotentAndCyclic

variable {G : Type*} [Group G]

private lemma prod_mem_orderSpectrum_of_pairwise_coprime_of_isNilpotent [Group.IsNilpotent G]
    {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hmem : ∀ i ∈ s, f i ∈ Monoid.orderSpectrum G)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (f i) (f j)) :
    (∏ i ∈ s, f i) ∈ Monoid.orderSpectrum G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Monoid.one_mem_orderSpectrum G
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem : f a ∈ Monoid.orderSpectrum G := hmem a (Finset.mem_insert_self a s)
    have hs_mem : (∏ i ∈ s, f i) ∈ Monoid.orderSpectrum G :=
      ih (fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))
        (hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
    have hcop_prod : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact mul_mem_orderSpectrum_of_coprime_of_isNilpotent ha_mem hs_mem hcop_prod

/-- *Nilpotent exponent attainment*: every nilpotent group $G$ of bounded positive exponent
(`Monoid.ExponentExists G`) contains an element $g \in G$ of order equal to `Monoid.exponent G`. -/
theorem exists_orderOf_eq_exponent_of_isNilpotent [Group.IsNilpotent G]
    (hG : Monoid.ExponentExists G) :
    ∃ g : G, orderOf g = Monoid.exponent G := by
  let e := Monoid.exponent G
  have he_ne : e ≠ 0 := hG.exponent_ne_zero
  have hmem : (∏ p ∈ e.primeFactors, p ^ e.factorization p) ∈ Monoid.orderSpectrum G := by
    refine prod_mem_orderSpectrum_of_pairwise_coprime_of_isNilpotent e.primeFactors
      (fun p ↦ p ^ e.factorization p) ?_ ?_
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      obtain ⟨g, hg⟩ := hp_prime.exists_orderOf_eq_pow_factorization_exponent G
      have hpos : 0 < p ^ e.factorization p := pow_pos hp_prime.pos _
      exact ⟨g, orderOf_pos_iff.mp (hg.symm ▸ hpos), hg⟩
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [← Nat.prod_primeFactors_pow_factorization he_ne] at hmem
  rcases hmem with ⟨g, _, hg⟩
  exact ⟨g, hg⟩

/-- In any nilpotent group $G$ of bounded positive exponent, the maximum element order equals the
exponent: `Monoid.maxOrder G = Monoid.exponent G`. -/
theorem maxOrder_eq_exponent_of_isNilpotent [Group.IsNilpotent G]
    (hG : Monoid.ExponentExists G) :
    Monoid.maxOrder G = Monoid.exponent G :=
  (Monoid.maxOrder_eq_exponent_iff hG).mpr (exists_orderOf_eq_exponent_of_isNilpotent hG)

variable (G) in
/-- Every finite nilpotent group $G$ contains an element whose order equals `Monoid.exponent G`. -/
theorem exists_orderOf_eq_exponent_of_finite_of_isNilpotent [Finite G] [Group.IsNilpotent G] :
    ∃ g : G, orderOf g = Monoid.exponent G :=
  exists_orderOf_eq_exponent_of_isNilpotent Monoid.ExponentExists.of_finite

variable (G) in
/-- In every finite nilpotent group $G$, `Monoid.maxOrder G = Monoid.exponent G`. -/
theorem maxOrder_eq_exponent_of_finite_of_isNilpotent [Finite G] [Group.IsNilpotent G] :
    Monoid.maxOrder G = Monoid.exponent G :=
  maxOrder_eq_exponent_of_isNilpotent Monoid.ExponentExists.of_finite

/-- A finite group $G$ is cyclic if and only if its maximum element order equals `Nat.card G`. -/
@[to_additive /-- A finite additive group $G$ is cyclic if and only if its maximum element order
equals `Nat.card G`. -/]
theorem isCyclic_iff_maxOrder_eq_natCard [Finite G] :
    IsCyclic G ↔ Monoid.maxOrder G = Nat.card G := by
  rw [isCyclic_iff_exists_orderOf_eq_natCard]
  constructor
  · rintro ⟨g, hg⟩
    refine le_antisymm ?_ ?_
    · rw [Monoid.maxOrder_le_iff]
      intro x
      rw [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite x), Nat.cast_le]
      exact orderOf_le_card
    · simpa only [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite g), hg] using
        Monoid.extOrderOf_le_maxOrder g
  · intro hmax
    have hlt : Monoid.maxOrder G < ⊤ := hmax ▸ ENat.natCast_lt_top (Nat.card G)
    obtain ⟨g, _, hg⟩ := Monoid.exists_orderOf_eq_maxOrder hlt
    exact ⟨g, Nat.cast_inj.mp (hg.trans hmax)⟩

end NilpotentAndCyclic

end Group

/-! ### 4. Separation witnesses for maximum element order and exponent -/

section MaxOrderWitnesses

/-- The infinite cyclic group $\mathbb{Z}$ (`Multiplicative ℤ`) has maximum element order
`⊤`. -/
theorem maxOrder_multiplicative_int : Monoid.maxOrder (Multiplicative ℤ) = ⊤ := by
  rw [← top_le_iff]
  have hnf : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [← orderOf_eq_zero_iff, orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_zero_iff']
    intro n hn hnsmul
    rw [nsmul_one] at hnsmul
    exact hn.ne' (Int.natCast_eq_zero.mp hnsmul)
  simpa only [extOrderOf_eq_top_iff.mpr hnf] using
    Monoid.extOrderOf_le_maxOrder (Multiplicative.ofAdd (1 : ℤ))

/-- The symmetric group $\mathrm{Sym}(3)$ (`Equiv.Perm (Fin 3)`) has maximum element order $3$. -/
theorem maxOrder_perm_fin_three : Monoid.maxOrder (Equiv.Perm (Fin 3)) = 3 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have h3_mem : 3 ∈ Monoid.orderSpectrum (Equiv.Perm (Fin 3)) := by
    have hp : 3 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
      rw [primeSpectrum_perm_fin_three]; simp
    exact hp.1
  refine le_antisymm ?_ ?_
  · rw [Monoid.maxOrder_le_iff]
    intro σ
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    rw [extOrderOf_of_isOfFinOrder hfin]
    have hdvd : orderOf σ ∣ 6 := hcard ▸ orderOf_dvd_natCard σ
    have hpos : 0 < orderOf σ := hfin.orderOf_pos
    have hle6 : orderOf σ ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hne6 : orderOf σ ≠ 6 := fun h6 ↦
      six_notMem_orderSpectrum_perm_fin_three ⟨σ, hfin, h6⟩
    have hle3 : orderOf σ ≤ 3 := by
      by_contra hgt
      have h45 : orderOf σ = 4 ∨ orderOf σ = 5 := by omega
      rcases h45 with h4 | h5
      · rw [h4] at hdvd; exact absurd hdvd (by decide)
      · rw [h5] at hdvd; exact absurd hdvd (by decide)
    exact_mod_cast hle3
  · rcases h3_mem with ⟨σ₃, hfin₃, hord₃⟩
    have hle := Monoid.extOrderOf_le_maxOrder σ₃
    rw [extOrderOf_of_isOfFinOrder hfin₃, hord₃] at hle
    exact hle

/-- The symmetric group $\mathrm{Sym}(3)$ (`Equiv.Perm (Fin 3)`) has exponent $6$. -/
theorem exponent_perm_fin_three : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have h2_mem : 2 ∈ Monoid.orderSpectrum (Equiv.Perm (Fin 3)) := by
    have hp : 2 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
      rw [primeSpectrum_perm_fin_three]; simp
    exact hp.1
  have h3_mem : 3 ∈ Monoid.orderSpectrum (Equiv.Perm (Fin 3)) := by
    have hp : 3 ∈ Monoid.primeSpectrum (Equiv.Perm (Fin 3)) := by
      rw [primeSpectrum_perm_fin_three]; simp
    exact hp.1
  rcases h2_mem with ⟨σ₂, _, hσ₂⟩
  rcases h3_mem with ⟨σ₃, _, hσ₃⟩
  have hd2 : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    rw [← hσ₂]
    exact Monoid.order_dvd_exponent σ₂
  have hd3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    have hd : orderOf σ₃ ∣ Monoid.exponent (Equiv.Perm (Fin 3)) :=
      Monoid.order_dvd_exponent σ₃
    rwa [hσ₃] at hd
  have h6_dvd : 6 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd2 hd3
  have hexp_dvd : Monoid.exponent (Equiv.Perm (Fin 3)) ∣ 6 := by
    rw [Monoid.exponent_dvd]
    intro σ
    simpa only [hcard] using orderOf_dvd_natCard σ
  exact Nat.dvd_antisymm hexp_dvd h6_dvd

/-- Strict gap witness for non-nilpotent finite groups: in $\mathrm{Sym}(3)$,
$\mathfrak{M}(\mathrm{Sym}(3)) = 3 < 6 = \mathrm{exp}(\mathrm{Sym}(3))$. -/
theorem maxOrder_lt_exponent_perm_fin_three :
    Monoid.maxOrder (Equiv.Perm (Fin 3)) < Monoid.exponent (Equiv.Perm (Fin 3)) := by
  rw [maxOrder_perm_fin_three, exponent_perm_fin_three]
  decide

end MaxOrderWitnesses

/-! ### 5. Landau's partition-LCM characterization, bounds, and initial values -/

namespace Equiv.Perm

section LandauBasic

/-- Every permutation $\tau \in S_n$ has order bounded above by `Equiv.Perm.landau n`. -/
theorem orderOf_le_landau {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    orderOf τ ≤ landau n :=
  Finset.le_sup (f := orderOf) (Finset.mem_univ τ)

/-- Landau's function satisfies `1 ≤ Equiv.Perm.landau n` for all $n \in \mathbb{N}$. -/
theorem one_le_landau (n : ℕ) : 1 ≤ landau n := by
  simpa only [orderOf_one] using orderOf_le_landau (1 : Equiv.Perm (Fin n))

/-- For every $n \in \mathbb{N}$, there exists a permutation $\sigma \in S_n$ attaining
`orderOf σ = Equiv.Perm.landau n`. -/
theorem exists_orderOf_eq_landau (n : ℕ) :
    ∃ σ : Equiv.Perm (Fin n), orderOf σ = landau n := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨1, Finset.mem_univ 1⟩
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup Finset.univ hne orderOf
  exact ⟨σ, hσ.symm⟩

/-- In $\mathbb{N}_\infty$, `(Equiv.Perm.landau n : ℕ∞)` coincides with
`Monoid.maxOrder (Equiv.Perm (Fin n))`. -/
theorem coe_landau_eq_maxOrder (n : ℕ) :
    (landau n : ℕ∞) = Monoid.maxOrder (Equiv.Perm (Fin n)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_orderOf_eq_landau n
    rw [← hσ, ← extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite σ)]
    exact Monoid.extOrderOf_le_maxOrder σ
  · rw [Monoid.maxOrder_le_iff]
    intro τ
    rw [extOrderOf_of_isOfFinOrder (isOfFinOrder_of_finite τ), Nat.cast_le]
    exact orderOf_le_landau τ

end LandauBasic

end Equiv.Perm

namespace Monoid

/-- *Faithful permutation action bound*: if a monoid $M$ admits an injective monoid homomorphism
into `Equiv.Perm (Fin n)`, then `Monoid.maxOrder M ≤ Equiv.Perm.landau n`. -/
theorem maxOrder_le_landau_of_injective {M : Type*} [Monoid M] {n : ℕ}
    (f : M →* Equiv.Perm (Fin n)) (hf : Function.Injective f) :
    maxOrder M ≤ Equiv.Perm.landau n := by
  rw [Equiv.Perm.coe_landau_eq_maxOrder]
  exact maxOrder_le_of_injective f hf

end Monoid

namespace Equiv.Perm

section LandauPartitionLCM

private lemma orderOf_finRotate_of_pos {c : ℕ} (hc : 0 < c) :
    orderOf (finRotate c) = c := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc) with rfl | h2
  · have : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
    rw [Subsingleton.elim (finRotate 1) 1, orderOf_one]
  · rw [← Equiv.Perm.lcm_cycleType, cycleType_finRotate_of_le h2, Multiset.lcm_singleton,
      normalize_eq]

private lemma perm_block_embed {a b n : ℕ} (hab : a + b = n) :
    ∃ f : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) →* Equiv.Perm (Fin n),
      Function.Injective f := by
  let e : Equiv.Perm (Fin a ⊕ Fin b) ≃* Equiv.Perm (Fin n) :=
    Equiv.permCongrHom (finSumFinEquiv.trans (finCongr hab))
  exact ⟨e.toMonoidHom.comp (Equiv.Perm.sumCongrHom (Fin a) (Fin b)),
    e.injective.comp Equiv.Perm.sumCongrHom_injective⟩

private lemma multiset_exists_list {m : Multiset ℕ} (hpos : ∀ c ∈ m, 0 < c) :
    ∃ l : List ℕ, (∀ c ∈ l, 0 < c) ∧ l.sum = m.sum ∧ l.foldr Nat.lcm 1 = m.lcm := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨[], by simp, rfl, by simp⟩
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    obtain ⟨l, hl_pos, hl_sum, hl_lcm⟩ :=
      ih (fun c hc ↦ hpos c (Multiset.mem_cons_of_mem hc))
    refine ⟨a :: l, ?_, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨ha, hl_pos⟩
    · rw [List.sum_cons, Multiset.sum_cons, hl_sum]
    · rw [List.foldr_cons, Multiset.lcm_cons, hl_lcm, lcm_eq_nat_lcm]

/-- *Partition-LCM characterization of the order spectrum of $S_n$*: a natural number $k$ belongs
to `Monoid.orderSpectrum (Equiv.Perm (Fin n))` if and only if $k$ is the least common multiple of
a list of positive integers whose sum is at most $n$. -/
theorem mem_orderSpectrum_fin_iff {n k : ℕ} :
    k ∈ Monoid.orderSpectrum (Equiv.Perm (Fin n)) ↔
      ∃ l : List ℕ, (∀ c ∈ l, 0 < c) ∧ l.sum ≤ n ∧ l.foldr Nat.lcm 1 = k := by
  constructor
  · rintro ⟨σ, _, rfl⟩
    obtain ⟨l, hl_pos, hl_sum, hl_lcm⟩ :=
      multiset_exists_list (m := σ.cycleType) fun c hc ↦
        lt_trans zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hc)
    refine ⟨l, hl_pos, ?_, ?_⟩
    · rw [hl_sum]
      simpa using σ.sum_cycleType_le
    · rw [hl_lcm, Equiv.Perm.lcm_cycleType]
  · rintro ⟨l, hpos, hsum, rfl⟩
    induction l generalizing n with
    | nil =>
      exact Monoid.one_mem_orderSpectrum (Equiv.Perm (Fin n))
    | cons c t ih =>
      simp only [List.forall_mem_cons, List.sum_cons, List.foldr_cons] at hpos hsum ⊢
      have hc_le : c ≤ n := le_trans (Nat.le_add_right c t.sum) hsum
      have ht_le : t.sum ≤ n - c := Nat.le_sub_of_add_le' hsum
      have hc_mem : c ∈ Monoid.orderSpectrum (Equiv.Perm (Fin c)) :=
        ⟨finRotate c, isOfFinOrder_of_finite _, orderOf_finRotate_of_pos hpos.1⟩
      have ht_mem :
          t.foldr Nat.lcm 1 ∈ Monoid.orderSpectrum (Equiv.Perm (Fin (n - c))) :=
        ih hpos.2 ht_le
      obtain ⟨f, hf⟩ := perm_block_embed (Nat.add_sub_of_le hc_le)
      have hprod_mem :
          Nat.lcm c (t.foldr Nat.lcm 1) ∈
            Monoid.orderSpectrum (Equiv.Perm (Fin c) × Equiv.Perm (Fin (n - c))) := by
        rw [Monoid.orderSpectrum_prod]
        exact Set.mem_image2_of_mem hc_mem ht_mem
      exact Monoid.orderSpectrum_subset_of_injective f hf hprod_mem

/-- *Landau's partition-LCM maximum theorem*: `Equiv.Perm.landau n` is the greatest element of
the set of least common multiples $\mathrm{lcm}(c_1, \dots, c_r)$ over all finite lists of positive
integers summing to at most $n$. -/
theorem isGreatest_landau (n : ℕ) :
    IsGreatest
      {k : ℕ | ∃ l : List ℕ, (∀ c ∈ l, 0 < c) ∧ l.sum ≤ n ∧ l.foldr Nat.lcm 1 = k}
      (landau n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_orderOf_eq_landau n
    exact mem_orderSpectrum_fin_iff.mp ⟨σ, isOfFinOrder_of_finite σ, hσ⟩
  · intro k hk
    rcases mem_orderSpectrum_fin_iff.mpr hk with ⟨τ, _, rfl⟩
    exact orderOf_le_landau τ

/-- Supremum formula for Landau's function over partition least common multiples. -/
theorem landau_eq_sSup (n : ℕ) :
    landau n =
      sSup {k : ℕ |
        ∃ l : List ℕ, (∀ c ∈ l, 0 < c) ∧ l.sum ≤ n ∧ l.foldr Nat.lcm 1 = k} :=
  (isGreatest_landau n).csSup_eq.symm

/-- Landau's function is monotone: $m \le n$ implies $g(m) \le g(n)$. -/
theorem landau_mono {m n : ℕ} (hmn : m ≤ n) : landau m ≤ landau n := by
  obtain ⟨f, hf⟩ := perm_block_embed (Nat.add_sub_of_le hmn)
  have hinj : Function.Injective
      (f.comp (MonoidHom.inl (Equiv.Perm (Fin m)) (Equiv.Perm (Fin (n - m))))) :=
    hf.comp (Prod.mk_left_injective 1)
  have hle := Monoid.maxOrder_le_landau_of_injective
    (f.comp (MonoidHom.inl (Equiv.Perm (Fin m)) (Equiv.Perm (Fin (n - m))))) hinj
  rw [← coe_landau_eq_maxOrder, Nat.cast_le] at hle
  exact hle

/-- Super-LCM law for Landau's function: $\mathrm{lcm}(g(a), g(b)) \le g(a + b)$ for all
$a, b \in \mathbb{N}$. -/
theorem lcm_landau_le_landau_add (a b : ℕ) :
    Nat.lcm (landau a) (landau b) ≤ landau (a + b) := by
  obtain ⟨σ, hσ⟩ := exists_orderOf_eq_landau a
  obtain ⟨τ, hτ⟩ := exists_orderOf_eq_landau b
  obtain ⟨f, hf⟩ := perm_block_embed (rfl : a + b = a + b)
  have hord : orderOf (f (σ, τ)) = Nat.lcm (landau a) (landau b) := by
    rw [orderOf_injective f hf (σ, τ), Prod.orderOf, hσ, hτ]
  rw [← hord]
  exact orderOf_le_landau (f (σ, τ))

/-! ### 6. Initial values of Landau's function -/

private lemma foldr_lcm_dvd {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x ∣ m) :
    l.foldr Nat.lcm 1 ∣ m := by
  induction l with
  | nil => exact one_dvd m
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact Nat.lcm_dvd (h x List.mem_cons_self)
      (ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)))

private lemma foldr_lcm_eq_of_mem_of_sum_le {l : List ℕ} {c : ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hc : c ∈ l) (hsum : l.sum ≤ c + 1) :
    l.foldr Nat.lcm 1 = c := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
  simp only [List.sum_append, List.sum_cons] at hsum
  have h1 : l₁.sum + l₂.sum ≤ 1 := by omega
  have hall : ∀ x ∈ l₁ ++ c :: l₂, x ∣ c := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx1 | rfl | hx2
    · have hx_pos : 0 < x := hpos x (List.mem_append_left _ hx1)
      have hx_le : x ≤ l₁.sum := List.le_sum_of_mem hx1
      have hx_eq : x = 1 := by omega
      rw [hx_eq]
      exact one_dvd c
    · exact dvd_rfl
    · have hx_pos : 0 < x :=
        hpos x (List.mem_append_right _ (List.mem_cons_of_mem c hx2))
      have hx_le : x ≤ l₂.sum := List.le_sum_of_mem hx2
      have hx_eq : x = 1 := by omega
      rw [hx_eq]
      exact one_dvd c
  have hdvd1 : (l₁ ++ c :: l₂).foldr Nat.lcm 1 ∣ c := foldr_lcm_dvd hall
  have hdvd2 : c ∣ (l₁ ++ c :: l₂).foldr Nat.lcm 1 := by
    clear hsum h1 hall hdvd1 hpos hc
    induction l₁ with
    | nil =>
      simp only [List.nil_append, List.foldr_cons]
      exact Nat.dvd_lcm_left c _
    | cons a as ih =>
      simp only [List.cons_append, List.foldr_cons]
      exact dvd_trans ih (Nat.dvd_lcm_right a _)
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Initial value $g(0) = 1$. -/
@[simp, grind =]
theorem landau_zero : landau 0 = 1 := by
  have h : (landau 0 : ℕ∞) = 1 := by
    rw [coe_landau_eq_maxOrder, Monoid.maxOrder_of_subsingleton]
  exact_mod_cast h

/-- Initial value $g(1) = 1$. -/
@[simp, grind =]
theorem landau_one : landau 1 = 1 := by
  have h : (landau 1 : ℕ∞) = 1 := by
    rw [coe_landau_eq_maxOrder, Monoid.maxOrder_of_subsingleton]
  exact_mod_cast h

/-- Initial value $g(2) = 2$. -/
@[simp, grind =]
theorem landau_two : landau 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [landau_le_iff]
    intro σ
    have hcard : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    have hle : orderOf σ ≤ Nat.card (Equiv.Perm (Fin 2)) := orderOf_le_card
    rwa [hcard] at hle
  · exact (isGreatest_landau 2).2 ⟨[2], by simp, by decide, by simp⟩

/-- Initial value $g(3) = 3$. -/
@[simp, grind =]
theorem landau_three : landau 3 = 3 := by
  have h : (landau 3 : ℕ∞) = 3 := by
    rw [coe_landau_eq_maxOrder, maxOrder_perm_fin_three]
  exact_mod_cast h

/-- Initial value $g(4) = 4$. -/
@[simp, grind =]
theorem landau_four : landau 4 = 4 := by
  refine le_antisymm ?_ ((isGreatest_landau 4).2 ⟨[4], by simp, by decide, by simp⟩)
  obtain ⟨l, hpos, hsum, hlcm⟩ := (isGreatest_landau 4).1
  rw [← hlcm]
  by_cases h3 : ∃ c ∈ l, 3 ≤ c
  · obtain ⟨c, hc, hc3⟩ := h3
    have hc_le4 : c ≤ 4 := le_trans (List.le_sum_of_mem hc) hsum
    rw [foldr_lcm_eq_of_mem_of_sum_le hpos hc (by omega)]
    exact hc_le4
  · push Not at h3
    have hdvd2 : l.foldr Nat.lcm 1 ∣ 2 := by
      refine foldr_lcm_dvd fun x hx ↦ ?_
      have hx1 : 1 ≤ x := hpos x hx
      have hx2 : x < 3 := h3 x hx
      have hcases : x = 1 ∨ x = 2 := by omega
      rcases hcases with rfl | rfl <;> decide
    exact le_trans (Nat.le_of_dvd (by decide) hdvd2) (by decide)

/-- Initial value $g(5) = 6$, the first degree where $g(n) > n$ via a $(2, 3)$-cycle product. -/
@[simp, grind =]
theorem landau_five : landau 5 = 6 := by
  refine le_antisymm ?_ ((isGreatest_landau 5).2 ⟨[2, 3], by decide, by decide, by decide⟩)
  obtain ⟨l, hpos, hsum, hlcm⟩ := (isGreatest_landau 5).1
  rw [← hlcm]
  by_cases h4 : ∃ c ∈ l, 4 ≤ c
  · obtain ⟨c, hc, hc4⟩ := h4
    have hc_le5 : c ≤ 5 := le_trans (List.le_sum_of_mem hc) hsum
    rw [foldr_lcm_eq_of_mem_of_sum_le hpos hc (by omega)]
    omega
  · push Not at h4
    have hdvd6 : l.foldr Nat.lcm 1 ∣ 6 := by
      refine foldr_lcm_dvd fun x hx ↦ ?_
      have hx1 : 1 ≤ x := hpos x hx
      have hx3 : x < 4 := h4 x hx
      have hcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    exact Nat.le_of_dvd (by decide) hdvd6

/-- Strict super-linear witness at $n = 5$: $5 < g(5)$. -/
theorem five_lt_landau_five : 5 < landau 5 := by
  rw [landau_five]
  decide

end LandauPartitionLCM

end Equiv.Perm
