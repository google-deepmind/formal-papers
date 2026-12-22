module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.Holomorph.AffineShift

/-!
# Splitting Automorphisms, $p'$-Groups, and Involution-Free Groups

This module develops foundational theory for involution-free groups
(`PaperLib.Group.HasNoInvolutions`), periodic $p'$-groups (`PaperLib.Group.IsPPrimeGroup`), and
splitting automorphisms of period $p$ (`PaperLib.MulAut.IsSplitting`):

1. **Involution-free groups (`PaperLib.Group.HasNoInvolutions`)**: groups satisfying
   $\forall g \in G,\; g^2 = 1 \implies g = 1$, characterized equivalently by
   $\mathrm{ord}(g) \neq 2$ or $g \neq 1 \implies g^2 \neq 1$, closed under subgroups, injective
   homomorphisms, isomorphisms, binary and indexed direct products, and satisfied by finite groups
   of odd order (in particular `Multiplicative (ZMod n)` for odd $n$) as well as
   `Multiplicative ℤ` (while failing on `Multiplicative (ZMod 2)`).
2. **Periodic $p'$-groups (`PaperLib.Group.IsPPrimeGroup`)**: torsion groups whose elements all have
   orders coprime to $p$, including $p$-power annihilation
   (`PaperLib.Group.IsPPrimeGroup.pow_eq_one_imp_eq_one`,
   `PaperLib.Group.IsPPrimeGroup.prime_pow_eq_one_imp_eq_one`), prime characterization via absence
   of elements of order $p$, exponent-coprimality criterion from `Group.HasExponentDividing`,
   closure under subgroups, injective embeddings, and surjective quotients, the $p = 2$
   involution-free corollary, and `[Nontrivial]` separation witnesses.
3. **Splitting automorphisms (`PaperLib.MulAut.IsSplitting`)**: automorphisms
   $\varphi \in \mathrm{Aut}(G)$ satisfying $\varphi^p = 1$ and
   $\prod_{k = 0}^{p - 1} \varphi^k(g) = 1$ for every $g \in G$, equivalently vanishing of the
   $p$-th partial shift $\sigma_{\varphi, p}(g)$ from `PaperLib.GroupTheory.Holomorph.AffineShift`,
   isomorphism conjugation invariance, finite-group equivalence with `MonoidHom.FixedPointFree` on
   $p'$-groups, explicit inner-conjugation telescoping formulas for `MulAut.conj a⁻¹` and
   `MulAut.conjNormal a⁻¹` with bounded-exponent sufficiency and normal-subgroup non-splitting
   obstructions, and concrete `[Nontrivial]` witnesses on `Multiplicative (ZMod 3)`,
   `Multiplicative (ZMod 2)`, and `Equiv.Perm (Fin 3)`.

## Main declarations

- `PaperLib.Group.HasNoInvolutions`, `PaperLib.Group.hasNoInvolutions_def`,
  `PaperLib.Group.hasNoInvolutions_iff`,
  `PaperLib.Group.hasNoInvolutions_iff_forall_orderOf_ne_two`,
  `PaperLib.Group.hasNoInvolutions_iff_ne_one_imp_sq_ne_one`,
  `PaperLib.Group.HasNoInvolutions.orderOf_ne_two`,
  `PaperLib.Group.HasNoInvolutions.eq_one_of_sq_eq_one`,
  `PaperLib.Group.HasNoInvolutions.subgroup`, `PaperLib.Group.HasNoInvolutions.of_injective`,
  `PaperLib.Group.HasNoInvolutions.mulEquiv_iff`, `PaperLib.Group.hasNoInvolutions_pi`,
  `PaperLib.Group.hasNoInvolutions_prod`, `PaperLib.Group.hasNoInvolutions_of_odd_natCard`,
  `PaperLib.Group.hasNoInvolutions_multiplicative_zmod`,
  `PaperLib.Group.hasNoInvolutions_multiplicative_int`,
  `PaperLib.Group.not_hasNoInvolutions_multiplicative_zmod_two`.
- `PaperLib.Group.IsPPrimeGroup`, `PaperLib.Group.isPPrimeGroup_def`,
  `PaperLib.Group.isPPrimeGroup_iff`, `PaperLib.Group.IsPPrimeGroup.isMulTorsion`,
  `PaperLib.Group.IsPPrimeGroup.orderOf_coprime`,
  `PaperLib.Group.IsPPrimeGroup.pow_eq_one_imp_eq_one`,
  `PaperLib.Group.IsPPrimeGroup.prime_pow_eq_one_imp_eq_one`,
  `PaperLib.Group.isPPrimeGroup_iff_isMulTorsion_and_no_prime_pow`,
  `PaperLib.Group.isPPrimeGroup_of_hasExponentDividing`,
  `PaperLib.Group.IsPPrimeGroup.subgroup`, `PaperLib.Group.IsPPrimeGroup.of_injective`,
  `PaperLib.Group.IsPPrimeGroup.of_surjective`,
  `PaperLib.Group.IsPPrimeGroup.hasNoInvolutions_of_two`, `PaperLib.Group.isPPrimeGroup_two_iff`,
  `PaperLib.Group.isPPrimeGroup_multiplicative_zmod_three_two`,
  `PaperLib.Group.not_isPPrimeGroup_multiplicative_zmod_two_two`,
  `PaperLib.Group.not_isPPrimeGroup_multiplicative_int`.
- `PaperLib.MulAut.IsSplitting`, `PaperLib.MulAut.isSplitting_def`,
  `PaperLib.MulAut.isSplitting_iff`, `PaperLib.MulAut.IsSplitting.pow_eq_one`,
  `PaperLib.MulAut.IsSplitting.listProd_eq_one`, `PaperLib.MulAut.listProd_pow_eq_inv_partialShift`,
  `PaperLib.MulAut.isSplitting_iff_partialShift_eq_one`, `PaperLib.MulAut.IsSplitting.congr`,
  `PaperLib.MulAut.isSplitting_congr_iff`, `PaperLib.MulAut.IsSplitting.of_fixedPointFree_finite`,
  `PaperLib.MulAut.IsSplitting.fixedPointFree_of_pow_eq_one_imp`,
  `PaperLib.MulAut.IsSplitting.fixedPointFree_of_isPPrimeGroup`,
  `PaperLib.MulAut.isSplitting_iff_fixedPointFree_of_finite_of_isPPrimeGroup`,
  `PaperLib.MulAut.conjInv_natPow_apply`, `PaperLib.MulAut.conjInv_pow_apply`,
  `PaperLib.MulAut.conjInv_zpow_apply`, `PaperLib.MulAut.listProd_conjInv_pow`,
  `PaperLib.MulAut.isSplitting_conjInv_of_hasExponentDividing`,
  `PaperLib.MulAut.coe_conjNormal_pow_apply`,
  `PaperLib.MulAut.not_isSplitting_conjNormal_of_pow_ne_one`,
  `PaperLib.MulAut.isSplitting_inv_multiplicative_zmod_three`,
  `PaperLib.MulAut.not_isSplitting_one_multiplicative_zmod_three`,
  `PaperLib.MulAut.isSplitting_one_multiplicative_zmod_two_not_fixedPointFree`,
  `PaperLib.MulAut.not_isSplitting_conjNormal_swap_perm_fin_three`.

## References

* V. S. Atabekyan, *Regular automorphisms of periodic $p'$-groups need not be splitting*,
  arXiv:2610.15360 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Group

/-! ### 1. Involution-Free Groups (`PaperLib.Group.HasNoInvolutions`) -/

section HasNoInvolutions

/-- A group $G$ has **no involutions** (`PaperLib.Group.HasNoInvolutions G`) if $g^2 = 1$ implies
$g = 1$ for every $g \in G$. -/
@[expose] def HasNoInvolutions (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ^ 2 = 1 → g = 1

/-- Definitional unfolding of `PaperLib.Group.HasNoInvolutions`. -/
theorem hasNoInvolutions_def (G : Type*) [Group G] :
    HasNoInvolutions G = (∀ g : G, g ^ 2 = 1 → g = 1) :=
  rfl

/-- Characterization of `PaperLib.Group.HasNoInvolutions`. -/
@[grind =]
theorem hasNoInvolutions_iff {G : Type*} [Group G] :
    HasNoInvolutions G ↔ ∀ g : G, g ^ 2 = 1 → g = 1 :=
  Iff.rfl

/-- In an involution-free group, any element $g$ with $g^2 = 1$ equals $1$. -/
theorem HasNoInvolutions.eq_one_of_sq_eq_one {G : Type*} [Group G] (hG : HasNoInvolutions G)
    {g : G} (hg : g ^ 2 = 1) : g = 1 :=
  hG g hg

/-- A group $G$ has no involutions if and only if no element has exact order $2$. -/
theorem hasNoInvolutions_iff_forall_orderOf_ne_two {G : Type*} [Group G] :
    HasNoInvolutions G ↔ ∀ g : G, orderOf g ≠ 2 := by
  refine ⟨fun hG g hord ↦ ?_, fun h g hg ↦ ?_⟩
  · have h1 : g = 1 := hG g (by rw [← hord, pow_orderOf_eq_one])
    rw [h1, orderOf_one] at hord
    omega
  · have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact orderOf_eq_one_iff.mp h1
    · exact absurd h2 (h g)

/-- A group $G$ has no involutions if and only if every non-identity element has non-identity
square. -/
theorem hasNoInvolutions_iff_ne_one_imp_sq_ne_one {G : Type*} [Group G] :
    HasNoInvolutions G ↔ ∀ g : G, g ≠ 1 → g ^ 2 ≠ 1 :=
  forall_congr' fun _ ↦ not_imp_not.symm

/-- Every element of an involution-free group has multiplicative order distinct from $2$. -/
theorem HasNoInvolutions.orderOf_ne_two {G : Type*} [Group G] (hG : HasNoInvolutions G)
    (g : G) : orderOf g ≠ 2 :=
  hasNoInvolutions_iff_forall_orderOf_ne_two.mp hG g

/-- If $f : G \to H$ is an injective group homomorphism and $H$ has no involutions, then $G$
has no involutions. -/
theorem HasNoInvolutions.of_injective {G H : Type*} [Group G] [Group H]
    (hH : HasNoInvolutions H) {f : G →* H} (hf : Function.Injective f) :
    HasNoInvolutions G := fun g hg ↦
  hf (by rw [map_one]; exact hH (f g) (by rw [← map_pow, hg, map_one]))

/-- Every subgroup of an involution-free group is involution-free. -/
theorem HasNoInvolutions.subgroup {G : Type*} [Group G] (hG : HasNoInvolutions G)
    (H : Subgroup G) : HasNoInvolutions H :=
  hG.of_injective (f := H.subtype) Subtype.coe_injective

/-- Being involution-free is invariant under group isomorphism. -/
theorem HasNoInvolutions.mulEquiv_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasNoInvolutions G ↔ HasNoInvolutions H :=
  ⟨fun hG ↦ hG.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
    fun hH ↦ hH.of_injective (f := e.toMonoidHom) e.injective⟩

/-- An indexed direct product $\prod_i G_i$ has no involutions if and only if each factor $G_i$
has no involutions. -/
theorem hasNoInvolutions_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] :
    HasNoInvolutions (∀ i, G i) ↔ ∀ i, HasNoInvolutions (G i) := by
  refine ⟨fun h i g hg ↦ ?_, fun h f hf ↦ funext fun i ↦ h i (f i) (congrFun hf i)⟩
  classical
  have h1 : Pi.mulSingle i g = 1 := h (Pi.mulSingle i g) (by
    ext j
    by_cases hj : j = i
    · subst hj; simpa using hg
    · simp [hj])
  simpa using congrFun h1 i

/-- A binary direct product $G \times H$ has no involutions if and only if both $G$ and $H$ have
no involutions. -/
theorem hasNoInvolutions_prod {G H : Type*} [Group G] [Group H] :
    HasNoInvolutions (G × H) ↔ HasNoInvolutions G ∧ HasNoInvolutions H :=
  ⟨fun h ↦
    ⟨h.of_injective (f := MonoidHom.inl G H) (fun _ _ h' ↦ congrArg Prod.fst h'),
      h.of_injective (f := MonoidHom.inr G H) (fun _ _ h' ↦ congrArg Prod.snd h')⟩,
    fun ⟨hG, hH⟩ ⟨g, k⟩ hgk ↦ Prod.ext (hG g (congrArg Prod.fst hgk))
      (hH k (congrArg Prod.snd hgk))⟩

/-- Every group of odd cardinality has no involutions. -/
theorem hasNoInvolutions_of_odd_natCard {G : Type*} [Group G] (hodd : Odd (Nat.card G)) :
    HasNoInvolutions G := by
  have : Finite G := Nat.finite_of_card_ne_zero hodd.pos.ne'
  intro g hg
  have hdvd1 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg
  have hdvd2 : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
  have hcop : Nat.Coprime 2 (Nat.card G) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  have h1 : orderOf g = 1 :=
    Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hdvd1 hdvd2)
  exact orderOf_eq_one_iff.mp h1

/-- For every odd natural number $n$, the cyclic group `Multiplicative (ZMod n)` has no
involutions. -/
theorem hasNoInvolutions_multiplicative_zmod {n : ℕ} (hn : Odd n) :
    HasNoInvolutions (Multiplicative (ZMod n)) := by
  refine hasNoInvolutions_of_odd_natCard ?_
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The infinite cyclic group `Multiplicative ℤ` has no involutions. -/
theorem hasNoInvolutions_multiplicative_int : HasNoInvolutions (Multiplicative ℤ) := by
  intro g hg
  apply Multiplicative.toAdd.injective
  have h0 : (2 : ℤ) * Multiplicative.toAdd g = 0 := by
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd hg
  rw [toAdd_one]
  omega

/-- Negative `[Nontrivial]` witness: `Multiplicative (ZMod 2)` fails
`PaperLib.Group.HasNoInvolutions`. -/
theorem not_hasNoInvolutions_multiplicative_zmod_two :
    ¬ HasNoInvolutions (Multiplicative (ZMod 2)) := fun h ↦ by
  have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 :=
    Multiplicative.toAdd.injective (by decide)
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := h _ hsq
  have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
  revert h0
  decide

end HasNoInvolutions

/-! ### 2. Periodic $p'$-Groups (`PaperLib.Group.IsPPrimeGroup`) -/

section IsPPrimeGroup

/-- A group $G$ is a **periodic $p'$-group** (`PaperLib.Group.IsPPrimeGroup G p`) if every element
$g \in G$ has finite order coprime to $p$. -/
@[expose] def IsPPrimeGroup (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ g : G, IsOfFinOrder g ∧ (orderOf g).Coprime p

/-- Definitional unfolding of `PaperLib.Group.IsPPrimeGroup`. -/
theorem isPPrimeGroup_def (G : Type*) [Group G] (p : ℕ) :
    IsPPrimeGroup G p = (∀ g : G, IsOfFinOrder g ∧ (orderOf g).Coprime p) :=
  rfl

/-- Characterization of `PaperLib.Group.IsPPrimeGroup`. -/
@[grind =]
theorem isPPrimeGroup_iff {G : Type*} [Group G] {p : ℕ} :
    IsPPrimeGroup G p ↔ ∀ g : G, IsOfFinOrder g ∧ (orderOf g).Coprime p :=
  Iff.rfl

/-- Every periodic $p'$-group is torsion (`IsMulTorsion`). -/
theorem IsPPrimeGroup.isMulTorsion {G : Type*} [Group G] {p : ℕ} (hG : IsPPrimeGroup G p) :
    IsMulTorsion G := fun g ↦
  (hG g).1

/-- Every element of a periodic $p'$-group has multiplicative order coprime to $p$. -/
theorem IsPPrimeGroup.orderOf_coprime {G : Type*} [Group G] {p : ℕ} (hG : IsPPrimeGroup G p)
    (g : G) : (orderOf g).Coprime p :=
  (hG g).2

/-- In a periodic $p'$-group, $g^p = 1$ implies $g = 1$. -/
theorem IsPPrimeGroup.pow_eq_one_imp_eq_one {G : Type*} [Group G] {p : ℕ}
    (hG : IsPPrimeGroup G p) {g : G} (hg : g ^ p = 1) : g = 1 := by
  have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hg
  have h1 : orderOf g = 1 := by
    rw [← Nat.gcd_eq_left hdvd]
    exact (hG g).2
  exact orderOf_eq_one_iff.mp h1

/-- In a periodic $p'$-group, $g^{p^k} = 1$ for any $k \in \mathbb{N}$ implies $g = 1$. -/
theorem IsPPrimeGroup.prime_pow_eq_one_imp_eq_one {G : Type*} [Group G] {p : ℕ}
    (hG : IsPPrimeGroup G p) {g : G} {k : ℕ} (hg : g ^ (p ^ k) = 1) : g = 1 := by
  have hdvd : orderOf g ∣ p ^ k := orderOf_dvd_of_pow_eq_one hg
  have hcop : (orderOf g).Coprime (p ^ k) := (hG g).2.pow_right k
  have h1 : orderOf g = 1 := by
    rw [← Nat.gcd_eq_left hdvd]
    exact hcop
  exact orderOf_eq_one_iff.mp h1

/-- For a prime $p$, a group $G$ satisfies `PaperLib.Group.IsPPrimeGroup G p` if and only if $G$ is
torsion and has no non-identity elements satisfying $g^p = 1$. -/
theorem isPPrimeGroup_iff_isMulTorsion_and_no_prime_pow {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) :
    IsPPrimeGroup G p ↔ IsMulTorsion G ∧ ∀ g : G, g ^ p = 1 → g = 1 := by
  refine ⟨fun hG ↦ ⟨hG.isMulTorsion, fun _ hg ↦ hG.pow_eq_one_imp_eq_one hg⟩, ?_⟩
  rintro ⟨htors, hpow⟩ g
  refine ⟨htors g, (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm⟩
  have hord : orderOf (g ^ (orderOf g / p)) = p :=
    orderOf_pow_orderOf_div (htors g).orderOf_pos.ne' hdvd
  have hp' := pow_orderOf_eq_one (g ^ (orderOf g / p))
  rw [hord] at hp'
  have h1 : g ^ (orderOf g / p) = 1 := hpow _ hp'
  rw [h1, orderOf_one] at hord
  exact hp.ne_one hord.symm

/-- A group of bounded exponent dividing $q$ with $\gcd(q, p) = 1$ satisfies
`PaperLib.Group.IsPPrimeGroup G p`. -/
theorem isPPrimeGroup_of_hasExponentDividing {G : Type*} [Group G] {p q : ℕ}
    (hq : _root_.Group.HasExponentDividing G q) (hcop : q.Coprime p) : IsPPrimeGroup G p := fun g ↦
  ⟨hq.isMulTorsion g,
    hcop.coprime_dvd_left
      (orderOf_dvd_of_pow_eq_one ((_root_.Group.hasExponentDividing_iff.mp hq).2 g))⟩

/-- If $f : G \to H$ is an injective group homomorphism and $H$ is a periodic $p'$-group, then
$G$ is a periodic $p'$-group. -/
theorem IsPPrimeGroup.of_injective {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hH : IsPPrimeGroup H p) {f : G →* H} (hf : Function.Injective f) :
    IsPPrimeGroup G p := fun g ↦ by
  have hfin : IsOfFinOrder (f g) := (hH (f g)).1
  have hord : orderOf (f g) = orderOf g := orderOf_injective f hf g
  refine ⟨orderOf_pos_iff.mp (hord ▸ hfin.orderOf_pos), ?_⟩
  rw [← hord]
  exact (hH (f g)).2

/-- Every subgroup of a periodic $p'$-group is a periodic $p'$-group. -/
theorem IsPPrimeGroup.subgroup {G : Type*} [Group G] {p : ℕ} (hG : IsPPrimeGroup G p)
    (H : Subgroup G) : IsPPrimeGroup H p :=
  hG.of_injective (f := H.subtype) Subtype.coe_injective

/-- If $f : G \to H$ is a surjective group homomorphism and $G$ is a periodic $p'$-group, then
$H$ is a periodic $p'$-group. -/
theorem IsPPrimeGroup.of_surjective {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hG : IsPPrimeGroup G p) {f : G →* H} (hf : Function.Surjective f) :
    IsPPrimeGroup H p := fun h ↦ by
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨f.isOfFinOrder (hG g).1, (hG g).2.coprime_dvd_left (orderOf_map_dvd f g)⟩

/-- Every periodic $2'$-group is involution-free. -/
theorem IsPPrimeGroup.hasNoInvolutions_of_two {G : Type*} [Group G] (hG : IsPPrimeGroup G 2) :
    HasNoInvolutions G := fun _ hg ↦
  hG.pow_eq_one_imp_eq_one hg

/-- A group is a periodic $2'$-group if and only if it is torsion and involution-free. -/
theorem isPPrimeGroup_two_iff {G : Type*} [Group G] :
    IsPPrimeGroup G 2 ↔ IsMulTorsion G ∧ HasNoInvolutions G :=
  isPPrimeGroup_iff_isMulTorsion_and_no_prime_pow Nat.prime_two

/-- Positive `[Nontrivial]` witness: `Multiplicative (ZMod 3)` is a $2'$-group. -/
theorem isPPrimeGroup_multiplicative_zmod_three_two :
    IsPPrimeGroup (Multiplicative (ZMod 3)) 2 := by
  have hexp : _root_.Group.HasExponentDividing (Multiplicative (ZMod 3)) 3 :=
    _root_.Group.hasExponentDividing_iff.mpr ⟨by decide, fun x ↦ Multiplicative.toAdd.injective (by
      have h3 : ∀ a : ZMod 3, 3 • a = 0 := by decide
      simpa using h3 x.toAdd)⟩
  exact isPPrimeGroup_of_hasExponentDividing hexp (by decide)

/-- Negative `[Nontrivial]` witness: `Multiplicative (ZMod 2)` is not a $2'$-group. -/
theorem not_isPPrimeGroup_multiplicative_zmod_two_two :
    ¬ IsPPrimeGroup (Multiplicative (ZMod 2)) 2 := fun h ↦
  not_hasNoInvolutions_multiplicative_zmod_two h.hasNoInvolutions_of_two

/-- Negative `[Nontrivial]` witness: the torsion-free group `Multiplicative ℤ` fails
`PaperLib.Group.IsPPrimeGroup` for every $p \in \mathbb{N}$ (even though it has no involutions). -/
theorem not_isPPrimeGroup_multiplicative_int (p : ℕ) :
    ¬ IsPPrimeGroup (Multiplicative ℤ) p := fun h ↦
  _root_.Group.not_isMulTorsion_multiplicative_int h.isMulTorsion

end IsPPrimeGroup

end Group

namespace MulAut

open _root_.MulAut

/-! ### 3. Splitting Automorphisms (`PaperLib.MulAut.IsSplitting`) and Inner Conjugation -/

section IsSplitting

variable {G H : Type*} [Group G] [Group H]

/-- An automorphism $\varphi \in \mathrm{Aut}(G)$ is a **splitting automorphism** of period $p$
(`PaperLib.MulAut.IsSplitting φ p`) if $\varphi^p = 1$ and $\prod_{k = 0}^{p - 1} \varphi^k(g) = 1$
for every $g \in G$. -/
@[expose] def IsSplitting (φ : _root_.MulAut G) (p : ℕ) : Prop :=
  φ ^ p = 1 ∧ ∀ g : G, ((List.range p).map fun k ↦ (φ ^ k) g).prod = 1

/-- Definitional unfolding of `PaperLib.MulAut.IsSplitting`. -/
theorem isSplitting_def (φ : _root_.MulAut G) (p : ℕ) :
    IsSplitting φ p =
      (φ ^ p = 1 ∧ ∀ g : G, ((List.range p).map fun k ↦ (φ ^ k) g).prod = 1) :=
  rfl

/-- Characterization of `PaperLib.MulAut.IsSplitting`. -/
@[grind =]
theorem isSplitting_iff {φ : _root_.MulAut G} {p : ℕ} :
    IsSplitting φ p ↔ φ ^ p = 1 ∧ ∀ g : G, ((List.range p).map fun k ↦ (φ ^ k) g).prod = 1 :=
  Iff.rfl

/-- A splitting automorphism of period $p$ satisfies $\varphi^p = 1$. -/
theorem IsSplitting.pow_eq_one {φ : _root_.MulAut G} {p : ℕ} (hφ : IsSplitting φ p) :
    φ ^ p = 1 :=
  hφ.1

/-- For a splitting automorphism $\varphi$ of period $p$ and any $g \in G$, the orbit product
$\prod_{k = 0}^{p - 1} \varphi^k(g)$ equals $1$. -/
theorem IsSplitting.listProd_eq_one {φ : _root_.MulAut G} {p : ℕ} (hφ : IsSplitting φ p) (g : G) :
    ((List.range p).map fun k ↦ (φ ^ k) g).prod = 1 :=
  hφ.2 g

/-- Reversing the order of factors via inversion relates the orbit product to `MulAut.partialShift`:
$\prod_{k = 0}^{m - 1} \varphi^k(g) = \sigma_{\varphi, m}(g^{-1})^{-1}$ for all $m \in \mathbb{N}$
and $g \in G$. -/
theorem listProd_pow_eq_inv_partialShift (φ : _root_.MulAut G) (m : ℕ) (g : G) :
    ((List.range m).map fun k ↦ (φ ^ k) g).prod = (φ.partialShift m g⁻¹)⁻¹ := by
  induction m with
  | zero => simp [partialShift_zero]
  | succ m ih =>
    rw [List.prod_range_succ, ih, partialShift_succ, mul_inv_rev, map_inv, inv_inv]

/-- An automorphism $\varphi \in \mathrm{Aut}(G)$ is a splitting automorphism of period $p$ if and
only if $\varphi^p = 1$ and $\sigma_{\varphi, p}(g) = 1$ for every $g \in G$. -/
theorem isSplitting_iff_partialShift_eq_one (φ : _root_.MulAut G) (p : ℕ) :
    IsSplitting φ p ↔ φ ^ p = 1 ∧ ∀ g : G, φ.partialShift p g = 1 := by
  rw [isSplitting_iff]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · have hg := h g⁻¹
    rwa [listProd_pow_eq_inv_partialShift, inv_inv, inv_eq_one] at hg
  · rw [listProd_pow_eq_inv_partialShift, h g⁻¹, inv_one]

/-- Transporting a splitting automorphism along a group isomorphism $e : G \simeq^* H$ yields a
splitting automorphism `MulAut.congr e φ` of the same period. -/
theorem IsSplitting.congr {φ : _root_.MulAut G} {p : ℕ} (hφ : IsSplitting φ p) (e : G ≃* H) :
    IsSplitting (_root_.MulAut.congr e φ) p := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← map_pow, hφ.pow_eq_one, map_one]
  · obtain ⟨g, rfl⟩ := e.surjective h
    have hmap :
        ((List.range p).map fun k ↦ ((_root_.MulAut.congr e φ) ^ k) (e g)) =
          ((List.range p).map fun k ↦ (φ ^ k) g).map e := by
      rw [List.map_map]
      refine List.map_congr_left fun k _ ↦ ?_
      rw [← map_pow (_root_.MulAut.congr e) φ k]
      simp [_root_.MulAut.congr_apply]
    rw [hmap, ← map_list_prod e, hφ.listProd_eq_one g, map_one]

/-- Conjugation along a group isomorphism $e : G \simeq^* H$ preserves
`PaperLib.MulAut.IsSplitting`. -/
theorem isSplitting_congr_iff (e : G ≃* H) (φ : _root_.MulAut G) (p : ℕ) :
    IsSplitting (_root_.MulAut.congr e φ) p ↔ IsSplitting φ p :=
  ⟨fun h ↦ by
    have h' := h.congr e.symm
    have heq : _root_.MulAut.congr e.symm (_root_.MulAut.congr e φ) = φ := by
      ext g
      simp [_root_.MulAut.congr_apply]
    rwa [heq] at h',
    fun h ↦ h.congr e⟩

private lemma pow_apply_eq_iterate (φ : _root_.MulAut G) (k : ℕ) (g : G) :
    (φ ^ k) g = (φ : G →* G)^[k] g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, _root_.MulAut.mul_apply, Function.iterate_succ_apply, ← ih]
    rfl

/-- Every fixed-point-free automorphism $\varphi \in \mathrm{Aut}(G)$ of a finite group $G$
satisfying $\varphi^p = 1$ is a splitting automorphism of period $p$. -/
theorem IsSplitting.of_fixedPointFree_finite [Finite G] {φ : _root_.MulAut G} {p : ℕ}
    (hφ : MonoidHom.FixedPointFree (φ : G →* G)) (hpow : φ ^ p = 1) :
    IsSplitting φ p := by
  refine ⟨hpow, fun g ↦ ?_⟩
  have hiter : (⇑(φ : G →* G))^[p] = _root_.id := by
    ext x
    rw [← pow_apply_eq_iterate, hpow, _root_.MulAut.one_apply, _root_.id]
  have hprod := hφ.prod_pow_eq_one hiter g
  simpa only [pow_apply_eq_iterate] using hprod

/-- If $\varphi$ is a splitting automorphism of period $p$ on $G$ and $g^p = 1$ implies $g = 1$
in $G$, then $\varphi$ is fixed-point-free. -/
theorem IsSplitting.fixedPointFree_of_pow_eq_one_imp {φ : _root_.MulAut G} {p : ℕ}
    (hφ : IsSplitting φ p) (hpow : ∀ g : G, g ^ p = 1 → g = 1) :
    MonoidHom.FixedPointFree (φ : G →* G) := by
  intro g hg
  have hfix1 : φ g = g := hg
  have hfix : ∀ k : ℕ, (φ ^ k) g = g := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, _root_.MulAut.mul_apply, hfix1, ih]
  have hprod := hφ.listProd_eq_one g
  have hrep : ((List.range p).map fun k ↦ (φ ^ k) g) = List.replicate p g := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [hfix i]
  rw [hrep, List.prod_replicate] at hprod
  exact hpow g hprod

/-- Every splitting automorphism of period $p$ on a periodic $p'$-group is fixed-point-free. -/
theorem IsSplitting.fixedPointFree_of_isPPrimeGroup {φ : _root_.MulAut G} {p : ℕ}
    (hG : PaperLib.Group.IsPPrimeGroup G p) (hφ : IsSplitting φ p) :
    MonoidHom.FixedPointFree (φ : G →* G) :=
  hφ.fixedPointFree_of_pow_eq_one_imp fun _ hg ↦ hG.pow_eq_one_imp_eq_one hg

/-- On a finite periodic $p'$-group $G$, an automorphism $\varphi \in \mathrm{Aut}(G)$ with
$\varphi^p = 1$ is splitting of period $p$ if and only if it is fixed-point-free. -/
theorem isSplitting_iff_fixedPointFree_of_finite_of_isPPrimeGroup [Finite G]
    {φ : _root_.MulAut G} {p : ℕ} (hG : PaperLib.Group.IsPPrimeGroup G p) (hpow : φ ^ p = 1) :
    IsSplitting φ p ↔ MonoidHom.FixedPointFree (φ : G →* G) :=
  ⟨fun h ↦ h.fixedPointFree_of_pow_eq_one_imp fun _ hg ↦ hG.pow_eq_one_imp_eq_one hg,
    fun h ↦ IsSplitting.of_fixedPointFree_finite h hpow⟩

end IsSplitting

/-! ### 4. Inner Conjugation Powers, Splitting Sufficiency, and Normal Subgroup Obstructions -/

section InnerConjugation

variable {G : Type*} [Group G]

/-- Natural-number power evaluation for right conjugation:
`((MulAut.conj a⁻¹) ^ k) g = (a ^ k)⁻¹ * g * a ^ k`. -/
lemma conjInv_natPow_apply (a g : G) (k : ℕ) :
    ((conj a⁻¹) ^ k) g = (a ^ k)⁻¹ * g * a ^ k := by
  rw [← map_pow, inv_pow, conj_apply, inv_inv]

/-- Integer-cast power evaluation for right conjugation:
`((MulAut.conj a⁻¹) ^ k) g = a ^ (-(k : ℤ)) * g * a ^ (k : ℤ)`. -/
lemma conjInv_pow_apply (a g : G) (k : ℕ) :
    ((conj a⁻¹) ^ k) g = a ^ (-(k : ℤ)) * g * a ^ (k : ℤ) := by
  rw [conjInv_natPow_apply, zpow_neg, zpow_natCast]

/-- Integer power evaluation for right conjugation:
`((MulAut.conj a⁻¹) ^ k) g = a ^ (-k) * g * a ^ k`. -/
lemma conjInv_zpow_apply (a g : G) (k : ℤ) :
    ((conj a⁻¹) ^ k) g = a ^ (-k) * g * a ^ k := by
  rw [← map_zpow, inv_zpow, ← zpow_neg, conj_apply, ← zpow_neg, neg_neg]

/-- Telescoping orbit product formula for right conjugation `MulAut.conj a⁻¹`:
$\prod_{k = 0}^{m - 1} \mathrm{conj}(a^{-1})^k(g) = (g a^{-1})^m a^m$. -/
theorem listProd_conjInv_pow (a g : G) (m : ℕ) :
    ((List.range m).map fun k ↦ ((conj a⁻¹) ^ k) g).prod = (g * a⁻¹) ^ m * a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.prod_range_succ, ih, conjInv_natPow_apply, pow_succ (g * a⁻¹) m, pow_succ' a m]
    group

/-- If $G$ has exponent dividing $p$, then every right inner conjugation `MulAut.conj a⁻¹` is a
splitting automorphism of period $p$. -/
theorem isSplitting_conjInv_of_hasExponentDividing {p : ℕ}
    (hp : _root_.Group.HasExponentDividing G p) (a : G) : IsSplitting (conj a⁻¹) p := by
  have hexp := (_root_.Group.hasExponentDividing_iff.mp hp).2
  refine ⟨?_, fun g ↦ ?_⟩
  · rw [← map_pow, inv_pow, hexp a, inv_one, map_one]
  · rw [listProd_conjInv_pow, hexp (g * a⁻¹), hexp a, mul_one]

/-- Iterating `MulAut.conjNormal a : MulAut H` on a normal subgroup $H \trianglelefteq G$ agrees
with iterating `MulAut.conj a` in $G$ upon coercion to $G$. -/
lemma coe_conjNormal_pow_apply {H : Subgroup G} [H.Normal] (a : G) (k : ℕ) (b : H) :
    (((conjNormal a : _root_.MulAut H) ^ k) b : G) = ((conj a) ^ k) (b : G) := by
  rw [← map_pow, ← map_pow, conjNormal_apply, conj_apply]

/-- Obstruction to normal-subgroup splitting by conjugation: if $H \trianglelefteq G$, $a^p = 1$,
and $((b : G) \cdot a^{-1})^p \neq 1$ for some $b \in H$, then `MulAut.conjNormal a⁻¹` is not
a splitting automorphism of $H$ of period $p$. -/
theorem not_isSplitting_conjNormal_of_pow_ne_one {H : Subgroup G} [H.Normal] {p : ℕ}
    (a : G) (ha : a ^ p = 1) (b : H) (hb : ((b : G) * a⁻¹) ^ p ≠ 1) :
    ¬ IsSplitting (conjNormal a⁻¹ : _root_.MulAut H) p := by
  intro hsplit
  have hprod :
      ((List.range p).map fun k ↦ ((conjNormal a⁻¹ : _root_.MulAut H) ^ k) b).prod = 1 :=
    hsplit.listProd_eq_one b
  have hcoe := congrArg H.subtype hprod
  rw [map_list_prod, List.map_map, map_one] at hcoe
  have hlist :
      ((List.range p).map (H.subtype ∘ fun k ↦ ((conjNormal a⁻¹ : _root_.MulAut H) ^ k) b)) =
        (List.range p).map fun k ↦ ((conj a⁻¹) ^ k) (b : G) :=
    List.map_congr_left fun k _ ↦ coe_conjNormal_pow_apply a⁻¹ k b
  rw [hlist, listProd_conjInv_pow, ha, mul_one] at hcoe
  exact hb hcoe

end InnerConjugation

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` finite witness: on `Multiplicative (ZMod 3)`, the inversion
automorphism `MulEquiv.inv (Multiplicative (ZMod 3))` is fixed-point-free of order $2$ and is a
splitting automorphism of period $2$. -/
theorem isSplitting_inv_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      MonoidHom.FixedPointFree
        (MulEquiv.inv (Multiplicative (ZMod 3)) :
          Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)) ∧
      orderOf (MulEquiv.inv (Multiplicative (ZMod 3))) = 2 ∧
      IsSplitting (MulEquiv.inv (Multiplicative (ZMod 3))) 2 := by
  let φ : _root_.MulAut (Multiplicative (ZMod 3)) := MulEquiv.inv (Multiplicative (ZMod 3))
  have hnt : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hsq : φ ^ 2 = 1 := by
    ext x
    change (x⁻¹)⁻¹ = x
    exact inv_inv x
  have hne : φ ≠ 1 := by
    intro h
    have hx := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
    have h0 : (-1 : ZMod 3) = 1 := Multiplicative.ofAdd.injective hx
    revert h0
    decide
  have hord : orderOf φ = 2 := orderOf_eq_prime hsq hne
  have hfpf :
      MonoidHom.FixedPointFree
        (φ : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)) := by
    intro g hg
    have hinv : g⁻¹ = g := hg
    have hsqg : g ^ 2 = 1 := by
      calc g ^ 2 = g * g := sq g
        _ = g * g⁻¹ := by nth_rw 2 [← hinv]
        _ = 1 := mul_inv_cancel g
    exact PaperLib.Group.isPPrimeGroup_multiplicative_zmod_three_two.hasNoInvolutions_of_two g hsqg
  exact ⟨hnt, hfpf, hord, IsSplitting.of_fixedPointFree_finite hfpf hsq⟩

/-- Negative `[Nontrivial]` witness: on `Multiplicative (ZMod 3)`, the identity automorphism
satisfies $1^2 = 1$ yet fails `PaperLib.MulAut.IsSplitting` of period $2$. -/
theorem not_isSplitting_one_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      ¬ IsSplitting (1 : _root_.MulAut (Multiplicative (ZMod 3))) 2 := by
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩, fun h ↦ ?_⟩
  have hfpf := h.fixedPointFree_of_isPPrimeGroup
    PaperLib.Group.isPPrimeGroup_multiplicative_zmod_three_two
  have h1 : Multiplicative.ofAdd (1 : ZMod 3) = 1 := hfpf _ rfl
  have h0 : (1 : ZMod 3) = 0 := Multiplicative.ofAdd.injective h1
  revert h0
  decide

/-- Sharpness witness showing the $p'$-group hypothesis cannot be omitted from
`PaperLib.MulAut.IsSplitting.fixedPointFree_of_isPPrimeGroup`: on the $2$-group
`Multiplicative (ZMod 2)`, the identity automorphism is splitting of period $2$ yet not
fixed-point-free. -/
theorem isSplitting_one_multiplicative_zmod_two_not_fixedPointFree :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      IsSplitting (1 : _root_.MulAut (Multiplicative (ZMod 2))) 2 ∧
      ¬ MonoidHom.FixedPointFree
        ((1 : _root_.MulAut (Multiplicative (ZMod 2))) :
          Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) := by
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩, ⟨rfl, fun g ↦ ?_⟩, ?_⟩
  · have h2 : g ^ 2 = 1 := Multiplicative.toAdd.injective (by
      have h : ∀ a : ZMod 2, 2 • a = 0 := by decide
      simpa using h g.toAdd)
    simpa [List.range_succ, sq] using h2
  · intro hfpf
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := hfpf _ rfl
    have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
    revert h0
    decide

/-- Concrete non-abelian witness for `PaperLib.MulAut.not_isSplitting_conjNormal_of_pow_ne_one`: in
$\mathrm{Sym}(3)$, conjugation by the transposition $(0\;1)$ fails `PaperLib.MulAut.IsSplitting` of
period $2$ on the top normal subgroup $\top \trianglelefteq \mathrm{Sym}(3)$. -/
theorem not_isSplitting_conjNormal_swap_perm_fin_three :
    Nontrivial (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧
      ¬ IsSplitting (conjNormal (Equiv.swap (0 : Fin 3) 1)⁻¹ :
        _root_.MulAut (⊤ : Subgroup (Equiv.Perm (Fin 3)))) 2 := by
  refine ⟨⟨⟨1, ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩, fun h ↦ ?_⟩⟩, ?_⟩
  · have h0 :=
      congrArg (fun x : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ↦ (x : Equiv.Perm (Fin 3)) 0) h
    simp at h0
  · refine not_isSplitting_conjNormal_of_pow_ne_one (Equiv.swap (0 : Fin 3) 1)
      (by rw [sq, Equiv.swap_mul_self]) ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ fun h ↦ ?_
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    simp [sq, Equiv.swap_apply_def] at h0

end Witnesses

end MulAut

end PaperLib
