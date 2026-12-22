module

public import TauCeti.GroupTheory.FiniteGroupClass

import Mathlib.Data.SetLike.Fintype

/-!
# Torsion $\pi$-Groups, $\pi$-Cores, and Hall Subgroup Definitions

Foundational definitions and closure properties for torsion $\pi$-groups (`IsPiGroup`), the
characteristic $\pi$-core $O_\pi(G)$ (`Subgroup.piCore`), the `TauCeti.FiniteGroupClass` of finite
$\pi$-groups (`TauCeti.finiteGroupClassPi`), and general/$\pi$-Hall subgroup predicates
(`Subgroup.IsHallSubgroup`, `Subgroup.IsHallPiSubgroup`).

## Main declarations

- `IsPiGroup`: a group $G$ in which every element has finite order with all prime divisors in $\pi$.
- `Subgroup.piCore`: the $\pi$-core $O_\pi(G)$, defined as the join of all normal $\pi$-subgroups of
  $G$, together with its `Characteristic` and `Normal` instances and `MulEquiv.map_piCore`.
- `Subgroup.IsHallSubgroup`: a finite subgroup $H \le G$ of finite index whose cardinality is
  coprime to its index.
- `Subgroup.IsHallPiSubgroup`: a $\pi$-subgroup $H \le G$ of finite index whose index is not
  divisible by any prime in $\pi$.
- `TauCeti.finiteGroupClassPi`: the `TauCeti.FiniteGroupClass` of finite $\pi$-groups.
- `Subgroup.isPiGroup_piCore`, `Subgroup.le_piCore_iff_of_normal`,
  `Subgroup.piCore_quotient_piCore_eq_bot`: finite $\pi$-core characterization and idempotence.

## References

* L. A. Kurdachenko, O. O. Pypka, M. M. Semko, *Leibniz rings: some basic and structural
  results*, arXiv:2508.17319 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

/-! ### 1. Torsion $\pi$-groups, $\pi$-cores, and Hall subgroups -/

section Defs

variable {π σ : Set ℕ} {G H : Type*} [Group G] [Group H]

variable (π G) in
/-- A group $G$ is a *(torsion) $\pi$-group* (`IsPiGroup π G`) for a set of natural numbers $\pi$
if every element $g \in G$ has finite order and every prime divisor of $\mathrm{orderOf}(g)$ belongs
to $\pi$. -/
def IsPiGroup : Prop :=
  ∀ g : G, IsOfFinOrder g ∧ ∀ p : ℕ, p.Prime → p ∣ orderOf g → p ∈ π

variable (π G) in
/-- Definitional expansion of `IsPiGroup`. -/
theorem isPiGroup_def :
    IsPiGroup π G = ∀ g : G, IsOfFinOrder g ∧ ∀ p : ℕ, p.Prime → p ∣ orderOf g → p ∈ π :=
  rfl

/-- Elementwise order characterization of `IsPiGroup`. -/
@[grind =]
theorem isPiGroup_iff :
    IsPiGroup π G ↔ ∀ g : G, IsOfFinOrder g ∧ ∀ p : ℕ, p.Prime → p ∣ orderOf g → p ∈ π :=
  Iff.rfl

/-- Every element of a $\pi$-group has finite order. -/
theorem IsPiGroup.isOfFinOrder (hG : IsPiGroup π G) (g : G) : IsOfFinOrder g :=
  (hG g).1

/-- Every prime divisor of the order of an element of a $\pi$-group belongs to $\pi$. -/
theorem IsPiGroup.mem_of_prime_dvd_orderOf (hG : IsPiGroup π G) {g : G} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ orderOf g) : p ∈ π :=
  (hG g).2 p hp hdvd

/-- Monotonicity of `IsPiGroup` in the set $\pi$. -/
theorem IsPiGroup.mono (hπσ : π ⊆ σ) (hG : IsPiGroup π G) : IsPiGroup σ G :=
  fun g ↦ ⟨(hG g).1, fun p hp hdvd ↦ hπσ ((hG g).2 p hp hdvd)⟩

variable (π G) in
/-- Every subsingleton group is a $\pi$-group for any set $\pi$. -/
theorem IsPiGroup.of_subsingleton [Subsingleton G] :
    IsPiGroup π G := by
  intro g
  have hg : g = 1 := Subsingleton.elim g 1
  subst hg
  exact ⟨IsOfFinOrder.one, fun p hp hdvd ↦
    (hp.not_dvd_one ((orderOf_one (G := G)) ▸ hdvd)).elim⟩

variable (π G) in
/-- The trivial subgroup $\bot \le G$ is a $\pi$-group for any $\pi$. -/
theorem IsPiGroup.of_bot : IsPiGroup π (⊥ : Subgroup G) :=
  IsPiGroup.of_subsingleton π (⊥ : Subgroup G)

/-- Pullback of `IsPiGroup` along an injective group homomorphism. -/
theorem IsPiGroup.of_injective (hG : IsPiGroup π G) (f : H →* G) (hf : Function.Injective f) :
    IsPiGroup π H := by
  intro x
  obtain ⟨hfin, hmem⟩ := hG (f x)
  have hord : orderOf (f x) = orderOf x := orderOf_injective f hf x
  rw [← orderOf_pos_iff] at hfin ⊢
  exact ⟨hord ▸ hfin, fun p hp hdvd ↦ hmem p hp (hord.symm ▸ hdvd)⟩

/-- Every subgroup of a $\pi$-group is a $\pi$-group. -/
theorem IsPiGroup.to_subgroup (hG : IsPiGroup π G) (L : Subgroup G) : IsPiGroup π L :=
  hG.of_injective L.subtype L.subtype_injective

/-- Restriction of `IsPiGroup` along a subgroup inclusion $L_1 \le L_2$. -/
theorem IsPiGroup.to_le {L₁ L₂ : Subgroup G} (hL₂ : IsPiGroup π L₂) (hle : L₁ ≤ L₂) :
    IsPiGroup π L₁ :=
  hL₂.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- Pushforward of `IsPiGroup` along a surjective group homomorphism. -/
theorem IsPiGroup.of_surjective (hG : IsPiGroup π G) (f : G →* H) (hf : Function.Surjective f) :
    IsPiGroup π H := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨hfin, hmem⟩ := hG x
  have hdvd_ord : orderOf (f x) ∣ orderOf x := orderOf_map_dvd f x
  exact ⟨f.isOfFinOrder hfin, fun p hp hdvd ↦ hmem p hp (hdvd.trans hdvd_ord)⟩

/-- Image of a $\pi$-subgroup under a group homomorphism is a $\pi$-subgroup. -/
theorem IsPiGroup.map {L : Subgroup G} (hL : IsPiGroup π L) (f : G →* H) :
    IsPiGroup π (L.map f) := by
  rw [← L.range_subtype, MonoidHom.map_range]
  exact hL.of_surjective (f.domRestrict L).rangeRestrict (f.domRestrict L).rangeRestrict_surjective

/-- Every quotient of a $\pi$-group by a normal subgroup is a $\pi$-group. -/
theorem IsPiGroup.to_quotient (hG : IsPiGroup π G) (N : Subgroup G) [N.Normal] :
    IsPiGroup π (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Transport of `IsPiGroup` across a multiplicative equivalence. -/
theorem IsPiGroup.of_equiv (hG : IsPiGroup π G) (e : G ≃* H) : IsPiGroup π H :=
  hG.of_surjective e.toMonoidHom e.surjective

/-- Multiplicative equivalences preserve `IsPiGroup`. -/
theorem MulEquiv.isPiGroup_congr (e : G ≃* H) : IsPiGroup π G ↔ IsPiGroup π H :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end Defs

namespace Subgroup

section PiCore

variable {π : Set ℕ} {G H : Type*} [Group G] [Group H]

variable (π G) in
/-- The *$\pi$-core* $O_\pi(G)$ (`Subgroup.piCore π G`) is the join of all normal $\pi$-subgroups
of $G$. -/
def piCore : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPiGroup π N}

variable (π G) in
/-- Definitional expansion of `Subgroup.piCore`. -/
theorem piCore_def :
    piCore π G = sSup {N : Subgroup G | N.Normal ∧ IsPiGroup π N} :=
  rfl

/-- Every normal $\pi$-subgroup of $G$ is contained in $O_\pi(G)$. -/
theorem le_piCore_of_isPiGroup {N : Subgroup G} [hN : N.Normal] (hπ : IsPiGroup π N) :
    N ≤ piCore π G :=
  le_sSup ⟨hN, hπ⟩

private lemma map_piCore_le (e : G ≃* H) (π : Set ℕ) :
    (piCore π G).map e.toMonoidHom ≤ piCore π H := by
  rw [map_le_iff_le_comap, piCore_def, sSup_le_iff]
  rintro N ⟨hNnorm, hNπ⟩
  rw [← map_le_iff_le_comap]
  exact le_sSup ⟨hNnorm.map e.toMonoidHom e.surjective, hNπ.map e.toMonoidHom⟩

end PiCore

end Subgroup

namespace MulEquiv

/-- Group isomorphisms transport the $\pi$-core: $e(O_\pi(G)) = O_\pi(H)$. -/
theorem map_piCore {G H : Type*} [Group G] [Group H] (e : G ≃* H) (π : Set ℕ) :
    (Subgroup.piCore π G).map e.toMonoidHom = Subgroup.piCore π H := by
  refine le_antisymm (Subgroup.map_piCore_le e π) ?_
  have hsymm := Subgroup.map_piCore_le e.symm π
  rw [Subgroup.map_le_iff_le_comap] at hsymm
  refine hsymm.trans ?_
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  exact Subgroup.mem_map.mpr ⟨x, by simpa using hy, rfl⟩

end MulEquiv

namespace Subgroup

section PiCore

variable {π : Set ℕ} {G H : Type*} [Group G] [Group H]

variable (π G) in
/-- `piCore π G` is a characteristic subgroup of $G$. -/
instance instCharacteristicPiCore :
    (piCore π G).Characteristic := by
  rw [characteristic_iff_map_eq]
  intro ϕ
  exact ϕ.map_piCore π

variable (π G) in
/-- `piCore π G` is a normal subgroup of $G$. -/
instance instNormalPiCore : (piCore π G).Normal :=
  inferInstance

end PiCore

section HallDefs

variable {π : Set ℕ} {G : Type*} [Group G]

/-- A subgroup $H \le G$ is a *Hall subgroup* (`Subgroup.IsHallSubgroup H`) if both $|H|$ and
$[G : H]$ are finite (`Nat.card H ≠ 0` and `H.index ≠ 0`) and `(Nat.card H).Coprime H.index`. -/
def IsHallSubgroup (H : Subgroup G) : Prop :=
  Nat.card H ≠ 0 ∧ H.index ≠ 0 ∧ (Nat.card H).Coprime H.index

/-- Definitional expansion of `Subgroup.IsHallSubgroup`. -/
theorem isHallSubgroup_def (H : Subgroup G) :
    H.IsHallSubgroup = (Nat.card H ≠ 0 ∧ H.index ≠ 0 ∧ (Nat.card H).Coprime H.index) :=
  rfl

/-- Logical characterization of `Subgroup.IsHallSubgroup`. -/
@[grind =]
theorem isHallSubgroup_iff {H : Subgroup G} :
    H.IsHallSubgroup ↔ Nat.card H ≠ 0 ∧ H.index ≠ 0 ∧ (Nat.card H).Coprime H.index :=
  Iff.rfl

/-- In a finite group $G$, `H.IsHallSubgroup` reduces to `(Nat.card H).Coprime H.index`. -/
theorem isHallSubgroup_iff_of_finite [Finite G] {H : Subgroup G} :
    H.IsHallSubgroup ↔ (Nat.card H).Coprime H.index :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨Nat.card_pos.ne', H.index_ne_zero_of_finite, h⟩⟩

/-- A subgroup $H \le G$ is a *Hall $\pi$-subgroup* (`Subgroup.IsHallPiSubgroup π H`) if $H$ is a
torsion $\pi$-group of finite index (`H.index ≠ 0`) and no prime in $\pi$ divides $[G : H]$. -/
def IsHallPiSubgroup (π : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiGroup π H ∧ H.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ H.index

/-- Definitional expansion of `Subgroup.IsHallPiSubgroup`. -/
theorem isHallPiSubgroup_def (π : Set ℕ) (H : Subgroup G) :
    H.IsHallPiSubgroup π =
      (IsPiGroup π H ∧ H.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ H.index) :=
  rfl

/-- Logical characterization of `Subgroup.IsHallPiSubgroup`. -/
@[grind =]
theorem isHallPiSubgroup_iff {π : Set ℕ} {H : Subgroup G} :
    H.IsHallPiSubgroup π ↔
      IsPiGroup π H ∧ H.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ H.index :=
  Iff.rfl

/-- In a finite group $G$, `H.IsHallPiSubgroup π` reduces to `IsPiGroup π H` and $\pi'$-index. -/
theorem isHallPiSubgroup_iff_of_finite [Finite G] {π : Set ℕ} {H : Subgroup G} :
    H.IsHallPiSubgroup π ↔ IsPiGroup π H ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ H.index :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, H.index_ne_zero_of_finite, h₂⟩⟩

end HallDefs

end Subgroup

/-! ### 2. Closure properties and `TauCeti.FiniteGroupClass` -/

section ClosureProperties

variable {π σ : Set ℕ} {G H : Type*} [Group G] [Group H]

/-- For a prime $p$, being a $\{p\}$-group is equivalent to being a $p$-group (`IsPGroup p G`). -/
theorem isPiGroup_singleton_iff_isPGroup {p : ℕ} [hp : Fact p.Prime] :
    IsPiGroup {p} G ↔ IsPGroup p G := by
  rw [isPiGroup_iff, IsPGroup.iff_orderOf]
  refine forall_congr' fun g ↦ ⟨fun ⟨hfin, hmem⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hpos : 0 < orderOf g := orderOf_pos_iff.mpr hfin
    refine ⟨(orderOf g).factorization p, ?_⟩
    by_cases h1 : orderOf g = 1
    · simp [h1]
    · refine Nat.dvd_antisymm ?_ (Nat.ordProj_dvd (orderOf g) p)
      rw [← Nat.factorization_le_iff_dvd hpos.ne' (pow_ne_zero _ hp.out.ne_zero)]
      intro q
      by_cases hqp : q = p
      · subst hqp
        simp [hp.out]
      · by_cases hq : q.Prime
        · have hndvd : ¬ q ∣ orderOf g := fun hdvd ↦ hqp (hmem q hq hdvd)
          simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  · refine ⟨orderOf_pos_iff.mp (hk ▸ pow_pos hp.out.pos k), fun q hq hdvd ↦ ?_⟩
    rw [hk] at hdvd
    exact Set.mem_singleton_iff.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hdvd))

/-- Being an $\emptyset$-group is equivalent to being a subsingleton group. -/
theorem isPiGroup_empty_iff_subsingleton :
    IsPiGroup (∅ : Set ℕ) G ↔ Subsingleton G := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 1 fun g ↦ ?_, fun _ ↦ IsPiGroup.of_subsingleton ∅ G⟩
  obtain ⟨_, hmem⟩ := h g
  by_contra hg
  have h1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
  have hp : (orderOf g).minFac.Prime := Nat.minFac_prime h1
  exact hmem (orderOf g).minFac hp (Nat.minFac_dvd (orderOf g))

/-- Every group is a `Set.univ`-group if and only if every element has finite order. -/
theorem isPiGroup_univ_iff :
    IsPiGroup Set.univ G ↔ ∀ g : G, IsOfFinOrder g := by
  simp [isPiGroup_iff]

/-- For a finite group $G$, `IsPiGroup π G` holds if and only if every prime dividing `Nat.card G`
belongs to $\pi$. -/
theorem isPiGroup_iff_prime_dvd_card [Finite G] :
    IsPiGroup π G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π := by
  refine ⟨fun hG p hp hdvd ↦ ?_, fun hcard g ↦ ⟨isOfFinOrder_of_finite g, fun p hp hdvd ↦
    hcard p hp (hdvd.trans (orderOf_dvd_natCard g))⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
  exact hG.mem_of_prime_dvd_orderOf hp (g := g) (by rw [hg])

/-- Extension closure: if $N \trianglelefteq G$ and $G / N$ are $\pi$-groups, then $G$ is a
$\pi$-group. -/
theorem IsPiGroup.of_subgroup_of_quotient {N : Subgroup G} [N.Normal]
    (hN : IsPiGroup π N) (hQ : IsPiGroup π (G ⧸ N)) : IsPiGroup π G := by
  intro g
  obtain ⟨hq_fin, hq_mem⟩ := hQ (QuotientGroup.mk' N g)
  let m := orderOf (QuotientGroup.mk' N g)
  have hm_pos : 0 < m := orderOf_pos_iff.mpr hq_fin
  have hgm_mem : g ^ m ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
    exact pow_orderOf_eq_one (QuotientGroup.mk' N g)
  let x : N := ⟨g ^ m, hgm_mem⟩
  obtain ⟨hx_fin, hx_mem⟩ := hN x
  let k := orderOf x
  have hk_pos : 0 < k := orderOf_pos_iff.mpr hx_fin
  have hgmk : g ^ (m * k) = 1 := by
    rw [pow_mul]
    exact congrArg Subtype.val (pow_orderOf_eq_one x)
  have hfin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m * k, Nat.mul_pos hm_pos hk_pos, hgmk⟩
  refine ⟨hfin, fun p hp hdvd ↦ ?_⟩
  have hdvd_mk : orderOf g ∣ m * k := orderOf_dvd_of_pow_eq_one hgmk
  rcases hp.dvd_mul.mp (hdvd.trans hdvd_mk) with hpm | hpk
  · exact hq_mem p hp hpm
  · exact hx_mem p hp hpk

/-- Binary direct product of $\pi$-groups is a $\pi$-group. -/
theorem IsPiGroup.prod (hG : IsPiGroup π G) (hH : IsPiGroup π H) :
    IsPiGroup π (G × H) := by
  rintro ⟨g, h⟩
  obtain ⟨hg_fin, hg_mem⟩ := hG g
  obtain ⟨hh_fin, hh_mem⟩ := hH h
  have hpos : 0 < orderOf (g, h) := by
    rw [Prod.orderOf_mk]
    exact Nat.lcm_pos (orderOf_pos_iff.mpr hg_fin) (orderOf_pos_iff.mpr hh_fin)
  refine ⟨orderOf_pos_iff.mp hpos, fun p hp hdvd ↦ ?_⟩
  rw [Prod.orderOf_mk] at hdvd
  rcases hp.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul _ _)) with hpg | hph
  · exact hg_mem p hp hpg
  · exact hh_mem p hp hph

/-- Finite indexed product of $\pi$-groups is a $\pi$-group. -/
theorem IsPiGroup.pi {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Group (K i)]
    (hK : ∀ i, IsPiGroup π (K i)) : IsPiGroup π (∀ i, K i) := by
  have key : ∀ (n : ℕ) (L : Fin n → Type _) [∀ i, Group (L i)],
      (∀ i, IsPiGroup π (L i)) → IsPiGroup π (∀ i, L i) := by
    intro n
    induction n with
    | zero =>
      intro L _ _
      exact IsPiGroup.of_subsingleton π (∀ i, L i)
    | succ n ih =>
      intro L _ hL
      let e : (∀ i, L i) ≃* (L 0 × ∀ i : Fin n, L i.succ) :=
        { (Fin.consEquiv L).symm with map_mul' := fun _ _ ↦ rfl }
      exact ((hL 0).prod (ih _ fun i ↦ hL i.succ)).of_equiv e.symm
  obtain ⟨n, e_nonempty⟩ := Finite.exists_equiv_fin ι
  obtain ⟨e⟩ := e_nonempty
  let f : (∀ i, K i) ≃* (∀ j : Fin n, K (e.symm j)) :=
    { Equiv.piCongrLeft' K e with map_mul' := fun _ _ ↦ rfl }
  exact (key n _ fun j ↦ hK _).of_equiv f.symm

/-- Preimage of a $\pi$-subgroup along a homomorphism whose kernel is a $\pi$-group is a
$\pi$-subgroup. -/
theorem IsPiGroup.comap_of_ker_isPiGroup {L : Subgroup H} (hL : IsPiGroup π L)
    (f : G →* H) (hker : IsPiGroup π f.ker) : IsPiGroup π (L.comap f) := by
  let φ : ↥(L.comap f) →* L := (f.domRestrict (L.comap f)).codRestrict L fun x ↦ x.property
  have hφ_ker : IsPiGroup π φ.ker := by
    let ι : φ.ker →* f.ker :=
      { toFun := fun x ↦ ⟨x.val.val, congrArg Subtype.val x.property⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    refine hker.of_injective ι fun x y hxy ↦ ?_
    have hval : (ι x : G) = (ι y : G) := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hval)
  have hφ_quot : IsPiGroup π (↥(L.comap f) ⧸ φ.ker) :=
    (hL.to_subgroup φ.range).of_equiv (QuotientGroup.quotientKerEquivRange φ).symm
  exact hφ_ker.of_subgroup_of_quotient hφ_quot

/-- Join of a normal $\pi$-subgroup with a $\pi$-subgroup is a $\pi$-subgroup. -/
theorem IsPiGroup.sup_of_normal_left {N K : Subgroup G} [N.Normal]
    (hN : IsPiGroup π N) (hK : IsPiGroup π K) : IsPiGroup π (N ⊔ K : Subgroup G) := by
  have hcomap : (K.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = N ⊔ K := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  rw [← hcomap]
  refine (hK.map (QuotientGroup.mk' N)).comap_of_ker_isPiGroup (QuotientGroup.mk' N) ?_
  rwa [QuotientGroup.ker_mk']

/-- If $\pi$ and $\sigma$ are disjoint sets of natural numbers, any $\pi$-subgroup and
$\sigma$-subgroup of $G$ intersect trivially. -/
theorem IsPiGroup.disjoint_of_disjoint (hdisj : Disjoint π σ) {H₁ H₂ : Subgroup G}
    (h₁ : IsPiGroup π H₁) (h₂ : IsPiGroup σ H₂) : Disjoint H₁ H₂ := by
  rw [Subgroup.disjoint_def]
  intro g hg₁ hg₂
  by_contra hg
  have h1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
  let p := (orderOf g).minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hdvd : p ∣ orderOf g := Nat.minFac_dvd (orderOf g)
  have hp₁ : p ∈ π := h₁.mem_of_prime_dvd_orderOf (g := ⟨g, hg₁⟩) hp (by rwa [Subgroup.orderOf_mk])
  have hp₂ : p ∈ σ := h₂.mem_of_prime_dvd_orderOf (g := ⟨g, hg₂⟩) hp (by rwa [Subgroup.orderOf_mk])
  exact Set.disjoint_left.mp hdisj hp₁ hp₂

/-- A group that is simultaneously a $\pi$-group and a $\sigma$-group for disjoint $\pi$ and
$\sigma$ is trivial. -/
theorem IsPiGroup.subsingleton_of_disjoint (hdisj : Disjoint π σ)
    (h₁ : IsPiGroup π G) (h₂ : IsPiGroup σ G) : Subsingleton G := by
  have htop : Disjoint (⊤ : Subgroup G) ⊤ :=
    IsPiGroup.disjoint_of_disjoint hdisj (h₁.to_subgroup ⊤) (h₂.to_subgroup ⊤)
  exact Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top (disjoint_self.mp htop).symm)

end ClosureProperties

namespace TauCeti

universe u v

/-- The class of **finite $\pi$-groups** as a `TauCeti.FiniteGroupClass`, closed under isomorphism,
subgroups, quotients, and group extensions. -/
def finiteGroupClassPi (π : Set ℕ) : FiniteGroupClass.{u} where
  mem H := IsPiGroup π H
  mem_congr e := e.isPiGroup_congr
  mem_trivial := IsPiGroup.of_subsingleton π PUnit
  mem_subgroup h K := h.to_subgroup K
  mem_quotient h N := h.to_quotient N
  mem_extension _ _ hN hQ := hN.of_subgroup_of_quotient hQ

/-- Definitional expansion of `TauCeti.finiteGroupClassPi`. -/
theorem finiteGroupClassPi_def (π : Set ℕ) :
    finiteGroupClassPi.{u} π =
      { mem := fun H _ _ ↦ IsPiGroup π H
        mem_congr := fun e ↦ e.isPiGroup_congr
        mem_trivial := IsPiGroup.of_subsingleton π PUnit
        mem_subgroup := fun h K ↦ h.to_subgroup K
        mem_quotient := fun h N _ ↦ h.to_quotient N
        mem_extension := fun _ _ hN hQ ↦ hN.of_subgroup_of_quotient hQ } :=
  rfl

/-- Membership in `finiteGroupClassPi π` is `IsPiGroup π H`. -/
@[simp, grind =]
theorem finiteGroupClassPi_mem_iff (π : Set ℕ) (H : Type u) [Group H] [Finite H] :
    (finiteGroupClassPi π).mem H ↔ IsPiGroup π H :=
  Iff.rfl

/-- Universe-polymorphic `MemFinite` membership in `finiteGroupClassPi π` is finiteness together
with `IsPiGroup π H`. -/
@[simp, grind =]
theorem finiteGroupClassPi_memFinite_iff (π : Set ℕ) (H : Type v) [Group H] :
    (finiteGroupClassPi.{u} π).MemFinite H ↔ Finite H ∧ IsPiGroup π H := by
  constructor
  · intro h
    have hfinH : Finite H := h.finite
    have hfinShrink : Finite (Shrink.{u} H) :=
      Finite.of_surjective (equivShrink.{u} H) (equivShrink.{u} H).surjective
    have hmem : (finiteGroupClassPi.{u} π).mem (Shrink.{u} H) :=
      (FiniteGroupClass.memFinite_iff_shrink (C := finiteGroupClassPi.{u} π)).mp h
    exact ⟨h.finite, hmem.of_equiv (Shrink.mulEquiv.{u} (α := H))⟩
  · rintro ⟨hfin, hH⟩
    let hfinH : Finite H := hfin
    let hfinShrink : Finite (Shrink.{u} H) :=
      Finite.of_surjective (equivShrink.{u} H) (equivShrink.{u} H).surjective
    exact (FiniteGroupClass.memFinite_iff_shrink (C := finiteGroupClassPi.{u} π)).mpr
      (hH.of_equiv (Shrink.mulEquiv.{u} (α := H)).symm)

end TauCeti

namespace Subgroup

section PiCoreFinite

variable {π : Set ℕ} {G : Type*} [Group G] [Finite G]

variable (π G) in
/-- In a finite group $G$, the $\pi$-core $O_\pi(G)$ is itself a $\pi$-group. -/
theorem isPiGroup_piCore :
    IsPiGroup π (piCore π G) := by
  classical
  have hfinSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun N : Subgroup G ↦ N.Normal ∧ IsPiGroup π N
  have hcoe : (S : Set (Subgroup G)) = {N : Subgroup G | N.Normal ∧ IsPiGroup π N} := by
    ext N
    simp [S]
  have hpiCore : piCore π G = S.sup id := by
    rw [piCore_def, ← hcoe, Finset.sup_id_eq_sSup]
  rw [hpiCore]
  have hmem : ∀ N ∈ S, N.Normal ∧ IsPiGroup π N := by
    intro N hN
    exact (Finset.mem_filter.mp hN).2
  revert hmem
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact IsPiGroup.of_bot π G
  · intro N T _ ih hmem
    have hN : N.Normal ∧ IsPiGroup π N := hmem N (Finset.mem_insert_self N T)
    have hT_pi : IsPiGroup π (T.sup id : Subgroup G) :=
      ih fun M hM ↦ hmem M (Finset.mem_insert_of_mem hM)
    have hNnorm : N.Normal := hN.1
    rw [Finset.sup_insert, id_eq]
    exact hN.2.sup_of_normal_left hT_pi

/-- In a finite group $G$, a normal subgroup $N \trianglelefteq G$ lies in $O_\pi(G)$ if and only
if $N$ is a $\pi$-group. -/
theorem le_piCore_iff_of_normal {N : Subgroup G} [N.Normal] :
    N ≤ piCore π G ↔ IsPiGroup π N :=
  ⟨fun hle ↦ (isPiGroup_piCore π G).to_le hle, le_piCore_of_isPiGroup⟩

variable (π G) in
/-- Taking the quotient by $O_\pi(G)$ kills the $\pi$-core: $O_\pi(G / O_\pi(G)) = \bot$. -/
@[simp]
theorem piCore_quotient_piCore_eq_bot :
    piCore π (G ⧸ piCore π G) = ⊥ := by
  let O := piCore π G
  let q := QuotientGroup.mk' O
  let K := (piCore π (G ⧸ O)).comap q
  have hK_pi : IsPiGroup π K := by
    refine (isPiGroup_piCore π (G ⧸ O)).comap_of_ker_isPiGroup q ?_
    rw [QuotientGroup.ker_mk']
    exact isPiGroup_piCore π G
  have hKO : K ≤ O := le_piCore_of_isPiGroup hK_pi
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective O y
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hKO hy))

end PiCoreFinite

end Subgroup
