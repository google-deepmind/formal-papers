module

public import PaperLib.GroupTheory.Torsion.JannsenSaitoDivisible

import PaperLib.GroupTheory.Torsion.Homocyclic

/-!
# Greatest Divisible Subgroups, Reduced Parts, First Ulm Quotients, and Separable $p$-Group Summands

This module develops multiplicative divisibility and $S$-divisibility on arbitrary groups with
additive-multiplicative bridges on commutative groups, greatest divisible subgroups and reduced
groups in both additive and multiplicative commutative settings, Baer direct-product splittings into
divisible and reduced parts with uniqueness up to isomorphism and bounded-exponent transfer, the
first Ulm subgroup $A^1$ and $p$-first Ulm subgroup $A^{1, p}$, Kurosh's first-Ulm quotient theorem
and unbounded-exponent persistence on reduced abelian $p$-groups, Fuchs's cyclic direct-summand
extraction for unbounded separable abelian $p$-groups, and concrete domain witnesses.

## Main declarations

- `Group.IsDivisible`, `Group.IsSetDivisible`, `Group.isDivisible_multiplicative_iff`,
  `AddCommGroup.isDivisible_additive_iff`: multiplicative divisibility and $S$-divisibility on
  arbitrary groups and bridges to `PaperLib.AddCommGroup.IsDivisible` and
    `AddCommGroup.IsSetDivisible`.
- `AddCommGroup.maxDivisibleSubgroup`, `AddCommGroup.IsReduced`,
  `AddCommGroup.instIsReducedQuotientMaxDivisibleSubgroup`,
  `AddCommGroup.maxDivisibleProdQuotientEquiv`, `AddCommGroup.reducedPartEquivOfProdEquiv`,
  `AddCommGroup.exponentExists_of_prodEquiv_iff`: greatest divisible subgroup, reduced abelian
  groups, canonical divisible-reduced decomposition, and uniqueness of reduced parts.
- `CommGroup.maxDivisibleSubgroup`, `CommGroup.IsReduced`,
  `CommGroup.instIsReducedQuotientMaxDivisibleSubgroup`, `CommGroup.maxDivisibleProdQuotientEquiv`,
  `CommGroup.reducedPartEquivOfProdEquiv`, `CommGroup.exponentExists_of_prodEquiv_iff`:
  multiplicative commutative group counterparts.
- `AddCommGroup.firstUlmSubgroup`, `AddCommGroup.pUlmSubgroup`,
  `AddCommGroup.firstUlmSubgroup_quotient_eq_bot`, `AddCommGroup.pUlmSubgroup_quotient_eq_bot`,
  `AddCommGroup.not_exponentExists_quotient_pUlmSubgroup`,
  `AddCommGroup.exists_cyclic_retraction_of_pUlmSubgroup_eq_bot`: first Ulm subgroups, Kurosh's
  quotient criteria, and Fuchs's extraction of arbitrarily large cyclic direct summands.
- `AddCommGroup.instIsReducedInt`, `AddCommGroup.not_isReduced_rat`,
  `AddCommGroup.isAddPGroup_two_directSum_zmod_pow_succ`,
  `AddCommGroup.pUlmSubgroup_two_directSum_zmod_pow_succ`,
  `AddCommGroup.isReduced_directSum_zmod_pow_succ`,
  `AddCommGroup.not_exponentExists_directSum_zmod_pow_succ`: concrete domain witnesses.

## References

* Mikhail A. Mikheenko, *Infinite systems of equations in abelian and nilpotent groups*,
  arXiv:2410.20729 (2024) (source licensed under CC BY 4.0).
-/

open scoped DirectSum Pointwise

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

section MulDivisible

namespace Group

/-- Mixin class asserting that a group $G$ is divisible ($\mathbb{N}$-rootable). -/
class IsDivisible (G : Type*) [Group G] : Prop where
  /-- Existence of an $n$-th root in $G$ for every $g \in G$ and $n > 0$. -/
  exists_pow_eq : ∀ (g : G) (n : ℕ), 0 < n → ∃ h : G, h ^ n = g

/-- Elementwise characterization of `Group.IsDivisible G`. -/
@[simp, grind =] lemma isDivisible_iff (G : Type*) [Group G] :
    IsDivisible G ↔ ∀ (g : G) (n : ℕ), 0 < n → ∃ h : G, h ^ n = g :=
  ⟨fun h ↦ h.exists_pow_eq, fun h ↦ ⟨h⟩⟩

/-- A group $G$ satisfies `Group.IsDivisible` iff it satisfies `IsRootableBy G ℕ`. -/
theorem isDivisible_iff_rootableByNat (G : Type*) [Group G] :
    IsDivisible G ↔ IsRootableBy G ℕ :=
  ⟨fun h ↦ (isRootableBy_iff_pow_surjective G ℕ).mpr fun hn g ↦
      h.exists_pow_eq g _ (Nat.pos_of_ne_zero hn),
    fun _ ↦ ⟨fun g _ hn ↦ IsRootableBy.surjective_pow G ℕ hn.ne' g⟩⟩

/-- Every `IsRootableBy G ℕ` group satisfies `Group.IsDivisible`. -/
instance instIsDivisibleOfRootableByNat (G : Type*) [Group G] [IsRootableBy G ℕ] :
    IsDivisible G :=
  (isDivisible_iff_rootableByNat G).mpr inferInstance

/-- Group divisibility is invariant under multiplicative group isomorphisms. -/
theorem isDivisible_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsDivisible G ↔ IsDivisible H := by
  simp only [isDivisible_iff]
  exact ⟨fun h y n hn ↦ let ⟨x, hx⟩ := h (e.symm y) n hn
      ⟨e x, by rw [← map_pow, hx, e.apply_symm_apply]⟩,
    fun h x n hn ↦ let ⟨y, hy⟩ := h (e x) n hn
      ⟨e.symm y, by rw [← map_pow, hy, e.symm_apply_apply]⟩⟩

/-- `Group.IsDivisible` descends along surjective group homomorphisms. -/
theorem IsDivisible.of_surjective {G H : Type*} [Group G] [Group H] (hG : IsDivisible G)
    (f : G →* H) (hf : Function.Surjective f) : IsDivisible H := by
  rw [isDivisible_iff] at hG ⊢
  intro y n hn; obtain ⟨x, rfl⟩ := hf y; obtain ⟨z, rfl⟩ := hG x n hn
  exact ⟨f z, (map_pow f z n).symm⟩

/-- Image `K.map f` of a divisible subgroup `K ≤ G` under `f : G →* H` is divisible. -/
instance instIsDivisibleMap {G H : Type*} [Group G] [Group H] (K : Subgroup G)
    [hK : IsDivisible K] (f : G →* H) : IsDivisible (K.map f) :=
  let g : K →* K.map f :=
    { toFun := fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val) }
  hK.of_surjective g fun ⟨_, x, hx, hfx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hfx⟩

/-- Every quotient $G \mathbin{/} N$ of a divisible group $G$ by a normal subgroup $N$ is
divisible. -/
instance instIsDivisibleQuotient (G : Type*) [Group G] [hG : IsDivisible G]
    (N : Subgroup G) [N.Normal] : IsDivisible (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Binary products of divisible groups are divisible. -/
instance instIsDivisibleProd (G H : Type*) [Group G] [Group H] [hG : IsDivisible G]
    [hH : IsDivisible H] : IsDivisible (G × H) where
  exists_pow_eq p n hn :=
    let ⟨x, hx⟩ := hG.exists_pow_eq p.1 n hn
    let ⟨y, hy⟩ := hH.exists_pow_eq p.2 n hn
    ⟨(x, y), Prod.ext hx hy⟩

/-- Arbitrary indexed products of divisible groups are divisible. -/
instance instIsDivisiblePi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [hG : ∀ i, IsDivisible (G i)] : IsDivisible (∀ i, G i) where
  exists_pow_eq f n hn := by
    choose g hg using fun i ↦ (hG i).exists_pow_eq (f i) n hn; exact ⟨g, funext hg⟩

/-- Every subsingleton group is divisible. -/
instance instIsDivisibleSubsingleton (G : Type*) [Group G] [Subsingleton G] : IsDivisible G where
  exists_pow_eq _ _ _ := ⟨1, Subsingleton.elim _ _⟩

/-- `Multiplicative A` is multiplicatively divisible iff $A$ is additively divisible. -/
theorem isDivisible_multiplicative_iff {A : Type*} [AddCommGroup A] :
    IsDivisible (Multiplicative A) ↔ PaperLib.AddCommGroup.IsDivisible A := by
  rw [isDivisible_iff, PaperLib.AddCommGroup.isDivisible_iff]
  exact ⟨fun h x n hn ↦ let ⟨y, hy⟩ := h (Multiplicative.ofAdd x) n hn
      ⟨Multiplicative.toAdd y, by
        simpa only [toAdd_pow, toAdd_ofAdd] using congrArg Multiplicative.toAdd hy⟩,
    fun h x n hn ↦ let ⟨y, hy⟩ := h (Multiplicative.toAdd x) n hn
      ⟨Multiplicative.ofAdd y, by rw [← ofAdd_nsmul, hy, ofAdd_toAdd]⟩⟩

/-- When an additive commutative group $A$ is divisible, `Multiplicative A` is divisible. -/
instance instIsDivisibleMultiplicative {A : Type*} [AddCommGroup A]
    [hA : PaperLib.AddCommGroup.IsDivisible A] : IsDivisible (Multiplicative A) :=
  isDivisible_multiplicative_iff.mpr hA

/-- A group $G$ is *$S$-divisible* if $g \mapsto g^n$ is surjective on $G$ for all positive
$n \in S$. -/
def IsSetDivisible (S : Set ℕ) (G : Type*) [Group G] : Prop :=
  ∀ n ∈ S, 0 < n → Function.Surjective (fun g : G ↦ g ^ n)

/-- Definitional unfolding of `Group.IsSetDivisible`. -/
lemma isSetDivisible_def (S : Set ℕ) (G : Type*) [Group G] :
    IsSetDivisible S G = ∀ n ∈ S, 0 < n → Function.Surjective (fun g : G ↦ g ^ n) := rfl

/-- Elementwise characterization of `Group.IsSetDivisible S G`. -/
@[simp, grind =] theorem isSetDivisible_iff {S : Set ℕ} {G : Type*} [Group G] :
    IsSetDivisible S G ↔ ∀ n ∈ S, 0 < n → ∀ g : G, ∃ h : G, h ^ n = g := Iff.rfl

/-- Every group is $\emptyset$-divisible. -/
theorem isSetDivisible_empty (G : Type*) [Group G] : IsSetDivisible ∅ G := by simp

/-- Antitonicity of `Group.IsSetDivisible` in $S$. -/
theorem IsSetDivisible.anti {S T : Set ℕ} {G : Type*} [Group G] (hST : S ⊆ T)
    (hT : IsSetDivisible T G) : IsSetDivisible S G := fun n hn hp ↦ hT n (hST hn) hp

/-- $\{n \in \mathbb{N} \mid 0 < n\}$-divisibility on $G$ is equivalent to `Group.IsDivisible G`. -/
@[grind =] theorem isSetDivisible_pos_iff_isDivisible (G : Type*) [Group G] :
    IsSetDivisible {n : ℕ | 0 < n} G ↔ IsDivisible G := by
  rw [isSetDivisible_iff, isDivisible_iff]
  exact ⟨fun h g n hn ↦ h n hn hn g, fun h n _ hn g ↦ h g n hn⟩

/-- `Set.univ`-divisibility on $G$ is equivalent to `Group.IsDivisible G`. -/
@[grind =] theorem isSetDivisible_univ_iff_isDivisible (G : Type*) [Group G] :
    IsSetDivisible Set.univ G ↔ IsDivisible G := by
  rw [isSetDivisible_iff, isDivisible_iff]
  exact ⟨fun h g n hn ↦ h n trivial hn g, fun h n _ hn g ↦ h g n hn⟩

/-- Every `Group.IsDivisible` group is $S$-divisible for any $S \subseteq \mathbb{N}$. -/
theorem IsDivisible.isSetDivisible (S : Set ℕ) (G : Type*) [Group G] [hG : IsDivisible G] :
    IsSetDivisible S G :=
  ((isSetDivisible_univ_iff_isDivisible G).mpr hG).anti (Set.subset_univ S)

/-- `Group.IsSetDivisible S` descends along surjective group homomorphisms. -/
theorem IsSetDivisible.of_surjective {S : Set ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsSetDivisible S G) (f : G →* H) (hf : Function.Surjective f) : IsSetDivisible S H := by
  rw [isSetDivisible_iff] at hG ⊢
  intro n hn hp y; obtain ⟨x, rfl⟩ := hf y; obtain ⟨z, rfl⟩ := hG n hn hp x
  exact ⟨f z, (map_pow f z n).symm⟩

/-- Normal quotients of $S$-divisible groups are $S$-divisible. -/
theorem IsSetDivisible.quotient {S : Set ℕ} {G : Type*} [Group G] (hG : IsSetDivisible S G)
    (N : Subgroup G) [N.Normal] : IsSetDivisible S (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Binary products of $S$-divisible groups are $S$-divisible. -/
theorem IsSetDivisible.prod {S : Set ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsSetDivisible S G) (hH : IsSetDivisible S H) : IsSetDivisible S (G × H) := by
  rw [isSetDivisible_iff] at hG hH ⊢; rintro n hn hp ⟨g, h⟩
  obtain ⟨g', rfl⟩ := hG n hn hp g; obtain ⟨h', rfl⟩ := hH n hn hp h; exact ⟨(g', h'), rfl⟩

/-- Indexed products of $S$-divisible groups are $S$-divisible. -/
theorem IsSetDivisible.pi {S : Set ℕ} {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, IsSetDivisible S (G i)) : IsSetDivisible S (∀ i, G i) := by
  rw [isSetDivisible_iff]; intro n hn hp f
  choose g hg using fun i ↦ isSetDivisible_iff.mp (hG i) n hn hp (f i); exact ⟨g, funext hg⟩

/-- `Multiplicative A` is multiplicatively $S$-divisible iff $A$ is additively $S$-divisible. -/
theorem isSetDivisible_multiplicative_iff {S : Set ℕ} {A : Type*} [AddCommGroup A] :
    IsSetDivisible S (Multiplicative A) ↔ AddCommGroup.IsSetDivisible S A := by
  rw [isSetDivisible_iff, AddCommGroup.isSetDivisible_iff]
  refine ⟨fun h n hn hp x ↦ ?_, fun h n hn hp x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h n hn hp (Multiplicative.ofAdd x)
    exact ⟨Multiplicative.toAdd y, by
      simpa only [toAdd_pow, toAdd_ofAdd] using congrArg Multiplicative.toAdd hy⟩
  · obtain ⟨y, hy⟩ := h n hn hp (Multiplicative.toAdd x)
    exact ⟨Multiplicative.ofAdd y, by rw [← ofAdd_nsmul, hy, ofAdd_toAdd]⟩

end Group

namespace AddCommGroup

/-- `Additive G` is additively divisible iff $G$ is multiplicatively divisible. -/
theorem isDivisible_additive_iff {G : Type*} [CommGroup G] :
    IsDivisible (Additive G) ↔ Group.IsDivisible G := by
  rw [isDivisible_iff, Group.isDivisible_iff]
  exact ⟨fun h g n hn ↦ let ⟨y, hy⟩ := h (Additive.ofMul g) n hn
      ⟨Additive.toMul y, by simpa only [toMul_nsmul, toMul_ofMul] using congrArg Additive.toMul hy⟩,
    fun h x n hn ↦ let ⟨y, hy⟩ := h (Additive.toMul x) n hn
      ⟨Additive.ofMul y, by rw [← ofMul_pow, hy, ofMul_toMul]⟩⟩

/-- When a commutative group $G$ is divisible, `Additive G` is additively divisible. -/
instance instIsDivisibleAdditive {G : Type*} [CommGroup G] [hG : Group.IsDivisible G] :
    IsDivisible (Additive G) := isDivisible_additive_iff.mpr hG

/-- `Additive G` is additively $S$-divisible iff $G$ is multiplicatively $S$-divisible. -/
theorem isSetDivisible_additive_iff {S : Set ℕ} {G : Type*} [CommGroup G] :
    IsSetDivisible S (Additive G) ↔ Group.IsSetDivisible S G := by
  rw [isSetDivisible_iff, Group.isSetDivisible_iff]
  refine ⟨fun h n hn hp g ↦ ?_, fun h n hn hp x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h n hn hp (Additive.ofMul g)
    exact ⟨Additive.toMul y, by
      simpa only [toMul_nsmul, toMul_ofMul] using congrArg Additive.toMul hy⟩
  · obtain ⟨y, hy⟩ := h n hn hp (Additive.toMul x)
    exact ⟨Additive.ofMul y, by rw [← ofMul_pow, hy, ofMul_toMul]⟩

/-- `PaperLib.AddCommGroup.IsDivisible` descends along surjective additive homomorphisms. -/
theorem IsDivisible.of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [IsDivisible A] (f : A →+ B) (hf : Function.Surjective f) : IsDivisible B :=
  (isSetDivisible_univ_iff_isDivisible B).mp
    ((IsDivisible.isSetDivisible Set.univ A).of_surjective f hf)

/-- Binary products of divisible additive commutative groups are divisible. -/
instance instIsDivisibleProd (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [IsDivisible A] [IsDivisible B] : IsDivisible (A × B) :=
  (isSetDivisible_univ_iff_isDivisible _).mp
    ((IsDivisible.isSetDivisible Set.univ A).prod (IsDivisible.isSetDivisible Set.univ B))

/-- Indexed products of divisible additive commutative groups are divisible. -/
instance instIsDivisiblePi {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, IsDivisible (A i)] : IsDivisible (∀ i, A i) :=
  (isSetDivisible_univ_iff_isDivisible _).mp
    (IsSetDivisible.pi fun i ↦ IsDivisible.isSetDivisible Set.univ (A i))

/-- Every subsingleton additive commutative group is divisible. -/
instance instIsDivisibleSubsingleton (A : Type*) [AddCommGroup A] [Subsingleton A] :
    IsDivisible A where exists_nsmul_eq _ _ _ := ⟨0, Subsingleton.elim _ _⟩

end AddCommGroup

end MulDivisible

section GreatestDivisibleAndReduced

namespace AddCommGroup

/-- Greatest divisible subgroup $D_{\max}(A) := \bigsqcup \{H \le A \mid H \text{ divisible}\}$. -/
def maxDivisibleSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  sSup {H : AddSubgroup A | IsDivisible H}

/-- Definitional unfolding of `AddCommGroup.maxDivisibleSubgroup`. -/
lemma maxDivisibleSubgroup_def (A : Type*) [AddCommGroup A] :
    maxDivisibleSubgroup A = sSup {H : AddSubgroup A | IsDivisible H} := rfl

/-- The greatest divisible subgroup `maxDivisibleSubgroup A` is itself divisible. -/
instance instIsDivisibleMaxDivisibleSubgroup (A : Type*) [AddCommGroup A] :
    IsDivisible (maxDivisibleSubgroup A) := by
  let ι := {H : AddSubgroup A // IsDivisible H}
  have _ : ∀ i : ι, IsDivisible i.val := fun i ↦ i.property
  have heq : maxDivisibleSubgroup A = (⨆ i : ι, i.val.map (AddMonoidHom.id A) : AddSubgroup A) := by
    rw [maxDivisibleSubgroup_def, sSup_eq_iSup']
    exact iSup_congr fun i ↦ (AddSubgroup.map_id i.val).symm
  exact (isDivisible_congr (AddEquiv.addSubgroupCongr heq)).mpr inferInstance

/-- Every divisible subgroup $H \le A$ is contained in `maxDivisibleSubgroup A`. -/
theorem le_maxDivisibleSubgroup {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (hH : IsDivisible H) : H ≤ maxDivisibleSubgroup A := le_sSup hH

/-- `maxDivisibleSubgroup A = ⊤` if and only if $A$ is divisible. -/
@[simp, grind =] theorem maxDivisibleSubgroup_eq_top_iff (A : Type*) [AddCommGroup A] :
    maxDivisibleSubgroup A = ⊤ ↔ IsDivisible A :=
  ⟨fun h ↦ (isDivisible_congr
      ((AddEquiv.addSubgroupCongr h).trans AddSubgroup.topEquiv)).mp inferInstance,
    fun hA ↦ eq_top_iff.mpr (le_maxDivisibleSubgroup ⊤
      ((isDivisible_congr AddSubgroup.topEquiv).mpr hA))⟩

/-- Mixin class asserting that an additive commutative group $A$ is *reduced*. -/
class IsReduced (A : Type*) [AddCommGroup A] : Prop where
  /-- Every divisible subgroup of $A$ is trivial. -/
  eq_bot_of_isDivisible : ∀ H : AddSubgroup A, IsDivisible H → H = ⊥

/-- Characterization of `AddCommGroup.IsReduced A` by triviality of divisible subgroups. -/
@[simp, grind =] lemma isReduced_iff (A : Type*) [AddCommGroup A] :
    IsReduced A ↔ ∀ H : AddSubgroup A, IsDivisible H → H = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isDivisible, fun h ↦ ⟨h⟩⟩

/-- An additive commutative group $A$ is reduced iff `maxDivisibleSubgroup A = ⊥`. -/
theorem isReduced_iff_maxDivisibleSubgroup_eq_bot (A : Type*) [AddCommGroup A] :
    IsReduced A ↔ maxDivisibleSubgroup A = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isDivisible (maxDivisibleSubgroup A) inferInstance,
    fun h ↦ ⟨fun H hH ↦ eq_bot_iff.mpr ((le_maxDivisibleSubgroup H hH).trans h.le)⟩⟩

/-- Reducedness descends along injective additive homomorphisms. -/
theorem IsReduced.of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (hB : IsReduced B)
    (f : A →+ B) (hf : Function.Injective f) : IsReduced A where
  eq_bot_of_isDivisible H _ := by
    have hmap : H.map f = ⊥ := hB.eq_bot_of_isDivisible (H.map f) inferInstance
    refine eq_bot_iff.mpr fun x hx ↦ hf ?_
    exact (AddSubgroup.mem_bot.mp (hmap ▸ ⟨x, hx, rfl⟩)).trans (map_zero f).symm

/-- Every additive subgroup of a reduced additive commutative group is reduced. -/
instance instIsReducedSubgroup {A : Type*} [AddCommGroup A] [hA : IsReduced A]
    (K : AddSubgroup A) : IsReduced K := hA.of_injective K.subtype K.subtype_injective

/-- Binary products of reduced additive commutative groups are reduced. -/
instance instIsReducedProd (A B : Type*) [AddCommGroup A] [AddCommGroup B] [hA : IsReduced A]
    [hB : IsReduced B] : IsReduced (A × B) where
  eq_bot_of_isDivisible H _ := by
    have h1 : H.map (AddMonoidHom.fst A B) = ⊥ := hA.eq_bot_of_isDivisible _ inferInstance
    have h2 : H.map (AddMonoidHom.snd A B) = ⊥ := hB.eq_bot_of_isDivisible _ inferInstance
    exact eq_bot_iff.mpr fun p hp ↦ Prod.ext
      (AddSubgroup.mem_bot.mp (h1 ▸ ⟨p, hp, rfl⟩)) (AddSubgroup.mem_bot.mp (h2 ▸ ⟨p, hp, rfl⟩))

/-- Indexed products of reduced additive commutative groups are reduced. -/
instance instIsReducedPi {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [hA : ∀ i, IsReduced (A i)] : IsReduced (∀ i, A i) where
  eq_bot_of_isDivisible H _ := eq_bot_iff.mpr fun f hf ↦ funext fun i ↦ by
    have hi : H.map (Pi.evalAddMonoidHom A i) = ⊥ := (hA i).eq_bot_of_isDivisible _ inferInstance
    exact AddSubgroup.mem_bot.mp (hi ▸ ⟨f, hf, rfl⟩)

/-- Every subsingleton additive commutative group is reduced. -/
instance instIsReducedSubsingleton (A : Type*) [AddCommGroup A] [Subsingleton A] : IsReduced A where
  eq_bot_of_isDivisible _ _ := eq_bot_iff.mpr fun x _ ↦ Subsingleton.elim x 0

/-- `AddCommGroup.IsReduced` is invariant under additive group isomorphisms. -/
theorem isReduced_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    IsReduced A ↔ IsReduced B :=
  ⟨fun h ↦ h.of_injective e.symm.toAddMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toAddMonoidHom e.injective⟩

/-- Any additive commutative group that is both divisible and reduced is a subsingleton. -/
theorem subsingleton_of_isDivisible_of_isReduced (A : Type*) [AddCommGroup A]
    [IsDivisible A] [hR : IsReduced A] : Subsingleton A := by
  have htop : (⊤ : AddSubgroup A) = ⊥ := by
    rw [← (maxDivisibleSubgroup_eq_top_iff A).mpr inferInstance]
    exact (isReduced_iff_maxDivisibleSubgroup_eq_bot A).mp hR
  exact subsingleton_of_forall_eq 0 fun x ↦ AddSubgroup.mem_bot.mp (htop ▸ trivial)

/-- For any additive commutative group $A$, $A \mathbin{/} D_{\max}(A)$ is reduced. -/
instance instIsReducedQuotientMaxDivisibleSubgroup (A : Type*) [AddCommGroup A] :
    IsReduced (A ⧸ maxDivisibleSubgroup A) where
  eq_bot_of_isDivisible H hH := by
    let D := maxDivisibleSubgroup A
    let π := QuotientAddGroup.mk' D
    let H' : AddSubgroup A := H.comap π
    have hDH' : D ≤ H' := fun d hd ↦ by
      change π d ∈ H
      rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff d).mpr hd]; exact H.zero_mem
    let Dsub : AddSubgroup H' := D.comap H'.subtype
    let eD : D ≃+ Dsub :=
      { toFun := fun x ↦ ⟨⟨x.val, hDH' x.property⟩, x.property⟩
        invFun := fun y ↦ ⟨y.val.val, y.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have _ : IsDivisible Dsub := (isDivisible_congr eD).mp inferInstance
    let πH : H' →+ H :=
      { toFun := fun x ↦ ⟨π x.val, x.property⟩, map_zero' := Subtype.ext (map_zero π)
        map_add' := fun x y ↦ Subtype.ext (map_add π x.val y.val) }
    have hπH_surj : Function.Surjective πH := fun ⟨q, hq⟩ ↦ by
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective D q
      exact ⟨⟨a, by change π a ∈ H; rwa [ha]⟩, Subtype.ext ha⟩
    have hker : Dsub = πH.ker := by
      ext x; simp only [Dsub, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
        AddMonoidHom.mem_ker, πH, Subtype.ext_iff, AddSubgroup.coe_zero, π,
        QuotientAddGroup.mk'_apply]
      exact (QuotientAddGroup.eq_zero_iff x.val).symm
    let eQ : (H' ⧸ Dsub) ≃+ H := (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective πH hπH_surj)
    have _ : IsDivisible (H' ⧸ Dsub) := (isDivisible_congr eQ).mpr hH
    have hle : H' ≤ D := le_maxDivisibleSubgroup H'
      ((isDivisible_congr Dsub.divisibleProdQuotientEquiv).mpr inferInstance)
    refine eq_bot_iff.mpr fun q hq ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective D q
    exact (QuotientAddGroup.eq_zero_iff a).mpr (hle hq)

/-- Canonical Baer decomposition $A \simeq^+ D_{\max}(A) \times (A \mathbin{/} D_{\max}(A))$. -/
noncomputable def maxDivisibleProdQuotientEquiv (A : Type*) [AddCommGroup A] :
    A ≃+ maxDivisibleSubgroup A × (A ⧸ maxDivisibleSubgroup A) :=
  (maxDivisibleSubgroup A).divisibleProdQuotientEquiv

/-- Definitional unfolding of `AddCommGroup.maxDivisibleProdQuotientEquiv`. -/
lemma maxDivisibleProdQuotientEquiv_def (A : Type*) [AddCommGroup A] :
    maxDivisibleProdQuotientEquiv A = (maxDivisibleSubgroup A).divisibleProdQuotientEquiv := rfl

section ProdSplitting
variable {C D A : Type*} [AddCommGroup C] [AddCommGroup D] [AddCommGroup A]
  [IsReduced C] [IsDivisible D]

/-- Under $e : C \times D \simeq^+ A$ ($C$ reduced, $D$ divisible), $e(\{0\} \times D) =
D_{\max}(A)$. -/
theorem map_bot_prod_top_eq_maxDivisibleSubgroup (e : C × D ≃+ A) :
    ((⊥ : AddSubgroup C).prod (⊤ : AddSubgroup D)).map e.toAddMonoidHom =
      maxDivisibleSubgroup A := by
  let K : AddSubgroup (C × D) := (⊥ : AddSubgroup C).prod (⊤ : AddSubgroup D)
  let eDK : D ≃+ K :=
    { toFun := fun d ↦ ⟨(0, d), ⟨rfl, trivial⟩⟩, invFun := fun x ↦ x.val.2
      left_inv := fun _ ↦ rfl, right_inv := fun x ↦ Subtype.ext (Prod.ext x.property.1.symm rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl) }
  have _ : IsDivisible K := (isDivisible_congr eDK).mp inferInstance
  refine le_antisymm (le_maxDivisibleSubgroup _ inferInstance) fun a ha ↦ ?_
  have hfst : ((maxDivisibleSubgroup A).map e.symm.toAddMonoidHom).map (AddMonoidHom.fst C D) = ⊥ :=
    IsReduced.eq_bot_of_isDivisible _ inferInstance
  have hc0 : (e.symm a).1 = 0 := AddSubgroup.mem_bot.mp (hfst ▸ ⟨e.symm a, ⟨a, ha, rfl⟩, rfl⟩)
  exact ⟨e.symm a, ⟨hc0, trivial⟩, e.apply_symm_apply a⟩

/-- Canonical isomorphism $C \simeq^+ A \mathbin{/} D_{\max}(A)$ for $e : C \times D \simeq^+ A$
with $C$ reduced and $D$ divisible. -/
noncomputable def reducedPartEquivOfProdEquiv (e : C × D ≃+ A) :
    C ≃+ A ⧸ maxDivisibleSubgroup A where
  toFun c := QuotientAddGroup.mk (e (c, 0))
  invFun := QuotientAddGroup.lift (maxDivisibleSubgroup A)
    ((AddMonoidHom.fst C D).comp e.symm.toAddMonoidHom) fun a ha ↦ by
      rw [← map_bot_prod_top_eq_maxDivisibleSubgroup e] at ha
      obtain ⟨p, hp, rfl⟩ := ha; change (e.symm (e p)).1 = 0; rw [e.symm_apply_apply]; exact hp.1
  left_inv c := by simp
  right_inv q := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (e ((e.symm a).1, 0)) =
      (QuotientAddGroup.mk a : A ⧸ maxDivisibleSubgroup A)
    rw [QuotientAddGroup.eq, ← map_bot_prod_top_eq_maxDivisibleSubgroup e]
    refine ⟨(0, (e.symm a).2), ⟨rfl, trivial⟩, ?_⟩
    calc e (0, (e.symm a).2)
        = e (-((e.symm a).1, (0 : D)) + ((e.symm a).1, (e.symm a).2)) := by
          congr 1; exact Prod.ext (neg_add_cancel _).symm (by simp)
      _ = -(e ((e.symm a).1, 0)) + e (e.symm a) := by rw [map_add, map_neg]
      _ = -(e ((e.symm a).1, 0)) + a := by rw [e.apply_symm_apply]
  map_add' c₁ c₂ := by
    have h : (c₁ + c₂, (0 : D)) = (c₁, 0) + (c₂, 0) := Prod.ext rfl (add_zero 0).symm
    rw [h, map_add, QuotientAddGroup.mk_add]

/-- Forward evaluation of `AddCommGroup.reducedPartEquivOfProdEquiv`. -/
@[simp, grind =] theorem reducedPartEquivOfProdEquiv_apply (e : C × D ≃+ A) (c : C) :
    reducedPartEquivOfProdEquiv e c = QuotientAddGroup.mk (e (c, 0)) := rfl

/-- Inverse evaluation of `AddCommGroup.reducedPartEquivOfProdEquiv` on `QuotientAddGroup.mk a`. -/
@[simp, grind =] theorem reducedPartEquivOfProdEquiv_symm_mk (e : C × D ≃+ A) (a : A) :
    (reducedPartEquivOfProdEquiv e).symm (QuotientAddGroup.mk a) = (e.symm a).1 := rfl

/-- Boundedness of exponent transfers between $C$ and $A \mathbin{/} D_{\max}(A)$ along
$e : C \times D \simeq^+ A$. -/
theorem exponentExists_of_prodEquiv_iff (e : C × D ≃+ A) :
    AddMonoid.ExponentExists C ↔ AddMonoid.ExponentExists (A ⧸ maxDivisibleSubgroup A) := by
  let f := reducedPartEquivOfProdEquiv e
  exact ⟨fun ⟨n, hn, hkill⟩ ↦ ⟨n, hn, fun q ↦ by
      rw [← f.apply_symm_apply q, ← map_nsmul, hkill (f.symm q), map_zero]⟩,
    fun ⟨n, hn, hkill⟩ ↦ ⟨n, hn, fun c ↦ f.injective (by rw [map_nsmul, hkill (f c), map_zero])⟩⟩

end ProdSplitting

end AddCommGroup

namespace CommGroup

private lemma isDivisible_toAddSubgroup_iff {G : Type*} [CommGroup G] (H : Subgroup G) :
    PaperLib.AddCommGroup.IsDivisible H.toAddSubgroup ↔ Group.IsDivisible H := by
  let e : Additive H ≃+ H.toAddSubgroup :=
    { toFun := fun x ↦ ⟨Additive.ofMul (Additive.toMul x).val, (Additive.toMul x).property⟩
      invFun := fun y ↦ Additive.ofMul ⟨Additive.toMul y.val, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact (PaperLib.AddCommGroup.isDivisible_congr e).symm.trans AddCommGroup.isDivisible_additive_iff

/-- Greatest divisible subgroup $D_{\max}(G) := \bigsqcup \{H \le G \mid H \text{ divisible}\}$. -/
def maxDivisibleSubgroup (G : Type*) [CommGroup G] : Subgroup G :=
  sSup {H : Subgroup G | Group.IsDivisible H}

/-- Definitional unfolding of `CommGroup.maxDivisibleSubgroup`. -/
lemma maxDivisibleSubgroup_def (G : Type*) [CommGroup G] :
    maxDivisibleSubgroup G = sSup {H : Subgroup G | Group.IsDivisible H} := rfl

/-- `Subgroup.toAddSubgroup` maps `CommGroup.maxDivisibleSubgroup G` to
`AddCommGroup.maxDivisibleSubgroup (Additive G)`. -/
theorem toAddSubgroup_maxDivisibleSubgroup (G : Type*) [CommGroup G] :
    (maxDivisibleSubgroup G).toAddSubgroup = AddCommGroup.maxDivisibleSubgroup (Additive G) := by
  rw [maxDivisibleSubgroup_def, AddCommGroup.maxDivisibleSubgroup_def, map_sSup]
  congr 1; ext K; refine ⟨?_, fun hK ↦ ⟨Subgroup.toAddSubgroup.symm K, ?_,
    Subgroup.toAddSubgroup.apply_symm_apply K⟩⟩
  · rintro ⟨H, hH, rfl⟩; exact (isDivisible_toAddSubgroup_iff H).mpr hH
  · have hK' : PaperLib.AddCommGroup.IsDivisible (Subgroup.toAddSubgroup.symm K).toAddSubgroup := by
      rwa [Subgroup.toAddSubgroup.apply_symm_apply K]
    exact (isDivisible_toAddSubgroup_iff _).mp hK'

/-- The greatest divisible subgroup `CommGroup.maxDivisibleSubgroup G` is divisible. -/
instance instIsDivisibleMaxDivisibleSubgroup (G : Type*) [CommGroup G] :
    Group.IsDivisible (maxDivisibleSubgroup G) := by
  rw [← isDivisible_toAddSubgroup_iff]
  exact (PaperLib.AddCommGroup.isDivisible_congr
    (AddEquiv.addSubgroupCongr (toAddSubgroup_maxDivisibleSubgroup G))).mpr inferInstance

/-- Every divisible subgroup $H \le G$ is contained in `CommGroup.maxDivisibleSubgroup G`. -/
theorem le_maxDivisibleSubgroup {G : Type*} [CommGroup G] (H : Subgroup G)
    (hH : Group.IsDivisible H) : H ≤ maxDivisibleSubgroup G := le_sSup hH

/-- `CommGroup.maxDivisibleSubgroup G = ⊤` if and only if $G$ is divisible. -/
@[simp, grind =] theorem maxDivisibleSubgroup_eq_top_iff (G : Type*) [CommGroup G] :
    maxDivisibleSubgroup G = ⊤ ↔ Group.IsDivisible G :=
  ⟨fun h ↦ (Group.isDivisible_congr
      ((MulEquiv.subgroupCongr h).trans Subgroup.topEquiv)).mp inferInstance,
    fun hG ↦ eq_top_iff.mpr (le_maxDivisibleSubgroup ⊤
      ((Group.isDivisible_congr Subgroup.topEquiv).mpr hG))⟩

/-- Mixin class asserting that a commutative group $G$ is *reduced*. -/
class IsReduced (G : Type*) [CommGroup G] : Prop where
  /-- Every divisible subgroup of $G$ is trivial. -/
  eq_bot_of_isDivisible : ∀ H : Subgroup G, Group.IsDivisible H → H = ⊥

/-- Characterization of `CommGroup.IsReduced G` by triviality of divisible subgroups. -/
@[simp, grind =] lemma isReduced_iff (G : Type*) [CommGroup G] :
    IsReduced G ↔ ∀ H : Subgroup G, Group.IsDivisible H → H = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isDivisible, fun h ↦ ⟨h⟩⟩

/-- A commutative group $G$ is reduced iff `CommGroup.maxDivisibleSubgroup G = ⊥`. -/
theorem isReduced_iff_maxDivisibleSubgroup_eq_bot (G : Type*) [CommGroup G] :
    IsReduced G ↔ maxDivisibleSubgroup G = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isDivisible (maxDivisibleSubgroup G) inferInstance,
    fun h ↦ ⟨fun H hH ↦ eq_bot_iff.mpr ((le_maxDivisibleSubgroup H hH).trans h.le)⟩⟩

end CommGroup

/-- `Additive G` is reduced if and only if $G$ is reduced. -/
theorem AddCommGroup.isReduced_additive_iff {G : Type*} [CommGroup G] :
    AddCommGroup.IsReduced (Additive G) ↔ CommGroup.IsReduced G := by
  rw [AddCommGroup.isReduced_iff_maxDivisibleSubgroup_eq_bot,
    CommGroup.isReduced_iff_maxDivisibleSubgroup_eq_bot,
    ← CommGroup.toAddSubgroup_maxDivisibleSubgroup G]
  exact ⟨fun h ↦ Subgroup.toAddSubgroup.injective (h.trans Subgroup.toAddSubgroup.map_bot.symm),
    fun h ↦ by rw [h, Subgroup.toAddSubgroup.map_bot]⟩

/-- When a commutative group $G$ is reduced, `Additive G` is reduced. -/
instance AddCommGroup.instIsReducedAdditive {G : Type*} [CommGroup G] [hG : CommGroup.IsReduced G] :
    AddCommGroup.IsReduced (Additive G) := AddCommGroup.isReduced_additive_iff.mpr hG

namespace CommGroup

/-- `Multiplicative A` is reduced if and only if $A$ is reduced. -/
theorem isReduced_multiplicative_iff {A : Type*} [AddCommGroup A] :
    IsReduced (Multiplicative A) ↔ AddCommGroup.IsReduced A :=
  AddCommGroup.isReduced_additive_iff.symm

/-- When an additive commutative group $A$ is reduced, `Multiplicative A` is reduced. -/
instance instIsReducedMultiplicative {A : Type*} [AddCommGroup A] [hA : AddCommGroup.IsReduced A] :
    IsReduced (Multiplicative A) := isReduced_multiplicative_iff.mpr hA

/-- Multiplicative reducedness descends along injective group homomorphisms. -/
theorem IsReduced.of_injective {G H : Type*} [CommGroup G] [CommGroup H] (hH : IsReduced H)
    (f : G →* H) (hf : Function.Injective f) : IsReduced G := by
  rw [← AddCommGroup.isReduced_additive_iff] at hH ⊢
  exact hH.of_injective (MonoidHom.toAdditive f) hf

/-- Every subgroup of a reduced commutative group is reduced. -/
instance instIsReducedSubgroup {G : Type*} [CommGroup G] [hG : IsReduced G] (K : Subgroup G) :
    IsReduced K := hG.of_injective K.subtype K.subtype_injective

/-- Binary products of reduced commutative groups are reduced. -/
instance instIsReducedProd (G H : Type*) [CommGroup G] [CommGroup H] [hG : IsReduced G]
    [hH : IsReduced H] : IsReduced (G × H) where
  eq_bot_of_isDivisible K _ := by
    have h1 : K.map (MonoidHom.fst G H) = ⊥ := hG.eq_bot_of_isDivisible _ inferInstance
    have h2 : K.map (MonoidHom.snd G H) = ⊥ := hH.eq_bot_of_isDivisible _ inferInstance
    exact eq_bot_iff.mpr fun p hp ↦ Prod.ext
      (Subgroup.mem_bot.mp (h1 ▸ ⟨p, hp, rfl⟩)) (Subgroup.mem_bot.mp (h2 ▸ ⟨p, hp, rfl⟩))

/-- Indexed products of reduced commutative groups are reduced. -/
instance instIsReducedPi {ι : Type*} (G : ι → Type*) [∀ i, CommGroup (G i)]
    [hG : ∀ i, IsReduced (G i)] : IsReduced (∀ i, G i) where
  eq_bot_of_isDivisible K _ := eq_bot_iff.mpr fun f hf ↦ funext fun i ↦ by
    have hi : K.map (Pi.evalMonoidHom G i) = ⊥ := (hG i).eq_bot_of_isDivisible _ inferInstance
    exact Subgroup.mem_bot.mp (hi ▸ ⟨f, hf, rfl⟩)

/-- Every subsingleton commutative group is reduced. -/
instance instIsReducedSubsingleton (G : Type*) [CommGroup G] [Subsingleton G] : IsReduced G where
  eq_bot_of_isDivisible _ _ := eq_bot_iff.mpr fun x _ ↦ Subsingleton.elim x 1

/-- `CommGroup.IsReduced` is invariant under multiplicative group isomorphisms. -/
theorem isReduced_congr {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    IsReduced G ↔ IsReduced H :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Any commutative group that is both divisible and reduced is a subsingleton. -/
theorem subsingleton_of_isDivisible_of_isReduced (G : Type*) [CommGroup G]
    [Group.IsDivisible G] [IsReduced G] : Subsingleton G :=
  have _ : Subsingleton (Additive G) :=
    AddCommGroup.subsingleton_of_isDivisible_of_isReduced (Additive G)
  ⟨fun _ _ ↦ Additive.ofMul.injective (Subsingleton.elim _ _)⟩

/-- For any commutative group $G$, $G \mathbin{/} D_{\max}(G)$ is reduced. -/
instance instIsReducedQuotientMaxDivisibleSubgroup (G : Type*) [CommGroup G] :
    IsReduced (G ⧸ maxDivisibleSubgroup G) := by
  rw [← AddCommGroup.isReduced_additive_iff]
  let N := maxDivisibleSubgroup G
  let fwd : G →* Multiplicative (Additive G ⧸ N.toAddSubgroup) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul g))
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let liftFwd := QuotientGroup.lift N fwd fun g hg ↦ by
    change Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul g)) = 1
    rw [← ofAdd_zero, EmbeddingLike.apply_eq_iff_eq, QuotientAddGroup.eq_zero_iff]; exact hg
  let liftBwd := QuotientAddGroup.lift N.toAddSubgroup
    (MonoidHom.toAdditive (QuotientGroup.mk' N)) fun g hg ↦ by
      change Additive.ofMul (QuotientGroup.mk (Additive.toMul g)) = 0
      rw [← ofMul_one, EmbeddingLike.apply_eq_iff_eq, QuotientGroup.eq_one_iff]; exact hg
  let eQ : Additive (G ⧸ N) ≃+ (Additive G ⧸ N.toAddSubgroup) :=
    { toFun := fun x ↦ Multiplicative.toAdd (liftFwd (Additive.toMul x))
      invFun := liftBwd
      left_inv := fun x ↦ by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
        have hx : x = Additive.ofMul (QuotientGroup.mk g) := by rw [hg, ofMul_toMul]
        rw [hx]; rfl
      right_inv := fun q ↦ by obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl
      map_add' := fun x y ↦ by
        obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
        obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
        have hx : x = Additive.ofMul (QuotientGroup.mk g₁) := by rw [hg₁, ofMul_toMul]
        have hy : y = Additive.ofMul (QuotientGroup.mk g₂) := by rw [hg₂, ofMul_toMul]
        rw [hx, hy]; rfl }
  exact (AddCommGroup.isReduced_congr
    (eQ.trans (QuotientAddGroup.quotientAddEquivOfEq (toAddSubgroup_maxDivisibleSubgroup G)))).mpr
    inferInstance

/-- Canonical Baer decomposition $G \simeq^* D_{\max}(G) \times (G \mathbin{/} D_{\max}(G))$. -/
noncomputable def maxDivisibleProdQuotientEquiv (G : Type*) [CommGroup G] :
    G ≃* maxDivisibleSubgroup G × (G ⧸ maxDivisibleSubgroup G) :=
  let D := maxDivisibleSubgroup G
  let hEq := toAddSubgroup_maxDivisibleSubgroup G
  let rAdd : Additive G →+ AddCommGroup.maxDivisibleSubgroup (Additive G) :=
    (AddCommGroup.maxDivisibleSubgroup (Additive G)).divisibleRetraction
  let rMul : G →* D :=
    { toFun := fun g ↦
        let y := rAdd (Additive.ofMul g)
        ⟨Additive.toMul y.val, Additive.mem_toAddSubgroup D y.val |>.mp (hEq.symm ▸ y.property)⟩
      map_one' := Subtype.ext (congrArg (fun z ↦ Additive.toMul z.val) (map_zero rAdd))
      map_mul' := fun x y ↦
        Subtype.ext (congrArg (fun z ↦ Additive.toMul z.val) (map_add rAdd _ _)) }
  let sec : (G ⧸ D) →* G := QuotientGroup.lift D
    { toFun := fun g ↦ g * (rMul g : G)⁻¹, map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [map_mul, Subgroup.coe_mul, mul_inv_rev, mul_comm (rMul b : G)⁻¹,
          ← mul_mul_mul_comm] } fun d hd ↦ by
      change d * (rMul d : G)⁻¹ = 1
      have hd_coe : (rMul d : G) = d :=
        congrArg (fun z ↦ Additive.toMul z.val) (AddSubgroup.divisibleRetraction_coe
          (AddCommGroup.maxDivisibleSubgroup (Additive G))
          ⟨Additive.ofMul d, hEq ▸ (Additive.mem_toAddSubgroup D _).mpr hd⟩)
      rw [hd_coe, mul_inv_cancel]
  { toFun := fun g ↦ (rMul g, QuotientGroup.mk g)
    invFun := fun p ↦ (p.1 : G) * sec p.2
    left_inv := fun g ↦ by
      change (rMul g : G) * (g * (rMul g : G)⁻¹) = g
      rw [mul_comm (rMul g : G), mul_assoc, inv_mul_cancel, mul_one]
    right_inv := fun ⟨d, q⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; refine Prod.ext (Subtype.ext ?_) ?_
      · have hr_d : (rMul (d : G) : G) = (d : G) :=
          congrArg (fun z ↦ Additive.toMul z.val) (AddSubgroup.divisibleRetraction_coe _
            ⟨Additive.ofMul (d : G), hEq ▸ (Additive.mem_toAddSubgroup D _).mpr d.property⟩)
        have hr_idem : (rMul (rMul g : G) : G) = (rMul g : G) :=
          congrArg (fun z ↦ Additive.toMul z.val) (AddSubgroup.divisibleRetraction_coe _
            ⟨Additive.ofMul (rMul g : G),
              hEq ▸ (Additive.mem_toAddSubgroup D _).mpr (rMul g).property⟩)
        change (rMul ((d : G) * (g * (rMul g : G)⁻¹)) : G) = (d : G)
        rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
          hr_d, hr_idem, mul_inv_cancel, mul_one]
      · change QuotientGroup.mk ((d : G) * (g * (rMul g : G)⁻¹)) = (QuotientGroup.mk g : G ⧸ D)
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          (QuotientGroup.eq_one_iff _).mpr d.property,
          (QuotientGroup.eq_one_iff _).mpr (rMul g).property,
          one_mul, inv_one, mul_one]
    map_mul' := fun a b ↦ Prod.ext (map_mul rMul a b) rfl }

/-- Second projection of `CommGroup.maxDivisibleProdQuotientEquiv` is `QuotientGroup.mk`. -/
lemma maxDivisibleProdQuotientEquiv_def (G : Type*) [CommGroup G] (g : G) :
    (maxDivisibleProdQuotientEquiv G g).2 = QuotientGroup.mk g := rfl

section ProdSplitting
variable {C D G : Type*} [CommGroup C] [CommGroup D] [CommGroup G]
  [IsReduced C] [Group.IsDivisible D]

/-- Under $e : C \times D \simeq^* G$ ($C$ reduced, $D$ divisible), $e(\{1\} \times D) =
D_{\max}(G)$. -/
theorem map_bot_prod_top_eq_maxDivisibleSubgroup (e : C × D ≃* G) :
    ((⊥ : Subgroup C).prod (⊤ : Subgroup D)).map e.toMonoidHom = maxDivisibleSubgroup G := by
  let K : Subgroup (C × D) := (⊥ : Subgroup C).prod (⊤ : Subgroup D)
  let eDK : D ≃* K :=
    { toFun := fun d ↦ ⟨(1, d), ⟨rfl, trivial⟩⟩, invFun := fun x ↦ x.val.2
      left_inv := fun _ ↦ rfl, right_inv := fun x ↦ Subtype.ext (Prod.ext x.property.1.symm rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
  have _ : Group.IsDivisible K := (Group.isDivisible_congr eDK).mp ‹_›
  refine le_antisymm (le_maxDivisibleSubgroup _ inferInstance) fun g hg ↦ ?_
  have hfst : ((maxDivisibleSubgroup G).map e.symm.toMonoidHom).map (MonoidHom.fst C D) = ⊥ :=
    IsReduced.eq_bot_of_isDivisible _ inferInstance
  have hc1 : (e.symm g).1 = 1 := Subgroup.mem_bot.mp (hfst ▸ ⟨e.symm g, ⟨g, hg, rfl⟩, rfl⟩)
  exact ⟨e.symm g, ⟨hc1, trivial⟩, e.apply_symm_apply g⟩

/-- Canonical isomorphism $C \simeq^* G \mathbin{/} D_{\max}(G)$ for $e : C \times D \simeq^* G$
with $C$ reduced and $D$ divisible. -/
noncomputable def reducedPartEquivOfProdEquiv (e : C × D ≃* G) :
    C ≃* G ⧸ maxDivisibleSubgroup G where
  toFun c := QuotientGroup.mk (e (c, 1))
  invFun := QuotientGroup.lift (maxDivisibleSubgroup G)
    ((MonoidHom.fst C D).comp e.symm.toMonoidHom) fun g hg ↦ by
      rw [← map_bot_prod_top_eq_maxDivisibleSubgroup e] at hg
      obtain ⟨p, hp, rfl⟩ := hg; change (e.symm (e p)).1 = 1; rw [e.symm_apply_apply]; exact hp.1
  left_inv c := by simp
  right_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (e ((e.symm g).1, 1)) =
      (QuotientGroup.mk g : G ⧸ maxDivisibleSubgroup G)
    rw [QuotientGroup.eq, ← map_bot_prod_top_eq_maxDivisibleSubgroup e]
    refine ⟨(1, (e.symm g).2), ⟨rfl, trivial⟩, ?_⟩
    calc e (1, (e.symm g).2)
        = e (((e.symm g).1, (1 : D))⁻¹ * ((e.symm g).1, (e.symm g).2)) := by
          congr 1; exact Prod.ext (inv_mul_cancel _).symm (by simp)
      _ = (e ((e.symm g).1, 1))⁻¹ * e (e.symm g) := by rw [map_mul, map_inv]
      _ = (e ((e.symm g).1, 1))⁻¹ * g := by rw [e.apply_symm_apply]
  map_mul' c₁ c₂ := by
    have h : (c₁ * c₂, (1 : D)) = (c₁, 1) * (c₂, 1) := Prod.ext rfl (mul_one 1).symm
    rw [h, map_mul, QuotientGroup.mk_mul]

/-- Forward evaluation of `CommGroup.reducedPartEquivOfProdEquiv`. -/
@[simp, grind =] theorem reducedPartEquivOfProdEquiv_apply (e : C × D ≃* G) (c : C) :
    reducedPartEquivOfProdEquiv e c = QuotientGroup.mk (e (c, 1)) := rfl

/-- Inverse evaluation of `CommGroup.reducedPartEquivOfProdEquiv` on `QuotientGroup.mk g`. -/
@[simp, grind =] theorem reducedPartEquivOfProdEquiv_symm_mk (e : C × D ≃* G) (g : G) :
    (reducedPartEquivOfProdEquiv e).symm (QuotientGroup.mk g) = (e.symm g).1 := rfl

/-- Boundedness of exponent transfers between $C$ and $G \mathbin{/} D_{\max}(G)$ along
$e : C \times D \simeq^* G$. -/
theorem exponentExists_of_prodEquiv_iff (e : C × D ≃* G) :
    Monoid.ExponentExists C ↔ Monoid.ExponentExists (G ⧸ maxDivisibleSubgroup G) := by
  let f := reducedPartEquivOfProdEquiv e
  exact ⟨fun ⟨n, hn, hkill⟩ ↦ ⟨n, hn, fun q ↦ by
      rw [← f.apply_symm_apply q, ← map_pow, hkill (f.symm q), map_one]⟩,
    fun ⟨n, hn, hkill⟩ ↦ ⟨n, hn, fun c ↦ f.injective (by rw [map_pow, hkill (f c), map_one])⟩⟩

end ProdSplitting

end CommGroup

end GreatestDivisibleAndReduced

section UlmAndFuchs

namespace AddCommGroup

/-- The *first Ulm subgroup* $A^1 := \bigcap_{n > 0} n \cdot A$ of $A$. -/
def firstUlmSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  ⨅ (n : ℕ) (_ : 0 < n), n • (⊤ : AddSubgroup A)

/-- Definitional unfolding of `AddCommGroup.firstUlmSubgroup`. -/
lemma firstUlmSubgroup_def (A : Type*) [AddCommGroup A] :
    firstUlmSubgroup A = ⨅ (n : ℕ) (_ : 0 < n), n • (⊤ : AddSubgroup A) := rfl

/-- Membership in `AddCommGroup.firstUlmSubgroup A`. -/
@[simp, grind =] theorem mem_firstUlmSubgroup_iff {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ firstUlmSubgroup A ↔ ∀ n : ℕ, 0 < n → ∃ y : A, n • y = x := by
  simp only [firstUlmSubgroup_def, AddSubgroup.mem_iInf,
    AddSubgroup.mem_smul_pointwise_iff_exists, AddSubgroup.mem_top, true_and]

/-- The *$p$-first Ulm subgroup* $A^{1, p} := \bigcap_{k \in \mathbb{N}} p^k \cdot A$ of $A$. -/
def pUlmSubgroup (p : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  ⨅ k : ℕ, (p ^ k) • (⊤ : AddSubgroup A)

/-- Definitional unfolding of `AddCommGroup.pUlmSubgroup`. -/
lemma pUlmSubgroup_def (p : ℕ) (A : Type*) [AddCommGroup A] :
    pUlmSubgroup p A = ⨅ k : ℕ, (p ^ k) • (⊤ : AddSubgroup A) := rfl

/-- Membership in `AddCommGroup.pUlmSubgroup p A`. -/
@[simp, grind =] theorem mem_pUlmSubgroup_iff {p : ℕ} {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ pUlmSubgroup p A ↔ ∀ k : ℕ, ∃ y : A, (p ^ k) • y = x := by
  simp only [pUlmSubgroup_def, AddSubgroup.mem_iInf,
    AddSubgroup.mem_smul_pointwise_iff_exists, AddSubgroup.mem_top, true_and]

/-- Whenever $0 < p$, `firstUlmSubgroup A ≤ pUlmSubgroup p A`. -/
theorem firstUlmSubgroup_le_pUlmSubgroup {p : ℕ} (hp : 0 < p) (A : Type*) [AddCommGroup A] :
    firstUlmSubgroup A ≤ pUlmSubgroup p A :=
  fun _ hx ↦ mem_pUlmSubgroup_iff.mpr fun k ↦ mem_firstUlmSubgroup_iff.mp hx (p ^ k) (pow_pos hp k)

private lemma exists_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, 0 < n → ∃ k d : ℕ, n = p ^ k * d ∧ p.Coprime d := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; by_cases hdvd : p ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hn
      obtain ⟨k, d, rfl, hcop⟩ := ih m (lt_mul_of_one_lt_left hm_pos hp.one_lt) hm_pos
      exact ⟨k + 1, d, by rw [pow_succ', mul_assoc], hcop⟩
    · exact ⟨0, n, (one_mul n).symm, hp.coprime_iff_not_dvd.mpr hdvd⟩

/-- On an additive $p$-group $A$ ($p$ prime), `firstUlmSubgroup A = pUlmSubgroup p A`. -/
theorem firstUlmSubgroup_eq_pUlmSubgroup_of_isAddPGroup {p : ℕ} (hp : p.Prime) {A : Type*}
    [AddCommGroup A] (hA : IsAddPGroup p A) : firstUlmSubgroup A = pUlmSubgroup p A := by
  refine le_antisymm (firstUlmSubgroup_le_pUlmSubgroup hp.pos A) fun x hx ↦ ?_
  rw [mem_firstUlmSubgroup_iff]; intro n hn
  obtain ⟨k, d, rfl, hcop⟩ := exists_pow_mul_coprime hp hn
  obtain ⟨z, rfl⟩ := mem_pUlmSubgroup_iff.mp hx k
  obtain ⟨r, hr⟩ := hA z
  obtain ⟨u, v, huv⟩ := (hcop.symm.pow_right r).isCoprime
  have hpr : ((p ^ r : ℕ) : ℤ) • z = 0 := by rwa [natCast_zsmul]
  refine ⟨u • z, ?_⟩
  have hdz : d • (u • z) = z := by
    calc d • (u • z) = (u * (d : ℤ)) • z := by rw [← natCast_zsmul, ← mul_zsmul, mul_comm]
      _ = (u * (d : ℤ) + v * ((p ^ r : ℕ) : ℤ)) • z - v • (((p ^ r : ℕ) : ℤ) • z) := by
          rw [add_zsmul, mul_zsmul z v, add_sub_cancel_right]
      _ = z := by rw [huv, one_zsmul, hpr, smul_zero, sub_zero]
  rw [mul_smul, hdz]

/-- **Kurosh's first-Ulm quotient theorem**: $(A \mathbin{/} A^1)^1 = \bot$. -/
@[simp] theorem firstUlmSubgroup_quotient_eq_bot (A : Type*) [AddCommGroup A] :
    firstUlmSubgroup (A ⧸ firstUlmSubgroup A) = ⊥ := by
  refine eq_bot_iff.mpr fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine (QuotientAddGroup.eq_zero_iff x).mpr (mem_firstUlmSubgroup_iff.mpr fun n hn ↦ ?_)
  obtain ⟨q', hq'⟩ := mem_firstUlmSubgroup_iff.mp hq n hn
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q'
  have hdiff : x - n • y ∈ firstUlmSubgroup A := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul,
      hq', sub_self]
  obtain ⟨z, hz⟩ := mem_firstUlmSubgroup_iff.mp hdiff n hn
  exact ⟨y + z, by rw [nsmul_add, hz, add_sub_cancel]⟩

/-- **Kurosh's $p$-Ulm quotient theorem**: $(A \mathbin{/} A^{1, p})^{1, p} = \bot$. -/
@[simp] theorem pUlmSubgroup_quotient_eq_bot (p : ℕ) (A : Type*) [AddCommGroup A] :
    pUlmSubgroup p (A ⧸ pUlmSubgroup p A) = ⊥ := by
  refine eq_bot_iff.mpr fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine (QuotientAddGroup.eq_zero_iff x).mpr (mem_pUlmSubgroup_iff.mpr fun k ↦ ?_)
  obtain ⟨q', hq'⟩ := mem_pUlmSubgroup_iff.mp hq k
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q'
  have hdiff : x - (p ^ k) • y ∈ pUlmSubgroup p A := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul,
      hq', sub_self]
  obtain ⟨z, hz⟩ := mem_pUlmSubgroup_iff.mp hdiff k
  exact ⟨y + z, by rw [nsmul_add, hz, add_sub_cancel]⟩

/-- Every additive commutative group with `firstUlmSubgroup A = ⊥` is reduced. -/
theorem isReduced_of_firstUlmSubgroup_eq_bot {A : Type*} [AddCommGroup A]
    (h : firstUlmSubgroup A = ⊥) : IsReduced A where
  eq_bot_of_isDivisible H hH := eq_bot_iff.mpr fun x hx ↦ by
    have hxU : x ∈ firstUlmSubgroup A := mem_firstUlmSubgroup_iff.mpr fun n hn ↦
      let ⟨y, hy⟩ := hH.exists_nsmul_eq ⟨x, hx⟩ n hn; ⟨y.val, congrArg Subtype.val hy⟩
    exact h ▸ hxU

/-- Every additive commutative group with `pUlmSubgroup p A = ⊥` ($0 < p$) is reduced. -/
theorem isReduced_of_pUlmSubgroup_eq_bot {p : ℕ} {A : Type*} [AddCommGroup A] (hp : 0 < p)
    (h : pUlmSubgroup p A = ⊥) : IsReduced A :=
  isReduced_of_firstUlmSubgroup_eq_bot
    (eq_bot_iff.mpr ((firstUlmSubgroup_le_pUlmSubgroup hp A).trans h.le))

/-- **Kurosh §27 unbounded-exponent persistence**: if $A$ is a reduced additive $p$-group ($p$
prime) of unbounded exponent, then $A \mathbin{/} A^{1, p}$ also has unbounded exponent. -/
theorem not_exponentExists_quotient_pUlmSubgroup {p : ℕ} {A : Type*} [AddCommGroup A]
    [hRed : IsReduced A] (hp : p.Prime) (hpA : IsAddPGroup p A)
    (hunb : ¬ AddMonoid.ExponentExists A) :
    ¬ AddMonoid.ExponentExists (A ⧸ pUlmSubgroup p A) := by
  rintro ⟨n, hn, hkill⟩
  obtain ⟨m, d, rfl, hcop⟩ := exists_pow_mul_coprime hp hn
  have hpm_kill : ∀ q : A ⧸ pUlmSubgroup p A, (p ^ m) • q = 0 := fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r, hr⟩ := hpA a
    have hpr : (p ^ r) • ((p ^ m) • (QuotientAddGroup.mk a : A ⧸ pUlmSubgroup p A)) = 0 := by
      rw [← mul_smul, mul_comm, mul_smul, ← QuotientAddGroup.mk_nsmul, hr,
        QuotientAddGroup.mk_zero, nsmul_zero]
    have hd : d • ((p ^ m) • (QuotientAddGroup.mk a : A ⧸ pUlmSubgroup p A)) = 0 := by
      rw [← mul_smul, mul_comm d (p ^ m)]; exact hkill _
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
      (AddSubgroup.mem_bot.mpr hpr) (AddSubgroup.mem_bot.mpr hd) (hcop.pow_left r))
  let H : AddSubgroup A := (p ^ m) • (⊤ : AddSubgroup A)
  have hHU : H ≤ pUlmSubgroup p A := fun _ ⟨a, _, ha⟩ ↦
    ha ▸ (QuotientAddGroup.eq_zero_iff _).mp (hpm_kill (QuotientAddGroup.mk a))
  have hHP : IsAddPGroup p H := fun x ↦ let ⟨r, hr⟩ := hpA x.val; ⟨r, Subtype.ext hr⟩
  have hHdiv : IsDivisible H := isDivisible_of_isAddPGroup hp hHP fun x ↦ by
    obtain ⟨z, hz⟩ := mem_pUlmSubgroup_iff.mp (hHU x.property) (m + 1)
    exact ⟨⟨(p ^ m) • z, AddSubgroup.smul_mem_pointwise_smul z (p ^ m) ⊤ trivial⟩,
      Subtype.ext (by change p • ((p ^ m) • z) = x.val; rw [← mul_smul, ← pow_succ']; exact hz)⟩
  have hHbot : H = ⊥ := hRed.eq_bot_of_isDivisible H hHdiv
  exact hunb ⟨p ^ m, pow_pos hp.pos m, fun a ↦
    AddSubgroup.mem_bot.mp (hHbot ▸ AddSubgroup.smul_mem_pointwise_smul a (p ^ m) ⊤ trivial)⟩

/-- Corollary of `not_exponentExists_quotient_pUlmSubgroup` for `firstUlmSubgroup A`. -/
theorem not_exponentExists_quotient_firstUlmSubgroup {p : ℕ} {A : Type*} [AddCommGroup A]
    [IsReduced A] (hp : p.Prime) (hpA : IsAddPGroup p A) (hunb : ¬ AddMonoid.ExponentExists A) :
    ¬ AddMonoid.ExponentExists (A ⧸ firstUlmSubgroup A) := by
  let e := QuotientAddGroup.quotientAddEquivOfEq
    (firstUlmSubgroup_eq_pUlmSubgroup_of_isAddPGroup hp hpA)
  intro ⟨n, hn, hkill⟩
  exact not_exponentExists_quotient_pUlmSubgroup hp hpA hunb
    ⟨n, hn, fun q ↦ e.symm.injective (by rw [map_nsmul, hkill (e.symm q), map_zero])⟩

private lemma exists_pow_smul_ne_zero_pSocle {p : ℕ} {A : Type*} [AddCommGroup A]
    (hpA : IsAddPGroup p A) {w : A} (hw : w ≠ 0) :
    ∃ j : ℕ, (p ^ j) • w ≠ 0 ∧ p • ((p ^ j) • w) = 0 := by
  suffices h : ∀ t : ℕ, (p ^ t) • w = 0 → ∃ j : ℕ, (p ^ j) • w ≠ 0 ∧ p • ((p ^ j) • w) = 0 by
    obtain ⟨t, ht⟩ := hpA w; exact h t ht
  intro t; induction t with
  | zero => intro h0; rw [pow_zero, one_smul] at h0; exact (hw h0).elim
  | succ t ih =>
    intro hsucc; by_cases hpt : (p ^ t) • w = 0
    · exact ih hpt
    · exact ⟨t, hpt, by rwa [← mul_smul, ← pow_succ']⟩

private noncomputable def directSumUnitZModLinearEquiv (N : ℕ) :
    (⨁ _ : Unit, ZMod N) ≃ₗ[ZMod N] ZMod N where
  toFun := DirectSum.component (ZMod N) Unit (fun _ ↦ ZMod N) ()
  invFun := DirectSum.lof (ZMod N) Unit (fun _ ↦ ZMod N) ()
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by ext u; cases u; rfl
  right_inv c := by simp

/-- **Fuchs §65 cyclic direct-summand extraction**: in any additive $p$-group $A$ ($p$ prime) of
unbounded exponent with `pUlmSubgroup p A = ⊥`, for every $N \in \mathbb{N}$ there exist
$m \ge \max(N, 1)$, $a \in A$ of order $p^m$, and $r : A \to^+ \mathbb{Z}/p^m\mathbb{Z}$ with
$r(a) = 1$ such that $\mathbb{Z}a$ and $\ker r$ are complementary subgroups and $\ker r$ remains an
unbounded additive $p$-group with trivial $p$-Ulm subgroup. -/
theorem exists_cyclic_retraction_of_pUlmSubgroup_eq_bot {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hpA : IsAddPGroup p A) (hulm : pUlmSubgroup p A = ⊥)
    (hunb : ¬ AddMonoid.ExponentExists A) (N : ℕ) :
    ∃ (m : ℕ) (a : A) (r : A →+ ZMod (p ^ m)),
      N ≤ m ∧ 1 ≤ m ∧ addOrderOf a = p ^ m ∧ r a = 1 ∧
      IsCompl (AddSubgroup.zmultiples a) r.ker ∧
      IsAddPGroup p r.ker ∧ pUlmSubgroup p r.ker = ⊥ ∧
      ¬ AddMonoid.ExponentExists r.ker := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let N' : ℕ := max N 1
  have hex_y : ∃ y : A, (p ^ (N' - 1)) • y ≠ 0 := by
    by_contra! h; exact hunb ⟨p ^ (N' - 1), pow_pos hp.pos _, h⟩
  obtain ⟨y, hy⟩ := hex_y
  obtain ⟨j, hs_ne, hs_p⟩ := exists_pow_smul_ne_zero_pSocle hpA hy
  let s : A := (p ^ j) • ((p ^ (N' - 1)) • y)
  have hs_mem_N' : ∃ z : A, (p ^ (N' - 1)) • z = s :=
    ⟨(p ^ j) • y, by dsimp [s]; rw [← mul_smul, mul_comm, mul_smul]⟩
  have hex_not : ∃ k : ℕ, ¬ ∃ z : A, (p ^ k) • z = s := by
    by_contra! hall; exact hs_ne (AddSubgroup.mem_bot.mp (hulm ▸ mem_pUlmSubgroup_iff.mpr hall))
  let m : ℕ := Nat.find hex_not
  have hm_spec : ¬ ∃ z : A, (p ^ m) • z = s := Nat.find_spec hex_not
  have hm_ge : N' ≤ m := by
    by_contra hlt
    have hle : m ≤ N' - 1 := by omega
    obtain ⟨z₀, hz₀⟩ := hs_mem_N'
    refine hm_spec ⟨(p ^ (N' - 1 - m)) • z₀, ?_⟩
    rw [← mul_smul, ← pow_add, add_comm, Nat.sub_add_cancel hle, hz₀]
  have hm_one : 1 ≤ m := (le_max_right N 1).trans hm_ge
  obtain ⟨a, ha⟩ : ∃ a : A, (p ^ (m - 1)) • a = s :=
    not_not.mp (Nat.find_min hex_not (by omega : m - 1 < m))
  have hpm_a : (p ^ m) • a = 0 := by
    have hpow : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_one).symm
    rw [hpow, pow_succ', mul_smul, ha, hs_p]
  have hord_a : addOrderOf a = p ^ m := by
    have hpow : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_one).symm
    rw [hpow]; exact addOrderOf_eq_prime_pow (ha.symm ▸ hs_ne) (hpow ▸ hpm_a)
  let Msub : AddSubgroup A := (p ^ m) • (⊤ : AddSubgroup A)
  have hdisj_M : AddSubgroup.zmultiples a ⊓ Msub = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hx_zm, hx_M⟩ ↦ ?_
    change x = 0; by_contra hx0
    obtain ⟨k, hk_x⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_zm
    obtain ⟨b, -, hb⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists x (p ^ m) ⊤).mp hx_M
    have hpm_pos : (0 : ℤ) < (p ^ m : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos m)
    have hpm_z : ((p ^ m : ℕ) : ℤ) • a = 0 := by rwa [natCast_zsmul]
    let k₀ : ℕ := (k % ((p ^ m : ℕ) : ℤ)).toNat
    have hk₀_lt : k₀ < p ^ m := by
      have h1 := Int.emod_lt_of_pos k hpm_pos
      have h2 := Int.emod_nonneg k hpm_pos.ne'; omega
    have hk₀_eq : k₀ • a = x := by
      have hdiv := Int.emod_add_mul_ediv k ((p ^ m : ℕ) : ℤ)
      rw [← Int.toNat_of_nonneg (Int.emod_nonneg k hpm_pos.ne')] at hdiv
      rw [← hk_x]; conv_rhs => rw [← hdiv, add_zsmul, mul_comm, mul_zsmul, hpm_z,
        smul_zero, add_zero, natCast_zsmul]
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ hx0 (by rw [← hk₀_eq, h0, zero_smul])
    obtain ⟨i, d, hk₀_fac, hcop⟩ := exists_pow_mul_coprime hp hk₀_pos
    have hi_lt : i < m := by
      by_contra hmi
      have hle1 : p ^ m ≤ p ^ i := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hmi)
      have hle2 : p ^ i ≤ k₀ := hk₀_fac ▸ Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at hk₀_fac; omega)
      omega
    have hds : d • s = (p ^ m) • ((p ^ (m - 1 - i)) • b) := by
      calc d • s = (d * p ^ (m - 1)) • a := by rw [mul_smul, ha]
        _ = (p ^ (m - 1 - i)) • ((p ^ i * d) • a) := by
            rw [← mul_smul]; congr 1
            have hexp : p ^ (m - 1) = p ^ (m - 1 - i) * p ^ i := by
              rw [← pow_add]; congr 1; omega
            rw [hexp]; ring
        _ = (p ^ (m - 1 - i)) • ((p ^ m) • b) := by rw [← hk₀_fac, hk₀_eq, ← hb]
        _ = (p ^ m) • ((p ^ (m - 1 - i)) • b) := by rw [← mul_smul, mul_comm, mul_smul]
    obtain ⟨u, v, huv⟩ := hcop.symm.isCoprime
    have hs_eq : (p ^ m) • (u • ((p ^ (m - 1 - i)) • b)) = s := by
      have hps_z : (p : ℤ) • s = 0 := by rwa [natCast_zsmul]
      calc (p ^ m) • (u • ((p ^ (m - 1 - i)) • b))
          = u • ((p ^ m) • ((p ^ (m - 1 - i)) • b)) := smul_comm (p ^ m) u _
        _ = (u * (d : ℤ)) • s := by rw [← hds, ← natCast_zsmul s d, ← mul_zsmul]
        _ = (u * (d : ℤ) + v * (p : ℤ)) • s - v • ((p : ℤ) • s) := by
            rw [add_zsmul, mul_zsmul s v, add_sub_cancel_right]
        _ = s := by rw [huv, one_zsmul, hps_z, smul_zero, sub_zero]
    exact hm_spec ⟨_, hs_eq⟩
  have _ : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let π : A →+ A ⧸ Msub := QuotientAddGroup.mk' Msub
  have hQ_bound : ∀ q : A ⧸ Msub, (p ^ m) • q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.smul_mem_pointwise_smul x (p ^ m) ⊤ trivial)
  let ε₀ : ZMod (p ^ m) →+ A ⧸ Msub := zmodEvalHom hQ_bound (π a)
  have hε_inj : Function.Injective ε₀ := (injective_iff_map_eq_zero ε₀).mpr fun c hc ↦ by
    change zmodEvalHom hQ_bound (π a) c = 0 at hc
    rw [zmodEvalHom_eq_val_nsmul, ← map_nsmul] at hc
    have hmemM : c.val • a ∈ Msub := (QuotientAddGroup.eq_zero_iff _).mp hc
    have hmemZ : c.val • a ∈ AddSubgroup.zmultiples a := ⟨c.val, natCast_zsmul a c.val⟩
    have hc_a : c.val • a = 0 := AddSubgroup.mem_bot.mp (hdisj_M ▸ ⟨hmemZ, hmemM⟩)
    have hdvd : p ^ m ∣ c.val := by
      have hdvd' := addOrderOf_dvd_of_nsmul_eq_zero hc_a; rwa [hord_a] at hdvd'
    exact (ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt c))
  let _ : Module (ZMod (p ^ m)) (A ⧸ Msub) := AddCommGroup.zmodModule hQ_bound
  let eUnit := directSumUnitZModLinearEquiv (p ^ m)
  obtain ⟨g_ext, hg_ext⟩ := (Module.Baer.directSum_zmod Unit (p ^ m)).extension_property
    (ε₀.toZModLinearMap (p ^ m)) hε_inj eUnit.symm.toLinearMap
  let r : A →+ ZMod (p ^ m) := (eUnit.toLinearMap.comp g_ext).toAddMonoidHom.comp π
  have hra : r a = 1 := by
    have h1 : g_ext.toAddMonoidHom (ε₀ 1) = eUnit.symm 1 := LinearMap.congr_fun hg_ext 1
    have hε1 : ε₀ 1 = π a := zmodEvalHom_one hQ_bound (π a)
    change eUnit (g_ext.toAddMonoidHom (π a)) = 1
    rw [← hε1, h1]; exact eUnit.apply_symm_apply 1
  have hcompl : IsCompl (AddSubgroup.zmultiples a) r.ker := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxz, hxk⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hxz
      have hrk : (k : ZMod (p ^ m)) = 0 := by
        simpa [hra] using (AddMonoidHom.mem_ker.mp hxk : r (k • a) = 0)
      obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k (p ^ m)).mp hrk
      rw [mul_comm, mul_zsmul, natCast_zsmul, hpm_a, smul_zero]; exact rfl
    · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (r x)
      refine AddSubgroup.mem_sup.mpr ⟨k • a, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩,
        x - k • a, ?_, add_sub_cancel _ _⟩
      rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hra, zsmul_one, hk, sub_self]
  have hp_ker : IsAddPGroup p r.ker := fun x ↦ let ⟨t, ht⟩ := hpA x.val; ⟨t, Subtype.ext ht⟩
  have hulm_ker : pUlmSubgroup p r.ker = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subtype.ext <| by
    have hxA : x.val ∈ pUlmSubgroup p A := mem_pUlmSubgroup_iff.mpr fun k ↦
      let ⟨y, hy⟩ := mem_pUlmSubgroup_iff.mp hx k; ⟨y.val, congrArg Subtype.val hy⟩
    exact AddSubgroup.mem_bot.mp (hulm ▸ hxA)
  have hunb_ker : ¬ AddMonoid.ExponentExists r.ker := by
    rintro ⟨n, hn, hkill⟩
    refine hunb ⟨p ^ m * n, Nat.mul_pos (pow_pos hp.pos m) hn, fun x ↦ ?_⟩
    have hx_sup : x ∈ AddSubgroup.zmultiples a ⊔ r.ker :=
      (codisjoint_iff.mp hcompl.codisjoint).symm ▸ (trivial : x ∈ ⊤)
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx_sup
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    have hu0 : (p ^ m * n) • (k • a) = 0 := by
      rw [mul_comm, mul_smul, smul_comm (p ^ m) k a, hpm_a, smul_zero, nsmul_zero]
    have hv0 : (p ^ m * n) • v = 0 := by
      have hnv : n • v = 0 := congrArg Subtype.val (hkill ⟨v, hv⟩)
      rw [mul_smul, hnv, nsmul_zero]
    rw [nsmul_add, hu0, hv0, add_zero]
  exact ⟨m, a, r, (le_max_left N 1).trans hm_ge, hm_one, hord_a, hra, hcompl, hp_ker,
    hulm_ker, hunb_ker⟩

end AddCommGroup

end UlmAndFuchs

section Witnesses

namespace AddCommGroup

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- The additive group $\mathbb{Z}$ of integers is reduced. -/
instance instIsReducedInt : IsReduced ℤ where
  eq_bot_of_isDivisible H hH := eq_bot_iff.mpr fun x hx ↦ by
    change x = 0; by_contra hx0
    obtain ⟨y, hy⟩ := hH.exists_nsmul_eq ⟨x, hx⟩ (2 ^ x.natAbs) (pow_pos Nat.two_pos _)
    have hyx : (2 ^ x.natAbs : ℤ) * y.val = x := by
      simpa only [AddSubgroup.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg Subtype.val hy
    have habs : 2 ^ x.natAbs * y.val.natAbs = x.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hyx
    have hy_pos : 1 ≤ y.val.natAbs := Nat.pos_of_ne_zero fun hy0 ↦
      hx0 (by rw [← hyx, Int.natAbs_eq_zero.mp hy0, mul_zero])
    have hle : 2 ^ x.natAbs ≤ x.natAbs :=
      (Nat.le_mul_of_pos_right (2 ^ x.natAbs) hy_pos).trans_eq habs
    exact (lt_two_pow_self x.natAbs).not_ge hle

/-- The additive group $\mathbb{Q}$ of rational numbers is not reduced. -/
theorem not_isReduced_rat : ¬ IsReduced ℚ := fun h ↦
  let _ : Subsingleton ℚ := @subsingleton_of_isDivisible_of_isReduced ℚ _ inferInstance h
  zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2^{n + 1}\mathbb{Z}$ is an additive $2$-group. -/
theorem isAddPGroup_two_directSum_zmod_pow_succ :
    IsAddPGroup 2 (⨁ n : ℕ, ZMod (2 ^ (n + 1))) := fun x ↦ by
  classical
  refine ⟨x.support.sup (fun n ↦ n + 1), DFinsupp.ext fun n ↦ ?_⟩
  rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
  by_cases hn : n ∈ x.support
  · obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 (Finset.le_sup (f := fun m ↦ m + 1) hn)
    have hkill : (2 ^ (n + 1)) • x n = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (n + 1))), ZMod.natCast_self, zero_smul]
    rw [hd, mul_comm, mul_smul, hkill, nsmul_zero]
  · rw [DFinsupp.notMem_support_iff.mp hn, nsmul_zero]

/-- The $2$-first Ulm subgroup of $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2^{n + 1}\mathbb{Z}$ is
trivial. -/
theorem pUlmSubgroup_two_directSum_zmod_pow_succ :
    pUlmSubgroup 2 (⨁ n : ℕ, ZMod (2 ^ (n + 1))) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ DFinsupp.ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := mem_pUlmSubgroup_iff.mp hx (n + 1)
  have hyn := DFunLike.congr_fun hy n
  rw [DFinsupp.nsmul_apply, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (n + 1))), ZMod.natCast_self,
    zero_smul] at hyn
  exact hyn.symm

/-- $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2^{n + 1}\mathbb{Z}$ is reduced. -/
theorem isReduced_directSum_zmod_pow_succ : IsReduced (⨁ n : ℕ, ZMod (2 ^ (n + 1))) :=
  isReduced_of_pUlmSubgroup_eq_bot Nat.two_pos pUlmSubgroup_two_directSum_zmod_pow_succ

/-- $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2^{n + 1}\mathbb{Z}$ has unbounded exponent. -/
theorem not_exponentExists_directSum_zmod_pow_succ :
    ¬ AddMonoid.ExponentExists (⨁ n : ℕ, ZMod (2 ^ (n + 1))) := by
  rintro ⟨m, hm_pos, hkill⟩
  let e : ⨁ n : ℕ, ZMod (2 ^ (n + 1)) := DirectSum.of (fun n : ℕ ↦ ZMod (2 ^ (n + 1))) m 1
  have hm_eq := DFunLike.congr_fun (hkill e) m
  rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply, DirectSum.of_eq_same, nsmul_one] at hm_eq
  have hdvd : 2 ^ (m + 1) ∣ m := (ZMod.natCast_eq_zero_iff m (2 ^ (m + 1))).mp hm_eq
  have hle : 2 ^ (m + 1) ≤ m := Nat.le_of_dvd hm_pos hdvd
  have hlt : m < 2 ^ (m + 1) := (lt_two_pow_self m).trans (by rw [pow_succ]; omega)
  exact hlt.not_ge hle

end AddCommGroup

end Witnesses

end
