module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Submonoids, Subgroups, Restriction Equivalences, and Coset Ideal Quotients in Power Monoids

This module characterizes idempotent elements of `ReducedPowerMonoid` and
`ReducedAddPowerMonoid` on $M$ as submonoids of $M$ (and, in torsion or finite groups, as
subgroups), establishes subgroup absorption laws, constructs the canonical subgroup restriction
equivalences $\{X \in \mathcal{P}_1(G) \mid X \subseteq H\} \simeq^* \mathcal{P}_1(H)$ and
$\{X \in \mathcal{P}_0(G) \mid X \subseteq H\} \simeq^+ \mathcal{P}_0(H)$, and constructs the
coset ideal monoid $\mathcal{P}_{0, H}(G) = \{X \in \mathcal{P}_0(G) \mid H + X = X\}$ together
with its canonical quotient isomorphism $\mathcal{P}_{0, H}(G) \simeq^+ \mathcal{P}_0(G / H)$.

## Main declarations

- `ReducedPowerMonoid.ofSubmonoid`, `ReducedAddPowerMonoid.ofAddSubmonoid`,
  `ReducedPowerMonoid.ofSubgroup`, `ReducedAddPowerMonoid.ofAddSubgroup`: canonical embeddings of
  submonoids and subgroups into reduced power monoids, with characterizations
  `ReducedPowerMonoid.mul_self_eq_iff_exists_submonoid` /
  `ReducedAddPowerMonoid.add_self_eq_iff_exists_addSubmonoid` and torsion/finite subgroup
  characterizations `ReducedPowerMonoid.mul_self_eq_iff_exists_subgroup` /
  `ReducedAddPowerMonoid.add_self_eq_iff_exists_addSubgroup`.
- `ReducedPowerMonoid.SubgroupSubset`, `ReducedAddPowerMonoid.AddSubgroupSubset`,
  `ReducedPowerMonoid.subgroupSubsetMulEquiv`, `ReducedAddPowerMonoid.addSubgroupSubsetAddEquiv`:
  the monoid of subsets in $\mathcal{P}_1(G)$ (resp. $\mathcal{P}_0(G)$) contained in a subgroup
  $H \le G$ and its canonical isomorphism with $\mathcal{P}_1(H)$ (resp. $\mathcal{P}_0(H)$).
- `ReducedPowerMonoid.CosetIdeal`, `ReducedAddPowerMonoid.CosetIdeal`,
  `ReducedPowerMonoid.cosetIdealEquivQuotient`,
  `ReducedAddPowerMonoid.cosetIdealAddEquivQuotient`: the monoid of elements left-divisible by $H$
  (via `Dvd` on `ReducedPowerMonoid.ofSubgroup` or `ReducedAddPowerMonoid.AddDvd` on
  `ReducedAddPowerMonoid.ofAddSubgroup`, equivalently $H \cdot X = X$ or $H + X = X$) with
  identity $H$, and its canonical isomorphism with the reduced power monoid of the quotient
  group $G / H$ for normal $H$.
-/

@[expose] public section

section SubmonoidIdempotents

namespace ReducedPowerMonoid

/-- Viewing a submonoid $S \le M$ as an element of `ReducedPowerMonoid` on $M$. -/
@[to_additive
/-- Viewing an additive submonoid $S \le M$ as an element of `ReducedAddPowerMonoid` on $M$. -/]
def ofSubmonoid {M : Type*} [MulOneClass M] (S : Submonoid M) : ReducedPowerMonoid M :=
  ⟨S, S.one_mem⟩

/-- Definitional unfolding of `ReducedPowerMonoid.ofSubmonoid`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.ofAddSubmonoid`. -/]
lemma ofSubmonoid_def {M : Type*} [MulOneClass M] (S : Submonoid M) :
    ofSubmonoid S = ⟨(S : Set M), S.one_mem⟩ := rfl

/-- The underlying set of `ReducedPowerMonoid.ofSubmonoid S` is `(S : Set M)`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedAddPowerMonoid.ofAddSubmonoid S` is `(S : Set M)`. -/]
lemma coe_ofSubmonoid {M : Type*} [MulOneClass M] (S : Submonoid M) :
    (ofSubmonoid S : Set M) = S := rfl

/-- Membership in `ReducedPowerMonoid.ofSubmonoid S` coincides with membership in `S`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedAddPowerMonoid.ofAddSubmonoid S` coincides with membership in `S`. -/]
lemma mem_ofSubmonoid {M : Type*} [MulOneClass M] {S : Submonoid M} {x : M} :
    x ∈ ofSubmonoid S ↔ x ∈ S := Iff.rfl

/-- Two submonoids of $M$ yield the same element of $\mathcal{P}_1(M)$ if and only if they
coincide. -/
@[to_additive (attr := simp, grind =)
/-- Two additive submonoids of $M$ yield the same element of $\mathcal{P}_0(M)$ if and only if
they coincide. -/]
lemma ofSubmonoid_inj {M : Type*} [MulOneClass M] {S₁ S₂ : Submonoid M} :
    ofSubmonoid S₁ = ofSubmonoid S₂ ↔ S₁ = S₂ := by
  simp only [← SetLike.coe_set_eq, coe_ofSubmonoid]

/-- Viewing submonoids of $M$ as elements of $\mathcal{P}_1(M)$ via
`ReducedPowerMonoid.ofSubmonoid` is injective. -/
@[to_additive
/-- Viewing additive submonoids of $M$ as elements of $\mathcal{P}_0(M)$ via
`ReducedAddPowerMonoid.ofAddSubmonoid` is injective. -/]
lemma ofSubmonoid_injective {M : Type*} [MulOneClass M] :
    Function.Injective (ofSubmonoid (M := M)) :=
  fun _ _ ↦ ofSubmonoid_inj.mp

/-- The trivial submonoid $\bot \le M$ maps to the identity element $\{1\}$ in
$\mathcal{P}_1(M)$. -/
@[to_additive (attr := simp, grind =)
/-- The trivial additive submonoid $\bot \le M$ maps to the zero element $\{0\}$ in
$\mathcal{P}_0(M)$. -/]
lemma ofSubmonoid_bot {M : Type*} [MulOneClass M] :
    ofSubmonoid (⊥ : Submonoid M) = 1 :=
  SetLike.coe_injective Submonoid.coe_bot

/-- The improper submonoid $\top \le M$ maps to the universal set $M$ in $\mathcal{P}_1(M)$. -/
@[to_additive (attr := simp, grind =)
/-- The improper additive submonoid $\top \le M$ maps to the universal set $M$ in
$\mathcal{P}_0(M)$. -/]
lemma ofSubmonoid_top {M : Type*} [MulOneClass M] :
    ofSubmonoid (⊤ : Submonoid M) = univ :=
  SetLike.coe_injective Submonoid.coe_top

/-- Every submonoid $S \le M$ is idempotent under pointwise multiplication in $\mathcal{P}_1(M)$:
$S \cdot S = S$. -/
@[to_additive (attr := simp, grind =)
/-- Every additive submonoid $S \le M$ is idempotent under pointwise addition in
$\mathcal{P}_0(M)$: $S + S = S$. -/]
lemma ofSubmonoid_mul_self {M : Type*} [MulOneClass M] (S : Submonoid M) :
    ofSubmonoid S * ofSubmonoid S = ofSubmonoid S := by
  ext x
  simp only [mem_mul, mem_ofSubmonoid]
  exact ⟨fun ⟨_, ha, _, hb, h⟩ ↦ h ▸ S.mul_mem ha hb, fun hx ↦ ⟨1, S.one_mem, x, hx, one_mul x⟩⟩

/-- Every submonoid $S \le M$ yields an idempotent element of `ReducedPowerMonoid M`. -/
@[to_additive isAddIdempotentElem_ofAddSubmonoid
/-- Every additive submonoid $S \le M$ yields an additively idempotent element of
`ReducedAddPowerMonoid M`. -/]
lemma isIdempotentElem_ofSubmonoid {M : Type*} [MulOneClass M] (S : Submonoid M) :
    IsIdempotentElem (ofSubmonoid S) :=
  ofSubmonoid_mul_self S

/-- In any `MulOneClass` $M$, an element $X \in \mathcal{P}_1(M)$ satisfies $X \cdot X = X$ if and
only if $X$ is the underlying carrier of a submonoid $S \le M$. -/
@[to_additive
/-- In any `AddZeroClass` $M$, an element $X \in \mathcal{P}_0(M)$ satisfies $X + X = X$ if and
only if $X$ is the underlying carrier of an additive submonoid $S \le M$. -/]
lemma mul_self_eq_iff_exists_submonoid {M : Type*} [MulOneClass M] {X : ReducedPowerMonoid M} :
    X * X = X ↔ ∃ S : Submonoid M, ofSubmonoid S = X := by
  constructor
  · intro h
    refine ⟨{
      carrier := X
      one_mem' := X.one_mem
      mul_mem' := fun {a b} ha hb ↦ ?_ }, rfl⟩
    have hmem : a * b ∈ X * X := mem_mul.mpr ⟨a, ha, b, hb, rfl⟩
    rwa [h] at hmem
  · rintro ⟨S, rfl⟩
    exact ofSubmonoid_mul_self S

/-- An element of `ReducedPowerMonoid M` is idempotent if and only if it comes from a submonoid
of `M`. -/
@[to_additive isAddIdempotentElem_iff_exists_addSubmonoid
/-- An element of `ReducedAddPowerMonoid M` is additively idempotent if and only if it comes from
an additive submonoid of `M`. -/]
lemma isIdempotentElem_iff_exists_submonoid {M : Type*} [MulOneClass M]
    {X : ReducedPowerMonoid M} :
    IsIdempotentElem X ↔ ∃ S : Submonoid M, ofSubmonoid S = X :=
  mul_self_eq_iff_exists_submonoid

end ReducedPowerMonoid

end SubmonoidIdempotents

section SubgroupIdempotentsAndAbsorption

/-- In a torsion group $G$, every submonoid $S \le G$ is the underlying submonoid of a subgroup
$H \le G$. -/
@[to_additive
/-- In a torsion additive group $G$, every additive submonoid $S \le G$ is the underlying additive
submonoid of an additive subgroup $H \le G$. -/]
lemma Submonoid.exists_subgroup_of_isMulTorsion {G : Type*} [Group G] (hG : IsMulTorsion G)
    (S : Submonoid G) : ∃ H : Subgroup G, H.toSubmonoid = S := by
  refine ⟨{
    toSubmonoid := S
    inv_mem' := fun {x} hx ↦ ?_ }, rfl⟩
  have hpos : 0 < orderOf x := (hG x).orderOf_pos
  have hpow : x ^ (orderOf x - 1) ∈ S := S.pow_mem hx (orderOf x - 1)
  have heq : x ^ (orderOf x - 1) = x⁻¹ := by
    apply mul_left_cancel (a := x)
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one, mul_inv_cancel]
  rwa [heq] at hpow

namespace ReducedPowerMonoid

/-- Viewing a subgroup $H \le G$ as an element of `ReducedPowerMonoid` on $G$. -/
@[to_additive
/-- Viewing an additive subgroup $H \le G$ as an element of `ReducedAddPowerMonoid` on $G$. -/]
def ofSubgroup {G : Type*} [Group G] (H : Subgroup G) : ReducedPowerMonoid G :=
  ⟨H, H.one_mem⟩

/-- Definitional unfolding of `ReducedPowerMonoid.ofSubgroup`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.ofAddSubgroup`. -/]
lemma ofSubgroup_def {G : Type*} [Group G] (H : Subgroup G) :
    ofSubgroup H = ⟨(H : Set G), H.one_mem⟩ := rfl

/-- The underlying set of `ReducedPowerMonoid.ofSubgroup H` is `(H : Set G)`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedAddPowerMonoid.ofAddSubgroup H` is `(H : Set G)`. -/]
lemma coe_ofSubgroup {G : Type*} [Group G] (H : Subgroup G) :
    (ofSubgroup H : Set G) = H := rfl

/-- Membership in `ReducedPowerMonoid.ofSubgroup H` coincides with membership in `H`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedAddPowerMonoid.ofAddSubgroup H` coincides with membership in `H`. -/]
lemma mem_ofSubgroup {G : Type*} [Group G] {H : Subgroup G} {x : G} :
    x ∈ ofSubgroup H ↔ x ∈ H := Iff.rfl

/-- Viewing a subgroup in `ReducedPowerMonoid G` agrees with viewing its underlying submonoid. -/
@[to_additive
/-- Viewing an additive subgroup in `ReducedAddPowerMonoid G` agrees with viewing its underlying
additive submonoid. -/]
lemma ofSubgroup_eq_ofSubmonoid {G : Type*} [Group G] (H : Subgroup G) :
    ofSubgroup H = ofSubmonoid H.toSubmonoid := rfl

/-- Two subgroups of $G$ yield the same element of $\mathcal{P}_1(G)$ if and only if they
coincide. -/
@[to_additive (attr := simp, grind =)
/-- Two additive subgroups of $G$ yield the same element of $\mathcal{P}_0(G)$ if and only if they
coincide. -/]
lemma ofSubgroup_inj {G : Type*} [Group G] {H₁ H₂ : Subgroup G} :
    ofSubgroup H₁ = ofSubgroup H₂ ↔ H₁ = H₂ := by
  simp only [← SetLike.coe_set_eq, coe_ofSubgroup]

/-- Viewing subgroups of $G$ as elements of $\mathcal{P}_1(G)$ via `ReducedPowerMonoid.ofSubgroup`
is injective. -/
@[to_additive
/-- Viewing additive subgroups of $G$ as elements of $\mathcal{P}_0(G)$ via
`ReducedAddPowerMonoid.ofAddSubgroup` is injective. -/]
lemma ofSubgroup_injective {G : Type*} [Group G] :
    Function.Injective (ofSubgroup (G := G)) :=
  fun _ _ ↦ ofSubgroup_inj.mp

/-- The trivial subgroup $\bot \le G$ maps to the identity element $\{1\}$ in $\mathcal{P}_1(G)$. -/
@[to_additive (attr := simp, grind =)
/-- The trivial additive subgroup $\bot \le G$ maps to the zero element $\{0\}$ in
$\mathcal{P}_0(G)$. -/]
lemma ofSubgroup_bot {G : Type*} [Group G] :
    ofSubgroup (⊥ : Subgroup G) = 1 :=
  SetLike.coe_injective Subgroup.coe_bot

/-- The improper subgroup $\top \le G$ maps to the universal set $G$ in $\mathcal{P}_1(G)$. -/
@[to_additive (attr := simp, grind =)
/-- The improper additive subgroup $\top \le G$ maps to the universal set $G$ in
$\mathcal{P}_0(G)$. -/]
lemma ofSubgroup_top {G : Type*} [Group G] :
    ofSubgroup (⊤ : Subgroup G) = univ :=
  SetLike.coe_injective Subgroup.coe_top

/-- The set cardinality of a subgroup $H \le G$ viewed in $\mathcal{P}_1(G)$ equals `Nat.card` of
$H$. -/
@[to_additive
/-- The set cardinality of an additive subgroup $H \le G$ viewed in $\mathcal{P}_0(G)$ equals
`Nat.card` of $H$. -/]
lemma ncard_ofSubgroup {G : Type*} [Group G] (H : Subgroup G) :
    (ofSubgroup H : Set G).ncard = Nat.card H :=
  Nat.card_coe_set_eq (H : Set G)

/-- Pushing forward a subgroup $H \le G_1$ in $\mathcal{P}_1(G_1)$ along a group homomorphism
$\varphi : G_1 \to^* G_2$ yields its image subgroup $\varphi(H) \le G_2$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward an additive subgroup $H \le G_1$ in $\mathcal{P}_0(G_1)$ along an additive
group homomorphism $\varphi : G_1 \to^+ G_2$ yields its image additive subgroup
$\varphi(H) \le G_2$. -/]
lemma map_ofSubgroup {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →* G₂) (H : Subgroup G₁) :
    map φ (ofSubgroup H) = ofSubgroup (H.map φ) :=
  ext fun _ ↦ mem_map.trans Subgroup.mem_map.symm

/-- Augmentation along $e : G_1 \simeq^* G_2$ maps a subgroup $H \le G_1$ in $\mathcal{P}_1(G_1)$
to its image subgroup $e(H) \le G_2$ in $\mathcal{P}_1(G_2)$. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation along $e : G_1 \simeq^+ G_2$ maps an additive subgroup $H \le G_1$ in
$\mathcal{P}_0(G_1)$ to its image additive subgroup $e(H) \le G_2$ in $\mathcal{P}_0(G_2)$. -/]
lemma congr_ofSubgroup {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    congr e (ofSubgroup H) = ofSubgroup (H.map e.toMonoidHom) :=
  map_ofSubgroup e.toMonoidHom H

/-- Every subgroup $H \le G$ is idempotent under pointwise multiplication in $\mathcal{P}_1(G)$:
$H \cdot H = H$. -/
@[to_additive (attr := simp, grind =)
/-- Every additive subgroup $H \le G$ is idempotent under pointwise addition in
$\mathcal{P}_0(G)$: $H + H = H$. -/]
lemma ofSubgroup_mul_self {G : Type*} [Group G] (H : Subgroup G) :
    ofSubgroup H * ofSubgroup H = ofSubgroup H :=
  ofSubmonoid_mul_self H.toSubmonoid

/-- Every subgroup $H \le G$ yields an idempotent element of `ReducedPowerMonoid G`. -/
@[to_additive isAddIdempotentElem_ofAddSubgroup
/-- Every additive subgroup $H \le G$ yields an additively idempotent element of
`ReducedAddPowerMonoid G`. -/]
lemma isIdempotentElem_ofSubgroup {G : Type*} [Group G] (H : Subgroup G) :
    IsIdempotentElem (ofSubgroup H) :=
  ofSubgroup_mul_self H

/-- In a torsion group $G$, $X \in \mathcal{P}_1(G)$ satisfies $X \cdot X = X$ if and only if
$X = \mathrm{ofSubgroup}\, H$ for some subgroup $H \le G$. -/
@[to_additive
/-- In a torsion additive group $G$, $X \in \mathcal{P}_0(G)$ satisfies $X + X = X$ if and only if
$X = \mathrm{ofAddSubgroup}\, H$ for some additive subgroup $H \le G$. -/]
lemma mul_self_eq_iff_exists_subgroup_of_isMulTorsion {G : Type*} [Group G] (hG : IsMulTorsion G)
    {X : ReducedPowerMonoid G} :
    X * X = X ↔ ∃ H : Subgroup G, ofSubgroup H = X := by
  rw [mul_self_eq_iff_exists_submonoid]
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨H, rfl⟩ := Submonoid.exists_subgroup_of_isMulTorsion hG S
    exact ⟨H, rfl⟩
  · rintro ⟨H, rfl⟩
    exact ⟨H.toSubmonoid, rfl⟩

/-- In a torsion group $G$, an element of `ReducedPowerMonoid G` is idempotent if and only if it
comes from a subgroup of $G$. -/
@[to_additive isAddIdempotentElem_iff_exists_addSubgroup_of_isAddTorsion
/-- In a torsion additive group $G$, an element of `ReducedAddPowerMonoid G` is additively
idempotent if and only if it comes from an additive subgroup of $G$. -/]
lemma isIdempotentElem_iff_exists_subgroup_of_isMulTorsion {G : Type*} [Group G]
    (hG : IsMulTorsion G) {X : ReducedPowerMonoid G} :
    IsIdempotentElem X ↔ ∃ H : Subgroup G, ofSubgroup H = X :=
  mul_self_eq_iff_exists_subgroup_of_isMulTorsion hG

/-- In a finite group $G$, $X \in \mathcal{P}_1(G)$ satisfies $X \cdot X = X$ if and only if
$X = \mathrm{ofSubgroup}\, H$ for some subgroup $H \le G$. -/
@[to_additive
/-- In a finite additive group $G$, $X \in \mathcal{P}_0(G)$ satisfies $X + X = X$ if and only if
$X = \mathrm{ofAddSubgroup}\, H$ for some additive subgroup $H \le G$. -/]
lemma mul_self_eq_iff_exists_subgroup {G : Type*} [Group G] [Finite G]
    {X : ReducedPowerMonoid G} :
    X * X = X ↔ ∃ H : Subgroup G, ofSubgroup H = X :=
  mul_self_eq_iff_exists_subgroup_of_isMulTorsion isMulTorsion_of_finite

/-- In a finite group $G$, an element of `ReducedPowerMonoid G` is idempotent if and only if it
comes from a subgroup of $G$. -/
@[to_additive isAddIdempotentElem_iff_exists_addSubgroup
/-- In a finite additive group $G$, an element of `ReducedAddPowerMonoid G` is additively
idempotent if and only if it comes from an additive subgroup of $G$. -/]
lemma isIdempotentElem_iff_exists_subgroup {G : Type*} [Group G] [Finite G]
    {X : ReducedPowerMonoid G} :
    IsIdempotentElem X ↔ ∃ H : Subgroup G, ofSubgroup H = X :=
  mul_self_eq_iff_exists_subgroup

/-- Right subgroup absorption: for $H \le G$ and $X \in \mathcal{P}_1(G)$, $X \cdot H = H$ holds
if and only if $X \subseteq H$. -/
@[to_additive
/-- Right subgroup absorption: for $H \le G$ and $X \in \mathcal{P}_0(G)$, $X + H = H$ holds if
and only if $X \subseteq H$. -/]
lemma mul_ofSubgroup_eq_iff {G : Type*} [Group G] {H : Subgroup G} {X : ReducedPowerMonoid G} :
    X * ofSubgroup H = ofSubgroup H ↔ (X : Set G) ⊆ H := by
  constructor
  · exact fun h ↦ subset_of_mul_eq_left h
  · intro hXH
    apply le_antisymm
    · rintro z ⟨x, hx, y, hy, rfl⟩
      exact H.mul_mem (hXH hx) hy
    · exact right_subset_mul X (ofSubgroup H)

/-- Left subgroup absorption: for $H \le G$ and $X \in \mathcal{P}_1(G)$, $H \cdot X = H$ holds if
and only if $X \subseteq H$. -/
@[to_additive
/-- Left subgroup absorption: for $H \le G$ and $X \in \mathcal{P}_0(G)$, $H + X = H$ holds if and
only if $X \subseteq H$. -/]
lemma ofSubgroup_mul_eq_iff {G : Type*} [Group G] {H : Subgroup G} {X : ReducedPowerMonoid G} :
    ofSubgroup H * X = ofSubgroup H ↔ (X : Set G) ⊆ H := by
  constructor
  · exact fun h ↦ subset_of_mul_eq_right h
  · intro hXH
    apply le_antisymm
    · rintro z ⟨x, hx, y, hy, rfl⟩
      exact H.mul_mem hx (hXH hy)
    · exact left_subset_mul (ofSubgroup H) X

/-- Elementary pair absorption on the left: $\{1, a\} \cdot H = H \iff a \in H$. -/
@[to_additive
/-- Elementary pair absorption on the left: $\{0, a\} + H = H \iff a \in H$. -/]
lemma pair_mul_ofSubgroup_eq_iff {G : Type*} [Group G] {H : Subgroup G} {a : G} :
    pair a * ofSubgroup H = ofSubgroup H ↔ a ∈ H :=
  mul_ofSubgroup_eq_iff.trans (pair_le_iff (X := ofSubgroup H))

/-- Elementary pair absorption on the right: $H \cdot \{1, a\} = H \iff a \in H$. -/
@[to_additive
/-- Elementary pair absorption on the right: $H + \{0, a\} = H \iff a \in H$. -/]
lemma ofSubgroup_mul_pair_eq_iff {G : Type*} [Group G] {H : Subgroup G} {a : G} :
    ofSubgroup H * pair a = ofSubgroup H ↔ a ∈ H :=
  ofSubgroup_mul_eq_iff.trans (pair_le_iff (X := ofSubgroup H))

end ReducedPowerMonoid

end SubgroupIdempotentsAndAbsorption

section SubgroupRestriction

namespace ReducedPowerMonoid

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The subcollection of elements $X \in \mathcal{P}_1(G)$ contained in a subgroup $H \le G$
(equivalently satisfying $X \cdot H = H$). -/
@[to_additive
/-- The subcollection of elements $X \in \mathcal{P}_0(G)$ contained in an additive subgroup
$H \le G$ (equivalently satisfying $X + H = H$). -/]
def SubgroupSubset {G : Type*} [Group G] (H : Subgroup G) : Type _ :=
  {X : ReducedPowerMonoid G // (X : Set G) ⊆ H}

namespace SubgroupSubset

/-- Definitional unfolding of `ReducedPowerMonoid.SubgroupSubset`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.AddSubgroupSubset`. -/]
lemma subgroupSubset_def {G : Type*} [Group G] (H : Subgroup G) :
    SubgroupSubset H = {X : ReducedPowerMonoid G // (X : Set G) ⊆ H} := rfl

/-- `SetLike` instance on `ReducedPowerMonoid.SubgroupSubset` viewing each element as a subset of
$G$. -/
@[to_additive
/-- `SetLike` instance on `ReducedAddPowerMonoid.AddSubgroupSubset` viewing each element as a
subset of $G$. -/]
instance instSetLike {G : Type*} [Group G] (H : Subgroup G) : SetLike (SubgroupSubset H) G :=
  ⟨fun X ↦ X.val, fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)⟩

/-- Coercing the underlying `ReducedPowerMonoid G` element to `Set G` agrees with coercing the
`SubgroupSubset` element directly. -/
@[to_additive (attr := simp, grind =)
/-- Coercing the underlying `ReducedAddPowerMonoid G` element to `Set G` agrees with coercing the
`AddSubgroupSubset` element directly. -/]
lemma coe_val {G : Type*} [Group G] {H : Subgroup G} (X : SubgroupSubset H) :
    (X.val : Set G) = (X : Set G) := rfl

/-- Membership in the underlying `ReducedPowerMonoid G` element coincides with membership in the
`SubgroupSubset` element. -/
@[to_additive (attr := simp, grind =)
/-- Membership in the underlying `ReducedAddPowerMonoid G` element coincides with membership in
the `AddSubgroupSubset` element. -/]
lemma mem_val {G : Type*} [Group G] {H : Subgroup G} {X : SubgroupSubset H} {g : G} :
    g ∈ X.val ↔ g ∈ X := Iff.rfl

/-- Two elements of `SubgroupSubset H` are equal if their underlying elements of
`ReducedPowerMonoid G` are equal. -/
@[to_additive (attr := ext)
/-- Two elements of `AddSubgroupSubset H` are equal if their underlying elements of
`ReducedAddPowerMonoid G` are equal. -/]
lemma ext {G : Type*} [Group G] {H : Subgroup G} {X Y : SubgroupSubset H}
    (h : X.val = Y.val) : X = Y :=
  Subtype.ext h

/-- Identity $\{1\}$ in `ReducedPowerMonoid.SubgroupSubset` for $H \le G$. -/
@[to_additive /-- Zero $\{0\}$ in `ReducedAddPowerMonoid.AddSubgroupSubset` for $H \le G$. -/]
instance instOne {G : Type*} [Group G] (H : Subgroup G) : One (SubgroupSubset H) where
  one := ⟨1, by
    rintro x hx
    rw [SetLike.mem_coe, mem_one_iff] at hx
    exact hx ▸ H.one_mem⟩

/-- The underlying `ReducedPowerMonoid G` element of `1 : SubgroupSubset H` is `1`. -/
@[to_additive (attr := simp)
/-- The underlying `ReducedAddPowerMonoid G` element of `0 : AddSubgroupSubset H` is `0`. -/]
lemma val_one {G : Type*} [Group G] (H : Subgroup G) :
    (1 : SubgroupSubset H).val = 1 := rfl

/-- The underlying set of `1 : SubgroupSubset H` is `{1}`. -/
@[to_additive (attr := simp)
/-- The underlying set of `0 : AddSubgroupSubset H` is `{0}`. -/]
lemma coe_one {G : Type*} [Group G] (H : Subgroup G) :
    ((1 : SubgroupSubset H) : Set G) = {1} := rfl

/-- Pointwise multiplication on `ReducedPowerMonoid.SubgroupSubset` for $H \le G$. -/
@[to_additive
/-- Pointwise addition on `ReducedAddPowerMonoid.AddSubgroupSubset` for $H \le G$. -/]
instance instMul {G : Type*} [Group G] (H : Subgroup G) : Mul (SubgroupSubset H) where
  mul X Y := ⟨X.val * Y.val, by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact H.mul_mem (X.property hx) (Y.property hy)⟩

/-- Multiplication in `SubgroupSubset H` agrees with multiplication in `ReducedPowerMonoid G`. -/
@[to_additive (attr := simp, grind =)
/-- Addition in `AddSubgroupSubset H` agrees with addition in `ReducedAddPowerMonoid G`. -/]
lemma val_mul {G : Type*} [Group G] {H : Subgroup G} (X Y : SubgroupSubset H) :
    (X * Y).val = X.val * Y.val := rfl

/-- Membership in a product `X * Y` in `SubgroupSubset H`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in a sum `X + Y` in `AddSubgroupSubset H`. -/]
lemma mem_mul_iff {G : Type*} [Group G] {H : Subgroup G} {X Y : SubgroupSubset H} {z : G} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Set.mem_mul

/-- `ReducedPowerMonoid.SubgroupSubset` is a monoid under pointwise multiplication. -/
@[to_additive
/-- `ReducedAddPowerMonoid.AddSubgroupSubset` is an additive monoid under pointwise addition. -/]
instance instMonoid {G : Type*} [Group G] (H : Subgroup G) : Monoid (SubgroupSubset H) where
  mul_assoc X Y Z := Subtype.ext (mul_assoc X.val Y.val Z.val)
  one_mul X := Subtype.ext (one_mul X.val)
  mul_one X := Subtype.ext (mul_one X.val)

/-- `ReducedPowerMonoid.SubgroupSubset` is a commutative monoid when $G$ is commutative. -/
@[to_additive
/-- `ReducedAddPowerMonoid.AddSubgroupSubset` is a commutative additive monoid when $G$ is
abelian. -/]
instance instCommMonoid {G : Type*} [CommGroup G] (H : Subgroup G) :
    CommMonoid (SubgroupSubset H) where
  mul_comm X Y := Subtype.ext (mul_comm X.val Y.val)

/-- If $G$ is finite, `ReducedPowerMonoid.SubgroupSubset` is finite. -/
@[to_additive /-- If $G$ is finite, `ReducedAddPowerMonoid.AddSubgroupSubset` is finite. -/]
instance instFinite {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Finite (SubgroupSubset H) :=
  Subtype.finite

end SubgroupSubset

/-- Canonical monoid isomorphism $\{X \in \mathcal{P}_1(G) \mid X \subseteq H\} \simeq^*
\mathcal{P}_1(H)$ via preimage and image along `Subgroup.subtype`. -/
@[to_additive
/-- Canonical additive monoid isomorphism
$\{X \in \mathcal{P}_0(G) \mid X \subseteq H\} \simeq^+ \mathcal{P}_0(H)$ via preimage and image
along `AddSubgroup.subtype`. -/]
def subgroupSubsetMulEquiv {G : Type*} [Group G] (H : Subgroup G) :
    SubgroupSubset H ≃* ReducedPowerMonoid H where
  toFun X := ⟨Subtype.val ⁻¹' (X : Set G), X.val.one_mem⟩
  invFun Y := ⟨map H.subtype Y, by
    rintro _ ⟨y, _, rfl⟩
    exact y.property⟩
  left_inv X := SubgroupSubset.ext <| ext fun g ↦
    ⟨fun ⟨h, hh, hgh⟩ ↦ hgh ▸ hh, fun hg ↦ ⟨⟨g, X.property hg⟩, hg, rfl⟩⟩
  right_inv Y := ext fun h ↦
    ⟨fun ⟨h', hh', heq⟩ ↦ Subtype.ext heq ▸ hh', fun hh ↦ ⟨h, hh, rfl⟩⟩
  map_mul' X₁ X₂ := ext fun h ↦ by
    refine ⟨?_, ?_⟩
    · intro hh
      obtain ⟨a, ha, b, hb, hab⟩ := (SubgroupSubset.mem_mul_iff (X := X₁) (Y := X₂)).mp hh
      exact mem_mul.mpr ⟨⟨a, X₁.property ha⟩, ha, ⟨b, X₂.property hb⟩, hb, Subtype.ext hab⟩
    · intro hh
      obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.mp hh
      exact (SubgroupSubset.mem_mul_iff (X := X₁) (Y := X₂)).mpr
        ⟨a.val, ha, b.val, hb, congrArg Subtype.val hab⟩

/-- Definitional unfolding of `ReducedPowerMonoid.subgroupSubsetMulEquiv`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.addSubgroupSubsetAddEquiv`. -/]
lemma subgroupSubsetMulEquiv_def {G : Type*} [Group G] (H : Subgroup G)
    (X : SubgroupSubset H) :
    subgroupSubsetMulEquiv H X = ⟨Subtype.val ⁻¹' (X : Set G), X.val.one_mem⟩ := rfl

/-- The underlying set of `subgroupSubsetMulEquiv H X` is the preimage of `X` under
`Subtype.val`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `addSubgroupSubsetAddEquiv H X` is the preimage of `X` under
`Subtype.val`. -/]
lemma coe_subgroupSubsetMulEquiv_apply {G : Type*} [Group G] {H : Subgroup G}
    (X : SubgroupSubset H) :
    (subgroupSubsetMulEquiv H X : Set H) = Subtype.val ⁻¹' (X : Set G) := rfl

/-- Membership in `subgroupSubsetMulEquiv H X` holds if and only if the coerced element lies in
`X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `addSubgroupSubsetAddEquiv H X` holds if and only if the coerced element lies
in `X`. -/]
lemma mem_subgroupSubsetMulEquiv_apply {G : Type*} [Group G] {H : Subgroup G}
    {X : SubgroupSubset H} {h : H} :
    h ∈ subgroupSubsetMulEquiv H X ↔ (h : G) ∈ X := Iff.rfl

/-- Applying the inverse of `subgroupSubsetMulEquiv H` pushes forward along `H.subtype`. -/
@[to_additive (attr := simp, grind =)
/-- Applying the inverse of `addSubgroupSubsetAddEquiv H` pushes forward along `H.subtype`. -/]
lemma val_subgroupSubsetMulEquiv_symm_apply {G : Type*} [Group G] {H : Subgroup G}
    (Y : ReducedPowerMonoid H) :
    ((subgroupSubsetMulEquiv H).symm Y).val = map H.subtype Y := rfl

/-- The inverse of `subgroupSubsetMulEquiv H` maps the elementary pair `{1, h}` in `H` to
`{1, (h : G)}` in `G`. -/
@[to_additive
/-- The inverse of `addSubgroupSubsetAddEquiv H` maps the elementary pair `{0, h}` in `H` to
`{0, (h : G)}` in `G`. -/]
lemma subgroupSubsetMulEquiv_symm_pair {G : Type*} [Group G] {H : Subgroup G} (h : H) :
    ((subgroupSubsetMulEquiv H).symm (pair h)).val = pair (h : G) := by
  rw [val_subgroupSubsetMulEquiv_symm_apply, map_pair, Subgroup.coe_subtype]

end ReducedPowerMonoid

end SubgroupRestriction

section CosetIdealMonoid

namespace ReducedPowerMonoid

/-- In a group $G$, $Y \in \mathcal{P}_1(G)$ is left-divisible by $K$ (viewed via
`ReducedPowerMonoid.ofSubgroup`) if and only if $K \cdot Y = Y$. -/
lemma ofSubgroup_dvd_iff {G : Type*} [Group G] {K : Subgroup G} {Y : ReducedPowerMonoid G} :
    ofSubgroup K ∣ Y ↔ ofSubgroup K * Y = Y := by
  constructor
  · rintro ⟨X, rfl⟩
    rw [← mul_assoc, ofSubgroup_mul_self]
  · intro h
    exact ⟨Y, h.symm⟩

end ReducedPowerMonoid

namespace ReducedAddPowerMonoid

/-- In an additive group $G$, $Y \in \mathcal{P}_0(G)$ is left-divisible by $K$ via
`ReducedAddPowerMonoid.AddDvd` (viewed via `ReducedAddPowerMonoid.ofAddSubgroup`) if and only if
$K + Y = Y$. -/
lemma addDvd_ofAddSubgroup_iff {G : Type*} [AddGroup G] {K : AddSubgroup G}
    {Y : ReducedAddPowerMonoid G} :
    AddDvd (ofAddSubgroup K) Y ↔ ofAddSubgroup K + Y = Y := by
  constructor
  · rintro ⟨X, rfl⟩
    rw [← add_assoc, ofAddSubgroup_add_self]
  · intro h
    exact ⟨Y, h⟩

end ReducedAddPowerMonoid

namespace ReducedPowerMonoid

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The coset ideal $\mathcal{P}_{1, K}(G)$ of elements $Y \in \mathcal{P}_1(G)$ satisfying
$K \cdot Y = Y$ (equivalently left-divisible by $K$). -/
@[to_additive
/-- The coset ideal $\mathcal{P}_{0, K}(G)$ of elements $Y \in \mathcal{P}_0(G)$ satisfying
$K + Y = Y$ (equivalently left-divisible by $K$ via `ReducedAddPowerMonoid.AddDvd`). -/]
def CosetIdeal {G : Type*} [Group G] (K : Subgroup G) : Type _ :=
  {Y : ReducedPowerMonoid G // ofSubgroup K * Y = Y}

namespace CosetIdeal

/-- Definitional unfolding of `ReducedPowerMonoid.CosetIdeal`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.CosetIdeal`. -/]
lemma cosetIdeal_def {G : Type*} [Group G] (K : Subgroup G) :
    CosetIdeal K = {Y : ReducedPowerMonoid G // ofSubgroup K * Y = Y} := rfl

/-- Two elements of `CosetIdeal K` are equal if their underlying elements of
`ReducedPowerMonoid G` are equal. -/
@[to_additive (attr := ext)
/-- Two elements of `CosetIdeal K` are equal if their underlying elements of
`ReducedAddPowerMonoid G` are equal. -/]
lemma ext {G : Type*} [Group G] {K : Subgroup G} {Y₁ Y₂ : CosetIdeal K}
    (h : Y₁.val = Y₂.val) : Y₁ = Y₂ :=
  Subtype.ext h

/-- Every element `Y` of `CosetIdeal K` satisfies $K \cdot Y = Y$. -/
@[to_additive /-- Every element `Y` of `CosetIdeal K` satisfies $K + Y = Y$. -/]
lemma ofSubgroup_mul_val {G : Type*} [Group G] {K : Subgroup G} (Y : CosetIdeal K) :
    ofSubgroup K * Y.val = Y.val :=
  Y.property

/-- Distinguished element $K \in \mathcal{P}_{1, K}(G)$. -/
@[to_additive /-- Distinguished zero element $K \in \mathcal{P}_{0, K}(G)$. -/]
instance instOne {G : Type*} [Group G] (K : Subgroup G) : One (CosetIdeal K) where
  one := ⟨ofSubgroup K, ofSubgroup_mul_self K⟩

/-- The underlying `ReducedPowerMonoid G` element of `1 : CosetIdeal K` is `ofSubgroup K`. -/
@[to_additive (attr := simp)
/-- The underlying `ReducedAddPowerMonoid G` element of `0 : CosetIdeal K` is
`ofAddSubgroup K`. -/]
lemma val_one {G : Type*} [Group G] (K : Subgroup G) :
    (1 : CosetIdeal K).val = ofSubgroup K := rfl

/-- Pointwise multiplication on `ReducedPowerMonoid.CosetIdeal` for $K \le G$. -/
@[to_additive /-- Pointwise addition on `ReducedAddPowerMonoid.CosetIdeal` for $K \le G$. -/]
instance instMul {G : Type*} [Group G] (K : Subgroup G) : Mul (CosetIdeal K) where
  mul Y₁ Y₂ := ⟨Y₁.val * Y₂.val, by rw [← mul_assoc, Y₁.property]⟩

/-- Multiplication in `CosetIdeal K` agrees with multiplication in `ReducedPowerMonoid G`. -/
@[to_additive (attr := simp, grind =)
/-- Addition in `CosetIdeal K` agrees with addition in `ReducedAddPowerMonoid G`. -/]
lemma val_mul {G : Type*} [Group G] {K : Subgroup G} (Y₁ Y₂ : CosetIdeal K) :
    (Y₁ * Y₂).val = Y₁.val * Y₂.val := rfl

/-- Construct $K \cdot X \in \mathcal{P}_{1, K}(G)$ from any $X \in \mathcal{P}_1(G)$. -/
@[to_additive
/-- Construct $K + X \in \mathcal{P}_{0, K}(G)$ from any $X \in \mathcal{P}_0(G)$. -/]
def ofMul {G : Type*} [Group G] (K : Subgroup G) (X : ReducedPowerMonoid G) : CosetIdeal K :=
  ⟨ofSubgroup K * X, by rw [← mul_assoc, ofSubgroup_mul_self]⟩

/-- Definitional unfolding of `ReducedPowerMonoid.CosetIdeal.ofMul`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.CosetIdeal.ofAdd`. -/]
lemma ofMul_def {G : Type*} [Group G] (K : Subgroup G) (X : ReducedPowerMonoid G) :
    ofMul K X = ⟨ofSubgroup K * X, by rw [← mul_assoc, ofSubgroup_mul_self]⟩ := rfl

/-- The underlying `ReducedPowerMonoid G` element of `ofMul K X` is `ofSubgroup K * X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying `ReducedAddPowerMonoid G` element of `ofAdd K X` is `ofAddSubgroup K + X`. -/]
lemma val_ofMul {G : Type*} [Group G] (K : Subgroup G) (X : ReducedPowerMonoid G) :
    (ofMul K X).val = ofSubgroup K * X := rfl

/-- `ReducedPowerMonoid.CosetIdeal` is a semigroup under pointwise multiplication for any subgroup
$K \le G$. -/
@[to_additive
/-- `ReducedAddPowerMonoid.CosetIdeal` is an additive semigroup under pointwise addition for any
subgroup $K \le G$. -/]
instance instSemigroup {G : Type*} [Group G] (K : Subgroup G) : Semigroup (CosetIdeal K) where
  mul_assoc Y₁ Y₂ Y₃ := Subtype.ext (mul_assoc Y₁.val Y₂.val Y₃.val)

/-- $K$ is a left identity on `ReducedPowerMonoid.CosetIdeal` for any subgroup $K \le G$. -/
@[to_additive /-- $K$ is a left zero on `ReducedAddPowerMonoid.CosetIdeal` for any subgroup
$K \le G$. -/]
protected lemma one_mul {G : Type*} [Group G] {K : Subgroup G} (Y : CosetIdeal K) :
    1 * Y = Y :=
  Subtype.ext Y.property

/-- When $K$ is normal in $G$, every $Y \in \mathcal{P}_{1, K}(G)$ also satisfies
$Y \cdot K = Y$. -/
@[to_additive
/-- When $K$ is normal in $G$, every $Y \in \mathcal{P}_{0, K}(G)$ also satisfies $Y + K = Y$. -/]
lemma val_mul_ofSubgroup {G : Type*} [Group G] {K : Subgroup G} [hK : K.Normal]
    (Y : CosetIdeal K) :
    Y.val * ofSubgroup K = Y.val := by
  apply le_antisymm
  · rintro z ⟨y, hy, k, hk, rfl⟩
    have hconj : y * k * y⁻¹ ∈ K := hK.conj_mem k hk y
    have hmem : (y * k * y⁻¹) * y ∈ ofSubgroup K * Y.val :=
      mem_mul.mpr ⟨y * k * y⁻¹, hconj, y, hy, rfl⟩
    rw [mul_assoc, inv_mul_cancel, mul_one, Y.property] at hmem
    exact hmem
  · exact left_subset_mul Y.val (ofSubgroup K)

/-- When $K$ is normal in $G$, `ReducedPowerMonoid.CosetIdeal` is a monoid with two-sided identity
$K$. -/
@[to_additive
/-- When $K$ is normal in $G$, `ReducedAddPowerMonoid.CosetIdeal` is an additive monoid with
two-sided zero $K$. -/]
instance instMonoid {G : Type*} [Group G] (K : Subgroup G) [K.Normal] : Monoid (CosetIdeal K) where
  one_mul := CosetIdeal.one_mul
  mul_one Y := Subtype.ext (val_mul_ofSubgroup Y)

/-- When $G$ is commutative, `ReducedPowerMonoid.CosetIdeal` is a commutative monoid. -/
@[to_additive /-- When $G$ is abelian, `ReducedAddPowerMonoid.CosetIdeal` is a commutative
additive monoid. -/]
instance instCommMonoid {G : Type*} [CommGroup G] (K : Subgroup G) :
    CommMonoid (CosetIdeal K) where
  mul_comm Y₁ Y₂ := Subtype.ext (mul_comm Y₁.val Y₂.val)

/-- If $G$ is finite, `ReducedPowerMonoid.CosetIdeal` is finite. -/
@[to_additive /-- If $G$ is finite, `ReducedAddPowerMonoid.CosetIdeal` is finite. -/]
instance instFinite {G : Type*} [Group G] [Finite G] (K : Subgroup G) : Finite (CosetIdeal K) :=
  Subtype.finite

end CosetIdeal

end ReducedPowerMonoid

end CosetIdealMonoid

section CosetIdealQuotient

namespace ReducedPowerMonoid

/-- Preimage of $Z \in \mathcal{P}_1(G / K)$ along the canonical quotient map
`QuotientGroup.mk'` for $K$, lying in `ReducedPowerMonoid.CosetIdeal`. -/
@[to_additive
/-- Preimage of $Z \in \mathcal{P}_0(G / K)$ along the canonical quotient map
`QuotientAddGroup.mk'` for $K$, lying in `ReducedAddPowerMonoid.CosetIdeal`. -/]
def CosetIdeal.ofQuotient {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (Z : ReducedPowerMonoid (G ⧸ K)) : CosetIdeal K :=
  ⟨⟨(QuotientGroup.mk' K) ⁻¹' (Z : Set (G ⧸ K)), by
      rw [Set.mem_preimage, map_one]
      exact Z.one_mem⟩,
    ReducedPowerMonoid.ext fun g ↦ by
      refine ⟨?_, fun hg ↦ mem_mul.mpr ⟨1, K.one_mem, g, hg, one_mul g⟩⟩
      intro hmem
      obtain ⟨k, hk, x, hx, rfl⟩ := mem_mul.mp hmem
      have hk1 : (QuotientGroup.mk' K) k = 1 :=
        (QuotientGroup.eq_one_iff k).mpr hk
      have hkx : (QuotientGroup.mk' K) (k * x) ∈ (Z : Set (G ⧸ K)) := by
        rw [map_mul, hk1, one_mul]
        exact hx
      exact hkx⟩

/-- Definitional unfolding of `ReducedPowerMonoid.CosetIdeal.ofQuotient`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.CosetIdeal.ofQuotient`. -/]
lemma CosetIdeal.ofQuotient_def {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (Z : ReducedPowerMonoid (G ⧸ K)) :
    (CosetIdeal.ofQuotient K Z).val =
      ⟨(QuotientGroup.mk' K) ⁻¹' (Z : Set (G ⧸ K)), by
        rw [Set.mem_preimage, map_one]
        exact Z.one_mem⟩ := rfl

/-- The underlying set of `CosetIdeal.ofQuotient K Z` is the preimage of `Z` under
`QuotientGroup.mk' K`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `CosetIdeal.ofQuotient K Z` is the preimage of `Z` under
`QuotientAddGroup.mk' K`. -/]
lemma CosetIdeal.coe_val_ofQuotient {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (Z : ReducedPowerMonoid (G ⧸ K)) :
    ((CosetIdeal.ofQuotient K Z).val : Set G) =
      (QuotientGroup.mk' K) ⁻¹' (Z : Set (G ⧸ K)) := rfl

/-- An element `g : G` belongs to `CosetIdeal.ofQuotient K Z` if and only if its quotient image
belongs to `Z`. -/
@[to_additive (attr := simp, grind =)
/-- An element `g : G` belongs to `CosetIdeal.ofQuotient K Z` if and only if its quotient image
belongs to `Z`. -/]
lemma CosetIdeal.mem_val_ofQuotient {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    {Z : ReducedPowerMonoid (G ⧸ K)} {g : G} :
    g ∈ (CosetIdeal.ofQuotient K Z).val ↔ (QuotientGroup.mk' K) g ∈ Z := Iff.rfl

/-- Canonical isomorphism of monoids $\varphi_K : \mathcal{P}_{1, K}(G) \simeq^*
\mathcal{P}_1(G / K)$ for a normal subgroup $K \trianglelefteq G$, sending $Y$ to its image under
`QuotientGroup.mk'` and sending $Z \in \mathcal{P}_1(G / K)$ to its preimage. -/
@[to_additive cosetIdealAddEquivQuotient
/-- Canonical isomorphism of additive monoids $\varphi_K : \mathcal{P}_{0, K}(G) \simeq^+
\mathcal{P}_0(G / K)$ for a normal additive subgroup $K \trianglelefteq G$, sending $Y$ to its
image under `QuotientAddGroup.mk'` and sending $Z \in \mathcal{P}_0(G / K)$ to its preimage. -/]
def cosetIdealEquivQuotient {G : Type*} [Group G] (K : Subgroup G) [K.Normal] :
    CosetIdeal K ≃* ReducedPowerMonoid (G ⧸ K) where
  toFun Y := map (QuotientGroup.mk' K) Y.val
  invFun := CosetIdeal.ofQuotient K
  left_inv Y := CosetIdeal.ext <| ext fun g ↦ by
    refine ⟨fun ⟨x, hx, hgx⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    have hdiv : g / x ∈ K := QuotientGroup.eq_iff_div_mem.mp hgx.symm
    have hmem : (g / x) * x ∈ ofSubgroup K * Y.val :=
      mem_mul.mpr ⟨g / x, hdiv, x, hx, rfl⟩
    rwa [div_mul_cancel, Y.property] at hmem
  right_inv Z := ext fun q ↦ by
    refine ⟨fun ⟨g, hg, hgq⟩ ↦ hgq ▸ hg, fun hq ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    exact ⟨g, hq, rfl⟩
  map_mul' Y₁ Y₂ := map_mul (map (QuotientGroup.mk' K)) Y₁.val Y₂.val

/-- Definitional unfolding of `ReducedPowerMonoid.cosetIdealEquivQuotient`. -/
@[to_additive cosetIdealAddEquivQuotient_def
/-- Definitional unfolding of `ReducedAddPowerMonoid.cosetIdealAddEquivQuotient`. -/]
lemma cosetIdealEquivQuotient_def {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (Y : CosetIdeal K) :
    cosetIdealEquivQuotient K Y =
      ⟨(QuotientGroup.mk' K) '' (Y.val : Set G),
        ⟨1, Y.val.one_mem, map_one (QuotientGroup.mk' K)⟩⟩ := rfl

/-- Applying `cosetIdealEquivQuotient K` pushes forward `Y.1` along `QuotientGroup.mk' K`. -/
@[to_additive (attr := simp, grind =) cosetIdealAddEquivQuotient_apply
/-- Applying `cosetIdealAddEquivQuotient K` pushes forward `Y.1` along
`QuotientAddGroup.mk' K`. -/]
lemma cosetIdealEquivQuotient_apply {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    (Y : CosetIdeal K) :
    cosetIdealEquivQuotient K Y = map (QuotientGroup.mk' K) Y.val := rfl

/-- The underlying set of `(cosetIdealEquivQuotient K).symm Z` is the preimage of `Z` under
`QuotientGroup.mk' K`. -/
@[to_additive (attr := simp, grind =) coe_val_cosetIdealAddEquivQuotient_symm_apply
/-- The underlying set of `(cosetIdealAddEquivQuotient K).symm Z` is the preimage of `Z` under
`QuotientAddGroup.mk' K`. -/]
lemma coe_val_cosetIdealEquivQuotient_symm_apply {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    (Z : ReducedPowerMonoid (G ⧸ K)) :
    (((cosetIdealEquivQuotient K).symm Z).val : Set G) =
      (QuotientGroup.mk' K) ⁻¹' (Z : Set (G ⧸ K)) := rfl

/-- An element `g : G` belongs to `(cosetIdealEquivQuotient K).symm Z` if and only if its quotient
image belongs to `Z`. -/
@[to_additive (attr := simp, grind =) mem_val_cosetIdealAddEquivQuotient_symm_apply
/-- An element `g : G` belongs to `(cosetIdealAddEquivQuotient K).symm Z` if and only if its
quotient image belongs to `Z`. -/]
lemma mem_val_cosetIdealEquivQuotient_symm_apply {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    {Z : ReducedPowerMonoid (G ⧸ K)} {g : G} :
    g ∈ ((cosetIdealEquivQuotient K).symm Z).val ↔ (QuotientGroup.mk' K) g ∈ Z := Iff.rfl

/-- Evaluating $\varphi_K$ on $K \cdot X$ yields the quotient pushforward of $X$. -/
@[to_additive cosetIdealAddEquivQuotient_ofAddSubgroup_add
/-- Evaluating $\varphi_K$ on $K + X$ yields the quotient pushforward of $X$. -/]
lemma cosetIdealEquivQuotient_ofSubgroup_mul {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (X : ReducedPowerMonoid G) :
    cosetIdealEquivQuotient K (CosetIdeal.ofMul K X) = map (QuotientGroup.mk' K) X := by
  rw [cosetIdealEquivQuotient_apply, CosetIdeal.val_ofMul, map_mul, map_ofSubgroup,
    QuotientGroup.map_mk'_self, ofSubgroup_bot, one_mul]

/-- Evaluating `cosetIdealEquivQuotient K` on $K \cdot \{1, a\}$ yields the elementary pair
$\{1, \overline{a}\}$ in $\mathcal{P}_1(G / K)$. -/
@[to_additive cosetIdealAddEquivQuotient_ofAdd_pair
/-- Evaluating `cosetIdealAddEquivQuotient K` on $K + \{0, a\}$ yields the elementary pair
$\{0, \overline{a}\}$ in $\mathcal{P}_0(G / K)$. -/]
lemma cosetIdealEquivQuotient_ofMul_pair {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (a : G) :
    cosetIdealEquivQuotient K (CosetIdeal.ofMul K (pair a)) = pair (QuotientGroup.mk' K a) := by
  rw [cosetIdealEquivQuotient_ofSubgroup_mul, map_pair]

end ReducedPowerMonoid

end CosetIdealQuotient
