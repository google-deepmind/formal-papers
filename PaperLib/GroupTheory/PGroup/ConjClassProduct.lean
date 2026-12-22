module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.Group.Conj

import TauCeti.Algebra.Group.ConjFinite

/-!
# Products of Conjugacy Classes and $p$-Group Congruences

For a conjugacy class $K$ in a group $G$, the product set $K K^{-1} = \{a b^{-1} \mid a, b \in K\}$
(`ConjClasses.mulInvCarrier K`) is a conjugation-invariant subset containing $1$, and hence is
partitioned into a nonempty set of conjugacy classes `ConjClasses.classesInMulInv K`, of cardinality
$\eta(K) \coloneqq \mathrm{mulInvClassCount}(K) =
|\{L \in \mathrm{Cl}(G) \mid L \subseteq K K^{-1}\}|$.

In a finite $p$-group $G$ ($p$ prime), every conjugacy class $L$ has $p$-power cardinality
$|L| \equiv 1 \pmod{p - 1}$, whence summing over all classes contained in $K K^{-1}$ yields the
fundamental congruence $\eta(K) \equiv |K K^{-1}| \pmod{p - 1}$. Moreover, when
$G = A \rtimes_\varphi H$ is a semidirect product with an abelian normal subgroup $A$ and $a \in A$,
the conjugacy classes contained in $K K^{-1}$ for $K = \mathrm{cl}(a)$ are canonically in
bijection with the $H$-orbits on $\{\varphi(h_1)(a) \varphi(h_2)(a)^{-1} \mid h_1, h_2 \in H\}$.

## Main declarations

* `ConjClasses.mulInvCarrier`, `ConjClasses.mulInvCarrier_def`, `ConjClasses.mem_mulInvCarrier_iff`,
  `ConjClasses.mulInvCarrier_eq_carrier_mul_inv`, `ConjClasses.one_mem_mulInvCarrier`,
  `ConjClasses.isConj_mem_mulInvCarrier_iff`, `ConjClasses.mulInvCarrier_one`,
  `ConjClasses.mulInvCarrier_of_mem_center`, `ConjClasses.mulInvCarrier_map_mulEquiv`:
  the product set $K K^{-1}$, its elementwise characterization, conjugation invariance, central
  collapse, and isomorphism naturality.
* `ConjClasses.classesInMulInv`, `ConjClasses.classesInMulInv_def`,
  `ConjClasses.mem_classesInMulInv_iff`, `ConjClasses.mk_mem_classesInMulInv_iff`,
  `ConjClasses.one_mem_classesInMulInv`,
  `ConjClasses.biUnion_classesInMulInv_carrier_eq_mulInvCarrier`:
  the set of conjugacy classes contained in $K K^{-1}$ and its disjoint-union partition of
  $K K^{-1}$.
* `ConjClasses.mulInvClassCount`, `ConjClasses.mulInvClassCount_def`,
  `ConjClasses.mulInvClassCount_pos`, `ConjClasses.mulInvClassCount_one`,
  `ConjClasses.mulInvClassCount_eq_one_of_mem_center`, `ConjClasses.mulInvClassCount_map_mulEquiv`:
  the class count $\eta(K) = |\{L \mid L \subseteq K K^{-1}\}|$, positivity for finite groups,
  triviality on central classes, and isomorphism invariance.
* `IsPGroup.card_carrier_modEq_one`, `IsPGroup.mulInvClassCount_modEq_natCard_mulInvCarrier`,
  `IsPGroup.mulInvClassCount_modEq_ncard_mulInvCarrier`:
  the $p$-group congruences $|L| \equiv 1 \pmod{p - 1}$ and
  $\eta(K) \equiv |K K^{-1}| \pmod{p - 1}$.
* `SemidirectProduct.isConj_inl_iff`, `SemidirectProduct.carrier_mk_inl`,
  `SemidirectProduct.mulInvCarrier_mk_inl`, `SemidirectProduct.orbitSetoid`,
  `SemidirectProduct.orbitSetoid_rel_iff`, `SemidirectProduct.mulInvOrbitSet_invariant`,
  `SemidirectProduct.classesInMulInvMkInlEquiv`,
  `SemidirectProduct.classesInMulInvMkInlEquiv_mk_inl`,
  `SemidirectProduct.classesInMulInvMkInlEquiv_symm_mk`,
  `SemidirectProduct.mulInvClassCount_mk_inl_eq_card_quotient`:
  conjugacy of normal-factor elements and $H$-orbit identification of
  $\mathrm{classesInMulInv}(\mathrm{cl}(\mathrm{inl}(a)))$ in $A \rtimes_\varphi H$ for
  commutative $A$.
* `mulInvClassCount_mk_r_one_dihedralGroup_four`, `mulInvClassCount_mk_one_dihedralGroup_four`,
  `mulInvClassCount_mk_sr_zero_dihedralGroup_three`,
  `natCard_mulInvCarrier_mk_sr_zero_dihedralGroup_three`,
  `not_mulInvClassCount_modEq_dihedralGroup_three`, `not_isPGroup_dihedralGroup_three`:
  nontrivial $2$-group witnesses on `DihedralGroup 4` ($D_8$) and sharpness failure on the
  non-$p$-group `DihedralGroup 3` ($D_6$).
-/

public section

namespace ConjClasses

section Group

variable {G : Type*} [Group G]

/-- The product set $K K^{-1} = \{a b^{-1} \mid a, b \in K\}$ associated to a conjugacy class
$K$ of a group $G$. -/
@[expose] def mulInvCarrier (K : ConjClasses G) : Set G :=
  {g | ∃ a ∈ K.carrier, ∃ b ∈ K.carrier, a * b⁻¹ = g}

/-- Unfolding equation for `ConjClasses.mulInvCarrier`. -/
theorem mulInvCarrier_def (K : ConjClasses G) :
    K.mulInvCarrier = {g | ∃ a ∈ K.carrier, ∃ b ∈ K.carrier, a * b⁻¹ = g} :=
  rfl

/-- Elementwise membership in `K.mulInvCarrier`. -/
theorem mem_mulInvCarrier_iff {K : ConjClasses G} {g : G} :
    g ∈ K.mulInvCarrier ↔ ∃ a ∈ K.carrier, ∃ b ∈ K.carrier, a * b⁻¹ = g :=
  Iff.rfl

open scoped Pointwise in
/-- The set `K.mulInvCarrier` equals the pointwise set product $K \cdot K^{-1}$ of the carriers
of $K$ and $K^{-1}$. -/
theorem mulInvCarrier_eq_carrier_mul_inv (K : ConjClasses G) :
    K.mulInvCarrier = K.carrier * (K⁻¹).carrier := by
  ext g
  simp only [mem_mulInvCarrier_iff, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b⁻¹, mem_carrier_inv_iff.mpr (by simpa using hb), rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b⁻¹, mem_carrier_inv_iff.mp hb, by simp⟩

/-- The identity element lies in $K K^{-1}$ for every conjugacy class $K$. -/
theorem one_mem_mulInvCarrier (K : ConjClasses G) : (1 : G) ∈ K.mulInvCarrier := by
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep K
  exact ⟨a, mem_carrier_mk, a, mem_carrier_mk, mul_inv_cancel a⟩

/-- Membership in $K K^{-1}$ is invariant under conjugacy. -/
theorem isConj_mem_mulInvCarrier_iff {K : ConjClasses G} {x y : G} (hxy : IsConj x y) :
    x ∈ K.mulInvCarrier ↔ y ∈ K.mulInvCarrier := by
  suffices h : ∀ {u v : G}, IsConj u v → u ∈ K.mulInvCarrier → v ∈ K.mulInvCarrier from
    ⟨h hxy, h hxy.symm⟩
  intro u v huv hu
  obtain ⟨c, hc⟩ := isConj_iff.mp huv
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  have hca : c * a * c⁻¹ ∈ K.carrier := by
    rw [mem_carrier_iff_mk_eq] at ha ⊢
    rw [← ha, mk_eq_mk_iff_isConj]
    exact (isConj_iff.mpr ⟨c, rfl⟩).symm
  have hcb : c * b * c⁻¹ ∈ K.carrier := by
    rw [mem_carrier_iff_mk_eq] at hb ⊢
    rw [← hb, mk_eq_mk_iff_isConj]
    exact (isConj_iff.mpr ⟨c, rfl⟩).symm
  refine ⟨c * a * c⁻¹, hca, c * b * c⁻¹, hcb, ?_⟩
  rw [← hc]
  group

/-- For the identity conjugacy class $1$, $1 \cdot 1^{-1} = \{1\}$. -/
@[simp]
theorem mulInvCarrier_one : (1 : ConjClasses G).mulInvCarrier = {1} := by
  ext g
  simp only [mem_mulInvCarrier_iff, one_eq_mk_one, carrier_mk_one, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl, b, rfl, rfl⟩
    simp
  · rintro rfl
    exact ⟨1, rfl, 1, rfl, by simp⟩

/-- For a central element $g \in Z(G)$, the class $K = \mathrm{cl}(g)$ satisfies
$K K^{-1} = \{1\}$. -/
theorem mulInvCarrier_of_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    (ConjClasses.mk g).mulInvCarrier = {1} := by
  have hgc : g ∈ Set.center G := Subgroup.coe_center G ▸ hg
  ext x
  simp only [mem_mulInvCarrier_iff, mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hga : a = g := ha.eq_of_right_mem_center hgc
    have hgb : b = g := hb.eq_of_right_mem_center hgc
    rw [hga, hgb, mul_inv_cancel]
  · rintro rfl
    exact ⟨g, IsConj.refl g, g, IsConj.refl g, mul_inv_cancel g⟩

/-- Naturality of `mulInvCarrier` under a group isomorphism $e : G \simeq^* H$. -/
theorem mulInvCarrier_map_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (K : ConjClasses G) :
    (e.conjClassesEquiv K).mulInvCarrier = e '' K.mulInvCarrier := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep K
  ext y
  simp only [MulEquiv.conjClassesEquiv_mk, mem_mulInvCarrier_iff, mem_carrier_iff_mk_eq,
    mk_eq_mk_iff_isConj, Set.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨e.symm a * (e.symm b)⁻¹, ⟨e.symm a, ?_, e.symm b, ?_, rfl⟩, ?_⟩
    · rw [← e.isConj_apply_iff, e.apply_symm_apply]
      exact ha
    · rw [← e.isConj_apply_iff, e.apply_symm_apply]
      exact hb
    · simp
  · rintro ⟨x, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨e a, (e.isConj_apply_iff).mpr ha, e b, (e.isConj_apply_iff).mpr hb, by simp⟩

/-- The set of conjugacy classes of $G$ contained in $K K^{-1}$. -/
@[expose] def classesInMulInv (K : ConjClasses G) : Set (ConjClasses G) :=
  {L | L.carrier ⊆ K.mulInvCarrier}

/-- Unfolding equation for `ConjClasses.classesInMulInv`. -/
theorem classesInMulInv_def (K : ConjClasses G) :
    K.classesInMulInv = {L | L.carrier ⊆ K.mulInvCarrier} :=
  rfl

/-- Membership in `K.classesInMulInv`. -/
@[simp, grind =]
theorem mem_classesInMulInv_iff {K L : ConjClasses G} :
    L ∈ K.classesInMulInv ↔ L.carrier ⊆ K.mulInvCarrier :=
  Iff.rfl

/-- The conjugacy class of $g$ lies in `K.classesInMulInv` if and only if $g \in K K^{-1}$. -/
theorem mk_mem_classesInMulInv_iff {K : ConjClasses G} {g : G} :
    ConjClasses.mk g ∈ K.classesInMulInv ↔ g ∈ K.mulInvCarrier := by
  refine ⟨fun h ↦ h mem_carrier_mk, fun hg x hx ↦ ?_⟩
  rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj] at hx
  exact (isConj_mem_mulInvCarrier_iff hx).mpr hg

/-- The identity conjugacy class $1$ always belongs to `K.classesInMulInv`. -/
theorem one_mem_classesInMulInv (K : ConjClasses G) :
    (1 : ConjClasses G) ∈ K.classesInMulInv := by
  rw [one_eq_mk_one, mk_mem_classesInMulInv_iff]
  exact K.one_mem_mulInvCarrier

/-- The conjugacy classes in `K.classesInMulInv` cover `K.mulInvCarrier`. -/
theorem biUnion_classesInMulInv_carrier_eq_mulInvCarrier (K : ConjClasses G) :
    (⋃ L ∈ K.classesInMulInv, L.carrier) = K.mulInvCarrier := by
  ext g
  simp only [Set.mem_iUnion, mem_classesInMulInv_iff, exists_prop]
  exact ⟨fun ⟨L, hL, hg⟩ ↦ hL hg,
    fun hg ↦ ⟨ConjClasses.mk g, mk_mem_classesInMulInv_iff.mpr hg, mem_carrier_mk⟩⟩

/-- The number $\eta(K)$ of conjugacy classes contained in $K K^{-1}$. -/
@[expose] noncomputable def mulInvClassCount (K : ConjClasses G) : ℕ :=
  Nat.card K.classesInMulInv

/-- Unfolding equation for `ConjClasses.mulInvClassCount`. -/
theorem mulInvClassCount_def (K : ConjClasses G) :
    K.mulInvClassCount = Nat.card K.classesInMulInv :=
  rfl

/-- For a finite group $G$ and any conjugacy class $K$, $\eta(K) > 0$. -/
theorem mulInvClassCount_pos [Finite G] (K : ConjClasses G) : 0 < K.mulInvClassCount := by
  have : Nonempty K.classesInMulInv := ⟨⟨1, K.one_mem_classesInMulInv⟩⟩
  rw [mulInvClassCount_def]
  exact Nat.card_pos

/-- For the identity class $1$, $\eta(1) = 1$. -/
@[simp]
theorem mulInvClassCount_one : (1 : ConjClasses G).mulInvClassCount = 1 := by
  have hset : (1 : ConjClasses G).classesInMulInv = {1} := by
    ext L
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep L
    rw [mk_mem_classesInMulInv_iff, mulInvCarrier_one, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ one_eq_mk_one.symm, fun h ↦ by
      rw [one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h
      simpa using h⟩
  rw [mulInvClassCount_def, hset, Nat.card_unique]

/-- For a central element $g \in Z(G)$, $\eta(\mathrm{cl}(g)) = 1$. -/
theorem mulInvClassCount_eq_one_of_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    (ConjClasses.mk g).mulInvClassCount = 1 := by
  have hset : (ConjClasses.mk g).classesInMulInv = {1} := by
    ext L
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep L
    rw [mk_mem_classesInMulInv_iff, mulInvCarrier_of_mem_center hg, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ one_eq_mk_one.symm, fun h ↦ by
      rw [one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h
      simpa using h⟩
  rw [mulInvClassCount_def, hset, Nat.card_unique]

/-- Invariance of `mulInvClassCount` under group isomorphisms $e : G \simeq^* H$. -/
theorem mulInvClassCount_map_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (K : ConjClasses G) :
    (e.conjClassesEquiv K).mulInvClassCount = K.mulInvClassCount := by
  rw [mulInvClassCount_def, mulInvClassCount_def]
  refine (Nat.card_congr ?_).symm
  refine Equiv.subtypeEquiv e.conjClassesEquiv fun L ↦ ?_
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep L
  simp only [MulEquiv.conjClassesEquiv_mk, mk_mem_classesInMulInv_iff,
    mulInvCarrier_map_mulEquiv, Set.mem_image]
  exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨x, hx, hxe⟩ ↦ e.injective hxe ▸ hx⟩

end Group

end ConjClasses

namespace IsPGroup

open ConjClasses

/-- In a finite $p$-group ($p$ prime), every conjugacy class $L$ satisfies
$|L| \equiv 1 \pmod{p - 1}$. -/
theorem card_carrier_modEq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (L : ConjClasses G) : Nat.card L.carrier ≡ 1 [MOD p - 1] := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hdvd : Nat.card L.carrier ∣ p ^ n := hn ▸ L.card_carrier_dvd_card
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [hk]
  have hp_mod : p ≡ 1 [MOD p - 1] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have h1 : 1 ≤ p := hp.one_lt.le
    omega
  simpa only [one_pow] using hp_mod.pow k

/-- In a finite $p$-group ($p$ prime), the number $\eta(K)$ of conjugacy classes inside $K K^{-1}$
is congruent to $|K K^{-1}|$ modulo $p - 1$. -/
theorem mulInvClassCount_modEq_natCard_mulInvCarrier {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) (K : ConjClasses G) :
    K.mulInvClassCount ≡ Nat.card K.mulInvCarrier [MOD p - 1] := by
  classical
  have : Fintype K.classesInMulInv := Fintype.ofFinite _
  have : ∀ L : K.classesInMulInv, Fintype L.val.carrier := fun _ ↦ Fintype.ofFinite _
  have hpart : (Σ L : K.classesInMulInv, L.val.carrier) ≃ K.mulInvCarrier :=
    { toFun := fun ⟨L, g⟩ ↦ ⟨g.val, (mem_classesInMulInv_iff.mp L.property) g.property⟩
      invFun := fun g ↦
        ⟨⟨ConjClasses.mk g.val, mk_mem_classesInMulInv_iff.mpr g.property⟩, ⟨g.val, mem_carrier_mk⟩⟩
      left_inv := by
        rintro ⟨⟨L, hL⟩, ⟨g, hg⟩⟩
        have hmk : ConjClasses.mk g = L := mem_carrier_iff_mk_eq.mp hg
        subst hmk
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Nat.card K.mulInvCarrier = ∑ L : K.classesInMulInv, Nat.card L.val.carrier := by
    rw [← Nat.card_congr hpart, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  have hcount : K.mulInvClassCount = ∑ _L : K.classesInMulInv, (1 : ℕ) := by
    rw [mulInvClassCount_def, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [hcount, hcard, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  simpa only [Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff 1 (Nat.card L.val.carrier) (p - 1)).mpr
      (hG.card_carrier_modEq_one L.val).symm

/-- `Set.ncard` version of `IsPGroup.mulInvClassCount_modEq_natCard_mulInvCarrier`. -/
theorem mulInvClassCount_modEq_ncard_mulInvCarrier {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) (K : ConjClasses G) :
    K.mulInvClassCount ≡ K.mulInvCarrier.ncard [MOD p - 1] := by
  simpa only [Nat.card_coe_set_eq] using hG.mulInvClassCount_modEq_natCard_mulInvCarrier K

end IsPGroup

namespace SemidirectProduct

section OrbitAction

variable {A H : Type*} [Group A] [Group H]

/-- The $H$-orbit equivalence relation on an $H$-invariant subset $S \subseteq A$ under the
action $\varphi : H \to \mathrm{Aut}(A)$. -/
@[expose] def orbitSetoid (φ : H →* MulAut A) (S : Set A)
    (hS : ∀ h : H, ∀ a ∈ S, φ h a ∈ S) : Setoid S :=
  @MulAction.orbitRel H S _
    { smul := fun h x ↦ ⟨φ h x.val, hS h x.val x.property⟩
      one_smul := fun x ↦ Subtype.ext (by
        change φ 1 x.val = x.val
        rw [map_one, MulAut.one_apply])
      mul_smul := fun h₁ h₂ x ↦ Subtype.ext (by
        change φ (h₁ * h₂) x.val = φ h₁ (φ h₂ x.val)
        rw [map_mul, MulAut.mul_apply]) }

/-- Characterization of the relation of `SemidirectProduct.orbitSetoid`. -/
theorem orbitSetoid_rel_iff (φ : H →* MulAut A) (S : Set A)
    (hS : ∀ h : H, ∀ a ∈ S, φ h a ∈ S) (x y : S) :
    (orbitSetoid φ S hS).r x y ↔ ∃ h : H, φ h x.val = y.val := by
  change (∃ h : H, (⟨φ h y.val, hS h y.val y.property⟩ : S) = x) ↔ ∃ h : H, φ h x.val = y.val
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h⁻¹, ?_⟩
    have hval : φ h y.val = x.val := congrArg Subtype.val hh
    rw [← hval, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  · rintro ⟨h, hh⟩
    refine ⟨h⁻¹, Subtype.ext ?_⟩
    dsimp only
    rw [← hh, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

/-- The set $\{\varphi(h_1)(a) \varphi(h_2)(a)^{-1} \mid h_1, h_2 \in H\}$ is invariant under the
$H$-action $\varphi$. -/
theorem mulInvOrbitSet_invariant (φ : H →* MulAut A) (a : A) :
    ∀ h : H, ∀ b ∈ {b : A | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b},
      φ h b ∈ {b : A | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b} := by
  rintro h _ ⟨h₁, h₂, rfl⟩
  exact ⟨h * h₁, h * h₂, by simp [map_mul]⟩

end OrbitAction

section AbelianNormal

variable {A H : Type*} [CommGroup A] [Group H] {φ : H →* MulAut A}

/-- In a semidirect product $A \rtimes_\varphi H$ with commutative normal factor $A$, two
elements $\mathrm{inl}(a)$ and $\mathrm{inl}(b)$ are conjugate if and only if $b = \varphi(h)(a)$
for some $h \in H$. -/
theorem isConj_inl_iff {a b : A} :
    IsConj (inl a : A ⋊[φ] H) (inl b) ↔ ∃ h : H, φ h a = b := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.right, ?_⟩
    have hleft := congrArg SemidirectProduct.left hg
    simp only [mul_left, inv_left, left_inl, mul_one, mul_right, right_inl] at hleft
    have hinv : φ g.right ((φ g.right⁻¹) g.left⁻¹) = g.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [hinv] at hleft
    calc
      φ g.right a = g.left * φ g.right a * g.left⁻¹ := by simp [mul_comm]
      _ = b := hleft
  · rintro ⟨h, rfl⟩
    refine ⟨inr h, ?_⟩
    rw [← map_inv inr h, ← inl_aut h a]

/-- The conjugacy class of $\mathrm{inl}(a)$ in $A \rtimes_\varphi H$ ($A$ commutative) is the
image under $\mathrm{inl}$ of the $H$-orbit $\{\varphi(h)(a) \mid h \in H\}$. -/
theorem carrier_mk_inl (a : A) :
    (ConjClasses.mk (inl a : A ⋊[φ] H)).carrier = inl '' {b | ∃ h : H, φ h a = b} := by
  ext x
  simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := isConj_iff.mp hx
    have hright : x.right = 1 := by
      have hr := congrArg rightHom hg
      simp only [map_mul, map_inv, rightHom_eq_right, rightHom_inl] at hr
      simpa using hr
    have hxinl : inl x.left = x := SemidirectProduct.ext rfl hright.symm
    have hx' : IsConj (inl a : A ⋊[φ] H) (inl x.left) := hxinl.symm ▸ hx.symm
    exact ⟨x.left, isConj_inl_iff.mp hx', hxinl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (isConj_inl_iff.mpr hb).symm

/-- For $a \in A$, the product set $K K^{-1}$ for $K = \mathrm{cl}(\mathrm{inl}(a))$ in
$A \rtimes_\varphi H$ ($A$ commutative) is the image under $\mathrm{inl}$ of
$\{\varphi(h_1)(a) \varphi(h_2)(a)^{-1} \mid h_1, h_2 \in H\}$. -/
theorem mulInvCarrier_mk_inl (a : A) :
    (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier =
      inl '' {b | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b} := by
  ext x
  simp only [ConjClasses.mem_mulInvCarrier_iff, carrier_mk_inl, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨a₁, ⟨h₁, rfl⟩, rfl⟩, v, ⟨a₂, ⟨h₂, rfl⟩, rfl⟩, rfl⟩
    exact ⟨φ h₁ a * (φ h₂ a)⁻¹, ⟨h₁, h₂, rfl⟩, by simp only [map_mul, map_inv]⟩
  · rintro ⟨b, ⟨h₁, h₂, rfl⟩, rfl⟩
    exact ⟨inl (φ h₁ a), ⟨φ h₁ a, ⟨h₁, rfl⟩, rfl⟩, inl (φ h₂ a), ⟨φ h₂ a, ⟨h₂, rfl⟩, rfl⟩,
      by simp only [map_mul, map_inv]⟩

private lemma one_mem_mulInvOrbitSet (φ : H →* MulAut A) (a : A) :
    (1 : A) ∈ {b : A | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b} :=
  ⟨1, 1, mul_inv_cancel _⟩

private lemma left_mem_of_mem_mulInvCarrier_inl (φ : H →* MulAut A) (a : A) {g : A ⋊[φ] H}
    (hg : g ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier) :
    g.left ∈ {b : A | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b} ∧ inl g.left = g := by
  rw [mulInvCarrier_mk_inl] at hg
  obtain ⟨b, hb, rfl⟩ := hg
  simpa using hb

private noncomputable def toOrbitQuotient (φ : H →* MulAut A) (a : A) :
    ConjClasses (A ⋊[φ] H) →
      Quotient (orbitSetoid φ {b | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b}
        (mulInvOrbitSet_invariant φ a)) := by
  classical
  let st := orbitSetoid φ {b | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b}
    (mulInvOrbitSet_invariant φ a)
  let f : A ⋊[φ] H → Quotient st := fun g ↦
    if hg : g ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier then
      Quotient.mk st ⟨g.left, (left_mem_of_mem_mulInvCarrier_inl φ a hg).1⟩
    else Quotient.mk st ⟨1, one_mem_mulInvOrbitSet φ a⟩
  refine @Quotient.lift (A ⋊[φ] H) (Quotient st) (IsConj.setoid (A ⋊[φ] H)) f ?_
  intro g₁ g₂ hconj
  by_cases hg₁ : g₁ ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier
  · have hg₂ : g₂ ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier :=
      (ConjClasses.isConj_mem_mulInvCarrier_iff hconj).mp hg₁
    simp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hg₁), dite_eq_left_of_eq_true (eq_true hg₂)]
    refine Quotient.sound ?_
    change st.r _ _
    rw [orbitSetoid_rel_iff]
    have hconj' : IsConj (inl g₁.left : A ⋊[φ] H) (inl g₂.left) := by
      rw [(left_mem_of_mem_mulInvCarrier_inl φ a hg₁).2,
        (left_mem_of_mem_mulInvCarrier_inl φ a hg₂).2]
      exact hconj
    exact isConj_inl_iff.mp hconj'
  · have hg₂ : g₂ ∉ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier :=
      fun h ↦ hg₁ ((ConjClasses.isConj_mem_mulInvCarrier_iff hconj).mpr h)
    simp only [f]
    rw [dite_eq_right_of_eq_false (eq_false hg₁), dite_eq_right_of_eq_false (eq_false hg₂)]

private lemma toOrbitQuotient_mk_of_mem (φ : H →* MulAut A) (a : A) {g : A ⋊[φ] H}
    (hg : g ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier) :
    toOrbitQuotient φ a (ConjClasses.mk g) =
      Quotient.mk (orbitSetoid φ {b | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b}
        (mulInvOrbitSet_invariant φ a))
        ⟨g.left, (left_mem_of_mem_mulInvCarrier_inl φ a hg).1⟩ := by
  rw [toOrbitQuotient]
  exact (@Quotient.lift_mk (A ⋊[φ] H) _ (IsConj.setoid (A ⋊[φ] H)) _ _ g).trans
    (dite_eq_left_of_eq_true (eq_true hg))

/-- Explicit equivalence between the conjugacy classes contained in $K K^{-1}$ (for
$K = \mathrm{cl}(\mathrm{inl}(a))$) and the $H$-orbit quotient of
$\{\varphi(h_1)(a) \varphi(h_2)(a)^{-1} \mid h_1, h_2 \in H\}$. -/
noncomputable def classesInMulInvMkInlEquiv (φ : H →* MulAut A) (a : A) :
    (ConjClasses.mk (inl a : A ⋊[φ] H)).classesInMulInv ≃
      Quotient (orbitSetoid φ {b | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b}
        (mulInvOrbitSet_invariant φ a)) where
  toFun x := toOrbitQuotient φ a x.val
  invFun q :=
    Quotient.lift (fun b : {b : A | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b} ↦
      ⟨ConjClasses.mk (inl b.val), by
        rw [ConjClasses.mk_mem_classesInMulInv_iff, mulInvCarrier_mk_inl]
        exact ⟨b.val, b.property, rfl⟩⟩) (fun b₁ b₂ hb ↦ by
      have hb' : (orbitSetoid φ _ (mulInvOrbitSet_invariant φ a)).r b₁ b₂ := hb
      rw [orbitSetoid_rel_iff] at hb'
      exact Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_inl_iff.mpr hb'))) q
  left_inv x := by
    rcases x with ⟨L, hL⟩
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep L
    have hg : g ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier :=
      ConjClasses.mk_mem_classesInMulInv_iff.mp hL
    apply Subtype.ext
    dsimp only
    rw [toOrbitQuotient_mk_of_mem φ a hg, Quotient.lift_mk]
    exact congrArg ConjClasses.mk (left_mem_of_mem_mulInvCarrier_inl φ a hg).2
  right_inv q := by
    refine Quotient.inductionOn q fun b ↦ ?_
    have hb : (inl b.val : A ⋊[φ] H) ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier := by
      rw [mulInvCarrier_mk_inl]
      exact ⟨b.val, b.property, rfl⟩
    dsimp only
    rw [Quotient.lift_mk, toOrbitQuotient_mk_of_mem φ a hb]
    exact congrArg (Quotient.mk _) (Subtype.ext (left_inl (φ := φ) b.val))

/-- Evaluation of `classesInMulInvMkInlEquiv` on the class of $\mathrm{inl}(b)$. -/
@[simp]
theorem classesInMulInvMkInlEquiv_mk_inl (φ : H →* MulAut A) (a b : A)
    (hb : ConjClasses.mk (inl b : A ⋊[φ] H) ∈
      (ConjClasses.mk (inl a : A ⋊[φ] H)).classesInMulInv) :
    classesInMulInvMkInlEquiv φ a ⟨ConjClasses.mk (inl b), hb⟩ =
      Quotient.mk (orbitSetoid φ {c | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = c}
        (mulInvOrbitSet_invariant φ a))
        ⟨b, by
          have hb' := ConjClasses.mk_mem_classesInMulInv_iff.mp hb
          have hmem := (left_mem_of_mem_mulInvCarrier_inl φ a hb').1
          rw [left_inl] at hmem
          exact hmem⟩ := by
  have hb' : (inl b : A ⋊[φ] H) ∈ (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvCarrier :=
    ConjClasses.mk_mem_classesInMulInv_iff.mp hb
  rw [classesInMulInvMkInlEquiv]
  exact (toOrbitQuotient_mk_of_mem φ a hb').trans
    (congrArg (Quotient.mk _) (Subtype.ext (left_inl (φ := φ) b)))

/-- Evaluation of `(classesInMulInvMkInlEquiv φ a).symm` on an orbit class. -/
@[simp]
theorem classesInMulInvMkInlEquiv_symm_mk (φ : H →* MulAut A) (a : A)
    (b : {c : A | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = c}) :
    ((classesInMulInvMkInlEquiv φ a).symm
      (Quotient.mk (orbitSetoid φ {c | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = c}
        (mulInvOrbitSet_invariant φ a)) b) : ConjClasses (A ⋊[φ] H)) =
      ConjClasses.mk (inl b.val) := by
  rw [classesInMulInvMkInlEquiv]
  rfl

/-- For $a \in A$ in a semidirect product $A \rtimes_\varphi H$ ($A$ commutative), the class
count $\eta(\mathrm{cl}(\mathrm{inl}(a)))$ equals the number of $H$-orbits on
$\{\varphi(h_1)(a) \varphi(h_2)(a)^{-1} \mid h_1, h_2 \in H\}$. -/
theorem mulInvClassCount_mk_inl_eq_card_quotient (φ : H →* MulAut A) (a : A) :
    (ConjClasses.mk (inl a : A ⋊[φ] H)).mulInvClassCount =
      Nat.card (Quotient (orbitSetoid φ {b | ∃ h₁ h₂ : H, φ h₁ a * (φ h₂ a)⁻¹ = b}
        (mulInvOrbitSet_invariant φ a))) := by
  rw [ConjClasses.mulInvClassCount_def]
  exact Nat.card_congr (classesInMulInvMkInlEquiv φ a)

end AbelianNormal

end SemidirectProduct

section DihedralWitnesses

private lemma isConj_dihedralFour_r_one_iff (x : DihedralGroup 4) :
    IsConj (DihedralGroup.r 1) x ↔ x = DihedralGroup.r 1 ∨ x = DihedralGroup.r 3 := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    rcases c with j | j <;> rcases x with i | i
    · simp only [DihedralGroup.r_mul_r, DihedralGroup.inv_r, DihedralGroup.r.injEq] at hc
      left
      congr 1
      rw [← hc, add_neg_cancel_comm]
    · simp at hc
    · simp only [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
        DihedralGroup.r.injEq] at hc
      right
      congr 1
      rw [← hc, sub_add_cancel_left]
      decide
    · simp at hc
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨DihedralGroup.sr 0, ?_⟩
      simp only [DihedralGroup.sr_mul_r, zero_add, DihedralGroup.inv_sr,
        DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]
      decide

private lemma dihedralFour_r_two_mem_center :
    DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
  rw [Subgroup.mem_center_iff]
  rintro (i | i)
  · simp [add_comm]
  · simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]
    fin_cases i <;> decide

private lemma mulInvCarrier_mk_r_one_dihedralFour :
    (ConjClasses.mk (DihedralGroup.r 1 : DihedralGroup 4)).mulInvCarrier =
      {DihedralGroup.r 0, DihedralGroup.r 2} := by
  ext g
  simp only [ConjClasses.mem_mulInvCarrier_iff, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, Set.mem_insert_iff, Set.mem_singleton_iff]
  have his : ∀ x : DihedralGroup 4,
      IsConj x (DihedralGroup.r 1) ↔ x = DihedralGroup.r 1 ∨ x = DihedralGroup.r 3 :=
    fun x ↦ isConj_comm.trans (isConj_dihedralFour_r_one_iff x)
  simp only [his]
  constructor
  · rintro ⟨a, (rfl | rfl), b, (rfl | rfl), rfl⟩
    · left; simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; decide
    · right; simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; decide
    · right; simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; decide
    · left; simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; decide
  · rintro (rfl | rfl)
    · exact ⟨DihedralGroup.r 1, Or.inl rfl, DihedralGroup.r 1, Or.inl rfl, by simp⟩
    · refine ⟨DihedralGroup.r 1, Or.inl rfl, DihedralGroup.r 3, Or.inr rfl, ?_⟩
      simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]
      decide

/-- In the $2$-group $D_8$ (`DihedralGroup 4`), the noncentral rotation class
$\mathrm{cl}(r_1) = \{r_1, r_3\}$ satisfies $\eta(\mathrm{cl}(r_1)) = 2$. -/
theorem mulInvClassCount_mk_r_one_dihedralGroup_four :
    (ConjClasses.mk (DihedralGroup.r 1 : DihedralGroup 4)).mulInvClassCount = 2 := by
  have hset : (ConjClasses.mk (DihedralGroup.r 1 : DihedralGroup 4)).classesInMulInv =
      {1, ConjClasses.mk (DihedralGroup.r 2)} := by
    ext L
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep L
    rw [ConjClasses.mk_mem_classesInMulInv_iff, mulInvCarrier_mk_r_one_dihedralFour,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      DihedralGroup.r_zero]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ConjClasses.one_eq_mk_one.symm
      · exact Or.inr rfl
    · rintro (h1 | h2)
      · rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h1
        exact Or.inl (by simpa using h1)
      · rw [ConjClasses.mk_eq_mk_iff_isConj] at h2
        have h2' := h2.eq_of_right_mem_center
          (Subgroup.coe_center (DihedralGroup 4) ▸ dihedralFour_r_two_mem_center)
        exact Or.inr h2'
  have hne : (1 : ConjClasses (DihedralGroup 4)) ≠ ConjClasses.mk (DihedralGroup.r 2) := by
    intro h
    rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h
    have h' : (1 : DihedralGroup 4) = DihedralGroup.r 2 := by simpa using h
    rw [← DihedralGroup.r_zero, DihedralGroup.r.injEq] at h'
    exact absurd h' (by decide)
  rw [ConjClasses.mulInvClassCount_def, hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- In the $2$-group $D_8$ (`DihedralGroup 4`), the identity class satisfies $\eta(1) = 1$. -/
theorem mulInvClassCount_mk_one_dihedralGroup_four :
    (ConjClasses.mk (1 : DihedralGroup 4)).mulInvClassCount = 1 := by
  rw [← ConjClasses.one_eq_mk_one, ConjClasses.mulInvClassCount_one]

private lemma sr_mem_carrier_mk_sr_zero_dihedralThree (i : ZMod 3) :
    DihedralGroup.sr i ∈ (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨DihedralGroup.r (-i), ?_⟩
  simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, neg_neg, DihedralGroup.sr_mul_r,
    DihedralGroup.sr.injEq]
  fin_cases i <;> decide

private lemma mulInvCarrier_mk_sr_zero_dihedralThree :
    (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).mulInvCarrier =
      Set.range (DihedralGroup.r : ZMod 3 → DihedralGroup 3) := by
  ext g
  simp only [ConjClasses.mem_mulInvCarrier_iff, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, Set.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hsa : ∃ i : ZMod 3, a = DihedralGroup.sr i := by
      obtain ⟨c, hc⟩ := isConj_iff.mp ha
      rcases c with k | k <;> rcases a with i | i
      · simp at hc
      · exact ⟨i, rfl⟩
      · simp at hc
      · exact ⟨i, rfl⟩
    have hsb : ∃ j : ZMod 3, b = DihedralGroup.sr j := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hb
      rcases c with k | k <;> rcases b with j | j
      · simp at hc
      · exact ⟨j, rfl⟩
      · simp at hc
      · exact ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hsa
    obtain ⟨j, rfl⟩ := hsb
    exact ⟨j - i, by simp⟩
  · rintro ⟨k, rfl⟩
    refine ⟨DihedralGroup.sr (-k), ?_, DihedralGroup.sr 0, ?_, by simp⟩
    · exact ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp (sr_mem_carrier_mk_sr_zero_dihedralThree (-k)))
    · exact IsConj.refl _

/-- In the non-$p$-group $D_6$ (`DihedralGroup 3`, order $6$), the reflection class
$K = \mathrm{cl}(s_0)$ has $|K K^{-1}| = 3$. -/
theorem natCard_mulInvCarrier_mk_sr_zero_dihedralGroup_three :
    Nat.card (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).mulInvCarrier = 3 := by
  rw [mulInvCarrier_mk_sr_zero_dihedralThree]
  have hinj : Function.Injective (DihedralGroup.r : ZMod 3 → DihedralGroup 3) := fun a b h ↦ by
    injection h
  rw [Nat.card_congr (Equiv.ofInjective _ hinj).symm, Nat.card_zmod]

/-- In the non-$p$-group $D_6$ (`DihedralGroup 3`, order $6$), the reflection class
$K = \mathrm{cl}(s_0)$ has $\eta(K) = 2$. -/
theorem mulInvClassCount_mk_sr_zero_dihedralGroup_three :
    (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).mulInvClassCount = 2 := by
  have hr12 : IsConj (DihedralGroup.r 1 : DihedralGroup 3) (DihedralGroup.r 2) := by
    refine isConj_iff.mpr ⟨DihedralGroup.sr 0, ?_⟩
    simp only [DihedralGroup.sr_mul_r, zero_add, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
      zero_sub, DihedralGroup.r.injEq]
    decide
  have hset : (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).classesInMulInv =
      {1, ConjClasses.mk (DihedralGroup.r 1)} := by
    ext L
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep L
    rw [ConjClasses.mk_mem_classesInMulInv_iff, mulInvCarrier_mk_sr_zero_dihedralThree,
      Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; exact ConjClasses.one_eq_mk_one.symm
      · right; rfl
      · right; exact ConjClasses.mk_eq_mk_iff_isConj.mpr hr12.symm
    · rintro (h1 | h2)
      · rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h1
        have h1' : g = 1 := by simpa using h1
        exact ⟨0, by rw [h1', DihedralGroup.r_zero]⟩
      · rw [ConjClasses.mk_eq_mk_iff_isConj] at h2
        obtain ⟨c, hc⟩ := isConj_iff.mp h2
        rcases c with k | k <;> rcases g with i | i
        · exact ⟨i, rfl⟩
        · simp at hc
        · exact ⟨i, rfl⟩
        · simp at hc
  have hne : (1 : ConjClasses (DihedralGroup 3)) ≠ ConjClasses.mk (DihedralGroup.r 1) := by
    intro h
    rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at h
    have h' : (1 : DihedralGroup 3) = DihedralGroup.r 1 := by simpa using h
    rw [← DihedralGroup.r_zero, DihedralGroup.r.injEq] at h'
    exact absurd h' (by decide)
  rw [ConjClasses.mulInvClassCount_def, hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- Sharpness witness for `IsPGroup.mulInvClassCount_modEq_natCard_mulInvCarrier`: in
`DihedralGroup 3` (order $6$), $K = \mathrm{cl}(s_0)$ has $\eta(K) = 2$ and $|K K^{-1}| = 3$,
so $\eta(K) \not\equiv |K K^{-1}| \pmod{3 - 1}$. -/
theorem not_mulInvClassCount_modEq_dihedralGroup_three :
    ¬ ((ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).mulInvClassCount ≡
      Nat.card (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 3)).mulInvCarrier
        [MOD 3 - 1]) := by
  rw [mulInvClassCount_mk_sr_zero_dihedralGroup_three,
    natCard_mulInvCarrier_mk_sr_zero_dihedralGroup_three]
  decide

/-- `DihedralGroup 3` (of order $6$) is not a $p$-group for any prime $p$. -/
theorem not_isPGroup_dihedralGroup_three {p : ℕ} [Fact p.Prime] :
    ¬ IsPGroup p (DihedralGroup 3) := by
  intro hP
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  rw [DihedralGroup.nat_card] at hn
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have h2 : p ∣ 2 * 3 := hn.symm ▸ dvd_pow_self p hn0
  rcases hp.dvd_mul.mp h2 with hp2 | hp3
  · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    rw [hp_eq] at hn
    have h3 : 3 ∣ 2 ^ n := hn ▸ ⟨2, mul_comm 2 3⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by decide)
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    rw [hp_eq] at hn
    have h2' : 2 ∣ 3 ^ n := hn ▸ ⟨3, rfl⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2') (by decide)

end DihedralWitnesses

end
