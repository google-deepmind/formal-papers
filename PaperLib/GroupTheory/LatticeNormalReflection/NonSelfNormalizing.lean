module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.GroupTheory.Coset.Card

/-!
# Conjugacy Classes of Nontrivial Non-Self-Normalizing Subgroups

This module develops the general theory of nontrivial non-self-normalizing subgroups of a group
$G$, their $G$-conjugacy classes $\mathcal{D}(G)$, and the relative classes $\mathcal{D}_G(N)$
strictly contained in a subgroup $N \le G$, together with quotient decomposition and
distinct-class lower-bound techniques for finite groups.

## Main declarations

- **Self-normalizing subgroups**: `Subgroup.IsSelfNormalizing`, `Subgroup.isSelfNormalizing_def`,
  `Subgroup.isSelfNormalizing_iff`, `Subgroup.IsSelfNormalizing.normalizer_eq`,
  `Subgroup.not_isSelfNormalizing_iff_lt_normalizer`,
  `Subgroup.IsSelfNormalizing.eq_top_of_normal`,
  `Subgroup.normal_not_isSelfNormalizing_of_ne_top`, `Subgroup.isSelfNormalizing_top`,
  `Subgroup.isSelfNormalizing_bot_iff`, `Subgroup.map_isSelfNormalizing_iff`,
  `Subgroup.conj_smul_isSelfNormalizing_iff`, `Subgroup.conjAct_smul_isSelfNormalizing_iff`,
  `Subgroup.isSelfNormalizing_iff_of_mem_orbit`,
  `Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj`, `Subgroup.map_conjAct_orbit`,
  `Subgroup.map_mulAut_conj_orbit`, and `Subgroup.comap_mk'_isSelfNormalizing_iff`.
- **Conjugacy classes and counts**: `Group.nonSelfNormalizingSubgroups`,
  `Group.nonSelfNormalizingConjClasses`, `Group.nonSelfNormalizingClassCount`,
  `Group.nonSelfNormalizingSubgroupsIn`, `Group.nonSelfNormalizingConjClassesIn`,
  `Group.nonSelfNormalizingClassCountIn`, together with `*_def`, `mem_*_iff`, and `orbit_mem_*`
  characterizations, isomorphism invariance (`Group.nonSelfNormalizingClassCount_congr`,
  `Group.nonSelfNormalizingClassCountIn_congr`), vanishing on subsingletons and prime-order groups
  (`Group.nonSelfNormalizingClassCount_eq_zero_of_subsingleton`,
  `Group.nonSelfNormalizingClassCount_eq_zero_of_natCard_prime`), zero characterization and
  transfer (`Group.nonSelfNormalizingClassCount_eq_zero_iff`,
  `Group.nonSelfNormalizingClassCountIn_eq_zero_iff`,
  `Group.nonSelfNormalizingClassCount_eq_zero_of_nonSelfNormalizingClassCountIn_eq_zero`),
  and the quotient decomposition inequality
  `Group.nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le` (with subtraction and
  monotonicity corollaries).
- **Distinct-classes lower bounds**:
  `Group.card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit`,
  `Group.card_le_nonSelfNormalizingClassCount_of_injOn_natCard`,
  `Group.card_le_nonSelfNormalizingClassCountIn_of_pairwise_not_mem_orbit`, and
  `Group.card_le_nonSelfNormalizingClassCountIn_of_injOn_natCard`.

## References

* Maria Loukaki, *Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups
  are solvable*, arXiv:2502.14480 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### 1. Self-Normalizing Subgroups -/

namespace Subgroup

section SelfNormalizing

variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup $H \le G$ is *self-normalizing* (`H.IsSelfNormalizing`) if its normalizer in $G$
coincides with $H$, i.e., $N_G(H) = H$. -/
def IsSelfNormalizing (H : Subgroup G) : Prop :=
  Subgroup.normalizer (H : Set G) = H

/-- Definitional expansion of `Subgroup.IsSelfNormalizing`. -/
theorem isSelfNormalizing_def (H : Subgroup G) :
    H.IsSelfNormalizing = (Subgroup.normalizer (H : Set G) = H) := by rfl

/-- Characterization of `Subgroup.IsSelfNormalizing` as $N_G(H) = H$. -/
@[simp, grind =]
theorem isSelfNormalizing_iff {H : Subgroup G} :
    H.IsSelfNormalizing ↔ Subgroup.normalizer (H : Set G) = H := by rfl

/-- A self-normalizing subgroup equals its normalizer. -/
theorem IsSelfNormalizing.normalizer_eq {H : Subgroup G} (hH : H.IsSelfNormalizing) :
    Subgroup.normalizer (H : Set G) = H :=
  isSelfNormalizing_iff.mp hH

/-- A subgroup $H \le G$ fails to be self-normalizing if and only if it is strictly contained in
its normalizer ($H < N_G(H)$). -/
theorem not_isSelfNormalizing_iff_lt_normalizer {H : Subgroup G} :
    ¬ H.IsSelfNormalizing ↔ H < Subgroup.normalizer (H : Set G) := by
  rw [isSelfNormalizing_iff, lt_iff_le_and_ne, and_iff_right Subgroup.le_normalizer, ne_comm]

/-- Any self-normalizing normal subgroup of $G$ equals $\top$. -/
theorem IsSelfNormalizing.eq_top_of_normal {H : Subgroup G} [H.Normal]
    (hH : H.IsSelfNormalizing) : H = ⊤ :=
  hH.normalizer_eq.symm.trans (Subgroup.normalizer_eq_top H)

/-- Every proper normal subgroup $H \neq \top$ of $G$ is non-self-normalizing. -/
theorem normal_not_isSelfNormalizing_of_ne_top {H : Subgroup G} [H.Normal] (hH : H ≠ ⊤) :
    ¬ H.IsSelfNormalizing :=
  fun h ↦ hH h.eq_top_of_normal

/-- The full subgroup $\top \le G$ is always self-normalizing. -/
theorem isSelfNormalizing_top : (⊤ : Subgroup G).IsSelfNormalizing := by
  rw [isSelfNormalizing_iff]
  exact Subgroup.normalizer_eq_top ⊤

/-- The trivial subgroup $\bot \le G$ is self-normalizing if and only if `G` is a subsingleton. -/
theorem isSelfNormalizing_bot_iff : (⊥ : Subgroup G).IsSelfNormalizing ↔ Subsingleton G := by
  rw [isSelfNormalizing_iff, Subgroup.normalizer_eq_top, eq_comm]
  exact ⟨fun h ↦ subsingleton_of_forall_eq 1 fun g ↦ Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g),
    fun _ ↦ Subsingleton.elim _ _⟩

/-- Group isomorphisms preserve and reflect self-normalization. -/
theorem map_isSelfNormalizing_iff (e : G ≃* G') {H : Subgroup G} :
    (H.map e.toMonoidHom).IsSelfNormalizing ↔ H.IsSelfNormalizing := by
  rw [isSelfNormalizing_iff, isSelfNormalizing_iff, ← Subgroup.map_equiv_normalizer_eq H e]
  exact (Subgroup.map_injective e.injective).eq_iff

private lemma mulAut_conj_smul_eq_map (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H.map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  rfl

private lemma conjAct_smul_eq_mulAut_conj_smul (g : ConjAct G) (H : Subgroup G) :
    g • H = MulAut.conj (ConjAct.ofConjAct g) • H := by
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_eq_mulAut_conj, MulAut.smul_def]

/-- Conjugation by `MulAut.conj g` preserves and reflects self-normalization. -/
theorem conj_smul_isSelfNormalizing_iff (g : G) {H : Subgroup G} :
    (MulAut.conj g • H).IsSelfNormalizing ↔ H.IsSelfNormalizing := by
  rw [mulAut_conj_smul_eq_map]
  exact map_isSelfNormalizing_iff (MulAut.conj g)

/-- Conjugation by `g : ConjAct G` preserves and reflects self-normalization. -/
theorem conjAct_smul_isSelfNormalizing_iff (g : ConjAct G) {H : Subgroup G} :
    (g • H).IsSelfNormalizing ↔ H.IsSelfNormalizing := by
  rw [conjAct_smul_eq_mulAut_conj_smul]
  exact conj_smul_isSelfNormalizing_iff (ConjAct.ofConjAct g)

/-- Subgroups in the same `ConjAct G`-orbit are simultaneously self-normalizing or
non-self-normalizing. -/
theorem isSelfNormalizing_iff_of_mem_orbit {H K : Subgroup G}
    (h : K ∈ MulAction.orbit (ConjAct G) H) :
    K.IsSelfNormalizing ↔ H.IsSelfNormalizing := by
  rcases h with ⟨g, rfl⟩
  exact conjAct_smul_isSelfNormalizing_iff g

/-- A subgroup $K \le G$ lies in the `ConjAct G`-orbit of $H$ if and only if $K = g H g^{-1}$
for some $g \in G$ via `MulAut.conj`. -/
theorem mem_conjAct_orbit_iff_exists_mulAut_conj {H K : Subgroup G} :
    K ∈ MulAction.orbit (ConjAct G) H ↔ ∃ g : G, MulAut.conj g • H = K := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨ConjAct.ofConjAct g, (conjAct_smul_eq_mulAut_conj_smul g H).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨ConjAct.toConjAct g, ?_⟩
    rw [conjAct_smul_eq_mulAut_conj_smul, ConjAct.ofConjAct_toConjAct]

/-- A group isomorphism `e : G ≃* G'` maps the `ConjAct G`-orbit of `H` onto the
`ConjAct G'`-orbit of `H.map e.toMonoidHom`. -/
theorem map_conjAct_orbit (e : G ≃* G') (H : Subgroup G) :
    (Subgroup.map e.toMonoidHom) '' MulAction.orbit (ConjAct G) H =
      MulAction.orbit (ConjAct G') (H.map e.toMonoidHom) := by
  have hsmul : ∀ (g : G) (K : Subgroup G),
      (MulAut.conj g • K).map e.toMonoidHom = MulAut.conj (e g) • (K.map e.toMonoidHom) := by
    intro g K
    rw [mulAut_conj_smul_eq_map, mulAut_conj_smul_eq_map, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    simp [MulAut.conj_apply]
  ext L
  simp only [Set.mem_image, mem_conjAct_orbit_iff_exists_mulAut_conj]
  constructor
  · rintro ⟨K, ⟨g, rfl⟩, rfl⟩
    exact ⟨e g, (hsmul g H).symm⟩
  · rintro ⟨g', rfl⟩
    refine ⟨MulAut.conj (e.symm g') • H, ⟨e.symm g', rfl⟩, ?_⟩
    rw [hsmul, e.apply_symm_apply]

/-- Inner automorphisms `MulAut.conj g` preserve the `ConjAct G`-orbit of any subgroup $H$. -/
theorem map_mulAut_conj_orbit (g : G) (H : Subgroup G) :
    (Subgroup.map (MulAut.conj g).toMonoidHom) '' MulAction.orbit (ConjAct G) H =
      MulAction.orbit (ConjAct G) H := by
  rw [map_conjAct_orbit (MulAut.conj g) H, ← mulAut_conj_smul_eq_map]
  exact MulAction.orbit_eq_iff.mpr
    (mem_conjAct_orbit_iff_exists_mulAut_conj.mpr ⟨g, rfl⟩)

/-- Pulling back a subgroup $K \le G / N$ along `QuotientGroup.mk' N` preserves and reflects
self-normalization. -/
theorem comap_mk'_isSelfNormalizing_iff {N : Subgroup G} [N.Normal] {K : Subgroup (G ⧸ N)} :
    (K.comap (QuotientGroup.mk' N)).IsSelfNormalizing ↔ K.IsSelfNormalizing := by
  rw [isSelfNormalizing_iff, isSelfNormalizing_iff,
    ← Subgroup.comap_normalizer_eq_of_surjective K (QuotientGroup.mk'_surjective N)]
  exact (Subgroup.comap_injective (QuotientGroup.mk'_surjective N)).eq_iff

end SelfNormalizing

end Subgroup

/-! ### 2. Conjugacy Classes of Nontrivial Non-Self-Normalizing Subgroups -/

namespace Group

section ClassDefs

variable (G : Type*) [Group G]

/-- The set of nontrivial non-self-normalizing subgroups of `G`. -/
def nonSelfNormalizingSubgroups : Set (Subgroup G) :=
  {H : Subgroup G | H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing}

/-- Definitional equation for `Group.nonSelfNormalizingSubgroups`. -/
theorem nonSelfNormalizingSubgroups_def :
    nonSelfNormalizingSubgroups G = {H : Subgroup G | H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing} := by rfl

variable {G} in
/-- Membership characterization for `Group.nonSelfNormalizingSubgroups`. -/
@[simp, grind =]
theorem mem_nonSelfNormalizingSubgroups_iff {H : Subgroup G} :
    H ∈ nonSelfNormalizingSubgroups G ↔ H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing := by rfl

/-- The set $\mathcal{D}(G)$ of $G$-conjugacy classes (`ConjAct G`-orbits) of nontrivial
non-self-normalizing subgroups of `G`. -/
def nonSelfNormalizingConjClasses : Set (Set (Subgroup G)) :=
  (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' nonSelfNormalizingSubgroups G

/-- Definitional equation for `Group.nonSelfNormalizingConjClasses`. -/
theorem nonSelfNormalizingConjClasses_def :
    nonSelfNormalizingConjClasses G =
      (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' nonSelfNormalizingSubgroups G := by
  rfl

variable {G} in
/-- Membership characterization for `Group.nonSelfNormalizingConjClasses`. -/
theorem mem_nonSelfNormalizingConjClasses_iff {S : Set (Subgroup G)} :
    S ∈ nonSelfNormalizingConjClasses G ↔
      ∃ H ∈ nonSelfNormalizingSubgroups G, MulAction.orbit (ConjAct G) H = S := by rfl

/-- The number $|\mathcal{D}(G)|$ of $G$-conjugacy classes of nontrivial non-self-normalizing
subgroups of `G` (equal to `0` when empty or infinite). -/
noncomputable def nonSelfNormalizingClassCount : ℕ :=
  Nat.card (nonSelfNormalizingConjClasses G)

/-- Definitional equation for `Group.nonSelfNormalizingClassCount`. -/
theorem nonSelfNormalizingClassCount_def :
    nonSelfNormalizingClassCount G = Nat.card (nonSelfNormalizingConjClasses G) := by rfl

variable {G}

/-- The set of nontrivial non-self-normalizing subgroups of `G` strictly contained in `N`. -/
def nonSelfNormalizingSubgroupsIn (N : Subgroup G) : Set (Subgroup G) :=
  {H : Subgroup G | H ≠ ⊥ ∧ H < N ∧ ¬ H.IsSelfNormalizing}

/-- Definitional equation for `Group.nonSelfNormalizingSubgroupsIn`. -/
theorem nonSelfNormalizingSubgroupsIn_def (N : Subgroup G) :
    nonSelfNormalizingSubgroupsIn N =
      {H : Subgroup G | H ≠ ⊥ ∧ H < N ∧ ¬ H.IsSelfNormalizing} := by
  rfl

/-- Membership characterization for `Group.nonSelfNormalizingSubgroupsIn`. -/
@[simp, grind =]
theorem mem_nonSelfNormalizingSubgroupsIn_iff {N H : Subgroup G} :
    H ∈ nonSelfNormalizingSubgroupsIn N ↔ H ≠ ⊥ ∧ H < N ∧ ¬ H.IsSelfNormalizing := by rfl

/-- The set $\mathcal{D}_G(N)$ of $G$-conjugacy classes (`ConjAct G`-orbits) of nontrivial
non-self-normalizing subgroups of `G` strictly contained in `N`. -/
def nonSelfNormalizingConjClassesIn (N : Subgroup G) : Set (Set (Subgroup G)) :=
  (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) '' nonSelfNormalizingSubgroupsIn N

/-- Definitional equation for `Group.nonSelfNormalizingConjClassesIn`. -/
theorem nonSelfNormalizingConjClassesIn_def (N : Subgroup G) :
    nonSelfNormalizingConjClassesIn N =
      (fun H : Subgroup G ↦ MulAction.orbit (ConjAct G) H) ''
        nonSelfNormalizingSubgroupsIn N := by
  rfl

/-- Membership characterization for `Group.nonSelfNormalizingConjClassesIn`. -/
theorem mem_nonSelfNormalizingConjClassesIn_iff {N : Subgroup G} {S : Set (Subgroup G)} :
    S ∈ nonSelfNormalizingConjClassesIn N ↔
      ∃ H ∈ nonSelfNormalizingSubgroupsIn N, MulAction.orbit (ConjAct G) H = S := by rfl

/-- The number $|\mathcal{D}_G(N)|$ of $G$-conjugacy classes of nontrivial non-self-normalizing
subgroups of `G` strictly contained in `N` (equal to `0` when empty or infinite). -/
noncomputable def nonSelfNormalizingClassCountIn (N : Subgroup G) : ℕ :=
  Nat.card (nonSelfNormalizingConjClassesIn N)

/-- Definitional equation for `Group.nonSelfNormalizingClassCountIn`. -/
theorem nonSelfNormalizingClassCountIn_def (N : Subgroup G) :
    nonSelfNormalizingClassCountIn N = Nat.card (nonSelfNormalizingConjClassesIn N) := by rfl

end ClassDefs

section ClassLemmas

variable {G G' : Type*} [Group G] [Group G']

private lemma conjAct_smul_subgroup_eq (g : ConjAct G) (H : Subgroup G) :
    g • H = H.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    ConjAct.smul_eq_mulAut_conj]

private lemma mem_toConjAct_smul_iff {g x : G} {H : Subgroup G} :
    x ∈ ConjAct.toConjAct g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [ConjAct.toConjAct_smul]
    simpa [mul_assoc] using hh
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    rw [ConjAct.toConjAct_smul]
    simp [mul_assoc]

private lemma conjAct_smul_ne_bot_iff (g : ConjAct G) {H : Subgroup G} :
    g • H ≠ ⊥ ↔ H ≠ ⊥ := by
  rw [conjAct_smul_subgroup_eq]
  let e := MulAut.conj (ConjAct.ofConjAct g)
  change H.map e.toMonoidHom ≠ ⊥ ↔ H ≠ ⊥
  rw [not_iff_not, Subgroup.map_eq_bot_iff_of_injective _ e.injective]

private lemma conjAct_smul_lt_normal_iff (g : ConjAct G) {N H : Subgroup G} [N.Normal] :
    g • H < N ↔ H < N := by
  rw [conjAct_smul_subgroup_eq]
  let e := MulAut.conj (ConjAct.ofConjAct g)
  have hN : N.map e.toMonoidHom = N := Subgroup.Normal.map_conj_eq N (ConjAct.ofConjAct g)
  change H.map e.toMonoidHom < N ↔ H < N
  nth_rw 1 [← hN]
  exact Subgroup.map_lt_map_iff_of_injective e.injective

private lemma natCard_eq_of_mem_orbit {H K : Subgroup G}
    (h : K ∈ MulAction.orbit (ConjAct G) H) : Nat.card K = Nat.card H := by
  rcases h with ⟨g, rfl⟩
  dsimp only
  rw [conjAct_smul_subgroup_eq]
  exact (Nat.card_congr
    ((MulAut.conj (ConjAct.ofConjAct g)).subgroupMap H).toEquiv).symm

/-- An orbit `MulAction.orbit (ConjAct G) H` belongs to `nonSelfNormalizingConjClasses G` if and
only if `H` belongs to `nonSelfNormalizingSubgroups G`. -/
theorem orbit_mem_nonSelfNormalizingConjClasses_iff {H : Subgroup G} :
    MulAction.orbit (ConjAct G) H ∈ nonSelfNormalizingConjClasses G ↔
      H ∈ nonSelfNormalizingSubgroups G := by
  rw [mem_nonSelfNormalizingConjClasses_iff]
  constructor
  · rintro ⟨K, hK, horb⟩
    have hmem : H ∈ MulAction.orbit (ConjAct G) K := by
      rw [horb]; exact MulAction.mem_orbit_self H
    rcases hmem with ⟨g, rfl⟩
    rw [mem_nonSelfNormalizingSubgroups_iff] at hK ⊢
    exact ⟨(conjAct_smul_ne_bot_iff g).mpr hK.1,
      (Subgroup.conjAct_smul_isSelfNormalizing_iff g).not.mpr hK.2⟩
  · intro hH
    exact ⟨H, hH, rfl⟩

/-- When `N` is normal in `G`, an orbit `MulAction.orbit (ConjAct G) H` belongs to
`nonSelfNormalizingConjClassesIn N` if and only if `H ∈ nonSelfNormalizingSubgroupsIn N`. -/
theorem orbit_mem_nonSelfNormalizingConjClassesIn_iff {N H : Subgroup G} [N.Normal] :
    MulAction.orbit (ConjAct G) H ∈ nonSelfNormalizingConjClassesIn N ↔
      H ∈ nonSelfNormalizingSubgroupsIn N := by
  rw [mem_nonSelfNormalizingConjClassesIn_iff]
  constructor
  · rintro ⟨K, hK, horb⟩
    have hmem : H ∈ MulAction.orbit (ConjAct G) K := by
      rw [horb]; exact MulAction.mem_orbit_self H
    rcases hmem with ⟨g, rfl⟩
    rw [mem_nonSelfNormalizingSubgroupsIn_iff] at hK ⊢
    exact ⟨(conjAct_smul_ne_bot_iff g).mpr hK.1,
      (conjAct_smul_lt_normal_iff g).mpr hK.2.1,
      (Subgroup.conjAct_smul_isSelfNormalizing_iff g).not.mpr hK.2.2⟩
  · intro hH
    exact ⟨H, hH, rfl⟩

/-- Isomorphic groups have the same number of conjugacy classes of nontrivial
non-self-normalizing subgroups. -/
theorem nonSelfNormalizingClassCount_congr (e : G ≃* G') :
    nonSelfNormalizingClassCount G = nonSelfNormalizingClassCount G' := by
  rw [nonSelfNormalizingClassCount_def, nonSelfNormalizingClassCount_def]
  let mapSub : Subgroup G ≃ Subgroup G' :=
    { toFun := Subgroup.map e.toMonoidHom
      invFun := Subgroup.map e.symm.toMonoidHom
      left_inv := fun H ↦ by rw [Subgroup.map_map]; simp
      right_inv := fun K ↦ by rw [Subgroup.map_map]; simp }
  have he : Function.Injective e.toMonoidHom := e.injective
  have hmem_iff : ∀ H : Subgroup G,
      mapSub H ∈ nonSelfNormalizingSubgroups G' ↔ H ∈ nonSelfNormalizingSubgroups G := by
    intro H
    simp only [mapSub, Equiv.coe_fn_mk, mem_nonSelfNormalizingSubgroups_iff,
      Subgroup.map_isSelfNormalizing_iff e, ne_eq,
      Subgroup.map_eq_bot_iff_of_injective _ he]
  refine Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦
        ⟨mapSub '' S, by
          rcases (mem_nonSelfNormalizingConjClasses_iff.mp hS) with ⟨H, hH, rfl⟩
          exact mem_nonSelfNormalizingConjClasses_iff.mpr
            ⟨mapSub H, (hmem_iff H).mpr hH, (Subgroup.map_conjAct_orbit e H).symm⟩⟩
      invFun := fun ⟨S', hS'⟩ ↦
        ⟨mapSub.symm '' S', by
          rcases (mem_nonSelfNormalizingConjClasses_iff.mp hS') with ⟨K, hK, rfl⟩
          have hK' : mapSub.symm K ∈ nonSelfNormalizingSubgroups G := by
            rw [← hmem_iff (mapSub.symm K), Equiv.apply_symm_apply]
            exact hK
          refine mem_nonSelfNormalizingConjClasses_iff.mpr ⟨mapSub.symm K, hK', ?_⟩
          have h1 := Subgroup.map_conjAct_orbit e (mapSub.symm K)
          change mapSub '' MulAction.orbit (ConjAct G) (mapSub.symm K) =
            MulAction.orbit (ConjAct G') (mapSub (mapSub.symm K)) at h1
          rw [Equiv.apply_symm_apply] at h1
          rw [← h1]
          ext L
          simp⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext L; simp)
      right_inv := fun ⟨S', _⟩ ↦ Subtype.ext (by ext L; simp) }

/-- Isomorphic groups preserve the relative conjugacy class count
`nonSelfNormalizingClassCountIn`. -/
theorem nonSelfNormalizingClassCountIn_congr (e : G ≃* G') (N : Subgroup G) :
    nonSelfNormalizingClassCountIn (N.map e.toMonoidHom) = nonSelfNormalizingClassCountIn N := by
  rw [nonSelfNormalizingClassCountIn_def, nonSelfNormalizingClassCountIn_def]
  let mapSub : Subgroup G ≃ Subgroup G' :=
    { toFun := Subgroup.map e.toMonoidHom
      invFun := Subgroup.map e.symm.toMonoidHom
      left_inv := fun H ↦ by rw [Subgroup.map_map]; simp
      right_inv := fun K ↦ by rw [Subgroup.map_map]; simp }
  have he : Function.Injective e.toMonoidHom := e.injective
  have hmem_iff : ∀ H : Subgroup G,
      mapSub H ∈ nonSelfNormalizingSubgroupsIn (N.map e.toMonoidHom) ↔
        H ∈ nonSelfNormalizingSubgroupsIn N := by
    intro H
    simp only [mapSub, Equiv.coe_fn_mk, mem_nonSelfNormalizingSubgroupsIn_iff,
      Subgroup.map_isSelfNormalizing_iff e, ne_eq,
      Subgroup.map_eq_bot_iff_of_injective _ he,
      Subgroup.map_lt_map_iff_of_injective he]
  refine (Nat.card_congr
    { toFun := fun ⟨S, hS⟩ ↦
        ⟨mapSub '' S, by
          rcases (mem_nonSelfNormalizingConjClassesIn_iff.mp hS) with ⟨H, hH, rfl⟩
          exact mem_nonSelfNormalizingConjClassesIn_iff.mpr
            ⟨mapSub H, (hmem_iff H).mpr hH, (Subgroup.map_conjAct_orbit e H).symm⟩⟩
      invFun := fun ⟨S', hS'⟩ ↦
        ⟨mapSub.symm '' S', by
          rcases (mem_nonSelfNormalizingConjClassesIn_iff.mp hS') with ⟨K, hK, rfl⟩
          have hK' : mapSub.symm K ∈ nonSelfNormalizingSubgroupsIn N := by
            rw [← hmem_iff (mapSub.symm K), Equiv.apply_symm_apply]
            exact hK
          refine mem_nonSelfNormalizingConjClassesIn_iff.mpr ⟨mapSub.symm K, hK', ?_⟩
          have h1 := Subgroup.map_conjAct_orbit e (mapSub.symm K)
          change mapSub '' MulAction.orbit (ConjAct G) (mapSub.symm K) =
            MulAction.orbit (ConjAct G') (mapSub (mapSub.symm K)) at h1
          rw [Equiv.apply_symm_apply] at h1
          rw [← h1]
          ext L
          simp⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by ext L; simp)
      right_inv := fun ⟨S', _⟩ ↦ Subtype.ext (by ext L; simp) }).symm

/-- A subsingleton group has no nontrivial subgroups, hence
`nonSelfNormalizingClassCount G = 0`. -/
theorem nonSelfNormalizingClassCount_eq_zero_of_subsingleton [Subsingleton G] :
    nonSelfNormalizingClassCount G = 0 := by
  rw [nonSelfNormalizingClassCount_def, Nat.card_eq_zero]
  left
  rw [isEmpty_subtype]
  intro S hS
  rcases mem_nonSelfNormalizingConjClasses_iff.mp hS with ⟨H, hH, _⟩
  rw [mem_nonSelfNormalizingSubgroups_iff] at hH
  exact hH.1 (Subsingleton.elim H ⊥)

/-- A group of prime order has no nontrivial proper subgroups, so
`nonSelfNormalizingClassCount G = 0`. -/
theorem nonSelfNormalizingClassCount_eq_zero_of_natCard_prime {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p) :
    nonSelfNormalizingClassCount G = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ hp.ne_zero)
  rw [nonSelfNormalizingClassCount_def, Nat.card_eq_zero]
  left
  rw [isEmpty_subtype]
  intro S hS
  rcases mem_nonSelfNormalizingConjClasses_iff.mp hS with ⟨H, hH, _⟩
  rw [mem_nonSelfNormalizingSubgroups_iff] at hH
  have hdvd : Nat.card H ∣ p := hG ▸ Subgroup.card_subgroup_dvd_card H
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
  · exact hH.1 ((Subgroup.eq_bot_iff_card H).mpr h1)
  · have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (hp_eq.trans hG.symm)
    exact hH.2 (htop ▸ Subgroup.isSelfNormalizing_top)

private lemma finite_subgroup [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective _ SetLike.coe_injective

/-- For a finite group `G`, `nonSelfNormalizingClassCount G = 0` if and only if every nontrivial
subgroup of `G` is self-normalizing. -/
theorem nonSelfNormalizingClassCount_eq_zero_iff [Finite G] :
    nonSelfNormalizingClassCount G = 0 ↔
      ∀ H : Subgroup G, H ≠ ⊥ → H.IsSelfNormalizing := by
  have : Finite (Subgroup G) := finite_subgroup
  have hnotinf : ¬ Infinite (nonSelfNormalizingConjClasses G) :=
    not_infinite_iff_finite.mpr inferInstance
  rw [nonSelfNormalizingClassCount_def, Nat.card_eq_zero, or_iff_left hnotinf, isEmpty_subtype]
  simp only [mem_nonSelfNormalizingConjClasses_iff, mem_nonSelfNormalizingSubgroups_iff,
    not_exists, not_and]
  constructor
  · intro h H hbot
    by_contra hnsn
    exact h (MulAction.orbit (ConjAct G) H) H ⟨hbot, hnsn⟩ rfl
  · intro h _ H ⟨hbot, hnsn⟩ _
    exact hnsn (h H hbot)

/-- For a finite group `G` and subgroup `N`, `nonSelfNormalizingClassCountIn N = 0` if and only if
every nontrivial subgroup strictly contained in `N` is self-normalizing in `G`. -/
theorem nonSelfNormalizingClassCountIn_eq_zero_iff [Finite G] {N : Subgroup G} :
    nonSelfNormalizingClassCountIn N = 0 ↔
      ∀ H : Subgroup G, H ≠ ⊥ → H < N → H.IsSelfNormalizing := by
  have : Finite (Subgroup G) := finite_subgroup
  have hnotinf : ¬ Infinite (nonSelfNormalizingConjClassesIn N) :=
    not_infinite_iff_finite.mpr inferInstance
  rw [nonSelfNormalizingClassCountIn_def, Nat.card_eq_zero, or_iff_left hnotinf, isEmpty_subtype]
  simp only [mem_nonSelfNormalizingConjClassesIn_iff, mem_nonSelfNormalizingSubgroupsIn_iff,
    not_exists, not_and]
  constructor
  · intro h H hbot hlt
    by_contra hnsn
    exact h (MulAction.orbit (ConjAct G) H) H ⟨hbot, hlt, hnsn⟩ rfl
  · intro h _ H ⟨hbot, hlt, hnsn⟩ _
    exact hnsn (h H hbot hlt)

/-- If a subgroup `N` of a finite group `G` has `nonSelfNormalizingClassCountIn N = 0`, then
`nonSelfNormalizingClassCount N = 0`. -/
theorem nonSelfNormalizingClassCount_eq_zero_of_nonSelfNormalizingClassCountIn_eq_zero
    [Finite G] {N : Subgroup G} (h : nonSelfNormalizingClassCountIn N = 0) :
    nonSelfNormalizingClassCount N = 0 := by
  rw [nonSelfNormalizingClassCountIn_eq_zero_iff] at h
  rw [nonSelfNormalizingClassCount_eq_zero_iff]
  intro K hKbot
  by_cases hKtop : K = ⊤
  · exact hKtop ▸ Subgroup.isSelfNormalizing_top
  · let H : Subgroup G := K.map N.subtype
    have hHbot : H ≠ ⊥ := by
      intro hbot
      rw [Subgroup.map_eq_bot_iff_of_injective K N.subtype_injective] at hbot
      exact hKbot hbot
    have hHle : H ≤ N := Subgroup.map_subtype_le K
    have hHK : H.subgroupOf N = K :=
      Subgroup.comap_map_eq_self_of_injective N.subtype_injective K
    have hHlt : H < N := by
      refine lt_of_le_of_ne hHle fun hEq ↦ hKtop ?_
      rw [← hHK, hEq, Subgroup.subgroupOf_self]
    have hHsn : H.IsSelfNormalizing := h H hHbot hHlt
    rw [Subgroup.isSelfNormalizing_iff, ← hHK, ← Subgroup.subgroupOf_normalizer_eq hHle,
      hHsn.normalizer_eq]

/-- **Quotient decomposition bound**: if $N \trianglelefteq G$ is a proper nontrivial normal
subgroup of a finite group $G$, then
$|\mathcal{D}(G / N)| + |\mathcal{D}_G(N)| + 1 \le |\mathcal{D}(G)|$. -/
theorem nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le [Finite G]
    {N : Subgroup G} [N.Normal] (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    nonSelfNormalizingClassCount (G ⧸ N) + nonSelfNormalizingClassCountIn N + 1 ≤
      nonSelfNormalizingClassCount G := by
  have : Finite (G ⧸ N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
  have : Finite (Subgroup G) := finite_subgroup
  have : Finite (Subgroup (G ⧸ N)) := finite_subgroup
  rw [nonSelfNormalizingClassCount_def, nonSelfNormalizingClassCountIn_def,
    nonSelfNormalizingClassCount_def]
  have hcomap_smul : ∀ (g : G) (K : Subgroup (G ⧸ N)),
      (ConjAct.toConjAct (QuotientGroup.mk' N g) • K).comap (QuotientGroup.mk' N) =
        ConjAct.toConjAct g • (K.comap (QuotientGroup.mk' N)) := by
    intro g K
    ext x
    simp only [Subgroup.mem_comap, mem_toConjAct_smul_iff, map_mul, map_inv]
  have hN_lt_comap : ∀ K : Subgroup (G ⧸ N), K ≠ ⊥ → N < K.comap (QuotientGroup.mk' N) := by
    intro K hKbot
    refine lt_of_le_of_ne (QuotientGroup.le_comap_mk' N K) fun hEq ↦ hKbot ?_
    have h1 := congrArg (Subgroup.map (QuotientGroup.mk' N)) hEq
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h1
    rw [← h1, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hcomap_mem : ∀ {K : Subgroup (G ⧸ N)}, K ∈ nonSelfNormalizingSubgroups (G ⧸ N) →
      K.comap (QuotientGroup.mk' N) ∈ nonSelfNormalizingSubgroups G := by
    intro K hK
    rw [mem_nonSelfNormalizingSubgroups_iff] at hK ⊢
    refine ⟨fun h0 ↦ hbot (le_bot_iff.mp ((QuotientGroup.le_comap_mk' N K).trans h0.le)), ?_⟩
    exact Subgroup.comap_mk'_isSelfNormalizing_iff.not.mpr hK.2
  have hN_mem : N ∈ nonSelfNormalizingSubgroups G :=
    ⟨hbot, Subgroup.normal_not_isSelfNormalizing_of_ne_top htop⟩
  let f : nonSelfNormalizingConjClasses (G ⧸ N) ⊕
      nonSelfNormalizingConjClassesIn N ⊕ Unit → nonSelfNormalizingConjClasses G
    | Sum.inl ⟨S, hS⟩ =>
      let K := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS)
      let hK := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS)
      ⟨MulAction.orbit (ConjAct G) (K.comap (QuotientGroup.mk' N)),
        mem_nonSelfNormalizingConjClasses_iff.mpr
          ⟨K.comap (QuotientGroup.mk' N), hcomap_mem hK.1, rfl⟩⟩
    | Sum.inr (Sum.inl ⟨S, hS⟩) =>
      let H := Classical.choose (mem_nonSelfNormalizingConjClassesIn_iff.mp hS)
      let hH := Classical.choose_spec (mem_nonSelfNormalizingConjClassesIn_iff.mp hS)
      ⟨S, mem_nonSelfNormalizingConjClasses_iff.mpr ⟨H, ⟨hH.1.1, hH.1.2.2⟩, hH.2⟩⟩
    | Sum.inr (Sum.inr _) =>
      ⟨MulAction.orbit (ConjAct G) N,
        mem_nonSelfNormalizingConjClasses_iff.mpr ⟨N, hN_mem, rfl⟩⟩
  have hinj : Function.Injective f := by
    rintro (⟨S₁, hS₁⟩ | ⟨S₁, hS₁⟩ | ⟨⟩) (⟨S₂, hS₂⟩ | ⟨S₂, hS₂⟩ | ⟨⟩) hEq
    · dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let K₁ := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS₁)
      let K₂ := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS₂)
      have hK₁ := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS₁)
      have hK₂ := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS₂)
      have hmem : K₁.comap (QuotientGroup.mk' N) ∈
          MulAction.orbit (ConjAct G) (K₂.comap (QuotientGroup.mk' N)) := by
        rw [← horb]; exact MulAction.mem_orbit_self _
      rcases hmem with ⟨g, hg⟩
      change g • K₂.comap (QuotientGroup.mk' N) = K₁.comap (QuotientGroup.mk' N) at hg
      have hKeq : ConjAct.toConjAct (QuotientGroup.mk' N (ConjAct.ofConjAct g)) • K₂ = K₁ := by
        have h1 := hcomap_smul (ConjAct.ofConjAct g) K₂
        rw [ConjAct.toConjAct_ofConjAct, hg] at h1
        exact Subgroup.comap_injective (QuotientGroup.mk'_surjective N) h1
      apply congrArg Sum.inl
      apply Subtype.ext
      change S₁ = S₂
      rw [← hK₁.2, ← hK₂.2]
      exact MulAction.orbit_eq_iff.mpr
        ⟨ConjAct.toConjAct (QuotientGroup.mk' N (ConjAct.ofConjAct g)), hKeq⟩
    · exfalso
      dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let K₁ := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS₁)
      have hK₁ := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS₁)
      let H₂ := Classical.choose (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₂)
      have hH₂ := Classical.choose_spec (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₂)
      have hmem : K₁.comap (QuotientGroup.mk' N) ∈ S₂ := by
        rw [← horb]; exact MulAction.mem_orbit_self _
      rw [← hH₂.2] at hmem
      rcases hmem with ⟨g, hg⟩
      have hlt1 : N < K₁.comap (QuotientGroup.mk' N) := hN_lt_comap K₁ hK₁.1.1
      have hlt2 : K₁.comap (QuotientGroup.mk' N) < N := by
        rw [← hg]
        exact (conjAct_smul_lt_normal_iff g).mpr hH₂.1.2.1
      exact (hlt1.trans hlt2).false
    · exfalso
      dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let K₁ := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS₁)
      have hK₁ := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS₁)
      have hmem : K₁.comap (QuotientGroup.mk' N) ∈ MulAction.orbit (ConjAct G) N := by
        rw [← horb]; exact MulAction.mem_orbit_self _
      rcases hmem with ⟨g, hg⟩
      change g • N = K₁.comap (QuotientGroup.mk' N) at hg
      have heqN : g • N = N := by
        rw [conjAct_smul_subgroup_eq]
        exact Subgroup.Normal.map_conj_eq N (ConjAct.ofConjAct g)
      rw [heqN] at hg
      exact (hN_lt_comap K₁ hK₁.1.1).ne hg
    · exfalso
      dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let H₁ := Classical.choose (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₁)
      have hH₁ := Classical.choose_spec (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₁)
      let K₂ := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS₂)
      have hK₂ := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS₂)
      have hmem : K₂.comap (QuotientGroup.mk' N) ∈ S₁ := by
        rw [horb]; exact MulAction.mem_orbit_self _
      rw [← hH₁.2] at hmem
      rcases hmem with ⟨g, hg⟩
      have hlt1 : N < K₂.comap (QuotientGroup.mk' N) := hN_lt_comap K₂ hK₂.1.1
      have hlt2 : K₂.comap (QuotientGroup.mk' N) < N := by
        rw [← hg]
        exact (conjAct_smul_lt_normal_iff g).mpr hH₁.1.2.1
      exact (hlt1.trans hlt2).false
    · dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Subtype.ext horb)
    · exfalso
      dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let H₁ := Classical.choose (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₁)
      have hH₁ := Classical.choose_spec (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₁)
      have hmem : H₁ ∈ MulAction.orbit (ConjAct G) N := by
        rw [← horb, ← hH₁.2]; exact MulAction.mem_orbit_self _
      rcases hmem with ⟨g, hg⟩
      change g • N = H₁ at hg
      have heqN : g • N = N := by
        rw [conjAct_smul_subgroup_eq]
        exact Subgroup.Normal.map_conj_eq N (ConjAct.ofConjAct g)
      rw [heqN] at hg
      exact hH₁.1.2.1.ne hg.symm
    · exfalso
      dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let K₂ := Classical.choose (mem_nonSelfNormalizingConjClasses_iff.mp hS₂)
      have hK₂ := Classical.choose_spec (mem_nonSelfNormalizingConjClasses_iff.mp hS₂)
      have hmem : K₂.comap (QuotientGroup.mk' N) ∈ MulAction.orbit (ConjAct G) N := by
        rw [horb]; exact MulAction.mem_orbit_self _
      rcases hmem with ⟨g, hg⟩
      change g • N = K₂.comap (QuotientGroup.mk' N) at hg
      have heqN : g • N = N := by
        rw [conjAct_smul_subgroup_eq]
        exact Subgroup.Normal.map_conj_eq N (ConjAct.ofConjAct g)
      rw [heqN] at hg
      exact (hN_lt_comap K₂ hK₂.1.1).ne hg
    · exfalso
      dsimp only [f] at hEq
      have horb := congrArg Subtype.val hEq
      dsimp only at horb
      let H₂ := Classical.choose (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₂)
      have hH₂ := Classical.choose_spec (mem_nonSelfNormalizingConjClassesIn_iff.mp hS₂)
      have hmem : H₂ ∈ MulAction.orbit (ConjAct G) N := by
        rw [horb, ← hH₂.2]; exact MulAction.mem_orbit_self _
      rcases hmem with ⟨g, hg⟩
      change g • N = H₂ at hg
      have heqN : g • N = N := by
        rw [conjAct_smul_subgroup_eq]
        exact Subgroup.Normal.map_conj_eq N (ConjAct.ofConjAct g)
      rw [heqN] at hg
      exact hH₂.1.2.1.ne hg.symm
    · rfl
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum, Nat.card_sum, Nat.card_unique (α := Unit)] at hle
  omega

/-- Subtraction form of the quotient decomposition bound:
$|\mathcal{D}(G / N)| \le |\mathcal{D}(G)| - |\mathcal{D}_G(N)| - 1$. -/
theorem nonSelfNormalizingClassCount_quotient_le_sub [Finite G] {N : Subgroup G} [N.Normal]
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    nonSelfNormalizingClassCount (G ⧸ N) ≤
      nonSelfNormalizingClassCount G - nonSelfNormalizingClassCountIn N - 1 := by
  have h := nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le hbot htop
  omega

/-- Simplified subtraction form of the quotient decomposition bound:
$|\mathcal{D}(G / N)| \le |\mathcal{D}(G)| - 1$. -/
theorem nonSelfNormalizingClassCount_quotient_le_sub_one [Finite G] {N : Subgroup G} [N.Normal]
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    nonSelfNormalizingClassCount (G ⧸ N) ≤ nonSelfNormalizingClassCount G - 1 := by
  have h := nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le hbot htop
  omega

/-- Passing to any quotient `G ⧸ N` of a finite group does not increase
`nonSelfNormalizingClassCount`. -/
theorem nonSelfNormalizingClassCount_quotient_le [Finite G] (N : Subgroup G) [N.Normal] :
    nonSelfNormalizingClassCount (G ⧸ N) ≤ nonSelfNormalizingClassCount G := by
  by_cases hbot : N = ⊥
  · subst hbot
    exact le_of_eq (nonSelfNormalizingClassCount_congr (QuotientGroup.quotientBot))
  · by_cases htop : N = ⊤
    · subst htop
      have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
      rw [nonSelfNormalizingClassCount_eq_zero_of_subsingleton]
      exact Nat.zero_le _
    · have h := nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le hbot htop
      omega

/-- Any finite set `S` of nontrivial non-self-normalizing subgroups of `G` lying in pairwise
distinct `ConjAct G`-orbits yields `S.card ≤ nonSelfNormalizingClassCount G`. -/
theorem card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit [Finite G]
    (S : Finset (Subgroup G))
    (hS : ∀ H ∈ S, H ∈ nonSelfNormalizingSubgroups G)
    (hdisj : (S : Set (Subgroup G)).Pairwise fun H K ↦ K ∉ MulAction.orbit (ConjAct G) H) :
    S.card ≤ nonSelfNormalizingClassCount G := by
  have : Finite (Subgroup G) := finite_subgroup
  rw [nonSelfNormalizingClassCount_def]
  let f : S → nonSelfNormalizingConjClasses G := fun ⟨H, hH⟩ ↦
    ⟨MulAction.orbit (ConjAct G) H, mem_nonSelfNormalizingConjClasses_iff.mpr ⟨H, hS H hH, rfl⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨H, hH⟩ ⟨K, hK⟩ hEq
    by_contra hne
    have hK_ne : H ≠ K := fun h ↦ hne (Subtype.ext h)
    have horb : MulAction.orbit (ConjAct G) H = MulAction.orbit (ConjAct G) K :=
      congrArg Subtype.val hEq
    have hmem : K ∈ MulAction.orbit (ConjAct G) H := by
      rw [horb]; exact MulAction.mem_orbit_self K
    exact hdisj hH hK hK_ne hmem
  have hle := Nat.card_le_card_of_injective f hinj
  simpa using hle

/-- Any finite set `S` of nontrivial non-self-normalizing subgroups of `G` having pairwise
distinct cardinalities yields `S.card ≤ nonSelfNormalizingClassCount G`. -/
theorem card_le_nonSelfNormalizingClassCount_of_injOn_natCard [Finite G]
    (S : Finset (Subgroup G))
    (hS : ∀ H ∈ S, H ∈ nonSelfNormalizingSubgroups G)
    (hinj : (S : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H) :
    S.card ≤ nonSelfNormalizingClassCount G := by
  refine card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit S hS ?_
  intro H hH K hK hne hmem
  exact hne (hinj hH hK (natCard_eq_of_mem_orbit hmem).symm)

/-- Any finite set `S` of nontrivial non-self-normalizing subgroups strictly contained in `N` and
lying in pairwise distinct `ConjAct G`-orbits yields
`S.card ≤ nonSelfNormalizingClassCountIn N`. -/
theorem card_le_nonSelfNormalizingClassCountIn_of_pairwise_not_mem_orbit [Finite G]
    {N : Subgroup G} (S : Finset (Subgroup G))
    (hS : ∀ H ∈ S, H ∈ nonSelfNormalizingSubgroupsIn N)
    (hdisj : (S : Set (Subgroup G)).Pairwise fun H K ↦ K ∉ MulAction.orbit (ConjAct G) H) :
    S.card ≤ nonSelfNormalizingClassCountIn N := by
  have : Finite (Subgroup G) := finite_subgroup
  rw [nonSelfNormalizingClassCountIn_def]
  let f : S → nonSelfNormalizingConjClassesIn N := fun ⟨H, hH⟩ ↦
    ⟨MulAction.orbit (ConjAct G) H, mem_nonSelfNormalizingConjClassesIn_iff.mpr ⟨H, hS H hH, rfl⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨H, hH⟩ ⟨K, hK⟩ hEq
    by_contra hne
    have hK_ne : H ≠ K := fun h ↦ hne (Subtype.ext h)
    have horb : MulAction.orbit (ConjAct G) H = MulAction.orbit (ConjAct G) K :=
      congrArg Subtype.val hEq
    have hmem : K ∈ MulAction.orbit (ConjAct G) H := by
      rw [horb]; exact MulAction.mem_orbit_self K
    exact hdisj hH hK hK_ne hmem
  have hle := Nat.card_le_card_of_injective f hinj
  simpa using hle

/-- Any finite set `S` of nontrivial non-self-normalizing subgroups strictly contained in `N` and
having pairwise distinct cardinalities yields `S.card ≤ nonSelfNormalizingClassCountIn N`. -/
theorem card_le_nonSelfNormalizingClassCountIn_of_injOn_natCard [Finite G]
    {N : Subgroup G} (S : Finset (Subgroup G))
    (hS : ∀ H ∈ S, H ∈ nonSelfNormalizingSubgroupsIn N)
    (hinj : (S : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H) :
    S.card ≤ nonSelfNormalizingClassCountIn N := by
  refine card_le_nonSelfNormalizingClassCountIn_of_pairwise_not_mem_orbit S hS ?_
  intro H hH K hK hne hmem
  exact hne (hinj hH hK (natCard_eq_of_mem_orbit hmem).symm)

end ClassLemmas

end Group
