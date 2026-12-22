module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.DerivedCentralQuotient
public import TauCeti.GroupTheory.Subgroup.Simple

/-!
# Simplicity Characterizations, Maximal Normal Subgroups, and Direct Products

This module develops unconditional characterizations of simple groups, the lattice and quotient
theory of maximal normal subgroups, the abelian-versus-perfect dichotomy for arbitrary simple
groups and maximal normal subgroups, the four-subgroup classification of normal subgroups of a
direct product of simple groups when at least one factor is non-commutative, and concrete
sharpness witnesses on $A_5$ and $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})^2$.

## Main declarations

- `isSimpleGroup_iff_normalClosure_singleton_eq_top`,
  `isSimpleGroup_of_isConj_of_normalClosure_eq_top`,
  `isSimpleGroup_iff_exists_isConj_normalClosure_eq_top`,
  `IsSimpleGroup.injective_or_eq_one`,
  `isSimpleGroup_iff_forall_monoidHom_injective_or_eq_one`,
  `isSimpleGroup_tfae`: unconditional normal-closure, conjugacy-covering, and homomorphism
  rigidity characterizations of `IsSimpleGroup G` without torsion or finiteness assumptions.
- `Subgroup.IsMaximalNormal`, `Subgroup.isMaximalNormal_def`, `Subgroup.not_isMaximalNormal_top`,
  `Subgroup.isMaximalNormal_comap_iff_of_surjective`,
  `Subgroup.isMaximalNormal_map_iff_of_surjective`,
  `Subgroup.isMaximalNormal_comap_mulEquiv_iff`,
  `Subgroup.isMaximalNormal_map_mulEquiv_iff`: maximal normal subgroups of $G$ and their
  invariance under surjective homomorphisms and multiplicative equivalences.
- `QuotientGroup.isSimpleGroup_iff_isMaximalNormal`, `Subgroup.isMaximalNormal_bot_iff`,
  `Subgroup.isMaximalNormal_iff_sup_normalClosure_singleton`,
  `Subgroup.IsMaximalNormal.of_isCoatom`, `Subgroup.isMaximalNormal_iff_isCoatom`: quotient
  simplicity equivalence, singleton normal-closure join criterion, and comparison with subgroup
  lattice coatoms.
- `IsSimpleGroup.finite_of_isMulCommutative`, `IsSimpleGroup.isCyclic_of_isMulCommutative`,
  `IsSimpleGroup.prime_card_of_isMulCommutative`,
  `IsSimpleGroup.conj_injective_of_not_isMulCommutative`,
  `IsSimpleGroup.commutative_or_perfect_center_eq_bot`,
  `Subgroup.IsMaximalNormal.commutator_le_and_prime_index_or_sup_commutator_eq_top`: unconditional
  prime-order cyclic versus non-commutative perfect centerless dichotomy for simple groups and
  maximal normal subgroups.
- `Subgroup.eq_factor_of_normal_prod_of_not_isMulCommutative_left`,
  `Subgroup.eq_range_inl_or_inr_of_normal_prod_of_not_isMulCommutative_left`,
  `Subgroup.eq_factor_of_normal_prod_of_not_isMulCommutative_right`,
  `Subgroup.eq_range_inl_or_inr_of_normal_prod_of_not_isMulCommutative_right`,
  `Subgroup.eq_factor_of_normal_prod_of_not_isMulCommutative`,
  `Subgroup.eq_range_inl_or_inr_of_normal_prod_of_not_isMulCommutative`: classification of normal
  subgroups of $G_1 \times G_2$ for simple groups $G_1, G_2$ with $G_1$ or $G_2$ non-commutative.
- `Subgroup.diagonal`, `Subgroup.normal_diagonal_iff`,
  `Subgroup.isMaximalNormal_bot_alternatingGroup_fin_five`,
  `Subgroup.cyclicThreeAltFinFive`,
  `Subgroup.not_isCoatom_bot_alternatingGroup_fin_five`,
  `Subgroup.not_isMaximalNormal_cyclicThreeAltFinFive`,
  `isSimpleGroup_multiplicative_zmod_two`,
  `Subgroup.diagonal_multiplicative_zmod_two_normal_and_ne_factors`: concrete non-vacuity and
  sharpness witnesses in $A_5$ and $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})^2$.
-/

@[expose] public section

open scoped commutatorElement

section UnconditionalSimplicityCharacterizations

universe u v

/-- A group $G$ is simple if and only if $G$ is nontrivial and the normal closure of $\{g\}$ in $G$
is the whole group for every $g \in G$ with $g \ne 1$. -/
theorem isSimpleGroup_iff_normalClosure_singleton_eq_top {G : Type u} [Group G] :
    IsSimpleGroup G ↔
      Nontrivial G ∧ ∀ g : G, g ≠ 1 → Subgroup.normalClosure ({g} : Set G) = ⊤ := by
  refine ⟨fun hG ↦ ⟨hG.toNontrivial, fun g hg ↦ IsSimpleGroup.normalClosure_singleton_eq_top hg⟩,
    fun ⟨hnt, hgen⟩ ↦ ?_⟩
  refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := fun N hN ↦ ?_ }
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  have hex : ¬ ∀ g ∈ N, g = (1 : G) := mt N.eq_bot_iff_forall.mpr hne
  push Not at hex
  obtain ⟨g, hgN, hg1⟩ := hex
  exact top_le_iff.mp
    (hgen g hg1 ▸ Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hgN))

/-- Unconditional conjugacy-covering simplicity criterion: if $G$ is nontrivial and $S \subseteq G$
is a subset of normal generators whose conjugacy classes cover $G \setminus \{1\}$, then $G$ is
simple. -/
theorem isSimpleGroup_of_isConj_of_normalClosure_eq_top {G : Type u} [Group G] [Nontrivial G]
    {S : Set G} (hS : ∀ x ∈ S, Subgroup.normalClosure ({x} : Set G) = ⊤)
    (hcover : ∀ g : G, g ≠ 1 → ∃ x ∈ S, IsConj x g) : IsSimpleGroup G := by
  refine isSimpleGroup_iff_normalClosure_singleton_eq_top.mpr ⟨inferInstance, fun g hg ↦ ?_⟩
  obtain ⟨x, hxS, hxg⟩ := hcover g hg
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxg
  refine top_le_iff.mp
    (hS x hxS ▸ Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_))
  simpa [mul_assoc] using
    (Subgroup.normalClosure_normal (s := {c * x * c⁻¹})).conj_mem _
      (Subgroup.subset_normalClosure rfl) c⁻¹

/-- A group $G$ is simple if and only if $G$ is nontrivial and admits a subset $S \subseteq G$ of
normal generators such that every nontrivial element of $G$ is conjugate to an element of $S$. -/
theorem isSimpleGroup_iff_exists_isConj_normalClosure_eq_top {G : Type u} [Group G] :
    IsSimpleGroup G ↔
      Nontrivial G ∧ ∃ S : Set G,
        (∀ x ∈ S, Subgroup.normalClosure ({x} : Set G) = ⊤) ∧
          ∀ g : G, g ≠ 1 → ∃ x ∈ S, IsConj x g := by
  refine ⟨fun hG ↦ ?_, fun ⟨hnt, S, hS, hcover⟩ ↦ ?_⟩
  · obtain ⟨hnt, hgen⟩ := isSimpleGroup_iff_normalClosure_singleton_eq_top.mp hG
    exact ⟨hnt, {x : G | x ≠ 1}, fun x hx ↦ hgen x hx, fun g hg ↦ ⟨g, hg, IsConj.refl g⟩⟩
  · have : Nontrivial G := hnt
    exact isSimpleGroup_of_isConj_of_normalClosure_eq_top hS hcover

/-- Homomorphism rigidity of a simple group: every monoid homomorphism from a simple group $G$ into
any group $H$ (in an arbitrary universe) is either injective or trivial ($f = 1$). -/
theorem IsSimpleGroup.injective_or_eq_one {G : Type u} {H : Type v} [Group G] [Group H]
    [IsSimpleGroup G] (f : G →* H) : Function.Injective f ∨ f = 1 :=
  (Subgroup.Normal.eq_bot_or_eq_top f.ker).imp
    (MonoidHom.ker_eq_bot_iff f).mp MonoidHom.ker_eq_top_iff.mp

/-- Same-universe homomorphism characterization of simple groups: $G$ is simple if and only if $G$
is nontrivial and every group homomorphism out of $G$ into a group in the same universe is either
injective or trivial. -/
theorem isSimpleGroup_iff_forall_monoidHom_injective_or_eq_one {G : Type u} [Group G] :
    IsSimpleGroup G ↔
      Nontrivial G ∧ ∀ (H : Type u) [Group H] (f : G →* H), Function.Injective f ∨ f = 1 := by
  refine ⟨fun hG ↦ ⟨hG.toNontrivial, fun H _ f ↦ IsSimpleGroup.injective_or_eq_one f⟩,
    fun ⟨hnt, hhom⟩ ↦ ?_⟩
  refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := fun N hN ↦ ?_ }
  rcases hhom (G ⧸ N) (QuotientGroup.mk' N) with hinj | htriv
  · exact Or.inl (by rw [← QuotientGroup.ker_mk' N, (MonoidHom.ker_eq_bot_iff _).mpr hinj])
  · exact Or.inr (by rw [← QuotientGroup.ker_mk' N, MonoidHom.ker_eq_top_iff.mpr htriv])

/-- Unconditional four-way equivalence characterizing simple groups via normal closures of
nontrivial elements, conjugacy-covering normal-generator sets, and homomorphism rigidity. -/
theorem isSimpleGroup_tfae (G : Type u) [Group G] :
    List.TFAE
      [IsSimpleGroup G,
       Nontrivial G ∧ ∀ g : G, g ≠ 1 → Subgroup.normalClosure ({g} : Set G) = ⊤,
       Nontrivial G ∧ ∃ S : Set G,
         (∀ x ∈ S, Subgroup.normalClosure ({x} : Set G) = ⊤) ∧
           ∀ g : G, g ≠ 1 → ∃ x ∈ S, IsConj x g,
       Nontrivial G ∧ ∀ (H : Type u) [Group H] (f : G →* H),
         Function.Injective f ∨ f = 1] := by
  tfae_have 1 ↔ 2 := isSimpleGroup_iff_normalClosure_singleton_eq_top
  tfae_have 1 ↔ 3 := isSimpleGroup_iff_exists_isConj_normalClosure_eq_top
  tfae_have 1 ↔ 4 := isSimpleGroup_iff_forall_monoidHom_injective_or_eq_one
  tfae_finish

end UnconditionalSimplicityCharacterizations

section MaximalNormalSubgroups

variable {G : Type*} [Group G]

namespace Subgroup

/-- A subgroup $M \le G$ is a *maximal normal subgroup* of $G$ if $M$ is normal in $G$, proper
($M \ne \top$), and admits no normal subgroup of $G$ strictly between $M$ and $\top$. -/
def IsMaximalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ N : Subgroup G, N.Normal → M ≤ N → N = M ∨ N = ⊤

/-- Definitional unfolding of `Subgroup.IsMaximalNormal`. -/
theorem isMaximalNormal_def (M : Subgroup G) :
    M.IsMaximalNormal =
      (M.Normal ∧ M ≠ ⊤ ∧ ∀ N : Subgroup G, N.Normal → M ≤ N → N = M ∨ N = ⊤) :=
  rfl

/-- Logical characterization of `Subgroup.IsMaximalNormal`. -/
@[grind =]
theorem isMaximalNormal_iff (M : Subgroup G) :
    M.IsMaximalNormal ↔
      M.Normal ∧ M ≠ ⊤ ∧ ∀ N : Subgroup G, N.Normal → M ≤ N → N = M ∨ N = ⊤ :=
  Iff.rfl

/-- The whole group $\top$ is never a maximal normal subgroup. -/
@[simp]
theorem not_isMaximalNormal_top : ¬ (⊤ : Subgroup G).IsMaximalNormal :=
  fun h ↦ h.2.1 rfl

/-- A maximal normal subgroup of $G$ is normal in $G$. -/
theorem IsMaximalNormal.normal {M : Subgroup G} (hM : M.IsMaximalNormal) :
    M.Normal :=
  hM.1

/-- A maximal normal subgroup of $G$ is proper ($M \ne \top$). -/
theorem IsMaximalNormal.ne_top {M : Subgroup G} (hM : M.IsMaximalNormal) :
    M ≠ ⊤ :=
  hM.2.1

/-- A maximal normal subgroup $M$ satisfies $M < \top$. -/
theorem IsMaximalNormal.lt_top {M : Subgroup G} (hM : M.IsMaximalNormal) :
    M < ⊤ :=
  hM.ne_top.lt_top

/-- Any normal subgroup $N \trianglelefteq G$ containing a maximal normal subgroup $M$ equals $M$
or $\top$. -/
theorem IsMaximalNormal.eq_self_or_eq_top {M N : Subgroup G}
    (hM : M.IsMaximalNormal) (hN : N.Normal) (hMN : M ≤ N) :
    N = M ∨ N = ⊤ :=
  hM.2.2 N hN hMN

/-- Any normal subgroup $N \trianglelefteq G$ strictly containing a maximal normal subgroup $M$
equals $\top$. -/
theorem IsMaximalNormal.eq_top_of_lt {M N : Subgroup G}
    (hM : M.IsMaximalNormal) (hN : N.Normal) (hMN : M < N) :
    N = ⊤ :=
  (hM.eq_self_or_eq_top hN hMN.le).resolve_left hMN.ne'

/-- Along a surjective group homomorphism $\varphi : G \twoheadrightarrow Q$, preimage preserves
and reflects maximal normal subgroups unconditionally (including normality of $K$). -/
theorem isMaximalNormal_comap_iff_of_surjective {Q : Type*} [Group Q] {φ : G →* Q}
    {K : Subgroup Q} (hφ : Function.Surjective φ) :
    (K.comap φ).IsMaximalNormal ↔ K.IsMaximalNormal := by
  refine ⟨fun hcomap ↦ ?_, fun hK ↦ ?_⟩
  · have hKmap : (K.comap φ).map φ = K := map_comap_eq_self_of_surjective hφ K
    have hKnorm : K.Normal := hKmap ▸ hcomap.normal.map φ hφ
    refine ⟨hKnorm, fun htop ↦ hcomap.ne_top (by simp [htop]), fun L hL hKL ↦ ?_⟩
    rcases hcomap.eq_self_or_eq_top (hL.comap φ) (comap_mono hKL) with heq | htop
    · exact Or.inl (comap_injective hφ heq)
    · exact Or.inr (comap_injective hφ (htop.trans (comap_top φ).symm))
  · refine ⟨hK.normal.comap φ, ?_, fun N hN hKN ↦ ?_⟩
    · intro htop
      exact hK.ne_top (comap_injective hφ (htop.trans (comap_top φ).symm))
    · have hker : φ.ker ≤ N := fun x hx ↦
        hKN (show φ x ∈ K by rw [MonoidHom.mem_ker.mp hx]; exact K.one_mem)
      have hKL : K ≤ N.map φ := fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hφ y
        exact ⟨x, hKN hy, rfl⟩
      have hNcomap : (N.map φ).comap φ = N := by
        rw [comap_map_eq, sup_eq_left.mpr hker]
      rcases hK.eq_self_or_eq_top (hN.map φ hφ) hKL with heq | htop
      · exact Or.inl (hNcomap ▸ congrArg (comap φ) heq)
      · exact Or.inr (hNcomap ▸ by simp [htop])

/-- Along a surjective group homomorphism $\varphi : G \twoheadrightarrow Q$, direct image
preserves and reflects maximal normal subgroups containing $\ker(\varphi)$. -/
theorem isMaximalNormal_map_iff_of_surjective {Q : Type*} [Group Q] {φ : G →* Q}
    {N : Subgroup G} (hφ : Function.Surjective φ) (hker : φ.ker ≤ N) :
    (N.map φ).IsMaximalNormal ↔ N.IsMaximalNormal := by
  rw [← isMaximalNormal_comap_iff_of_surjective hφ, comap_map_eq, sup_eq_left.mpr hker]

/-- Preimage under a multiplicative equivalence preserves and reflects maximal normal subgroups. -/
@[simp]
theorem isMaximalNormal_comap_mulEquiv_iff {H : Type*} [Group H] (e : G ≃* H)
    {K : Subgroup H} :
    (K.comap (e : G →* H)).IsMaximalNormal ↔ K.IsMaximalNormal :=
  isMaximalNormal_comap_iff_of_surjective e.surjective

/-- Image under a multiplicative equivalence preserves and reflects maximal normal subgroups. -/
@[simp]
theorem isMaximalNormal_map_mulEquiv_iff {H : Type*} [Group H] (e : G ≃* H)
    {M : Subgroup G} :
    (M.map (e : G →* H)).IsMaximalNormal ↔ M.IsMaximalNormal :=
  isMaximalNormal_map_iff_of_surjective e.surjective
    ((MonoidHom.ker_eq_bot_iff (e : G →* H)).mpr e.injective ▸ bot_le)

end Subgroup

/-- For a normal subgroup $M \trianglelefteq G$, the quotient group $G / M$ is simple if and only
if $M$ is a maximal normal subgroup of $G$. -/
theorem QuotientGroup.isSimpleGroup_iff_isMaximalNormal {M : Subgroup G} [M.Normal] :
    IsSimpleGroup (G ⧸ M) ↔ M.IsMaximalNormal := by
  have hπ : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
  refine ⟨fun hQ ↦ ⟨inferInstance, QuotientGroup.nontrivial_iff.mp hQ.toNontrivial,
    fun N hN hMN ↦ ?_⟩, fun hM ↦ ?_⟩
  · have hNcomap : (N.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) = N := by
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hMN]
    rcases (hN.map (QuotientGroup.mk' M) hπ).eq_bot_or_eq_top with hbot | htop
    · refine Or.inl (hNcomap ▸ ?_)
      rw [hbot]
      exact QuotientGroup.ker_mk' M
    · refine Or.inr (hNcomap ▸ ?_)
      rw [htop, Subgroup.comap_top]
  · refine { toNontrivial := QuotientGroup.nontrivial_iff.mpr hM.ne_top
             eq_bot_or_eq_top_of_normal := fun L hL ↦ ?_ }
    have hLcomap := Subgroup.map_comap_eq_self_of_surjective hπ L
    rcases hM.eq_self_or_eq_top (hL.comap (QuotientGroup.mk' M))
      (QuotientGroup.le_comap_mk' M L) with heq | htop
    · exact Or.inl (by rw [← hLcomap, heq, QuotientGroup.map_mk'_self])
    · exact Or.inr (by rw [← hLcomap, htop, Subgroup.map_top_of_surjective _ hπ])

namespace Subgroup

/-- The trivial subgroup $\bot \le G$ is a maximal normal subgroup of $G$ if and only if $G$ is
simple. -/
@[simp, grind =]
theorem isMaximalNormal_bot_iff : (⊥ : Subgroup G).IsMaximalNormal ↔ IsSimpleGroup G := by
  rw [← QuotientGroup.isSimpleGroup_iff_isMaximalNormal,
    (QuotientGroup.quotientBot (G := G)).isSimpleGroup_congr]

/-- A normal subgroup $M \trianglelefteq G$ is a maximal normal subgroup of $G$ if and only if
$M \ne \top$ and $M \sqcup \langle\!\langle \{g\} \rangle\!\rangle_G = \top$ for every $g \notin
M$. -/
theorem isMaximalNormal_iff_sup_normalClosure_singleton {M : Subgroup G} [M.Normal] :
    M.IsMaximalNormal ↔
      M ≠ ⊤ ∧ ∀ g ∉ M, M ⊔ normalClosure ({g} : Set G) = ⊤ := by
  refine ⟨fun hM ↦ ⟨hM.ne_top, fun g hgM ↦ ?_⟩, fun ⟨hne, hsup⟩ ↦ ⟨inferInstance, hne, ?_⟩⟩
  · have hlt : M < M ⊔ normalClosure ({g} : Set G) := by
      refine lt_of_le_of_ne le_sup_left fun heq ↦ hgM ?_
      have hgN : g ∈ M ⊔ normalClosure ({g} : Set G) :=
         mem_sup_right (subset_normalClosure (Set.mem_singleton g))
      rwa [← heq] at hgN
    exact hM.eq_top_of_lt inferInstance hlt
  · intro N hN hMN
    refine or_iff_not_imp_left.mpr fun hNM ↦ ?_
    have hex : ¬ ∀ g ∈ N, g ∈ M := fun hle ↦ hNM (le_antisymm hle hMN)
    push Not at hex
    obtain ⟨g, hgN, hgM⟩ := hex
    have hle : M ⊔ normalClosure ({g} : Set G) ≤ N :=
      sup_le hMN (normalClosure_le_normal (Set.singleton_subset_iff.mpr hgN))
    exact top_le_iff.mp (hsup g hgM ▸ hle)

/-- Every normal maximal subgroup (coatom in `Subgroup G`) is a maximal normal subgroup. -/
theorem IsMaximalNormal.of_isCoatom {M : Subgroup G} [M.Normal] (hM : IsCoatom M) :
    M.IsMaximalNormal :=
  QuotientGroup.isSimpleGroup_iff_isMaximalNormal.mp (Group.isSimpleGroup_of_isCoatom hM)

/-- In a commutative group $G$, maximal normal subgroups coincide with maximal subgroups (coatoms
of `Subgroup G`). -/
theorem isMaximalNormal_iff_isCoatom {M : Subgroup G} [IsMulCommutative G] :
    M.IsMaximalNormal ↔ IsCoatom M := by
  refine ⟨fun hM ↦ ⟨hM.ne_top, fun N hMN ↦ hM.eq_top_of_lt (normal_of_isMulCommutative N) hMN⟩,
    fun hM ↦ ?_⟩
  have : M.Normal := normal_of_isMulCommutative M
  exact IsMaximalNormal.of_isCoatom hM

end Subgroup

end MaximalNormalSubgroups

section AbelianPerfectDichotomy

variable {G : Type*} [Group G]

namespace IsSimpleGroup

/-- Every commutative simple group is automatically finite. -/
theorem finite_of_isMulCommutative [IsSimpleGroup G] [IsMulCommutative G] : Finite G := by
  open scoped IsMulCommutative in
  exact IsSimpleGroup.finite

/-- Every commutative simple group is cyclic. -/
theorem isCyclic_of_isMulCommutative [IsSimpleGroup G] [IsMulCommutative G] : IsCyclic G := by
  open scoped IsMulCommutative in
  exact IsSimpleGroup.isCyclic

/-- Every commutative simple group has prime cardinality. -/
theorem prime_card_of_isMulCommutative [IsSimpleGroup G] [IsMulCommutative G] :
    (Nat.card G).Prime :=
  Group.is_simple_iff_prime_card.mp inferInstance

/-- In a non-commutative simple group $G$, the conjugation homomorphism $G \to \mathrm{Aut}(G)$ is
injective. -/
theorem conj_injective_of_not_isMulCommutative [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) :
    Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff,
    ← TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hnc]
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro x
  have hx : g * x * g⁻¹ = x := by
    change MulAut.conj g x = x
    rw [MonoidHom.mem_ker.mp hg, MulAut.one_apply]
  exact (mul_inv_eq_iff_eq_mul.mp hx).symm

variable (G) in
/-- Unconditional abelian-versus-perfect dichotomy for an arbitrary simple group $G$ (not assumed
finite): either $G$ is commutative, finite, cyclic, and of prime cardinality, or $G$ is
non-commutative, perfect, centerless, and embeds injectively into $\mathrm{Aut}(G)$ via
conjugation. -/
theorem commutative_or_perfect_center_eq_bot [IsSimpleGroup G] :
    (IsMulCommutative G ∧ Finite G ∧ IsCyclic G ∧ (Nat.card G).Prime) ∨
      (¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Subgroup.center G = ⊥ ∧
        Function.Injective (MulAut.conj : G →* MulAut G)) := by
  by_cases hcomm : IsMulCommutative G
  · exact Or.inl ⟨hcomm, finite_of_isMulCommutative, isCyclic_of_isMulCommutative,
      prime_card_of_isMulCommutative⟩
  · exact Or.inr ⟨hcomm, TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hcomm,
      TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hcomm,
      conj_injective_of_not_isMulCommutative hcomm⟩

end IsSimpleGroup

/-- Unconditional dichotomy for a maximal normal subgroup $M \trianglelefteq G$: either
$[G, G] \le M$ and $[G : M]$ is prime, or $M \sqcup [G, G] = \top$ and $G / M$ is a
non-commutative, perfect, centerless simple group. -/
theorem Subgroup.IsMaximalNormal.commutator_le_and_prime_index_or_sup_commutator_eq_top
    {M : Subgroup G} (hM : M.IsMaximalNormal) :
    have := hM.normal
    (_root_.commutator G ≤ M ∧ M.index.Prime) ∨
      (M ⊔ _root_.commutator G = ⊤ ∧ ¬ IsMulCommutative (G ⧸ M) ∧
        Group.IsPerfect (G ⧸ M) ∧ Subgroup.center (G ⧸ M) = ⊥ ∧ IsSimpleGroup (G ⧸ M)) := by
  have := hM.normal
  have hsimple : IsSimpleGroup (G ⧸ M) :=
    QuotientGroup.isSimpleGroup_iff_isMaximalNormal.mpr hM
  rcases IsSimpleGroup.commutative_or_perfect_center_eq_bot (G ⧸ M) with
    ⟨hcomm, _, _, hprime⟩ | ⟨hnc, hperf, hcen, _⟩
  · exact Or.inl ⟨Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm,
      M.index_eq_card.symm ▸ hprime⟩
  · refine Or.inr ⟨?_, hnc, hperf, hcen, hsimple⟩
    rw [← QuotientGroup.comap_map_mk' M (_root_.commutator G),
      map_commutator_of_surjective (QuotientGroup.mk'_surjective M),
      hperf.commutator_eq_top, Subgroup.comap_top]

end AbelianPerfectDichotomy

section DirectProductsOfSimpleGroups

namespace Subgroup

/-- Four-subgroup classification of normal subgroups of $G_1 \times G_2$ when $G_1, G_2$ are simple
and $G_1$ is non-commutative: every normal subgroup $N \trianglelefteq G_1 \times G_2$ equals one
of $\bot$, $\top \times \bot$, $\bot \times \top$, or $\top$. -/
theorem eq_factor_of_normal_prod_of_not_isMulCommutative_left
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [IsSimpleGroup G₁] [IsSimpleGroup G₂]
    (hnc : ¬ IsMulCommutative G₁) (N : Subgroup (G₁ × G₂)) [hN : N.Normal] :
    N = ⊥ ∨ N = (⊤ : Subgroup G₁).prod ⊥ ∨ N = (⊥ : Subgroup G₁).prod ⊤ ∨ N = ⊤ := by
  let N₁ : Subgroup G₁ := N.comap (MonoidHom.inl G₁ G₂)
  let N₂ : Subgroup G₂ := N.comap (MonoidHom.inr G₁ G₂)
  have hN₁ : N₁.Normal := hN.comap (MonoidHom.inl G₁ G₂)
  have hN₂ : N₂.Normal := hN.comap (MonoidHom.inr G₁ G₂)
  rcases hN₁.eq_bot_or_eq_top with h1bot | h1top <;>
    rcases hN₂.eq_bot_or_eq_top with h2bot | h2top
  · refine Or.inl (eq_bot_iff.mpr ?_)
    rintro ⟨x, y⟩ hxy
    have hx_cen : x ∈ center G₁ := by
      rw [mem_center_iff]
      intro g
      have hcomm_mem : ⁅(g, (1 : G₂)), (x, y)⁆ ∈ N := by
        rw [commutatorElement_def]
        exact N.mul_mem (hN.conj_mem (x, y) hxy (g, 1)) (N.inv_mem hxy)
      have hgx : ⁅g, x⁆ ∈ N₁ := by
        simpa [N₁, commutatorElement_def] using hcomm_mem
      rw [h1bot, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hgx
      exact hgx
    rw [TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hnc, mem_bot] at hx_cen
    subst hx_cen
    have hy : y ∈ N₂ := hxy
    rw [h2bot, mem_bot] at hy
    subst hy
    exact one_mem ⊥
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext ⟨x, y⟩
    rw [mem_prod, mem_bot, and_iff_left (mem_top y)]
    refine ⟨fun hxy ↦ ?_, fun hx ↦ ?_⟩
    · have hy_inv : ((1 : G₁), y⁻¹) ∈ N := by
        change y⁻¹ ∈ N₂
        rw [h2top]
        exact mem_top _
      have hx1 : (x, (1 : G₂)) ∈ N := by
        simpa using N.mul_mem hxy hy_inv
      have hxN₁ : x ∈ N₁ := hx1
      rwa [h1bot, mem_bot] at hxN₁
    · subst hx
      change y ∈ N₂
      rw [h2top]
      exact mem_top _
  · refine Or.inr (Or.inl ?_)
    ext ⟨x, y⟩
    rw [mem_prod, mem_bot, and_iff_right (mem_top x)]
    refine ⟨fun hxy ↦ ?_, fun hy ↦ ?_⟩
    · have hx_inv : (x⁻¹, (1 : G₂)) ∈ N := by
        change x⁻¹ ∈ N₁
        rw [h1top]
        exact mem_top _
      have hy1 : ((1 : G₁), y) ∈ N := by
        simpa using N.mul_mem hx_inv hxy
      have hyN₂ : y ∈ N₂ := hy1
      rwa [h2bot, mem_bot] at hyN₂
    · subst hy
      change x ∈ N₁
      rw [h1top]
      exact mem_top _
  · refine Or.inr (Or.inr (Or.inr ((eq_top_iff' N).mpr ?_)))
    rintro ⟨x, y⟩
    have hx1 : (x, (1 : G₂)) ∈ N := by
      change x ∈ N₁
      rw [h1top]
      exact mem_top _
    have hy1 : ((1 : G₁), y) ∈ N := by
      change y ∈ N₂
      rw [h2top]
      exact mem_top _
    simpa using N.mul_mem hx1 hy1

private lemma range_inl_eq_top_prod_bot (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (MonoidHom.inl G₁ G₂).range = (⊤ : Subgroup G₁).prod ⊥ := by
  ext ⟨x, y⟩
  simp [mem_prod, eq_comm]

private lemma range_inr_eq_bot_prod_top (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (MonoidHom.inr G₁ G₂).range = (⊥ : Subgroup G₁).prod ⊤ := by
  ext ⟨x, y⟩
  simp [mem_prod, eq_comm]

/-- Range-of-inclusions form of the four-subgroup classification of normal subgroups of
$G_1 \times G_2$ when $G_1, G_2$ are simple and $G_1$ is non-commutative. -/
theorem eq_range_inl_or_inr_of_normal_prod_of_not_isMulCommutative_left
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [IsSimpleGroup G₁] [IsSimpleGroup G₂]
    (hnc : ¬ IsMulCommutative G₁) (N : Subgroup (G₁ × G₂)) [N.Normal] :
    N = ⊥ ∨ N = (MonoidHom.inl G₁ G₂).range ∨ N = (MonoidHom.inr G₁ G₂).range ∨ N = ⊤ := by
  rw [range_inl_eq_top_prod_bot, range_inr_eq_bot_prod_top]
  exact eq_factor_of_normal_prod_of_not_isMulCommutative_left hnc N

/-- Symmetric four-subgroup classification of normal subgroups of $G_1 \times G_2$ when $G_1, G_2$
are simple and $G_2$ is non-commutative. -/
theorem eq_factor_of_normal_prod_of_not_isMulCommutative_right
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [IsSimpleGroup G₁] [IsSimpleGroup G₂]
    (hnc : ¬ IsMulCommutative G₂) (N : Subgroup (G₁ × G₂)) [hN : N.Normal] :
    N = ⊥ ∨ N = (⊤ : Subgroup G₁).prod ⊥ ∨ N = (⊥ : Subgroup G₁).prod ⊤ ∨ N = ⊤ := by
  let swap : G₂ × G₁ ≃* G₁ × G₂ := MulEquiv.prodComm
  let swapHom : G₂ × G₁ →* G₁ × G₂ := swap
  have hsurj : Function.Surjective swapHom := swap.surjective
  have hswapN : (N.comap swapHom).Normal := hN.comap swapHom
  rcases eq_factor_of_normal_prod_of_not_isMulCommutative_left hnc
    (N.comap swapHom) with hbot | hleft | hright | htop
  · refine Or.inl ?_
    rw [← map_comap_eq_self_of_surjective hsurj N, hbot, Subgroup.map_bot]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext ⟨x, y⟩
    have hmem := SetLike.ext_iff.mp hleft (y, x)
    simpa [swapHom, swap, mem_prod] using hmem
  · refine Or.inr (Or.inl ?_)
    ext ⟨x, y⟩
    have hmem := SetLike.ext_iff.mp hright (y, x)
    simpa [swapHom, swap, mem_prod] using hmem
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [← map_comap_eq_self_of_surjective hsurj N, htop, map_top_of_surjective swapHom hsurj]

/-- Range-of-inclusions form of the four-subgroup classification of normal subgroups of
$G_1 \times G_2$ when $G_1, G_2$ are simple and $G_2$ is non-commutative. -/
theorem eq_range_inl_or_inr_of_normal_prod_of_not_isMulCommutative_right
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [IsSimpleGroup G₁] [IsSimpleGroup G₂]
    (hnc : ¬ IsMulCommutative G₂) (N : Subgroup (G₁ × G₂)) [N.Normal] :
    N = ⊥ ∨ N = (MonoidHom.inl G₁ G₂).range ∨ N = (MonoidHom.inr G₁ G₂).range ∨ N = ⊤ := by
  rw [range_inl_eq_top_prod_bot, range_inr_eq_bot_prod_top]
  exact eq_factor_of_normal_prod_of_not_isMulCommutative_right hnc N

/-- Four-subgroup classification of normal subgroups of $G_1 \times G_2$ for simple groups
$G_1, G_2$ whenever at least one factor is non-commutative. -/
theorem eq_factor_of_normal_prod_of_not_isMulCommutative
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [IsSimpleGroup G₁] [IsSimpleGroup G₂]
    (hnc : ¬ IsMulCommutative G₁ ∨ ¬ IsMulCommutative G₂)
    (N : Subgroup (G₁ × G₂)) [N.Normal] :
    N = ⊥ ∨ N = (⊤ : Subgroup G₁).prod ⊥ ∨ N = (⊥ : Subgroup G₁).prod ⊤ ∨ N = ⊤ :=
  hnc.elim (fun h₁ ↦ eq_factor_of_normal_prod_of_not_isMulCommutative_left h₁ N)
    (fun h₂ ↦ eq_factor_of_normal_prod_of_not_isMulCommutative_right h₂ N)

/-- Range-of-inclusions form of the four-subgroup classification of normal subgroups of
$G_1 \times G_2$ for simple groups $G_1, G_2$ whenever at least one factor is non-commutative. -/
theorem eq_range_inl_or_inr_of_normal_prod_of_not_isMulCommutative
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [IsSimpleGroup G₁] [IsSimpleGroup G₂]
    (hnc : ¬ IsMulCommutative G₁ ∨ ¬ IsMulCommutative G₂)
    (N : Subgroup (G₁ × G₂)) [N.Normal] :
    N = ⊥ ∨ N = (MonoidHom.inl G₁ G₂).range ∨ N = (MonoidHom.inr G₁ G₂).range ∨ N = ⊤ := by
  rw [range_inl_eq_top_prod_bot, range_inr_eq_bot_prod_top]
  exact eq_factor_of_normal_prod_of_not_isMulCommutative hnc N

end Subgroup

end DirectProductsOfSimpleGroups

section ConcreteWitnesses

namespace Subgroup

/-- The diagonal subgroup $\Delta_G = \{(g, g) \mid g \in G\}$ of the direct square $G \times G$. -/
def diagonal (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {p | p.1 = p.2}
  mul_mem' ha hb := congrArg₂ (· * ·) ha hb
  one_mem' := rfl
  inv_mem' ha := congrArg Inv.inv ha

/-- Explicit unfolding of `Subgroup.diagonal`. -/
theorem diagonal_def (G : Type*) [Group G] :
    diagonal G =
      { carrier := {p | p.1 = p.2}
        mul_mem' := fun ha hb ↦ congrArg₂ (· * ·) ha hb
        one_mem' := rfl
        inv_mem' := fun ha ↦ congrArg Inv.inv ha } :=
  rfl

/-- A pair `p : G × G` belongs to `Subgroup.diagonal G` if and only if `p.1 = p.2`. -/
@[simp, grind =]
theorem mem_diagonal {G : Type*} [Group G] {p : G × G} :
    p ∈ diagonal G ↔ p.1 = p.2 :=
  Iff.rfl

/-- The range of `(MonoidHom.id G).prod (MonoidHom.id G)` is `Subgroup.diagonal G`. -/
@[simp]
theorem range_prod_id (G : Type*) [Group G] :
    ((MonoidHom.id G).prod (MonoidHom.id G)).range = diagonal G := by
  ext ⟨x, y⟩
  simp [eq_comm]

/-- The diagonal subgroup $\Delta_G \le G \times G$ is normal if and only if $G$ is commutative. -/
theorem normal_diagonal_iff {G : Type*} [Group G] :
    (diagonal G).Normal ↔ IsMulCommutative G := by
  refine ⟨fun hnorm ↦ IsMulCommutative.of_comm fun a b ↦ ?_,
    fun _ ↦ normal_of_isMulCommutative (diagonal G)⟩
  have hconj : (a, (1 : G)) * (b, b) * (a, (1 : G))⁻¹ ∈ diagonal G :=
    hnorm.conj_mem (b, b) rfl (a, 1)
  rw [mem_diagonal] at hconj
  simpa [mul_inv_eq_iff_eq_mul] using hconj

/-- For a commutative group $G$, the diagonal subgroup $\Delta_G \le G \times G$ is normal. -/
instance normal_diagonal {G : Type*} [Group G] [IsMulCommutative G] :
    (diagonal G).Normal :=
  normal_diagonal_iff.mpr inferInstance

/-- In the simple group $A_5$, the trivial subgroup $\bot$ is a maximal normal subgroup. -/
theorem isMaximalNormal_bot_alternatingGroup_fin_five :
    (⊥ : Subgroup (alternatingGroup (Fin 5))).IsMaximalNormal := by
  rw [isMaximalNormal_bot_iff]
  exact alternatingGroup.isSimpleGroup (by simp)

/-- The cyclic subgroup $\langle (0\,1\,2) \rangle \le A_5$ of order $3$. -/
def cyclicThreeAltFinFive : Subgroup (alternatingGroup (Fin 5)) :=
  zpowers ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- Explicit unfolding of `Subgroup.cyclicThreeAltFinFive`. -/
theorem cyclicThreeAltFinFive_def :
    cyclicThreeAltFinFive =
      zpowers ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ :=
  rfl

/-- `Subgroup.cyclicThreeAltFinFive` is a cyclic group. -/
scoped instance isCyclic_cyclicThreeAltFinFive : IsCyclic cyclicThreeAltFinFive := by
  rw [cyclicThreeAltFinFive_def]
  infer_instance

/-- The cyclic subgroup $\langle (0\,1\,2) \rangle \le A_5$ has cardinality $3$. -/
@[simp]
theorem card_cyclicThreeAltFinFive : Nat.card cyclicThreeAltFinFive = 3 := by
  let g : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  change Nat.card (zpowers g) = 3
  rw [Nat.card_zpowers]
  have hg3 : g ^ 3 = 1 := by
    apply Subtype.ext
    ext x
    fin_cases x <;> decide
  have hg1 : g ≠ 1 := by
    intro h
    have h0 : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) 0 = 0 :=
      Equiv.ext_iff.mp (congrArg Subtype.val h) 0
    revert h0
    decide
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hg3) with h1 | h3
  · exact (hg1 (orderOf_eq_one_iff.mp h1)).elim
  · exact h3

/-- The order-$3$ cyclic subgroup $\langle (0\,1\,2) \rangle \le A_5$ strictly contains $\bot$. -/
theorem bot_lt_cyclicThreeAltFinFive :
    (⊥ : Subgroup (alternatingGroup (Fin 5))) < cyclicThreeAltFinFive := by
  rw [cyclicThreeAltFinFive_def, bot_lt_iff_ne_bot, zpowers_ne_bot]
  intro h
  have h0 : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) 0 = 0 :=
    Equiv.ext_iff.mp (congrArg Subtype.val h) 0
  revert h0
  decide

/-- The order-$3$ cyclic subgroup $\langle (0\,1\,2) \rangle \le A_5$ is strictly contained in
$\top$. -/
theorem cyclicThreeAltFinFive_lt_top :
    cyclicThreeAltFinFive < (⊤ : Subgroup (alternatingGroup (Fin 5))) := by
  rw [lt_top_iff_ne_top]
  intro htop
  let τp : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hτmem : τp ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let τ : alternatingGroup (Fin 5) := ⟨τp, hτmem⟩
  have hτin : τ ∈ cyclicThreeAltFinFive := htop ▸ mem_top τ
  rw [cyclicThreeAltFinFive_def] at hτin
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hτin
  let g : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hg3 : g ^ (3 : ℤ) = 1 := by
    change g ^ (3 : ℕ) = 1
    apply Subtype.ext
    ext x
    fin_cases x <;> decide
  have hτ3 : τ ^ (3 : ℕ) = 1 := by
    calc
      τ ^ (3 : ℕ) = (g ^ k) ^ (3 : ℤ) := by rw [← hk]; rfl
      _ = (g ^ (3 : ℤ)) ^ k := by rw [← zpow_mul, mul_comm, zpow_mul]
      _ = 1 := by rw [hg3, one_zpow]
  have hval : (τp ^ (3 : ℕ)) (0 : Fin 5) = 0 :=
    Equiv.ext_iff.mp (congrArg Subtype.val hτ3) 0
  dsimp only [τp] at hval
  revert hval
  decide

/-- In $A_5$, the trivial subgroup $\bot$ is maximal normal yet *not* a maximal subgroup (coatom
in `Subgroup (alternatingGroup (Fin 5))`), showing that commutativity cannot be omitted in
`Subgroup.isMaximalNormal_iff_isCoatom`. -/
theorem not_isCoatom_bot_alternatingGroup_fin_five :
    ¬ IsCoatom (⊥ : Subgroup (alternatingGroup (Fin 5))) := by
  intro hcoatom
  exact cyclicThreeAltFinFive_lt_top.ne
    (hcoatom.2 cyclicThreeAltFinFive bot_lt_cyclicThreeAltFinFive)

/-- The nontrivial proper subgroup $\langle (0\,1\,2) \rangle \le A_5$ is not maximal normal,
providing a nontrivial proper negative witness for `Subgroup.IsMaximalNormal`. -/
theorem not_isMaximalNormal_cyclicThreeAltFinFive :
    ¬ cyclicThreeAltFinFive.IsMaximalNormal := by
  intro hmax
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases hmax.normal.eq_bot_or_eq_top with hbot | htop
  · exact bot_lt_cyclicThreeAltFinFive.ne' hbot
  · exact cyclicThreeAltFinFive_lt_top.ne htop

end Subgroup

/-- The multiplicative cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ of prime
order $2$ is simple. -/
theorem isSimpleGroup_multiplicative_zmod_two :
    IsSimpleGroup (Multiplicative (ZMod 2)) :=
  isSimpleGroup_of_prime_card (hp := ⟨Nat.prime_two⟩) (by simp)

/-- In $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, the diagonal subgroup $\Delta$ is normal yet
distinct from all four canonical factor subgroups $\bot$, $\top \times \bot$, $\bot \times \top$,
and $\top$, showing that non-commutativity in
`Subgroup.eq_factor_of_normal_prod_of_not_isMulCommutative_left` cannot be omitted. -/
theorem Subgroup.diagonal_multiplicative_zmod_two_normal_and_ne_factors :
    (Subgroup.diagonal (Multiplicative (ZMod 2))).Normal ∧
      Subgroup.diagonal (Multiplicative (ZMod 2)) ≠ ⊥ ∧
      Subgroup.diagonal (Multiplicative (ZMod 2)) ≠
        (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ ∧
      Subgroup.diagonal (Multiplicative (ZMod 2)) ≠
        (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤ ∧
      Subgroup.diagonal (Multiplicative (ZMod 2)) ≠ ⊤ := by
  let e : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have he : e ≠ 1 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    revert h1
    decide
  have hmem : (e, e) ∈ Subgroup.diagonal (Multiplicative (ZMod 2)) := rfl
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hbot
    rw [hbot, Subgroup.mem_bot, Prod.ext_iff] at hmem
    exact he hmem.1
  · intro h1
    rw [h1, Subgroup.mem_prod, Subgroup.mem_bot] at hmem
    exact he hmem.2
  · intro h2
    rw [h2, Subgroup.mem_prod, Subgroup.mem_bot] at hmem
    exact he hmem.1
  · intro htop
    have he1 : (e, (1 : Multiplicative (ZMod 2))) ∈
        Subgroup.diagonal (Multiplicative (ZMod 2)) := by
      rw [htop]
      exact Subgroup.mem_top _
    exact he (Subgroup.mem_diagonal.mp he1)

end ConcreteWitnesses
