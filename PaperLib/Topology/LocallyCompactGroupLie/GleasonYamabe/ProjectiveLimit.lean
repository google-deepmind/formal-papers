module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import TauCeti.Geometry.Manifold.Algebra.TypeTags

/-!
# Projective Limits of Normal Subgroup Towers and Lie Approximation Foundations

This module develops antitone towers of normal subgroups, their topological projective limits,
Cantor's compact-kernel neighborhood concentration theorem, the canonical projective-limit
topological group isomorphism $G \simeq_{t*} \varprojlim_{j \in J} G / N_j$, projective Lie
approximation towers (`Subgroup.IsLieApproximationTower`), the projective Lie approximation
predicate (`TopologicalGroup.AdmitsLieApproximation`), unconditional (under standard Lean axioms)
projective Lie
approximations for finite-dimensional smooth real Lie groups (including discrete groups, `Circle`,
and `Multiplicative (EuclideanSpace ℝ (Fin d))`), the indiscrete Hausdorffness counterexample, and
the discrete/Lie-quotient kernel lemmas for open normal subgroups.

## Main declarations

- `Subgroup.towerTransitionMap`, `Subgroup.ProjectiveLimit`,
  `Subgroup.continuousMulEquivProjectiveLimit`: transition homomorphisms, projective limit
  topological group $\varprojlim_{j \in J} G / N_j$, and canonical topological group isomorphism
  $G \simeq_{t*} \varprojlim_{j \in J} G / N_j$.
- `Subgroup.exists_subset_nhds_of_iInf_eq_bot`, `Subgroup.IsLieApproximationTower`,
  `Subgroup.isLieApproximationTower_of_iInf_eq_bot`: Cantor's compact-kernel neighborhood
  concentration theorem and projective Lie approximation towers.
- `TopologicalGroup.AdmitsLieApproximation`,
  `TopologicalGroup.t2Space_of_admitsLieApproximation`,
  `TopologicalGroup.admitsLieApproximation_of_isFiniteDimRealLieGroup`,
  `TopologicalGroup.admitsLieApproximation_circle`,
  `TopologicalGroup.admitsLieApproximation_of_discreteTopology`,
  `TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_euclideanSpace`,
  `TopologicalGroup.admitsLieApproximation_multiplicative_euclideanSpace`,
  `TopologicalGroup.not_admitsLieApproximation_zmod_two_top`,
  `TopologicalGroup.exists_nontrivial_not_admitsLieApproximation`,
  `TopologicalGroup.discreteTopology_quotient_openNormalSubgroup`,
  `TopologicalGroup.isLieQuotientKernel_openNormalSubgroup`: projective Lie approximation,
  unconditional Lie/discrete/Euclidean realizations, indiscrete Hausdorffness counterexample, and
  open normal subgroup Lie-quotient kernels.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

section NormalSubgroupTowersAndProjectiveLimits

namespace Subgroup

/-- Canonical transition homomorphism $\pi_{i, j} : G / N_j \to G / N_i$ for $i \le j$ along an
antitone tower $(N_j)_{j \in J}$ of normal subgroups of $G$. -/
def towerTransitionMap {G : Type*} [Group G] {J : Type*} [Preorder J] (N : J → Subgroup G)
    [∀ j, (N j).Normal] (hanti : Antitone N) {i j : J} (hij : i ≤ j) :
    (G ⧸ N j) →* (G ⧸ N i) :=
  QuotientGroup.map (N j) (N i) (MonoidHom.id G) ((Subgroup.comap_id (N i)).symm ▸ hanti hij)

/-- Definitional characterization of `Subgroup.towerTransitionMap`. -/
lemma towerTransitionMap_def {G : Type*} [Group G] {J : Type*} [Preorder J] (N : J → Subgroup G)
    [∀ j, (N j).Normal] (hanti : Antitone N) {i j : J} (hij : i ≤ j) :
    towerTransitionMap N hanti hij =
      QuotientGroup.map (N j) (N i) (MonoidHom.id G)
        ((Subgroup.comap_id (N i)).symm ▸ hanti hij) :=
  rfl

@[simp, grind =]
theorem towerTransitionMap_mk {G : Type*} [Group G] {J : Type*} [Preorder J] (N : J → Subgroup G)
    [∀ j, (N j).Normal] (hanti : Antitone N) {i j : J} (hij : i ≤ j) (g : G) :
    towerTransitionMap N hanti hij (QuotientGroup.mk g) = QuotientGroup.mk g :=
  rfl

@[simp]
theorem towerTransitionMap_refl {G : Type*} [Group G] {J : Type*} [Preorder J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N) (i : J) :
    towerTransitionMap N hanti (le_refl i) = MonoidHom.id (G ⧸ N i) := by
  ext; rfl

@[simp]
theorem towerTransitionMap_comp {G : Type*} [Group G] {J : Type*} [Preorder J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N) {i j k : J}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (towerTransitionMap N hanti hij).comp (towerTransitionMap N hanti hjk) =
      towerTransitionMap N hanti (hij.trans hjk) := by
  ext; rfl

/-- Continuity of `Subgroup.towerTransitionMap` with respect to quotient topologies on $G / N_j$
and $G / N_i$. -/
theorem continuous_towerTransitionMap {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    {i j : J} (hij : i ≤ j) :
    Continuous (towerTransitionMap N hanti hij) :=
  (QuotientGroup.isQuotientMap_mk (N j)).continuous_iff.mpr QuotientGroup.continuous_mk

/-- Concrete projective limit $\varprojlim_{j \in J} G / N_j \subseteq \prod_{j \in J} G / N_j$
of compatible coset threads along an antitone normal subgroup tower $(N_j)_{j \in J}$. -/
def ProjectiveLimit {G : Type*} [Group G] {J : Type*} [Preorder J] (N : J → Subgroup G)
    [∀ j, (N j).Normal] (hanti : Antitone N) : Type _ :=
  {x : ∀ j : J, G ⧸ N j // ∀ ⦃i j : J⦄ (hij : i ≤ j), towerTransitionMap N hanti hij (x j) = x i}

/-- Definitional characterization of `Subgroup.ProjectiveLimit`. -/
lemma ProjectiveLimit_def {G : Type*} [Group G] {J : Type*} [Preorder J] (N : J → Subgroup G)
    [∀ j, (N j).Normal] (hanti : Antitone N) :
    ProjectiveLimit N hanti =
      {x : ∀ j : J, G ⧸ N j //
        ∀ ⦃i j : J⦄ (hij : i ≤ j), towerTransitionMap N hanti hij (x j) = x i} :=
  rfl

/-- Coordinatewise extensionality for `Subgroup.ProjectiveLimit`. -/
@[ext]
theorem ProjectiveLimit.ext {G : Type*} [Group G] {J : Type*} [Preorder J] {N : J → Subgroup G}
    [∀ j, (N j).Normal] {hanti : Antitone N} {x y : ProjectiveLimit N hanti}
    (h : ∀ j : J, x.val j = y.val j) : x = y :=
  Subtype.ext (funext h)

/-- Componentwise group structure on `Subgroup.ProjectiveLimit`. -/
instance instGroupProjectiveLimit {G : Type*} [Group G] {J : Type*} [Preorder J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N) :
    Group (ProjectiveLimit N hanti) where
  mul x y := ⟨x.val * y.val, fun _ _ hij ↦ by
    change towerTransitionMap N hanti hij (x.val _ * y.val _) = x.val _ * y.val _
    rw [map_mul, x.property hij, y.property hij]⟩
  one := ⟨1, fun _ _ hij ↦ map_one (towerTransitionMap N hanti hij)⟩
  inv x := ⟨x.val⁻¹, fun _ _ hij ↦ by
    change towerTransitionMap N hanti hij (x.val _)⁻¹ = (x.val _)⁻¹
    rw [map_inv, x.property hij]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.val)

@[simp]
theorem ProjectiveLimit.coe_one {G : Type*} [Group G] {J : Type*} [Preorder J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N) :
    ((1 : ProjectiveLimit N hanti).val) = 1 := rfl

@[simp, grind =]
theorem ProjectiveLimit.coe_mul {G : Type*} [Group G] {J : Type*} [Preorder J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (x y : ProjectiveLimit N hanti) :
    ((x * y : ProjectiveLimit N hanti).val) = x.val * y.val := rfl

@[simp, grind =]
theorem ProjectiveLimit.coe_inv {G : Type*} [Group G] {J : Type*} [Preorder J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (x : ProjectiveLimit N hanti) :
    ((x⁻¹ : ProjectiveLimit N hanti).val) = x.val⁻¹ := rfl

/-- Subspace topology on `Subgroup.ProjectiveLimit` inherited from $\prod_{j \in J} G / N_j$. -/
instance instTopologicalSpaceProjectiveLimit {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N) :
    TopologicalSpace (ProjectiveLimit N hanti) :=
  instTopologicalSpaceSubtype

/-- Topological group structure on `Subgroup.ProjectiveLimit`. -/
instance instIsTopologicalGroupProjectiveLimit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {J : Type*} [Preorder J] (N : J → Subgroup G) [∀ j, (N j).Normal]
    (hanti : Antitone N) :
    IsTopologicalGroup (ProjectiveLimit N hanti) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk continuous_subtypeVal.inv _

/-- **Cantor compact-kernel concentration**: in any Hausdorff group $G$ with topology, if an
antitone family $(N_j)_{j \in J}$ of compact subgroups over a nonempty upward-directed preorder
has trivial intersection $\bigcap_{j \in J} N_j = \{1\}$, then every identity neighborhood
$U \in \mathcal{N}(1)$ contains some $N_j$. -/
theorem exists_subset_nhds_of_iInf_eq_bot {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] (N : J → Subgroup G)
    (hcomp : ∀ j : J, CompactSpace (N j)) (hanti : Antitone N) (hiInf : (⨅ j : J, N j) = ⊥)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ j : J, (N j : Set G) ⊆ U := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  by_contra! hnot
  let t : J → Set G := fun j ↦ (N j : Set G) ∩ Vᶜ
  have ht_dir : Directed (fun x1 x2 ↦ x1 ⊇ x2) t := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, Set.inter_subset_inter_left _ (hanti hik),
      Set.inter_subset_inter_left _ (hanti hjk)⟩
  have ht_ne : ∀ j : J, (t j).Nonempty := fun j ↦ by
    obtain ⟨x, hxN, hxU⟩ := Set.not_subset.mp (hnot j)
    exact ⟨x, hxN, fun hxV ↦ hxU (hVU hxV)⟩
  have ht_comp : ∀ j : J, IsCompact (t j) := fun j ↦
    (isCompact_iff_compactSpace.mpr (hcomp j)).inter_right hVo.isClosed_compl
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t ht_dir ht_ne ht_comp (fun j ↦ (ht_comp j).isClosed)
  have hx_iInf : x ∈ ⨅ j : J, N j := Subgroup.mem_iInf.mpr fun j ↦ (Set.mem_iInter.mp hx j).1
  obtain ⟨j₀⟩ := ‹Nonempty J›
  rw [hiInf, Subgroup.mem_bot] at hx_iInf
  exact (Set.mem_iInter.mp hx j₀).2 (hx_iInf ▸ h1V)

/-- Separating-quotients characterization when $\bigcap_{j \in J} N_j = \{1\}$: two elements
$g, h \in G$ are equal if and only if they have equal cosets in $G / N_j$ for all $j \in J$. -/
theorem eq_iff_forall_quotientMk_eq_of_iInf_eq_bot {G : Type*} [Group G] {J : Type*}
    (N : J → Subgroup G) (hiInf : (⨅ j : J, N j) = ⊥) (g h : G) :
    g = h ↔ ∀ j : J, (QuotientGroup.mk g : G ⧸ N j) = QuotientGroup.mk h := by
  refine ⟨by rintro rfl _; rfl, fun heq ↦ ?_⟩
  have hmem : g⁻¹ * h ∈ ⨅ j : J, N j :=
    Subgroup.mem_iInf.mpr fun j ↦ QuotientGroup.eq.mp (heq j)
  rwa [hiInf, Subgroup.mem_bot, inv_mul_eq_one] at hmem

/-- If a family of subgroups $(N_j)_{j \in J}$ has Hausdorff quotients $G / N_j$ and trivial
intersection $\bigcap_{j \in J} N_j = \{1\}$, then $G$ is Hausdorff. -/
theorem t2Space_of_iInf_eq_bot {G : Type*} [Group G] [TopologicalSpace G] {J : Type*}
    (N : J → Subgroup G) (ht2 : ∀ j : J, T2Space (G ⧸ N j)) (hiInf : (⨅ j : J, N j) = ⊥) :
    T2Space G := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have ⟨j, hj⟩ : ∃ j : J, (QuotientGroup.mk x : G ⧸ N j) ≠ QuotientGroup.mk y := by
    by_contra! hall
    exact hxy ((eq_iff_forall_quotientMk_eq_of_iInf_eq_bot N hiInf x y).mpr hall)
  have _ : T2Space (G ⧸ N j) := ht2 j
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hj
  exact ⟨QuotientGroup.mk ⁻¹' U, QuotientGroup.mk ⁻¹' V,
    hUo.preimage QuotientGroup.continuous_mk, hVo.preimage QuotientGroup.continuous_mk,
    hxU, hyV, hdisj.preimage _⟩

/-- **Projective-limit topological group isomorphism**: for an antitone tower $(N_j)_{j \in J}$ of
compact normal subgroups with Hausdorff quotients, trivial intersection $\bigcap_j N_j = \{1\}$,
and neighborhood concentration, $g \mapsto (g N_j)_{j \in J}$ is a topological group isomorphism
$G \simeq_{t*} \varprojlim_{j \in J} G / N_j$. -/
noncomputable def continuousMulEquivProjectiveLimit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hcomp : ∀ j : J, CompactSpace (N j)) [∀ j, T2Space (G ⧸ N j)]
    (hiInf : (⨅ j : J, N j) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) :
    G ≃ₜ* ProjectiveLimit N hanti := by
  have _ : T2Space G := t2Space_of_iInf_eq_bot N (fun _ ↦ inferInstance) hiInf
  let φ : G →* ProjectiveLimit N hanti :=
    { toFun := fun g ↦ ⟨fun j ↦ QuotientGroup.mk g, fun _ _ _ ↦ rfl⟩
      map_one' := Subtype.ext (funext fun _ ↦ rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h12 ↦
    (eq_iff_forall_quotientMk_eq_of_iInf_eq_bot N hiInf g₁ g₂).mpr fun j ↦
      congrFun (congrArg Subtype.val h12) j
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    let C : J → Set G := fun j ↦ (QuotientGroup.mk : G → G ⧸ N j) ⁻¹' {x j}
    have hC_dir : Directed (fun s₁ s₂ ↦ s₁ ⊇ s₂) C := fun i j ↦ by
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      refine ⟨k, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · change QuotientGroup.mk (s := N i) g = x i
        rw [← hx hik, ← towerTransitionMap_mk N hanti hik g,
          show QuotientGroup.mk (s := N k) g = x k from hg]
      · change QuotientGroup.mk (s := N j) g = x j
        rw [← hx hjk, ← towerTransitionMap_mk N hanti hjk g,
          show QuotientGroup.mk (s := N k) g = x k from hg]
    have hC_coset : ∀ j : J, ∃ g₀ : G, C j = g₀ • (N j : Set G) := fun j ↦ by
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (x j)
      refine ⟨g₀, Set.ext fun g ↦ ?_⟩
      simp only [C, mem_preimage, mem_singleton_iff, ← hg₀, QuotientGroup.eq, mem_leftCoset_iff]
      change g⁻¹ * g₀ ∈ N j ↔ g₀⁻¹ * g ∈ N j
      rw [← (N j).inv_mem_iff, mul_inv_rev, inv_inv]
    have hC_ne : ∀ j : J, (C j).Nonempty := fun j ↦ by
      obtain ⟨g₀, heq⟩ := hC_coset j
      exact heq ▸ ⟨g₀, 1, (N j).one_mem, mul_one g₀⟩
    have hC_comp : ∀ j : J, IsCompact (C j) := fun j ↦ by
      obtain ⟨g₀, heq⟩ := hC_coset j
      exact heq ▸ (isCompact_iff_compactSpace.mpr (hcomp j)).image (continuous_const_mul g₀)
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C hC_dir hC_ne hC_comp (fun j ↦ (hC_comp j).isClosed)
    exact ⟨g, Subtype.ext (funext fun j ↦ Set.mem_iInter.mp hg j)⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (continuous_pi fun _ ↦ QuotientGroup.continuous_mk) _
  have hφ_open : IsOpenMap φ := by
    intro U hUo
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨g, hgU, rfl⟩
    have h1_nhds : g⁻¹ • U ∈ 𝓝 (1 : G) := by
      have hpre : IsOpen ((fun x : G ↦ g * x) ⁻¹' U) := hUo.preimage (continuous_const_mul g)
      have heq : (fun x : G ↦ g * x) ⁻¹' U = g⁻¹ • U := by
        ext x; simp only [mem_preimage, mem_leftCoset_iff, inv_inv]
      exact heq ▸ hpre.mem_nhds (by simpa using hgU)
    have hmul_nhds : (fun p : G × G ↦ p.1 * p.2) ⁻¹' (g⁻¹ • U) ∈ 𝓝 ((1 : G), (1 : G)) :=
      continuous_mul.continuousAt.preimage_mem_nhds (by simpa using h1_nhds)
    rw [nhds_prod_eq, Filter.mem_prod_same_iff] at hmul_nhds
    obtain ⟨V₀, hV₀_nhds, hV₀_mul⟩ := hmul_nhds
    obtain ⟨V, hVV₀, hVo, h1V⟩ := mem_nhds_iff.mp hV₀_nhds
    obtain ⟨j, hjV⟩ := hnhds V (hVo.mem_nhds h1V)
    let Wj : Set (G ⧸ N j) := QuotientGroup.mk '' ((g • V) : Set G)
    have hWj_open : IsOpen Wj :=
      QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft g).isOpenMap _ hVo)
    let Ω : Set (ProjectiveLimit N hanti) := (fun z : ProjectiveLimit N hanti ↦ z.val j) ⁻¹' Wj
    have hΩ_open : IsOpen Ω :=
      hWj_open.preimage ((continuous_apply j).comp continuous_subtypeVal)
    refine Filter.mem_of_superset (hΩ_open.mem_nhds ⟨g, ⟨1, h1V, mul_one g⟩, rfl⟩) fun z hz ↦ ?_
    obtain ⟨h, rfl⟩ := hφ_surj z
    obtain ⟨_, ⟨v, hvV, rfl⟩, hmk_eq⟩ := hz
    have hnV : (g * v)⁻¹ * h ∈ V := hjV (QuotientGroup.eq.mp hmk_eq)
    have hprod_in : v * ((g * v)⁻¹ * h) ∈ g⁻¹ • U :=
      @hV₀_mul (v, (g * v)⁻¹ * h) ⟨hVV₀ hvV, hVV₀ hnV⟩
    have hsimp : v * ((g * v)⁻¹ * h) = g⁻¹ * h := by group
    rw [hsimp, mem_leftCoset_iff, inv_inv] at hprod_in
    exact ⟨h, mul_inv_cancel_left g h ▸ hprod_in, rfl⟩
  let eqv := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact
    { toEquiv := eqv
      map_mul' := φ.map_mul
      continuous_toFun := hφ_cont
      continuous_invFun := eqv.continuous_symm_iff.mpr hφ_open }

/-- Definitional forward function of `Subgroup.continuousMulEquivProjectiveLimit`. -/
lemma continuousMulEquivProjectiveLimit_def {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hcomp : ∀ j : J, CompactSpace (N j)) [∀ j, T2Space (G ⧸ N j)]
    (hiInf : (⨅ j : J, N j) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) (g : G) :
    (continuousMulEquivProjectiveLimit N hanti hcomp hiInf hnhds g).val =
      fun j ↦ QuotientGroup.mk (s := N j) g := rfl

@[simp, grind =]
theorem continuousMulEquivProjectiveLimit_apply_coe {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hcomp : ∀ j : J, CompactSpace (N j)) [∀ j, T2Space (G ⧸ N j)]
    (hiInf : (⨅ j : J, N j) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) (g : G) (j : J) :
    (continuousMulEquivProjectiveLimit N hanti hcomp hiInf hnhds g).val j =
      QuotientGroup.mk (s := N j) g := rfl

/-- A family $(N_j)_{j \in J}$ of subgroups over a nonempty upward-directed preorder $(J, \le)$ is
a **projective Lie approximation tower** (`Subgroup.IsLieApproximationTower`) if every $N_j$ is a
compact-kernel Lie quotient subgroup of $G$, $N$ is antitone, $\bigcap_{j \in J} N_j = \{1\}$, and
every identity neighborhood $U \in \mathcal{N}(1)$ contains some $N_j$. -/
@[nolint unusedArguments]
def IsLieApproximationTower {G : Type*} [Group G] [TopologicalSpace G] {J : Type*} [Preorder J]
    [IsDirected J (· ≤ ·)] [Nonempty J] (N : J → Subgroup G) : Prop :=
  (∀ j : J, (N j).IsLieQuotientKernel) ∧ Antitone N ∧ (⨅ j : J, N j) = ⊥ ∧
    ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U

/-- Definitional characterization of `Subgroup.IsLieApproximationTower`. -/
lemma isLieApproximationTower_def {G : Type*} [Group G] [TopologicalSpace G] {J : Type*}
    [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] (N : J → Subgroup G) :
    IsLieApproximationTower N =
      ((∀ j : J, (N j).IsLieQuotientKernel) ∧ Antitone N ∧ (⨅ j : J, N j) = ⊥ ∧
        ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) := rfl

@[simp, grind =]
theorem isLieApproximationTower_iff {G : Type*} [Group G] [TopologicalSpace G] {J : Type*}
    [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] (N : J → Subgroup G) :
    IsLieApproximationTower N ↔
      (∀ j : J, (N j).IsLieQuotientKernel) ∧ Antitone N ∧ (⨅ j : J, N j) = ⊥ ∧
        ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U := Iff.rfl

/-- Every level of an `IsLieApproximationTower` is a Lie quotient kernel. -/
theorem IsLieApproximationTower.isLieQuotientKernel {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] {N : J → Subgroup G}
    (hN : IsLieApproximationTower N) (j : J) : (N j).IsLieQuotientKernel := hN.1 j

/-- Antitonicity of an `IsLieApproximationTower`. -/
theorem IsLieApproximationTower.antitone {G : Type*} [Group G] [TopologicalSpace G] {J : Type*}
    [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] {N : J → Subgroup G}
    (hN : IsLieApproximationTower N) : Antitone N := hN.2.1

/-- Trivial intersection $\bigcap_{j \in J} N_j = \{1\}$ of an `IsLieApproximationTower`. -/
theorem IsLieApproximationTower.iInf_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] {N : J → Subgroup G}
    (hN : IsLieApproximationTower N) : (⨅ j : J, N j) = ⊥ := hN.2.2.1

/-- Neighborhood concentration of an `IsLieApproximationTower`. -/
theorem IsLieApproximationTower.exists_subset_nhds {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] {N : J → Subgroup G}
    (hN : IsLieApproximationTower N) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ j : J, (N j : Set G) ⊆ U := hN.2.2.2 U hU

/-- Simplified criterion for `Subgroup.IsLieApproximationTower`: neighborhood concentration follows
automatically from Cantor's intersection theorem because the Hausdorff Lie quotients and trivial
intersection make $G$ Hausdorff. -/
theorem isLieApproximationTower_of_iInf_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] (N : J → Subgroup G)
    (hker : ∀ j : J, (N j).IsLieQuotientKernel) (hanti : Antitone N)
    (hiInf : (⨅ j : J, N j) = ⊥) :
    IsLieApproximationTower N := by
  have _ : T2Space G := t2Space_of_iInf_eq_bot N
    (fun j ↦ by
      let _ := (hker j).normal
      exact (hker j).isFiniteDimRealLieGroup.t2Space) hiInf
  exact ⟨hker, hanti, hiInf, fun _ hU ↦
    exists_subset_nhds_of_iInf_eq_bot N (fun j ↦ (hker j).compactSpace) hanti hiInf hU⟩

end Subgroup

end NormalSubgroupTowersAndProjectiveLimits

section AdmitsLieApproximationFoundations

namespace TopologicalGroup

universe u

/-- A group $G$ equipped with a topology **admits projective Lie approximation**
(`TopologicalGroup.AdmitsLieApproximation`) if there exists a nonempty upward-directed preordered
index type $J$ in the same universe as $G$ and a projective Lie approximation tower
`N : J → Subgroup G`. -/
def AdmitsLieApproximation (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
    (N : J → Subgroup G), Subgroup.IsLieApproximationTower N

/-- Definitional characterization of `TopologicalGroup.AdmitsLieApproximation`. -/
lemma admitsLieApproximation_def (G : Type u) [Group G] [TopologicalSpace G] :
    AdmitsLieApproximation G =
      (∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
        (N : J → Subgroup G), Subgroup.IsLieApproximationTower N) := rfl

@[simp, grind =]
theorem admitsLieApproximation_iff (G : Type u) [Group G] [TopologicalSpace G] :
    AdmitsLieApproximation G ↔
      ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
        (N : J → Subgroup G), Subgroup.IsLieApproximationTower N := Iff.rfl

/-- Every group admitting projective Lie approximation is Hausdorff. -/
theorem t2Space_of_admitsLieApproximation {G : Type u} [Group G] [TopologicalSpace G]
    (h : AdmitsLieApproximation G) : T2Space G := by
  obtain ⟨J, _, _, _, N, hN⟩ := h
  exact Subgroup.t2Space_of_iInf_eq_bot N
    (fun j ↦ by
      let _ := (hN.isLieQuotientKernel j).normal
      exact (hN.isLieQuotientKernel j).isFiniteDimRealLieGroup.t2Space)
    hN.iInf_eq_bot

/-- Every Hausdorff finite-dimensional smooth real Lie group unconditionally admits projective Lie
approximation via the singleton index `PUnit.{u + 1}` and trivial kernel `⊥`. -/
theorem admitsLieApproximation_of_isFiniteDimRealLieGroup {G : Type u} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) :
    AdmitsLieApproximation G := by
  let _ : IsDirected PUnit.{u + 1} (· ≤ ·) := ⟨fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, ⟨PUnit.unit⟩, fun _ ↦ ⊥,
    fun _ ↦ Subgroup.isLieQuotientKernel_bot hG, fun _ _ _ ↦ le_rfl, iInf_const,
    fun U hU ↦ ⟨PUnit.unit, ?_⟩⟩
  rintro g (rfl : g = 1)
  exact mem_of_mem_nhds hU

/-- Positive `[Nontrivial]` witness: `Circle` unconditionally satisfies `AdmitsLieApproximation`. -/
theorem admitsLieApproximation_circle : AdmitsLieApproximation Circle :=
  admitsLieApproximation_of_isFiniteDimRealLieGroup isFiniteDimRealLieGroup_circle

/-- Every discrete group unconditionally admits projective Lie approximation as a $0$-dimensional
smooth real Lie group. -/
theorem admitsLieApproximation_of_discreteTopology (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : AdmitsLieApproximation G :=
  admitsLieApproximation_of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_of_discreteTopology G)

/-- Every finite-dimensional real Euclidean space $\mathbb{R}^d$ (written multiplicatively) is a
$d$-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_multiplicative_euclideanSpace (d : ℕ) :
    IsFiniteDimRealLieGroup (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  ⟨inferInstance, d, inferInstance,
    show LieGroup (𝓡 d) ∞ (Multiplicative (EuclideanSpace ℝ (Fin d))) from inferInstance⟩

/-- Every finite-dimensional real Euclidean space $\mathbb{R}^d$ (written multiplicatively)
unconditionally admits projective Lie approximation. -/
theorem admitsLieApproximation_multiplicative_euclideanSpace (d : ℕ) :
    AdmitsLieApproximation (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  admitsLieApproximation_of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_multiplicative_euclideanSpace d)

/-- Concrete negative witness: `Multiplicative (ZMod 2)` equipped with the indiscrete (`⊤`) group
topology does not admit projective Lie approximation. -/
theorem not_admitsLieApproximation_zmod_two_top :
    ¬ @AdmitsLieApproximation (Multiplicative (ZMod 2)) _
        (⊤ : TopologicalSpace (Multiplicative (ZMod 2))) := by
  let G := Multiplicative (ZMod 2)
  let topG : TopologicalSpace G := ⊤
  intro hadm
  have ht2 : @T2Space G topG := @t2Space_of_admitsLieApproximation G _ topG hadm
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation G topG ht2 x y hxy
  rcases (@isOpen_top_iff G U).mp hUo with rfl | rfl
  · exact Set.notMem_empty x hxU
  · rcases (@isOpen_top_iff G V).mp hVo with rfl | rfl
    · exact Set.notMem_empty y hyV
    · exact Set.disjoint_iff.mp hdisj ⟨hxU, hyV⟩

/-- Negative `[Nontrivial]` witness: there exists a nontrivial compact topological group failing
`AdmitsLieApproximation` (realized by indiscrete `Multiplicative (ZMod 2)`). -/
theorem exists_nontrivial_not_admitsLieApproximation :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : Nontrivial G),
      ¬ AdmitsLieApproximation G := by
  let G := Multiplicative (ZMod 2)
  let topG : TopologicalSpace G := ⊤
  have hgrp : @IsTopologicalGroup G topG _ :=
    { continuous_mul := @continuous_top (G × G) G _ _
      continuous_inv := @continuous_top G G _ _ }
  have hcomp : @CompactSpace G topG := @CompactSpace.mk G topG <| by
    rw [@isCompact_iff_finite_subcover G topG]
    intro ι U hU hcov
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (1 : G)))
    have huniv : U i = Set.univ := by
      rcases (@isOpen_top_iff G (U i)).mp (hU i) with hemp | huniv
      · exact (Set.notMem_empty _ (hemp ▸ hi)).elim
      · exact huniv
    exact ⟨{i}, by simp [huniv]⟩
  exact ⟨G, inferInstance, topG, hgrp, hcomp, inferInstance,
    not_admitsLieApproximation_zmod_two_top⟩

/-- For any open normal subgroup $N \le G$ of a topological group $G$, the quotient $G / N$ carries
the discrete topology. -/
theorem discreteTopology_quotient_openNormalSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : OpenNormalSubgroup G) :
    DiscreteTopology (G ⧸ N.toSubgroup) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hsat : QuotientGroup.mk ⁻¹' ({(QuotientGroup.mk g : G ⧸ N.toSubgroup)} : Set _) =
      g • (N : Set G) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, QuotientGroup.eq, mem_leftCoset_iff]
    change x⁻¹ * g ∈ N.toSubgroup ↔ g⁻¹ * x ∈ N.toSubgroup
    rw [← N.toSubgroup.inv_mem_iff, mul_inv_rev, inv_inv]
  have hopen : IsOpen (QuotientGroup.mk ⁻¹'
      ({(QuotientGroup.mk g : G ⧸ N.toSubgroup)} : Set _)) :=
    hsat ▸ (Homeomorph.mulLeft g).isOpenMap _ N.isOpen
  exact (QuotientGroup.isQuotientMap_mk N.toSubgroup).isOpen_preimage.mp hopen

/-- On any compact topological group $G$, every open normal subgroup $N$ is a compact-kernel Lie
quotient subgroup (`Subgroup.IsLieQuotientKernel`). -/
theorem isLieQuotientKernel_openNormalSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (N : OpenNormalSubgroup G) :
    N.toSubgroup.IsLieQuotientKernel := by
  rw [Subgroup.isLieQuotientKernel_iff]
  have _ : DiscreteTopology (G ⧸ N.toSubgroup) := discreteTopology_quotient_openNormalSubgroup N
  exact ⟨isCompact_iff_compactSpace.mp N.isClosed.isCompact, N.isNormal',
    isFiniteDimRealLieGroup_of_discreteTopology (G ⧸ N.toSubgroup)⟩

end TopologicalGroup

end AdmitsLieApproximationFoundations
