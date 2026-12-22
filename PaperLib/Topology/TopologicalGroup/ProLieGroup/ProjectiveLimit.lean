/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalGroup.ProLieGroup.Basic

import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Projective Limit Representation and Universal Lift for Pro-Lie Groups

This module develops the Raïkov-complete projective-limit representation and universal mapping
property for pro-Lie groups, without assuming compact quotient kernels:

1. **Raïkov-complete projective-limit isomorphism**
   (`PaperLib.Subgroup.continuousMulEquivProjectiveLimitOfIsRaikovComplete`):
   for any Raïkov-complete topological group `G` and any antitone directed family
   `N : J → Subgroup G` of closed normal subgroups with trivial intersection and neighborhood
   concentration, the canonical map $g \mapsto (g N_j)_{j \in J}$ is a topological group
   isomorphism $G \simeqₜ* \varprojlim_{j \in J} G / N_j$.
2. **Projective-limit coordinates and universal cone lifts
   (`PaperLib.Subgroup.ProjectiveLimit.proj`, `PaperLib.Subgroup.ProjectiveLimit.lift`,
   `PaperLib.Subgroup.ProjectiveLimit.lift_unique`)**: continuous coordinate homomorphisms and
   unique universal lifts into `Subgroup.ProjectiveLimit N hanti`, together with
   `PaperLib.Subgroup.ProjectiveLimit.isProLieGroup` showing that any projective limit along
   quotients by finite-dimensional Lie kernels is a pro-Lie group.
3. **Canonical projective-limit representation of abelian pro-Lie groups**: using the closed
   Lie-kernel filter basis $\{N \le H \mid N.\mathrm{IsClosedLieKernel}\}$, we establish
   `PaperLib.TopologicalGroup.IsProLieGroup.continuousMulEquivProjectiveLimit` and the
   quotient-wise universal lift theorem
   `PaperLib.TopologicalGroup.IsProLieGroup.liftOfQuotients` for commutative pro-Lie groups.

## Main definitions

- `PaperLib.Subgroup.continuousMulEquivProjectiveLimitOfIsRaikovComplete`: canonical topological
  group isomorphism $G \simeqₜ* \varprojlim_{j \in J} G / N_j$ for a Raïkov-complete group `G`.
- `PaperLib.Subgroup.ProjectiveLimit.proj`: continuous coordinate projection
  $\varprojlim_{j \in J} G / N_j \to G / N_j$.
- `PaperLib.Subgroup.ProjectiveLimit.lift`: universal cone lift
  $P \to \varprojlim_{j \in J} G / N_j$.
- `PaperLib.TopologicalGroup.closedLieKernelTower`: order-dual tower of all closed Lie quotient
  kernels of a topological group.
- `PaperLib.TopologicalGroup.IsProLieGroup.continuousMulEquivProjectiveLimit`: canonical
  projective-limit isomorphism $H \simeqₜ* \varprojlim_{N \in \mathcal{N}(H)} H / N$ for a
  commutative pro-Lie group `H`.

## Main results

- `PaperLib.Subgroup.continuousMulEquivProjectiveLimitOfIsRaikovComplete_def`,
  `PaperLib.Subgroup.continuousMulEquivProjectiveLimitOfIsRaikovComplete_apply_coe`
- `PaperLib.Subgroup.ProjectiveLimit.proj_def`,
  `PaperLib.Subgroup.ProjectiveLimit.proj_apply`,
  `PaperLib.Subgroup.ProjectiveLimit.lift_def`,
  `PaperLib.Subgroup.ProjectiveLimit.lift_apply_coe`,
  `PaperLib.Subgroup.ProjectiveLimit.proj_lift`,
  `PaperLib.Subgroup.ProjectiveLimit.lift_unique`
- `PaperLib.Subgroup.ProjectiveLimit.isClosed_range_val`,
  `PaperLib.Subgroup.ProjectiveLimit.isProLieGroup`
- `PaperLib.TopologicalGroup.closedLieKernelTower_apply`,
  `PaperLib.TopologicalGroup.antitone_closedLieKernelTower`,
  `PaperLib.TopologicalGroup.instNormalClosedLieKernelTower`,
  `PaperLib.TopologicalGroup.IsProLieGroup.continuousMulEquivProjectiveLimit_apply_coe`,
  `PaperLib.TopologicalGroup.IsProLieGroup.liftOfQuotients`

## References

- K. H. Hofmann and S. A. Morris, *The Lie Theory of Connected Pro-Lie Groups*, European
  Mathematical Society, 2007, doi:10.4171/032, ISBN 978-3-03719-032-6.
- K. H. Hofmann and S. A. Morris, *Projective Limits of Finite-Dimensional Lie Groups*, Proc.
  London Math. Soc. (3) **87** (2003), 647–676, doi:10.1112/s0024611503014254.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966.
* Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo, *A short note on coproducts of abelian
  pro-Lie groups*, arXiv:2304.11544 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology Uniformity

namespace PaperLib

section RaikovProjectiveLimit

namespace Subgroup

/-- **Raïkov-complete projective-limit isomorphism**: for a Raïkov-complete topological group `G`
and an antitone directed family $(N_j)_{j \in J}$ of closed normal subgroups with trivial
intersection $\bigcap_j N_j = \{1\}$ and neighborhood concentration,
$g \mapsto (g N_j)_{j \in J}$ is a topological group isomorphism
$G \simeq_{t*} \varprojlim_{j \in J} G / N_j$. Unlike
`Subgroup.continuousMulEquivProjectiveLimit`, the subgroups $N_j$ need not be compact. -/
noncomputable def continuousMulEquivProjectiveLimitOfIsRaikovComplete {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [_root_.TopologicalGroup.IsRaikovComplete G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → _root_.Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hclosed : ∀ j : J, IsClosed (N j : Set G))
    (hiInf : (⨅ j : J, N j) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) :
    G ≃ₜ* _root_.Subgroup.ProjectiveLimit N hanti := by
  let φ : G →* _root_.Subgroup.ProjectiveLimit N hanti :=
    { toFun := fun g ↦ ⟨fun j ↦ QuotientGroup.mk g, fun _ _ _ ↦ rfl⟩
      map_one' := _root_.Subgroup.ProjectiveLimit.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ _root_.Subgroup.ProjectiveLimit.ext fun _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h12 ↦
    (_root_.Subgroup.eq_iff_forall_quotientMk_eq_of_iInf_eq_bot N hiInf g₁ g₂).mpr fun j ↦
      congrFun (congrArg Subtype.val h12) j
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    let C : J → Set G := fun j ↦ (QuotientGroup.mk : G → G ⧸ N j) ⁻¹' {x j}
    have hC_anti : ∀ ⦃i j : J⦄, i ≤ j → C j ⊆ C i := fun i j hij g hg ↦ by
      change QuotientGroup.mk (s := N i) g = x i
      rw [← hx hij, ← _root_.Subgroup.towerTransitionMap_mk N hanti hij g,
        show QuotientGroup.mk (s := N j) g = x j from hg]
    have hC_ne : ∀ j : J, (C j).Nonempty := fun j ↦
      let ⟨g, hg⟩ := QuotientGroup.mk_surjective (x j)
      ⟨g, hg⟩
    have hC_closed : ∀ j : J, IsClosed (C j) := fun j ↦ by
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (x j)
      have hC_eq : C j = (fun g : G ↦ g₀⁻¹ * g) ⁻¹' (N j : Set G) := by
        ext g
        change (QuotientGroup.mk g : G ⧸ N j) = x j ↔ g₀⁻¹ * g ∈ N j
        rw [← hg₀, eq_comm, QuotientGroup.eq]
      exact hC_eq ▸ (hclosed j).preimage (continuous_const_mul g₀⁻¹)
    let ℱ : Filter G := ⨅ j : J, 𝓟 (C j)
    have hℱ_dir : Directed (· ≥ ·) (fun j ↦ 𝓟 (C j)) := fun i j ↦ by
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      exact ⟨k, principal_mono.mpr (hC_anti hik), principal_mono.mpr (hC_anti hjk)⟩
    have hℱ_ne : ℱ.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
      have hemp : (∅ : Set G) ∈ ℱ := hbot ▸ Filter.mem_bot
      obtain ⟨j, hj⟩ := (Filter.mem_iInf_of_directed hℱ_dir ∅).mp hemp
      obtain ⟨g, hg⟩ := hC_ne j
      exact Set.notMem_empty g (hj hg)
    let uG : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
    have hℱ_cauchy : @Cauchy G uG ℱ := by
      refine ⟨hℱ_ne, fun s hs ↦ ?_⟩
      rcases (IsTopologicalGroup.mem_uniformity_twoSided_iff (G := G)).mp hs with
        ⟨U, hU, hUs⟩
      obtain ⟨j, hjU⟩ := hnhds U hU
      refine Filter.mem_prod_iff.mpr
        ⟨C j, Filter.mem_iInf_of_mem j (Filter.mem_principal_self _),
         C j, Filter.mem_iInf_of_mem j (Filter.mem_principal_self _), ?_⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha' : (QuotientGroup.mk a : G ⧸ N j) = x j := ha
      have hb' : (QuotientGroup.mk b : G ⧸ N j) = x j := hb
      have hab : a⁻¹ * b ∈ N j := QuotientGroup.eq.mp (ha'.trans hb'.symm)
      have hba : b * a⁻¹ ∈ N j := by
        have hconj : b * (a⁻¹ * b) * b⁻¹ ∈ N j :=
          (inferInstance : (N j).Normal).conj_mem _ hab b
        have heq : b * (a⁻¹ * b) * b⁻¹ = b * a⁻¹ := by group
        exact heq ▸ hconj
      exact hUs ⟨hjU hab, hjU hba⟩
    obtain ⟨g, hg⟩ := @CompleteSpace.complete G uG
      _root_.TopologicalGroup.IsRaikovComplete.completeSpace_twoSided _ hℱ_cauchy
    have hle : ℱ ≤ 𝓝 g :=
      (IsTopologicalGroup.twoSidedUniformSpace_toTopologicalSpace_eq G) ▸ hg
    have hg_all : ∀ j : J, g ∈ C j := fun j ↦ by
      have hcl : g ∈ _root_.closure (C j) := mem_closure_iff_nhds.mpr fun V hV ↦
        hℱ_ne.nonempty_of_mem
          (Filter.inter_mem (hle hV) (Filter.mem_iInf_of_mem j (Filter.mem_principal_self _)))
      exact (hC_closed j).closure_eq ▸ hcl
    exact ⟨g, _root_.Subgroup.ProjectiveLimit.ext hg_all⟩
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
    let Ω : Set (_root_.Subgroup.ProjectiveLimit N hanti) :=
      (fun z : _root_.Subgroup.ProjectiveLimit N hanti ↦ z.val j) ⁻¹' Wj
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

/-- Definitional forward function of
`PaperLib.Subgroup.continuousMulEquivProjectiveLimitOfIsRaikovComplete`. -/
lemma continuousMulEquivProjectiveLimitOfIsRaikovComplete_def {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [_root_.TopologicalGroup.IsRaikovComplete G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → _root_.Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hclosed : ∀ j : J, IsClosed (N j : Set G))
    (hiInf : (⨅ j : J, N j) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) (g : G) :
    (continuousMulEquivProjectiveLimitOfIsRaikovComplete N hanti hclosed hiInf hnhds g).val =
      fun j ↦ QuotientGroup.mk (s := N j) g := by
  rfl

@[simp, grind =]
theorem continuousMulEquivProjectiveLimitOfIsRaikovComplete_apply_coe {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [_root_.TopologicalGroup.IsRaikovComplete G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → _root_.Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hclosed : ∀ j : J, IsClosed (N j : Set G))
    (hiInf : (⨅ j : J, N j) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ j : J, (N j : Set G) ⊆ U) (g : G) (j : J) :
    (continuousMulEquivProjectiveLimitOfIsRaikovComplete N hanti hclosed hiInf hnhds g).val j =
      QuotientGroup.mk (s := N j) g := by
  rfl

namespace ProjectiveLimit

section UniversalProperty

variable {G : Type*} [Group G] [TopologicalSpace G] {J : Type*} [Preorder J]
  (N : J → _root_.Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)

/-- Canonical continuous coordinate projection $\varprojlim_{j \in J} G / N_j \to G / N_j$. -/
def proj (j : J) : _root_.Subgroup.ProjectiveLimit N hanti →ₜ* (G ⧸ N j) where
  toFun x := x.val j
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply j).comp continuous_subtypeVal

/-- Definitional characterization of `PaperLib.Subgroup.ProjectiveLimit.proj`. -/
lemma proj_def (j : J) (x : _root_.Subgroup.ProjectiveLimit N hanti) :
    proj N hanti j x = x.val j := by
  rfl

@[simp, grind =]
theorem proj_apply (j : J) (x : _root_.Subgroup.ProjectiveLimit N hanti) :
    proj N hanti j x = x.val j := by
  rfl

/-- Universal cone lift $P \to \varprojlim_{j \in J} G / N_j$ induced by a compatible family of
continuous homomorphisms $\omega_j : P \to G / N_j$. -/
def lift {P : Type*} [Group P] [TopologicalSpace P] (ω : ∀ j : J, P →ₜ* (G ⧸ N j))
    (hcompat : ∀ ⦃i j : J⦄ (hij : i ≤ j) (x : P),
      _root_.Subgroup.towerTransitionMap N hanti hij (ω j x) = ω i x) :
    P →ₜ* _root_.Subgroup.ProjectiveLimit N hanti where
  toFun x := ⟨fun j ↦ ω j x, fun _ _ hij ↦ hcompat hij x⟩
  map_one' := _root_.Subgroup.ProjectiveLimit.ext fun j ↦ map_one (ω j)
  map_mul' x y := _root_.Subgroup.ProjectiveLimit.ext fun j ↦ map_mul (ω j) x y
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun j ↦ (ω j).continuous_toFun) _

/-- Definitional coordinate characterization of `PaperLib.Subgroup.ProjectiveLimit.lift`. -/
lemma lift_def {P : Type*} [Group P] [TopologicalSpace P] (ω : ∀ j : J, P →ₜ* (G ⧸ N j))
    (hcompat : ∀ ⦃i j : J⦄ (hij : i ≤ j) (x : P),
      _root_.Subgroup.towerTransitionMap N hanti hij (ω j x) = ω i x) (x : P) :
    (lift N hanti ω hcompat x).val = fun j ↦ ω j x := by
  rfl

@[simp, grind =]
theorem lift_apply_coe {P : Type*} [Group P] [TopologicalSpace P] (ω : ∀ j : J, P →ₜ* (G ⧸ N j))
    (hcompat : ∀ ⦃i j : J⦄ (hij : i ≤ j) (x : P),
      _root_.Subgroup.towerTransitionMap N hanti hij (ω j x) = ω i x) (x : P) (j : J) :
    (lift N hanti ω hcompat x).val j = ω j x := by
  rfl

@[simp, grind =]
theorem proj_lift {P : Type*} [Group P] [TopologicalSpace P] (ω : ∀ j : J, P →ₜ* (G ⧸ N j))
    (hcompat : ∀ ⦃i j : J⦄ (hij : i ≤ j) (x : P),
      _root_.Subgroup.towerTransitionMap N hanti hij (ω j x) = ω i x) (j : J) :
    (proj N hanti j).comp (lift N hanti ω hcompat) = ω j := by
  exact ContinuousMonoidHom.ext fun _ ↦ rfl

/-- Uniqueness of the universal cone lift into `Subgroup.ProjectiveLimit`. -/
theorem lift_unique {P : Type*} [Group P] [TopologicalSpace P] {ω : ∀ j : J, P →ₜ* (G ⧸ N j)}
    (hcompat : ∀ ⦃i j : J⦄ (hij : i ≤ j) (x : P),
      _root_.Subgroup.towerTransitionMap N hanti hij (ω j x) = ω i x)
    {f : P →ₜ* _root_.Subgroup.ProjectiveLimit N hanti}
    (hf : ∀ j : J, (proj N hanti j).comp f = ω j) :
    f = lift N hanti ω hcompat := by
  exact ContinuousMonoidHom.ext fun x ↦ _root_.Subgroup.ProjectiveLimit.ext fun j ↦
    congrFun (congrArg DFunLike.coe (hf j)) x

end UniversalProperty

/-- `Subgroup.ProjectiveLimit N hanti` embeds as a closed subset (and closed subgroup) of
$\prod_{j \in J} G / N_j$ whenever each quotient $G / N_j$ is Hausdorff. -/
theorem isClosed_range_val {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} [Preorder J] (N : J → _root_.Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    [∀ j, T2Space (G ⧸ N j)] :
    IsClosed
      (Set.range (Subtype.val : _root_.Subgroup.ProjectiveLimit N hanti → ∀ j : J, G ⧸ N j)) := by
  have heq :
      Set.range (Subtype.val : _root_.Subgroup.ProjectiveLimit N hanti → ∀ j : J, G ⧸ N j) =
        ⋂ (i : J) (j : J) (hij : i ≤ j),
          {x : ∀ k : J, G ⧸ N k | _root_.Subgroup.towerTransitionMap N hanti hij (x j) = x i} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun hij ↦
    isClosed_eq ((_root_.Subgroup.continuous_towerTransitionMap N hanti hij).comp
      (continuous_apply j)) (continuous_apply i)

private lemma exists_finset_le {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (s : Finset J) : ∃ m : J, ∀ j ∈ s, j ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (‹Nonempty J›).elim fun m ↦ ⟨m, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    obtain ⟨m, ham, hm₀m⟩ := directed_of (· ≤ ·) a m₀
    exact ⟨m, fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact ham
      · exact (hm₀ j hjs).trans hm₀m⟩

/-- Every projective limit `Subgroup.ProjectiveLimit N hanti` whose factors $G / N_j$ are Hausdorff
finite-dimensional smooth real Lie groups is a pro-Lie group
(`PaperLib.TopologicalGroup.IsProLieGroup`). -/
theorem isProLieGroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (N : J → _root_.Subgroup G) [∀ j, (N j).Normal] (hanti : Antitone N)
    (hLie : ∀ j : J, _root_.TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ N j)) :
    PaperLib.TopologicalGroup.IsProLieGroup (_root_.Subgroup.ProjectiveLimit N hanti) := by
  classical
  have _ : ∀ j, T2Space (G ⧸ N j) := fun j ↦ (hLie j).t2Space
  have hpi : PaperLib.TopologicalGroup.IsProLieGroup (∀ j, G ⧸ N j) :=
    PaperLib.TopologicalGroup.IsProLieGroup.pi (fun j ↦ G ⧸ N j) fun j ↦
      PaperLib.TopologicalGroup.IsProLieGroup.of_isFiniteDimRealLieGroup (hLie j)
  have _ : _root_.TopologicalGroup.IsRaikovComplete (∀ j, G ⧸ N j) := hpi.isRaikovComplete
  let valFun : _root_.Subgroup.ProjectiveLimit N hanti → ∀ j : J, G ⧸ N j := fun x ↦ x.val
  have hind : Topology.IsInducing valFun := ⟨rfl⟩
  let S : _root_.Subgroup (∀ j : J, G ⧸ N j) :=
    { carrier := Set.range valFun
      one_mem' := ⟨(1 : _root_.Subgroup.ProjectiveLimit N hanti), rfl⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨(a * b : _root_.Subgroup.ProjectiveLimit N hanti), rfl⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨(a⁻¹ : _root_.Subgroup.ProjectiveLimit N hanti), rfl⟩ }
  have hS_closed : IsClosed (S : Set (∀ j : J, G ⧸ N j)) := isClosed_range_val N hanti
  have hS_rc : _root_.TopologicalGroup.IsRaikovComplete S :=
    PaperLib.Subgroup.isRaikovComplete_of_isClosed hS_closed
  let eS : _root_.Subgroup.ProjectiveLimit N hanti ≃ₜ* S :=
    { toFun := fun x ↦ ⟨x.val, ⟨x, rfl⟩⟩
      invFun := fun y ↦ ⟨y.val, fun _ _ hij ↦ by
        obtain ⟨x, hx⟩ := y.property
        simpa [valFun, ← hx] using x.property hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      continuous_toFun := hind.continuous.subtype_mk _
      continuous_invFun := hind.continuous_iff.mpr continuous_subtypeVal }
  have hrc : _root_.TopologicalGroup.IsRaikovComplete (_root_.Subgroup.ProjectiveLimit N hanti) :=
    (ContinuousMulEquiv.isRaikovComplete_iff eS).mpr hS_rc
  let p := fun j : J ↦ proj N hanti j
  have hp_surj : ∀ j : J, Function.Surjective (p j) := fun j y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨fun k ↦ QuotientGroup.mk g, fun _ _ _ ↦ rfl⟩, rfl⟩
  have hp_open : ∀ m : J, IsOpenMap (p m) := fun m V hV ↦ by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hxV, rfl⟩
    rw [hind.isOpen_iff] at hV
    obtain ⟨U, hU_open, rfl⟩ := hV
    obtain ⟨s, W, hW, hsW⟩ := isOpen_pi_iff.mp hU_open x.val hxV
    obtain ⟨n, hn⟩ := exists_finset_le (insert m s)
    have hmn : m ≤ n := hn m (Finset.mem_insert_self m s)
    let On : Set (G ⧸ N n) :=
      ⋂ j ∈ s, {z | ∃ h : j ≤ n, _root_.Subgroup.towerTransitionMap N hanti h z ∈ W j}
    have hOn_open : IsOpen On := by
      refine isOpen_biInter_finset fun j hj ↦ ?_
      have hjn : j ≤ n := hn j (Finset.mem_insert_of_mem hj)
      have heq :
          {z : G ⧸ N n | ∃ h : j ≤ n, _root_.Subgroup.towerTransitionMap N hanti h z ∈ W j} =
            _root_.Subgroup.towerTransitionMap N hanti hjn ⁻¹' W j := by
        ext z
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hjn, hz⟩⟩
      rw [heq]
      exact (hW j hj).1.preimage (_root_.Subgroup.continuous_towerTransitionMap N hanti hjn)
    let Ω : Set (G ⧸ N m) := _root_.Subgroup.towerTransitionMap N hanti hmn '' On
    have hΩ_open : IsOpen Ω := by
      have heq : Ω = (QuotientGroup.mk : G → G ⧸ N m) ''
          ((QuotientGroup.mk : G → G ⧸ N n) ⁻¹' On) := by
        ext y
        simp only [Ω, mem_image, mem_preimage]
        constructor
        · rintro ⟨z, hzOn, rfl⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
          exact ⟨g, hzOn, rfl⟩
        · rintro ⟨g, hgOn, rfl⟩
          exact ⟨QuotientGroup.mk g, hgOn, rfl⟩
      rw [heq]
      exact QuotientGroup.isOpenMap_coe _ (hOn_open.preimage QuotientGroup.continuous_mk)
    have hpmx : p m x ∈ Ω := by
      refine ⟨x.val n, ?_, x.property hmn⟩
      refine mem_iInter₂.mpr fun j hj ↦ ⟨hn j (Finset.mem_insert_of_mem hj), ?_⟩
      rw [x.property (hn j (Finset.mem_insert_of_mem hj))]
      exact (hW j hj).2
    refine Filter.mem_of_superset (hΩ_open.mem_nhds hpmx) ?_
    rintro y ⟨z, hzOn, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨⟨fun k ↦ QuotientGroup.mk g, fun _ _ _ ↦ rfl⟩, hsW fun j hj ↦ ?_, rfl⟩
    obtain ⟨_, hjW⟩ := mem_iInter₂.mp hzOn j hj
    exact hjW
  have hp_ker : ∀ m : J, PaperLib.Subgroup.IsClosedLieKernel (p m).toMonoidHom.ker := fun m ↦ by
    let K := (p m).toMonoidHom.ker
    have hclosed : IsClosed (K : Set (_root_.Subgroup.ProjectiveLimit N hanti)) := by
      have heq : (K : Set (_root_.Subgroup.ProjectiveLimit N hanti)) = (p m) ⁻¹' {1} := by
        ext x; simp [K]
      exact heq ▸ isClosed_singleton.preimage (p m).continuous_toFun
    have hnorm : K.Normal := (p m).toMonoidHom.normal_ker
    let eqv : (_root_.Subgroup.ProjectiveLimit N hanti ⧸ K) ≃ₜ* (G ⧸ N m) :=
      ContinuousMulEquiv.quotientKerEquivOfSurjective (p m).toMonoidHom
        ((hp_open m).isStrictMap (p m).continuous_toFun) (hp_surj m)
    exact (PaperLib.Subgroup.isClosedLieKernel_iff _).mpr
      ⟨hclosed, hnorm, (hLie m).of_continuousMulEquiv eqv⟩
  let 𝒩 : Set (_root_.Subgroup (_root_.Subgroup.ProjectiveLimit N hanti)) :=
    Set.range fun m : J ↦ (p m).toMonoidHom.ker
  have ht2 : T2Space (_root_.Subgroup.ProjectiveLimit N hanti) := ⟨fun x y hxy ↦ by
    have hne : valFun x ≠ valFun y :=
      fun h ↦ hxy (_root_.Subgroup.ProjectiveLimit.ext (congrFun h))
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
    exact ⟨valFun ⁻¹' U, valFun ⁻¹' V, hUo.preimage hind.continuous,
      hVo.preimage hind.continuous, hxU, hyV, hUV.preimage valFun⟩⟩
  refine (PaperLib.TopologicalGroup.isProLieGroup_iff _).mpr
    ⟨(PaperLib.TopologicalGroup.isProtoLieGroup_iff _).mpr
      ⟨inferInstance, ht2, 𝒩, (‹Nonempty J›).elim fun m ↦ ⟨_, ⟨m, rfl⟩⟩, ?_, ?_, ?_⟩,
    inferInstance, hrc⟩
  · rintro _ ⟨m, rfl⟩; exact hp_ker m
  · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
    obtain ⟨m, hm₁, hm₂⟩ := directed_of (· ≤ ·) m₁ m₂
    refine ⟨(p m).toMonoidHom.ker, ⟨m, rfl⟩, le_inf ?_ ?_⟩
    · intro x hx
      change x.val m₁ = 1
      rw [← x.property hm₁, show x.val m = 1 from hx, map_one]
    · intro x hx
      change x.val m₂ = 1
      rw [← x.property hm₂, show x.val m = 1 from hx, map_one]
  · intro U hU
    rw [hind.nhds_eq_comap, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨s, W, hW, hsW⟩ := hV
    obtain ⟨m, hm⟩ := exists_finset_le s
    refine ⟨(p m).toMonoidHom.ker, ⟨m, rfl⟩, fun x hx ↦ hVU (hsW fun j hj ↦ ?_)⟩
    have hx1 : x.val m = 1 := hx
    have hxj : x.val j = 1 := by rw [← x.property (hm j hj), hx1, map_one]
    change x.val j ∈ W j
    rw [hxj]
    exact mem_of_mem_nhds (hW j)

end ProjectiveLimit

end Subgroup

end RaikovProjectiveLimit

section AbelianProLieProjectiveLimit

namespace TopologicalGroup

/-- The canonical order-dual family mapping each closed Lie quotient kernel `N` (ordered by
reverse inclusion) to its underlying subgroup of `H`. -/
def closedLieKernelTower (H : Type*) [Group H] [TopologicalSpace H] :
    {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ → _root_.Subgroup H :=
  fun N ↦ (OrderDual.ofDual N).val

@[simp, grind =]
theorem closedLieKernelTower_apply {H : Type*} [Group H] [TopologicalSpace H]
    (N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ) :
    closedLieKernelTower H N = (OrderDual.ofDual N).val := by
  rfl

/-- `PaperLib.TopologicalGroup.closedLieKernelTower H` is antitone under reverse inclusion. -/
theorem antitone_closedLieKernelTower (H : Type*) [Group H] [TopologicalSpace H] :
    Antitone (closedLieKernelTower H) := by
  exact fun _ _ h ↦ h

/-- Every member of `PaperLib.TopologicalGroup.closedLieKernelTower H` is a normal subgroup. -/
instance instNormalClosedLieKernelTower {H : Type*} [Group H] [TopologicalSpace H]
    (N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ) :
    (closedLieKernelTower H N).Normal := by
  exact (OrderDual.ofDual N).property.normal

/-- **Canonical projective-limit isomorphism for commutative pro-Lie groups**: any commutative
pro-Lie group $H$ is topologically and algebraically isomorphic to
$\varprojlim_{N \in \mathcal{N}(H)} H / N$, where $\mathcal{N}(H)$ is the downward-directed
filter basis of all closed Lie quotient kernels of $H$. -/
noncomputable def IsProLieGroup.continuousMulEquivProjectiveLimit {H : Type*} [Group H]
    [TopologicalSpace H] [IsMulCommutative H] (hH : IsProLieGroup H) :
    H ≃ₜ* _root_.Subgroup.ProjectiveLimit (closedLieKernelTower H)
      (antitone_closedLieKernelTower H) := by
  have _ : IsTopologicalGroup H := hH.isTopologicalGroup
  have _ : _root_.TopologicalGroup.IsRaikovComplete H := hH.isRaikovComplete
  have _ : Nonempty {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ :=
    ⟨OrderDual.toDual ⟨⊤, PaperLib.Subgroup.isClosedLieKernel_top H⟩⟩
  have _ : IsDirected {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ
      (· ≤ ·) := ⟨fun a b ↦
    ⟨OrderDual.toDual
      ⟨closedLieKernelTower H a ⊓ closedLieKernelTower H b,
       PaperLib.Subgroup.IsClosedLieKernel.inf_of_isMulCommutative hH.isProtoLieGroup
         (OrderDual.ofDual a).property (OrderDual.ofDual b).property⟩,
      show closedLieKernelTower H a ⊓ closedLieKernelTower H b ≤ closedLieKernelTower H a from
        inf_le_left,
      show closedLieKernelTower H a ⊓ closedLieKernelTower H b ≤ closedLieKernelTower H b from
        inf_le_right⟩⟩
  have hclosed :
      ∀ N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ,
        IsClosed (closedLieKernelTower H N : Set H) :=
    fun N ↦ (OrderDual.ofDual N).property.isClosed
  have hiInf :
      (⨅ N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ,
        closedLieKernelTower H N) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : x ∈ ⨅ N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}, N.val :=
      _root_.Subgroup.mem_iInf.mpr fun N ↦ _root_.Subgroup.mem_iInf.mp hx (OrderDual.toDual N)
    rwa [hH.isProtoLieGroup.iInf_isClosedLieKernel_eq_bot] at hx'
  have hnhds :
      ∀ U ∈ 𝓝 (1 : H),
        ∃ N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ,
          (closedLieKernelTower H N : Set H) ⊆ U := fun U hU ↦ by
    obtain ⟨N, hN, hNU⟩ := hH.isProtoLieGroup.exists_isClosedLieKernel_subset_nhds hU
    exact ⟨OrderDual.toDual ⟨N, hN⟩, hNU⟩
  exact PaperLib.Subgroup.continuousMulEquivProjectiveLimitOfIsRaikovComplete
    (closedLieKernelTower H) (antitone_closedLieKernelTower H) hclosed hiInf hnhds

@[simp, grind =]
theorem IsProLieGroup.continuousMulEquivProjectiveLimit_apply_coe {H : Type*} [Group H]
    [TopologicalSpace H] [IsMulCommutative H] (hH : IsProLieGroup H) (x : H)
    (N : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ) :
    (hH.continuousMulEquivProjectiveLimit x).val N =
      QuotientGroup.mk (s := closedLieKernelTower H N) x := by
  rfl

/-- **Universal property of quotient representations for commutative pro-Lie groups**: given any
topological group $P$, any commutative pro-Lie group $H$, and any compatible family of continuous
homomorphisms $\omega_N : P \to H / N$ indexed by the closed Lie quotient kernels
$N \in \mathcal{N}(H)$, there exists a unique continuous homomorphism $f : P \to H$ lifting every
$\omega_N$. -/
theorem IsProLieGroup.liftOfQuotients {P H : Type*} [Group P] [TopologicalSpace P]
    [Group H] [TopologicalSpace H] [IsMulCommutative H] (hH : IsProLieGroup H)
    (ω : ∀ (N : _root_.Subgroup H) [N.Normal],
      PaperLib.Subgroup.IsClosedLieKernel N → P →ₜ* (H ⧸ N))
    (hcompat : ∀ ⦃M N : _root_.Subgroup H⦄ [M.Normal] [N.Normal]
      (hM : PaperLib.Subgroup.IsClosedLieKernel M) (hN : PaperLib.Subgroup.IsClosedLieKernel N)
      (hMN : M ≤ N) (x : P),
      QuotientGroup.map M N (MonoidHom.id H) ((_root_.Subgroup.comap_id N).symm ▸ hMN)
        (ω M hM x) = ω N hN x) :
    ∃! f : P →ₜ* H, ∀ (N : _root_.Subgroup H) [N.Normal]
      (hN : PaperLib.Subgroup.IsClosedLieKernel N) (x : P),
      QuotientGroup.mk (s := N) (f x) = ω N hN x := by
  have _ : IsTopologicalGroup H := hH.isTopologicalGroup
  let ω' :
      ∀ j : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ,
        P →ₜ* (H ⧸ closedLieKernelTower H j) := fun j ↦
    @ω (closedLieKernelTower H j) (OrderDual.ofDual j).property.normal
      (OrderDual.ofDual j).property
  have hcompat' :
      ∀ ⦃i j : {N : _root_.Subgroup H // PaperLib.Subgroup.IsClosedLieKernel N}ᵒᵈ⦄ (hij : i ≤ j)
        (x : P),
        _root_.Subgroup.towerTransitionMap (closedLieKernelTower H)
          (antitone_closedLieKernelTower H) hij (ω' j x) = ω' i x :=
    fun i j hij x ↦ hcompat (OrderDual.ofDual j).property (OrderDual.ofDual i).property hij x
  let e :
      H ≃ₜ* _root_.Subgroup.ProjectiveLimit (closedLieKernelTower H)
        (antitone_closedLieKernelTower H) :=
    hH.continuousMulEquivProjectiveLimit
  let g :
      P →ₜ* _root_.Subgroup.ProjectiveLimit (closedLieKernelTower H)
        (antitone_closedLieKernelTower H) :=
    PaperLib.Subgroup.ProjectiveLimit.lift (closedLieKernelTower H)
      (antitone_closedLieKernelTower H) ω' hcompat'
  let f : P →ₜ* H :=
    e.symm.toContinuousMonoidHom.comp g
  refine ⟨f, fun N _ hN x ↦ ?_, fun f' hf' ↦ ?_⟩
  · have hq : QuotientGroup.mk (s := N) (f x) =
        (e (f x)).val (OrderDual.toDual ⟨N, hN⟩) := rfl
    have hefx : e (f x) = g x := e.apply_symm_apply (g x)
    rw [hq, hefx]
    rfl
  · refine ContinuousMonoidHom.ext fun x ↦
      e.injective (_root_.Subgroup.ProjectiveLimit.ext fun j ↦ ?_)
    have hj : (e (f' x)).val j = QuotientGroup.mk (s := closedLieKernelTower H j) (f' x) := rfl
    have hj' := hf' (closedLieKernelTower H j) (OrderDual.ofDual j).property x
    have hf_eq : (e (f x)).val j = ω' j x := by
      have hefx : e (f x) = g x := e.apply_symm_apply (g x)
      rw [hefx]; rfl
    exact hj.trans (hj'.trans hf_eq.symm)

end TopologicalGroup

end AbelianProLieProjectiveLimit

end PaperLib
