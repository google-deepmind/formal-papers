module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Homeomorph.Homogeneous
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.ZMod

import PaperLib.Topology.Metrizable.TychonoffCube
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# The Čech–Pospíšil Theorem and Cardinality of Compact Topological Groups

This module establishes the **Čech–Pospíšil theorem** (1938) on the cardinality of compact
Hausdorff spaces of large local character ($2^\kappa \le \#K$ whenever $\kappa \ge \aleph_0$ and
$\kappa \le \chi(x, K)$ for all $x \in K$), together with homeomorphism and topological-homogeneity
invariance of character, compact Hausdorff character–pseudocharacter equality
$\chi(x, K) \le \max(\aleph_0, \psi(x, K))$, **Comfort's weight and cardinality theorems** for
compact topological groups ($w(G) \le \max(\aleph_0, \chi(1, G))$, and for infinite compact
Hausdorff groups $\aleph_0 \le \chi(1, G) = \chi(G) = w(G)$, $\#G = 2^{w(G)}$,
$\aleph_0 < \mathrm{cf}(\mathrm{ord}(\#G))$, and $\#G \neq \aleph_\omega$, in both multiplicative
and `@[to_additive]` additive forms), and domain-authentic positive and sharpness witnesses on
`Circle`, $\mathbb{N} \to \mathrm{ZMod}\,2$,
$\bigoplus_{\alpha < \mathrm{ord}(\aleph_\omega)} \mathrm{ZMod}\,2$, and `OnePoint ℕ`.

## Main declarations

- `Homeomorph.pointCharacter_eq`, `Homeomorph.spaceCharacter_eq`,
  `TopologicalSpace.pointCharacter_eq_of_isTopologicallyHomogeneous`,
  `TopologicalSpace.spaceCharacter_eq_pointCharacter_of_isTopologicallyHomogeneous`,
  `TopologicalSpace.aleph0_le_pointCharacter_of_t1_not_isOpen_singleton`,
  `TopologicalSpace.not_isOpen_singleton_of_compact_homogeneous_infinite`,
  `TopologicalSpace.aleph0_le_pointCharacter_of_compact_homogeneous_infinite`: homeomorphism
  invariance, homogeneity constancy, and non-isolated lower bounds for local character.
- `TopologicalSpace.pointCharacter_le_max_aleph0_of_biInter_eq_singleton`,
  `TopologicalSpace.pointCharacter_le_max_aleph0_pointPseudocharacter`,
  `TopologicalSpace.pointCharacter_eq_pointPseudocharacter_of_not_isOpen_singleton`: compact
  Hausdorff character–pseudocharacter bounds and equality at non-isolated points.
- `TopologicalSpace.cech_pospisil_cardinalMk_ge`,
  `TopologicalSpace.continuum_le_cardinalMk_of_compact_not_isOpen_singleton`,
  `TopologicalSpace.two_power_spaceCharacter_le_cardinalMk_of_compact_homogeneous`: the
  Čech–Pospíšil theorem and its crowded and homogeneous specializations.
- `TopologicalSpace.topologicalWeight_le_max_aleph0_pointCharacter_one_of_compact_group`,
  `TopologicalSpace.topologicalWeight_eq_pointCharacter_one_of_compact_group`,
  `TopologicalSpace.topologicalWeight_eq_spaceCharacter_of_compact_group`,
  `TopologicalSpace.aleph0_le_topologicalWeight_of_compact_group`,
  `TopologicalSpace.cardinalMk_eq_two_power_topologicalWeight_of_compact_group`,
  `TopologicalSpace.exists_cardinalMk_eq_two_power_of_compact_group`,
  `TopologicalSpace.aleph0_lt_cof_cardinalMk_of_compact_group`,
  `TopologicalSpace.cardinalMk_ne_aleph_omega_of_compact_group`,
  `TopologicalSpace.not_bijective_compact_group_of_cardinalMk_eq_aleph_omega` (plus `@[to_additive]`
  counterparts): Comfort's weight, character, exponential cardinality, cofinality, and
  $\aleph_\omega$-exclusion theorems for compact topological groups.
- `TopologicalSpace.topologicalWeight_circle`, `TopologicalSpace.cardinalMk_circle`,
  `TopologicalSpace.topologicalWeight_fun_nat_zmod_two`,
  `TopologicalSpace.cardinalMk_fun_nat_zmod_two`,
  `TopologicalSpace.cardinalMk_finsupp_aleph_omega_zmod_two`,
  `TopologicalSpace.not_exists_compact_t2_addGroup_finsupp_aleph_omega_zmod_two`,
  `TopologicalSpace.spaceCharacter_onePoint_nat_eq_aleph0`,
  `TopologicalSpace.cardinalMk_onePoint_nat_lt_continuum`: `Circle`, Cantor-group,
  $\aleph_\omega$-group, and `OnePoint ℕ` sharpness witnesses.

## References

* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace TopologicalSpace

section CharacterHomogeneityAndNonIsolated

open Cardinal Set Topology

universe u

private lemma pointCharacter_map_le {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : pointCharacter (e x) ≤ pointCharacter x := by
  obtain ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩ := exists_eq_pointCharacter x
  rw [← hcard]
  refine (pointCharacter_le_of_isBase (ℬ := (fun B ↦ e '' B) '' ℬ) ?_ ?_).trans
    Cardinal.mk_image_le
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨e.isOpen_image.mpr (hsub hB).1, Set.mem_image_of_mem e (hsub hB).2⟩
  · rintro V ⟨hVo, hxV⟩
    obtain ⟨B, hBℬ, hBV⟩ := hbase (e ⁻¹' V) ⟨hVo.preimage e.continuous, hxV⟩
    exact ⟨e '' B, ⟨B, hBℬ, rfl⟩, Set.image_subset_iff.mpr hBV⟩

/-- Homeomorphisms preserve local character: $\chi(e(x), Y) = \chi(x, X)$. -/
theorem _root_.Homeomorph.pointCharacter_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) : pointCharacter (e x) = pointCharacter x :=
  le_antisymm (pointCharacter_map_le e x) (by simpa using pointCharacter_map_le e.symm (e x))

/-- Homeomorphic topological spaces have equal global character: $\chi(X) = \chi(Y)$. -/
theorem _root_.Homeomorph.spaceCharacter_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : spaceCharacter X = spaceCharacter Y := by
  rw [spaceCharacter_def, spaceCharacter_def]
  exact le_antisymm
    (ciSup_le' fun x ↦ (e.pointCharacter_eq x).symm.trans_le (pointCharacter_le_spaceCharacter _))
    (ciSup_le' fun y ↦
      (e.symm.pointCharacter_eq y).symm.trans_le (pointCharacter_le_spaceCharacter _))

/-- On a topologically homogeneous space $X$, any two points have equal local character:
$\chi(x, X) = \chi(y, X)$. -/
theorem pointCharacter_eq_of_isTopologicallyHomogeneous {X : Type u} [TopologicalSpace X]
    [IsTopologicallyHomogeneous X] (x y : X) : pointCharacter x = pointCharacter y := by
  obtain ⟨e, rfl⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq x y
  exact (e.pointCharacter_eq x).symm

/-- On a topologically homogeneous space $X$, the global character equals the local character at
any point $x \in X$: $\chi(X) = \chi(x, X)$. -/
theorem spaceCharacter_eq_pointCharacter_of_isTopologicallyHomogeneous {X : Type u}
    [TopologicalSpace X] [IsTopologicallyHomogeneous X] (x : X) :
    spaceCharacter X = pointCharacter x := by
  rw [spaceCharacter_def]
  exact le_antisymm
    (ciSup_le' fun y ↦ (pointCharacter_eq_of_isTopologicallyHomogeneous y x).le)
    (pointCharacter_le_spaceCharacter x)

private lemma biInter_openNhds_eq_singleton {X : Type u} [TopologicalSpace X] [T1Space X]
    (x : X) : (⋂ U ∈ openNhds x, U) = {x} := by
  refine Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr ?_)
    (fun y hy ↦ Set.mem_singleton_iff.mp hy ▸ Set.mem_iInter₂.mpr fun U hU ↦ hU.2)
  by_contra hyx
  exact (Set.mem_iInter₂.mp hy {y}ᶜ ⟨isOpen_compl_singleton, Ne.symm hyx⟩) rfl

/-- In a $T_1$ space $X$, if a singleton $\{x\}$ is not open, then $\aleph_0 \le \psi(x, X)$. -/
theorem aleph0_le_pointPseudocharacter_of_t1_not_isOpen_singleton {X : Type u}
    [TopologicalSpace X] [T1Space X] {x : X} (hx : ¬ IsOpen ({x} : Set X)) :
    Cardinal.aleph0 ≤ pointPseudocharacter x := by
  by_contra! hlt
  obtain ⟨𝒰, ⟨hsub, hinter⟩, hcard⟩ := csInf_mem (nonempty_pointPseudocharacter_set x)
  have hfin : 𝒰.Finite := mk_set_lt_aleph0_iff.mp (hcard.trans_lt hlt)
  have h𝒰_eq : ⋂₀ 𝒰 = {x} := by
    rw [Set.sInter_eq_biInter, hinter, biInter_openNhds_eq_singleton x]
  exact hx (h𝒰_eq ▸ hfin.isOpen_sInter fun U hU ↦ (hsub hU).1)

/-- In a $T_1$ space $X$, if a singleton $\{x\}$ is not open, then $\aleph_0 \le \chi(x, X)$. -/
theorem aleph0_le_pointCharacter_of_t1_not_isOpen_singleton {X : Type u} [TopologicalSpace X]
    [T1Space X] {x : X} (hx : ¬ IsOpen ({x} : Set X)) :
    Cardinal.aleph0 ≤ pointCharacter x :=
  (aleph0_le_pointPseudocharacter_of_t1_not_isOpen_singleton hx).trans
    (pointPseudocharacter_le_pointCharacter x)

/-- In an infinite compact topologically homogeneous space $X$, no singleton $\{x\}$ is open. -/
theorem not_isOpen_singleton_of_compact_homogeneous_infinite {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [IsTopologicallyHomogeneous X] [Infinite X] (x : X) :
    ¬ IsOpen ({x} : Set X) := by
  intro ho
  have hall : ∀ y : X, IsOpen ({y} : Set X) := fun y ↦ by
    obtain ⟨e, rfl⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq x y
    simpa [Set.image_singleton] using e.isOpen_image.mpr ho
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ ({y} : Set X)) hall
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, rfl⟩)
  refine Set.infinite_univ (s.finite_toSet.subset fun y _ ↦ ?_)
  have hy := hs (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hy
  obtain ⟨z, hz, hyz⟩ := hy
  exact Set.mem_singleton_iff.mp hyz ▸ hz

/-- At every point $x$ of an infinite compact $T_1$ topologically homogeneous space $X$,
$\aleph_0 \le \chi(x, X)$. -/
theorem aleph0_le_pointCharacter_of_compact_homogeneous_infinite {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T1Space X] [IsTopologicallyHomogeneous X] [Infinite X] (x : X) :
    Cardinal.aleph0 ≤ pointCharacter x :=
  aleph0_le_pointCharacter_of_t1_not_isOpen_singleton
    (not_isOpen_singleton_of_compact_homogeneous_infinite x)

end CharacterHomogeneityAndNonIsolated

section CompactCharacterPseudocharacter

open Cardinal Set Topology

universe u

private lemma mk_finset_le_max_aleph0 (α : Type u) :
    #(Finset α) ≤ max Cardinal.aleph0 #α := by
  by_cases hinf : Infinite α
  · exact (Cardinal.mk_finset_of_infinite α).trans_le (le_max_right _ _)
  · have : Fintype α := fintypeOfNotInfinite hinf
    exact Cardinal.mk_le_aleph0.trans (le_max_left _ _)

/-- In a compact Hausdorff space $K$, if $\mathcal{U} \subseteq \mathcal{N}_x$ satisfies
$\bigcap_{U \in \mathcal{U}} U = \{x\}$, then $\chi(x, K) \le \max(\aleph_0, \#\mathcal{U})$. -/
theorem pointCharacter_le_max_aleph0_of_biInter_eq_singleton {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {x : K} {𝒰 : Set (Set K)} (hsub : 𝒰 ⊆ openNhds x)
    (hinter : (⋂ U ∈ 𝒰, U) = {x}) :
    pointCharacter x ≤ max Cardinal.aleph0 #𝒰 := by
  classical
  have hreg : ∀ U : ↥𝒰, ∃ V : Set K, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U.val := fun U ↦ by
    obtain ⟨C, hCnhds, hCcl, hCU⟩ :=
      exists_mem_nhds_isClosed_subset ((hsub U.property).1.mem_nhds (hsub U.property).2)
    exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hCnhds,
      (closure_mono interior_subset).trans (hCcl.closure_eq.trans_subset hCU)⟩
  choose V hVo hxV hVcl using hreg
  let B : Finset ↥𝒰 → Set K := fun s ↦ ⋂ U ∈ s, V U
  have hBsub : Set.range B ⊆ openNhds x := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s.finite_toSet.isOpen_biInter fun U _ ↦ hVo U, Set.mem_iInter₂.mpr fun U _ ↦ hxV U⟩
  have hBbase : ∀ W ∈ openNhds x, ∃ G ∈ Set.range B, G ⊆ W := by
    rintro W ⟨hWo, hxW⟩
    have hcov : Wᶜ ⊆ ⋃ U : ↥𝒰, (closure (V U))ᶜ := fun y hyW ↦ by
      have hyx : y ∉ ({x} : Set K) := fun hy ↦ hyW (Set.mem_singleton_iff.mp hy ▸ hxW)
      rw [← hinter, Set.mem_iInter₂] at hyx
      push Not at hyx
      obtain ⟨U, hU𝒰, hyU⟩ := hyx
      exact Set.mem_iUnion.mpr ⟨⟨U, hU𝒰⟩, fun hcl ↦ hyU (hVcl ⟨U, hU𝒰⟩ hcl)⟩
    obtain ⟨s, hs⟩ := hWo.isClosed_compl.isCompact.elim_finite_subcover
      (fun U : ↥𝒰 ↦ (closure (V U))ᶜ) (fun _ ↦ isClosed_closure.isOpen_compl) hcov
    refine ⟨B s, ⟨s, rfl⟩, fun y hy ↦ ?_⟩
    by_contra hyW
    have hys := hs hyW
    simp only [Set.mem_iUnion] at hys
    obtain ⟨U, hUs, hycl⟩ := hys
    exact hycl (subset_closure (Set.mem_iInter₂.mp hy U hUs))
  calc
    pointCharacter x ≤ #(Set.range B) := pointCharacter_le_of_isBase hBsub hBbase
    _ ≤ #(Finset ↥𝒰) := Cardinal.mk_range_le
    _ ≤ max Cardinal.aleph0 #↥𝒰 := mk_finset_le_max_aleph0 ↥𝒰

/-- In any compact Hausdorff space $K$, at every point $x \in K$,
$\chi(x, K) \le \max(\aleph_0, \psi(x, K))$. -/
theorem pointCharacter_le_max_aleph0_pointPseudocharacter {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (x : K) :
    pointCharacter x ≤ max Cardinal.aleph0 (pointPseudocharacter x) := by
  obtain ⟨𝒰, ⟨hsub, hinter⟩, hcard⟩ := csInf_mem (nonempty_pointPseudocharacter_set x)
  change #↥𝒰 = pointPseudocharacter x at hcard
  rw [← hcard]
  exact pointCharacter_le_max_aleph0_of_biInter_eq_singleton hsub
    (hinter.trans (biInter_openNhds_eq_singleton x))

/-- In a compact Hausdorff space $K$, at every non-isolated point $x \in K$
(`¬ IsOpen {x}`), local character equals local pseudocharacter: $\chi(x, K) = \psi(x, K)$. -/
theorem pointCharacter_eq_pointPseudocharacter_of_not_isOpen_singleton {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] {x : K} (hx : ¬ IsOpen ({x} : Set K)) :
    pointCharacter x = pointPseudocharacter x :=
  le_antisymm
    ((pointCharacter_le_max_aleph0_pointPseudocharacter x).trans_eq
      (max_eq_right (aleph0_le_pointPseudocharacter_of_t1_not_isOpen_singleton hx)))
    (pointPseudocharacter_le_pointCharacter x)

end CompactCharacterPseudocharacter

section CechPospisil

open Cardinal Set Topology

universe u

private lemma false_of_mem_disjoint_bool {α : Type*} {F : Bool → Set α}
    (hdisj : Disjoint (F false) (F true)) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) {x : α}
    (h₁ : x ∈ F b₁) (h₂ : x ∈ F b₂) : False := by
  cases b₁ <;> cases b₂
  · exact hne rfl
  · exact Set.disjoint_left.mp hdisj h₁ h₂
  · exact Set.disjoint_left.mp hdisj h₂ h₁
  · exact hne rfl

private lemma exists_pair_mem_of_isOpen_nonempty {K : Type u} [TopologicalSpace K]
    (hχ : ∀ x : K, Cardinal.aleph0 ≤ pointCharacter x) {U : Set K} (hUo : IsOpen U)
    (hUne : U.Nonempty) : ∃ x₀ ∈ U, ∃ x₁ ∈ U, x₀ ≠ x₁ := by
  by_contra! hall
  obtain ⟨x₀, hx₀⟩ := hUne
  have hUeq : U = {x₀} := Set.Subset.antisymm
    (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy x₀ hx₀)) (Set.singleton_subset_iff.mpr hx₀)
  have hbase : pointCharacter x₀ ≤ #({({x₀} : Set K)} : Set (Set K)) :=
    pointCharacter_le_of_isBase
      (fun _ hB ↦ Set.mem_singleton_iff.mp hB ▸ ⟨hUeq ▸ hUo, rfl⟩)
      (fun V hV ↦ ⟨{x₀}, rfl, Set.singleton_subset_iff.mpr hV.2⟩)
  exact not_lt_of_ge (hχ x₀) ((hbase.trans_eq (Cardinal.mk_singleton _)).trans_lt one_lt_aleph0)

private lemma cech_pospisil_aleph0 {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] (hχ : ∀ x : K, Cardinal.aleph0 ≤ pointCharacter x) :
    (2 : Cardinal.{u}) ^ Cardinal.aleph0.{u} ≤ #K := by
  classical
  let OpenNE := {U : Set K // IsOpen U ∧ U.Nonempty}
  have hsplit : ∀ U : OpenNE, ∃ p : OpenNE × OpenNE,
      closure p.1.val ⊆ U.val ∧ closure p.2.val ⊆ U.val ∧
          Disjoint (closure p.1.val) (closure p.2.val) := by
    intro U
    obtain ⟨x₀, hx₀U, x₁, hx₁U, hne⟩ :=
        exists_pair_mem_of_isOpen_nonempty hχ U.property.1 U.property.2
    obtain ⟨O₀, O₁, hO₀o, hO₁o, hx₀O, hx₁O, hdisj⟩ := t2_separation hne
    obtain ⟨C₀, hC₀nhds, hC₀cl, hC₀sub⟩ :=
      exists_mem_nhds_isClosed_subset ((U.property.1.inter hO₀o).mem_nhds ⟨hx₀U, hx₀O⟩)
    obtain ⟨C₁, hC₁nhds, hC₁cl, hC₁sub⟩ :=
      exists_mem_nhds_isClosed_subset ((U.property.1.inter hO₁o).mem_nhds ⟨hx₁U, hx₁O⟩)
    let W₀ : OpenNE := ⟨interior C₀, isOpen_interior, ⟨x₀, mem_interior_iff_mem_nhds.mpr hC₀nhds⟩⟩
    let W₁ : OpenNE := ⟨interior C₁, isOpen_interior, ⟨x₁, mem_interior_iff_mem_nhds.mpr hC₁nhds⟩⟩
    have hcl₀ : closure W₀.val ⊆ U.val ∩ O₀ :=
      (closure_mono interior_subset).trans (hC₀cl.closure_eq.trans_subset hC₀sub)
    have hcl₁ : closure W₁.val ⊆ U.val ∩ O₁ :=
      (closure_mono interior_subset).trans (hC₁cl.closure_eq.trans_subset hC₁sub)
    exact ⟨(W₀, W₁), hcl₀.trans Set.inter_subset_left, hcl₁.trans Set.inter_subset_left,
      hdisj.mono (hcl₀.trans Set.inter_subset_right) (hcl₁.trans Set.inter_subset_right)⟩
  choose child hcl_left hcl_right hcl_disj using hsplit
  let stepChild : OpenNE → Bool → OpenNE := fun U b ↦ if b then (child U).2 else (child U).1
  have hstep_sub : ∀ (U : OpenNE) (b : Bool), closure (stepChild U b).val ⊆ U.val := fun U b ↦ by
    cases b
    · exact hcl_left U
    · exact hcl_right U
  let treeNode : ∀ n : ℕ, (Fin n → Bool) → OpenNE :=
    Nat.rec (fun _ ↦ ⟨Set.univ, isOpen_univ, Set.univ_nonempty⟩)
      (fun n rec f ↦ stepChild (rec (Fin.init f)) (f (Fin.last n)))
  let res : (ℕ → Bool) → ∀ n : ℕ, (Fin n → Bool) := fun g n i ↦ g i.val
  have hinit : ∀ (g : ℕ → Bool) (n : ℕ), Fin.init (res g (n + 1)) = res g n := fun _ _ ↦ by
    ext i; simp [res, Fin.init]
  have hbranch_ne : ∀ g : ℕ → Bool,
      (⋂ n : ℕ, closure (treeNode n (res g n)).val).Nonempty := fun g ↦ by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (treeNode n (res g n)).val) (fun n ↦ ?_)
      (fun n ↦ (treeNode n (res g n)).property.2.mono subset_closure)
      isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
    have hstep : treeNode (n + 1) (res g (n + 1)) = stepChild (treeNode n (res g n)) (g n) := by
      change stepChild (treeNode n (Fin.init (res g (n + 1)))) (res g (n + 1) (Fin.last n)) = _
      rw [hinit]; rfl
    exact hstep ▸ (hstep_sub (treeNode n (res g n)) (g n)).trans subset_closure
  choose ψ hψ using hbranch_ne
  have hψ_inj : Function.Injective ψ := by
    intro g₁ g₂ hEq
    by_contra hne
    have hex : ∃ n : ℕ, g₁ n ≠ g₂ n := Function.ne_iff.mp hne
    let m : ℕ := Nat.find hex
    have hres_eq : res g₁ m = res g₂ m := by
      ext ⟨i, hi⟩; exact not_ne_iff.mp (Nat.find_min hex hi)
    have h1 : ψ g₁ ∈ closure (stepChild (treeNode m (res g₁ m)) (g₁ m)).val := by
      have hm1 := Set.mem_iInter.mp (hψ g₁) (m + 1)
      change ψ g₁ ∈ closure (stepChild (treeNode m (Fin.init (res g₁ (m + 1)))) (g₁ m)).val at hm1
      rwa [hinit] at hm1
    have h2 : ψ g₁ ∈ closure (stepChild (treeNode m (res g₁ m)) (g₂ m)).val := by
      have hm2 := hEq ▸ Set.mem_iInter.mp (hψ g₂) (m + 1)
      change ψ g₁ ∈ closure (stepChild (treeNode m (Fin.init (res g₂ (m + 1)))) (g₂ m)).val at hm2
      rwa [hinit, ← hres_eq] at hm2
    exact false_of_mem_disjoint_bool (F :=
        fun b ↦ closure (stepChild (treeNode m (res g₁ m)) b).val)
      (hcl_disj (treeNode m (res g₁ m))) (Nat.find_spec hex) h1 h2
  have hlift : Cardinal.lift.{u, 0} #(ℕ → Bool) ≤ Cardinal.lift.{0, u} #K :=
    Cardinal.lift_mk_le'.mpr ⟨⟨ψ, hψ_inj⟩⟩
  have hcantor : #(ℕ → Bool) = (2 : Cardinal.{0}) ^ Cardinal.aleph0.{0} := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0]
  rw [hcantor, Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0,
    Cardinal.lift_id'] at hlift
  exact hlift

private structure ClosedGDelta (K : Type u) [TopologicalSpace K] where
  carrier : Set K
  isClosed : IsClosed carrier
  openSeq : ℕ → Set K
  isOpen_openSeq : ∀ n : ℕ, IsOpen (openSeq n)
  eq_iInter : carrier = ⋂ n : ℕ, openSeq n

private lemma exists_closedGDelta_subset_of_isOpen {K : Type u} [TopologicalSpace K]
    [RegularSpace K] {W : Set K} (hWo : IsOpen W) {x : K} (hxW : x ∈ W) :
    ∃ G : ClosedGDelta K, x ∈ G.carrier ∧ G.carrier ⊆ W := by
  classical
  have hshr : ∀ V : {U : Set K // IsOpen U ∧ x ∈ U},
      ∃ V' : {U : Set K // IsOpen U ∧ x ∈ U}, closure V'.val ⊆ V.val := fun V ↦ by
    obtain ⟨C, hCnhds, hCcl, hCV⟩ :=
        exists_mem_nhds_isClosed_subset (V.property.1.mem_nhds V.property.2)
    exact ⟨⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hCnhds⟩,
      (closure_mono interior_subset).trans (hCcl.closure_eq.trans_subset hCV)⟩
  choose shrink hshrink using hshr
  let seq : ℕ → {U : Set K // IsOpen U ∧ x ∈ U} := Nat.rec ⟨W, hWo, hxW⟩ (fun _ V ↦ shrink V)
  let Z : Set K := ⋂ n : ℕ, closure (seq (n + 1)).val
  have hZeq : Z = ⋂ n : ℕ, (seq n).val :=
    Set.Subset.antisymm (fun y hy ↦ Set.mem_iInter.mpr fun n ↦ hshrink _ (Set.mem_iInter.mp hy n))
      (fun y hy ↦ Set.mem_iInter.mpr fun n ↦ subset_closure (Set.mem_iInter.mp hy (n + 1)))
  refine ⟨⟨Z, isClosed_iInter fun _ ↦ isClosed_closure, fun n ↦ (seq n).val,
    fun n ↦ (seq n).property.1, hZeq⟩,
    Set.mem_iInter.mpr fun n ↦ subset_closure (seq (n + 1)).property.2, ?_⟩
  change Z ⊆ W
  exact hZeq ▸ Set.iInter_subset (fun n ↦ (seq n).val) 0

private lemma exists_disjoint_closedGDelta_pair {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {x₀ x₁ : K} (hne : x₀ ≠ x₁) :
    ∃ G₀ G₁ : ClosedGDelta K,
      x₀ ∈ G₀.carrier ∧ x₁ ∈ G₁.carrier ∧ Disjoint G₀.carrier G₁.carrier := by
  obtain ⟨W₀, W₁, hW₀o, hW₁o, hx₀W, hx₁W, hdisj⟩ := t2_separation hne
  obtain ⟨G₀, hx₀G, hG₀W⟩ := exists_closedGDelta_subset_of_isOpen hW₀o hx₀W
  obtain ⟨G₁, hx₁G, hG₁W⟩ := exists_closedGDelta_subset_of_isOpen hW₁o hx₁W
  exact ⟨G₀, G₁, hx₀G, hx₁G, hdisj.mono hG₀W hG₁W⟩

private lemma exists_pair_mem_iInter_closedGDelta {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ)
    (hχ : ∀ x : K, κ ≤ pointCharacter x) {I : Type u} (hI : #I < κ) (F : I → ClosedGDelta K)
    (hne : (⋂ i : I, (F i).carrier).Nonempty) :
    ∃ x₀ ∈ ⋂ i : I, (F i).carrier, ∃ x₁ ∈ ⋂ i : I, (F i).carrier, x₀ ≠ x₁ := by
  by_contra! hall
  obtain ⟨x₀, hx₀⟩ := hne
  have hZeq : (⋂ i : I, (F i).carrier) = {x₀} := Set.Subset.antisymm
    (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy x₀ hx₀)) (Set.singleton_subset_iff.mpr hx₀)
  let 𝒰 : Set (Set K) := Set.range fun p : I × ULift.{u} ℕ ↦ (F p.1).openSeq p.2.down
  have h𝒰sub : 𝒰 ⊆ openNhds x₀ := by
    rintro _ ⟨⟨i, ⟨n⟩⟩, rfl⟩
    have hx₀i : x₀ ∈ (F i).carrier := Set.mem_iInter.mp hx₀ i
    rw [(F i).eq_iInter] at hx₀i
    exact ⟨(F i).isOpen_openSeq n, Set.mem_iInter.mp hx₀i n⟩
  have h𝒰inter : (⋂ U ∈ 𝒰, U) = {x₀} := by
    rw [← hZeq, Set.biInter_range]
    ext y
    simp only [Set.mem_iInter, Prod.forall, ULift.forall]
    refine ⟨fun h i ↦ (F i).eq_iInter ▸ Set.mem_iInter.mpr fun n ↦ h i n, fun h i n ↦ ?_⟩
    have hyi := h i
    rw [(F i).eq_iInter] at hyi
    exact Set.mem_iInter.mp hyi n
  have hcard𝒰 : #𝒰 < κ := by
    calc
      #𝒰 ≤ #(I × ULift.{u} ℕ) := Cardinal.mk_range_le
      _ = #I * Cardinal.aleph0.{u} := by simp
      _ < κ := Cardinal.mul_lt_of_lt hκ.le hI hκ
  exact not_lt_of_ge (hχ x₀)
    ((pointCharacter_le_max_aleph0_of_biInter_eq_singleton h𝒰sub h𝒰inter).trans_lt
      (max_lt hκ hcard𝒰))

private noncomputable def splitClosedGDelta {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (Z : Set K) : Bool → ClosedGDelta K := by
  classical
  exact if h : ∃ x₀ ∈ Z, ∃ x₁ ∈ Z, x₀ ≠ x₁ then
    let hp := exists_disjoint_closedGDelta_pair h.choose_spec.2.choose_spec.2
    fun b ↦ if b then hp.choose_spec.choose else hp.choose
  else
    fun _ ↦ ⟨Set.univ, isClosed_univ, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, by simp⟩

private lemma splitClosedGDelta_spec {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {Z : Set K} (h : ∃ x₀ ∈ Z, ∃ x₁ ∈ Z, x₀ ≠ x₁) :
    (∀ b : Bool, (Z ∩ (splitClosedGDelta Z b).carrier).Nonempty) ∧
      Disjoint (splitClosedGDelta Z false).carrier (splitClosedGDelta Z true).carrier := by
  classical
  let hp := exists_disjoint_closedGDelta_pair h.choose_spec.2.choose_spec.2
  have hspec := hp.choose_spec.choose_spec
  have hfalse : splitClosedGDelta Z false = hp.choose := by simp [splitClosedGDelta, h]
  have htrue : splitClosedGDelta Z true = hp.choose_spec.choose := by simp [splitClosedGDelta, h]
  refine ⟨fun b ↦ ?_, by rw [hfalse, htrue]; exact hspec.2.2⟩
  cases b
  · exact hfalse ▸ ⟨h.choose, h.choose_spec.1, hspec.1⟩
  · exact htrue ▸ ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1, hspec.2.1⟩

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) < κ :=
  (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
    (Cardinal.mk_ord_toType κ)

private def restrictIio {α : Type u} [Preorder α] {b c : α} (hbc : b ≤ c)
    (s : Set.Iio c → Bool) : Set.Iio b → Bool :=
  fun x ↦ s ⟨x.val, Set.mem_Iio.mpr (lt_of_lt_of_le (Set.mem_Iio.mp x.property) hbc)⟩

private lemma cech_pospisil_uncountable {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ)
    (hχ : ∀ x : K, κ ≤ pointCharacter x) :
    (2 : Cardinal.{u}) ^ κ ≤ #K := by
  classical
  let stepFn : ∀ α : κ.ord.ToType,
      (∀ β : κ.ord.ToType, β < α → (Set.Iio β → Bool) → Bool → ClosedGDelta K) →
      (Set.Iio α → Bool) → Bool → ClosedGDelta K :=
    fun α ih s ↦ splitClosedGDelta
      (⋂ β : Set.Iio α,
        (ih β.val (Set.mem_Iio.mp β.property) (restrictIio (Set.mem_Iio.mp β.property).le s)
            (s β)).carrier)
  let step : ∀ α : κ.ord.ToType, (Set.Iio α → Bool) → Bool → ClosedGDelta K :=
    WellFounded.fix wellFounded_lt stepFn
  let branchSet : ∀ α : κ.ord.ToType, (Set.Iio α → Bool) → Set K :=
    fun α s ↦ ⋂ β : Set.Iio α,
      (step β.val (restrictIio (Set.mem_Iio.mp β.property).le s) (s β)).carrier
  have hstep_eq : ∀ (α : κ.ord.ToType) (s : Set.Iio α → Bool),
      step α s = splitClosedGDelta (branchSet α s) := fun α s ↦
    congrFun (WellFounded.fix_eq wellFounded_lt stepFn α) s
  have hbranch_closed : ∀ (α : κ.ord.ToType) (s : Set.Iio α → Bool), IsClosed (branchSet α s) :=
    fun α s ↦ isClosed_iInter fun β ↦ (step β.val _ (s β)).isClosed
  have hbranch_anti : ∀ {β α : κ.ord.ToType} (hβα : β ≤ α) (s : Set.Iio α → Bool),
      branchSet α s ⊆ branchSet β (restrictIio hβα s) :=
    fun hβα s x hx ↦ Set.mem_iInter.mpr fun γ ↦
      Set.mem_iInter.mp hx ⟨γ.val, Set.mem_Iio.mpr (lt_of_lt_of_le (Set.mem_Iio.mp γ.property) hβα)⟩
  have hbranch_ne : ∀ (α : κ.ord.ToType) (s : Set.Iio α → Bool), (branchSet α s).Nonempty := by
    intro α
    refine wellFounded_lt.induction
      (C := fun α ↦ ∀ s : Set.Iio α → Bool, (branchSet α s).Nonempty) α fun α ih s ↦ ?_
    by_cases hemp : IsEmpty (Set.Iio α)
    · have huniv : branchSet α s = Set.univ := Set.eq_univ_of_forall fun _ ↦
        Set.mem_iInter.mpr fun β ↦ hemp.elim β
      exact huniv ▸ Set.univ_nonempty
    · rw [not_isEmpty_iff] at hemp
      by_cases hmax : ∃ β₀ : Set.Iio α, ∀ β : Set.Iio α, β ≤ β₀
      · obtain ⟨β₀, hβ₀max⟩ := hmax
        have hβ₀lt : β₀.val < α := Set.mem_Iio.mp β₀.property
        let t₀ : Set.Iio β₀.val → Bool := restrictIio hβ₀lt.le s
        have hdecomp : branchSet α s = branchSet β₀.val t₀ ∩ (step β₀.val t₀ (s β₀)).carrier := by
          refine Set.Subset.antisymm
            (fun x hx ↦ ⟨hbranch_anti hβ₀lt.le s hx, Set.mem_iInter.mp hx β₀⟩)
            (fun x ⟨hx₁, hx₂⟩ ↦ Set.mem_iInter.mpr fun β ↦ ?_)
          rcases eq_or_lt_of_le (hβ₀max β) with hEq | hlt
          · exact hEq ▸ hx₂
          · exact Set.mem_iInter.mp hx₁ ⟨β.val, Set.mem_Iio.mpr hlt⟩
        have ht₀_pair : ∃ x₀ ∈ branchSet β₀.val t₀, ∃ x₁ ∈ branchSet β₀.val t₀, x₀ ≠ x₁ :=
          exists_pair_mem_iInter_closedGDelta hκ hχ (mk_Iio_ord_toType_lt β₀.val)
            (fun γ : Set.Iio β₀.val ↦
              step γ.val (restrictIio (Set.mem_Iio.mp γ.property).le t₀) (t₀ γ))
                  (ih β₀.val hβ₀lt t₀)
        rw [hdecomp, hstep_eq]
        exact (splitClosedGDelta_spec ht₀_pair).1 (s β₀)
      · push Not at hmax
        let fam : Set.Iio α → Set K :=
          fun β ↦ branchSet β.val (restrictIio (Set.mem_Iio.mp β.property).le s)
        have hfam_eq : (⋂ β : Set.Iio α, fam β) = branchSet α s := by
          refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter.mpr fun β ↦ ?_)
            (fun x hx ↦ Set.mem_iInter.mpr fun β ↦ hbranch_anti (Set.mem_Iio.mp β.property).le s hx)
          obtain ⟨β', hββ'⟩ := hmax β
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hx β') ⟨β.val, Set.mem_Iio.mpr hββ'⟩
        have hdir : Directed (· ⊇ ·) fam := fun β₁ β₂ ↦
          ⟨max β₁ β₂, hbranch_anti (le_max_left β₁.val β₂.val) _,
            hbranch_anti (le_max_right β₁.val β₂.val) _⟩
        exact hfam_eq ▸ IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed fam hdir
          (fun β ↦ ih β.val (Set.mem_Iio.mp β.property) _) (fun β ↦
              (hbranch_closed β.val _).isCompact)
          (fun β ↦ hbranch_closed β.val _)
  have hIdx_ne : Nonempty κ.ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp
      ((Cardinal.mk_ord_toType κ).symm ▸ (Cardinal.aleph0_pos.trans hκ).ne')
  have hIdx_nomax : ∀ α : κ.ord.ToType, ∃ α' : κ.ord.ToType, α < α' := by
    intro α
    by_contra! hall
    have hcover : (Set.univ : Set κ.ord.ToType) ⊆ Set.insert α (Set.Iio α) := fun β _ ↦
      (eq_or_lt_of_le (hall β)).elim Or.inl Or.inr
    have hle : κ ≤ #(Set.insert α (Set.Iio α)) :=
      (Cardinal.mk_ord_toType κ).symm.trans_le
        (Cardinal.mk_univ.symm.trans_le (Cardinal.mk_le_mk_of_subset hcover))
    have hlt : #(Set.insert α (Set.Iio α)) < κ :=
      Cardinal.mk_insert_le.trans_lt
        (Cardinal.add_lt_of_lt hκ.le (mk_Iio_ord_toType_lt α) (Cardinal.one_lt_aleph0.trans hκ))
    exact not_lt_of_ge hle hlt
  have htotal_ne : ∀ g : κ.ord.ToType → Bool,
      (⋂ α : κ.ord.ToType, (step α (fun γ : Set.Iio α ↦ g γ.val) (g α)).carrier).Nonempty :=
    fun g ↦ by
      let fam : κ.ord.ToType → Set K := fun α ↦ branchSet α (fun γ : Set.Iio α ↦ g γ.val)
      have hfam_eq : (⋂ α : κ.ord.ToType, fam α) =
          ⋂ α : κ.ord.ToType, (step α (fun γ : Set.Iio α ↦ g γ.val) (g α)).carrier := by
        refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter.mpr fun α ↦ ?_)
          (fun x hx ↦ Set.mem_iInter.mpr fun α ↦
            Set.mem_iInter.mpr fun β ↦ Set.mem_iInter.mp hx β.val)
        obtain ⟨α', hαα'⟩ := hIdx_nomax α
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hx α') ⟨α, Set.mem_Iio.mpr hαα'⟩
      have hdir : Directed (· ⊇ ·) fam := fun α₁ α₂ ↦
        ⟨max α₁ α₂, hbranch_anti (le_max_left α₁ α₂) _, hbranch_anti (le_max_right α₁ α₂) _⟩
      exact hfam_eq ▸ IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed fam hdir
        (fun α ↦ hbranch_ne α _) (fun α ↦ (hbranch_closed α _).isCompact)
        (fun α ↦ hbranch_closed α _)
  choose ψ hψ using htotal_ne
  have hψ_inj : Function.Injective ψ := by
    intro g₁ g₂ hEq
    by_contra hne
    let D : Set κ.ord.ToType := {α : κ.ord.ToType | g₁ α ≠ g₂ α}
    have hDne : D.Nonempty := Function.ne_iff.mp hne
    let α₀ : κ.ord.ToType := WellFounded.min wellFounded_lt D hDne
    let t₀ : Set.Iio α₀ → Bool := fun γ ↦ g₁ γ.val
    have ht₀_eq : (fun γ : Set.Iio α₀ ↦ g₂ γ.val) = t₀ := by
      ext ⟨γ, hγ⟩
      by_contra hne_γ
      exact WellFounded.not_lt_min wellFounded_lt D (Ne.symm hne_γ : γ ∈ D) (Set.mem_Iio.mp hγ)
    have hpair : ∃ x₀ ∈ branchSet α₀ t₀, ∃ x₁ ∈ branchSet α₀ t₀, x₀ ≠ x₁ :=
      exists_pair_mem_iInter_closedGDelta hκ hχ (mk_Iio_ord_toType_lt α₀)
        (fun γ : Set.Iio α₀ ↦ step γ.val (restrictIio (Set.mem_Iio.mp γ.property).le t₀) (t₀ γ))
        (hbranch_ne α₀ t₀)
    have h1 : ψ g₁ ∈ (splitClosedGDelta (branchSet α₀ t₀) (g₁ α₀)).carrier :=
      hstep_eq α₀ t₀ ▸ Set.mem_iInter.mp (hψ g₁) α₀
    have h2 : ψ g₁ ∈ (splitClosedGDelta (branchSet α₀ t₀) (g₂ α₀)).carrier := by
      rw [← hstep_eq, ← ht₀_eq, hEq]
      exact Set.mem_iInter.mp (hψ g₂) α₀
    exact false_of_mem_disjoint_bool (F := fun b ↦ (splitClosedGDelta (branchSet α₀ t₀) b).carrier)
      (splitClosedGDelta_spec hpair).2 (WellFounded.min_mem wellFounded_lt D hDne) h1 h2
  have hcard_arrow : #(κ.ord.ToType → Bool) = (2 : Cardinal.{u}) ^ κ := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_id',
      Cardinal.mk_ord_toType]
  exact hcard_arrow ▸ Cardinal.mk_le_of_injective hψ_inj

/-- **Čech–Pospíšil Theorem** (1938): if $K$ is a nonempty compact Hausdorff space,
$\kappa \ge \aleph_0$ is an infinite cardinal, and $\kappa \le \chi(x, K)$ at every point
$x \in K$, then $2^\kappa \le \#K$. -/
theorem cech_pospisil_cardinalMk_ge (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hχ : ∀ x : K, κ ≤ pointCharacter x) :
    (2 : Cardinal.{u}) ^ κ ≤ #K := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_unc
  · exact cech_pospisil_aleph0 hχ
  · exact cech_pospisil_uncountable hκ_unc hχ

/-- Every nonempty compact Hausdorff space $K$ without isolated points satisfies
$\mathfrak{c} \le \#K$. -/
theorem continuum_le_cardinalMk_of_compact_not_isOpen_singleton (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    (hiso : ∀ x : K, ¬ IsOpen ({x} : Set K)) :
    (𝔠 : Cardinal.{u}) ≤ #K := by
  rw [← Cardinal.two_power_aleph0]
  exact cech_pospisil_cardinalMk_ge K le_rfl
    fun x ↦ aleph0_le_pointCharacter_of_t1_not_isOpen_singleton (hiso x)

/-- Every infinite compact Hausdorff topologically homogeneous space $K$ satisfies
$2^{\chi(K)} \le \#K$. -/
theorem two_power_spaceCharacter_le_cardinalMk_of_compact_homogeneous (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [IsTopologicallyHomogeneous K]
    [Infinite K] :
    (2 : Cardinal.{u}) ^ spaceCharacter K ≤ #K := by
  let x₀ : K := Classical.arbitrary K
  rw [spaceCharacter_eq_pointCharacter_of_isTopologicallyHomogeneous x₀]
  exact cech_pospisil_cardinalMk_ge K (aleph0_le_pointCharacter_of_compact_homogeneous_infinite x₀)
    fun x ↦ (pointCharacter_eq_of_isTopologicallyHomogeneous x₀ x).le

end CechPospisil

section CompactTopologicalGroups

open Cardinal Set Topology
open scoped Pointwise

universe u

/-- For any compact topological group $G$, the topological weight satisfies
$w(G) \le \max(\aleph_0, \chi(1, G))$. -/
@[to_additive /-- For any compact additive topological group $G$, the topological weight satisfies
$w(G) \le \max(\aleph_0, \chi(0, G))$. -/]
theorem topologicalWeight_le_max_aleph0_pointCharacter_one_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    topologicalWeight G ≤ max Cardinal.aleph0 (pointCharacter (1 : G)) := by
  classical
  obtain ⟨𝒰, ⟨h𝒰_sub, h𝒰_base⟩, h𝒰_card⟩ := exists_eq_pointCharacter (1 : G)
  have hsymm : ∀ U : ↥𝒰, ∃ V : Set G,
      IsOpen V ∧ (1 : G) ∈ V ∧ (∀ x ∈ V, x⁻¹ ∈ V) ∧
        ∀ x ∈ V, ∀ y ∈ V, x * y ∈ U.val := fun U ↦ by
    obtain ⟨W, hWo, h1W, hWU⟩ :=
      exists_open_nhds_one_mul_subset ((h𝒰_sub U.property).1.mem_nhds (h𝒰_sub U.property).2)
    exact ⟨W ∩ W⁻¹, hWo.inter hWo.inv, ⟨h1W, by simpa using h1W⟩,
      fun x ⟨hx1, hx2⟩ ↦ ⟨by simpa using hx2, Set.inv_mem_inv.mpr hx1⟩,
      fun x hx y hy ↦ hWU (Set.mul_mem_mul hx.1 hy.1)⟩
  choose V hVo h1V hVsymm hVmul using hsymm
  have hcov : ∀ U : ↥𝒰, ∃ S : Finset G, ∀ y : G, ∃ g ∈ S, y ∈ (g * ·) '' V U := fun U ↦ by
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ (g * ·) '' V U)
      (fun g ↦ isOpenMap_mul_left g (V U) (hVo U))
      (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, 1, h1V U, mul_one y⟩)
    refine ⟨S, fun y ↦ ?_⟩
    have hy := hS (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨g, hgS, hyV⟩ := hy
    exact ⟨g, hgS, hyV⟩
  choose S hScov using hcov
  let Idx := Σ U : ↥𝒰, ↥(S U)
  let ℬ : Set (Set G) := Set.range fun p : Idx ↦ (p.2.val * ·) '' V p.1
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun y W hyW hWo ↦ ?_
    · rintro _ ⟨p, rfl⟩
      exact isOpenMap_mul_left p.2.val (V p.1) (hVo p.1)
    · have hW' : (y * ·) ⁻¹' W ∈ openNhds (1 : G) :=
        ⟨hWo.preimage (Homeomorph.mulLeft y).continuous, by simpa using hyW⟩
      obtain ⟨U, hU𝒰, hUW'⟩ := h𝒰_base _ hW'
      let u : ↥𝒰 := ⟨U, hU𝒰⟩
      obtain ⟨g, hgS, v₁, hv₁V, rfl⟩ := hScov u y
      refine ⟨(g * ·) '' V u, ⟨⟨u, ⟨g, hgS⟩⟩, rfl⟩, ⟨v₁, hv₁V, rfl⟩, ?_⟩
      rintro _ ⟨v₂, hv₂V, rfl⟩
      simpa [mul_assoc] using hUW' (hVmul u v₁⁻¹ (hVsymm u v₁ hv₁V) v₂ hv₂V)
  have hIdx_le : #Idx ≤ max Cardinal.aleph0 #↥𝒰 := by
    let emb : ∀ U : ↥𝒰, ↥(S U) → ULift.{u} ℕ :=
      fun U s ↦ ULift.up (Fintype.equivFin ↥(S U) s).val
    have hemb_inj : Function.Injective (fun p : Idx ↦ (p.1, emb p.1 p.2)) := by
      rintro ⟨U₁, s₁⟩ ⟨U₂, s₂⟩ hEq
      have hU : U₁ = U₂ := congrArg Prod.fst hEq
      subst hU
      have hfin : Fintype.equivFin ↥(S U₁) s₁ = Fintype.equivFin ↥(S U₁) s₂ :=
        Fin.ext (ULift.up.inj (congrArg Prod.snd hEq))
      exact Sigma.ext rfl (heq_of_eq ((Fintype.equivFin ↥(S U₁)).injective hfin))
    calc
      #Idx ≤ #(↥𝒰 × ULift.{u} ℕ) := Cardinal.mk_le_of_injective hemb_inj
      _ = #↥𝒰 * Cardinal.aleph0.{u} := by simp
      _ ≤ max #↥𝒰 Cardinal.aleph0.{u} := Cardinal.mul_le_max_of_aleph0_le_right le_rfl
      _ = max Cardinal.aleph0 #↥𝒰 := max_comm _ _
  calc
    topologicalWeight G ≤ #ℬ := topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis
    _ ≤ #Idx := Cardinal.mk_range_le
    _ ≤ max Cardinal.aleph0 #↥𝒰 := hIdx_le
    _ = max Cardinal.aleph0 (pointCharacter (1 : G)) := by rw [h𝒰_card]

@[to_additive]
private lemma pointCharacter_eq_pointCharacter_one_of_group (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (g : G) :
    pointCharacter g = pointCharacter (1 : G) := by
  simpa using (Homeomorph.mulLeft g).pointCharacter_eq (1 : G)

@[to_additive]
private lemma aleph0_le_pointCharacter_one_of_compact_group (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Infinite G] :
    Cardinal.aleph0 ≤ pointCharacter (1 : G) := by
  refine aleph0_le_pointCharacter_of_t1_not_isOpen_singleton fun ho ↦ ?_
  have hall : ∀ y : G, IsOpen ({y} : Set G) := fun y ↦ by
    simpa [Set.image_singleton] using (Homeomorph.mulLeft y).isOpen_image.mpr ho
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : G ↦ ({y} : Set G)) hall
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, rfl⟩)
  refine Set.infinite_univ (s.finite_toSet.subset fun y _ ↦ ?_)
  have hy := hs (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hy
  obtain ⟨z, hz, hyz⟩ := hy
  exact Set.mem_singleton_iff.mp hyz ▸ hz

/-- **Comfort's Weight–Character Theorem**: for any infinite compact Hausdorff topological group
$G$, the topological weight equals the local character at the identity: $w(G) = \chi(1, G)$. -/
@[to_additive /-- **Comfort's Weight–Character Theorem**: for any infinite compact Hausdorff
additive topological group $G$, the topological weight equals the local character at zero:
$w(G) = \chi(0, G)$. -/]
theorem topologicalWeight_eq_pointCharacter_one_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Infinite G] : topologicalWeight G = pointCharacter (1 : G) :=
  le_antisymm
    ((topologicalWeight_le_max_aleph0_pointCharacter_one_of_compact_group G).trans_eq
      (max_eq_right (aleph0_le_pointCharacter_one_of_compact_group G)))
    ((pointCharacter_le_spaceCharacter (1 : G)).trans (spaceCharacter_le_topologicalWeight G))

/-- For any infinite compact Hausdorff topological group $G$, the topological weight equals the
global character: $w(G) = \chi(G)$. -/
@[to_additive /-- For any infinite compact Hausdorff additive topological group $G$, the
topological weight equals the global character: $w(G) = \chi(G)$. -/]
theorem topologicalWeight_eq_spaceCharacter_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Infinite G] : topologicalWeight G = spaceCharacter G := by
  rw [topologicalWeight_eq_pointCharacter_one_of_compact_group G, spaceCharacter_def]
  exact le_antisymm (pointCharacter_le_spaceCharacter (1 : G))
    (ciSup_le' fun g ↦ (pointCharacter_eq_pointCharacter_one_of_group G g).le)

/-- Every infinite compact Hausdorff topological group $G$ has infinite topological weight:
$\aleph_0 \le w(G)$. -/
@[to_additive /-- Every infinite compact Hausdorff additive topological group $G$ has infinite
topological weight: $\aleph_0 \le w(G)$. -/]
theorem aleph0_le_topologicalWeight_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Infinite G] : Cardinal.aleph0 ≤ topologicalWeight G :=
  (aleph0_le_pointCharacter_one_of_compact_group G).trans_eq
    (topologicalWeight_eq_pointCharacter_one_of_compact_group G).symm

/-- **Comfort's Cardinality Theorem**: every infinite compact Hausdorff topological group $G$
satisfies $\#G = 2^{w(G)}$. -/
@[to_additive /-- **Comfort's Cardinality Theorem**: every infinite compact Hausdorff additive
topological group $G$ satisfies $\#G = 2^{w(G)}$. -/]
theorem cardinalMk_eq_two_power_topologicalWeight_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Infinite G] : #G = (2 : Cardinal.{u}) ^ topologicalWeight G := by
  refine le_antisymm (cardinalMk_le_two_power_topologicalWeight G) ?_
  exact cech_pospisil_cardinalMk_ge G (aleph0_le_topologicalWeight_of_compact_group G) fun g ↦ by
    rw [pointCharacter_eq_pointCharacter_one_of_group G g,
      topologicalWeight_eq_pointCharacter_one_of_compact_group G]

/-- Every infinite compact Hausdorff topological group $G$ has cardinality $2^\tau$ for some
infinite cardinal $\tau \ge \aleph_0$. -/
@[to_additive /-- Every infinite compact Hausdorff additive topological group $G$ has cardinality
$2^\tau$ for some infinite cardinal $\tau \ge \aleph_0$. -/]
theorem exists_cardinalMk_eq_two_power_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Infinite G] : ∃ τ : Cardinal.{u}, Cardinal.aleph0 ≤ τ ∧ #G = (2 : Cardinal.{u}) ^ τ :=
  ⟨topologicalWeight G, aleph0_le_topologicalWeight_of_compact_group G,
    cardinalMk_eq_two_power_topologicalWeight_of_compact_group G⟩

/-- For every infinite compact Hausdorff topological group $G$, the cofinality of `#G` is
uncountable: $\aleph_0 < \mathrm{cf}(\mathrm{ord}(\#G))$. -/
@[to_additive /-- For every infinite compact Hausdorff additive topological group $G$, the
cofinality of `#G` is uncountable: $\aleph_0 < \mathrm{cf}(\mathrm{ord}(\#G))$. -/]
theorem aleph0_lt_cof_cardinalMk_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Infinite G] : Cardinal.aleph0 < (#G).ord.cof := by
  obtain ⟨τ, hτ, hG⟩ := exists_cardinalMk_eq_two_power_of_compact_group G
  exact hG ▸ hτ.trans_lt (Cardinal.lt_cof_ord_power hτ Cardinal.one_lt_two)

/-- No compact Hausdorff topological group $G$ has cardinality $\aleph_\omega$. -/
@[to_additive /-- No compact Hausdorff additive topological group $G$ has cardinality
$\aleph_\omega$. -/]
theorem cardinalMk_ne_aleph_omega_of_compact_group (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    #G ≠ Cardinal.aleph Ordinal.omega0 := fun hG ↦ by
  by_cases hinf : Infinite G
  · have hcof : Cardinal.aleph0 < (#G).ord.cof := aleph0_lt_cof_cardinalMk_of_compact_group G
    rw [hG, Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0,
      Ordinal.cof_omega0] at hcof
    exact lt_irrefl _ hcof
  · have : Finite G := not_infinite_iff_finite.mp hinf
    exact ((Cardinal.mk_lt_aleph0 G).trans (Cardinal.aleph0_lt_aleph_one.trans
      (Cardinal.aleph_lt_aleph.mpr Ordinal.one_lt_omega0))).ne hG

/-- No type $X$ of cardinality $\aleph_\omega$ admits a bijection onto a compact Hausdorff
topological group $G$ (in particular, no space of cardinality $\aleph_\omega$ condenses onto a
compact Hausdorff topological group). -/
@[to_additive /-- No type $X$ of cardinality $\aleph_\omega$ admits a bijection onto a compact
Hausdorff additive topological group $G$ (in particular, no space of cardinality $\aleph_\omega$
condenses onto a compact Hausdorff additive topological group). -/]
theorem not_bijective_compact_group_of_cardinalMk_eq_aleph_omega {X : Type u}
    (hX : #X = Cardinal.aleph Ordinal.omega0) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : X → G) : ¬ Function.Bijective f :=
  fun hbij ↦ cardinalMk_ne_aleph_omega_of_compact_group G
    ((Cardinal.mk_congr (Equiv.ofBijective f hbij)).symm.trans hX)

end CompactTopologicalGroups

section Witnesses

open Cardinal Set Topology

universe u

private lemma infinite_circle : Infinite Circle := by
  let u : ℕ → Circle := fun k ↦ Circle.exp (Real.pi / (2 : ℝ) ^ k)
  have hu_pow : ∀ k : ℕ, u k ^ (2 ^ k) = Circle.exp Real.pi := fun k ↦ by
    rw [← Circle.exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    exact mul_div_cancel₀ Real.pi (pow_ne_zero k two_ne_zero)
  have hexp_two_pi : Circle.exp (2 * Real.pi) = 1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  refine Infinite.of_injective u fun m n hEq ↦ ?_
  wlog hlt : m < n generalizing m n
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | rfl
    · exact (this n m hEq.symm hgt).symm
    · rfl
  have hm1 : u m ^ (2 ^ n) = 1 := by
    have hsplit : m + 1 + (n - (m + 1)) = n := Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
    calc
      u m ^ (2 ^ n) = (u m ^ (2 ^ (m + 1))) ^ (2 ^ (n - (m + 1))) := by
        rw [← pow_mul, ← pow_add, hsplit]
      _ = (Circle.exp (2 * Real.pi)) ^ (2 ^ (n - (m + 1))) := by
        congr 1
        rw [← Circle.exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ', mul_assoc]
        congr 1
        rw [mul_div_cancel₀ Real.pi (pow_ne_zero m two_ne_zero)]
      _ = 1 := by rw [hexp_two_pi, one_pow]
  have hn : u n ^ (2 ^ n) = 1 := hEq ▸ hm1
  exact False.elim (Circle.exp_pi_ne_one (hu_pow n ▸ hn))

/-- The multiplicative compact Lie group `Circle` ($S^1$) has topological weight $\aleph_0$. -/
theorem topologicalWeight_circle : topologicalWeight Circle = Cardinal.aleph0 := by
  have : Infinite Circle := infinite_circle
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis Circle
  exact le_antisymm
    ((topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hBcnt))
    (aleph0_le_topologicalWeight_of_compact_group Circle)

/-- Multiplicative compact-group witness for Comfort's theorem: `Circle` satisfies
$\#\mathrm{Circle} = \mathfrak{c}$. -/
theorem cardinalMk_circle : #Circle = (𝔠 : Cardinal.{0}) := by
  have : Infinite Circle := infinite_circle
  rw [cardinalMk_eq_two_power_topologicalWeight_of_compact_group Circle,
    topologicalWeight_circle, Cardinal.two_power_aleph0]

/-- The Cantor group $\mathbb{N} \to \mathrm{ZMod}\,2$ has topological weight $\aleph_0$. -/
theorem topologicalWeight_fun_nat_zmod_two :
    topologicalWeight (ℕ → ZMod 2) = Cardinal.aleph0 := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis (ℕ → ZMod 2)
  exact le_antisymm
    ((topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hBcnt))
    (aleph0_le_topologicalWeight_of_compact_addGroup (ℕ → ZMod 2))

/-- Additive compact-group witness for Comfort's theorem: the Cantor group
$\mathbb{N} \to \mathrm{ZMod}\,2$ satisfies $\#(\mathbb{N} \to \mathrm{ZMod}\,2) = \mathfrak{c}$. -/
theorem cardinalMk_fun_nat_zmod_two : #(ℕ → ZMod 2) = (𝔠 : Cardinal.{0}) := by
  rw [cardinalMk_eq_two_power_topologicalWeight_of_compact_addGroup (ℕ → ZMod 2),
    topologicalWeight_fun_nat_zmod_two, Cardinal.two_power_aleph0]

/-- The direct sum $\bigoplus_{\alpha < \mathrm{ord}(\aleph_\omega)} \mathrm{ZMod}\,2$ has
cardinality $\aleph_\omega$. -/
theorem cardinalMk_finsupp_aleph_omega_zmod_two :
    #((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) =
      Cardinal.aleph.{u} Ordinal.omega0 := by
  have hinf : Infinite (Cardinal.aleph.{u} Ordinal.omega0).ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_le_aleph Ordinal.omega0
  rw [Cardinal.mk_finsupp_lift_of_infinite, Cardinal.mk_ord_toType, Cardinal.lift_id']
  have h2 : Cardinal.lift.{u, 0} #(ZMod 2) ≤ Cardinal.aleph.{u} Ordinal.omega0 := by
    simpa using (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans
      (Cardinal.aleph0_le_aleph Ordinal.omega0)
  exact max_eq_left h2

/-- Equipped with the discrete topology `⊥`, the abelian group
$\bigoplus_{\alpha < \mathrm{ord}(\aleph_\omega)} \mathrm{ZMod}\,2$ is a locally compact Hausdorff
additive topological group. -/
theorem locallyCompact_t2_addGroup_finsupp_aleph_omega_zmod_two :
    @IsTopologicalAddGroup ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) ⊥ _ ∧
      @LocallyCompactSpace ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) ⊥ ∧
      @T2Space ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) ⊥ := by
  let A := (Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Sharpness and non-compactizability witness: the abelian group
$\bigoplus_{\alpha < \mathrm{ord}(\aleph_\omega)} \mathrm{ZMod}\,2$ of cardinality $\aleph_\omega$
admits no topology making it a compact Hausdorff additive topological group. -/
theorem not_exists_compact_t2_addGroup_finsupp_aleph_omega_zmod_two :
    ¬ ∃ τ : TopologicalSpace ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2),
      @IsTopologicalAddGroup ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) τ _ ∧
        @CompactSpace ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) τ ∧
        @T2Space ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) τ := by
  rintro ⟨τ, hgrp, hcomp, ht2⟩
  exact @cardinalMk_ne_aleph_omega_of_compact_addGroup
    ((Cardinal.aleph.{u} Ordinal.omega0).ord.ToType →₀ ZMod 2) _ τ hgrp hcomp ht2
    cardinalMk_finsupp_aleph_omega_zmod_two

/-- Sharpness witness for Čech–Pospíšil: the Alexandroff one-point compactification `OnePoint ℕ`
has global character $\chi(\mathrm{OnePoint}\,\mathbb{N}) = \aleph_0$. -/
theorem spaceCharacter_onePoint_nat_eq_aleph0 :
    spaceCharacter (OnePoint ℕ) = Cardinal.aleph0 := by
  have hnot_open : ¬ IsOpen ({OnePoint.infty} : Set (OnePoint ℕ)) := fun ho ↦ by
    have hcomp : IsCompact (((↑) : ℕ → OnePoint ℕ) ⁻¹' ({OnePoint.infty}ᶜ : Set (OnePoint ℕ))) :=
      ((OnePoint.isOpen_iff_of_mem rfl).mp ho).2
    have huniv : (((↑) : ℕ → OnePoint ℕ) ⁻¹' ({OnePoint.infty}ᶜ : Set (OnePoint ℕ))) =
        Set.univ := by ext n; simp
    exact Set.infinite_univ (huniv ▸ hcomp).finite_of_discrete
  have hle : spaceCharacter (OnePoint ℕ) ≤ Cardinal.aleph0 := by
    rw [spaceCharacter_def]
    refine ciSup_le' fun y ↦ ?_
    rcases (show y = OnePoint.infty ∨ ∃ n : ℕ, y = (n : OnePoint ℕ) from
      OnePoint.exists.mp ⟨y, rfl⟩) with rfl | ⟨n, rfl⟩
    · let B : Finset ℕ → Set (OnePoint ℕ) := fun s ↦ (((↑) : ℕ → OnePoint ℕ) '' (s : Set ℕ))ᶜ
      have hsub : Set.range B ⊆ openNhds OnePoint.infty := by
        rintro _ ⟨s, rfl⟩
        refine ⟨(OnePoint.isOpen_iff_of_mem (by simp [B])).mpr
          ⟨isClosed_discrete _, ?_⟩, by simp [B]⟩
        have hpre : (((↑) : ℕ → OnePoint ℕ) ⁻¹' B s)ᶜ = (s : Set ℕ) := by
          rw [← Set.preimage_compl, compl_compl, Set.preimage_image_eq _ OnePoint.coe_injective]
        exact hpre ▸ s.finite_toSet.isCompact
      have hbase : ∀ U ∈ openNhds OnePoint.infty, ∃ G ∈ Set.range B, G ⊆ U := by
        rintro U ⟨hUo, hinfU⟩
        have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' Uᶜ).Finite :=
          (((OnePoint.isOpen_iff_of_mem hinfU).mp hUo).2).finite_of_discrete
        refine ⟨B hfin.toFinset, ⟨hfin.toFinset, rfl⟩, fun z hz ↦ ?_⟩
        rcases (show z = OnePoint.infty ∨ ∃ m : ℕ, z = (m : OnePoint ℕ) from
          OnePoint.exists.mp ⟨z, rfl⟩) with rfl | ⟨m, rfl⟩
        · exact hinfU
        · exact by_contra fun hmU ↦ hz ⟨m, hfin.mem_toFinset.mpr hmU, rfl⟩
      exact (pointCharacter_le_of_isBase hsub hbase).trans
        (Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0)
    · have ho : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
        (OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _)
      exact (pointCharacter_le_of_isBase
        (fun _ hB ↦ Set.mem_singleton_iff.mp hB ▸ ⟨ho, rfl⟩)
        (fun V hV ↦ ⟨{(n : OnePoint ℕ)}, rfl, Set.singleton_subset_iff.mpr hV.2⟩)).trans
        ((Cardinal.mk_singleton _).trans_le Cardinal.one_le_aleph0)
  exact le_antisymm hle
    ((aleph0_le_pointCharacter_of_t1_not_isOpen_singleton hnot_open).trans
      (pointCharacter_le_spaceCharacter OnePoint.infty))

/-- Sharpness witness for Čech–Pospíšil: although $\chi(\mathrm{OnePoint}\,\mathbb{N}) = \aleph_0$,
its cardinality satisfies $\#(\mathrm{OnePoint}\,\mathbb{N}) = \aleph_0 < \mathfrak{c}$, showing
that $\forall x \in K,\; \kappa \le \chi(x, K)$ cannot be weakened to $\kappa \le \chi(K)$. -/
theorem cardinalMk_onePoint_nat_lt_continuum : #(OnePoint ℕ) < (𝔠 : Cardinal.{0}) := by
  have hcard : #(OnePoint ℕ) = Cardinal.aleph0 := by change #(Option ℕ) = Cardinal.aleph0; simp
  exact hcard ▸ Cardinal.two_power_aleph0 ▸ Cardinal.cantor Cardinal.aleph0

end Witnesses

end TopologicalSpace
