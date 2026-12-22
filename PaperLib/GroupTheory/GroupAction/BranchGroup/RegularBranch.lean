module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.RigidStabilizers
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar

/-!
# Level-Transitivity, Regular Branch Groups, and Binary Self-Similar Dichotomy

This module develops level-transitive and regular branch subgroups of rooted tree automorphism
groups `TreeAut X`, together with the binary self-similar finite-or-level-transitive dichotomy,
building on `PaperLib.GroupTheory.GroupAction.BranchGroup.RigidStabilizers` and
`PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar`:

1. **Level-transitivity and regular branch groups**:
   `ActsTransitivelyOnLevel`, `IsLevelTransitive`, the inductive $(n \to n + 1)$ transitivity
   criterion via `vertexStabilizerSectionSubgroup`, the first-level branching product isomorphism
   `branchingProductMulEquiv : branchingProduct K ≃* (X → K)`, `IsRegularBranchOver` and
   `IsRegularBranch`, closure of branching subgroups under `rigidLift`, infiniteness of
   level-transitive and regular branch groups over nontrivial alphabets, and positive/negative
   witnesses (`isRegularBranchOver_top`, `not_isRegularBranch_bot`).
2. **Self-similar level-stabilizer decomposition and binary dichotomy**:
   The $(k + m)$ section decomposition `IsSelfSimilar.mem_levelStabilizer_add_iff` and the binary
   self-similar dichotomy `IsSelfSimilar.finite_or_isLevelTransitive_of_card_eq_two`: every
   self-similar subgroup $G \le \mathrm{Aut}(X^*)$ over a finite $2$-element alphabet is either
   finite or level-transitive.

## Main declarations

- `TreeAut.ActsTransitivelyOnLevel`, `TreeAut.IsLevelTransitive`,
  `TreeAut.vertexStabilizerSectionSubgroup`, `TreeAut.actsTransitivelyOnLevel_succ_iff`,
  `TreeAut.branchingProduct`, `TreeAut.branchingProductMulEquiv`, `TreeAut.IsRegularBranchOver`,
  `TreeAut.IsRegularBranch`, `TreeAut.IsRegularBranchOver.rigidLift_mem`,
  `TreeAut.IsLevelTransitive.infinite`, `TreeAut.IsRegularBranchOver.infinite_left`,
  `TreeAut.IsRegularBranchOver.infinite_right`, `TreeAut.isRegularBranchOver_top`,
  `TreeAut.not_isRegularBranch_bot`, `TreeAut.IsSelfSimilar.mem_levelStabilizer_add_iff`,
  `TreeAut.IsSelfSimilar.finite_or_isLevelTransitive_of_card_eq_two`
-/

@[expose] public section

namespace TreeAut

/-! ### 1. Level-Transitivity, Inductive Transitivity, and Regular Branch Groups -/

section RegularBranchGroups

variable {X : Type*}

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ acts transitively on level $n$ if $G$ acts pretransitively
on length-$n$ words `List.Vector X n`. -/
def ActsTransitivelyOnLevel (G : Subgroup (TreeAut X)) (n : ℕ) : Prop :=
  MulAction.IsPretransitive G (List.Vector X n)

/-- Definitional unfolding of `ActsTransitivelyOnLevel G n`. -/
theorem actsTransitivelyOnLevel_def (G : Subgroup (TreeAut X)) (n : ℕ) :
    ActsTransitivelyOnLevel G n = MulAction.IsPretransitive G (List.Vector X n) := rfl

/-- `G` acts transitively on level `n` iff `G` acts pretransitively on `List.Vector X n`. -/
@[simp, grind =]
theorem actsTransitivelyOnLevel_iff {G : Subgroup (TreeAut X)} {n : ℕ} :
    ActsTransitivelyOnLevel G n ↔ MulAction.IsPretransitive G (List.Vector X n) := Iff.rfl

/-- `ActsTransitivelyOnLevel G n` holds if and only if $\pi_n(G)$ acts transitively on $X^n$. -/
theorem actsTransitivelyOnLevel_iff_map_levelHom (G : Subgroup (TreeAut X)) (n : ℕ) :
    ActsTransitivelyOnLevel G n ↔
      MulAction.IsPretransitive (G.map (levelHom n)) (List.Vector X n) := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgu⟩ := h.exists_smul_eq u v
    exact ⟨⟨levelHom n g, g, hg, rfl⟩, hgu⟩
  · obtain ⟨⟨_, g, hg, rfl⟩, hgu⟩ := h.exists_smul_eq u v
    exact ⟨⟨g, hg⟩, hgu⟩

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ acts transitively on level $1$ if and only if its
first-level permutation image $\sigma(G) \le \mathrm{Sym}(X)$ acts transitively on $X$. -/
theorem actsTransitivelyOnLevel_one_iff_map_firstLevelHom (G : Subgroup (TreeAut X)) :
    ActsTransitivelyOnLevel G 1 ↔ MulAction.IsPretransitive (G.map firstLevelHom) X := by
  have hsmul : ∀ (g : TreeAut X) (x : X),
      g • List.Vector.singletonEquiv x = List.Vector.singletonEquiv (g.firstLevelPerm x) :=
    fun g x ↦ List.Vector.eq _ _ (by
      rw [smul_vector_toList, List.Vector.toList_singletonEquiv,
        List.Vector.toList_singletonEquiv, apply_singleton])
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgx⟩ := h.exists_smul_eq
      (List.Vector.singletonEquiv x) (List.Vector.singletonEquiv y)
    have hxy : g.firstLevelPerm x = y :=
      List.Vector.singletonEquiv.injective ((hsmul g x).symm.trans hgx)
    exact ⟨⟨firstLevelHom g, g, hg, rfl⟩, hxy⟩
  · obtain ⟨x, rfl⟩ := List.Vector.singletonEquiv.surjective u
    obtain ⟨y, rfl⟩ := List.Vector.singletonEquiv.surjective v
    obtain ⟨⟨_, g, hg, rfl⟩, hxy⟩ := h.exists_smul_eq x y
    exact ⟨⟨g, hg⟩, (hsmul g x).trans (congrArg List.Vector.singletonEquiv hxy)⟩

/-- Every subgroup $G \le \mathrm{Aut}(X^*)$ acts transitively on level $0$. -/
theorem actsTransitivelyOnLevel_zero (G : Subgroup (TreeAut X)) :
    ActsTransitivelyOnLevel G 0 :=
  ⟨fun _ _ ↦ ⟨1, List.Vector.eq_of_length_zero rfl _ _⟩⟩

/-- Level transitivity at level `n` is monotone in the subgroup `G`. -/
theorem ActsTransitivelyOnLevel.mono {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) {n : ℕ}
    (hG : ActsTransitivelyOnLevel G n) : ActsTransitivelyOnLevel H n :=
  ⟨fun u v ↦ by
    obtain ⟨⟨g, hg⟩, hgu⟩ := hG.exists_smul_eq u v
    exact ⟨⟨g, hGH hg⟩, hgu⟩⟩

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is level-transitive if it acts transitively on $X^n$ for
every $n \in \mathbb{N}$. -/
def IsLevelTransitive (G : Subgroup (TreeAut X)) : Prop :=
  ∀ n : ℕ, ActsTransitivelyOnLevel G n

/-- Definitional unfolding of `IsLevelTransitive G`. -/
theorem isLevelTransitive_def (G : Subgroup (TreeAut X)) :
    IsLevelTransitive G = ∀ n : ℕ, ActsTransitivelyOnLevel G n := rfl

/-- `G` is level-transitive iff it acts transitively on every level `n : ℕ`. -/
@[grind =]
theorem isLevelTransitive_iff {G : Subgroup (TreeAut X)} :
    IsLevelTransitive G ↔ ∀ n : ℕ, ActsTransitivelyOnLevel G n := Iff.rfl

/-- An automorphism $g \in \mathrm{Aut}(X^*)$ is spherically transitive if and only if the cyclic
subgroup $\langle g \rangle$ is level-transitive. -/
theorem isLevelTransitive_zpowers_iff {g : TreeAut X} :
    IsLevelTransitive (Subgroup.zpowers g) ↔ g.IsSphericallyTransitive := Iff.rfl

/-- The cyclic subgroup generated by a spherically transitive automorphism is
level-transitive. -/
theorem IsSphericallyTransitive.isLevelTransitive_zpowers {g : TreeAut X}
    (hg : g.IsSphericallyTransitive) : IsLevelTransitive (Subgroup.zpowers g) := hg

/-- Subgroup $\{g|_v \mid g \in \mathrm{St}_G(v)\} \le \mathrm{Aut}(X^*)$ of vertex sections of
elements in the vertex stabilizer $\mathrm{St}_G(v)$. -/
def vertexStabilizerSectionSubgroup (G : Subgroup (TreeAut X)) (v : List X) :
    Subgroup (TreeAut X) :=
  ((vertexStabilizerRestrictHom v).comp
    (Subgroup.inclusion (vertexStabilizer_mono (le_top : G ≤ ⊤) v))).range

/-- Membership characterization for `vertexStabilizerSectionSubgroup G v`. -/
@[simp, grind =]
theorem mem_vertexStabilizerSectionSubgroup_iff {G : Subgroup (TreeAut X)} {v : List X}
    {h : TreeAut X} :
    h ∈ vertexStabilizerSectionSubgroup G v ↔
      ∃ g ∈ vertexStabilizer G v, g.restrict v = h :=
  ⟨fun ⟨⟨g, hg⟩, hgh⟩ ↦ ⟨g, hg, hgh⟩, fun ⟨g, hg, hgh⟩ ↦ ⟨⟨g, hg⟩, hgh⟩⟩

/-- Inductive level-transitivity criterion: for $n \in \mathbb{N}$ and $v \in X^n$, if $G$ acts
transitively on $X^n$, then $G$ acts transitively on $X^{n+1}$ if and only if
$\{g|_v \mid g \in \mathrm{St}_G(v)\}$ acts transitively on $X^1$. -/
theorem actsTransitivelyOnLevel_succ_iff {G : Subgroup (TreeAut X)} {n : ℕ}
    (hn : ActsTransitivelyOnLevel G n) (v : List.Vector X n) :
    ActsTransitivelyOnLevel G (n + 1) ↔
      ActsTransitivelyOnLevel (vertexStabilizerSectionSubgroup G v.toList) 1 := by
  refine ⟨fun hsucc ↦ ⟨fun t₁ t₂ ↦ ?_⟩, fun hsec ↦ ⟨fun w₁ w₂ ↦ ?_⟩⟩
  · let u₁ : List.Vector X (n + 1) :=
      ⟨v.toList ++ t₁.toList, by rw [List.length_append, v.toList_length, t₁.toList_length]⟩
    let u₂ : List.Vector X (n + 1) :=
      ⟨v.toList ++ t₂.toList, by rw [List.length_append, v.toList_length, t₂.toList_length]⟩
    obtain ⟨⟨g, hgG⟩, hgu⟩ := hsucc.exists_smul_eq u₁ u₂
    have hlist : g (v.toList ++ t₁.toList) = v.toList ++ t₂.toList :=
      congrArg List.Vector.toList hgu
    rw [apply_append] at hlist
    have hgv : g v.toList = v.toList := by
      have htake := congrArg (List.take n) hlist
      rwa [List.take_left' (by rw [length_apply, v.toList_length]),
        List.take_left' v.toList_length] at htake
    rw [hgv] at hlist
    have ht : g.restrict v.toList t₁.toList = t₂.toList := List.append_cancel_left hlist
    exact ⟨⟨g.restrict v.toList, mem_vertexStabilizerSectionSubgroup_iff.mpr
      ⟨g, ⟨hgG, hgv⟩, rfl⟩⟩, List.Vector.eq _ _ ht⟩
  · let u₁ : List.Vector X n := ⟨w₁.toList.take n,
      by rw [List.length_take, w₁.toList_length]; omega⟩
    let t₁ : List.Vector X 1 := ⟨w₁.toList.drop n,
      by rw [List.length_drop, w₁.toList_length]; omega⟩
    let u₂ : List.Vector X n := ⟨w₂.toList.take n,
      by rw [List.length_take, w₂.toList_length]; omega⟩
    let t₂ : List.Vector X 1 := ⟨w₂.toList.drop n,
      by rw [List.length_drop, w₂.toList_length]; omega⟩
    have hw₁ : w₁.toList = u₁.toList ++ t₁.toList := (List.take_append_drop n w₁.toList).symm
    have hw₂ : w₂.toList = u₂.toList ++ t₂.toList := (List.take_append_drop n w₂.toList).symm
    obtain ⟨⟨g₁, hg₁G⟩, hg₁u⟩ := hn.exists_smul_eq u₁ v
    obtain ⟨⟨g₂, hg₂G⟩, hg₂v⟩ := hn.exists_smul_eq v u₂
    have hg₁_list : g₁ u₁.toList = v.toList := congrArg List.Vector.toList hg₁u
    have hg₂_list : g₂ v.toList = u₂.toList := congrArg List.Vector.toList hg₂v
    let t₁' : List.Vector X 1 := (g₁.restrict u₁.toList) • t₁
    let t₂' : List.Vector X 1 := (g₂.restrict v.toList)⁻¹ • t₂
    obtain ⟨⟨_, hs_mem⟩, hst⟩ := hsec.exists_smul_eq t₁' t₂'
    obtain ⟨s, ⟨hsG, hsv⟩, rfl⟩ := mem_vertexStabilizerSectionSubgroup_iff.mp hs_mem
    have hst_list : s.restrict v.toList t₁'.toList = t₂'.toList :=
      congrArg List.Vector.toList hst
    refine ⟨⟨g₂ * s * g₁, G.mul_mem (G.mul_mem hg₂G hsG) hg₁G⟩, List.Vector.eq _ _ ?_⟩
    change (g₂ * s * g₁) w₁.toList = w₂.toList
    have ht₁' : g₁.restrict u₁.toList t₁.toList = t₁'.toList := rfl
    have ht₂' : g₂.restrict v.toList t₂'.toList = t₂.toList := apply_inv_self _ t₂.toList
    rw [hw₁, hw₂, mul_apply, mul_apply, apply_append, hg₁_list, ht₁', apply_append, hsv,
      hst_list, apply_append, hg₂_list, ht₂']

/-- Inductive level-transitivity criterion in terms of the first-level action on $X$: if $G$ acts
transitively on $X^n$, then $G$ acts transitively on $X^{n+1}$ if and only if
$\{\sigma_{g|_v} \mid g \in \mathrm{St}_G(v)\}$ acts transitively on $X$. -/
theorem actsTransitivelyOnLevel_succ_iff_firstLevelHom {G : Subgroup (TreeAut X)} {n : ℕ}
    (hn : ActsTransitivelyOnLevel G n) (v : List.Vector X n) :
    ActsTransitivelyOnLevel G (n + 1) ↔
      MulAction.IsPretransitive
        ((vertexStabilizerSectionSubgroup G v.toList).map firstLevelHom) X :=
  (actsTransitivelyOnLevel_succ_iff hn v).trans
    (actsTransitivelyOnLevel_one_iff_map_firstLevelHom _)

/-- First-level branching product $\psi_1^{-1}(K^X) := \{g \in \mathrm{St}_{\mathrm{Aut}(X^*)}(1)
\mid \forall x \in X,\; g|_x \in K\} \le \mathrm{Aut}(X^*)$. -/
def branchingProduct (K : Subgroup (TreeAut X)) : Subgroup (TreeAut X) where
  carrier := {g | g ∈ levelStabilizer ⊤ 1 ∧ ∀ x : X, g.restrictLetter x ∈ K}
  one_mem' := ⟨Subgroup.one_mem _, fun x ↦ by rw [one_restrictLetter]; exact K.one_mem⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨Subgroup.mul_mem _ hg₁.1 hg₂.1, fun x ↦ by
    have hσ₂ : g₂.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp hg₂.1).2
    rw [restrictLetter_mul, hσ₂, Equiv.Perm.one_apply]
    exact K.mul_mem (hg₁.2 x) (hg₂.2 x)⟩
  inv_mem' {g} hg := ⟨Subgroup.inv_mem _ hg.1, fun x ↦ by
    rw [restrictLetter_inv]
    exact K.inv_mem (hg.2 _)⟩

/-- Definitional unfolding of the carrier of `branchingProduct K`. -/
theorem branchingProduct_def (K : Subgroup (TreeAut X)) :
    (branchingProduct K : Set (TreeAut X)) =
      {g | g ∈ levelStabilizer ⊤ 1 ∧ ∀ x : X, g.restrictLetter x ∈ K} := rfl

/-- An element `g` lies in `branchingProduct K` iff it fixes level `1` and every first-level
section `g.restrictLetter x` belongs to `K`. -/
@[simp, grind =]
theorem mem_branchingProduct_iff {K : Subgroup (TreeAut X)} {g : TreeAut X} :
    g ∈ branchingProduct K ↔ g ∈ levelStabilizer ⊤ 1 ∧ ∀ x : X, g.restrictLetter x ∈ K := Iff.rfl

/-- An element `g` lies in `branchingProduct K` iff `g.firstLevelPerm = 1` and every
first-level section belongs to `K`. -/
theorem mem_branchingProduct_iff_firstLevelPerm {K : Subgroup (TreeAut X)} {g : TreeAut X} :
    g ∈ branchingProduct K ↔ g.firstLevelPerm = 1 ∧ ∀ x : X, g.restrictLetter x ∈ K := by
  rw [mem_branchingProduct_iff, mem_levelStabilizer_one_iff, and_iff_right (Subgroup.mem_top g)]

/-- The branching product of `K` is contained in the first-level stabilizer. -/
theorem branchingProduct_le_levelStabilizer_one (K : Subgroup (TreeAut X)) :
    branchingProduct K ≤ levelStabilizer ⊤ 1 := fun _ hg ↦ hg.1

/-- The branching product of `⊤` equals the first-level stabilizer `levelStabilizer ⊤ 1`. -/
@[simp, grind =]
theorem branchingProduct_top :
    branchingProduct (⊤ : Subgroup (TreeAut X)) = levelStabilizer ⊤ 1 := by
  ext g; simp

/-- Canonical group isomorphism $\psi_1^{-1}(K^X) \xrightarrow{\sim} K^X$ sending
$g \mapsto (x \mapsto g|_x)$. -/
def branchingProductMulEquiv (K : Subgroup (TreeAut X)) :
    branchingProduct K ≃* (X → K) where
  toFun g x := ⟨g.val.restrictLetter x, g.property.2 x⟩
  invFun f := ⟨wreathMk 1 (fun x ↦ (f x).val),
    mem_branchingProduct_iff_firstLevelPerm.mpr
      ⟨firstLevelPerm_wreathMk _ _, fun x ↦ by rw [restrictLetter_wreathMk]; exact (f x).property⟩⟩
  left_inv g := Subtype.ext <| by
    have h1 : g.val.firstLevelPerm = 1 :=
      (mem_branchingProduct_iff_firstLevelPerm.mp g.property).1
    conv_rhs => rw [← wreathMk_firstLevelPerm_restrictLetter g.val, h1]
  right_inv f := funext fun x ↦ Subtype.ext (restrictLetter_wreathMk 1 (fun y ↦ (f y).val) x)
  map_mul' g₁ g₂ := funext fun x ↦ Subtype.ext <| by
    have h2 : g₂.val.firstLevelPerm = 1 :=
      (mem_branchingProduct_iff_firstLevelPerm.mp g₂.property).1
    change (g₁.val * g₂.val).restrictLetter x = g₁.val.restrictLetter x * g₂.val.restrictLetter x
    rw [restrictLetter_mul, h2, Equiv.Perm.one_apply]

/-- Forward evaluation of `branchingProductMulEquiv K` at coordinate `x`. -/
@[simp, grind =]
theorem branchingProductMulEquiv_apply_coe (K : Subgroup (TreeAut X)) (g : branchingProduct K)
    (x : X) : ((branchingProductMulEquiv K g x : K) : TreeAut X) = g.val.restrictLetter x := rfl

/-- Inverse evaluation of `branchingProductMulEquiv K` builds a wreath product element with
trivial first-level permutation. -/
@[simp, grind =]
theorem branchingProductMulEquiv_symm_apply_coe (K : Subgroup (TreeAut X)) (f : X → K) :
    ((branchingProductMulEquiv K).symm f : TreeAut X) = wreathMk 1 (fun x ↦ (f x).val) := rfl

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is a regular branch group over $K \le \mathrm{Aut}(X^*)$
if $G$ is level-transitive, $K \le G$ is normal inside $G$ of finite relative index
$[G : K] \ne 0$, and $\psi_1^{-1}(K^X) \le K$ with finite relative index
$[K : \psi_1^{-1}(K^X)] \ne 0$. -/
def IsRegularBranchOver (G K : Subgroup (TreeAut X)) : Prop :=
  IsLevelTransitive G ∧ K ≤ G ∧ (K.subgroupOf G).Normal ∧ K.relIndex G ≠ 0 ∧
    branchingProduct K ≤ K ∧ (branchingProduct K).relIndex K ≠ 0

/-- Definitional unfolding of `IsRegularBranchOver G K`. -/
theorem isRegularBranchOver_def (G K : Subgroup (TreeAut X)) :
    IsRegularBranchOver G K =
      (IsLevelTransitive G ∧ K ≤ G ∧ (K.subgroupOf G).Normal ∧ K.relIndex G ≠ 0 ∧
        branchingProduct K ≤ K ∧ (branchingProduct K).relIndex K ≠ 0) := rfl

/-- Characterization of `IsRegularBranchOver G K` as level-transitivity of `G`, finite-index
normality of `K` in `G`, and finite-index inclusion `branchingProduct K ≤ K`. -/
@[grind =]
theorem isRegularBranchOver_iff {G K : Subgroup (TreeAut X)} :
    IsRegularBranchOver G K ↔
      IsLevelTransitive G ∧ K ≤ G ∧ (K.subgroupOf G).Normal ∧ K.relIndex G ≠ 0 ∧
        branchingProduct K ≤ K ∧ (branchingProduct K).relIndex K ≠ 0 := Iff.rfl

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is a regular branch group if it is regular branch over
some subgroup $K \le G$. -/
def IsRegularBranch (G : Subgroup (TreeAut X)) : Prop :=
  ∃ K : Subgroup (TreeAut X), IsRegularBranchOver G K

/-- Definitional unfolding of `IsRegularBranch G`. -/
theorem isRegularBranch_def (G : Subgroup (TreeAut X)) :
    IsRegularBranch G = ∃ K : Subgroup (TreeAut X), IsRegularBranchOver G K := rfl

/-- `G` is regular branch iff there exists `K` such that `IsRegularBranchOver G K`. -/
@[grind =]
theorem isRegularBranch_iff {G : Subgroup (TreeAut X)} :
    IsRegularBranch G ↔ ∃ K : Subgroup (TreeAut X), IsRegularBranchOver G K := Iff.rfl

/-- A group regular branch over `K` is level-transitive. -/
theorem IsRegularBranchOver.isLevelTransitive {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : IsLevelTransitive G := h.1

/-- The branching subgroup `K` is contained in `G`. -/
theorem IsRegularBranchOver.le {G K : Subgroup (TreeAut X)} (h : IsRegularBranchOver G K) :
    K ≤ G := h.2.1

/-- The branching subgroup `K` is normal in `G`. -/
theorem IsRegularBranchOver.normal_subgroupOf {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : (K.subgroupOf G).Normal := h.2.2.1

/-- The branching subgroup `K` has finite relative index in `G`. -/
theorem IsRegularBranchOver.relIndex_ne_zero {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : K.relIndex G ≠ 0 := h.2.2.2.1

/-- `K.subgroupOf G` has finite index in `G`. -/
theorem IsRegularBranchOver.finiteIndex_subgroupOf {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : (K.subgroupOf G).FiniteIndex := ⟨h.relIndex_ne_zero⟩

/-- The branching product `branchingProduct K` is contained in `K`. -/
theorem IsRegularBranchOver.branchingProduct_le {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : branchingProduct K ≤ K := h.2.2.2.2.1

/-- The branching product `branchingProduct K` has finite relative index in `K`. -/
theorem IsRegularBranchOver.relIndex_branchingProduct_ne_zero {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : (branchingProduct K).relIndex K ≠ 0 := h.2.2.2.2.2

/-- Witnessing `IsRegularBranchOver G K` implies `IsRegularBranch G`. -/
theorem IsRegularBranchOver.isRegularBranch {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : IsRegularBranch G := ⟨K, h⟩

/-- If $\psi_1^{-1}(K^X) \le K$, then $K$ is closed under canonical rigid lifts $\iota_v$ at all
vertices $v \in X^*$. -/
theorem rigidLift_mem_of_branchingProduct_le {K : Subgroup (TreeAut X)}
    (hK : branchingProduct K ≤ K) (v : List X) {k : TreeAut X} (hk : k ∈ K) :
    rigidLift v k ∈ K := by
  have hsingle : ∀ (x : X) {k' : TreeAut X}, k' ∈ K → rigidLift [x] k' ∈ K := fun x {k'} hk' ↦ by
    apply hK
    rw [mem_branchingProduct_iff_firstLevelPerm]
    refine ⟨Equiv.ext fun y ↦ ?_, fun y ↦ ?_⟩
    · classical
      by_cases hy : y = x
      · subst hy
        have h1 := apply_singleton (rigidLift [y] k') y
        rw [rigidLift_apply_self, List.singleton_inj] at h1
        exact h1.symm
      · have hnot : ¬ [x] <+: [y] := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
        have h1 := apply_singleton (rigidLift [x] k') y
        rw [rigidLift_apply_of_not_prefix hnot, List.singleton_inj] at h1
        exact h1.symm
    · classical
      by_cases hy : y = x
      · subst hy
        rw [restrictLetter_def, restrict_rigidLift_self]
        exact hk'
      · rw [restrictLetter_def]
        have htriv : (rigidLift [x] k').restrict [y] = 1 := by
          refine ((eq_restrict_iff (rigidLift [x] k') [y]).mpr fun w ↦ ?_).symm
          have hnot_yw : ¬ [x] <+: [y] ++ w := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
          have hnot_y : ¬ [x] <+: [y] := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
          rw [rigidLift_apply_of_not_prefix hnot_yw, rigidLift_apply_of_not_prefix hnot_y,
            one_apply]
        rw [htriv]
        exact K.one_mem
  induction v generalizing k with
  | nil => simpa using hk
  | cons x v ih =>
    rw [← List.singleton_append, rigidLift_append_apply]
    exact hsingle x (ih hk)

/-- If $G$ is regular branch over $K$, then $\iota_v(k) \in K$ for all $v \in X^*$ and $k \in K$. -/
theorem IsRegularBranchOver.rigidLift_mem {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) (v : List X) {k : TreeAut X} (hk : k ∈ K) :
    rigidLift v k ∈ K :=
  rigidLift_mem_of_branchingProduct_le h.branchingProduct_le v hk

/-- If $G$ is regular branch over $K$, then $K \le S_K(v)$ for all $v \in X^*$. -/
theorem IsRegularBranchOver.le_rigidSectionSubgroup {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) (v : List X) : K ≤ rigidSectionSubgroup K v := by
  rw [rigidSectionSubgroup_eq_comap]
  exact fun _ hk ↦ h.rigidLift_mem v hk

/-- Over any nontrivial alphabet $X$, every level-transitive subgroup $G \le \mathrm{Aut}(X^*)$ is
infinite. -/
theorem IsLevelTransitive.infinite [Nontrivial X] {G : Subgroup (TreeAut X)}
    (hG : IsLevelTransitive G) : Infinite G := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  have hsurj₁ : Function.Surjective
      (fun g : G ↦ List.Vector.singletonEquiv.symm (g • List.Vector.singletonEquiv x₀)) :=
    fun x ↦ by
      obtain ⟨g, hg⟩ := (hG 1).exists_smul_eq
        (List.Vector.singletonEquiv x₀) (List.Vector.singletonEquiv x)
      exact ⟨g, by dsimp; rw [hg, List.Vector.singletonEquiv.symm_apply_apply]⟩
  have hXfin : Finite X := Finite.of_surjective _ hsurj₁
  cases nonempty_fintype X
  have hcardX : 2 ≤ Nat.card X := Finite.one_lt_card
  set m := Nat.card G
  let u₀ : List.Vector X m := ⟨List.replicate m x₀, List.length_replicate⟩
  have hsurj_m : Function.Surjective (fun g : G ↦ g • u₀) :=
    fun v ↦ (hG m).exists_smul_eq u₀ v
  have hle : Nat.card (List.Vector X m) ≤ m := Nat.card_le_card_of_surjective _ hsurj_m
  rw [Nat.card_eq_fintype_card, card_vector, ← Nat.card_eq_fintype_card] at hle
  exact Nat.not_lt.mpr (le_trans (Nat.pow_le_pow_left hcardX m) hle) Nat.lt_two_pow_self

/-- Whenever `2 ≤ Nat.card X` (so $X$ is finite with $|X| \ge 2$), every level-transitive
subgroup $G \le \mathrm{Aut}(X^*)$ is infinite. -/
theorem IsLevelTransitive.infinite_of_two_le_card (hX : 2 ≤ Nat.card X)
    {G : Subgroup (TreeAut X)} (hG : IsLevelTransitive G) : Infinite G := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX
  exact hG.infinite

/-- Over a nontrivial alphabet $X$, every regular branch group $G$ over $K$ is infinite. -/
theorem IsRegularBranchOver.infinite_left [Nontrivial X] {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : Infinite G :=
  h.isLevelTransitive.infinite

/-- Over a nontrivial alphabet $X$, the branching subgroup $K$ of any regular branch group $G$
over $K$ is infinite. -/
theorem IsRegularBranchOver.infinite_right [Nontrivial X] {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : Infinite K := by
  by_contra hfinK
  rw [not_infinite_iff_finite] at hfinK
  have hfin_sub : Finite (K.subgroupOf G) :=
    Finite.of_equiv K (Subgroup.subgroupOfEquivOfLe h.le).toEquiv.symm
  have := h.finiteIndex_subgroupOf
  have hfinG : Finite G :=
    (Subgroup.finite_iff_finite_and_finiteIndex (K.subgroupOf G)).mpr ⟨hfin_sub, inferInstance⟩
  exact h.infinite_left.false

/-- Whenever `2 ≤ Nat.card X` (so $X$ is finite with $|X| \ge 2$), both $G$ and $K$ are infinite
whenever $G$ is regular branch over $K$. -/
theorem IsRegularBranchOver.infinite_of_two_le_card (hX : 2 ≤ Nat.card X)
    {G K : Subgroup (TreeAut X)} (h : IsRegularBranchOver G K) : Infinite G ∧ Infinite K := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX
  exact ⟨h.infinite_left, h.infinite_right⟩

/-- Over a nontrivial alphabet $X$, every regular branch group is infinite. -/
theorem IsRegularBranch.infinite [Nontrivial X] {G : Subgroup (TreeAut X)}
    (h : IsRegularBranch G) : Infinite G := by
  obtain ⟨_, hK⟩ := h
  exact hK.infinite_left

/-- The full automorphism group $\mathrm{Aut}(X^*)$ acts transitively on every level $X^n$. -/
theorem actsTransitivelyOnLevel_top (n : ℕ) :
    ActsTransitivelyOnLevel (⊤ : Subgroup (TreeAut X)) n := by
  induction n with
  | zero => exact actsTransitivelyOnLevel_zero ⊤
  | succ n ih =>
    refine ⟨fun u v ↦ ?_⟩
    classical
    obtain ⟨x, u', rfl⟩ := List.Vector.exists_eq_cons u
    obtain ⟨y, v', rfl⟩ := List.Vector.exists_eq_cons v
    obtain ⟨⟨g', _⟩, hg'⟩ := ih.exists_smul_eq u' v'
    let g : TreeAut X := wreathMk (Equiv.swap x y) (fun _ ↦ g')
    refine ⟨⟨g, Subgroup.mem_top g⟩, List.Vector.eq _ _ ?_⟩
    have hg'_list : g' u'.toList = v'.toList := congrArg List.Vector.toList hg'
    change wreathMk (Equiv.swap x y) (fun _ ↦ g') (x :: u'.toList) = y :: v'.toList
    rw [wreathMk_cons, Equiv.swap_apply_left, hg'_list]

/-- The full automorphism group $\mathrm{Aut}(X^*)$ is level-transitive over any alphabet $X$. -/
theorem isLevelTransitive_top : IsLevelTransitive (⊤ : Subgroup (TreeAut X)) :=
  actsTransitivelyOnLevel_top

/-- Over a finite alphabet $X$, $\mathrm{Aut}(X^*)$ is a regular branch group over itself. -/
theorem isRegularBranchOver_top [Finite X] :
    IsRegularBranchOver (⊤ : Subgroup (TreeAut X)) ⊤ := by
  refine ⟨isLevelTransitive_top, le_rfl, inferInstance, by simp, le_top, ?_⟩
  rw [branchingProduct_top, Subgroup.relIndex_top_right]
  exact Subgroup.index_ne_zero

/-- Over a finite alphabet $X$, $\mathrm{Aut}(X^*)$ is a regular branch group. -/
theorem isRegularBranch_top [Finite X] : IsRegularBranch (⊤ : Subgroup (TreeAut X)) :=
  isRegularBranchOver_top.isRegularBranch

/-- Over a nontrivial alphabet $X$, the trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ does not act
transitively on level $1$. -/
theorem not_actsTransitivelyOnLevel_bot_one [Nontrivial X] :
    ¬ ActsTransitivelyOnLevel (⊥ : Subgroup (TreeAut X)) 1 := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨⟨g, hg⟩, hgx⟩ := h.exists_smul_eq
    (List.Vector.singletonEquiv x) (List.Vector.singletonEquiv y)
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact hxy (List.Vector.singletonEquiv.injective hgx)

/-- Over a nontrivial alphabet $X$, the trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ is not
level-transitive. -/
theorem not_isLevelTransitive_bot [Nontrivial X] :
    ¬ IsLevelTransitive (⊥ : Subgroup (TreeAut X)) :=
  fun h ↦ not_actsTransitivelyOnLevel_bot_one (h 1)

/-- Over a nontrivial alphabet $X$, the trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ is not a
regular branch group. -/
theorem not_isRegularBranch_bot [Nontrivial X] :
    ¬ IsRegularBranch (⊥ : Subgroup (TreeAut X)) :=
  fun ⟨_, hK⟩ ↦ not_isLevelTransitive_bot hK.isLevelTransitive

end RegularBranchGroups

/-! ### 2. Binary Self-Similar Dichotomy -/

section BinarySelfSimilarDichotomy

variable {X : Type*}

/-- Section decomposition of $\mathrm{St}_G(k + m)$ for a self-similar subgroup $G$. -/
theorem IsSelfSimilar.mem_levelStabilizer_add_iff {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (k m : ℕ) {g : TreeAut X} :
    g ∈ levelStabilizer G (k + m) ↔
      g ∈ levelStabilizer G k ∧
        ∀ v : List.Vector X k, g.restrict v.toList ∈ levelStabilizer G m := by
  refine ⟨fun hg ↦ ?_, fun ⟨hgk, hsec⟩ ↦ ?_⟩
  · have htop := (mem_levelStabilizer_top_add_iff k m g).mp ⟨Subgroup.mem_top g, hg.2⟩
    exact ⟨⟨hg.1, htop.1.2⟩,
      fun v ↦ ⟨(isSelfSimilar_iff.mp hG) g hg.1 v.toList, (htop.2 v).2⟩⟩
  · exact ⟨hgk.1, ((mem_levelStabilizer_top_add_iff k m g).mpr
      ⟨⟨Subgroup.mem_top g, hgk.2⟩, fun v ↦ ⟨Subgroup.mem_top _, (hsec v).2⟩⟩).2⟩

private theorem le_levelStabilizer_one_of_card_eq_two_of_not_actsTransitivelyOnLevel
    (hX : Nat.card X = 2) {H : Subgroup (TreeAut X)} (hH : ¬ ActsTransitivelyOnLevel H 1) :
    H ≤ levelStabilizer ⊤ 1 := by
  have hcard1 : Nat.card (List.Vector X 1) = 2 :=
    (Nat.card_congr List.Vector.singletonEquiv.symm).trans hX
  obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.mp hcard1
  have hmem_ab : ∀ z : List.Vector X 1, z = a ∨ z = b := fun z ↦ by
    have hz : z ∈ ({a, b} : Set (List.Vector X 1)) := huniv.symm ▸ Set.mem_univ z
    simpa using hz
  have hfix_a : ∀ h ∈ H, h • a = a := fun h hh ↦ by
    rcases hmem_ab (h • a) with ha | hb
    · exact ha
    · exfalso
      apply hH
      refine ⟨fun u w ↦ ?_⟩
      rcases hmem_ab u with hu | hu <;> rcases hmem_ab w with hw | hw <;> rw [hu, hw]
      · exact ⟨1, one_smul _ a⟩
      · exact ⟨⟨h, hh⟩, hb⟩
      · exact ⟨⟨h⁻¹, H.inv_mem hh⟩, by change h⁻¹ • b = a; rw [← hb, inv_smul_smul]⟩
      · exact ⟨1, one_smul _ b⟩
  intro h hh
  rw [mem_levelStabilizer_top_iff_levelHom]
  refine Equiv.ext fun z ↦ ?_
  rcases hmem_ab z with hz | hz <;> rw [hz]
  · exact hfix_a h hh
  · rcases hmem_ab (h • b) with hb_a | hb_b
    · exfalso
      have heq : h • b = h • a := hb_a.trans (hfix_a h hh).symm
      exact hab (MulAction.injective h heq).symm
    · exact hb_b

/-- Binary self-similar dichotomy: over a finite $2$-element alphabet $X$, every self-similar
subgroup $G \le \mathrm{Aut}(X^*)$ is either finite or level-transitive. -/
theorem IsSelfSimilar.finite_or_isLevelTransitive_of_card_eq_two [Finite X] (hX : Nat.card X = 2)
    {G : Subgroup (TreeAut X)} (hG : IsSelfSimilar G) :
    Finite G ∨ IsLevelTransitive G := by
  classical
  rw [or_iff_not_imp_right]
  intro hnot
  rw [isLevelTransitive_iff] at hnot
  push Not at hnot
  let n₀ := Nat.find hnot
  have hn₀_not : ¬ ActsTransitivelyOnLevel G n₀ := Nat.find_spec hnot
  have hn₀_ne : n₀ ≠ 0 := fun h0 ↦ hn₀_not (h0 ▸ actsTransitivelyOnLevel_zero G)
  obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne
  have hn_trans : ActsTransitivelyOnLevel G n :=
    of_not_not (Nat.find_min hnot (by omega))
  have hsucc_not : ¬ ActsTransitivelyOnLevel G (n + 1) := by
    rw [hn_eq, Nat.succ_eq_add_one] at hn₀_not; exact hn₀_not
  have hstep1 : levelStabilizer G n = levelStabilizer G (n + 1) := by
    refine le_antisymm (fun g hg ↦ ⟨hg.1, ?_⟩) (levelStabilizer_antitone G (Nat.le_succ n))
    refine ((mem_levelStabilizer_top_add_iff n 1 g).mpr
      ⟨⟨Subgroup.mem_top g, hg.2⟩, fun v ↦ ?_⟩).2
    have hsec_not : ¬ ActsTransitivelyOnLevel (vertexStabilizerSectionSubgroup G v.toList) 1 :=
      mt (actsTransitivelyOnLevel_succ_iff hn_trans v).mpr hsucc_not
    have hle := le_levelStabilizer_one_of_card_eq_two_of_not_actsTransitivelyOnLevel hX hsec_not
    have hgv : g ∈ vertexStabilizer G v.toList :=
      levelStabilizer_le_vertexStabilizer_of_length_le G v.toList_length.le hg
    exact hle (mem_vertexStabilizerSectionSubgroup_iff.mpr ⟨g, hgv, rfl⟩)
  have hstab_add : ∀ d : ℕ, levelStabilizer G n = levelStabilizer G (n + d) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      refine ih.trans (le_antisymm (fun g hg ↦ ⟨hg.1, ?_⟩)
        (levelStabilizer_antitone G (Nat.le_succ (n + d))))
      have hg_top : g ∈ levelStabilizer ⊤ (d + n) := by
        rw [Nat.add_comm]
        exact ⟨Subgroup.mem_top g, hg.2⟩
      have hdecomp := (mem_levelStabilizer_top_add_iff d n g).mp hg_top
      have hg_succ : g ∈ levelStabilizer ⊤ (d + (n + 1)) := by
        refine (mem_levelStabilizer_top_add_iff d (n + 1) g).mpr ⟨hdecomp.1, fun w ↦ ?_⟩
        have hwG : g.restrict w.toList ∈ G := (isSelfSimilar_iff.mp hG) g hg.1 w.toList
        have hw_st : g.restrict w.toList ∈ levelStabilizer G n := ⟨hwG, (hdecomp.2 w).2⟩
        rw [hstep1] at hw_st
        exact ⟨Subgroup.mem_top _, hw_st.2⟩
      have heq_idx : d + (n + 1) = n + (d + 1) := by omega
      rw [heq_idx] at hg_succ
      exact hg_succ.2
  have hstab_bot : levelStabilizer G n = ⊥ := by
    rw [← iInf_levelStabilizer_eq_bot G, le_antisymm_iff]
    refine ⟨le_iInf fun m ↦ ?_, iInf_le _ n⟩
    by_cases hmn : m ≤ n
    · exact levelStabilizer_antitone G hmn
    · have hm_eq : m = n + (m - n) := by omega
      rw [hm_eq, ← hstab_add (m - n)]
  let f : G →* TruncatedTreeAut X n := (TreeAut.truncHom n).comp G.subtype
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx_st : x.val ∈ levelStabilizer G n := ⟨x.property, hx⟩
    rw [hstab_bot, Subgroup.mem_bot] at hx_st
    exact Subtype.ext hx_st
  exact Finite.of_injective f hinj

/-- On the binary tree $X = \mathrm{Fin}\,2$, every self-similar subgroup
$G \le \mathrm{Aut}(\{0, 1\}^*)$ is either finite or level-transitive. -/
theorem Fin2.finite_or_isLevelTransitive_of_isSelfSimilar {G : Subgroup (TreeAut (Fin 2))}
    (hG : IsSelfSimilar G) : Finite G ∨ IsLevelTransitive G :=
  hG.finite_or_isLevelTransitive_of_card_eq_two (by simp)

end BinarySelfSimilarDichotomy

end TreeAut
