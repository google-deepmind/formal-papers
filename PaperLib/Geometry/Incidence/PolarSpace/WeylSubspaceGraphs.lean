module

public import PaperLib.Geometry.Incidence.PolarSpace.Residue
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Weyl Subspace Graphs on Polar Spaces and Twin-Graph Equivalences

For a projective polar space `(P, L)` of finite rank $n$, this module defines the slice carrier
$\Delta_i$ (`PolarSpace.RankSubspace P L i`) of projective $i$-dimensional (rank-$(i+1)$) singular
subspaces, the five canonical simple graphs on $\Delta_i$, the bipartite Weyl-distance graph
$\Gamma_{i,j;rk,r\ell}(\Delta)$, the twin graphs induced by iterated common neighborhoods, and
formal statements of the De Schepper–Pasini twin-graph characterizations and Pasini's
cardinality-degree conjecture under standard Lean axioms.

## Main declarations

- `PolarSpace.RankSubspace`, `PolarSpace.nonempty_rankSubspace`: the type $\Delta_i$ of
  rank-$(i+1)$ singular subspaces and its nonemptiness for $i < n$.
- `PolarSpace.perpGraph`, `PolarSpace.approxGraph`, `PolarSpace.perpOrApproxGraph`,
  `PolarSpace.perpAndApproxGraph`, `PolarSpace.perpMaxGraph`: the five canonical simple graphs on
  $\Delta_i$ given by perpendicularity $\perp$, hyperplane intersection $\approx$
  ($\mathrm{rk}(X \cap Y) = i$), their join $\perp \cup \approx$ and meet $\perp \cap \approx$,
  and maximal-span perpendicularity $\perp_{\mathrm{max}}$.
- `PolarSpace.approxGraph_zero_eq_top`, `PolarSpace.perpGraph_sub_perpOrApproxGraph`,
  `PolarSpace.perpMaxGraph_sub_perpGraph`, `PolarSpace.perpGraph_rank_sub_one_eq_bot`,
  `PolarSpace.perpMaxGraph_eq_bot_of_two_mul_lt`, `PolarSpace.perpMaxGraph_eq_perpGraph_of_eq`,
  `PolarSpace.not_isIso_of_regular_ne`: structural degeneracies and regularity non-isomorphism.
- `PolarSpace.weylBipartiteGraph`, `PolarSpace.commonNeighborsSet`,
  `PolarSpace.weylDoubleCommonNeighbors`, `PolarSpace.weylLeftCommonNeighbors`,
  `PolarSpace.weylRightCommonNeighbors`, `PolarSpace.weylTwinLeftGraph`,
  `PolarSpace.weylTwinRightGraph`: the bipartite graph $\Gamma_{i,j;rk,r\ell}(\Delta)$ and the
  induced twin-adjacency graphs on $\Delta_i$ and $\Delta_j$.
- `PolarSpace.SwitchesClasses`, `PolarSpace.switchesClasses_not_of_natCard_ne`,
  `PolarSpace.weylTwinLeftIsoRightOfSwitchesClasses`,
  `PolarSpace.weylTwinRightIsoLeftOfSwitchesClasses`,
  `PolarSpace.map_commonNeighbors_of_switchesClasses`,
  `PolarSpace.image_weylLeftCommonNeighbors_of_switchesClasses`,
  `PolarSpace.isClique_image_weylTwinRight_iff`,
  `PolarSpace.isClique_image_weylTwinLeft_iff`: automorphisms exchanging the bipartition classes
  and the induced twin-graph isomorphisms preserving common-neighbor cliques.
- `PolarSpace.DspN1Hypothesis`, `PolarSpace.DspN2Hypothesis`: formal `Prop` hypotheses stating
  Propositions `N 1` and `N 2` of De Schepper and Pasini, *Maps related to polar spaces preserving
  an extremal Weyl distance*, unpublished manuscript (guarded by `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`).
- `PolarSpace.SameCardinalitySameDegreeConjecture`: Pasini's conjecture that for $0 \le i < j < n$
  no finite polar space has $(|\Delta_i|, \theta_i) = (|\Delta_j|, \theta_j)$ for any of the
  three graph families $\perp$, $\perp \cup \approx$, or $\perp_{\mathrm{max}}$.

## References

* Antonio Pasini, *Computations regarding certain graphs associated to finite polar spaces*,
  arXiv:2105.12616 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PolarSpace

open Configuration

section SubspaceSliceAndCanonicalGraphs

/-- The slice $\Delta_i$ of projective $i$-dimensional singular subspaces of `(P, L)`,
consisting of singular subspaces of projective rank `i + 1`. -/
abbrev RankSubspace (P L : Type*) [Membership P L] (i : ℕ) :=
  { X : SingularSubspace P L // X.rank = i + 1 }

/-- For `i < n`, a rank-`n` projective polar space admits at least one projective
`i`-dimensional (rank-`(i + 1)`) singular subspace. -/
theorem nonempty_rankSubspace {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {i : ℕ} (hi : i < n) : Nonempty (RankSubspace P L i) := by
  obtain ⟨M, -, hMmax⟩ := SingularSubspace.exists_le_isMax (⊥ : SingularSubspace P L)
  have hMrk : M.rank = n := SingularSubspace.isMax_iff_rank_eq.mp hMmax
  obtain ⟨s, hs_head, hs_last⟩ :=
    SingularSubspace.exists_compositionSeries_Icc (M := M) (A := ⊥) (B := ⊤) bot_le
  have hslen : s.length = n := by
    have hr := SingularSubspace.length_compositionSeries_eq s
    rw [hs_head, hs_last] at hr
    simpa [SingularSubspace.Sub.val_bot, SingularSubspace.Sub.val_top,
      SingularSubspace.rank_bot, hMrk] using hr
  have hstep : ∀ k : ℕ, ∀ hk : k ≤ s.length,
      (s ⟨k, Nat.lt_succ_of_le hk⟩).val.rank = k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hs0 : s ⟨0, Nat.zero_lt_succ s.length⟩ = s.head := rfl
      rw [hs0, hs_head, SingularSubspace.Sub.val_bot, SingularSubspace.rank_bot]
    | succ k ih =>
      intro hk
      have hcov := SingularSubspace.Sub.covBy_iff_val_covBy.mp (s.step ⟨k, by omega⟩)
      have hr := SingularSubspace.rank_succ_of_covBy hcov
      have hkprev := ih (by omega)
      change (s ⟨k, _⟩).val.rank + 1 = (s ⟨k + 1, _⟩).val.rank at hr
      omega
  exact ⟨⟨(s ⟨i + 1, by omega⟩).val, hstep (i + 1) (by omega)⟩⟩

/-- The perpendicularity graph $(\Delta_i, \perp)$ on rank-`(i + 1)` singular subspaces: distinct
subspaces `X ≠ Y` whose points are mutually collinear (`X.1.IsPerp Y.1`). -/
def perpGraph (P L : Type*) [Membership P L] (i : ℕ) : SimpleGraph (RankSubspace P L i) where
  Adj X Y := X ≠ Y ∧ X.val.IsPerp Y.val
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization in `PolarSpace.perpGraph`. -/
@[simp, grind =] theorem perpGraph_adj_iff {P L : Type*} [Membership P L] {i : ℕ}
    {X Y : RankSubspace P L i} :
    (perpGraph P L i).Adj X Y ↔ X ≠ Y ∧ X.val.IsPerp Y.val := by
  rw [perpGraph]

/-- The hyperplane-intersection graph $(\Delta_i, \approx)$ on rank-`(i + 1)` singular subspaces:
distinct subspaces `X ≠ Y` with `(X.1 ⊓ Y.1).rank = i`. -/
def approxGraph (P L : Type*) [Membership P L] (i : ℕ) : SimpleGraph (RankSubspace P L i) where
  Adj X Y := X ≠ Y ∧ (X.val ⊓ Y.val).rank = i
  symm.symm _ _ h := ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization in `PolarSpace.approxGraph`. -/
@[simp, grind =] theorem approxGraph_adj_iff {P L : Type*} [Membership P L] {i : ℕ}
    {X Y : RankSubspace P L i} :
    (approxGraph P L i).Adj X Y ↔ X ≠ Y ∧ (X.val ⊓ Y.val).rank = i := by
  rw [approxGraph]

/-- The union graph $(\Delta_i, \perp \cup \approx)$ on rank-`(i + 1)` singular subspaces. -/
def perpOrApproxGraph (P L : Type*) [Membership P L] (i : ℕ) :
    SimpleGraph (RankSubspace P L i) :=
  perpGraph P L i ⊔ approxGraph P L i

/-- Definitional unfolding of `PolarSpace.perpOrApproxGraph`. -/
theorem perpOrApproxGraph_def (P L : Type*) [Membership P L] (i : ℕ) :
    perpOrApproxGraph P L i = perpGraph P L i ⊔ approxGraph P L i := by
  rw [perpOrApproxGraph]

/-- Adjacency characterization in `PolarSpace.perpOrApproxGraph`. -/
@[simp, grind =] theorem perpOrApproxGraph_adj_iff {P L : Type*} [Membership P L] {i : ℕ}
    {X Y : RankSubspace P L i} :
    (perpOrApproxGraph P L i).Adj X Y ↔
      (perpGraph P L i).Adj X Y ∨ (approxGraph P L i).Adj X Y := by
  rw [perpOrApproxGraph_def, SimpleGraph.sup_adj]

/-- The intersection graph $(\Delta_i, \perp \cap \approx)$ on rank-`(i + 1)` singular
subspaces (collinearity in the $i$-Grassmannian for $i < n - 1$). -/
def perpAndApproxGraph (P L : Type*) [Membership P L] (i : ℕ) :
    SimpleGraph (RankSubspace P L i) :=
  perpGraph P L i ⊓ approxGraph P L i

/-- Definitional unfolding of `PolarSpace.perpAndApproxGraph`. -/
theorem perpAndApproxGraph_def (P L : Type*) [Membership P L] (i : ℕ) :
    perpAndApproxGraph P L i = perpGraph P L i ⊓ approxGraph P L i := by
  rw [perpAndApproxGraph]

/-- Adjacency characterization in `PolarSpace.perpAndApproxGraph`. -/
@[simp, grind =] theorem perpAndApproxGraph_adj_iff {P L : Type*} [Membership P L] {i : ℕ}
    {X Y : RankSubspace P L i} :
    (perpAndApproxGraph P L i).Adj X Y ↔
      (perpGraph P L i).Adj X Y ∧ (approxGraph P L i).Adj X Y := by
  rw [perpAndApproxGraph_def, SimpleGraph.inf_adj]

/-- The maximal-span perpendicularity graph $(\Delta_i, \perp_{\mathrm{max}})$: distinct
perpendicular rank-`(i + 1)` singular subspaces whose join is maximal. -/
def perpMaxGraph (P L : Type*) [Membership P L] [IsPolarSpace P L] (i : ℕ) :
    SimpleGraph (RankSubspace P L i) where
  Adj X Y := ∃ h : X.val.IsPerp Y.val, X ≠ Y ∧ IsMax (SingularSubspace.supOfIsPerp h)
  symm.symm _ _ := fun ⟨h, hne, hmax⟩ ↦
    ⟨h.symm, hne.symm, by simpa only [← SingularSubspace.supOfIsPerp_comm h] using hmax⟩
  loopless.irrefl _ := fun ⟨_, hne, _⟩ ↦ hne rfl

/-- Adjacency characterization in `PolarSpace.perpMaxGraph`. -/
@[simp, grind =] theorem perpMaxGraph_adj_iff {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i : ℕ} {X Y : RankSubspace P L i} :
    (perpMaxGraph P L i).Adj X Y ↔
      ∃ h : X.val.IsPerp Y.val, X ≠ Y ∧ IsMax (SingularSubspace.supOfIsPerp h) := by
  rw [perpMaxGraph]

section GraphProperties

/-- On points (`i = 0`), `approxGraph P L 0` is the complete graph `⊤`. -/
theorem approxGraph_zero_eq_top {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] : approxGraph P L 0 = ⊤ := by
  ext X Y
  simp only [approxGraph_adj_iff, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro hne
  have hle : (X.val ⊓ Y.val).rank ≤ 1 := by
    have := SingularSubspace.rank_mono (inf_le_left : X.val ⊓ Y.val ≤ X.val)
    omega
  by_contra hne0
  have hrk1 : (X.val ⊓ Y.val).rank = 1 := by omega
  have hX : X.val ⊓ Y.val = X.val :=
    SingularSubspace.eq_of_le_of_rank_eq inf_le_left (by rw [hrk1, X.property])
  have hY : X.val ⊓ Y.val = Y.val :=
    SingularSubspace.eq_of_le_of_rank_eq inf_le_right (by rw [hrk1, Y.property])
  exact hne (Subtype.ext (hX.symm.trans hY))

/-- `perpGraph P L i` is a subgraph of `perpOrApproxGraph P L i`. -/
theorem perpGraph_sub_perpOrApproxGraph {P L : Type*} [Membership P L] {i : ℕ} :
    perpGraph P L i ≤ perpOrApproxGraph P L i := by
  rw [perpOrApproxGraph_def]
  exact le_sup_left

/-- `perpMaxGraph P L i` is a subgraph of `perpGraph P L i`. -/
theorem perpMaxGraph_sub_perpGraph {P L : Type*} [Membership P L] [IsPolarSpace P L] {i : ℕ} :
    perpMaxGraph P L i ≤ perpGraph P L i := by
  intro X Y h
  rw [perpMaxGraph_adj_iff] at h
  rw [perpGraph_adj_iff]
  exact ⟨h.choose_spec.1, h.choose⟩

/-- On maximal singular subspaces (`i + 1 = n`), `perpGraph P L i` has no edges. -/
theorem perpGraph_rank_sub_one_eq_bot {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {i : ℕ} (hi : i + 1 = n) : perpGraph P L i = ⊥ := by
  ext X Y
  simp only [perpGraph_adj_iff, SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hperp
  have hXmax : IsMax X.val := SingularSubspace.isMax_iff_rank_eq.mpr (by rw [X.property, hi])
  have hset : setPerp L (X.val : Set P) = (X.val : Set P) := SingularSubspace.setPerp_max_eq hXmax
  have hYX : Y.val ≤ X.val := fun y hy ↦ by
    have : y ∈ setPerp L (X.val : Set P) := fun x hx ↦ hperp x hx y hy
    rwa [hset] at this
  exact hne (Subtype.ext (SingularSubspace.eq_of_le_of_rank_eq hYX
      (by rw [Y.property, X.property])).symm)

/-- When `2 * i + 2 < n` (i.e., `i < (n - 2) / 2`), `perpMaxGraph P L i` has no edges. -/
theorem perpMaxGraph_eq_bot_of_two_mul_lt {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {i : ℕ} (hi : 2 * i + 2 < n) : perpMaxGraph P L i = ⊥ := by
  ext X Y
  simp only [perpMaxGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
  rintro ⟨hperp, -, hmax⟩
  have hsup_rk : (SingularSubspace.supOfIsPerp hperp).rank = n :=
    SingularSubspace.isMax_iff_rank_eq.mp hmax
  have hgr := SingularSubspace.rank_supOfIsPerp_add_rank_inf_eq hperp
  rw [hsup_rk, X.property, Y.property] at hgr
  omega

/-- On submaximal singular subspaces (`i + 2 = n`), `perpMaxGraph` coincides with `perpGraph`. -/
theorem perpMaxGraph_eq_perpGraph_of_eq {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {i : ℕ} (hi : i + 2 = n) :
    perpMaxGraph P L i = perpGraph P L i := by
  refine le_antisymm perpMaxGraph_sub_perpGraph fun X Y h ↦ ?_
  rw [perpGraph_adj_iff] at h
  rw [perpMaxGraph_adj_iff]
  refine ⟨h.2, h.1, SingularSubspace.isMax_iff_rank_eq.mpr ?_⟩
  have hle : (SingularSubspace.supOfIsPerp h.2).rank ≤ n := SingularSubspace.rank_le _
  have hinf_le : (X.val ⊓ Y.val).rank ≤ i + 1 := by
    have := SingularSubspace.rank_mono (inf_le_left : X.val ⊓ Y.val ≤ X.val)
    omega
  have hinf_ne : (X.val ⊓ Y.val).rank ≠ i + 1 := by
    intro heq
    have hX : X.val ⊓ Y.val = X.val :=
      SingularSubspace.eq_of_le_of_rank_eq inf_le_left (by rw [heq, X.property])
    have hY : X.val ⊓ Y.val = Y.val :=
      SingularSubspace.eq_of_le_of_rank_eq inf_le_right (by rw [heq, Y.property])
    exact h.1 (Subtype.ext (hX.symm.trans hY))
  have hgr := SingularSubspace.rank_supOfIsPerp_add_rank_inf_eq h.2
  rw [X.property, Y.property] at hgr
  omega

/-- Two nonempty locally finite regular graphs of different degrees cannot be isomorphic. -/
theorem not_isIso_of_regular_ne {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] [Nonempty V₁] {d₁ d₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree d₁) (h₂ : G₂.IsRegularOfDegree d₂) (hne : d₁ ≠ d₂) :
    IsEmpty (G₁ ≃g G₂) :=
  ⟨fun e ↦ by
    obtain ⟨v⟩ := ‹Nonempty V₁›
    have hdeg := e.degree_eq v
    rw [h₁ v, h₂ (e v)] at hdeg
    exact hne hdeg.symm⟩

end GraphProperties

end SubspaceSliceAndCanonicalGraphs

section BipartiteWeylAndTwins

/-- The bipartite Weyl-distance graph $\Gamma_{i,j;rk,r\ell}(\Delta)$ on
`RankSubspace P L i ⊕ RankSubspace P L j`, where `I : Δ_i` and `J : Δ_j` are adjacent iff
`(I.1 ⊓ J.1).rank = rk` and `(I.1.projSubspace J.1).rank = rℓ`. -/
def weylBipartiteGraph (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) : SimpleGraph (RankSubspace P L i ⊕ RankSubspace P L j) where
  Adj x y := match x, y with
    | Sum.inl I, Sum.inr J => (I.val ⊓ J.val).rank = rk ∧ (I.val.projSubspace J.val).rank = rℓ
    | Sum.inr J, Sum.inl I => (I.val ⊓ J.val).rank = rk ∧ (I.val.projSubspace J.val).rank = rℓ
    | _, _ => False
  symm.symm x y := by
    cases x <;> cases y <;> simp
  loopless.irrefl x := by
    cases x <;> simp

/-- Left-to-right adjacency characterization in `PolarSpace.weylBipartiteGraph`. -/
@[simp, grind =] theorem weylBipartiteGraph_adj_inl_inr {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} (I : RankSubspace P L i) (J : RankSubspace P L j) :
    (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl I) (Sum.inr J) ↔
      (I.val ⊓ J.val).rank = rk ∧ (I.val.projSubspace J.val).rank = rℓ := by
  rw [weylBipartiteGraph]

/-- Right-to-left adjacency characterization in `PolarSpace.weylBipartiteGraph`. -/
@[simp, grind =] theorem weylBipartiteGraph_adj_inr_inl {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} (J : RankSubspace P L j) (I : RankSubspace P L i) :
    (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr J) (Sum.inl I) ↔
      (I.val ⊓ J.val).rank = rk ∧ (I.val.projSubspace J.val).rank = rℓ := by
  rw [weylBipartiteGraph]

/-- Left-class vertices are non-adjacent in `PolarSpace.weylBipartiteGraph`. -/
@[simp, grind =] theorem weylBipartiteGraph_adj_inl_inl {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} (I₁ I₂ : RankSubspace P L i) :
    (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl I₁) (Sum.inl I₂) ↔ False := by
  rw [weylBipartiteGraph]

/-- Right-class vertices are non-adjacent in `PolarSpace.weylBipartiteGraph`. -/
@[simp, grind =] theorem weylBipartiteGraph_adj_inr_inr {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} (J₁ J₂ : RankSubspace P L j) :
    (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr J₁) (Sum.inr J₂) ↔ False := by
  rw [weylBipartiteGraph]

/-- Symmetric form of adjacency in `PolarSpace.weylBipartiteGraph` in terms of `J.1.projSubspace
I.1`. -/
theorem weylBipartiteGraph_adj_inl_inr_comm {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {i j rk rℓ : ℕ}
    (I : RankSubspace P L i) (J : RankSubspace P L j) :
    (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl I) (Sum.inr J) ↔
      (J.val ⊓ I.val).rank = rk ∧ (J.val.projSubspace I.val).rank = rℓ := by
  rw [weylBipartiteGraph_adj_inl_inr, inf_comm, SingularSubspace.rank_projSubspace_comm I.val J.val]

/-- The set of vertices adjacent to every vertex of `S` in a simple graph `G`. -/
def commonNeighborsSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  { w | ∀ z ∈ S, G.Adj z w }

/-- Definitional unfolding of `PolarSpace.commonNeighborsSet`. -/
theorem commonNeighborsSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    commonNeighborsSet G S = { w | ∀ z ∈ S, G.Adj z w } := by
  rw [commonNeighborsSet]

/-- Membership characterization for `PolarSpace.commonNeighborsSet`. -/
@[simp, grind =] theorem mem_commonNeighborsSet_iff {V : Type*} {G : SimpleGraph V}
    {S : Set V} {w : V} :
    w ∈ commonNeighborsSet G S ↔ ∀ z ∈ S, G.Adj z w := by
  rw [commonNeighborsSet_def]
  rfl

/-- The iterated common-neighbor set $\mathrm{N}(\mathrm{N}(x, y))$ of two vertices `x` and
`y` in the bipartite Weyl graph $\Gamma_{i,j;rk,r\ell}(\Delta)$. -/
def weylDoubleCommonNeighbors (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) (x y : RankSubspace P L i ⊕ RankSubspace P L j) :
    Set (RankSubspace P L i ⊕ RankSubspace P L j) :=
  commonNeighborsSet (weylBipartiteGraph P L i j rk rℓ)
    ((weylBipartiteGraph P L i j rk rℓ).commonNeighbors x y)

/-- Definitional unfolding of `PolarSpace.weylDoubleCommonNeighbors`. -/
theorem weylDoubleCommonNeighbors_def (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) (x y : RankSubspace P L i ⊕ RankSubspace P L j) :
    weylDoubleCommonNeighbors P L i j rk rℓ x y =
      commonNeighborsSet (weylBipartiteGraph P L i j rk rℓ)
        ((weylBipartiteGraph P L i j rk rℓ).commonNeighbors x y) := by
  rw [weylDoubleCommonNeighbors]

/-- Membership characterization for `PolarSpace.weylDoubleCommonNeighbors`. -/
@[simp, grind =] theorem mem_weylDoubleCommonNeighbors_iff {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} {x y w : RankSubspace P L i ⊕ RankSubspace P L j} :
    w ∈ weylDoubleCommonNeighbors P L i j rk rℓ x y ↔
      ∀ z, (weylBipartiteGraph P L i j rk rℓ).Adj x z →
        (weylBipartiteGraph P L i j rk rℓ).Adj y z →
        (weylBipartiteGraph P L i j rk rℓ).Adj z w := by
  rw [weylDoubleCommonNeighbors_def, mem_commonNeighborsSet_iff]
  simp [SimpleGraph.mem_commonNeighbors]

/-- Common neighbors $\mathrm{N}(X, Y) \subseteq \Delta_j$ of two left-class vertices
`X, Y : RankSubspace P L i` in `weylBipartiteGraph`. -/
def weylLeftCommonNeighbors (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) (X Y : RankSubspace P L i) : Set (RankSubspace P L j) :=
  { Z | (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl X) (Sum.inr Z) ∧
        (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl Y) (Sum.inr Z) }

/-- Membership characterization for `PolarSpace.weylLeftCommonNeighbors`. -/
theorem mem_weylLeftCommonNeighbors_iff {P L : Type*} [Membership P L] [IsPolarSpace P L]
    {i j rk rℓ : ℕ} {X Y : RankSubspace P L i} {Z : RankSubspace P L j} :
    Z ∈ weylLeftCommonNeighbors P L i j rk rℓ X Y ↔
      (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl X) (Sum.inr Z) ∧
      (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inl Y) (Sum.inr Z) := by
  rw [weylLeftCommonNeighbors]
  rfl

/-- Common neighbors $\mathrm{N}(X, Y) \subseteq \Delta_i$ of two right-class vertices
`X, Y : RankSubspace P L j` in `weylBipartiteGraph`. -/
def weylRightCommonNeighbors (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) (X Y : RankSubspace P L j) : Set (RankSubspace P L i) :=
  { Z | (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr X) (Sum.inl Z) ∧
        (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr Y) (Sum.inl Z) }

/-- Membership characterization for `PolarSpace.weylRightCommonNeighbors`. -/
theorem mem_weylRightCommonNeighbors_iff {P L : Type*} [Membership P L] [IsPolarSpace P L]
    {i j rk rℓ : ℕ} {X Y : RankSubspace P L j} {Z : RankSubspace P L i} :
    Z ∈ weylRightCommonNeighbors P L i j rk rℓ X Y ↔
      (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr X) (Sum.inl Z) ∧
      (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr Y) (Sum.inl Z) := by
  rw [weylRightCommonNeighbors]
  rfl

private lemma weylDoubleCommonNeighbors_symm {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} (x y : RankSubspace P L i ⊕ RankSubspace P L j) :
    weylDoubleCommonNeighbors P L i j rk rℓ x y =
      weylDoubleCommonNeighbors P L i j rk rℓ y x := by
  simp only [weylDoubleCommonNeighbors_def, SimpleGraph.commonNeighbors_symm]

/-- The twin graph $(\Delta_i, \sim_i)$ on the left bipartition class: distinct `X ≠ Y` satisfy
`weylDoubleCommonNeighbors ... (Sum.inl X) (Sum.inl Y) = {Sum.inl X, Sum.inl Y}`. -/
def weylTwinLeftGraph (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) : SimpleGraph (RankSubspace P L i) where
  Adj X Y := X ≠ Y ∧
    weylDoubleCommonNeighbors P L i j rk rℓ (Sum.inl X) (Sum.inl Y) = {Sum.inl X, Sum.inl Y}
  symm.symm _ _ h := ⟨h.1.symm, by
    rw [weylDoubleCommonNeighbors_symm, Set.pair_comm]
    exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization in `PolarSpace.weylTwinLeftGraph`. -/
@[simp, grind =] theorem weylTwinLeftGraph_adj_iff {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} {X Y : RankSubspace P L i} :
    (weylTwinLeftGraph P L i j rk rℓ).Adj X Y ↔
      X ≠ Y ∧
        weylDoubleCommonNeighbors P L i j rk rℓ (Sum.inl X) (Sum.inl Y) =
          {Sum.inl X, Sum.inl Y} := by
  rw [weylTwinLeftGraph]

/-- The twin graph $(\Delta_j, \sim_j)$ on the right bipartition class: distinct `X ≠ Y` satisfy
`weylDoubleCommonNeighbors ... (Sum.inr X) (Sum.inr Y) = {Sum.inr X, Sum.inr Y}`. -/
def weylTwinRightGraph (P L : Type*) [Membership P L] [IsPolarSpace P L]
    (i j rk rℓ : ℕ) : SimpleGraph (RankSubspace P L j) where
  Adj X Y := X ≠ Y ∧
    weylDoubleCommonNeighbors P L i j rk rℓ (Sum.inr X) (Sum.inr Y) = {Sum.inr X, Sum.inr Y}
  symm.symm _ _ h := ⟨h.1.symm, by
    rw [weylDoubleCommonNeighbors_symm, Set.pair_comm]
    exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization in `PolarSpace.weylTwinRightGraph`. -/
@[simp, grind =] theorem weylTwinRightGraph_adj_iff {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ} {X Y : RankSubspace P L j} :
    (weylTwinRightGraph P L i j rk rℓ).Adj X Y ↔
      X ≠ Y ∧
        weylDoubleCommonNeighbors P L i j rk rℓ (Sum.inr X) (Sum.inr Y) =
          {Sum.inr X, Sum.inr Y} := by
  rw [weylTwinRightGraph]

/-- An automorphism `φ : G ≃g G` on a disjoint-sum vertex type `V₁ ⊕ V₂` *switches classes* if
every `Sum.inl x` maps into `Sum.inr` and every `Sum.inr y` maps into `Sum.inl`. -/
def SwitchesClasses {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} (φ : G ≃g G) : Prop :=
  (∀ x : V₁, ∃ y : V₂, φ (Sum.inl x) = Sum.inr y) ∧
    (∀ y : V₂, ∃ x : V₁, φ (Sum.inr y) = Sum.inl x)

/-- Characterization of `PolarSpace.SwitchesClasses`. -/
@[simp, grind =] theorem switchesClasses_iff {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    {φ : G ≃g G} :
    SwitchesClasses φ ↔
      (∀ x : V₁, ∃ y : V₂, φ (Sum.inl x) = Sum.inr y) ∧
        (∀ y : V₂, ∃ x : V₁, φ (Sum.inr y) = Sum.inl x) := by
  rw [SwitchesClasses]

/-- If `φ` switches the two classes of `V₁ ⊕ V₂`, then so does its inverse `φ.symm`. -/
theorem SwitchesClasses.symm {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)} {φ : G ≃g G}
    (hsw : SwitchesClasses φ) : SwitchesClasses φ.symm := by
  rw [switchesClasses_iff] at hsw ⊢
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · cases h : φ.symm (Sum.inl x) with
    | inl x' =>
      obtain ⟨y', hy'⟩ := hsw.1 x'
      have := congrArg φ h
      rw [φ.apply_symm_apply, hy'] at this
      exact absurd this (by simp)
    | inr y => exact ⟨y, rfl⟩
  · cases h : φ.symm (Sum.inr y) with
    | inl x => exact ⟨x, rfl⟩
    | inr y' =>
      obtain ⟨x', hx'⟩ := hsw.2 y'
      have := congrArg φ h
      rw [φ.apply_symm_apply, hx'] at this
      exact absurd this (by simp)

/-- The bijection `V₁ ≃ V₂` induced on the left summand by a class-switching automorphism. -/
noncomputable def SwitchesClasses.leftEquivRight {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    {φ : G ≃g G} (hsw : SwitchesClasses φ) : V₁ ≃ V₂ where
  toFun x := (hsw.1 x).choose
  invFun y := (hsw.symm.2 y).choose
  left_inv x := by
    apply Sum.inl.inj
    apply φ.injective
    rw [(hsw.1 x).choose_spec]
    have hinv := (hsw.symm.2 (hsw.1 x).choose).choose_spec
    have := congrArg φ hinv
    simpa [φ.apply_symm_apply] using this.symm
  right_inv y := by
    have h1 := (hsw.symm.2 y).choose_spec
    have h2 := (hsw.1 (hsw.symm.2 y).choose).choose_spec
    have h3 := congrArg φ h1
    rw [φ.apply_symm_apply, h2] at h3
    exact Sum.inr.inj h3.symm

/-- Characterization of `SwitchesClasses.leftEquivRight` on `Sum.inl`. -/
theorem SwitchesClasses.inl_leftEquivRight {V₁ V₂ : Type*}
    {G : SimpleGraph (V₁ ⊕ V₂)} {φ : G ≃g G} (hsw : SwitchesClasses φ) (x : V₁) :
    φ (Sum.inl x) = Sum.inr (hsw.leftEquivRight x) :=
  (hsw.1 x).choose_spec

/-- Characterization of `(SwitchesClasses.leftEquivRight).symm` via `φ.symm (Sum.inr y)`. -/
theorem SwitchesClasses.symm_inr_leftEquivRight {V₁ V₂ : Type*}
    {G : SimpleGraph (V₁ ⊕ V₂)} {φ : G ≃g G} (hsw : SwitchesClasses φ) (y : V₂) :
    φ.symm (Sum.inr y) = Sum.inl (hsw.leftEquivRight.symm y) :=
  (hsw.symm.2 y).choose_spec

/-- No automorphism of a graph on `V₁ ⊕ V₂` can switch classes when `Nat.card V₁ ≠ Nat.card V₂`.
-/
theorem switchesClasses_not_of_natCard_ne {V₁ V₂ : Type*}
    {G : SimpleGraph (V₁ ⊕ V₂)} (hcard : Nat.card V₁ ≠ Nat.card V₂) (φ : G ≃g G) :
    ¬ SwitchesClasses φ :=
  fun hsw ↦ hcard (Nat.card_congr hsw.leftEquivRight)

private lemma image_commonNeighbors_eq {V : Type*} {G : SimpleGraph V} (φ : G ≃g G)
    (x y : V) :
    φ '' G.commonNeighbors x y = G.commonNeighbors (φ x) (φ y) := by
  ext w
  rw [Set.mem_image]
  simp only [SimpleGraph.mem_commonNeighbors]
  constructor
  · rintro ⟨z, ⟨hxz, hyz⟩, rfl⟩
    exact ⟨φ.map_rel_iff.mpr hxz, φ.map_rel_iff.mpr hyz⟩
  · rintro ⟨hxw, hyw⟩
    refine ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩
    · exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hxw)
    · exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hyw)

private lemma image_commonNeighborsSet_eq {V : Type*} {G : SimpleGraph V} (φ : G ≃g G)
    (S : Set V) :
    φ '' commonNeighborsSet G S = commonNeighborsSet G (φ '' S) := by
  ext w
  simp only [Set.mem_image, mem_commonNeighborsSet_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩ z' ⟨z, hzS, rfl⟩
    exact φ.map_rel_iff.mpr (hu z hzS)
  · intro hw
    refine ⟨φ.symm w, fun z hzS ↦ ?_, φ.apply_symm_apply w⟩
    have h := hw (φ z) ⟨z, hzS, rfl⟩
    exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using h)

private lemma image_weylDoubleCommonNeighbors_eq {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (x y : RankSubspace P L i ⊕ RankSubspace P L j) :
    φ '' weylDoubleCommonNeighbors P L i j rk rℓ x y =
      weylDoubleCommonNeighbors P L i j rk rℓ (φ x) (φ y) := by
  simp only [weylDoubleCommonNeighbors_def, image_commonNeighborsSet_eq,
    image_commonNeighbors_eq]

/-- A class-switching automorphism of `weylBipartiteGraph P L i j rk rℓ` induces an isomorphism
`weylTwinLeftGraph P L i j rk rℓ ≃g weylTwinRightGraph P L i j rk rℓ`. -/
noncomputable def weylTwinLeftIsoRightOfSwitchesClasses {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) :
    weylTwinLeftGraph P L i j rk rℓ ≃g weylTwinRightGraph P L i j rk rℓ where
  toEquiv := hsw.leftEquivRight
  map_rel_iff' {X Y} := by
    simp only [weylTwinRightGraph_adj_iff, weylTwinLeftGraph_adj_iff]
    refine and_congr hsw.leftEquivRight.injective.eq_iff.not ?_
    have himg : φ '' weylDoubleCommonNeighbors P L i j rk rℓ (Sum.inl X) (Sum.inl Y) =
        weylDoubleCommonNeighbors P L i j rk rℓ
          (Sum.inr (hsw.leftEquivRight X)) (Sum.inr (hsw.leftEquivRight Y)) := by
      rw [image_weylDoubleCommonNeighbors_eq, hsw.inl_leftEquivRight X,
        hsw.inl_leftEquivRight Y]
    have hpair : φ '' ({Sum.inl X, Sum.inl Y} :
          Set (RankSubspace P L i ⊕ RankSubspace P L j)) =
        {Sum.inr (hsw.leftEquivRight X), Sum.inr (hsw.leftEquivRight Y)} := by
      simp [hsw.inl_leftEquivRight]
    constructor
    · intro h
      apply Set.image_injective.mpr φ.injective
      rw [himg, h, hpair]
    · intro h
      rw [← himg, h, hpair]

/-- Characterization of `weylTwinLeftIsoRightOfSwitchesClasses` on `Sum.inl`. -/
theorem inl_weylTwinLeftIsoRightOfSwitchesClasses {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) (X : RankSubspace P L i) :
    φ (Sum.inl X) = Sum.inr (weylTwinLeftIsoRightOfSwitchesClasses φ hsw X) :=
  hsw.inl_leftEquivRight X

/-- Inverse-side twin-graph isomorphism `weylTwinRightGraph ≃g weylTwinLeftGraph` induced by
`φ` on the right bipartition class (`φ (Sum.inr Z) = Sum.inl (e Z)`). -/
noncomputable def weylTwinRightIsoLeftOfSwitchesClasses {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) :
    weylTwinRightGraph P L i j rk rℓ ≃g weylTwinLeftGraph P L i j rk rℓ :=
  (weylTwinLeftIsoRightOfSwitchesClasses φ.symm hsw.symm).symm

/-- Characterization of `weylTwinRightIsoLeftOfSwitchesClasses` on `Sum.inr`. -/
theorem inr_weylTwinRightIsoLeftOfSwitchesClasses {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) (Z : RankSubspace P L j) :
    φ (Sum.inr Z) = Sum.inl (weylTwinRightIsoLeftOfSwitchesClasses φ hsw Z) := by
  have h : φ.symm (Sum.inl (weylTwinRightIsoLeftOfSwitchesClasses φ hsw Z)) =
      Sum.inr (weylTwinLeftIsoRightOfSwitchesClasses φ.symm hsw.symm
        (weylTwinRightIsoLeftOfSwitchesClasses φ hsw Z)) :=
    inl_weylTwinLeftIsoRightOfSwitchesClasses φ.symm hsw.symm _
  have happ : weylTwinLeftIsoRightOfSwitchesClasses φ.symm hsw.symm
      (weylTwinRightIsoLeftOfSwitchesClasses φ hsw Z) = Z :=
    (weylTwinLeftIsoRightOfSwitchesClasses φ.symm hsw.symm).apply_symm_apply Z
  rw [happ] at h
  exact (φ.symm_apply_eq.mp h).symm

/-- A class-switching automorphism `φ` maps the common neighbors of `(Sum.inl X, Sum.inl Y)`
onto the common neighbors of `(Sum.inr X', Sum.inr Y')` where
`X' = weylTwinLeftIsoRightOfSwitchesClasses φ hsw X` and
`Y' = weylTwinLeftIsoRightOfSwitchesClasses φ hsw Y`. -/
theorem map_commonNeighbors_of_switchesClasses {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) (X Y : RankSubspace P L i) :
    φ '' (weylBipartiteGraph P L i j rk rℓ).commonNeighbors (Sum.inl X) (Sum.inl Y) =
      (weylBipartiteGraph P L i j rk rℓ).commonNeighbors
        (Sum.inr (weylTwinLeftIsoRightOfSwitchesClasses φ hsw X))
        (Sum.inr (weylTwinLeftIsoRightOfSwitchesClasses φ hsw Y)) := by
  rw [image_commonNeighbors_eq, inl_weylTwinLeftIsoRightOfSwitchesClasses,
    inl_weylTwinLeftIsoRightOfSwitchesClasses]

/-- Under a class-switching automorphism `φ`, `weylTwinRightIsoLeftOfSwitchesClasses φ hsw`
maps `weylLeftCommonNeighbors ... X Y` bijectively onto `weylRightCommonNeighbors ... X' Y'`. -/
theorem image_weylLeftCommonNeighbors_of_switchesClasses {P L : Type*} [Membership P L]
    [IsPolarSpace P L] {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) (X Y : RankSubspace P L i) :
    weylTwinRightIsoLeftOfSwitchesClasses φ hsw ''
        weylLeftCommonNeighbors P L i j rk rℓ X Y =
      weylRightCommonNeighbors P L i j rk rℓ
        (weylTwinLeftIsoRightOfSwitchesClasses φ hsw X)
        (weylTwinLeftIsoRightOfSwitchesClasses φ hsw Y) := by
  let eL := weylTwinLeftIsoRightOfSwitchesClasses φ hsw
  let eR := weylTwinRightIsoLeftOfSwitchesClasses φ hsw
  ext W
  simp only [Set.mem_image, mem_weylLeftCommonNeighbors_iff, mem_weylRightCommonNeighbors_iff]
  constructor
  · rintro ⟨Z, ⟨hXZ, hYZ⟩, rfl⟩
    have hX' : (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr (eL X)) (Sum.inl (eR Z)) := by
      rw [← inl_weylTwinLeftIsoRightOfSwitchesClasses φ hsw X,
        ← inr_weylTwinRightIsoLeftOfSwitchesClasses φ hsw Z]
      exact φ.map_rel_iff.mpr hXZ
    have hY' : (weylBipartiteGraph P L i j rk rℓ).Adj (Sum.inr (eL Y)) (Sum.inl (eR Z)) := by
      rw [← inl_weylTwinLeftIsoRightOfSwitchesClasses φ hsw Y,
        ← inr_weylTwinRightIsoLeftOfSwitchesClasses φ hsw Z]
      exact φ.map_rel_iff.mpr hYZ
    exact ⟨hX', hY'⟩
  · rintro ⟨hXW, hYW⟩
    refine ⟨eR.symm W, ⟨?_, ?_⟩, eR.apply_symm_apply W⟩
    · refine φ.map_rel_iff.mp ?_
      rw [inl_weylTwinLeftIsoRightOfSwitchesClasses φ hsw X,
        inr_weylTwinRightIsoLeftOfSwitchesClasses φ hsw (eR.symm W), eR.apply_symm_apply W]
      exact hXW
    · refine φ.map_rel_iff.mp ?_
      rw [inl_weylTwinLeftIsoRightOfSwitchesClasses φ hsw Y,
        inr_weylTwinRightIsoLeftOfSwitchesClasses φ hsw (eR.symm W), eR.apply_symm_apply W]
      exact hYW

/-- `weylTwinRightIsoLeftOfSwitchesClasses φ hsw` preserves and reflects cliques from
`weylTwinRightGraph` into `weylTwinLeftGraph`. -/
theorem isClique_image_weylTwinRight_iff {P L : Type*} [Membership P L] [IsPolarSpace P L]
    {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) (S : Set (RankSubspace P L j)) :
    (weylTwinRightGraph P L i j rk rℓ).IsClique S ↔
      (weylTwinLeftGraph P L i j rk rℓ).IsClique
        (weylTwinRightIsoLeftOfSwitchesClasses φ hsw '' S) := by
  let e := weylTwinRightIsoLeftOfSwitchesClasses φ hsw
  constructor
  · rintro hS _ ⟨Z₁, hZ₁, rfl⟩ _ ⟨Z₂, hZ₂, rfl⟩ hne
    exact e.map_rel_iff.mpr (hS hZ₁ hZ₂ (fun h ↦ hne (congrArg e h)))
  · intro hS Z₁ hZ₁ Z₂ hZ₂ hne
    exact e.map_rel_iff.mp (hS ⟨Z₁, hZ₁, rfl⟩ ⟨Z₂, hZ₂, rfl⟩ (e.injective.ne hne))

/-- `weylTwinLeftIsoRightOfSwitchesClasses φ hsw` preserves and reflects cliques from
`weylTwinLeftGraph` into `weylTwinRightGraph`. -/
theorem isClique_image_weylTwinLeft_iff {P L : Type*} [Membership P L] [IsPolarSpace P L]
    {i j rk rℓ : ℕ}
    (φ : weylBipartiteGraph P L i j rk rℓ ≃g weylBipartiteGraph P L i j rk rℓ)
    (hsw : SwitchesClasses φ) (S : Set (RankSubspace P L i)) :
    (weylTwinLeftGraph P L i j rk rℓ).IsClique S ↔
      (weylTwinRightGraph P L i j rk rℓ).IsClique
        (weylTwinLeftIsoRightOfSwitchesClasses φ hsw '' S) := by
  let e := weylTwinLeftIsoRightOfSwitchesClasses φ hsw
  constructor
  · rintro hS _ ⟨Z₁, hZ₁, rfl⟩ _ ⟨Z₂, hZ₂, rfl⟩ hne
    exact e.map_rel_iff.mpr (hS hZ₁ hZ₂ (fun h ↦ hne (congrArg e h)))
  · intro hS Z₁ hZ₁ Z₂ hZ₂ hne
    exact e.map_rel_iff.mp (hS ⟨Z₁, hZ₁, rfl⟩ ⟨Z₂, hZ₂, rfl⟩ (e.injective.ne hne))

end BipartiteWeylAndTwins

section HypothesesAndConjecture

/-- Formal statement of Proposition `N 1` of De Schepper and Pasini (*Maps related to polar spaces
preserving an extremal Weyl distance*, unpublished manuscript), guarded by
`3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`: for `i < j < n - 1` with `i + j + 2 = n + rk` and `rk ≤ i + 1`,
the left and right twin graphs of `weylBipartiteGraph P L i j rk n` coincide with `perpGraph` when
the hyperbolic order satisfies `2 < h`, and with `perpOrApproxGraph` when `h = 2`. -/
def DspN1Hypothesis.{u, v} : Prop :=
  ∀ {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
    [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
    3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
    (3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)) →
    ((2 < h →
        weylTwinLeftGraph P L i j rk n = perpGraph P L i ∧
        weylTwinRightGraph P L i j rk n = perpGraph P L j) ∧
     (h = 2 →
        weylTwinLeftGraph P L i j rk n = perpOrApproxGraph P L i ∧
        weylTwinRightGraph P L i j rk n = perpOrApproxGraph P L j))

/-- Definitional unfolding equality for `PolarSpace.DspN1Hypothesis`. -/
theorem dspN1Hypothesis_def.{u, v} :
    DspN1Hypothesis.{u, v} =
      (∀ {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
        [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
        3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
        (3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)) →
        ((2 < h →
            weylTwinLeftGraph P L i j rk n = perpGraph P L i ∧
            weylTwinRightGraph P L i j rk n = perpGraph P L j) ∧
         (h = 2 →
            weylTwinLeftGraph P L i j rk n = perpOrApproxGraph P L i ∧
            weylTwinRightGraph P L i j rk n = perpOrApproxGraph P L j))) := by
  rw [DspN1Hypothesis]

/-- Unfolding characterization of `PolarSpace.DspN1Hypothesis`. -/
@[simp, grind =] theorem dspN1Hypothesis_iff.{u, v} :
    DspN1Hypothesis.{u, v} ↔
      ∀ {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
        [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
        3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
        (3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)) →
        ((2 < h →
            weylTwinLeftGraph P L i j rk n = perpGraph P L i ∧
            weylTwinRightGraph P L i j rk n = perpGraph P L j) ∧
         (h = 2 →
            weylTwinLeftGraph P L i j rk n = perpOrApproxGraph P L i ∧
            weylTwinRightGraph P L i j rk n = perpOrApproxGraph P L j)) := by
  rw [dspN1Hypothesis_def]

/-- Formal statement of Proposition `N 2` of De Schepper and Pasini (*Maps related to polar spaces
preserving an extremal Weyl distance*, unpublished manuscript), guarded by
`3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`, expressing all four clique/non-clique characterizations of
`perpMaxGraph`, `approxGraph`, and `perpGraph` on `weylLeftCommonNeighbors` and
`weylRightCommonNeighbors` for `{u, v} = {i, j}` with `i < j < n - 1` and
`i + j + 2 = n + rk`. -/
def DspN2Hypothesis.{u, v} : Prop :=
  ∀ {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
    [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
    3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
    (3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)) →
    ((n ≤ 2 * i + 2 → (i + 2 = n → 2 < h) →
        ∀ X Y : RankSubspace P L i,
          (perpMaxGraph P L i).Adj X Y ↔
            (weylTwinLeftGraph P L i j rk n).Adj X Y ∧
            (weylTwinRightGraph P L i j rk n).IsClique
              (weylLeftCommonNeighbors P L i j rk n X Y) ∧
            (weylLeftCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
     (n ≤ 2 * j + 2 → (j + 2 = n → 2 < h) →
        ∀ X Y : RankSubspace P L j,
          (perpMaxGraph P L j).Adj X Y ↔
            (weylTwinRightGraph P L i j rk n).Adj X Y ∧
            (weylTwinLeftGraph P L i j rk n).IsClique
              (weylRightCommonNeighbors P L i j rk n X Y) ∧
            (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
     (2 * i + 2 < n →
        ∀ X Y : RankSubspace P L i,
          (weylTwinLeftGraph P L i j rk n).Adj X Y →
            ¬ (weylTwinRightGraph P L i j rk n).IsClique
              (weylLeftCommonNeighbors P L i j rk n X Y)) ∧
     (j + 2 = n → i = 0 → h = 2 →
        ∀ X Y : RankSubspace P L j,
          (approxGraph P L j).Adj X Y ↔
            (weylTwinRightGraph P L i j rk n).Adj X Y ∧
            (weylTwinLeftGraph P L i j rk n).IsClique
              (weylRightCommonNeighbors P L i j rk n X Y) ∧
            (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
     (j + 2 = n → 0 < i → h = 2 →
        ∀ X Y : RankSubspace P L j,
          (weylTwinRightGraph P L i j rk n).Adj X Y →
            ¬ (perpGraph P L j).Adj X Y →
            ¬ (weylTwinLeftGraph P L i j rk n).IsClique
              (weylRightCommonNeighbors P L i j rk n X Y)))

/-- Definitional unfolding equality for `PolarSpace.DspN2Hypothesis`. -/
theorem dspN2Hypothesis_def.{u, v} :
    DspN2Hypothesis.{u, v} =
      (∀ {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
        [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
        3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
        (3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)) →
        ((n ≤ 2 * i + 2 → (i + 2 = n → 2 < h) →
            ∀ X Y : RankSubspace P L i,
              (perpMaxGraph P L i).Adj X Y ↔
                (weylTwinLeftGraph P L i j rk n).Adj X Y ∧
                (weylTwinRightGraph P L i j rk n).IsClique
                  (weylLeftCommonNeighbors P L i j rk n X Y) ∧
                (weylLeftCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
         (n ≤ 2 * j + 2 → (j + 2 = n → 2 < h) →
            ∀ X Y : RankSubspace P L j,
              (perpMaxGraph P L j).Adj X Y ↔
                (weylTwinRightGraph P L i j rk n).Adj X Y ∧
                (weylTwinLeftGraph P L i j rk n).IsClique
                  (weylRightCommonNeighbors P L i j rk n X Y) ∧
                (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
         (2 * i + 2 < n →
            ∀ X Y : RankSubspace P L i,
              (weylTwinLeftGraph P L i j rk n).Adj X Y →
                ¬ (weylTwinRightGraph P L i j rk n).IsClique
                  (weylLeftCommonNeighbors P L i j rk n X Y)) ∧
         (j + 2 = n → i = 0 → h = 2 →
            ∀ X Y : RankSubspace P L j,
              (approxGraph P L j).Adj X Y ↔
                (weylTwinRightGraph P L i j rk n).Adj X Y ∧
                (weylTwinLeftGraph P L i j rk n).IsClique
                  (weylRightCommonNeighbors P L i j rk n X Y) ∧
                (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
         (j + 2 = n → 0 < i → h = 2 →
            ∀ X Y : RankSubspace P L j,
              (weylTwinRightGraph P L i j rk n).Adj X Y →
                ¬ (perpGraph P L j).Adj X Y →
                ¬ (weylTwinLeftGraph P L i j rk n).IsClique
                  (weylRightCommonNeighbors P L i j rk n X Y)))) := by
  rw [DspN2Hypothesis]

/-- Unfolding characterization of `PolarSpace.DspN2Hypothesis`. -/
@[simp, grind =] theorem dspN2Hypothesis_iff.{u, v} :
    DspN2Hypothesis.{u, v} ↔
      ∀ {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
        [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
        3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
        (3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)) →
        ((n ≤ 2 * i + 2 → (i + 2 = n → 2 < h) →
            ∀ X Y : RankSubspace P L i,
              (perpMaxGraph P L i).Adj X Y ↔
                (weylTwinLeftGraph P L i j rk n).Adj X Y ∧
                (weylTwinRightGraph P L i j rk n).IsClique
                  (weylLeftCommonNeighbors P L i j rk n X Y) ∧
                (weylLeftCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
         (n ≤ 2 * j + 2 → (j + 2 = n → 2 < h) →
            ∀ X Y : RankSubspace P L j,
              (perpMaxGraph P L j).Adj X Y ↔
                (weylTwinRightGraph P L i j rk n).Adj X Y ∧
                (weylTwinLeftGraph P L i j rk n).IsClique
                  (weylRightCommonNeighbors P L i j rk n X Y) ∧
                (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
         (2 * i + 2 < n →
            ∀ X Y : RankSubspace P L i,
              (weylTwinLeftGraph P L i j rk n).Adj X Y →
                ¬ (weylTwinRightGraph P L i j rk n).IsClique
                  (weylLeftCommonNeighbors P L i j rk n X Y)) ∧
         (j + 2 = n → i = 0 → h = 2 →
            ∀ X Y : RankSubspace P L j,
              (approxGraph P L j).Adj X Y ↔
                (weylTwinRightGraph P L i j rk n).Adj X Y ∧
                (weylTwinLeftGraph P L i j rk n).IsClique
                  (weylRightCommonNeighbors P L i j rk n X Y) ∧
                (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
         (j + 2 = n → 0 < i → h = 2 →
            ∀ X Y : RankSubspace P L j,
              (weylTwinRightGraph P L i j rk n).Adj X Y →
                ¬ (perpGraph P L j).Adj X Y →
                ¬ (weylTwinLeftGraph P L i j rk n).IsClique
                  (weylRightCommonNeighbors P L i j rk n X Y))) := by
  rw [dspN2Hypothesis_def]

/-- Pasini's conjecture: in every finite polar space of rank `n ≥ 3`, for any `0 ≤ i < j < n`
and any of the three graph families `perpGraph`, `perpOrApproxGraph`, and `perpMaxGraph`, if the
`i`-slice and `j`-slice graphs are regular of degrees `dᵢ` and `dⱼ`, then
`(Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)`. -/
def SameCardinalitySameDegreeConjecture.{u, v} : Prop :=
  ∀ {P : Type u} {L : Type v} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i j : ℕ},
    3 ≤ n → i < j → j < n →
    ((∀ {dᵢ dⱼ : ℕ} [(perpGraph P L i).LocallyFinite] [(perpGraph P L j).LocallyFinite],
        (perpGraph P L i).IsRegularOfDegree dᵢ →
        (perpGraph P L j).IsRegularOfDegree dⱼ →
        (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
     (∀ {dᵢ dⱼ : ℕ} [(perpOrApproxGraph P L i).LocallyFinite]
        [(perpOrApproxGraph P L j).LocallyFinite],
        (perpOrApproxGraph P L i).IsRegularOfDegree dᵢ →
        (perpOrApproxGraph P L j).IsRegularOfDegree dⱼ →
        (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
     (∀ {dᵢ dⱼ : ℕ} [(perpMaxGraph P L i).LocallyFinite]
        [(perpMaxGraph P L j).LocallyFinite],
        (perpMaxGraph P L i).IsRegularOfDegree dᵢ →
        (perpMaxGraph P L j).IsRegularOfDegree dⱼ →
        (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)))

/-- Definitional unfolding equality for `PolarSpace.SameCardinalitySameDegreeConjecture`. -/
theorem sameCardinalitySameDegreeConjecture_def.{u, v} :
    SameCardinalitySameDegreeConjecture.{u, v} =
      (∀ {P : Type u} {L : Type v} [Membership P L] {n s t : ℕ}
        [IsFinitePolarSpace P L n s t] {i j : ℕ},
        3 ≤ n → i < j → j < n →
        ((∀ {dᵢ dⱼ : ℕ} [(perpGraph P L i).LocallyFinite] [(perpGraph P L j).LocallyFinite],
            (perpGraph P L i).IsRegularOfDegree dᵢ →
            (perpGraph P L j).IsRegularOfDegree dⱼ →
            (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
         (∀ {dᵢ dⱼ : ℕ} [(perpOrApproxGraph P L i).LocallyFinite]
            [(perpOrApproxGraph P L j).LocallyFinite],
            (perpOrApproxGraph P L i).IsRegularOfDegree dᵢ →
            (perpOrApproxGraph P L j).IsRegularOfDegree dⱼ →
            (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
         (∀ {dᵢ dⱼ : ℕ} [(perpMaxGraph P L i).LocallyFinite]
            [(perpMaxGraph P L j).LocallyFinite],
            (perpMaxGraph P L i).IsRegularOfDegree dᵢ →
            (perpMaxGraph P L j).IsRegularOfDegree dⱼ →
            (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)))) := by
  rw [SameCardinalitySameDegreeConjecture]

/-- Unfolding characterization of `PolarSpace.SameCardinalitySameDegreeConjecture`. -/
@[simp, grind =] theorem sameCardinalitySameDegreeConjecture_iff.{u, v} :
    SameCardinalitySameDegreeConjecture.{u, v} ↔
      ∀ {P : Type u} {L : Type v} [Membership P L] {n s t : ℕ}
        [IsFinitePolarSpace P L n s t] {i j : ℕ},
        3 ≤ n → i < j → j < n →
        ((∀ {dᵢ dⱼ : ℕ} [(perpGraph P L i).LocallyFinite] [(perpGraph P L j).LocallyFinite],
            (perpGraph P L i).IsRegularOfDegree dᵢ →
            (perpGraph P L j).IsRegularOfDegree dⱼ →
            (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
         (∀ {dᵢ dⱼ : ℕ} [(perpOrApproxGraph P L i).LocallyFinite]
            [(perpOrApproxGraph P L j).LocallyFinite],
            (perpOrApproxGraph P L i).IsRegularOfDegree dᵢ →
            (perpOrApproxGraph P L j).IsRegularOfDegree dⱼ →
            (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
         (∀ {dᵢ dⱼ : ℕ} [(perpMaxGraph P L i).LocallyFinite]
            [(perpMaxGraph P L j).LocallyFinite],
            (perpMaxGraph P L i).IsRegularOfDegree dᵢ →
            (perpMaxGraph P L j).IsRegularOfDegree dⱼ →
            (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ))) := by
  rw [sameCardinalitySameDegreeConjecture_def]

end HypothesesAndConjecture

end PolarSpace
