module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
public import PaperLib.GroupTheory.Growth.QuasiIsometry

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Intrinsic Group Ends and Hopf's $\{0, 1, 2, \infty\}$ Theorem

This module develops intrinsic ends of finitely generated groups and Hopf's $\{0, 1, 2, \infty\}$
classification theorem under standard Lean axioms:

* `Group.groupEndCount`, `Group.groupEndCount_def`: intrinsic number of ends
  $e(G) \in \mathbb{N}_\infty$ defined as `Group.pairEndCount G ⊥`.
* `Group.groupEndCount_eq_endCount_rightCayley`, `Group.groupEndCount_eq_zero_of_not_fg`,
  `MulEquiv.groupEndCount_eq`: agreement with the combinatorial end count of
  `SimpleGraph.rightCayley S`, vanishing outside finitely generated groups, and isomorphism
  invariance.
* `Group.groupEndCount_eq_of_isQuasiIsometric_withWordDist`: quasi-isometry invariance of
  `Group.groupEndCount` over finite generating sets.
* `Group.groupEndCount_eq_zero_iff_finite`, `Group.groupEndCount_eq_top_of_three_le`,
  `Group.groupEndCount_mem_hopfSet`: Hopf's $\{0, 1, 2, \infty\}$ theorem.
* `Group.groupEndCount_zmod2`, `Group.groupEndCount_intProd`, `Group.groupEndCount_int`,
  `Group.groupEndCount_freeGroup_fin2`: concrete $0$-, $1$-, $2$-, and $\infty$-ended group
  witnesses.

## Main declarations

* `Group.groupEndCount`, `Group.groupEndCount_def`,
  `Group.groupEndCount_eq_endCount_rightCayley`, `Group.groupEndCount_eq_zero_of_not_fg`,
  `MulEquiv.groupEndCount_eq`, `Group.groupEndCount_eq_of_isQuasiIsometric_withWordDist`,
  `Group.groupEndCount_eq_zero_iff_finite`, `Group.groupEndCount_eq_top_of_three_le`,
  `Group.groupEndCount_mem_hopfSet`, `Group.groupEndCount_zmod2`,
  `Group.groupEndCount_intProd`, `Group.groupEndCount_int`, `Group.groupEndCount_freeGroup_fin2`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

namespace Group

section GroupEnds

/-- Intrinsic number of ends $e(G) \in \mathbb{N}_\infty$ of a group $G$, defined as the pair end
count `Group.pairEndCount G ⊥` (matching the combinatorial end count of the right Cayley graph over
any finite generating set when `Group.FG G`, and `0` otherwise). -/
noncomputable def groupEndCount (G : Type*) [Group G] : ℕ∞ :=
  pairEndCount G ⊥

/-- Definitional unfolding of `Group.groupEndCount`. -/
lemma groupEndCount_def (G : Type*) [Group G] : groupEndCount G = pairEndCount G ⊥ := rfl

/-- For any finite generating set $S \subseteq G$, `Group.groupEndCount G` equals the combinatorial
end count of `SimpleGraph.rightCayley S`. -/
theorem groupEndCount_eq_endCount_rightCayley {G : Type*} [Group G] {S : Set G} (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) :
    groupEndCount G = (SimpleGraph.rightCayley S).endCount := by
  rw [groupEndCount_def, pairEndCount_eq_endCount_cosetSchreier ⊥ hFin hGen,
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq]

/-- When $G$ is not finitely generated, `Group.groupEndCount G = 0`. -/
theorem groupEndCount_eq_zero_of_not_fg {G : Type*} [Group G] (hnot : ¬ Group.FG G) :
    groupEndCount G = 0 :=
  pairEndCount_eq_zero_of_not_fg ⊥ hnot

end GroupEnds

end Group

namespace MulEquiv

/-- Every group isomorphism $\varphi : G_1 \simeq^* G_2$ preserves `Group.groupEndCount`. -/
theorem groupEndCount_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ ≃* G₂) :
    Group.groupEndCount G₁ = Group.groupEndCount G₂ := by
  by_cases hfg : Group.FG G₁
  · obtain ⟨S₁, hGen₁, hFin₁⟩ := Group.fg_iff.mp hfg
    have hFin₂ : (φ '' S₁).Finite := hFin₁.image φ
    have hGen₂ : Subgroup.closure (φ '' S₁) = ⊤ := by
      have himg : φ '' S₁ = (φ : G₁ →* G₂) '' S₁ := rfl
      rw [himg, ← MonoidHom.map_closure, hGen₁]
      exact Subgroup.map_top_of_surjective _ φ.surjective
    rw [Group.groupEndCount_eq_endCount_rightCayley hFin₁ hGen₁,
      Group.groupEndCount_eq_endCount_rightCayley hFin₂ hGen₂,
      (φ.rightCayleyIso S₁).endCount_eq]
  · have hfg₂ : ¬ Group.FG G₂ := fun h ↦ hfg (Group.fg_iff.mpr (by
      obtain ⟨S₂, hGen₂, hFin₂⟩ := Group.fg_iff.mp h
      refine ⟨φ.symm '' S₂, ?_, hFin₂.image φ.symm⟩
      have himg : φ.symm '' S₂ = (φ.symm : G₂ →* G₁) '' S₂ := rfl
      rw [himg, ← MonoidHom.map_closure, hGen₂]
      exact Subgroup.map_top_of_surjective _ φ.symm.surjective))
    rw [Group.groupEndCount_eq_zero_of_not_fg hfg, Group.groupEndCount_eq_zero_of_not_fg hfg₂]

end MulEquiv

namespace Group

section GroupEnds

/-- For a symmetric generating set $S \subseteq G$, inversion $g \mapsto g^{-1}$ gives an exact
isometry between `Group.WithWordDist S` and `(SimpleGraph.rightCayley S).WithGraphDist`. -/
private def withWordDistInvEquivWithGraphDist {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmetricGeneratingSet S) :
    let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
    let _ : Fact (SimpleGraph.rightCayley S).Connected :=
      ⟨SimpleGraph.connected_rightCayley hS⟩
    WithWordDist S ≃ (SimpleGraph.rightCayley S).WithGraphDist where
  toFun x := .ofVert x.toGroup⁻¹
  invFun y := .ofGroup y.toVert⁻¹
  left_inv x := by ext; exact inv_inv x.toGroup
  right_inv y := by ext; exact inv_inv y.toVert

private lemma isQuasiIsometry_withWordDist_to_rightCayley {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmetricGeneratingSet S) :
    let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
    let _ : Fact (SimpleGraph.rightCayley S).Connected :=
      ⟨SimpleGraph.connected_rightCayley hS⟩
    Metric.IsQuasiIsometry 1 0 (withWordDistInvEquivWithGraphDist hS) := by
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  let _ : Fact (SimpleGraph.rightCayley S).Connected :=
    ⟨SimpleGraph.connected_rightCayley hS⟩
  refine Metric.isQuasiIsometry_iff.mpr ⟨Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨le_rfl, le_rfl, fun x y ↦ ?_⟩, fun v ↦ ⟨.ofGroup v.toVert⁻¹, ?_⟩⟩
  · have hd : dist (withWordDistInvEquivWithGraphDist hS x)
        (withWordDistInvEquivWithGraphDist hS y) = dist x y := by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
        SimpleGraph.dist_rightCayley_eq_wordLength hS, dist_withWordDist, wordDist_def]
      change ((wordLength S (y.toGroup⁻¹ * (x.toGroup⁻¹)⁻¹) : ℕ) : ℝ) =
        ((wordLength S (x.toGroup⁻¹ * y.toGroup) : ℕ) : ℝ)
      rw [inv_inv, ← wordLength_inv, mul_inv_rev, inv_inv]
    rw [hd, inv_one, one_mul, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  · change dist (SimpleGraph.WithGraphDist.ofVert (v.toVert⁻¹)⁻¹) v ≤ 0
    rw [inv_inv, SimpleGraph.WithGraphDist.ofVert_toVert, dist_self]

/-- **Quasi-isometry invariance of group ends**: if `(G₁, d_{S₁})` and `(G₂, d_{S₂})` are
quasi-isometric over finite generating sets $S_1, S_2$, then
`Group.groupEndCount G₁ = Group.groupEndCount G₂`. -/
theorem groupEndCount_eq_of_isQuasiIsometric_withWordDist {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite)
    [hS₁ : Fact (Subgroup.closure S₁ = ⊤)] [hS₂ : Fact (Subgroup.closure S₂ = ⊤)]
    (hqi : Metric.IsQuasiIsometric (WithWordDist S₁) (WithWordDist S₂)) :
    groupEndCount G₁ = groupEndCount G₂ := by
  have hSymm₁ : IsSymmetricGeneratingSet (symmUnit S₁) :=
    ⟨inv_symmUnit S₁, by rw [closure_symmUnit_eq_closure]; exact hS₁.out⟩
  have hSymm₂ : IsSymmetricGeneratingSet (symmUnit S₂) :=
    ⟨inv_symmUnit S₂, by rw [closure_symmUnit_eq_closure]; exact hS₂.out⟩
  have hFinT₁ : (symmUnit S₁).Finite := (hFin₁.union hFin₁.inv).union (Set.finite_singleton 1)
  have hFinT₂ : (symmUnit S₂).Finite := (hFin₂.union hFin₂.inv).union (Set.finite_singleton 1)
  let _ : Fact (Subgroup.closure (symmUnit S₁) = ⊤) := ⟨hSymm₁.closure_eq_top⟩
  let _ : Fact (Subgroup.closure (symmUnit S₂) = ⊤) := ⟨hSymm₂.closure_eq_top⟩
  let _ : (SimpleGraph.rightCayley (symmUnit S₁)).LocallyFinite :=
    SimpleGraph.locallyFiniteRightCayley hFinT₁
  let _ : (SimpleGraph.rightCayley (symmUnit S₂)).LocallyFinite :=
    SimpleGraph.locallyFiniteRightCayley hFinT₂
  let _ : Fact (SimpleGraph.rightCayley (symmUnit S₁)).Connected :=
    ⟨SimpleGraph.connected_rightCayley hSymm₁⟩
  let _ : Fact (SimpleGraph.rightCayley (symmUnit S₂)).Connected :=
    ⟨SimpleGraph.connected_rightCayley hSymm₂⟩
  have hqi_symm₁ : Metric.IsQuasiIsometric (WithWordDist S₁) (WithWordDist (symmUnit S₁)) :=
    isQuasiIsometric_withWordDist_of_bounded (A := symmUnit S₁) (B := S₁)
      (m := 1) (n := 1)
      (by rw [pow_one]; exact (subset_symmUnit S₁).trans (subset_symmUnit (symmUnit S₁)))
      (by rw [pow_one])
  have hqi_symm₂ : Metric.IsQuasiIsometric (WithWordDist S₂) (WithWordDist (symmUnit S₂)) :=
    isQuasiIsometric_withWordDist_of_bounded (A := symmUnit S₂) (B := S₂)
      (m := 1) (n := 1)
      (by rw [pow_one]; exact (subset_symmUnit S₂).trans (subset_symmUnit (symmUnit S₂)))
      (by rw [pow_one])
  have hqi_graph : Metric.IsQuasiIsometric
      (SimpleGraph.rightCayley (symmUnit S₁)).WithGraphDist
      (SimpleGraph.rightCayley (symmUnit S₂)).WithGraphDist :=
    ((isQuasiIsometry_withWordDist_to_rightCayley hSymm₁).isQuasiIsometric.symm).trans
      ((hqi_symm₁.symm.trans (hqi.trans hqi_symm₂)).trans
        (isQuasiIsometry_withWordDist_to_rightCayley hSymm₂).isQuasiIsometric)
  rw [groupEndCount_eq_endCount_rightCayley hFinT₁ hSymm₁.closure_eq_top,
    groupEndCount_eq_endCount_rightCayley hFinT₂ hSymm₂.closure_eq_top]
  exact SimpleGraph.endCount_eq_of_isQuasiIsometric hqi_graph

/-- A finitely generated group $G$ has `groupEndCount G = 0` iff $G$ is finite. -/
theorem groupEndCount_eq_zero_iff_finite {G : Type*} [Group G] [Group.FG G] :
    groupEndCount G = 0 ↔ Finite G := by
  obtain ⟨S, hGen, hFin⟩ := Group.fg_iff.mp ‹Group.FG G›
  rw [groupEndCount_eq_endCount_rightCayley hFin hGen]
  constructor
  · intro hzero
    by_contra hnot
    have : Infinite G := not_finite_iff_infinite.mp hnot
    have : Fact (SimpleGraph.rightCayley S).Preconnected :=
      ⟨(SimpleGraph.connected_rightCayley_of_closure_eq_top hGen).preconnected⟩
    have hge := SimpleGraph.one_le_endCount_of_infinite (SimpleGraph.rightCayley S)
    rw [hzero] at hge
    exact absurd hge (by decide)
  · intro _
    exact SimpleGraph.endCount_eq_zero_of_finite _

private lemma card_infinite_componentCompl_mono {V : Type*} {Γ : SimpleGraph V}
    (hLF : Γ.LocallyFinite) (hpre : Fact Γ.Preconnected) {K₁ K₂ : Finset V} (hsub : K₁ ⊆ K₂) :
    ENat.card {C : Γ.ComponentCompl (K₁ : Set V) // (C : Set V).Infinite} ≤
      ENat.card {C : Γ.ComponentCompl (K₂ : Set V) // (C : Set V).Infinite} := by
  classical
  have hsub' : (K₁ : Set V) ⊆ (K₂ : Set V) := Finset.coe_subset.mpr hsub
  have hsur : ∀ C : Γ.ComponentCompl (K₁ : Set V), (C : Set V).Infinite →
      ∃ D : Γ.ComponentCompl (K₂ : Set V), (D : Set V).Infinite ∧ D.hom hsub' = C := by
    intro C hCinf
    have hsub_fin : (C : Set V) ⊆ (K₂ : Set V) ∪
        ⋃ D ∈ {D : Γ.ComponentCompl (K₂ : Set V) | D.hom hsub' = C}, (D : Set V) := by
      intro v hvC
      by_cases hvK₂ : v ∈ (K₂ : Set V)
      · exact Or.inl hvK₂
      · refine Or.inr (Set.mem_biUnion ?_ (Γ.componentComplMk_mem hvK₂))
        change (Γ.componentComplMk hvK₂).hom hsub' = C
        rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
        exact Set.not_disjoint_iff.mpr ⟨v, Γ.componentComplMk_mem hvK₂, hvC⟩
    have hfin_comp : Finite (Γ.ComponentCompl (K₂ : Set V)) := Γ.componentCompl_finite K₂
    by_contra hnoneD
    push Not at hnoneD
    have hDfin : ∀ D ∈ {D : Γ.ComponentCompl (K₂ : Set V) | D.hom hsub' = C},
        (D : Set V).Finite := by
      intro D hD
      by_contra hDinf
      exact hnoneD D hDinf hD
    have hunion_fin : ((K₂ : Set V) ∪
        ⋃ D ∈ {D : Γ.ComponentCompl (K₂ : Set V) | D.hom hsub' = C}, (D : Set V)).Finite :=
      K₂.finite_toSet.union ((Set.toFinite _).biUnion hDfin)
    exact hCinf (hunion_fin.subset hsub_fin)
  let f : {C : Γ.ComponentCompl (K₁ : Set V) // (C : Set V).Infinite} →
      {D : Γ.ComponentCompl (K₂ : Set V) // (D : Set V).Infinite} := fun ⟨C, hC⟩ ↦
    ⟨(hsur C hC).choose, (hsur C hC).choose_spec.1⟩
  refine ENat.card_le_card_of_injective (f := f) fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ heq ↦ ?_
  have h1 := (hsur C₁ hC₁).choose_spec.2
  have h2 := (hsur C₂ hC₂).choose_spec.2
  have heqD : (hsur C₁ hC₁).choose = (hsur C₂ hC₂).choose := congrArg Subtype.val heq
  exact Subtype.ext (h1.symm.trans (heqD ▸ h2))

private lemma exists_reachable_induce_closedBall {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) (R : ℕ) {w : V} (hw : Γ.dist o w ≤ R) :
    let B : Set V := {v : V | Γ.dist o v ≤ R}
    (Γ.induce B).Reachable ⟨o, by simp [B]⟩ ⟨w, hw⟩ := by
  classical
  intro B
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o w
  have hmem : ∀ z ∈ p.support, z ∈ B := fun z hz ↦ by
    change Γ.dist o z ≤ R
    have hlen_take := p.length_takeUntil_le_length hz
    exact (SimpleGraph.dist_le (p.takeUntil z hz)).trans (hlen_take.trans (hp ▸ hw))
  exact ⟨SimpleGraph.Walk.induce B p hmem⟩

private def componentComplIsoEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (K : Set V) : G.ComponentCompl K ≃ H.ComponentCompl (e '' K) :=
  let eInd : G.induce Kᶜ ≃g H.induce (e '' K)ᶜ :=
    { toEquiv :=
        { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun ⟨_, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
      map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  eInd.connectedComponentEquiv

private lemma componentComplIsoEquiv_supp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (K : Set V) (C : G.ComponentCompl K) :
    ((componentComplIsoEquiv e K C : H.ComponentCompl (e '' K)) : Set W) = e '' (C : Set V) := by
  refine C.ind fun v hv ↦ ?_
  ext w
  constructor
  · rintro ⟨hw, hmk⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩, ?_⟩,
      e.apply_symm_apply w⟩
    have hleft : componentComplIsoEquiv e K
        (G.componentComplMk (fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩)) =
        H.componentComplMk hw := by
      change SimpleGraph.ConnectedComponent.map _ (SimpleGraph.connectedComponentMk _ _) =
        SimpleGraph.connectedComponentMk _ _
      simp only [SimpleGraph.ConnectedComponent.map_mk]
      congr 1
      exact Subtype.ext (e.apply_symm_apply w)
    exact (componentComplIsoEquiv e K).injective (hleft.trans hmk)
  · rintro ⟨u, ⟨hu, hmk⟩, rfl⟩
    refine ⟨fun ⟨_, hx, heq⟩ ↦ hu (e.injective heq ▸ hx), ?_⟩
    exact congrArg (componentComplIsoEquiv e K) hmk

/-- **Hopf's dichotomy step (`e(G) ≥ 3 ⇒ e(G) = ∞`)**: for any finitely generated group $G$, if
`3 ≤ Group.groupEndCount G`, then `Group.groupEndCount G = ⊤`. -/
theorem groupEndCount_eq_top_of_three_le {G : Type*} [Group G] [Group.FG G]
    (h3 : 3 ≤ groupEndCount G) : groupEndCount G = ⊤ := by
  classical
  obtain ⟨S, hGen, hFin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let Γ := SimpleGraph.rightCayley S
  have hconn : Γ.Connected := SimpleGraph.connected_rightCayley_of_closure_eq_top hGen
  have hpre : Fact Γ.Preconnected := ⟨hconn.preconnected⟩
  have hLF : Γ.LocallyFinite := SimpleGraph.locallyFiniteRightCayley hFin
  have h3Γ : 3 ≤ Γ.endCount := by rwa [groupEndCount_eq_endCount_rightCayley hFin hGen] at h3
  have hinfG : Infinite G := by
    by_contra hnot
    have : Finite G := not_infinite_iff_finite.mp hnot
    rw [SimpleGraph.endCount_eq_zero_of_finite Γ] at h3Γ
    exact absurd h3Γ (by decide)
  rw [groupEndCount_eq_endCount_rightCayley hFin hGen, eq_top_iff]
  have hnot_lt_3 : ¬ Γ.endCount < 3 := not_lt.mpr h3Γ
  have hexK : ∃ K₀ : Finset G, (1 : G) ∈ K₀ ∧
      3 ≤ ENat.card {C : Γ.ComponentCompl (K₀ : Set G) // (C : Set G).Infinite} := by
    by_contra hnone
    push Not at hnone
    have hle2 : Γ.endCount ≤ 2 := by
      rw [SimpleGraph.endCount_le_iff]
      intro K
      let K₁ : Finset G := insert 1 K
      have hcard_le := card_infinite_componentCompl_mono hLF hpre (Finset.subset_insert 1 K)
      have hlt3 := hnone K₁ (Finset.mem_insert_self 1 K)
      have hle2' : ENat.card {C : Γ.ComponentCompl (K₁ : Set G) // (C : Set G).Infinite} ≤ 2 := by
        cases hval : ENat.card {C : Γ.ComponentCompl (K₁ : Set G) // (C : Set G).Infinite} with
        | top => simp [hval] at hlt3
        | coe n =>
          have hn3 : n < 3 := by
            rw [hval] at hlt3
            exact ENat.natCast_lt_natCast.mp hlt3
          exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ hn3)
      exact hcard_le.trans hle2'
    exact absurd hle2 (by intro h; exact hnot_lt_3 (lt_of_le_of_lt h (by decide)))
  obtain ⟨K₀, h1K₀, hK₀_3⟩ := hexK
  let R₀ : ℕ := K₀.sup (Γ.dist 1)
  have hball_fin : {v : G | Γ.dist 1 v ≤ R₀}.Finite := hconn.finite_dist_le 1 R₀
  let B₀ : Finset G := hball_fin.toFinset
  have hB₀_coe : (B₀ : Set G) = {v : G | Γ.dist 1 v ≤ R₀} := hball_fin.coe_toFinset
  have h1B₀ : (1 : G) ∈ (B₀ : Set G) := by rw [hB₀_coe]; simp
  have hK₀_sub_B₀ : K₀ ⊆ B₀ := fun u hu ↦ by
    rw [← Finset.mem_coe, hB₀_coe]
    exact Finset.le_sup (f := Γ.dist 1) hu
  have hB₀_conn : (Γ.induce (B₀ : Set G)).Connected := by
    have : Nonempty (B₀ : Set G) := ⟨⟨1, h1B₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hu' : Γ.dist 1 u ≤ R₀ := by change u ∈ {v : G | Γ.dist 1 v ≤ R₀}; rw [← hB₀_coe]; exact hu
    have hv' : Γ.dist 1 v ≤ R₀ := by change v ∈ {v : G | Γ.dist 1 v ≤ R₀}; rw [← hB₀_coe]; exact hv
    have h1u : (Γ.induce (B₀ : Set G)).Reachable ⟨1, h1B₀⟩ ⟨u, hu⟩ := by
      have h := exists_reachable_induce_closedBall hconn 1 R₀ hu'
      exact h.map (SimpleGraph.induceHom .id fun x hx ↦ hB₀_coe ▸ hx)
    have h1v : (Γ.induce (B₀ : Set G)).Reachable ⟨1, h1B₀⟩ ⟨v, hv⟩ := by
      have h := exists_reachable_induce_closedBall hconn 1 R₀ hv'
      exact h.map (SimpleGraph.induceHom .id fun x hx ↦ hB₀_coe ▸ hx)
    exact h1u.symm.trans h1v
  have hB₀_3 : 3 ≤ ENat.card {C : Γ.ComponentCompl (B₀ : Set G) // (C : Set G).Infinite} :=
    hK₀_3.trans (card_infinite_componentCompl_mono hLF hpre hK₀_sub_B₀)
  have hstep : ∀ m : ℕ, 3 ≤ m → ∃ K : Finset G, (K : Set G).Nonempty ∧
      (Γ.induce (K : Set G)).Connected ∧
      (m : ℕ∞) ≤ ENat.card {C : Γ.ComponentCompl (K : Set G) // (C : Set G).Infinite} := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨B₀, ⟨1, h1B₀⟩, hB₀_conn, hB₀_3⟩
    | succ m hm ih =>
      obtain ⟨Km, hKm_ne, hKm_conn, hm_card⟩ := ih
      have hKm_fin : Finite (Γ.ComponentCompl (Km : Set G)) := Γ.componentCompl_finite Km
      let _ : Fintype {C : Γ.ComponentCompl (Km : Set G) // (C : Set G).Infinite} :=
        Fintype.ofFinite _
      have hm_le_card : m ≤ Fintype.card
          {C : Γ.ComponentCompl (Km : Set G) // (C : Set G).Infinite} := by
        simpa [ENat.card_eq_coe_fintype_card] using hm_card
      have hm_pos : 0 < Fintype.card
          {C : Γ.ComponentCompl (Km : Set G) // (C : Set G).Infinite} := by omega
      obtain ⟨⟨C₁, hC₁_inf⟩⟩ := Fintype.card_pos_iff.mp hm_pos
      let D : ℕ := (Km.sup (Γ.dist 1)) + R₀ + 2
      have hD_fin : {v : G | Γ.dist 1 v ≤ D}.Finite := hconn.finite_dist_le 1 D
      obtain ⟨g, hgC₁, hg_far⟩ := (hC₁_inf.sdiff hD_fin).nonempty
      have hg_dist : D < Γ.dist 1 g := by
        by_contra hle; exact hg_far (not_lt.mp hle)
      let B₀g : Finset G := B₀.image (· * g)
      have hB₀g_sub : (B₀g : Set G) ⊆ (C₁ : Set G) := by
        intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        rcases hz with ⟨b, hbB₀, rfl⟩
        have hbR₀ : Γ.dist 1 b ≤ R₀ := by
          change b ∈ {v : G | Γ.dist 1 v ≤ R₀}; rw [← hB₀_coe]; exact hbB₀
        have hdg : Γ.dist g (b * g) ≤ R₀ := by
          have h := (SimpleGraph.rightCayleyMulRightIso S g).dist_eq 1 b
          simpa [SimpleGraph.rightCayleyMulRightIso_apply] using h.trans_le hbR₀
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist g (b * g)
        refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding hgC₁ p fun z hz_supp hzKm ↦ ?_
        have hgz : Γ.dist g z ≤ R₀ :=
          (SimpleGraph.dist_le (p.takeUntil z hz_supp)).trans
            ((p.length_takeUntil_le_length hz_supp).trans (hp.trans_le hdg))
        have hzKm' : Γ.dist 1 z ≤ Km.sup (Γ.dist 1) := Finset.le_sup hzKm
        have htri := hconn.dist_triangle (u := 1) (v := z) (w := g)
        rw [SimpleGraph.dist_comm (G := Γ) (u := z) (v := g)] at htri
        omega
      let e_g : Γ ≃g Γ := SimpleGraph.rightCayleyMulRightIso S g
      have hB₀g_coe : (B₀g : Set G) = e_g '' (B₀ : Set G) := by
        ext x
        simp only [B₀g, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        rfl
      have hB₀_fin : Finite (Γ.ComponentCompl (B₀ : Set G)) := Γ.componentCompl_finite B₀
      have hB₀g_fin : Finite (Γ.ComponentCompl (B₀g : Set G)) := Γ.componentCompl_finite B₀g
      let _ : Fintype {C : Γ.ComponentCompl (B₀ : Set G) // (C : Set G).Infinite} :=
        Fintype.ofFinite _
      let _ : Fintype {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} :=
        Fintype.ofFinite _
      have hB₀g_3 : 3 ≤ Fintype.card
          {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} := by
        have hcard_eq : ENat.card {C : Γ.ComponentCompl (B₀ : Set G) // (C : Set G).Infinite} =
            ENat.card {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} := by
          have heq1 : {C : Γ.ComponentCompl (B₀ : Set G) // (C : Set G).Infinite} ≃
              {E : Γ.ComponentCompl (e_g '' (B₀ : Set G)) // (E : Set G).Infinite} :=
            Equiv.subtypeEquiv (componentComplIsoEquiv e_g (B₀ : Set G)) fun C ↦ by
              rw [componentComplIsoEquiv_supp, Set.infinite_image_iff e_g.injective.injOn]
          have hset : e_g '' (B₀ : Set G) = (B₀g : Set G) := hB₀g_coe.symm
          exact ENat.card_congr (heq1.trans (Equiv.cast (congrArg
            (fun S : Set G ↦ {E : Γ.ComponentCompl S // (E : Set G).Infinite}) hset)))
        have h3E : 3 ≤ ENat.card {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} :=
          hcard_eq ▸ hB₀_3
        simpa [ENat.card_eq_coe_fintype_card] using h3E
      obtain ⟨u₀, hu₀⟩ := hKm_ne
      have hdist_Km_B₀g : ∀ u ∈ (Km : Set G), ∀ x ∈ (B₀g : Set G), 2 ≤ Γ.dist u x := by
        intro u hu x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨b, hbB₀, rfl⟩
        have hbR₀ : Γ.dist 1 b ≤ R₀ := by
          change b ∈ {v : G | Γ.dist 1 v ≤ R₀}; rw [← hB₀_coe]; exact hbB₀
        have hdg : Γ.dist g (b * g) ≤ R₀ := by
          have h := (SimpleGraph.rightCayleyMulRightIso S g).dist_eq 1 b
          simpa [SimpleGraph.rightCayleyMulRightIso_apply] using h.trans_le hbR₀
        have huKm : Γ.dist 1 u ≤ Km.sup (Γ.dist 1) := Finset.le_sup hu
        have htri1 := hconn.dist_triangle (u := 1) (v := u) (w := b * g)
        have htri2 := hconn.dist_triangle (u := 1) (v := b * g) (w := g)
        rw [SimpleGraph.dist_comm (G := Γ) (u := b * g) (v := g)] at htri2
        omega
      have hKm_disj_B₀g : Disjoint (Km : Set G) (B₀g : Set G) := Set.disjoint_left.mpr fun u hu hx ↦
        by have := hdist_Km_B₀g u hu u hx; simp at this
      have hu₀_notB₀g : u₀ ∉ (B₀g : Set G) := fun h ↦
        Set.disjoint_left.mp hKm_disj_B₀g hu₀ h
      let E₀ : Γ.ComponentCompl (B₀g : Set G) := Γ.componentComplMk hu₀_notB₀g
      have hKm_sub_E₀ : (Km : Set G) ⊆ (E₀ : Set G) := by
        intro u hu
        obtain ⟨pw⟩ := hKm_conn ⟨u₀, hu₀⟩ ⟨u, hu⟩
        refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding (Γ.componentComplMk_mem hu₀_notB₀g)
          (pw.map (SimpleGraph.Embedding.induce _).toHom) fun z hz hzB₀g ↦ ?_
        obtain ⟨z', _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ pw ▸ hz)
        exact Set.disjoint_left.mp hKm_disj_B₀g z'.property hzB₀g
      obtain ⟨⟨v₁, u₁⟩, hv₁C₁, hu₁Km, hadj_v₁u₁⟩ :=
        SimpleGraph.ComponentCompl.exists_adj_boundary_pair hconn.preconnected ⟨u₀, hu₀⟩ C₁
      have hv₁_notB₀g : v₁ ∉ (B₀g : Set G) := fun hv₁B ↦ by
        have h2 := hdist_Km_B₀g u₁ hu₁Km v₁ hv₁B
        have h1 : Γ.dist u₁ v₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_v₁u₁.symm
        omega
      have hv₁E₀ : v₁ ∈ E₀ :=
        SimpleGraph.ComponentCompl.mem_of_adj u₁ v₁ (hKm_sub_E₀ hu₁Km) hv₁_notB₀g hadj_v₁u₁.symm
      have hgB₀g : g ∈ (B₀g : Set G) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨1, h1B₀, one_mul g⟩
      have hex_walk_C₁_B₀g : ∃ n : ℕ, ∃ (b₁ : G) (q : Γ.Walk v₁ b₁),
          b₁ ∈ (B₀g : Set G) ∧ (∀ z ∈ q.support, z ∈ (C₁ : Set G)) ∧ q.length = n := by
        obtain ⟨q₀, hq₀⟩ := C₁.exists_walk_mem hv₁C₁ hgC₁
        exact ⟨q₀.length, g, q₀, hgB₀g, hq₀, rfl⟩
      let n_min := Nat.find hex_walk_C₁_B₀g
      obtain ⟨b₁, q, hb₁B₀g, hqC₁, hq_len⟩ := Nat.find_spec hex_walk_C₁_B₀g
      have hq_avoid_B₀g : ∀ z ∈ q.support, z ≠ b₁ → z ∉ (B₀g : Set G) := by
        intro z hz_supp hzne hzB₀g
        let q₁ := q.takeUntil z hz_supp
        have hlt : q₁.length < q.length := by
          have hle := q.length_takeUntil_le_length hz_supp
          by_cases heq : q₁.length = q.length
          · exfalso
            have htot := SimpleGraph.Walk.take_spec q hz_supp
            have hlen_sum := congrArg SimpleGraph.Walk.length htot
            rw [SimpleGraph.Walk.length_append, heq] at hlen_sum
            have hdrop0 : (q.dropUntil z hz_supp).length = 0 := by omega
            cases hd : q.dropUntil z hz_supp with
            | nil => exact hzne rfl
            | cons _ _ => simp [hd] at hdrop0
          · exact lt_of_le_of_ne hle heq
        have hq₁C₁ : ∀ w ∈ q₁.support, w ∈ (C₁ : Set G) := fun w hw ↦
          hqC₁ w (q.support_takeUntil_subset_support hz_supp hw)
        exact Nat.find_min hex_walk_C₁_B₀g (hq_len ▸ hlt) ⟨z, q₁, hzB₀g, hq₁C₁, rfl⟩
      let qp := q.toPath
      have hqpC₁ : ∀ z ∈ qp.val.support, z ∈ (C₁ : Set G) := fun z hz ↦
        hqC₁ z (SimpleGraph.Walk.support_toPath_subset_support q hz)
      have hqp_len : qp.val.length = n_min := le_antisymm
        (q.length_bypass_le_length.trans hq_len.le)
        (Nat.find_min' hex_walk_C₁_B₀g ⟨b₁, qp.val, hb₁B₀g, hqpC₁, rfl⟩)
      have hqp_sub_E₀_or : ∀ z ∈ qp.val.support, z ∈ (E₀ : Set G) ∨ z = b₁ := by
        intro z hz_supp
        by_cases hzb₁ : z = b₁
        · exact Or.inr hzb₁
        · left
          let q₁ := qp.val.takeUntil z hz_supp
          refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding hv₁E₀ q₁ fun w hw hwB₀g ↦ ?_
          have hw_supp : w ∈ qp.val.support := qp.val.support_takeUntil_subset_support hz_supp hw
          have hwq_supp : w ∈ q.support := SimpleGraph.Walk.support_toPath_subset_support q hw_supp
          by_cases hwb₁ : w = b₁
          · subst hwb₁
            have hq₁_len : q₁.length < qp.val.length := by
              have hle := qp.val.length_takeUntil_le_length hz_supp
              by_cases heq : q₁.length = qp.val.length
              · exfalso
                have htot := SimpleGraph.Walk.take_spec qp.val hz_supp
                have hlen_sum := congrArg SimpleGraph.Walk.length htot
                rw [SimpleGraph.Walk.length_append, heq] at hlen_sum
                have hdrop0 : (qp.val.dropUntil z hz_supp).length = 0 := by omega
                cases hd : qp.val.dropUntil z hz_supp with
                | nil => exact hzb₁ rfl
                | cons _ _ => simp [hd] at hdrop0
              · exact lt_of_le_of_ne hle heq
            have hlen_lt_n : q₁.length < n_min := hqp_len ▸ hq₁_len
            let q₂ := q₁.takeUntil w hw
            have hq₂_len : q₂.length < n_min :=
              (q₁.length_takeUntil_le_length hw).trans_lt hlen_lt_n
            have hq₂C₁ : ∀ x ∈ q₂.support, x ∈ (C₁ : Set G) := fun x hx ↦
              hqpC₁ x (qp.val.support_takeUntil_subset_support hz_supp
                (q₁.support_takeUntil_subset_support hw hx))
            exact Nat.find_min hex_walk_C₁_B₀g hq₂_len ⟨w, q₂, hwB₀g, hq₂C₁, rfl⟩
          · exact hq_avoid_B₀g w hwq_supp hwb₁ hwB₀g
      let P_fin : Finset G := qp.val.support.toFinset
      let K_next : Finset G := Km ∪ P_fin ∪ B₀g
      have hK_next_ne : (K_next : Set G).Nonempty := ⟨u₀, Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ hu₀))⟩
      have hKm_sub_Kn : (Km : Set G) ⊆ (K_next : Set G) := fun x hx ↦
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have hP_sub_Kn : (P_fin : Set G) ⊆ (K_next : Set G) := fun x hx ↦
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (by simpa using hx)))
      have hB₀g_sub_Kn : (B₀g : Set G) ⊆ (K_next : Set G) := fun x hx ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
      have hK_next_conn : (Γ.induce (K_next : Set G)).Connected := by
        have hB₀g_conn : (Γ.induce (B₀g : Set G)).Connected := by
          have : Nonempty (B₀g : Set G) := ⟨⟨g, hgB₀g⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
          rw [Finset.mem_coe, Finset.mem_image] at hx hy
          rcases hx with ⟨bx, hbx, rfl⟩
          rcases hy with ⟨by', hby', rfl⟩
          obtain ⟨p⟩ := hB₀_conn ⟨bx, hbx⟩ ⟨by', hby'⟩
          let φ_g : (Γ.induce (B₀ : Set G)) →g (Γ.induce (B₀g : Set G)) :=
            { toFun := fun z ↦ ⟨z.val * g, Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨z.val, z.property, rfl⟩)⟩
              map_rel' := fun {a b} hab ↦ by
                change Γ.Adj (a.val * g) (b.val * g)
                exact (SimpleGraph.rightCayleyMulRightIso S g).map_rel_iff.mpr hab }
          exact ⟨p.map φ_g⟩
        have h1_reach : ∀ x : K_next, (Γ.induce (K_next : Set G)).Reachable
            ⟨u₁, hKm_sub_Kn hu₁Km⟩ x := by
          rintro ⟨x, hx⟩
          have hv₁_Kn : v₁ ∈ (K_next : Set G) := hP_sub_Kn (by
            simp [P_fin])
          have hb₁_Kn : b₁ ∈ (K_next : Set G) := hB₀g_sub_Kn hb₁B₀g
          have hP_reach : ∀ z ∈ qp.val.support, ∀ hz : z ∈ (K_next : Set G),
              (Γ.induce (K_next : Set G)).Reachable ⟨v₁, hv₁_Kn⟩ ⟨z, hz⟩ := fun z hz_s hz ↦ by
            refine ⟨SimpleGraph.Walk.induce (K_next : Set G) (qp.val.takeUntil z hz_s) fun w hw ↦
              hP_sub_Kn (by simpa [P_fin] using qp.val.support_takeUntil_subset_support hz_s hw)⟩
          have hu₁_v₁ : (Γ.induce (K_next : Set G)).Reachable ⟨u₁, hKm_sub_Kn hu₁Km⟩
              ⟨v₁, hv₁_Kn⟩ := SimpleGraph.Adj.reachable hadj_v₁u₁.symm
          have hv₁_b₁ : (Γ.induce (K_next : Set G)).Reachable ⟨v₁, hv₁_Kn⟩ ⟨b₁, hb₁_Kn⟩ :=
            hP_reach b₁ qp.val.end_mem_support hb₁_Kn
          have hx_mem : x ∈ (Km : Set G) ∨ x ∈ (P_fin : Set G) ∨ x ∈ (B₀g : Set G) := by
            simpa [K_next, Finset.mem_coe, Finset.mem_union, or_assoc] using hx
          rcases hx_mem with hxKm | hxP | hxB
          · obtain ⟨pw⟩ := hKm_conn ⟨u₁, hu₁Km⟩ ⟨x, hxKm⟩
            exact ⟨pw.map (SimpleGraph.induceHom .id hKm_sub_Kn)⟩
          · have hxs : x ∈ qp.val.support := by simpa [P_fin] using hxP
            exact hu₁_v₁.trans (hP_reach x hxs hx)
          · obtain ⟨pw⟩ := hB₀g_conn ⟨b₁, hb₁B₀g⟩ ⟨x, hxB⟩
            exact (hu₁_v₁.trans hv₁_b₁).trans ⟨pw.map (SimpleGraph.induceHom .id hB₀g_sub_Kn)⟩
        have : Nonempty (K_next : Set G) := ⟨⟨u₁, hKm_sub_Kn hu₁Km⟩⟩
        exact ⟨fun a b ↦ (h1_reach a).symm.trans (h1_reach b)⟩
      have hKn_fin : Finite (Γ.ComponentCompl (K_next : Set G)) := Γ.componentCompl_finite K_next
      let _ : Fintype {D : Γ.ComponentCompl (K_next : Set G) // (D : Set G).Infinite} :=
        Fintype.ofFinite _
      have hKn_sub_C₁ : ∀ {z : G}, z ∈ (P_fin : Set G) ∨ z ∈ (B₀g : Set G) → z ∈ C₁ := by
        intro z hz
        rcases hz with hzP | hzB
        · exact hqpC₁ z (by simpa [P_fin] using hzP)
        · exact hB₀g_sub hzB
      have hKn_sub_E₀ : ∀ {z : G}, z ∈ (Km : Set G) ∨ z ∈ (P_fin : Set G) →
          z ∈ (E₀ : Set G) ∨ z ∈ (B₀g : Set G) := by
        intro z hz
        rcases hz with hzKm | hzP
        · exact Or.inl (hKm_sub_E₀ hzKm)
        · have hzs : z ∈ qp.val.support := by simpa [P_fin] using hzP
          rcases hqp_sub_E₀_or z hzs with hzE₀ | rfl
          · exact Or.inl hzE₀
          · exact Or.inr hb₁B₀g
      let A := {C : {C : Γ.ComponentCompl (Km : Set G) // (C : Set G).Infinite} // C.val ≠ C₁}
      let B := {E : {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} // E.val ≠ E₀}
      let fA : A → {D : Γ.ComponentCompl (K_next : Set G) // (D : Set G).Infinite} :=
        fun ⟨⟨C, hCinf⟩, hCne⟩ ↦
          have hdisj : Disjoint (C : Set G) (K_next : Set G) := by
            rw [Set.disjoint_left]
            intro x hxC hxKn
            rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hxKn
            rcases hxKn with (hxKm | hxP) | hxB
            · exact C.notMem_of_mem hxC hxKm
            · have hxC₁ : x ∈ C₁ := hKn_sub_C₁ (Or.inl hxP)
              exact Set.disjoint_left.mp
                (SimpleGraph.ComponentCompl.pairwise_disjoint hCne) hxC hxC₁
            · have hxC₁ : x ∈ C₁ := hKn_sub_C₁ (Or.inr hxB)
              exact Set.disjoint_left.mp
                (SimpleGraph.ComponentCompl.pairwise_disjoint hCne) hxC hxC₁
          have hx₀ : C.nonempty.some ∉ (K_next : Set G) :=
            Set.disjoint_left.mp hdisj C.nonempty.some_mem
          let D := Γ.componentComplMk hx₀
          have hCD : (C : Set G) ⊆ (D : Set G) := fun y hyC ↦ by
            obtain ⟨pw, hpw⟩ := C.exists_walk_mem C.nonempty.some_mem hyC
            exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding (Γ.componentComplMk_mem hx₀) pw
              fun z hz hzKn ↦ Set.disjoint_left.mp hdisj (hpw z hz) hzKn
          ⟨D, hCinf.mono hCD⟩
      let fB : B → {D : Γ.ComponentCompl (K_next : Set G) // (D : Set G).Infinite} :=
        fun ⟨⟨E, hEinf⟩, hEne⟩ ↦
          have hdisj : Disjoint (E : Set G) (K_next : Set G) := by
            rw [Set.disjoint_left]
            intro x hxE hxKn
            rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hxKn
            rcases hxKn with (hxKm | hxP) | hxB
            · rcases hKn_sub_E₀ (Or.inl hxKm) with hE₀ | hB
              · exact Set.disjoint_left.mp
                  (SimpleGraph.ComponentCompl.pairwise_disjoint hEne) hxE hE₀
              · exact E.notMem_of_mem hxE hB
            · rcases hKn_sub_E₀ (Or.inr hxP) with hE₀ | hB
              · exact Set.disjoint_left.mp
                  (SimpleGraph.ComponentCompl.pairwise_disjoint hEne) hxE hE₀
              · exact E.notMem_of_mem hxE hB
            · exact E.notMem_of_mem hxE hxB
          have hx₀ : E.nonempty.some ∉ (K_next : Set G) :=
            Set.disjoint_left.mp hdisj E.nonempty.some_mem
          let D := Γ.componentComplMk hx₀
          have hED : (E : Set G) ⊆ (D : Set G) := fun y hyE ↦ by
            obtain ⟨pw, hpw⟩ := E.exists_walk_mem E.nonempty.some_mem hyE
            exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding (Γ.componentComplMk_mem hx₀) pw
              fun z hz hzKn ↦ Set.disjoint_left.mp hdisj (hpw z hz) hzKn
          ⟨D, hEinf.mono hED⟩
      have hE_sub_C₁ : ∀ E : B, (E.val.val : Set G) ⊆ (C₁ : Set G) := fun ⟨⟨E, _⟩, hEne⟩ ↦ by
        obtain ⟨⟨vE, bE⟩, hvE, hbE, hadj⟩ :=
          SimpleGraph.ComponentCompl.exists_adj_boundary_pair hconn.preconnected
            ⟨g, hgB₀g⟩ E
        have hbC₁ : bE ∈ C₁ := hB₀g_sub hbE
        have hsubC : ∀ y ∈ (E : Set G), y ∉ (Km : Set G) := fun y hyE hyKm ↦ by
          have hyE₀ := hKm_sub_E₀ hyKm
          exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hEne) hyE hyE₀
        have hvC₁ : vE ∈ C₁ := SimpleGraph.ComponentCompl.mem_of_adj bE vE hbC₁
          (hsubC vE hvE) hadj.symm
        intro y hyE
        obtain ⟨pw, hpw⟩ := E.exists_walk_mem hvE hyE
        exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding hvC₁ pw fun z hz hzKm ↦
          hsubC z (hpw z hz) hzKm
      have hdisj_AB : ∀ (a : A) (b : B), fA a ≠ fB b := fun a b heq ↦ by
        have hhomA : (fA a).val.hom (Finset.coe_subset.mpr fun x hx ↦
            Finset.mem_union_left _ (Finset.mem_union_left _ hx)) = a.val.val := by
          rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
          refine Set.not_disjoint_iff.mpr ⟨a.val.val.nonempty.some, ?_, a.val.val.nonempty.some_mem⟩
          exact Γ.componentComplMk_mem _
        have hhomB : (fB b).val.hom (Finset.coe_subset.mpr fun x hx ↦
            Finset.mem_union_left _ (Finset.mem_union_left _ hx)) = C₁ := by
          rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
          refine Set.not_disjoint_iff.mpr
            ⟨b.val.val.nonempty.some, ?_, hE_sub_C₁ b b.val.val.nonempty.some_mem⟩
          exact Γ.componentComplMk_mem _
        have hEqC : a.val.val = C₁ := hhomA.symm.trans ((congrArg (fun x ↦
          x.val.hom (Finset.coe_subset.mpr fun z hz ↦
            Finset.mem_union_left _ (Finset.mem_union_left _ hz))) heq).trans hhomB)
        exact a.property hEqC
      have hinjA : Injective fA := fun a₁ a₂ heq ↦ by
        have h1 : (fA a₁).val.hom (Finset.coe_subset.mpr hKm_sub_Kn) = a₁.val.val := by
          rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
          exact Set.not_disjoint_iff.mpr ⟨a₁.val.val.nonempty.some, Γ.componentComplMk_mem _,
            a₁.val.val.nonempty.some_mem⟩
        have h2 : (fA a₂).val.hom (Finset.coe_subset.mpr hKm_sub_Kn) = a₂.val.val := by
          rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
          exact Set.not_disjoint_iff.mpr ⟨a₂.val.val.nonempty.some, Γ.componentComplMk_mem _,
            a₂.val.val.nonempty.some_mem⟩
        have ha : a₁.val.val = a₂.val.val := h1.symm.trans ((congrArg (fun x ↦
          x.val.hom (Finset.coe_subset.mpr hKm_sub_Kn)) heq).trans h2)
        exact Subtype.ext (Subtype.ext ha)
      have hinjB : Injective fB := fun b₁ b₂ heq ↦ by
        have h1 : (fB b₁).val.hom (Finset.coe_subset.mpr hB₀g_sub_Kn) = b₁.val.val := by
          rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
          exact Set.not_disjoint_iff.mpr ⟨b₁.val.val.nonempty.some, Γ.componentComplMk_mem _,
            b₁.val.val.nonempty.some_mem⟩
        have h2 : (fB b₂).val.hom (Finset.coe_subset.mpr hB₀g_sub_Kn) = b₂.val.val := by
          rw [SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint]
          exact Set.not_disjoint_iff.mpr ⟨b₂.val.val.nonempty.some, Γ.componentComplMk_mem _,
            b₂.val.val.nonempty.some_mem⟩
        have hb : b₁.val.val = b₂.val.val := h1.symm.trans ((congrArg (fun x ↦
          x.val.hom (Finset.coe_subset.mpr hB₀g_sub_Kn)) heq).trans h2)
        exact Subtype.ext (Subtype.ext hb)
      have hinjSum : Injective (Sum.elim fA fB) := fun x y hxy ↦ by
        rcases x with a | b <;> rcases y with a' | b'
        · exact congrArg Sum.inl (hinjA hxy)
        · exact absurd hxy (hdisj_AB a b')
        · exact absurd hxy.symm (hdisj_AB a' b)
        · exact congrArg Sum.inr (hinjB hxy)
      have hcardSum : Fintype.card A + Fintype.card B ≤ Fintype.card
          {D : Γ.ComponentCompl (K_next : Set G) // (D : Set G).Infinite} := by
        simpa [Fintype.card_sum] using Fintype.card_le_of_injective _ hinjSum
      have hcardA : Fintype.card A = Fintype.card
          {C : Γ.ComponentCompl (Km : Set G) // (C : Set G).Infinite} - 1 := by
        have heqA : A ≃ {C : {C : Γ.ComponentCompl (Km : Set G) // (C : Set G).Infinite} //
            ¬ C = ⟨C₁, hC₁_inf⟩} :=
          Equiv.subtypeEquiv (Equiv.refl _) fun C ↦ by simp [Subtype.ext_iff]
        rw [Fintype.card_congr heqA, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hcardB : Fintype.card B ≥ 2 := by
        have hcardB_eq : Fintype.card B ≥ Fintype.card
            {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} - 1 := by
          by_cases hE₀inf : (E₀ : Set G).Infinite
          · have heqB : B ≃ {E : {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} //
                ¬ E = ⟨E₀, hE₀inf⟩} :=
              Equiv.subtypeEquiv (Equiv.refl _) fun E ↦ by simp [Subtype.ext_iff]
            rw [Fintype.card_congr heqB, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          · have heqB : B ≃ {E : Γ.ComponentCompl (B₀g : Set G) // (E : Set G).Infinite} :=
              ⟨fun x ↦ x.val, fun x ↦ ⟨x, fun h ↦ hE₀inf (h ▸ x.property)⟩,
                fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
            rw [Fintype.card_congr heqB]
            omega
        omega
      refine ⟨K_next, hK_next_ne, hK_next_conn, ?_⟩
      rw [ENat.card_eq_coe_fintype_card]
      exact ENat.natCast_le_natCast.mpr (by omega)
  refine le_iSup_iff.mpr fun b hb ↦ ?_
  by_contra hlt
  cases b with
  | top => exact hlt le_top
  | coe n =>
    have hm : 3 ≤ max n 3 + 1 := by omega
    obtain ⟨K, _, _, hle⟩ := hstep (max n 3 + 1) hm
    have hK_le := hb K
    have hn1 : ((max n 3 + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hle.trans hK_le
    have hn2 := ENat.natCast_le_natCast.mp hn1
    omega

/-- **Hopf's `{0, 1, 2, ∞}` theorem**: for every finitely generated group $G$,
`Group.groupEndCount G ∈ ({0, 1, 2, ⊤} : Set ℕ∞)`. -/
theorem groupEndCount_mem_hopfSet {G : Type*} [Group G] [Group.FG G] :
    groupEndCount G ∈ ({0, 1, 2, ⊤} : Set ℕ∞) := by
  by_cases h3 : 3 ≤ groupEndCount G
  · simp [groupEndCount_eq_top_of_three_le h3]
  · have hlt : groupEndCount G < 3 := lt_of_not_ge h3
    cases hval : groupEndCount G with
    | top => simp
    | coe n =>
      have hn3 : n < 3 := by
        rw [hval] at hlt
        exact ENat.natCast_lt_natCast.mp hlt
      have hdisj : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hdisj with rfl | rfl | rfl <;> simp

/-- Concrete $0$-ended finite witness: `Group.groupEndCount (Multiplicative (ZMod 2)) = 0`. -/
theorem groupEndCount_zmod2 : groupEndCount (Multiplicative (ZMod 2)) = 0 :=
  groupEndCount_eq_zero_iff_finite.mpr inferInstance

/-- Concrete $1$-ended witness: `Group.groupEndCount (Multiplicative (ℤ × ℤ)) = 1`. -/
theorem groupEndCount_intProd : groupEndCount (Multiplicative (ℤ × ℤ)) = 1 := by
  simpa [groupEndCount_def] using pairEndCount_intProd_bot

/-- Concrete $2$-ended witness: `Group.groupEndCount (Multiplicative ℤ) = 2`. -/
theorem groupEndCount_int : groupEndCount (Multiplicative ℤ) = 2 := by
  simpa [groupEndCount_def] using pairEndCount_int_bot

/-- Concrete $\infty$-ended witness: `Group.groupEndCount (FreeGroup (Fin 2)) = ⊤`. -/
theorem groupEndCount_freeGroup_fin2 : groupEndCount (FreeGroup (Fin 2)) = ⊤ := by
  classical
  let S : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0, FreeGroup.of 1}
  have hFin : S.Finite := (Set.finite_singleton _).insert _
  have hGen : Subgroup.closure S = ⊤ := by
    rw [show S = Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) by
      ext x; simp [S, Fin.exists_fin_two, eq_comm]]
    exact FreeGroup.closure_range_of (Fin 2)
  have hfg : Group.FG (FreeGroup (Fin 2)) := Group.fg_iff.mpr ⟨S, hGen, hFin⟩
  rw [groupEndCount_eq_endCount_rightCayley hFin hGen]
  let Γ := SimpleGraph.rightCayley S
  have h3 : 3 ≤ groupEndCount (FreeGroup (Fin 2)) := by
    rw [groupEndCount_eq_endCount_rightCayley hFin hGen]
    let K₀ : Finset (FreeGroup (Fin 2)) := {1}
    have hcard : 3 ≤ ENat.card {C : Γ.ComponentCompl (K₀ : Set (FreeGroup (Fin 2))) //
        (C : Set (FreeGroup (Fin 2))).Infinite} := by
      let gen : Fin 3 → FreeGroup (Fin 2) :=
        ![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0)⁻¹]
      let ι : Fin 3 → (ℕ → FreeGroup (Fin 2)) := fun i n ↦ gen i ^ (n + 1)
      have hnotK₀ : ∀ (i : Fin 3) (n : ℕ), ι i n ∉ (K₀ : Set (FreeGroup (Fin 2))) := by
        intro i n hmem
        simp only [K₀, Finset.coe_singleton, Set.mem_singleton_iff, ι] at hmem
        have hword : (gen i ^ (n + 1)).toWord = [] := by rw [hmem, FreeGroup.toWord_one]
        fin_cases i
        · simp [gen] at hword
        · simp [gen] at hword
        · have heq : ((FreeGroup.of (0 : Fin 2))⁻¹ ^ (n + 1)) =
              FreeGroup.of 0 ^ (-((n + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, inv_pow]
          dsimp only [gen] at hword
          change ((FreeGroup.of (0 : Fin 2))⁻¹ ^ (n + 1)).toWord = [] at hword
          rw [heq, FreeGroup.toWord_of_zpow] at hword
          simp at hword
          omega
      have hwalk : ∀ (i : Fin 3) (n : ℕ), Γ.Adj (ι i n) (ι i (n + 1)) := by
        intro i n
        rw [SimpleGraph.rightCayley_adj]
        have hstep : ι i (n + 1) = gen i * ι i n := by
          dsimp only [ι]; rw [← pow_succ']
        have hne : ι i n ≠ ι i (n + 1) := fun h ↦ by
          have h1 : gen i = 1 := by
            have := congrArg (· * (ι i n)⁻¹) h
            simpa [hstep, mul_assoc] using this.symm
          fin_cases i <;> [exact FreeGroup.of_ne_one 0 h1; exact FreeGroup.of_ne_one 1 h1;
            exact inv_ne_one.mpr (FreeGroup.of_ne_one 0) h1]
        refine ⟨hne, ?_⟩
        fin_cases i
        · exact ⟨FreeGroup.of 0, by simp [S], Or.inl hstep⟩
        · exact ⟨FreeGroup.of 1, by simp [S], Or.inl hstep⟩
        · refine ⟨FreeGroup.of 0, by simp [S], Or.inr ?_⟩
          change ι 2 n = FreeGroup.of 0 * ι 2 (n + 1)
          dsimp only [ι, gen]
          change (FreeGroup.of (0 : Fin 2))⁻¹ ^ (n + 1) =
            FreeGroup.of 0 * (FreeGroup.of (0 : Fin 2))⁻¹ ^ (n + 1 + 1)
          rw [pow_succ' (FreeGroup.of (0 : Fin 2))⁻¹ (n + 1), ← mul_assoc, mul_inv_cancel,
            one_mul]
      have hmemC : ∀ (i : Fin 3) (n : ℕ),
          ι i n ∈ Γ.componentComplMk (hnotK₀ i 0) := by
        intro i n
        induction n with
        | zero => exact Γ.componentComplMk_mem (hnotK₀ i 0)
        | succ n ih =>
          exact SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hnotK₀ i (n + 1)) (hwalk i n)
      have hinfC : ∀ i : Fin 3, (Γ.componentComplMk (hnotK₀ i 0) :
          Set (FreeGroup (Fin 2))).Infinite := fun i ↦ by
        refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ι i n) (fun m n hmn ↦ ?_)
          (hmemC i)
        have hlen := congrArg (fun w : FreeGroup (Fin 2) ↦ w.toWord.length) hmn
        fin_cases i
        · simp [ι, gen] at hlen; omega
        · simp [ι, gen] at hlen; omega
        · have heq1 : ((FreeGroup.of (0 : Fin 2))⁻¹ ^ (m + 1)) =
              FreeGroup.of 0 ^ (-((m + 1 : ℕ) : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
          have heq2 : ((FreeGroup.of (0 : Fin 2))⁻¹ ^ (n + 1)) =
              FreeGroup.of 0 ^ (-((n + 1 : ℕ) : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
          change (gen 2 ^ (m + 1)).toWord.length = (gen 2 ^ (n + 1)).toWord.length at hlen
          change ((FreeGroup.of (0 : Fin 2))⁻¹ ^ (m + 1)).toWord.length =
            ((FreeGroup.of (0 : Fin 2))⁻¹ ^ (n + 1)).toWord.length at hlen
          rw [heq1, heq2, FreeGroup.toWord_of_zpow, FreeGroup.toWord_of_zpow] at hlen
          simp only [List.length_replicate] at hlen
          omega
      have hgetLast_cons_ne : ∀ (hd : Fin 2 × Bool) (tl : List (Fin 2 × Bool)), tl ≠ [] →
          (hd :: tl).getLast? = tl.getLast? := by
        intro hd tl htl
        cases tl with
        | nil => exact absurd rfl htl
        | cons a l => simp
      have hadj_getLast : ∀ {x y : FreeGroup (Fin 2)}, x ≠ 1 → y ≠ 1 → Γ.Adj x y →
          x.toWord.getLast? = y.toWord.getLast? := by
        intro x y hx1 hy1 hadj
        rw [SimpleGraph.rightCayley_adj] at hadj
        rcases hadj with ⟨_, s, hsS, rfl | rfl⟩
        · have hs_or : s = FreeGroup.of 0 ∨ s = FreeGroup.of 1 := by simpa [S] using hsS
          have hstep : ∀ a : Fin 2, x ≠ 1 → FreeGroup.of a * x ≠ 1 →
              (FreeGroup.of a * x).toWord.getLast? = x.toWord.getLast? := by
            intro a hx1 hax1
            have hx_ne : x.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx1
            rw [FreeGroup.of, FreeGroup.toWord_mk_mul_eq, Bool.not_true]
            split_ifs with h
            · have hx_tail_ne : x.toWord.tail ≠ [] := by
                intro hnil
                have hnil' : (FreeGroup.mk [(a, true)] * x).toWord = [] := by
                  simp [FreeGroup.toWord_mk_mul_eq, h, hnil]
                exact hax1 (FreeGroup.toWord_eq_nil_iff.mp hnil')
              cases hw : x.toWord with
              | nil => exact absurd hw hx_ne
              | cons hd tl =>
                have htl_ne : tl ≠ [] := by simpa [hw] using hx_tail_ne
                rw [List.tail_cons]
                exact (hgetLast_cons_ne hd tl htl_ne).symm
            · exact hgetLast_cons_ne (a, true) x.toWord hx_ne
          rcases hs_or with rfl | rfl
          · exact (hstep 0 hx1 hy1).symm
          · exact (hstep 1 hx1 hy1).symm
        · have hs_or : s = FreeGroup.of 0 ∨ s = FreeGroup.of 1 := by simpa [S] using hsS
          have hstep : ∀ a : Fin 2, y ≠ 1 → FreeGroup.of a * y ≠ 1 →
              (FreeGroup.of a * y).toWord.getLast? = y.toWord.getLast? := by
            intro a hy1 hay1
            have hy_ne : y.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hy1
            rw [FreeGroup.of, FreeGroup.toWord_mk_mul_eq, Bool.not_true]
            split_ifs with h
            · have hy_tail_ne : y.toWord.tail ≠ [] := by
                intro hnil
                have hnil' : (FreeGroup.mk [(a, true)] * y).toWord = [] := by
                  simp [FreeGroup.toWord_mk_mul_eq, h, hnil]
                exact hay1 (FreeGroup.toWord_eq_nil_iff.mp hnil')
              cases hw : y.toWord with
              | nil => exact absurd hw hy_ne
              | cons hd tl =>
                have htl_ne : tl ≠ [] := by simpa [hw] using hy_tail_ne
                rw [List.tail_cons]
                exact (hgetLast_cons_ne hd tl htl_ne).symm
            · exact hgetLast_cons_ne (a, true) y.toWord hy_ne
          rcases hs_or with rfl | rfl
          · exact hstep 0 hy1 hx1
          · exact hstep 1 hy1 hx1
      have hwalk_getLast : ∀ {x y : FreeGroup (Fin 2)} (pw : Γ.Walk x y),
          (∀ z ∈ pw.support, z ≠ 1) → x.toWord.getLast? = y.toWord.getLast? := by
        intro x y pw hne
        induction pw with
        | nil => rfl
        | @cons u v z hadj q ih =>
          exact (hadj_getLast (hne u (SimpleGraph.Walk.cons hadj q).start_mem_support)
            (hne v (List.mem_cons_of_mem u q.start_mem_support)) hadj).trans
            (ih fun w hw ↦ hne w (List.mem_cons_of_mem u hw))
      have hinjC : Injective (fun i : Fin 3 ↦ (⟨Γ.componentComplMk (hnotK₀ i 0), hinfC i⟩ :
          {C : Γ.ComponentCompl (K₀ : Set (FreeGroup (Fin 2))) //
            (C : Set (FreeGroup (Fin 2))).Infinite})) := fun i j heq ↦ by
        have hmem_ij : ι i 0 ∈ Γ.componentComplMk (hnotK₀ j 0) := by
          have h1 := congrArg Subtype.val heq
          dsimp only at h1
          rw [← h1]
          exact Γ.componentComplMk_mem (hnotK₀ i 0)
        obtain ⟨pw, hpw⟩ := (Γ.componentComplMk (hnotK₀ j 0)).exists_walk_mem
          (Γ.componentComplMk_mem (hnotK₀ j 0)) hmem_ij
        have hgl := hwalk_getLast pw fun z hz hz1 ↦
          (Γ.componentComplMk (hnotK₀ j 0)).notMem_of_mem (hpw z hz) (by simp [K₀, hz1])
        fin_cases i <;> fin_cases j <;>
          first | rfl | (simp [ι, gen, FreeGroup.invRev] at hgl)
      calc (3 : ℕ∞) = ENat.card (Fin 3) := by simp
        _ ≤ ENat.card {C : Γ.ComponentCompl (K₀ : Set (FreeGroup (Fin 2))) //
            (C : Set (FreeGroup (Fin 2))).Infinite} := ENat.card_le_card_of_injective hinjC
    exact hcard.trans (SimpleGraph.card_infinite_componentCompl_le_endCount Γ K₀)
  have htop := groupEndCount_eq_top_of_three_le h3
  rwa [groupEndCount_eq_endCount_rightCayley hFin hGen] at htop

end GroupEnds

end Group
