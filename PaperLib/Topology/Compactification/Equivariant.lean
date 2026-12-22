module

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import PaperLib.Topology.Compactification.Samuel

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Equivariant Uniformities, Maximal G-Compactifications, and the Roelcke Compactification

This module develops Megrelishvili's theory of equiuniformities and `G`-Tychonoff spaces,
Samuel-type equivariant extensions of continuous group actions, the universal maximal
`G`-compactification `MaximalGCompactification G X`, involutive conjugate actions (`invAction`),
and the Roelcke compactification `RoelckeCompactification G` under standard Lean axioms:

1. **Equiuniformities, `G`-Tychonoff spaces, and precompact replicas**: `IsEquiuniformity G u`
   combines uniform continuity of translations `g • ·` with identity-neighborhood uniform
   displacement; we prove one-sided and bilateral entourage-translation criteria, automatic joint
   continuity `IsEquiuniformity.continuousSMul`, compactness automaticity
   `isEquiuniformity_of_compactSpace`, stability under `comap`, `inf`, `sInf`, and
   `precompactReplica`, and construct `maximalEquiuniformity G X` on `IsGTychonoffSpace G X`.
2. **Continuous extension of group actions and `MaximalGCompactification`**:
   `mulActionOfDenseRange` and `continuousMulAction_of_denseRange` extend monoid actions along
   dense maps into Hausdorff spaces; every equiuniformity induces a continuous `G`-action on
   `UniformSpace.SamuelCompactification u`; and `MaximalGCompactification G X` is the universal
   compact Hausdorff `G`-space receiving continuous `G`-equivariant maps from `G`-Tychonoff `X`.
3. **Involutive conjugate actions and inverse equiuniformities**: for an involution `s : X → X`,
   `invAction s g x = s (g • s x)` defines a dual `G`-action with `(invAction s)* = (· • ·)`,
   equivariance transfer, pullback `IsEquiuniformity.comap_involutive`, and `u ⊓ u.comap s`.
4. **Topological group self-actions and `RoelckeCompactification`**: for left multiplication on a
   topological group `G`, `rightUniformSpace G = maximalEquiuniformity G G`, while
   `twoSidedUniformSpace G` is an equiuniformity iff `IsSINGroup G`. Meanwhile,
   `roelckeUniformSpace G` is an equiuniformity for `(g, h) ↦ g * h` and `(g, h) ↦ h * g⁻¹`,
   bi-equivariant maps are Roelcke-uniformly continuous, and `RoelckeCompactification G` dominates
   all `IsInvolutiveGCompactification` and `IsBiEquivariantCompactification` compactifications of
   `G`, coinciding with `MaximalGCompactification G G` when `IsSINGroup G`.
5. **Nontrivial witnesses**: `Circle`, `Multiplicative ℝ`, `Multiplicative ℤ`, and `GL(2, ℝ)`.

## Main declarations

- `TopologicalSpace.IsEquiuniformity`, `TopologicalSpace.IsEquiuniformity.continuousSMul`,
  `TopologicalSpace.isEquiuniformity_of_compactSpace`, `TopologicalSpace.IsEquiuniformity.comap`,
  `TopologicalSpace.IsEquiuniformity.inf`, `TopologicalSpace.IsEquiuniformity.sInf`,
  `TopologicalSpace.IsEquiuniformity.precompactReplica`, `TopologicalSpace.IsGTychonoffSpace`,
  `TopologicalSpace.maximalEquiuniformity`
- `TopologicalSpace.mulActionOfDenseRange`, `TopologicalSpace.continuousMulAction_of_denseRange`,
  `TopologicalSpace.isEquiuniformity_samuelCompactification`,
  `TopologicalSpace.MaximalGCompactification`, `TopologicalSpace.maximalGCompactificationUnit`,
  `TopologicalSpace.MaximalGCompactification.extend`
- `TopologicalSpace.invAction`, `TopologicalSpace.invActionSMul`,
  `TopologicalSpace.invActionMulAction`, `TopologicalSpace.continuousSMul_invAction`,
  `TopologicalSpace.map_invAction`, `TopologicalSpace.IsEquiuniformity.comap_involutive`,
  `TopologicalSpace.IsEquiuniformity.inf_comap_involutive`
- `TopologicalSpace.isEquiuniformity_rightUniformSpace`,
  `TopologicalSpace.maximalEquiuniformity_self_eq_rightUniformSpace`,
  `TopologicalSpace.isEquiuniformity_twoSidedUniformSpace_iff_isSINGroup`,
  `TopologicalSpace.isEquiuniformity_roelckeUniformSpace`,
  `TopologicalSpace.isEquiuniformity_roelckeUniformSpace_invAction`,
  `TopologicalSpace.uniformContinuous_roelcke_of_biEquivariant`,
  `TopologicalSpace.RoelckeCompactification`, `TopologicalSpace.roelckeUnit`,
  `TopologicalSpace.roelckeInv`, `TopologicalSpace.IsGCompactification`,
  `TopologicalSpace.IsBiEquivariantCompactification`,
  `TopologicalSpace.IsInvolutiveGCompactification`,
  `TopologicalSpace.le_roelckeCompactification_of_isBiEquivariantCompactification`,
  `TopologicalSpace.maximalGCompactificationEquivRoelckeOfSIN`

## References

* K. L. Kozlov, A. G. Leiderman, *On two methods of constructing compactifications of
  topological groups*, arXiv:2507.10353 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v

open Filter Function Set Topology
open scoped Pointwise Uniformity SetRel

namespace TopologicalSpace

/-! ### 1. Equiuniformities, `G`-Tychonoff spaces, and precompact replicas -/

/-- Megrelishvili's **equiuniformity** predicate for an action of `G` with unit `1 : G` on `(X, u)`:
every translation `x ↦ g • x` is `u`-uniformly continuous, and for each `E ∈ 𝓤[u]` some
`O ∈ 𝓝 (1 : G)` displaces all points within `E`. -/
def IsEquiuniformity (G : Type*) {X : Type*} [One G] [TopologicalSpace G] [SMul G X]
    (u : UniformSpace X) : Prop :=
  (∀ g : G, UniformContinuous[u, u] (g • ·)) ∧
    ∀ E ∈ 𝓤[u], ∃ O ∈ 𝓝 (1 : G), ∀ g ∈ O, ∀ x : X, (x, g • x) ∈ E

section EquiuniformityBasic

variable {G X : Type*} [One G] [TopologicalSpace G] [SMul G X]

theorem isEquiuniformity_def (u : UniformSpace X) :
    IsEquiuniformity G u = ((∀ g : G, UniformContinuous[u, u] (g • ·)) ∧
      ∀ E ∈ 𝓤[u], ∃ O ∈ 𝓝 (1 : G), ∀ g ∈ O, ∀ x : X, (x, g • x) ∈ E) := by rfl

@[simp]
theorem isEquiuniformity_iff {u : UniformSpace X} :
    IsEquiuniformity G u ↔ (∀ g : G, UniformContinuous[u, u] (g • ·)) ∧
      ∀ E ∈ 𝓤[u], ∃ O ∈ 𝓝 (1 : G), ∀ g ∈ O, ∀ x : X, (x, g • x) ∈ E := by rfl

/-- Uniform continuity of `x ↦ g • x` for an equiuniformity `u`. -/
theorem IsEquiuniformity.uniformContinuous_const_smul {u : UniformSpace X}
    (hu : IsEquiuniformity G u) (g : G) : UniformContinuous[u, u] (g • ·) := hu.1 g

/-- Identity-neighborhood uniform displacement for an equiuniformity `u`. -/
theorem IsEquiuniformity.exists_nhds_one {u : UniformSpace X} (hu : IsEquiuniformity G u)
    {E : Set (X × X)} (hE : E ∈ 𝓤[u]) : ∃ O ∈ 𝓝 (1 : G), ∀ g ∈ O, ∀ x : X, (x, g • x) ∈ E :=
  hu.2 E hE

/-- Equivalence between `IsEquiuniformity` and Megrelishvili's right entourage-translation
boundedness condition. -/
theorem isEquiuniformity_iff_entourage_smul_right {u : UniformSpace X} :
    IsEquiuniformity G u ↔ (∀ g : G, UniformContinuous[u, u] (g • ·)) ∧
      ∀ E ∈ 𝓤[u], ∃ O ∈ 𝓝 (1 : G), ∃ V ∈ 𝓤[u], ∀ g ∈ O, ∀ x y : X,
        (x, y) ∈ V → (x, g • y) ∈ E := by
  refine and_congr_right fun _ ↦ ⟨fun hB E hE ↦ ?_, fun hB E hE ↦ ?_⟩
  · rcases @comp_mem_uniformity_sets X u E hE with ⟨V, hV, hcomp⟩
    rcases hB V hV with ⟨O, hO, hOV⟩
    exact ⟨O, hO, V, hV, fun g hg x y hxy ↦ hcomp ⟨y, hxy, hOV g hg y⟩⟩
  · rcases hB E hE with ⟨O, hO, V, hV, hOV⟩
    exact ⟨O, hO, fun g hg x ↦ hOV g hg x x (@refl_mem_uniformity X u x V hV)⟩

/-- The indiscrete uniformity `⊤` on `X` is an equiuniformity for any action. -/
theorem isEquiuniformity_top : IsEquiuniformity G (⊤ : UniformSpace X) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · rw [@top_uniformity X, mem_top] at hE; simp [hE]
  · rw [@top_uniformity X, mem_top] at hE
    exact ⟨Set.univ, univ_mem, fun _ _ x ↦ by simp [hE]⟩

/-- Pulling back an equiuniformity along a `G`-equivariant map yields an equiuniformity. -/
theorem IsEquiuniformity.comap {Y : Type*} [SMul G Y] {uY : UniformSpace Y}
    (huY : IsEquiuniformity G uY) {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    IsEquiuniformity G (UniformSpace.comap f uY) := by
  refine ⟨fun g ↦ ?_, fun E hE ↦ ?_⟩
  · rw [uniformContinuous_iff_le_comap, ← UniformSpace.comap_comap]
    have hcomp : f ∘ (g • ·) = (g • ·) ∘ f := funext (hf g)
    rw [hcomp, UniformSpace.comap_comap]
    exact UniformSpace.comap_monotone (uniformContinuous_iff_le_comap.mp (huY.1 g))
  · rcases mem_comap.mp hE with ⟨E', hE', hsub⟩
    rcases huY.2 E' hE' with ⟨O, hO, hOE'⟩
    refine ⟨O, hO, fun g hg x ↦ hsub ?_⟩
    change (f x, f (g • x)) ∈ E'; rw [hf g x]; exact hOE' g hg (f x)

/-- Binary infimum of two equiuniformities is an equiuniformity. -/
theorem IsEquiuniformity.inf {u₁ u₂ : UniformSpace X} (hu₁ : IsEquiuniformity G u₁)
    (hu₂ : IsEquiuniformity G u₂) : IsEquiuniformity G (u₁ ⊓ u₂) := by
  refine ⟨fun g ↦ ?_, fun E hE ↦ ?_⟩
  · rw [uniformContinuous_iff_le_comap, UniformSpace.comap_inf]
    exact inf_le_inf (uniformContinuous_iff_le_comap.mp (hu₁.1 g))
      (uniformContinuous_iff_le_comap.mp (hu₂.1 g))
  · rcases mem_inf_iff_superset.mp hE with ⟨E₁, hE₁, E₂, hE₂, hsub⟩
    rcases hu₁.2 E₁ hE₁ with ⟨O₁, hO₁, h1⟩
    rcases hu₂.2 E₂ hE₂ with ⟨O₂, hO₂, h2⟩
    exact ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, fun g ⟨hg₁, hg₂⟩ x ↦ hsub ⟨h1 g hg₁ x, h2 g hg₂ x⟩⟩

/-- Arbitrary infimum of a family of equiuniformities is an equiuniformity. -/
theorem IsEquiuniformity.sInf {S : Set (UniformSpace X)} (hS : ∀ u ∈ S, IsEquiuniformity G u) :
    IsEquiuniformity G (sInf S) := by
  refine ⟨fun g ↦ ?_, fun E hE ↦ ?_⟩
  · rw [uniformContinuous_iff_le_comap, sInf_eq_iInf', UniformSpace.comap_iInf]
    exact iInf_mono fun u ↦ uniformContinuous_iff_le_comap.mp ((hS u.val u.property).1 g)
  · rw [sInf_eq_iInf', iInf_uniformity, Filter.mem_iInf] at hE
    rcases hE with ⟨I, hfin, V, hV, rfl⟩
    have : Finite I := hfin.to_subtype
    choose O hO hOV using fun (i : I) ↦ (hS i.val.val i.val.property).2 (V i) (hV i)
    exact ⟨⋂ i : I, O i, iInter_mem.mpr hO,
      fun g hg x ↦ mem_iInter.mpr fun i ↦ hOV i g ((mem_iInter.mp hg) i) x⟩

/-- Samuel's precompact replica `UniformSpace.precompactReplica u` preserves `IsEquiuniformity`. -/
theorem IsEquiuniformity.precompactReplica {u : UniformSpace X} (hu : IsEquiuniformity G u) :
    IsEquiuniformity G (UniformSpace.precompactReplica u) :=
  ⟨fun g ↦ (hu.1 g).precompactReplica,
    fun E hE ↦ hu.2 E (UniformSpace.le_precompactReplica u hE)⟩

end EquiuniformityBasic

/-- Equivalence between `IsEquiuniformity` and Megrelishvili's bilateral entourage-translation
boundedness condition for a monoid action. -/
theorem isEquiuniformity_iff_entourage_smul_both {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MulAction G X] {u : UniformSpace X} :
    IsEquiuniformity G u ↔ (∀ g : G, UniformContinuous[u, u] (g • ·)) ∧
      ∀ E ∈ 𝓤[u], ∃ O ∈ 𝓝 (1 : G), ∃ V ∈ 𝓤[u], ∀ g ∈ O, ∀ h ∈ O, ∀ x y : X,
        (x, y) ∈ V → (g • x, h • y) ∈ E := by
  refine and_congr_right fun _ ↦ ⟨fun hB E hE ↦ ?_, fun hB E hE ↦ ?_⟩
  · rcases @comp_mem_uniformity_sets X u E hE with ⟨W, hW, hWW⟩
    rcases @comp_symm_of_uniformity X u W hW with ⟨V, hV, hsymm, hVV⟩
    rcases hB V hV with ⟨O, hO, hOV⟩
    exact ⟨O, hO, V, hV, fun g hg h hh x y hxy ↦ hWW ⟨y, hVV ⟨x, hsymm (hOV g hg x), hxy⟩,
      hVV ⟨y, @refl_mem_uniformity X u y V hV, hOV h hh y⟩⟩⟩
  · rcases hB E hE with ⟨O, hO, V, hV, hOV⟩
    refine ⟨O, hO, fun g hg x ↦ ?_⟩
    simpa [one_smul] using hOV 1 (mem_of_mem_nhds hO) g hg x x (@refl_mem_uniformity X u x V hV)

/-- Every equiuniformity for a `MulAction` of a topological group `G` on `X` renders the action
`G × X → X` jointly continuous with respect to `u.toTopologicalSpace`. -/
theorem IsEquiuniformity.continuousSMul {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] {u : UniformSpace X} (hu : IsEquiuniformity G u) :
    @ContinuousSMul G X _ _ u.toTopologicalSpace := by
  let _ : UniformSpace X := u
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨g₀, x₀⟩ ↦ ?_⟩
  rw [ContinuousAt, @nhds_eq_comap_uniformity X u (g₀ • x₀), tendsto_comap_iff]
  intro E hE
  have huc : Tendsto (Prod.map (g₀ • ·) (g₀ • ·)) (𝓤 X) (𝓤 X) := hu.1 g₀
  rcases (isEquiuniformity_iff_entourage_smul_right.mp hu).2 _ (huc hE) with ⟨O, hO, V, hV, hOV⟩
  have hcont_mul : ContinuousAt (fun g : G ↦ g₀⁻¹ * g) g₀ := by fun_prop
  have hN : (fun g : G ↦ g₀⁻¹ * g) ⁻¹' O ∈ 𝓝 g₀ :=
    hcont_mul.preimage_mem_nhds (by simpa using hO)
  have hVx : {x : X | (x₀, x) ∈ V} ∈ 𝓝 x₀ := by
    rw [@nhds_eq_comap_uniformity X u x₀]; exact preimage_mem_comap hV
  rw [nhds_prod_eq]
  refine mem_map.mpr (mem_of_superset (prod_mem_prod hN hVx) fun ⟨g, x⟩ ⟨hg, hx⟩ ↦ ?_)
  have hstep : (x₀, (g₀⁻¹ * g) • x) ∈ Prod.map (g₀ • ·) (g₀ • ·) ⁻¹' E := hOV _ hg x₀ x hx
  simpa [Prod.map, smul_smul] using hstep

private lemma entourage_mem_nhds_diag {X : Type*} [UniformSpace X] {E : Set (X × X)}
    (hE : E ∈ 𝓤 X) (x : X) : E ∈ 𝓝 (x, x) := by
  rcases comp_symm_of_uniformity hE with ⟨V, hV, hsymm, hVV⟩
  have hVx : {y : X | (x, y) ∈ V} ∈ 𝓝 x := by
    rw [nhds_eq_comap_uniformity]; exact preimage_mem_comap hV
  rw [nhds_prod_eq]
  exact mem_of_superset (prod_mem_prod hVx hVx) fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ hVV ⟨x, hsymm ha, hb⟩

/-- On a compact space `(X, u)` carrying a continuous monoid action of `G`, `u` is automatically an
equiuniformity. -/
theorem isEquiuniformity_of_compactSpace {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MulAction G X] (u : UniformSpace X) [hcomp : @CompactSpace X u.toTopologicalSpace]
    [hsmul : @ContinuousSMul G X _ _ u.toTopologicalSpace] : IsEquiuniformity G u := by
  let _ : UniformSpace X := u
  refine ⟨fun g ↦ CompactSpace.uniformContinuous_of_continuous
    (hsmul.continuous_smul.comp (continuous_const.prodMk continuous_id)), fun E hE ↦ ?_⟩
  have hcont : Continuous (fun p : G × X ↦ (p.2, p.1 • p.2)) :=
    continuous_snd.prodMk hsmul.continuous_smul
  have hnhds : ∀ x : X, ∃ O ∈ 𝓝 (1 : G), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ g ∈ O, ∀ y ∈ U, (y, g • y) ∈ E := fun x ↦ by
    have hpre : (fun p : G × X ↦ (p.2, p.1 • p.2)) ⁻¹' E ∈ 𝓝 (1, x) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [one_smul] using entourage_mem_nhds_diag hE x)
    rw [nhds_prod_eq] at hpre
    rcases mem_prod_iff.mp hpre with ⟨O, hO, V, hV, hsub⟩
    rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUopen, hxU⟩
    exact ⟨O, hO, U, hUopen, hxU, fun g hg y hy ↦ hsub (mk_mem_prod hg (hUV hy))⟩
  choose O hO U hUopen hxU hEsub using hnhds
  rcases isCompact_univ.elim_nhds_subcover U (fun x _ ↦ (hUopen x).mem_nhds (hxU x)) with
    ⟨t, _, ht⟩
  refine ⟨⋂ x ∈ t, O x, (biInter_finset_mem t).mpr fun x _ ↦ hO x, fun g hg y ↦ ?_⟩
  rcases mem_iUnion₂.mp (ht (mem_univ y)) with ⟨x, hxt, hyU⟩
  exact hEsub x g ((mem_iInter₂.mp hg) x hxt) y hyU

section GTychonoffAndMaximal

/-- A topological space `X` with an action of `G` is **`G`-Tychonoff** if its topology is induced
by at least one equiuniformity. -/
def IsGTychonoffSpace (G X : Type*) [One G] [TopologicalSpace G] [TopologicalSpace X] [SMul G X] :
    Prop :=
  ∃ u : UniformSpace X, u.toTopologicalSpace = ‹TopologicalSpace X› ∧ IsEquiuniformity G u

/-- Every `G`-Tychonoff action of a topological group `G` is jointly continuous. -/
theorem IsGTychonoffSpace.continuousSMul {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] (h : IsGTychonoffSpace G X) :
    ContinuousSMul G X := by
  rcases h with ⟨u, htop, hu⟩; have hc := hu.continuousSMul; rwa [htop] at hc

/-- Every compact Hausdorff space carrying a continuous monoid action of `G` is `G`-Tychonoff. -/
theorem isGTychonoffSpace_of_compactSpace (G X : Type*) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] :
    IsGTychonoffSpace G X :=
  ⟨uniformSpaceOfCompactR1, rfl, isEquiuniformity_of_compactSpace uniformSpaceOfCompactR1⟩

/-- The **maximal (finest) compatible equiuniformity** on a topological `G`-space `X`. -/
@[instance_reducible]
noncomputable def maximalEquiuniformity (G X : Type*) [One G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] : UniformSpace X :=
  sInf { u : UniformSpace X | u.toTopologicalSpace = ‹TopologicalSpace X› ∧ IsEquiuniformity G u }

private lemma sInf_toTopologicalSpace_eq_of_nonempty {X : Type*} {τ : TopologicalSpace X}
    {S : Set (UniformSpace X)} (hne : S.Nonempty) (hS : ∀ u ∈ S, u.toTopologicalSpace = τ) :
    (sInf S).toTopologicalSpace = τ := by
  have : Nonempty S := hne.to_subtype
  rw [sInf_eq_iInf', UniformSpace.toTopologicalSpace_iInf]
  have hcongr : (⨅ u : S, u.val.toTopologicalSpace) = ⨅ _ : S, τ :=
    iInf_congr fun u ↦ hS u.val u.property
  rw [hcongr, iInf_const]

section GTychonoffExplicit

variable (G X : Type*) [One G] [TopologicalSpace G] [TopologicalSpace X] [SMul G X]

theorem isGTychonoffSpace_def : IsGTychonoffSpace G X =
    ∃ u : UniformSpace X, u.toTopologicalSpace = ‹TopologicalSpace X› ∧ IsEquiuniformity G u := by
  rfl

theorem maximalEquiuniformity_def : maximalEquiuniformity G X =
    sInf { u : UniformSpace X |
      u.toTopologicalSpace = ‹TopologicalSpace X› ∧ IsEquiuniformity G u } := by rfl

/-- `maximalEquiuniformity G X` is always an equiuniformity on `X`. -/
theorem isEquiuniformity_maximalEquiuniformity : IsEquiuniformity G (maximalEquiuniformity G X) :=
  IsEquiuniformity.sInf fun _ hu ↦ hu.2

end GTychonoffExplicit

section GTychonoffAPI

variable {G X : Type*} [One G] [TopologicalSpace G] [TopologicalSpace X] [SMul G X]

@[simp]
theorem isGTychonoffSpace_iff : IsGTychonoffSpace G X ↔
    ∃ u : UniformSpace X, u.toTopologicalSpace = ‹TopologicalSpace X› ∧ IsEquiuniformity G u := by
  rfl

/-- Every separated (`T0Space`) `G`-Tychonoff space is Tychonoff (`T35Space`). -/
theorem IsGTychonoffSpace.t35Space [hT0 : T0Space X] (h : IsGTychonoffSpace G X) : T35Space X := by
  rcases h with ⟨u, htop, _⟩; subst htop
  exact (@UniformSpace.isHausdorffCompactification_samuelUnit X u hT0).t35Space

/-- `maximalEquiuniformity G X` refines (`≤`) every compatible equiuniformity on `X`. -/
theorem maximalEquiuniformity_le {u : UniformSpace X}
    (htop : u.toTopologicalSpace = ‹TopologicalSpace X›) (hu : IsEquiuniformity G u) :
    maximalEquiuniformity G X ≤ u := sInf_le ⟨htop, hu⟩

/-- On a `G`-Tychonoff space `X`, `maximalEquiuniformity G X` induces the original topology. -/
theorem maximalEquiuniformity_toTopologicalSpace_eq (h : IsGTychonoffSpace G X) :
    (maximalEquiuniformity G X).toTopologicalSpace = ‹TopologicalSpace X› :=
  sInf_toTopologicalSpace_eq_of_nonempty h fun _ hu ↦ hu.1

/-- A `G`-space `X` is `G`-Tychonoff iff `maximalEquiuniformity G X` induces its topology. -/
theorem isGTychonoffSpace_iff_maximalEquiuniformity_toTopologicalSpace_eq :
    IsGTychonoffSpace G X ↔ (maximalEquiuniformity G X).toTopologicalSpace = ‹TopologicalSpace X› :=
  ⟨maximalEquiuniformity_toTopologicalSpace_eq,
    fun htop ↦ ⟨maximalEquiuniformity G X, htop, isEquiuniformity_maximalEquiuniformity G X⟩⟩

end GTychonoffAPI

end GTychonoffAndMaximal

/-! ### 2. Continuous extension of group actions and the maximal `G`-compactification -/

section ActionExtensionAndMaximalGCompactification

/-- Extension of a `MulAction G X` along a dense-range map `j : X → Y` into a Hausdorff space `Y`
carrying `SMul G Y` by continuous transformations `y ↦ g • y` intertwined by `j`. -/
@[instance_reducible]
def mulActionOfDenseRange {G X Y : Type*} [Monoid G] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [SMul G Y] {j : X → Y} (hj : DenseRange j)
    (hcont : ∀ g : G, Continuous (fun y : Y ↦ g • y))
    (hcomm : ∀ (g : G) (x : X), g • j x = j (g • x)) : MulAction G Y where
  smul := (· • ·)
  one_smul y := congrFun (hj.equalizer (hcont 1) continuous_id
    (funext fun x ↦ by simp [Function.comp_apply, hcomm])) y
  mul_smul g h y := congrFun (hj.equalizer (hcont (g * h)) ((hcont g).comp (hcont h))
    (funext fun x ↦ by simp [Function.comp_apply, hcomm, mul_smul])) y

/-- If `θ : G × Y → Y` is continuous into a Hausdorff space `Y` and agrees with a `MulAction G X`
along a dense-range map `j : X → Y`, then `θ` satisfies the monoid action laws on `Y`. -/
theorem continuousMulAction_of_denseRange {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace Y] [T2Space Y] [MulAction G X] {j : X → Y} (hj : DenseRange j)
    {θ : G × Y → Y} (hθ : Continuous θ) (hcomm : ∀ (g : G) (x : X), θ (g, j x) = j (g • x)) :
    (∀ y : Y, θ (1, y) = y) ∧ ∀ (g h : G) (y : Y), θ (g * h, y) = θ (g, θ (h, y)) := by
  let instS : SMul G Y := ⟨fun g y ↦ θ (g, y)⟩
  have hcont : ∀ g : G, Continuous (fun y : Y ↦ θ (g, y)) := fun g ↦
    hθ.comp (continuous_const.prodMk continuous_id)
  let instM : MulAction G Y := @mulActionOfDenseRange G X Y _ _ _ _ instS j hj hcont hcomm
  exact ⟨instM.one_smul, instM.mul_smul⟩

/-- Canonical induced scalar operation of `G` on `UniformSpace.SamuelCompactification u`. -/
noncomputable instance instSMulSamuelCompactification {G : Type*} {X : Type u} [SMul G X]
    (u : UniformSpace X) : SMul G (UniformSpace.SamuelCompactification u) where
  smul g := UniformSpace.SamuelCompactification.map u u (g • ·)

theorem smul_samuelCompactification_def {G : Type*} {X : Type u} [SMul G X]
    (u : UniformSpace X) (g : G) (z : UniformSpace.SamuelCompactification u) :
    g • z = UniformSpace.SamuelCompactification.map u u (g • ·) z := by rfl

/-- Equivariance of `UniformSpace.samuelUnit u` whenever `g • ·` is `u`-uniformly continuous. -/
theorem smul_samuelUnit {G : Type*} {X : Type u} [SMul G X] {u : UniformSpace X} {g : G}
    (hg : UniformContinuous[u, u] (g • ·)) (x : X) :
    g • UniformSpace.samuelUnit u x = UniformSpace.samuelUnit u (g • x) :=
  UniformSpace.SamuelCompactification.map_samuelUnit hg x

private lemma exists_closed_entourage_subset {Z : Type*} [UniformSpace Z] {E : Set (Z × Z)}
    (hE : E ∈ 𝓤 Z) : ∃ F ∈ 𝓤 Z, IsClosed F ∧ F ⊆ E := by
  rcases comp_mem_uniformity_sets hE with ⟨W, hW, hWW⟩
  rcases comp_symm_of_uniformity hW with ⟨V, hV, hsymm, hVV⟩
  refine ⟨closure V, mem_of_superset hV subset_closure, isClosed_closure, fun ⟨a, b⟩ hab ↦ ?_⟩
  have hnhds (z : Z) : {z' : Z | (z, z') ∈ V} ∈ 𝓝 z := by
    rw [nhds_eq_comap_uniformity]; exact preimage_mem_comap hV
  have hprod : {a' : Z | (a, a') ∈ V} ×ˢ {b' : Z | (b, b') ∈ V} ∈ 𝓝 (a, b) := by
    rw [nhds_prod_eq]; exact prod_mem_prod (hnhds a) (hnhds b)
  rcases mem_closure_iff_nhds.mp hab _ hprod with ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hab'⟩
  exact hWW ⟨b', hVV ⟨a', ha', hab'⟩, hVV ⟨b', refl_mem_uniformity hV, hsymm hb'⟩⟩

/-- If `u` is an equiuniformity on `X`, then the canonical completion uniformity on
`UniformSpace.SamuelCompactification u` is also an equiuniformity. -/
theorem isEquiuniformity_samuelCompactification {G : Type*} {X : Type u} [One G]
    [TopologicalSpace G] [SMul G X] {u : UniformSpace X} (hu : IsEquiuniformity G u) :
    IsEquiuniformity G (inferInstance : UniformSpace (UniformSpace.SamuelCompactification u)) := by
  refine ⟨fun g ↦ UniformSpace.SamuelCompactification.uniformContinuous_map u u (g • ·),
    fun E hE ↦ ?_⟩
  rcases exists_closed_entourage_subset hE with ⟨F, hF, hFclosed, hFE⟩
  rcases hu.2 _ (UniformSpace.uniformContinuous_samuelUnit u hF) with ⟨O, hO, hOF⟩
  refine ⟨O, hO, fun g hg z ↦ hFE ?_⟩
  have hcl : IsClosed {z : UniformSpace.SamuelCompactification u | (z, g • z) ∈ F} :=
    hFclosed.preimage (continuous_id.prodMk
      (UniformSpace.SamuelCompactification.continuous_map u u (g • ·)))
  exact UniformSpace.SamuelCompactification.induction_on z hcl fun x ↦ by
    rw [smul_samuelUnit (hu.1 g) x]; exact hOF g hg x

/-- Extending `MulAction G X` to `UniformSpace.SamuelCompactification u` whenever each `g • ·` is
`u`-uniformly continuous. -/
@[instance_reducible]
noncomputable def mulActionSamuelCompactification {G : Type*} {X : Type u} [Monoid G]
    [MulAction G X] {u : UniformSpace X} (hu : ∀ g : G, UniformContinuous[u, u] (g • ·)) :
    MulAction G (UniformSpace.SamuelCompactification u) :=
  mulActionOfDenseRange (UniformSpace.denseRange_samuelUnit u)
    (fun g ↦ UniformSpace.SamuelCompactification.continuous_map u u (g • ·))
    (fun g x ↦ smul_samuelUnit (hu g) x)

/-- When `u` is an equiuniformity for a `MulAction` of a topological group `G` on `X`, the induced
action of `G` on `UniformSpace.SamuelCompactification u` is jointly continuous. -/
theorem continuousSMul_samuelCompactification {G : Type*} {X : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] {u : UniformSpace X}
    (hu : IsEquiuniformity G u) : ContinuousSMul G (UniformSpace.SamuelCompactification u) := by
  let _ := mulActionSamuelCompactification hu.uniformContinuous_const_smul
  exact (isEquiuniformity_samuelCompactification hu).continuousSMul

/-- The **maximal (universal) `G`-compactification** `β_G X` of a topological `G`-space `X`,
constructed as the Samuel compactification of `(X, maximalEquiuniformity G X)`. -/
@[expose]
def MaximalGCompactification (G : Type*) (X : Type u) [One G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] : Type u :=
  UniformSpace.SamuelCompactification (maximalEquiuniformity G X)

namespace MaximalGCompactification

section Instances

variable (G : Type*) (X : Type u) [One G] [TopologicalSpace G] [TopologicalSpace X] [SMul G X]

/-- Canonical uniform structure on `MaximalGCompactification G X`. -/
noncomputable instance instUniformSpace : UniformSpace (MaximalGCompactification G X) :=
  UniformSpace.SamuelCompactification.instUniformSpace (maximalEquiuniformity G X)

/-- `MaximalGCompactification G X` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (MaximalGCompactification G X) :=
  UniformSpace.SamuelCompactification.instCompleteSpace (maximalEquiuniformity G X)

/-- `MaximalGCompactification G X` is separated (`T0Space`, hence `T2Space` and `T4Space`). -/
instance instT0Space : T0Space (MaximalGCompactification G X) :=
  UniformSpace.SamuelCompactification.instT0Space (maximalEquiuniformity G X)

/-- `MaximalGCompactification G X` is compact. -/
instance instCompactSpace : CompactSpace (MaximalGCompactification G X) :=
  UniformSpace.SamuelCompactification.instCompactSpace (maximalEquiuniformity G X)

/-- `MaximalGCompactification G X` is inhabited whenever `X` is inhabited. -/
noncomputable instance instInhabited [Inhabited X] : Inhabited (MaximalGCompactification G X) :=
  UniformSpace.SamuelCompactification.instInhabited (maximalEquiuniformity G X)

/-- `MaximalGCompactification G X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (MaximalGCompactification G X) :=
  UniformSpace.SamuelCompactification.instNonempty (maximalEquiuniformity G X)

/-- Induced scalar multiplication of `G` on `MaximalGCompactification G X`. -/
noncomputable instance instSMul : SMul G (MaximalGCompactification G X) :=
  instSMulSamuelCompactification (maximalEquiuniformity G X)

end Instances

/-- Induced `MulAction` of a topological monoid `G` on `MaximalGCompactification G X`. -/
noncomputable instance instMulAction (G : Type*) (X : Type u) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] : MulAction G (MaximalGCompactification G X) :=
  mulActionSamuelCompactification
    (isEquiuniformity_maximalEquiuniformity G X).uniformContinuous_const_smul

/-- Joint continuity of the `G`-action on `MaximalGCompactification G X`. -/
instance instContinuousSMul (G : Type*) (X : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] :
    ContinuousSMul G (MaximalGCompactification G X) :=
  continuousSMul_samuelCompactification (isEquiuniformity_maximalEquiuniformity G X)

end MaximalGCompactification

section MaximalUnit

variable (G : Type*) (X : Type u) [One G] [TopologicalSpace G] [TopologicalSpace X] [SMul G X]

/-- Canonical unit map `X → MaximalGCompactification G X`. -/
noncomputable def maximalGCompactificationUnit : X → MaximalGCompactification G X :=
  UniformSpace.samuelUnit (maximalEquiuniformity G X)

theorem maximalGCompactificationUnit_def :
    maximalGCompactificationUnit G X = UniformSpace.samuelUnit (maximalEquiuniformity G X) := by rfl

/-- `maximalGCompactificationUnit G X` has dense range in `MaximalGCompactification G X`. -/
theorem denseRange_maximalGCompactificationUnit : DenseRange (maximalGCompactificationUnit G X) :=
  UniformSpace.denseRange_samuelUnit (maximalEquiuniformity G X)

end MaximalUnit

section MaximalUnitEmbedding

variable {G : Type*} {X : Type u} [One G] [TopologicalSpace G] [TopologicalSpace X] [SMul G X]

@[simp, grind =]
theorem smul_maximalGCompactificationUnit (g : G) (x : X) :
    g • maximalGCompactificationUnit G X x = maximalGCompactificationUnit G X (g • x) :=
  smul_samuelUnit ((isEquiuniformity_maximalEquiuniformity G X).uniformContinuous_const_smul g) x

/-- On a `G`-Tychonoff space `X`, `maximalGCompactificationUnit G X` is continuous. -/
theorem continuous_maximalGCompactificationUnit (hX : IsGTychonoffSpace G X) :
    Continuous (maximalGCompactificationUnit G X) := by
  have h := @UniformSpace.continuous_samuelUnit X (maximalEquiuniformity G X)
  rwa [maximalEquiuniformity_toTopologicalSpace_eq hX] at h

/-- On a separated (`T0Space`) `G`-Tychonoff space `X`, `maximalGCompactificationUnit G X` is a
dense topological embedding. -/
theorem isDenseEmbedding_maximalGCompactificationUnit [T0Space X] (hX : IsGTychonoffSpace G X) :
    IsDenseEmbedding (maximalGCompactificationUnit G X) := by
  have hT0 : @T0Space X (maximalEquiuniformity G X).toTopologicalSpace := by
    rwa [maximalEquiuniformity_toTopologicalSpace_eq hX]
  have hd := @UniformSpace.isDenseEmbedding_samuelUnit X (maximalEquiuniformity G X) hT0
  rwa [maximalEquiuniformity_toTopologicalSpace_eq hX] at hd

/-- On a separated (`T0Space`) `G`-Tychonoff space `X`, `maximalGCompactificationUnit G X` is a
Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_maximalGCompactificationUnit [T0Space X]
    (hX : IsGTychonoffSpace G X) : IsHausdorffCompactification (maximalGCompactificationUnit G X) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_maximalGCompactificationUnit hX⟩

end MaximalUnitEmbedding

namespace MaximalGCompactification

section BasicAPI

variable {G : Type*} {X : Type u} {Y : Type v} [One G] [TopologicalSpace G]
  [TopologicalSpace X] [SMul G X]

/-- Bundled `HausdorffCompactification X` associated to a separated `G`-Tychonoff space `X`. -/
@[expose]
noncomputable def hausdorffCompactification [T0Space X] (hX : IsGTychonoffSpace G X) :
    HausdorffCompactification X :=
  HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_maximalGCompactificationUnit hX)

@[simp]
theorem emb_hausdorffCompactification [T0Space X] (hX : IsGTychonoffSpace G X) :
    (hausdorffCompactification hX).emb = maximalGCompactificationUnit G X := by rfl

/-- Two continuous maps out of `MaximalGCompactification G X` into a Hausdorff space agreeing along
`maximalGCompactificationUnit G X` are equal. -/
theorem ext [TopologicalSpace Y] [T2Space Y] {g₁ g₂ : MaximalGCompactification G X → Y}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ x : X, g₁ (maximalGCompactificationUnit G X x) =
      g₂ (maximalGCompactificationUnit G X x)) : g₁ = g₂ :=
  UniformSpace.SamuelCompactification.ext hg₁ hg₂ h

end BasicAPI

section ExtendBasic

variable (G : Type*) {X : Type u} {Y : Type v} [One G] [TopologicalSpace G]
  [TopologicalSpace X] [SMul G X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- Universal extension of `f : X → Y` into a compact Hausdorff space `Y` to
`MaximalGCompactification G X → Y`. -/
noncomputable def extend (f : X → Y) : MaximalGCompactification G X → Y :=
  UniformSpace.SamuelCompactification.extend (maximalEquiuniformity G X) f

theorem extend_def (f : X → Y) :
    extend G f = UniformSpace.SamuelCompactification.extend (maximalEquiuniformity G X) f := by rfl

/-- `MaximalGCompactification.extend G f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_extend (f : X → Y) : Continuous (extend G f) :=
  UniformSpace.SamuelCompactification.continuous_extend (maximalEquiuniformity G X) f

end ExtendBasic

section ExtendEquivariant

variable {G : Type*} {X : Type u} {Y : Type v} [Monoid G] [TopologicalSpace G]
  [tX : TopologicalSpace X] [SMul G X] [tY : TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- Every continuous `G`-equivariant map `f : X → Y` from a `G`-Tychonoff space `X` into a compact
Hausdorff continuous `G`-space `Y` is uniformly continuous from `maximalEquiuniformity G X` to
`uniformSpaceOfCompactR1`. -/
theorem uniformContinuous_of_equivariant (hX : IsGTychonoffSpace G X) {f : X → Y}
    (hf_cont : Continuous f) (hf_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    UniformContinuous[maximalEquiuniformity G X, uniformSpaceOfCompactR1] f := by
  rcases hX with ⟨u₀, hu₀_top, hu₀_eq⟩
  let u₁ : UniformSpace X := UniformSpace.comap f uniformSpaceOfCompactR1
  have hu₁_eq : IsEquiuniformity G u₁ :=
    (isEquiuniformity_of_compactSpace uniformSpaceOfCompactR1).comap hf_equiv
  have htop_inf : (u₀ ⊓ u₁).toTopologicalSpace = tX := by
    change u₀.toTopologicalSpace ⊓ tY.induced f = tX; rw [hu₀_top]
    exact inf_eq_left.mpr (continuous_iff_le_induced.mp hf_cont)
  rw [uniformContinuous_iff_le_comap]
  exact (maximalEquiuniformity_le htop_inf (hu₀_eq.inf hu₁_eq)).trans inf_le_right

/-- **Universal extension property of `MaximalGCompactification`**: on a `G`-Tychonoff space `X`,
every continuous `G`-equivariant map `f : X → Y` into a compact Hausdorff continuous `G`-space `Y`
extends along `maximalGCompactificationUnit G X`. -/
theorem extend_unit (hX : IsGTychonoffSpace G X) {f : X → Y} (hf_cont : Continuous f)
    (hf_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    extend G f (maximalGCompactificationUnit G X x) = f x :=
  UniformSpace.SamuelCompactification.extend_samuelUnit_of_uniformSpaceOfCompactR1
    (uniformContinuous_of_equivariant hX hf_cont hf_equiv) x

/-- `MaximalGCompactification.extend G f` is `G`-equivariant whenever `f` is continuous and
`G`-equivariant on a `G`-Tychonoff space `X`. -/
theorem extend_smul (hX : IsGTychonoffSpace G X) {f : X → Y} (hf_cont : Continuous f)
    (hf_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (g : G)
    (z : MaximalGCompactification G X) : extend G f (g • z) = g • extend G f z := by
  have hcont_l : Continuous (fun w : MaximalGCompactification G X ↦ extend G f (g • w)) :=
    (continuous_extend G f).comp
      (UniformSpace.SamuelCompactification.continuous_map (maximalEquiuniformity G X)
        (maximalEquiuniformity G X) (g • ·))
  have hcont_r : Continuous (fun w : MaximalGCompactification G X ↦ g • extend G f w) :=
    (continuous_const_smul g).comp (continuous_extend G f)
  refine congrFun (ext hcont_l hcont_r fun x ↦ ?_) z
  simp only [smul_maximalGCompactificationUnit, extend_unit hX hf_cont hf_equiv, hf_equiv]

/-- Uniqueness of the continuous extension along `maximalGCompactificationUnit G X`. -/
theorem extend_unique (hX : IsGTychonoffSpace G X) {f : X → Y} (hf_cont : Continuous f)
    (hf_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x) {q : MaximalGCompactification G X → Y}
    (hq : Continuous q) (h : ∀ x : X, q (maximalGCompactificationUnit G X x) = f x) :
    extend G f = q :=
  ext (continuous_extend G f) hq fun x ↦ (extend_unit hX hf_cont hf_equiv x).trans (h x).symm

end ExtendEquivariant

end MaximalGCompactification

end ActionExtensionAndMaximalGCompactification

/-! ### 3. Involutive conjugate actions and inverse equiuniformities -/

section InverseAction

/-- The **inverse (conjugate) action** associated to `•` and `s : X → X`, sending `(g, x)` to
`s (g • s x)`. -/
def invAction {G X : Type*} [SMul G X] (s : X → X) (g : G) (x : X) : X := s (g • s x)

theorem invAction_def {G X : Type*} [SMul G X] (s : X → X) :
    invAction (G := G) s = fun g x ↦ s (g • s x) := by rfl

@[simp, grind =]
theorem invAction_apply {G X : Type*} [SMul G X] (s : X → X) (g : G) (x : X) :
    invAction s g x = s (g • s x) := by rfl

/-- `SMul G X` structure associated to `invAction s`. -/
@[instance_reducible]
def invActionSMul (G : Type*) {X : Type*} [SMul G X] (s : X → X) : SMul G X := ⟨invAction s⟩

@[simp]
theorem invActionSMul_smul {G X : Type*} [SMul G X] (s : X → X) (g : G) (x : X) :
    @SMul.smul G X (invActionSMul G s) g x = s (g • s x) := by rfl

/-- Applying `invAction s` twice with an involution `s : X → X` recovers the original action. -/
theorem invAction_invAction {G X : Type*} [SMul G X] {s : X → X} (hs : Function.Involutive s)
    (g : G) (x : X) : @invAction G X (invActionSMul G s) s g x = g • x := by
  change s (s (g • s (s x))) = g • x; rw [hs x, hs (g • x)]

@[simp]
theorem invActionSMul_invActionSMul {G X : Type*} [SMul G X] {s : X → X}
    (hs : Function.Involutive s) : @invActionSMul G X (invActionSMul G s) s = ‹SMul G X› := by
  ext g x; exact invAction_invAction hs g x

/-- Identity law for `invAction s` when `s` is involutive. -/
theorem invAction_one {G X : Type*} [Monoid G] [MulAction G X] {s : X → X}
    (hs : Function.Involutive s) (x : X) : invAction s (1 : G) x = x := by
  simp [invAction_apply, hs x]

/-- Associativity law for `invAction s` when `s` is involutive. -/
theorem invAction_mul {G X : Type*} [Monoid G] [MulAction G X] {s : X → X}
    (hs : Function.Involutive s) (g h : G) (x : X) :
    invAction s (g * h) x = invAction s g (invAction s h x) := by
  simp [invAction_apply, mul_smul, hs (h • s x)]

/-- `MulAction G X` structure induced by `invAction s` for an involutive map `s : X → X`. -/
@[instance_reducible]
def invActionMulAction (G : Type*) {X : Type*} [Monoid G] [MulAction G X] {s : X → X}
    (hs : Function.Involutive s) : MulAction G X :=
  { invActionSMul G s with one_smul := invAction_one hs, mul_smul := invAction_mul hs }

/-- Joint continuity of `invAction s` whenever the original action and `s` are continuous. -/
theorem continuousSMul_invAction {G X : Type*} [SMul G X] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousSMul G X] {s : X → X} (hs : Continuous s) :
    @ContinuousSMul G X (invActionSMul G s) _ _ :=
  @ContinuousSMul.mk G X (invActionSMul G s) _ _
    (hs.comp (continuous_smul.comp (continuous_fst.prodMk (hs.comp continuous_snd))))

/-- Equivariance transfer along maps commuting with self-maps `sX` and `sY`. -/
theorem map_invAction {G X Y : Type*} [SMul G X] [SMul G Y] {sX : X → X} {sY : Y → Y} {f : X → Y}
    (hf_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (hf_comm : ∀ x : X, f (sX x) = sY (f x))
    (g : G) (x : X) : f (invAction sX g x) = invAction sY g (f x) := by
  simp [invAction_apply, hf_comm, hf_equiv]

/-- Topological compatibility of `UniformSpace.comap s u` for a continuous involution `s`. -/
theorem comap_involutive_toTopologicalSpace_eq {X : Type*} {u : UniformSpace X} {s : X → X}
    (hs : Function.Involutive s)
    (hs_cont : @Continuous X X u.toTopologicalSpace u.toTopologicalSpace s) :
    (UniformSpace.comap s u).toTopologicalSpace = u.toTopologicalSpace := by
  change TopologicalSpace.induced s u.toTopologicalSpace = u.toTopologicalSpace
  have hle : u.toTopologicalSpace ≤ TopologicalSpace.induced s u.toTopologicalSpace :=
    continuous_iff_le_induced.mp hs_cont
  refine le_antisymm ?_ hle
  calc
    TopologicalSpace.induced s u.toTopologicalSpace
        ≤ TopologicalSpace.induced s (TopologicalSpace.induced s u.toTopologicalSpace) :=
          induced_mono hle
    _ = TopologicalSpace.induced (s ∘ s) u.toTopologicalSpace := induced_compose
    _ = u.toTopologicalSpace := by rw [hs.comp_self, @induced_id X u.toTopologicalSpace]

section InverseEquiuniformity

variable {G X : Type*} [One G] [TopologicalSpace G] [SMul G X]

/-- Pulling back an equiuniformity `u` along an involution `s : X → X` produces an equiuniformity
for `invAction s`. -/
theorem IsEquiuniformity.comap_involutive {u : UniformSpace X} (hu : IsEquiuniformity G u)
    {s : X → X} (hs : Function.Involutive s) :
    @IsEquiuniformity G X _ _ (invActionSMul G s) (UniformSpace.comap s u) :=
  @IsEquiuniformity.comap G X _ _ (invActionSMul G s) X _ u hu s fun g x ↦ hs (g • s x)

/-- If `(X, •)` is `G`-Tychonoff and `s : X → X` is a continuous involution, then `(X, invAction s)`
is also `G`-Tychonoff. -/
theorem IsGTychonoffSpace.invAction [TopologicalSpace X] (hX : IsGTychonoffSpace G X) {s : X → X}
    (hs : Function.Involutive s) (hs_cont : Continuous s) :
    @IsGTychonoffSpace G X _ _ _ (invActionSMul G s) := by
  rcases hX with ⟨u, htop, hu⟩
  refine ⟨UniformSpace.comap s u, ?_, hu.comap_involutive hs⟩
  rw [comap_involutive_toTopologicalSpace_eq hs (by rwa [htop]), htop]

/-- If `u` is an equiuniformity for `•` and `u.comap s = u` for an involution `s`, then `u` is also
an equiuniformity for `invAction s`. -/
theorem IsEquiuniformity.invAction_of_comap_eq {u : UniformSpace X} (hu : IsEquiuniformity G u)
    {s : X → X} (hs : Function.Involutive s) (hcomap : UniformSpace.comap s u = u) :
    @IsEquiuniformity G X _ _ (invActionSMul G s) u :=
  hcomap ▸ hu.comap_involutive hs

/-- If `u` is an equiuniformity for both `•` and `invAction s`, then `UniformSpace.comap s u` is
also an equiuniformity for both `•` and `invAction s`. -/
theorem IsEquiuniformity.comap_involutive_both {u : UniformSpace X} {s : X → X}
    (hu : IsEquiuniformity G u) (hu_inv : @IsEquiuniformity G X _ _ (invActionSMul G s) u)
    (hs : Function.Involutive s) :
    IsEquiuniformity G (UniformSpace.comap s u) ∧
      @IsEquiuniformity G X _ _ (invActionSMul G s) (UniformSpace.comap s u) := by
  refine ⟨?_, hu.comap_involutive hs⟩
  have h := @IsEquiuniformity.comap_involutive G X _ _ (invActionSMul G s) u hu_inv s hs
  rwa [invActionSMul_invActionSMul hs] at h

/-- If `u` is an equiuniformity for both `•` and `invAction s`, then `u ⊓ UniformSpace.comap s u`
is an equiuniformity for both `•` and `invAction s` under which `s` is uniformly continuous. -/
theorem IsEquiuniformity.inf_comap_involutive {u : UniformSpace X} {s : X → X}
    (hu : IsEquiuniformity G u) (hu_inv : @IsEquiuniformity G X _ _ (invActionSMul G s) u)
    (hs : Function.Involutive s) :
    IsEquiuniformity G (u ⊓ UniformSpace.comap s u) ∧
      @IsEquiuniformity G X _ _ (invActionSMul G s) (u ⊓ UniformSpace.comap s u) ∧
      UniformContinuous[u ⊓ UniformSpace.comap s u, u ⊓ UniformSpace.comap s u] s := by
  rcases hu.comap_involutive_both hu_inv hs with ⟨hc₁, hc₂⟩
  refine ⟨hu.inf hc₁, @IsEquiuniformity.inf G X _ _ (invActionSMul G s) _ _ hu_inv hc₂, ?_⟩
  rw [uniformContinuous_iff_le_comap, UniformSpace.comap_inf, ← UniformSpace.comap_comap,
    hs.comp_self, UniformSpace.comap_id, id_eq, inf_comm]

end InverseEquiuniformity

end InverseAction

/-! ### 4. Topological group self-actions, right uniformity, and Roelcke compactification -/

/-- On a group `G`, `invAction Inv.inv` sends `(g, h)` to `h * g⁻¹`. -/
theorem invAction_inv_apply {G : Type*} [Group G] (g h : G) :
    invAction (Inv.inv : G → G) g h = h * g⁻¹ := by simp

/-- `IsTopologicalGroup.rightUniformSpace G` refines (`≤`) every equiuniformity on `G` for left
multiplication. -/
theorem rightUniformSpace_le_of_isEquiuniformity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {u : UniformSpace G} (hu : IsEquiuniformity G u) :
    IsTopologicalGroup.rightUniformSpace G ≤ u := by
  intro E hE; rcases hu.2 E hE with ⟨O, hO, hOE⟩
  refine mem_of_superset (preimage_mem_comap hO) fun p (hxy : p.2 * p.1⁻¹ ∈ O) ↦ ?_
  simpa [mul_assoc] using hOE (p.2 * p.1⁻¹) hxy p.1

section GroupSelfActions

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On any topological group `G` acting on itself by left multiplication, `rightUniformSpace G` is
an equiuniformity. -/
theorem isEquiuniformity_rightUniformSpace :
    IsEquiuniformity G (IsTopologicalGroup.rightUniformSpace G) := by
  refine ⟨fun g ↦ ?_, fun E hE ↦ ?_⟩
  · change Tendsto (Prod.map (g * ·) (g * ·))
      (comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1)) (comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1))
    rw [tendsto_comap_iff]; intro U hU
    have hconj : ContinuousAt (fun h : G ↦ g * h * g⁻¹) 1 := by fun_prop
    have hV := hconj.preimage_mem_nhds (by simpa using hU)
    refine mem_map.mpr (mem_of_superset (preimage_mem_comap hV) fun ⟨x, y⟩ hxy ↦ ?_)
    have hmul : (g * y) * (g * x)⁻¹ = g * (y * x⁻¹) * g⁻¹ := by simp [mul_assoc]
    change (g * y) * (g * x)⁻¹ ∈ U; rwa [hmul]
  · rcases mem_comap.mp hE with ⟨O, hO, hsub⟩
    exact ⟨O, hO, fun g hg x ↦ hsub (by change (g * x) * x⁻¹ ∈ O; simpa [mul_assoc] using hg)⟩

/-- Every topological group `G` acting on itself by left multiplication is a `G`-Tychonoff space. -/
theorem isGTychonoffSpace_self : IsGTychonoffSpace G G :=
  ⟨IsTopologicalGroup.rightUniformSpace G, rfl, isEquiuniformity_rightUniformSpace G⟩

/-- On any topological group `G` acting on itself by left multiplication, the maximal compatible
equiuniformity coincides with `IsTopologicalGroup.rightUniformSpace G`. -/
@[simp]
theorem maximalEquiuniformity_self_eq_rightUniformSpace :
    maximalEquiuniformity G G = IsTopologicalGroup.rightUniformSpace G :=
  le_antisymm (maximalEquiuniformity_le rfl (isEquiuniformity_rightUniformSpace G))
    (rightUniformSpace_le_of_isEquiuniformity (isEquiuniformity_maximalEquiuniformity G G))

/-- On a topological group `G`, `twoSidedUniformSpace G` is an equiuniformity for left
multiplication if and only if `G` is a SIN group (`IsSINGroup G`). -/
theorem isEquiuniformity_twoSidedUniformSpace_iff_isSINGroup :
    IsEquiuniformity G (IsTopologicalGroup.twoSidedUniformSpace G) ↔
      TopologicalGroup.IsSINGroup G := by
  refine ⟨fun hu ↦ (TopologicalGroup.isSINGroup_iff_forall_conj_mem G).mpr fun U hU ↦ ?_,
    fun _ ↦ ?_⟩
  · have hE := (IsTopologicalGroup.mem_uniformity_twoSided_iff G).mpr ⟨U, hU, Subset.rfl⟩
    rcases hu.2 _ hE with ⟨O, hO, hOU⟩
    refine ⟨{v : G | ∀ x : G, x * v * x⁻¹ ∈ U}, ?_, fun v hv ↦ by simpa using hv 1,
      fun g v hv x ↦ by simpa [mul_assoc] using hv (x * g)⟩
    exact mem_of_superset hO fun v hv x ↦ by simpa [mul_assoc] using (hOU v hv x⁻¹).1
  · rw [TopologicalGroup.twoSidedUniformSpace_eq_rightUniformSpace G]
    exact isEquiuniformity_rightUniformSpace G

/-- On any topological group `G`, `IsTopologicalGroup.roelckeUniformSpace G` is an equiuniformity
for left multiplication `(g, h) ↦ g * h`. -/
theorem isEquiuniformity_roelckeUniformSpace :
    IsEquiuniformity G (IsTopologicalGroup.roelckeUniformSpace G) := by
  refine ⟨fun g ↦ ?_, fun E hE ↦ (isEquiuniformity_rightUniformSpace G).2 E
    (IsTopologicalGroup.rightUniformSpace_le_roelckeUniformSpace G hE)⟩
  change Tendsto (Prod.map (g * ·) (g * ·))
    𝓤[IsTopologicalGroup.roelckeUniformSpace G] 𝓤[IsTopologicalGroup.roelckeUniformSpace G]
  rw [(IsTopologicalGroup.hasBasis_uniformity_roelcke G).tendsto_iff
    (IsTopologicalGroup.hasBasis_uniformity_roelcke G)]
  intro U hU
  have hconj : ContinuousAt (fun h : G ↦ g * h * g⁻¹) 1 := by fun_prop
  refine ⟨U ∩ (fun h : G ↦ g * h * g⁻¹) ⁻¹' U,
    inter_mem hU (hconj.preimage_mem_nhds (by simpa using hU)), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rcases IsTopologicalGroup.mem_roelckeEntourage_iff.mp hxy with ⟨u₁, ⟨_, hu₁⟩, u₂, ⟨hu₂, _⟩, hy⟩
  refine IsTopologicalGroup.mem_roelckeEntourage_iff.mpr ⟨g * u₁ * g⁻¹, hu₁, u₂, hu₂, ?_⟩
  dsimp at hy ⊢; rw [hy]; simp [mul_assoc]

private lemma comap_inv_roelckeUniformSpace :
    UniformSpace.comap (Inv.inv : G → G) (IsTopologicalGroup.roelckeUniformSpace G) =
      IsTopologicalGroup.roelckeUniformSpace G := by
  have hle := uniformContinuous_iff_le_comap.mp (IsTopologicalGroup.uniformContinuous_inv_roelcke G)
  refine le_antisymm ?_ hle
  calc UniformSpace.comap (Inv.inv : G → G) (IsTopologicalGroup.roelckeUniformSpace G)
      ≤ UniformSpace.comap Inv.inv (UniformSpace.comap Inv.inv
          (IsTopologicalGroup.roelckeUniformSpace G)) := UniformSpace.comap_monotone hle
    _ = IsTopologicalGroup.roelckeUniformSpace G := by
          rw [← UniformSpace.comap_comap, inv_involutive.comp_self, UniformSpace.comap_id, id_eq]

/-- On any topological group `G`, `IsTopologicalGroup.roelckeUniformSpace G` is also an
equiuniformity for the inverse action `(g, h) ↦ h * g⁻¹` (`invAction Inv.inv`). -/
theorem isEquiuniformity_roelckeUniformSpace_invAction :
    @IsEquiuniformity G G _ _ (invActionSMul G (Inv.inv : G → G))
      (IsTopologicalGroup.roelckeUniformSpace G) :=
  (isEquiuniformity_roelckeUniformSpace G).invAction_of_comap_eq inv_involutive
    (comap_inv_roelckeUniformSpace G)

end GroupSelfActions

private noncomputable def samuelEquivOfEq {X : Type u} {u₁ u₂ : UniformSpace X} (h : u₁ = u₂) :
    UniformSpace.SamuelCompactification u₁ ≃ᵤ UniformSpace.SamuelCompactification u₂ :=
  @UniformSpace.SamuelCompactification.mapEquiv X X u₁ u₂
    (@UniformEquiv.mk X X u₁ u₂ (Equiv.refl X)
      (le_iff_uniformContinuous_id.mp h.le) (le_iff_uniformContinuous_id.mp h.ge))

/-- Canonical uniform isomorphism between `MaximalGCompactification G G` and the Samuel
compactification of `(G, rightUniformSpace G)`. -/
noncomputable def maximalGCompactificationSelfEquivRightSamuel (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    MaximalGCompactification G G ≃ᵤ
      UniformSpace.SamuelCompactification (IsTopologicalGroup.rightUniformSpace G) :=
  samuelEquivOfEq (maximalEquiuniformity_self_eq_rightUniformSpace G)

@[simp]
theorem maximalGCompactificationSelfEquivRightSamuel_unit (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (g : G) :
    maximalGCompactificationSelfEquivRightSamuel G (maximalGCompactificationUnit G G g) =
      UniformSpace.samuelUnit (IsTopologicalGroup.rightUniformSpace G) g :=
  @UniformSpace.SamuelCompactification.mapEquiv_samuelUnit G G
    (maximalEquiuniformity G G) (IsTopologicalGroup.rightUniformSpace G) _ g

/-- **Roelcke uniform continuity of bi-equivariant maps**: if `u` is an equiuniformity on `X` for
both `smul₁` and `smul₂`, then any map `f : G → X` intertwining `(g, h) ↦ g * h` with `smul₁` and
`(g, h) ↦ h * g⁻¹` with `smul₂` is uniformly continuous from `roelckeUniformSpace G` to `u`. -/
theorem uniformContinuous_roelcke_of_biEquivariant {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {smul₁ smul₂ : SMul G X} {u : UniformSpace X}
    (hu₁ : @IsEquiuniformity G X _ _ smul₁ u) (hu₂ : @IsEquiuniformity G X _ _ smul₂ u)
    {f : G → X} (hf₁ : ∀ g h : G, f (g * h) = @SMul.smul G X smul₁ g (f h))
    (hf₂ : ∀ g h : G, f (h * g⁻¹) = @SMul.smul G X smul₂ g (f h)) :
    UniformContinuous[IsTopologicalGroup.roelckeUniformSpace G, u] f := by
  change Tendsto (Prod.map f f) 𝓤[IsTopologicalGroup.roelckeUniformSpace G] 𝓤[u]
  intro E hE
  rcases @comp_mem_uniformity_sets X u E hE with ⟨W, hW, hWW⟩
  rcases hu₁.2 W hW with ⟨O₁, hO₁, hO₁W⟩
  rcases hu₂.2 W hW with ⟨O₂, hO₂, hO₂W⟩
  have hU : O₁ ∩ O₂⁻¹ ∈ 𝓝 (1 : G) := inter_mem hO₁ (inv_mem_nhds_one G hO₂)
  refine mem_map.mpr (mem_of_superset
    ((IsTopologicalGroup.hasBasis_uniformity_roelcke G).mem_of_mem hU) fun ⟨x, y⟩ hxy ↦ ?_)
  rcases IsTopologicalGroup.mem_roelckeEntourage_iff.mp hxy with ⟨u₁, ⟨hu₁O, _⟩, u₂, ⟨_, hu₂O⟩, hy⟩
  dsimp at hy
  have hcalc : f y = @SMul.smul G X smul₁ u₁ (@SMul.smul G X smul₂ u₂⁻¹ (f x)) := by
    rw [hy, mul_assoc, hf₁ u₁ (x * u₂)]
    have hinv : x * u₂ = x * (u₂⁻¹)⁻¹ := by simp
    rw [hinv, hf₂ u₂⁻¹ x]
  change (f x, f y) ∈ E; rw [hcalc]
  exact hWW ⟨@SMul.smul G X smul₂ u₂⁻¹ (f x), hO₂W u₂⁻¹ (Set.mem_inv.mp hu₂O) (f x),
    hO₁W u₁ hu₁O _⟩

/-- Specialization of `uniformContinuous_roelcke_of_biEquivariant` to a `G`-equivariant map
commuting with group inversion on `G` and `s : X → X`. -/
theorem uniformContinuous_roelcke_of_equivariant_comm_inv {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SMul G X] {s : X → X} {u : UniformSpace X}
    (hu : IsEquiuniformity G u) (hu_inv : @IsEquiuniformity G X _ _ (invActionSMul G s) u)
    {f : G → X} (hf_equiv : ∀ g h : G, f (g * h) = g • f h) (hf_inv : ∀ g : G, f g⁻¹ = s (f g)) :
    UniformContinuous[IsTopologicalGroup.roelckeUniformSpace G, u] f :=
  uniformContinuous_roelcke_of_biEquivariant hu hu_inv hf_equiv fun g h ↦ by
    simpa [invAction_inv_apply] using map_invAction hf_equiv hf_inv g h

/-! ### 5. The Roelcke compactification and maximality among `G^↔`- and `G^*`-compactifications -/

/-- The **Roelcke compactification** `b_r G` of a topological group `G`, constructed as the Samuel
compactification of `(G, roelckeUniformSpace G)`. -/
@[expose]
def RoelckeCompactification (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Type u :=
  UniformSpace.SamuelCompactification (IsTopologicalGroup.roelckeUniformSpace G)

namespace RoelckeCompactification

section Instances

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Canonical uniform structure on `RoelckeCompactification G`. -/
noncomputable instance instUniformSpace : UniformSpace (RoelckeCompactification G) :=
  UniformSpace.SamuelCompactification.instUniformSpace (IsTopologicalGroup.roelckeUniformSpace G)

/-- `RoelckeCompactification G` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (RoelckeCompactification G) :=
  UniformSpace.SamuelCompactification.instCompleteSpace (IsTopologicalGroup.roelckeUniformSpace G)

/-- `RoelckeCompactification G` is separated (`T0Space`, hence `T2Space` and `T4Space`). -/
instance instT0Space : T0Space (RoelckeCompactification G) :=
  UniformSpace.SamuelCompactification.instT0Space (IsTopologicalGroup.roelckeUniformSpace G)

/-- `RoelckeCompactification G` is compact. -/
instance instCompactSpace : CompactSpace (RoelckeCompactification G) :=
  UniformSpace.SamuelCompactification.instCompactSpace (IsTopologicalGroup.roelckeUniformSpace G)

/-- `RoelckeCompactification G` is inhabited by the image of `1 : G`. -/
noncomputable instance instInhabited : Inhabited (RoelckeCompactification G) :=
  @UniformSpace.SamuelCompactification.instInhabited G (IsTopologicalGroup.roelckeUniformSpace G)
    ⟨1⟩

/-- Induced left multiplication action of `G` on `RoelckeCompactification G`. -/
noncomputable instance instSMul : SMul G (RoelckeCompactification G) :=
  instSMulSamuelCompactification (IsTopologicalGroup.roelckeUniformSpace G)

/-- `MulAction G (RoelckeCompactification G)` extending left multiplication on `G`. -/
noncomputable instance instMulAction : MulAction G (RoelckeCompactification G) :=
  mulActionSamuelCompactification
    (isEquiuniformity_roelckeUniformSpace G).uniformContinuous_const_smul

/-- Joint continuity of the left `G`-action on `RoelckeCompactification G`. -/
instance instContinuousSMul : ContinuousSMul G (RoelckeCompactification G) :=
  continuousSMul_samuelCompactification (isEquiuniformity_roelckeUniformSpace G)

/-- `RoelckeCompactification G` is nontrivial whenever `G` is separated and nontrivial. -/
instance instNontrivial [T0Space G] [Nontrivial G] : Nontrivial (RoelckeCompactification G) :=
  @UniformSpace.SamuelCompactification.instNontrivial G (IsTopologicalGroup.roelckeUniformSpace G)
    ‹T0Space G› ‹Nontrivial G›

end Instances

end RoelckeCompactification

section RoelckeUnit

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Canonical unit map `G → RoelckeCompactification G`. -/
noncomputable def roelckeUnit : G → RoelckeCompactification G :=
  UniformSpace.samuelUnit (IsTopologicalGroup.roelckeUniformSpace G)

theorem roelckeUnit_def :
    roelckeUnit G = UniformSpace.samuelUnit (IsTopologicalGroup.roelckeUniformSpace G) := by rfl

/-- `roelckeUnit G` is Roelcke-uniformly continuous. -/
theorem uniformContinuous_roelckeUnit :
    UniformContinuous[IsTopologicalGroup.roelckeUniformSpace G, inferInstance] (roelckeUnit G) :=
  UniformSpace.uniformContinuous_samuelUnit (IsTopologicalGroup.roelckeUniformSpace G)

/-- `roelckeUnit G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_roelckeUnit : Continuous (roelckeUnit G) :=
  @UniformSpace.continuous_samuelUnit G (IsTopologicalGroup.roelckeUniformSpace G)

/-- `roelckeUnit G` has dense range in `RoelckeCompactification G`. -/
theorem denseRange_roelckeUnit : DenseRange (roelckeUnit G) :=
  UniformSpace.denseRange_samuelUnit (IsTopologicalGroup.roelckeUniformSpace G)

/-- On a separated (`T0Space`) topological group `G`, `roelckeUnit G` is a dense embedding. -/
theorem isDenseEmbedding_roelckeUnit [T0Space G] : IsDenseEmbedding (roelckeUnit G) :=
  @UniformSpace.isDenseEmbedding_samuelUnit G (IsTopologicalGroup.roelckeUniformSpace G) ‹T0Space G›

/-- On a separated (`T0Space`) topological group `G`, `roelckeUnit G` is a Hausdorff
compactification of `G`. -/
theorem isHausdorffCompactification_roelckeUnit [T0Space G] :
    IsHausdorffCompactification (roelckeUnit G) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_roelckeUnit G⟩

end RoelckeUnit

section RoelckeInv

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[simp, grind =]
theorem smul_roelckeUnit (g h : G) : g • roelckeUnit G h = roelckeUnit G (g * h) :=
  smul_samuelUnit ((isEquiuniformity_roelckeUniformSpace G).uniformContinuous_const_smul g) h

/-- Canonical continuous involution on `RoelckeCompactification G` extending `Inv.inv : G → G`. -/
noncomputable def roelckeInv : RoelckeCompactification G → RoelckeCompactification G :=
  UniformSpace.SamuelCompactification.map (IsTopologicalGroup.roelckeUniformSpace G)
    (IsTopologicalGroup.roelckeUniformSpace G) Inv.inv

theorem roelckeInv_def : roelckeInv (G := G) =
    UniformSpace.SamuelCompactification.map (IsTopologicalGroup.roelckeUniformSpace G)
      (IsTopologicalGroup.roelckeUniformSpace G) Inv.inv := by rfl

/-- `roelckeInv` is uniformly continuous on `RoelckeCompactification G`. -/
theorem uniformContinuous_roelckeInv : UniformContinuous (roelckeInv (G := G)) :=
  UniformSpace.SamuelCompactification.uniformContinuous_map
    (IsTopologicalGroup.roelckeUniformSpace G) (IsTopologicalGroup.roelckeUniformSpace G) Inv.inv

/-- `roelckeInv` is continuous on `RoelckeCompactification G`. -/
@[continuity, fun_prop]
theorem continuous_roelckeInv : Continuous (roelckeInv (G := G)) :=
  UniformSpace.SamuelCompactification.continuous_map
    (IsTopologicalGroup.roelckeUniformSpace G) (IsTopologicalGroup.roelckeUniformSpace G) Inv.inv

@[simp, grind =]
theorem roelckeInv_roelckeUnit (g : G) : roelckeInv (roelckeUnit G g) = roelckeUnit G g⁻¹ :=
  UniformSpace.SamuelCompactification.map_samuelUnit
    (IsTopologicalGroup.uniformContinuous_inv_roelcke G) g

@[simp, grind =]
theorem roelckeInv_roelckeInv (z : RoelckeCompactification G) : roelckeInv (roelckeInv z) = z := by
  have h := UniformSpace.SamuelCompactification.map_comp
    (IsTopologicalGroup.uniformContinuous_inv_roelcke G)
    (IsTopologicalGroup.uniformContinuous_inv_roelcke G)
  rw [inv_involutive.comp_self, UniformSpace.SamuelCompactification.map_id] at h
  exact congrFun h z

/-- `invAction roelckeInv` extends `(g, h) ↦ h * g⁻¹` along `roelckeUnit G`. -/
theorem invAction_roelckeInv_roelckeUnit (g h : G) :
    invAction roelckeInv g (roelckeUnit G h) = roelckeUnit G (h * g⁻¹) := by simp

end RoelckeInv

/-- `Function.Involutive` wrapper for `roelckeInv`. -/
theorem involutive_roelckeInv (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Function.Involutive (roelckeInv (G := G)) := roelckeInv_roelckeInv

/-- Joint continuity of the inverse `G`-action `invAction roelckeInv` on
`RoelckeCompactification G`. -/
theorem continuousSMul_invAction_roelckeInv (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    @ContinuousSMul G (RoelckeCompactification G) (invActionSMul G (roelckeInv (G := G))) _ _ :=
  continuousSMul_invAction continuous_roelckeInv

namespace RoelckeCompactification

/-- Bundled `HausdorffCompactification G` associated to `RoelckeCompactification G`. -/
@[expose]
noncomputable def hausdorffCompactification (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] : HausdorffCompactification G :=
  HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_roelckeUnit G)

@[simp]
theorem emb_hausdorffCompactification (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] : (hausdorffCompactification G).emb = roelckeUnit G := by rfl

/-- When `G` is Roelcke precompact, `RoelckeCompactification G` is canonically uniformly isomorphic
to the separated Cauchy completion of `(G, roelckeUniformSpace G)`. -/
noncomputable def equivCompletion (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalGroup.IsRoelckePrecompact G] :
    RoelckeCompactification G ≃ᵤ
      @UniformSpace.Completion G (IsTopologicalGroup.roelckeUniformSpace G) :=
  @UniformSpace.SamuelCompactification.equivCompletion G
    (IsTopologicalGroup.roelckeUniformSpace G)
    TopologicalGroup.IsRoelckePrecompact.totallyBounded_univ

section Extend

variable {G : Type u} {Y : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- Universal extension of `f : G → Y` into compact Hausdorff `Y` to
`RoelckeCompactification G → Y`. -/
noncomputable def extend (f : G → Y) : RoelckeCompactification G → Y :=
  UniformSpace.SamuelCompactification.extend (IsTopologicalGroup.roelckeUniformSpace G) f

theorem extend_def (f : G → Y) : extend f =
    UniformSpace.SamuelCompactification.extend (IsTopologicalGroup.roelckeUniformSpace G) f := by
  rfl

/-- `RoelckeCompactification.extend f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_extend (f : G → Y) : Continuous (extend f) :=
  UniformSpace.SamuelCompactification.continuous_extend
    (IsTopologicalGroup.roelckeUniformSpace G) f

/-- Every bi-equivariant map `f : G → Y` into a compact Hausdorff space `Y` carrying two continuous
`G`-actions `act₁` and `act₂` extends continuously along `roelckeUnit G`. -/
theorem extend_roelckeUnit {act₁ act₂ : MulAction G Y}
    (hcont₁ : @ContinuousSMul G Y act₁.toSMul _ _) (hcont₂ : @ContinuousSMul G Y act₂.toSMul _ _)
    {f : G → Y} (hf₁ : ∀ g h : G, f (g * h) = @SMul.smul G Y act₁.toSMul g (f h))
    (hf₂ : ∀ g h : G, f (h * g⁻¹) = @SMul.smul G Y act₂.toSMul g (f h)) (g : G) :
    extend f (roelckeUnit G g) = f g := by
  have hu₁ := @isEquiuniformity_of_compactSpace G Y _ _ act₁ uniformSpaceOfCompactR1 _ hcont₁
  have hu₂ := @isEquiuniformity_of_compactSpace G Y _ _ act₂ uniformSpaceOfCompactR1 _ hcont₂
  exact UniformSpace.SamuelCompactification.extend_samuelUnit_of_uniformSpaceOfCompactR1
    (uniformContinuous_roelcke_of_biEquivariant hu₁ hu₂ hf₁ hf₂) g

end Extend

end RoelckeCompactification

section GroupCompactificationHierarchy

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Canonical surjective comparison morphism
`MaximalGCompactification G G → RoelckeCompactification G`. -/
noncomputable def maximalGCompactificationToRoelcke :
    MaximalGCompactification G G → RoelckeCompactification G :=
  UniformSpace.SamuelCompactification.homOfLE
    ((maximalEquiuniformity_self_eq_rightUniformSpace G).trans_le
      (IsTopologicalGroup.rightUniformSpace_le_roelckeUniformSpace G))

@[continuity, fun_prop]
theorem continuous_maximalGCompactificationToRoelcke :
    Continuous (maximalGCompactificationToRoelcke G) :=
  UniformSpace.SamuelCompactification.continuous_homOfLE _

@[simp, grind =]
theorem maximalGCompactificationToRoelcke_unit (g : G) :
    maximalGCompactificationToRoelcke G (maximalGCompactificationUnit G G g) = roelckeUnit G g :=
  UniformSpace.SamuelCompactification.homOfLE_samuelUnit _ g

/-- Surjectivity of `maximalGCompactificationToRoelcke G`. -/
theorem surjective_maximalGCompactificationToRoelcke :
    Function.Surjective (maximalGCompactificationToRoelcke G) :=
  UniformSpace.SamuelCompactification.surjective_homOfLE _

end GroupCompactificationHierarchy

section GroupCompactificationPredicates

/-- A map `ι : X → Y` is a **`G`-compactification** of `X` if `ι` is a Hausdorff compactification
and `Y` admits a continuous `G`-action extending `•` along `ι`. -/
def IsGCompactification (G : Type*) {X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [TopologicalSpace Y] (ι : X → Y) : Prop :=
  IsHausdorffCompactification ι ∧ ∃ act : MulAction G Y, @ContinuousSMul G Y act.toSMul _ _ ∧
    ∀ (g : G) (x : X), ι (g • x) = @SMul.smul G Y act.toSMul g (ι x)

theorem isGCompactification_def (G : Type*) {X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [TopologicalSpace Y] (ι : X → Y) :
    IsGCompactification G ι = (IsHausdorffCompactification ι ∧ ∃ act : MulAction G Y,
      @ContinuousSMul G Y act.toSMul _ _ ∧
        ∀ (g : G) (x : X), ι (g • x) = @SMul.smul G Y act.toSMul g (ι x)) := by rfl

variable {G Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]

/-- A map `ι : G → Y` is a **`G^↔`-compactification** (bi-equivariant compactification) of `G` if
`ι` is a Hausdorff compactification and `Y` admits continuous `G`-actions extending both
`(g, h) ↦ g * h` and `(g, h) ↦ h * g⁻¹`. -/
def IsBiEquivariantCompactification (ι : G → Y) : Prop :=
  IsHausdorffCompactification ι ∧
    (∃ act₁ : MulAction G Y, @ContinuousSMul G Y act₁.toSMul _ _ ∧
      ∀ g h : G, ι (g * h) = @SMul.smul G Y act₁.toSMul g (ι h)) ∧
    ∃ act₂ : MulAction G Y, @ContinuousSMul G Y act₂.toSMul _ _ ∧
      ∀ g h : G, ι (h * g⁻¹) = @SMul.smul G Y act₂.toSMul g (ι h)

theorem isBiEquivariantCompactification_def (ι : G → Y) :
    IsBiEquivariantCompactification ι = (IsHausdorffCompactification ι ∧
      (∃ act₁ : MulAction G Y, @ContinuousSMul G Y act₁.toSMul _ _ ∧
        ∀ g h : G, ι (g * h) = @SMul.smul G Y act₁.toSMul g (ι h)) ∧
      ∃ act₂ : MulAction G Y, @ContinuousSMul G Y act₂.toSMul _ _ ∧
        ∀ g h : G, ι (h * g⁻¹) = @SMul.smul G Y act₂.toSMul g (ι h)) := by rfl

/-- A map `ι : G → Y` is a **`G^*`-compactification** (involutive `G`-compactification) of `G` if
`ι` is a `G`-compactification for left multiplication and `Y` admits a continuous involution
`s : Y → Y` extending group inversion `g ↦ g⁻¹` along `ι`. -/
def IsInvolutiveGCompactification (ι : G → Y) : Prop :=
  IsHausdorffCompactification ι ∧
    (∃ act : MulAction G Y, @ContinuousSMul G Y act.toSMul _ _ ∧
      ∀ g h : G, ι (g * h) = @SMul.smul G Y act.toSMul g (ι h)) ∧
    ∃ s : Y → Y, Continuous s ∧ Function.Involutive s ∧ ∀ g : G, s (ι g) = ι g⁻¹

theorem isInvolutiveGCompactification_def (ι : G → Y) :
    IsInvolutiveGCompactification ι = (IsHausdorffCompactification ι ∧
      (∃ act : MulAction G Y, @ContinuousSMul G Y act.toSMul _ _ ∧
        ∀ g h : G, ι (g * h) = @SMul.smul G Y act.toSMul g (ι h)) ∧
      ∃ s : Y → Y, Continuous s ∧ Function.Involutive s ∧ ∀ g : G, s (ι g) = ι g⁻¹) := by rfl

/-- Every `G^↔`-compactification of `G` is a `G`-compactification of `G`. -/
theorem IsBiEquivariantCompactification.isGCompactification {ι : G → Y}
    (h : IsBiEquivariantCompactification ι) : IsGCompactification G ι := ⟨h.1, h.2.1⟩

/-- **Hierarchy `G^* → G^↔`**: every involutive `G^*`-compactification of `G` is a
bi-equivariant `G^↔`-compactification of `G` via `invAction s`. -/
theorem IsInvolutiveGCompactification.isBiEquivariantCompactification {ι : G → Y}
    (h : IsInvolutiveGCompactification ι) : IsBiEquivariantCompactification ι := by
  rcases h with ⟨hcomp, ⟨act, hcont, heq⟩, ⟨s, hs_cont, hs_inv, hs_comm⟩⟩
  refine ⟨hcomp, ⟨act, hcont, heq⟩, ⟨@invActionMulAction G Y _ act s hs_inv,
    @continuousSMul_invAction G Y act.toSMul _ _ hcont s hs_cont, fun g k ↦ ?_⟩⟩
  change ι (k * g⁻¹) = s (@SMul.smul G Y act.toSMul g (s (ι k)))
  rw [hs_comm k, ← heq g k⁻¹, hs_comm (g * k⁻¹)]; simp

end GroupCompactificationPredicates

section RoelckeMaximalityImplicit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T0Space G]

/-- **Maximality of the Roelcke compactification `b_r G`**: in `HausdorffCompactification G`,
`RoelckeCompactification.hausdorffCompactification G` dominates (`≥`) every
`G^↔`-compactification of `G`. -/
theorem le_roelckeCompactification_of_isBiEquivariantCompactification
    (C : HausdorffCompactification G) (hC : IsBiEquivariantCompactification C.emb) :
    C ≤ RoelckeCompactification.hausdorffCompactification G := by
  rcases hC with ⟨_, ⟨act₁, hcont₁, heq₁⟩, ⟨act₂, hcont₂, heq₂⟩⟩
  rw [HausdorffCompactification.le_iff_nonempty_hom]
  exact ⟨⟨⟨RoelckeCompactification.extend C.emb, RoelckeCompactification.continuous_extend C.emb⟩,
    RoelckeCompactification.extend_roelckeUnit hcont₁ hcont₂ heq₁ heq₂⟩⟩

/-- Every `G^*`-compactification of a separated topological group `G` is dominated by
`RoelckeCompactification.hausdorffCompactification G`. -/
theorem le_roelckeCompactification_of_isInvolutiveGCompactification
    (C : HausdorffCompactification G) (hC : IsInvolutiveGCompactification C.emb) :
    C ≤ RoelckeCompactification.hausdorffCompactification G :=
  le_roelckeCompactification_of_isBiEquivariantCompactification C
    hC.isBiEquivariantCompactification

end RoelckeMaximalityImplicit

section RoelckeMaximalityAndSIN

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On a separated topological group `G`, `roelckeUnit G` is a `G^*`-compactification of `G`. -/
theorem isInvolutiveGCompactification_roelckeUnit [T0Space G] :
    IsInvolutiveGCompactification (roelckeUnit G) :=
  ⟨isHausdorffCompactification_roelckeUnit G,
    ⟨inferInstance, inferInstance, fun g h ↦ (smul_roelckeUnit g h).symm⟩,
    ⟨roelckeInv, continuous_roelckeInv, involutive_roelckeInv G, roelckeInv_roelckeUnit⟩⟩

/-- On a separated topological group `G`, `roelckeUnit G` is a `G^↔`-compactification of `G`. -/
theorem isBiEquivariantCompactification_roelckeUnit [T0Space G] :
    IsBiEquivariantCompactification (roelckeUnit G) :=
  (isInvolutiveGCompactification_roelckeUnit G).isBiEquivariantCompactification

/-- **SIN-group coincidence**: on a SIN group `G`, `maximalEquiuniformity G G` equals
`roelckeUniformSpace G`. -/
theorem maximalEquiuniformity_self_eq_roelckeUniformSpace [TopologicalGroup.IsSINGroup G] :
    maximalEquiuniformity G G = IsTopologicalGroup.roelckeUniformSpace G :=
  (maximalEquiuniformity_self_eq_rightUniformSpace G).trans
    (TopologicalGroup.roelckeUniformSpace_eq_rightUniformSpace G).symm

/-- On a SIN group `G`, `MaximalGCompactification G G` is canonically uniformly isomorphic to
`RoelckeCompactification G`. -/
noncomputable def maximalGCompactificationEquivRoelckeOfSIN [TopologicalGroup.IsSINGroup G] :
    MaximalGCompactification G G ≃ᵤ RoelckeCompactification G :=
  samuelEquivOfEq (maximalEquiuniformity_self_eq_roelckeUniformSpace G)

/-- Homeomorphism form of `maximalGCompactificationEquivRoelckeOfSIN` on a SIN group `G`. -/
noncomputable def maximalGCompactificationHomeomorphRoelckeOfSIN [TopologicalGroup.IsSINGroup G] :
    MaximalGCompactification G G ≃ₜ RoelckeCompactification G :=
  (maximalGCompactificationEquivRoelckeOfSIN G).toHomeomorph

@[simp]
theorem maximalGCompactificationHomeomorphRoelckeOfSIN_unit [TopologicalGroup.IsSINGroup G]
    (g : G) :
    maximalGCompactificationHomeomorphRoelckeOfSIN G (maximalGCompactificationUnit G G g) =
      roelckeUnit G g :=
  @UniformSpace.SamuelCompactification.mapEquiv_samuelUnit G G
    (maximalEquiuniformity G G) (IsTopologicalGroup.roelckeUniformSpace G) _ g

end RoelckeMaximalityAndSIN

/-! ### 6. Nontrivial witnesses -/

section Witnesses

/-- On the compact nontrivial group `Circle`, `RoelckeCompactification Circle` is homeomorphic to
`Circle` itself. -/
noncomputable def roelckeCompactificationHomeomorphCircle :
    RoelckeCompactification Circle ≃ₜ Circle :=
  @UniformEquiv.toHomeomorph (RoelckeCompactification Circle) Circle inferInstance
    (IsTopologicalGroup.roelckeUniformSpace Circle)
    (@UniformSpace.SamuelCompactification.equivSelf Circle
      (IsTopologicalGroup.roelckeUniformSpace Circle) inferInstance inferInstance)

/-- On the compact nontrivial group `Circle`, `MaximalGCompactification Circle Circle` is
homeomorphic to `Circle` itself. -/
noncomputable def maximalGCompactificationHomeomorphCircle :
    MaximalGCompactification Circle Circle ≃ₜ Circle :=
  (maximalGCompactificationHomeomorphRoelckeOfSIN Circle).trans
    roelckeCompactificationHomeomorphCircle

private lemma nonempty_remainder_roelckeUnit_of_not_compactSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T0Space G] (hnc : ¬ CompactSpace G) :
    (compactificationRemainder (roelckeUnit G)).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, compactificationRemainder_def, Ne, Set.compl_empty_iff]
  refine fun hsurj ↦ hnc ⟨(isDenseEmbedding_roelckeUnit G).isEmbedding.isCompact_iff.mpr ?_⟩
  simpa [hsurj] using isCompact_univ

/-- On the noncompact abelian (hence SIN) group `Multiplicative ℝ`, `MaximalGCompactification` and
`RoelckeCompactification` are canonically homeomorphic. -/
noncomputable def maximalGCompactificationHomeomorphRoelckeMultiplicativeReal :
    MaximalGCompactification (Multiplicative ℝ) (Multiplicative ℝ) ≃ₜ
      RoelckeCompactification (Multiplicative ℝ) :=
  maximalGCompactificationHomeomorphRoelckeOfSIN (Multiplicative ℝ)

/-- The Roelcke compactification remainder of `Multiplicative ℝ` is nonempty. -/
theorem nonempty_compactificationRemainder_roelckeUnit_multiplicativeReal :
    (compactificationRemainder (roelckeUnit (Multiplicative ℝ))).Nonempty := by
  refine nonempty_remainder_roelckeUnit_of_not_compactSpace fun _ ↦ ?_
  have hcomp : IsCompact (Set.univ : Set ℝ) := by
    rw [← Equiv.range_eq_univ Multiplicative.toAdd]; exact isCompact_range continuous_toAdd
  exact not_bddAbove_univ hcomp.bddAbove

/-- On the discrete nontrivial SIN group `Multiplicative ℤ`, `MaximalGCompactification` and
`RoelckeCompactification` are canonically homeomorphic. -/
noncomputable def maximalGCompactificationHomeomorphRoelckeMultiplicativeInt :
    MaximalGCompactification (Multiplicative ℤ) (Multiplicative ℤ) ≃ₜ
      RoelckeCompactification (Multiplicative ℤ) :=
  maximalGCompactificationHomeomorphRoelckeOfSIN (Multiplicative ℤ)

/-- The Roelcke compactification remainder of `Multiplicative ℤ` is nonempty. -/
theorem nonempty_compactificationRemainder_roelckeUnit_multiplicativeInt :
    (compactificationRemainder (roelckeUnit (Multiplicative ℤ))).Nonempty := by
  refine nonempty_remainder_roelckeUnit_of_not_compactSpace fun _ ↦ ?_
  have hcomp : IsCompact (Set.univ : Set ℤ) := by
    rw [← Equiv.range_eq_univ Multiplicative.toAdd]; exact isCompact_range continuous_toAdd
  exact not_bddAbove_univ hcomp.bddAbove

private lemma comap_inv_leftUniformSpace_eq_rightUniformSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    UniformSpace.comap (Inv.inv : G → G) (IsTopologicalGroup.leftUniformSpace G) =
      IsTopologicalGroup.rightUniformSpace G := by
  ext E
  change E ∈ comap (Prod.map Inv.inv Inv.inv) (comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 1)) ↔
    E ∈ comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1)
  rw [comap_comap]; simp only [mem_comap]
  refine ⟨fun ⟨U, hU, hsub⟩ ↦ ⟨U⁻¹, inv_mem_nhds_one G hU, fun p hxy ↦ ?_⟩,
    fun ⟨U, hU, hsub⟩ ↦ ⟨U⁻¹, inv_mem_nhds_one G hU, fun p hxy ↦ hsub ?_⟩⟩
  · rcases p with ⟨x, y⟩; have h1 : y * x⁻¹ ∈ U⁻¹ := hxy
    exact hsub (by change (x⁻¹)⁻¹ * y⁻¹ ∈ U; simpa using Set.mem_inv.mp h1)
  · rcases p with ⟨x, y⟩
    have h1 : x * y⁻¹ ∈ U⁻¹ := by simpa [Function.comp_apply, Prod.map] using hxy
    change y * x⁻¹ ∈ U; simpa using Set.mem_inv.mp h1

/-- On the non-SIN group `GL(2, ℝ)`, `maximalEquiuniformity G G` strictly refines (`<`)
`roelckeUniformSpace G`. -/
theorem maximalEquiuniformity_lt_roelckeUniformSpace_GL_fin_two_real :
    maximalEquiuniformity (Matrix.GeneralLinearGroup (Fin 2) ℝ)
        (Matrix.GeneralLinearGroup (Fin 2) ℝ) <
      IsTopologicalGroup.roelckeUniformSpace (Matrix.GeneralLinearGroup (Fin 2) ℝ) := by
  let G := Matrix.GeneralLinearGroup (Fin 2) ℝ
  rw [maximalEquiuniformity_self_eq_rightUniformSpace G]
  refine lt_of_le_of_ne (IsTopologicalGroup.rightUniformSpace_le_roelckeUniformSpace G) fun heq ↦ ?_
  have hle : IsTopologicalGroup.leftUniformSpace G ≤ IsTopologicalGroup.rightUniformSpace G :=
    (IsTopologicalGroup.leftUniformSpace_le_roelckeUniformSpace G).trans heq.symm.le
  have htwo : IsTopologicalGroup.twoSidedUniformSpace G = IsTopologicalGroup.leftUniformSpace G :=
    (IsTopologicalGroup.twoSidedUniformSpace_eq_inf G).trans (inf_eq_left.mpr hle)
  have hrle : IsTopologicalGroup.rightUniformSpace G ≤ IsTopologicalGroup.leftUniformSpace G := by
    rw [← comap_inv_leftUniformSpace_eq_rightUniformSpace G]
    have huc := uniformContinuous_iff_le_comap.mp
      (IsTopologicalGroup.uniformContinuous_inv_twoSided G)
    calc UniformSpace.comap (Inv.inv : G → G) (IsTopologicalGroup.leftUniformSpace G)
        = UniformSpace.comap Inv.inv (IsTopologicalGroup.twoSidedUniformSpace G) := by rw [htwo]
      _ ≤ UniformSpace.comap Inv.inv (UniformSpace.comap Inv.inv
            (IsTopologicalGroup.twoSidedUniformSpace G)) := UniformSpace.comap_monotone huc
      _ = IsTopologicalGroup.twoSidedUniformSpace G := by
            rw [← UniformSpace.comap_comap, inv_involutive.comp_self, UniformSpace.comap_id, id_eq]
      _ = IsTopologicalGroup.leftUniformSpace G := htwo
  exact TopologicalGroup.leftUniformSpace_ne_rightUniformSpace_GL_fin_two_real
    (le_antisymm hle hrle)

/-- On `GL(2, ℝ)`, the bilateral uniformity `twoSidedUniformSpace` is not an equiuniformity for
left multiplication. -/
theorem not_isEquiuniformity_twoSidedUniformSpace_GL_fin_two_real :
    ¬ IsEquiuniformity (Matrix.GeneralLinearGroup (Fin 2) ℝ)
      (IsTopologicalGroup.twoSidedUniformSpace (Matrix.GeneralLinearGroup (Fin 2) ℝ)) :=
  mt (isEquiuniformity_twoSidedUniformSpace_iff_isSINGroup _).mp
    TopologicalGroup.not_isSINGroup_GL_fin_two_real

end Witnesses

end TopologicalSpace
