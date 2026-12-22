module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.ProjectiveLimit
public import Mathlib.NumberTheory.Padics.PadicIntegers

import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.YamabeApprox
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Profinite Lie Approximation, Sharpness Counterexamples, and the Gleason–Yamabe Theorem

Building on the projective-limit and Lie-approximation-tower foundations in
`PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.ProjectiveLimit`, this module develops
profinite projective Lie approximation via reverse-ordered open normal subgroups
(`TopologicalGroup.DualOpenNormalSubgroup`, including `CantorGroup` and `Multiplicative ℤ_[p]`),
hypothesis-sharpness counterexamples for the no-small-subgroups criterion on `ℤ_[p]` and `ℚ_[p]`
and for almost-connectedness via the shift-Cantor semidirect product, conjugation-invariant
identity neighborhoods and local Lie approximation for locally profinite groups, the
no-small-subgroups criterion under projective Lie approximation, and the canonical
Gleason–Yamabe theorem (`TopologicalGroup.gleason_yamabe_admitsLieApproximation`) together
with Hilbert's fifth problem, Yamabe's approximation theorem, and Montgomery–Zippin local Lie
approximation corollaries.

## Main declarations

- `TopologicalGroup.DualOpenNormalSubgroup`,
  `TopologicalGroup.isLieApproximationTower_dualOpenNormalSubgroup`,
  `TopologicalGroup.admitsLieApproximation_of_profinite`,
  `TopologicalGroup.admitsLieApproximation_cantorGroup`,
  `TopologicalGroup.admitsLieApproximation_multiplicative_padicInt`: reverse-ordered open normal
  subgroups and unconditional profinite/$p$-adic projective Lie approximation.
- `TopologicalGroup.not_hasNoSmallSubgroups_multiplicative_padicInt`,
  `TopologicalGroup.not_isFiniteDimRealLieGroup_multiplicative_padicInt`,
  `TopologicalGroup.not_hasNoSmallSubgroups_multiplicative_padic`,
  `TopologicalGroup.not_isFiniteDimRealLieGroup_multiplicative_padic`,
  `TopologicalGroup.exists_nontrivial_locallyCompact_t2_not_admitsLieApproximation`: sharpness
  counterexamples for no-small-subgroups on `ℤ_[p]`/`ℚ_[p]` and for almost-connectedness.
- `TopologicalGroup.exists_open_nhds_one_conj_invariant_subset`,
  `TopologicalGroup.isCompact_of_isAlmostConnected_of_isLocallyProfinite`,
  `TopologicalGroup.exists_open_compact_admitsLieApproximation_of_isLocallyProfinite`,
  `TopologicalGroup.isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_admitsLieApproximation`,
  `TopologicalGroup.exists_open_almostConnected_subgroup_superset_compact`: conjugation-invariant
  identity neighborhoods, locally profinite local Lie approximation, the no-small-subgroups
  equivalence under projective Lie approximation, and open almost-connected subgroup covers.
- `TopologicalGroup.gleason_yamabe_admitsLieApproximation`,
  `TopologicalGroup.isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups`,
  `TopologicalGroup.exists_isLieQuotientKernel_subset_nhds`,
  `TopologicalGroup.exists_open_almostConnected_admitsLieApproximation`,
  `TopologicalGroup.exists_openSubgroup_isFiniteDimRealLieGroup_of_hasNoSmallSubgroups`:
  the canonical Gleason–Yamabe theorem, Hilbert's fifth problem, Yamabe's approximation
  theorem, and Montgomery–Zippin open almost-connected Lie subgroup corollaries.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

section GleasonYamabeApproximation

namespace TopologicalGroup

universe u

/-- Wrapper around `OpenNormalSubgroup G` ordered by reverse inclusion
($A \le B \iff B \subseteq A$) so larger indices give smaller open normal subgroups. -/
@[ext]
structure DualOpenNormalSubgroup (G : Type u) [Group G] [TopologicalSpace G] where
  /-- Underlying open normal subgroup of $G$. -/
  val : OpenNormalSubgroup G

/-- Definitional eta-identity for `DualOpenNormalSubgroup`. -/
lemma DualOpenNormalSubgroup.mk_def {G : Type u} [Group G] [TopologicalSpace G]
    (j : DualOpenNormalSubgroup G) : j = ⟨j.val⟩ := rfl

@[simp]
theorem DualOpenNormalSubgroup.mk_val {G : Type u} [Group G] [TopologicalSpace G]
    (N : OpenNormalSubgroup G) : (DualOpenNormalSubgroup.mk N).val = N := rfl

/-- Reverse-inclusion preorder on `DualOpenNormalSubgroup G`. -/
instance instPreorderDualOpenNormalSubgroup {G : Type u} [Group G] [TopologicalSpace G] :
    Preorder (DualOpenNormalSubgroup G) where
  le a b := b.val.toSubgroup ≤ a.val.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := le_trans hbc hab

/-- Upward directedness of `DualOpenNormalSubgroup G` via binary intersection of open normal
subgroups. -/
instance instIsDirectedDualOpenNormalSubgroup {G : Type u} [Group G] [TopologicalSpace G] :
    IsDirected (DualOpenNormalSubgroup G) (· ≤ ·) where
  directed a b :=
    ⟨⟨a.val ⊓ b.val⟩,
      show (a.val ⊓ b.val).toSubgroup ≤ a.val.toSubgroup from inf_le_left,
      show (a.val ⊓ b.val).toSubgroup ≤ b.val.toSubgroup from inf_le_right⟩

/-- Nonemptiness of `DualOpenNormalSubgroup G` witnessed by the whole group `⊤`. -/
instance instNonemptyDualOpenNormalSubgroup {G : Type u} [Group G] [TopologicalSpace G] :
    Nonempty (DualOpenNormalSubgroup G) :=
  ⟨⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ, isNormal' := inferInstance }⟩⟩

/-- On every profinite (compact, totally disconnected) topological group $G$, the family of all
open normal subgroups ordered by reverse inclusion (`DualOpenNormalSubgroup G`) forms a projective
Lie approximation tower. -/
theorem isLieApproximationTower_dualOpenNormalSubgroup (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    Subgroup.IsLieApproximationTower (fun j : DualOpenNormalSubgroup G ↦ j.val.toSubgroup) := by
  have _ : T2Space G := IsTopologicalGroup.t2Space_iff_one_closed.mpr <| by
    rw [← connectedComponent_eq_singleton (1 : G)]
    exact isClosed_connectedComponent
  refine ⟨fun j ↦ isLieQuotientKernel_openNormalSubgroup j.val,
    fun _ _ hab ↦ hab, ?_, fun U hU ↦ ?_⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    by_contra hg1
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := G) (isClosed_singleton (x := g)).isOpen_compl
      (fun h1g ↦ hg1 (Set.mem_singleton_iff.mp h1g).symm)
    exact hN ((Subgroup.mem_iInf.mp hg) ⟨N⟩) rfl
  · obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
    obtain ⟨N, hNV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1V
    exact ⟨⟨N⟩, hNV.trans hVU⟩

/-- **Profinite Lie-limit realization**: every profinite (compact, totally disconnected)
topological group $G$ unconditionally satisfies `AdmitsLieApproximation`, indexed by open normal
subgroups ordered by reverse inclusion. -/
theorem admitsLieApproximation_of_profinite (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    AdmitsLieApproximation G :=
  ⟨DualOpenNormalSubgroup G, inferInstance, inferInstance, inferInstance,
    fun j ↦ j.val.toSubgroup, isLieApproximationTower_dualOpenNormalSubgroup G⟩

/-- Positive non-Lie witness: `CantorGroup` unconditionally satisfies `AdmitsLieApproximation`. -/
theorem admitsLieApproximation_cantorGroup : AdmitsLieApproximation CantorGroup :=
  admitsLieApproximation_of_profinite CantorGroup

/-- Positive non-Lie arithmetic witness: the additive group of $p$-adic integers $\mathbb{Z}_p$
(written multiplicatively) is profinite and hence unconditionally satisfies
`AdmitsLieApproximation`. -/
theorem admitsLieApproximation_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    AdmitsLieApproximation (Multiplicative ℤ_[p]) :=
  admitsLieApproximation_of_profinite (Multiplicative ℤ_[p])

/-- Sharpness of `HasNoSmallSubgroups`: the compact totally disconnected group
`Multiplicative ℤ_[p]` contains arbitrarily small nontrivial open subgroups $p^k \mathbb{Z}_p$ and
therefore fails `HasNoSmallSubgroups`. -/
theorem not_hasNoSmallSubgroups_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ HasNoSmallSubgroups (Multiplicative ℤ_[p]) := by
  rintro ⟨U, hU, htriv⟩
  have hU0 : Multiplicative.ofAdd ⁻¹' U ∈ 𝓝 (0 : ℤ_[p]) := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU0
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  let r : ℝ := (p : ℝ) ^ (-(k : ℤ))
  let K : Subgroup (Multiplicative ℤ_[p]) :=
    { carrier := {x | ‖Multiplicative.toAdd x‖ ≤ r}
      one_mem' := by
        change ‖(0 : ℤ_[p])‖ ≤ r
        rw [norm_zero]
        exact zpow_nonneg (Nat.cast_nonneg p) _
      mul_mem' := fun {a b} ha hb ↦ by
        have htri : dist (Multiplicative.toAdd a + Multiplicative.toAdd b) 0 ≤
            max (dist (Multiplicative.toAdd a + Multiplicative.toAdd b) (Multiplicative.toAdd a))
              (dist (Multiplicative.toAdd a) 0) :=
          IsUltrametricDist.dist_triangle_max _ _ _
        simp only [dist_eq_norm, sub_zero, add_sub_cancel_left] at htri
        exact htri.trans (max_le hb ha)
      inv_mem' := fun {a} ha ↦ by
        change ‖-(Multiplicative.toAdd a)‖ ≤ r
        simpa [norm_neg] using ha }
  have hKU : (K : Set (Multiplicative ℤ_[p])) ⊆ U := fun x hx ↦
    hball (by
      change dist (Multiplicative.toAdd x) 0 < ε
      rw [dist_zero_right]
      exact hx.trans_lt hk)
  have hK_bot : K = ⊥ := htriv K hKU
  let g : Multiplicative ℤ_[p] := Multiplicative.ofAdd ((p : ℤ_[p]) ^ k)
  have hgK : g ∈ K := by
    change ‖(p : ℤ_[p]) ^ k‖ ≤ r
    rw [PadicInt.norm_p_pow]
  have hg1 : g = 1 := Subgroup.mem_bot.mp (hK_bot ▸ hgK)
  have hp0 : ((p : ℤ_[p]) ^ k) = 0 := congrArg Multiplicative.toAdd hg1
  have hp_ne : (p : ℤ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  exact pow_ne_zero k hp_ne hp0

/-- Sharpness of Hilbert's fifth problem: the compact totally disconnected group
`Multiplicative ℤ_[p]` is not a finite-dimensional smooth real Lie group. -/
theorem not_isFiniteDimRealLieGroup_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ IsFiniteDimRealLieGroup (Multiplicative ℤ_[p]) :=
  fun h ↦ not_hasNoSmallSubgroups_multiplicative_padicInt p h.hasNoSmallSubgroups

/-- Sharpness of `HasNoSmallSubgroups`: the locally compact non-compact group
`Multiplicative ℚ_[p]` contains `Multiplicative ℤ_[p]` as an open subgroup and therefore fails
`HasNoSmallSubgroups`. -/
theorem not_hasNoSmallSubgroups_multiplicative_padic (p : ℕ) [Fact p.Prime] :
    ¬ HasNoSmallSubgroups (Multiplicative ℚ_[p]) := by
  intro h
  refine not_hasNoSmallSubgroups_multiplicative_padicInt p ?_
  obtain ⟨U, hU, htriv⟩ := (hasNoSmallSubgroups_iff _).mp h
  let ι : Multiplicative ℤ_[p] →* Multiplicative ℚ_[p] :=
    (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative
  have hι_cont : Continuous ι := by
    change Continuous (Subtype.val : ℤ_[p] → ℚ_[p])
    exact continuous_subtypeVal
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    exact Subtype.ext (congrArg Multiplicative.toAdd hxy)
  refine ⟨ι ⁻¹' U, hι_cont.continuousAt.preimage_mem_nhds (by simpa [map_one] using hU),
    fun H hHU ↦ ?_⟩
  have hmap : H.map ι = ⊥ := htriv _ (by rintro _ ⟨x, hx, rfl⟩; exact hHU hx)
  exact eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hι_inj (by
    rw [map_one]
    exact Subgroup.mem_bot.mp (hmap ▸ Subgroup.mem_map_of_mem ι hx)))

/-- Sharpness of Hilbert's fifth problem: the locally compact totally disconnected group
`Multiplicative ℚ_[p]` is not a finite-dimensional smooth real Lie group. -/
theorem not_isFiniteDimRealLieGroup_multiplicative_padic (p : ℕ) [Fact p.Prime] :
    ¬ IsFiniteDimRealLieGroup (Multiplicative ℚ_[p]) :=
  fun h ↦ not_hasNoSmallSubgroups_multiplicative_padic p h.hasNoSmallSubgroups

/-- **Compact-subgroup conjugation-invariant identity neighborhoods**: for every topological group
$G$, compact subgroup $K \le G$, and identity neighborhood $O \in \mathcal{N}(1)$, there exists an
open neighborhood $O' \subseteq O$ of $1$ invariant under conjugation by $K$. -/
theorem exists_open_nhds_one_conj_invariant_subset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hK : CompactSpace K)
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ O' : Set G, IsOpen O' ∧ (1 : G) ∈ O' ∧ O' ⊆ O ∧
      ∀ k ∈ K, ∀ x ∈ O', k⁻¹ * x * k ∈ O' := by
  obtain ⟨U, hUO, hUo, h1U⟩ := mem_nhds_iff.mp hO
  have hK_comp : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr hK
  have hconj_open : IsOpen ((fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) ⁻¹' U) :=
    hUo.preimage (((continuous_fst.inv.mul continuous_snd).mul continuous_fst))
  have hstep : ∀ k : K, ∃ (Vk Wk : Set G),
      IsOpen Vk ∧ IsOpen Wk ∧ (k : G) ∈ Vk ∧ (1 : G) ∈ Wk ∧
      ∀ g ∈ Vk, ∀ x ∈ Wk, g⁻¹ * x * g ∈ U := fun k ↦ by
    have hsub : ({(k : G)} : Set G) ×ˢ ({(1 : G)} : Set G) ⊆
        (fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) ⁻¹' U := by
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      change (k : G)⁻¹ * 1 * (k : G) ∈ U
      rwa [mul_one, inv_mul_cancel]
    obtain ⟨Vk, Wk, hVk_o, hWk_o, hkV, h1W, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_singleton hconj_open hsub
    exact ⟨Vk, Wk, hVk_o, hWk_o, hkV (mem_singleton (k : G)), h1W (mem_singleton 1),
      fun g hg x hx ↦ @hVW (g, x) ⟨hg, hx⟩⟩
  classical
  choose Vk Wk hVk_o hWk_o hkV h1W hVW using hstep
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun k : K ↦ Vk k)
    (fun k ↦ hVk_o k) fun g hg ↦ mem_iUnion.mpr ⟨⟨g, hg⟩, hkV ⟨g, hg⟩⟩
  let W : Set G := ⋂ k ∈ s, Wk k
  have hWo : IsOpen W := isOpen_biInter_finset fun k _ ↦ hWk_o k
  have h1W_mem : (1 : G) ∈ W := mem_iInter₂.mpr fun k _ ↦ h1W k
  let conjHomeo : K → G ≃ₜ G := fun k ↦
    (Homeomorph.mulLeft (k : G)⁻¹).trans (Homeomorph.mulRight (k : G))
  let O' : Set G := ⋃ k : K, conjHomeo k '' W
  refine ⟨O', isOpen_iUnion fun k ↦ (conjHomeo k).isOpenMap _ hWo,
    mem_iUnion.mpr ⟨⟨1, K.one_mem⟩, 1, h1W_mem, by change (1 : G)⁻¹ * 1 * 1 = 1; group⟩,
    fun y hy ↦ ?_, fun k hkK y hy ↦ ?_⟩
  · obtain ⟨k, x, hxW, rfl⟩ := mem_iUnion.mp hy
    obtain ⟨k₀, hk₀s, hkV₀⟩ := mem_iUnion₂.mp (hs k.property)
    exact hUO (hVW k₀ k.val hkV₀ x ((mem_iInter₂.mp hxW) k₀ hk₀s))
  · obtain ⟨k₁, x, hxW, rfl⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨⟨k₁.val * k, K.mul_mem k₁.property hkK⟩, x, hxW, ?_⟩
    change (k₁.val * k)⁻¹ * x * (k₁.val * k) = k⁻¹ * (k₁.val⁻¹ * x * k₁.val) * k
    group

/-- In a locally profinite topological group $G$, every subgroup $H \le G$ that is almost connected
in the subspace topology is compact. -/
theorem isCompact_of_isAlmostConnected_of_isLocallyProfinite {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsLocallyProfinite G)
    (H : Subgroup G) (hH_ac : IsAlmostConnected H) :
    IsCompact (H : Set G) := by
  have _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  have _ : TotallyDisconnectedSpace H := Subtype.totallyDisconnectedSpace
  have hbot : Subgroup.connectedComponentOfOne H = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact Set.mem_singleton_iff.mp ((connectedComponent_eq_singleton (1 : H)) ▸ hx)
  have hbij : Function.Bijective
      (QuotientGroup.mk : H → H ⧸ Subgroup.connectedComponentOfOne H) := by
    refine ⟨fun x y hxy ↦ ?_, QuotientGroup.mk_surjective⟩
    have hmem : x⁻¹ * y ∈ Subgroup.connectedComponentOfOne H := QuotientGroup.eq.mp hxy
    rwa [hbot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  have hhomeo : IsHomeomorph (QuotientGroup.mk : H → H ⧸ Subgroup.connectedComponentOfOne H) :=
    { continuous := QuotientGroup.continuous_mk
      isOpenMap := fun U hU ↦ QuotientGroup.isOpenMap_coe _ hU
      bijective := hbij }
  have _ : CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) :=
    (isAlmostConnected_iff H).mp hH_ac
  exact isCompact_iff_compactSpace.mpr hhomeo.homeomorph.symm.compactSpace

/-- **Locally profinite local Lie-approximation theorem**: in any locally profinite topological
group $G$, every compact subgroup $K \le G$ is contained in a compact open subgroup $U \le G$ that
is almost connected and unconditionally satisfies `AdmitsLieApproximation`. -/
theorem exists_open_compact_admitsLieApproximation_of_isLocallyProfinite {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsLocallyProfinite G)
    (K : Subgroup G) (hK : CompactSpace K) :
    ∃ U : OpenSubgroup G,
      K ≤ U.toSubgroup ∧ CompactSpace U ∧ IsAlmostConnected U ∧
      AdmitsLieApproximation U := by
  have hG_iff := (isLocallyProfinite_iff G).mp hG
  have _ : T2Space G := hG_iff.1
  have _ : LocallyCompactSpace G := hG_iff.2.1
  have _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  obtain ⟨N₀, hN₀_comp, _⟩ := hG_iff.2.2 Set.univ Filter.univ_mem
  obtain ⟨O', hO'_open, h1O', hO'_sub, hO'_inv⟩ :=
    exists_open_nhds_one_conj_invariant_subset K hK (N₀.isOpen.mem_nhds N₀.one_mem)
  obtain ⟨N₁, _, hN₁_O'⟩ := hG_iff.2.2 O' (hO'_open.mem_nhds h1O')
  let M : Subgroup G := ⨅ k : K, Subgroup.map (MulAut.conj (k : G)).toMonoidHom N₀.toSubgroup
  have hN₁_le_M : N₁.toSubgroup ≤ M := fun x hx ↦ Subgroup.mem_iInf.mpr fun k ↦
    ⟨(k : G)⁻¹ * x * (k : G), hO'_sub (hO'_inv k.val k.property x (hN₁_O' hx)), by
      change (k : G) * ((k : G)⁻¹ * x * (k : G)) * (k : G)⁻¹ = x; group⟩
  have hM_open : IsOpen (M : Set G) := Subgroup.isOpen_mono hN₁_le_M N₁.isOpen
  have hM_sub_N₀ : (M : Set G) ⊆ (N₀ : Set G) := fun x hx ↦ by
    obtain ⟨n, hn, hnx⟩ := (Subgroup.mem_iInf.mp hx) ⟨1, K.one_mem⟩
    have heq : (MulAut.conj (1 : G)).toMonoidHom n = n := by
      change (1 : G) * n * (1 : G)⁻¹ = n; group
    rw [← hnx, heq]
    exact hn
  have hM_comp : IsCompact (M : Set G) :=
    (isCompact_iff_compactSpace.mpr hN₀_comp).of_isClosed_subset
      (⟨M, hM_open⟩ : OpenSubgroup G).isClosed hM_sub_N₀
  have hM_conj : ∀ {g : G}, g ∈ K → ∀ {m : G}, m ∈ M → g⁻¹ * m * g ∈ M := by
    intro g hg m hm
    rw [Subgroup.mem_iInf]
    intro k
    obtain ⟨n, hn, hnm⟩ := (Subgroup.mem_iInf.mp hm) ⟨g * k.val, K.mul_mem hg k.property⟩
    refine ⟨n, hn, ?_⟩
    change (k : G) * n * (k : G)⁻¹ = g⁻¹ * m * g
    have hnm' : (g * (k : G)) * n * (g * (k : G))⁻¹ = m := hnm
    rw [← hnm']
    group
  let Usub : Subgroup G :=
    { carrier := (fun p : G × G ↦ p.1 * p.2) '' ((K : Set G) ×ˢ (M : Set G))
      one_mem' := ⟨(1, 1), ⟨K.one_mem, M.one_mem⟩, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨⟨k₁, m₁⟩, ⟨hk₁, hm₁⟩, rfl⟩
          ⟨⟨k₂, m₂⟩, ⟨hk₂, hm₂⟩, rfl⟩
        exact ⟨(k₁ * k₂, (k₂⁻¹ * m₁ * k₂) * m₂),
          ⟨K.mul_mem hk₁ hk₂, M.mul_mem (hM_conj hk₂ hm₁) hm₂⟩, by group⟩
      inv_mem' := by
        rintro _ ⟨⟨k₁, m₁⟩, ⟨hk₁, hm₁⟩, rfl⟩
        have hm' : k₁ * m₁⁻¹ * k₁⁻¹ ∈ M := by
          simpa using hM_conj (K.inv_mem hk₁) (M.inv_mem hm₁)
        exact ⟨(k₁⁻¹, k₁ * m₁⁻¹ * k₁⁻¹),
          ⟨K.inv_mem hk₁, hm'⟩, by group⟩ }
  have hM_le_U : M ≤ Usub := fun m hm ↦ ⟨(1, m), ⟨K.one_mem, hm⟩, one_mul m⟩
  have hK_le_U : K ≤ Usub := fun k hk ↦ ⟨(k, 1), ⟨hk, M.one_mem⟩, mul_one k⟩
  let U : OpenSubgroup G := ⟨Usub, Subgroup.isOpen_mono hM_le_U hM_open⟩
  have hU_comp : CompactSpace U := isCompact_iff_compactSpace.mp
    (((isCompact_iff_compactSpace.mpr hK).prod hM_comp).image continuous_mul)
  have _ : CompactSpace U := hU_comp
  have _ : TotallyDisconnectedSpace U := Subtype.totallyDisconnectedSpace
  exact ⟨U, hK_le_U, hU_comp, isAlmostConnected_of_compactSpace U,
    admitsLieApproximation_of_profinite U⟩

/-- **No-small-subgroups criterion under projective Lie approximation**: a group $G$ with topology
satisfying `AdmitsLieApproximation G` is a Hausdorff finite-dimensional smooth real Lie group if
and only if $G$ has no small subgroups (`HasNoSmallSubgroups G`). -/
theorem isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_admitsLieApproximation {G : Type u}
    [Group G] [TopologicalSpace G] (hApprox : AdmitsLieApproximation G) :
    IsFiniteDimRealLieGroup G ↔ HasNoSmallSubgroups G := by
  refine ⟨fun hG ↦ hG.hasNoSmallSubgroups, fun hnss ↦ ?_⟩
  obtain ⟨U, hU, hU_triv⟩ := (hasNoSmallSubgroups_iff G).mp hnss
  obtain ⟨J, _, _, _, N, hN⟩ := hApprox
  obtain ⟨j, hj⟩ := hN.exists_subset_nhds hU
  have hker_bot : N j = ⊥ := hU_triv (N j) hj
  have hker_lie := hN.isLieQuotientKernel j
  let _ : (N j).Normal := hker_lie.normal
  have hlieQ : IsFiniteDimRealLieGroup (G ⧸ N j) := hker_lie.isFiniteDimRealLieGroup
  let eeq := QuotientGroup.congr (⊥ : Subgroup G) (N j) (MulEquiv.refl G)
    (by rw [hker_bot]; exact Subgroup.map_id ⊥)
  let e : G ≃ₜ* G ⧸ N j :=
    (QuotientGroup.quotientBotContinuousMulEquiv (G := G)).symm.trans
      { toEquiv := eeq.toEquiv
        map_mul' := eeq.map_mul
        continuous_toFun :=
          (QuotientGroup.isQuotientMap_mk (⊥ : Subgroup G)).continuous_iff.mpr
            QuotientGroup.continuous_mk
        continuous_invFun :=
          (QuotientGroup.isQuotientMap_mk (N j)).continuous_iff.mpr
            QuotientGroup.continuous_mk }
  exact hlieQ.of_continuousMulEquiv e

/-- Joint `[Nontrivial]` non-vacuity witness for the hypotheses and conclusion of
`gleason_yamabe_admitsLieApproximation`: `Circle` is a nontrivial locally compact Hausdorff
almost-connected topological group satisfying `AdmitsLieApproximation`. -/
private theorem exists_nontrivial_gleasonYamabe_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : Nontrivial G) (_ : IsAlmostConnected G),
      AdmitsLieApproximation G := by
  have hnt : Nontrivial Circle :=
    ⟨⟨1, -1, fun h ↦ by
      have hc := congrArg (Subtype.val : Circle → ℂ) h
      norm_num at hc⟩⟩
  exact ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hnt, isAlmostConnected_of_compactSpace Circle, admitsLieApproximation_circle⟩

/-- Semidirect product $\mathbb{Z} \ltimes (\mathbb{Z} \to \{1, -1\})$ with the shift action:
locally compact, Hausdorff, and totally disconnected, yet admitting no projective Lie
approximation because it is not almost connected. -/
private structure ShiftCantorGroup where
  shift : ℤ
  seq : ℤ → circleOrderTwoSubgroup

private noncomputable instance : Group ShiftCantorGroup where
  one := ⟨0, 1⟩
  mul x y := ⟨x.shift + y.shift, fun i ↦ x.seq i * y.seq (i - x.shift)⟩
  inv x := ⟨-x.shift, fun i ↦ (x.seq (i + x.shift))⁻¹⟩
  mul_assoc := fun ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ ⟨m₃, f₃⟩ ↦ by
    refine congrArg₂ ShiftCantorGroup.mk (add_assoc m₁ m₂ m₃) (funext fun i ↦ ?_)
    change (f₁ i * f₂ (i - m₁)) * f₃ (i - (m₁ + m₂)) =
      f₁ i * (f₂ (i - m₁) * f₃ ((i - m₁) - m₂))
    rw [sub_add_eq_sub_sub, mul_assoc]
  one_mul := fun ⟨m, f⟩ ↦ by
    refine congrArg₂ ShiftCantorGroup.mk (zero_add m) (funext fun i ↦ ?_)
    change 1 * f (i - 0) = f i
    simp
  mul_one := fun ⟨m, f⟩ ↦ by
    refine congrArg₂ ShiftCantorGroup.mk (add_zero m) (funext fun i ↦ ?_)
    change f i * 1 = f i
    simp
  inv_mul_cancel := fun ⟨m, f⟩ ↦ by
    refine congrArg₂ ShiftCantorGroup.mk (neg_add_cancel m) (funext fun i ↦ ?_)
    change (f (i + m))⁻¹ * f (i - (-m)) = 1
    simp [sub_neg_eq_add]

private def shiftCantorEquiv : ShiftCantorGroup ≃ ℤ × (ℤ → circleOrderTwoSubgroup) where
  toFun x := (x.shift, x.seq)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private noncomputable instance : TopologicalSpace ShiftCantorGroup :=
  TopologicalSpace.induced shiftCantorEquiv inferInstance

private noncomputable def shiftCantorHomeomorph :
    ShiftCantorGroup ≃ₜ ℤ × (ℤ → circleOrderTwoSubgroup) where
  toEquiv := shiftCantorEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private theorem continuous_shiftCantor_shift :
    Continuous (fun x : ShiftCantorGroup ↦ x.shift) :=
  continuous_fst.comp shiftCantorHomeomorph.continuous

private theorem continuous_shiftCantor_seq :
    Continuous (fun x : ShiftCantorGroup ↦ x.seq) :=
  continuous_snd.comp shiftCantorHomeomorph.continuous

private instance : IsTopologicalGroup ShiftCantorGroup where
  continuous_mul := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ (continuous_pi fun i ↦ ?_))
    · exact (continuous_shiftCantor_shift.comp continuous_fst).add
        (continuous_shiftCantor_shift.comp continuous_snd)
    · refine ((continuous_apply i).comp (continuous_shiftCantor_seq.comp continuous_fst)).mul ?_
      rw [continuous_iff_continuousAt]
      intro p₀
      have hopen : IsOpen {p : ShiftCantorGroup × ShiftCantorGroup | p.1.shift = p₀.1.shift} :=
        (isOpen_discrete {p₀.1.shift}).preimage
          (continuous_shiftCantor_shift.comp continuous_fst)
      have hconst : ContinuousAt
          (fun p : ShiftCantorGroup × ShiftCantorGroup ↦ p.2.seq (i - p₀.1.shift)) p₀ :=
        ((continuous_apply (i - p₀.1.shift)).comp
          (continuous_shiftCantor_seq.comp continuous_snd)).continuousAt
      refine hconst.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds rfl) fun p hp ↦ ?_)
      have hp' : p.1.shift = p₀.1.shift := hp
      rw [hp']
  continuous_inv := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ (continuous_pi fun i ↦ ?_))
    · exact continuous_shiftCantor_shift.neg
    · refine Continuous.inv ?_
      rw [continuous_iff_continuousAt]
      intro x₀
      have hopen : IsOpen {x : ShiftCantorGroup | x.shift = x₀.shift} :=
        (isOpen_discrete {x₀.shift}).preimage continuous_shiftCantor_shift
      have hconst : ContinuousAt (fun x : ShiftCantorGroup ↦ x.seq (i + x₀.shift)) x₀ :=
        ((continuous_apply (i + x₀.shift)).comp continuous_shiftCantor_seq).continuousAt
      refine hconst.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds rfl) fun x hx ↦ ?_)
      have hx' : x.shift = x₀.shift := hx
      rw [hx']

/-- Sharpness of `IsAlmostConnected` in `gleason_yamabe_admitsLieApproximation`: there exists a
nontrivial locally compact Hausdorff topological group that does not admit projective Lie
approximation (realized by $\mathbb{Z} \ltimes (\mathbb{Z} \to \{1, -1\})$ with the shift
action). -/
theorem exists_nontrivial_locallyCompact_t2_not_admitsLieApproximation :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : Nontrivial G),
      ¬ AdmitsLieApproximation G := by
  have hlc : LocallyCompactSpace ShiftCantorGroup :=
    shiftCantorHomeomorph.isOpenEmbedding.locallyCompactSpace
  have ht2 : T2Space ShiftCantorGroup := shiftCantorHomeomorph.symm.t2Space
  have hnt : Nontrivial ShiftCantorGroup :=
    ⟨⟨⟨0, 1⟩, ⟨1, 1⟩, fun h ↦ by
      have hs : (0 : ℤ) = 1 := congrArg ShiftCantorGroup.shift h
      omega⟩⟩
  refine ⟨ShiftCantorGroup, inferInstance, inferInstance, inferInstance, hlc, ht2, hnt, ?_⟩
  rintro ⟨J, _, _, _, N, hN⟩
  let U : Set ShiftCantorGroup := {x | x.shift = 0 ∧ x.seq 0 = 1}
  have hUo : IsOpen U :=
    ((isOpen_discrete ({0} : Set ℤ)).preimage continuous_shiftCantor_shift).inter
      ((isOpen_discrete ({1} : Set circleOrderTwoSubgroup)).preimage
        ((continuous_apply (0 : ℤ)).comp continuous_shiftCantor_seq))
  obtain ⟨j, hjU⟩ := hN.exists_subset_nhds (hUo.mem_nhds ⟨rfl, rfl⟩)
  let K : Subgroup ShiftCantorGroup := N j
  have hK : K.IsLieQuotientKernel := hN.isLieQuotientKernel j
  let _ : K.Normal := hK.normal
  obtain ⟨W, hW, hW_triv⟩ :=
    (hasNoSmallSubgroups_iff _).mp hK.isFiniteDimRealLieGroup.hasNoSmallSubgroups
  let ι : (ℤ → circleOrderTwoSubgroup) →* ShiftCantorGroup :=
    { toFun := fun f ↦ ⟨0, f⟩
      map_one' := rfl
      map_mul' := fun f g ↦
        congrArg₂ ShiftCantorGroup.mk (add_zero 0).symm (funext fun i ↦ by simp) }
  have hι_cont : Continuous ι :=
    continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)
  have hW_pre :
      ι ⁻¹' (QuotientGroup.mk ⁻¹' W) ∈ 𝓝 (1 : ℤ → circleOrderTwoSubgroup) :=
    (QuotientGroup.continuous_mk.comp hι_cont).continuousAt.preimage_mem_nhds
      (by simpa [map_one] using hW)
  rw [nhds_pi, Filter.mem_pi'] at hW_pre
  obtain ⟨I, V, h1V, hpiW⟩ := hW_pre
  let Hbase : Subgroup (ℤ → circleOrderTwoSubgroup) :=
    { carrier := {f | ∀ i ∈ I, f i = 1}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      inv_mem' := fun ha i hi ↦ by simp [ha i hi] }
  let H : Subgroup ShiftCantorGroup := Hbase.map ι
  have hH_sub_W : (H.map (QuotientGroup.mk' K) : Set (ShiftCantorGroup ⧸ K)) ⊆ W := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact hpiW fun i hi ↦ by simpa [hf i hi] using mem_of_mem_nhds (h1V i)
  have hH_quot_bot : H.map (QuotientGroup.mk' K) = ⊥ := hW_triv _ hH_sub_W
  have hH_le_K : H ≤ K := fun x hx ↦ by
    have hq1 : (QuotientGroup.mk x : ShiftCantorGroup ⧸ K) = 1 :=
      Subgroup.mem_bot.mp (hH_quot_bot ▸ Subgroup.mem_map_of_mem (QuotientGroup.mk' K) hx)
    exact (QuotientGroup.eq_one_iff x).mp hq1
  let k : ℤ := (I.sup Int.natAbs + 1 : ℕ)
  have hk_notMem : k ∉ I := fun hkI ↦ by
    have hle : k.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hkI
    have hk_abs : k.natAbs = I.sup Int.natAbs + 1 := Int.natAbs_natCast _
    omega
  let f : ℤ → circleOrderTwoSubgroup := fun i ↦ if i = k then ⟨-1, Or.inr rfl⟩ else 1
  have hf_mem : f ∈ Hbase := fun i hi ↦ by
    have hik : i ≠ k := fun h ↦ hk_notMem (h ▸ hi)
    simp [f, hik]
  have hxK : ι f ∈ K := hH_le_K (Subgroup.mem_map_of_mem ι hf_mem)
  let s : ShiftCantorGroup := ⟨-k, 1⟩
  have hconjK : s * ι f * s⁻¹ ∈ K := hK.normal.conj_mem (ι f) hxK s
  have hconj0 : (s * ι f * s⁻¹).seq 0 = 1 := (hjU hconjK).2
  have hval : (s * ι f * s⁻¹).seq 0 = ⟨-1, Or.inr rfl⟩ := by
    change ((1 : ℤ → circleOrderTwoSubgroup) 0 * f (0 - (-k))) *
        ((1 : ℤ → circleOrderTwoSubgroup) ((0 - (-k + 0)) + (-k)))⁻¹ = ⟨-1, Or.inr rfl⟩
    simp [f]
  rw [hval] at hconj0
  have hc : (-1 : ℂ) = 1 :=
    congrArg (fun z : circleOrderTwoSubgroup ↦ ((z : Circle) : ℂ)) hconj0
  norm_num at hc

/-- **Open almost-connected subgroup containing a prescribed compact subgroup**: in any locally
compact topological group $G$ (unconditionally, without assuming Hausdorffness or
`gleason_yamabe_admitsLieApproximation`), every compact subgroup $K \le G$ is contained in an
open (hence clopen and locally compact) almost-connected subgroup $U \le G$ with $G^\circ \le U$. -/
theorem exists_open_almostConnected_subgroup_superset_compact {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (K : Subgroup G) (hK : CompactSpace K) :
    ∃ U : OpenSubgroup G,
      K ≤ U.toSubgroup ∧ Subgroup.connectedComponentOfOne G ≤ U.toSubgroup ∧
      IsAlmostConnected U := by
  let N₀ := Subgroup.connectedComponentOfOne G
  let Q := G ⧸ N₀
  have hQ_lc : LocallyCompactSpace Q :=
    IsOpenQuotientMap.locallyCompactSpace
      ⟨QuotientGroup.mk_surjective, QuotientGroup.continuous_mk,
        fun V hV ↦ QuotientGroup.isOpenMap_coe _ hV⟩
  have hQ_lpf : IsLocallyProfinite Q :=
    (isLocallyProfinite_iff_totallyDisconnectedSpace Q).mpr
      ⟨t2Space_quotient_connectedComponentOfOne G, hQ_lc, inferInstance⟩
  let KQ : Subgroup Q := K.map (QuotientGroup.mk' N₀)
  have hKQ_comp : CompactSpace KQ := isCompact_iff_compactSpace.mp
    ((isCompact_iff_compactSpace.mpr hK).image QuotientGroup.continuous_mk)
  obtain ⟨UQ, hKQ_le_UQ, hUQ_comp, _, _⟩ :=
    exists_open_compact_admitsLieApproximation_of_isLocallyProfinite hQ_lpf KQ hKQ_comp
  let U : OpenSubgroup G :=
    { toSubgroup := UQ.toSubgroup.comap (QuotientGroup.mk' N₀)
      isOpen' := UQ.isOpen.preimage QuotientGroup.continuous_mk }
  have hK_le : K ≤ U.toSubgroup := fun k hk ↦ hKQ_le_UQ ⟨k, hk, rfl⟩
  have hG0_le : N₀ ≤ U.toSubgroup := Subgroup.connectedComponentOfOne_le_of_isOpen U.isOpen
  have hG0_eq : Subgroup.map U.toSubgroup.subtype (Subgroup.connectedComponentOfOne U) = N₀ := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    change (∃ x : U, x ∈ connectedComponent (1 : U) ∧ (x : G) = g) ↔
      g ∈ connectedComponent (1 : G)
    refine ⟨?_, fun hg ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact continuous_subtypeVal.image_connectedComponent_subset (1 : U) ⟨x, hx, rfl⟩
    · have hclopen : IsClopen (U : Set G) := ⟨U.isClosed, U.isOpen⟩
      have h1 : Subtype.val '' connectedComponent (1 : U) = connectedComponent (1 : G) :=
        (connectedComponentIn_eq_image (F := (U : Set G)) U.one_mem).symm.trans
          (hclopen.connectedComponentIn_eq U.one_mem)
      rw [← h1] at hg
      exact hg
  let φ : U →* UQ :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk x.val, x.property⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨g, hq⟩, rfl⟩
  let ψ : (U ⧸ Subgroup.connectedComponentOfOne U) → UQ :=
    QuotientGroup.lift (Subgroup.connectedComponentOfOne U) φ fun x hx ↦ by
      ext1
      change (QuotientGroup.mk x.val : Q) = 1
      rw [QuotientGroup.eq_one_iff, ← hG0_eq]
      exact ⟨x, hx, rfl⟩
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq]
    have hφ1 : φ (x⁻¹ * y) = 1 := by rw [map_mul, map_inv]; exact inv_mul_eq_one.mpr hab
    have hg0 : (x⁻¹ * y).val ∈ N₀ :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hφ1)
    rw [← hG0_eq] at hg0
    obtain ⟨z, hz, hzx⟩ := hg0
    exact Subtype.ext hzx ▸ hz
  have hψ_surj : Function.Surjective ψ := fun k ↦ by
    obtain ⟨x, rfl⟩ := hφ_surj k
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hψ_open : IsOpenMap ψ := fun V hV ↦ by
    have himg : IsOpen (Subtype.val '' ((QuotientGroup.mk :
        U → U ⧸ Subgroup.connectedComponentOfOne U) ⁻¹' V)) :=
      U.isOpen.isOpenMap_subtypeVal _ (hV.preimage QuotientGroup.continuous_mk)
    have hQopen : IsOpen ((QuotientGroup.mk : G → Q) ''
        (Subtype.val '' ((QuotientGroup.mk :
          U → U ⧸ Subgroup.connectedComponentOfOne U) ⁻¹' V))) :=
      QuotientGroup.isOpenMap_coe _ himg
    have heq : ψ '' V = Subtype.val ⁻¹' ((QuotientGroup.mk : G → Q) ''
        (Subtype.val '' ((QuotientGroup.mk :
          U → U ⧸ Subgroup.connectedComponentOfOne U) ⁻¹' V))) := by
      ext ⟨q, hq⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, hψz⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
        exact ⟨x.val, ⟨x, hz, rfl⟩, congrArg Subtype.val hψz⟩
      · rintro ⟨g, ⟨x, hx, rfl⟩, hgq⟩
        exact ⟨QuotientGroup.mk x, hx, Subtype.ext hgq⟩
    exact heq ▸ hQopen.preimage continuous_subtypeVal
  have _ : CompactSpace UQ := hUQ_comp
  have hψ_cont_inv : Continuous (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm :=
    (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).continuous_symm_iff.mpr hψ_open
  have hcomp_quot : CompactSpace (U ⧸ Subgroup.connectedComponentOfOne U) :=
    ⟨by
      rw [← (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm.surjective.range_eq]
      exact isCompact_range hψ_cont_inv⟩
  exact ⟨U, hK_le, hG0_le, (isAlmostConnected_iff U).mpr hcomp_quot⟩

/-- **Gleason–Yamabe Structure Theorem** (Gleason 1952; Montgomery–Zippin 1952; Yamabe 1953):
every almost-connected locally compact Hausdorff topological group $G$ admits a projective Lie
approximation tower (`AdmitsLieApproximation G`).

In the classical three-stage proof: (1) Gleason constructs nontrivial continuous one-parameter
subgroups $\mathbb{R} \to G$ in non-discrete locally compact Hausdorff groups without small
subgroups via Haar-convolved escape seminorms; (2) Peter–Weyl theory, Cartan's closed-subgroup
theorem, and the adjoint action on the Lie algebra of one-parameter subgroups upgrade
no-small-subgroups groups to finite-dimensional smooth real Lie groups; and (3) Yamabe's commutator
shrinkage on precompact identity neighborhoods traps small subgroups inside compact normal kernels
with Lie quotients, yielding an antitone directed tower converging to $\{1\}$. -/
theorem gleason_yamabe_admitsLieApproximation {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hAC : IsAlmostConnected G) :
    AdmitsLieApproximation G :=
  gleason_yamabe_admitsLieApproximation_proof hAC

/-- **Hilbert's fifth problem (no-small-subgroups characterization)**: an almost-connected locally
compact Hausdorff topological group $G$ is a Hausdorff finite-dimensional smooth real Lie group if
and only if $G$ has no small subgroups. -/
theorem isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hAC : IsAlmostConnected G) :
    IsFiniteDimRealLieGroup G ↔ HasNoSmallSubgroups G :=
  isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_admitsLieApproximation
    (gleason_yamabe_admitsLieApproximation hAC)

/-- **Yamabe's approximation theorem**: in every almost-connected locally compact Hausdorff
topological group $G$, every identity neighborhood $U \in \mathcal{N}(1)$ contains a compact normal
subgroup $N \trianglelefteq G$ whose quotient $G / N$ is a finite-dimensional smooth real Lie
group. -/
theorem exists_isLieQuotientKernel_subset_nhds {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (hAC : IsAlmostConnected G)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, N.IsLieQuotientKernel ∧ (N : Set G) ⊆ U := by
  obtain ⟨_, _, _, _, N, hN⟩ := gleason_yamabe_admitsLieApproximation hAC
  obtain ⟨j, hj⟩ := hN.exists_subset_nhds hU
  exact ⟨N j, hN.isLieQuotientKernel j, hj⟩

/-- **Montgomery–Zippin local projective Lie approximation**: in every locally compact Hausdorff
topological group $G$, every compact subgroup $K \le G$ is contained in an open almost-connected
subgroup $U \le G$ containing $G^\circ$ such that $U$ admits projective Lie approximation
(`AdmitsLieApproximation U`). -/
theorem exists_open_almostConnected_admitsLieApproximation {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (K : Subgroup G) (hK : CompactSpace K) :
    ∃ U : OpenSubgroup G,
      K ≤ U.toSubgroup ∧ Subgroup.connectedComponentOfOne G ≤ U.toSubgroup ∧
      IsAlmostConnected U ∧ AdmitsLieApproximation U := by
  obtain ⟨U, hKU, hG0U, hAC⟩ := exists_open_almostConnected_subgroup_superset_compact K hK
  have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have _ : T2Space U := inferInstance
  exact ⟨U, hKU, hG0U, hAC, gleason_yamabe_admitsLieApproximation hAC⟩

/-- **Montgomery–Zippin open Lie subgroup theorem**: every locally compact Hausdorff topological
group $G$ with no small subgroups (without assuming almost-connectedness) contains an open
almost-connected subgroup $U \le G$ containing $G^\circ$ that is a finite-dimensional smooth real
Lie group. -/
theorem exists_openSubgroup_isFiniteDimRealLieGroup_of_hasNoSmallSubgroups {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hNSS : HasNoSmallSubgroups G) :
    ∃ U : OpenSubgroup G,
      Subgroup.connectedComponentOfOne G ≤ U.toSubgroup ∧
      IsAlmostConnected U ∧ IsFiniteDimRealLieGroup U := by
  obtain ⟨U, _, hG0U, hAC, hApprox⟩ :=
    exists_open_almostConnected_admitsLieApproximation (⊥ : Subgroup G) inferInstance
  exact ⟨U, hG0U, hAC,
    (isFiniteDimRealLieGroup_iff_hasNoSmallSubgroups_of_admitsLieApproximation hApprox).mpr
      (hNSS.openSubgroup U)⟩

end TopologicalGroup

end GleasonYamabeApproximation
