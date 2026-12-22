module

public import PaperLib.Probability.Combinatorics.LocalWeakConvergence

/-!
# Component Density and Giant-Component Asymptotics under Local Convergence

This module develops deterministic connected-component counting and largest-component tail bounds
for finite multigraphs, together with asymptotic laws for the normalized component count and the
largest connected component proportion under Benjamini--Schramm local weak convergence and local
convergence in probability over `Graph.RootedMultigraphClass`, under standard Lean axioms.

## Main declarations

* `Graph.maxComponentCard`, `Graph.maxComponentCard_le_add_ncard_lt`,
  `Graph.maxComponentCard_le_add_ncard_closedBallSet_lt`: largest connected component vertex
  cardinality of a multigraph and its deterministic tail bounds in terms of component sizes and
  radius-`k` closed balls.
* `Graph.RootedMultigraphClass.isClopen_lt_componentENCard`,
  `Graph.RootedMultigraphClass.gtComponentCardBCF`,
  `Graph.RootedMultigraphClass.invComponentCardBCF`,
  `Graph.RootedMultigraphClass.tendsto_measureReal_lt_componentENCard`: bounded continuous
  component-tail indicator and reciprocal component-size observable on
  `Graph.RootedMultigraphClass`, together with survival-probability tail convergence.
* `Graph.componentCount_eq_sum_invComponentCard`,
  `Graph.componentCount_div_card_eq_empiricalRootedAvg`,
  `Graph.maxComponentCard_div_card_le_add_empiricalRootedAvg`: exact reciprocal-size identity for
  the number of connected components and normalized giant-component upper bound via empirical
  rooted averages.
* `ProbabilityTheory.TendstoLocallyWeakly.tendsto_expected_componentCount_div`,
  `ProbabilityTheory.TendstoLocallyInProb.tendsto_componentCount_div`: convergence of normalized
  component counts in expectation and in probability to `∫ invComponentCard ∂μ`.
* `ProbabilityTheory.TendstoLocallyInProb.tendsto_maxComponentCard_gt_zero`,
  `ProbabilityTheory.TendstoLocallyInProb.tendsto_maxComponentCard_gt_zero_of_forall`,
  `ProbabilityTheory.TendstoLocallyInProb.tendsto_maxComponentCard_le_one`,
  `ProbabilityTheory.TendstoLocallyWeakly.limsup_expected_maxComponentCard_div_le`: asymptotic
  upper bounds for the largest connected component in probability and in expectation in terms of
  the limiting infinite-component probability `μ({x | componentENCard x = ⊤})`.
* `ProbabilityTheory.exists_matching_localConvergence`: explicit non-vacuity benchmark on growing
  `(n + 1)`-edge disjoint matchings on `2 * (n + 1)` vertices.

## References

* Remco van der Hofstad, Manish Pandey, *Connectivity of random graphs after centrality-based
  vertex removal*, arXiv:2303.16596 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Graph NNReal Topology

universe u v u₁ u₂ u₃

namespace Graph

/-! ### Largest Connected Component Cardinality and Deterministic Tail Bounds -/

section MaxComponent

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Vertex cardinality of a largest connected component of `G` (`0` when `V(G) = ∅`). -/
noncomputable def maxComponentCard (G : Graph α β) : ℕ :=
  sSup ((fun C : G.ConnectedComponent ↦ V(C.val).ncard) '' Set.univ)

/-- Unfolding identity for `Graph.maxComponentCard`. -/
theorem maxComponentCard_def (G : Graph α β) :
    G.maxComponentCard = sSup ((fun C : G.ConnectedComponent ↦ V(C.val).ncard) '' Set.univ) :=
  (rfl)

private theorem bddAbove_component_ncard (G : Graph α β) [Finite V(G)] :
    BddAbove ((fun C : G.ConnectedComponent ↦ V(C.val).ncard) '' Set.univ) :=
  ⟨V(G).ncard, by
    rintro _ ⟨C, -, rfl⟩
    exact Set.ncard_le_ncard C.property.le.vertexSet_mono (Set.toFinite V(G))⟩

@[simp] theorem maxComponentCard_bot : (⊥ : Graph α β).maxComponentCard = 0 := by
  have hem : ((fun C : (⊥ : Graph α β).ConnectedComponent ↦ V(C.val).ncard) '' Set.univ) = ∅ := by
    ext k; simp only [mem_image, mem_univ, true_and, mem_empty_iff_false, iff_false]
    rintro ⟨C, -⟩; obtain ⟨x, hx⟩ := C.property.nonempty
    exact C.property.le.vertexSet_mono hx
  simp [maxComponentCard_def, hem]

/-- Every connected component of a finite-vertex multigraph has size `≤ G.maxComponentCard`. -/
theorem ncard_connectedComponent_le_maxComponentCard {G : Graph α β} [Finite V(G)]
    (C : G.ConnectedComponent) : V(C.val).ncard ≤ G.maxComponentCard :=
  le_csSup (bddAbove_component_ncard G) ⟨C, Set.mem_univ C, rfl⟩

/-- The connected component of any vertex `v ∈ V(G)` has size `≤ G.maxComponentCard`. -/
theorem ncard_connectedComponentOf_le_maxComponentCard {G : Graph α β} [Finite V(G)]
    {v : α} (hv : v ∈ V(G)) : V((G.connectedComponentOf v hv).val).ncard ≤ G.maxComponentCard :=
  G.ncard_connectedComponent_le_maxComponentCard (G.connectedComponentOf v hv)

/-- On a finite nonempty multigraph, `G.maxComponentCard` is attained by a connected component. -/
theorem exists_connectedComponent_ncard_eq_maxComponentCard {G : Graph α β} [Finite V(G)]
    (hne : V(G).Nonempty) : ∃ C : G.ConnectedComponent, V(C.val).ncard = G.maxComponentCard := by
  obtain ⟨v, hv⟩ := hne
  have hmem := Nat.sSup_mem
    (s := (fun C : G.ConnectedComponent ↦ V(C.val).ncard) '' Set.univ)
    ⟨_, ⟨G.connectedComponentOf v hv, Set.mem_univ _, rfl⟩⟩ (bddAbove_component_ncard G)
  rcases hmem with ⟨C, -, hC⟩
  exact ⟨C, hC⟩

/-- The largest component cardinality never exceeds `V(G).ncard`. -/
theorem maxComponentCard_le_ncard_vertexSet (G : Graph α β) [Finite V(G)] :
    G.maxComponentCard ≤ V(G).ncard := by
  by_cases hne : V(G).Nonempty
  · obtain ⟨C, hC⟩ := G.exists_connectedComponent_ncard_eq_maxComponentCard hne
    exact hC ▸ Set.ncard_le_ncard C.property.le.vertexSet_mono (Set.toFinite V(G))
  · have hem : ((fun C : G.ConnectedComponent ↦ V(C.val).ncard) '' Set.univ) = ∅ := by
      ext k; simp only [mem_image, mem_univ, true_and, mem_empty_iff_false, iff_false]
      rintro ⟨C, -⟩; obtain ⟨x, hx⟩ := C.property.nonempty
      exact hne ⟨x, C.property.le.vertexSet_mono hx⟩
    simp [maxComponentCard_def, hem]

/-- On a finite-vertex multigraph, `G.maxComponentCard = 0` if and only if `V(G) = ∅`. -/
theorem maxComponentCard_eq_zero_iff {G : Graph α β} [Finite V(G)] :
    G.maxComponentCard = 0 ↔ V(G) = ∅ := by
  refine ⟨fun h0 ↦ Set.not_nonempty_iff_eq_empty.mp fun ⟨v, hv⟩ ↦ ?_, fun hem ↦ ?_⟩
  · have hfin : V((G.connectedComponentOf v hv).val).Finite :=
      (Set.toFinite V(G)).subset (G.connectedComponentOf v hv).property.le.vertexSet_mono
    have hpos : 0 < V((G.connectedComponentOf v hv).val).ncard :=
      (Set.ncard_pos hfin).mpr ⟨v, G.mem_vertexSet_connectedComponentOf_self hv⟩
    exact absurd (G.ncard_connectedComponentOf_le_maxComponentCard hv) (by omega)
  · have hle := G.maxComponentCard_le_ncard_vertexSet
    rw [hem, Set.ncard_empty] at hle; omega

/-- **Deterministic giant-versus-component-tail bound**: for every finite-vertex multigraph `G` and
threshold `k : ℕ`, `G.maxComponentCard` is at most `k` plus the number of vertices whose connected
component has strictly more than `k` vertices. -/
theorem maxComponentCard_le_add_ncard_lt {G : Graph α β} [Finite V(G)] (k : ℕ) :
    G.maxComponentCard ≤
      k + {v : V(G) | (k : ℕ∞) < V((G.connectedComponentOf v.val v.property).val).encard}.ncard :=
          by
  rcases le_or_gt G.maxComponentCard k with hle | hgt; · omega
  have hne : V(G).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, ← G.maxComponentCard_eq_zero_iff] at h; omega
  obtain ⟨C, hC⟩ := G.exists_connectedComponent_ncard_eq_maxComponentCard hne
  have hCfin : V(C.val).Finite := (Set.toFinite V(G)).subset C.property.le.vertexSet_mono
  have hCgt : (k : ℕ∞) < V(C.val).encard := by
    rw [← hCfin.cast_ncard_eq, hC]; exact Nat.cast_lt.mpr hgt
  let ι : V(C.val) → V(G) := fun u ↦ ⟨u.val, C.property.le.vertexSet_mono u.property⟩
  have hι_inj : Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsub : Set.range ι ⊆
      {v : V(G) | (k : ℕ∞) < V((G.connectedComponentOf v.val v.property).val).encard} := by
    rintro _ ⟨u, rfl⟩
    change (k : ℕ∞) < V((G.connectedComponentOf u.val
        (C.property.le.vertexSet_mono u.property)).val).encard
    rwa [← C.eq_connectedComponentOf u.property]
  have hcard : G.maxComponentCard ≤
      {v : V(G) | (k : ℕ∞) < V((G.connectedComponentOf v.val v.property).val).encard}.ncard := by
    have : Finite V(C.val) := hCfin.to_subtype
    calc G.maxComponentCard = V(C.val).ncard := hC.symm
      _ = Nat.card V(C.val) := Nat.card_coe_set_eq V(C.val)
      _ = (Set.range ι).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hι_inj, Set.ncard_univ]
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Closed-ball reformulation of `Graph.maxComponentCard_le_add_ncard_lt`: the tail count depends
only on radius-`k` balls `G.closedBallSet v.1 k`. -/
theorem maxComponentCard_le_add_ncard_closedBallSet_lt {G : Graph α β} [Finite V(G)] (k : ℕ) :
    G.maxComponentCard ≤
      k + {v : V(G) | (k : ℕ∞) < (G.closedBallSet v.val k).encard}.ncard := by
  have hset : {v : V(G) | (k : ℕ∞) < V((G.connectedComponentOf v.val v.property).val).encard} =
      {v : V(G) | (k : ℕ∞) < (G.closedBallSet v.val k).encard} := by
    ext v; exact lt_encard_connectedComponentOf_iff v.property k
  rw [← hset]
  exact G.maxComponentCard_le_add_ncard_lt k

end MaxComponent

/-! ### Bounded Continuous Component-Size Observables on `RootedMultigraphClass` -/

namespace RootedMultigraphClass

/-- Every strict finite component-size tail `{x | (k : ℕ∞) < componentENCard x}` is clopen. -/
theorem isClopen_lt_componentENCard (k : ℕ) :
    IsClopen {x : RootedMultigraphClass | (k : ℕ∞) < componentENCard x} := by
  have hset : {x : RootedMultigraphClass | (k : ℕ∞) < componentENCard x} =
      {x : RootedMultigraphClass | (k : ℕ∞) < componentENCard (ball k x)} := by
    ext x; exact lt_componentENCard_iff_ball x k
  rw [hset]
  exact isClopen_ball_pred k fun z ↦ (k : ℕ∞) < componentENCard z

/-- Bounded continuous indicator of the clopen component-size tail `{x | k < componentENCard x}`. -/
noncomputable def gtComponentCardBCF (k : ℕ) : RootedMultigraphClass →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    ({x : RootedMultigraphClass | (k : ℕ∞) < componentENCard x}.indicator 1)
    (continuous_indicator_one_of_isClopen (isClopen_lt_componentENCard k)) 1
    fun x ↦ by
      classical
      by_cases hx : (k : ℕ∞) < componentENCard x
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; norm_num
      · rw [Set.indicator_of_notMem hx]; norm_num

/-- Function-level unfolding identity for `gtComponentCardBCF`. -/
theorem gtComponentCardBCF_def (k : ℕ) :
    (gtComponentCardBCF k : RootedMultigraphClass → ℝ) =
      {x : RootedMultigraphClass | (k : ℕ∞) < componentENCard x}.indicator 1 := (rfl)

@[simp] theorem gtComponentCardBCF_apply (k : ℕ) (x : RootedMultigraphClass) :
    gtComponentCardBCF k x =
      ({y : RootedMultigraphClass | (k : ℕ∞) < componentENCard y}.indicator
        (1 : RootedMultigraphClass → ℝ) x) := (rfl)

/-- `gtComponentCardBCF k x = 1` when `(k : ℕ∞) < componentENCard x`. -/
theorem gtComponentCardBCF_eq_one {k : ℕ} {x : RootedMultigraphClass}
    (h : (k : ℕ∞) < componentENCard x) : gtComponentCardBCF k x = 1 := by
  rw [gtComponentCardBCF_apply, Set.indicator_of_mem h, Pi.one_apply]

/-- `gtComponentCardBCF k x = 0` when `¬ (k : ℕ∞) < componentENCard x`. -/
theorem gtComponentCardBCF_eq_zero {k : ℕ} {x : RootedMultigraphClass}
    (h : ¬ (k : ℕ∞) < componentENCard x) : gtComponentCardBCF k x = 0 := by
  rw [gtComponentCardBCF_apply, Set.indicator_of_notMem h]

/-- Norm bound `‖gtComponentCardBCF k‖ ≤ 1`. -/
theorem norm_gtComponentCardBCF_le (k : ℕ) : ‖gtComponentCardBCF k‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

/-- Integrating `gtComponentCardBCF k` against any Borel measure `μ` yields the real measure of
`{x | (k : ℕ∞) < componentENCard x}`. -/
theorem integral_gtComponentCardBCF (μ : Measure RootedMultigraphClass) (k : ℕ) :
    ∫ x, gtComponentCardBCF k x ∂μ = μ.real {x | (k : ℕ∞) < componentENCard x} := by
  rw [← integral_indicator_one (isClopen_lt_componentENCard k).2.measurableSet]; rfl

/-- Bounded continuous reciprocal component-size observable `x ↦ |C(o)|⁻¹` on
`RootedMultigraphClass`. -/
noncomputable def invComponentCardBCF : RootedMultigraphClass →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup invComponentCard continuous_invComponentCard 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (invComponentCard_nonneg x)]
      exact invComponentCard_le_one x

/-- Function-level unfolding identity for `invComponentCardBCF`. -/
theorem invComponentCardBCF_def :
    (invComponentCardBCF : RootedMultigraphClass → ℝ) = invComponentCard := (rfl)

@[simp] theorem invComponentCardBCF_apply (x : RootedMultigraphClass) :
    invComponentCardBCF x = invComponentCard x := (rfl)

/-- Norm bound `‖invComponentCardBCF‖ ≤ 1`. -/
theorem norm_invComponentCardBCF_le : ‖invComponentCardBCF‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

/-- Monotone intersection convergence of finite-threshold component tails to the infinite-component
survival probability `μ.real {x | componentENCard x = ⊤}`. -/
theorem tendsto_measureReal_lt_componentENCard (μ : ProbabilityMeasure RootedMultigraphClass) :
    Tendsto (fun k : ℕ ↦ (μ : Measure RootedMultigraphClass).real
      {x | (k : ℕ∞) < componentENCard x}) atTop
      (nhds ((μ : Measure RootedMultigraphClass).real {x | componentENCard x = ⊤})) := by
  let ν : Measure RootedMultigraphClass := μ
  let A : ℕ → Set RootedMultigraphClass := fun k ↦ {x | (k : ℕ∞) < componentENCard x}
  have hanti : Antitone A := fun k₁ k₂ hk x hx ↦ by
    change (k₁ : ℕ∞) < componentENCard x
    exact lt_of_le_of_lt (Nat.cast_le.mpr hk) hx
  have hiInter : (⋂ k : ℕ, A k) = {x | componentENCard x = ⊤} := by
    ext x; simp only [A, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h k ↦ h ▸ ENat.natCast_lt_top k⟩
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    exact lt_irrefl (m : ℕ∞) (hm ▸ h m)
  have hm := tendsto_measure_iInter_atTop (μ := ν)
    (fun k ↦ (isClopen_lt_componentENCard k).2.measurableSet.nullMeasurableSet)
    hanti ⟨0, measure_ne_top ν _⟩
  rw [hiInter] at hm
  exact ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hm).congr fun _ ↦ rfl

end RootedMultigraphClass

/-! ### Deterministic Component-Count Identity and Normalized Giant-Proportion Bound -/

section ComponentIdentities

variable {α : Type u} {β : Type v}

/-- **Component-count reciprocal-size identity**: on every finite-vertex multigraph `G`, the number
of connected components equals the sum over `v ∈ V(G)` of `|C_G(v)|⁻¹`. -/
theorem componentCount_eq_sum_invComponentCard {G : Graph α β} [Finite V(G)]
    (hloc : G.IsLocallyFinite) :
    (G.componentCount : ℝ) =
      ∑' v : V(G), RootedMultigraphClass.invComponentCard
          (rootedComponentClass G hloc v.val v.property) :=
  by
    classical
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to
      (g := fun v : V(G) ↦ G.connectedComponentOf v.val v.property) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ C : G.ConnectedComponent,
        ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.connectedComponentOf v.val v.property = C),
          RootedMultigraphClass.invComponentCard
              (rootedComponentClass G hloc v.val v.property) = 1 := by
      intro C
      have hCfin : V(C.val).Finite := (Set.toFinite V(G)).subset C.property.le.vertexSet_mono
      have hCpos : 0 < V(C.val).ncard := (Set.ncard_pos hCfin).mpr C.property.nonempty
      have hval : ∀ v ∈ Finset.univ.filter
          (fun v : V(G) ↦ G.connectedComponentOf v.val v.property = C),
          RootedMultigraphClass.invComponentCard (rootedComponentClass G hloc v.val v.property) =
            (V(C.val).ncard : ℝ)⁻¹ := by
        intro v hv
        have hvC : G.connectedComponentOf v.val v.property = C := (Finset.mem_filter.mp hv).2
        rw [RootedMultigraphClass.invComponentCard_def,
          RootedMultigraphClass.componentENCard_rootedComponentClass, hvC, ← hCfin.cast_ncard_eq,
          ite_eq_right_iff.mpr fun h ↦ absurd h (ENat.natCast_ne_top _), ENat.toNat_natCast]
      have himg : Subtype.val '' ((Finset.univ.filter
          (fun v : V(G) ↦ G.connectedComponentOf v.val v.property = C) : Finset V(G)) : Set V(G)) =
          V(C.val) := by
        ext x; simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨v, hvC, hvx⟩ ↦ hvx ▸ hvC ▸ G.mem_vertexSet_connectedComponentOf_self
            v.property,
          fun hx ↦ ⟨⟨x, C.property.le.vertexSet_mono hx⟩, (C.eq_connectedComponentOf hx).symm, rfl⟩⟩
      have hcard : (Finset.univ.filter
          (fun v : V(G) ↦ G.connectedComponentOf v.val v.property = C)).card = V(C.val).ncard := by
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hCpos.ne')]
    rw [Finset.sum_congr rfl (fun C _ ↦ hfib C), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← G.componentCount_def, nsmul_eq_mul, mul_one]

/-- Normalized component density equals `empiricalRootedAvg` of `invComponentCard`. -/
theorem componentCount_div_card_eq_empiricalRootedAvg {G : Graph α β} [Finite V(G)]
    (hloc : G.IsLocallyFinite) :
    (G.componentCount : ℝ) / (Nat.card V(G) : ℝ) =
      G.empiricalRootedAvg hloc RootedMultigraphClass.invComponentCard := by
  rw [componentCount_eq_sum_invComponentCard hloc, empiricalRootedAvg_def]

/-- Normalized giant-component proportion bound in terms of `gtComponentCardBCF k`. -/
theorem maxComponentCard_div_card_le_add_empiricalRootedAvg {G : Graph α β} [Finite V(G)]
    (hloc : G.IsLocallyFinite) (k : ℕ) :
    (G.maxComponentCard : ℝ) / (Nat.card V(G) : ℝ) ≤
      (k : ℝ) / (Nat.card V(G) : ℝ) +
        G.empiricalRootedAvg hloc (RootedMultigraphClass.gtComponentCardBCF k) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rcases eq_or_ne (Nat.card V(G)) 0 with h0 | hne
  · rw [empiricalRootedAvg_def, h0, Nat.cast_zero, div_zero, div_zero, div_zero, add_zero]
  · have hpos : (0 : ℝ) < Nat.card V(G) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [empiricalRootedAvg_def, tsum_fintype, ← add_div, div_le_div_iff_of_pos_right hpos]
    let S : Set V(G) :=
        {v : V(G) | (k : ℕ∞) < V((G.connectedComponentOf v.val v.property).val).encard}
    have hsum : (∑ v : V(G),
        RootedMultigraphClass.gtComponentCardBCF k (rootedComponentClass G hloc v.val v.property)) =
        (S.ncard : ℝ) := by
      have hterm : ∀ v : V(G),
          RootedMultigraphClass.gtComponentCardBCF k
              (rootedComponentClass G hloc v.val v.property) =
            if v ∈ S then (1 : ℝ) else 0 := fun v ↦ by
        by_cases hv : v ∈ S
        · have hv' : (k : ℕ∞) <
              RootedMultigraphClass.componentENCard
                  (rootedComponentClass G hloc v.val v.property) := by
            rwa [RootedMultigraphClass.componentENCard_rootedComponentClass]
          rw [RootedMultigraphClass.gtComponentCardBCF_eq_one hv',
            ite_eq_left_iff.mpr fun h ↦ absurd hv h]
        · have hv' : ¬ (k : ℕ∞) <
              RootedMultigraphClass.componentENCard
                  (rootedComponentClass G hloc v.val v.property) := by
            rwa [RootedMultigraphClass.componentENCard_rootedComponentClass]
          rw [RootedMultigraphClass.gtComponentCardBCF_eq_zero hv',
            ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      simp_rw [hterm, Finset.sum_boole]
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1; ext v; simp [S]
    rw [hsum]
    exact_mod_cast G.maxComponentCard_le_add_ncard_lt k

end ComponentIdentities

end Graph

/-! ### Component Density Convergence and Giant-Component Asymptotic Upper Bounds -/

namespace ProbabilityTheory

open Graph

section Applications

variable {Ω : ℕ → Type u₁} [∀ n, MeasurableSpace (Ω n)]
variable {α : ℕ → Type u₂} {β : ℕ → Type u₃}

/-- **Component density convergence in expectation**: under `TendstoLocallyWeakly`, the expected
number of connected components per vertex converges to `∫ invComponentCard ∂μ`. -/
theorem TendstoLocallyWeakly.tendsto_expected_componentCount_div {P : ∀ n, Measure (Ω n)}
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass}
    (hweak : TendstoLocallyWeakly P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite) :
    Tendsto (fun n ↦ ∫ ω, ((G n ω).componentCount : ℝ) / (Nat.card V(G n ω) : ℝ) ∂(P n))
      atTop (nhds (∫ x, RootedMultigraphClass.invComponentCard x
        ∂(μ : Measure RootedMultigraphClass))) := by
  have heq : (fun n ↦ ∫ ω, ((G n ω).componentCount : ℝ) / (Nat.card V(G n ω) : ℝ) ∂(P n)) =
      fun n ↦ ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω)
        RootedMultigraphClass.invComponentCardBCF ∂(P n) := by
    ext n; congr 1; ext ω
    have : Finite V(G n ω) := (hfin n ω).to_subtype
    exact (G n ω).componentCount_div_card_eq_empiricalRootedAvg (hloc n ω)
  rw [heq]
  exact (tendstoLocallyWeakly_iff P G hloc μ).mp hweak RootedMultigraphClass.invComponentCardBCF

/-- **Component density convergence in probability**: under `TendstoLocallyInProb`, the normalized
number of connected components `componentCount / |V(G n)|` converges in probability to
`∫ invComponentCard ∂μ`. -/
theorem TendstoLocallyInProb.tendsto_componentCount_div {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤
      |((G n ω).componentCount : ℝ) / (Nat.card V(G n ω) : ℝ) -
        ∫ x, RootedMultigraphClass.invComponentCard x
          ∂(μ : Measure RootedMultigraphClass)|}) atTop (nhds 0) := by
  have ht := (tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob
    RootedMultigraphClass.invComponentCardBCF ε hε
  refine ht.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  congr 1; ext ω
  have : Finite V(G n ω) := (hfin n ω).to_subtype
  simp only [Set.mem_ofPred_eq, (G n ω).componentCount_div_card_eq_empiricalRootedAvg (hloc n ω),
    RootedMultigraphClass.invComponentCardBCF_def, RootedMultigraphClass.invComponentCardBCF_apply]

/-- **Giant-component upper bound in probability**: if `(G n)` converges locally in probability to
`μ` and `|V(G n)| → ∞` in probability, then for every `ε > 0` the probability that
`maxComponentCard (G n) > |V(G n)| * (μ(|C| = ∞) + ε)` converges to `0`. -/
theorem TendstoLocallyInProb.tendsto_maxComponentCard_gt_zero {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty)
    (hcard : ∀ M : ℕ, Tendsto (fun n ↦ (P n).real {ω | Nat.card V(G n ω) < M}) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | (Nat.card V(G n ω) : ℝ) *
      ((μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} + ε) <
      ((G n ω).maxComponentCard : ℝ)}) atTop (nhds 0) := by
  let ζ := (μ : Measure RootedMultigraphClass).real
    {x | RootedMultigraphClass.componentENCard x = ⊤}
  have hev_k := (RootedMultigraphClass.tendsto_measureReal_lt_componentENCard μ).eventually
    (gt_mem_nhds (by linarith : ζ < ζ + ε / 3))
  obtain ⟨k, hk⟩ := hev_k.exists
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (3 * (k : ℝ) / ε)
  let M := max M₀ 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hkM : (k : ℝ) / (M : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hM_pos]
    have hM_ge : 3 * (k : ℝ) / ε < (M : ℝ) :=
      hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have hmul := mul_lt_mul_of_pos_right hM_ge (div_pos hε zero_lt_three)
    have hsimp : (3 * (k : ℝ) / ε) * (ε / 3) = k := by field_simp
    linarith
  have ht_bcf := (tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob
    (RootedMultigraphClass.gtComponentCardBCF k) (ε / 3) (by positivity)
  have hsub : ∀ n, {ω | (Nat.card V(G n ω) : ℝ) * (ζ + ε) < ((G n ω).maxComponentCard : ℝ)} ⊆
      {ω | Nat.card V(G n ω) < M} ∪
        {ω | ε / 3 ≤ |(G n ω).empiricalRootedAvg (hloc n ω)
          (RootedMultigraphClass.gtComponentCardBCF k) -
          ∫ x, RootedMultigraphClass.gtComponentCardBCF k x
            ∂(μ : Measure RootedMultigraphClass)|} := by
    intro n ω hω
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    classical
    have : Finite V(G n ω) := (hfin n ω).to_subtype
    let _ : Fintype V(G n ω) := Fintype.ofFinite V(G n ω)
    have : Nonempty V(G n ω) := (hne n ω).to_subtype
    have hpos : (0 : ℝ) < Nat.card V(G n ω) := by
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
    have hdiv_gt : ζ + ε < ((G n ω).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) := by
      rwa [lt_div_iff₀ hpos, mul_comm]
    have hdet := (G n ω).maxComponentCard_div_card_le_add_empiricalRootedAvg (hloc n ω) k
    have hkN : (k : ℝ) / (Nat.card V(G n ω) : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg k) hM_pos (Nat.cast_le.mpr hnot.1)
    have hint_eq := RootedMultigraphClass.integral_gtComponentCardBCF
      (μ : Measure RootedMultigraphClass) k
    have habs := (abs_lt.mp hnot.2).2
    linarith
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n) (measure_ne_top (P n) _)).trans
      (measureReal_union_le _ _)) ?_
  simpa using (hcard M).add ht_bcf

/-- Uniform vertex-count divergence version of
`TendstoLocallyInProb.tendsto_maxComponentCard_gt_zero`. -/
theorem TendstoLocallyInProb.tendsto_maxComponentCard_gt_zero_of_forall {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty)
    (hcard : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ω, M ≤ Nat.card V(G n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | (Nat.card V(G n ω) : ℝ) *
      ((μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} + ε) <
      ((G n ω).maxComponentCard : ℝ)}) atTop (nhds 0) :=
  hprob.tendsto_maxComponentCard_gt_zero hfin hne (fun M ↦
    tendsto_const_nhds.congr' ((hcard M).mono fun n hn ↦ by
      have hem : {ω : Ω n | Nat.card V(G n ω) < M} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω ↦ not_lt_of_ge (hn ω) hω
      dsimp only
      rw [hem, measureReal_empty])) hε

/-- Complementary `→ 1` formulation of `TendstoLocallyInProb.tendsto_maxComponentCard_gt_zero`
when the upper-bound event is measurable. -/
theorem TendstoLocallyInProb.tendsto_maxComponentCard_le_one {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hne : ∀ n ω, V(G n ω).Nonempty)
    (hcard : ∀ M : ℕ, Tendsto (fun n ↦ (P n).real {ω | Nat.card V(G n ω) < M}) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ n, MeasurableSet {ω | ((G n ω).maxComponentCard : ℝ) ≤
      (Nat.card V(G n ω) : ℝ) * ((μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} + ε)}) :
    Tendsto (fun n ↦ (P n).real {ω | ((G n ω).maxComponentCard : ℝ) ≤
      (Nat.card V(G n ω) : ℝ) * ((μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} + ε)}) atTop (nhds 1) := by
  have h0 := hprob.tendsto_maxComponentCard_gt_zero hfin hne hcard hε
  have hsub0 : Tendsto (fun n ↦ (1 : ℝ) - (P n).real {ω | (Nat.card V(G n ω) : ℝ) *
      ((μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} + ε) <
      ((G n ω).maxComponentCard : ℝ)}) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hsub0.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hc : {ω | (Nat.card V(G n ω) : ℝ) * ((μ : Measure RootedMultigraphClass).real
      {x | RootedMultigraphClass.componentENCard x = ⊤} + ε) <
      ((G n ω).maxComponentCard : ℝ)} =
      {ω | ((G n ω).maxComponentCard : ℝ) ≤ (Nat.card V(G n ω) : ℝ) *
        ((μ : Measure RootedMultigraphClass).real
          {x | RootedMultigraphClass.componentENCard x = ⊤} + ε)}ᶜ := by
    ext ω; simp [not_le]
  rw [hc, measureReal_compl (hmeas n), probReal_univ]
  ring

/-- **Expected giant-component `limsup` upper bound** under `TendstoLocallyWeakly`. -/
theorem TendstoLocallyWeakly.limsup_expected_maxComponentCard_div_le {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hweak : TendstoLocallyWeakly P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hcard : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ω, M ≤ Nat.card V(G n ω))
    (hint_max : ∀ n, Integrable
      (fun ω ↦ ((G n ω).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ)) (P n))
    (hint_gt : ∀ k n, Integrable
      (fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω)
        (RootedMultigraphClass.gtComponentCardBCF k)) (P n)) :
    limsup (fun n ↦ ∫ ω, ((G n ω).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ∂(P n))
      atTop ≤ (μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} := by
  let u : ℕ → ℝ :=
    fun n ↦ ∫ ω, ((G n ω).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ∂(P n)
  let ζ := (μ : Measure RootedMultigraphClass).real
    {x | RootedMultigraphClass.componentENCard x = ⊤}
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦
    integral_nonneg fun ω ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop hu_nonneg
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev_k := (RootedMultigraphClass.tendsto_measureReal_lt_componentENCard μ).eventually
    (gt_mem_nhds (by linarith : ζ < ζ + ε / 3))
  obtain ⟨k, hk⟩ := hev_k.exists
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (3 * (k : ℝ) / ε)
  let M := max M₀ 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hkM : (k : ℝ) / (M : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hM_pos]
    have hM_ge : 3 * (k : ℝ) / ε < (M : ℝ) :=
      hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have hmul := mul_lt_mul_of_pos_right hM_ge (div_pos hε zero_lt_three)
    have hsimp : (3 * (k : ℝ) / ε) * (ε / 3) = k := by field_simp
    linarith
  have ht_k := (tendstoLocallyWeakly_iff P G hloc μ).mp hweak
    (RootedMultigraphClass.gtComponentCardBCF k)
  rw [RootedMultigraphClass.integral_gtComponentCardBCF] at ht_k
  have hev_n := ht_k.eventually
    (gt_mem_nhds (by linarith :
      (μ : Measure RootedMultigraphClass).real
        {x | (k : ℕ∞) < RootedMultigraphClass.componentENCard x} <
        ζ + 2 * ε / 3 - (k : ℝ) / (M : ℝ)))
  have hev_le : ∀ᶠ n in atTop, u n ≤ ζ + 2 * ε / 3 := by
    filter_upwards [hcard M, hev_n] with n hn_card hn_int
    have hpt : ∀ ω, ((G n ω).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤
        (k : ℝ) / (M : ℝ) + (G n ω).empiricalRootedAvg (hloc n ω)
          (RootedMultigraphClass.gtComponentCardBCF k) := fun ω ↦ by
      have : Finite V(G n ω) := (hfin n ω).to_subtype
      have hkN : (k : ℝ) / (Nat.card V(G n ω) : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) hM_pos (Nat.cast_le.mpr (hn_card ω))
      linarith [(G n ω).maxComponentCard_div_card_le_add_empiricalRootedAvg (hloc n ω) k]
    have hint_rhs : Integrable (fun ω ↦ (k : ℝ) / (M : ℝ) +
        (G n ω).empiricalRootedAvg (hloc n ω)
          (RootedMultigraphClass.gtComponentCardBCF k)) (P n) :=
      Integrable.add (integrable_const _) (hint_gt k n)
    have hint_le := integral_mono (hint_max n) hint_rhs hpt
    have hadd_eq : ∫ ω, ((k : ℝ) / (M : ℝ) + (G n ω).empiricalRootedAvg (hloc n ω)
        (RootedMultigraphClass.gtComponentCardBCF k)) ∂(P n) =
        (k : ℝ) / (M : ℝ) + ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω)
          (RootedMultigraphClass.gtComponentCardBCF k) ∂(P n) := by
      rw [integral_add (integrable_const ((k : ℝ) / (M : ℝ))) (hint_gt k n),
        integral_const, probReal_univ, one_smul]
    rw [hadd_eq] at hint_le
    exact hint_le.trans (by linarith)
  exact (limsup_le_of_le hcobdd hev_le).trans_lt (by linarith)

end Applications

/-! ### Explicit Non-Vacuity Benchmark on Growing Disjoint Matchings -/

section NonVacuity

private def matchingGraph (n : ℕ) : Graph (Fin (n + 1) × Bool) (Fin (n + 1)) :=
  { vertexSet := Set.univ
    edgeSet := Set.univ
    IsLink := fun e u v ↦ u.1 = e ∧ v.1 = e ∧ u.2 ≠ v.2
    isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
    eq_or_eq_of_isLink_of_isLink := fun _ u₁ _ u₂ v₂ ⟨hu₁, _, _⟩ ⟨hu₂, hv₂, hne₂⟩ ↦ by
      rcases Bool.eq_or_eq_not u₁.2 u₂.2 with hb | hb
      · exact Or.inl (Prod.ext (hu₁.trans hu₂.symm) hb)
      · have hv₂b : v₂.2 = !u₂.2 := by
          generalize u₂.2 = b₁ at hne₂ ⊢
          generalize v₂.2 = b₂ at hne₂ ⊢
          cases b₁ <;> cases b₂ <;> simp_all
        exact Or.inr (Prod.ext (hu₁.trans hv₂.symm) (hb.trans hv₂b.symm))
    edge_mem_iff_exists_isLink := fun e ↦
      ⟨fun _ ↦ ⟨(e, false), (e, true), rfl, rfl, Bool.false_ne_true⟩, fun _ ↦ Set.mem_univ e⟩
    left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }

@[simp] private theorem matchingGraph_vertexSet (n : ℕ) :
    V(matchingGraph n) = Set.univ := (rfl)

@[simp] private theorem matchingGraph_edgeSet (n : ℕ) :
    E(matchingGraph n) = Set.univ := (rfl)

@[simp] private theorem matchingGraph_isLink (n : ℕ) (e : Fin (n + 1))
    (u v : Fin (n + 1) × Bool) :
    (matchingGraph n).IsLink e u v ↔ u.1 = e ∧ v.1 = e ∧ u.2 ≠ v.2 := Iff.rfl

private theorem matchingGraph_isLocallyFinite (n : ℕ) : (matchingGraph n).IsLocallyFinite :=
  have : Finite E(matchingGraph n) := by rw [matchingGraph_edgeSet]; exact Set.finite_univ
  Graph.IsLocallyFinite.of_finite_edgeSet (matchingGraph n)

private def singleEdgeGraph : Graph Bool Unit :=
  Graph.banana false true {()}

@[simp] private theorem singleEdgeGraph_vertexSet : V(singleEdgeGraph) = Set.univ := by
  ext b; cases b <;> simp [singleEdgeGraph]

@[simp] private theorem singleEdgeGraph_edgeSet : E(singleEdgeGraph) = {()} := by
  simp [singleEdgeGraph]

@[simp] private theorem singleEdgeGraph_isLink (e : Unit) (u v : Bool) :
    singleEdgeGraph.IsLink e u v ↔ u ≠ v := by
  cases e; cases u <;> cases v <;> simp [singleEdgeGraph]

private theorem singleEdgeGraph_isLocallyFinite : singleEdgeGraph.IsLocallyFinite :=
  have : Finite E(singleEdgeGraph) := by rw [singleEdgeGraph_edgeSet]; exact Set.finite_singleton ()
  Graph.IsLocallyFinite.of_finite_edgeSet singleEdgeGraph

private theorem singleEdgeGraph_connected : singleEdgeGraph.Connected := by
  rw [connected_iff_forall_reachable]
  have ho : false ∈ V(singleEdgeGraph) := by simp
  refine ⟨⟨false, ho⟩, fun x y hx hy ↦ ?_⟩
  have hlink : singleEdgeGraph.IsLink () false true := by simp
  cases x <;> cases y
  · exact Graph.Reachable.refl hx
  · exact hlink.reachable
  · exact hlink.symm.reachable
  · exact Graph.Reachable.refl hy

private theorem matchingGraph_walk_fst {n : ℕ} {x y : V(matchingGraph n)} :
    (matchingGraph n).toSimpleGraph.Walk x y → x.val.1 = y.val.1
  | .nil => rfl
  | .cons ⟨_, _, h⟩ q =>
    let ⟨h1, h2, _⟩ := (matchingGraph_isLink n _ _ _).mp h
    (h1.trans h2.symm).trans (matchingGraph_walk_fst q)

private theorem matchingGraph_reachable_iff (n : ℕ) (u v : Fin (n + 1) × Bool) :
    (matchingGraph n).Reachable u v ↔ u.1 = v.1 := by
  refine ⟨fun hr ↦ ?_, fun heq ↦ ?_⟩
  · have hu : u ∈ V(matchingGraph n) := by simp
    have hv : v ∈ V(matchingGraph n) := by simp
    obtain ⟨p⟩ := (toSimpleGraph_reachable_iff (G := matchingGraph n)
      (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).mpr hr
    exact matchingGraph_walk_fst p
  · by_cases hb : u.2 = v.2
    · have hu : u ∈ V(matchingGraph n) := by simp
      exact Prod.ext heq hb ▸ Graph.Reachable.refl hu
    · exact Graph.IsLink.reachable (e := u.1) ((matchingGraph_isLink n _ _ _).mpr
        ⟨rfl, heq.symm, hb⟩)

private theorem matchingGraph_rootedComponentClass_eq (n : ℕ) (v : V(matchingGraph n)) :
    rootedComponentClass (matchingGraph n) (matchingGraph_isLocallyFinite n) v.val v.property =
      rootedComponentClass singleEdgeGraph singleEdgeGraph_isLocallyFinite false (by simp) := by
  have ho₂ : false ∈ V(singleEdgeGraph) := by simp
  rw [rootedComponentClass_eq_iff, singleEdgeGraph_connected.connectedComponentOf_eq_self ho₂,
    isRootedMultigraphIso_def]
  let C := ((matchingGraph n).connectedComponentOf v.val v.property).val
  have hVC : ∀ u : Fin (n + 1) × Bool, u ∈ V(C) ↔ u.1 = v.val.1 := fun u ↦ by
    rw [mem_vertexSet_connectedComponentOf_iff v.property, matchingGraph_reachable_iff, eq_comm]
  have hvC : v.val ∈ V(C) := mem_vertexSet_connectedComponentOf_self v.property
  let φ : V(C) ≃ V(singleEdgeGraph) :=
    { toFun := fun u ↦ ⟨xor u.val.2 v.val.2, by rw [singleEdgeGraph_vertexSet]; trivial⟩
      invFun := fun b ↦ ⟨(v.val.1, xor b.val v.val.2), (hVC _).mpr rfl⟩
      left_inv := fun u ↦ Subtype.ext (Prod.ext ((hVC u.val).mp u.property).symm (by
        dsimp only
        generalize u.val.2 = bu
        generalize v.val.2 = bv
        cases bu <;> cases bv <;> rfl))
      right_inv := fun b ↦ Subtype.ext (by
        dsimp only
        generalize b.val = bb
        generalize v.val.2 = bv
        cases bb <;> cases bv <;> rfl) }
  refine ⟨hvC, ho₂, φ, Subtype.ext (Bool.xor_self v.val.2), fun x y ↦ ?_⟩
  have hC_ind := ((matchingGraph n).connectedComponentOf v.val
      v.property).property.isInducedSubgraph
  have hlinkC : C.linkEdgeSet x.val y.val =
      (if x.val.2 ≠ y.val.2 then {v.val.1} else ∅) := by
    ext e; simp only [mem_linkEdgeSet_iff]
    have hiff : C.IsLink e x.val y.val ↔ (matchingGraph n).IsLink e x.val y.val :=
      ⟨fun h ↦ hC_ind.isLink_mono h, fun h ↦ hC_ind.isLink_of_mem_mem h x.property y.property⟩
    rw [hiff, matchingGraph_isLink, (hVC x.val).mp x.property, (hVC y.val).mp y.property]
    by_cases hxy : x.val.2 ≠ y.val.2 <;> simp [hxy, eq_comm]
  have hlinkS : singleEdgeGraph.linkEdgeSet (φ x).val (φ y).val =
      (if x.val.2 ≠ y.val.2 then {()} else ∅) := by
    ext e
    have hphi : ∀ u : V(C), (φ u).val = xor u.val.2 v.val.2 := fun _ ↦ rfl
    rw [mem_linkEdgeSet_iff, singleEdgeGraph_isLink, hphi x, hphi y]
    cases e
    generalize x.val.2 = bx
    generalize y.val.2 = by_
    generalize v.val.2 = bv
    cases bx <;> cases by_ <;> cases bv <;> simp
  rw [edgeMultiplicity_def, edgeMultiplicity_def, hlinkC, hlinkS]
  by_cases hxy : x.val.2 ≠ y.val.2 <;> simp [hxy]

/-- **Explicit non-vacuity benchmark**: the sequence of `(n + 1)`-edge disjoint matching graphs on
`2 * (n + 1)` vertices satisfies `TendstoLocallyInProb`, `TendstoLocallyWeakly`, component density
convergence to `1 / 2`, and vanishing asymptotic giant-component proportion `0`. -/
theorem exists_matching_localConvergence :
    ∃ (G : ∀ n : ℕ, Unit → Graph (Fin (n + 1) × Bool) (Fin (n + 1)))
      (hloc : ∀ n ω, (G n ω).IsLocallyFinite)
      (μ : ProbabilityMeasure RootedMultigraphClass),
      (∀ n ω, V(G n ω).Finite ∧ V(G n ω).Nonempty) ∧
      TendstoLocallyInProb (fun _ ↦ Measure.dirac ()) G hloc μ ∧
      TendstoLocallyWeakly (fun _ ↦ Measure.dirac ()) G hloc μ ∧
      (∫ x, RootedMultigraphClass.invComponentCard x
        ∂(μ : Measure RootedMultigraphClass) = 1 / 2) ∧
      ((μ : Measure RootedMultigraphClass).real
        {x | RootedMultigraphClass.componentENCard x = ⊤} = 0) ∧
      Tendsto (fun n ↦ ((G n ()).componentCount : ℝ) / (Nat.card V(G n ()) : ℝ))
        atTop (nhds (1 / 2)) ∧
      Tendsto (fun n ↦ ((G n ()).maxComponentCard : ℝ) / (Nat.card V(G n ()) : ℝ))
        atTop (nhds 0) := by
  classical
  let G : ∀ n : ℕ, Unit → Graph (Fin (n + 1) × Bool) (Fin (n + 1)) :=
    fun n _ ↦ matchingGraph n
  let hloc : ∀ n ω, (G n ω).IsLocallyFinite := fun n _ ↦ matchingGraph_isLocallyFinite n
  have ho₂ : false ∈ V(singleEdgeGraph) := by simp
  let x₀ : RootedMultigraphClass :=
    rootedComponentClass singleEdgeGraph singleEdgeGraph_isLocallyFinite false ho₂
  let μ : ProbabilityMeasure RootedMultigraphClass := ⟨Measure.dirac x₀, inferInstance⟩
  have hfin : ∀ n ω, V(G n ω).Finite := fun n _ ↦ by
    dsimp only [G]; rw [matchingGraph_vertexSet]; exact Set.finite_univ
  have hne : ∀ n ω, V(G n ω).Nonempty := fun n _ ↦ by
    dsimp only [G]; rw [matchingGraph_vertexSet]; exact ⟨(0, false), Set.mem_univ _⟩
  have havg_eq : ∀ (n : ℕ) (f : RootedMultigraphClass → ℝ),
      (G n ()).empiricalRootedAvg (hloc n ()) f = f x₀ := fun n f ↦ by
    have : Finite V(G n ()) := (hfin n ()).to_subtype
    have hcongr : (fun v : V(G n ()) ↦
        f (rootedComponentClass (G n ()) (hloc n ()) v.val v.property)) = fun _ ↦ f x₀ := by
      ext v; exact congrArg f (matchingGraph_rootedComponentClass_eq n v)
    simpa only [empiricalRootedAvg_def, hcongr] using
      (G n ()).empiricalRootedAvg_const (hne n ()) (hloc n ()) (f x₀)
  have hprob : TendstoLocallyInProb (fun _ ↦ Measure.dirac ()) G hloc μ := by
    rw [tendstoLocallyInProb_iff]
    intro r _ z ε hε
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hval : (G n ()).ballRootedProp (hloc n ()) r z =
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z} := by
      rw [ballRootedProp_def, havg_eq, ← RootedMultigraphClass.integral_ballIndicatorBCF,
        show (μ : Measure RootedMultigraphClass) = Measure.dirac x₀ from rfl, integral_dirac]
    have hem : {ω : Unit | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|} =
        ∅ := by
      ext ⟨⟩; simp [hval, not_le_of_gt hε]
    dsimp only
    rw [hem, measureReal_empty]
  have hweak : TendstoLocallyWeakly (fun _ ↦ Measure.dirac ()) G hloc μ :=
    hprob.tendstoLocallyWeakly_of_countable hfin hne
  have hx₀_card : RootedMultigraphClass.componentENCard x₀ = 2 := by
    rw [RootedMultigraphClass.componentENCard_rootedComponentClass,
      singleEdgeGraph_connected.connectedComponentOf_eq_self ho₂, singleEdgeGraph_vertexSet,
      ← Set.Finite.cast_ncard_eq Set.finite_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool]
    rfl
  have hinv : ∫ x, RootedMultigraphClass.invComponentCard x
      ∂(μ : Measure RootedMultigraphClass) = 1 / 2 := by
    rw [show (μ : Measure RootedMultigraphClass) = Measure.dirac x₀ from rfl, integral_dirac,
      RootedMultigraphClass.invComponentCard_def, hx₀_card]
    norm_num
  have hsurv : (μ : Measure RootedMultigraphClass).real
      {x | RootedMultigraphClass.componentENCard x = ⊤} = 0 := by
    have hset : {x : RootedMultigraphClass | RootedMultigraphClass.componentENCard x = ⊤} =
        {x : RootedMultigraphClass | ⊤ ≤ RootedMultigraphClass.componentENCard x} := by
      ext x; simp
    rw [hset, show (μ : Measure RootedMultigraphClass) = Measure.dirac x₀ from rfl,
      measureReal_def,
      Measure.dirac_apply' _ (RootedMultigraphClass.isClosed_le_componentENCard ⊤).measurableSet]
    simp [Set.indicator, hx₀_card]
  have hcomp_lim : Tendsto (fun n ↦ ((G n ()).componentCount : ℝ) / (Nat.card V(G n ()) : ℝ))
      atTop (nhds (1 / 2)) := by
    have ht := hweak.tendsto_expected_componentCount_div hfin
    rw [hinv] at ht
    simpa only [integral_dirac] using ht
  have hmax_le : ∀ n : ℕ, ((G n ()).maxComponentCard : ℝ) ≤ 2 := fun n ↦ by
    have : Finite V(G n ()) := (hfin n ()).to_subtype
    obtain ⟨C, hC⟩ := (G n ()).exists_connectedComponent_ncard_eq_maxComponentCard (hne n ())
    obtain ⟨u, hu⟩ := C.property.nonempty
    have huV : u ∈ V(G n ()) := C.property.le.vertexSet_mono hu
    have hCu := C.eq_connectedComponentOf hu
    have hfinC : V(C.val).Finite := (Set.toFinite V(G n ())).subset C.property.le.vertexSet_mono
    have henc : V(C.val).encard = 2 := by
      have h1 := matchingGraph_rootedComponentClass_eq n ⟨u, huV⟩
      have h2 := congrArg RootedMultigraphClass.componentENCard h1
      rwa [RootedMultigraphClass.componentENCard_rootedComponentClass, ← hCu, hx₀_card] at h2
    rw [← hfinC.cast_ncard_eq, hC] at henc
    exact_mod_cast (show (G n ()).maxComponentCard = 2 from by exact_mod_cast henc).le
  have hgiant_lim : Tendsto (fun n ↦ ((G n ()).maxComponentCard : ℝ) / (Nat.card V(G n ()) : ℝ))
      atTop (nhds 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ (2 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ))
      (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) ?_
    · have hcard_n : Nat.card V(G n ()) = 2 * (n + 1) := by
        change Nat.card (Set.univ : Set (Fin (n + 1) × Bool)) = 2 * (n + 1)
        rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_prod, Nat.card_fin,
          Nat.card_eq_fintype_card, Fintype.card_bool]
        omega
      rw [hcard_n]
      exact div_le_div_of_nonneg_right (hmax_le n) (by positivity)
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine h0.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      push_cast; field_simp
  exact ⟨G, hloc, μ, fun n ω ↦ ⟨hfin n ω, hne n ω⟩, hprob, hweak, hinv, hsurv,
    hcomp_lim, hgiant_lim⟩

end NonVacuity

end ProbabilityTheory
