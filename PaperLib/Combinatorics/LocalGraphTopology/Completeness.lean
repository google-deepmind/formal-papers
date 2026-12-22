module

public import PaperLib.Combinatorics.LocalGraphTopology.LocalMetric
public import PaperLib.Combinatorics.LocalGraphTopology.PlanarTree

/-!
# Completeness, Separability, Ball-Tree Structure, and Compactness in Local Graph Topology

Completes the theory of the Benjamini–Schramm local ultrametric on `LocallyFiniteRootedClass` and
the ball tree `ballTree 𝒢`:
- **Projective limits**: every coherent sequence of finite rooted balls determines a unique
  `LocallyFiniteRootedClass` whose closed `r`-balls recover the sequence
  (`existsUnique_locallyFiniteRootedClass_of_coherent`).
- **Ultrametricity, completeness, and separability**: `LocallyFiniteRootedClass` satisfies the
  ultrametric inequality (`LocallyFiniteRootedClass.dist_triangle_max`), sequential convergence
  equals eventual agreement on every closed `r`-ball (`LocallyFiniteRootedClass.tendsto_atTop_iff`),
  and `LocallyFiniteRootedClass` is a complete separable metric space with countable dense subset
  of finite rooted graphs (`instCompleteSpaceLocallyFiniteRootedClass`,
  `dense_finite_locallyFiniteRootedClass`, `instSeparableSpaceLocallyFiniteRootedClass`).
- **Ball-tree structure and bounded-degree planarity**: distance from `ballTreeRoot` equals depth
  (`ballTree_dist_root`), uniform degree bounds imply finite levels, local finiteness, and locally
  finite planarity (`ballTree_level_finite_of_degree_le`, `ballTree_isLocallyFinite_of_degree_le`,
  `ballTree_isLocallyFinitePlanar_of_degree_le`), while unbounded degree can yield
  non-locally-finite ball trees (`exists_ballTree_not_isLocallyFinite`).
- **Closure characterization and compactness**: for locally finite families `𝒢`, level rays in
  `ballTree 𝒢` are in canonical bijection with `closure 𝒢` (`ballTreeRayClosureEquiv`,
  `mem_closure_locallyFiniteRootedClass_tfae`), and uniformly bounded-degree classes form a compact
  subset of `LocallyFiniteRootedClass` (`isCompact_locallyFiniteRootedClass_degree_le`).

## Main declarations

- `SimpleGraph.existsUnique_locallyFiniteRootedClass_of_coherent`
- `SimpleGraph.LocallyFiniteRootedClass.dist_triangle_max`,
  `SimpleGraph.LocallyFiniteRootedClass.tendsto_atTop_iff`,
  `SimpleGraph.instCompleteSpaceLocallyFiniteRootedClass`,
  `SimpleGraph.dense_finite_locallyFiniteRootedClass`,
  `SimpleGraph.instSeparableSpaceLocallyFiniteRootedClass`
- `SimpleGraph.ballTree_dist_root`, `SimpleGraph.ballTree_level_finite_of_degree_le`,
  `SimpleGraph.ballTree_isLocallyFinite_of_degree_le`,
  `SimpleGraph.ballTree_isLocallyFinitePlanar_of_degree_le`,
  `SimpleGraph.exists_ballTree_not_isLocallyFinite`
- `SimpleGraph.ballTreeRayClosureEquiv`, `SimpleGraph.ballTreeRayClosureEquiv_apply`,
  `SimpleGraph.ballTreeRayClosureEquiv_symm_apply`,
  `SimpleGraph.mem_closure_locallyFiniteRootedClass_tfae`
- `SimpleGraph.isCompact_locallyFiniteRootedClass_degree_le`

## References

* Florian Lehner, *A note on classes of subgraphs of locally finite graphs*, arXiv:2205.12824
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

private lemma isLocallyFinite_of_finite_rep {c : RootedCountableClass}
    (hfin : ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Finite) :
    c.IsLocallyFinite := by
  obtain ⟨x, rfl, hxfin⟩ := hfin
  have _ : Finite x.verts := hxfin.to_subtype
  exact (RootedCountableClass.isLocallyFinite_mk x).mpr (IsLocallyFinite.of_finite x.graph)

private lemma exists_exp_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, Real.exp (-(r : ℝ)) < ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
  refine ⟨r, ?_⟩
  rw [Real.exp_neg]
  have hexp : ε⁻¹ < Real.exp (r : ℝ) := hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)])
  simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (r : ℝ)) (inv_pos.mpr hε)).mpr hexp

/-! ### Projective Limit of a Coherent Sequence of Rooted Balls -/

section ProjectiveLimit

/-- Every coherent sequence `c : ℕ → RootedCountableClass` of finite rooted classes satisfying
`(c r).ballClass r = c r` and `(c (r + 1)).ballClass r = c r` is realized by a unique locally
finite rooted class `x : LocallyFiniteRootedClass` with `x.1.ballClass r = c r` for all `r`. -/
theorem existsUnique_locallyFiniteRootedClass_of_coherent (c : ℕ → RootedCountableClass)
    (hfin : ∀ r : ℕ, ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c r ∧ x.verts.Finite)
    (hself : ∀ r : ℕ, (c r).ballClass r = c r)
    (hstep : ∀ r : ℕ, (c (r + 1)).ballClass r = c r) :
    ∃! x : LocallyFiniteRootedClass, ∀ r : ℕ, x.val.ballClass r = c r := by
  let 𝒢 : Set RootedCountableClass := Set.range c
  let p : ℕ → ballTreeVerts 𝒢 := fun r ↦ ⟨(c r, r), ⟨c r, ⟨r, rfl⟩, hself r⟩⟩
  have hp : IsBallTreeRay p :=
    isBallTreeRay_iff.mpr ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr (Or.inl ⟨rfl, hstep r⟩)⟩
  have h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite := by
    rintro g ⟨r, rfl⟩
    exact isLocallyFinite_of_finite_rep (hfin r)
  let x₀ : LocallyFiniteRootedClass := ⟨pathLimit p hp, pathLimit_isLocallyFinite h𝒢 p hp⟩
  refine ⟨x₀, fun r ↦ pathLimit_ballClass p hp r, fun y hy ↦ Subtype.ext ?_⟩
  refine eq_of_localDist_eq_zero_of_isLocallyFinite y.property x₀.property ?_
  rw [dist_eq_localDist, localDist_eq_zero_iff]
  intro r
  rw [hy r, pathLimit_ballClass p hp r]

end ProjectiveLimit

/-! ### Ultrametricity, Completeness, and Separability -/

section CompletenessAndSeparability

/-- The Benjamini–Schramm metric on `LocallyFiniteRootedClass` satisfies the ultrametric
inequality. -/
theorem LocallyFiniteRootedClass.dist_triangle_max (x y z : LocallyFiniteRootedClass) :
    Dist.dist x z ≤ max (Dist.dist x y) (Dist.dist y z) := by
  change localDist x.val z.val ≤ max (localDist x.val y.val) (localDist y.val z.val)
  exact localDist_ultrametric x.val y.val z.val

/-- A sequence in `LocallyFiniteRootedClass` converges to `y` if and only if for every radius
`r`, its closed `r`-balls eventually agree with those of `y`. -/
theorem LocallyFiniteRootedClass.tendsto_atTop_iff {x : ℕ → LocallyFiniteRootedClass}
    {y : LocallyFiniteRootedClass} :
    Filter.Tendsto x Filter.atTop (nhds y) ↔
      ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, (x n).val.ballClass r = y.val.ballClass r := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h r ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h (Real.exp (-(r : ℝ))) (Real.exp_pos _)
    refine ⟨N, fun n hn ↦ localDist_le_exp_neg_iff.mp ?_⟩
    exact (le_of_lt (hN n hn))
  · obtain ⟨r, hr⟩ := exists_exp_neg_lt hε
    obtain ⟨N, hN⟩ := h r
    refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ hr⟩
    exact localDist_le_exp_neg_iff.mpr (hN n hn)

/-- `LocallyFiniteRootedClass` is a complete metric space under the Benjamini–Schramm local
metric. -/
instance instCompleteSpaceLocallyFiniteRootedClass : CompleteSpace LocallyFiniteRootedClass := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hN_spec : ∀ r : ℕ, ∃ N : ℕ,
      ∀ m ≥ N, ∀ n ≥ N, Dist.dist (u m) (u n) < Real.exp (-(r : ℝ)) :=
    fun r ↦ Metric.cauchySeq_iff.mp hu (Real.exp (-(r : ℝ))) (Real.exp_pos _)
  classical
  let N : ℕ → ℕ := fun r ↦ (hN_spec r).choose
  have hagree : ∀ r m n, N r ≤ m → N r ≤ n → (u m).val.ballClass r = (u n).val.ballClass r :=
    fun r m n hm hn ↦
      localDist_le_exp_neg_iff.mp ((hN_spec r).choose_spec m hm n hn).le
  let c : ℕ → RootedCountableClass := fun r ↦ (u (N r)).val.ballClass r
  have hfin : ∀ r : ℕ,
      ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c r ∧ x.verts.Finite :=
    fun r ↦ RootedCountableClass.ballClass_finite_rep (u (N r)).property r
  have hself : ∀ r : ℕ, (c r).ballClass r = c r :=
    fun r ↦ RootedCountableClass.ballClass_ballClass (u (N r)).val le_rfl
  have hstep : ∀ r : ℕ, (c (r + 1)).ballClass r = c r := by
    intro r
    let m := max (N r) (N (r + 1))
    have h1 : c (r + 1) = (u m).val.ballClass (r + 1) :=
      hagree (r + 1) (N (r + 1)) m le_rfl (le_max_right _ _)
    have h2 : (u m).val.ballClass r = c r :=
      hagree r m (N r) (le_max_left _ _) le_rfl
    rw [h1, RootedCountableClass.ballClass_ballClass (u m).val (Nat.le_succ r), h2]
  obtain ⟨y, hy, -⟩ := existsUnique_locallyFiniteRootedClass_of_coherent c hfin hself hstep
  refine ⟨y, LocallyFiniteRootedClass.tendsto_atTop_iff.mpr fun r ↦ ?_⟩
  exact ⟨N r, fun n hn ↦ (hagree r n (N r) hn le_rfl).trans (hy r).symm⟩

/-- The finite rooted isomorphism classes form a dense subset of `LocallyFiniteRootedClass`. -/
theorem dense_finite_locallyFiniteRootedClass :
    Dense {x : LocallyFiniteRootedClass |
      ∃ y : RootedCountableGraph, RootedCountableClass.mk y = x.val ∧ y.verts.Finite} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨r, hr⟩ := exists_exp_neg_lt hε
  have hrep := RootedCountableClass.ballClass_finite_rep x.property r
  let z : LocallyFiniteRootedClass := ⟨x.val.ballClass r, isLocallyFinite_of_finite_rep hrep⟩
  refine ⟨z, ?_, hrep⟩
  change Dist.dist z x < ε
  refine lt_of_le_of_lt ?_ hr
  exact localDist_le_exp_neg_iff.mpr (RootedCountableClass.ballClass_ballClass x.val le_rfl)

/-- `LocallyFiniteRootedClass` is a separable metric space. -/
instance instSeparableSpaceLocallyFiniteRootedClass :
    TopologicalSpace.SeparableSpace LocallyFiniteRootedClass := by
  let S : Set LocallyFiniteRootedClass :=
    {x : LocallyFiniteRootedClass |
      ∃ y : RootedCountableGraph, RootedCountableClass.mk y = x.val ∧ y.verts.Finite}
  have hcount : S.Countable :=
    countable_finite_rootedCountableClass.preimage Subtype.val_injective
  exact ⟨⟨S, hcount, dense_finite_locallyFiniteRootedClass⟩⟩

end CompletenessAndSeparability

/-! ### Ball Tree Structure, Degree Bounds, and Unbounded Witness -/

section BallTreeStructure

private lemma ballTree_depth_le_add_walk_length {𝒢 : Set RootedCountableClass}
    {u v : ballTreeVerts 𝒢} (w : (ballTree 𝒢).Walk u v) :
    v.val.2 ≤ u.val.2 + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hstep : b.val.2 ≤ a.val.2 + 1 := by
      rcases ballTree_adj.mp hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [Walk.length_cons]
    omega

private lemma ballTree_exists_walk_root_length {𝒢 : Set RootedCountableClass} (hne : 𝒢.Nonempty) :
    ∀ (n : ℕ) (p : ballTreeVerts 𝒢), p.val.2 = n →
      ∃ w : (ballTree 𝒢).Walk (ballTreeRoot hne) p, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [eq_ballTreeRoot_of_depth_zero hne hp]
    exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro p hp
    have hparent : (ballTreeParent p).val.2 = n := by
      rw [ballTreeParent_val, hp]; omega
    obtain ⟨w, hw⟩ := ih (ballTreeParent p) hparent
    exact ⟨w.concat (ballTree_adj_parent (by omega)), by simp [hw]⟩

/-- The graph distance in `ballTree 𝒢` from `ballTreeRoot hne` to `(B, r)` equals the depth `r`. -/
theorem ballTree_dist_root {𝒢 : Set RootedCountableClass} (hne : 𝒢.Nonempty)
    (p : ballTreeVerts 𝒢) : (ballTree 𝒢).dist (ballTreeRoot hne) p = p.val.2 := by
  obtain ⟨w₀, hw₀⟩ := ballTree_exists_walk_root_length hne p.val.2 p rfl
  refine le_antisymm ((dist_le w₀).trans_eq hw₀) ?_
  obtain ⟨w, hw⟩ := (ballTree_connected 𝒢 hne).exists_walk_length_eq_dist (ballTreeRoot hne) p
  have hle := ballTree_depth_le_add_walk_length w
  rw [ballTreeRoot_val, hw] at hle
  simpa using hle

private lemma ballClass_card_le_of_degree_le {c : RootedCountableClass} {Δ : ℕ}
    (hΔ : ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧ ∀ v : x.verts, (x.graph.neighborSet v).encard ≤ (Δ : ℕ∞))
    (r : ℕ) :
    ∃ y : RootedCountableGraph,
      RootedCountableClass.mk y = c.ballClass r ∧ y.verts.Finite ∧ y.verts.ncard ≤ (Δ + 1) ^ r := by
  obtain ⟨x, rfl, hdeg⟩ := hΔ
  obtain ⟨hfin, hcard⟩ := ncard_closedBallSet_le_of_degree_le hdeg x.root r
  let e := (x.closedBallPointedIso r).toIso.toEquiv
  have _ : Finite (x.graph.closedBallSet x.root r) := hfin.to_subtype
  have _ : Finite (x.closedBall r).verts := Finite.of_equiv _ e.symm
  have hfin_y : (x.closedBall r).verts.Finite := Set.toFinite _
  have hncard_eq : (x.closedBall r).verts.ncard = (x.graph.closedBallSet x.root r).ncard := by
    rw [Set.ncard_def, Set.ncard_def, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq,
      ENat.card_congr e]
  exact ⟨x.closedBall r, (RootedCountableClass.ballClass_mk r x).symm, hfin_y,
    hncard_eq ▸ hcard⟩

/-- If every class in `𝒢` has a representative with degree bounded by `Δ`, then every depth level
`{p : ballTreeVerts 𝒢 | p.1.2 = r}` of `ballTree 𝒢` is finite. -/
theorem ballTree_level_finite_of_degree_le {𝒢 : Set RootedCountableClass} {Δ : ℕ}
    (hbdd : ∀ c ∈ 𝒢, ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧ ∀ v : x.verts, (x.graph.neighborSet v).encard ≤ (Δ : ℕ∞))
    (r : ℕ) : {p : ballTreeVerts 𝒢 | p.val.2 = r}.Finite := by
  let F : Set RootedCountableClass :=
    {B : RootedCountableClass |
      ∃ y : RootedCountableGraph,
        RootedCountableClass.mk y = B ∧ y.verts.Finite ∧ y.verts.ncard ≤ (Δ + 1) ^ r}
  have hF : F.Finite := finite_rootedCountableClass_card_le ((Δ + 1) ^ r)
  have _ : Finite F := hF.to_subtype
  refine Set.Finite.of_finite_image (f := fun p : ballTreeVerts 𝒢 ↦ p.val.1) ?_ ?_
  · refine hF.subset ?_
    rintro B ⟨p, hp, rfl⟩
    dsimp only
    obtain ⟨c, hc𝒢, hc⟩ := p.property
    have hpr : p.val.2 = r := hp
    rw [hpr] at hc
    rw [← hc]
    exact ballClass_card_le_of_degree_le (hbdd c hc𝒢) r
  · intro p hp q hq hpq
    have hpr : p.val.2 = r := hp
    have hqr : q.val.2 = r := hq
    exact Subtype.ext (Prod.ext hpq (hpr.trans hqr.symm))

/-- If every class in `𝒢` has a representative with degree bounded by `Δ`, then `ballTree 𝒢` is
locally finite. -/
theorem ballTree_isLocallyFinite_of_degree_le {𝒢 : Set RootedCountableClass} {Δ : ℕ}
    (hbdd : ∀ c ∈ 𝒢, ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧ ∀ v : x.verts, (x.graph.neighborSet v).encard ≤ (Δ : ℕ∞)) :
    (ballTree 𝒢).IsLocallyFinite := by
  intro p
  refine ((ballTree_level_finite_of_degree_le hbdd (p.val.2 + 1)).union
    (ballTree_level_finite_of_degree_le hbdd (p.val.2 - 1))).subset ?_
  intro q hq
  rcases ballTree_adj.mp hq with ⟨h, _⟩ | ⟨h, _⟩
  · left; exact h.symm
  · right; change q.val.2 = p.val.2 - 1; omega

/-- If `𝒢` is nonempty and every class in `𝒢` has a representative with degree bounded by `Δ`, then
`ballTree 𝒢` admits a locally finite planar drawing in `ℂ`. -/
theorem ballTree_isLocallyFinitePlanar_of_degree_le {𝒢 : Set RootedCountableClass}
    (hne : 𝒢.Nonempty) {Δ : ℕ}
    (hbdd : ∀ c ∈ 𝒢, ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧ ∀ v : x.verts, (x.graph.neighborSet v).encard ≤ (Δ : ℕ∞)) :
    (ballTree 𝒢).IsLocallyFinitePlanar :=
  (ballTree_isTree 𝒢 hne).isLocallyFinitePlanar (ballTree_isLocallyFinite_of_degree_le hbdd)

private def starGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj a b := (a = none ∧ b.isSome) ∨ (b = none ∧ a.isSome)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private lemma starGraph_connected (n : ℕ) : (starGraph n).Connected := by
  have hnone : ∀ x : Option (Fin n), (starGraph n).Reachable none x := by
    rintro (_ | i)
    · exact Reachable.refl none
    · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  exact { preconnected := fun a b ↦ (hnone a).symm.trans (hnone b), nonempty := ⟨none⟩ }

private lemma starGraph_closedBallSet_one (n : ℕ) :
    (starGraph n).closedBallSet none 1 = Set.univ := by
  ext x
  simp only [mem_closedBallSet, Set.mem_univ, iff_true]
  rcases x with _ | i
  · simp
  · exact (edist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)).le

private lemma natCard_starGraph_closedBallSet_one (n : ℕ) :
    Nat.card ((starGraph n).closedBallSet none 1) = n + 1 := by
  rw [starGraph_closedBallSet_one n, Nat.card_congr (Equiv.Set.univ _),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- Without a uniform degree bound, a family of finite (hence locally finite) rooted classes can
produce a ball tree `ballTree 𝒢` that is not locally finite. -/
theorem exists_ballTree_not_isLocallyFinite :
    ∃ 𝒢 : Set RootedCountableClass,
      𝒢.Nonempty ∧ (∀ c ∈ 𝒢, c.IsLocallyFinite) ∧ ¬ (ballTree 𝒢).IsLocallyFinite := by
  let starClass : ℕ → RootedCountableClass := fun n ↦
    RootedCountableClass.mk (RootedCountableGraph.ofCountable (starGraph n)
      (starGraph_connected n) none)
  let 𝒢 : Set RootedCountableClass := Set.range starClass
  have hne : 𝒢.Nonempty := ⟨starClass 0, 0, rfl⟩
  have hlf : ∀ c ∈ 𝒢, c.IsLocallyFinite := by
    rintro c ⟨n, rfl⟩
    let x := RootedCountableGraph.ofCountable (starGraph n) (starGraph_connected n) none
    have hx : x.IsLocallyFinite :=
      (RootedCountableGraph.ofCountablePointedIso (starGraph n)
        (starGraph_connected n) none).toIso.isLocallyFinite_iff.mp
          (IsLocallyFinite.of_finite (starGraph n))
    exact (RootedCountableClass.isLocallyFinite_mk x).mpr hx
  refine ⟨𝒢, hne, hlf, fun htree ↦ ?_⟩
  let q : ℕ → ballTreeVerts 𝒢 := fun n ↦
    ⟨((starClass n).ballClass 1, 1), ⟨starClass n, ⟨n, rfl⟩, rfl⟩⟩
  have hq_inj : Function.Injective q := by
    intro m n hmn
    have hball : (starClass m).ballClass 1 = (starClass n).ballClass 1 :=
      congrArg (fun p : ballTreeVerts 𝒢 ↦ p.val.1) hmn
    let xm := RootedCountableGraph.ofCountable (starGraph m) (starGraph_connected m) none
    let xn := RootedCountableGraph.ofCountable (starGraph n) (starGraph_connected n) none
    rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
      RootedCountableClass.mk_eq_iff] at hball
    obtain ⟨e⟩ := hball
    let em := RootedCountableGraph.ofCountablePointedIso (starGraph m)
      (starGraph_connected m) none
    let en := RootedCountableGraph.ofCountablePointedIso (starGraph n)
      (starGraph_connected n) none
    let φ := ((em.restrictClosedBall 1).trans ((xm.closedBallPointedIso 1).symm.trans e)).trans
      ((xn.closedBallPointedIso 1).trans (en.symm.restrictClosedBall 1))
    have hcard := Nat.card_congr φ.toIso.toEquiv
    rw [natCard_starGraph_closedBallSet_one m, natCard_starGraph_closedBallSet_one n] at hcard
    omega
  have hsub : Set.range q ⊆ (ballTree 𝒢).neighborSet (ballTreeRoot hne) := by
    rintro _ ⟨n, rfl⟩
    refine ballTree_adj.mpr (Or.inl ⟨rfl, ?_⟩)
    exact RootedCountableClass.ballClass_zero ((starClass n).ballClass 1)
  exact (Set.infinite_range_of_injective hq_inj) ((htree (ballTreeRoot hne)).subset hsub)

end BallTreeStructure

/-! ### Closure Characterization via Ball-Tree Rays -/

section ClosureCharacterization

/-- Canonical bijection between level rays in `ballTree 𝒢` and `closure 𝒢` in
`LocallyFiniteRootedClass` whenever every class in `𝒢` is locally finite. -/
@[expose] noncomputable def ballTreeRayClosureEquiv {𝒢 : Set RootedCountableClass}
    (h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite) :
    {p : ℕ → ballTreeVerts 𝒢 // IsBallTreeRay p} ≃
      {x : LocallyFiniteRootedClass // x.val ∈ closure 𝒢} where
  toFun p :=
    ⟨⟨pathLimit p.val p.property, pathLimit_isLocallyFinite h𝒢 p.val p.property⟩,
        pathLimit_mem_closure p.val p.property⟩
  invFun x :=
    ⟨fun r ↦ ⟨(x.val.val.ballClass r, r),
        mem_ballTreeVerts.mpr (mem_closure_iff_forall_ballClass.mp x.property r)⟩,
      ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr
        (Or.inl ⟨rfl, RootedCountableClass.ballClass_ballClass x.val.val (Nat.le_succ r)⟩)⟩⟩
  left_inv p := by
    ext r
    · exact pathLimit_ballClass p.val p.property r
    · exact (p.property.1 r).symm
  right_inv x := by
    refine Subtype.ext (Subtype.ext (eq_of_localDist_eq_zero_of_isLocallyFinite
      (pathLimit_isLocallyFinite h𝒢 _ _) x.val.property ?_))
    rw [dist_eq_localDist, localDist_eq_zero_iff]
    intro r
    exact pathLimit_ballClass _ _ r

@[simp]
theorem ballTreeRayClosureEquiv_apply {𝒢 : Set RootedCountableClass}
    (h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite) (p : {p : ℕ → ballTreeVerts 𝒢 // IsBallTreeRay p}) :
    ballTreeRayClosureEquiv h𝒢 p =
      ⟨⟨pathLimit p.val p.property, pathLimit_isLocallyFinite h𝒢 p.val p.property⟩,
        pathLimit_mem_closure p.val p.property⟩ := rfl

@[simp]
theorem ballTreeRayClosureEquiv_symm_apply {𝒢 : Set RootedCountableClass}
    (h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite)
    (x : {x : LocallyFiniteRootedClass // x.val ∈ closure 𝒢}) :
    (ballTreeRayClosureEquiv h𝒢).symm x =
      ⟨fun r ↦ ⟨(x.val.val.ballClass r, r),
          mem_ballTreeVerts.mpr (mem_closure_iff_forall_ballClass.mp x.property r)⟩,
        ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr
          (Or.inl ⟨rfl, RootedCountableClass.ballClass_ballClass x.val.val
              (Nat.le_succ r)⟩)⟩⟩ := rfl

/-- Three-way characterization of membership in `closure 𝒢` for locally finite classes:
topological closure, membership of every closed `r`-ball in `ballTreeVerts 𝒢`, and unique
realization as `pathLimit` of a level ray in `ballTree 𝒢`. -/
theorem mem_closure_locallyFiniteRootedClass_tfae {𝒢 : Set RootedCountableClass}
    (h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite) (x : LocallyFiniteRootedClass) :
    List.TFAE [
      x.val ∈ closure 𝒢,
      ∀ r : ℕ, (x.val.ballClass r, r) ∈ ballTreeVerts 𝒢,
      ∃! p : {p : ℕ → ballTreeVerts 𝒢 // IsBallTreeRay p}, x.val = pathLimit p.val p.property] := by
  tfae_have 1 → 2 := fun hx r ↦ mem_ballTreeVerts.mpr (mem_closure_iff_forall_ballClass.mp hx r)
  tfae_have 2 → 3 := fun hball ↦ by
    let p₀ : ℕ → ballTreeVerts 𝒢 := fun r ↦ ⟨(x.val.ballClass r, r), hball r⟩
    have hp₀ : IsBallTreeRay p₀ :=
      ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr
        (Or.inl ⟨rfl, RootedCountableClass.ballClass_ballClass x.val (Nat.le_succ r)⟩)⟩
    refine ⟨⟨p₀, hp₀⟩, ?_, fun q hq ↦ ?_⟩
    · refine eq_of_localDist_eq_zero_of_isLocallyFinite x.property
        (pathLimit_isLocallyFinite h𝒢 p₀ hp₀) ?_
      rw [dist_eq_localDist, localDist_eq_zero_iff]
      intro r
      exact (pathLimit_ballClass p₀ hp₀ r).symm
    · dsimp only at hq
      ext r
      · rw [← pathLimit_ballClass q.val q.property r, ← hq]
      · exact q.property.1 r
  tfae_have 3 → 1 := by
    rintro ⟨p, hp, -⟩
    exact hp ▸ pathLimit_mem_closure p.val p.property
  tfae_finish

end ClosureCharacterization

/-! ### Compactness of Uniformly Bounded-Degree Classes -/

section Compactness

/-- For every `Δ : ℕ`, the set of locally finite rooted isomorphism classes admitting a
representative with maximum degree at most `Δ` is compact in `LocallyFiniteRootedClass`. -/
theorem isCompact_locallyFiniteRootedClass_degree_le (Δ : ℕ) :
    IsCompact {x : LocallyFiniteRootedClass |
      ∃ y : RootedCountableGraph,
        RootedCountableClass.mk y = x.val ∧
          ∀ v : y.verts, (y.graph.neighborSet v).encard ≤ (Δ : ℕ∞)} := by
  let S : Set LocallyFiniteRootedClass :=
    {x : LocallyFiniteRootedClass |
      ∃ y : RootedCountableGraph,
        RootedCountableClass.mk y = x.val ∧
          ∀ v : y.verts, (y.graph.neighborSet v).encard ≤ (Δ : ℕ∞)}
  have hclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨y, hy_mk⟩ := RootedCountableClass.exists_rep x.val
    refine ⟨y, hy_mk, fun v ↦ ?_⟩
    let r := y.graph.dist y.root v + 1
    obtain ⟨z, hzS, hzx⟩ := Metric.mem_closure_iff.mp hx (Real.exp (-(r : ℝ))) (Real.exp_pos _)
    have hball_eq : z.val.ballClass r = x.val.ballClass r :=
      (localDist_le_exp_neg_iff.mp hzx.le).symm
    obtain ⟨y', hy'_mk, hy'_deg⟩ := hzS
    rw [← hy_mk, ← hy'_mk, RootedCountableClass.ballClass_mk,
      RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff] at hball_eq
    obtain ⟨e₀⟩ := hball_eq
    let e := ((y.closedBallPointedIso r).symm.trans e₀.symm).trans
      (y'.closedBallPointedIso r)
    have hv_mem : v ∈ y.graph.closedBallSet y.root r := by
      rw [mem_closedBallSet, ← (y.connected y.root v).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (Nat.le_succ _)
    let v_ball : y.graph.closedBallSet y.root r := ⟨v, hv_mem⟩
    let w_ball : y'.graph.closedBallSet y'.root r := e v_ball
    have hneighbor_sub : ∀ u ∈ y.graph.neighborSet v, u ∈ y.graph.closedBallSet y.root r := by
      intro u hu
      rw [mem_closedBallSet]
      have hrv : y.graph.edist y.root v = (y.graph.dist y.root v : ℕ∞) :=
        (y.connected y.root v).coe_dist_eq_edist.symm
      calc y.graph.edist y.root u
          ≤ y.graph.edist y.root v + y.graph.edist v u := y.graph.edist_triangle
        _ ≤ (y.graph.dist y.root v : ℕ∞) + 1 :=
            add_le_add hrv.le (edist_eq_one_iff_adj.mpr hu).le
        _ = (r : ℕ∞) := by push_cast [r]; rfl
    let ι : y.graph.neighborSet v → y'.graph.neighborSet w_ball.val := fun u ↦
      ⟨(e ⟨u.val, hneighbor_sub u.val u.property⟩).val, by
        have hadj_ball :
            (y.graph.closedBallGraph y.root r).Adj v_ball ⟨u.val, hneighbor_sub u.val u.property⟩ :=
          closedBallGraph_adj.mpr u.property
        have hadj_ball' : (y'.graph.closedBallGraph y'.root r).Adj w_ball
            (e ⟨u.val, hneighbor_sub u.val u.property⟩) :=
          e.map_adj_iff.mpr hadj_ball
        exact closedBallGraph_adj.mp hadj_ball'⟩
    have hι_inj : Function.Injective ι := by
      intro u₁ u₂ hu
      have hval : (e ⟨u₁.val, hneighbor_sub u₁.val u₁.property⟩).val =
          (e ⟨u₂.val, hneighbor_sub u₂.val u₂.property⟩).val :=
        congrArg (fun z : y'.graph.neighborSet w_ball.val ↦ z.val) hu
      have h1 : e ⟨u₁.val, hneighbor_sub u₁.val u₁.property⟩ =
          e ⟨u₂.val, hneighbor_sub u₂.val u₂.property⟩ :=
        Subtype.ext hval
      have h2 : (⟨u₁.val, hneighbor_sub u₁.val u₁.property⟩ : y.graph.closedBallSet y.root r) =
          ⟨u₂.val, hneighbor_sub u₂.val u₂.property⟩ := e.toIso.injective h1
      exact Subtype.ext (congrArg (fun z : y.graph.closedBallSet y.root r ↦ z.val) h2)
    calc (y.graph.neighborSet v).encard
        = ENat.card (y.graph.neighborSet v) := (ENat.card_coe_set_eq _).symm
      _ ≤ ENat.card (y'.graph.neighborSet w_ball.val) := ENat.card_le_card_of_injective hι_inj
      _ = (y'.graph.neighborSet w_ball.val).encard := ENat.card_coe_set_eq _
      _ ≤ (Δ : ℕ∞) := hy'_deg w_ball.val
  have htb : TotallyBounded S := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_exp_neg_lt hε
    let B : Set RootedCountableClass := (fun x : LocallyFiniteRootedClass ↦ x.val.ballClass r) '' S
    have hB_fin : B.Finite := by
      refine (finite_rootedCountableClass_card_le ((Δ + 1) ^ r)).subset ?_
      rintro b ⟨x, hxS, rfl⟩
      exact ballClass_card_le_of_degree_le hxS r
    have _ : Finite B := hB_fin.to_subtype
    classical
    let f : B → LocallyFiniteRootedClass := fun b ↦ b.property.choose
    refine ⟨Set.range f, Set.finite_range f, fun x hxS ↦ ?_⟩
    let b : B := ⟨x.val.ballClass r, x, hxS, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨f b, ⟨b, rfl⟩, Metric.mem_ball.mpr (lt_of_le_of_lt ?_ hr)⟩
    exact localDist_le_exp_neg_iff.mpr b.property.choose_spec.2.symm
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hclosed.isComplete⟩

end Compactness

end SimpleGraph
