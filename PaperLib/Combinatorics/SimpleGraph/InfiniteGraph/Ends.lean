module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# End Degree, Vertex Domination, and End-Faithful Spanning Trees

Under standard Lean axioms, infinite-graph infrastructure extending
`PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays` with ray tails, functoriality, cardinal
end degree, vertex domination, combined degree, rooted rays in trees, spanning-tree extensions,
and end-faithful / end-injective spanning trees.

## Main declarations

* `PaperLib.SimpleGraph.Ray.drop`, `PaperLib.SimpleGraph.Ray.range_drop_succ`,
  `PaperLib.SimpleGraph.rayTail_infinite`, `PaperLib.SimpleGraph.rayTail_connected`,
  `PaperLib.SimpleGraph.Ray.map`, `PaperLib.SimpleGraph.Ray.ofLe`,
  `PaperLib.SimpleGraph.Ray.map_rayEquiv`, `PaperLib.SimpleGraph.GraphEnd.map`,
  `PaperLib.SimpleGraph.GraphEnd.degree`,
  `PaperLib.SimpleGraph.GraphEnd.degree_le_iff`,
  `PaperLib.SimpleGraph.GraphEnd.one_le_degree`,
  `PaperLib.SimpleGraph.GraphEnd.degree_le_mk`,
  `PaperLib.SimpleGraph.GraphEnd.degree_le_map`,
  `PaperLib.SimpleGraph.GraphEnd.degree_eq_one_iff`,
  `PaperLib.SimpleGraph.GraphEnd.degree_le_aleph0_iff`,
  `PaperLib.SimpleGraph.GraphEnd.degree_eq_one_iff_endSize_eq_one`,
  `PaperLib.SimpleGraph.GraphEnd.isThin_of_degree_lt_aleph0`.
* `PaperLib.SimpleGraph.DominatesRay`,
  `PaperLib.SimpleGraph.dominatesRay_iff_forall_finite_mem_endComponent`,
  `PaperLib.SimpleGraph.GraphEnd.DominatedBy`,
  `PaperLib.SimpleGraph.GraphEnd.dominatedBy_iff_dominatesRay`,
  `PaperLib.SimpleGraph.GraphEnd.domDegree`, `PaperLib.SimpleGraph.GraphEnd.combinedDegree`,
  `PaperLib.SimpleGraph.ContainsRayOfEnd`, `PaperLib.SimpleGraph.ContainsRootedRayOfEnd`,
  `PaperLib.SimpleGraph.IsTree.containsRayOfEnd_iff_containsRootedRayOfEnd`,
  `PaperLib.SimpleGraph.Connected.exists_spanningTree_of_subgraph_isTree`,
  `PaperLib.SimpleGraph.Connected.exists_missed_end_of_subgraph_isTree`,
  `PaperLib.SimpleGraph.IsEndFaithfulFor`, `PaperLib.SimpleGraph.IsEndFaithful`,
  `PaperLib.SimpleGraph.IsEndInjective`, `PaperLib.SimpleGraph.induce_degree_le_aleph0`,
  `PaperLib.SimpleGraph.induce_degree_le_aleph0_of_isOneEnded`,
  and witnesses on `hasse ℤ`, `completeGraph ℤ`, and `completeGraph ℕ`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Cardinal

universe u

/-! ### 1. Ray Tails and Functoriality -/

section RayFunctoriality
variable {V W : Type*} {S G : SimpleGraph V} {H : SimpleGraph W}

/-- The tail of a ray $r$ starting at index $k$: $n \mapsto r(n + k)$. -/
@[expose] def Ray.drop (r : G.Ray) (k : ℕ) : G.Ray :=
  ⟨fun n ↦ r.val (n + k), fun _ _ h ↦ Nat.add_right_cancel (r.injective h),
    fun n ↦ by simpa [Nat.add_right_comm] using r.adj (n + k)⟩

@[simp, grind =] lemma Ray.drop_apply (r : G.Ray) (k n : ℕ) :
    (Ray.drop r k).val n = r.val (n + k) := rfl

/-- Every tail of a ray represents the same graph end as the original ray. -/
theorem Ray.drop_toEnd_eq (r : G.Ray) (k : ℕ) : (Ray.drop r k).toEnd = r.toEnd := by
  rw [Ray.toEnd_eq_iff]; intro K hK; rw [Ray.endComponent_eq_iff]
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hK
  exact ⟨N, fun n hn ↦ hN (n + k) (by omega)⟩

/-- The vertex set of the $(k + 1)$-tail of a ray $r$ consists of all vertices $r(n)$ with
$k < n$. -/
theorem Ray.range_drop_succ (r : G.Ray) (k : ℕ) :
    Set.range (Ray.drop r (k + 1)).val = {v : V | ∃ n, k < n ∧ r.val n = v} := by
  ext v
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + (k + 1), by omega, hm⟩,
    fun ⟨n, hkn, hn⟩ ↦ ⟨n - (k + 1), by rw [Ray.drop_apply, Nat.sub_add_cancel hkn]; exact hn⟩⟩

/-- Every strict tail of a ray is infinite. -/
theorem rayTail_infinite (r : G.Ray) (k : ℕ) :
    {v : V | ∃ n, k < n ∧ r.val n = v}.Infinite := by
  rw [← Ray.range_drop_succ r k]
  exact Set.infinite_range_of_injective (Ray.drop r (k + 1)).injective

/-- The induced subgraph on any strict tail of a ray is connected. -/
theorem rayTail_connected (r : G.Ray) (k : ℕ) :
    (G.induce {v : V | ∃ n, k < n ∧ r.val n = v}).Connected := by
  rw [← Ray.range_drop_succ r k]
  exact (Ray.drop r (k + 1)).connected_induce_range

/-- Pushforward of a ray along an injective graph homomorphism. -/
@[expose] def Ray.map (f : G →g H) (hf : Function.Injective f) (r : G.Ray) : H.Ray :=
  ⟨f ∘ r.val, hf.comp r.injective, fun n ↦ f.map_rel (r.adj n)⟩

@[simp, grind =] lemma Ray.map_apply (f : G →g H) (hf : Function.Injective f) (r : G.Ray)
    (n : ℕ) : (Ray.map f hf r).val n = f (r.val n) := rfl

/-- Inclusion of a ray from a spanning subgraph $S \le G$ into $G$. -/
@[expose] def Ray.ofLe (hSG : S ≤ G) (r : S.Ray) : G.Ray :=
  Ray.map (Hom.ofLE hSG) Function.injective_id r

@[simp, grind =] lemma Ray.ofLe_apply (hSG : S ≤ G) (r : S.Ray) (n : ℕ) :
    (Ray.ofLe hSG r).val n = r.val n := rfl

/-- Injective graph homomorphisms preserve end-equivalence of rays. -/
theorem Ray.map_rayEquiv (f : G →g H) (hf : Function.Injective f) {r₁ r₂ : G.Ray}
    (h : G.RayEquiv r₁ r₂) : H.RayEquiv (Ray.map f hf r₁) (Ray.map f hf r₂) := by
  intro K hK; have hK' : (f ⁻¹' K).Finite := hK.preimage hf.injOn
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK'
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK'
  obtain ⟨M₁, hM₁⟩ := (Ray.map f hf r₁).eventually_mem_endComponent hK
  obtain ⟨M₂, hM₂⟩ := (Ray.map f hf r₂).eventually_mem_endComponent hK
  obtain ⟨⟨_, hc1'⟩, ⟨_, hc2'⟩⟩ := And.intro (hN₁ (max N₁ M₁) (le_max_left _ _))
    (h hK' ▸ hN₂ (max N₂ M₂) (le_max_left _ _))
  obtain ⟨⟨_, hc1⟩, ⟨_, hc2⟩⟩ := And.intro (hM₁ (max N₁ M₁) (le_max_right _ _))
    (hM₂ (max N₂ M₂) (le_max_right _ _))
  obtain ⟨p⟩ := ConnectedComponent.exact (hc1'.trans hc2'.symm)
  let g : G.induce (f ⁻¹' K)ᶜ →g H.induce Kᶜ := ⟨fun x ↦ ⟨f x.val, x.property⟩, fun a ↦ f.map_rel a⟩
  exact hc1.symm.trans ((ConnectedComponent.sound (p.map g).reachable).trans hc2)

/-- Inclusion of rays from $S \le G$ preserves end-equivalence. -/
theorem Ray.ofLe_toEnd_eq_of_rayEquiv (hSG : S ≤ G) {r₁ r₂ : S.Ray}
    (h : S.RayEquiv r₁ r₂) : (Ray.ofLe hSG r₁).toEnd = (Ray.ofLe hSG r₂).toEnd :=
  Ray.toEnd_eq_iff.mpr (Ray.map_rayEquiv (Hom.ofLE hSG) Function.injective_id h)

/-- Pushforward of a graph end along an injective graph homomorphism. -/
@[expose] def GraphEnd.map (f : G →g H) (hf : Function.Injective f) (ω : G.GraphEnd) :
    H.GraphEnd :=
  Quotient.liftOn ω (fun r ↦ (Ray.map f hf r).toEnd)
    (fun _ _ h ↦ Ray.toEnd_eq_iff.mpr (Ray.map_rayEquiv f hf h))

@[simp, grind =] lemma GraphEnd.map_toEnd (f : G →g H) (hf : Function.Injective f) (r : G.Ray) :
    GraphEnd.map f hf r.toEnd = (Ray.map f hf r).toEnd := rfl
end RayFunctoriality

/-! ### 2. Cardinal End Degree -/

section EndDegree
variable {V : Type u} {G : SimpleGraph V}

private lemma bddAbove_degreeSet (ω : G.GraphEnd) :
    BddAbove {c : Cardinal.{u} | ∃ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) ∧
      R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) ∧ #R = c} :=
  ⟨#G.Ray, by rintro c ⟨R, -, -, rfl⟩; exact Cardinal.mk_set_le R⟩

/-- The cardinal *degree* $\deg(\omega)$ of an end $\omega$: the supremum of cardinalities of
families of pairwise vertex-disjoint rays in $\omega$. -/
noncomputable def GraphEnd.degree (ω : G.GraphEnd) : Cardinal.{u} :=
  sSup {c : Cardinal.{u} | ∃ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) ∧
    R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) ∧ #R = c}

lemma GraphEnd.degree_def (ω : G.GraphEnd) : GraphEnd.degree ω =
    sSup {c : Cardinal.{u} | ∃ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) ∧
      R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) ∧ #R = c} := by rfl

/-- Characterization of upper bounds on `PaperLib.SimpleGraph.GraphEnd.degree`. -/
theorem GraphEnd.degree_le_iff {ω : G.GraphEnd} {c : Cardinal.{u}} :
    GraphEnd.degree ω ≤ c ↔ ∀ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) →
      R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) → #R ≤ c := by
  rw [GraphEnd.degree_def, csSup_le_iff (bddAbove_degreeSet ω)
    ⟨0, ∅, fun _ h ↦ h.elim, Set.pairwise_empty _, by simp⟩]
  exact ⟨fun h R hm hd ↦ h #R ⟨R, hm, hd, rfl⟩, fun h _ ⟨R, hm, hd, hc⟩ ↦ hc ▸ h R hm hd⟩

/-- Lower bound on `PaperLib.SimpleGraph.GraphEnd.degree` from a pairwise disjoint family of
rays. -/
theorem GraphEnd.le_degree_of_pairwise_disjoint {ω : G.GraphEnd} {R : Set G.Ray}
    (hmem : ∀ r ∈ R, r.toEnd = ω)
    (hdisj : R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val))) :
    #R ≤ GraphEnd.degree ω := le_csSup (bddAbove_degreeSet ω) ⟨R, hmem, hdisj, rfl⟩

/-- Every graph end has degree at least $1$. -/
theorem GraphEnd.one_le_degree (ω : G.GraphEnd) : 1 ≤ GraphEnd.degree ω := ω.ind fun r ↦ by
  simpa using GraphEnd.le_degree_of_pairwise_disjoint (R := {r})
    (fun _ hr ↦ congrArg Ray.toEnd (Set.mem_singleton_iff.mp hr)) (Set.pairwise_singleton _ _)

/-- The degree of any graph end is bounded above by the cardinality of the vertex set. -/
theorem GraphEnd.degree_le_mk (ω : G.GraphEnd) : GraphEnd.degree ω ≤ #V := by
  rw [GraphEnd.degree_le_iff]; intro R _ hdisj
  refine Cardinal.mk_le_of_injective (f := fun r : R ↦ r.val.val 0) fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h ↦ ?_
  exact Subtype.ext <| by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj hr₁ hr₂ hne) ⟨0, rfl⟩ ⟨0, h.symm⟩

/-- An injective graph homomorphism cannot decrease end degree. -/
theorem GraphEnd.degree_le_map {W : Type u} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (ω : G.GraphEnd) :
    GraphEnd.degree ω ≤ GraphEnd.degree (GraphEnd.map f hf ω) := by
  rw [GraphEnd.degree_le_iff]; intro R hmem hdisj
  let g : G.Ray → H.Ray := fun r ↦ Ray.map f hf r
  have hginj : Function.Injective g := fun _ _ h ↦
    Subtype.ext <| funext fun n ↦ hf (congrFun (congrArg Subtype.val h) n)
  calc #R = #(g '' R) := (Cardinal.mk_image_eq hginj).symm
    _ ≤ GraphEnd.degree (GraphEnd.map f hf ω) := GraphEnd.le_degree_of_pairwise_disjoint
        (by rintro _ ⟨r, hr, rfl⟩; rw [← hmem r hr, GraphEnd.map_toEnd])
        (by rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hne; rw [Set.disjoint_left]
            rintro _ ⟨n₁, rfl⟩ ⟨n₂, heq⟩
            exact Set.disjoint_left.mp (hdisj hr₁ hr₂ fun h ↦ hne (congrArg g h))
              ⟨n₁, rfl⟩ ⟨n₂, hf heq⟩)

/-- An end has degree at most $1$ iff no two rays in it are vertex-disjoint. -/
theorem GraphEnd.degree_le_one_iff {ω : G.GraphEnd} :
    GraphEnd.degree ω ≤ 1 ↔ ∀ r₁ r₂ : G.Ray, r₁.toEnd = ω → r₂.toEnd = ω →
      ¬ Disjoint (Set.range r₁.val) (Set.range r₂.val) := by
  rw [GraphEnd.degree_le_iff]
  refine ⟨fun h r₁ r₂ h₁ h₂ hd ↦ ?_, fun h R hm hd ↦
    Cardinal.mk_le_one_iff_set_subsingleton.mpr fun r₁ hr₁ r₂ hr₂ ↦ by_contra fun hne ↦
      h r₁ r₂ (hm r₁ hr₁) (hm r₂ hr₂) (hd hr₁ hr₂ hne)⟩
  have hne : r₁ ≠ r₂ := fun e ↦
    Set.disjoint_left.mp (e ▸ hd) (Set.mem_range_self 0) (Set.mem_range_self 0)
  refine hne (Cardinal.mk_le_one_iff_set_subsingleton.mp
    (h {r₁, r₂} (fun _ hs ↦ hs.elim (· ▸ h₁) (· ▸ h₂)) ?_) (by simp) (by simp))
  rintro s₁ (rfl | rfl) s₂ (rfl | rfl) hs <;>
    first | exact (hs rfl).elim | exact hd | exact hd.symm

/-- An end has degree $1$ iff no two rays in it are vertex-disjoint. -/
theorem GraphEnd.degree_eq_one_iff {ω : G.GraphEnd} :
    GraphEnd.degree ω = 1 ↔ ∀ r₁ r₂ : G.Ray, r₁.toEnd = ω → r₂.toEnd = ω →
      ¬ Disjoint (Set.range r₁.val) (Set.range r₂.val) :=
  ⟨fun h ↦ GraphEnd.degree_le_one_iff.mp h.le,
    fun h ↦ le_antisymm (GraphEnd.degree_le_one_iff.mpr h) (GraphEnd.one_le_degree ω)⟩

/-- An end has countable degree iff every pairwise disjoint family of rays in it is countable. -/
theorem GraphEnd.degree_le_aleph0_iff {ω : G.GraphEnd} :
    GraphEnd.degree ω ≤ Cardinal.aleph0.{u} ↔ ∀ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) →
      R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) → R.Countable := by
  rw [GraphEnd.degree_le_iff]; simp only [Cardinal.le_aleph0_iff_set_countable]

/-- A countably infinite family of pairwise disjoint rays in $\omega$ gives
$\aleph_0 \le \deg(\omega)$. -/
theorem GraphEnd.aleph0_le_degree_of_disjoint_nat {ω : G.GraphEnd} (f : ℕ → G.Ray)
    (hmem : ∀ n : ℕ, (f n).toEnd = ω)
    (hdisj : Pairwise (fun m n ↦ Disjoint (Set.range (f m).val) (Set.range (f n).val))) :
    Cardinal.aleph0.{u} ≤ GraphEnd.degree ω := by
  have hfinj : Function.Injective f := fun _ _ h ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj hne) ⟨0, rfl⟩ ⟨0, by rw [h]⟩
  have hle := GraphEnd.le_degree_of_pairwise_disjoint (R := Set.range f)
    (by rintro _ ⟨n, rfl⟩; exact hmem n)
    (by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne; exact hdisj fun heq ↦ hne (congrArg f heq))
  have hcard : #(Set.range f) = Cardinal.aleph0.{u} := by
    rw [← Cardinal.lift_uzero #(Set.range f), Cardinal.mk_range_eq_of_injective hfinj,
      Cardinal.mk_nat, Cardinal.lift_aleph0]
  rwa [hcard] at hle

/-- An end has cardinal degree $1$ iff its extended-natural end size equals $1$. -/
theorem GraphEnd.degree_eq_one_iff_endSize_eq_one {ω : G.GraphEnd} :
    GraphEnd.degree ω = 1 ↔ ω.endSize = 1 := by
  rw [show GraphEnd.degree ω = 1 ↔ GraphEnd.degree ω ≤ 1 from
      ⟨le_of_eq, (le_antisymm · (GraphEnd.one_le_degree ω))⟩,
    show ω.endSize = 1 ↔ ω.endSize ≤ 1 from ⟨le_of_eq, (le_antisymm · ω.one_le_endSize)⟩,
    GraphEnd.degree_le_iff, GraphEnd.endSize_le_iff]
  simp only [Cardinal.mk_le_one_iff_set_subsingleton, Set.encard_le_one_iff_subsingleton]

/-- Every end of finite cardinal degree is thin. -/
theorem GraphEnd.isThin_of_degree_lt_aleph0 {ω : G.GraphEnd}
    (h : GraphEnd.degree ω < Cardinal.aleph0.{u}) : ω.IsThin := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp h
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top n) ?_
  rw [GraphEnd.endSize_le_iff]; intro R hmem hdisj
  have hR : #R ≤ (n : Cardinal.{u}) := hn ▸ GraphEnd.le_degree_of_pairwise_disjoint hmem hdisj
  rw [← Set.toENat_cardinalMk]; simpa using OrderHomClass.mono Cardinal.toENat hR
end EndDegree

/-! ### 3. Vertex Domination and Combined Degree -/

section Domination
variable {V : Type*} {G : SimpleGraph V}

private lemma exists_first_prefix_in_set (S : Set V) :
    ∀ {a b : V} (q : G.Walk a b), q.IsPath → b ∈ S →
      ∃ (w : V) (p : G.Walk a w), p.IsPath ∧ w ∈ S ∧
        (∀ u ∈ p.support, u ∈ q.support) ∧ (∀ u ∈ p.support, u ∈ S → u = w)
  | _, _, .nil, _, hb =>
    ⟨_, .nil, .nil, hb, fun _ hu ↦ hu, fun _ hu _ ↦ List.mem_singleton.mp hu⟩
  | x, _, .cons hadj q', hq, hb => by
    classical
    by_cases hx : x ∈ S
    · exact ⟨x, .nil, .nil, hx, fun _ hu ↦ List.mem_singleton.mp hu ▸ .head _,
        fun _ hu _ ↦ List.mem_singleton.mp hu⟩
    · have hc := (Walk.cons_isPath_iff hadj q').mp hq
      obtain ⟨w, p', hp', hwS, hsub, hf⟩ := exists_first_prefix_in_set S q' hc.1 hb
      exact ⟨w, .cons hadj p', (Walk.cons_isPath_iff hadj p').mpr ⟨hp', fun m ↦ hc.2 (hsub x m)⟩,
        hwS, fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ .head _) (fun h ↦ .tail _ (hsub u h)),
        fun u hu hS ↦ (List.mem_cons.mp hu).elim (fun h ↦ (hx (h ▸ hS)).elim) (hf u · hS)⟩

/-- A vertex $v$ *dominates* a ray $r$ in $G$ if there are infinitely many $v$--$(r - v)$ paths in
$G$ that are pairwise disjoint except at $v$. -/
def DominatesRay (G : SimpleGraph V) (v : V) (r : G.Ray) : Prop :=
  ∃ P : ℕ → Σ w : V, G.Walk v w,
    (∀ n, (P n).2.IsPath ∧ (P n).1 ∈ Set.range r.val ∧ (P n).1 ≠ v ∧
      ∀ u ∈ (P n).2.support, u ∈ Set.range r.val \ {v} → u = (P n).1) ∧
    ∀ ⦃m n⦄, m ≠ n → ∀ u ∈ (P m).2.support, u ∈ (P n).2.support → u = v

lemma dominatesRay_def (G : SimpleGraph V) (v : V) (r : G.Ray) :
    DominatesRay G v r = (∃ P : ℕ → Σ w : V, G.Walk v w,
      (∀ n, (P n).2.IsPath ∧ (P n).1 ∈ Set.range r.val ∧ (P n).1 ≠ v ∧
        ∀ u ∈ (P n).2.support, u ∈ Set.range r.val \ {v} → u = (P n).1) ∧
      ∀ ⦃m n⦄, m ≠ n → ∀ u ∈ (P m).2.support, u ∈ (P n).2.support → u = v) := by rfl

@[grind =] lemma dominatesRay_iff {v : V} {r : G.Ray} :
    DominatesRay G v r ↔ ∃ P : ℕ → Σ w : V, G.Walk v w,
      (∀ n, (P n).2.IsPath ∧ (P n).1 ∈ Set.range r.val ∧ (P n).1 ≠ v ∧
        ∀ u ∈ (P n).2.support, u ∈ Set.range r.val \ {v} → u = (P n).1) ∧
      ∀ ⦃m n⦄, m ≠ n → ∀ u ∈ (P m).2.support, u ∈ (P n).2.support → u = v := Iff.rfl

/-- A vertex $v$ dominates a ray $r$ iff no finite set avoiding $v$ separates $v$ from $r$. -/
theorem dominatesRay_iff_forall_finite_mem_endComponent {v : V} {r : G.Ray} :
    DominatesRay G v r ↔
      ∀ ⦃K : Set V⦄ (hK : K.Finite), v ∉ K → v ∈ (r.endComponent hK : Set V) := by
  constructor
  · rintro ⟨P, hP, hdisj⟩ K hK hvK
    obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hK
    let B : Set V := (K ∪ r.val '' Set.Iio N) \ {v}
    have hBad : {n : ℕ | ∃ u ∈ B, u ∈ (P n).2.support}.Finite := by
      rw [show {n | ∃ u ∈ B, u ∈ (P n).2.support} =
        ⋃ u ∈ B, {n | u ∈ (P n).2.support} by ext; simp]
      exact ((hK.union ((Set.finite_Iio N).image r.val)).sdiff).biUnion fun u hu ↦
        Set.Subsingleton.finite fun _ hm _ hn ↦ by_contra fun hne ↦ hu.2 (hdisj hne u hm hn)
    obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hBad).nonempty
    have hav : ∀ u ∈ (P n).2.support, u ∉ B := fun u hu huB ↦ hn.2 ⟨u, huB, hu⟩
    obtain ⟨k, hk⟩ := (hP n).2.1
    have hNk : N ≤ k := by_contra fun hlt ↦ hav (P n).1 (P n).2.end_mem_support
      ⟨.inr ⟨k, Nat.lt_of_not_ge hlt, hk⟩, (hP n).2.2.1⟩
    obtain ⟨_, hcomp⟩ : (P n).1 ∈ r.endComponent hK := hk ▸ hN k hNk
    exact ⟨hvK, (ConnectedComponent.sound ((P n).2.induce Kᶜ
      fun u hu huK ↦ hav u hu ⟨.inl huK, fun h ↦ hvK (h ▸ huK)⟩).reachable).trans hcomp⟩
  · intro h
    have hstep : ∀ (K : Set V), K.Finite → v ∉ K →
        ∃ (w : V) (p : G.Walk v w), p.IsPath ∧ w ∈ Set.range r.val ∧ w ≠ v ∧
          (∀ u ∈ p.support, u ∈ Set.range r.val \ {v} → u = w) ∧
          (∀ u ∈ p.support, u ∉ K) := fun K hK hvK ↦ by
      obtain ⟨_, hc_v⟩ := h hK hvK; obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hK
      obtain ⟨k, hkN, hkv⟩ : ∃ k ≥ N, r.val k ≠ v := by_contra fun hb ↦ by
        push Not at hb
        have := r.injective ((hb N le_rfl).trans (hb (N + 1) (Nat.le_succ N)).symm); omega
      obtain ⟨_, hc_k⟩ := hN k hkN
      obtain ⟨q, hq⟩ := (ConnectedComponent.exact (hc_v.trans hc_k.symm)).exists_isPath
      let ι : G.induce Kᶜ →g G := ⟨Subtype.val, id⟩
      obtain ⟨w, p, hp, hwS, hsub, hf⟩ := exists_first_prefix_in_set (Set.range r.val \ {v})
        (q.map ι) (hq.map Subtype.val_injective) ⟨⟨k, rfl⟩, hkv⟩
      refine ⟨w, p, hp, hwS.1, hwS.2, hf, fun u hu ↦ ?_⟩
      obtain ⟨⟨_, hz⟩, -, rfl⟩ := List.mem_map.mp (Walk.support_map ι q ▸ hsub u hu); exact hz
    let Kof : List (Σ w : V, G.Walk v w) → Set V :=
      fun L ↦ (⋃ p ∈ L, {u | u ∈ p.2.support}) \ {v}
    have hKf : ∀ L, (Kof L).Finite := fun L ↦
      (L.finite_toSet.biUnion fun p _ ↦ p.2.support.finite_toSet).sdiff
    let next : List (Σ w : V, G.Walk v w) → Σ w : V, G.Walk v w := fun L ↦
      ⟨(hstep (Kof L) (hKf L) (·.2 rfl)).choose,
        (hstep (Kof L) (hKf L) (·.2 rfl)).choose_spec.choose⟩
    let L : ℕ → List (Σ w : V, G.Walk v w) := Nat.rec [] fun _ acc ↦ next acc :: acc
    let P : ℕ → Σ w : V, G.Walk v w := fun n ↦ next (L n)
    have hL : ∀ {m n : ℕ}, m < n → P m ∈ L n := fun {m n} ↦ by
      induction n with
      | zero => omega
      | succ n ih => exact fun h ↦
          (Nat.lt_succ_iff_lt_or_eq.mp h).elim (.tail _ ∘ ih) (· ▸ .head _)
    have hsp := fun acc ↦ (hstep (Kof acc) (hKf acc) (·.2 rfl)).choose_spec.choose_spec
    refine ⟨P, fun n ↦ ⟨(hsp (L n)).1, (hsp (L n)).2.1, (hsp (L n)).2.2.1, (hsp (L n)).2.2.2.1⟩,
      fun m n hne u hum hun ↦ by_contra fun huv ↦ (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ (hsp (L n)).2.2.2.2 u hun ⟨Set.mem_iUnion₂.mpr ⟨P m, hL hlt, hum⟩, huv⟩)
        (fun hgt ↦ (hsp (L m)).2.2.2.2 u hum ⟨Set.mem_iUnion₂.mpr ⟨P n, hL hgt, hun⟩, huv⟩)⟩

/-- A vertex adjacent to infinitely many vertices of a ray dominates that ray. -/
theorem dominatesRay_of_infinite_adj {v : V} {r : G.Ray}
    (h : {n : ℕ | G.Adj v (r.val n)}.Infinite) : DominatesRay G v r := by
  rw [dominatesRay_iff_forall_finite_mem_endComponent]; intro K hK hvK
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hK
  obtain ⟨n, hadj, hge⟩ := (h.sdiff (Set.finite_Iio N)).nonempty
  exact ComponentCompl.mem_of_adj (r.val n) v (hN n (Nat.le_of_not_lt hge)) hvK hadj.symm

/-- A vertex $v$ *dominates* an end $\omega$ if it lies in $\omega$'s component outside every
finite set avoiding $v$. -/
def GraphEnd.DominatedBy (ω : G.GraphEnd) (v : V) : Prop :=
  ∀ ⦃K : Set V⦄ (hK : K.Finite), v ∉ K → v ∈ (ω.endComponent hK : Set V)

lemma GraphEnd.dominatedBy_def (ω : G.GraphEnd) (v : V) : GraphEnd.DominatedBy ω v =
    (∀ ⦃K : Set V⦄ (hK : K.Finite), v ∉ K → v ∈ (ω.endComponent hK : Set V)) := by rfl

@[grind =] lemma GraphEnd.dominatedBy_iff {ω : G.GraphEnd} {v : V} : GraphEnd.DominatedBy ω v ↔
    ∀ ⦃K : Set V⦄ (hK : K.Finite), v ∉ K → v ∈ (ω.endComponent hK : Set V) := Iff.rfl

/-- A vertex dominates the end of a ray $r$ iff it dominates the ray $r$. -/
theorem GraphEnd.dominatedBy_iff_dominatesRay {r : G.Ray} {v : V} :
    GraphEnd.DominatedBy r.toEnd v ↔ DominatesRay G v r :=
  dominatesRay_iff_forall_finite_mem_endComponent.symm

/-- A vertex dominates an end $\omega$ iff it dominates every ray representing $\omega$. -/
theorem GraphEnd.dominatedBy_iff_forall_dominatesRay {ω : G.GraphEnd} {v : V} :
    GraphEnd.DominatedBy ω v ↔ ∀ r : G.Ray, r.toEnd = ω → DominatesRay G v r :=
  ω.ind fun r₀ ↦ ⟨fun h _ hr ↦ GraphEnd.dominatedBy_iff_dominatesRay.mp (hr ▸ h),
    fun h ↦ GraphEnd.dominatedBy_iff_dominatesRay.mpr (h r₀ rfl)⟩
end Domination

section CombinedDegree
variable {V : Type u} {G : SimpleGraph V}

/-- The *domination degree* $\mathrm{dom}(\omega)$: the number of vertices dominating $\omega$. -/
noncomputable def GraphEnd.domDegree (ω : G.GraphEnd) : Cardinal.{u} :=
  #{v : V | GraphEnd.DominatedBy ω v}

lemma GraphEnd.domDegree_def (ω : G.GraphEnd) :
    GraphEnd.domDegree ω = #{v : V | GraphEnd.DominatedBy ω v} := by rfl

/-- The *combined degree* $\deg(\omega) + \mathrm{dom}(\omega)$ of a graph end $\omega$. -/
noncomputable def GraphEnd.combinedDegree (ω : G.GraphEnd) : Cardinal.{u} :=
  GraphEnd.degree ω + GraphEnd.domDegree ω

lemma GraphEnd.combinedDegree_def (ω : G.GraphEnd) :
    GraphEnd.combinedDegree ω = GraphEnd.degree ω + GraphEnd.domDegree ω := by rfl

/-- An end has countable combined degree iff both its degree and domination degree are countable. -/
theorem GraphEnd.combinedDegree_le_aleph0_iff {ω : G.GraphEnd} :
    GraphEnd.combinedDegree ω ≤ Cardinal.aleph0.{u} ↔
      GraphEnd.degree ω ≤ Cardinal.aleph0.{u} ∧ GraphEnd.domDegree ω ≤ Cardinal.aleph0.{u} :=
  Cardinal.add_le_aleph0

/-- An end has positive domination degree iff at least one vertex dominates it. -/
theorem GraphEnd.domDegree_pos_iff {ω : G.GraphEnd} :
    0 < GraphEnd.domDegree ω ↔ ∃ v : V, GraphEnd.DominatedBy ω v := by
  rw [GraphEnd.domDegree_def, pos_iff_ne_zero, Cardinal.mk_ne_zero_iff, Set.nonempty_coe_sort]; rfl

/-- An end has finite domination degree iff only finitely many vertices dominate it. -/
theorem GraphEnd.domDegree_lt_aleph0_iff {ω : G.GraphEnd} :
    GraphEnd.domDegree ω < Cardinal.aleph0.{u} ↔ {v : V | GraphEnd.DominatedBy ω v}.Finite :=
  Cardinal.mk_set_lt_aleph0_iff
end CombinedDegree

/-! ### 4. Trees, Rooted Rays, and End-Faithful / End-Injective Spanning Trees -/

section SpanningTrees
variable {V : Type*} {S G : SimpleGraph V}

/-- A spanning subgraph $S \le G$ *contains a ray* of an end $\omega$ of $G$. -/
def ContainsRayOfEnd (hSG : S ≤ G) (ω : G.GraphEnd) : Prop :=
  ∃ r : S.Ray, (Ray.ofLe hSG r).toEnd = ω

@[grind =] lemma containsRayOfEnd_iff (hSG : S ≤ G) {ω : G.GraphEnd} :
    ContainsRayOfEnd hSG ω ↔ ∃ r : S.Ray, (Ray.ofLe hSG r).toEnd = ω := Iff.rfl

/-- A spanning subgraph $S \le G$ *contains a rooted ray* at $o$ of an end $\omega$ of $G$. -/
def ContainsRootedRayOfEnd (hSG : S ≤ G) (o : V) (ω : G.GraphEnd) : Prop :=
  ∃ r : S.Ray, r.val 0 = o ∧ (Ray.ofLe hSG r).toEnd = ω

@[grind =] lemma containsRootedRayOfEnd_iff (hSG : S ≤ G) {o : V} {ω : G.GraphEnd} :
    ContainsRootedRayOfEnd hSG o ω ↔ ∃ r : S.Ray, r.val 0 = o ∧ (Ray.ofLe hSG r).toEnd = ω :=
  Iff.rfl

/-- A spanning tree $S \le G$ contains a ray of $\omega$ iff it contains one rooted at $o$. -/
theorem IsTree.containsRayOfEnd_iff_containsRootedRayOfEnd (hSG : S ≤ G) (hS : S.IsTree) (o : V)
    (ω : G.GraphEnd) : ContainsRayOfEnd hSG ω ↔ ContainsRootedRayOfEnd hSG o ω := by
  refine ⟨?_, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩; rintro ⟨r, rfl⟩
  obtain ⟨q, hq⟩ := hS.connected.exists_isPath o (r.val 0)
  obtain ⟨w, p, hp, ⟨k, hk⟩, -, hfirst⟩ :=
    exists_first_prefix_in_set (Set.range r.val) q hq ⟨0, rfl⟩
  let f : ℕ → V := fun n ↦ if n ≤ p.length then p.getVert n else r.val (k + (n - p.length))
  have hf_le : ∀ {n}, n ≤ p.length → f n = p.getVert n := fun hn ↦ by simp [f, hn]
  have hf_gt : ∀ {n}, p.length < n → f n = r.val (k + (n - p.length)) :=
    fun hn ↦ by simp [f, Nat.not_le.mpr hn]
  have hf_len : f p.length = r.val k := by rw [hf_le le_rfl, Walk.getVert_length, hk]
  have hfinj : Function.Injective f := fun m n hmn ↦ by
    by_cases hm : m ≤ p.length <;> by_cases hn : n ≤ p.length
    · rw [hf_le hm, hf_le hn] at hmn; have := p.length_support
      have ⟨_h1, _h2⟩ : m < p.support.length ∧ n < p.support.length := by omega
      exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp
        (by simpa [Walk.getVert_eq_support_getElem, hm, hn] using hmn)
    · rw [hf_le hm, hf_gt (Nat.lt_of_not_ge hn)] at hmn
      have := r.injective (hk.trans ((hfirst _ (p.getVert_mem_support m)
        ⟨_, hmn.symm⟩).symm.trans hmn)); omega
    · rw [hf_gt (Nat.lt_of_not_ge hm), hf_le hn] at hmn
      have := r.injective (hk.trans ((hfirst _ (p.getVert_mem_support n)
        ⟨_, hmn⟩).symm.trans hmn.symm)); omega
    · rw [hf_gt (Nat.lt_of_not_ge hm), hf_gt (Nat.lt_of_not_ge hn)] at hmn
      have := r.injective hmn; omega
  have hfadj : ∀ n, S.Adj (f n) (f (n + 1)) := fun n ↦ by
    rcases lt_trichotomy n p.length with hlt | rfl | hgt
    · rw [hf_le (Nat.le_of_lt hlt), hf_le (Nat.succ_le_of_lt hlt)]; exact p.adj_getVert_succ hlt
    · rw [hf_len, hf_gt (Nat.lt_succ_self _)]; simpa using r.adj k
    · rw [hf_gt hgt, hf_gt (Nat.lt_trans hgt (Nat.lt_succ_self _)),
        show k + (n + 1 - p.length) = k + (n - p.length) + 1 by omega]; exact r.adj _
  let r' : S.Ray := ⟨f, hfinj, hfadj⟩
  have htail : Ray.drop (Ray.ofLe hSG r') p.length = Ray.drop (Ray.ofLe hSG r) k :=
    Subtype.ext <| funext fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | _
      · simpa [Ray.drop, r'] using hf_len
      · change f (n + p.length) =
          r.val (n + k); rw [hf_gt (by omega)]; exact congrArg r.val (by omega)
  refine ⟨r', by simp [r', f], ?_⟩
  rw [← Ray.drop_toEnd_eq (Ray.ofLe hSG r') p.length, htail, Ray.drop_toEnd_eq (Ray.ofLe hSG r) k]

private lemma isAcyclic_spanningCoe_of_isAcyclic_coe {H : G.Subgraph} (hH : H.coe.IsAcyclic) :
    H.spanningCoe.IsAcyclic := by
  let ι : H.coe →g H.spanningCoe := ⟨Subtype.val, id⟩
  have hlift : ∀ {a b : V} (w : H.spanningCoe.Walk a b), ¬ w.Nil →
      ∃ (ha : a ∈ H.verts) (hb : b ∈ H.verts)
        (w' : H.coe.Walk ⟨a, ha⟩ ⟨b, hb⟩), w'.map ι = w := fun w hw ↦ by
    induction w with
    | nil => exact (hw .nil).elim
    | @cons a b _ hab w' ih =>
      have ha := H.edge_vert hab; have hb := H.edge_vert hab.symm
      cases w' with
      | nil => exact ⟨ha, hb, .cons (show H.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) .nil, rfl⟩
      | cons _ _ =>
        obtain ⟨_, hd, w''', hw'''⟩ := ih (by simp)
        exact ⟨ha, hd, .cons (show H.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) w''',
          by simp [hw''']⟩
  intro v c hc; obtain ⟨hv, _, c', hc'⟩ := hlift c hc.not_nil
  exact hH c' ((Walk.isCycle_def _).mpr ⟨⟨List.Nodup.of_map _ (by simpa [← hc'] using
      hc.edges_nodup)⟩, fun h ↦ hc.not_nil (by rw [← hc', h]; exact .nil),
    List.Nodup.of_map _ (by simpa [← hc', Walk.support_map, ← List.map_tail] using
      hc.support_nodup)⟩)

/-- Every tree subgraph of a connected graph extends to a spanning tree. -/
theorem Connected.exists_spanningTree_of_subgraph_isTree (hG : G.Connected) {H : G.Subgraph}
    (hH : H.coe.IsTree) : ∃ S ≤ G, S.IsTree ∧ H.spanningCoe ≤ S := by
  obtain ⟨S, hHS, hSG, hS⟩ := hG.exists_isTree_le_of_le_of_isAcyclic H.spanningCoe_le
    (isAcyclic_spanningCoe_of_isAcyclic_coe hH.isAcyclic)
  exact ⟨S, hSG, hS, hHS⟩

/-- If every spanning tree of a connected graph misses an end satisfying $P$, then every tree
subgraph (spanning or not) also misses an end satisfying $P$. -/
theorem Connected.exists_missed_end_of_subgraph_isTree (hG : G.Connected) {P : G.GraphEnd → Prop}
    (hmiss : ∀ (S : SimpleGraph V) (hSG : S ≤ G), S.IsTree →
      ∃ ω : G.GraphEnd, P ω ∧ ¬ ContainsRayOfEnd hSG ω)
    {H : G.Subgraph} (hH : H.coe.IsTree) :
    ∃ ω : G.GraphEnd, P ω ∧
      ∀ r : H.coe.Ray, (Ray.map H.hom Subtype.val_injective r).toEnd ≠ ω := by
  obtain ⟨S, hSG, hS, hHS⟩ := Connected.exists_spanningTree_of_subgraph_isTree hG hH
  obtain ⟨ω, hP, hno⟩ := hmiss S hSG hS
  refine ⟨ω, hP, fun r hr ↦ hno ⟨Ray.map ((Hom.ofLE hHS).comp H.coeEmbeddingSpanningCoe.toHom)
    Subtype.val_injective r, ?_⟩⟩
  rwa [show Ray.ofLe hSG (Ray.map ((Hom.ofLE hHS).comp H.coeEmbeddingSpanningCoe.toHom)
    Subtype.val_injective r) = Ray.map H.hom Subtype.val_injective r from Subtype.ext rfl]

/-- A rooted spanning tree $S \le G$ at $o$ is *end-faithful for* $\Psi$ if every end in $\Psi$
contains a unique rooted ray of $S$. -/
def IsEndFaithfulFor (hSG : S ≤ G) (o : V) (Ψ : Set G.GraphEnd) : Prop :=
  S.IsTree ∧ ∀ ω ∈ Ψ, ∃! r : S.Ray, r.val 0 = o ∧ (Ray.ofLe hSG r).toEnd = ω

@[grind =] lemma isEndFaithfulFor_iff (hSG : S ≤ G) {o : V} {Ψ : Set G.GraphEnd} :
    IsEndFaithfulFor hSG o Ψ ↔
      S.IsTree ∧ ∀ ω ∈ Ψ, ∃! r : S.Ray, r.val 0 = o ∧ (Ray.ofLe hSG r).toEnd = ω := Iff.rfl

/-- A rooted spanning tree $S \le G$ at $o$ is *end-faithful* if every end of $G$ contains a
unique rooted ray of $S$. -/
def IsEndFaithful (hSG : S ≤ G) (o : V) : Prop := IsEndFaithfulFor hSG o Set.univ

@[grind =] lemma isEndFaithful_iff (hSG : S ≤ G) {o : V} :
    IsEndFaithful hSG o ↔
      S.IsTree ∧ ∀ ω : G.GraphEnd, ∃! r : S.Ray, r.val 0 = o ∧ (Ray.ofLe hSG r).toEnd = ω := by
  simp [IsEndFaithful, IsEndFaithfulFor]

/-- A rooted spanning tree $S \le G$ at $o$ is *end-injective* if every end of $G$ contains at
most one rooted ray of $S$. -/
def IsEndInjective (hSG : S ≤ G) (o : V) : Prop :=
  S.IsTree ∧ ∀ ω : G.GraphEnd, ∀ r₁ r₂ : S.Ray, r₁.val 0 = o → r₂.val 0 = o →
    (Ray.ofLe hSG r₁).toEnd = ω → (Ray.ofLe hSG r₂).toEnd = ω → r₁ = r₂

@[grind =] lemma isEndInjective_iff (hSG : S ≤ G) {o : V} :
    IsEndInjective hSG o ↔ S.IsTree ∧ ∀ ω : G.GraphEnd, ∀ r₁ r₂ : S.Ray,
      r₁.val 0 = o → r₂.val 0 = o → (Ray.ofLe hSG r₁).toEnd = ω →
      (Ray.ofLe hSG r₂).toEnd = ω → r₁ = r₂ :=
  Iff.rfl

/-- Every end-faithful spanning tree is end-injective. -/
theorem IsEndFaithful.isEndInjective {hSG : S ≤ G} {o : V} (h : IsEndFaithful hSG o) :
    IsEndInjective hSG o :=
  ⟨h.1, fun ω _ _ h10 h20 h1e h2e ↦ (h.2 ω trivial).unique ⟨h10, h1e⟩ ⟨h20, h2e⟩⟩
end SpanningTrees

section InducedSubgraphs
variable {V : Type u} {G : SimpleGraph V}

/-- Every end of an induced subgraph has countable degree if every end of $G$ does. -/
theorem induce_degree_le_aleph0
    (hG : ∀ ω : G.GraphEnd, GraphEnd.degree ω ≤ Cardinal.aleph0.{u})
    (U : Set V) (η : (G.induce U).GraphEnd) : GraphEnd.degree η ≤ Cardinal.aleph0.{u} :=
  (GraphEnd.degree_le_map (Embedding.induce U).toHom Subtype.val_injective η).trans (hG _)

/-- If every end of $G$ has countable degree and `G.induce U` is one-ended, then all rays of
`G.induce U` lie in a single end of $G$ and every end of `G.induce U` has countable degree. -/
theorem induce_degree_le_aleph0_of_isOneEnded
    (hG : ∀ ω : G.GraphEnd, GraphEnd.degree ω ≤ Cardinal.aleph0.{u}) {U : Set V}
    (hone : (G.induce U).IsOneEnded) :
    ∃ ω : G.GraphEnd,
      (∀ r : (G.induce U).Ray,
        (Ray.map (Embedding.induce U).toHom Subtype.val_injective r).toEnd = ω) ∧
      ∀ η : (G.induce U).GraphEnd, GraphEnd.degree η ≤ Cardinal.aleph0.{u} := by
  obtain ⟨⟨η₀⟩, hsub⟩ := isOneEnded_iff_nonempty_and_subsingleton.mp hone
  refine ⟨GraphEnd.map (Embedding.induce U).toHom Subtype.val_injective η₀, fun r ↦ ?_,
    fun η ↦ induce_degree_le_aleph0 hG U η⟩
  exact congrArg (GraphEnd.map (Embedding.induce U).toHom Subtype.val_injective)
    (hsub.elim r.toEnd η₀)
end InducedSubgraphs

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private lemma hasse_int_not_same_comp {x y c : ℤ} (hx : x ∉ ({c} : Set ℤ)) (hy : y ∉ ({c} : Set ℤ))
    (heq : (hasse ℤ).componentComplMk hx = (hasse ℤ).componentComplMk hy)
    (h1 : min x y ≤ c) (h2 : c ≤ max x y) : False := by
  obtain ⟨p⟩ := ConnectedComponent.exact heq
  let ι : (hasse ℤ).induce ({c}ᶜ) →g hasse ℤ := ⟨Subtype.val, id⟩
  have hhit := (p.map ι).mem_support_hasse_of_min_le_of_le_max h1 h2
  obtain ⟨⟨_, hu⟩, -, huc⟩ := List.mem_map.mp (Walk.support_map ι p ▸ hhit); exact hu huc

private lemma ray_walk_hasse_int (r : (hasse ℤ).Ray) (a : ℕ) :
    ∀ d : ℕ, ∃ w : (hasse ℤ).Walk (r.val a) (r.val (a + d)), ∀ z ∈ w.support, z ∈ Set.range r.val
  | 0 => ⟨.nil, fun _ hz ↦ ⟨a, (List.mem_singleton.mp hz).symm⟩⟩
  | d + 1 => by
    obtain ⟨w, hw⟩ := ray_walk_hasse_int r a d
    refine ⟨w.concat (r.adj (a + d)), fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    exact hz.elim (hw z) fun h ↦ ⟨a + d + 1, h.symm⟩

private lemma eventually_mem_range_of_toEnd_hasseIntPosRay {r : (hasse ℤ).Ray}
    (hr : r.toEnd = hasseIntPosRay.toEnd) : ∃ M : ℤ, ∀ z : ℤ, M ≤ z → z ∈ Set.range r.val := by
  have hcomp := Ray.toEnd_eq_iff.mp hr (Set.finite_singleton (0 : ℤ))
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent (Set.finite_singleton (0 : ℤ))
  obtain ⟨N₀, hN₀⟩ := hasseIntPosRay.eventually_mem_endComponent (Set.finite_singleton (0 : ℤ))
  refine ⟨r.val N, fun z hz ↦ ?_⟩
  obtain ⟨K, hK⟩ := r.eventually_notMem_of_finite (Set.finite_Icc (0 : ℤ) z)
  obtain ⟨⟨hm0, hc1⟩, ⟨h0, hc2⟩⟩ :=
    And.intro (hcomp ▸ hN (max N K) (le_max_left _ _)) (hN₀ (max N₀ 1) (le_max_left _ _))
  have hpos : 0 < r.val (max N K) := by_contra fun hle ↦ by
    have : (1 : ℤ) ≤ hasseIntPosRay.val (max N₀ 1) := by
      change (1 : ℤ) ≤ (max N₀ 1 : ℕ); exact_mod_cast le_max_right N₀ 1
    exact hasse_int_not_same_comp hm0 h0 (hc1.trans hc2.symm) (by omega) (by omega)
  have hlt : z < r.val (max N K) :=
    by_contra fun hle ↦ hK (max N K) (le_max_right _ _) ⟨by omega, by omega⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left N K)
  obtain ⟨w, hw⟩ := ray_walk_hasse_int r N d
  have : r.val (N + d) = r.val (max N K) := congrArg r.val hd.symm
  exact hw z (w.mem_support_hasse_of_min_le_of_le_max (by omega) (by omega))

/-- The positive end of `SimpleGraph.hasse ℤ` has degree $1$. -/
theorem degree_hasseIntPosRay_toEnd : GraphEnd.degree hasseIntPosRay.toEnd = 1 := by
  rw [GraphEnd.degree_eq_one_iff]; intro r₁ r₂ h₁ h₂ hdisj
  obtain ⟨M₁, hM₁⟩ := eventually_mem_range_of_toEnd_hasseIntPosRay h₁
  obtain ⟨M₂, hM₂⟩ := eventually_mem_range_of_toEnd_hasseIntPosRay h₂
  exact Set.disjoint_left.mp hdisj (hM₁ _ (le_max_left _ _)) (hM₂ _ (le_max_right _ _))

/-- No vertex dominates the positive end of `SimpleGraph.hasse ℤ`. -/
theorem not_dominatedBy_hasseIntPosRay_toEnd (v : ℤ) :
    ¬ GraphEnd.DominatedBy hasseIntPosRay.toEnd v := by
  intro hdom; obtain ⟨hv, hc1⟩ := hdom (Set.finite_singleton (v + 1)) (by simp)
  obtain ⟨N, hN⟩ := hasseIntPosRay.eventually_mem_endComponent (Set.finite_singleton (v + 1))
  let m : ℕ := max N (v.natAbs + 2); obtain ⟨hm, hc2⟩ := hN m (le_max_left _ _)
  have : v + 1 < hasseIntPosRay.val m := by
    change v + 1 < (m : ℤ); have : v.natAbs + 2 ≤ m := le_max_right _ _; omega
  exact hasse_int_not_same_comp hv hm (hc1.trans hc2.symm) (by omega) (by omega)

/-- The positive end of `SimpleGraph.hasse ℤ` has domination degree $0$. -/
theorem domDegree_hasseIntPosRay_toEnd : GraphEnd.domDegree hasseIntPosRay.toEnd = 0 := by
  rw [GraphEnd.domDegree_def, show {v : ℤ | GraphEnd.DominatedBy hasseIntPosRay.toEnd v} = ∅ from
    Set.eq_empty_of_forall_notMem not_dominatedBy_hasseIntPosRay_toEnd]; simp

/-- `SimpleGraph.hasse ℤ` is an end-faithful spanning tree of itself at any root $o$. -/
theorem isEndFaithful_hasse_int (o : ℤ) : IsEndFaithful (le_refl (hasse ℤ)) o := by
  rw [isEndFaithful_iff]; refine ⟨isTree_hasse_int, fun ω ↦ ?_⟩
  obtain ⟨r₀, hr₀0, hr₀e⟩ : ContainsRootedRayOfEnd (le_refl (hasse ℤ)) o ω := by
    rw [← IsTree.containsRayOfEnd_iff_containsRootedRayOfEnd (le_refl (hasse ℤ)) isTree_hasse_int
      o ω]
    exact ω.ind fun r ↦ ⟨r, rfl⟩
  have hstep : ∀ (r : (hasse ℤ).Ray) (s : ℤ), (s = 1 ∨ s = -1) → r.val 0 = o →
      r.val 1 = o + s → ∀ n : ℕ, r.val n = o + s * n := fun r s hs h0 h1 ↦ by
    have hp : ∀ n : ℕ, r.val n = o + s * n ∧ r.val (n + 1) = o + s * (n + 1) := fun n ↦ by
      induction n with
      | zero => exact ⟨by simpa using h0, by simpa using h1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rcases adj_hasse_int_iff.mp (r.adj (n + 1)) with h2 | h2 <;> rcases hs with rfl | rfl
        · push_cast; omega
        · have := r.injective (show r.val (n + 1 + 1) = r.val n by omega); omega
        · have := r.injective (show r.val (n + 1 + 1) = r.val n by omega); omega
        · push_cast; omega
    exact fun n ↦ (hp n).1
  have hcl : ∀ r : (hasse ℤ).Ray, r.val 0 = o →
      (∀ n : ℕ, r.val n = o + 1 * n) ∨ (∀ n : ℕ, r.val n = o + (-1) * n) := fun r h0 ↦
    (adj_hasse_int_iff.mp (r.adj 0)).elim
      (fun h1 ↦ .inl (hstep r 1 (.inl rfl) h0 (by change r.val 0 + 1 = r.val 1 at h1; omega)))
      (fun h1 ↦ .inr (hstep r (-1) (.inr rfl) h0 (by change r.val 1 + 1 = r.val 0 at h1; omega)))
  have hsep : ∀ r₁ r₂ : (hasse ℤ).Ray, (∀ n : ℕ, r₁.val n = o + 1 * n) →
      (∀ n : ℕ, r₂.val n = o + (-1) * n) → ¬ (hasse ℤ).RayEquiv r₁ r₂ := by
    intro r₁ r₂ h₁ h₂ heq
    obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent (Set.finite_singleton o)
    obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent (Set.finite_singleton o)
    let m := max (max N₁ N₂) 1
    obtain ⟨⟨h1m, hc1⟩, ⟨h2m, hc2⟩⟩ := And.intro
      (hN₁ m ((le_max_left _ _).trans (le_max_left _ _)))
      (heq (Set.finite_singleton o) ▸ hN₂ m ((le_max_right _ _).trans (le_max_left _ _)))
    have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max N₁ N₂) 1
    exact hasse_int_not_same_comp h1m h2m (hc1.trans hc2.symm)
      (by rw [h₁ m, h₂ m]; omega) (by rw [h₁ m, h₂ m]; omega)
  refine ⟨r₀, ⟨hr₀0, hr₀e⟩, fun r ⟨hr0, hre⟩ ↦ ?_⟩
  have heq : (hasse ℤ).RayEquiv r r₀ := Ray.toEnd_eq_iff.mp (hre.trans hr₀e.symm)
  rcases hcl r hr0 with hrp | hrn <;> rcases hcl r₀ hr₀0 with h0p | h0n
  · exact Subtype.ext (funext fun n ↦ (hrp n).trans (h0p n).symm)
  · exact (hsep r r₀ hrp h0n heq).elim
  · exact (hsep r₀ r h0p hrn heq.symm).elim
  · exact Subtype.ext (funext fun n ↦ (hrn n).trans (h0n n).symm)

/-- Negative witness: `SimpleGraph.hasse ℤ` in `completeGraph ℤ` is not end-injective at $0$. -/
theorem not_isEndInjective_hasse_int_le_completeGraph :
    ¬ IsEndInjective (le_top : hasse ℤ ≤ completeGraph ℤ) 0 := by
  intro hinj; let hle : hasse ℤ ≤ completeGraph ℤ := le_top
  have hcomp : (Ray.ofLe hle hasseIntPosRay).toEnd = (Ray.ofLe hle hasseIntNegRay).toEnd := by
    rw [Ray.toEnd_eq_iff]; intro K hK
    obtain ⟨N₁, hN₁⟩ := (Ray.ofLe hle hasseIntPosRay).eventually_mem_endComponent hK
    obtain ⟨N₂, hN₂⟩ := (Ray.ofLe hle hasseIntNegRay).eventually_mem_endComponent hK
    let m := max (max N₁ N₂) 1
    obtain ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩ := And.intro
      (hN₁ m ((le_max_left _ _).trans (le_max_left _ _)))
      (hN₂ m ((le_max_right _ _).trans (le_max_left _ _)))
    have hne : (m : ℤ) ≠ -(m : ℤ) := by have : 1 ≤ m := le_max_right _ _; omega
    exact hc1.symm.trans (((completeGraph ℤ).componentComplMk_eq_of_adj h1 h2 hne).trans hc2)
  have heq := hinj.2 _ hasseIntPosRay hasseIntNegRay rfl rfl rfl hcomp.symm
  have : (1 : ℤ) = -(1 : ℤ) := congrFun (congrArg Subtype.val heq) 1; omega

/-- Negative witness: `SimpleGraph.hasse ℤ` in `completeGraph ℤ` is not end-faithful at $0$. -/
theorem not_isEndFaithful_hasse_int_le_completeGraph :
    ¬ IsEndFaithful (le_top : hasse ℤ ≤ completeGraph ℤ) 0 :=
  fun h ↦ not_isEndInjective_hasse_int_le_completeGraph h.isEndInjective

/-- Every end of the countably infinite complete graph $K_{\mathbb{N}}$ has degree $\aleph_0$. -/
theorem degree_completeGraph_nat (ω : (completeGraph ℕ).GraphEnd) :
    GraphEnd.degree ω = Cardinal.aleph0 := by
  refine le_antisymm ((GraphEnd.degree_le_mk ω).trans (by simp)) ?_
  have hsub := (isOneEnded_iff_nonempty_and_subsingleton.mp isOneEnded_completeGraph_nat).2
  refine GraphEnd.aleph0_le_degree_of_disjoint_nat (fun k ↦ ⟨fun n ↦ Nat.pair k n,
    fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2, fun _ h ↦ by
      have := (Nat.pair_eq_pair.mp h).2; omega⟩) (fun _ ↦ hsub.elim _ _) fun k₁ k₂ hne ↦ ?_
  dsimp only; rw [Set.disjoint_left]
  rintro _ ⟨_, rfl⟩ ⟨_, heq⟩; exact hne (Nat.pair_eq_pair.mp heq.symm).1

/-- Every vertex of $K_{\mathbb{N}}$ dominates every end of $K_{\mathbb{N}}$. -/
theorem dominatedBy_completeGraph_nat (ω : (completeGraph ℕ).GraphEnd) (v : ℕ) :
    GraphEnd.DominatedBy ω v := ω.ind fun r ↦ by
  rw [GraphEnd.dominatedBy_iff_dominatesRay]; refine dominatesRay_of_infinite_adj ?_
  have heq : {n : ℕ | (completeGraph ℕ).Adj v (r.val n)} = {n : ℕ | r.val n = v}ᶜ := by
    ext n; simp [completeGraph, eq_comm]
  exact heq ▸ ((Set.finite_singleton v).preimage r.injective.injOn).infinite_compl

/-- Every end of $K_{\mathbb{N}}$ has domination degree $\aleph_0$. -/
theorem domDegree_completeGraph_nat (ω : (completeGraph ℕ).GraphEnd) :
    GraphEnd.domDegree ω = Cardinal.aleph0 := by
  rw [GraphEnd.domDegree_def, show {v : ℕ | GraphEnd.DominatedBy ω v} = Set.univ from
    Set.eq_univ_of_forall (dominatedBy_completeGraph_nat ω), Cardinal.mk_univ, Cardinal.mk_nat]
end Witnesses

end PaperLib.SimpleGraph
