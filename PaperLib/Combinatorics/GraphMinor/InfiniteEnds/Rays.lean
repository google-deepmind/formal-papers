module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# Rays, Graph Ends, and Quasi-Transitive Actions

Under standard Lean axioms, infrastructure for rays, Halin--Diestel graph ends, end size (thin and
thick ends),
one-endedness, vertex-accessibility, and quasi-transitive isometric group actions on canonical
`SimpleGraph` carriers.

## Main declarations

* `SimpleGraph.IsRay`, `SimpleGraph.Ray`, `SimpleGraph.Ray.injective`, `SimpleGraph.Ray.adj`,
  `SimpleGraph.Ray.connected_induce_range`, `SimpleGraph.Iso.mapRay`,
  `SimpleGraph.Ray.eventually_notMem_of_finite`, `SimpleGraph.Ray.endComponent`,
  `SimpleGraph.Ray.eventually_mem_endComponent`, `SimpleGraph.Ray.endComponent_eq_iff`
* `SimpleGraph.RayEquiv`, `SimpleGraph.raySetoid`, `SimpleGraph.GraphEnd`,
  `SimpleGraph.Ray.toEnd`, `SimpleGraph.GraphEnd.ind`, `SimpleGraph.GraphEnd.endComponent`,
  `SimpleGraph.GraphEnd.eq_iff_endComponent_eq`
* `SimpleGraph.GraphEnd.endSize`, `SimpleGraph.GraphEnd.endSize_le_iff`,
  `SimpleGraph.GraphEnd.le_endSize_of_pairwise_disjoint`, `SimpleGraph.GraphEnd.one_le_endSize`,
  `SimpleGraph.GraphEnd.IsThin`, `SimpleGraph.GraphEnd.IsThick`,
  `SimpleGraph.GraphEnd.not_isThin_iff_isThick`, `SimpleGraph.IsOneEnded`,
  `SimpleGraph.isOneEnded_iff_nonempty_and_subsingleton`, `SimpleGraph.IsVertexAccessible`
* `SimpleGraph.isEmpty_graphEnd_of_finite`, `SimpleGraph.not_isOneEnded_of_finite`,
  `SimpleGraph.isVertexAccessible_of_finite`, `SimpleGraph.isOneEnded_completeGraph_nat`,
  `SimpleGraph.isThick_completeGraph_nat`, `SimpleGraph.not_isRay_bot_nat`,
  `SimpleGraph.hasseIntPosRay`, `SimpleGraph.hasseIntNegRay`,
  `SimpleGraph.not_rayEquiv_hasseIntPosRay_hasseIntNegRay`, `SimpleGraph.not_isOneEnded_hasse_int`
* `SimpleGraph.instIsIsometricActionAut`, `SimpleGraph.IsQuasiTransitiveAction`,
  `SimpleGraph.IsQuasiTransitive`, `SimpleGraph.IsQuasiTransitiveAction.isQuasiTransitive`,
  `SimpleGraph.IsVertexTransitive.isQuasiTransitive`, `SimpleGraph.isQuasiTransitive_of_finite`,
  `SimpleGraph.isVertexTransitive_hasse_int`, `SimpleGraph.isQuasiTransitive_hasse_int`,
  `SimpleGraph.not_isQuasiTransitive_hasse_nat`,
  `SimpleGraph.IsVertexTransitive.connected_of_isOneEnded`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Rays, Halin--Diestel Graph Ends, End Size, and Vertex-Accessibility -/

section RaysAndEnds

variable {V W : Type*}

/-- A sequence $r : \mathbb{N} \to V$ is a *ray* in $G$ if it is injective with consecutive
adjacent vertices. -/
def IsRay (G : SimpleGraph V) (r : ℕ → V) : Prop :=
  Function.Injective r ∧ ∀ n : ℕ, G.Adj (r n) (r (n + 1))

/-- Unfolding characterization of `SimpleGraph.IsRay`. -/
@[simp, grind =] lemma isRay_iff {G : SimpleGraph V} {r : ℕ → V} :
    G.IsRay r ↔ Function.Injective r ∧ ∀ n : ℕ, G.Adj (r n) (r (n + 1)) := Iff.rfl

/-- The subtype of rays in a simple graph $G$. -/
abbrev Ray (G : SimpleGraph V) : Type _ := {r : ℕ → V // G.IsRay r}

/-- The vertex sequence of a ray is injective. -/
theorem Ray.injective {G : SimpleGraph V} (r : G.Ray) : Function.Injective r.val := r.property.1

/-- Consecutive vertices of a ray are adjacent in $G$. -/
theorem Ray.adj {G : SimpleGraph V} (r : G.Ray) (n : ℕ) : G.Adj (r.val n) (r.val (n + 1)) :=
    r.property.2 n

/-- Every ray induces a connected subgraph of $G$ on its range. -/
theorem Ray.connected_induce_range {G : SimpleGraph V} (r : G.Ray) :
    (G.induce (Set.range r.val)).Connected := by
  have h0 : ∀ n : ℕ, (G.induce (Set.range r.val)).Reachable ⟨r.val 0, 0, rfl⟩ ⟨r.val n, n, rfl⟩ :=
    Nat.rec (.refl _) fun n ih ↦ ih.trans (Adj.reachable (r.adj n))
  refine (connected_iff _).mpr ⟨?_, ⟨⟨r.val 0, 0, rfl⟩⟩⟩
  rintro ⟨_, n₁, rfl⟩ ⟨_, n₂, rfl⟩; exact (h0 n₁).symm.trans (h0 n₂)

/-- Transport of a ray along a graph isomorphism. -/
def Iso.mapRay {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : G.Ray) : H.Ray :=
  ⟨e ∘ r.val, e.injective.comp r.injective, fun n ↦ e.map_rel_iff.mpr (r.adj n)⟩

/-- Evaluation of `SimpleGraph.Iso.mapRay` at index `n`. -/
@[simp, grind =] lemma Iso.mapRay_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : G.Ray) (n : ℕ) : (e.mapRay r).val n = e (r.val n) := rfl

/-- Every ray eventually leaves any finite vertex subset $K \subseteq V$. -/
theorem Ray.eventually_notMem_of_finite {G : SimpleGraph V} (r : G.Ray) {K : Set V}
    (hK : K.Finite) : ∃ N : ℕ, ∀ n ≥ N, r.val n ∉ K := by
  obtain ⟨N, hN⟩ := (hK.preimage r.injective.injOn).bddAbove
  exact ⟨N + 1, fun n hn hmem ↦ by have := hN hmem; omega⟩

/-- The unique connected component of $G - K$ containing a tail of the ray $r$, for finite $K$. -/
noncomputable def Ray.endComponent {G : SimpleGraph V} (r : G.Ray) {K : Set V} (hK : K.Finite) :
    G.ComponentCompl K :=
  G.componentComplMk ((r.eventually_notMem_of_finite hK).choose_spec _ le_rfl)

/-- Every ray eventually stays inside its end-component `r.endComponent hK`. -/
theorem Ray.eventually_mem_endComponent {G : SimpleGraph V} (r : G.Ray) {K : Set V}
    (hK : K.Finite) : ∃ N : ℕ, ∀ n ≥ N, r.val n ∈ r.endComponent hK := by
  let N := (r.eventually_notMem_of_finite hK).choose
  have hN : ∀ n ≥ N, r.val n ∉ K := (r.eventually_notMem_of_finite hK).choose_spec
  refine ⟨N, fun n hn ↦ ⟨hN n hn, ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (G.componentComplMk_eq_of_adj (hN _ (by omega)) (hN _ (by omega))
      (r.adj (N + d)).symm).trans (ih (Nat.le_add_right N d))

/-- `r.endComponent hK = C` iff a tail of $r$ lies in $C$. -/
theorem Ray.endComponent_eq_iff {G : SimpleGraph V} (r : G.Ray) {K : Set V} (hK : K.Finite)
    {C : G.ComponentCompl K} : r.endComponent hK = C ↔ ∃ N : ℕ, ∀ n ≥ N, r.val n ∈ C := by
  refine ⟨fun h ↦ h ▸ r.eventually_mem_endComponent hK, fun ⟨N₁, hN₁⟩ ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK
  exact ((hN₂ (max N₁ N₂) (le_max_right _ _)).choose_spec.symm).trans
    (hN₁ (max N₁ N₂) (le_max_left _ _)).choose_spec

/-- Two rays are *end-equivalent* if no finite vertex set separates their tails. -/
def RayEquiv (G : SimpleGraph V) (r₁ r₂ : G.Ray) : Prop :=
  ∀ ⦃K : Set V⦄ (hK : K.Finite), r₁.endComponent hK = r₂.endComponent hK

/-- Unfolding characterization of `SimpleGraph.RayEquiv`. -/
@[simp, grind =] lemma rayEquiv_iff {G : SimpleGraph V} {r₁ r₂ : G.Ray} :
    G.RayEquiv r₁ r₂ ↔
      ∀ ⦃K : Set V⦄ (hK : K.Finite), r₁.endComponent hK = r₂.endComponent hK := Iff.rfl

/-- Reflexivity of ray equivalence. -/
@[refl] theorem RayEquiv.refl {G : SimpleGraph V} (r : G.Ray) : G.RayEquiv r r := fun _ _ ↦ rfl

/-- Symmetry of ray equivalence. -/
@[symm] theorem RayEquiv.symm {G : SimpleGraph V} {r₁ r₂ : G.Ray} (h : G.RayEquiv r₁ r₂) :
    G.RayEquiv r₂ r₁ := fun _ hK ↦ (h hK).symm

/-- Transitivity of ray equivalence. -/
@[trans] theorem RayEquiv.trans {G : SimpleGraph V} {r₁ r₂ r₃ : G.Ray} (h₁ : G.RayEquiv r₁ r₂)
    (h₂ : G.RayEquiv r₂ r₃) : G.RayEquiv r₁ r₃ := fun _ hK ↦ (h₁ hK).trans (h₂ hK)

/-- The setoid of rays in $G$ modulo `SimpleGraph.RayEquiv`. -/
def raySetoid (G : SimpleGraph V) : Setoid G.Ray :=
  ⟨G.RayEquiv, ⟨RayEquiv.refl, RayEquiv.symm, RayEquiv.trans⟩⟩

/-- Halin--Diestel *graph ends* of $G$, defined as `Quotient (raySetoid G)`. -/
def GraphEnd (G : SimpleGraph V) : Type _ := Quotient (raySetoid G)

/-- The graph end represented by a ray $r$. -/
def Ray.toEnd {G : SimpleGraph V} (r : G.Ray) : G.GraphEnd := Quotient.mk (raySetoid G) r

/-- Two rays represent the same graph end iff they are end-equivalent. -/
@[simp, grind =] lemma Ray.toEnd_eq_iff {G : SimpleGraph V} {r₁ r₂ : G.Ray} :
    r₁.toEnd = r₂.toEnd ↔ G.RayEquiv r₁ r₂ := Quotient.eq (r := raySetoid G)

/-- Induction principle on `SimpleGraph.GraphEnd`. -/
@[elab_as_elim] theorem GraphEnd.ind {G : SimpleGraph V} {motive : G.GraphEnd → Prop}
    (h : ∀ r : G.Ray, motive r.toEnd) (ω : G.GraphEnd) : motive ω := Quotient.ind h ω

/-- The connected component of $G - K$ in which an end $\omega$ lives, for finite $K$. -/
noncomputable def GraphEnd.endComponent {G : SimpleGraph V} (ω : G.GraphEnd) {K : Set V}
    (hK : K.Finite) : G.ComponentCompl K :=
  Quotient.liftOn ω (fun r ↦ r.endComponent hK) (fun _ _ h ↦ h hK)

/-- Evaluation of `SimpleGraph.GraphEnd.endComponent` on a ray end `r.toEnd`. -/
@[simp, grind =] lemma GraphEnd.endComponent_toEnd {G : SimpleGraph V} (r : G.Ray) {K : Set V}
    (hK : K.Finite) : r.toEnd.endComponent hK = r.endComponent hK := rfl

/-- Two ends coincide iff they live in the same component of $G - K$ for every finite $K$. -/
theorem GraphEnd.eq_iff_endComponent_eq {G : SimpleGraph V} {ω₁ ω₂ : G.GraphEnd} :
    ω₁ = ω₂ ↔ ∀ ⦃K : Set V⦄ (hK : K.Finite), ω₁.endComponent hK = ω₂.endComponent hK := by
  induction ω₁ using GraphEnd.ind with
  | h r₁ => induction ω₂ using GraphEnd.ind with | h r₂ => exact Ray.toEnd_eq_iff

/-- The *end size* $\mathrm{size}(\omega) \in \mathbb{N}_\infty$: the supremum of cardinalities of
families of pairwise vertex-disjoint rays in $\omega$. -/
noncomputable def GraphEnd.endSize {G : SimpleGraph V} (ω : G.GraphEnd) : ℕ∞ :=
  sSup {c : ℕ∞ | ∃ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) ∧
    R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) ∧ R.encard = c}

/-- Definitional expansion of `SimpleGraph.GraphEnd.endSize`. -/
lemma GraphEnd.endSize_def {G : SimpleGraph V} (ω : G.GraphEnd) :
    ω.endSize = sSup {c : ℕ∞ | ∃ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) ∧
      R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) ∧ R.encard = c} := rfl

/-- Characterization of upper bounds on `SimpleGraph.GraphEnd.endSize`. -/
theorem GraphEnd.endSize_le_iff {G : SimpleGraph V} {ω : G.GraphEnd} {b : ℕ∞} :
    ω.endSize ≤ b ↔ ∀ R : Set G.Ray, (∀ r ∈ R, r.toEnd = ω) →
      R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) → R.encard ≤ b := by
  rw [GraphEnd.endSize_def, sSup_le_iff]
  exact ⟨fun h R hm hd ↦ h R.encard ⟨R, hm, hd, rfl⟩, fun h _ ⟨R, hm, hd, hc⟩ ↦ hc ▸ h R hm hd⟩

/-- Lower bound on `SimpleGraph.GraphEnd.endSize` from a family of pairwise disjoint rays. -/
theorem GraphEnd.le_endSize_of_pairwise_disjoint {G : SimpleGraph V} {ω : G.GraphEnd}
    {R : Set G.Ray} (hmem : ∀ r ∈ R, r.toEnd = ω)
    (hdisj : R.Pairwise (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val))) :
    R.encard ≤ ω.endSize := le_sSup ⟨R, hmem, hdisj, rfl⟩

/-- Every graph end has size at least $1$. -/
theorem GraphEnd.one_le_endSize {G : SimpleGraph V} (ω : G.GraphEnd) : 1 ≤ ω.endSize := by
  induction ω using GraphEnd.ind with
  | h r =>
    simpa using GraphEnd.le_endSize_of_pairwise_disjoint (R := {r})
      (fun _ hr ↦ congrArg Ray.toEnd (Set.mem_singleton_iff.mp hr)) (Set.pairwise_singleton _ _)

/-- A graph end $\omega$ is *thin* if `ω.endSize ≠ ⊤`. -/
def GraphEnd.IsThin {G : SimpleGraph V} (ω : G.GraphEnd) : Prop := ω.endSize ≠ ⊤

/-- Unfolding characterization of `SimpleGraph.GraphEnd.IsThin`. -/
@[simp, grind =] lemma GraphEnd.isThin_iff {G : SimpleGraph V} {ω : G.GraphEnd} :
    ω.IsThin ↔ ω.endSize ≠ ⊤ := Iff.rfl

/-- A graph end $\omega$ is *thick* if `ω.endSize = ⊤`. -/
def GraphEnd.IsThick {G : SimpleGraph V} (ω : G.GraphEnd) : Prop := ω.endSize = ⊤

/-- Unfolding characterization of `SimpleGraph.GraphEnd.IsThick`. -/
@[simp, grind =] lemma GraphEnd.isThick_iff {G : SimpleGraph V} {ω : G.GraphEnd} :
    ω.IsThick ↔ ω.endSize = ⊤ := Iff.rfl

/-- An end fails to be thin iff it is thick. -/
theorem GraphEnd.not_isThin_iff_isThick {G : SimpleGraph V} {ω : G.GraphEnd} :
    ¬ ω.IsThin ↔ ω.IsThick := not_not

/-- A simple graph $G$ is *one-ended* if it has a unique graph end. -/
def IsOneEnded (G : SimpleGraph V) : Prop := Nonempty (Unique G.GraphEnd)

/-- Unfolding characterization of `SimpleGraph.IsOneEnded`. -/
@[simp, grind =] lemma isOneEnded_iff {G : SimpleGraph V} :
    G.IsOneEnded ↔ Nonempty (Unique G.GraphEnd) := Iff.rfl

/-- `G` is one-ended iff `G.GraphEnd` is both nonempty and subsingleton. -/
theorem isOneEnded_iff_nonempty_and_subsingleton {G : SimpleGraph V} :
    G.IsOneEnded ↔ Nonempty G.GraphEnd ∧ Subsingleton G.GraphEnd :=
  ⟨fun ⟨u⟩ ↦ ⟨⟨u.default⟩, u.instSubsingleton⟩, fun ⟨⟨ω⟩, hsub⟩ ↦ ⟨⟨⟨ω⟩, fun _ ↦ hsub.elim _ _⟩⟩⟩

/-- A simple graph $G$ is *vertex-accessible* if some $k \in \mathbb{N}$ bounds the size of a
finite vertex cut separating every pair of distinct ends. -/
def IsVertexAccessible (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, ∀ ⦃ω₁ ω₂ : G.GraphEnd⦄, ω₁ ≠ ω₂ →
    ∃ (K : Set V) (hK : K.Finite), K.ncard ≤ k ∧ ω₁.endComponent hK ≠ ω₂.endComponent hK

/-- Unfolding characterization of `SimpleGraph.IsVertexAccessible`. -/
@[simp, grind =] lemma isVertexAccessible_iff {G : SimpleGraph V} :
    G.IsVertexAccessible ↔ ∃ k : ℕ, ∀ ⦃ω₁ ω₂ : G.GraphEnd⦄, ω₁ ≠ ω₂ →
      ∃ (K : Set V) (hK : K.Finite),
        K.ncard ≤ k ∧ ω₁.endComponent hK ≠ ω₂.endComponent hK := Iff.rfl

/-- No simple graph on a finite vertex type admits a ray, so its end space is empty. -/
theorem isEmpty_graphEnd_of_finite [Finite V] (G : SimpleGraph V) : IsEmpty G.GraphEnd :=
  ⟨fun ω ↦ ω.ind fun r ↦ by
    have : Finite ℕ := Finite.of_injective r.val r.injective; exact not_finite ℕ⟩

/-- No simple graph on a finite vertex type is one-ended. -/
theorem not_isOneEnded_of_finite [Finite V] (G : SimpleGraph V) : ¬ G.IsOneEnded :=
  fun ⟨u⟩ ↦ (isEmpty_graphEnd_of_finite G).false u.default

/-- Every simple graph on a finite vertex type is vacuously vertex-accessible. -/
theorem isVertexAccessible_of_finite [Finite V] (G : SimpleGraph V) : G.IsVertexAccessible :=
  ⟨0, fun ω _ _ ↦ ((isEmpty_graphEnd_of_finite G).false ω).elim⟩

/-- Positive one-ended witness: the countably infinite complete graph $K_{\mathbb{N}}$ is
one-ended. -/
theorem isOneEnded_completeGraph_nat : (completeGraph ℕ).IsOneEnded := by
  rw [isOneEnded_iff_nonempty_and_subsingleton]
  refine ⟨⟨Ray.toEnd ⟨id, Function.injective_id, fun n ↦ by simp⟩⟩, ⟨fun ω₁ ω₂ ↦ ?_⟩⟩
  induction ω₁ using GraphEnd.ind with
  | h r₁ =>
    induction ω₂ using GraphEnd.ind with
    | h r₂ =>
      rw [Ray.toEnd_eq_iff]; intro K hK
      obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK
      obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK
      obtain ⟨h1, hc1⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      obtain ⟨h2, hc2⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
      rcases eq_or_ne (r₁.val (max N₁ N₂)) (r₂.val (max N₁ N₂)) with heq | hne
      · exact hc1.symm.trans ((by simp [heq] : (completeGraph ℕ).componentComplMk h1 =
          (completeGraph ℕ).componentComplMk h2).trans hc2)
      · exact hc1.symm.trans (((completeGraph ℕ).componentComplMk_eq_of_adj h1 h2 hne).trans hc2)

/-- Positive thick-end witness: every end of $K_{\mathbb{N}}$ is thick. -/
theorem isThick_completeGraph_nat (ω : (completeGraph ℕ).GraphEnd) : ω.IsThick := by
  have hsub := (isOneEnded_iff_nonempty_and_subsingleton.mp isOneEnded_completeGraph_nat).2
  let f : ℕ → (completeGraph ℕ).Ray := fun k ↦
    ⟨fun n ↦ Nat.pair k n, fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2,
      fun _ h ↦ by have := (Nat.pair_eq_pair.mp h).2; omega⟩
  have hfinj : Function.Injective f := fun k₁ k₂ h ↦
    (Nat.pair_eq_pair.mp (show Nat.pair k₁ 0 = Nat.pair k₂ 0 from
      congrFun (congrArg Subtype.val h) 0)).1
  have hdisj : (Set.range f).Pairwise
      (fun r₁ r₂ ↦ Disjoint (Set.range r₁.val) (Set.range r₂.val)) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne; rw [Set.disjoint_left]
    rintro _ ⟨n₁, rfl⟩ ⟨n₂, heq⟩; exact hne (congrArg f (Nat.pair_eq_pair.mp heq.symm).1)
  have hle := GraphEnd.le_endSize_of_pairwise_disjoint (ω := ω) (R := Set.range f)
    (fun _ _ ↦ hsub.elim _ _) hdisj
  rw [(Set.infinite_range_of_injective hfinj).encard_eq] at hle; exact top_unique hle

/-- Negative ray witness: the identity sequence is not a ray in the edgeless graph on `ℕ`. -/
theorem not_isRay_bot_nat : ¬ (⊥ : SimpleGraph ℕ).IsRay id :=
  fun h ↦ h.2 0

/-- The rightward ray $n \mapsto (n : \mathbb{Z})$ in `SimpleGraph.hasse ℤ`. -/
def hasseIntPosRay : (hasse ℤ).Ray :=
  ⟨fun n ↦ (n : ℤ), fun _ _ h ↦ Nat.cast_injective h,
    fun n ↦ adj_hasse_int_iff.mpr (.inl (Nat.cast_succ n).symm)⟩

/-- The leftward ray $n \mapsto -(n : \mathbb{Z})$ in `SimpleGraph.hasse ℤ`. -/
def hasseIntNegRay : (hasse ℤ).Ray :=
  ⟨fun n ↦ -(n : ℤ), fun _ _ h ↦ Nat.cast_injective (neg_injective h),
    fun n ↦ adj_hasse_int_iff.mpr (.inr ((congrArg (· + 1) ((congrArg Neg.neg
      (Nat.cast_succ n)).trans (neg_add (n : ℤ) 1))).trans (neg_add_cancel_right (-(n : ℤ)) 1)))⟩

/-- Negative ray-equivalence witness: the positive and negative rays of `SimpleGraph.hasse ℤ` are
separated by `{0}` and hence not end-equivalent. -/
theorem not_rayEquiv_hasseIntPosRay_hasseIntNegRay :
    ¬ (hasse ℤ).RayEquiv hasseIntPosRay hasseIntNegRay := by
  intro heq
  have hcomp := heq (Set.finite_singleton (0 : ℤ))
  obtain ⟨N₁, hN₁⟩ := hasseIntPosRay.eventually_mem_endComponent (Set.finite_singleton (0 : ℤ))
  obtain ⟨N₂, hN₂⟩ := hasseIntNegRay.eventually_mem_endComponent (Set.finite_singleton (0 : ℤ))
  let m := max (max N₁ N₂) 1
  obtain ⟨_, hc1⟩ := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨_, hc2⟩ := hcomp ▸ hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans hc2.symm)
  have hm : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max N₁ N₂) 1
  let ι : (hasse ℤ).induce ({(0 : ℤ)}ᶜ) →g hasse ℤ := { toFun := Subtype.val, map_rel' := id }
  have hzero := (p.map ι).mem_support_hasse_of_min_le_of_le_max (z := (0 : ℤ))
    (by change min (m : ℤ) (-(m : ℤ)) ≤ 0; omega) (by change 0 ≤ max (m : ℤ) (-(m : ℤ)); omega)
  rw [Walk.support_map] at hzero
  obtain ⟨⟨z, hz⟩, -, rfl⟩ := List.mem_map.mp hzero; exact hz rfl

/-- `SimpleGraph.hasse ℤ` is not one-ended (its positive and negative rays are separated by
$\{0\}$). -/
theorem not_isOneEnded_hasse_int : ¬ (hasse ℤ).IsOneEnded := by
  intro hone
  have hsub := (isOneEnded_iff_nonempty_and_subsingleton.mp hone).2
  exact not_rayEquiv_hasseIntPosRay_hasseIntNegRay
    (Ray.toEnd_eq_iff.mp (hsub.elim hasseIntPosRay.toEnd hasseIntNegRay.toEnd))

end RaysAndEnds

/-! ### 2. Quasi-Transitive Group Actions and Graphs -/

section QuasiTransitive

variable {V : Type*}

/-- The automorphism group `G ≃g G` acts isometrically on `G` via `RelIso.applyMulAction`. -/
instance instIsIsometricActionAut (G : SimpleGraph V) : G.IsIsometricAction (G ≃g G) :=
  ⟨fun f ↦ f.map_rel_iff⟩

/-- A group $\Gamma$ acts *quasi-transitively* on $G$ if the action is isometric with finitely many
vertex orbits. -/
def IsQuasiTransitiveAction (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V] : Prop :=
  Finite (MulAction.orbitRel.Quotient Γ V) ∧ G.IsIsometricAction Γ

/-- Unfolding characterization of `SimpleGraph.IsQuasiTransitiveAction`. -/
@[simp, grind =] lemma isQuasiTransitiveAction_iff {G : SimpleGraph V} {Γ : Type*}
    [Group Γ] [MulAction Γ V] :
    G.IsQuasiTransitiveAction Γ ↔
      Finite (MulAction.orbitRel.Quotient Γ V) ∧ G.IsIsometricAction Γ := Iff.rfl

/-- A simple graph $G$ is *quasi-transitive* if `G ≃g G` acts with finitely many vertex orbits. -/
def IsQuasiTransitive (G : SimpleGraph V) : Prop :=
  Finite (MulAction.orbitRel.Quotient (G ≃g G) V)

/-- Unfolding characterization of `SimpleGraph.IsQuasiTransitive`. -/
@[simp, grind =] lemma isQuasiTransitive_iff {G : SimpleGraph V} :
    G.IsQuasiTransitive ↔ Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := Iff.rfl

/-- Any graph admitting a quasi-transitive isometric action is quasi-transitive. -/
theorem IsQuasiTransitiveAction.isQuasiTransitive {G : SimpleGraph V} {Γ : Type*}
    [Group Γ] [MulAction Γ V] (h : G.IsQuasiTransitiveAction Γ) : G.IsQuasiTransitive := by
  have : Finite (MulAction.orbitRel.Quotient Γ V) := h.1
  have : G.IsIsometricAction Γ := h.2
  let q : MulAction.orbitRel.Quotient Γ V → MulAction.orbitRel.Quotient (G ≃g G) V :=
    Quotient.lift (fun v ↦ Quotient.mk _ v) fun _ _ ⟨g, hg⟩ ↦ Quotient.sound ⟨G.mulActionIso g, hg⟩
  exact Finite.of_surjective q (Quotient.ind fun v ↦ ⟨Quotient.mk _ v, rfl⟩)

/-- Every vertex-transitive graph is quasi-transitive. -/
theorem IsVertexTransitive.isQuasiTransitive {G : SimpleGraph V} (hvt : G.IsVertexTransitive) :
    G.IsQuasiTransitive := by
  have : Subsingleton (MulAction.orbitRel.Quotient (G ≃g G) V) :=
    ⟨Quotient.ind₂ fun u v ↦
      let ⟨f, hf⟩ := isVertexTransitive_iff.mp hvt v u
      Quotient.sound ⟨f, hf⟩⟩
  exact Finite.of_subsingleton

/-- Every simple graph on a finite vertex type is quasi-transitive. -/
theorem isQuasiTransitive_of_finite [Finite V] (G : SimpleGraph V) : G.IsQuasiTransitive :=
  Quotient.finite _

/-- The bi-infinite path `SimpleGraph.hasse ℤ` is vertex-transitive via integer translations. -/
theorem isVertexTransitive_hasse_int : (hasse ℤ).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun u v ↦
    ⟨{ toEquiv := Equiv.addRight (v - u)
       map_rel_iff' := fun {a b} ↦ by
         change (hasse ℤ).Adj (a + (v - u)) (b + (v - u)) ↔ (hasse ℤ).Adj a b
         rw [adj_hasse_int_iff, adj_hasse_int_iff]; omega },
      by change u + (v - u) = v; omega⟩

/-- The bi-infinite path `SimpleGraph.hasse ℤ` is quasi-transitive. -/
theorem isQuasiTransitive_hasse_int : (hasse ℤ).IsQuasiTransitive :=
  isVertexTransitive_hasse_int.isQuasiTransitive

private lemma adj_hasse_nat_iff {m n : ℕ} : (hasse ℕ).Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  simp only [hasse_adj, covBy_iff_lt_and_eq_or_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hc⟩ ↦ .inl (by have := hc (m + 1) (by omega) (by omega); omega))
      (fun ⟨_, hc⟩ ↦ .inr (by have := hc (n + 1) (by omega) (by omega); omega)),
    fun h ↦ h.elim (fun heq ↦ .inl ⟨by omega, fun _ _ _ ↦ by omega⟩)
      (fun heq ↦ .inr ⟨by omega, fun _ _ _ ↦ by omega⟩)⟩

/-- Negative witness: the one-way ray `SimpleGraph.hasse ℕ` is not quasi-transitive. -/
theorem not_isQuasiTransitive_hasse_nat : ¬ (hasse ℕ).IsQuasiTransitive := by
  have hfix : ∀ (f : hasse ℕ ≃g hasse ℕ) (n : ℕ), f n = n := fun f ↦ by
    have h0 : f 0 = 0 := by
      by_contra hne; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have ha1 := f.symm.map_rel_iff.mpr (adj_hasse_nat_iff.mpr (.inr hk.symm))
      have ha2 := f.symm.map_rel_iff.mpr
        (adj_hasse_nat_iff.mpr (.inl (by omega)) : (hasse ℕ).Adj (f 0) (k + 2))
      rw [f.symm_apply_apply] at ha1 ha2
      have h1 : f.symm k = 1 := by rcases adj_hasse_nat_iff.mp ha1 with h | h <;> omega
      have h2 : f.symm (k + 2) = 1 := by rcases adj_hasse_nat_iff.mp ha2 with h | h <;> omega
      have := f.symm.injective (h1.trans h2.symm); omega
    have hpair : ∀ n : ℕ, f n = n ∧ f (n + 1) = n + 1 := fun n ↦ by
      induction n with
      | zero =>
        refine ⟨h0, ?_⟩
        have h := f.map_rel_iff.mpr (adj_hasse_nat_iff.mpr (.inl rfl) : (hasse ℕ).Adj 0 1)
        rw [h0] at h; change f 1 = 1; rcases adj_hasse_nat_iff.mp h with h | h <;> omega
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have h := f.map_rel_iff.mpr
          (adj_hasse_nat_iff.mpr (.inl rfl) : (hasse ℕ).Adj (n + 1) (n + 2))
        rw [ih.2] at h; rcases adj_hasse_nat_iff.mp h with h | h
        · exact h.symm
        · have heq : n + 2 = n := f.injective (by rw [ih.1]; omega); omega
    exact fun n ↦ (hpair n).1
  intro hqt
  have : Finite (MulAction.orbitRel.Quotient (hasse ℕ ≃g hasse ℕ) ℕ) := hqt
  have : Finite ℕ := Finite.of_injective (Quotient.mk (MulAction.orbitRel (hasse ℕ ≃g hasse ℕ) ℕ))
    fun m n h ↦ by
      obtain ⟨f, hf⟩ := Quotient.exact h
      change f n = m at hf; rw [hfix f n] at hf; exact hf.symm
  exact not_finite ℕ

/-- Every vertex-transitive one-ended simple graph is connected. -/
theorem IsVertexTransitive.connected_of_isOneEnded {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hone : G.IsOneEnded) : G.Connected := by
  obtain ⟨u⟩ := hone
  let ω₀ : G.GraphEnd := u.default
  induction ω₀ using GraphEnd.ind with
  | h r₀ =>
    have ray_reach : ∀ (r : G.Ray) (n : ℕ), G.Reachable (r.val 0) (r.val n) := fun r ↦
      Nat.rec (.refl _) fun n ih ↦ ih.trans (r.adj n).reachable
    refine (connected_iff _).mpr ⟨?_, ⟨r₀.val 0⟩⟩
    suffices hall : ∀ v : V, G.Reachable (r₀.val 0) v from fun v₁ v₂ ↦ (hall v₁).symm.trans
        (hall v₂)
    intro v; obtain ⟨f, hf⟩ := isVertexTransitive_iff.mp hvt (r₀.val 0) v
    have heq_ray : G.RayEquiv r₀ (f.mapRay r₀) :=
      Ray.toEnd_eq_iff.mp ((u.eq_default r₀.toEnd).trans (u.eq_default (f.mapRay r₀).toEnd).symm)
    obtain ⟨N₁, hN₁⟩ := r₀.eventually_mem_endComponent Set.finite_empty
    obtain ⟨N₂, hN₂⟩ := (f.mapRay r₀).eventually_mem_endComponent Set.finite_empty
    obtain ⟨_, hc₁⟩ := hN₁ N₁ le_rfl; obtain ⟨_, hc₂⟩ := heq_ray Set.finite_empty ▸ hN₂ N₂ le_rfl
    obtain ⟨p⟩ := ConnectedComponent.exact (hc₁.trans hc₂.symm)
    have hmid : G.Reachable (r₀.val N₁) ((f.mapRay r₀).val N₂) :=
      (p.map (Embedding.induce (∅ : Set V)ᶜ).toHom).reachable
    exact (ray_reach r₀ N₁).trans (hmid.trans (hf ▸ (ray_reach (f.mapRay r₀) N₂).symm))

end QuasiTransitive

end SimpleGraph
