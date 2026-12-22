module

public import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.Ends

/-!
# Order Trees, $T$-Graphs

Under standard Lean axioms, infrastructure for order trees, Hausdorff order trees,
Brochet--Diestel $T$-graphs,
finite adhesion, Kurkofka--Pitz structural properties (K1)--(K4), the canonical bijection between
ends and high-rays, vertex dominators of ends, countable combined degree, and spanning-tree exits.

## Main declarations

* `PaperLib.OrderTree.IsOrderTree`, `PaperLib.OrderTree.IsSucc`, `PaperLib.OrderTree.IsLimit`,
  `PaperLib.OrderTree.pred`, `PaperLib.OrderTree.IsChild`, `PaperLib.OrderTree.IsHighRay`,
  `PaperLib.OrderTree.IsTop`, `PaperLib.OrderTree.IsHausdorff`,
  `PaperLib.OrderTree.existsUnique_child_le_of_lt`,
  `PaperLib.OrderTree.exists_isTop_le_of_subset_Iio`, `PaperLib.OrderTree.isOrderTree_subtype`,
  `PaperLib.OrderTree.isHausdorff_subtype`.
* `PaperLib.SimpleGraph.setVertexBoundary`, `PaperLib.SimpleGraph.IsTGraph`,
  `PaperLib.SimpleGraph.HasFiniteAdhesion`, `PaperLib.SimpleGraph.IsTGraph.connected_induce_Icc`,
  `PaperLib.SimpleGraph.IsTGraph.connected_induce_Ici`,
  `PaperLib.SimpleGraph.IsTGraph.existsUnique_isLeast_of_connected`,
  `PaperLib.SimpleGraph.IsTGraph.vertexBoundary_Ici_subset_Iio`,
  `PaperLib.SimpleGraph.IsTGraph.countable_of_isChain`.
* `PaperLib.SimpleGraph.IsTGraph.rayMinSeq`, `PaperLib.SimpleGraph.IsTGraph.rayHighRay`,
  `PaperLib.SimpleGraph.IsTGraph.eventually_mem_Ici_iff_mem_rayHighRay`,
  `PaperLib.SimpleGraph.IsTGraph.rayEquiv_iff_rayHighRay_eq`,
  `PaperLib.SimpleGraph.IsTGraph.rayHighRay_eq_iff_cofinal`,
  `PaperLib.SimpleGraph.IsTGraph.exists_ray_rayHighRay_eq`,
  `PaperLib.SimpleGraph.IsTGraph.endHighRay`, `PaperLib.SimpleGraph.IsTGraph.endOfHighRay`,
  `PaperLib.SimpleGraph.IsTGraph.endComponent_vertexBoundary_Ici_eq_Ici`,
  `PaperLib.SimpleGraph.IsTGraph.degree_le_aleph0`.
-/

public section

universe u

/-! ### 1. Order Trees -/

namespace PaperLib.OrderTree

/-- An *order tree* is a poset with root $\bot$ in which every `Set.Iic t` is a well-ordered
chain. -/
class IsOrderTree (T : Type*) [PartialOrder T] [OrderBot T] : Prop where
  /-- Every down-closure `Set.Iic t` is a chain. -/
  isChain_Iic : ∀ t : T, IsChain (· ≤ ·) (Set.Iic t)
  /-- Every down-closure `Set.Iic t` is well-founded under `<`. -/
  isWF_Iic : ∀ t : T, (Set.Iic t).IsWF

/-- Every well-founded linear order with a bottom element is an order tree. -/
theorem isOrderTree_of_linearOrder {α : Type*} [LinearOrder α] [OrderBot α] [WellFoundedLT α] :
    IsOrderTree α where
  isChain_Iic _ _ _ _ _ _ := le_total _ _
  isWF_Iic _ := (Set.isWF_univ_iff.mpr inferInstance).mono (Set.subset_univ _)

section NoBot
variable {T : Type*} [PartialOrder T]
/-- A node $t$ is a *successor* if `Set.Iio t` has a greatest element. -/
def IsSucc (t : T) : Prop := ∃ p : T, IsGreatest (Set.Iio t) p

lemma isSucc_iff {t : T} :
    IsSucc t ↔ ∃ p : T, IsGreatest (Set.Iio t) p := Iff.rfl

/-- A node $t$ is a *limit* if it is not a successor. -/
def IsLimit (t : T) : Prop := ¬ IsSucc t

lemma isLimit_iff {t : T} : IsLimit t ↔ ¬ IsSucc t := Iff.rfl

/-- The immediate predecessor of a successor node $t$. -/
noncomputable def pred {t : T} (ht : IsSucc t) : T := ht.choose

theorem pred_isGreatest {t : T} (ht : IsSucc t) : IsGreatest (Set.Iio t) (pred ht) := ht.choose_spec

theorem pred_lt {t : T} (ht : IsSucc t) : pred ht < t := ht.choose_spec.1

theorem pred_le {t : T} (ht : IsSucc t) : pred ht ≤ t := (pred_lt ht).le

theorem le_pred_iff_lt {t : T} (ht : IsSucc t) {x : T} : x ≤ pred ht ↔ x < t :=
  ⟨fun h ↦ h.trans_lt (pred_lt ht), fun h ↦ ht.choose_spec.2 h⟩

theorem pred_covBy {t : T} (ht : IsSucc t) : pred ht ⋖ t :=
  ⟨pred_lt ht, fun _ h1 h2 ↦ h1.not_ge ((le_pred_iff_lt ht).mpr h2)⟩

theorem pred_eq_of_covBy {t p : T} (ht : IsSucc t) (hcov : p ⋖ t) : pred ht = p :=
  ((le_pred_iff_lt ht).mpr hcov.lt).eq_or_lt.elim Eq.symm fun hlt ↦ (hcov.2 hlt (pred_lt ht)).elim

/-- A node $s$ is a *child* of $v$ if $s$ is a successor with immediate predecessor $v$. -/
def IsChild (v s : T) : Prop := ∃ hs : IsSucc s, pred hs = v

lemma isChild_def (v s : T) : IsChild v s = ∃ hs : IsSucc s, pred hs = v := by rfl

/-- A *high-ray* of $T$ is a nonempty down-closed chain without a maximum. -/
def IsHighRay (ρ : Set T) : Prop :=
  ρ.Nonempty ∧ IsLowerSet ρ ∧ IsChain (· ≤ ·) ρ ∧ ∀ x ∈ ρ, ∃ y ∈ ρ, x < y

lemma isHighRay_iff {ρ : Set T} :
    IsHighRay ρ ↔ ρ.Nonempty ∧ IsLowerSet ρ ∧ IsChain (· ≤ ·) ρ ∧ ∀ x ∈ ρ, ∃ y ∈ ρ, x < y :=
  Iff.rfl

/-- A node $t$ is a *top* of a high-ray $\rho$ if $t \notin \rho$ and `Set.Iio t = ρ`. -/
def IsTop (ρ : Set T) (t : T) : Prop := t ∉ ρ ∧ Set.Iio t = ρ

lemma isTop_iff {ρ : Set T} {t : T} : IsTop ρ t ↔ t ∉ ρ ∧ Set.Iio t = ρ := Iff.rfl

theorem IsTop.isLimit {ρ : Set T} {t : T} (hρ : IsHighRay ρ) (ht : IsTop ρ t) : IsLimit t :=
  fun hs ↦ let ⟨_, hy, hpy⟩ := hρ.2.2.2 _ (ht.2.subset (pred_lt hs))
    hpy.not_ge ((le_pred_iff_lt hs).mpr (ht.2.symm.subset hy))
end NoBot

/-- An order tree is *Hausdorff* if every high-ray has at most one top. -/
def IsHausdorff (T : Type*) [PartialOrder T] : Prop :=
  ∀ ρ : Set T, IsHighRay ρ → Set.Subsingleton {t : T | IsTop ρ t}

lemma isHausdorff_iff {T : Type*} [PartialOrder T] :
    IsHausdorff T ↔ ∀ ρ : Set T, IsHighRay ρ → Set.Subsingleton {t : T | IsTop ρ t} := Iff.rfl

section WithBot
variable {T : Type*} [PartialOrder T] [OrderBot T]
theorem isLimit_bot : IsLimit (⊥ : T) := fun ⟨_, hp, _⟩ ↦ not_lt_bot hp

theorem isSucc_ne_bot {t : T} (ht : IsSucc t) : t ≠ ⊥ := fun h ↦ isLimit_bot (h ▸ ht)

theorem IsHighRay.bot_mem {ρ : Set T} (hρ : IsHighRay ρ) : (⊥ : T) ∈ ρ :=
  let ⟨_, hx⟩ := hρ.1; hρ.2.1 bot_le hx

theorem IsTop.ne_bot {ρ : Set T} {t : T} (hρ : IsHighRay ρ) (ht : IsTop ρ t) : t ≠ ⊥ :=
  (ht.2.symm.subset hρ.bot_mem : (⊥ : T) < t).ne'

section Props
variable [IsOrderTree T]
/-- Any two elements below a common upper bound in an order tree are comparable. -/
theorem IsOrderTree.le_or_le_of_le {a b t : T} (ha : a ≤ t) (hb : b ≤ t) : a ≤ b ∨ b ≤ a :=
  (eq_or_ne a b).elim (fun h ↦ .inl h.le) (IsOrderTree.isChain_Iic t ha hb)

theorem IsOrderTree.isChain_Iio (t : T) : IsChain (· ≤ ·) (Set.Iio t) :=
  (IsOrderTree.isChain_Iic t).mono Set.Iio_subset_Iic_self

/-- The strict order on an order tree is well-founded. -/
theorem IsOrderTree.wellFounded_lt : WellFounded ((· < ·) : T → T → Prop) :=
  WellFounded.wellFounded_iff_has_min.mpr fun S ⟨t, ht⟩ ↦
    let ⟨m, hmS, hmin⟩ :=
      (IsOrderTree.isWF_Iic t).has_min {x : Set.Iic t | x.val ∈ S} ⟨⟨t, le_rfl⟩, ht⟩
    ⟨m.val, hmS, fun x hxS hxm ↦ hmin ⟨x, hxm.le.trans m.property⟩ hxS hxm⟩

scoped instance IsOrderTree.instWellFoundedLT : WellFoundedLT T :=
  ⟨IsOrderTree.wellFounded_lt.apply⟩

theorem isSucc_iff_exists_covBy {t : T} : IsSucc t ↔ ∃ p : T, p ⋖ t :=
  ⟨fun ht ↦ ⟨pred ht, pred_covBy ht⟩, fun ⟨p, hcov⟩ ↦ ⟨p, hcov.lt, fun _ hx ↦
    (IsOrderTree.le_or_le_of_le hx.le hcov.lt.le).elim id fun hle ↦
      hle.eq_or_lt.elim (fun h ↦ h.symm.le) fun hlt ↦ (hcov.2 hlt hx).elim⟩⟩

theorem isChild_iff_covBy {v s : T} : IsChild v s ↔ v ⋖ s :=
  ⟨fun ⟨hs, hv⟩ ↦ hv ▸ pred_covBy hs, fun hcov ↦
    ⟨isSucc_iff_exists_covBy.mpr ⟨v, hcov⟩, pred_eq_of_covBy _ hcov⟩⟩

/-- If $v < y$ in an order tree, there is a unique child $s$ of $v$ with $s \le y$. -/
theorem existsUnique_child_le_of_lt {v y : T} (h : v < y) : ∃! s : T, IsChild v s ∧ s ≤ y := by
  obtain ⟨s, hvs, hmin⟩ :=
    (IsOrderTree.isWF_Iic y).has_min {z : Set.Iic y | v < z.val} ⟨⟨y, le_rfl⟩, h⟩
  have hcov : v ⋖ s.val := ⟨hvs, fun c hvc hcs ↦ hmin ⟨c, hcs.le.trans s.property⟩ hvc hcs⟩
  refine ⟨s.val, ⟨isChild_iff_covBy.mpr hcov, s.property⟩, fun s' ⟨hs', hs'y⟩ ↦ ?_⟩
  have hcov' : v ⋖ s' := isChild_iff_covBy.mp hs'
  exact (IsOrderTree.le_or_le_of_le s.property hs'y).elim
    (fun hle ↦ hle.eq_or_lt.elim Eq.symm fun hlt ↦ (hcov'.2 hvs hlt).elim)
    (fun hle ↦ hle.eq_or_lt.elim id fun hlt ↦ (hcov.2 hcov'.lt hlt).elim)

/-- Nodes above two distinct children of the same parent are incomparable. -/
theorem not_le_of_isChild_ne {v s₁ s₂ a b : T} (h1 : IsChild v s₁) (h2 : IsChild v s₂)
    (hne : s₁ ≠ s₂) (ha : a ∈ Set.Ici s₁) (hb : b ∈ Set.Ici s₂) : ¬ a ≤ b ∧ ¬ b ≤ a :=
  let aux {c₁ c₂ x y : T} (hc₁ : IsChild v c₁) (hc₂ : IsChild v c₂) (hne' : c₁ ≠ c₂)
      (hx : c₁ ≤ x) (hy : c₂ ≤ y) (hxy : x ≤ y) : False :=
    hne' ((existsUnique_child_le_of_lt ((isChild_iff_covBy.mp hc₂).lt.trans_le hy)).unique
      ⟨hc₁, hx.trans hxy⟩ ⟨hc₂, hy⟩)
  ⟨aux h1 h2 hne ha hb, aux h2 h1 hne.symm hb ha⟩

theorem IsHighRay.exists_isChild_mem {ρ : Set T} (hρ : IsHighRay ρ) {x : T} (hx : x ∈ ρ) :
    ∃ s ∈ ρ, IsChild x s :=
  let ⟨_, hy, hxy⟩ := hρ.2.2.2 x hx; let ⟨s, ⟨hs, hsy⟩, _⟩ := existsUnique_child_le_of_lt hxy
  ⟨s, hρ.2.1 hsy hy, hs⟩

theorem IsHighRay.exists_isSucc_gt {ρ : Set T} (hρ : IsHighRay ρ) {x : T} (hx : x ∈ ρ) :
    ∃ s ∈ ρ, IsSucc s ∧ x < s :=
  let ⟨s, hsρ, hs, h⟩ := hρ.exists_isChild_mem hx; ⟨s, hsρ, hs, h ▸ pred_lt hs⟩

/-- If $v \notin \rho$ lies above every element of a high-ray $\rho$, then the least element of
`Set.Iic v \ ρ` is a top of $\rho$ below $v$. -/
theorem exists_isTop_le_of_subset_Iio {ρ : Set T} (hρ : IsHighRay ρ) {v : T} (hv : v ∉ ρ)
    (hsub : ρ ⊆ Set.Iic v) : ∃ t : T, IsTop ρ t ∧ t ≤ v :=
  let ⟨t, htρ, hmin⟩ :=
    (IsOrderTree.isWF_Iic v).has_min {x : Set.Iic v | x.val ∉ ρ} ⟨⟨v, le_rfl⟩, hv⟩
  ⟨t.val, ⟨htρ, Set.ext fun x ↦ ⟨fun hxt ↦ by_contra fun hxρ ↦
    hmin ⟨x, hxt.le.trans t.property⟩ hxρ hxt, fun hxρ ↦ (IsOrderTree.le_or_le_of_le
        (hsub hxρ) t.property).elim
      (fun hle ↦ hle.lt_of_ne fun h ↦ htρ (h ▸ hxρ)) fun hle ↦ (htρ
          (hρ.2.1 hle hxρ)).elim⟩⟩, t.property⟩
end Props

/-! #### Down-Closed Subtype Transfer -/

/-- `OrderBot` structure on a subset containing $\bot$. -/
@[expose, instance_reducible]
def lowerSetOrderBot {P : Set T} (hbot : (⊥ : T) ∈ P) : OrderBot P where
  bot := ⟨⊥, hbot⟩
  bot_le _ := bot_le

/-- Any subset of an order tree carrying `OrderBot` is itself an order tree. -/
theorem isOrderTree_subtype [IsOrderTree T] {P : Set T} [OrderBot P] : IsOrderTree P where
  isChain_Iic t _ ha _ hb hne := IsOrderTree.isChain_Iic t.val ha hb (fun h ↦ hne (Subtype.ext h))
  isWF_Iic t := Set.isWF_iff_no_descending_seq.mpr fun f hf hmem ↦
    Set.isWF_iff_no_descending_seq.mp (IsOrderTree.isWF_Iic t.val)
      (fun n ↦ (f n).val) (fun _ _ h ↦ hf h) hmem

section SubtypeNoBot
omit [OrderBot T]
variable {P : Set T}
theorem isSucc_subtype_iff (hP : IsLowerSet P) {x : P} : IsSucc x ↔ IsSucc x.val :=
  ⟨fun ⟨p, hp1, hp2⟩ ↦ ⟨p.val, hp1, fun y hy ↦ hp2 (show
      (⟨y, hP hy.le x.property⟩ : P) < x from hy)⟩,
   fun ⟨p, hp1, hp2⟩ ↦ ⟨⟨p, hP hp1.le x.property⟩, hp1, fun _ hy ↦ hp2 hy⟩⟩

theorem isLimit_subtype_iff (hP : IsLowerSet P) {x : P} : IsLimit x ↔ IsLimit x.val :=
  not_congr (isSucc_subtype_iff hP)

theorem pred_subtype_val (hP : IsLowerSet P) {x : P} (hx : IsSucc x) :
    (pred hx).val = pred ((isSucc_subtype_iff hP).mp hx) :=
  let hx' := (isSucc_subtype_iff hP).mp hx
  le_antisymm ((le_pred_iff_lt hx').mpr (pred_lt hx))
    ((le_pred_iff_lt hx).mpr (show (⟨pred hx', hP
        (pred_le hx') x.property⟩ : P) < x from pred_lt hx'))

theorem isHighRay_subtype_iff (hP : IsLowerSet P) {ρ : Set P} :
    IsHighRay ρ ↔ IsHighRay (Subtype.val '' ρ) :=
  ⟨fun ⟨⟨x, hx⟩, hlow, hch, hnm⟩ ↦ ⟨⟨x.val, x, hx, rfl⟩,
      fun _ _ hle ⟨y, hy, hy'⟩ ↦ by subst hy'; exact ⟨⟨_, hP hle y.property⟩, hlow hle hy, rfl⟩,
      fun _ ⟨_, ha, ha'⟩ _ ⟨_, hb, hb'⟩ hne ↦
        ha' ▸ hb' ▸ hch ha hb (fun h ↦ hne (ha' ▸ hb' ▸ congrArg Subtype.val h)),
      fun _ ⟨a, ha, ha'⟩ ↦ let ⟨b, hb, hab⟩ := hnm a ha; ⟨b.val, ⟨b, hb, rfl⟩, ha' ▸ hab⟩⟩,
    fun ⟨⟨_, x, hx, _⟩, hlow, hch, hnm⟩ ↦ ⟨⟨x, hx⟩,
      fun b _ hab hb ↦ let ⟨_, hc, hce⟩ := hlow hab ⟨b, hb, rfl⟩; Subtype.ext hce ▸ hc,
      fun a ha b hb hne ↦ hch ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (fun h ↦ hne (Subtype.ext h)),
      fun a ha ↦ let ⟨_, ⟨b, hb, rfl⟩, hab⟩ := hnm a.val ⟨a, ha, rfl⟩; ⟨b, hb, hab⟩⟩⟩

theorem isTop_subtype_iff (hP : IsLowerSet P) {ρ : Set P} {t : P} :
    IsTop ρ t ↔ IsTop (Subtype.val '' ρ) t.val :=
  ⟨fun ⟨htρ, hIio⟩ ↦ ⟨fun ⟨_, hx, hxt⟩ ↦ htρ (Subtype.ext hxt ▸ hx), Set.ext fun y ↦
    ⟨fun hyt ↦ ⟨⟨y, hP hyt.le t.property⟩, hIio.subset (show
        (⟨y, hP hyt.le t.property⟩ : P) < t from hyt), rfl⟩,
     fun ⟨_, hx, hxy⟩ ↦ hxy ▸ (hIio.symm.subset hx : _ < t)⟩⟩,
   fun ⟨htρ, hIio⟩ ↦ ⟨fun h ↦ htρ ⟨t, h, rfl⟩, Set.ext fun x ↦
    ⟨fun hxt ↦ let ⟨_, hy, hyx⟩ := hIio.subset (show x.val < t.val from hxt); Subtype.ext hyx ▸ hy,
     fun hx ↦ hIio.symm.subset ⟨x, hx, rfl⟩⟩⟩⟩

/-- Every down-closed subset of a Hausdorff poset is Hausdorff. -/
theorem isHausdorff_subtype (hT : IsHausdorff T) {P : Set T} (hP : IsLowerSet P) :
    IsHausdorff P := fun _ hρ _ ht₁ _ ht₂ ↦ Subtype.ext (hT _ ((isHighRay_subtype_iff hP).mp hρ)
  ((isTop_subtype_iff hP).mp ht₁) ((isTop_subtype_iff hP).mp ht₂))
end SubtypeNoBot
end WithBot
end PaperLib.OrderTree

/-! ### 2. Vertex Boundary, $T$-Graphs, and Properties (K1)--(K4) -/

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph
open PaperLib.OrderTree
open scoped Cardinal PaperLib.OrderTree
section VertexBoundary
variable {V : Type*} {G : SimpleGraph V}
/-- External vertex boundary $N(X)$: vertices outside $X$ having a neighbour in $X$. -/
@[expose] def setVertexBoundary (G : SimpleGraph V) (X : Set V) : Set V :=
  {u : V | u ∉ X ∧ ∃ v ∈ X, G.Adj u v}

lemma setVertexBoundary_eq_setOf (G : SimpleGraph V) (X : Set V) :
    setVertexBoundary G X = {u : V | u ∉ X ∧ ∃ v ∈ X, G.Adj u v} := rfl

@[grind =] lemma mem_setVertexBoundary_iff {X : Set V} {u : V} :
    u ∈ setVertexBoundary G X ↔ u ∉ X ∧ ∃ v ∈ X, G.Adj u v := Iff.rfl

theorem setVertexBoundary_disjoint (X : Set V) : Disjoint (setVertexBoundary G X) X :=
  Set.disjoint_left.mpr fun _ hu ↦ hu.1

/-- If $X$ induces a connected subgraph, then $X$ is a single component of $G - N(X)$. -/
theorem componentComplMk_eq_set_of_connected {X : Set V} (hconn : (G.induce X).Connected)
    {u : V} (hu : u ∈ X) :
    (G.componentComplMk (K := setVertexBoundary G X) (fun h ↦ h.1 hu) : Set V) = X := by
  let K : Set V := setVertexBoundary G X
  refine Set.ext fun w ↦ ⟨fun ⟨_, hcomp⟩ ↦ ?_, fun hwX ↦ ⟨fun h ↦ h.1 hwX, ?_⟩⟩
  · obtain ⟨p⟩ := ConnectedComponent.exact hcomp
    suffices ∀ {a b : ↥Kᶜ}, (G.induce Kᶜ).Walk a b → b.val ∈ X → a.val ∈ X from this p hu
    intro a b q; induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hz ↦ by_contra fun hx ↦ x.property ⟨hx, y.val, ih hz, hxy⟩
  · obtain ⟨p⟩ := hconn ⟨w, hwX⟩ ⟨u, hu⟩
    exact ConnectedComponent.sound
      (p.map (⟨fun x ↦ ⟨x.val, fun h ↦ h.1 x.property⟩, id⟩ : _ →g G.induce Kᶜ)).reachable
end VertexBoundary

section TGraphDefs
variable {T : Type*} [PartialOrder T] {G : SimpleGraph T}
/-- A *$T$-graph* on $(T, \le)$ has comparable endpoints for every edge and cofinal down-neighbours
below every vertex. -/
def IsTGraph (G : SimpleGraph T) : Prop :=
  (∀ ⦃u v : T⦄, G.Adj u v → u ≤ v ∨ v ≤ u) ∧ ∀ t : T, ∀ x < t, ∃ y : T, x ≤ y ∧ y < t ∧ G.Adj y t

lemma isTGraph_def (G : SimpleGraph T) : IsTGraph G =
    ((∀ ⦃u v : T⦄, G.Adj u v → u ≤ v ∨ v ≤ u) ∧
      ∀ t : T, ∀ x < t, ∃ y : T, x ≤ y ∧ y < t ∧ G.Adj y t) := by rfl

lemma isTGraph_iff : IsTGraph G ↔
    (∀ ⦃u v : T⦄, G.Adj u v → u ≤ v ∨ v ≤ u) ∧
    ∀ t : T, ∀ x < t, ∃ y : T, x ≤ y ∧ y < t ∧ G.Adj y t := Iff.rfl

theorem IsTGraph.adj_comparable (hG : IsTGraph G) {u v : T} (h : G.Adj u v) : u ≤ v ∨ v ≤ u :=
  hG.1 h

theorem IsTGraph.adj_pred_of_isSucc (hG : IsTGraph G) {s : T} (hs : IsSucc s) :
    G.Adj (pred hs) s :=
  let ⟨_, hpy, hys, hadj⟩ := hG.2 s (pred hs) (pred_lt hs)
  le_antisymm ((le_pred_iff_lt hs).mpr hys) hpy ▸ hadj

/-- A $T$-graph has *finite adhesion* if $N(\uparrow s)$ is finite for every successor $s$. -/
@[expose] def HasFiniteAdhesion (G : SimpleGraph T) : Prop :=
  ∀ s : T, IsSucc s → (setVertexBoundary G (Set.Ici s)).Finite

lemma hasFiniteAdhesion_def (G : SimpleGraph T) : HasFiniteAdhesion G =
    (∀ s : T, IsSucc s → (setVertexBoundary G (Set.Ici s)).Finite) := rfl

lemma hasFiniteAdhesion_iff : HasFiniteAdhesion G ↔
    ∀ s : T, IsSucc s → (setVertexBoundary G (Set.Ici s)).Finite := Iff.rfl
end TGraphDefs

section K1toK4
variable {T : Type u} [PartialOrder T] [OrderBot T] [IsOrderTree T] {G : SimpleGraph T}
/-- **(K1)** Every closed interval `[s, t]` in a $T$-graph induces a connected subgraph. -/
theorem IsTGraph.connected_induce_Icc (hG : IsTGraph G) {s t : T} (hst : s ≤ t) :
    (G.induce (Set.Icc s t)).Connected :=
  let hreach : ∀ x : T, (hx : x ∈ Set.Icc s t) →
      (G.induce (Set.Icc s t)).Reachable ⟨s, le_rfl, hst⟩ ⟨x, hx⟩ := fun x ↦
    IsOrderTree.wellFounded_lt.induction
      (C := fun z ↦ ∀ hz : z ∈ Set.Icc s t,
        (G.induce (Set.Icc s t)).Reachable ⟨s, le_rfl, hst⟩ ⟨z, hz⟩) x
      fun z ih hz ↦ hz.1.eq_or_lt.elim (fun h ↦ by cases h; exact .refl _) fun hsz ↦
        let ⟨y, hsy, hyz, hadj⟩ := hG.2 z s hsz
        (ih y hyz ⟨hsy, hyz.le.trans hz.2⟩).trans (Adj.reachable hadj)
  (connected_iff _).mpr ⟨fun u v ↦ (hreach u.val u.property).symm.trans
      (hreach v.val v.property), ⟨⟨s, le_rfl, hst⟩⟩⟩

/-- **(K1)** Every up-closure `Set.Ici s` in a $T$-graph induces a connected subgraph. -/
theorem IsTGraph.connected_induce_Ici (hG : IsTGraph G) (s : T) :
    (G.induce (Set.Ici s)).Connected :=
  let f (x : Set.Ici s) : (G.induce (Set.Ici s)).Reachable ⟨s, le_rfl⟩ x :=
    let ⟨p⟩ := (hG.connected_induce_Icc x.property) ⟨s, le_rfl, x.property⟩ ⟨x.val, x.property,
        le_rfl⟩
    (p.map (⟨fun z ↦ ⟨z.val, z.property.1⟩, id⟩ : _ →g G.induce (Set.Ici s))).reachable
  (connected_iff _).mpr ⟨fun u v ↦ (f u).symm.trans (f v), ⟨⟨s, le_rfl⟩⟩⟩

/-- Every $T$-graph is connected. -/
theorem IsTGraph.connected (hG : IsTGraph G) : G.Connected :=
  let f (x : T) : G.Reachable ⊥ x :=
    let ⟨p⟩ := (hG.connected_induce_Ici ⊥) ⟨⊥, le_rfl⟩ ⟨x, bot_le⟩
    (p.map ⟨Subtype.val, id⟩).reachable
  (connected_iff _).mpr ⟨fun u v ↦ (f u).symm.trans (f v), ⟨⊥⟩⟩

/-- **(K2)** Every connected induced subgraph of a $T$-graph has a unique $T$-least vertex. -/
theorem IsTGraph.existsUnique_isLeast_of_connected (hG : IsTGraph G) {U : Set T}
    (hU : (G.induce U).Connected) : ∃! m : T, IsLeast U m := by
  obtain ⟨m, hmU, hmin⟩ :=
    IsOrderTree.wellFounded_lt.has_min U (let ⟨⟨x, hx⟩⟩ := hU.nonempty; ⟨x, hx⟩)
  have hle : ∀ u ∈ U, m ≤ u := fun u hu ↦ by
    obtain ⟨p⟩ := hU ⟨m, hmU⟩ ⟨u, hu⟩
    suffices ∀ {a b : U}, (G.induce U).Walk a b → m ≤ a.val → m ≤ b.val from this p le_rfl
    intro a b q; induction q with
    | nil => exact id
    | @cons _ y _ hxy _ ih =>
      exact fun hmx ↦ ih <| (hG.adj_comparable hxy).elim hmx.trans fun hle' ↦
        (IsOrderTree.le_or_le_of_le hmx hle').elim id fun hym ↦
          hym.eq_or_lt.elim (fun h ↦ h.symm.le) fun hlt ↦ (hmin y.val y.property hlt).elim
  exact ⟨m, ⟨hmU, hle⟩, fun _ hm' ↦ hm'.unique ⟨hmU, hle⟩⟩

/-- **(K3)** The external boundary of an up-closure `Set.Ici t` lies strictly below $t$. -/
theorem IsTGraph.vertexBoundary_Ici_subset_Iio (hG : IsTGraph G) (t : T) :
    setVertexBoundary G (Set.Ici t) ⊆ Set.Iio t := fun _ ⟨hxt, _, htu, hxu⟩ ↦
  let hxu' := (hG.adj_comparable hxu).resolve_right fun hux ↦ hxt (htu.trans hux)
  (IsOrderTree.le_or_le_of_le hxu' htu).elim
    (fun hle ↦ hle.lt_of_ne fun h ↦ hxt (h ▸ le_rfl)) fun hle ↦ (hxt hle).elim

/-- **(K4)** Every chain in an order tree carrying a $T$-graph of finite adhesion is countable. -/
theorem IsTGraph.countable_of_isChain (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    {C : Set T} (hC : IsChain (· ≤ ·) C) : C.Countable := by
  classical
  let L : Set T := {x : T | ∃ c ∈ C, x ≤ c}
  suffices hL : L.Countable from hL.mono (show C ⊆ L from fun c hc ↦ ⟨c, hc, le_rfl⟩)
  by_contra hunc
  have hLlow : IsLowerSet L := fun _ _ hxy ⟨c, hc, hyc⟩ ↦ ⟨c, hc, hxy.trans hyc⟩
  have hLch : IsChain (· ≤ ·) L := fun _ ⟨c₁, hc₁, hx⟩ _ ⟨c₂, hc₂, hy⟩ _ ↦
    (eq_or_ne c₁ c₂).elim (fun h ↦ IsOrderTree.le_or_le_of_le hx (h ▸ hy))
      fun hne ↦ (hC hc₁ hc₂ hne).elim (fun h ↦ IsOrderTree.le_or_le_of_le (hx.trans h) hy)
        (fun h ↦ IsOrderTree.le_or_le_of_le hx (hy.trans h))
  let _ : LinearOrder L :=
    { (inferInstance : PartialOrder L) with
      le_total := fun a b ↦ (eq_or_ne a b).elim (fun h ↦ .inl h.le)
        fun h ↦ hLch a.property b.property (fun h' ↦ h (Subtype.ext h'))
      toDecidableLE := Classical.decRel _ }
  let _ : IsWellOrder L (· < ·) := { wf := InvImage.wf Subtype.val IsOrderTree.wellFounded_lt }
  let ω₁ : Ordinal.{u} := (Cardinal.aleph 1).ord
  have htype : ω₁ ≤ Ordinal.type ((· < ·) : L → L → Prop) :=
    (Cardinal.ord_le_ord.mpr (Cardinal.aleph_one_le_iff.mpr
      (lt_of_not_ge fun h ↦ hunc (Cardinal.le_aleph0_iff_set_countable.mp h)))).trans
      (Cardinal.ord_le_type _)
  let emb : Set.Iio ω₁ → L := fun α ↦ Ordinal.enum (· < ·) ⟨α.val, lt_of_lt_of_le α.property htype⟩
  let e : Ordinal.{u} → T := fun α ↦ if h : α < ω₁ then (emb ⟨α, h⟩).val else ⊥
  have he_lt : ∀ {α β : Ordinal.{u}}, α < ω₁ → β < ω₁ → (e α < e β ↔ α < β) := fun hα hβ ↦ by
    rw [show e _ = (emb ⟨_, hα⟩).val by simp [e, hα], show e _ = (emb ⟨_, hβ⟩).val by simp [e, hβ]]
    exact Ordinal.enum_lt_enum (r := ((· < ·) : L → L → Prop))
  have he_le : ∀ {α β : Ordinal.{u}}, α < ω₁ → β < ω₁ → (e α ≤ e β ↔ α ≤ β) := fun hα hβ ↦
    ⟨fun h ↦ not_lt.mp fun hlt ↦ h.not_gt ((he_lt hβ hα).mpr hlt),
     fun h ↦ h.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ ((he_lt hα hβ).mpr hlt).le⟩
  have he_inj : Set.InjOn e (Set.Iio ω₁) := fun _ hα _ hβ heq ↦
    le_antisymm ((he_le hα hβ).mp heq.le) ((he_le hβ hα).mp heq.ge)
  have he_init : ∀ {α : Ordinal.{u}}, α < ω₁ → ∀ {x : T}, x < e α → ∃ β < α, e β = x := by
    intro α hα x hx; have hx' : x < (emb ⟨α, hα⟩).val := by simpa [e, hα] using hx
    let β := Ordinal.typein ((· < ·) : L → L → Prop) ⟨x, hLlow hx'.le (emb ⟨α, hα⟩).property⟩
    have hβα : β < α := (Ordinal.enum_lt_enum (r := ((· < ·) : L → L → Prop))).mp <|
      show Ordinal.enum ((· < ·) : L → L → Prop) ⟨β, Ordinal.typein_lt_type _ _⟩ <
        Ordinal.enum ((· < ·) : L → L → Prop) ⟨α, lt_of_lt_of_le hα htype⟩ by
        rw [Ordinal.enum_typein]; exact hx'
    refine ⟨β, hβα, ?_⟩
    rw [show e β = (emb ⟨β, hβα.trans hα⟩).val by simp [e, hβα.trans hα]]
    exact congrArg Subtype.val (Ordinal.enum_typein ((· < ·) : L → L → Prop) _)
  have hsucc_lt : ∀ {α : Ordinal.{u}}, α < ω₁ → Order.succ α < ω₁ := fun hα ↦ by
    rw [Order.succ_eq_add_one, Cardinal.lt_ord, Ordinal.card_add_one]
    exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) (Cardinal.lt_ord.mp hα)
      (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph 1))
  have he_isSucc : ∀ {α : Ordinal.{u}}, α < ω₁ → IsSucc (e (Order.succ α)) :=
    fun {α} hα ↦ ⟨e α, (he_lt hα (hsucc_lt hα)).mpr (Order.lt_succ α), fun _ hx ↦ by
      obtain ⟨β, hβ, rfl⟩ := he_init (hsucc_lt hα) hx
      exact (he_le (hβ.trans (hsucc_lt hα)) hα).mpr (Order.lt_succ_iff.mp hβ)⟩
  have hlift_cof : Cardinal.lift.{u, 0} #ℕ < (Ordinal.lift.{0, u} ω₁).cof := by
    rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Ordinal.lift_id',
      Cardinal.isRegular_aleph_one.cof_ord]; exact Cardinal.aleph0_lt_aleph_one
  let D : Set Ordinal.{u} := {γ | γ < ω₁ ∧ ∀ β < ω₁, ∃ μ, β < μ ∧ μ < ω₁ ∧ G.Adj (e γ) (e μ)}
  have hD_fin : ∀ {α : Ordinal.{u}}, α < ω₁ → {γ ∈ D | γ ≤ α}.Finite := fun hα ↦
    ((hfa _ (he_isSucc hα)).subset <| by
      rintro _ ⟨γ, ⟨⟨hγω, hγD⟩, hγα⟩, rfl⟩
      obtain ⟨μ, hαμ, hμω, hadj⟩ := hγD (Order.succ _) (hsucc_lt hα)
      exact ⟨fun hle ↦ (Order.lt_succ _).not_ge (((he_le (hsucc_lt hα) hγω).mp hle).trans hγα),
        e μ, (he_le (hsucc_lt hα) hμω).mpr hαμ.le, hadj⟩).of_finite_image
      (he_inj.mono fun _ hγ ↦ hγ.1.1)
  have hD_cnt : D.Countable :=
    have hlt_ncard : ∀ γ₁ γ₂ : D, γ₁.val < γ₂.val →
        ({ξ ∈ D | ξ < γ₁.val}).ncard < ({ξ ∈ D | ξ < γ₂.val}).ncard := fun γ₁ γ₂ hlt ↦
      Set.ncard_lt_ncard ⟨fun _ ⟨hD, h1⟩ ↦ ⟨hD, h1.trans hlt⟩,
        fun hsub ↦ (lt_irrefl γ₁.val) (hsub ⟨γ₁.property, hlt⟩).2⟩
        ((hD_fin γ₂.property.1).subset fun _ ⟨hD, h2⟩ ↦ ⟨hD, h2.le⟩)
    Set.countable_coe_iff.mp (Function.Injective.countable
      (f := fun γ : D ↦ ({ξ ∈ D | ξ < γ.val}).ncard) fun γ₁ γ₂ h ↦ Subtype.ext <|
        (lt_trichotomy γ₁.val γ₂.val).elim (fun hlt ↦ absurd h (hlt_ncard γ₁ γ₂ hlt).ne)
          fun h' ↦ h'.elim id fun hgt ↦ absurd h.symm (hlt_ncard γ₂ γ₁ hgt).ne)
  obtain ⟨δ₀, hδ₀, hD_lt⟩ : ∃ δ₀ < ω₁, ∀ γ ∈ D, γ < δ₀ := by
    by_cases hDe : D.Nonempty
    · obtain ⟨g, hg⟩ := hD_cnt.exists_eq_range hDe
      exact ⟨⨆ n : ℕ, g n + 1, Ordinal.lift_iSup_add_one_lt_of_lt_cof hlift_cof
        (fun n ↦ (hg ▸ Set.mem_range_self n : g n ∈ D).1),
        fun _ hγ ↦ let ⟨n, hn⟩ := hg ▸ hγ; hn ▸ Ordinal.lt_iSup_add_one g n⟩
    · exact ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1), fun _ h ↦ (hDe ⟨_, h⟩).elim⟩
  have hnotD : ∀ {γ : Ordinal.{u}}, δ₀ ≤ γ → γ < ω₁ →
      ∃ β < ω₁, ∀ μ < ω₁, β < μ → ¬ G.Adj (e γ) (e μ) := fun {γ} hδγ hγω ↦ by
    have hγnD : γ ∉ D := fun h ↦ hδγ.not_gt (hD_lt γ h)
    simp only [D, Set.mem_ofPred_eq, hγω, true_and, not_forall, not_exists, not_and] at hγnD
    obtain ⟨β, hβ, hμ⟩ := hγnD; exact ⟨β, hβ, fun μ hμω hβμ ↦ hμ μ hβμ hμω⟩
  let φ : Ordinal.{u} → Ordinal.{u} := fun γ ↦
    if h : δ₀ ≤ γ ∧ γ < ω₁ then (hnotD h.1 h.2).choose else 0
  have hF_fin : ∀ {α : Ordinal.{u}}, α < ω₁ → {γ : Ordinal.{u} | δ₀ ≤ γ ∧ γ ≤ α ∧
      e γ ∈ setVertexBoundary G (Set.Ici (e (Order.succ α)))}.Finite := fun hα ↦
    ((hfa _ (he_isSucc hα)).subset (by rintro _ ⟨_, ⟨-, -, hmem⟩, rfl⟩; exact hmem)).of_finite_image
      (he_inj.mono fun _ hγ ↦ hγ.2.1.trans_lt hα)
  let ψ : Ordinal.{u} → Ordinal.{u} := fun α ↦
    if h : α < ω₁ then max (Order.succ α) ((hF_fin h).toFinset.sup (fun γ ↦ Order.succ (φ γ)))
    else 0
  have hψ_lt : ∀ {α}, α < ω₁ → ψ α < ω₁ := fun hα ↦ by
    simp only [ψ, hα, ↓reduceDIte, max_lt_iff]
    exact ⟨hsucc_lt hα, (Finset.sup_lt_iff (Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1))).mpr
      fun _ hγ ↦ let hγ' := (hF_fin hα).mem_toFinset.mp hγ
      hsucc_lt (by simpa [φ, hγ'.1, hγ'.2.1.trans_lt hα] using
        (hnotD hγ'.1 (hγ'.2.1.trans_lt hα)).choose_spec.1)⟩
  let seq : ℕ → Ordinal.{u} := Nat.rec δ₀ fun _ a ↦ ψ a
  have hseq_lt : ∀ n : ℕ, seq n < ω₁ := Nat.rec hδ₀ fun _ ih ↦ hψ_lt ih
  have hψ_gt : ∀ n : ℕ, Order.succ (seq n) ≤ seq (n + 1) := fun n ↦ by
    change Order.succ (seq n) ≤ ψ (seq n); simp only [ψ, hseq_lt n, ↓reduceDIte, le_max_left]
  let lam : Ordinal.{u} := ⨆ n : ℕ, seq n
  have hlam_lt : lam < ω₁ := Ordinal.lift_iSup_lt_of_lt_cof hlift_cof hseq_lt
  have hseq_lt_lam : ∀ n : ℕ, seq n < lam := fun n ↦
    ((Order.lt_succ _).trans_le (hψ_gt n)).trans_le (Ordinal.le_iSup seq (n + 1))
  obtain ⟨y, hδy, hylam, hadj⟩ := hG.2 (e lam) (e δ₀) ((he_lt hδ₀ hlam_lt).mpr (hseq_lt_lam 0))
  obtain ⟨γ, hγlam, rfl⟩ := he_init hlam_lt hylam
  have hγω : γ < ω₁ := hγlam.trans hlam_lt; have hδγ : δ₀ ≤ γ := (he_le hδ₀ hγω).mp hδy
  obtain ⟨n, hγn⟩ := Ordinal.lt_iSup_iff.mp hγlam
  have hbd : e γ ∈ setVertexBoundary G (Set.Ici (e (Order.succ (seq n)))) :=
    ⟨fun hle ↦ (hγn.trans (Order.lt_succ _)).not_ge ((he_le (hsucc_lt (hseq_lt n)) hγω).mp hle),
      e lam, (he_le (hsucc_lt (hseq_lt n)) hlam_lt).mpr
        ((hψ_gt n).trans (Ordinal.le_iSup seq (n + 1))), hadj⟩
  have hφ_lt_seq : φ γ < seq (n + 1) := by
    change φ γ < ψ (seq n); simp only [ψ, hseq_lt n, ↓reduceDIte]
    exact (Order.lt_succ _).trans_le ((Finset.le_sup (f := fun ξ ↦ Order.succ (φ ξ))
      ((hF_fin (hseq_lt n)).mem_toFinset.mpr ⟨hδγ, hγn.le, hbd⟩)).trans (le_max_right _ _))
  exact (by simpa [φ, hδγ, hγω] using (hnotD hδγ hγω).choose_spec.2 :
    ∀ μ < ω₁, φ γ < μ → ¬ G.Adj (e γ) (e μ)) lam hlam_lt
    (hφ_lt_seq.trans (hseq_lt_lam (n + 1))) hadj
end K1toK4

/-! ### 3. High-Rays of Rays, Ends, and Dominators in $T$-Graphs -/

section TGraphEnds
variable {T : Type u} [PartialOrder T] [OrderBot T] [IsOrderTree T] {G : SimpleGraph T}
private lemma Ici_eq_comp (hG : IsTGraph G) (s : T) :
    (G.componentComplMk (K := setVertexBoundary G (Set.Ici s))
      (fun h ↦ h.1 le_rfl) : Set T) = Set.Ici s :=
  componentComplMk_eq_set_of_connected (hG.connected_induce_Ici s) (u := s) le_rfl

/-- Index of the $T$-least vertex on the tail of $r$ starting at $k$. -/
noncomputable def IsTGraph.rayMinStep (hG : IsTGraph G) (r : G.Ray) (k : ℕ) : ℕ :=
  k + (hG.existsUnique_isLeast_of_connected
    (Ray.drop r k).connected_induce_range).choose_spec.1.1.choose

private lemma rayMinStep_isLeast (hG : IsTGraph G) (r : G.Ray) (k : ℕ) :
    IsLeast (Set.range (Ray.drop r k).val) (r.val (hG.rayMinStep r k)) := by
  have hm :=
    (hG.existsUnique_isLeast_of_connected (Ray.drop r k).connected_induce_range).choose_spec.1
  rw [show r.val (hG.rayMinStep r k) = (Ray.drop r k).val hm.1.choose by
    simp [IsTGraph.rayMinStep, Nat.add_comm], hm.1.choose_spec]; exact hm

/-- Strictly increasing indices of the $T$-minimal tail vertices of a ray $r$. -/
noncomputable def IsTGraph.rayMinIdx (hG : IsTGraph G) (r : G.Ray) : ℕ → ℕ
  | 0 => hG.rayMinStep r 0
  | n + 1 => hG.rayMinStep r (hG.rayMinIdx r n + 1)

theorem IsTGraph.rayMinIdx_strictMono (hG : IsTGraph G) (r : G.Ray) : StrictMono (hG.rayMinIdx r) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

/-- Strictly increasing sequence of $T$-minimal tail vertices $t_0 < t_1 < \cdots$ of $r$. -/
noncomputable def IsTGraph.rayMinSeq (hG : IsTGraph G) (r : G.Ray) (n : ℕ) : T :=
  r.val (hG.rayMinIdx r n)

theorem IsTGraph.rayMinSeq_mem_range (hG : IsTGraph G) (r : G.Ray) (n : ℕ) :
    hG.rayMinSeq r n ∈ Set.range r.val := ⟨hG.rayMinIdx r n, rfl⟩

theorem IsTGraph.rayMinSeq_le_of_gt (hG : IsTGraph G) (r : G.Ray) (n : ℕ) {k : ℕ}
    (hk : hG.rayMinIdx r n < k) : hG.rayMinSeq r (n + 1) ≤ r.val k :=
  let ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  (rayMinStep_isLeast hG r (hG.rayMinIdx r n + 1)).2
    ⟨d, by simp only [Ray.drop_apply]; rw [Nat.add_comm, ← hd]⟩

theorem IsTGraph.rayMinSeq_strictMono (hG : IsTGraph G) (r : G.Ray) : StrictMono (hG.rayMinSeq r) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hle : hG.rayMinSeq r n ≤ hG.rayMinSeq r (n + 1) := by
      cases n with
      | zero => exact (rayMinStep_isLeast hG r 0).2 ⟨hG.rayMinIdx r 1, by simp [IsTGraph.rayMinSeq]⟩
      | succ k =>
        exact hG.rayMinSeq_le_of_gt r k <| (hG.rayMinIdx_strictMono r (Nat.lt_succ_self k)).trans
          (hG.rayMinIdx_strictMono r (Nat.lt_succ_self (k + 1)))
    exact hle.lt_of_ne fun h ↦ (hG.rayMinIdx_strictMono r (Nat.lt_succ_self n)).ne (r.injective h)

/-- The high-ray $\varrho(r) = \bigcup_n \downarrow t_n$ associated to a ray $r$. -/
noncomputable def IsTGraph.rayHighRay (hG : IsTGraph G) (r : G.Ray) : Set T :=
  ⋃ n : ℕ, Set.Iic (hG.rayMinSeq r n)

lemma IsTGraph.rayHighRay_def (hG : IsTGraph G) (r : G.Ray) :
    hG.rayHighRay r = ⋃ n : ℕ, Set.Iic (hG.rayMinSeq r n) := by rfl

@[grind =] lemma IsTGraph.mem_rayHighRay_iff (hG : IsTGraph G) (r : G.Ray) {t : T} :
    t ∈ hG.rayHighRay r ↔ ∃ n : ℕ, t ≤ hG.rayMinSeq r n := by simp [IsTGraph.rayHighRay]

theorem IsTGraph.isHighRay_rayHighRay (hG : IsTGraph G) (r : G.Ray) :
    IsHighRay (hG.rayHighRay r) :=
  ⟨⟨hG.rayMinSeq r 0, (hG.mem_rayHighRay_iff r).mpr ⟨0, le_rfl⟩⟩,
    fun _ _ hxy hx ↦ let ⟨n, hn⟩ := (hG.mem_rayHighRay_iff r).mp hx
      (hG.mem_rayHighRay_iff r).mpr ⟨n, hxy.trans hn⟩,
    fun _ ha _ hb _ ↦ let ⟨m, hm⟩ := (hG.mem_rayHighRay_iff r).mp ha
      let ⟨n, hn⟩ := (hG.mem_rayHighRay_iff r).mp hb
      IsOrderTree.le_or_le_of_le
        (hm.trans ((hG.rayMinSeq_strictMono r).monotone (le_max_left m n)))
        (hn.trans ((hG.rayMinSeq_strictMono r).monotone (le_max_right m n))),
    fun _ hx ↦ let ⟨n, hn⟩ := (hG.mem_rayHighRay_iff r).mp hx
      ⟨hG.rayMinSeq r (n + 1), (hG.mem_rayHighRay_iff r).mpr ⟨n + 1, le_rfl⟩,
        hn.trans_lt (hG.rayMinSeq_strictMono r (Nat.lt_succ_self n))⟩⟩

theorem IsTGraph.rayHighRay_cofinal_inter_range (hG : IsTGraph G) (r : G.Ray) :
    ∀ x ∈ hG.rayHighRay r, ∃ n : ℕ, x ≤ r.val n ∧ r.val n ∈ hG.rayHighRay r := fun _ hx ↦
  let ⟨k, hk⟩ := (hG.mem_rayHighRay_iff r).mp hx
  ⟨hG.rayMinIdx r k, hk, (hG.mem_rayHighRay_iff r).mpr ⟨k, le_rfl⟩⟩

/-- **Tail-cone equivalence**: a ray $r$ has a tail in `Set.Ici t` iff $t \in \varrho(r)$. -/
theorem IsTGraph.eventually_mem_Ici_iff_mem_rayHighRay (hG : IsTGraph G) (r : G.Ray) (t : T) :
    (∃ N : ℕ, ∀ n ≥ N, r.val n ∈ Set.Ici t) ↔ t ∈ hG.rayHighRay r :=
  ⟨fun ⟨N, hN⟩ ↦ (hG.mem_rayHighRay_iff r).mpr ⟨N, hN _ ((hG.rayMinIdx_strictMono r).id_le N)⟩,
   fun ht ↦ let ⟨n, hn⟩ := (hG.mem_rayHighRay_iff r).mp ht
     ⟨hG.rayMinIdx r n + 1, fun _ hk ↦
       (hn.trans (hG.rayMinSeq_strictMono r (Nat.lt_succ_self n)).le).trans
         (hG.rayMinSeq_le_of_gt r n (Nat.lt_of_succ_le hk))⟩⟩

/-- If $s$ is a successor not in $\varrho(r)$, then $r$ has a tail outside
`Set.Ici s ∪ setVertexBoundary G (Set.Ici s)`. -/
theorem IsTGraph.eventually_notMem_Ici_union_boundary_of_notMem_rayHighRay (hG : IsTGraph G)
    (hfa : HasFiniteAdhesion G) {r : G.Ray} {s : T} (hs : IsSucc s)
    (hns : s ∉ IsTGraph.rayHighRay hG r) :
    ∃ N : ℕ, ∀ n ≥ N, r.val n ∉ Set.Ici s ∪ setVertexBoundary G (Set.Ici s) := by
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent (hfa s hs)
  refine ⟨N, fun n hn hmem ↦ hmem.elim (fun hIci ↦ ?_) (hN n hn).1⟩
  have hset := Ici_eq_comp hG s
  have hcomp : r.endComponent (hfa s hs) =
      G.componentComplMk (K := setVertexBoundary G (Set.Ici s)) (fun h ↦ h.1 le_rfl) :=
    (hN n hn).2.symm.trans (hset.symm.subset hIci).2
  exact hns ((hG.eventually_mem_Ici_iff_mem_rayHighRay r s).mp
    ⟨N, fun k hk ↦ hset.subset (hcomp ▸ hN k hk)⟩)

omit [IsOrderTree T] in
private lemma exists_gt_of_finite_inter_highRay {ρ K : Set T} (hρ : IsHighRay ρ)
    (hK : K.Finite) : ∃ t ∈ ρ, ∀ x ∈ K ∩ ρ, x < t := by
  by_cases hne : (K ∩ ρ).Nonempty
  · obtain ⟨m, hm, hmax⟩ := (hK.inter_of_left ρ).exists_maximal hne
    obtain ⟨t, htρ, hmt⟩ := hρ.2.2.2 m hm.2
    exact ⟨t, htρ, fun x hx ↦ (eq_or_ne x m).elim (· ▸ hmt) fun hxm ↦
      ((hρ.2.2.1 hx.2 hm.2 hxm).elim id fun hmx ↦ hmax hx hmx).trans_lt hmt⟩
  · exact ⟨⊥, hρ.bot_mem, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-- Two rays in a $T$-graph of finite adhesion are end-equivalent iff they define the same
high-ray. -/
theorem IsTGraph.rayEquiv_iff_rayHighRay_eq (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    {r₁ r₂ : G.Ray} : G.RayEquiv r₁ r₂ ↔ IsTGraph.rayHighRay hG r₁ = IsTGraph.rayHighRay hG r₂ := by
  constructor
  · intro heq
    have hsub : ∀ {a b : G.Ray}, G.RayEquiv a b →
        IsTGraph.rayHighRay hG a ⊆ IsTGraph.rayHighRay hG b := fun {a b} hab _ ht ↦ by
      obtain ⟨s, hsρ, hsucc, hts⟩ := (hG.isHighRay_rayHighRay a).exists_isSucc_gt ht
      refine (hG.isHighRay_rayHighRay b).2.1 hts.le (by_contra fun hns ↦ ?_)
      obtain ⟨N₁, hN₁⟩ := (hG.eventually_mem_Ici_iff_mem_rayHighRay a s).mpr hsρ
      obtain ⟨N₂, hN₂⟩ :=
        hG.eventually_notMem_Ici_union_boundary_of_notMem_rayHighRay hfa hsucc hns
      obtain ⟨M₁, hM₁⟩ := a.eventually_mem_endComponent (hfa s hsucc)
      obtain ⟨M₂, hM₂⟩ := b.eventually_mem_endComponent (hfa s hsucc)
      let m := max (max N₁ M₁) (max N₂ M₂); have hset := Ici_eq_comp hG s
      have h1 := hset.symm.subset (hN₁ m ((le_max_left _ _).trans (le_max_left _ _)))
      have h2 := hab (hfa s hsucc) ▸ hM₂ m ((le_max_right _ _).trans (le_max_right _ _))
      have h3 := hM₁ m ((le_max_right _ _).trans (le_max_left _ _))
      exact hN₂ m ((le_max_left _ _).trans (le_max_right _ _)) (.inl (hset.subset
        (show b.val m ∈ (G.componentComplMk (K := setVertexBoundary G (Set.Ici s))
          (fun h ↦ h.1 le_rfl) : Set T) from ⟨h2.1, h2.2.trans (h3.2.symm.trans h1.2)⟩)))
    exact Set.Subset.antisymm (hsub heq) (hsub heq.symm)
  · intro hρ K hK; let ρ := hG.rayHighRay r₁; have hhr := hG.isHighRay_rayHighRay r₁
    obtain ⟨t, htρ, hKt⟩ := exists_gt_of_finite_inter_highRay hhr hK
    let U : Set T := ρ ∩ Set.Ici t
    have hUdisj : ∀ u ∈ U, u ∉ K := fun u ⟨huρ, htu⟩ huK ↦ (hKt u ⟨huK, huρ⟩).not_ge htu
    have hUconn : (G.induce U).Connected :=
      let hreach : ∀ u : U, (G.induce U).Reachable ⟨t, htρ, le_rfl⟩ u := fun u ↦
        let ⟨p⟩ := (hG.connected_induce_Icc u.property.2) ⟨t, le_rfl, u.property.2⟩ ⟨u.val,
            u.property.2, le_rfl⟩
        (p.map (⟨fun z ↦ ⟨z.val, hhr.2.1 z.property.2 u.property.1, z.property.1⟩, id⟩ :
          G.induce (Set.Icc t u.val) →g G.induce U)).reachable
      (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨t, htρ, le_rfl⟩⟩⟩
    have hhit : ∀ (r : G.Ray), hG.rayHighRay r = ρ →
        r.endComponent hK = G.componentComplMk (hUdisj t ⟨htρ, le_rfl⟩) := fun r hr ↦ by
      obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hK
      obtain ⟨M, hM⟩ := (hG.eventually_mem_Ici_iff_mem_rayHighRay r t).mpr (hr.symm ▸ htρ)
      let n := max N M; have hidx : n ≤ hG.rayMinIdx r n := (hG.rayMinIdx_strictMono r).id_le n
      obtain ⟨p⟩ := hUconn ⟨r.val (hG.rayMinIdx r n), hr ▸
          (hG.mem_rayHighRay_iff r).mpr ⟨n, le_rfl⟩,
        hM _ ((le_max_right N M).trans hidx)⟩ ⟨t, htρ, le_rfl⟩
      exact (hN _ ((le_max_left N M).trans hidx)).2.symm.trans (ConnectedComponent.sound
        (p.map (⟨fun z ↦ ⟨z.val, hUdisj z.val z.property⟩, id⟩ : G.induce U →g G.induce
            Kᶜ)).reachable)
    exact (hhit r₁ rfl).trans (hhit r₂ hρ.symm).symm

/-- A ray $r$ has high-ray $\rho$ iff its range meets $\rho$ cofinally. -/
theorem IsTGraph.rayHighRay_eq_iff_cofinal (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    {r : G.Ray} {ρ : Set T} (hρ : IsHighRay ρ) :
    hG.rayHighRay r = ρ ↔ ∀ x ∈ ρ, ∃ n : ℕ, x ≤ r.val n ∧ r.val n ∈ ρ := by
  have hfin_bd : ∀ N : ℕ, ∃ u ∈ ρ, ∀ k < N, r.val k ∈ ρ → r.val k < u := fun N ↦
    let ⟨u, hu, hlt⟩ := exists_gt_of_finite_inter_highRay hρ ((Set.finite_Iio N).image r.val)
    ⟨u, hu, fun k hk hkρ ↦ hlt _ ⟨⟨k, hk, rfl⟩, hkρ⟩⟩
  refine ⟨fun h ↦ h ▸ hG.rayHighRay_cofinal_inter_range r, fun hcof ↦ Set.Subset.antisymm ?_ ?_⟩
  · intro y hy; by_contra hyρ
    obtain ⟨s, hs, _, hys⟩ := (hG.isHighRay_rayHighRay r).exists_isSucc_gt hy
    obtain ⟨N, hN⟩ := (hG.eventually_mem_Ici_iff_mem_rayHighRay r s).mpr hs
    obtain ⟨u, huρ, hlt⟩ := hfin_bd N; obtain ⟨n, hun, hnρ⟩ := hcof u huρ
    exact (lt_or_ge n N).elim (fun h ↦ (hlt n h hnρ).not_ge hun)
      fun h ↦ hyρ (hρ.2.1 (hys.le.trans (hN n h)) hnρ)
  · intro x hx; obtain ⟨s, hsρ, hsucc, hxs⟩ := hρ.exists_isSucc_gt hx
    refine (hG.isHighRay_rayHighRay r).2.1 hxs.le (by_contra fun hns ↦ ?_)
    obtain ⟨N, hN⟩ := hG.eventually_notMem_Ici_union_boundary_of_notMem_rayHighRay hfa hsucc hns
    obtain ⟨u₀, hu₀, hlt₀⟩ := hfin_bd N
    obtain ⟨u, huρ, hsu, hu₀u⟩ : ∃ u ∈ ρ, s ≤ u ∧ u₀ ≤ u :=
      (eq_or_ne s u₀).elim (fun h ↦ ⟨u₀, hu₀, h.le, le_rfl⟩) fun h ↦
        (hρ.2.2.1 hsρ hu₀ h).elim (fun h1 ↦ ⟨u₀, hu₀, h1, le_rfl⟩) fun h2 ↦ ⟨s, hsρ, le_rfl, h2⟩
    obtain ⟨n, hun, hnρ⟩ := hcof u huρ
    exact hN n (by_contra fun h ↦ ((hlt₀ n (Nat.lt_of_not_ge h) hnρ).trans_le hu₀u).not_ge hun)
      (.inl (hsu.trans hun))

/-- Every high-ray $\rho$ of a $T$-graph of finite adhesion is realized by a ray in $\rho$. -/
theorem IsTGraph.exists_ray_rayHighRay_eq (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    {ρ : Set T} (hρ : IsHighRay ρ) :
    ∃ r : G.Ray, Set.range r.val ⊆ ρ ∧ hG.rayHighRay r = ρ := by
  classical
  obtain ⟨enum, henum⟩ := (hG.countable_of_isChain hfa hρ.2.2.1).exists_eq_range hρ.1
  have henum_mem : ∀ n : ℕ, enum n ∈ ρ := fun n ↦ henum ▸ Set.mem_range_self n
  have hstep : ∀ x ∈ ρ, ∀ y ∈ ρ, ∃ z ∈ ρ, x < z ∧ y < z := fun x hx y hy ↦
    (eq_or_ne x y).elim (fun h ↦ let ⟨z, hz, hxz⟩ := hρ.2.2.2 x hx; ⟨z, hz, hxz, h ▸ hxz⟩)
      fun hxy ↦ (hρ.2.2.1 hx hy hxy).elim
        (fun h ↦ let ⟨z, hz, hyz⟩ := hρ.2.2.2 y hy; ⟨z, hz, h.trans_lt hyz, hyz⟩)
        (fun h ↦ let ⟨z, hz, hxz⟩ := hρ.2.2.2 x hx; ⟨z, hz, hxz, h.trans_lt hxz⟩)
  let u : ℕ → {x : T // x ∈ ρ} := Nat.rec ⟨enum 0, henum_mem 0⟩ fun n a ↦
    ⟨(hstep a.val a.property (enum (n + 1)) (henum_mem (n + 1))).choose,
      (hstep a.val a.property (enum (n + 1)) (henum_mem (n + 1))).choose_spec.1⟩
  have hu_lt : ∀ n : ℕ, (u n).val < (u (n + 1)).val := fun n ↦
    (hstep (u n).val (u n).property (enum (n + 1)) (henum_mem (n + 1))).choose_spec.2.1
  have hu_cof : ∀ x ∈ ρ, ∃ n : ℕ, x ≤ (u n).val := fun _ hx ↦
    let ⟨k, hk⟩ := henum ▸ hx; match k, hk with
    | 0, h => ⟨0, h ▸ le_rfl⟩
    | m + 1, h => ⟨m + 1, h ▸
        (hstep (u m).val (u m).property (enum (m + 1)) (henum_mem (m + 1))).choose_spec.2.2.le⟩
  have hu_strict : StrictMono (fun n ↦ (u n).val) := strictMono_nat_of_lt_succ hu_lt
  have hpath : ∀ n : ℕ, ∃ p : (G.induce (Set.Icc (u n).val (u (n + 1)).val)).Walk
      ⟨(u n).val, le_rfl, (hu_lt n).le⟩ ⟨(u (n + 1)).val, (hu_lt n).le, le_rfl⟩, p.IsPath := fun n ↦
    (hG.connected_induce_Icc (hu_lt n).le _ _).exists_isPath
  let p := fun n ↦ (hpath n).choose
  have hp_pos : ∀ n, 0 < (p n).length := fun n ↦ by_contra fun h0 ↦ (hu_lt n).ne <|
    (congrArg Subtype.val (Walk.getVert_zero (p n))).symm.trans <|
      (show ((p n).getVert 0).val = ((p n).getVert (p n).length).val by
        rw [Nat.eq_zero_of_not_pos h0]).trans (congrArg Subtype.val (Walk.getVert_length (p n)))
  let L : ℕ → ℕ := Nat.rec 0 fun n acc ↦ acc + (p n).length
  have hL_strict : StrictMono L :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_add_of_pos_right (hp_pos n)
  have hfind : ∀ k : ℕ, ∃ n : ℕ, L n ≤ k ∧ k < L (n + 1) := fun k ↦ by
    have hex : ∃ n : ℕ, k < L (n + 1) := ⟨k, (Nat.lt_succ_self k).trans_le (hL_strict.id_le _)⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    generalize hn : Nat.find hex = n; cases n with
    | zero => exact Nat.zero_le k
    | succ m => exact Nat.le_of_not_lt (Nat.find_min hex (hn ▸ Nat.lt_succ_self m))
  let f : ℕ → T := fun k ↦ ((p (hfind k).choose).getVert (k - L (hfind k).choose)).val
  have hf_eq : ∀ {k n : ℕ}, L n ≤ k → k < L (n + 1) → f k = ((p n).getVert (k - L n)).val :=
    fun {k n} h1 h2 ↦ by
      have huniq : (hfind k).choose = n := (lt_trichotomy _ n).elim
        (fun hlt ↦ absurd ((hfind k).choose_spec.2.trans_le (hL_strict.monotone hlt)) h1.not_gt)
        fun h ↦ h.elim id fun hgt ↦
          absurd (h2.trans_le (hL_strict.monotone hgt)) (hfind k).choose_spec.1.not_gt
      change ((p (hfind k).choose).getVert (k - L (hfind k).choose)).val = _; rw [huniq]
  have hf_at_L : ∀ n : ℕ, f (L n) = (u n).val := fun n ↦ by
    rw [hf_eq le_rfl (hL_strict (Nat.lt_succ_self n)), Nat.sub_self, Walk.getVert_zero]
  have hp_inj : ∀ n {i j : ℕ}, i ≤ (p n).length → j ≤ (p n).length →
      ((p n).getVert i).val = ((p n).getVert j).val → i = j := fun n {i j} hi hj heq ↦
    (List.Nodup.getElem_inj_iff (hpath n).choose_spec.support_nodup).mp <|
      show (p n).support[i]'(by rw [Walk.length_support]; omega) =
        (p n).support[j]'(by rw [Walk.length_support]; omega) by
        rw [← Walk.getVert_eq_support_getElem (p n) hi,
          ← Walk.getVert_eq_support_getElem (p n) hj]; exact Subtype.ext heq
  have hf_bounds : ∀ {k n : ℕ}, L n ≤ k → k < L (n + 1) →
      (u n).val ≤ f k ∧ f k < (u (n + 1)).val := fun {k n} h1 h2 ↦ by
    rw [hf_eq h1 h2]; have h2' : k < L n + (p n).length := h2
    refine ⟨((p n).getVert (k - L n)).property.1, ((p n).getVert (k -
        L n)).property.2.lt_of_ne fun heq ↦ ?_⟩
    have := hp_inj n (i := k - L n) (j := (p n).length) (by omega) le_rfl
      (by simpa [Walk.getVert_length] using heq); omega
  have hfinj : Function.Injective f := fun k₁ k₂ heq ↦ by
    obtain ⟨n₁, h1a, h1b⟩ := hfind k₁; obtain ⟨n₂, h2a, h2b⟩ := hfind k₂
    have hn : n₁ = n₂ := (lt_trichotomy n₁ n₂).elim
      (fun hlt ↦ absurd heq ((hf_bounds h1a h1b).2.trans_le
        ((hu_strict.monotone hlt).trans (hf_bounds h2a h2b).1)).ne)
      fun h ↦ h.elim id fun hgt ↦ absurd heq.symm ((hf_bounds h2a h2b).2.trans_le
        ((hu_strict.monotone hgt).trans (hf_bounds h1a h1b).1)).ne
    subst hn; rw [hf_eq h1a h1b, hf_eq h2a h2b] at heq
    have h1' : k₁ < L n₁ + (p n₁).length := h1b; have h2' : k₂ < L n₁ + (p n₁).length := h2b
    have := hp_inj n₁ (by omega) (by omega) heq; omega
  have hfadj : ∀ k : ℕ, G.Adj (f k) (f (k + 1)) := fun k ↦ by
    obtain ⟨n, h1, h2⟩ := hfind k; rw [hf_eq h1 h2]; have h2' : k < L n + (p n).length := h2
    by_cases hlast : k + 1 < L (n + 1)
    · rw [hf_eq (h1.trans (Nat.le_succ k)) hlast, show k + 1 - L n = k - L n + 1 by omega]
      exact (p n).adj_getVert_succ (by omega)
    · have hk1 : k + 1 = L n + (p n).length := by
        change ¬ k + 1 < L n + (p n).length at hlast; omega
      rw [show k + 1 = L (n + 1) from hk1, hf_at_L (n + 1)]
      simpa [show k - L n + 1 = (p n).length by omega, Walk.getVert_length] using
        (p n).adj_getVert_succ (i := k - L n) (by omega)
  refine ⟨⟨f, hfinj, hfadj⟩, fun _ ⟨k, hk⟩ ↦
      let ⟨n, h1, h2⟩ := hfind k; hk ▸ hρ.2.1 (hf_bounds h1 h2).2.le (u (n + 1)).property,
    (hG.rayHighRay_eq_iff_cofinal hfa hρ).mpr fun x hx ↦
      let ⟨n, hxn⟩ := hu_cof x hx; ⟨L n, by simpa [hf_at_L] using hxn, by simp [hf_at_L]⟩⟩

/-- Canonical high-ray $\varrho(\omega)$ of an end $\omega$ in a $T$-graph of finite adhesion. -/
noncomputable def IsTGraph.endHighRay (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    (ω : G.GraphEnd) : Set T :=
  Quotient.liftOn ω (fun r ↦ hG.rayHighRay r) (fun _ _ h ↦ (hG.rayEquiv_iff_rayHighRay_eq hfa).mp h)

@[simp, grind =] lemma IsTGraph.endHighRay_toEnd (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    (r : G.Ray) : hG.endHighRay hfa r.toEnd = hG.rayHighRay r := by rfl

theorem IsTGraph.isHighRay_endHighRay (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    (ω : G.GraphEnd) : IsHighRay (hG.endHighRay hfa ω) :=
  ω.ind fun r ↦ hG.isHighRay_rayHighRay r

theorem IsTGraph.endHighRay_injective (hG : IsTGraph G) (hfa : HasFiniteAdhesion G) :
    Function.Injective (hG.endHighRay hfa) := fun ω₁ ω₂ ↦ ω₁.ind fun _ ↦ ω₂.ind fun _ h ↦
  Ray.toEnd_eq_iff.mpr ((hG.rayEquiv_iff_rayHighRay_eq hfa).mpr h)

@[simp, grind =] lemma IsTGraph.endHighRay_eq_iff (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    {ω₁ ω₂ : G.GraphEnd} : hG.endHighRay hfa ω₁ = hG.endHighRay hfa ω₂ ↔ ω₁ = ω₂ :=
  (hG.endHighRay_injective hfa).eq_iff

theorem IsTGraph.existsUnique_end_endHighRay_eq (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    {ρ : Set T} (hρ : IsHighRay ρ) : ∃! ω : G.GraphEnd, hG.endHighRay hfa ω = ρ :=
  let ⟨r, _, hr⟩ := hG.exists_ray_rayHighRay_eq hfa hρ
  ⟨r.toEnd, hr, fun _ hω ↦ hG.endHighRay_injective hfa (hω.trans hr.symm)⟩

/-- The unique end $\varepsilon_\rho$ belonging to a high-ray $\rho$. -/
noncomputable def IsTGraph.endOfHighRay (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    (ρ : Set T) (hρ : IsHighRay ρ) : G.GraphEnd :=
  (hG.existsUnique_end_endHighRay_eq hfa hρ).choose

@[simp, grind =] lemma IsTGraph.endHighRay_endOfHighRay (hG : IsTGraph G)
    (hfa : HasFiniteAdhesion G) (ρ : Set T) (hρ : IsHighRay ρ) :
    IsTGraph.endHighRay hG hfa (IsTGraph.endOfHighRay hG hfa ρ hρ) = ρ :=
  (hG.existsUnique_end_endHighRay_eq hfa hρ).choose_spec.1

/-- For a successor $s \in \varrho(\omega)$, the end-component of $\omega$ outside $N(\uparrow s)$
is `Set.Ici s`. -/
theorem IsTGraph.endComponent_vertexBoundary_Ici_eq_Ici (hG : IsTGraph G)
    (hfa : HasFiniteAdhesion G) {ω : G.GraphEnd} {s : T} (hs : IsSucc s)
    (hsω : s ∈ IsTGraph.endHighRay hG hfa ω) : (ω.endComponent (hfa s hs) : Set T) = Set.Ici s :=
  ω.ind (fun r hsω ↦ by
    obtain ⟨N, hN⟩ := (hG.eventually_mem_Ici_iff_mem_rayHighRay r s).mpr hsω
    obtain ⟨M, hM⟩ := r.eventually_mem_endComponent (hfa s hs); have hset := Ici_eq_comp hG s
    have heq : r.endComponent (hfa s hs) =
        G.componentComplMk (K := setVertexBoundary G (Set.Ici s)) (fun h ↦ h.1 le_rfl) :=
      (hM _ (le_max_right N M)).2.symm.trans (hset.symm.subset (hN _ (le_max_left N M))).2
    rw [GraphEnd.endComponent_toEnd, heq, hset]) hsω

/-- **(K4)** Every end of a $T$-graph of finite adhesion has countable degree. -/
theorem IsTGraph.degree_le_aleph0 (hG : IsTGraph G) (hfa : HasFiniteAdhesion G)
    (ω : G.GraphEnd) : GraphEnd.degree ω ≤ Cardinal.aleph0.{u} := by
  rw [GraphEnd.degree_le_aleph0_iff]; intro R hmem hdisj
  have _ : Countable (hG.endHighRay hfa ω) := Set.countable_coe_iff.mpr
    (hG.countable_of_isChain hfa (hG.isHighRay_endHighRay hfa ω).2.2.1)
  refine Set.countable_coe_iff.mp (Function.Injective.countable
    (f := fun r : R ↦ (⟨hG.rayMinSeq r.val 0, by
      rw [← hmem r.val r.property, IsTGraph.endHighRay_toEnd, IsTGraph.mem_rayHighRay_iff]
      exact ⟨0, le_rfl⟩⟩ : hG.endHighRay hfa ω)) fun r₁ r₂ h ↦ Subtype.ext <| by_contra fun hne ↦ by
    have heq : hG.rayMinSeq r₁.val 0 = hG.rayMinSeq r₂.val 0 := congrArg Subtype.val h
    exact Set.disjoint_left.mp (hdisj r₁.property r₂.property hne) (hG.rayMinSeq_mem_range r₁.val 0)
      (heq ▸ hG.rayMinSeq_mem_range r₂.val 0))
end TGraphEnds

/-! ### 5. Nontrivial Witnesses -/

section Witnesses
/-- $(\mathbb{N}, \le, 0)$ is an order tree. -/
instance instIsOrderTreeNat : IsOrderTree ℕ := isOrderTree_of_linearOrder

/-- Every high-ray in $(\mathbb{N}, \le, 0)$ is `Set.univ`. -/
theorem eq_univ_of_isHighRay_nat {ρ : Set ℕ} (hρ : IsHighRay ρ) : ρ = Set.univ :=
  Set.eq_univ_of_forall fun k ↦
    let hge : ∀ n : ℕ, ∃ m ∈ ρ, n ≤ m := Nat.rec ⟨0, hρ.bot_mem, le_rfl⟩ fun _ ⟨m, hm, h⟩ ↦
      let ⟨m', hm', hmm'⟩ := hρ.2.2.2 m hm; ⟨m', hm', by omega⟩
    let ⟨_, hm, hkm⟩ := hge k; hρ.2.1 hkm hm

/-- $(\mathbb{N}, \le, 0)$ is a Hausdorff order tree. -/
theorem isHausdorff_nat : IsHausdorff ℕ := fun _ hρ _ ht ↦
  (ht.1 (eq_univ_of_isHighRay_nat hρ ▸ trivial)).elim

/-- `SimpleGraph.hasse ℕ` is a $T$-graph on $\mathbb{N}$. -/
theorem isTGraph_hasse_nat : IsTGraph (hasse ℕ) :=
  ⟨fun _ _ h ↦ (hasse_adj.mp h).elim (fun h1 ↦ .inl h1.le) (fun h1 ↦ .inr h1.le),
   fun t _ hxt ↦ ⟨t - 1, by omega, by omega,
     hasse_adj.mpr (.inl (Nat.covBy_iff_add_one_eq.mpr (by omega)))⟩⟩

/-- `SimpleGraph.hasse ℕ` has finite adhesion. -/
theorem hasFiniteAdhesion_hasse_nat : HasFiniteAdhesion (hasse ℕ) := fun s _ ↦
  (Set.finite_Iio s).subset (isTGraph_hasse_nat.vertexBoundary_Ici_subset_Iio s)

/-- Negative witness: `(⊥ : SimpleGraph ℕ)` is not a $T$-graph on $\mathbb{N}$. -/
theorem not_isTGraph_bot_nat : ¬ IsTGraph (⊥ : SimpleGraph ℕ) := fun h ↦
  let ⟨_, _, _, hadj⟩ := h.2 1 0 Nat.zero_lt_one; hadj
end Witnesses
end PaperLib.SimpleGraph
