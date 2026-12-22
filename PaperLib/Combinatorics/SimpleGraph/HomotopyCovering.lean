module

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import PaperLib.Combinatorics.SimpleGraph.TimesHomotopy
public import Mathlib.GroupTheory.Coset.Defs

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.GroupTheory.Coset.Basic

/-!
# Graph Homotopy Covering Theory, Universal Homotopy Covers, and Classification

Chih–Scull graph homotopy covering theory under standard Lean axioms on top of `Mathlib`'s
`SimpleGraph`, `PaperLib.SimpleGraph.IsStrongCovering`, and `SimpleGraph.timesFundamentalGroup`:

1. **Graph covering maps and extended $2$-neighborhoods**: `Hom.IsCoveringMap`, `TwoStepWalk`,
   `Hom.IsHomotopyCoveringMap`, $2$-step endpoint characterization, composition closure, and
   connectedness surjectivity criterion.
2. **Unique walk lifting, homotopy lifting, and fundamental group injectivity**:
   `Hom.IsCoveringMap.liftWalkEndpoint`, `Hom.IsCoveringMap.liftWalk`, lifting of
   $\times$-homotopies rel endpoints, injectivity on `timesFundamentalGroup`, and closed-lift
   subgroup membership.
3. **Universal homotopy cover, deck action, quotients, classification, and fiber index**:
   `UniversalHomotopyCoverVert`, `universalHomotopyCover`, `universalHomotopyCoverProj`, simple
   connectivity, universal lifting property, free deck action, subgroup quotients
   `homotopyCoverQuotient`, Galois classification `homotopyCoverQuotientIsoOfConnected`, uniqueness
   of simply connected covers, and fiber bijections with coset spaces.
4. **Nontrivial separating witnesses**: `C_6 → K_3` (non-injective homotopy covering map) and
   `C_8 → C_4` (covering map that is not a homotopy covering map).

## Main declarations

- `SimpleGraph.Hom.IsCoveringMap`, `SimpleGraph.TwoStepWalk`,
  `SimpleGraph.Hom.IsHomotopyCoveringMap`,
  `SimpleGraph.Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint`,
  `SimpleGraph.Hom.isHomotopyCoveringMap_of_connected`.
- `SimpleGraph.Hom.IsCoveringMap.liftWalkEndpoint`, `SimpleGraph.Hom.IsCoveringMap.liftWalk`,
  `SimpleGraph.Hom.IsHomotopyCoveringMap.liftWalkEndpoint_eq_of_xHomotopic`,
  `SimpleGraph.Hom.IsHomotopyCoveringMap.liftWalk_xHomotopic`,
  `SimpleGraph.Hom.IsHomotopyCoveringMap.mapTimesFundamentalGroup_injective`,
  `SimpleGraph.Hom.IsHomotopyCoveringMap.liftWalkEndpoint_eq_self_iff_mem_range`.
- `SimpleGraph.UniversalHomotopyCoverVert`, `SimpleGraph.universalHomotopyCover`,
  `SimpleGraph.universalHomotopyCoverProj`, `SimpleGraph.universalHomotopyCoverBase`,
  `SimpleGraph.universalHomotopyCover_connected`,
  `SimpleGraph.isHomotopyCoveringMap_universalHomotopyCoverProj`,
  `SimpleGraph.subsingleton_timesFundamentalGroup_universalHomotopyCover`,
  `SimpleGraph.universalHomotopyCoverLift`, `SimpleGraph.universalHomotopyCover_existsUnique_lift`,
  `SimpleGraph.isHomotopyCoveringMap_universalHomotopyCoverLift`.
- `SimpleGraph.universalHomotopyCoverAct`,
  `SimpleGraph.instMulActionTimesFundamentalGroupUniversalHomotopyCoverVert`,
  `SimpleGraph.HomotopyCoverQuotientVert`, `SimpleGraph.homotopyCoverQuotient`,
  `SimpleGraph.homotopyCoverQuotientProj`, `SimpleGraph.homotopyCoverQuotient_connected`,
  `SimpleGraph.isHomotopyCoveringMap_homotopyCoverQuotientProj`,
  `SimpleGraph.homotopyCoverQuotientProj_range_eq`,
  `SimpleGraph.homotopyCoverQuotientIsoOfConnected`,
  `SimpleGraph.universalHomotopyCoverIsoOfSimplyConnected`.
- `SimpleGraph.universalHomotopyCoverFiberEquiv`, `SimpleGraph.universalHomotopyCoverVertEquiv`,
  `SimpleGraph.homotopyCoverQuotientFiberEquiv`,
  `SimpleGraph.Hom.IsHomotopyCoveringMap.fiberEquivQuotient`.

## References

* Keira Behal, Tien Chih, *Fundamental Groups of Hamming Graphs*, arXiv:2308.02938 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Graph Covering Maps and Extended $2$-Neighborhoods -/

section CoveringAndTwoStep

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- A graph homomorphism `f : G →g H` is a *covering map* if it is surjective on vertices and
bijectively lifts neighbors at every vertex. -/
def Hom.IsCoveringMap (f : G →g H) : Prop :=
  Function.Surjective f ∧ ∀ (x : V) (u : W), H.Adj (f x) u → ∃! y : V, G.Adj x y ∧ f y = u

/-- Definitional expansion of `SimpleGraph.Hom.IsCoveringMap`. -/
theorem Hom.isCoveringMap_def (f : G →g H) :
    f.IsCoveringMap =
      (Function.Surjective f ∧
        ∀ (x : V) (u : W), H.Adj (f x) u → ∃! y : V, G.Adj x y ∧ f y = u) := by rfl

/-- Characterization of `SimpleGraph.Hom.IsCoveringMap`. -/
@[simp] theorem Hom.isCoveringMap_iff {f : G →g H} :
    f.IsCoveringMap ↔
      Function.Surjective f ∧
        ∀ (x : V) (u : W), H.Adj (f x) u → ∃! y : V, G.Adj x y ∧ f y = u := by rfl

/-- Every graph covering map is a strong covering map in `PaperLib.SimpleGraph.IsStrongCovering`. -/
theorem Hom.IsCoveringMap.isStrongCovering {f : G →g H} (hf : f.IsCoveringMap) :
    PaperLib.SimpleGraph.IsStrongCovering G H f :=
  ⟨fun _ _ h ↦ f.map_rel h, hf.2⟩

/-- Covering maps of graphs are closed under composition. -/
theorem Hom.IsCoveringMap.comp {f : G →g H} {g : H →g K} (hg : g.IsCoveringMap)
    (hf : f.IsCoveringMap) : (g.comp f).IsCoveringMap :=
  ⟨hg.1.comp hf.1, (hg.isStrongCovering.comp hf.isStrongCovering).2⟩

/-- The identity graph homomorphism is a covering map. -/
theorem Hom.isCoveringMap_id (G : SimpleGraph V) : (Hom.id : G →g G).IsCoveringMap :=
  ⟨Function.surjective_id, (PaperLib.SimpleGraph.isStrongCovering_id G).2⟩

/-- Every graph isomorphism is a covering map. -/
theorem Iso.isCoveringMap (e : G ≃g H) : e.toHom.IsCoveringMap :=
  ⟨e.surjective, (PaperLib.SimpleGraph.Iso.isStrongCovering e).2⟩

/-- A directed $2$-step walk `v → mid → endpoint` in a simple graph `G` starting at `v`. -/
@[ext] structure TwoStepWalk (G : SimpleGraph V) (v : V) where
  /-- The intermediate vertex of the $2$-step walk. -/
  mid : V
  /-- The terminal vertex of the $2$-step walk. -/
  endpoint : V
  /-- Adjacency from the starting vertex `v` to `mid`. -/
  adj₁ : G.Adj v mid
  /-- Adjacency from `mid` to `endpoint`. -/
  adj₂ : G.Adj mid endpoint

/-- Pushforward of a $2$-step walk along a graph homomorphism. -/
def TwoStepWalk.map (f : G →g H) {v : V} (w : TwoStepWalk G v) : TwoStepWalk H (f v) where
  mid := f w.mid; endpoint := f w.endpoint; adj₁ := f.map_rel w.adj₁; adj₂ := f.map_rel w.adj₂

/-- The intermediate vertex of `w.map f` is `f w.mid`. -/
@[simp] theorem TwoStepWalk.map_mid (f : G →g H) {v : V} (w : TwoStepWalk G v) :
    (w.map f).mid = f w.mid := by rfl

/-- The endpoint of `w.map f` is `f w.endpoint`. -/
@[simp] theorem TwoStepWalk.map_endpoint (f : G →g H) {v : V} (w : TwoStepWalk G v) :
    (w.map f).endpoint = f w.endpoint := by rfl

/-- Mapping a $2$-step walk by the identity homomorphism is the identity. -/
@[simp] theorem TwoStepWalk.map_id {v : V} (w : TwoStepWalk G v) : w.map Hom.id = w := by
  ext <;> rfl

/-- Mapping a $2$-step walk respects composition of graph homomorphisms. -/
theorem TwoStepWalk.map_comp (g : H →g K) (f : G →g H) {v : V} (w : TwoStepWalk G v) :
    w.map (g.comp f) = (w.map f).map g := by ext <;> rfl

/-- Realization of a `TwoStepWalk G v` as a `G.Walk v w.endpoint` of length `2`. -/
def TwoStepWalk.toWalk {v : V} (w : TwoStepWalk G v) : G.Walk v w.endpoint :=
  Walk.cons w.adj₁ (Walk.cons w.adj₂ .nil)

/-- Every `TwoStepWalk` has walk length `2`. -/
@[simp] theorem TwoStepWalk.toWalk_length {v : V} (w : TwoStepWalk G v) :
    w.toWalk.length = 2 := by rfl

/-- A graph homomorphism `f : G →g H` is a *homotopy covering map* if it is surjective and, at
every vertex `x`, induces a bijection on $2$-step walks from `x` preserving and reflecting endpoint
equality. -/
def Hom.IsHomotopyCoveringMap (f : G →g H) : Prop :=
  Function.Surjective f ∧
    ∀ x : V, Function.Bijective (TwoStepWalk.map f (v := x)) ∧
      ∀ w₁ w₂ : TwoStepWalk G x, w₁.endpoint = w₂.endpoint ↔ f w₁.endpoint = f w₂.endpoint

/-- Definitional expansion of `SimpleGraph.Hom.IsHomotopyCoveringMap`. -/
theorem Hom.isHomotopyCoveringMap_def (f : G →g H) :
    f.IsHomotopyCoveringMap =
      (Function.Surjective f ∧
        ∀ x : V, Function.Bijective (TwoStepWalk.map f (v := x)) ∧
          ∀ w₁ w₂ : TwoStepWalk G x,
            w₁.endpoint = w₂.endpoint ↔ f w₁.endpoint = f w₂.endpoint) := by rfl

/-- Characterization of `SimpleGraph.Hom.IsHomotopyCoveringMap`. -/
@[simp] theorem Hom.isHomotopyCoveringMap_iff {f : G →g H} :
    f.IsHomotopyCoveringMap ↔
      Function.Surjective f ∧
        ∀ x : V, Function.Bijective (TwoStepWalk.map f (v := x)) ∧
          ∀ w₁ w₂ : TwoStepWalk G x,
            w₁.endpoint = w₂.endpoint ↔ f w₁.endpoint = f w₂.endpoint := by rfl

/-- Every homotopy covering map is a covering map. -/
theorem Hom.IsHomotopyCoveringMap.isCoveringMap {f : G →g H} (hf : f.IsHomotopyCoveringMap) :
    f.IsCoveringMap := by
  refine ⟨hf.1, fun x u hxu ↦ ?_⟩
  let wH : TwoStepWalk H (f x) := ⟨u, f x, hxu, hxu.symm⟩
  obtain ⟨wG, hwG⟩ := (hf.2 x).1.2 wH
  refine ⟨wG.mid, ⟨wG.adj₁, congrArg TwoStepWalk.mid hwG⟩, fun y ⟨hxy, hyu⟩ ↦ ?_⟩
  let wBack : TwoStepWalk G x := ⟨y, x, hxy, hxy.symm⟩
  have hwBack : wBack.map f = wH := by ext <;> simp [wBack, wH, hyu]
  exact congrArg TwoStepWalk.mid ((hf.2 x).1.1 (hwBack.trans hwG.symm))

/-- A graph homomorphism is a homotopy covering map iff it is a covering map whose restriction to
endpoints of $2$-step walks from any vertex is injective. -/
theorem Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint {f : G →g H} :
    f.IsHomotopyCoveringMap ↔
      f.IsCoveringMap ∧
        ∀ (x y₁ y₂ z₁ z₂ : V), G.Adj x y₁ → G.Adj y₁ z₁ → G.Adj x y₂ → G.Adj y₂ z₂ →
          f z₁ = f z₂ → z₁ = z₂ := by
  constructor
  · intro hf
    exact ⟨hf.isCoveringMap, fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz ↦
      ((hf.2 x).2 ⟨y₁, z₁, h₁, h₂⟩ ⟨y₂, z₂, h₃, h₄⟩).mpr hfz⟩
  · rintro ⟨hcov, hend⟩
    refine ⟨hcov.1, fun x ↦ ⟨⟨fun w₁ w₂ heq ↦ ?_, fun wH ↦ ?_⟩, fun w₁ w₂ ↦ ?_⟩⟩
    · obtain ⟨_, _, huniq⟩ := hcov.2 x (f w₁.mid) (f.map_rel w₁.adj₁)
      have hmid := (huniq w₁.mid ⟨w₁.adj₁, rfl⟩).trans
        (huniq w₂.mid ⟨w₂.adj₁, (congrArg TwoStepWalk.mid heq).symm⟩).symm
      exact TwoStepWalk.ext hmid (hend x w₁.mid w₂.mid w₁.endpoint w₂.endpoint
        w₁.adj₁ w₁.adj₂ w₂.adj₁ w₂.adj₂ (congrArg TwoStepWalk.endpoint heq))
    · obtain ⟨y, ⟨hxy, hy⟩, _⟩ := hcov.2 x wH.mid wH.adj₁
      obtain ⟨z, ⟨hyz, hz⟩, _⟩ := hcov.2 y wH.endpoint (hy.symm ▸ wH.adj₂)
      exact ⟨⟨y, z, hxy, hyz⟩, TwoStepWalk.ext hy hz⟩
    · exact ⟨congrArg f, hend x w₁.mid w₂.mid w₁.endpoint w₂.endpoint
        w₁.adj₁ w₁.adj₂ w₂.adj₁ w₂.adj₂⟩

/-- A homomorphism from a nonempty graph into a connected graph with unique neighbor lifting and
$2$-step endpoint injectivity is surjective, hence a homotopy covering map. -/
theorem Hom.isHomotopyCoveringMap_of_connected [Nonempty V] {f : G →g H} (hH : H.Connected)
    (hlift : ∀ (x : V) (u : W), H.Adj (f x) u → ∃! y : V, G.Adj x y ∧ f y = u)
    (hend : ∀ (x y₁ y₂ z₁ z₂ : V), G.Adj x y₁ → G.Adj y₁ z₁ → G.Adj x y₂ → G.Adj y₂ z₂ →
      f z₁ = f z₂ → z₁ = z₂) : f.IsHomotopyCoveringMap := by
  have hstrong : PaperLib.SimpleGraph.IsStrongCovering G H f := ⟨fun _ _ h ↦ f.map_rel h, hlift⟩
  exact Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mpr
    ⟨⟨hstrong.isWeakCovering.surjective hH, hlift⟩, hend⟩

/-- Homotopy covering maps are closed under composition. -/
theorem Hom.IsHomotopyCoveringMap.comp {f : G →g H} {g : H →g K} (hg : g.IsHomotopyCoveringMap)
    (hf : f.IsHomotopyCoveringMap) : (g.comp f).IsHomotopyCoveringMap := by
  refine ⟨hg.1.comp hf.1, fun x ↦ ⟨?_, fun w₁ w₂ ↦ ?_⟩⟩
  · have hcomp : TwoStepWalk.map (g.comp f) (v := x) =
        TwoStepWalk.map g (v := f x) ∘ TwoStepWalk.map f (v := x) :=
      funext (TwoStepWalk.map_comp g f)
    rw [hcomp]; exact (hg.2 (f x)).1.comp (hf.2 x).1
  · exact ((hf.2 x).2 w₁ w₂).trans ((hg.2 (f x)).2 (w₁.map f) (w₂.map f))

/-- The identity graph homomorphism is a homotopy covering map. -/
theorem Hom.isHomotopyCoveringMap_id (G : SimpleGraph V) :
    (Hom.id : G →g G).IsHomotopyCoveringMap :=
  Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mpr
    ⟨Hom.isCoveringMap_id G, fun _ _ _ _ _ _ _ _ _ h ↦ h⟩

/-- Every graph isomorphism is a homotopy covering map. -/
theorem Iso.isHomotopyCoveringMap (e : G ≃g H) : e.toHom.IsHomotopyCoveringMap :=
  Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mpr
    ⟨e.isCoveringMap, fun _ _ _ _ _ _ _ _ _ h ↦ e.injective h⟩

end CoveringAndTwoStep

/-! ### 2. Unique Walk Lifting, Homotopy Lifting, and Fundamental Group Injectivity -/

section WalkAndHomotopyLifting

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma walk_endpoint_eq_of_support_map {f : G →g H} {x y : V} {u v : W}
    {q : G.Walk x y} {p : H.Walk u v} (h : q.support.map f = p.support) : f y = v := by
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_map, q.support.getLast?_eq_some_getLast q.support_ne_nil,
    p.support.getLast?_eq_some_getLast p.support_ne_nil,
    Walk.getLast_support, Walk.getLast_support] at hlast
  exact Option.some.inj hlast

private lemma walk_eq_of_support_eq {u v : W} :
    ∀ {p₁ p₂ : H.Walk u v}, p₁.support = p₂.support → p₁ = p₂
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [Walk.support_cons] at h
  | .cons _ _, .nil, h => by simp [Walk.support_cons] at h
  | @Walk.cons _ _ _ a _ _ q₁, @Walk.cons _ _ _ b _ _ q₂, h => by
    simp only [Walk.support_cons, List.cons.injEq] at h
    have hab : a = b := by
      have hhead := congrArg List.head? h.2
      rw [← q₁.cons_tail_support, ← q₂.cons_tail_support, List.head?_cons, List.head?_cons]
        at hhead
      exact Option.some.inj hhead
    subst hab; congr 1; exact walk_eq_of_support_eq h.2

private lemma walk_map_eq_copy_of_support_map {f : G →g H} {x y : V} {u v : W}
    {q : G.Walk x y} {p : H.Walk u v} (hu : f x = u) (hv : f y = v)
    (h : q.support.map f = p.support) : q.map f = p.copy hu.symm hv.symm := by
  subst hu; subst hv; exact walk_eq_of_support_eq ((Walk.support_map f q).trans h)

private lemma walk_support_copy {u₁ u₂ v₁ v₂ : W} (p : H.Walk u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (p.copy hu hv).support = p.support := by subst hu; subst hv; rfl

private lemma walk_support_append_map {f : G →g H} {x y z : V} {u w v : W}
    {q₁ : G.Walk x y} {q₂ : G.Walk y z} {p₁ : H.Walk u w} {p₂ : H.Walk w v}
    (h₁ : q₁.support.map f = p₁.support) (h₂ : q₂.support.map f = p₂.support) :
    (q₁.append q₂).support.map f = (p₁.append p₂).support := by
  have h1 : f x = u := by
    have hhead := congrArg List.head? h₁
    rw [List.head?_map, ← q₁.cons_tail_support, ← p₁.cons_tail_support,
      List.head?_cons, List.head?_cons] at hhead
    exact Option.some.inj (by simpa using hhead)
  have h2 := walk_endpoint_eq_of_support_map h₁
  have h3 := walk_endpoint_eq_of_support_map h₂
  rw [← Walk.support_map, Walk.map_append, walk_map_eq_copy_of_support_map h1 h2 h₁,
    walk_map_eq_copy_of_support_map h2 h3 h₂]
  subst h1; subst h2; subst h3; rfl

private lemma walk_xHomotopic_copy_symm {u v₁ v₂ : V} {w₁ : G.Walk u v₁} {w₂ : G.Walk u v₂}
    (h₁₂ : v₁ = v₂) (hw : w₁.XHomotopic (w₂.copy rfl h₁₂.symm)) :
    w₂.XHomotopic (w₁.copy rfl h₁₂) := by subst h₁₂; exact hw.symm

private lemma walk_xHomotopic_copy_trans {u v₁ v₂ v₃ : V}
    {w₁ : G.Walk u v₁} {w₂ : G.Walk u v₂} {w₃ : G.Walk u v₃} (h₁₂ : v₁ = v₂) (h₂₃ : v₂ = v₃)
    (hw₁₂ : w₁.XHomotopic (w₂.copy rfl h₁₂.symm)) (hw₂₃ : w₂.XHomotopic (w₃.copy rfl h₂₃.symm)) :
    w₁.XHomotopic (w₃.copy rfl (h₁₂.trans h₂₃).symm) := by
  subst h₁₂; subst h₂₃; exact hw₁₂.trans hw₂₃

private lemma walk_xHomotopic_of_copy {u v y₁ y₂ : V} {w₁ w₂ : G.Walk u v}
    (h₁ : y₁ = v) (h₂ : y₂ = v) (h₁₂ : y₁ = y₂)
    (h : (w₁.copy rfl h₁.symm).XHomotopic ((w₂.copy rfl h₂.symm).copy rfl h₁₂.symm)) :
    w₁.XHomotopic w₂ := by subst h₁; subst h₂; exact h

private lemma walk_xHomotopic_copy_of_eq {u v y₁ y₂ : V} {w₁ w₂ : G.Walk u v}
    (h₁ : y₁ = v) (h₂ : y₂ = v) (h : w₁.XHomotopic w₂) :
    (w₁.copy rfl h₁.symm).XHomotopic ((w₂.copy rfl h₂.symm).copy rfl (h₁.trans h₂.symm).symm) := by
  subst h₁; subst h₂; exact h

private noncomputable def strongLiftWalkEndpoint {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (x : V) {v : W} (p : H.Walk (f x) v) : V :=
  (hf.existsUnique_walk_lift p rfl).choose.1

private noncomputable def strongLiftWalk {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (x : V) {v : W} (p : H.Walk (f x) v) : G.Walk x (strongLiftWalkEndpoint hf x p) :=
  (hf.existsUnique_walk_lift p rfl).choose.2

private lemma strongLiftWalk_support_map {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (x : V) {v : W} (p : H.Walk (f x) v) : (strongLiftWalk hf x p).support.map f = p.support :=
  (hf.existsUnique_walk_lift p rfl).choose_spec.1

private lemma strongLiftWalkEndpoint_map {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (x : V) {v : W} (p : H.Walk (f x) v) : f (strongLiftWalkEndpoint hf x p) = v :=
  walk_endpoint_eq_of_support_map (strongLiftWalk_support_map hf x p)

private lemma strongLiftWalkEndpoint_eq {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (x : V) {y : V} {v : W} {p : H.Walk (f x) v} {q : G.Walk x y}
    (hq : q.support.map f = p.support) : strongLiftWalkEndpoint hf x p = y :=
  (congrArg Sigma.fst ((hf.existsUnique_walk_lift p rfl).choose_spec.2 ⟨y, q⟩ hq)).symm

private lemma strongLiftWalk_eq {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (x : V) {y : V} {v : W} {p : H.Walk (f x) v} {q : G.Walk x y}
    (hq : q.support.map f = p.support) :
    strongLiftWalk hf x p = q.copy rfl (strongLiftWalkEndpoint_eq hf x hq).symm := by
  have hsig := (hf.existsUnique_walk_lift p rfl).choose_spec.2 ⟨y, q⟩ hq
  have hy : y = strongLiftWalkEndpoint hf x p := congrArg Sigma.fst hsig
  have hwalk : HEq q (strongLiftWalk hf x p) := (Sigma.ext_iff.mp hsig).2
  cases hy; exact (eq_of_heq hwalk).symm

private lemma strongLiftWalk_xHomotopic_aux {f : G →g H}
    (hf : PaperLib.SimpleGraph.IsStrongCovering G H f)
    (hend : ∀ (x y₁ y₂ z₁ z₂ : V), G.Adj x y₁ → G.Adj y₁ z₁ → G.Adj x y₂ → G.Adj y₂ z₂ →
      f z₁ = f z₂ → z₁ = z₂)
    (x : V) {v : W} {p₁ p₂ : H.Walk (f x) v} (h : p₁.XHomotopic p₂) :
    ∃ heq : strongLiftWalkEndpoint hf x p₁ = strongLiftWalkEndpoint hf x p₂,
      (strongLiftWalk hf x p₁).XHomotopic ((strongLiftWalk hf x p₂).copy rfl heq.symm) := by
  induction h with
  | refl _ => exact ⟨rfl, .refl _⟩
  | symm _ ih => obtain ⟨heq, hhom⟩ := ih; exact ⟨heq.symm, walk_xHomotopic_copy_symm heq hhom⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨heq₁, hhom₁⟩ := ih₁; obtain ⟨heq₂, hhom₂⟩ := ih₂
    exact ⟨heq₁.trans heq₂, walk_xHomotopic_copy_trans heq₁ heq₂ hhom₁ hhom₂⟩
  | prune hp =>
    rw [Walk.pruneStep_def] at hp
    obtain ⟨a, b, r, hab, s, rfl, rfl⟩ := hp
    let a' := strongLiftWalkEndpoint hf x r; have ha' := strongLiftWalkEndpoint_map hf x r
    obtain ⟨b', ⟨ha'b', hb'⟩, _⟩ := hf.2 a' b (ha'.symm ▸ hab)
    let s' : H.Walk (f a') v := s.copy ha'.symm rfl
    let q₁ := (strongLiftWalk hf x r).append
      (.cons ha'b' (.cons ha'b'.symm (strongLiftWalk hf a' s')))
    let q₂ := (strongLiftWalk hf x r).append (strongLiftWalk hf a' s')
    have hsupp₁ : q₁.support.map f = (r.append (.cons hab (.cons hab.symm s))).support :=
      walk_support_append_map (strongLiftWalk_support_map hf x r) (by
        simp only [Walk.support_cons, List.map_cons, ha', hb',
          strongLiftWalk_support_map hf a' s', s', walk_support_copy])
    have hsupp₂ : q₂.support.map f = (r.append s).support :=
      walk_support_append_map (strongLiftWalk_support_map hf x r)
        (by rw [strongLiftWalk_support_map hf a' s', walk_support_copy])
    refine ⟨(strongLiftWalkEndpoint_eq hf x hsupp₁).trans
      (strongLiftWalkEndpoint_eq hf x hsupp₂).symm, ?_⟩
    rw [strongLiftWalk_eq hf x hsupp₁, strongLiftWalk_eq hf x hsupp₂]
    exact walk_xHomotopic_copy_of_eq (strongLiftWalkEndpoint_eq hf x hsupp₁)
      (strongLiftWalkEndpoint_eq hf x hsupp₂) (.prune (Walk.pruneStep_def _ _ ▸
        ⟨a', b', strongLiftWalk hf x r, ha'b', strongLiftWalk hf a' s', rfl, rfl⟩))
  | spider hs =>
    rw [Walk.spiderStep_def] at hs
    obtain ⟨a, b, b', c, r, hab, hbc, hab', hb'c, s, hne, rfl, rfl⟩ := hs
    let a' := strongLiftWalkEndpoint hf x r; have ha' := strongLiftWalkEndpoint_map hf x r
    obtain ⟨b₁, ⟨hab₁, hfb₁⟩, _⟩ := hf.2 a' b (ha'.symm ▸ hab)
    obtain ⟨c₁, ⟨hbc₁, hfc₁⟩, _⟩ := hf.2 b₁ c (hfb₁.symm ▸ hbc)
    obtain ⟨b₂, ⟨hab₂, hfb₂⟩, _⟩ := hf.2 a' b' (ha'.symm ▸ hab')
    obtain ⟨c₂, ⟨hbc₂, hfc₂⟩, _⟩ := hf.2 b₂ c (hfb₂.symm ▸ hb'c)
    have hc_eq : c₁ = c₂ := hend a' b₁ b₂ c₁ c₂ hab₁ hbc₁ hab₂ hbc₂ (hfc₁.trans hfc₂.symm)
    subst hc_eq
    have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (hfb₁.symm.trans ((congrArg f h).trans hfb₂))
    let s' : H.Walk (f c₁) v := s.copy hfc₁.symm rfl
    let q₁ := (strongLiftWalk hf x r).append (.cons hab₁ (.cons hbc₁ (strongLiftWalk hf c₁ s')))
    let q₂ := (strongLiftWalk hf x r).append (.cons hab₂ (.cons hbc₂ (strongLiftWalk hf c₁ s')))
    have hsupp₁ : q₁.support.map f = (r.append (.cons hab (.cons hbc s))).support :=
      walk_support_append_map (strongLiftWalk_support_map hf x r) (by
        simp only [Walk.support_cons, List.map_cons, ha', hfb₁,
          strongLiftWalk_support_map hf c₁ s', s', walk_support_copy])
    have hsupp₂ : q₂.support.map f = (r.append (.cons hab' (.cons hb'c s))).support :=
      walk_support_append_map (strongLiftWalk_support_map hf x r) (by
        simp only [Walk.support_cons, List.map_cons, ha', hfb₂,
          strongLiftWalk_support_map hf c₁ s', s', walk_support_copy])
    refine ⟨(strongLiftWalkEndpoint_eq hf x hsupp₁).trans
      (strongLiftWalkEndpoint_eq hf x hsupp₂).symm, ?_⟩
    rw [strongLiftWalk_eq hf x hsupp₁, strongLiftWalk_eq hf x hsupp₂]
    exact walk_xHomotopic_copy_of_eq (strongLiftWalkEndpoint_eq hf x hsupp₁)
      (strongLiftWalkEndpoint_eq hf x hsupp₂) (.spider (Walk.spiderStep_def _ _ ▸
        ⟨a', b₁, b₂, c₁, strongLiftWalk hf x r, hab₁, hbc₁, hab₂, hbc₂,
          strongLiftWalk hf c₁ s', hb_ne, rfl, rfl⟩))

/-- The unique terminal vertex of the lift of `p : H.Walk (f x) v` starting at `x` along a
covering map `f : G →g H`. -/
noncomputable def Hom.IsCoveringMap.liftWalkEndpoint {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {v : W} (p : H.Walk (f x) v) : V :=
  strongLiftWalkEndpoint hf.isStrongCovering x p

/-- The unique lifted walk in `G` starting at `x` projecting to `p : H.Walk (f x) v` along a
covering map `f : G →g H`. -/
noncomputable def Hom.IsCoveringMap.liftWalk {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {v : W} (p : H.Walk (f x) v) : G.Walk x (hf.liftWalkEndpoint x p) :=
  strongLiftWalk hf.isStrongCovering x p

/-- The projected vertex sequence of `hf.liftWalk x p` equals `p.support`. -/
@[simp] theorem Hom.IsCoveringMap.liftWalk_support_map {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {v : W} (p : H.Walk (f x) v) : (hf.liftWalk x p).support.map f = p.support :=
  strongLiftWalk_support_map hf.isStrongCovering x p

/-- The endpoint of the unique lift of `p : H.Walk (f x) v` projects to `v`. -/
@[simp] theorem Hom.IsCoveringMap.liftWalkEndpoint_map {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {v : W} (p : H.Walk (f x) v) : f (hf.liftWalkEndpoint x p) = v :=
  strongLiftWalkEndpoint_map hf.isStrongCovering x p

/-- Projecting `hf.liftWalk x p` along `f` recovers `p` (up to endpoint transport). -/
theorem Hom.IsCoveringMap.liftWalk_map {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {v : W} (p : H.Walk (f x) v) :
    (hf.liftWalk x p).map f = p.copy rfl (hf.liftWalkEndpoint_map x p).symm :=
  walk_map_eq_copy_of_support_map rfl (hf.liftWalkEndpoint_map x p) (hf.liftWalk_support_map x p)

/-- Uniqueness of the lifted walk endpoint from support projection. -/
theorem Hom.IsCoveringMap.liftWalkEndpoint_eq_of_support_map {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {y : V} {v : W} {p : H.Walk (f x) v} {q : G.Walk x y}
    (hq : q.support.map f = p.support) : hf.liftWalkEndpoint x p = y :=
  strongLiftWalkEndpoint_eq hf.isStrongCovering x hq

/-- Uniqueness of the lifted walk from support projection. -/
theorem Hom.IsCoveringMap.liftWalk_eq_of_support_map {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {y : V} {v : W} {p : H.Walk (f x) v} {q : G.Walk x y}
    (hq : q.support.map f = p.support) :
    hf.liftWalk x p = q.copy rfl (hf.liftWalkEndpoint_eq_of_support_map x hq).symm :=
  strongLiftWalk_eq hf.isStrongCovering x hq

/-- Lifting the trivial walk at `f x` ends at `x`. -/
@[simp] theorem Hom.IsCoveringMap.liftWalkEndpoint_nil {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) : hf.liftWalkEndpoint x (.nil : H.Walk (f x) (f x)) = x :=
  hf.liftWalkEndpoint_eq_of_support_map x (q := .nil) (by simp)

/-- Endpoint of lifting `cons h p` agrees with lifting `p` from the lifted neighbor `y`. -/
theorem Hom.IsCoveringMap.liftWalkEndpoint_cons {f : G →g H} (hf : f.IsCoveringMap)
    (x y : V) {u v : W} (hxy : G.Adj x y) (hy : f y = u) (h : H.Adj (f x) u) (p : H.Walk u v) :
    hf.liftWalkEndpoint x (.cons h p) = hf.liftWalkEndpoint y (p.copy hy.symm rfl) :=
  hf.liftWalkEndpoint_eq_of_support_map x
    (q := Walk.cons hxy (hf.liftWalk y (p.copy hy.symm rfl)))
    (by simp only [Walk.support_cons, List.map_cons, hf.liftWalk_support_map, walk_support_copy])

/-- Endpoint of lifting a concatenated walk `p.append q`. -/
theorem Hom.IsCoveringMap.liftWalkEndpoint_append {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {u v : W} (p : H.Walk (f x) u) (q : H.Walk u v) :
    hf.liftWalkEndpoint x (p.append q) =
      hf.liftWalkEndpoint (hf.liftWalkEndpoint x p)
        (q.copy (hf.liftWalkEndpoint_map x p).symm rfl) :=
  hf.liftWalkEndpoint_eq_of_support_map x
    (q := (hf.liftWalk x p).append
      (hf.liftWalk (hf.liftWalkEndpoint x p) (q.copy (hf.liftWalkEndpoint_map x p).symm rfl)))
    (walk_support_append_map (hf.liftWalk_support_map x p)
      (by rw [hf.liftWalk_support_map, walk_support_copy]))

/-- Lifting a concatenated walk `p.append q` is the concatenation of the lifted walks. -/
theorem Hom.IsCoveringMap.liftWalk_append {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {u v : W} (p : H.Walk (f x) u) (q : H.Walk u v) :
    hf.liftWalk x (p.append q) =
      ((hf.liftWalk x p).append
        (hf.liftWalk (hf.liftWalkEndpoint x p)
          (q.copy (hf.liftWalkEndpoint_map x p).symm rfl))).copy
        rfl (hf.liftWalkEndpoint_append x p q).symm :=
  hf.liftWalk_eq_of_support_map x
    (walk_support_append_map (hf.liftWalk_support_map x p)
      (by rw [hf.liftWalk_support_map, walk_support_copy]))

/-- Lifting the projected walk `q.map f` starting at `x` ends at `y`. -/
@[simp] theorem Hom.IsCoveringMap.liftWalkEndpoint_map_self {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {y : V} (q : G.Walk x y) : hf.liftWalkEndpoint x (q.map f) = y :=
  hf.liftWalkEndpoint_eq_of_support_map x (q := q) (Walk.support_map f q).symm

/-- Lifting the projected walk `q.map f` starting at `x` recovers `q`. -/
theorem Hom.IsCoveringMap.liftWalk_map_self {f : G →g H} (hf : f.IsCoveringMap)
    (x : V) {y : V} (q : G.Walk x y) :
    hf.liftWalk x (q.map f) = q.copy rfl (hf.liftWalkEndpoint_map_self x q).symm :=
  hf.liftWalk_eq_of_support_map x (Walk.support_map f q).symm

/-- Homotopy lifting for endpoints along a homotopy covering map. -/
theorem Hom.IsHomotopyCoveringMap.liftWalkEndpoint_eq_of_xHomotopic {f : G →g H}
    (hf : f.IsHomotopyCoveringMap) (x : V) {v : W} {p₁ p₂ : H.Walk (f x) v}
    (h : p₁.XHomotopic p₂) :
    hf.isCoveringMap.liftWalkEndpoint x p₁ = hf.isCoveringMap.liftWalkEndpoint x p₂ :=
  (strongLiftWalk_xHomotopic_aux hf.isCoveringMap.isStrongCovering
    (Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mp hf).2 x h).1

/-- Homotopy lifting for walks along a homotopy covering map. -/
theorem Hom.IsHomotopyCoveringMap.liftWalk_xHomotopic {f : G →g H}
    (hf : f.IsHomotopyCoveringMap) (x : V) {v : W} {p₁ p₂ : H.Walk (f x) v}
    (h : p₁.XHomotopic p₂) :
    (hf.isCoveringMap.liftWalk x p₁).XHomotopic
      ((hf.isCoveringMap.liftWalk x p₂).copy rfl
        (hf.liftWalkEndpoint_eq_of_xHomotopic x h).symm) :=
  (strongLiftWalk_xHomotopic_aux hf.isCoveringMap.isStrongCovering
    (Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mp hf).2 x h).2

private lemma exists_mk_rel {G : SimpleGraph V} {u v : V}
    (a : RelHomotopyClass G fourCycleCell u v) :
    ∃ w : G.Walk u v, RelHomotopyClass.mk (C := fourCycleCell) w = a :=
  Quotient.inductionOn a fun w ↦ ⟨w, RelHomotopyClass.mk_def w⟩

/-- Every homotopy covering map induces an injective homomorphism on `timesFundamentalGroup`. -/
theorem Hom.IsHomotopyCoveringMap.mapTimesFundamentalGroup_injective {f : G →g H}
    (hf : f.IsHomotopyCoveringMap) (x : V) :
    Function.Injective (f.mapTimesFundamentalGroup x) := by
  intro a b hab
  obtain ⟨w₁, rfl⟩ := exists_mk_rel a; obtain ⟨w₂, rfl⟩ := exists_mk_rel b
  simp only [Hom.mapTimesFundamentalGroup_mk, timesFundamentalGroup_mk_eq_mk_iff] at hab ⊢
  have hlift := hf.liftWalk_xHomotopic x hab
  rw [hf.isCoveringMap.liftWalk_map_self x w₁, hf.isCoveringMap.liftWalk_map_self x w₂] at hlift
  exact walk_xHomotopic_of_copy (hf.isCoveringMap.liftWalkEndpoint_map_self x w₁)
    (hf.isCoveringMap.liftWalkEndpoint_map_self x w₂)
    (hf.liftWalkEndpoint_eq_of_xHomotopic x hab) hlift

/-- A closed walk `p` at `f x` lifts to a closed walk at `x` iff its class lies in the image of
`f.mapTimesFundamentalGroup x`. -/
theorem Hom.IsHomotopyCoveringMap.liftWalkEndpoint_eq_self_iff_mem_range {f : G →g H}
    (hf : f.IsHomotopyCoveringMap) (x : V) (p : H.Walk (f x) (f x)) :
    hf.isCoveringMap.liftWalkEndpoint x p = x ↔
      RelHomotopyClass.mk p ∈ (f.mapTimesFundamentalGroup x).range := by
  constructor
  · intro heq
    let q : G.Walk x x := (hf.isCoveringMap.liftWalk x p).copy rfl heq
    have hq_map : q.map f = p := walk_map_eq_copy_of_support_map rfl rfl
      (by dsimp only [q]; rw [walk_support_copy, hf.isCoveringMap.liftWalk_support_map])
    exact ⟨RelHomotopyClass.mk q, by rw [Hom.mapTimesFundamentalGroup_mk, hq_map]⟩
  · rintro ⟨a, ha⟩
    obtain ⟨q, rfl⟩ := exists_mk_rel a
    rw [Hom.mapTimesFundamentalGroup_mk, timesFundamentalGroup_mk_eq_mk_iff] at ha
    rw [← hf.liftWalkEndpoint_eq_of_xHomotopic x ha, hf.isCoveringMap.liftWalkEndpoint_map_self]

end WalkAndHomotopyLifting

/-! ### 3. Universal Homotopy Cover, Deck Action, Quotients, Classification, and Fiber Index -/

section UniversalCover

variable {V W : Type*}

private theorem relHomotopyClass_inv_comp {G : SimpleGraph V} {u v t : V}
    (a : RelHomotopyClass G fourCycleCell u v) (b : RelHomotopyClass G fourCycleCell v t) :
    (a.comp b).inv = b.inv.comp a.inv := by
  obtain ⟨w₁, rfl⟩ := exists_mk_rel a; obtain ⟨w₂, rfl⟩ := exists_mk_rel b
  rw [RelHomotopyClass.comp_mk, RelHomotopyClass.inv_mk, RelHomotopyClass.inv_mk,
    RelHomotopyClass.inv_mk, RelHomotopyClass.comp_mk, Walk.reverse_append]

private theorem relHomotopyClass_mk_cons_inv {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (RelHomotopyClass.mk (C := fourCycleCell) (.cons h .nil)).inv =
      RelHomotopyClass.mk (.cons h.symm .nil) := by rw [RelHomotopyClass.inv_mk]; rfl

private theorem relHomotopyClass_comp_mk_nil {G : SimpleGraph V} {u v : V}
    (α : RelHomotopyClass G fourCycleCell u v) : α.comp (RelHomotopyClass.mk .nil) = α := by
  rw [← RelHomotopyClass.id_def, RelHomotopyClass.comp_id]

private theorem relHomotopyClass_mk_nil_comp {G : SimpleGraph V} {u v : V}
    (α : RelHomotopyClass G fourCycleCell u v) : (RelHomotopyClass.mk .nil).comp α = α := by
  rw [← RelHomotopyClass.id_def, RelHomotopyClass.id_comp]

/-- Vertex type of the universal homotopy cover of `G` based at `v₀`: pairs `⟨fst, snd⟩` of a
vertex `fst : V` and a $\times$-homotopy class `snd` of walks from `v₀` to `fst`. -/
structure UniversalHomotopyCoverVert (G : SimpleGraph V) (v₀ : V) where
  /-- The underlying vertex in `G`. -/
  fst : V
  /-- The $\times$-homotopy class of walks in `G` from `v₀` to `fst`. -/
  snd : RelHomotopyClass G fourCycleCell v₀ fst

/-- Two universal cover vertices over the same vertex are equal if their walk classes agree. -/
theorem UniversalHomotopyCoverVert.ext_snd {G : SimpleGraph V} {v₀ v : V}
    {α β : RelHomotopyClass G fourCycleCell v₀ v} (h : α = β) :
    (⟨v, α⟩ : UniversalHomotopyCoverVert G v₀) = ⟨v, β⟩ :=
  congrArg (UniversalHomotopyCoverVert.mk v) h

/-- Injectivity of `UniversalHomotopyCoverVert.mk` in the second component. -/
theorem UniversalHomotopyCoverVert.snd_eq_of_eq {G : SimpleGraph V} {v₀ v : V}
    {α β : RelHomotopyClass G fourCycleCell v₀ v}
    (h : (⟨v, α⟩ : UniversalHomotopyCoverVert G v₀) = ⟨v, β⟩) : α = β := by cases h; rfl

/-- The universal homotopy covering graph $\widetilde{G}$ of `G` based at `v₀`. -/
def universalHomotopyCover (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph (UniversalHomotopyCoverVert G v₀) where
  Adj u v := ∃ h : G.Adj u.fst v.fst, u.snd.comp (RelHomotopyClass.mk (.cons h .nil)) = v.snd
  symm := ⟨fun u v ⟨h, hstep⟩ ↦ ⟨h.symm, by
    rw [← hstep, RelHomotopyClass.comp_assoc, ← relHomotopyClass_mk_cons_inv h,
      RelHomotopyClass.comp_inv, RelHomotopyClass.comp_id]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u.fst h⟩

/-- Adjacency characterization in `SimpleGraph.universalHomotopyCover`. -/
@[simp] theorem universalHomotopyCover_adj_iff {G : SimpleGraph V} {v₀ : V}
    {u v : UniversalHomotopyCoverVert G v₀} :
    (universalHomotopyCover G v₀).Adj u v ↔
      ∃ h : G.Adj u.fst v.fst, u.snd.comp (RelHomotopyClass.mk (.cons h .nil)) = v.snd := by rfl

/-- The canonical projection homomorphism from `universalHomotopyCover G v₀` to `G`. -/
@[expose] def universalHomotopyCoverProj (G : SimpleGraph V) (v₀ : V) :
    universalHomotopyCover G v₀ →g G where
  toFun u := u.fst
  map_rel' h := (universalHomotopyCover_adj_iff.mp h).1

/-- Evaluation of `SimpleGraph.universalHomotopyCoverProj`. -/
@[simp] theorem universalHomotopyCoverProj_apply {G : SimpleGraph V} {v₀ : V}
    (u : UniversalHomotopyCoverVert G v₀) : universalHomotopyCoverProj G v₀ u = u.fst := by rfl

/-- The canonical basepoint `⟨v₀, [nil]⟩` of `universalHomotopyCover G v₀`. -/
@[expose] def universalHomotopyCoverBase (G : SimpleGraph V) (v₀ : V) :
    UniversalHomotopyCoverVert G v₀ :=
  ⟨v₀, RelHomotopyClass.mk .nil⟩

/-- First coordinate of `universalHomotopyCoverBase G v₀` is `v₀`. -/
@[simp] theorem universalHomotopyCoverBase_fst (G : SimpleGraph V) (v₀ : V) :
    (universalHomotopyCoverBase G v₀).fst = v₀ := by rfl

/-- `universalHomotopyCoverProj` maps `universalHomotopyCoverBase` to `v₀`. -/
theorem universalHomotopyCoverProj_base (G : SimpleGraph V) (v₀ : V) :
    universalHomotopyCoverProj G v₀ (universalHomotopyCoverBase G v₀) = v₀ := by rfl

private def universalCoverLiftWalk (G : SimpleGraph V) (v₀ : V) :
    ∀ {u v : V} (α : RelHomotopyClass G fourCycleCell v₀ u) (w : G.Walk u v),
      (universalHomotopyCover G v₀).Walk ⟨u, α⟩ ⟨v, α.comp (RelHomotopyClass.mk w)⟩
  | _, _, α, .nil =>
    Walk.nil.copy rfl (UniversalHomotopyCoverVert.ext_snd (relHomotopyClass_comp_mk_nil α).symm)
  | u, _, α, .cons h w =>
    have step : (universalHomotopyCover G v₀).Adj ⟨u, α⟩
        ⟨_, α.comp (RelHomotopyClass.mk (.cons h .nil))⟩ :=
      universalHomotopyCover_adj_iff.mpr ⟨h, rfl⟩
    have hcomp : (α.comp (RelHomotopyClass.mk (.cons h .nil))).comp (RelHomotopyClass.mk w) =
        α.comp (RelHomotopyClass.mk (.cons h w)) := by
      rw [RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_mk]; rfl
    (Walk.cons step (universalCoverLiftWalk G v₀ _ w)).copy rfl
      (UniversalHomotopyCoverVert.ext_snd hcomp)

private lemma universalCoverLiftWalk_support_map (G : SimpleGraph V) (v₀ : V) :
    ∀ {u v : V} (α : RelHomotopyClass G fourCycleCell v₀ u) (w : G.Walk u v),
      (universalCoverLiftWalk G v₀ α w).support.map (universalHomotopyCoverProj G v₀) = w.support
  | _, _, _, .nil => by rw [universalCoverLiftWalk, walk_support_copy]; rfl
  | _, _, α, .cons h w => by
    rw [universalCoverLiftWalk, walk_support_copy, Walk.support_cons, List.map_cons,
      universalCoverLiftWalk_support_map G v₀ _ w]; rfl

private lemma universalCover_walk_comp_map {G : SimpleGraph V} {v₀ : V}
    {a b : UniversalHomotopyCoverVert G v₀} (q : (universalHomotopyCover G v₀).Walk a b) :
    a.snd.comp (RelHomotopyClass.mk (q.map (universalHomotopyCoverProj G v₀))) = b.snd := by
  induction q with
  | nil => exact relHomotopyClass_comp_mk_nil _
  | @cons a c b hadj q' ih =>
    have ⟨h, hstep⟩ := hadj
    have hq : (Walk.cons hadj q').map (universalHomotopyCoverProj G v₀) =
        (Walk.cons h .nil).append
          ((q'.map (universalHomotopyCoverProj G v₀)).copy rfl rfl) := rfl
    rw [hq, ← RelHomotopyClass.comp_mk, ← RelHomotopyClass.comp_assoc, hstep]; exact ih

private lemma isStrongCovering_universalHomotopyCoverProj (G : SimpleGraph V) (v₀ : V) :
    PaperLib.SimpleGraph.IsStrongCovering
      (universalHomotopyCover G v₀) G (universalHomotopyCoverProj G v₀) := by
  refine ⟨fun _ _ h ↦ h.1, fun u y h ↦ ?_⟩
  refine ⟨⟨y, u.snd.comp (RelHomotopyClass.mk (.cons h .nil))⟩, ⟨⟨h, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨y', β'⟩ ⟨⟨h', hstep⟩, hy'⟩
  change y' = y at hy'; subst hy'; exact UniversalHomotopyCoverVert.ext_snd hstep.symm

private lemma endpoint_universalHomotopyCoverProj (G : SimpleGraph V) (v₀ : V)
    (x y₁ y₂ z₁ z₂ : UniversalHomotopyCoverVert G v₀)
    (h₁ : (universalHomotopyCover G v₀).Adj x y₁) (h₂ : (universalHomotopyCover G v₀).Adj y₁ z₁)
    (h₃ : (universalHomotopyCover G v₀).Adj x y₂) (h₄ : (universalHomotopyCover G v₀).Adj y₂ z₂)
    (hproj : universalHomotopyCoverProj G v₀ z₁ = universalHomotopyCoverProj G v₀ z₂) :
    z₁ = z₂ := by
  rcases x with ⟨a, α⟩; rcases y₁ with ⟨b₁, β₁⟩; rcases y₂ with ⟨b₂, β₂⟩
  rcases z₁ with ⟨c₁, γ₁⟩; rcases z₂ with ⟨c₂, γ₂⟩
  change c₁ = c₂ at hproj; subst hproj
  obtain ⟨hab₁, hβ₁⟩ := h₁; obtain ⟨hbc₁, hγ₁⟩ := h₂
  obtain ⟨hab₂, hβ₂⟩ := h₃; obtain ⟨hbc₂, hγ₂⟩ := h₄
  dsimp only at hab₁ hβ₁ hbc₁ hγ₁ hab₂ hβ₂ hbc₂ hγ₂
  subst hβ₁; subst hγ₁; subst hβ₂; subst hγ₂
  have hhom : (Walk.cons hab₁ (.cons hbc₁ .nil)).XHomotopic (Walk.cons hab₂ (.cons hbc₂ .nil)) := by
    by_cases hb : b₁ = b₂
    · subst hb; exact .refl _
    · exact .spider (Walk.spiderStep_def _ _ ▸
        ⟨a, b₁, b₂, c₁, .nil, hab₁, hbc₁, hab₂, hbc₂, .nil, hb, rfl, rfl⟩)
  have hmk : RelHomotopyClass.mk (C := fourCycleCell) (Walk.cons hab₁ (.cons hbc₁ .nil)) =
      RelHomotopyClass.mk (Walk.cons hab₂ (.cons hbc₂ .nil)) :=
    RelHomotopyClass.mk_eq_mk_iff.mpr (Walk.xHomotopic_iff_relHomotopic_fourCycleCell.mp hhom)
  refine UniversalHomotopyCoverVert.ext_snd ?_
  rw [RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_mk,
    RelHomotopyClass.comp_mk]
  exact congrArg (α.comp ·) hmk

/-- The universal homotopy cover `universalHomotopyCover G v₀` is connected. -/
theorem universalHomotopyCover_connected (G : SimpleGraph V) (v₀ : V) :
    (universalHomotopyCover G v₀).Connected := by
  have hreach : ∀ u : UniversalHomotopyCoverVert G v₀,
      (universalHomotopyCover G v₀).Reachable (universalHomotopyCoverBase G v₀) u := by
    rintro ⟨v, α⟩; obtain ⟨w, rfl⟩ := exists_mk_rel α
    exact ⟨(universalCoverLiftWalk G v₀ (RelHomotopyClass.mk .nil) w).copy rfl
      (UniversalHomotopyCoverVert.ext_snd (relHomotopyClass_mk_nil_comp _))⟩
  exact @Connected.mk _ _ (fun u v ↦ (hreach u).symm.trans (hreach v))
    ⟨universalHomotopyCoverBase G v₀⟩

/-- For any connected graph `G`, `universalHomotopyCoverProj G v₀` is a homotopy covering map. -/
theorem isHomotopyCoveringMap_universalHomotopyCoverProj {G : SimpleGraph V} (v₀ : V)
    (hG : G.Connected) : (universalHomotopyCoverProj G v₀).IsHomotopyCoveringMap :=
  have : Nonempty (UniversalHomotopyCoverVert G v₀) := ⟨universalHomotopyCoverBase G v₀⟩
  Hom.isHomotopyCoveringMap_of_connected hG
    (isStrongCovering_universalHomotopyCoverProj G v₀).2
    (endpoint_universalHomotopyCoverProj G v₀)

/-- The universal homotopy cover has trivial $\times$-homotopy fundamental group. -/
theorem subsingleton_timesFundamentalGroup_universalHomotopyCover (G : SimpleGraph V) (v₀ : V) :
    Subsingleton
      (timesFundamentalGroup (universalHomotopyCover G v₀) (universalHomotopyCoverBase G v₀)) := by
  let u₀ := universalHomotopyCoverBase G v₀
  have hnil : ∀ w : (universalHomotopyCover G v₀).Walk u₀ u₀, w.XHomotopic .nil := fun w ↦ by
    have hmap : (w.map (universalHomotopyCoverProj G v₀)).XHomotopic .nil :=
      timesFundamentalGroup_mk_eq_mk_iff.mp
        ((relHomotopyClass_mk_nil_comp _).symm.trans (universalCover_walk_comp_map w))
    have hstrong := isStrongCovering_universalHomotopyCoverProj G v₀
    obtain ⟨heq, hlift⟩ := strongLiftWalk_xHomotopic_aux hstrong
      (endpoint_universalHomotopyCoverProj G v₀) u₀ hmap
    have hsupp_nil : (Walk.nil : (universalHomotopyCover G v₀).Walk u₀ u₀).support.map
        (universalHomotopyCoverProj G v₀) =
        (Walk.nil : G.Walk (universalHomotopyCoverProj G v₀ u₀)
          (universalHomotopyCoverProj G v₀ u₀)).support := rfl
    rw [strongLiftWalk_eq hstrong u₀ (Walk.support_map _ w).symm,
      strongLiftWalk_eq hstrong u₀ hsupp_nil] at hlift
    exact walk_xHomotopic_of_copy (strongLiftWalkEndpoint_eq hstrong u₀ (Walk.support_map _ w).symm)
      (strongLiftWalkEndpoint_eq hstrong u₀ hsupp_nil) heq hlift
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨w₁, rfl⟩ := exists_mk_rel a; obtain ⟨w₂, rfl⟩ := exists_mk_rel b
  exact timesFundamentalGroup_mk_eq_mk_iff.mpr ((hnil w₁).trans (hnil w₂).symm)

/-- The canonical lift `universalHomotopyCover G v₀ →g H` of `universalHomotopyCoverProj G v₀`
along a homotopy covering map `f : H →g G` sending `universalHomotopyCoverBase G v₀` to `x₀`. -/
noncomputable def universalHomotopyCoverLift {G : SimpleGraph V} {H : SimpleGraph W}
    {f : H →g G} (hf : f.IsHomotopyCoveringMap) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀) :
    universalHomotopyCover G v₀ →g H where
  toFun u := Quotient.liftOn u.snd
    (fun w ↦ hf.isCoveringMap.liftWalkEndpoint x₀ (w.copy hx₀.symm rfl))
    fun _ _ h ↦ by
      subst hx₀
      exact hf.liftWalkEndpoint_eq_of_xHomotopic x₀
        (Walk.xHomotopic_iff_relHomotopic_fourCycleCell.mpr h)
  map_rel' := by
    rintro ⟨u, α⟩ ⟨v, β⟩ ⟨h, hstep⟩
    obtain ⟨w, rfl⟩ := exists_mk_rel α
    have hβ : β = RelHomotopyClass.mk (w.append (.cons h .nil)) := by
      change (RelHomotopyClass.mk w).comp (RelHomotopyClass.mk (.cons h .nil)) = β at hstep
      rw [← hstep, RelHomotopyClass.comp_mk]
    rw [hβ]; subst hx₀
    dsimp only; rw [RelHomotopyClass.mk_def, RelHomotopyClass.mk_def]
    change H.Adj (hf.isCoveringMap.liftWalkEndpoint x₀ w)
      (hf.isCoveringMap.liftWalkEndpoint x₀ (w.append (.cons h .nil)))
    let y := hf.isCoveringMap.liftWalkEndpoint x₀ w
    have hy : f y = u := hf.isCoveringMap.liftWalkEndpoint_map x₀ w
    obtain ⟨z, ⟨hyz, hfz⟩, _⟩ := hf.isCoveringMap.2 y v (hy.symm ▸ h)
    have hstep_end : hf.isCoveringMap.liftWalkEndpoint x₀ (w.append (.cons h .nil)) = z := by
      rw [hf.isCoveringMap.liftWalkEndpoint_append]
      have hcp : ∀ {u' : V} (hu' : u' = u),
          (Walk.cons h .nil).copy hu'.symm rfl = Walk.cons (hu'.symm ▸ h) .nil := fun hu' ↦ by
        subst hu'; rfl
      rw [hcp hy, hf.isCoveringMap.liftWalkEndpoint_cons y z hyz hfz]
      exact hf.isCoveringMap.liftWalkEndpoint_eq_of_support_map z (q := .nil)
        (by rw [walk_support_copy]; simp [hfz])
    rwa [hstep_end]

/-- Evaluation of `SimpleGraph.universalHomotopyCoverLift` on a represented vertex. -/
theorem universalHomotopyCoverLift_mk {G : SimpleGraph V} {H : SimpleGraph W}
    {f : H →g G} (hf : f.IsHomotopyCoveringMap) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀)
    {v : V} (w : G.Walk v₀ v) :
    universalHomotopyCoverLift hf v₀ x₀ hx₀ ⟨v, RelHomotopyClass.mk w⟩ =
      hf.isCoveringMap.liftWalkEndpoint x₀ (w.copy hx₀.symm rfl) := by
  change Quotient.liftOn (RelHomotopyClass.mk w) _ _ = _; rw [RelHomotopyClass.mk_def]; rfl

/-- `universalHomotopyCoverLift` lifts `universalHomotopyCoverProj G v₀` through `f`. -/
@[simp] theorem universalHomotopyCoverLift_comp {G : SimpleGraph V} {H : SimpleGraph W}
    {f : H →g G} (hf : f.IsHomotopyCoveringMap) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀) :
    f.comp (universalHomotopyCoverLift hf v₀ x₀ hx₀) = universalHomotopyCoverProj G v₀ := by
  ext ⟨v, α⟩; obtain ⟨w, rfl⟩ := exists_mk_rel α
  change f (universalHomotopyCoverLift hf v₀ x₀ hx₀ ⟨v, RelHomotopyClass.mk w⟩) = v
  rw [universalHomotopyCoverLift_mk, hf.isCoveringMap.liftWalkEndpoint_map]

/-- `universalHomotopyCoverLift` sends the basepoint of the universal homotopy cover to `x₀`. -/
@[simp] theorem universalHomotopyCoverLift_base {G : SimpleGraph V} {H : SimpleGraph W}
    {f : H →g G} (hf : f.IsHomotopyCoveringMap) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀) :
    universalHomotopyCoverLift hf v₀ x₀ hx₀ (universalHomotopyCoverBase G v₀) = x₀ := by
  subst hx₀; rw [universalHomotopyCoverBase, universalHomotopyCoverLift_mk]
  exact hf.isCoveringMap.liftWalkEndpoint_nil x₀

/-- Universal property of `universalHomotopyCover`: every homotopy covering map `f : H →g G` with
`f x₀ = v₀` admits a unique pointed lift `ρ : universalHomotopyCover G v₀ →g H`. -/
theorem universalHomotopyCover_existsUnique_lift {G : SimpleGraph V} {H : SimpleGraph W}
    {f : H →g G} (hf : f.IsHomotopyCoveringMap) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀) :
    ∃! ρ : universalHomotopyCover G v₀ →g H,
      f.comp ρ = universalHomotopyCoverProj G v₀ ∧
        ρ (universalHomotopyCoverBase G v₀) = x₀ := by
  refine ⟨universalHomotopyCoverLift hf v₀ x₀ hx₀,
    ⟨universalHomotopyCoverLift_comp hf v₀ x₀ hx₀, universalHomotopyCoverLift_base hf v₀ x₀ hx₀⟩,
    fun ρ ⟨hcomp, hbase⟩ ↦ ?_⟩
  ext ⟨v, α⟩; obtain ⟨w, rfl⟩ := exists_mk_rel α
  rw [universalHomotopyCoverLift_mk]
  let qU := (universalCoverLiftWalk G v₀ (RelHomotopyClass.mk .nil) w).copy rfl
    (UniversalHomotopyCoverVert.ext_snd (relHomotopyClass_mk_nil_comp _))
  have hbase' : ρ ⟨v₀, RelHomotopyClass.mk .nil⟩ = x₀ := hbase
  let qH : H.Walk x₀ (ρ ⟨v, RelHomotopyClass.mk w⟩) := (qU.map ρ).copy hbase' rfl
  have hsupp : qH.support.map f = (w.copy hx₀.symm rfl).support := by
    dsimp only [qH, qU]; rw [walk_support_copy, Walk.support_map, List.map_map]
    have hfc : f ∘ ρ = universalHomotopyCoverProj G v₀ := funext (DFunLike.congr_fun hcomp)
    rw [hfc, walk_support_copy, universalCoverLiftWalk_support_map, walk_support_copy]
  exact (hf.isCoveringMap.liftWalkEndpoint_eq_of_support_map x₀ hsupp).symm

/-- If `H` is connected, the universal lift `universalHomotopyCoverLift hf v₀ x₀ hx₀` is itself a
homotopy covering map. -/
theorem isHomotopyCoveringMap_universalHomotopyCoverLift {G : SimpleGraph V} {H : SimpleGraph W}
    {f : H →g G} (hf : f.IsHomotopyCoveringMap) (hH : H.Connected) (v₀ : V) (x₀ : W)
    (hx₀ : f x₀ = v₀) : (universalHomotopyCoverLift hf v₀ x₀ hx₀).IsHomotopyCoveringMap := by
  let ρ := universalHomotopyCoverLift hf v₀ x₀ hx₀
  have hfρ : ∀ u, f (ρ u) = u.fst :=
    DFunLike.congr_fun (universalHomotopyCoverLift_comp hf v₀ x₀ hx₀)
  have : Nonempty (UniversalHomotopyCoverVert G v₀) := ⟨universalHomotopyCoverBase G v₀⟩
  refine Hom.isHomotopyCoveringMap_of_connected hH (fun u y huy ↦ ?_)
    (fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ heq ↦ ?_)
  · have hfy : G.Adj u.fst (f y) := hfρ u ▸ f.map_rel huy
    let v : UniversalHomotopyCoverVert G v₀ :=
      ⟨f y, u.snd.comp (RelHomotopyClass.mk (.cons hfy .nil))⟩
    have huv : (universalHomotopyCover G v₀).Adj u v := ⟨hfy, rfl⟩
    have hρv : ρ v = y := by
      obtain ⟨_, _, huniq⟩ := hf.isCoveringMap.2 (ρ u) (f y) (f.map_rel huy)
      exact (huniq (ρ v) ⟨ρ.map_rel huv, hfρ v⟩).trans (huniq y ⟨huy, rfl⟩).symm
    refine ⟨v, ⟨huv, hρv⟩, fun v' ⟨huv', hρv'⟩ ↦ ?_⟩
    obtain ⟨_, _, huniq⟩ := (isStrongCovering_universalHomotopyCoverProj G v₀).2 u (f y) hfy
    exact (huniq v' ⟨huv', (hfρ v').symm.trans (congrArg f hρv')⟩).trans
      (huniq v ⟨huv, rfl⟩).symm
  · exact endpoint_universalHomotopyCoverProj G v₀ x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄
      ((hfρ z₁).symm.trans ((congrArg f heq).trans (hfρ z₂)))

end UniversalCover

section DeckActionAndQuotient

variable {V : Type*} {G : SimpleGraph V} {v₀ : V}

/-- Deck action of `timesFundamentalGroup G v₀` on `UniversalHomotopyCoverVert G v₀` by
pre-concatenation of walk homotopy classes. -/
@[expose] def universalHomotopyCoverAct (g : timesFundamentalGroup G v₀)
    (u : UniversalHomotopyCoverVert G v₀) : UniversalHomotopyCoverVert G v₀ :=
  ⟨u.fst, g.comp u.snd⟩

/-- First coordinate of `universalHomotopyCoverAct g u` equals `u.1`. -/
@[simp] theorem universalHomotopyCoverAct_fst (g : timesFundamentalGroup G v₀)
    (u : UniversalHomotopyCoverVert G v₀) : (universalHomotopyCoverAct g u).fst = u.fst := by rfl

/-- Canonical `MulAction` of `timesFundamentalGroup G v₀` on `UniversalHomotopyCoverVert G v₀`. -/
instance instMulActionTimesFundamentalGroupUniversalHomotopyCoverVert
    (G : SimpleGraph V) (v₀ : V) :
    MulAction (timesFundamentalGroup G v₀) (UniversalHomotopyCoverVert G v₀) where
  smul := universalHomotopyCoverAct
  one_smul u := UniversalHomotopyCoverVert.ext_snd (by
    change (RelHomotopyClass.id v₀).comp u.snd = u.snd; exact RelHomotopyClass.id_comp u.snd)
  mul_smul g₁ g₂ u := UniversalHomotopyCoverVert.ext_snd (RelHomotopyClass.comp_assoc g₁ g₂ u.snd)

/-- Definitional unfolding of the `timesFundamentalGroup` action on `UniversalHomotopyCoverVert`. -/
theorem universalHomotopyCover_smul_def (g : timesFundamentalGroup G v₀)
    (u : UniversalHomotopyCoverVert G v₀) : g • u = universalHomotopyCoverAct g u := by rfl

/-- The identity element acts trivially under `universalHomotopyCoverAct`. -/
theorem universalHomotopyCoverAct_one (u : UniversalHomotopyCoverVert G v₀) :
    universalHomotopyCoverAct 1 u = u :=
  one_smul (timesFundamentalGroup G v₀) u

/-- Multiplication compatibility of `universalHomotopyCoverAct`. -/
theorem universalHomotopyCoverAct_mul (g₁ g₂ : timesFundamentalGroup G v₀)
    (u : UniversalHomotopyCoverVert G v₀) :
    universalHomotopyCoverAct (g₁ * g₂) u =
      universalHomotopyCoverAct g₁ (universalHomotopyCoverAct g₂ u) :=
  mul_smul g₁ g₂ u

/-- The deck action preserves the projection to `G`. -/
theorem universalHomotopyCoverProj_act (g : timesFundamentalGroup G v₀)
    (u : UniversalHomotopyCoverVert G v₀) :
    universalHomotopyCoverProj G v₀ (universalHomotopyCoverAct g u) =
      universalHomotopyCoverProj G v₀ u := by rfl

/-- The deck action acts by graph automorphisms on `universalHomotopyCover G v₀`. -/
theorem universalHomotopyCover_adj_act_iff (g : timesFundamentalGroup G v₀)
    {u v : UniversalHomotopyCoverVert G v₀} :
    (universalHomotopyCover G v₀).Adj (universalHomotopyCoverAct g u)
        (universalHomotopyCoverAct g v) ↔ (universalHomotopyCover G v₀).Adj u v := by
  have hfwd : ∀ (a : timesFundamentalGroup G v₀) {x y : UniversalHomotopyCoverVert G v₀},
      (universalHomotopyCover G v₀).Adj x y →
        (universalHomotopyCover G v₀).Adj (universalHomotopyCoverAct a x)
          (universalHomotopyCoverAct a y) := by
    rintro a ⟨x, α⟩ ⟨y, β⟩ ⟨h, hstep⟩
    exact ⟨h, by
      change (a.comp α).comp (RelHomotopyClass.mk (.cons h .nil)) = a.comp β
      rw [RelHomotopyClass.comp_assoc, hstep]⟩
  refine ⟨fun h ↦ ?_, hfwd g⟩
  have h' := hfwd g⁻¹ h
  rwa [← universalHomotopyCoverAct_mul, ← universalHomotopyCoverAct_mul, inv_mul_cancel,
    universalHomotopyCoverAct_one, universalHomotopyCoverAct_one] at h'

/-- The deck action of `timesFundamentalGroup G v₀` on `UniversalHomotopyCoverVert G v₀` is free. -/
theorem universalHomotopyCoverAct_free (g : timesFundamentalGroup G v₀)
    (u : UniversalHomotopyCoverVert G v₀) (h : universalHomotopyCoverAct g u = u) : g = 1 := by
  rcases u with ⟨v, α⟩
  have h2 : g.comp α = α := UniversalHomotopyCoverVert.snd_eq_of_eq h
  calc g = g.comp (RelHomotopyClass.id v₀) := (RelHomotopyClass.comp_id g).symm
    _ = g.comp (α.comp α.inv) := by rw [RelHomotopyClass.comp_inv]
    _ = (g.comp α).comp α.inv := (RelHomotopyClass.comp_assoc g α α.inv).symm
    _ = α.comp α.inv := by rw [h2]
    _ = 1 := RelHomotopyClass.comp_inv α

/-- Orbit equivalence relation on `UniversalHomotopyCoverVert G v₀` induced by a subgroup
`S : Subgroup (timesFundamentalGroup G v₀)`. -/
@[expose] def homotopyCoverSetoid (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) : Setoid (UniversalHomotopyCoverVert G v₀) where
  r u₁ u₂ := ∃ s ∈ S, universalHomotopyCoverAct s u₁ = u₂
  iseqv :=
    { refl := fun u ↦ ⟨1, S.one_mem, universalHomotopyCoverAct_one u⟩
      symm := fun ⟨s, hs, h⟩ ↦ ⟨s⁻¹, S.inv_mem hs, by
        rw [← h, ← universalHomotopyCoverAct_mul, inv_mul_cancel, universalHomotopyCoverAct_one]⟩
      trans := fun ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ ↦ ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, by
        rw [universalHomotopyCoverAct_mul, h₁, h₂]⟩ }

/-- Vertex type of the quotient homotopy cover corresponding to `S ≤ timesFundamentalGroup G v₀`.
-/
@[expose] def HomotopyCoverQuotientVert (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) : Type _ :=
  Quotient (homotopyCoverSetoid G v₀ S)

/-- Canonical quotient map `UniversalHomotopyCoverVert G v₀ → HomotopyCoverQuotientVert G v₀ S`. -/
@[expose] def homotopyCoverQuotientMk (S : Subgroup (timesFundamentalGroup G v₀))
    (u : UniversalHomotopyCoverVert G v₀) : HomotopyCoverQuotientVert G v₀ S :=
  Quotient.mk (homotopyCoverSetoid G v₀ S) u

private lemma exists_mk_quot {S : Subgroup (timesFundamentalGroup G v₀)}
    (q : HomotopyCoverQuotientVert G v₀ S) :
    ∃ u : UniversalHomotopyCoverVert G v₀, homotopyCoverQuotientMk S u = q :=
  Quotient.inductionOn q fun u ↦ ⟨u, rfl⟩

/-- Two universal cover vertices have the same quotient image iff they lie in the same `S`-orbit. -/
@[simp] theorem homotopyCoverQuotientMk_eq_iff (S : Subgroup (timesFundamentalGroup G v₀))
    {u₁ u₂ : UniversalHomotopyCoverVert G v₀} :
    homotopyCoverQuotientMk S u₁ = homotopyCoverQuotientMk S u₂ ↔
      ∃ s ∈ S, universalHomotopyCoverAct s u₁ = u₂ :=
  Quotient.eq (r := homotopyCoverSetoid G v₀ S)

/-- Elements of `S` act trivially on `HomotopyCoverQuotientVert G v₀ S`. -/
@[simp] theorem homotopyCoverQuotientMk_act (S : Subgroup (timesFundamentalGroup G v₀))
    {s : timesFundamentalGroup G v₀} (hs : s ∈ S) (u : UniversalHomotopyCoverVert G v₀) :
    homotopyCoverQuotientMk S (universalHomotopyCoverAct s u) = homotopyCoverQuotientMk S u :=
  (homotopyCoverQuotientMk_eq_iff S).mpr ⟨s⁻¹, S.inv_mem hs, by
    rw [← universalHomotopyCoverAct_mul, inv_mul_cancel, universalHomotopyCoverAct_one]⟩

/-- The canonical basepoint of `HomotopyCoverQuotientVert G v₀ S`. -/
@[expose] def homotopyCoverQuotientBase (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) : HomotopyCoverQuotientVert G v₀ S :=
  homotopyCoverQuotientMk S (universalHomotopyCoverBase G v₀)

/-- The quotient homotopy cover graph $\widetilde{G} / S$ on `HomotopyCoverQuotientVert G v₀ S`. -/
def homotopyCoverQuotient (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) :
    SimpleGraph (HomotopyCoverQuotientVert G v₀ S) where
  Adj q₁ q₂ := ∃ u₁ u₂ : UniversalHomotopyCoverVert G v₀,
    homotopyCoverQuotientMk S u₁ = q₁ ∧ homotopyCoverQuotientMk S u₂ = q₂ ∧
      (universalHomotopyCover G v₀).Adj u₁ u₂
  symm := ⟨fun _ _ ⟨u₁, u₂, h₁, h₂, hadj⟩ ↦ ⟨u₂, u₁, h₂, h₁, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨u₁, u₂, h₁, h₂, hadj⟩ ↦ by
    obtain ⟨s, _, hs⟩ := (homotopyCoverQuotientMk_eq_iff S).mp (h₁.trans h₂.symm)
    have heq : u₁.fst = u₂.fst :=
      (universalHomotopyCoverAct_fst s u₁).symm.trans (congrArg UniversalHomotopyCoverVert.fst hs)
    exact G.loopless.irrefl u₁.fst (heq ▸ hadj.1)⟩

/-- Adjacency characterization in `homotopyCoverQuotient G v₀ S` on represented vertices. -/
theorem homotopyCoverQuotient_adj_mk_iff (S : Subgroup (timesFundamentalGroup G v₀))
    {u₁ u₂ : UniversalHomotopyCoverVert G v₀} :
    (homotopyCoverQuotient G v₀ S).Adj (homotopyCoverQuotientMk S u₁)
        (homotopyCoverQuotientMk S u₂) ↔
      ∃ s ∈ S, (universalHomotopyCover G v₀).Adj u₁ (universalHomotopyCoverAct s u₂) := by
  constructor
  · rintro ⟨u₁', u₂', h₁, h₂, hadj⟩
    obtain ⟨s₁, hs₁, rfl⟩ := (homotopyCoverQuotientMk_eq_iff S).mp h₁
    obtain ⟨s₂, hs₂, rfl⟩ := (homotopyCoverQuotientMk_eq_iff S).mp h₂.symm
    exact ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, by
      rw [universalHomotopyCoverAct_mul]; exact (universalHomotopyCover_adj_act_iff s₁).mpr hadj⟩
  · rintro ⟨s, hs, hadj⟩
    exact ⟨u₁, universalHomotopyCoverAct s u₂, rfl, homotopyCoverQuotientMk_act S hs u₂, hadj⟩

/-- Canonical quotient homomorphism `universalHomotopyCover G v₀ →g homotopyCoverQuotient G v₀ S`.
-/
def homotopyCoverQuotientMap (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) :
    universalHomotopyCover G v₀ →g homotopyCoverQuotient G v₀ S where
  toFun := homotopyCoverQuotientMk S
  map_rel' h := ⟨_, _, rfl, rfl, h⟩

/-- Evaluation of `SimpleGraph.homotopyCoverQuotientMap`. -/
@[simp] theorem homotopyCoverQuotientMap_apply (S : Subgroup (timesFundamentalGroup G v₀))
    (u : UniversalHomotopyCoverVert G v₀) :
    homotopyCoverQuotientMap G v₀ S u = homotopyCoverQuotientMk S u := by rfl

/-- The canonical covering projection `homotopyCoverQuotient G v₀ S →g G`. -/
@[expose] def homotopyCoverQuotientProj (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) : homotopyCoverQuotient G v₀ S →g G where
  toFun := Quotient.lift (universalHomotopyCoverProj G v₀) fun u₁ _ ⟨s, _, hs⟩ ↦
    (universalHomotopyCoverAct_fst s u₁).symm.trans (congrArg UniversalHomotopyCoverVert.fst hs)
  map_rel' := by rintro _ _ ⟨_, _, rfl, rfl, hadj⟩; exact hadj.1

/-- `homotopyCoverQuotientProj` maps `homotopyCoverQuotientMk S u` to `u.1`. -/
@[simp] theorem homotopyCoverQuotientProj_mk (S : Subgroup (timesFundamentalGroup G v₀))
    (u : UniversalHomotopyCoverVert G v₀) :
    homotopyCoverQuotientProj G v₀ S (homotopyCoverQuotientMk S u) = u.fst := by rfl

/-- `homotopyCoverQuotientProj` maps `homotopyCoverQuotientBase` to `v₀`. -/
@[simp] theorem homotopyCoverQuotientProj_base (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) :
    homotopyCoverQuotientProj G v₀ S (homotopyCoverQuotientBase G v₀ S) = v₀ := by rfl

private lemma isStrongCovering_homotopyCoverQuotientProj (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) :
    PaperLib.SimpleGraph.IsStrongCovering
      (homotopyCoverQuotient G v₀ S) G (homotopyCoverQuotientProj G v₀ S) := by
  refine ⟨fun _ _ h ↦ (homotopyCoverQuotientProj G v₀ S).map_rel h, fun q y h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_mk_quot q; change G.Adj u.fst y at h
  let v : UniversalHomotopyCoverVert G v₀ := ⟨y, u.snd.comp (RelHomotopyClass.mk (.cons h .nil))⟩
  refine ⟨homotopyCoverQuotientMk S v, ⟨⟨u, v, rfl, rfl, ⟨h, rfl⟩⟩, rfl⟩, fun q' ⟨hq', hy'⟩ ↦ ?_⟩
  obtain ⟨u', rfl⟩ := exists_mk_quot q'
  obtain ⟨s, hs, hadj⟩ := (homotopyCoverQuotient_adj_mk_iff S).mp hq'; change u'.fst = y at hy'
  obtain ⟨_, _, huniq⟩ := (isStrongCovering_universalHomotopyCoverProj G v₀).2 u y h
  rw [← (huniq _ ⟨hadj, hy'⟩).trans (huniq v ⟨⟨h, rfl⟩, rfl⟩).symm,
    homotopyCoverQuotientMk_act S hs]

private lemma endpoint_homotopyCoverQuotientProj (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀))
    (q q₁ q₂ r₁ r₂ : HomotopyCoverQuotientVert G v₀ S)
    (h₁ : (homotopyCoverQuotient G v₀ S).Adj q q₁)
    (h₂ : (homotopyCoverQuotient G v₀ S).Adj q₁ r₁)
    (h₃ : (homotopyCoverQuotient G v₀ S).Adj q q₂)
    (h₄ : (homotopyCoverQuotient G v₀ S).Adj q₂ r₂)
    (hproj : homotopyCoverQuotientProj G v₀ S r₁ = homotopyCoverQuotientProj G v₀ S r₂) :
    r₁ = r₂ := by
  obtain ⟨u, rfl⟩ := exists_mk_quot q
  obtain ⟨u₁', rfl⟩ := exists_mk_quot q₁; obtain ⟨u₂', rfl⟩ := exists_mk_quot q₂
  obtain ⟨z₁', rfl⟩ := exists_mk_quot r₁; obtain ⟨z₂', rfl⟩ := exists_mk_quot r₂
  obtain ⟨s₁, hs₁, hu₁⟩ := (homotopyCoverQuotient_adj_mk_iff S).mp h₁
  obtain ⟨t₁, ht₁, hz₁⟩ := (homotopyCoverQuotient_adj_mk_iff S).mp
    (by rwa [← homotopyCoverQuotientMk_act S hs₁ u₁'] at h₂)
  obtain ⟨s₂, hs₂, hu₂⟩ := (homotopyCoverQuotient_adj_mk_iff S).mp h₃
  obtain ⟨t₂, ht₂, hz₂⟩ := (homotopyCoverQuotient_adj_mk_iff S).mp
    (by rwa [← homotopyCoverQuotientMk_act S hs₂ u₂'] at h₄)
  have hz_eq := endpoint_universalHomotopyCoverProj G v₀ u
    (universalHomotopyCoverAct s₁ u₁') (universalHomotopyCoverAct s₂ u₂')
    (universalHomotopyCoverAct t₁ z₁') (universalHomotopyCoverAct t₂ z₂')
    hu₁ hz₁ hu₂ hz₂ (by simpa [universalHomotopyCoverProj_act] using hproj)
  rw [← homotopyCoverQuotientMk_act S ht₁ z₁', hz_eq, homotopyCoverQuotientMk_act S ht₂ z₂']

/-- Every subgroup quotient cover `homotopyCoverQuotient G v₀ S` is connected. -/
theorem homotopyCoverQuotient_connected (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) : (homotopyCoverQuotient G v₀ S).Connected := by
  have hreach : ∀ q : HomotopyCoverQuotientVert G v₀ S,
      (homotopyCoverQuotient G v₀ S).Reachable (homotopyCoverQuotientBase G v₀ S) q := fun q ↦ by
    obtain ⟨u, rfl⟩ := exists_mk_quot q
    obtain ⟨w⟩ := (universalHomotopyCover_connected G v₀) (universalHomotopyCoverBase G v₀) u
    exact ⟨w.map (homotopyCoverQuotientMap G v₀ S)⟩
  exact @Connected.mk _ _ (fun q₁ q₂ ↦ (hreach q₁).symm.trans (hreach q₂))
    ⟨homotopyCoverQuotientBase G v₀ S⟩

/-- For any connected graph `G`, `homotopyCoverQuotientProj G v₀ S` is a homotopy covering map. -/
theorem isHomotopyCoveringMap_homotopyCoverQuotientProj (v₀ : V) (hG : G.Connected)
    (S : Subgroup (timesFundamentalGroup G v₀)) :
    (homotopyCoverQuotientProj G v₀ S).IsHomotopyCoveringMap :=
  have : Nonempty (HomotopyCoverQuotientVert G v₀ S) := ⟨homotopyCoverQuotientBase G v₀ S⟩
  Hom.isHomotopyCoveringMap_of_connected hG
    (isStrongCovering_homotopyCoverQuotientProj G v₀ S).2
    (endpoint_homotopyCoverQuotientProj G v₀ S)

/-- The image of the fundamental group of `homotopyCoverQuotient G v₀ S` under
`homotopyCoverQuotientProj G v₀ S` equals `S`. -/
theorem homotopyCoverQuotientProj_range_eq (G : SimpleGraph V) (v₀ : V)
    (S : Subgroup (timesFundamentalGroup G v₀)) :
    ((homotopyCoverQuotientProj G v₀ S).mapTimesFundamentalGroup
      (homotopyCoverQuotientBase G v₀ S)).range = S := by
  let π := homotopyCoverQuotientProj G v₀ S; let q₀ := homotopyCoverQuotientBase G v₀ S
  let hstrong := isStrongCovering_homotopyCoverQuotientProj G v₀ S
  refine Subgroup.ext fun (g : timesFundamentalGroup G v₀) ↦ ?_
  obtain ⟨p, rfl⟩ := exists_mk_rel g
  let qU := (universalCoverLiftWalk G v₀ (RelHomotopyClass.mk .nil) p).copy rfl
    (UniversalHomotopyCoverVert.ext_snd (relHomotopyClass_mk_nil_comp _))
  let qQ := qU.map (homotopyCoverQuotientMap G v₀ S)
  have hqQ_supp : qQ.support.map π = p.support := by
    dsimp only [qQ, qU]; rw [Walk.support_map, List.map_map]
    have hcomp : π ∘ homotopyCoverQuotientMap G v₀ S = universalHomotopyCoverProj G v₀ :=
      funext (homotopyCoverQuotientProj_mk S)
    rw [hcomp, walk_support_copy, universalCoverLiftWalk_support_map]
  have hend_p : strongLiftWalkEndpoint hstrong q₀ p =
      homotopyCoverQuotientMk S ⟨v₀, RelHomotopyClass.mk p⟩ :=
    strongLiftWalkEndpoint_eq hstrong q₀ hqQ_supp
  constructor
  · rintro ⟨a, ha⟩; obtain ⟨w, rfl⟩ := exists_mk_rel a
    rw [Hom.mapTimesFundamentalGroup_mk] at ha
    let p' : G.Walk (π q₀) (π q₀) := p.copy rfl rfl
    have ha' : (w.map π).XHomotopic p' := timesFundamentalGroup_mk_eq_mk_iff.mp ha
    have heq_end := (strongLiftWalk_xHomotopic_aux hstrong
      (endpoint_homotopyCoverQuotientProj G v₀ S) q₀ ha').1
    have hend_w : strongLiftWalkEndpoint hstrong q₀ (w.map π) = q₀ :=
      strongLiftWalkEndpoint_eq hstrong q₀ (Walk.support_map π w).symm
    obtain ⟨s, hs, hact⟩ := (homotopyCoverQuotientMk_eq_iff S).mp
      (hend_p.symm.trans (heq_end.symm.trans hend_w))
    have hmul : s * RelHomotopyClass.mk p = 1 :=
      (UniversalHomotopyCoverVert.snd_eq_of_eq hact).trans (relFundamentalGroup_one v₀).symm
    rw [eq_inv_of_mul_eq_one_right hmul]; exact S.inv_mem hs
  · intro hpS
    have hmk_eq : homotopyCoverQuotientMk S ⟨v₀, RelHomotopyClass.mk p⟩ = q₀ := by
      have hact : universalHomotopyCoverAct (RelHomotopyClass.mk p)
          (universalHomotopyCoverBase G v₀) = ⟨v₀, RelHomotopyClass.mk p⟩ :=
        UniversalHomotopyCoverVert.ext_snd (relHomotopyClass_comp_mk_nil _)
      rw [← hact]; exact homotopyCoverQuotientMk_act S hpS (universalHomotopyCoverBase G v₀)
    have hstart : homotopyCoverQuotientMap G v₀ S ⟨v₀, RelHomotopyClass.mk .nil⟩ = q₀ := rfl
    have hend : homotopyCoverQuotientMap G v₀ S ⟨v₀, RelHomotopyClass.mk p⟩ = q₀ := hmk_eq
    let w : (homotopyCoverQuotient G v₀ S).Walk q₀ q₀ := qQ.copy hstart hend
    have hw_map : w.map π = p := walk_map_eq_copy_of_support_map rfl rfl
      (by dsimp only [w]; rw [walk_support_copy, hqQ_supp]; rfl)
    exact ⟨RelHomotopyClass.mk w, by rw [Hom.mapTimesFundamentalGroup_mk, hw_map]; rfl⟩

end DeckActionAndQuotient

section ClassificationAndFibers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma liftWalkEndpoint_eq_of_eq {f : H →g G} (hf : f.IsCoveringMap) {x₁ x₂ : W} {v : V}
    (hx : x₁ = x₂) (p : G.Walk (f x₂) v) :
    hf.liftWalkEndpoint x₁ (p.copy (congrArg f hx).symm rfl) = hf.liftWalkEndpoint x₂ p := by
  subst hx; rfl

private lemma universalHomotopyCoverLift_eq_iff {f : H →g G} (hf : f.IsHomotopyCoveringMap)
    (x₀ : W) {u₁ u₂ : UniversalHomotopyCoverVert G (f x₀)} :
    universalHomotopyCoverLift hf (f x₀) x₀ rfl u₁ =
        universalHomotopyCoverLift hf (f x₀) x₀ rfl u₂ ↔
      ∃ s ∈ (f.mapTimesFundamentalGroup x₀).range, universalHomotopyCoverAct s u₁ = u₂ := by
  rcases u₁ with ⟨v₁, α₁⟩; rcases u₂ with ⟨v₂, α₂⟩
  obtain ⟨w₁, rfl⟩ := exists_mk_rel α₁; obtain ⟨w₂, rfl⟩ := exists_mk_rel α₂
  rw [universalHomotopyCoverLift_mk, universalHomotopyCoverLift_mk]
  change hf.isCoveringMap.liftWalkEndpoint x₀ w₁ = hf.isCoveringMap.liftWalkEndpoint x₀ w₂ ↔ _
  constructor
  · intro heq
    have hv : v₁ = v₂ := (hf.isCoveringMap.liftWalkEndpoint_map x₀ w₁).symm.trans
      ((congrArg f heq).trans (hf.isCoveringMap.liftWalkEndpoint_map x₀ w₂))
    subst hv
    let c : H.Walk x₀ x₀ := ((hf.isCoveringMap.liftWalk x₀ w₂).copy rfl heq.symm).append
      (hf.isCoveringMap.liftWalk x₀ w₁).reverse
    have hc_map : c.map f = w₂.append w₁.reverse := walk_map_eq_copy_of_support_map rfl rfl
      (walk_support_append_map
        (by rw [walk_support_copy, hf.isCoveringMap.liftWalk_support_map])
        (by rw [Walk.support_reverse, Walk.support_reverse, List.map_reverse,
          hf.isCoveringMap.liftWalk_support_map]))
    refine ⟨RelHomotopyClass.mk (w₂.append w₁.reverse),
      ⟨RelHomotopyClass.mk c, by rw [Hom.mapTimesFundamentalGroup_mk, hc_map]⟩,
      UniversalHomotopyCoverVert.ext_snd ?_⟩
    change (RelHomotopyClass.mk (w₂.append w₁.reverse)).comp (RelHomotopyClass.mk w₁) =
      RelHomotopyClass.mk w₂
    rw [← RelHomotopyClass.comp_mk, RelHomotopyClass.comp_assoc, ← RelHomotopyClass.inv_mk,
      RelHomotopyClass.inv_comp, RelHomotopyClass.comp_id]
  · rintro ⟨s, hs, hact⟩; obtain ⟨p, rfl⟩ := exists_mk_rel s
    have hv : v₁ = v₂ := (universalHomotopyCoverAct_fst _ _).symm.trans
      (congrArg UniversalHomotopyCoverVert.fst hact)
    subst hv
    have hcomp : (RelHomotopyClass.mk (C := fourCycleCell) p).comp (RelHomotopyClass.mk w₁) =
        RelHomotopyClass.mk w₂ := UniversalHomotopyCoverVert.snd_eq_of_eq hact
    have hhom : (p.append w₁).XHomotopic w₂ :=
      Walk.xHomotopic_iff_relHomotopic_fourCycleCell.mpr
        (RelHomotopyClass.mk_eq_mk_iff.mp (by rwa [RelHomotopyClass.comp_mk] at hcomp))
    have hp_end := (hf.liftWalkEndpoint_eq_self_iff_mem_range x₀ p).mpr hs
    rw [← hf.liftWalkEndpoint_eq_of_xHomotopic x₀ hhom, hf.isCoveringMap.liftWalkEndpoint_append]
    exact (liftWalkEndpoint_eq_of_eq hf.isCoveringMap hp_end w₁).symm

/-- A deck transformation `g ∈ Π(G, f x₀)` stabilizes the universal lift pointwise iff `g` lies
in the image of `f.mapTimesFundamentalGroup x₀`. -/
theorem universalHomotopyCoverLift_act_eq_iff {f : H →g G} (hf : f.IsHomotopyCoveringMap)
    (x₀ : W) (g : timesFundamentalGroup G (f x₀)) :
    (∀ u : UniversalHomotopyCoverVert G (f x₀),
      universalHomotopyCoverLift hf (f x₀) x₀ rfl (universalHomotopyCoverAct g u) =
        universalHomotopyCoverLift hf (f x₀) x₀ rfl u) ↔
      g ∈ (f.mapTimesFundamentalGroup x₀).range := by
  constructor
  · intro h
    obtain ⟨s, hs, hact⟩ :=
      (universalHomotopyCoverLift_eq_iff hf x₀).mp (h (universalHomotopyCoverBase G (f x₀))).symm
    have hgs : g⁻¹ * s = 1 := universalHomotopyCoverAct_free (g⁻¹ * s)
      (universalHomotopyCoverBase G (f x₀)) (by
        rw [universalHomotopyCoverAct_mul, hact, ← universalHomotopyCoverAct_mul, inv_mul_cancel,
          universalHomotopyCoverAct_one])
    rwa [eq_of_inv_mul_eq_one hgs]
  · intro hg u; exact ((universalHomotopyCoverLift_eq_iff hf x₀).mpr ⟨g, hg, rfl⟩).symm

/-- The image subgroup of `f.mapTimesFundamentalGroup x₀` equals the pointwise stabilizer of the
universal lift. -/
theorem range_mapTimesFundamentalGroup_eq_stabilizer {f : H →g G} (hf : f.IsHomotopyCoveringMap)
    (x₀ : W) :
    ((f.mapTimesFundamentalGroup x₀).range : Set (timesFundamentalGroup G (f x₀))) =
      {g | ∀ u : UniversalHomotopyCoverVert G (f x₀),
        universalHomotopyCoverLift hf (f x₀) x₀ rfl (universalHomotopyCoverAct g u) =
          universalHomotopyCoverLift hf (f x₀) x₀ rfl u} :=
  Set.ext fun g ↦ (universalHomotopyCoverLift_act_eq_iff hf x₀ g).symm

/-- Classification of connected homotopy covers: every connected homotopy covering map `f : H →g G`
based at `x₀` is isomorphic over `G` to `homotopyCoverQuotient G (f x₀) S`, where
`S = (f.mapTimesFundamentalGroup x₀).range`. -/
noncomputable def homotopyCoverQuotientIsoOfConnected {f : H →g G} (hf : f.IsHomotopyCoveringMap)
    (hH : H.Connected) (x₀ : W) :
    homotopyCoverQuotient G (f x₀) (f.mapTimesFundamentalGroup x₀).range ≃g H := by
  let S := (f.mapTimesFundamentalGroup x₀).range
  let ρ := universalHomotopyCoverLift hf (f x₀) x₀ rfl
  have hρ_cov := isHomotopyCoveringMap_universalHomotopyCoverLift hf hH (f x₀) x₀ rfl
  let eFun : HomotopyCoverQuotientVert G (f x₀) S → W :=
    Quotient.lift ρ fun _ _ h ↦ (universalHomotopyCoverLift_eq_iff hf x₀).mpr h
  have hinj : Function.Injective eFun := fun q₁ q₂ h ↦ by
    obtain ⟨u₁, rfl⟩ := exists_mk_quot q₁; obtain ⟨u₂, rfl⟩ := exists_mk_quot q₂
    exact (homotopyCoverQuotientMk_eq_iff S).mpr ((universalHomotopyCoverLift_eq_iff hf x₀).mp h)
  have hsurj : Function.Surjective eFun := fun y ↦ by
    obtain ⟨u, rfl⟩ := hρ_cov.1 y; exact ⟨homotopyCoverQuotientMk S u, rfl⟩
  refine { toEquiv := Equiv.ofBijective eFun ⟨hinj, hsurj⟩, map_rel_iff' := fun {q₁ q₂} ↦ ?_ }
  obtain ⟨u₁, rfl⟩ := exists_mk_quot q₁; obtain ⟨u₂, rfl⟩ := exists_mk_quot q₂
  change H.Adj (ρ u₁) (ρ u₂) ↔
    (homotopyCoverQuotient G (f x₀) S).Adj (homotopyCoverQuotientMk S u₁)
      (homotopyCoverQuotientMk S u₂)
  constructor
  · intro hadj
    obtain ⟨u₂', ⟨hu₁₂', hρu₂'⟩, _⟩ := hρ_cov.isCoveringMap.2 u₁ (ρ u₂) hadj
    exact ⟨u₁, u₂', rfl,
      (homotopyCoverQuotientMk_eq_iff S).mpr ((universalHomotopyCoverLift_eq_iff hf x₀).mp hρu₂'),
      hu₁₂'⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [← (universalHomotopyCoverLift_eq_iff hf x₀).mpr ((homotopyCoverQuotientMk_eq_iff S).mp ha),
      ← (universalHomotopyCoverLift_eq_iff hf x₀).mpr ((homotopyCoverQuotientMk_eq_iff S).mp hb)]
    exact ρ.map_rel hab

/-- `homotopyCoverQuotientIsoOfConnected` commutes with the covering projections to `G`. -/
@[simp] theorem homotopyCoverQuotientIsoOfConnected_proj {f : H →g G} (hf : f.IsHomotopyCoveringMap)
    (hH : H.Connected) (x₀ : W)
    (q : HomotopyCoverQuotientVert G (f x₀) (f.mapTimesFundamentalGroup x₀).range) :
    f (homotopyCoverQuotientIsoOfConnected hf hH x₀ q) =
      homotopyCoverQuotientProj G (f x₀) (f.mapTimesFundamentalGroup x₀).range q := by
  obtain ⟨u, rfl⟩ := exists_mk_quot q
  exact DFunLike.congr_fun (universalHomotopyCoverLift_comp hf (f x₀) x₀ rfl) u

/-- `homotopyCoverQuotientIsoOfConnected` maps the quotient basepoint to `x₀`. -/
@[simp] theorem homotopyCoverQuotientIsoOfConnected_base {f : H →g G} (hf : f.IsHomotopyCoveringMap)
    (hH : H.Connected) (x₀ : W) :
    homotopyCoverQuotientIsoOfConnected hf hH x₀
      (homotopyCoverQuotientBase G (f x₀) (f.mapTimesFundamentalGroup x₀).range) = x₀ :=
  universalHomotopyCoverLift_base hf (f x₀) x₀ rfl

/-- Uniqueness of the universal homotopy cover: any connected homotopy cover `f : H →g G` with
trivial $\times$-homotopy fundamental group at `x₀` is isomorphic over `G` to
`universalHomotopyCover G v₀`. -/
noncomputable def universalHomotopyCoverIsoOfSimplyConnected {f : H →g G}
    (hf : f.IsHomotopyCoveringMap) (hH : H.Connected) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀)
    (hsc : Subsingleton (timesFundamentalGroup H x₀)) : universalHomotopyCover G v₀ ≃g H := by
  let ρ := universalHomotopyCoverLift hf v₀ x₀ hx₀
  have hρ_cov := isHomotopyCoveringMap_universalHomotopyCoverLift hf hH v₀ x₀ hx₀
  have hinj : Function.Injective ρ := by
    subst hx₀; intro u₁ u₂ h
    obtain ⟨_, ⟨a, rfl⟩, hact⟩ := (universalHomotopyCoverLift_eq_iff hf x₀).mp h
    rw [Subsingleton.elim a 1, map_one, universalHomotopyCoverAct_one] at hact; exact hact
  refine
    { toEquiv := Equiv.ofBijective ρ ⟨hinj, hρ_cov.1⟩
      map_rel_iff' := fun {u₁ u₂} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ρ.map_rel hadj⟩ }
  obtain ⟨u₂', ⟨hu₁₂', hρu₂'⟩, _⟩ := hρ_cov.isCoveringMap.2 u₁ (ρ u₂) hadj
  rwa [hinj hρu₂'] at hu₁₂'

/-- `universalHomotopyCoverIsoOfSimplyConnected` commutes with the covering projections to `G`. -/
@[simp] theorem universalHomotopyCoverIsoOfSimplyConnected_proj {f : H →g G}
    (hf : f.IsHomotopyCoveringMap) (hH : H.Connected) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀)
    (hsc : Subsingleton (timesFundamentalGroup H x₀)) (u : UniversalHomotopyCoverVert G v₀) :
    f (universalHomotopyCoverIsoOfSimplyConnected hf hH v₀ x₀ hx₀ hsc u) =
      universalHomotopyCoverProj G v₀ u :=
  DFunLike.congr_fun (universalHomotopyCoverLift_comp hf v₀ x₀ hx₀) u

/-- `universalHomotopyCoverIsoOfSimplyConnected` maps the basepoint to `x₀`. -/
@[simp] theorem universalHomotopyCoverIsoOfSimplyConnected_base {f : H →g G}
    (hf : f.IsHomotopyCoveringMap) (hH : H.Connected) (v₀ : V) (x₀ : W) (hx₀ : f x₀ = v₀)
    (hsc : Subsingleton (timesFundamentalGroup H x₀)) :
    universalHomotopyCoverIsoOfSimplyConnected hf hH v₀ x₀ hx₀ hsc
      (universalHomotopyCoverBase G v₀) = x₀ :=
  universalHomotopyCoverLift_base hf v₀ x₀ hx₀

/-- Every fiber of the universal homotopy cover over `v` is in bijection with
`timesFundamentalGroup G v₀`. -/
noncomputable def universalHomotopyCoverFiberEquiv (v₀ : V) (hG : G.Connected) (v : V) :
    {u : UniversalHomotopyCoverVert G v₀ // universalHomotopyCoverProj G v₀ u = v} ≃
      timesFundamentalGroup G v₀ :=
  let α₀ : RelHomotopyClass G fourCycleCell v₀ v := RelHomotopyClass.mk (hG v₀ v).some
  { toFun := fun ⟨⟨_, β⟩, hw⟩ ↦ (hw ▸ β : RelHomotopyClass G fourCycleCell v₀ v).comp α₀.inv
    invFun := fun g ↦ ⟨⟨v, g.comp α₀⟩, rfl⟩
    left_inv := fun ⟨⟨w, β⟩, hw⟩ ↦ by
      change w = v at hw; subst hw
      exact Subtype.ext (UniversalHomotopyCoverVert.ext_snd (by
        dsimp only
        rw [RelHomotopyClass.comp_assoc, RelHomotopyClass.inv_comp, RelHomotopyClass.comp_id]))
    right_inv := fun g ↦ by
      dsimp only
      rw [RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_inv, RelHomotopyClass.comp_id] }

/-- The vertex set of `universalHomotopyCover G v₀` of a connected graph `G` is in bijection with
`V × timesFundamentalGroup G v₀`. -/
noncomputable def universalHomotopyCoverVertEquiv (v₀ : V) (hG : G.Connected) :
    UniversalHomotopyCoverVert G v₀ ≃ V × timesFundamentalGroup G v₀ where
  toFun u := (u.fst, u.snd.comp (RelHomotopyClass.mk (hG v₀ u.fst).some).inv)
  invFun p := ⟨p.1, p.2.comp (RelHomotopyClass.mk (hG v₀ p.1).some)⟩
  left_inv := fun ⟨_, _⟩ ↦ UniversalHomotopyCoverVert.ext_snd (by
    dsimp only
    rw [RelHomotopyClass.comp_assoc, RelHomotopyClass.inv_comp, RelHomotopyClass.comp_id])
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by
    dsimp only
    rw [RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_inv, RelHomotopyClass.comp_id])

/-- Every fiber of `homotopyCoverQuotient G v₀ S` over `v` is in bijection with
`timesFundamentalGroup G v₀ ⧸ S`. -/
noncomputable def homotopyCoverQuotientFiberEquiv {v₀ : V} (hG : G.Connected)
    (S : Subgroup (timesFundamentalGroup G v₀)) (v : V) :
    {q : HomotopyCoverQuotientVert G v₀ S // homotopyCoverQuotientProj G v₀ S q = v} ≃
      (timesFundamentalGroup G v₀ ⧸ S) := by
  let α : ∀ w : V, RelHomotopyClass G fourCycleCell v₀ w := fun w ↦
    RelHomotopyClass.mk (hG v₀ w).some
  let toQuotAll : HomotopyCoverQuotientVert G v₀ S → (timesFundamentalGroup G v₀ ⧸ S) :=
    Quotient.lift (fun u ↦ (QuotientGroup.mk ((α u.fst).comp u.snd.inv) :
      timesFundamentalGroup G v₀ ⧸ S))
      fun ⟨w₁, β₁⟩ ⟨w₂, β₂⟩ ⟨s, hs, hact⟩ ↦ by
        have hw : w₁ = w₂ := (universalHomotopyCoverAct_fst s _).symm.trans
          (congrArg UniversalHomotopyCoverVert.fst hact)
        subst hw; have hβ : s.comp β₁ = β₂ := UniversalHomotopyCoverVert.snd_eq_of_eq hact; subst hβ
        rw [QuotientGroup.eq]
        have hcalc : ((α w₁).comp β₁.inv)⁻¹ * ((α w₁).comp (s.comp β₁).inv) = s⁻¹ := by
          change ((α w₁).comp β₁.inv).inv.comp ((α w₁).comp (s.comp β₁).inv) = s.inv
          rw [relHomotopyClass_inv_comp, relHomotopyClass_inv_comp, RelHomotopyClass.inv_inv,
            RelHomotopyClass.comp_assoc, ← RelHomotopyClass.comp_assoc (α w₁).inv (α w₁),
            RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp, ← RelHomotopyClass.comp_assoc,
            RelHomotopyClass.comp_inv, RelHomotopyClass.id_comp]
        rw [hcalc]; exact S.inv_mem hs
  let fromQuot : (timesFundamentalGroup G v₀ ⧸ S) →
      {q : HomotopyCoverQuotientVert G v₀ S // homotopyCoverQuotientProj G v₀ S q = v} :=
    Quotient.lift (fun g ↦ ⟨homotopyCoverQuotientMk S ⟨v, g⁻¹.comp (α v)⟩, rfl⟩)
      fun g₁ g₂ hrel ↦ by
        apply Subtype.ext; rw [homotopyCoverQuotientMk_eq_iff]
        have hs : g₁⁻¹ * g₂ ∈ S := QuotientGroup.leftRel_apply.mp hrel
        refine ⟨(g₁⁻¹ * g₂)⁻¹, S.inv_mem hs, UniversalHomotopyCoverVert.ext_snd ?_⟩
        change ((g₁⁻¹ * g₂)⁻¹).comp (g₁⁻¹.comp (α v)) = g₂⁻¹.comp (α v)
        rw [← RelHomotopyClass.comp_assoc]
        change ((g₁⁻¹ * g₂)⁻¹ * g₁⁻¹).comp (α v) = g₂⁻¹.comp (α v)
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  refine
    { toFun := fun q ↦ toQuotAll q.val
      invFun := fromQuot
      left_inv := fun ⟨q, hq⟩ ↦ by
        obtain ⟨⟨w, β⟩, rfl⟩ := exists_mk_quot q; change w = v at hq; subst hq
        apply Subtype.ext
        change homotopyCoverQuotientMk S ⟨w, ((α w).comp β.inv)⁻¹.comp (α w)⟩ =
          homotopyCoverQuotientMk S ⟨w, β⟩
        congr 1; refine UniversalHomotopyCoverVert.ext_snd ?_
        change ((α w).comp β.inv).inv.comp (α w) = β
        rw [relHomotopyClass_inv_comp, RelHomotopyClass.inv_inv, RelHomotopyClass.comp_assoc,
          RelHomotopyClass.inv_comp, RelHomotopyClass.comp_id]
      right_inv := fun c ↦ Quotient.inductionOn c fun g ↦ by
        change (QuotientGroup.mk ((α v).comp (g⁻¹.comp (α v)).inv) :
          timesFundamentalGroup G v₀ ⧸ S) = QuotientGroup.mk g
        congr 1
        rw [relHomotopyClass_inv_comp, ← RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_inv,
          RelHomotopyClass.id_comp]; exact RelHomotopyClass.inv_inv g }

/-- Every fiber of a connected homotopy covering map `f : H →g G` over `v : V` is in bijection
with `timesFundamentalGroup G (f x₀) ⧸ (f.mapTimesFundamentalGroup x₀).range`. -/
noncomputable def Hom.IsHomotopyCoveringMap.fiberEquivQuotient {f : H →g G}
    (hf : f.IsHomotopyCoveringMap) (hH : H.Connected) (x₀ : W) (v : V) :
    {x : W // f x = v} ≃
      (timesFundamentalGroup G (f x₀) ⧸ (f.mapTimesFundamentalGroup x₀).range) := by
  have hG : G.Connected := by
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨f x₀⟩
    obtain ⟨x, rfl⟩ := hf.1 a; obtain ⟨y, rfl⟩ := hf.1 b; obtain ⟨w⟩ := hH x y; exact ⟨w.map f⟩
  let e := homotopyCoverQuotientIsoOfConnected hf hH x₀
  let fiberIso : {x : W // f x = v} ≃
      {q : HomotopyCoverQuotientVert G (f x₀) (f.mapTimesFundamentalGroup x₀).range //
        homotopyCoverQuotientProj G (f x₀) (f.mapTimesFundamentalGroup x₀).range q = v} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e.symm x, by
        rw [← homotopyCoverQuotientIsoOfConnected_proj hf hH x₀ (e.symm x),
          e.apply_symm_apply, hx]⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨e q, by rw [homotopyCoverQuotientIsoOfConnected_proj hf hH x₀ q, hq]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.apply_symm_apply x)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (e.symm_apply_apply q) }
  exact fiberIso.trans (homotopyCoverQuotientFiberEquiv hG (f.mapTimesFundamentalGroup x₀).range v)

end ClassificationAndFibers

/-! ### 4. Nontrivial Separating Witnesses -/

section Witnesses

/-- The modulo-$3$ projection $C_6 \to K_3$ is a non-injective homotopy covering map. -/
theorem exists_nontrivial_homotopyCoveringMap :
    ∃ f : cycleGraph 6 →g (⊤ : SimpleGraph (Fin 3)),
      f.IsHomotopyCoveringMap ∧ ¬ Function.Injective f := by
  let f : cycleGraph 6 →g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      map_rel' := fun {a b} hab ↦
        (by decide : ∀ x y : Fin 6, (cycleGraph 6).Adj x y →
          (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠
            ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩) a b hab }
  have hex : ∀ x : Fin 6, ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj (f x) u →
      ((cycleGraph 6).Adj x (x + 1) ∧ f (x + 1) = u) ∨
        ((cycleGraph 6).Adj x (x - 1) ∧ f (x - 1) = u) := by decide
  have huniq : ∀ x y₁ y₂ : Fin 6, (cycleGraph 6).Adj x y₁ → (cycleGraph 6).Adj x y₂ →
      f y₁ = f y₂ → y₁ = y₂ := by decide
  have htwo : ∀ x y z : Fin 6, (cycleGraph 6).Adj x y → (cycleGraph 6).Adj y z →
      z = x ∨ z = x + 2 ∨ z = x + 4 := by decide
  have hend : ∀ x z₁ z₂ : Fin 6, (z₁ = x ∨ z₁ = x + 2 ∨ z₁ = x + 4) →
      (z₂ = x ∨ z₂ = x + 2 ∨ z₂ = x + 4) → f z₁ = f z₂ → z₁ = z₂ := by decide
  refine ⟨f, Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u; exact ⟨⟨u.val, by omega⟩, Fin.ext (by change u.val % 3 = u.val; omega)⟩
  · intro x u hxu
    rcases hex x u hxu with ⟨h1, hf1⟩ | ⟨h1, hf1⟩
    · exact ⟨x + 1, ⟨h1, hf1⟩, fun y ⟨hy, hfy⟩ ↦ huniq x y (x + 1) hy h1 (hfy.trans hf1.symm)⟩
    · exact ⟨x - 1, ⟨h1, hf1⟩, fun y ⟨hy, hfy⟩ ↦ huniq x y (x - 1) hy h1 (hfy.trans hf1.symm)⟩
  · intro x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz
    exact hend x z₁ z₂ (htwo x y₁ z₁ h₁ h₂) (htwo x y₂ z₂ h₃ h₄) hfz
  · intro hinj; exact (by decide : (0 : Fin 6) ≠ 3) (hinj (by decide : f 0 = f 3))

/-- The modulo-$4$ projection $C_8 \to C_4$ is a covering map that is not a homotopy covering map
(the $2$-step walks `0 → 1 → 2` and `0 → 7 → 6` have distinct endpoints with the same image). -/
theorem exists_coveringMap_not_homotopyCoveringMap :
    ∃ f : cycleGraph 8 →g cycleGraph 4, f.IsCoveringMap ∧ ¬ f.IsHomotopyCoveringMap := by
  let f : cycleGraph 8 →g cycleGraph 4 :=
    { toFun := fun i ↦ ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
      map_rel' := fun {a b} hab ↦
        (by decide : ∀ x y : Fin 8, (cycleGraph 8).Adj x y →
          (cycleGraph 4).Adj ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
            ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩) a b hab }
  have hex : ∀ x : Fin 8, ∀ u : Fin 4, (cycleGraph 4).Adj (f x) u →
      ((cycleGraph 8).Adj x (x + 1) ∧ f (x + 1) = u) ∨
        ((cycleGraph 8).Adj x (x - 1) ∧ f (x - 1) = u) := by decide
  have hnb : ∀ x y : Fin 8, (cycleGraph 8).Adj x y → y = x + 1 ∨ y = x - 1 := by decide
  have hne : ∀ x : Fin 8, f (x + 1) ≠ f (x - 1) := by decide
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro u; exact ⟨⟨u.val, by omega⟩, Fin.ext (by change u.val % 4 = u.val; omega)⟩
  · intro x u hxu
    rcases hex x u hxu with ⟨h1, hf1⟩ | ⟨h1, hf1⟩
    · refine ⟨x + 1, ⟨h1, hf1⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
      rcases hnb x y hy with rfl | rfl
      · rfl
      · exact absurd (hf1.trans hfy.symm) (hne x)
    · refine ⟨x - 1, ⟨h1, hf1⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
      rcases hnb x y hy with rfl | rfl
      · exact absurd (hfy.trans hf1.symm) (hne x)
      · rfl
  · intro hhom
    have h26 : (2 : Fin 8) = 6 := (Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint.mp
      hhom).2 0 1 7 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (2 : Fin 8) ≠ 6) h26

end Witnesses

end SimpleGraph
