module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

/-!
# Fast-Robber Cops and Robbers on Digraphs, Out-Closure, and Treewidth Upper Bound

This module develops the $(1, s)$ and $(1, \infty)$ fast-robber Cops and Robbers pursuit game on
directed graphs (`Digraph V`, permitting self-loops) and undirected simple graphs (`SimpleGraph V`),
building on `PaperLib.Combinatorics.Digraph.{Boundary,Components}` and
`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`:

1. **Cop-avoiding directed walks and forward reachability**:
   `Digraph.AvoidWalk`, self-loop elimination, duplicate-free directed path reduction,
   `Digraph.RobberReachable`, `Digraph.forwardReachable` ($R(x, X)$), and out-closure
   (`Digraph.extBoundary_forwardReachable_subset`,
   `Digraph.extBoundary_biUnion_forwardReachable_subset`).
2. **Fast-robber Cops and Robbers game $(1, s)$ and $(1, \infty)$**:
   `Digraph.IsLegalCopMove`, `Digraph.CopCapturesFrom`, `Digraph.IsCopWin`,
   `Digraph.fastCopNumber`, `SimpleGraph.fastCopNumber`, speed monotonicity, loopless and
   isomorphism invariance, robber evasion invariants (`Digraph.not_copCapturesFrom_of_invariant`,
   `Digraph.lt_fastCopNumber_of_invariant`), and `Digraph.CopCapturesFrom.of_walk_phase`.
3. **Alon--Mehrabian treewidth upper bound**:
   `SimpleGraph.Connected.isCopWin_of_hasTreewidthLe`,
   `SimpleGraph.Connected.fastCopNumber_le_treewidth_add_one`, and
   `SimpleGraph.Connected.fastCopNumber_le_pathwidth_add_one`.
4. **Nontrivial witnesses**:
   complete graphs (`SimpleGraph.fastCopNumber_top`, `SimpleGraph.fastCopNumber_top_fin3`) and
   the directed 3-cycle `Digraph.cycleFinThree` (`Digraph.fastCopNumber_cycleFinThree`).

### Boundary regimes
On an empty vertex type `V`, `Fin 0 → V` is inhabited while `Fin k → V` is empty for `k ≥ 1`, so
`D.IsCopWin s 0` holds and `D.fastCopNumber s = 0`. Thus `IsCopWin.mono_cops`,
`fastCopNumber_le_iff`, `one_le_fastCopNumber`, and `lt_fastCopNumber_of_invariant` require
`[Nonempty V]`, whereas `isCopWin_fastCopNumber`, `fastCopNumber_le_natCard`,
`fastCopNumber_mono_speed`, `fastCopNumber_loopless`, and isomorphism invariance hold on all
`[Finite V]`.

## Main declarations

- `Digraph.AvoidWalk`, `Digraph.AvoidWalk.exists_nodup_path`, `Digraph.avoidWalk_of_isChain`,
  `Digraph.exists_avoidWalk_le_iff_exists_nodup_path`
- `Digraph.RobberReachable`, `Digraph.forwardReachable`,
  `Digraph.extBoundary_forwardReachable_subset`,
  `Digraph.extBoundary_biUnion_forwardReachable_subset`
- `Digraph.IsLegalCopMove`, `Digraph.CopCapturesFrom`, `Digraph.IsCopWin`,
  `Digraph.fastCopNumber`, `SimpleGraph.fastCopNumber`
- `Digraph.not_copCapturesFrom_of_invariant`, `Digraph.not_isCopWin_of_invariant`,
  `Digraph.lt_fastCopNumber_of_invariant`, `Digraph.CopCapturesFrom.of_walk_phase`
- `SimpleGraph.Connected.isCopWin_of_hasTreewidthLe`,
  `SimpleGraph.Connected.fastCopNumber_le_treewidth_add_one`,
  `SimpleGraph.Connected.fastCopNumber_le_pathwidth_add_one`
- `SimpleGraph.fastCopNumber_top`, `SimpleGraph.fastCopNumber_top_fin3`,
  `Digraph.isCopWin_cycleFinThree_two`, `Digraph.not_isCopWin_cycleFinThree_one`,
  `Digraph.fastCopNumber_cycleFinThree`
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### Section 1: Cop-Avoiding Directed Walks and Forward Reachability -/

section AvoidWalkAndReachability
variable {V W : Type*}

/-- `D.AvoidWalk X n u v` holds when there is a directed walk of length `n` in `D` from `u` to `v`
whose vertices all lie outside the forbidden set `X`. -/
inductive AvoidWalk (D : Digraph V) (X : Set V) : ℕ → V → V → Prop
  | refl {u : V} (hu : u ∉ X) : AvoidWalk D X 0 u u
  | step {n : ℕ} {u v w : V} (hu : u ∉ X) (huv : D.Adj u v)
      (hvw : AvoidWalk D X n v w) : AvoidWalk D X (n + 1) u w

/-- The starting vertex of a cop-avoiding walk lies outside `X`. -/
theorem AvoidWalk.left_notMem {D : Digraph V} {X : Set V} {n : ℕ} {u v : V}
    (h : D.AvoidWalk X n u v) : u ∉ X := by
  cases h with | refl hu => exact hu | step hu _ _ => exact hu

/-- The ending vertex of a cop-avoiding walk lies outside `X`. -/
theorem AvoidWalk.right_notMem {D : Digraph V} {X : Set V} {n : ℕ} {u v : V}
    (h : D.AvoidWalk X n u v) : v ∉ X := by
  induction h with | refl hu => exact hu | step _ _ _ ih => exact ih

@[simp, grind =] theorem avoidWalk_zero_iff {D : Digraph V} {X : Set V} {u v : V} :
    D.AvoidWalk X 0 u v ↔ u = v ∧ u ∉ X := by
  refine ⟨fun h ↦ ?_, fun ⟨heq, hu⟩ ↦ heq ▸ .refl hu⟩
  cases h with | refl hu => exact ⟨rfl, hu⟩

/-- Concatenation of cop-avoiding walks adds their lengths. -/
theorem AvoidWalk.trans {D : Digraph V} {X : Set V} {m n : ℕ} {u v w : V}
    (h₁ : D.AvoidWalk X m u v) (h₂ : D.AvoidWalk X n v w) : D.AvoidWalk X (m + n) u w := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hu huv _ ih => rw [Nat.succ_add]; exact .step hu huv (ih h₂)

/-- Cop-avoiding walks are antitone in the forbidden set `X`. -/
theorem AvoidWalk.anti {D : Digraph V} {X Y : Set V} {n : ℕ} {u v : V}
    (hsub : Y ⊆ X) (h : D.AvoidWalk X n u v) : D.AvoidWalk Y n u v := by
  induction h with
  | refl hu => exact .refl fun hy ↦ hu (hsub hy)
  | step hu huv _ ih => exact .step (fun hy ↦ hu (hsub hy)) huv ih

/-- Cop-avoiding walks are monotone with respect to spanning subdigraph inclusion. -/
theorem AvoidWalk.mono {D₁ D₂ : Digraph V} {X : Set V} {n : ℕ} {u v : V}
    (hle : D₁ ≤ D₂) (h : D₁.AvoidWalk X n u v) : D₂.AvoidWalk X n u v := by
  induction h with
  | refl hu => exact .refl hu
  | step hu huv _ ih => exact .step hu (hle huv) ih

/-- Self-loops can be excised from a cop-avoiding walk without increasing its length. -/
theorem AvoidWalk.loopless_exists_le {D : Digraph V} {X : Set V} {n : ℕ} {u v : V}
    (h : D.AvoidWalk X n u v) : ∃ m ≤ n, D.loopless.AvoidWalk X m u v := by
  induction h with
  | refl hu => exact ⟨0, le_rfl, .refl hu⟩
  | @step n u v w hu huv _ ih =>
    obtain ⟨m, hm, hwalk⟩ := ih
    by_cases heq : u = v
    · subst heq; exact ⟨m, hm.trans (Nat.le_succ n), hwalk⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm, .step hu ⟨huv, heq⟩ hwalk⟩

/-- Digraph isomorphisms preserve and reflect cop-avoiding walks of each length. -/
theorem Iso.avoidWalk_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {X : Set V} {n : ℕ}
    {u v : V} : E.AvoidWalk (φ '' X) n (φ u) (φ v) ↔ D.AvoidWalk X n u v := by
  constructor
  · intro h
    suffices ∀ {m : ℕ} {a b : W},
        E.AvoidWalk (φ '' X) m a b → D.AvoidWalk X m (φ.symm a) (φ.symm b) by
      simpa only [φ.symm_apply_apply] using this h
    intro m a b hab
    induction hab with
    | refl ha => exact .refl fun hx ↦ ha ⟨φ.symm _, hx, φ.apply_symm_apply _⟩
    | step ha hab' _ ih =>
      refine .step (fun hx ↦ ha ⟨φ.symm _, hx, φ.apply_symm_apply _⟩) ?_ ih
      exact φ.map_rel_iff.mp (by simpa only [φ.apply_symm_apply] using hab')
  · intro h
    induction h with
    | refl hu => exact .refl fun ⟨x, hx, hfx⟩ ↦ hu (φ.injective hfx ▸ hx)
    | step hu huv _ ih =>
      exact .step (fun ⟨x, hx, hfx⟩ ↦ hu (φ.injective hfx ▸ hx)) (φ.map_rel_iff.mpr huv) ih

/-- Shortcutting repeated vertices reduces any cop-avoiding directed walk of length `n` to a
duplicate-free directed path list in `D - X` of arc-length `L.length - 1 ≤ n`. -/
theorem AvoidWalk.exists_nodup_path {D : Digraph V} {X : Set V} {n : ℕ} {u v : V}
    (h : D.AvoidWalk X n u v) :
    ∃ L : List V, L.Nodup ∧ L.IsChain D.Adj ∧ (∀ x ∈ L, x ∉ X) ∧
      L.head? = some u ∧ L.getLast? = some v ∧ L.length - 1 ≤ n := by
  induction h with
  | @refl u hu =>
    refine ⟨[u], List.nodup_singleton u, List.isChain_singleton u, ?_, rfl,
      List.getLast?_singleton, Nat.zero_le 0⟩
    intro x hx; exact (List.mem_singleton.mp hx).symm ▸ hu
  | @step n u v w hu huv _ ih =>
    obtain ⟨L, hnodup, hchain, hX, hhead, hlast, hlen⟩ := ih
    have hLne : L ≠ [] := by intro hnil; simp [hnil] at hhead
    by_cases hmem : u ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hmem
      refine ⟨u :: L₂, (List.nodup_append.mp hnodup).2.1, (List.isChain_append.mp hchain).2.1,
        fun x hx ↦ hX x (List.mem_append_right L₁ hx), rfl, ?_, ?_⟩
      · rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u L₂)] at hlast
      · simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    · cases L with
      | nil => exact (hLne rfl).elim
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        refine ⟨u :: a :: t, List.nodup_cons.mpr ⟨hmem, hnodup⟩,
          List.isChain_cons_cons.mpr ⟨huv, hchain⟩, ?_, rfl, by simpa using hlast, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'; exacts [hu, hX x hx']
        · simp only [List.length_cons] at hlen ⊢; omega

/-- Converse to path reduction: any nonempty `D.Adj`-chain list avoiding `X` from `u` to `v`
yields a cop-avoiding directed walk of length `L.length - 1`. -/
theorem avoidWalk_of_isChain {D : Digraph V} {X : Set V} {L : List V} {u v : V}
    (hchain : L.IsChain D.Adj) (hX : ∀ x ∈ L, x ∉ X)
    (hhead : L.head? = some u) (hlast : L.getLast? = some v) :
    D.AvoidWalk X (L.length - 1) u v := by
  induction L generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact .refl (hX a (List.mem_cons_self ..))
    | cons b t' =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      have ih' :=
        ih hchain' (fun x hx ↦ hX x (List.mem_cons_of_mem a hx)) rfl (by simpa using hlast)
      simpa only [List.length_cons, Nat.add_sub_cancel] using
        AvoidWalk.step (hX a (List.mem_cons_self ..)) hab ih'

/-- Equivalence between length-`≤ n` cop-avoiding walks and duplicate-free directed paths in
`D - X` of arc-length at most `n`. -/
theorem exists_avoidWalk_le_iff_exists_nodup_path {D : Digraph V} {X : Set V} {n : ℕ} {u v : V} :
    (∃ m ≤ n, D.AvoidWalk X m u v) ↔
      ∃ L : List V, L.Nodup ∧ L.IsChain D.Adj ∧ (∀ x ∈ L, x ∉ X) ∧
        L.head? = some u ∧ L.getLast? = some v ∧ L.length - 1 ≤ n := by
  refine ⟨fun ⟨m, hm, hw⟩ ↦ ?_, fun ⟨L, _, hch, hX, hh, hl, hlen⟩ ↦
    ⟨L.length - 1, hlen, avoidWalk_of_isChain hch hX hh hl⟩⟩
  obtain ⟨L, hnd, hch, hX, hh, hl, hlen⟩ := hw.exists_nodup_path
  exact ⟨L, hnd, hch, hX, hh, hl, hlen.trans hm⟩

/-- Existence of an unobstructed walk (`X = ∅`) of some finite length coincides with
`Relation.ReflTransGen D.Adj`. -/
theorem exists_avoidWalk_empty_iff_reflTransGen {D : Digraph V} {u v : V} :
    (∃ n : ℕ, D.AvoidWalk ∅ n u v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | refl _ => exact .refl
    | step _ huv _ ih => exact .head huv ih
  · intro h
    induction h with
    | refl => exact ⟨0, .refl (Set.notMem_empty _)⟩
    | tail _ hab ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hn.trans (.step (Set.notMem_empty _) hab (.refl (Set.notMem_empty _)))⟩

/-- `D.RobberReachable s X u v` holds when a robber of speed `s : ℕ∞` can reach `v` from `u`
along a directed walk of length at most `s` avoiding `X`. -/
def RobberReachable (D : Digraph V) (s : ℕ∞) (X : Set V) (u v : V) : Prop :=
  ∃ n : ℕ, (n : ℕ∞) ≤ s ∧ D.AvoidWalk X n u v

lemma robberReachable_def (D : Digraph V) (s : ℕ∞) (X : Set V) (u v : V) :
    D.RobberReachable s X u v = ∃ n : ℕ, (n : ℕ∞) ≤ s ∧ D.AvoidWalk X n u v := rfl

@[simp, grind =] theorem robberReachable_iff {D : Digraph V} {s : ℕ∞} {X : Set V} {u v : V} :
    D.RobberReachable s X u v ↔ ∃ n : ℕ, (n : ℕ∞) ≤ s ∧ D.AvoidWalk X n u v := .rfl

theorem RobberReachable.refl {D : Digraph V} {s : ℕ∞} {X : Set V} {u : V} (hu : u ∉ X) :
    D.RobberReachable s X u u := ⟨0, by simp, .refl hu⟩

theorem RobberReachable.left_notMem {D : Digraph V} {s : ℕ∞} {X : Set V} {u v : V}
    (h : D.RobberReachable s X u v) : u ∉ X := let ⟨_, _, hw⟩ := h; hw.left_notMem

theorem RobberReachable.right_notMem {D : Digraph V} {s : ℕ∞} {X : Set V} {u v : V}
    (h : D.RobberReachable s X u v) : v ∉ X := let ⟨_, _, hw⟩ := h; hw.right_notMem

theorem RobberReachable.mono_speed {D : Digraph V} {s₁ s₂ : ℕ∞} {X : Set V} {u v : V}
    (hs : s₁ ≤ s₂) (h : D.RobberReachable s₁ X u v) : D.RobberReachable s₂ X u v :=
  let ⟨n, hn, hw⟩ := h; ⟨n, hn.trans hs, hw⟩

theorem RobberReachable.anti_set {D : Digraph V} {s : ℕ∞} {X Y : Set V} {u v : V}
    (hsub : Y ⊆ X) (h : D.RobberReachable s X u v) : D.RobberReachable s Y u v :=
  let ⟨n, hn, hw⟩ := h; ⟨n, hn, hw.anti hsub⟩

theorem RobberReachable.mono_digraph {D₁ D₂ : Digraph V} {s : ℕ∞} {X : Set V} {u v : V}
    (hle : D₁ ≤ D₂) (h : D₁.RobberReachable s X u v) : D₂.RobberReachable s X u v :=
  let ⟨n, hn, hw⟩ := h; ⟨n, hn, hw.mono hle⟩

theorem RobberReachable.trans_top {D : Digraph V} {X : Set V} {u v w : V}
    (h₁ : D.RobberReachable ⊤ X u v) (h₂ : D.RobberReachable ⊤ X v w) :
    D.RobberReachable ⊤ X u w :=
  let ⟨m, _, hw₁⟩ := h₁; let ⟨n, _, hw₂⟩ := h₂; ⟨m + n, le_top, hw₁.trans hw₂⟩

theorem robberReachable_loopless_iff {D : Digraph V} {s : ℕ∞} {X : Set V} {u v : V} :
    D.loopless.RobberReachable s X u v ↔ D.RobberReachable s X u v := by
  refine ⟨RobberReachable.mono_digraph D.loopless_le, fun ⟨n, hn, hw⟩ ↦ ?_⟩
  obtain ⟨m, hm, hml⟩ := hw.loopless_exists_le
  exact ⟨m, (Nat.cast_le.mpr hm).trans hn, hml⟩

theorem Iso.robberReachable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s : ℕ∞}
    {X : Set V} {u v : V} :
    E.RobberReachable s (φ '' X) (φ u) (φ v) ↔ D.RobberReachable s X u v := by
  simp only [Digraph.robberReachable_iff, φ.avoidWalk_iff]

/-- The forward reachable set `R(x, X)` of vertices reachable from `x` in `D - X` by a finite
directed walk (equivalently, a directed path). -/
def forwardReachable (D : Digraph V) (X : Set V) (x : V) : Set V :=
  {y | D.RobberReachable ⊤ X x y}

lemma forwardReachable_def (D : Digraph V) (X : Set V) (x : V) :
    D.forwardReachable X x = {y | D.RobberReachable ⊤ X x y} := rfl

@[simp, grind =] theorem mem_forwardReachable_iff {D : Digraph V} {X : Set V} {x y : V} :
    y ∈ D.forwardReachable X x ↔ D.RobberReachable ⊤ X x y := .rfl

theorem self_mem_forwardReachable_iff {D : Digraph V} {X : Set V} {x : V} :
    x ∈ D.forwardReachable X x ↔ x ∉ X := ⟨fun h ↦ h.left_notMem, RobberReachable.refl⟩

/-- If `x ∈ X`, then `D.forwardReachable X x` is empty. -/
theorem forwardReachable_eq_empty_of_mem {D : Digraph V} {X : Set V} {x : V} (hx : x ∈ X) :
    D.forwardReachable X x = ∅ := by
  ext y; exact ⟨fun hy ↦ (hy.left_notMem hx).elim, False.elim⟩

theorem forwardReachable_subset_compl (D : Digraph V) (X : Set V) (x : V) :
    D.forwardReachable X x ⊆ Xᶜ := fun _ hy ↦ hy.right_notMem

theorem forwardReachable_anti {D : Digraph V} {X Y : Set V} (hsub : X ⊆ Y) (x : V) :
    D.forwardReachable Y x ⊆ D.forwardReachable X x := fun _ hy ↦ hy.anti_set hsub

theorem forwardReachable_trans {D : Digraph V} {X : Set V} {x y : V}
    (hxy : y ∈ D.forwardReachable X x) :
    D.forwardReachable X y ⊆ D.forwardReachable X x := fun _ hyz ↦ hxy.trans_top hyz

/-- In a strongly connected digraph, the unobstructed forward reachable set of any vertex is
`Set.univ`. -/
theorem forwardReachable_empty_eq_univ_of_isStronglyConnected {D : Digraph V}
    (h : D.IsStronglyConnected) (x : V) : D.forwardReachable ∅ x = Set.univ := by
  ext y
  simp only [mem_forwardReachable_iff, robberReachable_iff, le_top, true_and, Set.mem_univ,
    iff_true]
  exact exists_avoidWalk_empty_iff_reflTransGen.mpr (h x y)

/-- Digraph isomorphisms intertwine `Digraph.forwardReachable` with set image. -/
theorem Iso.forwardReachable_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (X : Set V) (x : V) :
    E.forwardReachable (φ '' X) (φ x) = φ '' D.forwardReachable X x := by
  ext w
  refine ⟨fun hw ↦ ?_, fun ⟨y, hy, hfy⟩ ↦ hfy ▸ φ.robberReachable_iff.mpr hy⟩
  obtain ⟨y, rfl⟩ := φ.surjective w
  exact ⟨y, φ.robberReachable_iff.mp hw, rfl⟩

@[simp] theorem forwardReachable_loopless (D : Digraph V) (X : Set V) (x : V) :
    D.loopless.forwardReachable X x = D.forwardReachable X x := by
  ext y; simp only [mem_forwardReachable_iff, robberReachable_loopless_iff]

/-- **Out-closure**: the exterior out-boundary of `D.forwardReachable X x` is contained in `X`. -/
theorem extBoundary_forwardReachable_subset (D : Digraph V) (X : Set V) (x : V) :
    D.extBoundary (D.forwardReachable X x) ⊆ X := by
  rintro y ⟨⟨u, hu, huy⟩, hy_not⟩
  by_contra hyX
  exact hy_not (hu.trans_top ⟨1, le_top, .step hu.right_notMem huy (.refl hyX)⟩)

/-- **Union out-closure**: any union of forward reachable sets `R(x, X)` has exterior out-boundary
contained in `X`. -/
theorem extBoundary_biUnion_forwardReachable_subset (D : Digraph V) (X S : Set V) :
    D.extBoundary (⋃ x ∈ S, D.forwardReachable X x) ⊆ X := by
  rintro y ⟨⟨u, hu, huy⟩, hy_not⟩
  by_contra hyX
  obtain ⟨x, hxS, hux⟩ := Set.mem_iUnion₂.mp hu
  exact hy_not (Set.mem_iUnion₂.mpr
    ⟨x, hxS, hux.trans_top ⟨1, le_top, .step hux.right_notMem huy (.refl hyX)⟩⟩)

end AvoidWalkAndReachability

/-! ### Section 2: Fast-Robber Cops and Robbers Game -/

section PursuitGame
variable {V W : Type*}

/-- A transition `c → c'` of `k` cops on `D` is legal if every cop either stays at its current
vertex or traverses a single directed arc of `D`. -/
def IsLegalCopMove (D : Digraph V) {k : ℕ} (c c' : Fin k → V) : Prop :=
  ∀ i : Fin k, c' i = c i ∨ D.Adj (c i) (c' i)

lemma isLegalCopMove_def (D : Digraph V) {k : ℕ} (c c' : Fin k → V) :
    D.IsLegalCopMove c c' = ∀ i : Fin k, c' i = c i ∨ D.Adj (c i) (c' i) := rfl

@[simp, grind =] theorem isLegalCopMove_iff {D : Digraph V} {k : ℕ} {c c' : Fin k → V} :
    D.IsLegalCopMove c c' ↔ ∀ i : Fin k, c' i = c i ∨ D.Adj (c i) (c' i) := .rfl

theorem IsLegalCopMove.refl (D : Digraph V) {k : ℕ} (c : Fin k → V) : D.IsLegalCopMove c c :=
  fun _ ↦ .inl rfl

theorem IsLegalCopMove.mono {D₁ D₂ : Digraph V} {k : ℕ} {c c' : Fin k → V}
    (hle : D₁ ≤ D₂) (h : D₁.IsLegalCopMove c c') : D₂.IsLegalCopMove c c' :=
  fun i ↦ (h i).imp id fun hadj ↦ hle hadj

theorem isLegalCopMove_loopless_iff {D : Digraph V} {k : ℕ} {c c' : Fin k → V} :
    D.loopless.IsLegalCopMove c c' ↔ D.IsLegalCopMove c c' := by
  refine ⟨IsLegalCopMove.mono D.loopless_le, fun h i ↦ ?_⟩
  by_cases heq : c' i = c i
  · exact .inl heq
  · exact .inr ⟨(h i).resolve_left heq, Ne.symm heq⟩

theorem Iso.isLegalCopMove_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    {c c' : Fin k → V} : E.IsLegalCopMove (φ ∘ c) (φ ∘ c') ↔ D.IsLegalCopMove c c' := by
  simp only [Digraph.isLegalCopMove_iff, Function.comp_apply, φ.injective.eq_iff, φ.map_rel_iff]

/-- Inductive winning-position predicate for the `(1, s)` fast-robber game on `D`: from cop
positions `c : Fin k → V` and robber vertex `r : V`, the cops force capture in finitely many
rounds if there is a legal cop move `c → c'` after which every `s`-step cop-avoiding robber move
leads to a winning position (in particular, if `r ∈ Set.range c'`, capture occurs immediately). -/
inductive CopCapturesFrom (D : Digraph V) (s : ℕ∞) {k : ℕ} : (Fin k → V) → V → Prop
  | step {c : Fin k → V} {r : V} (c' : Fin k → V) (hmove : D.IsLegalCopMove c c')
      (hnext : ∀ r' : V, D.RobberReachable s (Set.range c') r r' → CopCapturesFrom D s c' r') :
      CopCapturesFrom D s c r

/-- If a legal cop move `c → c'` lands a cop on the robber's vertex `r`, the cops capture
immediately. -/
theorem CopCapturesFrom.of_copMove_capture {D : Digraph V} {s : ℕ∞} {k : ℕ}
    {c c' : Fin k → V} {r : V} (hmove : D.IsLegalCopMove c c') (hr : r ∈ Set.range c') :
    D.CopCapturesFrom s c r :=
  .step c' hmove fun _ hreach ↦ (hreach.left_notMem hr).elim

/-- If a cop already occupies the robber's vertex `r`, the cops stay put and win immediately. -/
theorem CopCapturesFrom.of_mem_range {D : Digraph V} {s : ℕ∞} {k : ℕ}
    {c : Fin k → V} {r : V} (hr : r ∈ Set.range c) : D.CopCapturesFrom s c r :=
  .of_copMove_capture (IsLegalCopMove.refl D c) hr

/-- Capture is antitone in the robber's speed bound `s`. -/
theorem CopCapturesFrom.anti_speed {D : Digraph V} {s₁ s₂ : ℕ∞} {k : ℕ}
    {c : Fin k → V} {r : V} (hs : s₁ ≤ s₂) (h : D.CopCapturesFrom s₂ c r) :
    D.CopCapturesFrom s₁ c r := by
  induction h with
  | step c' hmove _ ih => exact .step c' hmove fun r' hr' ↦ ih r' (hr'.mono_speed hs)

@[simp] theorem CopCapturesFrom.loopless_iff {D : Digraph V} {s : ℕ∞} {k : ℕ}
    {c : Fin k → V} {r : V} : D.loopless.CopCapturesFrom s c r ↔ D.CopCapturesFrom s c r := by
  constructor
  · intro h; induction h with
    | step c' hmove _ ih =>
      exact .step c' (isLegalCopMove_loopless_iff.mp hmove)
        fun r' hr' ↦ ih r' (robberReachable_loopless_iff.mpr hr')
  · intro h; induction h with
    | step c' hmove _ ih =>
      exact .step c' (isLegalCopMove_loopless_iff.mpr hmove)
        fun r' hr' ↦ ih r' (robberReachable_loopless_iff.mp hr')

private lemma copCapturesFrom_map_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s : ℕ∞}
    {k : ℕ} {c : Fin k → V} {r : V} (h : D.CopCapturesFrom s c r) :
    E.CopCapturesFrom s (φ ∘ c) (φ r) := by
  induction h with
  | step c' hmove _ ih =>
    refine .step (φ ∘ c') (φ.isLegalCopMove_iff.mpr hmove) fun w hw ↦ ?_
    obtain ⟨r', rfl⟩ := φ.surjective w; rw [Set.range_comp] at hw
    exact ih r' (φ.robberReachable_iff.mp hw)

/-- Digraph isomorphisms preserve and reflect capture positions. -/
theorem Iso.copCapturesFrom_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s : ℕ∞} {k : ℕ}
    {c : Fin k → V} {r : V} :
    E.CopCapturesFrom s (φ ∘ c) (φ r) ↔ D.CopCapturesFrom s c r := by
  refine ⟨fun h ↦ ?_, copCapturesFrom_map_iso φ⟩
  have h' := copCapturesFrom_map_iso φ.symm h
  have hc : φ.symm ∘ (φ ∘ c) = c := by ext i; exact φ.symm_apply_apply (c i)
  rwa [hc, φ.symm_apply_apply] at h'

/-- Adding stationary extra cops preserves capture. -/
theorem CopCapturesFrom.of_prefix {D : Digraph V} {s : ℕ∞} {k k' : ℕ} (hle : k ≤ k')
    {c : Fin k → V} {c₁ : Fin k' → V} {r : V}
    (hpre : ∀ i : Fin k, c₁ (Fin.castLE hle i) = c i) (h : D.CopCapturesFrom s c r) :
    D.CopCapturesFrom s c₁ r := by
  classical
  induction h generalizing c₁ with
  | @step c r c' hmove _ ih =>
    let c₁' : Fin k' → V := fun j ↦ if hj : j.val < k then c' ⟨j.val, hj⟩ else c₁ j
    have hpre' : ∀ i : Fin k, c₁' (Fin.castLE hle i) = c' i := fun i ↦ by simp [c₁', i.isLt]
    have hmove₁ : D.IsLegalCopMove c₁ c₁' := fun j ↦ by
      by_cases hj : j.val < k
      · have hcj : c₁ j = c ⟨j.val, hj⟩ := hpre ⟨j.val, hj⟩
        simpa [c₁', hj, hcj] using hmove ⟨j.val, hj⟩
      · exact .inl (by simp [c₁', hj])
    have hsub : Set.range c' ⊆ Set.range c₁' := fun _ ⟨i, hi⟩ ↦ ⟨Fin.castLE hle i, hi ▸ hpre' i⟩
    exact .step c₁' hmove₁ fun r' hr' ↦ ih r' (hr'.anti_set hsub) hpre'

/-- **Robber evasion invariant**: if `I c r` is preserved by some legal robber response to every
legal cop move, then the cops cannot capture the robber from any state satisfying `I`. -/
theorem not_copCapturesFrom_of_invariant {D : Digraph V} {s : ℕ∞} {k : ℕ}
    (I : (Fin k → V) → V → Prop)
    (hstep : ∀ c r, I c r → ∀ c', D.IsLegalCopMove c c' →
      ∃ r', D.RobberReachable s (Set.range c') r r' ∧ I c' r')
    {c : Fin k → V} {r : V} (hI : I c r) : ¬ D.CopCapturesFrom s c r := by
  intro hcap
  induction hcap with
  | step c' hmove _ ih =>
    obtain ⟨r', hr', hI'⟩ := hstep _ _ hI c' hmove; exact ih r' hr' hI'

/-- Zero cops can never capture a robber at any vertex `r : V`. -/
theorem not_copCapturesFrom_zero (D : Digraph V) (s : ℕ∞) (c : Fin 0 → V) (r : V) :
    ¬ D.CopCapturesFrom s c r :=
  not_copCapturesFrom_of_invariant (fun _ _ ↦ True)
    (fun _ r _ c' _ ↦ ⟨r, .refl (by simp), trivial⟩) trivial

/-- **Walking-phase lemma**: if every vertex in `B` is held fixed by some cop (`c i = c' i`) while
every cop can reach its target position `c' i` along a directed walk in `D`, and the cops capture
from `c'` whenever the robber ends in `D.forwardReachable B r`, then the cops capture from
`(c, r)`. -/
theorem CopCapturesFrom.of_walk_phase {D : Digraph V} {s : ℕ∞} {k : ℕ}
    {c c' : Fin k → V} {B : Set V} {r : V}
    (hB : ∀ b ∈ B, ∃ i : Fin k, c i = b ∧ c' i = b)
    (hreach : ∀ i : Fin k, ReflTransGen D.Adj (c i) (c' i))
    (hwin : ∀ r' ∈ D.forwardReachable B r, D.CopCapturesFrom s c' r') :
    D.CopCapturesFrom s c r := by
  classical
  have hwalk_all : ∃ N : ℕ, ∀ i : Fin k, ∃ n ≤ N, D.AvoidWalk ∅ n (c i) (c' i) := by
    choose d hd using fun i ↦ exists_avoidWalk_empty_iff_reflTransGen.mpr (hreach i)
    exact ⟨Finset.univ.sup d, fun i ↦ ⟨d i, Finset.le_sup (f := d) (Finset.mem_univ i), hd i⟩⟩
  obtain ⟨N, hN⟩ := hwalk_all
  suffices ∀ (M : ℕ) (c₀ : Fin k → V) (r₀ : V),
      (∀ b ∈ B, ∃ i : Fin k, c₀ i = b ∧ c' i = b) →
      (∀ r' ∈ D.forwardReachable B r₀, D.CopCapturesFrom s c' r') →
      (∀ i : Fin k, ∃ n ≤ M, D.AvoidWalk ∅ n (c₀ i) (c' i)) →
      D.CopCapturesFrom s c₀ r₀ from this N c r hB hwin hN
  intro M; induction M with
  | zero =>
    intro c₀ r₀ hB₀ hwin₀ hN₀
    have heq : c₀ = c' := by
      ext i; obtain ⟨n, hn, hw⟩ := hN₀ i; obtain rfl : n = 0 := Nat.le_zero.mp hn
      exact (avoidWalk_zero_iff.mp hw).1
    subst heq
    by_cases hrB : r₀ ∈ B
    · obtain ⟨i, hi, _⟩ := hB₀ r₀ hrB; exact .of_mem_range ⟨i, hi⟩
    · exact hwin₀ r₀ (self_mem_forwardReachable_iff.mpr hrB)
  | succ m ih =>
    intro c₀ r₀ hB₀ hwin₀ hN₀
    have hstep_cop : ∀ i : Fin k,
        ∃ v : V, (v = c₀ i ∨ D.Adj (c₀ i) v) ∧ (c₀ i = c' i → v = c₀ i) ∧
          ∃ n ≤ m, D.AvoidWalk ∅ n v (c' i) := by
      intro i
      by_cases hci : c₀ i = c' i
      · exact ⟨c₀ i, .inl rfl, fun _ ↦ rfl, 0, Nat.zero_le m, hci ▸ .refl (Set.notMem_empty _)⟩
      · obtain ⟨n, hn, hw⟩ := hN₀ i
        generalize ha : c₀ i = a at hw hci; generalize hb : c' i = b at hw hci
        cases hw with
        | refl _ => subst ha; exact (hci rfl).elim
        | @step n' _ v _ _ huv hvw =>
          subst ha hb
          exact ⟨v, .inr huv, fun h ↦ (hci h).elim, n', Nat.le_of_succ_le_succ hn, hvw⟩
    choose c₁ hmove₁ hstay₁ hrest₁ using hstep_cop
    have hB₁ : ∀ b ∈ B, ∃ i : Fin k, c₁ i = b ∧ c' i = b := fun b hb ↦
      let ⟨i, hci, hc'i⟩ := hB₀ b hb; ⟨i, (hstay₁ i (hci.trans hc'i.symm)).trans hci, hc'i⟩
    have hBsub : B ⊆ Set.range c₁ := fun b hb ↦ let ⟨i, hi, _⟩ := hB₁ b hb; ⟨i, hi⟩
    refine .step c₁ hmove₁ fun r₁ hr₁ ↦ ?_
    have hr₁_reach : r₁ ∈ D.forwardReachable B r₀ := (hr₁.mono_speed le_top).anti_set hBsub
    exact ih c₁ r₁ hB₁ (fun r' hr' ↦ hwin₀ r' (forwardReachable_trans hr₁_reach hr')) hrest₁

/-- `D.IsCopWin s k` holds when `k` cops have a winning strategy in the `(1, s)` fast-robber game
on `D`. -/
def IsCopWin (D : Digraph V) (s : ℕ∞) (k : ℕ) : Prop :=
  ∃ c₀ : Fin k → V, ∀ r₀ : V, D.CopCapturesFrom s c₀ r₀

lemma isCopWin_def (D : Digraph V) (s : ℕ∞) (k : ℕ) :
    D.IsCopWin s k = ∃ c₀ : Fin k → V, ∀ r₀ : V, D.CopCapturesFrom s c₀ r₀ := rfl

@[simp, grind =] theorem isCopWin_iff {D : Digraph V} {s : ℕ∞} {k : ℕ} :
    D.IsCopWin s k ↔ ∃ c₀ : Fin k → V, ∀ r₀ : V, D.CopCapturesFrom s c₀ r₀ := .rfl

/-- Adding cops preserves `Digraph.IsCopWin` on any nonempty vertex type. -/
theorem IsCopWin.mono_cops [Nonempty V] {D : Digraph V} {s : ℕ∞} {k k' : ℕ}
    (hle : k ≤ k') (h : D.IsCopWin s k) : D.IsCopWin s k' := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨c₀, hc₀⟩ := h
  let c₁ : Fin k' → V := fun j ↦ if hj : j.val < k then c₀ ⟨j.val, hj⟩ else v₀
  exact ⟨c₁, fun r₀ ↦ (hc₀ r₀).of_prefix hle fun i ↦ by simp [c₁, i.isLt]⟩

/-- `Digraph.IsCopWin` is antitone in the robber's speed `s`. -/
theorem IsCopWin.anti_speed {D : Digraph V} {s₁ s₂ : ℕ∞} {k : ℕ}
    (hs : s₁ ≤ s₂) (h : D.IsCopWin s₂ k) : D.IsCopWin s₁ k :=
  let ⟨c₀, hc₀⟩ := h; ⟨c₀, fun r₀ ↦ (hc₀ r₀).anti_speed hs⟩

/-- On any finite vertex type `V`, `Nat.card V` cops always win by occupying every vertex. -/
theorem isCopWin_natCard [Finite V] (D : Digraph V) (s : ℕ∞) : D.IsCopWin s (Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : Fin (Nat.card V) ≃ V := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  exact ⟨e, fun r₀ ↦ .of_mem_range ⟨e.symm r₀, e.apply_symm_apply r₀⟩⟩

/-- On a nonempty vertex type, zero cops can never win. -/
theorem not_isCopWin_zero [Nonempty V] (D : Digraph V) (s : ℕ∞) : ¬ D.IsCopWin s 0 := by
  obtain ⟨r₀⟩ := ‹Nonempty V›; rintro ⟨c₀, hc₀⟩
  exact D.not_copCapturesFrom_zero s c₀ r₀ (hc₀ r₀)

theorem isCopWin_loopless_iff {D : Digraph V} {s : ℕ∞} {k : ℕ} :
    D.loopless.IsCopWin s k ↔ D.IsCopWin s k := by
  simp only [isCopWin_iff, CopCapturesFrom.loopless_iff]

/-- Digraph isomorphisms preserve and reflect `Digraph.IsCopWin`. -/
theorem Iso.isCopWin_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {s : ℕ∞} {k : ℕ} :
    D.IsCopWin s k ↔ E.IsCopWin s k := by
  constructor
  · rintro ⟨c₀, hc₀⟩; refine ⟨φ ∘ c₀, fun w ↦ ?_⟩
    obtain ⟨r₀, rfl⟩ := φ.surjective w; exact φ.copCapturesFrom_iff.mpr (hc₀ r₀)
  · rintro ⟨c₀, hc₀⟩; refine ⟨φ.symm ∘ c₀, fun r₀ ↦ ?_⟩
    have hcomp : φ ∘ (φ.symm ∘ c₀) = c₀ := by ext i; exact φ.apply_symm_apply (c₀ i)
    exact φ.copCapturesFrom_iff.mp (hcomp.symm ▸ hc₀ (φ r₀))

/-- Robber evasion invariant refuting `D.IsCopWin s k`. -/
theorem not_isCopWin_of_invariant {D : Digraph V} {s : ℕ∞} {k : ℕ}
    (I : (Fin k → V) → V → Prop)
    (hinit : ∀ c₀ : Fin k → V, ∃ r₀ : V, I c₀ r₀)
    (hstep : ∀ c r, I c r → ∀ c', D.IsLegalCopMove c c' →
      ∃ r', D.RobberReachable s (Set.range c') r r' ∧ I c' r') : ¬ D.IsCopWin s k := by
  rintro ⟨c₀, hc₀⟩; obtain ⟨r₀, hr₀⟩ := hinit c₀
  exact not_copCapturesFrom_of_invariant I hstep hr₀ (hc₀ r₀)

/-- The fast cop number `c_{1, s}(D)` of a finite digraph `D` at robber speed `s : ℕ∞`, defined as
the least number of cops with a winning strategy. -/
@[nolint unusedArguments]
noncomputable def fastCopNumber [Finite V] (D : Digraph V) (s : ℕ∞) : ℕ :=
  sInf {k : ℕ | D.IsCopWin s k}

@[nolint unusedArguments]
lemma fastCopNumber_def [Finite V] (D : Digraph V) (s : ℕ∞) :
    D.fastCopNumber s = sInf {k : ℕ | D.IsCopWin s k} := rfl

/-- On any finite vertex type, `D.fastCopNumber s` cops have a winning strategy on `D`. -/
theorem isCopWin_fastCopNumber [Finite V] (D : Digraph V) (s : ℕ∞) :
    D.IsCopWin s (D.fastCopNumber s) :=
  Nat.sInf_mem (s := {k : ℕ | D.IsCopWin s k}) ⟨Nat.card V, D.isCopWin_natCard s⟩

theorem fastCopNumber_le_of_isCopWin [Finite V] {D : Digraph V} {s : ℕ∞} {k : ℕ}
    (h : D.IsCopWin s k) : D.fastCopNumber s ≤ k := Nat.sInf_le h

@[simp, grind =] theorem fastCopNumber_le_iff [Finite V] [Nonempty V] {D : Digraph V} {s : ℕ∞}
    {k : ℕ} : D.fastCopNumber s ≤ k ↔ D.IsCopWin s k :=
  ⟨fun hle ↦ (D.isCopWin_fastCopNumber s).mono_cops hle, fastCopNumber_le_of_isCopWin⟩

/-- On a finite nonempty vertex type, at least one cop is always required. -/
theorem one_le_fastCopNumber [Finite V] [Nonempty V] (D : Digraph V) (s : ℕ∞) :
    1 ≤ D.fastCopNumber s := by
  by_contra hlt
  have h0 : D.fastCopNumber s = 0 := by omega
  exact D.not_isCopWin_zero s (h0 ▸ D.isCopWin_fastCopNumber s)

theorem fastCopNumber_eq_zero_of_isEmpty [IsEmpty V] (D : Digraph V) (s : ℕ∞) :
    D.fastCopNumber s = 0 :=
  Nat.le_zero.mp (fastCopNumber_le_of_isCopWin ⟨Fin.elim0, fun r ↦ isEmptyElim r⟩)

/-- On any finite vertex type, `D.fastCopNumber s ≤ Nat.card V`. -/
theorem fastCopNumber_le_natCard [Finite V] (D : Digraph V) (s : ℕ∞) :
    D.fastCopNumber s ≤ Nat.card V := fastCopNumber_le_of_isCopWin (D.isCopWin_natCard s)

/-- The fast cop number is monotone in the robber's speed bound `s`. -/
theorem fastCopNumber_mono_speed [Finite V] (D : Digraph V) {s₁ s₂ : ℕ∞} (hs : s₁ ≤ s₂) :
    D.fastCopNumber s₁ ≤ D.fastCopNumber s₂ :=
  fastCopNumber_le_of_isCopWin ((D.isCopWin_fastCopNumber s₂).anti_speed hs)

@[simp] theorem fastCopNumber_loopless [Finite V] (D : Digraph V) (s : ℕ∞) :
    D.loopless.fastCopNumber s = D.fastCopNumber s := by
  simp only [fastCopNumber_def, isCopWin_loopless_iff]

/-- Digraph isomorphisms preserve `Digraph.fastCopNumber`. -/
theorem Iso.fastCopNumber_eq [Finite V] [Finite W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (s : ℕ∞) : D.fastCopNumber s = E.fastCopNumber s := by
  simp only [fastCopNumber_def, φ.isCopWin_iff]

/-- **Robber evasion lower bound**: a robber invariant on `k` cops proves `k < D.fastCopNumber s`
on any finite nonempty vertex type. -/
theorem lt_fastCopNumber_of_invariant [Finite V] [Nonempty V] {D : Digraph V} {s : ℕ∞} {k : ℕ}
    (I : (Fin k → V) → V → Prop)
    (hinit : ∀ c₀ : Fin k → V, ∃ r₀ : V, I c₀ r₀)
    (hstep : ∀ c r, I c r → ∀ c', D.IsLegalCopMove c c' →
      ∃ r', D.RobberReachable s (Set.range c') r r' ∧ I c' r') :
    k < D.fastCopNumber s := by
  by_contra hle
  exact not_isCopWin_of_invariant I hinit hstep (fastCopNumber_le_iff.mp (Nat.not_lt.mp hle))

end PursuitGame
end Digraph

namespace SimpleGraph

/-! ### Section 3: Simple-Graph Fast Cop Number and Alon--Mehrabian Treewidth Upper Bound -/

section SimpleGraphPursuit
variable {V W : Type*}

/-- The fast cop number `c_{1, s}(G)` of a finite undirected simple graph `G`, defined via its
bidirected digraph `G.toDigraph`. -/
noncomputable def fastCopNumber [Finite V] (G : SimpleGraph V) (s : ℕ∞) : ℕ :=
  G.toDigraph.fastCopNumber s

lemma fastCopNumber_def [Finite V] (G : SimpleGraph V) (s : ℕ∞) :
    G.fastCopNumber s = G.toDigraph.fastCopNumber s := rfl

/-- Simple-graph isomorphisms preserve `SimpleGraph.fastCopNumber`. -/
theorem Iso.fastCopNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : ℕ∞) : G.fastCopNumber s = H.fastCopNumber s := by
  let φ : G.toDigraph.Iso H.toDigraph :=
    { toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  exact φ.fastCopNumber_eq s

theorem one_le_fastCopNumber [Finite V] [Nonempty V] (G : SimpleGraph V) (s : ℕ∞) :
    1 ≤ G.fastCopNumber s := G.toDigraph.one_le_fastCopNumber s

theorem fastCopNumber_le_natCard [Finite V] (G : SimpleGraph V) (s : ℕ∞) :
    G.fastCopNumber s ≤ Nat.card V := G.toDigraph.fastCopNumber_le_natCard s

theorem fastCopNumber_mono_speed [Finite V] (G : SimpleGraph V) {s₁ s₂ : ℕ∞} (hs : s₁ ≤ s₂) :
    G.fastCopNumber s₁ ≤ G.fastCopNumber s₂ := G.toDigraph.fastCopNumber_mono_speed hs

/-! #### Private Tree-Branch Helpers for Alon--Mehrabian -/

private noncomputable def treePath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (a b : I) :
    T.Walk a b := (hT.existsUnique_path a b).choose

private lemma treePath_isPath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (a b : I) :
    (treePath hT a b).IsPath := (hT.existsUnique_path a b).choose_spec.1

private lemma treePath_unique {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {a b : I}
    (p : T.Walk a b) (hp : p.IsPath) : p = treePath hT a b :=
  (hT.existsUnique_path a b).choose_spec.2 p hp

private def treeBranch {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (t t' : I) : Set I :=
  {u : I | t ∉ (treePath hT t' u).support}

private lemma isPath_cons_iff {I : Type*} {T : SimpleGraph I} {a b c : I} {h : T.Adj a b}
    {p : T.Walk b c} : (Walk.cons h p).IsPath ↔ p.IsPath ∧ a ∉ p.support := by
  simp only [Walk.isPath_def, Walk.support_cons, List.nodup_cons, and_comm]

private lemma mem_treeBranch_self {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {t t' : I}
    (hadj : T.Adj t t') : t' ∈ treeBranch hT t t' := by
  have hnil : treePath hT t' t' = .nil := (treePath_unique hT .nil .nil).symm
  simp [treeBranch, hnil, hadj.ne]

private lemma notMem_treeBranch_parent {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (t t' : I) :
    t ∉ treeBranch hT t t' := fun h ↦ h (treePath hT t' t).end_mem_support

private lemma exists_adj_mem_treeBranch {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t u : I} (hne : u ≠ t) : ∃ t' : I, T.Adj t t' ∧ u ∈ treeBranch hT t t' ∧
      t' ∈ (treePath hT t u).support := by
  have hp := treePath_isPath hT t u
  cases hpath : treePath hT t u with
  | nil => exact (hne rfl).elim
  | @cons _ t' _ hadj q =>
    rw [hpath] at hp; obtain ⟨hq, ht_not⟩ := isPath_cons_iff.mp hp
    exact ⟨t', hadj, show t ∉ (treePath hT t' u).support from treePath_unique hT q hq ▸ ht_not,
      by simp⟩

private lemma treeBranch_ssubset {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t t' t'' : I} (hadj₁ : T.Adj t t') (hadj₂ : T.Adj t' t'') (hne : t'' ≠ t) :
    treeBranch hT t' t'' ⊂ treeBranch hT t t' := by
  classical
  refine ⟨fun u hu ↦ ?_,
    fun hsub ↦ notMem_treeBranch_parent hT t' t'' (hsub (mem_treeBranch_self hT hadj₁))⟩
  have htwo : (Walk.cons hadj₂.symm (Walk.cons hadj₁.symm Walk.nil)).IsPath := by
    rw [isPath_cons_iff, isPath_cons_iff]
    exact ⟨⟨Walk.IsPath.nil, by simp [hadj₁.ne.symm]⟩, by simp [hadj₂.ne.symm, hne]⟩
  have ht_not : t ∉ (treePath hT t'' u).support := fun ht_mem ↦ by
    have heq : (treePath hT t'' u).takeUntil t ht_mem =
        Walk.cons hadj₂.symm (Walk.cons hadj₁.symm Walk.nil) :=
      (treePath_unique hT _ ((treePath_isPath hT t'' u).takeUntil ht_mem)).trans
        (treePath_unique hT _ htwo).symm
    exact hu (Walk.support_takeUntil_subset_support _ ht_mem (by rw [heq]; simp))
  have hcons_path : (Walk.cons hadj₂ (treePath hT t'' u)).IsPath :=
    isPath_cons_iff.mpr ⟨treePath_isPath hT t'' u, hu⟩
  change t ∉ (treePath hT t' u).support
  rw [← treePath_unique hT _ hcons_path]; simp [hadj₁.ne, ht_not]

private lemma mem_treePath_of_treeBranch_split {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t t' u s : I} (hadj : T.Adj t t') (hu : u ∈ treeBranch hT t t') (hs : s ∉ treeBranch hT t t') :
    t ∈ (treePath hT s u).support ∧ t' ∈ (treePath hT s u).support := by
  classical
  have ht_in : t ∈ (treePath hT t' s).support := by simpa [treeBranch] using hs
  have htake : (treePath hT t' s).takeUntil t ht_in = Walk.cons hadj.symm Walk.nil :=
    (treePath_unique hT _ ((treePath_isPath hT t' s).takeUntil ht_in)).trans
      (treePath_unique hT _ (isPath_cons_iff.mpr ⟨Walk.IsPath.nil, by simp [hadj.ne.symm]⟩)).symm
  have hdrop : (treePath hT t' s).dropUntil t ht_in = treePath hT t s :=
    treePath_unique hT _ ((treePath_isPath hT t' s).dropUntil ht_in)
  have ht'_not_ts : t' ∉ (treePath hT t s).support := by
    have hspec := Walk.take_spec (treePath hT t' s) ht_in; rw [htake, hdrop] at hspec
    have hp := treePath_isPath hT t' s; rw [← hspec] at hp; exact (isPath_cons_iff.mp hp).2
  have hdisj : List.Disjoint (treePath hT t s).support (treePath hT t' u).support := by
    intro z hz₁ hz₂
    let p₁ : T.Walk t z := (treePath hT t s).takeUntil z hz₁
    let p₂ : T.Walk z t' := ((treePath hT t' u).takeUntil z hz₂).reverse
    have ht'_not_p₁ : t' ∉ p₁.support :=
      fun h ↦ ht'_not_ts (Walk.support_takeUntil_subset_support _ hz₁ h)
    have ht_not_p₂ : t ∉ p₂.support := fun h ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at h
      exact hu (Walk.support_takeUntil_subset_support _ hz₂ h)
    have hedge_not_app : s(t, t') ∉ (p₁.append p₂).edges := by
      rw [Walk.edges_append, List.mem_append]
      exact not_or.mpr ⟨fun h ↦ ht'_not_p₁ (Walk.snd_mem_support_of_mem_edges p₁ h),
        fun h ↦ ht_not_p₂ (Walk.fst_mem_support_of_mem_edges p₂ h)⟩
    have hq_eq : (p₁.append p₂).toPath.val = Walk.cons hadj Walk.nil :=
      (treePath_unique hT _ (p₁.append p₂).toPath.property).trans
        (treePath_unique hT _ (isPath_cons_iff.mpr ⟨Walk.IsPath.nil, by simp [hadj.ne]⟩)).symm
    exact hedge_not_app (Walk.edges_toPath_subset_edges _ (by rw [hq_eq]; simp))
  let r : T.Walk s u := (treePath hT t s).reverse.append (Walk.cons hadj (treePath hT t' u))
  have hr_path : r.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨(treePath_isPath hT t s).reverse, by simpa using treePath_isPath hT t' u, ?_⟩
    intro x hx₁ hx₂; rw [Walk.support_reverse, List.mem_reverse] at hx₁
    exact hdisj hx₁ (by simpa using hx₂)
  rw [← treePath_unique hT r hr_path]
  exact ⟨(Walk.mem_support_append_iff _ _).mpr (.inr (by simp)),
    (Walk.mem_support_append_iff _ _).mpr (.inr (by simp))⟩

private lemma exists_cop_reconfig {k : ℕ} (v₀ : V) {c : Fin (k + 1) → V}
    {A B : Set V} (hA : A ⊆ Set.range c) (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1) :
    ∃ c' : Fin (k + 1) → V, B ⊆ Set.range c' ∧
      ∀ x ∈ A ∩ B, ∃ i : Fin (k + 1), c i = x ∧ c' i = x := by
  classical
  let sB : Finset V := hBfin.toFinset
  let sAB : Finset V := sB.filter (· ∈ A)
  have hpick : ∀ x : V, x ∈ sAB → ∃ i : Fin (k + 1), c i = x := fun _ hx ↦
    hA (Finset.mem_filter.mp hx).2
  let stayIdx : Finset (Fin (k + 1)) := sAB.attach.image fun x ↦ (hpick x.val x.property).choose
  have hinj : Function.Injective (fun x : {x // x ∈ sAB} ↦ (hpick x.val x.property).choose) :=
    fun x y hxy ↦ Subtype.ext ((hpick x.val x.property).choose_spec.symm.trans
      ((congrArg c hxy).trans (hpick y.val y.property).choose_spec))
  have hstay_card : stayIdx.card = sAB.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  let sRem : Finset V := sB \ sAB
  let freeIdx : Finset (Fin (k + 1)) := Finset.univ \ stayIdx
  have hcard_le : Fintype.card {x // x ∈ sRem} ≤ freeIdx.card := by
    have hsB_card : sB.card ≤ k + 1 := by rwa [← Set.ncard_coe_finset, hBfin.coe_toFinset]
    have hrem : sRem.card = sB.card - sAB.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hfree : freeIdx.card = k + 1 - stayIdx.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_coe]; omega
  obtain ⟨f, hf_maps⟩ := Function.Embedding.exists_of_card_le_finset hcard_le
  let c' : Fin (k + 1) → V := fun i ↦
    if i ∈ stayIdx then c i else if h : ∃ x : {x // x ∈ sRem}, f x = i then h.choose.val else v₀
  have hstay_of_mem : ∀ x, (hx : x ∈ sAB) →
      ∃ i : Fin (k + 1), c i = x ∧ c' i = x := fun x hx ↦ by
    let i := (hpick x hx).choose
    have hi : i ∈ stayIdx := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨i, (hpick x hx).choose_spec, ?_⟩
    simp only [c', hi, ↓reduceIte]; exact (hpick x hx).choose_spec
  refine ⟨c', fun x hx ↦ ?_, fun x ⟨hxA, hxB⟩ ↦
    hstay_of_mem x (Finset.mem_filter.mpr ⟨hBfin.mem_toFinset.mpr hxB, hxA⟩)⟩
  have hxB : x ∈ sB := hBfin.mem_toFinset.mpr hx
  by_cases hxA : x ∈ A
  · obtain ⟨i, _, hi'⟩ := hstay_of_mem x (Finset.mem_filter.mpr ⟨hxB, hxA⟩); exact ⟨i, hi'⟩
  · have hxRem : x ∈ sRem := Finset.mem_sdiff.mpr ⟨hxB, fun h ↦ hxA (Finset.mem_filter.mp h).2⟩
    have hfi_not : f ⟨x, hxRem⟩ ∉ stayIdx :=
      (Finset.mem_sdiff.mp (hf_maps (Set.mem_range_self _))).2
    have hex : ∃ y : {y // y ∈ sRem}, f y = f ⟨x, hxRem⟩ := ⟨⟨x, hxRem⟩, rfl⟩
    refine ⟨f ⟨x, hxRem⟩, ?_⟩
    simp only [c', hfi_not, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg Subtype.val (f.injective hex.choose_spec)

private lemma forwardReachable_mem_branch {I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {t t' : I} (hadj : T.Adj t t')
    {r r' : V} (hr : r ∈ ⋃ w ∈ treeBranch hTD.isTree t t', X w)
    (hreach : r' ∈ G.toDigraph.forwardReachable (X t ∩ X t') r) :
    r' ∈ ⋃ w ∈ treeBranch hTD.isTree t t', X w := by
  obtain ⟨n, -, hw⟩ := hreach
  induction hw with
  | refl _ => exact hr
  | @step _ a b _ ha hab _ ih =>
    apply ih
    obtain ⟨w, hw_br, haw⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨s, hsa, hsb⟩ := hTD.exists_bag_of_adj hab
    by_cases hs : s ∈ treeBranch hTD.isTree t t'
    · exact Set.mem_iUnion₂.mpr ⟨s, hs, hsb⟩
    · obtain ⟨ht_in, ht'_in⟩ := mem_treePath_of_treeBranch_split hTD.isTree hadj hw_br hs
      have hfiber := (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD.preconnected_fiber a)) hsa haw (treePath_isPath hTD.isTree s w)
      exact (ha ⟨hfiber ht_in, hfiber ht'_in⟩).elim

private lemma reflTransGen_toDigraph_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : ReflTransGen G.toDigraph.Adj u v := by
  obtain ⟨p⟩ := hconn u v
  induction p with | nil => exact .refl | cons hadj _ ih => exact .head hadj ih

/-- **Alon--Mehrabian treewidth upper bound** (cop-win form): on any connected simple graph `G` of
treewidth at most `k`, `k + 1` cops have a winning strategy against an unbounded-speed robber. -/
theorem Connected.isCopWin_of_hasTreewidthLe {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (htw : G.HasTreewidthLe k) : G.toDigraph.IsCopWin ⊤ (k + 1) := by
  obtain ⟨n, T, X, hTD, hbags⟩ := htw
  obtain ⟨v₀⟩ := hconn.nonempty; obtain ⟨t₀⟩ := hTD.isTree.connected.nonempty
  have hbranch_win : ∀ m : ℕ, ∀ (t t' : Fin n) (c : Fin (k + 1) → V) (r : V),
      T.Adj t t' → (treeBranch hTD.isTree t t').ncard ≤ m →
      X t ⊆ Set.range c → r ∉ X t → r ∈ ⋃ w ∈ treeBranch hTD.isTree t t', X w →
      G.toDigraph.CopCapturesFrom ⊤ c r := by
    intro m; induction m with
    | zero =>
      intro t t' _ _ hadj hcard _ _ _
      have hpos : 0 < (treeBranch hTD.isTree t t').ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨t', mem_treeBranch_self hTD.isTree hadj⟩
      omega
    | succ m ih =>
      intro t t' c r hadj hcard hXt _ hr_br
      obtain ⟨c', hXt', hstay⟩ := exists_cop_reconfig v₀ hXt (hbags t').1 (hbags t').2
      refine Digraph.CopCapturesFrom.of_walk_phase hstay
        (fun i ↦ reflTransGen_toDigraph_of_connected hconn (c i) (c' i)) fun r' hr' ↦ ?_
      by_cases hr'_cap : r' ∈ Set.range c'
      · exact .of_mem_range hr'_cap
      · have hr'_notXt' : r' ∉ X t' := fun h ↦ hr'_cap (hXt' h)
        obtain ⟨w, hw_br, hr'w⟩ :=
          Set.mem_iUnion₂.mp (forwardReachable_mem_branch hTD hadj hr_br hr')
        obtain ⟨t'', hadj'', hw_br'', ht''_supp⟩ :=
          exists_adj_mem_treeBranch hTD.isTree (fun h : w = t' ↦ hr'_notXt' (h ▸ hr'w))
        have hlt : (treeBranch hTD.isTree t' t'').ncard < (treeBranch hTD.isTree t t').ncard :=
          Set.ncard_lt_ncard (treeBranch_ssubset hTD.isTree hadj hadj''
            (fun h ↦ hw_br (h ▸ ht''_supp))) (Set.toFinite _)
        exact ih t' t'' c' r' hadj'' (by omega) hXt' hr'_notXt'
          (Set.mem_iUnion₂.mpr ⟨w, hw_br'', hr'w⟩)
  obtain ⟨c₀, hXt₀, _⟩ := exists_cop_reconfig v₀ (c := fun _ : Fin (k + 1) ↦ v₀)
    (A := ∅) (Set.empty_subset _) (hbags t₀).1 (hbags t₀).2
  refine ⟨c₀, fun r₀ ↦ ?_⟩
  by_cases hr₀ : r₀ ∈ Set.range c₀
  · exact .of_mem_range hr₀
  · have hr₀_not : r₀ ∉ X t₀ := fun h ↦ hr₀ (hXt₀ h)
    obtain ⟨w, hw⟩ := hTD.exists_mem_of_vertex r₀
    obtain ⟨t', hadj', hw_br, _⟩ :=
      exists_adj_mem_treeBranch hTD.isTree (fun h : w = t₀ ↦ hr₀_not (h ▸ hw))
    exact hbranch_win _ t₀ t' c₀ r₀ hadj' le_rfl hXt₀ hr₀_not
      (Set.mem_iUnion₂.mpr ⟨w, hw_br, hw⟩)

/-- **Alon--Mehrabian treewidth upper bound**: every finite connected simple graph `G` satisfies
`G.fastCopNumber ⊤ ≤ G.treewidth + 1`. -/
theorem Connected.fastCopNumber_le_treewidth_add_one [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.fastCopNumber ⊤ ≤ G.treewidth + 1 :=
  Digraph.fastCopNumber_le_of_isCopWin (hconn.isCopWin_of_hasTreewidthLe G.hasTreewidthLe_treewidth)

/-- **Pathwidth upper bound**: every finite connected simple graph `G` satisfies
`G.fastCopNumber ⊤ ≤ G.pathwidth + 1`. -/
theorem Connected.fastCopNumber_le_pathwidth_add_one [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.fastCopNumber ⊤ ≤ G.pathwidth + 1 :=
  hconn.fastCopNumber_le_treewidth_add_one.trans (Nat.add_le_add_right G.treewidth_le_pathwidth 1)

/-! ### Section 4: Nontrivial Witnesses -/

/-- On any finite nonempty vertex type, the complete simple graph `⊤` has fast cop number `1` for
every robber speed `s : ℕ∞`. -/
theorem fastCopNumber_top [Finite V] [Nonempty V] (s : ℕ∞) :
    (⊤ : SimpleGraph V).fastCopNumber s = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm ?_ ((⊤ : SimpleGraph V).one_le_fastCopNumber s)
  refine Digraph.fastCopNumber_le_of_isCopWin ⟨fun _ ↦ v₀, fun r₀ ↦
    Digraph.CopCapturesFrom.of_copMove_capture (c' := fun _ ↦ r₀)
      (fun _ ↦ by by_cases h : r₀ = v₀; exacts [.inl h, .inr (Ne.symm h)]) ⟨0, rfl⟩⟩

/-- Nontrivial witness on `Fin 3`: the complete graph $K_3$ has unbounded-speed fast cop number
`1`. -/
theorem fastCopNumber_top_fin3 : (⊤ : SimpleGraph (Fin 3)).fastCopNumber ⊤ = 1 :=
  fastCopNumber_top ⊤

end SimpleGraphPursuit
end SimpleGraph

namespace Digraph
section PursuitWitnesses

/-- Positive witness for `Digraph.IsCopWin`: `2` cops win the `(1, ∞)` game on
`Digraph.cycleFinThree`. -/
theorem isCopWin_cycleFinThree_two : cycleFinThree.IsCopWin ⊤ 2 := by
  refine ⟨![0, 1], fun r₀ ↦ ?_⟩
  fin_cases r₀
  · exact .of_mem_range ⟨0, rfl⟩
  · exact .of_mem_range ⟨1, rfl⟩
  · refine .of_copMove_capture (c' := ![0, 2]) (fun i ↦ ?_) ⟨1, rfl⟩
    fin_cases i; exacts [.inl rfl, .inr (by simp)]

/-- Negative witness for `Digraph.IsCopWin`: `1` cop cannot capture an unbounded-speed robber on
`Digraph.cycleFinThree`. -/
theorem not_isCopWin_cycleFinThree_one : ¬ cycleFinThree.IsCopWin ⊤ 1 := by
  refine not_isCopWin_of_invariant (fun c r ↦ cycleFinThree.Adj r (c 0)) ?_ ?_
  · intro c₀; generalize h : c₀ 0 = x
    fin_cases x; exacts [⟨2, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]
  · intro c r hI c' hmove
    rcases hmove 0 with hstay | hadj
    · refine ⟨r, .refl ?_, hstay.symm ▸ hI⟩
      rintro ⟨i, hi⟩; rw [Fin.eq_zero i, hstay] at hi; rw [← hi] at hI
      generalize c 0 = x at hI; fin_cases x <;> simp at hI
    · refine ⟨c 0, ⟨1, le_top, .step ?_ hI (.refl ?_)⟩, hadj⟩
      · rintro ⟨i, hi⟩; rw [Fin.eq_zero i] at hi; rw [← hi] at hI
        generalize c 0 = x at hI hadj; generalize c' 0 = y at hI hadj
        fin_cases x <;> fin_cases y <;> simp at hI hadj
      · rintro ⟨i, hi⟩; rw [Fin.eq_zero i] at hi; rw [← hi] at hadj
        generalize c' 0 = x at hadj; fin_cases x <;> simp at hadj

/-- Exact fast cop number witness on `Fin 3`: `Digraph.cycleFinThree` has
`cycleFinThree.fastCopNumber ⊤ = 2`. -/
theorem fastCopNumber_cycleFinThree : cycleFinThree.fastCopNumber ⊤ = 2 := by
  apply le_antisymm (fastCopNumber_le_of_isCopWin isCopWin_cycleFinThree_two)
  have hlt : 1 < cycleFinThree.fastCopNumber ⊤ := by
    by_contra hle
    exact not_isCopWin_cycleFinThree_one (fastCopNumber_le_iff.mp (Nat.not_lt.mp hle))
  omega

end PursuitWitnesses
end Digraph
