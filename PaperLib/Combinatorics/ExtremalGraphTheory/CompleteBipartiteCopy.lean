/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-!
# Complete Bipartite Copy Counts and Generalized Turán Monotonicity

This module develops reusable extremal graph theory infrastructure under standard Lean axioms for:

1. **Vertex-count monotonicity of generalized Turán numbers**: whenever every vertex of a
   forbidden graph $F$ has at least one neighbor, both $\mathrm{ex}(n, H, F)$ and
   $\mathrm{ex}_{\mathrm{bip}}(n, H, F)$ are monotone nondecreasing in $n$, for an arbitrary
   target pattern graph $H$ (specializing in particular to $F = K_{a, b}$ for $a, b \ge 1$).
2. **Automorphism group order and unlabelled $K_{t, t}$-copy characterization**: for $t \ge 1$,
   $|\mathrm{Aut}(K_{t, t})| = 2(t!)^2$, and the unlabelled copy count $N(K_{t, t}, G)$ in any
   finite simple graph $G$ equals the cardinality of the set of unordered pairs $\{M, N\}$ of
   disjoint $t$-element vertex subsets completely joined in $G$, illustrated on $N(K_{2, 2}, K_4)
   = 3$.
3. **Asymptotic generalized Turán conjecture for $K_{t, t}$ in $K_{2, t+1}$-free graphs**: the
   canonical open conjecture predicate asserting
   $\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) = (1 + o(1)) \frac{n^2}{2 t (t - 1)}$ for all $t \ge 2$,
   together with its ratio-limit equivalence and filter-composition stability.

## Main declarations

* Vertex-count monotonicity: `SimpleGraph.generalizedExtremalNumber_mono`,
  `SimpleGraph.bipartiteGeneralizedExtremalNumber_mono`,
  `SimpleGraph.generalizedExtremalNumber_mono_completeBipartiteGraph`,
  `SimpleGraph.bipartiteGeneralizedExtremalNumber_mono_completeBipartiteGraph`.
* Balanced complete bipartite automorphisms & copy counts:
  `SimpleGraph.card_iso_completeBipartiteGraph_self`,
  `SimpleGraph.IsCompleteBipartiteSubgraphWith`, `SimpleGraph.IsCompleteBipartitePair`,
  `SimpleGraph.labelledCopyCount_completeBipartiteGraph_self_eq`,
  `SimpleGraph.copyCount_completeBipartiteGraph_self_eq`,
  `SimpleGraph.copyCount_completeBipartiteGraph_two_top_four`.
* Canonical open conjecture: `SimpleGraph.CompleteBipartiteCopyTuranConjectureAt`,
  `SimpleGraph.CompleteBipartiteCopyTuranConjecture`,
  `SimpleGraph.completeBipartiteCopyTuranConjectureAt_iff_tendsto`,
  `SimpleGraph.CompleteBipartiteCopyTuranConjectureAt.comp_tendsto`.

## References

* N. Alon and C. Shikhelman, *Many $T$ copies in $H$-free graphs*, J. Combin. Theory Ser. B
  **121** (2016), 146–172.
* T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
* Vladislav Taranchuk, *$K_{2, t+1}$-free graphs containing an optimal number of $K_{t, t}$'s*,
  arXiv:2606.02855 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology Asymptotics

namespace SimpleGraph

/-! ### 1. Vertex-Count Monotonicity of Generalized Turán Numbers -/

section Monotonicity

private def padIsolated {m : ℕ} (n : ℕ) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin n) where
  Adj i j := ∃ (hi : i.val < m) (hj : j.val < m), G.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
  symm := ⟨fun _ _ ⟨hi, hj, hadj⟩ ↦ ⟨hj, hi, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj⟩

private def padIsolatedCopy {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m)) :
    Copy G (padIsolated n G) where
  toHom :=
    { toFun := Fin.castLE hmn
      map_rel' := fun {i j} hadj ↦ ⟨i.isLt, j.isLt, hadj⟩ }
  injective' := (Fin.castLEEmb hmn).injective

private lemma copyCount_le_of_copy {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (ι : Copy G₁ G₂) (H : SimpleGraph W) :
    G₁.copyCount H ≤ G₂.copyCount H := by
  classical
  let emb : {G' : G₁.Subgraph // Nonempty (H ≃g G'.coe)} ↪
      {G' : G₂.Subgraph // Nonempty (H ≃g G'.coe)} :=
    { toFun := fun x ↦ ⟨x.val.map ι.toHom, x.property.map fun φ ↦ (ι.isoSubgraphMap x.val).comp φ⟩
      inj' := by
        rintro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ h
        have hmap : S₁.map ι.toHom = S₂.map ι.toHom := congrArg Subtype.val h
        apply Subtype.ext
        ext u v
        · constructor <;> intro hu
          · have hmem : ι u ∈ (S₁.map ι.toHom).verts := ⟨u, hu, rfl⟩
            rw [hmap] at hmem
            rcases hmem with ⟨a, ha, hai⟩
            exact ι.injective hai ▸ ha
          · have hmem : ι u ∈ (S₂.map ι.toHom).verts := ⟨u, hu, rfl⟩
            rw [← hmap] at hmem
            rcases hmem with ⟨a, ha, hai⟩
            exact ι.injective hai ▸ ha
        · constructor <;> intro huv
          · have hadj : (S₁.map ι.toHom).Adj (ι u) (ι v) := by
              rw [Subgraph.map_adj]; exact ⟨u, v, huv, rfl, rfl⟩
            rw [hmap, Subgraph.map_adj] at hadj
            rcases hadj with ⟨a, b, hab, hau, hbv⟩
            exact (ι.injective hau) ▸ (ι.injective hbv) ▸ hab
          · have hadj : (S₂.map ι.toHom).Adj (ι u) (ι v) := by
              rw [Subgraph.map_adj]; exact ⟨u, v, huv, rfl, rfl⟩
            rw [← hmap, Subgraph.map_adj] at hadj
            rcases hadj with ⟨a, b, hab, hau, hbv⟩
            exact (ι.injective hau) ▸ (ι.injective hbv) ▸ hab }
  rw [copyCount, copyCount]
  exact Fintype.card_le_of_embedding emb

private lemma free_padIsolated {m : ℕ} (n : ℕ) {U : Type*} {F : SimpleGraph U}
    (hF : ∀ u : U, ∃ v : U, F.Adj u v) {G : SimpleGraph (Fin m)} (hFG : F.Free G) :
    F.Free (padIsolated n G) := by
  rintro ⟨f⟩
  have hlt : ∀ u : U, (f u).val < m := by
    intro u
    obtain ⟨v, huv⟩ := hF u
    obtain ⟨hu, _, _⟩ := f.toHom.map_adj huv
    exact hu
  let gHom : F →g G :=
    { toFun := fun u ↦ ⟨(f u).val, hlt u⟩
      map_rel' := fun {u v} huv ↦ by
        obtain ⟨_, _, hadj⟩ := f.toHom.map_adj huv
        exact hadj }
  refine hFG ⟨{ toHom := gHom
                injective' := fun u v h ↦
                  f.injective (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)) }⟩

private lemma isBipartite_padIsolated {m : ℕ} (n : ℕ) {G : SimpleGraph (Fin m)}
    (hbip : G.IsBipartite) : (padIsolated n G).IsBipartite := by
  rcases hbip with ⟨c⟩
  exact ⟨Coloring.mk (fun i ↦ if hi : i.val < m then c ⟨i.val, hi⟩ else 0)
    fun {i j} ⟨hi, hj, hadj⟩ ↦ by
      simp only [dite_eq_left hi, dite_eq_left hj]; exact c.valid hadj⟩

/-- Vertex-count monotonicity of `generalizedExtremalNumber`: if every vertex of the forbidden
graph `F` has at least one neighbor, then `ex(m, H, F) ≤ ex(n, H, F)` whenever `m ≤ n`. -/
theorem generalizedExtremalNumber_mono {m n : ℕ} (hmn : m ≤ n) {W U : Type*}
    (H : SimpleGraph W) {F : SimpleGraph U} (hF : ∀ u : U, ∃ v : U, F.Adj u v) :
    generalizedExtremalNumber m H F ≤ generalizedExtremalNumber n H F := by
  rw [generalizedExtremalNumber_le_iff]
  intro G hFG
  exact (copyCount_le_of_copy (padIsolatedCopy hmn G) H).trans
    (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) (free_padIsolated n hF hFG))

/-- Vertex-count monotonicity of `bipartiteGeneralizedExtremalNumber`: if every vertex of the
forbidden graph `F` has at least one neighbor, then `ex_bip(m, H, F) ≤ ex_bip(n, H, F)` whenever
`m ≤ n`. -/
theorem bipartiteGeneralizedExtremalNumber_mono {m n : ℕ} (hmn : m ≤ n) {W U : Type*}
    (H : SimpleGraph W) {F : SimpleGraph U} (hF : ∀ u : U, ∃ v : U, F.Adj u v) :
    bipartiteGeneralizedExtremalNumber m H F ≤ bipartiteGeneralizedExtremalNumber n H F := by
  rw [bipartiteGeneralizedExtremalNumber_le_iff]
  intro G hbip hFG
  exact (copyCount_le_of_copy (padIsolatedCopy hmn G) H).trans
    (copyCount_le_bipartiteGeneralizedExtremalNumber (Fintype.card_fin n)
      (isBipartite_padIsolated n hbip) (free_padIsolated n hF hFG))

private lemma exists_adj_completeBipartiteGraph_fin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u : Fin a ⊕ Fin b) : ∃ v : Fin a ⊕ Fin b, (completeBipartiteGraph (Fin a) (Fin b)).Adj u v :=
  match u with
  | .inl _ => ⟨.inr ⟨0, hb⟩, by simp⟩
  | .inr _ => ⟨.inl ⟨0, ha⟩, by simp⟩

/-- Vertex-count monotonicity of `generalizedExtremalNumber` when forbidding a nontrivial complete
bipartite graph `K_{a, b}` (`1 ≤ a`, `1 ≤ b`). -/
theorem generalizedExtremalNumber_mono_completeBipartiteGraph {m n a b : ℕ} (hmn : m ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {W : Type*} (H : SimpleGraph W) :
    generalizedExtremalNumber m H (completeBipartiteGraph (Fin a) (Fin b)) ≤
      generalizedExtremalNumber n H (completeBipartiteGraph (Fin a) (Fin b)) :=
  generalizedExtremalNumber_mono hmn H (exists_adj_completeBipartiteGraph_fin ha hb)

/-- Vertex-count monotonicity of `bipartiteGeneralizedExtremalNumber` when forbidding a nontrivial
complete bipartite graph `K_{a, b}` (`1 ≤ a`, `1 ≤ b`). -/
theorem bipartiteGeneralizedExtremalNumber_mono_completeBipartiteGraph {m n a b : ℕ}
    (hmn : m ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) {W : Type*} (H : SimpleGraph W) :
    bipartiteGeneralizedExtremalNumber m H (completeBipartiteGraph (Fin a) (Fin b)) ≤
      bipartiteGeneralizedExtremalNumber n H (completeBipartiteGraph (Fin a) (Fin b)) :=
  bipartiteGeneralizedExtremalNumber_mono hmn H (exists_adj_completeBipartiteGraph_fin ha hb)

end Monotonicity

/-! ### 2. Automorphism Count and Unlabelled Copy Characterization of $K_{t, t}$ -/

section CompleteBipartiteCopyCount

private def swapCompleteBipartiteIso (α : Type*) :
    completeBipartiteGraph α α ≃g completeBipartiteGraph α α where
  toEquiv := Equiv.sumComm α α
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

private lemma isLeft_apply_inl_of_isLeft {t : ℕ} (ht : 1 ≤ t)
    (τ : completeBipartiteGraph (Fin t) (Fin t) ≃g completeBipartiteGraph (Fin t) (Fin t))
    (h0 : (τ (.inl ⟨0, ht⟩)).isLeft = true) :
    (∀ j : Fin t, (τ (.inr j)).isRight = true) ∧ (∀ i : Fin t, (τ (.inl i)).isLeft = true) := by
  have hright : ∀ j : Fin t, (τ (.inr j)).isRight = true := by
    intro j
    have hadj : (completeBipartiteGraph (Fin t) (Fin t)).Adj (τ (.inl ⟨0, ht⟩)) (τ (.inr j)) :=
      τ.map_rel_iff.mpr (by simp)
    cases hx : τ (.inl ⟨0, ht⟩) <;> cases hy : τ (.inr j) <;> simp_all
  refine ⟨hright, fun i ↦ ?_⟩
  have h0r := hright ⟨0, ht⟩
  have hadj : (completeBipartiteGraph (Fin t) (Fin t)).Adj (τ (.inl i)) (τ (.inr ⟨0, ht⟩)) :=
    τ.map_rel_iff.mpr (by simp)
  cases hx : τ (.inl i) <;> cases hy : τ (.inr ⟨0, ht⟩) <;> simp_all

private lemma eq_completeBipartiteGraphCongr_of_isLeft {t : ℕ} (ht : 1 ≤ t)
    (τ : completeBipartiteGraph (Fin t) (Fin t) ≃g completeBipartiteGraph (Fin t) (Fin t))
    (h0 : (τ (.inl ⟨0, ht⟩)).isLeft = true) :
    ∃ σ ρ : Equiv.Perm (Fin t), τ = completeBipartiteGraphCongr σ ρ := by
  obtain ⟨hr, hl⟩ := isLeft_apply_inl_of_isLeft ht τ h0
  have hsymm0 : (τ.symm (.inl ⟨0, ht⟩)).isLeft = true := by
    cases hu : τ.symm (.inl ⟨0, ht⟩) with
    | inl _ => rfl
    | inr j =>
      have := τ.apply_symm_apply (.inl ⟨0, ht⟩)
      rw [hu] at this
      have hj := hr j
      rw [this] at hj
      exact absurd hj (by simp)
  obtain ⟨hrs, hls⟩ := isLeft_apply_inl_of_isLeft ht τ.symm hsymm0
  let σ : Equiv.Perm (Fin t) :=
    { toFun := fun i ↦ (τ (.inl i)).getLeft (hl i)
      invFun := fun i ↦ (τ.symm (.inl i)).getLeft (hls i)
      left_inv := fun i ↦ Sum.inl_injective <| by
        rw [Sum.inl_getLeft, Sum.inl_getLeft, τ.symm_apply_apply]
      right_inv := fun i ↦ Sum.inl_injective <| by
        rw [Sum.inl_getLeft, Sum.inl_getLeft, τ.apply_symm_apply] }
  let ρ : Equiv.Perm (Fin t) :=
    { toFun := fun j ↦ (τ (.inr j)).getRight (hr j)
      invFun := fun j ↦ (τ.symm (.inr j)).getRight (hrs j)
      left_inv := fun j ↦ Sum.inr_injective <| by
        rw [Sum.inr_getRight, Sum.inr_getRight, τ.symm_apply_apply]
      right_inv := fun j ↦ Sum.inr_injective <| by
        rw [Sum.inr_getRight, Sum.inr_getRight, τ.apply_symm_apply] }
  refine ⟨σ, ρ, ?_⟩
  ext (i | j)
  · exact (Sum.inl_getLeft (τ (.inl i)) (hl i)).symm
  · exact (Sum.inr_getRight (τ (.inr j)) (hr j)).symm

/-- For `t ≥ 1`, the balanced complete bipartite graph `K_{t, t}` has `2 * (t! * t!)`
automorphisms. -/
theorem card_iso_completeBipartiteGraph_self {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (completeBipartiteGraph (Fin t) (Fin t) ≃g
      completeBipartiteGraph (Fin t) (Fin t)) = 2 * (t.factorial * t.factorial) := by
  let toIso : Bool × Equiv.Perm (Fin t) × Equiv.Perm (Fin t) →
      (completeBipartiteGraph (Fin t) (Fin t) ≃g completeBipartiteGraph (Fin t) (Fin t)) :=
    fun ⟨b, σ, ρ⟩ ↦
      if b then (swapCompleteBipartiteIso (Fin t)).comp (completeBipartiteGraphCongr σ ρ)
      else completeBipartiteGraphCongr σ ρ
  have hinj : Function.Injective toIso := by
    rintro ⟨b₁, σ₁, ρ₁⟩ ⟨b₂, σ₂, ρ₂⟩ h
    have hb : b₁ = b₂ := by
      have h0 := congrArg (fun f ↦ (f (.inl ⟨0, ht⟩)).isLeft) h
      cases b₁ <;> cases b₂ <;> simp [toIso, swapCompleteBipartiteIso] at h0 ⊢
    subst hb
    have hcongr : completeBipartiteGraphCongr σ₁ ρ₁ = completeBipartiteGraphCongr σ₂ ρ₂ := by
      cases b₁
      · simpa [toIso] using h
      · simp only [toIso, ↓reduceIte] at h
        ext u
        have hu := congrArg (fun f ↦ swapCompleteBipartiteIso (Fin t) (f u)) h
        simpa [swapCompleteBipartiteIso] using hu
    refine Prod.ext rfl (Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_))
    · exact Sum.inl_injective (congrArg (fun f ↦ f (.inl i)) hcongr)
    · exact Sum.inr_injective (congrArg (fun f ↦ f (.inr j)) hcongr)
  have hsurj : Function.Surjective toIso := by
    intro τ
    cases h0 : (τ (.inl ⟨0, ht⟩)).isLeft
    · have hswap0 : (((swapCompleteBipartiteIso (Fin t)).comp τ) (.inl ⟨0, ht⟩)).isLeft = true := by
        cases hx : τ (.inl ⟨0, ht⟩) <;> simp_all [swapCompleteBipartiteIso]
      obtain ⟨σ, ρ, hτ⟩ := eq_completeBipartiteGraphCongr_of_isLeft ht _ hswap0
      refine ⟨(true, σ, ρ), ?_⟩
      simp only [toIso, ↓reduceIte]
      ext u
      have hu := congrArg (fun f ↦ swapCompleteBipartiteIso (Fin t) (f u)) hτ.symm
      simpa [swapCompleteBipartiteIso] using hu
    · obtain ⟨σ, ρ, hτ⟩ := eq_completeBipartiteGraphCongr_of_isLeft ht τ h0
      exact ⟨(false, σ, ρ), by simpa [toIso] using hτ.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective toIso ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]

/-- Predicate asserting that finite vertex subsets `M, N : Finset V` form the two `t`-element
disjoint parts of a complete bipartite subgraph `K_{t, t}` in `G`. -/
def IsCompleteBipartiteSubgraphWith {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (M N : Finset V) : Prop :=
  #M = t ∧ #N = t ∧ Disjoint M N ∧ G.IsCompleteBetween M N

/-- Definitional unfolding of `SimpleGraph.IsCompleteBipartiteSubgraphWith`. -/
theorem isCompleteBipartiteSubgraphWith_def {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (M N : Finset V) :
    G.IsCompleteBipartiteSubgraphWith t M N =
      (#M = t ∧ #N = t ∧ Disjoint M N ∧ G.IsCompleteBetween M N) := by rfl

@[simp]
theorem isCompleteBipartiteSubgraphWith_iff {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (M N : Finset V) :
    G.IsCompleteBipartiteSubgraphWith t M N ↔
      #M = t ∧ #N = t ∧ Disjoint M N ∧ G.IsCompleteBetween M N := by rfl

/-- Symmetry of `SimpleGraph.IsCompleteBipartiteSubgraphWith` in the two vertex parts. -/
theorem IsCompleteBipartiteSubgraphWith.symm {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {M N : Finset V} (h : G.IsCompleteBipartiteSubgraphWith t M N) :
    G.IsCompleteBipartiteSubgraphWith t N M := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  rw [isCompleteBetween_comm]
  exact h.2.2.2

/-- Predicate on unordered pairs `p : Sym2 (Finset V)` asserting that `p = s(M, N)` consists of
two disjoint `t`-element subsets completely joined in `G`. -/
def IsCompleteBipartitePair {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (p : Sym2 (Finset V)) : Prop :=
  Sym2.lift ⟨fun M N ↦ G.IsCompleteBipartiteSubgraphWith t M N,
    fun _ _ ↦ propext ⟨IsCompleteBipartiteSubgraphWith.symm,
      IsCompleteBipartiteSubgraphWith.symm⟩⟩ p

/-- Definitional unfolding of `SimpleGraph.IsCompleteBipartitePair`. -/
theorem isCompleteBipartitePair_def {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (p : Sym2 (Finset V)) :
    G.IsCompleteBipartitePair t p =
      Sym2.lift ⟨fun M N ↦ G.IsCompleteBipartiteSubgraphWith t M N,
        fun _ _ ↦ propext ⟨IsCompleteBipartiteSubgraphWith.symm,
          IsCompleteBipartiteSubgraphWith.symm⟩⟩ p := by rfl

@[simp]
theorem isCompleteBipartitePair_mk_iff {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (M N : Finset V) :
    G.IsCompleteBipartitePair t s(M, N) ↔ G.IsCompleteBipartiteSubgraphWith t M N := by rfl

private lemma isCompleteBipartiteSubgraphWith_image_copy {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (f : Copy (completeBipartiteGraph (Fin t) (Fin t)) G) :
    G.IsCompleteBipartiteSubgraphWith t
      (univ.image fun i : Fin t ↦ f (.inl i))
      (univ.image fun j : Fin t ↦ f (.inr j)) := by
  have hinjL : Function.Injective (fun i : Fin t ↦ f (.inl i)) :=
    fun _ _ h ↦ Sum.inl_injective (f.injective h)
  have hinjR : Function.Injective (fun j : Fin t ↦ f (.inr j)) :=
    fun _ _ h ↦ Sum.inr_injective (f.injective h)
  have hcomp : G.IsCompleteBetween
      (univ.image fun i : Fin t ↦ f (.inl i))
      (univ.image fun j : Fin t ↦ f (.inr j)) := by
    intro x hx y hy
    rw [mem_coe, mem_image] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨j, _, rfl⟩
    exact f.toHom.map_adj (by simp)
  exact ⟨by rw [card_image_of_injective _ hinjL, card_univ, Fintype.card_fin],
    by rw [card_image_of_injective _ hinjR, card_univ, Fintype.card_fin],
    Finset.disjoint_coe.mp hcomp.disjoint, hcomp⟩

/-- The number of labelled copies of `K_{t, t}` (`t ≥ 1`) in a finite simple graph `G` equals
`2 * (t! * t!)` times the number of unordered pairs `s(M, N)` of disjoint `t`-element subsets
completely joined in `G`. -/
theorem labelledCopyCount_completeBipartiteGraph_self_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    G.labelledCopyCount (completeBipartiteGraph (Fin t) (Fin t)) =
      2 * (t.factorial * t.factorial) *
        Nat.card {p : Sym2 (Finset V) // G.IsCompleteBipartitePair t p} := by
  classical
  let OrdPair := {q : Finset V × Finset V // G.IsCompleteBipartiteSubgraphWith t q.1 q.2}
  let SymPair := {p : Sym2 (Finset V) // G.IsCompleteBipartitePair t p}
  let π₁ : Copy (completeBipartiteGraph (Fin t) (Fin t)) G → OrdPair := fun f ↦
    ⟨(univ.image (fun i : Fin t ↦ f (.inl i)), univ.image (fun j : Fin t ↦ f (.inr j))),
      isCompleteBipartiteSubgraphWith_image_copy f⟩
  have hfib₁ (q : OrdPair) :
      Nat.card {f : Copy (completeBipartiteGraph (Fin t) (Fin t)) G // π₁ f = q} =
        t.factorial * t.factorial := by
    rcases q with ⟨⟨M, N⟩, hMN⟩
    let efib : {f : Copy (completeBipartiteGraph (Fin t) (Fin t)) G // π₁ f = ⟨(M, N), hMN⟩} ≃
        (Fin t ≃ M) × (Fin t ≃ N) :=
      { toFun := fun ⟨f, hf⟩ ↦
          let hM : univ.image (fun i : Fin t ↦ f (.inl i)) = M :=
            congrArg (fun q ↦ q.val.1) hf
          let hN : univ.image (fun j : Fin t ↦ f (.inr j)) = N :=
            congrArg (fun q ↦ q.val.2) hf
          (Equiv.ofBijective
            (fun i ↦ ⟨f (.inl i), hM ▸ mem_image_of_mem _ (mem_univ i)⟩)
            ⟨fun _ _ h ↦ Sum.inl_injective (f.injective (congrArg Subtype.val h)),
              fun ⟨x, hx⟩ ↦ by
                rw [← hM, mem_image] at hx
                rcases hx with ⟨i, _, rfl⟩
                exact ⟨i, rfl⟩⟩,
          Equiv.ofBijective
            (fun j ↦ ⟨f (.inr j), hN ▸ mem_image_of_mem _ (mem_univ j)⟩)
            ⟨fun _ _ h ↦ Sum.inr_injective (f.injective (congrArg Subtype.val h)),
              fun ⟨y, hy⟩ ↦ by
                rw [← hN, mem_image] at hy
                rcases hy with ⟨j, _, rfl⟩
                exact ⟨j, rfl⟩⟩)
        invFun := fun ⟨eM, eN⟩ ↦
          ⟨{ toHom :=
               { toFun := Sum.elim (fun i ↦ (eM i).val) (fun j ↦ (eN j).val)
                 map_rel' := by
                   rintro (i | j) (i' | j') hadj
                   · simp at hadj
                   · exact hMN.2.2.2 (eM i).property (eN j').property
                   · exact (hMN.2.2.2 (eM i').property (eN j).property).symm
                   · simp at hadj }
             injective' := by
               rintro (i₁ | j₁) (i₂ | j₂) h
               · exact congrArg Sum.inl (eM.injective (Subtype.ext h))
               · exfalso
                 have hval : (eM i₁).val = (eN j₂).val := h
                 exact Finset.disjoint_left.mp hMN.2.2.1 (eM i₁).property (hval ▸ (eN j₂).property)
               · exfalso
                 have hval : (eN j₁).val = (eM i₂).val := h
                 exact Finset.disjoint_left.mp hMN.2.2.1 (hval ▸ (eM i₂).property) (eN j₁).property
               · exact congrArg Sum.inr (eN.injective (Subtype.ext h)) },
           Subtype.ext <| Prod.ext
             (Finset.ext fun x ↦ by
               change x ∈ univ.image (fun i : Fin t ↦ (eM i).val) ↔ x ∈ M
               simp only [mem_image, mem_univ, true_and]
               exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eM i).property,
                 fun hx ↦ ⟨eM.symm ⟨x, hx⟩, congrArg Subtype.val (eM.apply_symm_apply ⟨x, hx⟩)⟩⟩)
             (Finset.ext fun y ↦ by
               change y ∈ univ.image (fun j : Fin t ↦ (eN j).val) ↔ y ∈ N
               simp only [mem_image, mem_univ, true_and]
               exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eN j).property,
                 fun hy ↦ ⟨eN.symm ⟨y, hy⟩, congrArg Subtype.val (eN.apply_symm_apply ⟨y, hy⟩)⟩⟩)⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by ext (i | j) <;> rfl)
        right_inv := fun ⟨eM, eN⟩ ↦ Prod.ext
          (Equiv.ext fun i ↦ Subtype.ext rfl)
          (Equiv.ext fun j ↦ Subtype.ext rfl) }
    let ePermM : (Fin t ≃ M) ≃ Equiv.Perm (Fin t) :=
      Equiv.equivCongr (Equiv.refl (Fin t)) (M.equivFinOfCardEq hMN.1)
    let ePermN : (Fin t ≃ N) ≃ Equiv.Perm (Fin t) :=
      Equiv.equivCongr (Equiv.refl (Fin t)) (N.equivFinOfCardEq hMN.2.1)
    rw [Nat.card_congr efib, Nat.card_congr (Equiv.prodCongr ePermM ePermN),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  let π₂ : OrdPair → SymPair := fun q ↦ ⟨s(q.val.1, q.val.2), q.property⟩
  have hfib₂ (p : SymPair) : Nat.card {q : OrdPair // π₂ q = p} = 2 := by
    rcases p with ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ M N =>
      have hMN : G.IsCompleteBipartiteSubgraphWith t M N := hp
      have hne : M ≠ N := by
        intro heq
        have hdisj : Disjoint M M := heq ▸ hMN.2.2.1
        have hemp : M = ∅ := disjoint_self.mp hdisj
        have hcard := hMN.1
        rw [hemp, card_empty] at hcard
        omega
      let toFib : Bool → {q : OrdPair // π₂ q = ⟨s(M, N), hp⟩} := fun b ↦
        if b then ⟨⟨(N, M), hMN.symm⟩, Subtype.ext Sym2.eq_swap⟩
        else ⟨⟨(M, N), hMN⟩, rfl⟩
      have hinj₂ : Function.Injective toFib := by
        intro b₁ b₂ h
        cases b₁ <;> cases b₂
        · rfl
        · exfalso; exact hne (congrArg (fun x ↦ x.val.val.1) h)
        · exfalso; exact hne (congrArg (fun x ↦ x.val.val.1) h).symm
        · rfl
      have hsurj₂ : Function.Surjective toFib := by
        rintro ⟨⟨⟨M', N'⟩, h'⟩, heq⟩
        have hsym : s(M', N') = s(M, N) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨false, Subtype.ext (Subtype.ext rfl)⟩
        · exact ⟨true, Subtype.ext (Subtype.ext rfl)⟩
      rw [← Nat.card_congr (Equiv.ofBijective toFib ⟨hinj₂, hsurj₂⟩), Nat.card_eq_fintype_card,
        Fintype.card_bool]
  have hcard₁ : Nat.card (Copy (completeBipartiteGraph (Fin t) (Fin t)) G) =
      (t.factorial * t.factorial) * Nat.card OrdPair := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π₁), Nat.card_sigma]
    simp only [hfib₁, sum_const, card_univ, smul_eq_mul, mul_comm, Fintype.card_eq_nat_card]
  have hcard₂ : Nat.card OrdPair = 2 * Nat.card SymPair := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π₂), Nat.card_sigma]
    simp only [hfib₂, sum_const, card_univ, smul_eq_mul, mul_comm, Fintype.card_eq_nat_card]
  rw [labelledCopyCount, Fintype.card_eq_nat_card, hcard₁, hcard₂]
  ring

/-- For `t ≥ 1`, the number of unlabelled copies of `K_{t, t}` in a finite simple graph `G` equals
the cardinality of the set of unordered pairs `s(M, N)` of disjoint `t`-element subsets completely
joined in `G`. -/
theorem copyCount_completeBipartiteGraph_self_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) :
    G.copyCount (completeBipartiteGraph (Fin t) (Fin t)) =
      Nat.card {p : Sym2 (Finset V) // G.IsCompleteBipartitePair t p} := by
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G
    (completeBipartiteGraph (Fin t) (Fin t))
  rw [card_iso_completeBipartiteGraph_self ht,
    labelledCopyCount_completeBipartiteGraph_self_eq G ht] at horb
  have hpos : 0 < 2 * (t.factorial * t.factorial) := by positivity
  exact Nat.mul_left_cancel hpos horb.symm

/-- Benchmark witness: the complete graph `K_4` contains exactly `3` unlabelled copies of
`K_{2, 2}`. -/
theorem copyCount_completeBipartiteGraph_two_top_four :
    (⊤ : SimpleGraph (Fin 4)).copyCount (completeBipartiteGraph (Fin 2) (Fin 2)) = 3 := by
  let eCopy : Copy (completeBipartiteGraph (Fin 2) (Fin 2)) (⊤ : SimpleGraph (Fin 4)) ≃
      ((Fin 2 ⊕ Fin 2) ↪ Fin 4) :=
    { toFun := fun f ↦ ⟨f, f.injective⟩
      invFun := fun e ↦ ⟨⟨e, fun {_ _} huv ↦ e.injective.ne huv.ne⟩, e.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlab : (⊤ : SimpleGraph (Fin 4)).labelledCopyCount
      (completeBipartiteGraph (Fin 2) (Fin 2)) = 24 := by
    classical
    rw [labelledCopyCount, Fintype.card_eq_nat_card, Nat.card_congr eCopy,
      Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin]
    decide
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount (⊤ : SimpleGraph (Fin 4))
    (completeBipartiteGraph (Fin 2) (Fin 2))
  have haut : Nat.card (completeBipartiteGraph (Fin 2) (Fin 2) ≃g
      completeBipartiteGraph (Fin 2) (Fin 2)) = 8 := by
    rw [card_iso_completeBipartiteGraph_self (by decide : 1 ≤ 2)]; decide
  rw [hlab, haut] at horb
  omega

end CompleteBipartiteCopyCount

/-! ### 3. Canonical Open Conjecture for $\mathrm{ex}(n, K_{t, t}, K_{2, t+1})$ -/

section OpenConjecture

/-- Parameterized asymptotic generalized Turán conjecture at parameter `t`:
`ex(n, K_{t, t}, K_{2, t+1}) - n^2 / (2 t (t - 1)) = o(n^2 / (2 t (t - 1)))` as `n → ∞`. -/
def CompleteBipartiteCopyTuranConjectureAt (t : ℕ) : Prop :=
  (fun n : ℕ ↦
    (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t))
      (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) -
      (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))
    =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))

/-- Definitional unfolding of `SimpleGraph.CompleteBipartiteCopyTuranConjectureAt`. -/
theorem completeBipartiteCopyTuranConjectureAt_def (t : ℕ) :
    CompleteBipartiteCopyTuranConjectureAt t =
      ((fun n : ℕ ↦
        (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) -
          (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))) := by rfl

@[simp]
theorem completeBipartiteCopyTuranConjectureAt_iff (t : ℕ) :
    CompleteBipartiteCopyTuranConjectureAt t ↔
      (fun n : ℕ ↦
        (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) -
          (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by rfl

/-- Canonical open conjecture asserting `CompleteBipartiteCopyTuranConjectureAt t` for every
`t ≥ 2`: `ex(n, K_{t, t}, K_{2, t+1}) = (1 + o(1)) n^2 / (2 t (t - 1))` as `n → ∞`. -/
def CompleteBipartiteCopyTuranConjecture : Prop :=
  ∀ t : ℕ, 2 ≤ t → CompleteBipartiteCopyTuranConjectureAt t

/-- Definitional unfolding of `SimpleGraph.CompleteBipartiteCopyTuranConjecture`. -/
theorem completeBipartiteCopyTuranConjecture_def :
    CompleteBipartiteCopyTuranConjecture =
      (∀ t : ℕ, 2 ≤ t → CompleteBipartiteCopyTuranConjectureAt t) := by rfl

@[simp]
theorem completeBipartiteCopyTuranConjecture_iff :
    CompleteBipartiteCopyTuranConjecture ↔
      ∀ t : ℕ, 2 ≤ t → CompleteBipartiteCopyTuranConjectureAt t := by rfl

/-- Ratio-limit characterization of `CompleteBipartiteCopyTuranConjectureAt t` for `2 ≤ t`. -/
theorem completeBipartiteCopyTuranConjectureAt_iff_tendsto {t : ℕ} (ht : 2 ≤ t) :
    CompleteBipartiteCopyTuranConjectureAt t ↔
      Tendsto
        (fun n : ℕ ↦
          (generalizedExtremalNumber n
            (completeBipartiteGraph (Fin t) (Fin t))
            (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) /
            ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))))
        atTop (nhds 1) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden : 0 < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have ht1 : 0 < (t : ℝ) - 1 := by linarith
    positivity
  have hg_ne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    exact ne_of_gt (div_pos hn_pos hden)
  rw [completeBipartiteCopyTuranConjectureAt_iff, Asymptotics.isLittleO_iff_tendsto']
  · constructor <;> intro hlim
    · have h1 := hlim.add_const (1 : ℝ)
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [hg_ne] with n hn
      rw [sub_div, div_self hn, sub_add_cancel]
    · have h0 := hlim.sub_const (1 : ℝ)
      rw [sub_self] at h0
      refine h0.congr' ?_
      filter_upwards [hg_ne] with n hn
      rw [sub_div, div_self hn]
  · filter_upwards [hg_ne] with n hn hzero
    exact absurd hzero hn

/-- Filter-composition stability of `CompleteBipartiteCopyTuranConjectureAt t` along any map
`f : α → ℕ` tending to `atTop`. -/
theorem CompleteBipartiteCopyTuranConjectureAt.comp_tendsto {t : ℕ}
    (h : CompleteBipartiteCopyTuranConjectureAt t) {α : Type*} {l : Filter α} {f : α → ℕ}
    (hf : Tendsto f l atTop) :
    (fun a ↦
      (generalizedExtremalNumber (f a)
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) -
        (f a : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))
      =o[l] (fun a ↦ (f a : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) :=
  (completeBipartiteCopyTuranConjectureAt_iff t |>.mp h).comp_tendsto hf

end OpenConjecture

end SimpleGraph
