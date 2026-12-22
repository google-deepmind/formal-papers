module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Spanning Subdivisions and Rooted $K_{2,\ell}$-Subdivisions

This module develops spanning topological minor models and rooted spanning subdivisions of
complete bipartite graphs `K_{2,\ell}` on `SimpleGraph`:

* `SimpleGraph.IsSpanningTopologicalMinorModel`, `SimpleGraph.IsSpanningTopologicalMinor`:
  topological minor embeddings whose branch vertices and subdivision paths cover all vertices of
  the host graph `G`.
* `SimpleGraph.IsRootedKTwoLSpanningSubdivision`: spanning subdivision of `K_{2,\ell}` rooted
  at two prescribed vertices `u` and `v`, with symmetry, supergraph monotonicity, isomorphism
  invariance, and the path-splitting constructor
  `SimpleGraph.IsRootedKTwoLSpanningSubdivision.of_paths`.
* **Hamiltonicity bridges**: `SimpleGraph.IsRootedKTwoLSpanningSubdivision.hasHamiltonianPath`,
  `SimpleGraph.hasHamiltonianPath_iff_exists_isRootedKTwoLSpanningSubdivision_one`, and
  `SimpleGraph.IsRootedKTwoLSpanningSubdivision.isHamiltonian`.
* **Menger separator obstruction**: `IsRootedKTwoLSpanningSubdivision.card_separator_le` and
  `not_isRootedKTwoLSpanningSubdivision_of_separator`, together with positive and negative
  witnesses on `⊤ : SimpleGraph (Fin 4)` and `pathGraph 4`.

## References

* Alberto Espuny Díaz, Pranshu Gupta, Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia,
  *Dirac's theorem for graphs of bounded bandwidth*, arXiv:2407.05889 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {W V V' : Type*}

/-- A topological minor model of `H` in `G` is *spanning* if every vertex of `G` belongs to the
branch image `Set.range f` or lies on at least one subdivision path `P h`. -/
@[expose]
def IsSpanningTopologicalMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
      (∀ z : V, (∃ w : W, f w = z) ∨ ∃ (u v : W) (h : H.Adj u v), z ∈ (P h).support)

/-- Definitional expansion of `SimpleGraph.IsSpanningTopologicalMinorModel`. -/
lemma isSpanningTopologicalMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsSpanningTopologicalMinorModel H G f =
      (Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
          (∀ z : V, (∃ w : W, f w = z) ∨
            ∃ (u v : W) (h : H.Adj u v), z ∈ (P h).support)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsSpanningTopologicalMinorModel`. -/
lemma isSpanningTopologicalMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsSpanningTopologicalMinorModel H G f ↔
      Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
          (∀ z : V, (∃ w : W, f w = z) ∨
            ∃ (u v : W) (h : H.Adj u v), z ∈ (P h).support) := Iff.rfl

/-- Every spanning topological minor model is in particular a topological minor model. -/
theorem IsSpanningTopologicalMinorModel.isTopologicalMinorModel {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : IsSpanningTopologicalMinorModel H G f) :
    IsTopologicalMinorModel H G f :=
  let ⟨hinj, P, hsymm, hpath, havoid, hdisj, _⟩ := hf
  ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩

/-- Spanning topological minor models push forward along host-graph inclusions `G ≤ G'`. -/
theorem IsSpanningTopologicalMinorModel.mono_graph {H : SimpleGraph W} {G G' : SimpleGraph V}
    {f : W → V} (hGG' : G ≤ G') (hf : IsSpanningTopologicalMinorModel H G f) :
    IsSpanningTopologicalMinorModel H G' f := by
  obtain ⟨hinj, P, hsymm, hpath, havoid, hdisj, hcov⟩ := hf
  refine ⟨hinj, fun _ _ h ↦ (P h).mapLe hGG', ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; simp [hsymm h]
  · intro u v h; exact (hpath h).mapLe hGG'
  · intro u v h w hw; exact havoid h w (by simpa using hw)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    exact hdisj h₁ h₂ hne z (by simpa using hz₁) (by simpa using hz₂)
  · intro z
    rcases hcov z with hz | ⟨u, v, h, hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨u, v, h, by simpa using hz⟩

/-- `G` contains a spanning subdivision of `H`. -/
@[expose]
def IsSpanningTopologicalMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, IsSpanningTopologicalMinorModel H G f

/-- Definitional expansion of `SimpleGraph.IsSpanningTopologicalMinor`. -/
lemma isSpanningTopologicalMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsSpanningTopologicalMinor H G = ∃ f : W → V, IsSpanningTopologicalMinorModel H G f := rfl

/-- Unfolding characterization of `SimpleGraph.IsSpanningTopologicalMinor`. -/
lemma isSpanningTopologicalMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsSpanningTopologicalMinor H G ↔ ∃ f : W → V, IsSpanningTopologicalMinorModel H G f := Iff.rfl

/-- Every spanning topological minor is in particular a topological minor. -/
theorem IsSpanningTopologicalMinor.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsSpanningTopologicalMinor H G) : IsTopologicalMinor H G :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isTopologicalMinorModel⟩

/-- Reflexivity of `SimpleGraph.IsSpanningTopologicalMinor`: every graph is a spanning
topological minor of itself. -/
theorem IsSpanningTopologicalMinor.refl (G : SimpleGraph V) : IsSpanningTopologicalMinor G G := by
  refine ⟨id, Function.injective_id, fun _ _ h ↦ h.toWalk, ?_, ?_, ?_, ?_, fun z ↦ .inl ⟨z, rfl⟩⟩
  · intro _ _ _; rfl
  · intro _ _ h; exact Walk.IsPath.mk' (by simp [Adj.toWalk, h.ne])
  · intro _ _ h w hw; simpa [Adj.toWalk] using hw
  · intro _ _ _ _ _ _ _ z hz₁ hz₂
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₁ hz₂
    exact ⟨hz₁, hz₂⟩

/-- `G` contains a spanning subdivision of `K_{2, ℓ}` rooted at `u` and `v`: there is a spanning
topological minor model `f` of `completeBipartiteGraph (Fin 2) (Fin ℓ)` in `G` mapping
`Sum.inl 0 ↦ u` and `Sum.inl 1 ↦ v`. -/
@[expose]
def IsRootedKTwoLSpanningSubdivision (G : SimpleGraph V) (ℓ : ℕ) (u v : V) : Prop :=
  ∃ f : Fin 2 ⊕ Fin ℓ → V,
    IsSpanningTopologicalMinorModel (completeBipartiteGraph (Fin 2) (Fin ℓ)) G f ∧
      f (Sum.inl 0) = u ∧ f (Sum.inl 1) = v

/-- Definitional expansion of `SimpleGraph.IsRootedKTwoLSpanningSubdivision`. -/
lemma isRootedKTwoLSpanningSubdivision_def (G : SimpleGraph V) (ℓ : ℕ) (u v : V) :
    G.IsRootedKTwoLSpanningSubdivision ℓ u v =
      (∃ f : Fin 2 ⊕ Fin ℓ → V,
        IsSpanningTopologicalMinorModel (completeBipartiteGraph (Fin 2) (Fin ℓ)) G f ∧
          f (Sum.inl 0) = u ∧ f (Sum.inl 1) = v) := rfl

/-- Unfolding characterization of `SimpleGraph.IsRootedKTwoLSpanningSubdivision`. -/
lemma isRootedKTwoLSpanningSubdivision_iff (G : SimpleGraph V) (ℓ : ℕ) (u v : V) :
    G.IsRootedKTwoLSpanningSubdivision ℓ u v ↔
      ∃ f : Fin 2 ⊕ Fin ℓ → V,
        IsSpanningTopologicalMinorModel (completeBipartiteGraph (Fin 2) (Fin ℓ)) G f ∧
          f (Sum.inl 0) = u ∧ f (Sum.inl 1) = v := Iff.rfl

/-- The two root vertices of a rooted `K_{2, ℓ}` spanning subdivision are distinct. -/
theorem IsRootedKTwoLSpanningSubdivision.ne {G : SimpleGraph V} {ℓ : ℕ} {u v : V}
    (h : G.IsRootedKTwoLSpanningSubdivision ℓ u v) : u ≠ v := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  exact hf.1.ne (fun heq ↦ by cases heq)

private lemma k2l_swap_adj {ℓ : ℕ} {σ : Fin 2 ⊕ Fin ℓ ≃ Fin 2 ⊕ Fin ℓ}
    (hσ : σ = Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)) {a b : Fin 2 ⊕ Fin ℓ}
    (hab : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a b) :
    (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (σ a) (σ b) := by
  subst hσ
  rcases a with ia | ja <;> rcases b with ib | jb <;>
    simp only [completeBipartiteGraph_adj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply] at hab ⊢ <;>
    simp at hab ⊢

/-- A rooted `K_{2, ℓ}` spanning subdivision is symmetric in its two root vertices. -/
theorem IsRootedKTwoLSpanningSubdivision.symm {G : SimpleGraph V} {ℓ : ℕ} {u v : V}
    (h : G.IsRootedKTwoLSpanningSubdivision ℓ u v) : G.IsRootedKTwoLSpanningSubdivision ℓ v u := by
  obtain ⟨f, ⟨hinj, P, hsymm, hpath, havoid, hdisj, hcov⟩, hu, hv⟩ := h
  let σ : Fin 2 ⊕ Fin ℓ ≃ Fin 2 ⊕ Fin ℓ := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)
  have hσ_adj : ∀ {a b}, (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a b →
      (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (σ a) (σ b) := k2l_swap_adj rfl
  have hσ_symm : ∀ {a b}, (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a b →
      (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (σ.symm a) (σ.symm b) := by
    intro a b hab
    have : σ.symm = Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _) := by
      ext x; rcases x with i | j <;> simp [σ]
    exact k2l_swap_adj this hab
  refine ⟨f ∘ σ, ⟨hinj.comp σ.injective, fun _ _ hab ↦ P (hσ_adj hab), ?_, ?_, ?_, ?_, ?_⟩,
    by simp [σ, hv], by simp [σ, hu]⟩
  · intro _ _ hab; exact hsymm (hσ_adj hab)
  · intro _ _ hab; exact hpath (hσ_adj hab)
  · intro _ _ hab w hw
    rcases havoid (hσ_adj hab) (σ w) hw with h1 | h2
    · exact .inl (σ.injective h1)
    · exact .inr (σ.injective h2)
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne z hz₁ hz₂
    have hne' : s(σ a₁, σ b₁) ≠ s(σ a₂, σ b₂) := fun heq ↦ by
      apply hne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [σ.injective h1, σ.injective h2]
      · rw [σ.injective h1, σ.injective h2, Sym2.eq_swap]
    exact hdisj (hσ_adj h₁) (hσ_adj h₂) hne' z hz₁ hz₂
  · intro z
    rcases hcov z with ⟨w, rfl⟩ | ⟨a, b, hab, hz⟩
    · exact .inl ⟨σ.symm w, by simp⟩
    · refine .inr ⟨σ.symm a, σ.symm b, hσ_symm hab, ?_⟩
      have heq_supp : ∀ {a₁ b₁ a₂ b₂ : Fin 2 ⊕ Fin ℓ} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h₁ : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a₁ b₁)
          (h₂ : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a₂ b₂),
          (P h₁).support = (P h₂).support := by
        rintro _ _ _ _ rfl rfl _ _; rfl
      simpa only [heq_supp (σ.apply_symm_apply a) (σ.apply_symm_apply b) _ hab] using hz

/-- Rooted `K_{2, ℓ}` spanning subdivisions push forward along supergraph inclusions `G ≤ H`. -/
theorem IsRootedKTwoLSpanningSubdivision.mono {G H : SimpleGraph V} {ℓ : ℕ} {u v : V}
    (hGH : G ≤ H) (h : G.IsRootedKTwoLSpanningSubdivision ℓ u v) :
    H.IsRootedKTwoLSpanningSubdivision ℓ u v :=
  let ⟨f, hf, hu, hv⟩ := h; ⟨f, hf.mono_graph hGH, hu, hv⟩

/-- Forgetting the root vertices of a rooted `K_{2, ℓ}` spanning subdivision yields a spanning
topological minor of `completeBipartiteGraph (Fin 2) (Fin ℓ)` in `G`. -/
theorem IsRootedKTwoLSpanningSubdivision.isSpanningTopologicalMinor {G : SimpleGraph V} {ℓ : ℕ}
    {u v : V} (h : G.IsRootedKTwoLSpanningSubdivision ℓ u v) :
    IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin ℓ)) G :=
  let ⟨f, hf, _⟩ := h; ⟨f, hf⟩

private lemma IsSpanningTopologicalMinorModel.map_iso {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') {f : W → V}
    (hf : IsSpanningTopologicalMinorModel H G f) :
    IsSpanningTopologicalMinorModel H G' (e ∘ f) := by
  obtain ⟨hinj, P, hsymm, hpath, havoid, hdisj, hcov⟩ := hf
  refine ⟨e.injective.comp hinj, fun _ _ h ↦ (P h).map e.toHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; dsimp; rw [hsymm h, Walk.reverse_map]
  · intro u v h; exact (hpath h).map e.injective
  · intro u v h w hw
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, hz, hzeq⟩ := hw
    exact havoid h w (e.injective hzeq ▸ hz)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rw [Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨z₁, hz₁', rfl⟩ := hz₁
    obtain ⟨z₂, hz₂', hzeq⟩ := hz₂
    rw [e.injective hzeq] at hz₂'
    obtain ⟨ha, hb⟩ := hdisj h₁ h₂ hne z₁ hz₁' hz₂'
    exact ⟨ha.imp (congrArg e) (congrArg e), hb.imp (congrArg e) (congrArg e)⟩
  · intro z
    rcases hcov (e.symm z) with ⟨w, hw⟩ | ⟨u, v, h, hz⟩
    · exact .inl ⟨w, by simp [hw]⟩
    · refine .inr ⟨u, v, h, ?_⟩
      rw [Walk.support_map, List.mem_map]
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩

/-- Rooted `K_{2, ℓ}` spanning subdivisions are invariant under graph isomorphisms. -/
theorem Iso.isRootedKTwoLSpanningSubdivision_iff {G : SimpleGraph V} {H : SimpleGraph V'}
    (e : G ≃g H) (ℓ : ℕ) (u v : V) :
    G.IsRootedKTwoLSpanningSubdivision ℓ u v ↔
      H.IsRootedKTwoLSpanningSubdivision ℓ (e u) (e v) := by
  refine ⟨fun ⟨f, hf, hu, hv⟩ ↦ ⟨e ∘ f, hf.map_iso e, by simp [hu], by simp [hv]⟩,
    fun ⟨f, hf, hu, hv⟩ ↦ ⟨e.symm ∘ f, hf.map_iso e.symm, by simp [hu], by simp [hv]⟩⟩

private lemma k2l_adj_classify {ℓ : ℕ} {a b : Fin 2 ⊕ Fin ℓ}
    (h : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a b) :
    ∃ (i : Fin 2) (j : Fin ℓ), s(a, b) = s(Sum.inl i, Sum.inr j) := by
  rcases a with ia | ja <;> rcases b with ib | jb
  · exact False.elim (by simp at h)
  · exact ⟨ia, jb, rfl⟩
  · exact ⟨ib, ja, Sym2.eq_swap⟩
  · exact False.elim (by simp at h)

private lemma of_paths_inj {G : SimpleGraph V} {ℓ : ℕ} {u v : V} (huv : u ≠ v)
    {s t : Fin ℓ → V} {P : ∀ j : Fin ℓ, G.Walk (s j) (t j)}
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → (P j₁).support.Disjoint (P j₂).support)
    {z : Fin ℓ → V} (hz_mem : ∀ j, z j ∈ (P j).support)
    (hz_u : ∀ j, z j ≠ u) (hz_v : ∀ j, z j ≠ v) :
    Function.Injective (fun x : Fin 2 ⊕ Fin ℓ ↦ match x with
      | Sum.inl 0 => u
      | Sum.inl 1 => v
      | Sum.inr j => z j) := by
  intro a b hab
  rcases a with ia | ja <;> rcases b with ib | jb
  · fin_cases ia <;> fin_cases ib <;> simp_all
  · fin_cases ia
    · exact absurd hab.symm (hz_u jb)
    · exact absurd hab.symm (hz_v jb)
  · fin_cases ib
    · exact absurd hab (hz_u ja)
    · exact absurd hab (hz_v ja)
  · by_contra hjne
    have hab' : z ja = z jb := hab
    exact hdisj ja jb (fun h ↦ hjne (congrArg Sum.inr h)) (hz_mem ja) (hab' ▸ hz_mem jb)

private lemma of_paths_avoid {G : SimpleGraph V} {ℓ : ℕ} {u v : V} {s t : Fin ℓ → V}
    {P : ∀ j : Fin ℓ, G.Walk (s j) (t j)} {z : Fin ℓ → V} (hz_mem : ∀ j, z j ∈ (P j).support)
    (hz_u : ∀ j, z j ≠ u) (hz_v : ∀ j, z j ≠ v)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → (P j₁).support.Disjoint (P j₂).support)
    {pL : ∀ j : Fin ℓ, G.Walk (s j) (z j)} {pR : ∀ j : Fin ℓ, G.Walk (z j) (t j)}
    (hpL_sub : ∀ j x, x ∈ (pL j).support → x ∈ (P j).support)
    (hpR_sub : ∀ j x, x ∈ (pR j).support → x ∈ (P j).support)
    {leftWalk : ∀ j, G.Walk u (z j)} {rightWalk : ∀ j, G.Walk v (z j)}
    (hleft_sub : ∀ j x, x ∈ (leftWalk j).support → x = u ∨ x ∈ (pL j).support)
    (hright_sub : ∀ j x, x ∈ (rightWalk j).support → x = v ∨ x ∈ (pR j).support)
    (hv_not_left : ∀ j, v ∉ (leftWalk j).support) (hu_not_right : ∀ j, u ∉ (rightWalk j).support)
    (f : Fin 2 ⊕ Fin ℓ → V) (hf0 : f (Sum.inl 0) = u) (hf1 : f (Sum.inl 1) = v)
    (hfinr : ∀ j, f (Sum.inr j) = z j) {a b w : Fin 2 ⊕ Fin ℓ} {i : Fin 2} {j : Fin ℓ}
    (hs : s(a, b) = s(Sum.inl i, Sum.inr j))
    (hxw : (i = 0 ∧ f w ∈ (leftWalk j).support) ∨ (i = 1 ∧ f w ∈ (rightWalk j).support)) :
    w = a ∨ w = b := by
  have hmem_z : ∀ {j' k' : Fin ℓ}, z k' ∈ (P j').support → k' = j' := fun {j' k'} h ↦ by
    by_contra hne; exact hdisj k' j' hne (hz_mem k') h
  have hinc : ∀ x, (x = Sum.inl i ∨ x = Sum.inr j) → x = a ∨ x = b := fun x hx ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact hx.symm
  apply hinc
  rcases hxw with ⟨rfl, hL⟩ | ⟨rfl, hR⟩
  · rcases w with iw | jw
    · fin_cases iw
      · exact .inl rfl
      · change f (Sum.inl 1) ∈ (leftWalk j).support at hL
        rw [hf1] at hL; exact absurd hL (hv_not_left j)
    · rw [hfinr jw] at hL
      rcases hleft_sub j (z jw) hL with hz | hL'
      · exact absurd hz (hz_u jw)
      · exact .inr (congrArg Sum.inr (hmem_z (hpL_sub j (z jw) hL')))
  · rcases w with iw | jw
    · fin_cases iw
      · change f (Sum.inl 0) ∈ (rightWalk j).support at hR
        rw [hf0] at hR; exact absurd hR (hu_not_right j)
      · exact .inl rfl
    · rw [hfinr jw] at hR
      rcases hright_sub j (z jw) hR with hz | hR'
      · exact absurd hz (hz_v jw)
      · exact .inr (congrArg Sum.inr (hmem_z (hpR_sub j (z jw) hR')))

private lemma of_paths_disjoint {G : SimpleGraph V} {ℓ : ℕ} {u v : V} {s t : Fin ℓ → V}
    {P : ∀ j : Fin ℓ, G.Walk (s j) (t j)} {z : Fin ℓ → V}
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → (P j₁).support.Disjoint (P j₂).support)
    {pL : ∀ j : Fin ℓ, G.Walk (s j) (z j)} {pR : ∀ j : Fin ℓ, G.Walk (z j) (t j)}
    (hpL_sub : ∀ j x, x ∈ (pL j).support → x ∈ (P j).support)
    (hpR_sub : ∀ j x, x ∈ (pR j).support → x ∈ (P j).support)
    (hdisj_tail : ∀ j, (pL j).support.Disjoint (pR j).support.tail)
    {leftWalk : ∀ j, G.Walk u (z j)} {rightWalk : ∀ j, G.Walk v (z j)}
    (hleft_sub : ∀ j x, x ∈ (leftWalk j).support → x = u ∨ x ∈ (pL j).support)
    (hright_sub : ∀ j x, x ∈ (rightWalk j).support → x = v ∨ x ∈ (pR j).support)
    (hv_not_left : ∀ j, v ∉ (leftWalk j).support) (hu_not_right : ∀ j, u ∉ (rightWalk j).support)
    (f : Fin 2 ⊕ Fin ℓ → V) (hf0 : f (Sum.inl 0) = u) (hf1 : f (Sum.inl 1) = v)
    (hfinr : ∀ j, f (Sum.inr j) = z j)
    {a₁ b₁ a₂ b₂ : Fin 2 ⊕ Fin ℓ} (hne : s(a₁, b₁) ≠ s(a₂, b₂))
    {i₁ i₂ : Fin 2} {j₁ j₂ : Fin ℓ}
    (hs₁ : s(a₁, b₁) = s(Sum.inl i₁, Sum.inr j₁))
    (hs₂ : s(a₂, b₂) = s(Sum.inl i₂, Sum.inr j₂)) {x : V}
    (hQ1 : (i₁ = 0 ∧ x ∈ (leftWalk j₁).support) ∨ (i₁ = 1 ∧ x ∈ (rightWalk j₁).support))
    (hQ2 : (i₂ = 0 ∧ x ∈ (leftWalk j₂).support) ∨ (i₂ = 1 ∧ x ∈ (rightWalk j₂).support)) :
    (x = f a₁ ∨ x = f b₁) ∧ (x = f a₂ ∨ x = f b₂) := by
  have hmatch : ∀ {i : Fin 2} {j : Fin ℓ} {a b} (hs : s(a, b) = s(Sum.inl i, Sum.inr j)),
      (i = 0 → x = u ∨ x = z j → x = f a ∨ x = f b) ∧
      (i = 1 → x = v ∨ x = z j → x = f a ∨ x = f b) := by
    intro i j a b hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨fun hi hx ↦ ?_, fun hi hx ↦ ?_⟩ <;> subst hi <;> rcases hx with rfl | rfl <;>
      simp [hf0, hf1, hfinr]
  rcases eq_or_ne j₁ j₂ with rfl | hjne
  · have hi_ne : i₁ ≠ i₂ := fun hi ↦ hne (hs₁.trans (hi ▸ hs₂.symm))
    have hx_eq : x = z j₁ := by
      have hLR : x ∈ (leftWalk j₁).support ∧ x ∈ (rightWalk j₁).support := by
        rcases hQ1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases hQ2 with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
        · exact absurd rfl hi_ne
        · exact ⟨h, h'⟩
        · exact ⟨h', h⟩
        · exact absurd rfl hi_ne
      have hpL : x ∈ (pL j₁).support :=
        (hleft_sub j₁ x hLR.1).resolve_left fun hx_u ↦ hu_not_right j₁ (hx_u ▸ hLR.2)
      have hpR : x ∈ (pR j₁).support :=
        (hright_sub j₁ x hLR.2).resolve_left fun hx_v ↦ hv_not_left j₁ (hx_v ▸ hLR.1)
      rw [← (pR j₁).cons_tail_support, List.mem_cons] at hpR
      exact hpR.resolve_right fun hxt ↦ hdisj_tail j₁ hpL hxt
    refine ⟨?_, ?_⟩
    · fin_cases i₁
      · exact (hmatch hs₁).1 rfl (.inr hx_eq)
      · exact (hmatch hs₁).2 rfl (.inr hx_eq)
    · fin_cases i₂
      · exact (hmatch hs₂).1 rfl (.inr hx_eq)
      · exact (hmatch hs₂).2 rfl (.inr hx_eq)
  · rcases hQ1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hQ2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · have hx1 := (hleft_sub j₁ x h1).imp_right (hpL_sub j₁ x)
      have hx2 := (hleft_sub j₂ x h2).imp_right (hpL_sub j₂ x)
      have hxu : x = u := hx1.elim id fun hx1' ↦
        hx2.elim id fun hx2' ↦ False.elim (hdisj j₁ j₂ hjne hx1' hx2')
      exact ⟨(hmatch hs₁).1 rfl (.inl hxu), (hmatch hs₂).1 rfl (.inl hxu)⟩
    · have hx1 := (hleft_sub j₁ x h1).imp_right (hpL_sub j₁ x)
      have hx2 := (hright_sub j₂ x h2).imp_right (hpR_sub j₂ x)
      rcases hx1 with rfl | hx1'
      · exact absurd h2 (hu_not_right j₂)
      · rcases hx2 with rfl | hx2'
        · exact absurd h1 (hv_not_left j₁)
        · exact False.elim (hdisj j₁ j₂ hjne hx1' hx2')
    · have hx1 := (hright_sub j₁ x h1).imp_right (hpR_sub j₁ x)
      have hx2 := (hleft_sub j₂ x h2).imp_right (hpL_sub j₂ x)
      rcases hx1 with rfl | hx1'
      · exact absurd h2 (hv_not_left j₂)
      · rcases hx2 with rfl | hx2'
        · exact absurd h1 (hu_not_right j₁)
        · exact False.elim (hdisj j₁ j₂ hjne hx1' hx2')
    · have hx1 := (hright_sub j₁ x h1).imp_right (hpR_sub j₁ x)
      have hx2 := (hright_sub j₂ x h2).imp_right (hpR_sub j₂ x)
      have hxv : x = v := hx1.elim id fun hx1' ↦
        hx2.elim id fun hx2' ↦ False.elim (hdisj j₁ j₂ hjne hx1' hx2')
      exact ⟨(hmatch hs₁).2 rfl (.inl hxv), (hmatch hs₂).2 rfl (.inl hxv)⟩

/-- Path-splitting constructor: given `ℓ` pairwise vertex-disjoint simple paths `P j` from
`s j` to `t j` covering `V \ {u, v}`, whose startpoints match or adjoin `u`, endpoints match or
adjoin `v`, avoiding `u` away from `s j` and `v` away from `t j`, and each containing a witness
vertex `z ≠ u, v`, `G` contains a spanning subdivision of `K_{2, ℓ}` rooted at `u` and `v`. -/
theorem IsRootedKTwoLSpanningSubdivision.of_paths {G : SimpleGraph V} {ℓ : ℕ} {u v : V}
    (huv : u ≠ v) {s t : Fin ℓ → V} (P : ∀ j : Fin ℓ, G.Walk (s j) (t j))
    (hpath : ∀ j, (P j).IsPath)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → (P j₁).support.Disjoint (P j₂).support)
    (hcov : ∀ z : V, z = u ∨ z = v ∨ ∃ j : Fin ℓ, z ∈ (P j).support)
    (hs_adj : ∀ j, s j = u ∨ G.Adj u (s j))
    (ht_adj : ∀ j, t j = v ∨ G.Adj (t j) v)
    (hs_avoid : ∀ j, u ∈ (P j).support → s j = u)
    (ht_avoid : ∀ j, v ∈ (P j).support → t j = v)
    (hmid : ∀ j, ∃ z ∈ (P j).support, z ≠ u ∧ z ≠ v) :
    G.IsRootedKTwoLSpanningSubdivision ℓ u v := by
  classical
  choose z hz_mem hz_u hz_v using hmid
  let pL : ∀ j : Fin ℓ, G.Walk (s j) (z j) := fun j ↦ (P j).takeUntil (z j) (hz_mem j)
  let pR : ∀ j : Fin ℓ, G.Walk (z j) (t j) := fun j ↦ (P j).dropUntil (z j) (hz_mem j)
  have hspec : ∀ j : Fin ℓ, (pL j).append (pR j) = P j := fun j ↦ (P j).take_spec (hz_mem j)
  have hpL_sub : ∀ j x, x ∈ (pL j).support → x ∈ (P j).support := fun j x hx ↦
    (P j).support_takeUntil_subset_support (hz_mem j) hx
  have hpR_sub : ∀ j x, x ∈ (pR j).support → x ∈ (P j).support := fun j x hx ↦
    (P j).support_dropUntil_subset_support (hz_mem j) hx
  have hpL_path : ∀ j, (pL j).IsPath := fun j ↦ by
    have h := hspec j ▸ hpath j; rw [Walk.isPath_append] at h; exact h.1
  have hpR_path : ∀ j, (pR j).IsPath := fun j ↦ by
    have h := hspec j ▸ hpath j; rw [Walk.isPath_append'] at h; exact h.2.1
  have hdisj_tail : ∀ j, (pL j).support.Disjoint (pR j).support.tail := fun j ↦ by
    have h := hspec j ▸ hpath j; rw [Walk.isPath_append] at h; exact h.2.2
  have hdisj_drop : ∀ j, (pL j).support.dropLast.Disjoint (pR j).support := fun j ↦ by
    have h := hspec j ▸ hpath j; rw [Walk.isPath_append'] at h; exact h.2.2
  have hv_not_pL : ∀ j, v ∉ (pL j).support := fun j hvL ↦ by
    have htv := ht_avoid j (hpL_sub j v hvL)
    have hnil : ¬ (pR j).Nil := fun h ↦ hz_v j (htv ▸ h.eq)
    exact hdisj_tail j hvL (htv ▸ (pR j).end_mem_tail_support hnil)
  have hu_not_pR : ∀ j, u ∉ (pR j).support := fun j huR ↦ by
    have hsu := hs_avoid j (hpR_sub j u huR)
    have hu_mem : u ∈ (pL j).support := hsu ▸ (pL j).start_mem_support
    rw [← (pL j).dropLast_support_concat, List.mem_append, List.mem_singleton] at hu_mem
    exact hdisj_drop j (hu_mem.resolve_right (hz_u j).symm) huR
  let leftWalk : ∀ j : Fin ℓ, G.Walk u (z j) := fun j ↦
    if hsu : s j = u then (pL j).copy hsu rfl
    else Walk.cons ((hs_adj j).resolve_left hsu) (pL j)
  let rightWalk : ∀ j : Fin ℓ, G.Walk v (z j) := fun j ↦
    if htv : t j = v then (pR j).reverse.copy htv rfl
    else Walk.cons ((ht_adj j).resolve_left htv).symm (pR j).reverse
  have hleft_path : ∀ j, (leftWalk j).IsPath := fun j ↦ by
    dsimp [leftWalk]; split_ifs with hsu
    · simpa using hpL_path j
    · rw [Walk.cons_isPath_iff]
      exact ⟨hpL_path j, fun huL ↦ hsu (hs_avoid j (hpL_sub j u huL))⟩
  have hright_path : ∀ j, (rightWalk j).IsPath := fun j ↦ by
    dsimp [rightWalk]; split_ifs with htv
    · simpa using (hpR_path j).reverse
    · rw [Walk.cons_isPath_iff]
      refine ⟨(hpR_path j).reverse, fun hvR ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hvR
      exact htv (ht_avoid j (hpR_sub j v hvR))
  have hleft_sub : ∀ j x, x ∈ (leftWalk j).support → x = u ∨ x ∈ (pL j).support := by
    intro j x hx; dsimp [leftWalk] at hx; split_ifs at hx
    · exact .inr (by simpa using hx)
    · rw [Walk.support_cons, List.mem_cons] at hx; exact hx
  have hright_sub : ∀ j x, x ∈ (rightWalk j).support → x = v ∨ x ∈ (pR j).support := by
    intro j x hx; dsimp [rightWalk] at hx; split_ifs at hx
    · exact .inr (by simpa using hx)
    · rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx
      exact hx
  have hL_in : ∀ j x, x ∈ (pL j).support → x ∈ (leftWalk j).support := fun j x hx ↦ by
    dsimp [leftWalk]; split_ifs with hsu
    · simpa using hx
    · exact Walk.support_subset_support_cons _ _ hx
  have hR_in : ∀ j x, x ∈ (pR j).support → x ∈ (rightWalk j).support := fun j x hx ↦ by
    dsimp [rightWalk]; split_ifs with htv
    · simpa using hx
    · exact Walk.support_subset_support_cons _ _ (by simpa using hx)
  have hv_not_left : ∀ j, v ∉ (leftWalk j).support := fun j hv ↦
    (hleft_sub j v hv).elim huv.symm (hv_not_pL j)
  have hu_not_right : ∀ j, u ∉ (rightWalk j).support := fun j hu ↦
    (hright_sub j u hu).elim huv (hu_not_pR j)
  let f : Fin 2 ⊕ Fin ℓ → V := fun x ↦ match x with
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr j => z j
  have hinj : Function.Injective f := of_paths_inj huv hdisj hz_mem hz_u hz_v
  let branchWalk : ∀ (i : Fin 2) (j : Fin ℓ), G.Walk (f (Sum.inl i)) (f (Sum.inr j)) :=
    fun i j ↦ match i with
      | ⟨0, _⟩ => (leftWalk j).copy rfl rfl
      | ⟨1, _⟩ => (rightWalk j).copy rfl rfl
  let Q : ∀ ⦃a b : Fin 2 ⊕ Fin ℓ⦄,
      (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a b → G.Walk (f a) (f b) := fun a b hab ↦
    match a, b with
    | Sum.inl i, Sum.inr j => branchWalk i j
    | Sum.inr j, Sum.inl i => (branchWalk i j).reverse
    | Sum.inl _, Sum.inl _ => False.elim (by simp at hab)
    | Sum.inr _, Sum.inr _ => False.elim (by simp at hab)
  have hQ_supp : ∀ {i : Fin 2} {j : Fin ℓ} {a b}
      (h : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj a b),
      s(a, b) = s(Sum.inl i, Sum.inr j) → ∀ x,
        x ∈ (Q h).support ↔
          ((i = 0 ∧ x ∈ (leftWalk j).support) ∨ (i = 1 ∧ x ∈ (rightWalk j).support)) := by
    intro i j a b h hs x
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases i <;> simp [Q, branchWalk]
  refine ⟨f, ⟨hinj, Q, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro a b hab
    rcases a with ia | ja <;> rcases b with ib | jb
    · exact False.elim (by simp at hab)
    · rfl
    · simp [Q]
    · exact False.elim (by simp at hab)
  · intro a b hab
    rcases a with ia | ja <;> rcases b with ib | jb
    · exact False.elim (by simp at hab)
    · fin_cases ia <;> simp [Q, branchWalk, hleft_path, hright_path]
    · fin_cases ib <;> simp [Q, branchWalk, hleft_path, hright_path]
    · exact False.elim (by simp at hab)
  · intro a b hab w hw
    obtain ⟨i, j, hs⟩ := k2l_adj_classify hab
    exact of_paths_avoid hz_mem hz_u hz_v hdisj hpL_sub hpR_sub hleft_sub hright_sub
      hv_not_left hu_not_right f rfl rfl (fun _ ↦ rfl) hs ((hQ_supp hab hs (f w)).mp hw)
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne x hx₁ hx₂
    obtain ⟨i₁, j₁, hs₁⟩ := k2l_adj_classify h₁
    obtain ⟨i₂, j₂, hs₂⟩ := k2l_adj_classify h₂
    exact of_paths_disjoint hdisj hpL_sub hpR_sub hdisj_tail hleft_sub hright_sub hv_not_left
      hu_not_right f rfl rfl (fun _ ↦ rfl) hne hs₁ hs₂ ((hQ_supp h₁ hs₁ x).mp hx₁)
      ((hQ_supp h₂ hs₂ x).mp hx₂)
  · intro x
    rcases hcov x with rfl | rfl | ⟨j, hj⟩
    · exact .inl ⟨Sum.inl 0, rfl⟩
    · exact .inl ⟨Sum.inl 1, rfl⟩
    · rw [← hspec j, Walk.mem_support_append_iff] at hj
      rcases hj with hxL | hxR
      · exact .inr ⟨Sum.inl 0, Sum.inr j, by simp,
          (hQ_supp (by simp : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (Sum.inl 0) (Sum.inr j))
            rfl x).mpr (.inl ⟨rfl, hL_in j x hxL⟩)⟩
      · exact .inr ⟨Sum.inl 1, Sum.inr j, by simp,
          (hQ_supp (by simp : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (Sum.inl 1) (Sum.inr j))
            rfl x).mpr (.inr ⟨rfl, hR_in j x hxR⟩)⟩

/-- Every spanning subdivision of `K_{2, 1}` rooted at `u` and `v` induces a Hamiltonian path
between `u` and `v`. -/
theorem IsRootedKTwoLSpanningSubdivision.exists_walk_isHamiltonian [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : G.IsRootedKTwoLSpanningSubdivision 1 u v) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨f, ⟨hinj, P, hsymm, hpath, _, hdisj, hcov⟩, rfl, rfl⟩ := h
  have h1 : (completeBipartiteGraph (Fin 2) (Fin 1)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
  have h2 : (completeBipartiteGraph (Fin 2) (Fin 1)).Adj (Sum.inr 0) (Sum.inl 1) := by simp
  let p₁ := P h1
  let p₂ := P h2
  have hp : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hpath h1, (hpath h2).tail, fun x hx₁ hx₂ ↦ ?_⟩
    have hne : s((Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 1), Sum.inr 0) ≠ s(Sum.inr 0, Sum.inl 1) :=
      by decide
    obtain ⟨hx_a, hx_b⟩ := hdisj h1 h2 hne x hx₁ (List.mem_of_mem_tail hx₂)
    rcases hx_a with h0 | hmid <;> rcases hx_b with hmid2 | h1'
    · exact absurd (hinj (h0.symm.trans hmid2)) (by decide)
    · exact absurd (hinj (h0.symm.trans h1')) (by decide)
    · exact (hpath h2).start_notMem_tail_support (hmid ▸ hx₂)
    · exact absurd (hinj (hmid.symm.trans h1')) (by decide)
  refine ⟨p₁.append p₂, hp.isHamiltonian_of_mem fun z ↦ ?_⟩
  rcases hcov z with ⟨w, rfl⟩ | ⟨a, b, hab, hz⟩
  · rcases w with i | j
    · fin_cases i
      · exact Walk.support_subset_support_append_left _ _ p₁.start_mem_support
      · exact Walk.support_subset_support_append_right _ _ p₂.end_mem_support
    · fin_cases j
      exact Walk.support_subset_support_append_left _ _ p₁.end_mem_support
  · rcases a with ia | ja <;> rcases b with ib | jb
    · exact False.elim (by simp at hab)
    · fin_cases ia <;> fin_cases jb
      · exact Walk.support_subset_support_append_left _ _ (by convert hz)
      · have hz' : z ∈ (P h2.symm).support := by convert hz
        rw [hsymm h2, Walk.support_reverse, List.mem_reverse] at hz'
        exact Walk.support_subset_support_append_right _ _ hz'
    · fin_cases ja; fin_cases ib
      · have hz' : z ∈ (P h1.symm).support := by convert hz
        rw [hsymm h1, Walk.support_reverse, List.mem_reverse] at hz'
        exact Walk.support_subset_support_append_left _ _ hz'
      · exact Walk.support_subset_support_append_right _ _ (by convert hz)
    · exact False.elim (by simp at hab)

/-- Every rooted `K_{2, 1}` spanning subdivision of `G` witnesses a Hamiltonian path in `G`. -/
theorem IsRootedKTwoLSpanningSubdivision.hasHamiltonianPath [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : G.IsRootedKTwoLSpanningSubdivision 1 u v) :
    HasHamiltonianPath G :=
  let ⟨p, hp⟩ := h.exists_walk_isHamiltonian; ⟨u, v, p, hp⟩

/-- When `3 ≤ Fintype.card V`, containing a Hamiltonian path is equivalent to containing a
spanning subdivision of `K_{2, 1}`. -/
theorem hasHamiltonianPath_iff_exists_isRootedKTwoLSpanningSubdivision_one [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) :
    HasHamiltonianPath G ↔ ∃ u v : V, G.IsRootedKTwoLSpanningSubdivision 1 u v := by
  refine ⟨fun ⟨u, v, p, hp⟩ ↦ ?_, fun ⟨u, v, h⟩ ↦ h.hasHamiltonianPath⟩
  have hlen : 2 ≤ p.length := by have := hp.length_eq; omega
  let z := p.getVert 1
  have hz : z ∈ p.support := Walk.getVert_mem_support p 1
  let p₁ := p.takeUntil z hz
  let p₂ := p.dropUntil z hz
  have hspec : p₁.append p₂ = p := p.take_spec hz
  have hp_app := hspec ▸ hp.isPath
  rw [Walk.isPath_append'] at hp_app
  obtain ⟨_, hp₂, hdisj12⟩ := hp_app
  have huv : u ≠ v := fun h_eq ↦ by
    have h0 : p.getVert 0 = p.getVert p.length := by simp [h_eq]
    have heq := hp.isPath.getVert_injOn (by simp) (by simp) h0
    omega
  have hzu : z ≠ u := fun h_eq ↦ by
    have h0 : p.getVert 1 = p.getVert 0 := by simpa [z] using h_eq
    have heq := hp.isPath.getVert_injOn (by simp; omega) (by simp) h0
    omega
  have hzv : z ≠ v := fun h_eq ↦ by
    have h0 : p.getVert 1 = p.getVert p.length := by simpa [z] using h_eq
    have heq := hp.isPath.getVert_injOn (by simp; omega) (by simp) h0
    omega
  have hu_not_p2 : u ∉ p₂.support := fun hu2 ↦ by
    have hcat := p₁.dropLast_support_concat
    have hu_mem : u ∈ p₁.support := p₁.start_mem_support
    rw [← hcat, List.mem_append, List.mem_singleton] at hu_mem
    exact hdisj12 (hu_mem.resolve_right hzu.symm) hu2
  have hadj_uz : G.Adj u z := by
    have h0 := p.getVert_zero
    have hadj := p.adj_getVert_succ (i := 0) (by omega)
    simpa [z, h0] using hadj
  refine ⟨u, v, IsRootedKTwoLSpanningSubdivision.of_paths huv (s := fun _ ↦ z) (t := fun _ ↦ v)
    (P := fun _ ↦ p₂) (fun _ ↦ hp₂)
    (fun j₁ j₂ h ↦ by fin_cases j₁; fin_cases j₂; exact absurd rfl h) (fun w ↦ ?_)
    (fun _ ↦ .inr hadj_uz) (fun _ ↦ .inl rfl) (fun _ hu ↦ absurd hu hu_not_p2) (fun _ _ ↦ rfl)
    (fun _ ↦ ⟨z, p₂.start_mem_support, hzu, hzv⟩)⟩
  have hwm : w ∈ (p₁.append p₂).support := hspec ▸ hp.mem_support w
  rw [Walk.mem_support_append_iff] at hwm
  rcases hwm with hw1 | hw2
  · have hlen1 : p₁.length = 1 :=
      hp.isPath.getVert_injOn (p.length_takeUntil_le_length hz) (by simp; omega)
        (p.getVert_length_takeUntil hz)
    have hsupp_len : p₁.support.length = 2 := by rw [Walk.length_support, hlen1]
    rw [List.mem_iff_getElem] at hw1
    obtain ⟨i, hi, rfl⟩ := hw1
    rw [hsupp_len] at hi
    rw [← Walk.getVert_eq_support_getElem _ (by omega)]
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact .inl p₁.getVert_zero
    · refine .inr (.inr ⟨0, ?_⟩)
      rw [← hlen1, Walk.getVert_length]; exact p₂.start_mem_support
  · exact .inr (.inr ⟨0, hw2⟩)

/-- Every spanning subdivision of `K_{2, 2}` yields a Hamiltonian cycle in `G`. -/
theorem IsRootedKTwoLSpanningSubdivision.isHamiltonian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : G.IsRootedKTwoLSpanningSubdivision 2 u v) :
    G.IsHamiltonian := by
  obtain ⟨f, ⟨hinj, P, hsymm, hpath, havoid, hdisj, hcov⟩, rfl, rfl⟩ := h
  have h00 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
  have h01 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inr 0) (Sum.inl 1) := by simp
  have h10 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 0) (Sum.inr 1) := by simp
  have h11 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inr 1) (Sum.inl 1) := by simp
  let p := (P h00).append (P h01)
  let q := (P h10).append (P h11)
  have hjoin : ∀ {j : Fin 2}
      (ha : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 0) (Sum.inr j))
      (hb : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inr j) (Sum.inl 1)),
      ((P ha).append (P hb)).IsPath := fun {j} ha hb ↦ by
    rw [Walk.isPath_append]
    refine ⟨hpath ha, (hpath hb).tail, fun x hx₁ hx₂ ↦ ?_⟩
    have hne : s((Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2), Sum.inr j) ≠ s(Sum.inr j, Sum.inl 1) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    obtain ⟨hx_a, hx_b⟩ := hdisj ha hb hne x hx₁ (List.mem_of_mem_tail hx₂)
    rcases hx_a with hx0 | hmid <;> rcases hx_b with hmid2 | hx1
    · exact absurd (hinj (hx0.symm.trans hmid2)) (by simp)
    · exact absurd (hinj (hx0.symm.trans hx1)) (by simp)
    · exact (hpath hb).start_notMem_tail_support (hmid ▸ hx₂)
    · exact absurd (hinj (hmid.symm.trans hx1)) (by simp)
  have hinter : p.InternallyDisjoint q := by
    rw [Walk.internallyDisjoint_def]
    intro x hxp hxq
    simp only [p, q, Walk.mem_support_append_iff] at hxp hxq
    rcases hxp with hx | hx <;> rcases hxq with hy | hy
    · obtain ⟨ha, hb⟩ := hdisj h00 h10 (by decide) x hx hy
      rcases ha with rfl | h1
      · exact .inl rfl
      · rcases hb with rfl | h2
        · exact .inl rfl
        · exact absurd (hinj (h1.symm.trans h2)) (by decide)
    · obtain ⟨ha, hb⟩ := hdisj h00 h11 (by decide) x hx hy
      rcases ha with rfl | h1
      · exact .inl rfl
      · rcases hb with h2 | rfl
        · exact absurd (hinj (h1.symm.trans h2)) (by decide)
        · exact .inr rfl
    · obtain ⟨ha, hb⟩ := hdisj h01 h10 (by decide) x hx hy
      rcases ha with h1 | rfl
      · rcases hb with rfl | h2
        · exact .inl rfl
        · exact absurd (hinj (h1.symm.trans h2)) (by decide)
      · exact .inr rfl
    · obtain ⟨ha, hb⟩ := hdisj h01 h11 (by decide) x hx hy
      rcases ha with h1 | rfl
      · rcases hb with h2 | rfl
        · exact absurd (hinj (h1.symm.trans h2)) (by decide)
        · exact .inr rfl
      · exact .inr rfl
  have hpq : p ≠ q := fun heq ↦ by
    have hz0 : f (Sum.inr 0) ∈ p.support :=
      Walk.support_subset_support_append_left _ _ (P h00).end_mem_support
    rw [heq] at hz0
    dsimp [q] at hz0
    rw [Walk.mem_support_append_iff] at hz0
    rcases hz0 with hz0 | hz0 <;> rcases havoid _ (Sum.inr 0) hz0 with h | h <;>
      exact absurd h (by decide)
  have hc : (p.append q.reverse).IsCycle :=
    hinter.isCycle_append_reverse (hjoin h00 h01) (hjoin h10 h11) hpq
  have hmem_branch : ∀ (i j : Fin 2)
      (h : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl i) (Sum.inr j)) z,
      z ∈ (P h).support → z ∈ p.support ∨ z ∈ q.support := by
    intro i j h z hz
    fin_cases i <;> fin_cases j <;> dsimp [p, q]
    · exact .inl (Walk.support_subset_support_append_left _ _ (by convert hz))
    · exact .inr (Walk.support_subset_support_append_left _ _ (by convert hz))
    · have hz' : z ∈ (P h01.symm).support := by convert hz
      rw [hsymm h01, Walk.support_reverse, List.mem_reverse] at hz'
      exact .inl (Walk.support_subset_support_append_right _ _ hz')
    · have hz' : z ∈ (P h11.symm).support := by convert hz
      rw [hsymm h11, Walk.support_reverse, List.mem_reverse] at hz'
      exact .inr (Walk.support_subset_support_append_right _ _ hz')
  refine Walk.IsHamiltonianCycle.isHamiltonian
    (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, fun z ↦ ?_⟩)
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
  rcases hcov z with ⟨w, rfl⟩ | ⟨a, b, hab, hz⟩
  · rcases w with i | j
    · fin_cases i
      · exact .inl (Walk.support_subset_support_append_left _ _ (P h00).start_mem_support)
      · exact .inl (Walk.support_subset_support_append_right _ _ (P h01).end_mem_support)
    · fin_cases j
      · exact .inl (Walk.support_subset_support_append_left _ _ (P h00).end_mem_support)
      · exact .inr (Walk.support_subset_support_append_left _ _ (P h10).end_mem_support)
  · rcases a with ia | ja <;> rcases b with ib | jb
    · exact False.elim (by simp at hab)
    · exact hmem_branch ia jb hab z hz
    · have hz' : z ∈ (P hab.symm).support := by
        rw [hsymm hab, Walk.support_reverse, List.mem_reverse]; exact hz
      exact hmem_branch ib ja hab.symm z hz'
    · exact False.elim (by simp at hab)

/-- Menger separator obstruction: if deleting `X` (`u ∉ X`, `v ∉ X`) disconnects `u` from `v` in
`G`, then any rooted spanning subdivision of `K_{2, ℓ}` at `u` and `v` requires `ℓ ≤ X.card`. -/
theorem IsRootedKTwoLSpanningSubdivision.card_separator_le {G : SimpleGraph V} {ℓ : ℕ} {u v : V}
    (h : G.IsRootedKTwoLSpanningSubdivision ℓ u v) {X : Finset V} (hu : u ∉ X) (hv : v ∉ X)
    (hX : ¬ (G.induce (X : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ℓ ≤ X.card := by
  classical
  obtain ⟨f, ⟨hinj, P, _, _, _, hdisj, _⟩, rfl, rfl⟩ := h
  let Q : Fin ℓ → G.Walk (f (Sum.inl 0)) (f (Sum.inl 1)) := fun j ↦
    (P (by simp : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (Sum.inl 0) (Sum.inr j))).append
      (P (by simp : (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (Sum.inr j) (Sum.inl 1)))
  have hQ : ∀ w, w ≠ f (Sum.inl 0) → w ≠ f (Sum.inl 1) →
      Finset.card (Finset.univ.filter fun j : Fin ℓ ↦ w ∈ (Q j).support) ≤ 1 := by
    intro w hw0 hw1
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    rw [Finset.mem_filter] at hj₁ hj₂
    by_contra hjne
    have hside : ∀ {j : Fin ℓ}, w ∈ (Q j).support →
        w ∈ (P (by simp :
          (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (Sum.inl 0) (Sum.inr j))).support ∨
        w ∈ (P (by simp :
          (completeBipartiteGraph (Fin 2) (Fin ℓ)).Adj (Sum.inr j) (Sum.inl 1))).support :=
      fun hw ↦ (Walk.mem_support_append_iff _ _).mp hw
    rcases hside hj₁.2 with h₁ | h₁ <;> rcases hside hj₂.2 with h₂ | h₂
    · have hne : s((Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin ℓ), Sum.inr j₁) ≠
          s(Sum.inl 0, Sum.inr j₂) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hjne (Sum.inr.inj h)
        · cases h
      obtain ⟨ha, hb⟩ := hdisj _ _ hne w h₁ h₂
      rcases ha with rfl | h1
      · exact hw0 rfl
      · rcases hb with rfl | h2
        · exact hw0 rfl
        · exact hjne (Sum.inr.inj (hinj (h1.symm.trans h2)))
    · have hne : s((Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin ℓ), Sum.inr j₁) ≠
          s(Sum.inr j₂, Sum.inl 1) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      obtain ⟨ha, hb⟩ := hdisj _ _ hne w h₁ h₂
      rcases ha with rfl | h1
      · exact hw0 rfl
      · rcases hb with h2 | rfl
        · exact hjne (Sum.inr.inj (hinj (h1.symm.trans h2)))
        · exact hw1 rfl
    · have hne : s(Sum.inr j₁, (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin ℓ)) ≠
          s(Sum.inl 0, Sum.inr j₂) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      obtain ⟨ha, hb⟩ := hdisj _ _ hne w h₁ h₂
      rcases ha with h1 | rfl
      · rcases hb with rfl | h2
        · exact hw0 rfl
        · exact hjne (Sum.inr.inj (hinj (h1.symm.trans h2)))
      · exact hw1 rfl
    · have hne : s(Sum.inr j₁, (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin ℓ)) ≠
          s(Sum.inr j₂, Sum.inl 1) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hjne (Sum.inr.inj h)
        · cases h
      obtain ⟨ha, hb⟩ := hdisj _ _ hne w h₁ h₂
      rcases ha with h1 | rfl
      · rcases hb with h2 | rfl
        · exact hjne (Sum.inr.inj (hinj (h1.symm.trans h2)))
        · exact hw1 rfl
      · exact hw1 rfl
  simpa using card_le_sum_of_not_reachable_induce (G := G) (P := Q) (c := fun _ ↦ 1) hQ hu hv hX

/-- Contrapositive form of the Menger separator obstruction. -/
theorem not_isRootedKTwoLSpanningSubdivision_of_separator {G : SimpleGraph V} {ℓ : ℕ} {u v : V}
    {X : Finset V} (hcard : X.card < ℓ) (hu : u ∉ X) (hv : v ∉ X)
    (hX : ¬ (G.induce (X : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ¬ G.IsRootedKTwoLSpanningSubdivision ℓ u v :=
  fun hsub ↦ absurd (hsub.card_separator_le hu hv hX) (Nat.not_le_of_gt hcard)

/-- The complete graph `⊤ : SimpleGraph (Fin 4)` contains a spanning subdivision of `K_{2, 2}`
rooted at `0` and `3`. -/
theorem isRootedKTwoLSpanningSubdivision_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsRootedKTwoLSpanningSubdivision 2 0 3 := by
  refine IsRootedKTwoLSpanningSubdivision.of_paths (by decide : (0 : Fin 4) ≠ 3)
    (s := ![1, 2]) (t := ![1, 2]) (P := fun _ ↦ Walk.nil) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; simp
  · intro j₁ j₂ hjne x hx₁ hx₂
    fin_cases j₁ <;> fin_cases j₂
    · exact False.elim (hjne rfl)
    · simp only [Walk.support_nil, List.mem_singleton] at hx₁ hx₂
      exact absurd (hx₁.symm.trans hx₂) (by decide)
    · simp only [Walk.support_nil, List.mem_singleton] at hx₁ hx₂
      exact absurd (hx₁.symm.trans hx₂) (by decide)
    · exact False.elim (hjne rfl)
  · intro z; fin_cases z <;> simp
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp
  · intro j hj; fin_cases j <;> simp at hj
  · intro j hj; fin_cases j <;> simp at hj
  · intro j; fin_cases j
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨2, by simp, by decide⟩

/-- Negative spanning subdivision witness: `pathGraph 4` has no spanning subdivision of `K_{2, 2}`
rooted at `0` and `3`, obstructed by the separator `{1}`. -/
theorem not_isRootedKTwoLSpanningSubdivision_pathGraph_four :
    ¬ (pathGraph 4).IsRootedKTwoLSpanningSubdivision 2 0 3 := by
  refine not_isRootedKTwoLSpanningSubdivision_of_separator (X := {1}) (by decide)
    (by decide) (by decide) ?_
  rintro ⟨w⟩
  let S : Set (Fin 4) := ({1} : Finset (Fin 4))
  let f : ↥Sᶜ → Bool := fun x ↦ decide (x.val.val = 0)
  have hf : ∀ {a b : ↥Sᶜ}, ((pathGraph 4).induce Sᶜ).Adj a b → f a = f b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton] at ha hb
    rw [induce_adj, pathGraph_adj] at hab
    fin_cases a <;> fin_cases b <;> simp at hab ha hb <;> simp [f]
  have hconst : ∀ {a b : ↥Sᶜ} (p : ((pathGraph 4).induce Sᶜ).Walk a b), f a = f b := fun p ↦ by
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hf hadj).trans ih
  have := hconst w
  simp [f] at this

end SimpleGraph
