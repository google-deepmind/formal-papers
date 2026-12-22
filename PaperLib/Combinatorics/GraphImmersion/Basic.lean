module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Graph Immersions: Weak, Strong, and Totally Odd Immersions

Foundational theory of graph immersions on canonical `SimpleGraph` carriers:

1. **Models and relations**: weak (`IsImmersion` / `HasImmersion`), strong (`IsStrongImmersion` /
   `HasStrongImmersion`), totally odd (`IsTotallyOddImmersion` / `HasTotallyOddImmersion`), and
   strong totally odd (`IsStrongTotallyOddImmersion` / `HasStrongTotallyOddImmersion`) immersions,
   with `_def`, `_iff`, `.injective`, `Quot.out` symmetrization (`of_unsymmetrized`), hierarchy
   implications, and edgeless-pattern `@[simp]` lemmas.
2. **Monotonicity, functoriality, and topological-minor bridge**: `mono`, `mono_left`, `Copy` /
   `IsContained` / `refl`, `mapHom`, `comapHom`, `Iso` congruences, and
   `IsTopologicalMinorModel.isStrongImmersion` / `IsTopologicalMinor.hasStrongImmersion`.
3. **Neighborhood, degree, and cardinality bounds with witnesses**:
   `IsImmersion.neighborSetEmbedding`, `encard_neighborSet_le`, `ncard_neighborSet_le`,
   `degree_le`, `HasImmersion.card_le`, and nontrivial separation witnesses on `pathGraph 3` and
   `cycleGraph 4`.

## References

* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section ImmersionDefs

variable {W V : Type*}

/-- An injective map $f \colon W \to V$ extends to a *(weak) immersion* of $H$ in $G$ if there is
an unoriented family of pairwise edge-disjoint simple paths $P(h)$ in $G$ connecting $f(u)$ and
$f(v)$ for each edge $u \sim_H v$ (with $P(h^{\mathrm{symm}}) = P(h)^{\mathrm{rev}}$ so each
unordered edge carries one underlying path). -/
def IsImmersion (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges

lemma isImmersion_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsImmersion H G f = (Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) := rfl

@[grind =]
lemma isImmersion_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsImmersion H G f ↔ Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges := Iff.rfl

/-- Every immersion has an injective branch-vertex map. -/
theorem IsImmersion.injective {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : IsImmersion H G f) : Function.Injective f := hf.1

/-- An injective map $f \colon W \to V$ extends to a *strong immersion* of $H$ in $G$ if it extends
to an immersion whose edge-realizing simple paths have no branch vertices as internal vertices. -/
def IsStrongImmersion (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges

lemma isStrongImmersion_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsStrongImmersion H G f = (Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) := rfl

@[grind =]
lemma isStrongImmersion_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsStrongImmersion H G f ↔ Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges := Iff.rfl

/-- Every strong immersion has an injective branch-vertex map. -/
theorem IsStrongImmersion.injective {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : IsStrongImmersion H G f) : Function.Injective f := hf.1

/-- An injective map $f \colon W \to V$ extends to a *totally odd immersion* of $H$ in $G$ if it
extends to an immersion in which every edge-realizing simple path has odd length. -/
def IsTotallyOddImmersion (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges

lemma isTotallyOddImmersion_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsTotallyOddImmersion H G f = (Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) := rfl

@[grind =]
lemma isTotallyOddImmersion_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsTotallyOddImmersion H G f ↔ Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges := Iff.rfl

/-- Every totally odd immersion has an injective branch-vertex map. -/
theorem IsTotallyOddImmersion.injective {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : IsTotallyOddImmersion H G f) : Function.Injective f := hf.1

/-- An injective map $f \colon W \to V$ extends to a *strong totally odd immersion* of $H$ in $G$
if it extends to a strong immersion in which every edge-realizing simple path has odd length. -/
def IsStrongTotallyOddImmersion (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges

lemma isStrongTotallyOddImmersion_def (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsStrongTotallyOddImmersion H G f = (Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) := rfl

@[grind =]
lemma isStrongTotallyOddImmersion_iff (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsStrongTotallyOddImmersion H G f ↔ Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges := Iff.rfl

/-- Every strong totally odd immersion has an injective branch-vertex map. -/
theorem IsStrongTotallyOddImmersion.injective {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : IsStrongTotallyOddImmersion H G f) : Function.Injective f := hf.1

/-- A host graph $G$ *contains an immersion* of $H$ if some map $f \colon W \to V$ extends to an
immersion of $H$ in $G$. -/
def HasImmersion (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W → V, IsImmersion H G f

lemma hasImmersion_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasImmersion H = ∃ f : W → V, IsImmersion H G f := rfl

@[grind =]
lemma hasImmersion_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasImmersion H ↔ ∃ f : W → V, IsImmersion H G f := Iff.rfl

/-- A host graph $G$ *contains a strong immersion* of $H$ if some map $f \colon W \to V$ extends to
a strong immersion of $H$ in $G$. -/
def HasStrongImmersion (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W → V, IsStrongImmersion H G f

lemma hasStrongImmersion_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasStrongImmersion H = ∃ f : W → V, IsStrongImmersion H G f := rfl

@[grind =]
lemma hasStrongImmersion_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasStrongImmersion H ↔ ∃ f : W → V, IsStrongImmersion H G f := Iff.rfl

/-- A host graph $G$ *contains a totally odd immersion* of $H$ if some map $f \colon W \to V$
extends to a totally odd immersion of $H$ in $G$. -/
def HasTotallyOddImmersion (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W → V, IsTotallyOddImmersion H G f

lemma hasTotallyOddImmersion_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasTotallyOddImmersion H = ∃ f : W → V, IsTotallyOddImmersion H G f := rfl

@[grind =]
lemma hasTotallyOddImmersion_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasTotallyOddImmersion H ↔ ∃ f : W → V, IsTotallyOddImmersion H G f := Iff.rfl

/-- A host graph $G$ *contains a strong totally odd immersion* of $H$ if some map
$f \colon W \to V$ extends to a strong totally odd immersion of $H$ in $G$. -/
def HasStrongTotallyOddImmersion (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W → V, IsStrongTotallyOddImmersion H G f

lemma hasStrongTotallyOddImmersion_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasStrongTotallyOddImmersion H = ∃ f : W → V, IsStrongTotallyOddImmersion H G f := rfl

@[grind =]
lemma hasStrongTotallyOddImmersion_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasStrongTotallyOddImmersion H ↔ ∃ f : W → V, IsStrongTotallyOddImmersion H G f := Iff.rfl

private noncomputable def symmWalk {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    ⦃u v : W⦄ (h : H.Adj u v) : G.Walk (f u) (f v) := by
  classical
  exact if (Quot.out s(u, v)).1 = u then P h else (P h.symm).reverse

private lemma symmWalk_eq_or {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    ⦃u v : W⦄ (h : H.Adj u v) :
    symmWalk P h = P h ∨ symmWalk P h = (P h.symm).reverse := by
  classical
  unfold symmWalk
  split_ifs <;> simp

private lemma symmWalk_symm {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    ⦃u v : W⦄ (h : H.Adj u v) :
    symmWalk P h.symm = (symmWalk P h).reverse := by
  classical
  have hmem : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
  rw [Sym2.mem_iff] at hmem
  have hne : u ≠ v := h.ne
  unfold symmWalk
  rw [Sym2.eq_swap (a := v)]
  rcases hmem with h1 | h2
  · rw [ite_eq_right (h1.trans_ne hne), ite_eq_left h1]
  · rw [ite_eq_left h2, ite_eq_right (h2.trans_ne hne.symm), Walk.reverse_reverse]

private lemma symmWalk_isPath {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    ⦃u v : W⦄ (h : H.Adj u v) : (symmWalk P h).IsPath := by
  rcases symmWalk_eq_or P h with hQ | hQ <;> rw [hQ]
  · exact hpath h
  · exact (hpath h.symm).reverse

private lemma symmWalk_avoid {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    ⦃u v : W⦄ (h : H.Adj u v) (w : W) (hw : f w ∈ (symmWalk P h).support) : w = u ∨ w = v := by
  rcases symmWalk_eq_or P h with hQ | hQ
  · exact havoid h w (hQ ▸ hw)
  · rw [hQ, Walk.support_reverse, List.mem_reverse] at hw
    exact (havoid h.symm w hw).symm

private lemma symmWalk_odd {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (hodd : ∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length)
    ⦃u v : W⦄ (h : H.Adj u v) : Odd (symmWalk P h).length := by
  rcases symmWalk_eq_or P h with hQ | hQ <;> rw [hQ]
  · exact hodd h
  · rw [Walk.length_reverse]; exact hodd h.symm

private lemma symmWalk_disj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges)
    ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (e : Sym2 V)
    (he₁ : e ∈ (symmWalk P h₁).edges) (he₂ : e ∈ (symmWalk P h₂).edges) : False := by
  rcases symmWalk_eq_or P h₁ with hQ₁ | hQ₁ <;> rcases symmWalk_eq_or P h₂ with hQ₂ | hQ₂
  · exact hdisj h₁ h₂ hne e (hQ₁ ▸ he₁) (hQ₂ ▸ he₂)
  · rw [hQ₂, Walk.edges_reverse, List.mem_reverse] at he₂
    exact hdisj h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)]) e (hQ₁ ▸ he₁) he₂
  · rw [hQ₁, Walk.edges_reverse, List.mem_reverse] at he₁
    exact hdisj h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)]) e he₁ (hQ₂ ▸ he₂)
  · rw [hQ₁, Walk.edges_reverse, List.mem_reverse] at he₁
    rw [hQ₂, Walk.edges_reverse, List.mem_reverse] at he₂
    exact hdisj h₁.symm h₂.symm
      (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)]) e he₁ he₂

/-- Constructor for `SimpleGraph.IsImmersion` that canonically symmetrizes any directed family of
pairwise edge-disjoint simple paths along unordered edges using `Quot.out` and walk reversal. -/
theorem IsImmersion.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) :
    IsImmersion H G f :=
  ⟨hf, symmWalk P, symmWalk_symm P, symmWalk_isPath hpath, symmWalk_disj hdisj⟩

/-- Constructor for `SimpleGraph.IsStrongImmersion` that canonically symmetrizes any directed
family of branch-avoiding, pairwise edge-disjoint simple paths along unordered edges. -/
theorem IsStrongImmersion.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) :
    IsStrongImmersion H G f :=
  ⟨hf, symmWalk P, symmWalk_symm P, symmWalk_isPath hpath, symmWalk_avoid havoid,
    symmWalk_disj hdisj⟩

/-- Constructor for `SimpleGraph.IsTotallyOddImmersion` that canonically symmetrizes any directed
family of odd-length, pairwise edge-disjoint simple paths along unordered edges. -/
theorem IsTotallyOddImmersion.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hodd : ∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) :
    IsTotallyOddImmersion H G f :=
  ⟨hf, symmWalk P, symmWalk_symm P, symmWalk_isPath hpath, symmWalk_odd hodd, symmWalk_disj hdisj⟩

/-- Constructor for `SimpleGraph.IsStrongTotallyOddImmersion` that canonically symmetrizes any
directed family of branch-avoiding, odd-length, pairwise edge-disjoint simple paths along unordered
edges. -/
theorem IsStrongTotallyOddImmersion.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Function.Injective f) (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (hodd : ∀ ⦃u v : W⦄ (h : H.Adj u v), Odd (P h).length)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges) :
    IsStrongTotallyOddImmersion H G f :=
  ⟨hf, symmWalk P, symmWalk_symm P, symmWalk_isPath hpath, symmWalk_avoid havoid,
    symmWalk_odd hodd, symmWalk_disj hdisj⟩

end ImmersionDefs

section Hierarchy

variable {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}

/-- Every strong totally odd immersion is a strong immersion. -/
theorem IsStrongTotallyOddImmersion.isStrongImmersion (hf : IsStrongTotallyOddImmersion H G f) :
    IsStrongImmersion H G f :=
  let ⟨h1, P, h2, h3, h4, _, h6⟩ := hf; ⟨h1, P, h2, h3, h4, h6⟩

/-- Every strong totally odd immersion is a totally odd immersion. -/
theorem IsStrongTotallyOddImmersion.isTotallyOddImmersion
    (hf : IsStrongTotallyOddImmersion H G f) : IsTotallyOddImmersion H G f :=
  let ⟨h1, P, h2, h3, _, h5, h6⟩ := hf; ⟨h1, P, h2, h3, h5, h6⟩

/-- Every strong immersion is an immersion. -/
theorem IsStrongImmersion.isImmersion (hf : IsStrongImmersion H G f) : IsImmersion H G f :=
  let ⟨h1, P, h2, h3, _, h5⟩ := hf; ⟨h1, P, h2, h3, h5⟩

/-- Every totally odd immersion is an immersion. -/
theorem IsTotallyOddImmersion.isImmersion (hf : IsTotallyOddImmersion H G f) :
    IsImmersion H G f :=
  let ⟨h1, P, h2, h3, _, h5⟩ := hf; ⟨h1, P, h2, h3, h5⟩

/-- Every strong totally odd immersion is an immersion. -/
theorem IsStrongTotallyOddImmersion.isImmersion (hf : IsStrongTotallyOddImmersion H G f) :
    IsImmersion H G f := hf.isStrongImmersion.isImmersion

/-- Every graph containing a strong totally odd immersion of $H$ contains a strong immersion. -/
theorem HasStrongTotallyOddImmersion.hasStrongImmersion (h : G.HasStrongTotallyOddImmersion H) :
    G.HasStrongImmersion H := let ⟨f, hf⟩ := h; ⟨f, hf.isStrongImmersion⟩

/-- Every graph containing a strong totally odd immersion of $H$ contains a totally odd
immersion. -/
theorem HasStrongTotallyOddImmersion.hasTotallyOddImmersion
    (h : G.HasStrongTotallyOddImmersion H) : G.HasTotallyOddImmersion H :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isTotallyOddImmersion⟩

/-- Every graph containing a strong immersion of $H$ contains an immersion of $H$. -/
theorem HasStrongImmersion.hasImmersion (h : G.HasStrongImmersion H) : G.HasImmersion H :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isImmersion⟩

/-- Every graph containing a totally odd immersion of $H$ contains an immersion of $H$. -/
theorem HasTotallyOddImmersion.hasImmersion (h : G.HasTotallyOddImmersion H) : G.HasImmersion H :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isImmersion⟩

/-- Every graph containing a strong totally odd immersion of $H$ contains an immersion of $H$. -/
theorem HasStrongTotallyOddImmersion.hasImmersion (h : G.HasStrongTotallyOddImmersion H) :
    G.HasImmersion H := h.hasStrongImmersion.hasImmersion

end Hierarchy

section EdgelessSimp

variable {W V : Type*}

@[simp]
lemma isStrongTotallyOddImmersion_bot_iff (G : SimpleGraph V) (f : W → V) :
    IsStrongTotallyOddImmersion (⊥ : SimpleGraph W) G f ↔ Function.Injective f :=
  ⟨IsStrongTotallyOddImmersion.injective, fun hf ↦
    ⟨hf, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
      fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ _ _ h₁ ↦ h₁.elim⟩⟩

@[simp]
lemma isStrongImmersion_bot_iff (G : SimpleGraph V) (f : W → V) :
    IsStrongImmersion (⊥ : SimpleGraph W) G f ↔ Function.Injective f :=
  ⟨IsStrongImmersion.injective,
    fun hf ↦ ((isStrongTotallyOddImmersion_bot_iff G f).mpr hf).isStrongImmersion⟩

@[simp]
lemma isTotallyOddImmersion_bot_iff (G : SimpleGraph V) (f : W → V) :
    IsTotallyOddImmersion (⊥ : SimpleGraph W) G f ↔ Function.Injective f :=
  ⟨IsTotallyOddImmersion.injective,
    fun hf ↦ ((isStrongTotallyOddImmersion_bot_iff G f).mpr hf).isTotallyOddImmersion⟩

@[simp]
lemma isImmersion_bot_iff (G : SimpleGraph V) (f : W → V) :
    IsImmersion (⊥ : SimpleGraph W) G f ↔ Function.Injective f :=
  ⟨IsImmersion.injective,
    fun hf ↦ ((isStrongTotallyOddImmersion_bot_iff G f).mpr hf).isImmersion⟩

@[simp]
lemma hasStrongTotallyOddImmersion_bot_iff (G : SimpleGraph V) :
    G.HasStrongTotallyOddImmersion (⊥ : SimpleGraph W) ↔ Nonempty (W ↪ V) := by
  simp only [hasStrongTotallyOddImmersion_iff, isStrongTotallyOddImmersion_bot_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩⟩, fun ⟨e⟩ ↦ ⟨e, e.injective⟩⟩

@[simp]
lemma hasStrongImmersion_bot_iff (G : SimpleGraph V) :
    G.HasStrongImmersion (⊥ : SimpleGraph W) ↔ Nonempty (W ↪ V) := by
  simp only [hasStrongImmersion_iff, isStrongImmersion_bot_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩⟩, fun ⟨e⟩ ↦ ⟨e, e.injective⟩⟩

@[simp]
lemma hasTotallyOddImmersion_bot_iff (G : SimpleGraph V) :
    G.HasTotallyOddImmersion (⊥ : SimpleGraph W) ↔ Nonempty (W ↪ V) := by
  simp only [hasTotallyOddImmersion_iff, isTotallyOddImmersion_bot_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩⟩, fun ⟨e⟩ ↦ ⟨e, e.injective⟩⟩

@[simp]
lemma hasImmersion_bot_iff (G : SimpleGraph V) :
    G.HasImmersion (⊥ : SimpleGraph W) ↔ Nonempty (W ↪ V) := by
  simp only [hasImmersion_iff, isImmersion_bot_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, hf⟩⟩, fun ⟨e⟩ ↦ ⟨e, e.injective⟩⟩

end EdgelessSimp

section MonotonicityAndFunctoriality

variable {U W V V' : Type*} {H' : SimpleGraph U} {H : SimpleGraph W}
  {G G₁ : SimpleGraph V} {G' G₂ : SimpleGraph V'} {f : W → V}

private lemma mapHom_edges_disj {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (P h₁).edges → e ∉ (P h₂).edges)
    (φ : G →g G') (hφ : Function.Injective φ)
    ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (e : Sym2 V') (he₁ : e ∈ ((P h₁).map φ).edges) (he₂ : e ∈ ((P h₂).map φ).edges) : False := by
  rw [Walk.edges_map, List.mem_map] at he₁ he₂
  rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
  exact hdisj h₁ h₂ hne e₁ he₁ (Sym2.map.injective hφ heq ▸ he₂)

private lemma mapHom_avoid {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (φ : G →g G') (hφ : Function.Injective φ)
    ⦃u v : W⦄ (h : H.Adj u v) (w : W) (hw : φ (f w) ∈ ((P h).map φ).support) : w = u ∨ w = v := by
  rw [Walk.support_map, List.mem_map] at hw
  rcases hw with ⟨x, hx, hxw⟩
  exact havoid h w (hφ hxw ▸ hx)

/-- Pushing an immersion forward along an injective graph homomorphism `φ : G →g G'`. -/
theorem IsImmersion.mapHom (hf : IsImmersion H G f) (φ : G →g G') (hφ : Function.Injective φ) :
    IsImmersion H G' (φ ∘ f) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, hdisj⟩
  exact ⟨hφ.comp hinj, fun _ _ h ↦ (P h).map φ,
    fun _ _ h ↦ by dsimp only; rw [hsymm h, Walk.reverse_map],
    fun _ _ h ↦ (hpath h).map hφ, mapHom_edges_disj hdisj φ hφ⟩

/-- Pushing a strong immersion forward along an injective graph homomorphism `φ : G →g G'`. -/
theorem IsStrongImmersion.mapHom (hf : IsStrongImmersion H G f)
    (φ : G →g G') (hφ : Function.Injective φ) : IsStrongImmersion H G' (φ ∘ f) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩
  exact ⟨hφ.comp hinj, fun _ _ h ↦ (P h).map φ,
    fun _ _ h ↦ by dsimp only; rw [hsymm h, Walk.reverse_map],
    fun _ _ h ↦ (hpath h).map hφ, mapHom_avoid havoid φ hφ, mapHom_edges_disj hdisj φ hφ⟩

/-- Pushing a totally odd immersion forward along an injective graph homomorphism `φ : G →g G'`. -/
theorem IsTotallyOddImmersion.mapHom (hf : IsTotallyOddImmersion H G f)
    (φ : G →g G') (hφ : Function.Injective φ) : IsTotallyOddImmersion H G' (φ ∘ f) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, hodd, hdisj⟩
  exact ⟨hφ.comp hinj, fun _ _ h ↦ (P h).map φ,
    fun _ _ h ↦ by dsimp only; rw [hsymm h, Walk.reverse_map],
    fun _ _ h ↦ (hpath h).map hφ, fun _ _ h ↦ by simpa [Walk.length_map] using hodd h,
    mapHom_edges_disj hdisj φ hφ⟩

/-- Pushing a strong totally odd immersion forward along an injective homomorphism `φ : G →g G'`. -/
theorem IsStrongTotallyOddImmersion.mapHom (hf : IsStrongTotallyOddImmersion H G f)
    (φ : G →g G') (hφ : Function.Injective φ) : IsStrongTotallyOddImmersion H G' (φ ∘ f) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, havoid, hodd, hdisj⟩
  exact ⟨hφ.comp hinj, fun _ _ h ↦ (P h).map φ,
    fun _ _ h ↦ by dsimp only; rw [hsymm h, Walk.reverse_map],
    fun _ _ h ↦ (hpath h).map hφ, mapHom_avoid havoid φ hφ,
    fun _ _ h ↦ by simpa [Walk.length_map] using hodd h, mapHom_edges_disj hdisj φ hφ⟩

/-- Pushing `SimpleGraph.HasImmersion` forward along an injective graph homomorphism. -/
theorem HasImmersion.mapHom (h : G.HasImmersion H) (φ : G →g G') (hφ : Function.Injective φ) :
    G'.HasImmersion H := let ⟨f, hf⟩ := h; ⟨φ ∘ f, hf.mapHom φ hφ⟩

/-- Pushing `SimpleGraph.HasStrongImmersion` forward along an injective graph homomorphism. -/
theorem HasStrongImmersion.mapHom (h : G.HasStrongImmersion H)
    (φ : G →g G') (hφ : Function.Injective φ) : G'.HasStrongImmersion H :=
  let ⟨f, hf⟩ := h; ⟨φ ∘ f, hf.mapHom φ hφ⟩

/-- Pushing `SimpleGraph.HasTotallyOddImmersion` forward along an injective graph homomorphism. -/
theorem HasTotallyOddImmersion.mapHom (h : G.HasTotallyOddImmersion H)
    (φ : G →g G') (hφ : Function.Injective φ) : G'.HasTotallyOddImmersion H :=
  let ⟨f, hf⟩ := h; ⟨φ ∘ f, hf.mapHom φ hφ⟩

/-- Pushing `SimpleGraph.HasStrongTotallyOddImmersion` forward along an injective homomorphism. -/
theorem HasStrongTotallyOddImmersion.mapHom (h : G.HasStrongTotallyOddImmersion H)
    (φ : G →g G') (hφ : Function.Injective φ) : G'.HasStrongTotallyOddImmersion H :=
  let ⟨f, hf⟩ := h; ⟨φ ∘ f, hf.mapHom φ hφ⟩

/-- Pulling an immersion back along an injective pattern homomorphism `ψ : H' →g H`. -/
theorem IsImmersion.comapHom (hf : IsImmersion H G f) (ψ : H' →g H) (hψ : Function.Injective ψ) :
    IsImmersion H' G (f ∘ ψ) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, hdisj⟩
  exact ⟨hinj.comp hψ, fun _ _ h ↦ P (ψ.map_adj h), fun _ _ h ↦ hsymm (ψ.map_adj h),
    fun _ _ h ↦ hpath (ψ.map_adj h), fun _ _ _ _ h₁ h₂ hne ↦
      hdisj (ψ.map_adj h₁) (ψ.map_adj h₂) (fun heq ↦ hne (Sym2.map.injective hψ heq))⟩

/-- Pulling a strong immersion back along an injective pattern homomorphism `ψ : H' →g H`. -/
theorem IsStrongImmersion.comapHom (hf : IsStrongImmersion H G f)
    (ψ : H' →g H) (hψ : Function.Injective ψ) : IsStrongImmersion H' G (f ∘ ψ) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩
  exact ⟨hinj.comp hψ, fun _ _ h ↦ P (ψ.map_adj h), fun _ _ h ↦ hsymm (ψ.map_adj h),
    fun _ _ h ↦ hpath (ψ.map_adj h),
    fun _ _ h w hw ↦ (havoid (ψ.map_adj h) (ψ w) hw).imp (fun h' ↦ hψ h') (fun h' ↦ hψ h'),
    fun _ _ _ _ h₁ h₂ hne ↦
      hdisj (ψ.map_adj h₁) (ψ.map_adj h₂) (fun heq ↦ hne (Sym2.map.injective hψ heq))⟩

/-- Pulling a totally odd immersion back along an injective pattern homomorphism `ψ : H' →g H`. -/
theorem IsTotallyOddImmersion.comapHom (hf : IsTotallyOddImmersion H G f)
    (ψ : H' →g H) (hψ : Function.Injective ψ) : IsTotallyOddImmersion H' G (f ∘ ψ) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, hodd, hdisj⟩
  exact ⟨hinj.comp hψ, fun _ _ h ↦ P (ψ.map_adj h), fun _ _ h ↦ hsymm (ψ.map_adj h),
    fun _ _ h ↦ hpath (ψ.map_adj h), fun _ _ h ↦ hodd (ψ.map_adj h),
    fun _ _ _ _ h₁ h₂ hne ↦
      hdisj (ψ.map_adj h₁) (ψ.map_adj h₂) (fun heq ↦ hne (Sym2.map.injective hψ heq))⟩

/-- Pulling a strong totally odd immersion back along an injective pattern homomorphism. -/
theorem IsStrongTotallyOddImmersion.comapHom (hf : IsStrongTotallyOddImmersion H G f)
    (ψ : H' →g H) (hψ : Function.Injective ψ) : IsStrongTotallyOddImmersion H' G (f ∘ ψ) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, havoid, hodd, hdisj⟩
  exact ⟨hinj.comp hψ, fun _ _ h ↦ P (ψ.map_adj h), fun _ _ h ↦ hsymm (ψ.map_adj h),
    fun _ _ h ↦ hpath (ψ.map_adj h),
    fun _ _ h w hw ↦ (havoid (ψ.map_adj h) (ψ w) hw).imp (fun h' ↦ hψ h') (fun h' ↦ hψ h'),
    fun _ _ h ↦ hodd (ψ.map_adj h), fun _ _ _ _ h₁ h₂ hne ↦
      hdisj (ψ.map_adj h₁) (ψ.map_adj h₂) (fun heq ↦ hne (Sym2.map.injective hψ heq))⟩

/-- Pulling `SimpleGraph.HasImmersion` back along an injective pattern homomorphism. -/
theorem HasImmersion.comapHom (h : G.HasImmersion H) (ψ : H' →g H) (hψ : Function.Injective ψ) :
    G.HasImmersion H' := let ⟨f, hf⟩ := h; ⟨f ∘ ψ, hf.comapHom ψ hψ⟩

/-- Pulling `SimpleGraph.HasStrongImmersion` back along an injective pattern homomorphism. -/
theorem HasStrongImmersion.comapHom (h : G.HasStrongImmersion H)
    (ψ : H' →g H) (hψ : Function.Injective ψ) : G.HasStrongImmersion H' :=
  let ⟨f, hf⟩ := h; ⟨f ∘ ψ, hf.comapHom ψ hψ⟩

/-- Pulling `SimpleGraph.HasTotallyOddImmersion` back along an injective pattern homomorphism. -/
theorem HasTotallyOddImmersion.comapHom (h : G.HasTotallyOddImmersion H)
    (ψ : H' →g H) (hψ : Function.Injective ψ) : G.HasTotallyOddImmersion H' :=
  let ⟨f, hf⟩ := h; ⟨f ∘ ψ, hf.comapHom ψ hψ⟩

/-- Pulling `SimpleGraph.HasStrongTotallyOddImmersion` back along an injective homomorphism. -/
theorem HasStrongTotallyOddImmersion.comapHom (h : G.HasStrongTotallyOddImmersion H)
    (ψ : H' →g H) (hψ : Function.Injective ψ) : G.HasStrongTotallyOddImmersion H' :=
  let ⟨f, hf⟩ := h; ⟨f ∘ ψ, hf.comapHom ψ hψ⟩

/-- Subgraph monotonicity of `SimpleGraph.IsImmersion` in the host graph. -/
theorem IsImmersion.mono (hGG' : G ≤ G₁) (hf : IsImmersion H G f) : IsImmersion H G₁ f :=
  hf.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsStrongImmersion` in the host graph. -/
theorem IsStrongImmersion.mono (hGG' : G ≤ G₁) (hf : IsStrongImmersion H G f) :
    IsStrongImmersion H G₁ f := hf.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsTotallyOddImmersion` in the host graph. -/
theorem IsTotallyOddImmersion.mono (hGG' : G ≤ G₁) (hf : IsTotallyOddImmersion H G f) :
    IsTotallyOddImmersion H G₁ f := hf.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsStrongTotallyOddImmersion` in the host graph. -/
theorem IsStrongTotallyOddImmersion.mono (hGG' : G ≤ G₁) (hf : IsStrongTotallyOddImmersion H G f) :
    IsStrongTotallyOddImmersion H G₁ f := hf.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasImmersion` in the host graph. -/
theorem HasImmersion.mono (hGG' : G ≤ G₁) (h : G.HasImmersion H) : G₁.HasImmersion H :=
  h.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasStrongImmersion` in the host graph. -/
theorem HasStrongImmersion.mono (hGG' : G ≤ G₁) (h : G.HasStrongImmersion H) :
    G₁.HasStrongImmersion H := h.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasTotallyOddImmersion` in the host graph. -/
theorem HasTotallyOddImmersion.mono (hGG' : G ≤ G₁) (h : G.HasTotallyOddImmersion H) :
    G₁.HasTotallyOddImmersion H := h.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasStrongTotallyOddImmersion` in the host graph. -/
theorem HasStrongTotallyOddImmersion.mono (hGG' : G ≤ G₁) (h : G.HasStrongTotallyOddImmersion H) :
    G₁.HasStrongTotallyOddImmersion H := h.mapHom (Hom.ofLE hGG') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsImmersion` in the pattern graph. -/
theorem IsImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H) (hf : IsImmersion H G f) :
    IsImmersion H₀ G f := hf.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsStrongImmersion` in the pattern graph. -/
theorem IsStrongImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H)
    (hf : IsStrongImmersion H G f) : IsStrongImmersion H₀ G f :=
  hf.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsTotallyOddImmersion` in the pattern graph. -/
theorem IsTotallyOddImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H)
    (hf : IsTotallyOddImmersion H G f) : IsTotallyOddImmersion H₀ G f :=
  hf.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.IsStrongTotallyOddImmersion` in the pattern graph. -/
theorem IsStrongTotallyOddImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H)
    (hf : IsStrongTotallyOddImmersion H G f) : IsStrongTotallyOddImmersion H₀ G f :=
  hf.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasImmersion` in the pattern graph. -/
theorem HasImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H) (h : G.HasImmersion H) :
    G.HasImmersion H₀ := h.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasStrongImmersion` in the pattern graph. -/
theorem HasStrongImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H)
    (h : G.HasStrongImmersion H) : G.HasStrongImmersion H₀ :=
  h.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasTotallyOddImmersion` in the pattern graph. -/
theorem HasTotallyOddImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H)
    (h : G.HasTotallyOddImmersion H) : G.HasTotallyOddImmersion H₀ :=
  h.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Subgraph monotonicity of `SimpleGraph.HasStrongTotallyOddImmersion` in the pattern graph. -/
theorem HasStrongTotallyOddImmersion.mono_left {H₀ : SimpleGraph W} (hHH' : H₀ ≤ H)
    (h : G.HasStrongTotallyOddImmersion H) : G.HasStrongTotallyOddImmersion H₀ :=
  h.comapHom (Hom.ofLE hHH') Function.injective_id

/-- Every subgraph copy `f : Copy H G` defines a strong totally odd immersion of $H$ in $G$
witnessed by single-edge paths of length $1$. -/
theorem Copy.isStrongTotallyOddImmersion (f : Copy H G) : IsStrongTotallyOddImmersion H G f := by
  refine ⟨f.injective, fun _ _ h ↦ (f.toHom.map_adj h).toWalk, fun _ _ _ ↦ by simp,
    fun _ _ h ↦ Walk.IsPath.of_adj (f.toHom.map_adj h), ?_, fun _ _ _ ↦ by simp [Adj.toWalk], ?_⟩
  · intro u v h w hw
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw.imp (fun h' ↦ f.injective h') (fun h' ↦ f.injective h')
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
    simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₁ he₂
    exact hne (Sym2.map.injective f.injective (he₁.symm.trans he₂))

/-- Every subgraph copy `f : Copy H G` yields a strong totally odd immersion of $H$ in $G$. -/
theorem Copy.hasStrongTotallyOddImmersion (f : Copy H G) : G.HasStrongTotallyOddImmersion H :=
  ⟨f, f.isStrongTotallyOddImmersion⟩

/-- Every subgraph containment $H \sqsubseteq G$ yields a strong totally odd immersion. -/
theorem IsContained.hasStrongTotallyOddImmersion (h : H ⊑ G) : G.HasStrongTotallyOddImmersion H :=
  let ⟨f⟩ := h; f.hasStrongTotallyOddImmersion

/-- Every subgraph containment $H \sqsubseteq G$ yields a strong immersion of $H$ in $G$. -/
theorem IsContained.hasStrongImmersion (h : H ⊑ G) : G.HasStrongImmersion H :=
  h.hasStrongTotallyOddImmersion.hasStrongImmersion

/-- Every subgraph containment $H \sqsubseteq G$ yields a totally odd immersion of $H$ in $G$. -/
theorem IsContained.hasTotallyOddImmersion (h : H ⊑ G) : G.HasTotallyOddImmersion H :=
  h.hasStrongTotallyOddImmersion.hasTotallyOddImmersion

/-- Every subgraph containment $H \sqsubseteq G$ yields an immersion of $H$ in $G$. -/
theorem IsContained.hasImmersion (h : H ⊑ G) : G.HasImmersion H :=
  h.hasStrongTotallyOddImmersion.hasImmersion

/-- Reflexivity of strong totally odd immersion. -/
@[refl]
theorem HasStrongTotallyOddImmersion.refl (G : SimpleGraph V) :
    G.HasStrongTotallyOddImmersion G :=
  (Iso.refl : G ≃g G).toCopy.hasStrongTotallyOddImmersion

/-- Reflexivity of strong immersion. -/
@[refl]
theorem HasStrongImmersion.refl (G : SimpleGraph V) : G.HasStrongImmersion G :=
  (HasStrongTotallyOddImmersion.refl G).hasStrongImmersion

/-- Reflexivity of totally odd immersion. -/
@[refl]
theorem HasTotallyOddImmersion.refl (G : SimpleGraph V) : G.HasTotallyOddImmersion G :=
  (HasStrongTotallyOddImmersion.refl G).hasTotallyOddImmersion

/-- Reflexivity of immersion. -/
@[refl]
theorem HasImmersion.refl (G : SimpleGraph V) : G.HasImmersion G :=
  (HasStrongTotallyOddImmersion.refl G).hasImmersion

/-- Host-graph isomorphism invariance of `SimpleGraph.HasImmersion`. -/
theorem Iso.hasImmersion_iff (e : G₁ ≃g G₂) : G₁.HasImmersion H ↔ G₂.HasImmersion H :=
  ⟨fun h ↦ h.mapHom e.toHom e.injective, fun h ↦ h.mapHom e.symm.toHom e.symm.injective⟩

/-- Host-graph isomorphism invariance of `SimpleGraph.HasStrongImmersion`. -/
theorem Iso.hasStrongImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasStrongImmersion H ↔ G₂.HasStrongImmersion H :=
  ⟨fun h ↦ h.mapHom e.toHom e.injective, fun h ↦ h.mapHom e.symm.toHom e.symm.injective⟩

/-- Host-graph isomorphism invariance of `SimpleGraph.HasTotallyOddImmersion`. -/
theorem Iso.hasTotallyOddImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasTotallyOddImmersion H ↔ G₂.HasTotallyOddImmersion H :=
  ⟨fun h ↦ h.mapHom e.toHom e.injective, fun h ↦ h.mapHom e.symm.toHom e.symm.injective⟩

/-- Host-graph isomorphism invariance of `SimpleGraph.HasStrongTotallyOddImmersion`. -/
theorem Iso.hasStrongTotallyOddImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasStrongTotallyOddImmersion H ↔ G₂.HasStrongTotallyOddImmersion H :=
  ⟨fun h ↦ h.mapHom e.toHom e.injective, fun h ↦ h.mapHom e.symm.toHom e.symm.injective⟩

/-- Pattern-graph isomorphism invariance of `SimpleGraph.HasImmersion`. -/
theorem Iso.hasImmersion_iff_right (e : H' ≃g H) : G.HasImmersion H' ↔ G.HasImmersion H :=
  ⟨fun h ↦ h.comapHom e.symm.toHom e.symm.injective, fun h ↦ h.comapHom e.toHom e.injective⟩

/-- Pattern-graph isomorphism invariance of `SimpleGraph.HasStrongImmersion`. -/
theorem Iso.hasStrongImmersion_iff_right (e : H' ≃g H) :
    G.HasStrongImmersion H' ↔ G.HasStrongImmersion H :=
  ⟨fun h ↦ h.comapHom e.symm.toHom e.symm.injective, fun h ↦ h.comapHom e.toHom e.injective⟩

/-- Pattern-graph isomorphism invariance of `SimpleGraph.HasTotallyOddImmersion`. -/
theorem Iso.hasTotallyOddImmersion_iff_right (e : H' ≃g H) :
    G.HasTotallyOddImmersion H' ↔ G.HasTotallyOddImmersion H :=
  ⟨fun h ↦ h.comapHom e.symm.toHom e.symm.injective, fun h ↦ h.comapHom e.toHom e.injective⟩

/-- Pattern-graph isomorphism invariance of `SimpleGraph.HasStrongTotallyOddImmersion`. -/
theorem Iso.hasStrongTotallyOddImmersion_iff_right (e : H' ≃g H) :
    G.HasStrongTotallyOddImmersion H' ↔ G.HasStrongTotallyOddImmersion H :=
  ⟨fun h ↦ h.comapHom e.symm.toHom e.symm.injective, fun h ↦ h.comapHom e.toHom e.injective⟩

/-- Every topological minor model of $H$ in $G$ is a strong immersion of $H$ in $G$: internally
vertex-disjoint simple paths between distinct pairs of branch vertices are edge-disjoint. -/
theorem IsTopologicalMinorModel.isStrongImmersion (hf : IsTopologicalMinorModel H G f) :
    IsStrongImmersion H G f := by
  rw [isTopologicalMinorModel_iff] at hf
  rcases hf with ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩
  refine ⟨hinj, P, hsymm, hpath, havoid, fun u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂ ↦ ?_⟩
  rcases e with ⟨x, y⟩
  have hxy : x ≠ y := ((P h₁).adj_of_mem_edges he₁).ne
  obtain ⟨hx₁, hx₂⟩ := hdisj h₁ h₂ hne x
    ((P h₁).fst_mem_support_of_mem_edges he₁) ((P h₂).fst_mem_support_of_mem_edges he₂)
  obtain ⟨hy₁, hy₂⟩ := hdisj h₁ h₂ hne y
    ((P h₁).snd_mem_support_of_mem_edges he₁) ((P h₂).snd_mem_support_of_mem_edges he₂)
  have hs₁ : s(x, y) = s(f u₁, f v₁) := by
    rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl <;>
      first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap
  have hs₂ : s(x, y) = s(f u₂, f v₂) := by
    rcases hx₂ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
      first | exact (hxy rfl).elim | rfl | exact Sym2.eq_swap
  exact hne (Sym2.map.injective hinj (hs₁.symm.trans hs₂))

/-- Every topological minor of $G$ admits a strong immersion in $G$. -/
theorem IsTopologicalMinor.hasStrongImmersion (h : IsTopologicalMinor H G) :
    G.HasStrongImmersion H := by
  rw [isTopologicalMinor_iff] at h
  exact let ⟨f, hf⟩ := h; ⟨f, hf.isStrongImmersion⟩

end MonotonicityAndFunctoriality

section DegreeAndCardinality

variable {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}

/-- Open-neighborhood embedding `H.neighborSet w ↪ G.neighborSet (f w)` induced by an immersion
via the distinct first-step edges incident to `f w`. -/
noncomputable def IsImmersion.neighborSetEmbedding (hf : IsImmersion H G f) (w : W) :
    H.neighborSet w ↪ G.neighborSet (f w) := by
  let P := hf.2.choose
  have hP_disj := hf.2.choose_spec.2.2
  refine ⟨fun u ↦ ⟨(P u.property).snd, Walk.adj_snd fun hnil ↦ hf.injective.ne u.property.ne
      hnil.eq⟩, ?_⟩
  intro u₁ u₂ heq
  apply Subtype.ext; by_contra hne
  have hval : (P u₁.property).snd = (P u₂.property).snd := congrArg Subtype.val heq
  have he₁ := Walk.mk_start_snd_mem_edges (p :=
      P u₁.property) fun h ↦ hf.injective.ne u₁.property.ne h.eq
  have he₂ := hval ▸ Walk.mk_start_snd_mem_edges (p :=
      P u₂.property) fun h ↦ hf.injective.ne u₂.property.ne h.eq
  have hedge_ne : s(w, u₁.val) ≠ s(w, u₂.val) := by
    intro hsym; rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h12⟩ | ⟨hw₂, _⟩
    · exact hne h12
    · exact u₂.property.ne hw₂
  exact hP_disj u₁.property u₂.property hedge_ne s(f w, (P u₁.property).snd) he₁ he₂

/-- Underlying vertex value of `SimpleGraph.IsImmersion.neighborSetEmbedding`. -/
@[simp]
lemma IsImmersion.neighborSetEmbedding_apply_coe (hf : IsImmersion H G f) (w : W)
    (u : H.neighborSet w) :
    ((hf.neighborSetEmbedding w u : G.neighborSet (f w)) : V) = (hf.2.choose u.property).snd := rfl

/-- Extended-cardinality open-neighborhood monotonicity at every branch vertex:
$|N_H(w)| \le |N_G(f(w))|$ in `ℕ∞`. -/
theorem IsImmersion.encard_neighborSet_le (hf : IsImmersion H G f) (w : W) :
    (H.neighborSet w).encard ≤ (G.neighborSet (f w)).encard :=
  (hf.neighborSetEmbedding w).encard_le

/-- Natural-cardinality open-neighborhood monotonicity when the host neighborhood is finite. -/
theorem IsImmersion.ncard_neighborSet_le (hf : IsImmersion H G f) (w : W)
    (hGfin : (G.neighborSet (f w)).Finite) :
    (H.neighborSet w).ncard ≤ (G.neighborSet (f w)).ncard := by
  have hle := hf.encard_neighborSet_le w
  have hHfin : (H.neighborSet w).Finite := hGfin.finite_of_encard_le hle
  rwa [← Nat.cast_le (α := ℕ∞), hHfin.cast_ncard_eq, hGfin.cast_ncard_eq]

/-- Degree monotonicity at a branch vertex of an immersion: $\deg_H(w) \le \deg_G(f(w))$. -/
theorem IsImmersion.degree_le (hf : IsImmersion H G f) (w : W)
    [Fintype (H.neighborSet w)] [Fintype (G.neighborSet (f w))] :
    H.degree w ≤ G.degree (f w) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_embedding (hf.neighborSetEmbedding w)

/-- Vertex-cardinality monotonicity for immersions between finite graphs: $|W| \le |V|$. -/
theorem HasImmersion.card_le [Fintype W] [Fintype V] (h : G.HasImmersion H) :
    Fintype.card W ≤ Fintype.card V :=
  let ⟨f, hf⟩ := h; Fintype.card_le_of_injective f hf.injective

end DegreeAndCardinality

section Witnesses

/-- Positive witness: `pathGraph 3` contains a strong totally odd immersion of `K_2`. -/
theorem hasStrongTotallyOddImmersion_top_fin2_pathGraph3 :
    (pathGraph 3).HasStrongTotallyOddImmersion (⊤ : SimpleGraph (Fin 2)) := by
  let φ : (⊤ : SimpleGraph (Fin 2)) →g pathGraph 3 :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun {a b} hab ↦ by
      rw [pathGraph_adj]; fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  have hφ : Function.Injective φ := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [φ] at h ⊢
  exact (φ.toCopy hφ).hasStrongTotallyOddImmersion

/-- Negative witness: `pathGraph 3` contains no immersion of `K_3` by degree monotonicity at `0`. -/
theorem not_hasImmersion_top_fin3_pathGraph3 :
    ¬ (pathGraph 3).HasImmersion (⊤ : SimpleGraph (Fin 3)) := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨w, hw⟩ := (Finite.surjective_of_injective hf.injective) 0
  have hdeg := hf.degree_le w; rw [hw] at hdeg
  have hK : (⊤ : SimpleGraph (Fin 3)).degree w = 2 := by
    have hset : (⊤ : SimpleGraph (Fin 3)).neighborFinset w = Finset.univ.erase w := by
      ext x; simp [ne_comm]
    simp [← card_neighborFinset_eq_degree, hset]
  have hP : (pathGraph 3).degree 0 = 1 := by
    have hset : (pathGraph 3).neighborFinset 0 = {1} := by
      ext x; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton]
      fin_cases x <;> decide
    simp [← card_neighborFinset_eq_degree, hset]
  omega

/-- Strong-but-not-totally-odd witness: mapping `Fin 2` to endpoints `0, 2` of `pathGraph 3` gives
a strong immersion of `K_2` along `0 - 1 - 2`. -/
theorem isStrongImmersion_top_fin2_pathGraph3_endpoints :
    IsStrongImmersion (⊤ : SimpleGraph (Fin 2)) (pathGraph 3) (fun i ↦ if i = 0 then 0 else 2) := by
  have h01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; decide
  have h12 : (pathGraph 3).Adj 1 2 := by rw [pathGraph_adj]; decide
  let p02 : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 .nil)
  have hp02 : p02.IsPath := Walk.IsPath.mk' (by simp [p02])
  let f : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
  have hf : Function.Injective f := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
  let P : ∀ ⦃u v : Fin 2⦄, (⊤ : SimpleGraph (Fin 2)).Adj u v → (pathGraph 3).Walk (f u) (f v) :=
    fun u v h ↦ match u, v with
      | ⟨0, _⟩, ⟨1, _⟩ => p02
      | ⟨1, _⟩, ⟨0, _⟩ => p02.reverse
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => (h rfl).elim
  refine IsStrongImmersion.of_unsymmetrized hf P ?_ ?_ ?_
  · intro u v h; fin_cases u <;> fin_cases v <;>
      first | exact (h rfl).elim | exact hp02 | exact hp02.reverse
  · intro u v h w _
    fin_cases u <;> fin_cases v <;> fin_cases w <;> first | exact (h rfl).elim | simp
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne; exfalso; apply hne
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
      first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | decide

/-- Parity obstruction at endpoints of `pathGraph 3`: no totally odd immersion of `K_2` places its
branch vertices at `0` and `2`. -/
theorem not_isTotallyOddImmersion_top_fin2_pathGraph3_endpoints :
    ¬ IsTotallyOddImmersion (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)
      (fun i ↦ if i = 0 then 0 else 2) := by
  rintro ⟨_, P, _, _, hodd, _⟩
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have heven : Even (P h01).length :=
    ((pathGraph.bicoloring 3).even_length_iff_congr (P h01)).mpr (by decide)
  exact (Nat.not_odd_iff_even.mpr heven) (hodd h01)

/-- Strong-versus-totally-odd separation (positive): `cycleGraph 4` contains a strong immersion of
`K_3` on branch vertices `0, 1, 2`. -/
theorem hasStrongImmersion_top_fin3_cycleGraph4 :
    (cycleGraph 4).HasStrongImmersion (⊤ : SimpleGraph (Fin 3)) := by
  let f : Fin 3 → Fin 4 := fun i ↦ ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
  have h01 : (cycleGraph 4).Adj 0 1 := by rw [cycleGraph_adj]; decide
  have h12 : (cycleGraph 4).Adj 1 2 := by rw [cycleGraph_adj]; decide
  have h03 : (cycleGraph 4).Adj 0 3 := by rw [cycleGraph_adj]; decide
  have h32 : (cycleGraph 4).Adj 3 2 := by rw [cycleGraph_adj]; decide
  let p02 : (cycleGraph 4).Walk 0 2 := Walk.cons h03 (Walk.cons h32 .nil)
  have hp02 : p02.IsPath := Walk.IsPath.mk' (by simp [p02])
  let P : ∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v → (cycleGraph 4).Walk (f u) (f v) :=
    fun u v h ↦ match u, v with
      | ⟨0, _⟩, ⟨1, _⟩ => h01.toWalk | ⟨0, _⟩, ⟨2, _⟩ => p02
      | ⟨1, _⟩, ⟨0, _⟩ => h01.symm.toWalk | ⟨1, _⟩, ⟨2, _⟩ => h12.toWalk
      | ⟨2, _⟩, ⟨0, _⟩ => p02.reverse | ⟨2, _⟩, ⟨1, _⟩ => h12.symm.toWalk
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => (h rfl).elim
  refine ⟨f, IsStrongImmersion.of_unsymmetrized hf P ?_ ?_ ?_⟩
  · intro u v h; fin_cases u <;> fin_cases v <;>
      first | exact (h rfl).elim | exact Walk.IsPath.of_adj _ | exact hp02 | exact hp02.reverse
  · intro u v h w hw; fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first | exact (h rfl).elim | exact Or.inl rfl | exact Or.inr rfl |
        (dsimp only at *; simp [P, f, p02, Adj.toWalk] at hw)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne e he₁ he₂
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
      first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | exact (hne (by decide)).elim |
        (dsimp only at *; simp [P, f, p02, Adj.toWalk] at he₁ he₂; grind)

/-- Strong-versus-totally-odd separation (negative): bipartite `cycleGraph 4` contains no totally
odd immersion of `K_3`. -/
theorem not_hasTotallyOddImmersion_top_fin3_cycleGraph4 :
    ¬ (cycleGraph 4).HasTotallyOddImmersion (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨f, _, P, _, _, hodd, _⟩
  let c := cycleGraph.bicoloring_of_even 4 ⟨2, rfl⟩
  have hne : ∀ u v : Fin 3, u ≠ v → c (f u) ≠ c (f v) := fun u v huv heq ↦ by
    have hiff := (c.odd_length_iff_not_congr (P huv)).mp (hodd huv)
    rw [heq] at hiff; exact not_iff_self hiff
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h12 := hne 1 2 (by decide)
  cases h0 : c (f 0) <;> cases h1 : c (f 1) <;> cases h2 : c (f 2) <;> simp_all

/-- Weak-versus-strong separation witness: on `pathGraph 3`, the single-edge graph `{0, 2}` on
`Fin 3` admits a weak immersion via `id` that is not a strong immersion. -/
theorem exists_isImmersion_not_isStrongImmersion :
    ∃ (H : SimpleGraph (Fin 3)),
      IsImmersion H (pathGraph 3) id ∧ ¬ IsStrongImmersion H (pathGraph 3) id := by
  let H : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}
  refine ⟨H, ?_, ?_⟩
  · have h01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; decide
    have h12 : (pathGraph 3).Adj 1 2 := by rw [pathGraph_adj]; decide
    let p02 : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 .nil)
    have hp02 : p02.IsPath := Walk.IsPath.mk' (by simp [p02])
    let P : ∀ ⦃u v : Fin 3⦄, H.Adj u v → (pathGraph 3).Walk (id u) (id v) := fun u v h ↦
      match u, v with
      | ⟨0, _⟩, ⟨2, _⟩ => p02 | ⟨2, _⟩, ⟨0, _⟩ => p02.reverse
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ |
        ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
          False.elim (by simp [H, fromEdgeSet_adj] at h)
    refine IsImmersion.of_unsymmetrized Function.injective_id P ?_ ?_
    · intro u v h; fin_cases u <;> fin_cases v <;>
        first | exact hp02 | exact hp02.reverse | (simp [H, fromEdgeSet_adj] at h)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne; exfalso; apply hne
      rw [fromEdgeSet_adj] at h₁ h₂
      exact (Set.mem_singleton_iff.mp h₁.1).trans (Set.mem_singleton_iff.mp h₂.1).symm
  · rintro ⟨_, P, _, _, havoid, _⟩
    have h02 : H.Adj 0 2 := by rw [fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, by decide⟩
    have h1_mem : (1 : Fin 3) ∈ (P h02).support := by
      have hsnd : (pathGraph 3).Adj 0 (P h02).snd :=
        Walk.adj_snd fun hnil ↦ absurd hnil.eq (by decide)
      have hsnd_eq : (P h02).snd = 1 := by
        rw [pathGraph_adj] at hsnd; simp only [Fin.val_zero, zero_add] at hsnd
        exact Fin.ext (hsnd.resolve_right (by omega)).symm
      rw [← hsnd_eq]; exact (P h02).getVert_mem_support 1
    rcases havoid h02 1 h1_mem with h | h <;> exact absurd h (by decide)

end Witnesses

end SimpleGraph
