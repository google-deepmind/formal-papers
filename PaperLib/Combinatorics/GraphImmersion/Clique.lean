module

public import PaperLib.Combinatorics.GraphImmersion.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Clique Immersions, Missing-Edge Assembly, Join Gluing, and Coloring Bounds

Specializes graph immersions to complete pattern graphs $K_k$ and branch sets $B \subseteq V$:

1. **Clique immersions and branch sets**: `HasCliqueImmersion`, `HasStrongCliqueImmersion`,
   `HasTotallyOddCliqueImmersion`, `HasStrongTotallyOddCliqueImmersion` and their `On` branch-set
   variants, with `_def`, `_iff`, hierarchy, `anti_le`, `subset`, base cases, `of_isClique`,
   `of_isNClique`, `of_le_cliqueNum`, `card_le`, `mono`, `mapHom`, `of_induce`, `Iso` congruences,
   and `has*CliqueImmersion_iff_exists_finset` / `_card` / `_ncard`.
2. **Missing-edge walk assembly**: `hasStrongCliqueImmersionOn_of_missing_edges*` and
   `hasStrongTotallyOddCliqueImmersionOn_of_missing_edges*` (unsymmetrized and symmetrized).
3. **Complete-join gluing**: `has*CliqueImmersion_add_of_isCompleteBetween` combining clique
   immersions on disjoint subsets joined completely in $G$.
4. **Chromatic–independence bounds and witnesses**: `card_le_indepNum_mul_toNat_chromaticNumber`,
   `ceilDiv_indepNum_le_toNat_chromaticNumber`,
   `half_card_add_one_le_toNat_chromaticNumber_of_indepNum_le_two`, and nontrivial witnesses.

## References

* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section CliqueImmersionDefs

variable {V : Type*}

/-- A graph $G$ *contains a $K_k$-immersion* if it contains an immersion of $K_k$ on `Fin k`. -/
def HasCliqueImmersion (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.HasImmersion (⊤ : SimpleGraph (Fin k))

lemma hasCliqueImmersion_def (G : SimpleGraph V) (k : ℕ) :
    G.HasCliqueImmersion k = G.HasImmersion (⊤ : SimpleGraph (Fin k)) := rfl

@[grind =] lemma hasCliqueImmersion_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasCliqueImmersion k ↔ G.HasImmersion (⊤ : SimpleGraph (Fin k)) := Iff.rfl

/-- A graph $G$ *contains a strong $K_k$-immersion* if it contains a strong immersion of $K_k$. -/
def HasStrongCliqueImmersion (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.HasStrongImmersion (⊤ : SimpleGraph (Fin k))

lemma hasStrongCliqueImmersion_def (G : SimpleGraph V) (k : ℕ) :
    G.HasStrongCliqueImmersion k = G.HasStrongImmersion (⊤ : SimpleGraph (Fin k)) := rfl

@[grind =] lemma hasStrongCliqueImmersion_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasStrongCliqueImmersion k ↔ G.HasStrongImmersion (⊤ : SimpleGraph (Fin k)) := Iff.rfl

/-- A graph $G$ *contains a totally odd $K_k$-immersion*. -/
def HasTotallyOddCliqueImmersion (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.HasTotallyOddImmersion (⊤ : SimpleGraph (Fin k))

lemma hasTotallyOddCliqueImmersion_def (G : SimpleGraph V) (k : ℕ) :
    G.HasTotallyOddCliqueImmersion k = G.HasTotallyOddImmersion (⊤ : SimpleGraph (Fin k)) := rfl

@[grind =] lemma hasTotallyOddCliqueImmersion_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasTotallyOddCliqueImmersion k ↔ G.HasTotallyOddImmersion (⊤ : SimpleGraph (Fin k)) :=
  Iff.rfl

/-- A graph $G$ *contains a strong totally odd $K_k$-immersion*. -/
def HasStrongTotallyOddCliqueImmersion (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.HasStrongTotallyOddImmersion (⊤ : SimpleGraph (Fin k))

lemma hasStrongTotallyOddCliqueImmersion_def (G : SimpleGraph V) (k : ℕ) :
    G.HasStrongTotallyOddCliqueImmersion k =
      G.HasStrongTotallyOddImmersion (⊤ : SimpleGraph (Fin k)) := rfl

@[grind =] lemma hasStrongTotallyOddCliqueImmersion_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasStrongTotallyOddCliqueImmersion k ↔
      G.HasStrongTotallyOddImmersion (⊤ : SimpleGraph (Fin k)) := Iff.rfl

/-- A subset $B \subseteq V$ supports a *clique immersion* in $G$. -/
def HasCliqueImmersionOn (G : SimpleGraph V) (B : Set V) : Prop :=
  IsImmersion (⊤ : SimpleGraph B) G Subtype.val

lemma hasCliqueImmersionOn_def (G : SimpleGraph V) (B : Set V) :
    G.HasCliqueImmersionOn B = IsImmersion (⊤ : SimpleGraph B) G Subtype.val := rfl

@[grind =] lemma hasCliqueImmersionOn_iff (G : SimpleGraph V) (B : Set V) :
    G.HasCliqueImmersionOn B ↔ IsImmersion (⊤ : SimpleGraph B) G Subtype.val := Iff.rfl

/-- A subset $B \subseteq V$ supports a *strong clique immersion* in $G$. -/
def HasStrongCliqueImmersionOn (G : SimpleGraph V) (B : Set V) : Prop :=
  IsStrongImmersion (⊤ : SimpleGraph B) G Subtype.val

lemma hasStrongCliqueImmersionOn_def (G : SimpleGraph V) (B : Set V) :
    G.HasStrongCliqueImmersionOn B = IsStrongImmersion (⊤ : SimpleGraph B) G Subtype.val := rfl

@[grind =] lemma hasStrongCliqueImmersionOn_iff (G : SimpleGraph V) (B : Set V) :
    G.HasStrongCliqueImmersionOn B ↔ IsStrongImmersion (⊤ : SimpleGraph B) G Subtype.val := Iff.rfl

/-- A subset $B \subseteq V$ supports a *totally odd clique immersion* in $G$. -/
def HasTotallyOddCliqueImmersionOn (G : SimpleGraph V) (B : Set V) : Prop :=
  IsTotallyOddImmersion (⊤ : SimpleGraph B) G Subtype.val

lemma hasTotallyOddCliqueImmersionOn_def (G : SimpleGraph V) (B : Set V) :
    G.HasTotallyOddCliqueImmersionOn B =
      IsTotallyOddImmersion (⊤ : SimpleGraph B) G Subtype.val := rfl

@[grind =] lemma hasTotallyOddCliqueImmersionOn_iff (G : SimpleGraph V) (B : Set V) :
    G.HasTotallyOddCliqueImmersionOn B ↔
      IsTotallyOddImmersion (⊤ : SimpleGraph B) G Subtype.val := Iff.rfl

/-- A subset $B \subseteq V$ supports a *strong totally odd clique immersion* in $G$. -/
def HasStrongTotallyOddCliqueImmersionOn (G : SimpleGraph V) (B : Set V) : Prop :=
  IsStrongTotallyOddImmersion (⊤ : SimpleGraph B) G Subtype.val

lemma hasStrongTotallyOddCliqueImmersionOn_def (G : SimpleGraph V) (B : Set V) :
    G.HasStrongTotallyOddCliqueImmersionOn B =
      IsStrongTotallyOddImmersion (⊤ : SimpleGraph B) G Subtype.val := rfl

@[grind =] lemma hasStrongTotallyOddCliqueImmersionOn_iff (G : SimpleGraph V) (B : Set V) :
    G.HasStrongTotallyOddCliqueImmersionOn B ↔
      IsStrongTotallyOddImmersion (⊤ : SimpleGraph B) G Subtype.val := Iff.rfl

end CliqueImmersionDefs

section CliqueHierarchyAndBasic

variable {V V' : Type*} {G G' G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
  {k k₁ k₂ : ℕ} {B B₁ B₂ S : Set V}

/-- Every strong totally odd $K_k$-immersion is a strong $K_k$-immersion. -/
theorem HasStrongTotallyOddCliqueImmersion.hasStrongCliqueImmersion
    (h : G.HasStrongTotallyOddCliqueImmersion k) : G.HasStrongCliqueImmersion k :=
  HasStrongTotallyOddImmersion.hasStrongImmersion h

/-- Every strong totally odd $K_k$-immersion is a totally odd $K_k$-immersion. -/
theorem HasStrongTotallyOddCliqueImmersion.hasTotallyOddCliqueImmersion
    (h : G.HasStrongTotallyOddCliqueImmersion k) : G.HasTotallyOddCliqueImmersion k :=
  HasStrongTotallyOddImmersion.hasTotallyOddImmersion h

/-- Every strong totally odd $K_k$-immersion is a weak $K_k$-immersion. -/
theorem HasStrongTotallyOddCliqueImmersion.hasCliqueImmersion
    (h : G.HasStrongTotallyOddCliqueImmersion k) : G.HasCliqueImmersion k :=
  HasStrongTotallyOddImmersion.hasImmersion h

/-- Every strong $K_k$-immersion is a weak $K_k$-immersion. -/
theorem HasStrongCliqueImmersion.hasCliqueImmersion
    (h : G.HasStrongCliqueImmersion k) : G.HasCliqueImmersion k :=
  HasStrongImmersion.hasImmersion h

/-- Every totally odd $K_k$-immersion is a weak $K_k$-immersion. -/
theorem HasTotallyOddCliqueImmersion.hasCliqueImmersion
    (h : G.HasTotallyOddCliqueImmersion k) : G.HasCliqueImmersion k :=
  HasTotallyOddImmersion.hasImmersion h

/-- Every strong totally odd clique immersion on `B` is a strong clique immersion on `B`. -/
theorem HasStrongTotallyOddCliqueImmersionOn.hasStrongCliqueImmersionOn
    (h : G.HasStrongTotallyOddCliqueImmersionOn B) : G.HasStrongCliqueImmersionOn B :=
  IsStrongTotallyOddImmersion.isStrongImmersion h

/-- Every strong totally odd clique immersion on `B` is a totally odd clique immersion on `B`. -/
theorem HasStrongTotallyOddCliqueImmersionOn.hasTotallyOddCliqueImmersionOn
    (h : G.HasStrongTotallyOddCliqueImmersionOn B) : G.HasTotallyOddCliqueImmersionOn B :=
  IsStrongTotallyOddImmersion.isTotallyOddImmersion h

/-- Every strong totally odd clique immersion on `B` is a weak clique immersion on `B`. -/
theorem HasStrongTotallyOddCliqueImmersionOn.hasCliqueImmersionOn
    (h : G.HasStrongTotallyOddCliqueImmersionOn B) : G.HasCliqueImmersionOn B :=
  IsStrongTotallyOddImmersion.isImmersion h

/-- Every strong clique immersion on `B` is a weak clique immersion on `B`. -/
theorem HasStrongCliqueImmersionOn.hasCliqueImmersionOn
    (h : G.HasStrongCliqueImmersionOn B) : G.HasCliqueImmersionOn B :=
  IsStrongImmersion.isImmersion h

/-- Every totally odd clique immersion on `B` is a weak clique immersion on `B`. -/
theorem HasTotallyOddCliqueImmersionOn.hasCliqueImmersionOn
    (h : G.HasTotallyOddCliqueImmersionOn B) : G.HasCliqueImmersionOn B :=
  IsTotallyOddImmersion.isImmersion h

private def topHomOfInjective {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    (⊤ : SimpleGraph α) →g (⊤ : SimpleGraph β) := ⟨f, fun hab ↦ hf.ne hab⟩

/-- Antitonicity of `SimpleGraph.HasCliqueImmersion` in the clique order. -/
theorem HasCliqueImmersion.anti_le (hle : k₁ ≤ k₂) (h : G.HasCliqueImmersion k₂) :
    G.HasCliqueImmersion k₁ :=
  HasImmersion.comapHom h
    (topHomOfInjective (Fin.castLEEmb hle) (Fin.castLEEmb hle).injective)
    (Fin.castLEEmb hle).injective

/-- Antitonicity of `SimpleGraph.HasStrongCliqueImmersion` in the clique order. -/
theorem HasStrongCliqueImmersion.anti_le (hle : k₁ ≤ k₂) (h : G.HasStrongCliqueImmersion k₂) :
    G.HasStrongCliqueImmersion k₁ :=
  HasStrongImmersion.comapHom h
    (topHomOfInjective (Fin.castLEEmb hle) (Fin.castLEEmb hle).injective)
    (Fin.castLEEmb hle).injective

/-- Antitonicity of `SimpleGraph.HasTotallyOddCliqueImmersion` in the clique order. -/
theorem HasTotallyOddCliqueImmersion.anti_le (hle : k₁ ≤ k₂)
    (h : G.HasTotallyOddCliqueImmersion k₂) : G.HasTotallyOddCliqueImmersion k₁ :=
  HasTotallyOddImmersion.comapHom h
    (topHomOfInjective (Fin.castLEEmb hle) (Fin.castLEEmb hle).injective)
    (Fin.castLEEmb hle).injective

/-- Antitonicity of `SimpleGraph.HasStrongTotallyOddCliqueImmersion` in the clique order. -/
theorem HasStrongTotallyOddCliqueImmersion.anti_le (hle : k₁ ≤ k₂)
    (h : G.HasStrongTotallyOddCliqueImmersion k₂) : G.HasStrongTotallyOddCliqueImmersion k₁ :=
  HasStrongTotallyOddImmersion.comapHom h
    (topHomOfInjective (Fin.castLEEmb hle) (Fin.castLEEmb hle).injective)
    (Fin.castLEEmb hle).injective

/-- Subset heredity of `SimpleGraph.HasCliqueImmersionOn`. -/
theorem HasCliqueImmersionOn.subset (hsub : B₁ ⊆ B₂) (h : G.HasCliqueImmersionOn B₂) :
    G.HasCliqueImmersionOn B₁ :=
  IsImmersion.comapHom h (topHomOfInjective (Set.inclusion hsub) (Set.inclusion_injective hsub))
    (Set.inclusion_injective hsub)

/-- Subset heredity of `SimpleGraph.HasStrongCliqueImmersionOn`. -/
theorem HasStrongCliqueImmersionOn.subset (hsub : B₁ ⊆ B₂) (h : G.HasStrongCliqueImmersionOn B₂) :
    G.HasStrongCliqueImmersionOn B₁ :=
  IsStrongImmersion.comapHom h
    (topHomOfInjective (Set.inclusion hsub) (Set.inclusion_injective hsub))
    (Set.inclusion_injective hsub)

/-- Subset heredity of `SimpleGraph.HasTotallyOddCliqueImmersionOn`. -/
theorem HasTotallyOddCliqueImmersionOn.subset (hsub : B₁ ⊆ B₂)
    (h : G.HasTotallyOddCliqueImmersionOn B₂) : G.HasTotallyOddCliqueImmersionOn B₁ :=
  IsTotallyOddImmersion.comapHom h
    (topHomOfInjective (Set.inclusion hsub) (Set.inclusion_injective hsub))
    (Set.inclusion_injective hsub)

/-- Subset heredity of `SimpleGraph.HasStrongTotallyOddCliqueImmersionOn`. -/
theorem HasStrongTotallyOddCliqueImmersionOn.subset (hsub : B₁ ⊆ B₂)
    (h : G.HasStrongTotallyOddCliqueImmersionOn B₂) : G.HasStrongTotallyOddCliqueImmersionOn B₁ :=
  IsStrongTotallyOddImmersion.comapHom h
    (topHomOfInjective (Set.inclusion hsub) (Set.inclusion_injective hsub))
    (Set.inclusion_injective hsub)

@[simp] lemma hasStrongTotallyOddCliqueImmersion_zero (G : SimpleGraph V) :
    G.HasStrongTotallyOddCliqueImmersion 0 :=
  ⟨Fin.elim0, fun u ↦ u.elim0, fun u _ _ ↦ u.elim0, fun u _ _ ↦ u.elim0,
    fun u _ _ ↦ u.elim0, fun u _ _ _ ↦ u.elim0, fun u _ _ ↦ u.elim0, fun u _ _ _ _ ↦ u.elim0⟩

@[simp] lemma hasStrongCliqueImmersion_zero (G : SimpleGraph V) : G.HasStrongCliqueImmersion 0 :=
  (hasStrongTotallyOddCliqueImmersion_zero G).hasStrongCliqueImmersion

@[simp] lemma hasTotallyOddCliqueImmersion_zero (G : SimpleGraph V) :
    G.HasTotallyOddCliqueImmersion 0 :=
  (hasStrongTotallyOddCliqueImmersion_zero G).hasTotallyOddCliqueImmersion

@[simp] lemma hasCliqueImmersion_zero (G : SimpleGraph V) : G.HasCliqueImmersion 0 :=
  (hasStrongTotallyOddCliqueImmersion_zero G).hasCliqueImmersion

@[simp] lemma hasStrongTotallyOddCliqueImmersion_one [Nonempty V] (G : SimpleGraph V) :
    G.HasStrongTotallyOddCliqueImmersion 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨fun _ ↦ v₀, Function.injective_of_subsingleton _,
    fun u v h ↦ (h (Subsingleton.elim u v)).elim, fun u v h ↦ (h (Subsingleton.elim u v)).elim,
    fun u v h ↦ (h (Subsingleton.elim u v)).elim, fun u v h _ ↦ (h (Subsingleton.elim u v)).elim,
    fun u v h ↦ (h (Subsingleton.elim u v)).elim, fun u v _ _ h ↦ (h (Subsingleton.elim u v)).elim⟩

@[simp] lemma hasStrongCliqueImmersion_one [Nonempty V] (G : SimpleGraph V) :
    G.HasStrongCliqueImmersion 1 :=
  (hasStrongTotallyOddCliqueImmersion_one G).hasStrongCliqueImmersion

@[simp] lemma hasTotallyOddCliqueImmersion_one [Nonempty V] (G : SimpleGraph V) :
    G.HasTotallyOddCliqueImmersion 1 :=
  (hasStrongTotallyOddCliqueImmersion_one G).hasTotallyOddCliqueImmersion

@[simp] lemma hasCliqueImmersion_one [Nonempty V] (G : SimpleGraph V) : G.HasCliqueImmersion 1 :=
  (hasStrongTotallyOddCliqueImmersion_one G).hasCliqueImmersion

/-- Every clique $B$ in $G$ trivially supports a strong totally odd clique immersion on $B$. -/
theorem HasStrongTotallyOddCliqueImmersionOn.of_isClique (hB : G.IsClique B) :
    G.HasStrongTotallyOddCliqueImmersionOn B :=
  (Copy.mk ⟨Subtype.val, fun {u v} huv ↦ hB u.property v.property (Subtype.coe_ne_coe.mpr huv)⟩
    Subtype.val_injective).isStrongTotallyOddImmersion

/-- Every clique $B$ in $G$ supports a strong clique immersion on $B$. -/
theorem HasStrongCliqueImmersionOn.of_isClique (hB : G.IsClique B) :
    G.HasStrongCliqueImmersionOn B :=
  (HasStrongTotallyOddCliqueImmersionOn.of_isClique hB).hasStrongCliqueImmersionOn

/-- Every clique $B$ in $G$ supports a clique immersion on $B$. -/
theorem HasCliqueImmersionOn.of_isClique (hB : G.IsClique B) : G.HasCliqueImmersionOn B :=
  (HasStrongTotallyOddCliqueImmersionOn.of_isClique hB).hasCliqueImmersionOn

@[simp] lemma hasStrongTotallyOddCliqueImmersionOn_empty (G : SimpleGraph V) :
    G.HasStrongTotallyOddCliqueImmersionOn ∅ :=
  HasStrongTotallyOddCliqueImmersionOn.of_isClique (G := G) isClique_empty

@[simp] lemma hasStrongCliqueImmersionOn_empty (G : SimpleGraph V) :
    G.HasStrongCliqueImmersionOn ∅ :=
  (hasStrongTotallyOddCliqueImmersionOn_empty G).hasStrongCliqueImmersionOn

@[simp] lemma hasTotallyOddCliqueImmersionOn_empty (G : SimpleGraph V) :
    G.HasTotallyOddCliqueImmersionOn ∅ :=
  (hasStrongTotallyOddCliqueImmersionOn_empty G).hasTotallyOddCliqueImmersionOn

@[simp] lemma hasCliqueImmersionOn_empty (G : SimpleGraph V) : G.HasCliqueImmersionOn ∅ :=
  (hasStrongTotallyOddCliqueImmersionOn_empty G).hasCliqueImmersionOn

@[simp] lemma hasStrongTotallyOddCliqueImmersionOn_singleton (G : SimpleGraph V) (v : V) :
    G.HasStrongTotallyOddCliqueImmersionOn {v} :=
  HasStrongTotallyOddCliqueImmersionOn.of_isClique (G := G) (isClique_singleton v)

@[simp] lemma hasStrongCliqueImmersionOn_singleton (G : SimpleGraph V) (v : V) :
    G.HasStrongCliqueImmersionOn {v} :=
  (hasStrongTotallyOddCliqueImmersionOn_singleton G v).hasStrongCliqueImmersionOn

@[simp] lemma hasTotallyOddCliqueImmersionOn_singleton (G : SimpleGraph V) (v : V) :
    G.HasTotallyOddCliqueImmersionOn {v} :=
  (hasStrongTotallyOddCliqueImmersionOn_singleton G v).hasTotallyOddCliqueImmersionOn

@[simp] lemma hasCliqueImmersionOn_singleton (G : SimpleGraph V) (v : V) :
    G.HasCliqueImmersionOn {v} :=
  (hasStrongTotallyOddCliqueImmersionOn_singleton G v).hasCliqueImmersionOn

/-- Every $k$-clique in $G$ yields a strong totally odd $K_k$-immersion in $G$. -/
theorem HasStrongTotallyOddCliqueImmersion.of_isNClique {s : Finset V} (hs : G.IsNClique k s) :
    G.HasStrongTotallyOddCliqueImmersion k := by
  let e : Fin k ≃ (s : Set V) := (Fintype.equivFinOfCardEq (by simpa using hs.card_eq)).symm
  exact ⟨Subtype.val ∘ e, IsStrongTotallyOddImmersion.comapHom
    (HasStrongTotallyOddCliqueImmersionOn.of_isClique hs.isClique)
    (topHomOfInjective e e.injective) e.injective⟩

/-- Every $k$-clique in $G$ yields a strong $K_k$-immersion in $G$. -/
theorem HasStrongCliqueImmersion.of_isNClique {s : Finset V} (hs : G.IsNClique k s) :
    G.HasStrongCliqueImmersion k :=
  (HasStrongTotallyOddCliqueImmersion.of_isNClique hs).hasStrongCliqueImmersion

/-- Every $k$-clique in $G$ yields a $K_k$-immersion in $G$. -/
theorem HasCliqueImmersion.of_isNClique {s : Finset V} (hs : G.IsNClique k s) :
    G.HasCliqueImmersion k :=
  (HasStrongTotallyOddCliqueImmersion.of_isNClique hs).hasCliqueImmersion

/-- If $k \le \omega(G)$, then $G$ contains a strong totally odd $K_k$-immersion. -/
theorem HasStrongTotallyOddCliqueImmersion.of_le_cliqueNum (hk : k ≤ G.cliqueNum) :
    G.HasStrongTotallyOddCliqueImmersion k :=
  let ⟨_, hs⟩ := G.exists_isNClique_cliqueNum
  (HasStrongTotallyOddCliqueImmersion.of_isNClique hs).anti_le hk

/-- If $k \le \omega(G)$, then $G$ contains a strong $K_k$-immersion. -/
theorem HasStrongCliqueImmersion.of_le_cliqueNum (hk : k ≤ G.cliqueNum) :
    G.HasStrongCliqueImmersion k :=
  (HasStrongTotallyOddCliqueImmersion.of_le_cliqueNum hk).hasStrongCliqueImmersion

/-- If $k \le \omega(G)$, then $G$ contains a $K_k$-immersion. -/
theorem HasCliqueImmersion.of_le_cliqueNum (hk : k ≤ G.cliqueNum) : G.HasCliqueImmersion k :=
  (HasStrongTotallyOddCliqueImmersion.of_le_cliqueNum hk).hasCliqueImmersion

/-- If a finite graph $G$ contains a $K_k$-immersion, then $k \le |V|$. -/
theorem HasCliqueImmersion.card_le [Fintype V] (h : G.HasCliqueImmersion k) :
    k ≤ Fintype.card V := by simpa using HasImmersion.card_le h

/-- Subgraph monotonicity of `SimpleGraph.HasCliqueImmersion`. -/
theorem HasCliqueImmersion.mono (hGG' : G ≤ G') (h : G.HasCliqueImmersion k) :
    G'.HasCliqueImmersion k := HasImmersion.mono hGG' h

/-- Subgraph monotonicity of `SimpleGraph.HasStrongCliqueImmersion`. -/
theorem HasStrongCliqueImmersion.mono (hGG' : G ≤ G') (h : G.HasStrongCliqueImmersion k) :
    G'.HasStrongCliqueImmersion k := HasStrongImmersion.mono hGG' h

/-- Subgraph monotonicity of `SimpleGraph.HasTotallyOddCliqueImmersion`. -/
theorem HasTotallyOddCliqueImmersion.mono (hGG' : G ≤ G') (h : G.HasTotallyOddCliqueImmersion k) :
    G'.HasTotallyOddCliqueImmersion k := HasTotallyOddImmersion.mono hGG' h

/-- Subgraph monotonicity of `SimpleGraph.HasStrongTotallyOddCliqueImmersion`. -/
theorem HasStrongTotallyOddCliqueImmersion.mono (hGG' : G ≤ G')
    (h : G.HasStrongTotallyOddCliqueImmersion k) : G'.HasStrongTotallyOddCliqueImmersion k :=
  HasStrongTotallyOddImmersion.mono hGG' h

/-- Pushing `SimpleGraph.HasCliqueImmersion` forward along an injective graph homomorphism. -/
theorem HasCliqueImmersion.mapHom (h : G.HasCliqueImmersion k)
    (φ : G →g G₂) (hφ : Function.Injective φ) : G₂.HasCliqueImmersion k :=
  HasImmersion.mapHom h φ hφ

/-- Pushing `SimpleGraph.HasStrongCliqueImmersion` forward along an injective homomorphism. -/
theorem HasStrongCliqueImmersion.mapHom (h : G.HasStrongCliqueImmersion k)
    (φ : G →g G₂) (hφ : Function.Injective φ) : G₂.HasStrongCliqueImmersion k :=
  HasStrongImmersion.mapHom h φ hφ

/-- Pushing `SimpleGraph.HasTotallyOddCliqueImmersion` forward along an injective homomorphism. -/
theorem HasTotallyOddCliqueImmersion.mapHom (h : G.HasTotallyOddCliqueImmersion k)
    (φ : G →g G₂) (hφ : Function.Injective φ) : G₂.HasTotallyOddCliqueImmersion k :=
  HasTotallyOddImmersion.mapHom h φ hφ

/-- Pushing `SimpleGraph.HasStrongTotallyOddCliqueImmersion` forward along an injective hom. -/
theorem HasStrongTotallyOddCliqueImmersion.mapHom (h : G.HasStrongTotallyOddCliqueImmersion k)
    (φ : G →g G₂) (hφ : Function.Injective φ) : G₂.HasStrongTotallyOddCliqueImmersion k :=
  HasStrongTotallyOddImmersion.mapHom h φ hφ

/-- Graph isomorphism invariance of `SimpleGraph.HasCliqueImmersion`. -/
theorem Iso.hasCliqueImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasCliqueImmersion k ↔ G₂.HasCliqueImmersion k := e.hasImmersion_iff

/-- Graph isomorphism invariance of `SimpleGraph.HasStrongCliqueImmersion`. -/
theorem Iso.hasStrongCliqueImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasStrongCliqueImmersion k ↔ G₂.HasStrongCliqueImmersion k := e.hasStrongImmersion_iff

/-- Graph isomorphism invariance of `SimpleGraph.HasTotallyOddCliqueImmersion`. -/
theorem Iso.hasTotallyOddCliqueImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasTotallyOddCliqueImmersion k ↔ G₂.HasTotallyOddCliqueImmersion k :=
  e.hasTotallyOddImmersion_iff

/-- Graph isomorphism invariance of `SimpleGraph.HasStrongTotallyOddCliqueImmersion`. -/
theorem Iso.hasStrongTotallyOddCliqueImmersion_iff (e : G₁ ≃g G₂) :
    G₁.HasStrongTotallyOddCliqueImmersion k ↔ G₂.HasStrongTotallyOddCliqueImmersion k :=
  e.hasStrongTotallyOddImmersion_iff

/-- Lifting a $K_k$-immersion from an induced subgraph `G.induce S` to $G$. -/
theorem HasCliqueImmersion.of_induce (h : (G.induce S).HasCliqueImmersion k) :
    G.HasCliqueImmersion k :=
  h.mapHom (Embedding.induce (G := G) S).toHom (Embedding.induce (G := G) S).injective

/-- Lifting a strong $K_k$-immersion from an induced subgraph `G.induce S` to $G$. -/
theorem HasStrongCliqueImmersion.of_induce (h : (G.induce S).HasStrongCliqueImmersion k) :
    G.HasStrongCliqueImmersion k :=
  h.mapHom (Embedding.induce (G := G) S).toHom (Embedding.induce (G := G) S).injective

/-- Lifting a totally odd $K_k$-immersion from an induced subgraph `G.induce S` to $G$. -/
theorem HasTotallyOddCliqueImmersion.of_induce (h : (G.induce S).HasTotallyOddCliqueImmersion k) :
    G.HasTotallyOddCliqueImmersion k :=
  h.mapHom (Embedding.induce (G := G) S).toHom (Embedding.induce (G := G) S).injective

/-- Lifting a strong totally odd $K_k$-immersion from an induced subgraph `G.induce S` to $G$. -/
theorem HasStrongTotallyOddCliqueImmersion.of_induce
    (h : (G.induce S).HasStrongTotallyOddCliqueImmersion k) :
    G.HasStrongTotallyOddCliqueImmersion k :=
  h.mapHom (Embedding.induce (G := G) S).toHom (Embedding.induce (G := G) S).injective

private noncomputable def imageInvHom [DecidableEq V] {f : Fin k → V} (hf : Function.Injective f) :
    (⊤ : SimpleGraph ((Finset.univ.image f : Finset V) : Set V)) →g (⊤ : SimpleGraph (Fin k)) :=
  topHomOfInjective (fun x ↦ (Equiv.ofInjective f hf).symm ⟨x.val, by simpa using x.property⟩)
    (fun _ _ hxy ↦ Subtype.ext
      (congrArg (Subtype.val : Set.range f → V) ((Equiv.ofInjective f hf).symm.injective hxy)))

private lemma imageInvHom_injective [DecidableEq V] {f : Fin k → V} (hf : Function.Injective f) :
    Function.Injective (imageInvHom hf) :=
  fun _ _ hxy ↦ Subtype.ext
    (congrArg (Subtype.val : Set.range f → V) ((Equiv.ofInjective f hf).symm.injective hxy))

private lemma comp_imageInvHom [DecidableEq V] {f : Fin k → V} (hf : Function.Injective f) :
    f ∘ imageInvHom hf = Subtype.val := by
  funext x
  exact congrArg (Subtype.val : Set.range f → V)
    ((Equiv.ofInjective f hf).apply_symm_apply ⟨x.val, by simpa using x.property⟩)

/-- Characterization of `SimpleGraph.HasCliqueImmersion` via finite branch sets. -/
theorem hasCliqueImmersion_iff_exists_finset (G : SimpleGraph V) (k : ℕ) :
    G.HasCliqueImmersion k ↔ ∃ B : Finset V, B.card = k ∧ G.HasCliqueImmersionOn (B : Set V) := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨Finset.univ.image f, ?_, ?_⟩, fun ⟨B, hcard, hB⟩ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  · rw [hasCliqueImmersionOn_iff, ← comp_imageInvHom hf.injective]
    exact hf.comapHom (imageInvHom hf.injective) (imageInvHom_injective hf.injective)
  · let e : Fin k ≃ (B : Set V) := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    exact ⟨Subtype.val ∘ e, hB.comapHom (topHomOfInjective e e.injective) e.injective⟩

/-- Characterization of `SimpleGraph.HasStrongCliqueImmersion` via finite branch sets. -/
theorem hasStrongCliqueImmersion_iff_exists_finset (G : SimpleGraph V) (k : ℕ) :
    G.HasStrongCliqueImmersion k ↔
      ∃ B : Finset V, B.card = k ∧ G.HasStrongCliqueImmersionOn (B : Set V) := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨Finset.univ.image f, ?_, ?_⟩, fun ⟨B, hcard, hB⟩ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  · rw [hasStrongCliqueImmersionOn_iff, ← comp_imageInvHom hf.injective]
    exact hf.comapHom (imageInvHom hf.injective) (imageInvHom_injective hf.injective)
  · let e : Fin k ≃ (B : Set V) := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    exact ⟨Subtype.val ∘ e, hB.comapHom (topHomOfInjective e e.injective) e.injective⟩

/-- Characterization of `SimpleGraph.HasTotallyOddCliqueImmersion` via finite branch sets. -/
theorem hasTotallyOddCliqueImmersion_iff_exists_finset (G : SimpleGraph V) (k : ℕ) :
    G.HasTotallyOddCliqueImmersion k ↔
      ∃ B : Finset V, B.card = k ∧ G.HasTotallyOddCliqueImmersionOn (B : Set V) := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨Finset.univ.image f, ?_, ?_⟩, fun ⟨B, hcard, hB⟩ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  · rw [hasTotallyOddCliqueImmersionOn_iff, ← comp_imageInvHom hf.injective]
    exact hf.comapHom (imageInvHom hf.injective) (imageInvHom_injective hf.injective)
  · let e : Fin k ≃ (B : Set V) := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    exact ⟨Subtype.val ∘ e, hB.comapHom (topHomOfInjective e e.injective) e.injective⟩

/-- Characterization of `SimpleGraph.HasStrongTotallyOddCliqueImmersion` via finite branch sets. -/
theorem hasStrongTotallyOddCliqueImmersion_iff_exists_finset (G : SimpleGraph V) (k : ℕ) :
    G.HasStrongTotallyOddCliqueImmersion k ↔
      ∃ B : Finset V, B.card = k ∧ G.HasStrongTotallyOddCliqueImmersionOn (B : Set V) := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨Finset.univ.image f, ?_, ?_⟩, fun ⟨B, hcard, hB⟩ ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  · rw [hasStrongTotallyOddCliqueImmersionOn_iff, ← comp_imageInvHom hf.injective]
    exact hf.comapHom (imageInvHom hf.injective) (imageInvHom_injective hf.injective)
  · let e : Fin k ≃ (B : Set V) := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    exact ⟨Subtype.val ∘ e, hB.comapHom (topHomOfInjective e e.injective) e.injective⟩

/-- Converting a branch-set clique immersion on a `Finset` into `HasCliqueImmersion`. -/
theorem HasCliqueImmersionOn.hasCliqueImmersion_card {B : Finset V}
    (h : G.HasCliqueImmersionOn (B : Set V)) : G.HasCliqueImmersion B.card :=
  (hasCliqueImmersion_iff_exists_finset G B.card).mpr ⟨B, rfl, h⟩

/-- Converting a strong branch-set clique immersion on a `Finset` into
`HasStrongCliqueImmersion`. -/
theorem HasStrongCliqueImmersionOn.hasStrongCliqueImmersion_card {B : Finset V}
    (h : G.HasStrongCliqueImmersionOn (B : Set V)) : G.HasStrongCliqueImmersion B.card :=
  (hasStrongCliqueImmersion_iff_exists_finset G B.card).mpr ⟨B, rfl, h⟩

/-- Converting a totally odd branch-set clique immersion on a `Finset` into
`HasTotallyOddCliqueImmersion`. -/
theorem HasTotallyOddCliqueImmersionOn.hasTotallyOddCliqueImmersion_card {B : Finset V}
    (h : G.HasTotallyOddCliqueImmersionOn (B : Set V)) : G.HasTotallyOddCliqueImmersion B.card :=
  (hasTotallyOddCliqueImmersion_iff_exists_finset G B.card).mpr ⟨B, rfl, h⟩

/-- Converting a strong totally odd branch-set clique immersion on a `Finset` into
`HasStrongTotallyOddCliqueImmersion`. -/
theorem HasStrongTotallyOddCliqueImmersionOn.hasStrongTotallyOddCliqueImmersion_card {B : Finset V}
    (h : G.HasStrongTotallyOddCliqueImmersionOn (B : Set V)) :
    G.HasStrongTotallyOddCliqueImmersion B.card :=
  (hasStrongTotallyOddCliqueImmersion_iff_exists_finset G B.card).mpr ⟨B, rfl, h⟩

/-- Converting a branch-set clique immersion on a finite set into `HasCliqueImmersion`. -/
theorem HasCliqueImmersionOn.hasCliqueImmersion_ncard (hBfin : B.Finite)
    (h : G.HasCliqueImmersionOn B) : G.HasCliqueImmersion B.ncard := by
  rw [← hBfin.coe_toFinset] at h
  simpa [Set.ncard_eq_toFinset_card B hBfin] using h.hasCliqueImmersion_card

/-- Converting a strong branch-set clique immersion on a finite set into
`HasStrongCliqueImmersion`. -/
theorem HasStrongCliqueImmersionOn.hasStrongCliqueImmersion_ncard (hBfin : B.Finite)
    (h : G.HasStrongCliqueImmersionOn B) : G.HasStrongCliqueImmersion B.ncard := by
  rw [← hBfin.coe_toFinset] at h
  simpa [Set.ncard_eq_toFinset_card B hBfin] using h.hasStrongCliqueImmersion_card

/-- Converting a totally odd branch-set clique immersion on a finite set into
`HasTotallyOddCliqueImmersion`. -/
theorem HasTotallyOddCliqueImmersionOn.hasTotallyOddCliqueImmersion_ncard (hBfin : B.Finite)
    (h : G.HasTotallyOddCliqueImmersionOn B) : G.HasTotallyOddCliqueImmersion B.ncard := by
  rw [← hBfin.coe_toFinset] at h
  simpa [Set.ncard_eq_toFinset_card B hBfin] using h.hasTotallyOddCliqueImmersion_card

/-- Converting a strong totally odd branch-set clique immersion on a finite set into
`HasStrongTotallyOddCliqueImmersion`. -/
theorem HasStrongTotallyOddCliqueImmersionOn.hasStrongTotallyOddCliqueImmersion_ncard
    (hBfin : B.Finite) (h : G.HasStrongTotallyOddCliqueImmersionOn B) :
    G.HasStrongTotallyOddCliqueImmersion B.ncard := by
  rw [← hBfin.coe_toFinset] at h
  simpa [Set.ncard_eq_toFinset_card B hBfin] using h.hasStrongTotallyOddCliqueImmersion_card

end CliqueHierarchyAndBasic

section MissingEdgeAssembly

variable {V : Type*} {G : SimpleGraph V} {B : Set V}

private noncomputable def missingEdgeWalk
    (Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v)
    ⦃u v : B⦄ (h : (⊤ : SimpleGraph B).Adj u v) : G.Walk u.val v.val := by
  classical
  exact if hadj : G.Adj u.val v.val then hadj.toWalk
    else Q u.property v.property (Subtype.coe_ne_coe.mpr h) hadj

private lemma not_mem_edges_of_adj_of_missing_avoid {u₁ v₁ u₂ v₂ : V}
    (hu₁ : u₁ ∈ B) (hv₁ : v₁ ∈ B) (hadj₁ : G.Adj u₁ v₁) (hna₂ : ¬ G.Adj u₂ v₂)
    {q : G.Walk u₂ v₂} (havoid : ∀ w ∈ B, w ∈ q.support → w = u₂ ∨ w = v₂)
    (he : s(u₁, v₁) ∈ q.edges) : False := by
  rcases havoid u₁ hu₁ (q.fst_mem_support_of_mem_edges he) with rfl | rfl <;>
    rcases havoid v₁ hv₁ (q.snd_mem_support_of_mem_edges he) with rfl | rfl
  · exact hadj₁.ne rfl
  · exact hna₂ hadj₁
  · exact hna₂ hadj₁.symm
  · exact hadj₁.ne rfl

private lemma missingEdgeWalk_symm
    {Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v}
    (hsymm : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      Q hv hu hne.symm (fun h ↦ hna h.symm) = (Q hu hv hne hna).reverse)
    ⦃u v : B⦄ (h : (⊤ : SimpleGraph B).Adj u v) :
    missingEdgeWalk Q h.symm = (missingEdgeWalk Q h).reverse := by
  classical
  unfold missingEdgeWalk
  split_ifs with h1 h2 h2
  · simp
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · exact hsymm u.property v.property (Subtype.coe_ne_coe.mpr h) h2

private lemma missingEdgeWalk_isPath
    {Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v}
    (hpath : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      (Q hu hv hne hna).IsPath)
    ⦃u v : B⦄ (h : (⊤ : SimpleGraph B).Adj u v) : (missingEdgeWalk Q h).IsPath := by
  classical
  unfold missingEdgeWalk
  split_ifs with hadj
  · exact Walk.IsPath.of_adj hadj
  · exact hpath u.property v.property (Subtype.coe_ne_coe.mpr h) hadj

private lemma missingEdgeWalk_avoid
    {Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v}
    (havoid : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v)
      (w : V), w ∈ B → w ∈ (Q hu hv hne hna).support → w = u ∨ w = v)
    ⦃u v : B⦄ (h : (⊤ : SimpleGraph B).Adj u v) (w : B)
    (hw : w.val ∈ (missingEdgeWalk Q h).support) : w = u ∨ w = v := by
  classical
  unfold missingEdgeWalk at hw
  split_ifs at hw with hadj
  · simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw.imp Subtype.ext Subtype.ext
  · exact (havoid u.property v.property (Subtype.coe_ne_coe.mpr h) hadj w.val w.property hw).imp
      Subtype.ext Subtype.ext

private lemma missingEdgeWalk_odd
    {Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v}
    (hodd : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      Odd (Q hu hv hne hna).length)
    ⦃u v : B⦄ (h : (⊤ : SimpleGraph B).Adj u v) : Odd (missingEdgeWalk Q h).length := by
  classical
  unfold missingEdgeWalk
  split_ifs with hadj
  · simp [Adj.toWalk]
  · exact hodd u.property v.property (Subtype.coe_ne_coe.mpr h) hadj

private lemma missingEdgeWalk_disj
    {Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v}
    (havoid : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v)
      (w : V), w ∈ B → w ∈ (Q hu hv hne hna).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (hu₁ : u₁ ∈ B) (hv₁ : v₁ ∈ B) (hne₁ : u₁ ≠ v₁)
      (hna₁ : ¬ G.Adj u₁ v₁) (hu₂ : u₂ ∈ B) (hv₂ : v₂ ∈ B) (hne₂ : u₂ ≠ v₂)
      (hna₂ : ¬ G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ e, e ∈ (Q hu₁ hv₁ hne₁ hna₁).edges → e ∉ (Q hu₂ hv₂ hne₂ hna₂).edges)
    ⦃u₁ v₁ u₂ v₂ : B⦄ (h₁ : (⊤ : SimpleGraph B).Adj u₁ v₁) (h₂ : (⊤ : SimpleGraph B).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (e : Sym2 V)
    (he₁ : e ∈ (missingEdgeWalk Q h₁).edges) (he₂ : e ∈ (missingEdgeWalk Q h₂).edges) : False := by
  classical
  have hne' : s(u₁.val, v₁.val) ≠ s(u₂.val, v₂.val) := fun h ↦
    hne (Sym2.map.injective Subtype.val_injective h)
  unfold missingEdgeWalk at he₁ he₂
  split_ifs at he₁ he₂ with hadj₁ hadj₂ hadj₂
  · simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₁ he₂
    exact hne' (he₁.symm.trans he₂)
  · simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₁
    exact not_mem_edges_of_adj_of_missing_avoid u₁.property v₁.property hadj₁ hadj₂
      (havoid u₂.property v₂.property (Subtype.coe_ne_coe.mpr h₂) hadj₂) (he₁ ▸ he₂)
  · simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he₂
    exact not_mem_edges_of_adj_of_missing_avoid u₂.property v₂.property hadj₂ hadj₁
      (havoid u₁.property v₁.property (Subtype.coe_ne_coe.mpr h₁) hadj₁) (he₂ ▸ he₁)
  · exact hdisj u₁.property v₁.property (Subtype.coe_ne_coe.mpr h₁) hadj₁
      u₂.property v₂.property (Subtype.coe_ne_coe.mpr h₂) hadj₂ hne' e he₁ he₂

/-- Missing-edge assembly for strong clique immersions (unsymmetrized). -/
theorem hasStrongCliqueImmersionOn_of_missing_edges_unsymmetrized
    (Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v)
    (hpath : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      (Q hu hv hne hna).IsPath)
    (havoid : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v)
      (w : V), w ∈ B → w ∈ (Q hu hv hne hna).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (hu₁ : u₁ ∈ B) (hv₁ : v₁ ∈ B) (hne₁ : u₁ ≠ v₁)
      (hna₁ : ¬ G.Adj u₁ v₁) (hu₂ : u₂ ∈ B) (hv₂ : v₂ ∈ B) (hne₂ : u₂ ≠ v₂)
      (hna₂ : ¬ G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ e, e ∈ (Q hu₁ hv₁ hne₁ hna₁).edges → e ∉ (Q hu₂ hv₂ hne₂ hna₂).edges) :
    G.HasStrongCliqueImmersionOn B :=
  IsStrongImmersion.of_unsymmetrized Subtype.val_injective (missingEdgeWalk Q)
    (missingEdgeWalk_isPath hpath) (missingEdgeWalk_avoid havoid)
    (missingEdgeWalk_disj havoid hdisj)

/-- Missing-edge assembly for strong clique immersions from a symmetrized missing-edge family. -/
theorem hasStrongCliqueImmersionOn_of_missing_edges
    (Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v)
    (hsymm : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      Q hv hu hne.symm (fun h ↦ hna h.symm) = (Q hu hv hne hna).reverse)
    (hpath : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      (Q hu hv hne hna).IsPath)
    (havoid : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v)
      (w : V), w ∈ B → w ∈ (Q hu hv hne hna).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (hu₁ : u₁ ∈ B) (hv₁ : v₁ ∈ B) (hne₁ : u₁ ≠ v₁)
      (hna₁ : ¬ G.Adj u₁ v₁) (hu₂ : u₂ ∈ B) (hv₂ : v₂ ∈ B) (hne₂ : u₂ ≠ v₂)
      (hna₂ : ¬ G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ e, e ∈ (Q hu₁ hv₁ hne₁ hna₁).edges → e ∉ (Q hu₂ hv₂ hne₂ hna₂).edges) :
    G.HasStrongCliqueImmersionOn B :=
  ⟨Subtype.val_injective, missingEdgeWalk Q, missingEdgeWalk_symm hsymm,
    missingEdgeWalk_isPath hpath, missingEdgeWalk_avoid havoid, missingEdgeWalk_disj havoid hdisj⟩

/-- Missing-edge assembly for strong totally odd clique immersions (unsymmetrized). -/
theorem hasStrongTotallyOddCliqueImmersionOn_of_missing_edges_unsymmetrized
    (Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v)
    (hpath : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      (Q hu hv hne hna).IsPath)
    (havoid : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v)
      (w : V), w ∈ B → w ∈ (Q hu hv hne hna).support → w = u ∨ w = v)
    (hodd : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      Odd (Q hu hv hne hna).length)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (hu₁ : u₁ ∈ B) (hv₁ : v₁ ∈ B) (hne₁ : u₁ ≠ v₁)
      (hna₁ : ¬ G.Adj u₁ v₁) (hu₂ : u₂ ∈ B) (hv₂ : v₂ ∈ B) (hne₂ : u₂ ≠ v₂)
      (hna₂ : ¬ G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ e, e ∈ (Q hu₁ hv₁ hne₁ hna₁).edges → e ∉ (Q hu₂ hv₂ hne₂ hna₂).edges) :
    G.HasStrongTotallyOddCliqueImmersionOn B :=
  IsStrongTotallyOddImmersion.of_unsymmetrized Subtype.val_injective (missingEdgeWalk Q)
    (missingEdgeWalk_isPath hpath) (missingEdgeWalk_avoid havoid) (missingEdgeWalk_odd hodd)
    (missingEdgeWalk_disj havoid hdisj)

/-- Missing-edge assembly for strong totally odd clique immersions from a symmetrized family. -/
theorem hasStrongTotallyOddCliqueImmersionOn_of_missing_edges
    (Q : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → G.Walk u v)
    (hsymm : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      Q hv hu hne.symm (fun h ↦ hna h.symm) = (Q hu hv hne hna).reverse)
    (hpath : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      (Q hu hv hne hna).IsPath)
    (havoid : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v)
      (w : V), w ∈ B → w ∈ (Q hu hv hne hna).support → w = u ∨ w = v)
    (hodd : ∀ ⦃u v : V⦄ (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (hna : ¬ G.Adj u v),
      Odd (Q hu hv hne hna).length)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (hu₁ : u₁ ∈ B) (hv₁ : v₁ ∈ B) (hne₁ : u₁ ≠ v₁)
      (hna₁ : ¬ G.Adj u₁ v₁) (hu₂ : u₂ ∈ B) (hv₂ : v₂ ∈ B) (hne₂ : u₂ ≠ v₂)
      (hna₂ : ¬ G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ e, e ∈ (Q hu₁ hv₁ hne₁ hna₁).edges → e ∉ (Q hu₂ hv₂ hne₂ hna₂).edges) :
    G.HasStrongTotallyOddCliqueImmersionOn B :=
  ⟨Subtype.val_injective, missingEdgeWalk Q, missingEdgeWalk_symm hsymm,
    missingEdgeWalk_isPath hpath, missingEdgeWalk_avoid havoid, missingEdgeWalk_odd hodd,
    missingEdgeWalk_disj havoid hdisj⟩

end MissingEdgeAssembly

section CompleteJoinGluing

variable {V : Type*} {G : SimpleGraph V} {A B : Set V} {a b : ℕ}

private abbrev joinBranchMap (fA : Fin a → A) (fB : Fin b → B) : Fin a ⊕ Fin b → V
  | Sum.inl i => (fA i).val
  | Sum.inr j => (fB j).val

private lemma joinBranchMap_injective {fA : Fin a → A} {fB : Fin b → B}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) (hdisj : Disjoint A B) :
    Function.Injective (joinBranchMap fA fB) := by
  intro x y hxy
  cases x with
  | inl i => cases y with
    | inl i' => exact congrArg Sum.inl (hfA (Subtype.ext hxy))
    | inr j' =>
      change (fA i).val = (fB j').val at hxy
      exact False.elim (Set.disjoint_left.mp hdisj (fA i).property (hxy ▸ (fB j').property))
  | inr j => cases y with
    | inl i' =>
      change (fB j).val = (fA i').val at hxy
      exact False.elim (Set.disjoint_left.mp hdisj (hxy ▸ (fA i').property) (fB j).property)
    | inr j' => exact congrArg Sum.inr (hfB (Subtype.ext hxy))

private abbrev induceValHom (G : SimpleGraph V) (S : Set V) : G.induce S →g G :=
  ⟨Subtype.val, fun h ↦ h⟩

private def joinWalk (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a → A} {fB : Fin b → B}
    (PA : ∀ ⦃i₁ i₂ : Fin a⦄, (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂ →
      (G.induce A).Walk (fA i₁) (fA i₂))
    (PB : ∀ ⦃j₁ j₂ : Fin b⦄, (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂ →
      (G.induce B).Walk (fB j₁) (fB j₂))
    ⦃u v : Fin a ⊕ Fin b⦄ (h : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).Adj u v) :
    G.Walk (joinBranchMap fA fB u) (joinBranchMap fA fB v) :=
  match u, v with
  | Sum.inl _, Sum.inl _ => (PA (fun hi ↦ h (congrArg Sum.inl hi))).map (induceValHom G A)
  | Sum.inr _, Sum.inr _ => (PB (fun hj ↦ h (congrArg Sum.inr hj))).map (induceValHom G B)
  | Sum.inl i, Sum.inr j => (hcomp (fA i).val (fA i).property (fB j).val (fB j).property).toWalk
  | Sum.inr j, Sum.inl i => (hcomp (fA i).val (fA i).property (fB j).val
      (fB j).property).symm.toWalk

private lemma joinWalk_mem_edges_subset {S : Set V} {x y : S}
    {p : (G.induce S).Walk x y} {e : Sym2 V}
    (he : e ∈ (p.map (induceValHom G S)).edges) {z : V} (hz : z ∈ e) : z ∈ S := by
  rw [Walk.edges_map, List.mem_map] at he
  rcases he with ⟨e', _, rfl⟩
  rcases e' with ⟨u, v⟩
  rw [Sym2.map_mk, Sym2.mem_iff] at hz
  rcases hz with rfl | rfl <;> exact Subtype.prop _

private lemma joinWalk_isPath (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a → A} {fB : Fin b → B}
    {PA : ∀ ⦃i₁ i₂ : Fin a⦄, (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂ →
      (G.induce A).Walk (fA i₁) (fA i₂)}
    {PB : ∀ ⦃j₁ j₂ : Fin b⦄, (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂ →
      (G.induce B).Walk (fB j₁) (fB j₂)}
    (hPA : ∀ ⦃i₁ i₂⦄ (h : (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂), (PA h).IsPath)
    (hPB : ∀ ⦃j₁ j₂⦄ (h : (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂), (PB h).IsPath)
    ⦃u v : Fin a ⊕ Fin b⦄ (h : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).Adj u v) :
    (joinWalk hcomp PA PB h).IsPath := by
  cases u <;> cases v
  · exact (hPA _).map Subtype.val_injective
  · exact Walk.IsPath.of_adj _
  · exact Walk.IsPath.of_adj _
  · exact (hPB _).map Subtype.val_injective

private lemma joinWalk_avoid (hdisj : Disjoint A B) (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a → A} {fB : Fin b → B}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    {PA : ∀ ⦃i₁ i₂ : Fin a⦄, (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂ →
      (G.induce A).Walk (fA i₁) (fA i₂)}
    {PB : ∀ ⦃j₁ j₂ : Fin b⦄, (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂ →
      (G.induce B).Walk (fB j₁) (fB j₂)}
    (hAvA : ∀ ⦃i₁ i₂⦄ (h : (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂) (k : Fin a),
      fA k ∈ (PA h).support → k = i₁ ∨ k = i₂)
    (hAvB : ∀ ⦃j₁ j₂⦄ (h : (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂) (k : Fin b),
      fB k ∈ (PB h).support → k = j₁ ∨ k = j₂)
    ⦃u v : Fin a ⊕ Fin b⦄ (h : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).Adj u v)
    (w : Fin a ⊕ Fin b) (hw : joinBranchMap fA fB w ∈ (joinWalk hcomp PA PB h).support) :
    w = u ∨ w = v := by
  have hinj := joinBranchMap_injective hfA hfB hdisj
  cases u <;> cases v <;> dsimp only [joinWalk] at hw
  · rw [Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, hxw⟩
    cases w with
    | inl k =>
      have : fA k = x := Subtype.ext hxw.symm
      exact (hAvA _ k (this ▸ hx)).imp (congrArg Sum.inl) (congrArg Sum.inl)
    | inr k =>
      change x.val = (fB k).val at hxw
      exact False.elim (Set.disjoint_left.mp hdisj x.property (hxw ▸ (fB k).property))
  · simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw.imp (fun h' ↦ hinj h') (fun h' ↦ hinj h')
  · simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw.imp (fun h' ↦ hinj h') (fun h' ↦ hinj h')
  · rw [Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, hxw⟩
    cases w with
    | inl k =>
      change x.val = (fA k).val at hxw
      exact False.elim (Set.disjoint_left.mp hdisj (hxw ▸ (fA k).property) x.property)
    | inr k =>
      exact (hAvB _ k ((Subtype.ext hxw.symm : fB k = x) ▸ hx)).imp
        (congrArg Sum.inr) (congrArg Sum.inr)

private lemma joinWalk_odd (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a → A} {fB : Fin b → B}
    {PA : ∀ ⦃i₁ i₂ : Fin a⦄, (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂ →
      (G.induce A).Walk (fA i₁) (fA i₂)}
    {PB : ∀ ⦃j₁ j₂ : Fin b⦄, (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂ →
      (G.induce B).Walk (fB j₁) (fB j₂)}
    (hOddA : ∀ ⦃i₁ i₂⦄ (h : (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂), Odd (PA h).length)
    (hOddB : ∀ ⦃j₁ j₂⦄ (h : (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂), Odd (PB h).length)
    ⦃u v : Fin a ⊕ Fin b⦄ (h : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).Adj u v) :
    Odd (joinWalk hcomp PA PB h).length := by
  cases u <;> cases v <;> dsimp only [joinWalk]
  · rw [Walk.length_map]; exact hOddA _
  · simp [Adj.toWalk]
  · simp [Adj.toWalk]
  · rw [Walk.length_map]; exact hOddB _

private lemma joinWalk_disj (hdisj : Disjoint A B) (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a → A} {fB : Fin b → B}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    {PA : ∀ ⦃i₁ i₂ : Fin a⦄, (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂ →
      (G.induce A).Walk (fA i₁) (fA i₂)}
    {PB : ∀ ⦃j₁ j₂ : Fin b⦄, (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂ →
      (G.induce B).Walk (fB j₁) (fB j₂)}
    (hDA : ∀ ⦃i₁ i₂ i₃ i₄⦄ (h₁ : (⊤ : SimpleGraph (Fin a)).Adj i₁ i₂)
      (h₂ : (⊤ : SimpleGraph (Fin a)).Adj i₃ i₄),
      s(i₁, i₂) ≠ s(i₃, i₄) → ∀ e, e ∈ (PA h₁).edges → e ∉ (PA h₂).edges)
    (hDB : ∀ ⦃j₁ j₂ j₃ j₄⦄ (h₁ : (⊤ : SimpleGraph (Fin b)).Adj j₁ j₂)
      (h₂ : (⊤ : SimpleGraph (Fin b)).Adj j₃ j₄),
      s(j₁, j₂) ≠ s(j₃, j₄) → ∀ e, e ∈ (PB h₁).edges → e ∉ (PB h₂).edges)
    ⦃u₁ v₁ u₂ v₂ : Fin a ⊕ Fin b⦄
    (h₁ : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).Adj u₁ v₁)
    (h₂ : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (e : Sym2 V)
    (he₁ : e ∈ (joinWalk hcomp PA PB h₁).edges) (he₂ : e ∈ (joinWalk hcomp PA PB h₂).edges) :
    False := by
  have hinj := joinBranchMap_injective hfA hfB hdisj
  have hd := Set.disjoint_left.mp hdisj
  have hmem_e : ∀ {x y : V} (hadj : G.Adj x y), e ∈ hadj.toWalk.edges → e = s(x, y) := by
    intro x y hadj h; simpa [Adj.toWalk] using h
  cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;> dsimp only [joinWalk] at he₁ he₂
  · rw [Walk.edges_map, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
    exact hDA _ _ (fun h ↦ hne (by simpa using congrArg (Sym2.map (@Sum.inl (Fin a) (Fin b))) h))
      e₁ he₁ (Sym2.map.injective Subtype.val_injective heq ▸ he₂)
  · exact hd (joinWalk_mem_edges_subset (hmem_e _ he₂ ▸ he₁) (Sym2.mem_mk_right _ _))
      (fB _).property
  · exact hd (joinWalk_mem_edges_subset (hmem_e _ he₂ ▸ he₁) (Sym2.mem_mk_left _ _)) (fB _).property
  · rcases e with ⟨x, y⟩
    exact hd (joinWalk_mem_edges_subset he₁ (Sym2.mem_mk_left x y))
      (joinWalk_mem_edges_subset he₂ (Sym2.mem_mk_left x y))
  · exact hd (joinWalk_mem_edges_subset (hmem_e _ he₁ ▸ he₂) (Sym2.mem_mk_right _ _))
      (fB _).property
  · exact hne (Sym2.map.injective hinj ((hmem_e _ he₁).symm.trans (hmem_e _ he₂)))
  · exact hne (Sym2.map.injective hinj ((hmem_e _ he₁).symm.trans (hmem_e _ he₂)))
  · exact hd (fA _).property (joinWalk_mem_edges_subset (hmem_e _ he₁ ▸ he₂) (Sym2.mem_mk_left _ _))
  · exact hd (joinWalk_mem_edges_subset (hmem_e _ he₁ ▸ he₂) (Sym2.mem_mk_left _ _)) (fB _).property
  · exact hne (Sym2.map.injective hinj ((hmem_e _ he₁).symm.trans (hmem_e _ he₂)))
  · exact hne (Sym2.map.injective hinj ((hmem_e _ he₁).symm.trans (hmem_e _ he₂)))
  · exact hd (fA _).property (joinWalk_mem_edges_subset (hmem_e _ he₁ ▸ he₂)
      (Sym2.mem_mk_right _ _))
  · rcases e with ⟨x, y⟩
    exact hd (joinWalk_mem_edges_subset he₂ (Sym2.mem_mk_left x y))
      (joinWalk_mem_edges_subset he₁ (Sym2.mem_mk_left x y))
  · exact hd (fA _).property (joinWalk_mem_edges_subset (hmem_e _ he₂ ▸ he₁) (Sym2.mem_mk_left _ _))
  · exact hd (fA _).property (joinWalk_mem_edges_subset (hmem_e _ he₂ ▸ he₁)
      (Sym2.mem_mk_right _ _))
  · rw [Walk.edges_map, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
    exact hDB _ _ (fun h ↦ hne (by simpa using congrArg (Sym2.map (@Sum.inr (Fin a) (Fin b))) h))
      e₁ he₁ (Sym2.map.injective Subtype.val_injective heq ▸ he₂)

/-- Complete-join gluing for weak clique immersions. -/
theorem hasCliqueImmersion_add_of_isCompleteBetween (hdisj : Disjoint A B)
    (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hA : (G.induce A).HasCliqueImmersion a) (hB : (G.induce B).HasCliqueImmersion b) :
    G.HasCliqueImmersion (a + b) := by
  rcases hA with ⟨fA, hfA, PA, _, hPA_path, hPA_disj⟩
  rcases hB with ⟨fB, hfB, PB, _, hPB_path, hPB_disj⟩
  have hsum : G.HasImmersion (⊤ : SimpleGraph (Fin a ⊕ Fin b)) :=
    ⟨joinBranchMap fA fB, IsImmersion.of_unsymmetrized (joinBranchMap_injective hfA hfB hdisj)
      (joinWalk hcomp PA PB) (joinWalk_isPath hcomp hPA_path hPB_path)
      (joinWalk_disj hdisj hcomp hfA hfB hPA_disj hPB_disj)⟩
  exact hsum.comapHom (topHomOfInjective finSumFinEquiv.symm finSumFinEquiv.symm.injective)
    finSumFinEquiv.symm.injective

/-- Complete-join gluing for strong clique immersions. -/
theorem hasStrongCliqueImmersion_add_of_isCompleteBetween (hdisj : Disjoint A B)
    (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hA : (G.induce A).HasStrongCliqueImmersion a)
    (hB : (G.induce B).HasStrongCliqueImmersion b) :
    G.HasStrongCliqueImmersion (a + b) := by
  rcases hA with ⟨fA, hfA, PA, _, hPA_path, hPA_avoid, hPA_disj⟩
  rcases hB with ⟨fB, hfB, PB, _, hPB_path, hPB_avoid, hPB_disj⟩
  have hsum : G.HasStrongImmersion (⊤ : SimpleGraph (Fin a ⊕ Fin b)) :=
    ⟨joinBranchMap fA fB, IsStrongImmersion.of_unsymmetrized
      (joinBranchMap_injective hfA hfB hdisj)
      (joinWalk hcomp PA PB) (joinWalk_isPath hcomp hPA_path hPB_path)
      (joinWalk_avoid hdisj hcomp hfA hfB hPA_avoid hPB_avoid)
      (joinWalk_disj hdisj hcomp hfA hfB hPA_disj hPB_disj)⟩
  exact hsum.comapHom (topHomOfInjective finSumFinEquiv.symm finSumFinEquiv.symm.injective)
    finSumFinEquiv.symm.injective

/-- Complete-join gluing for totally odd clique immersions. -/
theorem hasTotallyOddCliqueImmersion_add_of_isCompleteBetween (hdisj : Disjoint A B)
    (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hA : (G.induce A).HasTotallyOddCliqueImmersion a)
    (hB : (G.induce B).HasTotallyOddCliqueImmersion b) :
    G.HasTotallyOddCliqueImmersion (a + b) := by
  rcases hA with ⟨fA, hfA, PA, _, hPA_path, hPA_odd, hPA_disj⟩
  rcases hB with ⟨fB, hfB, PB, _, hPB_path, hPB_odd, hPB_disj⟩
  have hsum : G.HasTotallyOddImmersion (⊤ : SimpleGraph (Fin a ⊕ Fin b)) :=
    ⟨joinBranchMap fA fB, IsTotallyOddImmersion.of_unsymmetrized
      (joinBranchMap_injective hfA hfB hdisj)
      (joinWalk hcomp PA PB) (joinWalk_isPath hcomp hPA_path hPB_path)
      (joinWalk_odd hcomp hPA_odd hPB_odd)
      (joinWalk_disj hdisj hcomp hfA hfB hPA_disj hPB_disj)⟩
  exact hsum.comapHom (topHomOfInjective finSumFinEquiv.symm finSumFinEquiv.symm.injective)
    finSumFinEquiv.symm.injective

/-- Complete-join gluing for strong totally odd clique immersions. -/
theorem hasStrongTotallyOddCliqueImmersion_add_of_isCompleteBetween (hdisj : Disjoint A B)
    (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hA : (G.induce A).HasStrongTotallyOddCliqueImmersion a)
    (hB : (G.induce B).HasStrongTotallyOddCliqueImmersion b) :
    G.HasStrongTotallyOddCliqueImmersion (a + b) := by
  rcases hA with ⟨fA, hfA, PA, _, hPA_path, hPA_avoid, hPA_odd, hPA_disj⟩
  rcases hB with ⟨fB, hfB, PB, _, hPB_path, hPB_avoid, hPB_odd, hPB_disj⟩
  have hsum : G.HasStrongTotallyOddImmersion (⊤ : SimpleGraph (Fin a ⊕ Fin b)) :=
    ⟨joinBranchMap fA fB, IsStrongTotallyOddImmersion.of_unsymmetrized
      (joinBranchMap_injective hfA hfB hdisj)
      (joinWalk hcomp PA PB) (joinWalk_isPath hcomp hPA_path hPB_path)
      (joinWalk_avoid hdisj hcomp hfA hfB hPA_avoid hPB_avoid)
      (joinWalk_odd hcomp hPA_odd hPB_odd)
      (joinWalk_disj hdisj hcomp hfA hfB hPA_disj hPB_disj)⟩
  exact hsum.comapHom (topHomOfInjective finSumFinEquiv.symm finSumFinEquiv.symm.injective)
    finSumFinEquiv.symm.injective

end CompleteJoinGluing

section ChromaticIndependenceBounds

variable {V : Type*}

/-- Every finite simple graph satisfies $|V| \le \alpha(G)\,\chi(G)$, obtained by partitioning
the vertex set into the color classes of an optimal coloring. -/
theorem card_le_indepNum_mul_toNat_chromaticNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.indepNum * G.chromaticNumber.toNat := by
  classical
  have hfin : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  obtain ⟨c⟩ : G.Colorable G.chromaticNumber.toNat := G.colorable_of_chromaticNumber_ne_top hfin
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  calc ∑ i : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v ↦ c v = i)).card
      ≤ ∑ _i : Fin G.chromaticNumber.toNat, G.indepNum := Finset.sum_le_sum fun i _ ↦
        (show G.IsIndepSet (Finset.univ.filter (fun v ↦ c v = i) : Set V) from
          fun u hu v hv _ hadj ↦ by
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            exact c.valid hadj (hu.trans hv.symm)).card_le_indepNum
    _ = G.chromaticNumber.toNat * G.indepNum := by simp
    _ = G.indepNum * G.chromaticNumber.toNat := Nat.mul_comm _ _

/-- Every nonempty finite simple graph satisfies $\lceil |V| / \alpha(G) \rceil \le \chi(G)$. -/
theorem ceilDiv_indepNum_le_toNat_chromaticNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (Fintype.card V + G.indepNum - 1) / G.indepNum ≤ G.chromaticNumber.toNat := by
  have hα : 0 < G.indepNum := by
    rw [← cliqueNum_compl]
    exact Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite
  have hprod := card_le_indepNum_mul_toNat_chromaticNumber G
  rw [Nat.div_le_iff_le_mul_add_pred hα]
  have hcomm : G.chromaticNumber.toNat * G.indepNum = G.indepNum * G.chromaticNumber.toNat :=
    Nat.mul_comm _ _
  omega

/-- Every finite simple graph with independence number at most $2$ satisfies
$\lceil |V| / 2 \rceil \le \chi(G)$. -/
theorem half_card_add_one_le_toNat_chromaticNumber_of_indepNum_le_two [Fintype V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    (Fintype.card V + 1) / 2 ≤ G.chromaticNumber.toNat := by
  have hprod : Fintype.card V ≤ 2 * G.chromaticNumber.toNat :=
    (card_le_indepNum_mul_toNat_chromaticNumber G).trans (Nat.mul_le_mul_right _ hα)
  omega

end ChromaticIndependenceBounds

section Witnesses

/-- Positive witness: `cycleGraph 4` has a strong $K_3$-immersion. -/
theorem hasStrongCliqueImmersion_cycleGraph4_three :
    (cycleGraph 4).HasStrongCliqueImmersion 3 := hasStrongImmersion_top_fin3_cycleGraph4

/-- Negative parity witness: `cycleGraph 4` has no totally odd $K_3$-immersion. -/
theorem not_hasTotallyOddCliqueImmersion_cycleGraph4_three :
    ¬ (cycleGraph 4).HasTotallyOddCliqueImmersion 3 :=
  not_hasTotallyOddImmersion_top_fin3_cycleGraph4

/-- Positive witness: `pathGraph 3` has a strong totally odd $K_2$-immersion. -/
theorem hasStrongTotallyOddCliqueImmersion_pathGraph3_two :
    (pathGraph 3).HasStrongTotallyOddCliqueImmersion 2 :=
  hasStrongTotallyOddImmersion_top_fin2_pathGraph3

/-- Negative witness: `pathGraph 3` has no $K_3$-immersion. -/
theorem not_hasCliqueImmersion_pathGraph3_three :
    ¬ (pathGraph 3).HasCliqueImmersion 3 := not_hasImmersion_top_fin3_pathGraph3

/-- Positive branch-set witness: the full vertex set of `K_3` supports a strong totally odd clique
immersion. -/
theorem hasStrongTotallyOddCliqueImmersionOn_univ_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).HasStrongTotallyOddCliqueImmersionOn Set.univ :=
  HasStrongTotallyOddCliqueImmersionOn.of_isClique (IsClique.top Set.univ)

/-- Negative branch-set witness: the full vertex set of `pathGraph 3` does not support a clique
immersion. -/
theorem not_hasCliqueImmersionOn_univ_pathGraph3 :
    ¬ (pathGraph 3).HasCliqueImmersionOn Set.univ := by
  intro h
  have hc := h.hasCliqueImmersion_ncard Set.finite_univ
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  exact not_hasCliqueImmersion_pathGraph3_three hc

end Witnesses

end SimpleGraph
