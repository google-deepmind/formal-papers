module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Bipartite $d$-Join Templates and $4q$-Part Collapse

Reusable library for oriented star-forest monotonicity, $d$-joined and $d$-co-joined vertex
subsets, bipartite $d$-join templates (`PaperLib.BipartiteGraph.JoinTemplate`), refined
$(n', m', m'', k, q, d)$-join templates (`PaperLib.BipartiteGraph.RefinedJoinTemplate`), the
$4q$-part parity collapse (`PaperLib.BipartiteGraph.RefinedJoinTemplate.exists_partition_four_mul`)
under the sharp thresholds $3 \le n', m', m''$ and $1 \le k$, and the threshold-sharpness
theorem (`PaperLib.BipartiteGraph.exists_not_partition_four_mul_of_le_two`). All results use
standard Lean axioms.

## Main definitions

- `PaperLib.BipartiteGraph.IsTopDJoined`, `PaperLib.BipartiteGraph.IsTopDCoJoined`,
  `PaperLib.BipartiteGraph.IsBotDJoined`, `PaperLib.BipartiteGraph.IsBotDCoJoined`,
  `PaperLib.BipartiteGraph.IsDJoin`, `PaperLib.BipartiteGraph.IsDCoJoin`: $d$-joined/co-joined
  subset relations.
- `PaperLib.BipartiteGraph.JoinTemplate`, `PaperLib.BipartiteGraph.RefinedJoinTemplate`:
  $d$-join templates and refined $d$-join templates.
- `PaperLib.BipartiteGraph.collapseParity`, `PaperLib.BipartiteGraph.collapseMemFilter`,
  `PaperLib.BipartiteGraph.collapseFilter`,
  `PaperLib.BipartiteGraph.RefinedJoinTemplate.collapsedPartA`,
  `PaperLib.BipartiteGraph.RefinedJoinTemplate.collapsedPartB`: parity-index collapse partition
  data.

## Main results

- `PaperLib.BipartiteGraph.IsInducedSubgraphFree.nLambda_mono`,
  `PaperLib.BipartiteGraph.IsInducedSubgraphFree.nUpsilon_mono`,
  `PaperLib.BipartiteGraph.IsInducedSubgraphFree.compl_nLambda_mono`,
  `PaperLib.BipartiteGraph.IsInducedSubgraphFree.compl_nUpsilon_mono`: oriented star-forest
  freeness monotonicity.
- `PaperLib.BipartiteGraph.isTopDJoined_compl_iff`, `PaperLib.BipartiteGraph.IsTopDJoined.mono`,
  `PaperLib.BipartiteGraph.isTopDJoined_zero_iff`: dualities, monotonicity, and $d = 0$
  characterizations for $d$-joined and $d$-co-joined subsets.
- `PaperLib.BipartiteGraph.isInducedSubgraphFree_nLambda_induce_of_bag_decomposition`: master
  bag-collapse criterion.
- `PaperLib.BipartiteGraph.RefinedJoinTemplate.exists_partition_four_mul`: $4q$-part collapse
  under $3 \le n', m', m''$.
- `PaperLib.BipartiteGraph.exists_not_partition_four_mul_of_le_two`: threshold-sharpness
  theorem showing $3 \le n', m', m''$ cannot be relaxed to $n', m', m'' \le 2$.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section Monotonicity

variable {A B : Type*}

/-- Monotonicity of $n\Lambda_k$-freeness for $m \le n$ and $k \le l$. -/
theorem IsInducedSubgraphFree.nLambda_mono {G : BipartiteGraph A B} {m n k l : ℕ}
    (hG : G.IsInducedSubgraphFree (nLambda m k)) (hmn : m ≤ n) (hkl : k ≤ l) :
    G.IsInducedSubgraphFree (nLambda n l) := hG.mono_right ⟨nLambdaEmbeddingOfLe hmn hkl⟩

/-- Monotonicity of $n\varUpsilon_k$-freeness for $m \le n$ and $k \le l$. -/
theorem IsInducedSubgraphFree.nUpsilon_mono {G : BipartiteGraph A B} {m n k l : ℕ}
    (hG : G.IsInducedSubgraphFree (nUpsilon m k)) (hmn : m ≤ n) (hkl : k ≤ l) :
    G.IsInducedSubgraphFree (nUpsilon n l) := hG.mono_right ⟨nUpsilonEmbeddingOfLe hmn hkl⟩

/-- Monotonicity of $\overline{n\Lambda_k}^{\mathrm{bip}}$-freeness for $m \le n$, $k \le l$. -/
theorem IsInducedSubgraphFree.compl_nLambda_mono {G : BipartiteGraph A B} {m n k l : ℕ}
    (hG : G.IsInducedSubgraphFree (nLambda m k).compl) (hmn : m ≤ n) (hkl : k ≤ l) :
    G.IsInducedSubgraphFree (nLambda n l).compl :=
      hG.mono_right ⟨(nLambdaEmbeddingOfLe hmn hkl).compl⟩

/-- Monotonicity of $\overline{n\varUpsilon_k}^{\mathrm{bip}}$-freeness for $m \le n$, $k \le l$. -/
theorem IsInducedSubgraphFree.compl_nUpsilon_mono {G : BipartiteGraph A B} {m n k l : ℕ}
    (hG : G.IsInducedSubgraphFree (nUpsilon m k).compl) (hmn : m ≤ n) (hkl : k ≤ l) :
    G.IsInducedSubgraphFree (nUpsilon n l).compl :=
  hG.mono_right ⟨(nUpsilonEmbeddingOfLe hmn hkl).compl⟩

end Monotonicity

section PrivateHelpers

variable {A B : Type*}

private lemma exists_embedding_fin_of_le_ncard [Finite B] {S : Set B} {s : ℕ} (hs : s ≤ S.ncard) :
    ∃ e : Fin s ↪ B, ∀ j, e j ∈ S := by
  have hF : Fintype S := Fintype.ofFinite S
  have hcard : s ≤ Fintype.card S := by simpa [Set.ncard, Nat.card_eq_fintype_card] using hs
  let e0 : Fin s ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨e0.trans (Function.Embedding.subtype _), fun j ↦ (e0 j).property⟩

private lemma le_ncard_of_injective_fin [Finite B] {S : Set B} {s : ℕ} (e : Fin s → B)
    (hinj : Function.Injective e) (he : ∀ j, e j ∈ S) : s ≤ S.ncard := by
  have hsub : Set.range e ⊆ S := by rintro _ ⟨j, rfl⟩; exact he j
  calc s = (Set.univ : Set (Fin s)).ncard := by simp
    _ = (e '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by simpa using hsub)

private lemma not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff [Finite B]
    {G : BipartiteGraph A B} {n k : ℕ} (x : Fin n ↪ A)
    (hx : ∀ i : Fin n,
      k ≤ (G.topNeighborSet (x i) \ ⋃ (j : Fin n) (_ : j ≠ i), G.topNeighborSet (x j)).ncard) :
    ¬ G.IsInducedSubgraphFree (nLambda n k) := by
  choose e he using fun i ↦ exists_embedding_fin_of_le_ncard (hx i)
  have hB_inj : Function.Injective (fun q : Fin n × Fin k ↦ e q.1 q.2) := by
    rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq; dsimp at heq
    by_cases h_eq : i₁ = i₂
    · subst h_eq; exact Prod.ext rfl ((e i₁).injective heq)
    · exact ((he i₂ l₂).2 (heq ▸ Set.mem_iUnion₂.mpr ⟨i₁, h_eq, (he i₁ l₁).1⟩)).elim
  refine not_isInducedSubgraphFree_of_embedding
    ⟨⟨fun p ↦ x p.1, fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ h ↦ Prod.ext (x.injective h) rfl⟩,
     ⟨fun q ↦ e q.1 q.2, hB_inj⟩, ?_⟩
  rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, l⟩; simp only [Function.Embedding.coeFn_mk, nLambda_adj]
  by_cases h_eq : i₁ = i₂
  · subst h_eq; exact iff_of_true (he i₁ l).1 rfl
  · exact iff_of_false (fun hadj ↦ (he i₂ l).2 (Set.mem_iUnion₂.mpr ⟨i₁, h_eq, hadj⟩)) h_eq

private lemma isInducedSubgraphFree_nLambda_induce_of_empty_right {X Y : Type*}
    {M : BipartiteGraph X Y} {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (X' : Set X) {Y' : Set Y}
    (hY' : Y' = ∅) : (M.induce X' Y').IsInducedSubgraphFree (nLambda m k) := by
  subst hY'; rintro ⟨f⟩; exact Set.notMem_empty _ (f.botEmbedding (⟨0, hm⟩, ⟨0, hk⟩)).property

private lemma ncard_le_two_mul_of_subset_union {Y : Type*} [Finite Y] {S U₁ U₂ : Set Y} {d : ℕ}
    (hsub : S ⊆ U₁ ∪ U₂) (h1 : U₁.ncard ≤ d) (h2 : U₂.ncard ≤ d) : S.ncard ≤ 2 * d :=
  (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
    ((Nat.add_le_add h1 h2).trans (Nat.two_mul d).symm.le))

end PrivateHelpers

section DJoined

variable {A B : Type*}

/-- In $G = (A, B, \mathcal{E})$, $A' \subseteq A$ is $d$-joined to $B' \subseteq B$ if every
$a \in A'$ has at most $d$ non-neighbors in $B'$ ($|B' \setminus N_G(a)| \le d$). -/
def IsTopDJoined (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) : Prop :=
  ∀ a ∈ A', (B' \ G.topNeighborSet a).ncard ≤ d

/-- In $G = (A, B, \mathcal{E})$, $A' \subseteq A$ is $d$-co-joined to $B' \subseteq B$ if every
$a \in A'$ has at most $d$ neighbors in $B'$ ($|N_G(a) \cap B'| \le d$). -/
def IsTopDCoJoined (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) : Prop :=
  ∀ a ∈ A', (G.topNeighborSet a ∩ B').ncard ≤ d

/-- In $G = (A, B, \mathcal{E})$, $B' \subseteq B$ is $d$-joined to $A' \subseteq A$ if every
$b \in B'$ has at most $d$ non-neighbors in $A'$ ($|A' \setminus N_G(b)| \le d$). -/
def IsBotDJoined (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) (A' : Set A) : Prop :=
  IsTopDJoined G.swap d B' A'

/-- In $G = (A, B, \mathcal{E})$, $B' \subseteq B$ is $d$-co-joined to $A' \subseteq A$ if every
$b \in B'$ has at most $d$ neighbors in $A'$ ($|N_G(b) \cap A'| \le d$). -/
def IsBotDCoJoined (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) (A' : Set A) : Prop :=
  IsTopDCoJoined G.swap d B' A'

/-- Subsets $A' \subseteq A$ and $B' \subseteq B$ form a $d$-join in $G = (A, B, \mathcal{E})$ if
$A'$ is $d$-joined to $B'$ and $B'$ is $d$-joined to $A'$. -/
def IsDJoin (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) : Prop :=
  IsTopDJoined G d A' B' ∧ IsBotDJoined G d B' A'

/-- Subsets $A' \subseteq A$ and $B' \subseteq B$ form a $d$-co-join in $G = (A, B, \mathcal{E})$
if $A'$ is $d$-co-joined to $B'$ and $B'$ is $d$-co-joined to $A'$. -/
def IsDCoJoin (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) : Prop :=
  IsTopDCoJoined G d A' B' ∧ IsBotDCoJoined G d B' A'

lemma isTopDJoined_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) :
    IsTopDJoined G d A' B' ↔ ∀ a ∈ A', (B' \ G.topNeighborSet a).ncard ≤ d := Iff.rfl

lemma isTopDCoJoined_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) :
    IsTopDCoJoined G d A' B' ↔ ∀ a ∈ A', (G.topNeighborSet a ∩ B').ncard ≤ d := Iff.rfl

lemma isBotDJoined_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) (A' : Set A) :
    IsBotDJoined G d B' A' ↔ ∀ b ∈ B', (A' \ G.botNeighborSet b).ncard ≤ d := Iff.rfl

lemma isBotDCoJoined_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) (A' : Set A) :
    IsBotDCoJoined G d B' A' ↔ ∀ b ∈ B', (G.botNeighborSet b ∩ A').ncard ≤ d := Iff.rfl

lemma isDJoin_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) :
    IsDJoin G d A' B' ↔
      (∀ a ∈ A', (B' \ G.topNeighborSet a).ncard ≤ d) ∧
        (∀ b ∈ B', (A' \ G.botNeighborSet b).ncard ≤ d) := Iff.rfl

lemma isDCoJoin_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) (B' : Set B) :
    IsDCoJoin G d A' B' ↔
      (∀ a ∈ A', (G.topNeighborSet a ∩ B').ncard ≤ d) ∧
        (∀ b ∈ B', (G.botNeighborSet b ∩ A').ncard ≤ d) := Iff.rfl

@[simp, grind =] lemma isTopDJoined_compl_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A)
    (B' : Set B) : IsTopDJoined G.compl d A' B' ↔ IsTopDCoJoined G d A' B' := by
  refine forall₂_congr fun a _ ↦ ?_
  rw [show B' \ G.compl.topNeighborSet a = G.topNeighborSet a ∩ B' by ext b; simp [and_comm]]

@[simp, grind =] lemma isTopDCoJoined_compl_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A)
    (B' : Set B) : IsTopDCoJoined G.compl d A' B' ↔ IsTopDJoined G d A' B' := by
  refine forall₂_congr fun a _ ↦ ?_
  rw [show G.compl.topNeighborSet a ∩ B' = B' \ G.topNeighborSet a by
    ext b; simp [Set.mem_sdiff, and_comm]]

@[simp, grind =] lemma isBotDJoined_compl_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B)
    (A' : Set A) : IsBotDJoined G.compl d B' A' ↔ IsBotDCoJoined G d B' A' := by
  simp [IsBotDJoined, IsBotDCoJoined, swap_compl]

@[simp, grind =] lemma isBotDCoJoined_compl_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B)
    (A' : Set A) : IsBotDCoJoined G.compl d B' A' ↔ IsBotDJoined G d B' A' := by
  simp [IsBotDJoined, IsBotDCoJoined, swap_compl]

@[simp, grind =] lemma isDJoin_compl_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A)
    (B' : Set B) : IsDJoin G.compl d A' B' ↔ IsDCoJoin G d A' B' := by simp [IsDJoin, IsDCoJoin]

@[simp, grind =] lemma isDCoJoin_compl_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A)
    (B' : Set B) : IsDCoJoin G.compl d A' B' ↔ IsDJoin G d A' B' := by simp [IsDJoin, IsDCoJoin]

@[simp, grind =] lemma isTopDJoined_swap_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B)
    (A' : Set A) : IsTopDJoined G.swap d B' A' ↔ IsBotDJoined G d B' A' := Iff.rfl

@[simp, grind =] lemma isTopDCoJoined_swap_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B)
    (A' : Set A) : IsTopDCoJoined G.swap d B' A' ↔ IsBotDCoJoined G d B' A' := Iff.rfl

@[simp, grind =] lemma isBotDJoined_swap_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A)
    (B' : Set B) : IsBotDJoined G.swap d A' B' ↔ IsTopDJoined G d A' B' := Iff.rfl

@[simp, grind =] lemma isBotDCoJoined_swap_iff (G : BipartiteGraph A B) (d : ℕ) (A' : Set A)
    (B' : Set B) : IsBotDCoJoined G.swap d A' B' ↔ IsTopDCoJoined G d A' B' := Iff.rfl

@[simp, grind =] lemma isDJoin_swap_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B)
    (A' : Set A) : IsDJoin G.swap d B' A' ↔ IsDJoin G d A' B' := by simp [IsDJoin, and_comm]

@[simp, grind =] lemma isDCoJoin_swap_iff (G : BipartiteGraph A B) (d : ℕ) (B' : Set B)
    (A' : Set A) : IsDCoJoin G.swap d B' A' ↔ IsDCoJoin G d A' B' := by simp [IsDCoJoin, and_comm]

@[simp] lemma isTopDJoined_empty_left (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) :
    IsTopDJoined G d ∅ B' := fun _ ha ↦ False.elim ha

@[simp] lemma isTopDJoined_empty_right (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) :
    IsTopDJoined G d A' ∅ := fun _ _ ↦ by simp

@[simp] lemma isTopDCoJoined_empty_left (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) :
    IsTopDCoJoined G d ∅ B' := fun _ ha ↦ False.elim ha

@[simp] lemma isTopDCoJoined_empty_right (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) :
    IsTopDCoJoined G d A' ∅ := fun _ _ ↦ by simp

@[simp] lemma isBotDJoined_empty_left (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) :
    IsBotDJoined G d ∅ A' := isTopDJoined_empty_left G.swap d A'

@[simp] lemma isBotDJoined_empty_right (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) :
    IsBotDJoined G d B' ∅ := isTopDJoined_empty_right G.swap d B'

@[simp] lemma isBotDCoJoined_empty_left (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) :
    IsBotDCoJoined G d ∅ A' := isTopDCoJoined_empty_left G.swap d A'

@[simp] lemma isBotDCoJoined_empty_right (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) :
    IsBotDCoJoined G d B' ∅ := isTopDCoJoined_empty_right G.swap d B'

@[simp] lemma isDJoin_empty_left (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) :
    IsDJoin G d ∅ B' := ⟨isTopDJoined_empty_left G d B', isBotDJoined_empty_right G d B'⟩

@[simp] lemma isDJoin_empty_right (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) :
    IsDJoin G d A' ∅ := ⟨isTopDJoined_empty_right G d A', isBotDJoined_empty_left G d A'⟩

@[simp] lemma isDCoJoin_empty_left (G : BipartiteGraph A B) (d : ℕ) (B' : Set B) :
    IsDCoJoin G d ∅ B' := ⟨isTopDCoJoined_empty_left G d B', isBotDCoJoined_empty_right G d B'⟩

@[simp] lemma isDCoJoin_empty_right (G : BipartiteGraph A B) (d : ℕ) (A' : Set A) :
    IsDCoJoin G d A' ∅ := ⟨isTopDCoJoined_empty_right G d A', isBotDCoJoined_empty_left G d A'⟩

lemma IsTopDJoined.mono_left {G : BipartiteGraph A B} {d : ℕ} {A₁ A₂ : Set A} {B' : Set B}
    (h : IsTopDJoined G d A₂ B') (hA : A₁ ⊆ A₂) : IsTopDJoined G d A₁ B' := fun a ha ↦ h a (hA ha)

lemma IsTopDJoined.mono_right [Finite B] {G : BipartiteGraph A B} {d : ℕ} {A' : Set A}
    {B₁ B₂ : Set B} (h : IsTopDJoined G d A' B₂) (hB : B₁ ⊆ B₂) : IsTopDJoined G d A' B₁ :=
  fun a ha ↦ (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left hB)).trans (h a ha)

lemma IsTopDJoined.mono_nat {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {A' : Set A} {B' : Set B}
    (h : IsTopDJoined G d₁ A' B') (hd : d₁ ≤ d₂) : IsTopDJoined G d₂ A' B' :=
  fun a ha ↦ (h a ha).trans hd

lemma IsTopDJoined.mono [Finite B] {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {A₁ A₂ : Set A}
    {B₁ B₂ : Set B} (h : IsTopDJoined G d₁ A₂ B₂) (hd : d₁ ≤ d₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    IsTopDJoined G d₂ A₁ B₁ := ((h.mono_left hA).mono_right hB).mono_nat hd

lemma IsTopDJoined.subset [Finite B] {G : BipartiteGraph A B} {d : ℕ} {A₁ A₂ : Set A}
    {B₁ B₂ : Set B} (h : IsTopDJoined G d A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    IsTopDJoined G d A₁ B₁ := (h.mono_left hA).mono_right hB

lemma IsTopDCoJoined.mono_left {G : BipartiteGraph A B} {d : ℕ} {A₁ A₂ : Set A} {B' : Set B}
    (h : IsTopDCoJoined G d A₂ B') (hA : A₁ ⊆ A₂) : IsTopDCoJoined G d A₁ B' :=
  fun a ha ↦ h a (hA ha)

lemma IsTopDCoJoined.mono_right [Finite B] {G : BipartiteGraph A B} {d : ℕ} {A' : Set A}
    {B₁ B₂ : Set B} (h : IsTopDCoJoined G d A' B₂) (hB : B₁ ⊆ B₂) : IsTopDCoJoined G d A' B₁ :=
  fun a ha ↦ (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hB)).trans (h a ha)

lemma IsTopDCoJoined.mono_nat {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {A' : Set A} {B' : Set B}
    (h : IsTopDCoJoined G d₁ A' B') (hd : d₁ ≤ d₂) : IsTopDCoJoined G d₂ A' B' :=
  fun a ha ↦ (h a ha).trans hd

lemma IsTopDCoJoined.mono [Finite B] {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {A₁ A₂ : Set A}
    {B₁ B₂ : Set B} (h : IsTopDCoJoined G d₁ A₂ B₂) (hd : d₁ ≤ d₂) (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) : IsTopDCoJoined G d₂ A₁ B₁ := ((h.mono_left hA).mono_right hB).mono_nat hd

lemma IsTopDCoJoined.subset [Finite B] {G : BipartiteGraph A B} {d : ℕ} {A₁ A₂ : Set A}
    {B₁ B₂ : Set B} (h : IsTopDCoJoined G d A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    IsTopDCoJoined G d A₁ B₁ := (h.mono_left hA).mono_right hB

lemma IsBotDJoined.mono_left {G : BipartiteGraph A B} {d : ℕ} {B₁ B₂ : Set B} {A' : Set A}
    (h : IsBotDJoined G d B₂ A') (hB : B₁ ⊆ B₂) : IsBotDJoined G d B₁ A' := fun b hb ↦ h b (hB hb)

lemma IsBotDJoined.mono_right [Finite A] {G : BipartiteGraph A B} {d : ℕ} {B' : Set B}
    {A₁ A₂ : Set A} (h : IsBotDJoined G d B' A₂) (hA : A₁ ⊆ A₂) : IsBotDJoined G d B' A₁ :=
  IsTopDJoined.mono_right h hA

lemma IsBotDJoined.mono_nat {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {B' : Set B} {A' : Set A}
    (h : IsBotDJoined G d₁ B' A') (hd : d₁ ≤ d₂) : IsBotDJoined G d₂ B' A' :=
  fun b hb ↦ (h b hb).trans hd

lemma IsBotDJoined.mono [Finite A] {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {B₁ B₂ : Set B}
    {A₁ A₂ : Set A} (h : IsBotDJoined G d₁ B₂ A₂) (hd : d₁ ≤ d₂) (hB : B₁ ⊆ B₂) (hA : A₁ ⊆ A₂) :
    IsBotDJoined G d₂ B₁ A₁ := IsTopDJoined.mono h hd hB hA

lemma IsBotDJoined.subset [Finite A] {G : BipartiteGraph A B} {d : ℕ} {B₁ B₂ : Set B}
    {A₁ A₂ : Set A} (h : IsBotDJoined G d B₂ A₂) (hB : B₁ ⊆ B₂) (hA : A₁ ⊆ A₂) :
    IsBotDJoined G d B₁ A₁ := IsTopDJoined.subset h hB hA

lemma IsBotDCoJoined.mono_left {G : BipartiteGraph A B} {d : ℕ} {B₁ B₂ : Set B} {A' : Set A}
    (h : IsBotDCoJoined G d B₂ A') (hB : B₁ ⊆ B₂) : IsBotDCoJoined G d B₁ A' :=
  fun b hb ↦ h b (hB hb)

lemma IsBotDCoJoined.mono_right [Finite A] {G : BipartiteGraph A B} {d : ℕ} {B' : Set B}
    {A₁ A₂ : Set A} (h : IsBotDCoJoined G d B' A₂) (hA : A₁ ⊆ A₂) : IsBotDCoJoined G d B' A₁ :=
  IsTopDCoJoined.mono_right h hA

lemma IsBotDCoJoined.mono_nat {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {B' : Set B} {A' : Set A}
    (h : IsBotDCoJoined G d₁ B' A') (hd : d₁ ≤ d₂) : IsBotDCoJoined G d₂ B' A' :=
  fun b hb ↦ (h b hb).trans hd

lemma IsBotDCoJoined.mono [Finite A] {G : BipartiteGraph A B} {d₁ d₂ : ℕ} {B₁ B₂ : Set B}
    {A₁ A₂ : Set A} (h : IsBotDCoJoined G d₁ B₂ A₂) (hd : d₁ ≤ d₂) (hB : B₁ ⊆ B₂) (hA : A₁ ⊆ A₂) :
    IsBotDCoJoined G d₂ B₁ A₁ := IsTopDCoJoined.mono h hd hB hA

lemma IsBotDCoJoined.subset [Finite A] {G : BipartiteGraph A B} {d : ℕ} {B₁ B₂ : Set B}
    {A₁ A₂ : Set A} (h : IsBotDCoJoined G d B₂ A₂) (hB : B₁ ⊆ B₂) (hA : A₁ ⊆ A₂) :
    IsBotDCoJoined G d B₁ A₁ := IsTopDCoJoined.subset h hB hA

lemma IsDJoin.mono [Finite A] [Finite B] {G : BipartiteGraph A B} {d₁ d₂ : ℕ}
    {A₁ A₂ : Set A} {B₁ B₂ : Set B} (h : IsDJoin G d₁ A₂ B₂) (hd : d₁ ≤ d₂)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : IsDJoin G d₂ A₁ B₁ := ⟨h.1.mono hd hA hB, h.2.mono hd hB hA⟩

lemma IsDJoin.subset [Finite A] [Finite B] {G : BipartiteGraph A B} {d : ℕ}
    {A₁ A₂ : Set A} {B₁ B₂ : Set B} (h : IsDJoin G d A₂ B₂)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : IsDJoin G d A₁ B₁ := ⟨h.1.subset hA hB, h.2.subset hB hA⟩

lemma IsDCoJoin.mono [Finite A] [Finite B] {G : BipartiteGraph A B} {d₁ d₂ : ℕ}
    {A₁ A₂ : Set A} {B₁ B₂ : Set B} (h : IsDCoJoin G d₁ A₂ B₂) (hd : d₁ ≤ d₂)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : IsDCoJoin G d₂ A₁ B₁ := ⟨h.1.mono hd hA hB, h.2.mono hd hB hA⟩

lemma IsDCoJoin.subset [Finite A] [Finite B] {G : BipartiteGraph A B} {d : ℕ}
    {A₁ A₂ : Set A} {B₁ B₂ : Set B} (h : IsDCoJoin G d A₂ B₂)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : IsDCoJoin G d A₁ B₁ := ⟨h.1.subset hA hB, h.2.subset hB hA⟩

/-- When $B$ is finite, top $0$-joinedness coincides with `BipartiteGraph.IsJoined`. -/
theorem isTopDJoined_zero_iff [Finite B] (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    IsTopDJoined G 0 A' B' ↔ G.IsJoined A' B' := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha ↦ ?_⟩
  · have he := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp (h a ha))
    by_contra hnot; exact Set.notMem_empty b (he ▸ ⟨hb, hnot⟩)
  · rw [show B' \ G.topNeighborSet a = ∅ by
      ext b; simp only [Set.mem_sdiff, mem_topNeighborSet, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]; exact fun hb ↦ h a ha b hb, Set.ncard_empty]

/-- When $B$ is finite, top $0$-co-joinedness coincides with `BipartiteGraph.IsCojoined`. -/
theorem isTopDCoJoined_zero_iff [Finite B] (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    IsTopDCoJoined G 0 A' B' ↔ G.IsCojoined A' B' := by
  rw [← isTopDJoined_compl_iff, isTopDJoined_zero_iff, isJoined_compl_iff]

/-- When $A$ is finite, bottom $0$-joinedness coincides with `BipartiteGraph.IsJoined`. -/
theorem isBotDJoined_zero_iff [Finite A] (G : BipartiteGraph A B) (B' : Set B) (A' : Set A) :
    IsBotDJoined G 0 B' A' ↔ G.IsJoined A' B' := by
  rw [← isTopDJoined_swap_iff, isTopDJoined_zero_iff, isJoined_swap_iff]

/-- When $A$ is finite, bottom $0$-co-joinedness coincides with `BipartiteGraph.IsCojoined`. -/
theorem isBotDCoJoined_zero_iff [Finite A] (G : BipartiteGraph A B) (B' : Set B) (A' : Set A) :
    IsBotDCoJoined G 0 B' A' ↔ G.IsCojoined A' B' := by
  rw [← isTopDCoJoined_swap_iff, isTopDCoJoined_zero_iff, isCojoined_swap_iff]

/-- When $B$ is finite, a $0$-join coincides with `BipartiteGraph.IsJoined`. -/
theorem isDJoin_zero_iff [Finite B] (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    IsDJoin G 0 A' B' ↔ G.IsJoined A' B' := by
  refine ⟨fun h ↦ (isTopDJoined_zero_iff G A' B').mp h.1, fun h ↦
    ⟨(isTopDJoined_zero_iff G A' B').mpr h, fun b hb ↦ ?_⟩⟩
  rw [show A' \ G.swap.topNeighborSet b = ∅ by
    ext a; simp only [Set.mem_sdiff, topNeighborSet_swap, mem_botNeighborSet,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]; exact fun ha ↦ h a ha b hb,
    Set.ncard_empty]

/-- When $B$ is finite, a $0$-co-join coincides with `BipartiteGraph.IsCojoined`. -/
theorem isDCoJoin_zero_iff [Finite B] (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    IsDCoJoin G 0 A' B' ↔ G.IsCojoined A' B' := by
  rw [← isDJoin_compl_iff, isDJoin_zero_iff, isJoined_compl_iff]

end DJoined

section JoinTemplates

variable {A B : Type*}

/-- A bipartite $d$-join template of length $z$ for $G = (A, B, \mathcal{E})$, consisting of
partitions $A = \bigcup_{i=1}^z A_i$ and $B = \bigcup_{i=1}^z B_i$ such that each $A_i$ is
$d$-joined to $\bigcup_{h \ge i + 2} B_h$ and $d$-co-joined to $\bigcup_{h < i} B_h$, and each
$B_i$ is $d$-joined to $\bigcup_{h + 2 \le i} A_h$ and $d$-co-joined to $\bigcup_{h > i} A_h$. -/
@[ext]
structure JoinTemplate (G : BipartiteGraph A B) (z d : ℕ) where
  /-- The indexed partition $A_1, \dots, A_z$ of the top part $A$. -/
  partA : Fin z → Set A
  /-- The indexed partition $B_1, \dots, B_z$ of the bottom part $B$. -/
  partB : Fin z → Set B
  /-- The bags $A_i$ are pairwise disjoint. -/
  pairwise_disjoint_partA : Pairwise (fun i j ↦ Disjoint (partA i) (partA j))
  /-- The bags $A_i$ cover $A$. -/
  iUnion_partA : (⋃ i : Fin z, partA i) = Set.univ
  /-- The bags $B_i$ are pairwise disjoint. -/
  pairwise_disjoint_partB : Pairwise (fun i j ↦ Disjoint (partB i) (partB j))
  /-- The bags $B_i$ cover $B$. -/
  iUnion_partB : (⋃ i : Fin z, partB i) = Set.univ
  /-- Each bag $A_i$ is $d$-joined to $\bigcup_{h \ge i + 2} B_h$. -/
  top_dJoined : ∀ i : Fin z,
    IsTopDJoined G d (partA i) (⋃ (h : Fin z) (_ : i.val + 2 ≤ h.val), partB h)
  /-- Each bag $A_i$ is $d$-co-joined to $\bigcup_{h < i} B_h$. -/
  top_dCoJoined : ∀ i : Fin z,
    IsTopDCoJoined G d (partA i) (⋃ (h : Fin z) (_ : h.val < i.val), partB h)
  /-- Each bag $B_i$ is $d$-joined to $\bigcup_{h + 2 \le i} A_h$. -/
  bot_dJoined : ∀ i : Fin z,
    IsBotDJoined G d (partB i) (⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), partA h)
  /-- Each bag $B_i$ is $d$-co-joined to $\bigcup_{h > i} A_h$. -/
  bot_dCoJoined : ∀ i : Fin z,
    IsBotDCoJoined G d (partB i) (⋃ (h : Fin z) (_ : i.val < h.val), partA h)

/-- A refined bipartite $d$-join template (or $(n', m', m'', k, q, d)$-join template) of length $z$
for $G = (A, B, \mathcal{E})$, extending a `JoinTemplate` with subdivisions
$A_i = \bigcup_{g=1}^q A_{i,g}$ and $B_i = \bigcup_{h=1}^q B_{i,h}$ and an index subset
$I \subseteq \{1, \dots, z\}$ satisfying diagonal $(n' - 1)\varUpsilon_k$-freeness and
superdiagonal $\overline{(m' - 1)\varUpsilon_k}^{\mathrm{bip}}$- or
$\overline{(m'' - 1)\Lambda_k}^{\mathrm{bip}}$-freeness according to membership in $I$. -/
@[ext]
structure RefinedJoinTemplate (G : BipartiteGraph A B) (z n' m' m'' k q d : ℕ) extends
    JoinTemplate G z d where
  /-- The sub-bags $A_{i,g}$ refining $A_i$ into $q$ parts. -/
  subA : Fin z → Fin q → Set A
  /-- The sub-bags $B_{i,h}$ refining $B_i$ into $q$ parts. -/
  subB : Fin z → Fin q → Set B
  /-- The distinguished subset of indices $I \subseteq \{1, \dots, z\}$. -/
  indexSet : Set (Fin z)
  /-- For each $i$, the sub-bags $A_{i,g}$ are pairwise disjoint. -/
  pairwise_disjoint_subA : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h))
  /-- For each $i$, the sub-bags $A_{i,g}$ partition $A_i$. -/
  iUnion_subA : ∀ i : Fin z, (⋃ g : Fin q, subA i g) = partA i
  /-- For each $i$, the sub-bags $B_{i,h}$ are pairwise disjoint. -/
  pairwise_disjoint_subB : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h))
  /-- For each $i$, the sub-bags $B_{i,h}$ partition $B_i$. -/
  iUnion_subB : ∀ i : Fin z, (⋃ h : Fin q, subB i h) = partB i
  /-- Diagonal condition: $G[A_{i,g}, B_{i,h}]$ is $(n' - 1)\varUpsilon_k$-free. -/
  isInducedSubgraphFree_diag : ∀ (i : Fin z) (g h : Fin q),
    (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k)
  /-- Superdiagonal condition for $i \in I$. -/
  isInducedSubgraphFree_superdiag_mem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ indexSet →
    ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl
  /-- Superdiagonal condition for $i \notin I$. -/
  isInducedSubgraphFree_superdiag_notMem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ indexSet →
    ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl

/-- In any $d$-join template on a finite bipartite graph, any pair of bags $A_i, B_j$ with
$i + 2 \le j$ forms a $d$-join. -/
theorem JoinTemplate.isDJoin_of_add_two_le [Finite A] [Finite B] {G : BipartiteGraph A B}
    {z d : ℕ} (T : JoinTemplate G z d) {i j : Fin z} (hij : i.val + 2 ≤ j.val) :
    IsDJoin G d (T.partA i) (T.partB j) :=
  ⟨(T.top_dJoined i).mono_right (fun _ hb ↦ Set.mem_iUnion₂.mpr ⟨j, hij, hb⟩),
   (T.bot_dJoined j).mono_right (fun _ ha ↦ Set.mem_iUnion₂.mpr ⟨i, hij, ha⟩)⟩

/-- In any $d$-join template on a finite bipartite graph, any pair of bags $A_i, B_j$ with $j < i$
forms a $d$-co-join. -/
theorem JoinTemplate.isDCoJoin_of_lt [Finite A] [Finite B] {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) {i j : Fin z} (hji : j.val < i.val) :
    IsDCoJoin G d (T.partA i) (T.partB j) :=
  ⟨(T.top_dCoJoined i).mono_right (fun _ hb ↦ Set.mem_iUnion₂.mpr ⟨j, hji, hb⟩),
   (T.bot_dCoJoined j).mono_right (fun _ ha ↦ Set.mem_iUnion₂.mpr ⟨i, hji, ha⟩)⟩

/-- In any $d$-join template, each top bag $A_i$ is $d$-joined to the complement in $B$ of the
union of the bags $B_h$ with $h \le i + 1$. -/
theorem JoinTemplate.isTopDJoined_sdiff {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) (i : Fin z) :
    IsTopDJoined G d (T.partA i) (Set.univ \ ⋃ (h : Fin z) (_ : h.val ≤ i.val + 1), T.partB h) := by
  have h_eq : (Set.univ \ ⋃ (h : Fin z) (_ : h.val ≤ i.val + 1), T.partB h) =
      ⋃ (h : Fin z) (_ : i.val + 2 ≤ h.val), T.partB h := by
    ext b; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, exists_prop, true_and,
      not_exists, not_and]
    refine ⟨fun hb ↦ ?_, fun ⟨h, hge, hbh⟩ h' hle hbh' ↦ ?_⟩
    · rcases Set.mem_iUnion.mp (T.iUnion_partB.symm ▸ Set.mem_univ b) with ⟨h, hbh⟩
      exact ⟨h, by by_contra! hlt; exact hb h (by omega) hbh, hbh⟩
    · by_cases heq : h = h'
      · subst heq; omega
      · exact Set.disjoint_left.mp (T.pairwise_disjoint_partB heq) hbh hbh'
  rw [h_eq]; exact T.top_dJoined i

/-- In any $d$-join template on a graph with finite bottom part, the union $\bigcup_{l > j} A_l$
is $d$-co-joined to $B_j$. -/
theorem JoinTemplate.isTopDCoJoined_iUnion [Finite B] {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) (j : Fin z) :
    IsTopDCoJoined G d (⋃ (l : Fin z) (_ : j.val < l.val), T.partA l) (T.partB j) := by
  intro a ha
  rcases Set.mem_iUnion₂.mp ha with ⟨l, hjl, hal⟩
  exact (T.top_dCoJoined l).mono_right (fun _ hb ↦ Set.mem_iUnion₂.mpr ⟨j, hjl, hb⟩) a hal

/-- In any $d$-join template on a finite-bottom bipartite graph, for any $i, j$ with $i + 2 \le j$
and any $v \in A_i$ and $w \in A_j$, $N_G(v)$ contains all but at most $2d$ vertices of
$N_G(w)$. -/
theorem JoinTemplate.ncard_topNeighborSet_sdiff_le [Finite B] {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) {i j : Fin z} (hij : i.val + 2 ≤ j.val)
    {v w : A} (hv : v ∈ T.partA i) (hw : w ∈ T.partA j) :
    (G.topNeighborSet w \ G.topNeighborSet v).ncard ≤ 2 * d := by
  refine ncard_le_two_mul_of_subset_union ?_ (T.top_dCoJoined j w hw) (T.top_dJoined i v hv)
  intro b ⟨hbw, hbv⟩
  rcases Set.mem_iUnion.mp (T.iUnion_partB.symm ▸ Set.mem_univ b) with ⟨h, hbh⟩
  by_cases hlt : h.val < j.val
  · exact Set.mem_union_left _ ⟨hbw, Set.mem_iUnion₂.mpr ⟨h, hlt, hbh⟩⟩
  · exact Set.mem_union_right _ ⟨Set.mem_iUnion₂.mpr ⟨h, by omega, hbh⟩, hbv⟩

/-- Master bag-collapse theorem: if $X'$ is covered by bags `partX i` and for each $i$, $Y'$ is
decomposed into $Y_{\mathrm{low}}(i) \cup Y_{\mathrm{mid}}(i) \cup Y_{\mathrm{high}}(i)$ such that
every $x \in X' \cap \mathrm{partX}\,i$ has at most $d$ non-neighbors in $Y_{\mathrm{low}}(i)$ and
at most $d$ neighbors in $Y_{\mathrm{high}}(i)$, any two distinct occupied bags $i < j$ satisfy
$Y' \subseteq Y_{\mathrm{low}}(j) \cup Y_{\mathrm{high}}(i)$ or
$Y' \subseteq Y_{\mathrm{low}}(i) \cup Y_{\mathrm{high}}(j)$, and each local sub-bag
$M[X' \cap \mathrm{partX}\,i, Y' \cap Y_{\mathrm{mid}}(i)]$ is $m\Lambda_k$-free (with $m \ge 2$
and $k \ge 1$), then $M[X', Y']$ is $m\Lambda_{k + 2d}$-free. -/
theorem isInducedSubgraphFree_nLambda_induce_of_bag_decomposition {X Y : Type*} [Finite Y]
    {M : BipartiteGraph X Y} {z m k d : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (partX : Fin z → Set X) (Y_low Y_mid Y_high : Fin z → Set Y)
    {X' : Set X} {Y' : Set Y} (hX' : X' ⊆ ⋃ i : Fin z, partX i)
    (hcov1 : ∀ i : Fin z, (X' ∩ partX i).Nonempty → Y' ⊆ Y_low i ∪ Y_mid i ∪ Y_high i)
    (hcov2 : ∀ i j : Fin z, i < j → (X' ∩ partX i).Nonempty → (X' ∩ partX j).Nonempty →
      Y' ⊆ Y_low j ∪ Y_high i ∨ Y' ⊆ Y_low i ∪ Y_high j)
    (hlow : ∀ (i : Fin z) (x : X), x ∈ X' → x ∈ partX i →
      (Y_low i \ M.topNeighborSet x).ncard ≤ d)
    (hhigh : ∀ (i : Fin z) (x : X), x ∈ X' → x ∈ partX i →
      (M.topNeighborSet x ∩ Y_high i).ncard ≤ d)
    (hmid_free : ∀ i : Fin z,
      (M.induce (X' ∩ partX i) (Y' ∩ Y_mid i)).IsInducedSubgraphFree (nLambda m k)) :
    (M.induce X' Y').IsInducedSubgraphFree (nLambda m (k + 2 * d)) := by
  rintro ⟨f⟩
  let x : Fin m → X := fun r ↦ (f.topEmbedding (r, ())).val
  have hx_X' : ∀ r : Fin m, x r ∈ X' := fun r ↦ (f.topEmbedding (r, ())).property
  have hx_inj : Function.Injective x := fun _ _ heq ↦
    congrArg Prod.fst (f.topEmbedding.injective (Subtype.ext heq))
  let y : Fin m → Fin (k + 2 * d) → Y := fun r l ↦ (f.botEmbedding (r, l)).val
  have hy_Y' : ∀ r l, y r l ∈ Y' := fun r l ↦ (f.botEmbedding (r, l)).property
  have hy_adj : ∀ (r₁ r₂ : Fin m) (l : Fin (k + 2 * d)), M.Adj (x r₁) (y r₂ l) ↔ r₁ = r₂ := by
    intro r₁ r₂ l
    have h := f.map_rel_iff (a := (r₁, ())) (b := (r₂, l))
    rwa [induce_adj, nLambda_adj] at h
  have h_pair : ∀ (r₁ r₂ : Fin m) (i₁ i₂ : Fin z),
      r₁ ≠ r₂ → x r₁ ∈ partX i₁ → x r₂ ∈ partX i₂ → Y' ⊆ Y_low i₂ ∪ Y_high i₁ → False := by
    intro r₁ r₂ i₁ i₂ hne hx₁ hx₂ hY_sub
    have h_ge : k + 2 * d ≤ ((M.topNeighborSet (x r₁) \ M.topNeighborSet (x r₂)) ∩ Y').ncard :=
      le_ncard_of_injective_fin (fun l ↦ y r₁ l)
        (fun _ _ heq ↦ congrArg Prod.snd (f.botEmbedding.injective (Subtype.ext heq)))
        (fun l ↦ ⟨⟨(hy_adj r₁ r₁ l).mpr rfl, (hy_adj r₂ r₁ l).not.mpr hne.symm⟩, hy_Y' r₁ l⟩)
    have h_le : ((M.topNeighborSet (x r₁) \ M.topNeighborSet (x r₂)) ∩ Y').ncard ≤ 2 * d := by
      refine ncard_le_two_mul_of_subset_union ?_ (hlow i₂ (x r₂) (hx_X' r₂) hx₂)
        (hhigh i₁ (x r₁) (hx_X' r₁) hx₁)
      intro b ⟨⟨hb₁, hb₂⟩, hbY'⟩
      rcases hY_sub hbY' with h | h
      · exact Set.mem_union_left _ ⟨h, hb₂⟩
      · exact Set.mem_union_right _ ⟨hb₁, h⟩
    omega
  choose idx hidx using fun r : Fin m ↦ Set.mem_iUnion.mp (hX' (hx_X' r))
  have hidx_eq : ∀ r₁ r₂ : Fin m, idx r₁ = idx r₂ := fun r₁ r₂ ↦ by
    by_contra hne_idx
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne_idx (congrArg idx h)
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · rcases hcov2 _ _ hlt ⟨x r₁, hx_X' r₁, hidx r₁⟩ ⟨x r₂, hx_X' r₂, hidx r₂⟩ with h1 | h2
      · exact h_pair r₁ r₂ _ _ hr_ne (hidx r₁) (hidx r₂) h1
      · exact h_pair r₂ r₁ _ _ hr_ne.symm (hidx r₂) (hidx r₁) h2
    · rcases hcov2 _ _ hgt ⟨x r₂, hx_X' r₂, hidx r₂⟩ ⟨x r₁, hx_X' r₁, hidx r₁⟩ with h1 | h2
      · exact h_pair r₂ r₁ _ _ hr_ne.symm (hidx r₂) (hidx r₁) h1
      · exact h_pair r₁ r₂ _ _ hr_ne (hidx r₁) (hidx r₂) h2
  let i₀ : Fin z := idx ⟨0, by omega⟩
  have hx_i₀ : ∀ r : Fin m, x r ∈ partX i₀ := fun r ↦ by
    dsimp [i₀]; rw [← hidx_eq r ⟨0, by omega⟩]; exact hidx r
  have hY'_cov : Y' ⊆ Y_low i₀ ∪ Y_mid i₀ ∪ Y_high i₀ :=
    hcov1 i₀ ⟨x ⟨0, by omega⟩, hx_X' _, hx_i₀ _⟩
  let x' : Fin m ↪ ↑(X' ∩ partX i₀) :=
    ⟨fun r ↦ ⟨x r, hx_X' r, hx_i₀ r⟩,
     fun _ _ h ↦ hx_inj (congrArg (Subtype.val : ↑(X' ∩ partX i₀) → X) h)⟩
  refine not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff x' (fun r ↦ ?_) (hmid_free i₀)
  obtain ⟨r', hr'_ne⟩ : ∃ r' : Fin m, r' ≠ r := by
    by_cases hr0 : r.val = 0
    · exact ⟨⟨1, by omega⟩, fun heq ↦ by have h : (1 : ℕ) = r.val := congrArg Fin.val heq; omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq ↦ by have h : (0 : ℕ) = r.val := congrArg Fin.val heq; omega⟩
  let P_mid : Set ↑(Y' ∩ Y_mid i₀) :=
    (M.induce (X' ∩ partX i₀) (Y' ∩ Y_mid i₀)).topNeighborSet (x' r) \
      ⋃ (s : Fin m) (_ : s ≠ r),
        (M.induce (X' ∩ partX i₀) (Y' ∩ Y_mid i₀)).topNeighborSet (x' s)
  let P_full : Set Y :=
    (M.topNeighborSet (x r) \ ⋃ (s : Fin m) (_ : s ≠ r), M.topNeighborSet (x s)) ∩ Y'
  have hP_full_card : k + 2 * d ≤ P_full.ncard :=
    le_ncard_of_injective_fin (fun l ↦ y r l)
      (fun _ _ heq ↦ congrArg Prod.snd (f.botEmbedding.injective (Subtype.ext heq)))
      (fun l ↦ ⟨⟨(hy_adj r r l).mpr rfl, by
        rw [Set.mem_iUnion₂]; rintro ⟨s, hsr, hadj⟩; exact hsr ((hy_adj s r l).mp hadj)⟩,
        hy_Y' r l⟩)
  have hP_sub : P_full ⊆ (Subtype.val '' P_mid) ∪
      ((Y_low i₀ \ M.topNeighborSet (x r')) ∪ (M.topNeighborSet (x r) ∩ Y_high i₀)) := by
    intro b ⟨⟨hbr, hb_not⟩, hbY'⟩
    rcases hY'_cov hbY' with (hlow_mem | hmid_mem) | hhigh_mem
    · exact Set.mem_union_right _ (Set.mem_union_left _
        ⟨hlow_mem, fun h ↦ hb_not (Set.mem_iUnion₂.mpr ⟨r', hr'_ne, h⟩)⟩)
    · refine Set.mem_union_left _ ⟨⟨b, hbY', hmid_mem⟩, ⟨hbr, ?_⟩, rfl⟩
      rw [Set.mem_iUnion₂]; rintro ⟨s, hsr, hbs⟩
      exact hb_not (Set.mem_iUnion₂.mpr ⟨s, hsr, hbs⟩)
    · exact Set.mem_union_right _ (Set.mem_union_right _ ⟨hbr, hhigh_mem⟩)
  have h_rem_le : ((Y_low i₀ \ M.topNeighborSet (x r')) ∪
      (M.topNeighborSet (x r) ∩ Y_high i₀)).ncard ≤ 2 * d :=
    ncard_le_two_mul_of_subset_union subset_rfl (hlow i₀ (x r') (hx_X' r') (hx_i₀ r'))
      (hhigh i₀ (x r) (hx_X' r) (hx_i₀ r))
  have h_tot_le : P_full.ncard ≤ P_mid.ncard + 2 * d := by
    refine (Set.ncard_le_ncard hP_sub).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_image_of_injective P_mid Subtype.val_injective]
    exact Nat.add_le_add_left h_rem_le _
  exact Nat.le_of_add_le_add_right (hP_full_card.trans h_tot_le)

end JoinTemplates

section TemplateCollapse

variable {A B : Type*}

/-- Parity selector for the $4q$-part template collapse: `1` (odd indices) for $c \in \{0, 1\}$,
and `0` (even indices) for $c \in \{2, 3\}$. -/
@[expose] def collapseParity (c : Fin 4) : ℕ := if c.val < 2 then 1 else 0

/-- Index-set membership filter for the $4q$-part template collapse: $i \in I$ for
$c \in \{0, 2\}$, and $i \notin I$ for $c \in \{1, 3\}$. -/
def collapseMemFilter {z : ℕ} (c : Fin 4) (I : Set (Fin z)) (i : Fin z) : Prop :=
  if c.val % 2 = 0 then i ∈ I else i ∉ I

/-- Combined bag-index filter for the $4q$-part template collapse. -/
def collapseFilter {z : ℕ} (c : Fin 4) (I : Set (Fin z)) (i : Fin z) : Prop :=
  i.val % 2 = collapseParity c ∧ collapseMemFilter c I i

lemma collapseParity_def (c : Fin 4) : collapseParity c = if c.val < 2 then 1 else 0 := by rfl

lemma collapseMemFilter_def {z : ℕ} (c : Fin 4) (I : Set (Fin z)) (i : Fin z) :
    collapseMemFilter c I i ↔ if c.val % 2 = 0 then i ∈ I else i ∉ I := Iff.rfl

lemma collapseFilter_def {z : ℕ} (c : Fin 4) (I : Set (Fin z)) (i : Fin z) :
    collapseFilter c I i ↔ i.val % 2 = collapseParity c ∧ collapseMemFilter c I i := Iff.rfl

lemma exists_collapseFilter {z : ℕ} (I : Set (Fin z)) (i : Fin z) :
    ∃ c : Fin 4, collapseFilter c I i := by
  by_cases hpar : i.val % 2 = 1 <;> by_cases hI : i ∈ I
  · exact ⟨0, hpar, hI⟩
  · exact ⟨1, hpar, hI⟩
  · exact ⟨2, by dsimp [collapseParity]; omega, hI⟩
  · exact ⟨3, by dsimp [collapseParity]; omega, hI⟩

lemma collapseFilter_unique {z : ℕ} {I : Set (Fin z)} {c₁ c₂ : Fin 4} {i : Fin z}
    (h₁ : collapseFilter c₁ I i) (h₂ : collapseFilter c₂ I i) : c₁ = c₂ := by
  rcases h₁ with ⟨hpar₁, hmem₁⟩; rcases h₂ with ⟨hpar₂, hmem₂⟩
  have hpar_eq : collapseParity c₁ = collapseParity c₂ := hpar₁.symm.trans hpar₂
  fin_cases c₁ <;> fin_cases c₂ <;>
    dsimp [collapseParity, collapseMemFilter] at hpar_eq hmem₁ hmem₂
  all_goals first | rfl | omega | exact False.elim (hmem₂ hmem₁) | exact False.elim (hmem₁ hmem₂)

private lemma collapsedPart_inter_subset {α : Type*} {z q : ℕ} {I : Set (Fin z)}
    {part : Fin z → Set α} {sub : Fin z → Fin q → Set α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (part i) (part j)))
    (hsub : ∀ i g, sub i g ⊆ part i) (p : Fin 4 × Fin q) (i : Fin z) :
    (⋃ (j : Fin z) (_ : collapseFilter p.1 I j), sub j p.2) ∩ part i ⊆ sub i p.2 := by
  rintro x ⟨hx_col, hx_part⟩; rcases Set.mem_iUnion₂.mp hx_col with ⟨j, _, hxj⟩
  by_cases hij : j = i
  · subst hij; exact hxj
  · exact (Set.disjoint_left.mp (hdisj hij) (hsub j p.2 hxj) hx_part).elim

private lemma collapseFilter_of_nonempty_inter {α : Type*} {z q : ℕ} {I : Set (Fin z)}
    {part : Fin z → Set α} {sub : Fin z → Fin q → Set α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (part i) (part j)))
    (hsub : ∀ i g, sub i g ⊆ part i) (p : Fin 4 × Fin q) (i : Fin z)
    (hne : ((⋃ (j : Fin z) (_ : collapseFilter p.1 I j), sub j p.2) ∩ part i).Nonempty) :
    collapseFilter p.1 I i := by
  rcases hne with ⟨x, hx_col, hx_part⟩
  rcases Set.mem_iUnion₂.mp hx_col with ⟨j, hj_filt, hxj⟩
  by_cases hij : j = i
  · subst hij; exact hj_filt
  · exact (Set.disjoint_left.mp (hdisj hij) (hsub j p.2 hxj) hx_part).elim

private lemma pairwise_disjoint_collapsedPart {α : Type*} {z q : ℕ} {I : Set (Fin z)}
    {part : Fin z → Set α} {sub : Fin z → Fin q → Set α}
    (hdisj : Pairwise (fun i j ↦ Disjoint (part i) (part j))) (hsub : ∀ i g, sub i g ⊆ part i)
    (hsub_disj : ∀ i, Pairwise (fun g h ↦ Disjoint (sub i g) (sub i h))) :
    Pairwise (fun p₁ p₂ : Fin 4 × Fin q ↦
      Disjoint (⋃ (i : Fin z) (_ : collapseFilter p₁.1 I i), sub i p₁.2)
        (⋃ (i : Fin z) (_ : collapseFilter p₂.1 I i), sub i p₂.2)) := by
  intro p₁ p₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases Set.mem_iUnion₂.mp hx₁ with ⟨i₁, hi₁, h1⟩
  rcases Set.mem_iUnion₂.mp hx₂ with ⟨i₂, hi₂, h2⟩
  have hi_eq : i₁ = i₂ := by
    by_contra hij; exact Set.disjoint_left.mp (hdisj hij) (hsub i₁ p₁.2 h1) (hsub i₂ p₂.2 h2)
  subst hi_eq
  exact hne (Prod.ext (collapseFilter_unique hi₁ hi₂)
    (by by_contra hgh; exact Set.disjoint_left.mp (hsub_disj i₁ hgh) h1 h2))

private lemma iUnion_collapsedPart {α : Type*} {z q : ℕ} {I : Set (Fin z)}
    {part : Fin z → Set α} {sub : Fin z → Fin q → Set α}
    (hcov : (⋃ i : Fin z, part i) = Set.univ) (hsub_cov : ∀ i, (⋃ g : Fin q, sub i g) = part i) :
    (⋃ p : Fin 4 × Fin q, ⋃ (i : Fin z) (_ : collapseFilter p.1 I i), sub i p.2) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x) with ⟨i, hxi⟩
  rw [← hsub_cov i] at hxi; rcases Set.mem_iUnion.mp hxi with ⟨g, hxg⟩
  rcases exists_collapseFilter I i with ⟨c, hc⟩; exact ⟨(c, g), i, hc, hxg⟩

namespace RefinedJoinTemplate

variable {G : BipartiteGraph A B} {z n' m' m'' k q d : ℕ}

/-- The collapsed top part $A'_{c,g} = \bigcup_{i : \mathrm{collapseFilter}\,c\,I\,i} A_{i,g}$. -/
def collapsedPartA (T : RefinedJoinTemplate G z n' m' m'' k q d) (p : Fin 4 × Fin q) : Set A :=
  ⋃ (i : Fin z) (_ : collapseFilter p.1 T.indexSet i), T.subA i p.2

/-- The collapsed bottom part $B'_{c,h} = \bigcup_{i : \mathrm{collapseFilter}\,c\,I\,i} B_{i,h}$.
-/
def collapsedPartB (T : RefinedJoinTemplate G z n' m' m'' k q d) (p : Fin 4 × Fin q) : Set B :=
  ⋃ (i : Fin z) (_ : collapseFilter p.1 T.indexSet i), T.subB i p.2

lemma collapsedPartA_def (T : RefinedJoinTemplate G z n' m' m'' k q d) (p : Fin 4 × Fin q) :
    T.collapsedPartA p =
      ⋃ (i : Fin z) (_ : collapseFilter p.1 T.indexSet i), T.subA i p.2 := by rfl

lemma collapsedPartB_def (T : RefinedJoinTemplate G z n' m' m'' k q d) (p : Fin 4 × Fin q) :
    T.collapsedPartB p =
      ⋃ (i : Fin z) (_ : collapseFilter p.1 T.indexSet i), T.subB i p.2 := by rfl

lemma mem_collapsedPartA (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (p : Fin 4 × Fin q) (a : A) :
    a ∈ T.collapsedPartA p ↔
      ∃ i : Fin z, collapseFilter p.1 T.indexSet i ∧ a ∈ T.subA i p.2 := by
  simp [collapsedPartA]

lemma mem_collapsedPartB (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (p : Fin 4 × Fin q) (b : B) :
    b ∈ T.collapsedPartB p ↔
      ∃ i : Fin z, collapseFilter p.1 T.indexSet i ∧ b ∈ T.subB i p.2 := by
  simp [collapsedPartB]

lemma subA_subset_partA (T : RefinedJoinTemplate G z n' m' m'' k q d) (i : Fin z) (g : Fin q) :
    T.subA i g ⊆ T.partA i := by rw [← T.iUnion_subA i]; exact Set.subset_iUnion (T.subA i) g

lemma subB_subset_partB (T : RefinedJoinTemplate G z n' m' m'' k q d) (i : Fin z) (h : Fin q) :
    T.subB i h ⊆ T.partB i := by rw [← T.iUnion_subB i]; exact Set.subset_iUnion (T.subB i) h

lemma collapsedPartA_inter_partA_subset (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (p : Fin 4 × Fin q) (i : Fin z) : T.collapsedPartA p ∩ T.partA i ⊆ T.subA i p.2 :=
  collapsedPart_inter_subset T.pairwise_disjoint_partA T.subA_subset_partA p i

lemma collapsedPartB_inter_partB_subset (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (p : Fin 4 × Fin q) (i : Fin z) : T.collapsedPartB p ∩ T.partB i ⊆ T.subB i p.2 :=
  collapsedPart_inter_subset T.pairwise_disjoint_partB T.subB_subset_partB p i

lemma filter_of_nonempty_collapsedPartA_inter (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (p : Fin 4 × Fin q) (i : Fin z) (hne : (T.collapsedPartA p ∩ T.partA i).Nonempty) :
    collapseFilter p.1 T.indexSet i :=
  collapseFilter_of_nonempty_inter T.pairwise_disjoint_partA T.subA_subset_partA p i hne

lemma filter_of_nonempty_collapsedPartB_inter (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (p : Fin 4 × Fin q) (i : Fin z) (hne : (T.collapsedPartB p ∩ T.partB i).Nonempty) :
    collapseFilter p.1 T.indexSet i :=
  collapseFilter_of_nonempty_inter T.pairwise_disjoint_partB T.subB_subset_partB p i hne

/-- The $4q$ collapsed top parts $A'_{c,g}$ are pairwise disjoint. -/
theorem pairwise_disjoint_collapsedPartA (T : RefinedJoinTemplate G z n' m' m'' k q d) :
    Pairwise (fun p₁ p₂ : Fin 4 × Fin q ↦ Disjoint (T.collapsedPartA p₁) (T.collapsedPartA p₂)) :=
  pairwise_disjoint_collapsedPart T.pairwise_disjoint_partA T.subA_subset_partA
    T.pairwise_disjoint_subA

/-- The $4q$ collapsed top parts $A'_{c,g}$ cover $A$. -/
theorem iUnion_collapsedPartA (T : RefinedJoinTemplate G z n' m' m'' k q d) :
    (⋃ p : Fin 4 × Fin q, T.collapsedPartA p) = Set.univ :=
  iUnion_collapsedPart T.iUnion_partA T.iUnion_subA

/-- The $4q$ collapsed bottom parts $B'_{c,h}$ are pairwise disjoint. -/
theorem pairwise_disjoint_collapsedPartB (T : RefinedJoinTemplate G z n' m' m'' k q d) :
    Pairwise (fun p₁ p₂ : Fin 4 × Fin q ↦ Disjoint (T.collapsedPartB p₁) (T.collapsedPartB p₂)) :=
  pairwise_disjoint_collapsedPart T.pairwise_disjoint_partB T.subB_subset_partB
    T.pairwise_disjoint_subB

/-- The $4q$ collapsed bottom parts $B'_{c,h}$ cover $B$. -/
theorem iUnion_collapsedPartB (T : RefinedJoinTemplate G z n' m' m'' k q d) :
    (⋃ p : Fin 4 × Fin q, T.collapsedPartB p) = Set.univ :=
  iUnion_collapsedPart T.iUnion_partB T.iUnion_subB

/-- When $p_A$ and $p_B$ have the same parity, $G[A'_{p_A}, B'_{p_B}]$ is
$(n' - 1)\varUpsilon_{k + 2d}$-free (for $n' \ge 3$ and $k \ge 1$). -/
theorem isInducedSubgraphFree_collapsedPart_of_same_parity [Finite A]
    (T : RefinedJoinTemplate G z n' m' m'' k q d) (hn' : 3 ≤ n') (hk : 1 ≤ k)
    {pA pB : Fin 4 × Fin q} (hpar : collapseParity pA.1 = collapseParity pB.1) :
    (G.induce (T.collapsedPartA pA) (T.collapsedPartB pB)).IsInducedSubgraphFree
      (nUpsilon (n' - 1) (k + 2 * d)) := by
  rw [← isInducedSubgraphFree_swap_iff, nUpsilon_swap, ← induce_swap]
  refine isInducedSubgraphFree_nLambda_induce_of_bag_decomposition (by omega) hk T.partB
    (fun j ↦ ⋃ (l : Fin z) (_ : l.val + 2 ≤ j.val), T.partA l) T.partA
    (fun j ↦ ⋃ (l : Fin z) (_ : j.val < l.val), T.partA l)
    (fun b _ ↦ T.iUnion_partB.symm ▸ Set.mem_univ b)
    (fun j hj_ne a ha ↦ ?_) (fun j₁ j₂ hj_lt hj₁_ne hj₂_ne ↦ Or.inl (fun a ha ↦ ?_))
    (fun j b _ hbj ↦ T.bot_dJoined j b hbj) (fun j b _ hbj ↦ T.bot_dCoJoined j b hbj)
    (fun j ↦ ?_)
  · have hj_filt := T.filter_of_nonempty_collapsedPartB_inter pB j hj_ne
    rcases (mem_collapsedPartA T pA a).mp ha with ⟨l, hl_filt, hal⟩
    have hal_part : a ∈ T.partA l := T.subA_subset_partA l pA.2 hal
    have h_mod : l.val % 2 = j.val % 2 := by rw [hl_filt.1, hj_filt.1, hpar]
    by_cases hlt : l.val < j.val
    · exact Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_iUnion₂.mpr ⟨l, by omega, hal_part⟩))
    · by_cases heq : l = j
      · subst heq; exact Set.mem_union_left _ (Set.mem_union_right _ hal_part)
      · have : l.val ≠ j.val := fun h ↦ heq (Fin.ext h)
        exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hal_part⟩)
  · have h_mod₁₂ : j₁.val % 2 = j₂.val % 2 := by
      rw [(T.filter_of_nonempty_collapsedPartB_inter pB j₁ hj₁_ne).1,
        (T.filter_of_nonempty_collapsedPartB_inter pB j₂ hj₂_ne).1]
    have hj_lt_val : j₁.val < j₂.val := hj_lt
    rcases (mem_collapsedPartA T pA a).mp ha with ⟨l, _, hal⟩
    have hal_part : a ∈ T.partA l := T.subA_subset_partA l pA.2 hal
    by_cases hle : l.val ≤ j₁.val
    · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hal_part⟩)
    · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hal_part⟩)
  · have h_diag :
        (G.swap.induce (T.subB j pB.2) (T.subA j pA.2)).IsInducedSubgraphFree
          (nLambda (n' - 1) k) := by
      rw [induce_swap, ← nUpsilon_swap, isInducedSubgraphFree_swap_iff]
      exact T.isInducedSubgraphFree_diag j pA.2 pB.2
    exact h_diag.induce_mono (T.collapsedPartB_inter_partB_subset pB j)
      (T.collapsedPartA_inter_partA_subset pA j)

/-- When $p_A$ and $p_B$ have opposite parities and $p_A$ selects indices in $I$,
$G[A'_{p_A}, B'_{p_B}]$ is $\overline{(m' - 1)\varUpsilon_{k + 2d}}^{\mathrm{bip}}$-free (for
$m' \ge 3$ and $k \ge 1$). -/
theorem isInducedSubgraphFree_collapsedPart_of_diff_parity_mem [Finite A]
    (T : RefinedJoinTemplate G z n' m' m'' k q d) (hm' : 3 ≤ m') (hk : 1 ≤ k)
    {pA pB : Fin 4 × Fin q} (hpar : collapseParity pA.1 ≠ collapseParity pB.1)
    (hmem : pA.1.val % 2 = 0) :
    (G.induce (T.collapsedPartA pA) (T.collapsedPartB pB)).IsInducedSubgraphFree
      (nUpsilon (m' - 1) (k + 2 * d)).compl := by
  rw [← isInducedSubgraphFree_swap_iff, swap_compl, nUpsilon_swap, ← induce_swap,
    ← isInducedSubgraphFree_compl_iff, compl_compl, ← induce_compl, ← swap_compl]
  refine isInducedSubgraphFree_nLambda_induce_of_bag_decomposition (by omega) hk T.partB
    (fun j ↦ ⋃ (l : Fin z) (_ : j.val < l.val), T.partA l)
    (fun j ↦ ⋃ (l : Fin z) (_ : j.val = l.val + 1), T.partA l)
    (fun j ↦ ⋃ (l : Fin z) (_ : l.val + 2 ≤ j.val), T.partA l)
    (fun b _ ↦ T.iUnion_partB.symm ▸ Set.mem_univ b)
    (fun j hj_ne a ha ↦ ?_) (fun j₁ j₂ hj_lt hj₁_ne _ ↦ Or.inr (fun a ha ↦ ?_))
    (fun j b _ hbj ↦ (isBotDJoined_compl_iff G d _ _).mpr (T.bot_dCoJoined j) b hbj)
    (fun j b _ hbj ↦ (isBotDCoJoined_compl_iff G d _ _).mpr (T.bot_dJoined j) b hbj)
    (fun j ↦ ?_)
  · have hj_filt := T.filter_of_nonempty_collapsedPartB_inter pB j hj_ne
    rcases (mem_collapsedPartA T pA a).mp ha with ⟨l, hl_filt, hal⟩
    have hal_part : a ∈ T.partA l := T.subA_subset_partA l pA.2 hal
    have h_mod_ne : l.val % 2 ≠ j.val % 2 := by rw [hl_filt.1, hj_filt.1]; exact hpar
    by_cases hgt : j.val < l.val
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨l, hgt, hal_part⟩))
    · by_cases heq1 : j.val = l.val + 1
      · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, heq1, hal_part⟩))
      · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hal_part⟩)
  · have hj₁_filt := T.filter_of_nonempty_collapsedPartB_inter pB j₁ hj₁_ne
    have hj_lt_val : j₁.val < j₂.val := hj_lt
    rcases (mem_collapsedPartA T pA a).mp ha with ⟨l, hl_filt, hal⟩
    have hal_part : a ∈ T.partA l := T.subA_subset_partA l pA.2 hal
    have h_mod_ne : l.val % 2 ≠ j₁.val % 2 := by rw [hl_filt.1, hj₁_filt.1]; exact hpar
    by_cases hgt : j₁.val < l.val
    · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨l, hgt, hal_part⟩)
    · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hal_part⟩)
  · by_cases hj0 : j.val = 0
    · refine isInducedSubgraphFree_nLambda_induce_of_empty_right (by omega) hk _ ?_
      ext a; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
        not_and]; rintro _ ⟨l, hl_eq, _⟩; omega
    · let i : Fin z := ⟨j.val - 1, by omega⟩
      have hji : j.val = i.val + 1 := by dsimp [i]; omega
      have h_mid_eq : (⋃ (l : Fin z) (_ : j.val = l.val + 1), T.partA l) = T.partA i := by
        ext a; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨l, hl, hal⟩ ↦ (show l = i from Fin.ext (by dsimp [i]; omega)) ▸ hal,
          fun hai ↦ ⟨i, hji, hai⟩⟩
      rw [h_mid_eq]
      by_cases hi_mem : i ∈ T.indexSet
      · have h_sup : (G.compl.swap.induce (T.subB j pB.2) (T.subA i pA.2)).IsInducedSubgraphFree
            (nLambda (m' - 1) k) := by
          rw [swap_compl, induce_compl, ← isInducedSubgraphFree_compl_iff, compl_compl,
            induce_swap, ← nUpsilon_swap, ← swap_compl, isInducedSubgraphFree_swap_iff]
          exact T.isInducedSubgraphFree_superdiag_mem i j hji hi_mem pA.2 pB.2
        exact h_sup.induce_mono (T.collapsedPartB_inter_partB_subset pB j)
          (T.collapsedPartA_inter_partA_subset pA i)
      · refine isInducedSubgraphFree_nLambda_induce_of_empty_right (by omega) hk _ ?_
        rw [Set.eq_empty_iff_forall_notMem]; intro a ha
        have hi_filt := (T.filter_of_nonempty_collapsedPartA_inter pA i ⟨a, ha⟩).2
        simp only [collapseMemFilter, hmem, ↓reduceIte] at hi_filt; exact hi_mem hi_filt

/-- When $p_A$ and $p_B$ have opposite parities and $p_A$ selects indices outside $I$,
$G[A'_{p_A}, B'_{p_B}]$ is $\overline{(m'' - 1)\Lambda_{k + 2d}}^{\mathrm{bip}}$-free (for
$m'' \ge 3$ and $k \ge 1$). -/
theorem isInducedSubgraphFree_collapsedPart_of_diff_parity_notMem [Finite B]
    (T : RefinedJoinTemplate G z n' m' m'' k q d) (hm'' : 3 ≤ m'') (hk : 1 ≤ k)
    {pA pB : Fin 4 × Fin q} (hpar : collapseParity pA.1 ≠ collapseParity pB.1)
    (hmem : pA.1.val % 2 ≠ 0) :
    (G.induce (T.collapsedPartA pA) (T.collapsedPartB pB)).IsInducedSubgraphFree
      (nLambda (m'' - 1) (k + 2 * d)).compl := by
  rw [← isInducedSubgraphFree_compl_iff, compl_compl, ← induce_compl]
  refine isInducedSubgraphFree_nLambda_induce_of_bag_decomposition (by omega) hk T.partA
    (fun i ↦ ⋃ (l : Fin z) (_ : l.val < i.val), T.partB l)
    (fun i ↦ ⋃ (l : Fin z) (_ : l.val = i.val + 1), T.partB l)
    (fun i ↦ ⋃ (l : Fin z) (_ : i.val + 2 ≤ l.val), T.partB l)
    (fun a _ ↦ T.iUnion_partA.symm ▸ Set.mem_univ a)
    (fun i hi_ne b hb ↦ ?_) (fun i₁ i₂ hi_lt _ hi₂_ne ↦ Or.inl (fun b hb ↦ ?_))
    (fun i a _ hai ↦ (isTopDJoined_compl_iff G d _ _).mpr (T.top_dCoJoined i) a hai)
    (fun i a _ hai ↦ (isTopDCoJoined_compl_iff G d _ _).mpr (T.top_dJoined i) a hai)
    (fun i ↦ ?_)
  · have hi_filt := T.filter_of_nonempty_collapsedPartA_inter pA i hi_ne
    rcases (mem_collapsedPartB T pB b).mp hb with ⟨l, hl_filt, hbl⟩
    have hbl_part : b ∈ T.partB l := T.subB_subset_partB l pB.2 hbl
    have h_mod_ne : i.val % 2 ≠ l.val % 2 := by rw [hi_filt.1, hl_filt.1]; exact hpar
    by_cases hlt : l.val < i.val
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨l, hlt, hbl_part⟩))
    · by_cases heq1 : l.val = i.val + 1
      · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, heq1, hbl_part⟩))
      · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hbl_part⟩)
  · have hi₂_filt := T.filter_of_nonempty_collapsedPartA_inter pA i₂ hi₂_ne
    have hi_lt_val : i₁.val < i₂.val := hi_lt
    rcases (mem_collapsedPartB T pB b).mp hb with ⟨l, hl_filt, hbl⟩
    have hbl_part : b ∈ T.partB l := T.subB_subset_partB l pB.2 hbl
    have h_mod_ne : i₂.val % 2 ≠ l.val % 2 := by rw [hi₂_filt.1, hl_filt.1]; exact hpar
    by_cases hlt : l.val < i₂.val
    · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨l, hlt, hbl_part⟩)
    · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨l, by omega, hbl_part⟩)
  · by_cases hi_last : i.val + 1 < z
    · let j : Fin z := ⟨i.val + 1, hi_last⟩
      have h_mid_eq : (⋃ (l : Fin z) (_ : l.val = i.val + 1), T.partB l) = T.partB j := by
        ext b; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨l, hl, hbl⟩ ↦ (show l = j from Fin.ext hl) ▸ hbl, fun hbj ↦ ⟨j, rfl, hbj⟩⟩
      rw [h_mid_eq]
      by_cases hi_mem : i ∈ T.indexSet
      · rintro ⟨f⟩
        have h_ne : (T.collapsedPartA pA ∩ T.partA i).Nonempty :=
          ⟨(f.topEmbedding (⟨0, by omega⟩, ())).val, (f.topEmbedding (⟨0, by omega⟩, ())).property⟩
        have hi_filt := (T.filter_of_nonempty_collapsedPartA_inter pA i h_ne).2
        simp only [collapseMemFilter, hmem, ↓reduceIte] at hi_filt; exact hi_filt hi_mem
      · have h_sup : (G.compl.induce (T.subA i pA.2) (T.subB j pB.2)).IsInducedSubgraphFree
            (nLambda (m'' - 1) k) := by
          rw [induce_compl, ← isInducedSubgraphFree_compl_iff, compl_compl]
          exact T.isInducedSubgraphFree_superdiag_notMem i j rfl hi_mem pA.2 pB.2
        exact h_sup.induce_mono (T.collapsedPartA_inter_partA_subset pA i)
          (T.collapsedPartB_inter_partB_subset pB j)
    · refine isInducedSubgraphFree_nLambda_induce_of_empty_right (by omega) hk _ ?_
      ext b; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
        not_and]; rintro _ ⟨l, hl_eq, _⟩; have hl_lt : l.val < z := l.isLt; omega

/-- For any finite bipartite graph $G = (A, B, \mathcal{E})$ equipped with a refined
$(n', m', m'', k, q, d)$-join template $T$ with $n', m', m'' \ge 3$ and $k \ge 1$, every pair of
collapsed parts $(A'_{p_A}, B'_{p_B})$ induces a subgraph that is
$(n' - 1)\varUpsilon_{k + 2d}$-free,
$\overline{(m' - 1)\varUpsilon_{k + 2d}}^{\mathrm{bip}}$-free, or
$\overline{(m'' - 1)\Lambda_{k + 2d}}^{\mathrm{bip}}$-free. -/
theorem isInducedSubgraphFree_collapsedPart [Finite A] [Finite B]
    (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k) (pA pB : Fin 4 × Fin q) :
    (G.induce (T.collapsedPartA pA) (T.collapsedPartB pB)).IsInducedSubgraphFree
        (nUpsilon (n' - 1) (k + 2 * d)) ∨
      (G.induce (T.collapsedPartA pA) (T.collapsedPartB pB)).IsInducedSubgraphFree
        (nUpsilon (m' - 1) (k + 2 * d)).compl ∨
      (G.induce (T.collapsedPartA pA) (T.collapsedPartB pB)).IsInducedSubgraphFree
        (nLambda (m'' - 1) (k + 2 * d)).compl := by
  by_cases hpar : collapseParity pA.1 = collapseParity pB.1
  · exact Or.inl (T.isInducedSubgraphFree_collapsedPart_of_same_parity hn' hk hpar)
  · by_cases hmem : pA.1.val % 2 = 0
    · exact Or.inr (Or.inl (T.isInducedSubgraphFree_collapsedPart_of_diff_parity_mem hm' hk hpar
        hmem))
    · exact Or.inr (Or.inr (T.isInducedSubgraphFree_collapsedPart_of_diff_parity_notMem hm'' hk
        hpar hmem))

/-- If a finite bipartite graph $G = (A, B, \mathcal{E})$ admits a refined
$(n', m', m'', k, q, d)$-join template with $n', m', m'' \ge 3$ and $k \ge 1$, then $A$ and $B$
each partition into $4q$ parts indexed by `Fin (4 * q)` such that every induced bipartite graph
between a top part and a bottom part is $(n' - 1)\varUpsilon_{k + 2d}$-free,
$\overline{(m' - 1)\varUpsilon_{k + 2d}}^{\mathrm{bip}}$-free, or
$\overline{(m'' - 1)\Lambda_{k + 2d}}^{\mathrm{bip}}$-free. -/
theorem exists_partition_four_mul [Finite A] [Finite B]
    (T : RefinedJoinTemplate G z n' m' m'' k q d)
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k) :
    ∃ (partA' : Fin (4 * q) → Set A) (partB' : Fin (4 * q) → Set B),
      Pairwise (fun u v ↦ Disjoint (partA' u) (partA' v)) ∧
      (⋃ u : Fin (4 * q), partA' u) = Set.univ ∧
      Pairwise (fun u v ↦ Disjoint (partB' u) (partB' v)) ∧
      (⋃ v : Fin (4 * q), partB' v) = Set.univ ∧
      ∀ u v : Fin (4 * q),
        (G.induce (partA' u) (partB' v)).IsInducedSubgraphFree
            (nUpsilon (n' - 1) (k + 2 * d)) ∨
          (G.induce (partA' u) (partB' v)).IsInducedSubgraphFree
            (nUpsilon (m' - 1) (k + 2 * d)).compl ∨
          (G.induce (partA' u) (partB' v)).IsInducedSubgraphFree
            (nLambda (m'' - 1) (k + 2 * d)).compl := by
  let e : Fin (4 * q) ≃ Fin 4 × Fin q := finProdFinEquiv.symm
  refine ⟨fun u ↦ T.collapsedPartA (e u), fun v ↦ T.collapsedPartB (e v),
    fun u v huv ↦ T.pairwise_disjoint_collapsedPartA (e.injective.ne huv),
    by rw [e.surjective.iUnion_comp]; exact T.iUnion_collapsedPartA,
    fun u v huv ↦ T.pairwise_disjoint_collapsedPartB (e.injective.ne huv),
    by rw [e.surjective.iUnion_comp]; exact T.iUnion_collapsedPartB,
    fun u v ↦ T.isInducedSubgraphFree_collapsedPart hn' hm' hm'' hk (e u) (e v)⟩

end RefinedJoinTemplate

end TemplateCollapse

section WitnessesAndSharpness

variable {A B : Type*} {G : BipartiteGraph A B}

/-- Non-vacuity and non-tautology witness for `PaperLib.BipartiteGraph.IsDJoin` and
`PaperLib.BipartiteGraph.IsDCoJoin` on `Fin 2`. -/
private theorem exists_isDJoin_and_not_isDJoin :
    IsDJoin (completeGraph (Fin 2) (Fin 2)) 0 Set.univ Set.univ ∧
      ¬ IsDJoin (emptyGraph (Fin 2) (Fin 2)) 0 Set.univ Set.univ ∧
      IsDCoJoin (emptyGraph (Fin 2) (Fin 2)) 0 Set.univ Set.univ ∧
      ¬ IsDCoJoin (completeGraph (Fin 2) (Fin 2)) 0 Set.univ Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isDJoin_zero_iff]; exact fun _ _ _ _ ↦ completeGraph_adj _ _
  · rw [isDJoin_zero_iff]; exact fun h ↦ not_emptyGraph_adj (0 : Fin 2) 0 (h 0 trivial 0 trivial)
  · rw [isDCoJoin_zero_iff]; exact fun _ _ _ _ ↦ not_emptyGraph_adj _ _
  · rw [isDCoJoin_zero_iff]; exact fun h ↦ h 0 trivial 0 trivial (completeGraph_adj _ _)

/-- The strict half-graph on `Fin 5` with `Adj i j ↔ i.1 < j.1`, serving as a threshold-sharpness
witness for $3 \le n', m', m''$ in
`PaperLib.BipartiteGraph.RefinedJoinTemplate.exists_partition_four_mul`. -/
private def halfGraphFin5 : BipartiteGraph (Fin 5) (Fin 5) := ofAdj (fun i j ↦ i.val < j.val)

private lemma halfGraphFin5_adj (i j : Fin 5) : halfGraphFin5.Adj i j ↔ i.val < j.val :=
  Iff.rfl

private lemma not_isInducedSubgraphFree_nUpsilon_one_one_of_adj {A' : Set A} {B' : Set B}
    {a : A} {b : B} (ha : a ∈ A') (hb : b ∈ B') (hadj : G.Adj a b) :
    ¬ (G.induce A' B').IsInducedSubgraphFree (nUpsilon 1 1) :=
  not_isInducedSubgraphFree_of_embedding
    ⟨⟨fun _ ↦ ⟨a, ha⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     ⟨fun _ ↦ ⟨b, hb⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     by intro p q; simp only [induce_adj, nUpsilon_adj]
        exact iff_of_true hadj (Subsingleton.elim p.1 q.1)⟩

private lemma not_isInducedSubgraphFree_compl_one_one_of_not_adj {A' : Set A} {B' : Set B}
    {a : A} {b : B} (ha : a ∈ A') (hb : b ∈ B') (hnot_adj : ¬ G.Adj a b) :
    ¬ (G.induce A' B').IsInducedSubgraphFree (nUpsilon 1 1).compl ∧
      ¬ (G.induce A' B').IsInducedSubgraphFree (nLambda 1 1).compl :=
  ⟨by rw [← isInducedSubgraphFree_compl_iff, compl_compl, ← induce_compl]
      exact not_isInducedSubgraphFree_nUpsilon_one_one_of_adj (G := G.compl) ha hb hnot_adj,
   not_isInducedSubgraphFree_of_embedding
    ⟨⟨fun _ ↦ ⟨a, ha⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     ⟨fun _ ↦ ⟨b, hb⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     by intro p q; simp only [induce_adj, compl_adj, nLambda_adj]
        exact iff_of_false hnot_adj (not_not.mpr (Subsingleton.elim p.1 q.1))⟩⟩

private lemma halfGraphFin5_ncard_zero_of_empty {S : Set (Fin 5)} (h : ∀ x ∈ S, False) :
    S.ncard ≤ 0 := by rw [Set.eq_empty_iff_forall_notMem.mpr h, Set.ncard_empty]

/-- Canonical refined $(2, 2, 2, 1, 1, 0)$-join template of length $5$ on `halfGraphFin5` with
singleton bags $A_i = \{i\}$ and $B_j = \{j\}$. -/
private def halfGraphFin5RefinedTemplate :
    RefinedJoinTemplate halfGraphFin5 5 2 2 2 1 1 0 where
  partA i := {i}
  partB j := {j}
  pairwise_disjoint_partA _ _ hne := Set.disjoint_singleton.mpr hne
  iUnion_partA := by ext a; simp
  pairwise_disjoint_partB _ _ hne := Set.disjoint_singleton.mpr hne
  iUnion_partB := by ext b; simp
  top_dJoined i a ha := halfGraphFin5_ncard_zero_of_empty fun b hb ↦ by
    rw [Set.mem_singleton_iff.mp ha] at hb
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      mem_topNeighborSet, halfGraphFin5_adj] at hb; rcases hb with ⟨⟨l, hl, rfl⟩, hnot⟩; omega
  bot_dJoined j b hb := halfGraphFin5_ncard_zero_of_empty fun a ha ↦ by
    rw [Set.mem_singleton_iff.mp hb] at ha
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      topNeighborSet_swap, mem_botNeighborSet, halfGraphFin5_adj] at ha
    rcases ha with ⟨⟨l, hl, rfl⟩, hnot⟩; omega
  top_dCoJoined i a ha := halfGraphFin5_ncard_zero_of_empty fun b hb ↦ by
    rw [Set.mem_singleton_iff.mp ha] at hb
    simp only [Set.mem_inter_iff, mem_topNeighborSet, halfGraphFin5_adj, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at hb; rcases hb with ⟨hlt, l, hl, rfl⟩; omega
  bot_dCoJoined j b hb := halfGraphFin5_ncard_zero_of_empty fun a ha ↦ by
    rw [Set.mem_singleton_iff.mp hb] at ha
    simp only [Set.mem_inter_iff, topNeighborSet_swap, mem_botNeighborSet, halfGraphFin5_adj,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at ha
    rcases ha with ⟨hlt, l, hl, rfl⟩; omega
  indexSet := Set.univ
  subA i _ := {i}
  subB j _ := {j}
  pairwise_disjoint_subA _ _ _ hne := (hne (Subsingleton.elim _ _)).elim
  iUnion_subA i := by ext a; simp
  pairwise_disjoint_subB _ _ _ hne := (hne (Subsingleton.elim _ _)).elim
  iUnion_subB j := by ext b; simp
  isInducedSubgraphFree_diag i _ _ := fun ⟨f⟩ ↦ by
    have hadj := (f.map_rel_iff (a := (0, 0)) (b := (0, ()))).mpr (by simp [nUpsilon_adj])
    have ha := Set.mem_singleton_iff.mp (f.topEmbedding (0, 0)).property
    have hb := Set.mem_singleton_iff.mp (f.botEmbedding (0, ())).property
    simp only [induce_adj, ha, hb, halfGraphFin5_adj] at hadj; omega
  isInducedSubgraphFree_superdiag_mem i j hji _ _ _ := fun ⟨f⟩ ↦ by
    have ha := Set.mem_singleton_iff.mp (f.topEmbedding (0, 0)).property
    have hb := Set.mem_singleton_iff.mp (f.botEmbedding (0, ())).property
    have hadj : (halfGraphFin5.induce {i} {j}).Adj (f.topEmbedding (0, 0))
        (f.botEmbedding (0, ())) := by simp only [induce_adj, ha, hb, halfGraphFin5_adj]; omega
    have hfalse := (f.map_rel_iff (a := (0, 0)) (b := (0, ()))).mp hadj
    simp only [compl_adj, nUpsilon_adj, not_true_eq_false] at hfalse
  isInducedSubgraphFree_superdiag_notMem _ _ _ hi := (hi (Set.mem_univ _)).elim

/-- Parameter-threshold sharpness theorem for
`PaperLib.BipartiteGraph.RefinedJoinTemplate.exists_partition_four_mul`:
the thresholds $3 \le n'$, $3 \le m'$, $3 \le m''$ cannot be relaxed to $n', m', m'' \le 2$, as
witnessed by the strict half-graph on `Fin 5` at $n' = m' = m'' = 2$, $k = 1$, $q = 1$, $d = 0$.
-/
theorem exists_not_partition_four_mul_of_le_two :
    ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (G : BipartiteGraph A B)
      (z n' m' m'' k q d : ℕ),
      n' ≤ 2 ∧ m' ≤ 2 ∧ m'' ≤ 2 ∧ 1 ≤ k ∧
      Nonempty (RefinedJoinTemplate G z n' m' m'' k q d) ∧
      ¬ ∃ (partA' : Fin (4 * q) → Set A) (partB' : Fin (4 * q) → Set B),
        Pairwise (fun u v ↦ Disjoint (partA' u) (partA' v)) ∧
        (⋃ u : Fin (4 * q), partA' u) = Set.univ ∧
        Pairwise (fun u v ↦ Disjoint (partB' u) (partB' v)) ∧
        (⋃ v : Fin (4 * q), partB' v) = Set.univ ∧
        ∀ u v : Fin (4 * q),
          (G.induce (partA' u) (partB' v)).IsInducedSubgraphFree
              (nUpsilon (n' - 1) (k + 2 * d)) ∨
            (G.induce (partA' u) (partB' v)).IsInducedSubgraphFree
              (nUpsilon (m' - 1) (k + 2 * d)).compl ∨
            (G.induce (partA' u) (partB' v)).IsInducedSubgraphFree
              (nLambda (m'' - 1) (k + 2 * d)).compl := by
  refine ⟨Fin 5, Fin 5, inferInstance, inferInstance, halfGraphFin5, 5, 2, 2, 2, 1, 1, 0,
    le_rfl, le_rfl, le_rfl, le_rfl, ⟨halfGraphFin5RefinedTemplate⟩, ?_⟩
  rintro ⟨partA', partB', _, hcovA, _, hcovB, hfree⟩
  choose fA hfA using fun a : Fin 5 ↦ Set.mem_iUnion.mp (hcovA.symm ▸ Set.mem_univ a)
  have hnot_inj : ¬ Function.Injective fA := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective fA hinj; simp at hle
  rcases Function.not_injective_iff.mp hnot_inj with ⟨a₁, a₂, hfa, hne⟩
  have h_bad : ∀ {x₁ x₂ b : Fin 5} {u v : Fin (4 * 1)}, x₁ ∈ partA' u → x₂ ∈ partA' u →
      b ∈ partB' v → halfGraphFin5.Adj x₁ b → ¬ halfGraphFin5.Adj x₂ b → False := by
    intro x₁ x₂ b u v hx₁ hx₂ hb hadj hnot
    rcases hfree u v with h1 | h2 | h3
    · exact not_isInducedSubgraphFree_nUpsilon_one_one_of_adj hx₁ hb hadj h1
    · exact (not_isInducedSubgraphFree_compl_one_one_of_not_adj hx₂ hb hnot).1 h2
    · exact (not_isInducedSubgraphFree_compl_one_one_of_not_adj hx₂ hb hnot).2 h3
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases Set.mem_iUnion.mp (hcovB.symm ▸ Set.mem_univ a₂) with ⟨v, hbv⟩
    exact h_bad (hfA a₁) (hfa ▸ hfA a₂) hbv hlt (Nat.lt_irrefl a₂.val)
  · rcases Set.mem_iUnion.mp (hcovB.symm ▸ Set.mem_univ a₁) with ⟨v, hbv⟩
    exact h_bad (hfa.symm ▸ hfA a₂) (hfA a₁) hbv hgt (Nat.lt_irrefl a₁.val)

end WitnessesAndSharpness

end PaperLib.BipartiteGraph
