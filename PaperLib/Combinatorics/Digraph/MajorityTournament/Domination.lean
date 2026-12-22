module

public import PaperLib.Combinatorics.Digraph.MajorityTournament.EpsilonNet
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament

import PaperLib.Optimization.GameTheory.ZeroSum

/-!
# Digraph Domination, Schütte Paradoxical Equivalence, and VC-Dimension Upper Bound

This module develops domination theory for directed graphs (`Digraph V`) and tournaments
(`Digraph.IsTournament`), linking Schütte's $k$-paradoxical property, von Neumann's minimax
theorem, and the Haussler–Welzl $\varepsilon$-net theorem:

1. **Closed neighborhoods (`PaperLib.Digraph.outClosedNeighborSet`,
   `PaperLib.Digraph.inClosedNeighborSet`, `PaperLib.Digraph.inClosedNeighborFinset`,
   `PaperLib.Digraph.inClosedNeighborFamily`)**: vertex closed out- and in-neighborhoods as sets,
   together with finite closed in-neighborhoods and their finite family
   $N^-[D] = \{N^-[v] \mid v \in V\}$ on `[Fintype V] [DecidableEq V]`.
2. **Directed domination (`PaperLib.Digraph.IsDominatingSet`,
   `PaperLib.Digraph.dominationNumber`)**: dominating sets (`∀ y ∉ S, ∃ x ∈ S, D.Adj x y`),
   monotonicity, subdigraph and isomorphism invariance, equivalence with hitting
   `PaperLib.Digraph.inClosedNeighborFamily D`, minimum dominating finsets, and basic bounds for
   `PaperLib.Digraph.dominationNumber`.
3. **Paradoxical–domination bridge
   (`PaperLib.Digraph.IsTournament.succ_le_dominationNumber_iff_isParadoxical`)**: in a finite
   tournament, $t + 1 \le \gamma(D)$ if and only if $D$ is $t$-paradoxical (whenever $t < |V|$).
4. **Fractional domination and VC-dimension bound
   (`PaperLib.Digraph.IsTournament.exists_fractionalDominating_half`,
   `PaperLib.Digraph.IsTournament.dominationNumber_le_of_vcDim_le`)**: von Neumann's minimax
   theorem on the closed in-neighborhood incidence matrix yields a probability weight $p$ putting
   mass at least $1 / 2$ on every $N^-[v]$, and the $\varepsilon = 1 / 2$ Haussler–Welzl
   hitting-set bound gives $\gamma(D) \le 64 \max(\mathrm{vcDim}(N^-[D]), 1)$.
5. **Concrete tournament witnesses (`PaperLib.Digraph.dominationNumber_ofLinearOrder`,
   `PaperLib.Digraph.dominationNumber_cycTournamentFinThree`)**: every finite nonempty transitive
   tournament has domination number `1`, whereas `cycTournamentFinThree` on `Fin 3` has domination
   number `2`.

## Main declarations

- `PaperLib.Digraph.outClosedNeighborSet`, `PaperLib.Digraph.inClosedNeighborSet`,
  `PaperLib.Digraph.inClosedNeighborFinset`, `PaperLib.Digraph.inClosedNeighborFamily`
- `PaperLib.Digraph.IsDominatingSet`,
  `PaperLib.Digraph.isDominatingSet_coe_iff_forall_inClosedNeighborFinset`,
  `PaperLib.Digraph.dominationNumber`,
  `PaperLib.Digraph.exists_isDominatingSet_card_eq_dominationNumber`,
  `PaperLib.Digraph.Iso.dominationNumber_eq`
- `PaperLib.Digraph.IsTournament.succ_le_dominationNumber_of_isParadoxical`,
  `PaperLib.Digraph.IsTournament.succ_le_dominationNumber_iff_isParadoxical`
- `PaperLib.Digraph.IsTournament.exists_fractionalDominating_half`,
  `PaperLib.Digraph.IsTournament.dominationNumber_le_of_vcDim_le`
- `PaperLib.Digraph.dominationNumber_ofLinearOrder`,
  `PaperLib.Digraph.dominationNumber_cycTournamentFinThree`

## References

- N. Alon, G. Brightwell, H. A. Kierstead, A. V. Kostochka, and P. Winkler, *Dominating sets in
  $k$-majority tournaments*, Journal of Combinatorial Theory, Series B (2005),
  https://doi.org/10.1016/j.jctb.2005.09.003.
- P. Erdős, *On a Problem in Graph Theory*, The Mathematical Gazette (1963),
  https://doi.org/10.2307/3613396.
- J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen (1928),
  https://doi.org/10.1007/bf01448847.
- D. Haussler and E. Welzl, *Epsilon-nets and simplex range queries*, Discrete & Computational
  Geometry (1987), https://doi.org/10.1007/bf02187876.
- J. W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston (1968).
- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, Chapman and Hall/CRC (2015),
  https://doi.org/10.1201/b19731.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2008),
  https://doi.org/10.1002/9780470277331.
* Jiangdong Ai, Xiangjie Yi, *The maximum domination number of $k$-majority tournaments*,
  arXiv:2607.23148 (2026) (source licensed under CC BY 4.0).
-/

open Digraph

public section

namespace PaperLib.Digraph

/-! ### 1. Closed neighborhoods in digraphs -/

section ClosedNeighborhoods

variable {V : Type*}

/-- The closed out-neighborhood $N^+[v] = \{v\} \cup N^+(v)$ of a vertex `v` in `D`. -/
@[expose] def outClosedNeighborSet (D : Digraph V) (v : V) : Set V := insert v (D.outNeighborSet v)

/-- Definitional unfolding of `PaperLib.Digraph.outClosedNeighborSet`. -/
theorem outClosedNeighborSet_def (D : Digraph V) (v : V) :
    outClosedNeighborSet D v = insert v (D.outNeighborSet v) :=
  rfl

/-- Membership characterization for `PaperLib.Digraph.outClosedNeighborSet`. -/
@[simp, grind =]
theorem mem_outClosedNeighborSet {D : Digraph V} {v w : V} :
    w ∈ outClosedNeighborSet D v ↔ w = v ∨ D.Adj v w :=
  Iff.rfl

/-- Every vertex belongs to its own closed out-neighborhood. -/
theorem self_mem_outClosedNeighborSet (D : Digraph V) (v : V) :
    v ∈ outClosedNeighborSet D v := by
  simp

/-- The closed in-neighborhood $N^-[v] = \{v\} \cup N^-(v)$ of a vertex `v` in `D`. -/
@[expose] def inClosedNeighborSet (D : Digraph V) (v : V) : Set V := insert v (D.inNeighborSet v)

/-- Definitional unfolding of `PaperLib.Digraph.inClosedNeighborSet`. -/
theorem inClosedNeighborSet_def (D : Digraph V) (v : V) :
    inClosedNeighborSet D v = insert v (D.inNeighborSet v) :=
  rfl

/-- Membership characterization for `PaperLib.Digraph.inClosedNeighborSet`. -/
@[simp, grind =]
theorem mem_inClosedNeighborSet {D : Digraph V} {u v : V} :
    u ∈ inClosedNeighborSet D v ↔ u = v ∨ D.Adj u v :=
  Iff.rfl

/-- Every vertex belongs to its own closed in-neighborhood. -/
theorem self_mem_inClosedNeighborSet (D : Digraph V) (v : V) :
    v ∈ inClosedNeighborSet D v := by
  simp

/-- The closed out-neighborhood of `v` in `D.reverse` equals its closed in-neighborhood in `D`. -/
@[simp]
theorem outClosedNeighborSet_reverse (D : Digraph V) (v : V) :
    outClosedNeighborSet D.reverse v = inClosedNeighborSet D v :=
  rfl

/-- The closed in-neighborhood of `v` in `D.reverse` equals its closed out-neighborhood in `D`. -/
@[simp]
theorem inClosedNeighborSet_reverse (D : Digraph V) (v : V) :
    inClosedNeighborSet D.reverse v = outClosedNeighborSet D v :=
  rfl

/-- The closed in-neighborhood $N^-[v]$ of a vertex `v` in `D` as a `Finset V`. -/
noncomputable def inClosedNeighborFinset [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    Finset V := by
  classical exact Finset.univ.filter fun u ↦ u = v ∨ D.Adj u v

/-- Definitional unfolding of `PaperLib.Digraph.inClosedNeighborFinset` under decidable adjacency.
-/
theorem inClosedNeighborFinset_def [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v : V) :
    inClosedNeighborFinset D v = Finset.univ.filter fun u ↦ u = v ∨ D.Adj u v := by
  ext u
  classical simp [inClosedNeighborFinset]

/-- Membership characterization for `PaperLib.Digraph.inClosedNeighborFinset`. -/
@[simp, grind =]
theorem mem_inClosedNeighborFinset [Fintype V] [DecidableEq V] {D : Digraph V} {v u : V} :
    u ∈ inClosedNeighborFinset D v ↔ u = v ∨ D.Adj u v := by
  classical simp [inClosedNeighborFinset]

/-- Coercing `inClosedNeighborFinset D v` to `Set V` yields `inClosedNeighborSet D v`. -/
@[simp, norm_cast]
theorem coe_inClosedNeighborFinset [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    (inClosedNeighborFinset D v : Set V) = inClosedNeighborSet D v := by
  ext u
  simp

/-- Every vertex belongs to its own closed in-neighborhood finset. -/
theorem self_mem_inClosedNeighborFinset [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    v ∈ inClosedNeighborFinset D v := by
  simp

/-- The finite set family $N^-[D] = \{N^-[v] \mid v \in V\}$ of closed in-neighborhoods of `D`.
-/
@[expose] noncomputable def inClosedNeighborFamily [Fintype V] [DecidableEq V] (D : Digraph V) :
    Finset (Finset V) :=
  Finset.univ.image (inClosedNeighborFinset D)

/-- Definitional unfolding of `PaperLib.Digraph.inClosedNeighborFamily`. -/
theorem inClosedNeighborFamily_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    inClosedNeighborFamily D = Finset.univ.image (inClosedNeighborFinset D) :=
  rfl

/-- Membership characterization for `PaperLib.Digraph.inClosedNeighborFamily`. -/
@[simp, grind =]
theorem mem_inClosedNeighborFamily [Fintype V] [DecidableEq V] {D : Digraph V}
    {A : Finset V} :
    A ∈ inClosedNeighborFamily D ↔ ∃ v : V, inClosedNeighborFinset D v = A := by
  simp [inClosedNeighborFamily]

end ClosedNeighborhoods

/-! ### 2. Directed dominating sets and domination number -/

section Domination

variable {V W : Type*}

/-- A set of vertices `S` is a **dominating set** of a digraph `D` if every vertex outside `S`
has an incoming arc from at least one vertex in `S`. -/
@[expose] def IsDominatingSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ y : V, y ∉ S → ∃ x ∈ S, D.Adj x y

/-- Definitional unfolding of `PaperLib.Digraph.IsDominatingSet`. -/
theorem isDominatingSet_def (D : Digraph V) (S : Set V) :
    IsDominatingSet D S = (∀ y : V, y ∉ S → ∃ x ∈ S, D.Adj x y) :=
  rfl

/-- Elementwise characterization of `PaperLib.Digraph.IsDominatingSet`. -/
@[grind =]
theorem isDominatingSet_iff {D : Digraph V} {S : Set V} :
    IsDominatingSet D S ↔ ∀ y : V, y ∉ S → ∃ x ∈ S, D.Adj x y :=
  Iff.rfl

/-- The full vertex set `Set.univ` dominates every digraph. -/
theorem isDominatingSet_univ (D : Digraph V) : IsDominatingSet D Set.univ :=
  fun _ hy ↦ absurd (Set.mem_univ _) hy

/-- The empty set dominates `D` if and only if the vertex type `V` is empty. -/
theorem isDominatingSet_empty_iff (D : Digraph V) : IsDominatingSet D ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun y ↦ let ⟨_, hx, _⟩ := h y (Set.notMem_empty y); hx⟩,
   fun _ y ↦ isEmptyElim y⟩

/-- Supersets of a dominating set are dominating. -/
theorem IsDominatingSet.mono {D : Digraph V} {S T : Set V} (hS : IsDominatingSet D S)
    (hST : S ⊆ T) : IsDominatingSet D T :=
  fun y hy ↦ let ⟨x, hx, hadj⟩ := hS y fun h ↦ hy (hST h); ⟨x, hST hx, hadj⟩

/-- Adding directed arcs preserves dominating sets. -/
theorem IsDominatingSet.of_le {D E : Digraph V} {S : Set V} (hS : IsDominatingSet D S)
    (hDE : D ≤ E) : IsDominatingSet E S :=
  fun y hy ↦ let ⟨x, hx, hadj⟩ := hS y hy; ⟨x, hx, hDE hadj⟩

/-- Digraph isomorphisms preserve and reflect dominating sets. -/
theorem Iso.isDominatingSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) : IsDominatingSet E (φ '' S) ↔ IsDominatingSet D S := by
  refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hadj⟩ :=
      h (φ y) fun ⟨x, hx, hxy⟩ ↦ hy (φ.injective hxy ▸ hx)
    exact ⟨x, hx, φ.map_rel_iff.mp hadj⟩
  · obtain ⟨x, hx, hadj⟩ :=
      h (φ.symm z) fun hmem ↦ hz ⟨φ.symm z, hmem, φ.apply_symm_apply z⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, (φ.apply_symm_apply z) ▸ φ.map_rel_iff.mpr hadj⟩

/-- Decidability of `IsDominatingSet D (S : Set V)` for a finset `S` on a finite decidable
digraph. -/
instance decidableIsDominatingSetCoe [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (S : Finset V) : Decidable (IsDominatingSet D (S : Set V)) :=
  decidable_of_iff' (∀ y : V, y ∉ S → ∃ x ∈ S, D.Adj x y) isDominatingSet_iff

/-- A finite vertex subset `S` dominates `D` if and only if it intersects every closed
in-neighborhood in `inClosedNeighborFamily D`. -/
theorem isDominatingSet_coe_iff_forall_inClosedNeighborFinset [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) :
    IsDominatingSet D (S : Set V) ↔
      ∀ A ∈ inClosedNeighborFamily D, (A ∩ S).Nonempty := by
  simp only [isDominatingSet_iff, Finset.mem_coe, mem_inClosedNeighborFamily,
    forall_exists_index, forall_apply_eq_imp_iff, Finset.Nonempty, Finset.mem_inter,
    mem_inClosedNeighborFinset]
  refine ⟨fun h v ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hv : v ∈ S
    · exact ⟨v, Or.inl rfl, hv⟩
    · obtain ⟨x, hx, hxv⟩ := h v hv
      exact ⟨x, Or.inr hxv, hx⟩
  · obtain ⟨x, rfl | hxy, hx⟩ := h y
    · exact absurd hx hy
    · exact ⟨x, hx, hxy⟩

/-- The **domination number** $\gamma(D)$ of a finite digraph `D`: the minimum cardinality of a
dominating finset in `D`. -/
noncomputable def dominationNumber [Fintype V] (D : Digraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, IsDominatingSet D (S : Set V) ∧ S.card = k}

/-- Unbounded `sInf` characterization of `PaperLib.Digraph.dominationNumber`. -/
theorem dominationNumber_def [Fintype V] (D : Digraph V) :
    dominationNumber D =
      sInf {k | ∃ S : Finset V, IsDominatingSet D (S : Set V) ∧ S.card = k} := by
  rw [dominationNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite digraph admits a dominating finset achieving its domination number. -/
theorem exists_isDominatingSet_card_eq_dominationNumber [Fintype V] (D : Digraph V) :
    ∃ S : Finset V, IsDominatingSet D (S : Set V) ∧ S.card = dominationNumber D := by
  rw [dominationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, IsDominatingSet D (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simpa using isDominatingSet_univ D, Finset.card_univ⟩

/-- The domination number of `D` is at most the cardinality of any dominating finset. -/
theorem dominationNumber_le_of_isDominatingSet [Fintype V] {D : Digraph V} {S : Finset V}
    (hS : IsDominatingSet D (S : Set V)) : dominationNumber D ≤ S.card := by
  rw [dominationNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The domination number of `D` is at most the number of vertices of `D`. -/
theorem dominationNumber_le_card [Fintype V] (D : Digraph V) :
    dominationNumber D ≤ Fintype.card V :=
  (dominationNumber_le_of_isDominatingSet (S := Finset.univ)
    (by simpa using isDominatingSet_univ D)).trans_eq Finset.card_univ

/-- Every finite nonempty digraph has domination number at least `1`. -/
theorem one_le_dominationNumber_of_nonempty [Fintype V] [Nonempty V] (D : Digraph V) :
    1 ≤ dominationNumber D := by
  obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_card_eq_dominationNumber D
  rw [← hcard]
  refine Nat.pos_of_ne_zero fun hc ↦ ?_
  rw [Finset.card_eq_zero.mp hc, Finset.coe_empty] at hS
  exact not_isEmpty_of_nonempty V ((isDominatingSet_empty_iff D).mp hS)

/-- Every digraph on an empty vertex type has domination number `0`. -/
@[simp]
theorem dominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) :
    dominationNumber D = 0 :=
  Nat.eq_zero_of_le_zero ((dominationNumber_le_card D).trans_eq Fintype.card_eq_zero)

/-- A finite digraph has domination number `0` if and only if its vertex type is empty. -/
@[grind =]
theorem dominationNumber_eq_zero_iff [Fintype V] (D : Digraph V) :
    dominationNumber D = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun hV ↦ dominationNumber_of_isEmpty D⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact hV
  · have h1 := @one_le_dominationNumber_of_nonempty V _ hV D
    omega

/-- Digraph isomorphisms preserve the domination number on finite vertex types. -/
theorem Iso.dominationNumber_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : dominationNumber D = dominationNumber E := by
  rw [dominationNumber_def, dominationNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map φ.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map φ.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (Iso.isDominatingSet_image_iff φ (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using
      (Iso.isDominatingSet_image_iff (D := E) (E := D) φ.symm (T : Set W)).mpr hT

end Domination

/-! ### 3. Schütte paradoxical equivalence and VC-dimension domination bound -/

section TournamentDomination

/-- In a finite tournament `D`, being `t`-paradoxical (for `t ≤ Fintype.card V`) forces the
domination number of `D` to be at least `t + 1`. -/
theorem IsTournament.succ_le_dominationNumber_of_isParadoxical {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {t : ℕ} (ht : t ≤ Fintype.card V)
    (hpar : D.IsParadoxical t) : t + 1 ≤ dominationNumber D := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_card_eq_dominationNumber D
  by_contra hlt
  push Not at hlt
  have hle_t : S.card ≤ t := by omega
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq (s := S) hle_t ht
  have hTdom : IsDominatingSet D (T : Set V) :=
    hS.mono (Finset.coe_subset.mpr hST)
  obtain ⟨w, hwT, hbeat⟩ := (isParadoxical_iff.mp hpar) T hTcard
  obtain ⟨u, huT, huw⟩ := hTdom w (Finset.mem_coe.not.mpr hwT)
  exact hD.isOriented.not_adj_symm huw (hbeat u huT)

/-- **Paradoxical–domination equivalence**: in a finite tournament `D` with `t < Fintype.card V`,
`t + 1 ≤ dominationNumber D` holds if and only if `D` is `t`-paradoxical. -/
theorem IsTournament.succ_le_dominationNumber_iff_isParadoxical {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {t : ℕ} (ht : t < Fintype.card V) :
    t + 1 ≤ dominationNumber D ↔ D.IsParadoxical t := by
  refine ⟨fun hdom ↦ ?_, IsTournament.succ_le_dominationNumber_of_isParadoxical hD ht.le⟩
  rw [isParadoxical_iff]
  intro S hScard
  have hnot_dom : ¬ IsDominatingSet D (S : Set V) := fun hS ↦ by
    have hle := dominationNumber_le_of_isDominatingSet hS
    omega
  rw [isDominatingSet_iff] at hnot_dom
  push Not at hnot_dom
  obtain ⟨w, hwS, hno⟩ := hnot_dom
  refine ⟨w, hwS, fun u huS ↦ ?_⟩
  have hne : w ≠ u := fun heq ↦ hwS (heq ▸ huS)
  exact (hD.adj_iff_not_adj hne).mpr (hno u huS)

/-- **Fractional domination upper bound `γ*(D) ≤ 2` for tournaments**: every finite nonempty
tournament `D` admits a probability distribution `p : Convexity.StdSimplex ℝ V` giving weight at
least `1 / 2` to every closed in-neighborhood `inClosedNeighborFinset D v`. -/
theorem IsTournament.exists_fractionalDominating_half {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : Digraph V} (hD : D.IsTournament) :
    ∃ p : Convexity.StdSimplex ℝ V,
      ∀ v : V, (1 / 2 : ℝ) ≤ ∑ u ∈ inClosedNeighborFinset D v, p.weights u := by
  classical
  let A : V → V → ℝ := fun v u ↦ if u = v ∨ D.Adj u v then 1 else 0
  have hA_nonneg : ∀ v u : V, 0 ≤ A v u := fun v u ↦ by
    dsimp only [A]; split_ifs <;> norm_num
  have hA_pair : ∀ v u : V, 1 ≤ A v u + A u v := fun v u ↦ by
    by_cases huv : u = v
    · subst huv; dsimp only [A]; simp
    · rcases hD.adj_or_adj huv with hadj | hadj
      · have h1 : A v u = 1 := by dsimp only [A]; simp [hadj]
        linarith [hA_nonneg u v]
      · have h2 : A u v = 1 := by dsimp only [A]; simp [hadj]
        linarith [hA_nonneg v u]
  have hdiag : ∀ p : Convexity.StdSimplex ℝ V,
      (1 / 2 : ℝ) ≤ GameTheory.matrixBilinearPayoff A p p := fun p ↦ by
    have hdouble :
        1 ≤ 2 * GameTheory.matrixBilinearPayoff A p p := by
      calc
        (1 : ℝ) = (∑ v : V, p.weights v) * (∑ u : V, p.weights u) := by
            rw [p.total_of_fintype, one_mul]
        _ = ∑ v : V, ∑ u : V, p.weights v * 1 * p.weights u := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ ≤ ∑ v : V, ∑ u : V, p.weights v * (A v u + A u v) * p.weights u := by
            refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hA_pair v u) (p.weights_nonneg v))
              (p.weights_nonneg u)
        _ = (∑ v : V, ∑ u : V, p.weights v * A v u * p.weights u) +
              (∑ v : V, ∑ u : V, p.weights v * A u v * p.weights u) := by
            simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        _ = 2 * GameTheory.matrixBilinearPayoff A p p := by
            rw [GameTheory.matrixBilinearPayoff_apply, two_mul]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  obtain ⟨p, q, hsaddle, -, -⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff A
  refine ⟨q, fun v ↦ ?_⟩
  have hlow : (1 / 2 : ℝ) ≤ GameTheory.matrixBilinearPayoff A p q :=
    (hdiag p).trans (hsaddle p (Set.mem_univ p) p (Set.mem_univ p))
  have hrow : GameTheory.matrixBilinearPayoff A p q ≤ ∑ u : V, A v u * q.weights u := by
    rw [← GameTheory.matrixBilinearPayoff_single_left A v q]
    exact hsaddle (Convexity.StdSimplex.single v) (Set.mem_univ _) q (Set.mem_univ _)
  have hsum_eq : ∑ u : V, A v u * q.weights u =
      ∑ u ∈ inClosedNeighborFinset D v, q.weights u := by
    calc
      ∑ u : V, A v u * q.weights u
          = ∑ u : V, if u ∈ inClosedNeighborFinset D v then q.weights u else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            dsimp only [A]
            by_cases hu : u ∈ inClosedNeighborFinset D v
            · have hu' : u = v ∨ D.Adj u v := mem_inClosedNeighborFinset.mp hu
              simp [hu, hu']
            · have hu' : ¬ (u = v ∨ D.Adj u v) :=
                (mem_inClosedNeighborFinset (D := D)).not.mp hu
              simp [hu, hu']
      _ = ∑ u ∈ inClosedNeighborFinset D v, q.weights u := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
  linarith

/-- **VC-dimension domination bound for tournaments**: if a finite tournament `D` has closed
in-neighborhood family of VC-dimension at most `d`, then
`dominationNumber D ≤ 64 * max d 1`. -/
theorem IsTournament.dominationNumber_le_of_vcDim_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) {d : ℕ}
    (hvc : (inClosedNeighborFamily D).vcDim ≤ d) :
    dominationNumber D ≤ 64 * max d 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [dominationNumber_of_isEmpty D]
    exact Nat.zero_le _
  · obtain ⟨p, hp⟩ := IsTournament.exists_fractionalDominating_half hD
    have hheavy : ∀ A ∈ inClosedNeighborFamily D, (1 / 2 : ℝ) ≤ ∑ u ∈ A, p.weights u := by
      intro A hA
      obtain ⟨v, rfl⟩ := mem_inClosedNeighborFamily.mp hA
      exact hp v
    obtain ⟨H, hHcard, hHhit⟩ :=
      PaperLib.Finset.exists_hittingSet_card_le_of_half_weight
        (inClosedNeighborFamily D) p hvc hheavy
    have hdom : IsDominatingSet D (H : Set V) :=
      (isDominatingSet_coe_iff_forall_inClosedNeighborFinset D H).mpr hHhit
    exact (dominationNumber_le_of_isDominatingSet hdom).trans hHcard

end TournamentDomination

/-! ### 4. Concrete tournament domination witnesses -/

section Witnesses

/-- Positive witness for `PaperLib.Digraph.IsDominatingSet`: on any nontrivial vertex type,
`Set.univ` is a nontrivial dominating set. -/
theorem exists_isDominatingSet_nontrivial {V : Type*} [Nontrivial V] (D : Digraph V) :
    ∃ S : Set V, S.Nontrivial ∧ IsDominatingSet D S :=
  ⟨Set.univ, let ⟨x, y, hxy⟩ := exists_pair_ne V; ⟨x, trivial, y, trivial, hxy⟩,
    isDominatingSet_univ D⟩

/-- Negative witness for `PaperLib.Digraph.IsDominatingSet`: `∅` never dominates a digraph on a
nontrivial vertex type. -/
theorem exists_not_isDominatingSet_nontrivial {V : Type*} [Nontrivial V] (D : Digraph V) :
    ∃ S : Set V, ¬ IsDominatingSet D S :=
  ⟨∅, fun h ↦ not_isEmpty_of_nonempty V ((isDominatingSet_empty_iff D).mp h)⟩

/-- Every finite nonempty transitive tournament `ofLinearOrder l` has domination number `1`. -/
theorem dominationNumber_ofLinearOrder {V : Type*} [Fintype V] [Nonempty V]
    (l : LinearOrder V) : dominationNumber (ofLinearOrder l) = 1 := by
  refine le_antisymm ?_ (one_le_dominationNumber_of_nonempty (ofLinearOrder l))
  obtain ⟨v₀, -, hv₀⟩ :=
    @Finset.exists_min_image V V l Finset.univ id Finset.univ_nonempty
  have hdom : IsDominatingSet (ofLinearOrder l) (({v₀} : Finset V) : Set V) := by
    intro y hy
    have hne : y ≠ v₀ := by simpa using hy
    refine ⟨v₀, by simp, (ofLinearOrder_adj l v₀ y).mpr ?_⟩
    exact @lt_of_le_of_ne V l.toPartialOrder v₀ y (hv₀ y (Finset.mem_univ y)) hne.symm
  exact (dominationNumber_le_of_isDominatingSet hdom).trans_eq (Finset.card_singleton v₀)

/-- The cyclic `3`-tournament `cycTournamentFinThree` on `Fin 3` has domination number `2`. -/
theorem dominationNumber_cycTournamentFinThree :
    dominationNumber cycTournamentFinThree = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom :
        IsDominatingSet cycTournamentFinThree (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      intro y hy
      fin_cases y
      · exact absurd (by simp) hy
      · exact absurd (by simp) hy
      · exact ⟨1, by simp, by decide⟩
    exact (dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · exact IsTournament.succ_le_dominationNumber_of_isParadoxical
      isTournament_cycTournamentFinThree (t := 1) (by decide)
      isParadoxical_one_cycTournamentFinThree

end Witnesses

end PaperLib.Digraph
