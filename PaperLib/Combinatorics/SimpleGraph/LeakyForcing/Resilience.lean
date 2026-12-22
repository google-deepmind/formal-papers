module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic
public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.Families
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.GrundyDomination.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Leaky Resilience, Minimum Leaky Forcing Sets, Disjoint Sums, and Induced Extensions

Reusable theory of $\ell$-resilience (Alameda, Kritschgau, Warnberg, and Young, *Discrete Applied
Mathematics* 306, 2022, 32–45), minimum $\ell$-leaky forcing sets, disjoint-sum additivity, and
full-complement induced-subgraph extensions on canonical `SimpleGraph` carriers under standard
Lean axioms:

1. **$\ell$-resilience (`PaperLib.SimpleGraph.IsLeakyResilient`)**: characterization via
   $Z_{(\ell)}(G) \le Z_{(0)}(G)$, simultaneous certificate theorems from matching lower and upper
   bounds, downward monotonicity in the leak parameter, isomorphism invariance, and exact
   benchmarks on edgeless graphs, cycles, paths, and complete graphs (including sharpness of
   $\ell + 2 \le |V|$ on $K_V$).
2. **Minimum $\ell$-leaky forcing sets (`PaperLib.SimpleGraph.IsMinimumLeakyForcingSet`)**:
   equivalence between cardinality minimality over all $\ell$-leaky forcing sets and attaining
   `PaperLib.SimpleGraph.leakyForcingNumber`, existence, isomorphism invariance, and specialization
   at $\ell = 0$ to `SimpleGraph.IsMinimumZeroForcingSet`.
3. **Disjoint-sum factorization and additivity (`G ⊕g H`)**: exact factorization of
   `PaperLib.SimpleGraph.leakyForcingClosure` across summands, componentwise characterization of
   `PaperLib.SimpleGraph.IsLeakyForcingSet`, additivity of
   `PaperLib.SimpleGraph.leakyForcingNumber` on finite summands, and the summand-wise
   characterization of `PaperLib.SimpleGraph.IsLeakyResilient`.
4. **Full-complement induced-subgraph extension (`G.induce U`)**: lifting an $\ell$-leaky forcing
   set from an induced subgraph `G.induce U` (or an isomorphic model `H₀`) by coloring all of `Uᶜ`,
   exact cardinality on finite graphs, and resulting upper bounds on
   `PaperLib.SimpleGraph.leakyForcingNumber`.

## Main definitions

- `PaperLib.SimpleGraph.IsLeakyResilient`: predicate stating $Z_{(\ell)}(G) = Z_{(0)}(G)$.
- `PaperLib.SimpleGraph.IsMinimumLeakyForcingSet`: predicate for an $\ell$-leaky forcing set of
  minimum `Set.ncard`.

## Main results

- **$\ell$-resilience**: `PaperLib.SimpleGraph.isLeakyResilient_zero`,
  `PaperLib.SimpleGraph.isLeakyResilient_iff_leakyForcingNumber_le`,
  `PaperLib.SimpleGraph.isLeakyResilient_of_isLeakyForcingSet`,
  `PaperLib.SimpleGraph.isLeakyResilient_and_eq_of_isLeakyForcingSet`,
  `PaperLib.SimpleGraph.IsLeakyResilient.anti_leaks`,
  `PaperLib.SimpleGraph.Iso.isLeakyResilient_iff`, `PaperLib.SimpleGraph.isLeakyResilient_bot`,
  `PaperLib.SimpleGraph.isLeakyResilient_one_cycleGraph`,
  `PaperLib.SimpleGraph.not_isLeakyResilient_one_pathGraph`,
  `PaperLib.SimpleGraph.isLeakyResilient_top`,
  `PaperLib.SimpleGraph.not_isLeakyResilient_top_of_card_le_add_one`.
- **Minimum $\ell$-leaky forcing sets**:
  `PaperLib.SimpleGraph.isMinimumLeakyForcingSet_iff_ncard_eq`,
  `PaperLib.SimpleGraph.exists_isMinimumLeakyForcingSet`,
  `PaperLib.SimpleGraph.Iso.isMinimumLeakyForcingSet_image_iff`,
  `PaperLib.SimpleGraph.isMinimumLeakyForcingSet_zero_iff`.
- **Disjoint sums**: `PaperLib.SimpleGraph.leakyForcingClosure_sum`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_sum_iff`,
  `PaperLib.SimpleGraph.leakyForcingNumber_sum`,
  `PaperLib.SimpleGraph.isLeakyResilient_sum_iff`.
- **Induced extensions**: `PaperLib.SimpleGraph.isLeakyForcingSet_union_compl_of_induce`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_union_compl_of_induce_iso`,
  `PaperLib.SimpleGraph.ncard_union_compl_of_induce_iso`,
  `PaperLib.SimpleGraph.leakyForcingNumber_le_of_induce_iso`.

## References

- J. S. Alameda, J. Kritschgau, N. Warnberg, and M. Young, *On leaky forcing and resilience*,
  Discrete Applied Mathematics (2021). DOI: `10.1016/j.dam.2021.09.005`.
- J. S. Alameda, J. Kritschgau, and M. Young, *Generalizations of leaky forcing*,
  Journal of Combinatorics 14 (2023), no. 4. DOI: `10.4310/joc.2023.v14.n4.a1`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
- L. Hogben, J. Lin, and B. Shader, *Inverse Problems and Zero Forcing for Graphs*, Mathematical
  Surveys and Monographs, Vol. 270, American Mathematical Society, 2022. DOI: `10.1090/surv/270`.
- D. D. Row, *A technique for computing the zero forcing number of a graph with a cut-vertex*,
  Linear Algebra and its Applications (2011). DOI: `10.1016/j.laa.2011.05.012`.
* Rebekah Herrman, Grace Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$*,
  arXiv:2411.03178 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. $\ell$-Resilience and Minimum $\ell$-Leaky Forcing Sets -/

section ResilienceAndMinimumSets

/-- A graph `G` is **$\ell$-resilient** (Alameda, Kritschgau, Warnberg, and Young, 2022) if its
$\ell$-leaky forcing number equals its standard zero forcing number:
$Z_{(\ell)}(G) = Z_{(0)}(G)$ (meaningful for `[Finite V]`, where `Set.ncard` measures finite
cardinality). -/
def IsLeakyResilient {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  leakyForcingNumber G ℓ = G.zeroForcingNumber

lemma isLeakyResilient_def {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) :
    IsLeakyResilient G ℓ = (leakyForcingNumber G ℓ = G.zeroForcingNumber) := by rfl

@[simp, grind =]
lemma isLeakyResilient_iff {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) :
    IsLeakyResilient G ℓ ↔ leakyForcingNumber G ℓ = G.zeroForcingNumber := by rfl

/-- Every graph is `0`-resilient. -/
theorem isLeakyResilient_zero {V : Type*} (G : SimpleGraph V) : IsLeakyResilient G 0 := by
  rw [isLeakyResilient_iff, leakyForcingNumber_zero]

/-- Since $Z_{(0)}(G) \le Z_{(\ell)}(G)$ holds for every graph `G` and leak count `ℓ`, `G` is
$\ell$-resilient if and only if $Z_{(\ell)}(G) \le Z_{(0)}(G)$. -/
theorem isLeakyResilient_iff_leakyForcingNumber_le {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) :
    IsLeakyResilient G ℓ ↔ leakyForcingNumber G ℓ ≤ G.zeroForcingNumber :=
  ⟨fun h ↦ (isLeakyResilient_iff G ℓ).mp h |>.le,
    fun h ↦ (isLeakyResilient_iff G ℓ).mpr
      (le_antisymm h (zeroForcingNumber_le_leakyForcingNumber G ℓ))⟩

/-- Exhibiting an $\ell$-leaky forcing set `B` of cardinality at most $Z_{(0)}(G)$ certifies both
$\ell$-resilience of `G` and the equality $Z_{(\ell)}(G) = Z_{(0)}(G)$. -/
theorem isLeakyResilient_of_isLeakyForcingSet {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {B : Set V}
    (hB : IsLeakyForcingSet G ℓ B) (hcard : B.ncard ≤ G.zeroForcingNumber) :
    IsLeakyResilient G ℓ ∧ leakyForcingNumber G ℓ = G.zeroForcingNumber := by
  have heq := le_antisymm ((leakyForcingNumber_le_of_isLeakyForcingSet hB).trans hcard)
    (zeroForcingNumber_le_leakyForcingNumber G ℓ)
  exact ⟨(isLeakyResilient_iff G ℓ).mpr heq, heq⟩

/-- Simultaneous $\ell$-resilience and exact forcing-number certificate from a matching lower
bound `k ≤ G.zeroForcingNumber` and an $\ell$-leaky forcing set `B` of cardinality at most `k`. -/
theorem isLeakyResilient_and_eq_of_isLeakyForcingSet {V : Type*} {G : SimpleGraph V} {ℓ k : ℕ}
    {B : Set V} (hB : IsLeakyForcingSet G ℓ B) (hcard : B.ncard ≤ k)
    (hlow : k ≤ G.zeroForcingNumber) :
    IsLeakyResilient G ℓ ∧ leakyForcingNumber G ℓ = k ∧ G.zeroForcingNumber = k := by
  have hle := (leakyForcingNumber_le_of_isLeakyForcingSet hB).trans hcard
  have h0le := zeroForcingNumber_le_leakyForcingNumber G ℓ
  have h0eq := le_antisymm (h0le.trans hle) hlow
  have hℓeq := le_antisymm hle (hlow.trans h0le)
  exact ⟨(isLeakyResilient_iff G ℓ).mpr (hℓeq.trans h0eq.symm), hℓeq, h0eq⟩

/-- Resilience is downward closed in the leak parameter: if `G` is $\ell_2$-resilient and
$\ell_1 \le \ell_2$, then `G` is $\ell_1$-resilient. -/
theorem IsLeakyResilient.anti_leaks {V : Type*} {G : SimpleGraph V} {ℓ₁ ℓ₂ : ℕ}
    (hℓ : ℓ₁ ≤ ℓ₂) (h : IsLeakyResilient G ℓ₂) : IsLeakyResilient G ℓ₁ :=
  (isLeakyResilient_iff_leakyForcingNumber_le G ℓ₁).mpr
    ((leakyForcingNumber_mono G hℓ).trans ((isLeakyResilient_iff G ℓ₂).mp h).le)

/-- Graph isomorphisms preserve and reflect $\ell$-resilience. -/
theorem Iso.isLeakyResilient_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : ℕ) : IsLeakyResilient G ℓ ↔ IsLeakyResilient H ℓ := by
  rw [PaperLib.SimpleGraph.isLeakyResilient_iff, PaperLib.SimpleGraph.isLeakyResilient_iff,
    Iso.leakyForcingNumber_eq e ℓ, e.zeroForcingNumber_eq]

/-- A vertex subset `B` is a **minimum $\ell$-leaky forcing set** of `G` if `B` is an $\ell$-leaky
forcing set of minimum `Set.ncard` among all $\ell$-leaky forcing sets of `G` (meaningful for
`[Finite V]`, where `Set.ncard` measures finite cardinality). -/
def IsMinimumLeakyForcingSet {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (B : Set V) : Prop :=
  IsLeakyForcingSet G ℓ B ∧ ∀ C : Set V, IsLeakyForcingSet G ℓ C → B.ncard ≤ C.ncard

lemma isMinimumLeakyForcingSet_def {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (B : Set V) :
    IsMinimumLeakyForcingSet G ℓ B =
      (IsLeakyForcingSet G ℓ B ∧ ∀ C : Set V, IsLeakyForcingSet G ℓ C → B.ncard ≤ C.ncard) := by
  rfl

lemma isMinimumLeakyForcingSet_iff {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (B : Set V) :
    IsMinimumLeakyForcingSet G ℓ B ↔
      IsLeakyForcingSet G ℓ B ∧ ∀ C : Set V, IsLeakyForcingSet G ℓ C → B.ncard ≤ C.ncard := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsMinimumLeakyForcingSet` via
`PaperLib.SimpleGraph.leakyForcingNumber`. -/
@[simp, grind =]
theorem isMinimumLeakyForcingSet_iff_ncard_eq {V : Type*} (G : SimpleGraph V) (ℓ : ℕ)
    (B : Set V) :
    IsMinimumLeakyForcingSet G ℓ B ↔
      IsLeakyForcingSet G ℓ B ∧ B.ncard = leakyForcingNumber G ℓ := by
  rw [isMinimumLeakyForcingSet_iff]
  refine and_congr_right fun hB ↦ ⟨fun hmin ↦ ?_, fun heq C hC ↦ ?_⟩
  · exact le_antisymm (le_leakyForcingNumber_iff.mpr hmin)
      (leakyForcingNumber_le_of_isLeakyForcingSet hB)
  · rw [heq]; exact leakyForcingNumber_le_of_isLeakyForcingSet hC

/-- Every graph admits a minimum $\ell$-leaky forcing set. -/
theorem exists_isMinimumLeakyForcingSet {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ B : Set V, IsMinimumLeakyForcingSet G ℓ B := by
  obtain ⟨B, hB, hc⟩ := exists_isLeakyForcingSet_ncard_eq G ℓ
  exact ⟨B, (isMinimumLeakyForcingSet_iff_ncard_eq G ℓ B).mpr ⟨hB, hc⟩⟩

/-- Graph isomorphisms transport minimum $\ell$-leaky forcing sets. -/
theorem Iso.isMinimumLeakyForcingSet_image_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (ℓ : ℕ) (B : Set V) :
    IsMinimumLeakyForcingSet H ℓ (e '' B) ↔ IsMinimumLeakyForcingSet G ℓ B := by
  rw [isMinimumLeakyForcingSet_iff_ncard_eq, isMinimumLeakyForcingSet_iff_ncard_eq,
    Iso.isLeakyForcingSet_image_iff e, Set.ncard_image_of_injective B e.injective,
    Iso.leakyForcingNumber_eq e]

/-- At zero leaks, `IsMinimumLeakyForcingSet` coincides with `IsMinimumZeroForcingSet`. -/
theorem isMinimumLeakyForcingSet_zero_iff {V : Type*} (G : SimpleGraph V) (B : Set V) :
    IsMinimumLeakyForcingSet G 0 B ↔ G.IsMinimumZeroForcingSet B := by
  rw [isMinimumLeakyForcingSet_iff_ncard_eq, isMinimumZeroForcingSet_iff_ncard_eq,
    isLeakyForcingSet_zero_iff, leakyForcingNumber_zero]

/-- Every finite edgeless graph is $\ell$-resilient for all leak counts `ℓ`. -/
theorem isLeakyResilient_bot {V : Type*} [Finite V] (ℓ : ℕ) :
    IsLeakyResilient (⊥ : SimpleGraph V) ℓ := by
  let _ := Fintype.ofFinite V
  rw [isLeakyResilient_iff, leakyForcingNumber_bot_of_fintype, zeroForcingNumber_bot,
    Nat.card_eq_fintype_card]

/-- Every cycle graph $C_t$ on $t \ge 3$ vertices is $1$-resilient. -/
theorem isLeakyResilient_one_cycleGraph {t : ℕ} (ht : 3 ≤ t) :
    IsLeakyResilient (cycleGraph t) 1 := by
  rw [isLeakyResilient_iff, leakyForcingNumber_cycleGraph_one ht, zeroForcingNumber_cycleGraph ht]

/-- No path graph $P_t$ on $t \ge 2$ vertices is $1$-resilient. -/
theorem not_isLeakyResilient_one_pathGraph {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsLeakyResilient (pathGraph t) 1 := by
  rw [isLeakyResilient_iff, leakyForcingNumber_pathGraph_one ht,
    zeroForcingNumber_pathGraph (by omega)]; omega

/-- Complete graph benchmark: when $\ell + 2 \le |V|$, the complete graph on `V` is
$\ell$-resilient. -/
theorem isLeakyResilient_top {V : Type*} [Fintype V] {ℓ : ℕ} (hℓ : ℓ + 2 ≤ Fintype.card V) :
    IsLeakyResilient (⊤ : SimpleGraph V) ℓ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isLeakyResilient_iff, leakyForcingNumber_top_of_add_two_le hℓ,
    zeroForcingNumber_top, Nat.card_eq_fintype_card]

/-- Sharpness of `isLeakyResilient_top`: when $2 \le |V| \le \ell + 1$, the complete graph on `V`
is not $\ell$-resilient. -/
theorem not_isLeakyResilient_top_of_card_le_add_one {V : Type*} [Fintype V] {ℓ : ℕ}
    (hV : 2 ≤ Fintype.card V) (hℓ : Fintype.card V ≤ ℓ + 1) :
    ¬ IsLeakyResilient (⊤ : SimpleGraph V) ℓ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isLeakyResilient_iff, leakyForcingNumber_top_of_card_le_add_one hℓ,
    zeroForcingNumber_top, Nat.card_eq_fintype_card]; omega

end ResilienceAndMinimumSets

/-! ### 2. Disjoint-Sum Factorization and Additivity -/

section DisjointSums

private lemma sum_eq_image_preimage_union {V W : Type*} (S : Set (V ⊕ W)) :
    S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
  ext x; cases x <;> simp

private lemma preimage_inl_leakyForcingClosure_sum {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (L B : Set (V ⊕ W)) :
    Sum.inl ⁻¹' leakyForcingClosure (G ⊕g H) L B =
      leakyForcingClosure G (Sum.inl ⁻¹' L) (Sum.inl ⁻¹' B) := by
  have hstep : ∀ C : Set (V ⊕ W), Sum.inl ⁻¹' leakyForcingStep (G ⊕g H) L C =
      leakyForcingStep G (Sum.inl ⁻¹' L) (Sum.inl ⁻¹' C) := fun C ↦ by
    ext v; simp only [Set.mem_preimage, mem_leakyForcingStep]
    refine or_congr_right ⟨?_, fun ⟨u, huL, huB, hvB, hadj, huniq⟩ ↦ ?_⟩
    · rintro ⟨x, hxL, hxB, hvB, hadj, huniq⟩; cases x with
      | inl u => exact ⟨u, hxL, hxB, hvB, by simpa using hadj, fun w haw hwB ↦
          Sum.inl.inj (huniq (.inl w) (by simpa using haw) hwB)⟩
      | inr _ => simp at hadj
    · refine ⟨.inl u, huL, huB, hvB, by simpa using hadj, fun z haz hzB ↦ ?_⟩
      cases z with
      | inl w => exact congrArg Sum.inl (huniq w (by simpa using haz) hzB)
      | inr _ => simp at haz
  have hiter : ∀ k : ℕ, Sum.inl ⁻¹' ((leakyForcingStep (G ⊕g H) L)^[k] B) =
      (leakyForcingStep G (Sum.inl ⁻¹' L))^[k] (Sum.inl ⁻¹' B) :=
    Nat.rec rfl fun _ ih ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  simp [leakyForcingClosure_def, Set.preimage_iUnion, hiter]

private lemma preimage_inr_leakyForcingClosure_sum {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (L B : Set (V ⊕ W)) :
    Sum.inr ⁻¹' leakyForcingClosure (G ⊕g H) L B =
      leakyForcingClosure H (Sum.inr ⁻¹' L) (Sum.inr ⁻¹' B) := by
  let e : G ⊕g H ≃g H ⊕g G := _root_.SimpleGraph.Iso.sumComm
  have heq := preimage_inl_leakyForcingClosure_sum H G (e '' L) (e '' B)
  rw [← Iso.image_leakyForcingClosure e] at heq
  have hpre : ∀ S : Set (V ⊕ W), Sum.inl ⁻¹' (e '' S) = Sum.inr ⁻¹' S := fun S ↦ by ext w; simp [e]
  simpa only [hpre] using heq

/-- Exact factorization of the leaky forcing closure across a disjoint sum of graphs `G ⊕g H`. -/
theorem leakyForcingClosure_sum {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (L B : Set (V ⊕ W)) :
    leakyForcingClosure (G ⊕g H) L B =
      Sum.inl '' leakyForcingClosure G (Sum.inl ⁻¹' L) (Sum.inl ⁻¹' B) ∪
        Sum.inr '' leakyForcingClosure H (Sum.inr ⁻¹' L) (Sum.inr ⁻¹' B) := by
  conv_lhs => rw [sum_eq_image_preimage_union (leakyForcingClosure (G ⊕g H) L B)]
  rw [preimage_inl_leakyForcingClosure_sum, preimage_inr_leakyForcingClosure_sum]

/-- A subset `B` of `V ⊕ W` is an $\ell$-leaky forcing set of `G ⊕g H` if and only if its left and
right components are $\ell$-leaky forcing sets of `G` and `H`, respectively. -/
@[simp]
theorem isLeakyForcingSet_sum_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ}
    {B : Set (V ⊕ W)} :
    IsLeakyForcingSet (G ⊕g H) ℓ B ↔
      IsLeakyForcingSet G ℓ (Sum.inl ⁻¹' B) ∧ IsLeakyForcingSet H ℓ (Sum.inr ⁻¹' B) := by
  refine ⟨fun h ↦ ⟨fun L₁ hfin₁ hcard₁ ↦ ?_, fun L₂ hfin₂ hcard₂ ↦ ?_⟩,
    fun ⟨hG, hH⟩ L hfin hcard ↦ ?_⟩
  · have hpre := congrArg (Sum.inl ⁻¹' ·) <| h (Sum.inl '' L₁) (hfin₁.image Sum.inl)
      (by rwa [Set.ncard_image_of_injective L₁ Sum.inl_injective])
    rwa [preimage_inl_leakyForcingClosure_sum, Set.preimage_image_eq L₁ Sum.inl_injective,
      Set.preimage_univ] at hpre
  · have hpre := congrArg (Sum.inr ⁻¹' ·) <| h (Sum.inr '' L₂) (hfin₂.image Sum.inr)
      (by rwa [Set.ncard_image_of_injective L₂ Sum.inr_injective])
    rwa [preimage_inr_leakyForcingClosure_sum, Set.preimage_image_eq L₂ Sum.inr_injective,
      Set.preimage_univ] at hpre
  · have hfin₁ : (Sum.inl ⁻¹' L).Finite := (Set.finite_image_iff Sum.inl_injective.injOn).mp
      (hfin.subset (Set.image_preimage_subset Sum.inl L))
    have hcard₁ : (Sum.inl ⁻¹' L).ncard ≤ ℓ := by
      rw [← Set.ncard_image_of_injective _ Sum.inl_injective]
      exact (Set.ncard_le_ncard (Set.image_preimage_subset Sum.inl L) hfin).trans hcard
    have hfin₂ : (Sum.inr ⁻¹' L).Finite := (Set.finite_image_iff Sum.inr_injective.injOn).mp
      (hfin.subset (Set.image_preimage_subset Sum.inr L))
    have hcard₂ : (Sum.inr ⁻¹' L).ncard ≤ ℓ := by
      rw [← Set.ncard_image_of_injective _ Sum.inr_injective]
      exact (Set.ncard_le_ncard (Set.image_preimage_subset Sum.inr L) hfin).trans hcard
    rw [leakyForcingClosure_sum, hG _ hfin₁ hcard₁, hH _ hfin₂ hcard₂]
    ext x; cases x <;> simp

private lemma ncard_sum_eq_add_preimage {V W : Type*} [Finite V] [Finite W] (B : Set (V ⊕ W)) :
    B.ncard = (Sum.inl ⁻¹' B).ncard + (Sum.inr ⁻¹' B).ncard := by
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' B)) (Sum.inr '' (Sum.inr ⁻¹' B)) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ by cases h₁.trans h₂.symm
  conv_lhs => rw [sum_eq_image_preimage_union B]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Additivity of the $\ell$-leaky forcing number over disjoint sums of finite graphs. -/
theorem leakyForcingNumber_sum {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (ℓ : ℕ) :
    leakyForcingNumber (G ⊕g H) ℓ = leakyForcingNumber G ℓ + leakyForcingNumber H ℓ := by
  refine le_antisymm ?_ (le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_)
  · obtain ⟨B₁, hB₁, hc₁⟩ := exists_isLeakyForcingSet_ncard_eq G ℓ
    obtain ⟨B₂, hB₂, hc₂⟩ := exists_isLeakyForcingSet_ncard_eq H ℓ
    set B : Set (V ⊕ W) := Sum.inl '' B₁ ∪ Sum.inr '' B₂
    have hpre₁ : Sum.inl ⁻¹' B = B₁ := by ext v; simp [B]
    have hpre₂ : Sum.inr ⁻¹' B = B₂ := by ext w; simp [B]
    have hle := leakyForcingNumber_le_of_isLeakyForcingSet
      (isLeakyForcingSet_sum_iff.mpr ⟨hpre₁ ▸ hB₁, hpre₂ ▸ hB₂⟩)
    rwa [ncard_sum_eq_add_preimage B, hpre₁, hpre₂, hc₁, hc₂] at hle
  · obtain ⟨hB₁, hB₂⟩ := isLeakyForcingSet_sum_iff.mp hB
    rw [ncard_sum_eq_add_preimage B]
    exact Nat.add_le_add (leakyForcingNumber_le_of_isLeakyForcingSet hB₁)
      (leakyForcingNumber_le_of_isLeakyForcingSet hB₂)

/-- Additivity of the zero forcing number over disjoint sums of finite graphs. -/
private theorem zeroForcingNumber_sum {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).zeroForcingNumber = G.zeroForcingNumber + H.zeroForcingNumber := by
  rw [← leakyForcingNumber_zero, ← leakyForcingNumber_zero G, ← leakyForcingNumber_zero H,
    leakyForcingNumber_sum]

/-- A disjoint sum of finite graphs `G ⊕g H` is $\ell$-resilient if and only if both `G` and `H`
are $\ell$-resilient. -/
theorem isLeakyResilient_sum_iff {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {ℓ : ℕ} :
    IsLeakyResilient (G ⊕g H) ℓ ↔ IsLeakyResilient G ℓ ∧ IsLeakyResilient H ℓ := by
  rw [isLeakyResilient_iff, isLeakyResilient_iff, isLeakyResilient_iff, leakyForcingNumber_sum,
    zeroForcingNumber_sum]
  have := zeroForcingNumber_le_leakyForcingNumber G ℓ
  have := zeroForcingNumber_le_leakyForcingNumber H ℓ
  omega

end DisjointSums

/-! ### 3. Full-Complement Induced-Subgraph Extension -/

section InducedExtension

/-- Full-complement extension principle: if `B₀` is an $\ell$-leaky forcing set of the induced
subgraph `G.induce U`, then adjoining the entire complement `Uᶜ` produces an $\ell$-leaky forcing
set `(Subtype.val '' B₀) ∪ Uᶜ` of `G`. -/
theorem isLeakyForcingSet_union_compl_of_induce {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    (U : Set V) {B₀ : Set U} (hB₀ : IsLeakyForcingSet (G.induce U) ℓ B₀) :
    IsLeakyForcingSet G ℓ ((Subtype.val '' B₀) ∪ Uᶜ) := by
  intro L hLfin hLcard
  let L₀ : Set U := Subtype.val ⁻¹' L
  have hL₀fin : L₀.Finite := (Set.finite_image_iff Subtype.val_injective.injOn).mp
    (hLfin.subset (Set.image_preimage_subset Subtype.val L))
  have hL₀card : L₀.ncard ≤ ℓ := by
    rw [← Set.ncard_image_of_injective L₀ Subtype.val_injective]
    exact (Set.ncard_le_ncard (Set.image_preimage_subset Subtype.val L) hLfin).trans hLcard
  have hstep : ∀ {C₀ : Set U} {C : Set V}, (Subtype.val '' C₀) ∪ Uᶜ ⊆ C →
      (Subtype.val '' leakyForcingStep (G.induce U) L₀ C₀) ∪ Uᶜ ⊆ leakyForcingStep G L C := by
    intro C₀ C hsub x hx; rcases hx with ⟨v, hv, rfl⟩ | hxUc
    · rcases (mem_leakyForcingStep (G.induce U) L₀ C₀ v).mp hv with hvC₀ | ⟨u, huL₀, hzf⟩
      · exact subset_leakyForcingStep G L C (hsub (Or.inl ⟨v, hvC₀, rfl⟩))
      · by_cases hvC : v.val ∈ C
        · exact subset_leakyForcingStep G L C hvC
        · obtain ⟨huC₀, _, hadj, huniq⟩ := ((G.induce U).zeroForces_iff C₀ u v).mp hzf
          refine (mem_leakyForcingStep G L C v.val).mpr <|
            Or.inr ⟨u.val, huL₀, (G.zeroForces_iff C u.val v.val).mpr
              ⟨hsub (Or.inl ⟨u, huC₀, rfl⟩), hvC, hadj, fun w haw hwC ↦ ?_⟩⟩
          have hwU : w ∈ U := by_contra fun hwU ↦ hwC (hsub (Or.inr hwU))
          exact congrArg Subtype.val <|
            huniq ⟨w, hwU⟩ haw fun hwC₀ ↦ hwC (hsub (Or.inl ⟨⟨w, hwU⟩, hwC₀, rfl⟩))
    · exact subset_leakyForcingStep G L C (hsub (Or.inr hxUc))
  have hiter : ∀ k : ℕ, (Subtype.val '' ((leakyForcingStep (G.induce U) L₀)^[k] B₀)) ∪ Uᶜ ⊆
      (leakyForcingStep G L)^[k] ((Subtype.val '' B₀) ∪ Uᶜ) :=
    Nat.rec Set.Subset.rfl fun _ ih ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hstep ih
  have huniv₀ := hB₀ L₀ hL₀fin hL₀card
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  by_cases hxU : x ∈ U
  · have hxmem : (⟨x, hxU⟩ : U) ∈ leakyForcingClosure (G.induce U) L₀ B₀ :=
      huniv₀ ▸ Set.mem_univ (⟨x, hxU⟩ : U)
    obtain ⟨k, hk⟩ := (mem_leakyForcingClosure (G.induce U) L₀ B₀ ⟨x, hxU⟩).mp hxmem
    exact (mem_leakyForcingClosure G L _ x).mpr ⟨k, hiter k (Or.inl ⟨⟨x, hxU⟩, hk, rfl⟩)⟩
  · exact subset_leakyForcingClosure G L _ (Or.inr hxU)

/-- Isomorphism-transported full-complement extension: given `e : G.induce U ≃g H₀` and an
$\ell$-leaky forcing set `B₀` of `H₀`, pulling `B₀` back to `U` and adjoining `Uᶜ` yields an
$\ell$-leaky forcing set of `G`. -/
theorem isLeakyForcingSet_union_compl_of_induce_iso {V W : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W} {ℓ : ℕ} (U : Set V) (e : G.induce U ≃g H₀) {B₀ : Set W}
    (hB₀ : IsLeakyForcingSet H₀ ℓ B₀) :
    IsLeakyForcingSet G ℓ ((Subtype.val '' (e.symm '' B₀)) ∪ Uᶜ) :=
  isLeakyForcingSet_union_compl_of_induce U ((Iso.isLeakyForcingSet_image_iff e.symm ℓ B₀).mpr hB₀)

/-- Exact cardinality of the full-complement extension `(Subtype.val '' (e.symm '' B₀)) ∪ Uᶜ` on a
finite ambient graph. -/
theorem ncard_union_compl_of_induce_iso {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H₀ : SimpleGraph W} (U : Set V) (e : G.induce U ≃g H₀) (B₀ : Set W) :
    ((Subtype.val '' (e.symm '' B₀)) ∪ Uᶜ).ncard = B₀.ncard + Uᶜ.ncard := by
  have hdisj : Disjoint (Subtype.val '' (e.symm '' B₀)) Uᶜ :=
    Disjoint.mono_left (Subtype.coe_image_subset U _) disjoint_compl_right
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ e.symm.injective]

/-- Upper bound on `PaperLib.SimpleGraph.leakyForcingNumber` obtained from an induced subgraph
isomorphism `e : G.induce U ≃g H₀` by coloring all of `Uᶜ`. -/
theorem leakyForcingNumber_le_of_induce_iso {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H₀ : SimpleGraph W} (U : Set V) (e : G.induce U ≃g H₀) (ℓ : ℕ) :
    leakyForcingNumber G ℓ ≤ leakyForcingNumber H₀ ℓ + Uᶜ.ncard := by
  obtain ⟨B₀, hB₀, hc₀⟩ := exists_isLeakyForcingSet_ncard_eq H₀ ℓ
  have hle := leakyForcingNumber_le_of_isLeakyForcingSet
    (isLeakyForcingSet_union_compl_of_induce_iso U e hB₀)
  rwa [ncard_union_compl_of_induce_iso U e B₀, hc₀] at hle

end InducedExtension

end PaperLib.SimpleGraph
