module

public import PaperLib.Dynamics.Interval.Covering
public import PaperLib.Dynamics.Topological.Expansivity

/-!
# Topological Interval Horseshoes, Symbolic Coding Loci, and Metric Li--Yorke Chaos

This module introduces the foundational definitions and basic structural properties for topological
interval horseshoes, symbolic coding loci, itinerary maps, and metric Li--Yorke chaos:

1. **Symbolic coding loci**: `Dynamics.horseshoeCodingSet`, its intersection-of-preimages
   representation (`Dynamics.horseshoeCodingSet_eq_iInter`), and forward invariance under $f$
   (`Dynamics.mapsTo_horseshoeCodingSet`).
2. **Topological interval horseshoes and itinerary semiconjugacy**: `Dynamics.IsIntervalHorseshoe`
   and its accessors (`disjoint`, `continuousOn`, `intervalCovers`, `le`), unique symbol assignment
   (`Dynamics.IsIntervalHorseshoe.existsUnique_mem_Icc`), the itinerary map
   `Dynamics.IsIntervalHorseshoe.itineraryMap`, and the shift semiconjugacy identity
   `Dynamics.IsIntervalHorseshoe.itineraryMap_semiconj` into `Dynamics.oneSidedShift`.
3. **Metric Li--Yorke chaos**: `Dynamics.IsMetricLiYorkePair`, `Dynamics.IsScrambledSet`, and
   `Dynamics.IsLiYorkeChaoticOn` on pseudometric spaces, together with irreflexivity and symmetry,
   topological conjugacy invariance across compact forward-invariant subsets
   (`Dynamics.isMetricLiYorkePair_iff_of_homeomorph_compact`,
   `Dynamics.isLiYorkeChaoticOn_iff_of_homeomorph_compact`), and iterate descent from $f^{[m]}$
   ($m \ge 1$) to $f$ (`Dynamics.IsMetricLiYorkePair.of_iterate`,
   `Dynamics.IsScrambledSet.of_iterate`, `Dynamics.IsLiYorkeChaoticOn.of_iterate`).

## Main declarations

- `Dynamics.horseshoeCodingSet`, `Dynamics.horseshoeCodingSet_eq_iInter`,
  `Dynamics.mapsTo_horseshoeCodingSet`: symbolic coding locus of an indexed family of closed
  intervals and its forward invariance.
- `Dynamics.IsIntervalHorseshoe`, `Dynamics.IsIntervalHorseshoe.existsUnique_mem_Icc`,
  `Dynamics.IsIntervalHorseshoe.itineraryMap`, `Dynamics.IsIntervalHorseshoe.itineraryMap_spec`,
  `Dynamics.IsIntervalHorseshoe.itineraryMap_eq_iff`,
  `Dynamics.IsIntervalHorseshoe.itineraryMap_semiconj`: topological $\iota$-horseshoes and the
  itinerary semiconjugacy onto `Dynamics.oneSidedShift`.
- `Dynamics.IsMetricLiYorkePair`, `Dynamics.IsScrambledSet`, `Dynamics.IsLiYorkeChaoticOn`: metric
  Li--Yorke pairs, scrambled sets, and Li--Yorke chaos on a subset.
- `Dynamics.not_isMetricLiYorkePair_self`, `Dynamics.IsMetricLiYorkePair.ne`,
  `Dynamics.IsMetricLiYorkePair.symm`, `Dynamics.isMetricLiYorkePair_comm`: irreflexivity and
  symmetry of metric Li--Yorke pairs.
- `Dynamics.isMetricLiYorkePair_iff_of_homeomorph_compact`,
  `Dynamics.isLiYorkeChaoticOn_iff_of_homeomorph_compact`,
  `Dynamics.IsMetricLiYorkePair.of_iterate`, `Dynamics.IsScrambledSet.of_iterate`,
  `Dynamics.IsLiYorkeChaoticOn.of_iterate`: compact conjugacy invariance and iterate descent.

## References

* José M. Amigó, Angel Giménez, Oscar Martínez-Bonastre, José Valero, *Internet congestion
  control: from stochastic to dynamical models*, arXiv:2001.08482 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function

section CodingSetDefs

variable {α ι : Type*} [Preorder α]

/-- The symbolic coding locus
$\Lambda_f(a, b) = \{x \in \alpha \mid \forall n \in \mathbb{N},\; \exists i \in \iota,\;
f^{[n]}(x) \in [a_i, b_i]\}$ of an indexed family of closed intervals. -/
def horseshoeCodingSet (f : α → α) (a b : ι → α) : Set α :=
  {x : α | ∀ n : ℕ, ∃ i : ι, f^[n] x ∈ Icc (a i) (b i)}

/-- Definitional unfolding of `Dynamics.horseshoeCodingSet`. -/
lemma horseshoeCodingSet_def (f : α → α) (a b : ι → α) :
    horseshoeCodingSet f a b =
      {x : α | ∀ n : ℕ, ∃ i : ι, f^[n] x ∈ Icc (a i) (b i)} := rfl

/-- Membership characterization for `Dynamics.horseshoeCodingSet`. -/
@[simp, grind =]
lemma mem_horseshoeCodingSet_iff {f : α → α} {a b : ι → α} {x : α} :
    x ∈ horseshoeCodingSet f a b ↔
      ∀ n : ℕ, ∃ i : ι, f^[n] x ∈ Icc (a i) (b i) := Iff.rfl

/-- Intersection-of-preimages representation
$\Lambda_f(a, b) = \bigcap_{n \in \mathbb{N}} (f^{[n]})^{-1}(\bigcup_{i \in \iota} [a_i, b_i])$. -/
theorem horseshoeCodingSet_eq_iInter (f : α → α) (a b : ι → α) :
    horseshoeCodingSet f a b = ⋂ n : ℕ, f^[n] ⁻¹' (⋃ i : ι, Icc (a i) (b i)) := by
  ext x; simp

/-- The coding locus `Dynamics.horseshoeCodingSet` is forward-invariant under $f$:
$f(\Lambda_f(a, b)) \subseteq \Lambda_f(a, b)$. -/
theorem mapsTo_horseshoeCodingSet (f : α → α) (a b : ι → α) :
    MapsTo f (horseshoeCodingSet f a b) (horseshoeCodingSet f a b) := fun _ hx n ↦ by
  simpa only [Function.iterate_succ_apply] using mem_horseshoeCodingSet_iff.mp hx (n + 1)

end CodingSetDefs

section HorseshoeDefs

variable {α ι : Type*} [Preorder α] [TopologicalSpace α]

/-- A pair of endpoint families $a, b : \iota \to \alpha$ forms an $\iota$-horseshoe for
$f : \alpha \to \alpha$ if the closed intervals $[a_i, b_i]$ are pairwise disjoint for distinct
indices, $f$ is continuous on each $[a_i, b_i]$, and $[a_i, b_i] \xrightarrow{f} [a_j, b_j]$ for
all $i, j \in \iota$. -/
def IsIntervalHorseshoe (f : α → α) (a b : ι → α) : Prop :=
  Pairwise (fun i j ↦ Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
    (∀ i : ι, ContinuousOn f (Icc (a i) (b i))) ∧
    ∀ i j : ι, IntervalCovers f (a i) (b i) (a j) (b j)

/-- Definitional unfolding of `Dynamics.IsIntervalHorseshoe`. -/
lemma isIntervalHorseshoe_def (f : α → α) (a b : ι → α) :
    IsIntervalHorseshoe f a b =
      (Pairwise (fun i j ↦ Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
        (∀ i : ι, ContinuousOn f (Icc (a i) (b i))) ∧
        ∀ i j : ι, IntervalCovers f (a i) (b i) (a j) (b j)) := rfl

/-- Characterization of `Dynamics.IsIntervalHorseshoe`. -/
@[simp, grind =]
lemma isIntervalHorseshoe_iff {f : α → α} {a b : ι → α} :
    IsIntervalHorseshoe f a b ↔
      Pairwise (fun i j ↦ Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
        (∀ i : ι, ContinuousOn f (Icc (a i) (b i))) ∧
        ∀ i j : ι, IntervalCovers f (a i) (b i) (a j) (b j) := Iff.rfl

/-- Distinct intervals $[a_i, b_i]$ and $[a_j, b_j]$ ($i \ne j$) in an interval horseshoe are
disjoint. -/
theorem IsIntervalHorseshoe.disjoint {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) {i j : ι} (hij : i ≠ j) :
    Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := hh.1 hij

/-- Continuity of $f$ on each interval $[a_i, b_i]$ of an interval horseshoe. -/
theorem IsIntervalHorseshoe.continuousOn {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (i : ι) : ContinuousOn f (Icc (a i) (b i)) := hh.2.1 i

/-- Mutual interval covering $[a_i, b_i] \xrightarrow{f} [a_j, b_j]$ in an interval horseshoe. -/
theorem IsIntervalHorseshoe.intervalCovers {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (i j : ι) : IntervalCovers f (a i) (b i) (a j) (b j) :=
  hh.2.2 i j

/-- Every interval $[a_i, b_i]$ of an interval horseshoe satisfies $a_i \le b_i$. -/
theorem IsIntervalHorseshoe.le {f : α → α} {a b : ι → α} (hh : IsIntervalHorseshoe f a b)
    (i : ι) : a i ≤ b i := (hh.intervalCovers i i).le_left

/-- Unique itinerary symbol at step $n$ for any point $x$ in the coding locus of an interval
horseshoe. -/
theorem IsIntervalHorseshoe.existsUnique_mem_Icc {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) {x : α} (hx : x ∈ horseshoeCodingSet f a b) (n : ℕ) :
    ∃! i : ι, f^[n] x ∈ Icc (a i) (b i) := by
  obtain ⟨i, hi⟩ := mem_horseshoeCodingSet_iff.mp hx n
  exact ⟨i, hi, fun j hj ↦ by_contra fun hij ↦
    Disjoint.notMem_of_mem_left (hh.disjoint hij) hj hi⟩

/-- The symbolic itinerary map $\pi : \Lambda_f(a, b) \to (\mathbb{N} \to \iota)$ sending each
point $x$ in the coding locus to the unique symbol sequence recording the intervals visited by
$f^{[n]}(x)$. -/
noncomputable def IsIntervalHorseshoe.itineraryMap {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (x : horseshoeCodingSet f a b) (n : ℕ) : ι :=
  (hh.existsUnique_mem_Icc x.property n).choose

/-- Definitional formula for `Dynamics.IsIntervalHorseshoe.itineraryMap`. -/
lemma IsIntervalHorseshoe.itineraryMap_def {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (x : horseshoeCodingSet f a b) (n : ℕ) :
    hh.itineraryMap x n = (hh.existsUnique_mem_Icc x.property n).choose := rfl

/-- At every time $n \in \mathbb{N}$, $f^{[n]}(x)$ lies in the interval indexed by
`hh.itineraryMap x n`. -/
theorem IsIntervalHorseshoe.itineraryMap_spec {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (x : horseshoeCodingSet f a b) (n : ℕ) :
    f^[n] x.val ∈ Icc (a (hh.itineraryMap x n)) (b (hh.itineraryMap x n)) :=
  (hh.existsUnique_mem_Icc x.property n).choose_spec.1

/-- Characterization of the $n$-th itinerary symbol: `hh.itineraryMap x n = i` if and only if
$f^{[n]}(x) \in [a_i, b_i]$. -/
@[simp]
theorem IsIntervalHorseshoe.itineraryMap_eq_iff {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (x : horseshoeCodingSet f a b) (n : ℕ) (i : ι) :
    hh.itineraryMap x n = i ↔ f^[n] x.val ∈ Icc (a i) (b i) :=
  ⟨fun h ↦ h ▸ hh.itineraryMap_spec x n,
    fun hi ↦ ((hh.existsUnique_mem_Icc x.property n).choose_spec.2 i hi).symm⟩

/-- Semiconjugacy identity $\pi(f(x)) = \sigma(\pi(x))$ between the restricted dynamics on
`Dynamics.horseshoeCodingSet` and `Dynamics.oneSidedShift`. -/
theorem IsIntervalHorseshoe.itineraryMap_semiconj {f : α → α} {a b : ι → α}
    (hh : IsIntervalHorseshoe f a b) (x : horseshoeCodingSet f a b) :
    hh.itineraryMap ⟨f x.val, mapsTo_horseshoeCodingSet f a b x.property⟩ =
      oneSidedShift (hh.itineraryMap x) := by
  funext n
  rw [oneSidedShift_apply, hh.itineraryMap_eq_iff, ← Function.iterate_succ_apply]
  exact hh.itineraryMap_spec x (n + 1)

end HorseshoeDefs

section MetricLiYorke

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Two points $x, y \in X$ form a metric Li--Yorke pair for $f : X \to X$ if their forward orbits
are both proximal ($\forall \varepsilon > 0,\; \forall N,\; \exists n \ge N,\;
d(f^{[n]}(x), f^{[n]}(y)) < \varepsilon$) and frequently separated ($\exists \delta > 0,\;
\forall N,\; \exists n \ge N,\; d(f^{[n]}(x), f^{[n]}(y)) \ge \delta$). -/
def IsMetricLiYorkePair (f : X → X) (x y : X) : Prop :=
  (∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (f^[n] x) (f^[n] y) < ε) ∧
    ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] y)

/-- Definitional unfolding of `Dynamics.IsMetricLiYorkePair`. -/
lemma isMetricLiYorkePair_def (f : X → X) (x y : X) :
    IsMetricLiYorkePair f x y =
      ((∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (f^[n] x) (f^[n] y) < ε) ∧
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] y)) := rfl

/-- Characterization of `Dynamics.IsMetricLiYorkePair`. -/
@[simp, grind =]
lemma isMetricLiYorkePair_iff {f : X → X} {x y : X} :
    IsMetricLiYorkePair f x y ↔
      (∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (f^[n] x) (f^[n] y) < ε) ∧
        ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, δ ≤ dist (f^[n] x) (f^[n] y) := Iff.rfl

/-- A subset $S \subseteq X$ is a scrambled set for $f : X \to X$ if every pair of distinct points
in $S$ forms a metric Li--Yorke pair for $f$. -/
def IsScrambledSet (f : X → X) (S : Set X) : Prop :=
  S.Pairwise (IsMetricLiYorkePair f)

/-- Definitional unfolding of `Dynamics.IsScrambledSet`. -/
lemma isScrambledSet_def (f : X → X) (S : Set X) :
    IsScrambledSet f S = S.Pairwise (IsMetricLiYorkePair f) := rfl

/-- Characterization of `Dynamics.IsScrambledSet`. -/
@[simp, grind =]
lemma isScrambledSet_iff {f : X → X} {S : Set X} :
    IsScrambledSet f S ↔ S.Pairwise (IsMetricLiYorkePair f) := Iff.rfl

/-- Any subset of a scrambled set is scrambled. -/
theorem IsScrambledSet.mono {f : X → X} {S T : Set X} (hST : S ⊆ T) (hT : IsScrambledSet f T) :
    IsScrambledSet f S :=
  Set.Pairwise.mono hST hT

/-- A map $f : X \to X$ is Li--Yorke chaotic on $F \subseteq X$ if $F$ contains an uncountable
scrambled subset for $f$. -/
def IsLiYorkeChaoticOn (f : X → X) (F : Set X) : Prop :=
  ∃ S ⊆ F, ¬ S.Countable ∧ IsScrambledSet f S

/-- Definitional unfolding of `Dynamics.IsLiYorkeChaoticOn`. -/
lemma isLiYorkeChaoticOn_def (f : X → X) (F : Set X) :
    IsLiYorkeChaoticOn f F = (∃ S ⊆ F, ¬ S.Countable ∧ IsScrambledSet f S) := rfl

/-- Characterization of `Dynamics.IsLiYorkeChaoticOn`. -/
@[simp, grind =]
lemma isLiYorkeChaoticOn_iff {f : X → X} {F : Set X} :
    IsLiYorkeChaoticOn f F ↔ ∃ S ⊆ F, ¬ S.Countable ∧ IsScrambledSet f S := Iff.rfl

/-- Monotonicity of `Dynamics.IsLiYorkeChaoticOn` in the ambient subset $F$. -/
theorem IsLiYorkeChaoticOn.mono {f : X → X} {F G : Set X} (hFG : F ⊆ G)
    (hF : IsLiYorkeChaoticOn f F) : IsLiYorkeChaoticOn f G := by
  obtain ⟨S, hSF, hcnt, hscr⟩ := hF
  exact ⟨S, hSF.trans hFG, hcnt, hscr⟩

/-- No point $x \in X$ forms a metric Li--Yorke pair with itself. -/
theorem not_isMetricLiYorkePair_self (f : X → X) (x : X) : ¬ IsMetricLiYorkePair f x x := by
  rintro ⟨_, δ, hδ, hsep⟩
  obtain ⟨n, _, hn⟩ := hsep 0
  exact hδ.not_ge (dist_self (f^[n] x) ▸ hn)

/-- Any metric Li--Yorke pair consists of distinct points. -/
theorem IsMetricLiYorkePair.ne {f : X → X} {x y : X} (h : IsMetricLiYorkePair f x y) : x ≠ y :=
  fun hEq ↦ not_isMetricLiYorkePair_self f x (hEq ▸ h)

/-- Symmetry of `Dynamics.IsMetricLiYorkePair`. -/
theorem IsMetricLiYorkePair.symm {f : X → X} {x y : X} (h : IsMetricLiYorkePair f x y) :
    IsMetricLiYorkePair f y x := by
  rcases h with ⟨hprox, δ, hδ, hsep⟩
  refine ⟨fun ε hε N ↦ ?_, δ, hδ, fun N ↦ ?_⟩
  · obtain ⟨n, hn, hlt⟩ := hprox ε hε N
    exact ⟨n, hn, dist_comm (f^[n] y) (f^[n] x) ▸ hlt⟩
  · obtain ⟨n, hn, hle⟩ := hsep N
    exact ⟨n, hn, dist_comm (f^[n] x) (f^[n] y) ▸ hle⟩

/-- Symmetric equivalence for `Dynamics.IsMetricLiYorkePair`. -/
theorem isMetricLiYorkePair_comm {f : X → X} {x y : X} :
    IsMetricLiYorkePair f x y ↔ IsMetricLiYorkePair f y x :=
  ⟨IsMetricLiYorkePair.symm, IsMetricLiYorkePair.symm⟩

private lemma homeomorph_symm_conj {f : X → X} {g : Y → Y} {F : Set X} {G : Set Y}
    (hF : MapsTo f F F) (hG : MapsTo g G G) (φ : F ≃ₜ G)
    (hconj : ∀ x : F, (φ ⟨f x.val, hF x.property⟩ : Y) = g (φ x)) (z : G) :
    (φ.symm ⟨g z.val, hG z.property⟩ : X) = f (φ.symm z) := by
  have hsub : (⟨g z.val, hG z.property⟩ : G) = φ ⟨f (φ.symm z).val, hF (φ.symm z).property⟩ := by
    apply Subtype.ext; dsimp only; rw [hconj (φ.symm z), φ.apply_symm_apply z]
  rw [hsub, Homeomorph.symm_apply_apply]

private lemma homeomorph_apply_iterate_eq {f : X → X} {g : Y → Y} {F : Set X} {G : Set Y}
    (hF : MapsTo f F F) (φ : F ≃ₜ G)
    (hconj : ∀ x : F, (φ ⟨f x.val, hF x.property⟩ : Y) = g (φ x)) (n : ℕ) (x : F) :
    (φ ⟨f^[n] x.val, (hF.iterate n) x.property⟩ : Y) = g^[n] (φ x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (hconj ⟨f^[n] x.val, (hF.iterate n) x.property⟩).trans (congrArg g ih)

private lemma isMetricLiYorkePair_of_homeomorph_compact_aux {f : X → X} {g : Y → Y}
    {F : Set X} {G : Set Y} (hFc : IsCompact F) (hGc : IsCompact G)
    (hF : MapsTo f F F) (φ : F ≃ₜ G)
    (hconj : ∀ x : F, (φ ⟨f x.val, hF x.property⟩ : Y) = g (φ x)) {x y : F}
    (hxy : IsMetricLiYorkePair f x.val y.val) :
    IsMetricLiYorkePair g (φ x).val (φ y).val := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hFc
  have : CompactSpace G := isCompact_iff_compactSpace.mp hGc
  have huc₁ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  have huc₂ := CompactSpace.uniformContinuous_of_continuous φ.symm.continuous
  rcases hxy with ⟨hprox, δ, hδ, hsep⟩
  refine ⟨fun ε hε N ↦ ?_, ?_⟩
  · obtain ⟨η, hη, hball⟩ := Metric.uniformContinuous_iff.mp huc₁ ε hε
    obtain ⟨n, hn, hlt⟩ := hprox η hη N
    have himg : dist (φ ⟨f^[n] x.val, (hF.iterate n) x.property⟩)
        (φ ⟨f^[n] y.val, (hF.iterate n) y.property⟩) < ε := hball hlt
    exact ⟨n, hn, by
      simpa only [Subtype.dist_eq, homeomorph_apply_iterate_eq hF φ hconj] using himg⟩
  · obtain ⟨δ', hδ', hball⟩ := Metric.uniformContinuous_iff.mp huc₂ δ hδ
    refine ⟨δ', hδ', fun N ↦ ?_⟩
    obtain ⟨n, hn, hge⟩ := hsep N
    refine ⟨n, hn, ?_⟩
    by_contra! hlt
    let ux : F := ⟨f^[n] x.val, (hF.iterate n) x.property⟩
    let uy : F := ⟨f^[n] y.val, (hF.iterate n) y.property⟩
    have hlt_sub : dist (φ ux) (φ uy) < δ' := by
      rw [Subtype.dist_eq]; dsimp only [ux, uy]
      rwa [homeomorph_apply_iterate_eq hF φ hconj, homeomorph_apply_iterate_eq hF φ hconj]
    have hback := hball hlt_sub
    simp only [Homeomorph.symm_apply_apply, Subtype.dist_eq, ux, uy] at hback
    exact hge.not_gt hback

/-- Topological conjugacy invariance of metric Li--Yorke pairs across compact forward-invariant
subsets of pseudometric spaces. -/
theorem isMetricLiYorkePair_iff_of_homeomorph_compact {f : X → X} {g : Y → Y}
    {F : Set X} {G : Set Y} (hFc : IsCompact F) (hGc : IsCompact G)
    (hF : MapsTo f F F) (hG : MapsTo g G G) (φ : F ≃ₜ G)
    (hconj : ∀ x : F, (φ ⟨f x.val, hF x.property⟩ : Y) = g (φ x)) (x y : F) :
    IsMetricLiYorkePair f x.val y.val ↔ IsMetricLiYorkePair g (φ x).val (φ y).val :=
  ⟨isMetricLiYorkePair_of_homeomorph_compact_aux hFc hGc hF φ hconj, fun hg_pair ↦ by
    simpa only [Homeomorph.symm_apply_apply] using
      isMetricLiYorkePair_of_homeomorph_compact_aux hGc hFc hG φ.symm
        (homeomorph_symm_conj hF hG φ hconj) hg_pair⟩

private lemma isLiYorkeChaoticOn_of_homeomorph_compact {f : X → X} {g : Y → Y}
    {F : Set X} {G : Set Y} (hFc : IsCompact F) (hGc : IsCompact G)
    (hF : MapsTo f F F) (hG : MapsTo g G G) (φ : F ≃ₜ G)
    (hconj : ∀ x : F, (φ ⟨f x.val, hF x.property⟩ : Y) = g (φ x))
    (hf : IsLiYorkeChaoticOn f F) : IsLiYorkeChaoticOn g G := by
  obtain ⟨S, hSF, hcnt, hscr⟩ := hf
  let S_sub : Set F := Subtype.val ⁻¹' S
  let T : Set Y := (fun x : F ↦ (φ x).val) '' S_sub
  refine ⟨T, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact (φ x).property
  · intro hTcnt
    have hS_eq : S = Subtype.val '' S_sub := by
      ext x
      exact ⟨fun hx ↦ ⟨⟨x, hSF hx⟩, hx, rfl⟩, fun ⟨u, hu, hux⟩ ↦ hux ▸ hu⟩
    have : Countable T := hTcnt.to_subtype
    let toT (u : S_sub) : T := ⟨(φ u.val).val, ⟨u.val, u.property, rfl⟩⟩
    have hinj : Injective toT := fun u v h ↦
      Subtype.ext (φ.injective (Subtype.ext (congrArg (fun w : T ↦ w.val) h)))
    have : Countable S_sub := Injective.countable hinj
    exact hcnt (hS_eq ▸ (Set.to_countable S_sub).image Subtype.val)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv_val : u.val ≠ v.val :=
      fun hEq ↦ huv (congrArg (fun w : F ↦ (φ w).val) (Subtype.ext hEq))
    exact (isMetricLiYorkePair_iff_of_homeomorph_compact hFc hGc hF hG φ hconj u v).mp
      (hscr hu hv huv_val)

/-- Topological conjugacy invariance of `Dynamics.IsLiYorkeChaoticOn` across compact
forward-invariant subsets of pseudometric spaces. -/
theorem isLiYorkeChaoticOn_iff_of_homeomorph_compact {f : X → X} {g : Y → Y}
    {F : Set X} {G : Set Y} (hFc : IsCompact F) (hGc : IsCompact G)
    (hF : MapsTo f F F) (hG : MapsTo g G G) (φ : F ≃ₜ G)
    (hconj : ∀ x : F, (φ ⟨f x.val, hF x.property⟩ : Y) = g (φ x)) :
    IsLiYorkeChaoticOn f F ↔ IsLiYorkeChaoticOn g G :=
  ⟨isLiYorkeChaoticOn_of_homeomorph_compact hFc hGc hF hG φ hconj,
    isLiYorkeChaoticOn_of_homeomorph_compact hGc hFc hG hF φ.symm
      (homeomorph_symm_conj hF hG φ hconj)⟩

/-- Iterate descent for `Dynamics.IsMetricLiYorkePair`: for $m \ge 1$, every metric Li--Yorke pair
for $f^{[m]}$ is a metric Li--Yorke pair for $f$. -/
theorem IsMetricLiYorkePair.of_iterate {f : X → X} {m : ℕ} (hm : 1 ≤ m) {x y : X}
    (h : IsMetricLiYorkePair (f^[m]) x y) : IsMetricLiYorkePair f x y := by
  rcases h with ⟨hprox, δ, hδ, hsep⟩
  refine ⟨fun ε hε N ↦ ?_, δ, hδ, fun N ↦ ?_⟩
  · obtain ⟨k, hk, hlt⟩ := hprox ε hε N
    exact ⟨m * k, hk.trans (Nat.le_mul_of_pos_left k hm), by rwa [Function.iterate_mul]⟩
  · obtain ⟨k, hk, hge⟩ := hsep N
    exact ⟨m * k, hk.trans (Nat.le_mul_of_pos_left k hm), by rwa [Function.iterate_mul]⟩

/-- Iterate descent for `Dynamics.IsScrambledSet` when $m \ge 1$. -/
theorem IsScrambledSet.of_iterate {f : X → X} {m : ℕ} (hm : 1 ≤ m) {S : Set X}
    (h : IsScrambledSet (f^[m]) S) : IsScrambledSet f S :=
  fun _ hx _ hy hxy ↦ (h hx hy hxy).of_iterate hm

/-- Iterate descent for `Dynamics.IsLiYorkeChaoticOn` when $m \ge 1$. -/
theorem IsLiYorkeChaoticOn.of_iterate {f : X → X} {m : ℕ} (hm : 1 ≤ m) {F : Set X}
    (h : IsLiYorkeChaoticOn (f^[m]) F) : IsLiYorkeChaoticOn f F := by
  obtain ⟨S, hSF, hcnt, hscr⟩ := h
  exact ⟨S, hSF, hcnt, hscr.of_iterate hm⟩

end MetricLiYorke

end Dynamics
