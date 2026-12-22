module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

/-!
# Fixed-Cardinality Bipartite Multigraph Matching Polytopes and Marginal Distributions

This module develops fixed-cardinality matchings, fractional matching polytopes of prescribed
integer total weight, vertex-edge incidence total unimodularity, integer-hull and extreme-point
characterizations, and marginal-preserving probability distributions on finite bipartite
multigraphs specified by endpoint maps `fst : E → A` and `snd : E → B` over arbitrary (possibly
infinite) vertex types `A` and `B`:

- **Matchings, indicators, and fixed-size fractional matching polytopes**: `IsMatching`,
  `fixedSizeMatchings`, `matchingIndicator`, and `fixedSizeFractionalMatchingPolytope` over
  arbitrary vertex types without decidability hypotheses, together with indicator, `ite`, and
  `Finset.filter` vertex-load equivalences, convexity, boundedness, and indicator membership.
- **Bipartite multigraph incidence unimodularity and integer-hull exactness**: `incMatrix` and its
  total unimodularity over arbitrary commutative rings via Heller–Tompkins, slack-apex reduction
  to Hoffman–Kruskal box systems on active vertex sets, `integerHull` exactness, convex-hull
  generation by fixed-size matching indicators, and extreme-point equality.
- **Marginal-preserving matching distributions**: exact equivalence between membership in
  `fixedSizeFractionalMatchingPolytope` and existence of a probability distribution on
  `fixedSizeMatchings` realizing every edge weight as its inclusion marginal, unpacked-hypothesis
  versions (`exists_matching_distribution`, `_ite`, `_filter`), and finite bipartite relation
  specializations (`bipartiteRelFixedSizeMatchings`, `exists_bipartiteRel_matching_distribution`).
- **Non-vacuity and hypothesis-sharpness witnesses**: `[Nontrivial]` half-integral positive witness
  on `C₄ = Fin 2 × Fin 2` (`m = 2`), odd-cycle non-bipartite failure on `K₃ ⊔ K₂` (`m = 2`, where
  every size-`2` matching forces the isolated edge with probability `1 ≠ 1 / 2`), and non-integral
  total-weight failure (`3 / 2 ∉ ℤ`) on two disjoint edges.

## Main declarations

- `BipartiteMatching.IsMatching`, `BipartiteMatching.fixedSizeMatchings`,
  `BipartiteMatching.matchingIndicator`, `BipartiteMatching.fixedSizeFractionalMatchingPolytope`:
  fixed-size bipartite multigraph matchings, `{0, 1}` edge indicators, and fractional matching
  polytopes of total weight `m`.
- `BipartiteMatching.incMatrix`, `BipartiteMatching.isTotallyUnimodular_incMatrix`: unoriented
  incidence matrix of a general bipartite multigraph and its total unimodularity.
- `BipartiteMatching.fixedSizeFractionalMatchingPolytope_inter_intPoints`,
  `BipartiteMatching.integerHull_fixedSizeFractionalMatchingPolytope_eq`,
  `BipartiteMatching.fixedSizeFractionalMatchingPolytope_eq_convexHull`,
  `BipartiteMatching.extremePoints_fixedSizeFractionalMatchingPolytope_eq`: integer-point,
  integer-hull, convex-hull, and extreme-point characterizations of the fixed-size fractional
  matching polytope.
- `BipartiteMatching.exists_matching_distribution_of_mem_polytope`,
  `BipartiteMatching.mem_fixedSizeFractionalMatchingPolytope_iff_exists_distribution`,
  `BipartiteMatching.exists_matching_distribution`,
  `BipartiteMatching.bipartiteRelFixedSizeMatchings`,
  `BipartiteMatching.exists_bipartiteRel_matching_distribution`: marginal-preserving probability
  distributions on fixed-cardinality matchings for multigraphs and finite bipartite relations.
- `BipartiteMatching.c4HalfWeight`, `BipartiteMatching.k3DisjointEdge`,
  `BipartiteMatching.IsK3DisjointEdgeMatching`,
  `BipartiteMatching.not_exists_k3DisjointEdge_matching_distribution`,
  `BipartiteMatching.not_exists_fixedSize_matching_distribution_three_fourths`: `[Nontrivial]`
  positive witness and sharpness counterexamples for bipartiteness and weight-sum integrality.

## References

* Cosmin Pohoata, Dmitriy Zakharov, *On the number of high-dimensional partitions*,
  arXiv:2112.02436 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace BipartiteMatching

/-! ### Core definitions: matchings, indicators, and fixed-size fractional matching polytopes -/

section CoreDefs
variable {E A B : Type*}

/-- A finite edge set `M : Finset E` in a bipartite multigraph with endpoint maps `fst : E → A` and
`snd : E → B` is a matching if `fst` and `snd` are both injective on `M`. -/
def IsMatching (fst : E → A) (snd : E → B) (M : Finset E) : Prop :=
  (M : Set E).InjOn fst ∧ (M : Set E).InjOn snd

/-- Definitional equality for `BipartiteMatching.IsMatching`. -/
lemma isMatching_def (fst : E → A) (snd : E → B) (M : Finset E) :
    IsMatching fst snd M = ((M : Set E).InjOn fst ∧ (M : Set E).InjOn snd) := rfl

@[simp, grind =]
theorem isMatching_iff {fst : E → A} {snd : E → B} {M : Finset E} :
    IsMatching fst snd M ↔ (M : Set E).InjOn fst ∧ (M : Set E).InjOn snd := Iff.rfl

/-- The empty edge set is a matching in any bipartite multigraph. -/
theorem isMatching_empty (fst : E → A) (snd : E → B) : IsMatching fst snd ∅ := by simp

/-- Any single edge forms a matching in any bipartite multigraph. -/
theorem isMatching_singleton (fst : E → A) (snd : E → B) (e : E) :
    IsMatching fst snd {e} := by simp

/-- Every subset of a matching is a matching. -/
theorem IsMatching.subset {fst : E → A} {snd : E → B} {M N : Finset E}
    (hN : IsMatching fst snd N) (hsub : M ⊆ N) : IsMatching fst snd M :=
  ⟨hN.1.mono (Finset.coe_subset.mpr hsub), hN.2.mono (Finset.coe_subset.mpr hsub)⟩

/-- Swapping the left and right endpoint maps preserves `IsMatching`. -/
theorem IsMatching.symm {fst : E → A} {snd : E → B} {M : Finset E}
    (hM : IsMatching fst snd M) : IsMatching snd fst M := ⟨hM.2, hM.1⟩

/-- Symmetry equivalence for `IsMatching` under swapping `fst` and `snd`. -/
theorem isMatching_comm (fst : E → A) (snd : E → B) (M : Finset E) :
    IsMatching fst snd M ↔ IsMatching snd fst M := ⟨IsMatching.symm, IsMatching.symm⟩

/-- On a finite left vertex set `A`, the cardinality of any matching is at most `Fintype.card A`. -/
theorem IsMatching.card_le_card_left [Fintype A] {fst : E → A} {snd : E → B} {M : Finset E}
    (hM : IsMatching fst snd M) : M.card ≤ Fintype.card A := by
  classical
  exact (Finset.card_image_iff.mpr hM.1).symm.trans_le (Finset.card_le_univ _)

/-- On a finite right vertex set `B`, the cardinality of any matching is at most
`Fintype.card B`. -/
theorem IsMatching.card_le_card_right [Fintype B] {fst : E → A} {snd : E → B} {M : Finset E}
    (hM : IsMatching fst snd M) : M.card ≤ Fintype.card B :=
  hM.symm.card_le_card_left

/-- The finset of all matchings of fixed cardinality `m` in a finite bipartite multigraph with
endpoint maps `fst : E → A` and `snd : E → B`. -/
noncomputable def fixedSizeMatchings [Fintype E] (fst : E → A) (snd : E → B) (m : ℕ) :
    Finset (Finset E) :=
  @Finset.filter (Finset E) (fun M ↦ IsMatching fst snd M ∧ M.card = m)
    (Classical.decPred _) (Finset.univ : Finset E).powerset

/-- Definitional equality for `BipartiteMatching.fixedSizeMatchings`. -/
lemma fixedSizeMatchings_def [Fintype E] (fst : E → A) (snd : E → B) (m : ℕ) :
    fixedSizeMatchings fst snd m =
      @Finset.filter (Finset E) (fun M ↦ IsMatching fst snd M ∧ M.card = m)
        (Classical.decPred _) (Finset.univ : Finset E).powerset := rfl

@[simp, grind =]
theorem mem_fixedSizeMatchings_iff [Fintype E] {fst : E → A} {snd : E → B} {m : ℕ}
    {M : Finset E} :
    M ∈ fixedSizeMatchings fst snd m ↔ IsMatching fst snd M ∧ M.card = m := by
  simp [fixedSizeMatchings_def]

/-- The unique matching of size `0` is the empty edge set. -/
@[simp]
theorem fixedSizeMatchings_zero [Fintype E] (fst : E → A) (snd : E → B) :
    fixedSizeMatchings fst snd 0 = {∅} := by
  ext M
  simp only [mem_fixedSizeMatchings_iff, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨And.right, fun h ↦ ⟨h ▸ isMatching_empty fst snd, h⟩⟩

/-- The `{0, 1}`-valued real indicator vector of a finite edge set `M : Finset E`, taking value `1`
on `M` and `0` outside `M`. -/
noncomputable def matchingIndicator (M : Finset E) : E → ℝ := (M : Set E).indicator 1

/-- Definitional equality for `BipartiteMatching.matchingIndicator`. -/
lemma matchingIndicator_def (M : Finset E) : matchingIndicator M = (M : Set E).indicator 1 := rfl

@[simp, grind =]
theorem matchingIndicator_of_mem {M : Finset E} {e : E} (he : e ∈ M) :
    matchingIndicator M e = 1 :=
  Set.indicator_of_mem (Finset.mem_coe.mpr he) 1

@[simp, grind =]
theorem matchingIndicator_of_notMem {M : Finset E} {e : E} (he : e ∉ M) :
    matchingIndicator M e = 0 :=
  Set.indicator_of_notMem (mt Finset.mem_coe.mp he) 1

/-- Conditional `ite` evaluation of `matchingIndicator` when `E` has decidable equality. -/
theorem matchingIndicator_apply [DecidableEq E] (M : Finset E) (e : E) :
    matchingIndicator M e = if e ∈ M then 1 else 0 := by
  by_cases he : e ∈ M <;> simp [he]

/-- Multiplying a scalar `c` by `matchingIndicator M e` selects `c` when `e ∈ M` and `0`
otherwise. -/
theorem mul_matchingIndicator_eq_ite [DecidableEq E] (c : ℝ) (M : Finset E) (e : E) :
    c * matchingIndicator M e = if e ∈ M then c else 0 := by
  by_cases he : e ∈ M <;> simp [he]

/-- The indicator vector of the empty matching is identically `0`. -/
@[simp]
theorem matchingIndicator_empty : matchingIndicator (∅ : Finset E) = 0 := by ext e; simp

/-- `matchingIndicator` is injective on finite edge sets `Finset E`. -/
theorem matchingIndicator_injective : Function.Injective (matchingIndicator (E := E)) := by
  intro M₁ M₂ h; ext e; constructor <;> intro he <;> by_contra hnot
  · have h10 : (1 : ℝ) = 0 := by simpa [he, hnot] using congrFun h e
    norm_num at h10
  · have h01 : (0 : ℝ) = 1 := by simpa [he, hnot] using congrFun h e
    norm_num at h01

/-- Every coordinate of `matchingIndicator M` is nonnegative. -/
theorem matchingIndicator_nonneg (M : Finset E) (e : E) : 0 ≤ matchingIndicator M e := by
  classical by_cases he : e ∈ M <;> simp [he]

/-- Every coordinate of `matchingIndicator M` is at most `1`. -/
theorem matchingIndicator_le_one (M : Finset E) (e : E) : matchingIndicator M e ≤ 1 := by
  classical by_cases he : e ∈ M <;> simp [he]

/-- Every coordinate of `matchingIndicator M` equals `0` or `1`. -/
theorem matchingIndicator_eq_zero_or_one (M : Finset E) (e : E) :
    matchingIndicator M e = 0 ∨ matchingIndicator M e = 1 := by
  classical
  by_cases he : e ∈ M
  exacts [.inr (matchingIndicator_of_mem he), .inl (matchingIndicator_of_notMem he)]

/-- Every matching indicator vector belongs to the integer lattice `intPoints E`. -/
theorem matchingIndicator_mem_intPoints (M : Finset E) : matchingIndicator M ∈ intPoints E := by
  rw [mem_intPoints_iff]
  intro e
  rcases matchingIndicator_eq_zero_or_one M e with h0 | h1
  exacts [⟨0, by simp [h0]⟩, ⟨1, by simp [h1]⟩]

/-- Summing `matchingIndicator M` over a finite edge type `E` yields `(M.card : ℝ)`. -/
@[simp]
theorem sum_matchingIndicator_eq_card [Fintype E] (M : Finset E) :
    ∑ e : E, matchingIndicator M e = (M.card : ℝ) := by
  classical
  rw [Finset.sum_congr rfl fun e _ ↦ matchingIndicator_apply M e, Finset.sum_boole]
  simp

/-- For any matching `M`, the sum of `matchingIndicator M` over edges incident to a left vertex
`a : A` is at most `1`. -/
theorem sum_matchingIndicator_fst_le_one [Fintype E] {fst : E → A} {snd : E → B}
    {M : Finset E} (hM : IsMatching fst snd M) (a : A) :
    ∑ e : E, {e' : E | fst e' = a}.indicator (matchingIndicator M) e ≤ 1 := by
  classical
  by_cases hex : ∃ e₀ ∈ M, fst e₀ = a
  · obtain ⟨e₀, he₀M, he₀a⟩ := hex
    calc
      ∑ e : E, {e' : E | fst e' = a}.indicator (matchingIndicator M) e
          ≤ ∑ e : E, if e = e₀ then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases he : e = e₀
        · subst he; simp [he₀a, he₀M]
        · by_cases hfa : fst e = a
          · have heM : e ∉ M := fun hm ↦ he (hM.1 hm he₀M (hfa.trans he₀a.symm))
            simp [he, hfa, heM]
          · simp [he, hfa]
      _ = 1 := by simp
  · push Not at hex
    have h0 (e : E) : {e' : E | fst e' = a}.indicator (matchingIndicator M) e = 0 := by
      by_cases hfa : fst e = a
      · have heM : e ∉ M := fun hm ↦ hex e hm hfa
        simp [hfa, heM]
      · simp [hfa]
    simp [h0]

/-- For any matching `M`, the sum of `matchingIndicator M` over edges incident to a right vertex
`b : B` is at most `1`. -/
theorem sum_matchingIndicator_snd_le_one [Fintype E] {fst : E → A} {snd : E → B}
    {M : Finset E} (hM : IsMatching fst snd M) (b : B) :
    ∑ e : E, {e' : E | snd e' = b}.indicator (matchingIndicator M) e ≤ 1 :=
  sum_matchingIndicator_fst_le_one hM.symm b

/-- The fixed-size fractional matching polytope of a finite bipartite multigraph `(fst, snd)` at
cardinality `m : ℕ`, consisting of edge weight vectors `f : E → ℝ` with `0 ≤ f ≤ 1`, vertex loads
at most `1` at every `a : A` and `b : B`, and total weight `∑ e, f e = m`. -/
noncomputable def fixedSizeFractionalMatchingPolytope [Fintype E] (fst : E → A) (snd : E → B)
    (m : ℕ) : Set (E → ℝ) :=
  {f | (∀ e, 0 ≤ f e) ∧ (∀ e, f e ≤ 1) ∧
    (∀ a : A, ∑ e : E, {e' : E | fst e' = a}.indicator f e ≤ 1) ∧
    (∀ b : B, ∑ e : E, {e' : E | snd e' = b}.indicator f e ≤ 1) ∧
    ∑ e : E, f e = (m : ℝ)}

/-- Definitional equality for `BipartiteMatching.fixedSizeFractionalMatchingPolytope`. -/
lemma fixedSizeFractionalMatchingPolytope_def [Fintype E] (fst : E → A) (snd : E → B) (m : ℕ) :
    fixedSizeFractionalMatchingPolytope fst snd m =
      {f | (∀ e, 0 ≤ f e) ∧ (∀ e, f e ≤ 1) ∧
        (∀ a : A, ∑ e : E, {e' : E | fst e' = a}.indicator f e ≤ 1) ∧
        (∀ b : B, ∑ e : E, {e' : E | snd e' = b}.indicator f e ≤ 1) ∧
        ∑ e : E, f e = (m : ℝ)} := rfl

@[simp, grind =]
theorem mem_fixedSizeFractionalMatchingPolytope_iff [Fintype E] {fst : E → A} {snd : E → B}
    {m : ℕ} {f : E → ℝ} :
    f ∈ fixedSizeFractionalMatchingPolytope fst snd m ↔
      (∀ e, 0 ≤ f e) ∧ (∀ e, f e ≤ 1) ∧
        (∀ a : A, ∑ e : E, {e' : E | fst e' = a}.indicator f e ≤ 1) ∧
        (∀ b : B, ∑ e : E, {e' : E | snd e' = b}.indicator f e ≤ 1) ∧
        ∑ e : E, f e = (m : ℝ) := Iff.rfl

private lemma sum_indicator_eq_ite [Fintype E] {V : Type*} [DecidableEq V]
    (ep : E → V) (f : E → ℝ) (v : V) :
    ∑ e : E, {e' : E | ep e' = v}.indicator f e = ∑ e : E, if ep e = v then f e else 0 :=
  Finset.sum_congr rfl fun e _ ↦ by by_cases h : ep e = v <;> simp [h]

private lemma sum_indicator_eq_filter [Fintype E] {V : Type*} [DecidableEq V]
    (ep : E → V) (f : E → ℝ) (v : V) :
    ∑ e : E, {e' : E | ep e' = v}.indicator f e =
      ∑ e ∈ Finset.univ.filter (fun e ↦ ep e = v), f e := by
  rw [sum_indicator_eq_ite, Finset.sum_filter]

/-- Characterization of `fixedSizeFractionalMatchingPolytope` using conditional `ite` sums when `A`
and `B` have decidable equality. -/
theorem mem_fixedSizeFractionalMatchingPolytope_iff_ite [Fintype E] [DecidableEq A] [DecidableEq B]
    {fst : E → A} {snd : E → B} {m : ℕ} {f : E → ℝ} :
    f ∈ fixedSizeFractionalMatchingPolytope fst snd m ↔
      (∀ e, 0 ≤ f e) ∧ (∀ e, f e ≤ 1) ∧
        (∀ a : A, (∑ e : E, if fst e = a then f e else 0) ≤ 1) ∧
        (∀ b : B, (∑ e : E, if snd e = b then f e else 0) ≤ 1) ∧
        ∑ e : E, f e = (m : ℝ) := by
  simp_rw [mem_fixedSizeFractionalMatchingPolytope_iff, sum_indicator_eq_ite]

/-- Characterization of `fixedSizeFractionalMatchingPolytope` using filtered incident-edge sums when
`A` and `B` have decidable equality. -/
theorem mem_fixedSizeFractionalMatchingPolytope_iff_filter [Fintype E] [DecidableEq A]
    [DecidableEq B] {fst : E → A} {snd : E → B} {m : ℕ} {f : E → ℝ} :
    f ∈ fixedSizeFractionalMatchingPolytope fst snd m ↔
      (∀ e, 0 ≤ f e) ∧ (∀ e, f e ≤ 1) ∧
        (∀ a : A, ∑ e ∈ Finset.univ.filter (fun e ↦ fst e = a), f e ≤ 1) ∧
        (∀ b : B, ∑ e ∈ Finset.univ.filter (fun e ↦ snd e = b), f e ≤ 1) ∧
        ∑ e : E, f e = (m : ℝ) := by
  simp_rw [mem_fixedSizeFractionalMatchingPolytope_iff, sum_indicator_eq_filter]

/-- Pointwise upper bounds `f e ≤ 1` follow automatically from nonnegativity `0 ≤ f` and the left
vertex-load constraints, giving a four-condition constructor for
`fixedSizeFractionalMatchingPolytope`. -/
theorem mem_fixedSizeFractionalMatchingPolytope_of_nonneg [Fintype E] {fst : E → A} {snd : E → B}
    {m : ℕ} {f : E → ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hA : ∀ a : A, ∑ e : E, {e' : E | fst e' = a}.indicator f e ≤ 1)
    (hB : ∀ b : B, ∑ e : E, {e' : E | snd e' = b}.indicator f e ≤ 1)
    (hsum : ∑ e : E, f e = (m : ℝ)) :
    f ∈ fixedSizeFractionalMatchingPolytope fst snd m := by
  refine ⟨hf0, fun e₀ ↦ ?_, hA, hB, hsum⟩
  let g : E → ℝ := {e' : E | fst e' = fst e₀}.indicator f
  calc
    f e₀ = g e₀ := by simp [g]
    _ ≤ ∑ e : E, g e := Finset.single_le_sum (f := g)
      (fun e _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf0 _) e) (Finset.mem_univ e₀)
    _ ≤ 1 := hA (fst e₀)

/-- The fixed-size fractional matching polytope is convex. -/
theorem convex_fixedSizeFractionalMatchingPolytope [Fintype E] (fst : E → A) (snd : E → B)
    (m : ℕ) : Convex ℝ (fixedSizeFractionalMatchingPolytope fst snd m) := by
  rintro f ⟨hf0, hf1, hfA, hfB, hfs⟩ g ⟨hg0, hg1, hgA, hgB, hgs⟩ u v hu hv huv
  refine ⟨fun e ↦ add_nonneg (mul_nonneg hu (hf0 e)) (mul_nonneg hv (hg0 e)),
    fun e ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hf1 e, hg1 e],
    fun a ↦ ?_, fun b ↦ ?_, ?_⟩
  · classical
    have hind (e : E) :
        {e' : E | fst e' = a}.indicator (u • f + v • g) e =
          u * {e' : E | fst e' = a}.indicator f e +
            v * {e' : E | fst e' = a}.indicator g e := by
      by_cases h : fst e = a <;> simp [h]
    simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hfA a, hgA a]
  · classical
    have hind (e : E) :
        {e' : E | snd e' = b}.indicator (u • f + v • g) e =
          u * {e' : E | snd e' = b}.indicator f e +
            v * {e' : E | snd e' = b}.indicator g e := by
      by_cases h : snd e = b <;> simp [h]
    simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hfB b, hgB b]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hfs, hgs]
    rw [← add_mul, huv, one_mul]

/-- The fixed-size fractional matching polytope is bounded in `E → ℝ`. -/
theorem isBounded_fixedSizeFractionalMatchingPolytope [Fintype E] (fst : E → A) (snd : E → B)
    (m : ℕ) : Bornology.IsBounded (fixedSizeFractionalMatchingPolytope fst snd m) := by
  refine (isCompact_univ_pi fun _ : E ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset ?_
  rintro f ⟨hf0, hf1, -, -, -⟩ e -
  exact ⟨hf0 e, hf1 e⟩

/-- For every `M ∈ fixedSizeMatchings fst snd m`, its `{0, 1}` indicator belongs to
`fixedSizeFractionalMatchingPolytope fst snd m`. -/
theorem matchingIndicator_mem_fixedSizeFractionalMatchingPolytope [Fintype E] {fst : E → A}
    {snd : E → B} {m : ℕ} {M : Finset E} (hM : M ∈ fixedSizeMatchings fst snd m) :
    matchingIndicator M ∈ fixedSizeFractionalMatchingPolytope fst snd m := by
  obtain ⟨hm, hcard⟩ := mem_fixedSizeMatchings_iff.mp hM
  exact ⟨matchingIndicator_nonneg M, matchingIndicator_le_one M,
    sum_matchingIndicator_fst_le_one hm, sum_matchingIndicator_snd_le_one hm, by simp [hcard]⟩

/-- The finset of all matchings of fixed cardinality `m` contained in a finite bipartite edge
relation `G : Finset (A × B)`. -/
noncomputable def bipartiteRelFixedSizeMatchings (G : Finset (A × B)) (m : ℕ) :
    Finset (Finset (A × B)) :=
  @Finset.filter (Finset (A × B)) (fun M ↦ IsMatching Prod.fst Prod.snd M ∧ M.card = m)
    (Classical.decPred _) G.powerset

/-- Definitional equality for `BipartiteMatching.bipartiteRelFixedSizeMatchings`. -/
lemma bipartiteRelFixedSizeMatchings_def (G : Finset (A × B)) (m : ℕ) :
    bipartiteRelFixedSizeMatchings G m =
      @Finset.filter (Finset (A × B)) (fun M ↦ IsMatching Prod.fst Prod.snd M ∧ M.card = m)
        (Classical.decPred _) G.powerset := rfl

@[simp, grind =]
theorem mem_bipartiteRelFixedSizeMatchings_iff {G : Finset (A × B)} {m : ℕ}
    {M : Finset (A × B)} :
    M ∈ bipartiteRelFixedSizeMatchings G m ↔
      M ⊆ G ∧ IsMatching Prod.fst Prod.snd M ∧ M.card = m := by
  simp [bipartiteRelFixedSizeMatchings_def, and_assoc]

end CoreDefs

/-! ### Bipartite multigraph incidence unimodularity and fixed-size integer-hull exactness -/

section PolytopeIntegrality
variable {E A B : Type*}

/-- The unoriented vertex-edge incidence matrix of a bipartite multigraph with endpoint maps
`fst : E → A` and `snd : E → B` over `R`, indexed by `(A ⊕ B) × E`. -/
def incMatrix (R : Type*) [Zero R] [One R] [DecidableEq A] [DecidableEq B]
    (fst : E → A) (snd : E → B) : Matrix (A ⊕ B) E R :=
  Matrix.of fun v e ↦
    match v with
    | Sum.inl a => if fst e = a then 1 else 0
    | Sum.inr b => if snd e = b then 1 else 0

/-- Definitional equality for `BipartiteMatching.incMatrix`. -/
lemma incMatrix_def (R : Type*) [Zero R] [One R] [DecidableEq A] [DecidableEq B]
    (fst : E → A) (snd : E → B) :
    incMatrix R fst snd = Matrix.of fun v e ↦
      match v with
      | Sum.inl a => if fst e = a then 1 else 0
      | Sum.inr b => if snd e = b then 1 else 0 := rfl

@[simp, grind =]
theorem incMatrix_apply_inl (R : Type*) [Zero R] [One R] [DecidableEq A] [DecidableEq B]
    (fst : E → A) (snd : E → B) (a : A) (e : E) :
    incMatrix R fst snd (Sum.inl a) e = if fst e = a then 1 else 0 := rfl

@[simp, grind =]
theorem incMatrix_apply_inr (R : Type*) [Zero R] [One R] [DecidableEq A] [DecidableEq B]
    (fst : E → A) (snd : E → B) (b : B) (e : E) :
    incMatrix R fst snd (Sum.inr b) e = if snd e = b then 1 else 0 := rfl

/-- Mapping `incMatrix ℤ fst snd` along `Int.castRingHom R` recovers `incMatrix R fst snd`. -/
theorem map_intCast_incMatrix (R : Type*) [Ring R] [DecidableEq A] [DecidableEq B]
    (fst : E → A) (snd : E → B) :
    (incMatrix ℤ fst snd).map (Int.castRingHom R) = incMatrix R fst snd := by
  ext v e
  cases v with
  | inl a => by_cases h : fst e = a <;> simp [h]
  | inr b => by_cases h : snd e = b <;> simp [h]

private lemma incMatrix_ne_zero_iff [DecidableEq A] [DecidableEq B]
    {fst : E → A} {snd : E → B} {v : A ⊕ B} {e : E} :
    incMatrix ℤ fst snd v e ≠ 0 ↔ v = Sum.inl (fst e) ∨ v = Sum.inr (snd e) := by
  cases v with
  | inl a =>
    by_cases h : fst e = a
    · simp [h]
    · simp [h, Ne.symm h]
  | inr b =>
    by_cases h : snd e = b
    · simp [h]
    · simp [h, Ne.symm h]

/-- **Total unimodularity of bipartite multigraph incidence matrices.** For any bipartite multigraph
`(fst : E → A, snd : E → B)` on arbitrary (possibly infinite) vertex and edge types and any
commutative ring `R`, `incMatrix R fst snd` is totally unimodular. -/
theorem isTotallyUnimodular_incMatrix (R : Type*) [CommRing R] [DecidableEq A] [DecidableEq B]
    (fst : E → A) (snd : E → B) : (incMatrix R fst snd).IsTotallyUnimodular := by
  rw [← map_intCast_incMatrix R fst snd]
  refine Matrix.isTotallyUnimodular_map_intCast_of_row_bipartition R ?_ ?_
    (Set.range Sum.inl) ?_ ?_
  · intro v e
    cases v with
    | inl a =>
      by_cases h : fst e = a
      exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
    | inr b =>
      by_cases h : snd e = b
      exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
  · intro e v₁ v₂ v₃ hv₁ hv₂ hv₃
    rw [incMatrix_ne_zero_iff] at hv₁ hv₂ hv₃
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;>
      rcases hv₃ with rfl | rfl <;> tauto
  · intro e v₁ v₂ hne hv₁ heq
    have hv₂ : incMatrix ℤ fst snd v₂ e ≠ 0 := heq ▸ hv₁
    rw [incMatrix_ne_zero_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    exacts [False.elim (hne rfl), by simp, by simp, False.elim (hne rfl)]
  · intro e v₁ v₂ _ hv₁ _
    have h1 : incMatrix ℤ fst snd v₁ e = 1 := by
      rcases incMatrix_ne_zero_iff.mp hv₁ with rfl | rfl <;> simp
    have h2 : 0 ≤ incMatrix ℤ fst snd v₂ e := by
      cases v₂ with
      | inl a => by_cases h : fst e = a <;> simp [h]
      | inr b => by_cases h : snd e = b <;> simp [h]
    omega

private lemma injOn_of_sum_indicator_matchingIndicator_le_one [Fintype E] {V : Type*}
    {ep : E → V} {M : Finset E}
    (hV : ∀ v : V, ∑ e : E, {e' : E | ep e' = v}.indicator (matchingIndicator M) e ≤ 1) :
    (M : Set E).InjOn ep := by
  intro e₁ he₁ e₂ he₂ heq
  classical
  by_contra hne
  have hle := hV (ep e₁)
  have h2 : (2 : ℝ) ≤ ∑ e : E, {e' : E | ep e' = ep e₁}.indicator (matchingIndicator M) e := by
    calc
      (2 : ℝ) = ∑ e ∈ ({e₁, e₂} : Finset E),
          {e' : E | ep e' = ep e₁}.indicator (matchingIndicator M) e := by
        rw [Finset.sum_pair hne]
        simp [Finset.mem_coe.mp he₁, Finset.mem_coe.mp he₂, heq]
        norm_num
      _ ≤ ∑ e : E, {e' : E | ep e' = ep e₁}.indicator (matchingIndicator M) e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ matchingIndicator_nonneg M _) e
  linarith

/-- The indicator vector `matchingIndicator M` lies in
`fixedSizeFractionalMatchingPolytope fst snd m` iff `M ∈ fixedSizeMatchings fst snd m`. -/
theorem matchingIndicator_mem_fixedSizeFractionalMatchingPolytope_iff [Fintype E]
    {fst : E → A} {snd : E → B} {m : ℕ} {M : Finset E} :
    matchingIndicator M ∈ fixedSizeFractionalMatchingPolytope fst snd m ↔
      M ∈ fixedSizeMatchings fst snd m := by
  refine ⟨fun ⟨_, _, hA, hB, hsum⟩ ↦ mem_fixedSizeMatchings_iff.mpr
    ⟨⟨injOn_of_sum_indicator_matchingIndicator_le_one hA,
      injOn_of_sum_indicator_matchingIndicator_le_one hB⟩, ?_⟩,
    matchingIndicator_mem_fixedSizeFractionalMatchingPolytope⟩
  rw [sum_matchingIndicator_eq_card] at hsum
  exact Nat.cast_injective hsum

/-- The integer lattice points inside `fixedSizeFractionalMatchingPolytope fst snd m` are precisely
the `{0, 1}` indicator vectors of matchings in `fixedSizeMatchings fst snd m`. -/
theorem fixedSizeFractionalMatchingPolytope_inter_intPoints [Fintype E]
    (fst : E → A) (snd : E → B) (m : ℕ) :
    fixedSizeFractionalMatchingPolytope fst snd m ∩ intPoints E =
      matchingIndicator '' (fixedSizeMatchings fst snd m : Set (Finset E)) := by
  ext f
  constructor
  · rintro ⟨hfP, hfZ⟩
    classical
    rcases hfP with ⟨hf0, hf1, hfA, hfB, hfs⟩
    let M : Finset E := Finset.univ.filter fun e ↦ f e = 1
    have hf_eq : f = matchingIndicator M := by
      ext e
      obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hfZ e
      have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hf0 e : (0 : ℝ) ≤ (z : ℝ))
      have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ hf1 e : (z : ℝ) ≤ 1)
      have hzo : z = 0 ∨ z = 1 := by omega
      rcases hzo with rfl | rfl
      · have hfe0 : f e = 0 := by simpa using hz.symm
        simp [M, hfe0]
      · have hfe1 : f e = 1 := by simpa using hz.symm
        simp [M, hfe1]
    have hMP : matchingIndicator M ∈ fixedSizeFractionalMatchingPolytope fst snd m :=
      hf_eq ▸ ⟨hf0, hf1, hfA, hfB, hfs⟩
    exact ⟨M, Finset.mem_coe.mpr
      (matchingIndicator_mem_fixedSizeFractionalMatchingPolytope_iff.mp hMP), hf_eq.symm⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨matchingIndicator_mem_fixedSizeFractionalMatchingPolytope (Finset.mem_coe.mp hM),
      matchingIndicator_mem_intPoints M⟩

private lemma sum_active_left_fibers [Fintype E] [DecidableEq A] (fst : E → A) (f : E → ℝ) :
    (∑ a : Finset.univ.image fst, ∑ e : E, if fst e = a.val then f e else 0) = ∑ e : E, f e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let a₀ : Finset.univ.image fst := ⟨fst e, Finset.mem_image_of_mem fst (Finset.mem_univ e)⟩
  rw [Finset.sum_eq_single a₀]
  · simp [a₀]
  · intro a _ hne
    have hval : fst e ≠ a.val := fun h ↦ hne (Subtype.ext h.symm)
    simp [hval]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ a₀))

/-- **Integer-hull exactness of the fixed-size bipartite fractional matching polytope.** For any
finite edge type `E`, arbitrary (possibly infinite) vertex types `A` and `B`, endpoint maps
`fst : E → A` and `snd : E → B`, and `m : ℕ`, the integer hull of
`fixedSizeFractionalMatchingPolytope fst snd m` coincides with the polytope itself. -/
theorem integerHull_fixedSizeFractionalMatchingPolytope_eq [Fintype E]
    (fst : E → A) (snd : E → B) (m : ℕ) :
    integerHull (fixedSizeFractionalMatchingPolytope fst snd m) =
      fixedSizeFractionalMatchingPolytope fst snd m := by
  classical
  let P := fixedSizeFractionalMatchingPolytope fst snd m
  refine Set.Subset.antisymm
    (integerHull_subset_of_convex (convex_fixedSizeFractionalMatchingPolytope fst snd m)) ?_
  let A' : Finset A := Finset.univ.image fst
  let B' : Finset B := Finset.univ.image snd
  let colLeft : E ⊕ A' → A' :=
    Sum.elim (fun e ↦ ⟨fst e, Finset.mem_image_of_mem fst (Finset.mem_univ e)⟩) id
  let colRight : E ⊕ A' → B' ⊕ Unit :=
    Sum.elim (fun e ↦ Sum.inl ⟨snd e, Finset.mem_image_of_mem snd (Finset.mem_univ e)⟩)
      (fun _ ↦ Sum.inr ())
  let C : Matrix (A' ⊕ (B' ⊕ Unit)) (E ⊕ A') ℤ := incMatrix ℤ colLeft colRight
  let b₁ : A' ⊕ (B' ⊕ Unit) → ℤ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ (A'.card : ℤ) - (m : ℤ)))
  let b₂ : A' ⊕ (B' ⊕ Unit) → ℤ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ (A'.card : ℤ) - (m : ℤ)))
  let Q : Set (E ⊕ A' → ℝ) :=
    {z | (fun _ : E ⊕ A' ↦ ((0 : ℤ) : ℝ)) ≤ z ∧
      z ≤ (fun _ : E ⊕ A' ↦ ((1 : ℤ) : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ C.map (Int.cast : ℤ → ℝ) *ᵥ z ∧
      C.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun i ↦ (b₂ i : ℝ))}
  let π : (E ⊕ A' → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun z e ↦ z (Sum.inl e), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrow_inl (z : E ⊕ A' → ℝ) (a : A') :
      (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inl a) =
        (∑ e : E, if fst e = a.val then z (Sum.inl e) else 0) + z (Sum.inr a) := by
    simp only [C, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      incMatrix_apply_inl, colLeft, Sum.elim_inl, Sum.elim_inr, id_eq, apply_ite,
      Int.cast_one, Int.cast_zero]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h : fst e = a.val <;> simp [Subtype.ext_iff, h]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro a₂ _ hne; simp [hne]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ a))
  have hrow_inr_inl (z : E ⊕ A' → ℝ) (b : B') :
      (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inl b)) =
        ∑ e : E, if snd e = b.val then z (Sum.inl e) else 0 := by
    simp [C, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, colRight, Subtype.ext_iff, apply_ite]
  have hrow_inr_inr (z : E ⊕ A' → ℝ) :
      (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inr ())) = ∑ a : A', z (Sum.inr a) := by
    simp [C, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, colRight]
  have hPQ : P = π '' Q := by
    ext f
    constructor
    · intro hf
      rcases mem_fixedSizeFractionalMatchingPolytope_iff_ite.mp hf with
        ⟨hf0, hf1, hfA, hfB, hfs⟩
      let z : E ⊕ A' → ℝ :=
        Sum.elim f fun a ↦ 1 - ∑ e : E, if fst e = a.val then f e else 0
      have hsum_y : ∑ a : A', z (Sum.inr a) = (A'.card : ℝ) - (m : ℝ) := by
        simp only [z, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, mul_one]
        rw [show (∑ a : A', ∑ e : E, if fst e = a.val then f e else 0) = ∑ e : E, f e from
          sum_active_left_fibers fst f, hfs]
      refine ⟨z, ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩
      · cases j with
        | inl e => simpa [z] using hf0 e
        | inr a => simp only [Int.cast_zero, z, Sum.elim_inr, sub_nonneg]; exact hfA a.val
      · cases j with
        | inl e => simpa [z] using hf1 e
        | inr a =>
          have hnonneg : 0 ≤ ∑ e : E, if fst e = a.val then f e else 0 :=
            Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hf0 e; exact le_rfl]
          simp only [Int.cast_one, z, Sum.elim_inr]; linarith
      · rcases i with a | (b | ⟨⟩)
        · rw [hrow_inl]; simp [b₁, z]
        · rw [hrow_inr_inl]
          simp only [b₁, Sum.elim_inr, Sum.elim_inl, Int.cast_zero, z]
          exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hf0 e; exact le_rfl]
        · change ((b₁ (Sum.inr (Sum.inr ())) : ℤ) : ℝ) ≤
            (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inr ()))
          rw [hrow_inr_inr, hsum_y]; simp [b₁]
      · rcases i with a | (b | ⟨⟩)
        · rw [hrow_inl]; simp [b₂, z]
        · change (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inl b)) ≤
            ((b₂ (Sum.inr (Sum.inl b)) : ℤ) : ℝ)
          rw [hrow_inr_inl]; simpa [b₂, z] using hfB b.val
        · change (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inr ())) ≤
            ((b₂ (Sum.inr (Sum.inr ())) : ℤ) : ℝ)
          rw [hrow_inr_inr, hsum_y]; simp [b₂]
    · rintro ⟨z, ⟨hz0, hz1, hzb₁, hzb₂⟩, rfl⟩
      rw [mem_fixedSizeFractionalMatchingPolytope_iff_ite]
      have hπ (e : E) : π z e = z (Sum.inl e) := rfl
      simp_rw [hπ]
      have hf0 (e : E) : 0 ≤ z (Sum.inl e) := by simpa using hz0 (Sum.inl e)
      have hf1 (e : E) : z (Sum.inl e) ≤ 1 := by simpa using hz1 (Sum.inl e)
      have hy0 (a : A') : 0 ≤ z (Sum.inr a) := by simpa using hz0 (Sum.inr a)
      have heq_inl (a : A') :
          (∑ e : E, if fst e = a.val then z (Sum.inl e) else 0) + z (Sum.inr a) = 1 := by
        have hlo : 1 ≤ (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inl a) := by
          simpa [b₁] using hzb₁ (Sum.inl a)
        have hhi : (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inl a) ≤ 1 := by
          simpa [b₂] using hzb₂ (Sum.inl a)
        rw [hrow_inl] at hlo hhi; linarith
      have heq_agg : ∑ a : A', z (Sum.inr a) = (A'.card : ℝ) - (m : ℝ) := by
        have hlo : (A'.card : ℝ) - (m : ℝ) ≤
            (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inr ())) := by
          simpa [b₁] using hzb₁ (Sum.inr (Sum.inr ()))
        have hhi : (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inr ())) ≤
            (A'.card : ℝ) - (m : ℝ) := by
          simpa [b₂] using hzb₂ (Sum.inr (Sum.inr ()))
        rw [hrow_inr_inr] at hlo hhi; linarith
      refine ⟨hf0, hf1, fun a ↦ ?_, fun b ↦ ?_, ?_⟩
      · by_cases ha : a ∈ A'
        · have heq := heq_inl ⟨a, ha⟩
          have hy := hy0 ⟨a, ha⟩
          dsimp at heq
          linarith
        · have h0 (e : E) : fst e ≠ a := fun h ↦
            ha (h ▸ Finset.mem_image_of_mem fst (Finset.mem_univ e))
          simp [h0]
      · by_cases hb : b ∈ B'
        · have hhi : (C.map (Int.cast : ℤ → ℝ) *ᵥ z) (Sum.inr (Sum.inl ⟨b, hb⟩)) ≤ 1 := by
            simpa [b₂] using hzb₂ (Sum.inr (Sum.inl ⟨b, hb⟩))
          rw [hrow_inr_inl] at hhi
          exact hhi
        · have h0 (e : E) : snd e ≠ b := fun h ↦
            hb (h ▸ Finset.mem_image_of_mem snd (Finset.mem_univ e))
          simp [h0]
      · have hsum_all :
            ∑ a : A', ((∑ e : E, if fst e = a.val then z (Sum.inl e) else 0) + z (Sum.inr a)) =
              (A'.card : ℝ) := by simp [heq_inl]
        rw [Finset.sum_add_distrib,
          show (∑ a : A', ∑ e : E, if fst e = a.val then z (Sum.inl e) else 0) =
            ∑ e : E, z (Sum.inl e) from sum_active_left_fibers fst fun e ↦ z (Sum.inl e),
          heq_agg] at hsum_all
        linarith
  have hQ_hull : integerHull Q = Q :=
    (isTotallyUnimodular_incMatrix ℤ colLeft colRight).integerHull_box_inter_eq
      (fun _ ↦ 0) (fun _ ↦ 1) b₁ b₂
  have himg_sub : π '' (Q ∩ intPoints (E ⊕ A')) ⊆ P ∩ intPoints E := by
    rintro _ ⟨z, ⟨hzQ, hzZ⟩, rfl⟩
    exact ⟨hPQ ▸ ⟨z, hzQ, rfl⟩, mem_intPoints_iff.mpr fun e ↦ mem_intPoints_iff.mp hzZ (Sum.inl e)⟩
  calc
    P = π '' Q := hPQ
    _ = π '' convexHull ℝ (Q ∩ intPoints (E ⊕ A')) := by rw [← integerHull_def, hQ_hull]
    _ = convexHull ℝ (π '' (Q ∩ intPoints (E ⊕ A'))) := π.image_convexHull _
    _ ⊆ convexHull ℝ (P ∩ intPoints E) := convexHull_mono himg_sub
    _ = integerHull P := (integerHull_def P).symm

/-- **Convex-hull generation of the fixed-size bipartite fractional matching polytope.** Every
fractional matching in `fixedSizeFractionalMatchingPolytope fst snd m` lies in the convex hull of
the indicator vectors of matchings in `fixedSizeMatchings fst snd m`, and conversely. -/
theorem fixedSizeFractionalMatchingPolytope_eq_convexHull [Fintype E]
    (fst : E → A) (snd : E → B) (m : ℕ) :
    fixedSizeFractionalMatchingPolytope fst snd m =
      convexHull ℝ (matchingIndicator '' (fixedSizeMatchings fst snd m : Set (Finset E))) := by
  rw [← integerHull_fixedSizeFractionalMatchingPolytope_eq fst snd m, integerHull_def,
    fixedSizeFractionalMatchingPolytope_inter_intPoints]

/-- **Extreme-point characterization of the fixed-size bipartite fractional matching polytope.**
The extreme points of `fixedSizeFractionalMatchingPolytope fst snd m` are precisely the `{0, 1}`
indicator vectors of matchings in `fixedSizeMatchings fst snd m`. -/
theorem extremePoints_fixedSizeFractionalMatchingPolytope_eq [Fintype E]
    (fst : E → A) (snd : E → B) (m : ℕ) :
    Set.extremePoints ℝ (fixedSizeFractionalMatchingPolytope fst snd m) =
      matchingIndicator '' (fixedSizeMatchings fst snd m : Set (Finset E)) := by
  refine Set.Subset.antisymm ?_ ?_
  · conv_lhs => rw [fixedSizeFractionalMatchingPolytope_eq_convexHull fst snd m]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨M, hM, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨matchingIndicator_mem_fixedSizeFractionalMatchingPolytope (Finset.mem_coe.mp hM),
      fun x hx y hy hseg ↦ ?_⟩
    rw [openSegment_eq_image] at hseg
    obtain ⟨t, ⟨ht0, ht1⟩, htxy⟩ := hseg
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    rcases hx with ⟨hx0, hx1, -, -, -⟩
    rcases hy with ⟨hy0, hy1, -, -, -⟩
    ext e
    have hcomb : (1 - t) * x e + t * y e = matchingIndicator M e := by
      simpa [AffineMap.lineMap_apply_module] using congrFun htxy e
    rcases matchingIndicator_eq_zero_or_one M e with h0 | h1
    · rw [h0] at hcomb ⊢; nlinarith [hx0 e, hy0 e]
    · rw [h1] at hcomb ⊢; nlinarith [hx1 e, hy1 e]

end PolytopeIntegrality

/-! ### Marginal-preserving probability distributions on fixed-size matchings -/

section MarginalDistributions
variable {E A B : Type*}

/-- **Marginal-preserving probability distribution on fixed-size matchings.** Every vector
`f ∈ fixedSizeFractionalMatchingPolytope fst snd m` is realized as the edge-inclusion marginals of a
probability distribution `μ : Finset E → ℝ` supported on `fixedSizeMatchings fst snd m`. -/
theorem exists_matching_distribution_of_mem_polytope [Fintype E] {fst : E → A} {snd : E → B}
    {m : ℕ} {f : E → ℝ} (hf : f ∈ fixedSizeFractionalMatchingPolytope fst snd m) :
    ∃ μ : Finset E → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings fst snd m) ∧
      ∑ M ∈ fixedSizeMatchings fst snd m, μ M = 1 ∧
      ∀ e : E, ∑ M ∈ fixedSizeMatchings fst snd m, μ M * matchingIndicator M e = f e := by
  classical
  let S : Finset (Finset E) := fixedSizeMatchings fst snd m
  let T : Finset (E → ℝ) := S.image matchingIndicator
  have hfT : f ∈ convexHull ℝ (T : Set (E → ℝ)) := by
    rw [Finset.coe_image, ← fixedSizeFractionalMatchingPolytope_eq_convexHull fst snd m]
    exact hf
  obtain ⟨w, hw0, hw1, hwf⟩ := Finset.mem_convexHull'.mp hfT
  let μ : Finset E → ℝ := fun M ↦ if M ∈ S then w (matchingIndicator M) else 0
  refine ⟨μ, fun M ↦ ?_, fun M hne ↦ ?_, ?_, fun e ↦ ?_⟩
  · by_cases hM : M ∈ S
    · simp only [μ, hM, ↓reduceIte]; exact hw0 _ (Finset.mem_image_of_mem matchingIndicator hM)
    · simp [μ, hM]
  · by_contra hnot
    have hnotS : M ∉ S := hnot
    exact hne (by simp [μ, hnotS])
  · calc
      ∑ M ∈ S, μ M = ∑ M ∈ S, w (matchingIndicator M) :=
        Finset.sum_congr rfl fun M hM ↦ by simp [μ, hM]
      _ = ∑ y ∈ T, w y := (Finset.sum_image matchingIndicator_injective.injOn).symm
      _ = 1 := hw1
  · have hfe := congrFun hwf e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hfe
    calc
      ∑ M ∈ S, μ M * matchingIndicator M e =
          ∑ M ∈ S, w (matchingIndicator M) * matchingIndicator M e :=
        Finset.sum_congr rfl fun M hM ↦ by simp [μ, hM]
      _ = ∑ y ∈ T, w y * y e :=
        (Finset.sum_image (f := fun y : E → ℝ ↦ w y * y e)
          matchingIndicator_injective.injOn).symm
      _ = f e := hfe

/-- **Exact equivalence between the fixed-size fractional matching polytope and marginal-preserving
matching distributions.** A vector `f : E → ℝ` belongs to
`fixedSizeFractionalMatchingPolytope fst snd m` if and only if there exists a probability
distribution `μ` supported on `fixedSizeMatchings fst snd m` with edge marginals `f`. -/
theorem mem_fixedSizeFractionalMatchingPolytope_iff_exists_distribution [Fintype E]
    {fst : E → A} {snd : E → B} {m : ℕ} {f : E → ℝ} :
    f ∈ fixedSizeFractionalMatchingPolytope fst snd m ↔
      ∃ μ : Finset E → ℝ,
        (∀ M, 0 ≤ μ M) ∧
        (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings fst snd m) ∧
        ∑ M ∈ fixedSizeMatchings fst snd m, μ M = 1 ∧
        ∀ e : E, ∑ M ∈ fixedSizeMatchings fst snd m, μ M * matchingIndicator M e = f e := by
  refine ⟨exists_matching_distribution_of_mem_polytope, ?_⟩
  rintro ⟨μ, hμ0, -, hμ1, hmarg⟩
  have hf_eq : f = ∑ M ∈ fixedSizeMatchings fst snd m, μ M • matchingIndicator M := by
    ext e; simpa [Finset.sum_apply, smul_eq_mul] using (hmarg e).symm
  rw [hf_eq]
  exact (convex_fixedSizeFractionalMatchingPolytope fst snd m).sum_mem
    (fun M _ ↦ hμ0 M) hμ1 fun M hM ↦ matchingIndicator_mem_fixedSizeFractionalMatchingPolytope hM

/-- **Marginal-preserving probability distribution on fixed-size matchings (unpacked hypotheses).**
If `f : E → ℝ` is nonnegative, has vertex loads at most `1` on `A` and `B`, and sums to `(m : ℝ)`,
then there exists a probability distribution `μ` supported on `fixedSizeMatchings fst snd m` whose
edge-inclusion probability at each `e : E` equals `f e`. -/
theorem exists_matching_distribution [Fintype E] {fst : E → A} {snd : E → B} {m : ℕ} {f : E → ℝ}
    (hf0 : ∀ e, 0 ≤ f e)
    (hA : ∀ a : A, ∑ e : E, {e' : E | fst e' = a}.indicator f e ≤ 1)
    (hB : ∀ b : B, ∑ e : E, {e' : E | snd e' = b}.indicator f e ≤ 1)
    (hsum : ∑ e : E, f e = (m : ℝ)) :
    ∃ μ : Finset E → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings fst snd m) ∧
      ∑ M ∈ fixedSizeMatchings fst snd m, μ M = 1 ∧
      ∀ e : E, ∑ M ∈ fixedSizeMatchings fst snd m, μ M * matchingIndicator M e = f e :=
  exists_matching_distribution_of_mem_polytope
    (mem_fixedSizeFractionalMatchingPolytope_of_nonneg hf0 hA hB hsum)

/-- Conditional `ite` form of `exists_matching_distribution` when `E`, `A`, and `B` have decidable
equality. -/
theorem exists_matching_distribution_ite [Fintype E] [DecidableEq E] [DecidableEq A]
    [DecidableEq B] {fst : E → A} {snd : E → B} {m : ℕ} {f : E → ℝ}
    (hf0 : ∀ e, 0 ≤ f e)
    (hA : ∀ a : A, (∑ e : E, if fst e = a then f e else 0) ≤ 1)
    (hB : ∀ b : B, (∑ e : E, if snd e = b then f e else 0) ≤ 1)
    (hsum : ∑ e : E, f e = (m : ℝ)) :
    ∃ μ : Finset E → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings fst snd m) ∧
      ∑ M ∈ fixedSizeMatchings fst snd m, μ M = 1 ∧
      (∀ e : E, (∑ M ∈ fixedSizeMatchings fst snd m, if e ∈ M then μ M else 0) = f e) ∧
      ∀ e : E, ∑ M ∈ fixedSizeMatchings fst snd m, μ M * matchingIndicator M e = f e := by
  obtain ⟨μ, hμ0, hsupp, hμ1, hmarg⟩ :=
    exists_matching_distribution (fst := fst) (snd := snd) hf0
      (fun a ↦ by rw [sum_indicator_eq_ite]; exact hA a)
      (fun b ↦ by rw [sum_indicator_eq_ite]; exact hB b) hsum
  refine ⟨μ, hμ0, hsupp, hμ1, fun e ↦ ?_, hmarg⟩
  simpa only [mul_matchingIndicator_eq_ite] using hmarg e

/-- Filtered-sum form of `exists_matching_distribution` when `E`, `A`, and `B` have decidable
equality. -/
theorem exists_matching_distribution_filter [Fintype E] [DecidableEq E] [DecidableEq A]
    [DecidableEq B] {fst : E → A} {snd : E → B} {m : ℕ} {f : E → ℝ}
    (hf0 : ∀ e, 0 ≤ f e)
    (hA : ∀ a : A, ∑ e ∈ Finset.univ.filter (fun e ↦ fst e = a), f e ≤ 1)
    (hB : ∀ b : B, ∑ e ∈ Finset.univ.filter (fun e ↦ snd e = b), f e ≤ 1)
    (hsum : ∑ e : E, f e = (m : ℝ)) :
    ∃ μ : Finset E → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings fst snd m) ∧
      ∑ M ∈ fixedSizeMatchings fst snd m, μ M = 1 ∧
      (∀ e : E, (∑ M ∈ fixedSizeMatchings fst snd m, if e ∈ M then μ M else 0) = f e) ∧
      ∀ e : E, ∑ M ∈ fixedSizeMatchings fst snd m, μ M * matchingIndicator M e = f e :=
  exists_matching_distribution_ite hf0
    (fun a ↦ by have ha := hA a; rwa [Finset.sum_filter] at ha)
    (fun b ↦ by have hb := hB b; rwa [Finset.sum_filter] at hb) hsum

private lemma map_subtype_filter_attach [DecidableEq (A × B)] {G M : Finset (A × B)}
    (hMG : M ⊆ G) :
    (G.attach.filter fun x : {e : A × B // e ∈ G} ↦ x.val ∈ M).map
      (Function.Embedding.subtype (· ∈ G)) = M := by
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hmem, heq⟩ ↦ heq ▸ hmem, fun he ↦ ⟨e, hMG he, he, rfl⟩⟩

private lemma filter_attach_mem_map_subtype [DecidableEq (A × B)] (G : Finset (A × B))
    (M₀ : Finset {e : A × B // e ∈ G}) :
    (G.attach.filter fun x : {e : A × B // e ∈ G} ↦
      x.val ∈ M₀.map (Function.Embedding.subtype (· ∈ G))) = M₀ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map,
    Function.Embedding.coe_subtype]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ Subtype.ext heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- **Marginal-preserving distribution on fixed-size matchings of a finite bipartite relation.**
Given an arbitrary finite edge set `G : Finset (A × B)` over arbitrary (possibly infinite) types `A`
and `B` and weights `f : A × B → ℝ` satisfying `0 ≤ f` on `G`, vertex loads at most `1` on `G`, and
`∑ e ∈ G, f e = m`, there exists a probability distribution `μ` supported on
`bipartiteRelFixedSizeMatchings G m` realizing `f e` on every `e ∈ G`. -/
theorem exists_bipartiteRel_matching_distribution {G : Finset (A × B)} {m : ℕ} {f : A × B → ℝ}
    (hf0 : ∀ e ∈ G, 0 ≤ f e)
    (hA : ∀ a : A, ∑ e ∈ G, {e' : A × B | e'.1 = a}.indicator f e ≤ 1)
    (hB : ∀ b : B, ∑ e ∈ G, {e' : A × B | e'.2 = b}.indicator f e ≤ 1)
    (hsum : ∑ e ∈ G, f e = (m : ℝ)) :
    ∃ μ : Finset (A × B) → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ bipartiteRelFixedSizeMatchings G m) ∧
      ∑ M ∈ bipartiteRelFixedSizeMatchings G m, μ M = 1 ∧
      ∀ e ∈ G, ∑ M ∈ bipartiteRelFixedSizeMatchings G m, μ M * matchingIndicator M e = f e := by
  classical
  let E := {e : A × B // e ∈ G}
  let fst₀ : E → A := fun x ↦ x.val.1
  let snd₀ : E → B := fun x ↦ x.val.2
  let f₀ : E → ℝ := fun x ↦ f x.val
  have hA₀ (a : A) : ∑ x : E, {x' : E | fst₀ x' = a}.indicator f₀ x ≤ 1 := by
    rw [Finset.univ_eq_attach]
    have heq : ∑ x ∈ G.attach, {x' : E | fst₀ x' = a}.indicator f₀ x =
        ∑ e ∈ G, {e' : A × B | e'.1 = a}.indicator f e := by
      rw [← Finset.sum_attach G]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : x.val.1 = a <;> simp [fst₀, f₀, h]
    rw [heq]; exact hA a
  have hB₀ (b : B) : ∑ x : E, {x' : E | snd₀ x' = b}.indicator f₀ x ≤ 1 := by
    rw [Finset.univ_eq_attach]
    have heq : ∑ x ∈ G.attach, {x' : E | snd₀ x' = b}.indicator f₀ x =
        ∑ e ∈ G, {e' : A × B | e'.2 = b}.indicator f e := by
      rw [← Finset.sum_attach G]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : x.val.2 = b <;> simp [snd₀, f₀, h]
    rw [heq]; exact hB b
  have hsum₀ : ∑ x : E, f₀ x = (m : ℝ) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach G]
    exact hsum
  obtain ⟨μ₀, hμ₀0, hsupp₀, hμ₀1, hmarg₀⟩ :=
    exists_matching_distribution (fun x : E ↦ hf0 x.val x.property) hA₀ hB₀ hsum₀
  let emb : E ↪ A × B := Function.Embedding.subtype (· ∈ G)
  let φ : Finset E ↪ Finset (A × B) := ⟨fun M₀ ↦ M₀.map emb, Finset.map_injective emb⟩
  let S₀ : Finset (Finset E) := fixedSizeMatchings fst₀ snd₀ m
  have hmap_eq : S₀.map φ = bipartiteRelFixedSizeMatchings G m := by
    ext M
    rw [Finset.mem_map, mem_bipartiteRelFixedSizeMatchings_iff]
    constructor
    · rintro ⟨M₀, hM₀_mem, rfl⟩
      obtain ⟨hM₀, hcard₀⟩ := mem_fixedSizeMatchings_iff.mp hM₀_mem
      refine ⟨fun e he ↦ ?_, ⟨?_, ?_⟩, by simpa [φ] using hcard₀⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp he; exact x.property
      · intro e₁ he₁ e₂ he₂ h12
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
        exact congrArg emb (hM₀.1 hx₁ hx₂ h12)
      · intro e₁ he₁ e₂ he₂ h12
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
        exact congrArg emb (hM₀.2 hx₁ hx₂ h12)
    · rintro ⟨hMG, hM, hcard⟩
      let M₀ : Finset E := G.attach.filter fun x ↦ x.val ∈ M
      have hφM₀ : φ M₀ = M := map_subtype_filter_attach hMG
      refine ⟨M₀, mem_fixedSizeMatchings_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩, hφM₀⟩
      · intro x₁ hx₁ x₂ hx₂ h12
        exact Subtype.ext (hM.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2 h12)
      · intro x₁ hx₁ x₂ hx₂ h12
        exact Subtype.ext (hM.2 (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2 h12)
      · have hcm : (φ M₀).card = M₀.card := Finset.card_map emb
        rw [hφM₀] at hcm
        exact hcm.symm.trans hcard
  let μ : Finset (A × B) → ℝ := fun M ↦
    if hMG : M ⊆ G then
      let M₀ : Finset E := G.attach.filter fun x ↦ x.val ∈ M
      if M₀ ∈ S₀ then μ₀ M₀ else 0
    else 0
  have hμ_φ (M₀ : Finset E) (hM₀ : M₀ ∈ S₀) : μ (φ M₀) = μ₀ M₀ := by
    have hsub : φ M₀ ⊆ G := by
      intro e he; obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp he; exact x.property
    have hpull : (G.attach.filter fun x : E ↦ x.val ∈ φ M₀) = M₀ :=
      filter_attach_mem_map_subtype G M₀
    simp only [μ, hsub, ↓reduceDIte, hpull, hM₀, ↓reduceIte]
  refine ⟨μ, fun M ↦ ?_, fun M hne ↦ ?_, ?_, fun e heG ↦ ?_⟩
  · by_cases hMG : M ⊆ G
    · simp only [μ, hMG, ↓reduceDIte]
      split_ifs <;> [exact hμ₀0 _; exact le_rfl]
    · simp [μ, hMG]
  · by_cases hMG : M ⊆ G
    · let M₀ : Finset E := G.attach.filter fun x ↦ x.val ∈ M
      have hM₀_mem : M₀ ∈ S₀ := by
        by_contra hnot
        exact hne (by simp [μ, hMG, M₀, hnot])
      have hφM₀ : φ M₀ = M := map_subtype_filter_attach hMG
      rw [← hφM₀, ← hmap_eq]
      exact Finset.mem_map_of_mem φ hM₀_mem
    · exact False.elim (hne (by simp [μ, hMG]))
  · rw [← hmap_eq, Finset.sum_map]
    exact (Finset.sum_congr rfl fun M₀ hM₀ ↦ hμ_φ M₀ hM₀).trans hμ₀1
  · rw [← hmap_eq, Finset.sum_map]
    let x : E := ⟨e, heG⟩
    have hind_eq (M₀ : Finset E) : matchingIndicator (φ M₀) e = matchingIndicator M₀ x := by
      by_cases hx : x ∈ M₀
      · have he : e ∈ φ M₀ := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        simp [hx, he]
      · have he : e ∉ φ M₀ := by
          intro hmem
          obtain ⟨y, hy, hy_eq⟩ := Finset.mem_map.mp hmem
          have hyval : y.val = x.val := hy_eq
          exact hx (Subtype.ext hyval ▸ hy)
        simp [hx, he]
    calc
      ∑ M₀ ∈ S₀, μ (φ M₀) * matchingIndicator (φ M₀) e =
          ∑ M₀ ∈ S₀, μ₀ M₀ * matchingIndicator M₀ x :=
        Finset.sum_congr rfl fun M₀ hM₀ ↦ by rw [hμ_φ M₀ hM₀, hind_eq M₀]
      _ = f e := hmarg₀ x

/-- Conditional `ite` form of `exists_bipartiteRel_matching_distribution` when `A` and `B` have
decidable equality. -/
theorem exists_bipartiteRel_matching_distribution_ite [DecidableEq A] [DecidableEq B]
    {G : Finset (A × B)} {m : ℕ} {f : A × B → ℝ}
    (hf0 : ∀ e ∈ G, 0 ≤ f e)
    (hA : ∀ a : A, (∑ e ∈ G, if e.1 = a then f e else 0) ≤ 1)
    (hB : ∀ b : B, (∑ e ∈ G, if e.2 = b then f e else 0) ≤ 1)
    (hsum : ∑ e ∈ G, f e = (m : ℝ)) :
    ∃ μ : Finset (A × B) → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ bipartiteRelFixedSizeMatchings G m) ∧
      ∑ M ∈ bipartiteRelFixedSizeMatchings G m, μ M = 1 ∧
      (∀ e ∈ G, (∑ M ∈ bipartiteRelFixedSizeMatchings G m, if e ∈ M then μ M else 0) = f e) ∧
      ∀ e ∈ G, ∑ M ∈ bipartiteRelFixedSizeMatchings G m, μ M * matchingIndicator M e = f e := by
  have hA' (a : A) : ∑ e ∈ G, {e' : A × B | e'.1 = a}.indicator f e ≤ 1 := by
    refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans_le (hA a)
    by_cases h : e.1 = a <;> simp [h]
  have hB' (b : B) : ∑ e ∈ G, {e' : A × B | e'.2 = b}.indicator f e ≤ 1 := by
    refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans_le (hB b)
    by_cases h : e.2 = b <;> simp [h]
  obtain ⟨μ, hμ0, hsupp, hμ1, hmarg⟩ :=
    exists_bipartiteRel_matching_distribution hf0 hA' hB' hsum
  refine ⟨μ, hμ0, hsupp, hμ1, fun e he ↦ ?_, hmarg⟩
  simpa only [mul_matchingIndicator_eq_ite] using hmarg e he

/-- Filtered-sum form of `exists_bipartiteRel_matching_distribution` when `A` and `B` have decidable
equality. -/
theorem exists_bipartiteRel_matching_distribution_filter [DecidableEq A] [DecidableEq B]
    {G : Finset (A × B)} {m : ℕ} {f : A × B → ℝ}
    (hf0 : ∀ e ∈ G, 0 ≤ f e)
    (hA : ∀ a : A, ∑ e ∈ G.filter (fun e ↦ e.1 = a), f e ≤ 1)
    (hB : ∀ b : B, ∑ e ∈ G.filter (fun e ↦ e.2 = b), f e ≤ 1)
    (hsum : ∑ e ∈ G, f e = (m : ℝ)) :
    ∃ μ : Finset (A × B) → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ bipartiteRelFixedSizeMatchings G m) ∧
      ∑ M ∈ bipartiteRelFixedSizeMatchings G m, μ M = 1 ∧
      (∀ e ∈ G, (∑ M ∈ bipartiteRelFixedSizeMatchings G m, if e ∈ M then μ M else 0) = f e) ∧
      ∀ e ∈ G, ∑ M ∈ bipartiteRelFixedSizeMatchings G m, μ M * matchingIndicator M e = f e :=
  exists_bipartiteRel_matching_distribution_ite hf0
    (fun a ↦ by rw [← Finset.sum_filter]; exact hA a)
    (fun b ↦ by rw [← Finset.sum_filter]; exact hB b) hsum

end MarginalDistributions

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Uniform half-integral weight `1 / 2` on the `4`-cycle / complete bipartite graph
`Fin 2 × Fin 2`. -/
noncomputable def c4HalfWeight : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional equality for `BipartiteMatching.c4HalfWeight`. -/
lemma c4HalfWeight_def : c4HalfWeight = fun _ : Fin 2 × Fin 2 ↦ (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem c4HalfWeight_apply (e : Fin 2 × Fin 2) : c4HalfWeight e = 1 / 2 := rfl

/-- `c4HalfWeight` belongs to the fixed-size-`2` fractional matching polytope on `Fin 2 × Fin 2`. -/
theorem c4HalfWeight_mem_fixedSizeFractionalMatchingPolytope :
    c4HalfWeight ∈ fixedSizeFractionalMatchingPolytope Prod.fst Prod.snd 2 := by
  rw [mem_fixedSizeFractionalMatchingPolytope_iff_ite]
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun a ↦ ?_, fun b ↦ ?_, ?_⟩
  · fin_cases a <;> simp [Fintype.sum_prod_type] <;> norm_num
  · fin_cases b <;> simp [Fintype.sum_prod_type]
  · norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `c4HalfWeight` is strictly fractional (`∉ intPoints (Fin 2 × Fin 2)`). -/
theorem c4HalfWeight_notMem_intPoints : c4HalfWeight ∉ intPoints (Fin 2 × Fin 2) := by
  intro h
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h (0, 0)
  have h2 : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast; linarith [c4HalfWeight_apply (0, 0) ▸ hz]
  have heq : 2 * z = 1 := Int.cast_injective h2
  omega

/-- Nontrivial positive and negative separation witness for `BipartiteMatching.IsMatching` on
`Fin 2 × Fin 2`. -/
theorem exists_nontrivial_isMatching_separation :
    ∃ (E A B : Type) (fst : E → A) (snd : E → B) (M₁ M₂ : Finset E),
      Nontrivial E ∧ Nontrivial A ∧ Nontrivial B ∧
        M₁.card = 2 ∧ M₂.card = 2 ∧
        IsMatching fst snd M₁ ∧ ¬ IsMatching fst snd M₂ := by
  refine ⟨Fin 2 × Fin 2, Fin 2, Fin 2, Prod.fst, Prod.snd,
    {(0, 0), (1, 1)}, {(0, 0), (0, 1)},
    inferInstance, inferInstance, inferInstance, by decide, by decide, ?_, ?_⟩
  · refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at hxy ⊢
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at hxy ⊢
  · intro hM
    have heq : ((0, 0) : Fin 2 × Fin 2) = (0, 1) := hM.1 (by simp) (by simp) rfl
    revert heq; decide

/-- Nontrivial positive and negative separation witness for
`BipartiteMatching.fixedSizeFractionalMatchingPolytope` and marginal-preserving distributions on
`Fin 2 × Fin 2` at size `m = 2`. -/
theorem exists_nontrivial_fixedSizeMatching_polytope_separation :
    ∃ (E A B : Type) (_ : Fintype E) (fst : E → A) (snd : E → B) (f₁ f₂ : E → ℝ),
      Nontrivial (E → ℝ) ∧ Nontrivial A ∧ Nontrivial B ∧
        f₁ ∈ fixedSizeFractionalMatchingPolytope fst snd 2 ∧
        f₁ ∉ intPoints E ∧
        f₁ ∈ integerHull (fixedSizeFractionalMatchingPolytope fst snd 2) ∧
        (∃ μ : Finset E → ℝ,
          (∀ M, 0 ≤ μ M) ∧
          (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings fst snd 2) ∧
          ∑ M ∈ fixedSizeMatchings fst snd 2, μ M = 1 ∧
          ∀ e : E, ∑ M ∈ fixedSizeMatchings fst snd 2, μ M * matchingIndicator M e = f₁ e) ∧
        f₂ ∉ fixedSizeFractionalMatchingPolytope fst snd 2 := by
  refine ⟨Fin 2 × Fin 2, Fin 2, Fin 2, inferInstance, Prod.fst, Prod.snd,
    c4HalfWeight, fun _ ↦ 1, inferInstance, inferInstance, inferInstance,
    c4HalfWeight_mem_fixedSizeFractionalMatchingPolytope,
    c4HalfWeight_notMem_intPoints, ?_,
    exists_matching_distribution_of_mem_polytope
      c4HalfWeight_mem_fixedSizeFractionalMatchingPolytope, ?_⟩
  · rw [integerHull_fixedSizeFractionalMatchingPolytope_eq (E := Fin 2 × Fin 2) Prod.fst Prod.snd 2]
    exact c4HalfWeight_mem_fixedSizeFractionalMatchingPolytope
  · intro hf₂
    have hsum := (mem_fixedSizeFractionalMatchingPolytope_iff.mp hf₂).2.2.2.2
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum

/-- The four edges of the non-bipartite graph `K₃ ⊔ K₂` on vertex set `Fin 5`: triangle edges
`{0, 1}`, `{1, 2}`, `{2, 0}` together with the vertex-disjoint edge `{3, 4}`. -/
def k3DisjointEdge (e : Fin 4) : Sym2 (Fin 5) :=
  match e with
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 0)
  | 3 => s(3, 4)

/-- Definitional equality for `BipartiteMatching.k3DisjointEdge`. -/
lemma k3DisjointEdge_def :
    k3DisjointEdge = fun e : Fin 4 ↦
      match e with
      | 0 => s(0, 1)
      | 1 => s(1, 2)
      | 2 => s(2, 0)
      | 3 => s(3, 4) := rfl

@[simp, grind =]
theorem k3DisjointEdge_apply (e : Fin 4) :
    k3DisjointEdge e =
      match e with
      | 0 => s(0, 1)
      | 1 => s(1, 2)
      | 2 => s(2, 0)
      | 3 => s(3, 4) := rfl

/-- An edge subset `M : Finset (Fin 4)` is a matching in `K₃ ⊔ K₂` if no vertex `v : Fin 5` belongs
to two distinct edges of `M`. -/
def IsK3DisjointEdgeMatching (M : Finset (Fin 4)) : Prop :=
  ∀ v : Fin 5, ∀ e₁ ∈ M, ∀ e₂ ∈ M, v ∈ k3DisjointEdge e₁ → v ∈ k3DisjointEdge e₂ → e₁ = e₂

/-- Definitional equality for `BipartiteMatching.IsK3DisjointEdgeMatching`. -/
lemma isK3DisjointEdgeMatching_def (M : Finset (Fin 4)) :
    IsK3DisjointEdgeMatching M =
      (∀ v : Fin 5, ∀ e₁ ∈ M, ∀ e₂ ∈ M,
        v ∈ k3DisjointEdge e₁ → v ∈ k3DisjointEdge e₂ → e₁ = e₂) := rfl

@[simp, grind =]
theorem isK3DisjointEdgeMatching_iff {M : Finset (Fin 4)} :
    IsK3DisjointEdgeMatching M ↔
      ∀ v : Fin 5, ∀ e₁ ∈ M, ∀ e₂ ∈ M,
        v ∈ k3DisjointEdge e₁ → v ∈ k3DisjointEdge e₂ → e₁ = e₂ := Iff.rfl

/-- Every matching of size `2` in `K₃ ⊔ K₂` must contain the isolated edge `3 = {3, 4}`, since any
two edges of the triangle `{0, 1, 2}` share a vertex. -/
theorem mem_three_of_isK3DisjointEdgeMatching_card_two {M : Finset (Fin 4)}
    (hM : IsK3DisjointEdgeMatching M) (hcard : M.card = 2) : (3 : Fin 4) ∈ M := by
  by_contra hnot3
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < M.card)
  have he₁3 : e₁ ≠ 3 := fun h ↦ hnot3 (h ▸ he₁)
  have he₂3 : e₂ ≠ 3 := fun h ↦ hnot3 (h ▸ he₂)
  fin_cases e₁ <;> fin_cases e₂
  exacts [hne rfl, hne (hM 1 0 he₁ 1 he₂ (by decide) (by decide)),
    hne (hM 0 0 he₁ 2 he₂ (by decide) (by decide)), he₂3 rfl,
    hne (hM 1 1 he₁ 0 he₂ (by decide) (by decide)), hne rfl,
    hne (hM 2 1 he₁ 2 he₂ (by decide) (by decide)), he₂3 rfl,
    hne (hM 0 2 he₁ 0 he₂ (by decide) (by decide)),
    hne (hM 2 2 he₁ 1 he₂ (by decide) (by decide)), hne rfl, he₂3 rfl,
    he₁3 rfl, he₁3 rfl, he₁3 rfl, he₁3 rfl]

/-- **Sharpness of bipartiteness (`K₃ ⊔ K₂` counterexample).** On the non-bipartite `4`-edge graph
`K₃ ⊔ K₂`, the uniform weight `f ≡ 1 / 2` satisfies `0 ≤ f ≤ 1`, vertex loads at most `1` at all
`5` vertices, integer total weight `∑ e, f e = 2`, and the family of size-`2` matchings is nonempty
(`{0, 3}` has size `2`), yet no probability distribution supported on size-`2` matchings realizes
marginals `f` (every size-`2` matching contains edge `3` with probability `1 ≠ 1 / 2`). -/
theorem not_exists_k3DisjointEdge_matching_distribution :
    ∃ f : Fin 4 → ℝ,
      (∀ e : Fin 4, 0 ≤ f e ∧ f e ≤ 1) ∧
      (∀ v : Fin 5, (∑ e : Fin 4, if v ∈ k3DisjointEdge e then f e else 0) ≤ 1) ∧
      (∑ e : Fin 4, f e) = (2 : ℝ) ∧
      (∃ M : Finset (Fin 4), IsK3DisjointEdgeMatching M ∧ M.card = 2) ∧
      ¬ ∃ μ : Finset (Fin 4) → ℝ,
          (∀ M, 0 ≤ μ M) ∧
          (∀ M, μ M ≠ 0 → IsK3DisjointEdgeMatching M ∧ M.card = 2) ∧
          ∑ M : Finset (Fin 4), μ M = 1 ∧
          ∀ e : Fin 4, ∑ M : Finset (Fin 4), μ M * matchingIndicator M e = f e := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, fun v ↦ ?_, by norm_num, ⟨{0, 3}, ?_, by decide⟩, ?_⟩
  · fin_cases v <;> simp [Fin.sum_univ_four, k3DisjointEdge] <;> norm_num
  · intro v e₁ he₁ e₂ he₂ hv₁ hv₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · rfl
    · fin_cases v <;> revert hv₁ hv₂ <;> decide
    · fin_cases v <;> revert hv₁ hv₂ <;> decide
    · rfl
  · rintro ⟨μ, -, hsupp, hsum1, hmarg⟩
    have h3 := hmarg 3
    have hterm (M : Finset (Fin 4)) : μ M * matchingIndicator M 3 = μ M := by
      by_cases h0 : μ M = 0
      · simp [h0]
      · obtain ⟨hM, hcard⟩ := hsupp M h0
        simp [mem_three_of_isK3DisjointEdgeMatching_card_two hM hcard]
    simp_rw [hterm] at h3
    linarith

/-- **Sharpness of total-weight integrality.** On the bipartite `2`-edge matching `(id, id)` on
`Fin 2`, there exists a weight `f : Fin 2 → ℝ` (`f ≡ 3 / 4`) satisfying `0 ≤ f ≤ 1` and all left
and right vertex loads at most `1`, with non-integral total weight `3 / 2`, such that for every
`m : ℕ` no probability distribution on `fixedSizeMatchings id id m` realizes `f`. -/
theorem not_exists_fixedSize_matching_distribution_three_fourths :
    ∃ f : Fin 2 → ℝ,
      (∀ e : Fin 2, 0 ≤ f e ∧ f e ≤ 1) ∧
      (∀ a : Fin 2, (∑ e : Fin 2, if id e = a then f e else 0) ≤ 1) ∧
      (∀ b : Fin 2, (∑ e : Fin 2, if id e = b then f e else 0) ≤ 1) ∧
      (∑ e : Fin 2, f e) = 3 / 2 ∧
      ∀ m : ℕ, ¬ ∃ μ : Finset (Fin 2) → ℝ,
        (∀ M, 0 ≤ μ M) ∧
        (∀ M, μ M ≠ 0 → M ∈ fixedSizeMatchings (id : Fin 2 → Fin 2) id m) ∧
        ∑ M ∈ fixedSizeMatchings (id : Fin 2 → Fin 2) id m, μ M = 1 ∧
        ∀ e : Fin 2,
          ∑ M ∈ fixedSizeMatchings (id : Fin 2 → Fin 2) id m,
            μ M * matchingIndicator M e = f e := by
  refine ⟨fun _ ↦ 3 / 4, fun _ ↦ by norm_num,
    fun a ↦ by fin_cases a <;> simp <;> norm_num,
    fun b ↦ by fin_cases b <;> simp <;> norm_num,
    by norm_num [Fin.sum_univ_two], fun m hex ↦ ?_⟩
  have hmem : (fun _ : Fin 2 ↦ (3 / 4 : ℝ)) ∈
      fixedSizeFractionalMatchingPolytope (id : Fin 2 → Fin 2) id m :=
    mem_fixedSizeFractionalMatchingPolytope_iff_exists_distribution.mpr hex
  have hsum := (mem_fixedSizeFractionalMatchingPolytope_iff.mp hmem).2.2.2.2
  simp only [Fin.sum_univ_two] at hsum
  have h2m : ((2 * m : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; linarith
  have heq : 2 * m = 3 := Nat.cast_injective h2m
  omega

end Witnesses

end BipartiteMatching
