/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Topological Iterated Function Systems and Strict Vietoris Attractors

This module develops the topological theory of iterated function systems `w : ι → X → X` and strict
attractors in the Vietoris topology on Mathlib's hyperspace `TopologicalSpace.NonemptyCompacts X`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Upper and lower Vietoris topologies, squeezing, and antitone intersections**:
   `TopologicalSpace.NonemptyCompacts.upperVietorisTopology`,
   `TopologicalSpace.NonemptyCompacts.lowerVietorisTopology`, the join decomposition
   `TopologicalSpace.NonemptyCompacts.topology_eq_upper_inf_lower`, filter convergence predicates
   `TopologicalSpace.NonemptyCompacts.TendstoUpperVietoris` and
   `TopologicalSpace.NonemptyCompacts.TendstoLowerVietoris` with top and basis criteria, the
   Vietoris squeezing lemmas `TopologicalSpace.NonemptyCompacts.tendsto_of_eventually_le` and
   `TopologicalSpace.NonemptyCompacts.tendsto_of_le_of_tendsto`, and Hausdorff antitone compact
   intersections `TopologicalSpace.NonemptyCompacts.antitoneInter` and
   `TopologicalSpace.NonemptyCompacts.tendsto_antitoneInter`.
2. **Topological Hutchinson operators and product IFS**: binary-union additivity
   `Dynamics.hutchinsonOp_sup` and `Dynamics.iterate_hutchinsonOp_sup`, iterate monotonicity and
   finiteness preservation `Dynamics.iterate_hutchinsonOp_mono` and
   `Dynamics.finite_iterate_hutchinsonOp_of_finite`, Vietoris continuity
   `Dynamics.continuous_hutchinsonOp`, continuous semiconjugacy equivariance
   `Dynamics.map_hutchinsonOp_semiconj` and `Dynamics.map_iterate_hutchinsonOp_semiconj`, and the
   product IFS `Dynamics.prodIFS` satisfying `Dynamics.hutchinsonOp_prodIFS_prod` and
   `Dynamics.iterate_hutchinsonOp_prodIFS_prod`.
3. **Strict Vietoris attractors, maximal basins, conjugacy, products, and witnesses**:
   `Dynamics.IsStrictAttractorOn`, `Dynamics.IsStrictAttractor`,
   `Dynamics.IsStrictAttractorFullBasin`, and `Dynamics.strictAttractorBasin`; ambient separability
   `Dynamics.IsStrictAttractor.isSeparable`; on Hausdorff spaces, basin maximality
   `Dynamics.IsStrictAttractor.isGreatest_strictAttractorBasin`, self-similarity
   `Dynamics.IsStrictAttractor.hutchinsonOp_eq`, subspace separability
   `Dynamics.IsStrictAttractor.separableSpace`, and full-basin uniqueness
   `Dynamics.IsStrictAttractorFullBasin.unique`; homeomorphic conjugacy invariance; full-basin
   strictness of hyperbolic attractors
   `Dynamics.IsHyperbolicIFS.isStrictAttractorFullBasin_attractor`; Cartesian products
   `Dynamics.IsStrictAttractorOn.prod`, `Dynamics.IsStrictAttractor.prod`,
   `Dynamics.IsStrictAttractorFullBasin.prod`, and `Dynamics.prod_strictAttractorBasin_subset`; and
   concrete positive and negative witnesses on $\mathbb{R}$.

## Main definitions

- `TopologicalSpace.NonemptyCompacts.upperVietorisTopology`,
  `TopologicalSpace.NonemptyCompacts.lowerVietorisTopology`: upper and lower Vietoris topologies on
  `TopologicalSpace.NonemptyCompacts X`.
- `TopologicalSpace.NonemptyCompacts.TendstoUpperVietoris`,
  `TopologicalSpace.NonemptyCompacts.TendstoLowerVietoris`: filter convergence predicates for the
  upper and lower Vietoris topologies.
- `TopologicalSpace.NonemptyCompacts.antitoneInter`: intersection of an antitone sequence in
  `TopologicalSpace.NonemptyCompacts X` over a Hausdorff space.
- `Dynamics.prodIFS`: Cartesian product iterated function system on $X_1 \times X_2$.
- `Dynamics.IsStrictAttractorOn`, `Dynamics.IsStrictAttractor`,
  `Dynamics.IsStrictAttractorFullBasin`, `Dynamics.strictAttractorBasin`: strict Vietoris
  attractors and maximal open basins of attraction.

## Main results

- `TopologicalSpace.NonemptyCompacts.topology_eq_upper_inf_lower`,
  `TopologicalSpace.NonemptyCompacts.tendsto_iff_upper_and_lower`,
  `TopologicalSpace.NonemptyCompacts.tendsto_of_eventually_le`,
  `TopologicalSpace.NonemptyCompacts.tendsto_of_le_of_tendsto`,
  `TopologicalSpace.NonemptyCompacts.tendsto_antitoneInter`: join decomposition, squeezing
  principles, and Hausdorff antitone intersection convergence in the Vietoris topology.
- `Dynamics.hutchinsonOp_sup`, `Dynamics.iterate_hutchinsonOp_sup`,
  `Dynamics.iterate_hutchinsonOp_mono`, `Dynamics.finite_iterate_hutchinsonOp_of_finite`,
  `Dynamics.continuous_hutchinsonOp`, `Dynamics.map_hutchinsonOp_semiconj`,
  `Dynamics.map_iterate_hutchinsonOp_semiconj`, `Dynamics.hutchinsonOp_prodIFS_prod`,
  `Dynamics.iterate_hutchinsonOp_prodIFS_prod`: algebraic, order, continuity, semiconjugacy, and
  product properties of the topological Hutchinson operator.
- `Dynamics.IsStrictAttractor.isSeparable`,
  `Dynamics.IsStrictAttractor.isStrictAttractorOn_basin`,
  `Dynamics.IsStrictAttractor.isGreatest_strictAttractorBasin`,
  `Dynamics.strictAttractorBasin_eq_univ_iff`, `Dynamics.IsStrictAttractorFullBasin.unique`,
  `Dynamics.IsStrictAttractor.hutchinsonOp_eq`, `Dynamics.IsStrictAttractor.separableSpace`:
  separability, maximal open basins, self-similarity, and full-basin uniqueness.
- `Dynamics.isStrictAttractorOn_map_homeomorph_iff`, `Dynamics.strictAttractorBasin_map_homeomorph`,
  `Dynamics.IsHyperbolicIFS.isStrictAttractorFullBasin_attractor`,
  `Dynamics.IsStrictAttractorOn.prod`, `Dynamics.IsStrictAttractor.prod`,
  `Dynamics.IsStrictAttractorFullBasin.prod`, `Dynamics.prod_strictAttractorBasin_subset`:
  homeomorphic conjugacy invariance, hyperbolic attractor bridge, and Cartesian products.
- `Dynamics.isStrictAttractorFullBasin_halfContractionIFS`,
  `Dynamics.not_isStrictAttractor_identityIFS`: positive and negative witnesses on $\mathbb{R}$.

## References

- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, 1989, ISBN 3-88538-006-4.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., John Wiley
  & Sons, 2003, `doi:10.1002/0470013850`.
- M. F. Barnsley and A. Vince, *The chaos game on a general iterated function system*, Ergodic
  Theory Dynam. Systems **31** (2011), 1073–1079, `doi:10.1017/s0143385710000428`.
- A. Mihail, *A topological version of iterated function systems*, An. Ştiinţ. Univ. Al. I. Cuza
  Iaşi. Mat. (N.S.) **58** (2012), 105–120, `doi:10.2478/v10157-011-0044-x`.
- M. Hata, *On the structure of self-similar sets*, Japan J. Appl. Math. **2** (1985), 381–414,
  `doi:10.1007/bf03167083`.
* Krzysztof Leśniak, Magdalena Nowak, *Split square and split carpet as examples of
  non-metrizable IFS attractors*, arXiv:2208.14253 (2022) (source licensed under CC BY 4.0).

## Tags

iterated function system, strict attractor, Vietoris topology, Hutchinson operator, basin of
attraction, hyperspace
-/

public section

namespace TopologicalSpace.NonemptyCompacts

section UpperAndLowerVietoris

open Filter Set
open scoped Topology

/-- The upper Vietoris topology on `TopologicalSpace.NonemptyCompacts X`, generated by all sets of
the form `{K : NonemptyCompacts X | (K : Set X) ⊆ V}` for open subsets $V \subseteq X$. -/
@[expose, instance_reducible]
def upperVietorisTopology (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (NonemptyCompacts X) :=
  TopologicalSpace.generateFrom
    {{K : NonemptyCompacts X | (K : Set X) ⊆ V} | (V : Set X) (_ : IsOpen V)}

/-- Unfolding formula for `TopologicalSpace.NonemptyCompacts.upperVietorisTopology`. -/
lemma upperVietorisTopology_def (X : Type*) [TopologicalSpace X] :
    upperVietorisTopology X = TopologicalSpace.generateFrom
      {{K : NonemptyCompacts X | (K : Set X) ⊆ V} | (V : Set X) (_ : IsOpen V)} := rfl

/-- The lower Vietoris topology on `TopologicalSpace.NonemptyCompacts X`, generated by all sets of
the form `{K : NonemptyCompacts X | ((K : Set X) ∩ V).Nonempty}` for open subsets
$V \subseteq X$. -/
@[expose, instance_reducible]
def lowerVietorisTopology (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (NonemptyCompacts X) :=
  TopologicalSpace.generateFrom
    {{K : NonemptyCompacts X | ((K : Set X) ∩ V).Nonempty} | (V : Set X) (_ : IsOpen V)}

/-- Unfolding formula for `TopologicalSpace.NonemptyCompacts.lowerVietorisTopology`. -/
lemma lowerVietorisTopology_def (X : Type*) [TopologicalSpace X] :
    lowerVietorisTopology X = TopologicalSpace.generateFrom
      {{K : NonemptyCompacts X | ((K : Set X) ∩ V).Nonempty} | (V : Set X) (_ : IsOpen V)} := rfl

/-- The Vietoris topology on `TopologicalSpace.NonemptyCompacts X` equals the join of open-set
collections (`upperVietorisTopology X ⊓ lowerVietorisTopology X` in Mathlib's order on
`TopologicalSpace`). -/
theorem topology_eq_upper_inf_lower (X : Type*) [TopologicalSpace X] :
    (inferInstance : TopologicalSpace (NonemptyCompacts X)) =
      upperVietorisTopology X ⊓ lowerVietorisTopology X := by
  change TopologicalSpace.induced SetLike.coe (TopologicalSpace.vietoris X) = _
  rw [TopologicalSpace.vietoris, induced_generateFrom_eq, image_union, image_image, image_image,
    generateFrom_union]
  congr 1 <;> congr 1 <;> ext S <;>
    simp only [mem_image, mem_ofPred_eq, powerset, preimage_ofPred_eq] <;> grind

variable {ι X : Type*} [TopologicalSpace X]

/-- Decomposition of the Vietoris neighborhood filter at $A \in \mathcal{K}(X)$ into the infimum of
its upper and lower Vietoris neighborhood filters. -/
theorem nhds_eq_nhds_upper_inf_lower (A : NonemptyCompacts X) :
    𝓝 A = @nhds _ (upperVietorisTopology X) A ⊓ @nhds _ (lowerVietorisTopology X) A :=
  (congrArg (fun t ↦ @nhds _ t A) (topology_eq_upper_inf_lower X)).trans
    (@_root_.nhds_inf _ (upperVietorisTopology X) (lowerVietorisTopology X) A)

/-- Filter convergence in the upper Vietoris sense on `TopologicalSpace.NonemptyCompacts X`: for
every open set $V \subseteq X$ containing $A$, eventually along $l$ one has $F(n) \subseteq V$. -/
@[expose]
def TendstoUpperVietoris (F : ι → NonemptyCompacts X) (l : Filter ι)
    (A : NonemptyCompacts X) : Prop :=
  ∀ V : Set X, IsOpen V → (A : Set X) ⊆ V → ∀ᶠ n in l, (F n : Set X) ⊆ V

/-- Unfolding formula for `TopologicalSpace.NonemptyCompacts.TendstoUpperVietoris`. -/
lemma tendstoUpperVietoris_def (F : ι → NonemptyCompacts X) (l : Filter ι)
    (A : NonemptyCompacts X) : TendstoUpperVietoris F l A =
      (∀ V : Set X, IsOpen V → (A : Set X) ⊆ V → ∀ᶠ n in l, (F n : Set X) ⊆ V) := rfl

/-- Characterization of `TopologicalSpace.NonemptyCompacts.TendstoUpperVietoris`. -/
lemma tendstoUpperVietoris_iff {F : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} : TendstoUpperVietoris F l A ↔
      ∀ V : Set X, IsOpen V → (A : Set X) ⊆ V → ∀ᶠ n in l, (F n : Set X) ⊆ V := Iff.rfl

/-- Filter convergence in the lower Vietoris sense on `TopologicalSpace.NonemptyCompacts X`: for
every open set $V \subseteq X$ meeting $A$, eventually along $l$ the set $F(n)$ meets $V$. -/
@[expose]
def TendstoLowerVietoris (F : ι → NonemptyCompacts X) (l : Filter ι)
    (A : NonemptyCompacts X) : Prop :=
  ∀ V : Set X, IsOpen V → ((A : Set X) ∩ V).Nonempty → ∀ᶠ n in l, ((F n : Set X) ∩ V).Nonempty

/-- Unfolding formula for `TopologicalSpace.NonemptyCompacts.TendstoLowerVietoris`. -/
lemma tendstoLowerVietoris_def (F : ι → NonemptyCompacts X) (l : Filter ι)
    (A : NonemptyCompacts X) : TendstoLowerVietoris F l A =
      (∀ V : Set X, IsOpen V → ((A : Set X) ∩ V).Nonempty →
        ∀ᶠ n in l, ((F n : Set X) ∩ V).Nonempty) := rfl

/-- Characterization of `TopologicalSpace.NonemptyCompacts.TendstoLowerVietoris`. -/
lemma tendstoLowerVietoris_iff {F : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} : TendstoLowerVietoris F l A ↔
      ∀ V : Set X, IsOpen V → ((A : Set X) ∩ V).Nonempty →
        ∀ᶠ n in l, ((F n : Set X) ∩ V).Nonempty := Iff.rfl

/-- Filter convergence into `upperVietorisTopology X` coincides with `TendstoUpperVietoris`. -/
theorem tendsto_nhds_upperVietorisTopology_iff {F : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} :
    @Filter.Tendsto ι (NonemptyCompacts X) F l (@nhds _ (upperVietorisTopology X) A) ↔
      TendstoUpperVietoris F l A := by
  rw [upperVietorisTopology_def, nhds_generateFrom, tendsto_iInf]
  simp only [mem_ofPred_eq, tendsto_iInf, tendsto_principal, and_imp]
  refine ⟨fun h V hV hAV ↦ h _ hAV ⟨V, hV, rfl⟩, ?_⟩
  rintro h _ hAS ⟨V, hV, rfl⟩
  exact h V hV hAS

/-- Filter convergence into `lowerVietorisTopology X` coincides with `TendstoLowerVietoris`. -/
theorem tendsto_nhds_lowerVietorisTopology_iff {F : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} :
    @Filter.Tendsto ι (NonemptyCompacts X) F l (@nhds _ (lowerVietorisTopology X) A) ↔
      TendstoLowerVietoris F l A := by
  rw [lowerVietorisTopology_def, nhds_generateFrom, tendsto_iInf]
  simp only [mem_ofPred_eq, tendsto_iInf, tendsto_principal, and_imp]
  refine ⟨fun h V hV hAV ↦ h _ hAV ⟨V, hV, rfl⟩, ?_⟩
  rintro h _ hAS ⟨V, hV, rfl⟩
  exact h V hV hAS

/-- A family $F$ converges to $A$ in the Vietoris topology if and only if it converges to $A$ in
both the upper and lower Vietoris senses. -/
theorem tendsto_iff_upper_and_lower {F : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} :
    Tendsto F l (𝓝 A) ↔ TendstoUpperVietoris F l A ∧ TendstoLowerVietoris F l A := by
  rw [nhds_eq_nhds_upper_inf_lower A, tendsto_inf, tendsto_nhds_upperVietorisTopology_iff,
    tendsto_nhds_lowerVietorisTopology_iff]

/-- When $(A : \mathrm{Set}\, X) = \mathrm{Set.univ}$, `TendstoUpperVietoris F l A` holds
unconditionally. -/
theorem tendstoUpperVietoris_of_coe_eq_univ (F : ι → NonemptyCompacts X) (l : Filter ι)
    {A : NonemptyCompacts X} (hA : (A : Set X) = Set.univ) :
    TendstoUpperVietoris F l A := by
  intro V _ hAV; rw [hA, univ_subset_iff] at hAV; subst hAV
  exact Eventually.of_forall fun _ ↦ subset_univ _

/-- On a nonempty compact space $X$, every family in `NonemptyCompacts X` converges in the upper
Vietoris sense to `⊤`. -/
theorem tendstoUpperVietoris_top [CompactSpace X] [Nonempty X]
    (F : ι → NonemptyCompacts X) (l : Filter ι) : TendstoUpperVietoris F l ⊤ :=
  tendstoUpperVietoris_of_coe_eq_univ F l coe_top

/-- Basis criterion for lower Vietoris convergence along a topological basis $B$ on $X$. -/
theorem tendstoLowerVietoris_of_isTopologicalBasis {B : Set (Set X)}
    (hB : IsTopologicalBasis B) {F : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X}
    (h : ∀ b ∈ B, ((A : Set X) ∩ b).Nonempty → ∀ᶠ n in l, ((F n : Set X) ∩ b).Nonempty) :
    TendstoLowerVietoris F l A := by
  intro V hV ⟨x, hxA, hxV⟩
  obtain ⟨b, hbB, hxb, hbV⟩ := hB.exists_subset_of_mem_open hxV hV
  exact (h b hbB ⟨x, hxA, hxb⟩).mono fun _ hn ↦ hn.mono (inter_subset_inter_right _ hbV)

/-- Vietoris squeezing lemma under eventual inclusion: if eventually $L(n) \le K(n) \le M(n)$,
$L$ converges to $A$ in the lower Vietoris sense, and $M$ converges to $A$ in the upper Vietoris
sense, then $K$ converges to $A$ in the Vietoris topology. -/
theorem tendsto_of_eventually_le {L K M : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} (hLK : ∀ᶠ n in l, L n ≤ K n) (hKM : ∀ᶠ n in l, K n ≤ M n)
    (hL : TendstoLowerVietoris L l A) (hM : TendstoUpperVietoris M l A) :
    Tendsto K l (𝓝 A) := by
  rw [tendsto_iff_upper_and_lower]
  refine ⟨fun V hV hAV ↦ ?_, fun V hV hAV ↦ ?_⟩
  · filter_upwards [hKM, hM V hV hAV] with n hnK hnM using Set.Subset.trans hnK hnM
  · filter_upwards [hLK, hL V hV hAV] with n hnL hnV
    exact hnV.mono (inter_subset_inter_left V hnL)

/-- Vietoris squeezing lemma for two Vietoris-convergent bounding families satisfying
$L(n) \le K(n) \le M(n)$ for all $n$. -/
theorem tendsto_of_le_of_tendsto {L K M : ι → NonemptyCompacts X} {l : Filter ι}
    {A : NonemptyCompacts X} (hLK : ∀ n, L n ≤ K n) (hKM : ∀ n, K n ≤ M n)
    (hL : Tendsto L l (𝓝 A)) (hM : Tendsto M l (𝓝 A)) : Tendsto K l (𝓝 A) :=
  tendsto_of_eventually_le (Eventually.of_forall hLK) (Eventually.of_forall hKM)
    (tendsto_iff_upper_and_lower.mp hL).2 (tendsto_iff_upper_and_lower.mp hM).1

end UpperAndLowerVietoris

section AntitoneInter

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space $X$, the intersection $\bigcap_{n \in \mathbb{N}} K_n$ of an antitone
sequence of nonempty compact subsets belongs to `TopologicalSpace.NonemptyCompacts X`. -/
@[expose]
def antitoneInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) : NonemptyCompacts X where
  carrier := ⋂ n : ℕ, (K n : Set X)
  isCompact' :=
    (K 0).isCompact.of_isClosed_subset (isClosed_iInter fun n ↦ (K n).isCompact.isClosed)
      (iInter_subset (fun n ↦ (K n : Set X)) 0)
  nonempty' :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (K n : Set X)) (fun n ↦ hK (Nat.le_succ n)) (fun n ↦ (K n).nonempty)
      (K 0).isCompact (fun n ↦ (K n).isCompact.isClosed)

/-- Unfolding formula for `TopologicalSpace.NonemptyCompacts.antitoneInter`. -/
lemma antitoneInter_def (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    antitoneInter K hK =
      ⟨⟨⋂ n : ℕ, (K n : Set X),
          (K 0).isCompact.of_isClosed_subset (isClosed_iInter fun n ↦ (K n).isCompact.isClosed)
            (iInter_subset (fun n ↦ (K n : Set X)) 0)⟩,
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n ↦ (K n : Set X)) (fun n ↦ hK (Nat.le_succ n)) (fun n ↦ (K n).nonempty)
          (K 0).isCompact (fun n ↦ (K n).isCompact.isClosed)⟩ := rfl

/-- Underlying carrier set of `TopologicalSpace.NonemptyCompacts.antitoneInter`. -/
@[simp, norm_cast, grind =] lemma coe_antitoneInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    (antitoneInter K hK : Set X) = ⋂ n : ℕ, (K n : Set X) := rfl

/-- Membership characterization for `TopologicalSpace.NonemptyCompacts.antitoneInter`. -/
@[simp, grind =] lemma mem_antitoneInter {K : ℕ → NonemptyCompacts X} {hK : Antitone K} {x : X} :
    x ∈ antitoneInter K hK ↔ ∀ n : ℕ, x ∈ K n := by simp [← SetLike.mem_coe]

/-- Inclusion of `antitoneInter K hK` into each term `K n`. -/
lemma antitoneInter_le (K : ℕ → NonemptyCompacts X) (hK : Antitone K) (n : ℕ) :
    antitoneInter K hK ≤ K n := iInter_subset (fun m ↦ (K m : Set X)) n

/-- In a Hausdorff space $X$, any antitone sequence $K_0 \ge K_1 \ge \cdots$ in
`NonemptyCompacts X` converges in the Vietoris topology to `antitoneInter K hK`. -/
theorem tendsto_antitoneInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    Tendsto K atTop (𝓝 (antitoneInter K hK)) := by
  rw [tendsto_iff_upper_and_lower]
  refine ⟨fun V hV hAV ↦ ?_, fun V _ hAV ↦ ?_⟩
  · rw [coe_antitoneInter] at hAV
    obtain ⟨N, hN⟩ := exists_subset_nhds_of_isCompact' hK.directed_ge (fun n ↦ (K n).isCompact)
      (fun n ↦ (K n).isCompact.isClosed) (hV.mem_nhdsSet.mpr hAV)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ Set.Subset.trans (hK hn) hN⟩
  · exact Eventually.of_forall fun n ↦
      hAV.mono (inter_subset_inter_left V (antitoneInter_le K hK n))

/-- In a Hausdorff space $X$, if $K_0 \ge K_1 \ge \cdots$ is antitone in `NonemptyCompacts X` and
$(A : \mathrm{Set}\, X) = \bigcap_{n \in \mathbb{N}} K_n$, then $K_n \to A$ in the Vietoris
topology. -/
theorem tendsto_of_antitone_iInter_eq {K : ℕ → NonemptyCompacts X} (hK : Antitone K)
    {A : NonemptyCompacts X} (hA : (A : Set X) = ⋂ n : ℕ, (K n : Set X)) :
    Tendsto K atTop (𝓝 A) :=
  (NonemptyCompacts.ext hA : A = antitoneInter K hK) ▸ tendsto_antitoneInter K hK

end AntitoneInter

end TopologicalSpace.NonemptyCompacts

namespace Dynamics

section TopologicalHutchinsonOperator

open Set TopologicalSpace

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι] [Nonempty ι]

private lemma coe_finset_sup'_nonemptyCompacts {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → NonemptyCompacts X) :
    ((s.sup' hs f : NonemptyCompacts X) : Set X) = ⋃ a ∈ s, (f a : Set X) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih => rw [Finset.sup'_cons ht, NonemptyCompacts.coe_sup, ih]; ext; simp

/-- Binary-union additivity $\mathcal{H}_w(A \sqcup B) = \mathcal{H}_w(A) \sqcup \mathcal{H}_w(B)$
of `Dynamics.hutchinsonOp`. -/
@[simp, grind =] theorem hutchinsonOp_sup (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A B : NonemptyCompacts X) :
    hutchinsonOp w hw (A ⊔ B) = hutchinsonOp w hw A ⊔ hutchinsonOp w hw B := by
  apply NonemptyCompacts.ext
  simp_rw [NonemptyCompacts.coe_sup, coe_hutchinsonOp, NonemptyCompacts.coe_sup, image_union,
    iUnion_union_distrib]

/-- Iterated binary-union additivity
$\mathcal{H}_w^{[n]}(A \sqcup B) = \mathcal{H}_w^{[n]}(A) \sqcup \mathcal{H}_w^{[n]}(B)$. -/
theorem iterate_hutchinsonOp_sup (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (n : ℕ) (A B : NonemptyCompacts X) : (hutchinsonOp w hw)^[n] (A ⊔ B) =
      (hutchinsonOp w hw)^[n] A ⊔ (hutchinsonOp w hw)^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, hutchinsonOp_sup]

/-- Monotonicity of iterates of `Dynamics.hutchinsonOp` with respect to inclusion. -/
theorem iterate_hutchinsonOp_mono (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (n : ℕ) {A B : NonemptyCompacts X} (hAB : A ≤ B) :
    (hutchinsonOp w hw)^[n] A ≤ (hutchinsonOp w hw)^[n] B := (mono_hutchinsonOp w hw).iterate n hAB

/-- If $K \in \mathcal{K}(X)$ is finite as a subset of $X$, then every iterate
$\mathcal{H}_w^{[n]}(K)$ is finite. -/
theorem finite_iterate_hutchinsonOp_of_finite (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    {K : NonemptyCompacts X} (hK : (K : Set X).Finite) (n : ℕ) :
    (((hutchinsonOp w hw)^[n] K : NonemptyCompacts X) : Set X).Finite := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_hutchinsonOp]
    exact finite_iUnion fun i ↦ ih.image (w i)

/-- Every iterate $\mathcal{H}_w^{[n]}(\{x\})$ of a singleton in `NonemptyCompacts X` is finite. -/
theorem finite_iterate_hutchinsonOp_singleton (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (x : X) (n : ℕ) : (((hutchinsonOp w hw)^[n] {x} : NonemptyCompacts X) : Set X).Finite :=
  finite_iterate_hutchinsonOp_of_finite w hw (finite_singleton x) n

/-- For any finite nonempty family of continuous self-maps $w : \iota \to X \to X$, the Hutchinson
operator `Dynamics.hutchinsonOp w hw` is continuous on `TopologicalSpace.NonemptyCompacts X` in the
Vietoris topology. -/
theorem continuous_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) :
    Continuous (hutchinsonOp w hw) := by
  cases nonempty_fintype ι
  have hEq : hutchinsonOp w hw = fun K : NonemptyCompacts X ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ K.map (w i) (hw i)) := by
    ext1 K; apply NonemptyCompacts.ext
    rw [coe_hutchinsonOp, coe_finset_sup'_nonemptyCompacts]; simp
  rw [hEq]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ (hw i).nonemptyCompacts_map

/-- Semiconjugacy equivariance of `Dynamics.hutchinsonOp` along a continuous map $f : X \to Y$. -/
theorem map_hutchinsonOp_semiconj {wX : ι → X → X} {hwX : ∀ i : ι, Continuous (wX i)}
    {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)} {f : X → Y} (hf : Continuous f)
    (hconj : ∀ i : ι, ∀ x : X, f (wX i x) = wY i (f x)) (K : NonemptyCompacts X) :
    (hutchinsonOp wX hwX K).map f hf = hutchinsonOp wY hwY (K.map f hf) := by
  apply NonemptyCompacts.ext
  simp only [NonemptyCompacts.coe_map, coe_hutchinsonOp, image_iUnion, image_image]
  simp_rw [hconj]

/-- Iterated semiconjugacy equivariance of `Dynamics.hutchinsonOp` along a continuous map
$f : X \to Y$ satisfying $f(w_i^{(X)}(x)) = w_i^{(Y)}(f(x))$. -/
theorem map_iterate_hutchinsonOp_semiconj {wX : ι → X → X} {hwX : ∀ i : ι, Continuous (wX i)}
    {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)} {f : X → Y} (hf : Continuous f)
    (hconj : ∀ i : ι, ∀ x : X, f (wX i x) = wY i (f x)) (n : ℕ) (K : NonemptyCompacts X) :
    ((hutchinsonOp wX hwX)^[n] K).map f hf = (hutchinsonOp wY hwY)^[n] (K.map f hf) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_hutchinsonOp_semiconj hf hconj, ih]

end TopologicalHutchinsonOperator

section ProductIFS

open Set TopologicalSpace

/-- The Cartesian product iterated function system $w_1 \times w_2$ on $X_1 \times X_2$ indexed by
$\iota_1 \times \iota_2$, acting coordinatewise via $(i, j) \mapsto w_{1,i} \times w_{2,j}$. -/
@[expose]
def prodIFS {ι₁ ι₂ X₁ X₂ : Type*} (w₁ : ι₁ → X₁ → X₁) (w₂ : ι₂ → X₂ → X₂) :
    ι₁ × ι₂ → X₁ × X₂ → X₁ × X₂ := fun p ↦ Prod.map (w₁ p.1) (w₂ p.2)

/-- Unfolding formula for `Dynamics.prodIFS`. -/
lemma prodIFS_def {ι₁ ι₂ X₁ X₂ : Type*} (w₁ : ι₁ → X₁ → X₁) (w₂ : ι₂ → X₂ → X₂) :
    prodIFS w₁ w₂ = fun p ↦ Prod.map (w₁ p.1) (w₂ p.2) := rfl

/-- Evaluation of `Dynamics.prodIFS` on an index pair and product point. -/
@[simp, grind =] lemma prodIFS_apply {ι₁ ι₂ X₁ X₂ : Type*} (w₁ : ι₁ → X₁ → X₁)
    (w₂ : ι₂ → X₂ → X₂) (p : ι₁ × ι₂) (x : X₁ × X₂) :
    prodIFS w₁ w₂ p x = (w₁ p.1 x.1, w₂ p.2 x.2) := rfl

/-- Continuity of all branches of `Dynamics.prodIFS w₁ w₂` from continuity of $w_1$ and $w_2$. -/
theorem continuous_prodIFS {ι₁ ι₂ X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {w₁ : ι₁ → X₁ → X₁} {w₂ : ι₂ → X₂ → X₂} (hw₁ : ∀ i : ι₁, Continuous (w₁ i))
    (hw₂ : ∀ j : ι₂, Continuous (w₂ j)) : ∀ p : ι₁ × ι₂, Continuous (prodIFS w₁ w₂ p) :=
  fun p ↦ (hw₁ p.1).prodMap (hw₂ p.2)

/-- The Hutchinson operator of `Dynamics.prodIFS w₁ w₂` factors across Cartesian products:
$\mathcal{H}_{w_1 \times w_2}(K_1 \times K_2) = \mathcal{H}_{w_1}(K_1) \times
\mathcal{H}_{w_2}(K_2)$. -/
@[simp, grind =]
theorem hutchinsonOp_prodIFS_prod {ι₁ ι₂ X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂]
    {w₁ : ι₁ → X₁ → X₁} {w₂ : ι₂ → X₂ → X₂}
    (hw₁ : ∀ i : ι₁, Continuous (w₁ i)) (hw₂ : ∀ j : ι₂, Continuous (w₂ j))
    (K₁ : NonemptyCompacts X₁) (K₂ : NonemptyCompacts X₂) :
    hutchinsonOp (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (K₁ ×ˢ K₂) =
      hutchinsonOp w₁ hw₁ K₁ ×ˢ hutchinsonOp w₂ hw₂ K₂ := by
  apply NonemptyCompacts.ext; ext ⟨y₁, y₂⟩
  simp only [coe_hutchinsonOp, NonemptyCompacts.coe_prod, mem_iUnion, mem_image, mem_prod,
    Prod.exists, prodIFS_apply, Prod.mk.injEq]
  grind

/-- Every iterate of the product Hutchinson operator factors across Cartesian products:
$\mathcal{H}_{w_1 \times w_2}^{[n]}(K_1 \times K_2) =
\mathcal{H}_{w_1}^{[n]}(K_1) \times \mathcal{H}_{w_2}^{[n]}(K_2)$. -/
theorem iterate_hutchinsonOp_prodIFS_prod {ι₁ ι₂ X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂]
    {w₁ : ι₁ → X₁ → X₁} {w₂ : ι₂ → X₂ → X₂}
    (hw₁ : ∀ i : ι₁, Continuous (w₁ i)) (hw₂ : ∀ j : ι₂, Continuous (w₂ j))
    (n : ℕ) (K₁ : NonemptyCompacts X₁) (K₂ : NonemptyCompacts X₂) :
    (hutchinsonOp (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂))^[n] (K₁ ×ˢ K₂) =
      (hutchinsonOp w₁ hw₁)^[n] K₁ ×ˢ (hutchinsonOp w₂ hw₂)^[n] K₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, hutchinsonOp_prodIFS_prod]

end ProductIFS

section StrictAttractorDefs

open Filter Set TopologicalSpace
open scoped Topology

variable {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is a strict attractor of $w$ on $U \subseteq X$ if
$U$ is open, $A \subseteq U$, and $\mathcal{H}_w^{[n]}(K) \to A$ in the Vietoris topology for every
$K \in \mathcal{K}(X)$ with $K \subseteq U$. -/
@[expose]
def IsStrictAttractorOn (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (U : Set X) (A : NonemptyCompacts X) : Prop :=
  IsOpen U ∧ (A : Set X) ⊆ U ∧
    ∀ K : NonemptyCompacts X, (K : Set X) ⊆ U →
      Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A)

/-- Unfolding formula for `Dynamics.IsStrictAttractorOn`. -/
lemma isStrictAttractorOn_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (U : Set X) (A : NonemptyCompacts X) : IsStrictAttractorOn w hw U A =
      (IsOpen U ∧ (A : Set X) ⊆ U ∧ ∀ K : NonemptyCompacts X, (K : Set X) ⊆ U →
        Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A)) := rfl

/-- Characterization of `Dynamics.IsStrictAttractorOn`. -/
lemma isStrictAttractorOn_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U : Set X} {A : NonemptyCompacts X} : IsStrictAttractorOn w hw U A ↔
      IsOpen U ∧ (A : Set X) ⊆ U ∧ ∀ K : NonemptyCompacts X, (K : Set X) ⊆ U →
        Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A) := Iff.rfl

/-- An attracting open neighborhood is open in `X`. -/
lemma IsStrictAttractorOn.isOpen {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U : Set X} {A : NonemptyCompacts X} (h : IsStrictAttractorOn w hw U A) : IsOpen U := h.1

/-- Every strict attractor on `U` is contained in `U`. -/
lemma IsStrictAttractorOn.subset {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U : Set X} {A : NonemptyCompacts X} (h : IsStrictAttractorOn w hw U A) : (A : Set X) ⊆ U :=
  h.2.1

/-- Vietoris convergence of Hutchinson iterates for every nonempty compact subset of `U`. -/
lemma IsStrictAttractorOn.tendsto {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U : Set X} {A : NonemptyCompacts X} (h : IsStrictAttractorOn w hw U A)
    {K : NonemptyCompacts X} (hK : (K : Set X) ⊆ U) :
    Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A) := h.2.2 K hK

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is a strict attractor of $w$ if it admits some
attracting open neighborhood $U \subseteq X$. -/
@[expose]
def IsStrictAttractor (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : Prop := ∃ U : Set X, IsStrictAttractorOn w hw U A

/-- Unfolding formula for `Dynamics.IsStrictAttractor`. -/
lemma isStrictAttractor_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) :
    IsStrictAttractor w hw A = ∃ U : Set X, IsStrictAttractorOn w hw U A := rfl

/-- Characterization of `Dynamics.IsStrictAttractor`. -/
lemma isStrictAttractor_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} :
    IsStrictAttractor w hw A ↔ ∃ U : Set X, IsStrictAttractorOn w hw U A := Iff.rfl

/-- Being a strict attractor on some open set `U` implies being a strict attractor. -/
lemma IsStrictAttractorOn.isStrictAttractor {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U : Set X} {A : NonemptyCompacts X} (h : IsStrictAttractorOn w hw U A) :
    IsStrictAttractor w hw A := ⟨U, h⟩

/-- The underlying set of every strict attractor $A \in \mathcal{K}(X)$ is a separable subset of
$X$. -/
theorem IsStrictAttractor.isSeparable {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} (hA : IsStrictAttractor w hw A) :
    TopologicalSpace.IsSeparable (A : Set X) := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  have hx₀U : (({x₀} : NonemptyCompacts X) : Set X) ⊆ U :=
    singleton_subset_iff.mpr (hU.subset hx₀)
  have htLow := (NonemptyCompacts.tendsto_iff_upper_and_lower.mp (hU.tendsto hx₀U)).2
  refine ⟨⋃ n : ℕ, (((hutchinsonOp w hw)^[n] {x₀} : NonemptyCompacts X) : Set X),
    countable_iUnion fun n ↦ (finite_iterate_hutchinsonOp_singleton w hw x₀ n).countable,
    fun x hxA ↦ mem_closure_iff.mpr fun V hV hxV ↦ ?_⟩
  obtain ⟨n, y, hyK, hyV⟩ := (htLow V hV ⟨x, hxA, hxV⟩).exists
  exact ⟨y, hyV, mem_iUnion.mpr ⟨n, hyK⟩⟩

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is a strict attractor of $w$ with full basin if
$\mathcal{H}_w^{[n]}(K) \to A$ in the Vietoris topology for every $K \in \mathcal{K}(X)$. -/
@[expose]
def IsStrictAttractorFullBasin (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : Prop :=
  ∀ K : NonemptyCompacts X, Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A)

/-- Unfolding formula for `Dynamics.IsStrictAttractorFullBasin`. -/
lemma isStrictAttractorFullBasin_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : IsStrictAttractorFullBasin w hw A =
      ∀ K : NonemptyCompacts X, Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A) := rfl

/-- Characterization of `Dynamics.IsStrictAttractorFullBasin`. -/
lemma isStrictAttractorFullBasin_iff {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X} :
    IsStrictAttractorFullBasin w hw A ↔
      ∀ K : NonemptyCompacts X, Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] K) atTop (𝓝 A) := Iff.rfl

/-- Having full basin is equivalent to being a strict attractor on `Set.univ`. -/
theorem isStrictAttractorFullBasin_iff_on_univ {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} :
    IsStrictAttractorFullBasin w hw A ↔ IsStrictAttractorOn w hw Set.univ A :=
  ⟨fun h ↦ ⟨isOpen_univ, subset_univ _, fun K _ ↦ h K⟩, fun h K ↦ h.2.2 K (subset_univ _)⟩

/-- A full-basin strict attractor is a strict attractor on `Set.univ`. -/
lemma IsStrictAttractorFullBasin.isStrictAttractorOn_univ {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X}
    (h : IsStrictAttractorFullBasin w hw A) : IsStrictAttractorOn w hw Set.univ A :=
  isStrictAttractorFullBasin_iff_on_univ.mp h

/-- A full-basin strict attractor is in particular a strict attractor. -/
lemma IsStrictAttractorFullBasin.isStrictAttractor {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X}
    (h : IsStrictAttractorFullBasin w hw A) : IsStrictAttractor w hw A :=
  h.isStrictAttractorOn_univ.isStrictAttractor

/-- The basin of attraction $\mathcal{B}_w(A)$ of $A \in \mathcal{K}(X)$ under $w$, defined as the
union of all attracting open neighborhoods $U \subseteq X$. -/
@[expose]
def strictAttractorBasin (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : Set X := ⋃₀ {U : Set X | IsStrictAttractorOn w hw U A}

/-- Unfolding formula for `Dynamics.strictAttractorBasin`. -/
lemma strictAttractorBasin_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) :
    strictAttractorBasin w hw A = ⋃₀ {U : Set X | IsStrictAttractorOn w hw U A} := rfl

/-- Membership characterization for `Dynamics.strictAttractorBasin`. -/
@[simp, grind =] lemma mem_strictAttractorBasin_iff {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X} {x : X} :
    x ∈ strictAttractorBasin w hw A ↔ ∃ U : Set X, IsStrictAttractorOn w hw U A ∧ x ∈ U :=
  mem_sUnion

/-- Every attracting open neighborhood $U$ of $A$ is contained in `strictAttractorBasin w hw A`. -/
lemma subset_strictAttractorBasin {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U : Set X} {A : NonemptyCompacts X} (hU : IsStrictAttractorOn w hw U A) :
    U ⊆ strictAttractorBasin w hw A := subset_sUnion_of_mem hU

/-- The basin `strictAttractorBasin w hw A` is always an open subset of $X$. -/
theorem isOpen_strictAttractorBasin (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : IsOpen (strictAttractorBasin w hw A) :=
  isOpen_sUnion fun _ hU ↦ hU.isOpen

end StrictAttractorDefs

section StrictAttractorHausdorff

open Filter Set TopologicalSpace
open scoped Topology

variable {ι X : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] [Nonempty ι]

/-- In a Hausdorff space $X$, the union of two attracting open neighborhoods of $A$ is again an
attracting open neighborhood of $A$. -/
theorem IsStrictAttractorOn.union {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {U₁ U₂ : Set X} {A : NonemptyCompacts X}
    (h₁ : IsStrictAttractorOn w hw U₁ A) (h₂ : IsStrictAttractorOn w hw U₂ A) :
    IsStrictAttractorOn w hw (U₁ ∪ U₂) A := by
  refine ⟨h₁.isOpen.union h₂.isOpen, h₁.subset.trans subset_union_left, fun K hK ↦ ?_⟩
  -- Step 1: Separate the disjoint compact sets `K \ U₂` and `K \ U₁` in the Hausdorff space `X`.
  have hdisj : Disjoint ((K : Set X) \ U₂) ((K : Set X) \ U₁) :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ (hK hx₁.1).elim hx₂.2 hx₁.2
  obtain ⟨V₁, V₂, hV₁, hV₂, hF₁V₁, hF₂V₂, hVdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    (K.isCompact.diff h₂.isOpen) (K.isCompact.diff h₁.isOpen) hdisj
  -- Step 2: Shrink `K` into compact pieces `C₁ ⊆ U₁` and `C₂ ⊆ U₂` with `K = C₁ ∪ C₂`.
  let C₁ : Set X := (K : Set X) \ V₂
  let C₂ : Set X := (K : Set X) \ V₁
  have hC₁U₁ : C₁ ⊆ U₁ := fun x ⟨hxK, hxV₂⟩ ↦ by_contra fun hxU₁ ↦ hxV₂ (hF₂V₂ ⟨hxK, hxU₁⟩)
  have hC₂U₂ : C₂ ⊆ U₂ := fun x ⟨hxK, hxV₁⟩ ↦ by_contra fun hxU₂ ↦ hxV₁ (hF₁V₁ ⟨hxK, hxU₂⟩)
  have hK_eq : (K : Set X) = C₁ ∪ C₂ := by
    refine Subset.antisymm (fun x hxK ↦ ?_) (union_subset sdiff_subset sdiff_subset)
    by_cases hxV₂ : x ∈ V₂
    · exact Or.inr ⟨hxK, hVdisj.notMem_of_mem_right hxV₂⟩
    · exact Or.inl ⟨hxK, hxV₂⟩
  -- Step 3: Reduce to the nonempty pieces and pass the limit through `hutchinsonOp_sup`.
  rcases C₁.eq_empty_or_nonempty with hC₁ | hC₁
  · exact h₂.tendsto (by rw [hK_eq, hC₁, empty_union]; exact hC₂U₂)
  · rcases C₂.eq_empty_or_nonempty with hC₂ | hC₂
    · exact h₁.tendsto (by rw [hK_eq, hC₂, union_empty]; exact hC₁U₁)
    · let K₁ : NonemptyCompacts X := ⟨⟨C₁, K.isCompact.diff hV₂⟩, hC₁⟩
      let K₂ : NonemptyCompacts X := ⟨⟨C₂, K.isCompact.diff hV₁⟩, hC₂⟩
      have hKK : K = K₁ ⊔ K₂ := NonemptyCompacts.ext hK_eq
      rw [hKK]
      simp_rw [iterate_hutchinsonOp_sup]
      simpa only [sup_idem] using (h₁.tendsto hC₁U₁).sup_nhds (h₂.tendsto hC₂U₂)

private lemma isStrictAttractorOn_biUnion_finset {α : Type*} {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X} {s : Finset α} (hs : s.Nonempty)
    {U : α → Set X} (hU : ∀ a ∈ s, IsStrictAttractorOn w hw (U a) A) :
    IsStrictAttractorOn w hw (⋃ a ∈ s, U a) A := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hU a (Finset.mem_singleton_self a)
  | cons a t hat _ht ih =>
    have hcons : (⋃ b ∈ Finset.cons a t hat, U b) = U a ∪ ⋃ b ∈ t, U b := by ext; simp
    rw [hcons]
    exact (hU a (Finset.mem_cons_self a t)).union
      (ih fun b hb ↦ hU b (Finset.mem_cons_of_mem hb))

/-- On a Hausdorff space $X$, if $A \in \mathcal{K}(X)$ is a strict attractor of $w$, then its basin
`strictAttractorBasin w hw A` is itself an attracting open neighborhood of $A$. -/
theorem IsStrictAttractor.isStrictAttractorOn_basin {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X} (hA : IsStrictAttractor w hw A) :
    IsStrictAttractorOn w hw (strictAttractorBasin w hw A) A := by
  obtain ⟨U₀, hU₀⟩ := hA
  refine ⟨isOpen_strictAttractorBasin w hw A,
    hU₀.subset.trans (subset_strictAttractorBasin hU₀), fun K hK ↦ ?_⟩
  let S := {U : Set X | IsStrictAttractorOn w hw U A}
  have hcover : (K : Set X) ⊆ ⋃ u : S, u.val := by rwa [← sUnion_eq_iUnion]
  obtain ⟨t, ht⟩ :=
    K.isCompact.elim_finite_subcover (fun u : S ↦ u.val) (fun u ↦ u.property.isOpen) hcover
  have ht_ne : t.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty; subst h_empty
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at ht
    exact K.nonempty.ne_empty ht
  exact (isStrictAttractorOn_biUnion_finset ht_ne (U :=
    fun u : S ↦ u.val) fun u _ ↦ u.property).tendsto ht

/-- On a Hausdorff space $X$, `strictAttractorBasin w hw A` is the greatest attracting open
neighborhood of any strict attractor $A$. -/
theorem IsStrictAttractor.isGreatest_strictAttractorBasin {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} {A : NonemptyCompacts X} (hA : IsStrictAttractor w hw A) :
    IsGreatest {U : Set X | IsStrictAttractorOn w hw U A} (strictAttractorBasin w hw A) :=
  ⟨hA.isStrictAttractorOn_basin, fun _ hU ↦ subset_strictAttractorBasin hU⟩

/-- On a Hausdorff space $X$, `strictAttractorBasin w hw A = Set.univ` iff $A$ has full basin. -/
theorem strictAttractorBasin_eq_univ_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} :
    strictAttractorBasin w hw A = Set.univ ↔ IsStrictAttractorFullBasin w hw A := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_univ_of_univ_subset (subset_strictAttractorBasin
    h.isStrictAttractorOn_univ)⟩
  obtain ⟨x, _⟩ := A.nonempty
  obtain ⟨U, hU, _⟩ := mem_strictAttractorBasin_iff.mp (h ▸ mem_univ x)
  have hOn : IsStrictAttractorOn w hw Set.univ A :=
    h ▸ hU.isStrictAttractor.isStrictAttractorOn_basin
  exact isStrictAttractorFullBasin_iff_on_univ.mpr hOn

/-- Uniqueness of full-basin strict attractors on a Hausdorff space $X$. -/
theorem IsStrictAttractorFullBasin.unique {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A₁ A₂ : NonemptyCompacts X}
    (h₁ : IsStrictAttractorFullBasin w hw A₁) (h₂ : IsStrictAttractorFullBasin w hw A₂) :
    A₁ = A₂ := tendsto_nhds_unique (h₁ A₁) (h₂ A₁)

/-- On a Hausdorff space $X$, every strict attractor satisfies $\mathcal{H}_w(A) = A$. -/
theorem IsStrictAttractor.hutchinsonOp_eq {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} (hA : IsStrictAttractor w hw A) :
    hutchinsonOp w hw A = A := by
  obtain ⟨U, hU⟩ := hA
  have ht : Tendsto (fun n ↦ (hutchinsonOp w hw)^[n] A) atTop (𝓝 A) := hU.tendsto hU.subset
  have h1 : Tendsto (fun n ↦ (hutchinsonOp w hw)^[n + 1] A) atTop (𝓝 (hutchinsonOp w hw A)) := by
    simp_rw [Function.iterate_succ_apply']
    exact ((continuous_hutchinsonOp w hw).tendsto A).comp ht
  exact tendsto_nhds_unique h1 (ht.comp (tendsto_add_atTop_nat 1))

/-- Set-level self-similarity $\mathcal{U}_w(A) = A$ for a strict attractor on a Hausdorff space. -/
theorem IsStrictAttractor.setHutchinsonOp_eq {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} (hA : IsStrictAttractor w hw A) :
    setHutchinsonOp w (A : Set X) = (A : Set X) := by
  rw [← coe_hutchinsonOp_eq_setHutchinsonOp w hw A, hA.hutchinsonOp_eq]

/-- On a Hausdorff space $X$, every strict attractor $A \in \mathcal{K}(X)$ is a separable subspace
of $X$. -/
theorem IsStrictAttractor.separableSpace {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} (hA : IsStrictAttractor w hw A) :
    SeparableSpace ↥(A : Set X) := by
  have hfix : ∀ n : ℕ, (hutchinsonOp w hw)^[n] A = A :=
    fun n ↦ Function.IsFixedPt.iterate hA.hutchinsonOp_eq n
  obtain ⟨U, hU⟩ := hA
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  have hsubA : ∀ n : ℕ, (((hutchinsonOp w hw)^[n] {x₀} : NonemptyCompacts X) : Set X) ⊆ A := by
    intro n
    have hle : ({x₀} : NonemptyCompacts X) ≤ A := NonemptyCompacts.singleton_le_iff.mpr hx₀
    exact SetLike.coe_subset_coe.mpr ((iterate_hutchinsonOp_mono w hw n hle).trans_eq (hfix n))
  have htLow := (NonemptyCompacts.tendsto_iff_upper_and_lower.mp
    (hU.tendsto (K := {x₀}) (singleton_subset_iff.mpr (hU.subset hx₀)))).2
  let D : Set X := ⋃ n : ℕ, (((hutchinsonOp w hw)^[n] {x₀} : NonemptyCompacts X) : Set X)
  have hD_count : (Subtype.val ⁻¹' D : Set ↥(A : Set X)).Countable :=
    (countable_iUnion fun n ↦
      (finite_iterate_hutchinsonOp_singleton w hw x₀ n).countable).preimage Subtype.val_injective
  refine ⟨⟨Subtype.val ⁻¹' D, hD_count, dense_iff_inter_open.mpr fun W hW ⟨⟨x, hxA⟩, hxW⟩ ↦ ?_⟩⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨n, y, hyK, hyV⟩ := (htLow V hV ⟨x, hxA, hxW⟩).exists
  exact ⟨⟨y, hsubA n hyK⟩, hyV, mem_iUnion.mpr ⟨n, hyK⟩⟩

end StrictAttractorHausdorff

section ConjugacyTransport

open Filter Set TopologicalSpace
open scoped Topology

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι] [Nonempty ι]

/-- Forward transport of `Dynamics.IsStrictAttractorOn` along a conjugating homeomorphism
$e : X \simeq_t Y$. -/
theorem IsStrictAttractorOn.map_homeomorph {wX : ι → X → X} {hwX : ∀ i : ι, Continuous (wX i)}
    {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)} (e : X ≃ₜ Y)
    (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x)) {U : Set X} {A : NonemptyCompacts X}
    (h : IsStrictAttractorOn wX hwX U A) :
    IsStrictAttractorOn wY hwY (e '' U) (A.map e e.continuous) := by
  refine ⟨e.isOpenMap U h.isOpen, image_mono h.subset, fun L hL ↦ ?_⟩
  let K : NonemptyCompacts X := L.map e.symm e.symm.continuous
  have hKU : (K : Set X) ⊆ U := by
    simpa only [K, NonemptyCompacts.coe_map, image_image, e.symm_apply_apply, image_id'] using
      image_mono (f := e.symm) hL
  have hKL : K.map e e.continuous = L := by apply NonemptyCompacts.ext; simp [K, image_image]
  have hiter : ∀ n : ℕ, (hutchinsonOp wY hwY)^[n] L =
      ((hutchinsonOp wX hwX)^[n] K).map e e.continuous := fun n ↦ by
    rw [← hKL, map_iterate_hutchinsonOp_semiconj e.continuous hconj]
  simp_rw [hiter]
  exact (e.continuous.nonemptyCompacts_map.tendsto A).comp (h.tendsto hKU)

/-- Equivalence of `Dynamics.IsStrictAttractorOn` across a conjugating homeomorphism
$e : X \simeq_t Y$. -/
theorem isStrictAttractorOn_map_homeomorph_iff {wX : ι → X → X}
    {hwX : ∀ i : ι, Continuous (wX i)} {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)}
    (e : X ≃ₜ Y) (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x))
    {U : Set X} {A : NonemptyCompacts X} :
    IsStrictAttractorOn wY hwY (e '' U) (A.map e e.continuous) ↔
      IsStrictAttractorOn wX hwX U A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_homeomorph e hconj⟩
  have hsymm : ∀ i : ι, ∀ y : Y, e.symm (wY i y) = wX i (e.symm y) := fun i y ↦
    e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])
  have h' : IsStrictAttractorOn wX hwX (e.symm '' (e '' U))
      ((A.map e e.continuous).map e.symm e.symm.continuous) := h.map_homeomorph e.symm hsymm
  have hU : e.symm '' (e '' U) = U := by simp [image_image]
  have hA : (A.map e e.continuous).map e.symm e.symm.continuous = A := by
    apply NonemptyCompacts.ext; simp [image_image]
  rwa [hU, hA] at h'

/-- Forward transport of `Dynamics.IsStrictAttractor` along a conjugating homeomorphism
$e : X \simeq_t Y$. -/
theorem IsStrictAttractor.map_homeomorph {wX : ι → X → X} {hwX : ∀ i : ι, Continuous (wX i)}
    {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)} (e : X ≃ₜ Y)
    (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x)) {A : NonemptyCompacts X}
    (h : IsStrictAttractor wX hwX A) :
    IsStrictAttractor wY hwY (A.map e e.continuous) :=
  let ⟨U, hU⟩ := h; ⟨e '' U, hU.map_homeomorph e hconj⟩

/-- Equivalence of `Dynamics.IsStrictAttractor` across a conjugating homeomorphism
$e : X \simeq_t Y$. -/
theorem isStrictAttractor_map_homeomorph_iff {wX : ι → X → X}
    {hwX : ∀ i : ι, Continuous (wX i)} {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)}
    (e : X ≃ₜ Y) (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x))
    {A : NonemptyCompacts X} :
    IsStrictAttractor wY hwY (A.map e e.continuous) ↔ IsStrictAttractor wX hwX A := by
  refine ⟨fun ⟨V, hV⟩ ↦ ⟨e.symm '' V, ?_⟩, fun h ↦ h.map_homeomorph e hconj⟩
  have hV_eq : e '' (e.symm '' V) = V := by simp [image_image]
  exact (isStrictAttractorOn_map_homeomorph_iff e hconj).mp (hV_eq.symm ▸ hV)

/-- Forward transport of `Dynamics.IsStrictAttractorFullBasin` along a conjugating homeomorphism
$e : X \simeq_t Y$. -/
theorem IsStrictAttractorFullBasin.map_homeomorph {wX : ι → X → X}
    {hwX : ∀ i : ι, Continuous (wX i)} {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)}
    (e : X ≃ₜ Y) (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x))
    {A : NonemptyCompacts X} (h : IsStrictAttractorFullBasin wX hwX A) :
    IsStrictAttractorFullBasin wY hwY (A.map e e.continuous) := by
  rw [isStrictAttractorFullBasin_iff_on_univ]
  have huniv : e '' (univ : Set X) = univ := image_univ.trans e.surjective.range_eq
  exact huniv ▸ h.isStrictAttractorOn_univ.map_homeomorph e hconj

/-- Equivalence of `Dynamics.IsStrictAttractorFullBasin` across a conjugating homeomorphism
$e : X \simeq_t Y$. -/
theorem isStrictAttractorFullBasin_map_homeomorph_iff {wX : ι → X → X}
    {hwX : ∀ i : ι, Continuous (wX i)} {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)}
    (e : X ≃ₜ Y) (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x))
    {A : NonemptyCompacts X} :
    IsStrictAttractorFullBasin wY hwY (A.map e e.continuous) ↔
      IsStrictAttractorFullBasin wX hwX A := by
  have huniv : e '' (univ : Set X) = univ := image_univ.trans e.surjective.range_eq
  rw [isStrictAttractorFullBasin_iff_on_univ, isStrictAttractorFullBasin_iff_on_univ, ← huniv,
    isStrictAttractorOn_map_homeomorph_iff e hconj]

/-- Equivariance of `Dynamics.strictAttractorBasin` under a conjugating homeomorphism
$e : X \simeq_t Y$: $\mathcal{B}_{w^{(Y)}}(e(A)) = e(\mathcal{B}_{w^{(X)}}(A))$. -/
theorem strictAttractorBasin_map_homeomorph {wX : ι → X → X}
    {hwX : ∀ i : ι, Continuous (wX i)} {wY : ι → Y → Y} {hwY : ∀ i : ι, Continuous (wY i)}
    (e : X ≃ₜ Y) (hconj : ∀ i : ι, ∀ x : X, e (wX i x) = wY i (e x))
    (A : NonemptyCompacts X) :
    strictAttractorBasin wY hwY (A.map e e.continuous) = e '' strictAttractorBasin wX hwX A := by
  ext y; simp only [mem_strictAttractorBasin_iff, mem_image]
  refine ⟨fun ⟨V, hV, hyV⟩ ↦ ?_, ?_⟩
  · have hV_eq : e '' (e.symm '' V) = V := by simp [image_image]
    exact ⟨e.symm y, ⟨e.symm '' V, (isStrictAttractorOn_map_homeomorph_iff e hconj).mp
      (hV_eq.symm ▸ hV), mem_image_of_mem e.symm hyV⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨U, hU, hxU⟩, rfl⟩
    exact ⟨e '' U, hU.map_homeomorph e hconj, mem_image_of_mem e hxU⟩

end ConjugacyTransport

section HyperbolicBridge

open Set TopologicalSpace
open scoped NNReal

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- On a nonempty complete metric space $X$, the Hutchinson–Barnsley attractor of any hyperbolic IFS
$w$ is a strict Vietoris attractor with full basin. -/
theorem IsHyperbolicIFS.isStrictAttractorFullBasin_attractor {w : ι → X → X}
    (hw : IsHyperbolicIFS w) :
    IsStrictAttractorFullBasin w hw.continuous hw.attractor :=
  fun K ↦ tendsto_iterate_hutchinsonOp hw K

/-- On a nonempty complete metric space $X$, the attractor of an IFS hyperbolic with contraction
factor $r < 1$ is a strict Vietoris attractor with full basin. -/
theorem IsHyperbolicIFSWith.isStrictAttractorFullBasin_attractor {r : ℝ≥0} {w : ι → X → X}
    (hr : IsHyperbolicIFSWith r w) :
    IsStrictAttractorFullBasin w hr.continuous hr.attractor := by
  rw [hr.attractor_eq]
  exact hr.isHyperbolicIFS.isStrictAttractorFullBasin_attractor

/-- On a nonempty complete metric space $X$, if $w$ is a hyperbolic IFS and $B \in \mathcal{K}(X)$
satisfies $\bigcup_{i \in \iota} w_i(B) = B$, then $B$ is a strict Vietoris attractor of $w$ with
full basin. -/
theorem isStrictAttractorFullBasin_of_isHyperbolicIFS_of_iUnion_image_eq {w : ι → X → X}
    (hw : IsHyperbolicIFS w) {B : NonemptyCompacts X}
    (hB : (⋃ i : ι, w i '' (B : Set X)) = (B : Set X)) :
    IsStrictAttractorFullBasin w hw.continuous B := by
  rw [eq_attractor_of_iUnion_image_eq hw hB]
  exact hw.isStrictAttractorFullBasin_attractor

end HyperbolicBridge

section ProductStrictAttractor

open Filter Set TopologicalSpace
open scoped Topology

variable {ι₁ ι₂ X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂]

/-- If $A_1 \in \mathcal{K}(X_1)$ is a strict attractor of $w_1$ on $U_1$ and
$A_2 \in \mathcal{K}(X_2)$ is a strict attractor of $w_2$ on $U_2$, then
$A_1 \times A_2 \in \mathcal{K}(X_1 \times X_2)$ is a strict attractor of `prodIFS w₁ w₂` on
$U_1 \times U_2$. -/
theorem IsStrictAttractorOn.prod {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)}
    {U₁ : Set X₁} {A₁ : NonemptyCompacts X₁}
    {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)}
    {U₂ : Set X₂} {A₂ : NonemptyCompacts X₂}
    (h₁ : IsStrictAttractorOn w₁ hw₁ U₁ A₁) (h₂ : IsStrictAttractorOn w₂ hw₂ U₂ A₂) :
    IsStrictAttractorOn (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (U₁ ×ˢ U₂) (A₁ ×ˢ A₂) := by
  refine ⟨h₁.isOpen.prod h₂.isOpen, prod_mono h₁.subset h₂.subset, fun K hK ↦ ?_⟩
  obtain ⟨⟨x₁, x₂⟩, hxK⟩ := K.nonempty
  obtain ⟨hx₁U₁, hx₂U₂⟩ : x₁ ∈ U₁ ∧ x₂ ∈ U₂ := hK hxK
  let K₁ : NonemptyCompacts X₁ := K.map Prod.fst continuous_fst
  let K₂ : NonemptyCompacts X₂ := K.map Prod.snd continuous_snd
  have hK₁U₁ : (K₁ : Set X₁) ⊆ U₁ := by rintro _ ⟨p, hp, rfl⟩; exact (hK hp).1
  have hK₂U₂ : (K₂ : Set X₂) ⊆ U₂ := by rintro _ ⟨p, hp, rfl⟩; exact (hK hp).2
  have hLK : (({x₁} : NonemptyCompacts X₁) ×ˢ ({x₂} : NonemptyCompacts X₂)) ≤ K := by
    intro p hp; rcases mem_prod.mp hp with ⟨rfl, rfl⟩; exact hxK
  have hKM : K ≤ K₁ ×ˢ K₂ := fun p hp ↦ ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
  refine NonemptyCompacts.tendsto_of_le_of_tendsto
    (fun n ↦ iterate_hutchinsonOp_mono (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) n hLK)
    (fun n ↦ iterate_hutchinsonOp_mono (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) n hKM) ?_ ?_
  · rw [funext fun n ↦ iterate_hutchinsonOp_prodIFS_prod hw₁ hw₂ n {x₁} {x₂}]
    exact (NonemptyCompacts.continuous_prod.tendsto (A₁, A₂)).comp
      ((h₁.tendsto (singleton_subset_iff.mpr hx₁U₁)).prodMk_nhds
        (h₂.tendsto (singleton_subset_iff.mpr hx₂U₂)))
  · rw [funext fun n ↦ iterate_hutchinsonOp_prodIFS_prod hw₁ hw₂ n K₁ K₂]
    exact (NonemptyCompacts.continuous_prod.tendsto (A₁, A₂)).comp
      ((h₁.tendsto hK₁U₁).prodMk_nhds (h₂.tendsto hK₂U₂))

/-- Cartesian product of strict attractors: if $A_1$ and $A_2$ are strict attractors of $w_1$ and
$w_2$, then $A_1 \times A_2$ is a strict attractor of `prodIFS w₁ w₂`. -/
theorem IsStrictAttractor.prod {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)}
    {A₁ : NonemptyCompacts X₁} {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)}
    {A₂ : NonemptyCompacts X₂} (h₁ : IsStrictAttractor w₁ hw₁ A₁)
    (h₂ : IsStrictAttractor w₂ hw₂ A₂) :
    IsStrictAttractor (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (A₁ ×ˢ A₂) :=
  let ⟨_, hU₁⟩ := h₁; let ⟨_, hU₂⟩ := h₂; (hU₁.prod hU₂).isStrictAttractor

/-- Cartesian product of full-basin strict attractors: full basins multiply to a full basin. -/
theorem IsStrictAttractorFullBasin.prod {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)}
    {A₁ : NonemptyCompacts X₁} {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)}
    {A₂ : NonemptyCompacts X₂} (h₁ : IsStrictAttractorFullBasin w₁ hw₁ A₁)
    (h₂ : IsStrictAttractorFullBasin w₂ hw₂ A₂) :
    IsStrictAttractorFullBasin (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (A₁ ×ˢ A₂) := by
  rw [isStrictAttractorFullBasin_iff_on_univ]
  simpa only [univ_prod_univ] using h₁.isStrictAttractorOn_univ.prod h₂.isStrictAttractorOn_univ

/-- Inclusion $\mathcal{B}_{w_1}(A_1) \times \mathcal{B}_{w_2}(A_2) \subseteq
\mathcal{B}_{w_1 \times w_2}(A_1 \times A_2)$ of basins under Cartesian products. -/
theorem prod_strictAttractorBasin_subset {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)}
    (A₁ : NonemptyCompacts X₁) {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)}
    (A₂ : NonemptyCompacts X₂) :
    strictAttractorBasin w₁ hw₁ A₁ ×ˢ strictAttractorBasin w₂ hw₂ A₂ ⊆
      strictAttractorBasin (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂) (A₁ ×ˢ A₂) := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  obtain ⟨U₁, hU₁, hx₁U₁⟩ := mem_strictAttractorBasin_iff.mp hx₁
  obtain ⟨U₂, hU₂, hx₂U₂⟩ := mem_strictAttractorBasin_iff.mp hx₂
  exact subset_strictAttractorBasin (hU₁.prod hU₂) ⟨hx₁U₁, hx₂U₂⟩

/-- On Hausdorff spaces $X_1$ and $X_2$, the product of the maximal basins of strict attractors
$A_1$ and $A_2$ is an attracting open neighborhood of $A_1 \times A_2$. -/
theorem IsStrictAttractor.isStrictAttractorOn_prod_basin [T2Space X₁] [T2Space X₂]
    {w₁ : ι₁ → X₁ → X₁} {hw₁ : ∀ i : ι₁, Continuous (w₁ i)} {A₁ : NonemptyCompacts X₁}
    {w₂ : ι₂ → X₂ → X₂} {hw₂ : ∀ j : ι₂, Continuous (w₂ j)} {A₂ : NonemptyCompacts X₂}
    (h₁ : IsStrictAttractor w₁ hw₁ A₁) (h₂ : IsStrictAttractor w₂ hw₂ A₂) :
    IsStrictAttractorOn (prodIFS w₁ w₂) (continuous_prodIFS hw₁ hw₂)
      (strictAttractorBasin w₁ hw₁ A₁ ×ˢ strictAttractorBasin w₂ hw₂ A₂) (A₁ ×ˢ A₂) :=
  h₁.isStrictAttractorOn_basin.prod h₂.isStrictAttractorOn_basin

end ProductStrictAttractor

section ConcreteWitnesses

open Filter Set TopologicalSpace
open scoped Topology

/-- Positive witness on $\mathbb{R}$: the attractor of `Dynamics.halfContractionIFS` ($w_i(x) =
\frac{1}{2}x + i$) is a strict Vietoris attractor with full basin. -/
theorem isStrictAttractorFullBasin_halfContractionIFS :
    IsStrictAttractorFullBasin halfContractionIFS isHyperbolicIFS_halfContractionIFS.continuous
      isHyperbolicIFS_halfContractionIFS.attractor :=
  isHyperbolicIFS_halfContractionIFS.isStrictAttractorFullBasin_attractor

/-- Positive witness on $\mathbb{R}$: the attractor of `Dynamics.halfContractionIFS` is a strict
Vietoris attractor. -/
theorem isStrictAttractor_halfContractionIFS :
    IsStrictAttractor halfContractionIFS isHyperbolicIFS_halfContractionIFS.continuous
      isHyperbolicIFS_halfContractionIFS.attractor :=
  isStrictAttractorFullBasin_halfContractionIFS.isStrictAttractor

/-- Existential positive witness: `Dynamics.halfContractionIFS` on $\mathbb{R}$ admits a strict
Vietoris attractor with full basin. -/
theorem exists_isStrictAttractorFullBasin_halfContractionIFS : ∃ A : NonemptyCompacts ℝ,
    IsStrictAttractorFullBasin halfContractionIFS isHyperbolicIFS_halfContractionIFS.continuous A :=
  ⟨isHyperbolicIFS_halfContractionIFS.attractor, isStrictAttractorFullBasin_halfContractionIFS⟩

/-- Negative witness on $\mathbb{R}$: the two-branch identity IFS `Dynamics.identityIFS` ($u_i(x) =
x$) admits no strict Vietoris attractor $A \in \mathcal{K}(\mathbb{R})$. -/
theorem not_isStrictAttractor_identityIFS :
    ∀ A : NonemptyCompacts ℝ, ¬ IsStrictAttractor identityIFS (fun _ ↦ continuous_id) A := by
  intro A ⟨U, hU⟩
  have hid_op : ∀ K : NonemptyCompacts ℝ,
      hutchinsonOp identityIFS (fun _ ↦ continuous_id) K = K := fun K ↦ by
    apply NonemptyCompacts.ext
    ext x
    simpa [identityIFS_apply] using mem_hutchinsonOp identityIFS (fun _ ↦ continuous_id) K (x := x)
  have hid_iter : ∀ (n : ℕ) (K : NonemptyCompacts ℝ),
      (hutchinsonOp identityIFS (fun _ ↦ continuous_id))^[n] K = K := fun n K ↦
    Function.IsFixedPt.iterate (hid_op K) n
  obtain ⟨a, haA⟩ := A.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU.isOpen a (hU.subset haA)
  have hbU : a + ε / 2 ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have ha_eq : ({a} : NonemptyCompacts ℝ) = A := by
    have ht := hU.tendsto (K := {a}) (singleton_subset_iff.mpr (hU.subset haA))
    simp_rw [hid_iter] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hb_eq : ({a + ε / 2} : NonemptyCompacts ℝ) = A := by
    have ht := hU.tendsto (K := {a + ε / 2}) (singleton_subset_iff.mpr hbU)
    simp_rw [hid_iter] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hab : a = a + ε / 2 := NonemptyCompacts.singleton_inj.mp (ha_eq.trans hb_eq.symm)
  linarith

end ConcreteWitnesses

end Dynamics
