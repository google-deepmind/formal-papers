module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone

/-!
# Combinatorial Spheres, Balls, Metric Spheres, and Collapsibility

Defines geometric realizations of simplicial precomplexes, the combinatorial `1`-sphere
`Ŝ(σ, K)`, the combinatorial `1`-ball `B̂(σ, K)`, and the metric `1/2`-sphere `S(σ, K)` centered
at a face `σ` of an abstract simplicial complex `K`. Under Gromov's flag-no-square condition
(`AbstractSimplicialComplex.IsFlagNoSquare`), proves the join description of `Ŝ(σ, K)`, the
simplicial collapse of `B̂(σ, K)` onto `simplex σ`, and the contractibility of `|B̂(σ, K)|`.

## Main declarations

- `PreAbstractSimplicialComplex.Realization`, `PreAbstractSimplicialComplex.inclusion`,
  `PreAbstractSimplicialComplex.Realization.homeomorphSubtype`,
  `PreAbstractSimplicialComplex.Realization.homeomorphAbstract`:
  subspace realizations of simplicial precomplexes and canonical homeomorphisms.
- `AbstractSimplicialComplex.combSphereVertices`, `AbstractSimplicialComplex.combSphere`,
  `AbstractSimplicialComplex.combBall`, `AbstractSimplicialComplex.metricSphere`:
  the combinatorial `1`-sphere `Ŝ(σ, K)`, combinatorial `1`-ball `B̂(σ, K)`, and metric
  `1/2`-sphere `S(σ, K)`.
- `AbstractSimplicialComplex.describe_combSphere`,
  `AbstractSimplicialComplex.combSphere_le_combBall`,
  `AbstractSimplicialComplex.mem_combBall_iff_subset_union`:
  join description of `Ŝ(σ, K)` and full-subcomplex characterization of `B̂(σ, K)` under
  `IsFlagNoSquare`.
- `AbstractSimplicialComplex.collapsesTo_combBall_simplex`,
  `AbstractSimplicialComplex.collapsible_combBall`,
  `AbstractSimplicialComplex.exists_strong_deformation_retraction_combBall`,
  `AbstractSimplicialComplex.contractibleSpace_combBall_realization`,
  `AbstractSimplicialComplex.contractibleSpace_combBall_realization_of_finite`:
  simplicial collapse, collapsibility, strong deformation retraction, and contractibility of
  `|B̂(σ, K)|`.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Set Topology TauCeti TauCeti.SetLike
open scoped BigOperators

/-! ### 1. Precomplex realizations, combinatorial spheres, balls, and metric spheres -/

namespace PreAbstractSimplicialComplex
section Realization
variable {ι : Type*}

/-- The geometric realization of a simplicial precomplex `K` on `ι`. -/
abbrev Realization (K : PreAbstractSimplicialComplex ι) : Type _ :=
  { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
    x.val.support ∈ K }

/-- Definitional equation for `PreAbstractSimplicialComplex.Realization`. -/
lemma Realization_def (K : PreAbstractSimplicialComplex ι) : K.Realization =
    { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
      x.val.support ∈ K } := rfl

/-- The continuous inclusion `|K| → |L|` induced by `K ≤ L`. -/
abbrev inclusion {K L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L) :
    C(K.Realization, L.Realization) := ContinuousMap.inclusion
  (s := { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
    x.val.support ∈ K })
  (t := { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
    x.val.support ∈ L }) fun _ hx ↦ hKL hx

/-- Coordinate-preserving homeomorphism onto `{ x : Realization A // x.1.support ∈ K }`. -/
def Realization.homeomorphSubtype (K : PreAbstractSimplicialComplex ι)
    {A : AbstractSimplicialComplex ι} (hKA : K ≤ A.toPreAbstractSimplicialComplex) :
    K.Realization ≃ₜ { x : AbstractSimplicialComplex.Realization A // x.val.support ∈ K } := by
  classical
  exact K.ambientHomeomorph (le_top K) hKA

/-- Homeomorphism between `A.toPreAbstractSimplicialComplex.Realization` and `A.Realization`. -/
def Realization.homeomorphAbstract (A : AbstractSimplicialComplex ι) :
    A.toPreAbstractSimplicialComplex.Realization ≃ₜ AbstractSimplicialComplex.Realization A := by
  classical
  exact (A.toPreAbstractSimplicialComplex.ambientHomeomorph
    (le_top A.toPreAbstractSimplicialComplex) le_rfl).trans
    ((Homeomorph.setCongr (Set.eq_univ_of_forall (s :=
      { x : AbstractSimplicialComplex.Realization A |
        x.val.support ∈ A.toPreAbstractSimplicialComplex })
      fun x ↦ AbstractSimplicialComplex.support_mem A x)).trans (Homeomorph.Set.univ _))

end Realization
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section CombinatorialNeighborhood
variable {ι : Type*}

/-- Vertices of the combinatorial `1`-sphere centered at `σ` in `K`. -/
@[expose] def combSphereVertices (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Set ι :=
  { v : ι | v ∉ σ ∧ ∃ w ∈ σ, K.oneSkeleton.Adj v w }

@[simp, grind =] lemma mem_combSphereVertices_iff {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} {v : ι} :
    v ∈ K.combSphereVertices σ ↔ v ∉ σ ∧ ∃ w ∈ σ, K.oneSkeleton.Adj v w := Iff.rfl

/-- The combinatorial `1`-sphere `Ŝ(σ, K)` centered at `σ`. -/
@[expose] def combSphere (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := { τ | τ ∈ K ∧ ∀ v ∈ τ, v ∉ σ ∧ ∃ w ∈ σ, K.oneSkeleton.Adj v w }
  isRelLowerSet_faces := fun _ ⟨hK, hV⟩ ↦ ⟨(K.isRelLowerSet_faces hK).1,
    fun _ hρ hne ↦ ⟨(K.isRelLowerSet_faces hK).2 hρ hne, fun v hv ↦ hV v (hρ hv)⟩⟩

/-- Definitional equation for `AbstractSimplicialComplex.combSphere`. -/
lemma combSphere_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) : K.combSphere σ =
    { faces := { τ | τ ∈ K ∧ ∀ v ∈ τ, v ∉ σ ∧ ∃ w ∈ σ, K.oneSkeleton.Adj v w }
      isRelLowerSet_faces := (K.combSphere σ).isRelLowerSet_faces } := rfl

@[simp, grind =] lemma mem_combSphere_iff {K : AbstractSimplicialComplex ι} {σ τ : Finset ι} :
    τ ∈ K.combSphere σ ↔
      τ ∈ K ∧ ∀ v ∈ τ, v ∉ σ ∧ ∃ w ∈ σ, K.oneSkeleton.Adj v w := Iff.rfl

/-- `K.combSphere σ` is a subcomplex of `K`. -/
theorem combSphere_le (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    K.combSphere σ ≤ K.toPreAbstractSimplicialComplex := fun _ hτ ↦ hτ.1

/-- The combinatorial `1`-ball `B̂(σ, K)` centered at `σ`. -/
@[expose] def combBall (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := { τ | τ ∈ K ∧ ∃ ρ ∈ K, τ ⊆ ρ ∧ ∃ w ∈ ρ, w ∈ σ }
  isRelLowerSet_faces := fun _ ⟨hK, ρ, hρ, hτρ, w, hwρ, hwσ⟩ ↦
    ⟨(K.isRelLowerSet_faces hK).1, fun _ hω hne ↦
      ⟨(K.isRelLowerSet_faces hK).2 hω hne, ρ, hρ, hω.trans hτρ, w, hwρ, hwσ⟩⟩

/-- Definitional equation for `AbstractSimplicialComplex.combBall`. -/
lemma combBall_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) : K.combBall σ =
    { faces := { τ | τ ∈ K ∧ ∃ ρ ∈ K, τ ⊆ ρ ∧ ∃ w ∈ ρ, w ∈ σ }
      isRelLowerSet_faces := (K.combBall σ).isRelLowerSet_faces } := rfl

@[simp, grind =] lemma mem_combBall_iff {K : AbstractSimplicialComplex ι} {σ τ : Finset ι} :
    τ ∈ K.combBall σ ↔ τ ∈ K ∧ ∃ ρ ∈ K, τ ⊆ ρ ∧ ∃ w ∈ ρ, w ∈ σ := Iff.rfl

/-- Characterization of `K.combBall σ` using Finset intersection. -/
lemma mem_combBall_inter_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {σ τ : Finset ι} : τ ∈ K.combBall σ ↔ τ ∈ K ∧ ∃ ρ ∈ K, τ ⊆ ρ ∧ (ρ ∩ σ).Nonempty := by
  simp only [mem_combBall_iff, Finset.Nonempty, Finset.mem_inter]

/-- `K.combBall σ` is a subcomplex of `K`. -/
theorem combBall_le (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    K.combBall σ ≤ K.toPreAbstractSimplicialComplex := fun _ hτ ↦ hτ.1

/-- Whenever `σ ∈ K`, `PreAbstractSimplicialComplex.simplex σ ≤ K.combBall σ`. -/
theorem simplex_le_combBall {K : AbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ K) :
    PreAbstractSimplicialComplex.simplex σ ≤ K.combBall σ := fun _ hτ ↦
  let ⟨⟨w, hwτ⟩, hτσ⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hτ
  ⟨(K.isRelLowerSet_faces hσ).2 hτσ ⟨w, hwτ⟩, σ, hσ, hτσ, w, hτσ hwτ, hτσ hwτ⟩

/-- The metric `1/2`-sphere `S(σ, K)` centered at `σ`. -/
@[expose] def metricSphere (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Type _ :=
  { x : (K.combBall σ).Realization // ∑ v ∈ σ, x.val.val v = (1 / 2 : ℝ) }

/-- Definitional equation for `AbstractSimplicialComplex.metricSphere`. -/
lemma metricSphere_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) : K.metricSphere σ =
    { x : (K.combBall σ).Realization // ∑ v ∈ σ, x.val.val v = (1 / 2 : ℝ) } := rfl

/-- Subspace topology on the metric `1/2`-sphere `K.metricSphere σ`. -/
instance instTopologicalSpaceMetricSphere (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    TopologicalSpace (K.metricSphere σ) := inferInstanceAs (TopologicalSpace
  { x : (K.combBall σ).Realization // ∑ v ∈ σ, x.val.val v = (1 / 2 : ℝ) })

/-- The metric `1/2`-sphere `K.metricSphere σ` is Hausdorff. -/
instance instT2SpaceMetricSphere (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    T2Space (K.metricSphere σ) := inferInstanceAs (T2Space
  { x : (K.combBall σ).Realization // ∑ v ∈ σ, x.val.val v = (1 / 2 : ℝ) })

@[simp, grind =] lemma metricSphere_sum_eq {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    (x : K.metricSphere σ) : ∑ v ∈ σ, x.val.val.val v = (1 / 2 : ℝ) := x.property

@[ext] lemma metricSphere_ext {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    {x y : K.metricSphere σ} (h : ∀ v, x.val.val.val v = y.val.val.val v) : x = y :=
  Subtype.ext (Subtype.ext (Subtype.ext (Finsupp.ext h)))

end CombinatorialNeighborhood

/-! ### 2. Description of the combinatorial 1-sphere under `IsFlagNoSquare` -/

section DescribeCombSphere
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {σ : Finset ι}

/-- Distinct vertices of a face `τ ∈ K` are adjacent in the `1`-skeleton `K.oneSkeleton`. -/
theorem oneSkeleton_adj_of_mem {K : AbstractSimplicialComplex ι} {τ : Finset ι}
    (hτ : τ ∈ K) {u v : ι} (hu : u ∈ τ) (hv : v ∈ τ) (hne : u ≠ v) :
    K.oneSkeleton.Adj u v := by
  classical
  exact oneSkeleton_adj.mpr ⟨hne, (K.isRelLowerSet_faces hτ).2
    (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩) ⟨u, by simp⟩⟩

/-- A nonempty finite clique in the `1`-skeleton of a flag complex `K` is a face of `K`. -/
theorem isFlag_mem_of_clique {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag)
    {τ : Finset ι} (hne : τ.Nonempty)
    (hclique : ∀ u ∈ τ, ∀ v ∈ τ, u ≠ v → K.oneSkeleton.Adj u v) : τ ∈ K := by
  classical
  refine (isFlag_iff.mp hflag) hne fun ρ hρ hcard ↦ ?_
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  exact (oneSkeleton_adj.mp (hclique u (hρ (Finset.mem_insert_self u {v})) v
    (hρ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) huv)).2

private theorem isFlag_insert_mem [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hflag : K.IsFlag) {τ : Finset ι} (hτ : τ ∈ K) {w : ι}
    (hadj : ∀ u ∈ τ, w ≠ u → K.oneSkeleton.Adj w u) : insert w τ ∈ K := by
  refine isFlag_mem_of_clique hflag (Finset.insert_nonempty w τ) fun x hx y hy hne ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
  exacts [(hne rfl).elim, hadj y hy' hne, (hadj x hx' hne.symm).symm,
    oneSkeleton_adj_of_mem hτ hx' hy' hne]

/-- **Join description of `Ŝ(σ, K)`**: if `K` is flag-no-square and `σ ∈ K`, then every
`τ ∈ K.combSphere σ` joins with some `w ∈ σ`. -/
theorem describe_combSphere [DecidableEq ι] (hK : K.IsFlagNoSquare) (hσ : σ ∈ K)
    {τ : Finset ι} (hτ : τ ∈ K.combSphere σ) : ∃ w ∈ σ, insert w τ ∈ K := by
  induction τ using Finset.induction with
  | empty => exact ((K.isRelLowerSet_faces hτ.1).1.ne_empty rfl).elim
  | @insert v τ' hv ih =>
    have hvv := (mem_combSphere_iff.mp hτ).2 v (Finset.mem_insert_self v τ')
    rcases τ'.eq_empty_or_nonempty with rfl | hτ'ne
    · obtain ⟨w, hwσ, hadj⟩ := hvv.2
      exact ⟨w, hwσ, by simpa [Finset.pair_comm] using (oneSkeleton_adj.mp hadj).2⟩
    · have hτ' : τ' ∈ K.combSphere σ :=
        (K.combSphere σ).isRelLowerSet_faces.mem_of_le hτ (Finset.subset_insert v τ') hτ'ne
      obtain ⟨w', hw'σ, hw'K⟩ := ih hτ'
      by_cases hvw' : K.oneSkeleton.Adj v w'
      · refine ⟨w', hw'σ, isFlag_insert_mem hK.isFlag hτ.1 fun u hu _ ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hvw'.symm
        · exact oneSkeleton_adj_of_mem hw'K (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hu') fun h ↦
              ((mem_combSphere_iff.mp hτ).2 u (Finset.mem_insert_of_mem hu')).1 (h ▸ hw'σ)
      · obtain ⟨v', hv'σ, hvv'⟩ := hvv.2
        refine ⟨v', hv'σ, isFlag_insert_mem hK.isFlag hτ.1 fun u hu _ ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hvv'.symm
        · have huv := (mem_combSphere_iff.mp hτ).2 u (Finset.mem_insert_of_mem hu')
          have hvu : v ≠ u := fun h ↦ hv (h ▸ hu')
          exact (hK.hasChordalFourCycles_oneSkeleton (v₀ := v) (v₁ := v') (v₂ := w')
            (v₃ := u) (fun h ↦ hvv.1 (h ▸ hv'σ)) (fun h ↦ hvv.1 (h ▸ hw'σ)) hvu
            (fun h ↦ hvw' (h ▸ hvv')) (fun h ↦ huv.1 (h ▸ hv'σ)) (fun h ↦ huv.1 (h ▸ hw'σ))
            hvv' (oneSkeleton_adj_of_mem hσ hv'σ hw'σ (fun h ↦ hvw' (h ▸ hvv')))
            (oneSkeleton_adj_of_mem hw'K (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem hu') (fun h ↦ huv.1 (h ▸ hw'σ)))
            (oneSkeleton_adj_of_mem hτ.1 (Finset.mem_insert_of_mem hu')
              (Finset.mem_insert_self _ _) hvu.symm)).resolve_left hvw'

/-- Under `IsFlagNoSquare` and `σ ∈ K`, `K.combSphere σ ≤ K.combBall σ`. -/
theorem combSphere_le_combBall (hK : K.IsFlagNoSquare) (hσ : σ ∈ K) :
    K.combSphere σ ≤ K.combBall σ := by
  classical
  intro τ hτ; obtain ⟨w, hwσ, hwτ⟩ := describe_combSphere hK hσ hτ
  exact ⟨hτ.1, insert w τ, hwτ, Finset.subset_insert _ _, w, Finset.mem_insert_self _ _, hwσ⟩

/-- Under `IsFlagNoSquare` and `σ ∈ K`, `K.combBall σ` is the full subcomplex of `K` spanned
by `σ ∪ K.combSphereVertices σ`. -/
theorem mem_combBall_iff_subset_union (hK : K.IsFlagNoSquare) (hσ : σ ∈ K) {τ : Finset ι} :
    τ ∈ K.combBall σ ↔
      τ ∈ K ∧ (τ : Set ι) ⊆ (σ : Set ι) ∪ K.combSphereVertices σ := by
  classical
  refine ⟨fun ⟨hK', ρ, hρ, hτρ, w, hwρ, hwσ⟩ ↦ ⟨hK', fun v hv ↦ by_cases Or.inl fun h ↦
      Or.inr ⟨h, w, hwσ, oneSkeleton_adj_of_mem hρ (hτρ hv) hwρ (fun e ↦ h (e ▸ hwσ))⟩⟩,
    fun ⟨hK', hsub⟩ ↦ ?_⟩
  let τ₂ := τ.filter (· ∉ σ)
  rcases τ₂.eq_empty_or_nonempty with hτ₂ | hτ₂ne
  · obtain ⟨w, hwτ⟩ := (K.isRelLowerSet_faces hK').1
    have hsubσ : τ ⊆ σ := fun _ hv ↦
      by_contra fun hn ↦ Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hv, hn⟩) hτ₂
    exact ⟨hK', σ, hσ, hsubσ, w, hsubσ hwτ, hsubσ hwτ⟩
  · have hτ₂sph : τ₂ ∈ K.combSphere σ :=
      ⟨(K.isRelLowerSet_faces hK').2 (Finset.filter_subset _ _) hτ₂ne, fun _ hv ↦
        (hsub (Finset.mem_filter.mp hv).1).resolve_left (Finset.mem_filter.mp hv).2⟩
    obtain ⟨w, hwσ, hwτ₂⟩ := describe_combSphere hK hσ hτ₂sph
    refine ⟨hK', insert w τ, isFlag_insert_mem hK.isFlag hK' fun u hu hwu ↦ ?_,
      Finset.subset_insert w τ, w, Finset.mem_insert_self w τ, hwσ⟩
    by_cases huσ : u ∈ σ
    · exact oneSkeleton_adj_of_mem hσ hwσ huσ hwu
    · exact oneSkeleton_adj_of_mem hwτ₂ (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, huσ⟩)) hwu

/-- For any face `ω` of the combinatorial `1`-ball `K.combBall σ` not contained in `σ`,
the difference `ω \ σ` lies in the combinatorial `1`-sphere `K.combSphere σ`. -/
theorem sdiff_mem_combSphere_of_mem_combBall [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {σ ω : Finset ι}
    (hω : ω ∈ K.combBall σ) (hne : (ω \ σ).Nonempty) : ω \ σ ∈ K.combSphere σ := by
  obtain ⟨hωK, ρ, hρK, hωρ, w, hwρ, hwσ⟩ := hω
  refine ⟨(K.isRelLowerSet_faces hωK).2 Finset.sdiff_subset hne, fun v hv ↦ ?_⟩
  obtain ⟨hvω, hvσ⟩ := Finset.mem_sdiff.mp hv
  exact ⟨hvσ, w, hwσ, oneSkeleton_adj_of_mem hρK (hωρ hvω) hwρ (fun h ↦ hvσ (h ▸ hwσ))⟩

end DescribeCombSphere

/-! ### 3. Simplicial collapse and contractibility of `B̂(σ, K)` -/

section CollapseCombBall
open PreAbstractSimplicialComplex
variable {ι : Type*}

private def intervalStage [DecidableEq ι] (L : PreAbstractSimplicialComplex ι)
    (R M : Finset ι) (a : ι) (U : Finset (Finset ι))
    (hdown : ∀ ⦃A B : Finset ι⦄, A ∈ U → B ⊆ A → B ∈ U) :
    PreAbstractSimplicialComplex ι where
  faces := L.faces ∪ { ω | ω.Nonempty ∧ ω ⊆ R ∪ M ∧ (R ⊆ ω → (ω \ R).erase a ∈ U) }
  isRelLowerSet_faces := fun _ hω ↦ Or.elim hω
    (fun hL ↦ ⟨(L.isRelLowerSet_faces hL).1, fun _ hρ hne ↦
      Or.inl ((L.isRelLowerSet_faces hL).2 hρ hne)⟩)
    fun ⟨hne, hRM, hU⟩ ↦ ⟨hne, fun _ hρ hne' ↦ Or.inr ⟨hne', hρ.trans hRM, fun hRρ ↦
      hdown (hU (hRρ.trans hρ))
        (Finset.erase_subset_erase _ (Finset.sdiff_subset_sdiff hρ subset_rfl))⟩⟩

private lemma collapsesTo_intervalStage [DecidableEq ι] (L : PreAbstractSimplicialComplex ι)
    {R M : Finset ι} {a : ι} (hRne : R.Nonempty) (hdisj : Disjoint R M) (haM : a ∈ M)
    (hno : ∀ ⦃ω : Finset ι⦄, ω ∈ L → ¬ R ⊆ ω)
    (hproper : ∀ ⦃ω : Finset ι⦄, ω.Nonempty → ω ⊆ R ∪ M → ¬ R ⊆ ω → ω ∈ L)
    (U : Finset (Finset ι)) (hUsub : ∀ A ∈ U, A ⊆ M.erase a)
    (hdown : ∀ ⦃A B : Finset ι⦄, A ∈ U → B ⊆ A → B ∈ U) :
    CollapsesTo (intervalStage L R M a U hdown) L := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · suffices intervalStage L R M a ∅ hdown = L by rw [this]
      exact SetLike.ext fun _ ↦ ⟨fun hω ↦ Or.elim hω id fun ⟨hne, hRM, hU⟩ ↦
        by_cases (fun hR ↦ (Finset.notMem_empty _ (hU hR)).elim) (hproper hne hRM), Or.inl⟩
    · obtain ⟨σ', hσ'U, hσ'max⟩ := Finset.exists_max_image U Finset.card hUne
      have haσ' : a ∉ σ' := fun h ↦ (Finset.mem_erase.mp (hUsub σ' hσ'U h)).1 rfl
      have hσ'M : σ' ⊆ M := (hUsub σ' hσ'U).trans (Finset.erase_subset a M)
      have haR : a ∉ R := Finset.disjoint_right.mp hdisj haM
      have hdisj' : Disjoint R σ' := hdisj.mono_right hσ'M
      have hsub : ∀ ⦃ω⦄, R ∪ σ' ⊆ ω → σ' ⊆ (ω \ R).erase a := fun _ hσω _ hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ haσ' (h ▸ hx), Finset.mem_sdiff.mpr
          ⟨hσω (Finset.mem_union_right R hx), Finset.disjoint_right.mp hdisj' hx⟩⟩
      let σ₀ := R ∪ σ'; let τ₀ := R ∪ insert a σ'
      have hfree : IsFreePair (intervalStage L R M a U hdown) σ₀ τ₀ := by
        refine ⟨Or.inr ⟨hRne.mono Finset.subset_union_left, Finset.union_subset
            Finset.subset_union_left (hσ'M.trans Finset.subset_union_right), fun _ ↦ by
            rwa [Finset.union_sdiff_cancel_left hdisj', Finset.erase_eq_of_notMem haσ']⟩,
          Or.inr ⟨hRne.mono Finset.subset_union_left, Finset.union_subset Finset.subset_union_left
              ((Finset.insert_subset_iff.mpr ⟨haM, hσ'M⟩).trans Finset.subset_union_right),
            fun _ ↦ by rwa [Finset.union_sdiff_cancel_left
              (Finset.disjoint_insert_right.mpr ⟨haR, hdisj'⟩), Finset.erase_insert haσ']⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset_union_right
            (Finset.subset_insert a σ'), fun h ↦ by
              have h' : R ∪ σ' = R ∪ insert a σ' := h
              exact (Finset.mem_union.mp
                (h' ▸ Finset.mem_union_right R (Finset.mem_insert_self _ _))).elim haR haσ'⟩,
          fun ω hω hσω ↦ ?_⟩
        have hRω : R ⊆ ω := Finset.subset_union_left.trans hσω
        rcases hω with hωL | ⟨_, _, hωU⟩
        · exact (hno hωL hRω).elim
        · have heq := Finset.eq_of_subset_of_card_le (hsub hσω) (hσ'max _ (hωU hRω))
          have hsplit : ω = R ∪ (ω \ R) := (Finset.union_sdiff_of_subset hRω).symm
          by_cases haω : a ∈ ω \ R
          · right; rw [hsplit, ← Finset.insert_erase haω, ← heq]
          · left; rw [hsplit, ← Finset.erase_eq_of_notMem haω, ← heq]
      let U' := U.erase σ'
      have hdown' : ∀ ⦃A B : Finset ι⦄, A ∈ U' → B ⊆ A → B ∈ U' := fun A _ hA hBA ↦
        Finset.mem_erase.mpr ⟨fun hB ↦ (Finset.mem_erase.mp hA).1
          (Finset.eq_of_subset_of_card_le (hB ▸ hBA)
            (hσ'max A (Finset.mem_of_mem_erase hA))).symm,
          hdown (Finset.mem_of_mem_erase hA) hBA⟩
      have hdel : deletion (intervalStage L R M a U hdown) σ₀ =
          intervalStage L R M a U' hdown' := SetLike.ext fun _ ↦ ⟨fun h ↦ by
        obtain ⟨hω, hnot⟩ := mem_deletion.mp h
        exact Or.elim hω Or.inl fun ⟨hne, hRM, hU⟩ ↦ Or.inr ⟨hne, hRM, fun hRω ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hnot (Finset.union_subset hRω fun _ hx ↦
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (heq ▸ hx))).1), hU hRω⟩⟩,
        fun h ↦ Or.elim h (fun hL ↦ mem_deletion.mpr ⟨Or.inl hL, fun hσω ↦
          hno hL (Finset.subset_union_left.trans hσω)⟩) fun ⟨hne, hRM, hU'⟩ ↦
          mem_deletion.mpr ⟨Or.inr ⟨hne, hRM, fun hRω ↦ Finset.mem_of_mem_erase (hU' hRω)⟩,
            fun hσω ↦ let hm := hU' (Finset.subset_union_left.trans hσω)
              (Finset.mem_erase.mp hm).1 (Finset.eq_of_subset_of_card_le (hsub hσω)
                (hσ'max _ (Finset.mem_of_mem_erase hm))).symm⟩⟩
      exact CollapsesTo.head (ElementaryCollapsesTo.of_isFreePair hfree hdel.symm)
        (ih U'.card (hcard ▸ Finset.card_erase_lt_of_mem hσ'U) U'
          (fun A hA ↦ hUsub A (Finset.mem_of_mem_erase hA)) hdown' rfl)

private theorem collapsesTo_sup_simplex_of_disjoint [DecidableEq ι]
    (L : PreAbstractSimplicialComplex ι) {R M : Finset ι} (hRne : R.Nonempty) (hMne : M.Nonempty)
    (hdisj : Disjoint R M) (hno : ∀ ⦃ω : Finset ι⦄, ω ∈ L → ¬ R ⊆ ω)
    (hproper : ∀ ⦃ω : Finset ι⦄, ω.Nonempty → ω ⊆ R ∪ M → ¬ R ⊆ ω → ω ∈ L) :
    CollapsesTo (L ⊔ simplex (R ∪ M)) L := by
  obtain ⟨a, haM⟩ := hMne
  have hdown : ∀ ⦃A B : Finset ι⦄,
      A ∈ (M.erase a).powerset → B ⊆ A → B ∈ (M.erase a).powerset := fun _ _ hA hBA ↦
    Finset.mem_powerset.mpr (hBA.trans (Finset.mem_powerset.mp hA))
  have heq : intervalStage L R M a (M.erase a).powerset hdown = L ⊔ simplex (R ∪ M) := by
    refine SetLike.ext fun _ ↦ ⟨fun hω ↦ Or.elim hω Or.inl fun ⟨hne, hRM, _⟩ ↦
      Or.inr (mem_simplex.mpr ⟨hne, hRM⟩), fun hω ↦ Or.elim hω Or.inl fun hS ↦ ?_⟩
    obtain ⟨hne, hRM⟩ := mem_simplex.mp hS
    refine Or.inr ⟨hne, hRM, fun _ ↦ Finset.mem_powerset.mpr fun _ hx ↦ ?_⟩
    rcases Finset.mem_erase.mp hx with ⟨hxa, hxωR⟩
    exact Finset.mem_erase.mpr ⟨hxa, (Finset.mem_union.mp (hRM
      (Finset.mem_sdiff.mp hxωR).1)).resolve_left (Finset.mem_sdiff.mp hxωR).2⟩
  rw [← heq]; exact collapsesTo_intervalStage L hRne hdisj haM hno hproper (M.erase a).powerset
    (fun _ hA ↦ Finset.mem_powerset.mp hA) hdown

private def combBallStage [DecidableEq ι] (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (T : Finset (Finset ι))
    (hdown : ∀ ⦃τ τ' : Finset ι⦄, τ ∈ T → τ' ⊆ τ → τ'.Nonempty → τ' ∈ T) :
    PreAbstractSimplicialComplex ι where
  faces := (simplex σ).faces ∪ { ω ∈ (K.combBall σ).faces | (ω \ σ).Nonempty ∧ ω \ σ ∈ T }
  isRelLowerSet_faces := fun _ hω ↦ Or.elim hω
    (fun hσ ↦ ⟨((simplex σ).isRelLowerSet_faces hσ).1, fun _ hρ hne ↦
      Or.inl (((simplex σ).isRelLowerSet_faces hσ).2 hρ hne)⟩)
    fun ⟨hωB, _, hωT⟩ ↦ ⟨(K.isRelLowerSet_faces hωB.1).1, fun ρ hρ hne ↦ by
      by_cases hρs : (ρ \ σ).Nonempty
      · exact Or.inr ⟨((K.combBall σ).isRelLowerSet_faces hωB).2 hρ hne, hρs,
          hdown hωT (Finset.sdiff_subset_sdiff hρ subset_rfl) hρs⟩
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hρs
        exact Or.inl (mem_simplex.mpr ⟨hne, hρs⟩)⟩

private lemma collapsesTo_combBallStage [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (hK : K.IsFlagNoSquare) (hσ : σ ∈ K) (T : Finset (Finset ι))
    (hTsub : ∀ τ ∈ T, τ ∈ K.combSphere σ)
    (hdown : ∀ ⦃τ τ' : Finset ι⦄, τ ∈ T → τ' ⊆ τ → τ'.Nonempty → τ' ∈ T) :
    CollapsesTo (combBallStage K σ T hdown) (simplex σ) := by
  classical
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · suffices combBallStage K σ ∅ hdown = simplex σ by rw [this]
      exact SetLike.ext fun _ ↦ ⟨fun hω ↦ Or.elim hω id fun ⟨_, _, h⟩ ↦
        (Finset.notMem_empty _ h).elim, Or.inl⟩
    · obtain ⟨τ, hτT, hτmax⟩ := Finset.exists_max_image T Finset.card hTne
      have hτsph := hTsub τ hτT; have hτne := (K.isRelLowerSet_faces hτsph.1).1
      have hdisj : Disjoint τ σ := Finset.disjoint_left.mpr fun v hv ↦
        ((mem_combSphere_iff.mp hτsph).2 v hv).1
      let M := σ.filter (fun w ↦ insert w τ ∈ K)
      have hMne : M.Nonempty := let ⟨w, hwσ, hwτ⟩ := describe_combSphere hK hσ hτsph
        ⟨w, Finset.mem_filter.mpr ⟨hwσ, hwτ⟩⟩
      have hMsub : M ⊆ σ := Finset.filter_subset _ _
      have hτMK : τ ∪ M ∈ K := isFlag_mem_of_clique hK.isFlag
        (hτne.mono Finset.subset_union_left) fun x hx y hy hne ↦ by
        have hadj : ∀ u ∈ τ, ∀ w ∈ M, u ≠ w → K.oneSkeleton.Adj u w :=
          fun u hu w hw hne' ↦ oneSkeleton_adj_of_mem (Finset.mem_filter.mp hw).2
            (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self _ _) hne'
        rcases Finset.mem_union.mp hx with hxτ | hxM <;>
          rcases Finset.mem_union.mp hy with hyτ | hyM
        exacts [oneSkeleton_adj_of_mem hτsph.1 hxτ hyτ hne, hadj x hxτ y hyM hne,
          (hadj y hyτ x hxM hne.symm).symm, oneSkeleton_adj_of_mem hσ (hMsub hxM) (hMsub hyM) hne]
      let T' := T.erase τ
      have hdown' : ∀ ⦃A B : Finset ι⦄, A ∈ T' → B ⊆ A → B.Nonempty → B ∈ T' :=
        fun A _ hA hBA hBne ↦ Finset.mem_erase.mpr ⟨fun hB ↦ (Finset.mem_erase.mp hA).1
          (Finset.eq_of_subset_of_card_le (hB ▸ hBA)
            (hτmax A (Finset.mem_of_mem_erase hA))).symm,
          hdown (Finset.mem_of_mem_erase hA) hBA hBne⟩
      let L := combBallStage K σ T' hdown'
      have hno : ∀ ⦃ω : Finset ι⦄, ω ∈ L → ¬ τ ⊆ ω := fun _ hω hτω ↦ Or.elim hω
        (fun hσ' ↦ let ⟨v, hv⟩ := hτne
          (Finset.disjoint_left.mp hdisj hv) ((mem_simplex.mp hσ').2 (hτω hv)))
        fun ⟨_, _, hT'⟩ ↦ (Finset.mem_erase.mp hT').1 (Finset.eq_of_subset_of_card_le
          (Finset.subset_sdiff.mpr ⟨hτω, hdisj⟩) (hτmax _ (Finset.mem_of_mem_erase hT'))).symm
      have hsub_st : ∀ ⦃ω : Finset ι⦄, ω.Nonempty → ω ⊆ τ ∪ M →
          ω ∈ combBallStage K σ T hdown := fun ω hωne hωτM ↦ by
        by_cases hωs : (ω \ σ).Nonempty
        · obtain ⟨w, hwM⟩ := hMne
          exact Or.inr ⟨⟨(K.isRelLowerSet_faces hτMK).2 hωτM hωne, τ ∪ M, hτMK, hωτM,
            w, Finset.mem_union_right τ hwM, hMsub hwM⟩, hωs, hdown hτT (fun _ hx ↦
              (Finset.mem_union.mp (hωτM (Finset.mem_sdiff.mp hx).1)).resolve_right
                (fun h ↦ (Finset.mem_sdiff.mp hx).2 (hMsub h))) hωs⟩
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hωs
          exact Or.inl (mem_simplex.mpr ⟨hωne, hωs⟩)
      have hproper : ∀ ⦃ω : Finset ι⦄, ω.Nonempty → ω ⊆ τ ∪ M → ¬ τ ⊆ ω → ω ∈ L :=
        fun _ hωne hωτM hn ↦ Or.elim (hsub_st hωne hωτM) Or.inl fun ⟨hB, hs, hT⟩ ↦
          Or.inr ⟨hB, hs, Finset.mem_erase.mpr ⟨fun heq ↦ hn (heq ▸ Finset.sdiff_subset), hT⟩⟩
      have hsup : combBallStage K σ T hdown = L ⊔ simplex (τ ∪ M) := by
        refine SetLike.ext fun ω ↦ ⟨fun hω ↦ Or.elim hω (Or.inl ∘ Or.inl)
          fun ⟨hB, hne, hT⟩ ↦ ?_, fun hω ↦ Or.elim hω (fun hL ↦ Or.elim hL Or.inl
            fun ⟨hB, hne, hT'⟩ ↦ Or.inr ⟨hB, hne, Finset.mem_of_mem_erase hT'⟩) fun hS ↦ by
              obtain ⟨hne, hτM⟩ := mem_simplex.mp hS; exact hsub_st hne hτM⟩
        by_cases heq : ω \ σ = τ
        · refine Or.inr (mem_simplex.mpr ⟨(K.isRelLowerSet_faces hB.1).1, fun v hv ↦ ?_⟩)
          by_cases hvσ : v ∈ σ
          · exact Finset.mem_union_right τ (Finset.mem_filter.mpr ⟨hvσ,
              isFlag_insert_mem hK.isFlag hτsph.1 fun _ hu hvu ↦
                oneSkeleton_adj_of_mem hB.1 hv (Finset.mem_sdiff.mp (heq ▸ hu)).1 hvu⟩)
          · exact Finset.mem_union_left M (heq ▸ Finset.mem_sdiff.mpr ⟨hv, hvσ⟩)
        · exact Or.inl (Or.inr ⟨hB, hne, Finset.mem_erase.mpr ⟨heq, hT⟩⟩)
      exact (hsup ▸ collapsesTo_sup_simplex_of_disjoint L hτne hMne (hdisj.mono_right hMsub)
        hno hproper).trans (ih T'.card (hcard ▸ Finset.card_erase_lt_of_mem hτT) T'
          (fun A hA ↦ hTsub A (Finset.mem_of_mem_erase hA)) hdown' rfl)

/-- **Simplicial collapse of the combinatorial ball**: when `K.IsFlagNoSquare`, `σ ∈ K`, and
`K.combSphere σ` has finitely many faces, `K.combBall σ` collapses to `simplex σ`. -/
theorem collapsesTo_combBall_simplex {K : AbstractSimplicialComplex ι}
    (hK : K.IsFlagNoSquare) {σ : Finset ι} (hσ : σ ∈ K)
    (hfin : (K.combSphere σ).faces.Finite) : CollapsesTo (K.combBall σ) (simplex σ) := by
  classical
  let T₀ := hfin.toFinset
  have hdown : ∀ ⦃τ τ' : Finset ι⦄, τ ∈ T₀ → τ' ⊆ τ → τ'.Nonempty → τ' ∈ T₀ :=
    fun _ _ hτ h1 h2 ↦ hfin.mem_toFinset.mpr
      ((K.combSphere σ).isRelLowerSet_faces.mem_of_le (hfin.mem_toFinset.mp hτ) h1 h2)
  have heq : combBallStage K σ T₀ hdown = K.combBall σ := SetLike.ext fun ω ↦
    ⟨fun hω ↦ Or.elim hω (fun h ↦ simplex_le_combBall hσ h) (fun h ↦ h.1), fun hω ↦ by
      by_cases hne : (ω \ σ).Nonempty
      · exact Or.inr ⟨hω, hne, hfin.mem_toFinset.mpr (sdiff_mem_combSphere_of_mem_combBall hω hne)⟩
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        exact Or.inl (mem_simplex.mpr ⟨(K.isRelLowerSet_faces hω.1).1, hne⟩)⟩
  rw [← heq]; exact collapsesTo_combBallStage hK hσ T₀ (fun _ hτ ↦ hfin.mem_toFinset.mp hτ) hdown

/-- When `K.IsFlagNoSquare`, `σ ∈ K`, and `K.combSphere σ` is finite, `K.combBall σ` is
collapsible. -/
theorem collapsible_combBall {K : AbstractSimplicialComplex ι} (hK : K.IsFlagNoSquare)
    {σ : Finset ι} (hσ : σ ∈ K) (hfin : (K.combSphere σ).faces.Finite) :
    Collapsible (K.combBall σ) :=
  Collapsible.of_collapsesTo (collapsesTo_combBall_simplex hK hσ hfin)
    (collapsible_simplex (K.isRelLowerSet_faces hσ).1)

/-- Strong deformation retraction of `|(K.combBall σ)|` onto `|(simplex σ)|`. -/
theorem exists_strong_deformation_retraction_combBall {K : AbstractSimplicialComplex ι}
    (hK : K.IsFlagNoSquare) {σ : Finset ι} (hσ : σ ∈ K)
    (hfin : (K.combSphere σ).faces.Finite) :
    let i : C((simplex σ).Realization, (K.combBall σ).Realization) :=
      PreAbstractSimplicialComplex.inclusion (simplex_le_combBall hσ)
    ∃ r : C((K.combBall σ).Realization, (simplex σ).Realization),
      Function.LeftInverse r i ∧
        (ContinuousMap.id (K.combBall σ).Realization).HomotopicRel (i.comp r) (Set.range i) :=
  (collapsesTo_combBall_simplex hK hσ hfin).exists_strong_deformation_retraction (le_top _)

/-- **Contractibility of the combinatorial `1`-ball**: when `K.IsFlagNoSquare`, `σ ∈ K`, and
`K.combSphere σ` is finite, `|(K.combBall σ)|` is contractible. -/
theorem contractibleSpace_combBall_realization {K : AbstractSimplicialComplex ι}
    (hK : K.IsFlagNoSquare) {σ : Finset ι} (hσ : σ ∈ K)
    (hfin : (K.combSphere σ).faces.Finite) : ContractibleSpace (K.combBall σ).Realization :=
  (collapsible_combBall hK hσ hfin).contractibleSpace (le_top _)

/-- Corollary for finite vertex types `[Finite ι]`: `|(K.combBall σ)|` is contractible. -/
theorem contractibleSpace_combBall_realization_of_finite [Finite ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlagNoSquare) {σ : Finset ι} (hσ : σ ∈ K) :
    ContractibleSpace (K.combBall σ).Realization := by
  let : Fintype ι := Fintype.ofFinite ι
  exact contractibleSpace_combBall_realization hK hσ (Set.toFinite _)

end CollapseCombBall
end AbstractSimplicialComplex
