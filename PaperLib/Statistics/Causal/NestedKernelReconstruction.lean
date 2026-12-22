module

public import PaperLib.Statistics.Causal.NestedMarkov

/-!
# Reconstruction of Discrete Nested Markov Models from Intrinsic Kernels

This module establishes cylinder-marginal tower, sum-update, and product-factorization
identities (`PaperLib.ProbabilityTheory.cylinderMarginal_eq_cylinderMarginal_sum_update`,
`PaperLib.ProbabilityTheory.dependsOn_finset_prod`,
`PaperLib.ProbabilityTheory.sum_update_mul_of_dependsOn_compl`), induced district decomposition
under single-vertex removal
(`PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_sdiff_singleton_of_mem`), and the general
intrinsic-kernel reconstruction theorem for discrete acyclic directed mixed graphs
(`PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isNestedMarkov_of_intrinsicKernels`) on arbitrary
universe-polymorphic finite vertex and state types under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.dependsOn_finset_prod`,
  `PaperLib.ProbabilityTheory.sum_update_mul_of_dependsOn_compl`,
  `PaperLib.ProbabilityTheory.sum_update_finset_prod`,
  `PaperLib.ProbabilityTheory.cylinderMarginal_mul_left_of_dependsOn`,
  `PaperLib.ProbabilityTheory.cylinderMarginal_split_notMem`,
  `PaperLib.ProbabilityTheory.cylinderMarginal_update_eq_of_dependsOn_compl`,
  `PaperLib.ProbabilityTheory.cylinderMarginal_mul_of_dependsOn_insert`,
  `PaperLib.ProbabilityTheory.cylinderMarginal_eq_cylinderMarginal_sum_update`:
  coordinate-locality, sum-update, and product-factorization identities for cylinder marginals.
- `PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_sdiff_singleton_of_mem`,
  `PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isNestedMarkov_of_intrinsicKernels`:
  induced-district splitting under single-vertex removal and intrinsic-kernel reconstruction.

## References

* T. S. Richardson, R. J. Evans, J. M. Robins, and I. Shpitser, "Nested Markov Properties for
  Acyclic Directed Mixed Graphs", *The Annals of Statistics*, vol. 51, no. 1, pp. 334–361, 2023,
  doi:10.1214/22-AOS2253.
* I. Shpitser, R. J. Evans, and T. S. Richardson, "Acyclic Linear SEMs Obey the Nested Markov
  Property", *Proceedings of the 34th Conference on Uncertainty in Artificial Intelligence*
  (UAI 2018), AUAI Press, pp. 735–745, 2018.
* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set
open _root_.ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

section CylinderMarginalIdentities
variable {V : Type*} {α : V → Type*}

/-- A finite product of functions each depending only on `A` depends only on `A`. -/
theorem dependsOn_finset_prod {ι : Type*} (s : Finset ι) (f : ι → (∀ v, α v) → ℝ)
    (A : Set V) (hf : ∀ i ∈ s, DependsOn (f i) A) :
    DependsOn (fun x ↦ ∏ i ∈ s, f i x) A := fun _ _ hxy ↦
  Finset.prod_congr rfl fun i hi ↦ hf i hi hxy

/-- Factoring a `DependsOn _ {r}ᶜ` multiplier out of a single-coordinate sum over updates. -/
theorem sum_update_mul_of_dependsOn_compl [DecidableEq V] {f g : (∀ v, α v) → ℝ} {r : V}
    (hg : DependsOn g ({r}ᶜ)) (x : ∀ v, α v) [Fintype (α r)] :
    ∑ b : α r, (f (Function.update x r b) * g (Function.update x r b)) =
      (∑ b : α r, f (Function.update x r b)) * g x := by
  have hgx (b : α r) : g (Function.update x r b) = g x :=
    hg fun v hv ↦ Function.update_of_ne (Set.mem_compl_singleton_iff.mp hv) _ _
  simp_rw [hgx, ← Finset.sum_mul]

/-- Factoring out all factors of a finite product except one `i₀ ∈ s` that depends on `r`. -/
theorem sum_update_finset_prod [DecidableEq V] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → (∀ v, α v) → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ s) {r : V}
    (hf : ∀ i ∈ s.erase i₀, DependsOn (f i) ({r}ᶜ)) (x : ∀ v, α v) [Fintype (α r)] :
    (∑ b : α r, ∏ i ∈ s, f i (Function.update x r b)) =
      (∑ b : α r, f i₀ (Function.update x r b)) * ∏ i ∈ s.erase i₀, f i x := by
  have hsplit (y : ∀ v, α v) : (∏ i ∈ s, f i y) = f i₀ y * ∏ i ∈ s.erase i₀, f i y :=
    (Finset.mul_prod_erase s (fun i ↦ f i y) hi₀).symm
  simp_rw [hsplit]
  exact sum_update_mul_of_dependsOn_compl (dependsOn_finset_prod _ _ _ hf) x

section FiniteCylinderMarginal
variable [Fintype V] [∀ v, Fintype (α v)]

/-- Pulling a multiplier depending only on `A` out of `cylinderMarginal`. -/
theorem cylinderMarginal_mul_left_of_dependsOn {f g : (∀ v, α v) → ℝ} {A : Set V}
    (hg : DependsOn g A) (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ g y * f y) A x = g x * cylinderMarginal f A x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ A, y v = x v
  · rw [ite_eq_left hy, ite_eq_left hy, hg hy]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

/-- Splitting a cylinder marginal at `r ∉ A` by summing over `Function.update x r b`. -/
theorem cylinderMarginal_split_notMem [DecidableEq V] (f : (∀ v, α v) → ℝ) {A : Set V}
    {r : V} (hr : r ∉ A) (x : ∀ v, α v) :
    cylinderMarginal f A x =
      ∑ b : α r, cylinderMarginal f (insert r A) (Function.update x r b) := by
  classical
  rw [cylinderMarginal_eq_sum]; simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff (b : α r) :
      (∀ v ∈ insert r A, y v = Function.update x r b v) ↔ y r = b ∧ ∀ v ∈ A, y v = x v := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp, Function.update_self]
    exact and_congr_right' (forall₂_congr fun v hv ↦ by
      rw [Function.update_of_ne fun h ↦ hr (by rwa [← h])])
  simp_rw [hiff]; rw [Finset.sum_eq_single (y r)]
  exacts [by simp, fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.1.symm,
    fun hmem ↦ False.elim (hmem (Finset.mem_univ _))]

/-- A cylinder marginal on `insert r A` of a function independent of `r` is invariant under
updating coordinate `r` of the evaluation point. -/
theorem cylinderMarginal_update_eq_of_dependsOn_compl [DecidableEq V]
    {g : (∀ v, α v) → ℝ} {r : V} (hg : DependsOn g ({r}ᶜ)) {A : Set V} (hr : r ∉ A)
    (x : ∀ v, α v) (b : α r) :
    cylinderMarginal g (insert r A) (Function.update x r b) =
      cylinderMarginal g (insert r A) x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  let τ : α r ≃ α r := Equiv.swap b (x r)
  let e : (∀ v, α v) ≃ (∀ v, α v) :=
    { toFun := fun y ↦ Function.update y r (τ (y r))
      invFun := fun y ↦ Function.update y r (τ.symm (y r))
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hge : g (e y) = g y :=
    hg fun v hv ↦ Function.update_of_ne (Set.mem_compl_singleton_iff.mp hv) _ _
  have hcond : (∀ v ∈ insert r A, e y v = Function.update x r b v) ↔
      (∀ v ∈ insert r A, y v = x v) := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp]
    have her : e y r = τ (y r) := by simp [e]
    have hτ : τ (y r) = b ↔ y r = x r := by rw [← Equiv.eq_symm_apply]; simp [τ]
    rw [her, Function.update_self]
    exact and_congr hτ (forall₂_congr fun v hv ↦ by
      have hvr : v ≠ r := fun h ↦ hr (by rwa [← h]); simp [e, hvr])
  by_cases hc : ∀ v ∈ insert r A, y v = x v
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hge]
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]

/-- Factoring `cylinderMarginal (fun y ↦ φ y * g y) A` when `φ` depends on `insert r A` and `g`
does not depend on `r ∉ A`. -/
theorem cylinderMarginal_mul_of_dependsOn_insert [DecidableEq V]
    {φ g : (∀ v, α v) → ℝ} {A : Set V} {r : V} (hr : r ∉ A) (hφ : DependsOn φ (insert r A))
    (hg : DependsOn g ({r}ᶜ)) (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ φ y * g y) A x =
      (∑ b : α r, φ (Function.update x r b)) * cylinderMarginal g (insert r A) x := by
  classical
  rw [cylinderMarginal_split_notMem _ hr x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cylinderMarginal_mul_left_of_dependsOn hφ,
    cylinderMarginal_update_eq_of_dependsOn_compl hg hr x b]

/-- Rewriting `cylinderMarginal f A` as `cylinderMarginal` on `insert r A` of the single-coordinate
update sum over `r ∉ A`. -/
theorem cylinderMarginal_eq_cylinderMarginal_sum_update [DecidableEq V]
    (f : (∀ v, α v) → ℝ) {A : Set V} {r : V} (hr : r ∉ A) (x : ∀ v, α v) :
    cylinderMarginal f A x =
      cylinderMarginal (fun z ↦ ∑ b : α r, f (Function.update z r b)) (insert r A) x := by
  classical
  rw [cylinderMarginal_split_notMem f hr x, cylinderMarginal_eq_sum]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cylinderMarginal_eq_sum]
  let τ : α r ≃ α r := Equiv.swap b (x r)
  let e : (∀ v, α v) ≃ (∀ v, α v) :=
    { toFun := fun z ↦ Function.update z r (τ (z r))
      invFun := fun z ↦ Function.update z r (τ.symm (z r))
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcond : (∀ v ∈ insert r A, z v = x v) ↔
      (∀ v ∈ insert r A, e z v = Function.update x r b v) := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp]
    have her : e z r = τ (z r) := by simp [e]
    have hτ : τ (z r) = b ↔ z r = x r := by rw [← Equiv.eq_symm_apply]; simp [τ]
    rw [her, Function.update_self]
    exact and_congr hτ.symm (forall₂_congr fun v hv ↦ by
      have hvr : v ≠ r := fun h ↦ hr (by rwa [← h]); simp [e, hvr])
  by_cases hc : ∀ v ∈ insert r A, z v = x v
  · have hzr : z r = x r := hc r (Set.mem_insert _ _)
    have hez : e z = Function.update z r b := by
      simp [e, τ, hzr]
    rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), hez]
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]

end FiniteCylinderMarginal

end CylinderMarginalIdentities

end PaperLib.ProbabilityTheory

section
open _root_.ProbabilityTheory.MixedGraph
open PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory.MixedGraph

section InducedDistrictSplitting
variable {V : Type*}

private lemma induce_dir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).dir.Adj x y ↔ G.dir.Adj x.val y.val := by rw [dir_induce, Digraph.induce_adj]

private lemma induce_bidir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).bidir.Adj x y ↔ G.bidir.Adj x.val y.val := by rw [bidir_induce]; rfl

private lemma district_fixSet_compl_subset {G : MixedGraph V} {R : Set V} {v : V} (hv : v ∈ R) :
    (G.fixSet Rᶜ).district v ⊆ R := by
  intro u hu; rcases (mem_district_iff.mp hu).symm with ⟨p⟩
  cases p with
  | nil => exact hv
  | @cons _ w _ hadj _ => exact notMem_compl_iff.mp ((G.bidir_fixSet_adj Rᶜ u w).mp hadj).1

private lemma bidir_reachable_fixSet_compl_to_induce {G : MixedGraph V} {S : Set V} {a b : V}
    (ha : a ∈ S) (h : (G.fixSet Sᶜ).bidir.Reachable a b) :
    ∃ hb : b ∈ S, (G.induce S).bidir.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact ⟨ha, .refl _⟩
  | @cons a c _ hadj _ ih =>
    have hc := (G.bidir_fixSet_adj Sᶜ a c).mp hadj
    obtain ⟨hb, hrest⟩ := ih (notMem_compl_iff.mp hc.2.1)
    exact ⟨hb, (induce_bidir_adj.mpr hc.2.2).reachable.trans hrest⟩

private lemma district_fixSet_sdiff_singleton_of_notMem {H : MixedGraph V} {R : Set V} {r v : V}
    (hv : v ∈ R \ {r}) (hvD : v ∉ (H.fixSet Rᶜ).district r) :
    (H.fixSet (R \ {r})ᶜ).district v = (H.fixSet Rᶜ).district v := by
  ext w
  refine ⟨fun hw ↦ mem_district_iff.mpr (SimpleGraph.Reachable.mono (fun a b hadj ↦ ?_)
    (mem_district_iff.mp hw)), fun hw ↦ ?_⟩
  · rw [bidir_fixSet_adj] at hadj ⊢
    exact ⟨fun ha ↦ hadj.1 (Set.compl_subset_compl.mpr Set.sdiff_subset ha),
      fun hb ↦ hadj.2.1 (Set.compl_subset_compl.mpr Set.sdiff_subset hb), hadj.2.2⟩
  · have hmem : ∀ z ∈ (H.fixSet Rᶜ).district v, z ∈ R \ {r} := fun z hz ↦
      ⟨district_fixSet_compl_subset hv.1 hz, fun hzr ↦
        hvD (mem_district_comm.mp (hzr ▸ hz))⟩
    obtain ⟨p⟩ := mem_district_iff.mp hw
    suffices ∀ {a b : V}, (H.fixSet Rᶜ).bidir.Walk a b → a ∈ (H.fixSet Rᶜ).district v →
        (H.fixSet (R \ {r})ᶜ).bidir.Reachable a b from
      mem_district_iff.mpr (this p ((H.fixSet Rᶜ).self_mem_district v))
    intro a b q haD
    induction q with
    | nil => exact .refl _
    | @cons a c _ hadj _ ih =>
      have hcD : c ∈ (H.fixSet Rᶜ).district v :=
        mem_district_iff.mpr ((mem_district_iff.mp haD).trans hadj.reachable)
      have hadj' : (H.fixSet (R \ {r})ᶜ).bidir.Adj a c :=
        (H.bidir_fixSet_adj (R \ {r})ᶜ a c).mpr
          ⟨notMem_compl_iff.mpr (hmem a haD), notMem_compl_iff.mpr (hmem c hcD),
            ((H.bidir_fixSet_adj Rᶜ a c).mp hadj).2.2⟩
      exact hadj'.reachable.trans (ih hcD)

private lemma district_fixSet_sdiff_singleton_of_mem {H : MixedGraph V} {R : Set V} {r v : V}
    (hr : r ∈ R) (hv : v ∈ (H.fixSet Rᶜ).district r \ {r}) :
    (H.fixSet (R \ {r})ᶜ).district v =
      (H.fixSet ((H.fixSet Rᶜ).district r \ {r})ᶜ).district v := by
  let D₀ := (H.fixSet Rᶜ).district r
  have hD₀R : D₀ ⊆ R := district_fixSet_compl_subset hr
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ mem_district_iff.mpr (SimpleGraph.Reachable.mono
    (fun a b hadj ↦ ?_) (mem_district_iff.mp hw))⟩
  · obtain ⟨p⟩ := mem_district_iff.mp hw
    suffices ∀ {a b : V}, (H.fixSet (R \ {r})ᶜ).bidir.Walk a b → a ∈ D₀ \ {r} →
        (H.fixSet (D₀ \ {r})ᶜ).bidir.Reachable a b from
      mem_district_iff.mpr (this p hv)
    intro a b q haD
    induction q with
    | nil => exact .refl _
    | @cons a c _ hadj _ ih =>
      have hadj' := (H.bidir_fixSet_adj (R \ {r})ᶜ a c).mp hadj
      have haR : a ∈ R := (notMem_compl_iff.mp hadj'.1).1
      have hcR : c ∈ R \ {r} := notMem_compl_iff.mp hadj'.2.1
      have hadjR : (H.fixSet Rᶜ).bidir.Adj a c :=
        (H.bidir_fixSet_adj Rᶜ a c).mpr ⟨notMem_compl_iff.mpr haR,
          notMem_compl_iff.mpr hcR.1, hadj'.2.2⟩
      have hcD : c ∈ D₀ \ {r} :=
        ⟨mem_district_iff.mpr ((mem_district_iff.mp haD.1).trans hadjR.reachable), hcR.2⟩
      have hadjD : (H.fixSet (D₀ \ {r})ᶜ).bidir.Adj a c :=
        (H.bidir_fixSet_adj (D₀ \ {r})ᶜ a c).mpr
          ⟨notMem_compl_iff.mpr haD, notMem_compl_iff.mpr hcD, hadj'.2.2⟩
      exact hadjD.reachable.trans (ih hcD)
  · rw [bidir_fixSet_adj] at hadj ⊢
    have hsub : (R \ {r})ᶜ ⊆ (D₀ \ {r})ᶜ :=
      Set.compl_subset_compl.mpr (Set.sdiff_subset_sdiff_left hD₀R)
    exact ⟨fun ha ↦ hadj.1 (hsub ha), fun hb ↦ hadj.2.1 (hsub hb), hadj.2.2⟩

/-- Removing `r ∈ R` splits the induced districts of `R` into the induced districts of
`(H.fixSet Rᶜ).district r \ {r}` together with all remaining induced districts of `R`. -/
theorem inducedDistricts_sdiff_singleton_of_mem [Fintype V] [DecidableEq (Set V)]
    (H : MixedGraph V) {R : Set V} {r : V} (hr : r ∈ R) :
    H.inducedDistricts (R \ {r}) =
      H.inducedDistricts ((H.fixSet Rᶜ).district r \ {r}) ∪
        (H.inducedDistricts R).erase ((H.fixSet Rᶜ).district r) ∧
      Disjoint (H.inducedDistricts ((H.fixSet Rᶜ).district r \ {r}))
        ((H.inducedDistricts R).erase ((H.fixSet Rᶜ).district r)) := by
  let D₀ := (H.fixSet Rᶜ).district r
  have hD₀R : D₀ ⊆ R := district_fixSet_compl_subset hr
  refine ⟨?_, Finset.disjoint_left.mpr fun E hE₁ hE₂ ↦ ?_⟩
  · ext E
    simp only [Finset.mem_union, Finset.mem_erase, mem_inducedDistricts_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hvD : v ∈ D₀
      · exact .inl ⟨v, ⟨hvD, hv.2⟩, (district_fixSet_sdiff_singleton_of_mem hr ⟨hvD, hv.2⟩).symm⟩
      · refine .inr ⟨fun hEq ↦ hvD ?_, ⟨v, hv.1, ?_⟩⟩
        · dsimp only [D₀]; rw [← hEq]; exact (H.fixSet (R \ {r})ᶜ).self_mem_district v
        · exact (district_fixSet_sdiff_singleton_of_notMem hv hvD).symm
    · rintro (⟨v, hv, rfl⟩ | ⟨hne, v, hv, rfl⟩)
      · exact ⟨v, ⟨hD₀R hv.1, hv.2⟩, district_fixSet_sdiff_singleton_of_mem hr hv⟩
      · have hvD : v ∉ D₀ := fun hvD ↦ hne ((H.fixSet Rᶜ).district_eq_of_mem hvD)
        have hvr : v ≠ r := fun h ↦ hvD (h ▸ (H.fixSet Rᶜ).self_mem_district r)
        exact ⟨v, ⟨hv, hvr⟩, district_fixSet_sdiff_singleton_of_notMem ⟨hv, hvr⟩ hvD⟩
  · have hED₀ : E ⊆ D₀ := (subset_of_mem_inducedDistricts hE₁).2.trans Set.sdiff_subset
    have hEne : E.Nonempty := (subset_of_mem_inducedDistricts hE₁).1
    have hdisj : Disjoint E D₀ := H.disjoint_of_mem_inducedDistricts (Finset.mem_of_mem_erase hE₂)
      (mem_inducedDistricts_iff.mpr ⟨r, hr, rfl⟩) (Finset.ne_of_mem_erase hE₂)
    obtain ⟨z, hz⟩ := hEne
    exact Set.disjoint_left.mp hdisj hz (hED₀ hz)

end InducedDistrictSplitting

section KernelReconstruction
variable {V : Type*} {α : V → Type*}

private noncomputable def setFinset [Fintype V] (R : Set V) : Finset V :=
  @Finset.filter V (· ∈ R) (Classical.decPred _) Finset.univ

@[simp] private lemma mem_setFinset [Fintype V] {R : Set V} {u : V} :
    u ∈ setFinset R ↔ u ∈ R := by simp [setFinset]

private lemma sum_update_prod_inducedDistricts_of_sink
    [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    {H : MixedGraph V} (hH : H.IsADMG) (qIntr : Set V → (∀ v, α v) → ℝ)
    (hdep : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → DependsOn (qIntr D) (D ∪ H.parentSet D))
    (hsink : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → ∀ ⦃r : V⦄, r ∈ D →
      (∀ d' ∈ D, ¬ H.dir.Adj r d') → ∀ x : ∀ v, α v,
        ∑ b : α r, qIntr D (Function.update x r b) =
          ∏ E ∈ H.inducedDistricts (D \ {r}), qIntr E x)
    {S : Set V} (hS : H.IsReachableSet S) {r : V} (hr : r ∈ S)
    (hsink_r : ∀ w ∈ S, ¬ H.dir.Adj r w) (x : ∀ v, α v) :
    (∑ b : α r, ∏ D ∈ H.inducedDistricts S, qIntr D (Function.update x r b)) =
      ∏ E ∈ H.inducedDistricts (S \ {r}), qIntr E x := by
  classical
  let D₀ := (H.fixSet Sᶜ).district r
  have hD₀mem : D₀ ∈ H.inducedDistricts S := mem_inducedDistricts_iff.mpr ⟨r, hr, rfl⟩
  have hD₀intr : H.IsIntrinsicSet D₀ := hH.isIntrinsicSet_of_mem_inducedDistricts hS hD₀mem
  have hD₀sub : D₀ ⊆ S := (subset_of_mem_inducedDistricts hD₀mem).2
  have hdep_erase : ∀ D ∈ (H.inducedDistricts S).erase D₀, DependsOn (qIntr D) ({r}ᶜ) := by
    intro D hD
    have hDS := Finset.mem_of_mem_erase hD
    have hDintr : H.IsIntrinsicSet D := hH.isIntrinsicSet_of_mem_inducedDistricts hS hDS
    have hdisj : Disjoint D D₀ :=
      H.disjoint_of_mem_inducedDistricts hDS hD₀mem (Finset.ne_of_mem_erase hD)
    have hrnD : r ∉ D := fun h ↦ Set.disjoint_left.mp hdisj h ((H.fixSet Sᶜ).self_mem_district r)
    have hrnp : r ∉ H.parentSet D := fun h ↦ by
      obtain ⟨w, hwD, hrw⟩ := mem_parentSet_iff.mp h
      exact hsink_r w ((subset_of_mem_inducedDistricts hDS).2 hwD) hrw
    exact (hdep hDintr).mono fun v hv hvr ↦ by
      rcases hv with h | h
      · exact hrnD (hvr ▸ h)
      · exact hrnp (hvr ▸ h)
  rw [sum_update_finset_prod (H.inducedDistricts S) qIntr hD₀mem hdep_erase x,
    hsink hD₀intr ((H.fixSet Sᶜ).self_mem_district r) (fun d' hd' ↦ hsink_r d' (hD₀sub hd')) x]
  obtain ⟨hsplit, hdisj⟩ := inducedDistricts_sdiff_singleton_of_mem H hr
  rw [hsplit, Finset.prod_union hdisj]

private lemma reachable_and_cylinderMarginal_eq_of_ancestral
    [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    {H : MixedGraph V} (hH : H.IsADMG) (qIntr : Set V → (∀ v, α v) → ℝ)
    (hdep : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → DependsOn (qIntr D) (D ∪ H.parentSet D))
    (hsink : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → ∀ ⦃r : V⦄, r ∈ D →
      (∀ d' ∈ D, ¬ H.dir.Adj r d') → ∀ x : ∀ v, α v,
        ∑ b : α r, qIntr D (Function.update x r b) =
          ∏ E ∈ H.inducedDistricts (D \ {r}), qIntr E x)
    {S U A : Set V} (hS : H.IsReachableSet S) (hUS : U ⊆ S)
    (hanc : ∀ {u w : V}, u ∈ U → w ∈ S → H.dir.Adj w u → w ∈ U)
    (hA : A ⊆ (S \ U)ᶜ) (x : ∀ v, α v) :
    H.IsReachableSet U ∧
      cylinderMarginal (fun y ↦ ∏ D ∈ H.inducedDistricts S, qIntr D y) A x =
        cylinderMarginal (fun y ↦ ∏ D ∈ H.inducedDistricts U, qIntr D y) (A ∪ (S \ U)) x := by
  classical
  suffices ∀ (n : ℕ) (S A : Set V), (setFinset (S \ U)).card ≤ n →
      H.IsReachableSet S → U ⊆ S →
      (∀ {u w : V}, u ∈ U → w ∈ S → H.dir.Adj w u → w ∈ U) → A ⊆ (S \ U)ᶜ →
      H.IsReachableSet U ∧
        cylinderMarginal (fun y ↦ ∏ D ∈ H.inducedDistricts S, qIntr D y) A x =
          cylinderMarginal (fun y ↦ ∏ D ∈ H.inducedDistricts U, qIntr D y) (A ∪ (S \ U)) x from
    this (setFinset (S \ U)).card S A le_rfl hS hUS hanc hA
  intro n; induction n with
  | zero =>
    intro S A hcard hS hUS _ _
    have hSU : S = U := Set.Subset.antisymm (fun s hs ↦ by_contra fun hsU ↦
      Finset.card_ne_zero_of_mem ((mem_setFinset (R := S \ U)).mpr ⟨hs, hsU⟩)
        (Nat.le_zero.mp hcard)) hUS
    subst hSU; exact ⟨hS, by simp⟩
  | succ m ih =>
    intro S A hcard hS hUS hanc hA
    by_cases hne : (S \ U).Nonempty
    · have _ : Nonempty ↥(S \ U) := Set.nonempty_coe_sort.mpr hne
      obtain ⟨b, hb⟩ := (hH.isAcyclic_dir.induce (S \ U)).exists_isSink
      have hb_sink : ∀ w ∈ S, ¬ H.dir.Adj b.val w := fun w hw hbw ↦ by
        by_cases hwU : w ∈ U
        · exact b.property.2 (hanc hwU b.property.1 hbw)
        · exact hb.not_adj ⟨w, hw, hwU⟩ (Digraph.induce_adj.mpr hbw)
      have hfix : H.IsFixableIn S b.val := isFixableIn_of_forall_not_adj b.property.1 hb_sink
      have hbnA : b.val ∉ A := fun h ↦ hA h b.property
      rw [cylinderMarginal_eq_cylinderMarginal_sum_update _ hbnA x]
      simp_rw [sum_update_prod_inducedDistricts_of_sink hH qIntr hdep hsink hS b.property.1 hb_sink]
      have hsub' : setFinset ((S \ {b.val}) \ U) = (setFinset (S \ U)).erase b.val := by
        ext v; simp [and_comm, and_left_comm]
      have hmem : b.val ∈ setFinset (S \ U) := mem_setFinset.mpr b.property
      have hcard' : (setFinset ((S \ {b.val}) \ U)).card ≤ m := by
        rw [hsub']; have := Finset.card_erase_lt_of_mem hmem; omega
      have hA' : insert b.val A ⊆ ((S \ {b.val}) \ U)ᶜ := fun v hv hvs ↦ by
        rcases hv with rfl | hvA
        · exact hvs.1.2 rfl
        · exact hA hvA ⟨hvs.1.1, hvs.2⟩
      have hunion : insert b.val A ∪ ((S \ {b.val}) \ U) = A ∪ (S \ U) := by
        ext v; by_cases hv : v = b.val
        · subst hv; simp [b.property]
        · simp [hv]
      rw [← hunion]
      exact ih (S \ {b.val}) (insert b.val A) hcard' (hS.sdiff_singleton hfix)
        (Set.subset_sdiff_singleton hUS b.property.2) (fun hwU hwS hwu ↦ hanc hwU hwS.1 hwu) hA'
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      have hSU : S = U := Set.Subset.antisymm hne hUS
      subst hSU; exact ⟨hS, by simp⟩

/-- General intrinsic-kernel reconstruction theorem for discrete ADMGs (standard Lean axioms):
given positive intrinsic kernels `qIntr D` depending only on `D ∪ H.parentSet D` and satisfying
single-sink marginalization to `∏ E ∈ H.inducedDistricts (D \ {r}), qIntr E` for every
intrinsic set `D` and sink `r ∈ D` of `H.induce D`, the product distribution
`p = ∏ D ∈ H.inducedDistricts Set.univ, qIntr D` belongs to `H.IsNestedMarkov`. -/
theorem IsADMG.isNestedMarkov_of_intrinsicKernels
    [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Nonempty (∀ v, α v)]
    {H : MixedGraph V} (hH : H.IsADMG) (qIntr : Set V → (∀ v, α v) → ℝ)
    (hpos : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → ∀ x, 0 < qIntr D x)
    (hdep : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → DependsOn (qIntr D) (D ∪ H.parentSet D))
    (hsink : ∀ ⦃D : Set V⦄, H.IsIntrinsicSet D → ∀ ⦃r : V⦄, r ∈ D →
      (∀ d' ∈ D, ¬ H.dir.Adj r d') → ∀ x : ∀ v, α v,
        ∑ b : α r, qIntr D (Function.update x r b) =
          ∏ E ∈ H.inducedDistricts (D \ {r}), qIntr E x)
    {p : (∀ v, α v) → ℝ}
    (huniv : ∀ x, p x = ∏ D ∈ H.inducedDistricts Set.univ, qIntr D x) :
    H.IsNestedMarkov p := by
  classical
  let q₀ : Set V → (∀ v, α v) → ℝ := fun R x ↦ ∏ D ∈ H.inducedDistricts R, qIntr D x
  refine isNestedMarkov_iff.mpr ⟨‹_›, q₀, funext fun x ↦ (huniv x).symm, ?_, ?_, ?_⟩
  · intro R hR
    refine ⟨isCADMGKernel_iff.mpr ⟨fun x ↦ Finset.prod_nonneg fun D hD ↦
      (hpos (hH.isIntrinsicSet_of_mem_inducedDistricts hR hD) x).le, fun x ↦ ?_⟩, ?_⟩
    · have hcm := (reachable_and_cylinderMarginal_eq_of_ancestral hH qIntr hdep hsink
        hR (Set.empty_subset R) (fun h ↦ False.elim h) (A := Rᶜ)
        (fun v hv hmem ↦ hv hmem.1) x).2
      have hcompl : Rᶜ ∪ (R \ ∅) = Set.univ := by ext v; by_cases hv : v ∈ R <;> simp
      have hq_empty : (fun y ↦ ∏ D ∈ H.inducedDistricts ∅, qIntr D y) = fun _ ↦ 1 := by
        ext y; simp
      rw [hcm, hcompl, hq_empty, cylinderMarginal_univ]
    · refine dependsOn_finset_prod (H.inducedDistricts R) qIntr (R ∪ H.parentSet R) fun D hD ↦ ?_
      have hDsub := (subset_of_mem_inducedDistricts hD).2
      exact (hdep (hH.isIntrinsicSet_of_mem_inducedDistricts hR hD)).mono
        (Set.union_subset_union hDsub (H.parentSet_mono hDsub))
  · intro S hS r hr_fix x
    let D₀ := (H.fixSet Sᶜ).district r
    let M := (H.fixSet Sᶜ).markovBlanket r
    let U : Set V := {u : V | ∃ hu : u ∈ S, ∃ d ∈ D₀, ∃ hd : d ∈ S,
      ReflTransGen (H.induce S).dir.Adj ⟨u, hu⟩ ⟨d, hd⟩}
    have hD₀sub : D₀ ⊆ S := district_fixSet_compl_subset hr_fix.mem
    have hUS : U ⊆ S := fun _ hu ↦ hu.1
    have hanc : ∀ {u w : V}, u ∈ U → w ∈ S → H.dir.Adj w u → w ∈ U := by
      rintro u w ⟨hu, d, hdD, hdS, hud⟩ hwS hwu
      exact ⟨hwS, d, hdD, hdS, hud.head (induce_dir_adj.mpr hwu)⟩
    have hD₀U : D₀ ⊆ U := fun d hd ↦ ⟨hD₀sub hd, d, hd, hD₀sub hd, .refl⟩
    have hrD₀ : r ∈ D₀ := (H.fixSet Sᶜ).self_mem_district r
    have hrU : r ∈ U := hD₀U hrD₀
    have hr_no_child_U : ∀ u ∈ U, ¬ H.dir.Adj r u := by
      rintro u ⟨hu, d, hdD, hdS, hud⟩ hru
      obtain ⟨_, hbi⟩ := bidir_reachable_fixSet_compl_to_induce hr_fix.mem
        (mem_district_iff.mp hdD)
      have hdir : ReflTransGen (H.induce S).dir.Adj ⟨r, hr_fix.mem⟩ ⟨d, hdS⟩ :=
        hud.head (induce_dir_adj.mpr hru)
      have hdr : d = r := (isFixableIn_iff_forall_of_mem hr_fix.mem).mp hr_fix d hdS hbi hdir
      have hlift : ∀ {a b : S},
          ReflTransGen (H.induce S).dir.Adj a b → ReflTransGen H.dir.Adj a.val b.val := fun h ↦ by
        induction h with
        | refl => exact .refl
        | tail _ hs ih => exact ih.tail (induce_dir_adj.mp hs)
      exact hH.isAcyclic_dir.not_transGen_self r (TransGen.head' hru (hdr ▸ hlift hud))
    have hD₀_U : (H.fixSet Uᶜ).district r = D₀ := by
      refine Set.Subset.antisymm (fun d hd ↦ mem_district_iff.mpr (SimpleGraph.Reachable.mono
        (fun a b hadj ↦ ?_) (mem_district_iff.mp hd))) fun d hd ↦ ?_
      · rw [bidir_fixSet_adj] at hadj ⊢
        exact ⟨fun ha ↦ hadj.1 (Set.compl_subset_compl.mpr hUS ha),
          fun hb ↦ hadj.2.1 (Set.compl_subset_compl.mpr hUS hb), hadj.2.2⟩
      · obtain ⟨p⟩ := mem_district_iff.mp hd
        suffices ∀ {a b : V}, (H.fixSet Sᶜ).bidir.Walk a b → a ∈ D₀ →
            (H.fixSet Uᶜ).bidir.Reachable a b from mem_district_iff.mpr (this p hrD₀)
        intro a b q haD₀
        induction q with
        | nil => exact .refl _
        | @cons a c _ hadj _ ih =>
          have hcD₀ : c ∈ D₀ :=
            mem_district_iff.mpr ((mem_district_iff.mp haD₀).trans hadj.reachable)
          have hadjU : (H.fixSet Uᶜ).bidir.Adj a c :=
            (H.bidir_fixSet_adj Uᶜ a c).mpr ⟨notMem_compl_iff.mpr (hD₀U haD₀),
              notMem_compl_iff.mpr (hD₀U hcD₀), ((H.bidir_fixSet_adj Sᶜ a c).mp hadj).2.2⟩
          exact hadjU.reachable.trans (ih hcD₀)
    have hD₀memU : D₀ ∈ H.inducedDistricts U := mem_inducedDistricts_iff.mpr ⟨r, hrU, hD₀_U⟩
    have hM_sub : Sᶜ ∪ M ⊆ (S \ U)ᶜ := fun v hv ⟨hvS, hvU⟩ ↦ by
      rcases hv with hvc | hvM
      · exact hvc hvS
      · rcases ((H.fixSet Sᶜ).mem_markovBlanket_iff.mp hvM).1 with hvD | hvP
        · exact hvU (hD₀U hvD)
        · obtain ⟨d, hdD, hvd⟩ := mem_parentSet_iff.mp hvP
          rw [dir_fixSet, Digraph.deleteInEdges_adj] at hvd
          exact hvU ⟨hvS, d, hdD, hD₀sub hdD, .single (induce_dir_adj.mpr hvd.2)⟩
    have hM_ins_sub : Sᶜ ∪ insert r M ⊆ (S \ U)ᶜ := fun v hv hvs ↦ by
      rcases hv with hvc | (rfl | hvM)
      · exact hvc hvs.1
      · exact hvs.2 hrU
      · exact hM_sub (.inr hvM) hvs
    let B : Set V := (Sᶜ ∪ M) ∪ (S \ U)
    have hrnB : r ∉ B := fun h ↦ by
      rcases h with (hrc | hrM) | hrs
      · exact hrc hr_fix.mem
      · exact (H.fixSet Sᶜ).notMem_markovBlanket_self r hrM
      · exact hrs.2 hrU
    have hB_ins : (Sᶜ ∪ insert r M) ∪ (S \ U) = insert r B := by
      ext v; simp [B, or_assoc]
    obtain ⟨hU, hcm₁⟩ := reachable_and_cylinderMarginal_eq_of_ancestral hH qIntr hdep hsink
      hS hUS hanc hM_ins_sub x
    have hcm₂ := (reachable_and_cylinderMarginal_eq_of_ancestral hH qIntr hdep hsink
      hS hUS hanc hM_sub x).2
    rw [hB_ins] at hcm₁
    let g : (∀ v, α v) → ℝ := fun y ↦ ∏ E ∈ (H.inducedDistricts U).erase D₀, qIntr E y
    have hqU : (fun y ↦ ∏ E ∈ H.inducedDistricts U, qIntr E y) = fun y ↦ qIntr D₀ y * g y := by
      ext y; exact (Finset.mul_prod_erase _ (fun E ↦ qIntr E y) hD₀memU).symm
    have hD₀_intr : H.IsIntrinsicSet D₀ := hH.isIntrinsicSet_of_mem_inducedDistricts hU hD₀memU
    have hD₀_dep : DependsOn (qIntr D₀) (insert r B) := by
      refine (hdep hD₀_intr).mono fun v hv ↦ ?_
      by_cases hvr : v = r
      · exact hvr ▸ Set.mem_insert r B
      · refine Set.mem_insert_of_mem _ (.inl (.inr ((H.fixSet Sᶜ).mem_markovBlanket_iff.mpr
          ⟨?_, hvr⟩)))
        rcases hv with hvD | hvP
        · exact .inl hvD
        · obtain ⟨d, hdD, hvd⟩ := mem_parentSet_iff.mp hvP
          refine .inr (mem_parentSet_iff.mpr ⟨d, hdD, ?_⟩)
          rw [dir_fixSet, Digraph.deleteInEdges_adj]
          exact ⟨notMem_compl_iff.mpr (hD₀sub hdD), hvd⟩
    have hg_dep : DependsOn g ({r}ᶜ) := by
      refine dependsOn_finset_prod _ _ _ fun E hE ↦ ?_
      have hEU := Finset.mem_of_mem_erase hE
      have hEne := Finset.ne_of_mem_erase hE
      have hEintr := hH.isIntrinsicSet_of_mem_inducedDistricts hU hEU
      have hEsub := (subset_of_mem_inducedDistricts hEU).2
      have hdisj := H.disjoint_of_mem_inducedDistricts hEU hD₀memU hEne
      have hrnE : r ∉ E := fun h ↦ Set.disjoint_left.mp hdisj h hrD₀
      have hrnpE : r ∉ H.parentSet E := fun h ↦ by
        obtain ⟨w, hwE, hrw⟩ := mem_parentSet_iff.mp h
        exact hr_no_child_U w (hEsub hwE) hrw
      exact (hdep hEintr).mono fun v hv hvr ↦ by
        rcases hv with h | h
        · exact hrnE (hvr ▸ h)
        · exact hrnpE (hvr ▸ h)
    have hD₀_sum : (∑ b : α r, qIntr D₀ (Function.update x r b)) =
        ∏ E ∈ H.inducedDistricts (D₀ \ {r}), qIntr E x :=
      hsink hD₀_intr hrD₀ (fun d' hd' ↦ hr_no_child_U d' (hD₀U hd')) x
    have hqS_split : q₀ S x = qIntr D₀ x * ∏ D ∈ (H.inducedDistricts S).erase D₀, qIntr D x :=
      (Finset.mul_prod_erase _ (fun D ↦ qIntr D x)
        (mem_inducedDistricts_iff.mpr ⟨r, hr_fix.mem, rfl⟩)).symm
    obtain ⟨hsplit_S, hdisj_S⟩ := inducedDistricts_sdiff_singleton_of_mem H hr_fix.mem
    have hqS_sdiff : q₀ (S \ {r}) x = (∏ E ∈ H.inducedDistricts (D₀ \ {r}), qIntr E x) *
        ∏ D ∈ (H.inducedDistricts S).erase D₀, qIntr D x := by
      dsimp only [q₀]
      rw [hsplit_S, Finset.prod_union hdisj_S]
    change q₀ (S \ {r}) x * cylinderMarginal (q₀ S) (Sᶜ ∪ insert r M) x =
      q₀ S x * cylinderMarginal (q₀ S) (Sᶜ ∪ M) x
    rw [hqS_sdiff, hqS_split, hcm₁, hcm₂, hqU,
      cylinderMarginal_mul_left_of_dependsOn hD₀_dep x,
      cylinderMarginal_mul_of_dependsOn_insert hrnB hD₀_dep hg_dep x, hD₀_sum]
    ring
  · intro R hR x
    refine Finset.prod_congr rfl fun D hD ↦ ?_
    have hDconn : H.IsBidirectedConnected D :=
      (hH.isIntrinsicSet_of_mem_inducedDistricts hR hD).isBidirectedConnected
    dsimp only [q₀]
    rw [H.inducedDistricts_eq_singleton_of_isBidirectedConnected hDconn, Finset.prod_singleton]

end KernelReconstruction

end PaperLib.ProbabilityTheory.MixedGraph

end
