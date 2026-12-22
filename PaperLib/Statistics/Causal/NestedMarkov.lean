module

public import PaperLib.Probability.GraphicalModel.Graphoid
public import PaperLib.Probability.GraphicalModel.JunctionFactorization
public import PaperLib.Statistics.Causal.AridProjection

/-!
# Discrete CADMG Kernels, Nested Markov Models, and Sequential Kernel Fixing

This module develops discrete conditional acyclic directed mixed graph (CADMG) kernels
(`ProbabilityTheory.IsCADMGKernel`, `ProbabilityTheory.IsPositiveCADMGKernel`), induced district
partitions and their intrinsic reachability (`ProbabilityTheory.MixedGraph.inducedDistricts`),
guarded one-step and sequential kernel fixing (`ProbabilityTheory.MixedGraph.fixKernel`,
`ProbabilityTheory.MixedGraph.fixSeqKernel`), the discrete nested Markov model
(`ProbabilityTheory.MixedGraph.IsNestedMarkov`), and unconditional sequential kernel uniqueness
and product/arid-maximal base cases on arbitrary universe-polymorphic finite vertex and state types
(Shpitser, Evans, and Richardson 2018, *Proc. 34th UAI*, pp. 735–745; Richardson, Evans, Robins,
and Shpitser 2023, *Ann. Statist.* 51(1):334–361).

## Main declarations

- `ProbabilityTheory.le_cylinderMarginal_self`, `ProbabilityTheory.cylinderMarginal_pos_of_pos`
- `ProbabilityTheory.IsCADMGKernel`, `ProbabilityTheory.IsPositiveCADMGKernel`
- `ProbabilityTheory.MixedGraph.inducedDistricts`,
  `ProbabilityTheory.MixedGraph.disjoint_of_mem_inducedDistricts`,
  `ProbabilityTheory.MixedGraph.biUnion_inducedDistricts`,
  `ProbabilityTheory.MixedGraph.inducedDistricts_eq_singleton_of_isBidirectedConnected`,
  `ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_of_mem_inducedDistricts`,
  `ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_of_mem_inducedDistricts`
- `ProbabilityTheory.MixedGraph.fixKernel`, `ProbabilityTheory.MixedGraph.fixSeqKernel`,
  `ProbabilityTheory.MixedGraph.IsNestedMarkov`
- `ProbabilityTheory.MixedGraph.IsNestedMarkov.eq_fixSeqKernel_of_pos`,
  `ProbabilityTheory.MixedGraph.IsNestedMarkov.fixSeqKernel_eq_of_pos`,
  `ProbabilityTheory.prodDist`, `ProbabilityTheory.uniformConfigDist`,
  `ProbabilityTheory.MixedGraph.isNestedMarkov_prodDist`,
  `ProbabilityTheory.MixedGraph.isNestedMarkov_uniformConfigDist`,
  `ProbabilityTheory.MixedGraph.isNestedMarkov_aridProjection_iff_of_isArid_of_isMaximal`

## References

* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set
open scoped BigOperators

namespace ProbabilityTheory

private noncomputable def setFinset {V : Type*} [Fintype V] (R : Set V) : Finset V :=
  @Finset.filter V (· ∈ R) (Classical.decPred _) Finset.univ

@[simp] private lemma mem_setFinset {V : Type*} [Fintype V] {R : Set V} {u : V} :
    u ∈ setFinset R ↔ u ∈ R := by simp [setFinset]

@[simp] private lemma coe_setFinset {V : Type*} [Fintype V] (R : Set V) :
    ((setFinset R : Finset V) : Set V) = R := by ext u; simp

@[simp] private lemma setFinset_univ {V : Type*} [Fintype V] :
    setFinset (Set.univ : Set V) = Finset.univ := by ext u; simp

private lemma setFinset_insert {V : Type*} [DecidableEq V] [Fintype V] (r : V) (R : Set V) :
    setFinset (insert r R) = insert r (setFinset R) := by ext u; simp

section CylinderMarginalAPI
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

/-- For any pointwise nonnegative `q` on `∀ v, α v`, `q x ≤ cylinderMarginal q A x`. -/
theorem le_cylinderMarginal_self {q : (∀ v, α v) → ℝ} (hq : ∀ y, 0 ≤ q y) (A : Set V)
    (x : ∀ v, α v) : q x ≤ cylinderMarginal q A x := by
  classical
  rw [cylinderMarginal_eq_sum]
  have hx : (if ∀ v ∈ A, x v = x v then q x else 0) = q x := by simp
  rw [← hx]
  exact Finset.single_le_sum (f := fun y ↦ if ∀ v ∈ A, y v = x v then q y else 0)
    (fun y _ ↦ by split_ifs; exacts [hq y, le_rfl]) (Finset.mem_univ x)

private lemma cylinderMarginal_mul_left_of_dependsOn {f g : (∀ v, α v) → ℝ} {A : Set V}
    (hg : DependsOn g A) (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ g y * f y) A x = g x * cylinderMarginal f A x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ A, y v = x v
  · rw [ite_eq_left hy, ite_eq_left hy, hg hy]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

private lemma cylinderMarginal_split_notMem [DecidableEq V] (f : (∀ v, α v) → ℝ) {A : Set V}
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

private lemma cylinderMarginal_update_eq_of_dependsOn_compl [DecidableEq V]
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

private lemma cylinderMarginal_mul_of_dependsOn_insert [DecidableEq V]
    {φ g : (∀ v, α v) → ℝ} {A : Set V} {r : V} (hr : r ∉ A) (hφ : DependsOn φ (insert r A))
    (hg : DependsOn g ({r}ᶜ)) (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ φ y * g y) A x =
      (∑ b : α r, φ (Function.update x r b)) * cylinderMarginal g (insert r A) x := by
  classical
  rw [cylinderMarginal_split_notMem _ hr x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cylinderMarginal_mul_left_of_dependsOn hφ,
    cylinderMarginal_update_eq_of_dependsOn_compl hg hr x b]

private lemma cylinderMarginal_mul_eq_insert_of_sum_one [DecidableEq V]
    {φ g : (∀ v, α v) → ℝ} {A : Set V} {r : V} (hr : r ∉ A) (hφ : DependsOn φ (insert r A))
    (hg : DependsOn g ({r}ᶜ)) (hsum : ∀ z, ∑ b : α r, φ (Function.update z r b) = 1)
    (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ φ y * g y) A x = cylinderMarginal g (insert r A) x := by
  rw [cylinderMarginal_mul_of_dependsOn_insert hr hφ hg x, hsum x, one_mul]

private lemma mul_cylinderMarginal_insert_eq [DecidableEq V]
    {φ g : (∀ v, α v) → ℝ} {A : Set V} {r : V} (hr : r ∉ A) (hφ : DependsOn φ (insert r A))
    (hg : DependsOn g ({r}ᶜ)) (hsum : ∀ z, ∑ b : α r, φ (Function.update z r b) = 1)
    (x : ∀ v, α v) :
    g x * cylinderMarginal (fun y ↦ φ y * g y) (insert r A) x =
      (φ x * g x) * cylinderMarginal (fun y ↦ φ y * g y) A x := by
  rw [cylinderMarginal_mul_left_of_dependsOn hφ,
    cylinderMarginal_mul_eq_insert_of_sum_one hr hφ hg hsum x]; ring

/-- Discrete conditional ADMG (CADMG) kernel over random vertices `S : Set V` (given fixed `Sᶜ`). -/
def IsCADMGKernel (S : Set V) (q : (∀ v, α v) → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∀ x, cylinderMarginal q Sᶜ x = 1

theorem isCADMGKernel_def (S : Set V) (q : (∀ v, α v) → ℝ) :
    IsCADMGKernel S q = ((∀ x, 0 ≤ q x) ∧ ∀ x, cylinderMarginal q Sᶜ x = 1) := by rfl

@[simp, grind =] theorem isCADMGKernel_iff {S : Set V} {q : (∀ v, α v) → ℝ} :
    IsCADMGKernel S q ↔ (∀ x, 0 ≤ q x) ∧ ∀ x, cylinderMarginal q Sᶜ x = 1 := by rfl

theorem IsCADMGKernel.nonneg {S : Set V} {q : (∀ v, α v) → ℝ} (hq : IsCADMGKernel S q)
    (x : ∀ v, α v) : 0 ≤ q x := hq.1 x

theorem IsCADMGKernel.cylinderMarginal_compl_eq_one {S : Set V} {q : (∀ v, α v) → ℝ}
    (hq : IsCADMGKernel S q) (x : ∀ v, α v) : cylinderMarginal q Sᶜ x = 1 := hq.2 x

/-- Over `S = ∅`, a discrete CADMG kernel is identically `1`. -/
theorem isCADMGKernel_empty_iff {q : (∀ v, α v) → ℝ} :
    IsCADMGKernel ∅ q ↔ ∀ x, q x = 1 := by
  simp only [isCADMGKernel_iff, Set.compl_empty, cylinderMarginal_univ]
  exact ⟨fun h x ↦ h.2 x, fun h ↦ ⟨fun x ↦ by rw [h x]; norm_num, h⟩⟩

/-- When `∀ v, α v` is nonempty, `IsCADMGKernel Set.univ q` is equivalent to `IsProbDist q`. -/
theorem isCADMGKernel_univ_iff [Fintype (∀ v, α v)] [Nonempty (∀ v, α v)]
    {q : (∀ v, α v) → ℝ} : IsCADMGKernel Set.univ q ↔ IsProbDist q := by
  rw [isCADMGKernel_iff, isProbDist_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.compl_univ, cylinderMarginal_empty]
  exact ⟨fun h ↦ h (Classical.arbitrary _), fun h _ ↦ h⟩

/-- Strictly positive discrete CADMG kernel over `S : Set V`. -/
def IsPositiveCADMGKernel (S : Set V) (q : (∀ v, α v) → ℝ) : Prop :=
  IsCADMGKernel S q ∧ ∀ x, 0 < q x

theorem isPositiveCADMGKernel_def (S : Set V) (q : (∀ v, α v) → ℝ) :
    IsPositiveCADMGKernel S q = (IsCADMGKernel S q ∧ ∀ x, 0 < q x) := by rfl

@[simp, grind =] theorem isPositiveCADMGKernel_iff {S : Set V} {q : (∀ v, α v) → ℝ} :
    IsPositiveCADMGKernel S q ↔ IsCADMGKernel S q ∧ ∀ x, 0 < q x := by rfl

theorem IsPositiveCADMGKernel.isCADMGKernel {S : Set V} {q : (∀ v, α v) → ℝ}
    (hq : IsPositiveCADMGKernel S q) : IsCADMGKernel S q := hq.1

theorem IsPositiveCADMGKernel.pos {S : Set V} {q : (∀ v, α v) → ℝ}
    (hq : IsPositiveCADMGKernel S q) (x : ∀ v, α v) : 0 < q x := hq.2 x

end CylinderMarginalAPI

namespace MixedGraph

section InducedDistricts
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

private lemma walk_fixSet_compl_to_induce {G : MixedGraph V} {S : Set V} {a b : V} (ha : a ∈ S)
    (p : (G.fixSet Sᶜ).bidir.Walk a b) :
    ∃ hb : b ∈ S, (G.induce S).bidir.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, .refl _⟩
  | @cons a c _ hadj _ ih =>
    have hadj_c := (G.bidir_fixSet_adj Sᶜ a c).mp hadj
    obtain ⟨hb, hrest⟩ := ih (notMem_compl_iff.mp hadj_c.2.1)
    exact ⟨hb, (induce_bidir_adj.mpr hadj_c.2.2).reachable.trans hrest⟩

private lemma exists_mem_sdiff_forall_not_transGen {W : Type*} [Finite W] {H : MixedGraph W}
    (hH : H.IsADMG) {T : Set W} (hT : T.Nonempty) :
    ∃ u ∈ T, ∀ w ∈ T, ¬ TransGen H.dir.Adj u w := by
  let Dt : Digraph W := ⟨TransGen H.dir.Adj⟩
  have hDt : Dt.IsAcyclic := Digraph.isAcyclic_iff.mpr fun v hvv ↦ by
    have hflat : ∀ {a b : W}, TransGen Dt.Adj a b → TransGen H.dir.Adj a b := fun h ↦ by
      induction h with
      | single hs => exact hs
      | tail _ hs ih => exact ih.trans hs
    exact hH.isAcyclic_dir.not_transGen_self v (hflat hvv)
  have _ : Nonempty T := Set.nonempty_coe_sort.mpr hT
  obtain ⟨u, hu⟩ := (hDt.induce T).exists_isSink
  exact ⟨u.val, u.property, fun w hw htr ↦ hu.not_adj ⟨w, hw⟩ (Digraph.induce_adj.mpr htr)⟩

private lemma exists_reachable_subset_forall_not_isFixableIn [Finite V] {G : MixedGraph V}
    {B U₀ : Set V} (hU₀ : G.IsReachableSet U₀) (hBU₀ : B ⊆ U₀) {P : Set V → Prop} (hP₀ : P U₀)
    (hP_step : ∀ {U : Set V} {r : V}, G.IsReachableSet U → B ⊆ U → U ⊆ U₀ →
      r ∈ U \ B → G.IsFixableIn U r → P U → P (U \ {r})) :
    ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
      (∀ r ∈ R \ B, ¬ G.IsFixableIn R r) ∧ P R := by
  cases nonempty_fintype V; classical
  let Goal := ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
    (∀ r ∈ R \ B, ¬ G.IsFixableIn R r) ∧ P R
  suffices ∀ (n : ℕ) (U : Finset V), U.card ≤ n → G.IsReachableSet (U : Set V) →
      B ⊆ (U : Set V) → (U : Set V) ⊆ U₀ → P (U : Set V) → Goal by
    have hcoe := coe_setFinset U₀
    exact this (setFinset U₀).card (setFinset U₀) le_rfl (hcoe.symm ▸ hU₀) (hcoe.symm ▸ hBU₀)
      hcoe.subset (hcoe.symm ▸ hP₀)
  intro n; induction n with
  | zero =>
    intro U hcard hU hBU hUU₀ hPU
    exact ⟨(U : Set V), hU, hBU, hUU₀,
      fun r hr ↦ False.elim (Finset.card_ne_zero_of_mem hr.1 (Nat.le_zero.mp hcard)), hPU⟩
  | succ m ih =>
    intro U hcard hU hBU hUU₀ hPU
    by_cases hex : ∃ r ∈ (U : Set V) \ B, G.IsFixableIn (U : Set V) r
    · obtain ⟨r, ⟨hrU, hrnB⟩, hfix⟩ := hex
      have hcard' : (U.erase r).card ≤ m := by
        have hlt := Finset.card_erase_lt_of_mem hrU; omega
      have hcoe : ((U.erase r : Finset V) : Set V) = (U : Set V) \ {r} := Finset.coe_erase r U
      exact ih (U.erase r) hcard' (hcoe ▸ hU.sdiff_singleton hfix)
        (hcoe ▸ Set.subset_sdiff_singleton hBU hrnB) (hcoe ▸ Set.sdiff_subset.trans hUU₀)
        (hcoe ▸ hP_step hU hBU hUU₀ ⟨hrU, hrnB⟩ hfix hPU)
    · push Not at hex; exact ⟨(U : Set V), hU, hBU, hUU₀, hex, hPU⟩

section FiniteInducedDistricts
variable [Fintype V]

/-- Finite set of induced bidirected districts `{(G.fixSet Rᶜ).district v | v ∈ R}` of `R` in `G`.
-/
noncomputable def inducedDistricts (G : MixedGraph V) (R : Set V) : Finset (Set V) := by
  classical exact (Finset.univ.filter (· ∈ R)).image (G.fixSet Rᶜ).district

theorem inducedDistricts_def (G : MixedGraph V) (R : Set V) :
    G.inducedDistricts R =
      (by classical exact (Finset.univ.filter (· ∈ R)).image (G.fixSet Rᶜ).district) := by rfl

@[simp, grind =] theorem mem_inducedDistricts_iff {G : MixedGraph V} {R D : Set V} :
    D ∈ G.inducedDistricts R ↔ ∃ v ∈ R, (G.fixSet Rᶜ).district v = D := by
  classical simp [inducedDistricts]

@[simp] theorem inducedDistricts_empty (G : MixedGraph V) : G.inducedDistricts ∅ = ∅ := by
  ext D; simp

/-- Every district `D ∈ G.inducedDistricts R` is nonempty and contained in `R`. -/
theorem subset_of_mem_inducedDistricts {G : MixedGraph V} {R D : Set V}
    (hD : D ∈ G.inducedDistricts R) : D.Nonempty ∧ D ⊆ R := by
  obtain ⟨v, hv, rfl⟩ := mem_inducedDistricts_iff.mp hD
  exact ⟨⟨v, (G.fixSet Rᶜ).self_mem_district v⟩, district_fixSet_compl_subset hv⟩

/-- Distinct elements of `G.inducedDistricts R` are disjoint subsets of `R`. -/
theorem disjoint_of_mem_inducedDistricts {G : MixedGraph V} {R D₁ D₂ : Set V}
    (h₁ : D₁ ∈ G.inducedDistricts R) (h₂ : D₂ ∈ G.inducedDistricts R) (hne : D₁ ≠ D₂) :
    Disjoint D₁ D₂ := by
  obtain ⟨v₁, _, rfl⟩ := mem_inducedDistricts_iff.mp h₁
  obtain ⟨v₂, _, rfl⟩ := mem_inducedDistricts_iff.mp h₂
  exact ((G.fixSet Rᶜ).district_eq_or_disjoint v₁ v₂).resolve_left hne

/-- The induced districts `G.inducedDistricts R` partition `R`. -/
theorem biUnion_inducedDistricts (G : MixedGraph V) (R : Set V) :
    (⋃ D ∈ G.inducedDistricts R, D) = R := by
  ext u; simp only [Set.mem_iUnion, mem_inducedDistricts_iff]
  exact ⟨fun ⟨D, ⟨v, hv, hD⟩, huD⟩ ↦ district_fixSet_compl_subset hv (hD ▸ huD),
    fun hu ↦ ⟨(G.fixSet Rᶜ).district u, ⟨u, hu, rfl⟩, (G.fixSet Rᶜ).self_mem_district u⟩⟩

private lemma prod_inducedDistricts_setFinset (G : MixedGraph V) (R : Set V) (f : V → ℝ) :
    ∏ u ∈ setFinset R, f u = ∏ D ∈ G.inducedDistricts R, ∏ u ∈ setFinset D, f u := by
  classical
  have hpart : (G.inducedDistricts R).biUnion setFinset = setFinset R := by
    ext u; simpa [mem_setFinset] using Set.ext_iff.mp (G.biUnion_inducedDistricts R) u
  have hdisj : ((G.inducedDistricts R : Set (Set V))).PairwiseDisjoint setFinset :=
    fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
      Set.disjoint_left.mp (G.disjoint_of_mem_inducedDistricts h₁ h₂ hne)
        (mem_setFinset.mp hu₁) (mem_setFinset.mp hu₂)
  rw [← hpart, Finset.prod_biUnion hdisj]

private lemma isBidirectedConnected_of_mem_inducedDistricts {G : MixedGraph V} {R D : Set V}
    (hD : D ∈ G.inducedDistricts R) : G.IsBidirectedConnected D := by
  obtain ⟨v, _, rfl⟩ := mem_inducedDistricts_iff.mp hD
  exact ((G.fixSet Rᶜ).isBidirectedConnected_district v).mono_graph
    (le_iff.mp (G.fixSet_le Rᶜ)).2

/-- When `R` is bidirected-connected in `G`, `G.inducedDistricts R` is the singleton `{R}`. -/
theorem inducedDistricts_eq_singleton_of_isBidirectedConnected {G : MixedGraph V} {R : Set V}
    (hconn : G.IsBidirectedConnected R) : G.inducedDistricts R = {R} := by
  have hd (v : V) (hv : v ∈ R) : (G.fixSet Rᶜ).district v = R := by
    refine Subset.antisymm (district_fixSet_compl_subset hv) fun u hu ↦ mem_district_iff.mpr ?_
    obtain ⟨p⟩ := (isBidirectedConnected_iff.mp hconn).2 hv hu
    suffices ∀ {a b : R}, (G.bidir.induce R).Walk a b →
        (G.fixSet Rᶜ).bidir.Reachable a.val b.val from
      this p
    intro a b q; induction q with
    | nil => exact .refl _
    | @cons a b _ hadj _ ih =>
      exact ((G.bidir_fixSet_adj Rᶜ a.val b.val).mpr
        ⟨notMem_compl_iff.mpr a.property, notMem_compl_iff.mpr b.property, hadj⟩).reachable.trans ih
  ext D; simp only [mem_inducedDistricts_iff, Finset.mem_singleton]
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  exact ⟨fun ⟨v, hv, hD⟩ ↦ hD.symm.trans (hd v hv), fun hDR ↦ ⟨v₀, hv₀, hDR.symm ▸ hd v₀ hv₀⟩⟩

/-- In a finite ADMG `G`, every induced district `D ∈ G.inducedDistricts R` of a reachable set `R`
is an intrinsic set in `G`. -/
theorem IsADMG.isIntrinsicSet_of_mem_inducedDistricts {G : MixedGraph V} (hG : G.IsADMG)
    {R D : Set V} (hR : G.IsReachableSet R) (hD : D ∈ G.inducedDistricts R) :
    G.IsIntrinsicSet D := by
  obtain ⟨v₀, _, hd₀⟩ := mem_inducedDistricts_iff.mp hD
  obtain ⟨U, hU, hDU, hUR, hno, -⟩ :=
    exists_reachable_subset_forall_not_isFixableIn hR (subset_of_mem_inducedDistricts hD).2
      (P := fun _ ↦ True) trivial (fun _ _ _ _ _ _ ↦ trivial)
  suffices U = D from isIntrinsicSet_iff.mpr
    ⟨this ▸ hU, isBidirectedConnected_of_mem_inducedDistricts hD⟩
  refine Subset.antisymm (fun x hxU ↦ by_contra fun hxnD ↦ ?_) hDU
  let T : Set U := {y | y.val ∉ D}
  have hxT : (⟨x, hxU⟩ : U) ∈ T := hxnD
  obtain ⟨u, huT, humax⟩ := exists_mem_sdiff_forall_not_transGen (hG.induce U) ⟨⟨x, hxU⟩, hxT⟩
  refine hno u.val ⟨u.property, huT⟩ (isFixableIn_iff_isFixable_induce.mpr
    ⟨u.property, isFixable_iff_forall.mpr fun w hbi hdir ↦ ?_⟩)
  have hwT : w ∈ T := fun hwD ↦ by
    rcases hbi.symm with ⟨p⟩
    suffices ∀ {a b : U}, (G.induce U).bidir.Walk a b →
        (G.fixSet Rᶜ).bidir.Reachable a.val b.val from
      huT (hd₀ ▸ mem_district_iff.mpr ((mem_district_iff.mp (hd₀.symm ▸ hwD)).trans (this p)))
    intro a b q; induction q with
    | nil => exact .refl _
    | @cons a b _ hadj _ ihq =>
      exact ((G.bidir_fixSet_adj Rᶜ a.val b.val).mpr
        ⟨notMem_compl_iff.mpr (hUR a.property), notMem_compl_iff.mpr (hUR b.property),
          induce_bidir_adj.mp hadj⟩).reachable.trans ihq
  rcases ReflTransGen.cases_head hdir with rfl | ⟨_, huz, hzw⟩
  · rfl
  · exact False.elim (humax w hwT (TransGen.head' huz hzw))

/-- Every induced district `D ∈ G.inducedDistricts R` of a reachable set `R` in a finite ADMG `G`
is reachable in `G`. -/
theorem IsADMG.isReachableSet_of_mem_inducedDistricts {G : MixedGraph V} (hG : G.IsADMG)
    {R D : Set V} (hR : G.IsReachableSet R) (hD : D ∈ G.inducedDistricts R) :
    G.IsReachableSet D :=
  (hG.isIntrinsicSet_of_mem_inducedDistricts hR hD).isReachableSet

end FiniteInducedDistricts

end InducedDistricts

section KernelFixingAndNestedMarkov
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

/-- One-step kernel fixing operator `Φ_{G, S, r}(q)` dividing `q x` by the conditional probability
of `x r` given its Markov blanket `(G.fixSet Sᶜ).markovBlanket r` under `q`. -/
noncomputable def fixKernel (G : MixedGraph V) (S : Set V) (r : V) (q : (∀ v, α v) → ℝ)
    (x : ∀ v, α v) : ℝ :=
  q x * cylinderMarginal q (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x /
    cylinderMarginal q (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x

theorem fixKernel_def (G : MixedGraph V) (S : Set V) (r : V) (q : (∀ v, α v) → ℝ) :
    G.fixKernel S r q = fun x ↦
      q x * cylinderMarginal q (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x /
        cylinderMarginal q (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x := by rfl

@[simp, grind =] theorem fixKernel_apply (G : MixedGraph V) (S : Set V) (r : V)
    (q : (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    G.fixKernel S r q x =
      q x * cylinderMarginal q (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x /
        cylinderMarginal q (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x := by rfl

/-- One-step kernel fixing preserves nonnegativity. -/
theorem fixKernel_nonneg (G : MixedGraph V) (S : Set V) (r : V) {q : (∀ v, α v) → ℝ}
    (hq : ∀ y, 0 ≤ q y) (x : ∀ v, α v) : 0 ≤ G.fixKernel S r q x :=
  div_nonneg (mul_nonneg (hq x) (cylinderMarginal_nonneg hq _ x))
    (cylinderMarginal_nonneg hq _ x)

/-- Guarded strict positivity: if `q > 0` everywhere, then `G.fixKernel S r q > 0` everywhere. -/
theorem fixKernel_pos (G : MixedGraph V) (S : Set V) (r : V) {q : (∀ v, α v) → ℝ}
    (hq : ∀ y, 0 < q y) (x : ∀ v, α v) : 0 < G.fixKernel S r q x :=
  div_pos (mul_pos (hq x) (cylinderMarginal_pos_of_pos hq _ x))
    (cylinderMarginal_pos_of_pos hq _ x)

/-- Equivalence between `q' = G.fixKernel S r q` and cross-multiplied fixing when `q > 0`. -/
theorem eq_fixKernel_iff_of_pos (G : MixedGraph V) (S : Set V) (r : V) {q q' : (∀ v, α v) → ℝ}
    (hq : ∀ y, 0 < q y) :
    (∀ x, q' x = G.fixKernel S r q x) ↔
      ∀ x, q' x * cylinderMarginal q (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
        q x * cylinderMarginal q (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x :=
  forall_congr' fun x ↦ by rw [fixKernel_apply, eq_div_iff (cylinderMarginal_pos_of_pos hq _ x).ne']

/-- Sequential kernel fixing `Φ_{G, S, seq}(q)` along a list of vertices `seq : List V`. -/
noncomputable def fixSeqKernel (G : MixedGraph V) :
    Set V → List V → ((∀ v, α v) → ℝ) → (∀ v, α v) → ℝ
  | _, [], q => q
  | S, r :: rs, q => G.fixSeqKernel (S \ {r}) rs (G.fixKernel S r q)

@[simp, grind =] theorem fixSeqKernel_nil (G : MixedGraph V) (S : Set V) (q : (∀ v, α v) → ℝ) :
    G.fixSeqKernel S [] q = q := by rfl

@[simp, grind =] theorem fixSeqKernel_cons (G : MixedGraph V) (S : Set V) (r : V) (rs : List V)
    (q : (∀ v, α v) → ℝ) :
    G.fixSeqKernel S (r :: rs) q = G.fixSeqKernel (S \ {r}) rs (G.fixKernel S r q) := by rfl

/-- Sequential kernel fixing preserves strict positivity along every vertex list `seq`. -/
theorem fixSeqKernel_pos (G : MixedGraph V) (S : Set V) (seq : List V) {q : (∀ v, α v) → ℝ}
    (hq : ∀ y, 0 < q y) (x : ∀ v, α v) : 0 < G.fixSeqKernel S seq q x := by
  induction seq generalizing S q with
  | nil => exact hq x
  | cons r rs ih => exact ih (S \ {r}) (G.fixKernel_pos S r hq)

/-- Discrete nested Markov model of `G` on joint configurations `∀ v, α v`. -/
def IsNestedMarkov (G : MixedGraph V) (p : (∀ v, α v) → ℝ) : Prop :=
  Nonempty (∀ v, α v) ∧ ∃ q : Set V → (∀ v, α v) → ℝ, q Set.univ = p ∧
    (∀ ⦃R : Set V⦄, G.IsReachableSet R →
      IsCADMGKernel R (q R) ∧ DependsOn (q R) (R ∪ G.parentSet R)) ∧
    (∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : ∀ v, α v,
      q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x) ∧
    (∀ ⦃R : Set V⦄, G.IsReachableSet R → ∀ x : ∀ v, α v,
      q R x = ∏ D ∈ G.inducedDistricts R, q D x)

theorem isNestedMarkov_def (G : MixedGraph V) (p : (∀ v, α v) → ℝ) :
    G.IsNestedMarkov p = (Nonempty (∀ v, α v) ∧ ∃ q : Set V → (∀ v, α v) → ℝ, q Set.univ = p ∧
      (∀ ⦃R : Set V⦄, G.IsReachableSet R →
        IsCADMGKernel R (q R) ∧ DependsOn (q R) (R ∪ G.parentSet R)) ∧
      (∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : ∀ v, α v,
        q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
          q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x) ∧
      (∀ ⦃R : Set V⦄, G.IsReachableSet R → ∀ x : ∀ v, α v,
        q R x = ∏ D ∈ G.inducedDistricts R, q D x)) := by rfl

@[grind =] theorem isNestedMarkov_iff {G : MixedGraph V} {p : (∀ v, α v) → ℝ} :
    G.IsNestedMarkov p ↔ Nonempty (∀ v, α v) ∧ ∃ q : Set V → (∀ v, α v) → ℝ, q Set.univ = p ∧
      (∀ ⦃R : Set V⦄, G.IsReachableSet R →
        IsCADMGKernel R (q R) ∧ DependsOn (q R) (R ∪ G.parentSet R)) ∧
      (∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : ∀ v, α v,
        q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
          q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x) ∧
      (∀ ⦃R : Set V⦄, G.IsReachableSet R → ∀ x : ∀ v, α v,
        q R x = ∏ D ∈ G.inducedDistricts R, q D x) := by rfl

/-- Every distribution in `G.IsNestedMarkov` is a valid probability distribution on `∀ v, α v`. -/
theorem IsNestedMarkov.isProbDist [Fintype (∀ v, α v)] {G : MixedGraph V}
    {p : (∀ v, α v) → ℝ} (hnm : G.IsNestedMarkov p) : IsProbDist p := by
  obtain ⟨hne, q, rfl, hkern, _, _⟩ := hnm
  exact (isCADMGKernel_univ_iff (q := q Set.univ)).mp (hkern G.isReachableSet_univ).1

private lemma eq_fixSeqKernel_from_of_pos {G : MixedGraph V} {q : Set V → (∀ v, α v) → ℝ}
    (hstep : ∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : ∀ v, α v,
      q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x)
    {S R : Set V} {seq : List V} (hS : G.IsReachableSet S) (hqS : ∀ y, 0 < q S y)
    (hseq : G.IsFixingSeqFrom S seq R) :
    q R = G.fixSeqKernel S seq (q S) ∧ ∀ y, 0 < q R y := by
  induction seq generalizing S with
  | nil => rcases isFixingSeqFrom_nil.mp hseq with rfl; exact ⟨rfl, hqS⟩
  | cons r rs ih =>
    rcases isFixingSeqFrom_cons.mp hseq with ⟨hr, hrs⟩
    have heq : q (S \ {r}) = G.fixKernel S r (q S) :=
      funext ((G.eq_fixKernel_iff_of_pos S r hqS).mpr (hstep hS hr))
    obtain ⟨ih_eq, ih_pos⟩ := ih (hS.sdiff_singleton hr) (heq ▸ G.fixKernel_pos S r hqS) hrs
    rw [fixSeqKernel_cons, ← heq]; exact ⟨ih_eq, ih_pos⟩

/-- When `p > 0`, any witness family `q` equals `G.fixSeqKernel Set.univ seq p` along `seq`. -/
theorem IsNestedMarkov.eq_fixSeqKernel_of_pos {G : MixedGraph V} {p : (∀ v, α v) → ℝ}
    (hp_pos : ∀ x, 0 < p x) {q : Set V → (∀ v, α v) → ℝ} (hq_univ : q Set.univ = p)
    (hstep : ∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : ∀ v, α v,
      q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x)
    {seq : List V} {R : Set V} (hseq : G.IsFixingSeq seq R) :
    q R = G.fixSeqKernel Set.univ seq p ∧ ∀ x, 0 < q R x := by
  rw [isFixingSeq_def] at hseq
  simpa [hq_univ] using
    eq_fixSeqKernel_from_of_pos hstep G.isReachableSet_univ (hq_univ ▸ hp_pos) hseq

/-- Fixing-sequence invariance for strictly positive distributions in `G.IsNestedMarkov`. -/
theorem IsNestedMarkov.fixSeqKernel_eq_of_pos {G : MixedGraph V} {p : (∀ v, α v) → ℝ}
    (hnm : G.IsNestedMarkov p) (hp_pos : ∀ x, 0 < p x) {seq₁ seq₂ : List V} {R : Set V}
    (h₁ : G.IsFixingSeq seq₁ R) (h₂ : G.IsFixingSeq seq₂ R) :
    G.fixSeqKernel Set.univ seq₁ p = G.fixSeqKernel Set.univ seq₂ p := by
  obtain ⟨_, q, hq_univ, _, hstep, _⟩ := hnm
  exact (IsNestedMarkov.eq_fixSeqKernel_of_pos hp_pos hq_univ hstep h₁).1.symm.trans
    (IsNestedMarkov.eq_fixSeqKernel_of_pos hp_pos hq_univ hstep h₂).1

end KernelFixingAndNestedMarkov

end MixedGraph

section ProductAndUniformDistributions
variable {V : Type*} [Fintype V] {α : V → Type*}

/-- Independent product distribution `∏ v : V, ν v (x v)` on `∀ v, α v`. -/
def prodDist (ν : ∀ v, α v → ℝ) (x : ∀ v, α v) : ℝ := ∏ v : V, ν v (x v)

theorem prodDist_def (ν : ∀ v, α v → ℝ) : prodDist ν = fun x ↦ ∏ v : V, ν v (x v) := by rfl

@[simp, grind =] theorem prodDist_apply (ν : ∀ v, α v → ℝ) (x : ∀ v, α v) :
    prodDist ν x = ∏ v : V, ν v (x v) := by rfl

/-- If every marginal `ν v` is strictly positive, then `prodDist ν` is strictly positive. -/
theorem prodDist_pos {ν : ∀ v, α v → ℝ} (hpos : ∀ v a, 0 < ν v a) (x : ∀ v, α v) :
    0 < prodDist ν x := Finset.prod_pos fun v _ ↦ hpos v (x v)

private noncomputable def subsetProdKernel (ν : ∀ v, α v → ℝ) (R : Set V) (x : ∀ v, α v) : ℝ :=
  ∏ v ∈ setFinset R, ν v (x v)

private lemma dependsOn_subsetProdKernel (ν : ∀ v, α v → ℝ) (R : Set V) :
    DependsOn (subsetProdKernel ν R) R :=
  fun _ _ hxy ↦ Finset.prod_congr rfl fun v hv ↦ by rw [hxy v (mem_setFinset.mp hv)]

private lemma subsetProdKernel_insert (ν : ∀ v, α v → ℝ) {R : Set V} {r : V} (hr : r ∉ R)
    (x : ∀ v, α v) :
    subsetProdKernel ν (insert r R) x = ν r (x r) * subsetProdKernel ν R x := by
  classical simp only [subsetProdKernel, setFinset_insert]; exact Finset.prod_insert (by simp [hr])

section FiniteStates
variable [∀ v, Fintype (α v)]

private lemma cylinderMarginal_subsetProdKernel_compl {ν : ∀ v, α v → ℝ}
    (hν : ∀ v, IsProbDist (ν v)) (R : Set V) (x : ∀ v, α v) :
    cylinderMarginal (subsetProdKernel ν R) Rᶜ x = 1 := by
  classical
  suffices ∀ (F : Finset V) (x : ∀ v, α v),
      cylinderMarginal (subsetProdKernel ν (F : Set V)) (F : Set V)ᶜ x = 1 by
    simpa [coe_setFinset] using this (setFinset R) x
  intro F; induction F using Finset.induction_on with
  | empty => intro x; simp [subsetProdKernel, setFinset]
  | @insert r F hr ih =>
    intro x
    have hins : insert r (insert r (F : Set V))ᶜ = (F : Set V)ᶜ := by
      ext v; by_cases hv : v = r <;> simp [hv, hr]
    rw [Finset.coe_insert, funext (subsetProdKernel_insert ν hr),
      cylinderMarginal_mul_eq_insert_of_sum_one (by simp)
        (fun _ _ h ↦ congrArg (ν r) (h r (Set.mem_insert _ _)))
        (fun _ _ h ↦ dependsOn_subsetProdKernel ν (F : Set V) fun v hv ↦
          h v (fun hvr ↦ hr (hvr ▸ hv)))
        (fun z ↦ by simpa using (hν r).sum_eq_one) x, hins, ih x]

/-- If every marginal `ν v` is a probability distribution, so is `prodDist ν`. -/
theorem isProbDist_prodDist [Fintype (∀ v, α v)] {ν : ∀ v, α v → ℝ}
    (hν : ∀ v, IsProbDist (ν v)) : IsProbDist (prodDist ν) := by
  have _ : Nonempty (∀ v, α v) := Classical.nonempty_pi.mpr fun v ↦ (hν v).nonempty
  rw [← isCADMGKernel_univ_iff]
  refine ⟨fun x ↦ Finset.prod_nonneg fun v _ ↦ (hν v).nonneg (x v), fun x ↦ ?_⟩
  have heq : prodDist ν = subsetProdKernel ν Set.univ := by ext y; simp [prodDist, subsetProdKernel]
  rw [heq]; exact cylinderMarginal_subsetProdKernel_compl hν Set.univ x

/-- Uniform probability distribution `(∏ v, (Fintype.card (α v) : ℝ))⁻¹` on `∀ v, α v`. -/
noncomputable def uniformConfigDist (_ : ∀ v, α v) : ℝ :=
  (∏ v : V, (Fintype.card (α v) : ℝ))⁻¹

theorem uniformConfigDist_def :
    (uniformConfigDist : ((∀ v, α v) → ℝ)) =
      fun _ ↦ (∏ v : V, (Fintype.card (α v) : ℝ))⁻¹ := by rfl

@[simp, grind =] theorem uniformConfigDist_apply (x : ∀ v, α v) :
    uniformConfigDist x = (∏ v : V, (Fintype.card (α v) : ℝ))⁻¹ := by rfl

private lemma uniformConfigDist_eq_prodDist :
    (uniformConfigDist : ((∀ v, α v) → ℝ)) =
      prodDist (fun v (_ : α v) ↦ (Fintype.card (α v) : ℝ)⁻¹) := by
  ext x; simp [uniformConfigDist, prodDist, Finset.prod_inv_distrib]

/-- When every `α v` is nonempty, `uniformConfigDist` is a probability distribution. -/
theorem isProbDist_uniformConfigDist [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)] :
    IsProbDist (uniformConfigDist : ((∀ v, α v) → ℝ)) := by
  rw [uniformConfigDist_eq_prodDist]
  refine isProbDist_prodDist fun v ↦ ⟨fun _ ↦ by positivity, ?_⟩
  simp [Finset.card_univ, Fintype.card_ne_zero]

/-- When every `α v` is nonempty, `uniformConfigDist` is strictly positive. -/
theorem uniformConfigDist_pos [∀ v, Nonempty (α v)] (x : ∀ v, α v) :
    0 < uniformConfigDist x :=
  inv_pos.mpr (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr Fintype.card_pos)

end FiniteStates

end ProductAndUniformDistributions

namespace MixedGraph

section BaseCases
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

/-- Unconditional base case (standard Lean axioms): every independent product distribution
`prodDist ν` belongs to the discrete nested Markov model of every mixed graph `G`. -/
theorem isNestedMarkov_prodDist (G : MixedGraph V) {ν : ∀ v, α v → ℝ}
    (hν : ∀ v, IsProbDist (ν v)) : G.IsNestedMarkov (prodDist ν) := by
  classical
  refine ⟨Classical.nonempty_pi.mpr fun v ↦ (hν v).nonempty, subsetProdKernel ν,
    by ext x; simp [prodDist, subsetProdKernel],
    fun R _ ↦ ⟨⟨fun x ↦ Finset.prod_nonneg fun v _ ↦ (hν v).nonneg (x v),
      cylinderMarginal_subsetProdKernel_compl hν R⟩, fun _ _ hxy ↦
        dependsOn_subsetProdKernel ν R fun v hv ↦ hxy v (.inl hv)⟩, ?_,
    fun R _ x ↦ G.prod_inducedDistricts_setFinset R fun v ↦ ν v (x v)⟩
  intro S _ r hr x
  let A : Set V := Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r
  have hrnA : r ∉ A := fun h ↦
    h.elim (fun hc ↦ hc hr.mem) ((G.fixSet Sᶜ).notMem_markovBlanket_self r)
  have hsplit : subsetProdKernel ν S = fun y ↦ ν r (y r) * subsetProdKernel ν (S \ {r}) y := by
    ext y; conv_lhs => rw [(Set.insert_sdiff_self_of_mem hr.mem).symm]
    exact subsetProdKernel_insert ν (by simp) y
  have hA_ins : Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r) = insert r A := by ext u; simp [A]
  rw [hA_ins, hsplit]
  exact mul_cylinderMarginal_insert_eq hrnA
    (fun _ _ h ↦ congrArg (ν r) (h r (Set.mem_insert _ _)))
    (fun _ _ h ↦ dependsOn_subsetProdKernel ν (S \ {r}) fun v hv ↦
      h v (Set.mem_compl_singleton_iff.mpr (Set.mem_sdiff_singleton.mp hv).2))
    (fun z ↦ by simpa using (hν r).sum_eq_one) x

/-- Unconditional base case (standard Lean axioms): when every `α v` is nonempty,
`uniformConfigDist` belongs to the nested Markov model of every mixed graph `G`. -/
theorem isNestedMarkov_uniformConfigDist [∀ v, Nonempty (α v)] (G : MixedGraph V) :
    G.IsNestedMarkov (uniformConfigDist : ((∀ v, α v) → ℝ)) := by
  rw [uniformConfigDist_eq_prodDist]
  refine G.isNestedMarkov_prodDist fun v ↦ ⟨fun _ ↦ by positivity, ?_⟩
  simp [Finset.card_univ, Fintype.card_ne_zero]

/-- Unconditional base case (standard Lean axioms): when `G` is arid and maximal, `G` and
`G.aridProjection` coincide and hence have identical nested Markov models for all `p`. -/
theorem isNestedMarkov_aridProjection_iff_of_isArid_of_isMaximal {G : MixedGraph V}
    (harid : G.IsArid) (hmax : G.IsMaximal) (p : (∀ v, α v) → ℝ) :
    G.IsNestedMarkov p ↔ G.aridProjection.IsNestedMarkov p := by
  rw [aridProjection_eq_self_of_isArid_of_isMaximal harid hmax]

end BaseCases

end MixedGraph

end ProbabilityTheory
