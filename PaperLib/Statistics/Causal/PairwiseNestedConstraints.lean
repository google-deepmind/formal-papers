module

public import PaperLib.Statistics.Causal.NestedMarkov

/-!
# Pairwise Nested Markov Factorizations, Realizations, and Independence Constraints

This module develops discrete pairwise independent-complement binary distributions
(`ProbabilityTheory.indepPairDist`, `ProbabilityTheory.correlatedBoolPairDist`), unconditional
nested Markov realizability along adjacent vertex pairs
(`ProbabilityTheory.MixedGraph.IsADMG.isNestedMarkov_indepPairDist_of_adj`), unconditional
independence factorization for non-densely-connected pairs
(`ProbabilityTheory.MixedGraph.IsADMG.indep_of_not_denselyConnected`), and pairwise nested Markov
constraints (`ProbabilityTheory.MixedGraph.HasNestedConstraint`) on arbitrary universe-polymorphic
finite vertex types under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.indepPairDist`, `ProbabilityTheory.isProbDist_indepPairDist`,
  `ProbabilityTheory.indepPairDist_pos`
- `ProbabilityTheory.correlatedBoolPairDist`, `ProbabilityTheory.isProbDist_correlatedBoolPairDist`,
  `ProbabilityTheory.correlatedBoolPairDist_pos`
- `ProbabilityTheory.MixedGraph.HasNestedConstraint`
- `ProbabilityTheory.MixedGraph.IsADMG.isNestedMarkov_indepPairDist_of_adj`,
  `ProbabilityTheory.MixedGraph.IsADMG.not_hasNestedConstraint_of_adj`
- `ProbabilityTheory.MixedGraph.IsADMG.indep_of_not_denselyConnected`,
  `ProbabilityTheory.MixedGraph.IsADMG.hasNestedConstraint_of_not_denselyConnected`,
  `ProbabilityTheory.MixedGraph.IsADMG.hasNestedConstraint_of_not_aridProjection_adj`,
  `ProbabilityTheory.MixedGraph.IsADMG.hasNestedConstraint_iff_not_adj_of_isArid_of_isMaximal`,
  `ProbabilityTheory.MixedGraph.IsADMG.hasNestedConstraint_aridProjection_iff`,
  `ProbabilityTheory.MixedGraph.directedEdgeGraphFinTwo`,
  `ProbabilityTheory.MixedGraph.correlatedFinTwoDist`,
  `ProbabilityTheory.MixedGraph.directedEdgeGraphFinTwo_not_isNestedMarkov_bot`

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

private lemma setFinset_sdiff_singleton {V : Type*} [DecidableEq V] [Fintype V] (R : Set V)
    (r : V) : setFinset (R \ {r}) = (setFinset R).erase r := by ext u; simp [and_comm]

section CylinderPairHelpers
variable {V : Type*} [Fintype V] {α : V → Type*}

private noncomputable def subsetProdKernel (ν : ∀ v, α v → ℝ) (R : Set V) (x : ∀ v, α v) : ℝ :=
  ∏ v ∈ setFinset R, ν v (x v)

private lemma dependsOn_subsetProdKernel (ν : ∀ v, α v → ℝ) (R : Set V) :
    DependsOn (subsetProdKernel ν R) R :=
  fun _ _ hxy ↦ Finset.prod_congr rfl fun v hv ↦ by rw [hxy v (mem_setFinset.mp hv)]

private lemma subsetProdKernel_insert (ν : ∀ v, α v → ℝ) {R : Set V} {r : V} (hr : r ∉ R)
    (x : ∀ v, α v) :
    subsetProdKernel ν (insert r R) x = ν r (x r) * subsetProdKernel ν R x := by
  classical simp only [subsetProdKernel, setFinset_insert]; exact Finset.prod_insert (by simp [hr])

section FiniteCylinderPairHelpers
variable [∀ v, Fintype (α v)]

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

end FiniteCylinderPairHelpers

end CylinderPairHelpers

section PairDistributions

private def margLeft (p_vw : Bool × Bool → ℝ) (b₁ : Bool) : ℝ := p_vw (b₁, true) + p_vw (b₁, false)

private def margRight (p_vw : Bool × Bool → ℝ) (b₂ : Bool) : ℝ := p_vw (true, b₂) + p_vw (false, b₂)

private lemma margLeft_pos {p_vw : Bool × Bool → ℝ} (hpos : ∀ b, 0 < p_vw b) (b₁ : Bool) :
    0 < margLeft p_vw b₁ := add_pos (hpos _) (hpos _)

private lemma margRight_pos {p_vw : Bool × Bool → ℝ} (hpos : ∀ b, 0 < p_vw b) (b₂ : Bool) :
    0 < margRight p_vw b₂ := add_pos (hpos _) (hpos _)

private lemma sum_margLeft {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) :
    ∑ b₁ : Bool, margLeft p_vw b₁ = 1 := by
  have h := hp.sum_eq_one; simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h ⊢
  dsimp only [margLeft]; linarith

private lemma sum_margRight {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) :
    ∑ b₂ : Bool, margRight p_vw b₂ = 1 := by
  have h := hp.sum_eq_one; simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h ⊢
  dsimp only [margRight]; linarith

private noncomputable def dirPairFactor {V : Type*} (v w : V) (p_vw : Bool × Bool → ℝ) (u : V)
    (x : V → Bool) : ℝ := by
  classical exact
    if u = w then
      if margLeft p_vw (x v) = 0 then 1 / 2 else p_vw (x v, x w) / margLeft p_vw (x v)
    else if u = v then margLeft p_vw (x v) else 1 / 2

private lemma dependsOn_dirPairFactor {V : Type*} {v w : V} {p_vw : Bool × Bool → ℝ} {u : V}
    {B : Set V} (hu : u ∈ B) (hvw : u = w → v ∈ B) :
    DependsOn (dirPairFactor v w p_vw u) B := by
  intro y₁ y₂ hy
  by_cases huw : u = w
  · subst u; simp [dirPairFactor, hy v (hvw rfl), hy w hu]
  · by_cases huv : u = v
    · subst u; simp [dirPairFactor, huw, hy v hu]
    · simp [dirPairFactor, huw, huv]

private lemma dirPairFactor_nonneg {V : Type*} {v w : V} {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) (u : V) (x : V → Bool) : 0 ≤ dirPairFactor v w p_vw u x := by
  have hm : 0 ≤ margLeft p_vw (x v) := add_nonneg (hp.nonneg _) (hp.nonneg _)
  by_cases huw : u = w
  · subst u
    by_cases h0 : margLeft p_vw (x v) = 0
    · norm_num [dirPairFactor, h0]
    · simp only [dirPairFactor, ↓reduceIte, h0]; exact div_nonneg (hp.nonneg _) hm
  · by_cases huv : u = v
    · subst u; simp [dirPairFactor, huw, hm]
    · simp [dirPairFactor, huw, huv]

private lemma sum_dirPairFactor {V : Type*} [DecidableEq V] {v w : V} (hne : v ≠ w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) (u : V) (x : V → Bool) :
    ∑ b : Bool, dirPairFactor v w p_vw u (Function.update x u b) = 1 := by
  by_cases huw : u = w
  · subst u
    by_cases h0 : margLeft p_vw (x v) = 0
    · simp [dirPairFactor, Function.update_of_ne hne, h0]
    · simp only [dirPairFactor, ↓reduceIte, Function.update_self, Function.update_of_ne hne,
        h0, Fintype.sum_bool, ← add_div]
      exact div_self h0
  · by_cases huv : u = v
    · subst u; simpa [dirPairFactor, hne] using sum_margLeft hp
    · simp [dirPairFactor, huw, huv]

section FinitePairKernels
variable {V : Type*} [Fintype V]

/-- Joint binary distribution on `V → Bool` assigning `p_vw (x v, x w)` to `(x v, x w)` and
independent uniform `(1 / 2)` weights to the remaining `Fintype.card V - 2` coordinates. -/
noncomputable def indepPairDist (v w : V) (p_vw : Bool × Bool → ℝ) (x : V → Bool) : ℝ :=
  p_vw (x v, x w) * (1 / 2 : ℝ) ^ (Fintype.card V - 2)

theorem indepPairDist_def (v w : V) (p_vw : Bool × Bool → ℝ) :
    indepPairDist v w p_vw =
      fun x ↦ p_vw (x v, x w) * (1 / 2 : ℝ) ^ (Fintype.card V - 2) := by rfl

@[simp, grind =] theorem indepPairDist_apply (v w : V) (p_vw : Bool × Bool → ℝ) (x : V → Bool) :
    indepPairDist v w p_vw x = p_vw (x v, x w) * (1 / 2 : ℝ) ^ (Fintype.card V - 2) := by rfl

/-- Swapping `v` and `w` in `indepPairDist` corresponds to precomposing `p_vw` with `Prod.swap`. -/
theorem indepPairDist_swap (v w : V) (p_vw : Bool × Bool → ℝ) :
    indepPairDist w v (p_vw ∘ Prod.swap) = indepPairDist v w p_vw := by rfl

private noncomputable def dirPairKernel (v w : V) (p_vw : Bool × Bool → ℝ) (R : Set V)
    (x : V → Bool) : ℝ := ∏ u ∈ setFinset R, dirPairFactor v w p_vw u x

private lemma dependsOn_dirPairKernel {v w : V} {p_vw : Bool × Bool → ℝ} {R B : Set V}
    (hRB : ∀ u ∈ R, u ∈ B) (hvw : w ∈ R → v ∈ B) :
    DependsOn (dirPairKernel v w p_vw R) B :=
  fun _ _ hy ↦ Finset.prod_congr rfl fun u hu ↦
    dependsOn_dirPairFactor (hRB u (mem_setFinset.mp hu))
      (fun huw ↦ hvw (by simpa [huw] using mem_setFinset.mp hu)) hy

private lemma dependsOn_dirPairKernel_sdiff {v w : V} {p_vw : Bool × Bool → ℝ} {T : Set V}
    {r : V} (hw : w ∈ T \ {r} → v ≠ r) :
    DependsOn (dirPairKernel v w p_vw (T \ {r})) ({r}ᶜ) :=
  dependsOn_dirPairKernel
    (fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_sdiff_singleton.mp hu).2)
    fun h ↦ Set.mem_compl_singleton_iff.mpr (hw h)

private lemma dirPairKernel_pos {v w : V} {p_vw : Bool × Bool → ℝ} (hpos : ∀ b, 0 < p_vw b)
    (R : Set V) (x : V → Bool) : 0 < dirPairKernel v w p_vw R x := by
  refine Finset.prod_pos fun u _ ↦ ?_
  by_cases huw : u = w
  · subst u; have h0 := (margLeft_pos hpos (x v)).ne'
    simp only [dirPairFactor, ↓reduceIte, h0]; exact div_pos (hpos _) (margLeft_pos hpos _)
  · by_cases huv : u = v
    · subst u; simp only [dirPairFactor, huw, ↓reduceIte]; exact margLeft_pos hpos _
    · simp [dirPairFactor, huw, huv]

private lemma dirPairKernel_split {v w : V} (p_vw : Bool × Bool → ℝ) {S : Set V} {u₀ : V}
    (hu₀ : u₀ ∈ S) :
    dirPairKernel v w p_vw S =
      fun y ↦ dirPairFactor v w p_vw u₀ y * dirPairKernel v w p_vw (S \ {u₀}) y := by
  classical ext y; rw [dirPairKernel, dirPairKernel, setFinset_sdiff_singleton,
    ← Finset.mul_prod_erase _ _ (mem_setFinset.mpr hu₀)]

private lemma cylinderMarginal_dirPairKernel_strip_w {v w : V} (hne : v ≠ w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) {S B : Set V} (hwS : w ∈ S) (hwnB : w ∉ B)
    (hvB : v ∈ insert w B) (z : V → Bool) :
    cylinderMarginal (dirPairKernel v w p_vw S) B z =
      cylinderMarginal (dirPairKernel v w p_vw (S \ {w})) (insert w B) z := by
  classical
  rw [dirPairKernel_split p_vw hwS]
  exact cylinderMarginal_mul_eq_insert_of_sum_one hwnB
    (dependsOn_dirPairFactor (Set.mem_insert _ _) fun _ ↦ hvB)
    (dependsOn_dirPairKernel_sdiff fun hw ↦ False.elim ((Set.mem_sdiff_singleton.mp hw).2 rfl))
    (sum_dirPairFactor hne hp w) z

private lemma dirPairKernel_eq_of_mem_mem {v w : V} (hne : v ≠ w) {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) {R : Set V} (hvR : v ∈ R) (hwR : w ∈ R) (x : V → Bool) :
    dirPairKernel v w p_vw R x =
      p_vw (x v, x w) * (1 / 2 : ℝ) ^ ((setFinset R).card - 2) := by
  classical
  have hw_mem : w ∈ setFinset R := mem_setFinset.mpr hwR
  have hv_mem : v ∈ (setFinset R).erase w := Finset.mem_erase.mpr ⟨hne, mem_setFinset.mpr hvR⟩
  rw [dirPairKernel, ← Finset.mul_prod_erase _ _ hw_mem, ← Finset.mul_prod_erase _ _ hv_mem]
  have hrest : ∏ u ∈ ((setFinset R).erase w).erase v, dirPairFactor v w p_vw u x =
      (1 / 2 : ℝ) ^ ((setFinset R).card - 2) := by
    have hcongr : ∏ u ∈ ((setFinset R).erase w).erase v, dirPairFactor v w p_vw u x =
        ∏ _ ∈ ((setFinset R).erase w).erase v, (1 / 2 : ℝ) :=
      Finset.prod_congr rfl fun u hu ↦ by
        simp [dirPairFactor, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
          (Finset.mem_erase.mp hu).1]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hv_mem,
      Finset.card_erase_of_mem hw_mem]
    have h1 := Finset.card_pos.mpr ⟨v, hv_mem⟩
    have h2 := Finset.card_erase_lt_of_mem hw_mem
    have heq_sub : (setFinset R).card - 1 - 1 = (setFinset R).card - 2 := by omega
    rw [heq_sub]
  rw [hrest]; simp only [dirPairFactor, ↓reduceIte, hne]
  by_cases h0 : margLeft p_vw (x v) = 0
  · have hpt := hp.nonneg (x v, true); have hpf := hp.nonneg (x v, false)
    have hpx : p_vw (x v, x w) = 0 := by cases x w <;> dsimp [margLeft] at h0 <;> linarith
    simp [h0, hpx]
  · simp only [h0, ↓reduceIte]; field_simp [h0]

private lemma dirPairKernel_univ {v w : V} (hne : v ≠ w) {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) : dirPairKernel v w p_vw Set.univ = indepPairDist v w p_vw := by
  ext x; rw [dirPairKernel_eq_of_mem_mem hne hp trivial trivial x]; simp [indepPairDist_apply]

private lemma cylinderMarginal_dirPairKernel_compl {v w : V} (hne : v ≠ w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) (R : Set V) (x : V → Bool) :
    cylinderMarginal (dirPairKernel v w p_vw R) Rᶜ x = 1 := by
  classical
  have hno_w : ∀ {T : Set V}, w ∉ T → ∀ z, cylinderMarginal (dirPairKernel v w p_vw T) Tᶜ z = 1 :=
    fun {T} hnw z ↦ by
      let ν : V → Bool → ℝ := fun u b ↦ if u = v then margLeft p_vw b else 1 / 2
      have hν (u : V) : IsProbDist (ν u) := by
        by_cases huv : u = v
        · subst u
          exact ⟨fun _ ↦ by simp only [ν, ↓reduceIte]; exact add_nonneg (hp.nonneg _) (hp.nonneg _),
            by simpa [ν] using sum_margLeft hp⟩
        · exact ⟨fun _ ↦ by simp [ν, huv], by simp [ν, huv]⟩
      have heq : dirPairKernel v w p_vw T = subsetProdKernel ν T := by
        ext y; simp only [dirPairKernel, subsetProdKernel]
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have huw : u ≠ w := fun h ↦ hnw (by simpa [h] using mem_setFinset.mp hu)
        by_cases huv : u = v
        · subst u; simp [dirPairFactor, ν, hne]
        · simp [dirPairFactor, ν, huw, huv]
      rw [heq]; exact cylinderMarginal_subsetProdKernel_compl hν T z
  by_cases hwR : w ∈ R
  · have hins_compl : insert w Rᶜ = (R \ {w})ᶜ := by ext u; by_cases hu : u = w <;> simp [hu]
    by_cases hvR : v ∈ R
    · rw [cylinderMarginal_split_notMem _ (notMem_compl_iff.mpr hvR) x]
      have hins_v (b : Bool) :
          cylinderMarginal (dirPairKernel v w p_vw R) (insert v Rᶜ) (Function.update x v b) =
            margLeft p_vw b := by
        have hins_R' : insert v (R \ {w})ᶜ = ((R \ {w}) \ {v})ᶜ := by
          ext u; by_cases huv : u = v <;> by_cases huw : u = w <;> simp [huv, huw]
        rw [cylinderMarginal_dirPairKernel_strip_w hne hp hwR (by simp [hne.symm, hwR])
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), Set.insert_comm, hins_compl,
          dirPairKernel_split p_vw (S := R \ {w}) ⟨hvR, hne⟩,
          cylinderMarginal_mul_left_of_dependsOn
            (dependsOn_dirPairFactor (Set.mem_insert _ _) fun hvw ↦ absurd hvw hne),
          hins_R', hno_w (by simp) _, mul_one]
        simp [dirPairFactor, hne]
      simp_rw [hins_v]; exact sum_margLeft hp
    · rw [cylinderMarginal_dirPairKernel_strip_w hne hp hwR (notMem_compl_iff.mpr hwR)
        (Set.mem_insert_of_mem _ hvR) x, hins_compl, hno_w (by simp) x]
  · exact hno_w hwR x

private lemma dirPairKernel_isCADMGKernel {v w : V} (hne : v ≠ w) {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) (R : Set V) : IsCADMGKernel R (dirPairKernel v w p_vw R) :=
  isCADMGKernel_iff.mpr ⟨fun x ↦ Finset.prod_nonneg fun u _ ↦ dirPairFactor_nonneg hp u x,
    cylinderMarginal_dirPairKernel_compl hne hp R⟩

/-- For `v ≠ w` and `IsProbDist p_vw`, `indepPairDist v w p_vw` is a probability distribution. -/
theorem isProbDist_indepPairDist [Fintype (V → Bool)] {v w : V} (hne : v ≠ w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) :
    IsProbDist (indepPairDist v w p_vw) := by
  have _ : Nonempty (V → Bool) := ⟨fun _ ↦ false⟩
  rw [← isCADMGKernel_univ_iff, ← dirPairKernel_univ hne hp]
  exact dirPairKernel_isCADMGKernel hne hp Set.univ

/-- If `p_vw` is strictly positive, then `indepPairDist v w p_vw` is strictly positive. -/
theorem indepPairDist_pos (v w : V) {p_vw : Bool × Bool → ℝ} (hpos : ∀ b, 0 < p_vw b)
    (x : V → Bool) : 0 < indepPairDist v w p_vw x := mul_pos (hpos _) (by positivity)

/-- Strictly positive correlated binary bivariate distribution (`3 / 8` equal, `1 / 8` unequal). -/
noncomputable def correlatedBoolPairDist (b : Bool × Bool) : ℝ :=
  if b.1 = b.2 then 3 / 8 else 1 / 8

theorem correlatedBoolPairDist_def :
    correlatedBoolPairDist = fun b : Bool × Bool ↦ if b.1 = b.2 then (3 / 8 : ℝ) else 1 / 8 := by
  rfl

@[simp, grind =] theorem correlatedBoolPairDist_apply (b : Bool × Bool) :
    correlatedBoolPairDist b = if b.1 = b.2 then 3 / 8 else 1 / 8 := by rfl

/-- `correlatedBoolPairDist` is a probability distribution on `Bool × Bool`. -/
theorem isProbDist_correlatedBoolPairDist : IsProbDist correlatedBoolPairDist := by
  refine ⟨fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> norm_num [correlatedBoolPairDist], ?_⟩
  simp [Fintype.sum_prod_type, correlatedBoolPairDist]; norm_num

/-- `correlatedBoolPairDist` is strictly positive on every pair in `Bool × Bool`. -/
theorem correlatedBoolPairDist_pos (b : Bool × Bool) : 0 < correlatedBoolPairDist b := by
  rcases b with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> norm_num [correlatedBoolPairDist]

end FinitePairKernels

end PairDistributions

namespace MixedGraph

section PairwiseConstraintsBase
variable {V : Type*}

private lemma induce_dir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).dir.Adj x y ↔ G.dir.Adj x.val y.val := by rw [dir_induce, Digraph.induce_adj]

private lemma induce_bidir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).bidir.Adj x y ↔ G.bidir.Adj x.val y.val := by rw [bidir_induce]; rfl

private lemma walk_fixSet_compl_to_induce {G : MixedGraph V} {S : Set V} {a b : V} (ha : a ∈ S)
    (p : (G.fixSet Sᶜ).bidir.Walk a b) :
    ∃ hb : b ∈ S, (G.induce S).bidir.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, .refl _⟩
  | @cons a c _ hadj _ ih =>
    have hadj_c := (G.bidir_fixSet_adj Sᶜ a c).mp hadj
    obtain ⟨hb, hrest⟩ := ih (notMem_compl_iff.mp hadj_c.2.1)
    exact ⟨hb, (induce_bidir_adj.mpr hadj_c.2.2).reachable.trans hrest⟩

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

end PairwiseConstraintsBase

section PairwiseConstraints
variable {V : Type*} [Fintype V]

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

/-- Pairwise nested Markov constraint between distinct vertices `v` and `w` in `G`. -/
def HasNestedConstraint (G : MixedGraph V) (v w : V) : Prop :=
  v ≠ w ∧ ∃ p_vw : Bool × Bool → ℝ,
    IsProbDist p_vw ∧ (∀ b, 0 < p_vw b) ∧ ¬ G.IsNestedMarkov (indepPairDist v w p_vw)

theorem hasNestedConstraint_def (G : MixedGraph V) (v w : V) :
    G.HasNestedConstraint v w =
      (v ≠ w ∧ ∃ p_vw : Bool × Bool → ℝ,
        IsProbDist p_vw ∧ (∀ b, 0 < p_vw b) ∧ ¬ G.IsNestedMarkov (indepPairDist v w p_vw)) := by
  rfl

@[grind =] theorem hasNestedConstraint_iff {G : MixedGraph V} {v w : V} :
    G.HasNestedConstraint v w ↔
      v ≠ w ∧ ∃ p_vw : Bool × Bool → ℝ,
        IsProbDist p_vw ∧ (∀ b, 0 < p_vw b) ∧ ¬ G.IsNestedMarkov (indepPairDist v w p_vw) := by
  rfl

theorem HasNestedConstraint.ne {G : MixedGraph V} {v w : V} (h : G.HasNestedConstraint v w) :
    v ≠ w := h.1

@[simp] theorem not_hasNestedConstraint_self (G : MixedGraph V) (v : V) :
    ¬ G.HasNestedConstraint v v := fun h ↦ h.1 rfl

/-- Symmetry of pairwise nested Markov constraints. -/
@[symm] theorem HasNestedConstraint.symm {G : MixedGraph V} {v w : V}
    (h : G.HasNestedConstraint v w) : G.HasNestedConstraint w v := by
  obtain ⟨hne, p_vw, hp, hpos, hnot⟩ := h
  refine ⟨hne.symm, p_vw ∘ Prod.swap, hp.comp_equiv (Equiv.prodComm Bool Bool),
    fun b ↦ hpos b.swap, ?_⟩
  rwa [indepPairDist_swap]

theorem hasNestedConstraint_comm {G : MixedGraph V} {v w : V} :
    G.HasNestedConstraint v w ↔ G.HasNestedConstraint w v :=
  ⟨HasNestedConstraint.symm, HasNestedConstraint.symm⟩

private lemma dirPairKernel_swap_of_mem_mem {v w : V} (hne : v ≠ w) {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) {R : Set V} (hvR : v ∈ R) (hwR : w ∈ R) :
    dirPairKernel w v (p_vw ∘ Prod.swap) R = dirPairKernel v w p_vw R := by
  ext x
  rw [dirPairKernel_eq_of_mem_mem hne.symm (p_vw := p_vw ∘ Prod.swap)
      (hp.comp_equiv (Equiv.prodComm Bool Bool)) hwR hvR x,
    dirPairKernel_eq_of_mem_mem hne hp hvR hwR x]; rfl

private lemma dirPairKernel_fix_step {G : MixedGraph V} {v w : V} (hne : v ≠ w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) {S : Set V} {r : V} (hrS : r ∈ S)
    (hcond : (r = w ∧ v ∈ (G.fixSet Sᶜ).markovBlanket r) ∨
      (r = v ∧ (w ∉ S ∨ w ∉ (G.fixSet Sᶜ).markovBlanket r)) ∨ (r ≠ v ∧ r ≠ w))
    (x : V → Bool) :
    dirPairKernel v w p_vw (S \ {r}) x *
        cylinderMarginal (dirPairKernel v w p_vw S)
          (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
      dirPairKernel v w p_vw S x *
        cylinderMarginal (dirPairKernel v w p_vw S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x := by
  classical
  let M := (G.fixSet Sᶜ).markovBlanket r
  let A := Sᶜ ∪ M
  have hrnA : r ∉ A := fun h ↦
    h.elim (fun hc ↦ hc hrS) ((G.fixSet Sᶜ).notMem_markovBlanket_self r)
  have hA_ins : Sᶜ ∪ insert r M = insert r A := by ext u; simp [A]
  rcases hcond with ⟨hrw, hvM⟩ | ⟨hrv, hvw_case⟩ | ⟨hrv, hrw⟩
  · subst r; rw [hA_ins, dirPairKernel_split p_vw hrS]
    exact mul_cylinderMarginal_insert_eq hrnA
      (dependsOn_dirPairFactor (Set.mem_insert _ _) fun _ ↦ Set.mem_insert_of_mem _ (.inr hvM))
      (dependsOn_dirPairKernel_sdiff fun hw ↦ False.elim ((Set.mem_sdiff_singleton.mp hw).2 rfl))
      (sum_dirPairFactor hne hp w) x
  · subst r
    by_cases hwS : w ∈ S
    · have hwnM : w ∉ M := hvw_case.resolve_left (not_not.mpr hwS)
      have hstrip (z : V → Bool) := cylinderMarginal_dirPairKernel_strip_w hne hp hwS
        (B := insert v A) (by simp [A, hne.symm, hwS, hwnM])
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) z
      have h2 : cylinderMarginal (dirPairKernel v w p_vw S) A x =
          cylinderMarginal (dirPairKernel v w p_vw (S \ {w})) (insert w A) x := by
        rw [cylinderMarginal_split_notMem _ hrnA x]; simp_rw [hstrip]
        rw [Set.insert_comm w v A, ← cylinderMarginal_split_notMem _ (by simp [hrnA, hne]) x]
      have hcomm_diff : (S \ {w}) \ {v} = (S \ {v}) \ {w} := by ext u; simp [and_right_comm]
      have hid := mul_cylinderMarginal_insert_eq
        (φ := dirPairFactor v w p_vw v) (g := dirPairKernel v w p_vw ((S \ {w}) \ {v}))
        (A := insert w A) (by simp [hne, hrnA])
        (dependsOn_dirPairFactor (Set.mem_insert _ _) fun hvw ↦ absurd hvw hne)
        (dependsOn_dirPairKernel_sdiff (v := v) (w := w) (p_vw := p_vw) (T := S \ {w}) fun hw ↦
          False.elim ((Set.mem_sdiff_singleton.mp (Set.mem_sdiff_singleton.mp hw).1).2 rfl))
        (sum_dirPairFactor hne hp v) x
      rw [hA_ins, hstrip x, h2, Set.insert_comm w v A,
        dirPairKernel_split p_vw (S := S \ {w}) ⟨hrS, hne⟩]
      calc dirPairKernel v w p_vw (S \ {v}) x *
            cylinderMarginal (fun y ↦ dirPairFactor v w p_vw v y *
              dirPairKernel v w p_vw ((S \ {w}) \ {v}) y) (insert v (insert w A)) x
          = (dirPairFactor v w p_vw w x * dirPairKernel v w p_vw ((S \ {w}) \ {v}) x) *
              cylinderMarginal (fun y ↦ dirPairFactor v w p_vw v y *
                dirPairKernel v w p_vw ((S \ {w}) \ {v}) y) (insert v (insert w A)) x := by
            rw [congrFun (dirPairKernel_split p_vw (S := S \ {v}) ⟨hwS, hne.symm⟩) x,
              hcomm_diff]
        _ = dirPairFactor v w p_vw w x * (dirPairKernel v w p_vw ((S \ {w}) \ {v}) x *
              cylinderMarginal (fun y ↦ dirPairFactor v w p_vw v y *
                dirPairKernel v w p_vw ((S \ {w}) \ {v}) y) (insert v (insert w A)) x) := by ring
        _ = dirPairFactor v w p_vw w x * ((dirPairFactor v w p_vw v x *
              dirPairKernel v w p_vw ((S \ {w}) \ {v}) x) *
              cylinderMarginal (fun y ↦ dirPairFactor v w p_vw v y *
                dirPairKernel v w p_vw ((S \ {w}) \ {v}) y) (insert w A) x) := by rw [hid]
        _ = (dirPairFactor v w p_vw w x * (dirPairFactor v w p_vw v x *
              dirPairKernel v w p_vw ((S \ {w}) \ {v}) x)) *
              cylinderMarginal (fun y ↦ dirPairFactor v w p_vw v y *
                dirPairKernel v w p_vw ((S \ {w}) \ {v}) y) (insert w A) x := by ring
        _ = dirPairKernel v w p_vw S x *
              cylinderMarginal (fun y ↦ dirPairFactor v w p_vw v y *
                dirPairKernel v w p_vw ((S \ {w}) \ {v}) y) (insert w A) x := by
            rw [← congrFun (dirPairKernel_split p_vw (S := S \ {w}) ⟨hrS, hne⟩) x,
              ← congrFun (dirPairKernel_split p_vw hwS) x]
    · rw [hA_ins, dirPairKernel_split p_vw hrS]
      exact mul_cylinderMarginal_insert_eq hrnA
        (dependsOn_dirPairFactor (Set.mem_insert _ _) fun hvw ↦ absurd hvw hne)
        (dependsOn_dirPairKernel_sdiff fun hw ↦ False.elim (hwS (Set.mem_sdiff_singleton.mp hw).1))
        (sum_dirPairFactor hne hp v) x
  · rw [hA_ins, dirPairKernel_split p_vw hrS]
    exact mul_cylinderMarginal_insert_eq hrnA
      (dependsOn_dirPairFactor (Set.mem_insert _ _) fun h ↦ False.elim (hrw h))
      (dependsOn_dirPairKernel_sdiff fun _ ↦ hrv.symm) (sum_dirPairFactor hne hp r) x

private lemma isNestedMarkov_indepPairDist_of_dir_adj {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hdir : G.dir.Adj v w) {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) :
    G.IsNestedMarkov (indepPairDist v w p_vw) := by
  classical
  have hne : v ≠ w := hG.isLoopless_dir.ne_of_adj hdir
  refine isNestedMarkov_iff.mpr ⟨⟨fun _ ↦ false⟩, dirPairKernel v w p_vw,
    dirPairKernel_univ hne hp, fun R _ ↦ ⟨dirPairKernel_isCADMGKernel hne hp R,
      dependsOn_dirPairKernel (fun _ hu ↦ .inl hu)
        fun hw ↦ .inr (mem_parentSet_iff.mpr ⟨w, hw, hdir⟩)⟩, ?_,
    fun R _ x ↦ G.prod_inducedDistricts_setFinset R fun u ↦ dirPairFactor v w p_vw u x⟩
  intro S _ r hr x; refine dirPairKernel_fix_step hne hp hr.mem ?_ x
  by_cases hrw : r = w
  · subst r; refine .inl ⟨rfl, mem_markovBlanket_iff.mpr
      ⟨.inr (mem_parentSet_iff.mpr ⟨w, (G.fixSet Sᶜ).self_mem_district w, ?_⟩), hne⟩⟩
    rw [dir_fixSet, Digraph.deleteInEdges_adj]; exact ⟨notMem_compl_iff.mpr hr.mem, hdir⟩
  · by_cases hrv : r = v
    · subst r; refine .inr (.inl ⟨rfl, ?_⟩)
      by_cases hwS : w ∈ S
      · refine .inr fun hmb ↦ ?_
        rcases (mem_markovBlanket_iff.mp hmb).1 with hwD | hwP
        · rcases mem_district_iff.mp hwD with ⟨p⟩
          obtain ⟨_, hbiS⟩ := walk_fixSet_compl_to_induce hr.mem p
          exact hne ((G.isFixableIn_iff_forall_of_mem hr.mem).mp hr w hwS hbiS
            (.single ((induce_dir_adj (x := ⟨v, hr.mem⟩) (y := ⟨w, hwS⟩)).mpr hdir))).symm
        · obtain ⟨z, hzD, hwz⟩ := mem_parentSet_iff.mp hwP
          rw [dir_fixSet, Digraph.deleteInEdges_adj] at hwz
          rcases mem_district_iff.mp hzD with ⟨p⟩
          obtain ⟨hzS, hbiS⟩ := walk_fixSet_compl_to_induce hr.mem p
          have hzv : z = v := (G.isFixableIn_iff_forall_of_mem hr.mem).mp hr z hzS hbiS
            (.head ((induce_dir_adj (x := ⟨v, hr.mem⟩) (y := ⟨w, hwS⟩)).mpr hdir)
              (.single ((induce_dir_adj (x := ⟨w, hwS⟩) (y := ⟨z, hzS⟩)).mpr hwz.2)))
          rw [hzv] at hwz
          exact hG.isAcyclic_dir.not_transGen_self v (.head hdir (.single hwz.2))
      · exact .inl hwS
    · exact .inr (.inr ⟨hrv, hrw⟩)

private noncomputable def bidirPairKernel (v w : V) (p_vw : Bool × Bool → ℝ) (R : Set V)
    (x : V → Bool) : ℝ := by
  classical exact if v ∈ R ∨ w ∉ R then dirPairKernel v w p_vw R x
    else dirPairKernel w v (p_vw ∘ Prod.swap) R x

private lemma bidirPairKernel_of_left {v w : V} {p_vw : Bool × Bool → ℝ} {R : Set V}
    (h : v ∈ R ∨ w ∉ R) : bidirPairKernel v w p_vw R = dirPairKernel v w p_vw R := by
  ext x; classical simp [bidirPairKernel, h]

private lemma bidirPairKernel_swap {v w : V} (hne : v ≠ w) {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) (R : Set V) :
    bidirPairKernel w v (p_vw ∘ Prod.swap) R = bidirPairKernel v w p_vw R := by
  classical ext x; by_cases hv : v ∈ R <;> by_cases hw : w ∈ R
  · rw [congrFun (bidirPairKernel_of_left (.inl hw)) x,
      congrFun (bidirPairKernel_of_left (.inl hv)) x, dirPairKernel_swap_of_mem_mem hne hp hv hw]
  · have hss : (p_vw ∘ Prod.swap) ∘ Prod.swap = p_vw := by ext ⟨_, _⟩; rfl
    simp [bidirPairKernel, hv, hw, hss]
  · simp [bidirPairKernel, hv, hw]
  · rw [congrFun (bidirPairKernel_of_left (.inr hv)) x,
      congrFun (bidirPairKernel_of_left (.inr hw)) x]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have huv : u ≠ v := fun h ↦ hv (by simpa [h] using mem_setFinset.mp hu)
    have huw : u ≠ w := fun h ↦ hw (by simpa [h] using mem_setFinset.mp hu)
    simp [dirPairFactor, huv, huw]

private lemma isNestedMarkov_indepPairDist_of_bidir_adj {G : MixedGraph V} {v w : V}
    (hbi : G.bidir.Adj v w) {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) :
    G.IsNestedMarkov (indepPairDist v w p_vw) := by
  classical
  have hne : v ≠ w := hbi.ne
  have hp_sw : IsProbDist (p_vw ∘ Prod.swap) := hp.comp_equiv (Equiv.prodComm Bool Bool)
  refine isNestedMarkov_iff.mpr ⟨⟨fun _ ↦ false⟩, bidirPairKernel v w p_vw,
    (bidirPairKernel_of_left (.inl trivial)).trans (dirPairKernel_univ hne hp), ?_, ?_, ?_⟩
  · intro R _; by_cases hvw : v ∈ R ∨ w ∉ R
    · rw [bidirPairKernel_of_left hvw]
      exact ⟨dirPairKernel_isCADMGKernel hne hp R, dependsOn_dirPairKernel (fun _ hu ↦ .inl hu)
        fun hw ↦ .inl (hvw.resolve_right (not_not.mpr hw))⟩
    · push Not at hvw; rw [← bidirPairKernel_swap hne hp R, bidirPairKernel_of_left (.inl hvw.2)]
      exact ⟨dirPairKernel_isCADMGKernel hne.symm hp_sw R,
        dependsOn_dirPairKernel (fun _ hu ↦ .inl hu) fun hv ↦ False.elim (hvw.1 hv)⟩
  · intro S _ r hr x
    have hfix_bi {a b : V} (hab : G.bidir.Adj a b) {p' : Bool × Bool → ℝ} (hp' : IsProbDist p')
        (hcase : b ∉ S ∨ (a ∈ S ∧ r ≠ a)) :
        bidirPairKernel a b p' (S \ {r}) x *
            cylinderMarginal (bidirPairKernel a b p' S)
              (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
          bidirPairKernel a b p' S x *
            cylinderMarginal (bidirPairKernel a b p' S)
              (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x := by
      have hS_l : a ∈ S ∨ b ∉ S := hcase.elim .inr fun h ↦ .inl h.1
      have hSr_l : a ∈ S \ {r} ∨ b ∉ S \ {r} := hcase.elim
        (fun hnb ↦ .inr fun h ↦ hnb (Set.mem_sdiff_singleton.mp h).1)
        fun ⟨ha, hra⟩ ↦ .inl (Set.mem_sdiff_singleton.mpr ⟨ha, hra.symm⟩)
      rw [bidirPairKernel_of_left hS_l, bidirPairKernel_of_left hSr_l]
      refine dirPairKernel_fix_step hab.ne hp' hr.mem ?_ x
      by_cases hrb : r = b
      · subst r; have haS : a ∈ S := (hcase.resolve_left (not_not.mpr hr.mem)).1
        exact .inl ⟨rfl, (G.fixSet Sᶜ).siblings_subset_markovBlanket b (mem_siblings_iff.mpr
          ((G.bidir_fixSet_adj Sᶜ b a).mpr
            ⟨notMem_compl_iff.mpr hr.mem, notMem_compl_iff.mpr haS, hab.symm⟩))⟩
      · by_cases hra : r = a
        · exact .inr (.inl ⟨hra, .inl (hcase.resolve_right fun h ↦ h.2 hra)⟩)
        · exact .inr (.inr ⟨hra, hrb⟩)
    by_cases hwS : w ∈ S
    · by_cases hvS : v ∈ S
      · by_cases hrv : r = v
        · rw [← bidirPairKernel_swap hne hp S, ← bidirPairKernel_swap hne hp (S \ {r})]
          exact hfix_bi hbi.symm hp_sw (.inr ⟨hwS, hrv ▸ hne⟩)
        · exact hfix_bi hbi hp (.inr ⟨hvS, hrv⟩)
      · rw [← bidirPairKernel_swap hne hp S, ← bidirPairKernel_swap hne hp (S \ {r})]
        exact hfix_bi hbi.symm hp_sw (.inl hvS)
    · exact hfix_bi hbi hp (.inl hwS)
  · intro R _ x
    have hdist_bi {a b : V} (hab : G.bidir.Adj a b) (p' : Bool × Bool → ℝ)
        (hcase : a ∈ R ∨ b ∉ R) :
        bidirPairKernel a b p' R x =
          ∏ D ∈ G.inducedDistricts R, bidirPairKernel a b p' D x := by
      rw [congrFun (bidirPairKernel_of_left hcase) x]
      have hcongr : ∏ D ∈ G.inducedDistricts R, bidirPairKernel a b p' D x =
          ∏ D ∈ G.inducedDistricts R, dirPairKernel a b p' D x :=
        Finset.prod_congr rfl fun D hD ↦ by
          have hcD : a ∈ D ∨ b ∉ D := by
            by_cases hbD : b ∈ D
            · have hbR : b ∈ R := (G.subset_of_mem_inducedDistricts hD).2 hbD
              have haR : a ∈ R := hcase.resolve_right (not_not.mpr hbR)
              obtain ⟨u, _, rfl⟩ := mem_inducedDistricts_iff.mp hD
              have hba : (G.fixSet Rᶜ).bidir.Adj b a := (G.bidir_fixSet_adj Rᶜ b a).mpr
                ⟨notMem_compl_iff.mpr hbR, notMem_compl_iff.mpr haR, hab.symm⟩
              exact .inl (mem_district_iff.mpr ((mem_district_iff.mp hbD).trans hba.reachable))
            · exact .inr hbD
          rw [congrFun (bidirPairKernel_of_left hcD) x]
      rw [hcongr]; exact G.prod_inducedDistricts_setFinset R fun u ↦ dirPairFactor a b p' u x
    by_cases hvw : v ∈ R ∨ w ∉ R
    · exact hdist_bi hbi p_vw hvw
    · push Not at hvw; rw [← congrFun (bidirPairKernel_swap hne hp R) x]
      have hcongr : ∏ D ∈ G.inducedDistricts R, bidirPairKernel v w p_vw D x =
          ∏ D ∈ G.inducedDistricts R, bidirPairKernel w v (p_vw ∘ Prod.swap) D x :=
        Finset.prod_congr rfl fun D _ ↦ by rw [bidirPairKernel_swap hne hp D]
      rw [hcongr]; exact hdist_bi hbi.symm (p_vw ∘ Prod.swap) (.inl hvw.2)

/-- Unconditional adjacency realization (standard Lean axioms): in any finite ADMG `G`, if `v` and
`w` are adjacent in `G`, then `G.IsNestedMarkov (indepPairDist v w p_vw)` holds for all `p_vw`. -/
theorem IsADMG.isNestedMarkov_indepPairDist_of_adj {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hadj : G.Adj v w) {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) :
    G.IsNestedMarkov (indepPairDist v w p_vw) := by
  rcases adj_iff.mp hadj with ⟨_, hdir | hrev | hbi⟩
  · exact isNestedMarkov_indepPairDist_of_dir_adj hG hdir hp
  · rw [← indepPairDist_swap]
    exact isNestedMarkov_indepPairDist_of_dir_adj hG hrev
      (hp.comp_equiv (Equiv.prodComm Bool Bool))
  · exact isNestedMarkov_indepPairDist_of_bidir_adj hbi hp

/-- No finite ADMG `G` imposes a pairwise nested Markov constraint between adjacent vertices. -/
theorem IsADMG.not_hasNestedConstraint_of_adj {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hadj : G.Adj v w) : ¬ G.HasNestedConstraint v w :=
  fun ⟨_, _, hp, _, hnot⟩ ↦ hnot (hG.isNestedMarkov_indepPairDist_of_adj hadj hp)

private lemma exists_reachable_no_fixable_eq_dirPairKernel {G : MixedGraph V} {v w : V}
    (hne : v ≠ w) {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) (hpos : ∀ b, 0 < p_vw b)
    {q : Set V → (V → Bool) → ℝ}
    (hstep : ∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : V → Bool,
      q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x)
    {B U₀ : Set V} (hU₀ : G.IsReachableSet U₀) (hBU₀ : B ⊆ U₀)
    (hB_disj : ∀ r ∈ U₀ \ B, r ≠ v ∧ r ≠ w) (hq₀ : q U₀ = dirPairKernel v w p_vw U₀) :
    ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
      (∀ r ∈ R \ B, ¬ G.IsFixableIn R r) ∧ q R = dirPairKernel v w p_vw R :=
  exists_reachable_subset_forall_not_isFixableIn hU₀ hBU₀ hq₀ fun {U r} hU _ hUU₀ hrUB hfix hqU ↦
    have heq1 := (G.eq_fixKernel_iff_of_pos U r (hqU ▸ dirPairKernel_pos hpos U)).mpr
      (hstep hU hfix)
    have heq2 := (G.eq_fixKernel_iff_of_pos U r (dirPairKernel_pos hpos U)).mpr
      (dirPairKernel_fix_step hne hp hrUB.1 (.inr (.inr (hB_disj r ⟨hUU₀ hrUB.1, hrUB.2⟩))))
    funext fun x ↦ (heq1 x).trans (hqU ▸ (heq2 x).symm)

private lemma indep_of_children_left_empty {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w) {p_vw : Bool × Bool → ℝ}
    (hp : IsProbDist p_vw) (hpos : ∀ b, 0 < p_vw b) {q : Set V → (V → Bool) → ℝ}
    (hkern : ∀ ⦃R : Set V⦄, G.IsReachableSet R →
      IsCADMGKernel R (q R) ∧ DependsOn (q R) (R ∪ G.parentSet R))
    (hstep : ∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃r : V⦄, G.IsFixableIn S r → ∀ x : V → Bool,
      q (S \ {r}) x * cylinderMarginal (q S) (Sᶜ ∪ insert r ((G.fixSet Sᶜ).markovBlanket r)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket r) x)
    {R : Set V} (hR : G.IsReachableSet R) (hvw : ({v, w} : Set V) ⊆ R)
    (hno : ∀ r ∈ R \ {v, w}, ¬ G.IsFixableIn R r) (hqR : q R = dirPairKernel v w p_vw R)
    (hch_v : (G.induce R).children ⟨v, hvw (by simp)⟩ = ∅) :
    ∀ b₁ b₂ : Bool,
      p_vw (b₁, b₂) = (p_vw (b₁, true) + p_vw (b₁, false)) *
        (p_vw (true, b₂) + p_vw (false, b₂)) := by
  classical
  have hvR : v ∈ R := hvw (by simp); have hwR : w ∈ R := hvw (by simp)
  obtain ⟨_, hdisj, _, _, _, _, _, hfix_w, hvcl, hnwpa⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  have hp_sw : IsProbDist (p_vw ∘ Prod.swap) := hp.comp_equiv (Equiv.prodComm Bool Bool)
  have hpos_sw : ∀ b, 0 < (p_vw ∘ Prod.swap) b := fun b ↦ hpos b.swap
  have hqR_sw : q R = dirPairKernel w v (p_vw ∘ Prod.swap) R :=
    hqR.trans (dirPairKernel_swap_of_mem_mem hne hp hvR hwR).symm
  have hvnM_w : v ∉ (G.fixSet Rᶜ).markovBlanket w := fun hmb ↦ by
    rcases (mem_markovBlanket_iff.mp hmb).1 with hvD | hvP
    · rcases mem_district_iff.mp hvD with ⟨p⟩
      obtain ⟨_, hbiR⟩ := walk_fixSet_compl_to_induce hwR p
      exact Set.disjoint_left.mp hdisj ((G.induce R).self_mem_district ⟨v, hvR⟩)
        (mem_district_iff.mpr hbiR)
    · obtain ⟨z, _, hvz⟩ := mem_parentSet_iff.mp hvP
      rw [dir_fixSet, Digraph.deleteInEdges_adj] at hvz
      exact Set.eq_empty_iff_forall_notMem.mp hch_v ⟨z, notMem_compl_iff.mp hvz.1⟩
        (mem_children_iff.mpr (induce_dir_adj.mpr hvz.2))
  have heq1 := (G.eq_fixKernel_iff_of_pos R w (hqR_sw ▸ dirPairKernel_pos hpos_sw R)).mpr
    (hstep hR hfix_w)
  have heq2 := (G.eq_fixKernel_iff_of_pos R w (dirPairKernel_pos hpos_sw R)).mpr
    (dirPairKernel_fix_step hne.symm hp_sw hwR (.inr (.inl ⟨rfl, .inr hvnM_w⟩)))
  have hq_Rw : q (R \ {w}) = dirPairKernel w v (p_vw ∘ Prod.swap) (R \ {w}) :=
    funext fun x ↦ (heq1 x).trans (hqR_sw ▸ (heq2 x).symm)
  obtain ⟨C, hC_reach, hvC, _, hnoC, hqC⟩ :=
    exists_reachable_no_fixable_eq_dirPairKernel (B := {v}) hne.symm hp_sw hpos_sw hstep
      (hR.sdiff_singleton hfix_w) (Set.singleton_subset_iff.mpr ⟨hvR, hne⟩)
      (fun r hr ↦ ⟨(Set.mem_sdiff_singleton.mp hr.1).2, (Set.mem_sdiff_singleton.mp hr).2⟩) hq_Rw
  have hC_eq : C = G.vertexClosure v :=
    hG.eq_vertexClosure_of_forall_not_isFixableIn hC_reach (hvC rfl) hnoC
  subst hC_eq
  have hwn_supp : w ∉ G.vertexClosure v ∪ G.parentSet (G.vertexClosure v) :=
    fun h ↦ h.elim (fun hwcl ↦ (Set.mem_sdiff_singleton.mp (hvcl hwcl)).2 rfl) hnwpa
  intro b₁ b₂
  let x_b (b : Bool) : V → Bool := fun u ↦ if u = v then b₁ else if u = w then b else false
  have heq_tf : q (G.vertexClosure v) (x_b true) = q (G.vertexClosure v) (x_b false) :=
    (hkern hC_reach).2 fun u hu ↦ by
      have huw : u ≠ w := fun h ↦ hwn_supp (h ▸ hu)
      by_cases huv : u = v <;> simp [x_b, huv, huw]
  have heval (b : Bool) :
      dirPairKernel w v (p_vw ∘ Prod.swap) (G.vertexClosure v) (x_b b) =
        (p_vw (b₁, b) / margRight p_vw b) *
          (1 / 2 : ℝ) ^ ((setFinset (G.vertexClosure v)).card - 1) := by
    have hvF : v ∈ setFinset (G.vertexClosure v) := mem_setFinset.mpr (G.self_mem_vertexClosure v)
    rw [dirPairKernel, ← Finset.mul_prod_erase _ _ hvF]
    have hrest : ∏ u ∈ (setFinset (G.vertexClosure v)).erase v,
        dirPairFactor w v (p_vw ∘ Prod.swap) u (x_b b) =
        (1 / 2 : ℝ) ^ ((setFinset (G.vertexClosure v)).card - 1) := by
      have hcongr : ∏ u ∈ (setFinset (G.vertexClosure v)).erase v,
          dirPairFactor w v (p_vw ∘ Prod.swap) u (x_b b) =
          ∏ _ ∈ (setFinset (G.vertexClosure v)).erase v, (1 / 2 : ℝ) :=
        Finset.prod_congr rfl fun u hu ↦ by
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          have huw : u ≠ w := (Set.mem_sdiff_singleton.mp
            (hvcl (mem_setFinset.mp (Finset.mem_erase.mp hu).2))).2
          simp [dirPairFactor, huv, huw]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hvF]
    have hm0 : margLeft (p_vw ∘ Prod.swap) b ≠ 0 := (margRight_pos hpos b).ne'
    rw [hrest]
    simp only [dirPairFactor, x_b, ↓reduceIte, hne.symm, hm0, Function.comp_apply,
      Prod.swap_prod_mk]
    rfl
  rw [hqC, heval true, heval false] at heq_tf
  have hpow_ne : ((1 / 2 : ℝ) ^ ((setFinset (G.vertexClosure v)).card - 1)) ≠ 0 := by positivity
  have hdiv_eq : p_vw (b₁, true) / margRight p_vw true =
      p_vw (b₁, false) / margRight p_vw false := mul_right_cancel₀ hpow_ne heq_tf
  have hsumR : margRight p_vw true + margRight p_vw false = 1 := by
    simpa [Fintype.sum_bool] using sum_margRight hp
  rw [div_eq_div_iff (margRight_pos hpos true).ne' (margRight_pos hpos false).ne'] at hdiv_eq
  cases b₂
  · calc p_vw (b₁, false)
      _ = p_vw (b₁, false) * (margRight p_vw true + margRight p_vw false) := by rw [hsumR, mul_one]
      _ = (p_vw (b₁, true) + p_vw (b₁, false)) * (p_vw (true, false) + p_vw (false, false)) := by
          dsimp only [margRight] at hdiv_eq ⊢; linarith
  · calc p_vw (b₁, true)
      _ = p_vw (b₁, true) * (margRight p_vw true + margRight p_vw false) := by rw [hsumR, mul_one]
      _ = (p_vw (b₁, true) + p_vw (b₁, false)) * (p_vw (true, true) + p_vw (false, true)) := by
          dsimp only [margRight] at hdiv_eq ⊢; linarith

/-- Unconditional pairwise independence theorem (standard Lean axioms): if `v ≠ w` are not densely
connected in `G`, every strictly positive `p_vw` with `G.IsNestedMarkov (indepPairDist v w p_vw)`
factors as the product of its marginals. -/
theorem IsADMG.indep_of_not_denselyConnected {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) (hpos : ∀ b, 0 < p_vw b)
    (hnm : G.IsNestedMarkov (indepPairDist v w p_vw)) :
    ∀ b₁ b₂ : Bool,
      p_vw (b₁, b₂) = (p_vw (b₁, true) + p_vw (b₁, false)) *
        (p_vw (true, b₂) + p_vw (false, b₂)) := by
  obtain ⟨_, q, hq_univ, hkern, hstep, _⟩ := isNestedMarkov_iff.mp hnm
  obtain ⟨R, hR, hvw, _, hno, hqR⟩ :=
    exists_reachable_no_fixable_eq_dirPairKernel (B := {v, w}) hne hp hpos hstep
      G.isReachableSet_univ (Set.subset_univ _)
      (fun r hr ↦ ⟨fun h ↦ hr.2 (by simp [h]), fun h ↦ hr.2 (by simp [h])⟩)
      (hq_univ.trans (dirPairKernel_univ hne hp).symm)
  obtain ⟨_, _, _, _, _, hsink, _, _, _, _⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  rcases hsink with hch_v | hch_w
  · exact indep_of_children_left_empty hG hne hnd hp hpos hkern hstep hR hvw hno hqR hch_v
  · intro b₁ b₂
    have hp_sw : IsProbDist (p_vw ∘ Prod.swap) := hp.comp_equiv (Equiv.prodComm Bool Bool)
    have hpos_sw : ∀ b, 0 < (p_vw ∘ Prod.swap) b := fun b ↦ hpos b.swap
    have heq := indep_of_children_left_empty hG hne.symm (fun h ↦ hnd h.symm) hp_sw hpos_sw
      hkern hstep hR (Set.pair_comm v w ▸ hvw) (Set.pair_comm v w ▸ hno)
      (hqR.trans (dirPairKernel_swap_of_mem_mem hne hp (hvw (by simp)) (hvw (by simp))).symm)
      hch_w b₂ b₁
    dsimp only [Function.comp_apply, Prod.swap] at heq; linarith

/-- Soundness of pairwise nested constraints (standard Lean axioms): non-densely-connected `v ≠ w`
in `G` satisfy `G.HasNestedConstraint v w`, witnessed by `correlatedBoolPairDist`. -/
theorem IsADMG.hasNestedConstraint_of_not_denselyConnected {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w) : G.HasNestedConstraint v w := by
  refine ⟨hne, correlatedBoolPairDist, isProbDist_correlatedBoolPairDist,
    correlatedBoolPairDist_pos, fun hnm ↦ ?_⟩
  have hind := hG.indep_of_not_denselyConnected hne hnd
    isProbDist_correlatedBoolPairDist correlatedBoolPairDist_pos hnm true true
  norm_num [correlatedBoolPairDist] at hind

/-- Soundness of pairwise nested constraints via `aridProjection` (standard Lean axioms). -/
theorem IsADMG.hasNestedConstraint_of_not_aridProjection_adj {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hne : v ≠ w) (hnadj : ¬ G.aridProjection.Adj v w) : G.HasNestedConstraint v w :=
  hG.hasNestedConstraint_of_not_denselyConnected hne
    (mt G.aridProjection_adj_iff_denselyConnected.mpr hnadj)

/-- Unconditional graphical characterization on maximal ADMGs (standard Lean axioms). -/
theorem IsADMG.hasNestedConstraint_iff_not_adj_of_isArid_of_isMaximal {G : MixedGraph V}
    (hG : G.IsADMG) (_harid : G.IsArid) (hmax : G.IsMaximal) {v w : V} (hne : v ≠ w) :
    G.HasNestedConstraint v w ↔ ¬ G.Adj v w :=
  ⟨fun hc hadj ↦ hG.not_hasNestedConstraint_of_adj hadj hc,
    fun hnadj ↦ hG.hasNestedConstraint_of_not_denselyConnected hne
      (mt hmax.adj_iff_denselyConnected.mpr hnadj)⟩

/-- Unconditional graphical characterization on `G.aridProjection` (standard Lean axioms). -/
theorem IsADMG.hasNestedConstraint_aridProjection_iff {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hne : v ≠ w) :
    G.aridProjection.HasNestedConstraint v w ↔ ¬ G.aridProjection.Adj v w :=
  hG.aridProjection.hasNestedConstraint_iff_not_adj_of_isArid_of_isMaximal
    G.isArid_aridProjection G.isMaximal_aridProjection hne

/-- Strictly positive correlated binary distribution on `Fin 2 → Bool` (`3 / 8` vs `1 / 8`). -/
noncomputable def correlatedFinTwoDist (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then 3 / 8 else 1 / 8

theorem correlatedFinTwoDist_def :
    correlatedFinTwoDist = fun x : Fin 2 → Bool ↦ if x 0 = x 1 then (3 / 8 : ℝ) else 1 / 8 := by
  rfl

@[simp, grind =] theorem correlatedFinTwoDist_apply (x : Fin 2 → Bool) :
    correlatedFinTwoDist x = if x 0 = x 1 then 3 / 8 else 1 / 8 := by rfl

/-- Single-arc ADMG on `Fin 2` with sole directed edge `0 → 1` and empty bidirected graph. -/
def directedEdgeGraphFinTwo : MixedGraph (Fin 2) where
  directed := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  bidirected := ⊥

private lemma correlatedFinTwoDist_eq_indepPairDist :
    correlatedFinTwoDist = indepPairDist (0 : Fin 2) 1 correlatedBoolPairDist := by
  ext x; simp [correlatedFinTwoDist, indepPairDist_apply, correlatedBoolPairDist]

/-- Strict edge-separation witness on `Fin 2` (standard Lean axioms): `directedEdgeGraphFinTwo` is
an ADMG whose nested Markov model contains `correlatedFinTwoDist`, whereas the empty ADMG `⊥`
excludes `correlatedFinTwoDist`. -/
theorem directedEdgeGraphFinTwo_not_isNestedMarkov_bot :
    directedEdgeGraphFinTwo.IsADMG ∧
      directedEdgeGraphFinTwo.IsNestedMarkov correlatedFinTwoDist ∧
      ¬ (⊥ : MixedGraph (Fin 2)).IsNestedMarkov correlatedFinTwoDist := by
  have hadmg : directedEdgeGraphFinTwo.IsADMG := by
    rw [isADMG_iff, Digraph.isAcyclic_iff]
    intro v hvv
    have hlt : ∀ {a b : Fin 2}, TransGen directedEdgeGraphFinTwo.dir.Adj a b → a < b := fun h ↦ by
      induction h with
      | single hs => rcases hs with ⟨rfl, rfl⟩; decide
      | tail _ hs _ => rcases hs with ⟨rfl, rfl⟩; exact False.elim (by omega)
    exact lt_irrefl v (hlt hvv)
  have hnm : directedEdgeGraphFinTwo.IsNestedMarkov correlatedFinTwoDist := by
    rw [correlatedFinTwoDist_eq_indepPairDist]
    exact hadmg.isNestedMarkov_indepPairDist_of_adj (adj_iff.mpr ⟨by decide, .inl ⟨rfl, rfl⟩⟩)
      isProbDist_correlatedBoolPairDist
  have hnot_bot : ¬ (⊥ : MixedGraph (Fin 2)).IsNestedMarkov correlatedFinTwoDist := by
    intro hbot; rw [correlatedFinTwoDist_eq_indepPairDist] at hbot
    have hnd : ¬ (⊥ : MixedGraph (Fin 2)).DenselyConnected 0 1 := by
      rw [denselyConnected_iff]
      rintro ⟨_, hpa1 | hpa0 | hconn⟩
      · rw [vertexClosure_bot, parentSet_singleton, mem_parents_iff, dir_bot] at hpa1; exact hpa1
      · rw [vertexClosure_bot, parentSet_singleton, mem_parents_iff, dir_bot] at hpa0; exact hpa0
      · have h0 : (0 : Fin 2) ∈ (⊥ : MixedGraph (Fin 2)).closure {0, 1} :=
          (⊥ : MixedGraph (Fin 2)).subset_closure {0, 1} (by simp)
        have h1 : (1 : Fin 2) ∈ (⊥ : MixedGraph (Fin 2)).closure {0, 1} :=
          (⊥ : MixedGraph (Fin 2)).subset_closure {0, 1} (by simp)
        obtain ⟨w⟩ := (isBidirectedConnected_iff.mp hconn).2 h0 h1
        cases w with
        | @cons _ _ _ hadj' _ => simp at hadj'
    have hind := isADMG_bot.indep_of_not_denselyConnected (by decide) hnd
      isProbDist_correlatedBoolPairDist correlatedBoolPairDist_pos hbot true true
    norm_num [correlatedBoolPairDist] at hind
  exact ⟨hadmg, hnm, hnot_bot⟩

end PairwiseConstraints

end MixedGraph

end ProbabilityTheory
