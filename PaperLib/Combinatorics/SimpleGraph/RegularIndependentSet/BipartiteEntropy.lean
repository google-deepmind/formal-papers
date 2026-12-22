module

public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.HomomorphismPartition

import PaperLib.InformationTheory.Entropy.Polymatroid

/-!
# Galvin--Tetali Homomorphism Entropy Bounds on Regular Bipartite Graphs

This module proves the biweighted and single-weighted Galvin--Tetali graph homomorphism
partition-function bounds on $d$-regular bipartite graphs via Shannon entropy, Shearer's
polymatroid covering inequality, and two-stage Gibbs variational bounds.

## Main declarations

* `PaperLib.SimpleGraph.biweightedHomPartition_pow_le_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.biweightedHomPartition_le_rpow_completeBipartiteGraph`: biweighted
  Galvin--Tetali bound
  $Z^{\Lambda_1, \Lambda_2}(G, R)^{2d} \le Z^{\Lambda_1, \Lambda_2}(K_{d,d}, R)^{|V|}$.

## References

* J. Kahn, *An Entropy Approach to the Hard-Core Model on Bipartite Graphs*, Combinatorics,
  Probability and Computing (2001), `doi:10.1017/s0963548301004631`.
* D. Galvin and P. Tetali, *On weighted graph homomorphisms*, DIMACS Series in Discrete
  Mathematics and Theoretical Computer Science (2004), `doi:10.1090/dimacs/063/07`.
* Y. Zhao, *The Bipartite Swapping Trick on Graph Homomorphisms*, SIAM Journal on Discrete
  Mathematics (2011), `doi:10.1137/100800415`.
* Y. Zhao, *Extremal Regular Graphs: Independent Sets and Graph Homomorphisms*, American
  Mathematical Monthly (2017), `doi:10.4169/amer.math.monthly.124.9.827`.
* N. Alon, *Independent sets in regular graphs and sum-free subsets of finite groups*, Israel
  Journal of Mathematics (1991), `doi:10.1007/bf02772952`.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society (2012),
  `doi:10.1090/coll/060`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section EntropyEngine

private lemma sum_mul_log_div_le_zero {α : Type*} [Fintype α] {q r : α → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hr : ∀ a, 0 ≤ r a) (hsupp : ∀ a, q a ≠ 0 → r a ≠ 0)
    (hsum : ∑ a, r a ≤ ∑ a, q a) :
    ∑ a : α, q a * (Real.log (r a) - Real.log (q a)) ≤ 0 := by
  have hpt : ∀ a : α, q a * (Real.log (r a) - Real.log (q a)) ≤ r a - q a := fun a ↦ by
    by_cases hq0 : q a = 0
    · simp [hq0, hr a]
    · have hq_pos : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hq0)
      have hr0 : r a ≠ 0 := hsupp a hq0
      have hr_pos : 0 < r a := lt_of_le_of_ne (hr a) (Ne.symm hr0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hq_pos)
      rw [Real.log_div hr0 hq0] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have hdiv : q a * (r a / q a - 1) = r a - q a := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0]
      linarith
  have htot := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpt a
  rw [Finset.sum_sub_distrib] at htot
  linarith

private lemma gibbs_sum_le_log_sum {α : Type*} [Fintype α] {q w : α → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1) (hw : ∀ a, 0 ≤ w a)
    (hsupp : ∀ a, q a ≠ 0 → w a ≠ 0) (hZ : 0 < ∑ a, w a) :
    ∑ a : α, (Real.negMulLog (q a) + q a * Real.log (w a)) ≤ Real.log (∑ a, w a) := by
  set Z := ∑ a, w a
  let r : α → ℝ := fun a ↦ w a / Z
  have hr : ∀ a, 0 ≤ r a := fun a ↦ div_nonneg (hw a) hZ.le
  have hsupp_r : ∀ a, q a ≠ 0 → r a ≠ 0 := fun a hqa ↦ div_ne_zero (hsupp a hqa) hZ.ne'
  have hr_sum : ∑ a, r a = 1 := by
    dsimp only [r]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hkl := sum_mul_log_div_le_zero hq hr hsupp_r (by linarith)
  have hrew : ∑ a : α, q a * (Real.log (r a) - Real.log (q a)) =
      (∑ a : α, (Real.negMulLog (q a) + q a * Real.log (w a))) - Real.log Z := by
    have h1 : ∀ a : α, q a * (Real.log (r a) - Real.log (q a)) =
        (Real.negMulLog (q a) + q a * Real.log (w a)) - q a * Real.log Z := fun a ↦ by
      by_cases hqa : q a = 0
      · simp [hqa]
      · have hwa : w a ≠ 0 := hsupp a hqa
        dsimp only [r]
        rw [Real.log_div hwa hZ.ne', Real.negMulLog_def]
        ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
  linarith

private def coordTrunc {V W : Type*} [DecidableEq V] (w₀ : W) (S : Finset V) (f : V → W) :
    V → W :=
  fun v ↦ if v ∈ S then f v else w₀

private lemma coordTrunc_empty {V W : Type*} [DecidableEq V] (w₀ : W) (f : V → W) :
    coordTrunc w₀ ∅ f = fun _ ↦ w₀ := by funext v; simp [coordTrunc]

private lemma coordTrunc_univ {V W : Type*} [Fintype V] [DecidableEq V] (w₀ : W) (f : V → W) :
    coordTrunc w₀ Finset.univ f = f := by funext v; simp [coordTrunc]

private lemma coordTrunc_of_subset {V W : Type*} [DecidableEq V] (w₀ : W) {S T : Finset V}
    (hST : S ⊆ T) (f : V → W) :
    coordTrunc w₀ S (coordTrunc w₀ T f) = coordTrunc w₀ S f := by
  funext v
  dsimp only [coordTrunc]
  by_cases hv : v ∈ S
  · simp [hv, hST hv]
  · simp [hv]

private noncomputable def margProb {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) (p : (V → W) → ℝ) (S : Finset V) (y : V → W) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f ↦ coordTrunc w₀ S f = y), p f

private noncomputable def margEnt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) (p : (V → W) → ℝ) (S : Finset V) : ℝ :=
  ∑ y : V → W, Real.negMulLog (margProb w₀ p S y)

private lemma margProb_nonneg {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) {p : (V → W) → ℝ} (hp : ∀ f, 0 ≤ p f) (S : Finset V) (y : V → W) :
    0 ≤ margProb w₀ p S y :=
  Finset.sum_nonneg fun f _ ↦ hp f

private lemma sum_margProb {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (w₀ : W) (p : (V → W) → ℝ) (S : Finset V) :
    ∑ y : V → W, margProb w₀ p S y = ∑ f : V → W, p f := by
  dsimp only [margProb]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) p

private lemma sum_margProb_mul {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) (p : (V → W) → ℝ) (S : Finset V) (g : (V → W) → ℝ) :
    ∑ y : V → W, margProb w₀ p S y * g y =
      ∑ f : V → W, p f * g (coordTrunc w₀ S f) := by
  dsimp only [margProb]
  have h1 : ∀ y : V → W,
      (∑ f ∈ Finset.univ.filter (fun f ↦ coordTrunc w₀ S f = y), p f) * g y =
      ∑ f ∈ Finset.univ.filter (fun f ↦ coordTrunc w₀ S f = y),
        p f * g (coordTrunc w₀ S f) := fun y ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma margEnt_eq_neg_sum_mul_log {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) (p : (V → W) → ℝ) (S : Finset V) :
    margEnt w₀ p S =
      - ∑ f : V → W, p f * Real.log (margProb w₀ p S (coordTrunc w₀ S f)) := by
  dsimp only [margEnt]
  have h1 : ∀ y : V → W, Real.negMulLog (margProb w₀ p S y) =
      -(margProb w₀ p S y * Real.log (margProb w₀ p S y)) := fun y ↦ by
    rw [Real.negMulLog_def]; ring
  simp_rw [h1, Finset.sum_neg_distrib]
  rw [sum_margProb_mul]

private lemma sum_margProb_of_subset {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) (p : (V → W) → ℝ) {S T : Finset V} (hST : S ⊆ T) (z : V → W) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ coordTrunc w₀ S y = z), margProb w₀ p T y =
      margProb w₀ p S z := by
  dsimp only [margProb]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨y, rfl, rfl⟩; exact (coordTrunc_of_subset w₀ hST f).symm,
      fun h ↦ ⟨coordTrunc w₀ T f, ?_, rfl⟩⟩
    rwa [coordTrunc_of_subset w₀ hST f]
  · intro y₁ _ y₂ _ hne
    exact Finset.disjoint_filter.mpr fun f _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma le_margProb_coordTrunc {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) {p : (V → W) → ℝ} (hp : ∀ f, 0 ≤ p f) (S : Finset V) (f : V → W) :
    p f ≤ margProb w₀ p S (coordTrunc w₀ S f) :=
  Finset.single_le_sum (fun f' _ ↦ hp f') (by simp)

private lemma margProb_anti_of_subset {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) {p : (V → W) → ℝ} (hp : ∀ f, 0 ≤ p f) {S T : Finset V}
    (hST : S ⊆ T) (f : V → W) :
    margProb w₀ p T (coordTrunc w₀ T f) ≤ margProb w₀ p S (coordTrunc w₀ S f) := by
  rw [← sum_margProb_of_subset w₀ p hST (coordTrunc w₀ S f)]
  refine Finset.single_le_sum (fun y _ ↦ margProb_nonneg w₀ hp T y) ?_
  simp [coordTrunc_of_subset w₀ hST f]

private noncomputable def condIndepAnsatz {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) (p : (V → W) → ℝ) (S T : Finset V) (u : V → W) : ℝ :=
  if coordTrunc w₀ (S ∪ T) u = u then
    if margProb w₀ p (S ∩ T) (coordTrunc w₀ (S ∩ T) u) = 0 then 0
    else margProb w₀ p S (coordTrunc w₀ S u) * margProb w₀ p T (coordTrunc w₀ T u) /
      margProb w₀ p (S ∩ T) (coordTrunc w₀ (S ∩ T) u)
  else 0

private lemma sum_condIndepAnsatz_le_one {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) {p : (V → W) → ℝ} (hp_sum : ∑ f, p f = 1) (S T : Finset V) :
    ∑ u : V → W, condIndepAnsatz w₀ p S T u ≤ 1 := by
  let U := S ∪ T
  let I := S ∩ T
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := coordTrunc w₀ I) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_le : ∀ z : V → W,
      (∑ u ∈ Finset.univ.filter (fun u ↦ coordTrunc w₀ I u = z), condIndepAnsatz w₀ p S T u) ≤
        margProb w₀ p I z := fun z ↦ by
    by_cases hz0 : margProb w₀ p I z = 0
    · refine (Finset.sum_eq_zero fun u hu ↦ ?_).trans_le (by rw [hz0])
      have huz := (Finset.mem_filter.mp hu).2
      dsimp only [condIndepAnsatz]
      change (if coordTrunc w₀ U u = u then if margProb w₀ p I (coordTrunc w₀ I u) = 0 then 0
        else _ else 0) = 0
      rw [huz, hz0]
      split_ifs <;> simp
    · let A_S := Finset.univ.filter fun y₁ ↦ coordTrunc w₀ S y₁ = y₁ ∧ coordTrunc w₀ I y₁ = z
      let A_T := Finset.univ.filter fun y₂ ↦ coordTrunc w₀ T y₂ = y₂ ∧ coordTrunc w₀ I y₂ = z
      let A_U := Finset.univ.filter fun u : V → W ↦ coordTrunc w₀ U u = u ∧ coordTrunc w₀ I u = z
      have hred : ∑ u ∈ Finset.univ.filter (fun u ↦ coordTrunc w₀ I u = z),
          condIndepAnsatz w₀ p S T u =
          ∑ u ∈ A_U,
            (margProb w₀ p S (coordTrunc w₀ S u) * margProb w₀ p T (coordTrunc w₀ T u)) /
              margProb w₀ p I z := by
        rw [show A_U = (Finset.univ.filter (fun u ↦ coordTrunc w₀ I u = z)).filter
          (fun u ↦ coordTrunc w₀ U u = u) by ext u; simp [A_U, and_comm],
          Finset.sum_filter (p := fun u ↦ coordTrunc w₀ U u = u)]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huz := (Finset.mem_filter.mp hu).2
        dsimp only [condIndepAnsatz]
        change (if coordTrunc w₀ U u = u then if margProb w₀ p I (coordTrunc w₀ I u) = 0 then 0
          else (margProb w₀ p S (coordTrunc w₀ S u) * margProb w₀ p T (coordTrunc w₀ T u)) /
            margProb w₀ p I (coordTrunc w₀ I u) else 0) = _
        rw [huz]
        simp only [hz0, ↓reduceIte]
      have hbij : ∑ u ∈ A_U,
          (margProb w₀ p S (coordTrunc w₀ S u) * margProb w₀ p T (coordTrunc w₀ T u)) /
            margProb w₀ p I z =
          (∑ p_st ∈ A_S ×ˢ A_T, margProb w₀ p S p_st.1 * margProb w₀ p T p_st.2) /
            margProb w₀ p I z := by
        rw [← Finset.sum_div]
        congr 1
        refine Finset.sum_bij (fun u _ ↦ (coordTrunc w₀ S u, coordTrunc w₀ T u)) ?_ ?_ ?_ ?_
        · intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨_, huz⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            coordTrunc_of_subset w₀ Finset.Subset.rfl u, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              coordTrunc_of_subset w₀ Finset.Subset.rfl u, ?_⟩⟩
          · rwa [coordTrunc_of_subset w₀ Finset.inter_subset_left u]
          · rwa [coordTrunc_of_subset w₀ Finset.inter_subset_right u]
        · intro u₁ hu₁ u₂ hu₂ heq
          rcases (Finset.mem_filter.mp hu₁).2 with ⟨hu₁U, _⟩
          rcases (Finset.mem_filter.mp hu₂).2 with ⟨hu₂U, _⟩
          funext v
          by_cases hvS : v ∈ S
          · simpa [coordTrunc, hvS] using congrFun (Prod.mk.inj heq).1 v
          · by_cases hvT : v ∈ T
            · simpa [coordTrunc, hvT] using congrFun (Prod.mk.inj heq).2 v
            · have hvU : v ∉ U := by simp [U, hvS, hvT]
              have hv₁ := congrFun hu₁U v
              have hv₂ := congrFun hu₂U v
              simp only [coordTrunc, hvU, ↓reduceIte] at hv₁ hv₂
              exact hv₁.symm.trans hv₂
        · rintro ⟨y₁, y₂⟩ hp_st
          rcases Finset.mem_product.mp hp_st with ⟨hy₁, hy₂⟩
          rcases (Finset.mem_filter.mp hy₁).2 with ⟨hy₁S, hy₁I⟩
          rcases (Finset.mem_filter.mp hy₂).2 with ⟨hy₂T, hy₂I⟩
          let u : V → W := fun v ↦ if v ∈ S then y₁ v else y₂ v
          have huU : coordTrunc w₀ U u = u := by
            funext v; dsimp only [coordTrunc, u]
            by_cases hvS : v ∈ S
            · simp [U, hvS]
            · by_cases hvT : v ∈ T
              · simp [U, hvS, hvT]
              · have hvU : v ∉ U := by simp [U, hvS, hvT]
                have hv₂ := congrFun hy₂T v
                simp only [coordTrunc, hvT, ↓reduceIte] at hv₂
                simp [hvS, hvU, hv₂]
          have huS : coordTrunc w₀ S u = y₁ := by
            funext v; dsimp only [coordTrunc, u]
            by_cases hvS : v ∈ S
            · simp [hvS]
            · simpa [coordTrunc, hvS] using congrFun hy₁S v
          have huT : coordTrunc w₀ T u = y₂ := by
            funext v; dsimp only [coordTrunc, u]
            by_cases hvT : v ∈ T
            · by_cases hvS : v ∈ S
              · have hvI : v ∈ I := Finset.mem_inter.mpr ⟨hvS, hvT⟩
                simpa [coordTrunc, hvT, hvS, hvI] using congrFun (hy₁I.trans hy₂I.symm) v
              · simp [hvT, hvS]
            · simpa [coordTrunc, hvT] using congrFun hy₂T v
          have huI : coordTrunc w₀ I u = z := by
            rw [← coordTrunc_of_subset w₀ Finset.inter_subset_left u, huS, hy₁I]
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU, huI⟩, Prod.ext huS huT⟩
        · intro _ _; rfl
      have hsum_idem : ∀ (K : Finset V), I ⊆ K →
          ∑ y ∈ Finset.univ.filter (fun y ↦ coordTrunc w₀ K y = y ∧ coordTrunc w₀ I y = z),
            margProb w₀ p K y = margProb w₀ p I z := fun K hIK ↦ by
        rw [← sum_margProb_of_subset w₀ p hIK z,
          show Finset.univ.filter (fun y ↦ coordTrunc w₀ K y = y ∧ coordTrunc w₀ I y = z) =
            (Finset.univ.filter (fun y ↦ coordTrunc w₀ I y = z)).filter
              (fun y ↦ coordTrunc w₀ K y = y) by ext y; simp [and_comm],
          Finset.sum_filter (p := fun y ↦ coordTrunc w₀ K y = y)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with h
        · rfl
        · exact (Finset.sum_eq_zero fun f hf ↦ False.elim (h (by
            rw [← (Finset.mem_filter.mp hf).2, coordTrunc_of_subset w₀ Finset.Subset.rfl]))).symm
      rw [hred, hbij, Finset.sum_product, ← Finset.sum_mul_sum,
        hsum_idem S Finset.inter_subset_left, hsum_idem T Finset.inter_subset_right,
        mul_div_cancel_right₀ _ hz0]
  exact (Finset.sum_le_sum fun z _ ↦ hfib_le z).trans_eq ((sum_margProb w₀ p I).trans hp_sum)

private lemma margEnt_submodular {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) {p : (V → W) → ℝ} (hp : ∀ f, 0 ≤ p f) (hp_sum : ∑ f, p f = 1)
    (S T : Finset V) :
    margEnt w₀ p (S ∪ T) + margEnt w₀ p (S ∩ T) ≤ margEnt w₀ p S + margEnt w₀ p T := by
  let U := S ∪ T
  let I := S ∩ T
  let q : (V → W) → ℝ := margProb w₀ p U
  let r : (V → W) → ℝ := condIndepAnsatz w₀ p S T
  have hq : ∀ u, 0 ≤ q u := margProb_nonneg w₀ hp U
  have hr : ∀ u, 0 ≤ r u := fun u ↦ by
    dsimp only [r, condIndepAnsatz]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (margProb_nonneg w₀ hp S _) (margProb_nonneg w₀ hp T _))
        (margProb_nonneg w₀ hp I _)
    · exact le_rfl
  have hq_trunc : ∀ u, q u ≠ 0 → coordTrunc w₀ U u = u := fun u hqu ↦ by
    by_contra hne
    refine hqu (Finset.sum_eq_zero fun f hf ↦ False.elim (hne ?_))
    rw [← (Finset.mem_filter.mp hf).2]
    exact coordTrunc_of_subset w₀ Finset.Subset.rfl f
  have hpos_STI : ∀ u, q u ≠ 0 →
      margProb w₀ p S (coordTrunc w₀ S u) ≠ 0 ∧
      margProb w₀ p T (coordTrunc w₀ T u) ≠ 0 ∧
      margProb w₀ p I (coordTrunc w₀ I u) ≠ 0 := fun u hqu ↦ by
    have hposU : 0 < q u := lt_of_le_of_ne (hq u) (Ne.symm hqu)
    have hle : ∀ (K : Finset V), K ⊆ U → q u ≤ margProb w₀ p K (coordTrunc w₀ K u) :=
      fun K hKU ↦ by
        rw [← sum_margProb_of_subset w₀ p hKU (coordTrunc w₀ K u)]
        exact Finset.single_le_sum (fun y _ ↦ margProb_nonneg w₀ hp U y) (by simp)
    exact ⟨(lt_of_lt_of_le hposU (hle S Finset.subset_union_left)).ne',
      (lt_of_lt_of_le hposU (hle T Finset.subset_union_right)).ne',
      (lt_of_lt_of_le hposU (hle I (Finset.inter_subset_left.trans Finset.subset_union_left))).ne'⟩
  have hsupp : ∀ u, q u ≠ 0 → r u ≠ 0 := fun u hqu ↦ by
    obtain ⟨hs0, ht0, hi0⟩ := hpos_STI u hqu
    have huU := hq_trunc u hqu
    dsimp only [r, condIndepAnsatz] at *
    dsimp only [U, I] at huU hi0
    simp only [huU, hi0, ↓reduceIte]
    exact div_ne_zero (mul_ne_zero hs0 ht0) hi0
  have hq_sum : ∑ u : V → W, q u = 1 := (sum_margProb w₀ p U).trans hp_sum
  have hr_sum : ∑ u : V → W, r u ≤ 1 := sum_condIndepAnsatz_le_one w₀ hp_sum S T
  have hkl := sum_mul_log_div_le_zero hq hr hsupp (hr_sum.trans_eq hq_sum.symm)
  have hexpand : ∑ u : V → W, q u * (Real.log (r u) - Real.log (q u)) =
      margEnt w₀ p U + margEnt w₀ p I - margEnt w₀ p S - margEnt w₀ p T := by
    have hpt : ∀ u : V → W, q u * (Real.log (r u) - Real.log (q u)) =
        q u * Real.log (margProb w₀ p S (coordTrunc w₀ S u)) +
          q u * Real.log (margProb w₀ p T (coordTrunc w₀ T u)) -
          q u * Real.log (margProb w₀ p I (coordTrunc w₀ I u)) -
          q u * Real.log (q u) := fun u ↦ by
      by_cases hqu : q u = 0
      · simp [hqu]
      · have huU := hq_trunc u hqu
        obtain ⟨hs0, ht0, hi0⟩ := hpos_STI u hqu
        have hru : r u = margProb w₀ p S (coordTrunc w₀ S u) *
            margProb w₀ p T (coordTrunc w₀ T u) / margProb w₀ p I (coordTrunc w₀ I u) := by
          dsimp only [r, condIndepAnsatz, I]
          dsimp only [U, I] at huU hi0
          simp only [huU, hi0, ↓reduceIte]
        rw [hru, Real.log_div (mul_ne_zero hs0 ht0) hi0, Real.log_mul hs0 ht0]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hU_term : - ∑ u : V → W, q u * Real.log (q u) = margEnt w₀ p U := by
      dsimp only [margEnt, q]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Real.negMulLog_def]; ring
    have h_term : ∀ (K : Finset V), K ⊆ U →
        ∑ u : V → W, q u * Real.log (margProb w₀ p K (coordTrunc w₀ K u)) =
          - margEnt w₀ p K := fun K hKU ↦ by
      dsimp only [q]
      rw [sum_margProb_mul, margEnt_eq_neg_sum_mul_log, neg_neg]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [coordTrunc_of_subset w₀ hKU f]
    have hS_term := h_term S Finset.subset_union_left
    have hT_term := h_term T Finset.subset_union_right
    have hI_term := h_term I (Finset.inter_subset_left.trans Finset.subset_union_left)
    linarith
  linarith

private lemma isPolymatroidRank_margEnt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (w₀ : W) {p : (V → W) → ℝ} (hp : ∀ f, 0 ≤ p f) (hp_sum : ∑ f, p f = 1) :
    InformationTheory.IsPolymatroidRank (margEnt w₀ p) := by
  refine ⟨?_, ?_, margEnt_submodular w₀ hp hp_sum⟩
  · rw [margEnt_eq_neg_sum_mul_log]
    have h1 : ∀ f : V → W, margProb w₀ p ∅ (coordTrunc w₀ ∅ f) = 1 := fun f ↦ by
      rw [coordTrunc_empty]
      dsimp only [margProb]
      have hf : Finset.univ.filter (fun g : V → W ↦ coordTrunc w₀ ∅ g = fun _ ↦ w₀) =
          Finset.univ := by
        ext g; simp [coordTrunc_empty]
      rw [hf, hp_sum]
    simp [h1]
  · intro S T hST
    rw [margEnt_eq_neg_sum_mul_log, margEnt_eq_neg_sum_mul_log, neg_le_neg_iff]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    by_cases hpf : p f = 0
    · simp [hpf]
    · have hpos : 0 < p f := lt_of_le_of_ne (hp f) (Ne.symm hpf)
      have hT_pos : 0 < margProb w₀ p T (coordTrunc w₀ T f) :=
        lt_of_lt_of_le hpos (le_margProb_coordTrunc w₀ hp T f)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hT_pos (margProb_anti_of_subset w₀ hp hST f)) hpos.le

private lemma polymatroid_union_sub_le_sum_insert {V : Type*} [DecidableEq V]
    {f : Finset V → ℝ} (hf : InformationTheory.IsPolymatroidRank f)
    (O E : Finset V) (N_O : V → Finset V) (hN : ∀ e ∈ E, N_O e ⊆ O) :
    f (O ∪ E) - f O ≤ ∑ e ∈ E, (f (insert e (N_O e)) - f (N_O e)) := by
  induction E using Finset.induction with
  | empty => simp
  | insert e E' he ih =>
    rw [Finset.sum_insert he]
    have h_union : O ∪ insert e E' = insert e (O ∪ E') := by ext x; simp
    rw [h_union]
    have hsub : N_O e ⊆ O ∪ E' :=
      (hN e (Finset.mem_insert_self e E')).trans Finset.subset_union_left
    have hmdr := hf.insert_sub_le_insert_sub hsub e
    have hih := ih fun e' he' ↦ hN e' (Finset.mem_insert_of_mem he')
    linarith

private lemma polymatroid_shearer_subset {V : Type*} [DecidableEq V]
    {f : Finset V → ℝ} (hf : InformationTheory.IsPolymatroidRank f)
    (O E : Finset V) (N_O : V → Finset V) (hN : ∀ e ∈ E, N_O e ⊆ O) (d : ℕ)
    (hcov : ∀ u ∈ O, d ≤ (E.filter fun e ↦ u ∈ N_O e).card) :
    (d : ℝ) * f O ≤ ∑ e ∈ E, f (N_O e) := by
  let fO : Finset ↥O → ℝ := fun S ↦ f (S.image Subtype.val)
  have hfO : InformationTheory.IsPolymatroidRank fO := hf.subtype O
  let SO : V → Finset ↥O := fun e ↦ Finset.univ.filter fun u : ↥O ↦ u.val ∈ N_O e
  have hcovO : ∀ u : ↥O, d ≤ (E.filter fun e ↦ u ∈ SO e).card := fun u ↦ by
    have heq : (E.filter fun e ↦ u ∈ SO e) = E.filter (fun e ↦ u.val ∈ N_O e) := by
      ext e; simp [SO]
    rw [heq]
    exact hcov u.val u.property
  have hsh := hfO.natCast_mul_univ_le_sum E SO hcovO
  have huniv : fO Finset.univ = f O := by
    dsimp only [fO]; congr 1; ext x; simp
  have hrhs : ∑ e ∈ E, fO (SO e) = ∑ e ∈ E, f (N_O e) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    dsimp only [fO, SO]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
      exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hN e he h⟩⟩
  rw [huniv, hrhs] at hsh
  exact hsh

end EntropyEngine

section GalvinTetaliProof

variable {V W : Type*}

private lemma bipartite_regular_finset_parts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d)
    {O E : Set V} (hbip : G.IsBipartiteWith O E) [DecidablePred (· ∈ O)] [DecidablePred (· ∈ E)] :
    let OF := Finset.univ.filter (· ∈ O)
    let EF := Finset.univ.filter (· ∈ E)
    let N_O : V → Finset V := fun e ↦ OF.filter fun u ↦ G.Adj u e
    Disjoint OF EF ∧ OF ∪ EF = Finset.univ ∧
      (∀ e ∈ EF, (N_O e).card = d) ∧
      (∀ u ∈ OF, (EF.filter fun e ↦ u ∈ N_O e).card = d) ∧
      2 * EF.card = Fintype.card V := by
  intro OF EF N_O
  have hcov_univ : ∀ v : V, v ∈ O ∨ v ∈ E := fun v ↦ by
    have hex_adj : ∃ w : V, G.Adj v w := by
      by_contra! hno
      have hdeg0 : G.degree v = 0 := by
        rw [← card_neighborSet_eq_degree]
        have hemp : IsEmpty (G.neighborSet v) := ⟨fun ⟨w, hw⟩ ↦ hno w hw⟩
        exact Fintype.card_eq_zero
      have hdv := hreg v
      omega
    obtain ⟨w, hadj⟩ := hex_adj
    rcases hbip.mem_of_adj hadj with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inl hv
    · exact Or.inr hv
  have hOFEF_disj : Disjoint OF EF :=
    Finset.disjoint_filter.mpr fun v _ hO hE ↦ Set.disjoint_left.mp hbip.disjoint hO hE
  have hOFEF_union : OF ∪ EF = Finset.univ := by ext v; simp [OF, EF, hcov_univ v]
  have hN_O_card : ∀ e ∈ EF, (N_O e).card = d := fun e he ↦ by
    have heE : e ∈ E := (Finset.mem_filter.mp he).2
    have heq : N_O e = Finset.univ.filter (fun u ↦ G.Adj e u) := by
      ext u
      simp only [N_O, OF, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hadj⟩ ↦ hadj.symm, fun hadj ↦ ⟨?_, hadj.symm⟩⟩
      rcases hbip.mem_of_adj hadj with ⟨heO, _⟩ | ⟨_, huO⟩
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint heO heE)
      · exact huO
    rw [heq]
    have hcard_eq : (Finset.univ.filter fun u ↦ G.Adj e u).card = G.degree e := by
      rw [← card_neighborSet_eq_degree]
      exact (Fintype.card_of_subtype (Finset.univ.filter fun u ↦ G.Adj e u) (by simp)).symm
    rw [hcard_eq, hreg e]
  have hN_E_card : ∀ u ∈ OF, (EF.filter fun e ↦ u ∈ N_O e).card = d := fun u hu ↦ by
    have huO : u ∈ O := (Finset.mem_filter.mp hu).2
    have heq : (EF.filter fun e ↦ u ∈ N_O e) = Finset.univ.filter (fun e ↦ G.Adj u e) := by
      ext e
      simp only [EF, N_O, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨?_, hu, hadj⟩⟩
      rcases hbip.mem_of_adj hadj with ⟨_, heE⟩ | ⟨huE, _⟩
      · exact heE
      · exact False.elim (Set.disjoint_left.mp hbip.disjoint huO huE)
    rw [heq]
    have hcard_eq : (Finset.univ.filter fun e ↦ G.Adj u e).card = G.degree u := by
      rw [← card_neighborSet_eq_degree]
      exact (Fintype.card_of_subtype (Finset.univ.filter fun e ↦ G.Adj u e) (by simp)).symm
    rw [hcard_eq, hreg u]
  have hcard_EF : 2 * EF.card = Fintype.card V := by
    have hdbl : ∑ u ∈ OF, (EF.filter fun e ↦ u ∈ N_O e).card = ∑ e ∈ EF, (N_O e).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hsub : N_O e = OF.filter (fun u ↦ u ∈ N_O e) := by ext u; simp [N_O]
      conv_rhs => rw [hsub, Finset.card_filter]
    have h1 : ∑ u ∈ OF, (EF.filter fun e ↦ u ∈ N_O e).card = OF.card * d := by
      rw [Finset.sum_congr rfl fun u hu ↦ hN_E_card u hu, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ e ∈ EF, (N_O e).card = EF.card * d := by
      rw [Finset.sum_congr rfl fun e he ↦ hN_O_card e he, Finset.sum_const, smul_eq_mul]
    have hOE_eq : OF.card = EF.card :=
      Nat.eq_of_mul_eq_mul_right hd (h1.symm.trans (hdbl.trans h2))
    have htot : OF.card + EF.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hOFEF_disj, hOFEF_union, Finset.card_univ]
    omega
  exact ⟨hOFEF_disj, hOFEF_union, hN_O_card, hN_E_card, hcard_EF⟩

private lemma two_stage_gibbs_bound [Fintype W] (d : ℕ) (R : W → W → Prop)
    {Λ₁ Λ₂ : W → ℝ} (hΛ₁ : ∀ w, 0 ≤ Λ₁ w) (hΛ₂ : ∀ w, 0 ≤ Λ₂ w)
    {q1 : (Fin d → W) → ℝ} {q2 : ((Fin d → W) × W) → ℝ}
    (hq1_nn : ∀ y, 0 ≤ q1 y) (hq1_sum : ∑ y, q1 y = 1) (hq2_nn : ∀ yz, 0 ≤ q2 yz)
    (hq2_sum_z : ∀ y, ∑ z, q2 (y, z) = q1 y)
    (hq2_supp : ∀ y z, q2 (y, z) ≠ 0 →
      (∀ i : Fin d, R (y i) z ∧ R z (y i)) ∧ 0 < Λ₂ z ∧ (∀ i : Fin d, 0 < Λ₁ (y i))) :
    let ZK := biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
      (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂
    0 < ZK ∧
      (- ∑ y : Fin d → W, q1 y * Real.log (q1 y)) +
        (d : ℝ) * ((- ∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (q2 (y, z))) -
          (- ∑ y : Fin d → W, q1 y * Real.log (q1 y))) +
        (∑ y : Fin d → W, q1 y * ∑ i : Fin d, Real.log (Λ₁ (y i))) +
        (d : ℝ) * (∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (Λ₂ z)) ≤
      Real.log ZK := by
  classical
  intro ZK
  let compat : (Fin d → W) → Finset W := fun y ↦
    Finset.univ.filter fun z : W ↦ ∀ i : Fin d, R (y i) z ∧ R z (y i)
  let Swt : (Fin d → W) → ℝ := fun y ↦ ∑ z ∈ compat y, Λ₂ z
  have hSwt_nn : ∀ y, 0 ≤ Swt y := fun y ↦ Finset.sum_nonneg fun z _ ↦ hΛ₂ z
  have hcond_gibbs : ∀ y : Fin d → W,
      (∑ z : W, (q2 (y, z) * Real.log (q1 y) - q2 (y, z) * Real.log (q2 (y, z)))) +
        (∑ z : W, q2 (y, z) * Real.log (Λ₂ z)) ≤ q1 y * Real.log (Swt y) := fun y ↦ by
    by_cases hq1_0 : q1 y = 0
    · have hq2_0 : ∀ z : W, q2 (y, z) = 0 := fun z ↦ by
        have hle : q2 (y, z) ≤ q1 y := by
          rw [← hq2_sum_z y]
          exact Finset.single_le_sum (fun z' _ ↦ hq2_nn (y, z')) (Finset.mem_univ z)
        exact le_antisymm (hle.trans_eq hq1_0) (hq2_nn _)
      simp [hq1_0, hq2_0]
    · have hq1_pos : 0 < q1 y := lt_of_le_of_ne (hq1_nn y) (Ne.symm hq1_0)
      let ry : W → ℝ := fun z ↦ q2 (y, z) / q1 y
      let wy : W → ℝ := fun z ↦ if z ∈ compat y then Λ₂ z else 0
      have hry_nn : ∀ z, 0 ≤ ry z := fun z ↦ div_nonneg (hq2_nn (y, z)) hq1_pos.le
      have hry_sum : ∑ z : W, ry z = 1 := by
        dsimp only [ry]; rw [← Finset.sum_div, hq2_sum_z y, div_self hq1_0]
      have hwy_nn : ∀ z, 0 ≤ wy z := fun z ↦ by
        dsimp only [wy]; split_ifs <;> [exact hΛ₂ z; exact le_rfl]
      have hwy_sum : ∑ z : W, wy z = Swt y := by
        dsimp only [wy, Swt]; rw [← Finset.sum_filter]; congr 1; ext z; simp
      have hsupp_yw : ∀ z, ry z ≠ 0 → wy z ≠ 0 := fun z hry0 ↦ by
        have hq20 : q2 (y, z) ≠ 0 := fun h0 ↦ hry0 (by simp [ry, h0])
        obtain ⟨hzc, hL2pos, _⟩ := hq2_supp y z hq20
        have hmem : z ∈ compat y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩
        simp only [wy, hmem, ↓reduceIte]
        exact hL2pos.ne'
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : W, ry z₀ ≠ 0 := by
        by_contra! hall; have := Finset.sum_eq_zero (s := Finset.univ) fun z _ ↦ hall z; linarith
      have hSwt_pos : 0 < Swt y := by
        rw [← hwy_sum]
        exact Finset.sum_pos' (fun z _ ↦ hwy_nn z)
          ⟨z₀, Finset.mem_univ z₀, lt_of_le_of_ne (hwy_nn z₀) (Ne.symm (hsupp_yw z₀ hz₀))⟩
      have hg := gibbs_sum_le_log_sum hry_nn hry_sum hwy_nn hsupp_yw (hwy_sum.symm ▸ hSwt_pos)
      rw [hwy_sum] at hg
      have hmul := mul_le_mul_of_nonneg_left hg hq1_pos.le
      simp only [Finset.mul_sum] at hmul
      have hterm : ∀ z : W,
          q1 y * (Real.negMulLog (ry z) + ry z * Real.log (wy z)) =
            (q2 (y, z) * Real.log (q1 y) - q2 (y, z) * Real.log (q2 (y, z))) +
              q2 (y, z) * Real.log (Λ₂ z) := fun z ↦ by
        by_cases hq20 : q2 (y, z) = 0
        · simp [ry, hq20]
        · obtain ⟨hzc, _, _⟩ := hq2_supp y z hq20
          have hmem : z ∈ compat y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩
          have hmul_ry : q1 y * ry z = q2 (y, z) := mul_div_cancel₀ _ hq1_0
          have hlog_ry : Real.log (ry z) = Real.log (q2 (y, z)) - Real.log (q1 y) :=
            Real.log_div hq20 hq1_0
          have hwy_eq : wy z = Λ₂ z := by simp [wy, hmem]
          simp only [Real.negMulLog, hwy_eq, hlog_ry]
          calc q1 y * (-ry z * (Real.log (q2 (y, z)) - Real.log (q1 y)) + ry z * Real.log (Λ₂ z))
              = (q1 y * ry z) * Real.log (q1 y) - (q1 y * ry z) * Real.log (q2 (y, z)) +
                  (q1 y * ry z) * Real.log (Λ₂ z) := by ring
            _ = _ := by rw [hmul_ry]
      simp_rw [hterm] at hmul
      rw [Finset.sum_add_distrib] at hmul
      exact hmul
  let Wy : (Fin d → W) → ℝ := fun y ↦ (∏ i : Fin d, Λ₁ (y i)) * Swt y ^ d
  have hWy_nn : ∀ y, 0 ≤ Wy y := fun y ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ hΛ₁ (y i)) (pow_nonneg (hSwt_nn y) d)
  have hWy_sum : ∑ y : Fin d → W, Wy y = ZK := by
    dsimp only [Wy, Swt, compat, ZK]
    rw [biweightedHomPartition_completeBipartiteGraph]
  have hWy_supp : ∀ y, q1 y ≠ 0 → 0 < (∏ i : Fin d, Λ₁ (y i)) ∧ 0 < Swt y ^ d := fun y hq10 ↦ by
    have hex : ∃ z : W, q2 (y, z) ≠ 0 := by
      by_contra! hall
      exact hq10 (by rw [← hq2_sum_z y]; exact Finset.sum_eq_zero fun z _ ↦ hall z)
    obtain ⟨z, hz⟩ := hex
    obtain ⟨hzc, hL2p, hL1p⟩ := hq2_supp y z hz
    have hSwt_p : 0 < Swt y := Finset.sum_pos' (fun z' _ ↦ hΛ₂ z')
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩, hL2p⟩
    exact ⟨Finset.prod_pos fun i _ ↦ hL1p i, pow_pos hSwt_p d⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin d → W, q1 y₀ ≠ 0 := by
    by_contra! hall; have := Finset.sum_eq_zero (s := Finset.univ) fun y _ ↦ hall y; linarith
  have hZK_pos : 0 < ZK := by
    rw [← hWy_sum]
    obtain ⟨hp1, hp2⟩ := hWy_supp y₀ hy₀
    exact Finset.sum_pos' (fun y _ ↦ hWy_nn y) ⟨y₀, Finset.mem_univ y₀, mul_pos hp1 hp2⟩
  have hstage1 :
      (d : ℝ) * ((- ∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (q2 (y, z))) -
        (- ∑ y : Fin d → W, q1 y * Real.log (q1 y))) +
        (d : ℝ) * (∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (Λ₂ z)) ≤
      ∑ y : Fin d → W, q1 y * Real.log (Swt y ^ d) := by
    have hdiff : (- ∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (q2 (y, z))) -
        (- ∑ y : Fin d → W, q1 y * Real.log (q1 y)) =
        ∑ y : Fin d → W, ∑ z : W,
          (q2 (y, z) * Real.log (q1 y) - q2 (y, z) * Real.log (q2 (y, z))) := by
      have h1 : ∑ y : Fin d → W, q1 y * Real.log (q1 y) =
          ∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (q1 y) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, hq2_sum_z y]
      rw [h1]
      simp only [Finset.sum_sub_distrib]
      ring
    rw [hdiff, ← mul_add, ← Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hcond_gibbs y)
      (Nat.cast_nonneg d)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.log_pow]; ring
  have hstage2 := gibbs_sum_le_log_sum hq1_nn hq1_sum hWy_nn
    (fun y hy ↦ (mul_pos (hWy_supp y hy).1 (hWy_supp y hy).2).ne') (hWy_sum.symm ▸ hZK_pos)
  rw [hWy_sum] at hstage2
  have hstage2_eq : ∑ y : Fin d → W, (Real.negMulLog (q1 y) + q1 y * Real.log (Wy y)) =
      (- ∑ y : Fin d → W, q1 y * Real.log (q1 y)) +
        (∑ y : Fin d → W, q1 y * ∑ i : Fin d, Real.log (Λ₁ (y i))) +
        (∑ y : Fin d → W, q1 y * Real.log (Swt y ^ d)) := by
    have hpt : ∀ y : Fin d → W, Real.negMulLog (q1 y) + q1 y * Real.log (Wy y) =
        -(q1 y * Real.log (q1 y)) + q1 y * (∑ i : Fin d, Real.log (Λ₁ (y i))) +
          q1 y * Real.log (Swt y ^ d) := fun y ↦ by
      by_cases hy : q1 y = 0
      · simp [hy]
      · obtain ⟨hp1, hp2⟩ := hWy_supp y hy
        have hpos_i : ∀ i : Fin d, Λ₁ (y i) ≠ 0 := fun i ↦ by
          have hex2 : ∃ z : W, q2 (y, z) ≠ 0 := by
            by_contra! hall
            exact hy (by rw [← hq2_sum_z y]; exact Finset.sum_eq_zero fun z _ ↦ hall z)
          obtain ⟨z, hz⟩ := hex2
          exact ((hq2_supp y z hz).2.2 i).ne'
        dsimp only [Wy]
        rw [Real.negMulLog_def, Real.log_mul hp1.ne' hp2.ne', Real.log_prod fun i _ ↦ hpos_i i]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  exact ⟨hZK_pos, by linarith⟩

private lemma edge_neighborhood_entropy_le_log_ZK [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {OF EF : Finset V}
    (R : W → W → Prop) {Λ₁ Λ₂ : W → ℝ}
    (hΛ₁ : ∀ w, 0 ≤ Λ₁ w) (hΛ₂ : ∀ w, 0 ≤ Λ₂ w) (w₀ : W) {p : (V → W) → ℝ}
    (hp : ∀ f, 0 ≤ p f) (hp_sum : ∑ f, p f = 1)
    (hp_hom : ∀ f, p f ≠ 0 → IsRelHom G R f ∧
      (∀ u ∈ OF, 0 < Λ₁ (f u)) ∧ (∀ e ∈ EF, 0 < Λ₂ (f e)))
    {e : V} (he : e ∈ EF) (hN_card : (OF.filter fun u ↦ G.Adj u e).card = d) :
    let N_O := OF.filter fun u ↦ G.Adj u e
    let ZK := biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
      (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂
    0 < ZK ∧
      margEnt w₀ p N_O + (d : ℝ) * (margEnt w₀ p (insert e N_O) - margEnt w₀ p N_O) +
        (∑ u ∈ N_O, ∑ f : V → W, p f * Real.log (Λ₁ (f u))) +
        (d : ℝ) * (∑ f : V → W, p f * Real.log (Λ₂ (f e))) ≤ Real.log ZK := by
  intro N_O ZK
  have hcard_d : Fintype.card ↥N_O = d := (Fintype.card_coe _).trans hN_card
  let φ : Fin d ≃ ↥N_O := (Fintype.equivFinOfCardEq hcard_d).symm
  let proj : (V → W) → (Fin d → W) := fun f i ↦ f (φ i).val
  let q1 : (Fin d → W) → ℝ := fun y ↦ ∑ f ∈ Finset.univ.filter (fun f ↦ proj f = y), p f
  let q2 : ((Fin d → W) × W) → ℝ := fun yz ↦
    ∑ f ∈ Finset.univ.filter (fun f ↦ proj f = yz.1 ∧ f e = yz.2), p f
  have hq1_nn : ∀ y, 0 ≤ q1 y := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hp _
  have hq1_sum : ∑ y : Fin d → W, q1 y = 1 :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) p).trans hp_sum
  have hq2_nn : ∀ yz, 0 ≤ q2 yz := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hp _
  have hq2_sum_z : ∀ y : Fin d → W, ∑ z : W, q2 (y, z) = q1 y := fun y ↦ by
    dsimp only [q2, q1]
    rw [← Finset.sum_biUnion]
    · congr 1; ext f; simp
    · intro z₁ _ z₂ _ hne
      exact Finset.disjoint_filter.mpr fun f _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have htrunc_NO_iff : ∀ f g : V → W,
      coordTrunc w₀ N_O f = coordTrunc w₀ N_O g ↔ proj f = proj g := fun f g ↦ by
    refine ⟨fun h ↦ funext fun i ↦ by
        simpa [coordTrunc, (φ i).property, proj] using congrFun h (φ i).val,
      fun h ↦ funext fun v ↦ ?_⟩
    by_cases hv : v ∈ N_O
    · let i := φ.symm ⟨v, hv⟩
      have hi : (φ i).val = v := congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)
      have hfg := congrFun h i
      dsimp only [proj] at hfg; rw [hi] at hfg; simp [coordTrunc, hv, hfg]
    · simp [coordTrunc, hv]
  have htrunc_ins_iff : ∀ f g : V → W,
      coordTrunc w₀ (insert e N_O) f = coordTrunc w₀ (insert e N_O) g ↔
        proj f = proj g ∧ f e = g e := fun f g ↦ by
    refine ⟨fun h ↦ ⟨(htrunc_NO_iff f g).mp ?_, by simpa [coordTrunc] using congrFun h e⟩,
      fun ⟨hp_eq, he_eq⟩ ↦ funext fun v ↦ ?_⟩
    · rw [← coordTrunc_of_subset w₀ (Finset.subset_insert e N_O) f,
        ← coordTrunc_of_subset w₀ (Finset.subset_insert e N_O) g, h]
    · by_cases hve : v = e
      · subst hve; simp [coordTrunc, he_eq]
      · by_cases hv : v ∈ N_O
        · simpa [coordTrunc, hv, hve] using congrFun ((htrunc_NO_iff f g).mpr hp_eq) v
        · simp [coordTrunc, hv, hve]
  have hent_NO : margEnt w₀ p N_O = - ∑ y : Fin d → W, q1 y * Real.log (q1 y) := by
    rw [margEnt_eq_neg_sum_mul_log]; congr 1
    have h1 : ∀ f : V → W, margProb w₀ p N_O (coordTrunc w₀ N_O f) = q1 (proj f) := fun f ↦ by
      dsimp only [margProb, q1]; congr 1; ext g; simp [htrunc_NO_iff g f]
    simp_rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [q1]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  have hent_ins : margEnt w₀ p (insert e N_O) =
      - ∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (q2 (y, z)) := by
    rw [margEnt_eq_neg_sum_mul_log]; congr 1
    have h1 : ∀ f : V → W,
        margProb w₀ p (insert e N_O) (coordTrunc w₀ (insert e N_O) f) = q2 (proj f, f e) :=
      fun f ↦ by dsimp only [margProb, q2]; congr 1; ext g; simp [htrunc_ins_iff g f]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to
      (g := fun f : V → W ↦ (proj f, f e)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ⟨y, z⟩ _ ↦ ?_
    rw [show (Finset.univ.filter fun f ↦ (proj f, f e) = (y, z)) =
      Finset.univ.filter (fun f ↦ proj f = y ∧ f e = z) by ext f; simp]
    dsimp only [q2]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by
      rcases (Finset.mem_filter.mp hf).2 with ⟨rfl, rfl⟩; rfl
  have hL1_NO : ∑ u ∈ N_O, ∑ f : V → W, p f * Real.log (Λ₁ (f u)) =
      ∑ y : Fin d → W, q1 y * ∑ i : Fin d, Real.log (Λ₁ (y i)) := by
    have hphi_sum : ∑ u ∈ N_O, ∑ f : V → W, p f * Real.log (Λ₁ (f u)) =
        ∑ i : Fin d, ∑ f : V → W, p f * Real.log (Λ₁ (f (φ i).val)) := by
      rw [← Finset.sum_coe_sort N_O]
      exact (Equiv.sum_comp φ fun u : ↥N_O ↦ ∑ f : V → W, p f * Real.log (Λ₁ (f u.val))).symm
    rw [hphi_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [q1]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by
      have hpy := (Finset.mem_filter.mp hf).2
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← congrFun hpy i]
  have hL2_sum : ∑ f : V → W, p f * Real.log (Λ₂ (f e)) =
      ∑ y : Fin d → W, ∑ z : W, q2 (y, z) * Real.log (Λ₂ z) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to
      (g := fun f : V → W ↦ (proj f, f e)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ⟨y, z⟩ _ ↦ ?_
    rw [show (Finset.univ.filter fun f ↦ (proj f, f e) = (y, z)) =
      Finset.univ.filter (fun f ↦ proj f = y ∧ f e = z) by ext f; simp]
    dsimp only [q2]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2.2]
  have hq2_supp : ∀ y z, q2 (y, z) ≠ 0 →
      (∀ i : Fin d, R (y i) z ∧ R z (y i)) ∧ 0 < Λ₂ z ∧ (∀ i : Fin d, 0 < Λ₁ (y i)) := by
    intro y z hq2_ne
    have hex : ∃ f ∈ Finset.univ.filter (fun f ↦ proj f = y ∧ f e = z), p f ≠ 0 := by
      by_contra! hall; exact hq2_ne (Finset.sum_eq_zero hall)
    obtain ⟨f, hf_mem, hpf⟩ := hex
    rcases (Finset.mem_filter.mp hf_mem).2 with ⟨rfl, rfl⟩
    obtain ⟨hhom, hpos1, hpos2⟩ := hp_hom f hpf
    refine ⟨fun i ↦ ?_, hpos2 e he, fun i ↦ hpos1 (φ i).val (Finset.mem_filter.mp (φ i).property).1⟩
    have hadj : G.Adj (φ i).val e := (Finset.mem_filter.mp (φ i).property).2
    exact ⟨hhom hadj, hhom hadj.symm⟩
  obtain ⟨hZK_pos, hbound⟩ :=
    two_stage_gibbs_bound d R hΛ₁ hΛ₂ hq1_nn hq1_sum hq2_nn hq2_sum_z hq2_supp
  rw [hent_NO, hent_ins, hL1_NO, hL2_sum]
  exact ⟨hZK_pos, hbound⟩

/-- **Biweighted Galvin–Tetali Theorem (Power-Cleared Form)**: for every finite `d`-regular
(`0 < d`) bipartite graph `G` with bipartition `(O, E)`, every target relation `R : W → W → Prop`,
and all nonnegative activities `Λ₁, Λ₂ ≥ 0`,
`biweightedHomPartition G O E R Λ₁ Λ₂ ^ (2 * d) ≤ Z(K_{d,d}) ^ |V|`. -/
theorem biweightedHomPartition_pow_le_completeBipartiteGraph [Fintype V] [Fintype W]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    {O E : Set V} (hbip : G.IsBipartiteWith O E) (R : W → W → Prop)
    {Λ₁ Λ₂ : W → ℝ} (hΛ₁ : ∀ w, 0 ≤ Λ₁ w) (hΛ₂ : ∀ w, 0 ≤ Λ₂ w) :
    (biweightedHomPartition G O E R Λ₁ Λ₂) ^ (2 * d) ≤
      (biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
        (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂) ^ Fintype.card V := by
  classical
  set ZG := biweightedHomPartition G O E R Λ₁ Λ₂
  set ZK := biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
    (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂
  have hZG_nn : 0 ≤ ZG := biweightedHomPartition_nonneg G O E R hΛ₁ hΛ₂
  have hZK_nn : 0 ≤ ZK :=
    biweightedHomPartition_nonneg (completeBipartiteGraph (Fin d) (Fin d)) _ _ R hΛ₁ hΛ₂
  by_cases hV_empty : IsEmpty V
  · rw [Fintype.card_eq_zero, pow_zero]
    have hZG_one : ZG = 1 := by
      dsimp only [ZG]
      rw [biweightedHomPartition_def]
      let f_emp : V → W := fun v ↦ hV_empty.elim v
      have hemp_hom : IsRelHom G R f_emp := fun u ↦ hV_empty.elim u
      refine Eq.trans (b := (_ : ℝ)) (Finset.sum_eq_single f_emp
        (fun f _ hne ↦ False.elim (hne (funext fun v ↦ hV_empty.elim v)))
        (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr
          ⟨by simp only [Finset.mem_univ], hemp_hom⟩)))) ?_
      rw [Finset.prod_eq_one fun u _ ↦ hV_empty.elim u,
        Finset.prod_eq_one fun u _ ↦ hV_empty.elim u, mul_one]
    rw [hZG_one, one_pow]
  · rw [not_isEmpty_iff] at hV_empty
    by_cases hZG_pos : 0 < ZG
    · obtain ⟨v₀⟩ := hV_empty
      let OF : Finset V := Finset.univ.filter (· ∈ O)
      let EF : Finset V := Finset.univ.filter (· ∈ E)
      let N_O : V → Finset V := fun e ↦ OF.filter fun u ↦ G.Adj u e
      obtain ⟨_hOFEF_disj, hOFEF_union, hN_O_card, hN_E_card, hcard_EF⟩ :=
        bipartite_regular_finset_parts hd hreg hbip
      let wt : (V → W) → ℝ := fun f ↦
        if IsRelHom G R f then (∏ u ∈ OF, Λ₁ (f u)) * (∏ e ∈ EF, Λ₂ (f e)) else 0
      have hwt_nn : ∀ f, 0 ≤ wt f := fun f ↦ by
        dsimp only [wt]; split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hΛ₁ _) (Finset.prod_nonneg fun _ _ ↦ hΛ₂ _)
        · exact le_rfl
      have hwt_sum : ∑ f : V → W, wt f = ZG := by
        dsimp only [wt, ZG]; rw [biweightedHomPartition_def, ← Finset.sum_filter]
      obtain ⟨f₀, _⟩ : ∃ f₀ : V → W, 0 < wt f₀ := by
        by_contra! hall
        have := Finset.sum_eq_zero (s := Finset.univ) fun f _ ↦ le_antisymm (hall f) (hwt_nn f)
        linarith
      let w₀ : W := f₀ v₀
      let p : (V → W) → ℝ := fun f ↦ wt f / ZG
      have hp : ∀ f, 0 ≤ p f := fun f ↦ div_nonneg (hwt_nn f) hZG_pos.le
      have hp_sum : ∑ f : V → W, p f = 1 := by
        dsimp only [p]; rw [← Finset.sum_div, hwt_sum, div_self hZG_pos.ne']
      have hp_hom : ∀ f, p f ≠ 0 → IsRelHom G R f ∧
          (∀ u ∈ OF, 0 < Λ₁ (f u)) ∧ (∀ e ∈ EF, 0 < Λ₂ (f e)) := fun f hpf ↦ by
        have hwt_ne : wt f ≠ 0 := fun hw0 ↦ hpf (by simp [p, hw0])
        have hhom : IsRelHom G R f := by by_contra hnh; exact hwt_ne (by simp [wt, hnh])
        have hprod_ne : (∏ u ∈ OF, Λ₁ (f u)) * (∏ e ∈ EF, Λ₂ (f e)) ≠ 0 := by
          simpa [wt, hhom] using hwt_ne
        exact ⟨hhom,
          fun u hu ↦ lt_of_le_of_ne (hΛ₁ _)
            (Ne.symm (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hprod_ne) u hu)),
          fun e he ↦ lt_of_le_of_ne (hΛ₂ _)
            (Ne.symm (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod_ne) e he))⟩
      have hpoly : InformationTheory.IsPolymatroidRank (margEnt w₀ p) :=
        isPolymatroidRank_margEnt w₀ hp hp_sum
      have hent_univ : margEnt w₀ p Finset.univ = ∑ f : V → W, Real.negMulLog (p f) := by
        dsimp only [margEnt]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1; dsimp only [margProb]
        have hf : Finset.univ.filter (fun f ↦ coordTrunc w₀ Finset.univ f = y) = {y} := by
          ext f; simp [coordTrunc_univ]
        rw [hf, Finset.sum_singleton]
      have hlogZG : Real.log ZG =
          margEnt w₀ p (OF ∪ EF) + (∑ u ∈ OF, ∑ f : V → W, p f * Real.log (Λ₁ (f u))) +
            (∑ e ∈ EF, ∑ f : V → W, p f * Real.log (Λ₂ (f e))) := by
        rw [hOFEF_union, hent_univ, Finset.sum_comm (s := OF), Finset.sum_comm (s := EF)]
        have h1 : ∀ f : V → W, Real.negMulLog (p f) +
            (∑ u ∈ OF, p f * Real.log (Λ₁ (f u))) + (∑ e ∈ EF, p f * Real.log (Λ₂ (f e))) =
            p f * Real.log ZG := fun f ↦ by
          by_cases hpf : p f = 0
          · simp [hpf]
          · obtain ⟨hhom, hpos1, hpos2⟩ := hp_hom f hpf
            have hwt_pos : 0 < wt f :=
              lt_of_le_of_ne (hwt_nn f) (Ne.symm fun hw0 ↦ hpf (by simp [p, hw0]))
            have hlog_wt : Real.log (wt f) =
                (∑ u ∈ OF, Real.log (Λ₁ (f u))) + (∑ e ∈ EF, Real.log (Λ₂ (f e))) := by
              have hwt_eq : wt f = (∏ u ∈ OF, Λ₁ (f u)) * (∏ e ∈ EF, Λ₂ (f e)) := by simp [wt, hhom]
              rw [hwt_eq, Real.log_mul (Finset.prod_pos hpos1).ne' (Finset.prod_pos hpos2).ne',
                Real.log_prod fun u hu ↦ (hpos1 u hu).ne',
                Real.log_prod fun e he ↦ (hpos2 e he).ne']
            have hp_log : Real.log (p f) = Real.log (wt f) - Real.log ZG :=
              Real.log_div hwt_pos.ne' hZG_pos.ne'
            rw [← Finset.mul_sum, ← Finset.mul_sum, add_assoc, ← mul_add, ← hlog_wt]
            simp only [Real.negMulLog]
            rw [hp_log]; ring
        have hsum_eq :=
          Finset.sum_congr (rfl : (Finset.univ : Finset (V → W)) = Finset.univ) fun f _ ↦ h1 f
        simp only [Finset.sum_add_distrib] at hsum_eq
        rw [← Finset.sum_mul, hp_sum, one_mul] at hsum_eq
        linarith
      have hsh : (d : ℝ) * margEnt w₀ p OF ≤ ∑ e ∈ EF, margEnt w₀ p (N_O e) :=
        polymatroid_shearer_subset hpoly OF EF N_O (fun _ _ ↦ Finset.filter_subset _ _) d
          fun u hu ↦ (hN_E_card u hu).ge
      have hmdr : margEnt w₀ p (OF ∪ EF) - margEnt w₀ p OF ≤
          ∑ e ∈ EF, (margEnt w₀ p (insert e (N_O e)) - margEnt w₀ p (N_O e)) :=
        polymatroid_union_sub_le_sum_insert hpoly OF EF N_O fun _ _ ↦ Finset.filter_subset _ _
      have hL1_edge : (d : ℝ) * ∑ u ∈ OF, ∑ f : V → W, p f * Real.log (Λ₁ (f u)) =
          ∑ e ∈ EF, ∑ u ∈ N_O e, ∑ f : V → W, p f * Real.log (Λ₁ (f u)) := by
        let g : V → ℝ := fun u ↦ ∑ f : V → W, p f * Real.log (Λ₁ (f u))
        change (d : ℝ) * ∑ u ∈ OF, g u = ∑ e ∈ EF, ∑ u ∈ N_O e, g u
        have hrhs : ∑ e ∈ EF, ∑ u ∈ N_O e, g u =
            ∑ u ∈ OF, ((EF.filter fun e ↦ u ∈ N_O e).card : ℝ) * g u := by
          calc ∑ e ∈ EF, ∑ u ∈ N_O e, g u
              = ∑ e ∈ EF, ∑ u ∈ OF, if u ∈ N_O e then g u else 0 :=
                Finset.sum_congr rfl fun e _ ↦ by
                  rw [← Finset.sum_filter]; congr 1; ext u; simp [N_O]
            _ = ∑ u ∈ OF, ∑ e ∈ EF, if u ∈ N_O e then g u else 0 := Finset.sum_comm
            _ = ∑ u ∈ OF, ((EF.filter fun e ↦ u ∈ N_O e).card : ℝ) * g u :=
                Finset.sum_congr rfl fun u _ ↦ by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hrhs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu ↦ by rw [hN_E_card u hu]
      have hedge := fun e (he : e ∈ EF) ↦ edge_neighborhood_entropy_le_log_ZK R hΛ₁ hΛ₂
        w₀ hp hp_sum hp_hom he (hN_O_card e he)
      obtain ⟨e₀, he₀⟩ : EF.Nonempty := by
        have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        exact Finset.card_pos.mp (by dsimp only [EF]; omega)
      have hZK_pos : 0 < ZK := (hedge e₀ he₀).1
      have hsum_edges :
          ∑ e ∈ EF, (margEnt w₀ p (N_O e) +
            (d : ℝ) * (margEnt w₀ p (insert e (N_O e)) - margEnt w₀ p (N_O e)) +
            (∑ u ∈ N_O e, ∑ f : V → W, p f * Real.log (Λ₁ (f u))) +
            (d : ℝ) * (∑ f : V → W, p f * Real.log (Λ₂ (f e)))) ≤
          (EF.card : ℝ) * Real.log ZK := by
        refine (Finset.sum_le_sum fun e he ↦ (hedge e he).2).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hd_mdr := mul_le_mul_of_nonneg_left hmdr (Nat.cast_nonneg d)
      have hd_log : (d : ℝ) * Real.log ZG ≤ (EF.card : ℝ) * Real.log ZK := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_edges
        rw [hlogZG]
        linarith
      have h2d_log : ((2 * d : ℕ) : ℝ) * Real.log ZG ≤ (Fintype.card V : ℝ) * Real.log ZK := by
        have hcard_cast : (2 : ℝ) * (EF.card : ℝ) = (Fintype.card V : ℝ) := by
          dsimp only [EF]; exact_mod_cast hcard_EF
        calc ((2 * d : ℕ) : ℝ) * Real.log ZG
            = 2 * ((d : ℝ) * Real.log ZG) := by push_cast; ring
          _ ≤ 2 * ((EF.card : ℝ) * Real.log ZK) := mul_le_mul_of_nonneg_left hd_log zero_le_two
          _ = ((2 : ℝ) * (EF.card : ℝ)) * Real.log ZK := (mul_assoc _ _ _).symm
          _ = (Fintype.card V : ℝ) * Real.log ZK := by rw [hcard_cast]
      rw [← Real.log_pow, ← Real.log_pow] at h2d_log
      exact (Real.log_le_log_iff (pow_pos hZG_pos _) (pow_pos hZK_pos _)).mp h2d_log
    · have hZG0 : ZG = 0 := le_antisymm (not_lt.mp hZG_pos) hZG_nn
      rw [hZG0, zero_pow (by omega)]
      exact pow_nonneg hZK_nn _

/-- **Biweighted Galvin–Tetali Theorem (Fractional-Exponent Form)**: for every finite `d`-regular
(`0 < d`) bipartite graph `G` on `N = Fintype.card V` vertices with bipartition `(O, E)`, every
target relation `R : W → W → Prop`, and all nonnegative activities `Λ₁, Λ₂ ≥ 0`,
`biweightedHomPartition G O E R Λ₁ Λ₂ ≤ Z(K_{d,d}) ^ (N / (2d))`. -/
theorem biweightedHomPartition_le_rpow_completeBipartiteGraph [Fintype V] [Fintype W]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    {O E : Set V} (hbip : G.IsBipartiteWith O E) (R : W → W → Prop)
    {Λ₁ Λ₂ : W → ℝ} (hΛ₁ : ∀ w, 0 ≤ Λ₁ w) (hΛ₂ : ∀ w, 0 ≤ Λ₂ w) :
    biweightedHomPartition G O E R Λ₁ Λ₂ ≤
      (biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
        (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂) ^
        ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  set ZG := biweightedHomPartition G O E R Λ₁ Λ₂
  set ZK := biweightedHomPartition (completeBipartiteGraph (Fin d) (Fin d))
    (Set.range Sum.inl) (Set.range Sum.inr) R Λ₁ Λ₂
  have hZG_nn : 0 ≤ ZG := biweightedHomPartition_nonneg G O E R hΛ₁ hΛ₂
  have hZK_nn : 0 ≤ ZK :=
    biweightedHomPartition_nonneg (completeBipartiteGraph (Fin d) (Fin d)) _ _ R hΛ₁ hΛ₂
  have hpow := biweightedHomPartition_pow_le_completeBipartiteGraph hd hreg hbip R hΛ₁ hΛ₂
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hZG_nn (2 * d)) hpow (inv_pos.mpr h2d_pos).le
  have hlhs : (ZG ^ (2 * d)) ^ (2 * (d : ℝ))⁻¹ = ZG := by
    rw [← Real.rpow_natCast ZG (2 * d), ← Real.rpow_mul hZG_nn]
    have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [hcast, mul_inv_cancel₀ h2d_pos.ne', Real.rpow_one]
  have hrhs : (ZK ^ Fintype.card V) ^ (2 * (d : ℝ))⁻¹ =
      ZK ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
    rw [← Real.rpow_natCast ZK (Fintype.card V), ← Real.rpow_mul hZK_nn, div_eq_mul_inv]
  rwa [hlhs, hrhs] at hrpow

end GalvinTetaliProof

end PaperLib.SimpleGraph
