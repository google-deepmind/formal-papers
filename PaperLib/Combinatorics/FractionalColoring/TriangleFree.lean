module

public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Independence, Chromatic, and Fractional Chromatic Bounds for Triangle-Free Graphs

Elementary Shearer-type independence number bounds, Ajtai–Komlós–Szemerédi-type asymptotic
independence and chromatic bounds, and fractional chromatic number bounds for finite triangle-free
simple graphs.

## Main declarations

- `SimpleGraph.CliqueFree.isIndepSet_neighborSet`,
  `SimpleGraph.CliqueFree.isIndepSet_neighborFinset`: neighborhoods in triangle-free graphs are
  independent sets.
- `SimpleGraph.CliqueFree.indepNum_ge_avgDegree_log`: every nonempty finite triangle-free graph
  on `n` vertices with average degree `d` satisfies
  `α(G) ≥ (n / 5) * log (d + 10) / (d + 10)`.
- `SimpleGraph.CliqueFree.indepNum_ge_sqrt_mul_log`: every finite triangle-free graph on `n ≥ 2`
  vertices satisfies `α(G) ≥ (1 / 25) * √(n * log n)`.
- `SimpleGraph.CliqueFree.chromaticNumber_le_sqrt_div_log`,
  `SimpleGraph.CliqueFree.fractionalChromaticNumber_le_sqrt_div_log`: greedy coloring bound
  `χ_f(G) ≤ χ(G) ≤ 200 * √(n / log n)` for finite triangle-free graphs on `n ≥ 2` vertices.
- `SimpleGraph.CliqueFree.fractionalChromaticNumber_le_card_div_minDegree`: neighborhood fractional
  coloring bound `χ_f(G) ≤ |V(G)| / δ(G)` for triangle-free graphs with `δ(G) ≥ 1`.
- `SimpleGraph.CliqueFree.fractionalChromaticNumber_le_min_sqrt_div_log_div_minDegree`: combined
  bound `χ_f(G) ≤ 200 * min (√(n / log n)) (n / δ(G))`.
- `SimpleGraph.cycleGraph_four_cliqueFree_and_fractionalChromaticNumber_le`,
  `SimpleGraph.cycleGraph_five_cliqueFree_and_fractionalChromaticNumber_eq`: non-vacuity and
  sharpness witnesses on `cycleGraph 4` and `cycleGraph 5`.

All results are proved under standard Lean axioms.

## References

* Stijn Cambie, Wouter Cames van Batenburg, Ewan Davies, Ross J. Kang, *Packing list‐colorings*,
  arXiv:2110.05230 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Auxiliary Shearer function and analytic inequalities -/

private noncomputable def shearerAux (x : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.log (x + 10) / (x + 10)

private noncomputable def shearerAuxDeriv (x : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (1 - Real.log (x + 10)) / (x + 10) ^ 2

private lemma exp_two_lt_ten : Real.exp 2 < 10 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith [Real.exp_pos 1]

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith

private lemma two_lt_log_add_ten {x : ℝ} (hx : 0 ≤ x) : 2 < Real.log (x + 10) := by
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) (by linarith [exp_two_lt_ten])

private lemma log_add_ten_le {x : ℝ} (hx : 0 ≤ x) : Real.log (x + 10) ≤ (x + 10) / 4 + 1 := by
  have hu : (0 : ℝ) < x + 10 := by linarith
  have h1 : Real.log ((x + 10) / 4) ≤ (x + 10) / 4 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hu.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h1
  have hlog4 : Real.log 4 < 2 := by
    rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) four_lt_exp_two
  linarith

private lemma hasDerivAt_shearerAux {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt shearerAux (shearerAuxDeriv x) x := by
  have hu : x + 10 ≠ 0 := by linarith
  have hadd : HasDerivAt (fun t : ℝ ↦ t + 10) 1 x := (hasDerivAt_id x).add_const 10
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + 10)) (1 / (x + 10)) x := by
    simpa [one_div] using hadd.log hu
  have hmul : HasDerivAt shearerAux
      ((1 / 5 : ℝ) * ((1 / (x + 10) * (x + 10) - Real.log (x + 10) * 1) / (x + 10) ^ 2)) x := by
    have h := (hlog.div hadd hu).const_mul (1 / 5 : ℝ)
    convert h using 1
    ext t
    simp [shearerAux, mul_div_assoc]
  convert hmul using 1
  unfold shearerAuxDeriv
  field_simp [hu]

private lemma shearerAuxDeriv_neg {x : ℝ} (hx : 0 ≤ x) : shearerAuxDeriv x < 0 := by
  unfold shearerAuxDeriv
  exact div_neg_of_neg_of_pos (by linarith [two_lt_log_add_ten hx]) (by positivity)

private lemma hasDerivAt_shearerAuxDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt shearerAuxDeriv
      ((1 / 5 : ℝ) * (2 * Real.log (x + 10) - 3) / (x + 10) ^ 3) x := by
  have hu : x + 10 ≠ 0 := by linarith
  have hadd : HasDerivAt (fun t : ℝ ↦ t + 10) 1 x := (hasDerivAt_id x).add_const 10
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + 10)) (1 / (x + 10)) x := by
    simpa [one_div] using hadd.log hu
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.log (t + 10)) (-(1 / (x + 10))) x := by
    have h := hlog.neg.const_add (1 : ℝ)
    convert h using 1
  have hden : HasDerivAt (fun t : ℝ ↦ (t + 10) ^ 2) (2 * (x + 10)) x := by
    have h := hadd.pow 2
    convert h using 1
    ring
  have hmul : HasDerivAt shearerAuxDeriv
      ((1 / 5 : ℝ) * ((-(1 / (x + 10)) * (x + 10) ^ 2 -
          (1 - Real.log (x + 10)) * (2 * (x + 10))) / ((x + 10) ^ 2) ^ 2)) x := by
    have h := (hnum.div hden (pow_ne_zero 2 hu)).const_mul (1 / 5 : ℝ)
    convert h using 1
    ext t
    simp [shearerAuxDeriv, mul_div_assoc]
  convert hmul using 1
  field_simp [hu]
  ring

private lemma strictMonoOn_shearerAuxDeriv : StrictMonoOn shearerAuxDeriv (Set.Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro x hx; exact (hasDerivAt_shearerAuxDeriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_shearerAuxDeriv (le_of_lt hx0)).deriv]
    exact div_pos (by linarith [two_lt_log_add_ten (le_of_lt hx0)]) (by positivity)

private lemma strictAntiOn_shearerAux : StrictAntiOn shearerAux (Set.Ici (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro x hx; exact (hasDerivAt_shearerAux hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_shearerAux (le_of_lt hx0)).deriv]
    exact shearerAuxDeriv_neg (le_of_lt hx0)

private lemma shearerAux_tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shearerAux x + (y - x) * shearerAuxDeriv x ≤ shearerAux y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerAux shearerAuxDeriv hxy
      (fun t ht ↦ (hasDerivAt_shearerAux (le_trans hx ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_shearerAux (le_trans hx (le_of_lt ht.1)))
    have hmono := strictMonoOn_shearerAuxDeriv hx (le_trans hx (le_of_lt hc.1)) hc.1
    have hsub : 0 < y - x := sub_pos.mpr hxy
    have hmul := mul_lt_mul_of_pos_left hmono hsub
    rw [hslope, mul_div_cancel₀ _ hsub.ne'] at hmul
    linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerAux shearerAuxDeriv hyx
      (fun t ht ↦ (hasDerivAt_shearerAux (le_trans hy ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_shearerAux (le_trans hy (le_of_lt ht.1)))
    have hmono := strictMonoOn_shearerAuxDeriv (le_trans hy (le_of_lt hc.1)) hx hc.2
    have hsub : 0 < x - y := sub_pos.mpr hyx
    have hmul := mul_lt_mul_of_pos_left hmono hsub
    rw [hslope, mul_div_cancel₀ _ hsub.ne'] at hmul
    linarith

private lemma shearerAux_diff_ineq {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) * shearerAux x + (x ^ 2 - x) * shearerAuxDeriv x ≤ 1 := by
  unfold shearerAux shearerAuxDeriv
  set u : ℝ := x + 10
  have hu : 10 ≤ u := by simp [u]; linarith
  have hupos : 0 < u := by linarith
  have hlog : Real.log u ≤ u / 4 + 1 := log_add_ten_le hx
  have hx_eq : x = u - 10 := by simp [u]
  rw [hx_eq]
  have hcomb :
      (u - 10 + 1) * ((1 / 5 : ℝ) * Real.log u / u) +
          ((u - 10) ^ 2 - (u - 10)) * ((1 / 5 : ℝ) * (1 - Real.log u) / u ^ 2) =
        ((u ^ 2 - 21 * u + 110) + (12 * u - 110) * Real.log u) / (5 * u ^ 2) := by
    field_simp [hupos.ne']; ring
  rw [hcomb, div_le_one (by positivity)]
  nlinarith

/-! ### Neighborhood independence and triangle-free deletion identities -/

/-- In a triangle-free graph, the neighborhood of every vertex is an independent set. -/
theorem CliqueFree.isIndepSet_neighborSet {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) (v : V) : G.IsIndepSet (G.neighborSet v) := by
  classical
  intro x hx y hy hxy hadj
  refine htf {v, x, y} ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hx
    · exact hy
    · exact hx.symm
    · exact absurd rfl hab
    · exact hadj
    · exact hy.symm
    · exact hadj.symm
    · exact absurd rfl hab
  · have hvx : v ≠ x := G.ne_of_adj hx
    have hvy : v ≠ y := G.ne_of_adj hy
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy]
    · simp [hvx, hvy]

/-- In a finite-degree triangle-free graph, the neighbor finset of every vertex is an independent
set. -/
theorem CliqueFree.isIndepSet_neighborFinset {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) (v : V) [Fintype (G.neighborSet v)] :
    G.IsIndepSet (G.neighborFinset v : Set V) := by
  simpa [SimpleGraph.coe_neighborFinset] using htf.isIndepSet_neighborSet v

private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (h : G.CliqueFree n) (s : Set V) : (G.induce s).CliqueFree n := by
  intro t ht
  refine h (t.map (Function.Embedding.subtype (· ∈ s))) ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ht.isClique hx hy (fun hxy ↦ hab (congrArg Subtype.val hxy))
  · rw [Finset.card_map]
    exact ht.card_eq

private lemma degree_le_indepNum_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3) (v : V) :
    G.degree v ≤ G.indepNum := by
  have hle : ((G.neighborFinset v).card : ℝ) ≤ (G.indepNum : ℝ) := by
    rw [← SimpleGraph.weightedIndepNum_const_one]
    simpa using SimpleGraph.sum_le_weightedIndepNum (G := G) (w := fun _ ↦ (1 : ℝ))
      (SimpleGraph.mem_indepSets_iff.mpr (htf.isIndepSet_neighborFinset v))
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  exact_mod_cast hle

private def nonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w)

private lemma nonNeighbors_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Disjoint (nonNeighbors G v) {v} ∧
      Disjoint (nonNeighbors G v ∪ {v}) (G.neighborFinset v) ∧
      (nonNeighbors G v ∪ {v}) ∪ G.neighborFinset v = Finset.univ := by
  refine ⟨Finset.disjoint_singleton_right.mpr (by simp [nonNeighbors]), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro w hw hwn
    rw [SimpleGraph.mem_neighborFinset] at hwn
    simp only [nonNeighbors, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hw
    rcases hw with ⟨_, hna⟩ | rfl
    · exact hna hwn
    · exact G.loopless.irrefl w hwn
  · ext w
    simp only [nonNeighbors, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, SimpleGraph.mem_neighborFinset, iff_true]
    by_cases hwv : w = v
    · exact Or.inl (Or.inr hwv)
    · by_cases hadj : G.Adj v w
      · exact Or.inr hadj
      · exact Or.inl (Or.inl ⟨hwv, hadj⟩)

private lemma card_nonNeighbors_add_degree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (nonNeighbors G v).card + 1 + G.degree v = Fintype.card V := by
  obtain ⟨hd1, hd2, hunion⟩ := nonNeighbors_partition G v
  have hcard : ((nonNeighbors G v ∪ {v}) ∪ G.neighborFinset v).card = Fintype.card V := by
    rw [hunion, Finset.card_univ]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

private lemma indepNum_nonNeighbors_add_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    1 + (G.induce (nonNeighbors G v : Set V)).indepNum ≤ G.indepNum := by
  classical
  set S : Finset V := nonNeighbors G v
  obtain ⟨I, hI, hIcard⟩ :=
    (G.induce (S : Set V)).exists_mem_indepSets_sum_eq_weightedIndepNum (fun _ ↦ (1 : ℝ))
  rw [SimpleGraph.weightedIndepNum_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hIcard
  have hIcard_nat : I.card = (G.induce (S : Set V)).indepNum := by exact_mod_cast hIcard
  have hIind : (G.induce (S : Set V)).IsIndepSet (I : Set S) := SimpleGraph.mem_indepSets_iff.mp hI
  let J : Finset V := insert v (I.map (Function.Embedding.subtype _))
  have hvnot : v ∉ I.map (Function.Embedding.subtype _) := by
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
    intro x _ hx
    have hxS : x.val ∈ S := x.property
    simp only [S, nonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
    exact hxS.1 hx
  have hJind : G.IsIndepSet (J : Set V) := by
    intro a ha b hb hab hadj
    simp only [J, Finset.coe_insert, Finset.coe_map, Function.Embedding.coe_subtype,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    · exact hab rfl
    · have hyS : y.val ∈ S := y.property
      simp only [S, nonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
      exact hyS.2 hadj
    · have hxS : x.val ∈ S := x.property
      simp only [S, nonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
      exact hxS.2 hadj.symm
    · exact hIind hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj
  have hJcard : J.card = 1 + (G.induce (S : Set V)).indepNum := by
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_map, hIcard_nat, add_comm]
  have hle : (J.card : ℝ) ≤ (G.indepNum : ℝ) := by
    rw [← SimpleGraph.weightedIndepNum_const_one]
    simpa using SimpleGraph.sum_le_weightedIndepNum (G := G) (w := fun _ ↦ (1 : ℝ))
      (SimpleGraph.mem_indepSets_iff.mpr hJind)
  rw [hJcard] at hle
  exact_mod_cast hle

private lemma degree_induce_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : S) :
    (G.induce (S : Set V)).degree w = (G.neighborFinset w.val ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : ((G.induce (S : Set V)).neighborFinset w).map (Function.Embedding.subtype _) =
      G.neighborFinset w.val ∩ S := by
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
      Finset.mem_inter, SimpleGraph.induce_adj]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
    · rintro ⟨hadj, hyS⟩
      exact ⟨⟨y, hyS⟩, hadj, rfl⟩
  rw [← hmap, Finset.card_map]

private lemma sum_degree_induce_nonNeighbors_add_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3) (v : V) :
    (∑ w : nonNeighbors G v, (G.induce (nonNeighbors G v : Set V)).degree w) +
        2 * ∑ u ∈ G.neighborFinset v, G.degree u =
      ∑ x : V, G.degree x := by
  set S : Finset V := nonNeighbors G v
  set N : Finset V := G.neighborFinset v
  obtain ⟨hd1, hd2, hunion⟩ := nonNeighbors_partition G v
  have hdSN : Disjoint S N := Disjoint.mono_left Finset.subset_union_left hd2
  have hsplit : ∑ x : V, G.degree x =
      (∑ x ∈ S, G.degree x) + G.degree v + ∑ u ∈ N, G.degree u := by
    calc ∑ x : V, G.degree x
        = ∑ x ∈ (S ∪ {v}) ∪ N, G.degree x := by rw [hunion]
      _ = ∑ x ∈ S ∪ {v}, G.degree x + ∑ u ∈ N, G.degree u := Finset.sum_union hd2
      _ = (∑ x ∈ S, G.degree x) + G.degree v + ∑ u ∈ N, G.degree u := by
        rw [Finset.sum_union hd1, Finset.sum_singleton]
  have hdegS : ∀ w : S,
      G.degree w.val = (G.induce (S : Set V)).degree w + (G.neighborFinset w.val ∩ N).card := by
    intro w
    rw [degree_induce_eq_card_inter, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset w.val ∩ S) (G.neighborFinset w.val ∩ N) :=
      hdSN.mono Finset.inter_subset_right Finset.inter_subset_right
    have heq : G.neighborFinset w.val =
        (G.neighborFinset w.val ∩ S) ∪ (G.neighborFinset w.val ∩ N) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        have hy : y ∈ (S ∪ {v}) ∪ N := by rw [hunion]; exact Finset.mem_univ y
        simp only [Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with (hyS | rfl) | hyN
        · exact Or.inl ⟨hadj, hyS⟩
        · have hwS : w.val ∈ S := w.property
          simp only [S, nonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
          exact absurd hadj.symm hwS.2
        · exact Or.inr ⟨hadj, hyN⟩
      · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
    calc (G.neighborFinset w.val).card
        = ((G.neighborFinset w.val ∩ S) ∪ (G.neighborFinset w.val ∩ N)).card :=
            congrArg Finset.card heq
      _ = (G.neighborFinset w.val ∩ S).card + (G.neighborFinset w.val ∩ N).card :=
          Finset.card_union_of_disjoint hdisj
  have hsumS : ∑ x ∈ S, G.degree x =
      (∑ w : S, (G.induce (S : Set V)).degree w) + ∑ x ∈ S, (G.neighborFinset x ∩ N).card := by
    rw [← Finset.sum_coe_sort S (fun x ↦ G.degree x),
      ← Finset.sum_coe_sort S (fun x ↦ (G.neighborFinset x ∩ N).card), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ ↦ hdegS w)
  have hcross : ∑ x ∈ S, (G.neighborFinset x ∩ N).card =
      ∑ u ∈ N, (G.neighborFinset u ∩ S).card := by
    have hl : ∀ x ∈ S, (G.neighborFinset x ∩ N).card =
        ∑ u ∈ N, if G.Adj x u then 1 else 0 := by
      intro x _
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hr : ∀ u ∈ N, (G.neighborFinset u ∩ S).card =
        ∑ x ∈ S, if G.Adj u x then 1 else 0 := by
      intro u _
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by simp [G.adj_comm]
  have hdegN : ∀ u ∈ N, G.degree u = (G.neighborFinset u ∩ S).card + 1 := by
    intro u hu
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset u ∩ S) {v} :=
      hd1.mono_left Finset.inter_subset_right
    have heq : G.neighborFinset u = (G.neighborFinset u ∩ S) ∪ {v} := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton]
      constructor
      · intro hadj
        have hy : y ∈ (S ∪ {v}) ∪ N := by rw [hunion]; exact Finset.mem_univ y
        simp only [Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with (hyS | rfl) | hyN
        · exact Or.inl ⟨hadj, hyS⟩
        · exact Or.inr rfl
        · exact absurd hadj (htf.isIndepSet_neighborFinset v hu hyN (G.ne_of_adj hadj))
      · rintro (⟨hadj, _⟩ | rfl)
        · exact hadj
        · exact hvu.symm
    calc (G.neighborFinset u).card
        = ((G.neighborFinset u ∩ S) ∪ {v}).card := congrArg Finset.card heq
      _ = (G.neighborFinset u ∩ S).card + 1 := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hsumN : ∑ u ∈ N, G.degree u = (∑ u ∈ N, (G.neighborFinset u ∩ S).card) + G.degree v := by
    calc ∑ u ∈ N, G.degree u
        = ∑ u ∈ N, ((G.neighborFinset u ∩ S).card + 1) := Finset.sum_congr rfl hdegN
      _ = (∑ u ∈ N, (G.neighborFinset u ∩ S).card) + N.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = (∑ u ∈ N, (G.neighborFinset u ∩ S).card) + G.degree v := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
  omega

private lemma sum_neighborFinset_degree_eq_sum_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) = ∑ u : V, (G.degree u : ℝ) ^ 2 := by
  classical
  have h1 : ∀ v : V, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      ∑ u : V, if G.Adj v u then (G.degree u : ℝ) else 0 := by
    intro v
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h2 : ∑ v : V, (if G.Adj v u then (G.degree u : ℝ) else 0) =
      ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext v
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [h2, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]

/-! ### Part 1: Shearer-type independence number bound -/

private lemma indepNum_ge_avgDegree_log_aux.{u} :
    ∀ N : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = N → G.CliqueFree 3 →
      (Fintype.card V : ℝ) * shearerAux ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)) ≤
        (G.indepNum : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ _ G _ hN htf
    let : DecidableEq V := Classical.decEq V
    set n : ℝ := (Fintype.card V : ℝ)
    set D : ℝ := ∑ v : V, (G.degree v : ℝ)
    set d : ℝ := D / n
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := V))
    have hD_nonneg : 0 ≤ D := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
    have hd_nonneg : 0 ≤ d := div_nonneg hD_nonneg hn_pos.le
    have hnd : n * d = D := mul_div_cancel₀ D hn_pos.ne'
    have hstep : ∀ v : V,
        let S := nonNeighbors G v
        let Gv := G.induce (S : Set V)
        let nv : ℝ := (S.card : ℝ)
        let Dv : ℝ := ∑ w : S, (Gv.degree w : ℝ)
        1 + nv * shearerAux d + (Dv - nv * d) * shearerAuxDeriv d ≤ (G.indepNum : ℝ) := by
      intro v
      set S : Finset V := nonNeighbors G v
      set Gv := G.induce (S : Set V)
      set nv : ℝ := (S.card : ℝ)
      set Dv : ℝ := ∑ w : S, (Gv.degree w : ℝ)
      have hind : (1 : ℝ) + (Gv.indepNum : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast indepNum_nonNeighbors_add_one_le G v
      suffices hGv : nv * shearerAux d + (Dv - nv * d) * shearerAuxDeriv d ≤ (Gv.indepNum : ℝ) by
        linarith
      by_cases hScard : S.card = 0
      · have hnv0 : nv = 0 := by simp [nv, hScard]
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
        have hDv0 : Dv = 0 := by
          have : IsEmpty S := by rw [hSempty]; infer_instance
          simp [Dv]
        rw [hnv0, hDv0]
        simp only [zero_mul, sub_zero, add_zero]
        exact Nat.cast_nonneg _
      · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hScard
        have hSne : Nonempty S := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hSpos
          exact ⟨⟨x, hx⟩⟩
        have hSlt : S.card < N := by
          have hsum : S.card + 1 + G.degree v = N := by
            rw [← hN]
            exact card_nonNeighbors_add_degree_add_one G v
          omega
        have hcardS : Fintype.card S = S.card := Fintype.card_coe S
        have htfv : Gv.CliqueFree 3 := cliqueFree_induce htf (S : Set V)
        have hIH := ih S.card hSlt (V := S) (G := Gv) hcardS htfv
        rw [hcardS] at hIH
        have hnv_pos : 0 < nv := Nat.cast_pos.mpr hSpos
        have hDv_nonneg : 0 ≤ Dv := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
        set dv : ℝ := Dv / nv
        have hdv_nonneg : 0 ≤ dv := div_nonneg hDv_nonneg hnv_pos.le
        have htan := shearerAux_tangent_le hd_nonneg hdv_nonneg
        have hmul := mul_le_mul_of_nonneg_left htan hnv_pos.le
        have hrewrite : nv * (shearerAux d + (dv - d) * shearerAuxDeriv d) =
            nv * shearerAux d + (Dv - nv * d) * shearerAuxDeriv d := by
          have hnvdv : nv * dv = Dv := mul_div_cancel₀ Dv hnv_pos.ne'
          calc nv * (shearerAux d + (dv - d) * shearerAuxDeriv d)
              = nv * shearerAux d + (nv * dv - nv * d) * shearerAuxDeriv d := by ring
            _ = nv * shearerAux d + (Dv - nv * d) * shearerAuxDeriv d := by rw [hnvdv]
        linarith
    have hsum_step :
        ∑ v : V, (1 + ((nonNeighbors G v).card : ℝ) * shearerAux d +
            ((∑ w : nonNeighbors G v,
                ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) -
              ((nonNeighbors G v).card : ℝ) * d) * shearerAuxDeriv d) ≤
          ∑ _v : V, (G.indepNum : ℝ) :=
      Finset.sum_le_sum (fun v _ ↦ hstep v)
    have hnv_eq : ∀ v : V, ((nonNeighbors G v).card : ℝ) = n - 1 - (G.degree v : ℝ) := by
      intro v
      have h := card_nonNeighbors_add_degree_add_one G v
      have hr : ((nonNeighbors G v).card : ℝ) + 1 + (G.degree v : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast h
      linarith
    have hDv_eq : ∀ v : V,
        (∑ w : nonNeighbors G v, ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) =
          D - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
      intro v
      have h := sum_degree_induce_nonNeighbors_add_two_mul htf v
      have hr : (∑ w : nonNeighbors G v, ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) +
          2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) = ∑ x : V, (G.degree x : ℝ) := by
        exact_mod_cast h
      linarith
    have hsum_nv : ∑ v : V, ((nonNeighbors G v).card : ℝ) = n * (n - 1 - d) := by
      simp_rw [hnv_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (n - 1) - D = n * (n - 1 - d)
      rw [← hnd]
      ring
    have hsum_Dv :
        ∑ v : V, (∑ w : nonNeighbors G v, ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) =
          n * D - 2 * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
      simp_rw [hDv_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, sum_neighborFinset_degree_eq_sum_sq]
    have hcs : n * d ^ 2 ≤ ∑ u : V, (G.degree u : ℝ) ^ 2 := by
      have hsq : D ^ 2 ≤ n * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
        simpa [D, n] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
          (f := fun u : V ↦ (G.degree u : ℝ))
      rw [← hnd] at hsq
      nlinarith
    have hsum_diff :
        ∑ v : V, ((∑ w : nonNeighbors G v,
            ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) -
          ((nonNeighbors G v).card : ℝ) * d) ≤ -(n * (d ^ 2 - d)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_Dv, hsum_nv, ← hnd]
      nlinarith
    have hderiv_neg : shearerAuxDeriv d < 0 := shearerAuxDeriv_neg hd_nonneg
    have hsum_deriv :
        -(n * (d ^ 2 - d)) * shearerAuxDeriv d ≤
          (∑ v : V, ((∑ w : nonNeighbors G v,
              ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) -
            ((nonNeighbors G v).card : ℝ) * d)) * shearerAuxDeriv d :=
      mul_le_mul_of_nonpos_right hsum_diff hderiv_neg.le
    have hlhs_expand :
        ∑ v : V, (1 + ((nonNeighbors G v).card : ℝ) * shearerAux d +
            ((∑ w : nonNeighbors G v,
                ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) -
              ((nonNeighbors G v).card : ℝ) * d) * shearerAuxDeriv d) =
          n + n * (n - 1 - d) * shearerAux d +
            (∑ v : V, ((∑ w : nonNeighbors G v,
                ((G.induce (nonNeighbors G v : Set V)).degree w : ℝ)) -
              ((nonNeighbors G v).card : ℝ) * d)) * shearerAuxDeriv d := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Finset.sum_mul, hsum_nv]
    have hrhs_expand : ∑ _v : V, (G.indepNum : ℝ) = n * (G.indepNum : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hlhs_expand, hrhs_expand] at hsum_step
    have hdiff := shearerAux_diff_ineq hd_nonneg
    have hfin : n * (n * shearerAux d) ≤ n * (G.indepNum : ℝ) := by
      have h1 : n + n * (n - 1 - d) * shearerAux d - n * (d ^ 2 - d) * shearerAuxDeriv d ≤
          n * (G.indepNum : ℝ) := by linarith
      have h2 : n * (n * shearerAux d) ≤
          n + n * (n - 1 - d) * shearerAux d - n * (d ^ 2 - d) * shearerAuxDeriv d := by
        nlinarith
      linarith
    exact le_of_mul_le_mul_left hfin hn_pos

/-- Every nonempty finite triangle-free graph `G` on `n` vertices with average degree
`d = (∑ v, G.degree v) / n` satisfies `α(G) ≥ (n / 5) * log (d + 10) / (d + 10)`. -/
theorem CliqueFree.indepNum_ge_avgDegree_log {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3) :
    let n : ℝ := (Fintype.card V : ℝ)
    let d : ℝ := (∑ v : V, (G.degree v : ℝ)) / n
    (n / 5) * Real.log (d + 10) / (d + 10) ≤ (G.indepNum : ℝ) := by
  classical
  dsimp only
  have h := indepNum_ge_avgDegree_log_aux (Fintype.card V) (G := G) rfl htf
  unfold shearerAux at h
  convert h using 1
  ring

/-! ### Part 2: Asymptotic independence number bound `α(G) ≥ (1 / 25) * √(n * log n)` -/

private lemma exp_three_gt_sixteen : (16 : ℝ) < Real.exp 3 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [h3]
  nlinarith

private lemma exp_four_lt_hundred : Real.exp 4 < 100 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hsq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith [Real.exp_pos 1]
  rw [h4, h2]
  nlinarith [Real.exp_pos 1]

private lemma exp_five_gt_hundred : (100 : ℝ) < Real.exp 5 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h5 : Real.exp 5 = Real.exp 2 * Real.exp 2 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [h5, h2]
  have hsq : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
  have h4 : (53 : ℝ) < (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by nlinarith
  nlinarith

/-- Every finite triangle-free graph `G` on `n ≥ 2` vertices has independence number at least
`(1 / 25) * √(n * log n)`. -/
theorem CliqueFree.indepNum_ge_sqrt_mul_log {V : Type*} [Fintype V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    (1 / 25 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
      (G.indepNum : ℝ) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  by_cases hsmall : Fintype.card V ≤ 100
  · have hn100 : n ≤ 100 := Nat.cast_le_ofNat.mpr hsmall
    have hlog5 : Real.log n < 5 := by
      calc Real.log n ≤ Real.log 100 := Real.log_le_log (by linarith) hn100
        _ < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) exp_five_gt_hundred
        _ = 5 := Real.log_exp 5
    have hprod : n * Real.log n ≤ 25 ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (n * Real.log n) ≤ 25 := by
      calc Real.sqrt (n * Real.log n) ≤ Real.sqrt (25 ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 25 := Real.sqrt_sq (by norm_num)
    have hind1 : (1 : ℝ) ≤ (G.indepNum : ℝ) := by
      exact_mod_cast G.one_le_indepNum_of_nonempty
    linarith
  · push Not at hsmall
    have hn100 : (100 : ℝ) < n := Nat.ofNat_lt_cast.mpr hsmall
    have hlog4 : 4 < Real.log n := by
      rw [← Real.log_exp 4]
      exact Real.log_lt_log (Real.exp_pos 4) (lt_trans exp_four_lt_hundred hn100)
    set M : ℝ := Real.sqrt (n * Real.log n)
    have hprod_pos : 0 < n * Real.log n := by positivity
    have hM20 : 20 < M := by
      have h400 : (20 : ℝ) ^ 2 < n * Real.log n := by nlinarith
      calc (20 : ℝ) = Real.sqrt (20 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (n * Real.log n) := Real.sqrt_lt_sqrt (by norm_num) h400
    have hM_pos : 0 < M := by linarith
    set d : ℝ := (∑ v : V, (G.degree v : ℝ)) / n
    have hd_nonneg : 0 ≤ d := div_nonneg (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _))
      (by linarith)
    have hd_le_indep : d ≤ (G.indepNum : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < n)]
      calc ∑ v : V, (G.degree v : ℝ)
          ≤ ∑ _v : V, (G.indepNum : ℝ) :=
            Finset.sum_le_sum (fun v _ ↦ by exact_mod_cast degree_le_indepNum_of_cliqueFree htf v)
        _ = (G.indepNum : ℝ) * n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    by_cases hdM : (1 / 25 : ℝ) * M ≤ d
    · exact le_trans hdM hd_le_indep
    · push Not at hdM
      have hd_le_M : d ≤ M := by linarith
      have hshearer : n * shearerAux d ≤ (G.indepNum : ℝ) := by
        have h := htf.indepNum_ge_avgDegree_log
        unfold shearerAux
        dsimp only at h
        convert h using 1
        ring
      have hanti : shearerAux M ≤ shearerAux d := by
        rcases eq_or_lt_of_le hd_le_M with heq | hlt
        · rw [heq]
        · exact (strictAntiOn_shearerAux hd_nonneg hM_pos.le hlt).le
      have hstep1 : n * shearerAux M ≤ (G.indepNum : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hanti (by linarith)) hshearer
      have hsqrtn_le_M : Real.sqrt n ≤ M := by
        apply Real.sqrt_le_sqrt
        nlinarith
      have hlogM : (1 / 2 : ℝ) * Real.log n ≤ Real.log (M + 10) := by
        have h1 : Real.log (Real.sqrt n) ≤ Real.log (M + 10) :=
          Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (by linarith)
        rw [Real.log_sqrt (by linarith)] at h1
        linarith
      have hM10 : M + 10 ≤ 2 * M := by linarith
      have hstep2 : (1 / 20 : ℝ) * M ≤ n * shearerAux M := by
        unfold shearerAux
        have hMsq : M * M = n * Real.log n := Real.mul_self_sqrt hprod_pos.le
        have hdiv : ((1 / 2 : ℝ) * Real.log n) / (2 * M) ≤ Real.log (M + 10) / (M + 10) := by
          calc ((1 / 2 : ℝ) * Real.log n) / (2 * M)
              ≤ ((1 / 2 : ℝ) * Real.log n) / (M + 10) :=
                div_le_div_of_nonneg_left (by positivity) (by linarith) hM10
            _ ≤ Real.log (M + 10) / (M + 10) :=
                div_le_div_of_nonneg_right hlogM (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ n * (1 / 5 : ℝ) by positivity)
        have hsimp_lhs : n * (1 / 5 : ℝ) * (((1 / 2 : ℝ) * Real.log n) / (2 * M)) =
            (1 / 20 : ℝ) * M := by
          field_simp [hM_pos.ne']
          linarith [hMsq]
        have hsimp_rhs : n * (1 / 5 : ℝ) * (Real.log (M + 10) / (M + 10)) =
            n * ((1 / 5 : ℝ) * Real.log (M + 10) / (M + 10)) := by ring
        linarith
      linarith

/-! ### Part 3: Greedy chromatic number bound `χ(G) ≤ 200 * √(n / log n)` -/

private noncomputable def sqrtDivLog (x : ℝ) : ℝ :=
  Real.sqrt (x / Real.log x)

private lemma hasDerivAt_sqrtDivLog {x : ℝ} (hx : 16 ≤ x) :
    HasDerivAt sqrtDivLog
      (((Real.log x - 1) / (Real.log x) ^ 2) / (2 * Real.sqrt (x / Real.log x))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog2 : 2 < Real.log x := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (by linarith [exp_two_lt_ten])
  have hlog0 : Real.log x ≠ 0 := by linarith
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.log t) ((Real.log x - 1) / (Real.log x) ^ 2) x := by
    have h := (hasDerivAt_id x).div (Real.hasDerivAt_log hx0) hlog0
    have hfun : (id / Real.log : ℝ → ℝ) = fun t ↦ t / Real.log t := rfl
    rw [hfun] at h
    convert h using 1
    simp only [id_eq]
    field_simp [hx0, hlog0]
  have hq0 : x / Real.log x ≠ 0 := div_ne_zero hx0 hlog0
  have hcomp := (Real.hasDerivAt_sqrt hq0).comp x hdiv
  have hfun2 : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun t : ℝ ↦ t / Real.log t) = sqrtDivLog := rfl
  rw [hfun2] at hcomp
  convert hcomp using 1
  ring

private lemma sqrtDivLog_step_lower {m Δ : ℝ} (hmΔ : 16 ≤ m - Δ) (hΔ : 0 < Δ)
    (hΔ_lb : (1 / 25 : ℝ) * Real.sqrt (m * Real.log m) ≤ Δ) :
    1 / 100 ≤ sqrtDivLog m - sqrtDivLog (m - Δ) := by
  have hlt : m - Δ < m := by linarith
  have hm16 : 16 ≤ m := by linarith
  have hlogm_pos : 0 < Real.log m := by
    have h2 : 2 < Real.log m := by
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) (by linarith [exp_two_lt_ten])
    linarith
  have hsqrtm_pos : 0 < Real.sqrt (m * Real.log m) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope sqrtDivLog
    (fun t ↦ ((Real.log t - 1) / (Real.log t) ^ 2) / (2 * Real.sqrt (t / Real.log t))) hlt
    (fun t ht ↦ (hasDerivAt_sqrtDivLog (le_trans hmΔ ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_sqrtDivLog (le_trans hmΔ (le_of_lt ht.1)))
  have hc16 : 16 ≤ c := le_trans hmΔ (le_of_lt hc.1)
  have hcm : c ≤ m := le_of_lt hc.2
  have hlogc2 : 2 < Real.log c := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (by linarith [exp_two_lt_ten])
  have hlogc_pos : 0 < Real.log c := by linarith
  have hlogc_le : Real.log c ≤ Real.log m := Real.log_le_log (by linarith) hcm
  have hsqrt_id : Real.sqrt (c / Real.log c) * Real.log c = Real.sqrt (c * Real.log c) := by
    have hl : 0 ≤ Real.sqrt (c / Real.log c) * Real.log c := by positivity
    have hr : 0 ≤ Real.sqrt (c * Real.log c) := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq hl, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    field_simp [hlogc_pos.ne']
  have hsqrtc_pos : 0 < Real.sqrt (c * Real.log c) := Real.sqrt_pos.mpr (by positivity)
  have hsqrtc_le : Real.sqrt (c * Real.log c) ≤ Real.sqrt (m * Real.log m) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul hcm hlogc_le hlogc_pos.le (by linarith)
  have hderiv_lb : 1 / (4 * Real.sqrt (m * Real.log m)) ≤
      ((Real.log c - 1) / (Real.log c) ^ 2) / (2 * Real.sqrt (c / Real.log c)) := by
    have hnum : Real.log c / 2 ≤ Real.log c - 1 := by linarith
    have hq_pos : 0 < Real.sqrt (c / Real.log c) := Real.sqrt_pos.mpr (by positivity)
    have hrew : ((Real.log c - 1) / (Real.log c) ^ 2) / (2 * Real.sqrt (c / Real.log c)) =
        ((Real.log c - 1) / Real.log c) / (2 * Real.sqrt (c * Real.log c)) := by
      rw [← hsqrt_id]
      field_simp [hlogc_pos.ne', hq_pos.ne']
    rw [hrew]
    have hfrac : (1 / 2 : ℝ) ≤ (Real.log c - 1) / Real.log c := by
      rw [le_div_iff₀ hlogc_pos]
      linarith
    calc 1 / (4 * Real.sqrt (m * Real.log m))
        = (1 / 2 : ℝ) / (2 * Real.sqrt (m * Real.log m)) := by ring
      _ ≤ (1 / 2 : ℝ) / (2 * Real.sqrt (c * Real.log c)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ ((Real.log c - 1) / Real.log c) / (2 * Real.sqrt (c * Real.log c)) :=
          div_le_div_of_nonneg_right hfrac (by positivity)
  have hdiff_eq : sqrtDivLog m - sqrtDivLog (m - Δ) =
      Δ * (((Real.log c - 1) / (Real.log c) ^ 2) / (2 * Real.sqrt (c / Real.log c))) := by
    have hmΔ_sub : m - (m - Δ) = Δ := by ring
    rw [hmΔ_sub] at hslope
    rw [hslope, mul_div_cancel₀ _ hΔ.ne']
  rw [hdiff_eq]
  calc (1 / 100 : ℝ)
      = ((1 / 25 : ℝ) * Real.sqrt (m * Real.log m)) * (1 / (4 * Real.sqrt (m * Real.log m))) := by
        field_simp [hsqrtm_pos.ne']
        ring
    _ ≤ Δ * (1 / (4 * Real.sqrt (m * Real.log m))) :=
        mul_le_mul_of_nonneg_right hΔ_lb (by positivity)
    _ ≤ Δ * (((Real.log c - 1) / (Real.log c) ^ 2) / (2 * Real.sqrt (c / Real.log c))) :=
        mul_le_mul_of_nonneg_left hderiv_lb hΔ.le

private lemma colorable_succ_of_indepSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {k : ℕ}
    (hc : (G.induce ((Finset.univ \ I : Finset V) : Set V)).Colorable k) :
    G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ if hv : v ∈ I then Fin.last k
      else (C ⟨v, by simp [hv]⟩).castSucc) ?_⟩
  intro u v huv
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact absurd huv (hI hu hv (G.ne_of_adj huv))
  · simp [hu, hv, (Fin.castSucc_lt_last _).ne']
  · simp [hu, hv, (Fin.castSucc_lt_last _).ne]
  · simp only [hu, hv, ↓reduceDIte]
    exact Fin.castSucc_injective k |>.ne (C.valid huv)

private lemma exists_colorable_sqrtDivLog_aux.{u} :
    ∀ N : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = N → G.CliqueFree 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ if N < 16 then (N : ℝ) else 100 * sqrtDivLog (N : ℝ) + 16 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ G hN htf
    classical
    by_cases hlt16 : N < 16
    · refine ⟨N, ?_, by simp [hlt16]⟩
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← hN]
      exact G.chromaticNumber_le_card
    · have hN16 : 16 ≤ N := Nat.le_of_not_lt hlt16
      have hn2 : 2 ≤ Fintype.card V := by omega
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hind_lb := htf.indepNum_ge_sqrt_mul_log hn2
      obtain ⟨I, hI, hIcard⟩ :=
        G.exists_mem_indepSets_sum_eq_weightedIndepNum (fun _ ↦ (1 : ℝ))
      rw [SimpleGraph.weightedIndepNum_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hIcard
      have hIcard_nat : I.card = G.indepNum := by exact_mod_cast hIcard
      have hIpos : 1 ≤ I.card := by
        rw [hIcard_nat]
        exact G.one_le_indepNum_of_nonempty
      set R : Finset V := Finset.univ \ I
      have hRcard_add : R.card + I.card = N := by
        have hsub : I ⊆ Finset.univ := Finset.subset_univ I
        have h := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_univ, hN] at h
        exact h
      have hRlt : R.card < N := by omega
      have hcardR : Fintype.card R = R.card := Fintype.card_coe R
      have htfR : (G.induce (R : Set V)).CliqueFree 3 := cliqueFree_induce htf (R : Set V)
      obtain ⟨k, hkcol, hkbd⟩ := ih R.card hRlt hcardR htfR
      refine ⟨k + 1, colorable_succ_of_indepSet (SimpleGraph.mem_indepSets_iff.mp hI) hkcol, ?_⟩
      simp only [hlt16, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      by_cases hR16 : R.card < 16
      · simp only [hR16, ↓reduceIte] at hkbd
        have hR15 : (R.card : ℝ) ≤ 15 := by exact_mod_cast Nat.le_sub_one_of_lt hR16
        have hphi_nonneg : 0 ≤ sqrtDivLog (N : ℝ) := Real.sqrt_nonneg _
        linarith
      · simp only [hR16, ↓reduceIte] at hkbd
        have hReq : (R.card : ℝ) = (N : ℝ) - (I.card : ℝ) := by
          have hr : (R.card : ℝ) + (I.card : ℝ) = (N : ℝ) := by exact_mod_cast hRcard_add
          linarith
        have hstep : 1 / 100 ≤ sqrtDivLog (N : ℝ) - sqrtDivLog (R.card : ℝ) := by
          rw [hReq]
          refine sqrtDivLog_step_lower ?_ ?_ ?_
          · rw [← hReq]; exact_mod_cast Nat.le_of_not_lt hR16
          · exact_mod_cast hIpos
          · rw [hIcard_nat, ← hN]
            exact hind_lb
        linarith

/-- Every finite triangle-free graph `G` on `n ≥ 2` vertices satisfies
`χ(G) ≤ 200 * √(n / log n)`. -/
theorem CliqueFree.chromaticNumber_le_sqrt_div_log {V : Type*} [Fintype V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    (G.chromaticNumber.toNat : ℝ) ≤
      200 * Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) := by
  obtain ⟨k, hkcol, hkbd⟩ := exists_colorable_sqrtDivLog_aux (Fintype.card V) (G := G) rfl htf
  have hchi : (G.chromaticNumber.toNat : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hkcol.chromaticNumber_le
  refine le_trans hchi (le_trans hkbd ?_)
  set N : ℕ := Fintype.card V
  set n : ℝ := (N : ℝ)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  by_cases hlt16 : N < 16
  · simp only [hlt16, ↓reduceIte]
    have hn15 : n ≤ 15 := Nat.cast_le_ofNat.mpr (Nat.le_sub_one_of_lt hlt16)
    have hlog3 : Real.log n < 3 := by
      calc Real.log n ≤ Real.log 16 := Real.log_le_log (by linarith) (by linarith)
        _ < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) exp_three_gt_sixteen
        _ = 3 := Real.log_exp 3
    have hq : (1 / 4 : ℝ) ≤ n / Real.log n := by
      rw [le_div_iff₀ hlog_pos]
      linarith
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (n / Real.log n) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (n / Real.log n) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · simp only [hlt16, ↓reduceIte]
    change 100 * Real.sqrt (n / Real.log n) + 16 ≤ 200 * Real.sqrt (n / Real.log n)
    have hlog_le : Real.log n ≤ n :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h1 : (1 : ℝ) ≤ n / Real.log n := (one_le_div hlog_pos).mpr hlog_le
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n / Real.log n) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n / Real.log n) := Real.sqrt_le_sqrt h1
    linarith

/-- Every finite triangle-free graph `G` on `n ≥ 2` vertices satisfies
`χ_f(G) ≤ 200 * √(n / log n)`. -/
theorem CliqueFree.fractionalChromaticNumber_le_sqrt_div_log {V : Type*} [Fintype V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    G.fractionalChromaticNumber ≤
      200 * Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)) :=
  le_trans G.fractionalChromaticNumber_le_chromaticNumber (htf.chromaticNumber_le_sqrt_div_log hn)

/-! ### Part 4: Neighborhood fractional coloring bound and combined bound -/

/-- For every finite triangle-free graph `G` with minimum degree `δ(G) ≥ 1`,
`χ_f(G) ≤ |V(G)| / δ(G)`. -/
theorem CliqueFree.fractionalChromaticNumber_le_card_div_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3) (hd : 1 ≤ G.minDegree) :
    G.fractionalChromaticNumber ≤ (Fintype.card V : ℝ) / (G.minDegree : ℝ) := by
  classical
  set d : ℝ := (G.minDegree : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  let γ : Finset V → ℝ := fun S ↦
    ((Finset.univ.filter (fun u : V ↦ G.neighborFinset u = S)).card : ℝ) / d
  have hmaps : ∀ u ∈ (Finset.univ : Finset V), G.neighborFinset u ∈ G.indepSets := fun u _ ↦
    SimpleGraph.mem_indepSets_iff.mpr (htf.isIndepSet_neighborFinset u)
  have hfrac : G.IsFractionalColoring γ := by
    rw [SimpleGraph.isFractionalColoring_def]
    refine ⟨fun S _ ↦ div_nonneg (Nat.cast_nonneg _) hd_pos.le, fun v ↦ ?_⟩
    rw [SimpleGraph.vertexWeight_def]
    set Sv : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    have hmapv : ∀ u ∈ G.neighborFinset v, G.neighborFinset u ∈ Sv := by
      intro u hu
      simp only [Sv, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨htf.isIndepSet_neighborFinset u,
        (SimpleGraph.mem_neighborFinset G u v).mpr
          ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm⟩
    have hfiber : ∀ S ∈ Sv,
        (Finset.univ.filter (fun u : V ↦ G.neighborFinset u = S)).card =
          ((G.neighborFinset v).filter (fun u : V ↦ G.neighborFinset u = S)).card := by
      intro S hS
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro heq
        have hvS : v ∈ S := (Set.Finite.mem_toFinset _ |>.mp hS).2
        rw [← heq, SimpleGraph.mem_neighborFinset] at hvS
        exact ⟨hvS.symm, heq⟩
      · exact And.right
    have hsum_nat :
        ∑ S ∈ Sv, (Finset.univ.filter (fun u : V ↦ G.neighborFinset u = S)).card = G.degree v := by
      rw [Finset.sum_congr rfl hfiber, ← Finset.card_eq_sum_card_fiberwise hmapv,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hvw : G.vertexWeight γ v = (G.degree v : ℝ) / d := by
      rw [SimpleGraph.vertexWeight_def]
      change ∑ S ∈ Sv, ((Finset.univ.filter (fun u : V ↦ G.neighborFinset u = S)).card : ℝ) / d = _
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      exact congrArg (· * d⁻¹) (by exact_mod_cast hsum_nat)
    rw [← SimpleGraph.vertexWeight_def, hvw, one_le_div hd_pos]
    exact Nat.cast_le.mpr (G.minDegree_le_degree v)
  have htot : G.totalWeight γ = (Fintype.card V : ℝ) / d := by
    rw [SimpleGraph.totalWeight_def]
    change ∑ S ∈ G.indepSets,
      ((Finset.univ.filter (fun u : V ↦ G.neighborFinset u = S)).card : ℝ) / d = _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum_nat :
        ∑ S ∈ G.indepSets, (Finset.univ.filter (fun u : V ↦ G.neighborFinset u = S)).card =
          Fintype.card V := by
      rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ]
    exact congrArg (· * d⁻¹) (by exact_mod_cast hsum_nat)
  calc G.fractionalChromaticNumber
      ≤ G.totalWeight γ := G.fractionalChromaticNumber_le_totalWeight hfrac
    _ = (Fintype.card V : ℝ) / d := htot

/-- Every finite triangle-free graph `G` on `n ≥ 2` vertices with minimum degree `δ(G) ≥ 1`
satisfies `χ_f(G) ≤ 200 * min (√(n / log n)) (n / δ(G))`. -/
theorem CliqueFree.fractionalChromaticNumber_le_min_sqrt_div_log_div_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ G.minDegree) :
    G.fractionalChromaticNumber ≤
      200 * min (Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)))
        ((Fintype.card V : ℝ) / (G.minDegree : ℝ)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 200), le_min_iff]
  refine ⟨htf.fractionalChromaticNumber_le_sqrt_div_log hn, ?_⟩
  have h1 := htf.fractionalChromaticNumber_le_card_div_minDegree hd
  have hpos : (0 : ℝ) ≤ (Fintype.card V : ℝ) / (G.minDegree : ℝ) := by positivity
  linarith

/-! ### Non-vacuity and sharpness examples on `cycleGraph 4` and `cycleGraph 5` -/

private lemma cliqueFree_three_of_forall {V : Type*} {G : SimpleGraph V}
    (h : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
  rw [hs_eq] at hs
  have ha : a ∈ ({a, b, c} : Finset V) := by simp
  have hb : b ∈ ({a, b, c} : Finset V) := by simp
  have hc : c ∈ ({a, b, c} : Finset V) := by simp
  exact h a b c (hs.isClique ha hb hab) (hs.isClique hb hc hbc) (hs.isClique ha hc hac)

/-- Non-vacuity witness on the 4-cycle: `cycleGraph 4` is triangle-free on `4 ≥ 2` vertices with
minimum degree `2 ≥ 1`, and the neighborhood fractional coloring bound gives `χ_f(C_4) ≤ 2`. -/
theorem cycleGraph_four_cliqueFree_and_fractionalChromaticNumber_le :
    (cycleGraph 4).CliqueFree 3 ∧ 2 ≤ Fintype.card (Fin 4) ∧ 1 ≤ (cycleGraph 4).minDegree ∧
      (cycleGraph 4).fractionalChromaticNumber ≤ 2 := by
  have htf : (cycleGraph 4).CliqueFree 3 := cliqueFree_three_of_forall (by decide)
  have hdeg : (cycleGraph 4).minDegree = 2 := by decide
  have hd : 1 ≤ (cycleGraph 4).minDegree := by rw [hdeg]; omega
  have hbd := htf.fractionalChromaticNumber_le_card_div_minDegree hd
  rw [hdeg, Fintype.card_fin] at hbd
  norm_num at hbd
  exact ⟨htf, by decide, hd, hbd⟩

/-- Non-vacuity and sharpness witness on the 5-cycle: `cycleGraph 5` is triangle-free on `5 ≥ 2`
vertices with minimum degree `2 ≥ 1`, and attains the neighborhood fractional coloring bound
`χ_f(C_5) = |V(C_5)| / δ(C_5) = 5 / 2`. -/
theorem cycleGraph_five_cliqueFree_and_fractionalChromaticNumber_eq :
    (cycleGraph 5).CliqueFree 3 ∧ 2 ≤ Fintype.card (Fin 5) ∧ 1 ≤ (cycleGraph 5).minDegree ∧
      (cycleGraph 5).fractionalChromaticNumber ≤
        (Fintype.card (Fin 5) : ℝ) / ((cycleGraph 5).minDegree : ℝ) ∧
      (cycleGraph 5).fractionalChromaticNumber = 5 / 2 := by
  have htf : (cycleGraph 5).CliqueFree 3 := cliqueFree_three_of_forall (by decide)
  have hdeg : (cycleGraph 5).minDegree = 2 := by decide
  have hd : 1 ≤ (cycleGraph 5).minDegree := by rw [hdeg]; omega
  have hbd := htf.fractionalChromaticNumber_le_card_div_minDegree hd
  exact ⟨htf, by decide, hd, hbd, fractionalChromaticNumber_cycleGraph_five⟩

end SimpleGraph
end
