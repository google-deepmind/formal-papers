module

public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.PlanarDuality

import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.SubcriticalDecay

/-!
# Planar Peierls Contour Separation and Supercritical Percolation on Integer Lattices

This module combines planar bond duality and odd-winding Peierls contour bounds with Bernoulli bond
percolation to prove supercritical percolation on `Combinatorics.Grid.gridGraphZ2` and
`SimpleGraph.intLatticeGraph d` for every dimension $d \ge 2$, establishing
$p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) \le 7 / 8 < 1$ and
$\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, x) \ge 27 / 32 > 0$ for all $p \in [7 / 8, 1]$.

## Main declarations

- `Combinatorics.Grid.dualEdgeSetOpenEvent`,
  `Combinatorics.Grid.exists_peierls_open_dual_cycle_of_finite_bondCluster`,
  `Combinatorics.Grid.bondMeasure_real_dualEdgeSetOpenEvent`.
- `Combinatorics.Grid.one_sub_bondTheta_gridGraphZ2_le_tsum`,
  `SimpleGraph.one_sub_bondTheta_intLatticeGraph_two_le_tsum`,
  `Combinatorics.Grid.bondTheta_gridGraphZ2_ge_of_seven_eighths_le`,
  `Combinatorics.Grid.bondCritProb_gridGraphZ2_le_seven_eighths`,
  `SimpleGraph.bondTheta_intLatticeGraph_two_ge_of_seven_eighths_le`,
  `SimpleGraph.bondCritProb_intLatticeGraph_two_le_seven_eighths`.
- `Combinatorics.Grid.planarSliceEmbedding`,
  `SimpleGraph.bondTheta_intLatticeGraph_ge_of_seven_eighths_le`,
  `SimpleGraph.bondCritProb_intLatticeGraph_le_seven_eighths`,
  `SimpleGraph.bondMeasure_real_bondGlobalInfEvent_intLatticeGraph_eq_one`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

namespace Combinatorics.Grid

section PeierlsContourSeparation

/-- Event $D_E \subseteq \Omega_{E(\mathbb{Z}^2)}$ that every edge $e \in E$ belongs to the dual
lattice edge set and is open in the dual configuration $\omega^*$. -/
noncomputable def dualEdgeSetOpenEvent (E : Set (Sym2 (ℤ × ℤ))) :
    Set (gridGraphZ2.edgeSet → Bool) :=
  {ω | ∀ e ∈ E, ∃ he : e ∈ gridGraphZ2.edgeSet, planarDualConfigEquiv ω ⟨e, he⟩ = true}

/-- Definitional expansion of `dualEdgeSetOpenEvent`. -/
theorem dualEdgeSetOpenEvent_def (E : Set (Sym2 (ℤ × ℤ))) :
    dualEdgeSetOpenEvent E =
      {ω | ∀ e ∈ E, ∃ he : e ∈ gridGraphZ2.edgeSet, planarDualConfigEquiv ω ⟨e, he⟩ = true} := rfl

/-- Membership characterization of the dual-open contour event `dualEdgeSetOpenEvent E`. -/
@[simp, grind =] theorem mem_dualEdgeSetOpenEvent {E : Set (Sym2 (ℤ × ℤ))}
    {ω : gridGraphZ2.edgeSet → Bool} :
    ω ∈ dualEdgeSetOpenEvent E ↔
      ∀ e ∈ E, ∃ he : e ∈ gridGraphZ2.edgeSet, planarDualConfigEquiv ω ⟨e, he⟩ = true := Iff.rfl

/-- Every primal edge on the edge boundary $\partial_E C_\omega^{\mathrm{bond}}(v)$ of an open bond
cluster in `gridGraphZ2` is $\omega$-closed (`false`). -/
theorem bondCluster_primalEdgeBoundary_eq_false (ω : gridGraphZ2.edgeSet → Bool) (v : ℤ × ℤ)
    {e : gridGraphZ2.edgeSet} (he : e ∈ primalEdgeBoundary (gridGraphZ2.bondCluster ω v)) :
    ω e = false := by
  obtain ⟨u, w, heuw, hu, hw⟩ := mem_primalEdgeBoundary.mp he
  have hadj : gridGraphZ2.Adj u w := gridGraphZ2.mem_edgeSet.mp (heuw ▸ e.property)
  cases hω : ω e
  · rfl
  · exfalso
    have he_eq : (⟨s(u, w), gridGraphZ2.mem_edgeSet.mpr hadj⟩ : gridGraphZ2.edgeSet) = e :=
      Subtype.ext heuw.symm
    have hadj_open : (gridGraphZ2.bondOpenGraph ω).Adj u w :=
      ⟨hadj, by rwa [he_eq]⟩
    exact hw (hu.trans hadj_open.reachable)

/-- The dual of every primal boundary edge of an open bond cluster $C_\omega^{\mathrm{bond}}(v)$ is
open (`true`) in the dual configuration $\omega^*$. -/
theorem planarDualConfigEquiv_apply_of_mem_primalEdgeBoundary_bondCluster
    (ω : gridGraphZ2.edgeSet → Bool) (v : ℤ × ℤ) {e : gridGraphZ2.edgeSet}
    (he : e ∈ primalEdgeBoundary (gridGraphZ2.bondCluster ω v)) :
    planarDualConfigEquiv ω (planarDualEdgeEquiv e) = true := by
  rw [planarDualConfigEquiv_apply_planarDualEdgeEquiv,
    bondCluster_primalEdgeBoundary_eq_false ω v he]
  rfl

/-- **Peierls contour separation (explicit walk form)**: if the open bond cluster
$S = C_\omega^{\mathrm{bond}}(0, 0)$ at the origin is finite, there exist an even integer $L \ge 4$
and a dual simple cycle $c$ of length $L$ in $\partial^* S$ with $E(c) \in \mathcal{C}_L^*$ all of
whose edges are $\omega^*$-open. -/
theorem exists_peierls_open_dual_cycle_of_finite_bondCluster {ω : gridGraphZ2.edgeSet → Bool}
    (hfin : (gridGraphZ2.bondCluster ω (0, 0)).Finite) :
    ∃ (L : ℕ) (u : ℤ × ℤ) (c : gridGraphZ2.Walk u u),
      Even L ∧ 4 ≤ L ∧ c.IsCycle ∧ c.length = L ∧
      c.edgeSet ∈ oddWindingDualCycles L ∧
      c.edgeSet ⊆ dualBoundary (gridGraphZ2.bondCluster ω (0, 0)) ∧
      ω ∈ dualEdgeSetOpenEvent c.edgeSet := by
  obtain ⟨u, c, hc, heven, h4, hsub, hodd⟩ :=
    exists_peierls_dual_cycle_of_finite_mem_origin hfin
      (gridGraphZ2.self_mem_bondCluster ω (0, 0))
  refine ⟨c.length, u, c, heven, h4, hc, rfl, ⟨⟨u, c, hc, rfl, rfl⟩, hodd⟩, hsub, ?_⟩
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := mem_dualBoundary.mp (hsub he)
  exact ⟨(planarDualEdgeEquiv e₀).property,
    planarDualConfigEquiv_apply_of_mem_primalEdgeBoundary_bondCluster ω (0, 0) he₀⟩

/-- **Peierls contour separation ($\mathcal{C}_L^*$ edge-set form)**: if $C_\omega^{\mathrm{bond}}
(0, 0)$ is finite, there exist an even integer $L \ge 4$ and $E \in \mathcal{C}_L^*$ with
$E \subseteq \partial^* C_\omega^{\mathrm{bond}}(0, 0)$ and $\omega \in D_E$. -/
theorem exists_mem_oddWindingDualCycles_of_finite_bondCluster {ω : gridGraphZ2.edgeSet → Bool}
    (hfin : (gridGraphZ2.bondCluster ω (0, 0)).Finite) :
    ∃ (L : ℕ) (E : Set (Sym2 (ℤ × ℤ))),
      Even L ∧ 4 ≤ L ∧ E ∈ oddWindingDualCycles L ∧
      E ⊆ dualBoundary (gridGraphZ2.bondCluster ω (0, 0)) ∧
      ω ∈ dualEdgeSetOpenEvent E := by
  obtain ⟨L, _, c, heven, h4, _, _, hmem, hsub, hopen⟩ :=
    exists_peierls_open_dual_cycle_of_finite_bondCluster hfin
  exact ⟨L, c.edgeSet, heven, h4, hmem, hsub, hopen⟩

private lemma measurableSet_and_prob_dualEdgeSetOpenEvent {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) (p : unitInterval) :
    MeasurableSet (dualEdgeSetOpenEvent E) ∧
      (gridGraphZ2.bondMeasure p).real (dualEdgeSetOpenEvent E) = (1 - (p : ℝ)) ^ L := by
  obtain ⟨hEsub, hEfin, hEcard⟩ := subset_and_ncard_of_mem_oddWindingDualCycles hE
  let E' : Set gridGraphZ2.edgeSet := Subtype.val ⁻¹' E
  have hbij : Set.BijOn (Subtype.val : gridGraphZ2.edgeSet → Sym2 (ℤ × ℤ)) E' E :=
    ⟨fun _ h ↦ h, Set.injOn_of_injective Subtype.val_injective,
      fun e he ↦ ⟨⟨e, hEsub he⟩, he, rfl⟩⟩
  have hE'fin : E'.Finite := hEfin.preimage Subtype.val_injective.injOn
  let _ : Fintype E' := hE'fin.fintype
  have hcard : Fintype.card E' = L := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hbij.ncard_eq, hEcard]
  have hm_dom : Measurable (E'.domRestrict : (gridGraphZ2.edgeSet → Bool) → E' → Bool) :=
    Measurable.of_eval fun i : E' ↦ measurable_pi_apply i.val
  let g : (gridGraphZ2.edgeSet → Bool) → (E' → Bool) := E'.domRestrict ∘ planarDualConfigEquiv
  have hg_meas : Measurable g := hm_dom.comp planarDualConfigEquiv.measurable
  have hpre : dualEdgeSetOpenEvent E = g ⁻¹' ({fun _ : E' ↦ true} : Set (E' → Bool)) := by
    ext ω; simp only [dualEdgeSetOpenEvent, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, g, Function.comp_apply, Set.domRestrict_apply]
    exact ⟨fun h ⟨⟨e, _⟩, heE⟩ ↦ let ⟨_, htrue⟩ := h e heE; htrue,
      fun h e heE ↦ ⟨hEsub heE, h ⟨⟨e, hEsub heE⟩, heE⟩⟩⟩
  have hm : MeasurableSet (dualEdgeSetOpenEvent E) :=
    hpre ▸ hg_meas (MeasurableSingletonClass.measurableSet_singleton _)
  refine ⟨hm, ?_⟩
  have hmap : (gridGraphZ2.bondMeasure p).map g =
      bernoulliProdMeasure (fun _ : E' ↦ unitInterval.symm p) := by
    rw [SimpleGraph.bondMeasure_def, ← Measure.map_map hm_dom planarDualConfigEquiv.measurable,
      map_planarDualConfigEquiv_bernoulliHomMeasure, bernoulliHomMeasure_def,
      map_domRestrict_bernoulliProdMeasure]
  rw [hpre, ← map_measureReal_apply hg_meas (MeasurableSingletonClass.measurableSet_singleton _),
    hmap, bernoulliProdMeasure_real_singleton]
  simp [hcard, unitInterval.coe_symm_eq]

/-- For every $E \in \mathcal{C}_L^*$, the dual-open contour event $D_E$ is measurable. -/
theorem measurableSet_dualEdgeSetOpenEvent {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    MeasurableSet (dualEdgeSetOpenEvent E) :=
  (measurableSet_and_prob_dualEdgeSetOpenEvent hE 0).1

/-- Under $\mathbb{P}_{\mathbb{Z}^2, p}^{\mathrm{bond}}$, every dual simple cycle $E \in
\mathcal{C}_L^*$ is $\omega^*$-open with exact probability $(1 - p)^L$. -/
theorem bondMeasure_real_dualEdgeSetOpenEvent {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).real (dualEdgeSetOpenEvent E) = (1 - (p : ℝ)) ^ L :=
  (measurableSet_and_prob_dualEdgeSetOpenEvent hE p).2

end PeierlsContourSeparation

section PlanarSupercriticality

/-- `Combinatorics.Grid.gridGraphZ2` is connected. -/
theorem connected_gridGraphZ2 : gridGraphZ2.Connected :=
  gridGraphZ2IsoIntLatticeTwo.symm.connected_iff.mp (connected_intLatticeGraph 2)

/-- Translation invariance of `bondTheta` on `gridGraphZ2`. -/
theorem bondTheta_gridGraphZ2_eq (p : unitInterval) (x : ℤ × ℤ) :
    gridGraphZ2.bondTheta p x = gridGraphZ2.bondTheta p (0, 0) := by
  simpa [show ((0, 0) : ℤ × ℤ) = 0 from rfl] using (gridTranslateIso x).bondTheta_eq p (0, 0)

/-- Translation invariance of `bondCritProb` on `gridGraphZ2`. -/
theorem bondCritProb_gridGraphZ2_eq (x : ℤ × ℤ) :
    gridGraphZ2.bondCritProb x = gridGraphZ2.bondCritProb (0, 0) := by
  simpa [show ((0, 0) : ℤ × ℤ) = 0 from rfl] using (gridTranslateIso x).bondCritProb_eq (0, 0)

/-- For every $p \in (3 / 4, 1]$, the shifted Peierls contour series
$\sum_{m = 0}^\infty (m + 4) (4 (1 - p))^{m + 4}$ is summable. -/
theorem summable_peierlsContourSeries {p : unitInterval} (hp : (3 : ℝ) / 4 < (p : ℝ)) :
    Summable (fun m : ℕ ↦ ((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4)) := by
  have hr0 : 0 ≤ 4 * (1 - (p : ℝ)) := by linarith [p.property.2]
  have hnorm : ‖4 * (1 - (p : ℝ))‖ < 1 := by rw [Real.norm_of_nonneg hr0]; linarith
  exact ((summable_nat_add_iff 4).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable).congr fun m ↦ by simp

private def natEquivAtLeastFour : ℕ ≃ {L : ℕ // 4 ≤ L} where
  toFun m := ⟨m + 4, by omega⟩
  invFun L := L.val - 4
  left_inv m := by simp
  right_inv L := Subtype.ext (by have := L.property; dsimp only; omega)

/-- Subtype-indexed summability of $\sum_{L \ge 4} L (4 (1 - p))^L$ for $p \in (3 / 4, 1]$. -/
theorem summable_peierlsContourSeries_subtype {p : unitInterval} (hp : (3 : ℝ) / 4 < (p : ℝ)) :
    Summable (fun L : {L : ℕ // 4 ≤ L} ↦ ((L : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (L : ℕ)) :=
  (natEquivAtLeastFour.summable_iff.mp (summable_peierlsContourSeries hp))

/-- **Peierls contour series bound on `gridGraphZ2`**: for every $p \in (3 / 4, 1]$,
$1 - \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, (0, 0)) \le \frac{1}{4} \sum_{m = 0}^\infty
(m + 4) (4 (1 - p))^{m + 4}$. -/
theorem one_sub_bondTheta_gridGraphZ2_le_tsum {p : unitInterval} (hp : (3 : ℝ) / 4 < (p : ℝ)) :
    1 - gridGraphZ2.bondTheta p (0, 0) ≤
      (1 / 4 : ℝ) * ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4) := by
  classical
  let μ := gridGraphZ2.bondMeasure p
  have hcov : (gridGraphZ2.bondInfClusterEvent (0, 0))ᶜ ⊆
      ⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4), dualEdgeSetOpenEvent E := by
    intro ω hω
    have hfin : (gridGraphZ2.bondCluster ω (0, 0)).Finite :=
      Set.not_infinite.mp (by simpa [mem_bondInfClusterEvent] using hω)
    obtain ⟨L, E, _, h4, hEL, _, hopen⟩ :=
      exists_mem_oddWindingDualCycles_of_finite_bondCluster hfin
    refine Set.mem_iUnion.mpr ⟨L - 4, Set.mem_iUnion₂.mpr ⟨E, ?_, hopen⟩⟩
    rwa [show L - 4 + 4 = L by omega]
  have hprob : ∀ m : ℕ, μ (⋃ E ∈ oddWindingDualCycles (m + 4), dualEdgeSetOpenEvent E) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4))) := by
    intro m
    let F := (finite_oddWindingDualCycles (m + 4)).toFinset
    have hu : (⋃ E ∈ oddWindingDualCycles (m + 4), dualEdgeSetOpenEvent E) =
        ⋃ E ∈ F, dualEdgeSetOpenEvent E := by simp [F]
    rw [hu]
    refine (measure_biUnion_finset_le F dualEdgeSetOpenEvent).trans ?_
    have hterm : ∀ E ∈ F,
        μ (dualEdgeSetOpenEvent E) = ENNReal.ofReal ((1 - (p : ℝ)) ^ (m + 4)) := by
      intro E hEF
      have hE : E ∈ oddWindingDualCycles (m + 4) := (Set.Finite.mem_toFinset _).mp hEF
      rw [← bondMeasure_real_dualEdgeSetOpenEvent hE p, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : F.card ≤ (m + 4) * 4 ^ (m + 3) := by
      have hc : F.card = (oddWindingDualCycles (m + 4)).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hc]; exact ncard_oddWindingDualCycles_le (m + 4)
    have hle1 : (F.card : ℝ) * (1 - (p : ℝ)) ^ (m + 4) ≤
        (((m + 4) * 4 ^ (m + 3) : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (m + 4) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg
          (sub_nonneg.mpr p.property.2) _)
    refine hle1.trans_eq ?_
    push_cast
    rw [mul_pow, show (4 : ℝ) ^ (m + 4) = 4 * 4 ^ (m + 3) by ring]
    ring
  have hsum_real : Summable (fun m : ℕ ↦
      (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4))) :=
    (summable_peierlsContourSeries hp).mul_left (1 / 4 : ℝ)
  have hnonneg : ∀ m : ℕ,
      0 ≤ (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4)) := fun m ↦
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.property.2)) _))
  have hμ_le : μ (gridGraphZ2.bondInfClusterEvent (0, 0))ᶜ ≤
      ENNReal.ofReal
        ((1 / 4 : ℝ) * ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4)) := by
    calc μ (gridGraphZ2.bondInfClusterEvent (0, 0))ᶜ
      _ ≤ μ (⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4), dualEdgeSetOpenEvent E) :=
          measure_mono hcov
      _ ≤ ∑' m : ℕ, μ (⋃ E ∈ oddWindingDualCycles (m + 4), dualEdgeSetOpenEvent E) :=
          measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal
            ((1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4))) :=
          tsum_le_tsum hprob
      _ = ENNReal.ofReal (∑' m : ℕ,
            (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4))) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_real).symm
      _ = ENNReal.ofReal
            ((1 / 4 : ℝ) * ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4)) := by
          rw [tsum_mul_left]
  have hcompl : 1 - gridGraphZ2.bondTheta p (0, 0) =
      μ.real (gridGraphZ2.bondInfClusterEvent (0, 0))ᶜ := by
    rw [SimpleGraph.bondTheta_def,
      measureReal_compl (gridGraphZ2.measurableSet_bondInfClusterEvent _)]
    simp [μ]
  rw [hcompl, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (tsum_nonneg fun m ↦ mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.property.2)) _))))

/-- Subtype-indexed Peierls contour series bound $\frac{1}{4} \sum_{L \ge 4} L (4 (1 - p))^L$ on
`gridGraphZ2`. -/
theorem one_sub_bondTheta_gridGraphZ2_le_tsum_subtype {p : unitInterval}
    (hp : (3 : ℝ) / 4 < (p : ℝ)) :
    1 - gridGraphZ2.bondTheta p (0, 0) ≤
      (1 / 4 : ℝ) * ∑' L : {L : ℕ // 4 ≤ L}, ((L : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (L : ℕ) := by
  rw [← natEquivAtLeastFour.tsum_eq]
  exact one_sub_bondTheta_gridGraphZ2_le_tsum hp

/-- Exact evaluation $\sum_{m = 0}^\infty (m + 4) (1 / 2)^{m + 4} = 5 / 8$. -/
theorem tsum_add_four_mul_half_pow_eq :
    (∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) = 5 / 8 := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) 4).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm)
  have heq := hshift.tsum_eq
  simp only [Nat.cast_add, Nat.cast_ofNat] at heq ⊢
  rw [heq]; simp [Finset.sum_range_succ]; norm_num

/-- **Supercritical percolation density on `gridGraphZ2`**: for every $p \in [7 / 8, 1]$ and every
$x \in \mathbb{Z}^2$, $\theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, x) \ge 27 / 32$. -/
theorem bondTheta_gridGraphZ2_ge_of_seven_eighths_le {p : unitInterval}
    (hp : (7 : ℝ) / 8 ≤ (p : ℝ)) (x : ℤ × ℤ) :
    (27 : ℝ) / 32 ≤ gridGraphZ2.bondTheta p x := by
  rw [bondTheta_gridGraphZ2_eq p x]
  let p₀ : unitInterval := ⟨7 / 8, by constructor <;> norm_num⟩
  have hp₀_gt : (3 : ℝ) / 4 < (p₀ : ℝ) := by change (3 : ℝ) / 4 < 7 / 8; norm_num
  have hbound := one_sub_bondTheta_gridGraphZ2_le_tsum hp₀_gt
  have hr : 4 * (1 - (p₀ : ℝ)) = 1 / 2 := by change 4 * (1 - (7 : ℝ) / 8) = 1 / 2; norm_num
  rw [hr, tsum_add_four_mul_half_pow_eq] at hbound
  have hmono : gridGraphZ2.bondTheta p₀ (0, 0) ≤ gridGraphZ2.bondTheta p (0, 0) :=
    gridGraphZ2.bondTheta_mono (Subtype.mk_le_mk.mpr hp) (0, 0)
  linarith

/-- For every $p \in [7 / 8, 1]$ and $x \in \mathbb{Z}^2$, $\theta_{\mathbb{Z}^2}^{\mathrm{bond}}
(p, x) > 0$. -/
theorem bondTheta_gridGraphZ2_pos_of_seven_eighths_le {p : unitInterval}
    (hp : (7 : ℝ) / 8 ≤ (p : ℝ)) (x : ℤ × ℤ) :
    0 < gridGraphZ2.bondTheta p x :=
  lt_of_lt_of_le (by norm_num) (bondTheta_gridGraphZ2_ge_of_seven_eighths_le hp x)

/-- **Upper critical bound on `gridGraphZ2`**: for every $x \in \mathbb{Z}^2$,
$p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) \le 7 / 8$. -/
theorem bondCritProb_gridGraphZ2_le_seven_eighths (x : ℤ × ℤ) :
    gridGraphZ2.bondCritProb x ≤ 7 / 8 := by
  rw [gridGraphZ2.bondCritProb_eq_sInf connected_gridGraphZ2 x]
  let p₀ : unitInterval := ⟨7 / 8, by constructor <;> norm_num⟩
  exact csInf_le (gridGraphZ2.bddBelow_image_bondTheta_pos x)
    ⟨p₀, bondTheta_gridGraphZ2_pos_of_seven_eighths_le le_rfl x, rfl⟩

/-- Nontriviality of the supercritical phase on `gridGraphZ2`:
$p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) < 1$. -/
theorem bondCritProb_gridGraphZ2_lt_one (x : ℤ × ℤ) :
    gridGraphZ2.bondCritProb x < 1 :=
  lt_of_le_of_lt (bondCritProb_gridGraphZ2_le_seven_eighths x) (by norm_num)

/-- Two-dimensional coordinate-slice graph embedding $\mathbb{Z}^2 \hookrightarrow \mathbb{Z}^d$
for $d \ge 2$ through $x \in \mathbb{Z}^d$, sending $(y_0, y_1)$ to
$(y_0, y_1, x_2, \dots, x_{d - 1})$. -/
def planarSliceEmbedding {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    gridGraphZ2 ↪g intLatticeGraph d where
  toFun u i := if i.val = 0 then u.1 else if i.val = 1 then u.2 else x i
  inj' u v huv := by
    have h0 := congr_fun huv ⟨0, by omega⟩
    have h1 := congr_fun huv ⟨1, by omega⟩
    simp only [↓reduceIte, one_ne_zero] at h0 h1
    exact Prod.ext h0 h1
  map_rel_iff' := fun {u v} ↦ by
    rw [intLatticeGraph_adj, gridGraphZ2_adj]
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Fin.val h
    have hrest : ∀ j : Fin d, j ≠ i0 → j ≠ i1 →
        |(if j.val = 0 then u.1 else if j.val = 1 then u.2 else x j) -
         (if j.val = 0 then v.1 else if j.val = 1 then v.2 else x j)| = 0 := by
      intro j hj0 hj1
      have h0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      simp [h0, h1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_erase] at hj; exact hrest j hj.2.1 hj.1]
    change |(if (0 : ℕ) = 0 then u.1 else if (0 : ℕ) = 1 then u.2 else x i0) -
        (if (0 : ℕ) = 0 then v.1 else if (0 : ℕ) = 1 then v.2 else x i0)| +
      (|(if (1 : ℕ) = 0 then u.1 else if (1 : ℕ) = 1 then u.2 else x i1) -
        (if (1 : ℕ) = 0 then v.1 else if (1 : ℕ) = 1 then v.2 else x i1)| + 0) = 1 ↔ _
    simp only [↓reduceIte, one_ne_zero, add_zero]
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast Iff.rfl

/-- Definitional evaluation of `planarSliceEmbedding`. -/
@[simp, grind =] theorem planarSliceEmbedding_apply {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ)
    (u : ℤ × ℤ) (i : Fin d) :
    planarSliceEmbedding hd x u i = if i.val = 0 then u.1 else if i.val = 1 then u.2 else x i := rfl

/-- Evaluating `planarSliceEmbedding hd x` at `(x 0, x 1)` recovers the basepoint $x$. -/
@[simp] theorem planarSliceEmbedding_basepoint {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    planarSliceEmbedding hd x (x ⟨0, by omega⟩, x ⟨1, by omega⟩) = x := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | k <;> simp [planarSliceEmbedding_apply]

end PlanarSupercriticality

end Combinatorics.Grid

namespace SimpleGraph

open Combinatorics.Grid

section IntLatticeSupercriticality

/-- Translation invariance of `bondTheta` on `intLatticeGraph d`. -/
theorem bondTheta_intLatticeGraph_eq {d : ℕ} (p : unitInterval) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondTheta p x = (intLatticeGraph d).bondTheta p 0 := by
  simpa using (intLatticeTranslateIso x).bondTheta_eq p 0

/-- Translation invariance of `bondCritProb` on `intLatticeGraph d`. -/
theorem bondCritProb_intLatticeGraph_eq {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeGraph d).bondCritProb x = (intLatticeGraph d).bondCritProb 0 := by
  simpa using (intLatticeTranslateIso x).bondCritProb_eq 0

private lemma bondTheta_intLatticeGraph_two_zero_eq (p : unitInterval) :
    (intLatticeGraph 2).bondTheta p 0 = gridGraphZ2.bondTheta p (0, 0) := by
  have h0 : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> rfl
  rw [← h0]
  exact gridGraphZ2IsoIntLatticeTwo.bondTheta_eq p (0, 0)

/-- **Peierls contour series bound on `intLatticeGraph 2`**: for every $p \in (3 / 4, 1]$,
$1 - \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, 0) \le \frac{1}{4} \sum_{m = 0}^\infty
(m + 4) (4 (1 - p))^{m + 4}$. -/
theorem one_sub_bondTheta_intLatticeGraph_two_le_tsum {p : unitInterval}
    (hp : (3 : ℝ) / 4 < (p : ℝ)) :
    1 - (intLatticeGraph 2).bondTheta p 0 ≤
      (1 / 4 : ℝ) * ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (m + 4) := by
  rw [bondTheta_intLatticeGraph_two_zero_eq]
  exact one_sub_bondTheta_gridGraphZ2_le_tsum hp

/-- Subtype-indexed Peierls contour series bound $\frac{1}{4} \sum_{L \ge 4} L (4 (1 - p))^L$ on
`intLatticeGraph 2`. -/
theorem one_sub_bondTheta_intLatticeGraph_two_le_tsum_subtype {p : unitInterval}
    (hp : (3 : ℝ) / 4 < (p : ℝ)) :
    1 - (intLatticeGraph 2).bondTheta p 0 ≤
      (1 / 4 : ℝ) * ∑' L : {L : ℕ // 4 ≤ L}, ((L : ℕ) : ℝ) * (4 * (1 - (p : ℝ))) ^ (L : ℕ) := by
  rw [bondTheta_intLatticeGraph_two_zero_eq]
  exact one_sub_bondTheta_gridGraphZ2_le_tsum_subtype hp

/-- **Supercritical percolation density on `intLatticeGraph d` for all $d \ge 2$**: for every
$p \in [7 / 8, 1]$ and $x \in \mathbb{Z}^d$, $\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, x) \ge
27 / 32$. -/
theorem bondTheta_intLatticeGraph_ge_of_seven_eighths_le {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hp : (7 : ℝ) / 8 ≤ (p : ℝ)) (x : Fin d → ℤ) :
    (27 : ℝ) / 32 ≤ (intLatticeGraph d).bondTheta p x := by
  have hle := (planarSliceEmbedding hd x).bondTheta_le p (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
  rw [planarSliceEmbedding_basepoint] at hle
  exact (bondTheta_gridGraphZ2_ge_of_seven_eighths_le hp _).trans hle

/-- Positivity of `bondTheta` on `intLatticeGraph d` for $d \ge 2$ and $p \in [7 / 8, 1]$. -/
theorem bondTheta_intLatticeGraph_pos_of_seven_eighths_le {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hp : (7 : ℝ) / 8 ≤ (p : ℝ)) (x : Fin d → ℤ) :
    0 < (intLatticeGraph d).bondTheta p x :=
  lt_of_lt_of_le (by norm_num) (bondTheta_intLatticeGraph_ge_of_seven_eighths_le hd hp x)

/-- **Upper critical bound on `intLatticeGraph d` for all $d \ge 2$**: for every $x \in
\mathbb{Z}^d$, $p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) \le 7 / 8$. -/
theorem bondCritProb_intLatticeGraph_le_seven_eighths {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondCritProb x ≤ 7 / 8 := by
  have hle := (planarSliceEmbedding hd x).bondCritProb_le (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
  rw [planarSliceEmbedding_basepoint] at hle
  exact hle.trans (bondCritProb_gridGraphZ2_le_seven_eighths _)

/-- Strict nontriviality $p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) < 1$ for every integer $d \ge 2$ and
$x \in \mathbb{Z}^d$. -/
theorem bondCritProb_intLatticeGraph_lt_one {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondCritProb x < 1 :=
  lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_seven_eighths hd x) (by norm_num)

/-- Specialization to $d = 2$: for $p \in [7 / 8, 1]$ and $x \in \mathbb{Z}^2$,
$\theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, x) \ge 27 / 32$. -/
theorem bondTheta_intLatticeGraph_two_ge_of_seven_eighths_le {p : unitInterval}
    (hp : (7 : ℝ) / 8 ≤ (p : ℝ)) (x : Fin 2 → ℤ) :
    (27 : ℝ) / 32 ≤ (intLatticeGraph 2).bondTheta p x :=
  bondTheta_intLatticeGraph_ge_of_seven_eighths_le le_rfl hp x

/-- Specialization to $d = 2$: for $p \in [7 / 8, 1]$ and $x \in \mathbb{Z}^2$,
$\theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, x) > 0$. -/
theorem bondTheta_intLatticeGraph_two_pos_of_seven_eighths_le {p : unitInterval}
    (hp : (7 : ℝ) / 8 ≤ (p : ℝ)) (x : Fin 2 → ℤ) :
    0 < (intLatticeGraph 2).bondTheta p x :=
  bondTheta_intLatticeGraph_pos_of_seven_eighths_le le_rfl hp x

/-- Specialization to $d = 2$: $p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) \le 7 / 8$. -/
theorem bondCritProb_intLatticeGraph_two_le_seven_eighths (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondCritProb x ≤ 7 / 8 :=
  bondCritProb_intLatticeGraph_le_seven_eighths le_rfl x

/-- Specialization to $d = 2$: $p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) < 1$. -/
theorem bondCritProb_intLatticeGraph_two_lt_one (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondCritProb x < 1 :=
  bondCritProb_intLatticeGraph_lt_one le_rfl x

/-- **Almost-sure global infinite cluster in supercritical $\mathbb{Z}^d$ ($\mathbb{R}$-valued)**:
for every $d \ge 2$ and $p \in (7 / 8, 1]$,
$\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 1$. -/
theorem bondMeasure_real_bondGlobalInfEvent_intLatticeGraph_eq_one {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (7 : ℝ) / 8 < (p : ℝ)) :
    ((intLatticeGraph d).bondMeasure p).real (intLatticeGraph d).bondGlobalInfEvent = 1 :=
  (intLatticeGraph d).bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondCritProb_lt
    (connected_intLatticeGraph d)
    (lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_seven_eighths hd (0 : Fin d → ℤ)) hp)

/-- **Almost-sure global infinite cluster in supercritical $\mathbb{Z}^d$
($\mathbb{R}_{\ge 0}^\infty$-valued)**: for every $d \ge 2$ and $p \in (7 / 8, 1]$,
$\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 1$. -/
theorem bondMeasure_bondGlobalInfEvent_intLatticeGraph_eq_one {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (7 : ℝ) / 8 < (p : ℝ)) :
    (intLatticeGraph d).bondMeasure p (intLatticeGraph d).bondGlobalInfEvent = 1 :=
  (intLatticeGraph d).bondMeasure_bondGlobalInfEvent_eq_one_of_bondCritProb_lt
    (connected_intLatticeGraph d)
    (lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_seven_eighths hd (0 : Fin d → ℤ)) hp)

/-- Strict positivity $0 < p_c^{\mathrm{bond}}(\mathbb{Z}^d, x)$ for every integer $d \ge 1$ and
$x \in \mathbb{Z}^d$. -/
theorem bondCritProb_intLatticeGraph_pos {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    0 < (intLatticeGraph d).bondCritProb x := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 1 / (2 * (d : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  exact hpos.trans_le (one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb hd x)

/-- **Broadbent–Hammersley nontrivial phase-transition bounds on $\mathbb{Z}^d$**: for every
dimension $d \ge 2$ and vertex $x \in \mathbb{Z}^d$,
$0 < \frac{1}{2d - 1} \le p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) \le \frac{7}{8} < 1$. -/
theorem broadbent_hammersley_bondCritProb_bounds {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    0 < (1 : ℝ) / (2 * (d : ℝ) - 1) ∧
      (1 : ℝ) / (2 * (d : ℝ) - 1) ≤ (intLatticeGraph d).bondCritProb x ∧
      (intLatticeGraph d).bondCritProb x ≤ 7 / 8 ∧
      (7 : ℝ) / 8 < 1 := by
  have hd1 : 1 ≤ d := by omega
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact ⟨div_pos zero_lt_one (by linarith),
    one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb hd1 x,
    bondCritProb_intLatticeGraph_le_seven_eighths hd x, by norm_num⟩

/-- **Almost-sure absence of global infinite clusters in subcritical $\mathbb{Z}^d$
($\mathbb{R}$-valued)**: for every $d \ge 1$ and $p \in [0, \frac{1}{2d - 1})$,
$\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 0$. -/
theorem bondMeasure_real_bondGlobalInfEvent_intLatticeGraph_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {p : unitInterval} (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) :
    ((intLatticeGraph d).bondMeasure p).real (intLatticeGraph d).bondGlobalInfEvent = 0 :=
  (intLatticeGraph d).bondMeasure_real_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb
    (connected_intLatticeGraph d)
    (lt_of_lt_of_le hp
      (one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb hd (0 : Fin d → ℤ)))

/-- **Almost-sure absence of global infinite clusters in subcritical $\mathbb{Z}^d$
($\mathbb{R}_{\ge 0}^\infty$-valued)**: for every $d \ge 1$ and $p \in [0, \frac{1}{2d - 1})$,
$\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 0$. -/
theorem bondMeasure_bondGlobalInfEvent_intLatticeGraph_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {p : unitInterval} (hp : (p : ℝ) < 1 / (2 * (d : ℝ) - 1)) :
    (intLatticeGraph d).bondMeasure p (intLatticeGraph d).bondGlobalInfEvent = 0 :=
  (intLatticeGraph d).bondMeasure_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb
    (connected_intLatticeGraph d)
    (lt_of_lt_of_le hp
      (one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb hd (0 : Fin d → ℤ)))

end IntLatticeSupercriticality

section NonVacuityWitnesses

/-- Non-vacuity phase-transition witness on `intLatticeGraph 2`: at $p = 7 / 8$, the percolation
density satisfies $\theta_{\mathbb{Z}^2}^{\mathrm{bond}}(7 / 8, 0) \ge 27 / 32 > 0$, whereas at
$p = 0$ one has $\theta_{\mathbb{Z}^2}^{\mathrm{bond}}(0, 0) = 0$. -/
theorem exists_supercritical_and_subcritical_intLatticeGraph_two_witness :
    ∃ p_sup : unitInterval, (p_sup : ℝ) = 7 / 8 ∧
      (27 : ℝ) / 32 ≤ (intLatticeGraph 2).bondTheta p_sup 0 ∧
      0 < (intLatticeGraph 2).bondTheta p_sup 0 ∧
      (intLatticeGraph 2).bondTheta 0 0 = 0 :=
  ⟨⟨7 / 8, by constructor <;> norm_num⟩, rfl,
    bondTheta_intLatticeGraph_two_ge_of_seven_eighths_le le_rfl 0,
    bondTheta_intLatticeGraph_two_pos_of_seven_eighths_le le_rfl 0,
    (intLatticeGraph 2).bondTheta_zero 0⟩

end NonVacuityWitnesses

end SimpleGraph
