module

public import PaperLib.AlgebraicGeometry.Tropical.Curve.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tropical Curve Chip Firing, Lattice Isometries, and Morphisms

Distance formulas and point chip-firing rational functions on tropical curves, primitive integer
vectors and lattice length in `ℝⁿ`, local lattice isometries from tropical curves into `ℝⁿ`,
loopless models, tropical curve morphisms, and isomorphisms.

## Main declarations
1. `TropicalCurve.dist_edgeMap_eq_min_of_notMem_openEdgeSet`,
   `TropicalCurve.dist_rayMap_eq_add_of_notMem_openRaySet`,
   `TropicalCurve.isPiecewiseIntegralAffine_dist`, `TropicalCurve.chipFiringPointInf`,
   `TropicalCurve.chipFiringPoint`, `TropicalCurve.rightSlope_chipFiringPoint_edge`,
   `TropicalCurve.rightSlope_chipFiringPoint_ray`.
2. `IsPrimitiveIntVec`, `IsPrimitiveIntVec.ne_zero`, `IsPrimitiveIntVec.neg`,
   `isPrimitiveIntVec_single`, `IsPrimitiveIntVec.eq_of_pos_smul_eq`, `latticeLength`,
   `latticeLength_nonneg`, `latticeLength_zero`, `latticeLength_smul_of_isPrimitiveIntVec`,
   `latticeLength_neg`.
3. `TropicalCurve.IsLocalLatticeIsometry`,
   `TropicalCurve.IsLocalLatticeIsometry.isPiecewiseIntegralAffine_coord`,
   `TropicalCurve.IsLocalLatticeIsometry.continuous`,
   `TropicalCurve.IsLocalLatticeIsometry.exists_local_latticeLength_eq_edge`,
   `TropicalCurve.IsLocalLatticeIsometry.exists_local_latticeLength_eq_ray`.
4. `TropicalCurve.IsLoopless`, `TropicalCurve.IsModelOf`, `TropicalCurve.IsModelMorphism`,
   `TropicalCurve.IsMorphism`, `TropicalCurve.IsIso`, `TropicalCurve.isMorphism_id_of_isLoopless`,
   `TropicalCurve.isIso_id_of_isLoopless`, `isLoopless_unitSegmentCurve`,
   `isLoopless_realLineCurve`.

## References

* JuAe Song, *Congruences on tropical rational function semifields and tropical curves*,
  arXiv:2305.04204 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace AlgebraicGeometry.Tropical

/-! ### 1. Point Distances and Chip-Firing Moves -/

namespace TropicalCurve

variable {V BEdge Ray : Type*}

private lemma abs_dist_edgeMap_sub_le (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    (e : BEdge) (u v : ℝ) :
    |dist x₀ (Γ.graph.edgeMap e v) - dist x₀ (Γ.graph.edgeMap e u)| ≤ |v - u| := by
  rw [dist_comm x₀ (Γ.graph.edgeMap e v), dist_comm x₀ (Γ.graph.edgeMap e u)]
  exact (abs_dist_sub_le _ _ x₀).trans (by rw [dist_comm]; exact Γ.graph.dist_edgeMap_le e u v)

private lemma abs_dist_rayMap_sub_le (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    (r : Ray) (u v : ℝ) :
    |dist x₀ (Γ.graph.rayMap r v) - dist x₀ (Γ.graph.rayMap r u)| ≤ |v - u| := by
  rw [dist_comm x₀ (Γ.graph.rayMap r v), dist_comm x₀ (Γ.graph.rayMap r u)]
  exact (abs_dist_sub_le _ _ x₀).trans (by rw [dist_comm]; exact Γ.graph.dist_rayMap_le r u v)

/-- Exact distance from a point `x₀ ∉ Γ.graph.openEdgeSet e` to points along edge `e`. -/
theorem dist_edgeMap_eq_min_of_notMem_openEdgeSet (Γ : TropicalCurve V BEdge Ray)
    (x₀ : Γ.graph.Point) (e : BEdge) (hx₀ : x₀ ∉ Γ.graph.openEdgeSet e)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Γ.graph.edgeLen e)) :
    dist x₀ (Γ.graph.edgeMap e t) =
      min (dist x₀ (.vertex (Γ.graph.src e)) + t)
        (dist x₀ (.vertex (Γ.graph.tgt e)) + (Γ.graph.edgeLen e - t)) := by
  classical
  set L := Γ.graph.edgeLen e
  set ds := dist x₀ (.vertex (Γ.graph.src e))
  set dt := dist x₀ (.vertex (Γ.graph.tgt e))
  refine le_antisymm (le_min ?_ ?_) ?_
  · have hd0 : dist (.vertex (Γ.graph.src e) : Γ.graph.Point) (Γ.graph.edgeMap e t) ≤ |t - 0| := by
      rw [← Γ.graph.edgeMap_zero e]; exact Γ.graph.dist_edgeMap_le e 0 t
    exact (dist_triangle _ _ _).trans ((add_le_add le_rfl hd0).trans_eq
      (by rw [sub_zero, abs_of_nonneg ht.1]))
  · have hdL : dist (.vertex (Γ.graph.tgt e) : Γ.graph.Point) (Γ.graph.edgeMap e t) ≤ |t - L| := by
      rw [← Γ.graph.edgeMap_edgeLen e]; exact Γ.graph.dist_edgeMap_le e L t
    exact (dist_triangle _ _ _).trans ((add_le_add le_rfl hdL).trans_eq
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]))
  · let uV : V → ℝ := fun v ↦ dist x₀ (.vertex v)
    let uE : BEdge → ℝ → ℝ := fun e' s ↦
      if e' = e then min (ds + s) (dt + (L - s)) else dist x₀ (Γ.graph.edgeMap e' s)
    let uR : Ray → ℝ → ℝ := fun r s ↦ dist x₀ (Γ.graph.rayMap r s)
    have hst : dist (.vertex (Γ.graph.src e) : Γ.graph.Point) (.vertex (Γ.graph.tgt e)) ≤ L := by
      have h := Γ.graph.dist_edgeMap_le e 0 L
      rwa [Γ.graph.edgeMap_zero e, Γ.graph.edgeMap_edgeLen e, sub_zero,
        abs_of_pos (Γ.graph.edgeLen_pos e)] at h
    have he0 : uE e 0 = uV (Γ.graph.src e) := by
      simp only [uE, uV, ↓reduceIte, add_zero, sub_zero]
      exact min_eq_left <| (dist_triangle _ (.vertex (Γ.graph.tgt e)) _).trans
        (add_le_add le_rfl (by rw [dist_comm]; exact hst))
    have heL : uE e L = uV (Γ.graph.tgt e) := by
      simp only [uE, uV, ↓reduceIte, sub_self, add_zero]
      exact min_eq_right <| (dist_triangle _ (.vertex (Γ.graph.src e)) _).trans
        (add_le_add le_rfl hst)
    have hlip := Γ.graph.abs_sub_le_dist_of_edge_ray_lipschitz (f := Γ.graph.mkFun uV uE uR)
      (fun e' u hu v hv ↦ by
        by_cases he' : e' = e
        · subst he'
          rw [Γ.graph.mkFun_edgeMap uV uE uR e' he0 heL hv,
            Γ.graph.mkFun_edgeMap uV uE uR e' he0 heL hu]
          simp only [uE, ↓reduceIte]
          refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
          · rw [show ds + v - (ds + u) = v - u by ring]
          · rw [show dt + (L - v) - (dt + (L - u)) = -(v - u) by ring, abs_neg]
        · have h0' : uE e' 0 = uV (Γ.graph.src e') := by simp [uE, uV, he', Γ.graph.edgeMap_zero]
          have hL' : uE e' (Γ.graph.edgeLen e') = uV (Γ.graph.tgt e') := by
            simp [uE, uV, he', Γ.graph.edgeMap_edgeLen]
          rw [Γ.graph.mkFun_edgeMap uV uE uR e' h0' hL' hv,
            Γ.graph.mkFun_edgeMap uV uE uR e' h0' hL' hu]
          simp only [uE, he', ↓reduceIte]; exact Γ.abs_dist_edgeMap_sub_le x₀ e' u v)
      (fun r u hu v hv ↦ by
        have hr0 : uR r 0 = uV (Γ.graph.rayOrigin r) := by simp [uR, uV, Γ.graph.rayMap_zero]
        rw [Γ.graph.mkFun_rayMap uV uE uR r hr0 hv, Γ.graph.mkFun_rayMap uV uE uR r hr0 hu]
        exact Γ.abs_dist_rayMap_sub_le x₀ r u v)
      x₀ (Γ.graph.edgeMap e t)
    have hx₀_val : Γ.graph.mkFun uV uE uR x₀ = 0 := by
      cases x₀ with
      | vertex v => rw [Γ.graph.mkFun_vertex]; exact dist_self _
      | ray r s =>
        rw [Γ.graph.mkFun_ray]; dsimp only [uR]; rw [Γ.graph.rayMap_coe_Ioi r s, dist_self]
      | edge e' s =>
        have hne : e' ≠ e := fun h ↦ hx₀ (h ▸ Γ.graph.edge_mem_openEdgeSet e' s)
        rw [Γ.graph.mkFun_edge]; simp only [uE, hne, ↓reduceIte]
        rw [Γ.graph.edgeMap_coe_Ioo e' s, dist_self]
    rw [Γ.graph.mkFun_edgeMap uV uE uR e he0 heL ht, hx₀_val, sub_zero] at hlip
    simp only [uE, ↓reduceIte] at hlip
    have hnn : 0 ≤ min (ds + t) (dt + (L - t)) :=
      le_min (add_nonneg dist_nonneg ht.1) (add_nonneg dist_nonneg (sub_nonneg.mpr ht.2))
    rwa [abs_of_nonneg hnn] at hlip

/-- Exact distance from a point `x₀ ∉ Γ.graph.openRaySet r` to points along ray `r`. -/
theorem dist_rayMap_eq_add_of_notMem_openRaySet (Γ : TropicalCurve V BEdge Ray)
    (x₀ : Γ.graph.Point) (r : Ray) (hx₀ : x₀ ∉ Γ.graph.openRaySet r)
    {t : ℝ} (ht : 0 ≤ t) :
    dist x₀ (Γ.graph.rayMap r t) = dist x₀ (.vertex (Γ.graph.rayOrigin r)) + t := by
  classical
  set dr := dist x₀ (.vertex (Γ.graph.rayOrigin r))
  refine le_antisymm ?_ ?_
  · exact (dist_triangle _ (Γ.graph.rayMap r 0) _).trans_eq
      (by rw [Γ.graph.dist_rayMap_eq_abs_sub r le_rfl ht, sub_zero, abs_of_nonneg ht,
        Γ.graph.rayMap_zero r])
  · let uV : V → ℝ := fun v ↦ dist x₀ (.vertex v)
    let uE : BEdge → ℝ → ℝ := fun e s ↦ dist x₀ (Γ.graph.edgeMap e s)
    let uR : Ray → ℝ → ℝ := fun r' s ↦
      if r' = r then dr + s else dist x₀ (Γ.graph.rayMap r' s)
    have hr0 : uR r 0 = uV (Γ.graph.rayOrigin r) := by simp [uR, uV, dr]
    have hlip := Γ.graph.abs_sub_le_dist_of_edge_ray_lipschitz (f := Γ.graph.mkFun uV uE uR)
      (fun e u hu v hv ↦ by
        have h0' : uE e 0 = uV (Γ.graph.src e) := by simp [uE, uV, Γ.graph.edgeMap_zero]
        have hL' : uE e (Γ.graph.edgeLen e) = uV (Γ.graph.tgt e) := by
          simp [uE, uV, Γ.graph.edgeMap_edgeLen]
        rw [Γ.graph.mkFun_edgeMap uV uE uR e h0' hL' hv,
          Γ.graph.mkFun_edgeMap uV uE uR e h0' hL' hu]
        exact Γ.abs_dist_edgeMap_sub_le x₀ e u v)
      (fun r' u hu v hv ↦ by
        by_cases hr' : r' = r
        · subst hr'
          rw [Γ.graph.mkFun_rayMap uV uE uR r' hr0 hv,
            Γ.graph.mkFun_rayMap uV uE uR r' hr0 hu]
          simp only [uR, ↓reduceIte, add_sub_add_left_eq_sub, le_refl]
        · have h0' : uR r' 0 = uV (Γ.graph.rayOrigin r') := by
            simp [uR, uV, hr', Γ.graph.rayMap_zero]
          rw [Γ.graph.mkFun_rayMap uV uE uR r' h0' hv,
            Γ.graph.mkFun_rayMap uV uE uR r' h0' hu]
          simp only [uR, hr', ↓reduceIte]; exact Γ.abs_dist_rayMap_sub_le x₀ r' u v)
      x₀ (Γ.graph.rayMap r t)
    have hx₀_val : Γ.graph.mkFun uV uE uR x₀ = 0 := by
      cases x₀ with
      | vertex v => rw [Γ.graph.mkFun_vertex]; exact dist_self _
      | edge e s =>
        rw [Γ.graph.mkFun_edge]; dsimp only [uE]; rw [Γ.graph.edgeMap_coe_Ioo e s, dist_self]
      | ray r' s =>
        have hne : r' ≠ r := fun h ↦ hx₀ (h ▸ Γ.graph.ray_mem_openRaySet r' s)
        rw [Γ.graph.mkFun_ray]; simp only [uR, hne, ↓reduceIte]
        rw [Γ.graph.rayMap_coe_Ioi r' s, dist_self]
    rw [Γ.graph.mkFun_rayMap uV uE uR r hr0 ht, hx₀_val, sub_zero] at hlip
    simp only [uR, ↓reduceIte] at hlip
    rwa [abs_of_nonneg (add_nonneg dist_nonneg ht)] at hlip

private lemma min_eq_neg_max_neg (a b : ℝ) : min a b = -max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

private lemma rightSlopeOnIcc_min_mem {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : MetricGraph.IsPiecewiseAffineOnIcc a b f)
    (hg : MetricGraph.IsPiecewiseAffineOnIcc a b g) (ha : a ≤ t) (hb : t < b) :
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ min (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b f t ∨
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ min (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b g t := by
  have h := rightSlopeOnIcc_max_mem hf.neg hg.neg ha hb
  rw [MetricGraph.rightSlopeOnIcc_congr (hf.neg.max hg.neg).neg
    (fun s _ ↦ min_eq_neg_max_neg (f s) (g s)) ha hb]
  have hnm := MetricGraph.rightSlopeOnIcc_smul (-1 : ℝ) (hf.neg.max hg.neg) ha hb
  have hnf := MetricGraph.rightSlopeOnIcc_smul (-1 : ℝ) hf ha hb
  have hng := MetricGraph.rightSlopeOnIcc_smul (-1 : ℝ) hg ha hb
  simp only [neg_one_mul] at hnm hnf hng
  rw [hnm]
  rcases h with h1 | h2
  · left; rw [h1, hnf, neg_neg]
  · right; rw [h2, hng, neg_neg]

private lemma isPA_and_intSlope_abs_sub_Icc (a b t₀ : ℝ) :
    MetricGraph.IsPiecewiseAffineOnIcc a b (fun t ↦ |t - t₀|) ∧
      ∀ t ∈ Set.Ico a b,
        MetricGraph.rightSlopeOnIcc a b (fun s ↦ |s - t₀|) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hf := MetricGraph.isPiecewiseAffineOnIcc_affine a b 1 (-t₀)
  have hg := MetricGraph.isPiecewiseAffineOnIcc_affine a b (-1) t₀
  have heq : (fun t : ℝ ↦ |t - t₀|) = fun t ↦ max ((1 : ℝ) * t + (-t₀)) ((-1 : ℝ) * t + t₀) := by
    ext t; simp [abs_eq_max_neg, sub_eq_add_neg]; ring_nf
  rw [heq]
  refine ⟨hf.max hg, fun t ht ↦ ?_⟩
  rcases rightSlopeOnIcc_max_mem hf hg ht.1 ht.2 with h | h <;> rw [h]
  · exact ⟨1, by simpa using (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2
      (f := fun s ↦ (1 : ℝ) * s + (-t₀)) (fun _ _ ↦ rfl)).symm⟩
  · exact ⟨-1, by simpa using (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2
      (f := fun s ↦ (-1 : ℝ) * s + t₀) (fun _ _ ↦ rfl)).symm⟩

/-- Distance from any fixed point `x₀` is piecewise integral-affine on `Γ.graph`. -/
theorem isPiecewiseIntegralAffine_dist (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point) :
    Γ.graph.IsPiecewiseIntegralAffine (fun x ↦ dist x₀ x) := by
  have hedge : ∀ e : BEdge,
      MetricGraph.IsPiecewiseAffineOnIcc 0 (Γ.graph.edgeLen e)
          (fun t ↦ dist x₀ (Γ.graph.edgeMap e t)) ∧
        ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e),
          MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
              (fun s ↦ dist x₀ (Γ.graph.edgeMap e s)) t ∈
            Set.range ((↑) : ℤ → ℝ) := fun e ↦ by
    set L := Γ.graph.edgeLen e
    by_cases hx₀ : x₀ ∈ Γ.graph.openEdgeSet e
    · obtain ⟨t₀, rfl⟩ := (Γ.graph.mem_openEdgeSet_iff e).mp hx₀
      set d := dist (MetricGraph.Point.vertex (Γ.graph.src e) : Γ.graph.Point)
        (.vertex (Γ.graph.tgt e))
      have hcongr : ∀ t ∈ Set.Icc 0 L,
          dist (MetricGraph.Point.edge e t₀) (Γ.graph.edgeMap e t) =
            min |t - t₀.val| (L + d - |t - t₀.val|) := fun t ht ↦ by
        rw [← Γ.graph.edgeMap_coe_Ioo e t₀,
          Γ.graph.dist_edgeMap_eq_min e ⟨t₀.property.1.le, t₀.property.2.le⟩ ht]
        congr 1; dsimp only [L, d]; ring
      obtain ⟨habs_pa, habs_int⟩ := isPA_and_intSlope_abs_sub_Icc 0 L t₀.val
      have h2_pa : MetricGraph.IsPiecewiseAffineOnIcc 0 L (fun t ↦ L + d - |t - t₀.val|) :=
        (MetricGraph.isPiecewiseAffineOnIcc_const 0 L (L + d)).sub habs_pa
      refine ⟨(habs_pa.min h2_pa).congr hcongr, fun t ht ↦ ?_⟩
      rw [MetricGraph.rightSlopeOnIcc_congr (habs_pa.min h2_pa) hcongr ht.1 ht.2]
      rcases rightSlopeOnIcc_min_mem habs_pa h2_pa ht.1 ht.2 with h | h <;> rw [h]
      · exact habs_int t ht
      · obtain ⟨k, hk⟩ := habs_int t ht
        have hsub : (fun s : ℝ ↦ L + d - |s - t₀.val|) =
            fun s ↦ (L + d) + (-1 : ℝ) * |s - t₀.val| := by ext s; ring
        refine ⟨-k, ?_⟩
        rw [hsub, MetricGraph.rightSlopeOnIcc_add
            (MetricGraph.isPiecewiseAffineOnIcc_const 0 L (L + d)) (habs_pa.smul (-1)) ht.1 ht.2,
          MetricGraph.rightSlopeOnIcc_const _ ht.1 ht.2, zero_add,
          MetricGraph.rightSlopeOnIcc_smul (-1) habs_pa ht.1 ht.2, ← hk]
        simp
    · set ds := dist x₀ (.vertex (Γ.graph.src e))
      set dt := dist x₀ (.vertex (Γ.graph.tgt e))
      have hcongr : ∀ t ∈ Set.Icc 0 L, dist x₀ (Γ.graph.edgeMap e t) =
          min ((1 : ℝ) * t + ds) ((-1 : ℝ) * t + (dt + L)) := fun t ht ↦ by
        rw [Γ.dist_edgeMap_eq_min_of_notMem_openEdgeSet x₀ e hx₀ ht]
        congr 1 <;> (dsimp only [L, ds, dt]; ring)
      have hf := MetricGraph.isPiecewiseAffineOnIcc_affine 0 L 1 ds
      have hg := MetricGraph.isPiecewiseAffineOnIcc_affine 0 L (-1) (dt + L)
      refine ⟨(hf.min hg).congr hcongr, fun t ht ↦ ?_⟩
      rw [MetricGraph.rightSlopeOnIcc_congr (hf.min hg) hcongr ht.1 ht.2]
      rcases rightSlopeOnIcc_min_mem hf hg ht.1 ht.2 with h | h <;> rw [h]
      · exact ⟨1, by simpa using (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1
          ht.2 (f := fun s ↦ (1 : ℝ) * s + ds) (fun _ _ ↦ rfl)).symm⟩
      · exact ⟨-1, by simpa using (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1
          ht.2 (f := fun s ↦ (-1 : ℝ) * s + (dt + L)) (fun _ _ ↦ rfl)).symm⟩
  have hray : ∀ r : Ray,
      MetricGraph.IsPiecewiseAffineOnIci (fun t ↦ dist x₀ (Γ.graph.rayMap r t)) ∧
        ∀ t ≥ 0, MetricGraph.rightSlopeOnIci (fun s ↦ dist x₀ (Γ.graph.rayMap r s)) t ∈
          Set.range ((↑) : ℤ → ℝ) := fun r ↦ by
    by_cases hx₀ : x₀ ∈ Γ.graph.openRaySet r
    · obtain ⟨t₀, rfl⟩ := (Γ.graph.mem_openRaySet_iff r).mp hx₀
      have hcongr : ∀ t ≥ 0,
          dist (MetricGraph.Point.ray r t₀) (Γ.graph.rayMap r t) = |t - t₀.val| :=
        fun t ht ↦ by
          rw [← Γ.graph.rayMap_coe_Ioi r t₀, Γ.graph.dist_rayMap_eq_abs_sub r t₀.property.le ht]
      have hpa_abs : MetricGraph.IsPiecewiseAffineOnIci (fun t ↦ |t - t₀.val|) := by
        rw [MetricGraph.isPiecewiseAffineOnIci_iff]
        exact ⟨t₀.val, t₀.property.le,
            (isPA_and_intSlope_abs_sub_Icc 0 t₀.val t₀.val).1, 1, -t₀.val,
          fun t ht ↦ by rw [abs_of_nonneg (sub_nonneg.mpr ht)]; ring⟩
      refine ⟨hpa_abs.congr hcongr, fun t ht ↦ ?_⟩
      rw [MetricGraph.rightSlopeOnIci_def]
      have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
      rw [MetricGraph.rightSlopeOnIcc_congr (isPA_and_intSlope_abs_sub_Icc 0 _ t₀.val).1
        (fun s hs ↦ hcongr s hs.1) ht hlt]
      exact (isPA_and_intSlope_abs_sub_Icc 0 _ t₀.val).2 t ⟨ht, hlt⟩
    · set dr := dist x₀ (.vertex (Γ.graph.rayOrigin r))
      have hcongr : ∀ t ≥ 0, dist x₀ (Γ.graph.rayMap r t) = (1 : ℝ) * t + dr := fun t ht ↦ by
        rw [Γ.dist_rayMap_eq_add_of_notMem_openRaySet x₀ r hx₀ ht]; ring
      have hpa := MetricGraph.isPiecewiseAffineOnIci_affine 1 dr
      refine ⟨hpa.congr hcongr, fun t ht ↦ ?_⟩
      rw [MetricGraph.rightSlopeOnIci_def]
      have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
      rw [MetricGraph.rightSlopeOnIcc_congr (hpa.toIcc _) (fun s hs ↦ hcongr s hs.1) ht hlt]
      exact ⟨1, by simpa using (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht hlt
        (f := fun s ↦ (1 : ℝ) * s + dr) (fun _ _ ↦ rfl)).symm⟩
  exact ⟨⟨fun e ↦ (hedge e).1, fun r ↦ (hray r).1⟩, fun e ↦ (hedge e).2, fun r ↦ (hray r).2⟩

/-- Unbounded point chip-firing rational function `x ↦ -dist x₀ x` on `Γ`. -/
noncomputable def chipFiringPointInf (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point) :
    Γ.RatFunc :=
  .finite (fun x ↦ -dist x₀ x) (Γ.isPiecewiseIntegralAffine_dist x₀).neg

lemma chipFiringPointInf_def (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point) :
    Γ.chipFiringPointInf x₀ =
      .finite (fun x ↦ -dist x₀ x) (Γ.isPiecewiseIntegralAffine_dist x₀).neg := by rfl

@[simp]
lemma chipFiringPointInf_evalFinite (Γ : TropicalCurve V BEdge Ray) (x₀ x : Γ.graph.Point) :
    RatFunc.evalFinite x (Γ.chipFiringPointInf x₀) =
      MaxTropical.trop ((-dist x₀ x : ℝ) : WithBot ℝ) := by
  rw [chipFiringPointInf_def, RatFunc.evalFinite_finite]

lemma chipFiringPointInf_evalFinite_self (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point) :
    RatFunc.evalFinite x₀ (Γ.chipFiringPointInf x₀) = 1 := by
  simp [chipFiringPointInf_evalFinite]

theorem chipFiringPointInf_evalFinite_eq_one_iff (Γ : TropicalCurve V BEdge Ray)
    (x₀ x : Γ.graph.Point) :
    RatFunc.evalFinite x (Γ.chipFiringPointInf x₀) = 1 ↔ x = x₀ := by
  rw [chipFiringPointInf_evalFinite]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h1 := congrArg MaxTropical.untrop h
  simp only [MaxTropical.untrop_trop, MaxTropical.untrop_one, WithBot.coe_eq_zero] at h1
  exact (dist_eq_zero.mp (neg_eq_zero.mp h1)).symm

@[simp]
theorem chipFiringPointInf_evalExt_infty (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    (r : Ray) :
    (Γ.chipFiringPointInf x₀).evalExt (.infty r) = ⊥ := by
  have hev : ∃ R c : ℝ, ∀ t ≥ R, -dist x₀ (Γ.graph.rayMap r t) = (-1 : ℝ) * t + c := by
    by_cases hx₀ : x₀ ∈ Γ.graph.openRaySet r
    · obtain ⟨t₀, rfl⟩ := (Γ.graph.mem_openRaySet_iff r).mp hx₀
      refine ⟨t₀.val, t₀.val, fun t ht ↦ ?_⟩
      rw [← Γ.graph.rayMap_coe_Ioi r t₀,
        Γ.graph.dist_rayMap_eq_abs_sub r t₀.property.le (le_trans t₀.property.le ht),
        abs_of_nonneg (sub_nonneg.mpr ht)]; ring
    · refine ⟨0, -dist x₀ (.vertex (Γ.graph.rayOrigin r)), fun t ht ↦ ?_⟩
      rw [Γ.dist_rayMap_eq_add_of_notMem_openRaySet x₀ r hx₀ ht]; ring
  obtain ⟨R, c, hRc⟩ := hev
  have h1 : Tendsto (fun t : ℝ ↦ ((-dist x₀ (Γ.graph.rayMap r t) : ℝ) : EReal)) atTop
      (𝓝 ((Γ.chipFiringPointInf x₀).evalExt (.infty r))) := by
    rw [chipFiringPointInf_def, RatFunc.evalExt_def]
    exact RatFunc.tendsto_rayLimit ((Γ.isPiecewiseIntegralAffine_dist x₀).neg.isPiecewiseAffine.2 r)
  have h2 : Tendsto (fun t : ℝ ↦ ((-dist x₀ (Γ.graph.rayMap r t) : ℝ) : EReal)) atTop (𝓝 ⊥) := by
    have hEq : (fun t ↦ ((-dist x₀ (Γ.graph.rayMap r t) : ℝ) : EReal)) =ᶠ[atTop]
        (fun t ↦ (((-1 : ℝ) * t + c : ℝ) : EReal)) :=
      Filter.eventually_atTop.mpr ⟨R, fun t ht ↦ congrArg ((↑) : ℝ → EReal) (hRc t ht)⟩
    rw [tendsto_congr' hEq, EReal.tendsto_coe_nhds_bot_iff]
    exact (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)).atBot_add
      tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- Bounded point chip-firing rational function `x ↦ -min (dist x₀ x) L` for `L > 0`. -/
noncomputable def chipFiringPoint (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    {L : ℝ} (_hL : 0 < L) : Γ.RatFunc :=
  Γ.chipFiringPointInf x₀ + RatFunc.const Γ (-L)

lemma chipFiringPoint_def (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    {L : ℝ} (hL : 0 < L) :
    Γ.chipFiringPoint x₀ hL = Γ.chipFiringPointInf x₀ + RatFunc.const Γ (-L) := by rfl

@[simp]
theorem chipFiringPoint_evalFinite (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    {L : ℝ} (hL : 0 < L) (x : Γ.graph.Point) :
    RatFunc.evalFinite x (Γ.chipFiringPoint x₀ hL) =
      MaxTropical.trop ((-min (dist x₀ x) L : ℝ) : WithBot ℝ) := by
  rw [chipFiringPoint_def, map_add, chipFiringPointInf_evalFinite, RatFunc.evalFinite_const,
    ← MaxTropical.trop_max, ← WithBot.coe_max, min_eq_neg_max_neg, neg_neg]

theorem chipFiringPoint_evalExt_infty (Γ : TropicalCurve V BEdge Ray) (x₀ : Γ.graph.Point)
    {L : ℝ} (hL : 0 < L) (r : Ray) :
    (Γ.chipFiringPoint x₀ hL).evalExt (.infty r) = (-L : EReal) := by
  have hev : ∃ R : ℝ, ∀ t ≥ R, max (-dist x₀ (Γ.graph.rayMap r t)) (-L) = -L := by
    by_cases hx₀ : x₀ ∈ Γ.graph.openRaySet r
    · obtain ⟨t₀, rfl⟩ := (Γ.graph.mem_openRaySet_iff r).mp hx₀
      have ht₀ : 0 < t₀.val := t₀.property
      refine ⟨t₀.val + L, fun t ht ↦ max_eq_right ?_⟩
      rw [← Γ.graph.rayMap_coe_Ioi r t₀,
        Γ.graph.dist_rayMap_eq_abs_sub r ht₀.le (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨L, fun t ht ↦ max_eq_right ?_⟩
      rw [Γ.dist_rayMap_eq_add_of_notMem_openRaySet x₀ r hx₀ (le_trans hL.le ht)]
      linarith [dist_nonneg (x := x₀) (y := .vertex (Γ.graph.rayOrigin r))]
  obtain ⟨R, hR⟩ := hev
  have h1 : Tendsto
      (fun t : ℝ ↦ ((max (-dist x₀ (Γ.graph.rayMap r t)) (-L) : ℝ) : EReal)) atTop
      (𝓝 ((Γ.chipFiringPoint x₀ hL).evalExt (.infty r))) := by
    rw [chipFiringPoint_def, chipFiringPointInf_def, RatFunc.const_def, RatFunc.finite_add_finite,
      RatFunc.evalExt_def]
    exact RatFunc.tendsto_rayLimit
      ((isPiecewiseIntegralAffine_max (Γ.isPiecewiseIntegralAffine_dist x₀).neg
        (isPiecewiseIntegralAffine_const Γ.graph (-L))).isPiecewiseAffine.2 r)
  have h2 : Tendsto
      (fun t : ℝ ↦ ((max (-dist x₀ (Γ.graph.rayMap r t)) (-L) : ℝ) : EReal)) atTop
      (𝓝 ((-L : ℝ) : EReal)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨R, fun t ht ↦ (congrArg ((↑) : ℝ → EReal) (hR t ht)).symm⟩)
  exact tendsto_nhds_unique h1 h2

/-- At an interior point of a bounded edge `e`, `chipFiringPoint` has right-hand slope `-1`. -/
theorem rightSlope_chipFiringPoint_edge (Γ : TropicalCurve V BEdge Ray) (e : BEdge)
    {t₀ L : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e)) (hL : 0 < L) :
    MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
      (fun s ↦ -min (dist (Γ.graph.edgeMap e t₀) (Γ.graph.edgeMap e s)) L) t₀ = -1 := by
  set ε := min L (Γ.graph.edgeLen e / 2)
  have hε : 0 < ε := lt_min hL (half_pos (Γ.graph.edgeLen_pos e))
  refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht₀.1.le ht₀.2 hε fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 (Γ.graph.edgeLen e) :=
    ⟨le_trans ht₀.1.le hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdiff : s - t₀ ≤ ε := by linarith [hs.2.trans (min_le_right _ _)]
  have habs : |s - t₀| = s - t₀ := abs_of_nonneg (sub_nonneg.mpr hs.1)
  have hdist : dist (Γ.graph.edgeMap e t₀) (Γ.graph.edgeMap e s) = s - t₀ := by
    rw [Γ.graph.dist_edgeMap_eq_abs_sub_of_le_half e ⟨ht₀.1.le, ht₀.2.le⟩ hs_mem
      (by rw [habs]; exact hdiff.trans (min_le_right _ _)), habs]
  rw [hdist, dist_self, min_eq_left hL.le, min_eq_left (hdiff.trans (min_le_left _ _))]; ring

/-- Along any ray `r` at `t₀ ≥ 0`, `chipFiringPoint` has right-hand slope `-1`. -/
theorem rightSlope_chipFiringPoint_ray (Γ : TropicalCurve V BEdge Ray) (r : Ray)
    {t₀ L : ℝ} (ht₀ : 0 ≤ t₀) (hL : 0 < L) :
    MetricGraph.rightSlopeOnIci
      (fun s ↦ -min (dist (Γ.graph.rayMap r t₀) (Γ.graph.rayMap r s)) L) t₀ = -1 := by
  rw [MetricGraph.rightSlopeOnIci_def]
  have hlt : t₀ < max 1 (t₀ + 1) := lt_of_lt_of_le (lt_add_one t₀) (le_max_right 1 (t₀ + 1))
  refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht₀ hlt hL fun s hs ↦ ?_
  have hdiff : s - t₀ ≤ L := by linarith [hs.2.trans (min_le_right _ _)]
  rw [Γ.graph.dist_rayMap_eq_abs_sub r ht₀ (le_trans ht₀ hs.1),
    abs_of_nonneg (sub_nonneg.mpr hs.1), dist_self, min_eq_left hL.le, min_eq_left hdiff]; ring

end TropicalCurve

/-! ### 2. Primitive Integer Vectors and Lattice Length -/

/-- A vector `v : Fin n → ℝ` is a primitive integer vector if it lies in `ℤⁿ` and the greatest
common divisor of its entries' absolute values is `1`. -/
def IsPrimitiveIntVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℤ, (∀ i, v i = (w i : ℝ)) ∧ Finset.univ.gcd (fun i ↦ (w i).natAbs) = 1

lemma isPrimitiveIntVec_def {n : ℕ} (v : Fin n → ℝ) :
    IsPrimitiveIntVec v =
      (∃ w : Fin n → ℤ, (∀ i, v i = (w i : ℝ)) ∧ Finset.univ.gcd (fun i ↦ (w i).natAbs) = 1) :=
  by rfl

lemma isPrimitiveIntVec_iff {n : ℕ} (v : Fin n → ℝ) :
    IsPrimitiveIntVec v ↔
      ∃ w : Fin n → ℤ, (∀ i, v i = (w i : ℝ)) ∧ Finset.univ.gcd (fun i ↦ (w i).natAbs) = 1 :=
  by rfl

theorem IsPrimitiveIntVec.ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : IsPrimitiveIntVec v) : v ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hgcd⟩ := hv
  have hw0 : ∀ i, (w i).natAbs = 0 := fun i ↦ by
    have : (w i : ℝ) = 0 := by rw [← hw i, h0]; rfl
    exact Int.natAbs_eq_zero.mpr (Int.cast_eq_zero.mp this)
  have hgcd0 : Finset.univ.gcd (fun i ↦ (w i).natAbs) = 0 :=
    (Finset.gcd_eq_zero_iff).mpr fun i _ ↦ hw0 i
  omega

theorem IsPrimitiveIntVec.neg {n : ℕ} {v : Fin n → ℝ} (hv : IsPrimitiveIntVec v) :
    IsPrimitiveIntVec (-v) := by
  obtain ⟨w, hw, hgcd⟩ := hv
  exact ⟨-w, fun i ↦ by simp [hw i], by simpa using hgcd⟩

theorem isPrimitiveIntVec_single {n : ℕ} (i₀ : Fin n) :
    IsPrimitiveIntVec (Pi.single i₀ (1 : ℝ)) := by
  let w : Fin n → ℤ := Pi.single i₀ (1 : ℤ)
  refine ⟨w, fun i ↦ ?_, Nat.eq_one_of_dvd_one ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [w]
    · simp [w, hi]
  · simpa [w] using Finset.gcd_dvd (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ (w i).natAbs) (Finset.mem_univ i₀)

private lemma finset_gcd_mul_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    s.gcd (fun i ↦ f i * c) = s.gcd f * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.gcd_insert, ih]; exact Nat.gcd_mul_right (f a) c (s.gcd f)

/-- Two positive scalar multiples of primitive integer vectors that coincide must have equal
scalars and equal primitive directions. -/
theorem IsPrimitiveIntVec.eq_of_pos_smul_eq {n : ℕ} {lam₁ lam₂ : ℝ} {v₁ v₂ : Fin n → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hv₁ : IsPrimitiveIntVec v₁)
    (hv₂ : IsPrimitiveIntVec v₂) (heq : lam₁ • v₁ = lam₂ • v₂) :
    lam₁ = lam₂ ∧ v₁ = v₂ := by
  have hv₁_ne := hv₁.ne_zero
  obtain ⟨w₁, hw₁, hgcd₁⟩ := hv₁
  obtain ⟨w₂, hw₂, hgcd₂⟩ := hv₂
  have hne₁ : ∃ i₀ : Fin n, w₁ i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv₁_ne (funext fun i ↦ by simp [hw₁ i, hall i])
  obtain ⟨i₀, hi₀⟩ := hne₁
  have hcoord : ∀ i : Fin n, lam₁ * (w₁ i : ℝ) = lam₂ * (w₂ i : ℝ) := fun i ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, hw₁ i, hw₂ i] using congrFun heq i
  have habs : ∀ i : Fin n, lam₁ * ((w₁ i).natAbs : ℝ) = lam₂ * ((w₂ i).natAbs : ℝ) := fun i ↦ by
    have h := congrArg abs (hcoord i)
    rwa [abs_mul, abs_mul, abs_of_pos hlam₁, abs_of_pos hlam₂, ← Int.cast_abs, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast] at h
  have hcross : ∀ i : Fin n, (w₁ i).natAbs * (w₂ i₀).natAbs = (w₂ i).natAbs * (w₁ i₀).natAbs := by
    intro i
    have hR : ((w₁ i).natAbs * (w₂ i₀).natAbs : ℝ) = ((w₂ i).natAbs * (w₁ i₀).natAbs : ℝ) := by
      refine mul_left_cancel₀ (mul_pos hlam₁ hlam₂).ne' ?_
      calc lam₁ * lam₂ * ((w₁ i).natAbs * (w₂ i₀).natAbs : ℝ)
          = (lam₁ * (w₁ i).natAbs) * (lam₂ * (w₂ i₀).natAbs) := by ring
        _ = (lam₂ * (w₂ i).natAbs) * (lam₁ * (w₁ i₀).natAbs) := by rw [habs i, habs i₀]
        _ = lam₁ * lam₂ * ((w₂ i).natAbs * (w₁ i₀).natAbs : ℝ) := by ring
    exact_mod_cast hR
  have hab_eq : (w₂ i₀).natAbs = (w₁ i₀).natAbs := by
    have hfg : Finset.univ.gcd (fun i ↦ (w₁ i).natAbs * (w₂ i₀).natAbs) =
        Finset.univ.gcd (fun i ↦ (w₂ i).natAbs * (w₁ i₀).natAbs) :=
      Finset.gcd_congr rfl fun i _ ↦ hcross i
    rw [finset_gcd_mul_right, finset_gcd_mul_right, hgcd₁, hgcd₂, one_mul, one_mul] at hfg
    exact hfg
  have hlam : lam₁ = lam₂ := by
    have h0 := habs i₀; rw [hab_eq] at h0
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hi₀)) h0
  refine ⟨hlam, funext fun i ↦ ?_⟩
  have h := congrFun heq i; simp only [Pi.smul_apply, smul_eq_mul, hlam] at h
  exact mul_left_cancel₀ hlam₂.ne' h

/-- Lattice length of a vector `u : Fin n → ℝ` lying in a rational direction (`u = λ • v` with
`λ ≥ 0` and `v` primitive integer), and `0` otherwise. -/
noncomputable def latticeLength {n : ℕ} (u : Fin n → ℝ) : ℝ := by
  classical
  exact
    if h : ∃ lam : ℝ, 0 ≤ lam ∧ ∃ v : Fin n → ℝ, IsPrimitiveIntVec v ∧ u = lam • v
    then Classical.choose h else 0

lemma latticeLength_def {n : ℕ} (u : Fin n → ℝ) :
    latticeLength u =
      (by
        classical
        exact
          if h : ∃ lam : ℝ, 0 ≤ lam ∧ ∃ v : Fin n → ℝ, IsPrimitiveIntVec v ∧ u = lam • v
          then Classical.choose h else 0) := by rfl

theorem latticeLength_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ latticeLength u := by
  classical
  rw [latticeLength_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

@[simp]
theorem latticeLength_zero {n : ℕ} : latticeLength (0 : Fin n → ℝ) = 0 := by
  classical
  rw [latticeLength_def]
  split_ifs with h
  · obtain ⟨_, v, hv, heq⟩ := Classical.choose_spec h
    rcases smul_eq_zero.mp heq.symm with hlam | hv0
    · exact hlam
    · exact absurd hv0 hv.ne_zero
  · rfl

/-- The lattice length of `lam • v` for `0 ≤ lam` and primitive integer `v` equals `lam`. -/
theorem latticeLength_smul_of_isPrimitiveIntVec {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {v : Fin n → ℝ} (hv : IsPrimitiveIntVec v) :
    latticeLength (lam • v) = lam := by
  classical
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · have hex : ∃ lam' : ℝ, 0 ≤ lam' ∧ ∃ v' : Fin n → ℝ, IsPrimitiveIntVec v' ∧
        lam • v = lam' • v' := ⟨lam, hpos.le, v, hv, rfl⟩
    rw [latticeLength_def]
    simp only [hex, ↓reduceDIte]
    obtain ⟨hlam', v', hv', heq⟩ := Classical.choose_spec hex
    have hpos' : 0 < Classical.choose hex := by
      refine lt_of_le_of_ne hlam' fun h0 ↦ ?_
      rw [← h0, zero_smul] at heq
      rcases smul_eq_zero.mp heq with hl | hv0
      · exact hpos.ne' hl
      · exact hv.ne_zero hv0
    exact (hv'.eq_of_pos_smul_eq hpos' hpos hv heq.symm).1

@[simp]
theorem latticeLength_neg {n : ℕ} (u : Fin n → ℝ) : latticeLength (-u) = latticeLength u := by
  classical
  by_cases h : ∃ lam : ℝ, 0 ≤ lam ∧ ∃ v : Fin n → ℝ, IsPrimitiveIntVec v ∧ u = lam • v
  · obtain ⟨lam, hlam, v, hv, rfl⟩ := h
    rw [← smul_neg, latticeLength_smul_of_isPrimitiveIntVec hlam hv.neg,
      latticeLength_smul_of_isPrimitiveIntVec hlam hv]
  · have hneg : ¬ ∃ lam : ℝ, 0 ≤ lam ∧ ∃ v : Fin n → ℝ, IsPrimitiveIntVec v ∧ -u = lam • v := by
      rintro ⟨lam, hlam, v, hv, heq⟩
      exact h ⟨lam, hlam, -v, hv.neg, by rw [smul_neg, ← heq, neg_neg]⟩
    rw [latticeLength_def, latticeLength_def]
    simp only [hneg, h, ↓reduceDIte]

private lemma latticeLength_sub_smul {n : ℕ} {v : Fin n → ℝ} (hv : IsPrimitiveIntVec v)
    (s₁ s₂ : ℝ) : latticeLength ((s₂ - s₁) • v) = |s₂ - s₁| := by
  rcases le_total s₁ s₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact latticeLength_smul_of_isPrimitiveIntVec (sub_nonneg.mpr h12) hv
  · rw [show (s₂ - s₁) • v = -((s₁ - s₂) • v) by ext i; simp; ring, latticeLength_neg,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact latticeLength_smul_of_isPrimitiveIntVec (sub_nonneg.mpr h21) hv

/-! ### 3. Local Lattice Isometries and Tropical Curve Morphisms -/

namespace TropicalCurve

variable {V BEdge Ray : Type*}

/-- A map `θ : Γ.graph.Point → Fin n → ℝ` is a local lattice isometry if each coordinate is
piecewise affine along every edge and ray and every right-hand velocity vector is a primitive
integer vector. -/
def IsLocalLatticeIsometry {n : ℕ} (Γ : TropicalCurve V BEdge Ray)
    (θ : Γ.graph.Point → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, Γ.graph.IsPiecewiseAffine (fun x ↦ θ x i)) ∧
  (∀ e : BEdge, ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e), IsPrimitiveIntVec fun i ↦
    MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e) (fun s ↦ θ (Γ.graph.edgeMap e s) i) t) ∧
  (∀ r : Ray, ∀ t ≥ 0, IsPrimitiveIntVec fun i ↦
    MetricGraph.rightSlopeOnIci (fun s ↦ θ (Γ.graph.rayMap r s) i) t)

lemma isLocalLatticeIsometry_def {n : ℕ} (Γ : TropicalCurve V BEdge Ray)
    (θ : Γ.graph.Point → Fin n → ℝ) :
    Γ.IsLocalLatticeIsometry θ =
      ((∀ i : Fin n, Γ.graph.IsPiecewiseAffine (fun x ↦ θ x i)) ∧
        (∀ e : BEdge, ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e), IsPrimitiveIntVec fun i ↦
          MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
            (fun s ↦ θ (Γ.graph.edgeMap e s) i) t) ∧
        (∀ r : Ray, ∀ t ≥ 0, IsPrimitiveIntVec fun i ↦
          MetricGraph.rightSlopeOnIci (fun s ↦ θ (Γ.graph.rayMap r s) i) t)) := by rfl

lemma isLocalLatticeIsometry_iff {n : ℕ} (Γ : TropicalCurve V BEdge Ray)
    (θ : Γ.graph.Point → Fin n → ℝ) :
    Γ.IsLocalLatticeIsometry θ ↔
      (∀ i : Fin n, Γ.graph.IsPiecewiseAffine (fun x ↦ θ x i)) ∧
      (∀ e : BEdge, ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e), IsPrimitiveIntVec fun i ↦
        MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
          (fun s ↦ θ (Γ.graph.edgeMap e s) i) t) ∧
      (∀ r : Ray, ∀ t ≥ 0, IsPrimitiveIntVec fun i ↦
        MetricGraph.rightSlopeOnIci (fun s ↦ θ (Γ.graph.rayMap r s) i) t) := by rfl

/-- Every coordinate of a local lattice isometry is piecewise integral-affine. -/
theorem IsLocalLatticeIsometry.isPiecewiseIntegralAffine_coord {n : ℕ}
    {Γ : TropicalCurve V BEdge Ray} {θ : Γ.graph.Point → Fin n → ℝ}
    (hθ : Γ.IsLocalLatticeIsometry θ) (i : Fin n) :
    Γ.graph.IsPiecewiseIntegralAffine (fun x ↦ θ x i) := by
  refine ⟨hθ.1 i, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · obtain ⟨w, hw, _⟩ := hθ.2.1 e t ht; exact ⟨w i, (hw i).symm⟩
  · obtain ⟨w, hw, _⟩ := hθ.2.2 r t ht; exact ⟨w i, (hw i).symm⟩

/-- Every local lattice isometry is continuous on `Γ.graph.Point`. -/
theorem IsLocalLatticeIsometry.continuous {n : ℕ} {Γ : TropicalCurve V BEdge Ray}
    {θ : Γ.graph.Point → Fin n → ℝ} (hθ : Γ.IsLocalLatticeIsometry θ) :
    Continuous θ := by
  have := Γ.finiteBEdge; have := Γ.finiteRay
  exact continuous_pi fun i ↦ (hθ.1 i).continuous

/-- Locally along any bounded edge `e`, a local lattice isometry preserves distances via
`latticeLength`. -/
theorem IsLocalLatticeIsometry.exists_local_latticeLength_eq_edge {n : ℕ}
    {Γ : TropicalCurve V BEdge Ray} {θ : Γ.graph.Point → Fin n → ℝ}
    (hθ : Γ.IsLocalLatticeIsometry θ) (e : BEdge) {t : ℝ} (ht : t ∈ Set.Ico 0 (Γ.graph.edgeLen e)) :
    ∃ ε > 0, ∀ s₁ ∈ Set.Icc t (min (Γ.graph.edgeLen e) (t + ε)),
      ∀ s₂ ∈ Set.Icc t (min (Γ.graph.edgeLen e) (t + ε)),
        latticeLength (θ (Γ.graph.edgeMap e s₂) - θ (Γ.graph.edgeMap e s₁)) = |s₂ - s₁| := by
  choose εi hεi_pos hεi_aff using fun i ↦ ((hθ.1 i).1 e).exists_right_affine ht.1 ht.2
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    have : IsEmpty (Fin n) := ⟨fun i ↦ hempty ⟨i, Finset.mem_univ i⟩⟩
    exact (hθ.2.1 e t ht).ne_zero (funext fun i ↦ isEmptyElim i)
  let ε : ℝ := (Finset.univ : Finset (Fin n)).inf' hne εi
  refine ⟨ε, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hεi_pos i, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  set v : Fin n → ℝ := fun i ↦
    MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e) (fun u ↦ θ (Γ.graph.edgeMap e u) i) t
  have hsub : θ (Γ.graph.edgeMap e s₂) - θ (Γ.graph.edgeMap e s₁) = (s₂ - s₁) • v := by
    ext i
    have hle : ε ≤ εi i := Finset.inf'_le εi (Finset.mem_univ i)
    have h1 := hεi_aff i s₁ ⟨hs₁.1, hs₁.2.trans (min_le_min_left _ (by linarith))⟩
    have h2 := hεi_aff i s₂ ⟨hs₂.1, hs₂.2.trans (min_le_min_left _ (by linarith))⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2]; ring
  rw [hsub]; exact latticeLength_sub_smul (hθ.2.1 e t ht) s₁ s₂

/-- Locally along any ray `r`, a local lattice isometry preserves distances via `latticeLength`. -/
theorem IsLocalLatticeIsometry.exists_local_latticeLength_eq_ray {n : ℕ}
    {Γ : TropicalCurve V BEdge Ray} {θ : Γ.graph.Point → Fin n → ℝ}
    (hθ : Γ.IsLocalLatticeIsometry θ) (r : Ray) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ε > 0, ∀ s₁ ∈ Set.Icc t (t + ε), ∀ s₂ ∈ Set.Icc t (t + ε),
      latticeLength (θ (Γ.graph.rayMap r s₂) - θ (Γ.graph.rayMap r s₁)) = |s₂ - s₁| := by
  set B := max 1 (t + 1)
  have hlt : t < B := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
  choose εi hεi_pos hεi_aff using fun i ↦ (((hθ.1 i).2 r).toIcc B).exists_right_affine ht hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    have : IsEmpty (Fin n) := ⟨fun i ↦ hempty ⟨i, Finset.mem_univ i⟩⟩
    exact (hθ.2.2 r t ht).ne_zero (funext fun i ↦ isEmptyElim i)
  let ε : ℝ := min (B - t) ((Finset.univ : Finset (Fin n)).inf' hne εi)
  refine ⟨ε, lt_min (sub_pos.mpr hlt) ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hεi_pos i),
    fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  set v : Fin n → ℝ := fun i ↦
    MetricGraph.rightSlopeOnIci (fun u ↦ θ (Γ.graph.rayMap r u) i) t
  have hsub : θ (Γ.graph.rayMap r s₂) - θ (Γ.graph.rayMap r s₁) = (s₂ - s₁) • v := by
    ext i
    have hleB : t + ε ≤ B := by
      linarith [min_le_left (B - t) ((Finset.univ : Finset (Fin n)).inf' hne εi)]
    have hlei : ε ≤ εi i := (min_le_right _ _).trans (Finset.inf'_le εi (Finset.mem_univ i))
    have h1 := hεi_aff i s₁ ⟨hs₁.1, le_min (hs₁.2.trans hleB) (by linarith [hs₁.2])⟩
    have h2 := hεi_aff i s₂ ⟨hs₂.1, le_min (hs₂.2.trans hleB) (by linarith [hs₂.2])⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, v,
      MetricGraph.rightSlopeOnIci_def]; ring
  rw [hsub]; exact latticeLength_sub_smul (hθ.2.2 r t ht) s₁ s₂

/-- A tropical curve model is loopless if no bounded edge has equal endpoints. -/
def IsLoopless (Γ : TropicalCurve V BEdge Ray) : Prop :=
  ∀ e : BEdge, Γ.graph.src e ≠ Γ.graph.tgt e

lemma isLoopless_def (Γ : TropicalCurve V BEdge Ray) :
    Γ.IsLoopless = (∀ e : BEdge, Γ.graph.src e ≠ Γ.graph.tgt e) := by rfl

lemma isLoopless_iff (Γ : TropicalCurve V BEdge Ray) :
    Γ.IsLoopless ↔ ∀ e : BEdge, Γ.graph.src e ≠ Γ.graph.tgt e := by rfl

/-- A tropical curve `Γ'` is a model of `Γ` via a homeomorphism `e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint`
if `e` restricts to an isometry equivalence between the finite metric graphs. -/
def IsModelOf {V' BEdge' Ray' : Type*} (Γ' : TropicalCurve V' BEdge' Ray')
    (Γ : TropicalCurve V BEdge Ray) (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) : Prop :=
  ∃ f : Γ'.graph.Point ≃ᵢ Γ.graph.Point, ∀ x : Γ'.graph.Point, e (.finite x) = .finite (f x)

lemma isModelOf_def {V' BEdge' Ray' : Type*} (Γ' : TropicalCurve V' BEdge' Ray')
    (Γ : TropicalCurve V BEdge Ray) (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) :
    Γ'.IsModelOf Γ e =
      (∃ f : Γ'.graph.Point ≃ᵢ Γ.graph.Point,
        ∀ x : Γ'.graph.Point, e (.finite x) = .finite (f x)) := by rfl

lemma isModelOf_iff {V' BEdge' Ray' : Type*} (Γ' : TropicalCurve V' BEdge' Ray')
    (Γ : TropicalCurve V BEdge Ray) (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) :
    Γ'.IsModelOf Γ e ↔
      ∃ f : Γ'.graph.Point ≃ᵢ Γ.graph.Point,
        ∀ x : Γ'.graph.Point, e (.finite x) = .finite (f x) := by rfl

theorem isModelOf_refl (Γ : TropicalCurve V BEdge Ray) :
    Γ.IsModelOf Γ (Homeomorph.refl Γ.ExtPoint) :=
  ⟨IsometryEquiv.refl _, fun _ ↦ rfl⟩

theorem IsModelOf.symm {V' BEdge' Ray' : Type*} {Γ' : TropicalCurve V' BEdge' Ray'}
    {Γ : TropicalCurve V BEdge Ray} {e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint} (h : Γ'.IsModelOf Γ e) :
    Γ.IsModelOf Γ' e.symm := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun x ↦ e.injective ?_⟩
  rw [e.apply_symm_apply, hf (f.symm x), f.apply_symm_apply]

theorem IsModelOf.trans {V₁ B₁ R₁ V₂ B₂ R₂ V₃ B₃ R₃ : Type*}
    {Γ₁ : TropicalCurve V₁ B₁ R₁} {Γ₂ : TropicalCurve V₂ B₂ R₂} {Γ₃ : TropicalCurve V₃ B₃ R₃}
    {e₁ : Γ₁.ExtPoint ≃ₜ Γ₂.ExtPoint} {e₂ : Γ₂.ExtPoint ≃ₜ Γ₃.ExtPoint}
    (h₁ : Γ₁.IsModelOf Γ₂ e₁) (h₂ : Γ₂.IsModelOf Γ₃ e₂) :
    Γ₁.IsModelOf Γ₃ (e₁.trans e₂) := by
  obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
  exact ⟨f₁.trans f₂, fun x ↦ by simp [hf₁ x, hf₂]⟩

section Morphisms

variable {V₁ B₁ R₁ V₂ B₂ R₂ : Type*} {Γ₁ : TropicalCurve V₁ B₁ R₁} {Γ₂ : TropicalCurve V₂ B₂ R₂}

/-- Edge-wise integer-dilation linearity condition between two tropical curve models. -/
def IsModelMorphism (ψ : Γ₁.ExtPoint → Γ₂.ExtPoint) : Prop :=
  (∀ v : V₁, ∃ w : V₂, ψ (.finite (.vertex v)) = .finite (.vertex w)) ∧
  (∀ b : B₁,
    (∃ w : V₂, ∀ t ∈ Set.Icc 0 (Γ₁.graph.edgeLen b),
      ψ (.finite (Γ₁.graph.edgeMap b t)) = .finite (.vertex w)) ∨
    (∃ (b' : B₂) (d : ℕ), 0 < d ∧ Γ₂.graph.edgeLen b' = (d : ℝ) * Γ₁.graph.edgeLen b ∧
      ((∀ t ∈ Set.Icc 0 (Γ₁.graph.edgeLen b),
          ψ (.finite (Γ₁.graph.edgeMap b t)) = .finite (Γ₂.graph.edgeMap b' ((d : ℝ) * t))) ∨
       (∀ t ∈ Set.Icc 0 (Γ₁.graph.edgeLen b), ψ (.finite (Γ₁.graph.edgeMap b t)) =
          .finite (Γ₂.graph.edgeMap b' ((d : ℝ) * (Γ₁.graph.edgeLen b - t))))))) ∧
  (∀ r : R₁,
    (∃ w : V₂, ∀ t ≥ 0, ψ (.finite (Γ₁.graph.rayMap r t)) = .finite (.vertex w)) ∨
    (∃ (r' : R₂) (d : ℕ), 0 < d ∧ ∀ t ≥ 0,
      ψ (.finite (Γ₁.graph.rayMap r t)) = .finite (Γ₂.graph.rayMap r' ((d : ℝ) * t))))

lemma isModelMorphism_iff (ψ : Γ₁.ExtPoint → Γ₂.ExtPoint) :
    IsModelMorphism ψ ↔
      (∀ v : V₁, ∃ w : V₂, ψ (.finite (.vertex v)) = .finite (.vertex w)) ∧
      (∀ b : B₁,
        (∃ w : V₂, ∀ t ∈ Set.Icc 0 (Γ₁.graph.edgeLen b),
          ψ (.finite (Γ₁.graph.edgeMap b t)) = .finite (.vertex w)) ∨
        (∃ (b' : B₂) (d : ℕ), 0 < d ∧ Γ₂.graph.edgeLen b' = (d : ℝ) * Γ₁.graph.edgeLen b ∧
          ((∀ t ∈ Set.Icc 0 (Γ₁.graph.edgeLen b),
              ψ (.finite (Γ₁.graph.edgeMap b t)) = .finite (Γ₂.graph.edgeMap b' ((d : ℝ) * t))) ∨
           (∀ t ∈ Set.Icc 0 (Γ₁.graph.edgeLen b), ψ (.finite (Γ₁.graph.edgeMap b t)) =
              .finite (Γ₂.graph.edgeMap b' ((d : ℝ) * (Γ₁.graph.edgeLen b - t))))))) ∧
      (∀ r : R₁,
        (∃ w : V₂, ∀ t ≥ 0, ψ (.finite (Γ₁.graph.rayMap r t)) = .finite (.vertex w)) ∨
        (∃ (r' : R₂) (d : ℕ), 0 < d ∧ ∀ t ≥ 0,
          ψ (.finite (Γ₁.graph.rayMap r t)) = .finite (Γ₂.graph.rayMap r' ((d : ℝ) * t)))) := by rfl

/-- A continuous map `φ : Γ₁.ExtPoint → Γ₂.ExtPoint` is a morphism of tropical curves if there
exist loopless finite models `Γ₁'` of `Γ₁` and `Γ₂'` of `Γ₂` with respect to which `φ` satisfies
`IsModelMorphism`. -/
def IsMorphism (φ : Γ₁.ExtPoint → Γ₂.ExtPoint) : Prop :=
  Continuous φ ∧
    ∃ (nV₁ nE₁ nR₁ nV₂ nE₂ nR₂ : ℕ) (Γ₁' : TropicalCurve (Fin nV₁) (Fin nE₁) (Fin nR₁))
      (Γ₂' : TropicalCurve (Fin nV₂) (Fin nE₂) (Fin nR₂))
      (e₁ : Γ₁'.ExtPoint ≃ₜ Γ₁.ExtPoint) (e₂ : Γ₂'.ExtPoint ≃ₜ Γ₂.ExtPoint),
      Γ₁'.IsLoopless ∧ Γ₂'.IsLoopless ∧ Γ₁'.IsModelOf Γ₁ e₁ ∧ Γ₂'.IsModelOf Γ₂ e₂ ∧
      IsModelMorphism (fun p ↦ e₂.symm (φ (e₁ p)))

lemma isMorphism_def (φ : Γ₁.ExtPoint → Γ₂.ExtPoint) :
    IsMorphism φ = (Continuous φ ∧
      ∃ (nV₁ nE₁ nR₁ nV₂ nE₂ nR₂ : ℕ) (Γ₁' : TropicalCurve (Fin nV₁) (Fin nE₁) (Fin nR₁))
        (Γ₂' : TropicalCurve (Fin nV₂) (Fin nE₂) (Fin nR₂))
        (e₁ : Γ₁'.ExtPoint ≃ₜ Γ₁.ExtPoint) (e₂ : Γ₂'.ExtPoint ≃ₜ Γ₂.ExtPoint),
        Γ₁'.IsLoopless ∧ Γ₂'.IsLoopless ∧ Γ₁'.IsModelOf Γ₁ e₁ ∧ Γ₂'.IsModelOf Γ₂ e₂ ∧
        IsModelMorphism (fun p ↦ e₂.symm (φ (e₁ p)))) := by rfl

lemma isMorphism_iff (φ : Γ₁.ExtPoint → Γ₂.ExtPoint) :
    IsMorphism φ ↔ Continuous φ ∧
      ∃ (nV₁ nE₁ nR₁ nV₂ nE₂ nR₂ : ℕ) (Γ₁' : TropicalCurve (Fin nV₁) (Fin nE₁) (Fin nR₁))
        (Γ₂' : TropicalCurve (Fin nV₂) (Fin nE₂) (Fin nR₂))
        (e₁ : Γ₁'.ExtPoint ≃ₜ Γ₁.ExtPoint) (e₂ : Γ₂'.ExtPoint ≃ₜ Γ₂.ExtPoint),
        Γ₁'.IsLoopless ∧ Γ₂'.IsLoopless ∧ Γ₁'.IsModelOf Γ₁ e₁ ∧ Γ₂'.IsModelOf Γ₂ e₂ ∧
        IsModelMorphism (fun p ↦ e₂.symm (φ (e₁ p))) := by rfl

theorem IsMorphism.continuous {φ : Γ₁.ExtPoint → Γ₂.ExtPoint} (hφ : IsMorphism φ) :
    Continuous φ := hφ.1

private noncomputable def combIsoExtFun (φ : Γ₁.graph.CombIso Γ₂.graph) :
    Γ₁.ExtPoint → Γ₂.ExtPoint
  | .finite x => .finite (φ.pointEquiv x)
  | .infty r => .infty (φ.rayEquiv r)

private lemma continuous_combIsoExtFun (φ : Γ₁.graph.CombIso Γ₂.graph) :
    Continuous (combIsoExtFun (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ) := by
  rw [continuous_def]; intro U hU; rw [Γ₁.isOpen_extPoint_iff]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have hpre : ExtPoint.finite ⁻¹' (combIsoExtFun (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ⁻¹' U) =
        φ.toIsometryEquiv ⁻¹' (ExtPoint.finite ⁻¹' U) := by
      ext x; simp [combIsoExtFun, MetricGraph.CombIso.toIsometryEquiv_def]
    rw [hpre]
    exact φ.toIsometryEquiv.continuous.isOpen_preimage _ ((Γ₂.isOpen_extPoint_iff U).mp hU).1
  · obtain ⟨R, hR, htail⟩ := ((Γ₂.isOpen_extPoint_iff U).mp hU).2 (φ.rayEquiv r) hr
    exact ⟨R, hR, fun t ht ↦ by
      simpa [combIsoExtFun, MetricGraph.CombIso.pointEquiv_rayMap] using htail t ht⟩

private noncomputable def combIsoExtHomeomorph (φ : Γ₁.graph.CombIso Γ₂.graph) :
    Γ₁.ExtPoint ≃ₜ Γ₂.ExtPoint where
  toFun := combIsoExtFun φ
  invFun := combIsoExtFun φ.symm
  left_inv p := by
    cases p with
    | finite x =>
      simp only [combIsoExtFun, ← MetricGraph.CombIso.pointEquiv_symm]
      exact congrArg ExtPoint.finite (φ.pointEquiv.symm_apply_apply x)
    | infty r => exact congrArg ExtPoint.infty (φ.rayEquiv.symm_apply_apply r)
  right_inv p := by
    cases p with
    | finite y =>
      simp only [combIsoExtFun, ← MetricGraph.CombIso.pointEquiv_symm]
      exact congrArg ExtPoint.finite (φ.pointEquiv.apply_symm_apply y)
    | infty r => exact congrArg ExtPoint.infty (φ.rayEquiv.apply_symm_apply r)
  continuous_toFun := continuous_combIsoExtFun φ
  continuous_invFun := continuous_combIsoExtFun φ.symm

/-- Every loopless tropical curve admits a `Fin`-indexed loopless model, and its identity map
is a morphism of tropical curves. -/
theorem isMorphism_id_of_isLoopless (Γ : TropicalCurve V BEdge Ray) (hL : Γ.IsLoopless) :
    IsMorphism (id : Γ.ExtPoint → Γ.ExtPoint) := by
  have := Γ.finiteV; have := Γ.finiteBEdge; have := Γ.finiteRay
  obtain ⟨nV, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨nE, ⟨eE⟩⟩ := Finite.exists_equiv_fin BEdge
  obtain ⟨nR, ⟨eR⟩⟩ := Finite.exists_equiv_fin Ray
  let G' : MetricGraph (Fin nV) (Fin nE) (Fin nR) :=
    MetricGraph.ofEdgeLen (fun b ↦ eV (Γ.graph.src (eE.symm b)))
      (fun b ↦ eV (Γ.graph.tgt (eE.symm b))) (fun b ↦ Γ.graph.edgeLen (eE.symm b))
      (fun b ↦ Γ.graph.edgeLen_pos (eE.symm b)) (fun r ↦ eV (Γ.graph.rayOrigin (eR.symm r)))
  let φ : G'.CombIso Γ.graph :=
    { vEquiv := eV.symm, bEdgeEquiv := eE.symm, rayEquiv := eR.symm
      endpoints_eq := fun b ↦ by simp [G'], edgeLen_eq := fun b ↦ by simp [G']
      rayOrigin_eq := fun r ↦ by simp [G'] }
  let Γ' : TropicalCurve (Fin nV) (Fin nE) (Fin nR) :=
    { graph := G', finiteV := inferInstance, finiteBEdge := inferInstance
      finiteRay := inferInstance, isConnected := φ.isConnected_iff.mpr Γ.isConnected }
  have hL' : Γ'.IsLoopless := fun b h ↦ hL (eE.symm b) (eV.injective h)
  have : Fact G'.IsPreconnected := ⟨Γ'.isConnected.isPreconnected⟩
  let e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint := combIsoExtHomeomorph φ
  have hmod : Γ'.IsModelOf Γ e := ⟨φ.toIsometryEquiv, fun _ ↦ rfl⟩
  refine ⟨continuous_id, nV, nE, nR, nV, nE, nR, Γ', Γ', e, e, hL', hL', hmod, hmod,
    fun v ↦ ⟨v, by simp⟩,
    fun b ↦ Or.inr ⟨b, 1, zero_lt_one, by simp, Or.inl fun t _ ↦ by simp⟩,
    fun r ↦ Or.inr ⟨r, 1, zero_lt_one, fun t _ ↦ by simp⟩⟩

/-- An isomorphism of tropical curves is a bijective morphism whose inverse is also a morphism. -/
def IsIso (φ : Γ₁.ExtPoint → Γ₂.ExtPoint) : Prop :=
  Function.Bijective φ ∧ IsMorphism φ ∧
    ∀ ψ : Γ₂.ExtPoint → Γ₁.ExtPoint,
      Function.LeftInverse ψ φ → Function.RightInverse ψ φ → IsMorphism ψ

lemma isIso_def (φ : Γ₁.ExtPoint → Γ₂.ExtPoint) :
    IsIso φ = (Function.Bijective φ ∧ IsMorphism φ ∧
      ∀ ψ : Γ₂.ExtPoint → Γ₁.ExtPoint,
        Function.LeftInverse ψ φ → Function.RightInverse ψ φ → IsMorphism ψ) := by rfl

lemma isIso_iff (φ : Γ₁.ExtPoint → Γ₂.ExtPoint) :
    IsIso φ ↔ Function.Bijective φ ∧ IsMorphism φ ∧
      ∀ ψ : Γ₂.ExtPoint → Γ₁.ExtPoint,
        Function.LeftInverse ψ φ → Function.RightInverse ψ φ → IsMorphism ψ := by rfl

theorem isIso_id_of_isLoopless (Γ : TropicalCurve V BEdge Ray) (hL : Γ.IsLoopless) :
    IsIso (id : Γ.ExtPoint → Γ.ExtPoint) := by
  refine ⟨Function.bijective_id, Γ.isMorphism_id_of_isLoopless hL, fun ψ hLψ _ ↦ ?_⟩
  have : ψ = id := funext hLψ; rw [this]; exact Γ.isMorphism_id_of_isLoopless hL

end Morphisms

end TropicalCurve

theorem isLoopless_unitSegmentCurve : unitSegmentCurve.IsLoopless := by
  intro _; simp [unitSegmentCurve_graph]

theorem isLoopless_realLineCurve : realLineCurve.IsLoopless :=
  fun e ↦ Empty.elim e

end AlgebraicGeometry.Tropical
