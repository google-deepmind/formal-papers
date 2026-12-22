module

public import PaperLib.Order.Interval.Subdivision
public import TauCeti.Topology.PL.Map

import TauCeti.Topology.PL.Compact

/-!
# Piecewise-Linear Curves, Interval Subdivisions, and Polygonal Interpolation

Convex polyhedral intervals on `ℝ`, equivalence of piecewise linearity, piecewise affineness, and
finite interval subdivisions for maps `g : ℝ → F` on compact real intervals `[a, b]`, and polygonal
secant affine interpolation along strictly monotone node sequences.

## Main declarations

- `TauCeti.isConvexPolyhedron_Iic`, `TauCeti.isConvexPolyhedron_Ici`,
  `TauCeti.isConvexPolyhedron_Icc`, `TauCeti.isConvexPolyhedron_singleton_real`
- `TauCeti.eq_Icc_sInf_sSup_of_isCompact_convex`, `TauCeti.sInf_le_sSup_of_isCompact_nonempty`
- `TauCeti.isPLOn_Icc_iff_isPiecewiseAffineOn`,
  `TauCeti.isPiecewiseAffineOn_Icc_of_isIntervalSubdivision`,
  `TauCeti.IsPiecewiseAffineOn.exists_strictIntervalSubdivision_eqOn`,
  `TauCeti.IsPiecewiseAffineOn.exists_intervalSubdivision_eqOn`,
  `TauCeti.isPLOn_Icc_iff_exists_isIntervalSubdivision`,
  `TauCeti.isPLOn_Icc_iff_exists_isStrictIntervalSubdivision`,
  `TauCeti.isPLOn_Icc_tfae`
- `TauCeti.secantAffineMap`, `TauCeti.secantAffineMap_def`, `TauCeti.secantAffineMap_apply`,
  `TauCeti.secantAffineMap_apply_castSucc`, `TauCeti.secantAffineMap_apply_succ`,
  `TauCeti.secantAffineMap_apply_lineMap`
- `TauCeti.polygonalInterp`, `TauCeti.polygonalInterp_def`,
  `TauCeti.polygonalInterp_of_le_first`, `TauCeti.polygonalInterp_of_last_le`,
  `TauCeti.polygonalInterp_eq_secantAffineMap`, `TauCeti.polygonalInterp_node`,
  `TauCeti.polygonalInterp_lineMap`, `TauCeti.image_polygonalInterp_Icc`,
  `TauCeti.isPiecewiseAffineOn_polygonalInterp`, `TauCeti.isPLOn_polygonalInterp`,
  `TauCeti.continuous_polygonalInterp`
- `TauCeti.exists_polygonalInterp_tent_not_affine`

## References

* Zhiqiang Cai, Brooke Hejnal, *Evolving Neural Network (ENN) Method for One-Dimensional Scalar
  Hyperbolic Conservation Laws: I Linear and Quadratic Fluxes*, arXiv:2312.06919 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace TauCeti

section RealPolyhedra

/-- Every closed lower half-line `(-∞, b]` in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_Iic (b : ℝ) : IsConvexPolyhedron (Set.Iic b) := by
  have hset : Set.Iic b =
      {x : ℝ | (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ b) x ≤ 0} := by
    ext x
    simp
  rw [hset]
  exact isConvexPolyhedron_setOf_le _

/-- Every closed upper half-line `[a, ∞)` in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_Ici (a : ℝ) : IsConvexPolyhedron (Set.Ici a) := by
  have hset : Set.Ici a =
      {x : ℝ | (ContinuousAffineMap.const ℝ ℝ a - ContinuousAffineMap.id ℝ ℝ) x ≤ 0} := by
    ext x
    simp
  rw [hset]
  exact isConvexPolyhedron_setOf_le _

/-- Every closed interval `[a, b]` in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_Icc (a b : ℝ) : IsConvexPolyhedron (Set.Icc a b) := by
  rw [← Set.Ici_inter_Iic]
  exact (isConvexPolyhedron_Ici a).inter (isConvexPolyhedron_Iic b)

/-- Every singleton `{a}` in `ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_singleton_real (a : ℝ) : IsConvexPolyhedron ({a} : Set ℝ) := by
  rw [← Set.Icc_self]
  exact isConvexPolyhedron_Icc a a

/-- The infimum of a nonempty compact subset of `ℝ` does not exceed its supremum. -/
theorem sInf_le_sSup_of_isCompact_nonempty {P : Set ℝ} (hP_cpt : IsCompact P)
    (hne : P.Nonempty) : sInf P ≤ sSup P :=
  (csInf_le hP_cpt.bddBelow hne.some_mem).trans (le_csSup hP_cpt.bddAbove hne.some_mem)

/-- Every nonempty compact convex subset `P` of `ℝ` equals the closed interval
`[sInf P, sSup P]`. -/
theorem eq_Icc_sInf_sSup_of_isCompact_convex {P : Set ℝ} (hP_cpt : IsCompact P)
    (hP_conv : Convex ℝ P) (hne : P.Nonempty) :
    P = Set.Icc (sInf P) (sSup P) := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨csInf_le hP_cpt.bddBelow hx,
    le_csSup hP_cpt.bddAbove hx⟩) ?_
  exact (convex_iff_ordConnected.mp hP_conv).out (hP_cpt.sInf_mem hne) (hP_cpt.sSup_mem hne)

end RealPolyhedra

section IntervalSubdivision

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {g : ℝ → F} {a b : ℝ}

/-- On any closed real interval `[a, b]`, piecewise linearity and piecewise affineness coincide. -/
theorem isPLOn_Icc_iff_isPiecewiseAffineOn :
    IsPLOn g (Set.Icc a b) ↔ IsPiecewiseAffineOn g (Set.Icc a b) := by
  refine ⟨fun hg ↦ ?_, IsPiecewiseAffineOn.isPLOn⟩
  by_cases hab : a ≤ b
  · exact hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional isCompact_Icc
  · rw [Set.Icc_eq_empty hab]
    exact isPiecewiseAffineOn_iff.mpr ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0,
      Set.empty_subset _, fun i ↦ i.elim0⟩

/-- If `s : Fin (N + 2) → ℝ` is an interval subdivision of `[a, b]` and `g` agrees with a
continuous affine map `A k` on each subinterval `[s k.castSucc, s k.succ]`, then `g` is piecewise
affine on `[a, b]`. -/
theorem isPiecewiseAffineOn_Icc_of_isIntervalSubdivision {N : ℕ} {s : Fin (N + 2) → ℝ}
    {A : Fin (N + 1) → (ℝ →ᴬ[ℝ] F)} (hs : Order.IsIntervalSubdivision s a b)
    (hA : ∀ k : Fin (N + 1), Set.EqOn g (A k) (Set.Icc (s k.castSucc) (s k.succ))) :
    IsPiecewiseAffineOn g (Set.Icc a b) := by
  refine isPiecewiseAffineOn_of_finite
    (C := fun k : Fin (N + 1) ↦ Set.Icc (s k.castSucc) (s k.succ)) (A := A)
    (fun k ↦ isConvexPolyhedron_Icc _ _) ?_
    (fun k ↦ (hA k).mono Set.inter_subset_right)
  rw [hs.iUnion_Icc_castSucc_succ (Nat.succ_pos N)]

/-- On a nondegenerate compact interval `[a, b]` with `a < b`, every map `g : ℝ → F` that is
piecewise affine on `[a, b]` admits a strict interval subdivision `s : Fin (N + 2) → ℝ` of
`[a, b]` and continuous affine pieces agreeing with `g` on each closed subinterval. -/
theorem IsPiecewiseAffineOn.exists_strictIntervalSubdivision_eqOn (hab : a < b)
    (hg : IsPiecewiseAffineOn g (Set.Icc a b)) :
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] F)),
      Order.IsStrictIntervalSubdivision s a b ∧
        ∀ k : Fin (N + 1), Set.EqOn g (A k) (Set.Icc (s k.castSucc) (s k.succ)) := by
  classical
  obtain ⟨m, C, B, hC, hcov, heq⟩ := isPiecewiseAffineOn_iff.mp hg
  let P : Fin m → Set ℝ := fun i ↦ Set.Icc a b ∩ C i
  have hP_cpt : ∀ i, IsCompact (P i) := fun i ↦ isCompact_Icc.inter_right (hC i).isClosed
  have hP_conv : ∀ i, Convex ℝ (P i) := fun i ↦ (convex_Icc a b).inter (hC i).convex
  have hP_eq : ∀ i, (P i).Nonempty → P i = Set.Icc (sInf (P i)) (sSup (P i)) :=
    fun i hne ↦ eq_Icc_sInf_sSup_of_isCompact_convex (hP_cpt i) (hP_conv i) hne
  let T : Finset ℝ :=
    (Finset.univ.filter fun i : Fin m ↦ (P i).Nonempty).biUnion
      fun i ↦ {sInf (P i), sSup (P i)}
  obtain ⟨M, s, hM, hs, -, hdisj⟩ :=
    Order.exists_strictIntervalSubdivision_disjoint_finset hab T
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hcell : ∀ k : Fin (N + 1),
      ∃ i : Fin m, Set.Icc (s k.castSucc) (s k.succ) ⊆ P i := by
    intro k
    have hlt : s k.castSucc < s k.succ := hs.apply_castSucc_lt_succ k
    let mid : ℝ := (s k.castSucc + s k.succ) / 2
    have hmid_Ioo : mid ∈ Set.Ioo (s k.castSucc) (s k.succ) :=
      ⟨left_lt_add_div_two.mpr hlt, add_div_two_lt_right.mpr hlt⟩
    have hmid_ab : mid ∈ Set.Icc a b :=
      ⟨((hs.isIntervalSubdivision.mem_Icc k.castSucc).1.trans_lt hmid_Ioo.1).le,
        (hmid_Ioo.2.trans_le (hs.isIntervalSubdivision.mem_Icc k.succ).2).le⟩
    obtain ⟨i, hiC⟩ := Set.mem_iUnion.mp (hcov hmid_ab)
    have hmidP : mid ∈ P i := ⟨hmid_ab, hiC⟩
    have hne : (P i).Nonempty := ⟨mid, hmidP⟩
    have hmemT_inf : sInf (P i) ∈ T :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩, by simp⟩
    have hmemT_sup : sSup (P i) ∈ T :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩, by simp⟩
    have hnot_inf : sInf (P i) ∉ Set.Ioo (s k.castSucc) (s k.succ) :=
      Set.disjoint_left.mp (hdisj k) hmemT_inf
    have hnot_sup : sSup (P i) ∉ Set.Ioo (s k.castSucc) (s k.succ) :=
      Set.disjoint_left.mp (hdisj k) hmemT_sup
    have hmid_Icc : mid ∈ Set.Icc (sInf (P i)) (sSup (P i)) := hP_eq i hne ▸ hmidP
    refine ⟨i, (hP_eq i hne).symm ▸ Set.Icc_subset_Icc ?_ ?_⟩
    · by_contra! hcontra
      exact hnot_inf ⟨hcontra, hmid_Icc.1.trans_lt hmid_Ioo.2⟩
    · by_contra! hcontra
      exact hnot_sup ⟨hmid_Ioo.1.trans_le hmid_Icc.2, hcontra⟩
  choose idx hidx using hcell
  exact ⟨N, s, fun k ↦ B (idx k), hs, fun k ↦ (heq (idx k)).mono (hidx k)⟩

/-- On any compact interval `[a, b]` with `a ≤ b`, every map `g : ℝ → F` that is piecewise affine
on `[a, b]` admits an interval subdivision `s : Fin (N + 2) → ℝ` of `[a, b]` and continuous affine
pieces agreeing with `g` on each closed subinterval. -/
theorem IsPiecewiseAffineOn.exists_intervalSubdivision_eqOn (hab : a ≤ b)
    (hg : IsPiecewiseAffineOn g (Set.Icc a b)) :
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] F)),
      Order.IsIntervalSubdivision s a b ∧
        ∀ k : Fin (N + 1), Set.EqOn g (A k) (Set.Icc (s k.castSucc) (s k.succ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun _ ↦ a, fun _ ↦ ContinuousAffineMap.const ℝ ℝ (g a), ?_, ?_⟩
    · exact Order.isIntervalSubdivision_iff.mpr ⟨monotone_const, rfl, rfl⟩
    · intro k x hx
      rw [Set.Icc_self, Set.mem_singleton_iff] at hx
      simp [hx]
  · obtain ⟨N, s, A, hs, hA⟩ := hg.exists_strictIntervalSubdivision_eqOn hlt
    exact ⟨N, s, A, hs.isIntervalSubdivision, hA⟩

/-- On `[a, b]` with `a ≤ b`, `g : ℝ → F` is piecewise linear if and only if `[a, b]` admits a
finite interval subdivision on whose closed cells `g` agrees with continuous affine maps. -/
theorem isPLOn_Icc_iff_exists_isIntervalSubdivision (hab : a ≤ b) :
    IsPLOn g (Set.Icc a b) ↔
      ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] F)),
        Order.IsIntervalSubdivision s a b ∧
          ∀ k : Fin (N + 1), Set.EqOn g (A k) (Set.Icc (s k.castSucc) (s k.succ)) := by
  rw [isPLOn_Icc_iff_isPiecewiseAffineOn]
  exact ⟨fun hg ↦ hg.exists_intervalSubdivision_eqOn hab,
    fun ⟨_, _, _, hs, hA⟩ ↦ isPiecewiseAffineOn_Icc_of_isIntervalSubdivision hs hA⟩

/-- On `[a, b]` with `a < b`, `g : ℝ → F` is piecewise linear if and only if `[a, b]` admits a
strict interval subdivision on whose closed cells `g` agrees with continuous affine maps. -/
theorem isPLOn_Icc_iff_exists_isStrictIntervalSubdivision (hab : a < b) :
    IsPLOn g (Set.Icc a b) ↔
      ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] F)),
        Order.IsStrictIntervalSubdivision s a b ∧
          ∀ k : Fin (N + 1), Set.EqOn g (A k) (Set.Icc (s k.castSucc) (s k.succ)) := by
  rw [isPLOn_Icc_iff_isPiecewiseAffineOn]
  exact ⟨fun hg ↦ hg.exists_strictIntervalSubdivision_eqOn hab,
    fun ⟨_, _, _, hs, hA⟩ ↦
      isPiecewiseAffineOn_Icc_of_isIntervalSubdivision hs.isIntervalSubdivision hA⟩

/-- Equivalence of piecewise linearity, piecewise affineness, and finite interval-subdivision
presentations on a compact real interval `[a, b]` (`a ≤ b`). -/
theorem isPLOn_Icc_tfae (hab : a ≤ b) :
    [IsPLOn g (Set.Icc a b),
      IsPiecewiseAffineOn g (Set.Icc a b),
      ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A : Fin (N + 1) → (ℝ →ᴬ[ℝ] F)),
        Order.IsIntervalSubdivision s a b ∧
          ∀ k : Fin (N + 1), Set.EqOn g (A k) (Set.Icc (s k.castSucc) (s k.succ))].TFAE := by
  tfae_have 1 ↔ 2 := isPLOn_Icc_iff_isPiecewiseAffineOn
  tfae_have 1 ↔ 3 := isPLOn_Icc_iff_exists_isIntervalSubdivision hab
  tfae_finish

end IntervalSubdivision

section PolygonalInterpolation

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- The `k`-th secant continuous affine map `ℝ →ᴬ[ℝ] F` associated with nodes
`s : Fin (N + 2) → ℝ` and nodal values `v : Fin (N + 2) → F`, sending `t` to
`v k.castSucc + ((s k.succ - s k.castSucc)⁻¹ * (t - s k.castSucc)) • (v k.succ - v k.castSucc)`. -/
noncomputable def secantAffineMap {N : ℕ} (s : Fin (N + 2) → ℝ) (v : Fin (N + 2) → F)
    (k : Fin (N + 1)) : ℝ →ᴬ[ℝ] F :=
  (ContinuousAffineMap.lineMap (v k.castSucc) (v k.succ)).comp
    ((s k.succ - s k.castSucc)⁻¹ •
      (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (s k.castSucc)))

/-- Definitional expansion of `TauCeti.secantAffineMap`. -/
theorem secantAffineMap_def {N : ℕ} (s : Fin (N + 2) → ℝ) (v : Fin (N + 2) → F)
    (k : Fin (N + 1)) :
    secantAffineMap s v k =
      (ContinuousAffineMap.lineMap (v k.castSucc) (v k.succ)).comp
        ((s k.succ - s k.castSucc)⁻¹ •
          (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (s k.castSucc))) := by
  rfl

/-- Pointwise evaluation formula for `TauCeti.secantAffineMap`. -/
@[simp, grind =]
theorem secantAffineMap_apply {N : ℕ} (s : Fin (N + 2) → ℝ) (v : Fin (N + 2) → F)
    (k : Fin (N + 1)) (t : ℝ) :
    secantAffineMap s v k t =
      v k.castSucc + ((s k.succ - s k.castSucc)⁻¹ * (t - s k.castSucc)) •
        (v k.succ - v k.castSucc) := by
  simp [secantAffineMap, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module',
    add_comm]

/-- Evaluating `secantAffineMap s v k` at the left node `s k.castSucc` yields `v k.castSucc`. -/
theorem secantAffineMap_apply_castSucc {N : ℕ} (s : Fin (N + 2) → ℝ) (v : Fin (N + 2) → F)
    (k : Fin (N + 1)) :
    secantAffineMap s v k (s k.castSucc) = v k.castSucc := by
  simp

/-- Evaluating `secantAffineMap s v k` at the right node `s k.succ` yields `v k.succ` whenever
`s k.castSucc < s k.succ`. -/
theorem secantAffineMap_apply_succ {N : ℕ} {s : Fin (N + 2) → ℝ} (v : Fin (N + 2) → F)
    {k : Fin (N + 1)} (hs : s k.castSucc < s k.succ) :
    secantAffineMap s v k (s k.succ) = v k.succ := by
  have hne : s k.succ - s k.castSucc ≠ 0 := sub_ne_zero.mpr hs.ne'
  simp [inv_mul_cancel₀ hne]

/-- Along `AffineMap.lineMap (s k.castSucc) (s k.succ) u`, `secantAffineMap s v k` evaluates to
`AffineMap.lineMap (v k.castSucc) (v k.succ) u` whenever `s k.castSucc < s k.succ`. -/
theorem secantAffineMap_apply_lineMap {N : ℕ} {s : Fin (N + 2) → ℝ} (v : Fin (N + 2) → F)
    {k : Fin (N + 1)} (hs : s k.castSucc < s k.succ) (u : ℝ) :
    secantAffineMap s v k (AffineMap.lineMap (s k.castSucc) (s k.succ) u) =
      AffineMap.lineMap (v k.castSucc) (v k.succ) u := by
  rw [ContinuousAffineMap.apply_lineMap, secantAffineMap_apply_castSucc,
    secantAffineMap_apply_succ v hs]

/-- Polygonal affine interpolant `ℝ → F` through nodes `s : Fin (N + 2) → ℝ` and values
`v : Fin (N + 2) → F`, extended constantly by `v 0` on `(-∞, s 0]` and by `v (Fin.last (N + 1))`
outside `(s 0, s (Fin.last (N + 1))]`. -/
noncomputable def polygonalInterp {N : ℕ} (s : Fin (N + 2) → ℝ) (v : Fin (N + 2) → F)
    (t : ℝ) : F := by
  classical
  exact if t ≤ s 0 then v 0
    else if h : ∃ k : Fin (N + 1), t ∈ Set.Ioc (s k.castSucc) (s k.succ) then
      secantAffineMap s v (Classical.choose h) t
    else v (Fin.last (N + 1))

/-- Definitional expansion of `TauCeti.polygonalInterp`. -/
theorem polygonalInterp_def {N : ℕ} (s : Fin (N + 2) → ℝ) (v : Fin (N + 2) → F) (t : ℝ) :
    polygonalInterp s v t = by
      classical
      exact if t ≤ s 0 then v 0
        else if h : ∃ k : Fin (N + 1), t ∈ Set.Ioc (s k.castSucc) (s k.succ) then
          secantAffineMap s v (Classical.choose h) t
        else v (Fin.last (N + 1)) := by
  rfl

private lemma polygonalInterp_of_mem_Ioc {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioc (s k.castSucc) (s k.succ)) :
    polygonalInterp s v t = secantAffineMap s v k t := by
  classical
  have hsub : Order.IsStrictIntervalSubdivision s (s 0) (s (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs, rfl, rfl⟩
  have h0_le : s 0 ≤ s k.castSucc := (hsub.isIntervalSubdivision.mem_Icc k.castSucc).1
  have h0_lt : s 0 < t := h0_le.trans_lt ht.1
  have hnot_le : ¬ t ≤ s 0 := not_le.mpr h0_lt
  have hex : ∃ m : Fin (N + 1), t ∈ Set.Ioc (s m.castSucc) (s m.succ) := ⟨k, ht⟩
  have hIoc_ab : t ∈ Set.Ioc (s 0) (s (Fin.last (N + 1))) :=
    ⟨h0_lt, ht.2.trans (hsub.isIntervalSubdivision.mem_Icc k.succ).2⟩
  obtain ⟨m₀, -, hm₀_uniq⟩ := hsub.isIntervalSubdivision.existsUnique_mem_Ioc hIoc_ab
  have hchoose : Classical.choose hex = k :=
    (hm₀_uniq _ (Classical.choose_spec hex)).trans (hm₀_uniq _ ht).symm
  rw [polygonalInterp_def, ite_eq_right hnot_le, dite_eq_left hex, hchoose]

/-- For `t ≤ s 0`, `polygonalInterp s v t` takes the initial nodal value `v 0`. -/
theorem polygonalInterp_of_le_first {N : ℕ} {s : Fin (N + 2) → ℝ} (v : Fin (N + 2) → F)
    {t : ℝ} (ht : t ≤ s 0) :
    polygonalInterp s v t = v 0 := by
  classical
  rw [polygonalInterp_def, ite_eq_left ht]

/-- For `s (Fin.last (N + 1)) ≤ t` under `StrictMono s`, `polygonalInterp s v t` takes the final
nodal value `v (Fin.last (N + 1))`. -/
theorem polygonalInterp_of_last_le {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) {t : ℝ} (ht : s (Fin.last (N + 1)) ≤ t) :
    polygonalInterp s v t = v (Fin.last (N + 1)) := by
  classical
  have hsub : Order.IsStrictIntervalSubdivision s (s 0) (s (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs, rfl, rfl⟩
  have h0last : s 0 < s (Fin.last (N + 1)) := hsub.lt_of_pos (Nat.succ_pos N)
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have hlt_last : s (Fin.last N).castSucc < s (Fin.last N).succ :=
      hsub.apply_castSucc_lt_succ (Fin.last N)
    have hmem : s (Fin.last N).succ ∈ Set.Ioc (s (Fin.last N).castSucc) (s (Fin.last N).succ) :=
      ⟨hlt_last, le_rfl⟩
    rw [← Fin.succ_last N, polygonalInterp_of_mem_Ioc hs v (Fin.last N) hmem,
      secantAffineMap_apply_succ v hlt_last]
  · have hnot_le : ¬ t ≤ s 0 := not_le.mpr (h0last.trans hgt)
    have hno : ¬ ∃ k : Fin (N + 1), t ∈ Set.Ioc (s k.castSucc) (s k.succ) := by
      rintro ⟨k, hk⟩
      have hk_le : s k.succ ≤ s (Fin.last (N + 1)) :=
        (hsub.isIntervalSubdivision.mem_Icc k.succ).2
      exact lt_irrefl t ((hk.2.trans hk_le).trans_lt hgt)
    rw [polygonalInterp_def, ite_eq_right hnot_le, dite_eq_right hno]

/-- On every closed cell `[s k.castSucc, s k.succ]` of a strictly monotone node sequence `s`,
`polygonalInterp s v` agrees with `secantAffineMap s v k`. -/
theorem polygonalInterp_eq_secantAffineMap {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (s k.castSucc) (s k.succ)) :
    polygonalInterp s v t = secantAffineMap s v k t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [secantAffineMap_apply_castSucc]
    cases k using Fin.cases with
    | zero =>
      simpa using polygonalInterp_of_le_first v le_rfl
    | succ j =>
      rw [Fin.castSucc_succ]
      have hlt_j : s j.castSucc.castSucc < s j.castSucc.succ :=
        hs j.castSucc.castSucc_lt_succ
      have hj_mem : s j.castSucc.succ ∈ Set.Ioc (s j.castSucc.castSucc) (s j.castSucc.succ) :=
        ⟨hlt_j, le_rfl⟩
      have h_eq : s j.succ.castSucc = s j.castSucc.succ := by rw [Fin.succ_castSucc]
      rw [← Fin.castSucc_succ, h_eq, polygonalInterp_of_mem_Ioc hs v j.castSucc hj_mem,
        secantAffineMap_apply_succ v hlt_j, Fin.succ_castSucc]
  · exact polygonalInterp_of_mem_Ioc hs v k ⟨hgt, ht.2⟩

/-- For a strictly monotone node sequence `s`, `polygonalInterp s v` interpolates every prescribed
nodal value `polygonalInterp s v (s j) = v j`. -/
theorem polygonalInterp_node {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) (j : Fin (N + 2)) :
    polygonalInterp s v (s j) = v j := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · exact polygonalInterp_of_last_le hs v le_rfl
  · have hmem : s k.castSucc ∈ Set.Icc (s k.castSucc) (s k.succ) :=
      ⟨le_rfl, (hs k.castSucc_lt_succ).le⟩
    rw [polygonalInterp_eq_secantAffineMap hs v k hmem, secantAffineMap_apply_castSucc]

/-- Along `AffineMap.lineMap (s k.castSucc) (s k.succ) u` for `u ∈ [0, 1]`, `polygonalInterp s v`
evaluates to `AffineMap.lineMap (v k.castSucc) (v k.succ) u` when `s` is strictly monotone. -/
theorem polygonalInterp_lineMap {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) (k : Fin (N + 1)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    polygonalInterp s v (AffineMap.lineMap (s k.castSucc) (s k.succ) u) =
      AffineMap.lineMap (v k.castSucc) (v k.succ) u := by
  have hlt : s k.castSucc < s k.succ := hs k.castSucc_lt_succ
  have hmem : AffineMap.lineMap (s k.castSucc) (s k.succ) u ∈
      Set.Icc (s k.castSucc) (s k.succ) := by
    rw [← segment_eq_Icc hlt.le, ← affineSegment_eq_segment]
    exact ⟨u, hu, rfl⟩
  rw [polygonalInterp_eq_secantAffineMap hs v k hmem, secantAffineMap_apply_lineMap v hlt]

/-- Under `StrictMono s`, the image of `[s k.castSucc, s k.succ]` under `polygonalInterp s v` is
the closed affine segment `affineSegment ℝ (v k.castSucc) (v k.succ)`. -/
theorem image_polygonalInterp_Icc {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) (k : Fin (N + 1)) :
    polygonalInterp s v '' Set.Icc (s k.castSucc) (s k.succ) =
      affineSegment ℝ (v k.castSucc) (v k.succ) := by
  have hlt : s k.castSucc < s k.succ := hs k.castSucc_lt_succ
  have heq : Set.EqOn (polygonalInterp s v) (secantAffineMap s v k).toAffineMap
      (Set.Icc (s k.castSucc) (s k.succ)) :=
    fun t ht ↦ polygonalInterp_eq_secantAffineMap hs v k ht
  rw [heq.image_Icc_eq_segment hlt.le, polygonalInterp_node hs v k.castSucc,
    polygonalInterp_node hs v k.succ, affineSegment_eq_segment]

/-- Under `StrictMono s`, `polygonalInterp s v` is globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_polygonalInterp {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) :
    IsPiecewiseAffineOn (polygonalInterp s v) Set.univ := by
  let ι := Bool ⊕ Fin (N + 1)
  let C : ι → Set ℝ := Sum.elim
    (fun b ↦ cond b (Set.Iic (s 0)) (Set.Ici (s (Fin.last (N + 1)))))
    (fun k ↦ Set.Icc (s k.castSucc) (s k.succ))
  let A : ι → (ℝ →ᴬ[ℝ] F) := Sum.elim
    (fun b ↦ cond b (ContinuousAffineMap.const ℝ ℝ (v 0))
      (ContinuousAffineMap.const ℝ ℝ (v (Fin.last (N + 1)))))
    (fun k ↦ secantAffineMap s v k)
  have hsub : Order.IsStrictIntervalSubdivision s (s 0) (s (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs, rfl, rfl⟩
  refine isPiecewiseAffineOn_of_finite (C := C) (A := A) ?_ ?_ ?_
  · rintro ((_ | _) | k)
    · exact isConvexPolyhedron_Ici _
    · exact isConvexPolyhedron_Iic _
    · exact isConvexPolyhedron_Icc _ _
  · intro t _
    rcases le_or_gt t (s 0) with ht0 | ht0
    · exact Set.mem_iUnion.mpr ⟨Sum.inl true, ht0⟩
    · rcases le_or_gt t (s (Fin.last (N + 1))) with htl | htl
      · have htIcc : t ∈ Set.Icc (s 0) (s (Fin.last (N + 1))) := ⟨ht0.le, htl⟩
        rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)] at htIcc
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp htIcc
        exact Set.mem_iUnion.mpr ⟨Sum.inr k, hk⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inl false, htl.le⟩
  · rintro ((_ | _) | k) t ⟨-, ht⟩
    · exact polygonalInterp_of_last_le hs v ht
    · exact polygonalInterp_of_le_first v ht
    · exact polygonalInterp_eq_secantAffineMap hs v k ht

/-- Under `StrictMono s`, `polygonalInterp s v` is piecewise linear on every subset `u` of `ℝ`. -/
theorem isPLOn_polygonalInterp {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) (u : Set ℝ) :
    IsPLOn (polygonalInterp s v) u :=
  (isPiecewiseAffineOn_polygonalInterp hs v).isPLOn.mono (Set.subset_univ u)

/-- Under `StrictMono s`, `polygonalInterp s v` is continuous on `ℝ`. -/
theorem continuous_polygonalInterp {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → F) :
    Continuous (polygonalInterp s v) :=
  continuousOn_univ.mp (isPiecewiseAffineOn_polygonalInterp hs v).continuousOn

end PolygonalInterpolation

section Witnesses

/-- Non-vacuity and non-tautology witness on `ℝ`: the 2-cell polygonal tent map with nodes
`![0, 1, 2]` and values `![0, 1, 0]` hits `0, 1, 0` at `0, 1, 2`, is globally piecewise affine on
`ℝ`, and agrees with no single continuous affine map on `ℝ`. -/
theorem exists_polygonalInterp_tent_not_affine :
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let v : Fin 3 → ℝ := ![0, 1, 0]
    StrictMono s ∧
      polygonalInterp s v 0 = 0 ∧
      polygonalInterp s v 1 = 1 ∧
      polygonalInterp s v 2 = 0 ∧
      IsPiecewiseAffineOn (polygonalInterp s v) Set.univ ∧
      ¬ ∃ A : ℝ →ᴬ[ℝ] ℝ, ∀ t : ℝ, polygonalInterp s v t = A t := by
  let s : Fin 3 → ℝ := ![0, 1, 2]
  let v : Fin 3 → ℝ := ![0, 1, 0]
  have hs : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have h0 : polygonalInterp s v 0 = 0 := by
    simpa [s, v] using polygonalInterp_node hs v 0
  have h1 : polygonalInterp s v 1 = 1 := by
    simpa [s, v] using polygonalInterp_node hs v 1
  have h2 : polygonalInterp s v 2 = 0 := by
    simpa [s, v] using polygonalInterp_node hs v 2
  refine ⟨hs, h0, h1, h2, isPiecewiseAffineOn_polygonalInterp hs v, ?_⟩
  refine not_exists_continuousAffineMap_eq (x := 0) (y := 2) ?_
  have hmid : (2⁻¹ : ℝ) • (0 : ℝ) + (2⁻¹ : ℝ) • (2 : ℝ) = 1 := by norm_num
  rw [hmid, h1, h0, h2]
  norm_num

end Witnesses

end TauCeti
