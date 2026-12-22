module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.MultilinearKakeya
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.BallFunctional
public import PaperLib.Analysis.HarmonicAnalysis.PolynomialWeight
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzSlicing

import TauCeti.Analysis.MeanInequalities

/-!
# Anisotropic Tube Discretization and Dyadic Scale Hierarchy

This module establishes the tube-discretization and dyadic-scale infrastructure used by the
Bourgain–Demeter ball-inflation engine for `modelQuadPhase m s`:

1. **Orthonormal tube frames and discretization**: orthonormal tube frames `tubeFrame` aligned
   with unit normals `n`, measurable tube partitions `tubeCell`, weight splitting
   `tubeWeight_le_intVec_mul_polyWeight`, and lattice incidence `hitsUnitCube_of_floor`.
2. **Dyadic scale hierarchy**: recursive scales `levelScale K k = K^(2^(k + 1))` and disjoint child
   partitions `levelChildren m K k a` with exact cardinality, bucket summation, and sharp center
   distance bounds.
3. **Tube $L^2$ discretization**: `tubeL2` cell averages, anisotropic constancy discretization
   `ballL2Avg_le_tube_sum`, and lattice summation `tsum_tubeL2_rpow_le`.

## Main declarations

* `MeasureTheory.tubeFrameVec`, `MeasureTheory.tubeFrame`: orthonormal frame vectors and linear
  isometry equivalence in `ℝ^(m + 1)` aligning the last basis vector with a unit normal `n`,
  together with `MeasureTheory.tubeFrameVec_orthonormal`, `MeasureTheory.tubeFrameVec_span_orth`,
  `MeasureTheory.tubeFrame_single_last`, `MeasureTheory.tubeFrame_symm_last`,
  `MeasureTheory.tubeFrame_liftHoriz_eq_add`, and `MeasureTheory.norm_horiz_tubeFrame_symm`.
* `MeasureTheory.tubeCell`, `MeasureTheory.measurableSet_tubeCell`,
  `MeasureTheory.lintegral_eq_tsum_tubeCell`, `MeasureTheory.lintegral_polyWeight_tubeCell_le`:
  measurable lattice partition of `ℝ^(m + 1)` into tubes oriented along `n` and uniform tube-cell
  polynomial-weight mass bound.
* `MeasureTheory.tubeWeight_le_intVec_mul_polyWeight`, `MeasureTheory.hitsUnitCube_of_floor`:
  pointwise factorization of `tubeWeight` on tube cells and tube-cube incidence for lattice shifts.
* `MeasureTheory.levelScale`, `MeasureTheory.levelRatio`, `MeasureTheory.levelChildren`: dyadic
  squared-scale hierarchy and disjoint child-cap partitions, with closed-form, positivity,
  monotonicity, cardinality, bucket-sum, and telescoping center-distance lemmas
  (`MeasureTheory.levelScale_eq_pow`, `MeasureTheory.levelScale_pos`,
  `MeasureTheory.levelRatio_pos`, `MeasureTheory.levelScale_eq_ratio_mul`,
  `MeasureTheory.levelScale_mono`, `MeasureTheory.card_levelChildren`,
  `MeasureTheory.sum_levelChildren_bucket`, `MeasureTheory.gridCenter_child_dist_sharp`,
  `MeasureTheory.levelChildren_center_mem_cube`).
* `MeasureTheory.tubeL2`, `MeasureTheory.tubeL2_ne_top`, `MeasureTheory.ballL2Avg_le_tube_sum`,
  `MeasureTheory.tsum_tubeL2_rpow_le`: weighted tube $L^2$ cell averages, ball-to-tube
  discretization via anisotropic constancy, and critical $(2, p)$ Hölder splitting over the
  transverse lattice.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Section 1: Orthonormal Tube Frames and Discretization -/

section TubeDiscretization

/-- Orthonormal frame in `ℝ^(m + 1)` whose last vector is the unit vector `n` and whose first `m`
vectors span the orthogonal complement `(ℝ ∙ n)ᗮ`. -/
noncomputable def tubeFrameVec {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  Fin.snoc (fun i : Fin m ↦ ((OrthonormalBasis.fromOrthogonalSpanSingleton m
    (by intro h0; simp [h0] at hn) i : (ℝ ∙ n)ᗮ) : EuclideanSpace ℝ (Fin (m + 1)))) n

/-- The vectors `tubeFrameVec n hn` form an orthonormal family in `ℝ^(m + 1)`. -/
lemma tubeFrameVec_orthonormal {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1)))
    (hn : ‖n‖ = 1) : Orthonormal ℝ (tubeFrameVec n hn) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let bOrth : OrthonormalBasis (Fin m) ℝ (ℝ ∙ n)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton m (by intro h0; simp [h0] at hn)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [tubeFrameVec] using hn
    · simp only [tubeFrameVec, Fin.snoc_castSucc]
      exact bOrth.orthonormal.1 k
  · revert hij
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun l _ ↦ ?_) j
      simp only [tubeFrameVec, Fin.snoc_last, Fin.snoc_castSucc]
      exact (Submodule.mem_orthogonal _ _).mp (bOrth l).property n
          (Submodule.mem_span_singleton_self n)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun l hkl ↦ ?_) j
      · simp only [tubeFrameVec, Fin.snoc_last, Fin.snoc_castSucc]
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (bOrth k).property n
            (Submodule.mem_span_singleton_self n)
      · have hne : k ≠ l := fun h ↦ hkl (congrArg Fin.castSucc h)
        simp only [tubeFrameVec, Fin.snoc_castSucc]
        exact bOrth.orthonormal.2 hne

/-- The span of `tubeFrameVec n hn` has trivial orthogonal complement in `ℝ^(m + 1)`. -/
lemma tubeFrameVec_span_orth {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1)))
    (hn : ‖n‖ = 1) : (Submodule.span ℝ (Set.range (tubeFrameVec n hn)))ᗮ = ⊥ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let bOrth : OrthonormalBasis (Fin m) ℝ (ℝ ∙ n)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton m (by intro h0; simp [h0] at hn)
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxn : ⟪n, x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx n
      (Submodule.subset_span ⟨Fin.last m, by simp [tubeFrameVec]⟩)
  have hx_mem : x ∈ (ℝ ∙ n)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, hxn, mul_zero]
  have hrepr : bOrth.repr ⟨x, hx_mem⟩ = 0 := by
    ext i
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪(bOrth i : EuclideanSpace ℝ (Fin (m + 1))), x⟫ = 0
    exact (Submodule.mem_orthogonal _ _).mp hx _
      (Submodule.subset_span ⟨i.castSucc, by simp [tubeFrameVec, bOrth]⟩)
  have hzero : (⟨x, hx_mem⟩ : (ℝ ∙ n)ᗮ) = 0 := bOrth.repr.injective (by simpa using hrepr)
  exact congrArg Subtype.val hzero

/-- Linear isometry equivalence on `ℝ^(m + 1)` sending the last standard basis vector
`EuclideanSpace.single (Fin.last m) 1` to the unit normal `n` and the first `m` basis vectors to
an orthonormal basis of `(ℝ ∙ n)ᗮ`. -/
noncomputable def tubeFrame {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (OrthonormalBasis.mkOfOrthogonalEqBot (tubeFrameVec_orthonormal n hn)
    (tubeFrameVec_span_orth n hn)).repr.symm

/-- `tubeFrame n hn` maps the last standard basis vector `EuclideanSpace.single (Fin.last m) 1` to
the unit normal `n`. -/
@[simp]
lemma tubeFrame_single_last {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1) :
    tubeFrame n hn (EuclideanSpace.single (Fin.last m) 1) = n := by
  rw [tubeFrame, OrthonormalBasis.repr_symm_single,
    OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  simp [tubeFrameVec]

/-- The last coordinate of `(tubeFrame n hn).symm x` is the inner product `⟪x, n⟫`. -/
@[simp]
lemma tubeFrame_symm_last {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ((tubeFrame n hn).symm x) (Fin.last m) = ⟪x, n⟫ := by
  have hinner := (tubeFrame n hn).inner_map_map ((tubeFrame n hn).symm x)
    (EuclideanSpace.single (Fin.last m) 1)
  rw [LinearIsometryEquiv.apply_symm_apply, tubeFrame_single_last,
    EuclideanSpace.inner_single_right] at hinner
  simpa using hinner.symm

/-- Evaluating `tubeFrame n hn` on `liftHoriz u t` splits into the horizontal part
`tubeFrame n hn (liftHoriz u 0)` plus `t • n`. -/
lemma tubeFrame_liftHoriz_eq_add {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    tubeFrame n hn (liftHoriz u t) = tubeFrame n hn (liftHoriz u 0) + t • n := by
  have hdecomp : liftHoriz u t =
      liftHoriz u 0 + t • EuclideanSpace.single (Fin.last m) 1 := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, Fin.castSucc_ne_last]
  rw [hdecomp, map_add, map_smul, tubeFrame_single_last]

/-- The horizontal projection norm of `(tubeFrame n hn).symm x` equals the norm of the orthogonal
component `x - ⟪x, n⟫ • n`. -/
lemma norm_horiz_tubeFrame_symm {m : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖hypersurfaceHorizProj ((tubeFrame n hn).symm x)‖ = ‖x - ⟪x, n⟫ • n‖ := by
  have hmap : (tubeFrame n hn).symm (x - ⟪x, n⟫ • n) =
      liftHoriz (hypersurfaceHorizProj ((tubeFrame n hn).symm x)) 0 := by
    rw [map_sub, map_smul]
    have hlast : (tubeFrame n hn).symm n = EuclideanSpace.single (Fin.last m) 1 :=
      (tubeFrame n hn).injective (by rw [LinearIsometryEquiv.apply_symm_apply,
        tubeFrame_single_last])
    rw [hlast]
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, Fin.castSucc_ne_last]
  calc ‖hypersurfaceHorizProj ((tubeFrame n hn).symm x)‖
      = ‖liftHoriz (hypersurfaceHorizProj ((tubeFrame n hn).symm x)) 0‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
        simp
    _ = ‖(tubeFrame n hn).symm (x - ⟪x, n⟫ • n)‖ := by rw [hmap]
    _ = ‖x - ⟪x, n⟫ • n‖ := (tubeFrame n hn).symm.norm_map _

/-- Infinite tube cell oriented along the unit normal `n`, anchored at `w`, whose transverse
`tubeFrame` coordinates lie in `[q i * ρ⁻¹, (q i + 1) * ρ⁻¹)` (side length `ρ⁻¹` when `0 < ρ`). -/
def tubeCell {m : ℕ} (ρ : ℝ) (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (q : Fin m → ℤ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z | ∀ i : Fin m, (q i : ℝ) * ρ⁻¹ ≤ ((tubeFrame n hn).symm (z - w)) i.castSucc ∧
    ((tubeFrame n hn).symm (z - w)) i.castSucc < ((q i : ℝ) + 1) * ρ⁻¹}

/-- Every tube cell `tubeCell ρ n hn w q` is measurable. -/
lemma measurableSet_tubeCell {m : ℕ} (ρ : ℝ) (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (q : Fin m → ℤ) :
    MeasurableSet (tubeCell ρ n hn w q) := by
  have heq : tubeCell ρ n hn w q =
      ⋂ i : Fin m,
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ((tubeFrame n hn).symm (z - w)) i.castSucc) ⁻¹'
          Set.Ico ((q i : ℝ) * ρ⁻¹) (((q i : ℝ) + 1) * ρ⁻¹) := by
    ext z; simp [tubeCell]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage ?_
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ((tubeFrame n hn).symm (z - w)) i.castSucc) :=
    (PiLp.continuous_apply 2 _ i.castSucc).comp
      ((tubeFrame n hn).symm.continuous.comp (continuous_id.sub continuous_const))
  exact hcont.measurable

/-- For `0 < ρ`, the tube cells `tubeCell ρ n hn w q` (`q : Fin m → ℤ`) partition `ℝ^(m + 1)` into
measurable sets, decomposing any Lebesgue integral as a `tsum` over `q`. -/
lemma lintegral_eq_tsum_tubeCell {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞) :
    ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)), F z =
      ∑' q : Fin m → ℤ, ∫⁻ z in tubeCell ρ n hn w q, F z := by
  have hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (tubeCell ρ n hn w q₁) (tubeCell ρ n hn w q₂) := by
    intro q₁ q₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 := hz₁ i
    have h2 := hz₂ i
    have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ
    rcases hi.lt_or_gt with hlt | hgt
    · have hle : (q₁ i : ℝ) + 1 ≤ (q₂ i : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : (q₂ i : ℝ) + 1 ≤ (q₁ i : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hunion : (⋃ q : Fin m → ℤ, tubeCell ρ n hn w q) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊ρ * ((tubeFrame n hn).symm (z - w)) i.castSucc⌋, fun i ↦ ?_⟩
    set t : ℝ := ((tubeFrame n hn).symm (z - w)) i.castSucc
    have hlo : (⌊ρ * t⌋ : ℝ) ≤ ρ * t := Int.floor_le _
    have hhi : ρ * t < (⌊ρ * t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo' := mul_le_mul_of_nonneg_right hlo (inv_pos.mpr hρ).le
    have hhi' := mul_lt_mul_of_pos_right hhi (inv_pos.mpr hρ)
    rw [mul_assoc, mul_comm t ρ⁻¹, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at hlo' hhi'
    exact ⟨hlo', hhi'⟩
  rw [← setLIntegral_univ, ← hunion,
    lintegral_iUnion (measurableSet_tubeCell ρ n hn w) hdisj]

/-- Uniform mass bound for `hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w` integrated over a single `tubeCell` when
`0 < ρ` and `1 < N₃`:
`ρ^(m + 2) * ∫_{tubeCell ρ n hn w q} hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z dz ≤ hpPolyWtMass14 1 N₃`. -/
lemma lintegral_polyWeight_tubeCell_le {m : ℕ} {ρ N₃ : ℝ} (hρ : 0 < ρ) (hN₃ : 1 < N₃)
    (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (q : Fin m → ℤ) :
    ENNReal.ofReal (ρ ^ (m + 2)) *
        ∫⁻ z in tubeCell ρ n hn w q, ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) ≤
      ENNReal.ofReal (hpPolyWtMass14 1 N₃) := by
  have hR : 0 < ρ⁻¹ ^ 2 := by positivity
  let φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun u ↦ w + tubeFrame n hn u
  have hmp_φ : MeasurePreserving φ volume volume :=
    (measurePreserving_add_left volume w).comp (tubeFrame n hn).measurePreserving
  have hemb_φ : MeasurableEmbedding φ :=
    (measurableEmbedding_addLeft w).comp (tubeFrame n hn).toHomeomorph.measurableEmbedding
  let Cq : Set (EuclideanSpace ℝ (Fin m)) :=
    {x | ∀ i : Fin m, (q i : ℝ) * ρ⁻¹ ≤ x i ∧ x i < ((q i : ℝ) + 1) * ρ⁻¹}
  have hpre : φ ⁻¹' tubeCell ρ n hn w q =
      (euclidSplitCLE m 1) ⁻¹' (Cq ×ˢ Set.univ) := by
    ext u
    simp only [Set.mem_preimage, tubeCell, φ, add_sub_cancel_left,
      LinearIsometryEquiv.symm_apply_apply, Set.mem_prod, Set.mem_univ, and_true, Cq,
      Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hcast : (euclidSplitCLE m 1 u).1 i = u i.castSucc := by
      rw [euclidSplitCLE_fst]; rfl
    rw [hcast]
  have hCq_vol : volume Cq = ENNReal.ofReal ((ρ⁻¹) ^ m) := by
    let eLp := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
    have hmp : MeasurePreserving eLp volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
    let boxPi : Set (Fin m → ℝ) :=
      Set.univ.pi fun i : Fin m ↦ Set.Ico ((q i : ℝ) * ρ⁻¹) (((q i : ℝ) + 1) * ρ⁻¹)
    have hboxPi_meas : MeasurableSet boxPi :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hpre_box : eLp ⁻¹' boxPi = Cq := by
      ext x; simp [Cq, boxPi, eLp]
    rw [← hpre_box, hmp.measure_preimage hboxPi_meas.nullMeasurableSet, volume_pi_pi]
    simp_rw [Real.volume_Ico]
    have hdiff : ∀ i : Fin m, ((q i : ℝ) + 1) * ρ⁻¹ - (q i : ℝ) * ρ⁻¹ = ρ⁻¹ := fun i ↦ by ring
    simp_rw [hdiff]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (inv_pos.mpr hρ).le]
  have hsplit_pw : ∀ u : EuclideanSpace ℝ (Fin (m + 1)),
      hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w (φ u) ≤
        hpPolyWt10 N₃ (ρ⁻¹ ^ 2) 0 (euclidSplitCLE m 1 u).2 := fun u ↦ by
    have hN₃_nn : 0 ≤ N₃ := by linarith
    have hnorm : ‖(euclidSplitCLE m 1 u).2‖ ≤ ‖φ u - w‖ := by
      have hφ : ‖φ u - w‖ = ‖u‖ := by
        simp [φ]
      rw [hφ, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_one]
      have hlast : (euclidSplitCLE m 1 u).2 0 = u (Fin.last m) := by
        rw [euclidSplitCLE_snd]; rfl
      rw [hlast]
      exact Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ ‖u i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last m))
    rw [hpPolyWt10_def, hpPolyWt10_def, sub_zero, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) N₃)
      (Real.rpow_le_rpow (by positivity)
        (add_le_add_right (div_le_div_of_nonneg_right hnorm hR.le) 1) hN₃_nn)
  have hint_le : ∫⁻ z in tubeCell ρ n hn w q, ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) ≤
      ENNReal.ofReal ((ρ⁻¹) ^ m * (ρ⁻¹ ^ 2 * hpPolyWtMass14 1 N₃)) := by
    rw [← hmp_φ.setLIntegral_comp_preimage_emb hemb_φ _ (tubeCell ρ n hn w q), hpre]
    calc ∫⁻ u in (euclidSplitCLE m 1) ⁻¹' (Cq ×ˢ Set.univ),
            ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w (φ u))
        ≤ ∫⁻ u in (euclidSplitCLE m 1) ⁻¹' (Cq ×ˢ Set.univ),
            ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) 0 (euclidSplitCLE m 1 u).2) :=
          lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (hsplit_pw u)
      _ = ∫⁻ p in Cq ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
            ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) 0 p.2) ∂(volume.prod volume) :=
          (measurePreserving_euclidSplitCLE m 1).setLIntegral_comp_preimage_emb
            (euclidSplitCLE m 1).toHomeomorph.measurableEmbedding
            (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) ↦
              ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) 0 p.2)) (Cq ×ˢ Set.univ)
      _ = volume Cq *
            ∫⁻ t : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) 0 t) := by
          rw [← Measure.restrict_prod_eq_prod_univ, lintegral_prod_symm]
          · simp_rw [lintegral_const, Measure.restrict_apply_univ]
            rw [lintegral_mul_const' _ _ (hCq_vol.trans_lt ENNReal.ofReal_lt_top).ne, mul_comm]
          · exact (((continuous_hpPolyWt21 hR).comp
              (continuous_const.prodMk continuous_snd)).measurable.ennreal_ofReal).aemeasurable
      _ = ENNReal.ofReal ((ρ⁻¹) ^ m) * ENNReal.ofReal ((ρ⁻¹ ^ 2) ^ 1 * hpPolyWtMass14 1 N₃) := by
          rw [hCq_vol, lintegral_hpPolyWt20 (d := 1) (by exact_mod_cast hN₃) hR 0]
      _ = ENNReal.ofReal ((ρ⁻¹) ^ m * (ρ⁻¹ ^ 2 * hpPolyWtMass14 1 N₃)) := by
          rw [pow_one, ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (ρ ^ (m + 2)) *
        ∫⁻ z in tubeCell ρ n hn w q, ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)
      ≤ ENNReal.ofReal (ρ ^ (m + 2)) *
          ENNReal.ofReal ((ρ⁻¹) ^ m * (ρ⁻¹ ^ 2 * hpPolyWtMass14 1 N₃)) :=
        mul_le_mul_right hint_le _
    _ = ENNReal.ofReal (hpPolyWtMass14 1 N₃) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : ρ ^ (m + 2) = ρ ^ m * ρ ^ 2 := by ring
        rw [hpow, inv_pow, inv_pow]
        field_simp [hρ.ne']

/-- Pointwise tube-weight factorization on `tubeCell ρ n hn w q`: for `0 < ρ ≤ 1`, `0 ≤ N₁`,
`0 ≤ N₃`, and `x₀ = w + ρ⁻¹ • kVec` with `‖kVec‖ ≤ √(m + 1) * ρ⁻¹`, `tubeWeight (N₁ + N₃) ρ n x₀ z`
is bounded by a constant times the transverse lattice decay weight `(1 + ‖intVec (q - q₀)‖)^(-N₁)`
times the shifted `ρ⁻²`-scale weight `hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z`. -/
lemma tubeWeight_le_intVec_mul_polyWeight {m : ℕ} {ρ N₁ N₃ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN₁ : 0 ≤ N₁) (hN₃ : 0 ≤ N₃)
    (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w kVec : EuclideanSpace ℝ (Fin (m + 1)))
    (hk : ‖kVec‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ⁻¹)
    (q : Fin m → ℤ) {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ tubeCell ρ n hn w q) :
    let q₀ : Fin m → ℤ := fun i ↦ ⌊((tubeFrame n hn).symm kVec) i.castSucc⌋
    tubeWeight (N₁ + N₃) ρ n (w + ρ⁻¹ • kVec) z ≤
      ((1 + Real.sqrt (m : ℝ)) ^ N₁ * (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ N₃) *
        (1 + ‖intVec (q - q₀)‖) ^ (-N₁) * hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z := by
  intro q₀
  set x₀ : EuclideanSpace ℝ (Fin (m + 1)) := w + ρ⁻¹ • kVec
  -- Step 1: `tubeWeight (N₁ + N₃) = tubeWeight N₁ * tubeWeight N₃`.
  have hsplit : tubeWeight (N₁ + N₃) ρ n x₀ z =
      tubeWeight N₁ ρ n x₀ z * tubeWeight N₃ ρ n x₀ z := by
    have hbase : 0 < 1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫| := by
      positivity
    rw [tubeWeight_def, tubeWeight_def, tubeWeight_def, neg_add, Real.rpow_add hbase]
  -- Step 2: transverse decay `tubeWeight N₁ ρ n x₀ z ≤ (1 + √m)^N₁ * (1 + ‖q - q₀‖)^(-N₁)`.
  have hpart1 : tubeWeight N₁ ρ n x₀ z ≤
      (1 + Real.sqrt (m : ℝ)) ^ N₁ * (1 + ‖intVec (q - q₀)‖) ^ (-N₁) := by
    set u : EuclideanSpace ℝ (Fin (m + 1)) := (tubeFrame n hn).symm (z - w)
    set y : EuclideanSpace ℝ (Fin (m + 1)) := (tubeFrame n hn).symm kVec
    have hdiff_symm : (tubeFrame n hn).symm (z - x₀) = u - ρ⁻¹ • y := by
      have hzx : z - x₀ = (z - w) - ρ⁻¹ • kVec := by dsimp [x₀]; abel
      rw [hzx, map_sub, map_smul]
    have hhoriz_norm : ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ =
        ‖hypersurfaceHorizProj (ρ • u - y)‖ := by
      rw [← norm_horiz_tubeFrame_symm n hn (z - x₀), hdiff_symm]
      have hscale : ρ • (u - ρ⁻¹ • y) = ρ • u - y := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      rw [← hscale, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have hcoord_diff : ‖intVec (q - q₀) - hypersurfaceHorizProj (ρ • u - y)‖ ≤
        Real.sqrt (m : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin m, ‖(intVec (q - q₀) - hypersurfaceHorizProj (ρ • u - y)) i‖ ^ 2
          ≤ ∑ _i : Fin m, (1 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hzi := hz i
            have hlo_u : (q i : ℝ) ≤ ρ * u i.castSucc := by
              have h1 := mul_le_mul_of_nonneg_left hzi.1 hρ.le
              have h2 : ρ * ((q i : ℝ) * ρ⁻¹) = (q i : ℝ) := by field_simp [hρ.ne']
              linarith
            have hhi_u : ρ * u i.castSucc < (q i : ℝ) + 1 := by
              have h1 := mul_lt_mul_of_pos_left hzi.2 hρ
              have h2 : ρ * (((q i : ℝ) + 1) * ρ⁻¹) = (q i : ℝ) + 1 := by field_simp [hρ.ne']
              linarith
            have hlo_y : (q₀ i : ℝ) ≤ y i.castSucc := Int.floor_le _
            have hhi_y : y i.castSucc < (q₀ i : ℝ) + 1 := Int.lt_floor_add_one _
            have hc : (intVec (q - q₀) - hypersurfaceHorizProj (ρ • u - y)) i =
                ((q i : ℝ) - ρ * u i.castSucc) - ((q₀ i : ℝ) - y i.castSucc) := by
              simp [intVec_apply]
              ring
            rw [hc, Real.norm_eq_abs]
            have habs : |((q i : ℝ) - ρ * u i.castSucc) - ((q₀ i : ℝ) - y i.castSucc)| ≤ 1 := by
              rw [abs_le]; exact ⟨by linarith, by linarith⟩
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (m : ℝ) := by simp
    have hq_le : ‖intVec (q - q₀)‖ ≤ ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + Real.sqrt (m : ℝ) := by
      rw [hhoriz_norm]
      have h1 : intVec (q - q₀) =
          hypersurfaceHorizProj (ρ • u - y) +
            (intVec (q - q₀) - hypersurfaceHorizProj (ρ • u - y)) := by abel
      calc ‖intVec (q - q₀)‖
          = ‖hypersurfaceHorizProj (ρ • u - y) +
              (intVec (q - q₀) - hypersurfaceHorizProj (ρ • u - y))‖ := by congr 1
        _ ≤ ‖hypersurfaceHorizProj (ρ • u - y)‖ +
              ‖intVec (q - q₀) - hypersurfaceHorizProj (ρ • u - y)‖ := norm_add_le _ _
        _ ≤ ‖hypersurfaceHorizProj (ρ • u - y)‖ + Real.sqrt (m : ℝ) :=
            add_le_add_right hcoord_diff _
    have hbase : 1 + ‖intVec (q - q₀)‖ ≤
        (1 + Real.sqrt (m : ℝ)) *
          (1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|) := by
      have ha : 0 ≤ ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ :=
        mul_nonneg hρ.le (norm_nonneg _)
      have hb : 0 ≤ ρ ^ 2 * |⟪z - x₀, n⟫| := mul_nonneg (sq_nonneg ρ) (abs_nonneg _)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    rw [tubeWeight_def, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      le_mul_inv_iff₀ (by positivity)]
    calc ((1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|) ^ N₁)⁻¹ *
            (1 + ‖intVec (q - q₀)‖) ^ N₁
        ≤ ((1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|) ^ N₁)⁻¹ *
            ((1 + Real.sqrt (m : ℝ)) *
              (1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|)) ^ N₁ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hN₁) (by positivity)
      _ = (1 + Real.sqrt (m : ℝ)) ^ N₁ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          have hne : (1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|) ^ N₁ ≠ 0 :=
            (Real.rpow_pos_of_pos (by positivity) N₁).ne'
          field_simp [hne]
  -- Step 3: `tubeWeight N₃ ρ n x₀ z ≤ hpPolyWt10 N₃ (ρ⁻¹^2) x₀ z ≤ (1 + √(m+1))^N₃ * hpPolyWt10 w`.
  have hpart2 : tubeWeight N₃ ρ n x₀ z ≤
      (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ N₃ * hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z := by
    have htw_pw : tubeWeight N₃ ρ n x₀ z ≤ hpPolyWt10 N₃ (ρ⁻¹ ^ 2) x₀ z := by
      have htri : ‖z - x₀‖ ≤ ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + |⟪z - x₀, n⟫| := by
        have heq : z - x₀ = ((z - x₀) - ⟪z - x₀, n⟫ • n) + ⟪z - x₀, n⟫ • n := by abel
        calc ‖z - x₀‖ = ‖((z - x₀) - ⟪z - x₀, n⟫ • n) + ⟪z - x₀, n⟫ • n‖ := by congr 1
          _ ≤ ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ‖⟪z - x₀, n⟫ • n‖ := norm_add_le _ _
          _ = ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + |⟪z - x₀, n⟫| := by
              rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
      have hdiv_eq : ‖z - x₀‖ / ρ⁻¹ ^ 2 = ρ ^ 2 * ‖z - x₀‖ := by
        rw [inv_pow, div_inv_eq_mul, mul_comm]
      have hρ2_le : ρ ^ 2 ≤ ρ := by nlinarith
      have hbase : 1 + ‖z - x₀‖ / ρ⁻¹ ^ 2 ≤
          1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫| := by
        rw [hdiv_eq]
        nlinarith [norm_nonneg ((z - x₀) - ⟪z - x₀, n⟫ • n), abs_nonneg ⟪z - x₀, n⟫, sq_nonneg ρ]
      rw [tubeWeight_def, hpPolyWt10_def, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) N₃)
        (Real.rpow_le_rpow (by positivity) hbase hN₃)
    have hpeetre := polyWeight_peetre_le hN₃ (by positivity : 0 < ρ⁻¹ ^ 2) x₀ w z
    have hxw : ‖x₀ - w‖ / ρ⁻¹ ^ 2 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      have h1 : x₀ - w = ρ⁻¹ • kVec := by dsimp [x₀]; abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), sq,
        mul_div_mul_left _ _ (inv_pos.mpr hρ).ne', div_le_iff₀ (inv_pos.mpr hρ)]
      exact hk
    have hfac : (1 + ‖x₀ - w‖ / ρ⁻¹ ^ 2) ^ N₃ ≤ (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ N₃ :=
      Real.rpow_le_rpow (by positivity) (add_le_add_right hxw 1) hN₃
    calc tubeWeight N₃ ρ n x₀ z
        ≤ hpPolyWt10 N₃ (ρ⁻¹ ^ 2) x₀ z := htw_pw
      _ ≤ (1 + ‖x₀ - w‖ / ρ⁻¹ ^ 2) ^ N₃ * hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z := hpeetre
      _ ≤ (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ N₃ * hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z :=
          mul_le_mul_of_nonneg_right hfac (hpPolyWt10_nonneg (by positivity) w z)
  rw [hsplit]
  calc tubeWeight N₁ ρ n x₀ z * tubeWeight N₃ ρ n x₀ z
      ≤ ((1 + Real.sqrt (m : ℝ)) ^ N₁ * (1 + ‖intVec (q - q₀)‖) ^ (-N₁)) *
          ((1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ N₃ * hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) :=
        mul_le_mul hpart1 hpart2 (tubeWeight_nonneg hρ n x₀ z) (by positivity)
    _ = ((1 + Real.sqrt (m : ℝ)) ^ N₁ * (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ N₃) *
          (1 + ‖intVec (q - q₀)‖) ^ (-N₁) * hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z := by ring

/-- Every lattice shift `k : Fin (m + 1) → Fin M` is hit by the radius-`√m` tube through
`tubeFrame n hn (liftHoriz (intVec q₀) 0)` in direction `n`, where `q₀` is the floor of the
transverse coordinates of `k`. -/
lemma hitsUnitCube_of_floor {m M : ℕ} (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (k : Fin (m + 1) → Fin M) :
    let kVec : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ)
    let q₀ : Fin m → ℤ := fun i ↦ ⌊((tubeFrame n hn).symm kVec) i.castSucc⌋
    hitsUnitCube (Real.sqrt (m : ℝ)) (tubeFrame n hn (liftHoriz (intVec q₀) 0)) n
      (fun i ↦ (k i : ℤ)) := by
  intro kVec q₀
  set y : EuclideanSpace ℝ (Fin (m + 1)) := (tubeFrame n hn).symm kVec
  refine ⟨y (Fin.last m), fun i ↦ ?_⟩
  have hnorm_le : ‖kVec - (tubeFrame n hn (liftHoriz (intVec q₀) 0) + y (Fin.last m) • n)‖ ≤
      Real.sqrt (m : ℝ) := by
    rw [← tubeFrame_liftHoriz_eq_add n hn (intVec q₀) (y (Fin.last m))]
    have h1 : kVec = tubeFrame n hn y := ((tubeFrame n hn).apply_symm_apply kVec).symm
    conv_lhs => rw [h1]
    rw [← map_sub, (tubeFrame n hn).norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    refine Real.sqrt_le_sqrt ?_
    have hlast : ‖(y - liftHoriz (intVec q₀) (y (Fin.last m))) (Fin.last m)‖ ^ 2 = 0 := by
      simp
    rw [hlast, add_zero]
    calc ∑ j : Fin m, ‖(y - liftHoriz (intVec q₀) (y (Fin.last m))) j.castSucc‖ ^ 2
        ≤ ∑ _j : Fin m, (1 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hlo : (q₀ j : ℝ) ≤ y j.castSucc := Int.floor_le _
          have hhi : y j.castSucc < (q₀ j : ℝ) + 1 := Int.lt_floor_add_one _
          have hc : (y - liftHoriz (intVec q₀) (y (Fin.last m))) j.castSucc =
              y j.castSucc - (q₀ j : ℝ) := by
            simp [intVec_apply]
          rw [hc, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = (m : ℝ) := by simp
  have hcoord : |((k i : ℤ) : ℝ) -
      (tubeFrame n hn (liftHoriz (intVec q₀) 0) i + y (Fin.last m) * n i)| =
      ‖(kVec - (tubeFrame n hn (liftHoriz (intVec q₀) 0) + y (Fin.last m) • n)) i‖ := by
    simp [kVec, Real.norm_eq_abs]
  rw [hcoord]
  exact (PiLp.norm_apply_le _ i).trans hnorm_le

end TubeDiscretization

/-! ### Section 2: Dyadic Scale Hierarchy for Ball Inflation -/

section DyadicHierarchy

/-- Squared scale sequence `levelScale K k = K^(2^(k + 1))` satisfying
`levelScale K (k + 1) = levelScale K k * levelScale K k` definitionally. -/
def levelScale (K : ℕ) : ℕ → ℕ
  | 0 => K * K
  | k + 1 => levelScale K k * levelScale K k

/-- Companion ratio sequence `levelRatio K k = K^(2^(k + 1) - 1)` satisfying
`levelScale K k = levelRatio K k * K`. -/
def levelRatio (K : ℕ) : ℕ → ℕ
  | 0 => K
  | k + 1 => levelScale K k * levelRatio K k

/-- Closed-form power formula `levelScale K k = K ^ (2 ^ (k + 1))`. -/
lemma levelScale_eq_pow (K : ℕ) : ∀ k : ℕ, levelScale K k = K ^ (2 ^ (k + 1))
  | 0 => by simp [levelScale, sq]
  | k + 1 => by
      simp only [levelScale, levelScale_eq_pow K k, ← pow_add]
      congr 1; ring

/-- Positivity of `levelScale K k` whenever `0 < K`. -/
lemma levelScale_pos {K : ℕ} (hK : 0 < K) : ∀ k : ℕ, 0 < levelScale K k
  | 0 => mul_pos hK hK
  | k + 1 => mul_pos (levelScale_pos hK k) (levelScale_pos hK k)

/-- Positivity of `levelRatio K k` whenever `0 < K`. -/
lemma levelRatio_pos {K : ℕ} (hK : 0 < K) : ∀ k : ℕ, 0 < levelRatio K k
  | 0 => hK
  | k + 1 => mul_pos (levelScale_pos hK k) (levelRatio_pos hK k)

/-- Factorization `levelScale K k = levelRatio K k * K` relating the level scale and companion
ratio. -/
lemma levelScale_eq_ratio_mul (K : ℕ) : ∀ k : ℕ, levelScale K k = levelRatio K k * K
  | 0 => rfl
  | k + 1 => by
      simp only [levelScale, levelRatio, levelScale_eq_ratio_mul K k]
      ring

/-- Monotonicity of `levelScale K` in the level index when `1 ≤ K`. -/
lemma levelScale_mono {K : ℕ} (hK : 1 ≤ K) : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
    levelScale K k₁ ≤ levelScale K k₂ := by
  intro k₁ k₂ hle
  rw [levelScale_eq_pow, levelScale_eq_pow]
  exact Nat.pow_le_pow_right hK (Nat.pow_le_pow_right (by omega) (by omega))

/-- Disjoint level-`k` child caps at scale `levelScale K k` inside a level-`K` cap
`a : Fin m → Fin (2 * K)`. -/
def levelChildren (m K : ℕ) : (k : ℕ) → (Fin m → Fin (2 * K)) →
    Finset (Fin m → Fin (2 * levelScale K k))
  | 0, a => gridChildren m K K a
  | k + 1, a =>
      (levelChildren m K k a).biUnion fun θ ↦
        gridChildren m (levelScale K k) (levelScale K k) θ

/-- For `0 < K`, the number of level-`k` child caps in `levelChildren m K k a` equals
`(levelRatio K k) ^ m`. -/
lemma card_levelChildren {m K : ℕ} (hK : 0 < K) (a : Fin m → Fin (2 * K)) :
    ∀ k : ℕ, (levelChildren m K k a).card = (levelRatio K k) ^ m
  | 0 => by
      change (gridChildren m K K a).card = K ^ m
      exact card_gridChildren hK a
  | k + 1 => by
      change ((levelChildren m K k a).biUnion fun θ ↦
        gridChildren m (levelScale K k) (levelScale K k) θ).card =
        (levelScale K k * levelRatio K k) ^ m
      rw [Finset.card_biUnion]
      · simp_rw [card_gridChildren (levelScale_pos hK k)]
        rw [Finset.sum_const, smul_eq_mul, card_levelChildren hK a k, ← mul_pow, mul_comm]
      · intro θ₁ _ θ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro τ hτ₁ hτ₂
        exact hne ((mem_gridChildren_iff.mp hτ₁).symm.trans (mem_gridChildren_iff.mp hτ₂))

/-- Summing a function `F` over the `gridBucket`s of all level-`k` children in
`levelChildren m K k a` recovers the sum over `gridBucket m K hK r 𝓢 a` (for `0 < K`). -/
lemma sum_levelChildren_bucket {α : Type*} [AddCommMonoid α] {m K : ℕ} (hK : 0 < K) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m))) (a : Fin m → Fin (2 * K))
    (F : EuclideanSpace ℝ (Fin m) → α) :
    ∀ k : ℕ,
      ∑ θ ∈ levelChildren m K k a,
          ∑ c ∈ gridBucket m (levelScale K k) (levelScale_pos hK k) r 𝓢 θ, F c =
        ∑ c ∈ gridBucket m K hK r 𝓢 a, F c
  | 0 => sum_gridChildren_bucket hK hK r 𝓢 a F
  | k + 1 => by
      change ∑ θ ∈ (levelChildren m K k a).biUnion fun θ ↦
          gridChildren m (levelScale K k) (levelScale K k) θ,
          ∑ c ∈ gridBucket m (levelScale K k * levelScale K k)
            (mul_pos (levelScale_pos hK k) (levelScale_pos hK k)) r 𝓢 θ, F c =
        ∑ c ∈ gridBucket m K hK r 𝓢 a, F c
      rw [Finset.sum_biUnion]
      · calc ∑ θ ∈ levelChildren m K k a,
              ∑ τ ∈ gridChildren m (levelScale K k) (levelScale K k) θ,
                ∑ c ∈ gridBucket m (levelScale K k * levelScale K k)
                  (mul_pos (levelScale_pos hK k) (levelScale_pos hK k)) r 𝓢 τ, F c
            = ∑ θ ∈ levelChildren m K k a,
                ∑ c ∈ gridBucket m (levelScale K k) (levelScale_pos hK k) r 𝓢 θ, F c := by
              refine Finset.sum_congr rfl fun θ _ ↦
                sum_gridChildren_bucket (levelScale_pos hK k) (levelScale_pos hK k) r 𝓢 θ F
          _ = ∑ c ∈ gridBucket m K hK r 𝓢 a, F c := sum_levelChildren_bucket hK r 𝓢 a F k
      · intro θ₁ _ θ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro τ hτ₁ hτ₂
        exact hne ((mem_gridChildren_iff.mp hτ₁).symm.trans (mem_gridChildren_iff.mp hτ₂))

/-- Sharp coordinatewise child-to-parent center distance bound: for `0 < M₁`, `0 < q`, and
`b ∈ gridChildren m M₁ q a`,
`|gridCenter m (q * M₁) b i - gridCenter m M₁ a i| ≤ (M₁ : ℝ)⁻¹ / 2 - ((q * M₁ : ℕ) : ℝ)⁻¹ / 2`,
telescoping cleanly across dyadic levels. -/
lemma gridCenter_child_dist_sharp {m M₁ q : ℕ} (hM₁ : 0 < M₁) (hq : 0 < q)
    {a : Fin m → Fin (2 * M₁)} {b : Fin m → Fin (2 * (q * M₁))}
    (hb : b ∈ gridChildren m M₁ q a) (i : Fin m) :
    |gridCenter m (q * M₁) b i - gridCenter m M₁ a i| ≤
      (M₁ : ℝ)⁻¹ / 2 - ((q * M₁ : ℕ) : ℝ)⁻¹ / 2 := by
  have hdiv : (b i).val / q = (a i).val :=
    congrArg (fun f : Fin m → Fin (2 * M₁) ↦ (f i).val) (mem_gridChildren_iff.mp hb)
  set rem : ℕ := (b i).val % q
  have hrem_lt : rem < q := Nat.mod_lt _ hq
  have hb_eq : (b i).val = q * (a i).val + rem := by
    dsimp [rem]; rw [← hdiv, Nat.div_add_mod]
  have hMr : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiff : gridCenter m (q * M₁) b i - gridCenter m M₁ a i =
      ((rem : ℝ) + 1 / 2 - (q : ℝ) / 2) / ((q : ℝ) * (M₁ : ℝ)) := by
    rw [gridCenter_apply, gridCenter_apply, hb_eq]
    push_cast
    field_simp [hMr.ne', hqr.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hqr hMr), div_le_iff₀ (mul_pos hqr hMr)]
  have hlo : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg _
  have hhi : (rem : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hrem_lt
  have habs : |(rem : ℝ) + 1 / 2 - (q : ℝ) / 2| ≤ ((q : ℝ) - 1) / 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  calc |(rem : ℝ) + 1 / 2 - (q : ℝ) / 2| ≤ ((q : ℝ) - 1) / 2 := habs
    _ = ((M₁ : ℝ)⁻¹ / 2 - ((q * M₁ : ℕ) : ℝ)⁻¹ / 2) * ((q : ℝ) * (M₁ : ℝ)) := by
        push_cast; field_simp [hMr.ne', hqr.ne']

/-- Telescoping coordinatewise center-distance bound: for `0 < K` and any level-`k` child
`θ ∈ levelChildren m K k a`, the center offset satisfies
`|gridCenter m (levelScale K k) θ i - gridCenter m K a i| ≤
(K : ℝ)⁻¹ / 2 - (levelScale K k : ℝ)⁻¹ / 2`. -/
lemma levelChildren_center_mem_cube {m K : ℕ} (hK : 0 < K) {a : Fin m → Fin (2 * K)} :
    ∀ {k : ℕ} {θ : Fin m → Fin (2 * levelScale K k)},
      θ ∈ levelChildren m K k a →
      ∀ i : Fin m,
        |gridCenter m (levelScale K k) θ i - gridCenter m K a i| ≤
          (K : ℝ)⁻¹ / 2 - (levelScale K k : ℝ)⁻¹ / 2
  | 0, θ, hθ, i => gridCenter_child_dist_sharp hK hK hθ i
  | k + 1, τ, hτ, i => by
      change |gridCenter m (levelScale K k * levelScale K k) τ i - gridCenter m K a i| ≤
        (K : ℝ)⁻¹ / 2 - ((levelScale K k * levelScale K k : ℕ) : ℝ)⁻¹ / 2
      rcases Finset.mem_biUnion.mp hτ with ⟨θ, hθ, hτθ⟩
      have h1 := gridCenter_child_dist_sharp (levelScale_pos hK k) (levelScale_pos hK k) hτθ i
      have h2 := levelChildren_center_mem_cube hK hθ i
      have htri : |gridCenter m (levelScale K k * levelScale K k) τ i - gridCenter m K a i| ≤
          |gridCenter m (levelScale K k * levelScale K k) τ i -
            gridCenter m (levelScale K k) θ i| +
            |gridCenter m (levelScale K k) θ i - gridCenter m K a i| := by
        have heq : gridCenter m (levelScale K k * levelScale K k) τ i - gridCenter m K a i =
            (gridCenter m (levelScale K k * levelScale K k) τ i -
              gridCenter m (levelScale K k) θ i) +
              (gridCenter m (levelScale K k) θ i - gridCenter m K a i) := by ring
        rw [heq]
        exact abs_add_le _ _
      linarith

end DyadicHierarchy

/-! ### Section 3: Single-Step Ball Inflation -/

section SingleStepBallInflation

/-- Tube-localized $L^2$ energy of `g` on `tubeCell ρ n hn w q` weighted by
`hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w` and normalized by `ρ^(m + 2)`. -/
noncomputable def tubeL2 {m : ℕ} (ρ N₃ : ℝ)
    (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (q : Fin m → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ ^ (m + 2)) *
    ∫⁻ z in tubeCell ρ n hn w q,
      ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)

/-- Finiteness of `tubeL2` for Schwartz functions `g` whenever `0 < ρ` and `0 ≤ N₃`. -/
lemma tubeL2_ne_top {m : ℕ} {ρ N₃ : ℝ} (hρ : 0 < ρ) (hN₃ : 0 ≤ N₃)
    (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (q : Fin m → ℤ) :
    tubeL2 ρ N₃ n hn w (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) q ≠ ⊤ := by
  have hg2 : ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)), ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^
      (2 : ℝ) < ⊤ := by
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖g z‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq g.continuous.norm.aestronglyMeasurable).mp
        (g.memLp 2 (by norm_num) volume).norm
    have hlt : ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)), ‖‖g z‖ ^ 2‖ₑ < ⊤ := hint.2
    refine lt_of_eq_of_lt ?_ hlt
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.rpow_two]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hle : ∫⁻ z in tubeCell ρ n hn w q,
        ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
        ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ z in tubeCell ρ n hn w q,
          ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)
        ≤ ∫⁻ z in tubeCell ρ n hn w q,
            ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^ (2 : ℝ) * 1 :=
          lintegral_mono fun z ↦ mul_le_mul_right
            ((ENNReal.ofReal_le_ofReal (hpPolyWt10_le_one hN₃ (by positivity) w z)).trans_eq
              ENNReal.ofReal_one) _
      _ = ∫⁻ z in tubeCell ρ n hn w q,
            ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^ (2 : ℝ) := by
          simp_rw [mul_one]
      _ ≤ ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
            ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z‖ₑ ^ (2 : ℝ) :=
          setLIntegral_le_lintegral _ _
  exact (hle.trans_lt hg2).ne

/-- Under `IsQuadSupported` and an anisotropic constancy bound `haniso`, bound
`ballL2Avg M (w + M • kVec) g_θ` for the grid piece `g_θ` by a weighted lattice sum of `tubeL2`
cells centered at the floor index `q₀(θ, k)`. -/
lemma ballL2Avg_le_tube_sum {m s M N₁ N₃ : ℕ} (hM : 0 < M)
    (hN : ((m + 1 : ℕ) : ℝ) < ((N₁ + N₃ : ℕ) : ℝ))
    {δ A C_aniso : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A)
    (hscale : 2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹)
    (hCan : 0 < C_aniso)
    (haniso : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
      ∀ (n ξ₀ x₀ : EuclideanSpace ℝ (Fin (m + 1))), ‖n‖ = 1 →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      (∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
        ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ modelQuadPlateConst m A 3 * ρ ∧
        |⟪ξ - ξ₀, n⟫| ≤ modelQuadPlateConst m A 3 * ρ ^ 2) →
      (ρ ^ (m + 1) / hpPolyWtMass14 (m + 1) (2 * ((N₁ + N₃ : ℕ) : ℝ))) *
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            ‖f x‖ ^ 2 * hpPolyWt10 (2 * ((N₁ + N₃ : ℕ) : ℝ)) ρ⁻¹ x₀ x ≤
        C_aniso * ρ ^ (m + 2) *
          ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
            ‖f z‖ ^ 2 * tubeWeight ((N₁ + N₃ : ℕ) : ℝ) ρ n x₀ z)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (θ : Fin m → Fin (2 * M)) (w : EuclideanSpace ℝ (Fin (m + 1)))
    (k : Fin (m + 1) → Fin M) :
    let ρ : ℝ := (M : ℝ)⁻¹
    let n : EuclideanSpace ℝ (Fin (m + 1)) := modelQuadNormal m s (gridCenter m M θ)
    let hn : ‖n‖ = 1 := norm_modelQuadNormal m s (gridCenter m M θ)
    let kVec : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ)
    let q₀ : Fin m → ℤ := fun i ↦ ⌊((tubeFrame n hn).symm kVec) i.castSucc⌋
    let g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ
    let C_t : ℝ :=
      2 ^ (2 * ((N₁ + N₃ : ℕ) : ℝ)) * hpPolyWtMass14 (m + 1) (2 * ((N₁ + N₃ : ℕ) : ℝ)) *
        C_aniso * ((1 + Real.sqrt (m : ℝ)) ^ (N₁ : ℝ) *
          (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (N₃ : ℝ))
    ballL2Avg (M : ℝ) (w + ρ⁻¹ • kVec) (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ≤
      ENNReal.ofReal C_t *
        ∑' h : Fin m → ℤ,
          ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
            tubeL2 ρ (N₃ : ℝ) n hn w (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (q₀ + h) := by
  intro ρ n hn kVec q₀ g C_t
  set N : ℕ := N₁ + N₃
  set x₀ : EuclideanSpace ℝ (Fin (m + 1)) := w + ρ⁻¹ • kVec
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hρ : 0 < ρ := inv_pos.mpr hM_pos
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ hM_ge1
  have hρ_inv : ρ⁻¹ = (M : ℝ) := inv_inv _
  have hδρ : δ ≤ ρ ^ 2 := by
    have h1 : Real.sqrt δ ≤ ρ := by
      have h2 : Real.sqrt δ ≤ 2 * A * Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
      exact h2.trans hscale
    calc δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ.le).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg δ) h1 2
  have h2N : ((m + 1 : ℕ) : ℝ) < 2 * (N : ℝ) := by linarith
  have hmass_pos : 0 < hpPolyWtMass14 (m + 1) (2 * (N : ℝ)) := hpPolyWtMass14_pos h2N
  -- Step 1: Verify plate containment for `g` and invoke `haniso`.
  have hsupp_plate : ∀ ξ ∈ tsupport (𝓕 (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
      ‖(ξ - liftHoriz (gridCenter m M θ) (modelQuadPhase m s (gridCenter m M θ))) -
          ⟪ξ - liftHoriz (gridCenter m M θ) (modelQuadPhase m s (gridCenter m M θ)), n⟫ • n‖ ≤
        modelQuadPlateConst m A 3 * ρ ∧
      |⟪ξ - liftHoriz (gridCenter m M θ) (modelQuadPhase m s (gridCenter m M θ)), n⟫| ≤
        modelQuadPlateConst m A 3 * ρ ^ 2 := by
    intro ξ hξ
    have hsub := tsupport_fourier_gridPiece_subset hM hscale hf θ hξ
    have hξ' : ξ ∈ hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
        (hypersurfaceCube (gridCenter m M θ) (3 * ρ)) :=
      ⟨hsub.1.2, hsub.2⟩
    have hc4 : gridCenter m M θ ∈ hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4 := by
      have huc := gridCenter_mem_unitFreqCube hM θ
      intro i
      have hi := mem_unitFreqCube_iff_abs_le.mp huc i
      simp only [PiLp.zero_apply, sub_zero]
      linarith
    exact plate_containment_modelQuad hρ hρ1 hδρ (by linarith) (by norm_num) hc4 hξ'
  have ha := haniso hρ hρ1 n
    (liftHoriz (gridCenter m M θ) (modelQuadPhase m s (gridCenter m M θ))) x₀ hn g hsupp_plate
  -- Step 2: Bound `ballL2Avg` by `hpPolyWt10 (2N)` integral and convert to Bochner integral.
  have hg2_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq g.continuous.norm.aestronglyMeasurable).mp
      (g.memLp 2 (by norm_num) volume).norm
  have hpw_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) volume := by
    refine hg2_int.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((g.continuous.norm.pow 2).mul ((continuous_hpPolyWt21 (inv_pos.mpr hρ)).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x))]
      have hle1 := hpPolyWt10_le_one (by positivity : 0 ≤ 2 * (N : ℝ)) (inv_pos.mpr hρ) x₀ x
      nlinarith [sq_nonneg ‖g x‖]
  have htw_int : Integrable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ‖g z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z) volume := by
    refine hg2_int.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hbase : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|) := by fun_prop
      have htwc : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          tubeWeight (N : ℝ) ρ n x₀ z) :=
        hbase.rpow continuous_const (fun _ ↦ Or.inl (by positivity))
      exact ((g.continuous.norm.pow 2).mul htwc).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tubeWeight_nonneg hρ n x₀ z))]
      have hle1 : tubeWeight (N : ℝ) ρ n x₀ z ≤ 1 := by
        rw [tubeWeight_def, Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by
          linarith [mul_nonneg hρ.le (norm_nonneg ((z - x₀) - ⟪z - x₀, n⟫ • n)),
            mul_nonneg (sq_nonneg ρ) (abs_nonneg ⟪z - x₀, n⟫)]) (Nat.cast_nonneg N))
      nlinarith [sq_nonneg ‖g z‖]
  have hball_le_pw : ballL2Avg (M : ℝ) x₀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ≤
      ENNReal.ofReal (2 ^ (2 * (N : ℝ)) * ρ ^ (m + 1) *
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) := by
    have hpt : ∀ x ∈ Metric.closedBall x₀ (M : ℝ),
        ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
          (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x)) := fun x hx ↦ by
      have hdist : ‖x - x₀‖ ≤ (M : ℝ) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hpw_ge : (2 ^ (2 * (N : ℝ)))⁻¹ ≤ hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x := by
        rw [hpPolyWt10_def, hρ_inv, Real.rpow_neg (by positivity)]
        refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        have : ‖x - x₀‖ / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hdist
        linarith
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hpw_ge (by positivity : (0 : ℝ) ≤ 2 ^ (2 * (N : ℝ)))
        rwa [mul_inv_cancel₀ (by positivity)] at this
      calc ‖g x‖ₑ ^ (2 : ℝ) = 1 * ‖g x‖ₑ ^ (2 : ℝ) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x)) * ‖g x‖ₑ ^ (2 : ℝ) :=
            mul_le_mul_left h1 _
        _ = ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
              (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x)) := by ring
    have hlint_eq : ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) =
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hpw_int
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _)
          (hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x))]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ENNReal.rpow_two]
    calc ballL2Avg (M : ℝ) x₀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        = ENNReal.ofReal (ρ ^ (m + 1)) *
            ∫⁻ x in Metric.closedBall x₀ (M : ℝ), ‖g x‖ₑ ^ (2 : ℝ) := by
          change ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) * _ = _
          rw [← inv_pow]
      _ ≤ ENNReal.ofReal (ρ ^ (m + 1)) *
            ∫⁻ x in Metric.closedBall x₀ (M : ℝ),
              ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
                (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x)) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_closedBall hpt) _
      _ ≤ ENNReal.ofReal (ρ ^ (m + 1)) *
            ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)),
              ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
                (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x)) :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = ENNReal.ofReal (ρ ^ (m + 1)) * (ENNReal.ofReal (2 ^ (2 * (N : ℝ))) *
            ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_eq]
      _ = ENNReal.ofReal (2 ^ (2 * (N : ℝ)) * ρ ^ (m + 1) *
            ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- Step 3: Apply `ha` and return to `lintegral`.
  have hreal_le : 2 ^ (2 * (N : ℝ)) * ρ ^ (m + 1) *
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x ≤
      2 ^ (2 * (N : ℝ)) * hpPolyWtMass14 (m + 1) (2 * (N : ℝ)) * C_aniso * ρ ^ (m + 2) *
        ∫ z : EuclideanSpace ℝ (Fin (m + 1)), ‖g z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z := by
    have hmul := mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ 2 ^ (2 * (N : ℝ)) * hpPolyWtMass14 (m + 1) (2 * (N : ℝ)))
    have hlhs : 2 ^ (2 * (N : ℝ)) * hpPolyWtMass14 (m + 1) (2 * (N : ℝ)) *
          ((ρ ^ (m + 1) / hpPolyWtMass14 (m + 1) (2 * (N : ℝ))) *
            ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) =
        2 ^ (2 * (N : ℝ)) * ρ ^ (m + 1) *
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x := by
      field_simp [hmass_pos.ne']
    linarith
  have htw_lint : ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin (m + 1)),
        ‖g z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
        ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (tubeWeight (N : ℝ) ρ n x₀ z) := by
    rw [ofReal_integral_eq_lintegral_ofReal htw_int
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (tubeWeight_nonneg hρ n x₀ z))]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ENNReal.rpow_two]
  -- Step 4: Discretize into `tubeCell`s and split `tubeWeight`.
  have hk_norm : ‖kVec‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ⁻¹ := by
    rw [hρ_inv, EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin (m + 1), ‖kVec i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin (m + 1), (M : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hki : ((k i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (k i).isLt.le
          simp only [kVec, Real.norm_eq_abs]
          rw [abs_of_nonneg (Nat.cast_nonneg (k i : ℕ))]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hki 2
      _ = Real.sqrt (((m + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2) := by simp
      _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_pos.le]
  let C_tw : ℝ := (1 + Real.sqrt (m : ℝ)) ^ (N₁ : ℝ) *
    (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (N₃ : ℝ)
  have hcell_bound : ENNReal.ofReal (ρ ^ (m + 2)) *
        ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (tubeWeight (N : ℝ) ρ n x₀ z) ≤
      ENNReal.ofReal C_tw *
        ∑' h : Fin m → ℤ,
          ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
            tubeL2 ρ (N₃ : ℝ) n hn w (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (q₀ + h) := by
    rw [lintegral_eq_tsum_tubeCell hρ n hn w, ← ENNReal.tsum_mul_left,
      ← (Equiv.addLeft q₀).tsum_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun h ↦ ?_
    have hsub : (q₀ + h) - q₀ = h := add_sub_cancel_left q₀ h
    calc ENNReal.ofReal (ρ ^ (m + 2)) *
          ∫⁻ z in tubeCell ρ n hn w (q₀ + h),
            ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (tubeWeight (N : ℝ) ρ n x₀ z)
        ≤ ENNReal.ofReal (ρ ^ (m + 2)) *
            ∫⁻ z in tubeCell ρ n hn w (q₀ + h),
              (ENNReal.ofReal C_tw * ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ)))) *
                (‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) (ρ⁻¹ ^ 2) w z)) := by
          refine mul_le_mul_right (setLIntegral_mono' (measurableSet_tubeCell ρ n hn w (q₀ + h))
            fun z hz ↦ ?_) _
          have htw := tubeWeight_le_intVec_mul_polyWeight hρ hρ1 (Nat.cast_nonneg N₁)
            (Nat.cast_nonneg N₃) n hn w kVec hk_norm (q₀ + h) hz
          dsimp only at htw
          rw [hsub, ← Nat.cast_add] at htw
          have htw' : ENNReal.ofReal (tubeWeight (N : ℝ) ρ n x₀ z) ≤
              ENNReal.ofReal C_tw * ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) (ρ⁻¹ ^ 2) w z) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal htw
          calc ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (tubeWeight (N : ℝ) ρ n x₀ z)
              ≤ ‖g z‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal C_tw *
                  ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                    ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) (ρ⁻¹ ^ 2) w z)) :=
                mul_le_mul_right htw' _
            _ = (ENNReal.ofReal C_tw * ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ)))) *
                  (‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 (N₃ : ℝ) (ρ⁻¹ ^ 2) w z)) := by
                ring
      _ = ENNReal.ofReal C_tw *
            (ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
              tubeL2 ρ (N₃ : ℝ) n hn w (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (q₀ + h)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
          dsimp [tubeL2]; ring
  calc ballL2Avg (M : ℝ) x₀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
      ≤ ENNReal.ofReal (2 ^ (2 * (N : ℝ)) * ρ ^ (m + 1) *
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            ‖g x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) := hball_le_pw
    _ ≤ ENNReal.ofReal (2 ^ (2 * (N : ℝ)) * hpPolyWtMass14 (m + 1) (2 * (N : ℝ)) * C_aniso *
          ρ ^ (m + 2) * ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
            ‖g z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z) := ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (2 ^ (2 * (N : ℝ)) * hpPolyWtMass14 (m + 1) (2 * (N : ℝ)) * C_aniso) *
          (ENNReal.ofReal (ρ ^ (m + 2)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
              ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (tubeWeight (N : ℝ) ρ n x₀ z)) := by
        rw [← htw_lint, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ (2 * (N : ℝ)) * hpPolyWtMass14 (m + 1) (2 * (N : ℝ)) * C_aniso) *
          (ENNReal.ofReal C_tw *
            ∑' h : Fin m → ℤ,
              ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
                tubeL2 ρ (N₃ : ℝ) n hn w (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (q₀ + h)) :=
        mul_le_mul_right hcell_bound _
    _ = ENNReal.ofReal C_t *
          ∑' h : Fin m → ℤ,
            ENNReal.ofReal ((1 + ‖intVec h‖) ^ (-(N₁ : ℝ))) *
              tubeL2 ρ (N₃ : ℝ) n hn w (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (q₀ + h) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- `(2, p)` Hölder splitting on the lattice sum of `tubeL2^r` for measurable `g`, `1 ≤ m`,
`0 < ρ`, and `1 < N₃` at the critical exponents `p = 2(m + 2)/m`, `r = (m + 2)/(m + 1)`,
`α = (m + 2)/(2(m + 1))`, and `β = m/(2(m + 1))`. -/
lemma tsum_tubeL2_rpow_le {m : ℕ} (hm : 1 ≤ m) {ρ N₃ : ℝ} (hρ : 0 < ρ) (hN₃ : 1 < N₃)
    (n : EuclideanSpace ℝ (Fin (m + 1))) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
    (hg : Measurable g) :
    let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
    let r : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1)
    let α : ℝ := ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))
    let β : ℝ := (m : ℝ) / (2 * ((m : ℝ) + 1))
    ∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q ^ r ≤
      ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
        (ENNReal.ofReal (ρ ^ (m + 2)) *
          ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
            ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ α *
        (ENNReal.ofReal (ρ ^ (m + 2)) *
          ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
            ‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ β := by
  intro p r α β
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hαβ : α + β = 1 := by
    dsimp [α, β]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  have h2p_pos : 0 < 2 / p := by positivity
  have h1m2p_pos : 0 < 1 - 2 / p := by
    have hp2 : 2 < p := by
      dsimp [p]; rw [lt_div_iff₀ hm_pos]; linarith
    have : 2 / p < 1 := (div_lt_one hp_pos).mpr hp2
    linarith
  have h2p_add : 2 / p + (1 - 2 / p) = 1 := by ring
  have hα_eq : α * (2 / p) = β := by
    dsimp [α, β, p]
    field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]
  have hr_eq : α + α = r := by
    dsimp [α, r]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  have hpw_meas : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) :=
    ((continuous_hpPolyWt21 (by positivity : 0 < ρ⁻¹ ^ 2)).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  let B : (Fin m → ℤ) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (ρ ^ (m + 2)) *
      ∫⁻ z in tubeCell ρ n hn w q,
        ‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)
  have hpt_q : ∀ q : Fin m → ℤ,
      tubeL2 ρ N₃ n hn w g q ≤
        ENNReal.ofReal (hpPolyWtMass14 1 N₃) ^ (1 - 2 / p) * B q ^ (2 / p) := fun q ↦ by
    have hsplit : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
        ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) =
          (‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ (2 / p) *
            ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) ^ (1 - 2 / p) := fun z ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h2p_pos.le, ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ hp_pos.ne', mul_assoc,
        ← ENNReal.rpow_add_of_nonneg (2 / p) (1 - 2 / p) h2p_pos.le h1m2p_pos.le,
        h2p_add, ENNReal.rpow_one]
    have hF_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z))
        (volume.restrict (tubeCell ρ n hn w q)) :=
      ((hg.eNorm.pow_const p).mul hpw_meas).aemeasurable
    have hhol := ennreal_lintegral_rpow_mul_rpow_le h2p_pos h1m2p_pos h2p_add hF_meas
      hpw_meas.aemeasurable
    have hmass := lintegral_polyWeight_tubeCell_le hρ hN₃ n hn w q
    have hρ_split : ENNReal.ofReal (ρ ^ (m + 2)) =
        ENNReal.ofReal (ρ ^ (m + 2)) ^ (2 / p) * ENNReal.ofReal (ρ ^ (m + 2)) ^ (1 - 2 / p) := by
      rw [← ENNReal.rpow_add_of_nonneg (2 / p) (1 - 2 / p) h2p_pos.le h1m2p_pos.le,
        h2p_add, ENNReal.rpow_one]
    calc tubeL2 ρ N₃ n hn w g q
        = ENNReal.ofReal (ρ ^ (m + 2)) *
            ∫⁻ z in tubeCell ρ n hn w q,
              (‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ (2 / p) *
                ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) ^ (1 - 2 / p) := by
          unfold tubeL2; congr 1; exact lintegral_congr hsplit
      _ ≤ ENNReal.ofReal (ρ ^ (m + 2)) *
            ((∫⁻ z in tubeCell ρ n hn w q,
                ‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ (2 / p) *
              (∫⁻ z in tubeCell ρ n hn w q,
                ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ (1 - 2 / p)) :=
          mul_le_mul_right hhol _
      _ = (ENNReal.ofReal (ρ ^ (m + 2)) *
            ∫⁻ z in tubeCell ρ n hn w q,
              ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ (1 - 2 / p) *
            B q ^ (2 / p) := by
          dsimp [B]
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1m2p_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ h2p_pos.le]
          conv_lhs => rw [hρ_split]
          ring
      _ ≤ ENNReal.ofReal (hpPolyWtMass14 1 N₃) ^ (1 - 2 / p) * B q ^ (2 / p) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hmass h1m2p_pos.le) _
  have hterm_r : ∀ q : Fin m → ℤ,
      tubeL2 ρ N₃ n hn w g q ^ r ≤
        ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
          (tubeL2 ρ N₃ n hn w g q ^ α * B q ^ β) := fun q ↦ by
    have hpow := ENNReal.rpow_le_rpow (hpt_q q) hα_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm (1 - 2 / p) α, mul_comm (2 / p) α, hα_eq,
      ENNReal.ofReal_rpow_of_pos (hpPolyWtMass14_pos (by exact_mod_cast hN₃))] at hpow
    calc tubeL2 ρ N₃ n hn w g q ^ r
        = tubeL2 ρ N₃ n hn w g q ^ α * tubeL2 ρ N₃ n hn w g q ^ α := by
          rw [← ENNReal.rpow_add_of_nonneg α α hα_pos.le hα_pos.le, hr_eq]
      _ ≤ tubeL2 ρ N₃ n hn w g q ^ α *
            (ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) * B q ^ β) :=
          mul_le_mul_right hpow _
      _ = ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
            (tubeL2 ρ N₃ n hn w g q ^ α * B q ^ β) := by ring
  have hsumA : ∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q =
      ENNReal.ofReal (ρ ^ (m + 2)) *
        ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) := by
    unfold tubeL2
    rw [ENNReal.tsum_mul_left, ← lintegral_eq_tsum_tubeCell hρ n hn w]
  have hsumB : ∑' q : Fin m → ℤ, B q =
      ENNReal.ofReal (ρ ^ (m + 2)) *
        ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
          ‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z) := by
    dsimp [B]
    rw [ENNReal.tsum_mul_left, ← lintegral_eq_tsum_tubeCell hρ n hn w]
  have hconj : Real.HolderConjugate α⁻¹ β⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨one_lt_inv_iff₀.mpr ⟨hα_pos, by linarith⟩, by simp [hαβ]⟩
  have hholder : ∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q ^ α * B q ^ β ≤
      (∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q) ^ α * (∑' q : Fin m → ℤ, B q) ^ β := by
    have h := ENNReal.inner_le_Lp_mul_Lq_tsum (fun q ↦ tubeL2 ρ N₃ n hn w g q ^ α)
      (fun q ↦ B q ^ β) hconj
    simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hα_pos.ne',
      mul_inv_cancel₀ hβ_pos.ne', ENNReal.rpow_one, one_div, inv_inv] using h
  calc ∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q ^ r
      ≤ ∑' q : Fin m → ℤ, ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
          (tubeL2 ρ N₃ n hn w g q ^ α * B q ^ β) := tsum_le_tsum hterm_r
    _ = ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
          ∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q ^ α * B q ^ β := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
          ((∑' q : Fin m → ℤ, tubeL2 ρ N₃ n hn w g q) ^ α * (∑' q : Fin m → ℤ, B q) ^ β) :=
        mul_le_mul_right hholder _
    _ = ENNReal.ofReal (hpPolyWtMass14 1 N₃ ^ (α * (1 - 2 / p))) *
          (ENNReal.ofReal (ρ ^ (m + 2)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
              ‖g z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ α *
          (ENNReal.ofReal (ρ ^ (m + 2)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
              ‖g z‖ₑ ^ p * ENNReal.ofReal (hpPolyWt10 N₃ (ρ⁻¹ ^ 2) w z)) ^ β := by
        rw [hsumA, hsumB, mul_assoc]

end SingleStepBallInflation

end MeasureTheory
