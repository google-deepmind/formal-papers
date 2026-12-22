module

public import PaperLib.Analysis.Gabor.Multidim.Basic

/-!
# Multidimensional Gabor Witnesses and Non-Periodic Sheared Box Basis

Concrete positive and negative witnesses for multidimensional Gabor orthonormal bases on
$L^2(\mathbb{R}^d, \mathbb{C})$:

- `isGaborOrthonormalBasis_indicator_unitCubeIco`: $1_{[0,1)^d}$ with $T = S = \mathbb{Z}^d$ is a
  Gabor orthonormal basis.
- `not_isGaborOrthonormalBasis_indicator_unitCubeIco_two_smul`: for $d \ge 1$, $1_{[0,1)^d}$ with
  $T = 2\mathbb{Z}^d$ and $S = \mathbb{Z}^d$ fails completeness.
- `shearTranslationSet`, `isGaborOrthonormalBasis_indicator_unitCubeIco_shear`,
  `period_snd_eq_zero_of_vadd_shearTranslationSet`, `span_periods_shearTranslationSet_ne_top`:
  the Liu–Wang 2D non-periodic sheared box basis where $T$ has no full-rank period lattice.

## Main declarations

- `Gabor.isGaborOrthonormalBasis_indicator_unitCubeIco`
- `Gabor.not_isGaborOrthonormalBasis_indicator_unitCubeIco_two_smul`
- `Gabor.shearTranslationSet`, `Gabor.shearTranslationSet_def`, `Gabor.mem_shearTranslationSet_iff`
- `Gabor.isGaborOrthonormalBasis_indicator_unitCubeIco_shear`
- `Gabor.period_snd_eq_zero_of_vadd_shearTranslationSet`
- `Gabor.span_periods_shearTranslationSet_ne_top`
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Pointwise

namespace Gabor

variable {d : ℕ}

private lemma memLp_indicator_unitCubeIco (d : ℕ) :
    MemLp (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (Lp.memLp (indicatorConstLp 2 (measurableSet_unitCubeIco d) (by simp) (1 : ℂ))).ae_eq
    indicatorConstLp_coeFn

private lemma setIntegral_vadd_unitCubeIco {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ x in t +ᵥ unitCubeIco d, f x ∂volume = ∫ u in unitCubeIco d, f (t + u) ∂volume := by
  classical
  rw [← integral_indicator ((measurableSet_unitCubeIco d).const_vadd t),
    ← integral_indicator (measurableSet_unitCubeIco d), ← integral_add_left_eq_self _ t]
  congr 1; ext u
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_cancel_left]

private lemma orthonormal_gaborSetSystemLp_indicator_unitCubeIco_of_partition
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : ∀ x : EuclideanSpace ℝ (Fin d), ∃! t, t ∈ T ∧ x - t ∈ unitCubeIco d)
    (hg : MemLp (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))) 2 volume) :
    Orthonormal ℂ (gaborSetSystemLp (hg.toLp
      (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))) T (Set.range (zLatticeVec (d := d)))) := by
  classical
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))
  rw [orthonormal_iff_ite]
  rintro ⟨⟨t₁, ht₁⟩, ⟨s₁, k₁, rfl⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨s₂, k₂, rfl⟩⟩
  rw [gaborSetSystemLp_apply, gaborSetSystemLp_apply, L2.inner_def]
  have hae : (fun x ↦ ⟪(euclidTimeFreqShiftLp t₁ (zLatticeVec k₁) (hg.toLp g) :
      EuclideanSpace ℝ (Fin d) → ℂ) x,
      (euclidTimeFreqShiftLp t₂ (zLatticeVec k₂) (hg.toLp g) :
      EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ star (euclidTimeFreqShiftFun t₁ (zLatticeVec k₁) g x) *
        euclidTimeFreqShiftFun t₂ (zLatticeVec k₂) g x := by
    filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp t₁ (zLatticeVec k₁) hg,
      coeFn_euclidTimeFreqShiftLp_toLp t₂ (zLatticeVec k₂) hg] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
  rw [integral_congr_ae hae]
  by_cases ht : t₁ = t₂
  · subst ht
    have hsimp : (fun x ↦ star (euclidTimeFreqShiftFun t₁ (zLatticeVec k₁) g x) *
        euclidTimeFreqShiftFun t₁ (zLatticeVec k₂) g x) =
        fun x ↦ (t₁ +ᵥ unitCubeIco d).indicator
          (fun y ↦ expBasisFun (zLatticeVec k₂ - zLatticeVec k₁) y) x := by
      ext x
      simp only [euclidTimeFreqShiftFun_apply, g, Set.indicator_apply,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      by_cases hx : x - t₁ ∈ unitCubeIco d
      · simp only [hx, ↓reduceIte, mul_one, ← expBasisFun_eq_exp, star_mul_expBasisFun]
      · simp [hx]
    rw [hsimp, integral_indicator ((measurableSet_unitCubeIco d).const_vadd t₁),
      setIntegral_vadd_unitCubeIco]
    have hphase : (∫ u in unitCubeIco d,
        expBasisFun (zLatticeVec k₂ - zLatticeVec k₁) (t₁ + u)) =
        expBasisFun (zLatticeVec k₂ - zLatticeVec k₁) t₁ *
          ⟪expBasisLp (unitCubeIco d) (by simp) (zLatticeVec k₁),
           expBasisLp (unitCubeIco d) (by simp) (zLatticeVec k₂)⟫_ℂ := by
      rw [inner_expBasisLp_eq_integral, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      exact expBasisFun_add_right _ t₁ u
    rw [hphase]
    have horth := (orthonormal_iff_ite.mp (orthonormal_expBasisLp_unitCubeIco d)) k₁ k₂
    rw [horth]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · have hne : (⟨⟨t₁, ht₁⟩, ⟨zLatticeVec k₁, k₁, rfl⟩⟩ :
          ↥T × ↥(Set.range (zLatticeVec (d := d)))) ≠
          ⟨⟨t₁, ht₂⟩, ⟨zLatticeVec k₂, k₂, rfl⟩⟩ := fun heq ↦
        hk (zLatticeVec_injective d
          (congrArg (fun p : ↥T × ↥(Set.range zLatticeVec) ↦ p.2.val) heq))
      simp [hk, hne]
  · have hne : (⟨⟨t₁, ht₁⟩, ⟨zLatticeVec k₁, k₁, rfl⟩⟩ :
        ↥T × ↥(Set.range (zLatticeVec (d := d)))) ≠
        ⟨⟨t₂, ht₂⟩, ⟨zLatticeVec k₂, k₂, rfl⟩⟩ := fun heq ↦
      ht (congrArg (fun p : ↥T × ↥(Set.range zLatticeVec) ↦ p.1.val) heq)
    simp only [hne, ↓reduceIte]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    simp only [euclidTimeFreqShiftFun_apply, g, Set.indicator_apply]
    by_cases h1 : x - t₁ ∈ unitCubeIco d
    · have h2 : x - t₂ ∉ unitCubeIco d := fun h2 ↦
        ht ((hpart x).unique ⟨ht₁, h1⟩ ⟨ht₂, h2⟩)
      simp [h2]
    · simp [h1]

private lemma setIntegral_norm_sq_eq_zero_of_orthogonal_unitCubeIco
    (hg : MemLp (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))) 2 volume)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (t : EuclideanSpace ℝ (Fin d))
    (hinner0 : ∀ k : Fin d → ℤ, ⟪euclidTimeFreqShiftLp t (zLatticeVec k)
      (hg.toLp (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))), f⟫_ℂ = 0) :
    ∫ x in t +ᵥ unitCubeIco d, ‖f x‖ ^ 2 ∂volume = 0 := by
  classical
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))
  have hft_mem : MemLp (fun u ↦ f (t + u)) 2 (volume.restrict (unitCubeIco d)) :=
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume t)).restrict
      (unitCubeIco d)
  let ft : Lp ℂ 2 (volume.restrict (unitCubeIco d)) := hft_mem.toLp (fun u ↦ f (t + u))
  have hft_orth : ∀ k : Fin d → ℤ, ⟪unitCubeIcoExpHilbertBasis d k, ft⟫_ℂ = 0 := fun k ↦ by
    rw [unitCubeIcoExpHilbertBasis_apply, L2.inner_def]
    have hae : (fun u ↦ ⟪(expBasisLp (unitCubeIco d) (by simp) (zLatticeVec k) :
        EuclideanSpace ℝ (Fin d) → ℂ) u, (ft : EuclideanSpace ℝ (Fin d) → ℂ) u⟫_ℂ) =ᵐ[
        volume.restrict (unitCubeIco d)]
        fun u ↦ star (expBasisFun (zLatticeVec k) u) * f (t + u) := by
      filter_upwards [coeFn_expBasisLp (unitCubeIco d) (by simp) (zLatticeVec k),
        hft_mem.coeFn_toLp] with u h1 h2
      rw [h1, show (ft : EuclideanSpace ℝ (Fin d) → ℂ) u = f (t + u) from h2,
        RCLike.inner_apply, mul_comm]; rfl
    rw [integral_congr_ae hae]
    have h0 := hinner0 k
    rw [L2.inner_def] at h0
    have hae2 : (fun x ↦ ⟪(euclidTimeFreqShiftLp t (zLatticeVec k) (hg.toLp g) :
        EuclideanSpace ℝ (Fin d) → ℂ) x, (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ (t +ᵥ unitCubeIco d).indicator
          (fun y ↦ star (expBasisFun (zLatticeVec k) y) * f y) x := by
      filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp t (zLatticeVec k) hg] with x hx
      rw [hx, RCLike.inner_apply, euclidTimeFreqShiftFun_apply]
      by_cases hxm : x - t ∈ unitCubeIco d
      · have hxv : x ∈ t +ᵥ unitCubeIco d := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hxm
        rw [Set.indicator_of_mem hxv, Set.indicator_of_mem hxm, mul_one, ← expBasisFun_eq_exp,
          mul_comm]; rfl
      · have hxv : x ∉ t +ᵥ unitCubeIco d := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hxm
        rw [Set.indicator_of_notMem hxv, Set.indicator_of_notMem hxm, mul_zero, map_zero,
          mul_zero]
    rw [integral_congr_ae hae2, integral_indicator ((measurableSet_unitCubeIco d).const_vadd t),
      setIntegral_vadd_unitCubeIco] at h0
    have hfac : (∫ u in unitCubeIco d, star (expBasisFun (zLatticeVec k) (t + u)) * f (t + u)) =
        star (expBasisFun (zLatticeVec k) t) *
          ∫ u in unitCubeIco d, star (expBasisFun (zLatticeVec k) u) * f (t + u) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [expBasisFun_add_right, star_mul, mul_comm (star (expBasisFun _ u)), mul_assoc]
    rw [hfac, mul_eq_zero, star_eq_zero] at h0
    exact h0.resolve_left (expBasisFun_ne_zero _ _)
  have hft0 : ft = 0 := (unitCubeIcoExpHilbertBasis d).repr.injective (by
    ext k; rw [HilbertBasis.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
      hft_orth k])
  have hsq : ∫ u in unitCubeIco d, ‖f (t + u)‖ ^ 2 ∂volume = 0 := by
    have hae0 : (fun u ↦ f (t + u)) =ᵐ[volume.restrict (unitCubeIco d)] 0 :=
      hft_mem.coeFn_toLp.symm.trans (by
        change (ft : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (unitCubeIco d)] 0
        rw [hft0]; exact Lp.coeFn_zero _ _ _)
    exact integral_eq_zero_of_ae (hae0.mono fun u hu ↦ by simp [hu])
  rw [setIntegral_vadd_unitCubeIco]; exact hsq

private lemma isGaborOrthonormalBasis_indicator_unitCubeIco_of_partition
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : T.Countable)
    (hpart : ∀ x : EuclideanSpace ℝ (Fin d), ∃! t, t ∈ T ∧ x - t ∈ unitCubeIco d) :
    IsGaborOrthonormalBasis (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))
      T (Set.range (zLatticeVec (d := d))) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))
  have hg : MemLp g 2 volume := memLp_indicator_unitCubeIco d
  rw [isGaborOrthonormalBasis_iff]
  refine ⟨hg, isGaborOrthonormalBasisLp_iff.mpr
    ⟨orthonormal_gaborSetSystemLp_indicator_unitCubeIco_of_partition hpart hg, ?_⟩⟩
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro f hf
  have hinner0 : ∀ (t : EuclideanSpace ℝ (Fin d)) (_ : t ∈ T) (k : Fin d → ℤ),
      ⟪euclidTimeFreqShiftLp t (zLatticeVec k) (hg.toLp g), f⟫_ℂ = 0 := fun t ht k ↦ by
    have hmem : euclidTimeFreqShiftLp t (zLatticeVec k) (hg.toLp g) ∈
        (Submodule.span ℂ (Set.range (gaborSetSystemLp (hg.toLp g) T
          (Set.range (zLatticeVec (d := d)))))).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨(⟨t, ht⟩, ⟨zLatticeVec k, k, rfl⟩), gaborSetSystemLp_apply _ _ _ _⟩)
    exact Submodule.inner_right_of_mem_orthogonal hmem hf
  have htile0 : ∀ t ∈ T, ∫ x in t +ᵥ unitCubeIco d, ‖f x‖ ^ 2 ∂volume = 0 := fun t ht ↦
    setIntegral_norm_sq_eq_zero_of_orthogonal_unitCubeIco hg t (hinner0 t ht)
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ↥T ↦ t.val +ᵥ unitCubeIco d) := by
    intro t₁ t₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hx1 hx2
    exact hne (Subtype.ext ((hpart x).unique ⟨t₁.property, hx1⟩ ⟨t₂.property, hx2⟩))
  have hcov : (⋃ t : ↥T, t.val +ᵥ unitCubeIco d) = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨t, ⟨ht, hxt⟩, _⟩ := hpart x
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hxt⟩
  have : Countable ↥T := hT.to_subtype
  have hsum := hasSum_integral_iUnion (fun t : ↥T ↦ (measurableSet_unitCubeIco d).const_vadd t.val)
    hdisj (Lp.memLp f).norm.integrable_sq.integrableOn
  rw [hcov, Measure.restrict_univ] at hsum
  have hzero : ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 ∂volume = 0 := by
    have hz : HasSum (fun t : ↥T ↦ ∫ x in t.val +ᵥ unitCubeIco d, ‖f x‖ ^ 2 ∂volume) 0 := by
      simpa only [fun t : ↥T ↦ htile0 t.val t.property] using hasSum_zero
    exact hsum.unique hz
  have hnorm : ‖f‖ ^ 2 = 0 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    have h2 : ‖f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 ∂volume := by
      simpa only [inner_self_eq_norm_sq] using h
    rw [h2, hzero]
  rw [Submodule.mem_bot]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Positive witness: `1_{unitCubeIco d}` with `T = S = ℤ^d` forms a multidimensional Gabor
orthonormal basis of `L²(ℝᵈ, ℂ)`. -/
theorem isGaborOrthonormalBasis_indicator_unitCubeIco (d : ℕ) :
    IsGaborOrthonormalBasis (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))
      (Set.range (zLatticeVec (d := d))) (Set.range (zLatticeVec (d := d))) := by
  refine isGaborOrthonormalBasis_indicator_unitCubeIco_of_partition (Set.countable_range _)
    fun x ↦ ⟨zLatticeVec (fun i ↦ ⌊x i⌋), ⟨⟨_, rfl⟩, fun i ↦ ?_⟩, ?_⟩
  · simp only [PiLp.sub_apply, zLatticeVec_apply, Set.mem_Ico]
    exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    congr 1; ext i
    have hki := hk i
    simp only [PiLp.sub_apply, zLatticeVec_apply, Set.mem_Ico] at hki
    exact (Int.floor_eq_iff.mpr ⟨by linarith [hki.1], by linarith [hki.2]⟩).symm

/-- Negative witness (`d ≥ 1`): `1_{unitCubeIco d}` with `T = 2 • ℤ^d` and `S = ℤ^d` is not a
Gabor orthonormal basis of `L²(ℝᵈ, ℂ)`. -/
theorem not_isGaborOrthonormalBasis_indicator_unitCubeIco_two_smul (d : ℕ) [NeZero d] :
    ¬ IsGaborOrthonormalBasis (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))
      ((2 : ℝ) • Set.range (zLatticeVec (d := d))) (Set.range (zLatticeVec (d := d))) := by
  intro hbasis
  obtain ⟨hg, hlp⟩ := isGaborOrthonormalBasis_iff.mp hbasis
  obtain ⟨_, hspan⟩ := isGaborOrthonormalBasisLp_iff.mp hlp
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp 2 ((measurableSet_unitCubeIco d).const_vadd e0)
      (by rw [measure_vadd, volume_unitCubeIco]; exact ENNReal.one_ne_top) (1 : ℂ)
  have hf_orth_span : ∀ v ∈ Submodule.span ℂ (Set.range (gaborSetSystemLp (hg.toLp
      (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))))
      ((2 : ℝ) • Set.range (zLatticeVec (d := d)))
      (Set.range (zLatticeVec (d := d))))), ⟪v, f⟫_ℂ = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hv
    rintro _ ⟨⟨⟨_, _, ⟨k, rfl⟩, rfl⟩, ⟨s, _⟩⟩, rfl⟩
    rw [gaborSetSystemLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp ((2 : ℝ) • zLatticeVec k) s hg,
      indicatorConstLp_coeFn (p := 2) (hs := (measurableSet_unitCubeIco d).const_vadd e0)
        (hμs := by rw [measure_vadd, volume_unitCubeIco]; exact ENNReal.one_ne_top)
        (c := (1 : ℂ))] with x hx hf'
    rw [hx, show (f : EuclideanSpace ℝ (Fin d) → ℂ) x =
      (e0 +ᵥ unitCubeIco d).indicator (fun _ ↦ (1 : ℂ)) x from hf',
      RCLike.inner_apply, euclidTimeFreqShiftFun_apply]
    by_cases hx1 : x - e0 ∈ unitCubeIco d
    · have hx2 : x - (2 : ℝ) • zLatticeVec k ∉ unitCubeIco d := fun hx2 ↦ by
        have h1 := hx1 ⟨0, NeZero.pos d⟩
        have h2 := hx2 ⟨0, NeZero.pos d⟩
        have he0 : e0 ⟨0, NeZero.pos d⟩ = 1 := by simp [e0]
        simp only [PiLp.sub_apply, he0, PiLp.smul_apply, smul_eq_mul, zLatticeVec_apply,
          Set.mem_Ico] at h1 h2
        have hk0 : (0 : ℤ) < k ⟨0, NeZero.pos d⟩ := by
          exact_mod_cast (show (0 : ℝ) < (k ⟨0, NeZero.pos d⟩ : ℝ) by linarith)
        have hk1 : k ⟨0, NeZero.pos d⟩ < 1 := by
          exact_mod_cast (show (k ⟨0, NeZero.pos d⟩ : ℝ) < 1 by linarith)
        omega
      rw [Set.indicator_of_notMem hx2, mul_zero, map_zero, mul_zero]; rfl
    · have hxv : x ∉ e0 +ᵥ unitCubeIco d := by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx1
      rw [Set.indicator_of_notMem hxv, zero_mul]; rfl
  have hf0 : ⟪f, f⟫_ℂ = 0 := by
    have hclosed : IsClosed {v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) |
        ⟪v, f⟫_ℂ = 0} :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    have hsub : (Submodule.span ℂ (Set.range (gaborSetSystemLp (hg.toLp
        (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ))))
        ((2 : ℝ) • Set.range (zLatticeVec (d := d)))
        (Set.range (zLatticeVec (d := d)))))).topologicalClosure ≤
        ({v | ⟪v, f⟫_ℂ = 0} : Set _) :=
      hclosed.closure_subset_iff.mpr hf_orth_span
    exact hsub (by rw [hspan]; trivial)
  have hnorm : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, measure_vadd]
  have hfzero : f = 0 := inner_self_eq_zero.mp hf0
  rw [hfzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The 2D non-periodic sheared translation set `[LW03, Example 3.1]`:
`T = {(m + 1/2, 0) : m ∈ ℤ} ∪ {(m, n) : m ∈ ℤ, n ∈ ℤ \ {0}}`. -/
def shearTranslationSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m n : ℤ, x 0 = (m : ℝ) + (if n = 0 then (1 / 2 : ℝ) else 0) ∧ x 1 = (n : ℝ)}

theorem shearTranslationSet_def :
    shearTranslationSet =
      {x : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, x 0 = (m : ℝ) + (if n = 0 then (1 / 2 : ℝ) else 0) ∧ x 1 = (n : ℝ)} := by rfl

@[simp, grind =] theorem mem_shearTranslationSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shearTranslationSet ↔
      ∃ m n : ℤ, x 0 = (m : ℝ) + (if n = 0 then (1 / 2 : ℝ) else 0) ∧ x 1 = (n : ℝ) := by rfl

/-- 2D non-periodic shear witness `[LW03, Example 3.1]`: the compactly supported box window
`1_{unitCubeIco 2}` with `T = shearTranslationSet` and `S = ℤ²` forms a Gabor orthonormal basis
of `L²(ℝ², ℂ)`. -/
theorem isGaborOrthonormalBasis_indicator_unitCubeIco_shear :
    IsGaborOrthonormalBasis (Set.indicator (unitCubeIco 2) (fun _ ↦ (1 : ℂ)))
      shearTranslationSet (Set.range (zLatticeVec (d := 2))) := by
  have hcnt : shearTranslationSet.Countable := by
    have hsub : shearTranslationSet ⊆ Set.range fun mn : ℤ × ℤ ↦
        WithLp.toLp 2 ![((mn.1 : ℝ) + if mn.2 = 0 then (1 / 2 : ℝ) else 0), (mn.2 : ℝ)] := by
      rintro x ⟨m, n, h0, h1⟩
      refine ⟨(m, n), ?_⟩
      ext i; fin_cases i
      · simpa using h0.symm
      · simpa using h1.symm
    exact (Set.countable_range _).mono hsub
  refine isGaborOrthonormalBasis_indicator_unitCubeIco_of_partition hcnt fun x ↦ ?_
  let n : ℤ := ⌊x 1⌋
  let shift : ℝ := if n = 0 then (1 / 2 : ℝ) else 0
  let m : ℤ := ⌊x 0 - shift⌋
  let t₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((m : ℝ) + shift), (n : ℝ)]
  refine ⟨t₀, ⟨⟨m, n, rfl, rfl⟩, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · simp only [PiLp.sub_apply, t₀, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (x 0 - shift)],
        by linarith [Int.lt_floor_add_one (x 0 - shift)]⟩
    · simp only [PiLp.sub_apply, t₀, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (x 1)], by linarith [Int.lt_floor_add_one (x 1)]⟩
  · rintro t ⟨⟨m', n', ht0, ht1⟩, hxt⟩
    have h1 := hxt 1
    simp only [PiLp.sub_apply, ht1, Set.mem_Ico] at h1
    have hn : n' = n := (Int.floor_eq_iff.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩).symm
    subst hn
    have h0 := hxt 0
    simp only [PiLp.sub_apply, ht0, Set.mem_Ico] at h0
    have hm : m' = m := (Int.floor_eq_iff.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩).symm
    subst hm
    ext i; fin_cases i
    · simpa [t₀, shift] using ht0
    · simpa [t₀] using ht1

/-- Every period vector `p` preserving `shearTranslationSet` under translation has `p 1 = 0`. -/
theorem period_snd_eq_zero_of_vadd_shearTranslationSet {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p +ᵥ shearTranslationSet = shearTranslationSet) : p 1 = 0 := by
  have hx0 : WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∈ shearTranslationSet :=
    ⟨0, 0, by simp, by simp⟩
  have hpx0 : p + WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∈ shearTranslationSet := by
    rw [← hp]; exact Set.vadd_mem_vadd_set hx0
  obtain ⟨m₁, n₁, hm₁, hn₁⟩ := hpx0
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hm₁ hn₁
  by_contra hp1
  have hn1_ne : n₁ ≠ 0 := fun h0 ↦ hp1 (by rw [hn₁, h0, Int.cast_zero])
  simp only [hn1_ne, ↓reduceIte, add_zero] at hm₁
  let k : ℤ := max n₁ (-n₁) + 1
  have hk_ne : k ≠ 0 := by omega
  have hxk : WithLp.toLp 2 ![(0 : ℝ), (k : ℝ)] ∈ shearTranslationSet :=
    ⟨0, k, by simp [hk_ne], by simp⟩
  have hpxk : p + WithLp.toLp 2 ![(0 : ℝ), (k : ℝ)] ∈ shearTranslationSet := by
    rw [← hp]; exact Set.vadd_mem_vadd_set hxk
  obtain ⟨m₂, n₂, hm₂, hn₂⟩ := hpxk
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hm₂ hn₂
  have hn2_eq : n₂ = n₁ + k := by
    exact_mod_cast (show (n₂ : ℝ) = ((n₁ + k : ℤ) : ℝ) by push_cast; linarith)
  have hn2_ne : n₂ ≠ 0 := by omega
  simp only [hn2_ne, ↓reduceIte, add_zero] at hm₂
  have hhalf : ((2 * (m₁ - m₂) : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
  have hint : 2 * (m₁ - m₂) = 1 := by exact_mod_cast hhalf
  omega

/-- `shearTranslationSet` is not lattice-periodic: the real linear span of its period vectors is
a proper subspace of `ℝ²`. -/
theorem span_periods_shearTranslationSet_ne_top :
    Submodule.span ℝ {p : EuclideanSpace ℝ (Fin 2) |
      p +ᵥ shearTranslationSet = shearTranslationSet} ≠ ⊤ := by
  intro htop
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {v | v 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a 1 = 0 at ha; change b 1 = 0 at hb; change (a + b) 1 = 0; simp [ha, hb]
      smul_mem' := fun c {a} ha ↦ by
        change a 1 = 0 at ha; change (c • a) 1 = 0; simp [ha] }
  have hle : Submodule.span ℝ {p : EuclideanSpace ℝ (Fin 2) |
      p +ᵥ shearTranslationSet = shearTranslationSet} ≤ H :=
    Submodule.span_le.mpr fun p hp ↦ period_snd_eq_zero_of_vadd_shearTranslationSet hp
  have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ H := hle (by rw [htop]; trivial)
  change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 at h1
  simp at h1

end Gabor
