module

public import PaperLib.Geometry.Integral.FavardLength
public import PaperLib.Geometry.Integral.KinematicMeasure

import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Buffon's Needle Kinematic Identity and Disk Conditional Hitting Probabilities

This module bridges the rigid-motion-invariant kinematic measure `OrientedLine.kinematicMeasure` on
the planar oriented-line space $\mathcal{L}(\mathbb{R}^2)$
(`OrientedLine (EuclideanSpace ℝ (Fin 2))`) with planar directional projections and Favard length
(`favardLengthENNReal`, `favardLength`):

- Planar needle oriented lines `needleOrientedLine` and the oriented-line hitting locus
  `planarLineHitSet` for subsets $E \subseteq \mathbb{C}$, fundamental-domain membership, orthogonal
  basepoint and carrier formulas, and nontrivial hitting and non-hitting witnesses on the unit disk.
- Exact pushforward identification of restricted Lebesgue measure $\lambda_1|_{(0, 2\pi]}$ under
  $\theta \mapsto (\cos\theta, \sin\theta)$ with the unit-circle surface measure
  `(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere`.
- Closedness of `planarLineHitSet K` for compact $K \subseteq \mathbb{C}$, Borel measurability for
  $\sigma$-compact $E \subseteq \mathbb{C}$, and **Buffon's needle kinematic identity**
  $\mu_{\mathrm{kin}}(\mathcal{H}(E)) = 2\pi\,\mathrm{Fav}_\infty(E)$ (together with its real-valued
  counterpart).
- Explicit kinematic measure of closed disks $\overline{B}(c, r)$ and the conditioned probability
  measure `diskHitCondMeasure` ($r > 0$), proving that a uniform kinematic line meeting
  $\overline{B}(c, r)$ hits a $\sigma$-compact subset $E \subseteq \overline{B}(c, r)$ with
  probability $\mathrm{Fav}(E) / (2 r)$ (and $\mathrm{Fav}(E) / 2$ on the closed unit disk).

## Main declarations

- `needleOrientedLine`, `planarLineHitSet`: planar needle oriented lines and oriented-line hitting
  loci in `OrientedLine (EuclideanSpace ℝ (Fin 2))`.
- `map_polarUnitVec_restrict_Ioc_eq_toSphere`: angular pushforward formula identifying
  `(volume.restrict (Set.Ioc 0 (2 * Real.pi))).map` with unit-circle surface measure.
- `needleOrientedLine_mem_kinematicFundDomain`, `orthBase_needleOrientedLine`,
  `carrier_needleOrientedLine`, `needleOrientedLine_mem_planarLineHitSet_iff`: geometric bridge
  between `needleOrientedLine` and `orthNeedleLine`.
- `isClosed_planarLineHitSet_of_isCompact`, `measurableSet_planarLineHitSet_of_isSigmaCompact`,
  `kinematicMeasure_planarLineHitSet`, `kinematicMeasure_real_planarLineHitSet`: incidence
  measurability and Buffon's needle kinematic identity.
- `kinematicMeasure_planarLineHitSet_closedBall`, `diskHitCondMeasure`, `diskHitCondMeasure_apply`,
  `isProbabilityMeasure_diskHitCondMeasure`, `diskHitCondMeasure_planarLineHitSet`,
  `diskHitCondMeasure_real_planarLineHitSet`, `diskHitCondMeasure_unitDisk_planarLineHitSet`,
  `diskHitCondMeasure_real_unitDisk_planarLineHitSet`: closed-disk kinematic measure and conditional
  hitting probability formulas.

## References

* Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram, *Fine Grained Analysis and Optimization
  of Large Scale Automotive Radar Networks*, arXiv:2412.00441 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

section NeedleLinesAndHitSets

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Planar needle oriented line $\ell_{\mathrm{needle}}(\theta, t) =
(\omega^\perp(\theta),\, t\,\omega(\theta))$ in `OrientedLine (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def needleOrientedLine (θ t : ℝ) : OrientedLine (EuclideanSpace ℝ (Fin 2)) :=
  (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩, t • polarUnitVec θ)

/-- Explicit pair formula for `needleOrientedLine`. -/
lemma needleOrientedLine_def (θ t : ℝ) :
    needleOrientedLine θ t = (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩, t • polarUnitVec θ) :=
  rfl

/-- Unit direction vector of `needleOrientedLine θ t`. -/
@[simp, grind =] theorem dir_needleOrientedLine (θ t : ℝ) :
    (needleOrientedLine θ t).dir = ⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩ := rfl

/-- Basepoint representative of `needleOrientedLine θ t`. -/
@[simp, grind =] theorem base_needleOrientedLine (θ t : ℝ) :
    (needleOrientedLine θ t).base = t • polarUnitVec θ := rfl

/-- Oriented-line hitting locus $\mathcal{H}(E) = \{\ell \in \mathcal{L}(\mathbb{R}^2) \mid
|\ell| \cap \Phi(E) \neq \emptyset\}$ of a planar subset $E \subseteq \mathbb{C}$. -/
def planarLineHitSet (E : Set ℂ) : Set (OrientedLine (EuclideanSpace ℝ (Fin 2))) :=
  {ℓ | (ℓ.carrier ∩ (complexEuclideanEquiv '' E)).Nonempty}

/-- Explicit set-builder formula for `planarLineHitSet`. -/
lemma planarLineHitSet_def (E : Set ℂ) :
    planarLineHitSet E = {ℓ | (ℓ.carrier ∩ (complexEuclideanEquiv '' E)).Nonempty} := rfl

/-- Membership characterization for `planarLineHitSet`. -/
@[simp, grind =]
theorem mem_planarLineHitSet_iff {E : Set ℂ} {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ planarLineHitSet E ↔ (ℓ.carrier ∩ (complexEuclideanEquiv '' E)).Nonempty := Iff.rfl

/-- `planarLineHitSet` is monotone under subset inclusion. -/
theorem planarLineHitSet_mono {A B : Set ℂ} (hAB : A ⊆ B) :
    planarLineHitSet A ⊆ planarLineHitSet B :=
  fun _ hℓ ↦ hℓ.mono (Set.inter_subset_inter_right _ (Set.image_mono hAB))

/-- The hitting locus of the empty set is empty. -/
@[simp, grind =] theorem planarLineHitSet_empty : planarLineHitSet ∅ = ∅ := by ext ℓ; simp

/-- `planarLineHitSet` commutes with arbitrary indexed unions. -/
theorem planarLineHitSet_iUnion {ι : Type*} (E : ι → Set ℂ) :
    planarLineHitSet (⋃ i : ι, E i) = ⋃ i : ι, planarLineHitSet (E i) := by
  ext ℓ
  simp only [mem_planarLineHitSet_iff, Set.image_iUnion, Set.inter_iUnion, Set.nonempty_iUnion,
    Set.mem_iUnion]

/-- Every `needleOrientedLine θ t` lies in `OrientedLine.kinematicFundDomain`. -/
theorem needleOrientedLine_mem_kinematicFundDomain (θ t : ℝ) :
    needleOrientedLine θ t ∈ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2)) := by
  rw [OrientedLine.mem_kinematicFundDomain_iff, dir_needleOrientedLine, base_needleOrientedLine,
    inner_smul_right, inner_polarOrthVec_polarUnitVec, mul_zero]
  exact ⟨le_rfl, zero_lt_one⟩

/-- Orthogonal basepoint of `needleOrientedLine θ t` equals $t\,\omega(\theta)$. -/
@[simp, grind =] theorem orthBase_needleOrientedLine (θ t : ℝ) :
    (needleOrientedLine θ t).orthBase = t • polarUnitVec θ := by
  rw [OrientedLine.orthBase_def, dir_needleOrientedLine, base_needleOrientedLine,
    inner_smul_right, inner_polarOrthVec_polarUnitVec, mul_zero, zero_smul, sub_zero]

/-- Geometric carrier of `needleOrientedLine θ t` equals the Euclidean image of
`orthNeedleLine θ t`. -/
theorem carrier_needleOrientedLine (θ t : ℝ) :
    (needleOrientedLine θ t).carrier = complexEuclideanEquiv '' orthNeedleLine θ t := by
  ext x
  rw [OrientedLine.mem_carrier_iff, orthBase_needleOrientedLine, dir_needleOrientedLine,
    orthNeedleLine_eq_range]
  change (∃ s : ℝ, x = t • polarUnitVec θ + s • polarOrthVec θ) ↔
    x ∈ complexEuclideanEquiv '' Set.range fun s : ℝ ↦
      (t : ℂ) * Complex.exp (θ * Complex.I) + (s : ℂ) * (Complex.I * Complex.exp (θ * Complex.I))
  rw [← Set.image_univ, ← Set.image_comp]
  simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
  have hmap : ∀ s : ℝ, complexEuclideanEquiv
      ((t : ℂ) * Complex.exp (θ * Complex.I) +
        (s : ℂ) * (Complex.I * Complex.exp (θ * Complex.I))) =
      t • polarUnitVec θ + s • polarOrthVec θ := fun s ↦ by
    rw [← unitDir_def, ← Complex.real_smul, ← Complex.real_smul, map_add, map_smul, map_smul,
      complexEuclideanEquiv_unitDir, complexEuclideanEquiv_I_mul_unitDir]
  simp_rw [hmap, eq_comm]

/-- `needleOrientedLine θ t` belongs to `planarLineHitSet E` iff `orthNeedleLine θ t` meets $E$. -/
theorem needleOrientedLine_mem_planarLineHitSet_iff {E : Set ℂ} {θ t : ℝ} :
    needleOrientedLine θ t ∈ planarLineHitSet E ↔ (orthNeedleLine θ t ∩ E).Nonempty := by
  rw [mem_planarLineHitSet_iff, carrier_needleOrientedLine,
    ← Set.image_inter complexEuclideanEquiv.injective, Set.image_nonempty]

/-- Positive hitting witness: $\ell_{\mathrm{needle}}(0, 0) \in \mathcal{H}(\overline{B}(0, 1))$. -/
theorem needleOrientedLine_zero_zero_mem_planarLineHitSet_closedBall :
    needleOrientedLine 0 0 ∈ planarLineHitSet (Metric.closedBall (0 : ℂ) 1) := by
  rw [needleOrientedLine_mem_planarLineHitSet_iff]
  exact ⟨0, zero_mem_orthNeedleLine_zero_zero, Metric.mem_closedBall_self zero_le_one⟩

/-- Negative hitting witness:
$\ell_{\mathrm{needle}}(0, 2) \notin \mathcal{H}(\overline{B}(0, 1))$. -/
theorem needleOrientedLine_zero_two_notMem_planarLineHitSet_closedBall :
    needleOrientedLine 0 2 ∉ planarLineHitSet (Metric.closedBall (0 : ℂ) 1) := by
  rw [needleOrientedLine_mem_planarLineHitSet_iff]
  rintro ⟨z, hzL, hzB⟩
  rw [mem_orthNeedleLine_iff, lineProjCoord_zero] at hzL
  rw [Metric.mem_closedBall, dist_zero_right] at hzB
  have hle : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  rw [hzL, abs_of_nonneg (by positivity)] at hle
  linarith

/-- Nontrivial separation witness on `OrientedLine (EuclideanSpace ℝ (Fin 2))` for
`planarLineHitSet (Metric.closedBall 0 1)`. -/
theorem exists_mem_and_notMem_planarLineHitSet_closedBall :
    (∃ ℓ, ℓ ∈ planarLineHitSet (Metric.closedBall (0 : ℂ) 1)) ∧
      (∃ ℓ, ℓ ∉ planarLineHitSet (Metric.closedBall (0 : ℂ) 1)) :=
  ⟨⟨needleOrientedLine 0 0, needleOrientedLine_zero_zero_mem_planarLineHitSet_closedBall⟩,
    ⟨needleOrientedLine 0 2, needleOrientedLine_zero_two_notMem_planarLineHitSet_closedBall⟩⟩

end NeedleLinesAndHitSets

section KinematicIdentity

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Positivity fact $0 < 2\pi$ for the period of `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The angular parameterization $\theta \mapsto (\cos\theta, \sin\theta)$ pushes restricted
Lebesgue measure $\lambda_1|_{(0, 2\pi]}$ forward to the unit-circle surface measure
`(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere`. -/
theorem map_polarUnitVec_restrict_Ioc_eq_toSphere :
    (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map
      (fun θ : ℝ ↦
        (⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  have hfun : (fun θ : ℝ ↦
      (⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      TauCeti.circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    funext fun θ ↦ Subtype.ext (polarUnitVec_eq_circleSphereHomeomorph θ)
  have hσ_univ :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]; simp
  rw [hfun, ← Measure.map_map TauCeti.circleSphereHomeomorph.continuous.measurable
    AddCircle.measurable_mk', show Set.Ioc 0 (2 * Real.pi) = Set.Ioc 0 (0 + 2 * Real.pi) by
      rw [zero_add], (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq,
    AddCircle.volume_eq_smul_haarAddCircle,
    Measure.map_smul _ TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable,
    TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    TauCeti.Probability.uniformSphereMeasure_def, hσ_univ, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- For compact $K \subseteq \mathbb{C}$, `planarLineHitSet K` is closed in
`OrientedLine (EuclideanSpace ℝ (Fin 2))`. -/
theorem isClosed_planarLineHitSet_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    IsClosed (planarLineHitSet K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L2 := EuclideanSpace ℝ (Fin 2)
  have hcont_orth : Continuous (fun ℓ : OrientedLine L2 ↦ ℓ.orthBase) := by
    rw [funext OrientedLine.orthBase_def]
    exact continuous_snd.sub
      (Continuous.smul
        (Continuous.inner (𝕜 := ℝ) (continuous_subtypeVal.comp continuous_fst) continuous_snd)
        (continuous_subtypeVal.comp continuous_fst))
  let C : Set (OrientedLine L2 × K) :=
    {p | OrientedLine.orthBase (p.1.dir, complexEuclideanEquiv p.2.val) = p.1.orthBase}
  have hC_closed : IsClosed C :=
    isClosed_eq
      (hcont_orth.comp ((continuous_fst.comp continuous_fst).prodMk
        (complexEuclideanEquiv.continuous.comp (continuous_subtypeVal.comp continuous_snd))))
      (hcont_orth.comp continuous_fst)
  have heq : planarLineHitSet K = Prod.fst '' C := by
    ext ℓ; constructor
    · rintro ⟨_, hx_car, z, hzK, rfl⟩
      exact ⟨(ℓ, ⟨z, hzK⟩), (OrientedLine.mem_carrier_iff_orthBase_mk_eq ℓ).mp hx_car, rfl⟩
    · rintro ⟨⟨ℓ', ⟨z, hzK⟩⟩, horth, rfl⟩
      exact ⟨complexEuclideanEquiv z,
        (OrientedLine.mem_carrier_iff_orthBase_mk_eq ℓ').mpr horth, z, hzK, rfl⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace C hC_closed

/-- For compact $K \subseteq \mathbb{C}$, `planarLineHitSet K` is Borel measurable. -/
theorem measurableSet_planarLineHitSet_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet (planarLineHitSet K) :=
  (isClosed_planarLineHitSet_of_isCompact hK).measurableSet

/-- For $\sigma$-compact $E \subseteq \mathbb{C}$, `planarLineHitSet E` is Borel measurable in
`OrientedLine (EuclideanSpace ℝ (Fin 2))`. -/
theorem measurableSet_planarLineHitSet_of_isSigmaCompact {E : Set ℂ} (hE : IsSigmaCompact E) :
    MeasurableSet (planarLineHitSet E) := by
  obtain ⟨K, hK, rfl⟩ := hE
  rw [planarLineHitSet_iUnion]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_planarLineHitSet_of_isCompact (hK n)

private noncomputable def polarFrameMeasurableEquiv (θ : ℝ) :
    ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  Complex.measurableEquivRealProd.symm.trans
    ((unitDirLinearIsometryEquiv θ).toMeasurableEquiv.trans
      complexEuclideanEquiv.toMeasurableEquiv)

private lemma polarFrameMeasurableEquiv_apply (θ : ℝ) (p : ℝ × ℝ) :
    polarFrameMeasurableEquiv θ p = p.1 • polarUnitVec θ + p.2 • polarOrthVec θ := by
  change complexEuclideanEquiv (unitDirLinearIsometryEquiv θ
    (Complex.measurableEquivRealProd.symm p)) = _
  have hsymm : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsymm, unitDirLinearIsometryEquiv_apply, mul_add,
    show unitDir θ * (p.1 : ℂ) = p.1 • unitDir θ by rw [Complex.real_smul, mul_comm],
    show unitDir θ * ((p.2 : ℂ) * Complex.I) = p.2 • (Complex.I * unitDir θ) by
      rw [Complex.real_smul]; ring,
    map_add, map_smul, map_smul, complexEuclideanEquiv_unitDir, complexEuclideanEquiv_I_mul_unitDir]

private lemma measurePreserving_polarFrameMeasurableEquiv (θ : ℝ) :
    MeasurePreserving (polarFrameMeasurableEquiv θ) (volume.prod volume) volume :=
  Complex.volume_preserving_equiv_real_prod.symm.trans
    ((unitDirLinearIsometryEquiv θ).measurePreserving.trans measurePreserving_complexEuclideanEquiv)

private lemma volume_fiber_planarLineHitSet_inter_fundDomain (E : Set ℂ) (φ : ℝ) :
    volume (Prod.mk (⟨polarUnitVec φ, polarUnitVec_mem_sphere φ⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ⁻¹'
      (planarLineHitSet E ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2)))) =
      volume (lineProjCoord (φ - Real.pi / 2) '' E) := by
  set θ : ℝ := φ - Real.pi / 2
  have hφ : φ = θ + Real.pi / 2 := by dsimp [θ]; ring
  have hu : (⟨polarUnitVec φ, polarUnitVec_mem_sphere φ⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩ :=
    Subtype.ext (by change polarUnitVec φ = polarOrthVec θ; rw [hφ, polarOrthVec_eq_polarUnitVec])
  rw [hu, ← (measurePreserving_polarFrameMeasurableEquiv θ).measure_preimage_emb
    (polarFrameMeasurableEquiv θ).measurableEmbedding]
  have hpre : polarFrameMeasurableEquiv θ ⁻¹'
      (Prod.mk (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ⁻¹'
        (planarLineHitSet E ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2)))) =
      (lineProjCoord θ '' E) ×ˢ Set.Ico (0 : ℝ) 1 := by
    ext ⟨t, s⟩
    simp only [Set.mem_preimage, polarFrameMeasurableEquiv_apply, Set.mem_inter_iff,
      mem_planarLineHitSet_iff, OrientedLine.mem_kinematicFundDomain_iff,
      OrientedLine.dir_mk, OrientedLine.base_mk, Set.mem_prod]
    have hcar : OrientedLine.carrier
        (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩,
          t • polarUnitVec θ + s • polarOrthVec θ) =
        (needleOrientedLine θ t).carrier := by
      simpa only [needleOrientedLine_def] using
        OrientedLine.carrier_add_smul_dir
          ⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩ (t • polarUnitVec θ) s
    have hin : ⟪polarOrthVec θ, t • polarUnitVec θ + s • polarOrthVec θ⟫ = s := by
      have horth_self : ⟪polarOrthVec θ, polarOrthVec θ⟫ = 1 :=
        OrientedLine.inner_dir_self (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩, 0)
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        inner_polarOrthVec_polarUnitVec, horth_self, mul_zero, mul_one, zero_add]
    rw [hcar, ← mem_planarLineHitSet_iff, needleOrientedLine_mem_planarLineHitSet_iff, hin]
    exact and_congr_left' (by rw [← setOf_orthNeedleLine_inter_nonempty]; rfl)
  rw [hpre, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **Buffon's needle kinematic identity** (extended-real form): for every $\sigma$-compact subset
$E \subseteq \mathbb{C}$,
$\mu_{\mathrm{kin}}(\mathcal{H}(E)) = 2\pi\,\mathrm{Fav}_\infty(E)$. -/
theorem kinematicMeasure_planarLineHitSet {E : Set ℂ} (hE : IsSigmaCompact E) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2)) (planarLineHitSet E) =
      ENNReal.ofReal (2 * Real.pi) * favardLengthENNReal E := by
  let L2 := EuclideanSpace ℝ (Fin 2)
  let S : Set (OrientedLine L2) :=
    planarLineHitSet E ∩ OrientedLine.kinematicFundDomain L2
  have hS : MeasurableSet S :=
    (measurableSet_planarLineHitSet_of_isSigmaCompact hE).inter
      OrientedLine.measurableSet_kinematicFundDomain
  let ω : ℝ → Metric.sphere (0 : L2) 1 :=
    fun φ ↦ ⟨polarUnitVec φ, polarUnitVec_mem_sphere φ⟩
  have hω_meas : Measurable ω := (continuous_polarUnitVec.subtype_mk _).measurable
  rw [OrientedLine.kinematicMeasure_apply (measurableSet_planarLineHitSet_of_isSigmaCompact hE),
    Measure.prod_apply hS, ← map_polarUnitVec_restrict_Ioc_eq_toSphere,
    lintegral_map (measurable_measure_prodMk_left hS) hω_meas]
  dsimp only [ω, S, L2]
  simp_rw [volume_fiber_planarLineHitSet_inter_fundDomain E]
  have hshift : (∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
      volume (lineProjCoord (φ - Real.pi / 2) '' E)) =
      ∫⁻ θ in Set.Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi),
        volume (lineProjCoord θ '' E) := by
    simpa only [sub_eq_add_neg, Set.image_add_const_Ioc, zero_add, add_comm (2 * Real.pi)] using
      (measurePreserving_add_right volume (-(Real.pi / 2))).setLIntegral_comp_emb
        (measurableEmbedding_addRight _) (fun θ ↦ volume (lineProjCoord θ '' E))
        (Set.Ioc 0 (2 * Real.pi))
  have hsplit : Set.Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) =
      Set.Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi) ∪
        Set.Ioc (Real.pi / 2) (Real.pi / 2 + Real.pi) := by
    have hmid : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    have hend : -(Real.pi / 2) + 2 * Real.pi = Real.pi / 2 + Real.pi := by ring
    rw [hmid, hend]
    exact (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
  have hper : ∀ a : ℝ, (∫⁻ θ in Set.Ioc a (a + Real.pi), volume (lineProjCoord θ '' E)) =
      ENNReal.ofReal Real.pi * favardLengthENNReal E := fun a ↦ by
    rw [favardLengthENNReal_eq_lintegral_Ioc_add_pi E a, ← mul_assoc,
      ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one,
      one_mul]
  rw [hshift, hsplit,
    lintegral_union measurableSet_Ioc
      (Set.Ioc_disjoint_Ioc_of_le (by linarith [Real.pi_pos])),
    hper (-(Real.pi / 2)), hper (Real.pi / 2), ← two_mul, ← mul_assoc,
    show (2 : ℝ≥0∞) * ENNReal.ofReal Real.pi = ENNReal.ofReal (2 * Real.pi) by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]]

/-- **Buffon's needle kinematic identity** (real-valued form): for every $\sigma$-compact subset
$E \subseteq \mathbb{C}$,
$\mu_{\mathrm{kin}}^{\mathbb{R}}(\mathcal{H}(E)) = 2\pi\,\mathrm{Fav}(E)$. -/
theorem kinematicMeasure_real_planarLineHitSet {E : Set ℂ} (hE : IsSigmaCompact E) :
    (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))).real (planarLineHitSet E) =
      2 * Real.pi * favardLength E := by
  rw [measureReal_def, kinematicMeasure_planarLineHitSet hE, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← favardLength_def]

end KinematicIdentity

section DiskConditionalProbability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Kinematic measure of the hitting locus of a closed disk $\overline{B}(c, r) \subseteq
\mathbb{C}$ equals `ENNReal.ofReal (4 * Real.pi * r)`. -/
theorem kinematicMeasure_planarLineHitSet_closedBall (c : ℂ) (r : ℝ) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      (planarLineHitSet (Metric.closedBall c r)) = ENNReal.ofReal (4 * Real.pi * r) := by
  rw [kinematicMeasure_planarLineHitSet (isCompact_closedBall c r).isSigmaCompact,
    favardLengthENNReal_closedBall, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Kinematic measure of $\mathcal{H}(\overline{B}(c, r))$ in clamped $\max(4\pi r, 0)$ form. -/
theorem kinematicMeasure_planarLineHitSet_closedBall_eq_max (c : ℂ) (r : ℝ) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      (planarLineHitSet (Metric.closedBall c r)) = ENNReal.ofReal (max (4 * Real.pi * r) 0) := by
  simp [kinematicMeasure_planarLineHitSet_closedBall]

/-- Real-valued kinematic measure of $\mathcal{H}(\overline{B}(c, r))$ equals
$\max(4\pi r, 0)$. -/
theorem kinematicMeasure_real_planarLineHitSet_closedBall (c : ℂ) (r : ℝ) :
    (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))).real
      (planarLineHitSet (Metric.closedBall c r)) = max (4 * Real.pi * r) 0 := by
  rw [measureReal_def, kinematicMeasure_planarLineHitSet_closedBall_eq_max,
    ENNReal.toReal_ofReal (le_max_right _ _)]

/-- For $r \ge 0$, the real-valued kinematic measure of $\mathcal{H}(\overline{B}(c, r))$ equals
$4\pi r$. -/
theorem kinematicMeasure_real_planarLineHitSet_closedBall_of_nonneg (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))).real
      (planarLineHitSet (Metric.closedBall c r)) = 4 * Real.pi * r := by
  rw [kinematicMeasure_real_planarLineHitSet_closedBall, max_eq_left (by positivity)]

/-- The kinematic measure conditioned on hitting the closed disk $\overline{B}(c, r) \subseteq
\mathbb{C}$ via `ProbabilityTheory.cond`. -/
noncomputable def diskHitCondMeasure (c : ℂ) (r : ℝ) :
    Measure (OrientedLine (EuclideanSpace ℝ (Fin 2))) :=
  ProbabilityTheory.cond (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2)))
    (planarLineHitSet (Metric.closedBall c r))

/-- Explicit `ProbabilityTheory.cond` formula for `diskHitCondMeasure`. -/
lemma diskHitCondMeasure_def (c : ℂ) (r : ℝ) :
    diskHitCondMeasure c r =
      ProbabilityTheory.cond (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2)))
        (planarLineHitSet (Metric.closedBall c r)) := rfl

/-- Explicit evaluation of `diskHitCondMeasure c r` on any set `s`. -/
theorem diskHitCondMeasure_apply (c : ℂ) (r : ℝ)
    (s : Set (OrientedLine (EuclideanSpace ℝ (Fin 2)))) :
    diskHitCondMeasure c r s =
      OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
        (planarLineHitSet (Metric.closedBall c r) ∩ s) / ENNReal.ofReal (4 * Real.pi * r) := by
  rw [diskHitCondMeasure_def,
    ProbabilityTheory.cond_apply
      (measurableSet_planarLineHitSet_of_isCompact (isCompact_closedBall c r)),
    kinematicMeasure_planarLineHitSet_closedBall, ENNReal.div_eq_inv_mul]

/-- When $r > 0$, `diskHitCondMeasure c r` is a probability measure on
`OrientedLine (EuclideanSpace ℝ (Fin 2))`. -/
theorem isProbabilityMeasure_diskHitCondMeasure (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (diskHitCondMeasure c r) := by
  rw [diskHitCondMeasure_def]
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [kinematicMeasure_planarLineHitSet_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [kinematicMeasure_planarLineHitSet_closedBall]
    exact ENNReal.ofReal_ne_top

/-- **Buffon's needle conditional hitting probability on a closed disk** (extended-real form): for
$r > 0$ and any $\sigma$-compact subset $E \subseteq \overline{B}(c, r)$,
$\mathbb{P}_{c, r}(\mathcal{H}(E)) = \mathrm{Fav}_\infty(E) / (2 r)$. -/
theorem diskHitCondMeasure_planarLineHitSet {c : ℂ} {r : ℝ} (hr : 0 < r) {E : Set ℂ}
    (hE : IsSigmaCompact E) (hsub : E ⊆ Metric.closedBall c r) :
    diskHitCondMeasure c r (planarLineHitSet E) =
      favardLengthENNReal E / ENNReal.ofReal (2 * r) := by
  rw [diskHitCondMeasure_apply, Set.inter_eq_self_of_subset_right (planarLineHitSet_mono hsub),
    kinematicMeasure_planarLineHitSet hE,
    show ENNReal.ofReal (4 * Real.pi * r) = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * r) by
      rw [← ENNReal.ofReal_mul' (by positivity : 0 ≤ 2 * r)]; congr 1; ring,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top]

/-- **Buffon's needle conditional hitting probability on a closed disk** (real-valued form): for
$r > 0$ and any $\sigma$-compact subset $E \subseteq \overline{B}(c, r)$,
$\mathbb{P}_{c, r}^{\mathbb{R}}(\mathcal{H}(E)) = \mathrm{Fav}(E) / (2 r)$. -/
theorem diskHitCondMeasure_real_planarLineHitSet {c : ℂ} {r : ℝ} (hr : 0 < r) {E : Set ℂ}
    (hE : IsSigmaCompact E) (hsub : E ⊆ Metric.closedBall c r) :
    (diskHitCondMeasure c r).real (planarLineHitSet E) = favardLength E / (2 * r) := by
  rw [measureReal_def, diskHitCondMeasure_planarLineHitSet hr hE hsub, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (by positivity), ← favardLength_def]

/-- **Unit-disk Buffon conditional hitting probability** (extended-real form): for any
$\sigma$-compact subset $E \subseteq \overline{B}(0, 1)$,
$\mathbb{P}_{0, 1}(\mathcal{H}(E)) = \mathrm{Fav}_\infty(E) / 2$. -/
theorem diskHitCondMeasure_unitDisk_planarLineHitSet {E : Set ℂ} (hE : IsSigmaCompact E)
    (hsub : E ⊆ Metric.closedBall (0 : ℂ) 1) :
    diskHitCondMeasure 0 1 (planarLineHitSet E) = favardLengthENNReal E / 2 := by
  rw [diskHitCondMeasure_planarLineHitSet zero_lt_one hE hsub, mul_one, ENNReal.ofReal_ofNat]

/-- **Unit-disk Buffon conditional hitting probability** (real-valued form): for any
$\sigma$-compact subset $E \subseteq \overline{B}(0, 1)$,
$\mathbb{P}_{0, 1}^{\mathbb{R}}(\mathcal{H}(E)) = \mathrm{Fav}(E) / 2$. -/
theorem diskHitCondMeasure_real_unitDisk_planarLineHitSet {E : Set ℂ} (hE : IsSigmaCompact E)
    (hsub : E ⊆ Metric.closedBall (0 : ℂ) 1) :
    (diskHitCondMeasure 0 1).real (planarLineHitSet E) = favardLength E / 2 := by
  rw [diskHitCondMeasure_real_planarLineHitSet zero_lt_one hE hsub, mul_one]

end DiskConditionalProbability
