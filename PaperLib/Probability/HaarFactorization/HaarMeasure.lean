module

public import PaperLib.Probability.HaarFactorization.GaussianReplacement
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Stabilizer Factorizations and Recursive Haar Measure Decomposition on Unitary Groups

Bundled unitary Householder reflectors (`householderUnitUnitary`), explicit measurable stabilizer
blocks (`stabilizerBlock`), reindexing equivalences on `Matrix.unitaryGroup`, the
Stewart--Mezzadri single-step Haar factorization over `ℝ` and `ℂ`, conditional stage-`r` tail
factorizations with `blockTailUnitary` gluing identities, and vector-tail Gaussian pushforwards.

## Main declarations

* `ProbabilityTheory.householderUnitUnitary`, `ProbabilityTheory.stabilizerBlock`,
  `ProbabilityTheory.stabilizerBlock_mul_eq`: bundled unitary Householder reflector and explicit
  measurable stabilizer block satisfying `U * (householderUnitUnitary g)⁻¹ =
  (householderUnitUnitary (U.1 *ᵥ g))⁻¹ * cornerBlockOneUnitary m (stabilizerBlock U g)`.
* `ProbabilityTheory.unitaryGroupReindex`, `ProbabilityTheory.map_unitaryGroupReindex_haarProb`:
  continuous group isomorphism reindexing unitary matrices along `α ≃ β` and preserving
  `TauCeti.haarProb`.
* `ProbabilityTheory.map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb`,
  `ProbabilityTheory.map_mul_cornerBlockOneUnitary_mul_householderUnitUnitary_eq_haarProb`:
  deterministic Stewart--Mezzadri Haar factorizations in both orientations over `RCLike 𝕜`.
* `ProbabilityTheory.map_prod_snd_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul`,
  `ProbabilityTheory.map_prod_snd_mul_cornerBlockOneUnitary_mul_householderUnitUnitary`:
  Fubini conditional Stewart--Mezzadri Haar factorizations.
* `ProbabilityTheory.map_vecTail_pi`, `ProbabilityTheory.map_vecTail_stdRealVecMeasure`,
  `ProbabilityTheory.map_vecTail_stdComplexVecMeasure`: Gaussian tail projection pushforwards.
* `ProbabilityTheory.tailHouseholderUnitary`, `ProbabilityTheory.tailBlockOneUnitary`,
  `ProbabilityTheory.map_prod_snd_tail_householder_haar`,
  `ProbabilityTheory.map_prod_snd_tail_householder_haar_right`: stage-`r` conditional
  Householder--Haar expansion in `U(n - r)` with `blockTailUnitary` gluing into `U(n)`.

## References

* Yue M. Lu, *Householder Dice: A Matrix-Free Algorithm for Simulating Dynamics on Gaussian and
  Random Orthogonal Ensembles*, arXiv:2101.07464 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix

namespace ProbabilityTheory

/-! ### Unitary Householder reflectors and explicit stabilizer block -/

section UnitaryHouseholder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Bundled unitary Householder reflector in `Matrix.unitaryGroup (Fin (m + 1)) 𝕜`. -/
def householderUnitUnitary {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
  ⟨householderUnit v, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact householderUnit_mul_conjTranspose v⟩

/-- Definitional expansion of `ProbabilityTheory.householderUnitUnitary`. -/
theorem householderUnitUnitary_def {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    (householderUnitUnitary v : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) = householderUnit v := (rfl)

/-- Coercion of `householderUnitUnitary v` to a matrix is `householderUnit v`. -/
@[simp]
theorem coe_householderUnitUnitary {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    (householderUnitUnitary v : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) = householderUnit v := (rfl)

/-- `householderUnitUnitary 0 = 1`. -/
@[simp]
theorem householderUnitUnitary_zero {m : ℕ} :
    householderUnitUnitary (𝕜 := 𝕜) (0 : Fin (m + 1) → 𝕜) = 1 := by
  ext i j
  simp [householderUnit_def]

private lemma coe_unitaryGroup_inv {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α 𝕜) :
    ((U⁻¹ : Matrix.unitaryGroup α 𝕜) : Matrix α α 𝕜) = U.valᴴ := rfl

/-- Over `ℝ`, `householderUnitUnitary v` is self-inverse. -/
@[simp]
theorem householderUnitUnitary_inv_real {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (householderUnitUnitary v)⁻¹ = householderUnitUnitary v := by
  apply Subtype.ext
  simpa only [coe_unitaryGroup_inv, coe_householderUnitUnitary] using
    householderUnit_conjTranspose_eq_self_real v

/-- Over `ℝ`, `genHouseholderUnitary k v` is self-inverse. -/
@[simp]
theorem genHouseholderUnitary_inv_real {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    (genHouseholderUnitary k v)⁻¹ = genHouseholderUnitary k v := by
  apply Subtype.ext
  simpa only [coe_unitaryGroup_inv, coe_genHouseholderUnitary] using
    genHouseholder_conjTranspose_eq_self_real k v

/-- Measurability of `householderUnitUnitary`. -/
theorem measurable_householderUnitUnitary [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m : ℕ} :
    Measurable (householderUnitUnitary (𝕜 := 𝕜) (m := m)) :=
  Measurable.subtype_mk measurable_householderUnit

/-- Matrix membership of the stabilizer block in `Matrix.unitaryGroup (Fin m) 𝕜` for `g ≠ 0`. -/
theorem stabilizerBlock_mem {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜)
    {g : Fin (m + 1) → 𝕜} (hg : g ≠ 0) :
    (Matrix.of fun i j : Fin m ↦
        (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) i.succ j.succ) ∈
      Matrix.unitaryGroup (Fin m) 𝕜 := by
  obtain ⟨R, hW, _⟩ := exists_cornerBlockSucc_eq_householderUnit_mul U hg
  have hR : (Matrix.of fun i j : Fin m ↦
      (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) i.succ j.succ) = R.val := by
    ext i j
    rw [Matrix.of_apply, hW, Matrix.cornerBlockSucc_succ_succ]
  exact hR ▸ R.property

/-- Explicit measurable stabilizer block `R(U, g) ∈ U(m)` satisfying
`U * (householderUnitUnitary g)⁻¹ =
(householderUnitUnitary (U.1 *ᵥ g))⁻¹ * cornerBlockOneUnitary m (stabilizerBlock U g)` whenever
`g ≠ 0` (and `1` when `g = 0`). -/
def stabilizerBlock {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜) (g : Fin (m + 1) → 𝕜) :
    Matrix.unitaryGroup (Fin m) 𝕜 :=
  if hg : g = 0 then 1
  else ⟨Matrix.of fun i j ↦
      (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) i.succ j.succ,
    stabilizerBlock_mem U hg⟩

/-- Definitional expansion of `ProbabilityTheory.stabilizerBlock`. -/
theorem stabilizerBlock_def {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜)
    (g : Fin (m + 1) → 𝕜) :
    stabilizerBlock U g =
      if hg : g = 0 then 1
      else ⟨Matrix.of fun i j ↦
          (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) i.succ j.succ,
        stabilizerBlock_mem U hg⟩ := (rfl)

/-- `stabilizerBlock U 0 = 1`. -/
@[simp]
theorem stabilizerBlock_zero {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜) :
    stabilizerBlock U (0 : Fin (m + 1) → 𝕜) = 1 := by
  rw [stabilizerBlock_def, dite_eq_left rfl]

/-- **Householder stabilizer identity**: for `U ∈ U(m + 1)` and `g ≠ 0`,
`U * (householderUnitUnitary g)⁻¹ =
(householderUnitUnitary (U.1 *ᵥ g))⁻¹ * cornerBlockOneUnitary m (stabilizerBlock U g)`. -/
theorem stabilizerBlock_mul_eq {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜)
    {g : Fin (m + 1) → 𝕜} (hg : g ≠ 0) :
    U * (householderUnitUnitary g)⁻¹ =
      (householderUnitUnitary (U.val *ᵥ g))⁻¹ * cornerBlockOneUnitary m (stabilizerBlock U g) := by
  obtain ⟨R, hW, hmul⟩ := exists_cornerBlockSucc_eq_householderUnit_mul U hg
  have hReq : stabilizerBlock U g = R := by
    apply Subtype.ext
    rw [stabilizerBlock_def, dite_eq_right hg]
    ext i j
    change (Matrix.of fun a b : Fin m ↦
      (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) a.succ b.succ) i j = R.val i j
    rw [Matrix.of_apply, hW, Matrix.cornerBlockSucc_succ_succ]
  rw [hReq]
  apply Subtype.ext
  change U.val * (householderUnit g)ᴴ =
    (householderUnit (U.val *ᵥ g))ᴴ * (cornerBlockOneUnitary m R).val
  rw [coe_cornerBlockOneUnitary]
  exact hmul

/-- Measurability of `stabilizerBlock U`. -/
theorem measurable_stabilizerBlock [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜) :
    Measurable (stabilizerBlock U) := by
  have hmulVec : Measurable fun g : Fin (m + 1) → 𝕜 ↦ U.val *ᵥ g := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hHU : Measurable fun g : Fin (m + 1) → 𝕜 ↦ householderUnit (U.val *ᵥ g) :=
    measurable_householderUnit.comp hmulVec
  have hHc : Measurable fun g : Fin (m + 1) → 𝕜 ↦ (householderUnit g)ᴴ := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp
      ((measurable_matrix_entry j i).comp measurable_householderUnit)
  let W : (Fin (m + 1) → 𝕜) → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    fun g ↦ householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ
  have hW : Measurable W := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [W, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_matrix_entry i r).comp hHU).mul measurable_const).mul
          ((measurable_matrix_entry k j).comp hHc)
  have hsub : Measurable fun g : Fin (m + 1) → 𝕜 ↦
      Matrix.of fun i j : Fin m ↦ (W g) i.succ j.succ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_matrix_entry i.succ j.succ).comp hW
  let gSub : (Fin (m + 1) → 𝕜) → Matrix (Fin m) (Fin m) 𝕜 :=
    fun g ↦ if g ∈ ({0} : Set (Fin (m + 1) → 𝕜)) then 1
      else Matrix.of fun i j : Fin m ↦ (W g) i.succ j.succ
  have hgSub : Measurable gSub :=
    Measurable.ite (measurableSet_singleton 0) measurable_const hsub
  have hval : (fun g : Fin (m + 1) → 𝕜 ↦ (stabilizerBlock U g).val) = gSub := by
    funext g
    rw [stabilizerBlock_def]
    by_cases hg : g = 0
    · simp [hg, gSub]
    · simp [hg, gSub, W]
  have hmeas_coe : Measurable (fun g : Fin (m + 1) → 𝕜 ↦ (stabilizerBlock U g).val) :=
    hval ▸ hgSub
  exact Measurable.subtype_mk hmeas_coe

end UnitaryHouseholder

/-! ### Unitary group reindexing and Haar measure pushforward -/

section UnitaryReindex

/-- Continuous group isomorphism `unitaryGroupReindex` transporting `Matrix.unitaryGroup α 𝕜` to
`Matrix.unitaryGroup β 𝕜` along a finite index bijection `e : α ≃ β`. -/
def unitaryGroupReindex {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] (e : α ≃ β) :
    Matrix.unitaryGroup α 𝕜 ≃ₜ* Matrix.unitaryGroup β 𝕜 where
  toFun A := ⟨Matrix.reindex e e A.val, Matrix.submatrix_equiv_mem_unitary.2 A.property⟩
  invFun B := ⟨Matrix.reindex e.symm e.symm B.val, Matrix.submatrix_equiv_mem_unitary.2 B.property⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv B := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
  continuous_toFun := continuous_induced_rng.mpr <|
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.mpr <|
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e j)).comp ((continuous_apply (e i)).comp continuous_subtypeVal)

/-- Matrix coercion of `unitaryGroupReindex e A` is `Matrix.reindex e e A.1`. -/
@[simp]
theorem coe_unitaryGroupReindex {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] (e : α ≃ β)
    (A : Matrix.unitaryGroup α 𝕜) :
    ((unitaryGroupReindex (𝕜 := 𝕜) e A : Matrix.unitaryGroup β 𝕜) : Matrix β β 𝕜) =
      Matrix.reindex e e A.val := (rfl)

/-- Matrix coercion of `(unitaryGroupReindex e).symm B` is
`Matrix.reindex e.symm e.symm B.1`. -/
theorem coe_unitaryGroupReindex_symm {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] (e : α ≃ β)
    (B : Matrix.unitaryGroup β 𝕜) :
    (((unitaryGroupReindex (𝕜 := 𝕜) e).symm B : Matrix.unitaryGroup α 𝕜) : Matrix α α 𝕜) =
      Matrix.reindex e.symm e.symm B.val := (rfl)

/-- Inverse of `unitaryGroupReindex e` is `unitaryGroupReindex e.symm`. -/
@[simp]
theorem unitaryGroupReindex_symm {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] (e : α ≃ β) :
    (unitaryGroupReindex (𝕜 := 𝕜) e).symm = unitaryGroupReindex e.symm := by
  ext A i j
  rfl

/-- `unitaryGroupReindex` preserves `TauCeti.haarProb` on unitary groups. -/
theorem map_unitaryGroupReindex_haarProb {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] (e : α ≃ β) :
    (TauCeti.haarProb (Matrix.unitaryGroup α 𝕜)).map (unitaryGroupReindex (𝕜 := 𝕜) e) =
      TauCeti.haarProb (Matrix.unitaryGroup β 𝕜) := by
  let re : Matrix.unitaryGroup α 𝕜 ≃ₜ* Matrix.unitaryGroup β 𝕜 := unitaryGroupReindex e
  have hmeas : Measurable re := re.continuous.measurable
  have hinv : ((TauCeti.haarProb (Matrix.unitaryGroup α 𝕜)).map re).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map re.toMulEquiv.toMulHom hmeas re.surjective
  have huniv :
      (TauCeti.haarProb (Matrix.unitaryGroup α 𝕜)).map re Set.univ =
        TauCeti.haarProb (Matrix.unitaryGroup β 𝕜) Set.univ := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ huniv

end UnitaryReindex

/-! ### Single-step Stewart--Mezzadri Haar factorizations -/

section HaarFactorization

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]

private lemma measurable_unitaryGroup_mul_left {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    Measurable fun V : Matrix.unitaryGroup (Fin n) 𝕜 ↦ U * V := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  change Measurable fun V : Matrix.unitaryGroup (Fin n) 𝕜 ↦ (U.val * V.val) i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul ((measurable_matrix_entry k j).comp measurable_subtypeVal)

private lemma measurable_unitaryGroup_prodMul {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → Matrix.unitaryGroup (Fin n) 𝕜} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a * g a := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  change Measurable fun a ↦ ((f a).val * (g a).val) i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_matrix_entry i k).comp (measurable_subtypeVal.comp hf)).mul
      ((measurable_matrix_entry k j).comp (measurable_subtypeVal.comp hg))

/-- **Single-step Stewart--Mezzadri Haar factorization** (deterministic right unitary `V`): for
any `U(m + 1)`-invariant probability measure `μg` on `Fin (m + 1) → 𝕜` assigning measure zero to
`{0}`, the pushforward of `μg.prod (haarProb (unitaryGroup (Fin m) 𝕜))` under
`(g, Q_m) ↦ H(g)ᴴ * blk₁(Q_m) * V` equals `haarProb (unitaryGroup (Fin (m + 1)) 𝕜)`. -/
theorem map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb {m : ℕ}
    {μg : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure μg]
    (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.val.mulVec = μg)
    (V : Matrix.unitaryGroup (Fin (m + 1)) 𝕜) :
    (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜))).map
        (fun p : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 ↦
          (householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary m p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := by
  let ηm : Measure (Matrix.unitaryGroup (Fin m) 𝕜) := TauCeti.haarProb _
  let η : Measure (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := TauCeti.haarProb _
  let Ψ : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
      Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun p ↦ (householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary m p.2 * V
  have hΨ : Measurable Ψ := by
    refine measurable_unitaryGroup_prodMul ?_ measurable_const
    exact measurable_unitaryGroup_prodMul
      (continuous_inv.measurable.comp (measurable_householderUnitUnitary.comp measurable_fst))
      ((measurable_cornerBlockOneUnitary m).comp measurable_snd)
  let μ : Measure (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := (μg.prod ηm).map Ψ
  have hleft : μ.IsMulLeftInvariant := by
    refine ⟨fun U ↦ ?_⟩
    rw [Measure.map_map (measurable_unitaryGroup_mul_left U) hΨ]
    let T₁ : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
        (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 :=
      fun p ↦ (p.1, stabilizerBlock U p.1 * p.2)
    let T₂ : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
        (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 :=
      Prod.map U.val.mulVec id
    have hU_mulVec : Measurable U.val.mulVec := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hT₁ : Measurable T₁ :=
      measurable_fst.prodMk
        (measurable_unitaryGroup_prodMul ((measurable_stabilizerBlock U).comp measurable_fst)
          measurable_snd)
    have hT₂ : Measurable T₂ := hU_mulVec.prodMap measurable_id
    have hae : ((fun p ↦ U * Ψ p) : _ → Matrix.unitaryGroup (Fin (m + 1)) 𝕜) =ᵐ[μg.prod ηm]
        (Ψ ∘ T₂ ∘ T₁) := by
      have hnull : (μg.prod ηm) (({0} : Set (Fin (m + 1) → 𝕜)) ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hμg_zero, zero_mul]
      refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hnull)
      rw [Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨?_, Set.mem_univ _⟩
      by_contra hne
      apply hp
      dsimp only [Function.comp_apply, Ψ, T₂, T₁, Prod.map_apply, id_eq]
      calc U * ((householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary m p.2 * V)
          = (U * (householderUnitUnitary p.1)⁻¹) * cornerBlockOneUnitary m p.2 * V := by
              simp only [mul_assoc]
        _ = ((householderUnitUnitary (U.val *ᵥ p.1))⁻¹ *
              cornerBlockOneUnitary m (stabilizerBlock U p.1)) *
              cornerBlockOneUnitary m p.2 * V := by
              rw [stabilizerBlock_mul_eq U hne]
        _ = (householderUnitUnitary (U.val *ᵥ p.1))⁻¹ *
              cornerBlockOneUnitary m (stabilizerBlock U p.1 * p.2) * V := by
              rw [mul_assoc ((householderUnitUnitary (U.val *ᵥ p.1))⁻¹),
                ← (cornerBlockOneUnitary m).map_mul]
    have hT₁_map : (μg.prod ηm).map T₁ = μg.prod ηm := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply hT₁ hS, Measure.prod_apply (hT₁ hS), Measure.prod_apply hS]
      refine lintegral_congr fun g ↦ ?_
      have hsec : Prod.mk g ⁻¹' (T₁ ⁻¹' S) = (stabilizerBlock U g * ·) ⁻¹' (Prod.mk g ⁻¹' S) := rfl
      rw [hsec, ← Measure.map_apply (measurable_unitaryGroup_mul_left (stabilizerBlock U g))
        (measurable_prodMk_left hS), MeasureTheory.map_mul_left_eq_self]
    have hT₂_map : (μg.prod ηm).map T₂ = μg.prod ηm := by
      rw [← Measure.map_prod_map _ _ hU_mulVec measurable_id, hμg_inv U, Measure.map_id]
    change (μg.prod ηm).map (fun p ↦ U * Ψ p) = μ
    rw [Measure.map_congr hae, ← Measure.map_map hΨ (hT₂.comp hT₁),
      ← Measure.map_map hT₂ hT₁, hT₁_map, hT₂_map]
  have huniv : μ Set.univ = η Set.univ := by
    rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ η huniv

/-- **Single-step Stewart--Mezzadri Haar factorization (transposed/adjoint form)**: pushing
`μg.prod (haarProb (unitaryGroup (Fin m) 𝕜))` forward under `(g, Q_m) ↦ V * blk₁(Q_m) * H(g)`
also equals `haarProb (unitaryGroup (Fin (m + 1)) 𝕜)`. -/
theorem map_mul_cornerBlockOneUnitary_mul_householderUnitUnitary_eq_haarProb {m : ℕ}
    {μg : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure μg]
    (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.val.mulVec = μg)
    (V : Matrix.unitaryGroup (Fin (m + 1)) 𝕜) :
    (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜))).map
        (fun p : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 ↦
          V * cornerBlockOneUnitary m p.2 * householderUnitUnitary p.1) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := by
  let sw : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
      (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 := Prod.map id (·⁻¹)
  let base : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
      Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun q ↦ (householderUnitUnitary q.1)⁻¹ * cornerBlockOneUnitary m q.2 * V⁻¹
  have hsw : Measurable sw := measurable_id.prodMap continuous_inv.measurable
  have hbase : Measurable base := by
    refine measurable_unitaryGroup_prodMul ?_ measurable_const
    exact measurable_unitaryGroup_prodMul
      (continuous_inv.measurable.comp (measurable_householderUnitUnitary.comp measurable_fst))
      ((measurable_cornerBlockOneUnitary m).comp measurable_snd)
  have hcomp :
      (fun p : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 ↦
        V * cornerBlockOneUnitary m p.2 * householderUnitUnitary p.1) =
      Inv.inv ∘ base ∘ sw := by
    funext p
    dsimp [base, sw]
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv, map_inv, inv_inv, mul_assoc]
  have hsw_map :
      (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜))).map sw =
        μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)) := by
    rw [← Measure.map_prod_map _ _ measurable_id continuous_inv.measurable, Measure.map_id,
      Measure.map_inv_eq_self]
  rw [hcomp, ← Measure.map_map continuous_inv.measurable (hbase.comp hsw),
    ← Measure.map_map hbase hsw, hsw_map,
    map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb hμg_zero hμg_inv V⁻¹,
    Measure.map_inv_eq_self]

/-- **Conditional Stewart--Mezzadri Haar factorization** (with measurable random `V : α → U(m+1)`):
pushing `ν.prod (μg.prod (haarProb (U(m))))` forward under
`(a, (g, Q_m)) ↦ (a, H(g)ᴴ * blk₁(Q_m) * V a)` yields `ν.prod (haarProb (U(m+1)))`. -/
theorem map_prod_snd_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {m : ℕ}
    {μg : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure μg]
    (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.val.mulVec = μg)
    {V : α → Matrix.unitaryGroup (Fin (m + 1)) 𝕜} (hV : Measurable V) :
    (ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)))).map
        (fun x : α × ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) ↦
          (x.1, (householderUnitUnitary x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 * V x.1)) =
      ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜)) := by
  let F : α × ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) →
      α × Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun x ↦ (x.1, (householderUnitUnitary x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 * V x.1)
  have hF : Measurable F := by
    refine measurable_fst.prodMk (measurable_unitaryGroup_prodMul ?_ (hV.comp measurable_fst))
    exact measurable_unitaryGroup_prodMul
      (continuous_inv.measurable.comp
        (measurable_householderUnitUnitary.comp (measurable_fst.comp measurable_snd)))
      ((measurable_cornerBlockOneUnitary m).comp (measurable_snd.comp measurable_snd))
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS), Measure.prod_apply hS]
  refine lintegral_congr fun a ↦ ?_
  let fₐ : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
      Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun p ↦ (householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary m p.2 * V a
  have hfₐ : Measurable fₐ := by
    refine measurable_unitaryGroup_prodMul ?_ measurable_const
    exact measurable_unitaryGroup_prodMul
      (continuous_inv.measurable.comp (measurable_householderUnitUnitary.comp measurable_fst))
      ((measurable_cornerBlockOneUnitary m).comp measurable_snd)
  have hsec : Prod.mk a ⁻¹' (F ⁻¹' S) = fₐ ⁻¹' (Prod.mk a ⁻¹' S) := rfl
  rw [hsec, ← Measure.map_apply hfₐ (measurable_prodMk_left hS),
    map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb hμg_zero hμg_inv]

/-- **Conditional Stewart--Mezzadri Haar factorization (transposed/adjoint form)**:
pushing `ν.prod (μg.prod (haarProb (U(m))))` forward under
`(a, (g, Q_m)) ↦ (a, V a * blk₁(Q_m) * H(g))` yields `ν.prod (haarProb (U(m+1)))`. -/
theorem map_prod_snd_mul_cornerBlockOneUnitary_mul_householderUnitUnitary
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {m : ℕ}
    {μg : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure μg]
    (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.val.mulVec = μg)
    {V : α → Matrix.unitaryGroup (Fin (m + 1)) 𝕜} (hV : Measurable V) :
    (ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)))).map
        (fun x : α × ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) ↦
          (x.1, V x.1 * cornerBlockOneUnitary m x.2.2 * householderUnitUnitary x.2.1)) =
      ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜)) := by
  let F : α × ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) →
      α × Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun x ↦ (x.1, V x.1 * cornerBlockOneUnitary m x.2.2 * householderUnitUnitary x.2.1)
  have hF : Measurable F := by
    refine measurable_fst.prodMk (measurable_unitaryGroup_prodMul ?_
      (measurable_householderUnitUnitary.comp (measurable_fst.comp measurable_snd)))
    exact measurable_unitaryGroup_prodMul (hV.comp measurable_fst)
      ((measurable_cornerBlockOneUnitary m).comp (measurable_snd.comp measurable_snd))
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS), Measure.prod_apply hS]
  refine lintegral_congr fun a ↦ ?_
  let fₐ : (Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜 →
      Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun p ↦ V a * cornerBlockOneUnitary m p.2 * householderUnitUnitary p.1
  have hfₐ : Measurable fₐ := by
    refine measurable_unitaryGroup_prodMul ?_
      (measurable_householderUnitUnitary.comp measurable_fst)
    exact measurable_unitaryGroup_prodMul measurable_const
      ((measurable_cornerBlockOneUnitary m).comp measurable_snd)
  have hsec : Prod.mk a ⁻¹' (F ⁻¹' S) = fₐ ⁻¹' (Prod.mk a ⁻¹' S) := rfl
  rw [hsec, ← Measure.map_apply hfₐ (measurable_prodMk_left hS),
    map_mul_cornerBlockOneUnitary_mul_householderUnitUnitary_eq_haarProb hμg_zero hμg_inv]

/-- Marginal Haar factorization with an independent random unitary `V` of law `ν`:
`(ν.prod (μg.prod haarProb)).map (fun x ↦ H(x.2.1)ᴴ * blk₁(x.2.2) * x.1) = haarProb`. -/
theorem map_random_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_eq_haarProb
    {m : ℕ} {ν : Measure (Matrix.unitaryGroup (Fin (m + 1)) 𝕜)} [IsProbabilityMeasure ν]
    {μg : Measure (Fin (m + 1) → 𝕜)} [IsProbabilityMeasure μg]
    (hμg_zero : μg {0} = 0)
    (hμg_inv : ∀ U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜, μg.map U.val.mulVec = μg) :
    (ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)))).map
        (fun x : Matrix.unitaryGroup (Fin (m + 1)) 𝕜 ×
            ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) ↦
          (householderUnitUnitary x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 * x.1) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜) := by
  let F : Matrix.unitaryGroup (Fin (m + 1)) 𝕜 ×
        ((Fin (m + 1) → 𝕜) × Matrix.unitaryGroup (Fin m) 𝕜) →
      Matrix.unitaryGroup (Fin (m + 1)) 𝕜 × Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    fun x ↦ (x.1, (householderUnitUnitary x.2.1)⁻¹ * cornerBlockOneUnitary m x.2.2 * x.1)
  have hF : Measurable F := by
    refine measurable_fst.prodMk (measurable_unitaryGroup_prodMul ?_ measurable_fst)
    exact measurable_unitaryGroup_prodMul
      (continuous_inv.measurable.comp
        (measurable_householderUnitUnitary.comp (measurable_fst.comp measurable_snd)))
      ((measurable_cornerBlockOneUnitary m).comp (measurable_snd.comp measurable_snd))
  have hcond :
      (ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)))).map F =
        ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) 𝕜)) := by
    simpa [F] using
      map_prod_snd_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul
        (ν := ν) hμg_zero hμg_inv measurable_id
  change (ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)))).map
      (Prod.snd ∘ F) = _
  rw [← Measure.map_map measurable_snd hF, hcond, Measure.map_snd_prod, measure_univ, one_smul]

end HaarFactorization

/-! ### Real and complex specializations, Gaussian tail projections, and stage-r expansions -/

section TailAndStageExpansion

/-- Orthogonal invariance of `stdRealVecMeasure m` packaged for `Matrix.unitaryGroup`. -/
theorem map_mulVec_stdRealVecMeasure_unitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (stdRealVecMeasure m).map U.val.mulVec = stdRealVecMeasure m := by
  apply map_mulVec_stdRealVecMeasure
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 U.property

/-- Unitary invariance of `stdComplexVecMeasure m` packaged for `Matrix.unitaryGroup`. -/
theorem map_mulVec_stdComplexVecMeasure_unitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (stdComplexVecMeasure m).map U.val.mulVec = stdComplexVecMeasure m := by
  apply map_mulVec_stdComplexVecMeasure
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 U.property

/-- Over `ℝ`, pushing `(stdRealVecMeasure (m + 1)).prod (haarProb (O(m)))` forward under
`(g, Q_m) ↦ H(g) * blk₁(Q_m) * V` yields `haarProb (O(m + 1))`. -/
theorem map_householderUnitUnitary_mul_cornerBlockOneUnitary_mul_eq_haarProb_real {m : ℕ}
    (V : Matrix.unitaryGroup (Fin (m + 1)) ℝ) :
    ((stdRealVecMeasure (m + 1)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ))).map
        (fun p : (Fin (m + 1) → ℝ) × Matrix.unitaryGroup (Fin m) ℝ ↦
          householderUnitUnitary p.1 * cornerBlockOneUnitary m p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℝ) := by
  simpa only [householderUnitUnitary_inv_real] using
    map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb
      (stdRealVecMeasure_singleton_zero m) map_mulVec_stdRealVecMeasure_unitary V

/-- Over `ℂ`, pushing `(stdComplexVecMeasure (m + 1)).prod (haarProb (U(m)))` forward under
`(g, Q_m) ↦ H(g)ᴴ * blk₁(Q_m) * V` yields `haarProb (U(m + 1))`. -/
theorem map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb_complex {m : ℕ}
    (V : Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
    ((stdComplexVecMeasure (m + 1)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ))).map
        (fun p : (Fin (m + 1) → ℂ) × Matrix.unitaryGroup (Fin m) ℂ ↦
          (householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary m p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℂ) :=
  map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb
    (stdComplexVecMeasure_singleton_zero m) map_mulVec_stdComplexVecMeasure_unitary V

/-- Tail slicing `vecTail r` pushes an i.i.d. probability product measure `μ₀^⊗n` forward to
`μ₀^⊗(n - r)`. -/
theorem map_vecTail_pi {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] (n r : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ₀).map (vecTail (𝕜 := 𝕜) (n := n) r) =
      Measure.pi fun _ : Fin (n - r) ↦ μ₀ := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_vecTail r) (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set 𝕜 := fun j ↦
    if hj : r ≤ (j : ℕ) then s ⟨j.val - r, by have := j.isLt; omega⟩ else Set.univ
  have hpre : vecTail (𝕜 := 𝕜) (n := n) r ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, vecTail_apply, t]
    constructor
    · intro hv j
      split_ifs with hj
      · have heq : (⟨r + (j.val - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa only [heq] using hv ⟨j.val - r, by have := j.isLt; omega⟩
      · trivial
    · intro hv i
      have h := hv ⟨r + i.val, by have := i.isLt; omega⟩
      have hj : r ≤ (⟨r + i.val, by have := i.isLt; omega⟩ : Fin n).val := Nat.le_add_right r i.val
      rw [dite_eq_left hj] at h
      simpa using h
  rw [hpre, Measure.pi_pi]
  have hsplit : (∏ j : Fin n, μ₀ (t j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ j.val), μ₀ (t j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ r ≤ j.val), μ₀ (t j)) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ r ≤ j.val)
      (fun j ↦ μ₀ (t j))).symm
  have hnot : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ r ≤ j.val), μ₀ (t j)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hlt : ¬ r ≤ j.val := (Finset.mem_filter.mp hj).2
    simp [t, hlt]
  rw [hsplit, hnot, mul_one]
  symm
  refine Finset.prod_bij
    (fun i _ ↦ (⟨r + i.val, by have := i.isLt; omega⟩ : Fin n))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r i.val⟩)
    (fun a₁ _ a₂ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj ↦ by
      have hr : r ≤ j.val := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val - r, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
    (fun i _ ↦ by
      have hj : r ≤ (⟨r + i.val, by have := i.isLt; omega⟩ : Fin n).val := Nat.le_add_right r i.val
      simp [t, hj])

/-- Tail slicing pushes `stdRealVecMeasure n` forward to `stdRealVecMeasure (n - r)`. -/
theorem map_vecTail_stdRealVecMeasure (n r : ℕ) :
    (stdRealVecMeasure n).map (vecTail (𝕜 := ℝ) (n := n) r) = stdRealVecMeasure (n - r) := by
  rw [stdRealVecMeasure_def, stdRealVecMeasure_def]
  exact map_vecTail_pi (gaussianReal 0 1) n r

/-- Tail slicing pushes `stdComplexVecMeasure n` forward to `stdComplexVecMeasure (n - r)`. -/
theorem map_vecTail_stdComplexVecMeasure (n r : ℕ) :
    (stdComplexVecMeasure n).map (vecTail (𝕜 := ℂ) (n := n) r) = stdComplexVecMeasure (n - r) := by
  rw [stdComplexVecMeasure_def, stdComplexVecMeasure_def]
  exact map_vecTail_pi stdComplexGaussian n r

section TailStage

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Tail Householder reflector `H(g) ∈ U(n - r)` built from a suffix vector `g : Fin (n - r) → 𝕜`
for `r < n`, obtained by reindexing `householderUnitUnitary`. -/
def tailHouseholderUnitary {n r : ℕ} (hr : r < n) (g : Fin (n - r) → 𝕜) :
    Matrix.unitaryGroup (Fin (n - r)) 𝕜 :=
  let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
  (unitaryGroupReindex e).symm (householderUnitUnitary (g ∘ e.symm))

/-- Definitional expansion of `ProbabilityTheory.tailHouseholderUnitary`. -/
theorem tailHouseholderUnitary_def {n r : ℕ} (hr : r < n) (g : Fin (n - r) → 𝕜) :
    tailHouseholderUnitary hr g =
      let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
      (unitaryGroupReindex e).symm (householderUnitUnitary (g ∘ e.symm)) := (rfl)

/-- Measurability of `tailHouseholderUnitary hr`. -/
theorem measurable_tailHouseholderUnitary [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n r : ℕ}
    (hr : r < n) : Measurable (tailHouseholderUnitary (𝕜 := 𝕜) hr) := by
  let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
  have hpre : Measurable fun g : Fin (n - r) → 𝕜 ↦ g ∘ e.symm :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)
  exact (unitaryGroupReindex (𝕜 := 𝕜) e).symm.continuous.measurable.comp
    (measurable_householderUnitUnitary.comp hpre)

/-- Tail block-one embedding `U(n - (r + 1)) →* U(n - r)` placing `1` at the first tail
coordinate and `Q` in the remaining `(n - r - 1) × (n - r - 1)` suffix. -/
def tailBlockOneUnitary {n r : ℕ} (hr : r < n)
    (Q : Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) : Matrix.unitaryGroup (Fin (n - r)) 𝕜 :=
  let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
  let eSub : Fin (n - (r + 1)) ≃ Fin (n - r - 1) := finCongr (by omega)
  (unitaryGroupReindex e).symm (cornerBlockOneUnitary (n - r - 1) (unitaryGroupReindex eSub Q))

/-- Definitional expansion of `ProbabilityTheory.tailBlockOneUnitary`. -/
theorem tailBlockOneUnitary_def {n r : ℕ} (hr : r < n)
    (Q : Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) :
    tailBlockOneUnitary hr Q =
      let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
      let eSub : Fin (n - (r + 1)) ≃ Fin (n - r - 1) := finCongr (by omega)
      (unitaryGroupReindex e).symm
        (cornerBlockOneUnitary (n - r - 1) (unitaryGroupReindex eSub Q)) :=
  (rfl)

/-- Embedding `tailHouseholderUnitary k.isLt (vecTail k.1 v)` into `U(n)` via `blockTailUnitary`
yields `genHouseholderUnitary k v`. -/
theorem blockTailUnitary_tailHouseholderUnitary {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    blockTailUnitary n k.val (tailHouseholderUnitary k.isLt (vecTail k.val v)) =
      genHouseholderUnitary k v := by
  apply Subtype.ext
  rw [coe_blockTailUnitary, tailHouseholderUnitary_def, coe_unitaryGroupReindex_symm,
    coe_householderUnitUnitary, coe_genHouseholderUnitary, genHouseholder_def]

/-- Gluing identity: embedding `tailBlockOneUnitary hr Q` from `U(n - r)` into `U(n)` via
`blockTailUnitary n r` equals `blockTailUnitary n (r + 1) Q`. -/
theorem blockTailUnitary_tailBlockOneUnitary {n r : ℕ} (hr : r < n)
    (Q : Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) :
    blockTailUnitary (𝕜 := 𝕜) n r (tailBlockOneUnitary hr Q) =
      blockTailUnitary (𝕜 := 𝕜) n (r + 1) Q := by
  apply Subtype.ext
  rw [coe_blockTailUnitary, coe_blockTailUnitary, tailBlockOneUnitary_def,
    coe_unitaryGroupReindex_symm, coe_cornerBlockOneUnitary, coe_unitaryGroupReindex]
  ext i j
  by_cases hir : r ≤ i.val <;> by_cases hjr : r ≤ j.val
  · rw [blockTailMatrix_apply_of_le r _ hir hjr, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.symm_symm, finCongr_apply]
    by_cases hi0 : i.val = r <;> by_cases hj0 : j.val = r
    · have hi' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨i.val - r, by omega⟩ = 0 :=
        Fin.ext (by simp [hi0])
      have hj' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨j.val - r, by omega⟩ = 0 :=
        Fin.ext (by simp [hj0])
      rw [hi', hj', Matrix.cornerBlockSucc_zero_zero,
        blockTailMatrix_apply_of_lt_left (r + 1) _ (by omega : i.val < r + 1),
        ite_eq_left (Fin.ext (hi0.trans hj0.symm))]
    · have hi' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨i.val - r, by omega⟩ = 0 :=
        Fin.ext (by simp [hi0])
      let jj : Fin (n - r - 1) := ⟨j.val - r - 1, by omega⟩
      have hj' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨j.val - r, by omega⟩ = jj.succ :=
        Fin.ext (by simp [jj]; omega)
      rw [hi', hj', Matrix.cornerBlockSucc_zero_succ,
        blockTailMatrix_apply_of_lt_left (r + 1) _ (by omega : i.val < r + 1),
        ite_eq_right fun hij ↦ hj0 ((congrArg Fin.val hij).symm.trans hi0)]
    · let ii : Fin (n - r - 1) := ⟨i.val - r - 1, by omega⟩
      have hi' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨i.val - r, by omega⟩ = ii.succ :=
        Fin.ext (by simp [ii]; omega)
      have hj' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨j.val - r, by omega⟩ = 0 :=
        Fin.ext (by simp [hj0])
      rw [hi', hj', Matrix.cornerBlockSucc_succ_zero, blockTailMatrix_apply_of_lt_right (r + 1) _
        (by omega : r + 1 ≤ i.val) (by omega : j.val < r + 1)]
    · let ii : Fin (n - r - 1) := ⟨i.val - r - 1, by omega⟩
      let jj : Fin (n - r - 1) := ⟨j.val - r - 1, by omega⟩
      have hi' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨i.val - r, by omega⟩ = ii.succ :=
        Fin.ext (by simp [ii]; omega)
      have hj' : Fin.cast (by omega : n - r = n - r - 1 + 1) ⟨j.val - r, by omega⟩ = jj.succ :=
        Fin.ext (by simp [jj]; omega)
      rw [hi', hj', Matrix.cornerBlockSucc_succ_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockTailMatrix_apply_of_le (r + 1) _ (by omega) (by omega)]
      have hii : (finCongr (by omega : n - (r + 1) = n - r - 1)).symm ii =
          ⟨i.val - (r + 1), by omega⟩ :=
        (Equiv.symm_apply_eq _).2 (Fin.ext (by simp only [finCongr_apply, Fin.val_cast, ii]; omega))
      have hjj : (finCongr (by omega : n - (r + 1) = n - r - 1)).symm jj =
          ⟨j.val - (r + 1), by omega⟩ :=
        (Equiv.symm_apply_eq _).2 (Fin.ext (by simp only [finCongr_apply, Fin.val_cast, jj]; omega))
      rw [hii, hjj]
  · have hjr1 : j.val < r + 1 := Nat.lt_succ_of_lt (Nat.not_le.mp hjr)
    rw [blockTailMatrix_apply_of_lt_right r _ hir (Nat.not_le.mp hjr)]
    by_cases hi0 : i.val = r
    · rw [blockTailMatrix_apply_of_lt_left (r + 1) _ (by omega : i.val < r + 1),
        ite_eq_right (fun h ↦ by have : j.val < r := Nat.not_le.mp hjr; omega)]
    · rw [blockTailMatrix_apply_of_lt_right (r + 1) _ (by omega : r + 1 ≤ i.val) hjr1]
  · have hir1 : i.val < r + 1 := Nat.lt_succ_of_lt (Nat.not_le.mp hir)
    rw [blockTailMatrix_apply_of_lt_left r _ (Nat.not_le.mp hir),
      blockTailMatrix_apply_of_lt_left (r + 1) _ hir1]
  · have hir1 : i.val < r + 1 := Nat.lt_succ_of_lt (Nat.not_le.mp hir)
    rw [blockTailMatrix_apply_of_lt_left r _ (Nat.not_le.mp hir),
      blockTailMatrix_apply_of_lt_left (r + 1) _ hir1]

end TailStage

section StageHaar

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]

/-- **Conditional stage-`r` Householder--Haar step**: given `r < n`, a probability space `(α, ν)`,
a measurable map `p : α → (Fin n → 𝕜)`, and a `U(n - r)`-invariant probability measure `μ_tail`
on `Fin (n - r) → 𝕜` with `μ_tail {0} = 0`, pushing
`ν.prod (μ_tail.prod (haarProb (U(n - (r + 1)))))` forward under
`(a, (g, Q_sub)) ↦ (a, (tailHouseholderUnitary hr g)⁻¹ * tailBlockOneUnitary hr Q_sub *
tailHouseholderUnitary hr (vecTail r (p a)))` yields `ν.prod (haarProb (U(n - r)))`. -/
theorem map_prod_snd_tail_householder_haar {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {n r : ℕ} (hr : r < n) {p : α → Fin n → 𝕜} (hp : Measurable p)
    {μ_tail : Measure (Fin (n - r) → 𝕜)} [IsProbabilityMeasure μ_tail]
    (hμ_zero : μ_tail {0} = 0)
    (hμ_inv : ∀ U : Matrix.unitaryGroup (Fin (n - r)) 𝕜, μ_tail.map U.val.mulVec = μ_tail) :
    (ν.prod (μ_tail.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜)))).map
        (fun x : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) ↦
          (x.1, (tailHouseholderUnitary hr x.2.1)⁻¹ * tailBlockOneUnitary hr x.2.2 *
            tailHouseholderUnitary hr (vecTail r (p x.1)))) =
      ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - r)) 𝕜)) := by
  let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
  let eSub : Fin (n - (r + 1)) ≃ Fin (n - r - 1) := finCongr (by omega)
  let re : Matrix.unitaryGroup (Fin (n - r)) 𝕜 ≃ₜ*
      Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜 := unitaryGroupReindex e
  let reSub : Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜 ≃ₜ*
      Matrix.unitaryGroup (Fin (n - r - 1)) 𝕜 := unitaryGroupReindex eSub
  let mapVec : (Fin (n - r) → 𝕜) → (Fin ((n - r - 1) + 1) → 𝕜) := fun g ↦ g ∘ e.symm
  have hmapVec : Measurable mapVec :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)
  let μg : Measure (Fin ((n - r - 1) + 1) → 𝕜) := μ_tail.map mapVec
  have hμg_prob : IsProbabilityMeasure μg :=
    ⟨by rw [Measure.map_apply hmapVec MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμg_zero : μg {0} = 0 := by
    rw [Measure.map_apply hmapVec (measurableSet_singleton 0)]
    have hpre : mapVec ⁻¹' {0} = {0} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Pi.zero_apply, mapVec,
        Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (e i), fun h i ↦ h (e.symm i)⟩
    rw [hpre, hμ_zero]
  have hμg_inv :
      ∀ U : Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜, μg.map U.val.mulVec = μg := by
    intro U
    have hUmeas : Measurable U.val.mulVec := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    let U' : Matrix.unitaryGroup (Fin (n - r)) 𝕜 := re.symm U
    have hcomm : U.val.mulVec ∘ mapVec = mapVec ∘ U'.val.mulVec := by
      ext g i
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, mapVec, U', re,
        coe_unitaryGroupReindex_symm, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
      symm
      exact Fintype.sum_equiv e _ _ fun j ↦ by simp
    have hU'meas : Measurable U'.val.mulVec := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    rw [Measure.map_map hUmeas hmapVec, hcomm, ← Measure.map_map hmapVec hU'meas, hμ_inv U']
  have hreSub : Measurable (reSub : Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜 →
      Matrix.unitaryGroup (Fin (n - r - 1)) 𝕜) := reSub.continuous.measurable
  let S₁ : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) →
      α × ((Fin ((n - r - 1) + 1) → 𝕜) × Matrix.unitaryGroup (Fin (n - r - 1)) 𝕜) :=
    Prod.map id (Prod.map mapVec reSub)
  have hS₁ : Measurable S₁ := measurable_id.prodMap (hmapVec.prodMap hreSub)
  have hS₁_map :
      (ν.prod (μ_tail.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜)))).map
        S₁ =
      ν.prod (μg.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - r - 1)) 𝕜))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (hmapVec.prodMap hreSub),
      Measure.map_id, ← Measure.map_prod_map _ _ hmapVec hreSub,
      map_unitaryGroupReindex_haarProb]
  let V : α → Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜 :=
    fun a ↦ householderUnitUnitary (vecTail r (p a) ∘ e.symm)
  have hV : Measurable V :=
    measurable_householderUnitUnitary.comp (hmapVec.comp ((measurable_vecTail r).comp hp))
  let F : α × ((Fin ((n - r - 1) + 1) → 𝕜) × Matrix.unitaryGroup (Fin (n - r - 1)) 𝕜) →
      α × Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜 :=
    fun y ↦ (y.1, (householderUnitUnitary y.2.1)⁻¹ * cornerBlockOneUnitary _ y.2.2 * V y.1)
  have hF : Measurable F := by
    refine measurable_fst.prodMk (measurable_unitaryGroup_prodMul ?_ (hV.comp measurable_fst))
    exact measurable_unitaryGroup_prodMul
      (continuous_inv.measurable.comp
        (measurable_householderUnitUnitary.comp (measurable_fst.comp measurable_snd)))
      ((measurable_cornerBlockOneUnitary _).comp (measurable_snd.comp measurable_snd))
  have hreInv : Measurable (re.symm : Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜 →
      Matrix.unitaryGroup (Fin (n - r)) 𝕜) := re.symm.continuous.measurable
  let S₂ : α × Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜 →
      α × Matrix.unitaryGroup (Fin (n - r)) 𝕜 :=
    Prod.map id re.symm
  have hS₂ : Measurable S₂ := measurable_id.prodMap hreInv
  have hS₂_map :
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin ((n - r - 1) + 1)) 𝕜))).map S₂ =
        ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - r)) 𝕜)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hreInv, Measure.map_id,
      unitaryGroupReindex_symm, map_unitaryGroupReindex_haarProb]
  have hcomp :
      (fun x : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) ↦
        (x.1, (tailHouseholderUnitary hr x.2.1)⁻¹ * tailBlockOneUnitary hr x.2.2 *
          tailHouseholderUnitary hr (vecTail r (p x.1)))) = S₂ ∘ F ∘ S₁ := by
    funext x
    refine Prod.ext (by rfl) ?_
    dsimp [S₂, F, S₁, V, tailHouseholderUnitary, tailBlockOneUnitary, mapVec, re, reSub, e, eSub]
    simp only [map_mul, map_inv]
  have hF_map :=
    map_prod_snd_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul
      (ν := ν) hμg_zero hμg_inv hV
  rw [hcomp, ← Measure.map_map hS₂ (hF.comp hS₁), ← Measure.map_map hF hS₁, hS₁_map, hF_map,
    hS₂_map]

/-- **Conditional stage-`r` Householder--Haar step (transposed/adjoint form)**: pushing
`ν.prod (μ_tail.prod (haarProb (U(n - (r + 1)))))` forward under
`(a, (g, Q_sub)) ↦ (a, (tailHouseholderUnitary hr (vecTail r (p a)))⁻¹ *
tailBlockOneUnitary hr Q_sub * tailHouseholderUnitary hr g)` yields
`ν.prod (haarProb (U(n - r)))`. -/
theorem map_prod_snd_tail_householder_haar_right {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {n r : ℕ} (hr : r < n) {p : α → Fin n → 𝕜} (hp : Measurable p)
    {μ_tail : Measure (Fin (n - r) → 𝕜)} [IsProbabilityMeasure μ_tail]
    (hμ_zero : μ_tail {0} = 0)
    (hμ_inv : ∀ U : Matrix.unitaryGroup (Fin (n - r)) 𝕜, μ_tail.map U.val.mulVec = μ_tail) :
    (ν.prod (μ_tail.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜)))).map
        (fun x : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) ↦
          (x.1, (tailHouseholderUnitary hr (vecTail r (p x.1)))⁻¹ * tailBlockOneUnitary hr x.2.2 *
            tailHouseholderUnitary hr x.2.1)) =
      ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - r)) 𝕜)) := by
  let sw : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) →
      α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) :=
    Prod.map id (Prod.map id (·⁻¹))
  have hsw : Measurable sw :=
    measurable_id.prodMap (measurable_id.prodMap continuous_inv.measurable)
  let base : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) →
      α × Matrix.unitaryGroup (Fin (n - r)) 𝕜 :=
    fun x ↦ (x.1, (tailHouseholderUnitary hr x.2.1)⁻¹ * tailBlockOneUnitary hr x.2.2 *
      tailHouseholderUnitary hr (vecTail r (p x.1)))
  have hbase : Measurable base := by
    refine measurable_fst.prodMk (measurable_unitaryGroup_prodMul ?_ ?_)
    · exact measurable_unitaryGroup_prodMul
        (continuous_inv.measurable.comp
          ((measurable_tailHouseholderUnitary hr).comp (measurable_fst.comp measurable_snd)))
        (Measurable.subtype_mk <|
          let e : Fin (n - r) ≃ Fin ((n - r - 1) + 1) := finCongr (by omega)
          let eSub : Fin (n - (r + 1)) ≃ Fin (n - r - 1) := finCongr (by omega)
          (measurable_subtypeVal.comp <|
            (unitaryGroupReindex e).symm.continuous.measurable.comp <|
              (measurable_cornerBlockOneUnitary _).comp <|
                (unitaryGroupReindex eSub).continuous.measurable.comp
                  (measurable_snd.comp measurable_snd)))
    · exact (measurable_tailHouseholderUnitary hr).comp
        ((measurable_vecTail r).comp (hp.comp measurable_fst))
  let post : α × Matrix.unitaryGroup (Fin (n - r)) 𝕜 → α × Matrix.unitaryGroup (Fin (n - r)) 𝕜 :=
    Prod.map id (·⁻¹)
  have hpost : Measurable post := measurable_id.prodMap continuous_inv.measurable
  have hcomp :
      (fun x : α × ((Fin (n - r) → 𝕜) × Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜) ↦
        (x.1, (tailHouseholderUnitary hr (vecTail r (p x.1)))⁻¹ * tailBlockOneUnitary hr x.2.2 *
          tailHouseholderUnitary hr x.2.1)) = post ∘ base ∘ sw := by
    funext x
    refine Prod.ext (by rfl) ?_
    dsimp [post, base, sw, tailBlockOneUnitary]
    simp only [_root_.mul_inv_rev, map_inv, inv_inv, mul_assoc]
  have hsw_map :
      (ν.prod (μ_tail.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜)))).map
        sw =
      ν.prod (μ_tail.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - (r + 1))) 𝕜))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap continuous_inv.measurable),
      Measure.map_id, ← Measure.map_prod_map _ _ measurable_id continuous_inv.measurable,
      Measure.map_id, Measure.map_inv_eq_self]
  have hpost_map :
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - r)) 𝕜))).map post =
        ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n - r)) 𝕜)) := by
    rw [← Measure.map_prod_map _ _ measurable_id continuous_inv.measurable, Measure.map_id,
      Measure.map_inv_eq_self]
  rw [hcomp, ← Measure.map_map hpost (hbase.comp hsw), ← Measure.map_map hbase hsw, hsw_map,
    map_prod_snd_tail_householder_haar hr hp hμ_zero hμ_inv, hpost_map]

end StageHaar

end TailAndStageExpansion

/-! ### Explicit non-vacuity and benchmark witnesses -/

section Witnesses

/-- Non-vacuity witness: over `ℂ` with `n = 2` and `v = ![I, 1]`, `H(v) v = √2 • e₀`,
`H(v)ᴴ H(v) = 1`, and `H(v)ᴴ ≠ H(v)` (so conjugate transpose cannot be dropped over `ℂ`). -/
theorem witness_complex_householder_nonHermitian :
    let v : Fin 2 → ℂ := ![Complex.I, 1]
    householderUnit v *ᵥ v = ((Real.sqrt 2 : ℝ) : ℂ) • Pi.single (0 : Fin 2) (1 : ℂ) ∧
      (householderUnit v)ᴴ * householderUnit v = 1 ∧
      (householderUnit v)ᴴ ≠ householderUnit v := by
  intro v
  have hnorm : vecL2Norm v = Real.sqrt 2 := by
    rw [vecL2Norm_def]
    congr 1
    simp [Fin.sum_univ_two, v]
    norm_num
  have hmul : householderUnit v *ᵥ v = ((Real.sqrt 2 : ℝ) : ℂ) • Pi.single (0 : Fin 2) (1 : ℂ) := by
    simp [householderUnit_mulVec, hnorm]
  have hv0 : v ≠ 0 := by
    intro h
    have := congr_fun h 1
    simp [v] at this
  have h00_ne : (householderUnit v)ᴴ 0 0 ≠ householderUnit v 0 0 := by
    let c : ℝ := 1 - 2 * (2 * Real.sqrt 2 * (Real.sqrt 2 + 1))⁻¹ * (1 + Real.sqrt 2) ^ 2
    have hentry : householderUnit v 0 0 = Complex.I * (c : ℂ) := by
      have hunit : unitPhase Complex.I = Complex.I := by
        simp [unitPhase_def]
      rw [householderUnit_def, ite_eq_right hv0]
      simp only [hnorm, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
        Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        Pi.star_apply, v, Matrix.cons_val_zero, Complex.norm_I, mul_one, star_add, star_mul',
        RCLike.star_def, Complex.conj_I, hunit, neg_neg,
        Complex.coe_algebraMap, Complex.conj_ofReal]
      have hmul2 :
          (Complex.I + Complex.I * (Real.sqrt 2 : ℂ)) *
              (-Complex.I + -Complex.I * (Real.sqrt 2 : ℂ)) =
            ((1 + Real.sqrt 2 : ℝ) ^ 2 : ℂ) := by
        have : (Complex.I + Complex.I * (Real.sqrt 2 : ℂ)) *
            (-Complex.I + -Complex.I * (Real.sqrt 2 : ℂ)) =
            -(Complex.I ^ 2) * (1 + (Real.sqrt 2 : ℂ)) ^ 2 := by ring
        rw [this, Complex.I_sq]
        push_cast
        ring
      rw [hmul2]
      simp only [c]
      push_cast
      ring
    have hc_ne : c ≠ 0 := by
      have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs1 : 0 < Real.sqrt 2 + 1 := by linarith
      have hd : 2 * Real.sqrt 2 * (Real.sqrt 2 + 1) ≠ 0 := by positivity
      intro h0
      have hfrac : 2 * (2 * Real.sqrt 2 * (Real.sqrt 2 + 1))⁻¹ * (1 + Real.sqrt 2) ^ 2 = 1 := by
        dsimp only [c] at h0; linarith
      have hclear : 2 * (1 + Real.sqrt 2) ^ 2 = 2 * Real.sqrt 2 * (Real.sqrt 2 + 1) := by
        field_simp [hd] at hfrac
        linarith
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    intro heq
    rw [Matrix.conjTranspose_apply, RCLike.star_def, hentry] at heq
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal] at heq
    have him := congrArg Complex.im heq
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
    exact hc_ne (by linarith)
  refine ⟨hmul, conjTranspose_mul_householderUnit v, fun h ↦ h00_ne ?_⟩
  exact congr_fun (congr_fun h 0) 0

/-- Non-vacuity witness: unconditional real Haar recovery at `m = 0` (`O(1)`). -/
theorem witness_haar_factorization_real_zero (V : Matrix.unitaryGroup (Fin 1) ℝ) :
    ((stdRealVecMeasure 1).prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin 0) ℝ))).map
        (fun p : (Fin 1 → ℝ) × Matrix.unitaryGroup (Fin 0) ℝ ↦
          householderUnitUnitary p.1 * cornerBlockOneUnitary 0 p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℝ) :=
  map_householderUnitUnitary_mul_cornerBlockOneUnitary_mul_eq_haarProb_real V

/-- Non-vacuity witness: unconditional real Haar recovery at `m = 2` (`O(3)`). -/
theorem witness_haar_factorization_real_two (V : Matrix.unitaryGroup (Fin 3) ℝ) :
    ((stdRealVecMeasure 3).prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℝ))).map
        (fun p : (Fin 3 → ℝ) × Matrix.unitaryGroup (Fin 2) ℝ ↦
          householderUnitUnitary p.1 * cornerBlockOneUnitary 2 p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin 3) ℝ) :=
  map_householderUnitUnitary_mul_cornerBlockOneUnitary_mul_eq_haarProb_real V

/-- Non-vacuity witness: unconditional complex Haar recovery at `m = 0` (`U(1)`). -/
theorem witness_haar_factorization_complex_zero (V : Matrix.unitaryGroup (Fin 1) ℂ) :
    ((stdComplexVecMeasure 1).prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin 0) ℂ))).map
        (fun p : (Fin 1 → ℂ) × Matrix.unitaryGroup (Fin 0) ℂ ↦
          (householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary 0 p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ) :=
  map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb_complex V

/-- Non-vacuity witness: unconditional complex Haar recovery at `m = 2` (`U(3)`). -/
theorem witness_haar_factorization_complex_two (V : Matrix.unitaryGroup (Fin 3) ℂ) :
    ((stdComplexVecMeasure 3).prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ))).map
        (fun p : (Fin 3 → ℂ) × Matrix.unitaryGroup (Fin 2) ℂ ↦
          (householderUnitUnitary p.1)⁻¹ * cornerBlockOneUnitary 2 p.2 * V) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin 3) ℂ) :=
  map_householderUnitUnitary_inv_mul_cornerBlockOneUnitary_mul_eq_haarProb_complex V

end Witnesses

end ProbabilityTheory
