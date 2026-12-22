module

public import PaperLib.Analysis.Normed.L1Predual.StoneSpace
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Positive Cone and Regular Borel Measures on the Stone Space

Given a real Banach space `E` whose dual carries a Dedekind-complete AM-space structure
`A : DualAMSpace E`, this module develops the predual positive cone `A.IsPos` in `E`, proves the
canonical $L$-decomposition `E = K - K` (`DualAMSpace.exists_pos_sub_pos`), and associates to each
positive element `f : E` a finite regular Borel measure `A.posMeasure hf` on the compact Stone
space `A.StoneSpace` via the Riesz–Markov–Kakutani representation theorem.

## Main Definitions and Results

- `DualAMSpace.IsPos`: the dual cone `{f : E | ∀ u, A.le 0 u → 0 ≤ u f}`.
- `DualAMSpace.isPos_iff_unit_eq_norm`: `A.IsPos f ↔ A.unit f = ‖f‖`.
- `DualAMSpace.exists_pos_sub_pos`: every `f : E` decomposes as `f = f₁ - f₂` with `A.IsPos f₁`,
  `A.IsPos f₂`, and `‖f‖ = ‖f₁‖ + ‖f₂‖`.
- `DualAMSpace.posMeasure`: the finite regular Borel measure on `A.StoneSpace` representing
  `g ↦ A.kakutaniEquiv.symm g f` for `A.IsPos f`.
- `DualAMSpace.integral_posMeasure`, `DualAMSpace.posMeasure_clopen_toReal`,
  `DualAMSpace.posMeasure_lProj`, `DualAMSpace.posMeasure_add`, `DualAMSpace.posMeasure_smul`,
  and `DualAMSpace.exists_clopen_symmDiff_lt`.

## References

- S. Kakutani, *Concrete representation of abstract $(L)$-spaces and the mean ergodic theorem*,
  Annals of Mathematics (2) 42 (1941), 523–537.
- H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*,
  Grundlehren der mathematischen Wissenschaften 208, Springer, 1974.
- J. Lindenstrauss, *Extension of Compact Operators*,
  Memoirs of the American Mathematical Society 48, 1964.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Analysis.Normed.L1Predual

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section PositiveCone

variable (A : DualAMSpace E)

/-- The positive cone in the predual `E`: elements `f : E` that evaluate nonnegatively on the
positive cone of the dual AM-space `(StrongDual ℝ E, A)`. -/
@[expose] def DualAMSpace.IsPos (f : E) : Prop :=
  ∀ u : StrongDual ℝ E, A.le 0 u → 0 ≤ u f

@[simp]
lemma DualAMSpace.isPos_zero : A.IsPos 0 := fun u _ ↦ by rw [map_zero]

lemma DualAMSpace.isPos_add {f g : E} (hf : A.IsPos f) (hg : A.IsPos g) :
    A.IsPos (f + g) := fun u hu ↦ by
  rw [map_add]
  exact add_nonneg (hf u hu) (hg u hu)

lemma DualAMSpace.isPos_smul {c : ℝ} (hc : 0 ≤ c) {f : E} (hf : A.IsPos f) :
    A.IsPos (c • f) := fun u hu ↦ by
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg hc (hf u hu)

lemma DualAMSpace.isPos_lProj [CompleteSpace E] (p : A.Comp) {f : E} (hf : A.IsPos f) :
    A.IsPos (A.lProj p f) := fun u hu ↦ by
  rw [← A.mProj_apply_eq]
  exact hf (A.mProj p u) (A.mProj_nonneg p hu)

lemma DualAMSpace.isPos_sub_lProj [CompleteSpace E] (p : A.Comp) {f : E} (hf : A.IsPos f) :
    A.IsPos (f - A.lProj p f) := by
  rw [← A.lProj_compl p f]
  exact A.isPos_lProj (A.compCompl p) hf

lemma DualAMSpace.isPos_iff_unit_eq_norm (f : E) : A.IsPos f ↔ A.unit f = ‖f‖ := by
  constructor
  · intro hf
    refine _root_.le_antisymm ?_ ?_
    · calc A.unit f
        _ ≤ ‖A.unit f‖ := le_abs_self _
        _ ≤ ‖A.unit‖ * ‖f‖ := A.unit.le_opNorm f
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (A.comp_norm_le_one A.compUnit) (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    · obtain ⟨u, hu_norm, hu_val⟩ := exists_dual_vector'' ℝ f
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hu_val
      have hle : A.le u A.unit := by
        simpa only [one_smul] using ((A.norm_le_iff u zero_le_one).mp hu_norm).2
      have hdiff : 0 ≤ (A.unit - u) f := hf (A.unit - u) (A.le_iff_sub_nonneg.mp hle)
      have hsub : (A.unit - u) f = A.unit f - u f := rfl
      rw [hsub, hu_val] at hdiff
      linarith
  · intro hunit u hu
    let M : ℝ := ‖u‖ + 1
    have hMpos : 0 < M := by positivity
    let v : StrongDual ℝ E := M⁻¹ • u
    have hv0 : A.le 0 v := by
      simpa only [smul_zero] using A.le_smul (inv_nonneg.mpr hMpos.le) hu
    have hv_norm : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos)]
      exact (inv_mul_le_iff₀ hMpos).mpr (by dsimp only [M]; linarith)
    have hv_le : A.le v A.unit := by
      simpa only [one_smul] using ((A.norm_le_iff v zero_le_one).mp hv_norm).2
    let w : StrongDual ℝ E := (2 : ℝ) • v - A.unit
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [A.norm_le_iff w zero_le_one, one_smul]
      refine ⟨?_, ?_⟩
      · have h2v : A.le 0 ((2 : ℝ) • v) := by
          simpa only [smul_zero] using A.le_smul (by positivity : (0 : ℝ) ≤ 2) hv0
        have h1 := A.le_add_right h2v (-A.unit)
        simpa only [zero_add, ← sub_eq_add_neg, zero_sub, neg_smul, one_smul] using h1
      · have h2v : A.le ((2 : ℝ) • v) ((2 : ℝ) • A.unit) :=
          A.le_smul (by positivity : (0 : ℝ) ≤ 2) hv_le
        have h1 := A.le_add_right h2v (-A.unit)
        have hrhs : (2 : ℝ) • A.unit + -A.unit = A.unit := by module
        rwa [← sub_eq_add_neg, hrhs] at h1
    have hw_ge : -‖f‖ ≤ w f := by
      have habs : |w f| ≤ ‖f‖ := by
        calc |w f| = ‖w f‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖w‖ * ‖f‖ := w.le_opNorm f
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg f)
          _ = ‖f‖ := one_mul _
      exact (abs_le.mp habs).1
    have hwf : w f = 2 * v f - ‖f‖ := by
      change (2 : ℝ) * v f - A.unit f = 2 * v f - ‖f‖
      rw [hunit]
    have hv_nn : 0 ≤ v f := by linarith
    have hu_eq : u f = M * v f := by
      change u f = M * (M⁻¹ * u f)
      rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
    rw [hu_eq]
    exact mul_nonneg hMpos.le hv_nn

lemma DualAMSpace.isPos_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → E} {g : E}
    (hf : ∀ i, A.IsPos (f i)) (ht : Tendsto f l (𝓝 g)) : A.IsPos g := by
  intro u hu
  exact ge_of_tendsto (u.continuous.continuousAt.tendsto.comp ht)
    (Eventually.of_forall fun i ↦ hf i u hu)

/-- Every element of `E` admits an $L$-decomposition as a difference of two positive elements. -/
theorem DualAMSpace.exists_pos_sub_pos [CompleteSpace E] (f : E) :
    ∃ f₁ f₂ : E, A.IsPos f₁ ∧ A.IsPos f₂ ∧ f = f₁ - f₂ ∧ ‖f‖ = ‖f₁‖ + ‖f₂‖ := by
  obtain ⟨u, hu_norm, hu_val⟩ := exists_dual_vector'' ℝ f
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hu_val
  obtain ⟨p, hp_pos, hcp_neg⟩ := A.exists_comp_mProj_nonneg_nonpos u
  let u₁ : StrongDual ℝ E := A.mProj p u
  let u₂ : StrongDual ℝ E := -A.mProj (A.compCompl p) u
  have hu₁0 : A.le 0 u₁ := hp_pos
  have hu₂0 : A.le 0 u₂ := by
    simpa only [neg_zero] using A.le_neg hcp_neg
  have hu₁_norm : ‖u₁‖ ≤ 1 := (A.mProj_norm_le p u).trans hu_norm
  have hu₂_norm : ‖u₂‖ ≤ 1 := by
    dsimp only [u₂]
    rw [norm_neg]
    exact (A.mProj_norm_le (A.compCompl p) u).trans hu_norm
  let f₁ : E := A.lProj p f
  let f₂ : E := -A.lProj (A.compCompl p) f
  have hsub : f = f₁ - f₂ := by
    dsimp only [f₁, f₂]
    rw [A.lProj_compl]
    module
  have hnorm : ‖f‖ = ‖f₁‖ + ‖f₂‖ := by
    dsimp only [f₁, f₂]
    rw [norm_neg, A.lProj_compl]
    exact A.norm_eq_lProj_add p f
  have hval1_le : u₁ f₁ ≤ ‖f₁‖ := by
    calc u₁ f₁ ≤ ‖u₁ f₁‖ := le_abs_self _
      _ ≤ ‖u₁‖ * ‖f₁‖ := u₁.le_opNorm f₁
      _ ≤ 1 * ‖f₁‖ := mul_le_mul_of_nonneg_right hu₁_norm (norm_nonneg f₁)
      _ = ‖f₁‖ := one_mul _
  have hval2_le : u₂ f₂ ≤ ‖f₂‖ := by
    calc u₂ f₂ ≤ ‖u₂ f₂‖ := le_abs_self _
      _ ≤ ‖u₂‖ * ‖f₂‖ := u₂.le_opNorm f₂
      _ ≤ 1 * ‖f₂‖ := mul_le_mul_of_nonneg_right hu₂_norm (norm_nonneg f₂)
      _ = ‖f₂‖ := one_mul _
  have hsum_val : u₁ f₁ + u₂ f₂ = ‖f₁‖ + ‖f₂‖ := by
    have h1 : u₁ f₁ = (A.mProj p u) f := by
      dsimp only [u₁, f₁]
      rw [← A.mProj_apply_eq, A.mProj_idem]
    have h2 : u₂ f₂ = (A.mProj (A.compCompl p) u) f := by
      dsimp only [u₂, f₂]
      change -(A.mProj (A.compCompl p) u) (-A.lProj (A.compCompl p) f) = _
      rw [map_neg, neg_neg, ← A.mProj_apply_eq, A.mProj_idem]
    have hadd : (A.mProj p u) f + (A.mProj (A.compCompl p) u) f = u f := by
      have := congrArg (fun v : StrongDual ℝ E ↦ v f) (A.mProj_add_compl p u)
      exact this
    rw [h1, h2, hadd, hu_val, hnorm]
  have hu₁_eq : u₁ f₁ = ‖f₁‖ := by linarith
  have hu₂_eq : u₂ f₂ = ‖f₂‖ := by linarith
  have hpos_of : ∀ (q : A.Comp) (v : StrongDual ℝ E) (g : E),
      A.le 0 v → ‖v‖ ≤ 1 → A.mProj q v = v → A.lProj q g = g → v g = ‖g‖ → A.IsPos g := by
    intro q v g hv0 hv_norm hvq hgq hvg
    rw [A.isPos_iff_unit_eq_norm]
    refine _root_.le_antisymm ?_ ?_
    · calc A.unit g ≤ ‖A.unit g‖ := le_abs_self _
        _ ≤ ‖A.unit‖ * ‖g‖ := A.unit.le_opNorm g
        _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (A.comp_norm_le_one A.compUnit) (norm_nonneg g)
        _ = ‖g‖ := one_mul _
    · have hv_le : A.le v q.val := by
        have h1 : A.le v A.unit := by
          simpa only [one_smul] using ((A.norm_le_iff v zero_le_one).mp hv_norm).2
        have h2 := A.mProj_mono q h1
        rwa [hvq, A.mProj_unit] at h2
      let w : StrongDual ℝ E := (2 : ℝ) • v - q.val
      have hw_norm : ‖w‖ ≤ 1 := by
        rw [A.norm_le_iff w zero_le_one, one_smul]
        refine ⟨?_, ?_⟩
        · have h2v : A.le 0 ((2 : ℝ) • v) := by
            simpa only [smul_zero] using A.le_smul (by positivity : (0 : ℝ) ≤ 2) hv0
          have h1 := A.le_add h2v (A.le_neg q.property.2.1)
          simpa only [zero_add, ← sub_eq_add_neg, zero_sub, neg_smul, one_smul] using h1
        · have h2v : A.le ((2 : ℝ) • v) ((2 : ℝ) • q.val) :=
            A.le_smul (by positivity : (0 : ℝ) ≤ 2) hv_le
          have h1 := A.le_add_right h2v (-q.val)
          have hrhs : (2 : ℝ) • q.val + -q.val = q.val := by module
          rw [← sub_eq_add_neg, hrhs] at h1
          exact A.le_trans h1 q.property.2.1
      have hqg : q.val g = A.unit g := by
        rw [← A.mProj_unit q, A.mProj_apply_eq, hgq]
      have hwg_le : w g ≤ ‖g‖ := by
        calc w g ≤ ‖w g‖ := le_abs_self _
          _ ≤ ‖w‖ * ‖g‖ := w.le_opNorm g
          _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg g)
          _ = ‖g‖ := one_mul _
      have hwg_eq : w g = 2 * ‖g‖ - A.unit g := by
        change (2 : ℝ) * v g - q.val g = 2 * ‖g‖ - A.unit g
        rw [hvg, hqg]
      linarith
  have hf₁_pos : A.IsPos f₁ :=
    hpos_of p u₁ f₁ hu₁0 hu₁_norm (A.mProj_idem p u) (A.lProj_idem p f) hu₁_eq
  have hf₂_pos : A.IsPos f₂ := by
    refine hpos_of (A.compCompl p) u₂ f₂ hu₂0 hu₂_norm ?_ ?_ hu₂_eq
    · dsimp only [u₂]; rw [map_neg, A.mProj_idem]
    · dsimp only [f₂]; rw [map_neg, A.lProj_idem]
  exact ⟨f₁, f₂, hf₁_pos, hf₂_pos, hsub, hnorm⟩

end PositiveCone

section RegularMeasures

variable (A : DualAMSpace E)

instance : MeasurableSpace A.StoneSpace := borel A.StoneSpace

instance : BorelSpace A.StoneSpace := ⟨rfl⟩

/-- The positive linear functional on `C_c(A.StoneSpace, ℝ)` induced by a positive element `f : E`
via the Kakutani isomorphism `A.kakutaniEquiv : StrongDual ℝ E ≃ₗᵢ[ℝ] C(A.StoneSpace, ℝ)`. -/
noncomputable def DualAMSpace.posFunctional {f : E} (hf : A.IsPos f) :
    C_c(A.StoneSpace, ℝ) →ₚ[ℝ] ℝ where
  toFun g := A.kakutaniEquiv.symm g.toContinuousMap f
  map_add' g₁ g₂ := by
    have hadd : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap := rfl
    rw [hadd, map_add]
    rfl
  map_smul' c g := by
    have hsm : (c • g).toContinuousMap = c • g.toContinuousMap := rfl
    rw [hsm, map_smul]
    rfl
  monotone' g₁ g₂ hle := by
    have hsub : A.le (A.kakutaniEquiv.symm g₁.toContinuousMap)
        (A.kakutaniEquiv.symm g₂.toContinuousMap) := by
      rw [A.kakutaniEquiv_le_iff]
      intro φ
      simp only [LinearIsometryEquiv.apply_symm_apply]
      exact hle φ
    have h0 := hf _ (A.le_iff_sub_nonneg.mp hsub)
    have hval : (A.kakutaniEquiv.symm g₂.toContinuousMap -
        A.kakutaniEquiv.symm g₁.toContinuousMap) f =
        A.kakutaniEquiv.symm g₂.toContinuousMap f -
        A.kakutaniEquiv.symm g₁.toContinuousMap f := rfl
    rw [hval] at h0
    linarith

/-- The finite regular Borel measure on `A.StoneSpace` representing a positive element `f : E`. -/
noncomputable def DualAMSpace.posMeasure {f : E} (hf : A.IsPos f) : Measure A.StoneSpace :=
  RealRMK.rieszMeasure (A.posFunctional hf)

instance DualAMSpace.regular_posMeasure {f : E} (hf : A.IsPos f) : (A.posMeasure hf).Regular :=
  RealRMK.regular_rieszMeasure (A.posFunctional hf)

instance DualAMSpace.isFiniteMeasure_posMeasure {f : E} (hf : A.IsPos f) :
    IsFiniteMeasure (A.posMeasure hf) :=
  ⟨isCompact_univ.measure_lt_top⟩

private def toCompactlySupported (g : C(A.StoneSpace, ℝ)) : C_c(A.StoneSpace, ℝ) :=
  ⟨g, HasCompactSupport.of_compactSpace g⟩

lemma DualAMSpace.integral_posMeasure {f : E} (hf : A.IsPos f) (u : StrongDual ℝ E) :
    ∫ φ, A.kakutaniEquiv u φ ∂(A.posMeasure hf) = u f := by
  have h := RealRMK.integral_rieszMeasure (A.posFunctional hf)
    (toCompactlySupported A (A.kakutaniEquiv u))
  change ∫ φ, A.kakutaniEquiv u φ ∂(A.posMeasure hf) =
    A.kakutaniEquiv.symm (A.kakutaniEquiv u) f at h
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

lemma DualAMSpace.posMeasure_univ_toReal {f : E} (hf : A.IsPos f) :
    (A.posMeasure hf univ).toReal = ‖f‖ := by
  have h1 := A.integral_posMeasure hf A.unit
  have h2 : ∫ φ, A.kakutaniEquiv A.unit φ ∂(A.posMeasure hf) =
      (A.posMeasure hf univ).toReal := by
    simp only [A.kakutaniEquiv_unit, integral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [h2, (A.isPos_iff_unit_eq_norm f).mp hf] at h1
  exact h1

lemma DualAMSpace.posMeasure_clopen_toReal [CompleteSpace E] {f : E} (hf : A.IsPos f)
    (p : A.Comp) : (A.posMeasure hf (A.clopen p)).toReal = ‖A.lProj p f‖ := by
  have h1 := A.integral_posMeasure hf p.val
  have hfun : (fun φ : A.StoneSpace ↦ A.kakutaniEquiv p.val φ) = (A.clopen p).indicator 1 := by
    ext φ
    rw [A.kakutaniEquiv_apply_comp]
    by_cases hφ : φ.val p = true
    · have hmem : φ ∈ A.clopen p := hφ
      rw [Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_left hφ]
    · have hmem : φ ∉ A.clopen p := hφ
      rw [Set.indicator_of_notMem hmem, ite_eq_right fun h ↦ (hφ h).elim]
  rw [hfun, integral_indicator_one (A.isOpen_clopen p).measurableSet, measureReal_def] at h1
  have hp_eq : p.val f = ‖A.lProj p f‖ := by
    rw [← A.mProj_unit p, A.mProj_apply_eq, (A.isPos_iff_unit_eq_norm _).mp (A.isPos_lProj p hf)]
  rw [hp_eq] at h1
  exact h1

lemma DualAMSpace.posMeasure_eq_zero_iff {f : E} (hf : A.IsPos f) :
    A.posMeasure hf = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hnorm : ‖f‖ = 0 := by
      rw [← A.posMeasure_univ_toReal hf, h0]
      simp
    exact norm_eq_zero.mp hnorm
  · rintro rfl
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    dsimp only [DualAMSpace.posMeasure]
    rw [RealRMK.integral_rieszMeasure]
    change A.kakutaniEquiv.symm g.toContinuousMap 0 = ∫ φ, g φ ∂(0 : Measure A.StoneSpace)
    rw [map_zero, integral_zero_measure]

private lemma regular_add {μ ν : Measure A.StoneSpace} [μ.Regular] [ν.Regular] :
    (μ + ν).Regular := by
  have _ : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have _ : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  have _ : IsFiniteMeasure (μ + ν) := inferInstance
  have houter : (μ + ν).OuterRegular := by
    refine ⟨fun s _ r hr ↦ ?_⟩
    rw [FunLike.coe_add, Pi.add_apply] at hr
    have hμ_lt : μ s < ⊤ := measure_lt_top μ s
    have hν_lt : ν s < ⊤ := measure_lt_top ν s
    have hδ : 0 < r - (μ s + ν s) := tsub_pos_of_lt hr
    have hε : 0 < (r - (μ s + ν s)) / 2 := ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩
    set ε := min ((r - (μ s + ν s)) / 2) 1
    have hε_pos : 0 < ε := lt_min hε zero_lt_one
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have hε_lt : ε < ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
    obtain ⟨U₁, hsU₁, hU₁o, hU₁lt⟩ := s.exists_isOpen_lt_add hμ_lt.ne hε_ne
    obtain ⟨U₂, hsU₂, hU₂o, hU₂lt⟩ := s.exists_isOpen_lt_add hν_lt.ne hε_ne
    refine ⟨U₁ ∩ U₂, subset_inter hsU₁ hsU₂, hU₁o.inter hU₂o, ?_⟩
    rw [FunLike.coe_add, Pi.add_apply]
    calc μ (U₁ ∩ U₂) + ν (U₁ ∩ U₂)
      _ ≤ μ U₁ + ν U₂ :=
          add_le_add (measure_mono inter_subset_left) (measure_mono inter_subset_right)
      _ < (μ s + ε) + (ν s + ε) := ENNReal.add_lt_add hU₁lt hU₂lt
      _ = (μ s + ν s) + (ε + ε) := by ring
      _ ≤ (μ s + ν s) + (r - (μ s + ν s)) := by
        gcongr
        calc ε + ε ≤ (r - (μ s + ν s)) / 2 + (r - (μ s + ν s)) / 2 :=
              add_le_add (min_le_left _ _) (min_le_left _ _)
          _ = r - (μ s + ν s) := ENNReal.add_halves _
      _ = r := add_tsub_cancel_of_le hr.le
  refine ⟨fun U hU r hr ↦ ?_⟩
  rw [FunLike.coe_add, Pi.add_apply] at hr
  have hμ_lt : μ U < ⊤ := measure_lt_top μ U
  have hν_lt : ν U < ⊤ := measure_lt_top ν U
  have hδ : 0 < (μ U + ν U) - r := tsub_pos_of_lt hr
  have hε : 0 < ((μ U + ν U) - r) / 2 := ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩
  set ε := min (((μ U + ν U) - r) / 2) 1
  have hε_ne : ε ≠ 0 := (lt_min hε zero_lt_one).ne'
  obtain ⟨K₁, hK₁U, hK₁c, hK₁lt⟩ := hU.measurableSet.exists_isCompact_sdiff_lt hμ_lt.ne hε_ne
  obtain ⟨K₂, hK₂U, hK₂c, hK₂lt⟩ := hU.measurableSet.exists_isCompact_sdiff_lt hν_lt.ne hε_ne
  refine ⟨K₁ ∪ K₂, union_subset hK₁U hK₂U, hK₁c.union hK₂c, ?_⟩
  rw [FunLike.coe_add, Pi.add_apply]
  have hμK : μ U < μ K₁ + ε := by
    have hsplit : μ U = μ K₁ + μ (U \ K₁) := by
      rw [add_comm, measure_sdiff hK₁U hK₁c.measurableSet.nullMeasurableSet
        (measure_lt_top μ K₁).ne, tsub_add_cancel_of_le (measure_mono hK₁U)]
    rw [hsplit]
    exact ENNReal.add_lt_add_left (measure_lt_top μ K₁).ne hK₁lt
  have hνK : ν U < ν K₂ + ε := by
    have hsplit : ν U = ν K₂ + ν (U \ K₂) := by
      rw [add_comm, measure_sdiff hK₂U hK₂c.measurableSet.nullMeasurableSet
        (measure_lt_top ν K₂).ne, tsub_add_cancel_of_le (measure_mono hK₂U)]
    rw [hsplit]
    exact ENNReal.add_lt_add_left (measure_lt_top ν K₂).ne hK₂lt
  have hsum_lt : μ U + ν U < (μ (K₁ ∪ K₂) + ν (K₁ ∪ K₂)) + (ε + ε) := by
    calc μ U + ν U < (μ K₁ + ε) + (ν K₂ + ε) := ENNReal.add_lt_add hμK hνK
      _ = (μ K₁ + ν K₂) + (ε + ε) := by ring
      _ ≤ (μ (K₁ ∪ K₂) + ν (K₁ ∪ K₂)) + (ε + ε) := by
        gcongr
        · exact subset_union_left
        · exact subset_union_right
  have h2ε : ε + ε ≤ (μ U + ν U) - r := by
    calc ε + ε ≤ ((μ U + ν U) - r) / 2 + ((μ U + ν U) - r) / 2 :=
          add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = (μ U + ν U) - r := ENNReal.add_halves _
  have h2ε_ne : ε + ε ≠ ⊤ := by
    have hε_lt : ε < ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
    exact (ENNReal.add_lt_top.mpr ⟨hε_lt, hε_lt⟩).ne
  have hle_sum : r + (ε + ε) ≤ μ U + ν U := by
    calc r + (ε + ε) ≤ r + ((μ U + ν U) - r) := add_le_add le_rfl h2ε
      _ = μ U + ν U := add_tsub_cancel_of_le hr.le
  exact (ENNReal.add_lt_add_iff_right h2ε_ne).mp (hle_sum.trans_lt hsum_lt)

lemma DualAMSpace.posMeasure_lProj [CompleteSpace E] {f : E} (hf : A.IsPos f) (p : A.Comp) :
    A.posMeasure (A.isPos_lProj p hf) = (A.posMeasure hf).restrict (A.clopen p) := by
  have hreg : ((A.posMeasure hf).restrict (A.clopen p)).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_lt_top _ _).ne
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  let u : StrongDual ℝ E := A.kakutaniEquiv.symm g.toContinuousMap
  have hgu : ∀ φ : A.StoneSpace, g φ = A.kakutaniEquiv u φ := fun φ ↦ by
    dsimp only [u]
    exact (congrArg (fun h : C(A.StoneSpace, ℝ) ↦ h φ)
      (A.kakutaniEquiv.apply_symm_apply g.toContinuousMap)).symm
  have h1 : ∫ φ, g φ ∂(A.posMeasure (A.isPos_lProj p hf)) = u (A.lProj p f) := by
    rw [show (fun φ ↦ g φ) = (fun φ ↦ A.kakutaniEquiv u φ) from funext hgu]
    exact A.integral_posMeasure (A.isPos_lProj p hf) u
  have h2 : ∫ φ, g φ ∂((A.posMeasure hf).restrict (A.clopen p)) = (A.mProj p u) f := by
    rw [← A.integral_posMeasure hf (A.mProj p u),
      ← integral_indicator (A.isOpen_clopen p).measurableSet]
    congr 1
    ext φ
    rw [A.kakutaniEquiv_mProj]
    by_cases hφ : φ.val p = true
    · have hmem : φ ∈ A.clopen p := hφ
      rw [Set.indicator_of_mem hmem, ite_eq_left hφ, hgu φ]
    · have hmem : φ ∉ A.clopen p := hφ
      rw [Set.indicator_of_notMem hmem, ite_eq_right fun h ↦ (hφ h).elim]
  rw [h1, h2, A.mProj_apply_eq]

lemma DualAMSpace.posMeasure_add {f g : E} (hf : A.IsPos f) (hg : A.IsPos g) :
    A.posMeasure (A.isPos_add hf hg) = A.posMeasure hf + A.posMeasure hg := by
  have hreg : (A.posMeasure hf + A.posMeasure hg).Regular := regular_add A
  refine Measure.ext_of_integral_eq_on_compactlySupported fun h ↦ ?_
  have hint_f : Integrable h (A.posMeasure hf) :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  have hint_g : Integrable h (A.posMeasure hg) :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  rw [integral_add_measure hint_f hint_g]
  dsimp only [DualAMSpace.posMeasure]
  rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
  change A.kakutaniEquiv.symm h.toContinuousMap (f + g) =
    A.kakutaniEquiv.symm h.toContinuousMap f + A.kakutaniEquiv.symm h.toContinuousMap g
  rw [map_add]

lemma DualAMSpace.posMeasure_smul {c : ℝ} (hc : 0 ≤ c) {f : E} (hf : A.IsPos f) :
    A.posMeasure (A.isPos_smul hc hf) = ENNReal.ofReal c • A.posMeasure hf := by
  have hreg : (ENNReal.ofReal c • A.posMeasure hf).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun h ↦ ?_
  dsimp only [DualAMSpace.posMeasure]
  rw [RealRMK.integral_rieszMeasure, integral_smul_measure, RealRMK.integral_rieszMeasure,
    ENNReal.toReal_ofReal hc]
  change A.kakutaniEquiv.symm h.toContinuousMap (c • f) =
    c • A.kakutaniEquiv.symm h.toContinuousMap f
  rw [map_smul]

/-- Every Borel measurable subset of `A.StoneSpace` can be approximated in symmetric difference
arbitrarily closely by a canonical clopen set `A.clopen p` with respect to `A.posMeasure hf`. -/
lemma DualAMSpace.exists_clopen_symmDiff_lt {f : E} (hf : A.IsPos f)
    {S : Set A.StoneSpace} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : A.Comp, (A.posMeasure hf (symmDiff S (A.clopen p))).toReal < ε := by
  let μ := A.posMeasure hf
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨U, hSU, hUo, _, hUdiff⟩ := hS.exists_isOpen_sdiff_lt (measure_lt_top μ S).ne hδ
  obtain ⟨K, hKS, hKc, hKdiff⟩ := hS.exists_isCompact_sdiff_lt (measure_lt_top μ S).ne hδ
  have hcov : ∀ φ : A.StoneSpace, φ ∈ K → ∃ p : A.Comp, φ ∈ A.clopen p ∧ A.clopen p ⊆ U :=
    fun φ hφ ↦ A.exists_clopen_subset_of_isOpen hUo (hSU (hKS hφ))
  choose pcomp hp_mem hp_sub using fun φ : K ↦ hcov φ.val φ.property
  have hKcov : K ⊆ ⋃ φ : K, A.clopen (pcomp φ) := fun φ hφ ↦
    mem_iUnion.mpr ⟨⟨φ, hφ⟩, hp_mem ⟨φ, hφ⟩⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun φ : K ↦ A.clopen (pcomp φ))
    (fun φ ↦ A.isOpen_clopen (pcomp φ)) hKcov
  have hfold : ∀ (t : Finset K),
      ∃ p : A.Comp, A.clopen p = ⋃ φ ∈ t, A.clopen (pcomp φ) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨A.compZero, by simp [A.clopen_zero]⟩
    | @insert a v _ ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨A.compSup (pcomp a) r, ?_⟩
      rw [A.clopen_sup, hr]
      ext ψ; simp [Finset.mem_insert]
  obtain ⟨p, hp_clopen⟩ := hfold s
  have hKp : K ⊆ A.clopen p := by rw [hp_clopen]; exact hs
  have hpU : A.clopen p ⊆ U := by
    rw [hp_clopen]
    exact iUnion₂_subset fun φ _ ↦ hp_sub φ
  have hsymm_sub : symmDiff S (A.clopen p) ⊆ (U \ S) ∪ (S \ K) := by
    intro φ hφ
    rw [symmDiff_def] at hφ
    rcases hφ with ⟨hφS, hφnp⟩ | ⟨hφp, hφnS⟩
    · exact Or.inr ⟨hφS, fun hφK ↦ hφnp (hKp hφK)⟩
    · exact Or.inl ⟨hpU hφp, hφnS⟩
  have hlt : μ (symmDiff S (A.clopen p)) < ENNReal.ofReal ε := by
    calc μ (symmDiff S (A.clopen p))
      _ ≤ μ ((U \ S) ∪ (S \ K)) := measure_mono hsymm_sub
      _ ≤ μ (U \ S) + μ (S \ K) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hUdiff hKdiff
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  refine ⟨p, ?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
  exact hlt

end RegularMeasures

end PaperLib.Analysis.Normed.L1Predual
