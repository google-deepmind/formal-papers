/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace

import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Riemannian Volume Integration and Diagonal Wedge Algebra

Foundational integration and multilinear algebra identities for Kähler geometry:

1. **Riemannian volume-form integration**:
   `TauCeti.topFormRatio`, `TauCeti.continuous_topFormRatio`, and
   `TauCeti.integralTopForm_eq_integral_topFormRatio`.
2. **Diagonal wedge master formula and corollaries**:
   `TauCeti.interleave`, `TauCeti.IsDiagTwoForm`,
   `TauCeti.pairedWedge_isDiag_apply_interleave`,
   `TauCeti.wedgePow_apply_interleave_of_isDiag`,
   `TauCeti.pairedWedge_wedgePow_apply_interleave_of_isDiag`,
   `TauCeti.pairedWedge_self_wedgePow_apply_interleave_of_isDiag`, and
   `TauCeti.pairedWedge_wedgePow_wedgePow_nonneg_of_isDiag`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Finset Function MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### Part 1: Riemannian volume-form integration and top-form ratio -/

section VolumeIntegration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  {m : ℕ}

omit [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
/-- The pointwise ratio `Ω / dVol_g` of a rough top form to the Riemannian volume form, defined by
evaluating `Ω` on a reindexed standard orthonormal frame with orientation sign. -/
def topFormRatio (o : Manifold.Orientation I M (Fin m)) (Ω : RoughForm I M ℝ m) (x : M) : ℝ := by
  classical
  let _ := o.fact_finrank_tangentSpace x
  let b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (o.fact_finrank_tangentSpace x).out)
  exact if b.toBasis.orientation = o.orientationAt x then Ω x b else -(Ω x b)

omit [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem topFormRatio_zero (o : Manifold.Orientation I M (Fin m)) (x : M) :
    topFormRatio o (0 : RoughForm I M ℝ m) x = 0 := by
  simp [topFormRatio]

omit [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem topFormRatio_smul (o : Manifold.Orientation I M (Fin m)) (c : ℝ)
    (Ω : RoughForm I M ℝ m) (x : M) :
    topFormRatio o (c • Ω) x = c * topFormRatio o Ω x := by
  simp only [topFormRatio, Pi.smul_apply, smul_apply, smul_eq_mul]
  split_ifs <;> ring

omit [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
/-- Every top-degree rough form equals `topFormRatio o Ω • riemannianVolumeForm o`. -/
theorem eq_topFormRatio_smul_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m))
    (Ω : RoughForm I M ℝ m) (x : M) :
    Ω x = topFormRatio o Ω x • riemannianVolumeForm o x := by
  let _ := o.fact_finrank_tangentSpace x
  let b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (o.fact_finrank_tangentSpace x).out)
  have htop : ∀ η₁ η₂ : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ, η₁ b = η₂ b → η₁ = η₂ := by
    intro η₁ η₂ h
    have h0 : (η₁ - η₂) b.toBasis = 0 := by
      simp only [sub_apply, OrthonormalBasis.coe_toBasis, h, sub_self]
    exact sub_eq_zero.mp ((ContinuousAlternatingMap.map_basis_eq_zero_iff (η₁ - η₂) b.toBasis).mp
      h0)
  refine htop _ _ ?_
  rw [smul_apply, smul_eq_mul]
  dsimp only [topFormRatio]
  split_ifs with h
  · rw [riemannianVolumeForm_apply_orthonormal o x b h, mul_one]
  · rw [riemannianVolumeForm_apply_orthonormal_of_opposite o x b h]; ring

omit [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
/-- Evaluating `Ω` on any positively oriented orthonormal basis gives `topFormRatio o Ω x`. -/
theorem topFormRatio_eq_apply_of_orthonormal (o : Manifold.Orientation I M (Fin m))
    (Ω : RoughForm I M ℝ m) (x : M) (b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x))
    (hb : b.toBasis.orientation = o.orientationAt x) :
    topFormRatio o Ω x = Ω x b := by
  have h := congrArg (fun (η : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) ↦ η b)
    (eq_topFormRatio_smul_riemannianVolumeForm o Ω x)
  rw [smul_apply, smul_eq_mul,
    riemannianVolumeForm_apply_orthonormal o x b hb, mul_one] at h
  exact h.symm

/-- For a continuous top form `Ω`, its volume-form ratio `topFormRatio o Ω` is continuous on `M`. -/
theorem continuous_topFormRatio (o : Manifold.Orientation I M (Fin m))
    {Ω : RoughForm I M ℝ m} (hΩ : IsSmoothForm I (0 : WithTop ℕ∞) Ω) :
    Continuous (topFormRatio o Ω) := by
  let _ : IsManifold I ((0 : WithTop ℕ∞) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  rw [continuous_iff_continuousAt]
  intro x
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let σ : Fin (Module.finrank ℝ E) ≃ Fin m := finCongr hm
  obtain ⟨c, hc, hev⟩ := exists_eventually_riemannianVolumeForm_chartLocalFrame_eq o σ x
  have hcne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hframe_cont : ContinuousAt
      (fun y ↦ Ω y (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y)) x := by
    have hΩc := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hΩ) x
      (fun i ↦ Module.finBasis ℝ E (σ.symm i))
    have hcont : ContinuousAt
        (fun y ↦ Ω y (fun i ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y
          (Module.finBasis ℝ E (σ.symm i)))) x := hΩc.continuousAt
    refine hcont.congr ?_
    filter_upwards with y
    congr 1; funext i
    exact (Riemannian.Tensor.chartLocalFrame_eq_symmL (I := I) x y (σ.symm i)).symm
  have hdens_cont : ContinuousAt (fun y ↦ c * chartVolumeDensity (I := I) x y) x := by
    refine continuousAt_const.mul ?_
    have hcd := (contMDiffOn_chartVolumeDensity (I := I) (n := 0) x).contMDiffAt
      ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    exact hcd.continuousAt
  have hdens_ne : c * chartVolumeDensity (I := I) x x ≠ 0 :=
    mul_ne_zero hcne (chartVolumeDensity_pos (I := I) x (mem_chart_source H x)).ne'
  refine (hframe_cont.div hdens_cont hdens_ne).congr ?_
  filter_upwards [hev, (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hys
  have hval := congrArg (fun (η : TangentSpace I y [⋀^Fin m]→L[ℝ] ℝ) ↦
      η (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y))
    (eq_topFormRatio_smul_riemannianVolumeForm o Ω y)
  rw [smul_apply, smul_eq_mul, hy] at hval
  have hdne : c * chartVolumeDensity (I := I) x y ≠ 0 :=
    mul_ne_zero hcne (chartVolumeDensity_pos (I := I) x hys).ne'
  change (Ω y (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y)) /
      (c * chartVolumeDensity (I := I) x y) = topFormRatio o Ω y
  rw [hval, mul_div_cancel_right₀ _ hdne]

/-- The top-form integral of any continuous top form equals the Riemannian integral of its ratio
`topFormRatio o Ω`. -/
theorem integralTopForm_eq_integral_topFormRatio [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin m))
    {Ω : RoughForm I M ℝ m} (hΩ : IsSmoothForm I (0 : WithTop ℕ∞) Ω) :
    integralTopForm o Ω = ∫ x, topFormRatio o Ω x ∂riemannianVolume I M := by
  have heq : Ω = fun x ↦ topFormRatio o Ω x • riemannianVolumeForm o x :=
    funext fun x ↦ eq_topFormRatio_smul_riemannianVolumeForm o Ω x
  conv_lhs => rw [heq]
  exact integralTopForm_smul_riemannianVolumeForm o (continuous_topFormRatio o hΩ)
    (HasCompactSupport.of_compactSpace _)

end VolumeIntegration

/-! ### Part 2: Diagonal wedge master formula and corollaries -/

section DiagonalWedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Cast a continuous alternating map across an equality of degrees `a = b`. -/
def castAlt {a b : ℕ} (h : a = b) (η : V [⋀^Fin a]→L[ℝ] ℝ) : V [⋀^Fin b]→L[ℝ] ℝ :=
  h ▸ η

@[simp]
theorem castAlt_apply {a b : ℕ} (h : a = b) (η : V [⋀^Fin a]→L[ℝ] ℝ) (v : Fin b → V) :
    castAlt h η v = η (v ∘ Fin.cast h) := by
  subst h; rfl

/-- The interleaved `2 * n`-tuple `(b (0, 0), b (0, 1), …, b (n - 1, 0), b (n - 1, 1))`. -/
def interleave {n : ℕ} (b : Fin n × Fin 2 → V) : Fin (2 * n) → V :=
  fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] in
@[simp]
theorem interleave_apply {n : ℕ} (b : Fin n × Fin 2 → V) (r : Fin (2 * n)) :
    interleave b r = b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)) := rfl

/-- Predicate asserting that a real `2`-form `η` is diagonal on the paired family `b` with
diagonal entries `ν : Fin n → ℝ`. -/
def IsDiagTwoForm {n : ℕ} (b : Fin n × Fin 2 → V) (η : V [⋀^Fin 2]→L[ℝ] ℝ) (ν : Fin n → ℝ) :
    Prop :=
  (∀ i j, η ![b (i, 0), b (j, 0)] = 0) ∧
    (∀ i j, η ![b (i, 1), b (j, 1)] = 0) ∧
    (∀ i j, η ![b (i, 0), b (j, 1)] = if i = j then ν i else 0)

@[simp]
theorem isDiagTwoForm_zero {n : ℕ} (b : Fin n × Fin 2 → V) :
    IsDiagTwoForm b (0 : V [⋀^Fin 2]→L[ℝ] ℝ) (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩

private def basisCoordOneForm {ι : Type*} [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (b : Module.Basis ι ℝ V) (p : ι) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (b.coord p).toContinuousLinearMap

private lemma pairedWedge_basisCoordOneForm_apply {ι : Type*} [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (b : Module.Basis ι ℝ V) (p q : ι) (u v : V) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (basisCoordOneForm b p)
        (basisCoordOneForm b q) ![u, v] =
      b.coord p u * b.coord q v - b.coord p v * b.coord q u := by
  rw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
  rfl

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] in
private lemma update_pair_zero (u v w : V) : Function.update ![u, v] (0 : Fin 2) w = ![w, v] := by
  ext i; fin_cases i <;> rfl

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] in
private lemma update_pair_one (u v w : V) : Function.update ![u, v] (1 : Fin 2) w = ![u, w] := by
  ext i; fin_cases i <;> rfl

private theorem isDiagTwoForm_eq_sum [FiniteDimensional ℝ V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] {n : ℕ} (b : Module.Basis (Fin n × Fin 2) ℝ V)
    {η : V [⋀^Fin 2]→L[ℝ] ℝ} {ν : Fin n → ℝ} (hη : IsDiagTwoForm b η ν) :
    η = ∑ i : Fin n, ν i •
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (basisCoordOneForm b (i, 0)) (basisCoordOneForm b (i, 1)) := by
  let θ : V [⋀^Fin 2]→L[ℝ] ℝ := ∑ i : Fin n, ν i •
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (basisCoordOneForm b (i, 0)) (basisCoordOneForm b (i, 1))
  let mkBilin (α : V [⋀^Fin 2]→L[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ α ![u, v]
          map_add' := fun v₁ v₂ ↦ by
            have h := α.map_update_add ![u, v₁] (1 : Fin 2) v₁ v₂
            simpa only [update_pair_one] using h
          map_smul' := fun c v ↦ by
            have h := α.map_update_smul ![u, v] (1 : Fin 2) c v
            simpa only [update_pair_one, RingHom.id_apply, smul_eq_mul] using h }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have h := α.map_update_add ![u₁, v] (0 : Fin 2) u₁ u₂
        simpa only [update_pair_zero] using h
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        have h := α.map_update_smul ![u, v] (0 : Fin 2) c u
        simpa only [update_pair_zero, RingHom.id_apply, smul_eq_mul] using h }
  have hLR : mkBilin η = mkBilin θ := b.ext fun p ↦ b.ext fun q ↦ by
    rcases p with ⟨j, a⟩; rcases q with ⟨k, c⟩
    change η ![b (j, a), b (k, c)] = θ ![b (j, a), b (k, c)]
    simp only [θ, sum_apply, smul_apply,
      smul_eq_mul, pairedWedge_basisCoordOneForm_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
    fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp [hη.1 j k]
    · simp only [one_ne_zero, zero_ne_one, and_false, ite_false, mul_zero, sub_zero,
        and_true, mul_ite, mul_one]
      rw [hη.2.2 j k]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp only [hjk, ite_false]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [hjk]
        · simp [hij]
    · have hskew : η ![b (j, 1), b (k, 0)] = -η ![b (k, 0), b (j, 1)] := by
        have h := η.map_swap ![b (k, 0), b (j, 1)] (show (0 : Fin 2) ≠ 1 by decide)
        change η.toAlternatingMap ![b (j, 1), b (k, 0)] = -η.toAlternatingMap ![b (k, 0), b (j, 1)]
        rw [← h]; congr 1; funext r; fin_cases r <;> rfl
      rw [hskew, hη.2.2 k j]
      simp only [one_ne_zero, zero_ne_one, and_false, ite_false, zero_mul, zero_sub,
        and_true, mul_ite, mul_one, mul_neg]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp only [hkj, ite_false, neg_zero]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [hkj]
        · simp [hik]
    · simp [hη.2.1 j k]
  ext w
  rw [show w = ![w 0, w 1] from (FinVec.etaExpand_eq w).symm]
  exact LinearMap.congr_fun (LinearMap.congr_fun hLR (w 0)) (w 1)

private def moveToFrontPerm {m : ℕ} (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv m).trans ((Equiv.optionCongr (Equiv.refl (Fin m))).trans
    (finSuccEquiv' i).symm)

private lemma moveToFrontPerm_zero {m : ℕ} (i : Fin (m + 1)) : moveToFrontPerm i 0 = i := by
  simp [moveToFrontPerm]

private lemma moveToFrontPerm_succ {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    moveToFrontPerm i j.succ = i.succAbove j := by
  simp [moveToFrontPerm]

private lemma sign_prodCongr_refl_fin2 {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (Equiv.prodCongr p (Equiv.refl (Fin 2))) = 1 := by
  let e : Fin n × Fin 2 ≃ Fin n ⊕ Fin n :=
    { toFun := fun q ↦ if q.2 = 0 then Sum.inl q.1 else Sum.inr q.1
      invFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
      left_inv := fun ⟨i, a⟩ ↦ by fin_cases a <;> simp
      right_inv := fun s ↦ by rcases s with i | i <;> simp }
  have hconj : e.permCongr (Equiv.prodCongr p (Equiv.refl (Fin 2))) =
      Equiv.Perm.sumCongr p p := by
    ext s; rcases s with i | i <;> simp [e]
  rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr, Int.units_mul_self]

private lemma pairedWedge_castAlt_right {k l l' : ℕ} (h : l = l')
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + l') → V) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α (castAlt h β) v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β
        (v ∘ Fin.cast (congrArg (k + ·) h)) := by
  subst h; rfl

private lemma pairedWedge_castAlt_left {k k' l : ℕ} (h : k = k')
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k' + l) → V) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (castAlt h α) β v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β
        (v ∘ Fin.cast (congrArg (· + l) h)) := by
  subst h; rfl

private lemma compCLM_pair_eq {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (L : W →L[ℝ] V) (u v : W) :
    α.compContinuousLinearMap L ![u, v] = α ![L u, L v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext a; fin_cases a <;> rfl

/-- **Master diagonal wedge formula**: for any basis `b : Basis (Fin (m + 1) × Fin 2) ℝ V`, any
diagonal `2`-form `η` with eigenvalues `ν`, and any `(2 * m)`-form `Ω`, evaluating `η ∧ Ω` on
the interleaved tuple `interleave b` expands as the weighted sum over deleting one pair `(i, ·)`. -/
theorem pairedWedge_isDiag_apply_interleave [FiniteDimensional ℝ V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] {m : ℕ} (b : Module.Basis (Fin (m + 1) × Fin 2) ℝ V)
    {η : V [⋀^Fin 2]→L[ℝ] ℝ} {ν : Fin (m + 1) → ℝ} (hη : IsDiagTwoForm b η ν)
    (Ω : V [⋀^Fin (2 * m)]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η Ω
        (interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) =
      ∑ i : Fin (m + 1), ν i * Ω (interleave fun p : Fin m × Fin 2 ↦ b (i.succAbove p.1, p.2)) := by
  have hηsum := isDiagTwoForm_eq_sum b hη
  rw [hηsum, ContinuousAlternatingMap.pairedWedge_sum_left, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousAlternatingMap.pairedWedge_smul_left, smul_apply,
    smul_eq_mul]
  congr 1
  set ψ := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (basisCoordOneForm b (i, 0)) (basisCoordOneForm b (i, 1))) Ω
  let e : Fin (m + 1) × Fin 2 ≃ Fin (2 + 2 * m) :=
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2))).trans
      (finCongr (by omega : 2 * (m + 1) = 2 + 2 * m))
  let σ : Equiv.Perm (Fin (2 + 2 * m)) :=
    e.permCongr (Equiv.prodCongr (moveToFrontPerm i) (Equiv.refl (Fin 2)))
  have hsign : Equiv.Perm.sign σ = 1 := by
    rw [Equiv.Perm.sign_permCongr, sign_prodCongr_refl_fin2]
  have hperm := ψ.toAlternatingMap.map_perm
    (interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) σ
  rw [hsign, one_smul] at hperm
  change ψ.toAlternatingMap (interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) = _
  rw [← hperm]
  change ψ ((interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) ∘ σ) = _
  let b' : Fin m × Fin 2 → V := fun p ↦ b (i.succAbove p.1, p.2)
  have hcomp :
      ((interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) ∘ σ) =
        (Matrix.vecCons (b (i, 0)) (Matrix.vecCons (b (i, 1)) (interleave b')) ∘
          Fin.cast (by omega : 1 + (1 + 2 * m) = 2 * m + 1 + 1)) ∘
          Fin.cast (by omega : 2 + 2 * m = 1 + (1 + 2 * m)) := by
    funext r
    simp only [Function.comp_apply, interleave, σ, Equiv.permCongr_apply, e,
      Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
      Equiv.prodCongr_apply]
    set q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1))
      (Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1)) r))
    have hq_val : 2 * q.1.val + q.2.val = r.val := by
      have h1 : (finProdFinEquiv q).val = r.val := by
        rw [finProdFinEquiv.apply_symm_apply]; rfl
      change q.2.val + 2 * q.1.val = r.val at h1
      omega
    rcases q with ⟨j, a⟩
    dsimp only at hq_val
    have hlhs :
        finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1))
          (Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))
            (Fin.cast (by omega : 2 * (m + 1) = 2 + 2 * m)
              (Fin.cast (Nat.mul_comm (m + 1) 2)
                (finProdFinEquiv
                  (Prod.map (moveToFrontPerm i) (Equiv.refl (Fin 2)) (j, a))))))) =
          (moveToFrontPerm i j, a) := by
      rw [Fin.cast_cast, Fin.cast_cast, Fin.cast_cast, Fin.cast_refl, id_eq,
        finProdFinEquiv.symm_apply_apply]; rfl
    rw [hlhs]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero] at hq_val
      fin_cases a
      · have hr0 : r.val = 0 := by dsimp at hq_val; omega
        have hrf : Fin.cast (by omega : 2 + 2 * m = 2 * m + 1 + 1) r = 0 := Fin.ext hr0
        rw [moveToFrontPerm_zero, Fin.cast_cast, hrf]; rfl
      · have hr1 : r.val = 1 := by
          dsimp at hq_val; omega
        have hrf : Fin.cast (by omega : 2 + 2 * m = 2 * m + 1 + 1) r = 1 := Fin.ext (by
          change r.val = 1 % (2 * m + 1 + 1)
          rw [Nat.mod_eq_of_lt (by omega)]; exact hr1)
        rw [moveToFrontPerm_zero, Fin.cast_cast, hrf]; rfl
    | succ j' =>
      simp only [Fin.val_succ] at hq_val
      have hj' : j'.val < m := j'.isLt
      have ha : a.val < 2 := a.isLt
      have hr2 : r.val = 2 * j'.val + a.val + 2 := by omega
      have hlt : 2 * j'.val + a.val < 2 * m := by omega
      have hrf : Fin.cast (by omega : 2 + 2 * m = 2 * m + 1 + 1) r =
          Fin.succ (Fin.succ ⟨2 * j'.val + a.val, hlt⟩) := Fin.ext (by simp [hr2])
      rw [moveToFrontPerm_succ, Fin.cast_cast, hrf]
      change b (i.succAbove j', a) =
        b' (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) ⟨2 * j'.val + a.val, hlt⟩))
      have hpair : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) ⟨2 * j'.val + a.val, hlt⟩) =
          (j', a) := by
        apply finProdFinEquiv.injective
        rw [finProdFinEquiv.apply_symm_apply]
        ext; change 2 * j'.val + a.val = a.val + 2 * j'.val; omega
      rw [hpair]
  rw [hcomp]
  have hassoc := ContinuousAlternatingMap.pairedWedge_assoc
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun x y z ↦ by simp [mul_assoc])
    (basisCoordOneForm b (i, 0)) (basisCoordOneForm b (i, 1)) Ω
    ((Matrix.vecCons (b (i, 0)) (Matrix.vecCons (b (i, 1)) (interleave b')) ∘
      Fin.cast (by omega : 1 + (1 + 2 * m) = 2 * m + 1 + 1)) ∘
      Fin.cast (by omega : 2 + 2 * m = 1 + (1 + 2 * m)))
  change ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (basisCoordOneForm b (i, 0)) (basisCoordOneForm b (i, 1))) Ω _ = _
  rw [hassoc]
  let w1 : Fin (1 + 2 * m) → V :=
    Matrix.vecCons (b (i, 1)) (interleave b') ∘ Fin.cast (Nat.add_comm 1 (2 * m))
  have hcast1 :
      (((Matrix.vecCons (b (i, 0)) (Matrix.vecCons (b (i, 1)) (interleave b')) ∘
          Fin.cast (by omega : 1 + (1 + 2 * m) = 2 * m + 1 + 1)) ∘
        Fin.cast (by omega : 2 + 2 * m = 1 + (1 + 2 * m))) ∘
      Fin.cast (Nat.add_assoc 1 1 (2 * m)).symm) =
      Matrix.vecCons (b (i, 0)) w1 ∘ Fin.cast (Nat.add_comm 1 (1 + 2 * m)) := by
    funext r
    simp only [Function.comp_apply, Fin.cast_cast]
    generalize h : Fin.cast (Nat.add_comm 1 (1 + 2 * m)) r = k
    cases k using Fin.cases with
    | zero =>
      have hr : r.val = 0 := by have := congrArg Fin.val h; simpa using this
      have hc : Fin.cast (by omega : 1 + (1 + 2 * m) = 2 * m + 1 + 1) r = 0 := Fin.ext hr
      rw [hc, Matrix.cons_val_zero, Matrix.cons_val_zero]
    | succ r' =>
      have hr : r.val = r'.val + 1 := by have := congrArg Fin.val h; simpa using this
      have hc : Fin.cast (by omega : 1 + (1 + 2 * m) = 2 * m + 1 + 1) r =
          (Fin.cast (Nat.add_comm 1 (2 * m)) r').succ := Fin.ext (by simp [hr])
      rw [hc, Matrix.cons_val_succ, Matrix.cons_val_succ]
      rfl
  rw [hcast1, ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall]
  · have hcoord (p q : Fin (m + 1) × Fin 2) :
        basisCoordOneForm b p ![b q] = if p = q then 1 else 0 := by
      simp only [basisCoordOneForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Matrix.cons_val_zero,
        Module.Basis.repr_self, Finsupp.single_apply]
    rw [ContinuousLinearMap.mul_apply', hcoord]
    simp only [↓reduceIte, one_mul]
    have h2 := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (basisCoordOneForm b (i, 1)) Ω (b (i, 1)) (interleave b') (fun r ↦ by
        change basisCoordOneForm b (i, 1) ![b (i.succAbove _, _)] = 0
        rw [hcoord]; simp)
    dsimp only [w1]
    rw [h2, ContinuousLinearMap.mul_apply', hcoord]
    simp only [↓reduceIte, one_mul]
    rfl
  · intro r
    dsimp only [w1, Function.comp_apply]
    refine Fin.cases ?_ ?_ (Fin.cast (Nat.add_comm 1 (2 * m)) r)
    · simp only [Matrix.cons_val_zero, basisCoordOneForm,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Prod.mk.injEq, zero_ne_one, and_false, ite_false]
    · intro r'
      simp only [Matrix.cons_val_succ, interleave, b']
      change basisCoordOneForm b (i, 0) ![b (i.succAbove _, _)] = 0
      simp only [basisCoordOneForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Matrix.cons_val_zero,
        Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
      simp

omit [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] in
private lemma comp_finProdFinEquiv_symm_succ {m : ℕ} (b : Fin (m + 1) × Fin 2 → V) :
    (fun r : Fin (2 * (m + 1)) ↦
        b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1)) r))) =
      Matrix.vecCons (b (0, 0))
        (Matrix.vecCons (b (0, 1))
          (fun r : Fin (2 * m) ↦
            b ((finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)).1.succ,
              (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)).2))) := by
  funext r
  set q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1)) r)
  have hq : 2 * q.1.val + q.2.val = r.val := by
    have h1 : (finProdFinEquiv q).val = r.val := by
      rw [finProdFinEquiv.apply_symm_apply]; rfl
    change q.2.val + 2 * q.1.val = r.val at h1
    omega
  rcases q with ⟨j, a⟩
  dsimp only at hq
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.val_zero] at hq
    fin_cases a
    · have hr0 : r = 0 := Fin.ext (by dsimp at hq ⊢; omega)
      rw [hr0]; rfl
    · have hr1 : r = 1 := Fin.ext (by
        dsimp at hq
        change r.val = 1 % (2 * (m + 1))
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hr1]; rfl
  | succ j' =>
    simp only [Fin.val_succ] at hq
    have hj' : j'.val < m := j'.isLt
    have ha : a.val < 2 := a.isLt
    have hr2 : r.val = 2 * j'.val + a.val + 2 := by omega
    have hlt : 2 * j'.val + a.val < 2 * m := by omega
    have hrf : r = Fin.succ (Fin.succ ⟨2 * j'.val + a.val, hlt⟩) := Fin.ext (by simp [hr2])
    rw [hrf]
    change b (j'.succ, a) =
      b ((finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) ⟨2 * j'.val + a.val, hlt⟩)).1.succ,
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) ⟨2 * j'.val + a.val, hlt⟩)).2)
    have hpair : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) ⟨2 * j'.val + a.val, hlt⟩) =
        (j', a) := by
      apply finProdFinEquiv.injective
      rw [finProdFinEquiv.apply_symm_apply]
      ext; change 2 * j'.val + a.val = a.val + 2 * j'.val; omega
    rw [hpair]

/-- The `n`-th wedge power of a diagonal `2`-form `η` with eigenvalues `ν` evaluates to
`n! * ∏ i, ν i` on `interleave b`. -/
theorem wedgePow_apply_interleave_of_isDiag {n : ℕ} (b : Fin n × Fin 2 → V)
    {η : V [⋀^Fin 2]→L[ℝ] ℝ} {ν : Fin n → ℝ} (hη : IsDiagTwoForm b η ν) :
    η.wedgePow n (interleave b) = (n.factorial : ℝ) * ∏ i, ν i := by
  induction n with
  | zero =>
    rw [ContinuousAlternatingMap.wedgePow_zero_apply]; simp
  | succ m ih =>
    have hsucc := comp_finProdFinEquiv_symm_succ b
    change η.wedgePow (m + 1)
        (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (m + 1)) r))) = _
    rw [hsucc, ContinuousAlternatingMap.wedgePow_succ_apply_vecCons,
      ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall,
      ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    · have ih' := ih (fun p ↦ b (p.1.succ, p.2))
        ⟨fun i j ↦ hη.1 _ _, fun i j ↦ hη.2.1 _ _, fun i j ↦ by simpa using hη.2.2 i.succ j.succ⟩
      change ((m : ℝ) + 1) * (η ![b (0, 0), b (0, 1)] * η.wedgePow m
        (interleave fun p : Fin m × Fin 2 ↦ b (p.1.succ, p.2))) = _
      rw [ih', hη.2.2 0 0, Fin.prod_univ_succ, Nat.factorial_succ]
      simp only [↓reduceIte]
      push_cast; ring
    · intro r
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
      set q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)
      rcases q with ⟨j, a⟩
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
      · exact hη.1 0 j.succ
      · rw [hη.2.2 0 j.succ]; simp [(Fin.succ_ne_zero j).symm]

/-- Evaluating `β ∧ η^m` on `interleave b` when `η` is diagonal with entries `ν` and `β` is an
arbitrary `2`-form gives `m! * ∑ i, β(q_i, p_i) * ∏_{j ≠ i} ν_j`. -/
theorem pairedWedge_wedgePow_apply_interleave_of_isDiag [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {m : ℕ}
    (b : Module.Basis (Fin (m + 1) × Fin 2) ℝ V)
    (β : V [⋀^Fin 2]→L[ℝ] ℝ) {η : V [⋀^Fin 2]→L[ℝ] ℝ} {ν : Fin (m + 1) → ℝ}
    (hη : IsDiagTwoForm b η ν) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β (η.wedgePow m)
        (interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) =
      (m.factorial : ℝ) * ∑ i : Fin (m + 1), β ![b (i, 0), b (i, 1)] *
        ∏ j ∈ Finset.univ.erase i, ν j := by
  induction m generalizing V with
  | zero =>
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
      mul_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Fin.sum_univ_one]
    have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by ext x; fin_cases x; simp
    rw [her, Finset.prod_empty, mul_one]
    congr 1; funext a; fin_cases a <;> rfl
  | succ k ih =>
    have hcomm :
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β (η.wedgePow (k + 1))
            (interleave b ∘ Fin.cast (by omega : 2 + 2 * (k + 1) = 2 * (k + 2))) =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β (η.wedgePow k))
            (interleave b ∘ Fin.cast (by omega : 2 + (2 + 2 * k) = 2 * (k + 2))) := by
      rw [ContinuousAlternatingMap.wedgePow_succ]
      have h1 := ContinuousAlternatingMap.pairedWedge_assoc
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun x y z ↦ by simp [mul_assoc]) β (η.wedgePow k) η
        (interleave b ∘ Fin.cast (by omega : 2 + 2 * k + 2 = 2 * (k + 2)))
      have h2 := ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun x y ↦ mul_comm x y)
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β (η.wedgePow k)) η
        (interleave b ∘ Fin.cast (by omega : 2 + 2 * k + 2 = 2 * (k + 2)))
      have heven : (-1 : ℝ) ^ ((2 + 2 * k) * 2) = 1 :=
        Even.neg_one_pow ⟨2 + 2 * k, by ring⟩
      rw [heven, one_smul] at h2
      have hc : (interleave b ∘ Fin.cast (by omega : 2 + 2 * k + 2 = 2 * (k + 2))) ∘
          Fin.cast (Nat.add_assoc 2 (2 * k) 2).symm =
          interleave b ∘ Fin.cast (by omega : 2 + 2 * (k + 1) = 2 * (k + 2)) := by
        funext r; simp only [Function.comp_apply, Fin.cast_cast]
      rw [hc] at h1
      rw [← h1, h2]
      congr 1
    rw [hcomm]
    let Ω : V [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ :=
      castAlt (by omega : 2 + 2 * k = 2 * (k + 1))
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β (η.wedgePow k))
    have hΩ_eq :
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β (η.wedgePow k))
            (interleave b ∘ Fin.cast (by omega : 2 + (2 + 2 * k) = 2 * (k + 2))) =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η Ω
            (interleave b ∘ Fin.cast (by omega : 2 + 2 * (k + 1) = 2 * (k + 2))) := by
      dsimp only [Ω]
      rw [pairedWedge_castAlt_right]
      congr 1
    rw [hΩ_eq, pairedWedge_isDiag_apply_interleave b hη Ω]
    have hterm (i : Fin (k + 2)) :
        Ω (interleave fun p : Fin (k + 1) × Fin 2 ↦ b (i.succAbove p.1, p.2)) =
          (k.factorial : ℝ) * ∑ r : Fin (k + 1),
            β ![b (i.succAbove r, 0), b (i.succAbove r, 1)] *
              ∏ s ∈ Finset.univ.erase r, ν (i.succAbove s) := by
      let f : Fin (k + 1) × Fin 2 → Fin (k + 2) × Fin 2 := fun p ↦ (i.succAbove p.1, p.2)
      let W := Submodule.span ℝ (Set.range (b ∘ f))
      have hli : LinearIndependent ℝ (b ∘ f) :=
        b.linearIndependent.comp f fun p₁ p₂ h ↦ by
          rcases p₁ with ⟨j₁, a₁⟩; rcases p₂ with ⟨j₂, a₂⟩
          simp only [f, Prod.mk.injEq] at h
          exact Prod.ext (i.succAbove_right_injective h.1) h.2
      let bW : Module.Basis (Fin (k + 1) × Fin 2) ℝ W := Module.Basis.span hli
      let inc : W →L[ℝ] V := W.subtype.toContinuousLinearMap
      have hinc_b (p : Fin (k + 1) × Fin 2) : inc (bW p) = b (i.succAbove p.1, p.2) := by
        exact congrArg Subtype.val (Module.Basis.span_apply hli p)
      have hηW : IsDiagTwoForm bW (η.compContinuousLinearMap inc) (fun r ↦ ν (i.succAbove r)) := by
        refine ⟨fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_⟩
        · rw [compCLM_pair_eq, hinc_b, hinc_b]; exact hη.1 (i.succAbove r₁) (i.succAbove r₂)
        · rw [compCLM_pair_eq, hinc_b, hinc_b]; exact hη.2.1 (i.succAbove r₁) (i.succAbove r₂)
        · rw [compCLM_pair_eq, hinc_b, hinc_b, hη.2.2]
          have hinj : (i.succAbove r₁ = i.succAbove r₂) ↔ r₁ = r₂ :=
            ⟨fun h ↦ i.succAbove_right_injective h, congrArg _⟩
          simp only [hinj]
      have hih := ih bW (β.compContinuousLinearMap inc) hηW
      have hlhs_eq :
          Ω (interleave fun p : Fin (k + 1) × Fin 2 ↦ b (i.succAbove p.1, p.2)) =
            ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (β.compContinuousLinearMap inc)
              ((η.compContinuousLinearMap inc).wedgePow k)
              (interleave bW ∘ Fin.cast (by omega : 2 + 2 * k = 2 * (k + 1))) := by
        rw [← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
          ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        simp only [Ω, castAlt_apply]
        congr 1; funext r; simp [interleave, hinc_b]
      rw [hlhs_eq, hih]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      change β (inc ∘ ![bW (r, 0), bW (r, 1)]) = β ![b (i.succAbove r, 0), b (i.succAbove r, 1)]
      congr 1; funext a; fin_cases a <;> simp [hinc_b]
    simp_rw [hterm]
    have hreidx (i : Fin (k + 2)) :
        ν i * ((k.factorial : ℝ) * ∑ r : Fin (k + 1),
            β ![b (i.succAbove r, 0), b (i.succAbove r, 1)] *
              ∏ s ∈ Finset.univ.erase r, ν (i.succAbove s)) =
          (k.factorial : ℝ) * ∑ j ∈ Finset.univ.erase i,
            β ![b (j, 0), b (j, 1)] * ∏ l ∈ Finset.univ.erase j, ν l := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij' (fun r ↦ i.succAbove r) (fun j ↦ if hj : j = i then 0 else
          (Fin.exists_succAbove_eq hj).choose) ?_ ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_erase.mpr ⟨i.succAbove_ne r, Finset.mem_univ _⟩
      · intro j _; exact Finset.mem_univ _
      · intro r _
        have hne : i.succAbove r ≠ i := i.succAbove_ne r
        simp only [hne, ↓reduceDIte]
        exact i.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [hne, ↓reduceDIte]
        exact (Fin.exists_succAbove_eq hne).choose_spec
      · intro r _
        have hne : i.succAbove r ≠ i := i.succAbove_ne r
        rw [mul_left_comm]
        congr 1
        have herase : Finset.univ.erase (i.succAbove r) =
            insert i ((Finset.univ.erase r).image i.succAbove) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hx
            by_cases hxi : x = i
            · exact Or.inl hxi
            · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hxi
              exact Or.inr ⟨s, fun hs ↦ hx (congrArg _ hs), rfl⟩
          · rintro (rfl | ⟨s, hs, rfl⟩)
            · exact hne.symm
            · exact fun h ↦ hs (i.succAbove_right_injective h)
        have hi_not : i ∉ (Finset.univ.erase r).image i.succAbove := by
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
            not_and]
          intro s _; exact i.succAbove_ne s
        rw [herase, Finset.prod_insert hi_not,
          Finset.prod_image (fun s₁ _ s₂ _ h ↦ i.succAbove_right_injective h)]
    simp_rw [hreidx, ← Finset.mul_sum]
    have hswap :
        ∑ i : Fin (k + 2), ∑ j ∈ Finset.univ.erase i,
            β ![b (j, 0), b (j, 1)] * ∏ l ∈ Finset.univ.erase j, ν l =
          ((k + 1 : ℕ) : ℝ) * ∑ j : Fin (k + 2),
            β ![b (j, 0), b (j, 1)] * ∏ l ∈ Finset.univ.erase j, ν l := by
      have h1 : ∀ i : Fin (k + 2),
          ∑ j ∈ Finset.univ.erase i,
              β ![b (j, 0), b (j, 1)] * ∏ l ∈ Finset.univ.erase j, ν l =
            ∑ j : Fin (k + 2), if j ≠ i then
              β ![b (j, 0), b (j, 1)] * ∏ l ∈ Finset.univ.erase j, ν l else 0 := by
        intro i; rw [← Finset.sum_filter]
        congr 1; ext j; simp [Finset.mem_erase]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : (Finset.univ.filter fun i : Fin (k + 2) ↦ j ≠ i) = Finset.univ.erase j := by
        ext i; simp [ne_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      simp
    rw [hswap, ← mul_assoc, Nat.factorial_succ]
    push_cast; ring

/-- For a diagonal `2`-form `α` with eigenvalues `lam` and a diagonal `2`-form `σ` with all
eigenvalues `1` on a basis of size `m + 2`,
`(α ∧ α ∧ σ^m)(interleave b) = m! * ((∑ i, lam i)² - ∑ i, (lam i)²)`. -/
theorem pairedWedge_self_wedgePow_apply_interleave_of_isDiag [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {m : ℕ}
    (b : Module.Basis (Fin (m + 2) × Fin 2) ℝ V)
    {α σ : V [⋀^Fin 2]→L[ℝ] ℝ} {lam : Fin (m + 2) → ℝ}
    (hα : IsDiagTwoForm b α lam) (hσ : IsDiagTwoForm b σ (fun _ ↦ 1)) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α (σ.wedgePow m))
        (interleave b ∘ Fin.cast (by omega : 2 + (2 + 2 * m) = 2 * (m + 2))) =
      (m.factorial : ℝ) * ((∑ i, lam i) ^ 2 - ∑ i, (lam i) ^ 2) := by
  let Ω : V [⋀^Fin (2 * (m + 1))]→L[ℝ] ℝ :=
    castAlt (by omega : 2 + 2 * m = 2 * (m + 1))
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α (σ.wedgePow m))
  have hΩ_eq :
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α (σ.wedgePow m))
          (interleave b ∘ Fin.cast (by omega : 2 + (2 + 2 * m) = 2 * (m + 2))) =
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α Ω
          (interleave b ∘ Fin.cast (by omega : 2 + 2 * (m + 1) = 2 * (m + 2))) := by
    dsimp only [Ω]
    rw [pairedWedge_castAlt_right]
    congr 1
  rw [hΩ_eq, pairedWedge_isDiag_apply_interleave b hα Ω]
  have hterm (i : Fin (m + 2)) :
      Ω (interleave fun p : Fin (m + 1) × Fin 2 ↦ b (i.succAbove p.1, p.2)) =
        (m.factorial : ℝ) * ∑ j ∈ Finset.univ.erase i, lam j := by
    let f : Fin (m + 1) × Fin 2 → Fin (m + 2) × Fin 2 := fun p ↦ (i.succAbove p.1, p.2)
    let W := Submodule.span ℝ (Set.range (b ∘ f))
    have hli : LinearIndependent ℝ (b ∘ f) :=
      b.linearIndependent.comp f fun p₁ p₂ h ↦ by
        rcases p₁ with ⟨j₁, a₁⟩; rcases p₂ with ⟨j₂, a₂⟩
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (i.succAbove_right_injective h.1) h.2
    let bW : Module.Basis (Fin (m + 1) × Fin 2) ℝ W := Module.Basis.span hli
    let inc : W →L[ℝ] V := W.subtype.toContinuousLinearMap
    have hinc_b (p : Fin (m + 1) × Fin 2) : inc (bW p) = b (i.succAbove p.1, p.2) := by
      exact congrArg Subtype.val (Module.Basis.span_apply hli p)
    have hσW : IsDiagTwoForm bW (σ.compContinuousLinearMap inc) (fun _ ↦ 1) := by
      refine ⟨fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_⟩
      · rw [compCLM_pair_eq, hinc_b, hinc_b]; exact hσ.1 (i.succAbove r₁) (i.succAbove r₂)
      · rw [compCLM_pair_eq, hinc_b, hinc_b]; exact hσ.2.1 (i.succAbove r₁) (i.succAbove r₂)
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hσ.2.2]
        have hinj : (i.succAbove r₁ = i.succAbove r₂) ↔ r₁ = r₂ :=
          ⟨fun h ↦ i.succAbove_right_injective h, congrArg _⟩
        simp only [hinj]
    have hstep := pairedWedge_wedgePow_apply_interleave_of_isDiag bW
      (α.compContinuousLinearMap inc) hσW
    have hlhs_eq :
        Ω (interleave fun p : Fin (m + 1) × Fin 2 ↦ b (i.succAbove p.1, p.2)) =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.compContinuousLinearMap inc)
            ((σ.compContinuousLinearMap inc).wedgePow m)
            (interleave bW ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) := by
      rw [← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
        ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      simp only [Ω, castAlt_apply]
      congr 1; funext r; simp [interleave, hinc_b]
    rw [hlhs_eq, hstep]
    congr 1
    simp only [Finset.prod_const_one, mul_one]
    have hval (r : Fin (m + 1)) :
        (α.compContinuousLinearMap inc) ![bW (r, 0), bW (r, 1)] = lam (i.succAbove r) := by
      rw [compCLM_pair_eq, hinc_b, hinc_b]
      have h := hα.2.2 (i.succAbove r) (i.succAbove r)
      simpa only [ite_true] using h
    simp_rw [hval]
    refine Finset.sum_nbij' (fun r ↦ i.succAbove r) (fun j ↦ if hj : j = i then 0 else
        (Fin.exists_succAbove_eq hj).choose) ?_ ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_erase.mpr ⟨i.succAbove_ne r, Finset.mem_univ _⟩
    · intro j _; exact Finset.mem_univ _
    · intro r _
      have hne : i.succAbove r ≠ i := i.succAbove_ne r
      simp only [hne, ↓reduceDIte]
      exact i.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
    · intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceDIte]
      exact (Fin.exists_succAbove_eq hne).choose_spec
    · intro r _; rfl
  simp_rw [hterm]
  have h1 (i : Fin (m + 2)) :
      ∑ j ∈ Finset.univ.erase i, lam j = (∑ j, lam j) - lam i :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  simp_rw [h1, mul_left_comm _ (m.factorial : ℝ), ← Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  ring

/-- For any `2`-form `β` with `β(q_i, p_i) ≥ 0` and any two nonnegative diagonal `2`-forms `η₁, η₀`,
the mixed top-degree wedge `β ∧ η₁^k ∧ η₀^l` is nonnegative on `interleave b`. -/
theorem pairedWedge_wedgePow_wedgePow_nonneg_of_isDiag [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {k l : ℕ}
    (b : Module.Basis (Fin (k + l + 1) × Fin 2) ℝ V)
    {β η₁ η₀ : V [⋀^Fin 2]→L[ℝ] ℝ} {μ ν : Fin (k + l + 1) → ℝ}
    (hβ : ∀ i, 0 ≤ β ![b (i, 0), b (i, 1)])
    (hη₁ : IsDiagTwoForm b η₁ μ) (hμ : ∀ i, 0 ≤ μ i)
    (hη₀ : IsDiagTwoForm b η₀ ν) (hν : ∀ i, 0 ≤ ν i) :
    0 ≤ ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η₁.wedgePow k) (η₀.wedgePow l))
        (interleave b ∘ Fin.cast (by omega : 2 + (2 * k + 2 * l) = 2 * (k + l + 1))) := by
  induction k generalizing V with
  | zero =>
    let e0 : Fin (l + 1) ≃ Fin (0 + l + 1) := finCongr (by omega)
    let b0 : Module.Basis (Fin (l + 1) × Fin 2) ℝ V :=
      b.reindex (Equiv.prodCongr e0.symm (Equiv.refl (Fin 2)))
    have h0_inner :
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η₁.wedgePow 0) (η₀.wedgePow l) =
          castAlt (by omega : 2 * l = 2 * 0 + 2 * l) (η₀.wedgePow l) := by
      ext w
      rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
        one_mul, castAlt_apply]
    rw [h0_inner, pairedWedge_castAlt_right]
    have hcast0 :
        (interleave b ∘ Fin.cast (by omega : 2 + (2 * 0 + 2 * l) = 2 * (0 + l + 1))) ∘
            Fin.cast (congrArg (2 + ·) (by omega : 2 * l = 2 * 0 + 2 * l)) =
          interleave b0 ∘ Fin.cast (by omega : 2 + 2 * l = 2 * (l + 1)) := by
      funext r
      simp only [Function.comp_apply, interleave, b0, e0, Module.Basis.reindex_apply,
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
        Fin.cast_cast]
      congr 1
    rw [hcast0]
    have hη₀' : IsDiagTwoForm b0 η₀ (fun i ↦ ν (e0 i)) := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simpa [b0, e0] using hη₀.1 (e0 i) (e0 j)
      · simpa [b0, e0] using hη₀.2.1 (e0 i) (e0 j)
      · have hinj : e0 i = e0 j ↔ i = j := e0.apply_eq_iff_eq
        simpa [b0, e0, hinj] using hη₀.2.2 (e0 i) (e0 j)
    rw [pairedWedge_wedgePow_apply_interleave_of_isDiag b0 β hη₀']
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_)
    · simpa [b0, e0] using hβ (e0 i)
    · exact Finset.prod_nonneg fun j _ ↦ hν (e0 j)
  | succ k ih =>
    let A := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η₁.wedgePow k) (η₀.wedgePow l))
    let Ω : V [⋀^Fin (2 * (k + l + 1))]→L[ℝ] ℝ :=
      castAlt (by omega : 2 + (2 * k + 2 * l) = 2 * (k + l + 1)) A
    have hpow_comm :
        η₁.wedgePow (k + 1) = castAlt (by omega : 2 + 2 * k = 2 * (k + 1))
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η₁ (η₁.wedgePow k)) := by
      ext v
      rw [ContinuousAlternatingMap.wedgePow_succ,
        ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (fun x y ↦ mul_comm x y), castAlt_apply]
      have hev : (-1 : ℝ) ^ (2 * k * 2) = 1 := Even.neg_one_pow ⟨2 * k, by ring⟩
      rw [hev, one_smul]
    let C := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η₁.wedgePow k) (η₀.wedgePow l)
    let B := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η₁ C
    have hB_eq :
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η₁.wedgePow (k + 1)) (η₀.wedgePow l) =
          castAlt (by omega : 2 + (2 * k + 2 * l) = 2 * (k + 1) + 2 * l) B := by
      ext v
      rw [hpow_comm, pairedWedge_castAlt_left, castAlt_apply]
      have hass := ContinuousAlternatingMap.pairedWedge_assoc
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun x y z ↦ by simp [mul_assoc]) η₁ (η₁.wedgePow k) (η₀.wedgePow l)
        (v ∘ Fin.cast (congrArg (· + 2 * l) (by omega : 2 + 2 * k = 2 * (k + 1))))
      rw [hass]; congr 1
    have hreassoc :
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η₁.wedgePow (k + 1)) (η₀.wedgePow l))
            (interleave b ∘ Fin.cast (by omega :
              2 + (2 * (k + 1) + 2 * l) = 2 * (k + 1 + l + 1))) =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η₁ Ω
            (interleave b ∘ Fin.cast (by omega :
              2 + 2 * (k + l + 1) = 2 * (k + 1 + l + 1))) := by
      rw [hB_eq, pairedWedge_castAlt_right]
      have ha1 := ContinuousAlternatingMap.pairedWedge_assoc
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun x y z ↦ by simp [mul_assoc]) β η₁ C
        (interleave b ∘ Fin.cast (by omega : 2 + 2 + (2 * k + 2 * l) = 2 * (k + 1 + l + 1)))
      have ha2 := ContinuousAlternatingMap.pairedWedge_assoc
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun x y z ↦ by simp [mul_assoc]) η₁ β C
        (interleave b ∘ Fin.cast (by omega : 2 + 2 + (2 * k + 2 * l) = 2 * (k + 1 + l + 1)))
      have hβη :
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β η₁ =
            ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η₁ β := by
        ext v
        rw [ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (fun x y ↦ mul_comm x y)]
        have hev : (-1 : ℝ) ^ (2 * 2) = 1 := by norm_num
        rw [hev, one_smul]; congr 1
      have hc1 :
          (interleave b ∘ Fin.cast (by omega :
            2 + (2 * (k + 1) + 2 * l) = 2 * (k + 1 + l + 1))) ∘
            Fin.cast (congrArg (2 + ·) (by omega : 2 + (2 * k + 2 * l) = 2 * (k + 1) + 2 * l)) =
          (interleave b ∘ Fin.cast (by omega : 2 + 2 + (2 * k + 2 * l) = 2 * (k + 1 + l + 1))) ∘
            Fin.cast (Nat.add_assoc 2 2 (2 * k + 2 * l)).symm := by
        funext r; simp only [Function.comp_apply, Fin.cast_cast]
      rw [hc1, ← ha1, hβη, ha2]
      dsimp only [Ω]
      rw [pairedWedge_castAlt_right]
      congr 1
    let e1 : Fin (k + l + 1 + 1) ≃ Fin (k + 1 + l + 1) := finCongr (by omega)
    let b1 : Module.Basis (Fin (k + l + 1 + 1) × Fin 2) ℝ V :=
      b.reindex (Equiv.prodCongr e1.symm (Equiv.refl (Fin 2)))
    have hη₁' : IsDiagTwoForm b1 η₁ (fun i ↦ μ (e1 i)) := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simpa [b1, e1] using hη₁.1 (e1 i) (e1 j)
      · simpa [b1, e1] using hη₁.2.1 (e1 i) (e1 j)
      · have hinj : e1 i = e1 j ↔ i = j := e1.apply_eq_iff_eq
        simpa [b1, e1, hinj] using hη₁.2.2 (e1 i) (e1 j)
    have hcast_b :
        interleave b ∘ Fin.cast (by omega : 2 + 2 * (k + l + 1) = 2 * (k + 1 + l + 1)) =
          interleave b1 ∘ Fin.cast (by omega : 2 + 2 * (k + l + 1) = 2 * (k + l + 1 + 1)) := by
      funext r
      simp only [Function.comp_apply, interleave, b1, e1, Module.Basis.reindex_apply,
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.refl_symm]
      congr 1
    rw [hreassoc, hcast_b, pairedWedge_isDiag_apply_interleave b1 hη₁' Ω]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ (e1 i)) ?_
    let f : Fin (k + l + 1) × Fin 2 → Fin (k + l + 1 + 1) × Fin 2 :=
      fun p ↦ (i.succAbove p.1, p.2)
    let W := Submodule.span ℝ (Set.range (b1 ∘ f))
    have hli : LinearIndependent ℝ (b1 ∘ f) :=
      b1.linearIndependent.comp f fun p₁ p₂ h ↦ by
        rcases p₁ with ⟨j₁, a₁⟩; rcases p₂ with ⟨j₂, a₂⟩
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext (i.succAbove_right_injective h.1) h.2
    let bW : Module.Basis (Fin (k + l + 1) × Fin 2) ℝ W := Module.Basis.span hli
    let inc : W →L[ℝ] V := W.subtype.toContinuousLinearMap
    have hinc_b (p : Fin (k + l + 1) × Fin 2) : inc (bW p) = b1 (i.succAbove p.1, p.2) := by
      exact congrArg Subtype.val (Module.Basis.span_apply hli p)
    have hb1_eq (j : Fin (k + l + 1 + 1)) (a : Fin 2) : b1 (j, a) = b (e1 j, a) := by
      simp [b1]
    have hβW : ∀ r, 0 ≤ (β.compContinuousLinearMap inc) ![bW (r, 0), bW (r, 1)] := fun r ↦ by
      rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq]
      exact hβ (e1 (i.succAbove r))
    have hη₁W : IsDiagTwoForm bW (η₁.compContinuousLinearMap inc)
        (fun r ↦ μ (e1 (i.succAbove r))) := by
      refine ⟨fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_⟩
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq]
        exact hη₁.1 (e1 (i.succAbove r₁)) (e1 (i.succAbove r₂))
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq]
        exact hη₁.2.1 (e1 (i.succAbove r₁)) (e1 (i.succAbove r₂))
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq, hη₁.2.2]
        have hinj : e1 (i.succAbove r₁) = e1 (i.succAbove r₂) ↔ r₁ = r₂ := by
          rw [e1.apply_eq_iff_eq]
          exact ⟨fun h ↦ i.succAbove_right_injective h, congrArg _⟩
        simp only [hinj]
    have hη₀W : IsDiagTwoForm bW (η₀.compContinuousLinearMap inc)
        (fun r ↦ ν (e1 (i.succAbove r))) := by
      refine ⟨fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_⟩
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq]
        exact hη₀.1 (e1 (i.succAbove r₁)) (e1 (i.succAbove r₂))
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq]
        exact hη₀.2.1 (e1 (i.succAbove r₁)) (e1 (i.succAbove r₂))
      · rw [compCLM_pair_eq, hinc_b, hinc_b, hb1_eq, hb1_eq, hη₀.2.2]
        have hinj : e1 (i.succAbove r₁) = e1 (i.succAbove r₂) ↔ r₁ = r₂ := by
          rw [e1.apply_eq_iff_eq]
          exact ⟨fun h ↦ i.succAbove_right_injective h, congrArg _⟩
        simp only [hinj]
    have hih := ih bW hβW hη₁W (fun r ↦ hμ (e1 (i.succAbove r))) hη₀W
      (fun r ↦ hν (e1 (i.succAbove r)))
    have hΩ_pull :
        Ω (interleave fun p : Fin (k + l + 1) × Fin 2 ↦ b1 (i.succAbove p.1, p.2)) =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (β.compContinuousLinearMap inc)
            (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              ((η₁.compContinuousLinearMap inc).wedgePow k)
              ((η₀.compContinuousLinearMap inc).wedgePow l))
            (interleave bW ∘ Fin.cast (by omega : 2 + (2 * k + 2 * l) = 2 * (k + l + 1))) := by
      rw [← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
        ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
        ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
        ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      simp only [Ω, A, castAlt_apply]
      congr 1; funext r; simp [interleave, hinc_b]
    rw [hΩ_pull]
    exact hih

end DiagonalWedge

end TauCeti
